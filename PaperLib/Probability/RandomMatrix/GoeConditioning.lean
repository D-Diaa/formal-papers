module

public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# GOE Conditioning, Linear Projections, and Vanishing Bilinear Forms

This module develops four-index covariance identities, Gaussian linear projection laws,
orthogonal conditioning independence, and second-moment vanishing theorems for real Gaussian
Orthogonal Ensemble (GOE) matrices:

1. **Four-index moments and covariances**:
   `PaperLib.ProbabilityTheory.IsGOEMatrix.integral_mul`,
   `PaperLib.ProbabilityTheory.IsGOEMatrix.covariance_apply`,
   and scalar / `n⁻¹/²`-scaled variants, showing
   `∫ ω, G ω i j * G ω k l ∂P = δ_{i,k} δ_{j,l} + δ_{i,l} δ_{j,k}`.
2. **Law of deterministic linear projections**:
   `PaperLib.ProbabilityTheory.IsGOEMatrix.hasGaussianLaw_linearMap` and
   `PaperLib.ProbabilityTheory.IsGOEMatrix.hasLaw_mulVec` (identifying `WithLp.toLp 2 (G ω *ᵥ u)` as
   `multivariateGaussian 0 ((u ⬝ᵥ u) • 1 + Matrix.vecMulVec u u)`), plus scaled forms.
3. **Orthogonal GOE independence (Gaussian conditioning)**:
   `PaperLib.ProbabilityTheory.IsGOEMatrix.indepFun_mul_mul_of_transpose_mulVec_eq_zero` and
   `PaperLib.ProbabilityTheory.IsGOEMatrix.indepFun_mul_mul_of_transpose_mul_eq_zero`,
   proving independence
   of `Vᵀ * G * V` from `G * U` (and `i ↦ G *ᵥ u i`) when `Vᵀ * U = 0` (resp. `Vᵀ *ᵥ u i = 0`).
4. **Vanishing bilinear projections**:
   `PaperLib.ProbabilityTheory.goe_bilinear_frobenius_second_moment`,
   `PaperLib.ProbabilityTheory.IsGOEMatrix.integral_frobeniusSq_transpose_mul_mul_of_indepFun`, and
   `PaperLib.ProbabilityTheory.IsGOEMatrix.tendstoInMeasure_bilinear_proj_zero` (with
   convergence-in-measure,
   `L²`-moment, product-moment, and `O(√N_n)` variants) proving
   `(N n)⁻¹ * ‖(U n)ᵀ * ((1 / √(N n)) • G n) * (V n)‖_F → 0` in probability.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Four-index moments and covariances of GOE matrices -/

section FourIndexCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
  {P : Measure Ω}

/-- Every entry `(i, j)` of a GOE matrix has a Gaussian law. -/
theorem IsGOEMatrix.hasGaussianLaw_apply (hG : IsGOEMatrix G P) (i j : Fin n) :
    HasGaussianLaw (fun ω ↦ G ω i j) P :=
  (hG.hasLaw_apply i j).hasGaussianLaw

/-- Every entry `(i, j)` of a GOE matrix lies in `L^p(P)` for every finite `p ≠ ∞`. -/
theorem IsGOEMatrix.memLp_apply (hG : IsGOEMatrix G P) (i j : Fin n) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ G ω i j) p P :=
  (hG.hasGaussianLaw_apply i j).memLp hp

/-- Every product `G · i j * G · k l` of two entries of a GOE matrix is `P`-integrable. -/
theorem IsGOEMatrix.integrable_mul (hG : IsGOEMatrix G P) (i j k l : Fin n) :
    Integrable (fun ω ↦ G ω i j * G ω k l) P :=
  (hG.memLp_apply i j (p := 2) (by simp)).integrable_mul
    (hG.memLp_apply k l (p := 2) (by simp))

/-- Almost everywhere, a GOE entry `(i, j)` agrees with `(min i j, max i j)`. -/
private lemma ae_apply_eq_min_max (hG : IsGOEMatrix G P) (i j : Fin n) :
    ∀ᵐ ω ∂P, G ω i j = G ω (min i j) (max i j) := by
  rcases le_total i j with hij | hij
  · filter_upwards with ω; rw [min_eq_left hij, max_eq_right hij]
  · filter_upwards [hG.ae_apply_symm j i] with ω hω
    rw [min_eq_right hij, max_eq_left hij, hω]

/-- Combinatorial identity matching the GOE entry variance against the symmetric Kronecker sum
when the unordered index pairs `{i, j}` and `{k, l}` coincide. -/
private lemma goe_indicator_of_min_max_eq {i j k l : Fin n}
    (hmin : min i j = min k l) (hmax : max i j = max k l) :
    (goeEntryVariance (min i j) (max i j) : ℝ) =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  rcases le_total i j with hij | hij <;> rcases le_total k l with hkl | hkl
  all_goals
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hij, hkl] at hmin hmax
    subst hmin; subst hmax
    by_cases h : i = j
    · subst h; simp; norm_num
    · simp [h, Ne.symm h]

/-- Four-index second moment formula for a real GOE matrix:
`∫ ω, G ω i j * G ω k l ∂P = (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)`.
-/
theorem IsGOEMatrix.integral_mul (hG : IsGOEMatrix G P) (i j k l : Fin n) :
    ∫ ω, G ω i j * G ω k l ∂P =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let u₁ : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min i j, max i j), min_le_max⟩
  let u₂ : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min k l, max k l), min_le_max⟩
  have hae : (fun ω ↦ G ω i j * G ω k l) =ᵐ[P]
      fun ω ↦ G ω u₁.1.1 u₁.1.2 * G ω u₂.1.1 u₂.1.2 := by
    filter_upwards [ae_apply_eq_min_max hG i j, ae_apply_eq_min_max hG k l] with ω h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hae]
  by_cases hu : u₁ = u₂
  · have hmin : min i j = min k l := congrArg (fun u ↦ u.1.1) hu
    have hmax : max i j = max k l := congrArg (fun u ↦ u.1.2) hu
    rw [← goe_indicator_of_min_max_eq hmin hmax, hu]
    have hvar : Var[fun ω ↦ G ω u₂.1.1 u₂.1.2; P] =
        (goeEntryVariance u₂.1.1 u₂.1.2 : ℝ) := by
      rw [(hG.hasLaw_apply u₂.1.1 u₂.1.2).variance_eq, variance_id_gaussianReal]
    have hsq : ∫ ω, G ω u₂.1.1 u₂.1.2 * G ω u₂.1.1 u₂.1.2 ∂P =
        Var[fun ω ↦ G ω u₂.1.1 u₂.1.2; P] := by
      rw [variance_eq_sub (hG.memLp_apply u₂.1.1 u₂.1.2 (by simp))]
      change _ = (∫ ω, G ω u₂.1.1 u₂.1.2 ^ 2 ∂P) - (∫ ω, G ω u₂.1.1 u₂.1.2 ∂P) ^ 2
      rw [hG.integral_apply u₂.1.1 u₂.1.2]
      simp [sq]
    rw [hsq, hvar]
    have hu₂ : u₂ = u₁ := hu.symm
    rw [hu₂]
  · have hind : IndepFun (fun ω ↦ G ω u₁.1.1 u₁.1.2) (fun ω ↦ G ω u₂.1.1 u₂.1.2) P :=
      hG.iIndepFun_upper.indepFun hu
    rw [hind.integral_fun_mul_eq_mul_integral
        (hG.aemeasurable_apply _ _).aestronglyMeasurable
        (hG.aemeasurable_apply _ _).aestronglyMeasurable,
      hG.integral_apply, hG.integral_apply, mul_zero]
    have h1 : ¬(i = k ∧ j = l) := by rintro ⟨rfl, rfl⟩; exact hu rfl
    have h2 : ¬(i = l ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      exact hu (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))
    simp [h1, h2]

/-- Four-index entry covariance formula for a real GOE matrix:
`cov[fun ω ↦ G ω i j, fun ω ↦ G ω k l; P] = δ_{i,k} δ_{j,l} + δ_{i,l} δ_{j,k}`. -/
theorem IsGOEMatrix.covariance_apply (hG : IsGOEMatrix G P) (i j k l : Fin n) :
    cov[fun ω ↦ G ω i j, fun ω ↦ G ω k l; P] =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [covariance_eq_sub (hG.memLp_apply i j (by simp)) (hG.memLp_apply k l (by simp))]
  change ∫ ω, G ω i j * G ω k l ∂P - (∫ ω, G ω i j ∂P) * (∫ ω, G ω k l ∂P) = _
  rw [hG.integral_apply i j, hG.integral_apply k l, mul_zero, sub_zero]
  exact hG.integral_mul i j k l

/-- Four-index second moment formula for a scalar multiple `c • G` of a real GOE matrix. -/
theorem IsGOEMatrix.integral_smul_mul (hG : IsGOEMatrix G P) (c : ℝ) (i j k l : Fin n) :
    ∫ ω, (c • G ω) i j * (c • G ω) k l ∂P =
      c ^ 2 * ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  have hfn : (fun ω ↦ (c • G ω) i j * (c • G ω) k l) =
      fun ω ↦ c ^ 2 * (G ω i j * G ω k l) := by
    funext ω; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hfn, integral_const_mul, hG.integral_mul]

/-- Four-index entry covariance formula for a scalar multiple `c • G` of a real GOE matrix. -/
theorem IsGOEMatrix.covariance_smul_apply (hG : IsGOEMatrix G P) (c : ℝ) (i j k l : Fin n) :
    cov[fun ω ↦ (c • G ω) i j, fun ω ↦ (c • G ω) k l; P] =
      c ^ 2 * ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [covariance_const_mul_left, covariance_const_mul_right, hG.covariance_apply]
  ring

/-- Four-index second moment formula for the normalized GOE matrix `(1 / √n) • G`. -/
theorem IsGOEMatrix.integral_inv_sqrt_smul_mul (hG : IsGOEMatrix G P) (i j k l : Fin n) :
    ∫ ω, ((1 / Real.sqrt (n : ℝ)) • G ω) i j * ((1 / Real.sqrt (n : ℝ)) • G ω) k l ∂P =
      ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) / (n : ℝ) := by
  rw [hG.integral_smul_mul, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_mul_eq_div]

/-- Four-index entry covariance formula for the normalized GOE matrix `(1 / √n) • G`. -/
theorem IsGOEMatrix.covariance_inv_sqrt_smul_apply (hG : IsGOEMatrix G P) (i j k l : Fin n) :
    cov[fun ω ↦ ((1 / Real.sqrt (n : ℝ)) • G ω) i j,
        fun ω ↦ ((1 / Real.sqrt (n : ℝ)) • G ω) k l; P] =
      ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) / (n : ℝ) := by
  rw [hG.covariance_smul_apply, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_mul_eq_div]

end FourIndexCovariance

/-! ### 2. Joint Gaussianity and law of deterministic linear projections -/

section LinearProjection

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
  {P : Measure Ω}

/-- Linear map reconstructing an `n × n` real symmetric matrix from its upper-triangular entries.
-/
private def goeMatrixFromUpperLM (n : ℕ) :
    ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := goeMatrixFromUpper
  map_add' x y := by
    ext i j
    rcases le_total i j with hij | hij
    · simp [goeMatrixFromUpper_apply_of_le _ hij]
    · simp [goeMatrixFromUpper_apply_of_ge _ hij]
  map_smul' c x := by
    ext i j
    rcases le_total i j with hij | hij
    · simp [goeMatrixFromUpper_apply_of_le _ hij]
    · simp [goeMatrixFromUpper_apply_of_ge _ hij]

/-- The upper-triangular entry vector of a GOE matrix has a joint Gaussian law. -/
theorem IsGOEMatrix.hasGaussianLaw_upper (hG : IsGOEMatrix G P) :
    HasGaussianLaw (fun ω (u : {p : Fin n × Fin n // p.1 ≤ p.2}) ↦ G ω u.1.1 u.1.2) P :=
  hG.iIndepFun_upper.hasGaussianLaw fun u ↦ hG.hasGaussianLaw_apply u.1.1 u.1.2

/-- Every real linear image `ω ↦ T (G ω)` of a GOE matrix into a real normed space has a Gaussian
law. -/
theorem IsGOEMatrix.hasGaussianLaw_linearMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (hG : IsGOEMatrix G P)
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) :
    HasGaussianLaw (fun ω ↦ T (G ω)) P := by
  let L : ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) →L[ℝ] E :=
    (T.comp (goeMatrixFromUpperLM n)).toContinuousLinearMap
  have hgauss : HasGaussianLaw
      (fun ω ↦ L (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ G ω u.1.1 u.1.2)) P :=
    hG.hasGaussianLaw_upper.map_fun L
  refine hgauss.congr (hG.ae_isHermitian.mono fun ω hω ↦ ?_)
  change T (goeMatrixFromUpper (fun u ↦ G ω u.1.1 u.1.2)) = T (G ω)
  rw [goeMatrixFromUpper_eq_self hω]

/-- For any real vector `u : ι → ℝ`, `(u ⬝ᵥ u) • 1 + Matrix.vecMulVec u u` is positive
semidefinite. -/
theorem posSemidef_dotProduct_smul_one_add_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) :
    ((u ⬝ᵥ u) • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec u u).PosSemidef := by
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have h1 : ((u ⬝ᵥ u) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul huu
  have h2 : (Matrix.vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  exact h1.add h2

/-- The deterministic matrix-vector projection `WithLp.toLp 2 (G ω *ᵥ u)` of a GOE matrix has
centered multivariate Gaussian law with covariance `(u ⬝ᵥ u) • 1 + Matrix.vecMulVec u u`. -/
theorem IsGOEMatrix.hasLaw_mulVec (hG : IsGOEMatrix G P) (u : Fin n → ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (G ω *ᵥ u))
      (multivariateGaussian 0
        ((u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec u u)) P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ u)
      map_add' := fun A B ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun c A ↦ by ext i; simp [Matrix.smul_mulVec] }
  have hgauss : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (G ω *ᵥ u)) P :=
    hG.hasGaussianLaw_linearMap T
  refine ⟨hgauss.aemeasurable, ?_⟩
  let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (G ω *ᵥ u)
  let covMat : Matrix (Fin n) (Fin n) ℝ :=
    (u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec u u
  have hcovMat : covMat.PosSemidef := posSemidef_dotProduct_smul_one_add_vecMulVec u
  have : IsGaussian (P.map X) := hgauss.isGaussian_map
  refine IsGaussian.ext ?_ ?_
  · rw [integral_map hgauss.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq, integral_id_multivariateGaussian]
    ext i
    have hint_X : Integrable X P := hgauss.integrable
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, X ω ∂P) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_X]
    change ∫ ω, ∑ j : Fin n, G ω i j * u j ∂P = 0
    rw [integral_finsetSum _ fun j _ ↦ (hG.integrable_apply i j).mul_const (u j)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_mul_const, hG.integral_apply, zero_mul]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hcovMat]
    have hbasis : ∀ (k : Fin n) (x : EuclideanSpace ℝ (Fin n)),
        ⟪((EuclideanSpace.basisFun (Fin n) ℝ).toBasis k), x⟫ = x k := by
      intro k x; simp [PiLp.inner_apply]
    have heval_cov : covarianceBilin (P.map X)
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j) =
        cov[fun ω ↦ (G ω *ᵥ u) i, fun ω ↦ (G ω *ᵥ u) j; P] := by
      rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) hgauss.aemeasurable]
      simp_rw [Function.comp_def, hbasis]
    have hcov_calc : cov[fun ω ↦ (G ω *ᵥ u) i, fun ω ↦ (G ω *ᵥ u) j; P] =
        (u ⬝ᵥ u) * (if i = j then 1 else 0) + u i * u j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [covariance_fun_sum_fun_sum (fun a ↦ (hG.memLp_apply i a (by simp)).mul_const _)
          (fun b ↦ (hG.memLp_apply j b (by simp)).mul_const _)]
      have hterm : ∀ a b : Fin n,
          cov[fun ω ↦ G ω i a * u a, fun ω ↦ G ω j b * u b; P] =
            u a * u b * ((if i = j ∧ a = b then 1 else 0) + (if i = b ∧ a = j then 1 else 0)) := by
        intro a b; rw [covariance_mul_const_left, covariance_mul_const_right, hG.covariance_apply]
        ring
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin n, ∑ b : Fin n,
          u a * u b * (if i = j ∧ a = b then (1 : ℝ) else 0)) =
          (u ⬝ᵥ u) * (if i = j then 1 else 0) := by
        by_cases hij : i = j
        · subst hij; simp [dotProduct]
        · simp [hij]
      have h2 : (∑ a : Fin n, ∑ b : Fin n,
          u a * u b * (if i = b ∧ a = j then (1 : ℝ) else 0)) = u i * u j := by
        have hinner : ∀ a : Fin n,
            (∑ b : Fin n, u a * u b * (if i = b ∧ a = j then (1 : ℝ) else 0)) =
              if a = j then u j * u i else 0 := by
          intro a; by_cases haj : a = j <;> simp [haj]
        simp_rw [hinner]; simp [mul_comm]
      rw [h1, h2]; simp only [dotProduct]
    have hrhs : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i ⬝ᵥ
        covMat *ᵥ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j =
        (u ⬝ᵥ u) * (if i = j then 1 else 0) + u i * u j := by
      simp [covMat, Matrix.one_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm]
    rw [heval_cov, hcov_calc, hrhs]

/-- Scaled deterministic matrix-vector projection law `WithLp.toLp 2 ((c • G ω) *ᵥ u)` for any
real scalar `c : ℝ`. -/
theorem IsGOEMatrix.hasLaw_smul_mulVec (hG : IsGOEMatrix G P) (c : ℝ) (u : Fin n → ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ((c • G ω) *ᵥ u))
      (multivariateGaussian 0
        (c ^ 2 • ((u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec u u))) P := by
  have hfn : (fun ω ↦ WithLp.toLp 2 ((c • G ω) *ᵥ u)) =
      fun ω ↦ WithLp.toLp 2 (G ω *ᵥ (c • u)) := by
    funext ω; ext i; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hcov : ((c • u) ⬝ᵥ (c • u)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      Matrix.vecMulVec (c • u) (c • u) =
      c ^ 2 • ((u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec u u) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct]
    simp_rw [show ∀ x : Fin n, c * u x * (c * u x) = c ^ 2 * (u x * u x) from fun x ↦ by ring,
      ← Finset.mul_sum]
    ring
  rw [hfn, ← hcov]
  exact hG.hasLaw_mulVec (c • u)

/-- Scaled deterministic matrix-vector projection law `c • WithLp.toLp 2 (G ω *ᵥ u)` for any
real scalar `c : ℝ`. -/
theorem IsGOEMatrix.hasLaw_smul_toLp_mulVec (hG : IsGOEMatrix G P) (c : ℝ) (u : Fin n → ℝ) :
    HasLaw (fun ω ↦ c • WithLp.toLp 2 (G ω *ᵥ u))
      (multivariateGaussian 0
        (c ^ 2 • ((u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec u u))) P := by
  have hfn : (fun ω ↦ c • WithLp.toLp 2 (G ω *ᵥ u)) =
      fun ω ↦ WithLp.toLp 2 ((c • G ω) *ᵥ u) := by
    funext ω; ext i; simp [Matrix.smul_mulVec]
  rw [hfn]
  exact hG.hasLaw_smul_mulVec c u

/-- Normalized GOE linear projection law `WithLp.toLp 2 (((1 / √n) • G ω) *ᵥ u)`. -/
theorem IsGOEMatrix.hasLaw_inv_sqrt_smul_mulVec (hG : IsGOEMatrix G P) (u : Fin n → ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (((1 / Real.sqrt (n : ℝ)) • G ω) *ᵥ u))
      (multivariateGaussian 0
        ((1 / (n : ℝ)) •
          ((u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec u u))) P := by
  have hsq : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simpa only [hsq] using hG.hasLaw_smul_mulVec (1 / Real.sqrt (n : ℝ)) u

/-- Normalized GOE linear projection law `(1 / √n) • WithLp.toLp 2 (G ω *ᵥ u)`. -/
theorem IsGOEMatrix.hasLaw_inv_sqrt_smul_toLp_mulVec (hG : IsGOEMatrix G P) (u : Fin n → ℝ) :
    HasLaw (fun ω ↦ (1 / Real.sqrt (n : ℝ)) • WithLp.toLp 2 (G ω *ᵥ u))
      (multivariateGaussian 0
        ((1 / (n : ℝ)) •
          ((u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec u u))) P := by
  have hsq : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simpa only [hsq] using hG.hasLaw_smul_toLp_mulVec (1 / Real.sqrt (n : ℝ)) u

end LinearProjection

/-! ### 3. Orthogonal GOE independence and Gaussian conditioning -/

section OrthogonalIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
  {P : Measure Ω}

/-- Explicit cross-covariance identity between a congruence block `(Vᵀ * G * V) a b` and a
matrix-vector projection `(G *ᵥ u) j`:
`cov[(Vᵀ * G * V) a b, (G *ᵥ u) j] = V j a * (Vᵀ *ᵥ u) b + V j b * (Vᵀ *ᵥ u) a`. -/
theorem IsGOEMatrix.covariance_transpose_mul_mul_mulVec (hG : IsGOEMatrix G P) {κ : Type*}
    (V : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (a b : κ) (j : Fin n) :
    cov[fun ω ↦ (Vᵀ * G ω * V) a b, fun ω ↦ (G ω *ᵥ u) j; P] =
      V j a * (Vᵀ *ᵥ u) b + V j b * (Vᵀ *ᵥ u) a := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hL : (fun ω ↦ (Vᵀ * G ω * V) a b) =
      fun ω ↦ ∑ p : Fin n × Fin n, V p.1 a * V p.2 b * G ω p.1 p.2 := by
    funext ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hR : (fun ω ↦ (G ω *ᵥ u) j) = fun ω ↦ ∑ m : Fin n, u m * G ω j m := by
    funext ω; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hmemL : ∀ p : Fin n × Fin n,
      MemLp (fun ω ↦ V p.1 a * V p.2 b * G ω p.1 p.2) 2 P :=
    fun p ↦ (hG.memLp_apply p.1 p.2 (by simp)).const_mul _
  have hmemR : ∀ m : Fin n, MemLp (fun ω ↦ u m * G ω j m) 2 P :=
    fun m ↦ (hG.memLp_apply j m (by simp)).const_mul _
  have hcov_sum := covariance_fun_sum_fun_sum hmemL hmemR
  have hterm : ∀ (p : Fin n × Fin n) (m : Fin n),
      cov[fun ω ↦ V p.1 a * V p.2 b * G ω p.1 p.2, fun ω ↦ u m * G ω j m; P] =
        V p.1 a * V p.2 b * u m *
          ((if p.1 = j ∧ p.2 = m then 1 else 0) + (if p.1 = m ∧ p.2 = j then 1 else 0)) := by
    intro p m; rw [covariance_const_mul_left, covariance_const_mul_right, hG.covariance_apply]
    ring
  have h1 : (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
      V k a * V l b * u m * (if k = j ∧ l = m then (1 : ℝ) else 0)) =
      V j a * (Vᵀ *ᵥ u) b := by
    have hk : ∀ k : Fin n,
        (∑ l : Fin n, ∑ m : Fin n,
          V k a * V l b * u m * (if k = j ∧ l = m then (1 : ℝ) else 0)) =
          if k = j then V j a * (Vᵀ *ᵥ u) b else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      · simp [hkj]
    simp_rw [hk]; simp
  have h2 : (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
      V k a * V l b * u m * (if k = m ∧ l = j then (1 : ℝ) else 0)) =
      V j b * (Vᵀ *ᵥ u) a := by
    have hk : ∀ k : Fin n,
        (∑ l : Fin n, ∑ m : Fin n,
          V k a * V l b * u m * (if k = m ∧ l = j then (1 : ℝ) else 0)) =
          V j b * (Vᵀ a k * u k) := by
      intro k
      have hl : ∀ l : Fin n,
          (∑ m : Fin n, V k a * V l b * u m * (if k = m ∧ l = j then (1 : ℝ) else 0)) =
            if l = j then V j b * (Vᵀ a k * u k) else 0 := by
        intro l
        by_cases hlj : l = j
        · subst hlj; simp [eq_comm]; ring
        · simp [hlj]
      simp_rw [hl]; simp
    simp_rw [hk, ← Finset.mul_sum]; simp [Matrix.mulVec, dotProduct]
  calc
    cov[fun ω ↦ (Vᵀ * G ω * V) a b, fun ω ↦ (G ω *ᵥ u) j; P]
        = cov[fun ω ↦ ∑ p : Fin n × Fin n, V p.1 a * V p.2 b * G ω p.1 p.2,
            fun ω ↦ ∑ m : Fin n, u m * G ω j m; P] := by rw [hL, hR]
    _ = ∑ p : Fin n × Fin n, ∑ m : Fin n,
          cov[fun ω ↦ V p.1 a * V p.2 b * G ω p.1 p.2, fun ω ↦ u m * G ω j m; P] := hcov_sum
    _ = (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
            V k a * V l b * u m * (if k = j ∧ l = m then (1 : ℝ) else 0)) +
          (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
            V k a * V l b * u m * (if k = m ∧ l = j then (1 : ℝ) else 0)) := by
          simp_rw [hterm, mul_add, Fintype.sum_prod_type, Finset.sum_add_distrib]
    _ = V j a * (Vᵀ *ᵥ u) b + V j b * (Vᵀ *ᵥ u) a := by rw [h1, h2]

/-- Orthogonal GOE conditioning (vector-family form): if `G` is GOE under `P` and `Vᵀ *ᵥ u i = 0`
for every `i : ι`, then `Vᵀ * G * V` and `i ↦ G *ᵥ u i` are independent under `P`. -/
theorem IsGOEMatrix.indepFun_mul_mul_of_transpose_mulVec_eq_zero {ι κ : Type*} [Finite ι]
    [Finite κ] (hG : IsGOEMatrix G P) {u : ι → Fin n → ℝ} {V : Matrix (Fin n) κ ℝ}
    (huV : ∀ i, Vᵀ *ᵥ u i = 0) :
    IndepFun (fun ω ↦ Vᵀ * G ω * V) (fun ω i ↦ G ω *ᵥ u i) P := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (κ × κ → ℝ) × (ι × Fin n → ℝ) :=
    { toFun := fun M ↦ (fun p ↦ (Vᵀ * M * V) p.1 p.2, fun q ↦ (M *ᵥ u q.1) q.2)
      map_add' := fun A B ↦ by ext <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
      map_smul' := fun c A ↦ by
        ext <;> simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec] }
  have hgauss : HasGaussianLaw
      (fun ω ↦ (fun p : κ × κ ↦ (Vᵀ * G ω * V) p.1 p.2,
        fun q : ι × Fin n ↦ (G ω *ᵥ u q.1) q.2)) P := hG.hasGaussianLaw_linearMap T
  have hind := hgauss.indepFun_of_covariance_eval fun (p : κ × κ) (q : ι × Fin n) ↦ by
    rw [hG.covariance_transpose_mul_mul_mulVec V (u q.1) p.1 p.2 q.2, huV q.1]; simp
  let φ : (κ × κ → ℝ) → Matrix κ κ ℝ := fun f a b ↦ f (a, b)
  let ψ : (ι × Fin n → ℝ) → (ι → Fin n → ℝ) := fun g i j ↦ g (i, j)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (a, b)
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  exact hind.comp hφ hψ

/-- Scalar-scaled orthogonal GOE conditioning (vector-family form) for `c • G`. -/
theorem IsGOEMatrix.indepFun_smul_mul_mul_of_transpose_mulVec_eq_zero {ι κ : Type*} [Finite ι]
    [Finite κ] (hG : IsGOEMatrix G P) (c : ℝ) {u : ι → Fin n → ℝ}
    {V : Matrix (Fin n) κ ℝ} (huV : ∀ i, Vᵀ *ᵥ u i = 0) :
    IndepFun (fun ω ↦ Vᵀ * (c • G ω) * V) (fun ω i ↦ (c • G ω) *ᵥ u i) P := by
  have hind := hG.indepFun_mul_mul_of_transpose_mulVec_eq_zero huV
  let φ : Matrix κ κ ℝ → Matrix κ κ ℝ := fun A ↦ c • A
  let ψ : (ι → Fin n → ℝ) → (ι → Fin n → ℝ) := fun f i ↦ c • f i
  have hφ : Measurable φ := measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
    measurable_const.mul ((measurable_pi_apply b).comp (measurable_pi_apply a))
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have h1 : φ ∘ (fun ω ↦ Vᵀ * G ω * V) = fun ω ↦ Vᵀ * (c • G ω) * V := by
    funext ω; simp [φ, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : ψ ∘ (fun ω i ↦ G ω *ᵥ u i) = fun ω i ↦ (c • G ω) *ᵥ u i := by
    funext ω i; simp [ψ, Matrix.smul_mulVec]
  simpa only [h1, h2] using hind.comp hφ hψ

/-- Normalized `(1 / √n) • G` orthogonal GOE conditioning (vector-family form). -/
theorem IsGOEMatrix.indepFun_inv_sqrt_smul_mul_mul_of_transpose_mulVec_eq_zero {ι κ : Type*}
    [Finite ι] [Finite κ] (hG : IsGOEMatrix G P) {u : ι → Fin n → ℝ}
    {V : Matrix (Fin n) κ ℝ} (huV : ∀ i, Vᵀ *ᵥ u i = 0) :
    IndepFun (fun ω ↦ Vᵀ * ((1 / Real.sqrt (n : ℝ)) • G ω) * V)
      (fun ω i ↦ ((1 / Real.sqrt (n : ℝ)) • G ω) *ᵥ u i) P :=
  hG.indepFun_smul_mul_mul_of_transpose_mulVec_eq_zero (1 / Real.sqrt (n : ℝ)) huV

/-- Single-vector orthogonal GOE conditioning: if `Vᵀ *ᵥ u = 0`, then `Vᵀ * G * V` and `G *ᵥ u`
are independent under `P`. -/
theorem IsGOEMatrix.indepFun_mul_mul_mulVec_of_transpose_mulVec_eq_zero {κ : Type*} [Finite κ]
    (hG : IsGOEMatrix G P) {u : Fin n → ℝ} {V : Matrix (Fin n) κ ℝ} (huV : Vᵀ *ᵥ u = 0) :
    IndepFun (fun ω ↦ Vᵀ * G ω * V) (fun ω ↦ G ω *ᵥ u) P :=
  (hG.indepFun_mul_mul_of_transpose_mulVec_eq_zero (u := fun _ : Unit ↦ u) (fun _ ↦ huV)).comp
    measurable_id (measurable_pi_apply ())

/-- Normalized `(1 / √n) • G` single-vector orthogonal GOE conditioning. -/
theorem IsGOEMatrix.indepFun_inv_sqrt_smul_mul_mul_mulVec_of_transpose_mulVec_eq_zero {κ : Type*}
    [Finite κ] (hG : IsGOEMatrix G P) {u : Fin n → ℝ} {V : Matrix (Fin n) κ ℝ}
    (huV : Vᵀ *ᵥ u = 0) :
    IndepFun (fun ω ↦ Vᵀ * ((1 / Real.sqrt (n : ℝ)) • G ω) * V)
      (fun ω ↦ ((1 / Real.sqrt (n : ℝ)) • G ω) *ᵥ u) P :=
  (hG.indepFun_inv_sqrt_smul_mul_mul_of_transpose_mulVec_eq_zero
    (u := fun _ : Unit ↦ u) (fun _ ↦ huV)).comp measurable_id (measurable_pi_apply ())

/-- Matrix-block orthogonal GOE conditioning: if `Vᵀ * U = 0`, then `Vᵀ * G * V` and `G * U` are
independent under `P`. -/
theorem IsGOEMatrix.indepFun_mul_mul_of_transpose_mul_eq_zero {ι κ : Type*} [Finite ι]
    [Finite κ] (hG : IsGOEMatrix G P) {U : Matrix (Fin n) ι ℝ} {V : Matrix (Fin n) κ ℝ}
    (hVU : Vᵀ * U = 0) :
    IndepFun (fun ω ↦ Vᵀ * G ω * V) (fun ω ↦ G ω * U) P := by
  let u : ι → Fin n → ℝ := fun i j ↦ U j i
  have huV : ∀ i, Vᵀ *ᵥ u i = 0 := by
    intro i; ext a
    have hentry := congrFun (congrFun hVU a) i
    simpa [u, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hentry
  have hind := hG.indepFun_mul_mul_of_transpose_mulVec_eq_zero huV
  let ψ : (ι → Fin n → ℝ) → Matrix (Fin n) ι ℝ := fun f j i ↦ f i j
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hfn : ψ ∘ (fun ω i ↦ G ω *ᵥ u i) = fun ω ↦ G ω * U := by
    funext ω; ext j i; rfl
  simpa only [Function.id_comp, hfn] using hind.comp measurable_id hψ

/-- Scalar-scaled matrix-block orthogonal GOE conditioning for `c • G`. -/
theorem IsGOEMatrix.indepFun_smul_mul_mul_of_transpose_mul_eq_zero {ι κ : Type*} [Finite ι]
    [Finite κ] (hG : IsGOEMatrix G P) (c : ℝ) {U : Matrix (Fin n) ι ℝ}
    {V : Matrix (Fin n) κ ℝ} (hVU : Vᵀ * U = 0) :
    IndepFun (fun ω ↦ Vᵀ * (c • G ω) * V) (fun ω ↦ (c • G ω) * U) P := by
  have hind := hG.indepFun_mul_mul_of_transpose_mul_eq_zero hVU
  let φ : Matrix κ κ ℝ → Matrix κ κ ℝ := fun A ↦ c • A
  let ψ : Matrix (Fin n) ι ℝ → Matrix (Fin n) ι ℝ := fun A ↦ c • A
  have hφ : Measurable φ := measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
    measurable_const.mul ((measurable_pi_apply b).comp (measurable_pi_apply a))
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply j))
  have h1 : φ ∘ (fun ω ↦ Vᵀ * G ω * V) = fun ω ↦ Vᵀ * (c • G ω) * V := by
    funext ω; simp [φ, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : ψ ∘ (fun ω ↦ G ω * U) = fun ω ↦ (c • G ω) * U := by
    funext ω; simp [ψ, Matrix.smul_mul]
  simpa only [h1, h2] using hind.comp hφ hψ

/-- Normalized `(1 / √n) • G` matrix-block orthogonal GOE conditioning. -/
theorem IsGOEMatrix.indepFun_inv_sqrt_smul_mul_mul_of_transpose_mul_eq_zero {ι κ : Type*}
    [Finite ι] [Finite κ] (hG : IsGOEMatrix G P) {U : Matrix (Fin n) ι ℝ}
    {V : Matrix (Fin n) κ ℝ} (hVU : Vᵀ * U = 0) :
    IndepFun (fun ω ↦ Vᵀ * ((1 / Real.sqrt (n : ℝ)) • G ω) * V)
      (fun ω ↦ ((1 / Real.sqrt (n : ℝ)) • G ω) * U) P :=
  hG.indepFun_smul_mul_mul_of_transpose_mul_eq_zero (1 / Real.sqrt (n : ℝ)) hVU

end OrthogonalIndependence

/-! ### 4. Second-moment identity and vanishing bilinear projections -/

section BilinearProjection

/-- Algebraic entrywise expansion of `∑ a, ∑ b, ((Uᵀ * M * V) a b) ^ 2`. -/
private lemma frobeniusSq_transpose_mul_mul_expand {n : ℕ} {p q : Type*} [Fintype p]
    [Fintype q] (U : Matrix (Fin n) p ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) q ℝ) :
    (∑ a : p, ∑ b : q, ((Uᵀ * M * V) a b) ^ 2) =
      ∑ a : p, ∑ b : q, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (U i a * V j b * U k a * V l b) * (M i j * M k l) := by
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm : (Uᵀ * M * V) a b = ∑ i : Fin n, ∑ j : Fin n, U i a * V j b * M i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hterm, sq]; simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring

/-- Collapsing the six-fold sum over `p, q, Fin n` into a single finite product sum. -/
private lemma sum_six_eq_sum_prod {n : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    (f : p → q → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ a : p, ∑ b : q, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f a b i j k l) =
      ∑ x : (p × q) × (Fin n × Fin n) × (Fin n × Fin n),
        f x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by
  symm; simp_rw [Fintype.sum_prod_type]

/-- Algebraic second-moment evaluation when `M i j * M k l` is replaced by the GOE covariance
kernel `δ_{i,k} δ_{j,l} + δ_{i,l} δ_{j,k}`. -/
private lemma goe_frobeniusSq_second_moment_alg {n : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    (U : Matrix (Fin n) p ℝ) (V : Matrix (Fin n) q ℝ) :
    (∑ a : p, ∑ b : q, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (U i a * V j b * U k a * V l b) *
          ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then 1 else 0))) =
      (∑ i : Fin n, ∑ a : p, U i a ^ 2) * (∑ j : Fin n, ∑ b : q, V j b ^ 2) +
        ∑ a : p, ∑ b : q, (Uᵀ * V) a b ^ 2 := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ a : p, ∑ b : q, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (U i a * V j b * U k a * V l b) * (if i = k ∧ j = l then (1 : ℝ) else 0)) =
      (∑ i : Fin n, ∑ a : p, U i a ^ 2) * (∑ j : Fin n, ∑ b : q, V j b ^ 2) := by
    have hk : ∀ (a : p) (b : q) (i j k : Fin n),
        (∑ l : Fin n, (U i a * V j b * U k a * V l b) *
          (if i = k ∧ j = l then (1 : ℝ) else 0)) =
          if k = i then U i a ^ 2 * V j b ^ 2 else 0 := by
      intro a b i j k
      by_cases hki : k = i
      · subst hki; simp [sq]; ring
      · have hik : i ≠ k := Ne.symm hki; simp [hki, hik]
    simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul_sum]
    rw [Finset.sum_comm (f := fun i a ↦ U i a ^ 2),
      Finset.sum_comm (f := fun j b ↦ V j b ^ 2)]
  have h2 : (∑ a : p, ∑ b : q, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (U i a * V j b * U k a * V l b) * (if i = l ∧ j = k then (1 : ℝ) else 0)) =
      ∑ a : p, ∑ b : q, (Uᵀ * V) a b ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hk : ∀ (i j k : Fin n),
        (∑ l : Fin n, (U i a * V j b * U k a * V l b) *
          (if i = l ∧ j = k then (1 : ℝ) else 0)) =
          if k = j then (U i a * V i b) * (U j a * V j b) else 0 := by
      intro i j k
      by_cases hkj : k = j
      · subst hkj; simp [eq_comm]; ring
      · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]
    simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; simp [Matrix.mul_apply, sq]
  rw [h1, h2]

/-- Cauchy-Schwarz inequality bounding `∑ a, ∑ b, (Uᵀ * V) a b ^ 2` by the product of squared
Frobenius norms `(∑ i, ∑ a, U i a ^ 2) * (∑ j, ∑ b, V j b ^ 2)`. -/
private lemma sum_sq_transpose_mul_le {n : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    (U : Matrix (Fin n) p ℝ) (V : Matrix (Fin n) q ℝ) :
    (∑ a : p, ∑ b : q, (Uᵀ * V) a b ^ 2) ≤
      (∑ i : Fin n, ∑ a : p, U i a ^ 2) * (∑ j : Fin n, ∑ b : q, V j b ^ 2) := by
  have hcs (a : p) (b : q) :
      (Uᵀ * V) a b ^ 2 ≤ (∑ i : Fin n, U i a ^ 2) * (∑ j : Fin n, V j b ^ 2) := by
    simpa [Matrix.mul_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ U i a) (fun i ↦ V i b)
  calc
    ∑ a : p, ∑ b : q, (Uᵀ * V) a b ^ 2
        ≤ ∑ a : p, ∑ b : q, (∑ i : Fin n, U i a ^ 2) * (∑ j : Fin n, V j b ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hcs a b
    _ = (∑ a : p, ∑ i : Fin n, U i a ^ 2) * (∑ b : q, ∑ j : Fin n, V j b ^ 2) := by
          rw [Finset.sum_mul_sum]
    _ = (∑ i : Fin n, ∑ a : p, U i a ^ 2) * (∑ j : Fin n, ∑ b : q, V j b ^ 2) := by
          rw [Finset.sum_comm (f := fun a i ↦ U i a ^ 2),
            Finset.sum_comm (f := fun b j ↦ V j b ^ 2)]

/-- Frobenius-norm truncation of a real matrix at threshold `B`, setting the matrix to `0`
when `∑ i, ∑ a, A i a ^ 2 > B ^ 2`. -/
private def truncFrobMat {n : ℕ} {p : Type*} [Fintype p] (B : ℝ) (A : Matrix (Fin n) p ℝ) :
    Matrix (Fin n) p ℝ :=
  if ∑ i : Fin n, ∑ a : p, A i a ^ 2 ≤ B ^ 2 then A else 0

private lemma measurable_truncFrobMat {n : ℕ} {p : Type*} [Fintype p] (B : ℝ) :
    Measurable (truncFrobMat (n := n) (p := p) B) := by
  have hsum : Measurable fun A : Matrix (Fin n) p ℝ ↦ ∑ i : Fin n, ∑ a : p, A i a ^ 2 := by
    fun_prop
  exact Measurable.ite (measurableSet_le hsum measurable_const) measurable_id measurable_const

private lemma truncFrobMat_sum_sq_le {n : ℕ} {p : Type*} [Fintype p] (B : ℝ)
    (A : Matrix (Fin n) p ℝ) :
    ∑ i : Fin n, ∑ a : p, truncFrobMat B A i a ^ 2 ≤ B ^ 2 := by
  unfold truncFrobMat; split_ifs with h <;> simp [h, sq_nonneg B]

private lemma truncFrobMat_eq_self {n : ℕ} {p : Type*} [Fintype p] {B : ℝ}
    {A : Matrix (Fin n) p ℝ} (hA : Real.sqrt (∑ i : Fin n, ∑ a : p, A i a ^ 2) ≤ B) :
    truncFrobMat B A = A := by
  unfold truncFrobMat
  rw [ite_eq_left_iff]
  intro hnot; exfalso; apply hnot
  calc
    ∑ i : Fin n, ∑ a : p, A i a ^ 2
        = Real.sqrt (∑ i : Fin n, ∑ a : p, A i a ^ 2) ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2

private lemma entry_sq_le_frobSq {n : ℕ} {ι : Type*} [Fintype ι] (A : Matrix (Fin n) ι ℝ)
    (r : Fin n) (c : ι) :
    A r c ^ 2 ≤ ∑ r' : Fin n, ∑ c' : ι, A r' c' ^ 2 :=
  (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))

/-- Entrywise bound on a product of four matrix entries by the product of the squared Frobenius
norms. -/
private lemma abs_four_mul_le_frobSq_mul {n : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    (U : Matrix (Fin n) p ℝ) (V : Matrix (Fin n) q ℝ) (i j k l : Fin n) (a : p) (b : q) :
    |U i a * V j b * U k a * V l b| ≤
      (∑ i' : Fin n, ∑ a' : p, U i' a' ^ 2) * (∑ j' : Fin n, ∑ b' : q, V j' b' ^ 2) := by
  have hU : |U i a * U k a| ≤ ∑ i' : Fin n, ∑ a' : p, U i' a' ^ 2 := by
    have h1 := entry_sq_le_frobSq U i a
    have h2 := entry_sq_le_frobSq U k a
    have hmul : 2 * |U i a * U k a| ≤ U i a ^ 2 + U k a ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|U i a| - |U k a|), sq_abs (U i a), sq_abs (U k a)]
    linarith
  have hV : |V j b * V l b| ≤ ∑ j' : Fin n, ∑ b' : q, V j' b' ^ 2 := by
    have h1 := entry_sq_le_frobSq V j b
    have h2 := entry_sq_le_frobSq V l b
    have hmul : 2 * |V j b * V l b| ≤ V j b ^ 2 + V l b ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|V j b| - |V l b|), sq_abs (V j b), sq_abs (V l b)]
    linarith
  have heq : |U i a * V j b * U k a * V l b| = |U i a * U k a| * |V j b * V l b| := by
    rw [← abs_mul]; congr 1; ring
  rw [heq]
  exact mul_le_mul hU hV (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Integrability of any four-entry monomial `U ω i a * V ω j b * U ω k a * V ω l b` dominated by
the integrable product `‖U‖_F^2 * ‖V‖_F^2`. -/
private lemma goe_four_entry_left_integrable {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p]
    [Fintype q] {n : ℕ} {P : Measure Ω} {U : Ω → Matrix (Fin n) p ℝ}
    {V : Ω → Matrix (Fin n) q ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hUV_int : Integrable (fun ω ↦
      (∑ i : Fin n, ∑ a : p, U ω i a ^ 2) * (∑ j : Fin n, ∑ b : q, V ω j b ^ 2)) P)
    (a : p) (b : q) (i j k l : Fin n) :
    Integrable (fun ω ↦ U ω i a * V ω j b * U ω k a * V ω l b) P := by
  let φ : Matrix (Fin n) p ℝ × Matrix (Fin n) q ℝ → ℝ :=
    fun uv ↦ uv.1 i a * uv.2 j b * uv.1 k a * uv.2 l b
  have hφ : Measurable φ := by fun_prop
  refine hUV_int.mono (hφ.comp_aemeasurable (hU.prodMk hV)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ (∑ i' : Fin n, ∑ a' : p, U ω i' a' ^ 2) *
      (∑ j' : Fin n, ∑ b' : q, V ω j' b' ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc
    ‖U ω i a * V ω j b * U ω k a * V ω l b‖
        = |U ω i a * V ω j b * U ω k a * V ω l b| := Real.norm_eq_abs _
    _ ≤ (∑ i' : Fin n, ∑ a' : p, U ω i' a' ^ 2) * (∑ j' : Fin n, ∑ b' : q, V ω j' b' ^ 2) :=
          abs_four_mul_le_frobSq_mul (U ω) (V ω) i j k l a b
    _ = ‖(∑ i' : Fin n, ∑ a' : p, U ω i' a' ^ 2) *
          (∑ j' : Fin n, ∑ b' : q, V ω j' b' ^ 2)‖ := (Real.norm_of_nonneg hnn).symm

/-- Random-matrix second-moment integrability when `(U, V)` is independent of a GOE matrix `G`
and `‖U‖_F^2 * ‖V‖_F^2` is integrable. -/
theorem IsGOEMatrix.integrable_frobeniusSq_transpose_mul_mul {Ω p q : Type*} [MeasurableSpace Ω]
    [Fintype p] [Fintype q] {n : ℕ} {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    {U : Ω → Matrix (Fin n) p ℝ} {V : Ω → Matrix (Fin n) q ℝ}
    (hG : IsGOEMatrix G P) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : IndepFun (fun ω ↦ (U ω, V ω)) G P)
    (hUV_int : Integrable (fun ω ↦
      (∑ i : Fin n, ∑ a : p, U ω i a ^ 2) * (∑ j : Fin n, ∑ b : q, V ω j b ^ 2)) P) :
    Integrable (fun ω ↦ ∑ a : p, ∑ b : q, ((U ω)ᵀ * G ω * V ω) a b ^ 2) P := by
  simp_rw [frobeniusSq_transpose_mul_mul_expand, sum_six_eq_sum_prod]
  refine integrable_finsetSum _ fun x _ ↦ ?_
  let φ : Matrix (Fin n) p ℝ × Matrix (Fin n) q ℝ → ℝ :=
    fun uv ↦ uv.1 x.2.1.1 x.1.1 * uv.2 x.2.1.2 x.1.2 * uv.1 x.2.2.1 x.1.1 * uv.2 x.2.2.2 x.1.2
  let ψ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ M x.2.1.1 x.2.1.2 * M x.2.2.1 x.2.2.2
  exact (hind.comp (by fun_prop : Measurable φ) (by fun_prop : Measurable ψ)).integrable_mul
    (goe_four_entry_left_integrable hU hV hUV_int x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    (hG.integrable_mul x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)

/-- Exact random-matrix second-moment identity when `(U, V)` is independent of a GOE matrix `G`
and `‖U‖_F^2 * ‖V‖_F^2` is integrable:
`∫ ω, ‖(U ω)ᵀ * G ω * V ω‖_F^2 ∂P = ∫ ω, (‖U ω‖_F^2 * ‖V ω‖_F^2 + ‖(U ω)ᵀ * V ω‖_F^2) ∂P`. -/
theorem IsGOEMatrix.integral_frobeniusSq_transpose_mul_mul_of_indepFun {Ω p q : Type*}
    [MeasurableSpace Ω] [Fintype p] [Fintype q] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    {U : Ω → Matrix (Fin n) p ℝ} {V : Ω → Matrix (Fin n) q ℝ}
    (hG : IsGOEMatrix G P) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : IndepFun (fun ω ↦ (U ω, V ω)) G P)
    (hUV_int : Integrable (fun ω ↦
      (∑ i : Fin n, ∑ a : p, U ω i a ^ 2) * (∑ j : Fin n, ∑ b : q, V ω j b ^ 2)) P) :
    ∫ ω, ∑ a : p, ∑ b : q, ((U ω)ᵀ * G ω * V ω) a b ^ 2 ∂P =
      ∫ ω, ((∑ i : Fin n, ∑ a : p, U ω i a ^ 2) * (∑ j : Fin n, ∑ b : q, V ω j b ^ 2) +
        ∑ a : p, ∑ b : q, ((U ω)ᵀ * V ω) a b ^ 2) ∂P := by
  let L : (p × q) × (Fin n × Fin n) × (Fin n × Fin n) → Ω → ℝ :=
    fun x ω ↦ U ω x.2.1.1 x.1.1 * V ω x.2.1.2 x.1.2 * U ω x.2.2.1 x.1.1 * V ω x.2.2.2 x.1.2
  let K : (Fin n × Fin n) × (Fin n × Fin n) → ℝ :=
    fun r ↦ (if r.1.1 = r.2.1 ∧ r.1.2 = r.2.2 then (1 : ℝ) else 0) +
      (if r.1.1 = r.2.2 ∧ r.1.2 = r.2.1 then 1 else 0)
  have hL_int : ∀ x, Integrable (L x) P := fun x ↦
    goe_four_entry_left_integrable hU hV hUV_int x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
  have hprod_int : ∀ x,
      Integrable (fun ω ↦ L x ω * (G ω x.2.1.1 x.2.1.2 * G ω x.2.2.1 x.2.2.2)) P := by
    intro x
    let φ : Matrix (Fin n) p ℝ × Matrix (Fin n) q ℝ → ℝ :=
      fun uv ↦ uv.1 x.2.1.1 x.1.1 * uv.2 x.2.1.2 x.1.2 * uv.1 x.2.2.1 x.1.1 * uv.2 x.2.2.2 x.1.2
    let ψ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ M x.2.1.1 x.2.1.2 * M x.2.2.1 x.2.2.2
    exact (hind.comp (by fun_prop : Measurable φ) (by fun_prop : Measurable ψ)).integrable_mul
      (hL_int x) (hG.integrable_mul x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  have hterm_eq : ∀ x,
      ∫ ω, L x ω * (G ω x.2.1.1 x.2.1.2 * G ω x.2.2.1 x.2.2.2) ∂P =
        ∫ ω, L x ω * K x.2 ∂P := by
    intro x
    let φ : Matrix (Fin n) p ℝ × Matrix (Fin n) q ℝ → ℝ :=
      fun uv ↦ uv.1 x.2.1.1 x.1.1 * uv.2 x.2.1.2 x.1.2 * uv.1 x.2.2.1 x.1.1 * uv.2 x.2.2.2 x.1.2
    let ψ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ M x.2.1.1 x.2.1.2 * M x.2.2.1 x.2.2.2
    have hind_x := hind.comp (by fun_prop : Measurable φ) (by fun_prop : Measurable ψ)
    have hmul : ∫ ω, L x ω * (G ω x.2.1.1 x.2.1.2 * G ω x.2.2.1 x.2.2.2) ∂P =
        (∫ ω, L x ω ∂P) * ∫ ω, G ω x.2.1.1 x.2.1.2 * G ω x.2.2.1 x.2.2.2 ∂P :=
      hind_x.integral_fun_mul_eq_mul_integral (hL_int x).aestronglyMeasurable
        (hG.integrable_mul x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2).aestronglyMeasurable
    rw [hmul, hG.integral_mul, ← integral_mul_const]
  simp_rw [frobeniusSq_transpose_mul_mul_expand, sum_six_eq_sum_prod]
  change ∫ ω, ∑ x, L x ω * (G ω x.2.1.1 x.2.1.2 * G ω x.2.2.1 x.2.2.2) ∂P = _
  rw [integral_finsetSum _ fun x _ ↦ hprod_int x]
  simp_rw [hterm_eq]
  rw [← integral_finsetSum _ fun x _ ↦ (hL_int x).mul_const (K x.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [L, K]
  have halg := goe_frobeniusSq_second_moment_alg (U ω) (V ω)
  rw [sum_six_eq_sum_prod] at halg
  exact halg

/-- Exact deterministic second-moment identity for bilinear GOE projections:
`∫ ω, ‖Uᵀ * G ω * V‖_F^2 ∂P = ‖U‖_F^2 * ‖V‖_F^2 + ‖Uᵀ * V‖_F^2`. -/
theorem goe_bilinear_frobenius_second_moment {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p]
    [Fintype q] {n : ℕ} {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (hG : IsGOEMatrix G P) (U : Matrix (Fin n) p ℝ) (V : Matrix (Fin n) q ℝ) :
    ∫ ω, ∑ a : p, ∑ b : q, ((Uᵀ * G ω * V) a b) ^ 2 ∂P =
      (∑ i : Fin n, ∑ a : p, U i a ^ 2) * (∑ j : Fin n, ∑ b : q, V j b ^ 2) +
        ∑ a : p, ∑ b : q, (Uᵀ * V) a b ^ 2 := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  simpa using hG.integral_frobeniusSq_transpose_mul_mul_of_indepFun
    (U := fun _ ↦ U) (V := fun _ ↦ V) aemeasurable_const aemeasurable_const
    (indepFun_const_left (U, V) G) (integrable_const _)

/-- Deterministic second-moment upper bound:
`∫ ω, ‖Uᵀ * G ω * V‖_F^2 ∂P ≤ 2 * ‖U‖_F^2 * ‖V‖_F^2`. -/
theorem goe_bilinear_frobenius_second_moment_le {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p]
    [Fintype q] {n : ℕ} {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (hG : IsGOEMatrix G P) (U : Matrix (Fin n) p ℝ) (V : Matrix (Fin n) q ℝ) :
    ∫ ω, ∑ a : p, ∑ b : q, ((Uᵀ * G ω * V) a b) ^ 2 ∂P ≤
      2 * (∑ i : Fin n, ∑ a : p, U i a ^ 2) * (∑ j : Fin n, ∑ b : q, V j b ^ 2) := by
  rw [goe_bilinear_frobenius_second_moment hG U V, two_mul, add_mul]
  linarith [sum_sq_transpose_mul_le U V]

/-- Random-matrix second-moment bound when `(U, V)` is independent of a GOE matrix `G` and
`‖U‖_F^2 * ‖V‖_F^2` is integrable:
`∫ ω, ‖(U ω)ᵀ * G ω * V ω‖_F^2 ∂P ≤ 2 * ∫ ω, ‖U ω‖_F^2 * ‖V ω‖_F^2 ∂P`. -/
theorem IsGOEMatrix.integral_frobeniusSq_transpose_mul_mul_le_of_indepFun {Ω p q : Type*}
    [MeasurableSpace Ω] [Fintype p] [Fintype q] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    {U : Ω → Matrix (Fin n) p ℝ} {V : Ω → Matrix (Fin n) q ℝ}
    (hG : IsGOEMatrix G P) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : IndepFun (fun ω ↦ (U ω, V ω)) G P)
    (hUV_int : Integrable (fun ω ↦
      (∑ i : Fin n, ∑ a : p, U ω i a ^ 2) * (∑ j : Fin n, ∑ b : q, V ω j b ^ 2)) P) :
    ∫ ω, ∑ a : p, ∑ b : q, ((U ω)ᵀ * G ω * V ω) a b ^ 2 ∂P ≤
      2 * ∫ ω, (∑ i : Fin n, ∑ a : p, U ω i a ^ 2) *
        (∑ j : Fin n, ∑ b : q, V ω j b ^ 2) ∂P := by
  have hsum_sq : Integrable (fun ω ↦ ∑ a : p, ∑ b : q, ((U ω)ᵀ * V ω) a b ^ 2) P := by
    let ψ : Matrix (Fin n) p ℝ × Matrix (Fin n) q ℝ → ℝ :=
      fun uv ↦ ∑ a : p, ∑ b : q, (uv.1ᵀ * uv.2) a b ^ 2
    have hψ : Measurable ψ := by fun_prop
    refine hUV_int.mono (hψ.comp_aemeasurable (hU.prodMk hV)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn1 : 0 ≤ ∑ a : p, ∑ b : q, ((U ω)ᵀ * V ω) a b ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ (∑ i : Fin n, ∑ a : p, U ω i a ^ 2) *
        (∑ j : Fin n, ∑ b : q, V ω j b ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      ‖∑ a : p, ∑ b : q, ((U ω)ᵀ * V ω) a b ^ 2‖
          = ∑ a : p, ∑ b : q, ((U ω)ᵀ * V ω) a b ^ 2 := Real.norm_of_nonneg hnn1
      _ ≤ (∑ i : Fin n, ∑ a : p, U ω i a ^ 2) * (∑ j : Fin n, ∑ b : q, V ω j b ^ 2) :=
            sum_sq_transpose_mul_le (U ω) (V ω)
      _ = ‖(∑ i : Fin n, ∑ a : p, U ω i a ^ 2) *
            (∑ j : Fin n, ∑ b : q, V ω j b ^ 2)‖ := (Real.norm_of_nonneg hnn2).symm
  rw [hG.integral_frobeniusSq_transpose_mul_mul_of_indepFun hU hV hind hUV_int,
    ← integral_const_mul]
  refine integral_mono (hUV_int.add hsum_sq) (hUV_int.const_mul 2) fun ω ↦ ?_
  have hle := sum_sq_transpose_mul_le (U ω) (V ω)
  linarith

/-- Helper identity for the squared normalized bilinear projection norm. -/
private lemma sq_inv_n_mul_sqrt_frobeniusSq {m : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    (hm : 0 < m) (U : Matrix (Fin m) p ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin m) q ℝ) :
    ((m : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
      (Uᵀ * ((1 / Real.sqrt (m : ℝ)) • G) * V) a b ^ 2)) ^ 2 =
      (m : ℝ)⁻¹ ^ 3 * ∑ a : p, ∑ b : q, (Uᵀ * G * V) a b ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmat : Uᵀ * ((1 / Real.sqrt (m : ℝ)) • G) * V =
      (1 / Real.sqrt (m : ℝ)) • (Uᵀ * G * V) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hsum_nonneg : 0 ≤ ∑ a : p, ∑ b : q, (Uᵀ * G * V) a b ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_scale : (∑ a : p, ∑ b : q, ((1 / Real.sqrt (m : ℝ)) • (Uᵀ * G * V)) a b ^ 2) =
      (m : ℝ)⁻¹ * ∑ a : p, ∑ b : q, (Uᵀ * G * V) a b ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [one_div, inv_pow, Real.sq_sqrt hm_pos.le]
  rw [hmat, hsum_scale, mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hm_pos.le) hsum_nonneg)]
  ring

private lemma rpow_three_fourths_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hx, ← Real.rpow_natCast x 3]
  norm_num

private lemma rpow_three_fourths_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 4 : ℝ)) ^ 2 = x ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma sqrt_div_rpow_three_fourths {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / x ^ (3 / 4 : ℝ) = x ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
  norm_num

/-- Helper: nonnegative `L¹` convergence to `0` implies convergence to `0` in probability via
Markov's inequality. -/
private lemma tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf_nn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ f n ω)
    (hf_int : ∀ᶠ n in atTop, Integrable (f n) P)
    (hf_lim : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let η : ℝ := if δ = ⊤ then 1 else δ.toReal
  have hη_pos : 0 < η := by
    by_cases htop : δ = ⊤ <;> simp [η, htop, ENNReal.toReal_pos, hδ.ne']
  have hη_le : ENNReal.ofReal η ≤ δ := by
    by_cases htop : δ = ⊤
    · simp [htop]
    · simp [η, htop, ENNReal.ofReal_toReal htop]
  have hlim_div : Tendsto (fun n ↦ (∫ ω, f n ω ∂P) / ε) atTop (𝓝 0) := by
    simpa only [zero_div] using hf_lim.div_const ε
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp ((hlim_div.eventually (gt_mem_nhds hη_pos)).and (hf_nn.and hf_int))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨hdiv, hnn, hint⟩
  have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hint ε
  have hreal : P.real {ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖} ≤ η := by
    have hset : {ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖} = {ω | ε ≤ f n ω} := by
      ext ω; simp [abs_of_nonneg (hnn ω)]
    rw [hset]
    exact ((le_div_iff₀' hε).mpr hm).trans hdiv.le
  calc
    P {ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖}
        = ENNReal.ofReal (P.real {ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hreal
    _ ≤ δ := hη_le

/-- Helper: if `f n ω ≥ 0` eventually and `f ^ 2 → 0` in measure, then `f → 0` in measure. -/
private lemma tendstoInMeasure_zero_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf_nn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ f n ω)
    (hf_sq : TendstoInMeasure P (fun n ω ↦ f n ω ^ 2) atTop 0) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hf_sq ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hf_sq (ε ^ 2) (sq_pos_of_pos hε)) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hf_nn] with n hnn
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  rw [Real.norm_of_nonneg (hnn ω)] at hω
  rw [Real.norm_of_nonneg (sq_nonneg (f n ω))]
  exact pow_le_pow_left₀ hε.le hω 2

/-- Vanishing bilinear projection in probability via Frobenius truncation: if `G_n` are GOE
matrices independent of `(U_n, V_n)` and both `‖U_n‖_F / N_n^{3/4}` and `‖V_n‖_F / N_n^{3/4}`
converge to `0` in probability, then `N_n⁻¹ * ‖(U_n)ᵀ * (N_n⁻¹/² • G_n) * V_n‖_F → 0` in
probability. -/
theorem IsGOEMatrix.tendstoInMeasure_bilinear_proj_zero_of_tendstoInMeasure
    {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p] [Fintype q] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 0 < N n)
    {G : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {U : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {V : (n : ℕ) → Ω → Matrix (Fin (N n)) q ℝ}
    (hG : ∀ᶠ n in atTop, IsGOEMatrix (G n) P)
    (hU_meas : ∀ᶠ n in atTop, AEMeasurable (U n) P)
    (hV_meas : ∀ᶠ n in atTop, AEMeasurable (V n) P)
    (hind : ∀ᶠ n in atTop, IndepFun (fun ω ↦ (U n ω, V n ω)) (G n) P)
    (hU : TendstoInMeasure P (fun n ω ↦
      Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4)) atTop 0)
    (hV : TendstoInMeasure P (fun n ω ↦
      Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4)) atTop 0) :
    TendstoInMeasure P (fun n ω ↦
      (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
        ((U n ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V n ω) a b ^ 2)) atTop 0 := by
  obtain ⟨n₀, hn₀⟩ := hG.exists
  have : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  rw [tendstoInMeasure_iff_norm] at hU hV ⊢
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let η : ℝ := (if δ = ⊤ then 1 else δ.toReal) / 4
  have hη_pos : 0 < η := by
    by_cases htop : δ = ⊤ <;> simp [η, htop, ENNReal.toReal_pos, hδ.ne']
  have hη_le : ENNReal.ofReal (3 * η) ≤ δ := by
    by_cases htop : δ = ⊤
    · simp [htop]
    · have h34 : 3 * η ≤ δ.toReal := by
        simp only [η, htop, ↓reduceIte]; have hd : 0 ≤ δ.toReal := ENNReal.toReal_nonneg; linarith
      exact (ENNReal.ofReal_le_ofReal h34).trans_eq (ENNReal.ofReal_toReal htop)
  let K : ℝ := Real.sqrt (Real.sqrt (η * ε ^ 2 / 2))
  have hK_pos : 0 < K := by positivity
  have hK4 : 2 * K ^ 4 / ε ^ 2 = η := by
    have hK2 : K ^ 2 = Real.sqrt (η * ε ^ 2 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hK4' : K ^ 4 = η * ε ^ 2 / 2 := by
      rw [show K ^ 4 = (K ^ 2) ^ 2 by ring, hK2, Real.sq_sqrt (by positivity)]
    rw [hK4']; field_simp [hε.ne']
  have hU_ev : ∀ᶠ n in atTop,
      P {ω | K ≤ ‖Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) /
        (N n : ℝ) ^ ((3 : ℝ) / 4) - (0 : Ω → ℝ) ω‖} ≤ ENNReal.ofReal η :=
    eventually_atTop.mpr ((ENNReal.tendsto_atTop_zero.mp (hU K hK_pos))
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos))
  have hV_ev : ∀ᶠ n in atTop,
      P {ω | K ≤ ‖Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) /
        (N n : ℝ) ^ ((3 : ℝ) / 4) - (0 : Ω → ℝ) ω‖} ≤ ENNReal.ofReal η :=
    eventually_atTop.mpr ((ENNReal.tendsto_atTop_zero.mp (hV K hK_pos))
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hN.and (hG.and (hU_meas.and (hV_meas.and (hind.and (hU_ev.and hV_ev))))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨hn_pos, hGn, hUn_meas, hVn_meas, hind_n, hPU, hPV⟩
  have hN_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hn_pos
  let r : ℝ := (N n : ℝ) ^ ((3 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hN_pos _
  let M : ℝ := K * r
  let U' : Ω → Matrix (Fin (N n)) p ℝ := fun ω ↦ truncFrobMat M (U n ω)
  let V' : Ω → Matrix (Fin (N n)) q ℝ := fun ω ↦ truncFrobMat M (V n ω)
  have hU'_meas : AEMeasurable U' P := (measurable_truncFrobMat M).comp_aemeasurable hUn_meas
  have hV'_meas : AEMeasurable V' P := (measurable_truncFrobMat M).comp_aemeasurable hVn_meas
  have hind' : IndepFun (fun ω ↦ (U' ω, V' ω)) (G n) P :=
    hind_n.comp ((measurable_truncFrobMat M).prodMap (measurable_truncFrobMat M)) measurable_id
  have hUV'_int : Integrable (fun ω ↦
      (∑ i : Fin (N n), ∑ a : p, U' ω i a ^ 2) * (∑ j : Fin (N n), ∑ b : q, V' ω j b ^ 2)) P := by
    let φ : Matrix (Fin (N n)) p ℝ × Matrix (Fin (N n)) q ℝ → ℝ :=
      fun uv ↦ (∑ i : Fin (N n), ∑ a : p, uv.1 i a ^ 2) *
        (∑ j : Fin (N n), ∑ b : q, uv.2 j b ^ 2)
    have hφ : Measurable φ := by fun_prop
    refine Integrable.of_bound
      (hφ.comp_aemeasurable (hU'_meas.prodMk hV'_meas)).aestronglyMeasurable
      (M ^ 2 * M ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ (∑ i : Fin (N n), ∑ a : p, U' ω i a ^ 2) *
        (∑ j : Fin (N n), ∑ b : q, V' ω j b ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      ‖(∑ i : Fin (N n), ∑ a : p, U' ω i a ^ 2) * (∑ j : Fin (N n), ∑ b : q, V' ω j b ^ 2)‖
          = (∑ i : Fin (N n), ∑ a : p, U' ω i a ^ 2) *
              (∑ j : Fin (N n), ∑ b : q, V' ω j b ^ 2) := Real.norm_of_nonneg hnn
      _ ≤ M ^ 2 * M ^ 2 :=
            mul_le_mul (truncFrobMat_sum_sq_le M (U n ω)) (truncFrobMat_sum_sq_le M (V n ω))
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg M)
  let Z : Ω → ℝ := fun ω ↦
    (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
      ((U n ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V n ω) a b ^ 2)
  let Z' : Ω → ℝ := fun ω ↦
    (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
      ((U' ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V' ω) a b ^ 2)
  have hZ'_sq : ∀ ω, Z' ω ^ 2 =
      (N n : ℝ)⁻¹ ^ 3 * ∑ a : p, ∑ b : q, ((U' ω)ᵀ * G n ω * V' ω) a b ^ 2 :=
    fun ω ↦ sq_inv_n_mul_sqrt_frobeniusSq hn_pos (U' ω) (G n ω) (V' ω)
  have hZ'_sq_int : Integrable (fun ω ↦ Z' ω ^ 2) P := by
    simp_rw [hZ'_sq]
    exact (hGn.integrable_frobeniusSq_transpose_mul_mul
      hU'_meas hV'_meas hind' hUV'_int).const_mul _
  have hr4 : r ^ 4 = (N n : ℝ) ^ 3 := rpow_three_fourths_pow_four hN_pos.le
  have hZ'_sq_bound : ∫ ω, Z' ω ^ 2 ∂P ≤ 2 * K ^ 4 := by
    simp_rw [hZ'_sq]; rw [integral_const_mul]
    have hstep := hGn.integral_frobeniusSq_transpose_mul_mul_le_of_indepFun
      hU'_meas hV'_meas hind' hUV'_int
    have hM_int : ∫ ω, (∑ i : Fin (N n), ∑ a : p, U' ω i a ^ 2) *
        (∑ j : Fin (N n), ∑ b : q, V' ω j b ^ 2) ∂P ≤ M ^ 2 * M ^ 2 := by
      have hconst : M ^ 2 * M ^ 2 = ∫ _ : Ω, M ^ 2 * M ^ 2 ∂P := by simp
      rw [hconst]
      exact integral_mono hUV'_int (integrable_const _) fun ω ↦
        mul_le_mul (truncFrobMat_sum_sq_le M (U n ω)) (truncFrobMat_sum_sq_le M (V n ω))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg M)
    have hN3_nonneg : 0 ≤ (N n : ℝ)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hN_pos.le) 3
    calc
      (N n : ℝ)⁻¹ ^ 3 * ∫ ω, ∑ a : p, ∑ b : q, ((U' ω)ᵀ * G n ω * V' ω) a b ^ 2 ∂P
          ≤ (N n : ℝ)⁻¹ ^ 3 * (2 * (M ^ 2 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hstep.trans (mul_le_mul_of_nonneg_left hM_int (by norm_num))) hN3_nonneg
      _ = (N n : ℝ)⁻¹ ^ 3 * (2 * K ^ 4 * r ^ 4) := by congr 1; simp only [M]; ring
      _ = 2 * K ^ 4 := by
            rw [hr4]; have hN_ne : (N n : ℝ) ≠ 0 := hN_pos.ne'; field_simp [hN_ne]
  have hmarkov : P {ω | ε ^ 2 ≤ Z' ω ^ 2} ≤ ENNReal.ofReal η := by
    have hreal : P.real {ω | ε ^ 2 ≤ Z' ω ^ 2} ≤ η := by
      have hm := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Z' ω)) hZ'_sq_int (ε ^ 2)
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      exact ((le_div_iff₀' hε2).mpr hm).trans
        ((div_le_div_of_nonneg_right hZ'_sq_bound hε2.le).trans_eq hK4)
    rw [measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsub : {ω | ε ≤ ‖Z ω - (0 : Ω → ℝ) ω‖} ⊆
      {ω | K ≤ ‖Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / r - (0 : Ω → ℝ) ω‖} ∪
        {ω | K ≤ ‖Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / r - (0 : Ω → ℝ) ω‖} ∪
        {ω | ε ^ 2 ≤ Z' ω ^ 2} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_cases hU_good : K ≤ ‖Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / r‖
    · exact Or.inl (Or.inl hU_good)
    · by_cases hV_good : K ≤ ‖Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / r‖
      · exact Or.inl (Or.inr hV_good)
      · right
        push Not at hU_good hV_good
        rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hr_pos.le)]
          at hU_good hV_good
        have hU_le : Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) ≤ M :=
          (div_lt_iff₀ hr_pos).mp hU_good |>.le
        have hV_le : Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) ≤ M :=
          (div_lt_iff₀ hr_pos).mp hV_good |>.le
        have hZ_eq : Z ω = Z' ω := by
          simp only [Z, Z', U', V', truncFrobMat_eq_self hU_le, truncFrobMat_eq_self hV_le]
        have hZ_nn : 0 ≤ Z ω := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Real.sqrt_nonneg _)
        change ε ≤ ‖Z ω‖ at hω
        rw [Real.norm_of_nonneg hZ_nn, hZ_eq] at hω
        exact pow_le_pow_left₀ hε.le hω 2
  calc
    P {ω | ε ≤ ‖Z ω - (0 : Ω → ℝ) ω‖}
        ≤ (P {ω | K ≤ ‖Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / r -
              (0 : Ω → ℝ) ω‖} +
            P {ω | K ≤ ‖Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / r -
              (0 : Ω → ℝ) ω‖}) +
            P {ω | ε ^ 2 ≤ Z' ω ^ 2} :=
          (measure_mono hsub).trans
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal η :=
          add_le_add (add_le_add hPU hPV) hmarkov
    _ = ENNReal.ofReal (3 * η) := by
          rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le,
            ← ENNReal.ofReal_add (by linarith) hη_pos.le]
          ring_nf
    _ ≤ δ := hη_le

/-- Vanishing bilinear projection in probability under `L¹`-normalized Frobenius convergence:
if `(U_n, V_n)` is independent of GOE `G_n` and `∫ ω, ‖U_n‖_F / N_n^{3/4} ∂P → 0` and
`∫ ω, ‖V_n‖_F / N_n^{3/4} ∂P → 0`, then `N_n⁻¹ * ‖(U_n)ᵀ * (N_n⁻¹/² • G_n) * V_n‖_F → 0` in
probability. -/
theorem IsGOEMatrix.tendstoInMeasure_bilinear_proj_zero {Ω p q : Type*} [MeasurableSpace Ω]
    [Fintype p] [Fintype q] {P : Measure Ω} {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 0 < N n)
    {G : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {U : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {V : (n : ℕ) → Ω → Matrix (Fin (N n)) q ℝ}
    (hG : ∀ᶠ n in atTop, IsGOEMatrix (G n) P)
    (hU_meas : ∀ᶠ n in atTop, AEMeasurable (U n) P)
    (hV_meas : ∀ᶠ n in atTop, AEMeasurable (V n) P)
    (hind : ∀ᶠ n in atTop, IndepFun (fun ω ↦ (U n ω, V n ω)) (G n) P)
    (hU_int : ∀ᶠ n in atTop, Integrable (fun ω ↦
      Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4)) P)
    (hV_int : ∀ᶠ n in atTop, Integrable (fun ω ↦
      Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4)) P)
    (hU_lim : Tendsto (fun n ↦ ∫ ω,
      Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4) ∂P)
      atTop (𝓝 0))
    (hV_lim : Tendsto (fun n ↦ ∫ ω,
      Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4) ∂P)
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦
      (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
        ((U n ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V n ω) a b ^ 2)) atTop 0 := by
  obtain ⟨n₀, hn₀⟩ := hG.exists
  have : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  exact tendstoInMeasure_bilinear_proj_zero_of_tendstoInMeasure hN hG hU_meas hV_meas hind
    (tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
      (Eventually.of_forall fun n ω ↦
        div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hU_int hU_lim)
    (tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
      (Eventually.of_forall fun n ω ↦
        div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hV_int hV_lim)

/-- Helper: passing from `‖X_n‖_F^2 / N_n^{3/2} → 0` in probability to `‖X_n‖_F / N_n^{3/4} → 0`
in probability. -/
private lemma tendstoInMeasure_frobNorm_rpow_of_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 0 < N n)
    {X : (n : ℕ) → Ω → Matrix (Fin (N n)) ι ℝ}
    (hX : TendstoInMeasure P (fun n ω ↦
      (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 2)) atTop 0) :
    TendstoInMeasure P (fun n ω ↦
      Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4))
      atTop 0 := by
  refine tendstoInMeasure_zero_of_sq (Eventually.of_forall fun n ω ↦
    div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  refine hX.congr' (hN.mono fun n hn ↦ Filter.Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  have hN_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ ∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 2)
        = (Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2)) ^ 2 /
            ((N n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
          rw [Real.sq_sqrt hnn, rpow_three_fourths_sq hN_pos.le]
    _ = (Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) /
          (N n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := (div_pow _ _ 2).symm

/-- Vanishing bilinear projection in probability under separate `L²`-normalized Frobenius
convergence `∫ ω, ‖U_n‖_F^2 / N_n^{3/2} ∂P → 0` and `∫ ω, ‖V_n‖_F^2 / N_n^{3/2} ∂P → 0`
(without assuming joint `L⁴` integrability). -/
theorem IsGOEMatrix.tendstoInMeasure_bilinear_proj_zero_of_integral_sq {Ω p q : Type*}
    [MeasurableSpace Ω] [Fintype p] [Fintype q] {P : Measure Ω} {N : ℕ → ℕ}
    (hN : ∀ᶠ n in atTop, 0 < N n)
    {G : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {U : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {V : (n : ℕ) → Ω → Matrix (Fin (N n)) q ℝ}
    (hG : ∀ᶠ n in atTop, IsGOEMatrix (G n) P)
    (hU_meas : ∀ᶠ n in atTop, AEMeasurable (U n) P)
    (hV_meas : ∀ᶠ n in atTop, AEMeasurable (V n) P)
    (hind : ∀ᶠ n in atTop, IndepFun (fun ω ↦ (U n ω, V n ω)) (G n) P)
    (hU_int : ∀ᶠ n in atTop, Integrable (fun ω ↦
      (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 2)) P)
    (hV_int : ∀ᶠ n in atTop, Integrable (fun ω ↦
      (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 2)) P)
    (hU_lim : Tendsto (fun n ↦ ∫ ω,
      (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 2) ∂P)
      atTop (𝓝 0))
    (hV_lim : Tendsto (fun n ↦ ∫ ω,
      (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 2) ∂P)
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦
      (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
        ((U n ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V n ω) a b ^ 2)) atTop 0 := by
  obtain ⟨n₀, hn₀⟩ := hG.exists
  have : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  exact tendstoInMeasure_bilinear_proj_zero_of_tendstoInMeasure hN hG hU_meas hV_meas hind
    (tendstoInMeasure_frobNorm_rpow_of_sq hN
      (tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
        (Eventually.of_forall fun n ω ↦ div_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hU_int hU_lim))
    (tendstoInMeasure_frobNorm_rpow_of_sq hN
      (tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
        (Eventually.of_forall fun n ω ↦ div_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hV_int hV_lim))

/-- Direct product-moment version of vanishing bilinear projection: if
`N_n⁻¹ ^ 3 * ∫ ω, ‖U_n‖_F^2 * ‖V_n‖_F^2 ∂P → 0`, then
`N_n⁻¹ * ‖(U_n)ᵀ * (N_n⁻¹/² • G_n) * V_n‖_F → 0` in probability without truncation. -/
theorem IsGOEMatrix.tendstoInMeasure_bilinear_proj_zero_of_integral_mul_sq {Ω p q : Type*}
    [MeasurableSpace Ω] [Fintype p] [Fintype q] {P : Measure Ω} {N : ℕ → ℕ}
    (hN : ∀ᶠ n in atTop, 0 < N n)
    {G : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {U : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {V : (n : ℕ) → Ω → Matrix (Fin (N n)) q ℝ}
    (hG : ∀ᶠ n in atTop, IsGOEMatrix (G n) P)
    (hU_meas : ∀ᶠ n in atTop, AEMeasurable (U n) P)
    (hV_meas : ∀ᶠ n in atTop, AEMeasurable (V n) P)
    (hind : ∀ᶠ n in atTop, IndepFun (fun ω ↦ (U n ω, V n ω)) (G n) P)
    (hUV_int : ∀ᶠ n in atTop, Integrable (fun ω ↦
      (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) *
        (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2)) P)
    (hUV_lim : Tendsto (fun n ↦ (N n : ℝ)⁻¹ ^ 3 * ∫ ω,
      (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) *
        (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦
      (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
        ((U n ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V n ω) a b ^ 2)) atTop 0 := by
  obtain ⟨n₀, hn₀⟩ := hG.exists
  have : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  let Z : (n : ℕ) → Ω → ℝ := fun n ω ↦
    (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
      ((U n ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V n ω) a b ^ 2)
  have hZ_sq : ∀ n, 0 < N n → (fun ω ↦ Z n ω ^ 2) = fun ω ↦
      (N n : ℝ)⁻¹ ^ 3 * ∑ a : p, ∑ b : q, ((U n ω)ᵀ * G n ω * V n ω) a b ^ 2 :=
    fun n hn ↦ funext fun ω ↦ sq_inv_n_mul_sqrt_frobeniusSq hn (U n ω) (G n ω) (V n ω)
  have hZ_sq_int : ∀ᶠ n in atTop, Integrable (fun ω ↦ Z n ω ^ 2) P := by
    filter_upwards [hN, hG, hU_meas, hV_meas, hind, hUV_int] with n hn hGn hUn hVn hind_n hUVn
    rw [hZ_sq n hn]
    exact (hGn.integrable_frobeniusSq_transpose_mul_mul hUn hVn hind_n hUVn).const_mul _
  have hZ_sq_lim : Tendsto (fun n ↦ ∫ ω, Z n ω ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hUV_lim.const_mul (2 : ℝ))
      (Eventually.of_forall fun n ↦ integral_nonneg fun ω ↦ sq_nonneg (Z n ω)) ?_
    filter_upwards [hN, hG, hU_meas, hV_meas, hind, hUV_int] with n hn hGn hUn hVn hind_n hUVn
    have hN_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hn
    rw [hZ_sq n hn, integral_const_mul]
    have hbound := hGn.integral_frobeniusSq_transpose_mul_mul_le_of_indepFun hUn hVn hind_n hUVn
    calc
      (N n : ℝ)⁻¹ ^ 3 * ∫ ω, ∑ a : p, ∑ b : q, ((U n ω)ᵀ * G n ω * V n ω) a b ^ 2 ∂P
          ≤ (N n : ℝ)⁻¹ ^ 3 * (2 * ∫ ω, (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) *
              (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) ∂P) :=
            mul_le_mul_of_nonneg_left hbound (pow_nonneg (inv_nonneg.mpr hN_pos.le) 3)
      _ = 2 * ((N n : ℝ)⁻¹ ^ 3 * ∫ ω, (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) *
            (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) ∂P) := by ring
  exact tendstoInMeasure_zero_of_sq
    (Eventually.of_forall fun n ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _))
    (tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
      (Eventually.of_forall fun n ω ↦ sq_nonneg (Z n ω)) hZ_sq_int hZ_sq_lim)

/-- Helper: `‖X_n‖_F ≤ C * √(N n)` implies `‖X_n‖_F / N_n^{3/4} → 0` in probability. -/
private lemma tendstoInMeasure_frobNorm_rpow_of_sqrt_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop)
    {X : (n : ℕ) → Ω → Matrix (Fin (N n)) ι ℝ} {C : ℝ}
    (hX_bdd : ∀ᶠ n in atTop, ∀ ω,
      Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) ≤ C * Real.sqrt (N n : ℝ)) :
    TendstoInMeasure P (fun n ω ↦
      Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4))
      atTop 0 := by
  have hN : ∀ᶠ n in atTop, 0 < N n := hN_top.eventually_gt_atTop (0 : ℕ)
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hcast : Tendsto (fun n : ℕ ↦ (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN_top
  have hC_tend : Tendsto (fun n ↦ C * (N n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hpow.comp hcast).const_mul C
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hev : ∀ᶠ n in atTop,
      P {ω | ε ≤ ‖Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) /
        (N n : ℝ) ^ ((3 : ℝ) / 4) - (0 : Ω → ℝ) ω‖} = 0 := by
    filter_upwards [hN, hX_bdd, hC_tend.eventually (gt_mem_nhds hε)] with n hn hXn hlt
    have hN_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hn
    have hempty : {ω | ε ≤ ‖Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) /
        (N n : ℝ) ^ ((3 : ℝ) / 4) - (0 : Ω → ℝ) ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Pi.zero_apply, sub_zero]
      have hnn : 0 ≤ Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) /
          (N n : ℝ) ^ ((3 : ℝ) / 4) :=
        div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN_pos.le _)
      rw [Real.norm_of_nonneg hnn]
      calc
        Real.sqrt (∑ i : Fin (N n), ∑ a : ι, X n ω i a ^ 2) / (N n : ℝ) ^ ((3 : ℝ) / 4)
            ≤ C * Real.sqrt (N n : ℝ) / (N n : ℝ) ^ ((3 : ℝ) / 4) :=
              div_le_div_of_nonneg_right (hXn ω) (Real.rpow_nonneg hN_pos.le _)
        _ = C * (Real.sqrt (N n : ℝ) / (N n : ℝ) ^ (3 / 4 : ℝ)) := mul_div_assoc _ _ _
        _ = C * (N n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [sqrt_div_rpow_three_fourths hN_pos]
        _ < ε := hlt
    rw [hempty, measure_empty]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Deterministic `O(√(N n))` Frobenius-bound corollary of
`PaperLib.ProbabilityTheory.IsGOEMatrix.tendstoInMeasure_bilinear_proj_zero_of_tendstoInMeasure`:
when
`N n → ∞` and `‖U n ω‖_F ≤ C * √(N n)` and `‖V n ω‖_F ≤ C * √(N n)` eventually, the bilinear
projection `(N n)⁻¹ * ‖(U n)ᵀ * (N_n⁻¹/² • G n) * V n‖_F` converges to `0` in probability. -/
theorem IsGOEMatrix.tendstoInMeasure_bilinear_proj_zero_of_sqrt_bound {Ω p q : Type*}
    [MeasurableSpace Ω] [Fintype p] [Fintype q] {P : Measure Ω} {N : ℕ → ℕ}
    (hN_top : Tendsto N atTop atTop)
    {G : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {U : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {V : (n : ℕ) → Ω → Matrix (Fin (N n)) q ℝ}
    (hG : ∀ᶠ n in atTop, IsGOEMatrix (G n) P)
    (hU_meas : ∀ᶠ n in atTop, AEMeasurable (U n) P)
    (hV_meas : ∀ᶠ n in atTop, AEMeasurable (V n) P)
    (hind : ∀ᶠ n in atTop, IndepFun (fun ω ↦ (U n ω, V n ω)) (G n) P)
    {C : ℝ}
    (hU_bdd : ∀ᶠ n in atTop, ∀ ω,
      Real.sqrt (∑ i : Fin (N n), ∑ a : p, U n ω i a ^ 2) ≤ C * Real.sqrt (N n : ℝ))
    (hV_bdd : ∀ᶠ n in atTop, ∀ ω,
      Real.sqrt (∑ j : Fin (N n), ∑ b : q, V n ω j b ^ 2) ≤ C * Real.sqrt (N n : ℝ)) :
    TendstoInMeasure P (fun n ω ↦
      (N n : ℝ)⁻¹ * Real.sqrt (∑ a : p, ∑ b : q,
        ((U n ω)ᵀ * ((1 / Real.sqrt (N n : ℝ)) • G n ω) * V n ω) a b ^ 2)) atTop 0 :=
  tendstoInMeasure_bilinear_proj_zero_of_tendstoInMeasure
    (hN_top.eventually_gt_atTop (0 : ℕ)) hG hU_meas hV_meas hind
    (tendstoInMeasure_frobNorm_rpow_of_sqrt_bound hN_top hU_bdd)
    (tendstoInMeasure_frobNorm_rpow_of_sqrt_bound hN_top hV_bdd)

end BilinearProjection

/-! ### 5. Concrete two-dimensional GOE conditioning witness -/

section Witness

/-- Non-trivial two-dimensional witness on the canonical GOE law `goeMatrixMeasure 2`: with
non-coordinate-aligned orthogonal `u = ![1, -1]` and `V = Matrix.of (fun _ _ ↦ 1)` (`Vᵀ *ᵥ u = 0`),
the GOE covariance formula, deterministic projection law `multivariateGaussian`, orthogonal block
independence of `Vᵀ * M * V` and `M *ᵥ u` (resp. `M * U`), and Frobenius second-moment identity
all hold simultaneously. -/
private theorem exists_fin_two_goeConditioning_witness :
    ∃ (u : Fin 2 → ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ),
      u ≠ 0 ∧ V ≠ 0 ∧ Vᵀ *ᵥ u = 0 ∧ Vᵀ * U = 0 ∧
      IsGOEMatrix id (goeMatrixMeasure 2) ∧
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ, M 0 1 * M 1 0 ∂(goeMatrixMeasure 2) = 1) ∧
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ, M 0 0 * M 0 0 ∂(goeMatrixMeasure 2) = 2) ∧
      HasLaw (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ WithLp.toLp 2 (M *ᵥ u))
        (multivariateGaussian 0
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec u u))
        (goeMatrixMeasure 2) ∧
      IndepFun (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ Vᵀ * M * V)
        (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M *ᵥ u) (goeMatrixMeasure 2) ∧
      IndepFun (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ Vᵀ * M * V)
        (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M * U) (goeMatrixMeasure 2) ∧
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ,
        ∑ a : Fin 1, ∑ b : Fin 1, ((Uᵀ * M * V) a b) ^ 2 ∂(goeMatrixMeasure 2) = 4) := by
  let u : Fin 2 → ℝ := ![1, -1]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  have hu0 : u ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [u] at h0
  have hV0 : V ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [V] at h0
  have hVu : Vᵀ *ᵥ u = 0 := by
    ext a; fin_cases a; simp [V, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hVU : Vᵀ * U = 0 := by
    ext a b; fin_cases a; fin_cases b; simp [V, U, u, Matrix.mul_apply, Fin.sum_univ_two]
  have hG : IsGOEMatrix id (goeMatrixMeasure 2) := isGOEMatrix_id_goeMatrixMeasure 2
  have hcov01 : ∫ M : Matrix (Fin 2) (Fin 2) ℝ, M 0 1 * M 1 0 ∂(goeMatrixMeasure 2) = 1 := by
    simpa using hG.integral_mul 0 1 1 0
  have hcov00 : ∫ M : Matrix (Fin 2) (Fin 2) ℝ, M 0 0 * M 0 0 ∂(goeMatrixMeasure 2) = 2 := by
    simpa using (hG.integral_mul 0 0 0 0).trans (by norm_num)
  have huu : u ⬝ᵥ u = (2 : ℝ) := by simp [u, dotProduct, Fin.sum_univ_two]; norm_num
  have hlaw : HasLaw (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ WithLp.toLp 2 (M *ᵥ u))
      (multivariateGaussian 0
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec u u))
      (goeMatrixMeasure 2) := by
    simpa only [id_eq, huu] using hG.hasLaw_mulVec u
  have hsec : ∫ M : Matrix (Fin 2) (Fin 2) ℝ,
      ∑ a : Fin 1, ∑ b : Fin 1, ((Uᵀ * M * V) a b) ^ 2 ∂(goeMatrixMeasure 2) = 4 := by
    change ∫ M : Matrix (Fin 2) (Fin 2) ℝ,
      ∑ a : Fin 1, ∑ b : Fin 1, ((Uᵀ * id M * V) a b) ^ 2 ∂(goeMatrixMeasure 2) = 4
    have hUV : Uᵀ * V = 0 := by simpa using congrArg Matrix.transpose hVU
    rw [goe_bilinear_frobenius_second_moment hG U V, hUV]
    have hU2 : (∑ i : Fin 2, ∑ a : Fin 1, U i a ^ 2) = 2 := by
      simp [U, u, Fin.sum_univ_two]; norm_num
    have hV2 : (∑ j : Fin 2, ∑ b : Fin 1, V j b ^ 2) = 2 := by simp [V]
    rw [hU2, hV2]
    simp; norm_num
  exact ⟨u, V, U, hu0, hV0, hVu, hVU, hG, hcov01, hcov00, hlaw,
    hG.indepFun_mul_mul_mulVec_of_transpose_mulVec_eq_zero hVu,
    hG.indepFun_mul_mul_of_transpose_mul_eq_zero hVU, hsec⟩

end Witness

end PaperLib.ProbabilityTheory
