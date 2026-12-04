module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import PaperLib.Statistics.OptimalDesign.BayesianAOptimality
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Covariance

/-!
# Linear-Gaussian Bayesian Experimental Design: MMSE Risk and Mutual Information

This module connects Bayesian $A$-optimality and $D$-optimality to statistical decision theory
and information theory for linear-Gaussian observation models $Y = F \Theta + E$:

1. **Joint Gaussian law and Woodbury posterior equivalence**:
   `ProbabilityTheory.hasLaw_linearGaussianJoint`,
   `ProbabilityTheory.linearGaussianJointCov_gaussianCondCov_eq`, and
   `ProbabilityTheory.linearGaussianJointMean_gaussianCondMean_eq` identify the joint law of
   $(\Theta, Y)$ and equate its Schur-complement conditional covariance and regression mean with the
   Woodbury posterior precision $\Lambda_0 + F^{\top} R^{-1} F$ and posterior mean.
2. **MMSE risk equivalence**:
   `ProbabilityTheory.integral_norm_sub_condExp_gaussianJoint` and
   `ProbabilityTheory.mmseGiven_linearGaussian_eq_bayesACriterion` prove that the
   conditional-expectation total mean-square error
   $\mathbb{E}[\|A \Theta - \mathbb{E}[A \Theta \mid Y]\|^2] = d \cdot \mathrm{mmseGiven}$ equals
   `bayesACriterion Λ₀ (Aᵀ * A) τ f ξ` (for `d ≥ 1`, and `0` when `d = 0`).
3. **Gaussian mutual information = Bayesian $D$-gain**:
   building on the closed-form multivariate Gaussian KL divergence in
   `PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian`,
   `InformationTheory.toReal_mutualInfoRV_gaussian` evaluates Gaussian mutual information via the
   Schur-complement determinant ratio, and
   `InformationTheory.toReal_mutualInfoRV_linearGaussian_empiricalFin` proves
   $I(\Theta; Y) = \frac{1}{2} (\log \det M_{\mathrm{post}} - \log \det \Lambda_0)$.

## Main declarations

* `ProbabilityTheory.linearGaussianJointMean`, `ProbabilityTheory.linearGaussianJointCov`,
  `ProbabilityTheory.hasLaw_linearGaussianJoint`,
  `ProbabilityTheory.linearGaussianJointCov_gaussianCondCov_eq`,
  `ProbabilityTheory.linearGaussianJointMean_gaussianCondMean_eq`.
* `ProbabilityTheory.integral_norm_sub_condExp_gaussianJoint`,
  `ProbabilityTheory.mmseGiven_gaussianJoint_eq_trace`,
  `ProbabilityTheory.mmseGiven_linearGaussian_eq_bayesACriterion`,
  `ProbabilityTheory.mmseGiven_linearGaussian_empiricalFin_eq_bayesACriterion`.
* `InformationTheory.mutualInfoRV_gaussian_ne_top`,
  `InformationTheory.toReal_mutualInfoRV_gaussian`,
  `InformationTheory.toReal_mutualInfoRV_linearGaussian_eq`,
  `InformationTheory.toReal_mutualInfoRV_linearGaussian_empiricalFin`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Real
  RealInnerProductSpace

/-! ### 1. Linear-Gaussian Joint Law and Woodbury Posterior Equivalence -/

namespace ProbabilityTheory

section LinearGaussianJoint

/-- The joint mean vector `(μ₀, F μ₀)` in `EuclideanSpace ℝ (ι ⊕ κ)` of `(Θ, F Θ + E)` when
`Θ` has mean `μ₀` and `E` is centered. -/
noncomputable def linearGaussianJointMean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  EuclideanSpace.sumEquivProd.symm (μ₀, F.toEuclideanLin μ₀)

theorem linearGaussianJointMean_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ) :
    linearGaussianJointMean μ₀ F = EuclideanSpace.sumEquivProd.symm (μ₀, F.toEuclideanLin μ₀) := rfl

@[grind =]
theorem sumEquivProd_linearGaussianJointMean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ) :
    EuclideanSpace.sumEquivProd (linearGaussianJointMean μ₀ F) = (μ₀, F.toEuclideanLin μ₀) := by
  rw [linearGaussianJointMean_def, ContinuousLinearEquiv.apply_symm_apply]

/-- The joint covariance matrix of `(Θ, F Θ + E)` for independent `Θ ~ N(μ₀, S₀)` and
`E ~ N(0, R)`: `[[S₀, S₀ Fᵀ], [F S₀, R + F S₀ Fᵀ]]`. -/
def linearGaussianJointCov {ι κ : Type*} [Fintype ι] (S₀ : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (F : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks S₀ (S₀ * Fᵀ) (F * S₀) (R + F * S₀ * Fᵀ)

theorem linearGaussianJointCov_def {ι κ : Type*} [Fintype ι] (S₀ : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (F : Matrix κ ι ℝ) :
    linearGaussianJointCov S₀ R F =
      Matrix.fromBlocks S₀ (S₀ * Fᵀ) (F * S₀) (R + F * S₀ * Fᵀ) := rfl

@[simp, grind =]
theorem linearGaussianJointCov_submatrix_inl {ι κ : Type*} [Fintype ι] (S₀ : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (F : Matrix κ ι ℝ) :
    (linearGaussianJointCov S₀ R F).submatrix Sum.inl Sum.inl = S₀ := by
  ext i j; simp [linearGaussianJointCov_def]

@[simp, grind =]
theorem linearGaussianJointCov_submatrix_inr {ι κ : Type*} [Fintype ι] (S₀ : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (F : Matrix κ ι ℝ) :
    (linearGaussianJointCov S₀ R F).submatrix Sum.inr Sum.inr = R + F * S₀ * Fᵀ := by
  ext i j; simp [linearGaussianJointCov_def]

private lemma dotProduct_fromBlocks_zero_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S₁ : Matrix ι ι ℝ) (S₂ : Matrix κ κ ℝ) (v : ι ⊕ κ → ℝ) :
    v ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ v) =
      (v ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (v ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec]
  simp only [zero_add]
  rfl

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian]
    ext (i | i) (j | j) <;>
      simp [Matrix.conjTranspose_apply, show S₁ _ _ = S₁ _ _ from hS₁.isHermitian.apply _ _,
        show S₂ _ _ = S₂ _ _ from hS₂.isHermitian.apply _ _]
  · simp only [star_trivial]
    rw [dotProduct_fromBlocks_zero_mulVec]
    exact add_nonneg (by simpa only [star_trivial] using hS₁.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hS₂.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (posSemidef_fromBlocks_zero hS₁.posSemidef
    hS₂.posSemidef).isHermitian fun v hv ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_fromBlocks_zero_mulVec]
  have hne : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra h; push Not at h
    apply hv; funext x
    rcases x with i | j
    · exact congrFun h.1 i
    · exact congrFun h.2 j
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (hS₁.dotProduct_mulVec_pos h1)
      (by simpa only [star_trivial] using hS₂.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos
      (by simpa only [star_trivial] using hS₁.posSemidef.dotProduct_mulVec_nonneg _)
      (hS₂.dotProduct_mulVec_pos h2)

theorem linearGaussianJointCov_posSemidef {ι κ : Type*} [Fintype ι] [Finite κ]
    {S₀ : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hS₀ : S₀.PosSemidef) (hR : R.PosSemidef)
    (F : Matrix κ ι ℝ) :
    (linearGaussianJointCov S₀ R F).PosSemidef := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 F 1
  have hLconj : Lᴴ = Matrix.fromBlocks 1 Fᵀ 0 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;> simp [L, Matrix.one_apply, eq_comm]
  have hL_eq : linearGaussianJointCov S₀ R F =
      Matrix.fromBlocks 0 0 0 R + L * Matrix.fromBlocks S₀ 0 0 0 * Lᴴ := by
    rw [hLconj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      simp [linearGaussianJointCov_def, Matrix.mul_assoc, add_comm]
  rw [hL_eq]
  exact (posSemidef_fromBlocks_zero Matrix.PosSemidef.zero hR).add
    ((posSemidef_fromBlocks_zero hS₀ Matrix.PosSemidef.zero).mul_mul_conjTranspose_same L)

theorem linearGaussianJointCov_posDef {ι κ : Type*} [Fintype ι] [Finite κ]
    {S₀ : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hS₀ : S₀.PosDef) (hR : R.PosDef)
    (F : Matrix κ ι ℝ) :
    (linearGaussianJointCov S₀ R F).PosDef := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 F 1
  let L_inv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 (-F) 1
  have hLconj : Lᴴ = Matrix.fromBlocks 1 Fᵀ 0 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;> simp [L, Matrix.one_apply, eq_comm]
  have hL_eq : linearGaussianJointCov S₀ R F = L * Matrix.fromBlocks S₀ 0 0 R * Lᴴ := by
    rw [hLconj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      simp [linearGaussianJointCov_def, Matrix.mul_assoc, add_comm]
  rw [hL_eq]
  refine (posDef_fromBlocks_zero hS₀ hR).mul_mul_conjTranspose_same fun x y hxy ↦ ?_
  have hL_right : L * L_inv = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp
  have h1 := congrArg (· ᵥ* L_inv) hxy
  dsimp only at h1
  rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hL_right, Matrix.vecMul_one,
    Matrix.vecMul_one] at h1

private lemma inner_sumEquivProd_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x₁ y₁ : EuclideanSpace ℝ ι) (x₂ y₂ : EuclideanSpace ℝ κ) :
    ⟪EuclideanSpace.sumEquivProd.symm (x₁, x₂), EuclideanSpace.sumEquivProd.symm (y₁, y₂)⟫ =
      ⟪x₁, y₁⟫ + ⟪x₂, y₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]
  rfl

private lemma map_sumEquivProd_symm_prod_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (m₂ : EuclideanSpace ℝ κ) {S₂ : Matrix κ κ ℝ} (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
        EuclideanSpace.sumEquivProd.symm =
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  let t₁ := (EuclideanSpace.sumEquivProd t).1
  let t₂ := (EuclideanSpace.sumEquivProd t).2
  have ht_eq : t = EuclideanSpace.sumEquivProd.symm (t₁, t₂) :=
    (EuclideanSpace.sumEquivProd.symm_apply_apply t).symm
  have hleft : charFun (((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
      EuclideanSpace.sumEquivProd.symm) t =
      charFun (multivariateGaussian m₁ S₁) t₁ * charFun (multivariateGaussian m₂ S₂) t₂ := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          Complex.exp (⟪EuclideanSpace.sumEquivProd.symm p, t⟫ * Complex.I)) =
        fun p ↦ Complex.exp (⟪p.1, t₁⟫ * Complex.I) * Complex.exp (⟪p.2, t₂⟫ * Complex.I) := by
      funext p
      rw [ht_eq, inner_sumEquivProd_symm, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hfun, integral_prod_mul (f := fun x ↦ Complex.exp (⟪x, t₁⟫ * Complex.I))
      (g := fun y ↦ Complex.exp (⟪y, t₂⟫ * Complex.I)), ← charFun_apply, ← charFun_apply]
  have hblk := posSemidef_fromBlocks_zero hS₁ hS₂
  rw [hleft, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian hblk, ← Complex.exp_add]
  congr 1
  have hdot : (EuclideanSpace.sumEquivProd.symm (t₁, t₂)).ofLp ⬝ᵥ
        (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ (EuclideanSpace.sumEquivProd.symm (t₁, t₂)).ofLp) =
      t₁.ofLp ⬝ᵥ (S₁ *ᵥ t₁.ofLp) + t₂.ofLp ⬝ᵥ (S₂ *ᵥ t₂.ofLp) := by
    rw [dotProduct_fromBlocks_zero_mulVec]
    rfl
  rw [ht_eq, inner_sumEquivProd_symm, hdot]
  simp only [Complex.ofReal_add]
  ring

/-- **Joint Gaussian law of a linear-Gaussian observation model**: for independent `Θ ~ N(μ₀, S₀)`
and `E ~ N(0, R)`, the pair `(Θ, F Θ + E)` has law `N(linearGaussianJointMean μ₀ F,
linearGaussianJointCov S₀ R F)`. -/
theorem hasLaw_linearGaussianJoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ : Ω → EuclideanSpace ℝ ι} {E : Ω → EuclideanSpace ℝ κ}
    {μ₀ : EuclideanSpace ℝ ι} {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    {R : Matrix κ κ ℝ} (hR : R.PosSemidef) (F : Matrix κ ι ℝ)
    (hΘ : HasLaw Θ (multivariateGaussian μ₀ S₀) P)
    (hE : HasLaw E (multivariateGaussian 0 R) P) (hind : Θ ⟂ᵢ[P] E) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Θ ω, F.toEuclideanLin (Θ ω) + E ω))
      (multivariateGaussian (linearGaussianJointMean μ₀ F) (linearGaussianJointCov S₀ R F)) P := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 F 1
  let W : Ω → EuclideanSpace ℝ (ι ⊕ κ) :=
    fun ω ↦ EuclideanSpace.sumEquivProd.symm (Θ ω, E ω)
  have hprod : P.map (fun ω ↦ (Θ ω, E ω)) =
      (multivariateGaussian μ₀ S₀).prod (multivariateGaussian 0 R) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hΘ.aemeasurable hE.aemeasurable).mp hind,
      hΘ.map_eq, hE.map_eq]
  have hW_law : HasLaw W
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₀, 0))
        (Matrix.fromBlocks S₀ 0 0 R)) P := by
    refine ⟨by fun_prop, ?_⟩
    change P.map (EuclideanSpace.sumEquivProd.symm ∘ fun ω ↦ (Θ ω, E ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hΘ.aemeasurable.prodMk hE.aemeasurable), hprod,
      map_sumEquivProd_symm_prod_multivariateGaussian μ₀ hS₀ 0 hR]
  have hL_apply : ∀ x₁ x₂, L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      EuclideanSpace.sumEquivProd.symm (x₁, F.toEuclideanLin x₁ + x₂) := fun x₁ x₂ ↦ by
    apply EuclideanSpace.sumEquivProd.injective
    ext i
    · simp [L, Matrix.toLpLin_apply, Matrix.mulVec, Fintype.sum_sum_type, dotProduct,
        Matrix.one_apply]
    · simp [L, Matrix.toLpLin_apply, Matrix.mulVec, Fintype.sum_sum_type, dotProduct,
        Matrix.one_apply]
  have hfun : (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Θ ω, F.toEuclideanLin (Θ ω) + E ω)) =
      (fun w ↦ L.toEuclideanLin w + 0) ∘ W := by
    funext ω; dsimp only [Function.comp_def, W]; rw [hL_apply, add_zero]
  have haffine := TauCeti.Probability.map_affine_multivariateGaussian
    (EuclideanSpace.sumEquivProd.symm (μ₀, 0)) (posSemidef_fromBlocks_zero hS₀ hR) L 0
  have hcov : L * Matrix.fromBlocks S₀ 0 0 R * Lᵀ = linearGaussianJointCov S₀ R F := by
    have hLT : Lᵀ = Matrix.fromBlocks 1 Fᵀ 0 1 := by
      ext (i | i) (j | j) <;> simp [L, Matrix.one_apply, eq_comm]
    rw [hLT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [linearGaussianJointCov_def, Matrix.mul_assoc, add_comm]
  have hmean : L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (μ₀, 0)) + 0 =
      linearGaussianJointMean μ₀ F := by
    rw [add_zero, hL_apply, add_zero, linearGaussianJointMean_def]
  refine ⟨by fun_prop, ?_⟩
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW_law.aemeasurable,
    hW_law.map_eq, haffine, hcov, hmean]

/-- **Woodbury posterior precision / covariance identity**: the Schur-complement conditional
covariance of `linearGaussianJointCov S₀ R F` equals `(S₀⁻¹ + Fᵀ * R⁻¹ * F)⁻¹`. -/
theorem linearGaussianJointCov_gaussianCondCov_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S₀ : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hS₀ : S₀.PosDef)
    (hR : R.PosDef) (F : Matrix κ ι ℝ) :
    (linearGaussianJointCov S₀ R F).gaussianCondCov = (S₀⁻¹ + Fᵀ * R⁻¹ * F)⁻¹ := by
  have hS₂₂ : ((linearGaussianJointCov S₀ R F).submatrix Sum.inr Sum.inr).PosDef := by
    rw [linearGaussianJointCov_submatrix_inr]
    exact hR.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hS₀.posSemidef.mul_mul_conjTranspose_same F)
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂]
  have h11 : (linearGaussianJointCov S₀ R F).submatrix Sum.inl Sum.inl = S₀ :=
    linearGaussianJointCov_submatrix_inl _ _ _
  have h12 : (linearGaussianJointCov S₀ R F).submatrix Sum.inl Sum.inr = S₀ * Fᵀ := by
    ext i j; simp [linearGaussianJointCov_def]
  have h21 : (linearGaussianJointCov S₀ R F).submatrix Sum.inr Sum.inl = F * S₀ := by
    ext i j; simp [linearGaussianJointCov_def]
  have h22 : (linearGaussianJointCov S₀ R F).submatrix Sum.inr Sum.inr = R + F * S₀ * Fᵀ :=
    linearGaussianJointCov_submatrix_inr _ _ _
  rw [h11, h12, h21, h22]
  have hwood := Matrix.PosDef.woodbury_inv_eq_sub hS₀.inv hR.inv F
  have hS₀_inv : (S₀⁻¹)⁻¹ = S₀ :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₀.isUnit)
  have hR_inv : (R⁻¹)⁻¹ = R :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS₀_inv, hR_inv] at hwood
  rw [hwood]
  simp only [Matrix.mul_assoc]

/-- **Woodbury posterior mean identity**: the conditional Gaussian mean of
`(linearGaussianJointMean μ₀ F, linearGaussianJointCov S₀ R F)` given `y` equals
`(S₀⁻¹ + Fᵀ * R⁻¹ * F)⁻¹ (S₀⁻¹ μ₀ + Fᵀ R⁻¹ y)`. -/
theorem linearGaussianJointMean_gaussianCondMean_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (μ₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    {R : Matrix κ κ ℝ} (hS₀ : S₀.PosDef) (hR : R.PosDef) (F : Matrix κ ι ℝ)
    (y : EuclideanSpace ℝ κ) :
    EuclideanSpace.gaussianCondMean (linearGaussianJointMean μ₀ F)
        (linearGaussianJointCov S₀ R F) y =
      (S₀⁻¹ + Fᵀ * R⁻¹ * F)⁻¹.toEuclideanLin
        (S₀⁻¹.toEuclideanLin μ₀ + (Fᵀ * R⁻¹).toEuclideanLin y) := by
  let S := linearGaussianJointCov S₀ R F
  have hS₂₂_val : (R + F * S₀ * Fᵀ).PosDef := hR.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hS₀.posSemidef.mul_mul_conjTranspose_same F)
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := by
    rw [show S = linearGaussianJointCov S₀ R F from rfl, linearGaussianJointCov_submatrix_inr]
    exact hS₂₂_val
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, sumEquivProd_linearGaussianJointMean]
  have h12 : S.submatrix Sum.inl Sum.inr = S₀ * Fᵀ := by
    ext i j; simp [S, linearGaussianJointCov_def]
  have h22 : S.submatrix Sum.inr Sum.inr = R + F * S₀ * Fᵀ :=
    linearGaussianJointCov_submatrix_inr _ _ _
  rw [h12, h22]
  let P_post : Matrix ι ι ℝ := S₀⁻¹ + Fᵀ * R⁻¹ * F
  have hP_post : P_post.PosDef := hS₀.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_assoc] using hR.inv.posSemidef.mul_mul_conjTranspose_same Fᵀ)
  have hP_mul : P_post⁻¹ * P_post = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_post.isUnit)
  have hR_mul : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit)
  have hS_mul : S₀⁻¹ * S₀ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₀.isUnit)
  have hS₂₂_mul : (R + F * S₀ * Fᵀ) * (R + F * S₀ * Fᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂_val.isUnit)
  have hkey_mat : P_post * (S₀ * Fᵀ) = Fᵀ * R⁻¹ * (R + F * S₀ * Fᵀ) := by
    calc P_post * (S₀ * Fᵀ)
        = (S₀⁻¹ * S₀) * Fᵀ + Fᵀ * R⁻¹ * F * S₀ * Fᵀ := by
            simp only [P_post, Matrix.add_mul, Matrix.mul_assoc]
      _ = Fᵀ * (R⁻¹ * R) + Fᵀ * R⁻¹ * (F * S₀ * Fᵀ) := by
            rw [hS_mul, Matrix.one_mul, hR_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Fᵀ * R⁻¹ * (R + F * S₀ * Fᵀ) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
  have hgain : S₀ * Fᵀ * (R + F * S₀ * Fᵀ)⁻¹ = P_post⁻¹ * (Fᵀ * R⁻¹) := by
    calc S₀ * Fᵀ * (R + F * S₀ * Fᵀ)⁻¹
        = (P_post⁻¹ * P_post) * (S₀ * Fᵀ) * (R + F * S₀ * Fᵀ)⁻¹ := by
            rw [hP_mul, Matrix.one_mul]
      _ = P_post⁻¹ * (P_post * (S₀ * Fᵀ)) * (R + F * S₀ * Fᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = P_post⁻¹ * (Fᵀ * R⁻¹) * ((R + F * S₀ * Fᵀ) * (R + F * S₀ * Fᵀ)⁻¹) := by
            rw [hkey_mat]; simp only [Matrix.mul_assoc]
      _ = P_post⁻¹ * (Fᵀ * R⁻¹) := by rw [hS₂₂_mul, Matrix.mul_one]
  rw [hgain, map_sub]
  have hid : μ₀ = (P_post⁻¹ * S₀⁻¹).toEuclideanLin μ₀ +
      (P_post⁻¹ * (Fᵀ * R⁻¹)).toEuclideanLin (F.toEuclideanLin μ₀) := by
    have hsum : P_post⁻¹ * S₀⁻¹ + P_post⁻¹ * (Fᵀ * R⁻¹) * F = 1 := by
      calc P_post⁻¹ * S₀⁻¹ + P_post⁻¹ * (Fᵀ * R⁻¹) * F
          = P_post⁻¹ * (S₀⁻¹ + Fᵀ * R⁻¹ * F) := by
              simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = P_post⁻¹ * P_post := rfl
        _ = 1 := hP_mul
    have hcomp : (P_post⁻¹ * (Fᵀ * R⁻¹)).toEuclideanLin (F.toEuclideanLin μ₀) =
        (P_post⁻¹ * (Fᵀ * R⁻¹) * F).toEuclideanLin μ₀ := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, ← LinearMap.add_apply, ← map_add, hsum]
    simp
  have hcomp_y : (P_post⁻¹ * (Fᵀ * R⁻¹)).toEuclideanLin y =
      P_post⁻¹.toEuclideanLin ((Fᵀ * R⁻¹).toEuclideanLin y) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hcomp_mu : (P_post⁻¹ * S₀⁻¹).toEuclideanLin μ₀ =
      P_post⁻¹.toEuclideanLin (S₀⁻¹.toEuclideanLin μ₀) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  calc μ₀ + ((P_post⁻¹ * (Fᵀ * R⁻¹)).toEuclideanLin y -
          (P_post⁻¹ * (Fᵀ * R⁻¹)).toEuclideanLin (F.toEuclideanLin μ₀))
      = (P_post⁻¹ * S₀⁻¹).toEuclideanLin μ₀ +
          (P_post⁻¹ * (Fᵀ * R⁻¹)).toEuclideanLin y := by
            nth_rw 1 [hid]; abel
    _ = P_post⁻¹.toEuclideanLin (S₀⁻¹.toEuclideanLin μ₀ + (Fᵀ * R⁻¹).toEuclideanLin y) := by
          rw [hcomp_mu, hcomp_y, map_add]

end LinearGaussianJoint

/-! ### 2. Linear-Gaussian MMSE Equivalence with Bayesian $A$-Optimality -/

section MMSEEquivalence

private lemma condExp_eq_of_indepFun_sub {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : Ω → E} {Y : Ω → F} {g : F → E} (hX_int : Integrable X P)
    (hY_meas : Measurable Y) (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (Y ω)) P)
    (hind : (fun ω ↦ X ω - g (Y ω)) ⟂ᵢ[P] Y) (hmean : ∫ ω, X ω - g (Y ω) ∂P = 0) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ g (Y ω) := by
  let mY := MeasurableSpace.comap Y inferInstance
  have hmY : mY ≤ mΩ := hY_meas.comap_le
  have hR_int : Integrable (fun ω ↦ X ω - g (Y ω)) P := hX_int.sub hg_int
  have hgY_sm : StronglyMeasurable[mY] (fun ω ↦ g (Y ω)) :=
    hg_meas.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmY hX_int (fun s _ _ ↦ hg_int.integrableOn)
    (fun s hs _ ↦ ?_) hgY_sm.aestronglyMeasurable).symm
  obtain ⟨t, ht, rfl⟩ := hs
  have hR_ind_ind : (fun ω ↦ Set.indicator (Y ⁻¹' t) (fun _ ↦ (1 : ℝ)) ω) ⟂ᵢ[P]
      (fun ω ↦ X ω - g (Y ω)) := by
    have hcomp : (fun ω ↦ Set.indicator (Y ⁻¹' t) (fun _ ↦ (1 : ℝ)) ω) =
        (Set.indicator t (fun _ ↦ (1 : ℝ))) ∘ Y := by
      funext ω; by_cases hω : ω ∈ Y ⁻¹' t
      · simp [hω, Set.mem_preimage.mp hω]
      · simp [hω, Set.mem_preimage.not.mp hω]
    rw [hcomp]
    exact (hind.comp measurable_id (measurable_const.indicator ht)).symm
  have hind_mul := IndepFun.integral_smul_eq_smul_integral hR_ind_ind
    ((integrable_const (1 : ℝ)).indicator (hY_meas ht)).aestronglyMeasurable
    hR_int.aestronglyMeasurable
  have hR_set : ∫ ω in Y ⁻¹' t, X ω - g (Y ω) ∂P = 0 := by
    rw [← integral_indicator (hY_meas ht)]
    have hfun : Set.indicator (Y ⁻¹' t) (fun ω ↦ X ω - g (Y ω)) =
        fun ω ↦ (Set.indicator (Y ⁻¹' t) (fun _ ↦ (1 : ℝ)) ω) • (X ω - g (Y ω)) := by
      funext ω
      by_cases hω : ω ∈ Y ⁻¹' t <;> simp [hω]
    have hint_eq : ∫ ω, (Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω • (X ω - g (Y ω)) ∂P =
        P[(fun ω ↦ (Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω) • fun ω ↦ X ω - g (Y ω)] := rfl
    rw [hfun, hint_eq, hind_mul, hmean, smul_zero]
  rw [integral_sub hX_int.integrableOn hg_int.integrableOn, sub_eq_zero] at hR_set
  exact hR_set.symm

/-- Expected squared error of the conditional expectation of a linear transform `A X₁` given `X₂`
for any jointly Gaussian vector `(X₁, X₂)` equals `trace (A * S.gaussianCondCov * Aᵀ)`. -/
theorem integral_norm_sub_condExp_gaussianJoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ ι κ : Type*} [Fintype γ] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) (hZ_meas : Measurable Z)
    (A : Matrix γ ι ℝ) :
    let X₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
    let X₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
    ∫ ω, ‖A.toEuclideanLin (X₁ ω) -
        P[fun ω' ↦ A.toEuclideanLin (X₁ ω') | MeasurableSpace.comap X₂ inferInstance] ω‖ ^ 2 ∂P =
      (A * S.gaussianCondCov * Aᵀ).trace := by
  classical
  dsimp only
  set X₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
  set X₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
  let M : Matrix (γ ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks A 0 0 1
  let W : Ω → EuclideanSpace ℝ (γ ⊕ κ) :=
    fun ω ↦ EuclideanSpace.sumEquivProd.symm (A.toEuclideanLin (X₁ ω), X₂ ω)
  have hM_apply : ∀ z : EuclideanSpace ℝ (ι ⊕ κ), M.toEuclideanLin z =
      EuclideanSpace.sumEquivProd.symm
        (A.toEuclideanLin (EuclideanSpace.sumEquivProd z).1,
          (EuclideanSpace.sumEquivProd z).2) := fun z ↦ by
    apply EuclideanSpace.sumEquivProd.injective
    ext i
    · simp [M, Matrix.toLpLin_apply, Matrix.mulVec, Fintype.sum_sum_type, dotProduct]
    · simp [M, Matrix.toLpLin_apply, Matrix.mulVec, Fintype.sum_sum_type, dotProduct,
        Matrix.one_apply]
  have hW_fun : W = (fun z ↦ M.toEuclideanLin z + 0) ∘ Z := by
    funext ω; simp [W, X₁, X₂, hM_apply]
  let mW : EuclideanSpace ℝ (γ ⊕ κ) := M.toEuclideanLin m
  let SW : Matrix (γ ⊕ κ) (γ ⊕ κ) ℝ := M * S * Mᵀ
  have hSW : SW.PosSemidef := by
    simpa only [SW, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same M
  have hW_law : HasLaw W (multivariateGaussian mW SW) P := by
    refine ⟨by fun_prop, ?_⟩
    rw [hW_fun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian m hS M 0, add_zero]
  let K : Matrix γ κ ℝ :=
    SW.submatrix Sum.inl Sum.inr * (SW.submatrix Sum.inr Sum.inr).covariancePseudoInverse
  let R_res : Ω → EuclideanSpace ℝ γ := fun ω ↦
    (EuclideanSpace.sumEquivProd (W ω)).1 - (EuclideanSpace.sumEquivProd mW).1 -
      K.toEuclideanLin ((EuclideanSpace.sumEquivProd (W ω)).2 - (EuclideanSpace.sumEquivProd mW).2)
  have hind : IndepFun R_res X₂ P := by
    have hX₂_W : (fun ω ↦ (EuclideanSpace.sumEquivProd (W ω)).2) = X₂ := funext fun ω ↦ by
      simp [W]
    simpa only [R_res, K, hX₂_W] using hW_law.indepFun_gaussianResidual
  let g_est : EuclideanSpace ℝ κ → EuclideanSpace ℝ γ := fun x₂ ↦
    (EuclideanSpace.sumEquivProd mW).1 + K.toEuclideanLin (x₂ - (EuclideanSpace.sumEquivProd mW).2)
  have hR_eq : ∀ ω, A.toEuclideanLin (X₁ ω) - g_est (X₂ ω) = R_res ω := fun ω ↦ by
    have hW1 : (EuclideanSpace.sumEquivProd (W ω)).1 = A.toEuclideanLin (X₁ ω) := by simp [W]
    have hW2 : (EuclideanSpace.sumEquivProd (W ω)).2 = X₂ ω := by simp [W]
    simp only [R_res, g_est, hW1, hW2]
    abel
  have hAX₁_law : HasLaw (fun ω ↦ A.toEuclideanLin (X₁ ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd mW).1
        (SW.submatrix Sum.inl Sum.inl)) P := by
    let L₁ : Matrix γ (γ ⊕ κ) ℝ := Matrix.fromCols 1 0
    have hL₁ : ∀ w : EuclideanSpace ℝ (γ ⊕ κ), L₁.toEuclideanLin w =
        (EuclideanSpace.sumEquivProd w).1 := fun w ↦ by
      ext i
      simp [L₁]
    have hfun : (fun ω ↦ A.toEuclideanLin (X₁ ω)) = (fun w ↦ L₁.toEuclideanLin w + 0) ∘ W := by
      funext ω
      dsimp only [Function.comp_def]
      rw [hL₁, add_zero]
      simp [W]
    refine ⟨by fun_prop, ?_⟩
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW_law.aemeasurable,
      hW_law.map_eq, TauCeti.Probability.map_affine_multivariateGaussian mW hSW L₁ 0, add_zero, hL₁]
    congr 1
    have hblk : Matrix.fromBlocks (SW.submatrix Sum.inl Sum.inl) (SW.submatrix Sum.inl Sum.inr)
        (SW.submatrix Sum.inr Sum.inl) (SW.submatrix Sum.inr Sum.inr) = SW := by
      ext (i | i) (j | j) <;> rfl
    have hLT : L₁ᵀ = Matrix.fromRows 1 0 := by
      ext (i | i) j <;> simp [L₁, Matrix.one_apply, eq_comm]
    nth_rw 1 [← hblk]
    rw [hLT, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hAX₁_memLp : MemLp (fun ω ↦ A.toEuclideanLin (X₁ ω)) 2 P :=
    hAX₁_law.memLp IsGaussian.memLp_two_id
  have hAX₁_int : Integrable (fun ω ↦ A.toEuclideanLin (X₁ ω)) P :=
    hAX₁_memLp.integrable one_le_two
  have hX₂_meas : Measurable X₂ :=
    (continuous_snd.comp EuclideanSpace.sumEquivProd.continuous).measurable.comp hZ_meas
  have hX₂_law : HasLaw X₂ (multivariateGaussian (EuclideanSpace.sumEquivProd mW).2
      (SW.submatrix Sum.inr Sum.inr)) P := by
    let L₂ : Matrix κ (γ ⊕ κ) ℝ := Matrix.fromCols 0 1
    have hL₂ : ∀ w : EuclideanSpace ℝ (γ ⊕ κ), L₂.toEuclideanLin w =
        (EuclideanSpace.sumEquivProd w).2 := fun w ↦ by
      ext i
      simp [L₂]
    have hfun : X₂ = (fun w ↦ L₂.toEuclideanLin w + 0) ∘ W := by
      funext ω
      dsimp only [Function.comp_def]
      rw [hL₂, add_zero]
      simp [W]
    refine ⟨by fun_prop, ?_⟩
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW_law.aemeasurable,
      hW_law.map_eq, TauCeti.Probability.map_affine_multivariateGaussian mW hSW L₂ 0, add_zero, hL₂]
    congr 1
    have hblk : Matrix.fromBlocks (SW.submatrix Sum.inl Sum.inl) (SW.submatrix Sum.inl Sum.inr)
        (SW.submatrix Sum.inr Sum.inl) (SW.submatrix Sum.inr Sum.inr) = SW := by
      ext (i | i) (j | j) <;> rfl
    have hLT : L₂ᵀ = Matrix.fromRows 0 1 := by
      ext (i | i) j <;> simp [L₂, Matrix.one_apply, eq_comm]
    nth_rw 1 [← hblk]
    rw [hLT, Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add]
    rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hX₂_memLp : MemLp X₂ 2 P := hX₂_law.memLp IsGaussian.memLp_two_id
  have hg_cont : Continuous g_est :=
    continuous_const.add (K.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const))
  have hg_memLp : MemLp (fun ω ↦ g_est (X₂ ω)) 2 P := by
    have hK_memLp : MemLp (fun ω ↦ K.toEuclideanLin.toContinuousLinearMap (X₂ ω -
        (EuclideanSpace.sumEquivProd mW).2)) 2 P :=
      K.toEuclideanLin.toContinuousLinearMap.comp_memLp' (hX₂_memLp.sub (memLp_const _))
    exact (memLp_const _).add hK_memLp
  have hR_law : HasLaw R_res (multivariateGaussian 0 SW.gaussianCondCov) P := by
    let L_res : Matrix γ (γ ⊕ κ) ℝ := Matrix.fromCols 1 (-K)
    have hL_res : ∀ w : EuclideanSpace ℝ (γ ⊕ κ), L_res.toEuclideanLin w =
        (EuclideanSpace.sumEquivProd w).1 - K.toEuclideanLin (EuclideanSpace.sumEquivProd w).2 :=
      fun w ↦ by
        ext i
        simp [L_res, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sub_eq_add_neg]
    let c_res : EuclideanSpace ℝ γ := -(L_res.toEuclideanLin mW)
    have hfun : R_res = (fun w ↦ L_res.toEuclideanLin w + c_res) ∘ W := by
      funext ω
      simp only [R_res, Function.comp_apply, c_res, hL_res, map_sub]
      abel
    have hcov_res : L_res * SW * L_resᵀ = SW.gaussianCondCov := by
      have hblk : Matrix.fromBlocks (SW.submatrix Sum.inl Sum.inl) (SW.submatrix Sum.inl Sum.inr)
          (SW.submatrix Sum.inr Sum.inl) (SW.submatrix Sum.inr Sum.inr) = SW := by
        ext (i | i) (j | j) <;> rfl
      have hK_mul : K * SW.submatrix Sum.inr Sum.inr = SW.submatrix Sum.inl Sum.inr := by
        simpa only [K, Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix] using
          hSW.toBlocks₁₂_mul_covariancePseudoInverse_mul
      have hLT : L_resᵀ = Matrix.fromRows 1 (-K)ᵀ := by
        ext (i | i) j <;> simp [L_res, Matrix.one_apply, eq_comm]
      nth_rw 1 [← hblk]
      rw [hLT]
      calc L_res * Matrix.fromBlocks (SW.submatrix Sum.inl Sum.inl) (SW.submatrix Sum.inl Sum.inr)
            (SW.submatrix Sum.inr Sum.inl) (SW.submatrix Sum.inr Sum.inr) *
              Matrix.fromRows 1 (-K)ᵀ
          = (Matrix.fromCols (SW.submatrix Sum.inl Sum.inl - K * SW.submatrix Sum.inr Sum.inl)
              (SW.submatrix Sum.inl Sum.inr - K * SW.submatrix Sum.inr Sum.inr)) *
              Matrix.fromRows 1 (-K)ᵀ := by
              simp only [L_res, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.neg_mul,
                sub_eq_add_neg]
        _ = (SW.submatrix Sum.inl Sum.inl - K * SW.submatrix Sum.inr Sum.inl) * 1 +
              (SW.submatrix Sum.inl Sum.inr - K * SW.submatrix Sum.inr Sum.inr) * (-K)ᵀ := by
              rw [Matrix.fromCols_mul_fromRows]
        _ = SW.gaussianCondCov := by
              rw [hK_mul, sub_self, Matrix.zero_mul, add_zero, Matrix.mul_one,
                Matrix.gaussianCondCov_def]
    refine ⟨by fun_prop, ?_⟩
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW_law.aemeasurable,
      hW_law.map_eq, TauCeti.Probability.map_affine_multivariateGaussian mW hSW L_res c_res,
      hcov_res, show L_res.toEuclideanLin mW + c_res = 0 by simp [c_res]]
  have hR_mean : ∫ ω, R_res ω ∂P = 0 := hR_law.integral_eq.trans integral_id_multivariateGaussian
  have hcond : P[fun ω' ↦ A.toEuclideanLin (X₁ ω') | MeasurableSpace.comap X₂ inferInstance] =ᵐ[P]
      fun ω ↦ g_est (X₂ ω) := by
    refine condExp_eq_of_indepFun_sub hAX₁_int hX₂_meas hg_cont.measurable
      (hg_memLp.integrable one_le_two) ?_ ?_
    · simpa only [hR_eq] using hind
    · simp_rw [hR_eq]; exact hR_mean
  have hnorm_ae : (fun ω ↦ ‖A.toEuclideanLin (X₁ ω) -
        P[fun ω' ↦ A.toEuclideanLin (X₁ ω') | MeasurableSpace.comap X₂ inferInstance] ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖R_res ω‖ ^ 2 := by
    filter_upwards [hcond] with ω hω
    rw [hω, hR_eq]
  have hR_moment : ∫ ω, ‖R_res ω‖ ^ 2 ∂P = SW.gaussianCondCov.trace := by
    have hcomp := hR_law.integral_comp (f := fun x : EuclideanSpace ℝ γ ↦ ‖x‖ ^ 2)
      ((continuous_norm.pow 2).aestronglyMeasurable)
    have hmom := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian 0 SW.gaussianCondCov) IsGaussian.memLp_two_id 0
    simp only [sub_zero, integral_id_multivariateGaussian, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hSW.gaussianCondCov] at hmom
    exact hcomp.trans hmom
  have hSW_cov : SW.gaussianCondCov = A * S.gaussianCondCov * Aᵀ := by
    have hblk : Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
        (S.submatrix Sum.inr Sum.inl) (S.submatrix Sum.inr Sum.inr) = S := by
      ext (i | i) (j | j) <;> rfl
    have hSW_blocks : SW = Matrix.fromBlocks
        (A * S.submatrix Sum.inl Sum.inl * Aᵀ) (A * S.submatrix Sum.inl Sum.inr)
        (S.submatrix Sum.inr Sum.inl * Aᵀ) (S.submatrix Sum.inr Sum.inr) := by
      have hMT : Mᵀ = Matrix.fromBlocks Aᵀ 0 0 1 := by
        ext (i | i) (j | j) <;> simp [M, Matrix.one_apply, eq_comm]
      dsimp only [SW]
      conv_lhs => lhs; rhs; rw [← hblk]
      rw [hMT]
      dsimp only [M]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    have h11 : SW.submatrix Sum.inl Sum.inl = A * S.submatrix Sum.inl Sum.inl * Aᵀ := by
      rw [hSW_blocks]; ext i j; simp
    have h12 : SW.submatrix Sum.inl Sum.inr = A * S.submatrix Sum.inl Sum.inr := by
      rw [hSW_blocks]; ext i j; simp
    have h21 : SW.submatrix Sum.inr Sum.inl = S.submatrix Sum.inr Sum.inl * Aᵀ := by
      rw [hSW_blocks]; ext i j; simp
    have h22 : SW.submatrix Sum.inr Sum.inr = S.submatrix Sum.inr Sum.inr := by
      rw [hSW_blocks]; ext i j; simp
    rw [Matrix.gaussianCondCov_def, Matrix.gaussianCondCov_def, h11, h12, h21, h22]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [integral_congr_ae hnorm_ae, hR_moment, hSW_cov]

/-- Per-coordinate `mmseGiven` of a linear transform `A X₁` given `X₂` for a jointly Gaussian
vector `(X₁, X₂)` equals `(1 / (d : ℝ)) * trace (A * S.gaussianCondCov * Aᵀ)`. -/
theorem mmseGiven_gaussianJoint_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) (hZ_meas : Measurable Z)
    (A : Matrix (Fin d) ι ℝ) :
    let X₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
    let X₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
    mmseGiven P (fun ω ↦ A.toEuclideanLin (X₁ ω)) X₂ =
      (1 / (d : ℝ)) * (A * S.gaussianCondCov * Aᵀ).trace := by
  dsimp only
  rw [mmseGiven_def, mmse_def, integral_norm_sub_condExp_gaussianJoint hZ hS hZ_meas A]

/-- **Decision-theoretic MMSE equivalence for finite-support discrete designs**: given a finite
design `ξ : DiscreteDesign X`, independent prior `Θ ~ N(μ₀, Λ₀⁻¹)`, and noise
`E ~ N(0, diagonal (fun s ↦ (τ * ξ s)⁻¹))`, the total MMSE `(d : ℝ) * mmseGiven` of `A Θ`
given `Y = F Θ + E` equals `if d = 0 then 0 else bayesACriterion Λ₀ (Aᵀ * A) τ f ξ`. -/
theorem mmseGiven_linearGaussian_eq_bayesACriterion {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Ω → EuclideanSpace ℝ ι} (ξ : DiscreteDesign X) [DecidableEq ξ.support]
    {E : Ω → EuclideanSpace ℝ ξ.support} {μ₀ : EuclideanSpace ℝ ι} {Λ₀ : Matrix ι ι ℝ}
    (hΛ₀ : Λ₀.PosDef) {τ : ℝ} (hτ : 0 < τ) (f : X → ι → ℝ) (A : Matrix (Fin d) ι ℝ)
    (hΘ_meas : Measurable Θ) (hE_meas : Measurable E)
    (hΘ : HasLaw Θ (multivariateGaussian μ₀ Λ₀⁻¹) P)
    (hE : HasLaw E (multivariateGaussian 0 (Matrix.diagonal fun s : ξ.support ↦ (τ * ξ s.1)⁻¹)) P)
    (hind : Θ ⟂ᵢ[P] E) :
    let F : Matrix ξ.support ι ℝ := fun s j ↦ f s.1 j
    let Y : Ω → EuclideanSpace ℝ ξ.support := fun ω ↦ F.toEuclideanLin (Θ ω) + E ω
    (d : ℝ) * mmseGiven P (fun ω ↦ A.toEuclideanLin (Θ ω)) Y =
      (if d = 0 then 0 else bayesACriterion Λ₀ (Aᵀ * A) τ f ξ) := by
  dsimp only
  set F : Matrix ξ.support ι ℝ := fun s j ↦ f s.1 j
  set Y : Ω → EuclideanSpace ℝ ξ.support := fun ω ↦ F.toEuclideanLin (Θ ω) + E ω
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    let R : Matrix ξ.support ξ.support ℝ := Matrix.diagonal fun s : ξ.support ↦ (τ * ξ s.1)⁻¹
    have hR : R.PosDef := Matrix.PosDef.diagonal fun s ↦
      inv_pos.mpr (mul_pos hτ (ξ.apply_pos_of_mem_support s.2))
    let Z : Ω → EuclideanSpace ℝ (ι ⊕ ξ.support) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (Θ ω, Y ω)
    have hZ_meas : Measurable Z :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
        (hΘ_meas.prodMk ((F.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          hΘ_meas).add hE_meas))
    have hZ_law : HasLaw Z (multivariateGaussian (linearGaussianJointMean μ₀ F)
        (linearGaussianJointCov Λ₀⁻¹ R F)) P :=
      hasLaw_linearGaussianJoint hΛ₀.inv.posSemidef hR.posSemidef F hΘ hE hind
    have hcov_psd : (linearGaussianJointCov Λ₀⁻¹ R F).PosSemidef :=
      linearGaussianJointCov_posSemidef hΛ₀.inv.posSemidef hR.posSemidef F
    have hmmse := mmseGiven_gaussianJoint_eq_trace hZ_law hcov_psd hZ_meas A
    have hX₁ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) = Θ := funext fun ω ↦ by
      simp [Z]
    have hX₂ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) = Y := funext fun ω ↦ by
      simp [Z]
    rw [hX₁, hX₂] at hmmse
    have hR_inv : R⁻¹ = Matrix.diagonal fun s : ξ.support ↦ τ * ξ s.1 :=
      Matrix.inv_eq_right_inv <| by
        rw [Matrix.diagonal_mul_diagonal]
        ext s t
        by_cases hst : s = t
        · subst hst
          have hpos : τ * ξ s.1 ≠ 0 :=
            (mul_pos hτ (ξ.apply_pos_of_mem_support s.2)).ne'
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [inv_mul_cancel₀ hpos]
        · simp [Matrix.diagonal_apply_ne _ hst, Matrix.one_apply_ne hst]
    have hcond : (linearGaussianJointCov Λ₀⁻¹ R F).gaussianCondCov =
        (bayesInfoMatrix Λ₀ τ f ξ)⁻¹ := by
      rw [linearGaussianJointCov_gaussianCondCov_eq hΛ₀.inv hR F,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛ₀.isUnit),
        hR_inv]
      congr 1
      rw [bayesInfoMatrix_def, infoMatrix_def]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        elemInfoMatrix_apply, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_attach (s := ξ.support) fun x ↦ τ * (ξ x * (f x i * f x j))]
      calc ((Fᵀ * Matrix.diagonal fun s : ξ.support ↦ τ * ξ s.1) * F) i j
          = ∑ s : ξ.support, (Fᵀ * Matrix.diagonal fun s : ξ.support ↦ τ * ξ s.1) i s * F s j := by
              rw [Matrix.mul_apply]
        _ = ∑ s : ξ.support, (F s i * (τ * ξ s.1)) * f s.1 j := by
              refine Finset.sum_congr rfl fun (s : ξ.support) _ ↦ ?_
              rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        _ = ∑ s ∈ ξ.support.attach, τ * (ξ s.1 * (f s.1 i * f s.1 j)) := by
              refine Finset.sum_congr rfl fun (s : ξ.support) _ ↦ ?_
              dsimp only [F]
              ring
    rw [hmmse, hcond, bayesACriterion_def,
      Matrix.trace_mul_comm (A * (bayesInfoMatrix Λ₀ τ f ξ)⁻¹) Aᵀ, Matrix.mul_assoc Aᵀ]
    simp only [one_div]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd), one_mul]

/-- **Decision-theoretic MMSE equivalence for i.i.d. empirical designs**: for `n ≥ 1` trials
`x : Fin n → X` with total precision `τ` (each observation having precision `τ / n`, i.e.
`E ~ N(0, (n / τ) • 1)`), the total MMSE `(d : ℝ) * mmseGiven` of `A Θ` given `Y = F Θ + E`
equals `if d = 0 then 0 else bayesACriterion Λ₀ (Aᵀ * A) τ f (DiscreteDesign.empiricalFin hn x)`. -/
theorem mmseGiven_linearGaussian_empiricalFin_eq_bayesACriterion {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Θ : Ω → EuclideanSpace ℝ ι} {E : Ω → EuclideanSpace ℝ (Fin n)}
    {μ₀ : EuclideanSpace ℝ ι} {Λ₀ : Matrix ι ι ℝ} (hΛ₀ : Λ₀.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (f : X → ι → ℝ) (x : Fin n → X) (A : Matrix (Fin d) ι ℝ)
    (hΘ_meas : Measurable Θ) (hE_meas : Measurable E)
    (hΘ : HasLaw Θ (multivariateGaussian μ₀ Λ₀⁻¹) P)
    (hE : HasLaw E (multivariateGaussian 0 ((τ / (n : ℝ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hind : Θ ⟂ᵢ[P] E) :
    let F : Matrix (Fin n) ι ℝ := fun i j ↦ f (x i) j
    let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ F.toEuclideanLin (Θ ω) + E ω
    (d : ℝ) * mmseGiven P (fun ω ↦ A.toEuclideanLin (Θ ω)) Y =
      (if d = 0 then 0 else
        bayesACriterion Λ₀ (Aᵀ * A) τ f (DiscreteDesign.empiricalFin hn x)) := by
  dsimp only
  set F : Matrix (Fin n) ι ℝ := fun i j ↦ f (x i) j
  set Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ F.toEuclideanLin (Θ ω) + E ω
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    have htn_pos : 0 < τ / (n : ℝ) := div_pos hτ (Nat.cast_pos.mpr hn)
    let R : Matrix (Fin n) (Fin n) ℝ := (τ / (n : ℝ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hR : R.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr htn_pos)
    let Z : Ω → EuclideanSpace ℝ (ι ⊕ Fin n) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (Θ ω, Y ω)
    have hZ_meas : Measurable Z :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
        (hΘ_meas.prodMk ((F.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          hΘ_meas).add hE_meas))
    have hZ_law : HasLaw Z (multivariateGaussian (linearGaussianJointMean μ₀ F)
        (linearGaussianJointCov Λ₀⁻¹ R F)) P :=
      hasLaw_linearGaussianJoint hΛ₀.inv.posSemidef hR.posSemidef F hΘ hE hind
    have hcov_psd : (linearGaussianJointCov Λ₀⁻¹ R F).PosSemidef :=
      linearGaussianJointCov_posSemidef hΛ₀.inv.posSemidef hR.posSemidef F
    have hmmse := mmseGiven_gaussianJoint_eq_trace hZ_law hcov_psd hZ_meas A
    have hX₁ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) = Θ := funext fun ω ↦ by
      simp [Z]
    have hX₂ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) = Y := funext fun ω ↦ by
      simp [Z]
    rw [hX₁, hX₂] at hmmse
    have hR_inv : R⁻¹ = (τ / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.inv_eq_right_inv <| by
        dsimp only [R]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ htn_pos.ne', one_smul,
          Matrix.mul_one]
    have hcond : (linearGaussianJointCov Λ₀⁻¹ R F).gaussianCondCov =
        (bayesInfoMatrix Λ₀ τ f (DiscreteDesign.empiricalFin hn x))⁻¹ := by
      rw [linearGaussianJointCov_gaussianCondCov_eq hΛ₀.inv hR F,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛ₀.isUnit),
        hR_inv]
      congr 1
      rw [bayesInfoMatrix_def, infoMatrix_empiricalFin]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        elemInfoMatrix_apply, Finset.mul_sum]
      congr 1
      calc (Fᵀ * (τ / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) * F) i j
          = ((τ / (n : ℝ)) • (Fᵀ * F)) i j := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = (τ / (n : ℝ)) * ∑ k : Fin n, F k i * F k j := by
              rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
              rfl
        _ = ∑ k : Fin n, τ * ((n : ℝ)⁻¹ * (f (x k) i * f (x k) j)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [F]
              ring
    rw [hmmse, hcond, bayesACriterion_def,
      Matrix.trace_mul_comm (A * (bayesInfoMatrix Λ₀ τ f (DiscreteDesign.empiricalFin hn x))⁻¹) Aᵀ,
      Matrix.mul_assoc Aᵀ]
    simp only [one_div]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd), one_mul]

end MMSEEquivalence

end ProbabilityTheory

/-! ### 3. Gaussian Mutual Information = Bayesian $D$-Gain -/

namespace InformationTheory

section GaussianKLAndMI

open ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma map_sumEquivProd_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {m : EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hZ : HasLaw Z (multivariateGaussian m S) P)
    (hS : S.PosSemidef) :
    let X₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
    let X₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
    ((P.map fun ω ↦ (X₁ ω, X₂ ω)).fst.prod (P.map fun ω ↦ (X₁ ω, X₂ ω)).snd).map
        EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv =
      multivariateGaussian m
        (Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) 0 0 (S.submatrix Sum.inr Sum.inr)) := by
  let X₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
  let X₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  let hm₁ := (EuclideanSpace.sumEquivProd m).1
  let hm₂ := (EuclideanSpace.sumEquivProd m).2
  have hS₁₁ : S₁₁.PosSemidef := hS.submatrix Sum.inl
  have hS₂₂ : S₂₂.PosSemidef := hS.submatrix Sum.inr
  have hX₁_law : (P.map fun ω ↦ (X₁ ω, X₂ ω)).fst = multivariateGaussian hm₁ S₁₁ := by
    have h1 : (P.map fun ω ↦ (X₁ ω, X₂ ω)).fst = P.map X₁ :=
      Measure.fst_map_prodMk₀ (by fun_prop) (by fun_prop)
    let L₁ : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols 1 0
    have hL₁ : ∀ z : EuclideanSpace ℝ (ι ⊕ κ), L₁.toEuclideanLin z =
        (EuclideanSpace.sumEquivProd z).1 := fun z ↦ by
      ext i
      simp [L₁]
    have hfun : X₁ = (fun z ↦ L₁.toEuclideanLin z + 0) ∘ Z := funext fun ω ↦ by
      simp [X₁, hL₁]
    rw [h1, hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian m hS L₁ 0, add_zero, hL₁]
    congr 1
    have hblk : Matrix.fromBlocks S₁₁ (S.submatrix Sum.inl Sum.inr)
        (S.submatrix Sum.inr Sum.inl) S₂₂ = S := by ext (i | i) (j | j) <;> rfl
    rw [← hblk]
    have hLT : L₁ᵀ = Matrix.fromRows 1 0 := by
      ext (i | i) j <;> simp [L₁, Matrix.one_apply, eq_comm]
    rw [hLT, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hX₂_law : (P.map fun ω ↦ (X₁ ω, X₂ ω)).snd = multivariateGaussian hm₂ S₂₂ := by
    have h2 : (P.map fun ω ↦ (X₁ ω, X₂ ω)).snd = P.map X₂ :=
      Measure.snd_map_prodMk₀ (by fun_prop) (by fun_prop)
    let L₂ : Matrix κ (ι ⊕ κ) ℝ := Matrix.fromCols 0 1
    have hL₂ : ∀ z : EuclideanSpace ℝ (ι ⊕ κ), L₂.toEuclideanLin z =
        (EuclideanSpace.sumEquivProd z).2 := fun z ↦ by
      ext i
      simp [L₂]
    have hfun : X₂ = (fun z ↦ L₂.toEuclideanLin z + 0) ∘ Z := funext fun ω ↦ by
      simp [X₂, hL₂]
    rw [h2, hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian m hS L₂ 0, add_zero, hL₂]
    congr 1
    have hblk : Matrix.fromBlocks S₁₁ (S.submatrix Sum.inl Sum.inr)
        (S.submatrix Sum.inr Sum.inl) S₂₂ = S := by ext (i | i) (j | j) <;> rfl
    have hLT : L₂ᵀ = Matrix.fromRows 0 1 := by
      ext (i | i) j <;> simp [L₂, Matrix.one_apply, eq_comm]
    nth_rw 1 [← hblk]
    rw [hLT, Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add]
    ext i j; simp
  dsimp only
  change ((P.map fun ω ↦ (X₁ ω, X₂ ω)).fst.prod (P.map fun ω ↦ (X₁ ω, X₂ ω)).snd).map
      (EuclideanSpace.sumEquivProd.symm :
        EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ (ι ⊕ κ)) = _
  rw [hX₁_law, hX₂_law]
  have hm_eq : EuclideanSpace.sumEquivProd.symm (hm₁, hm₂) = m :=
    EuclideanSpace.sumEquivProd.symm_apply_apply m
  simpa only [hm_eq] using map_sumEquivProd_symm_prod_multivariateGaussian hm₁ hS₁₁ hm₂ hS₂₂

/-- Finiteness of mutual information for jointly nondegenerate Gaussian random vectors. -/
theorem mutualInfoRV_gaussian_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {m : EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hZ : HasLaw Z (multivariateGaussian m S) P)
    (hS : S.PosDef) :
    mutualInfoRV (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P ≠ ∞ := by
  let X₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
  let X₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₁₁ : S₁₁.PosDef := hS.submatrix Sum.inl_injective
  have hS₂₂ : S₂₂.PosDef := hS.submatrix Sum.inr_injective
  let e : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ≃ᵐ EuclideanSpace ℝ (ι ⊕ κ) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  have hjoint : (P.map fun ω ↦ (X₁ ω, X₂ ω)).map e = multivariateGaussian m S := by
    have h1 : (P.map fun ω ↦ (X₁ ω, X₂ ω)) = (multivariateGaussian m S).map
        (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (ι ⊕ κ) → _) := by
      rw [← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
      rfl
    rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id
    funext z; exact EuclideanSpace.sumEquivProd.symm_apply_apply z
  have hblk_pd : (Matrix.fromBlocks S₁₁ 0 0 S₂₂).PosDef := posDef_fromBlocks_zero hS₁₁ hS₂₂
  rw [mutualInfoRV_def, mutualInfo_def, ← klDiv_map_measurableEquiv _ _ e, hjoint,
    map_sumEquivProd_multivariateGaussian hZ hS.posSemidef]
  exact klDiv_multivariateGaussian_ne_top hS hblk_pd

/-- **Gaussian mutual information equals half the Schur-complement log-determinant ratio**:
`(mutualInfoRV X₁ X₂ P).toReal = 2⁻¹ * (log (det S₁₁) - log (det S.gaussianCondCov))`. -/
theorem toReal_mutualInfoRV_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {m : EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hZ : HasLaw Z (multivariateGaussian m S) P)
    (hS : S.PosDef) :
    (mutualInfoRV (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P).toReal =
      2⁻¹ * (Real.log (S.submatrix Sum.inl Sum.inl).det - Real.log S.gaussianCondCov.det) := by
  let X₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
  let X₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₁₁ : S₁₁.PosDef := hS.submatrix Sum.inl_injective
  have hS₂₂ : S₂₂.PosDef := hS.submatrix Sum.inr_injective
  let e : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ≃ᵐ EuclideanSpace ℝ (ι ⊕ κ) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  have hjoint : (P.map fun ω ↦ (X₁ ω, X₂ ω)).map e = multivariateGaussian m S := by
    have h1 : (P.map fun ω ↦ (X₁ ω, X₂ ω)) = (multivariateGaussian m S).map
        (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (ι ⊕ κ) → _) := by
      rw [← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
      rfl
    rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id
    funext z; exact EuclideanSpace.sumEquivProd.symm_apply_apply z
  have hblk_pd : (Matrix.fromBlocks S₁₁ 0 0 S₂₂).PosDef := posDef_fromBlocks_zero hS₁₁ hS₂₂
  rw [mutualInfoRV_def, mutualInfo_def, ← klDiv_map_measurableEquiv _ _ e, hjoint,
    map_sumEquivProd_multivariateGaussian hZ hS.posSemidef,
    toReal_klDiv_multivariateGaussian m m hS hblk_pd]
  have hblk_inv : (Matrix.fromBlocks S₁₁ 0 0 S₂₂)⁻¹ = Matrix.fromBlocks S₁₁⁻¹ 0 0 S₂₂⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₁₁.isUnit)]
      · simp
      · simp
      · simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂.isUnit)]
  have hS_blk : S = Matrix.fromBlocks S₁₁ (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inr Sum.inl) S₂₂ := by ext (i | i) (j | j) <;> rfl
  have htr : ((Matrix.fromBlocks S₁₁ 0 0 S₂₂)⁻¹ * S).trace =
      (Fintype.card (ι ⊕ κ) : ℝ) := by
    rw [hblk_inv]
    conv_lhs => rhs; rw [hS_blk]
    rw [Matrix.fromBlocks_multiply, Matrix.trace]
    change ∑ x : ι ⊕ κ, Matrix.fromBlocks
        (S₁₁⁻¹ * S₁₁ + (0 : Matrix ι κ ℝ) * S.submatrix Sum.inr Sum.inl)
        (S₁₁⁻¹ * S.submatrix Sum.inl Sum.inr + (0 : Matrix ι κ ℝ) * S₂₂)
        ((0 : Matrix κ ι ℝ) * S₁₁ + S₂₂⁻¹ * S.submatrix Sum.inr Sum.inl)
        ((0 : Matrix κ ι ℝ) * S.submatrix Sum.inl Sum.inr + S₂₂⁻¹ * S₂₂) x x =
      (Fintype.card (ι ⊕ κ) : ℝ)
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : ι, (Matrix.fromBlocks
        (S₁₁⁻¹ * S₁₁ + (0 : Matrix ι κ ℝ) * S.submatrix Sum.inr Sum.inl)
        (S₁₁⁻¹ * S.submatrix Sum.inl Sum.inr + (0 : Matrix ι κ ℝ) * S₂₂)
        ((0 : Matrix κ ι ℝ) * S₁₁ + S₂₂⁻¹ * S.submatrix Sum.inr Sum.inl)
        ((0 : Matrix κ ι ℝ) * S.submatrix Sum.inl Sum.inr + S₂₂⁻¹ * S₂₂)
        (Sum.inl i) (Sum.inl i)) = (Fintype.card ι : ℝ) := by
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_mul, add_zero,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₁₁.isUnit),
        Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h2 : ∑ j : κ, (Matrix.fromBlocks
        (S₁₁⁻¹ * S₁₁ + (0 : Matrix ι κ ℝ) * S.submatrix Sum.inr Sum.inl)
        (S₁₁⁻¹ * S.submatrix Sum.inl Sum.inr + (0 : Matrix ι κ ℝ) * S₂₂)
        ((0 : Matrix κ ι ℝ) * S₁₁ + S₂₂⁻¹ * S.submatrix Sum.inr Sum.inl)
        ((0 : Matrix κ ι ℝ) * S.submatrix Sum.inl Sum.inr + S₂₂⁻¹ * S₂₂)
        (Sum.inr j) (Sum.inr j)) = (Fintype.card κ : ℝ) := by
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, zero_add,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂.isUnit),
        Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [h1, h2, Fintype.card_sum, Nat.cast_add]
  have hdet_blk : (Matrix.fromBlocks S₁₁ 0 (0 : Matrix κ ι ℝ) S₂₂).det = S₁₁.det * S₂₂.det :=
    Matrix.det_fromBlocks_zero₁₂ S₁₁ 0 S₂₂
  have hdet_schur : S.det = S₂₂.det * S.gaussianCondCov.det := by
    let _ := hS₂₂.isUnit.invertible
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂]
    nth_rw 1 [hS_blk]
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
  have hS₁₁_pos := hS₁₁.det_pos
  have hS₂₂_pos := hS₂₂.det_pos
  have hS_cond_pos := hS.gaussianCondCov.det_pos
  rw [sub_self, map_zero, inner_zero_right, add_zero, htr,
    Real.log_div hblk_pd.det_pos.ne' hS.det_pos.ne', hdet_blk, hdet_schur,
    Real.log_mul hS₁₁_pos.ne' hS₂₂_pos.ne', Real.log_mul hS₂₂_pos.ne' hS_cond_pos.ne']
  ring

/-- **Linear-Gaussian mutual information equals Bayesian $D$-gain**:
for independent `Θ ~ N(μ₀, Λ₀⁻¹)` and `E ~ N(0, R)` with `Y = F Θ + E`,
`(mutualInfoRV Θ Y P).toReal = 2⁻¹ * (log det (Λ₀ + Fᵀ R⁻¹ F) - log det Λ₀)`. -/
theorem toReal_mutualInfoRV_linearGaussian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Θ : Ω → EuclideanSpace ℝ ι} {E : Ω → EuclideanSpace ℝ κ}
    {μ₀ : EuclideanSpace ℝ ι} {Λ₀ : Matrix ι ι ℝ} (hΛ₀ : Λ₀.PosDef)
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (F : Matrix κ ι ℝ)
    (hΘ : HasLaw Θ (multivariateGaussian μ₀ Λ₀⁻¹) P)
    (hE : HasLaw E (multivariateGaussian 0 R) P) (hind : Θ ⟂ᵢ[P] E) :
    let Y : Ω → EuclideanSpace ℝ κ := fun ω ↦ F.toEuclideanLin (Θ ω) + E ω
    (mutualInfoRV Θ Y P).toReal =
      2⁻¹ * (Real.log (Λ₀ + Fᵀ * R⁻¹ * F).det - Real.log Λ₀.det) := by
  dsimp only
  let Z : Ω → EuclideanSpace ℝ (ι ⊕ κ) :=
    fun ω ↦ EuclideanSpace.sumEquivProd.symm (Θ ω, F.toEuclideanLin (Θ ω) + E ω)
  have hZ_law := hasLaw_linearGaussianJoint hΛ₀.inv.posSemidef hR.posSemidef F hΘ hE hind
  have hS_pd := linearGaussianJointCov_posDef hΛ₀.inv hR F
  have hmi := toReal_mutualInfoRV_gaussian hZ_law hS_pd
  have hX₁ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) = Θ := funext fun ω ↦ by simp [Z]
  have hX₂ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) =
      fun ω ↦ F.toEuclideanLin (Θ ω) + E ω := funext fun ω ↦ by simp [Z]
  rw [hX₁, hX₂, linearGaussianJointCov_submatrix_inl,
    linearGaussianJointCov_gaussianCondCov_eq hΛ₀.inv hR F,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛ₀.isUnit)] at hmi
  rw [hmi, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Ring.inverse_eq_inv, Real.log_inv, Real.log_inv]
  ring

/-- **Linear-Gaussian mutual information for an empirical design `empiricalFin hn x`** equals
`2⁻¹ * (log det (bayesInfoMatrix Λ₀ τ f (empiricalFin hn x)) - log det Λ₀)`. -/
theorem toReal_mutualInfoRV_linearGaussian_empiricalFin {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Θ : Ω → EuclideanSpace ℝ ι}
    {E : Ω → EuclideanSpace ℝ (Fin n)} {μ₀ : EuclideanSpace ℝ ι} {Λ₀ : Matrix ι ι ℝ}
    (hΛ₀ : Λ₀.PosDef) {τ : ℝ} (hτ : 0 < τ) (f : X → ι → ℝ) (x : Fin n → X)
    (hΘ : HasLaw Θ (multivariateGaussian μ₀ Λ₀⁻¹) P)
    (hE : HasLaw E (multivariateGaussian 0 ((τ / (n : ℝ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hind : Θ ⟂ᵢ[P] E) :
    let F : Matrix (Fin n) ι ℝ := fun i j ↦ f (x i) j
    let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ F.toEuclideanLin (Θ ω) + E ω
    (mutualInfoRV Θ Y P).toReal =
      2⁻¹ * (Real.log (bayesInfoMatrix Λ₀ τ f (DiscreteDesign.empiricalFin hn x)).det -
        Real.log Λ₀.det) := by
  dsimp only
  set F : Matrix (Fin n) ι ℝ := fun i j ↦ f (x i) j
  have htn_pos : 0 < τ / (n : ℝ) := div_pos hτ (Nat.cast_pos.mpr hn)
  let R : Matrix (Fin n) (Fin n) ℝ := (τ / (n : ℝ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hR : R.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr htn_pos)
  have hR_inv : R⁻¹ = (τ / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      dsimp only [R]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ htn_pos.ne', one_smul,
        Matrix.mul_one]
  have heq : Λ₀ + Fᵀ * R⁻¹ * F = bayesInfoMatrix Λ₀ τ f (DiscreteDesign.empiricalFin hn x) := by
    rw [hR_inv, bayesInfoMatrix_def, infoMatrix_empiricalFin]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      elemInfoMatrix_apply, Finset.mul_sum]
    congr 1
    calc (Fᵀ * (τ / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) * F) i j
        = ((τ / (n : ℝ)) • (Fᵀ * F)) i j := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (τ / (n : ℝ)) * ∑ k : Fin n, F k i * F k j := by
            rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
            rfl
      _ = ∑ k : Fin n, τ * ((n : ℝ)⁻¹ * (f (x k) i * f (x k) j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [F]
            ring
  rw [toReal_mutualInfoRV_linearGaussian_eq hΛ₀ hR F hΘ hE hind, heq]

end GaussianKLAndMI

end InformationTheory
