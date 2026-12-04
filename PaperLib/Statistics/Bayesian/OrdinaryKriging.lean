module

public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Star.Real

/-!
# Simple Kriging, Ordinary Kriging, and Constant-Mean Normal Likelihood Optimality

This module specializes the generalized least squares (GLS) and universal kriging theory of
`PaperLib.Statistics.Bayesian.UniversalKriging` to known-mean simple kriging and constant-trend
ordinary kriging over finite index sets:

1. **Simple kriging predictors (`ProbabilityTheory.simpleKrigingMean`,
   `ProbabilityTheory.simpleKrigingVar`, `ProbabilityTheory.simpleKrigingStd`)**: exact
   training-site interpolation under nonsingular correlation matrices ($\det \Psi \ne 0$), strict
   positivity of the simple kriging predictive variance when the $(n + 1) \times (n + 1)$ bordered
   correlation matrix is positive definite, and affine location-scale equivariance under
   $z_i = a y_i + b$.
2. **Constant-trend ordinary kriging (`ProbabilityTheory.constDesign`,
   `ProbabilityTheory.ordinaryKrigingMean`, `ProbabilityTheory.ordinaryKrigingVarMLE`,
   `ProbabilityTheory.constMeanMvnPDF`)**: unconditional identification of the 1-parameter GLS
   estimator and profile variance MLE at `constDesign n` with `ordinaryKrigingMean` and
   `ordinaryKrigingVarMLE`, together with the exact decomposition of universal kriging predictive
   mean and variance into simple kriging plus the constant-mean estimation penalty
   $\sigma^2 (1 - \mathbf{1}^\top \Psi^{-1} v)^2 / (\mathbf{1}^\top \Psi^{-1} \mathbf{1})$.
3. **Affine equivariance and joint Gaussian likelihood maximization**: affine equivariance of
   `ordinaryKrigingMean` and `ordinaryKrigingVarMLE` on nonempty positive definite systems, global
   joint maximization of the constant-mean multivariate normal density `constMeanMvnPDF` over all
   $(\mu, \sigma^2) \in \mathbb{R} \times (0, \infty)$ with sharp uniqueness (`iff`), and a concrete
   nontrivial two-node witness on `Fin 2`.

## Main declarations

* `ProbabilityTheory.simpleKrigingMean`, `ProbabilityTheory.simpleKrigingVar`,
  `ProbabilityTheory.simpleKrigingStd`: known-mean simple kriging predictive mean, variance, and
  standard deviation.
* `ProbabilityTheory.constDesign`, `ProbabilityTheory.ordinaryKrigingMean`,
  `ProbabilityTheory.ordinaryKrigingVarMLE`, `ProbabilityTheory.constMeanMvnPDF`: constant trend
  design matrix $F_{\mathrm{const}}(n) \in \mathbb{R}^{n \times 1}$, ordinary kriging GLS mean
  $\hat{\mu}_{\mathrm{OK}}$, profile variance MLE $\hat{\sigma}_{\mathrm{OK}}^2$, and constant-mean
  multivariate normal likelihood density $p_{\mathrm{MVN}}$.
* `ProbabilityTheory.simpleKrigingMean_col_eq`,
  `ProbabilityTheory.posDef_of_fromBlocks_posDef`,
  `ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef`,
  `ProbabilityTheory.simpleKrigingMean_affine`, `ProbabilityTheory.simpleKrigingVar_scale`,
  `ProbabilityTheory.simpleKrigingStd_scale`: training-site interpolation, bordered Schur
  positivity, and affine equivariance of simple kriging.
* `ProbabilityTheory.glsEstimator_constDesign_apply`,
  `ProbabilityTheory.glsVarianceMLE_constDesign`,
  `ProbabilityTheory.krigingMean_constDesign`,
  `ProbabilityTheory.krigingVariance_constDesign`: exact bridge from universal kriging at
  `constDesign n` to simple and ordinary kriging.
* `ProbabilityTheory.ordinaryKrigingMean_affine`,
  `ProbabilityTheory.ordinaryKrigingVarMLE_affine`,
  `ProbabilityTheory.constMeanMvnPDF_le_ordinaryKriging`,
  `ProbabilityTheory.constMeanMvnPDF_eq_ordinaryKriging_iff`,
  `ProbabilityTheory.exists_nontrivial_ordinaryKriging_witness`: affine equivariance, joint
  likelihood maximization and uniqueness, and nontrivial `Fin 2` witness.
-/

@[expose] public section

open scoped Matrix Real

namespace ProbabilityTheory

/-! ### Simple and ordinary kriging predictors and constant-mean normal density -/

section Definitions

/-- One-column constant trend design matrix $F_{\mathrm{const}}(n) \in \mathbb{R}^{n \times 1}$ with
all entries equal to $1$. -/
def constDesign (n : Type*) : Matrix n (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Unfolding equation for `ProbabilityTheory.constDesign`. -/
lemma constDesign_def (n : Type*) :
    constDesign n = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.constDesign`. -/
@[simp, grind =]
lemma constDesign_apply (n : Type*) (i : n) (j : Fin 1) :
    constDesign n i j = 1 := rfl

section FintypeDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Simple kriging predictive mean
$m_{\mathrm{SK}}(\Psi, v, y, \mu) = \mu + (y - \mu \mathbf{1})^\top \Psi^{-1} v$. -/
noncomputable def simpleKrigingMean (Ψ : Matrix n n ℝ) (v y : n → ℝ) (μ : ℝ) : ℝ :=
  μ + dotProduct (y - μ • (fun _ ↦ 1)) (Ψ⁻¹ *ᵥ v)

/-- Unfolding equation for `ProbabilityTheory.simpleKrigingMean`. -/
@[grind =]
lemma simpleKrigingMean_def (Ψ : Matrix n n ℝ) (v y : n → ℝ) (μ : ℝ) :
    simpleKrigingMean Ψ v y μ = μ + dotProduct (y - μ • (fun _ ↦ 1)) (Ψ⁻¹ *ᵥ v) := rfl

/-- At zero cross-covariance vector $v = 0$, the simple kriging predictive mean equals $\mu$. -/
@[simp, grind =]
lemma simpleKrigingMean_zero_cov (Ψ : Matrix n n ℝ) (y : n → ℝ) (μ : ℝ) :
    simpleKrigingMean Ψ 0 y μ = μ := by
  simp [simpleKrigingMean_def]

/-- For a constant observation vector $y = \mu \mathbf{1}$, the simple kriging predictive mean
equals $\mu$. -/
@[simp, grind =]
lemma simpleKrigingMean_const_obs (Ψ : Matrix n n ℝ) (v : n → ℝ) (μ : ℝ) :
    simpleKrigingMean Ψ v (μ • fun _ ↦ 1) μ = μ := by
  simp [simpleKrigingMean_def]

/-- Simple kriging predictive variance
$s_{\mathrm{SK}}^2(\Psi, v, \sigma^2) = \sigma^2 (1 - v^\top \Psi^{-1} v)$. -/
noncomputable def simpleKrigingVar (Ψ : Matrix n n ℝ) (v : n → ℝ) (σSq : ℝ) : ℝ :=
  σSq * (1 - dotProduct v (Ψ⁻¹ *ᵥ v))

/-- Unfolding equation for `ProbabilityTheory.simpleKrigingVar`. -/
@[grind =]
lemma simpleKrigingVar_def (Ψ : Matrix n n ℝ) (v : n → ℝ) (σSq : ℝ) :
    simpleKrigingVar Ψ v σSq = σSq * (1 - dotProduct v (Ψ⁻¹ *ᵥ v)) := rfl

/-- At zero cross-covariance vector $v = 0$, the simple kriging predictive variance equals
$\sigma^2$. -/
@[simp, grind =]
lemma simpleKrigingVar_zero_cov (Ψ : Matrix n n ℝ) (σSq : ℝ) :
    simpleKrigingVar Ψ 0 σSq = σSq := by
  simp [simpleKrigingVar_def]

/-- At zero process variance scale $\sigma^2 = 0$, the simple kriging predictive variance vanishes.
-/
@[simp, grind =]
lemma simpleKrigingVar_zero_scale (Ψ : Matrix n n ℝ) (v : n → ℝ) :
    simpleKrigingVar Ψ v 0 = 0 := by
  simp [simpleKrigingVar_def]

/-- Simple kriging predictive standard deviation
$s_{\mathrm{SK}}(\Psi, v, \sigma) = \sigma \sqrt{1 - v^\top \Psi^{-1} v}$. -/
noncomputable def simpleKrigingStd (Ψ : Matrix n n ℝ) (v : n → ℝ) (σ : ℝ) : ℝ :=
  σ * √(1 - dotProduct v (Ψ⁻¹ *ᵥ v))

/-- Unfolding equation for `ProbabilityTheory.simpleKrigingStd`. -/
@[grind =]
lemma simpleKrigingStd_def (Ψ : Matrix n n ℝ) (v : n → ℝ) (σ : ℝ) :
    simpleKrigingStd Ψ v σ = σ * √(1 - dotProduct v (Ψ⁻¹ *ᵥ v)) := rfl

/-- At zero cross-covariance vector $v = 0$, the simple kriging predictive standard deviation equals
$\sigma$. -/
@[simp, grind =]
lemma simpleKrigingStd_zero_cov (Ψ : Matrix n n ℝ) (σ : ℝ) :
    simpleKrigingStd Ψ 0 σ = σ := by
  simp [simpleKrigingStd_def]

/-- At zero scale $\sigma = 0$, the simple kriging predictive standard deviation vanishes. -/
@[simp, grind =]
lemma simpleKrigingStd_zero_scale (Ψ : Matrix n n ℝ) (v : n → ℝ) :
    simpleKrigingStd Ψ v 0 = 0 := by
  simp [simpleKrigingStd_def]

/-- Ordinary kriging GLS constant-trend estimator
$\hat{\mu}_{\mathrm{OK}}(\Psi, y) =
(\mathbf{1}^\top \Psi^{-1} y) / (\mathbf{1}^\top \Psi^{-1} \mathbf{1})$. -/
noncomputable def ordinaryKrigingMean (Ψ : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ y) / dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ (fun _ ↦ 1))

/-- Unfolding equation for `ProbabilityTheory.ordinaryKrigingMean`. -/
@[grind =]
lemma ordinaryKrigingMean_def (Ψ : Matrix n n ℝ) (y : n → ℝ) :
    ordinaryKrigingMean Ψ y =
      dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ y) / dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) := rfl

/-- The ordinary kriging mean estimator vanishes at the zero observation vector. -/
@[simp, grind =]
lemma ordinaryKrigingMean_zero (Ψ : Matrix n n ℝ) :
    ordinaryKrigingMean Ψ 0 = 0 := by
  simp [ordinaryKrigingMean_def]

/-- Ordinary kriging profile variance maximum likelihood estimator
$\hat{\sigma}_{\mathrm{OK}}^2(\Psi, y) = |n|^{-1}
(y - \hat{\mu}_{\mathrm{OK}}(\Psi, y)\mathbf{1})^\top \Psi^{-1}
(y - \hat{\mu}_{\mathrm{OK}}(\Psi, y)\mathbf{1})$. -/
noncomputable def ordinaryKrigingVarMLE (Ψ : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  dotProduct (y - ordinaryKrigingMean Ψ y • (fun _ ↦ 1))
    (Ψ⁻¹ *ᵥ (y - ordinaryKrigingMean Ψ y • (fun _ ↦ 1))) / (Fintype.card n : ℝ)

/-- Unfolding equation for `ProbabilityTheory.ordinaryKrigingVarMLE`. -/
@[grind =]
lemma ordinaryKrigingVarMLE_def (Ψ : Matrix n n ℝ) (y : n → ℝ) :
    ordinaryKrigingVarMLE Ψ y =
      dotProduct (y - ordinaryKrigingMean Ψ y • (fun _ ↦ 1))
        (Ψ⁻¹ *ᵥ (y - ordinaryKrigingMean Ψ y • (fun _ ↦ 1))) / (Fintype.card n : ℝ) := rfl

/-- The ordinary kriging variance MLE vanishes at the zero observation vector. -/
@[simp, grind =]
lemma ordinaryKrigingVarMLE_zero (Ψ : Matrix n n ℝ) :
    ordinaryKrigingVarMLE Ψ 0 = 0 := by
  simp [ordinaryKrigingVarMLE_def]

/-- Constant-mean multivariate normal likelihood density
$p_{\mathrm{MVN}}(\Psi, y, \mu, \sigma^2) =
((2\pi)^{|n|/2} \sqrt{\det \Psi}\, (\sigma^2)^{|n|/2})^{-1}
\exp\bigl(-\frac{(y - \mu\mathbf{1})^\top \Psi^{-1}(y - \mu\mathbf{1})}{2\sigma^2}\bigr)$. -/
noncomputable def constMeanMvnPDF (Ψ : Matrix n n ℝ) (y : n → ℝ) (μ σSq : ℝ) : ℝ :=
  ((2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) * √Ψ.det *
    σSq ^ ((Fintype.card n : ℝ) / 2))⁻¹ *
    Real.exp (-dotProduct (y - μ • (fun _ ↦ 1)) (Ψ⁻¹ *ᵥ (y - μ • (fun _ ↦ 1))) / (2 * σSq))

/-- Unfolding equation for `ProbabilityTheory.constMeanMvnPDF`. -/
@[grind =]
lemma constMeanMvnPDF_def (Ψ : Matrix n n ℝ) (y : n → ℝ) (μ σSq : ℝ) :
    constMeanMvnPDF Ψ y μ σSq =
      ((2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) * √Ψ.det *
        σSq ^ ((Fintype.card n : ℝ) / 2))⁻¹ *
        Real.exp (-dotProduct (y - μ • (fun _ ↦ 1))
          (Ψ⁻¹ *ᵥ (y - μ • (fun _ ↦ 1))) / (2 * σSq)) := rfl

end FintypeDefs

end Definitions

/-! ### Simple kriging interpolation, Schur positivity, and affine equivariance -/

section SimpleKrigingOptimality

/-- If the bordered $(n + 1) \times (n + 1)$ correlation block matrix
$\begin{psmallmatrix} \Psi & v \\ v^\top & 1 \end{psmallmatrix}$ is positive definite, then its
leading principal block $\Psi$ is positive definite. -/
theorem posDef_of_fromBlocks_posDef {n : Type*} {Ψ : Matrix n n ℝ} {v : n → ℝ}
    (hB : (Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef) :
    Ψ.PosDef := by
  have hsub := hB.submatrix Sum.inl_injective
  have heq : (Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix Sum.inl Sum.inl =
      Ψ := by
    ext i j
    rfl
  rwa [heq] at hsub

section FintypeSimpleKriging

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inv_mulVec_col_of_det_ne_zero {Ψ : Matrix n n ℝ} (hdet : Ψ.det ≠ 0) (i : n) :
    Ψ⁻¹ *ᵥ (fun j ↦ Ψ j i) = Pi.single i 1 := by
  have hcol : (fun j ↦ Ψ j i) = Ψ *ᵥ Pi.single i 1 := by
    ext j
    simp [Matrix.mulVec_single]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]

/-- Exact training-site interpolation for simple kriging when $\det \Psi \ne 0$: at
$v_j = \Psi_{j, i}$, $m_{\mathrm{SK}}(\Psi, \Psi_{\cdot, i}, y, \mu) = y_i$. -/
theorem simpleKrigingMean_col_eq {Ψ : Matrix n n ℝ} (hdet : Ψ.det ≠ 0)
    (y : n → ℝ) (μ : ℝ) (i : n) :
    simpleKrigingMean Ψ (fun j ↦ Ψ j i) y μ = y i := by
  rw [simpleKrigingMean_def, inv_mulVec_col_of_det_ne_zero hdet i, dotProduct_single, mul_one,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  ring

/-- Unit-determinant form of `simpleKrigingMean_col_eq`: when `IsUnit Ψ.det`,
$m_{\mathrm{SK}}(\Psi, \Psi_{\cdot, i}, y, \mu) = y_i$. -/
theorem simpleKrigingMean_col_eq_of_isUnit_det {Ψ : Matrix n n ℝ} (hdet : IsUnit Ψ.det)
    (y : n → ℝ) (μ : ℝ) (i : n) :
    simpleKrigingMean Ψ (fun j ↦ Ψ j i) y μ = y i :=
  simpleKrigingMean_col_eq hdet.ne_zero y μ i

/-- Exact vanishing of simple kriging predictive variance at training site $i \in n$ when
$\det \Psi \ne 0$ and $\Psi_{i, i} = 1$. -/
theorem simpleKrigingVar_col_eq_zero {Ψ : Matrix n n ℝ} (hdet : Ψ.det ≠ 0) {i : n}
    (hii : Ψ i i = 1) (σSq : ℝ) :
    simpleKrigingVar Ψ (fun j ↦ Ψ j i) σSq = 0 := by
  rw [simpleKrigingVar_def, inv_mulVec_col_of_det_ne_zero hdet i, dotProduct_single, mul_one, hii,
    sub_self, mul_zero]

/-- Exact vanishing of simple kriging predictive standard deviation at training site $i \in n$ when
$\det \Psi \ne 0$ and $\Psi_{i, i} = 1$. -/
theorem simpleKrigingStd_col_eq_zero {Ψ : Matrix n n ℝ} (hdet : Ψ.det ≠ 0) {i : n}
    (hii : Ψ i i = 1) (σ : ℝ) :
    simpleKrigingStd Ψ (fun j ↦ Ψ j i) σ = 0 := by
  rw [simpleKrigingStd_def, inv_mulVec_col_of_det_ne_zero hdet i, dotProduct_single, mul_one, hii,
    sub_self, Real.sqrt_zero, mul_zero]

/-- Strict Schur-complement positivity of simple kriging variance: if the bordered matrix
$\begin{psmallmatrix} \Psi & v \\ v^\top & 1 \end{psmallmatrix}$ is positive definite and
$\sigma^2 > 0$, then $0 < s_{\mathrm{SK}}^2(\Psi, v, \sigma^2)$. -/
theorem simpleKrigingVar_pos_of_fromBlocks_posDef {Ψ : Matrix n n ℝ} {v : n → ℝ}
    (hB : (Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    0 < simpleKrigingVar Ψ v σSq := by
  have hΨ : Ψ.PosDef := posDef_of_fromBlocks_posDef hB
  set u : n → ℝ := Ψ⁻¹ *ᵥ v
  set M := Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
    (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set z : n ⊕ Fin 1 → ℝ := Sum.elim (-u) (fun _ ↦ 1)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 := congrFun hz0 (Sum.inr 0)
    norm_num [z] at h1
  have hz_pos : 0 < star z ⬝ᵥ (M *ᵥ z) := hB.dotProduct_mulVec_pos hz_ne
  have hΨu : Ψ *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΨ.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hcol1 : Matrix.replicateCol (Fin 1) v *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = v := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hrow1 : Matrix.replicateRow (Fin 1) v *ᵥ (-u) = fun _ : Fin 1 ↦ -(v ⬝ᵥ u) := by
    ext j
    simp [Matrix.mulVec, dotProduct]
  have hMz : M *ᵥ z = Sum.elim (0 : n → ℝ) (fun _ ↦ -(v ⬝ᵥ u) + 1) := by
    rw [Matrix.fromBlocks_mulVec]
    have hl : z ∘ Sum.inl = -u := rfl
    have hr : z ∘ Sum.inr = fun _ ↦ 1 := rfl
    rw [hl, hr, Matrix.mulVec_neg, hΨu, hcol1, hrow1, Matrix.one_mulVec, neg_add_cancel]
    rfl
  have hdot : star z ⬝ᵥ (M *ᵥ z) = 1 - dotProduct v u := by
    rw [star_trivial, hMz]
    simp only [z, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_one, one_mul]
    ring
  rw [simpleKrigingVar_def]
  exact mul_pos hσ (by linarith)

/-- Affine location-scale equivariance of simple kriging predictive mean:
$m_{\mathrm{SK}}(\Psi, v, a y + b \mathbf{1}, a\mu + b) =
a\, m_{\mathrm{SK}}(\Psi, v, y, \mu) + b$. -/
theorem simpleKrigingMean_affine (Ψ : Matrix n n ℝ) (v y : n → ℝ) (μ a b : ℝ) :
    simpleKrigingMean Ψ v (a • y + b • (fun _ ↦ 1)) (a * μ + b) =
      a * simpleKrigingMean Ψ v y μ + b := by
  have hdiff : (a • y + b • (fun _ : n ↦ (1 : ℝ))) - (a * μ + b) • (fun _ : n ↦ (1 : ℝ)) =
      a • (y - μ • (fun _ : n ↦ (1 : ℝ))) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [simpleKrigingMean_def, simpleKrigingMean_def, hdiff, smul_dotProduct, smul_eq_mul]
  ring

/-- Quadratic scale equivariance of simple kriging predictive variance:
$s_{\mathrm{SK}}^2(\Psi, v, a^2 \sigma^2) = a^2 s_{\mathrm{SK}}^2(\Psi, v, \sigma^2)$. -/
theorem simpleKrigingVar_scale (Ψ : Matrix n n ℝ) (v : n → ℝ) (a σSq : ℝ) :
    simpleKrigingVar Ψ v (a ^ 2 * σSq) = a ^ 2 * simpleKrigingVar Ψ v σSq := by
  rw [simpleKrigingVar_def, simpleKrigingVar_def, mul_assoc]

/-- Linear scale equivariance of simple kriging predictive standard deviation (valid unconditionally
for all $a, \sigma \in \mathbb{R}$):
$s_{\mathrm{SK}}(\Psi, v, a \sigma) = a\, s_{\mathrm{SK}}(\Psi, v, \sigma)$. -/
theorem simpleKrigingStd_scale (Ψ : Matrix n n ℝ) (v : n → ℝ) (a σ : ℝ) :
    simpleKrigingStd Ψ v (a * σ) = a * simpleKrigingStd Ψ v σ := by
  rw [simpleKrigingStd_def, simpleKrigingStd_def, mul_assoc]

end FintypeSimpleKriging

end SimpleKrigingOptimality

/-! ### Bridge between universal kriging at constant design and ordinary kriging -/

section UniversalKrigingBridge

private lemma constDesign_mulVec {n : Type*} (β : Fin 1 → ℝ) :
    constDesign n *ᵥ β = β 0 • (fun _ : n ↦ (1 : ℝ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma constDesign_transpose_mulVec {n : Type*} [Fintype n] (w : n → ℝ) :
    (constDesign n)ᵀ *ᵥ w = fun _ : Fin 1 ↦ dotProduct (fun _ ↦ 1) w := by
  ext j
  fin_cases j
  simp [Matrix.mulVec, dotProduct]

private lemma injective_mulVec_constDesign {n : Type*} [Nonempty n] :
    Function.Injective (constDesign n).mulVec := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  intro u v huv
  ext j
  fin_cases j
  have hi := congrFun huv i₀
  simpa [Matrix.mulVec, dotProduct] using hi

section FintypeBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma glsGramMatrix_constDesign (Ψ : Matrix n n ℝ) :
    glsGramMatrix Ψ (constDesign n) =
      Matrix.of fun (_ _ : Fin 1) ↦ dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) := by
  ext i j
  fin_cases i
  fin_cases j
  rw [glsGramMatrix_apply, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma glsDispersionMatrix_constDesign (Ψ : Matrix n n ℝ) :
    glsDispersionMatrix Ψ (constDesign n) =
      Matrix.of fun (_ _ : Fin 1) ↦ (dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ (fun _ ↦ 1)))⁻¹ := by
  rw [glsDispersionMatrix_def, glsGramMatrix_constDesign]
  ext i j
  fin_cases i
  fin_cases j
  rw [Matrix.inv_def]
  simp [Matrix.adjugate_fin_one, Ring.inverse_eq_inv']

/-- Unconditionally, the unique coordinate of the GLS trend estimator `glsEstimator` at the
constant design `constDesign n` equals `ordinaryKrigingMean Ψ y`. -/
theorem glsEstimator_constDesign_apply (Ψ : Matrix n n ℝ) (y : n → ℝ) :
    glsEstimator Ψ (constDesign n) y 0 = ordinaryKrigingMean Ψ y := by
  rw [glsEstimator_apply, glsDispersionMatrix_constDesign, constDesign_transpose_mulVec,
    ordinaryKrigingMean_def]
  simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]

private lemma glsEstimator_constDesign_eq (Ψ : Matrix n n ℝ) (y : n → ℝ) :
    glsEstimator Ψ (constDesign n) y = fun _ : Fin 1 ↦ ordinaryKrigingMean Ψ y := by
  ext j
  fin_cases j
  exact glsEstimator_constDesign_apply Ψ y

/-- Unconditionally, the GLS profile variance MLE `glsVarianceMLE` at `constDesign n` equals
`ordinaryKrigingVarMLE Ψ y`. -/
theorem glsVarianceMLE_constDesign (Ψ : Matrix n n ℝ) (y : n → ℝ) :
    glsVarianceMLE Ψ (constDesign n) y = ordinaryKrigingVarMLE Ψ y := by
  rw [glsVarianceMLE_def, glsResidualSq_def, glsEstimator_constDesign_eq, constDesign_mulVec,
    ordinaryKrigingVarMLE_def, div_eq_inv_mul]

/-- When $\Psi$ is symmetric, the universal kriging BLUP predictive mean at `constDesign n` and
target regressor $f = (1)$ equals the simple kriging mean evaluated at the ordinary kriging GLS mean
$\hat{\mu}_{\mathrm{OK}}(\Psi, y)$. -/
theorem krigingMean_constDesign {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (y v : n → ℝ) :
    krigingMean Ψ (constDesign n) y (fun _ ↦ 1) v =
      simpleKrigingMean Ψ v y (ordinaryKrigingMean Ψ y) := by
  have hsymm : (Ψ⁻¹)ᵀ = Ψ⁻¹ := hΨ.inv.eq
  set r : n → ℝ := y - ordinaryKrigingMean Ψ y • (fun _ ↦ 1)
  have hdot : (Ψ⁻¹ *ᵥ r) ⬝ᵥ v = r ⬝ᵥ (Ψ⁻¹ *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      dotProduct_comm]
  rw [krigingMean_def, krigingDualWeights_def, glsEstimator_constDesign_eq, constDesign_mulVec,
    simpleKrigingMean_def]
  simp only [dotProduct, Fin.sum_univ_one, mul_one] at hdot ⊢
  exact congrArg (ordinaryKrigingMean Ψ y + ·) hdot

/-- Unconditionally (including symmetric $\Psi$), the universal kriging predictive variance at
`constDesign n`, unit prior target variance $\psi_0 = 1$, and target regressor $f = (1)$ decomposes
into the simple kriging variance plus the constant-mean estimation penalty
$\sigma^2 (1 - \mathbf{1}^\top \Psi^{-1} v)^2 / (\mathbf{1}^\top \Psi^{-1} \mathbf{1})$. -/
theorem krigingVariance_constDesign (Ψ : Matrix n n ℝ) (v : n → ℝ) (σSq : ℝ) :
    krigingVariance Ψ (constDesign n) σSq 1 (fun _ ↦ 1) v =
      simpleKrigingVar Ψ v σSq +
        σSq * (1 - dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ v)) ^ 2 /
          dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) := by
  have hdisc : krigingDiscrepancy Ψ (constDesign n) (fun _ ↦ 1) v =
      fun _ : Fin 1 ↦ 1 - dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ v) := by
    ext j
    fin_cases j
    rw [krigingDiscrepancy_apply, constDesign_transpose_mulVec]
  rw [krigingVariance_def, simpleKrigingVar_def, hdisc, glsDispersionMatrix_constDesign]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
  ring

end FintypeBridge

end UniversalKrigingBridge

/-! ### Ordinary kriging affine equivariance and Gaussian likelihood maximization -/

section OrdinaryKrigingLikelihood

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma ones_dotProduct_inv_ones_pos [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) :
    0 < dotProduct (fun _ : n ↦ (1 : ℝ)) (Ψ⁻¹ *ᵥ (fun _ : n ↦ (1 : ℝ))) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i₀
    norm_num at h1
  simpa using hΨ.inv.dotProduct_mulVec_pos hne

/-- Affine location-scale equivariance of the ordinary kriging GLS mean on a nonempty positive
definite system: $\hat{\mu}_{\mathrm{OK}}(\Psi, a y + b \mathbf{1}) =
a\, \hat{\mu}_{\mathrm{OK}}(\Psi, y) + b$. -/
theorem ordinaryKrigingMean_affine [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    (y : n → ℝ) (a b : ℝ) :
    ordinaryKrigingMean Ψ (a • y + b • (fun _ ↦ 1)) = a * ordinaryKrigingMean Ψ y + b := by
  have hden : dotProduct (fun _ : n ↦ (1 : ℝ)) (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) ≠ 0 :=
    (ones_dotProduct_inv_ones_pos hΨ).ne'
  rw [ordinaryKrigingMean_def, ordinaryKrigingMean_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- Quadratic scale and translation invariance of the ordinary kriging profile variance MLE on a
nonempty positive definite system:
$\hat{\sigma}_{\mathrm{OK}}^2(\Psi, a y + b \mathbf{1}) =
a^2 \hat{\sigma}_{\mathrm{OK}}^2(\Psi, y)$. -/
theorem ordinaryKrigingVarMLE_affine [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    (y : n → ℝ) (a b : ℝ) :
    ordinaryKrigingVarMLE Ψ (a • y + b • (fun _ ↦ 1)) = a ^ 2 * ordinaryKrigingVarMLE Ψ y := by
  have hres : (a • y + b • (fun _ : n ↦ (1 : ℝ))) -
      ordinaryKrigingMean Ψ (a • y + b • (fun _ ↦ 1)) • (fun _ : n ↦ (1 : ℝ)) =
      a • (y - ordinaryKrigingMean Ψ y • (fun _ : n ↦ (1 : ℝ))) := by
    rw [ordinaryKrigingMean_affine hΨ y a b]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ordinaryKrigingVarMLE_def, ordinaryKrigingVarMLE_def, hres, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma constMeanMvnPDF_pos {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    (y : n → ℝ) (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    0 < constMeanMvnPDF Ψ y μ σSq := by
  have hdet : 0 < Ψ.det := hΨ.det_pos
  rw [constMeanMvnPDF_def]
  positivity

private lemma two_mul_log_constMeanMvnPDF {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    (y : n → ℝ) (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    2 * Real.log (constMeanMvnPDF Ψ y μ σSq) + (Fintype.card n : ℝ) * Real.log (2 * Real.pi) =
      gaussianProfileLogLik Ψ (glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ)) σSq := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdet : 0 < Ψ.det := hΨ.det_pos
  have hsqrt : 0 < √Ψ.det := Real.sqrt_pos.mpr hdet
  have hp1 : 0 < (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hp2 : 0 < σSq ^ ((Fintype.card n : ℝ) / 2) := Real.rpow_pos_of_pos hσ _
  have hdenom : 0 < (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) * √Ψ.det *
      σSq ^ ((Fintype.card n : ℝ) / 2) := by positivity
  rw [constMeanMvnPDF_def, Real.log_mul (inv_ne_zero hdenom.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_mul (mul_ne_zero hp1.ne' hsqrt.ne') hp2.ne',
    Real.log_mul hp1.ne' hsqrt.ne', Real.log_rpow h2pi, Real.log_sqrt hdet.le,
    Real.log_rpow hσ, Real.log_exp, gaussianProfileLogLik_def, glsResidualSq_def,
    constDesign_mulVec]
  ring

/-- Global joint maximization of the constant-mean multivariate normal density: when $n$ is
nonempty, $\Psi$ is positive definite, and $\hat{\sigma}_{\mathrm{OK}}^2(\Psi, y) > 0$, for all
$\mu \in \mathbb{R}$ and $\sigma^2 > 0$, $p_{\mathrm{MVN}}(\Psi, y, \mu, \sigma^2)$ never exceeds
$p_{\mathrm{MVN}}(\Psi, y, \hat{\mu}_{\mathrm{OK}}(\Psi, y),
\hat{\sigma}_{\mathrm{OK}}^2(\Psi, y))$. -/
theorem constMeanMvnPDF_le_ordinaryKriging [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    {y : n → ℝ} (hvar : 0 < ordinaryKrigingVarMLE Ψ y) (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    constMeanMvnPDF Ψ y μ σSq ≤
      constMeanMvnPDF Ψ y (ordinaryKrigingMean Ψ y) (ordinaryKrigingVarMLE Ψ y) := by
  have hmle_eq : glsVarianceMLE Ψ (constDesign n) y = ordinaryKrigingVarMLE Ψ y :=
    glsVarianceMLE_constDesign Ψ y
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) := by
    have hvar' : 0 < (Fintype.card n : ℝ)⁻¹ *
        glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) := by
      rwa [← glsVarianceMLE_def, hmle_eq]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hN)).mp hvar'
  have hq_le : glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) ≤
      glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ) :=
    glsResidualSq_glsEstimator_le hΨ injective_mulVec_constDesign y (fun _ ↦ μ)
  have hlik_mono : gaussianProfileLogLik Ψ (glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ)) σSq ≤
      gaussianProfileLogLik Ψ
        (glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y)) σSq := by
    rw [gaussianProfileLogLik_def, gaussianProfileLogLik_def]
    have hdiv : glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) / σSq ≤
        glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ) / σSq :=
      div_le_div_of_nonneg_right hq_le hσ.le
    linarith
  have hlik_mle := gaussianProfileLogLik_le_glsVarianceMLE Ψ (constDesign n) y hq hσ
  rw [glsEstimator_constDesign_eq] at hlik_mono
  rw [glsEstimator_constDesign_eq, hmle_eq] at hlik_mle
  have hlog_lhs := two_mul_log_constMeanMvnPDF hΨ y μ hσ
  have hlog_rhs := two_mul_log_constMeanMvnPDF hΨ y (ordinaryKrigingMean Ψ y) hvar
  have hlog_le : Real.log (constMeanMvnPDF Ψ y μ σSq) ≤
      Real.log (constMeanMvnPDF Ψ y (ordinaryKrigingMean Ψ y) (ordinaryKrigingVarMLE Ψ y)) := by
    linarith
  exact (Real.log_le_log_iff (constMeanMvnPDF_pos hΨ y μ hσ)
    (constMeanMvnPDF_pos hΨ y (ordinaryKrigingMean Ψ y) hvar)).mp hlog_le

/-- Unique joint maximization of the constant-mean multivariate normal density: when $n$ is
nonempty, $\Psi$ is positive definite, $\hat{\sigma}_{\mathrm{OK}}^2(\Psi, y) > 0$, and
$\sigma^2 > 0$, equality holds in `constMeanMvnPDF_le_ordinaryKriging` if and only if
$\mu = \hat{\mu}_{\mathrm{OK}}(\Psi, y)$ and $\sigma^2 = \hat{\sigma}_{\mathrm{OK}}^2(\Psi, y)$. -/
theorem constMeanMvnPDF_eq_ordinaryKriging_iff [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    {y : n → ℝ} (hvar : 0 < ordinaryKrigingVarMLE Ψ y) (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    constMeanMvnPDF Ψ y μ σSq =
      constMeanMvnPDF Ψ y (ordinaryKrigingMean Ψ y) (ordinaryKrigingVarMLE Ψ y) ↔
      μ = ordinaryKrigingMean Ψ y ∧ σSq = ordinaryKrigingVarMLE Ψ y := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hmle_eq : glsVarianceMLE Ψ (constDesign n) y = ordinaryKrigingVarMLE Ψ y :=
    glsVarianceMLE_constDesign Ψ y
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) := by
    have hvar' : 0 < (Fintype.card n : ℝ)⁻¹ *
        glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) := by
      rwa [← glsVarianceMLE_def, hmle_eq]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hN)).mp hvar'
  have hq_le : glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) ≤
      glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ) :=
    glsResidualSq_glsEstimator_le hΨ injective_mulVec_constDesign y (fun _ ↦ μ)
  have hdiv_le : glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) / σSq ≤
      glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ) / σSq :=
    div_le_div_of_nonneg_right hq_le hσ.le
  have hlik_mono : gaussianProfileLogLik Ψ (glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ)) σSq ≤
      gaussianProfileLogLik Ψ
        (glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y)) σSq := by
    rw [gaussianProfileLogLik_def, gaussianProfileLogLik_def]
    linarith
  have hlik_mle := gaussianProfileLogLik_le_glsVarianceMLE Ψ (constDesign n) y hq hσ
  have hlog_lhs := two_mul_log_constMeanMvnPDF hΨ y μ hσ
  have hlog_rhs := two_mul_log_constMeanMvnPDF hΨ y (ordinaryKrigingMean Ψ y) hvar
  rw [heq, ← hmle_eq] at hlog_lhs
  rw [← glsEstimator_constDesign_eq, ← hmle_eq] at hlog_rhs
  have hlik_eq_all : gaussianProfileLogLik Ψ (glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ)) σSq =
      gaussianProfileLogLik Ψ (glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y))
        (glsVarianceMLE Ψ (constDesign n) y) := by
    linarith
  have hlik_eq₁ : gaussianProfileLogLik Ψ (glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ)) σSq =
      gaussianProfileLogLik Ψ
        (glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y)) σSq := by
    linarith
  have hlik_eq₂ : gaussianProfileLogLik Ψ
        (glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y)) σSq =
      gaussianProfileLogLik Ψ
        (glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y))
        (glsVarianceMLE Ψ (constDesign n) y) := by
    linarith
  have hdiv_eq : glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ) / σSq =
      glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) / σSq := by
    rw [gaussianProfileLogLik_def, gaussianProfileLogLik_def] at hlik_eq₁
    linarith
  have hq_eq : glsResidualSq Ψ (constDesign n) y (fun _ ↦ μ) =
      glsResidualSq Ψ (constDesign n) y (glsEstimator Ψ (constDesign n) y) :=
    (div_left_inj₀ hσ.ne').mp hdiv_eq
  have hβ_eq : (fun _ : Fin 1 ↦ μ) = glsEstimator Ψ (constDesign n) y :=
    (glsResidualSq_eq_glsEstimator_iff hΨ injective_mulVec_constDesign y (fun _ ↦ μ)).mp hq_eq
  have hμ_eq : μ = ordinaryKrigingMean Ψ y := by
    have h0 := congrFun hβ_eq 0
    rwa [glsEstimator_constDesign_apply] at h0
  have hσ_eq : σSq = ordinaryKrigingVarMLE Ψ y := by
    rw [← hmle_eq]
    exact (gaussianProfileLogLik_eq_glsVarianceMLE_iff Ψ (constDesign n) y hq hσ).mp hlik_eq₂
  exact ⟨hμ_eq, hσ_eq⟩

/-! ### Concrete nontrivial two-node ordinary kriging witness -/

/-- On two uncorrelated nodes ($\Psi = I_2$) with sample observations $y = (1, 3)^\top$, the
ordinary kriging GLS mean equals $2$. -/
theorem ordinaryKrigingMean_one_fin_two :
    ordinaryKrigingMean (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 3] = 2 := by
  rw [← glsEstimator_constDesign_apply, constDesign_def, glsEstimator_one_const_fin_two]

/-- On two uncorrelated nodes ($\Psi = I_2$) with sample observations $y = (1, 3)^\top$, the
ordinary kriging profile variance MLE equals $1$. -/
theorem ordinaryKrigingVarMLE_one_fin_two :
    ordinaryKrigingVarMLE (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 3] = 1 := by
  rw [← glsVarianceMLE_constDesign, constDesign_def, glsVarianceMLE_one_const_fin_two]

/-- Concrete nontrivial two-node witness on `Fin 2` instantiating `ordinaryKrigingVarMLE > 0` and
strictly positive joint normal likelihood maximization at `ordinaryKrigingMean` and
`ordinaryKrigingVarMLE`. -/
theorem exists_nontrivial_ordinaryKriging_witness :
    ∃ (n : Type) (_ : Nontrivial n) (_ : Nonempty n) (_ : Fintype n) (_ : DecidableEq n)
      (Ψ : Matrix n n ℝ) (y : n → ℝ),
      Ψ.PosDef ∧ 0 < ordinaryKrigingVarMLE Ψ y ∧
      (∀ (μ : ℝ) {σSq : ℝ}, 0 < σSq →
        constMeanMvnPDF Ψ y μ σSq ≤
          constMeanMvnPDF Ψ y (ordinaryKrigingMean Ψ y) (ordinaryKrigingVarMLE Ψ y)) ∧
      (∀ (μ : ℝ) {σSq : ℝ}, 0 < σSq →
        (constMeanMvnPDF Ψ y μ σSq =
          constMeanMvnPDF Ψ y (ordinaryKrigingMean Ψ y) (ordinaryKrigingVarMLE Ψ y) ↔
          μ = ordinaryKrigingMean Ψ y ∧ σSq = ordinaryKrigingVarMLE Ψ y)) := by
  have hvar : 0 < ordinaryKrigingVarMLE (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 3] := by
    rw [ordinaryKrigingVarMLE_one_fin_two]
    exact zero_lt_one
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, 1, ![1, 3],
    Matrix.PosDef.one, hvar,
    fun μ _ hσ ↦ constMeanMvnPDF_le_ordinaryKriging Matrix.PosDef.one hvar μ hσ,
    fun μ _ hσ ↦ constMeanMvnPDF_eq_ordinaryKriging_iff Matrix.PosDef.one hvar μ hσ⟩

end OrdinaryKrigingLikelihood

end ProbabilityTheory
