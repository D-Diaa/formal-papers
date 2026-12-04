module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Composite Wilks Likelihood-Ratio Theorem and Schur-Complement Profile Information

Following Wilks (1938), Lehmann (1999, *Elements of Large-Sample Theory*, §7.7), and van der Vaart
(1998, *Asymptotic Statistics*, Chapter 16), this module formalizes the asymptotic chi-squared
distribution of the composite log-likelihood ratio test statistic when testing an interest
subvector while profiling over nuisance parameters:

1. **Partitioned parameter space and composite log-likelihood ratio statistic**:
   block concatenation and projections `ProbabilityTheory.euclidJoin`,
   `ProbabilityTheory.euclidFst`, and `ProbabilityTheory.euclidSnd` on
   `EuclideanSpace ℝ (K₁ ⊕ K₂)`, the interest projection matrix
   `ProbabilityTheory.interestProjMatrix`, the nuisance Fisher information block
   `ProbabilityTheory.nuisanceBlockMatrix`, and `ProbabilityTheory.compositeWilksLRStat`.
2. **Block positive definiteness and Schur-complement Mahalanobis difference identity**:
   positive definiteness of `nuisanceBlockMatrix I₀_mat` and `V_ψ := J * I₀_mat⁻¹ * Jᵀ`, the
   Schur-complement inverse formula `V_ψ⁻¹ = I₁₁ - I₁₂ * I₂₂⁻¹ * I₂₁`
   (`ProbabilityTheory.inv_interestProjMatrix_mul_inv_mul_transpose`), and the exact quadratic
   cancellation `ProbabilityTheory.mahalanobisForm_sub_nuisanceBlockMatrix_eq`.
3. **Composite Wilks likelihood-ratio chi-squared limit theorem**:
   asymptotic equivalence in probability to the effective interest Mahalanobis form
   (`ProbabilityTheory.tendsto_measureReal_abs_compositeWilksLRStat_sub_mahalanobisForm_ge`) and
   weak convergence to `chiSquaredMeasure (Fintype.card K₁)`
   (`ProbabilityTheory.tendstoInDistribution_compositeWilksLRStat_chiSquared`).
4. **Prefix-split specialization on `Fin k` and correlated-nuisance sharpness examples**:
   `ProbabilityTheory.finPrefixSplitEquiv` (`r ≤ k`), `ProbabilityTheory.euclidFinPrefixSplitEquiv`,
   `ProbabilityTheory.tendstoInDistribution_compositeWilksLRStat_finPrefix_chiSquared`, and
   sharpness and distributional examples on `Fin 1 ⊕ Fin 1`.

## Main declarations

* `ProbabilityTheory.euclidJoin`, `ProbabilityTheory.euclidFst`, `ProbabilityTheory.euclidSnd`,
  `ProbabilityTheory.interestProjMatrix`, `ProbabilityTheory.nuisanceBlockMatrix`,
  `ProbabilityTheory.compositeWilksLRStat`.
* `ProbabilityTheory.posDef_nuisanceBlockMatrix`,
  `ProbabilityTheory.posDef_interestProjMatrix_mul_inv_mul_transpose`,
  `ProbabilityTheory.interestProjMatrix_mul_inv_mul_transpose_mul_schur`,
  `ProbabilityTheory.inv_interestProjMatrix_mul_inv_mul_transpose`,
  `ProbabilityTheory.mahalanobisForm_sub_nuisanceBlockMatrix_eq`.
* `ProbabilityTheory.tendsto_measureReal_abs_compositeWilksLRStat_sub_mahalanobisForm_ge`,
  `ProbabilityTheory.tendstoInDistribution_compositeWilksLRStat_chiSquared`.
* `ProbabilityTheory.finPrefixSplitEquiv`, `ProbabilityTheory.euclidFinPrefixSplitEquiv`,
  `ProbabilityTheory.euclidFinPrefixSplitMeasurableEquiv`,
  `ProbabilityTheory.tendstoInDistribution_compositeWilksLRStat_finPrefix_chiSquared`,
  `ProbabilityTheory.exists_correlated_nuisance_schur_sharpness`,
  `ProbabilityTheory.exists_compositeWilksLRStat_chiSquared_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Partitioned Parameter Space and Composite Log-Likelihood Ratio Statistic -/

section PartitionedParameterSpace

variable {K₁ K₂ : Type*}

/-- Block-vector concatenation `(θ₁, θ₂)` in `EuclideanSpace ℝ (K₁ ⊕ K₂)`. -/
def euclidJoin (θ₁ : EuclideanSpace ℝ K₁) (θ₂ : EuclideanSpace ℝ K₂) :
    EuclideanSpace ℝ (K₁ ⊕ K₂) := toLp 2 (Sum.elim θ₁.ofLp θ₂.ofLp)

/-- Unfolding lemma for `euclidJoin`. -/
theorem euclidJoin_def (θ₁ : EuclideanSpace ℝ K₁) (θ₂ : EuclideanSpace ℝ K₂) :
    euclidJoin θ₁ θ₂ = toLp 2 (Sum.elim θ₁.ofLp θ₂.ofLp) := by rfl

@[simp, grind =] theorem euclidJoin_apply_inl (θ₁ : EuclideanSpace ℝ K₁)
    (θ₂ : EuclideanSpace ℝ K₂) (a : K₁) : (euclidJoin θ₁ θ₂).ofLp (Sum.inl a) = θ₁.ofLp a := by rfl

@[simp, grind =] theorem euclidJoin_apply_inr (θ₁ : EuclideanSpace ℝ K₁)
    (θ₂ : EuclideanSpace ℝ K₂) (b : K₂) : (euclidJoin θ₁ θ₂).ofLp (Sum.inr b) = θ₂.ofLp b := by rfl

@[simp, grind =] theorem euclidJoin_zero :
    euclidJoin (0 : EuclideanSpace ℝ K₁) (0 : EuclideanSpace ℝ K₂) = 0 := by ext (a | b) <;> rfl

/-- Projection onto the first (interest) block `EuclideanSpace ℝ K₁` of
`EuclideanSpace ℝ (K₁ ⊕ K₂)`. -/
def euclidFst (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) : EuclideanSpace ℝ K₁ :=
  toLp 2 fun a ↦ θ.ofLp (Sum.inl a)

/-- Unfolding lemma for `euclidFst`. -/
theorem euclidFst_def (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidFst θ = toLp 2 fun a ↦ θ.ofLp (Sum.inl a) := by rfl

@[simp, grind =] theorem euclidFst_apply (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) (a : K₁) :
    (euclidFst θ).ofLp a = θ.ofLp (Sum.inl a) := by rfl

@[simp, grind =] theorem euclidFst_zero : euclidFst (0 : EuclideanSpace ℝ (K₁ ⊕ K₂)) = 0 := by
  ext a; rfl

/-- Projection onto the second (nuisance) block `EuclideanSpace ℝ K₂` of
`EuclideanSpace ℝ (K₁ ⊕ K₂)`. -/
def euclidSnd (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) : EuclideanSpace ℝ K₂ :=
  toLp 2 fun b ↦ θ.ofLp (Sum.inr b)

/-- Unfolding lemma for `euclidSnd`. -/
theorem euclidSnd_def (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidSnd θ = toLp 2 fun b ↦ θ.ofLp (Sum.inr b) := by rfl

@[simp, grind =] theorem euclidSnd_apply (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) (b : K₂) :
    (euclidSnd θ).ofLp b = θ.ofLp (Sum.inr b) := by rfl

@[simp, grind =] theorem euclidSnd_zero : euclidSnd (0 : EuclideanSpace ℝ (K₁ ⊕ K₂)) = 0 := by
  ext b; rfl

@[simp, grind =] theorem euclidFst_euclidJoin (θ₁ : EuclideanSpace ℝ K₁)
    (θ₂ : EuclideanSpace ℝ K₂) : euclidFst (euclidJoin θ₁ θ₂) = θ₁ := by ext a; rfl

@[simp, grind =] theorem euclidSnd_euclidJoin (θ₁ : EuclideanSpace ℝ K₁)
    (θ₂ : EuclideanSpace ℝ K₂) : euclidSnd (euclidJoin θ₁ θ₂) = θ₂ := by ext b; rfl

@[simp, grind =] theorem euclidJoin_euclidFst_euclidSnd (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidJoin (euclidFst θ) (euclidSnd θ) = θ := by ext (a | b) <;> rfl

/-- Additivity of `euclidJoin` in both blocks. -/
theorem euclidJoin_add (u₁ v₁ : EuclideanSpace ℝ K₁) (u₂ v₂ : EuclideanSpace ℝ K₂) :
    euclidJoin (u₁ + v₁) (u₂ + v₂) = euclidJoin u₁ u₂ + euclidJoin v₁ v₂ := by ext (a | b) <;> rfl

/-- Subtraction compatibility of `euclidJoin` in both blocks. -/
theorem euclidJoin_sub (u₁ v₁ : EuclideanSpace ℝ K₁) (u₂ v₂ : EuclideanSpace ℝ K₂) :
    euclidJoin (u₁ - v₁) (u₂ - v₂) = euclidJoin u₁ u₂ - euclidJoin v₁ v₂ := by ext (a | b) <;> rfl

/-- Scalar-multiplication compatibility of `euclidJoin`. -/
theorem euclidJoin_smul (c : ℝ) (u₁ : EuclideanSpace ℝ K₁) (u₂ : EuclideanSpace ℝ K₂) :
    euclidJoin (c • u₁) (c • u₂) = c • euclidJoin u₁ u₂ := by ext (a | b) <;> rfl

/-- Additivity of `euclidFst`. -/
theorem euclidFst_add (u v : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidFst (u + v) = euclidFst u + euclidFst v := by ext a; rfl

/-- Subtraction compatibility of `euclidFst`. -/
theorem euclidFst_sub (u v : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidFst (u - v) = euclidFst u - euclidFst v := by ext a; rfl

/-- Scalar-multiplication compatibility of `euclidFst`. -/
theorem euclidFst_smul (c : ℝ) (u : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidFst (c • u) = c • euclidFst u := by ext a; rfl

/-- Additivity of `euclidSnd`. -/
theorem euclidSnd_add (u v : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidSnd (u + v) = euclidSnd u + euclidSnd v := by ext b; rfl

/-- Subtraction compatibility of `euclidSnd`. -/
theorem euclidSnd_sub (u v : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidSnd (u - v) = euclidSnd u - euclidSnd v := by ext b; rfl

/-- Scalar-multiplication compatibility of `euclidSnd`. -/
theorem euclidSnd_smul (c : ℝ) (u : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    euclidSnd (c • u) = c • euclidSnd u := by ext b; rfl

/-- Orthogonal block decomposition of the Euclidean inner product under `euclidJoin`. -/
theorem inner_euclidJoin [Fintype K₁] [Fintype K₂]
    (u₁ v₁ : EuclideanSpace ℝ K₁) (u₂ v₂ : EuclideanSpace ℝ K₂) :
    ⟪euclidJoin u₁ u₂, euclidJoin v₁ v₂⟫ = ⟪u₁, v₁⟫ + ⟪u₂, v₂⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, euclidJoin_apply_inl, euclidJoin_apply_inr]

/-- Pythagorean norm-square identity for `euclidJoin`. -/
theorem norm_sq_euclidJoin [Fintype K₁] [Fintype K₂]
    (u₁ : EuclideanSpace ℝ K₁) (u₂ : EuclideanSpace ℝ K₂) :
    ‖euclidJoin u₁ u₂‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact inner_euclidJoin u₁ u₁ u₂ u₂

/-- Continuity of `euclidFst`. -/
@[fun_prop] theorem continuous_euclidFst :
    Continuous (euclidFst : EuclideanSpace ℝ (K₁ ⊕ K₂) → EuclideanSpace ℝ K₁) := by
  exact (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun a ↦ (continuous_apply (Sum.inl a)).comp (PiLp.continuous_ofLp 2 _)

/-- Continuity of `euclidSnd`. -/
@[fun_prop] theorem continuous_euclidSnd :
    Continuous (euclidSnd : EuclideanSpace ℝ (K₁ ⊕ K₂) → EuclideanSpace ℝ K₂) := by
  exact (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun b ↦ (continuous_apply (Sum.inr b)).comp (PiLp.continuous_ofLp 2 _)

/-- Joint continuity of `euclidJoin`. -/
theorem continuous_euclidJoin :
    Continuous (fun p : EuclideanSpace ℝ K₁ × EuclideanSpace ℝ K₂ ↦ euclidJoin p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  rintro (a | b)
  · exact (continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  · exact (continuous_apply b).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-- Interest-parameter coordinate projection matrix `[1  0] : Matrix K₁ (K₁ ⊕ K₂) ℝ`. -/
def interestProjMatrix (K₁ K₂ : Type*) [DecidableEq K₁] : Matrix K₁ (K₁ ⊕ K₂) ℝ :=
  Matrix.of fun a idx ↦ match idx with | Sum.inl a' => if a = a' then 1 else 0 | Sum.inr _ => 0

/-- Unfolding lemma for `interestProjMatrix`. -/
theorem interestProjMatrix_def (K₁ K₂ : Type*) [DecidableEq K₁] :
    interestProjMatrix K₁ K₂ = Matrix.of fun a idx ↦
      match idx with | Sum.inl a' => if a = a' then 1 else 0 | Sum.inr _ => 0 := by rfl

@[simp, grind =] theorem interestProjMatrix_apply_inl [DecidableEq K₁] (a a' : K₁) :
    interestProjMatrix K₁ K₂ a (Sum.inl a') = if a = a' then 1 else 0 := by rfl

@[simp, grind =] theorem interestProjMatrix_apply_inr [DecidableEq K₁] (a : K₁) (b : K₂) :
    interestProjMatrix K₁ K₂ a (Sum.inr b) = 0 := by rfl

/-- Applying `(interestProjMatrix K₁ K₂).toEuclideanLin` extracts `euclidFst`. -/
@[simp, grind =] theorem toEuclideanLin_interestProjMatrix [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂] (θ : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    (interestProjMatrix K₁ K₂).toEuclideanLin θ = euclidFst θ := by
  ext a; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Lower-right nuisance Fisher information block `I₂₂ : Matrix K₂ K₂ ℝ`. -/
def nuisanceBlockMatrix (I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ) : Matrix K₂ K₂ ℝ :=
  Matrix.of fun b₁ b₂ ↦ I₀_mat (Sum.inr b₁) (Sum.inr b₂)

/-- Unfolding lemma for `nuisanceBlockMatrix`. -/
theorem nuisanceBlockMatrix_def (I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ) :
    nuisanceBlockMatrix I₀_mat = Matrix.of fun b₁ b₂ ↦ I₀_mat (Sum.inr b₁) (Sum.inr b₂) := by rfl

@[simp, grind =] theorem nuisanceBlockMatrix_apply (I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ)
    (b₁ b₂ : K₂) : nuisanceBlockMatrix I₀_mat b₁ b₂ = I₀_mat (Sum.inr b₁) (Sum.inr b₂) := by rfl

/-- Identifies `nuisanceBlockMatrix I₀_mat` with `I₀_mat.toBlocks₂₂`. -/
theorem nuisanceBlockMatrix_eq_toBlocks₂₂ (I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ) :
    nuisanceBlockMatrix I₀_mat = I₀_mat.toBlocks₂₂ := by rfl

end PartitionedParameterSpace

section CompositeLRStat

variable {I₀ Ω : Type*}

/-- The **composite Wilks log-likelihood ratio statistic**
`2 * (ℓ ω (θ_hat ω) - ℓ ω (θ_tilde ω))` comparing an unconstrained estimator `θ_hat` against a
restricted estimator `θ_tilde`. -/
def compositeWilksLRStat (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ)
    (θ_hat θ_tilde : Ω → EuclideanSpace ℝ I₀) (ω : Ω) : ℝ :=
  2 * (ℓ ω (θ_hat ω) - ℓ ω (θ_tilde ω))

/-- Unfolding lemma for `compositeWilksLRStat`. -/
theorem compositeWilksLRStat_def (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ)
    (θ_hat θ_tilde : Ω → EuclideanSpace ℝ I₀) :
    compositeWilksLRStat ℓ θ_hat θ_tilde = fun ω ↦ 2 * (ℓ ω (θ_hat ω) - ℓ ω (θ_tilde ω)) := by rfl

@[simp, grind =] theorem compositeWilksLRStat_apply (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ)
    (θ_hat θ_tilde : Ω → EuclideanSpace ℝ I₀) (ω : Ω) :
    compositeWilksLRStat ℓ θ_hat θ_tilde ω = 2 * (ℓ ω (θ_hat ω) - ℓ ω (θ_tilde ω)) := by rfl

/-- Against itself, `compositeWilksLRStat` vanishes identically. -/
theorem compositeWilksLRStat_self (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ)
    (θ_hat : Ω → EuclideanSpace ℝ I₀) (ω : Ω) :
    compositeWilksLRStat ℓ θ_hat θ_hat ω = 0 := by simp [compositeWilksLRStat]

/-- Against a deterministic point null `θ₀`, `compositeWilksLRStat` reduces to `wilksLRStat`. -/
theorem compositeWilksLRStat_const_right (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ)
    (θ_hat : Ω → EuclideanSpace ℝ I₀) (θ₀ : EuclideanSpace ℝ I₀) (ω : Ω) :
    compositeWilksLRStat ℓ θ_hat (fun _ ↦ θ₀) ω = wilksLRStat ℓ θ₀ θ_hat ω := by rfl

/-- Centering at any reference parameter `θ₀` decomposes `compositeWilksLRStat` as the difference
between the unconstrained and restricted `wilksLRStat` statistics. -/
theorem compositeWilksLRStat_eq_wilksLRStat_sub (ℓ : Ω → EuclideanSpace ℝ I₀ → ℝ)
    (θ₀ : EuclideanSpace ℝ I₀) (θ_hat θ_tilde : Ω → EuclideanSpace ℝ I₀) (ω : Ω) :
    compositeWilksLRStat ℓ θ_hat θ_tilde ω =
      wilksLRStat ℓ θ₀ θ_hat ω - wilksLRStat ℓ θ₀ θ_tilde ω := by
  simp only [compositeWilksLRStat_apply, wilksLRStat_apply]; ring

end CompositeLRStat

/-! ### 2. Block Positive Definiteness and Schur-Complement Mahalanobis Difference Identity -/

section SchurComplementMahalanobis

/-- If a partitioned Fisher information matrix `I₀_mat` on `K₁ ⊕ K₂` is positive definite, then
its lower-right nuisance block `nuisanceBlockMatrix I₀_mat` is positive definite. -/
theorem posDef_nuisanceBlockMatrix {K₁ K₂ : Type*} {I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ}
    (hI₀ : I₀_mat.PosDef) : (nuisanceBlockMatrix I₀_mat).PosDef := by
  exact hI₀.submatrix Sum.inr_injective

private lemma transpose_interestProjMatrix_mulVec {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁]
    (w : K₁ → ℝ) : (interestProjMatrix K₁ K₂).transpose *ᵥ w = Sum.elim w 0 := by
  ext (a | b) <;> simp [Matrix.mulVec, dotProduct]

private lemma interestProjMatrix_mulVec {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] (u : K₁ ⊕ K₂ → ℝ) : interestProjMatrix K₁ K₂ *ᵥ u = u ∘ Sum.inl := by
  ext a; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

variable {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]

/-- If `I₀_mat` is positive definite, then the marginal interest asymptotic covariance matrix
`J * I₀_mat⁻¹ * Jᵀ` (`J = interestProjMatrix K₁ K₂`) is positive definite. -/
theorem posDef_interestProjMatrix_mul_inv_mul_transpose {I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ}
    (hI₀ : I₀_mat.PosDef) :
    (interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose).PosDef := by
  let J := interestProjMatrix K₁ K₂
  have hpsd : (J * I₀_mat⁻¹ * J.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hI₀.inv.posSemidef.mul_mul_conjTranspose_same J
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun w hw ↦ ?_
  simp only [star_trivial]
  have hJw_ne : J.transpose *ᵥ w ≠ 0 := by
    rw [transpose_interestProjMatrix_mulVec]
    exact fun h ↦ hw (funext fun a ↦ congrFun h (Sum.inl a))
  have hdot : w ⬝ᵥ ((J * I₀_mat⁻¹ * J.transpose) *ᵥ w) =
      (J.transpose *ᵥ w) ⬝ᵥ (I₀_mat⁻¹ *ᵥ (J.transpose *ᵥ w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact hdot ▸ hI₀.inv.dotProduct_mulVec_pos hJw_ne

/-- **Schur-complement right-inverse identity**: for positive definite `I₀_mat`, multiplying
`J * I₀_mat⁻¹ * Jᵀ` by `I₁₁ - I₁₂ * I₂₂⁻¹ * I₂₁` yields `1`. -/
theorem interestProjMatrix_mul_inv_mul_transpose_mul_schur
    {I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ} (hI₀ : I₀_mat.PosDef) :
    (interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose) *
      (I₀_mat.toBlocks₁₁ -
        I₀_mat.toBlocks₁₂ * (nuisanceBlockMatrix I₀_mat)⁻¹ * I₀_mat.toBlocks₂₁) = 1 := by
  let J := interestProjMatrix K₁ K₂
  let I₂₂ := nuisanceBlockMatrix I₀_mat
  let S := I₀_mat.toBlocks₁₁ - I₀_mat.toBlocks₁₂ * I₂₂⁻¹ * I₀_mat.toBlocks₂₁
  have hu₀ : IsUnit I₀_mat.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
  have hu₂ : IsUnit I₂₂.det := isUnit_iff_ne_zero.mpr (posDef_nuisanceBlockMatrix hI₀).det_pos.ne'
  refine Matrix.ext_of_mulVec_single fun a ↦ ?_
  let w : K₁ → ℝ := Pi.single a 1
  let v₂ : K₂ → ℝ := -(I₂₂⁻¹ *ᵥ (I₀_mat.toBlocks₂₁ *ᵥ w))
  let w_hat : K₁ ⊕ K₂ → ℝ := Sum.elim w v₂
  have hI₀_what : I₀_mat *ᵥ w_hat = J.transpose *ᵥ (S *ᵥ w) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks I₀_mat]
    rw [Matrix.fromBlocks_mulVec, transpose_interestProjMatrix_mulVec]
    change Sum.elim (I₀_mat.toBlocks₁₁ *ᵥ w + I₀_mat.toBlocks₁₂ *ᵥ v₂)
      (I₀_mat.toBlocks₂₁ *ᵥ w + I₂₂ *ᵥ v₂) = Sum.elim (S *ᵥ w) 0
    have htop : I₀_mat.toBlocks₁₁ *ᵥ w + I₀_mat.toBlocks₁₂ *ᵥ v₂ = S *ᵥ w := by
      dsimp only [S, v₂]
      rw [Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, sub_eq_add_neg]
    have hbot : I₀_mat.toBlocks₂₁ *ᵥ w + I₂₂ *ᵥ v₂ = 0 := by
      dsimp only [v₂]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu₂,
        Matrix.one_mulVec, add_neg_cancel]
    rw [htop, hbot]
  calc
    ((J * I₀_mat⁻¹ * J.transpose) * S) *ᵥ w
        = J *ᵥ (I₀_mat⁻¹ *ᵥ (J.transpose *ᵥ (S *ᵥ w))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = J *ᵥ (I₀_mat⁻¹ *ᵥ (I₀_mat *ᵥ w_hat)) := by rw [← hI₀_what]
    _ = J *ᵥ w_hat := by
          have hc : I₀_mat⁻¹ *ᵥ (I₀_mat *ᵥ w_hat) = w_hat := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu₀, Matrix.one_mulVec]
          rw [hc]
    _ = (1 : Matrix K₁ K₁ ℝ) *ᵥ w := by rw [interestProjMatrix_mulVec, Matrix.one_mulVec]; rfl

/-- **Schur-complement inverse formula**: for positive definite `I₀_mat`,
`(J * I₀_mat⁻¹ * Jᵀ)⁻¹ = I₁₁ - I₁₂ * I₂₂⁻¹ * I₂₁`. -/
theorem inv_interestProjMatrix_mul_inv_mul_transpose
    {I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ} (hI₀ : I₀_mat.PosDef) :
    (interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose)⁻¹ =
      I₀_mat.toBlocks₁₁ -
        I₀_mat.toBlocks₁₂ * (nuisanceBlockMatrix I₀_mat)⁻¹ * I₀_mat.toBlocks₂₁ := by
  let V_ψ := interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose
  let S := I₀_mat.toBlocks₁₁ -
    I₀_mat.toBlocks₁₂ * (nuisanceBlockMatrix I₀_mat)⁻¹ * I₀_mat.toBlocks₂₁
  have huV : IsUnit V_ψ.det :=
    isUnit_iff_ne_zero.mpr (posDef_interestProjMatrix_mul_inv_mul_transpose hI₀).det_pos.ne'
  calc
    V_ψ⁻¹ = V_ψ⁻¹ * (V_ψ * S) := by
      rw [interestProjMatrix_mul_inv_mul_transpose_mul_schur hI₀, Matrix.mul_one]
    _ = (V_ψ⁻¹ * V_ψ) * S := (Matrix.mul_assoc _ _ _).symm
    _ = S := by rw [Matrix.nonsing_inv_mul _ huV, Matrix.one_mul]

/-- **Schur-complement Mahalanobis quadratic form difference identity**: subtracting the nuisance
Mahalanobis form `mahalanobisForm (nuisanceBlockMatrix I₀_mat) (euclidSnd Δ)` from
`mahalanobisForm I₀_mat Δ` yields the marginal interest Mahalanobis form of
`euclidFst (I₀_mat⁻¹ Δ)`. -/
theorem mahalanobisForm_sub_nuisanceBlockMatrix_eq
    {I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ} (hI₀ : I₀_mat.PosDef)
    (Δ : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
    mahalanobisForm I₀_mat Δ - mahalanobisForm (nuisanceBlockMatrix I₀_mat) (euclidSnd Δ) =
      mahalanobisForm
        (interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose)
        (euclidFst (I₀_mat⁻¹.toEuclideanLin Δ)) := by
  let I₁₁ := I₀_mat.toBlocks₁₁; let I₁₂ := I₀_mat.toBlocks₁₂
  let I₂₁ := I₀_mat.toBlocks₂₁; let I₂₂ := nuisanceBlockMatrix I₀_mat
  let u := I₀_mat⁻¹.toEuclideanLin Δ; let u₁ := euclidFst u; let u₂ := euclidSnd u
  have hu₀ : IsUnit I₀_mat.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
  have hI₂₂_pd : I₂₂.PosDef := posDef_nuisanceBlockMatrix hI₀
  have hu₂ : IsUnit I₂₂.det := isUnit_iff_ne_zero.mpr hI₂₂_pd.det_pos.ne'
  have hΔ_eq : Δ = I₀_mat.toEuclideanLin u := by
    simp only [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu₀, Matrix.one_mulVec, toLp_ofLp]
  have hΔ₁ : euclidFst Δ = I₁₁.toEuclideanLin u₁ + I₁₂.toEuclideanLin u₂ := by
    rw [hΔ_eq]; conv_lhs => rw [← Matrix.fromBlocks_toBlocks I₀_mat]
    ext a
    simp only [euclidFst_apply, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Sum.elim_inl,
      Pi.add_apply, PiLp.add_apply]; rfl
  have hΔ₂ : euclidSnd Δ = I₂₁.toEuclideanLin u₁ + I₂₂.toEuclideanLin u₂ := by
    rw [hΔ_eq]; conv_lhs => rw [← Matrix.fromBlocks_toBlocks I₀_mat]
    ext b
    simp only [euclidSnd_apply, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Sum.elim_inr,
      Pi.add_apply, PiLp.add_apply]; rfl
  have hI₁₂_t : I₁₂.transpose = I₂₁ := by
    ext b a; simpa only [I₁₂, I₂₁, Matrix.transpose_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hI₀.isHermitian.eq (Sum.inr b)) (Sum.inl a)
  have hcross : ⟪I₁₂.toEuclideanLin u₂, u₁⟫ = ⟪I₂₁.toEuclideanLin u₁, u₂⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hI₁₂_t, real_inner_comm]
  have hsym₂₂ (x y : EuclideanSpace ℝ K₂) :
      ⟪I₂₂.toEuclideanLin x, y⟫ = ⟪x, I₂₂.toEuclideanLin y⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hI₂₂_pd.isHermitian.eq]
  have hfull : mahalanobisForm I₀_mat Δ =
      ⟪I₁₁.toEuclideanLin u₁, u₁⟫ + 2 * ⟪I₂₁.toEuclideanLin u₁, u₂⟫ +
        ⟪u₂, I₂₂.toEuclideanLin u₂⟫ := by
    rw [mahalanobisForm_def]; change ⟪Δ, u⟫ = _
    rw [← euclidJoin_euclidFst_euclidSnd Δ, ← euclidJoin_euclidFst_euclidSnd u, inner_euclidJoin]
    change ⟪euclidFst Δ, u₁⟫ + ⟪euclidSnd Δ, u₂⟫ = _
    rw [hΔ₁, hΔ₂, inner_add_left, inner_add_left, hcross, hsym₂₂ u₂ u₂]; ring
  have hinv_Δ₂ : I₂₂⁻¹.toEuclideanLin (euclidSnd Δ) =
      I₂₂⁻¹.toEuclideanLin (I₂₁.toEuclideanLin u₁) + u₂ := by
    rw [hΔ₂, map_add]; congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu₂, Matrix.one_mulVec, toLp_ofLp]
  have hcancel₂₂ : I₂₂.toEuclideanLin (I₂₂⁻¹.toEuclideanLin (I₂₁.toEuclideanLin u₁)) =
      I₂₁.toEuclideanLin u₁ := by
    ext b; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu₂, Matrix.one_mul]
  have hnuis : mahalanobisForm I₂₂ (euclidSnd Δ) =
      ⟪I₂₁.toEuclideanLin u₁, I₂₂⁻¹.toEuclideanLin (I₂₁.toEuclideanLin u₁)⟫ +
        2 * ⟪I₂₁.toEuclideanLin u₁, u₂⟫ + ⟪u₂, I₂₂.toEuclideanLin u₂⟫ := by
    rw [mahalanobisForm_def, hinv_Δ₂, hΔ₂, inner_add_left, inner_add_right, inner_add_right,
      hsym₂₂ u₂ (I₂₂⁻¹.toEuclideanLin (I₂₁.toEuclideanLin u₁)), hcancel₂₂,
      real_inner_comm u₂ (I₂₁.toEuclideanLin u₁), hsym₂₂ u₂ u₂]; ring
  have hschur : mahalanobisForm
      (interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose) u₁ =
      ⟪I₁₁.toEuclideanLin u₁, u₁⟫ -
        ⟪I₂₁.toEuclideanLin u₁, I₂₂⁻¹.toEuclideanLin (I₂₁.toEuclideanLin u₁)⟫ := by
    rw [mahalanobisForm_def, inv_interestProjMatrix_mul_inv_mul_transpose hI₀]
    change ⟪u₁, (I₁₁ - I₁₂ * I₂₂⁻¹ * I₂₁).toEuclideanLin u₁⟫ = _
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    have h1 : ⟪u₁, I₁₁.toEuclideanLin u₁⟫ = ⟪I₁₁.toEuclideanLin u₁, u₁⟫ := real_inner_comm _ _
    have htriple : ⟪u₁, (I₁₂ * I₂₂⁻¹ * I₂₁).toEuclideanLin u₁⟫ =
        ⟪I₂₁.toEuclideanLin u₁, I₂₂⁻¹.toEuclideanLin (I₂₁.toEuclideanLin u₁)⟫ := by
      have hmul : (I₁₂ * I₂₂⁻¹ * I₂₁).toEuclideanLin u₁ =
          I₁₂.toEuclideanLin (I₂₂⁻¹.toEuclideanLin (I₂₁.toEuclideanLin u₁)) := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      rw [hmul, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hI₁₂_t]
    rw [h1, htriple]
  rw [hfull, hnuis, hschur]; ring

end SchurComplementMahalanobis

/-! ### 3. Composite Wilks Likelihood-Ratio Chi-Squared Limit Theorem -/

section CompositeWilksLimit

variable {ι K₁ K₂ Ω' Ω'' : Type*} [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
  {l : Filter ι}

/-- **Asymptotic equivalence of the composite Wilks statistic and the effective interest
Mahalanobis form**: under full and restricted Bahadur and quadratic log-likelihood expansions,
`compositeWilksLRStat` minus the marginal interest Mahalanobis form converges to `0` in
`P i`-probability along `l`. -/
theorem tendsto_measureReal_abs_compositeWilksLRStat_sub_mahalanobisForm_ge
    {I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ} {r : ι → ℝ} {θ₀ : EuclideanSpace ℝ (K₁ ⊕ K₂)}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (K₁ ⊕ K₂)}
    {θ_tilde₂ : (i : ι) → Ω i → EuclideanSpace ℝ K₂}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ (K₁ ⊕ K₂) → ℝ} {ρ₁ ρ₂ : (i : ι) → Ω i → ℝ}
    (hI₀ : I₀_mat.PosDef)
    (hbahadur₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hℓ₁ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ₁ i ω)
    (hρ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ₁ i ω|}) l (𝓝 0))
    (hbahadur₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_tilde₂ i ω - euclidSnd θ₀) -
        (nuisanceBlockMatrix I₀_mat)⁻¹.toEuclideanLin (euclidSnd (Δ i ω))‖}) l (𝓝 0))
    (hℓ₂ : ∀ i ω, ℓ i ω (euclidJoin (euclidFst θ₀) (θ_tilde₂ i ω)) - ℓ i ω θ₀ =
      ⟪r i • (θ_tilde₂ i ω - euclidSnd θ₀), euclidSnd (Δ i ω)⟫ -
        (1 / 2) * ⟪r i • (θ_tilde₂ i ω - euclidSnd θ₀),
          (nuisanceBlockMatrix I₀_mat).toEuclideanLin (r i • (θ_tilde₂ i ω - euclidSnd θ₀))⟫ +
        ρ₂ i ω)
    (hρ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ₂ i ω|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |compositeWilksLRStat (ℓ i) (θ_hat i)
          (fun ω ↦ euclidJoin (euclidFst θ₀) (θ_tilde₂ i ω)) ω -
        mahalanobisForm
          (interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose)
          (euclidFst (I₀_mat⁻¹.toEuclideanLin (Δ i ω)))|}) l (𝓝 0) := by
  let ℓ_nuis : (i : ι) → Ω i → EuclideanSpace ℝ K₂ → ℝ :=
    fun i ω θ₂ ↦ ℓ i ω (euclidJoin (euclidFst θ₀) θ₂)
  have hℓ_nuis (i : ι) (ω : Ω i) :
      ℓ_nuis i ω (θ_tilde₂ i ω) - ℓ_nuis i ω (euclidSnd θ₀) =
        ⟪r i • (θ_tilde₂ i ω - euclidSnd θ₀), euclidSnd (Δ i ω)⟫ -
          (1 / 2) * ⟪r i • (θ_tilde₂ i ω - euclidSnd θ₀),
            (nuisanceBlockMatrix I₀_mat).toEuclideanLin (r i • (θ_tilde₂ i ω - euclidSnd θ₀))⟫ +
          ρ₂ i ω := by simpa only [ℓ_nuis, euclidJoin_euclidFst_euclidSnd] using hℓ₂ i ω
  have hid (i : ι) (ω : Ω i) :
      compositeWilksLRStat (ℓ i) (θ_hat i)
          (fun ω' ↦ euclidJoin (euclidFst θ₀) (θ_tilde₂ i ω')) ω -
        mahalanobisForm
          (interestProjMatrix K₁ K₂ * I₀_mat⁻¹ * (interestProjMatrix K₁ K₂).transpose)
          (euclidFst (I₀_mat⁻¹.toEuclideanLin (Δ i ω))) =
      (wilksLRStat (ℓ i) θ₀ (θ_hat i) ω - mahalanobisForm I₀_mat (Δ i ω)) +
        (-(wilksLRStat (ℓ_nuis i) (euclidSnd θ₀) (θ_tilde₂ i) ω -
          mahalanobisForm (nuisanceBlockMatrix I₀_mat) (euclidSnd (Δ i ω)))) := by
    rw [compositeWilksLRStat_eq_wilksLRStat_sub (ℓ i) θ₀,
      ← mahalanobisForm_sub_nuisanceBlockMatrix_eq hI₀ (Δ i ω)]
    simp only [wilksLRStat_apply, ℓ_nuis, euclidJoin_euclidFst_euclidSnd]; ring
  simp_rw [hid]
  refine tendsto_measureReal_abs_add_ge
    (fun _ hδ ↦ tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge hI₀ hbahadur₁ hℓ₁
      hρ₁ hδ) (fun _ hδ ↦ ?_) hε
  simpa only [abs_neg] using tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge
    (posDef_nuisanceBlockMatrix hI₀) (Δ := fun i ω ↦ euclidSnd (Δ i ω)) hbahadur₂ hℓ_nuis hρ₂ hδ

/-- **Composite Wilks likelihood-ratio chi-squared limit theorem**: under score convergence
`Δ i → N(0, I₀_mat)` (`I₀_mat.PosDef`) and full and restricted Bahadur and quadratic
log-likelihood expansions, `compositeWilksLRStat` converges in distribution along a countably
generated filter `l` to `chiSquaredMeasure (Fintype.card K₁)`. -/
theorem tendstoInDistribution_compositeWilksLRStat_chiSquared [l.IsCountablyGenerated]
    {I₀_mat : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ} {r : ι → ℝ} {θ₀ : EuclideanSpace ℝ (K₁ ⊕ K₂)}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (K₁ ⊕ K₂)}
    {θ_tilde₂ : (i : ι) → Ω i → EuclideanSpace ℝ K₂}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ (K₁ ⊕ K₂) → ℝ} {ρ₁ ρ₂ : (i : ι) → Ω i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (K₁ ⊕ K₂)} {W : Ω'' → ℝ}
    (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hLR_meas : ∀ i, AEMeasurable (compositeWilksLRStat (ℓ i) (θ_hat i)
      (fun ω ↦ euclidJoin (euclidFst θ₀) (θ_tilde₂ i ω))) (P i))
    (hbahadur₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hℓ₁ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ₁ i ω)
    (hρ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ₁ i ω|}) l (𝓝 0))
    (hbahadur₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_tilde₂ i ω - euclidSnd θ₀) -
        (nuisanceBlockMatrix I₀_mat)⁻¹.toEuclideanLin (euclidSnd (Δ i ω))‖}) l (𝓝 0))
    (hℓ₂ : ∀ i ω, ℓ i ω (euclidJoin (euclidFst θ₀) (θ_tilde₂ i ω)) - ℓ i ω θ₀ =
      ⟪r i • (θ_tilde₂ i ω - euclidSnd θ₀), euclidSnd (Δ i ω)⟫ -
        (1 / 2) * ⟪r i • (θ_tilde₂ i ω - euclidSnd θ₀),
          (nuisanceBlockMatrix I₀_mat).toEuclideanLin (r i • (θ_tilde₂ i ω - euclidSnd θ₀))⟫ +
        ρ₂ i ω)
    (hρ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ₂ i ω|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card K₁)) P'') :
    TendstoInDistribution (fun i ↦ compositeWilksLRStat (ℓ i) (θ_hat i)
      (fun ω ↦ euclidJoin (euclidFst θ₀) (θ_tilde₂ i ω))) l W P P'' := by
  let J := interestProjMatrix K₁ K₂
  let V_ψ := J * I₀_mat⁻¹ * J.transpose
  let M : Matrix K₁ (K₁ ⊕ K₂) ℝ := J * I₀_mat⁻¹
  have hV_pd : V_ψ.PosDef := posDef_interestProjMatrix_mul_inv_mul_transpose hI₀
  have hu₀ : IsUnit I₀_mat.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
  have hM_apply (x : EuclideanSpace ℝ (K₁ ⊕ K₂)) :
      M.toEuclideanLin x = euclidFst (I₀_mat⁻¹.toEuclideanLin x) := by
    rw [← toEuclideanLin_interestProjMatrix]
    ext a; simp only [M, J, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let L_M : EuclideanSpace ℝ (K₁ ⊕ K₂) →L[ℝ] EuclideanSpace ℝ K₁ :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hcont_V : Continuous (mahalanobisForm V_ψ) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hV_pd)]; fun_prop
  have hQ_lim : TendstoInDistribution
      (fun i ω ↦ mahalanobisForm V_ψ (euclidFst (I₀_mat⁻¹.toEuclideanLin (Δ i ω)))) l
      (fun ω' ↦ mahalanobisForm V_ψ (L_M (Z ω'))) P P' := by
    have hcomp := hΔ.continuous_comp (g := fun x ↦ mahalanobisForm V_ψ (L_M x))
      (hcont_V.comp L_M.continuous)
    have hfn : (fun i ↦ (fun x ↦ mahalanobisForm V_ψ (L_M x)) ∘ Δ i) =
        fun i ω ↦ mahalanobisForm V_ψ (euclidFst (I₀_mat⁻¹.toEuclideanLin (Δ i ω))) := by
      ext i ω; simp [L_M, hM_apply]
    rwa [hfn] at hcomp
  have hcov : M * I₀_mat * M.transpose = V_ψ := by
    dsimp only [M, V_ψ]
    rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial I₀_mat⁻¹,
      hI₀.inv.isHermitian.eq]
    calc
      J * I₀_mat⁻¹ * I₀_mat * (I₀_mat⁻¹ * J.transpose)
          = J * (I₀_mat⁻¹ * I₀_mat) * (I₀_mat⁻¹ * J.transpose) := by simp only [Matrix.mul_assoc]
      _ = J * I₀_mat⁻¹ * J.transpose := by
            rw [Matrix.nonsing_inv_mul _ hu₀, Matrix.mul_one, Matrix.mul_assoc]
  have hmap_M : (multivariateGaussian 0 I₀_mat).map (fun z ↦ L_M z) =
      multivariateGaussian 0 V_ψ := by
    simpa only [L_M, LinearMap.coe_toContinuousLinearMap', map_zero, add_zero, hcov] using
      map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (K₁ ⊕ K₂)) hI₀.posSemidef M 0
  have hQZ_law := hasLaw_mahalanobisForm_multivariateGaussian_zero hV_pd
    ((HasLaw.mk L_M.measurable.aemeasurable hmap_M).fun_comp hZ)
  have hQ_W : TendstoInDistribution
      (fun i ω ↦ mahalanobisForm V_ψ (euclidFst (I₀_mat⁻¹.toEuclideanLin (Δ i ω)))) l W P P'' :=
    (tendstoInDistribution_congr_target_law hQZ_law.aemeasurable hW.aemeasurable
      (hQZ_law.map_eq.trans hW.map_eq.symm)).mp hQ_lim
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ_W hLR_meas fun ε hε ↦ ?_
  simpa only [Real.dist_eq, V_ψ, J] using
    tendsto_measureReal_abs_compositeWilksLRStat_sub_mahalanobisForm_ge
      hI₀ hbahadur₁ hℓ₁ hρ₁ hbahadur₂ hℓ₂ hρ₂ hε

end CompositeWilksLimit

/-! ### 4. Prefix-Split Specialization on `Fin k` and Correlated-Nuisance Sharpness Examples -/

section FinPrefixSplitAndWitnesses

/-- Canonical bijection `Fin r ⊕ Fin (k - r) ≃ Fin k` (`r ≤ k`) mapping `Fin r` to `{0, …, r - 1}`
and `Fin (k - r)` to `{r, …, k - 1}`. -/
def finPrefixSplitEquiv {r k : ℕ} (hr : r ≤ k) : Fin r ⊕ Fin (k - r) ≃ Fin k where
  toFun
    | Sum.inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
    | Sum.inr j => ⟨r + j.val, by omega⟩
  invFun m := if hm : m.val < r then Sum.inl ⟨m.val, hm⟩ else Sum.inr ⟨m.val - r, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr j => by
        have hnot : ¬ (r + j.val < r) := by omega
        have hsub : r + j.val - r = j.val := by omega
        simp [hnot, hsub]
  right_inv m := by
    by_cases hm : m.val < r
    · simp only [hm, dite_true, Fin.eta]
    · simp only [hm, dite_false]; ext; dsimp; omega

@[simp, grind =] theorem finPrefixSplitEquiv_inl {r k : ℕ} (hr : r ≤ k) (i : Fin r) :
    finPrefixSplitEquiv hr (Sum.inl i) = ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ := by rfl

@[simp, grind =] theorem finPrefixSplitEquiv_inr {r k : ℕ} (hr : r ≤ k) (j : Fin (k - r)) :
    finPrefixSplitEquiv hr (Sum.inr j) = ⟨r + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem finPrefixSplitEquiv_symm_of_lt {r k : ℕ} (hr : r ≤ k) (m : Fin k)
    (hm : m.val < r) : (finPrefixSplitEquiv hr).symm m = Sum.inl ⟨m.val, hm⟩ := by
  simp [finPrefixSplitEquiv, hm]

@[simp, grind =] theorem finPrefixSplitEquiv_symm_of_ge {r k : ℕ} (hr : r ≤ k) (m : Fin k)
    (hm : r ≤ m.val) : (finPrefixSplitEquiv hr).symm m = Sum.inr ⟨m.val - r, by omega⟩ := by
  simp [finPrefixSplitEquiv, not_lt.mpr hm]

/-- Canonical linear isometry equivalence
`EuclideanSpace ℝ (Fin r ⊕ Fin (k - r)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)` induced by
`finPrefixSplitEquiv hr`. -/
def euclidFinPrefixSplitEquiv {r k : ℕ} (hr : r ≤ k) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (k - r)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finPrefixSplitEquiv hr)

/-- Unfolding lemma for `euclidFinPrefixSplitEquiv`. -/
theorem euclidFinPrefixSplitEquiv_def {r k : ℕ} (hr : r ≤ k) :
    euclidFinPrefixSplitEquiv hr =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finPrefixSplitEquiv hr) := by rfl

/-- Canonical Borel measurable equivalence
`EuclideanSpace ℝ (Fin r ⊕ Fin (k - r)) ≃ᵐ EuclideanSpace ℝ (Fin k)` induced by
`euclidFinPrefixSplitEquiv hr`. -/
def euclidFinPrefixSplitMeasurableEquiv {r k : ℕ} (hr : r ≤ k) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (k - r)) ≃ᵐ EuclideanSpace ℝ (Fin k) :=
  (euclidFinPrefixSplitEquiv hr).toHomeomorph.toMeasurableEquiv

/-- Unfolding lemma for `euclidFinPrefixSplitMeasurableEquiv`. -/
theorem euclidFinPrefixSplitMeasurableEquiv_def {r k : ℕ} (hr : r ≤ k) :
    euclidFinPrefixSplitMeasurableEquiv hr =
      (euclidFinPrefixSplitEquiv hr).toHomeomorph.toMeasurableEquiv := by rfl

@[simp, grind =] theorem coe_euclidFinPrefixSplitMeasurableEquiv {r k : ℕ} (hr : r ≤ k) :
    (euclidFinPrefixSplitMeasurableEquiv hr :
      EuclideanSpace ℝ (Fin r ⊕ Fin (k - r)) → EuclideanSpace ℝ (Fin k)) =
      euclidFinPrefixSplitEquiv hr := by rfl

private lemma piLpCongrLeft_symm_toEuclideanLin {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ) (x : EuclideanSpace ℝ β) :
    (M.submatrix e e).toEuclideanLin ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm (M.toEuclideanLin x) := by
  ext i
  simp only [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, WithLp.ofLp_toLp]
  exact Equiv.sum_comp e fun b ↦ M (e i) b * x.ofLp b

private lemma submatrix_inv_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {M : Matrix β β ℝ} (hM : M.PosDef) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  apply Matrix.inv_eq_right_inv
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hu]
  ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

/-- **Prefix-split composite Wilks chi-squared limit on `EuclideanSpace ℝ (Fin k)`**:
testing `r ≤ k` prefix interest coordinates while profiling over the `k - r` suffix nuisance
coordinates yields an asymptotic `chiSquaredMeasure r` limit law. -/
theorem tendstoInDistribution_compositeWilksLRStat_finPrefix_chiSquared
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r k : ℕ} (hr : r ≤ k)
    {I₀_mat : Matrix (Fin k) (Fin k) ℝ} {s : ι → ℝ} {θ₀ : EuclideanSpace ℝ (Fin k)}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (Fin k)}
    {θ_tilde₂ : (i : ι) → Ω i → EuclideanSpace ℝ (Fin (k - r))}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ (Fin k) → ℝ} {ρ₁ ρ₂ : (i : ι) → Ω i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)} {W : Ω'' → ℝ}
    (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hLR_meas : ∀ i, AEMeasurable (compositeWilksLRStat (ℓ i) (θ_hat i)
      (fun ω ↦ euclidFinPrefixSplitEquiv hr
        (euclidJoin (euclidFst ((euclidFinPrefixSplitEquiv hr).symm θ₀)) (θ_tilde₂ i ω)))) (P i))
    (hbahadur₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖s i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hℓ₁ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪s i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪s i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (s i • (θ_hat i ω - θ₀))⟫ +
        ρ₁ i ω)
    (hρ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ₁ i ω|}) l (𝓝 0))
    (hbahadur₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖s i • (θ_tilde₂ i ω - euclidSnd ((euclidFinPrefixSplitEquiv hr).symm θ₀)) -
        (nuisanceBlockMatrix (I₀_mat.submatrix (finPrefixSplitEquiv hr)
          (finPrefixSplitEquiv hr)))⁻¹.toEuclideanLin
          (euclidSnd ((euclidFinPrefixSplitEquiv hr).symm (Δ i ω)))‖}) l (𝓝 0))
    (hℓ₂ : ∀ i ω,
      ℓ i ω (euclidFinPrefixSplitEquiv hr
          (euclidJoin (euclidFst ((euclidFinPrefixSplitEquiv hr).symm θ₀)) (θ_tilde₂ i ω))) -
        ℓ i ω θ₀ =
      ⟪s i • (θ_tilde₂ i ω - euclidSnd ((euclidFinPrefixSplitEquiv hr).symm θ₀)),
          euclidSnd ((euclidFinPrefixSplitEquiv hr).symm (Δ i ω))⟫ -
        (1 / 2) * ⟪s i • (θ_tilde₂ i ω - euclidSnd ((euclidFinPrefixSplitEquiv hr).symm θ₀)),
          (nuisanceBlockMatrix (I₀_mat.submatrix (finPrefixSplitEquiv hr)
            (finPrefixSplitEquiv hr))).toEuclideanLin
            (s i • (θ_tilde₂ i ω - euclidSnd ((euclidFinPrefixSplitEquiv hr).symm θ₀)))⟫ +
        ρ₂ i ω)
    (hρ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ₂ i ω|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure r) P'') :
    TendstoInDistribution (fun i ↦ compositeWilksLRStat (ℓ i) (θ_hat i)
      (fun ω ↦ euclidFinPrefixSplitEquiv hr
        (euclidJoin (euclidFst ((euclidFinPrefixSplitEquiv hr).symm θ₀)) (θ_tilde₂ i ω))))
      l W P P'' := by
  let e_idx := finPrefixSplitEquiv hr
  let e := euclidFinPrefixSplitEquiv hr
  let I₀_split := I₀_mat.submatrix e_idx e_idx
  have hI₀_split : I₀_split.PosDef := hI₀.submatrix e_idx.injective
  have he_symm_eq : (e.symm : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin r ⊕ Fin (k - r))) =
      fun x ↦ toLp 2 fun idx ↦ x (e_idx idx) := by
    ext x idx
    simp [e, e_idx, euclidFinPrefixSplitEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply]
  have hΔ_split : TendstoInDistribution (fun i ω ↦ e.symm (Δ i ω)) l (fun ω' ↦ e.symm (Z ω'))
      P P' := hΔ.continuous_comp e.symm.continuous
  have hmap_split : (multivariateGaussian 0 I₀_mat).map
      (e.symm : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin r ⊕ Fin (k - r))) =
      multivariateGaussian 0 I₀_split := by
    rw [he_symm_eq]
    have h0 : (toLp 2 fun _ : Fin r ⊕ Fin (k - r) ↦ (0 : ℝ)) = 0 := by ext; rfl
    simpa only [I₀_split, PiLp.zero_apply, h0] using
      map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) hI₀.posSemidef e_idx
  have hZ_split : HasLaw (fun ω' ↦ e.symm (Z ω')) (multivariateGaussian 0 I₀_split) P' :=
    (HasLaw.mk e.symm.continuous.measurable.aemeasurable hmap_split).fun_comp hZ
  let ℓ_split : (i : ι) → Ω i → EuclideanSpace ℝ (Fin r ⊕ Fin (k - r)) → ℝ :=
    fun i ω u ↦ ℓ i ω (e u)
  have hstat_eq (i : ι) : compositeWilksLRStat (ℓ_split i) (fun ω ↦ e.symm (θ_hat i ω))
      (fun ω ↦ euclidJoin (euclidFst (e.symm θ₀)) (θ_tilde₂ i ω)) =
      compositeWilksLRStat (ℓ i) (θ_hat i)
        (fun ω ↦ e (euclidJoin (euclidFst (e.symm θ₀)) (θ_tilde₂ i ω))) := by
    ext ω; simp [compositeWilksLRStat, ℓ_split]
  have hbah₁_split (ε : ℝ) (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖s i • (e.symm (θ_hat i ω) - e.symm θ₀) -
        I₀_split⁻¹.toEuclideanLin (e.symm (Δ i ω))‖}) l (𝓝 0) := by
    have hnorm (i : ι) (ω : Ω i) :
        ‖s i • (e.symm (θ_hat i ω) - e.symm θ₀) - I₀_split⁻¹.toEuclideanLin (e.symm (Δ i ω))‖ =
          ‖s i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖ := by
      have hlin : I₀_split⁻¹.toEuclideanLin (e.symm (Δ i ω)) =
          e.symm (I₀_mat⁻¹.toEuclideanLin (Δ i ω)) := by
        dsimp only [I₀_split, e]
        rw [submatrix_inv_equiv e_idx hI₀, euclidFinPrefixSplitEquiv_def]
        exact piLpCongrLeft_symm_toEuclideanLin e_idx I₀_mat⁻¹ (Δ i ω)
      rw [hlin, ← map_sub e.symm, ← map_smul e.symm, ← map_sub e.symm, e.symm.norm_map]
    simp_rw [hnorm]; exact hbahadur₁ ε hε
  have hℓ₁_split (i : ι) (ω : Ω i) :
      ℓ_split i ω (e.symm (θ_hat i ω)) - ℓ_split i ω (e.symm θ₀) =
        ⟪s i • (e.symm (θ_hat i ω) - e.symm θ₀), e.symm (Δ i ω)⟫ -
          (1 / 2) * ⟪s i • (e.symm (θ_hat i ω) - e.symm θ₀),
            I₀_split.toEuclideanLin (s i • (e.symm (θ_hat i ω) - e.symm θ₀))⟫ + ρ₁ i ω := by
    have hu : s i • (e.symm (θ_hat i ω) - e.symm θ₀) = e.symm (s i • (θ_hat i ω - θ₀)) := by
      rw [map_smul, map_sub]
    have hIu : I₀_split.toEuclideanLin (e.symm (s i • (θ_hat i ω - θ₀))) =
        e.symm (I₀_mat.toEuclideanLin (s i • (θ_hat i ω - θ₀))) := by
      dsimp only [I₀_split, e]; rw [euclidFinPrefixSplitEquiv_def]
      exact piLpCongrLeft_symm_toEuclideanLin e_idx I₀_mat (s i • (θ_hat i ω - θ₀))
    simp only [ℓ_split, e.apply_symm_apply, hu, hIu, e.symm.inner_map_map]; exact hℓ₁ i ω
  have hℓ₂_split (i : ι) (ω : Ω i) :
      ℓ_split i ω (euclidJoin (euclidFst (e.symm θ₀)) (θ_tilde₂ i ω)) -
        ℓ_split i ω (e.symm θ₀) =
      ⟪s i • (θ_tilde₂ i ω - euclidSnd (e.symm θ₀)), euclidSnd (e.symm (Δ i ω))⟫ -
        (1 / 2) * ⟪s i • (θ_tilde₂ i ω - euclidSnd (e.symm θ₀)),
          (nuisanceBlockMatrix I₀_split).toEuclideanLin
            (s i • (θ_tilde₂ i ω - euclidSnd (e.symm θ₀)))⟫ + ρ₂ i ω := by
    simpa only [ℓ_split, e.apply_symm_apply] using hℓ₂ i ω
  have hW_card : HasLaw W (chiSquaredMeasure (Fintype.card (Fin r))) P'' := by
    rwa [Fintype.card_fin]
  simpa only [hstat_eq] using tendstoInDistribution_compositeWilksLRStat_chiSquared hI₀_split
    hΔ_split hZ_split (fun i ↦ (hstat_eq i).symm ▸ hLR_meas i) hbah₁_split hℓ₁_split hρ₁
    hbahadur₂ hℓ₂_split hρ₂ hW_card

private def correlatedInfoMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ 2) (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 2)

private lemma posDef_correlatedInfoMatrix : correlatedInfoMatrix.PosDef := by
  have hsymm : correlatedInfoMatrix.IsHermitian := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [correlatedInfoMatrix]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  simp only [star_trivial]
  let x : ℝ := v (Sum.inl 0); let y : ℝ := v (Sum.inr 0)
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hzero; refine hv (funext fun idx ↦ ?_)
    rcases idx with i | j <;> [fin_cases i; fin_cases j]
    · exact hzero.1
    · exact hzero.2
  have hdot : v ⬝ᵥ (correlatedInfoMatrix *ᵥ v) = (x + y) ^ 2 + x ^ 2 + y ^ 2 := by
    simp only [correlatedInfoMatrix, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, x, y]; ring
  rw [hdot]
  rcases hxy with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (x + y), sq_nonneg y]
  · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (x + y), sq_nonneg x]

/-- **Correlated-nuisance Schur-complement sharpness example** on `Fin 1 ⊕ Fin 1`: for
`I₀ = [[2, 1], [1, 2]]` (`I₁₂ = 1 ≠ 0`), `nuisanceBlockMatrix I₀ = [2]`, the effective Fisher
information is `3/2`, and the marginal asymptotic variance `2/3` strictly exceeds `(I₁₁)⁻¹ = 1/2`.
-/
theorem exists_correlated_nuisance_schur_sharpness :
    ∃ I₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      let J := interestProjMatrix (Fin 1) (Fin 1)
      let V_ψ := J * I₀⁻¹ * J.transpose
      I₀.PosDef ∧ I₀ (Sum.inl 0) (Sum.inr 0) = 1 ∧ nuisanceBlockMatrix I₀ 0 0 = 2 ∧
      V_ψ⁻¹ 0 0 = 3 / 2 ∧ V_ψ 0 0 = 2 / 3 ∧ (I₀.toBlocks₁₁)⁻¹ 0 0 = 1 / 2 ∧
      (I₀.toBlocks₁₁)⁻¹ 0 0 < V_ψ 0 0 ∧ V_ψ 0 0 ≠ (I₀.toBlocks₁₁)⁻¹ 0 0 := by
  refine ⟨correlatedInfoMatrix, ?_⟩
  let I₀ := correlatedInfoMatrix
  let J := interestProjMatrix (Fin 1) (Fin 1)
  let V_ψ := J * I₀⁻¹ * J.transpose
  have hpd : I₀.PosDef := posDef_correlatedInfoMatrix
  have h1x1_inv {c : ℝ} (hc : c ≠ 0) : (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ 0 0 = c⁻¹ := by
    have hmul : (Matrix.of fun _ _ : Fin 1 ↦ c) * (Matrix.of fun _ _ : Fin 1 ↦ c⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hc]
    exact congrFun (congrFun (Matrix.inv_eq_right_inv hmul) 0) 0
  have hnuis_inv : (nuisanceBlockMatrix I₀)⁻¹ 0 0 = 1 / 2 := by
    have hnuis : nuisanceBlockMatrix I₀ = Matrix.of fun _ _ ↦ (2 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hnuis, h1x1_inv (by norm_num)]; norm_num
  have hVinv_mat : V_ψ⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ (3 / 2 : ℝ) := by
    rw [inv_interestProjMatrix_mul_inv_mul_transpose hpd]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, hnuis_inv]
    change 2 - 1 * (1 / 2) * 1 = (3 / 2 : ℝ); norm_num
  have hVinv_val : V_ψ⁻¹ 0 0 = 3 / 2 := by rw [hVinv_mat]; rfl
  have hV_val : V_ψ 0 0 = 2 / 3 := by
    have hinv_inv : (V_ψ⁻¹)⁻¹ = V_ψ := Matrix.nonsing_inv_nonsing_inv V_ψ
      (isUnit_iff_ne_zero.mpr (posDef_interestProjMatrix_mul_inv_mul_transpose hpd).det_pos.ne')
    rw [← hinv_inv, hVinv_mat, h1x1_inv (by norm_num)]; norm_num
  have hI₁₁_inv : (I₀.toBlocks₁₁)⁻¹ 0 0 = 1 / 2 := by
    have hI₁₁ : I₀.toBlocks₁₁ = Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) := rfl
    rw [hI₁₁, h1x1_inv (by norm_num)]; norm_num
  exact ⟨hpd, rfl, rfl, hVinv_val, hV_val, hI₁₁_inv, by linarith, by linarith⟩

/-- **Composite Wilks distributional example** on `Fin 1 ⊕ Fin 1`: for
`I₀ = [[2, 1], [1, 2]]` and a smooth non-quadratic log-likelihood sequence `ℓ n` satisfying both
the full and restricted expansions simultaneously, `compositeWilksLRStat` is non-degenerate and
converges in distribution along `atTop` to `chiSquaredMeasure 1`. -/
theorem exists_compositeWilksLRStat_chiSquared_witness :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    ∃ (I₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (r : ℕ → ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (θ_hat : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (θ_tilde₂ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ℓ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ),
      I₀.PosDef ∧ I₀ (Sum.inl 0) (Sum.inr 0) ≠ 0 ∧ θ₀ ≠ 0 ∧ Tendsto r atTop atTop ∧
      (∃ ω, θ_hat 0 ω ≠ euclidJoin (euclidFst θ₀) (θ_tilde₂ 0 ω)) ∧
      TendstoInDistribution (fun n ↦ compositeWilksLRStat (ℓ n) (θ_hat n)
        (fun ω ↦ euclidJoin (euclidFst θ₀) (θ_tilde₂ n ω)))
        atTop (id : ℝ → ℝ) (fun _ ↦ multivariateGaussian 0 I₀) (chiSquaredMeasure 1) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  let I₀ := correlatedInfoMatrix
  have hI₀ : I₀.PosDef := posDef_correlatedInfoMatrix
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_pos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_top : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let θ₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := euclidJoin (toLp 2 ![1]) (toLp 2 ![-1])
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v.ofLp (Sum.inl 0)) h
    norm_num [θ₀] at h0
  let Δ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun _ ω ↦ ω
  let θ_hat : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun n ω ↦ θ₀ + (r n)⁻¹ • I₀⁻¹.toEuclideanLin ω
  let θ_tilde₂ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ euclidSnd θ₀ + (r n)⁻¹ • (nuisanceBlockMatrix I₀)⁻¹.toEuclideanLin (euclidSnd ω)
  let ℓ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ :=
    fun n ω θ ↦ ⟪r n • (θ - θ₀), ω⟫ -
      (1 / 2) * ⟪r n • (θ - θ₀), I₀.toEuclideanLin (r n • (θ - θ₀))⟫ +
      (r n)⁻¹ * Real.sin ‖θ - θ₀‖
  let ρ₁ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ :=
    fun n ω ↦ (r n)⁻¹ * Real.sin ‖θ_hat n ω - θ₀‖
  let ρ₂ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ :=
    fun n ω ↦ (r n)⁻¹ * Real.sin ‖euclidJoin (euclidFst θ₀) (θ_tilde₂ n ω) - θ₀‖
  let P₀ := multivariateGaussian 0 I₀
  have h_inv_lim : Tendsto (fun n : ℕ ↦ (r n)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
  have hsin_to_zero (g : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ)
      (hg : ∀ n ω, |g n ω| ≤ (r n)⁻¹) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |g n ω|}) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <|
      (h_inv_lim.eventually (Metric.ball_mem_nhds 0 hε)).mono fun n hn ↦ by
        have hn' : (r n)⁻¹ < ε := by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
            abs_of_pos (inv_pos.mpr (hr_pos n))] using hn
        dsimp only
        rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ |g n ω|}) fun ω hge ↦
            not_lt_of_ge hge ((hg n ω).trans_lt hn'), measureReal_empty]
  have hbah₁ (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P₀.real
      {ω | ε ≤ ‖r n • (θ_hat n ω - θ₀) - I₀⁻¹.toEuclideanLin (Δ n ω)‖}) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by
      have hz (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
          r n • (θ_hat n ω - θ₀) - I₀⁻¹.toEuclideanLin (Δ n ω) = 0 := by
        simp [θ_hat, Δ, smul_smul, (hr_pos n).ne']
      rw [Set.eq_empty_of_forall_notMem
          (s := {ω | ε ≤ ‖r n • (θ_hat n ω - θ₀) - I₀⁻¹.toEuclideanLin (Δ n ω)‖})
          fun ω (hge : ε ≤ _) ↦ not_lt_of_ge hge (by rw [hz ω, norm_zero]; exact hε),
        measureReal_empty]
  have hbah₂ (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P₀.real
      {ω | ε ≤ ‖r n • (θ_tilde₂ n ω - euclidSnd θ₀) -
        (nuisanceBlockMatrix I₀)⁻¹.toEuclideanLin (euclidSnd (Δ n ω))‖}) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by
      have hz (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
          r n • (θ_tilde₂ n ω - euclidSnd θ₀) -
            (nuisanceBlockMatrix I₀)⁻¹.toEuclideanLin (euclidSnd (Δ n ω)) = 0 := by
        simp [θ_tilde₂, Δ, smul_smul, (hr_pos n).ne']
      rw [Set.eq_empty_of_forall_notMem
          (s := {ω | ε ≤ ‖r n • (θ_tilde₂ n ω - euclidSnd θ₀) -
            (nuisanceBlockMatrix I₀)⁻¹.toEuclideanLin (euclidSnd (Δ n ω))‖})
          fun ω (hge : ε ≤ _) ↦ not_lt_of_ge hge (by rw [hz ω, norm_zero]; exact hε),
        measureReal_empty]
  have hℓ₁ (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
      ℓ n ω (θ_hat n ω) - ℓ n ω θ₀ =
        ⟪r n • (θ_hat n ω - θ₀), Δ n ω⟫ -
          (1 / 2) * ⟪r n • (θ_hat n ω - θ₀), I₀.toEuclideanLin (r n • (θ_hat n ω - θ₀))⟫ +
          ρ₁ n ω := by simp [ℓ, ρ₁, Δ]
  have hℓ₂ (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
      ℓ n ω (euclidJoin (euclidFst θ₀) (θ_tilde₂ n ω)) - ℓ n ω θ₀ =
        ⟪r n • (θ_tilde₂ n ω - euclidSnd θ₀), euclidSnd (Δ n ω)⟫ -
          (1 / 2) * ⟪r n • (θ_tilde₂ n ω - euclidSnd θ₀),
            (nuisanceBlockMatrix I₀).toEuclideanLin (r n • (θ_tilde₂ n ω - euclidSnd θ₀))⟫ +
          ρ₂ n ω := by
    let v₂ := r n • (θ_tilde₂ n ω - euclidSnd θ₀)
    have hdiff : r n • (euclidJoin (euclidFst θ₀) (θ_tilde₂ n ω) - θ₀) = euclidJoin 0 v₂ := by
      ext (a | b) <;> simp [v₂]
    have hlin1 : ⟪euclidJoin (0 : EuclideanSpace ℝ (Fin 1)) v₂, ω⟫ = ⟪v₂, euclidSnd ω⟫ := by
      conv_lhs => rw [← euclidJoin_euclidFst_euclidSnd ω]
      rw [inner_euclidJoin, inner_zero_left, zero_add]
    have hlin2 : ⟪euclidJoin (0 : EuclideanSpace ℝ (Fin 1)) v₂,
        I₀.toEuclideanLin (euclidJoin 0 v₂)⟫ =
        ⟪v₂, (nuisanceBlockMatrix I₀).toEuclideanLin v₂⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
        euclidJoin_apply_inl, euclidJoin_apply_inr, PiLp.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        nuisanceBlockMatrix_apply]
    simp only [ℓ, ρ₂, Δ, sub_self, smul_zero, inner_zero_left, mul_zero, norm_zero, Real.sin_zero,
      sub_zero, add_zero]
    rw [hdiff, hlin1, hlin2]
  have hLR_meas (n : ℕ) : AEMeasurable (compositeWilksLRStat (ℓ n) (θ_hat n)
      (fun ω ↦ euclidJoin (euclidFst θ₀) (θ_tilde₂ n ω))) P₀ := by
    have hcont_ℓ (f : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (hf : Continuous f) : Continuous (fun ω ↦ ℓ n ω (f ω)) := by
      have hU : Continuous (fun ω ↦ r n • (f ω - θ₀)) := (hf.sub continuous_const).const_smul (r n)
      have hL₀ := (LinearMap.toContinuousLinearMap I₀.toEuclideanLin).continuous
      have h1 : Continuous (fun ω ↦ ⟪r n • (f ω - θ₀), ω⟫) := hU.inner continuous_id
      have h2 : Continuous (fun ω ↦ ⟪r n • (f ω - θ₀), I₀.toEuclideanLin (r n • (f ω - θ₀))⟫) :=
        hU.inner (hL₀.comp hU)
      have h3 : Continuous (fun ω ↦ (r n)⁻¹ * Real.sin ‖f ω - θ₀‖) :=
        continuous_const.mul (Real.continuous_sin.comp (hf.sub continuous_const).norm)
      exact (h1.sub (continuous_const.mul h2)).add h3
    have hf₁ : Continuous (θ_hat n) :=
      continuous_const.add
        ((LinearMap.toContinuousLinearMap I₀⁻¹.toEuclideanLin).continuous.const_smul (r n)⁻¹)
    have hf₂ : Continuous (fun ω ↦ euclidJoin (euclidFst θ₀) (θ_tilde₂ n ω)) := by
      let L₂ := LinearMap.toContinuousLinearMap (nuisanceBlockMatrix I₀)⁻¹.toEuclideanLin
      have ht₂ : Continuous (θ_tilde₂ n) :=
        continuous_const.add ((L₂.continuous.comp continuous_euclidSnd).const_smul (r n)⁻¹)
      exact continuous_euclidJoin.comp (continuous_const.prodMk ht₂)
    rw [compositeWilksLRStat_def]
    exact (continuous_const.mul ((hcont_ℓ _ hf₁).sub (hcont_ℓ _ hf₂))).measurable.aemeasurable
  have hρ₁_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real {ω | ε ≤ |ρ₁ n ω|}) atTop (𝓝 0) :=
    hsin_to_zero ρ₁ fun n ω ↦ by
      dsimp only [ρ₁]; rw [abs_mul, abs_of_pos (inv_pos.mpr (hr_pos n))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (hr_pos n).le) (Real.abs_sin_le_one _)
  have hρ₂_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real {ω | ε ≤ |ρ₂ n ω|}) atTop (𝓝 0) :=
    hsin_to_zero ρ₂ fun n ω ↦ by
      dsimp only [ρ₂]; rw [abs_mul, abs_of_pos (inv_pos.mpr (hr_pos n))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (hr_pos n).le) (Real.abs_sin_le_one _)
  have hsep : ∃ ω, θ_hat 0 ω ≠ euclidJoin (euclidFst θ₀) (θ_tilde₂ 0 ω) := by
    let ω₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := I₀.toEuclideanLin (euclidJoin (toLp 2 ![1]) 0)
    refine ⟨ω₀, fun h ↦ ?_⟩
    have hu₀ : IsUnit I₀.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
    have hinv_ω₀ : I₀⁻¹.toEuclideanLin ω₀ = euclidJoin (toLp 2 ![1]) 0 := by
      simp only [ω₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hu₀, Matrix.one_mulVec, toLp_ofLp]
    have hfst := congrArg (fun v ↦ (euclidFst v).ofLp 0) h
    simp only [θ_hat, r, Nat.cast_zero, zero_add, inv_one, one_smul, hinv_ω₀, euclidFst_add,
      euclidFst_euclidJoin, PiLp.add_apply] at hfst
    norm_num at hfst
  have hW_id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card (Fin 1)))
      (chiSquaredMeasure 1) := by simpa only [Fintype.card_fin, Nat.cast_one] using HasLaw.id
  refine ⟨I₀, r, θ₀, θ_hat, θ_tilde₂, ℓ, hI₀, by simp [I₀, correlatedInfoMatrix], hθ₀_ne,
    hr_top, hsep, ?_⟩
  exact tendstoInDistribution_compositeWilksLRStat_chiSquared hI₀
    (tendstoInDistribution_const aemeasurable_id) HasLaw.id hLR_meas hbah₁ hℓ₁ hρ₁_lim
    hbah₂ hℓ₂ hρ₂_lim hW_id

end FinPrefixSplitAndWitnesses

end ProbabilityTheory

end
