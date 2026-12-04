/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.Matrix.BlockMajorization
import PaperLib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Stratified Mixed-Model Pseudo-Fisher Information and Posterior Curvature

Fixed-random cross-information matrices, stratified mixed-model pseudo-Fisher information matrices,
fixed-effects Schur complements, and cluster-specific random-effects posterior curvature matrices
assembled around Mathlib's `Matrix.blockDiagonal'`, together with their scalar random-intercept
specializations and variance-component update positivity. All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.Statistics.GeneralizedLinear.crossInfoMatrix`: fixed-random cross-information matrix
  concatenating cluster blocks `Ftilde i : Matrix κ (τ i) ℝ`.
- `PaperLib.Statistics.GeneralizedLinear.fullMixedPseudoFisher`: `2 × 2` block mixed-model
  pseudo-Fisher matrix combining `Fhat`, `crossInfoMatrix Ftilde`, and `Matrix.blockDiagonal' F`.
- `PaperLib.Statistics.GeneralizedLinear.fixedEffectsSchur`: fixed-effects Schur complement
  `Fhat - ∑ i, Ftilde i * (F i)⁻¹ * (Ftilde i)ᵀ`.
- `PaperLib.Statistics.GeneralizedLinear.posteriorCurvature`: cluster-specific random-effects
  posterior curvature `(F i)⁻¹ + (F i)⁻¹ * (Ftilde i)ᵀ * S⁻¹ * Ftilde i * (F i)⁻¹`.
- `PaperLib.Statistics.GeneralizedLinear.scalarSchurComplement`,
  `PaperLib.Statistics.GeneralizedLinear.scalarPosteriorCurvature`,
  `PaperLib.Statistics.GeneralizedLinear.scalarVarianceUpdate`: scalar random-intercept
  specializations (`τ i = Fin 1`) and empirical-Bayes variance-component update.

## Main results

- `PaperLib.Statistics.GeneralizedLinear.fixedEffectsSchur_finOne_eq`,
  `PaperLib.Statistics.GeneralizedLinear.scalarPosteriorCurvature_eq_posteriorCurvature`: exact
  agreement between the scalar random-intercept formulas and the `Fin 1` matrix formulation.
- `PaperLib.Statistics.GeneralizedLinear.schurComplement_fullMixedPseudoFisher`,
  `PaperLib.Statistics.GeneralizedLinear.posteriorCurvature_eq_inv_block`: Schur-complement
  reduction, invertibility of `fullMixedPseudoFisher`, and identification of the
  `(Sum.inr ⟨i, a⟩, Sum.inr ⟨i, b⟩)` inverse block with `posteriorCurvature`.
- `PaperLib.Statistics.GeneralizedLinear.posteriorCurvature_posDef`,
  `PaperLib.Statistics.GeneralizedLinear.fullMixedPseudoFisher_posDef`,
  `PaperLib.Statistics.GeneralizedLinear.scalarPosteriorCurvature_pos`,
  `PaperLib.Statistics.GeneralizedLinear.scalarVarianceUpdate_pos`: positive definiteness of
  `posteriorCurvature` and `fullMixedPseudoFisher`, and strict positivity of the scalar posterior
  curvature and variance-component update.
- `PaperLib.Statistics.GeneralizedLinear.not_isUnit_blockDiagonal'_of_eq_zero`,
  `PaperLib.Statistics.GeneralizedLinear.not_posDef_fullMixedPseudoFisher_of_eq_zero`: singularity
  of `Matrix.blockDiagonal' F` and failure of positive definiteness of `fullMixedPseudoFisher`
  when some nonempty cluster block vanishes, illustrated on concrete `Fin 2` positive-definite and
  boundary degenerate examples.

## References

- N. E. Breslow and D. G. Clayton, "Approximate Inference in Generalized Linear Mixed Models",
  *Journal of the American Statistical Association* **88** (1993), 9--25,
  doi:10.1080/01621459.1993.10594284.
- D. A. Harville, "Maximum Likelihood Approaches to Variance Component Estimation and to Related
  Problems", *Journal of the American Statistical Association* **72** (1977), 320--338,
  doi:10.1080/01621459.1977.10480998.
- N. M. Laird and J. H. Ware, "Random-Effects Models for Longitudinal Data", *Biometrics* **38**
  (1982), 963--974, doi:10.2307/2529876.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
- C. E. McCulloch and S. R. Searle, *Generalized, Linear, and Mixed Models*, John Wiley & Sons,
  2001, doi:10.1002/0471722073.
- C. R. Rao, *Linear Statistical Inference and its Applications*, 2nd ed., John Wiley & Sons, 1973,
  doi:10.1002/9780470316436.
-/

public section

open scoped Matrix

namespace PaperLib.Statistics.GeneralizedLinear

/-! ### 1. Stratified Mixed-Model Pseudo-Fisher System -/

section MixedModelSystemDefs

/-- Fixed-random cross-information matrix in `Matrix κ (Σ i, τ i) ℝ` concatenating cluster blocks
`Ftilde i : Matrix κ (τ i) ℝ` horizontally. -/
@[expose] def crossInfoMatrix {ι κ : Type*} {τ : ι → Type*}
    (Ftilde : ∀ i, Matrix κ (τ i) ℝ) :
    Matrix κ (Σ i, τ i) ℝ :=
  Matrix.of fun r p ↦ Ftilde p.1 r p.2

/-- Definitional expansion of `crossInfoMatrix`. -/
lemma crossInfoMatrix_def {ι κ : Type*} {τ : ι → Type*}
    (Ftilde : ∀ i, Matrix κ (τ i) ℝ) :
    crossInfoMatrix Ftilde = Matrix.of fun r p ↦ Ftilde p.1 r p.2 :=
  rfl

/-- Entrywise evaluation of `crossInfoMatrix`. -/
@[simp, grind =]
lemma crossInfoMatrix_apply {ι κ : Type*} {τ : ι → Type*}
    (Ftilde : ∀ i, Matrix κ (τ i) ℝ) (r : κ) (p : Σ i, τ i) :
    crossInfoMatrix Ftilde r p = Ftilde p.1 r p.2 :=
  rfl

/-- Stratified mixed-model `2 × 2` block pseudo-Fisher information matrix built from `Fhat`,
`crossInfoMatrix Ftilde`, and `Matrix.blockDiagonal' F` on `κ ⊕ Σ i, τ i`. -/
@[expose] def fullMixedPseudoFisher {ι κ : Type*} [DecidableEq ι] {τ : ι → Type*}
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) :
    Matrix (κ ⊕ Σ i, τ i) (κ ⊕ Σ i, τ i) ℝ :=
  Matrix.fromBlocks Fhat (crossInfoMatrix Ftilde) (crossInfoMatrix Ftilde)ᵀ
    (Matrix.blockDiagonal' F)

/-- Definitional expansion of `fullMixedPseudoFisher`. -/
lemma fullMixedPseudoFisher_def {ι κ : Type*} [DecidableEq ι] {τ : ι → Type*}
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) :
    fullMixedPseudoFisher Fhat Ftilde F =
      Matrix.fromBlocks Fhat (crossInfoMatrix Ftilde) (crossInfoMatrix Ftilde)ᵀ
        (Matrix.blockDiagonal' F) :=
  rfl

/-- Top-left block entry of `fullMixedPseudoFisher`. -/
@[simp, grind =]
lemma fullMixedPseudoFisher_apply₁₁ {ι κ : Type*} [DecidableEq ι] {τ : ι → Type*}
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (r s : κ) :
    fullMixedPseudoFisher Fhat Ftilde F (Sum.inl r) (Sum.inl s) = Fhat r s :=
  rfl

/-- Top-right block entry of `fullMixedPseudoFisher`. -/
@[simp, grind =]
lemma fullMixedPseudoFisher_apply₁₂ {ι κ : Type*} [DecidableEq ι] {τ : ι → Type*}
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (r : κ) (p : Σ i, τ i) :
    fullMixedPseudoFisher Fhat Ftilde F (Sum.inl r) (Sum.inr p) = Ftilde p.1 r p.2 :=
  rfl

/-- Bottom-left block entry of `fullMixedPseudoFisher`. -/
@[simp, grind =]
lemma fullMixedPseudoFisher_apply₂₁ {ι κ : Type*} [DecidableEq ι] {τ : ι → Type*}
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (p : Σ i, τ i) (r : κ) :
    fullMixedPseudoFisher Fhat Ftilde F (Sum.inr p) (Sum.inl r) = Ftilde p.1 r p.2 :=
  rfl

/-- Bottom-right block entry of `fullMixedPseudoFisher`. -/
@[simp, grind =]
lemma fullMixedPseudoFisher_apply₂₂ {ι κ : Type*} [DecidableEq ι] {τ : ι → Type*}
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (p q : Σ i, τ i) :
    fullMixedPseudoFisher Fhat Ftilde F (Sum.inr p) (Sum.inr q) =
      Matrix.blockDiagonal' F p q :=
  rfl

/-- Fixed-effects Schur complement `Fhat - ∑ i, Ftilde i * (F i)⁻¹ * (Ftilde i)ᵀ` in
`Matrix κ κ ℝ`. -/
@[expose] noncomputable def fixedEffectsSchur {ι κ : Type*} [Fintype ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) :
    Matrix κ κ ℝ :=
  Fhat - ∑ i : ι, Ftilde i * (F i)⁻¹ * (Ftilde i)ᵀ

/-- Definitional expansion of `fixedEffectsSchur`. -/
lemma fixedEffectsSchur_def {ι κ : Type*} [Fintype ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) :
    fixedEffectsSchur Fhat Ftilde F =
      Fhat - ∑ i : ι, Ftilde i * (F i)⁻¹ * (Ftilde i)ᵀ :=
  rfl

/-- Entrywise evaluation of `fixedEffectsSchur`. -/
@[simp, grind =]
lemma fixedEffectsSchur_apply {ι κ : Type*} [Fintype ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (r s : κ) :
    fixedEffectsSchur Fhat Ftilde F r s =
      Fhat r s - ∑ i : ι, (Ftilde i * (F i)⁻¹ * (Ftilde i)ᵀ) r s := by
  simp [fixedEffectsSchur_def, Matrix.sum_apply]

/-- Cluster-specific random-effects posterior curvature matrix
`(F i)⁻¹ + (F i)⁻¹ * (Ftilde i)ᵀ * S⁻¹ * Ftilde i * (F i)⁻¹` in `Matrix (τ i) (τ i) ℝ`, where
`S = fixedEffectsSchur Fhat Ftilde F`. -/
@[expose] noncomputable def posteriorCurvature {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {τ : ι → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (i : ι) :
    Matrix (τ i) (τ i) ℝ :=
  (F i)⁻¹ + (F i)⁻¹ * (Ftilde i)ᵀ * (fixedEffectsSchur Fhat Ftilde F)⁻¹ * Ftilde i * (F i)⁻¹

/-- Definitional expansion of `posteriorCurvature`. -/
lemma posteriorCurvature_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {τ : ι → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (i : ι) :
    posteriorCurvature Fhat Ftilde F i =
      (F i)⁻¹ +
        (F i)⁻¹ * (Ftilde i)ᵀ * (fixedEffectsSchur Fhat Ftilde F)⁻¹ * Ftilde i * (F i)⁻¹ :=
  rfl

/-- Entrywise evaluation of `posteriorCurvature`. -/
lemma posteriorCurvature_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {τ : ι → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (F : ∀ i, Matrix (τ i) (τ i) ℝ) (i : ι) (a b : τ i) :
    posteriorCurvature Fhat Ftilde F i a b =
      ((F i)⁻¹ +
        (F i)⁻¹ * (Ftilde i)ᵀ * (fixedEffectsSchur Fhat Ftilde F)⁻¹ * Ftilde i * (F i)⁻¹) a b :=
  rfl

/-- Scalar random-intercept specialization of the fixed-effects Schur complement:
`Fhat - ∑ i, (F i)⁻¹ • Matrix.vecMulVec (Ftilde i) (Ftilde i)`. -/
@[expose] noncomputable def scalarSchurComplement {ι κ : Type*} [Fintype ι]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) (F : ι → ℝ) :
    Matrix κ κ ℝ :=
  Fhat - ∑ i : ι, (F i)⁻¹ • Matrix.vecMulVec (Ftilde i) (Ftilde i)

/-- Definitional expansion of `scalarSchurComplement`. -/
lemma scalarSchurComplement_def {ι κ : Type*} [Fintype ι]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) (F : ι → ℝ) :
    scalarSchurComplement Fhat Ftilde F =
      Fhat - ∑ i : ι, (F i)⁻¹ • Matrix.vecMulVec (Ftilde i) (Ftilde i) :=
  rfl

/-- Entrywise evaluation of `scalarSchurComplement`. -/
@[simp, grind =]
lemma scalarSchurComplement_apply {ι κ : Type*} [Fintype ι]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) (F : ι → ℝ) (r s : κ) :
    scalarSchurComplement Fhat Ftilde F r s =
      Fhat r s - ∑ i : ι, (F i)⁻¹ * (Ftilde i r * Ftilde i s) := by
  simp [scalarSchurComplement_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Scalar random-intercept specialization of the cluster posterior curvature
`(F i)⁻¹ + (F i)⁻¹ ^ 2 * dotProduct (Ftilde i) (S⁻¹ *ᵥ Ftilde i)`, where
`S = scalarSchurComplement Fhat Ftilde F`. -/
@[expose] noncomputable def scalarPosteriorCurvature {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) (F : ι → ℝ) (i : ι) :
    ℝ :=
  (F i)⁻¹ +
    (F i)⁻¹ ^ 2 * dotProduct (Ftilde i) ((scalarSchurComplement Fhat Ftilde F)⁻¹ *ᵥ Ftilde i)

/-- Definitional expansion of `scalarPosteriorCurvature`. -/
lemma scalarPosteriorCurvature_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) (F : ι → ℝ) (i : ι) :
    scalarPosteriorCurvature Fhat Ftilde F i =
      (F i)⁻¹ +
        (F i)⁻¹ ^ 2 *
          dotProduct (Ftilde i) ((scalarSchurComplement Fhat Ftilde F)⁻¹ *ᵥ Ftilde i) :=
  rfl

/-- Empirical-Bayes / Laplace-EM scalar random-intercept variance-component update
`(1 / n) * ∑ i, (scalarPosteriorCurvature Fhat Ftilde F i + b i * b i)` across `n` clusters. -/
@[expose] noncomputable def scalarVarianceUpdate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (Fhat : Matrix κ κ ℝ) (Ftilde : Fin n → (κ → ℝ)) (F b : Fin n → ℝ) :
    ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (scalarPosteriorCurvature Fhat Ftilde F i + b i * b i)

/-- Definitional expansion of `scalarVarianceUpdate`. -/
lemma scalarVarianceUpdate_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (Fhat : Matrix κ κ ℝ) (Ftilde : Fin n → (κ → ℝ)) (F b : Fin n → ℝ) :
    scalarVarianceUpdate n Fhat Ftilde F b =
      (1 / (n : ℝ)) * ∑ i : Fin n, (scalarPosteriorCurvature Fhat Ftilde F i + b i * b i) :=
  rfl

private lemma inv_diagonal_finOne (c : ℝ) :
    (Matrix.diagonal (fun _ : Fin 1 ↦ c))⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ c⁻¹) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a
    fin_cases b
    simp [hc]

/-- Under `τ _ := Fin 1`, `fixedEffectsSchur` with `Matrix.replicateCol (Fin 1) (Ftilde j)` and
`Matrix.diagonal (fun _ : Fin 1 ↦ F j)` agrees identically with `scalarSchurComplement`. -/
theorem fixedEffectsSchur_finOne_eq {ι κ : Type*} [Fintype ι]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) (F : ι → ℝ) :
    fixedEffectsSchur Fhat
      (fun j ↦ Matrix.replicateCol (Fin 1) (Ftilde j))
      (fun j ↦ Matrix.diagonal (fun _ : Fin 1 ↦ F j)) =
      scalarSchurComplement Fhat Ftilde F := by
  ext r s
  simp only [fixedEffectsSchur_apply, scalarSchurComplement_apply, inv_diagonal_finOne,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.replicateCol_apply, Matrix.diagonal_apply_eq,
    Matrix.transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Bridge theorem linking the `Fin 1` matrix posterior curvature `posteriorCurvature ... i 0 0`
to the scalar random-intercept formula `scalarPosteriorCurvature`. -/
theorem scalarPosteriorCurvature_eq_posteriorCurvature
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) (F : ι → ℝ) (i : ι) :
    posteriorCurvature Fhat
      (fun j ↦ Matrix.replicateCol (Fin 1) (Ftilde j))
      (fun j ↦ Matrix.diagonal (fun _ : Fin 1 ↦ F j)) i 0 0 =
      scalarPosteriorCurvature Fhat Ftilde F i := by
  rw [posteriorCurvature_def, fixedEffectsSchur_finOne_eq]
  simp only [Matrix.add_apply, inv_diagonal_finOne, Matrix.diagonal_apply_eq,
    scalarPosteriorCurvature_def]
  congr 1
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq,
    Matrix.transpose_apply, Matrix.replicateCol_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

end MixedModelSystemDefs

/-! ### 2. Schur-Complement Posterior Curvature Inversion -/

section SchurInverse

private lemma crossInfoMatrix_mul_blockDiagonal'_apply
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (Ftilde : ∀ i, Matrix κ (τ i) ℝ) (G : ∀ i, Matrix (τ i) (τ i) ℝ)
    (r : κ) (i : ι) (b : τ i) :
    (crossInfoMatrix Ftilde * Matrix.blockDiagonal' G) r ⟨i, b⟩ = (Ftilde i * G i) r b := by
  simp only [Matrix.mul_apply, Fintype.sum_sigma, crossInfoMatrix_apply]
  rw [Fintype.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro j hji
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne G a b hji, mul_zero]

private lemma blockDiagonal'_mul_crossInfoMatrix_transpose_apply
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (G : ∀ i, Matrix (τ i) (τ i) ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    (i : ι) (a : τ i) (r : κ) :
    (Matrix.blockDiagonal' G * (crossInfoMatrix Ftilde)ᵀ) ⟨i, a⟩ r = (G i * (Ftilde i)ᵀ) a r := by
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.transpose_apply, crossInfoMatrix_apply]
  rw [Fintype.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro j hji
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne G a b hji.symm, zero_mul]

/-- Schur-complement reduction of `fullMixedPseudoFisher`: eliminating the block-diagonal
random-effects block yields `fixedEffectsSchur Fhat Ftilde F`. -/
theorem schurComplement_fullMixedPseudoFisher
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    {F : ∀ i, Matrix (τ i) (τ i) ℝ} (hF : ∀ i, IsUnit (F i)) :
    Fhat - crossInfoMatrix Ftilde * (Matrix.blockDiagonal' F)⁻¹ * (crossInfoMatrix Ftilde)ᵀ =
      fixedEffectsSchur Fhat Ftilde F := by
  have hFdet : ∀ i, IsUnit (F i).det := fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hF i)
  rw [Matrix.blockDiagonal'_inv hFdet, fixedEffectsSchur_def]
  congr 1
  ext r s
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp_rw [crossInfoMatrix_mul_blockDiagonal'_apply, Matrix.transpose_apply,
    crossInfoMatrix_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Main Schur-complement posterior curvature theorem: whenever every cluster block `F i` and the
fixed-effects Schur complement `fixedEffectsSchur Fhat Ftilde F` are invertible,
`fullMixedPseudoFisher Fhat Ftilde F` is invertible and the `(Sum.inr ⟨i, a⟩, Sum.inr ⟨i, b⟩)`
entry of its inverse equals `posteriorCurvature Fhat Ftilde F i a b`. -/
theorem posteriorCurvature_eq_inv_block
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {τ : ι → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    {F : ∀ i, Matrix (τ i) (τ i) ℝ}
    (hF : ∀ i, IsUnit (F i)) (hS : IsUnit (fixedEffectsSchur Fhat Ftilde F)) :
    IsUnit (fullMixedPseudoFisher Fhat Ftilde F) ∧
      ∀ (i : ι) (a b : τ i),
        (fullMixedPseudoFisher Fhat Ftilde F)⁻¹ (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i, b⟩) =
          posteriorCurvature Fhat Ftilde F i a b := by
  let D : Matrix (Σ i, τ i) (Σ i, τ i) ℝ := Matrix.blockDiagonal' F
  let B : Matrix κ (Σ i, τ i) ℝ := crossInfoMatrix Ftilde
  have hFdet : ∀ i, IsUnit (F i).det := fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hF i)
  have hD_unit : IsUnit D :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_blockDiagonal' hFdet)
  let _ : Invertible D := hD_unit.invertible
  have hSchur_eq : Fhat - B * ⅟D * Bᵀ = fixedEffectsSchur Fhat Ftilde F := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact schurComplement_fullMixedPseudoFisher Fhat Ftilde hF
  have hS_inv : IsUnit (Fhat - B * ⅟D * Bᵀ) := hSchur_eq ▸ hS
  let _ : Invertible (Fhat - B * ⅟D * Bᵀ) := hS_inv.invertible
  let _ : Invertible (Matrix.fromBlocks Fhat B Bᵀ D) :=
    Matrix.fromBlocks₂₂Invertible Fhat B Bᵀ D
  refine ⟨?_, fun i a b ↦ ?_⟩
  · rw [fullMixedPseudoFisher_def]
    exact isUnit_of_invertible (Matrix.fromBlocks Fhat B Bᵀ D)
  · rw [fullMixedPseudoFisher_def, ← Matrix.invOf_eq_nonsing_inv,
      Matrix.invOf_fromBlocks₂₂_eq Fhat B Bᵀ D, Matrix.fromBlocks_apply₂₂]
    have hD_inv : ⅟D = Matrix.blockDiagonal' (fun j ↦ (F j)⁻¹) := by
      rw [Matrix.invOf_eq_nonsing_inv]
      exact Matrix.blockDiagonal'_inv hFdet
    have hSchur_inv : ⅟(Fhat - B * ⅟D * Bᵀ) = (fixedEffectsSchur Fhat Ftilde F)⁻¹ := by
      rw [Matrix.invOf_eq_nonsing_inv, hSchur_eq]
    rw [hSchur_inv, hD_inv]
    simp only [Matrix.add_apply, Matrix.blockDiagonal'_apply_eq, posteriorCurvature_apply]
    congr 1
    set G : ∀ j, Matrix (τ j) (τ j) ℝ := fun j ↦ (F j)⁻¹
    set Sinv : Matrix κ κ ℝ := (fixedEffectsSchur Fhat Ftilde F)⁻¹
    have hL : ∀ r : κ, (Matrix.blockDiagonal' G * Bᵀ) ⟨i, a⟩ r = (G i * (Ftilde i)ᵀ) a r :=
      fun r ↦ blockDiagonal'_mul_crossInfoMatrix_transpose_apply G Ftilde i a r
    have hR : ∀ s : κ, (B * Matrix.blockDiagonal' G) s ⟨i, b⟩ = (Ftilde i * G i) s b :=
      fun s ↦ crossInfoMatrix_mul_blockDiagonal'_apply Ftilde G s i b
    calc
      (Matrix.blockDiagonal' G * Bᵀ * Sinv * B * Matrix.blockDiagonal' G) ⟨i, a⟩ ⟨i, b⟩
          = ((Matrix.blockDiagonal' G * Bᵀ * Sinv) * (B * Matrix.blockDiagonal' G))
              ⟨i, a⟩ ⟨i, b⟩ := by
              rw [Matrix.mul_assoc]
      _ = ∑ s : κ, (∑ r : κ, (Matrix.blockDiagonal' G * Bᵀ) ⟨i, a⟩ r * Sinv r s) *
            (B * Matrix.blockDiagonal' G) s ⟨i, b⟩ := by
              simp only [Matrix.mul_apply]
      _ = ∑ s : κ, (∑ r : κ, (G i * (Ftilde i)ᵀ) a r * Sinv r s) * (Ftilde i * G i) s b := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [hR s]
              congr 1
              exact Finset.sum_congr rfl fun r _ ↦ by rw [hL r]
      _ = (G i * (Ftilde i)ᵀ * Sinv * (Ftilde i * G i)) a b := by
              simp only [Matrix.mul_apply]
      _ = (G i * (Ftilde i)ᵀ * Sinv * Ftilde i * G i) a b := by
              simp only [Matrix.mul_assoc]

end SchurInverse

/-! ### 3. Positive Definiteness and Variance-Component Update Positivity -/

section PosDefAndVariancePositivity

/-- Every cluster posterior curvature matrix `posteriorCurvature Fhat Ftilde F i` is positive
definite whenever all cluster blocks `F j` and the fixed-effects Schur complement
`fixedEffectsSchur Fhat Ftilde F` are positive definite. -/
theorem posteriorCurvature_posDef
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {τ : ι → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    {F : ∀ i, Matrix (τ i) (τ i) ℝ}
    (hF : ∀ i, (F i).PosDef) (hS : (fixedEffectsSchur Fhat Ftilde F).PosDef) (i : ι) :
    (posteriorCurvature Fhat Ftilde F i).PosDef := by
  have hFi_inv : (F i)⁻¹.PosDef := (hF i).inv
  have hS_inv : (fixedEffectsSchur Fhat Ftilde F)⁻¹.PosSemidef := hS.inv.posSemidef
  let B : Matrix κ (τ i) ℝ := Ftilde i * (F i)⁻¹
  have hB_conj : Bᴴ = (F i)⁻¹ * (Ftilde i)ᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [B, Matrix.transpose_mul]
    rw [Matrix.isHermitian_iff_isSymm.mp hFi_inv.isHermitian]
  have hquad_eq :
      (F i)⁻¹ * (Ftilde i)ᵀ * (fixedEffectsSchur Fhat Ftilde F)⁻¹ * Ftilde i * (F i)⁻¹ =
        Bᴴ * (fixedEffectsSchur Fhat Ftilde F)⁻¹ * B := by
    rw [hB_conj]
    simp only [B, Matrix.mul_assoc]
  rw [posteriorCurvature_def, hquad_eq]
  exact hFi_inv.add_posSemidef (hS_inv.conjTranspose_mul_mul_same B)

/-- The full `2 × 2` block mixed-model pseudo-Fisher matrix
`fullMixedPseudoFisher Fhat Ftilde F` is positive definite whenever all cluster blocks `F i` and
the fixed-effects Schur complement `fixedEffectsSchur Fhat Ftilde F` are positive definite. -/
theorem fullMixedPseudoFisher_posDef
    {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    {τ : ι → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    {F : ∀ i, Matrix (τ i) (τ i) ℝ}
    (hF : ∀ i, (F i).PosDef) (hS : (fixedEffectsSchur Fhat Ftilde F).PosDef) :
    (fullMixedPseudoFisher Fhat Ftilde F).PosDef := by
  classical
  have := Fintype.ofFinite κ
  let D : Matrix (Σ i, τ i) (Σ i, τ i) ℝ := Matrix.blockDiagonal' F
  let B : Matrix κ (Σ i, τ i) ℝ := crossInfoMatrix Ftilde
  have hD : D.PosDef := (Matrix.posDef_blockDiagonal'_iff_posDef F).mpr hF
  have hF_unit : ∀ i, IsUnit (F i) := fun i ↦ (hF i).isUnit
  let _ : Invertible D := hD.isUnit.invertible
  have hB_conj : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
  have hSchur : Fhat - B * D⁻¹ * Bᵀ = fixedEffectsSchur Fhat Ftilde F :=
    schurComplement_fullMixedPseudoFisher Fhat Ftilde hF_unit
  have hHerm : (fullMixedPseudoFisher Fhat Ftilde F).IsHermitian := by
    rw [fullMixedPseudoFisher_def, ← hB_conj]
    refine (Matrix.IsHermitian.fromBlocks₂₂ Fhat B hD.isHermitian).mpr ?_
    rw [hB_conj, hSchur]
    exact hS.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
  let x : κ → ℝ := z ∘ Sum.inl
  let y : (Σ i, τ i) → ℝ := z ∘ Sum.inr
  have hz_eq : Sum.elim x y = z := by
    ext (r | p) <;> rfl
  have hquad := Matrix.schur_complement_eq₂₂ Fhat B x y hD.isHermitian
  rw [hB_conj, ← fullMixedPseudoFisher_def, hz_eq, hSchur] at hquad
  simp only [star_trivial] at hquad
  rw [star_trivial, Matrix.dotProduct_mulVec, hquad]
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := fun hy ↦ hz (by rw [← hz_eq, hx0, hy]; ext (r | p) <;> rfl)
    have h1 : 0 < ((D⁻¹ * Bᵀ) *ᵥ x + y) ᵥ* D ⬝ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y) := by
      rw [hx0, Matrix.mulVec_zero, zero_add, ← Matrix.dotProduct_mulVec]
      simpa using hD.dotProduct_mulVec_pos hy0
    have h2 : x ᵥ* fixedEffectsSchur Fhat Ftilde F ⬝ᵥ x = 0 := by
      simp [hx0]
    linarith
  · have h1 : 0 ≤ ((D⁻¹ * Bᵀ) *ᵥ x + y) ᵥ* D ⬝ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y) := by
      rw [← Matrix.dotProduct_mulVec]
      have hnonneg := hD.posSemidef.dotProduct_mulVec_nonneg ((D⁻¹ * Bᵀ) *ᵥ x + y)
      rwa [star_trivial] at hnonneg
    have h2 : 0 < x ᵥ* fixedEffectsSchur Fhat Ftilde F ⬝ᵥ x := by
      rw [← Matrix.dotProduct_mulVec]
      have hpos := hS.dotProduct_mulVec_pos hx0
      rwa [star_trivial] at hpos
    linarith

/-- Strict positivity of the scalar random-intercept posterior curvature
`scalarPosteriorCurvature Fhat Ftilde F i` when all cluster scalar precisions `F j` are positive
and `scalarSchurComplement Fhat Ftilde F` is positive definite. -/
theorem scalarPosteriorCurvature_pos
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Fhat : Matrix κ κ ℝ) (Ftilde : ι → (κ → ℝ)) {F : ι → ℝ}
    (hF : ∀ j, 0 < F j) (hS : (scalarSchurComplement Fhat Ftilde F).PosDef) (i : ι) :
    0 < scalarPosteriorCurvature Fhat Ftilde F i := by
  rw [scalarPosteriorCurvature_def]
  have h1 : 0 < (F i)⁻¹ := inv_pos.mpr (hF i)
  have h2 :
      0 ≤ dotProduct (Ftilde i) ((scalarSchurComplement Fhat Ftilde F)⁻¹ *ᵥ Ftilde i) := by
    simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg (Ftilde i)
  positivity

/-- Strict positivity of the empirical-Bayes scalar random-intercept variance-component update
`scalarVarianceUpdate n Fhat Ftilde F b` when `0 < n`, `∀ i, 0 < F i`, and
`scalarSchurComplement Fhat Ftilde F` is positive definite. -/
theorem scalarVarianceUpdate_pos
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (hn : 0 < n) (Fhat : Matrix κ κ ℝ) (Ftilde : Fin n → (κ → ℝ))
    {F : Fin n → ℝ} (b : Fin n → ℝ)
    (hF : ∀ i, 0 < F i) (hS : (scalarSchurComplement Fhat Ftilde F).PosDef) :
    0 < scalarVarianceUpdate n Fhat Ftilde F b := by
  rw [scalarVarianceUpdate_def]
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : 0 < ∑ i : Fin n, (scalarPosteriorCurvature Fhat Ftilde F i + b i * b i) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) hnonempty
    have hc : 0 < scalarPosteriorCurvature Fhat Ftilde F i :=
      scalarPosteriorCurvature_pos Fhat Ftilde hF hS i
    have hb : 0 ≤ b i * b i := mul_self_nonneg (b i)
    linarith
  positivity

end PosDefAndVariancePositivity

/-! ### 4. Nontrivial Examples and Boundary Degeneracy -/

section Examples

/-- If some nonempty cluster `i₀` has zero random-effects block `F i₀ = 0`, then
`Matrix.blockDiagonal' F` is not invertible. -/
theorem not_isUnit_blockDiagonal'_of_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ι → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
    {F : ∀ i, Matrix (τ i) (τ i) ℝ} (i₀ : ι) (a₀ : τ i₀) (hF₀ : F i₀ = 0) :
    ¬ IsUnit (Matrix.blockDiagonal' F) := by
  intro hU
  have hdet : IsUnit (Matrix.blockDiagonal' F).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [Matrix.det_blockDiagonal'] at hdet
  have : Nonempty (τ i₀) := ⟨a₀⟩
  have hdet0 : (F i₀).det = 0 := by simp [hF₀]
  have hprod0 : (∏ i : ι, (F i).det) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) hdet0
  rw [hprod0] at hdet
  exact not_isUnit_zero hdet

/-- If some nonempty cluster `i₀` has zero random-effects block `F i₀ = 0` (corresponding to zero
random-effect variance), then `fullMixedPseudoFisher Fhat Ftilde F` is not positive definite. -/
theorem not_posDef_fullMixedPseudoFisher_of_eq_zero
    {ι κ : Type*} [DecidableEq ι] {τ : ι → Type*}
    (Fhat : Matrix κ κ ℝ) (Ftilde : ∀ i, Matrix κ (τ i) ℝ)
    {F : ∀ i, Matrix (τ i) (τ i) ℝ} (i₀ : ι) (a₀ : τ i₀) (hF₀ : F i₀ = 0) :
    ¬ (fullMixedPseudoFisher Fhat Ftilde F).PosDef := by
  intro hPD
  have hdiag :
      0 < fullMixedPseudoFisher Fhat Ftilde F (Sum.inr ⟨i₀, a₀⟩) (Sum.inr ⟨i₀, a₀⟩) :=
    hPD.diag_pos
  simp [Matrix.blockDiagonal'_apply_eq, hF₀] at hdiag

-- Concrete `n = 2` strata, `p = 2` fixed-effects positive-definite example with coupled
-- cross-information vectors `![1, 1]` and `![1, -1]`, verifying `posteriorCurvature_eq_inv_block`,
-- `fullMixedPseudoFisher_posDef`, `scalarPosteriorCurvature = 5 / 8`, and
-- `0 < scalarVarianceUpdate = 13 / 8`.
example :
    let Fhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 5]
    let FtildeVec : Fin 2 → (Fin 2 → ℝ) := ![![1, 1], ![1, -1]]
    let FVec : Fin 2 → ℝ := ![2, 2]
    let bVec : Fin 2 → ℝ := ![1, -1]
    let Ftilde : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ :=
      fun i ↦ Matrix.replicateCol (Fin 1) (FtildeVec i)
    let F : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ :=
      fun i ↦ Matrix.diagonal (fun _ : Fin 1 ↦ FVec i)
    IsUnit (fullMixedPseudoFisher Fhat Ftilde F) ∧
      (∀ (i : Fin 2) (a b : Fin 1),
        (fullMixedPseudoFisher Fhat Ftilde F)⁻¹ (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i, b⟩) =
          posteriorCurvature Fhat Ftilde F i a b) ∧
      (∀ i : Fin 2, posteriorCurvature Fhat Ftilde F i 0 0 = 5 / 8) ∧
      (fullMixedPseudoFisher Fhat Ftilde F).PosDef ∧
      scalarVarianceUpdate 2 Fhat FtildeVec FVec bVec = 13 / 8 ∧
      0 < scalarVarianceUpdate 2 Fhat FtildeVec FVec bVec := by
  intro Fhat FtildeVec FVec bVec Ftilde F
  have hFVec_pos : ∀ i : Fin 2, 0 < FVec i := fun i ↦ by
    fin_cases i <;> norm_num [FVec]
  have hF_posDef : ∀ i : Fin 2, (F i).PosDef := fun i ↦
    Matrix.PosDef.diagonal (fun _ ↦ hFVec_pos i)
  have hF_unit : ∀ i : Fin 2, IsUnit (F i) := fun i ↦ (hF_posDef i).isUnit
  have hS_scalar_eq : scalarSchurComplement Fhat FtildeVec FVec = Matrix.diagonal ![4, 4] := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [scalarSchurComplement_apply, Fin.sum_univ_two, Fhat, FtildeVec, FVec] <;>
      norm_num
  have hS_mat_eq : fixedEffectsSchur Fhat Ftilde F = Matrix.diagonal ![4, 4] := by
    rw [fixedEffectsSchur_finOne_eq, hS_scalar_eq]
  have hS_scalar_posDef : (scalarSchurComplement Fhat FtildeVec FVec).PosDef := by
    rw [hS_scalar_eq]
    exact Matrix.PosDef.diagonal (fun r ↦ by fin_cases r <;> norm_num)
  have hS_mat_posDef : (fixedEffectsSchur Fhat Ftilde F).PosDef := by
    rw [hS_mat_eq]
    exact Matrix.PosDef.diagonal (fun r ↦ by fin_cases r <;> norm_num)
  obtain ⟨hFull_unit, hFull_inv⟩ :=
    posteriorCurvature_eq_inv_block Fhat Ftilde hF_unit hS_mat_posDef.isUnit
  have hFull_posDef : (fullMixedPseudoFisher Fhat Ftilde F).PosDef :=
    fullMixedPseudoFisher_posDef Fhat Ftilde hF_posDef hS_mat_posDef
  have hS_inv : (Matrix.diagonal ![4, 4] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.diagonal ![(1 / 4 : ℝ), 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext r s
    fin_cases r <;> fin_cases s <;> simp
  have hcurv_scalar : ∀ i : Fin 2, scalarPosteriorCurvature Fhat FtildeVec FVec i = 5 / 8 := by
    intro i
    rw [scalarPosteriorCurvature_def, hS_scalar_eq, hS_inv]
    fin_cases i <;>
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, FtildeVec, FVec] <;>
      norm_num
  have hcurv_mat : ∀ i : Fin 2, posteriorCurvature Fhat Ftilde F i 0 0 = 5 / 8 := fun i ↦ by
    rw [scalarPosteriorCurvature_eq_posteriorCurvature, hcurv_scalar i]
  have hvar_eq : scalarVarianceUpdate 2 Fhat FtildeVec FVec bVec = 13 / 8 := by
    rw [scalarVarianceUpdate_def, Fin.sum_univ_two, hcurv_scalar 0, hcurv_scalar 1]
    simp [bVec]
    norm_num
  have hvar_pos : 0 < scalarVarianceUpdate 2 Fhat FtildeVec FVec bVec :=
    scalarVarianceUpdate_pos 2 (by norm_num) Fhat FtildeVec bVec hFVec_pos hS_scalar_posDef
  exact ⟨hFull_unit, hFull_inv, hcurv_mat, hFull_posDef, hvar_eq, hvar_pos⟩

-- Boundary degenerate example (`F 0 = 0` in stratum `0` while stratum `1` remains positive):
-- `Matrix.blockDiagonal' F` is non-invertible and `fullMixedPseudoFisher Fhat Ftilde F` fails
-- positive definiteness.
example :
    let Fhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 5]
    let Ftilde : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ :=
      ![Matrix.replicateCol (Fin 1) ![1, 1], Matrix.replicateCol (Fin 1) ![1, -1]]
    let F : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := ![0, 1]
    F 0 = 0 ∧
      ¬ IsUnit (Matrix.blockDiagonal' F) ∧
      ¬ (fullMixedPseudoFisher Fhat Ftilde F).PosDef := by
  intro Fhat Ftilde F
  have hF0 : F 0 = 0 := rfl
  exact ⟨hF0,
    not_isUnit_blockDiagonal'_of_eq_zero 0 (0 : Fin 1) hF0,
    not_posDef_fullMixedPseudoFisher_of_eq_zero Fhat Ftilde 0 (0 : Fin 1) hF0⟩

end Examples

end PaperLib.Statistics.GeneralizedLinear
