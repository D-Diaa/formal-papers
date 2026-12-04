/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.OrthogonalProjection
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# First and Diagonal Second Moments of Gaussian Orthogonal Projections

Measurability, integrability, first moments, `M = 1` second moments, and diagonal squared moments
for the orthogonal projection complement `Matrix.orthProjCompl Z` under centered complex
matrix-normal proper Gaussian laws `ProbabilityTheory.complexGaussianMatrix M K 0 Sigma` with
`K ≤ M` and `Sigma.PosDef`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.measurable_orthProjCompl`, `ProbabilityTheory.measurable_mul_quadForm`,
  `ProbabilityTheory.integral_comp_orthProjCompl_eq_std`,
  `ProbabilityTheory.integral_left_unitary_orthProjCompl`,
  `ProbabilityTheory.integrable_mul_orthProjCompl_apply_std`,
  `ProbabilityTheory.integral_orthProjCompl_std`,
  `ProbabilityTheory.integral_sq_orthProjCompl_zero_zero`
* `ProbabilityTheory.integrable_orthProjCompl_complexGaussianMatrix`,
  `ProbabilityTheory.integral_orthProjCompl_complexGaussianMatrix`,
  `ProbabilityTheory.integral_quadForm_orthProjCompl_complexGaussianMatrix`,
  `ProbabilityTheory.integrable_mul_quadForm_orthProjCompl_complexGaussianMatrix`,
  `ProbabilityTheory.integral_mul_quadForm_orthProjCompl_complexGaussianMatrix_one`
-/

public section

open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder

namespace ProbabilityTheory

open MeasureTheory TauCeti TauCeti.Probability
open scoped Matrix.Norms.L2Operator

section Helpers

/-- `Matrix.orthProjCompl` is measurable on complex matrices. -/
@[fun_prop]
theorem measurable_orthProjCompl {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    Measurable (Matrix.orthProjCompl : Matrix m n ℂ → Matrix m m ℂ) := by
  have h : (Matrix.orthProjCompl : Matrix m n ℂ → Matrix m m ℂ) =
      fun Z ↦ 1 - Z * (Zᴴ * Z)⁻¹ * Zᴴ :=
    funext Matrix.orthProjCompl_def
  rw [h]
  have hct : Measurable (fun Z : Matrix m n ℂ ↦ Zᴴ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hgram : Measurable (fun Z : Matrix m n ℂ ↦ Zᴴ * Z) :=
    TauCeti.measurable_matrix_mul.comp (hct.prodMk measurable_id)
  have hleft : Measurable (fun Z : Matrix m n ℂ ↦ Z * (Zᴴ * Z)⁻¹) :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hgram.inv)
  exact measurable_const.sub (TauCeti.measurable_matrix_mul.comp (hleft.prodMk hct))

private lemma matrix_eq_sum_single {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (A : Matrix a b ℂ) :
    A = ∑ i : a, ∑ j : b, (A i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq']

private lemma integrable_matrix_of_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N : ℕ} (F : Ω → Matrix (Fin M) (Fin N) ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) : Integrable F μ := by
  have hdec : F = fun ω ↦ ∑ i : Fin M, ∑ j : Fin N, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _

private lemma integral_matrix_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M N : ℕ}
    (F : Ω → Matrix (Fin M) (Fin N) ℂ) (A : Matrix (Fin M) (Fin N) ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ)
    (hA : ∀ i j, ∫ ω, F ω i j ∂μ = A i j) :
    ∫ ω, F ω ∂μ = A := by
  have hdec : F = fun ω ↦ ∑ i : Fin M, ∑ j : Fin N, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  have hsum :
      (∑ i : Fin M, ∫ ω, ∑ j : Fin N, (F ω i j) • Matrix.single i j (1 : ℂ) ∂μ) =
        ∑ i : Fin M, ∑ j : Fin N, (A i j) • Matrix.single i j (1 : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, hA i j]
  exact hsum.trans (matrix_eq_sum_single A).symm

private lemma map_mul_sqrt_stdComplexGaussianMatrix (M K : ℕ)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosDef) :
    (stdComplexGaussianMatrix M K).map (fun Z ↦ Z * CFC.sqrt Sigma) =
      complexGaussianMatrix M K 0 Sigma ∧ IsUnit (CFC.sqrt Sigma).det := by
  let R := CFC.sqrt Sigma
  have hR_herm : Rᴴ = R :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sigma)).isHermitian.eq
  have hR_sq : R * R = Sigma :=
    CFC.sqrt_mul_sqrt_self Sigma (Matrix.nonneg_iff_posSemidef.mpr hSigma.posSemidef)
  have hmap : (stdComplexGaussianMatrix M K).map (fun Z ↦ Z * R) =
      complexGaussianMatrix M K 0 Sigma := by
    have h := map_mul_right_complexGaussianMatrix M K K 0 Matrix.PosDef.one.posSemidef R
    rw [Matrix.zero_mul, Matrix.mul_one, hR_herm, hR_sq] at h; exact h
  have hdet : IsUnit R.det := by
    have hunit : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit
    rw [← hR_sq, Matrix.det_mul] at hunit
    exact isUnit_of_mul_isUnit_right hunit
  exact ⟨hmap, hdet⟩

private lemma measurable_mul_right (M K : ℕ) (R : Matrix (Fin K) (Fin K) ℂ) :
    Measurable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ Z * R) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.mul_const _

private lemma integrable_comp_orthProjCompl_complexGaussianMatrix_iff {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {M K : ℕ} {Sigma : Matrix (Fin K) (Fin K) ℂ}
    (hSigma : Sigma.PosDef) {F : Matrix (Fin M) (Fin M) ℂ → E} (hF : Measurable F) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ F (Matrix.orthProjCompl Z))
        (complexGaussianMatrix M K 0 Sigma) ↔
      Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ F (Matrix.orthProjCompl Z))
        (stdComplexGaussianMatrix M K) := by
  obtain ⟨hmap, hdet⟩ := map_mul_sqrt_stdComplexGaussianMatrix M K hSigma
  have hmeasR := measurable_mul_right M K (CFC.sqrt Sigma)
  rw [← hmap]
  change Integrable (F ∘ Matrix.orthProjCompl) _ ↔ _
  rw [integrable_map_measure (hF.comp measurable_orthProjCompl).aestronglyMeasurable
    hmeasR.aemeasurable]
  simp [Function.comp_def, Matrix.orthProjCompl_mul_right_of_isUnit _ hdet]

/-- Reduction of any measurable function of `Matrix.orthProjCompl Z` under
`complexGaussianMatrix M K 0 Sigma` (with `Sigma.PosDef`) to `stdComplexGaussianMatrix M K`. -/
theorem integral_comp_orthProjCompl_eq_std {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {M K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosDef)
    {F : Matrix (Fin M) (Fin M) ℂ → E} (hF : Measurable F) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ, F (Matrix.orthProjCompl Z)
        ∂complexGaussianMatrix M K 0 Sigma =
      ∫ Z : Matrix (Fin M) (Fin K) ℂ, F (Matrix.orthProjCompl Z)
        ∂stdComplexGaussianMatrix M K := by
  obtain ⟨hmap, hdet⟩ := map_mul_sqrt_stdComplexGaussianMatrix M K hSigma
  have hmeasR := measurable_mul_right M K (CFC.sqrt Sigma)
  have hm := integral_map hmeasR.aemeasurable
    (hF.comp measurable_orthProjCompl).aestronglyMeasurable (μ := stdComplexGaussianMatrix M K)
  rw [hmap] at hm
  refine hm.trans (integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_))
  simp [Matrix.orthProjCompl_mul_right_of_isUnit Z hdet]

/-- Left unitary invariance of expectations of measurable functions of `Matrix.orthProjCompl Z`
under `stdComplexGaussianMatrix M K`. -/
theorem integral_left_unitary_orthProjCompl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {M K : ℕ}
    {F : Matrix (Fin M) (Fin M) ℂ → E} (hF : Measurable F)
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : U * Uᴴ = 1) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ, F (U * Matrix.orthProjCompl Z * Uᴴ)
        ∂stdComplexGaussianMatrix M K =
      ∫ Z : Matrix (Fin M) (Fin K) ℂ, F (Matrix.orthProjCompl Z)
        ∂stdComplexGaussianMatrix M K := by
  have hmeasU : Measurable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ U * Z) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦
        measurable_const.mul Matrix.measurable_apply
  have hm := integral_map hmeasU.aemeasurable
    (hF.comp measurable_orthProjCompl).aestronglyMeasurable (μ := stdComplexGaussianMatrix M K)
  rw [map_mul_left_stdComplexGaussianMatrix M K hU] at hm
  refine (integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_)).trans hm.symm
  simp [Matrix.orthProjCompl_mul_left_unitary Z hU]

private lemma integrable_orthProjCompl_apply_std {M K : ℕ} (hKM : K ≤ M) (i j : Fin M) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ Matrix.orthProjCompl Z i j)
      (stdComplexGaussianMatrix M K) := by
  refine Integrable.of_bound
    (Matrix.measurable_apply.comp measurable_orthProjCompl).aestronglyMeasurable 1 ?_
  filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM] with Z hZ
  exact Matrix.norm_orthProjCompl_apply_le_one hZ i j

end Helpers

/-- Under `complexGaussianMatrix M K 0 Sigma` with `K ≤ M` and `Sigma.PosDef`,
`Matrix.orthProjCompl` is Bochner integrable. -/
theorem integrable_orthProjCompl_complexGaussianMatrix {M K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hKM : K ≤ M) (hSigma : Sigma.PosDef) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ Matrix.orthProjCompl Z)
      (complexGaussianMatrix M K 0 Sigma) :=
  (integrable_comp_orthProjCompl_complexGaussianMatrix_iff hSigma measurable_id).mpr
    (integrable_matrix_of_apply _ (integrable_orthProjCompl_apply_std hKM))

/-- First matrix moment of `Matrix.orthProjCompl` under `stdComplexGaussianMatrix M K`. -/
theorem integral_orthProjCompl_std {M K : ℕ} (hKM : K ≤ M) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ, Matrix.orthProjCompl Z ∂stdComplexGaussianMatrix M K =
      (((M - K : ℕ) : ℂ) / (M : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  by_cases hM : M = 0
  · subst hM; ext i; exact Fin.elim0 i
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    let μ := stdComplexGaussianMatrix M K
    have hint_apply : ∀ i j : Fin M,
        Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ Matrix.orthProjCompl Z i j) μ :=
      integrable_orthProjCompl_apply_std hKM
    have hoff : ∀ i j : Fin M, i ≠ j → ∫ Z, Matrix.orthProjCompl Z i j ∂μ = 0 := by
      intro i j hij
      let d : Fin M → ℂ := fun r ↦ if r = i then -1 else 1
      let U : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal d
      have hUh : Uᴴ = U := by
        dsimp [U]; rw [Matrix.diagonal_conjTranspose]
        congr 1; funext r; by_cases hr : r = i <;> simp [d, hr]
      have hUU : U * Uᴴ = 1 := by
        rw [hUh, Matrix.diagonal_mul_diagonal]
        rw [← (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin M ↦ (1 : ℂ)) = 1)]
        congr 1; funext r; by_cases hr : r = i <;> simp [d, hr]
      have hinv := integral_left_unitary_orthProjCompl (M := M) (K := K)
        (F := fun P : Matrix (Fin M) (Fin M) ℂ ↦ P i j)
        (Matrix.measurable_apply (m := Fin M) (n := Fin M) (α := ℂ) (i := i) (j := j)) hUU
      have hneg : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
          (U * Matrix.orthProjCompl Z * Uᴴ) i j) =
          fun Z ↦ - Matrix.orthProjCompl Z i j := by
        funext Z
        have hUh_eq : Uᴴ = U := hUh
        rw [hUh_eq]
        change (Matrix.diagonal d * Matrix.orthProjCompl Z * Matrix.diagonal d) i j =
          -Matrix.orthProjCompl Z i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        have hdi : d i = -1 := ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
        have hdj : d j = 1 := ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hij
        rw [hdi, hdj]; ring
      rw [hneg, integral_neg] at hinv
      exact CharZero.eq_neg_self_iff.mp hinv.symm
    let i₀ : Fin M := ⟨0, hMpos⟩
    have hdiag_eq : ∀ i : Fin M,
        ∫ Z, Matrix.orthProjCompl Z i i ∂μ = ∫ Z, Matrix.orthProjCompl Z i₀ i₀ ∂μ := by
      intro i
      let U : Matrix (Fin M) (Fin M) ℂ := Matrix.swap ℂ i i₀
      have hUh : Uᴴ = U := Matrix.conjTranspose_swap i i₀
      have hUU : U * Uᴴ = 1 := by rw [hUh]; exact Matrix.swap_mul_self i i₀
      have hinv := integral_left_unitary_orthProjCompl (M := M) (K := K)
        (F := fun P : Matrix (Fin M) (Fin M) ℂ ↦ P i₀ i₀)
        (Matrix.measurable_apply (m := Fin M) (n := Fin M) (α := ℂ) (i := i₀) (j := i₀)) hUU
      have hswap : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
          (U * Matrix.orthProjCompl Z * Uᴴ) i₀ i₀) =
          fun Z ↦ Matrix.orthProjCompl Z i i := by
        funext Z; rw [hUh]; simp [U]
      rw [hswap] at hinv; exact hinv
    have htr_ae : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ (Matrix.orthProjCompl Z).trace) =ᵐ[μ]
        fun _ ↦ ((M : ℂ) - (K : ℂ)) := by
      filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM] with Z hZ
      simpa using Matrix.trace_orthProjCompl hZ
    have htr_eq : (∑ i : Fin M, ∫ Z, Matrix.orthProjCompl Z i i ∂μ) = (M : ℂ) - (K : ℂ) := by
      have hsum : (∑ i : Fin M, ∫ Z, Matrix.orthProjCompl Z i i ∂μ) =
          ∫ Z, ∑ i : Fin M, Matrix.orthProjCompl Z i i ∂μ :=
        (integral_finsetSum Finset.univ fun i _ ↦ hint_apply i i).symm
      rw [hsum]
      change ∫ Z, (Matrix.orthProjCompl Z).trace ∂μ = (M : ℂ) - (K : ℂ)
      rw [integral_congr_ae htr_ae, integral_const]; simp [μ, probReal_univ]
    have hdiag_val : ∫ Z, Matrix.orthProjCompl Z i₀ i₀ ∂μ = ((M - K : ℕ) : ℂ) / (M : ℂ) := by
      have hsum_eq : (∑ i : Fin M, ∫ Z, Matrix.orthProjCompl Z i i ∂μ) =
          (M : ℂ) * ∫ Z, Matrix.orthProjCompl Z i₀ i₀ ∂μ := by
        simp_rw [hdiag_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
      rw [hsum_eq] at htr_eq; rw [Nat.cast_sub hKM]
      exact eq_div_of_mul_eq hMne (by rw [mul_comm]; exact htr_eq)
    refine integral_matrix_eq _ _ hint_apply fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] using
        (hdiag_eq i).trans hdiag_val
    · simpa [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul] using hoff i j hij

/-- First matrix moment of `Matrix.orthProjCompl` under `complexGaussianMatrix M K 0 Sigma`:
for `K ≤ M` and `Sigma.PosDef`, `𝔼[orthProjCompl Z] = ((M - K : ℕ) / M) • 1`. -/
theorem integral_orthProjCompl_complexGaussianMatrix {M K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hKM : K ≤ M) (hSigma : Sigma.PosDef) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ, Matrix.orthProjCompl Z
        ∂complexGaussianMatrix M K 0 Sigma =
      (((M - K : ℕ) : ℂ) / (M : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  (integral_comp_orthProjCompl_eq_std hSigma (measurable_id : Measurable (id :
    Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ))).trans
    (integral_orthProjCompl_std hKM)

/-- First quadratic-form moment of `Matrix.orthProjCompl` under `complexGaussianMatrix M K 0 Sigma`:
for `K ≤ M` and `Sigma.PosDef`,
`𝔼[star x ⬝ᵥ orthProjCompl Z *ᵥ y] = ((M - K : ℕ) / M) * (star x ⬝ᵥ y)`. -/
theorem integral_quadForm_orthProjCompl_complexGaussianMatrix {M K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hKM : K ≤ M) (hSigma : Sigma.PosDef)
    (x y : Fin M → ℂ) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ, star x ⬝ᵥ Matrix.orthProjCompl Z *ᵥ y
        ∂complexGaussianMatrix M K 0 Sigma =
      (((M - K : ℕ) : ℂ) / (M : ℂ)) * (star x ⬝ᵥ y) := by
  let L : Matrix (Fin M) (Fin M) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun P ↦ star x ⬝ᵥ P *ᵥ y
        map_add' := fun P Q ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c P ↦ by simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] }
  have h := L.integral_comp_comm (integrable_orthProjCompl_complexGaussianMatrix hKM hSigma)
  rw [integral_orthProjCompl_complexGaussianMatrix hKM hSigma] at h
  simpa [L, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using h

/-- Integrability of the product of two entries of `Matrix.orthProjCompl Z` under
`stdComplexGaussianMatrix M K` for `K ≤ M`. -/
theorem integrable_mul_orthProjCompl_apply_std {M K : ℕ} (hKM : K ≤ M) (i j k l : Fin M) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
        Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l)
      (stdComplexGaussianMatrix M K) := by
  have hmeas : Measurable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l) :=
    (Matrix.measurable_apply.comp measurable_orthProjCompl).mul
      (Matrix.measurable_apply.comp measurable_orthProjCompl)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM] with Z hZ
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Matrix.norm_orthProjCompl_apply_le_one hZ i j)).trans
    (Matrix.norm_orthProjCompl_apply_le_one hZ k l)

/-- Measurability of a product of two quadratic forms on complex square matrices. -/
theorem measurable_mul_quadForm {M : ℕ} (a b c d : Fin M → ℂ) :
    Measurable (fun P : Matrix (Fin M) (Fin M) ℂ ↦
      (star a ⬝ᵥ P *ᵥ b) * (star c ⬝ᵥ P *ᵥ d)) := by
  simp only [dotProduct, Matrix.mulVec]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      Matrix.measurable_apply.mul_const _)).mul
    (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        Matrix.measurable_apply.mul_const _))

/-- Under `complexGaussianMatrix M K 0 Sigma` with `K ≤ M` and `Sigma.PosDef`, the product of two
quadratic forms `(star a ⬝ᵥ orthProjCompl Z *ᵥ b) * (star c ⬝ᵥ orthProjCompl Z *ᵥ d)` is
integrable. -/
theorem integrable_mul_quadForm_orthProjCompl_complexGaussianMatrix {M K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hKM : K ≤ M) (hSigma : Sigma.PosDef)
    (a b c d : Fin M → ℂ) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
        (star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b) *
          (star c ⬝ᵥ Matrix.orthProjCompl Z *ᵥ d))
      (complexGaussianMatrix M K 0 Sigma) := by
  refine (integrable_comp_orthProjCompl_complexGaussianMatrix_iff hSigma
    (measurable_mul_quadForm a b c d)).mpr ?_
  have hint_sum : Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        (star (a i) * b j * star (c k) * d l) *
          (Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l))
      (stdComplexGaussianMatrix M K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦
            (integrable_mul_orthProjCompl_apply_std hKM i j k l).const_mul _
  refine hint_sum.congr (Filter.Eventually.of_forall fun Z ↦ ?_)
  dsimp only
  have hleft : star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b =
      ∑ i : Fin M, ∑ j : Fin M, star (a i) * b j * Matrix.orthProjCompl Z i j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change star (a i) * (Matrix.orthProjCompl Z i j * b j) = _
    ring
  have hright : star c ⬝ᵥ Matrix.orthProjCompl Z *ᵥ d =
      ∑ k : Fin M, ∑ l : Fin M, star (c k) * d l * Matrix.orthProjCompl Z k l := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change star (c k) * (Matrix.orthProjCompl Z k l * d l) = _
    ring
  rw [hleft, hright, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Second quadratic-form moment of `Matrix.orthProjCompl` for `M = 1` and `K ≤ 1`. -/
theorem integral_mul_quadForm_orthProjCompl_complexGaussianMatrix_one {K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hK : K ≤ 1) (hSigma : Sigma.PosDef)
    (a b c d : Fin 1 → ℂ) :
    ∫ Z : Matrix (Fin 1) (Fin K) ℂ,
        (star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b) *
          (star c ⬝ᵥ Matrix.orthProjCompl Z *ᵥ d)
        ∂complexGaussianMatrix 1 K 0 Sigma =
      ((1 - K : ℕ) : ℂ) * (star a ⬝ᵥ b) * (star c ⬝ᵥ d) := by
  let F : Matrix (Fin 1) (Fin 1) ℂ → ℂ :=
    fun P ↦ (star a ⬝ᵥ P *ᵥ b) * (star c ⬝ᵥ P *ᵥ d)
  change ∫ Z, F (Matrix.orthProjCompl Z) ∂complexGaussianMatrix 1 K 0 Sigma = _
  rw [integral_comp_orthProjCompl_eq_std hSigma (measurable_mul_quadForm a b c d)]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK with rfl | rfl
  · have hP1 : ∀ Z : Matrix (Fin 1) (Fin 0) ℂ, Matrix.orthProjCompl Z = 1 := by
      intro Z; rw [Matrix.orthProjCompl_def]
      have hZ0 : Z * (Zᴴ * Z)⁻¹ * Zᴴ = 0 := by ext i j; simp [Matrix.mul_apply]
      rw [hZ0, sub_zero]
    have hF1 : ∀ Z : Matrix (Fin 1) (Fin 0) ℂ,
        F (Matrix.orthProjCompl Z) = (star a ⬝ᵥ b) * (star c ⬝ᵥ d) := fun Z ↦ by
      simp [F, hP1 Z, Matrix.one_mulVec]
    have hcongr : (fun Z : Matrix (Fin 1) (Fin 0) ℂ ↦ F (Matrix.orthProjCompl Z)) =
        fun _ ↦ (star a ⬝ᵥ b) * (star c ⬝ᵥ d) := funext hF1
    rw [hcongr, integral_const]
    norm_num [probReal_univ, mul_assoc]
  · have hae : ∀ᵐ Z ∂stdComplexGaussianMatrix 1 1, Matrix.orthProjCompl Z = 0 := by
      filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix (M := 1) (K := 1)
        le_rfl] with Z hZ
      have htr : (Matrix.orthProjCompl Z).trace = 0 := by
        have h := Matrix.trace_orthProjCompl hZ
        norm_num at h; exact h
      ext i j; fin_cases i; fin_cases j
      change (Matrix.orthProjCompl Z) 0 0 = 0
      rw [Matrix.trace, Fin.sum_univ_one] at htr
      exact htr
    have hint0 : (fun Z : Matrix (Fin 1) (Fin 1) ℂ ↦ F (Matrix.orthProjCompl Z)) =ᵐ[
        stdComplexGaussianMatrix 1 1] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hae] with Z hZ
      change (star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b) * (star c ⬝ᵥ Matrix.orthProjCompl Z *ᵥ d) = 0
      rw [hZ]; simp
    rw [integral_congr_ae hint0, integral_zero]
    norm_num

@[local fun_prop]
private lemma measurable_mergeLastCol {M q : ℕ} :
    Measurable (Matrix.mergeLastCol (M := M) (q := q)) :=
  Measurable.of_eval_matrix _ fun r k ↦ by
    have hm : (fun p : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ) ↦
        Matrix.mergeLastCol p r k) =
        fun p ↦ Fin.lastCases (p.2 r) (fun j ↦ p.1 r j) k := by
      funext p; rw [Matrix.mergeLastCol_def]; rfl
    rw [hm]
    induction k using Fin.lastCases with
    | last =>
      have hl : (fun p : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ) ↦
          Fin.lastCases (p.2 r) (fun j ↦ p.1 r j) (Fin.last q)) = fun p ↦ p.2 r := by
        funext p; simp
      rw [hl]
      exact (measurable_pi_apply (X := fun _ : Fin M ↦ ℂ) r).comp measurable_snd
    | cast j =>
      have hc : (fun p : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ) ↦
          Fin.lastCases (p.2 r) (fun j ↦ p.1 r j) j.castSucc) = fun p ↦ p.1 r j := by
        funext p; simp
      rw [hc]
      exact (Matrix.measurable_apply (m := Fin M) (n := Fin q) (α := ℂ) (i := r)
        (j := j)).comp measurable_fst

private lemma integral_one_sub_ratio_properComplexGaussianMeasure {m : ℕ} (hm : 0 < m) :
    ∫ w : Fin m → ℂ,
        (1 - (star w ⬝ᵥ w)⁻¹ * (w ⟨0, hm⟩ * star (w ⟨0, hm⟩))) ^ 2
        ∂properComplexGaussianMeasure (0 : Fin m → ℂ) 1 =
      (((m - 1 : ℕ) : ℂ) * (m : ℂ)) / ((m : ℂ) * ((m + 1 : ℕ) : ℂ)) := by
  let ν := properComplexGaussianMeasure (0 : Fin m → ℂ) 1
  have hae_pos : ∀ᵐ w ∂ν, 0 < (star w ⬝ᵥ w).re := by
    have hmap := map_re_dotProduct_self_properComplexGaussianMeasure_one
      (ι := Fin m) (by simpa using hm)
    have hpos := ae_pos_gammaMeasure (Fintype.card (Fin m) : ℝ) 1
    rw [← hmap] at hpos
    have hmeas_re : Measurable fun w : Fin m → ℂ ↦ (star w ⬝ᵥ w).re := by
      simp only [dotProduct, Complex.re_sum]
      exact Finset.measurable_sum Finset.univ fun k _ ↦ Complex.continuous_re.measurable.comp
        ((continuous_star.measurable.comp (measurable_pi_apply k)).mul (measurable_pi_apply k))
    exact ae_of_ae_map hmeas_re.aemeasurable hpos
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm1
  · omega
  · have hae0 : (fun w : Fin 1 → ℂ ↦
        (1 - (star w ⬝ᵥ w)⁻¹ * (w ⟨0, hm⟩ * star (w ⟨0, hm⟩))) ^ 2) =ᵐ[ν]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hae_pos] with w hw
      have hne : star w ⬝ᵥ w ≠ 0 := fun h0 ↦ by simp [h0] at hw
      have hdot : star w ⬝ᵥ w = w ⟨0, hm⟩ * star (w ⟨0, hm⟩) := by
        simp [dotProduct, mul_comm]
      rw [← hdot, inv_mul_cancel₀ hne, sub_self, zero_pow two_ne_zero]
    rw [integral_congr_ae hae0, integral_zero]; simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 0 < n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap ⟨0, hm⟩ (Fin.last n)
    have hreidx := map_comp_properComplexGaussianMeasure
      (0 : Fin (n + 1) → ℂ) Matrix.PosDef.one.posSemidef σ
    have hsub : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix σ σ = 1 := by
      ext a b; simp [Matrix.one_apply, σ.injective.eq_iff]
    rw [hsub] at hreidx
    let μ := stdComplexGaussianMatrix 1 (n + 1)
    have hrow : μ.map (fun Z : Matrix (Fin 1) (Fin (n + 1)) ℂ ↦ Z 0) = ν := by
      simp [μ, ν, map_row_stdComplexGaussianMatrix 1 (n + 1) 0]
    let Xₙ : Matrix (Fin 1) (Fin (n + 1)) ℂ → ℝ :=
      fun Z ↦ (star (fun j : Fin n ↦ Z 0 j.castSucc) ⬝ᵥ (fun j : Fin n ↦ Z 0 j.castSucc)).re
    let X₁ : Matrix (Fin 1) (Fin (n + 1)) ℂ → ℝ :=
      fun Z ↦ (star (fun r : Fin 1 ↦ Z r (Fin.last n)) ⬝ᵥ
        (fun r : Fin 1 ↦ Z r (Fin.last n))).re
    have hmeasZ0 : Measurable fun Z : Matrix (Fin 1) (Fin (n + 1)) ℂ ↦ Z 0 :=
      Measurable.of_eval fun j ↦ Matrix.measurable_apply
    have hmeas_dot_n : Measurable fun v : Fin n → ℂ ↦ (star v ⬝ᵥ v).re := by
      simp only [dotProduct, Complex.re_sum]
      exact Finset.measurable_sum Finset.univ fun k _ ↦ Complex.continuous_re.measurable.comp
        ((continuous_star.measurable.comp (measurable_pi_apply k)).mul (measurable_pi_apply k))
    have hmeas_dot_1 : Measurable fun v : Fin 1 → ℂ ↦ (star v ⬝ᵥ v).re := by
      simp only [dotProduct, Complex.re_sum]
      exact Finset.measurable_sum Finset.univ fun k _ ↦ Complex.continuous_re.measurable.comp
        ((continuous_star.measurable.comp (measurable_pi_apply k)).mul (measurable_pi_apply k))
    have hmeas_dot_0 : Measurable fun Z₀ : Matrix (Fin 1) (Fin n) ℂ ↦ (star (Z₀ 0) ⬝ᵥ Z₀ 0).re :=
      hmeas_dot_n.comp (Measurable.of_eval fun j ↦ Matrix.measurable_apply)
    have hind : IndepFun Xₙ X₁ μ :=
      (indepFun_splitLastCol_stdComplexGaussianMatrix 1 n).comp hmeas_dot_0 hmeas_dot_1
    have hXₙ_row : HasLaw (fun Z₀ : Matrix (Fin 1) (Fin n) ℂ ↦ Z₀ 0)
        (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) (stdComplexGaussianMatrix 1 n) :=
      { aemeasurable := (Measurable.of_eval fun j ↦ Matrix.measurable_apply).aemeasurable
        map_eq := map_row_stdComplexGaussianMatrix 1 n 0 }
    have hXₙ_gamma : HasLaw (fun v : Fin n → ℂ ↦ (star v ⬝ᵥ v).re)
        (gammaMeasure (n : ℝ) 1) (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) :=
      { aemeasurable := hmeas_dot_n.aemeasurable
        map_eq := by
          simpa using map_re_dotProduct_self_properComplexGaussianMeasure_one
            (ι := Fin n) (by simp [hn]) }
    have hXₙ : HasLaw Xₙ (gammaMeasure (n : ℝ) 1) μ :=
      hXₙ_gamma.comp (hXₙ_row.comp (hasLaw_castSuccCols_stdComplexGaussianMatrix 1 n))
    have hX₁_gamma : HasLaw (fun v : Fin 1 → ℂ ↦ (star v ⬝ᵥ v).re)
        (gammaMeasure (1 : ℝ) 1) (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
      { aemeasurable := hmeas_dot_1.aemeasurable
        map_eq := by
          simpa using map_re_dotProduct_self_properComplexGaussianMeasure_one
            (ι := Fin 1) one_pos }
    have hX₁ : HasLaw X₁ (gammaMeasure (1 : ℝ) 1) μ :=
      hX₁_gamma.comp (hasLaw_lastCol_stdComplexGaussianMatrix 1 n)
    have hbeta : HasLaw (fun Z ↦ Xₙ Z / (Xₙ Z + X₁ Z)) (betaMeasure (n : ℝ) 1) μ :=
      hasLaw_div_add_gammaMeasure_of_indepFun hnpos zero_lt_one zero_lt_one hind hXₙ hX₁
    let g : (Fin (n + 1) → ℂ) → ℂ :=
      fun w ↦ (1 - (star w ⬝ᵥ w)⁻¹ * (w ⟨0, hm⟩ * star (w ⟨0, hm⟩))) ^ 2
    have hmeas_dot : Measurable fun w : Fin (n + 1) → ℂ ↦ star w ⬝ᵥ w := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        (continuous_star.measurable.comp (measurable_pi_apply k)).mul (measurable_pi_apply k)
    have hg_meas : Measurable g :=
      (measurable_const.sub (hmeas_dot.inv.mul
        ((measurable_pi_apply _).mul
          (continuous_star.measurable.comp (measurable_pi_apply _))))).pow_const 2
    have hg_last_meas : Measurable fun w : Fin (n + 1) → ℂ ↦
        (1 - (star w ⬝ᵥ w)⁻¹ * (w (Fin.last n) * star (w (Fin.last n)))) ^ 2 :=
      (measurable_const.sub (hmeas_dot.inv.mul
        ((measurable_pi_apply _).mul
          (continuous_star.measurable.comp (measurable_pi_apply _))))).pow_const 2
    have hmeas_comp_σ : Measurable fun w : Fin (n + 1) → ℂ ↦ w ∘ σ :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)
    have hswap_int : ∫ w : Fin (n + 1) → ℂ, g w ∂ν =
        ∫ w : Fin (n + 1) → ℂ,
          (1 - (star w ⬝ᵥ w)⁻¹ * (w (Fin.last n) * star (w (Fin.last n)))) ^ 2 ∂ν := by
      have h0 : (0 : Fin (n + 1) → ℂ) ∘ σ = 0 := rfl
      rw [h0] at hreidx
      change ∫ w : Fin (n + 1) → ℂ, g w ∂properComplexGaussianMeasure 0 1 = _
      conv_lhs => rw [← hreidx, integral_map hmeas_comp_σ.aemeasurable hg_meas.aestronglyMeasurable]
      congr 1; funext w
      have hdot : star (w ∘ σ) ⬝ᵥ (w ∘ σ) = star w ⬝ᵥ w := by
        simp only [dotProduct, Function.comp_apply, Pi.star_apply]
        exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      have hσ0 : σ ⟨0, hm⟩ = Fin.last n := by simp [σ]
      simp only [g, Function.comp_apply, hdot, hσ0]
    rw [hswap_int, ← hrow, integral_map hmeasZ0.aemeasurable hg_last_meas.aestronglyMeasurable]
    have hae_Z : (fun Z : Matrix (Fin 1) (Fin (n + 1)) ℂ ↦
        (1 - (star (Z 0) ⬝ᵥ Z 0)⁻¹ * (Z 0 (Fin.last n) * star (Z 0 (Fin.last n)))) ^ 2) =ᵐ[μ]
        fun Z ↦ (((Xₙ Z / (Xₙ Z + X₁ Z)) ^ 2 : ℝ) : ℂ) := by
      have hae_pos_Z : ∀ᵐ Z ∂μ, 0 < (star (Z 0) ⬝ᵥ Z 0).re :=
        ae_of_ae_map hmeasZ0.aemeasurable (hrow.symm ▸ hae_pos)
      filter_upwards [hae_pos_Z] with Z hZ
      have hsum_eq : star (Z 0) ⬝ᵥ Z 0 = ((Xₙ Z + X₁ Z : ℝ) : ℂ) := by
        have hpart1 : (∑ x : Fin n, star (Z 0 x.castSucc) * Z 0 x.castSucc) =
            ((Xₙ Z : ℝ) : ℂ) := by
          simp only [Xₙ, dotProduct, Complex.re_sum, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change star (Z 0 j.castSucc) * Z 0 j.castSucc =
            (((star (Z 0 j.castSucc) * Z 0 j.castSucc).re : ℝ) : ℂ)
          rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
            Complex.ofReal_re]
        have hpart2 : star (Z 0 (Fin.last n)) * Z 0 (Fin.last n) = ((X₁ Z : ℝ) : ℂ) := by
          simp only [X₁, dotProduct, Fin.sum_univ_one]
          change star (Z 0 (Fin.last n)) * Z 0 (Fin.last n) =
            (((star (Z 0 (Fin.last n)) * Z 0 (Fin.last n)).re : ℝ) : ℂ)
          rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
            Complex.ofReal_re]
        rw [dotProduct, Fin.sum_univ_castSucc]
        change (∑ i : Fin n, star (Z 0 i.castSucc) * Z 0 i.castSucc) +
            star (Z 0 (Fin.last n)) * Z 0 (Fin.last n) = _
        rw [hpart1, hpart2, ← Complex.ofReal_add]
      have hlast_eq : Z 0 (Fin.last n) * star (Z 0 (Fin.last n)) = ((X₁ Z : ℝ) : ℂ) := by
        simp only [X₁, dotProduct, Fin.sum_univ_one]
        change Z 0 (Fin.last n) * star (Z 0 (Fin.last n)) =
          (((star (Z 0 (Fin.last n)) * Z 0 (Fin.last n)).re : ℝ) : ℂ)
        rw [Complex.star_def, Complex.mul_conj', mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have hden_pos : 0 < Xₙ Z + X₁ Z := by
        have hr := congrArg Complex.re hsum_eq
        simp only [Complex.ofReal_re] at hr
        linarith
      rw [hsum_eq, hlast_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, ← Complex.ofReal_sub, ← Complex.ofReal_pow]
      congr 1; have hne : Xₙ Z + X₁ Z ≠ 0 := hden_pos.ne'; field_simp; ring
    rw [integral_congr_ae hae_Z]
    have hint_r : Integrable (fun Z ↦ (Xₙ Z / (Xₙ Z + X₁ Z)) ^ 2) μ := by
      simpa [Function.comp_def] using
        hbeta.integrable_comp (integrable_pow_betaMeasure hnpos zero_lt_one 2)
    have hofReal := Complex.ofRealCLM.integral_comp_comm hint_r
    simp only [Complex.ofRealCLM_apply] at hofReal
    have hint_beta : ∫ Z, (Xₙ Z / (Xₙ Z + X₁ Z)) ^ 2 ∂μ =
        ∫ x, x ^ 2 ∂betaMeasure (n : ℝ) 1 := by
      simpa [Function.comp_def] using hbeta.integral_comp
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
    rw [hofReal, hint_beta, integral_pow_betaMeasure hnpos zero_lt_one 2]
    have hG1 : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma (n : ℝ) :=
      Real.Gamma_add_one hnpos.ne'
    have hG2 : Real.Gamma ((n : ℝ) + 2) = ((n : ℝ) + 1) * (n : ℝ) * Real.Gamma (n : ℝ) := by
      rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, Real.Gamma_add_one (by linarith), hG1]
      ring
    have hG3 : Real.Gamma ((n : ℝ) + 3) =
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) * Real.Gamma (n : ℝ) := by
      rw [show (n : ℝ) + 3 = ((n : ℝ) + 2) + 1 by ring, Real.Gamma_add_one (by linarith), hG2]
      ring
    have hGne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hnpos).ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hbeta_val : Real.Gamma ((n : ℝ) + ↑(2 : ℕ)) * Real.Gamma ((n : ℝ) + 1) /
        (Real.Gamma (n : ℝ) * Real.Gamma ((n : ℝ) + 1 + ↑(2 : ℕ))) =
        (n : ℝ) / ((n : ℝ) + 2) := by
      rw [hcast2, show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring, hG1, hG2, hG3]; field_simp
    rw [hbeta_val]
    have hcast : ((n + 1 - 1 : ℕ) : ℂ) = (n : ℂ) := by simp
    rw [hcast]; push_cast
    have hc1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have hc2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    field_simp; ring

/-- Diagonal squared moment `𝔼[(orthProjCompl Z 0 0)^2] = (M - K)(M - K + 1) / (M(M + 1))`
under `stdComplexGaussianMatrix M K` for `0 < M` and `K ≤ M`. -/
theorem integral_sq_orthProjCompl_zero_zero (M K : ℕ) (hM : 0 < M) (hKM : K ≤ M) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ,
        (Matrix.orthProjCompl Z ⟨0, hM⟩ ⟨0, hM⟩) ^ 2 ∂stdComplexGaussianMatrix M K =
      (((M - K : ℕ) : ℂ) * ((M - K + 1 : ℕ) : ℂ)) /
        ((M : ℂ) * ((M + 1 : ℕ) : ℂ)) := by
  induction K with
  | zero =>
    have hP1 : ∀ Z : Matrix (Fin M) (Fin 0) ℂ, Matrix.orthProjCompl Z = 1 := by
      intro Z; rw [Matrix.orthProjCompl_def]
      have hZ0 : Z * (Zᴴ * Z)⁻¹ * Zᴴ = 0 := by ext i j; simp [Matrix.mul_apply]
      rw [hZ0, sub_zero]
    simp_rw [hP1, Matrix.one_apply_eq, one_pow]
    rw [integral_const]; simp only [probReal_univ, one_smul, Nat.sub_zero]
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hM1ne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    rw [div_self (mul_ne_zero hMne hM1ne)]
  | succ q ih =>
    have hqM : q < M := Nat.lt_of_succ_le hKM
    have hmq : 0 < M - q := Nat.sub_pos_of_lt hqM
    let μ₀ := stdComplexGaussianMatrix M q
    let ν₀ := properComplexGaussianMeasure (0 : Fin M → ℂ) 1
    let i₀ : Fin M := ⟨0, hM⟩
    let f : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ) → ℂ :=
      fun p ↦ (Matrix.orthProjCompl (Matrix.mergeLastCol p) i₀ i₀) ^ 2
    have hf_meas : Measurable f :=
      (Matrix.measurable_apply.comp
        (measurable_orthProjCompl.comp measurable_mergeLastCol)).pow_const 2
    have hae_Z₀ :=
      ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix (M := M) (K := q) hqM.le
    have hsplit := map_splitLastCol_stdComplexGaussianMatrix M q
    have hmeas_split : Measurable (fun Z : Matrix (Fin M) (Fin (q + 1)) ℂ ↦
        (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q))) :=
      (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk
        (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
    have hcomp_pt : ∀ Z : Matrix (Fin M) (Fin (q + 1)) ℂ,
        f (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q)) =
          (Matrix.orthProjCompl Z i₀ i₀) ^ 2 := fun Z ↦ by
      simp [f, Matrix.mergeLastCol_splitLastCol]
    have hint_Z : Integrable (fun Z : Matrix (Fin M) (Fin (q + 1)) ℂ ↦
        (Matrix.orthProjCompl Z i₀ i₀) ^ 2) (stdComplexGaussianMatrix M (q + 1)) := by
      simp_rw [pow_two]; exact integrable_mul_orthProjCompl_apply_std hKM i₀ i₀ i₀ i₀
    have hint_prod : Integrable f (μ₀.prod ν₀) := by
      rw [← hsplit]
      refine (integrable_map_measure hf_meas.aestronglyMeasurable hmeas_split.aemeasurable).mpr ?_
      simpa only [Function.comp_def, hcomp_pt] using hint_Z
    have hint_eq : ∫ Z : Matrix (Fin M) (Fin (q + 1)) ℂ,
        (Matrix.orthProjCompl Z i₀ i₀) ^ 2 ∂stdComplexGaussianMatrix M (q + 1) =
        ∫ Z₀ : Matrix (Fin M) (Fin q) ℂ, ∫ z : Fin M → ℂ, f (Z₀, z) ∂ν₀ ∂μ₀ := by
      have hm := integral_map hmeas_split.aemeasurable hf_meas.aestronglyMeasurable
        (μ := stdComplexGaussianMatrix M (q + 1))
      simp_rw [hcomp_pt] at hm; rw [hsplit] at hm
      exact hm.symm.trans (integral_prod f hint_prod)
    let ratio : ℂ := (((M - q - 1 : ℕ) : ℂ) * ((M - q : ℕ) : ℂ)) /
      (((M - q : ℕ) : ℂ) * ((M - q + 1 : ℕ) : ℂ))
    have hfiber : ∀ Z₀ : Matrix (Fin M) (Fin q) ℂ, IsUnit (Z₀ᴴ * Z₀).det →
        ∫ z : Fin M → ℂ, f (Z₀, z) ∂ν₀ = (Matrix.orthProjCompl Z₀ i₀ i₀) ^ 2 * ratio := by
      intro Z₀ hZ₀
      let Q₀ := Matrix.orthProjCompl Z₀
      obtain ⟨U, hUU, hUhU⟩ := Matrix.exists_isometry_orthProjCompl hZ₀
      let v₀ : Fin (M - q) → ℂ := fun a ↦ U a i₀
      have hv₀_dot : star v₀ ⬝ᵥ v₀ = Q₀ i₀ i₀ := by
        simpa [Matrix.mul_apply, dotProduct, v₀] using congrFun (congrFun hUhU i₀) i₀
      have hQz_i₀ : ∀ z : Fin M → ℂ, (Q₀ *ᵥ z) i₀ = star v₀ ⬝ᵥ (U *ᵥ z) := by
        intro z
        have h : Q₀ *ᵥ z = Uᴴ *ᵥ (U *ᵥ z) := by
          calc Q₀ *ᵥ z = (Uᴴ * U) *ᵥ z := by rw [hUhU]
            _ = Uᴴ *ᵥ (U *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        rw [h]; simp [Matrix.mulVec, dotProduct, v₀]
      have hzQz : ∀ z : Fin M → ℂ, star z ⬝ᵥ (Q₀ *ᵥ z) = star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) := by
        intro z
        have h : Q₀ *ᵥ z = Uᴴ *ᵥ (U *ᵥ z) := by
          calc Q₀ *ᵥ z = (Uᴴ * U) *ᵥ z := by rw [hUhU]
            _ = Uᴴ *ᵥ (U *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        rw [h, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      have hmeas_re_Q₀ : Measurable fun z : Fin M → ℂ ↦ (star z ⬝ᵥ (Q₀ *ᵥ z)).re := by
        have hfun : (fun z : Fin M → ℂ ↦ (star z ⬝ᵥ (Q₀ *ᵥ z)).re) =
            fun z ↦ ∑ k : Fin M, (star (z k) * ∑ l : Fin M, Q₀ k l * z l).re := by
          funext z; simp only [dotProduct, Matrix.mulVec, Complex.re_sum]; rfl
        rw [hfun]
        refine Finset.measurable_sum Finset.univ fun k _ ↦ Complex.continuous_re.measurable.comp ?_
        have hmul_sum : Measurable (fun z : Fin M → ℂ ↦ ∑ l : Fin M, Q₀ k l * z l) :=
          Finset.measurable_sum Finset.univ fun l _ ↦
            measurable_const.mul (measurable_pi_apply (X := fun _ : Fin M ↦ ℂ) l)
        exact (continuous_star.measurable.comp
          (measurable_pi_apply (X := fun _ : Fin M ↦ ℂ) k)).mul hmul_sum
      have hmeas_re_w : Measurable fun w : Fin (M - q) → ℂ ↦ (star w ⬝ᵥ w).re := by
        simp only [dotProduct, Complex.re_sum]
        exact Finset.measurable_sum Finset.univ fun k _ ↦ Complex.continuous_re.measurable.comp
          ((continuous_star.measurable.comp (measurable_pi_apply k)).mul (measurable_pi_apply k))
      have hmap_re : ν₀.map (fun z ↦ (star z ⬝ᵥ (Q₀ *ᵥ z)).re) =
          gammaMeasure ((M - q : ℕ) : ℝ) 1 := by
        have hMq : 0 < Fintype.card (Fin (M - q)) := by simpa using hmq
        have haff : ν₀.map (fun z ↦ U *ᵥ z + 0) =
            properComplexGaussianMeasure (0 : Fin (M - q) → ℂ) 1 := by
          simpa [ν₀, hUU] using map_affine_properComplexGaussianMeasure
            (0 : Fin M → ℂ) Matrix.PosDef.one.posSemidef U 0
        have hcomp : (fun z : Fin M → ℂ ↦ (star z ⬝ᵥ (Q₀ *ᵥ z)).re) =
            (fun w : Fin (M - q) → ℂ ↦ (star w ⬝ᵥ w).re) ∘ (fun z ↦ U *ᵥ z + 0) := by
          funext z; simp [hzQz z]
        have hmeasU : Measurable (fun z : Fin M → ℂ ↦ U *ᵥ z + 0) :=
          Measurable.of_eval fun i ↦ (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul (measurable_pi_apply k)).add measurable_const
        rw [hcomp, ← Measure.map_map hmeas_re_w hmeasU, haff,
          map_re_dotProduct_self_properComplexGaussianMeasure_one hMq, Fintype.card_fin]
      have hpos : ∀ᵐ x ∂gammaMeasure ((M - q : ℕ) : ℝ) 1, 0 < x :=
        ae_pos_gammaMeasure ((M - q : ℕ) : ℝ) 1
      rw [← hmap_re] at hpos
      have hae_pos : ∀ᵐ z ∂ν₀, 0 < (star z ⬝ᵥ (Q₀ *ᵥ z)).re :=
        ae_of_ae_map hmeas_re_Q₀.aemeasurable hpos
      by_cases hQ0 : Q₀ i₀ i₀ = 0
      · have hv₀_zero : v₀ = 0 := by
          have hre : (star v₀ ⬝ᵥ v₀).re = 0 := by simp [hv₀_dot, hQ0]
          have hsum : ∑ a : Fin (M - q), ‖v₀ a‖ ^ 2 = 0 := by
            rw [← hre, dotProduct, Complex.re_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            change ‖v₀ a‖ ^ 2 = (star (v₀ a) * v₀ a).re
            rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
              Complex.ofReal_re]
          ext a
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp
            (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg ‖v₀ b‖) |>.mp hsum a
              (Finset.mem_univ a)))
        have hae0 : (fun z : Fin M → ℂ ↦ f (Z₀, z)) =ᵐ[ν₀] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hae_pos] with z hz
          have hs : star z ⬝ᵥ (Q₀ *ᵥ z) ≠ 0 := fun h0 ↦ by simp [h0] at hz
          have hq0 : (Q₀ *ᵥ z) i₀ = 0 := by simp [hQz_i₀ z, hv₀_zero]
          simp [f, Matrix.orthProjCompl_mergeLastCol_apply hZ₀ hs i₀, Q₀, hQ0, hq0]
        rw [integral_congr_ae hae0, integral_zero]
        change (0 : ℂ) = Q₀ i₀ i₀ ^ 2 * ratio
        rw [hQ0]; simp
      · have him : (Q₀ i₀ i₀).im = 0 := by
          have h := congrFun (congrFun (Matrix.orthProjCompl_conjTranspose Z₀) i₀) i₀
          have h' : star (Q₀ i₀ i₀) = Q₀ i₀ i₀ := by
            simpa [Q₀, Matrix.conjTranspose_apply] using h
          have him' := congrArg Complex.im h'
          simp only [Complex.star_def, Complex.conj_im] at him'
          linarith
        have hQpos : 0 < (Q₀ i₀ i₀).re := by
          have hnonneg : 0 ≤ (Q₀ i₀ i₀).re :=
            (RCLike.nonneg_iff.mp (Matrix.posSemidef_orthProjCompl hZ₀).diag_nonneg).1
          rcases lt_or_eq_of_le hnonneg with h | h
          · exact h
          · exact False.elim (hQ0 (Complex.ext h.symm him))
        let r₀ : ℝ := Real.sqrt (Q₀ i₀ i₀).re
        have hr₀_sq : (r₀ : ℂ) ^ 2 = Q₀ i₀ i₀ := by
          rw [← Complex.ofReal_pow]
          exact Complex.ext
            (by rw [Complex.ofReal_re]; exact Real.sq_sqrt hQpos.le)
            (by rw [Complex.ofReal_im, him])
        let e₀ : Fin (M - q) → ℂ := (r₀⁻¹ : ℂ) • v₀
        have he₀ : star e₀ ⬝ᵥ e₀ = 1 := by
          simp only [e₀, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
          have hfactor : (∑ x : Fin (M - q),
              star ((r₀⁻¹ : ℂ) * v₀ x) * ((r₀⁻¹ : ℂ) * v₀ x)) =
              ((r₀ : ℂ) ^ 2)⁻¹ * (star v₀ ⬝ᵥ v₀) := by
            simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hstar : star (r₀⁻¹ : ℂ) = (r₀⁻¹ : ℂ) := by simp
            rw [star_mul', hstar]; ring
          simpa [dotProduct] using hfactor.trans (by rw [hv₀_dot, hr₀_sq, inv_mul_cancel₀ hQ0])
        obtain ⟨V, hVV, hVe₀⟩ := Matrix.exists_unitary_col_zero hmq e₀ he₀
        let W : Matrix (Fin (M - q)) (Fin M) ℂ := V * U
        have hWW : W * Wᴴ = 1 := by
          calc
            W * Wᴴ = V * (U * Uᴴ) * Vᴴ := by
              simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUU, Matrix.mul_one, hVV]
        have hW_law : ν₀.map (fun z ↦ W *ᵥ z + 0) =
            properComplexGaussianMeasure (0 : Fin (M - q) → ℂ) 1 := by
          simpa [ν₀, hWW] using map_affine_properComplexGaussianMeasure
            (0 : Fin M → ℂ) Matrix.PosDef.one.posSemidef W 0
        have hW0 : ∀ z : Fin M → ℂ, (W *ᵥ z) ⟨0, hmq⟩ = (r₀⁻¹ : ℂ) * (Q₀ *ᵥ z) i₀ := by
          intro z
          have hVrow : Vᴴ *ᵥ Pi.single ⟨0, hmq⟩ (1 : ℂ) = e₀ := by
            calc
              Vᴴ *ᵥ Pi.single ⟨0, hmq⟩ (1 : ℂ) = Vᴴ *ᵥ (V *ᵥ e₀) := by rw [hVe₀]
              _ = (Vᴴ * V) *ᵥ e₀ := by rw [Matrix.mulVec_mulVec]
              _ = e₀ := by rw [_root_.mul_eq_one_comm.mp hVV, Matrix.one_mulVec]
          have h1 : (W *ᵥ z) ⟨0, hmq⟩ =
              star (Pi.single ⟨0, hmq⟩ (1 : ℂ)) ⬝ᵥ (V *ᵥ (U *ᵥ z)) := by
            have hWdef : W *ᵥ z = V *ᵥ (U *ᵥ z) := by dsimp [W]; rw [Matrix.mulVec_mulVec]
            rw [← hWdef, dotProduct]
            rw [Finset.sum_eq_single ⟨0, hmq⟩]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, Matrix.dotProduct_mulVec]
          have hstar : star (Pi.single ⟨0, hmq⟩ (1 : ℂ)) ᵥ* V =
              star (Vᴴ *ᵥ Pi.single ⟨0, hmq⟩ (1 : ℂ)) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          rw [hstar, hVrow]
          simp [e₀, hQz_i₀ z, dotProduct, Finset.mul_sum, mul_assoc]
        have hWnorm : ∀ z : Fin M → ℂ,
            star (W *ᵥ z) ⬝ᵥ (W *ᵥ z) = star z ⬝ᵥ (Q₀ *ᵥ z) := by
          intro z
          calc
            star (W *ᵥ z) ⬝ᵥ (W *ᵥ z)
                = star (V *ᵥ (U *ᵥ z)) ⬝ᵥ (V *ᵥ (U *ᵥ z)) := by
                  dsimp [W]; rw [Matrix.mulVec_mulVec]
            _ = (star (U *ᵥ z) ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ (U *ᵥ z)) := by
                  rw [Matrix.star_mulVec]
            _ = (star (U *ᵥ z) ᵥ* Vᴴ ᵥ* V) ⬝ᵥ (U *ᵥ z) :=
                  Matrix.dotProduct_mulVec _ V (U *ᵥ z)
            _ = (star (U *ᵥ z) ᵥ* (Vᴴ * V)) ⬝ᵥ (U *ᵥ z) := by
                  rw [Matrix.vecMul_vecMul]
            _ = star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) := by
                  rw [_root_.mul_eq_one_comm.mp hVV, Matrix.vecMul_one]
            _ = star z ⬝ᵥ (Q₀ *ᵥ z) := (hzQz z).symm
        let g : (Fin (M - q) → ℂ) → ℂ := fun w ↦
          (Q₀ i₀ i₀) ^ 2 * (1 - (star w ⬝ᵥ w)⁻¹ * (w ⟨0, hmq⟩ * star (w ⟨0, hmq⟩))) ^ 2
        have hg_meas : Measurable g := by
          have h1 : Measurable (fun w : Fin (M - q) → ℂ ↦ star w ⬝ᵥ w) := by
            simp only [dotProduct]
            exact Finset.measurable_sum Finset.univ fun k _ ↦
              (continuous_star.measurable.comp (measurable_pi_apply k)).mul (measurable_pi_apply k)
          exact measurable_const.mul ((measurable_const.sub (h1.inv.mul
            ((measurable_pi_apply _).mul
              (continuous_star.measurable.comp (measurable_pi_apply _))))).pow_const 2)
        have hae_eq : (fun z : Fin M → ℂ ↦ f (Z₀, z)) =ᵐ[ν₀]
            fun z ↦ g (W *ᵥ z + 0) := by
          filter_upwards [hae_pos] with z hz
          have hs : star z ⬝ᵥ (Q₀ *ᵥ z) ≠ 0 := fun h0 ↦ by simp [h0] at hz
          simp only [f, g, add_zero, Matrix.orthProjCompl_mergeLastCol_apply hZ₀ hs i₀]
          change (Q₀ i₀ i₀ - (star z ⬝ᵥ (Q₀ *ᵥ z))⁻¹ * ((Q₀ *ᵥ z) i₀ * star ((Q₀ *ᵥ z) i₀))) ^ 2 =
            _
          rw [hWnorm z, hW0 z]
          have hnum : ((r₀⁻¹ : ℂ) * (Q₀ *ᵥ z) i₀) * star ((r₀⁻¹ : ℂ) * (Q₀ *ᵥ z) i₀) =
              (Q₀ i₀ i₀)⁻¹ * ((Q₀ *ᵥ z) i₀ * star ((Q₀ *ᵥ z) i₀)) := by
            have hstar : star (r₀⁻¹ : ℂ) = (r₀⁻¹ : ℂ) := by simp
            rw [star_mul', hstar, ← hr₀_sq]; ring
          rw [hnum]
          have hsub : Q₀ i₀ i₀ - (star z ⬝ᵥ (Q₀ *ᵥ z))⁻¹ *
              ((Q₀ *ᵥ z) i₀ * star ((Q₀ *ᵥ z) i₀)) =
              Q₀ i₀ i₀ * (1 - (star z ⬝ᵥ (Q₀ *ᵥ z))⁻¹ *
                ((Q₀ i₀ i₀)⁻¹ * ((Q₀ *ᵥ z) i₀ * star ((Q₀ *ᵥ z) i₀)))) := by
            calc
              Q₀ i₀ i₀ - (star z ⬝ᵥ (Q₀ *ᵥ z))⁻¹ * ((Q₀ *ᵥ z) i₀ * star ((Q₀ *ᵥ z) i₀))
                  = Q₀ i₀ i₀ * 1 - (Q₀ i₀ i₀ * (Q₀ i₀ i₀)⁻¹) *
                      ((star z ⬝ᵥ (Q₀ *ᵥ z))⁻¹ * ((Q₀ *ᵥ z) i₀ * star ((Q₀ *ᵥ z) i₀))) := by
                    rw [mul_one, mul_inv_cancel₀ hQ0, one_mul]
              _ = Q₀ i₀ i₀ * (1 - (star z ⬝ᵥ (Q₀ *ᵥ z))⁻¹ *
                    ((Q₀ i₀ i₀)⁻¹ * ((Q₀ *ᵥ z) i₀ * star ((Q₀ *ᵥ z) i₀)))) := by ring
          rw [hsub, mul_pow]
        have hmeasW : Measurable (fun z : Fin M → ℂ ↦ W *ᵥ z + 0) :=
          Measurable.of_eval fun i ↦ (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul (measurable_pi_apply k)).add measurable_const
        have hmap_g := integral_map hmeasW.aemeasurable hg_meas.aestronglyMeasurable (μ := ν₀)
        rw [hW_law] at hmap_g
        rw [integral_congr_ae hae_eq, ← hmap_g]
        dsimp only [g]
        rw [integral_const_mul]
        have hratio := integral_one_sub_ratio_properComplexGaussianMeasure hmq
        change (Q₀ i₀ i₀) ^ 2 * _ = (Q₀ i₀ i₀) ^ 2 * ratio
        rw [hratio]
    have hae_int : (fun Z₀ : Matrix (Fin M) (Fin q) ℂ ↦ ∫ z : Fin M → ℂ, f (Z₀, z) ∂ν₀) =ᵐ[μ₀]
        fun Z₀ ↦ (Matrix.orthProjCompl Z₀ i₀ i₀) ^ 2 * ratio := by
      filter_upwards [hae_Z₀] with Z₀ hZ₀
      exact hfiber Z₀ hZ₀
    rw [hint_eq, integral_congr_ae hae_int, integral_mul_const, ih hqM.le]
    have hMq0 : ((M - q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMq1 : ((M - q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hM1 : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hsub1 : M - (q + 1) = M - q - 1 := by omega
    have hsub2 : M - q - 1 + 1 = M - q := by omega
    dsimp [ratio]
    rw [hsub1, hsub2]
    field_simp

end ProbabilityTheory
