/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.CompressibleVectors
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import PaperLib.Probability.Concentration.BoundedMomentsMGF
import PaperLib.Probability.EmpiricalProcess.Shattering
import PaperLib.Probability.Moments.Cantelli
import PaperLib.Probability.RandomMatrixUniversality.SubgaussianMatrix
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Vershynin's Symmetric Random-Matrix Invertibility on Compressible Vectors

This module formalizes Vershynin's high-probability invertibility theorems on Rudelson--Vershynin
compressible vectors (`ProbabilityTheory.compressibleVectors`) for real symmetric random matrices
whose upper-triangular entries are mutually independent, centered, unit-variance, and uniformly
sub-Gaussian:

1. **Centered unit-variance sub-Gaussian symmetric ensembles**:
   `ProbabilityTheory.IsCenteredUnitVarSubgaussianSymmMatrix` packages symmetry, measurability,
   mutual independence of upper-triangular entries `i ≤ j`, zero mean, unit second moment, and
   uniform `K`-sub-Gaussian MGF bounds, together with `[Nontrivial]` positive and negative
   witnesses on `Matrix (Fin 2) (Fin 2) ℝ`.
2. **Operator-norm tail and pointwise affine small-ball tensorization**:
   `ProbabilityTheory.measureReal_l2_opNorm_real_symm_gt_le` bounds `P(‖A‖ > 12 √(K n)) ≤ 2 e^{-n}`
   by complexification into `IsSubgaussianWignerMatrix`, while
   `ProbabilityTheory.measureReal_norm_sub_smul_one_mulVec_sub_le_of_unit` proves an exponential
   `e^{-c n}` pointwise affine small-ball bound for `(A - λ I) v - w` at any fixed unit vector `v`
   by extracting a coordinate subset `I` of size `⌊n / 2⌋` with `∑_{i ∈ I} v_i^2 ≥ 1 / 3`,
   conditioning on the `Iᶜ × Iᶜ` block, and tensorizing Paley--Zygmund + Laplace-transform bounds
   across the independent rows of the `Iᶜ × I` bipartite block.
3. **Sparse volumetric nets and Vershynin compressible invertibility**: union-bounding over all
   coordinate supports of size `≤ ⌊δ n⌋` and Euclidean sphere nets yields uniform affine
   invertibility (`ProbabilityTheory.exists_compressible_affine_invertibility_of_subgaussian_symm`),
   uniform shifted invertibility
   (`ProbabilityTheory.exists_compressible_invertibility_of_subgaussian_symm`), preimage
   incompressibility (`ProbabilityTheory.exists_compressible_mulVec_eq_smul_of_subgaussian_symm`),
   and unit-eigenvector incompressibility
   (`ProbabilityTheory.exists_eigenvector_incompressible_of_subgaussian_symm`).

## Main declarations

* `ProbabilityTheory.IsCenteredUnitVarSubgaussianSymmMatrix`,
  `ProbabilityTheory.exists_isCenteredUnitVarSubgaussianSymmMatrix_fin_two`,
  `ProbabilityTheory.not_isCenteredUnitVarSubgaussianSymmMatrix_zero_fin_two`.
* `ProbabilityTheory.measureReal_l2_opNorm_real_symm_gt_le`.
* `ProbabilityTheory.measureReal_norm_sub_smul_one_mulVec_sub_le_of_unit`,
  `ProbabilityTheory.measureReal_norm_sub_smul_one_mulVec_le_of_unit`.
* `ProbabilityTheory.exists_compressible_affine_invertibility_of_subgaussian_symm`,
  `ProbabilityTheory.exists_compressible_invertibility_of_subgaussian_symm`,
  `ProbabilityTheory.exists_compressible_mulVec_eq_smul_of_subgaussian_symm`,
  `ProbabilityTheory.exists_eigenvector_incompressible_of_subgaussian_symm`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

section VershyninCompressible

/-- Real symmetric random matrix predicate whose upper-triangular entries (`i ≤ j`) are mutually
independent, measurable, centered, unit-variance, and uniformly `K`-sub-Gaussian. -/
def IsCenteredUnitVarSubgaussianSymmMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) (K : ℝ≥0) : Prop :=
  (∀ ω, (A ω).IsSymm) ∧ (∀ i j : Fin n, Measurable fun ω ↦ A ω i j) ∧
  iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
  (∀ i j : Fin n, i ≤ j → ∫ ω, A ω i j ∂P = 0) ∧
  (∀ i j : Fin n, i ≤ j → ∫ ω, (A ω i j) ^ 2 ∂P = 1) ∧
  (∀ i j : Fin n, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) K P)

/-- Definitional expansion of `ProbabilityTheory.IsCenteredUnitVarSubgaussianSymmMatrix`. -/
theorem isCenteredUnitVarSubgaussianSymmMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) (K : ℝ≥0) :
    IsCenteredUnitVarSubgaussianSymmMatrix A P K ↔
      (∀ ω, (A ω).IsSymm) ∧ (∀ i j : Fin n, Measurable fun ω ↦ A ω i j) ∧
      iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
      (∀ i j : Fin n, i ≤ j → ∫ ω, A ω i j ∂P = 0) ∧
      (∀ i j : Fin n, i ≤ j → ∫ ω, (A ω i j) ^ 2 ∂P = 1) ∧
      (∀ i j : Fin n, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) K P) := by rfl

@[simp, grind =] theorem isCenteredUnitVarSubgaussianSymmMatrix_iff {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {K : ℝ≥0} :
    IsCenteredUnitVarSubgaussianSymmMatrix A P K ↔
      (∀ ω, (A ω).IsSymm) ∧ (∀ i j : Fin n, Measurable fun ω ↦ A ω i j) ∧
      iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P ∧
      (∀ i j : Fin n, i ≤ j → ∫ ω, A ω i j ∂P = 0) ∧
      (∀ i j : Fin n, i ≤ j → ∫ ω, (A ω i j) ^ 2 ∂P = 1) ∧
      (∀ i j : Fin n, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) K P) := by rfl

/-- Every entry `A ω i j` is centered, unit-variance, and `K`-sub-Gaussian. -/
theorem IsCenteredUnitVarSubgaussianSymmMatrix.entry_props {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {K : ℝ≥0}
    (hA : IsCenteredUnitVarSubgaussianSymmMatrix A P K) (i j : Fin n) :
    ∫ ω, A ω i j ∂P = 0 ∧ ∫ ω, (A ω i j) ^ 2 ∂P = 1 ∧
      HasSubgaussianMGF (fun ω ↦ A ω i j) K P := by
  rcases le_total i j with hij | hji
  · exact ⟨hA.2.2.2.1 i j hij, hA.2.2.2.2.1 i j hij, hA.2.2.2.2.2 i j hij⟩
  · simp_rw [(hA.1 _).apply j i]
    exact ⟨hA.2.2.2.1 j i hji, hA.2.2.2.2.1 j i hji, hA.2.2.2.2.2 j i hji⟩

/-- Positive `[Nontrivial]` witness on `Matrix (Fin 2) (Fin 2) ℝ` for
`IsCenteredUnitVarSubgaussianSymmMatrix` with `K = 1`. -/
theorem exists_isCenteredUnitVarSubgaussianSymmMatrix_fin_two :
    ∃ (P : Measure ({ij : Fin 2 × Fin 2 // ij.1 ≤ ij.2} → ℝ)) (_ : IsProbabilityMeasure P)
      (A : ({ij : Fin 2 × Fin 2 // ij.1 ≤ ij.2} → ℝ) → Matrix (Fin 2) (Fin 2) ℝ),
      IsCenteredUnitVarSubgaussianSymmMatrix A P 1 := by
  let UT := {ij : Fin 2 × Fin 2 // ij.1 ≤ ij.2}
  let P : Measure (UT → ℝ) := Measure.pi fun _ : UT ↦ gaussianReal 0 1
  let A : (UT → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩
  have ha_le (u : UT → ℝ) {i j : Fin 2} (h : i ≤ j) : A u i j = u ⟨(i, j), h⟩ := by
    simp [A, h]
  have ha_ge (u : UT → ℝ) {i j : Fin 2} (h : j ≤ i) : A u i j = u ⟨(j, i), h⟩ := by
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [A]
    · simp [A, not_le.mpr hlt]
  have hsubg_id : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
      fun t ↦ by rw [mgf_id_gaussianReal]; dsimp only; rw [zero_mul, zero_add]⟩
  have hvar_id : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv : variance (fun x : ℝ ↦ x) (gaussianReal 0 1) = (1 : ℝ≥0) :=
      variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  refine ⟨P, inferInstance, A, fun u ↦ ?_, fun i j ↦ ?_, ?_, fun i j hij ↦ ?_,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · ext i j; simp only [Matrix.transpose_apply]
    rcases le_total i j with hij | hji
    · rw [ha_le u hij, ha_ge u hij]
    · rw [ha_le u hji, ha_ge u hji]
  · rcases le_total i j with hij | hji
    · simpa only [ha_le _ hij] using measurable_pi_apply (⟨(i, j), hij⟩ : UT)
    · simpa only [ha_ge _ hji] using measurable_pi_apply (⟨(j, i), hji⟩ : UT)
  · rw [show (fun (p : UT) (u : UT → ℝ) ↦ A u p.1.1 p.1.2) = fun p u ↦ u p from
      funext fun p ↦ funext fun u ↦ ha_le u p.2]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · have mp := measurePreserving_eval (fun _ : UT ↦ gaussianReal 0 1) ⟨(i, j), hij⟩
    have hmap :=
      MeasureTheory.integral_map (μ := P) mp.measurable.aemeasurable aestronglyMeasurable_id
    dsimp only [id_eq] at hmap
    rw [mp.map_eq, integral_id_gaussianReal] at hmap
    simpa only [ha_le _ hij] using hmap.symm
  · have mp := measurePreserving_eval (fun _ : UT ↦ gaussianReal 0 1) ⟨(i, j), hij⟩
    have hmap := MeasureTheory.integral_map (μ := P) mp.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable
    rw [mp.map_eq, hvar_id] at hmap
    simpa only [ha_le _ hij] using hmap.symm
  · have mp := measurePreserving_eval (fun _ : UT ↦ gaussianReal 0 1) ⟨(i, j), hij⟩
    rw [show (fun u : UT → ℝ ↦ A u i j) = id ∘ fun u ↦ u ⟨(i, j), hij⟩ from
      funext fun u ↦ ha_le u hij]
    exact HasSubgaussianMGF.of_map mp.measurable.aemeasurable (by rwa [mp.map_eq])

/-- Negative `[Nontrivial]` witness on `Matrix (Fin 2) (Fin 2) ℝ`: the identically zero matrix
fails `IsCenteredUnitVarSubgaussianSymmMatrix` for every `K`. -/
theorem not_isCenteredUnitVarSubgaussianSymmMatrix_zero_fin_two (K : ℝ≥0) :
    ¬ IsCenteredUnitVarSubgaussianSymmMatrix
      (fun _ : Unit ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) (Measure.dirac ()) K := by
  intro h; have h1 := h.2.2.2.2.1 0 0 le_rfl; simp at h1

private lemma l2_opNorm_map_ofReal (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  apply le_antisymm
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofReal)).opNorm_le_bound
      (norm_nonneg M) fun z ↦ ?_
    let zRe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
    let zIm : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
    have hz_sq : ‖z‖ ^ 2 = ‖zRe‖ ^ 2 + ‖zIm‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [zRe, zIm, Real.norm_eq_abs, sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hMz_sq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofReal) z‖ ^ 2 =
        ‖M.toEuclideanLin zRe‖ ^ 2 + ‖M.toEuclideanLin zIm‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoord : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofReal) z).ofLp k =
          ((M.toEuclideanLin zRe).ofLp k : ℂ) +
            Complex.I * ((M.toEuclideanLin zIm).ofLp k : ℂ) := by
        simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.map_apply, zRe, zIm]
        apply Complex.ext <;> simp [Complex.re_sum, Complex.mul_re, Complex.im_sum, Complex.mul_im]
      rw [hcoord, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Real.norm_eq_abs, sq]
    have h1 : ‖M.toEuclideanLin zRe‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖zRe‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec zRe) 2
    have h2 : ‖M.toEuclideanLin zIm‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖zIm‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec zIm) 2
    have hle_sq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofReal) z‖ ^ 2 ≤
        (‖M‖ * ‖z‖) ^ 2 := by rw [hMz_sq, mul_pow, hz_sq, mul_add]; linarith
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg M) (norm_nonneg z))
      (by simpa [sq] using hle_sq)
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).opNorm_le_bound
      (norm_nonneg (M.map Complex.ofReal)) fun x ↦ ?_
    let xC : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ (x.ofLp j : ℂ)
    have hxC_norm : ‖xC‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [xC]
    have hMxC_norm : ‖(M.map Complex.ofReal).toEuclideanLin xC‖ = ‖M.toEuclideanLin x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show ((M.map Complex.ofReal).toEuclideanLin xC).ofLp k =
          ((M.toEuclideanLin x).ofLp k : ℂ) by
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, xC], Complex.norm_real]
    rw [Matrix.toEuclideanCLM_apply, ← hMxC_norm, ← hxC_norm]
    exact (M.map Complex.ofReal).l2_opNorm_mulVec xC

/-- **High-probability Euclidean operator-norm bound for real symmetric sub-Gaussian matrices.** -/
theorem measureReal_l2_opNorm_real_symm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {K : ℝ≥0} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hsym : ∀ ω, (A ω).IsSymm) (hmeas : ∀ i j : Fin n, Measurable fun ω ↦ A ω i j)
    (hindep : iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.1.1 p.1.2) P)
    (hsubG : ∀ i j : Fin n, i ≤ j → HasSubgaussianMGF (fun ω ↦ A ω i j) K P) :
    P.real {ω | 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖} ≤ 2 * Real.exp (-(n : ℝ)) := by
  let AC : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦ (A ω).map Complex.ofReal
  let c_v : ℝ :=
    (n : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |∫ ω, ‖AC ω i j‖ ^ 2 ∂P - (n : ℝ)⁻¹|
  have hW : IsSubgaussianWignerMatrix AC P K c_v := by
    rw [isSubgaussianWignerMatrix_def]
    refine ⟨fun ω ↦ Matrix.ext fun i j ↦ ?_, fun i j ↦ Complex.continuous_ofReal.measurable.comp
      (hmeas i j),
      hindep.comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.continuous_ofReal.measurable),
      fun i j _ ↦ ?_, fun i j hij ↦ by simpa [AC] using hsubG i j hij, fun i j _ ↦ ?_, fun i ↦ ?_⟩
    · simp only [AC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]; exact congrArg Complex.ofReal ((hsym ω).apply i j)
    · rw [show (fun ω ↦ (AC ω i j).im) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [AC]]
      exact indepFun_const_right _ 0
    · rw [show (fun ω ↦ (AC ω i j).im) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [AC]]
      exact (HasSubgaussianMGF.fun_zero (μ := P)).mono (zero_le : 0 ≤ K)
    · rcases eq_or_ne n 0 with rfl | hn
      · exact Fin.elim0 i
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        dsimp [c_v]; rw [mul_div_cancel_left₀ _ hn_pos.ne']
        exact Finset.single_le_sum (f := fun k : Fin n ↦
          ∑ j ∈ Finset.univ.erase k, |∫ ω, ‖AC ω k j‖ ^ 2 ∂P - (n : ℝ)⁻¹|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hbound := hW.measureReal_l2_opNorm_gt_le
  rwa [show {ω | 12 * Real.sqrt ((K : ℝ) * n) < ‖AC ω‖} =
    {ω | 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖} by ext ω; simp [AC, l2_opNorm_map_ofReal]] at hbound

private lemma exists_finset_card_div_two_sum_sq_ge {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ I : Finset (Fin n), I.card = n / 2 ∧ (1 / 3 : ℝ) ≤ ∑ i ∈ I, (v.ofLp i) ^ 2 := by
  let m : ℕ := n / 2
  have hm_pos : 1 ≤ m := by omega
  have hmn : m ≤ n := Nat.div_le_self n 2
  let Pset : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
  have hP_card : Pset.card = n.choose m := by simp [Pset, Finset.card_powersetCard]
  have hP_ne : Pset.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    (Nat.choose_pos hmn).ne' (by rw [← hP_card, hemp]; simp)
  have hsum_v : ∑ i : Fin n, (v.ofLp i) ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
  have hdouble : ∑ I ∈ Pset, ∑ i ∈ I, (v.ofLp i) ^ 2 = ((n - 1).choose (m - 1) : ℝ) := by
    have hswap : ∑ I ∈ Pset, ∑ i ∈ I, (v.ofLp i) ^ 2 =
        ∑ i : Fin n, ∑ _I ∈ Pset.filter (fun I ↦ i ∈ I), (v.ofLp i) ^ 2 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ ↦ by rw [← Finset.sum_filter]; congr 1; ext i; simp
    have hfiber (i : Fin n) : (Pset.filter fun I ↦ i ∈ I).card = (n - 1).choose (m - 1) := by
      rw [show (Pset.filter fun I ↦ i ∈ I) =
        ((Finset.univ : Finset (Fin n)).powersetCard m).filter (({i} : Finset (Fin n)) ⊆ ·) by
          ext I; simp [Pset],
        Finset.card_filter_powersetCard_subset ({i} : Finset (Fin n)) Finset.univ m
          (Finset.subset_univ _) (by simpa using hm_pos)]; simp
    rw [hswap, show ∑ i : Fin n, ∑ _I ∈ Pset.filter (fun I ↦ i ∈ I), (v.ofLp i) ^ 2 =
      ((n - 1).choose (m - 1) : ℝ) * ∑ i : Fin n, (v.ofLp i) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_const, hfiber i, nsmul_eq_mul], hsum_v, mul_one]
  obtain ⟨I, hI_mem, hI_max⟩ := Pset.exists_max_image (fun I ↦ ∑ i ∈ I, (v.ofLp i) ^ 2) hP_ne
  refine ⟨I, (Finset.mem_powersetCard.mp hI_mem).2, ?_⟩
  have havg : ((n - 1).choose (m - 1) : ℝ) ≤ (n.choose m : ℝ) * ∑ i ∈ I, (v.ofLp i) ^ 2 := by
    rw [← hdouble, ← hP_card]
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun J hJ ↦ hI_max J hJ
  have hident : (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) = (m : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast (by
      have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
      rwa [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega, mul_comm (n.choose m) m] at h)
  have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hm_ge : (1 / 3 : ℝ) * n ≤ m := by
    have h3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show n ≤ 3 * m by dsimp [m]; omega)
    linarith
  have hmul_n := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg n)
  rw [hident] at hmul_n
  have hdiv : (m : ℝ) ≤ (n : ℝ) * ∑ i ∈ I, (v.ofLp i) ^ 2 := by nlinarith [hchoose_pos]
  nlinarith [show (0 : ℝ) < n by positivity]

private lemma lintegral_exp_neg_twelve_sq_add_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ} {K : ℝ≥0} (hK : 0 < K)
    (hmeas : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) (hvar : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂P = 1)
    (hsubG : ∀ i, HasSubgaussianMGF (Z i) K P)
    {w : ι → ℝ} (hw_lo : (1 / 3 : ℝ) ≤ ∑ i, (w i) ^ 2) (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-12 * ((∑ i, w i * Z i ω) + s) ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * (9 / (2048 * ((K : ℝ) ^ 2 + 1)))))) := by
  let X : Ω → ℝ := fun ω ↦ ∑ i, w i * Z i ω
  have hX_meas : Measurable X :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hmeas i)
  let σ2 : ℝ := ∑ i, (w i) ^ 2
  have hσ2_pos : 0 < σ2 := by dsimp [σ2]; linarith
  let σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2_pos.le
  let c_sum : ℝ≥0 := ∑ i : ι, NNReal.mk ((w i) ^ 2) (sq_nonneg (w i)) * K
  have hX_subG : HasSubgaussianMGF X c_sum P := HasSubgaussianMGF.sum_of_iIndepFun
    (hindep.comp (fun i z ↦ w i * z) fun i ↦ measurable_const.mul measurable_id)
    (fun i _ ↦ (hsubG i).const_mul (w i))
  have hX_int : Integrable X P := hX_subG.integrable
  have hX_lp4 : MemLp X 4 P := by simpa using hX_subG.memLp 4
  have hX_lp2 : MemLp X 2 P := by simpa using hX_subG.memLp 2
  have hX_mean : ∫ ω, X ω ∂P = 0 := by
    change ∫ ω, (∑ i : ι, w i * Z i ω) ∂P = 0
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hsubG i).integrable.const_mul (w i)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean i, mul_zero]
  have hX_sq : ∫ ω, (X ω) ^ 2 ∂P = σ2 := by
    rw [← variance_of_integral_eq_zero hX_meas.aemeasurable hX_mean,
      show X = ∑ i ∈ (Finset.univ : Finset ι), fun ω ↦ w i * Z i ω from
        funext fun ω ↦ (Finset.sum_apply ω Finset.univ fun i ω' ↦ w i * Z i ω').symm,
      IndepFun.variance_sum (fun i _ ↦ ((hsubG i).const_mul (w i)).memLp 2)
        (fun i _ j _ hij ↦ (hindep.indepFun hij).comp (by fun_prop) (by fun_prop))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm_i : ∫ ω, w i * Z i ω ∂P = 0 := by rw [integral_const_mul, hmean i, mul_zero]
    rw [variance_of_integral_eq_zero ((hmeas i).const_mul (w i)).aemeasurable hm_i,
      show (fun ω ↦ (w i * Z i ω) ^ 2) = fun ω ↦ (w i) ^ 2 * (Z i ω) ^ 2 from
        funext fun _ ↦ by ring, integral_const_mul, hvar i, mul_one]
  have hX_pow4 : ∫ ω, (X ω) ^ 4 ∂P ≤ 16 * (K : ℝ) ^ 2 * σ ^ 4 := by
    let s_proxy : ℝ := 2 * Real.sqrt ((K : ℝ) * σ2)
    have hc_eq : c_sum = Real.toNNReal (s_proxy ^ 2 / 4) := by
      apply NNReal.eq
      rw [show s_proxy ^ 2 / 4 = (K : ℝ) * σ2 by
        dsimp [s_proxy]; rw [mul_pow, Real.sq_sqrt (mul_nonneg K.coe_nonneg hσ2_pos.le)]; ring,
        Real.coe_toNNReal _ (mul_nonneg K.coe_nonneg hσ2_pos.le)]
      simp only [c_sum, σ2, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul,
        mul_comm]
    have hX_subG' : HasSubgaussianMGF X (Real.toNNReal (s_proxy ^ 2 / 4)) P := hc_eq ▸ hX_subG
    have hmom := hX_subG'.rpow_integral_abs_rpow_le_hoeffdingMomentConst
      (by positivity : 0 ≤ s_proxy) (p := 4) (by norm_num)
    rw [hoeffdingMomentConst_four, Real.one_rpow, one_mul] at hmom
    have hint_nn : 0 ≤ ∫ ω, |X ω| ^ (4 : ℝ) ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 4
    have hpow4 := pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _) hmom 4
    have hlhs : ((∫ ω, |X ω| ^ (4 : ℝ) ∂P) ^ (1 / (4 : ℝ))) ^ 4 = ∫ ω, (X ω) ^ 4 ∂P := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hint_nn]; norm_num
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only
      calc |X ω| ^ (4 : ℕ) = (|X ω| ^ 2) ^ 2 := by ring
        _ = ((X ω) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (X ω) ^ (4 : ℕ) := by ring
    have hrhs : s_proxy ^ 4 = 16 * (K : ℝ) ^ 2 * σ ^ 4 := by
      have hs2 : s_proxy ^ 2 = 4 * (K : ℝ) * σ ^ 2 := by
        dsimp [s_proxy]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg K.coe_nonneg hσ2_pos.le), hσ_sq]; ring
      calc s_proxy ^ 4 = (s_proxy ^ 2) ^ 2 := by ring
        _ = 16 * (K : ℝ) ^ 2 * σ ^ 4 := by rw [hs2]; ring
    rwa [hlhs, hrhs] at hpow4
  let p₀ : ℝ := 9 / (2048 * ((K : ℝ) ^ 2 + 1))
  have hp_ge : p₀ ≤ P.real {ω | (1 / 12 : ℝ) ≤ (X ω + s) ^ 2} := by
    by_cases hs_le : |s| ≤ 2 * σ
    · let Y : Ω → ℝ := fun ω ↦ X ω + s
      have hY_lp4 : MemLp Y 4 P := hX_lp4.add (memLp_const s)
      have hY_sq : ∫ ω, (Y ω) ^ 2 ∂P = σ2 + s ^ 2 := by
        have hX2_int : Integrable (fun ω ↦ (X ω) ^ 2) P := hX_lp2.integrable_sq
        have hlin_int : Integrable (fun ω ↦ (X ω) ^ 2 + 2 * s * X ω) P :=
          hX2_int.add (hX_int.const_mul (2 * s))
        have h1 : ∫ ω, (Y ω) ^ 2 ∂P =
            (∫ ω, ((X ω) ^ 2 + 2 * s * X ω) ∂P) + ∫ _ω, s ^ 2 ∂P := by
          rw [← integral_add hlin_int (integrable_const (s ^ 2))]
          exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp [Y]; ring)
        have h2 : ∫ ω, ((X ω) ^ 2 + 2 * s * X ω) ∂P =
            (∫ ω, (X ω) ^ 2 ∂P) + ∫ ω, 2 * s * X ω ∂P := by
          rw [← integral_add hX2_int (hX_int.const_mul (2 * s))]
        rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
          hX_mean, hX_sq]; ring
      have hY_pow4 : ∫ ω, (Y ω) ^ 4 ∂P ≤ 128 * ((K : ℝ) ^ 2 + 1) * σ ^ 4 := by
        have habs4 : ∀ a : ℝ, |a| ^ 4 = a ^ 4 := fun a ↦ by
          rw [show |a| ^ 4 = (|a| ^ 2) ^ 2 by ring, sq_abs]; ring
        have hX4_int : Integrable (fun ω ↦ (X ω) ^ 4) P := by
          simpa [Real.norm_eq_abs, habs4] using hX_lp4.integrable_norm_pow (by norm_num : 4 ≠ 0)
        have hY4_int : Integrable (fun ω ↦ (Y ω) ^ 4) P := by
          simpa [Real.norm_eq_abs, habs4] using hY_lp4.integrable_norm_pow (by norm_num : 4 ≠ 0)
        have hint_le : ∫ ω, (Y ω) ^ 4 ∂P ≤ ∫ ω, (8 * (X ω) ^ 4 + 8 * s ^ 4) ∂P :=
          integral_mono hY4_int ((hX4_int.const_mul 8).add (integrable_const _)) fun ω ↦ by
            dsimp [Y]; nlinarith [sq_nonneg ((X ω - s) ^ 2), sq_nonneg ((X ω) ^ 2 - s ^ 2)]
        rw [integral_add (hX4_int.const_mul 8) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
        have h1 := pow_le_pow_left₀ (abs_nonneg s) hs_le 2
        rw [sq_abs, mul_pow] at h1
        have hs4 : s ^ 4 ≤ 16 * σ ^ 4 := by nlinarith [sq_nonneg (s ^ 2), sq_nonneg (σ ^ 2)]
        nlinarith [hX_pow4]
      have hpz := sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_ge_mul_integral_pow_four
        (μ := P) (hX_meas.add_const s) hY_lp4 (θ := 1 / 4) (by norm_num) (by norm_num)
      have hmeas_mono : P.real {ω | (1 / 4 : ℝ) * ∫ ω', (Y ω') ^ 2 ∂P ≤ (Y ω) ^ 2} ≤
          P.real {ω | (1 / 12 : ℝ) ≤ (X ω + s) ^ 2} :=
        measureReal_mono (fun ω hω ↦ by
          simp only [mem_ofPred_eq, hY_sq] at hω ⊢; dsimp [Y] at hω; linarith [hw_lo, sq_nonneg s])
          (measure_ne_top P _)
      have hσ2_ge : σ ^ 4 ≤ (∫ ω, (Y ω) ^ 2 ∂P) ^ 2 := by
        rw [hY_sq, ← hσ_sq]; nlinarith [sq_nonneg s, sq_nonneg σ]
      have hlhs : (9 / 16 : ℝ) * σ ^ 4 ≤
          P.real {ω | (1 / 12 : ℝ) ≤ (X ω + s) ^ 2} * (128 * ((K : ℝ) ^ 2 + 1) * σ ^ 4) :=
        calc (9 / 16 : ℝ) * σ ^ 4 = (1 - 1 / 4 : ℝ) ^ 2 * σ ^ 4 := by norm_num
          _ ≤ (1 - 1 / 4 : ℝ) ^ 2 * (∫ ω, (Y ω) ^ 2 ∂P) ^ 2 := by gcongr
          _ ≤ P.real {ω | (1 / 4 : ℝ) * ∫ ω', (Y ω') ^ 2 ∂P ≤ (Y ω) ^ 2} * ∫ ω, (Y ω) ^ 4 ∂P := hpz
          _ ≤ _ := mul_le_mul hmeas_mono hY_pow4
                (integral_nonneg fun _ ↦ by positivity) measureReal_nonneg
      rw [show p₀ = 9 / (2048 * ((K : ℝ) ^ 2 + 1)) from rfl, div_le_iff₀ (by positivity)]
      nlinarith [pow_pos hσ_pos 4]
    · push Not at hs_le
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω ↦ sq_nonneg (X ω)) hX_lp2.integrable_sq ((9 / 4 : ℝ) * σ2)
      rw [hX_sq] at hmarkov
      have htail_le : P.real {ω | (9 / 4 : ℝ) * σ2 ≤ (X ω) ^ 2} ≤ 4 / 9 := by nlinarith [hσ2_pos]
      have hmeas_big : MeasurableSet {ω | (9 / 4 : ℝ) * σ2 ≤ (X ω) ^ 2} :=
        measurableSet_le measurable_const (hX_meas.pow_const 2)
      have hcompl_sub : {ω | (9 / 4 : ℝ) * σ2 ≤ (X ω) ^ 2}ᶜ ⊆
          {ω | (1 / 12 : ℝ) ≤ (X ω + s) ^ 2} := fun ω hω ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
        have habs_lt : |X ω| < (3 / 2 : ℝ) * σ := by
          by_contra hge; push Not at hge
          have hsq := pow_le_pow_left₀ (by positivity) hge 2
          rw [sq_abs, mul_pow, hσ_sq] at hsq; linarith
        have htri := abs_sub_abs_le_abs_sub s (-X ω)
        rw [abs_neg, sub_neg_eq_add, add_comm] at htri
        have hsq := pow_le_pow_left₀ (by positivity) (by linarith : σ / 2 ≤ |X ω + s|) 2
        rw [sq_abs, div_pow, hσ_sq] at hsq; linarith [hw_lo]
      have hcompl_ge : (5 / 9 : ℝ) ≤ P.real {ω | (1 / 12 : ℝ) ≤ (X ω + s) ^ 2} := by
        linarith [probReal_compl_eq_one_sub (μ := P) hmeas_big,
          measureReal_mono hcompl_sub (measure_ne_top P _)]
      exact (show p₀ ≤ 5 / 9 by
        dsimp [p₀]; rw [div_le_iff₀ (by positivity)]; linarith [sq_nonneg (K : ℝ)]).trans hcompl_ge
  let E_good : Set Ω := {ω | (1 / 12 : ℝ) ≤ (X ω + s) ^ 2}
  have hE_meas : MeasurableSet E_good :=
    measurableSet_le measurable_const ((hX_meas.add_const s).pow_const 2)
  have hE_compl_le : P.real E_goodᶜ ≤ 1 - p₀ := by rw [probReal_compl_eq_one_sub hE_meas]; linarith
  have hsub_nn : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hpt_exp : ∀ ω, ENNReal.ofReal (Real.exp (-12 * (X ω + s) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-1)) + ENNReal.ofReal (1 - Real.exp (-1)) * E_goodᶜ.indicator 1 ω :=
    fun ω ↦ by
      by_cases hω : ω ∈ E_good
      · have hnmem : ω ∉ E_goodᶜ := fun hc ↦ hc hω
        simp only [hnmem, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
        have hge : (1 / 12 : ℝ) ≤ (X ω + s) ^ 2 := hω
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
      · rw [indicator_of_mem (hω : ω ∈ E_goodᶜ), Pi.one_apply, mul_one,
          ← ENNReal.ofReal_add (Real.exp_nonneg _) hsub_nn,
          show Real.exp (-1) + (1 - Real.exp (-1)) = 1 by ring]
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (X ω + s)]))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-12 * (X ω + s) ^ 2)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-1)) +
          ENNReal.ofReal (1 - Real.exp (-1)) * E_goodᶜ.indicator 1 ω) ∂P := lintegral_mono hpt_exp
    _ = ENNReal.ofReal (Real.exp (-1)) + ENNReal.ofReal (1 - Real.exp (-1)) * P E_goodᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (measurable_one.indicator hE_meas.compl),
          lintegral_indicator_one hE_meas.compl]
    _ = ENNReal.ofReal (Real.exp (-1) + (1 - Real.exp (-1)) * P.real E_goodᶜ) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P E_goodᶜ), ← Measure.real_def,
          ← ENNReal.ofReal_mul hsub_nn,
          ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg hsub_nn measureReal_nonneg)]
    _ ≤ ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * p₀))) := ENNReal.ofReal_le_ofReal <| by
        linarith [show Real.exp (-1) + (1 - Real.exp (-1)) * P.real E_goodᶜ ≤
            1 - (1 - Real.exp (-1)) * p₀ by nlinarith [hE_compl_le],
          Real.add_one_le_exp (-((1 - Real.exp (-1)) * p₀))]

/-- **Pointwise affine small-ball bound for real symmetric sub-Gaussian matrices**: for any
`n ≥ 2`, unit vector `v : EuclideanSpace ℝ (Fin n)`, shift `lam : ℝ`, and target vector
`w : EuclideanSpace ℝ (Fin n)`, with `q₀ = (1 - e⁻¹) * (9 / (2048 * (K ^ 2 + 1)))`,
`P.real {ω | ‖(A ω - lam • 1).toEuclideanLin v - w‖ ≤ √(q₀ / 48) * √n} ≤ exp (-(q₀ / 4) * n)`. -/
theorem measureReal_norm_sub_smul_one_mulVec_sub_le_of_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ≥0} (hK : 0 < K)
    (hA : IsCenteredUnitVarSubgaussianSymmMatrix A P K)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    let q₀ := (1 - Real.exp (-1)) * (9 / (2048 * ((K : ℝ) ^ 2 + 1)))
    P.real {ω |
      ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - w‖ ≤
        Real.sqrt (q₀ / 48) * Real.sqrt n} ≤
      Real.exp (-(q₀ / 4) * n) := by
  intro q₀
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    have : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  obtain ⟨I, hI_card, hI_sq⟩ := exists_finset_card_div_two_sum_sq_ge hn hv
  let J : Finset (Fin n) := Iᶜ
  let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
  let Z : UT → Ω → ℝ := fun p ω ↦ A ω p.1.1 p.1.2
  have hZ_meas : ∀ p : UT, Measurable (Z p) := fun p ↦ hA.2.1 p.1.1 p.1.2
  have hZ_indep : iIndepFun Z P := hA.2.2.1
  let upPair : Fin n → Fin n → UT := fun a b ↦
    if h : a ≤ b then ⟨(a, b), h⟩ else ⟨(b, a), le_of_not_ge h⟩
  have hZ_up (a b : Fin n) (ω : Ω) : Z (upPair a b) ω = A ω a b := by
    dsimp [upPair, Z]; split_ifs with h
    · rfl
    · exact (hA.1 ω).apply a b
  let S_compl : Finset UT := Finset.univ.filter fun p : UT ↦ p.1.1 ∈ J ∧ p.1.2 ∈ J
  let S_bip : Finset UT :=
    Finset.univ.filter fun p : UT ↦ (p.1.1 ∈ J ∧ p.1.2 ∈ I) ∨ (p.1.1 ∈ I ∧ p.1.2 ∈ J)
  have hdisj_cb : Disjoint S_compl S_bip := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S_compl, S_bip, J, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl] at hp1 hp2
    rcases hp2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hp1.2 h2
    · exact hp1.1 h1
  let X_compl : Ω → (↥S_compl → ℝ) := fun ω p ↦ Z p.1 ω
  let Y_bip : Ω → (↥S_bip → ℝ) := fun ω p ↦ Z p.1 ω
  have hX_meas : Measurable X_compl := Measurable.of_eval fun p : ↥S_compl ↦ hZ_meas p.1
  have hY_meas : Measurable Y_bip := Measurable.of_eval fun p : ↥S_bip ↦ hZ_meas p.1
  have hXY_indep : IndepFun X_compl Y_bip P :=
    hZ_indep.indepFun_finset S_compl S_bip hdisj_cb hZ_meas
  have hmem_compl {a b : Fin n} (ha : a ∈ J) (hb : b ∈ J) : upPair a b ∈ S_compl := by
    simp only [S_compl, Finset.mem_filter, Finset.mem_univ, true_and, upPair]
    split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have hmem_bip {j i : Fin n} (hj : j ∈ J) (hi : i ∈ I) : upPair j i ∈ S_bip := by
    simp only [S_bip, Finset.mem_filter, Finset.mem_univ, true_and, upPair]
    split_ifs
    · exact Or.inl ⟨hj, hi⟩
    · exact Or.inr ⟨hi, hj⟩
  let τ : ℝ := Real.sqrt (q₀ / 48)
  let shiftOf : (↥S_compl → ℝ) → ↥J → ℝ := fun xc j ↦
    (∑ i : ↥J, xc ⟨upPair j.1 i.1, hmem_compl j.2 i.2⟩ * v.ofLp i.1) -
      lam * v.ofLp j.1 - w.ofLp j.1
  let rowSumOf : (↥S_bip → ℝ) → ↥J → ℝ := fun yb j ↦
    ∑ i : ↥I, yb ⟨upPair j.1 i.1, hmem_bip j.2 i.2⟩ * v.ofLp i.1
  let S_event : Set ((↥S_compl → ℝ) × (↥S_bip → ℝ)) :=
    {xy | ∑ j : ↥J, (rowSumOf xy.2 j + shiftOf xy.1 j) ^ 2 ≤ (τ * Real.sqrt n) ^ 2}
  have hS_meas : MeasurableSet S_event := by
    refine measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦ ?_) measurable_const
    refine Measurable.pow_const (Measurable.add ?_ ?_) 2
    · exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply _).comp measurable_snd).mul measurable_const
    · refine Measurable.sub (Measurable.sub ?_ measurable_const) measurable_const
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply _).comp measurable_fst).mul measurable_const
  have hsub_event :
      {ω | ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - w‖ ≤
          τ * Real.sqrt n} ⊆
        {ω | X_compl ω ∈ (Set.univ : Set (↥S_compl → ℝ)) ∧ (X_compl ω, Y_bip ω) ∈ S_event} := by
    intro ω hω; refine ⟨trivial, ?_⟩
    simp only [mem_ofPred_eq] at hω
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hω 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    change ∑ j : ↥J, (rowSumOf (Y_bip ω) j + shiftOf (X_compl ω) j) ^ 2 ≤ (τ * Real.sqrt n) ^ 2
    have hlhs_eq :
        (∑ j : ↥J, (rowSumOf (Y_bip ω) j + shiftOf (X_compl ω) j) ^ 2) =
          ∑ j ∈ J, ((∑ i ∈ I, A ω j i * v.ofLp i) +
            ((∑ i ∈ J, A ω j i * v.ofLp i) - lam * v.ofLp j - w.ofLp j)) ^ 2 := by
      rw [← Finset.sum_coe_sort J]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; congr 1
      · dsimp only [rowSumOf, Y_bip]; rw [← Finset.sum_coe_sort I]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hZ_up]
      · dsimp only [shiftOf, X_compl]; congr 2; rw [← Finset.sum_coe_sort J]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hZ_up]
    rw [hlhs_eq]
    refine le_trans ?_ hsq
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      fun _ _ _ ↦ sq_nonneg _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hcoord :
        ((A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - w).ofLp j =
          (∑ i ∈ I, A ω j i * v.ofLp i) +
            ((∑ i ∈ J, A ω j i * v.ofLp i) - lam * v.ofLp j - w.ofLp j) := by
      rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct]
      have huniv : (∑ i : Fin n, A ω j i * v.ofLp i) =
          (∑ i ∈ I, A ω j i * v.ofLp i) + (∑ i ∈ J, A ω j i * v.ofLp i) := by
        dsimp [J]; rw [← Finset.sum_add_sum_compl I]
      rw [huniv]; ring
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  refine (measureReal_mono hsub_event (measure_ne_top P _)).trans ?_
  refine indepFun_measureReal_and_le hX_meas hY_meas hXY_indep hS_meas MeasurableSet.univ
    (Real.exp_nonneg _) fun xc _ ↦ ?_
  let F : ↥J → Ω → ℝ≥0∞ := fun j ω ↦
    ENNReal.ofReal (Real.exp (-12 * (rowSumOf (Y_bip ω) j + shiftOf xc j) ^ 2))
  have hF_meas : ∀ j : ↥J, Measurable (F j) := fun j ↦ by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    refine measurable_const.mul (Measurable.pow_const (Measurable.add ?_ measurable_const) 2)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hZ_meas _).mul measurable_const
  have hF_indep : iIndepFun F P := by
    let emb : ↥J × ↥I ↪ UT :=
      ⟨fun ji ↦ upPair ji.1.1 ji.2.1, fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq ↦ by
        have hpair :
            (if (j₁.1 : Fin n) ≤ i₁.1 then (j₁.1, i₁.1) else (i₁.1, j₁.1)) =
              (if (j₂.1 : Fin n) ≤ i₂.1 then (j₂.1, i₂.1) else (i₂.1, j₂.1)) := by
          have hval := congrArg Subtype.val heq; dsimp [upPair] at hval
          split_ifs at hval with h1 h2 h2 <;> simpa [h1, h2] using hval
        have hj₁_ni : j₁.1 ∉ I := Finset.mem_compl.mp j₁.2
        have hj₂_ni : j₂.1 ∉ I := Finset.mem_compl.mp j₂.2
        split_ifs at hpair with h1 h2 h2
        · injection hpair with ha hb; exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
        · injection hpair with ha _; exact False.elim (hj₁_ni (ha ▸ i₂.2))
        · injection hpair with ha _; exact False.elim (hj₂_ni (ha.symm ▸ i₁.2))
        · injection hpair with ha hb; exact Prod.ext (Subtype.ext hb) (Subtype.ext ha)⟩
    have hZ_prod : iIndepFun (fun ji : ↥J × ↥I ↦ Z (emb ji)) P := hZ_indep.precomp emb.injective
    have hZ_prod_meas : ∀ ji : ↥J × ↥I, Measurable (Z (emb ji)) := fun ji ↦ hZ_meas (emb ji)
    let rowTuple : ↥J → Ω → (↥I → ℝ) := fun j ω i ↦ Z (emb (j, i)) ω
    have hrow_indep : iIndepFun rowTuple P := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let rowEmb : ∀ j : ↥J, (↥I ↪ ↥J × ↥I) := fun j ↦
        ⟨fun i ↦ (j, i), fun i₁ i₂ h ↦ (Prod.mk.inj h).2⟩
      suffices hind_fin : ∀ (T : Finset ↥J), (∀ j ∈ T, MeasurableSet (sets j)) →
          P (⋂ j ∈ T, rowTuple j ⁻¹' sets j) = ∏ j ∈ T, P (rowTuple j ⁻¹' sets j) from
        hind_fin S hsets
      intro T hT_meas
      induction T using Finset.induction_on with
      | empty => simp
      | insert j₀ s hj₀ ih =>
        have hbi : (⋂ j ∈ insert j₀ s, rowTuple j ⁻¹' sets j) =
            (rowTuple j₀ ⁻¹' sets j₀) ∩ (⋂ j ∈ s, rowTuple j ⁻¹' sets j) := by
          ext ω; simp
        rw [hbi, Finset.prod_insert hj₀]
        have hind_step : IndepFun (rowTuple j₀) (fun ω (j : ↥s) ↦ rowTuple j.1 ω) P := by
          let A₀ : Finset (↥J × ↥I) := Finset.univ.map (rowEmb j₀)
          let B₀ : Finset (↥J × ↥I) := s.biUnion fun j ↦ Finset.univ.map (rowEmb j)
          have hdisj_AB : Disjoint A₀ B₀ := by
            rw [Finset.disjoint_left]; intro x hxA hxB
            rcases Finset.mem_map.mp hxA with ⟨i₁, _, rfl⟩
            rcases Finset.mem_biUnion.mp hxB with ⟨j₂, hj₂s, hx2⟩
            rcases Finset.mem_map.mp hx2 with ⟨i₂, _, heq⟩
            exact hj₀ ((Prod.mk.inj heq).1 ▸ hj₂s)
          have hbase := hZ_prod.indepFun_finset A₀ B₀ hdisj_AB hZ_prod_meas
          let φA : (↥A₀ → ℝ) → (↥I → ℝ) := fun g i ↦
            g ⟨(j₀, i), Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
          let φB : (↥B₀ → ℝ) → (∀ j : ↥s, ↥I → ℝ) := fun g j i ↦
            g ⟨(j.1, i), Finset.mem_biUnion.mpr
              ⟨j.1, j.2, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩
          exact hbase.comp (by fun_prop : Measurable φA) (by fun_prop : Measurable φB)
        have hB_set : MeasurableSet {g : ∀ j : ↥s, ↥I → ℝ | ∀ j : ↥s, g j ∈ sets j.1} := by
          rw [show {g : ∀ j : ↥s, ↥I → ℝ | ∀ j : ↥s, g j ∈ sets j.1} =
              ⋂ j : ↥s, (fun g : ∀ k : ↥s, ↥I → ℝ ↦ g j) ⁻¹' sets j.1 by ext g; simp]
          exact MeasurableSet.iInter fun j ↦
            (hT_meas j.1 (Finset.mem_insert_of_mem j.2)).preimage (measurable_pi_apply j)
        have hinter_s : (⋂ j ∈ s, rowTuple j ⁻¹' sets j) =
            (fun ω (j : ↥s) ↦ rowTuple j.1 ω) ⁻¹'
              {g : ∀ j : ↥s, ↥I → ℝ | ∀ j : ↥s, g j ∈ sets j.1} := by
          ext ω; simp [Subtype.forall]
        rw [hinter_s, hind_step.measure_inter_preimage_eq_mul _ _
            (hT_meas j₀ (Finset.mem_insert_self j₀ s)) hB_set, ← hinter_s]
        congr 1; exact ih fun j hj ↦ hT_meas j (Finset.mem_insert_of_mem hj)
    let ψ : ∀ j : ↥J, (↥I → ℝ) → ℝ≥0∞ := fun j g ↦
      ENNReal.ofReal (Real.exp (-12 * ((∑ i : ↥I, g i * v.ofLp i.1) + shiftOf xc j) ^ 2))
    have hψ_meas : ∀ j : ↥J, Measurable (ψ j) := fun j ↦ by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      refine measurable_const.mul (Measurable.pow_const (Measurable.add ?_ measurable_const) 2)
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).mul measurable_const
    exact hrow_indep.comp ψ hψ_meas
  have hrow_lint (j : ↥J) : ∫⁻ ω, F j ω ∂P ≤ ENNReal.ofReal (Real.exp (-q₀)) := by
    let Zj : ↥I → Ω → ℝ := fun i ω ↦ Z (upPair j.1 i.1) ω
    have hZj_inj : Function.Injective (fun i : ↥I ↦ upPair j.1 i.1) := fun i₁ i₂ heq ↦ by
      have hpair :
          (if (j.1 : Fin n) ≤ i₁.1 then (j.1, i₁.1) else (i₁.1, j.1)) =
            (if (j.1 : Fin n) ≤ i₂.1 then (j.1, i₂.1) else (i₂.1, j.1)) := by
        have hval := congrArg Subtype.val heq; dsimp [upPair] at hval
        split_ifs at hval with h1 h2 h2 <;> simpa [h1, h2] using hval
      have hj_ni : j.1 ∉ I := Finset.mem_compl.mp j.2
      split_ifs at hpair with h1 h2 h2
      · injection hpair with _ hb; exact Subtype.ext hb
      · injection hpair with ha _; exact False.elim (hj_ni (ha ▸ i₂.2))
      · injection hpair with ha _; exact False.elim (hj_ni (ha.symm ▸ i₁.2))
      · injection hpair with ha _; exact Subtype.ext ha
    have hZj_indep : iIndepFun Zj P := hZ_indep.precomp hZj_inj
    have hZj_meas : ∀ i : ↥I, Measurable (Zj i) := fun _ ↦ hZ_meas _
    have hZj_props (i : ↥I) := hA.entry_props j.1 i.1
    have hZj_eq (i : ↥I) : Zj i = fun ω ↦ A ω j.1 i.1 := funext fun ω ↦ hZ_up j.1 i.1 ω
    have hw_lo : (1 / 3 : ℝ) ≤ ∑ i : ↥I, (v.ofLp i.1) ^ 2 := by
      rwa [Finset.sum_coe_sort I (fun i : Fin n ↦ (v.ofLp i) ^ 2)]
    have h1 := lintegral_exp_neg_twelve_sq_add_le hK hZj_meas hZj_indep
      (fun i ↦ by rw [hZj_eq]; exact (hZj_props i).1)
      (fun i ↦ by rw [hZj_eq]; exact (hZj_props i).2.1)
      (fun i ↦ by rw [hZj_eq]; exact (hZj_props i).2.2) hw_lo (shiftOf xc j)
    have hF_eq : F j = fun ω ↦
        ENNReal.ofReal (Real.exp (-12 * ((∑ i : ↥I, v.ofLp i.1 * Zj i ω) + shiftOf xc j) ^ 2)) := by
      ext ω; dsimp only [F, rowSumOf, Y_bip, Zj]
      rw [show (∑ i : ↥I, Z (upPair j.1 i.1) ω * v.ofLp i.1) =
        ∑ i : ↥I, v.ofLp i.1 * Z (upPair j.1 i.1) ω from
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    rwa [hF_eq]
  let G_tot : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp (-12 * ∑ j : ↥J, (rowSumOf (Y_bip ω) j + shiftOf xc j) ^ 2))
  have hfun_prod : G_tot = fun ω ↦ ∏ j ∈ (Finset.univ : Finset ↥J), F j ω := by
    ext ω; dsimp only [G_tot, F]
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  have hG_meas : Measurable G_tot :=
    hfun_prod ▸ Finset.measurable_prod Finset.univ fun j _ ↦ hF_meas j
  have hprod_lint : ∫⁻ ω, G_tot ω ∂P ≤ ENNReal.ofReal (Real.exp (-q₀ * (J.card : ℝ))) := by
    rw [hfun_prod, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hF_indep hF_meas]
    refine (Finset.prod_le_prod fun j _ ↦ hrow_lint j).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 2; ring
  let E_xc : Set Ω := {ω | (xc, Y_bip ω) ∈ S_event}
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hG_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (-12 * (τ * Real.sqrt n) ^ 2)))
  have hsub_exc : E_xc ⊆
      {ω | ENNReal.ofReal (Real.exp (-12 * (τ * Real.sqrt n) ^ 2)) ≤ G_tot ω} := fun ω hω ↦ by
    simp only [E_xc, S_event, G_tot, mem_ofPred_eq] at hω ⊢
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have htau_neg : -12 * (τ * Real.sqrt n) ^ 2 = -(q₀ / 4) * n := by
    dsimp [τ]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hcard_J : (n : ℝ) / 2 ≤ (J.card : ℝ) := by
    have hc : J.card = n - n / 2 := by dsimp [J]; rw [Finset.card_compl, Fintype.card_fin, hI_card]
    have h2r : (n : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast (show n ≤ 2 * J.card by omega)
    linarith
  have h1 : ENNReal.ofReal (Real.exp (-(q₀ / 4) * n)) * P E_xc ≤
      ENNReal.ofReal (Real.exp (-q₀ * (J.card : ℝ))) :=
    calc ENNReal.ofReal (Real.exp (-(q₀ / 4) * n)) * P E_xc
        = ENNReal.ofReal (Real.exp (-12 * (τ * Real.sqrt n) ^ 2)) * P E_xc := by rw [htau_neg]
      _ ≤ ENNReal.ofReal (Real.exp (-12 * (τ * Real.sqrt n) ^ 2)) *
            P {ω | ENNReal.ofReal (Real.exp (-12 * (τ * Real.sqrt n) ^ 2)) ≤ G_tot ω} :=
          mul_le_mul_right (measure_mono hsub_exc) _
      _ ≤ _ := hmarkov.trans hprod_lint
  have hexp_pos : 0 < Real.exp (-(q₀ / 4) * n) := Real.exp_pos _
  have h1_r := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hexp_pos.le,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Measure.real_def] at h1_r
  have hprod_exp : Real.exp (-q₀ * (J.card : ℝ)) ≤
      Real.exp (-(q₀ / 4) * n) * Real.exp (-(q₀ / 4) * n) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hq₀_pos, hcard_J])
  nlinarith [hprod_exp, hexp_pos]

/-- Special case (`w = 0`) of `measureReal_norm_sub_smul_one_mulVec_sub_le_of_unit`: pointwise
small-ball bound for `‖(A ω - lam • 1).toEuclideanLin v‖` at any fixed unit vector `v` (`n ≥ 2`). -/
theorem measureReal_norm_sub_smul_one_mulVec_le_of_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ≥0} (hK : 0 < K)
    (hA : IsCenteredUnitVarSubgaussianSymmMatrix A P K)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (lam : ℝ) :
    let q₀ := (1 - Real.exp (-1)) * (9 / (2048 * ((K : ℝ) ^ 2 + 1)))
    P.real {ω |
      ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
        Real.sqrt (q₀ / 48) * Real.sqrt n} ≤ Real.exp (-(q₀ / 4) * n) := by
  simpa using measureReal_norm_sub_smul_one_mulVec_sub_le_of_unit hn hK hA hv lam 0

private lemma exists_sparse_unit_net {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Net : Finset (EuclideanSpace ℝ (Fin n)), (∀ u ∈ Net, ‖u‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → x ∈ sparseVectors n d →
        ∃ u ∈ Net, ‖x - u‖ ≤ ε) ∧
      (Net.card : ℝ) ≤ (Real.exp 1 * n * (1 + 4 / ε) / d) ^ d := by
  classical
  let Fam : Finset (Finset (Fin n)) :=
    (Finset.range (d + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k
  have hFam_card : (Fam.card : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
    have hle : Fam.card ≤ ∑ k ∈ Finset.range (d + 1), n.choose k :=
      Finset.card_biUnion_le.trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
        simp [Finset.card_powersetCard]
    exact ((Nat.cast_le.mpr hle).trans_eq (Nat.cast_sum _ _)).trans
      (sum_choose_le_exp_mul_div_pow hd hdn)
  have hnet_ex (S : Finset (Fin n)) : ∃ N_S : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ u ∈ N_S, ‖u‖ = 1) ∧ (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
        (∀ i ∉ S, x.ofLp i = 0) → ∃ u ∈ N_S, ‖x - u‖ ≤ ε) ∧
      (N_S.card : ℝ) ≤ (1 + 4 / ε) ^ S.card := by
    obtain ⟨N₀, hN₀_unit, hN₀_cov, hN₀_card⟩ := exists_net_unitSphere_euclidean S.card hε
    let emb := S.orderEmbOfFin rfl
    let lift : EuclideanSpace ℝ (Fin S.card) → EuclideanSpace ℝ (Fin n) := fun z ↦
      WithLp.toLp 2 fun i ↦ ∑ r : Fin S.card, if emb r = i then z.ofLp r else 0
    have hlift_emb (z : EuclideanSpace ℝ (Fin S.card)) (r : Fin S.card) :
        (lift z).ofLp (emb r) = z.ofLp r := by
      simp only [lift, emb.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlift_out (z : EuclideanSpace ℝ (Fin S.card)) {i : Fin n} (hi : i ∉ S) :
        (lift z).ofLp i = 0 := by
      simp only [lift]
      exact Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun (h : emb r = i) ↦
          False.elim (hi (h ▸ Finset.orderEmbOfFin_mem S rfl r))
    have hlift_norm (z : EuclideanSpace ℝ (Fin S.card)) : ‖lift z‖ = ‖z‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hmap : ∑ i ∈ S, ‖(lift z).ofLp i‖ ^ 2 = ∑ r : Fin S.card, ‖z.ofLp r‖ ^ 2 := by
        conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change ‖(lift z).ofLp (emb r)‖ ^ 2 = ‖z.ofLp r‖ ^ 2
        rw [hlift_emb]
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ S),
        Finset.sum_eq_zero fun i hi ↦ by simp [hlift_out z (Finset.mem_sdiff.mp hi).2],
        zero_add, hmap, EuclideanSpace.norm_sq_eq]
    refine ⟨N₀.image lift, fun u hu ↦ ?_, fun x hx hsupp ↦ ?_,
      (Nat.cast_le.mpr Finset.card_image_le).trans hN₀_card⟩
    · rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩; rw [hlift_norm]; exact hN₀_unit z hz
    · let z : EuclideanSpace ℝ (Fin S.card) := WithLp.toLp 2 fun r ↦ x.ofLp (emb r)
      have hxz : lift z = x := by
        apply WithLp.ofLp_injective 2; ext i
        by_cases hi : i ∈ S
        · obtain ⟨r, rfl⟩ : i ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
          exact hlift_emb z r
        · rw [hlift_out z hi, hsupp i hi]
      obtain ⟨w, hw, hzw⟩ := hN₀_cov z (by rw [← hlift_norm, hxz, hx])
      refine ⟨lift w, Finset.mem_image_of_mem lift hw, ?_⟩
      have hsub_eq : x - lift w = lift (z - w) := by
        rw [← hxz]; apply WithLp.ofLp_injective 2; ext i
        simp only [lift, WithLp.ofLp_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      rw [hsub_eq, hlift_norm]; exact hzw
  choose NS hNS_unit hNS_cov hNS_card using hnet_ex
  refine ⟨Fam.biUnion NS, fun u hu ↦ ?_, fun x hx hsparse ↦ ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hu with ⟨S, _, huS⟩; exact hNS_unit S u huS
  · let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x.ofLp i ≠ 0
    have hScard : S.card ≤ d := by exact_mod_cast mem_sparseVectors_iff.mp hsparse
    have hS_mem : S ∈ Fam := Finset.mem_biUnion.mpr ⟨S.card,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hScard),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩
    obtain ⟨u, hu, hxu⟩ := hNS_cov S x hx fun i hi ↦ by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    exact ⟨u, Finset.mem_biUnion.mpr ⟨S, hS_mem, hu⟩, hxu⟩
  · have hbase_ge : (1 : ℝ) ≤ 1 + 4 / ε := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
    have hbi : ((Fam.biUnion NS).card : ℝ) ≤ Fam.card * (1 + 4 / ε) ^ d := by
      refine ((Nat.cast_le.mpr Finset.card_biUnion_le).trans_eq (Nat.cast_sum _ _)).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 + 4 / ε) ^ d) fun S hS ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      rcases Finset.mem_biUnion.mp hS with ⟨k, hk_r, hk_p⟩
      have hcard_le : S.card ≤ d := (Finset.mem_powersetCard.mp hk_p).2 ▸
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_r)
      exact (hNS_card S).trans (pow_le_pow_right₀ hbase_ge hcard_le)
    refine hbi.trans ((mul_le_mul_of_nonneg_right hFam_card (by positivity)).trans_eq ?_)
    rw [← mul_pow]; congr 1; field_simp

private lemma exists_unit_sparse_approx_of_mem_compressibleVectors {n : ℕ} {δ ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ compressibleVectors n δ ρ) :
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧ z ∈ sparseVectors n (Nat.floor (δ * n)) ∧
      ‖x - z‖ ≤ 2 * ρ := by
  obtain ⟨hx1, y, hy, hxy⟩ := mem_compressibleVectors_iff.mp hx
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ y.ofLp i ≠ 0
  have hS_le : (S.card : ℝ) ≤ Nat.floor (δ * n) :=
    Nat.cast_le.mpr (Nat.le_floor (mem_sparseVectors_iff.mp hy))
  let y' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i ∈ S then x.ofLp i else 0
  have hy'_sparse : y' ∈ sparseVectors n (Nat.floor (δ * n)) :=
    toLp_ite_mem_sparseVectors hS_le x.ofLp
  have hxy'_le : ‖x - y'‖ ≤ ρ := by
    refine nonneg_le_nonneg_of_sq_le_sq hρ0 ?_
    have hsq_xy := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    rw [← sq, ← sq, EuclideanSpace.norm_sq_eq]; rw [EuclideanSpace.norm_sq_eq] at hsq_xy
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsq_xy
    by_cases hi : i ∈ S
    · simp only [y', WithLp.ofLp_sub, Pi.sub_apply, hi, ↓reduceIte, sub_self, norm_zero,
        zero_pow two_ne_zero]; positivity
    · have hyi : y.ofLp i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [y', hi, hyi]
  have hy'_upper : ‖y'‖ ≤ 1 := by
    refine nonneg_le_nonneg_of_sq_le_sq zero_le_one ?_
    have hx_sq : ‖x‖ ^ 2 = 1 := by rw [hx1]; norm_num
    rw [← sq, one_mul, ← hx_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp [y', hi]
    · simp only [y', hi, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; positivity
  have hy'_lower : 1 - ρ ≤ ‖y'‖ := by
    have htri : ‖x‖ ≤ ‖x - y'‖ + ‖y'‖ := by simpa [sub_add_cancel] using norm_add_le (x - y') y'
    linarith [hx1]
  have hy'_pos : 0 < ‖y'‖ := by linarith
  refine ⟨‖y'‖⁻¹ • y', ?_, smul_mem_sparseVectors (Nat.cast_nonneg _) _ hy'_sparse, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy'_pos), inv_mul_cancel₀ hy'_pos.ne']
  · have hdiff : y' - ‖y'‖⁻¹ • y' = (‖y'‖ - 1) • (‖y'‖⁻¹ • y') := by
      rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hy'_pos.ne', one_smul]
    have hnorm_diff : ‖y' - ‖y'‖⁻¹ • y'‖ ≤ ρ := by
      rw [hdiff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hy'_pos), inv_mul_cancel₀ hy'_pos.ne', mul_one,
        abs_of_nonpos (by linarith)]
      linarith
    have htri : ‖x - ‖y'‖⁻¹ • y'‖ ≤ ‖x - y'‖ + ‖y' - ‖y'‖⁻¹ • y'‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y') (y' - ‖y'‖⁻¹ • y')
    linarith

/-- **Vershynin's affine invertibility on compressible vectors**: for every `K > 0` and `M > 0`,
there exist `δ, ρ ∈ (0, 1)` and `c₁, c₂ > 0` depending only on `K` and `M` such that for any
`n ≥ 1`, real symmetric `K`-sub-Gaussian centered unit-variance matrix `A`, shift `lam`, and target
vector `w`, the event where `‖A ω - lam • 1‖ ≤ M * √n` and some `v ∈ compressibleVectors n δ ρ`
satisfies `‖(A ω - lam • 1) v - w‖ ≤ c₁ * √n` has probability at most `Real.exp (-c₂ * n)`. -/
theorem exists_compressible_affine_invertibility_of_subgaussian_symm (K : ℝ≥0) (hK : 0 < K)
    {M : ℝ} (hM : 0 < M) :
    ∃ δ > 0, δ < 1 ∧ ∃ ρ > 0, ρ < 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ),
        1 ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
          IsCenteredUnitVarSubgaussianSymmMatrix A P K →
          ∀ (lam : ℝ) (w : EuclideanSpace ℝ (Fin n)),
            P.real {ω | ‖A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ M * Real.sqrt n ∧
              ∃ v ∈ compressibleVectors n δ ρ,
                ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - w‖ ≤
                  c₁ * Real.sqrt n} ≤ Real.exp (-c₂ * n) := by
  let q₀ : ℝ := (1 - Real.exp (-1)) * (9 / (2048 * ((K : ℝ) ^ 2 + 1)))
  have hq₀_pos : 0 < q₀ := by
    have : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    dsimp [q₀]; positivity
  let τ : ℝ := Real.sqrt (q₀ / 48)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  let ε : ℝ := min (1 / 2) (τ / (4 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  let ρ : ℝ := min (1 / 4) (τ / (8 * M))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_lt : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let B : ℝ := 2 * Real.exp 1 * (1 + 4 / ε)
  have hB_gt1 : 1 < B := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h4ε : 0 < 4 / ε := div_pos (by norm_num) hε_pos
    dsimp [B]; nlinarith
  let δ : ℝ := min (1 / 4) ((q₀ / 32) ^ 2 / B)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ_pos, hδ_lt, ρ, hρ_pos, hρ_lt, τ / 2, half_pos hτ_pos, q₀ / 8, by positivity, ?_⟩
  intro Ω _ P _ n _ A hA lam w
  by_cases hδn : δ * n < 1
  · rw [compressibleVectors_eq_empty_of_mul_lt_one hδn hρ_lt]
    simpa using Real.exp_nonneg (-(q₀ / 8) * n)
  · push Not at hδn
    have hn4 : 4 ≤ n := by
      have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
      exact_mod_cast (by nlinarith : (4 : ℝ) ≤ n)
    let d : ℕ := Nat.floor (δ * n)
    have hd1 : 1 ≤ d := Nat.le_floor (by exact_mod_cast hδn)
    have hdn_le : (d : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    have hdn_nat : d ≤ n := by exact_mod_cast hdn_le.trans (by nlinarith [hδ_lt.le] : δ * n ≤ n)
    have hd_half : δ * n / 2 ≤ d := by
      have hd1_r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hlt : δ * n ≤ (d : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (δ * n)).le
      linarith
    obtain ⟨Net, hNet_unit, hNet_cov, hNet_card⟩ := exists_sparse_unit_net hd1 hdn_nat hε_pos
    let bad : EuclideanSpace ℝ (Fin n) → Set Ω := fun u ↦
      {ω | ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u - w‖ ≤ τ * Real.sqrt n}
    have hsub :
        {ω | ‖A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ M * Real.sqrt n ∧
          ∃ v ∈ compressibleVectors n δ ρ,
            ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - w‖ ≤
              (τ / 2) * Real.sqrt n} ⊆ ⋃ u ∈ Net, bad u := by
      rintro ω ⟨hM_op, v, hv_comp, hv_small⟩
      obtain ⟨z, hz1, hz_sp, hvz⟩ :=
        exists_unit_sparse_approx_of_mem_compressibleVectors hρ_pos.le hρ_lt hv_comp
      obtain ⟨u, hu_mem, hzu⟩ := hNet_cov z hz1 hz_sp
      refine Set.mem_iUnion₂.mpr ⟨u, hu_mem, ?_⟩
      simp only [bad, mem_ofPred_eq]
      let Bω := A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)
      have hvu_norm : ‖v - u‖ ≤ 2 * ρ + ε := by
        have htri : ‖v - u‖ ≤ ‖v - z‖ + ‖z - u‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (v - z) (z - u)
        linarith
      have hBvu : ‖Bω.toEuclideanLin (u - v)‖ ≤ (τ / 2) * Real.sqrt n := by
        have hop := Bω.l2_opNorm_mulVec (u - v); rw [norm_sub_rev u v] at hop
        have hprod : ‖Bω‖ * ‖v - u‖ ≤ (M * Real.sqrt n) * (2 * ρ + ε) :=
          mul_le_mul hM_op hvu_norm (norm_nonneg _) (by positivity)
        have h2ρε : M * (2 * ρ + ε) ≤ τ / 2 := by
          have hρ_b : ρ ≤ τ / (8 * M) := min_le_right _ _
          have hε_b : ε ≤ τ / (4 * M) := min_le_right _ _
          have hsum_b : 2 * ρ + ε ≤ τ / (2 * M) := by
            have : 2 * (τ / (8 * M)) + τ / (4 * M) = τ / (2 * M) := by field_simp [hM.ne']; ring
            linarith
          calc M * (2 * ρ + ε) ≤ M * (τ / (2 * M)) := mul_le_mul_of_nonneg_left hsum_b hM.le
            _ = τ / 2 := by field_simp [hM.ne']
        calc ‖Bω.toEuclideanLin (u - v)‖ ≤ (M * Real.sqrt n) * (2 * ρ + ε) := hop.trans hprod
          _ = (M * (2 * ρ + ε)) * Real.sqrt n := by ring
          _ ≤ (τ / 2) * Real.sqrt n := mul_le_mul_of_nonneg_right h2ρε (Real.sqrt_nonneg _)
      have htri : ‖Bω.toEuclideanLin u - w‖ ≤
          ‖Bω.toEuclideanLin v - w‖ + ‖Bω.toEuclideanLin (u - v)‖ := by
        have heq : Bω.toEuclideanLin u - w =
            (Bω.toEuclideanLin v - w) + Bω.toEuclideanLin (u - v) := by
          rw [LinearMap.map_sub (Bω.toEuclideanLin) u v]; abel
        rw [heq]; exact norm_add_le _ _
      change ‖Bω.toEuclideanLin u - w‖ ≤ τ * Real.sqrt n
      change ‖Bω.toEuclideanLin v - w‖ ≤ (τ / 2) * Real.sqrt n at hv_small
      linarith
    have hpt : ∀ u ∈ Net, P.real (bad u) ≤ Real.exp (-(q₀ / 4) * n) := fun u hu ↦
      measureReal_norm_sub_smul_one_mulVec_sub_le_of_unit (by omega) hK hA (hNet_unit u hu) lam w
    have hcard_exp : (Net.card : ℝ) ≤ Real.exp ((q₀ / 8) * n) := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hrat_le : Real.exp 1 * n * (1 + 4 / ε) / d ≤ B / δ := by
        rw [div_le_div_iff₀ hd_pos hδ_pos,
          show Real.exp 1 * n * (1 + 4 / ε) * δ = (B / 2) * (δ * n) by dsimp [B]; ring]
        nlinarith [hd_half, hB_gt1]
      have hBδ_gt1 : 1 < B / δ := by rw [one_lt_div hδ_pos]; linarith [hδ_lt]
      have hpow_le : (Real.exp 1 * n * (1 + 4 / ε) / d) ^ d ≤ (B / δ) ^ d :=
        pow_le_pow_left₀ (by positivity) hrat_le d
      have hexp_eq : (B / δ) ^ d = Real.exp ((d : ℝ) * Real.log (B / δ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (lt_trans zero_lt_one hBδ_gt1)]
      have hlog_bound : δ * Real.log (B / δ) ≤ q₀ / 8 := by
        have hBδ_pos : 0 < B / δ := lt_trans zero_lt_one hBδ_gt1
        have hlog_sqrt : Real.log (B / δ) ≤ 2 * Real.sqrt (B / δ) := by
          linarith [Real.log_sqrt hBδ_pos.le,
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hBδ_pos)]
        have hmul_sqrt : δ * (2 * Real.sqrt (B / δ)) = 2 * Real.sqrt (B * δ) := by
          calc δ * (2 * Real.sqrt (B / δ)) = 2 * (Real.sqrt (δ ^ 2) * Real.sqrt (B / δ)) := by
                rw [Real.sqrt_sq hδ_pos.le]; ring
            _ = 2 * Real.sqrt (δ ^ 2 * (B / δ)) := by rw [← Real.sqrt_mul (sq_nonneg δ)]
            _ = 2 * Real.sqrt (B * δ) := by congr 2; field_simp [hδ_pos.ne']
        have hBδ_small : B * δ ≤ (q₀ / 16) ^ 2 := by
          have h1 : B * δ ≤ (q₀ / 32) ^ 2 :=
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
              (by field_simp [(lt_trans zero_lt_one hB_gt1).ne'])
          nlinarith [sq_nonneg q₀]
        have hsqrt_le : Real.sqrt (B * δ) ≤ q₀ / 16 :=
          (Real.sqrt_le_sqrt hBδ_small).trans_eq (Real.sqrt_sq (by positivity))
        have hstep := mul_le_mul_of_nonneg_left hlog_sqrt hδ_pos.le
        rw [hmul_sqrt] at hstep; linarith
      have hdlog : (d : ℝ) * Real.log (B / δ) ≤ (q₀ / 8) * n :=
        (mul_le_mul_of_nonneg_right hdn_le (Real.log_nonneg hBδ_gt1.le)).trans
          ((by ring : (δ * n) * Real.log (B / δ) = (δ * Real.log (B / δ)) * n).trans_le
            (mul_le_mul_of_nonneg_right hlog_bound (Nat.cast_nonneg n)))
      exact hNet_card.trans (hpow_le.trans (hexp_eq.trans_le (Real.exp_le_exp.mpr hdlog)))
    calc P.real _ ≤ P.real (⋃ u ∈ Net, bad u) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ u ∈ Net, P.real (bad u) := measureReal_biUnion_finset_le Net bad
      _ ≤ ∑ _u ∈ Net, Real.exp (-(q₀ / 4) * n) := Finset.sum_le_sum hpt
      _ = (Net.card : ℝ) * Real.exp (-(q₀ / 4) * n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((q₀ / 8) * n) * Real.exp (-(q₀ / 4) * n) :=
          mul_le_mul_of_nonneg_right hcard_exp (Real.exp_nonneg _)
      _ = Real.exp (-(q₀ / 8) * n) := by rw [← Real.exp_add]; congr 1; ring

private lemma two_mul_exp_neg_le_exp_neg_half {n : ℕ} (hn4 : (4 : ℝ) ≤ n) :
    2 * Real.exp (-(n : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * n) := by
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp_n2 : Real.exp (-(1 / 2 : ℝ) * n) ≤ 1 / 2 := by
    have hle : Real.exp (-(1 / 2 : ℝ) * n) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at hle
    exact hle.trans ((inv_le_iff_one_le_mul₀ (Real.exp_pos 2)).mpr (by linarith))
  calc 2 * Real.exp (-(n : ℝ))
      = (2 * Real.exp (-(1 / 2 : ℝ) * n)) * Real.exp (-(1 / 2 : ℝ) * n) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * Real.exp (-(1 / 2 : ℝ) * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ = Real.exp (-(1 / 2 : ℝ) * n) := one_mul _

private lemma norm_smul_one_le_abs {n : ℕ} (s : ℝ) :
    ‖s • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ |s| := by
  calc ‖s • (1 : Matrix (Fin n) (Fin n) ℝ)‖
      ≤ ‖s‖ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_smul_le _ _
    _ ≤ |s| * 1 := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg s)
    _ = |s| := mul_one _

private lemma exists_grid_idx_of_abs_le {M₀ c₁ s : ℝ} {n : ℕ} (hc₁ : 0 < c₁)
    (hsqrt : 0 < Real.sqrt n) (hs : |s| ≤ M₀ * Real.sqrt n) :
    ∃ j ∈ Finset.range (Nat.floor (2 * M₀ / c₁) + 1),
      |s - (-M₀ + (j : ℝ) * c₁) * Real.sqrt n| ≤ c₁ * Real.sqrt n ∧
      |(-M₀ + (j : ℝ) * c₁) * Real.sqrt n| ≤ M₀ * Real.sqrt n := by
  have hdiv_abs : |s / Real.sqrt n| ≤ M₀ := by
    rw [abs_div, abs_of_pos hsqrt, div_le_iff₀ hsqrt]; exact hs
  have hlo : 0 ≤ (s / Real.sqrt n + M₀) / c₁ :=
    div_nonneg (by linarith [(abs_le.mp hdiv_abs).1]) hc₁.le
  have hhi : (s / Real.sqrt n + M₀) / c₁ ≤ 2 * M₀ / c₁ :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp hdiv_abs).2]) hc₁.le
  let j : ℕ := Nat.floor ((s / Real.sqrt n + M₀) / c₁)
  refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hhi)), ?_, ?_⟩
  · have hfl_le : (j : ℝ) * c₁ ≤ s / Real.sqrt n + M₀ := (le_div_iff₀ hc₁).mp (Nat.floor_le hlo)
    have hfl_lt : s / Real.sqrt n + M₀ ≤ ((j : ℝ) + 1) * c₁ :=
      (div_le_iff₀ hc₁).mp (by simpa [Nat.cast_add, Nat.cast_one] using
        (Nat.lt_floor_add_one ((s / Real.sqrt n + M₀) / c₁)).le)
    have h1 := mul_le_mul_of_nonneg_right hfl_le hsqrt.le
    have h2 := mul_le_mul_of_nonneg_right hfl_lt hsqrt.le
    rw [add_mul, div_mul_cancel₀ _ hsqrt.ne'] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hfl_le : (j : ℝ) * c₁ ≤ s / Real.sqrt n + M₀ := (le_div_iff₀ hc₁).mp (Nat.floor_le hlo)
    have h1 := mul_le_mul_of_nonneg_right hfl_le hsqrt.le
    rw [add_mul, div_mul_cancel₀ _ hsqrt.ne'] at h1
    have hjc_nn : 0 ≤ (j : ℝ) * c₁ * Real.sqrt n := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hs).2]⟩

/-- **Vershynin's uniform invertibility on compressible vectors**: for every `K > 0` and `M ≥ 0`,
there exist `δ, ρ ∈ (0, 1)` and `c₁, c₂ > 0` depending only on `K` and `M` such that for all
`n ≥ 1`, all real symmetric `K`-sub-Gaussian centered unit-variance matrices `A`, and all shifts
`|lam| ≤ M * √n`,
`P.real {ω | ∃ v ∈ compressibleVectors n δ ρ, ‖(A ω - lam • 1).toEuclideanLin v‖ ≤ c₁ * √n} ≤
  2 * Real.exp (-c₂ * n)`. -/
theorem exists_compressible_invertibility_of_subgaussian_symm (K : ℝ≥0) (hK : 0 < K)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ > 0, δ < 1 ∧ ∃ ρ > 0, ρ < 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ),
        1 ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
          IsCenteredUnitVarSubgaussianSymmMatrix A P K →
          ∀ (lam : ℝ), |lam| ≤ M * Real.sqrt n →
            P.real {ω | ∃ v ∈ compressibleVectors n δ ρ,
              ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
                c₁ * Real.sqrt n} ≤ 2 * Real.exp (-c₂ * n) := by
  let M' : ℝ := 12 * Real.sqrt (K : ℝ) + M + 1
  obtain ⟨δ₀, hδ₀, _, ρ, hρ, hρ_lt, c₁, hc₁, c₂', hc₂', haff⟩ :=
    exists_compressible_affine_invertibility_of_subgaussian_symm K hK (by positivity : 0 < M')
  let δ : ℝ := min δ₀ (1 / 4)
  let c₂ : ℝ := min c₂' (1 / 2)
  refine ⟨δ, lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    ρ, hρ, hρ_lt, c₁, hc₁, c₂, lt_min hc₂' (by norm_num), ?_⟩
  intro Ω _ P _ n hn1 A hA lam hlam
  by_cases hδn : δ * n < 1
  · rw [compressibleVectors_eq_empty_of_mul_lt_one hδn hρ_lt]
    simpa using mul_nonneg zero_le_two (Real.exp_nonneg (-c₂ * n))
  · push Not at hδn
    have hn4 : (4 : ℝ) ≤ n := by have : δ ≤ 1 / 4 := min_le_right _ _; nlinarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    let E_op : Set Ω := {ω | 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖}
    let E_aff : Set Ω := {ω | ‖A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ M' * Real.sqrt n ∧
      ∃ v ∈ compressibleVectors n δ₀ ρ,
        ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - 0‖ ≤ c₁ * Real.sqrt n}
    have hsub : {ω | ∃ v ∈ compressibleVectors n δ ρ,
        ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤ c₁ * Real.sqrt n} ⊆
        E_op ∪ E_aff := fun ω ⟨v, hv, hAv⟩ ↦ by
      by_cases hop : 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖
      · exact Or.inl hop
      · push Not at hop
        refine Or.inr ⟨?_, v, compressibleVectors_mono (min_le_left _ _) le_rfl hv,
          by simpa using hAv⟩
        have htri := norm_sub_le (A ω) (lam • (1 : Matrix (Fin n) (Fin n) ℝ))
        dsimp [M']
        nlinarith [htri, hop, norm_smul_one_le_abs (n := n) lam, hlam,
          Real.sqrt_mul K.coe_nonneg n, Real.sqrt_nonneg n]
    have hc₂_12 : c₂ ≤ 1 / 2 := min_le_right _ _
    have hc₂_le : c₂ ≤ c₂' := min_le_left _ _
    have hP_op : P.real E_op ≤ Real.exp (-c₂ * n) :=
      (measureReal_l2_opNorm_real_symm_gt_le hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.2.2).trans <|
        (two_mul_exp_neg_le_exp_neg_half hn4).trans <| Real.exp_le_exp.mpr (by nlinarith)
    have hP_aff : P.real E_aff ≤ Real.exp (-c₂ * n) :=
      (haff P n hn1 A hA lam 0).trans (Real.exp_le_exp.mpr (by nlinarith))
    calc P.real _ ≤ P.real (E_op ∪ E_aff) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real E_op + P.real E_aff := measureReal_union_le E_op E_aff
      _ ≤ Real.exp (-c₂ * n) + Real.exp (-c₂ * n) := add_le_add hP_op hP_aff
      _ = 2 * Real.exp (-c₂ * n) := by ring

/-- **Preimage incompressibility**: for every `K > 0`, there exist `δ, ρ ∈ (0, 1)` and `c₃ > 0`
depending only on `K` such that for all `n ≥ 1`, all real symmetric `K`-sub-Gaussian centered
unit-variance matrices `A`, and every vector `u`, the event
`∃ t : ℝ, ∃ v ∈ compressibleVectors n δ ρ, A ω v = t • u` has probability `≤ 2 * exp (-c₃ * n)`. -/
theorem exists_compressible_mulVec_eq_smul_of_subgaussian_symm (K : ℝ≥0) (hK : 0 < K) :
    ∃ δ > 0, δ < 1 ∧ ∃ ρ > 0, ρ < 1 ∧ ∃ c₃ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ),
        1 ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
          IsCenteredUnitVarSubgaussianSymmMatrix A P K →
          ∀ (u : EuclideanSpace ℝ (Fin n)),
            P.real {ω | ∃ (t : ℝ) (v : EuclideanSpace ℝ (Fin n)),
              v ∈ compressibleVectors n δ ρ ∧ (A ω).toEuclideanLin v = t • u} ≤
              2 * Real.exp (-c₃ * n) := by
  let M₀ : ℝ := 12 * Real.sqrt (K : ℝ) + 1
  obtain ⟨δ₀, hδ₀, _, ρ, hρ, hρ_lt, c₁, hc₁, c₂, hc₂, haff⟩ :=
    exists_compressible_affine_invertibility_of_subgaussian_symm K hK (by positivity : 0 < M₀)
  let Kg : ℕ := Nat.floor (2 * M₀ / c₁)
  let δ : ℝ := min δ₀ (min (1 / 4) ((c₂ / 2) / ((Kg : ℝ) + 1)))
  let c₃ : ℝ := min (c₂ / 2) (1 / 2)
  refine ⟨δ, lt_min hδ₀ (lt_min (by norm_num) (by positivity)),
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)),
    ρ, hρ, hρ_lt, c₃, lt_min (half_pos hc₂) (by norm_num), ?_⟩
  intro Ω _ P _ n hn1 A hA u
  by_cases hδn : δ * n < 1
  · rw [compressibleVectors_eq_empty_of_mul_lt_one hδn hρ_lt]
    simpa using mul_nonneg zero_le_two (Real.exp_nonneg (-c₃ * n))
  · push Not at hδn
    have hn4 : (4 : ℝ) ≤ n := by
      have : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _); nlinarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have hc₃_12 : c₃ ≤ 1 / 2 := min_le_right _ _
    have hc₃_c2 : c₃ ≤ c₂ / 2 := min_le_left _ _
    let E_op : Set Ω := {ω | 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖}
    have hPop : P.real E_op ≤ Real.exp (-c₃ * n) :=
      (measureReal_l2_opNorm_real_symm_gt_le hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.2.2).trans <|
        (two_mul_exp_neg_le_exp_neg_half hn4).trans <| Real.exp_le_exp.mpr (by nlinarith)
    let u1 : EuclideanSpace ℝ (Fin n) := if u = 0 then 0 else ‖u‖⁻¹ • u
    have hu1_le : ‖u1‖ ≤ 1 := by
      by_cases hu0 : u = 0
      · simp [u1, hu0]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        simp only [u1, hu0, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne', le_refl]
    let g : ℕ → ℝ := fun j ↦ (-M₀ + (j : ℝ) * c₁) * Real.sqrt n
    let E_j : ℕ → Set Ω := fun j ↦
      {ω | ‖A ω - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ M₀ * Real.sqrt n ∧
        ∃ v ∈ compressibleVectors n δ₀ ρ,
          ‖(A ω - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - (g j) • u1‖ ≤
            c₁ * Real.sqrt n}
    have hsub : {ω | ∃ (t : ℝ) (v : EuclideanSpace ℝ (Fin n)),
        v ∈ compressibleVectors n δ ρ ∧ (A ω).toEuclideanLin v = t • u} ⊆
        E_op ∪ ⋃ j ∈ Finset.range (Kg + 1), E_j j := fun ω ⟨t, v, hv, hAv⟩ ↦ by
      by_cases hop : 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖
      · exact Or.inl hop
      · push Not at hop
        have hM₀_op : ‖A ω‖ ≤ M₀ * Real.sqrt n := by
          dsimp [M₀]; nlinarith [hop, Real.sqrt_mul K.coe_nonneg n, Real.sqrt_nonneg n]
        refine Or.inr ?_
        let s : ℝ := if u = 0 then 0 else t * ‖u‖
        have hs_eq : (A ω).toEuclideanLin v = s • u1 := by
          by_cases hu0 : u = 0
          · subst hu0; simpa [s, u1] using hAv
          · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            simp only [s, u1, hu0, ↓reduceIte, smul_smul, mul_inv_cancel_right₀ hu_pos.ne', hAv]
        have hs_abs : |s| ≤ M₀ * Real.sqrt n := by
          by_cases hu0 : u = 0
          · simp only [s, hu0, ↓reduceIte, abs_zero]; positivity
          · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            have hu1_norm : ‖u1‖ = 1 := by
              simp only [u1, hu0, ↓reduceIte, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
            have h1 : |s| = ‖(A ω).toEuclideanLin v‖ := by
              rw [hs_eq, norm_smul, Real.norm_eq_abs, hu1_norm, mul_one]
            have h2 := (A ω).l2_opNorm_mulVec v
            rw [norm_eq_one_of_mem_compressibleVectors hv, mul_one] at h2
            change ‖(A ω).toEuclideanLin v‖ ≤ ‖A ω‖ at h2
            linarith
        obtain ⟨j, hj_mem, hj_close, _⟩ := exists_grid_idx_of_abs_le hc₁ hsqrt_pos hs_abs
        refine Set.mem_iUnion₂.mpr ⟨j, hj_mem, ⟨by simpa using hM₀_op, v,
          compressibleVectors_mono (min_le_left _ _) le_rfl hv, ?_⟩⟩
        simp only [zero_smul, sub_zero]
        rw [hs_eq, ← sub_smul, norm_smul, Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_left hu1_le (abs_nonneg _)).trans_eq
          (mul_one _)).trans hj_close
    have hKg_le : ((Kg : ℝ) + 1) ≤ Real.exp ((c₂ / 2) * n) := by
      have hδ_b : δ ≤ (c₂ / 2) / ((Kg : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hδ_b) hn_nn
      have h2 : (Kg : ℝ) + 1 ≤ (c₂ / 2) * n := by nlinarith [hδn]
      exact h2.trans ((by linarith : (c₂ / 2) * n ≤ (c₂ / 2) * n + 1).trans (Real.add_one_le_exp _))
    have hPgrid : P.real (⋃ j ∈ Finset.range (Kg + 1), E_j j) ≤ Real.exp (-c₃ * n) :=
      calc P.real (⋃ j ∈ Finset.range (Kg + 1), E_j j)
          ≤ ∑ j ∈ Finset.range (Kg + 1), P.real (E_j j) := measureReal_biUnion_finset_le _ E_j
        _ ≤ ∑ _j ∈ Finset.range (Kg + 1), Real.exp (-c₂ * n) :=
            Finset.sum_le_sum fun j _ ↦ haff P n hn1 A hA 0 ((g j) • u1)
        _ = ((Kg : ℝ) + 1) * Real.exp (-c₂ * n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ Real.exp ((c₂ / 2) * n) * Real.exp (-c₂ * n) :=
            mul_le_mul_of_nonneg_right hKg_le (Real.exp_nonneg _)
        _ = Real.exp (-(c₂ / 2) * n) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c₃ * n) := Real.exp_le_exp.mpr (by nlinarith)
    calc P.real _ ≤ P.real (E_op ∪ ⋃ j ∈ Finset.range (Kg + 1), E_j j) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real E_op + P.real (⋃ j ∈ Finset.range (Kg + 1), E_j j) := measureReal_union_le _ _
      _ ≤ Real.exp (-c₃ * n) + Real.exp (-c₃ * n) := add_le_add hPop hPgrid
      _ = 2 * Real.exp (-c₃ * n) := by ring

/-- **Unit-eigenvector incompressibility**: for every `K > 0`, there exist `δ, ρ ∈ (0, 1)` and
`c₃ > 0` depending only on `K` such that for all `n ≥ 1` and all real symmetric `K`-sub-Gaussian
centered unit-variance matrices `A`, the event
`∃ lam : ℝ, ∃ v ∈ compressibleVectors n δ ρ, A ω v = lam • v` has probability `≤ 2 * exp (-c₃ * n)`
(and hence `≤ 4 * exp (-c₃ * n)`). -/
theorem exists_eigenvector_incompressible_of_subgaussian_symm (K : ℝ≥0) (hK : 0 < K) :
    ∃ δ > 0, δ < 1 ∧ ∃ ρ > 0, ρ < 1 ∧ ∃ c₃ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ),
        1 ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
          IsCenteredUnitVarSubgaussianSymmMatrix A P K →
          P.real {ω | ∃ (lam : ℝ) (v : EuclideanSpace ℝ (Fin n)),
            v ∈ compressibleVectors n δ ρ ∧ (A ω).toEuclideanLin v = lam • v} ≤
            2 * Real.exp (-c₃ * n) := by
  let M₀ : ℝ := 12 * Real.sqrt (K : ℝ) + 1
  obtain ⟨δ₀, hδ₀, _, ρ, hρ, hρ_lt, c₁, hc₁, c₂, hc₂, haff⟩ :=
    exists_compressible_affine_invertibility_of_subgaussian_symm K hK (by positivity : 0 < 2 * M₀)
  let Kg : ℕ := Nat.floor (2 * M₀ / c₁)
  let δ : ℝ := min δ₀ (min (1 / 4) ((c₂ / 2) / ((Kg : ℝ) + 1)))
  let c₃ : ℝ := min (c₂ / 2) (1 / 2)
  refine ⟨δ, lt_min hδ₀ (lt_min (by norm_num) (by positivity)),
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)),
    ρ, hρ, hρ_lt, c₃, lt_min (half_pos hc₂) (by norm_num), ?_⟩
  intro Ω _ P _ n hn1 A hA
  by_cases hδn : δ * n < 1
  · rw [compressibleVectors_eq_empty_of_mul_lt_one hδn hρ_lt]
    simpa using mul_nonneg zero_le_two (Real.exp_nonneg (-c₃ * n))
  · push Not at hδn
    have hn4 : (4 : ℝ) ≤ n := by
      have : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _); nlinarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have hc₃_12 : c₃ ≤ 1 / 2 := min_le_right _ _
    have hc₃_c2 : c₃ ≤ c₂ / 2 := min_le_left _ _
    let g : ℕ → ℝ := fun j ↦ (-M₀ + (j : ℝ) * c₁) * Real.sqrt n
    let E_op : Set Ω := {ω | 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖}
    let E_j : ℕ → Set Ω := fun j ↦
      {ω | ‖A ω - (g j) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ (2 * M₀) * Real.sqrt n ∧
        ∃ v ∈ compressibleVectors n δ₀ ρ,
          ‖(A ω - (g j) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - 0‖ ≤ c₁ * Real.sqrt n}
    have hsub : {ω | ∃ (lam : ℝ) (v : EuclideanSpace ℝ (Fin n)),
        v ∈ compressibleVectors n δ ρ ∧ (A ω).toEuclideanLin v = lam • v} ⊆
        E_op ∪ ⋃ j ∈ Finset.range (Kg + 1), E_j j := fun ω ⟨lam, v, hv, hAv⟩ ↦ by
      by_cases hop : 12 * Real.sqrt ((K : ℝ) * n) < ‖A ω‖
      · exact Or.inl hop
      · push Not at hop
        have hM₀_op : ‖A ω‖ ≤ M₀ * Real.sqrt n := by
          dsimp [M₀]; nlinarith [hop, Real.sqrt_mul K.coe_nonneg n, Real.sqrt_nonneg n]
        have hv_norm : ‖v‖ = 1 := norm_eq_one_of_mem_compressibleVectors hv
        have hlam_abs : |lam| ≤ M₀ * Real.sqrt n := by
          have h1 : |lam| = ‖(A ω).toEuclideanLin v‖ := by
            rw [hAv, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
          have h2 := (A ω).l2_opNorm_mulVec v
          rw [hv_norm, mul_one] at h2
          change ‖(A ω).toEuclideanLin v‖ ≤ ‖A ω‖ at h2
          linarith
        obtain ⟨j, hj_mem, hj_close, hj_bound⟩ := exists_grid_idx_of_abs_le hc₁ hsqrt_pos hlam_abs
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_mem, ?_, v,
          compressibleVectors_mono (min_le_left _ _) le_rfl hv, ?_⟩)
        · linarith [norm_sub_le (A ω) ((g j) • (1 : Matrix (Fin n) (Fin n) ℝ)),
            norm_smul_one_le_abs (n := n) (g j), hj_bound]
        · have hvec : (A ω - (g j) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v - 0 =
              (lam - g j) • v := by
            apply WithLp.ofLp_injective 2; ext k
            have hk := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp k) hAv
            simp only [Pi.sub_apply, sub_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
              Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.ofLp_smul,
              Pi.smul_apply, smul_eq_mul] at hk ⊢
            linarith
          rw [hvec, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]; exact hj_close
    have hPop : P.real E_op ≤ Real.exp (-c₃ * n) :=
      (measureReal_l2_opNorm_real_symm_gt_le hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.2.2).trans <|
        (two_mul_exp_neg_le_exp_neg_half hn4).trans <| Real.exp_le_exp.mpr (by nlinarith)
    have hKg_le : ((Kg : ℝ) + 1) ≤ Real.exp ((c₂ / 2) * n) := by
      have hδ_b : δ ≤ (c₂ / 2) / ((Kg : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hδ_b) hn_nn
      have h2 : (Kg : ℝ) + 1 ≤ (c₂ / 2) * n := by nlinarith [hδn]
      exact h2.trans ((by linarith : (c₂ / 2) * n ≤ (c₂ / 2) * n + 1).trans (Real.add_one_le_exp _))
    have hPgrid : P.real (⋃ j ∈ Finset.range (Kg + 1), E_j j) ≤ Real.exp (-c₃ * n) :=
      calc P.real (⋃ j ∈ Finset.range (Kg + 1), E_j j)
          ≤ ∑ j ∈ Finset.range (Kg + 1), P.real (E_j j) := measureReal_biUnion_finset_le _ E_j
        _ ≤ ∑ _j ∈ Finset.range (Kg + 1), Real.exp (-c₂ * n) :=
            Finset.sum_le_sum fun j _ ↦ haff P n hn1 A hA (g j) 0
        _ = ((Kg : ℝ) + 1) * Real.exp (-c₂ * n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ Real.exp ((c₂ / 2) * n) * Real.exp (-c₂ * n) :=
            mul_le_mul_of_nonneg_right hKg_le (Real.exp_nonneg _)
        _ = Real.exp (-(c₂ / 2) * n) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c₃ * n) := Real.exp_le_exp.mpr (by nlinarith)
    calc P.real _ ≤ P.real (E_op ∪ ⋃ j ∈ Finset.range (Kg + 1), E_j j) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real E_op + P.real (⋃ j ∈ Finset.range (Kg + 1), E_j j) := measureReal_union_le _ _
      _ ≤ Real.exp (-c₃ * n) + Real.exp (-c₃ * n) := add_le_add hPop hPgrid
      _ = 2 * Real.exp (-c₃ * n) := by ring

end VershyninCompressible

end ProbabilityTheory
