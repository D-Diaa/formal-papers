module

public import PaperLib.InformationTheory.MimoCapacity.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Standard Complex Gaussian Random Vectors, Matrices, Quadratic-Form Moments, and Efron–Stein

This module defines the standard proper complex Gaussian vector and matrix probability measures,
establishes column independence, marginal column laws, diagonal unitary invariance, and unitary
matrix-vector invariance, computes exact quadratic-form first and second moments, and provides an
update-invariant Efron–Stein variance inequality on finite product probability spaces.

## Main declarations

* `ProbabilityTheory.standardComplexGaussianVectorMeasure` and
  `ProbabilityTheory.standardComplexGaussianVectorMeasure_def`: the centered standard proper
  complex Gaussian probability measure `properComplexGaussianMeasure 0 1` on `r → ℂ`.
* `ProbabilityTheory.standardComplexGaussianMatrixMeasure` and
  `ProbabilityTheory.standardComplexGaussianMatrixMeasure_def`: the standard complex Gaussian random
  matrix probability measure on `Matrix r c ℂ` with i.i.d. standard complex Gaussian columns.
* `ProbabilityTheory.iIndepFun_cols_standardComplexGaussianMatrixMeasure` and
  `ProbabilityTheory.hasLaw_col_standardComplexGaussianMatrixMeasure`: mutual independence and
  standard complex Gaussian marginal law of the columns of a standard complex Gaussian matrix.
* `ProbabilityTheory.map_mul_diagonal_standardComplexGaussianMatrixMeasure` and
  `ProbabilityTheory.map_unitary_mulVec_standardComplexGaussianVectorMeasure`: invariance under
  right multiplication by diagonal unitary matrices and left multiplication by unitary matrices.
* `ProbabilityTheory.integrable_dotProduct_mulVec_standardComplexGaussianVector`,
  `ProbabilityTheory.integrable_norm_sq_dotProduct_mulVec_standardComplexGaussianVector`,
  `ProbabilityTheory.integral_dotProduct_mulVec_standardComplexGaussianVector`,
  `ProbabilityTheory.integral_norm_sq_dotProduct_mulVec_sub_trace`, and
  `ProbabilityTheory.integral_re_dotProduct_mulVec_sq_le`: integrability, trace expectation
  `E[zᴴ M z] = Tr M`, Hermitian variance `E[‖zᴴ M z - Tr M‖²] = Re Tr (M²)`, and
  positive-semidefinite second-moment bound `E[(Re (zᴴ M z))²] ≤ 2 (Re Tr M)²`.
* `ProbabilityTheory.variance_pi_le_of_update_invariant`: Efron–Stein variance upper bound on
  finite product probability spaces using coordinate-update-invariant comparison functions.
* `ProbabilityTheory.exists_complexGaussianMatrix_witness`: concrete `2 × 2` complex Hermitian
  witness verifying the trace expectation, quadratic-form variance, and second-moment bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder Matrix

namespace ProbabilityTheory

/-! ### 1. Standard complex Gaussian vector and matrix measures -/

/-- The standard proper complex Gaussian probability measure on `r → ℂ`, with mean `0` and
identity covariance `1`. -/
def standardComplexGaussianVectorMeasure (r : Type*) [Fintype r] [DecidableEq r] :
    Measure (r → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : r → ℂ) 1

/-- Definitional unfolding lemma for `ProbabilityTheory.standardComplexGaussianVectorMeasure`. -/
theorem standardComplexGaussianVectorMeasure_def (r : Type*) [Fintype r] [DecidableEq r] :
    standardComplexGaussianVectorMeasure r =
      TauCeti.Probability.properComplexGaussianMeasure (0 : r → ℂ) 1 := rfl

instance isProbabilityMeasure_standardComplexGaussianVectorMeasure
    (r : Type*) [Fintype r] [DecidableEq r] :
    IsProbabilityMeasure (standardComplexGaussianVectorMeasure r) := by
  rw [standardComplexGaussianVectorMeasure_def]
  infer_instance

instance isGaussian_standardComplexGaussianVectorMeasure
    (r : Type*) [Fintype r] [DecidableEq r] :
    IsGaussian (standardComplexGaussianVectorMeasure r) := by
  rw [standardComplexGaussianVectorMeasure_def]
  infer_instance

/-- The Bochner mean of the standard complex Gaussian vector measure on `r → ℂ` vanishes. -/
@[simp]
theorem integral_id_standardComplexGaussianVectorMeasure
    (r : Type*) [Fintype r] [DecidableEq r] :
    ∫ z : r → ℂ, z ∂standardComplexGaussianVectorMeasure r = 0 := by
  rw [standardComplexGaussianVectorMeasure_def,
    TauCeti.Probability.integral_id_properComplexGaussianMeasure]

/-- The standard complex Gaussian random matrix measure on `Matrix r c ℂ`, obtained by sampling
independent standard proper complex Gaussian vectors in `r → ℂ` as its columns. -/
def standardComplexGaussianMatrixMeasure (r c : Type*) [Fintype r] [Fintype c]
    [DecidableEq r] : Measure (Matrix r c ℂ) :=
  (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r).map
    (fun cols ↦ Matrix.of fun i j ↦ cols j i)

/-- Definitional unfolding lemma for `ProbabilityTheory.standardComplexGaussianMatrixMeasure`. -/
theorem standardComplexGaussianMatrixMeasure_def (r c : Type*) [Fintype r] [Fintype c]
    [DecidableEq r] :
    standardComplexGaussianMatrixMeasure r c =
      (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r).map
        (fun cols ↦ Matrix.of fun i j ↦ cols j i) := rfl

private theorem measurable_colsToMatrix (r c : Type*) :
    Measurable (fun cols : c → r → ℂ ↦ Matrix.of fun i j ↦ cols j i) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact (measurable_pi_apply i).comp (measurable_pi_apply j)

private theorem measurable_matrixToCols (r c : Type*) :
    Measurable (fun (H : Matrix r c ℂ) (j : c) (i : r) ↦ H i j) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply

instance isProbabilityMeasure_standardComplexGaussianMatrixMeasure
    (r c : Type*) [Fintype r] [Fintype c] [DecidableEq r] :
    IsProbabilityMeasure (standardComplexGaussianMatrixMeasure r c) := by
  rw [standardComplexGaussianMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_colsToMatrix r c).aemeasurable).2 inferInstance

private theorem measurePreserving_cols_standardComplexGaussianMatrixMeasure
    (r c : Type*) [Fintype r] [Fintype c] [DecidableEq r] :
    MeasurePreserving (fun (H : Matrix r c ℂ) (j : c) (i : r) ↦ H i j)
      (standardComplexGaussianMatrixMeasure r c)
      (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r) := by
  refine ⟨measurable_matrixToCols r c, ?_⟩
  rw [standardComplexGaussianMatrixMeasure_def,
    Measure.map_map (measurable_matrixToCols r c) (measurable_colsToMatrix r c)]
  simp [Function.comp_def]

/-- Each column of a standard complex Gaussian random matrix has the standard complex Gaussian
vector distribution. -/
theorem hasLaw_col_standardComplexGaussianMatrixMeasure
    (r c : Type*) [Fintype r] [Fintype c] [DecidableEq r] :
    ∀ j : c, HasLaw (fun (H : Matrix r c ℂ) i ↦ H i j)
      (standardComplexGaussianVectorMeasure r)
      (standardComplexGaussianMatrixMeasure r c) := by
  intro j
  have hmp := (measurePreserving_eval (fun _ : c ↦ standardComplexGaussianVectorMeasure r) j).comp
    (measurePreserving_cols_standardComplexGaussianMatrixMeasure r c)
  exact hmp.hasLaw

/-- The columns of a standard complex Gaussian random matrix are mutually independent. -/
theorem iIndepFun_cols_standardComplexGaussianMatrixMeasure
    (r c : Type*) [Fintype r] [Fintype c] [DecidableEq r] :
    iIndepFun (fun (j : c) (H : Matrix r c ℂ) i ↦ H i j)
      (standardComplexGaussianMatrixMeasure r c) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j ↦
    (hasLaw_col_standardComplexGaussianMatrixMeasure r c j).aemeasurable]
  rw [(measurePreserving_cols_standardComplexGaussianMatrixMeasure r c).map_eq]
  congr 1
  funext j
  exact (hasLaw_col_standardComplexGaussianMatrixMeasure r c j).map_eq.symm

/-- Right-multiplying a standard complex Gaussian random matrix by a diagonal unitary matrix
preserves its distribution. -/
theorem map_mul_diagonal_standardComplexGaussianMatrixMeasure
    (r : Type*) {c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    {s : c → ℂ} (hs : ∀ j, ‖s j‖ = 1) :
    (standardComplexGaussianMatrixMeasure r c).map (fun H ↦ H * Matrix.diagonal s) =
      standardComplexGaussianMatrixMeasure r c := by
  rw [standardComplexGaussianMatrixMeasure_def]
  have hmeas_mul : Measurable (fun H : Matrix r c ℂ ↦ H * Matrix.diagonal s) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_diagonal]
    exact (Matrix.measurable_apply (i := i) (j := j)).mul_const (s j)
  have hmeas_rot : ∀ j : c, Measurable (fun z : r → ℂ ↦ s j • z) := fun j ↦
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_smul (s j)
  have hmap_eq :
      (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r).map
        ((fun H : Matrix r c ℂ ↦ H * Matrix.diagonal s) ∘
          fun cols : c → r → ℂ ↦ Matrix.of fun i j ↦ cols j i) =
      (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r).map
        ((fun cols : c → r → ℂ ↦ Matrix.of fun i j ↦ cols j i) ∘
          fun cols j ↦ s j • cols j) :=
    Measure.map_congr (ae_of_all _ fun cols ↦ by ext i j; simp [Matrix.mul_diagonal, mul_comm])
  have hrot_meas : Measurable (fun cols : c → r → ℂ ↦ fun j ↦ s j • cols j) :=
    Measurable.of_eval fun j ↦ (hmeas_rot j).comp (measurable_pi_apply j)
  have hpi_rot :
      (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r).map
        (fun cols j ↦ s j • cols j) =
      Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r := by
    rw [Measure.pi_map_pi fun j ↦ (hmeas_rot j).aemeasurable]
    congr 1
    funext j
    rw [standardComplexGaussianVectorMeasure_def]
    exact TauCeti.Probability.properComplexGaussianMeasure_centered_rotation 1 (hs j)
  have hmap_comp :
      (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r).map
        ((fun cols : c → r → ℂ ↦ Matrix.of fun i j ↦ cols j i) ∘
          fun cols j ↦ s j • cols j) =
      (Measure.pi fun _ : c ↦ standardComplexGaussianVectorMeasure r).map
        (fun cols : c → r → ℂ ↦ Matrix.of fun i j ↦ cols j i) :=
    (Measure.map_map (measurable_colsToMatrix r c) hrot_meas).symm.trans (by rw [hpi_rot])
  rw [Measure.map_map hmeas_mul (measurable_colsToMatrix r c), hmap_eq, hmap_comp]

/-- Left-multiplying a standard complex Gaussian vector by a unitary matrix preserves its
distribution. -/
theorem map_unitary_mulVec_standardComplexGaussianVectorMeasure
    {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix r r ℂ} (hU : U ∈ Matrix.unitaryGroup r ℂ) :
    (standardComplexGaussianVectorMeasure r).map (fun z ↦ U *ᵥ z) =
      standardComplexGaussianVectorMeasure r := by
  rw [standardComplexGaussianVectorMeasure_def]
  have hcov : U * (1 : Matrix r r ℂ) * Uᴴ = 1 := by
    rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  simpa only [Matrix.mulVec_zero, add_zero, hcov] using
    TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : r → ℂ) Matrix.PosSemidef.one U 0

/-! ### 2. Quadratic-form integrability, moments, and concentration -/

private theorem dotProduct_mulVec_eq_sum {r : Type*} [Fintype r]
    (M : Matrix r r ℂ) (z : r → ℂ) :
    star z ⬝ᵥ M *ᵥ z = ∑ i : r, ∑ j : r, M i j * (z j * star (z i)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For any complex square matrix `M`, the quadratic form `z ↦ star z ⬝ᵥ M *ᵥ z` is integrable
under `standardComplexGaussianVectorMeasure r`. -/
theorem integrable_dotProduct_mulVec_standardComplexGaussianVector
    {r : Type*} [Fintype r] [DecidableEq r] (M : Matrix r r ℂ) :
    Integrable (fun z : r → ℂ ↦ star z ⬝ᵥ M *ᵥ z)
      (standardComplexGaussianVectorMeasure r) := by
  simp_rw [dotProduct_mulVec_eq_sum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hint : Integrable (fun z : r → ℂ ↦ z j * star (z i))
      (standardComplexGaussianVectorMeasure r) := by
    simpa only [Pi.zero_apply, sub_zero, standardComplexGaussianVectorMeasure_def] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 1 j i
  exact hint.const_mul (M i j)

/-- For any complex square matrix `M`, the squared modulus `‖star z ⬝ᵥ M *ᵥ z‖ ^ 2` is integrable
under `standardComplexGaussianVectorMeasure r`. -/
theorem integrable_norm_sq_dotProduct_mulVec_standardComplexGaussianVector
    {r : Type*} [Fintype r] [DecidableEq r] (M : Matrix r r ℂ) :
    Integrable (fun z : r → ℂ ↦ ‖star z ⬝ᵥ M *ᵥ z‖ ^ 2)
      (standardComplexGaussianVectorMeasure r) := by
  have h_eq (z : r → ℂ) :
      ‖star z ⬝ᵥ M *ᵥ z‖ ^ 2 =
        (∑ i : r, ∑ j : r, ∑ k : r, ∑ l : r,
          (M i j * star (M k l)) * (z j * star (z i) * z k * star (z l))).re := by
    have hmul : (star z ⬝ᵥ M *ᵥ z) * star (star z ⬝ᵥ M *ᵥ z) =
        ∑ i : r, ∑ j : r, ∑ k : r, ∑ l : r,
          (M i j * star (M k l)) * (z j * star (z i) * z k * star (z l)) := by
      rw [dotProduct_mulVec_eq_sum M z]
      simp_rw [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [← hmul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [h_eq]
  refine Complex.reCLM.integrable_comp ?_
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
  have hint4 : Integrable (fun z : r → ℂ ↦ z j * star (z i) * z k * star (z l))
      (standardComplexGaussianVectorMeasure r) := by
    have hwick := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
      (0 : r → ℂ) (1 : Matrix r r ℂ) (Finset.univ : Finset (Fin 2))
      (Finset.univ : Finset (Fin 2)) ![j, k] ![i, l] 0 0
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      sub_zero, ← standardComplexGaussianVectorMeasure_def] at hwick
    refine hwick.congr (ae_of_all _ fun z ↦ ?_)
    ring
  exact hint4.const_mul (M i j * star (M k l))

/-- For any complex square matrix `M`, the expectation of `star z ⬝ᵥ M *ᵥ z` under
`standardComplexGaussianVectorMeasure r` equals `M.trace`. -/
theorem integral_dotProduct_mulVec_standardComplexGaussianVector
    {r : Type*} [Fintype r] [DecidableEq r] (M : Matrix r r ℂ) :
    ∫ z : r → ℂ, star z ⬝ᵥ M *ᵥ z ∂standardComplexGaussianVectorMeasure r = M.trace := by
  have hint_pair (i j : r) : Integrable (fun z : r → ℂ ↦ z j * star (z i))
      (standardComplexGaussianVectorMeasure r) := by
    simpa only [Pi.zero_apply, sub_zero, standardComplexGaussianVectorMeasure_def] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 1 j i
  have hint_inner (i : r) :
      Integrable (fun z : r → ℂ ↦ ∑ j : r, M i j * (z j * star (z i)))
        (standardComplexGaussianVectorMeasure r) :=
    integrable_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul (M i j)
  simp_rw [dotProduct_mulVec_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ hint_inner i]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hint_pair _ j).const_mul _, integral_const_mul]
  have hcov (i j : r) :
      ∫ z : r → ℂ, z j * star (z i) ∂standardComplexGaussianVectorMeasure r =
        if j = i then 1 else 0 := by
    have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : r → ℂ) Matrix.PosSemidef.one j i
    simpa only [Pi.zero_apply, sub_zero, standardComplexGaussianVectorMeasure_def,
      Matrix.one_apply] using h
  simp_rw [hcov]
  simp [Matrix.trace]

private theorem re_trace_mul_self_eq_sum_sq_eigenvalues
    {r : Type*} [Fintype r] [DecidableEq r] {M : Matrix r r ℂ} (hM : M.IsHermitian) :
    (M * M).trace.re = ∑ i : r, hM.eigenvalues i ^ 2 := by
  let U : Matrix r r ℂ := hM.eigenvectorUnitary
  let D : Matrix r r ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
  have hU_mem : U ∈ Matrix.unitaryGroup r ℂ := hM.eigenvectorUnitary.2
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  have hspec : M = U * D * star U := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hMM : M * M = U * (D * D) * star U := by
    calc M * M = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * (D * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]
  have htr : (M * M).trace = (D * D).trace := by
    calc (M * M).trace = (U * (D * D) * star U).trace := by rw [hMM]
      _ = (star U * (U * (D * D))).trace := Matrix.trace_mul_comm (U * (D * D)) (star U)
      _ = ((star U * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hUU, Matrix.one_mul]
  have hDD : (D * D).trace = ((∑ i : r, hM.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    simp [D, sq]
  rw [htr, hDD, Complex.ofReal_re]

private theorem integral_norm_sq_dotProduct_diagonal_sub_trace
    {r : Type*} [Fintype r] [DecidableEq r] (d : r → ℝ) :
    ∫ w : r → ℂ,
        ‖star w ⬝ᵥ Matrix.diagonal (fun i ↦ (d i : ℂ)) *ᵥ w -
          (Matrix.diagonal (fun i ↦ (d i : ℂ))).trace‖ ^ 2
        ∂standardComplexGaussianVectorMeasure r =
      ∑ i : r, d i ^ 2 := by
  let D : Matrix r r ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  let Q : r → r → (r → ℂ) → ℂ := fun i j w ↦
    w i * star (w i) * w j * star (w j) - w i * star (w i) - w j * star (w j) + 1
  have h4 (i j : r) : Integrable (fun w : r → ℂ ↦ w i * star (w i) * w j * star (w j))
      (standardComplexGaussianVectorMeasure r) := by
    have hwick := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
      (0 : r → ℂ) (1 : Matrix r r ℂ) (Finset.univ : Finset (Fin 2))
      (Finset.univ : Finset (Fin 2)) ![i, j] ![i, j] 0 0
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      sub_zero, ← standardComplexGaussianVectorMeasure_def] at hwick
    refine hwick.congr (ae_of_all _ fun w ↦ ?_)
    ring
  have h2 (i : r) : Integrable (fun w : r → ℂ ↦ w i * star (w i))
      (standardComplexGaussianVectorMeasure r) := by
    simpa only [Pi.zero_apply, sub_zero, standardComplexGaussianVectorMeasure_def] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 1 i i
  have hQ_int (i j : r) : Integrable (Q i j) (standardComplexGaussianVectorMeasure r) :=
    (((h4 i j).sub (h2 i)).sub (h2 j)).add (integrable_const 1)
  have hQ_val (i j : r) :
      ∫ w : r → ℂ, Q i j w ∂standardComplexGaussianVectorMeasure r =
        if i = j then 1 else 0 := by
    have hi4 : ∫ w : r → ℂ, w i * star (w i) * w j * star (w j)
        ∂standardComplexGaussianVectorMeasure r = 1 + if i = j then 1 else 0 := by
      have hwick := TauCeti.Probability.integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure
        (0 : r → ℂ) Matrix.PosSemidef.one ![i, j] ![i, j]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
        sub_zero, ← standardComplexGaussianVectorMeasure_def] at hwick
      have h_eq :
          (fun w : r → ℂ ↦ w i * w j * (star (w i) * star (w j))) =
            fun w : r → ℂ ↦ w i * star (w i) * w j * star (w j) := by
        funext w; ring
      rw [h_eq] at hwick
      have huniv :
          (Finset.univ : Finset (Fin 2 ≃ Fin 2)) = {Equiv.refl (Fin 2), Equiv.swap 0 1} := by
        decide
      have hne : Equiv.refl (Fin 2) ≠ Equiv.swap 0 1 := by decide
      rw [hwick, huniv, Finset.sum_pair hne]
      simp only [Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hi2 (k : r) : ∫ w : r → ℂ, w k * star (w k)
        ∂standardComplexGaussianVectorMeasure r = 1 := by
      have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
        (0 : r → ℂ) Matrix.PosSemidef.one k k
      simpa only [Pi.zero_apply, sub_zero, standardComplexGaussianVectorMeasure_def,
        Matrix.one_apply, ite_true] using h
    have hi1 : ∫ _ : r → ℂ, (1 : ℂ) ∂standardComplexGaussianVectorMeasure r = 1 := by
      simp
    rw [integral_add
        (f := fun w : r → ℂ ↦
          w i * star (w i) * w j * star (w j) - w i * star (w i) - w j * star (w j))
        (g := fun _ : r → ℂ ↦ (1 : ℂ))
        (((h4 i j).sub (h2 i)).sub (h2 j)) (integrable_const 1),
      integral_sub
        (f := fun w : r → ℂ ↦ w i * star (w i) * w j * star (w j) - w i * star (w i))
        (g := fun w : r → ℂ ↦ w j * star (w j))
        ((h4 i j).sub (h2 i)) (h2 j),
      integral_sub
        (f := fun w : r → ℂ ↦ w i * star (w i) * w j * star (w j))
        (g := fun w : r → ℂ ↦ w i * star (w i))
        (h4 i j) (h2 i),
      hi4, hi2 i, hi2 j, hi1]
    split_ifs <;> ring
  have h_eq (w : r → ℂ) :
      ‖star w ⬝ᵥ D *ᵥ w - D.trace‖ ^ 2 =
        (∑ i : r, ∑ j : r, ((d i : ℂ) * (d j : ℂ)) * Q i j w).re := by
    have hsub : star w ⬝ᵥ D *ᵥ w - D.trace =
        ∑ i : r, (d i : ℂ) * (w i * star (w i) - 1) := by
      have hdot : star w ⬝ᵥ D *ᵥ w = ∑ i : r, (d i : ℂ) * (w i * star (w i)) := by
        simp only [D, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have htrD : D.trace = ∑ i : r, (d i : ℂ) := by
        simp [D, Matrix.trace_diagonal]
      rw [hdot, htrD, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hmul : (star w ⬝ᵥ D *ᵥ w - D.trace) * star (star w ⬝ᵥ D *ᵥ w - D.trace) =
        ∑ i : r, ∑ j : r, ((d i : ℂ) * (d j : ℂ)) * Q i j w := by
      rw [hsub]
      dsimp only [Q]
      simp only [star_sum, star_mul, star_sub, star_one, Complex.star_def,
        Complex.conj_ofReal, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [← hmul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint_sum :
      Integrable (fun w : r → ℂ ↦ ∑ i : r, ∑ j : r, ((d i : ℂ) * (d j : ℂ)) * Q i j w)
        (standardComplexGaussianVectorMeasure r) :=
    integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hQ_int i j).const_mul _
  have hsum_val :
      (∫ w : r → ℂ, ∑ i : r, ∑ j : r, ((d i : ℂ) * (d j : ℂ)) * Q i j w
          ∂standardComplexGaussianVectorMeasure r) =
        ((∑ i : r, d i ^ 2 : ℝ) : ℂ) := by
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hQ_int i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hQ_int _ j).const_mul _, integral_const_mul,
      hQ_val, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [sq]
  change ∫ w : r → ℂ, ‖star w ⬝ᵥ D *ᵥ w - D.trace‖ ^ 2
      ∂standardComplexGaussianVectorMeasure r = _
  simp_rw [h_eq]
  have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm hint_sum
  simp only [Complex.reCLM_apply] at hre
  rw [hre, hsum_val, Complex.ofReal_re]

/-- For any Hermitian complex matrix `M`, the variance of the quadratic form `star z ⬝ᵥ M *ᵥ z`
under `standardComplexGaussianVectorMeasure r` equals `(M * M).trace.re`. -/
theorem integral_norm_sq_dotProduct_mulVec_sub_trace
    {r : Type*} [Fintype r] [DecidableEq r] {M : Matrix r r ℂ} (hM : M.IsHermitian) :
    ∫ z : r → ℂ, ‖star z ⬝ᵥ M *ᵥ z - M.trace‖ ^ 2
        ∂standardComplexGaussianVectorMeasure r =
      (M * M).trace.re := by
  let U : Matrix r r ℂ := hM.eigenvectorUnitary
  let d : r → ℝ := hM.eigenvalues
  let D : Matrix r r ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hD_eq : Matrix.diagonal (RCLike.ofReal ∘ d) = D := rfl
  have hU_mem : U ∈ Matrix.unitaryGroup r ℂ := hM.eigenvectorUnitary.2
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  have hspec : M = U * D * star U := by
    simpa only [U, d, hD_eq, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hM_trace : M.trace = D.trace := by
    calc M.trace = (U * D * star U).trace := by rw [hspec]
      _ = (star U * (U * D)).trace := Matrix.trace_mul_comm (U * D) (star U)
      _ = ((star U * U) * D).trace := by rw [Matrix.mul_assoc]
      _ = D.trace := by rw [hUU, Matrix.one_mul]
  have hquad_rot (z : r → ℂ) :
      star z ⬝ᵥ M *ᵥ z = star (star U *ᵥ z) ⬝ᵥ D *ᵥ (star U *ᵥ z) := by
    calc star z ⬝ᵥ M *ᵥ z
        = star z ⬝ᵥ (U * D * star U) *ᵥ z := by rw [hspec]
      _ = star z ⬝ᵥ (U *ᵥ (D *ᵥ (star U *ᵥ z))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (star z ᵥ* U) ⬝ᵥ (D *ᵥ (star U *ᵥ z)) := Matrix.dotProduct_mulVec _ _ _
      _ = star (star U *ᵥ z) ⬝ᵥ (D *ᵥ (star U *ᵥ z)) := by
          rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
  have hmap : (standardComplexGaussianVectorMeasure r).map (fun z ↦ star U *ᵥ z) =
      standardComplexGaussianVectorMeasure r :=
    map_unitary_mulVec_standardComplexGaussianVectorMeasure (Unitary.star_mem hU_mem)
  let φ : (r → ℂ) → ℝ := fun w ↦ ‖star w ⬝ᵥ D *ᵥ w - D.trace‖ ^ 2
  have hφ_cont : Continuous φ := by
    have hmul_cont : Continuous (fun w : r → ℂ ↦ D *ᵥ w) := by
      refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    have hdot_cont : Continuous (fun w : r → ℂ ↦ star w ⬝ᵥ D *ᵥ w) := by
      simp only [dotProduct]
      fun_prop
    exact (hdot_cont.sub continuous_const).norm.pow 2
  have hmeas_rot : Measurable (fun z : r → ℂ ↦ star U *ᵥ z) :=
    (continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop).measurable
  calc ∫ z : r → ℂ, ‖star z ⬝ᵥ M *ᵥ z - M.trace‖ ^ 2
        ∂standardComplexGaussianVectorMeasure r
      = ∫ z : r → ℂ, φ (star U *ᵥ z) ∂standardComplexGaussianVectorMeasure r := by
          simp only [φ, hquad_rot, hM_trace]
    _ = ∫ w : r → ℂ, φ w
          ∂((standardComplexGaussianVectorMeasure r).map (fun z ↦ star U *ᵥ z)) :=
          (integral_map hmeas_rot.aemeasurable (hmap.symm ▸ hφ_cont.aestronglyMeasurable)).symm
    _ = ∫ w : r → ℂ, φ w ∂standardComplexGaussianVectorMeasure r := by rw [hmap]
    _ = (M * M).trace.re :=
          (integral_norm_sq_dotProduct_diagonal_sub_trace d).trans
            (re_trace_mul_self_eq_sum_sq_eigenvalues hM).symm

/-- For any positive-semidefinite complex matrix `M`, the second moment of `Re (star z ⬝ᵥ M *ᵥ z)`
under `standardComplexGaussianVectorMeasure r` is at most `2 * M.trace.re ^ 2`. -/
theorem integral_re_dotProduct_mulVec_sq_le
    {r : Type*} [Fintype r] [DecidableEq r] {M : Matrix r r ℂ} (hM : M.PosSemidef) :
    ∫ z : r → ℂ, (star z ⬝ᵥ M *ᵥ z).re ^ 2
        ∂standardComplexGaussianVectorMeasure r ≤
      2 * M.trace.re ^ 2 := by
  have hHerm : M.IsHermitian := hM.isHermitian
  have hquad_real (z : r → ℂ) : ((star z ⬝ᵥ M *ᵥ z).re : ℂ) = star z ⬝ᵥ M *ᵥ z := by
    rw [← Complex.conj_eq_iff_re, ← Complex.star_def, (Matrix.star_dotProduct (M *ᵥ z) z).symm,
      Matrix.star_mulVec, hHerm.eq, Matrix.dotProduct_mulVec]
  have htr_real : (M.trace.re : ℂ) = M.trace := by
    have him : M.trace.im = 0 := by
      simp only [Matrix.trace, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h := congrArg Complex.im (hHerm.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at h
      exact eq_zero_of_neg_eq h
    exact Complex.ext rfl him.symm
  have h_norm_sq (z : r → ℂ) :
      ‖star z ⬝ᵥ M *ᵥ z - M.trace‖ ^ 2 =
        (star z ⬝ᵥ M *ᵥ z).re ^ 2 - 2 * M.trace.re * (star z ⬝ᵥ M *ᵥ z).re + M.trace.re ^ 2 := by
    have hsub : star z ⬝ᵥ M *ᵥ z - M.trace =
        (((star z ⬝ᵥ M *ᵥ z).re - M.trace.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, hquad_real z, htr_real]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hint2 : Integrable (fun z : r → ℂ ↦ (star z ⬝ᵥ M *ᵥ z).re ^ 2)
      (standardComplexGaussianVectorMeasure r) := by
    have h_eq (z : r → ℂ) : (star z ⬝ᵥ M *ᵥ z).re ^ 2 = ‖star z ⬝ᵥ M *ᵥ z‖ ^ 2 := by
      nth_rw 2 [← hquad_real z]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [h_eq]
    exact integrable_norm_sq_dotProduct_mulVec_standardComplexGaussianVector M
  have hint1 : Integrable (fun z : r → ℂ ↦ (star z ⬝ᵥ M *ᵥ z).re)
      (standardComplexGaussianVectorMeasure r) :=
    (integrable_dotProduct_mulVec_standardComplexGaussianVector M).re
  have hint1_scaled : Integrable (fun z : r → ℂ ↦ 2 * M.trace.re * (star z ⬝ᵥ M *ᵥ z).re)
      (standardComplexGaussianVectorMeasure r) :=
    hint1.const_mul (2 * M.trace.re)
  have hvar_eq :
      (M * M).trace.re =
        (∫ z : r → ℂ, (star z ⬝ᵥ M *ᵥ z).re ^ 2
          ∂standardComplexGaussianVectorMeasure r) - M.trace.re ^ 2 := by
    have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm
      (integrable_dotProduct_mulVec_standardComplexGaussianVector M)
    simp only [Complex.reCLM_apply] at hre
    rw [← integral_norm_sq_dotProduct_mulVec_sub_trace hHerm]
    simp_rw [h_norm_sq]
    rw [integral_add
        (f := fun z : r → ℂ ↦
          (star z ⬝ᵥ M *ᵥ z).re ^ 2 - 2 * M.trace.re * (star z ⬝ᵥ M *ᵥ z).re)
        (g := fun _ : r → ℂ ↦ M.trace.re ^ 2)
        (hint2.sub hint1_scaled) (integrable_const _),
      integral_sub
        (f := fun z : r → ℂ ↦ (star z ⬝ᵥ M *ᵥ z).re ^ 2)
        (g := fun z : r → ℂ ↦ 2 * M.trace.re * (star z ⬝ᵥ M *ᵥ z).re)
        hint2 hint1_scaled,
      integral_const_mul, hre, integral_dotProduct_mulVec_standardComplexGaussianVector M]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
    ring
  have hMM_le : (M * M).trace.re ≤ M.trace.re ^ 2 := by
    have htr_sum : M.trace.re = ∑ i : r, hHerm.eigenvalues i := by
      simpa using congrArg Complex.re hHerm.trace_eq_sum_eigenvalues
    rw [re_trace_mul_self_eq_sum_sq_eigenvalues hHerm, htr_sum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hM.eigenvalues_nonneg i
  linarith

/-! ### 3. Product-space Efron–Stein variance inequality -/

/-- **Update-invariant Efron–Stein variance inequality** on a finite product of probability
spaces: if `f` is square-integrable and measurable, and for each coordinate `i` the function `g i`
does not depend on the `i`-th coordinate (`g i (Function.update x i y) = g i x`), then the
variance of `f` under `Measure.pi μ` is at most `∑ i, ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ`. -/
theorem variance_pi_le_of_update_invariant
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ))
    (g : ι → (∀ i, α i) → ℝ) (hg_inv : ∀ i x y, g i (Function.update x i y) = g i x)
    (hg_int : ∀ i, Integrable (fun x ↦ (f x - g i x) ^ 2) (Measure.pi μ)) :
    ∫ x, (f x - ∫ x', f x' ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      ∑ i, ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ := by
  have hterm (i : ι) :
      ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ ≤
        ENNReal.ofReal (∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ) := by
    have mp := TauCeti.measurePreserving_update_prod_pi μ i
    let F : (∀ j, α j) × α i → ℝ := fun q ↦ (f (Function.update q.1 i q.2) - g i q.1) ^ 2
    have hF_comp : F = (fun x ↦ (f x - g i x) ^ 2) ∘
        (fun q : (∀ j, α j) × α i ↦ Function.update q.1 i q.2) := by
      funext q
      simp only [F, Function.comp_apply, hg_inv i q.1 q.2]
    have hF_int : Integrable F ((Measure.pi μ).prod (μ i)) := by
      rw [hF_comp]
      exact mp.integrable_comp_of_integrable (hg_int i)
    have hF_eq : ∫ x, (∫ y, F (x, y) ∂μ i) ∂Measure.pi μ =
        ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ := by
      rw [← integral_prod F hF_int]
      have hae_m : AEStronglyMeasurable (fun x ↦ (f x - g i x) ^ 2)
          (((Measure.pi μ).prod (μ i)).map
            (fun q : (∀ j, α j) × α i ↦ Function.update q.1 i q.2)) := by
        rw [mp.map_eq]
        exact (hg_int i).aestronglyMeasurable
      have himap := integral_map mp.measurable.aemeasurable hae_m
      rw [mp.map_eq] at himap
      simpa only [F, hg_inv i] using himap.symm
    have hae : ∀ᵐ x ∂Measure.pi μ,
        evariance (fun y ↦ f (Function.update x i y)) (μ i) ≤
          ENNReal.ofReal (∫ y, F (x, y) ∂μ i) := by
      filter_upwards [TauCeti.ae_memLp_pi_update μ i hL, hF_int.prod_right_ae]
        with x hxL hxI
      have hy_meas : Measurable (fun y ↦ f (Function.update x i y)) :=
        hf.comp (measurable_update'.comp measurable_prodMk_left)
      have hvar_le : variance (fun y ↦ f (Function.update x i y)) (μ i) ≤
          ∫ y, F (x, y) ∂μ i := by
        rw [← variance_sub_const hy_meas.aestronglyMeasurable (g i x)]
        exact variance_le_expectation_sq (hy_meas.sub measurable_const).aestronglyMeasurable
      rw [← ofReal_variance hxL]
      exact ENNReal.ofReal_le_ofReal hvar_le
    calc ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ
        ≤ ∫⁻ x, ENNReal.ofReal (∫ y, F (x, y) ∂μ i) ∂Measure.pi μ := lintegral_mono_ae hae
      _ = ENNReal.ofReal (∫ x, (∫ y, F (x, y) ∂μ i) ∂Measure.pi μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hF_int.integral_prod_left
            (ae_of_all _ fun x ↦ integral_nonneg fun y ↦ sq_nonneg _)]
      _ = ENNReal.ofReal (∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ) := by rw [hF_eq]
  have h_efron := TauCeti.Probability.efronStein μ hf hL
  have h_sum_nonneg : 0 ≤ ∑ i : ι, ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  have h_ofReal :
      ENNReal.ofReal (∫ x, (f x - ∫ x', f x' ∂Measure.pi μ) ^ 2 ∂Measure.pi μ) ≤
        ENNReal.ofReal (∑ i, ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ) := by
    calc ENNReal.ofReal (∫ x, (f x - ∫ x', f x' ∂Measure.pi μ) ^ 2 ∂Measure.pi μ)
        = ENNReal.ofReal (variance f (Measure.pi μ)) := by
          rw [← variance_eq_integral hf.aemeasurable]
      _ = evariance f (Measure.pi μ) := ofReal_variance hL
      _ ≤ ∑ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ :=
          h_efron
      _ ≤ ∑ i, ENNReal.ofReal (∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ENNReal.ofReal (∑ i, ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _]
  exact (ENNReal.ofReal_le_ofReal_iff h_sum_nonneg).1 h_ofReal

/-! ### 4. Concrete `Fin 2` witness -/

/-- Concrete `2 × 2` complex Hermitian witness verifying the trace expectation (`3`), quadratic-form
variance (`7`, matching `Re Tr (M²) = 4 + 1 + 1 + 1`), and second-moment upper bound (`≤ 18`) on
`M = [[2, -i], [i, 1]]`. -/
theorem exists_complexGaussianMatrix_witness :
    Nontrivial (Fin 2) ∧
      let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
      M.PosSemidef ∧
        M.trace = 3 ∧
        ∫ z : Fin 2 → ℂ, star z ⬝ᵥ M *ᵥ z ∂standardComplexGaussianVectorMeasure (Fin 2) = 3 ∧
        (M * M).trace.re = 7 ∧
        ∫ z : Fin 2 → ℂ, ‖star z ⬝ᵥ M *ᵥ z - M.trace‖ ^ 2
          ∂standardComplexGaussianVectorMeasure (Fin 2) = 7 ∧
        ∫ z : Fin 2 → ℂ, (star z ⬝ᵥ M *ᵥ z).re ^ 2
          ∂standardComplexGaussianVectorMeasure (Fin 2) ≤ 2 * M.trace.re ^ 2 := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![Complex.I, 0]]
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  have hM_eq : M = U * Uᴴ := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [M, U, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM : M.PosSemidef := hM_eq ▸ Matrix.posSemidef_self_mul_conjTranspose U
  have htr : M.trace = 3 := by
    simp [M, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hexp :
      ∫ z : Fin 2 → ℂ, star z ⬝ᵥ M *ᵥ z
        ∂standardComplexGaussianVectorMeasure (Fin 2) = 3 := by
    rw [integral_dotProduct_mulVec_standardComplexGaussianVector M, htr]
  have hMM : (M * M).trace.re = 7 := by
    have htrMM : (M * M).trace = (7 : ℂ) := by
      simp [M, Matrix.trace, Fin.sum_univ_two]
      norm_num
    rw [htrMM]
    norm_num
  have hvar :
      ∫ z : Fin 2 → ℂ, ‖star z ⬝ᵥ M *ᵥ z - M.trace‖ ^ 2
        ∂standardComplexGaussianVectorMeasure (Fin 2) = 7 := by
    rw [integral_norm_sq_dotProduct_mulVec_sub_trace hM.isHermitian, hMM]
  have hsec :
      ∫ z : Fin 2 → ℂ, (star z ⬝ᵥ M *ᵥ z).re ^ 2
        ∂standardComplexGaussianVectorMeasure (Fin 2) ≤ 2 * M.trace.re ^ 2 :=
    integral_re_dotProduct_mulVec_sq_le hM
  exact ⟨hM, htr, hexp, hMM, hvar, hsec⟩

end ProbabilityTheory
