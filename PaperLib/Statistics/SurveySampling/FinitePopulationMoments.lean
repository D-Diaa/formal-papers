module

public import PaperLib.Statistics.SurveySampling.CentralLimit
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-Population and Subset Moments for SRSWOR

Finite-population and subset sample means, variances, covariances, and cross-covariance matrices,
the convergence-in-probability predicate (`ProbabilityTheory.tendstoInProb`), algebraic centering
and positive-semidefiniteness identities, and exact simple random sampling without replacement
(SRSWOR) complement symmetry, expectation, variance, and covariance theorems under standard Lean
axioms.
-/

public section

open Filter Finset MeasureTheory Matrix Real Set
open scoped ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Population and Subset Moment Definitions and Identities -/

section Moments

/-- Finite-population mean `N⁻¹ * ∑ i, u i` of a real-valued population vector `u : U → ℝ`. -/
noncomputable def finPopMean {U : Type*} [Fintype U] (u : U → ℝ) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ i : U, u i

/-- Definitional formula for `ProbabilityTheory.finPopMean`. -/
theorem finPopMean_def {U : Type*} [Fintype U] :
    (finPopMean (U := U)) = fun u ↦ (Fintype.card U : ℝ)⁻¹ * ∑ i : U, u i := by rfl

/-- Evaluation formula for `ProbabilityTheory.finPopMean`. -/
@[simp] theorem finPopMean_apply {U : Type*} [Fintype U] (u : U → ℝ) :
    finPopMean u = (Fintype.card U : ℝ)⁻¹ * ∑ i : U, u i := by rfl

/-- Coordinatewise finite-population mean of a vector-valued population `u : U → (J → ℝ)`. -/
noncomputable def finPopVecMean {U J : Type*} [Fintype U] (u : U → (J → ℝ)) (j : J) : ℝ :=
  finPopMean (fun i ↦ u i j)

/-- Definitional formula for `ProbabilityTheory.finPopVecMean`. -/
theorem finPopVecMean_def {U J : Type*} [Fintype U] (u : U → (J → ℝ)) :
    finPopVecMean u = fun j ↦ finPopMean (fun i ↦ u i j) := by rfl

/-- Evaluation formula for `ProbabilityTheory.finPopVecMean`. -/
@[simp] theorem finPopVecMean_apply {U J : Type*} [Fintype U] (u : U → (J → ℝ)) (j : J) :
    finPopVecMean u j = finPopMean (fun i ↦ u i j) := by rfl

/-- Finite-population covariance `(N - 1)⁻¹ * ∑ i, (u i - uBar) * (v i - vBar)`. -/
noncomputable def finPopCov {U : Type*} [Fintype U] (u v : U → ℝ) : ℝ :=
  ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (u i - finPopMean u) * (v i - finPopMean v)

/-- Definitional formula for `ProbabilityTheory.finPopCov`. -/
theorem finPopCov_def {U : Type*} [Fintype U] :
    (finPopCov (U := U)) = fun u v ↦
      ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (u i - finPopMean u) * (v i - finPopMean v) := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.finPopCov`. -/
@[simp] theorem finPopCov_apply {U : Type*} [Fintype U] (u v : U → ℝ) :
    finPopCov u v =
      ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (u i - finPopMean u) * (v i - finPopMean v) := by
  rfl

/-- Finite-population variance `finPopCov u u` of `u : U → ℝ`. -/
noncomputable def finPopVar {U : Type*} [Fintype U] (u : U → ℝ) : ℝ := finPopCov u u

/-- Definitional formula for `ProbabilityTheory.finPopVar`. -/
theorem finPopVar_def {U : Type*} [Fintype U] :
    (finPopVar (U := U)) = fun u ↦ finPopCov u u := by rfl

/-- Evaluation formula for `ProbabilityTheory.finPopVar`. -/
@[simp] theorem finPopVar_apply {U : Type*} [Fintype U] (u : U → ℝ) :
    finPopVar u = finPopCov u u := by rfl

/-- Finite-population cross-covariance matrix between vector-valued populations `u` and `v`. -/
noncomputable def finPopVecCov {U J K : Type*} [Fintype U]
    (u : U → (J → ℝ)) (v : U → (K → ℝ)) : Matrix J K ℝ :=
  Matrix.of fun j k ↦ finPopCov (fun i ↦ u i j) (fun i ↦ v i k)

/-- Definitional formula for `ProbabilityTheory.finPopVecCov`. -/
theorem finPopVecCov_def {U J K : Type*} [Fintype U] (u : U → (J → ℝ)) (v : U → (K → ℝ)) :
    finPopVecCov u v = Matrix.of fun j k ↦ finPopCov (fun i ↦ u i j) (fun i ↦ v i k) := by rfl

/-- Entry evaluation for `ProbabilityTheory.finPopVecCov`. -/
@[simp] theorem finPopVecCov_apply {U J K : Type*} [Fintype U]
    (u : U → (J → ℝ)) (v : U → (K → ℝ)) (j : J) (k : K) :
    finPopVecCov u v j k = finPopCov (fun i ↦ u i j) (fun i ↦ v i k) := by rfl

/-- Finite-population covariance matrix `finPopVecCov u u` of a vector-valued population `u`. -/
noncomputable def finPopVecVar {U J : Type*} [Fintype U] (u : U → (J → ℝ)) : Matrix J J ℝ :=
  finPopVecCov u u

/-- Definitional formula for `ProbabilityTheory.finPopVecVar`. -/
theorem finPopVecVar_def {U J : Type*} [Fintype U] (u : U → (J → ℝ)) :
    finPopVecVar u = finPopVecCov u u := by rfl

/-- Entry evaluation for `ProbabilityTheory.finPopVecVar`. -/
@[simp] theorem finPopVecVar_apply {U J : Type*} [Fintype U] (u : U → (J → ℝ)) (j k : J) :
    finPopVecVar u j k = finPopVecCov u u j k := by rfl

/-- Subset sample mean `|S|⁻¹ * ∑ i ∈ S, u i` on a finite subset `S : Finset U`. -/
noncomputable def subMean {U : Type*} (S : Finset U) (u : U → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ i ∈ S, u i

/-- Definitional formula for `ProbabilityTheory.subMean`. -/
theorem subMean_def {U : Type*} (S : Finset U) :
    subMean S = fun u ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, u i := by rfl

/-- Evaluation formula for `ProbabilityTheory.subMean`. -/
@[simp] theorem subMean_apply {U : Type*} (S : Finset U) (u : U → ℝ) :
    subMean S u = (S.card : ℝ)⁻¹ * ∑ i ∈ S, u i := by rfl

/-- Coordinatewise subset sample mean of a vector-valued population `u : U → (J → ℝ)`. -/
noncomputable def subVecMean {U J : Type*} (S : Finset U) (u : U → (J → ℝ)) (j : J) : ℝ :=
  subMean S (fun i ↦ u i j)

/-- Definitional formula for `ProbabilityTheory.subVecMean`. -/
theorem subVecMean_def {U J : Type*} (S : Finset U) (u : U → (J → ℝ)) :
    subVecMean S u = fun j ↦ subMean S (fun i ↦ u i j) := by rfl

/-- Evaluation formula for `ProbabilityTheory.subVecMean`. -/
@[simp] theorem subVecMean_apply {U J : Type*} (S : Finset U) (u : U → (J → ℝ)) (j : J) :
    subVecMean S u j = subMean S (fun i ↦ u i j) := by rfl

/-- Empirical subset covariance `|S|⁻¹ * ∑ i ∈ S, (u i - subMean S u) * (v i - subMean S v)`. -/
noncomputable def subCov {U : Type*} (S : Finset U) (u v : U → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ i ∈ S, (u i - subMean S u) * (v i - subMean S v)

/-- Definitional formula for `ProbabilityTheory.subCov`. -/
theorem subCov_def {U : Type*} (S : Finset U) :
    subCov S = fun u v ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, (u i - subMean S u) * (v i - subMean S v) := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.subCov`. -/
@[simp] theorem subCov_apply {U : Type*} (S : Finset U) (u v : U → ℝ) :
    subCov S u v = (S.card : ℝ)⁻¹ * ∑ i ∈ S, (u i - subMean S u) * (v i - subMean S v) := by rfl

/-- Empirical subset cross-covariance matrix between vector-valued populations `u` and `v`. -/
noncomputable def subVecCov {U J K : Type*} (S : Finset U)
    (u : U → (J → ℝ)) (v : U → (K → ℝ)) : Matrix J K ℝ :=
  Matrix.of fun j k ↦ subCov S (fun i ↦ u i j) (fun i ↦ v i k)

/-- Definitional formula for `ProbabilityTheory.subVecCov`. -/
theorem subVecCov_def {U J K : Type*} (S : Finset U) (u : U → (J → ℝ)) (v : U → (K → ℝ)) :
    subVecCov S u v = Matrix.of fun j k ↦ subCov S (fun i ↦ u i j) (fun i ↦ v i k) := by rfl

/-- Entry evaluation for `ProbabilityTheory.subVecCov`. -/
@[simp] theorem subVecCov_apply {U J K : Type*} (S : Finset U)
    (u : U → (J → ℝ)) (v : U → (K → ℝ)) (j : J) (k : K) :
    subVecCov S u v j k = subCov S (fun i ↦ u i j) (fun i ↦ v i k) := by rfl

/-- Convergence in probability to a constant `c : E` along a filter `l` across varying probability
spaces `(Ω k, μ k)`: for every `ε > 0`, `(μ k).real {ω | ε ≤ dist (X k ω) c} → 0`. -/
def tendstoInProb {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] (μ : (k : ι) → Measure (Ω k)) (X : (k : ι) → Ω k → E)
    (l : Filter ι) (c : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (μ k).real {ω | ε ≤ dist (X k ω) c}) l (𝓝 0)

/-- Definitional formula for `ProbabilityTheory.tendstoInProb`. -/
theorem tendstoInProb_def {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] (μ : (k : ι) → Measure (Ω k)) (X : (k : ι) → Ω k → E)
    (l : Filter ι) (c : E) :
    tendstoInProb μ X l c =
      (∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (μ k).real {ω | ε ≤ dist (X k ω) c}) l (𝓝 0)) := by rfl

/-- Equivalence characterization for `ProbabilityTheory.tendstoInProb`. -/
@[simp] theorem tendstoInProb_iff {ι E : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    [PseudoMetricSpace E] {μ : (k : ι) → Measure (Ω k)} {X : (k : ι) → Ω k → E}
    {l : Filter ι} {c : E} :
    tendstoInProb μ X l c ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (μ k).real {ω | ε ≤ dist (X k ω) c}) l (𝓝 0) := by
  exact Iff.rfl

private lemma sum_sub_mul_sub {U : Type*} (S : Finset U) (hS : S.Nonempty) (u v : U → ℝ) :
    ∑ i ∈ S, (u i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, u j) *
        (v i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, v j) =
      (∑ i ∈ S, u i * v i) - (S.card : ℝ)⁻¹ * (∑ i ∈ S, u i) * (∑ i ∈ S, v i) := by
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  set a := (S.card : ℝ)⁻¹ * ∑ j ∈ S, u j
  set b := (S.card : ℝ)⁻¹ * ∑ j ∈ S, v j
  calc ∑ i ∈ S, (u i - a) * (v i - b)
      = ∑ i ∈ S, ((u i * v i - a * v i) - (u i * b - a * b)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i ∈ S, u i * v i) - a * (∑ i ∈ S, v i) -
          ((∑ i ∈ S, u i) * b - (S.card : ℝ) * (a * b)) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, nsmul_eq_mul]; ring
    _ = (∑ i ∈ S, u i * v i) - (S.card : ℝ)⁻¹ * (∑ i ∈ S, u i) * (∑ i ∈ S, v i) := by
        dsimp only [a, b]; field_simp [hc]; ring

/-- Constant finite-population mean equals the constant on any nonempty finite population. -/
theorem finPopMean_const {U : Type*} [Fintype U] [Nonempty U] (c : ℝ) :
    finPopMean (fun _ : U ↦ c) = c := by
  simp only [finPopMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Additivity of `ProbabilityTheory.finPopMean`. -/
theorem finPopMean_add {U : Type*} [Fintype U] (u v : U → ℝ) :
    finPopMean (u + v) = finPopMean u + finPopMean v := by
  simp [finPopMean_apply, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `ProbabilityTheory.finPopMean`. -/
theorem finPopMean_sub {U : Type*} [Fintype U] (u v : U → ℝ) :
    finPopMean (u - v) = finPopMean u - finPopMean v := by
  simp [finPopMean_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `ProbabilityTheory.finPopMean`. -/
theorem finPopMean_smul {U : Type*} [Fintype U] (c : ℝ) (u : U → ℝ) :
    finPopMean (c • u) = c * finPopMean u := by
  simp only [finPopMean_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Symmetry of finite-population covariance `ProbabilityTheory.finPopCov`. -/
theorem finPopCov_symm {U : Type*} [Fintype U] (u v : U → ℝ) :
    finPopCov u v = finPopCov v u := by
  simp only [finPopCov_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Diagonal finite-population covariance equals `ProbabilityTheory.finPopVar`. -/
theorem finPopCov_self {U : Type*} [Fintype U] (u : U → ℝ) :
    finPopCov u u = finPopVar u := by rfl

/-- Nonnegativity of `ProbabilityTheory.finPopVar` on any finite population. -/
theorem finPopVar_nonneg {U : Type*} [Fintype U] (u : U → ℝ) : 0 ≤ finPopVar u := by
  by_cases hU : 2 ≤ Fintype.card U
  · have hN1 : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
      linarith
    exact mul_nonneg (inv_nonneg.mpr hN1.le) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · have h01 : Fintype.card U = 0 ∨ Fintype.card U = 1 := by omega
    rcases h01 with h0 | h1
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp h0; simp
    · simp [h1]

/-- Finite-population covariance matrix `finPopVecVar u` is positive semidefinite. -/
theorem finPopVecVar_posSemidef {U J : Type*} [Fintype U] [Finite J] (u : U → (J → ℝ)) :
    (finPopVecVar u).PosSemidef := by
  have _ : Fintype J := Fintype.ofFinite J
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    ext j k
    rw [Matrix.conjTranspose_apply, star_trivial, finPopVecVar_apply, finPopVecVar_apply,
      finPopVecCov_apply, finPopVecCov_apply, finPopCov_symm], fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (finPopVecVar u *ᵥ x) =
      ((Fintype.card U : ℝ) - 1)⁻¹ *
        ∑ i : U, (∑ j : J, x j * (u i j - finPopVecMean u j)) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, finPopVecVar_apply, finPopVecCov_apply,
      finPopCov_apply, finPopVecMean_apply, sq]
    calc ∑ j : J, x j * ∑ k : J,
            ((Fintype.card U : ℝ) - 1)⁻¹ *
              (∑ i : U, (u i j - finPopMean (fun i' ↦ u i' j)) *
                (u i k - finPopMean (fun i' ↦ u i' k))) * x k
        = ∑ j : J, ∑ k : J, ∑ i : U, ((Fintype.card U : ℝ) - 1)⁻¹ *
            (x j * (u i j - finPopMean (fun i' ↦ u i' j)) *
              (x k * (u i k - finPopMean (fun i' ↦ u i' k)))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : U, ∑ j : J, ∑ k : J, ((Fintype.card U : ℝ) - 1)⁻¹ *
            (x j * (u i j - finPopMean (fun i' ↦ u i' j)) *
              (x k * (u i k - finPopMean (fun i' ↦ u i' k)))) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad]
  by_cases hU : 2 ≤ Fintype.card U
  · have hN1 : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
      linarith
    exact mul_nonneg (inv_nonneg.mpr hN1.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have h01 : Fintype.card U = 0 ∨ Fintype.card U = 1 := by omega
    rcases h01 with h0 | h1
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp h0; simp
    · simp [h1]

/-- Finite-population covariance expansion: for `2 ≤ Fintype.card U`,
`((N - 1) / N) * finPopCov u v = finPopMean (u * v) - finPopMean u * finPopMean v`. -/
theorem finPopCov_eq_finPopMean_mul_sub {U : Type*} [Fintype U]
    (hU : 2 ≤ Fintype.card U) (u v : U → ℝ) :
    (((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ)) * finPopCov u v =
      finPopMean (u * v) - finPopMean u * finPopMean v := by
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have hne : (Finset.univ : Finset U).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  simp only [finPopCov_apply, finPopMean_apply, Pi.mul_apply]
  have h := sum_sub_mul_sub Finset.univ hne u v
  simp only [Finset.card_univ] at h
  rw [h]; field_simp [hN_ne, hN1_ne]

/-- Additivity of subset sample means `ProbabilityTheory.subMean`. -/
theorem subMean_add {U : Type*} (S : Finset U) (u v : U → ℝ) :
    subMean S (u + v) = subMean S u + subMean S v := by
  simp [subMean_apply, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of subset sample means `ProbabilityTheory.subMean`. -/
theorem subMean_sub {U : Type*} (S : Finset U) (u v : U → ℝ) :
    subMean S (u - v) = subMean S u - subMean S v := by
  simp [subMean_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of subset sample means `ProbabilityTheory.subMean`. -/
theorem subMean_smul {U : Type*} (S : Finset U) (c : ℝ) (u : U → ℝ) :
    subMean S (c • u) = c * subMean S u := by
  simp only [subMean_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Constant subset sample mean equals the constant on any nonempty subset `S`. -/
theorem subMean_const {U : Type*} {S : Finset U} (hS : S.Nonempty) (c : ℝ) :
    subMean S (fun _ : U ↦ c) = c := by
  simp only [subMean_apply, Finset.sum_const, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hS.card_ne_zero]

/-- Subset covariance expansion: on any nonempty subset `S`,
`subCov S u v = subMean S (u * v) - subMean S u * subMean S v`. -/
theorem subCov_eq_subMean_mul_sub {U : Type*} {S : Finset U} (hS : S.Nonempty) (u v : U → ℝ) :
    subCov S u v = subMean S (u * v) - subMean S u * subMean S v := by
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp only [subCov_apply, subMean_apply, Pi.mul_apply]
  rw [sum_sub_mul_sub S hS u v]; field_simp [hc]

/-- Complement mean-centering identity: if `S.card = n` with `1 ≤ n < Fintype.card U`, then
`subMean Sᶜ u - finPopMean u = - (n / (N - n)) * (subMean S u - finPopMean u)`. -/
theorem subMean_compl_sub_finPopMean {U : Type*} [Fintype U] [DecidableEq U]
    {S : Finset U} {n : ℕ} (hcard : S.card = n) (hn1 : 1 ≤ n) (hnN : n < Fintype.card U)
    (u : U → ℝ) :
    subMean Sᶜ u - finPopMean u =
      -((n : ℝ) / ((Fintype.card U : ℝ) - (n : ℝ))) * (subMean S u - finPopMean u) := by
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn_ne : (Fintype.card U : ℝ) - (n : ℝ) ≠ 0 := by
    have : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  have hcompl_card : (Sᶜ.card : ℝ) = (Fintype.card U : ℝ) - (n : ℝ) := by
    rw [Finset.card_compl, hcard, Nat.cast_sub hnN.le]
  have hSc : ∑ i ∈ Sᶜ, u i = (∑ i : U, u i) - ∑ i ∈ S, u i := by
    linarith [Finset.sum_add_sum_compl S u]
  simp only [subMean_apply, finPopMean_apply, hcard, hcompl_card, hSc]
  field_simp [hN_ne, hn_ne, hNn_ne]; ring

end Moments

/-! ### 2. Exact SRSWOR Complement Symmetry, Expectation, Variance, and Covariance -/

section SRSWORMoments

/-- Under `uniformSubsetMeasure U n`, almost every sampled subset `S` has cardinality `n`. -/
theorem ae_card_eq_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ} :
    ∀ᵐ S ∂(uniformSubsetMeasure U n), S.card = n := by
  have hmem : ∀ᵐ S ∂(uniformSubsetMeasure U n),
      S ∈ (Finset.univ : Finset U).powersetCard n := by
    rw [uniformSubsetMeasure_def, ae_iff]
    exact (uniformOn_eq_zero_iff (Finset.finite_toSet _)).mpr (by ext S; simp)
  filter_upwards [hmem] with S hS using (Finset.mem_powersetCard.mp hS).2

/-- Complement symmetry of SRSWOR: the pushforward of `uniformSubsetMeasure U n` under `S ↦ Sᶜ`
is `uniformSubsetMeasure U (Fintype.card U - n)`. -/
theorem map_compl_uniformSubsetMeasure {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ}
    (hnN : n ≤ Fintype.card U) :
    (uniformSubsetMeasure U n).map (fun S : Finset U ↦ Sᶜ) =
      uniformSubsetMeasure U (Fintype.card U - n) := by
  refine Measure.ext_of_singleton fun T ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton T),
    uniformSubsetMeasure_def, uniformSubsetMeasure_def]
  have hpre : (fun S : Finset U ↦ Sᶜ) ⁻¹' ({T} : Set (Finset U)) =
      (({Tᶜ} : Finset (Finset U)) : Set (Finset U)) := by
    ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton]
    exact ⟨fun h ↦ by rw [← h, compl_compl], fun h ↦ by rw [h, compl_compl]⟩
  have hsing : ({T} : Set (Finset U)) = (({T} : Finset (Finset U)) : Set (Finset U)) := by simp
  rw [hpre, uniformOn_apply_finset, hsing, uniformOn_apply_finset]
  have hcard : ((Finset.univ : Finset U).powersetCard n).card =
      ((Finset.univ : Finset U).powersetCard (Fintype.card U - n)).card := by
    simp only [Finset.card_powersetCard, Finset.card_univ]; exact (Nat.choose_symm hnN).symm
  rw [hcard]
  congr 1
  by_cases hT : T ∈ (Finset.univ : Finset U).powersetCard (Fintype.card U - n)
  · have hTc : Tᶜ ∈ (Finset.univ : Finset U).powersetCard n := by
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
      rw [Finset.card_compl, hT, Nat.sub_sub_self hnN]
    rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hTc),
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hT)]; simp
  · have hTc : Tᶜ ∉ (Finset.univ : Finset U).powersetCard n := fun h ↦ hT <| by
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at h ⊢
      rw [← compl_compl T, Finset.card_compl, h]
    rw [Finset.inter_singleton_of_notMem hTc, Finset.inter_singleton_of_notMem hT]

/-- Exact expectation of `subMean S u` under `uniformSubsetMeasure U n` for `1 ≤ n ≤ N`. -/
theorem integral_subMean_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (u : U → ℝ) :
    ∫ S, subMean S u ∂(uniformSubsetMeasure U n) = finPopMean u := by
  have hcongr : (fun S ↦ subMean S u) =ᵐ[uniformSubsetMeasure U n]
      fun S ↦ (n : ℝ)⁻¹ * ∑ i ∈ S, u i := by
    filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hS using by rw [subMean_apply, hS]
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_sum_uniformSubsetMeasure hn1 hnN u, finPopMean_apply]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- Exact finite-population variance of `subMean S u` under `uniformSubsetMeasure U n`. -/
theorem variance_subMean_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (u : U → ℝ) :
    Var[fun S ↦ subMean S u; uniformSubsetMeasure U n] =
      (1 - (n : ℝ) / (Fintype.card U : ℝ)) * (finPopVar u / (n : ℝ)) := by
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN
  have hcongr : (fun S ↦ subMean S u) =ᵐ[uniformSubsetMeasure U n]
      fun S ↦ (n : ℝ)⁻¹ * ∑ i ∈ S, u i := by
    filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hS using by rw [subMean_apply, hS]
  rw [variance_congr hcongr, variance_const_mul,
    variance_sum_uniformSubsetMeasure hU hn1 hnN u]
  simp only [finPopVar_apply, finPopCov_apply, finPopMean_apply]
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  rw [show ∑ i : U, (u i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j) *
      (u i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j) =
      ∑ i : U, (u i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, u j) ^ 2 from
    Finset.sum_congr rfl fun _ _ ↦ (sq _).symm]
  field_simp [hN_ne, hn_ne, hN1_ne]

/-- Exact finite-population covariance of `subMean S u` and `subMean S v` under
`uniformSubsetMeasure U n`. -/
theorem covariance_subMean_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (u v : U → ℝ) :
    cov[fun S ↦ subMean S u, fun S ↦ subMean S v; uniformSubsetMeasure U n] =
      (1 - (n : ℝ) / (Fintype.card U : ℝ)) * (finPopCov u v / (n : ℝ)) := by
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN
  have hvar_add := variance_add (μ := uniformSubsetMeasure U n)
    (X := fun S ↦ subMean S u) (Y := fun S ↦ subMean S v) MemLp.of_discrete MemLp.of_discrete
  rw [show ((fun S ↦ subMean S u) + fun S ↦ subMean S v) = fun S ↦ subMean S (u + v) from
      funext fun S ↦ (subMean_add S u v).symm,
    variance_subMean_uniformSubsetMeasure hU hn1 hnN (u + v),
    variance_subMean_uniformSubsetMeasure hU hn1 hnN u,
    variance_subMean_uniformSubsetMeasure hU hn1 hnN v] at hvar_add
  have hfin_add : finPopVar (u + v) = finPopVar u + 2 * finPopCov u v + finPopVar v := by
    simp only [finPopVar_apply, finPopCov_apply, finPopMean_add, Pi.add_apply]
    have hsplit : ∑ i : U, (u i + v i - (finPopMean u + finPopMean v)) *
          (u i + v i - (finPopMean u + finPopMean v)) =
        (∑ i : U, (u i - finPopMean u) * (u i - finPopMean u)) +
        2 * (∑ i : U, (u i - finPopMean u) * (v i - finPopMean v)) +
        (∑ i : U, (v i - finPopMean v) * (v i - finPopMean v)) := by
      calc _ = ∑ i : U, ((u i - finPopMean u) * (u i - finPopMean u) +
            2 * ((u i - finPopMean u) * (v i - finPopMean v)) +
            (v i - finPopMean v) * (v i - finPopMean v)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]; ring
  rw [hfin_add] at hvar_add; ring_nf at hvar_add ⊢; linarith

end SRSWORMoments

end ProbabilityTheory
