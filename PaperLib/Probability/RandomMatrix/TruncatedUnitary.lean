module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Topology.Instances.Matrix

/-!
# Haar Unitary Measures and Truncated Unitary Ensembles

Normalized Haar probability measures on `Matrix.unitaryGroup (Fin L) ℂ` and truncated Haar
unitary corner ensembles (`ProbabilityTheory.unitaryCornerMeasure` and
`ProbabilityTheory.scaledTruncatedUnitaryMeasure`), together with unitary and submatrix invariances,
orthonormal column extension to unitary matrices, exact entry second moments, and uniform `p!`
moment upper bounds.

## Main declarations

* `ProbabilityTheory.unitaryHaarProbMeasure`: normalized Haar probability measure on
  `Matrix.unitaryGroup (Fin L) ℂ`.
* `ProbabilityTheory.unitaryCornerMeasure`, `ProbabilityTheory.scaledTruncatedUnitaryMeasure`:
  top-left `m × n` submatrix law of a Haar unitary matrix and the `√L`-rescaled square truncated
  unitary ensemble.
* Invariances and extension: `map_mul_left_unitaryHaarProbMeasure`,
  `map_mul_right_unitaryHaarProbMeasure`, `map_inv_unitaryHaarProbMeasure`,
  `unitaryHaarProbMeasure_eq_of_isMulLeftInvariant`,
  `map_submatrix_unitaryHaarProbMeasure_eq_unitaryCornerMeasure`,
  `map_submatrix_castLE_unitaryCornerMeasure`, `map_unitary_mul_unitaryCornerMeasure`,
  `map_mul_unitary_unitaryCornerMeasure`, `map_unitary_mul_scaledTruncatedUnitaryMeasure`,
  `map_mul_unitary_scaledTruncatedUnitaryMeasure`, `exists_unitaryGroup_cols_eq`,
  `exists_unitaryGroup_col_zero_eq`.
* Moment estimates and witnesses: `integral_norm_sq_entry_unitaryHaarProbMeasure`,
  `integrable_norm_sq_pow_unitaryHaarProbMeasure`,
  `integral_scaled_norm_sq_pow_unitaryHaarProbMeasure`,
  `integrable_norm_sq_pow_entry_scaledTruncatedUnitaryMeasure`,
  `integral_norm_sq_pow_entry_scaledTruncatedUnitaryMeasure_le`, and
  `unitaryCornerMeasure_one_two_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

local instance instSecondCountableUnitaryGroupFin (L : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin L) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin L) (Fin L) ℂ) Subtype.val

local instance instBorelSpaceUnitaryGroupFin (L : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin L) ℂ) :=
  Subtype.borelSpace _

local instance instMeasurableMul₂UnitaryGroupFin (L : ℕ) :
    MeasurableMul₂ (Matrix.unitaryGroup (Fin L) ℂ) :=
  ContinuousMul.measurableMul₂

local instance instMeasurableInvUnitaryGroupFin (L : ℕ) :
    MeasurableInv (Matrix.unitaryGroup (Fin L) ℂ) :=
  ⟨continuous_inv.measurable⟩

private lemma measurable_matrix_const_mul {l m n : Type*} [Fintype m] (U : Matrix l m ℂ) :
    Measurable (fun A : Matrix m n ℂ ↦ U * A) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul Matrix.measurable_apply

private lemma measurable_matrix_mul_const {l m n : Type*} [Fintype m] (V : Matrix m n ℂ) :
    Measurable (fun A : Matrix l m ℂ ↦ A * V) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun r _ ↦ Matrix.measurable_apply.mul measurable_const

private lemma measurable_matrix_smul_const {m n : Type*} (c : ℂ) :
    Measurable (fun A : Matrix m n ℂ ↦ c • A) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.mul Matrix.measurable_apply

private lemma measurable_matrix_mulVec {ι κ : Type*} [Fintype ι] (L : Matrix κ ι ℂ) :
    Measurable (fun f : ι → ℂ ↦ L *ᵥ f) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma properComplexGaussianMeasure_map_mulVec_one {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (L : Matrix κ ι ℂ) (hL : L * Lᴴ = 1) :
    (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map (fun f ↦ L *ᵥ f) =
      properComplexGaussianMeasure (0 : κ → ℂ) (1 : Matrix κ κ ℂ) := by
  have hmap := map_affine_properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.PosSemidef.one (n := ι) (R := ℂ)) L 0
  simp only [Matrix.mulVec_zero, add_zero, Matrix.mul_one, hL] at hmap
  exact hmap

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma star_mul_self_im (z : ℂ) : (star z * z).im = 0 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]

private lemma unitaryGroup_coe_mul {L : ℕ} (A B : Matrix.unitaryGroup (Fin L) ℂ) :
    ((A * B : Matrix.unitaryGroup (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ) =
      (A : Matrix (Fin L) (Fin L) ℂ) * (B : Matrix (Fin L) (Fin L) ℂ) := rfl

private lemma mul_permutationUnitary_apply {L : ℕ} (U : Matrix.unitaryGroup (Fin L) ℂ)
    (σ : Equiv.Perm (Fin L)) (i j : Fin L) :
    ((U * Matrix.permutationUnitary σ : Matrix.unitaryGroup (Fin L) ℂ) :
      Matrix (Fin L) (Fin L) ℂ) i j = (U : Matrix (Fin L) (Fin L) ℂ) i (σ j) := by
  rw [unitaryGroup_coe_mul, Matrix.coe_permutationUnitary, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_apply]
  have hsymm : σ⁻¹.toPEquiv.symm j = some (σ j) := by
    rw [← Equiv.toPEquiv_symm]
    rfl
  rw [hsymm]

private lemma permutationUnitary_inv_mul_apply {L : ℕ} (σ : Equiv.Perm (Fin L))
    (U : Matrix.unitaryGroup (Fin L) ℂ) (i j : Fin L) :
    ((Matrix.permutationUnitary σ⁻¹ * U : Matrix.unitaryGroup (Fin L) ℂ) :
      Matrix (Fin L) (Fin L) ℂ) i j = (U : Matrix (Fin L) (Fin L) ℂ) (σ i) j := by
  rw [unitaryGroup_coe_mul, Matrix.coe_permutationUnitary, inv_inv, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_mul_apply]
  rfl

private lemma unitaryGroup_sum_row_norm_sq {L : ℕ} (U : Matrix.unitaryGroup (Fin L) ℂ)
    (i : Fin L) :
    ∑ j : Fin L, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2 = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [Matrix.star_eq_conjTranspose] at hU
  have hii := congrFun (congrFun hU i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
  have hre := congrArg Complex.re hii
  simp only [Complex.re_sum, Complex.one_re] at hre
  refine hre.symm ▸ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, star_mul_self_re]

private lemma continuous_sum_univ {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {n : ℕ} {f : Fin n → α → β}
    (hf : ∀ k, Continuous (f k)) : Continuous (fun x ↦ ∑ k : Fin n, f k x) := by
  classical
  have h : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
    intro s
    refine Finset.induction_on s continuous_const fun a s ha hs ↦ ?_
    have hadd : Continuous (fun x ↦ f a x + ∑ k ∈ s, f k x) := (hf a).add hs
    simpa only [Finset.sum_insert ha] using hadd
  exact h Finset.univ

/-- Normalized Haar probability measure on the finite-dimensional unitary group
`Matrix.unitaryGroup (Fin L) ℂ`. -/
def unitaryHaarProbMeasure (L : ℕ) : Measure (Matrix.unitaryGroup (Fin L) ℂ) :=
  TauCeti.haarProb (Matrix.unitaryGroup (Fin L) ℂ)

/-- Definitional expansion of `ProbabilityTheory.unitaryHaarProbMeasure`. -/
theorem unitaryHaarProbMeasure_def (L : ℕ) :
    unitaryHaarProbMeasure L = TauCeti.haarProb (Matrix.unitaryGroup (Fin L) ℂ) := by
  rw [unitaryHaarProbMeasure]

instance instIsProbabilityMeasureUnitaryHaarProbMeasure (L : ℕ) :
    IsProbabilityMeasure (unitaryHaarProbMeasure L) := by
  rw [unitaryHaarProbMeasure_def]
  exact TauCeti.isProbabilityMeasure_haarProb (Matrix.unitaryGroup (Fin L) ℂ)

/-- Left multiplication invariance of `ProbabilityTheory.unitaryHaarProbMeasure`. -/
theorem map_mul_left_unitaryHaarProbMeasure {L : ℕ} (U₀ : Matrix.unitaryGroup (Fin L) ℂ) :
    (unitaryHaarProbMeasure L).map (fun U ↦ U₀ * U) = unitaryHaarProbMeasure L := by
  rw [unitaryHaarProbMeasure_def]
  exact MeasureTheory.map_mul_left_eq_self _ U₀

/-- Right multiplication invariance of `ProbabilityTheory.unitaryHaarProbMeasure`. -/
theorem map_mul_right_unitaryHaarProbMeasure {L : ℕ} (V₀ : Matrix.unitaryGroup (Fin L) ℂ) :
    (unitaryHaarProbMeasure L).map (fun U ↦ U * V₀) = unitaryHaarProbMeasure L := by
  rw [unitaryHaarProbMeasure_def]
  exact MeasureTheory.map_mul_right_eq_self _ V₀

/-- Inversion invariance of `ProbabilityTheory.unitaryHaarProbMeasure`. -/
@[simp]
theorem map_inv_unitaryHaarProbMeasure (L : ℕ) :
    (unitaryHaarProbMeasure L).map Inv.inv = unitaryHaarProbMeasure L := by
  rw [unitaryHaarProbMeasure_def]
  exact Measure.map_inv_eq_self _

/-- Any left-invariant Borel probability measure on `Matrix.unitaryGroup (Fin L) ℂ` equals
`ProbabilityTheory.unitaryHaarProbMeasure L`. -/
theorem unitaryHaarProbMeasure_eq_of_isMulLeftInvariant {L : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin L) ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ = unitaryHaarProbMeasure L := by
  rw [unitaryHaarProbMeasure_def]
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin L) ℂ)) ?_
  have : IsProbabilityMeasure (TauCeti.haarProb (Matrix.unitaryGroup (Fin L) ℂ)) :=
    TauCeti.isProbabilityMeasure_haarProb (Matrix.unitaryGroup (Fin L) ℂ)
  rw [measure_univ, measure_univ]

/-- The top-left `m × n` corner ensemble of a Haar-distributed `L × L` unitary matrix. -/
def unitaryCornerMeasure (m n L : ℕ) (hm : m ≤ L) (hn : n ≤ L) :
    Measure (Matrix (Fin m) (Fin n) ℂ) :=
  (unitaryHaarProbMeasure L).map
    fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
      (U : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hm) (Fin.castLE hn)

/-- Definitional expansion of `ProbabilityTheory.unitaryCornerMeasure`. -/
theorem unitaryCornerMeasure_def (m n L : ℕ) (hm : m ≤ L) (hn : n ≤ L) :
    unitaryCornerMeasure m n L hm hn =
      (unitaryHaarProbMeasure L).map
        fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
          (U : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hm) (Fin.castLE hn) := by
  rw [unitaryCornerMeasure]

private lemma continuous_unitaryGroup_apply {L : ℕ} (i j : Fin L) :
    Continuous (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦ (U : Matrix (Fin L) (Fin L) ℂ) i j) :=
  (continuous_apply_apply i j).comp continuous_subtype_val

private lemma measurable_unitarySubmatrix {m n L : ℕ} (r : Fin m → Fin L) (c : Fin n → Fin L) :
    Measurable (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
      (U : Matrix (Fin L) (Fin L) ℂ).submatrix r c) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  exact (continuous_unitaryGroup_apply (r i) (c j)).measurable

instance instIsProbabilityMeasureUnitaryCornerMeasure (m n L : ℕ) (hm : m ≤ L) (hn : n ≤ L) :
    IsProbabilityMeasure (unitaryCornerMeasure m n L hm hn) := by
  rw [unitaryCornerMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_unitarySubmatrix _ _).aemeasurable).mpr inferInstance

/-- The `√L`-rescaled `n × n` truncated Haar unitary ensemble `P_{n, L}`. -/
def scaledTruncatedUnitaryMeasure (n L : ℕ) (hn : n ≤ L) :
    Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (unitaryCornerMeasure n n L hn hn).map fun A ↦ ((Real.sqrt L : ℝ) : ℂ) • A

/-- Definitional expansion of `ProbabilityTheory.scaledTruncatedUnitaryMeasure`. -/
theorem scaledTruncatedUnitaryMeasure_def (n L : ℕ) (hn : n ≤ L) :
    scaledTruncatedUnitaryMeasure n L hn =
      (unitaryCornerMeasure n n L hn hn).map fun A ↦ ((Real.sqrt L : ℝ) : ℂ) • A := by
  rw [scaledTruncatedUnitaryMeasure]

instance instIsProbabilityMeasureScaledTruncatedUnitaryMeasure (n L : ℕ) (hn : n ≤ L) :
    IsProbabilityMeasure (scaledTruncatedUnitaryMeasure n L hn) := by
  rw [scaledTruncatedUnitaryMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_matrix_smul_const _).aemeasurable).mpr inferInstance

/-- Any `m × n` submatrix of a Haar unitary matrix chosen via injective row and column
embeddings has law `ProbabilityTheory.unitaryCornerMeasure m n L hm hn`. -/
theorem map_submatrix_unitaryHaarProbMeasure_eq_unitaryCornerMeasure {m n L : ℕ}
    (r : Fin m ↪ Fin L) (c : Fin n ↪ Fin L) (hm : m ≤ L) (hn : n ≤ L) :
    (unitaryHaarProbMeasure L).map
        (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦ (U : Matrix (Fin L) (Fin L) ℂ).submatrix r c) =
      unitaryCornerMeasure m n L hm hn := by
  obtain ⟨σr, hσr⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hm) r (Fin.castLE_injective hm) r.injective
  obtain ⟨σc, hσc⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hn) c (Fin.castLE_injective hn) c.injective
  let Pr : Matrix.unitaryGroup (Fin L) ℂ := Matrix.permutationUnitary σr⁻¹
  let Pc : Matrix.unitaryGroup (Fin L) ℂ := Matrix.permutationUnitary σc
  have hcomp :
      (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦ (U : Matrix (Fin L) (Fin L) ℂ).submatrix r c) =
        (fun W : Matrix.unitaryGroup (Fin L) ℂ ↦
          (W : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hm) (Fin.castLE hn)) ∘
          (fun U ↦ Pr * U * Pc) := by
    ext U i j
    simp only [Function.comp_apply, Matrix.submatrix_apply, Pr, Pc]
    rw [mul_permutationUnitary_apply, permutationUnitary_inv_mul_apply, hσr i, hσc j]
  have hmul : (unitaryHaarProbMeasure L).map (fun U ↦ Pr * U * Pc) = unitaryHaarProbMeasure L := by
    have h1 : (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦ Pr * U * Pc) =
        (fun W ↦ W * Pc) ∘ (fun U ↦ Pr * U) := rfl
    rw [h1, ← Measure.map_map (continuous_mul_const Pc).measurable
      (continuous_const_mul Pr).measurable, map_mul_left_unitaryHaarProbMeasure Pr,
      map_mul_right_unitaryHaarProbMeasure Pc]
  have hmap_meas : Measurable (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦ Pr * U * Pc) :=
    ((continuous_mul_const Pc).comp (continuous_const_mul Pr)).measurable
  rw [unitaryCornerMeasure_def, hcomp,
    ← Measure.map_map (measurable_unitarySubmatrix _ _) hmap_meas, hmul]

/-- Taking the top-left `m₀ × n₀` corner of `unitaryCornerMeasure m₁ n₁ L` yields
`unitaryCornerMeasure m₀ n₀ L`. -/
theorem map_submatrix_castLE_unitaryCornerMeasure {m₀ m₁ n₀ n₁ L : ℕ}
    (hm₀ : m₀ ≤ m₁) (hm₁ : m₁ ≤ L) (hn₀ : n₀ ≤ n₁) (hn₁ : n₁ ≤ L) :
    (unitaryCornerMeasure m₁ n₁ L hm₁ hn₁).map
        (fun A ↦ A.submatrix (Fin.castLE hm₀) (Fin.castLE hn₀)) =
      unitaryCornerMeasure m₀ n₀ L (hm₀.trans hm₁) (hn₀.trans hn₁) := by
  have hsubmeas : Measurable (fun A : Matrix (Fin m₁) (Fin n₁) ℂ ↦
      A.submatrix (Fin.castLE hm₀) (Fin.castLE hn₀)) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  rw [unitaryCornerMeasure_def, unitaryCornerMeasure_def,
    Measure.map_map hsubmeas (measurable_unitarySubmatrix _ _)]
  rfl

private def embedLeftUnitary {m L : ℕ} (hm : m ≤ L) (U₀ : Matrix.unitaryGroup (Fin m) ℂ) :
    Matrix.unitaryGroup (Fin L) ℂ := by
  let e : Fin m ⊕ Fin (L - m) ≃ Fin L :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let B : Matrix (Fin m ⊕ Fin (L - m)) (Fin m ⊕ Fin (L - m)) ℂ :=
    Matrix.fromBlocks (U₀ : Matrix (Fin m) (Fin m) ℂ) 0 0 1
  refine ⟨B.submatrix e.symm e.symm, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU₀ : (U₀ : Matrix (Fin m) (Fin m) ℂ) * (U₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₀.2
  have hB : B * Bᴴ = 1 := by
    simp [B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU₀,
      Matrix.fromBlocks_one]
  have hct : (B.submatrix e.symm e.symm)ᴴ = Bᴴ.submatrix e.symm e.symm := by
    ext i j
    rfl
  rw [hct, Matrix.submatrix_mul_equiv, hB, Matrix.submatrix_one_equiv]

private lemma embedLeftUnitary_submatrix_mul {m n L : ℕ} (hm : m ≤ L) (hn : n ≤ L)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    ((embedLeftUnitary hm U₀ : Matrix (Fin L) (Fin L) ℂ) * U).submatrix
        (Fin.castLE hm) (Fin.castLE hn) =
      (U₀ : Matrix (Fin m) (Fin m) ℂ) * U.submatrix (Fin.castLE hm) (Fin.castLE hn) := by
  let e : Fin m ⊕ Fin (L - m) ≃ Fin L :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  have he_inl : ∀ i : Fin m, e (Sum.inl i) = Fin.castLE hm i := by
    intro i
    ext
    simp [e, Fin.castLE]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, embedLeftUnitary]
  have hsum : ∀ x : Fin L,
      Matrix.fromBlocks (U₀ : Matrix (Fin m) (Fin m) ℂ) 0 0 1 (e.symm (Fin.castLE hm i))
        (e.symm x) * U x (Fin.castLE hn j) =
        if hx : (x : ℕ) < m then
          (U₀ : Matrix (Fin m) (Fin m) ℂ) i ⟨x, hx⟩ * U x (Fin.castLE hn j)
        else 0 := by
    intro x
    have hi_eq : e.symm (Fin.castLE hm i) = Sum.inl i := by
      rw [Equiv.symm_apply_eq, he_inl]
    rw [hi_eq]
    by_cases hx : (x : ℕ) < m
    · have hx_eq : e.symm x = Sum.inl ⟨x, hx⟩ := by
        rw [Equiv.symm_apply_eq, he_inl]
        rfl
      rw [hx_eq, dite_eq_left_of_eq_true (eq_true hx)]
      rfl
    · have hx_sub : x.1 - m < L - m := Nat.sub_lt_sub_right (Nat.le_of_not_lt hx) x.2
      have hx_eq : e.symm x = Sum.inr ⟨x.1 - m, hx_sub⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e, Nat.add_sub_of_le (Nat.le_of_not_lt hx)]
      rw [hx_eq, dite_eq_right_of_eq_false (eq_false hx)]
      exact zero_mul _
  rw [Finset.sum_congr rfl fun x _ ↦ hsum x]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hm)) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (if hx : (r : ℕ) < m then
        (U₀ : Matrix (Fin m) (Fin m) ℂ) i ⟨r, hx⟩ * U (Fin.castLE hm r) (Fin.castLE hn j)
      else 0) = (U₀ : Matrix (Fin m) (Fin m) ℂ) i r * U (Fin.castLE hm r) (Fin.castLE hn j)
    rw [dite_eq_left_of_eq_true (eq_true r.isLt)]
  · intro x _ hx_not
    have hnot : ¬ (x : ℕ) < m := by
      intro hlt
      exact hx_not (Finset.mem_map.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    exact dite_eq_right_of_eq_false (eq_false hnot)

private lemma mul_embedLeftUnitary_submatrix {m n L : ℕ} (hm : m ≤ L) (hn : n ≤ L)
    (V₀ : Matrix.unitaryGroup (Fin n) ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    (U * (embedLeftUnitary hn V₀ : Matrix (Fin L) (Fin L) ℂ)).submatrix
        (Fin.castLE hm) (Fin.castLE hn) =
      U.submatrix (Fin.castLE hm) (Fin.castLE hn) * (V₀ : Matrix (Fin n) (Fin n) ℂ) := by
  let e : Fin n ⊕ Fin (L - n) ≃ Fin L :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have he_inl : ∀ j : Fin n, e (Sum.inl j) = Fin.castLE hn j := by
    intro j
    ext
    simp [e, Fin.castLE]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, embedLeftUnitary]
  have hsum : ∀ x : Fin L,
      U (Fin.castLE hm i) x *
        Matrix.fromBlocks (V₀ : Matrix (Fin n) (Fin n) ℂ) 0 0 1 (e.symm x)
          (e.symm (Fin.castLE hn j)) =
        if hx : (x : ℕ) < n then
          U (Fin.castLE hm i) x * (V₀ : Matrix (Fin n) (Fin n) ℂ) ⟨x, hx⟩ j
        else 0 := by
    intro x
    have hj_eq : e.symm (Fin.castLE hn j) = Sum.inl j := by
      rw [Equiv.symm_apply_eq, he_inl]
    rw [hj_eq]
    by_cases hx : (x : ℕ) < n
    · have hx_eq : e.symm x = Sum.inl ⟨x, hx⟩ := by
        rw [Equiv.symm_apply_eq, he_inl]
        rfl
      rw [hx_eq, dite_eq_left_of_eq_true (eq_true hx)]
      rfl
    · have hx_sub : x.1 - n < L - n := Nat.sub_lt_sub_right (Nat.le_of_not_lt hx) x.2
      have hx_eq : e.symm x = Sum.inr ⟨x.1 - n, hx_sub⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e, Nat.add_sub_of_le (Nat.le_of_not_lt hx)]
      rw [hx_eq, dite_eq_right_of_eq_false (eq_false hx)]
      exact mul_zero _
  rw [Finset.sum_congr rfl fun x _ ↦ hsum x]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hn)) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (if hx : (r : ℕ) < n then
        U (Fin.castLE hm i) (Fin.castLE hn r) * (V₀ : Matrix (Fin n) (Fin n) ℂ) ⟨r, hx⟩ j
      else 0) = U (Fin.castLE hm i) (Fin.castLE hn r) * (V₀ : Matrix (Fin n) (Fin n) ℂ) r j
    rw [dite_eq_left_of_eq_true (eq_true r.isLt)]
  · intro x _ hx_not
    have hnot : ¬ (x : ℕ) < n := by
      intro hlt
      exact hx_not (Finset.mem_map.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Left unitary invariance of `ProbabilityTheory.unitaryCornerMeasure`. -/
theorem map_unitary_mul_unitaryCornerMeasure {m n L : ℕ} (hm : m ≤ L) (hn : n ≤ L)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) :
    (unitaryCornerMeasure m n L hm hn).map (fun A ↦ (U₀ : Matrix (Fin m) (Fin m) ℂ) * A) =
      unitaryCornerMeasure m n L hm hn := by
  rw [unitaryCornerMeasure_def,
    Measure.map_map (measurable_matrix_const_mul _) (measurable_unitarySubmatrix _ _)]
  have hcomp :
      ((fun A ↦ (U₀ : Matrix (Fin m) (Fin m) ℂ) * A) ∘
          fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
            (U : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hm) (Fin.castLE hn)) =
        (fun W : Matrix.unitaryGroup (Fin L) ℂ ↦
            (W : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hm) (Fin.castLE hn)) ∘
          (fun U ↦ embedLeftUnitary hm U₀ * U) := by
    ext U i j
    simp only [Function.comp_apply, unitaryGroup_coe_mul]
    exact congrFun (congrFun (embedLeftUnitary_submatrix_mul hm hn U₀ U).symm i) j
  rw [hcomp, ← Measure.map_map (measurable_unitarySubmatrix _ _)
      (continuous_const_mul (embedLeftUnitary hm U₀)).measurable,
    map_mul_left_unitaryHaarProbMeasure (embedLeftUnitary hm U₀)]

/-- Right unitary invariance of `ProbabilityTheory.unitaryCornerMeasure`. -/
theorem map_mul_unitary_unitaryCornerMeasure {m n L : ℕ} (hm : m ≤ L) (hn : n ≤ L)
    (V₀ : Matrix.unitaryGroup (Fin n) ℂ) :
    (unitaryCornerMeasure m n L hm hn).map (fun A ↦ A * (V₀ : Matrix (Fin n) (Fin n) ℂ)) =
      unitaryCornerMeasure m n L hm hn := by
  rw [unitaryCornerMeasure_def,
    Measure.map_map (measurable_matrix_mul_const _) (measurable_unitarySubmatrix _ _)]
  have hcomp :
      ((fun A ↦ A * (V₀ : Matrix (Fin n) (Fin n) ℂ)) ∘
          fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
            (U : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hm) (Fin.castLE hn)) =
        (fun W : Matrix.unitaryGroup (Fin L) ℂ ↦
            (W : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hm) (Fin.castLE hn)) ∘
          (fun U ↦ U * embedLeftUnitary hn V₀) := by
    ext U i j
    simp only [Function.comp_apply, unitaryGroup_coe_mul]
    exact congrFun (congrFun (mul_embedLeftUnitary_submatrix hm hn V₀ U).symm i) j
  rw [hcomp, ← Measure.map_map (measurable_unitarySubmatrix _ _)
      (continuous_mul_const (embedLeftUnitary hn V₀)).measurable,
    map_mul_right_unitaryHaarProbMeasure (embedLeftUnitary hn V₀)]

/-- Left unitary invariance of `ProbabilityTheory.scaledTruncatedUnitaryMeasure`. -/
theorem map_unitary_mul_scaledTruncatedUnitaryMeasure {n L : ℕ} (hn : n ≤ L)
    (U₀ : Matrix.unitaryGroup (Fin n) ℂ) :
    (scaledTruncatedUnitaryMeasure n L hn).map
        (fun A ↦ (U₀ : Matrix (Fin n) (Fin n) ℂ) * A) =
      scaledTruncatedUnitaryMeasure n L hn := by
  have hsmul : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt L : ℝ) : ℂ) • A) :=
    measurable_matrix_smul_const _
  rw [scaledTruncatedUnitaryMeasure_def,
    Measure.map_map (measurable_matrix_const_mul _) hsmul]
  have hcomp :
      ((fun A ↦ (U₀ : Matrix (Fin n) (Fin n) ℂ) * A) ∘
          fun A ↦ ((Real.sqrt L : ℝ) : ℂ) • A) =
        (fun A ↦ ((Real.sqrt L : ℝ) : ℂ) • A) ∘
          (fun A ↦ (U₀ : Matrix (Fin n) (Fin n) ℂ) * A) := by
    ext A i j
    simp
  rw [hcomp, ← Measure.map_map hsmul (measurable_matrix_const_mul _),
    map_unitary_mul_unitaryCornerMeasure hn hn U₀]

/-- Right unitary invariance of `ProbabilityTheory.scaledTruncatedUnitaryMeasure`. -/
theorem map_mul_unitary_scaledTruncatedUnitaryMeasure {n L : ℕ} (hn : n ≤ L)
    (V₀ : Matrix.unitaryGroup (Fin n) ℂ) :
    (scaledTruncatedUnitaryMeasure n L hn).map
        (fun A ↦ A * (V₀ : Matrix (Fin n) (Fin n) ℂ)) =
      scaledTruncatedUnitaryMeasure n L hn := by
  have hsmul : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt L : ℝ) : ℂ) • A) :=
    measurable_matrix_smul_const _
  rw [scaledTruncatedUnitaryMeasure_def,
    Measure.map_map (measurable_matrix_mul_const _) hsmul]
  have hcomp :
      ((fun A ↦ A * (V₀ : Matrix (Fin n) (Fin n) ℂ)) ∘
          fun A ↦ ((Real.sqrt L : ℝ) : ℂ) • A) =
        (fun A ↦ ((Real.sqrt L : ℝ) : ℂ) • A) ∘
          (fun A ↦ A * (V₀ : Matrix (Fin n) (Fin n) ℂ)) := by
    ext A i j
    simp
  rw [hcomp, ← Measure.map_map hsmul (measurable_matrix_mul_const _),
    map_mul_unitary_unitaryCornerMeasure hn hn V₀]

/-- Any `L × n` matrix `Q` (`n ≤ L`) with orthonormal columns (`Qᴴ * Q = 1`) extends to an
`L × L` unitary matrix whose first `n` columns equal `Q`. -/
theorem exists_unitaryGroup_cols_eq {n L : ℕ} (hn : n ≤ L) (Q : Matrix (Fin L) (Fin n) ℂ)
    (hQ : Qᴴ * Q = 1) :
    ∃ U : Matrix.unitaryGroup (Fin L) ℂ,
      (U : Matrix (Fin L) (Fin L) ℂ).submatrix id (Fin.castLE hn) = Q := by
  let E := EuclideanSpace ℂ (Fin L)
  let s : Set (Fin L) := Set.range (Fin.castLE hn)
  let v : Fin L → E := fun k ↦
    if hk : (k : ℕ) < n then WithLp.toLp 2 (fun i ↦ Q i ⟨k, hk⟩) else 0
  have hv_cast : ∀ j : Fin n, v (Fin.castLE hn j) = WithLp.toLp 2 (fun i ↦ Q i j) := by
    intro j
    have hk : ((Fin.castLE hn j : Fin L) : ℕ) < n := j.2
    exact dite_eq_left_of_eq_true (eq_true hk)
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k, ⟨j, rfl⟩⟩
      simp only [Set.domRestrict_apply, hv_cast j]
      have hjj := congrFun (congrFun hQ j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
      rw [EuclideanSpace.norm_eq]
      have hsum : (∑ i : Fin L, ‖Q i j‖ ^ 2) = 1 := by
        have hre := congrArg Complex.re hjj
        simp only [Complex.one_re, Complex.re_sum, star_mul_self_re] at hre
        exact hre
      rw [hsum, Real.sqrt_one]
    · rintro ⟨k₁, ⟨j₁, rfl⟩⟩ ⟨k₂, ⟨j₂, rfl⟩⟩ hne
      have hne' : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
      simp only [Set.domRestrict_apply, hv_cast j₁, hv_cast j₂]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply]
      have hj := congrFun (congrFun hQ j₁) j₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hne'] at hj
      simpa only [mul_comm] using hj
  have hcard : Module.finrank ℂ E = Fintype.card (Fin L) := by
    simp [E]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv_ortho
  let e₀ := EuclideanSpace.basisFun (Fin L) ℂ
  have hmem : e₀.toBasis.toMatrix b.toBasis ∈ Matrix.unitaryGroup (Fin L) ℂ :=
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary e₀ b
  refine ⟨⟨e₀.toBasis.toMatrix b.toBasis, hmem⟩, ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, id_eq]
  have hbj : b.toBasis (Fin.castLE hn j) = v (Fin.castLE hn j) := by
    simpa only [OrthonormalBasis.coe_toBasis] using hb (Fin.castLE hn j) ⟨j, rfl⟩
  rw [e₀.toBasis.toMatrix_apply, hbj, hv_cast j]
  simp [e₀, EuclideanSpace.basisFun_repr]

/-- For any unit vector `x : Fin L → ℂ` (`∑ i, ‖x i‖ ^ 2 = 1`), there exists a unitary matrix
whose `0`-th column is `x`. -/
theorem exists_unitaryGroup_col_zero_eq {L : ℕ} (hL : 0 < L) (x : Fin L → ℂ)
    (hx : ∑ i : Fin L, ‖x i‖ ^ 2 = 1) :
    ∃ U : Matrix.unitaryGroup (Fin L) ℂ, ∀ i : Fin L,
      (U : Matrix (Fin L) (Fin L) ℂ) i ⟨0, hL⟩ = x i := by
  let Q : Matrix (Fin L) (Fin 1) ℂ := Matrix.of fun i _ ↦ x i
  have hQ : Qᴴ * Q = 1 := by
    ext j₁ j₂
    fin_cases j₁
    fin_cases j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Q]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.one_re, star_mul_self_re, hx]
    · simp only [Complex.im_sum, Complex.one_im, star_mul_self_im, Finset.sum_const_zero]
  obtain ⟨U, hU⟩ := exists_unitaryGroup_cols_eq hL Q hQ
  refine ⟨U, fun i ↦ ?_⟩
  have h := congrFun (congrFun hU i) 0
  simpa [Q, Fin.castLE] using h

/-- The expected squared modulus of any entry of a Haar unitary matrix of order `L` is `L⁻¹`. -/
@[simp]
theorem integral_norm_sq_entry_unitaryHaarProbMeasure {L : ℕ} (i j : Fin L) :
    ∫ U : Matrix.unitaryGroup (Fin L) ℂ, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2
      ∂unitaryHaarProbMeasure L = (L : ℝ)⁻¹ := by
  have heq : ∀ j' : Fin L,
      ∫ U : Matrix.unitaryGroup (Fin L) ℂ, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j'‖ ^ 2
        ∂unitaryHaarProbMeasure L =
      ∫ U : Matrix.unitaryGroup (Fin L) ℂ, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2
        ∂unitaryHaarProbMeasure L := by
    intro j'
    let P : Matrix.unitaryGroup (Fin L) ℂ := Matrix.permutationUnitary (Equiv.swap j j')
    have hinv := map_mul_right_unitaryHaarProbMeasure P
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
        ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) :=
      (Continuous.norm (continuous_unitaryGroup_apply i j)).pow 2
    calc
      ∫ U, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j'‖ ^ 2 ∂unitaryHaarProbMeasure L
          = ∫ U, ‖((U * P : Matrix.unitaryGroup (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2
              ∂unitaryHaarProbMeasure L := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
            simp [P, mul_permutationUnitary_apply]
      _ = ∫ U, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2 ∂((unitaryHaarProbMeasure L).map
            fun U ↦ U * P) := by
            rw [integral_map (continuous_mul_const P).measurable.aemeasurable
              hcont.aestronglyMeasurable]
      _ = ∫ U, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2 ∂unitaryHaarProbMeasure L := by
            rw [hinv]
  have hint_all : ∀ j' : Fin L, Integrable (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
      ‖(U : Matrix (Fin L) (Fin L) ℂ) i j'‖ ^ 2) (unitaryHaarProbMeasure L) := by
    intro j'
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
        ‖(U : Matrix (Fin L) (Fin L) ℂ) i j'‖ ^ 2) :=
      (Continuous.norm (continuous_unitaryGroup_apply i j')).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htot := calc
    (L : ℝ) * ∫ U, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2 ∂unitaryHaarProbMeasure L
        = ∑ j' : Fin L, ∫ U, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j'‖ ^ 2
            ∂unitaryHaarProbMeasure L := by
          simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫ U, ∑ j' : Fin L, ‖(U : Matrix (Fin L) (Fin L) ℂ) i j'‖ ^ 2
          ∂unitaryHaarProbMeasure L :=
          (integral_finsetSum Finset.univ fun j' _ ↦ hint_all j').symm
    _ = 1 := by simp [unitaryGroup_sum_row_norm_sq]
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using htot)

/-- Every polynomial power of the squared modulus of an entry of a Haar unitary matrix is
integrable under `ProbabilityTheory.unitaryHaarProbMeasure`. -/
theorem integrable_norm_sq_pow_unitaryHaarProbMeasure {L : ℕ} (i j : Fin L) (p : ℕ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
      (‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) ^ p) (unitaryHaarProbMeasure L) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
      (‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) ^ p) :=
    ((Continuous.norm (continuous_unitaryGroup_apply i j)).pow 2).pow p
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_norm_sq_mulVec_unitaryHaarProbMeasure_eq {L : ℕ} (i : Fin L)
    (v : Fin L → ℂ) (p : ℕ) :
    ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
        (‖((U : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) i‖ ^ 2) ^ p ∂unitaryHaarProbMeasure L =
      (∑ k : Fin L, ‖v k‖ ^ 2) ^ p *
        ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
          (‖(U : Matrix (Fin L) (Fin L) ℂ) i ⟨0, Fin.pos i⟩‖ ^ 2) ^ p
          ∂unitaryHaarProbMeasure L := by
  have hL : 0 < L := Fin.pos i
  let z0 : Fin L := ⟨0, hL⟩
  set s : ℝ := ∑ k : Fin L, ‖v k‖ ^ 2
  by_cases hs : s = 0
  · have hv0 : ∀ k, v k = 0 := by
      have hs' : ∀ k ∈ Finset.univ, ‖v k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hs
      intro k
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hs' k (Finset.mem_univ k)))
    rcases p with _ | p
    · simp [s, hs]
    · simp [hv0, Matrix.mulVec, dotProduct, hs]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hs)
    set r : ℝ := Real.sqrt s
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
    let x : Fin L → ℂ := fun k ↦ (r⁻¹ : ℂ) * v k
    have hx : ∑ k : Fin L, ‖x k‖ ^ 2 = 1 := by
      calc
        ∑ k : Fin L, ‖x k‖ ^ 2 = ∑ k : Fin L, (r ^ 2)⁻¹ * ‖v k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [x, mul_pow, inv_pow]
        _ = (r ^ 2)⁻¹ * s := by rw [← Finset.mul_sum]
        _ = 1 := by
          rw [Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
    obtain ⟨V₀, hV₀⟩ := exists_unitaryGroup_col_zero_eq hL x hx
    have hv_eq : ∀ U : Matrix.unitaryGroup (Fin L) ℂ,
        ((U : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) i =
          (r : ℂ) * ((U * V₀ : Matrix.unitaryGroup (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ)
            i z0 := by
      intro U
      rw [unitaryGroup_coe_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (U : Matrix (Fin L) (Fin L) ℂ) i k * v k =
        (r : ℂ) * ((U : Matrix (Fin L) (Fin L) ℂ) i k * (V₀ : Matrix (Fin L) (Fin L) ℂ) k ⟨0, hL⟩)
      rw [hV₀ k]
      dsimp only [x]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      field_simp [hr0]
    have hnorm_eq : ∀ U : Matrix.unitaryGroup (Fin L) ℂ,
        (‖((U : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) i‖ ^ 2) ^ p =
          s ^ p * (‖((U * V₀ : Matrix.unitaryGroup (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ)
            i z0‖ ^ 2) ^ p := by
      intro U
      rw [hv_eq U, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow,
        Real.sq_sqrt hs_pos.le, mul_pow]
    simp_rw [hnorm_eq, integral_const_mul]
    congr 1
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
        (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p) :=
      ((Continuous.norm (continuous_unitaryGroup_apply i z0)).pow 2).pow p
    rw [← integral_map (continuous_mul_const V₀).measurable.aemeasurable
        hcont.aestronglyMeasurable, map_mul_right_unitaryHaarProbMeasure V₀]

/-- Uniform moment bound for the `√L`-rescaled entries of a Haar unitary matrix:
`E[(L ‖U i j‖^2)^p] ≤ p!` for every `L, p : ℕ` and `i j : Fin L`. -/
theorem integral_scaled_norm_sq_pow_unitaryHaarProbMeasure {L : ℕ} (i j : Fin L) (p : ℕ) :
    ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
      ((L : ℝ) * ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) ^ p ∂unitaryHaarProbMeasure L ≤
      (Nat.factorial p : ℝ) := by
  have hL : 0 < L := Fin.pos i
  let z0 : Fin L := ⟨0, hL⟩
  have h0_eq :
      ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
          (‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) ^ p ∂unitaryHaarProbMeasure L =
        ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
          (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p ∂unitaryHaarProbMeasure L := by
    let P : Matrix.unitaryGroup (Fin L) ℂ :=
      Matrix.permutationUnitary (Equiv.swap z0 j)
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
        (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p) :=
      ((Continuous.norm (continuous_unitaryGroup_apply i z0)).pow 2).pow p
    calc
      ∫ U, (‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) ^ p ∂unitaryHaarProbMeasure L
          = ∫ U, (‖((U * P : Matrix.unitaryGroup (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ)
              i z0‖ ^ 2) ^ p ∂unitaryHaarProbMeasure L := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
            simp [P, mul_permutationUnitary_apply]
      _ = ∫ U, (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p
            ∂((unitaryHaarProbMeasure L).map fun U ↦ U * P) := by
          rw [integral_map (continuous_mul_const P).measurable.aemeasurable
            hcont.aestronglyMeasurable]
      _ = ∫ U, (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p
            ∂unitaryHaarProbMeasure L := by rw [map_mul_right_unitaryHaarProbMeasure P]
  let ν := properComplexGaussianMeasure (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ)
  let μ := unitaryHaarProbMeasure L
  let F : Matrix.unitaryGroup (Fin L) ℂ × (Fin L → ℂ) → ℝ :=
    fun pU ↦ (‖((pU.1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ pU.2) i‖ ^ 2) ^ p
  have hF_cont : Continuous F := by
    refine (Continuous.pow ?_ 2).pow p
    refine Continuous.norm ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum_univ fun k ↦
      ((continuous_unitaryGroup_apply i k).comp continuous_fst).mul
        ((continuous_apply k).comp continuous_snd)
  have hnorm_sq_exp : ∀ k : Fin L, ν.map (fun v ↦ ‖v k‖ ^ 2) = expMeasure 1 := by
    intro k
    have h := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin L → ℂ)
      (Matrix.PosSemidef.one (n := Fin L) (R := ℂ)) k
    simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul,
      Measure.map_id'] using h
  have hk_int : ∀ (k : Fin L) (q : ℕ), Integrable (fun v : Fin L → ℂ ↦ (‖v k‖ ^ 2) ^ q) ν := by
    intro k q
    have hm : Measurable (fun v : Fin L → ℂ ↦ ‖v k‖ ^ 2) := (measurable_pi_apply k).norm.pow_const 2
    refine (integrable_map_measure (measurable_id.pow_const q).aestronglyMeasurable
      hm.aemeasurable).mp ?_
    rw [hnorm_sq_exp k]
    exact integrable_pow_expMeasure one_pos q
  have hk_mom : ∀ (k : Fin L) (q : ℕ),
      ∫ v : Fin L → ℂ, (‖v k‖ ^ 2) ^ q ∂ν = (Nat.factorial q : ℝ) := by
    intro k q
    have hm : Measurable (fun v : Fin L → ℂ ↦ ‖v k‖ ^ 2) := (measurable_pi_apply k).norm.pow_const 2
    have hint : ∫ y : ℝ, y ^ q ∂(ν.map fun v ↦ ‖v k‖ ^ 2) =
        ∫ v : Fin L → ℂ, (‖v k‖ ^ 2) ^ q ∂ν :=
      integral_map hm.aemeasurable (continuous_pow q).aestronglyMeasurable
    rw [← hint, hnorm_sq_exp k]
    simp [integral_pow_expMeasure one_pos q]
  have hU_entry_le : ∀ (U : Matrix.unitaryGroup (Fin L) ℂ) (k : Fin L),
      ‖(U : Matrix (Fin L) (Fin L) ℂ) i k‖ ≤ 1 := by
    intro U k
    have hsq : ‖(U : Matrix (Fin L) (Fin L) ℂ) i k‖ ^ 2 ≤ 1 := by
      calc
        ‖(U : Matrix (Fin L) (Fin L) ℂ) i k‖ ^ 2
            ≤ ∑ r : Fin L, ‖(U : Matrix (Fin L) (Fin L) ℂ) i r‖ ^ 2 :=
              Finset.single_le_sum (f := fun r ↦ ‖(U : Matrix (Fin L) (Fin L) ℂ) i r‖ ^ 2)
                (fun r _ ↦ sq_nonneg _) (Finset.mem_univ k)
        _ = 1 := unitaryGroup_sum_row_norm_sq U i
    nlinarith [norm_nonneg ((U : Matrix (Fin L) (Fin L) ℂ) i k)]
  have hsum_pow_le : ∀ (f : Fin L → ℝ) (q : ℕ), (∀ k, 0 ≤ f k) →
      (∑ k : Fin L, f k) ^ q ≤ (L : ℝ) ^ q * ∑ k : Fin L, (f k) ^ q := by
    intro f q hf
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ f ⟨z0, Finset.mem_univ _⟩
    have hle1 : ∑ k : Fin L, f k ≤ (L : ℝ) * f k₀ := by
      calc
        ∑ k : Fin L, f k ≤ ∑ _k : Fin L, f k₀ :=
          Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
        _ = (L : ℝ) * f k₀ := by simp
    calc
      (∑ k : Fin L, f k) ^ q ≤ ((L : ℝ) * f k₀) ^ q :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hf k) hle1 q
      _ = (L : ℝ) ^ q * (f k₀) ^ q := mul_pow _ _ _
      _ ≤ (L : ℝ) ^ q * ∑ k : Fin L, (f k) ^ q := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) q)
        exact Finset.single_le_sum (fun k _ ↦ pow_nonneg (hf k) q) (Finset.mem_univ k₀)
  let G : (Fin L → ℂ) → ℝ := fun v ↦ (L : ℝ) ^ (2 * p) * ∑ k : Fin L, (‖v k‖ ^ 2) ^ p
  have hG_int : Integrable G ν :=
    (integrable_finsetSum _ fun k _ ↦ hk_int k p).const_mul _
  have hF_le : ∀ pU : Matrix.unitaryGroup (Fin L) ℂ × (Fin L → ℂ), ‖F pU‖ ≤ G pU.2 := by
    rintro ⟨U, v⟩
    have hnn : 0 ≤ F (U, v) := pow_nonneg (sq_nonneg _) p
    rw [Real.norm_of_nonneg hnn]
    have hvec : ‖((U : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) i‖ ≤ ∑ k : Fin L, ‖v k‖ := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ‖∑ k : Fin L, (U : Matrix (Fin L) (Fin L) ℂ) i k * v k‖
            ≤ ∑ k : Fin L, ‖(U : Matrix (Fin L) (Fin L) ℂ) i k * v k‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin L, ‖v k‖ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (hU_entry_le U k)
    calc
      F (U, v) = ‖((U : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) i‖ ^ (2 * p) :=
            (pow_mul _ 2 p).symm
      _ ≤ (∑ k : Fin L, ‖v k‖) ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) hvec _
      _ ≤ (L : ℝ) ^ (2 * p) * ∑ k : Fin L, ‖v k‖ ^ (2 * p) :=
            hsum_pow_le (fun k ↦ ‖v k‖) (2 * p) fun k ↦ norm_nonneg _
      _ = G v := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact pow_mul _ 2 p
  have hF_prod_int : Integrable F (μ.prod ν) :=
    (hG_int.comp_snd μ).mono' hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall hF_le)
  have hlhs : ∫ pU, F pU ∂(μ.prod ν) = (Nat.factorial p : ℝ) := by
    rw [integral_prod F hF_prod_int]
    have hinner : ∀ U : Matrix.unitaryGroup (Fin L) ℂ,
        (∫ v : Fin L → ℂ, F (U, v) ∂ν) = (Nat.factorial p : ℝ) := by
      intro U
      have hU_unit : (U : Matrix (Fin L) (Fin L) ℂ) * (U : Matrix (Fin L) (Fin L) ℂ)ᴴ = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      have hmap : ν.map (fun v ↦ (U : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) = ν :=
        properComplexGaussianMeasure_map_mulVec_one (U : Matrix (Fin L) (Fin L) ℂ) hU_unit
      have hm : Measurable (fun v : Fin L → ℂ ↦ (‖v i‖ ^ 2) ^ p) :=
        ((measurable_pi_apply i).norm.pow_const 2).pow_const p
      have hint : ∫ w : Fin L → ℂ, (‖w i‖ ^ 2) ^ p ∂(ν.map fun v ↦
          (U : Matrix (Fin L) (Fin L) ℂ) *ᵥ v) = ∫ v : Fin L → ℂ, F (U, v) ∂ν :=
        integral_map (measurable_matrix_mulVec _).aemeasurable hm.aestronglyMeasurable
      rw [← hint, hmap]
      exact hk_mom i p
    simp [hinner, μ]
  have hrhs : ∫ pU, F pU ∂(μ.prod ν) =
      (∫ v : Fin L → ℂ, (∑ k : Fin L, ‖v k‖ ^ 2) ^ p ∂ν) *
        ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
          (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p ∂μ := by
    rw [integral_prod_symm F hF_prod_int]
    have hstep : ∀ v : Fin L → ℂ,
        (∫ U : Matrix.unitaryGroup (Fin L) ℂ, F (U, v) ∂μ) =
          (∑ k : Fin L, ‖v k‖ ^ 2) ^ p *
            ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
              (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p ∂μ :=
      fun v ↦ integral_norm_sq_mulVec_unitaryHaarProbMeasure_eq i v p
    simp_rw [hstep, integral_mul_const]
  let S : (Fin L → ℂ) → ℝ := fun v ↦ ∑ k : Fin L, ‖v k‖ ^ 2
  have hk_int1 : ∀ k : Fin L, Integrable (fun v : Fin L → ℂ ↦ ‖v k‖ ^ 2) ν := fun k ↦
    (hk_int k 1).congr (Filter.Eventually.of_forall fun v ↦ by simp)
  have hS_int : Integrable S ν := integrable_finsetSum Finset.univ fun k _ ↦ hk_int1 k
  have hS_val : ∫ v, S v ∂ν = (L : ℝ) := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hk_int1 k]
    have hk1 : ∀ k : Fin L, ∫ v : Fin L → ℂ, ‖v k‖ ^ 2 ∂ν = 1 := fun k ↦ by
      simpa using hk_mom k 1
    simp [hk1]
  have hSp_int : Integrable (fun v ↦ (S v) ^ p) ν := by
    refine ((integrable_finsetSum Finset.univ fun k _ ↦ hk_int k p).const_mul
      ((L : ℝ) ^ p)).mono' ?_ ?_
    · exact ((continuous_sum_univ fun k ↦
        ((continuous_apply k).norm).pow 2).pow p).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v ↦ ?_
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) p)]
      exact hsum_pow_le (fun k ↦ ‖v k‖ ^ 2) p fun k ↦ sq_nonneg _
  have hjensen : (L : ℝ) ^ p ≤ ∫ v, (S v) ^ p ∂ν := by
    have hcv : (∫ v, S v ∂ν) ^ p ≤ ∫ v, (S v) ^ p ∂ν :=
      (convexOn_pow (𝕜 := ℝ) p).map_integral_le (μ := ν)
        (continuous_pow p).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun v ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        hS_int hSp_int
    rwa [hS_val] at hcv
  have hU_nn : 0 ≤ ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
      (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p ∂μ :=
    integral_nonneg fun _ ↦ pow_nonneg (sq_nonneg _) p
  calc
    ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
        ((L : ℝ) * ‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) ^ p ∂μ
        = (L : ℝ) ^ p * ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
            (‖(U : Matrix (Fin L) (Fin L) ℂ) i j‖ ^ 2) ^ p ∂μ := by
          simp_rw [mul_pow, integral_const_mul]
    _ = (L : ℝ) ^ p * ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
            (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p ∂μ := by rw [h0_eq]
    _ ≤ (∫ v : Fin L → ℂ, (S v) ^ p ∂ν) * ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
            (‖(U : Matrix (Fin L) (Fin L) ℂ) i z0‖ ^ 2) ^ p ∂μ :=
          mul_le_mul_of_nonneg_right hjensen hU_nn
    _ = (Nat.factorial p : ℝ) := by rw [← hrhs, hlhs]

/-- Every polynomial power of an entry squared modulus is integrable under
`ProbabilityTheory.scaledTruncatedUnitaryMeasure`. -/
theorem integrable_norm_sq_pow_entry_scaledTruncatedUnitaryMeasure {n L : ℕ} (hn : n ≤ L)
    (i j : Fin n) (p : ℕ) :
    Integrable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ (‖A i j‖ ^ 2) ^ p)
      (scaledTruncatedUnitaryMeasure n L hn) := by
  have hsmul : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt L : ℝ) : ℂ) • A) :=
    measurable_matrix_smul_const _
  have hm : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ (‖A i j‖ ^ 2) ^ p) :=
    (Matrix.measurable_apply.norm.pow_const 2).pow_const p
  rw [scaledTruncatedUnitaryMeasure_def, integrable_map_measure hm.aestronglyMeasurable
    hsmul.aemeasurable, unitaryCornerMeasure_def, integrable_map_measure
    (hm.comp hsmul).aestronglyMeasurable (measurable_unitarySubmatrix _ _).aemeasurable]
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin L) ℂ ↦
      (‖(((Real.sqrt L : ℝ) : ℂ) • (U : Matrix (Fin L) (Fin L) ℂ).submatrix
        (Fin.castLE hn) (Fin.castLE hn)) i j‖ ^ 2) ^ p) := by
    refine ((Continuous.norm ?_).pow 2).pow p
    exact continuous_const.mul (continuous_unitaryGroup_apply _ _)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Uniform `p!`-bound on the `p`-th moment of the entry squared modulus under
`ProbabilityTheory.scaledTruncatedUnitaryMeasure`. -/
theorem integral_norm_sq_pow_entry_scaledTruncatedUnitaryMeasure_le {n L : ℕ} (hn : n ≤ L)
    (i j : Fin n) (p : ℕ) :
    ∫ A : Matrix (Fin n) (Fin n) ℂ, (‖A i j‖ ^ 2) ^ p
      ∂scaledTruncatedUnitaryMeasure n L hn ≤ (Nat.factorial p : ℝ) := by
  have hsmul : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt L : ℝ) : ℂ) • A) :=
    measurable_matrix_smul_const _
  have hm : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ (‖A i j‖ ^ 2) ^ p) :=
    (Matrix.measurable_apply.norm.pow_const 2).pow_const p
  have h1 :
      ∫ A : Matrix (Fin n) (Fin n) ℂ, (‖A i j‖ ^ 2) ^ p ∂scaledTruncatedUnitaryMeasure n L hn =
        ∫ A : Matrix (Fin n) (Fin n) ℂ, (‖(((Real.sqrt L : ℝ) : ℂ) • A) i j‖ ^ 2) ^ p
          ∂unitaryCornerMeasure n n L hn hn := by
    rw [scaledTruncatedUnitaryMeasure_def]
    exact integral_map (μ := unitaryCornerMeasure n n L hn hn)
      hsmul.aemeasurable hm.aestronglyMeasurable
  have h2 :
      ∫ A : Matrix (Fin n) (Fin n) ℂ, (‖(((Real.sqrt L : ℝ) : ℂ) • A) i j‖ ^ 2) ^ p
          ∂unitaryCornerMeasure n n L hn hn =
        ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
          ((L : ℝ) * ‖(U : Matrix (Fin L) (Fin L) ℂ) (Fin.castLE hn i)
            (Fin.castLE hn j)‖ ^ 2) ^ p ∂unitaryHaarProbMeasure L := by
    rw [unitaryCornerMeasure_def]
    have hm' : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦
        (‖(((Real.sqrt L : ℝ) : ℂ) • A) i j‖ ^ 2) ^ p) := hm.comp hsmul
    rw [integral_map (measurable_unitarySubmatrix _ _).aemeasurable hm'.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [h1, h2]
  exact integral_scaled_norm_sq_pow_unitaryHaarProbMeasure (Fin.castLE hn i) (Fin.castLE hn j) p

/-- For `1 × 1` corners of `2 × 2` Haar unitary matrices, the first moment of `‖A 0 0‖ ^ 2` is
`1 / 2` and the second moment after `√2` scaling is at most `2`. -/
theorem unitaryCornerMeasure_one_two_witness :
    (∫ A : Matrix (Fin 1) (Fin 1) ℂ, ‖A 0 0‖ ^ 2
        ∂unitaryCornerMeasure 1 1 2 (by decide) (by decide) = (2 : ℝ)⁻¹) ∧
      (∫ A : Matrix (Fin 1) (Fin 1) ℂ, (‖A 0 0‖ ^ 2) ^ 2
        ∂scaledTruncatedUnitaryMeasure 1 2 (by decide) ≤ 2) := by
  refine ⟨?_, ?_⟩
  · have hm : Measurable (fun A : Matrix (Fin 1) (Fin 1) ℂ ↦ ‖A 0 0‖ ^ 2) :=
      Matrix.measurable_apply.norm.pow_const 2
    rw [unitaryCornerMeasure_def, integral_map (measurable_unitarySubmatrix _ _).aemeasurable
      hm.aestronglyMeasurable]
    simp [Fin.castLE]
  · simpa using integral_norm_sq_pow_entry_scaledTruncatedUnitaryMeasure_le (n := 1) (L := 2)
      (by decide) 0 0 2

end ProbabilityTheory
