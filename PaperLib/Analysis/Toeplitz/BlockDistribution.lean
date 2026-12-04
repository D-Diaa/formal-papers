module

public import PaperLib.Analysis.Toeplitz.BlockToeplitz
public import PaperLib.Analysis.Toeplitz.Distribution
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.SpectralMeasure.RankPerturbation

/-!
# Matrix-Valued Symbol Distributions, Block-Szegő, and Extradimensional Theorems

This module develops asymptotic spectral and singular-value distribution theory for matrix-valued
symbols `f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ`, multilevel block-circulant and
block-Toeplitz matrices, and isometric projections (the extradimensional theorem). All proofs use
standard Lean axioms.

## Main declarations

* **Matrix-valued symbol functionals and distributions (`MeasureTheory`, `Matrix`)**:
  `MeasureTheory.matrixSymbolEigenvalueFunctional`,
  `MeasureTheory.matrixSymbolSingularValueFunctional`,
  `MeasureTheory.matrixSymbolEigenvalueFunctional_eq_sum_eigenvalues₀`,
  `MeasureTheory.matrixSymbolSingularValueFunctional_eq_eigenvalueFunctional_norm`,
  `Matrix.HasMatrixSymbolEigenvalueDist`, `Matrix.HasMatrixSymbolSingularValueDist`,
  pullback along filters (`comp_tendsto`), unitary similarity and permutation similarity
  invariance (`unitary_conj`, `submatrix_equiv`), and the Hermitian singular-value implication
  (`Matrix.HasMatrixSymbolSingularValueDist.of_hermitian_hasMatrixSymbolEigenvalueDist`).
* **Block-Szegő / Tilli distribution theorems for matrix trigonometric polynomials (`Matrix`)**:
  `Matrix.hasMatrixSymbolEigenvalueDist_multilevelBlockCirculant_of_isMatrixTrigPolyDeg`,
  `Matrix.hasMatrixSymbolEigenvalueDist_multilevelBlockToeplitz_of_isMatrixTrigPolyDeg`, and
  `Matrix.hasMatrixSymbolSingularValueDist_multilevelBlockToeplitz_of_isMatrixTrigPolyDeg`.
* **Extradimensional theorem (`Matrix`)**:
  `Matrix.hasFunctionalEigenvalueDist_isometry_iff`,
  `Matrix.hasFunctionalSingularValueDist_isometry_iff`,
  `Matrix.hasMatrixSymbolEigenvalueDist_isometry_iff`,
  `Matrix.hasMatrixSymbolSingularValueDist_isometry_iff`,
  `Matrix.hasMatrixSymbolEigenvalueDist_submatrix_iff`, and
  `Matrix.hasMatrixSymbolSingularValueDist_submatrix_iff`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Matrix-Valued Symbol Functionals and Distribution Invariance -/

namespace MeasureTheory

section MatrixSymbolFunctionals

/-- Matrix-valued symbol eigenvalue distribution functional:
`(volume.real D)⁻¹ * ∫ x in D, r⁻¹ * ((f x).charpoly.roots.map F).sum`. -/
def matrixSymbolEigenvalueFunctional {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) (F : ℂ → ℂ) : ℂ :=
  (volume.real D : ℂ)⁻¹ * ∫ x in D, (r : ℂ)⁻¹ * ((f x).charpoly.roots.map F).sum

/-- Definitional characterization of `MeasureTheory.matrixSymbolEigenvalueFunctional`. -/
theorem matrixSymbolEigenvalueFunctional_def {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    matrixSymbolEigenvalueFunctional D f =
      fun F ↦ (volume.real D : ℂ)⁻¹ * ∫ x in D, (r : ℂ)⁻¹ * ((f x).charpoly.roots.map F).sum := by
  rfl

@[simp, grind =]
theorem matrixSymbolEigenvalueFunctional_apply {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) (F : ℂ → ℂ) :
    matrixSymbolEigenvalueFunctional D f F =
      (volume.real D : ℂ)⁻¹ * ∫ x in D, (r : ℂ)⁻¹ * ((f x).charpoly.roots.map F).sum := by
  rfl

/-- Matrix-valued symbol singular-value distribution functional:
`(volume.real D)⁻¹ * ∫ x in D, r⁻¹ * ∑ j, F ((f x).toEuclideanLin.singularValues j)`. -/
def matrixSymbolSingularValueFunctional {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) (F : ℝ → ℂ) : ℂ :=
  (volume.real D : ℂ)⁻¹ *
    ∫ x in D, (r : ℂ)⁻¹ * ∑ j : Fin r, F ((f x).toEuclideanLin.singularValues j)

/-- Definitional characterization of `MeasureTheory.matrixSymbolSingularValueFunctional`. -/
theorem matrixSymbolSingularValueFunctional_def {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    matrixSymbolSingularValueFunctional D f =
      fun F ↦ (volume.real D : ℂ)⁻¹ *
        ∫ x in D, (r : ℂ)⁻¹ * ∑ j : Fin r, F ((f x).toEuclideanLin.singularValues j) := by
  rfl

@[simp, grind =]
theorem matrixSymbolSingularValueFunctional_apply {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) (F : ℝ → ℂ) :
    matrixSymbolSingularValueFunctional D f F =
      (volume.real D : ℂ)⁻¹ *
        ∫ x in D, (r : ℂ)⁻¹ * ∑ j : Fin r, F ((f x).toEuclideanLin.singularValues j) := by
  rfl

/-- For a pointwise Hermitian matrix-valued symbol `f`, the eigenvalue distribution functional
integrates the average of `F ((hf x).eigenvalues₀ j : ℂ)` over `j : Fin (Fintype.card (Fin r))`.
-/
theorem matrixSymbolEigenvalueFunctional_eq_sum_eigenvalues₀ {k r : ℕ} (D : Set (Fin k → ℝ))
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : ∀ x, (f x).IsHermitian) (F : ℂ → ℂ) :
    matrixSymbolEigenvalueFunctional D f F =
      (volume.real D : ℂ)⁻¹ *
        ∫ x in D, (r : ℂ)⁻¹ *
          ∑ j : Fin (Fintype.card (Fin r)), F ((hf x).eigenvalues₀ j : ℂ) := by
  rw [matrixSymbolEigenvalueFunctional_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Matrix.avg_charpoly_roots_eq_sum_eigenvalues₀ (hf x) F

private lemma sum_singularValues_eq_sum_roots_norm {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (F : ℝ → ℂ) :
    ∑ j : Fin d, F ((Matrix.toEuclideanLin A).singularValues j) =
      (A.charpoly.roots.map fun z : ℂ ↦ F ‖z‖).sum := by
  let σ : Fin d → ℝ := fun j ↦ ‖(hA.eigenvalues j : ℂ)‖
  let π : Equiv.Perm (Fin d) := Tuple.sortDesc σ
  have hanti : Antitone fun k : Fin d ↦ ‖(hA.eigenvalues (π k) : ℂ)‖ :=
    Tuple.antitone_sortDesc σ
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun j ↦ (hA.eigenvalues j : ℂ)) *
      ((star hA.eigenvectorUnitary : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hsing (k : Fin d) :
      (Matrix.toEuclideanLin A).singularValues k = ‖(hA.eigenvalues (π k) : ℂ)‖ := by
    conv_lhs => rw [hspec]
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary _ (star hA.eigenvectorUnitary),
      Matrix.singularValues_toEuclideanLin_unitary_mul _ hA.eigenvectorUnitary]
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin d) ℂ)
        (fun j ↦ (hA.eigenvalues j : ℂ)) π hanti k
  calc ∑ k : Fin d, F ((Matrix.toEuclideanLin A).singularValues k)
      = ∑ k : Fin d, F ‖(hA.eigenvalues (π k) : ℂ)‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hsing k]
    _ = ∑ j : Fin d, F ‖(hA.eigenvalues j : ℂ)‖ :=
        Equiv.sum_comp π (fun j ↦ F ‖(hA.eigenvalues j : ℂ)‖)
    _ = (A.charpoly.roots.map fun z : ℂ ↦ F ‖z‖).sum := by
        rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Function.comp_def,
          ← Finset.sum_eq_multiset_sum]
        rfl

/-- When `f` is Hermitian almost everywhere on `D`, its singular-value functional on `F` equals
its eigenvalue functional evaluated at `z ↦ F ‖z‖`. -/
theorem matrixSymbolSingularValueFunctional_eq_eigenvalueFunctional_norm {k r : ℕ}
    (D : Set (Fin k → ℝ)) {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ᵐ x ∂(volume.restrict D), (f x).IsHermitian) (F : ℝ → ℂ) :
    matrixSymbolSingularValueFunctional D f F =
      matrixSymbolEigenvalueFunctional D f (fun z : ℂ ↦ F ‖z‖) := by
  rw [matrixSymbolSingularValueFunctional_apply, matrixSymbolEigenvalueFunctional_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [sum_singularValues_eq_sum_roots_norm hx F]

end MatrixSymbolFunctionals

end MeasureTheory

namespace Matrix

section MatrixSymbolDist

/-- Asymptotic eigenvalue distribution of a matrix-sequence `A` along filter `l` with
matrix-valued symbol `f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ` on `D`. -/
def HasMatrixSymbolEigenvalueDist {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  HasFunctionalEigenvalueDist l d A (MeasureTheory.matrixSymbolEigenvalueFunctional D f)

/-- Definitional characterization of `Matrix.HasMatrixSymbolEigenvalueDist`. -/
theorem hasMatrixSymbolEigenvalueDist_def {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    HasMatrixSymbolEigenvalueDist l d A D f ↔
      HasFunctionalEigenvalueDist l d A (MeasureTheory.matrixSymbolEigenvalueFunctional D f) := by
  rfl

/-- Asymptotic singular-value distribution of a matrix-sequence `A` along filter `l` with
matrix-valued symbol `f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ` on `D`. -/
def HasMatrixSymbolSingularValueDist {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  HasFunctionalSingularValueDist l d A (MeasureTheory.matrixSymbolSingularValueFunctional D f)

/-- Definitional characterization of `Matrix.HasMatrixSymbolSingularValueDist`. -/
theorem hasMatrixSymbolSingularValueDist_def {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {k r : ℕ} (D : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    HasMatrixSymbolSingularValueDist l d A D f ↔
      HasFunctionalSingularValueDist l d A
        (MeasureTheory.matrixSymbolSingularValueFunctional D f) := by
  rfl

/-- Pulling back `Matrix.HasFunctionalEigenvalueDist` along a filter-tending map `φ`. -/
theorem HasFunctionalEigenvalueDist.comp_tendsto {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'}
    {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {η : (ℂ → ℂ) → ℂ}
    (h : HasFunctionalEigenvalueDist l d A η) {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    HasFunctionalEigenvalueDist l' (d ∘ φ) (fun i ↦ A (φ i)) η :=
  fun F hFc hFs ↦ (h F hFc hFs).comp hφ

/-- Pulling back `Matrix.HasFunctionalSingularValueDist` along a filter-tending map `φ`. -/
theorem HasFunctionalSingularValueDist.comp_tendsto {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'}
    {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {η : (ℝ → ℂ) → ℂ}
    (h : HasFunctionalSingularValueDist l d A η) {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    HasFunctionalSingularValueDist l' (d ∘ φ) (fun i ↦ A (φ i)) η :=
  fun F hFc hFs ↦ (h F hFc hFs).comp hφ

/-- Pulling back `Matrix.HasMatrixSymbolEigenvalueDist` along a filter-tending map `φ`. -/
theorem HasMatrixSymbolEigenvalueDist.comp_tendsto {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'}
    {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {k r : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (h : HasMatrixSymbolEigenvalueDist l d A D f) {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    HasMatrixSymbolEigenvalueDist l' (d ∘ φ) (fun i ↦ A (φ i)) D f :=
  HasFunctionalEigenvalueDist.comp_tendsto h hφ

/-- Pulling back `Matrix.HasMatrixSymbolSingularValueDist` along a filter-tending map `φ`. -/
theorem HasMatrixSymbolSingularValueDist.comp_tendsto {ι ι' : Type*} {l : Filter ι}
    {l' : Filter ι'} {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {k r : ℕ}
    {D : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (h : HasMatrixSymbolSingularValueDist l d A D f) {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    HasMatrixSymbolSingularValueDist l' (d ∘ φ) (fun i ↦ A (φ i)) D f :=
  HasFunctionalSingularValueDist.comp_tendsto h hφ

private lemma charpoly_unitary_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U : unitaryGroup (Fin n) ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ)).charpoly =
      A.charpoly := by
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem U.2
  calc ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ)).charpoly
      = ((U : Matrix (Fin n) (Fin n) ℂ) * ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A)).charpoly :=
        Matrix.charpoly_mul_comm _ _
    _ = (((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) * A).charpoly := by
        rw [Matrix.mul_assoc]
    _ = A.charpoly := by rw [hU, Matrix.one_mul]

private lemma charpoly_submatrix_equiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin n ≃ Fin n) : (A.submatrix e e).charpoly = A.charpoly := by
  have hchar : charmatrix (A.submatrix e e) = (charmatrix A).submatrix e e := by
    ext i j
    simp [charmatrix, Matrix.diagonal_apply, e.injective.eq_iff]
  rw [charpoly, hchar, Matrix.det_submatrix_equiv_self]
  rfl

private lemma permMat_mem_unitaryGroup {n : ℕ} (e : Fin n ≃ Fin n) :
    (Matrix.of fun i j : Fin n ↦ if e i = j then (1 : ℂ) else 0) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff, eq_comm]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ (e i)) h

private def permMatUnitary {n : ℕ} (e : Fin n ≃ Fin n) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j : Fin n ↦ if e i = j then (1 : ℂ) else 0, permMat_mem_unitaryGroup e⟩

private lemma submatrix_equiv_eq_perm_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin n ≃ Fin n) :
    A.submatrix e e =
      (permMatUnitary e : Matrix (Fin n) (Fin n) ℂ) * A *
        ((star (permMatUnitary e) : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  change A.submatrix e e =
    (permMatUnitary e : Matrix (Fin n) (Fin n) ℂ) * A *
      (permMatUnitary e : Matrix (Fin n) (Fin n) ℂ)ᴴ
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, permMatUnitary,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (e j)]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ (e i)) h
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ (e j)) h

private lemma singularValues_submatrix_equiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin n ≃ Fin n) :
    (A.submatrix e e).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  rw [submatrix_equiv_eq_perm_conj A e,
    singularValues_toEuclideanLin_mul_unitary _ (star (permMatUnitary e)),
    singularValues_toEuclideanLin_unitary_mul _ (permMatUnitary e)]

/-- Unitary similarity preserves `Matrix.HasMatrixSymbolEigenvalueDist`. -/
theorem HasMatrixSymbolEigenvalueDist.unitary_conj {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {k r : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (h : HasMatrixSymbolEigenvalueDist l d A D f)
    (U : ∀ i, unitaryGroup (Fin (d i)) ℂ) :
    HasMatrixSymbolEigenvalueDist l d
      (fun i ↦ (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ)ᴴ * A i *
        (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ)) D f := by
  intro F hFc hFs
  exact (h F hFc hFs).congr fun i ↦ by rw [charpoly_unitary_conj]

/-- Permutation similarity preserves `Matrix.HasMatrixSymbolEigenvalueDist`. -/
theorem HasMatrixSymbolEigenvalueDist.submatrix_equiv {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {k r : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (h : HasMatrixSymbolEigenvalueDist l d A D f)
    (e : ∀ i, Fin (d i) ≃ Fin (d i)) :
    HasMatrixSymbolEigenvalueDist l d (fun i ↦ (A i).submatrix (e i) (e i)) D f := by
  intro F hFc hFs
  exact (h F hFc hFs).congr fun i ↦ by rw [charpoly_submatrix_equiv]

/-- Permutation similarity preserves `Matrix.HasMatrixSymbolSingularValueDist`. -/
theorem HasMatrixSymbolSingularValueDist.submatrix_equiv {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {k r : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (h : HasMatrixSymbolSingularValueDist l d A D f)
    (e : ∀ i, Fin (d i) ≃ Fin (d i)) :
    HasMatrixSymbolSingularValueDist l d (fun i ↦ (A i).submatrix (e i) (e i)) D f := by
  intro F hFc hFs
  exact (h F hFc hFs).congr fun i ↦ by rw [singularValues_submatrix_equiv]

private lemma exists_radius_of_hasCompactSupport {α : Type*} [NormedAddCommGroup α]
    {F : α → ℂ} (hF : HasCompactSupport F) : ∃ R > 0, ∀ x : α, R ≤ ‖x‖ → F x = 0 := by
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_ball (0 : α)
  refine ⟨max R 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hFx
  have hmem : x ∈ Metric.ball (0 : α) R := hR (subset_tsupport F (Function.mem_support.mpr hFx))
  rw [Metric.mem_ball, dist_zero_right] at hmem
  exact (hmem.trans_le (le_max_left R 1)).not_ge hx

private lemma hasCompactSupport_of_vanish_outside_ball {α : Type*} [NormedAddCommGroup α]
    [ProperSpace α] {F : α → ℂ} {R : ℝ} (hvanish : ∀ x : α, R < ‖x‖ → F x = 0) :
    HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : α) R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact not_lt.mp fun hlt ↦ hx (hvanish x hlt)

private lemma hasCompactSupport_comp_norm {F : ℝ → ℂ} (hF : HasCompactSupport F) :
    HasCompactSupport fun z : ℂ ↦ F ‖z‖ := by
  obtain ⟨R, -, hR⟩ := exists_radius_of_hasCompactSupport hF
  exact hasCompactSupport_of_vanish_outside_ball fun z hz ↦ hR ‖z‖ (by simpa using hz.le)

/-- For a Hermitian matrix-sequence and an a.e. Hermitian matrix-valued symbol `f`, asymptotic
eigenvalue distribution implies asymptotic singular-value distribution. -/
theorem HasMatrixSymbolSingularValueDist.of_hermitian_hasMatrixSymbolEigenvalueDist
    {ι : Type*} {l : Filter ι} {d : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hA : ∀ i, (A i).IsHermitian) {k r : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ᵐ x ∂(volume.restrict D), (f x).IsHermitian)
    (h : HasMatrixSymbolEigenvalueDist l d A D f) :
    HasMatrixSymbolSingularValueDist l d A D f := by
  intro F hFc hFs
  have hlim := h (fun z : ℂ ↦ F ‖z‖) (hFc.comp continuous_norm) (hasCompactSupport_comp_norm hFs)
  rw [← MeasureTheory.matrixSymbolSingularValueFunctional_eq_eigenvalueFunctional_norm D hf F]
    at hlim
  exact hlim.congr fun i ↦ by
    rw [MeasureTheory.sum_singularValues_eq_sum_roots_norm (hA i) F]

end MatrixSymbolDist

/-! ### 2. Counting-Function Perturbation Bound (Shared by Block-Szegő and Extradimensional) -/

section CountingPerturbation

private lemma exists_step_approx_real (G : ℝ → ℂ) (hGc : Continuous G)
    (hGs : HasCompactSupport G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (K : ℕ) (a : ℕ → ℝ),
      0 ≤ M ∧ (∀ x, ‖G x‖ ≤ M) ∧ Monotone a ∧
      (∀ x, ‖G x - ∑ p : Fin K,
        (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) x‖ ≤ ε) := by
  obtain ⟨M0, hM0⟩ := hGs.exists_bound_of_continuous hGc
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right M0 0
  have hG_bound (x : ℝ) : ‖G x‖ ≤ M := (hM0 x).trans (le_max_left M0 0)
  have huc : UniformContinuous G := hGs.uniformContinuous_of_continuous hGc
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let δ : ℝ := δ1 / 2
  have hδ_pos : 0 < δ := by positivity
  have huc_le (x y : ℝ) (hxy : |x - y| ≤ δ) : ‖G x - G y‖ ≤ ε := by
    rw [← dist_eq_norm]
    have hlt : dist x y < δ1 := by
      rw [Real.dist_eq]
      have hhalf : δ < δ1 := half_lt_self hδ1_pos
      linarith
    exact (hδ1 hlt).le
  obtain ⟨R0, hR0_pos, hR0⟩ := exists_radius_of_hasCompactSupport hGs
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((2 * R0) / δ)
  have hK_pos_real : (0 : ℝ) < K := (div_pos (by linarith) hδ_pos).trans hK_gt
  have hK_pos : 0 < K := by exact_mod_cast hK_pos_real
  let step : ℝ := (2 * R0) / (K : ℝ)
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ hK_pos_real]
    exact (div_lt_iff₀ hδ_pos).mp hK_gt |>.trans_eq (mul_comm _ _)
  let a : ℕ → ℝ := fun p ↦ -R0 + (p : ℝ) * step
  have ha0 : a 0 = -R0 := by simp [a]
  have haK : a K = R0 := by
    simp only [a, step]
    field_simp [hK_pos_real.ne']
    ring
  have ha_step : ∀ p, a p ≤ a (p + 1) := fun p ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]
    have hnn : 0 ≤ step := by positivity
    linarith
  have ha_mono : Monotone a := monotone_nat_of_le_succ ha_step
  have ha_diff : ∀ p, a (p + 1) - a p = step := fun p ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  refine ⟨M, K, a, hM, hG_bound, ha_mono, fun x ↦ ?_⟩
  by_cases hx_mem : x ∈ Set.Ioc (-R0) R0
  · let S : Finset (Fin K) := Finset.univ.filter fun p : Fin K ↦ x ≤ a (p.1 + 1)
    have hS_ne : S.Nonempty := by
      refine ⟨⟨K - 1, Nat.sub_lt hK_pos one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [show (⟨K - 1, Nat.sub_lt hK_pos one_pos⟩ : Fin K).1 + 1 = K from
        Nat.sub_add_cancel hK_pos, haK]
      exact hx_mem.2
    let p0 : Fin K := S.min' hS_ne
    have hp0_le : x ≤ a (p0.1 + 1) := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
    have hp0_gt : a p0 < x := by
      rcases Nat.eq_zero_or_pos p0.1 with h0 | hpos
      · simpa [h0, ha0] using hx_mem.1
      · have hq_lt : (⟨p0.1 - 1, by omega⟩ : Fin K) < p0 := by simp [Fin.lt_def]; omega
        have hq_not : (⟨p0.1 - 1, by omega⟩ : Fin K) ∉ S :=
          fun hm ↦ (S.min'_le _ hm).not_gt hq_lt
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq_not
        simpa [Nat.sub_add_cancel hpos] using hq_not
    have hstep_val :
        (∑ p : Fin K, (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) x) = G (a p0) := by
      calc (∑ p : Fin K, (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) x)
          = (Set.Ioc (a p0) (a (p0.1 + 1))).indicator (fun _ ↦ G (a p0)) x := by
            refine Finset.sum_eq_single p0 ?_ (fun h ↦ absurd (Finset.mem_univ p0) h)
            intro p _ hpne
            suffices hnot : x ∉ Set.Ioc (a p) (a (p.1 + 1)) by simp [hnot]
            rcases hpne.lt_or_gt with hlt | hgt
            · have hp_not : p ∉ S := fun hm ↦ (S.min'_le p hm).not_gt hlt
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp_not
              exact fun hx ↦ hp_not.not_ge hx.2
            · exact fun hx ↦ hx.1.not_ge (hp0_le.trans (ha_mono (Nat.succ_le_of_lt hgt)))
        _ = G (a p0) := Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hp0_gt, hp0_le⟩) _
    rw [hstep_val]
    refine huc_le x (a p0) ?_
    rw [abs_of_pos (sub_pos.mpr hp0_gt)]
    have hle : x - a p0 ≤ a (p0.1 + 1) - a p0 := sub_le_sub_right hp0_le _
    rw [ha_diff] at hle
    exact hle.trans hstep_lt.le
  · have hGx : G x = 0 :=
      hR0 x (not_lt.mp fun hlt ↦
        hx_mem (Set.mem_Ioc.mpr ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩))
    have hGsx :
        (∑ p : Fin K, (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) x) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      suffices hnot : x ∉ Set.Ioc (a p) (a (p.1 + 1)) by simp [hnot]
      intro hx
      exact absurd (Set.mem_Ioc.mpr
        ⟨(ha0 ▸ ha_mono (Nat.zero_le p.1)).trans_lt hx.1,
          hx.2.trans (haK ▸ ha_mono (Nat.succ_le_of_lt p.isLt))⟩) hx_mem
    simp [hGx, hGsx, hε.le]

private lemma card_filter_Ioc_eq_sub {d : ℕ} (x : Fin d → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ((Finset.univ.filter fun j : Fin d ↦ x j ∈ Set.Ioc t₁ t₂).card : ℝ) =
      ((Finset.univ.filter fun j : Fin d ↦ x j ≤ t₂).card : ℝ) -
        ((Finset.univ.filter fun j : Fin d ↦ x j ≤ t₁).card : ℝ) := by
  have hsub : (Finset.univ.filter fun j : Fin d ↦ x j ≤ t₁) ⊆
      (Finset.univ.filter fun j : Fin d ↦ x j ≤ t₂) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans ht
  have hsdiff : (Finset.univ.filter fun j : Fin d ↦ x j ∈ Set.Ioc t₁ t₂) =
      (Finset.univ.filter fun j : Fin d ↦ x j ≤ t₂) \
        (Finset.univ.filter fun j : Fin d ↦ x j ≤ t₁) := by
    ext j
    simp [Set.mem_Ioc, and_comm]
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

private lemma norm_avg_sub_avg_le_of_count_diff (G : ℝ → ℂ) (hGc : Continuous G)
    (hGs : HasCompactSupport G) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {d₁ d₂ : ℕ}, 0 < d₁ → 0 < d₂ →
      ∀ (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ) {c : ℝ}, 0 ≤ c →
      (∀ t : ℝ, |((Finset.univ.filter fun j : Fin d₁ ↦ x j ≤ t).card : ℝ) -
        ((Finset.univ.filter fun j : Fin d₂ ↦ y j ≤ t).card : ℝ)| ≤ c) →
      ‖(d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, G (x j) - (d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, G (y j)‖ ≤
        ε + C₁ * (c / (d₁ : ℝ)) + C₂ * |1 - (d₂ : ℝ) / (d₁ : ℝ)| := by
  obtain ⟨M, K, a, hM, hG_bound, ha_mono, hG_approx⟩ :=
    exists_step_approx_real G hGc hGs (ε := ε / 2) (by linarith)
  let Gstep : ℝ → ℂ := fun t ↦
    ∑ p : Fin K, (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) t
  refine ⟨2 * K * M, K * M, by positivity, by positivity,
    fun {d₁ d₂} hd₁ hd₂ x y {c} hc hcount ↦ ?_⟩
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hstep_avg {d : ℕ} (hd : 0 < d) (z : Fin d → ℝ) :
      ‖(d : ℂ)⁻¹ * ∑ j : Fin d, G (z j) - (d : ℂ)⁻¹ * ∑ j : Fin d, Gstep (z j)‖ ≤ ε / 2 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (d : ℝ)⁻¹ * ‖∑ j : Fin d, (G (z j) - Gstep (z j))‖
        ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, ‖G (z j) - Gstep (z j)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, (ε / 2) := by gcongr with j; exact hG_approx (z j)
      _ = ε / 2 := by simp [hd_pos.ne']
  have hstep_sum {d : ℕ} (z : Fin d → ℝ) :
      (d : ℂ)⁻¹ * ∑ j : Fin d, Gstep (z j) =
        ∑ p : Fin K,
          (((d : ℝ)⁻¹ *
            ((Finset.univ.filter fun j : Fin d ↦ z j ∈ Set.Ioc (a p) (a (p.1 + 1))).card : ℝ) :
            ℝ) : ℂ) * G (a p) := by
    simp only [Gstep]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum_ind :
        ∑ j : Fin d, (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) (z j) =
          (((Finset.univ.filter fun j : Fin d ↦ z j ∈ Set.Ioc (a p) (a (p.1 + 1))).card : ℕ) : ℂ) *
            G (a p) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin d ↦ z j ∈ Set.Ioc (a p) (a (p.1 + 1)))]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ z j ∈ Set.Ioc (a p) (a (p.1 + 1))),
          (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) (z j) =
          ((Finset.univ.filter fun j : Fin d ↦ z j ∈ Set.Ioc (a p) (a (p.1 + 1))).card : ℂ) *
            G (a p) := by
        rw [Finset.sum_congr rfl fun j hj ↦
          Set.indicator_of_mem (Finset.mem_filter.mp hj).2 _]
        simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ z j ∉ Set.Ioc (a p) (a (p.1 + 1))),
          (Set.Ioc (a p) (a (p.1 + 1))).indicator (fun _ ↦ G (a p)) (z j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (Finset.mem_filter.mp hj).2 _
      rw [h1, h2, add_zero]
    rw [hsum_ind, ← mul_assoc]
    push_cast; rfl
  have hstep_diff :
      ‖(d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, Gstep (x j) - (d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, Gstep (y j)‖ ≤
        (2 * K * M) * (c / (d₁ : ℝ)) + (K * M) * |1 - (d₂ : ℝ) / (d₁ : ℝ)| := by
    rw [hstep_sum x, hstep_sum y, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p : Fin K,
            ‖(((d₁ : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin d₁ ↦
                x j ∈ Set.Ioc (a p) (a (p.1 + 1))).card : ℝ) : ℝ) : ℂ) * G (a p) -
              (((d₂ : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin d₂ ↦
                y j ∈ Set.Ioc (a p) (a (p.1 + 1))).card : ℝ) : ℝ) : ℂ) * G (a p)‖
        ≤ ∑ _p : Fin K, (2 * (c / (d₁ : ℝ)) + |1 - (d₂ : ℝ) / (d₁ : ℝ)|) * M := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          let nx : ℝ := ((Finset.univ.filter fun j : Fin d₁ ↦
            x j ∈ Set.Ioc (a p) (a (p.1 + 1))).card : ℝ)
          let ny : ℝ := ((Finset.univ.filter fun j : Fin d₂ ↦
            y j ∈ Set.Ioc (a p) (a (p.1 + 1))).card : ℝ)
          change |(d₁ : ℝ)⁻¹ * nx - (d₂ : ℝ)⁻¹ * ny| * ‖G (a p)‖ ≤ _
          have hny_nn : 0 ≤ ny := Nat.cast_nonneg _
          have hny_le : ny ≤ (d₂ : ℝ) :=
            Nat.cast_le.mpr
              ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin d₂))
          have hIoc_diff : |nx - ny| ≤ 2 * c := by
            dsimp only [nx, ny]
            rw [card_filter_Ioc_eq_sub x (ha_mono (Nat.le_succ p.1)),
              card_filter_Ioc_eq_sub y (ha_mono (Nat.le_succ p.1))]
            have hrew :
                (((Finset.univ.filter fun j : Fin d₁ ↦ x j ≤ a (p.1 + 1)).card : ℝ) -
                  ((Finset.univ.filter fun j : Fin d₁ ↦ x j ≤ a p).card : ℝ)) -
                (((Finset.univ.filter fun j : Fin d₂ ↦ y j ≤ a (p.1 + 1)).card : ℝ) -
                  ((Finset.univ.filter fun j : Fin d₂ ↦ y j ≤ a p).card : ℝ)) =
                (((Finset.univ.filter fun j : Fin d₁ ↦ x j ≤ a (p.1 + 1)).card : ℝ) -
                  ((Finset.univ.filter fun j : Fin d₂ ↦ y j ≤ a (p.1 + 1)).card : ℝ)) -
                (((Finset.univ.filter fun j : Fin d₁ ↦ x j ≤ a p).card : ℝ) -
                  ((Finset.univ.filter fun j : Fin d₂ ↦ y j ≤ a p).card : ℝ)) := by ring
            rw [hrew]
            calc |_ - _| ≤ |_| + |_| := abs_sub _ _
              _ ≤ c + c := add_le_add (hcount _) (hcount _)
              _ = 2 * c := by ring
          have hcoeff : |(d₁ : ℝ)⁻¹ * nx - (d₂ : ℝ)⁻¹ * ny| ≤
              2 * (c / (d₁ : ℝ)) + |1 - (d₂ : ℝ) / (d₁ : ℝ)| := by
            have hsplit : (d₁ : ℝ)⁻¹ * nx - (d₂ : ℝ)⁻¹ * ny =
                (d₁ : ℝ)⁻¹ * (nx - ny) + ((d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹) * ny := by ring
            rw [hsplit]
            have h1 : |(d₁ : ℝ)⁻¹ * (nx - ny)| ≤ 2 * (c / (d₁ : ℝ)) := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hd₁_pos)]
              calc (d₁ : ℝ)⁻¹ * |nx - ny| ≤ (d₁ : ℝ)⁻¹ * (2 * c) := by gcongr
                _ = 2 * (c / (d₁ : ℝ)) := by ring
            have h2 : |((d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹) * ny| ≤ |1 - (d₂ : ℝ) / (d₁ : ℝ)| := by
              rw [abs_mul, abs_of_nonneg hny_nn]
              have heq : |(d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹| * (d₂ : ℝ) = |1 - (d₂ : ℝ) / (d₁ : ℝ)| := by
                calc |(d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹| * (d₂ : ℝ)
                    = |(d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹| * |(d₂ : ℝ)| := by rw [abs_of_pos hd₂_pos]
                  _ = |((d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹) * (d₂ : ℝ)| := (abs_mul _ _).symm
                  _ = |(d₂ : ℝ) / (d₁ : ℝ) - 1| := by
                      congr 1; field_simp [hd₁_pos.ne', hd₂_pos.ne']
                  _ = |1 - (d₂ : ℝ) / (d₁ : ℝ)| := abs_sub_comm _ _
              calc |(d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹| * ny
                  ≤ |(d₁ : ℝ)⁻¹ - (d₂ : ℝ)⁻¹| * (d₂ : ℝ) := by gcongr
                _ = |1 - (d₂ : ℝ) / (d₁ : ℝ)| := heq
            exact (abs_add_le _ _).trans (add_le_add h1 h2)
          exact mul_le_mul hcoeff (hG_bound (a p)) (norm_nonneg _) (by positivity)
      _ = (2 * K * M) * (c / (d₁ : ℝ)) + (K * M) * |1 - (d₂ : ℝ) / (d₁ : ℝ)| := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  calc ‖(d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, G (x j) - (d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, G (y j)‖
      ≤ ‖(d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, G (x j) - (d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, Gstep (x j)‖ +
          ‖(d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, Gstep (x j) - (d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, Gstep (y j)‖ +
          ‖(d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, Gstep (y j) - (d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, G (y j)‖ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub
          ((d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, G (x j))
          ((d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, Gstep (x j))
          ((d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, G (y j))
        have h2 := norm_sub_le_norm_sub_add_norm_sub
          ((d₁ : ℂ)⁻¹ * ∑ j : Fin d₁, Gstep (x j))
          ((d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, Gstep (y j))
          ((d₂ : ℂ)⁻¹ * ∑ j : Fin d₂, G (y j))
        linarith
    _ ≤ ε / 2 + ((2 * K * M) * (c / (d₁ : ℝ)) + (K * M) * |1 - (d₂ : ℝ) / (d₁ : ℝ)|) +
          ε / 2 := by
        have h3 := hstep_avg hd₂ y
        rw [norm_sub_rev] at h3
        linarith [hstep_avg hd₁ x, hstep_diff, h3]
    _ = ε + (2 * K * M) * (c / (d₁ : ℝ)) + (K * M) * |1 - (d₂ : ℝ) / (d₁ : ℝ)| := by ring

end CountingPerturbation

/-! ### 3. Block-Szegő / Tilli Distribution Theorems for Matrix Trigonometric Polynomials -/

section BlockSzego

private lemma charpoly_finBlockDiagonal {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    (finBlockDiagonal B).charpoly = ∏ x : Fin d, (B x).charpoly := by
  rw [finBlockDiagonal_eq_blockDiagonal]
  let e : Fin r × Fin d ≃ Fin (d * r) := (Equiv.prodComm (Fin r) (Fin d)).trans finProdFinEquiv
  have hchar : charmatrix ((Matrix.blockDiagonal B).reindex e e) =
      (charmatrix (Matrix.blockDiagonal B)).submatrix e.symm e.symm := by
    ext i j
    simp [charmatrix, Matrix.reindex_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]
  rw [charpoly, hchar, Matrix.det_submatrix_equiv_self]
  have hcm : charmatrix (Matrix.blockDiagonal B) =
      Matrix.blockDiagonal (fun x : Fin d ↦ charmatrix (B x)) := by
    ext ⟨α, x⟩ ⟨β, y⟩
    by_cases hxy : x = y
    · subst hxy
      simp [charmatrix, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    · simp [charmatrix, Matrix.blockDiagonal_apply, hxy]
  rw [hcm, Matrix.det_blockDiagonal]
  rfl

private lemma sum_roots_finBlockDiagonal {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) ℂ) (F : ℂ → ℂ) :
    ((finBlockDiagonal B).charpoly.roots.map F).sum =
      ∑ x : Fin d, ((B x).charpoly.roots.map F).sum := by
  rw [charpoly_finBlockDiagonal]
  have hne : (∏ x : Fin d, (B x).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ (B x).charpoly_monic.ne_zero
  rw [Polynomial.roots_prod (fun x ↦ (B x).charpoly) Finset.univ hne,
    Multiset.map_bind, Multiset.sum_bind]
  simp only [← Finset.sum_eq_multiset_sum]

/-- **Block-circulant distribution theorem**: for a Hermitian-valued matrix trigonometric
polynomial `f` of degree at most `deg`, the multilevel block-circulant sequence
`{C_n(f)}_n` has asymptotic eigenvalue distribution `(symmPiBox k, f)`. -/
theorem hasMatrixSymbolEigenvalueDist_multilevelBlockCirculant_of_isMatrixTrigPolyDeg
    {k r : ℕ} {deg : Fin k → ℕ} {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : MeasureTheory.IsMatrixTrigPolyDeg deg f)
    (hf_herm : ∀ θ : Fin k → ℝ, (f θ).IsHermitian) :
    HasMatrixSymbolEigenvalueDist (multiIndexAtTop k) (fun n ↦ (∏ i, n i) * r)
      (fun n ↦ multilevelBlockCirculant n deg f) (MeasureTheory.symmPiBox k) f := by
  intro F hFc hFs
  let G : (Fin k → ℝ) → ℂ := fun θ ↦ (r : ℂ)⁻¹ * ((f θ).charpoly.roots.map F).sum
  have hG_eq : G = fun θ ↦ (r : ℂ)⁻¹ *
      ∑ j : Fin (Fintype.card (Fin r)), F ((hf_herm θ).eigenvalues₀ j : ℂ) := by
    ext θ
    exact avg_charpoly_roots_eq_sum_eigenvalues₀ (hf_herm θ) F
  have hG_cont : Continuous G := by
    rw [hG_eq]
    have hsub : Continuous fun θ : Fin k → ℝ ↦
        (⟨f θ, hf_herm θ⟩ : {A : Matrix (Fin r) (Fin r) ℂ // A.IsHermitian}) :=
      hf.continuous.subtype_mk hf_herm
    have heig : Continuous fun θ : Fin k → ℝ ↦ (hf_herm θ).eigenvalues₀ :=
      Matrix.continuous_eigenvalues₀.comp hsub
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    exact hFc.comp (Complex.continuous_ofReal.comp ((continuous_apply j).comp heig))
  have hG_per : MeasureTheory.IsPeriodPi2 G := fun θ m ↦ by
    dsimp only [G]
    rw [hf.isPeriodPi2 θ m]
  have hev_pos : ∀ᶠ n in multiIndexAtTop k, ∀ i : Fin k, 0 < n i :=
    eventually_multiIndexAtTop_iff.mpr ⟨1, fun n hn i ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have havg_eq : ∀ᶠ n in multiIndexAtTop k,
      (((∏ i, n i) * r : ℕ) : ℂ)⁻¹ *
          ((multilevelBlockCirculant n deg f).charpoly.roots.map F).sum =
        ((∏ i, n i : ℕ) : ℂ)⁻¹ *
          ∑ a : ∀ i : Fin k, Fin (n i), G (MeasureTheory.torusGridPt n a) := by
    filter_upwards [hev_pos] with n hn
    let U : unitaryGroup (Fin ((∏ i, n i) * r)) ℂ :=
      ⟨blockKronUnitaryDFT n r, blockKronUnitaryDFT_mem_unitaryGroup r hn⟩
    let B : Fin (∏ i, n i) → Matrix (Fin r) (Fin r) ℂ :=
      fun x ↦ f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x))
    have hconj :=
      conjTranspose_blockKronUnitaryDFT_mul_multilevelBlockCirculant_mul_blockKronUnitaryDFT hn hf
    have hchar : (multilevelBlockCirculant n deg f).charpoly = (finBlockDiagonal B).charpoly := by
      rw [← charpoly_unitary_conj (multilevelBlockCirculant n deg f) U]
      exact congrArg Matrix.charpoly hconj
    rw [hchar, sum_roots_finBlockDiagonal B F]
    have hsum_idx :
        ∑ x : Fin (∏ i, n i), ((B x).charpoly.roots.map F).sum =
          ∑ a : ∀ i : Fin k, Fin (n i),
            ((f (MeasureTheory.torusGridPt n a)).charpoly.roots.map F).sum :=
      ((multiIdxEquivFin n).sum_comp fun x ↦ ((B x).charpoly.roots.map F).sum).symm.trans
        (Finset.sum_congr rfl fun a _ ↦ by simp [B])
    rw [hsum_idx]
    simp only [G, ← Finset.mul_sum, Nat.cast_mul, mul_inv]
    ring
  have hlim :
      Tendsto (fun n : Fin k → ℕ ↦
          (∏ i, n i : ℂ)⁻¹ * ∑ a : ∀ i : Fin k, Fin (n i), G (MeasureTheory.torusGridPt n a))
        (multiIndexAtTop k)
        (𝓝 (((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in MeasureTheory.posPiBox k, G θ)) :=
    MeasureTheory.tendsto_avg_torusGridPt_posPiBox hG_cont
  have hsym_eq : ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in MeasureTheory.posPiBox k, G θ =
      MeasureTheory.matrixSymbolEigenvalueFunctional (MeasureTheory.symmPiBox k) f F := by
    rw [MeasureTheory.integral_posPiBox_eq_symmPiBox hG_per,
      MeasureTheory.matrixSymbolEigenvalueFunctional_apply, MeasureTheory.volume_real_symmPiBox]
    push_cast; rfl
  rw [hsym_eq] at hlim
  exact hlim.congr' (havg_eq.mono fun n h ↦ by simpa [Nat.cast_prod] using h.symm)

private lemma hasCompactSupport_comp_ofReal {F : ℂ → ℂ} (hF : HasCompactSupport F) :
    HasCompactSupport fun t : ℝ ↦ F (t : ℂ) := by
  obtain ⟨R, -, hR⟩ := exists_radius_of_hasCompactSupport hF
  exact hasCompactSupport_of_vanish_outside_ball fun t ht ↦ hR (t : ℂ) (by simpa using ht.le)

/-- **Block-Szegő / Tilli eigenvalue theorem for matrix trigonometric polynomials**: for a
Hermitian-valued matrix trigonometric polynomial `f` of degree at most `deg`, the multilevel
block-Toeplitz sequence `{T_n(f)}_n` has asymptotic eigenvalue distribution `(symmPiBox k, f)`. -/
theorem hasMatrixSymbolEigenvalueDist_multilevelBlockToeplitz_of_isMatrixTrigPolyDeg
    {k r : ℕ} {deg : Fin k → ℕ} {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : MeasureTheory.IsMatrixTrigPolyDeg deg f)
    (hf_herm : ∀ θ : Fin k → ℝ, (f θ).IsHermitian) :
    HasMatrixSymbolEigenvalueDist (multiIndexAtTop k) (fun n ↦ (∏ i, n i) * r)
      (fun n ↦ multilevelBlockToeplitz n f) (MeasureTheory.symmPiBox k) f := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro F _ _
    simp [MeasureTheory.matrixSymbolEigenvalueFunctional_apply]
  intro F hFc hFs
  have hC_lim :=
    hasMatrixSymbolEigenvalueDist_multilevelBlockCirculant_of_isMatrixTrigPolyDeg hf hf_herm
      F hFc hFs
  suffices hdiff :
      Tendsto (fun n : Fin k → ℕ ↦
        (((∏ i, n i) * r : ℕ) : ℂ)⁻¹ * ((multilevelBlockToeplitz n f).charpoly.roots.map F).sum -
        (((∏ i, n i) * r : ℕ) : ℂ)⁻¹ *
          ((multilevelBlockCirculant n deg f).charpoly.roots.map F).sum)
        (multiIndexAtTop k) (𝓝 0) by
    simpa using hdiff.add hC_lim
  let G : ℝ → ℂ := fun t ↦ F (t : ℂ)
  have hGc : Continuous G := hFc.comp Complex.continuous_ofReal
  have hGs : HasCompactSupport G := hasCompactSupport_comp_ofReal hFs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C₁, C₂, hC₁, _, hbound⟩ :=
    norm_avg_sub_avg_le_of_count_diff G hGc hGs (ε := ε / 2) (by linarith)
  have hsum_tendsto :
      Tendsto (fun n : Fin k → ℕ ↦ ∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ))
        (multiIndexAtTop k) (𝓝 0) := by
    have hcoord (i : Fin k) :
        Tendsto (fun n : Fin k → ℕ ↦ 2 * (deg i : ℝ) / (n i : ℝ))
          (multiIndexAtTop k) (𝓝 0) := by
      have hc : Tendsto (fun n : Fin k → ℕ ↦ n i) (multiIndexAtTop k) atTop := by
        rw [multiIndexAtTop_def]
        exact Filter.tendsto_pi.mp tendsto_id i
      have hdiv : Tendsto (fun m : ℕ ↦ 2 * (deg i : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := 2 * (deg i : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      exact hdiv.comp hc
    have hind : ∀ s : Finset (Fin k),
        Tendsto (fun n : Fin k → ℕ ↦ ∑ i ∈ s, 2 * (deg i : ℝ) / (n i : ℝ))
          (multiIndexAtTop k) (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have heq : (fun n : Fin k → ℕ ↦ ∑ i ∈ insert a s, 2 * (deg i : ℝ) / (n i : ℝ)) =
            fun n ↦ 2 * (deg a : ℝ) / (n a : ℝ) + ∑ i ∈ s, 2 * (deg i : ℝ) / (n i : ℝ) :=
          funext fun n ↦ Finset.sum_insert ha
        rw [heq]
        simpa using (hcoord a).add ih
    exact hind Finset.univ
  have hscaled :
      Tendsto (fun n : Fin k → ℕ ↦ C₁ * ∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ))
        (multiIndexAtTop k) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hsum_tendsto
  have hev_pos : ∀ᶠ n in multiIndexAtTop k, ∀ i : Fin k, 0 < n i :=
    eventually_multiIndexAtTop_iff.mpr ⟨1, fun n hn i ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have hev_small : ∀ᶠ n in multiIndexAtTop k,
      C₁ * ∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ) < ε / 2 :=
    hscaled.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev_pos, hev_small] with n hn hsmall
  have hdim_pos : 0 < (∏ i, n i) * r :=
    Nat.mul_pos (Finset.prod_pos fun i _ ↦ hn i) hr
  have hcard_pos : 0 < Fintype.card (Fin ((∏ i, n i) * r)) := by
    simpa [Fintype.card_fin] using hdim_pos
  have hT_herm : (multilevelBlockToeplitz n f).IsHermitian :=
    isHermitian_multilevelBlockToeplitz n (Filter.Eventually.of_forall hf_herm)
  have hC_herm : (multilevelBlockCirculant n deg f).IsHermitian :=
    isHermitian_multilevelBlockCirculant hn hf hf_herm
  rw [dist_zero_right, avg_charpoly_roots_eq_sum_eigenvalues₀ hT_herm F,
    avg_charpoly_roots_eq_sum_eigenvalues₀ hC_herm F]
  have hcount : ∀ t : ℝ,
      |((Finset.univ.filter fun j : Fin (Fintype.card (Fin ((∏ i, n i) * r))) ↦
          hT_herm.eigenvalues₀ j ≤ t).card : ℝ) -
        ((Finset.univ.filter fun j : Fin (Fintype.card (Fin ((∏ i, n i) * r))) ↦
          hC_herm.eigenvalues₀ j ≤ t).card : ℝ)| ≤
        ((multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f).rank : ℝ) := by
    intro t
    have h_int := hT_herm.abs_card_eigenvalues₀_le_sub_card_le_rank hC_herm t
    exact_mod_cast h_int
  have hstep := hbound hcard_pos hcard_pos hT_herm.eigenvalues₀ hC_herm.eigenvalues₀
    (Nat.cast_nonneg _) hcount
  simp only [Fintype.card_fin] at hstep
  have hdim_real_pos : (0 : ℝ) < (((∏ i, n i) * r : ℕ) : ℝ) := Nat.cast_pos.mpr hdim_pos
  have hratio_le :
      ((multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f).rank : ℝ) /
        (((∏ i, n i) * r : ℕ) : ℝ) ≤
        ∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ) := by
    rw [div_le_iff₀ hdim_real_pos]
    have hrank := rank_multilevelBlockToeplitz_sub_multilevelBlockCirculant_le hn hf
    calc ((multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f).rank : ℝ)
        ≤ (r : ℝ) * (∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ) := hrank
      _ = (∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ)) * (((∏ i, n i) * r : ℕ) : ℝ) := by
          push_cast; ring
  have h1 : |1 - (((∏ i, n i) * r : ℕ) : ℝ) / (((∏ i, n i) * r : ℕ) : ℝ)| = 0 := by
    rw [div_self hdim_real_pos.ne', sub_self, abs_zero]
  rw [h1, mul_zero, add_zero] at hstep
  calc ‖(((∏ i, n i) * r : ℕ) : ℂ)⁻¹ *
          ∑ j : Fin (Fintype.card (Fin ((∏ i, n i) * r))), G (hT_herm.eigenvalues₀ j) -
        (((∏ i, n i) * r : ℕ) : ℂ)⁻¹ *
          ∑ j : Fin (Fintype.card (Fin ((∏ i, n i) * r))), G (hC_herm.eigenvalues₀ j)‖
      ≤ ε / 2 + C₁ * (((multilevelBlockToeplitz n f -
          multilevelBlockCirculant n deg f).rank : ℝ) / (((∏ i, n i) * r : ℕ) : ℝ)) := hstep
    _ ≤ ε / 2 + C₁ * ∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ) := by gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Block-Szegő / Tilli singular-value theorem for Hermitian matrix trigonometric polynomials**:
for a Hermitian-valued matrix trigonometric polynomial `f` of degree at most `deg`, the multilevel
block-Toeplitz sequence `{T_n(f)}_n` has asymptotic singular-value distribution `(symmPiBox k, f)`.
-/
theorem hasMatrixSymbolSingularValueDist_multilevelBlockToeplitz_of_isMatrixTrigPolyDeg
    {k r : ℕ} {deg : Fin k → ℕ} {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : MeasureTheory.IsMatrixTrigPolyDeg deg f)
    (hf_herm : ∀ θ : Fin k → ℝ, (f θ).IsHermitian) :
    HasMatrixSymbolSingularValueDist (multiIndexAtTop k) (fun n ↦ (∏ i, n i) * r)
      (fun n ↦ multilevelBlockToeplitz n f) (MeasureTheory.symmPiBox k) f :=
  HasMatrixSymbolSingularValueDist.of_hermitian_hasMatrixSymbolEigenvalueDist
    (fun n ↦ isHermitian_multilevelBlockToeplitz n (Filter.Eventually.of_forall hf_herm))
    (Filter.Eventually.of_forall hf_herm)
    (hasMatrixSymbolEigenvalueDist_multilevelBlockToeplitz_of_isMatrixTrigPolyDeg hf hf_herm)

end BlockSzego

/-! ### 4. Extradimensional Theorem (Isometric Projections and Principal Submatrices) -/

section Extradimensional

private lemma exists_unitary_extension_of_isometry {d δ : ℕ} (hδ : δ ≤ d)
    (P : Matrix (Fin d) (Fin δ) ℂ) (hP : Pᴴ * P = 1) :
    ∃ U : unitaryGroup (Fin d) ℂ,
      ∀ (i : Fin d) (j : Fin δ),
        (U : Matrix (Fin d) (Fin d) ℂ) i (Fin.castLE hδ j) = P i j := by
  let s : Set (Fin d) := {j : Fin d | j.val < δ}
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦
    if h : j.val < δ then WithLp.toLp 2 (fun i : Fin d ↦ P i ⟨j.val, h⟩) else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have h1 : j₁.val < δ := hj₁
    have h2 : j₂.val < δ := hj₂
    simp only [Set.domRestrict_apply, v, dite_eq_left_of_eq_true (eq_true h1),
      dite_eq_left_of_eq_true (eq_true h2), PiLp.inner_apply, RCLike.inner_apply]
    have hent := congrFun (congrFun hP ⟨j₁.val, h1⟩) ⟨j₂.val, h2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Complex.star_def] at hent
    have hsum : ∑ i : Fin d, P i ⟨j₂.val, h2⟩ * (starRingEnd ℂ) (P i ⟨j₁.val, h1⟩) =
        ∑ i : Fin d, (starRingEnd ℂ) (P i ⟨j₁.val, h1⟩) * P i ⟨j₂.val, h2⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum, hent]
    have hiff : (⟨j₁.val, h1⟩ : Fin δ) = ⟨j₂.val, h2⟩ ↔ (⟨j₁, hj₁⟩ : s) = ⟨j₂, hj₂⟩ := by
      simp [Fin.ext_iff, Subtype.ext_iff]
    by_cases h : (⟨j₁.val, h1⟩ : Fin δ) = ⟨j₂.val, h2⟩
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let U0 : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ b j i
  have hU0 : U0 ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U0,
      Matrix.one_apply, Complex.star_def]
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
    rw [PiLp.inner_apply] at hinner
    simp only [RCLike.inner_apply] at hinner
    rw [← hinner]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨⟨U0, hU0⟩, fun i j ↦ ?_⟩
  have hmem : Fin.castLE hδ j ∈ s := j.isLt
  have hbj := hb (Fin.castLE hδ j) hmem
  change b (Fin.castLE hδ j) i = P i j
  rw [hbj]
  simp [v, j.isLt]

private lemma abs_card_eigenvalues₀_submatrix_sub_le {d δ : ℕ} (hδ : δ ≤ d)
    {B : Matrix (Fin d) (Fin d) ℂ} (hB : B.IsHermitian) (t : ℝ) :
    |((Finset.univ.filter fun j : Fin (Fintype.card (Fin d)) ↦ hB.eigenvalues₀ j ≤ t).card : ℝ) -
      ((Finset.univ.filter fun j : Fin (Fintype.card (Fin δ)) ↦
        (hB.submatrix (Fin.castLEEmb hδ)).eigenvalues₀ j ≤ t).card : ℝ)| ≤
      ((d - δ : ℕ) : ℝ) := by
  let f : Fin δ ↪ Fin d := Fin.castLEEmb hδ
  let cB := (Finset.univ.filter fun j : Fin (Fintype.card (Fin d)) ↦ hB.eigenvalues₀ j ≤ t).card
  let cS := (Finset.univ.filter fun j : Fin (Fintype.card (Fin δ)) ↦
    (hB.submatrix f).eigenvalues₀ j ≤ t).card
  have hcS_le_cB : cS ≤ cB := by
    let g : Fin (Fintype.card (Fin δ)) → Fin (Fintype.card (Fin d)) := fun j ↦
      Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (j.addNat (Fintype.card (Fin d) - Fintype.card (Fin δ)))
    refine Finset.card_le_card_of_injOn g (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hB.eigenvalues₀_le_eigenvalues₀_submatrix f j).trans hj
    · exact Fin.ext (by
        have hval := congrArg Fin.val h
        simp [g] at hval
        omega)
  have hcB_le_cS : cB ≤ cS + (d - δ) := by
    let S1 : Finset (Fin (Fintype.card (Fin d))) :=
      Finset.univ.filter fun i ↦ i.val < Fintype.card (Fin δ) ∧ hB.eigenvalues₀ i ≤ t
    let S2 : Finset (Fin (Fintype.card (Fin d))) :=
      Finset.univ.filter fun i ↦ Fintype.card (Fin δ) ≤ i.val
    have hunion :
        (Finset.univ.filter fun i : Fin (Fintype.card (Fin d)) ↦ hB.eigenvalues₀ i ≤ t) ⊆
          S1 ∪ S2 := by
      intro i hi
      have hle := (Finset.mem_filter.mp hi).2
      by_cases hlt : i.val < Fintype.card (Fin δ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hS1_le : S1.card ≤ cS := by
      by_cases hδ0 : Fintype.card (Fin δ) = 0
      · have hS1_empty : S1 = ∅ := by ext i; simp [S1, hδ0]
        simp [hS1_empty]
      · have hδ_pos : 0 < Fintype.card (Fin δ) := Nat.pos_of_ne_zero hδ0
        let g' : Fin (Fintype.card (Fin d)) → Fin (Fintype.card (Fin δ)) :=
          fun i ↦ if h : i.val < Fintype.card (Fin δ) then ⟨i.val, h⟩ else ⟨0, hδ_pos⟩
        refine Finset.card_le_card_of_injOn g' (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        · obtain ⟨hlt, hle⟩ := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [g', dite_eq_left_of_eq_true (eq_true hlt)]
          have hcast : Fin.castLE (Fintype.card_le_of_embedding f) ⟨i.val, hlt⟩ = i :=
            Fin.ext rfl
          have hinter := hB.eigenvalues₀_submatrix_le f ⟨i.val, hlt⟩
          rw [hcast] at hinter
          exact hinter.trans hle
        · have h1 := (Finset.mem_filter.mp hi₁).2.1
          have h2 := (Finset.mem_filter.mp hi₂).2.1
          simp only [g', dite_eq_left_of_eq_true (eq_true h1),
            dite_eq_left_of_eq_true (eq_true h2), Fin.mk.injEq] at h
          exact Fin.ext h
    have hS2_le : S2.card ≤ d - δ := by
      have hcard : S2.card ≤ (Finset.range (d - δ)).card :=
        Finset.card_le_card_of_injOn (fun i : Fin (Fintype.card (Fin d)) ↦ i.val - δ)
          (fun i hi ↦ Finset.mem_range.mpr (by
            have hge := (Finset.mem_filter.mp hi).2
            have hlt := i.isLt
            simp only [Fintype.card_fin] at hge hlt
            dsimp only; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            simp only [Fintype.card_fin] at h1 h2
            dsimp only at h; omega))
      simpa using hcard
    exact (Finset.card_le_card hunion).trans
      ((Finset.card_union_le S1 S2).trans (Nat.add_le_add hS1_le hS2_le))
  have hcS_le_real : (cS : ℝ) ≤ (cB : ℝ) := Nat.cast_le.mpr hcS_le_cB
  have hcB_le_real : (cB : ℝ) ≤ (cS : ℝ) + ((d - δ : ℕ) : ℝ) := by exact_mod_cast hcB_le_cS
  rw [abs_of_nonneg (sub_nonneg.mpr hcS_le_real)]
  linarith

private lemma abs_card_eigenvalues₀_isometry_sub_le {d δ : ℕ} (hδ : δ ≤ d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (P : Matrix (Fin d) (Fin δ) ℂ) (hP : Pᴴ * P = 1) (t : ℝ) :
    |((Finset.univ.filter fun j : Fin (Fintype.card (Fin d)) ↦ hA.eigenvalues₀ j ≤ t).card : ℝ) -
      ((Finset.univ.filter fun j : Fin (Fintype.card (Fin δ)) ↦
        (isHermitian_conjTranspose_mul_mul P hA).eigenvalues₀ j ≤ t).card : ℝ)| ≤
      ((d - δ : ℕ) : ℝ) := by
  obtain ⟨U, hU⟩ := exists_unitary_extension_of_isometry hδ P hP
  let B : Matrix (Fin d) (Fin d) ℂ :=
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * A * (U : Matrix (Fin d) (Fin d) ℂ)
  have hB : B.IsHermitian := isHermitian_conjTranspose_mul_mul (U : Matrix (Fin d) (Fin d) ℂ) hA
  have hsub_eq : B.submatrix (Fin.castLEEmb hδ) (Fin.castLEEmb hδ) = Pᴴ * A * P := by
    ext j₁ j₂
    simp only [Matrix.submatrix_apply, Fin.castLEEmb_apply, B, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hU k j₂]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hU l j₁]
  have hB_eig : hB.eigenvalues₀ = hA.eigenvalues₀ := by
    apply List.ofFn_injective
    rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
      charpoly_unitary_conj A U]
  have hS_eig :
      (hB.submatrix (Fin.castLEEmb hδ)).eigenvalues₀ =
        (isHermitian_conjTranspose_mul_mul P hA).eigenvalues₀ := by
    congr 1
  rw [← hB_eig, ← hS_eig]
  exact abs_card_eigenvalues₀_submatrix_sub_le hδ hB t

private lemma tendsto_avg_eigenvalues₀_sub_isometry_zero {ι : Type*} {l : Filter ι}
    {d δ : ι → ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hA : ∀ i, (A i).IsHermitian) (hδ : ∀ᶠ i in l, δ i ≤ d i) (hpos : ∀ᶠ i in l, 0 < δ i)
    (P : ∀ i, Matrix (Fin (d i)) (Fin (δ i)) ℂ) (hP : ∀ i, (P i)ᴴ * P i = 1)
    (hratio : Tendsto (fun i ↦ (δ i : ℝ) / (d i : ℝ)) l (𝓝 1))
    (G : ℝ → ℂ) (hGc : Continuous G) (hGs : HasCompactSupport G) :
    Tendsto (fun i ↦
      (d i : ℂ)⁻¹ * ∑ j : Fin (Fintype.card (Fin (d i))), G ((hA i).eigenvalues₀ j) -
      (δ i : ℂ)⁻¹ * ∑ j : Fin (Fintype.card (Fin (δ i))),
        G ((isHermitian_conjTranspose_mul_mul (P i) (hA i)).eigenvalues₀ j))
      l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    norm_avg_sub_avg_le_of_count_diff G hGc hGs (ε := ε / 2) (by linarith)
  have hdiff_zero : Tendsto (fun i ↦ |1 - (δ i : ℝ) / (d i : ℝ)|) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ 1 - (δ i : ℝ) / (d i : ℝ)) l (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hratio
    have h2 := continuous_abs.continuousAt.tendsto.comp h1
    simpa [Function.comp_def, sub_self] using h2
  have hscaled :
      Tendsto (fun i ↦ (C₁ + C₂) * |1 - (δ i : ℝ) / (d i : ℝ)|) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hdiff_zero
  have hev_small : ∀ᶠ i in l, (C₁ + C₂) * |1 - (δ i : ℝ) / (d i : ℝ)| < ε / 2 :=
    hscaled.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hδ, hpos, hev_small] with i hδi hposi hsmall
  have hdi_pos : 0 < d i := lt_of_lt_of_le hposi hδi
  have hdi_card_pos : 0 < Fintype.card (Fin (d i)) := by simpa [Fintype.card_fin] using hdi_pos
  have hδi_card_pos : 0 < Fintype.card (Fin (δ i)) := by simpa [Fintype.card_fin] using hposi
  have hdi_real_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr hdi_pos
  rw [dist_zero_right]
  have hstep := hbound hdi_card_pos hδi_card_pos (hA i).eigenvalues₀
    (isHermitian_conjTranspose_mul_mul (P i) (hA i)).eigenvalues₀
    (Nat.cast_nonneg (d i - δ i))
    (abs_card_eigenvalues₀_isometry_sub_le hδi (hA i) (P i) (hP i))
  simp only [Fintype.card_fin] at hstep
  have hfrac : ((d i - δ i : ℕ) : ℝ) / (d i : ℝ) = |1 - (δ i : ℝ) / (d i : ℝ)| := by
    rw [Nat.cast_sub hδi, sub_div, div_self hdi_real_pos.ne']
    have hle1 : (δ i : ℝ) / (d i : ℝ) ≤ 1 := (div_le_one hdi_real_pos).mpr (Nat.cast_le.mpr hδi)
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
  rw [hfrac] at hstep
  calc ‖(d i : ℂ)⁻¹ * ∑ j : Fin (Fintype.card (Fin (d i))), G ((hA i).eigenvalues₀ j) -
        (δ i : ℂ)⁻¹ * ∑ j : Fin (Fintype.card (Fin (δ i))),
          G ((isHermitian_conjTranspose_mul_mul (P i) (hA i)).eigenvalues₀ j)‖
      ≤ ε / 2 + C₁ * |1 - (δ i : ℝ) / (d i : ℝ)| + C₂ * |1 - (δ i : ℝ) / (d i : ℝ)| := hstep
    _ = ε / 2 + (C₁ + C₂) * |1 - (δ i : ℝ) / (d i : ℝ)| := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Extradimensional theorem (eigenvalue distribution)**: for a Hermitian matrix-sequence `A`
and isometric projections `P i : Matrix (Fin (d i)) (Fin (δ i)) ℂ` with `(P i)ᴴ * P i = 1`,
`δ i ≤ d i`, `0 < δ i`, and `δ i / d i → 1`, the projected sequence `P iᴴ * A i * P i` has the
exact same asymptotic eigenvalue distribution as `A`. -/
theorem hasFunctionalEigenvalueDist_isometry_iff {ι : Type*} {l : Filter ι} {d δ : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hδ : ∀ᶠ i in l, δ i ≤ d i) (hpos : ∀ᶠ i in l, 0 < δ i)
    (P : ∀ i, Matrix (Fin (d i)) (Fin (δ i)) ℂ) (hP : ∀ i, (P i)ᴴ * P i = 1)
    (hratio : Tendsto (fun i ↦ (δ i : ℝ) / (d i : ℝ)) l (𝓝 1))
    (η : (ℂ → ℂ) → ℂ) :
    HasFunctionalEigenvalueDist l d A η ↔
      HasFunctionalEigenvalueDist l δ (fun i ↦ (P i)ᴴ * A i * P i) η := by
  have hdiff (F : ℂ → ℂ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
      Tendsto (fun i ↦
        (d i : ℂ)⁻¹ * ((A i).charpoly.roots.map F).sum -
        (δ i : ℂ)⁻¹ * (((P i)ᴴ * A i * P i).charpoly.roots.map F).sum) l (𝓝 0) := by
    have h0 := tendsto_avg_eigenvalues₀_sub_isometry_zero hA hδ hpos P hP hratio
      (fun t : ℝ ↦ F (t : ℂ)) (hFc.comp Complex.continuous_ofReal)
      (hasCompactSupport_comp_ofReal hFs)
    exact h0.congr fun i ↦ by
      rw [← avg_charpoly_roots_eq_sum_eigenvalues₀ (hA i) F,
        ← avg_charpoly_roots_eq_sum_eigenvalues₀ (isHermitian_conjTranspose_mul_mul (P i) (hA i)) F]
  constructor
  · intro h F hFc hFs
    have hsub := (h F hFc hFs).sub (hdiff F hFc hFs)
    simpa using hsub
  · intro h F hFc hFs
    have hadd := (hdiff F hFc hFs).add (h F hFc hFs)
    simpa using hadd

private lemma hasCompactSupport_comp_abs {F : ℝ → ℂ} (hF : HasCompactSupport F) :
    HasCompactSupport fun t : ℝ ↦ F |t| := by
  obtain ⟨R, -, hR⟩ := exists_radius_of_hasCompactSupport hF
  exact hasCompactSupport_of_vanish_outside_ball fun t ht ↦ hR |t| (by simpa using ht.le)

/-- **Extradimensional theorem (singular-value distribution for Hermitian sequences)**: under the
same isometric projection hypotheses on a Hermitian matrix-sequence `A`, `P iᴴ * A i * P i` has
the exact same asymptotic singular-value distribution as `A`. -/
theorem hasFunctionalSingularValueDist_isometry_iff {ι : Type*} {l : Filter ι} {d δ : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hδ : ∀ᶠ i in l, δ i ≤ d i) (hpos : ∀ᶠ i in l, 0 < δ i)
    (P : ∀ i, Matrix (Fin (d i)) (Fin (δ i)) ℂ) (hP : ∀ i, (P i)ᴴ * P i = 1)
    (hratio : Tendsto (fun i ↦ (δ i : ℝ) / (d i : ℝ)) l (𝓝 1))
    (η : (ℝ → ℂ) → ℂ) :
    HasFunctionalSingularValueDist l d A η ↔
      HasFunctionalSingularValueDist l δ (fun i ↦ (P i)ᴴ * A i * P i) η := by
  have hdiff (F : ℝ → ℂ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
      Tendsto (fun i ↦
        (d i : ℂ)⁻¹ * ∑ j : Fin (d i), F ((A i).toEuclideanLin.singularValues j) -
        (δ i : ℂ)⁻¹ * ∑ j : Fin (δ i), F (((P i)ᴴ * A i * P i).toEuclideanLin.singularValues j))
        l (𝓝 0) := by
    have h0 := tendsto_avg_eigenvalues₀_sub_isometry_zero hA hδ hpos P hP hratio
      (fun t : ℝ ↦ F |t|) (hFc.comp continuous_abs) (hasCompactSupport_comp_abs hFs)
    refine h0.congr fun i ↦ ?_
    have hrew {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
        (n : ℂ)⁻¹ * ∑ j : Fin (Fintype.card (Fin n)), F |hX.eigenvalues₀ j| =
          (n : ℂ)⁻¹ * ∑ j : Fin n, F (X.toEuclideanLin.singularValues j) := by
      rw [MeasureTheory.sum_singularValues_eq_sum_roots_norm hX F,
        avg_charpoly_roots_eq_sum_eigenvalues₀ hX (fun z : ℂ ↦ F ‖z‖)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hrew (hA i), hrew (isHermitian_conjTranspose_mul_mul (P i) (hA i))]
  constructor
  · intro h F hFc hFs
    simpa using (h F hFc hFs).sub (hdiff F hFc hFs)
  · intro h F hFc hFs
    simpa using (hdiff F hFc hFs).add (h F hFc hFs)

/-- **Extradimensional theorem (matrix-symbol eigenvalue distribution)**: for a Hermitian
matrix-sequence `A` and isometric projections `P i` with `δ i / d i → 1`, `A` and `P iᴴ * A i * P i`
share the exact same matrix-symbol eigenvalue distribution `(D, f)`. -/
theorem hasMatrixSymbolEigenvalueDist_isometry_iff {ι : Type*} {l : Filter ι} {d δ : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hδ : ∀ᶠ i in l, δ i ≤ d i) (hpos : ∀ᶠ i in l, 0 < δ i)
    (P : ∀ i, Matrix (Fin (d i)) (Fin (δ i)) ℂ) (hP : ∀ i, (P i)ᴴ * P i = 1)
    (hratio : Tendsto (fun i ↦ (δ i : ℝ) / (d i : ℝ)) l (𝓝 1))
    {k r : ℕ} (D : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    HasMatrixSymbolEigenvalueDist l d A D f ↔
      HasMatrixSymbolEigenvalueDist l δ (fun i ↦ (P i)ᴴ * A i * P i) D f :=
  hasFunctionalEigenvalueDist_isometry_iff hA hδ hpos P hP hratio
    (MeasureTheory.matrixSymbolEigenvalueFunctional D f)

/-- **Extradimensional theorem (matrix-symbol singular-value distribution)**: for a Hermitian
matrix-sequence `A` and isometric projections `P i` with `δ i / d i → 1`, `A` and `P iᴴ * A i * P i`
share the exact same matrix-symbol singular-value distribution `(D, f)`. -/
theorem hasMatrixSymbolSingularValueDist_isometry_iff {ι : Type*} {l : Filter ι} {d δ : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hδ : ∀ᶠ i in l, δ i ≤ d i) (hpos : ∀ᶠ i in l, 0 < δ i)
    (P : ∀ i, Matrix (Fin (d i)) (Fin (δ i)) ℂ) (hP : ∀ i, (P i)ᴴ * P i = 1)
    (hratio : Tendsto (fun i ↦ (δ i : ℝ) / (d i : ℝ)) l (𝓝 1))
    {k r : ℕ} (D : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    HasMatrixSymbolSingularValueDist l d A D f ↔
      HasMatrixSymbolSingularValueDist l δ (fun i ↦ (P i)ᴴ * A i * P i) D f :=
  hasFunctionalSingularValueDist_isometry_iff hA hδ hpos P hP hratio
    (MeasureTheory.matrixSymbolSingularValueFunctional D f)

private lemma submatrix_eq_isometry_conj {d δ : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (e : Fin δ ↪ Fin d) :
    let P : Matrix (Fin d) (Fin δ) ℂ := Matrix.of fun a b ↦ if a = e b then (1 : ℂ) else 0
    Pᴴ * P = 1 ∧ Pᴴ * A * P = A.submatrix e e := by
  intro P
  constructor
  · ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, P, Matrix.one_apply]
    rw [Finset.sum_eq_single (e b₁)]
    · simp [e.injective.eq_iff]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ (e b₁)) h
  · ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, P,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e b₂)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e b₁)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ (e b₁)) h
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ (e b₂)) h

/-- **Extradimensional theorem (principal submatrices, eigenvalues)**: for a Hermitian
matrix-sequence `A` and index embeddings `e i : Fin (δ i) ↪ Fin (d i)` with `0 < δ i` eventually
and `δ i / d i → 1`, the principal submatrix sequence `(A i).submatrix (e i) (e i)` has the same
matrix-symbol eigenvalue distribution as `A`. -/
theorem hasMatrixSymbolEigenvalueDist_submatrix_iff {ι : Type*} {l : Filter ι} {d δ : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (e : ∀ i, Fin (δ i) ↪ Fin (d i)) (hpos : ∀ᶠ i in l, 0 < δ i)
    (hratio : Tendsto (fun i ↦ (δ i : ℝ) / (d i : ℝ)) l (𝓝 1))
    {k r : ℕ} (D : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    HasMatrixSymbolEigenvalueDist l d A D f ↔
      HasMatrixSymbolEigenvalueDist l δ (fun i ↦ (A i).submatrix (e i) (e i)) D f := by
  let P : ∀ i, Matrix (Fin (d i)) (Fin (δ i)) ℂ :=
    fun i ↦ Matrix.of fun a b ↦ if a = e i b then (1 : ℂ) else 0
  have hP : ∀ i, (P i)ᴴ * P i = 1 := fun i ↦ (submatrix_eq_isometry_conj (A i) (e i)).1
  have hPAP : ∀ i, (P i)ᴴ * A i * P i = (A i).submatrix (e i) (e i) :=
    fun i ↦ (submatrix_eq_isometry_conj (A i) (e i)).2
  have hδ : ∀ᶠ i in l, δ i ≤ d i :=
    Filter.Eventually.of_forall fun i ↦ by simpa using Fintype.card_le_of_embedding (e i)
  have hiff := hasMatrixSymbolEigenvalueDist_isometry_iff hA hδ hpos P hP hratio D f
  simpa only [hPAP] using hiff

/-- **Extradimensional theorem (principal submatrices, singular values)**: for a Hermitian
matrix-sequence `A` and index embeddings `e i : Fin (δ i) ↪ Fin (d i)` with `0 < δ i` eventually
and `δ i / d i → 1`, the principal submatrix sequence `(A i).submatrix (e i) (e i)` has the same
matrix-symbol singular-value distribution as `A`. -/
theorem hasMatrixSymbolSingularValueDist_submatrix_iff {ι : Type*} {l : Filter ι} {d δ : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (e : ∀ i, Fin (δ i) ↪ Fin (d i)) (hpos : ∀ᶠ i in l, 0 < δ i)
    (hratio : Tendsto (fun i ↦ (δ i : ℝ) / (d i : ℝ)) l (𝓝 1))
    {k r : ℕ} (D : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    HasMatrixSymbolSingularValueDist l d A D f ↔
      HasMatrixSymbolSingularValueDist l δ (fun i ↦ (A i).submatrix (e i) (e i)) D f := by
  let P : ∀ i, Matrix (Fin (d i)) (Fin (δ i)) ℂ :=
    fun i ↦ Matrix.of fun a b ↦ if a = e i b then (1 : ℂ) else 0
  have hP : ∀ i, (P i)ᴴ * P i = 1 := fun i ↦ (submatrix_eq_isometry_conj (A i) (e i)).1
  have hPAP : ∀ i, (P i)ᴴ * A i * P i = (A i).submatrix (e i) (e i) :=
    fun i ↦ (submatrix_eq_isometry_conj (A i) (e i)).2
  have hδ : ∀ᶠ i in l, δ i ≤ d i :=
    Filter.Eventually.of_forall fun i ↦ by simpa using Fintype.card_le_of_embedding (e i)
  have hiff := hasMatrixSymbolSingularValueDist_isometry_iff hA hδ hpos P hP hratio D f
  simpa only [hPAP] using hiff

end Extradimensional

end Matrix
