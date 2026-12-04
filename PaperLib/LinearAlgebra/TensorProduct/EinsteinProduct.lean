module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Einstein Tensors, Column-Tensor Embeddings, Spectral Properties, and Unitarity

This module develops the algebraic, spectral, and rank theory of arbitrary order-`(M + N)` Einstein
tensors
`PaperLib.Matrix.EinsteinArray I K R`
(`Matrix ((j : Fin M) → Fin (I j)) ((k : Fin N) → Fin (K k)) R`) and order-`N` tensor vectors
`PaperLib.Matrix.EinsteinVec N I R := ((j : Fin N) → Fin (I j)) → R`:

* **Column-tensor embeddings**: canonical equivalence `PaperLib.Matrix.vecToColTensor` and inverse
  `PaperLib.Matrix.colTensorToVec`, together with their `R`-linear versions
  `PaperLib.Matrix.vecToColTensorLinearEquiv` and `PaperLib.Matrix.colTensorToVecLinearEquiv`, and
  compatibility with matrix-vector multiplication and sesquilinear inner products.
* **Einstein product and even-order diagonal tensors**: entrywise Einstein contraction (`*`),
  Hermitian tensor characterization (`PaperLib.Matrix.EinsteinArray.isHermitian_iff_entry`), and
  rectangular/square even-order diagonal tensors (`PaperLib.Matrix.EinsteinArray.IsDiagonal`)
  closed under arithmetic, transposition, conjugate transposition, and Einstein multiplication.
* **Eigenpairs, rank, nonsingularity, unitarity, and positivity**:
  `PaperLib.Matrix.EinsteinArray.IsEigenpair`, `PaperLib.Matrix.EinsteinArray.IsEigenvalue`
  (including similarity invariance and determinant characterization),
  `PaperLib.Matrix.EinsteinArray.IsNonsingular` (including `rank (Aᴴ * A) = rank A`, nonzero
  eigenvalue count over `[RCLike 𝕜]`, and square determinant/unit/zero-eigenvalue equivalences),
  `PaperLib.Matrix.EinsteinArray.IsUnitary` (`Uᴴ * U = 1`, group closure, inverse equals conjugate
  transpose, and `Matrix.unitaryGroup` membership), and
  `PaperLib.Matrix.EinsteinArray.posDef_iff_entry`.
* **Concrete `2 × 2 × 2 × 2` witnesses**: explicit non-identity, non-diagonal unitary tensor
  `PaperLib.Matrix.EinsteinArray.witnessUnitary2x2x2x2` and non-commutativity of the Einstein
  product `PaperLib.Matrix.EinsteinArray.exists_noncomm_2x2x2x2` over
  `PaperLib.Matrix.EinsteinArray.shape2x2`.

## Main declarations

* `PaperLib.Matrix.EinsteinArray`, `PaperLib.Matrix.EinsteinVec`,
  `PaperLib.Matrix.vecToColTensor`, `PaperLib.Matrix.colTensorToVec`,
  `PaperLib.Matrix.vecToColTensorLinearEquiv`, `PaperLib.Matrix.colTensorToVecLinearEquiv`.
* `PaperLib.Matrix.EinsteinArray.einsteinMul_apply`,
  `PaperLib.Matrix.EinsteinArray.isHermitian_iff_entry`,
  `PaperLib.Matrix.EinsteinArray.IsDiagonal`,
  `PaperLib.Matrix.EinsteinArray.isDiagonal_sq_iff_isDiag`,
  `PaperLib.Matrix.EinsteinArray.IsDiagonal.mul`.
* `PaperLib.Matrix.EinsteinArray.IsEigenpair`, `PaperLib.Matrix.EinsteinArray.IsEigenvalue`,
  `PaperLib.Matrix.EinsteinArray.isEigenvalue_conj_inv_mul_self_of_isUnit`,
  `PaperLib.Matrix.EinsteinArray.isEigenvalue_iff_det_sub_smul_eq_zero`.
* `PaperLib.Matrix.EinsteinArray.IsNonsingular`,
  `PaperLib.Matrix.EinsteinArray.rank_conjTranspose_mul_self`,
  `PaperLib.Matrix.EinsteinArray.rank_self_mul_conjTranspose`,
  `PaperLib.Matrix.EinsteinArray.rank_eq_card_nonzero_eigenvalues_conjTranspose_mul_self`,
  `PaperLib.Matrix.EinsteinArray.isNonsingular_sq_iff_det_ne_zero`.
* `PaperLib.Matrix.EinsteinArray.IsUnitary`,
  `PaperLib.Matrix.EinsteinArray.isUnitary_iff_inv_eq_conjTranspose`,
  `PaperLib.Matrix.EinsteinArray.posDef_iff_entry`.
* `PaperLib.Matrix.EinsteinArray.shape2x2`,
  `PaperLib.Matrix.EinsteinArray.witnessUnitary2x2x2x2`,
  `PaperLib.Matrix.EinsteinArray.exists_noncomm_2x2x2x2`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-- An order-`(M + N)` Einstein tensor with row modes `I : Fin M → ℕ`, column modes
`K : Fin N → ℕ`, and entries in `R`, represented as a matrix over dependent multi-indices. -/
abbrev EinsteinArray {M N : ℕ} (I : Fin M → ℕ) (K : Fin N → ℕ) (R : Type*) : Type _ :=
  Matrix ((j : Fin M) → Fin (I j)) ((k : Fin N) → Fin (K k)) R

/-- An order-`N` Einstein vector (one-way multi-index array) with mode dimensions `I : Fin N → ℕ`
and entries in `R`. -/
abbrev EinsteinVec (N : ℕ) (I : Fin N → ℕ) (R : Type*) : Type _ :=
  ((j : Fin N) → Fin (I j)) → R

section ColTensorEquiv

/-- Canonical equivalence embedding an order-`N` `EinsteinVec N I R` as a column tensor
`EinsteinArray I (fun _ : Fin 1 ↦ 1) R` with a single trivial column mode of dimension `1`. -/
def vecToColTensor {N : ℕ} {I : Fin N → ℕ} {R : Type*} :
    EinsteinVec N I R ≃ EinsteinArray I (fun _ : Fin 1 ↦ 1) R where
  toFun x i _ := x i
  invFun X i := X i (fun _ ↦ 0)
  left_inv _ := rfl
  right_inv X := funext fun i ↦ funext fun k ↦ by
    rw [Subsingleton.elim k (fun _ ↦ 0)]

/-- Canonical equivalence extracting an order-`N` `EinsteinVec N I R` from a column tensor
`EinsteinArray I (fun _ : Fin 1 ↦ 1) R`. -/
def colTensorToVec {N : ℕ} {I : Fin N → ℕ} {R : Type*} :
    EinsteinArray I (fun _ : Fin 1 ↦ 1) R ≃ EinsteinVec N I R :=
  vecToColTensor.symm

/-- Definitional unfolding of `PaperLib.Matrix.vecToColTensor`. -/
theorem vecToColTensor_def {N : ℕ} {I : Fin N → ℕ} {R : Type*} :
    (vecToColTensor : EinsteinVec N I R ≃ EinsteinArray I (fun _ : Fin 1 ↦ 1) R) =
      { toFun := fun x i _ ↦ x i
        invFun := fun X i ↦ X i (fun _ ↦ 0)
        left_inv := fun _ ↦ rfl
        right_inv := fun X ↦ funext fun i ↦ funext fun k ↦ by
          rw [Subsingleton.elim k (fun _ ↦ 0)] } := by
  rfl

/-- Definitional unfolding of `PaperLib.Matrix.colTensorToVec`. -/
theorem colTensorToVec_def {N : ℕ} {I : Fin N → ℕ} {R : Type*} :
    (colTensorToVec : EinsteinArray I (fun _ : Fin 1 ↦ 1) R ≃ EinsteinVec N I R) =
      vecToColTensor.symm := by
  rfl

@[simp, grind =]
theorem vecToColTensor_apply {N : ℕ} {I : Fin N → ℕ} {R : Type*}
    (x : EinsteinVec N I R) (i : (j : Fin N) → Fin (I j)) (k : (j : Fin 1) → Fin 1) :
    vecToColTensor x i k = x i := by
  rfl

@[simp, grind =]
theorem colTensorToVec_apply {N : ℕ} {I : Fin N → ℕ} {R : Type*}
    (X : EinsteinArray I (fun _ : Fin 1 ↦ 1) R) (i : (j : Fin N) → Fin (I j)) :
    colTensorToVec X i = X i (fun _ ↦ 0) := by
  rfl

@[simp]
theorem vecToColTensor_symm_eq {N : ℕ} {I : Fin N → ℕ} {R : Type*} :
    (vecToColTensor (N := N) (I := I) (R := R)).symm = colTensorToVec := by
  rfl

@[simp]
theorem colTensorToVec_symm_eq {N : ℕ} {I : Fin N → ℕ} {R : Type*} :
    (colTensorToVec (N := N) (I := I) (R := R)).symm = vecToColTensor := by
  rfl

@[simp]
theorem colTensorToVec_vecToColTensor {N : ℕ} {I : Fin N → ℕ} {R : Type*}
    (x : EinsteinVec N I R) : colTensorToVec (vecToColTensor x) = x := by
  rfl

@[simp]
theorem vecToColTensor_colTensorToVec {N : ℕ} {I : Fin N → ℕ} {R : Type*}
    (X : EinsteinArray I (fun _ : Fin 1 ↦ 1) R) : vecToColTensor (colTensorToVec X) = X :=
  vecToColTensor.apply_symm_apply X

/-- `R`-linear equivalence version of `PaperLib.Matrix.vecToColTensor`. -/
def vecToColTensorLinearEquiv (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    EinsteinVec N I R ≃ₗ[R] EinsteinArray I (fun _ : Fin 1 ↦ 1) R where
  __ := vecToColTensor
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `R`-linear equivalence version of `PaperLib.Matrix.colTensorToVec`. -/
def colTensorToVecLinearEquiv (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    EinsteinArray I (fun _ : Fin 1 ↦ 1) R ≃ₗ[R] EinsteinVec N I R :=
  (vecToColTensorLinearEquiv R I).symm

@[simp, grind =]
theorem coe_vecToColTensorLinearEquiv (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    ⇑(vecToColTensorLinearEquiv R I) = vecToColTensor := by
  rfl

@[simp, grind =]
theorem coe_colTensorToVecLinearEquiv (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    ⇑(colTensorToVecLinearEquiv R I) = colTensorToVec := by
  rfl

@[simp]
theorem vecToColTensorLinearEquiv_symm_eq (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    (vecToColTensorLinearEquiv R I).symm = colTensorToVecLinearEquiv R I := by
  rfl

@[simp]
theorem colTensorToVecLinearEquiv_symm_eq (R : Type*) [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    (colTensorToVecLinearEquiv R I).symm = vecToColTensorLinearEquiv R I := by
  rfl

/-- Einstein multiplication of an `EinsteinArray I K R` by `vecToColTensor x` agrees with
`Matrix.mulVec A x`. -/
theorem vecToColTensor_mulVec {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {R : Type*}
    [Semiring R] (A : EinsteinArray I K R) (x : EinsteinVec N K R) :
    vecToColTensor (A *ᵥ x) = A * vecToColTensor x := by
  ext i _
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]

/-- Extracting the vector from `A * X` agrees with `Matrix.mulVec A (colTensorToVec X)`. -/
theorem colTensorToVec_mul {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {R : Type*}
    [Semiring R] (A : EinsteinArray I K R) (X : EinsteinArray K (fun _ : Fin 1 ↦ 1) R) :
    colTensorToVec (A * X) = A *ᵥ colTensorToVec X := by
  ext i
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]

/-- The sesquilinear inner product `(vecToColTensor y)ᴴ * vecToColTensor x` has unique entry
`star y ⬝ᵥ x`. -/
theorem conjTranspose_vecToColTensor_mul {N : ℕ} {I : Fin N → ℕ} {R : Type*}
    [Semiring R] [StarRing R] (x y : EinsteinVec N I R) :
    ((vecToColTensor y)ᴴ * vecToColTensor x) (fun _ ↦ 0) (fun _ ↦ 0) = star y ⬝ᵥ x := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]

end ColTensorEquiv

namespace EinsteinArray

open scoped ComplexOrder

/-! ### 1. Basic Einstein Tensor Operations and Even-Order Diagonal Tensors -/

section BasicOps

/-- Entrywise expansion of the Einstein product `A * B`. -/
theorem einsteinMul_apply {M N L : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {J : Fin L → ℕ}
    {R : Type*} [Semiring R] (A : EinsteinArray I K R) (B : EinsteinArray K J R)
    (i : (m : Fin M) → Fin (I m)) (j : (l : Fin L) → Fin (J l)) :
    (A * B) i j = ∑ k : (n : Fin N) → Fin (K n), A i k * B k j :=
  Matrix.mul_apply

/-- Entrywise characterization of Hermitian square Einstein tensors. -/
theorem isHermitian_iff_entry {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Semiring R] [StarRing R]
    (A : EinsteinArray I I R) :
    A.IsHermitian ↔ ∀ i j : (n : Fin N) → Fin (I n), star (A j i) = A i j := by
  rw [Matrix.IsHermitian, ← Matrix.ext_iff]
  rfl

/-- An even-order Einstein tensor `D : EinsteinArray I K R` (where `I, K : Fin N → ℕ`) is
diagonal if `D i k = 0` whenever `(i 0, ..., i (N-1)) ≠ (k 0, ..., k (N-1))`. -/
def IsDiagonal {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [Zero R]
    (D : EinsteinArray I K R) : Prop :=
  ∀ (i : (m : Fin N) → Fin (I m)) (k : (m : Fin N) → Fin (K m)),
    (∃ m : Fin N, (i m : ℕ) ≠ (k m : ℕ)) → D i k = 0

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.IsDiagonal`. -/
theorem isDiagonal_def {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [Zero R]
    (D : EinsteinArray I K R) :
    D.IsDiagonal =
      (∀ (i : (m : Fin N) → Fin (I m)) (k : (m : Fin N) → Fin (K m)),
        (∃ m : Fin N, (i m : ℕ) ≠ (k m : ℕ)) → D i k = 0) := by
  rfl

@[grind =]
theorem isDiagonal_iff {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [Zero R]
    (D : EinsteinArray I K R) :
    D.IsDiagonal ↔
      ∀ (i : (m : Fin N) → Fin (I m)) (k : (m : Fin N) → Fin (K m)),
        (∃ m : Fin N, (i m : ℕ) ≠ (k m : ℕ)) → D i k = 0 := by
  rfl

/-- For square even-order tensors (`K = I`), `PaperLib.Matrix.EinsteinArray.IsDiagonal` coincides
with `Matrix.IsDiag`. -/
theorem isDiagonal_sq_iff_isDiag {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Zero R]
    (D : EinsteinArray I I R) : D.IsDiagonal ↔ Matrix.IsDiag D := by
  refine ⟨fun h i j hij ↦ h i j ?_, fun h i j ⟨m, hm⟩ ↦ h ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hij (funext fun m ↦ Fin.ext (hcon m))
  · exact fun hij ↦ hm (congrArg Fin.val (congrFun hij m))

@[simp]
theorem isDiagonal_zero {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [Zero R] :
    (0 : EinsteinArray I K R).IsDiagonal := fun _ _ _ ↦ rfl

@[simp]
theorem isDiagonal_one {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Zero R] [One R] :
    (1 : EinsteinArray I I R).IsDiagonal :=
  (isDiagonal_sq_iff_isDiag (1 : EinsteinArray I I R)).mpr Matrix.isDiag_one

/-- Sum of two even-order diagonal Einstein tensors is diagonal. -/
theorem IsDiagonal.add {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [AddZeroClass R]
    {D₁ D₂ : EinsteinArray I K R} (h₁ : D₁.IsDiagonal) (h₂ : D₂.IsDiagonal) :
    (D₁ + D₂).IsDiagonal := fun i k hik ↦ by
  simp [h₁ i k hik, h₂ i k hik]

/-- Difference of two even-order diagonal Einstein tensors is diagonal. -/
theorem IsDiagonal.sub {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [SubtractionMonoid R]
    {D₁ D₂ : EinsteinArray I K R} (h₁ : D₁.IsDiagonal) (h₂ : D₂.IsDiagonal) :
    (D₁ - D₂).IsDiagonal := fun i k hik ↦ by
  simp [h₁ i k hik, h₂ i k hik]

/-- Negation of an even-order diagonal Einstein tensor is diagonal. -/
theorem IsDiagonal.neg {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [SubtractionMonoid R]
    {D : EinsteinArray I K R} (hD : D.IsDiagonal) : (-D).IsDiagonal := fun i k hik ↦ by
  simp [hD i k hik]

/-- Scalar multiple of an even-order diagonal Einstein tensor is diagonal. -/
theorem IsDiagonal.smul {N : ℕ} {I K : Fin N → ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) {D : EinsteinArray I K R} (hD : D.IsDiagonal) : (c • D).IsDiagonal :=
  fun i k hik ↦ by simp [hD i k hik]

/-- Transpose of an even-order diagonal Einstein tensor is diagonal. -/
theorem IsDiagonal.transpose {N : ℕ} {I K : Fin N → ℕ} {R : Type*} [Zero R]
    {D : EinsteinArray I K R} (hD : D.IsDiagonal) : IsDiagonal Dᵀ :=
  fun k i ⟨m, hm⟩ ↦ hD i k ⟨m, hm.symm⟩

/-- Conjugate transpose of an even-order diagonal Einstein tensor is diagonal. -/
theorem IsDiagonal.conjTranspose {N : ℕ} {I K : Fin N → ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [StarRing R] {D : EinsteinArray I K R} (hD : D.IsDiagonal) :
    IsDiagonal Dᴴ := fun k i ⟨m, hm⟩ ↦ by
  simp [Matrix.conjTranspose_apply, hD i k ⟨m, hm.symm⟩]

/-- The Einstein product of two (possibly rectangular) even-order diagonal tensors is diagonal. -/
theorem IsDiagonal.mul {N : ℕ} {I J K : Fin N → ℕ} {R : Type*} [Semiring R]
    {D₁ : EinsteinArray I J R} {D₂ : EinsteinArray J K R}
    (h₁ : D₁.IsDiagonal) (h₂ : D₂.IsDiagonal) : IsDiagonal (D₁ * D₂) := by
  intro i k ⟨m, hm⟩
  rw [einsteinMul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : (i m : ℕ) = (j m : ℕ)
  · have hjk : (j m : ℕ) ≠ (k m : ℕ) := hij ▸ hm
    rw [h₂ j k ⟨m, hjk⟩, mul_zero]
  · rw [h₁ i j ⟨m, hij⟩, zero_mul]

end BasicOps

/-! ### 2. Eigenpairs, Determinant, Rank, Nonsingularity, Unitarity, and Positivity -/

section SpectralAndRank

/-- An eigenpair `(μ, x)` of a square matrix / square Einstein tensor `A`: `x ≠ 0` and
`A *ᵥ x = μ • x`. -/
def IsEigenpair {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix m m R) (μ : R) (x : m → R) : Prop :=
  x ≠ 0 ∧ A *ᵥ x = μ • x

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.IsEigenpair`. -/
theorem isEigenpair_def {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix m m R) (μ : R) (x : m → R) :
    IsEigenpair A μ x = (x ≠ 0 ∧ A *ᵥ x = μ • x) := by
  rfl

@[grind =]
theorem isEigenpair_iff {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix m m R) (μ : R) (x : m → R) :
    IsEigenpair A μ x ↔ x ≠ 0 ∧ A *ᵥ x = μ • x := by
  rfl

/-- `μ` is an eigenvalue of `A` if there exists a nonzero eigentensor `x` with `A *ᵥ x = μ • x`. -/
def IsEigenvalue {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix m m R) (μ : R) : Prop :=
  ∃ x : m → R, IsEigenpair A μ x

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.IsEigenvalue`. -/
theorem isEigenvalue_def {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix m m R) (μ : R) :
    IsEigenvalue A μ = ∃ x : m → R, IsEigenpair A μ x := by
  rfl

@[grind =]
theorem isEigenvalue_iff {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix m m R) (μ : R) :
    IsEigenvalue A μ ↔ ∃ x : m → R, x ≠ 0 ∧ A *ᵥ x = μ • x := by
  rfl

/-- Column-tensor formulation of `IsEigenpair`: `A * vecToColTensor x = μ • vecToColTensor x`. -/
theorem isEigenpair_colTensor_iff {N : ℕ} {I : Fin N → ℕ} {R : Type*} [CommRing R]
    (A : EinsteinArray I I R) (μ : R) (x : EinsteinVec N I R) :
    IsEigenpair A μ x ↔ x ≠ 0 ∧ A * vecToColTensor x = μ • vecToColTensor x := by
  refine and_congr_right fun _ ↦ ?_
  rw [← vecToColTensor_mulVec, ← coe_vecToColTensorLinearEquiv R I, ← map_smul,
    coe_vecToColTensorLinearEquiv]
  exact vecToColTensor.apply_eq_iff_eq.symm

/-- Similarity transformations `T⁻¹ * A * T` preserve eigenvalues when `IsUnit T`. -/
theorem isEigenvalue_conj_inv_mul_self_of_isUnit {N : ℕ} {I : Fin N → ℕ} {R : Type*}
    [CommRing R] {A T : EinsteinArray I I R} (hT : IsUnit T) (μ : R) :
    IsEigenvalue (T⁻¹ * A * T) μ ↔ IsEigenvalue A μ := by
  obtain ⟨u, rfl⟩ := hT
  have hu : (u : EinsteinArray I I R)⁻¹ = (↑u⁻¹ : EinsteinArray I I R) :=
    (Matrix.coe_units_inv u).symm
  have hmul_inv : (u : EinsteinArray I I R) * (↑u⁻¹ : EinsteinArray I I R) = 1 :=
    Units.mul_inv u
  have hinv_mul : (↑u⁻¹ : EinsteinArray I I R) * (u : EinsteinArray I I R) = 1 :=
    Units.inv_mul u
  rw [hu]
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨(u : EinsteinArray I I R) *ᵥ x, fun hux ↦ hx0 ?_, ?_⟩
    · calc x = (1 : EinsteinArray I I R) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((↑u⁻¹ : EinsteinArray I I R) * (u : EinsteinArray I I R)) *ᵥ x := by rw [hinv_mul]
        _ = (↑u⁻¹ : EinsteinArray I I R) *ᵥ ((u : EinsteinArray I I R) *ᵥ x) :=
            (Matrix.mulVec_mulVec x _ _).symm
        _ = 0 := by rw [hux, Matrix.mulVec_zero]
    · calc A *ᵥ ((u : EinsteinArray I I R) *ᵥ x)
          = (1 : EinsteinArray I I R) *ᵥ (A *ᵥ ((u : EinsteinArray I I R) *ᵥ x)) :=
            (Matrix.one_mulVec _).symm
        _ = ((u : EinsteinArray I I R) * (↑u⁻¹ : EinsteinArray I I R)) *ᵥ
              (A *ᵥ ((u : EinsteinArray I I R) *ᵥ x)) := by rw [hmul_inv]
        _ = (u : EinsteinArray I I R) *ᵥ
              (((↑u⁻¹ : EinsteinArray I I R) * A * (u : EinsteinArray I I R)) *ᵥ x) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (u : EinsteinArray I I R) *ᵥ (μ • x) := by rw [hx]
        _ = μ • ((u : EinsteinArray I I R) *ᵥ x) := Matrix.mulVec_smul _ _ _
  · rintro ⟨x, hx0, hx⟩
    refine ⟨(↑u⁻¹ : EinsteinArray I I R) *ᵥ x, fun hux ↦ hx0 ?_, ?_⟩
    · calc x = (1 : EinsteinArray I I R) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((u : EinsteinArray I I R) * (↑u⁻¹ : EinsteinArray I I R)) *ᵥ x := by rw [hmul_inv]
        _ = (u : EinsteinArray I I R) *ᵥ ((↑u⁻¹ : EinsteinArray I I R) *ᵥ x) :=
            (Matrix.mulVec_mulVec x _ _).symm
        _ = 0 := by rw [hux, Matrix.mulVec_zero]
    · calc ((↑u⁻¹ : EinsteinArray I I R) * A * (u : EinsteinArray I I R)) *ᵥ
            ((↑u⁻¹ : EinsteinArray I I R) *ᵥ x)
          = ((↑u⁻¹ : EinsteinArray I I R) * A) *ᵥ
              ((u : EinsteinArray I I R) *ᵥ ((↑u⁻¹ : EinsteinArray I I R) *ᵥ x)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = ((↑u⁻¹ : EinsteinArray I I R) * A) *ᵥ x := by
            rw [Matrix.mulVec_mulVec x (u : EinsteinArray I I R)
              (↑u⁻¹ : EinsteinArray I I R), hmul_inv, Matrix.one_mulVec]
        _ = (↑u⁻¹ : EinsteinArray I I R) *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = μ • ((↑u⁻¹ : EinsteinArray I I R) *ᵥ x) := by rw [hx, Matrix.mulVec_smul]

/-- Characterization of eigenvalues via `(A - μ • 1).det = 0` over a field. -/
theorem isEigenvalue_iff_det_sub_smul_eq_zero {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Field R]
    (A : EinsteinArray I I R) (μ : R) :
    IsEigenvalue A μ ↔ (A - μ • (1 : EinsteinArray I I R)).det = 0 := by
  rw [isEigenvalue_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- An Einstein tensor `A : EinsteinArray I K R` over a field is nonsingular if its rank equals
`min (∏ j, I j) (∏ k, K k)`. -/
def IsNonsingular {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {R : Type*} [Field R]
    (A : EinsteinArray I K R) : Prop :=
  A.rank = min (∏ j, I j) (∏ k, K k)

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.IsNonsingular`. -/
theorem isNonsingular_def {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {R : Type*} [Field R]
    (A : EinsteinArray I K R) :
    A.IsNonsingular = (A.rank = min (∏ j, I j) (∏ k, K k)) := by
  rfl

@[simp, grind =]
theorem isNonsingular_iff {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {R : Type*} [Field R]
    (A : EinsteinArray I K R) :
    A.IsNonsingular ↔ A.rank = min (∏ j, I j) (∏ k, K k) := by
  rfl

/-- Over an `RCLike` field `𝕜` (such as `ℝ` or `ℂ`), `(Aᴴ * A).rank = A.rank` for every
Einstein tensor `A`. -/
theorem rank_conjTranspose_mul_self {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (A : EinsteinArray I K 𝕜) :
    (Aᴴ * A).rank = A.rank :=
  Matrix.rank_conjTranspose_mul_self A

/-- Over an `RCLike` field `𝕜`, `(A * Aᴴ).rank = A.rank` for every Einstein tensor `A`. -/
theorem rank_self_mul_conjTranspose {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (A : EinsteinArray I K 𝕜) :
    (A * Aᴴ).rank = A.rank :=
  Matrix.rank_self_mul_conjTranspose A

/-- Over an `RCLike` field `𝕜`, `A.rank` equals the number of nonzero eigenvalues of `Aᴴ * A`. -/
theorem rank_eq_card_nonzero_eigenvalues_conjTranspose_mul_self {M N : ℕ}
    {I : Fin M → ℕ} {K : Fin N → ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : EinsteinArray I K 𝕜) :
    A.rank =
      Fintype.card {k // (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k ≠ 0} :=
  (rank_conjTranspose_mul_self A).symm.trans
    (Matrix.isHermitian_conjTranspose_mul_self A).rank_eq_card_non_zero_eigs

/-- Over an `RCLike` field `𝕜`, `A.IsNonsingular ↔ (Aᴴ * A).rank = min (∏ j, I j) (∏ k, K k)`. -/
theorem isNonsingular_iff_conjTranspose_mul_self {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ}
    {𝕜 : Type*} [RCLike 𝕜] (A : EinsteinArray I K 𝕜) :
    A.IsNonsingular ↔ (Aᴴ * A).rank = min (∏ j, I j) (∏ k, K k) := by
  rw [isNonsingular_iff, rank_conjTranspose_mul_self]

/-- For a square Einstein tensor `A : EinsteinArray I I R` over a field, `A.IsNonsingular` is
equivalent to `A.det ≠ 0`. -/
theorem isNonsingular_sq_iff_det_ne_zero {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Field R]
    (A : EinsteinArray I I R) : A.IsNonsingular ↔ A.det ≠ 0 := by
  have hcard : Fintype.card ((j : Fin N) → Fin (I j)) = ∏ j, I j := by
    simp only [Fintype.card_pi, Fintype.card_fin]
  rw [isNonsingular_iff, min_self, ← hcard]
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.rank_of_det_ne_zero h⟩
  by_contra hdet
  obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hker : 0 < Module.finrank R (LinearMap.ker A.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨x, LinearMap.mem_ker.mpr hAx⟩, by simpa using hx0⟩
  have hrank_add := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [← Matrix.rank, h, Module.finrank_pi] at hrank_add
  omega

/-- For a square Einstein tensor over a field, `A.IsNonsingular ↔ IsUnit A`. -/
theorem isNonsingular_sq_iff_isUnit {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Field R]
    (A : EinsteinArray I I R) : A.IsNonsingular ↔ IsUnit A := by
  rw [isNonsingular_sq_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- For a square Einstein tensor over a field, `A.IsNonsingular` holds iff `0` is not an
eigenvalue of `A`. -/
theorem isNonsingular_sq_iff_not_isEigenvalue_zero {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Field R]
    (A : EinsteinArray I I R) : A.IsNonsingular ↔ ¬ IsEigenvalue A 0 := by
  rw [isNonsingular_sq_iff_det_ne_zero, isEigenvalue_iff_det_sub_smul_eq_zero, zero_smul, sub_zero]

/-- A square matrix / square Einstein tensor `U` is unitary if `Uᴴ * U = 1`. -/
def IsUnitary {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [StarRing R]
    (U : Matrix m m R) : Prop :=
  Uᴴ * U = 1

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.IsUnitary`. -/
theorem isUnitary_def {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [StarRing R]
    (U : Matrix m m R) : IsUnitary U = (Uᴴ * U = 1) := by
  rfl

@[grind =]
theorem isUnitary_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [StarRing R]
    (U : Matrix m m R) : IsUnitary U ↔ Uᴴ * U = 1 := by
  rfl

@[simp]
theorem isUnitary_one {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [StarRing R] :
    IsUnitary (1 : Matrix m m R) := by
  rw [isUnitary_iff, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Left-unitarity identity `Uᴴ * U = 1` for a unitary matrix or Einstein tensor. -/
theorem IsUnitary.conjTranspose_mul_self {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {U : Matrix m m R} (hU : IsUnitary U) : Uᴴ * U = 1 :=
  hU

/-- Right-unitarity identity `U * Uᴴ = 1` for a unitary matrix or Einstein tensor. -/
theorem IsUnitary.mul_conjTranspose {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {U : Matrix m m R} (hU : IsUnitary U) : U * Uᴴ = 1 :=
  _root_.mul_eq_one_comm.mpr (isUnitary_iff U |>.mp hU)

/-- Characterization of unitarity via right-unitarity `U * Uᴴ = 1`. -/
theorem isUnitary_iff_mul_conjTranspose {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] (U : Matrix m m R) : IsUnitary U ↔ U * Uᴴ = 1 :=
  (isUnitary_iff U).trans _root_.mul_eq_one_comm

/-- Every unitary matrix or Einstein tensor is a unit. -/
theorem IsUnitary.isUnit {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [StarRing R]
    {U : Matrix m m R} (hU : IsUnitary U) : IsUnit U :=
  ⟨⟨U, Uᴴ, hU.mul_conjTranspose, hU.conjTranspose_mul_self⟩, rfl⟩

/-- The inverse of a unitary matrix or Einstein tensor equals its conjugate transpose. -/
theorem IsUnitary.inv_eq_conjTranspose {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {U : Matrix m m R} (hU : IsUnitary U) : U⁻¹ = Uᴴ :=
  inv_eq_left_inv (isUnitary_iff U |>.mp hU)

/-- Characterization of unitarity via invertibility and `U⁻¹ = Uᴴ`. -/
theorem isUnitary_iff_inv_eq_conjTranspose {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] (U : Matrix m m R) :
    IsUnitary U ↔ IsUnit U ∧ U⁻¹ = Uᴴ := by
  refine ⟨fun h ↦ ⟨h.isUnit, h.inv_eq_conjTranspose⟩, fun ⟨hu, hinv⟩ ↦ ?_⟩
  rw [isUnitary_iff, ← hinv]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det U).mp hu)

/-- The conjugate transpose of a unitary matrix or Einstein tensor is unitary. -/
theorem IsUnitary.conjTranspose {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {U : Matrix m m R} (hU : IsUnitary U) : IsUnitary Uᴴ := by
  rw [isUnitary_iff, Matrix.conjTranspose_conjTranspose]
  exact hU.mul_conjTranspose

/-- The product of two unitary matrices or Einstein tensors is unitary. -/
theorem IsUnitary.mul {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {U V : Matrix m m R} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  rw [isUnitary_iff, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V,
    hU.conjTranspose_mul_self, Matrix.one_mul, hV.conjTranspose_mul_self]

/-- Unitarity agrees with membership in Mathlib's `Matrix.unitaryGroup m R`. -/
theorem isUnitary_iff_mem_unitaryGroup {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] (U : Matrix m m R) :
    IsUnitary U ↔ U ∈ Matrix.unitaryGroup m R := by
  rw [isUnitary_iff, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]

/-- Entrywise characterization of positive-definite square Einstein tensors. -/
theorem posDef_iff_entry {N : ℕ} {I : Fin N → ℕ} {R : Type*}
    [Ring R] [PartialOrder R] [StarRing R] (A : EinsteinArray I I R) :
    A.PosDef ↔ A.IsHermitian ∧ ∀ x : EinsteinVec N I R, x ≠ 0 → 0 < star x ⬝ᵥ A *ᵥ x :=
  Matrix.posDef_iff_dotProduct_mulVec

end SpectralAndRank

/-! ### 3. Concrete `2 × 2 × 2 × 2` Witnesses -/

section Witnesses

/-- Uniform `2 × 2` mode dimension profile `fun _ : Fin 2 ↦ 2`. -/
abbrev shape2x2 : Fin 2 → ℕ := fun _ ↦ 2

/-- Explicit `2 × 2 × 2 × 2` unitary Einstein tensor swapping mode-0 coordinates
`(i₀, i₁) ↦ (1 - i₀, i₁)` (a non-identity, non-diagonal involution). -/
def witnessUnitary2x2x2x2 : EinsteinArray shape2x2 shape2x2 ℂ :=
  Matrix.of fun i k ↦ if i 0 = Fin.rev (k 0) ∧ i 1 = k 1 then 1 else 0

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.witnessUnitary2x2x2x2`. -/
theorem witnessUnitary2x2x2x2_def :
    witnessUnitary2x2x2x2 =
      Matrix.of fun i k ↦ if i 0 = Fin.rev (k 0) ∧ i 1 = k 1 then (1 : ℂ) else 0 := by
  rfl

/-- `witnessUnitary2x2x2x2` is unitary. -/
theorem witnessUnitary2x2x2x2_isUnitary : IsUnitary witnessUnitary2x2x2x2 := by
  rw [isUnitary_iff]
  ext i j
  rw [einsteinMul_apply, Matrix.one_apply]
  have huniq : ∀ k : (m : Fin 2) → Fin (shape2x2 m),
      ((witnessUnitary2x2x2x2ᴴ) i k * witnessUnitary2x2x2x2 k j) =
        if k 0 = Fin.rev (i 0) ∧ k 1 = i 1 ∧ i = j then 1 else 0 := by
    intro k
    simp only [Matrix.conjTranspose_apply, witnessUnitary2x2x2x2_def, Matrix.of_apply]
    by_cases h1 : k 0 = Fin.rev (i 0) ∧ k 1 = i 1
    · by_cases h2 : k 0 = Fin.rev (j 0) ∧ k 1 = j 1
      · have hij : i = j := funext fun m ↦ by
          fin_cases m
          · have h0 := congrArg Fin.rev (h1.1.symm.trans h2.1)
            simpa using h0
          · exact h1.2.symm.trans h2.2
        have h3 : k 0 = Fin.rev (i 0) ∧ k 1 = i 1 ∧ i = j := ⟨h1.1, h1.2, hij⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn h3).elim), star_one, one_mul]
      · have h3 : ¬ (k 0 = Fin.rev (i 0) ∧ k 1 = i 1 ∧ i = j) :=
          fun ⟨_, _, hij⟩ ↦ h2 (hij ▸ h1)
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
          ite_eq_right_iff.mpr (fun hc ↦ (h2 hc).elim),
          ite_eq_right_iff.mpr (fun hc ↦ (h3 hc).elim), star_one, mul_zero]
    · have h3 : ¬ (k 0 = Fin.rev (i 0) ∧ k 1 = i 1 ∧ i = j) :=
        fun ⟨hk0, hk1, _⟩ ↦ h1 ⟨hk0, hk1⟩
      rw [ite_eq_right_iff.mpr (fun hc ↦ (h1 hc).elim),
        ite_eq_right_iff.mpr (fun hc ↦ (h3 hc).elim), star_zero, zero_mul]
  simp_rw [huniq]
  let k₀ : (m : Fin 2) → Fin (shape2x2 m) := fun m ↦ if m = 0 then Fin.rev (i 0) else i 1
  rw [Finset.sum_eq_single k₀]
  · simp [k₀]
  · intro k _ hk
    split_ifs with hcond
    · exfalso; apply hk; funext m; fin_cases m <;> simp [k₀, hcond.1, hcond.2]
    · rfl
  · intro hk; exact (hk (Finset.mem_univ k₀)).elim

/-- `witnessUnitary2x2x2x2` is not equal to the identity Einstein tensor. -/
theorem witnessUnitary2x2x2x2_ne_one :
    witnessUnitary2x2x2x2 ≠ (1 : EinsteinArray shape2x2 shape2x2 ℂ) := by
  intro h
  have h00 := congrFun (congrFun h (fun _ ↦ 0)) (fun _ ↦ 0)
  simp [witnessUnitary2x2x2x2_def] at h00

/-- `witnessUnitary2x2x2x2` is not diagonal. -/
theorem witnessUnitary2x2x2x2_not_isDiagonal : ¬ witnessUnitary2x2x2x2.IsDiagonal := by
  intro hdiag
  let i0 : (m : Fin 2) → Fin (shape2x2 m) := fun _ ↦ 0
  let i1 : (m : Fin 2) → Fin (shape2x2 m) := fun m ↦ if m = 0 then 1 else 0
  have hzero : witnessUnitary2x2x2x2 i0 i1 = 0 := hdiag i0 i1 ⟨0, by decide⟩
  simp [witnessUnitary2x2x2x2_def, i0, i1] at hzero

/-- Non-commutativity of the Einstein product on `2 × 2 × 2 × 2` tensors. -/
theorem exists_noncomm_2x2x2x2 :
    ∃ A B : EinsteinArray shape2x2 shape2x2 ℝ, A * B ≠ B * A := by
  let A : EinsteinArray shape2x2 shape2x2 ℝ :=
    Matrix.of fun i k ↦ if i 0 = Fin.rev (k 0) ∧ i 1 = k 1 then 1 else 0
  let B : EinsteinArray shape2x2 shape2x2 ℝ :=
    Matrix.of fun i _ ↦ if i 0 = 0 ∧ i 1 = 0 then 1 else 0
  refine ⟨A, B, fun h ↦ ?_⟩
  let i0 : (m : Fin 2) → Fin (shape2x2 m) := fun _ ↦ 0
  have h00 := congrFun (congrFun h i0) i0
  simp only [einsteinMul_apply, Matrix.of_apply, A, B, i0] at h00
  have hL : (∑ x : (m : Fin 2) → Fin (shape2x2 m),
      (if (0 : Fin 2) = Fin.rev (x 0) ∧ (0 : Fin 2) = x 1 then (1 : ℝ) else 0) *
        (if x 0 = 0 ∧ x 1 = 0 then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2
    · have h0rev : (0 : Fin 2) = Fin.rev 0 := h1.1.trans (congrArg Fin.rev h2.1)
      exact False.elim (Fin.zero_ne_one h0rev)
    · ring
    · ring
    · ring
  have hR : (∑ x : (m : Fin 2) → Fin (shape2x2 m),
      (1 : ℝ) * (if x 0 = Fin.rev 0 ∧ x 1 = 0 then 1 else 0)) = 1 := by
    let x₀ : (m : Fin 2) → Fin (shape2x2 m) := fun m ↦ if m = 0 then 1 else 0
    rw [Finset.sum_eq_single x₀]
    · simp [x₀]
    · intro x _ hx
      split_ifs with h2
      · exfalso; apply hx; funext m; fin_cases m
        · exact h2.1
        · exact h2.2
      · ring
    · intro hx; exact (hx (Finset.mem_univ x₀)).elim
  simp only [and_self, ↓reduceIte] at h00
  rw [hL, hR] at h00
  norm_num at h00

end Witnesses

end EinsteinArray

end PaperLib.Matrix
