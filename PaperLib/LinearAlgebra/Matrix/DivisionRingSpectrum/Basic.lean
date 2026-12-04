module

public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Left and Right Matrix Spectra, Noncommutative Gershgorin Balls, and Companion Matrices

This module develops left and right eigenvalue spectra of square matrices over noncommutative
semirings and division rings, establishes their contrasting behavior under matrix similarity, proves
noncommutative row Gershgorin localization for both spectra over normed division rings, and links
polynomial right roots over division rings to the left spectrum of Frobenius companion matrices to
deduce parametric lacunary Gershgorin root bounds over normed $\mathbb{R}$-division algebras.

## Main declarations

- `PaperLib.Matrix.IsLeftScalarEigenpair`, `PaperLib.Matrix.leftScalarSpectrum`,
  `PaperLib.Matrix.IsRightScalarEigenpair`, `PaperLib.Matrix.rightScalarSpectrum`: left and right
  scalar matrix eigenpairs and spectra over `[Semiring R]`, with coincidence
  `PaperLib.Matrix.leftScalarSpectrum_eq_rightScalarSpectrum` over `[CommSemiring R]` and operator
  bridge `PaperLib.Matrix.mem_leftScalarSpectrum_iff_hasEigenvalue` over `[Field K]`.
- `PaperLib.Matrix.rightScalarSpectrum_units_conj`, `PaperLib.Matrix.diagonalUnits`,
  `PaperLib.Matrix.ringInverse_diagonal`,
  `PaperLib.Matrix.leftScalarSpectrum_diagonal_algebraMap_conj`,
  `PaperLib.Matrix.leftScalarSpectrum_diagonal_inv_mul_mul_diagonal`,
  `PaperLib.Matrix.exists_quat_diag_conj_leftScalarSpectrum_ne`: full similarity invariance of
  right scalar spectra, central base-field diagonal similarity invariance of left scalar spectra,
  and an explicit $2 \times 2$ quaternionic diagonal conjugation counterexample for left scalar
  spectra.
- `PaperLib.Matrix.exists_mem_closedBall_of_mem_leftScalarSpectrum`,
  `PaperLib.Matrix.exists_norm_sub_le_of_mem_leftScalarSpectrum`,
  `PaperLib.Matrix.exists_norm_le_sum_of_mem_leftScalarSpectrum`,
  `PaperLib.Matrix.exists_unit_conj_mem_closedBall_of_mem_rightScalarSpectrum`,
  `PaperLib.Matrix.exists_norm_le_sum_of_mem_rightScalarSpectrum`: noncommutative row Gershgorin
  localization for left and right scalar spectra over `[NormedDivisionRing D]`.
- `PaperLib.Matrix.rowCompanionMatrix`,
  `PaperLib.Matrix.mem_leftScalarSpectrum_rowCompanionMatrix_iff`,
  `PaperLib.Matrix.leftScalarSpectrum_rowCompanionMatrix_eq_setOf_isRoot`,
  `PaperLib.Matrix.leftScalarSpectrum_diag_inv_rowCompanionMatrix_eq_setOf_isRoot`: row Frobenius
  companion matrix over `[DivisionRing D]` and exact equality of its (centrally diagonally
  conjugated) left scalar spectrum with `{x : D | p.IsRoot x}`.
- `PaperLib.Matrix.diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_lt`,
  `PaperLib.Matrix.diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_eq`,
  `PaperLib.Polynomial.norm_le_max_of_isRoot_lacunary`,
  `PaperLib.Polynomial.norm_le_max_one_sum_of_isRoot`: explicit entries of geometrically weighted
  companion matrices and parametric lacunary Gershgorin root bounds over
  `[NormedDivisionRing D] [NormedAlgebra ℝ D]`.
-/

public section

open Polynomial
open scoped Quaternion Ring

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Left and right scalar eigenpairs and spectra -/

section Semiring

variable {n R : Type*} [Semiring R] [Fintype n]

/-- `PaperLib.Matrix.IsLeftScalarEigenpair A μ v` holds when `v` is a nonzero column vector
satisfying `A *ᵥ v = μ • v`. -/
def IsLeftScalarEigenpair (A : Matrix n n R) (μ : R) (v : n → R) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = μ • v

/-- Definitional expansion of `PaperLib.Matrix.IsLeftScalarEigenpair`. -/
theorem isLeftScalarEigenpair_def (A : Matrix n n R) (μ : R) (v : n → R) :
    IsLeftScalarEigenpair A μ v = (v ≠ 0 ∧ A *ᵥ v = μ • v) := by rfl

/-- Characterization of `PaperLib.Matrix.IsLeftScalarEigenpair`. -/
@[grind =]
theorem isLeftScalarEigenpair_iff {A : Matrix n n R} {μ : R} {v : n → R} :
    IsLeftScalarEigenpair A μ v ↔ v ≠ 0 ∧ A *ᵥ v = μ • v := Iff.rfl

/-- The left scalar spectrum `PaperLib.Matrix.leftScalarSpectrum A` of `A`, consisting of all
scalars `μ : R` admitting a nonzero column vector `v : n → R` with `A *ᵥ v = μ • v`. -/
def leftScalarSpectrum (A : Matrix n n R) : Set R :=
  {μ | ∃ v : n → R, IsLeftScalarEigenpair A μ v}

/-- Definitional expansion of `PaperLib.Matrix.leftScalarSpectrum`. -/
theorem leftScalarSpectrum_def (A : Matrix n n R) :
    leftScalarSpectrum A = {μ | ∃ v : n → R, IsLeftScalarEigenpair A μ v} := by rfl

/-- Membership characterization for `PaperLib.Matrix.leftScalarSpectrum`. -/
@[grind =]
theorem mem_leftScalarSpectrum_iff {A : Matrix n n R} {μ : R} :
    μ ∈ leftScalarSpectrum A ↔ ∃ v : n → R, v ≠ 0 ∧ A *ᵥ v = μ • v := Iff.rfl

/-- `PaperLib.Matrix.IsRightScalarEigenpair A μ v` holds when `v` is a nonzero column vector
satisfying `(A *ᵥ v) i = v i * μ` for every index `i : n`. -/
def IsRightScalarEigenpair (A : Matrix n n R) (μ : R) (v : n → R) : Prop :=
  v ≠ 0 ∧ ∀ i, (A *ᵥ v) i = v i * μ

/-- Definitional expansion of `PaperLib.Matrix.IsRightScalarEigenpair`. -/
theorem isRightScalarEigenpair_def (A : Matrix n n R) (μ : R) (v : n → R) :
    IsRightScalarEigenpair A μ v = (v ≠ 0 ∧ ∀ i, (A *ᵥ v) i = v i * μ) := by rfl

/-- Characterization of `PaperLib.Matrix.IsRightScalarEigenpair`. -/
@[grind =]
theorem isRightScalarEigenpair_iff {A : Matrix n n R} {μ : R} {v : n → R} :
    IsRightScalarEigenpair A μ v ↔ v ≠ 0 ∧ ∀ i, (A *ᵥ v) i = v i * μ := Iff.rfl

/-- The right scalar spectrum `PaperLib.Matrix.rightScalarSpectrum A` of `A`, consisting of all
scalars `μ : R` admitting a nonzero column vector `v : n → R` with `(A *ᵥ v) i = v i * μ` for every
`i : n`. -/
def rightScalarSpectrum (A : Matrix n n R) : Set R :=
  {μ | ∃ v : n → R, IsRightScalarEigenpair A μ v}

/-- Definitional expansion of `PaperLib.Matrix.rightScalarSpectrum`. -/
theorem rightScalarSpectrum_def (A : Matrix n n R) :
    rightScalarSpectrum A = {μ | ∃ v : n → R, IsRightScalarEigenpair A μ v} := by rfl

/-- Membership characterization for `PaperLib.Matrix.rightScalarSpectrum`. -/
@[grind =]
theorem mem_rightScalarSpectrum_iff {A : Matrix n n R} {μ : R} :
    μ ∈ rightScalarSpectrum A ↔ ∃ v : n → R, v ≠ 0 ∧ ∀ i, (A *ᵥ v) i = v i * μ := Iff.rfl

/-- On an empty index type, the left scalar spectrum of any matrix is empty. -/
@[simp]
theorem leftScalarSpectrum_eq_empty_of_isEmpty [IsEmpty n] (A : Matrix n n R) :
    leftScalarSpectrum A = ∅ := by
  ext μ
  simp only [mem_leftScalarSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro v hv
  exact False.elim (hv (Subsingleton.elim v 0))

/-- On an empty index type, the right scalar spectrum of any matrix is empty. -/
@[simp]
theorem rightScalarSpectrum_eq_empty_of_isEmpty [IsEmpty n] (A : Matrix n n R) :
    rightScalarSpectrum A = ∅ := by
  ext μ
  simp only [mem_rightScalarSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro v hv
  exact False.elim (hv (Subsingleton.elim v 0))

end Semiring

section CommSemiring

variable {n R : Type*} [CommSemiring R] [Fintype n]

/-- Over a commutative semiring, left and right scalar eigenpairs coincide. -/
theorem isLeftScalarEigenpair_iff_isRightScalarEigenpair {A : Matrix n n R} {μ : R} {v : n → R} :
    IsLeftScalarEigenpair A μ v ↔ IsRightScalarEigenpair A μ v := by
  simp only [isLeftScalarEigenpair_iff, isRightScalarEigenpair_iff, funext_iff, Pi.smul_apply,
    smul_eq_mul, mul_comm μ]

/-- Over a commutative semiring, the left and right scalar spectra of a square matrix agree. -/
theorem leftScalarSpectrum_eq_rightScalarSpectrum (A : Matrix n n R) :
    leftScalarSpectrum A = rightScalarSpectrum A := by
  ext μ
  simp only [leftScalarSpectrum_def, rightScalarSpectrum_def, Set.mem_ofPred_eq,
    isLeftScalarEigenpair_iff_isRightScalarEigenpair]

end CommSemiring

section Field

variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Over a field `K`, membership in `PaperLib.Matrix.leftScalarSpectrum A` is equivalent to
`Module.End.HasEigenvalue` for the standard left-multiplication operator `Matrix.toLin' A`. -/
theorem mem_leftScalarSpectrum_iff_hasEigenvalue {A : Matrix n n K} {μ : K} :
    μ ∈ leftScalarSpectrum A ↔ Module.End.HasEigenvalue (_root_.Matrix.toLin' A) μ := by
  rw [mem_leftScalarSpectrum_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, _root_.Matrix.toLin'_apply]
    exact hv_eq
  · intro hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, _root_.Matrix.toLin'_apply] at hv_mem
    exact ⟨v, hv_ne, hv_mem⟩

/-- Over a field `K`, membership in `PaperLib.Matrix.rightScalarSpectrum A` is equivalent to
`Module.End.HasEigenvalue` for `Matrix.toLin' A`. -/
theorem mem_rightScalarSpectrum_iff_hasEigenvalue {A : Matrix n n K} {μ : K} :
    μ ∈ rightScalarSpectrum A ↔ Module.End.HasEigenvalue (_root_.Matrix.toLin' A) μ := by
  rw [← leftScalarSpectrum_eq_rightScalarSpectrum, mem_leftScalarSpectrum_iff_hasEigenvalue]

end Field

/-! ### Similarity invariance and quaternionic non-invariance -/

section ScalarUnitSimilarity

variable {n D : Type*} [DivisionRing D] [Fintype n]

/-- Right scalar eigenpairs over a division ring transform under scalar unit conjugation `u : Dˣ`
by right-multiplying the eigenvector by `u` and conjugating the eigenvalue to
`(↑(u⁻¹) : D) * μ * (u : D)`. -/
theorem IsRightScalarEigenpair.units_conj {A : Matrix n n D} {μ : D} {v : n → D}
    (h : IsRightScalarEigenpair A μ v) (u : Dˣ) :
    IsRightScalarEigenpair A ((↑(u⁻¹) : D) * μ * (u : D)) (fun i ↦ v i * (u : D)) := by
  rcases h with ⟨hv_ne, hv_eq⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · intro hzero
    apply hv_ne
    ext j
    have hj := congrFun hzero j
    simpa [u.ne_zero] using hj
  · calc (A *ᵥ fun j ↦ v j * (u : D)) i
        = ∑ j : n, A i j * (v j * (u : D)) := rfl
      _ = (∑ j : n, A i j * v j) * (u : D) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
      _ = (v i * μ) * (u : D) := by rw [← hv_eq i]; rfl
      _ = (v i * (u : D)) * ((↑(u⁻¹) : D) * μ * (u : D)) := by
            simp only [mul_assoc, Units.mul_inv_cancel_left]

/-- The right scalar spectrum over a division ring is closed under conjugation by scalar units
`u : Dˣ`. -/
theorem mem_rightScalarSpectrum_units_conj {A : Matrix n n D} {μ : D}
    (h : μ ∈ rightScalarSpectrum A) (u : Dˣ) :
    (↑(u⁻¹) : D) * μ * (u : D) ∈ rightScalarSpectrum A := by
  rcases h with ⟨v, hv⟩
  exact ⟨fun i ↦ v i * (u : D), hv.units_conj u⟩

end ScalarUnitSimilarity

section SimilarityDivisionRing

variable {n D : Type*} [DivisionRing D] [Fintype n] [DecidableEq n]

private lemma rightScalarSpectrum_units_conj_subset (A : Matrix n n D) (P : (Matrix n n D)ˣ) :
    rightScalarSpectrum A ⊆
      rightScalarSpectrum ((↑(P⁻¹) : Matrix n n D) * A * (P : Matrix n n D)) := by
  intro μ hμ
  rw [mem_rightScalarSpectrum_iff] at hμ ⊢
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  refine ⟨(↑(P⁻¹) : Matrix n n D) *ᵥ v, ?_, fun i ↦ ?_⟩
  · intro hzero
    apply hv_ne
    calc v = (1 : Matrix n n D) *ᵥ v := (one_mulVec v).symm
      _ = ((P : Matrix n n D) * (↑(P⁻¹) : Matrix n n D)) *ᵥ v := by rw [Units.mul_inv]
      _ = (P : Matrix n n D) *ᵥ ((↑(P⁻¹) : Matrix n n D) *ᵥ v) := (mulVec_mulVec v _ _).symm
      _ = 0 := by rw [hzero, mulVec_zero]
  · have hP : (P : Matrix n n D) *ᵥ ((↑(P⁻¹) : Matrix n n D) *ᵥ v) = v := by
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    have hmul :
        (((↑(P⁻¹) : Matrix n n D) * A * (P : Matrix n n D)) *ᵥ ((↑(P⁻¹) : Matrix n n D) *ᵥ v)) =
          (↑(P⁻¹) : Matrix n n D) *ᵥ (A *ᵥ v) := by
      calc ((↑(P⁻¹) : Matrix n n D) * A * (P : Matrix n n D)) *ᵥ ((↑(P⁻¹) : Matrix n n D) *ᵥ v)
          = ((↑(P⁻¹) : Matrix n n D) * A) *ᵥ
              ((P : Matrix n n D) *ᵥ ((↑(P⁻¹) : Matrix n n D) *ᵥ v)) :=
                (mulVec_mulVec _ _ _).symm
        _ = ((↑(P⁻¹) : Matrix n n D) * A) *ᵥ v := by rw [hP]
        _ = (↑(P⁻¹) : Matrix n n D) *ᵥ (A *ᵥ v) := (mulVec_mulVec _ _ _).symm
    rw [hmul, mulVec, dotProduct]
    calc ∑ k : n, (↑(P⁻¹) : Matrix n n D) i k * (A *ᵥ v) k
        = ∑ k : n, (↑(P⁻¹) : Matrix n n D) i k * (v k * μ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hv_eq k]
      _ = ∑ k : n, ((↑(P⁻¹) : Matrix n n D) i k * v k) * μ := by
            refine Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      _ = ((↑(P⁻¹) : Matrix n n D) *ᵥ v) i * μ := (Finset.sum_mul _ _ μ).symm

/-- Full basis-change invariance of the right scalar spectrum over a division ring: for any matrix
unit `P : (Matrix n n D)ˣ`,
`rightScalarSpectrum ((↑(P⁻¹) : Matrix n n D) * A * (P : Matrix n n D)) = rightScalarSpectrum A`. -/
theorem rightScalarSpectrum_units_conj (A : Matrix n n D) (P : (Matrix n n D)ˣ) :
    rightScalarSpectrum ((↑(P⁻¹) : Matrix n n D) * A * (P : Matrix n n D)) =
      rightScalarSpectrum A := by
  refine Set.Subset.antisymm ?_ (rightScalarSpectrum_units_conj_subset A P)
  simpa [_root_.Matrix.mul_assoc] using
    rightScalarSpectrum_units_conj_subset ((↑(P⁻¹) : Matrix n n D) * A * (P : Matrix n n D)) P⁻¹

/-- Diagonal matrix with nonzero entries in a division ring `D`, bundled as a unit in
`(Matrix n n D)ˣ` with inverse `Matrix.diagonal (fun i ↦ (d i)⁻¹)`. -/
def diagonalUnits (d : n → D) (hd : ∀ i, d i ≠ 0) : (Matrix n n D)ˣ where
  val := _root_.Matrix.diagonal d
  inv := _root_.Matrix.diagonal fun i ↦ (d i)⁻¹
  val_inv := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    convert _root_.Matrix.diagonal_one (n := n) (α := D) with i
    exact mul_inv_cancel₀ (hd i)
  inv_val := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    convert _root_.Matrix.diagonal_one (n := n) (α := D) with i
    exact inv_mul_cancel₀ (hd i)

/-- Definitional expansion of `PaperLib.Matrix.diagonalUnits`. -/
theorem diagonalUnits_def (d : n → D) (hd : ∀ i, d i ≠ 0) :
    (diagonalUnits d hd : Matrix n n D) = _root_.Matrix.diagonal d := by rfl

/-- Underlying matrix coercion of `PaperLib.Matrix.diagonalUnits`. -/
@[simp, grind =]
theorem val_diagonalUnits (d : n → D) (hd : ∀ i, d i ≠ 0) :
    ((diagonalUnits d hd : (Matrix n n D)ˣ) : Matrix n n D) = _root_.Matrix.diagonal d := by rfl

/-- Underlying matrix coercion of `(PaperLib.Matrix.diagonalUnits d hd)⁻¹`. -/
@[simp, grind =]
theorem val_inv_diagonalUnits (d : n → D) (hd : ∀ i, d i ≠ 0) :
    (((diagonalUnits d hd)⁻¹ : (Matrix n n D)ˣ) : Matrix n n D) =
      _root_.Matrix.diagonal fun i ↦ (d i)⁻¹ := by rfl

/-- Over a division ring `D`, `Ring.inverse` (`⁻¹ʳ`) of a diagonal matrix with nonzero entries is
the diagonal matrix of entrywise inverses. -/
theorem ringInverse_diagonal {d : n → D} (hd : ∀ i, d i ≠ 0) :
    (_root_.Matrix.diagonal d)⁻¹ʳ = _root_.Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  simpa using Ring.inverse_unit (diagonalUnits d hd)

end SimilarityDivisionRing

section CentralDiagonalSimilarity

variable {n K R : Type*} [Field K] [Ring R] [Algebra K R] [Fintype n] [DecidableEq n]

private lemma leftScalarSpectrum_diagonal_algebraMap_conj_subset (A : Matrix n n R) {d : n → K}
    (hd : ∀ i, d i ≠ 0) :
    leftScalarSpectrum A ⊆
      leftScalarSpectrum
        (_root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) * A *
          _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i))) := by
  intro μ hμ
  rw [mem_leftScalarSpectrum_iff] at hμ ⊢
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  let Dmat : Matrix n n R := _root_.Matrix.diagonal fun i ↦ algebraMap K R (d i)
  let Dinv : Matrix n n R := _root_.Matrix.diagonal fun i ↦ algebraMap K R (d i)⁻¹
  have hmul_id : Dmat * Dinv = 1 := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    convert _root_.Matrix.diagonal_one (n := n) (α := R) with i
    rw [← map_mul, mul_inv_cancel₀ (hd i), map_one]
  refine ⟨Dinv *ᵥ v, ?_, ?_⟩
  · intro hzero
    apply hv_ne
    calc v = (1 : Matrix n n R) *ᵥ v := (one_mulVec v).symm
      _ = (Dmat * Dinv) *ᵥ v := by rw [hmul_id]
      _ = Dmat *ᵥ (Dinv *ᵥ v) := (mulVec_mulVec v Dmat Dinv).symm
      _ = 0 := by rw [hzero, mulVec_zero]
  · have hD : Dmat *ᵥ (Dinv *ᵥ v) = v := by rw [mulVec_mulVec, hmul_id, one_mulVec]
    have hstep : (Dinv * A * Dmat) *ᵥ (Dinv *ᵥ v) = Dinv *ᵥ (A *ᵥ v) := by
      calc (Dinv * A * Dmat) *ᵥ (Dinv *ᵥ v)
          = (Dinv * A) *ᵥ (Dmat *ᵥ (Dinv *ᵥ v)) := (mulVec_mulVec _ _ _).symm
        _ = (Dinv * A) *ᵥ v := by rw [hD]
        _ = Dinv *ᵥ (A *ᵥ v) := (mulVec_mulVec _ _ _).symm
    rw [hstep, hv_eq]
    ext i
    simp only [Dinv, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Algebra.commutes (d i)⁻¹ μ, mul_assoc]

/-- Central diagonal similarity invariance of the left scalar spectrum: for any `K`-algebra `R`
over a field `K` and nonzero scalars `d : n → K`, conjugating `A : Matrix n n R` by
`Matrix.diagonal (fun i ↦ algebraMap K R (d i))` preserves `PaperLib.Matrix.leftScalarSpectrum A`.
-/
theorem leftScalarSpectrum_diagonal_algebraMap_conj (A : Matrix n n R) {d : n → K}
    (hd : ∀ i, d i ≠ 0) :
    leftScalarSpectrum
        (_root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) * A *
          _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i))) =
      leftScalarSpectrum A := by
  refine Set.Subset.antisymm ?_ (leftScalarSpectrum_diagonal_algebraMap_conj_subset A hd)
  have hd_inv : ∀ i, (d i)⁻¹ ≠ 0 := fun i ↦ inv_ne_zero (hd i)
  have hsub := leftScalarSpectrum_diagonal_algebraMap_conj_subset
    (_root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) * A *
      _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i))) hd_inv
  have hcancel₁ :
      _root_.Matrix.diagonal (fun i ↦ algebraMap K R ((d i)⁻¹)⁻¹) *
        _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) = 1 := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    convert _root_.Matrix.diagonal_one (n := n) (α := R) with i
    rw [inv_inv, ← map_mul, mul_inv_cancel₀ (hd i), map_one]
  have hcancel₂ :
      _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)) *
        _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) = 1 := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    convert _root_.Matrix.diagonal_one (n := n) (α := R) with i
    rw [← map_mul, mul_inv_cancel₀ (hd i), map_one]
  have heq :
      _root_.Matrix.diagonal (fun i ↦ algebraMap K R ((d i)⁻¹)⁻¹) *
        (_root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) * A *
          _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i))) *
        _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) = A := by
    calc _root_.Matrix.diagonal (fun i ↦ algebraMap K R ((d i)⁻¹)⁻¹) *
          (_root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹) * A *
            _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i))) *
          _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹)
        = (_root_.Matrix.diagonal (fun i ↦ algebraMap K R ((d i)⁻¹)⁻¹) *
            _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹)) * A *
          (_root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)) *
            _root_.Matrix.diagonal (fun i ↦ algebraMap K R (d i)⁻¹)) := by
              simp only [_root_.Matrix.mul_assoc]
      _ = A := by rw [hcancel₁, hcancel₂, _root_.Matrix.one_mul, _root_.Matrix.mul_one]
  rwa [heq] at hsub

end CentralDiagonalSimilarity

section CentralDiagonalDivisionRing

variable {n K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Fintype n] [DecidableEq n]

/-- Over a division `K`-algebra `D`, conjugating `A : Matrix n n D` by the ring inverse `⁻¹ʳ` of
an invertible `K`-scalar diagonal matrix preserves `PaperLib.Matrix.leftScalarSpectrum A`. -/
theorem leftScalarSpectrum_diagonal_inv_mul_mul_diagonal (A : Matrix n n D) {d : n → K}
    (hd : ∀ i, d i ≠ 0) :
    leftScalarSpectrum
        ((_root_.Matrix.diagonal fun i ↦ algebraMap K D (d i))⁻¹ʳ * A *
          _root_.Matrix.diagonal fun i ↦ algebraMap K D (d i)) =
      leftScalarSpectrum A := by
  have hdD : ∀ i, algebraMap K D (d i) ≠ 0 :=
    fun i ↦ (map_ne_zero_iff (algebraMap K D) (RingHom.injective (algebraMap K D))).mpr (hd i)
  rw [ringInverse_diagonal hdD]
  have hmap : (fun i ↦ (algebraMap K D (d i))⁻¹) = fun i ↦ algebraMap K D (d i)⁻¹ :=
    funext fun i ↦ (map_inv₀ (algebraMap K D) (d i)).symm
  rw [hmap]
  exact leftScalarSpectrum_diagonal_algebraMap_conj A hd

end CentralDiagonalDivisionRing

section QuaternionCounterexample

/-- Explicit $2 \times 2$ quaternionic witness demonstrating that
`PaperLib.Matrix.leftScalarSpectrum` fails to be invariant even under invertible diagonal
conjugation: for `A = diag(i, i)` and `P = diag(j, j)` in `(Matrix (Fin 2) (Fin 2) ℍ)ˣ`,
`i ∈ leftScalarSpectrum A` and `i ∉ leftScalarSpectrum (↑(P⁻¹) * A * ↑P)`, while
`rightScalarSpectrum (↑(P⁻¹) * A * ↑P) = rightScalarSpectrum A`. -/
theorem exists_quat_diag_conj_leftScalarSpectrum_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ) (P : (Matrix (Fin 2) (Fin 2) ℍ)ˣ),
      (⟨0, 1, 0, 0⟩ : ℍ) ∈ leftScalarSpectrum A ∧
      (⟨0, 1, 0, 0⟩ : ℍ) ∉
        leftScalarSpectrum
          ((↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℍ) * A * (P : Matrix (Fin 2) (Fin 2) ℍ)) ∧
      rightScalarSpectrum
          ((↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℍ) * A * (P : Matrix (Fin 2) (Fin 2) ℍ)) =
        rightScalarSpectrum A := by
  let qi : ℍ := ⟨0, 1, 0, 0⟩
  let qj : ℍ := ⟨0, 0, 1, 0⟩
  have hqj : ∀ _ : Fin 2, qj ≠ 0 := by
    intro _ h
    have := congrArg QuaternionAlgebra.imJ h
    norm_num [qj] at this
  let A : Matrix (Fin 2) (Fin 2) ℍ := _root_.Matrix.diagonal ![qi, qi]
  let P : (Matrix (Fin 2) (Fin 2) ℍ)ˣ := diagonalUnits (fun _ : Fin 2 ↦ qj) hqj
  have hA : A = _root_.Matrix.diagonal fun _ : Fin 2 ↦ qi :=
    _root_.Matrix.ext fun r s ↦ by fin_cases r <;> fin_cases s <;> rfl
  refine ⟨A, P, ?_, ?_, rightScalarSpectrum_units_conj A P⟩
  · rw [mem_leftScalarSpectrum_iff]
    refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have := congrArg QuaternionAlgebra.re (congrFun h 0)
      norm_num at this
    · rw [hA]
      funext m
      fin_cases m <;> simp [qi, _root_.Matrix.mulVec_diagonal]
  · have hconj :
        (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℍ) * A * (P : Matrix (Fin 2) (Fin 2) ℍ) =
          _root_.Matrix.diagonal fun _ : Fin 2 ↦ (-qi) := by
      have hqj_inv : qj⁻¹ = -qj := by
        apply inv_eq_of_mul_eq_one_right
        ext <;> norm_num [qj]
      change (((diagonalUnits (fun _ : Fin 2 ↦ qj) hqj)⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℍ) * A *
        ((diagonalUnits (fun _ : Fin 2 ↦ qj) hqj : (Matrix (Fin 2) (Fin 2) ℍ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℍ) = _
      rw [val_diagonalUnits, val_inv_diagonalUnits, hA, _root_.Matrix.diagonal_mul_diagonal,
        _root_.Matrix.diagonal_mul_diagonal]
      congr 1; funext m
      rw [hqj_inv]
      ext <;> norm_num [qi, qj]
    rw [hconj, mem_leftScalarSpectrum_iff]
    rintro ⟨v, hv_ne, hv_eq⟩
    apply hv_ne
    funext m
    have hm := congrFun hv_eq m
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hm
    have hzero : (-qi - qi) * v m = 0 := by
      rw [sub_mul, hm, sub_self]
    have h2qi : -qi - qi ≠ 0 := by
      intro h
      have := congrArg QuaternionAlgebra.imI h
      norm_num [qi] at this
    exact (mul_eq_zero.mp hzero).resolve_left h2qi

end QuaternionCounterexample

/-! ### Noncommutative row Gershgorin ball theorems -/

section Gershgorin

private lemma exists_max_norm_coord {n D : Type*} [NormedDivisionRing D] [Finite n]
    {v : n → D} (hv : v ≠ 0) :
    ∃ i : n, v i ≠ 0 ∧ ∀ j : n, ‖v j‖ ≤ ‖v i‖ := by
  let _ : Fintype n := Fintype.ofFinite n
  have hne : Nonempty n := by
    by_contra! h
    exact hv (Subsingleton.elim v 0)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : n ↦ ‖v j‖)
  have hle : ∀ j : n, ‖v j‖ ≤ ‖v i‖ :=
    fun j ↦ hi ▸ Finset.le_sup' (fun k : n ↦ ‖v k‖) (Finset.mem_univ j)
  have hvi : v i ≠ 0 := by
    intro hzero
    apply hv
    ext j
    exact norm_le_zero_iff.mp ((hle j).trans (by simp [hzero]))
  exact ⟨i, hvi, hle⟩

section DecidableGershgorin

variable {n D : Type*} [NormedDivisionRing D] [Fintype n] [DecidableEq n]

/-- Noncommutative row Gershgorin inequality for left scalar eigenvalues over a normed division
ring `D`: every `μ ∈ PaperLib.Matrix.leftScalarSpectrum A` satisfies
`‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖` for at least one row index `i : n`. -/
theorem exists_norm_sub_le_of_mem_leftScalarSpectrum {A : Matrix n n D} {μ : D}
    (hμ : μ ∈ leftScalarSpectrum A) :
    ∃ i : n, ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  rw [mem_leftScalarSpectrum_iff] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  obtain ⟨i, hvi, hle⟩ := exists_max_norm_coord hv_ne
  refine ⟨i, ?_⟩
  have hrow : ∑ j : n, A i j * v j = μ * v i := by
    simpa [mulVec, dotProduct] using congrFun hv_eq i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
  have hsub : (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [sub_mul, ← hrow, add_sub_cancel_left]
  have hvi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi
  have hmul_le : ‖μ - A i i‖ * ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := by
    calc ‖μ - A i i‖ * ‖v i‖
        = ‖(μ - A i i) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [hsub]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ :=
            Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  exact le_of_mul_le_mul_right hmul_le hvi_pos

/-- Noncommutative row Gershgorin ball theorem for the left scalar spectrum over a normed division
ring: every `μ ∈ PaperLib.Matrix.leftScalarSpectrum A` belongs to the closed ball around `A i i`
of radius `∑ j ∈ Finset.univ.erase i, ‖A i j‖` for some `i : n`. -/
theorem exists_mem_closedBall_of_mem_leftScalarSpectrum {A : Matrix n n D} {μ : D}
    (hμ : μ ∈ leftScalarSpectrum A) :
    ∃ i : n, μ ∈ Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  obtain ⟨i, hi⟩ := exists_norm_sub_le_of_mem_leftScalarSpectrum hμ
  exact ⟨i, mem_closedBall_iff_norm.mpr hi⟩

/-- Rodman's noncommutative row Gershgorin inequality for right scalar eigenvalues over a normed
division ring `D`: every `μ ∈ PaperLib.Matrix.rightScalarSpectrum A` lies within
`∑ j ∈ Finset.univ.erase i, ‖A i j‖` of a unit-conjugated diagonal entry
`(↑(u⁻¹) : D) * A i i * (u : D)` for some `i : n` and `u : Dˣ`. -/
theorem exists_unit_conj_norm_sub_le_of_mem_rightScalarSpectrum {A : Matrix n n D} {μ : D}
    (hμ : μ ∈ rightScalarSpectrum A) :
    ∃ (i : n) (u : Dˣ),
      ‖μ - (↑(u⁻¹) : D) * A i i * (u : D)‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  rw [mem_rightScalarSpectrum_iff] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  obtain ⟨i, hvi, hle⟩ := exists_max_norm_coord hv_ne
  let u : Dˣ := Units.mk0 (v i) hvi
  refine ⟨i, u, ?_⟩
  have hrow : ∑ j : n, A i j * v j = v i * μ := hv_eq i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
  have hsub : v i * μ - A i i * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [← hrow, add_sub_cancel_left]
  have hconj :
      μ - (↑(u⁻¹) : D) * A i i * (u : D) = (v i)⁻¹ * ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [← hsub, mul_sub]
    simp only [u, Units.val_mk0, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ hvi,
      one_mul]
  have hvi_norm_ne : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr hvi
  calc ‖μ - (↑(u⁻¹) : D) * A i i * (u : D)‖
      = ‖(v i)⁻¹ * ∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [hconj]
    _ = ‖v i‖⁻¹ * ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [norm_mul, norm_inv]
    _ ≤ ‖v i‖⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖v i‖⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ ‖v i‖⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _))
            (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖v i‖⁻¹ * ((∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖) := by
          rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
          rw [mul_comm (∑ j ∈ Finset.univ.erase i, ‖A i j‖), ← mul_assoc,
            inv_mul_cancel₀ hvi_norm_ne, one_mul]

/-- Rodman's right-eigenvalue Gershgorin ball theorem over a normed division ring `D`: every
`μ ∈ PaperLib.Matrix.rightScalarSpectrum A` belongs to
`Metric.closedBall ((↑(u⁻¹) : D) * A i i * (u : D)) (∑ j ≠ i, ‖A i j‖)` for some `i : n` and
`u : Dˣ`. -/
theorem exists_unit_conj_mem_closedBall_of_mem_rightScalarSpectrum {A : Matrix n n D} {μ : D}
    (hμ : μ ∈ rightScalarSpectrum A) :
    ∃ (i : n) (u : Dˣ),
      μ ∈ Metric.closedBall ((↑(u⁻¹) : D) * A i i * (u : D))
        (∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  obtain ⟨i, u, hu⟩ := exists_unit_conj_norm_sub_le_of_mem_rightScalarSpectrum hμ
  exact ⟨i, u, mem_closedBall_iff_norm.mpr hu⟩

end DecidableGershgorin

section RowSumGershgorin

variable {n D : Type*} [NormedDivisionRing D] [Fintype n]

/-- Every left scalar eigenvalue `μ ∈ PaperLib.Matrix.leftScalarSpectrum A` over a normed division
ring is bounded in norm by at least one absolute row sum `∑ j : n, ‖A i j‖`. -/
theorem exists_norm_le_sum_of_mem_leftScalarSpectrum {A : Matrix n n D} {μ : D}
    (hμ : μ ∈ leftScalarSpectrum A) :
    ∃ i : n, ‖μ‖ ≤ ∑ j : n, ‖A i j‖ := by
  classical
  obtain ⟨i, hi⟩ := exists_norm_sub_le_of_mem_leftScalarSpectrum hμ
  refine ⟨i, ?_⟩
  calc ‖μ‖ = ‖(μ - A i i) + A i i‖ := by rw [sub_add_cancel]
    _ ≤ ‖μ - A i i‖ + ‖A i i‖ := norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) + ‖A i i‖ := add_le_add_left hi _
    _ = ∑ j : n, ‖A i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)

/-- Every right scalar eigenvalue `μ ∈ PaperLib.Matrix.rightScalarSpectrum A` over a normed
division ring is bounded in norm by at least one absolute row sum `∑ j : n, ‖A i j‖`. -/
theorem exists_norm_le_sum_of_mem_rightScalarSpectrum {A : Matrix n n D} {μ : D}
    (hμ : μ ∈ rightScalarSpectrum A) :
    ∃ i : n, ‖μ‖ ≤ ∑ j : n, ‖A i j‖ := by
  classical
  obtain ⟨i, u, hu⟩ := exists_unit_conj_norm_sub_le_of_mem_rightScalarSpectrum hμ
  refine ⟨i, ?_⟩
  have hu_norm : ‖(↑(u⁻¹) : D) * A i i * (u : D)‖ = ‖A i i‖ := by
    have hne : ‖(u : D)‖ ≠ 0 := norm_ne_zero_iff.mpr u.ne_zero
    rw [norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, mul_comm _ ‖A i i‖, mul_assoc,
      inv_mul_cancel₀ hne, mul_one]
  calc ‖μ‖ = ‖(μ - (↑(u⁻¹) : D) * A i i * (u : D)) + (↑(u⁻¹) : D) * A i i * (u : D)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖μ - (↑(u⁻¹) : D) * A i i * (u : D)‖ + ‖(↑(u⁻¹) : D) * A i i * (u : D)‖ := norm_add_le _ _
    _ = ‖μ - (↑(u⁻¹) : D) * A i i * (u : D)‖ + ‖A i i‖ := by rw [hu_norm]
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) + ‖A i i‖ := add_le_add_left hu _
    _ = ∑ j : n, ‖A i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)

end RowSumGershgorin

end Gershgorin

/-! ### Row Frobenius companion matrices and left scalar spectra -/

section CompanionMatrix

variable {D : Type*} [DivisionRing D]

/-- The $n \times n$ row Frobenius companion matrix of a polynomial `p ∈ D[X]` over a division ring
`D`, with `1` on the superdiagonal (`i.val + 1 = j.val`), `-(p.coeff n)⁻¹ * p.coeff j.val` along
the bottom row (`i.val + 1 = n`), and `0` elsewhere. -/
def rowCompanionMatrix (n : ℕ) (p : D[X]) : Matrix (Fin n) (Fin n) D :=
  _root_.Matrix.of fun i j ↦
    if i.val + 1 = j.val then 1
    else if i.val + 1 = n then -(p.coeff n)⁻¹ * p.coeff j.val
    else 0

/-- Definitional expansion of `PaperLib.Matrix.rowCompanionMatrix`. -/
theorem rowCompanionMatrix_def (n : ℕ) (p : D[X]) :
    rowCompanionMatrix n p =
      _root_.Matrix.of fun i j ↦
        if i.val + 1 = j.val then 1
        else if i.val + 1 = n then -(p.coeff n)⁻¹ * p.coeff j.val
        else 0 := by rfl

/-- General entry formula for `PaperLib.Matrix.rowCompanionMatrix`. -/
theorem rowCompanionMatrix_apply (n : ℕ) (p : D[X]) (i j : Fin n) :
    rowCompanionMatrix n p i j =
      if i.val + 1 = j.val then 1
      else if i.val + 1 = n then -(p.coeff n)⁻¹ * p.coeff j.val
      else 0 := by rfl

/-- Superdiagonal entries of `PaperLib.Matrix.rowCompanionMatrix (m + 1) p` equal `1`. -/
@[simp, grind =]
theorem rowCompanionMatrix_apply_castSucc_succ (m : ℕ) (p : D[X]) (i : Fin m) :
    rowCompanionMatrix (m + 1) p i.castSucc i.succ = 1 := by
  simp [rowCompanionMatrix_apply, Fin.val_castSucc, Fin.val_succ]

/-- Bottom-row entries of `PaperLib.Matrix.rowCompanionMatrix (m + 1) p` equal
`-(p.coeff (m + 1))⁻¹ * p.coeff j.val`. -/
@[simp, grind =]
theorem rowCompanionMatrix_apply_last (m : ℕ) (p : D[X]) (j : Fin (m + 1)) :
    rowCompanionMatrix (m + 1) p (Fin.last m) j = -(p.coeff (m + 1))⁻¹ * p.coeff j.val := by
  simp [rowCompanionMatrix_apply, Fin.val_last, j.isLt.ne']

/-- On non-bottom rows (`i.val + 1 < n`), `PaperLib.Matrix.rowCompanionMatrix n p` is the
superdiagonal shift indicator `if i.val + 1 = j.val then 1 else 0`. -/
theorem rowCompanionMatrix_apply_of_val_succ_lt {n : ℕ} (p : D[X]) {i j : Fin n}
    (hi : i.val + 1 < n) :
    rowCompanionMatrix n p i j = if i.val + 1 = j.val then 1 else 0 := by
  rw [rowCompanionMatrix_apply]
  split_ifs with h₁ h₂
  · rfl
  · omega
  · rfl

private lemma rowCompanionMatrix_mulVec_castSucc (m : ℕ) (p : D[X]) (v : Fin (m + 1) → D)
    (i : Fin m) :
    (rowCompanionMatrix (m + 1) p *ᵥ v) i.castSucc = v i.succ := by
  rw [mulVec, dotProduct]
  have hhi : i.castSucc.val + 1 < m + 1 := by
    rw [Fin.val_castSucc]
    exact Nat.add_lt_add_right i.isLt 1
  calc ∑ j : Fin (m + 1), rowCompanionMatrix (m + 1) p i.castSucc j * v j
      = ∑ j : Fin (m + 1), (if j = i.succ then v j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [rowCompanionMatrix_apply_of_val_succ_lt p hhi]
          by_cases hj : j = i.succ
          · subst hj
            simp [Fin.val_castSucc, Fin.val_succ]
          · have hne : i.val + 1 ≠ j.val := by
              intro heq
              apply hj
              ext
              simpa [Fin.val_succ] using heq.symm
            simp [Fin.val_castSucc, hne, hj]
    _ = v i.succ := by simp

/-- Over a division ring `D`, a scalar `x : D` belongs to the left scalar spectrum of the row
Frobenius companion matrix `PaperLib.Matrix.rowCompanionMatrix n p` of a polynomial `p ∈ D[X]` of
degree `n` if and only if `p.IsRoot x`. -/
theorem mem_leftScalarSpectrum_rowCompanionMatrix_iff {n : ℕ} {p : D[X]} (hdeg : p.degree = n)
    {x : D} :
    x ∈ leftScalarSpectrum (rowCompanionMatrix n p) ↔ p.IsRoot x := by
  have hlead : p.coeff n ≠ 0 := Polynomial.coeff_ne_zero_of_eq_degree hdeg
  have hnat : p.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  cases n with
  | zero =>
    rw [leftScalarSpectrum_eq_empty_of_isEmpty, Set.mem_empty_iff_false, false_iff,
      Polynomial.IsRoot.def, Polynomial.eval_eq_sum_range, hnat, Finset.range_one,
      Finset.sum_singleton, pow_zero, mul_one]
    exact hlead
  | succ m =>
    rw [mem_leftScalarSpectrum_iff, Polynomial.IsRoot.def, Polynomial.eval_eq_sum_range, hnat]
    constructor
    · rintro ⟨v, hv_ne, hv_eq⟩
      have hv_pow : ∀ j : Fin (m + 1), v j = x ^ j.val * v 0 := by
        refine Fin.induction ?_ (fun i ih ↦ ?_)
        · simp
        · have hrow : (rowCompanionMatrix (m + 1) p *ᵥ v) i.castSucc = x * v i.castSucc :=
            congrFun hv_eq i.castSucc
          rw [rowCompanionMatrix_mulVec_castSucc, ih] at hrow
          rw [hrow, ← mul_assoc, ← pow_succ', Fin.val_succ, Fin.val_castSucc]
      have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv_ne
        ext j
        rw [hv_pow j, h0, mul_zero, Pi.zero_apply]
      have hlast : (rowCompanionMatrix (m + 1) p *ᵥ v) (Fin.last m) = x * v (Fin.last m) :=
        congrFun hv_eq (Fin.last m)
      rw [mulVec, dotProduct] at hlast
      have hsum_eq :
          (∑ j : Fin (m + 1), rowCompanionMatrix (m + 1) p (Fin.last m) j * v j) =
            (-(p.coeff (m + 1))⁻¹ * ∑ j ∈ Finset.range (m + 1), p.coeff j * x ^ j) * v 0 := by
        calc ∑ j : Fin (m + 1), rowCompanionMatrix (m + 1) p (Fin.last m) j * v j
            = ∑ j : Fin (m + 1),
                ((-(p.coeff (m + 1))⁻¹ * (p.coeff j.val * x ^ j.val)) * v 0) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [rowCompanionMatrix_apply_last, hv_pow j]
                  simp only [mul_assoc]
          _ = (∑ j : Fin (m + 1), -(p.coeff (m + 1))⁻¹ * (p.coeff j.val * x ^ j.val)) * v 0 :=
                (Finset.sum_mul _ _ _).symm
          _ = (-(p.coeff (m + 1))⁻¹ * ∑ j : Fin (m + 1), p.coeff j.val * x ^ j.val) * v 0 := by
                rw [← Finset.mul_sum]
          _ = (-(p.coeff (m + 1))⁻¹ * ∑ j ∈ Finset.range (m + 1), p.coeff j * x ^ j) * v 0 := by
                rw [Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * x ^ k) (m + 1)]
      rw [hsum_eq, hv_pow (Fin.last m), Fin.val_last, ← mul_assoc, ← pow_succ'] at hlast
      have hcancel := mul_right_cancel₀ hv0 hlast
      have hmul := congrArg (fun z ↦ p.coeff (m + 1) * z) hcancel
      rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hlead, one_mul] at hmul
      rw [Finset.sum_range_succ, neg_eq_iff_eq_neg.mp hmul, neg_add_cancel]
    · intro hroot
      refine ⟨fun j ↦ x ^ j.val, ?_, ?_⟩
      · intro h0
        have h00 : (1 : D) = 0 := by simpa using congrFun h0 (0 : Fin (m + 1))
        exact one_ne_zero h00
      · ext i
        refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · rw [Finset.sum_range_succ] at hroot
          have hlow : ∑ j ∈ Finset.range (m + 1), p.coeff j * x ^ j =
              -(p.coeff (m + 1) * x ^ (m + 1)) := eq_neg_of_add_eq_zero_left hroot
          rw [mulVec, dotProduct]
          simp only [Pi.smul_apply, smul_eq_mul, Fin.val_last]
          calc ∑ j : Fin (m + 1), rowCompanionMatrix (m + 1) p (Fin.last m) j * x ^ j.val
              = ∑ j : Fin (m + 1), -(p.coeff (m + 1))⁻¹ * (p.coeff j.val * x ^ j.val) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [rowCompanionMatrix_apply_last, mul_assoc]
            _ = -(p.coeff (m + 1))⁻¹ * ∑ j : Fin (m + 1), p.coeff j.val * x ^ j.val :=
                  (Finset.mul_sum _ _ _).symm
            _ = -(p.coeff (m + 1))⁻¹ * ∑ j ∈ Finset.range (m + 1), p.coeff j * x ^ j := by
                  rw [Fin.sum_univ_eq_sum_range (fun r ↦ p.coeff r * x ^ r) (m + 1)]
            _ = -(p.coeff (m + 1))⁻¹ * -(p.coeff (m + 1) * x ^ (m + 1)) := by rw [hlow]
            _ = x * x ^ m := by
                  rw [neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hlead, one_mul, pow_succ']
        · rw [rowCompanionMatrix_mulVec_castSucc]
          simp [Fin.val_succ, Fin.val_castSucc, pow_succ']

/-- Over a division ring `D`, the left scalar spectrum of `PaperLib.Matrix.rowCompanionMatrix n p`
for any polynomial `p ∈ D[X]` of degree `n` equals `{x : D | p.IsRoot x}` (including `n = 0`, where
both are empty). -/
theorem leftScalarSpectrum_rowCompanionMatrix_eq_setOf_isRoot {n : ℕ} {p : D[X]}
    (hdeg : p.degree = n) :
    leftScalarSpectrum (rowCompanionMatrix n p) = {x : D | p.IsRoot x} := by
  ext x
  exact mem_leftScalarSpectrum_rowCompanionMatrix_iff hdeg

end CompanionMatrix

section CompanionCentralSimilarity

variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]

/-- Central base-field diagonal conjugation of `PaperLib.Matrix.rowCompanionMatrix n p` preserves
the exact identity with `{x : D | p.IsRoot x}`. -/
theorem leftScalarSpectrum_diag_algebraMap_rowCompanionMatrix_eq_roots
    {n : ℕ} {p : D[X]} (hdeg : p.degree = n) {d : Fin n → K} (hd : ∀ i, d i ≠ 0) :
    leftScalarSpectrum
        (_root_.Matrix.diagonal (fun i ↦ algebraMap K D (d i)⁻¹) * rowCompanionMatrix n p *
          _root_.Matrix.diagonal (fun i ↦ algebraMap K D (d i))) =
      {x : D | p.IsRoot x} := by
  rw [leftScalarSpectrum_diagonal_algebraMap_conj _ hd,
    leftScalarSpectrum_rowCompanionMatrix_eq_setOf_isRoot hdeg]

/-- Conjugating `PaperLib.Matrix.rowCompanionMatrix n p` by the ring inverse `⁻¹ʳ` of any nonzero
`K`-scalar diagonal matrix yields left scalar spectrum `{x : D | p.IsRoot x}`. -/
theorem leftScalarSpectrum_diag_inv_rowCompanionMatrix_eq_setOf_isRoot
    {n : ℕ} {p : D[X]} (hdeg : p.degree = n) {d : Fin n → K} (hd : ∀ i, d i ≠ 0) :
    leftScalarSpectrum
        ((_root_.Matrix.diagonal fun i ↦ algebraMap K D (d i))⁻¹ʳ * rowCompanionMatrix n p *
          _root_.Matrix.diagonal fun i ↦ algebraMap K D (d i)) =
      {x : D | p.IsRoot x} := by
  rw [leftScalarSpectrum_diagonal_inv_mul_mul_diagonal _ hd,
    leftScalarSpectrum_rowCompanionMatrix_eq_setOf_isRoot hdeg]

end CompanionCentralSimilarity

/-! ### Weighted companion conjugation and parametric lacunary Gershgorin root bounds -/

section WeightedCompanion

variable {D : Type*} [NormedDivisionRing D] [NormedAlgebra ℝ D]

private lemma algebraMap_real_pow_inv_ne_zero {r : ℝ} (hr : r ≠ 0) (n : ℕ) (i : Fin n) :
    algebraMap ℝ D (1 / r ^ (n - 1 - i.val)) ≠ 0 :=
  (map_ne_zero_iff (algebraMap ℝ D) (RingHom.injective (algebraMap ℝ D))).mpr
    (one_div_ne_zero (pow_ne_zero _ hr))

/-- Explicit entries on non-bottom rows (`i.val + 1 < n`) of the geometrically weighted companion
matrix `T_r⁻¹ʳ * PaperLib.Matrix.rowCompanionMatrix n p * T_r`, where `T_r` has diagonal entries
`algebraMap ℝ D (1 / r ^ (n - 1 - i.val))` for `r > 0`: the superdiagonal entry `(i, i + 1)` equals
`algebraMap ℝ D r` and all other entries in row `i` vanish. -/
theorem diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_lt
    {n : ℕ} (p : D[X]) {r : ℝ} (hr : 0 < r) {i j : Fin n} (hi : i.val + 1 < n) :
    ((_root_.Matrix.diagonal fun k : Fin n ↦ algebraMap ℝ D (1 / r ^ (n - 1 - k.val)))⁻¹ʳ *
      rowCompanionMatrix n p *
      _root_.Matrix.diagonal fun k : Fin n ↦ algebraMap ℝ D (1 / r ^ (n - 1 - k.val))) i j =
      if i.val + 1 = j.val then algebraMap ℝ D r else 0 := by
  rw [ringInverse_diagonal (algebraMap_real_pow_inv_ne_zero hr.ne' n),
    _root_.Matrix.mul_diagonal, _root_.Matrix.diagonal_mul,
    rowCompanionMatrix_apply_of_val_succ_lt p hi]
  split_ifs with hij
  · rw [mul_one, ← map_inv₀, ← map_mul]
    congr 1
    have hexp : n - 1 - i.val = (n - 1 - j.val) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [hr.ne']
  · simp

/-- Superdiagonal entries of the geometrically weighted companion matrix of order `m + 1` equal
`algebraMap ℝ D r`. -/
theorem diag_inv_rowCompanionMatrix_mul_diag_apply_castSucc_succ
    (m : ℕ) (p : D[X]) {r : ℝ} (hr : 0 < r) (i : Fin m) :
    ((_root_.Matrix.diagonal fun k : Fin (m + 1) ↦ algebraMap ℝ D (1 / r ^ (m - k.val)))⁻¹ʳ *
      rowCompanionMatrix (m + 1) p *
      _root_.Matrix.diagonal fun k : Fin (m + 1) ↦ algebraMap ℝ D (1 / r ^ (m - k.val)))
        i.castSucc i.succ = algebraMap ℝ D r := by
  have hhi : i.castSucc.val + 1 < m + 1 := by
    rw [Fin.val_castSucc]
    exact Nat.add_lt_add_right i.isLt 1
  simpa [Fin.val_castSucc, Fin.val_succ] using
    diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_lt p hr
      (i := i.castSucc) (j := i.succ) hhi

/-- Bottom-row entries (`i.val + 1 = n`) of the geometrically weighted companion matrix equal
`-(p.coeff n)⁻¹ * p.coeff j.val * algebraMap ℝ D (1 / r ^ (n - j.val - 1))`. -/
theorem diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_eq
    {n : ℕ} (p : D[X]) {r : ℝ} (hr : 0 < r) {i j : Fin n} (hi : i.val + 1 = n) :
    ((_root_.Matrix.diagonal fun k : Fin n ↦ algebraMap ℝ D (1 / r ^ (n - 1 - k.val)))⁻¹ʳ *
      rowCompanionMatrix n p *
      _root_.Matrix.diagonal fun k : Fin n ↦ algebraMap ℝ D (1 / r ^ (n - 1 - k.val))) i j =
      -(p.coeff n)⁻¹ * p.coeff j.val * algebraMap ℝ D (1 / r ^ (n - j.val - 1)) := by
  rw [ringInverse_diagonal (algebraMap_real_pow_inv_ne_zero hr.ne' n),
    _root_.Matrix.mul_diagonal, _root_.Matrix.diagonal_mul, rowCompanionMatrix_apply]
  have hnj : n ≠ j.val := j.isLt.ne'
  simp only [hi, hnj, ↓reduceIte]
  have hzero : n - 1 - i.val = 0 := by omega
  have hj : n - 1 - j.val = n - j.val - 1 := by omega
  rw [hzero, pow_zero, div_one, map_one, inv_one, one_mul, hj]

/-- Bottom-row entries at `Fin.last m` of the geometrically weighted `(m + 1) × (m + 1)` companion
matrix. -/
theorem diag_inv_rowCompanionMatrix_mul_diag_apply_last
    (m : ℕ) (p : D[X]) {r : ℝ} (hr : 0 < r) (j : Fin (m + 1)) :
    ((_root_.Matrix.diagonal fun k : Fin (m + 1) ↦ algebraMap ℝ D (1 / r ^ (m - k.val)))⁻¹ʳ *
      rowCompanionMatrix (m + 1) p *
      _root_.Matrix.diagonal fun k : Fin (m + 1) ↦ algebraMap ℝ D (1 / r ^ (m - k.val)))
        (Fin.last m) j =
      -(p.coeff (m + 1))⁻¹ * p.coeff j.val * algebraMap ℝ D (1 / r ^ (m - j.val)) := by
  have hi : (Fin.last m).val + 1 = m + 1 := by rw [Fin.val_last]
  have hexp : m + 1 - j.val - 1 = m - j.val := by omega
  simpa [hexp] using
    diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_eq p hr (j := j) hi

end WeightedCompanion

end PaperLib.Matrix

namespace PaperLib.Polynomial

open _root_.Polynomial

section LacunaryGershgorinBound

variable {D : Type*} [NormedDivisionRing D] [NormedAlgebra ℝ D]

/-- Parametric lacunary companion-Gershgorin root bound over a normed `ℝ`-division algebra `D`:
if `p ∈ D[X]` has degree `n`, `l < n` with `p.coeff j = 0` for all `l < j < n`, and `0 < r`, then
every root `x : D` of `p` satisfies
`‖x‖ ≤ max r (∑ j ∈ Finset.range (l + 1), (‖p.coeff j‖ / ‖p.coeff n‖) * (1 / r ^ (n - j - 1)))`. -/
theorem norm_le_max_of_isRoot_lacunary {n l : ℕ} {p : D[X]} (hdeg : p.degree = n) (hl : l < n)
    (hlac : ∀ j, l < j → j < n → p.coeff j = 0) {r : ℝ} (hr : 0 < r) {x : D}
    (hx : p.IsRoot x) :
    ‖x‖ ≤ max r
      (∑ j ∈ Finset.range (l + 1), (‖p.coeff j‖ / ‖p.coeff n‖) * (1 / r ^ (n - j - 1))) := by
  let d : Fin n → ℝ := fun k ↦ 1 / r ^ (n - 1 - k.val)
  have hd : ∀ k : Fin n, d k ≠ 0 := fun k ↦ one_div_ne_zero (pow_ne_zero _ hr.ne')
  let B : _root_.Matrix (Fin n) (Fin n) D :=
    (_root_.Matrix.diagonal fun k : Fin n ↦ algebraMap ℝ D (d k))⁻¹ʳ *
      PaperLib.Matrix.rowCompanionMatrix n p *
      _root_.Matrix.diagonal fun k : Fin n ↦ algebraMap ℝ D (d k)
  have hxB : x ∈ PaperLib.Matrix.leftScalarSpectrum B := by
    rw [PaperLib.Matrix.leftScalarSpectrum_diag_inv_rowCompanionMatrix_eq_setOf_isRoot hdeg hd]
    exact hx
  obtain ⟨i, hi_sum⟩ := PaperLib.Matrix.exists_norm_le_sum_of_mem_leftScalarSpectrum hxB
  by_cases hi_lt : i.val + 1 < n
  · refine hi_sum.trans ((le_of_eq ?_).trans (le_max_left _ _))
    let j₀ : Fin n := ⟨i.val + 1, hi_lt⟩
    calc ∑ j : Fin n, ‖B i j‖
        = ∑ j : Fin n, if j = j₀ then ‖algebraMap ℝ D r‖ else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hentry :=
              PaperLib.Matrix.diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_lt p hr
                (j := j) hi_lt
            change B i j = _ at hentry
            rw [hentry]
            by_cases hj : j = j₀
            · subst hj
              simp [j₀]
            · have hne : i.val + 1 ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
              simp [hne, hj]
      _ = ‖algebraMap ℝ D r‖ := by simp
      _ = r := by rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos hr]
  · have hi_eq : i.val + 1 = n := by omega
    refine hi_sum.trans ((le_of_eq ?_).trans (le_max_right _ _))
    have hrow_sum :
        ∑ j : Fin n, ‖B i j‖ =
          ∑ j ∈ Finset.range n, (‖p.coeff j‖ / ‖p.coeff n‖) * (1 / r ^ (n - j - 1)) := by
      calc ∑ j : Fin n, ‖B i j‖
          = ∑ j : Fin n,
              (‖p.coeff j.val‖ / ‖p.coeff n‖) * (1 / r ^ (n - j.val - 1)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hentry :=
                  PaperLib.Matrix.diag_inv_rowCompanionMatrix_mul_diag_apply_of_val_succ_eq p hr
                    (j := j) hi_eq
                change B i j = _ at hentry
                rw [hentry, norm_mul, norm_mul, norm_neg, norm_inv, norm_algebraMap',
                  Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (pow_pos hr _))]
                ring
        _ = ∑ j ∈ Finset.range n, (‖p.coeff j‖ / ‖p.coeff n‖) * (1 / r ^ (n - j - 1)) :=
              Fin.sum_univ_eq_sum_range
                (fun k ↦ (‖p.coeff k‖ / ‖p.coeff n‖) * (1 / r ^ (n - k - 1))) n
    rw [hrow_sum]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hl)) fun j hj_n hj_not ↦ ?_
    rw [Finset.mem_range] at hj_n hj_not
    have hlj : l < j := by omega
    rw [hlac j hlj hj_n, norm_zero, zero_div, zero_mul]

/-- Unit-parameter Frobenius-Gershgorin root bound over a normed `ℝ`-division algebra `D`: for any
polynomial `p ∈ D[X]` of degree `n ≥ 1`, every root `x : D` of `p` satisfies
`‖x‖ ≤ max 1 (∑ j ∈ Finset.range n, ‖p.coeff j‖ / ‖p.coeff n‖)`. -/
theorem norm_le_max_one_sum_of_isRoot {n : ℕ} {p : D[X]} (hdeg : p.degree = n) (hn : 1 ≤ n)
    {x : D} (hx : p.IsRoot x) :
    ‖x‖ ≤ max 1 (∑ j ∈ Finset.range n, ‖p.coeff j‖ / ‖p.coeff n‖) := by
  have hl : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have hlac : ∀ j, n - 1 < j → j < n → p.coeff j = 0 := fun j h₁ h₂ ↦ by omega
  have h := norm_le_max_of_isRoot_lacunary hdeg hl hlac zero_lt_one hx
  have hrange : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hrange] at h
  simpa using h

end LacunaryGershgorinBound

end PaperLib.Polynomial
