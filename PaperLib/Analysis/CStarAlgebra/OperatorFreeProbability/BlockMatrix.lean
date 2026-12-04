module

public import PaperLib.Analysis.CStarAlgebra.OperatorFreeProbability.HalfPlane
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Block-Matrix and Scalar-Matrix Calculus on `CStarMatrix`

This module provides explicit block-matrix constructors, projections, scalar-matrix actions,
upper unipotent similarity identities, topological continuity lemmas, and half-plane stability
results on finite-dimensional block C⋆-matrices `CStarMatrix (Fin (k + l)) (Fin (k + l)) A`.

## Main definitions

* `PaperLib.CStarMatrix.finFromBlocks`, `PaperLib.CStarMatrix.finBlockDiag`,
  `PaperLib.CStarMatrix.finUpperBlock`: block constructors on `CStarMatrix` indexed by
  `Fin (m₁ + m₂) × Fin (n₁ + n₂)`, together with block projections
  `PaperLib.CStarMatrix.finToBlock₁₁`, `PaperLib.CStarMatrix.finToBlock₁₂`,
  `PaperLib.CStarMatrix.finToBlock₂₁`, `PaperLib.CStarMatrix.finToBlock₂₂`.
* `PaperLib.CStarMatrix.ofScalarMatrix`, `PaperLib.CStarMatrix.scalarMulLeft`,
  `PaperLib.CStarMatrix.scalarMulRight`: complex scalar matrix embeddings and rectangular
  left/right scalar actions.
* `PaperLib.Matrix.finUpperUnipotent`: upper unipotent scalar block matrices `[[I_k, S], [0, I_l]]`.
* `PaperLib.CStarMatrix.scalarOneEquiv`, `PaperLib.CStarMatrix.scalarOneCLM`: canonical `1 × 1`
  C⋆-algebra isomorphism `A ≃⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) A` and continuous linear
  equivalence.

## Main results

* `PaperLib.CStarMatrix.finUpperBlock_intertwining`,
  `PaperLib.CStarMatrix.ofScalarMatrix_finUpperUnipotent_conj_finBlockDiag`: upper unipotent
  intertwining and similarity conjugation identities.
* `PaperLib.CStarMatrix.finBlockDiag_nonneg`,
  `PaperLib.CStarMatrix.finBlockDiag_mem_upperHalfPlaneAt`,
  `PaperLib.CStarMatrix.finBlockDiag_mem_upperHalfPlane`: positivity and half-plane stability of
  block-diagonal sums.
* `PaperLib.CStarMatrix.continuous_finUpperBlock`,
  `PaperLib.CStarMatrix.continuous_finToBlock₁₁`, `PaperLib.CStarMatrix.continuous_finToBlock₁₂`,
  `PaperLib.CStarMatrix.continuous_finToBlock₂₁`, `PaperLib.CStarMatrix.continuous_finToBlock₂₂`:
  continuity of block constructors and projections in the matrix C⋆-norm topology.

## References

* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Springer, 2017,
  DOI `10.1007/978-1-4939-6942-5`.
* R. Bhatia, *Matrix Analysis*, Springer, 1997, DOI `10.1007/978-1-4612-0653-8`.
* J. W. Helton, R. Rashidi Far, and R. Speicher, *Operator-valued Semicircular Elements: Solving
  A Quadratic Matrix Equation with Positivity Constraints*, Int. Math. Res. Not. (2007),
  DOI `10.1093/imrn/rnm086`.
* R. Speicher, *Combinatorial theory of the free product with amalgamation and operator-valued
  free probability theory*, Mem. Amer. Math. Soc. (1998), DOI `10.1090/memo/0627`.
-/

public section

noncomputable section

open Complex ComplexStarModule Topology
open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix

namespace PaperLib

namespace CStarMatrix

open _root_.CStarMatrix

private lemma fin_add_cases {m₁ m₂ : ℕ} (i : Fin (m₁ + m₂)) :
    (∃ i₁ : Fin m₁, i = Fin.castAdd m₂ i₁) ∨ (∃ i₂ : Fin m₂, i = Fin.natAdd m₁ i₂) := by
  obtain ⟨x, hx⟩ := finSumFinEquiv.surjective i
  rcases x with i₁ | i₂
  · exact Or.inl ⟨i₁, by simpa using hx.symm⟩
  · exact Or.inr ⟨i₂, by simpa using hx.symm⟩

section BasicBlocks

variable {A B : Type*} {m₁ m₂ n₁ n₂ : ℕ}

/-- Block matrix constructor on `CStarMatrix` combining four blocks into
`CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A`. -/
@[expose]
def finFromBlocks (X : CStarMatrix (Fin m₁) (Fin n₁) A) (Z : CStarMatrix (Fin m₁) (Fin n₂) A)
    (W : CStarMatrix (Fin m₂) (Fin n₁) A) (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A :=
  ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (ofMatrix.symm X) (ofMatrix.symm Z) (ofMatrix.symm W) (ofMatrix.symm Y)))

/-- Definitional unfolding of `PaperLib.CStarMatrix.finFromBlocks`. -/
theorem finFromBlocks_def (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    finFromBlocks X Z W Y = ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ofMatrix.symm X) (ofMatrix.symm Z)
        (ofMatrix.symm W) (ofMatrix.symm Y))) :=
  rfl

/-- Upper-left block evaluation of `PaperLib.CStarMatrix.finFromBlocks`. -/
@[simp, grind =]
theorem finFromBlocks_castAdd_castAdd (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) (i : Fin m₁) (j : Fin n₁) :
    finFromBlocks X Z W Y (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = X i j := by
  simp [finFromBlocks_def]

/-- Upper-right block evaluation of `PaperLib.CStarMatrix.finFromBlocks`. -/
@[simp, grind =]
theorem finFromBlocks_castAdd_natAdd (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) (i : Fin m₁) (j : Fin n₂) :
    finFromBlocks X Z W Y (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = Z i j := by
  simp [finFromBlocks_def]

/-- Lower-left block evaluation of `PaperLib.CStarMatrix.finFromBlocks`. -/
@[simp, grind =]
theorem finFromBlocks_natAdd_castAdd (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) (i : Fin m₂) (j : Fin n₁) :
    finFromBlocks X Z W Y (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = W i j := by
  simp [finFromBlocks_def]

/-- Lower-right block evaluation of `PaperLib.CStarMatrix.finFromBlocks`. -/
@[simp, grind =]
theorem finFromBlocks_natAdd_natAdd (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) (i : Fin m₂) (j : Fin n₂) :
    finFromBlocks X Z W Y (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = Y i j := by
  simp [finFromBlocks_def]

/-- Upper-left block projection of a `(m₁ + m₂) × (n₁ + n₂)` C⋆-matrix. -/
@[expose]
def finToBlock₁₁ (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A) :
    CStarMatrix (Fin m₁) (Fin n₁) A :=
  ofMatrix (Matrix.of fun i j ↦ M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))

/-- Upper-right block projection of a `(m₁ + m₂) × (n₁ + n₂)` C⋆-matrix. -/
@[expose]
def finToBlock₁₂ (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A) :
    CStarMatrix (Fin m₁) (Fin n₂) A :=
  ofMatrix (Matrix.of fun i j ↦ M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))

/-- Lower-left block projection of a `(m₁ + m₂) × (n₁ + n₂)` C⋆-matrix. -/
@[expose]
def finToBlock₂₁ (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A) :
    CStarMatrix (Fin m₂) (Fin n₁) A :=
  ofMatrix (Matrix.of fun i j ↦ M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))

/-- Lower-right block projection of a `(m₁ + m₂) × (n₁ + n₂)` C⋆-matrix. -/
@[expose]
def finToBlock₂₂ (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A) :
    CStarMatrix (Fin m₂) (Fin n₂) A :=
  ofMatrix (Matrix.of fun i j ↦ M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j))

/-- Entrywise evaluation of `finToBlock₁₁`. -/
@[simp, grind =]
theorem finToBlock₁₁_apply (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A)
    (i : Fin m₁) (j : Fin n₁) :
    finToBlock₁₁ M i j = M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) := rfl

/-- Entrywise evaluation of `finToBlock₁₂`. -/
@[simp, grind =]
theorem finToBlock₁₂_apply (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A)
    (i : Fin m₁) (j : Fin n₂) :
    finToBlock₁₂ M i j = M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) := rfl

/-- Entrywise evaluation of `finToBlock₂₁`. -/
@[simp, grind =]
theorem finToBlock₂₁_apply (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A)
    (i : Fin m₂) (j : Fin n₁) :
    finToBlock₂₁ M i j = M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) := rfl

/-- Entrywise evaluation of `finToBlock₂₂`. -/
@[simp, grind =]
theorem finToBlock₂₂_apply (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A)
    (i : Fin m₂) (j : Fin n₂) :
    finToBlock₂₂ M i j = M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) := rfl

@[simp]
theorem finToBlock₁₁_finFromBlocks (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    finToBlock₁₁ (finFromBlocks X Z W Y) = X := by
  ext i j; simp

@[simp]
theorem finToBlock₁₂_finFromBlocks (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    finToBlock₁₂ (finFromBlocks X Z W Y) = Z := by
  ext i j; simp

@[simp]
theorem finToBlock₂₁_finFromBlocks (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    finToBlock₂₁ (finFromBlocks X Z W Y) = W := by
  ext i j; simp

@[simp]
theorem finToBlock₂₂_finFromBlocks (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    finToBlock₂₂ (finFromBlocks X Z W Y) = Y := by
  ext i j; simp

@[simp]
theorem finFromBlocks_finToBlocks (M : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A) :
    finFromBlocks (finToBlock₁₁ M) (finToBlock₁₂ M) (finToBlock₂₁ M) (finToBlock₂₂ M) = M := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

theorem finFromBlocks_inj {X X' : CStarMatrix (Fin m₁) (Fin n₁) A}
    {Z Z' : CStarMatrix (Fin m₁) (Fin n₂) A} {W W' : CStarMatrix (Fin m₂) (Fin n₁) A}
    {Y Y' : CStarMatrix (Fin m₂) (Fin n₂) A} :
    finFromBlocks X Z W Y = finFromBlocks X' Z' W' Y' ↔
      X = X' ∧ Z = Z' ∧ W = W' ∧ Y = Y' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg finToBlock₁₁ h
    · simpa using congrArg finToBlock₁₂ h
    · simpa using congrArg finToBlock₂₁ h
    · simpa using congrArg finToBlock₂₂ h
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

@[simp]
theorem finFromBlocks_map (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) (f : A → B) :
    (finFromBlocks X Z W Y).map f =
      finFromBlocks (X.map f) (Z.map f) (W.map f) (Y.map f) := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

@[simp]
theorem finFromBlocks_zero [Zero A] :
    finFromBlocks (0 : CStarMatrix (Fin m₁) (Fin n₁) A) 0 0
      (0 : CStarMatrix (Fin m₂) (Fin n₂) A) = 0 := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

@[simp]
theorem finFromBlocks_one [Zero A] [One A] :
    finFromBlocks (1 : CStarMatrix (Fin m₁) (Fin m₁) A) 0 0
      (1 : CStarMatrix (Fin m₂) (Fin m₂) A) = 1 := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
  · by_cases h : i₁ = j₁
    · subst h; simp
    · have hne : Fin.castAdd m₂ i₁ ≠ Fin.castAdd m₂ j₁ :=
        fun h' ↦ h (Fin.castAdd_injective m₁ m₂ h')
      simp [one_apply_ne h, one_apply_ne hne]
  · have hne : Fin.castAdd m₂ i₁ ≠ Fin.natAdd m₁ j₂ := by simp [Fin.ext_iff]; omega
    simp [one_apply_ne hne]
  · have hne : Fin.natAdd m₁ i₂ ≠ Fin.castAdd m₂ j₁ := by simp [Fin.ext_iff]; omega
    simp [one_apply_ne hne]
  · by_cases h : i₂ = j₂
    · subst h; simp
    · have hne : Fin.natAdd m₁ i₂ ≠ Fin.natAdd m₁ j₂ :=
        fun h' ↦ h (Fin.natAdd_injective m₂ m₁ h')
      simp [one_apply_ne h, one_apply_ne hne]

@[simp]
theorem finFromBlocks_add [Add A] (X₁ X₂ : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z₁ Z₂ : CStarMatrix (Fin m₁) (Fin n₂) A) (W₁ W₂ : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y₁ Y₂ : CStarMatrix (Fin m₂) (Fin n₂) A) :
    finFromBlocks X₁ Z₁ W₁ Y₁ + finFromBlocks X₂ Z₂ W₂ Y₂ =
      finFromBlocks (X₁ + X₂) (Z₁ + Z₂) (W₁ + W₂) (Y₁ + Y₂) := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

@[simp]
theorem finFromBlocks_sub [Sub A] (X₁ X₂ : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z₁ Z₂ : CStarMatrix (Fin m₁) (Fin n₂) A) (W₁ W₂ : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y₁ Y₂ : CStarMatrix (Fin m₂) (Fin n₂) A) :
    finFromBlocks X₁ Z₁ W₁ Y₁ - finFromBlocks X₂ Z₂ W₂ Y₂ =
      finFromBlocks (X₁ - X₂) (Z₁ - Z₂) (W₁ - W₂) (Y₁ - Y₂) := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

@[simp]
theorem finFromBlocks_neg [Neg A] (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    -finFromBlocks X Z W Y = finFromBlocks (-X) (-Z) (-W) (-Y) := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

@[simp]
theorem smul_finFromBlocks {R : Type*} [SMul R A] (c : R)
    (X : CStarMatrix (Fin m₁) (Fin n₁) A) (Z : CStarMatrix (Fin m₁) (Fin n₂) A)
    (W : CStarMatrix (Fin m₂) (Fin n₁) A) (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    c • finFromBlocks X Z W Y = finFromBlocks (c • X) (c • Z) (c • W) (c • Y) := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

@[simp]
theorem conjTranspose_finFromBlocks [Star A] (X : CStarMatrix (Fin m₁) (Fin n₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin n₂) A) (W : CStarMatrix (Fin m₂) (Fin n₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin n₂) A) :
    (finFromBlocks X Z W Y).conjTranspose =
      finFromBlocks X.conjTranspose W.conjTranspose Z.conjTranspose Y.conjTranspose := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp

@[simp]
theorem star_finFromBlocks [Star A] (X : CStarMatrix (Fin m₁) (Fin m₁) A)
    (Z : CStarMatrix (Fin m₁) (Fin m₂) A) (W : CStarMatrix (Fin m₂) (Fin m₁) A)
    (Y : CStarMatrix (Fin m₂) (Fin m₂) A) :
    star (finFromBlocks X Z W Y) =
      finFromBlocks (star X) W.conjTranspose Z.conjTranspose (star Y) :=
  conjTranspose_finFromBlocks X Z W Y

@[simp]
theorem finFromBlocks_mul [NonUnitalNonAssocSemiring A] {k l : ℕ}
    (X₁ : CStarMatrix (Fin k) (Fin k) A) (Z₁ : CStarMatrix (Fin k) (Fin l) A)
    (W₁ : CStarMatrix (Fin l) (Fin k) A) (Y₁ : CStarMatrix (Fin l) (Fin l) A)
    (X₂ : CStarMatrix (Fin k) (Fin k) A) (Z₂ : CStarMatrix (Fin k) (Fin l) A)
    (W₂ : CStarMatrix (Fin l) (Fin k) A) (Y₂ : CStarMatrix (Fin l) (Fin l) A) :
    finFromBlocks X₁ Z₁ W₁ Y₁ * finFromBlocks X₂ Z₂ W₂ Y₂ =
      finFromBlocks
        (ofMatrix (ofMatrix.symm X₁ * ofMatrix.symm X₂ + ofMatrix.symm Z₁ * ofMatrix.symm W₂))
        (ofMatrix (ofMatrix.symm X₁ * ofMatrix.symm Z₂ + ofMatrix.symm Z₁ * ofMatrix.symm Y₂))
        (ofMatrix (ofMatrix.symm W₁ * ofMatrix.symm X₂ + ofMatrix.symm Y₁ * ofMatrix.symm W₂))
        (ofMatrix (ofMatrix.symm W₁ * ofMatrix.symm Z₂ + ofMatrix.symm Y₁ * ofMatrix.symm Y₂)) := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp [CStarMatrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply]

/-- Block-diagonal direct sum `X ⊕ Y` in `CStarMatrix (Fin (k + l)) (Fin (k + l)) A`. -/
@[expose]
def finBlockDiag [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Y : CStarMatrix (Fin l) (Fin l) A) : CStarMatrix (Fin (k + l)) (Fin (k + l)) A :=
  finFromBlocks X 0 0 Y

/-- Upper-triangular block matrix `[[X, Z], [0, Y]]` in
`CStarMatrix (Fin (k + l)) (Fin (k + l)) A`. -/
@[expose]
def finUpperBlock [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Z : CStarMatrix (Fin k) (Fin l) A) (Y : CStarMatrix (Fin l) (Fin l) A) :
    CStarMatrix (Fin (k + l)) (Fin (k + l)) A :=
  finFromBlocks X Z 0 Y

theorem finBlockDiag_def [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Y : CStarMatrix (Fin l) (Fin l) A) :
    finBlockDiag X Y = finFromBlocks X 0 0 Y := rfl

theorem finUpperBlock_def [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Z : CStarMatrix (Fin k) (Fin l) A) (Y : CStarMatrix (Fin l) (Fin l) A) :
    finUpperBlock X Z Y = finFromBlocks X Z 0 Y := rfl

@[simp]
theorem finUpperBlock_zero [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Y : CStarMatrix (Fin l) (Fin l) A) :
    finUpperBlock X 0 Y = finBlockDiag X Y := rfl

@[simp]
theorem finToBlock₁₁_finUpperBlock [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Z : CStarMatrix (Fin k) (Fin l) A) (Y : CStarMatrix (Fin l) (Fin l) A) :
    finToBlock₁₁ (finUpperBlock X Z Y) = X :=
  finToBlock₁₁_finFromBlocks X Z 0 Y

@[simp]
theorem finToBlock₁₂_finUpperBlock [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Z : CStarMatrix (Fin k) (Fin l) A) (Y : CStarMatrix (Fin l) (Fin l) A) :
    finToBlock₁₂ (finUpperBlock X Z Y) = Z :=
  finToBlock₁₂_finFromBlocks X Z 0 Y

@[simp]
theorem finToBlock₂₁_finUpperBlock [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Z : CStarMatrix (Fin k) (Fin l) A) (Y : CStarMatrix (Fin l) (Fin l) A) :
    finToBlock₂₁ (finUpperBlock X Z Y) = 0 :=
  finToBlock₂₁_finFromBlocks X Z 0 Y

@[simp]
theorem finToBlock₂₂_finUpperBlock [Zero A] {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Z : CStarMatrix (Fin k) (Fin l) A) (Y : CStarMatrix (Fin l) (Fin l) A) :
    finToBlock₂₂ (finUpperBlock X Z Y) = Y :=
  finToBlock₂₂_finFromBlocks X Z 0 Y

@[simp]
theorem finBlockDiag_one_one [Zero A] [One A] {k l : ℕ} :
    finBlockDiag (1 : CStarMatrix (Fin k) (Fin k) A) (1 : CStarMatrix (Fin l) (Fin l) A) = 1 :=
  finFromBlocks_one

end BasicBlocks

section ScalarActions

variable {A R : Type*}

/-- Embed a complex scalar matrix `S : Matrix (Fin m) (Fin n) ℂ` into
`CStarMatrix (Fin m) (Fin n) A` via `algebraMap ℂ A`. -/
@[expose]
def ofScalarMatrix [Semiring A] [Algebra ℂ A] {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℂ) : CStarMatrix (Fin m) (Fin n) A :=
  ofMatrix (S.map (algebraMap ℂ A))

theorem ofScalarMatrix_def [Semiring A] [Algebra ℂ A] {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℂ) :
    (ofScalarMatrix S : CStarMatrix (Fin m) (Fin n) A) =
      ofMatrix (S.map (algebraMap ℂ A)) := rfl

@[simp, grind =]
theorem ofScalarMatrix_apply [Semiring A] [Algebra ℂ A] {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    (ofScalarMatrix S : CStarMatrix (Fin m) (Fin n) A) i j = algebraMap ℂ A (S i j) := rfl

/-- Left multiplication by a rectangular scalar matrix `S : Matrix (Fin k) (Fin l) R` on
`X : CStarMatrix (Fin l) (Fin m) A`. -/
@[expose]
def scalarMulLeft [Semiring R] [AddCommMonoid A] [Module R A] {k l m : ℕ}
    (S : Matrix (Fin k) (Fin l) R) (X : CStarMatrix (Fin l) (Fin m) A) :
    CStarMatrix (Fin k) (Fin m) A :=
  ofMatrix (Matrix.of fun i j ↦ ∑ r : Fin l, S i r • X r j)

/-- Right multiplication by a rectangular scalar matrix `T : Matrix (Fin l) (Fin m) R` on
`X : CStarMatrix (Fin k) (Fin l) A`. -/
@[expose]
def scalarMulRight [Semiring R] [AddCommMonoid A] [Module R A] {k l m : ℕ}
    (X : CStarMatrix (Fin k) (Fin l) A) (T : Matrix (Fin l) (Fin m) R) :
    CStarMatrix (Fin k) (Fin m) A :=
  ofMatrix (Matrix.of fun i j ↦ ∑ r : Fin l, T r j • X i r)

@[simp, grind =]
theorem scalarMulLeft_apply [Semiring R] [AddCommMonoid A] [Module R A] {k l m : ℕ}
    (S : Matrix (Fin k) (Fin l) R) (X : CStarMatrix (Fin l) (Fin m) A) (i : Fin k) (j : Fin m) :
    scalarMulLeft S X i j = ∑ r : Fin l, S i r • X r j := rfl

@[simp, grind =]
theorem scalarMulRight_apply [Semiring R] [AddCommMonoid A] [Module R A] {k l m : ℕ}
    (X : CStarMatrix (Fin k) (Fin l) A) (T : Matrix (Fin l) (Fin m) R) (i : Fin k) (j : Fin m) :
    scalarMulRight X T i j = ∑ r : Fin l, T r j • X i r := rfl

@[simp]
theorem scalarMulLeft_one [Semiring R] [AddCommMonoid A] [Module R A] {k m : ℕ}
    (X : CStarMatrix (Fin k) (Fin m) A) :
    scalarMulLeft (1 : Matrix (Fin k) (Fin k) R) X = X := by
  ext i j; simp [Matrix.one_apply]

@[simp]
theorem scalarMulRight_one [Semiring R] [AddCommMonoid A] [Module R A] {k l : ℕ}
    (X : CStarMatrix (Fin k) (Fin l) A) :
    scalarMulRight X (1 : Matrix (Fin l) (Fin l) R) = X := by
  ext i j; simp [Matrix.one_apply]

theorem scalarMulLeft_smul_left [CommSemiring R] [AddCommMonoid A] [Module R A] {k l m : ℕ}
    (c : R) (S : Matrix (Fin k) (Fin l) R) (X : CStarMatrix (Fin l) (Fin m) A) :
    scalarMulLeft (c • S) X = c • scalarMulLeft S X := by
  ext i j
  simp only [scalarMulLeft_apply, Matrix.smul_apply, smul_eq_mul, CStarMatrix.smul_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_smul]

theorem scalarMulRight_smul_right [CommSemiring R] [AddCommMonoid A] [Module R A] {k l m : ℕ}
    (c : R) (X : CStarMatrix (Fin k) (Fin l) A) (T : Matrix (Fin l) (Fin m) R) :
    scalarMulRight X (c • T) = c • scalarMulRight X T := by
  ext i j
  simp only [scalarMulRight_apply, Matrix.smul_apply, smul_eq_mul, CStarMatrix.smul_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_smul]

theorem scalarMulLeft_eq_mul_ofScalarMatrix [Semiring A] [Algebra ℂ A] {k : ℕ}
    (S : Matrix (Fin k) (Fin k) ℂ) (X : CStarMatrix (Fin k) (Fin k) A) :
    scalarMulLeft S X = ofScalarMatrix S * X := by
  ext i j
  simp [scalarMulLeft, ofScalarMatrix, CStarMatrix.mul_apply, Algebra.smul_def]

theorem scalarMulRight_eq_ofScalarMatrix_mul [Semiring A] [Algebra ℂ A] {k : ℕ}
    (X : CStarMatrix (Fin k) (Fin k) A) (T : Matrix (Fin k) (Fin k) ℂ) :
    scalarMulRight X T = X * ofScalarMatrix T := by
  ext i j
  simp [scalarMulRight, ofScalarMatrix, CStarMatrix.mul_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.mul_smul_comm]

theorem ofScalarMatrix_one [Semiring A] [Algebra ℂ A] {k : ℕ} :
    (ofScalarMatrix (1 : Matrix (Fin k) (Fin k) ℂ) : CStarMatrix (Fin k) (Fin k) A) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [ofScalarMatrix]
  · simp [ofScalarMatrix, one_apply_ne h, Matrix.one_apply_ne h]

theorem ofScalarMatrix_mul [Semiring A] [Algebra ℂ A] {k : ℕ}
    (S₁ S₂ : Matrix (Fin k) (Fin k) ℂ) :
    (ofScalarMatrix (S₁ * S₂) : CStarMatrix (Fin k) (Fin k) A) =
      ofScalarMatrix S₁ * ofScalarMatrix S₂ := by
  ext i j
  simp only [ofScalarMatrix, ofMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
    CStarMatrix.mul_apply, map_sum, map_mul]

theorem ofScalarMatrix_finFromBlocks [Semiring A] [Algebra ℂ A] {k l : ℕ}
    (S₁₁ : Matrix (Fin k) (Fin k) ℂ) (S₁₂ : Matrix (Fin k) (Fin l) ℂ)
    (S₂₁ : Matrix (Fin l) (Fin k) ℂ) (S₂₂ : Matrix (Fin l) (Fin l) ℂ) :
    (ofScalarMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)) : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) =
      finFromBlocks (ofScalarMatrix S₁₁) (ofScalarMatrix S₁₂)
        (ofScalarMatrix S₂₁) (ofScalarMatrix S₂₂) := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
    simp [ofScalarMatrix]

end ScalarActions

end CStarMatrix

namespace Matrix

/-- The upper unipotent scalar block matrix `[[I_k, S], [0, I_l]]` in
`Matrix (Fin (k + l)) (Fin (k + l)) ℂ`. -/
@[expose]
def finUpperUnipotent {k l : ℕ} (S : Matrix (Fin k) (Fin l) ℂ) :
    Matrix (Fin (k + l)) (Fin (k + l)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 S 0 1)

theorem finUpperUnipotent_def {k l : ℕ} (S : Matrix (Fin k) (Fin l) ℂ) :
    finUpperUnipotent S =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 S 0 1) :=
  rfl

@[simp]
theorem finUpperUnipotent_zero {k l : ℕ} :
    finUpperUnipotent (0 : Matrix (Fin k) (Fin l) ℂ) = 1 := by
  ext i j
  rcases CStarMatrix.fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases CStarMatrix.fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
  · by_cases h : i₁ = j₁
    · subst h; simp [finUpperUnipotent_def]
    · have hne : Fin.castAdd l i₁ ≠ Fin.castAdd l j₁ :=
        fun h' ↦ h (Fin.castAdd_injective k l h')
      simp [finUpperUnipotent_def, h, Matrix.one_apply_ne hne]
  · have hne : Fin.castAdd l i₁ ≠ Fin.natAdd k j₂ := by simp [Fin.ext_iff]; omega
    simp [finUpperUnipotent_def, Matrix.one_apply_ne hne]
  · have hne : Fin.natAdd k i₂ ≠ Fin.castAdd l j₁ := by simp [Fin.ext_iff]; omega
    simp [finUpperUnipotent_def, Matrix.one_apply_ne hne]
  · by_cases h : i₂ = j₂
    · subst h; simp [finUpperUnipotent_def]
    · have hne : Fin.natAdd k i₂ ≠ Fin.natAdd k j₂ :=
        fun h' ↦ h (Fin.natAdd_injective l k h')
      simp [finUpperUnipotent_def, h, Matrix.one_apply_ne hne]

@[simp]
theorem finUpperUnipotent_mul {k l : ℕ} (S₁ S₂ : Matrix (Fin k) (Fin l) ℂ) :
    finUpperUnipotent S₁ * finUpperUnipotent S₂ = finUpperUnipotent (S₁ + S₂) := by
  rw [finUpperUnipotent_def, finUpperUnipotent_def, finUpperUnipotent_def,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv (e₂ := finSumFinEquiv.symm),
    Matrix.fromBlocks_multiply]
  simp [add_comm]

theorem isUnit_finUpperUnipotent {k l : ℕ} (S : Matrix (Fin k) (Fin l) ℂ) :
    IsUnit (finUpperUnipotent S) :=
  ⟨⟨finUpperUnipotent S, finUpperUnipotent (-S), by simp, by simp⟩, rfl⟩

@[simp]
theorem inv_finUpperUnipotent {k l : ℕ} (S : Matrix (Fin k) (Fin l) ℂ) :
    (finUpperUnipotent S)⁻¹ = finUpperUnipotent (-S) :=
  Matrix.inv_eq_right_inv (by simp)

end Matrix

namespace CStarMatrix

open _root_.CStarMatrix

section IntertwiningIdentities

variable {A : Type*} [CStarAlgebra A]

/-- Intertwining identity for block upper-triangular matrices:
`[[X, S Y - X S], [0, Y]] * [[I, S], [0, I]] = [[I, S], [0, I]] * [[X, 0], [0, Y]]`. -/
theorem finUpperBlock_intertwining {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Y : CStarMatrix (Fin l) (Fin l) A) (S : Matrix (Fin k) (Fin l) ℂ) :
    finUpperBlock X (scalarMulLeft S Y - scalarMulRight X S) Y *
        ofScalarMatrix (Matrix.finUpperUnipotent S) =
      ofScalarMatrix (Matrix.finUpperUnipotent S) * finBlockDiag X Y := by
  ext i j
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
  · simp only [CStarMatrix.mul_apply, Fin.sum_univ_add, finUpperBlock_def, finBlockDiag_def,
      finFromBlocks_castAdd_castAdd, finFromBlocks_castAdd_natAdd, finFromBlocks_natAdd_castAdd,
      Matrix.finUpperUnipotent_def, ofScalarMatrix, ofMatrix_apply, Matrix.map_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, CStarMatrix.zero_apply, map_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    simp only [Matrix.one_apply, apply_ite (algebraMap ℂ A), map_one, map_zero, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · simp only [CStarMatrix.mul_apply, Fin.sum_univ_add, finUpperBlock_def, finBlockDiag_def,
      finFromBlocks_castAdd_castAdd, finFromBlocks_castAdd_natAdd, finFromBlocks_natAdd_natAdd,
      Matrix.finUpperUnipotent_def, ofScalarMatrix, ofMatrix_apply, Matrix.map_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂]
    simp only [Matrix.one_apply, apply_ite (algebraMap ℂ A), map_one, map_zero, mul_ite, mul_one,
      mul_zero, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, CStarMatrix.sub_apply,
      scalarMulLeft_apply, scalarMulRight_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.mul_smul_comm, smul_mul_assoc, CStarMatrix.zero_apply, Finset.sum_const_zero]
    abel
  · simp only [CStarMatrix.mul_apply, Fin.sum_univ_add, finUpperBlock_def, finBlockDiag_def,
      finFromBlocks_natAdd_castAdd, finFromBlocks_natAdd_natAdd, Matrix.finUpperUnipotent_def,
      ofScalarMatrix, ofMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, CStarMatrix.zero_apply, map_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
  · simp only [CStarMatrix.mul_apply, Fin.sum_univ_add, finUpperBlock_def, finBlockDiag_def,
      finFromBlocks_castAdd_natAdd, finFromBlocks_natAdd_castAdd, finFromBlocks_natAdd_natAdd,
      Matrix.finUpperUnipotent_def, ofScalarMatrix, ofMatrix_apply, Matrix.map_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, CStarMatrix.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    simp only [Matrix.one_apply, apply_ite (algebraMap ℂ A), map_one, map_zero, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

/-- Similarity conjugation of `finBlockDiag X Y` by `finUpperUnipotent S` produces
`finUpperBlock X (S Y - X S) Y`. -/
theorem ofScalarMatrix_finUpperUnipotent_conj_finBlockDiag {k l : ℕ}
    (X : CStarMatrix (Fin k) (Fin k) A) (Y : CStarMatrix (Fin l) (Fin l) A)
    (S : Matrix (Fin k) (Fin l) ℂ) :
    ofScalarMatrix (Matrix.finUpperUnipotent S) * finBlockDiag X Y *
        ofScalarMatrix (Matrix.finUpperUnipotent (-S)) =
      finUpperBlock X (scalarMulLeft S Y - scalarMulRight X S) Y := by
  have h := congrArg (· * ofScalarMatrix (Matrix.finUpperUnipotent (-S)))
    (finUpperBlock_intertwining X Y S).symm
  have hcancel :
      (ofScalarMatrix (Matrix.finUpperUnipotent S) : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) *
        ofScalarMatrix (Matrix.finUpperUnipotent (-S)) = 1 := by
    rw [← ofScalarMatrix_mul, Matrix.finUpperUnipotent_mul, add_neg_cancel,
      Matrix.finUpperUnipotent_zero, ofScalarMatrix_one]
  simpa [mul_assoc, hcancel] using h

/-- Block-diagonal sum of two positive matrices is positive in `CStarMatrix (Fin (k + l))`. -/
theorem finBlockDiag_nonneg [PartialOrder A] [StarOrderedRing A] {k l : ℕ}
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ finBlockDiag X Y := by
  rw [nonneg_iff_forall_sum_nonneg]
  intro v
  have hvX := nonneg_iff_forall_sum_nonneg.mp hX (fun i ↦ v (Fin.castAdd l i))
  have hvY := nonneg_iff_forall_sum_nonneg.mp hY (fun i ↦ v (Fin.natAdd k i))
  have hsplit : (∑ i : Fin (k + l), ∑ j : Fin (k + l),
      star (v i) * finBlockDiag X Y i j * v j) =
      (∑ i : Fin k, ∑ j : Fin k, star (v (Fin.castAdd l i)) * X i j * v (Fin.castAdd l j)) +
      (∑ i : Fin l, ∑ j : Fin l, star (v (Fin.natAdd k i)) * Y i j * v (Fin.natAdd k j)) := by
    simp only [Fin.sum_univ_add, finBlockDiag_def, finFromBlocks_castAdd_castAdd,
      finFromBlocks_castAdd_natAdd, finFromBlocks_natAdd_castAdd, finFromBlocks_natAdd_natAdd,
      CStarMatrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [hsplit]
  exact add_nonneg hvX hvY

private lemma imaginaryPart_finBlockDiag {k l : ℕ}
    (X : CStarMatrix (Fin k) (Fin k) A) (Y : CStarMatrix (Fin l) (Fin l) A) :
    (ℑ (finBlockDiag X Y) : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) =
      finBlockDiag (ℑ X : CStarMatrix (Fin k) (Fin k) A) (ℑ Y : CStarMatrix (Fin l) (Fin l) A) := by
  let M : CStarMatrix (Fin (k + l)) (Fin (k + l)) A := finBlockDiag X Y
  change (ℑ M : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) = _
  rw [imaginaryPart_apply_coe]
  ext i j
  change (-Complex.I • ((2 : ℝ)⁻¹ • (M - star M))) i j = _
  rw [CStarMatrix.smul_apply]
  have h1 : (((2 : ℝ)⁻¹ • (M - star M)) i j) = (2 : ℝ)⁻¹ • ((M - star M) i j) :=
    CStarMatrix.smul_apply (2 : ℝ)⁻¹ (M - star M) i j
  rw [h1, CStarMatrix.sub_apply, CStarMatrix.star_apply]
  rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe]
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
  · simp [M, finBlockDiag_def, CStarMatrix.smul_apply]
    rfl
  · simp [M, finBlockDiag_def]
  · simp [M, finBlockDiag_def]
  · simp [M, finBlockDiag_def, CStarMatrix.smul_apply]
    rfl

/-- Block-diagonal sum `finBlockDiag X Y` preserves `upperHalfPlaneAt`. -/
theorem finBlockDiag_mem_upperHalfPlaneAt [PartialOrder A] [StarOrderedRing A] {k l : ℕ}
    {γ₁ γ₂ : ℝ} {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ CStarAlgebra.upperHalfPlaneAt (CStarMatrix (Fin k) (Fin k) A) γ₁)
    (hY : Y ∈ CStarAlgebra.upperHalfPlaneAt (CStarMatrix (Fin l) (Fin l) A) γ₂) :
    finBlockDiag X Y ∈
      CStarAlgebra.upperHalfPlaneAt (CStarMatrix (Fin (k + l)) (Fin (k + l)) A) (min γ₁ γ₂) := by
  have hX' : X ∈ CStarAlgebra.upperHalfPlaneAt (CStarMatrix (Fin k) (Fin k) A) (min γ₁ γ₂) :=
    CStarAlgebra.upperHalfPlaneAt_anti (min_le_left γ₁ γ₂) hX
  have hY' : Y ∈ CStarAlgebra.upperHalfPlaneAt (CStarMatrix (Fin l) (Fin l) A) (min γ₁ γ₂) :=
    CStarAlgebra.upperHalfPlaneAt_anti (min_le_right γ₁ γ₂) hY
  rw [CStarAlgebra.mem_upperHalfPlaneAt_iff] at hX' hY' ⊢
  rw [Algebra.algebraMap_eq_smul_one] at hX' hY' ⊢
  rw [← sub_nonneg] at hX' hY' ⊢
  let L : CStarMatrix (Fin (k + l)) (Fin (k + l)) A :=
    (ℑ (finBlockDiag X Y) : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) -
      (min γ₁ γ₂ : ℝ) • (1 : CStarMatrix (Fin (k + l)) (Fin (k + l)) A)
  change 0 ≤ L
  have hsub : L = finBlockDiag
      ((ℑ X : CStarMatrix (Fin k) (Fin k) A) -
        (min γ₁ γ₂ : ℝ) • (1 : CStarMatrix (Fin k) (Fin k) A))
      ((ℑ Y : CStarMatrix (Fin l) (Fin l) A) -
        (min γ₁ γ₂ : ℝ) • (1 : CStarMatrix (Fin l) (Fin l) A)) := by
    ext i j
    change ((ℑ (finBlockDiag X Y) : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) -
        (min γ₁ γ₂ : ℝ) • (1 : CStarMatrix (Fin (k + l)) (Fin (k + l)) A)) i j = _
    rw [imaginaryPart_finBlockDiag, CStarMatrix.sub_apply]
    have hsmul : ((min γ₁ γ₂ : ℝ) • (1 : CStarMatrix (Fin (k + l)) (Fin (k + l)) A)) i j =
        (min γ₁ γ₂ : ℝ) • ((1 : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) i j) :=
      CStarMatrix.smul_apply (min γ₁ γ₂ : ℝ) (1 : CStarMatrix (Fin (k + l)) (Fin (k + l)) A) i j
    rw [hsmul]
    rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
      rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
    · by_cases h : i₁ = j₁
      · subst h; simp [finBlockDiag_def, CStarMatrix.smul_apply]
      · have hne : Fin.castAdd l i₁ ≠ Fin.castAdd l j₁ :=
          fun h' ↦ h (Fin.castAdd_injective k l h')
        simp [finBlockDiag_def, CStarMatrix.smul_apply, one_apply_ne h, one_apply_ne hne]
    · have hne : Fin.castAdd l i₁ ≠ Fin.natAdd k j₂ := by simp [Fin.ext_iff]; omega
      simp [finBlockDiag_def, one_apply_ne hne]
    · have hne : Fin.natAdd k i₂ ≠ Fin.castAdd l j₁ := by simp [Fin.ext_iff]; omega
      simp [finBlockDiag_def, one_apply_ne hne]
    · by_cases h : i₂ = j₂
      · subst h; simp [finBlockDiag_def, CStarMatrix.smul_apply]
      · have hne : Fin.natAdd k i₂ ≠ Fin.natAdd k j₂ :=
          fun h' ↦ h (Fin.natAdd_injective l k h')
        simp [finBlockDiag_def, CStarMatrix.smul_apply, one_apply_ne h, one_apply_ne hne]
  rw [hsub]
  exact finBlockDiag_nonneg hX' hY'

/-- Block-diagonal sum `finBlockDiag X Y` preserves `upperHalfPlane`. -/
theorem finBlockDiag_mem_upperHalfPlane [PartialOrder A] [StarOrderedRing A] {k l : ℕ}
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin k) (Fin k) A))
    (hY : Y ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin l) (Fin l) A)) :
    finBlockDiag X Y ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin (k + l)) (Fin (k + l)) A) := by
  obtain ⟨γ₁, hγ₁, hX'⟩ := hX
  obtain ⟨γ₂, hγ₂, hY'⟩ := hY
  exact ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, finBlockDiag_mem_upperHalfPlaneAt hX' hY'⟩

private lemma continuous_entry_cstarMatrix {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous (fun M : CStarMatrix (Fin m) (Fin n) A ↦ M i j) := by
  have hm : Continuous (ofMatrixL (m := Fin m) (n := Fin n) (A := A)).symm :=
    ofMatrixL.symm.continuous
  have hi : Continuous (fun f : Matrix (Fin m) (Fin n) A ↦ f i) :=
    continuous_apply i
  have hj : Continuous (fun g : Fin n → A ↦ g j) :=
    continuous_apply j
  exact (hj.comp hi).comp hm

private lemma continuous_ofMatrix_entries {m n : ℕ} {X : Type*} [TopologicalSpace X]
    (f : X → Matrix (Fin m) (Fin n) A)
    (hf : ∀ (i : Fin m) (j : Fin n), Continuous (fun x ↦ f x i j)) :
    Continuous (fun x ↦ ofMatrix (f x)) := by
  refine (ofMatrixL (m := Fin m) (n := Fin n) (A := A)).continuous.comp ?_
  change Continuous (fun x (i : Fin m) (j : Fin n) ↦ f x i j)
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j

/-- Continuity of `finUpperBlock` as a map of `(X, Z, Y)`. -/
theorem continuous_finUpperBlock {k l : ℕ} :
    Continuous (fun p : CStarMatrix (Fin k) (Fin k) A ×
        CStarMatrix (Fin k) (Fin l) A × CStarMatrix (Fin l) (Fin l) A ↦
      finUpperBlock p.1 p.2.1 p.2.2) := by
  refine continuous_ofMatrix_entries _ fun i j ↦ ?_
  rcases fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
    rcases fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
  · have h1 : (fun p : CStarMatrix (Fin k) (Fin k) A ×
        CStarMatrix (Fin k) (Fin l) A × CStarMatrix (Fin l) (Fin l) A ↦
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (ofMatrix.symm p.1) (ofMatrix.symm p.2.1)
            (ofMatrix.symm 0) (ofMatrix.symm p.2.2)))
          (Fin.castAdd l i₁) (Fin.castAdd l j₁)) = fun p ↦ p.1 i₁ j₁ := by
      ext p; simp
    rw [h1]
    exact (continuous_entry_cstarMatrix (A := A) i₁ j₁).comp continuous_fst
  · have h2 : (fun p : CStarMatrix (Fin k) (Fin k) A ×
        CStarMatrix (Fin k) (Fin l) A × CStarMatrix (Fin l) (Fin l) A ↦
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (ofMatrix.symm p.1) (ofMatrix.symm p.2.1)
            (ofMatrix.symm 0) (ofMatrix.symm p.2.2)))
          (Fin.castAdd l i₁) (Fin.natAdd k j₂)) = fun p ↦ p.2.1 i₁ j₂ := by
      ext p; simp
    rw [h2]
    exact (continuous_entry_cstarMatrix (A := A) i₁ j₂).comp (continuous_fst.comp continuous_snd)
  · have h3 : (fun p : CStarMatrix (Fin k) (Fin k) A ×
        CStarMatrix (Fin k) (Fin l) A × CStarMatrix (Fin l) (Fin l) A ↦
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (ofMatrix.symm p.1) (ofMatrix.symm p.2.1)
            (ofMatrix.symm 0) (ofMatrix.symm p.2.2)))
          (Fin.natAdd k i₂) (Fin.castAdd l j₁)) = fun _ ↦ (0 : A) := by
      ext p; simp
    rw [h3]
    exact continuous_const
  · have h4 : (fun p : CStarMatrix (Fin k) (Fin k) A ×
        CStarMatrix (Fin k) (Fin l) A × CStarMatrix (Fin l) (Fin l) A ↦
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (ofMatrix.symm p.1) (ofMatrix.symm p.2.1)
            (ofMatrix.symm 0) (ofMatrix.symm p.2.2)))
          (Fin.natAdd k i₂) (Fin.natAdd k j₂)) = fun p ↦ p.2.2 i₂ j₂ := by
      ext p; simp
    rw [h4]
    exact (continuous_entry_cstarMatrix (A := A) i₂ j₂).comp (continuous_snd.comp continuous_snd)

/-- Continuity of `finToBlock₁₁`. -/
theorem continuous_finToBlock₁₁ {k l : ℕ} :
    Continuous (finToBlock₁₁ (A := A) (m₁ := k) (m₂ := l) (n₁ := k) (n₂ := l)) :=
  continuous_ofMatrix_entries _ fun i j ↦
    continuous_entry_cstarMatrix (Fin.castAdd l i) (Fin.castAdd l j)

/-- Continuity of `finToBlock₁₂`. -/
theorem continuous_finToBlock₁₂ {k l : ℕ} :
    Continuous (finToBlock₁₂ (A := A) (m₁ := k) (m₂ := l) (n₁ := k) (n₂ := l)) :=
  continuous_ofMatrix_entries _ fun i j ↦
    continuous_entry_cstarMatrix (Fin.castAdd l i) (Fin.natAdd k j)

/-- Continuity of `finToBlock₂₁`. -/
theorem continuous_finToBlock₂₁ {k l : ℕ} :
    Continuous (finToBlock₂₁ (A := A) (m₁ := k) (m₂ := l) (n₁ := k) (n₂ := l)) :=
  continuous_ofMatrix_entries _ fun i j ↦
    continuous_entry_cstarMatrix (Fin.natAdd k i) (Fin.castAdd l j)

/-- Continuity of `finToBlock₂₂`. -/
theorem continuous_finToBlock₂₂ {k l : ℕ} :
    Continuous (finToBlock₂₂ (A := A) (m₁ := k) (m₂ := l) (n₁ := k) (n₂ := l)) :=
  continuous_ofMatrix_entries _ fun i j ↦
    continuous_entry_cstarMatrix (Fin.natAdd k i) (Fin.natAdd k j)

end IntertwiningIdentities

section ScalarOne

/-- Canonical $1 \times 1$ matrix isomorphism `A ≃⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) A`. -/
@[expose]
def scalarOneEquiv (A : Type*) [CStarAlgebra A] :
    A ≃⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) A where
  toFun a := ofMatrix (Matrix.of fun _ _ ↦ a)
  invFun M := M 0 0
  left_inv _ := rfl
  right_inv M := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  map_mul' a b := by ext i j; simp [CStarMatrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp]
theorem scalarOneEquiv_apply {A : Type*} [CStarAlgebra A] (a : A) (i j : Fin 1) :
    scalarOneEquiv A a i j = a := rfl

@[simp]
theorem scalarOneEquiv_symm_apply {A : Type*} [CStarAlgebra A]
    (M : CStarMatrix (Fin 1) (Fin 1) A) :
    (scalarOneEquiv A).symm M = M 0 0 := rfl

/-- `scalarOneEquiv A` bundled as a continuous linear equivalence
`A ≃L[ℂ] CStarMatrix (Fin 1) (Fin 1) A`. -/
def scalarOneCLM (A : Type*) [CStarAlgebra A] :
    A ≃L[ℂ] CStarMatrix (Fin 1) (Fin 1) A where
  toLinearEquiv := (scalarOneEquiv A).toAlgEquiv.toLinearEquiv
  continuous_toFun := by
    change Continuous (fun a ↦ ofMatrix (Matrix.of fun _ _ ↦ a))
    exact continuous_ofMatrix_entries _ fun _ _ ↦ continuous_id
  continuous_invFun := by
    change Continuous (fun M : CStarMatrix (Fin 1) (Fin 1) A ↦ M 0 0)
    exact continuous_entry_cstarMatrix (A := A) 0 0

@[simp]
theorem scalarOneCLM_apply (A : Type*) [CStarAlgebra A] (a : A) :
    scalarOneCLM A a = scalarOneEquiv A a := by rfl

@[simp]
theorem scalarOneCLM_symm_apply (A : Type*) [CStarAlgebra A]
    (M : CStarMatrix (Fin 1) (Fin 1) A) :
    (scalarOneCLM A).symm M = M 0 0 := by rfl

end ScalarOne

end CStarMatrix

end PaperLib

end
