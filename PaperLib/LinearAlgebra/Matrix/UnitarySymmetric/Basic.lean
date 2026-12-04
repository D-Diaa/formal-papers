module

public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complex Unitary Symmetric Matrices and Block-Partition Contraction Identities

Reusable linear-algebraic and Euclidean-space infrastructure for complex unitary symmetric matrices
`S : Matrix ι ι ℂ` (`S ∈ Matrix.unitaryGroup ι ℂ` and `Sᵀ = S`), their `Unit ⊕ ι` and
`Fin (N + 1)` block decompositions, isometric vector augmentation, Schur/unit-ball contraction
bounds on the off-diagonal column and principal submatrix, and concrete non-vacuity and sharpness
witnesses on `Fin 2` and `Fin 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.IsUnitarySymm`: predicate for complex unitary symmetric matrices
  (`S ∈ unitaryGroup ι ℂ ∧ Sᵀ = S`).
- `PaperLib.Matrix.colBlock`, `PaperLib.Matrix.rowBlock`, `PaperLib.Matrix.subBlock`: `Unit ⊕ ι`
  block-partition projections.
- `PaperLib.Matrix.headEntry`, `PaperLib.Matrix.tailCol`, `PaperLib.Matrix.tailBlock`,
  `PaperLib.Matrix.augVec`: `Fin (N + 1)` partition helpers and isometric augmentation.

## Main results

- `PaperLib.Matrix.isUnitarySymm_iff`,
  `PaperLib.Matrix.isUnitarySymm_iff_mul_conjTranspose`,
  `PaperLib.Matrix.isUnitarySymm_iff_mul_map_star`,
  `PaperLib.Matrix.IsUnitarySymm.mem_unitaryGroup`, `PaperLib.Matrix.IsUnitarySymm.transpose_eq`,
  `PaperLib.Matrix.IsUnitarySymm.isSymm`, `PaperLib.Matrix.IsUnitarySymm.conjTranspose_eq_map_star`,
  `PaperLib.Matrix.IsUnitarySymm.mul_map_star`, `PaperLib.Matrix.IsUnitarySymm.map_star_mul`,
  `PaperLib.Matrix.isUnitarySymm_one`, `PaperLib.Matrix.IsUnitarySymm.transpose`,
  `PaperLib.Matrix.IsUnitarySymm.map_star`, `PaperLib.Matrix.IsUnitarySymm.conjTranspose`,
  `PaperLib.Matrix.IsUnitarySymm.inv`, `PaperLib.Matrix.IsUnitarySymm.submatrix_equiv`,
  `PaperLib.Matrix.isUnitarySymm_mul_transpose_self`,
  `PaperLib.Matrix.IsUnitarySymm.norm_toEuclideanLin`: algebraic and isometric API for complex
  unitary symmetric matrices.
- `PaperLib.Matrix.rowBlock_eq_colBlock`, `PaperLib.Matrix.eq_fromBlocks`,
  `PaperLib.Matrix.IsUnitarySymm.norm_sq_add_sum_norm_sq_colBlock`,
  `PaperLib.Matrix.IsUnitarySymm.norm_colBlock_le_one`,
  `PaperLib.Matrix.IsUnitarySymm.norm_dotProduct_colBlock_sq_add_norm_subBlock_mulVec_sq`,
  `PaperLib.Matrix.IsUnitarySymm.norm_subBlock_mulVec_le`,
  `PaperLib.Matrix.IsUnitarySymm.norm_dotProduct_colBlock_le`: `Unit ⊕ ι` block partition and
  contraction identities.
- `PaperLib.Matrix.norm_augVec`, `PaperLib.Matrix.inner_augVec_augVec`,
  `PaperLib.Matrix.dotProduct_augVec_augVec`,
  `PaperLib.Matrix.IsUnitarySymm.norm_sq_headEntry_add_norm_sq_tailCol`,
  `PaperLib.Matrix.IsUnitarySymm.norm_tailCol_le_one`,
  `PaperLib.Matrix.IsUnitarySymm.norm_dotProduct_tailCol_sq_add_norm_tailBlock_mulVec_sq`,
  `PaperLib.Matrix.IsUnitarySymm.norm_tailBlock_mulVec_le`,
  `PaperLib.Matrix.IsUnitarySymm.norm_dotProduct_tailCol_le`: `Fin (N + 1)` partition identities
  and contraction bounds.
- `PaperLib.Matrix.exists_symm_not_unitary_fin_two`,
  `PaperLib.Matrix.exists_unitary_not_symm_fin_two`: sharpness counterexamples on `Fin 2`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI `10.1017/cbo9780511840371`.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Complex Unitary Symmetric Matrices -/

section IsUnitarySymm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex square matrix `S : Matrix ι ι ℂ` is **unitary symmetric** if it belongs to the
unitary group `Matrix.unitaryGroup ι ℂ` and satisfies `Sᵀ = S`. -/
@[expose]
def IsUnitarySymm (S : Matrix ι ι ℂ) : Prop :=
  S ∈ unitaryGroup ι ℂ ∧ Sᵀ = S

/-- Unfolding equivalence for `PaperLib.Matrix.IsUnitarySymm`. -/
theorem isUnitarySymm_iff (S : Matrix ι ι ℂ) :
    IsUnitarySymm S ↔ S ∈ unitaryGroup ι ℂ ∧ Sᵀ = S :=
  Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsUnitarySymm` in terms of `S * Sᴴ = 1` and `Sᵀ = S`. -/
theorem isUnitarySymm_iff_mul_conjTranspose (S : Matrix ι ι ℂ) :
    IsUnitarySymm S ↔ S * Sᴴ = 1 ∧ Sᵀ = S := by
  rw [isUnitarySymm_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]

/-- Characterization of `PaperLib.Matrix.IsUnitarySymm` in terms of `S * S.map star = 1` and
`Sᵀ = S`. -/
theorem isUnitarySymm_iff_mul_map_star (S : Matrix ι ι ℂ) :
    IsUnitarySymm S ↔ S * S.map star = 1 ∧ Sᵀ = S := by
  rw [isUnitarySymm_iff_mul_conjTranspose]
  refine and_congr_left fun hT ↦ ?_
  have hconj : Sᴴ = S.map star := by
    change (Sᵀ).map star = S.map star
    rw [hT]
  rw [hconj]

namespace IsUnitarySymm

/-- A unitary symmetric matrix belongs to `Matrix.unitaryGroup ι ℂ`. -/
theorem mem_unitaryGroup {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) :
    S ∈ unitaryGroup ι ℂ :=
  hS.1

/-- A unitary symmetric matrix equals its own transpose. -/
theorem transpose_eq {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : Sᵀ = S :=
  hS.2

/-- A unitary symmetric matrix satisfies `Matrix.IsSymm`. -/
theorem isSymm {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : S.IsSymm :=
  hS.2

/-- For a unitary symmetric matrix, the conjugate transpose equals entrywise conjugation. -/
theorem conjTranspose_eq_map_star {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) :
    Sᴴ = S.map star := by
  change (Sᵀ).map star = S.map star
  rw [hS.transpose_eq]

/-- A unitary symmetric matrix satisfies `S * S.map star = 1`. -/
theorem mul_map_star {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : S * S.map star = 1 := by
  rw [← hS.conjTranspose_eq_map_star, ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.mp hS.mem_unitaryGroup

/-- A unitary symmetric matrix satisfies `S.map star * S = 1`. -/
theorem map_star_mul {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : S.map star * S = 1 := by
  rw [← hS.conjTranspose_eq_map_star, ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.mp hS.mem_unitaryGroup

end IsUnitarySymm

/-- The identity matrix is unitary symmetric. -/
@[simp]
theorem isUnitarySymm_one : IsUnitarySymm (1 : Matrix ι ι ℂ) :=
  ⟨one_mem _, transpose_one⟩

namespace IsUnitarySymm

/-- The transpose of a unitary symmetric matrix is unitary symmetric. -/
theorem transpose {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : IsUnitarySymm Sᵀ :=
  ⟨transpose_mem_unitaryGroup_iff.mpr hS.mem_unitaryGroup,
    congrArg _root_.Matrix.transpose hS.transpose_eq⟩

/-- The entrywise complex conjugate of a unitary symmetric matrix is unitary symmetric. -/
theorem map_star {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : IsUnitarySymm (S.map star) :=
  ⟨map_star_mem_unitaryGroup_iff.mpr hS.mem_unitaryGroup,
    by rw [← transpose_map, hS.transpose_eq]⟩

/-- The conjugate transpose of a unitary symmetric matrix is unitary symmetric. -/
theorem conjTranspose {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : IsUnitarySymm Sᴴ := by
  rw [hS.conjTranspose_eq_map_star]
  exact hS.map_star

/-- The inverse of a unitary symmetric matrix equals its conjugate transpose. -/
theorem inv_eq_conjTranspose {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : S⁻¹ = Sᴴ := by
  refine inv_eq_right_inv ?_
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.mp hS.mem_unitaryGroup

/-- The inverse of a unitary symmetric matrix equals its entrywise complex conjugate. -/
theorem inv_eq_map_star {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : S⁻¹ = S.map star := by
  rw [hS.inv_eq_conjTranspose, hS.conjTranspose_eq_map_star]

/-- The matrix inverse of a unitary symmetric matrix is unitary symmetric. -/
theorem inv {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) : IsUnitarySymm S⁻¹ := by
  rw [hS.inv_eq_conjTranspose]
  exact hS.conjTranspose

/-- Reindexing a unitary symmetric matrix on both sides by an equivalence preserves
`PaperLib.Matrix.IsUnitarySymm`. -/
theorem submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℂ}
    (hS : IsUnitarySymm S) (e : κ ≃ ι) : IsUnitarySymm (S.submatrix e e) :=
  ⟨submatrix_equiv_mem_unitary.mpr hS.mem_unitaryGroup, hS.isSymm.submatrix e⟩

end IsUnitarySymm

/-- Reindexing a square matrix on both sides by an equivalence preserves
`PaperLib.Matrix.IsUnitarySymm`. -/
theorem isUnitarySymm_submatrix_equiv_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix ι ι ℂ} (e : κ ≃ ι) : IsUnitarySymm (S.submatrix e e) ↔ IsUnitarySymm S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix_equiv e⟩
  have he : (S.submatrix e e).submatrix e.symm e.symm = S := by
    ext i j
    simp
  rw [← he]
  exact h.submatrix_equiv e.symm

/-- For any unitary matrix `Q`, the symmetric unitary product `Q * Qᵀ` is unitary symmetric. -/
theorem isUnitarySymm_mul_transpose_self {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitaryGroup ι ℂ) :
    IsUnitarySymm (Q * Qᵀ) :=
  ⟨mul_mem hQ (transpose_mem_unitaryGroup_iff.mpr hQ), by simp [transpose_mul]⟩

/-- For any unitary matrix `Q`, the symmetric unitary product `Qᵀ * Q` is unitary symmetric. -/
theorem isUnitarySymm_transpose_mul_self {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitaryGroup ι ℂ) :
    IsUnitarySymm (Qᵀ * Q) :=
  ⟨mul_mem (transpose_mem_unitaryGroup_iff.mpr hQ) hQ, by simp [transpose_mul]⟩

namespace IsUnitarySymm

private lemma toEuclideanLin_eq_toLinearIsometryEquiv {S : Matrix ι ι ℂ}
    (hS : IsUnitarySymm S) (x : EuclideanSpace ℂ ι) :
    toEuclideanLin S x = UnitaryGroup.toLinearIsometryEquiv ⟨S, hS.mem_unitaryGroup⟩ x := by
  rw [UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply]

/-- The Euclidean linear map of a unitary symmetric matrix preserves inner products. -/
theorem inner_toEuclideanLin {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S)
    (x y : EuclideanSpace ℂ ι) :
    ⟪toEuclideanLin S x, toEuclideanLin S y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [toEuclideanLin_eq_toLinearIsometryEquiv hS x, toEuclideanLin_eq_toLinearIsometryEquiv hS y]
  exact (UnitaryGroup.toLinearIsometryEquiv ⟨S, hS.mem_unitaryGroup⟩).inner_map_map x y

/-- The Euclidean linear map of a unitary symmetric matrix preserves the `L²` norm. -/
theorem norm_toEuclideanLin {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) (x : EuclideanSpace ℂ ι) :
    ‖toEuclideanLin S x‖ = ‖x‖ := by
  rw [toEuclideanLin_eq_toLinearIsometryEquiv hS x]
  exact (UnitaryGroup.toLinearIsometryEquiv ⟨S, hS.mem_unitaryGroup⟩).norm_map x

/-- Squared Euclidean norm preservation for `toEuclideanLin S` when `IsUnitarySymm S`. -/
theorem norm_sq_toEuclideanLin {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S)
    (x : EuclideanSpace ℂ ι) :
    ‖toEuclideanLin S x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [hS.norm_toEuclideanLin x]

end IsUnitarySymm

end IsUnitarySymm

/-! ### 2. Block-Partition Identities on `Unit ⊕ ι` and `Fin (N + 1)` -/

section UnitSumBlock

section Basic

variable {ι : Type*}

/-- The `(2, 1)` column vector block of a matrix indexed by `Unit ⊕ ι`. -/
@[expose]
def colBlock (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) : ι → ℂ :=
  fun i ↦ S (Sum.inr i) (Sum.inl ())

/-- Evaluation of `PaperLib.Matrix.colBlock` at an index `i : ι`. -/
@[simp]
theorem colBlock_apply (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (i : ι) :
    colBlock S i = S (Sum.inr i) (Sum.inl ()) :=
  rfl

/-- The `(1, 2)` row vector block of a matrix indexed by `Unit ⊕ ι`. -/
@[expose]
def rowBlock (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) : ι → ℂ :=
  fun j ↦ S (Sum.inl ()) (Sum.inr j)

/-- Evaluation of `PaperLib.Matrix.rowBlock` at an index `j : ι`. -/
@[simp]
theorem rowBlock_apply (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (j : ι) :
    rowBlock S j = S (Sum.inl ()) (Sum.inr j) :=
  rfl

/-- The `(2, 2)` principal submatrix block of a matrix indexed by `Unit ⊕ ι`. -/
@[expose]
def subBlock (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) : Matrix ι ι ℂ :=
  S.submatrix Sum.inr Sum.inr

/-- Entrywise evaluation of `PaperLib.Matrix.subBlock`. -/
@[simp]
theorem subBlock_apply (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (i j : ι) :
    subBlock S i j = S (Sum.inr i) (Sum.inr j) :=
  rfl

@[simp]
theorem colBlock_one [DecidableEq ι] :
    colBlock (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) = 0 := by
  ext i
  simp [colBlock_apply]

@[simp]
theorem rowBlock_one [DecidableEq ι] :
    rowBlock (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) = 0 := by
  ext j
  simp [rowBlock_apply]

@[simp]
theorem subBlock_one [DecidableEq ι] :
    subBlock (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) = 1 := by
  ext i j
  simp [subBlock_apply, Matrix.one_apply]

@[simp]
theorem colBlock_fromBlocks (A : Matrix Unit Unit ℂ) (B : Matrix Unit ι ℂ)
    (C : Matrix ι Unit ℂ) (D : Matrix ι ι ℂ) :
    colBlock (fromBlocks A B C D) = fun i ↦ C i () :=
  rfl

@[simp]
theorem rowBlock_fromBlocks (A : Matrix Unit Unit ℂ) (B : Matrix Unit ι ℂ)
    (C : Matrix ι Unit ℂ) (D : Matrix ι ι ℂ) :
    rowBlock (fromBlocks A B C D) = fun j ↦ B () j :=
  rfl

@[simp]
theorem subBlock_fromBlocks (A : Matrix Unit Unit ℂ) (B : Matrix Unit ι ℂ)
    (C : Matrix ι Unit ℂ) (D : Matrix ι ι ℂ) :
    subBlock (fromBlocks A B C D) = D :=
  rfl

/-- If `S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ` is symmetric (`Sᵀ = S`), then `rowBlock S = colBlock S`.
-/
theorem rowBlock_eq_colBlock {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hS : Sᵀ = S) :
    rowBlock S = colBlock S := by
  ext i
  exact congrFun (congrFun hS (Sum.inr i)) (Sum.inl ())

/-- For a unitary symmetric matrix on `Unit ⊕ ι`, `rowBlock S = colBlock S`. -/
theorem IsUnitarySymm.rowBlock_eq_colBlock [Fintype ι] [DecidableEq ι]
    {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hS : IsUnitarySymm S) :
    rowBlock S = colBlock S :=
  PaperLib.Matrix.rowBlock_eq_colBlock hS.transpose_eq

/-- Block decomposition of a matrix on `Unit ⊕ ι` via `Matrix.fromBlocks`. -/
theorem eq_fromBlocks (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :
    S = fromBlocks (Matrix.of fun _ _ ↦ S (Sum.inl ()) (Sum.inl ()))
      (Matrix.of fun _ j ↦ rowBlock S j) (Matrix.of fun i _ ↦ colBlock S i) (subBlock S) := by
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> rfl

/-- Symmetric block decomposition of a matrix on `Unit ⊕ ι` when `Sᵀ = S`. -/
theorem eq_fromBlocks_of_transpose_eq {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hS : Sᵀ = S) :
    S = fromBlocks (Matrix.of fun _ _ ↦ S (Sum.inl ()) (Sum.inl ()))
      (Matrix.of fun _ j ↦ colBlock S j) (Matrix.of fun i _ ↦ colBlock S i) (subBlock S) := by
  have h := eq_fromBlocks S
  rwa [rowBlock_eq_colBlock hS] at h

/-- Symmetric block decomposition of a unitary symmetric matrix on `Unit ⊕ ι`. -/
theorem IsUnitarySymm.eq_fromBlocks [Fintype ι] [DecidableEq ι]
    {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hS : IsUnitarySymm S) :
    S = fromBlocks (Matrix.of fun _ _ ↦ S (Sum.inl ()) (Sum.inl ()))
      (Matrix.of fun _ j ↦ colBlock S j) (Matrix.of fun i _ ↦ colBlock S i) (subBlock S) :=
  eq_fromBlocks_of_transpose_eq hS.transpose_eq

end Basic

section UnitaryBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_sq_add_norm_sq_split {a b c : ℝ} (habc : a ^ 2 + b ^ 2 = c ^ 2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : b ≤ c := by
  rw [← sq_le_sq₀ hb hc]
  nlinarith [sq_nonneg a]

private lemma norm_toLp_le_one_of_sq_add {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (hb : 0 ≤ b) :
    b ≤ 1 :=
  norm_sq_add_norm_sq_split (by simpa only [one_pow] using h) hb zero_le_one

/-- First-column unit-norm identity on `Unit ⊕ ι` for a unitary symmetric matrix:
`‖S (Sum.inl ()) (Sum.inl ())‖ ^ 2 + ∑ i, ‖colBlock S i‖ ^ 2 = 1`. -/
theorem IsUnitarySymm.norm_sq_add_sum_norm_sq_colBlock {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ}
    (hS : IsUnitarySymm S) :
    ‖S (Sum.inl ()) (Sum.inl ())‖ ^ 2 + ∑ i : ι, ‖colBlock S i‖ ^ 2 = 1 := by
  let U : unitaryGroup (Unit ⊕ ι) ℂ := ⟨S, hS.mem_unitaryGroup⟩
  let e₀ : EuclideanSpace ℂ (Unit ⊕ ι) := EuclideanSpace.single (Sum.inl ()) 1
  have hnorm : ‖UnitaryGroup.toLinearIsometryEquiv U e₀‖ ^ 2 = ‖e₀‖ ^ 2 := by
    rw [(UnitaryGroup.toLinearIsometryEquiv U).norm_map]
  have he₀ : ‖e₀‖ ^ 2 = 1 := by
    simp [e₀, EuclideanSpace.single]
  rw [UnitaryGroup.toLinearIsometryEquiv_single, he₀, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_unique] at hnorm
  simpa [PiLp.toLp_apply, colBlock_apply] using hnorm

/-- The off-diagonal column block of a unitary symmetric matrix on `Unit ⊕ ι` has Euclidean norm
at most `1`. -/
theorem IsUnitarySymm.norm_colBlock_le_one {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ}
    (hS : IsUnitarySymm S) :
    ‖WithLp.toLp 2 (colBlock S)‖ ≤ 1 := by
  have hsq : ‖S (Sum.inl ()) (Sum.inl ())‖ ^ 2 + ‖WithLp.toLp 2 (colBlock S)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [PiLp.toLp_apply] using hS.norm_sq_add_sum_norm_sq_colBlock
  exact norm_toLp_le_one_of_sq_add hsq (norm_nonneg _)

/-- Energy identity for vectors extended by zero in the `Unit` coordinate under a unitary
symmetric matrix on `Unit ⊕ ι`:
`‖colBlock S ⬝ᵥ x.ofLp‖ ^ 2 + ‖WithLp.toLp 2 (subBlock S *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem IsUnitarySymm.norm_dotProduct_colBlock_sq_add_norm_subBlock_mulVec_sq
    {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hS : IsUnitarySymm S) (x : EuclideanSpace ℂ ι) :
    ‖colBlock S ⬝ᵥ x.ofLp‖ ^ 2 + ‖WithLp.toLp 2 (subBlock S *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
  let v : EuclideanSpace ℂ (Unit ⊕ ι) := WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) x.ofLp)
  have hnorm : ‖toEuclideanLin S v‖ ^ 2 = ‖v‖ ^ 2 := hS.norm_sq_toEuclideanLin v
  have hv_norm : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_unique]
    simp [v]
  have hval_inl : toEuclideanLin S v (Sum.inl ()) = colBlock S ⬝ᵥ x.ofLp := by
    rw [← PaperLib.Matrix.rowBlock_eq_colBlock hS.transpose_eq]
    simp [v, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, rowBlock_apply]
  have hval_inr (i : ι) : toEuclideanLin S v (Sum.inr i) = (subBlock S *ᵥ x.ofLp) i := by
    simp [v, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, subBlock_apply]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique, hv_norm] at hnorm
  have hsum : ∑ i : ι, ‖(subBlock S *ᵥ x.ofLp) i‖ ^ 2 =
      ‖WithLp.toLp 2 (subBlock S *ᵥ x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  simpa [hval_inl, hval_inr, hsum] using hnorm

/-- The principal submatrix `subBlock S` of a unitary symmetric matrix on `Unit ⊕ ι` is a
contraction on `EuclideanSpace ℂ ι`. -/
theorem IsUnitarySymm.norm_subBlock_mulVec_le {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ}
    (hS : IsUnitarySymm S) (x : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (subBlock S *ᵥ x.ofLp)‖ ≤ ‖x‖ :=
  norm_sq_add_norm_sq_split (hS.norm_dotProduct_colBlock_sq_add_norm_subBlock_mulVec_sq x)
    (norm_nonneg _) (norm_nonneg _)

/-- Pairing with `colBlock S` is contractive on `EuclideanSpace ℂ ι`. -/
theorem IsUnitarySymm.norm_dotProduct_colBlock_le {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ}
    (hS : IsUnitarySymm S) (x : EuclideanSpace ℂ ι) :
    ‖colBlock S ⬝ᵥ x.ofLp‖ ≤ ‖x‖ := by
  have h := hS.norm_dotProduct_colBlock_sq_add_norm_subBlock_mulVec_sq x
  rw [add_comm] at h
  exact norm_sq_add_norm_sq_split h (norm_nonneg _) (norm_nonneg _)

end UnitaryBounds

end UnitSumBlock

section FinSuccBlock

variable {N : ℕ}

/-- The `(0, 0)` entry of a `(N + 1) × (N + 1)` complex matrix. -/
@[expose]
def headEntry (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : ℂ :=
  S 0 0

/-- Evaluation of `PaperLib.Matrix.headEntry`. -/
theorem headEntry_apply (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    headEntry S = S 0 0 :=
  rfl

@[simp]
theorem headEntry_one : headEntry (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = 1 :=
  rfl

@[simp]
theorem headEntry_transpose (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    headEntry Sᵀ = headEntry S :=
  rfl

/-- The strictly sub-diagonal column vector `(S i.succ 0)_{i : Fin N}` in
`EuclideanSpace ℂ (Fin N)`. -/
@[expose]
def tailCol (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ S i.succ 0)

/-- Coordinate evaluation of `PaperLib.Matrix.tailCol`. -/
@[simp]
theorem tailCol_apply (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (i : Fin N) :
    tailCol S i = S i.succ 0 :=
  rfl

@[simp]
theorem tailCol_one : tailCol (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = 0 := by
  ext i
  simp [tailCol_apply, Fin.succ_ne_zero]

/-- The trailing `N × N` principal submatrix `S.submatrix Fin.succ Fin.succ`. -/
@[expose]
def tailBlock (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  S.submatrix Fin.succ Fin.succ

/-- Entrywise evaluation of `PaperLib.Matrix.tailBlock`. -/
@[simp]
theorem tailBlock_apply (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (i j : Fin N) :
    tailBlock S i j = S i.succ j.succ :=
  rfl

@[simp]
theorem tailBlock_one : tailBlock (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = 1 := by
  ext i j
  simp [tailBlock_apply, Matrix.one_apply]

/-- Isometric zero-prepended augmentation of `h : EuclideanSpace ℂ (Fin N)` into
`EuclideanSpace ℂ (Fin (N + 1))`. -/
@[expose]
def augVec (h : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 h.ofLp)

/-- Unwrapping `WithLp.ofLp` from `PaperLib.Matrix.augVec`. -/
theorem ofLp_augVec (h : EuclideanSpace ℂ (Fin N)) : (augVec h).ofLp = Fin.cons 0 h.ofLp :=
  rfl

/-- The `0`-th coordinate of `PaperLib.Matrix.augVec h` is `0`. -/
@[simp]
theorem augVec_zero (h : EuclideanSpace ℂ (Fin N)) : augVec h 0 = 0 :=
  rfl

/-- The `i.succ`-th coordinate of `PaperLib.Matrix.augVec h` is `h i`. -/
@[simp]
theorem augVec_succ (h : EuclideanSpace ℂ (Fin N)) (i : Fin N) : augVec h i.succ = h i :=
  rfl

/-- Augmenting the zero vector gives zero. -/
@[simp]
theorem augVec_zero_eq : augVec (0 : EuclideanSpace ℂ (Fin N)) = 0 := by
  ext k
  refine Fin.cases rfl (fun _ ↦ rfl) k

/-- `PaperLib.Matrix.augVec` is additive. -/
@[simp]
theorem augVec_add (h₁ h₂ : EuclideanSpace ℂ (Fin N)) :
    augVec (h₁ + h₂) = augVec h₁ + augVec h₂ := by
  ext k
  refine Fin.cases ?_ (fun _ ↦ rfl) k
  simp

/-- `PaperLib.Matrix.augVec` commutes with negation. -/
@[simp]
theorem augVec_neg (h : EuclideanSpace ℂ (Fin N)) : augVec (-h) = -augVec h := by
  ext k
  refine Fin.cases ?_ (fun _ ↦ rfl) k
  simp

/-- `PaperLib.Matrix.augVec` is `ℂ`-homogeneous. -/
@[simp]
theorem augVec_smul (c : ℂ) (h : EuclideanSpace ℂ (Fin N)) : augVec (c • h) = c • augVec h := by
  ext k
  refine Fin.cases ?_ (fun _ ↦ rfl) k
  simp

/-- Inner product of `PaperLib.Matrix.augVec h` on the left with any vector in
`EuclideanSpace ℂ (Fin (N + 1))`. -/
theorem inner_augVec_left (h : EuclideanSpace ℂ (Fin N))
    (v : EuclideanSpace ℂ (Fin (N + 1))) :
    ⟪augVec h, v⟫_ℂ = ⟪h, WithLp.toLp 2 (fun i ↦ v i.succ)⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

/-- Inner product of any vector in `EuclideanSpace ℂ (Fin (N + 1))` with
`PaperLib.Matrix.augVec h` on the right. -/
theorem inner_augVec_right (v : EuclideanSpace ℂ (Fin (N + 1)))
    (h : EuclideanSpace ℂ (Fin N)) :
    ⟪v, augVec h⟫_ℂ = ⟪WithLp.toLp 2 (fun i ↦ v i.succ), h⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

/-- `PaperLib.Matrix.augVec` preserves Euclidean inner products. -/
@[simp]
theorem inner_augVec_augVec (h₁ h₂ : EuclideanSpace ℂ (Fin N)) :
    ⟪augVec h₁, augVec h₂⟫_ℂ = ⟪h₁, h₂⟫_ℂ := by
  simp [inner_augVec_left]

/-- Dot product with `PaperLib.Matrix.augVec h` on the left. -/
theorem dotProduct_augVec_left (h : EuclideanSpace ℂ (Fin N)) (v : Fin (N + 1) → ℂ) :
    (augVec h).ofLp ⬝ᵥ v = h.ofLp ⬝ᵥ (v ∘ Fin.succ) := by
  simp [dotProduct, Fin.sum_univ_succ, ofLp_augVec]

/-- Dot product with `PaperLib.Matrix.augVec h` on the right. -/
theorem dotProduct_augVec_right (v : Fin (N + 1) → ℂ) (h : EuclideanSpace ℂ (Fin N)) :
    v ⬝ᵥ (augVec h).ofLp = (v ∘ Fin.succ) ⬝ᵥ h.ofLp := by
  simp [dotProduct, Fin.sum_univ_succ, ofLp_augVec]

/-- `PaperLib.Matrix.augVec` preserves bilinear dot products. -/
@[simp]
theorem dotProduct_augVec_augVec (h₁ h₂ : EuclideanSpace ℂ (Fin N)) :
    (augVec h₁).ofLp ⬝ᵥ (augVec h₂).ofLp = h₁.ofLp ⬝ᵥ h₂.ofLp := by
  rw [dotProduct_augVec_left]
  rfl

/-- `PaperLib.Matrix.augVec` is norm-preserving: `‖augVec h‖ = ‖h‖`. -/
@[simp]
theorem norm_augVec (h : EuclideanSpace ℂ (Fin N)) : ‖augVec h‖ = ‖h‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp

/-- The `0`-th entry of `S *ᵥ (augVec h).ofLp` is the dot product of the `(0, 1..N)` row of `S`
with `h`. -/
theorem mulVec_augVec_zero (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) :
    (S *ᵥ (augVec h).ofLp) 0 = (fun j ↦ S 0 j.succ) ⬝ᵥ h.ofLp := by
  simpa [mulVec, Function.comp_def] using dotProduct_augVec_right (S 0) h

/-- The `i.succ`-th entry of `S *ᵥ (augVec h).ofLp` is `(tailBlock S *ᵥ h.ofLp) i`. -/
theorem mulVec_augVec_succ (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (S *ᵥ (augVec h).ofLp) i.succ = (tailBlock S *ᵥ h.ofLp) i := by
  simpa [mulVec, tailBlock_apply, Function.comp_def] using dotProduct_augVec_right (S i.succ) h

/-- For a unitary symmetric matrix `S`, the `0`-th entry of `S *ᵥ (augVec h).ofLp` is
`tailCol S ⬝ᵥ h.ofLp`. -/
theorem IsUnitarySymm.mulVec_augVec_zero {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : IsUnitarySymm S) (h : EuclideanSpace ℂ (Fin N)) :
    (S *ᵥ (augVec h).ofLp) 0 = tailCol S ⬝ᵥ h.ofLp := by
  rw [PaperLib.Matrix.mulVec_augVec_zero]
  refine congrArg (· ⬝ᵥ h.ofLp) (funext fun j ↦ ?_)
  exact congrFun (congrFun hS.transpose_eq j.succ) 0

/-- First-column unit-norm identity on `Fin (N + 1)` for a unitary symmetric matrix:
`‖headEntry S‖ ^ 2 + ‖tailCol S‖ ^ 2 = 1`. -/
theorem IsUnitarySymm.norm_sq_headEntry_add_norm_sq_tailCol
    {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hS : IsUnitarySymm S) :
    ‖headEntry S‖ ^ 2 + ‖tailCol S‖ ^ 2 = 1 := by
  let U : unitaryGroup (Fin (N + 1)) ℂ := ⟨S, hS.mem_unitaryGroup⟩
  let e₀ : EuclideanSpace ℂ (Fin (N + 1)) := EuclideanSpace.single 0 1
  have hnorm : ‖UnitaryGroup.toLinearIsometryEquiv U e₀‖ ^ 2 = ‖e₀‖ ^ 2 := by
    rw [(UnitaryGroup.toLinearIsometryEquiv U).norm_map]
  have he₀ : ‖e₀‖ ^ 2 = 1 := by
    simp [e₀, EuclideanSpace.single]
  rw [UnitaryGroup.toLinearIsometryEquiv_single, he₀, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ] at hnorm
  simp only [U, col_apply] at hnorm
  change ‖headEntry S‖ ^ 2 + ∑ i : Fin N, ‖tailCol S i‖ ^ 2 = 1 at hnorm
  rwa [← EuclideanSpace.norm_sq_eq (tailCol S)] at hnorm

/-- The `(0, 0)` entry `headEntry S` of a unitary symmetric matrix has norm at most `1`. -/
theorem IsUnitarySymm.norm_headEntry_le_one {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : IsUnitarySymm S) : ‖headEntry S‖ ≤ 1 := by
  have h := hS.norm_sq_headEntry_add_norm_sq_tailCol
  rw [add_comm] at h
  exact norm_toLp_le_one_of_sq_add h (norm_nonneg _)

/-- The strictly sub-diagonal column `tailCol S` of a unitary symmetric matrix has Euclidean norm
at most `1`. -/
theorem IsUnitarySymm.norm_tailCol_le_one {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : IsUnitarySymm S) : ‖tailCol S‖ ≤ 1 :=
  norm_toLp_le_one_of_sq_add hS.norm_sq_headEntry_add_norm_sq_tailCol (norm_nonneg _)

/-- Energy identity for `augVec x` under a unitary symmetric matrix on `Fin (N + 1)`:
`‖tailCol S ⬝ᵥ x.ofLp‖ ^ 2 + ‖WithLp.toLp 2 (tailBlock S *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem IsUnitarySymm.norm_dotProduct_tailCol_sq_add_norm_tailBlock_mulVec_sq
    {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hS : IsUnitarySymm S)
    (x : EuclideanSpace ℂ (Fin N)) :
    ‖tailCol S ⬝ᵥ x.ofLp‖ ^ 2 + ‖WithLp.toLp 2 (tailBlock S *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
  have hnorm : ‖toEuclideanLin S (augVec x)‖ ^ 2 = ‖augVec x‖ ^ 2 :=
    hS.norm_sq_toEuclideanLin (augVec x)
  rw [norm_augVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hnorm
  have hzero : toEuclideanLin S (augVec x) 0 = tailCol S ⬝ᵥ x.ofLp := by
    simpa [toLpLin_apply] using hS.mulVec_augVec_zero x
  have hsucc (i : Fin N) : toEuclideanLin S (augVec x) i.succ = (tailBlock S *ᵥ x.ofLp) i := by
    simpa [toLpLin_apply] using mulVec_augVec_succ S x i
  have htail : ∑ i : Fin N, ‖(tailBlock S *ᵥ x.ofLp) i‖ ^ 2 =
      ‖WithLp.toLp 2 (tailBlock S *ᵥ x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  simpa [hzero, hsucc, htail] using hnorm

/-- The trailing `N × N` block `tailBlock S` of a unitary symmetric matrix on `Fin (N + 1)` is a
contraction on `EuclideanSpace ℂ (Fin N)`. -/
theorem IsUnitarySymm.norm_tailBlock_mulVec_le {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : IsUnitarySymm S) (x : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (tailBlock S *ᵥ x.ofLp)‖ ≤ ‖x‖ :=
  norm_sq_add_norm_sq_split (hS.norm_dotProduct_tailCol_sq_add_norm_tailBlock_mulVec_sq x)
    (norm_nonneg _) (norm_nonneg _)

/-- Pairing with `tailCol S` is contractive on `EuclideanSpace ℂ (Fin N)`. -/
theorem IsUnitarySymm.norm_dotProduct_tailCol_le {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : IsUnitarySymm S) (x : EuclideanSpace ℂ (Fin N)) :
    ‖tailCol S ⬝ᵥ x.ofLp‖ ≤ ‖x‖ := by
  have h := hS.norm_dotProduct_tailCol_sq_add_norm_tailBlock_mulVec_sq x
  rw [add_comm] at h
  exact norm_sq_add_norm_sq_split h (norm_nonneg _) (norm_nonneg _)

end FinSuccBlock

/-! ### 3. Non-Vacuity and Sharpness Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: a nontrivial non-diagonal complex unitary symmetric matrix
exists. -/
private theorem exists_isUnitarySymm_witness_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnitarySymm S ∧ S 0 1 ≠ 0 := by
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I; (4 / 5 : ℂ) * Complex.I, (3 / 5 : ℂ)]
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [S, Complex.I_ne_zero]

/-- Sharpness witness on `Fin 2`: a complex symmetric matrix need not be unitary. -/
theorem exists_symm_not_unitary_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, Sᵀ = S ∧ ¬ S ∈ unitaryGroup (Fin 2) ℂ := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1]
  refine ⟨S, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro hU
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
    have h00 := congrFun (congrFun hU 0) 0
    simp [S, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Sharpness witness on `Fin 2`: a complex unitary matrix need not be symmetric. -/
theorem exists_unitary_not_symm_fin_two :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ ∧ Uᵀ ≠ U := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  refine ⟨U, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hT
    have h01 := congrFun (congrFun hT 0) 1
    simp [U] at h01
    norm_num at h01

/-- Non-vacuity witness on `Fin 3`: a complex unitary symmetric matrix with nonzero `headEntry`,
nonzero `tailCol`, and non-diagonal `tailBlock` exists. -/
private theorem exists_isUnitarySymm_witness_fin_three :
    ∃ S : Matrix (Fin 3) (Fin 3) ℂ,
      IsUnitarySymm S ∧ headEntry S ≠ 0 ∧ tailCol S ≠ 0 ∧ tailBlock S 0 1 ≠ 0 := by
  let S : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(1 / 3 : ℂ), (2 / 3 : ℂ) * Complex.I, (2 / 3 : ℂ);
       (2 / 3 : ℂ) * Complex.I, -(1 / 3 : ℂ), -(2 / 3 : ℂ) * Complex.I;
       (2 / 3 : ℂ), -(2 / 3 : ℂ) * Complex.I, (1 / 3 : ℂ)]
  refine ⟨S, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [S, headEntry_apply]
  · intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    simp [S, tailCol_apply] at h1
  · simp [S, tailBlock_apply, Complex.I_ne_zero]

end Witnesses

end PaperLib.Matrix
