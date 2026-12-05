module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.Matrix.Drazin
public import PaperLib.LinearAlgebra.Quaternion.MoorePenrose

/-!
# Similarity Equivariance, Block Drazin Formulas, and Quaternionic Core–Nilpotent Decomposition

This module develops inverse-unit-conjugation and core–nilpotent similarity equivariance,
closed-form Drazin inverses for Jordan blocks and block-diagonal matrices over semirings and
division rings, universal Drazin invertibility and rank-stabilization index characterizations for
square quaternion matrices `Matrix n n ℍ[ℝ]` via symplectic intertwining of `Matrix.quatToComplex`,
and the quaternionic core–nilpotent decomposition together with the Fitting core–nilpotent block
diagonalization. All declarations are proved under standard Lean axioms.

## Main declarations

- `Matrix.drazinInverse_inv_units_conj`, `Matrix.drazinIndex_inv_units_conj`,
  `Matrix.IsSimilar.drazinIndex_eq`, `Matrix.IsSimilar.isDrazinInvertible_iff`,
  `Matrix.corePart_units_conj`, `Matrix.corePart_inv_units_conj`,
  `Matrix.nilpotentPart_units_conj`, `Matrix.nilpotentPart_inv_units_conj`: inverse
  unit-conjugation and similarity equivariance of Drazin data, core parts, and nilpotent parts
  (building on `Matrix.Drazin`).
- `Matrix.upperJordanBlock_zero_pow_self`, `Matrix.drazinInverse_upperJordanBlock_zero`,
  `Matrix.isUnit_upperJordanBlock_of_ne_zero`, `Matrix.drazinInverse_upperJordanBlock_of_ne_zero`,
  `Matrix.isDrazinInvertible_sigmaBlockDiag`, `Matrix.drazinInverse_sigmaBlockDiag`,
  `Matrix.drazinIndex_sigmaBlockDiag`, `Matrix.drazinInverse_jordanNormalMatrix`,
  `Matrix.isDrazinInvertible_fromBlocks_isUnit_nilpotent`,
  `Matrix.drazinInverse_fromBlocks_isUnit_nilpotent`: Jordan-block, block-diagonal, and `2 × 2`
  core–nilpotent block Drazin formulas.
- `Matrix.drazinInverse_quatToComplex_mem_range`, `Matrix.isDrazinInvertible_quaternion`,
  `Matrix.isDrazinInverseOf_drazinInverse_quaternion`, `Matrix.quatToComplex_drazinInverse`,
  `Matrix.drazinIndex_quatToComplex`, `Matrix.drazinIndex_quaternion_le_iff_divRingRank_pow_eq`,
  `Matrix.drazinIndex_quaternion_le_iff_quatRank_pow_eq`,
  `Matrix.isLeast_drazinIndex_divRingRank_pow_eq`, `Matrix.isLeast_drazinIndex_quatRank_pow_eq`,
  `Matrix.drazinIndex_quaternion_le_card`,
  `Matrix.isGroupInvertible_quaternion_iff_drazinIndex_le_one`,
  `Matrix.drazinIndex_quaternion_eq_zero_iff_isUnit`: universal quaternionic Drazin invertibility
  and rank-stabilization index theory.
- `Matrix.quatToComplex_corePart`, `Matrix.quatToComplex_nilpotentPart`,
  `Matrix.corePart_add_nilpotentPart_quaternion`, `Matrix.corePart_mul_nilpotentPart_quaternion`,
  `Matrix.nilpotentPart_mul_corePart_quaternion`, `Matrix.isGroupInvertible_corePart_quaternion`,
  `Matrix.drazinInverse_corePart_quaternion`, `Matrix.nilpotentPart_pow_drazinIndex_quaternion`,
  `Matrix.isNilpotent_nilpotentPart_quaternion`, `Matrix.exists_quatCoreNilpotentBlockDecomp`,
  `Matrix.exists_quatCoreNilpotent_fin_three_index_two_witness`: quaternionic core–nilpotent
  splitting, Fitting block diagonalization, and a noncommutative `3 × 3` index-`2` witness.
-/

public section

namespace Matrix

open PaperLib.Matrix (corePart corePart_def nilpotentPart nilpotentPart_def
  isDrazinInverseOf_drazinInverse drazinIndex_le_iff_rank_pow_eq corePart_mul_nilpotentPart
  nilpotentPart_mul_corePart commute_corePart_drazinInverse drazinInverse_mul_corePart
  corePart_mul_drazinInverse_mul_corePart nilpotentPart_pow_eq_zero_of_le
  eq_corePart_and_nilpotentPart_of_decomp)

open scoped Quaternion

/-! ### 1. Similarity equivariance and Jordan / block-diagonal Drazin formulas -/

section UnitsConjSemiring

variable {n R : Type*} [Semiring R] [Fintype n] [DecidableEq n]

private def unitsConjRingEquiv (P : (Matrix n n R)ˣ) : Matrix n n R ≃+* Matrix n n R where
  toFun M := P.val * M * (↑P⁻¹ : Matrix n n R)
  invFun M := (↑P⁻¹ : Matrix n n R) * M * P.val
  left_inv M := by
    calc (↑P⁻¹ : Matrix n n R) * (P.val * M * (↑P⁻¹ : Matrix n n R)) * P.val
        = ((↑P⁻¹ : Matrix n n R) * P.val) * M * ((↑P⁻¹ : Matrix n n R) * P.val) := by
            simp only [Matrix.mul_assoc]
      _ = M := by rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    calc P.val * ((↑P⁻¹ : Matrix n n R) * M * P.val) * (↑P⁻¹ : Matrix n n R)
        = (P.val * (↑P⁻¹ : Matrix n n R)) * M * (P.val * (↑P⁻¹ : Matrix n n R)) := by
            simp only [Matrix.mul_assoc]
      _ = M := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  map_mul' M N := by
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc (↑P⁻¹ : Matrix n n R) P.val (N * (↑P⁻¹ : Matrix n n R)),
      Units.inv_mul, Matrix.one_mul]
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]

/-- Inverse unit conjugation commutes with `drazinInverse`. -/
theorem drazinInverse_inv_units_conj (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    drazinInverse ((↑P⁻¹ : Matrix n n R) * A * P.val) =
      (↑P⁻¹ : Matrix n n R) * drazinInverse A * P.val :=
  ((unitsConjRingEquiv P).symm.map_drazinInverse A).symm

/-- Inverse unit conjugation preserves `drazinIndex`. -/
@[simp]
theorem drazinIndex_inv_units_conj (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    drazinIndex ((↑P⁻¹ : Matrix n n R) * A * P.val) = drazinIndex A :=
  (unitsConjRingEquiv P).symm.drazinIndex_apply A

/-- Similar matrices over a semiring have equal `drazinIndex`. -/
theorem IsSimilar.drazinIndex_eq {A B : Matrix n n R} (h : IsSimilar A B) :
    drazinIndex A = drazinIndex B := by
  obtain ⟨P, rfl⟩ := h
  exact (drazinIndex_units_conj P A).symm

/-- Similar matrices over a semiring are simultaneously Drazin invertible. -/
theorem IsSimilar.isDrazinInvertible_iff {A B : Matrix n n R} (h : IsSimilar A B) :
    IsDrazinInvertible A ↔ IsDrazinInvertible B := by
  obtain ⟨P, rfl⟩ := h
  exact (isDrazinInvertible_conj_iff P A).symm

/-- Unit conjugation commutes with `PaperLib.Matrix.corePart`. -/
theorem corePart_units_conj (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    corePart (P.val * A * (↑P⁻¹ : Matrix n n R)) =
      P.val * corePart A * (↑P⁻¹ : Matrix n n R) := by
  change corePart (unitsConjRingEquiv P A) = unitsConjRingEquiv P (corePart A)
  rw [corePart_def, corePart_def, map_mul, map_mul, ← (unitsConjRingEquiv P).map_drazinInverse A]

/-- Inverse unit conjugation commutes with `PaperLib.Matrix.corePart`. -/
theorem corePart_inv_units_conj (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    corePart ((↑P⁻¹ : Matrix n n R) * A * P.val) =
      (↑P⁻¹ : Matrix n n R) * corePart A * P.val := by
  change corePart ((unitsConjRingEquiv P).symm A) = (unitsConjRingEquiv P).symm (corePart A)
  rw [corePart_def, corePart_def, map_mul, map_mul,
    ← (unitsConjRingEquiv P).symm.map_drazinInverse A]

end UnitsConjSemiring

section UnitsConjRing

variable {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]

/-- Unit conjugation commutes with `PaperLib.Matrix.nilpotentPart`. -/
theorem nilpotentPart_units_conj (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    nilpotentPart (P.val * A * (↑P⁻¹ : Matrix n n R)) =
      P.val * nilpotentPart A * (↑P⁻¹ : Matrix n n R) := by
  change nilpotentPart (unitsConjRingEquiv P A) = unitsConjRingEquiv P (nilpotentPart A)
  rw [nilpotentPart_def, nilpotentPart_def, map_sub]
  congr 1
  exact corePart_units_conj P A

/-- Inverse unit conjugation commutes with `PaperLib.Matrix.nilpotentPart`. -/
theorem nilpotentPart_inv_units_conj (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    nilpotentPart ((↑P⁻¹ : Matrix n n R) * A * P.val) =
      (↑P⁻¹ : Matrix n n R) * nilpotentPart A * P.val := by
  change nilpotentPart ((unitsConjRingEquiv P).symm A) =
    (unitsConjRingEquiv P).symm (nilpotentPart A)
  rw [nilpotentPart_def, nilpotentPart_def, map_sub]
  congr 1
  exact corePart_inv_units_conj P A

end UnitsConjRing

section JordanBlockDrazin

/-- The `r × r` zero-eigenvalue upper Jordan block satisfies `upperJordanBlock r 0 ^ r = 0`. -/
theorem upperJordanBlock_zero_pow_self {R : Type*} [Semiring R] (r : ℕ) :
    (upperJordanBlock r (0 : R)) ^ r = 0 := by
  rw [upperJordanBlock_zero, PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero]

/-- The Drazin inverse of the nilpotent Jordan block `upperJordanBlock r 0` is `0`. -/
theorem drazinInverse_upperJordanBlock_zero {R : Type*} [Semiring R] (r : ℕ) :
    drazinInverse (upperJordanBlock r (0 : R)) = 0 :=
  drazinInverse_of_isNilpotent ⟨r, upperJordanBlock_zero_pow_self r⟩

/-- The `r × r` superdiagonal shift matrix has Drazin inverse `0` over any semiring. -/
@[simp]
theorem drazinInverse_superdiagonalShift {R : Type*} [Semiring R] (r : ℕ) :
    drazinInverse (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) R) = 0 :=
  drazinInverse_of_isNilpotent (PaperLib.Matrix.isNilpotent_superdiagonalShift r)

/-- Over any nontrivial semiring `R`, the zero-eigenvalue Jordan block `upperJordanBlock r 0` has
exact Drazin index `r`. -/
theorem drazinIndex_upperJordanBlock_zero {R : Type*} [Semiring R] [Nontrivial R] (r : ℕ) :
    drazinIndex (upperJordanBlock r (0 : R)) = r := by
  cases r with
  | zero =>
    have hu : IsUnit (upperJordanBlock 0 (0 : R)) :=
      ⟨⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩, Subsingleton.elim _ _⟩
    exact hu.drazinIndex_eq_zero
  | succ m =>
    refine le_antisymm
      (IsDrazinInverseOf.zero_of_pow_eq_zero
        (upperJordanBlock_zero_pow_self (m + 1))).drazinIndex_le ?_
    by_contra! hlt
    have hnil : IsNilpotent (upperJordanBlock (m + 1) (0 : R)) :=
      ⟨m + 1, upperJordanBlock_zero_pow_self (m + 1)⟩
    obtain ⟨X, hX⟩ :=
      hnil.isDrazinInvertible.exists_isDrazinInverseOf_drazinIndex
    have hX0 : X = 0 := hX.eq_drazinInverse.trans (drazinInverse_upperJordanBlock_zero (m + 1))
    have hk : (upperJordanBlock (m + 1) (0 : R)) ^ drazinIndex (upperJordanBlock (m + 1) (0 : R)) =
        0 := by
      have hpow := hX.pow_mul_self
      rw [hX0, Matrix.mul_zero, Matrix.zero_mul] at hpow
      exact hpow.symm
    rw [upperJordanBlock_zero] at hk
    have h0k := congrFun (congrFun hk ⟨0, Nat.succ_pos m⟩)
      ⟨drazinIndex (upperJordanBlock (m + 1) (0 : R)), hlt⟩
    rw [PaperLib.Matrix.superdiagonalShift_pow_apply, Matrix.zero_apply] at h0k
    simp at h0k

section DivisionRingJordan

variable {D : Type*} [DivisionRing D]

private lemma upperJordanBlock_eq_scalar_mul (r : ℕ) {μ : D} (hμ : μ ≠ 0) :
    upperJordanBlock r μ =
      Matrix.scalar (Fin r) μ *
        (1 + μ⁻¹ • (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) D)) := by
  rw [upperJordanBlock_def, Matrix.mul_add, Matrix.mul_one]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.scalar_apply]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]

private noncomputable def upperJordanBlockUnit (r : ℕ) {μ : D} (hμ : μ ≠ 0) :
    (Matrix (Fin r) (Fin r) D)ˣ where
  val := upperJordanBlock r μ
  inv := PaperLib.Matrix.superdiagonalShiftInv r μ⁻¹ * Matrix.scalar (Fin r) μ⁻¹
  val_inv := by
    rw [upperJordanBlock_eq_scalar_mul r hμ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 + μ⁻¹ • (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) D)),
      PaperLib.Matrix.one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv, Matrix.one_mul]
    change Matrix.scalar (Fin r) μ * Matrix.scalar (Fin r) μ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hμ, map_one]
  inv_val := by
    rw [upperJordanBlock_eq_scalar_mul r hμ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.scalar (Fin r) μ⁻¹),
      show Matrix.scalar (Fin r) μ⁻¹ * Matrix.scalar (Fin r) μ = (1 : Matrix (Fin r) (Fin r) D) by
        rw [← map_mul, inv_mul_cancel₀ hμ, map_one],
      Matrix.one_mul, PaperLib.Matrix.superdiagonalShiftInv_mul_one_add_smul_superdiagonalShift]

/-- Over any division ring `D`, `upperJordanBlock r μ` is a unit whenever `μ ≠ 0`. -/
theorem isUnit_upperJordanBlock_of_ne_zero (r : ℕ) {μ : D} (hμ : μ ≠ 0) :
    IsUnit (upperJordanBlock r μ) :=
  ⟨upperJordanBlockUnit r hμ, rfl⟩

/-- Over any division ring `D`, the Drazin inverse of `upperJordanBlock r μ` for `μ ≠ 0` equals
`PaperLib.Matrix.superdiagonalShiftInv r μ⁻¹ * Matrix.scalar (Fin r) μ⁻¹`. -/
theorem drazinInverse_upperJordanBlock_of_ne_zero (r : ℕ) {μ : D} (hμ : μ ≠ 0) :
    drazinInverse (upperJordanBlock r μ) =
      PaperLib.Matrix.superdiagonalShiftInv r μ⁻¹ * Matrix.scalar (Fin r) μ⁻¹ := by
  have hu : IsUnit (upperJordanBlock r μ) := isUnit_upperJordanBlock_of_ne_zero r hμ
  rw [drazinInverse_of_isUnit hu]
  have hunit : hu.unit = upperJordanBlockUnit r hμ := Units.ext hu.unit_spec
  rw [hunit]
  rfl

/-- Entrywise formula for `drazinInverse (upperJordanBlock r μ)` over a division ring `D` when
`μ ≠ 0`: `(i, j)` entry equals `(-1) ^ (j - i) * μ⁻¹ ^ (j - i + 1)` for `i ≤ j` and `0`
otherwise. -/
theorem drazinInverse_upperJordanBlock_of_ne_zero_apply (r : ℕ) {μ : D} (hμ : μ ≠ 0)
    (i j : Fin r) :
    drazinInverse (upperJordanBlock r μ) i j =
      if (i : ℕ) ≤ j then (-1 : D) ^ ((j : ℕ) - i) * μ⁻¹ ^ ((j : ℕ) - i + 1) else 0 := by
  rw [drazinInverse_upperJordanBlock_of_ne_zero r hμ]
  change (PaperLib.Matrix.superdiagonalShiftInv r μ⁻¹ *
      Matrix.diagonal (fun _ : Fin r ↦ μ⁻¹)) i j = _
  rw [Matrix.mul_diagonal, PaperLib.Matrix.superdiagonalShiftInv_apply]
  split_ifs with hij
  · rw [neg_eq_neg_one_mul, (Commute.neg_one_left μ⁻¹).mul_pow, mul_assoc, ← pow_succ]
  · rw [zero_mul]

end DivisionRingJordan

end JordanBlockDrazin

section BlockDiagonalDrazin

private lemma sigmaBlockDiag_injective {p n : ℕ} {R : Type*} [Zero R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) :
    Function.Injective (sigmaBlockDiag r hsum (R := R)) := by
  intro A B hAB
  funext i
  ext u v
  have h := congrFun (congrFun hAB (Fin.cast hsum (finSigmaFinEquiv ⟨i, u⟩)))
    (Fin.cast hsum (finSigmaFinEquiv ⟨i, v⟩))
  simpa only [sigmaBlockDiag_apply_same] using h

private lemma isDrazinInverseOf_sigmaBlockDiag_iff {p n : ℕ} {R : Type*} [Semiring R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (A X : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (k : ℕ) :
    IsDrazinInverseOf (sigmaBlockDiag r hsum A) (sigmaBlockDiag r hsum X) k ↔
      ∀ i, IsDrazinInverseOf (A i) (X i) k := by
  change IsDrazinInverseOf (sigmaBlockDiagRingHom r hsum A) (sigmaBlockDiagRingHom r hsum X) k ↔ _
  rw [isDrazinInverseOf_map_iff_of_injective (sigmaBlockDiag_injective r hsum)]
  simp only [isDrazinInverseOf_iff, Commute, SemiconjBy, funext_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩⟩

/-- If every diagonal block `B i` is Drazin invertible, then `sigmaBlockDiag r hsum B` is Drazin
invertible. -/
theorem isDrazinInvertible_sigmaBlockDiag {p n : ℕ} {R : Type*} [Semiring R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hB : ∀ i, IsDrazinInvertible (B i)) :
    IsDrazinInvertible (sigmaBlockDiag r hsum B) := by
  set M : ℕ := Finset.univ.sup fun i ↦ drazinIndex (B i)
  refine ⟨sigmaBlockDiag r hsum fun i ↦ drazinInverse (B i), M,
    (isDrazinInverseOf_sigmaBlockDiag_iff r hsum B _ M).mpr fun i ↦
      (hB i).isDrazinInverseOf_drazinInverse.mono
        (Finset.le_sup (f := fun j ↦ drazinIndex (B j)) (Finset.mem_univ i))⟩

/-- If every diagonal block `B i` is Drazin invertible, `drazinInverse` distributes blockwise
across `sigmaBlockDiag`. -/
theorem drazinInverse_sigmaBlockDiag {p n : ℕ} {R : Type*} [Semiring R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hB : ∀ i, IsDrazinInvertible (B i)) :
    drazinInverse (sigmaBlockDiag r hsum B) =
      sigmaBlockDiag r hsum fun i ↦ drazinInverse (B i) := by
  set M : ℕ := Finset.univ.sup fun i ↦ drazinIndex (B i)
  exact ((isDrazinInverseOf_sigmaBlockDiag_iff r hsum B (fun i ↦ drazinInverse (B i)) M).mpr
    fun i ↦ (hB i).isDrazinInverseOf_drazinInverse.mono
      (Finset.le_sup (f := fun j ↦ drazinIndex (B j)) (Finset.mem_univ i))).eq_drazinInverse.symm

/-- If every diagonal block `B i` is Drazin invertible, `drazinIndex (sigmaBlockDiag r hsum B)`
equals the supremum of the block Drazin indices `drazinIndex (B i)`. -/
theorem drazinIndex_sigmaBlockDiag {p n : ℕ} {R : Type*} [Semiring R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hB : ∀ i, IsDrazinInvertible (B i)) :
    drazinIndex (sigmaBlockDiag r hsum B) = Finset.univ.sup fun i ↦ drazinIndex (B i) := by
  set M : ℕ := Finset.univ.sup fun i ↦ drazinIndex (B i)
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ ?_)
  · exact ((isDrazinInverseOf_sigmaBlockDiag_iff r hsum B (fun i ↦ drazinInverse (B i)) M).mpr
      fun i ↦ (hB i).isDrazinInverseOf_drazinInverse.mono
        (Finset.le_sup (f := fun j ↦ drazinIndex (B j)) (Finset.mem_univ i))).drazinIndex_le
  · have hidx := (isDrazinInvertible_sigmaBlockDiag r hsum hB).isDrazinInverseOf_drazinInverse
    rw [drazinInverse_sigmaBlockDiag r hsum hB, isDrazinInverseOf_sigmaBlockDiag_iff] at hidx
    exact (hidx i).drazinIndex_le

/-- Over any division ring `D`, the Drazin inverse of `jordanNormalMatrix r μ hsum` is the
block-diagonal matrix with block `i` equal to `0` when `μ i = 0` and
`PaperLib.Matrix.superdiagonalShiftInv (r i) (μ i)⁻¹ * Matrix.scalar (Fin (r i)) (μ i)⁻¹`
when `μ i ≠ 0` (uniformly written using `0⁻¹ = 0`). -/
theorem drazinInverse_jordanNormalMatrix {p n : ℕ} {D : Type*} [DivisionRing D]
    (r : Fin p → ℕ) (μ : Fin p → D) (hsum : ∑ i, r i = n) :
    drazinInverse (jordanNormalMatrix r μ hsum) =
      sigmaBlockDiag r hsum fun i ↦
        PaperLib.Matrix.superdiagonalShiftInv (r i) (μ i)⁻¹ *
          Matrix.scalar (Fin (r i)) (μ i)⁻¹ := by
  have hB : ∀ i, IsDrazinInvertible (upperJordanBlock (r i) (μ i)) := fun i ↦ by
    by_cases hμ : μ i = 0
    · rw [hμ]
      exact IsNilpotent.isDrazinInvertible ⟨r i, upperJordanBlock_zero_pow_self (r i)⟩
    · exact (isUnit_upperJordanBlock_of_ne_zero (r i) hμ).isDrazinInvertible
  rw [jordanNormalMatrix_def, drazinInverse_sigmaBlockDiag r hsum hB]
  congr 1
  funext i
  by_cases hμ : μ i = 0
  · simp [hμ]
  · exact drazinInverse_upperJordanBlock_of_ne_zero (r i) hμ

/-- Over any semiring `R`, natural powers distribute blockwise across `fromBlocks C 0 0 N`. -/
theorem fromBlocks_diag_pow {k l R : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    [Semiring R] (C : Matrix k k R) (N : Matrix l l R) (m : ℕ) :
    (fromBlocks C 0 0 N) ^ m = fromBlocks (C ^ m) 0 0 (N ^ m) := by
  induction m with
  | zero => simp [fromBlocks_one]
  | succ m ih =>
    rw [pow_succ, ih, fromBlocks_multiply]
    simp [pow_succ]

/-- Over any semiring `R`, if `C` is a unit and `N ^ m = 0`, then
`fromBlocks (↑hC.unit⁻¹) 0 0 0` is an index-`m` Drazin inverse of `fromBlocks C 0 0 N`. -/
theorem isDrazinInverseOf_fromBlocks_isUnit_nilpotent {k l R : Type*}
    [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] [Semiring R]
    {C : Matrix k k R} {N : Matrix l l R} {m : ℕ} (hC : IsUnit C) (hN : N ^ m = 0) :
    IsDrazinInverseOf (fromBlocks C 0 0 N)
      (fromBlocks (↑hC.unit⁻¹ : Matrix k k R) 0 0 0) m := by
  have h1 : C * (↑hC.unit⁻¹ : Matrix k k R) = 1 := hC.mul_val_inv
  have h2 : (↑hC.unit⁻¹ : Matrix k k R) * C = 1 := hC.val_inv_mul
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]
    simp [h1, h2]
  · simp [fromBlocks_multiply, h2]
  · rw [fromBlocks_diag_pow, hN, fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_assoc, h2]

/-- Over any semiring `R`, if `C` is a unit and `N ^ m = 0`, then `fromBlocks C 0 0 N` is Drazin
invertible. -/
theorem isDrazinInvertible_fromBlocks_isUnit_nilpotent {k l R : Type*}
    [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] [Semiring R]
    {C : Matrix k k R} {N : Matrix l l R} {m : ℕ} (hC : IsUnit C) (hN : N ^ m = 0) :
    IsDrazinInvertible (fromBlocks C 0 0 N) :=
  ⟨_, m, isDrazinInverseOf_fromBlocks_isUnit_nilpotent hC hN⟩

/-- Over any semiring `R`, if `C` is a unit and `N ^ m = 0`, then
`drazinInverse (fromBlocks C 0 0 N) = fromBlocks (↑hC.unit⁻¹) 0 0 0`. -/
theorem drazinInverse_fromBlocks_isUnit_nilpotent {k l R : Type*}
    [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] [Semiring R]
    {C : Matrix k k R} {N : Matrix l l R} {m : ℕ} (hC : IsUnit C) (hN : N ^ m = 0) :
    drazinInverse (fromBlocks C 0 0 N) = fromBlocks (↑hC.unit⁻¹ : Matrix k k R) 0 0 0 :=
  (isDrazinInverseOf_fromBlocks_isUnit_nilpotent hC hN).eq_drazinInverse.symm

end BlockDiagonalDrazin

/-! ### 2. Universal quaternionic Drazin invertibility and rank-stabilization index -/

section QuatDrazin

private def conjRingEquiv (α : Type*) [Fintype α] :
    Matrix α α ℂ ≃+* Matrix α α ℂ where
  toFun M := M.map star
  invFun M := M.map star
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' X Y := by ext i j; simp [Matrix.mul_apply]
  map_add' X Y := by ext i j; simp

private def symplecticJUnit (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix (n ⊕ n) (n ⊕ n) ℂ)ˣ where
  val := Matrix.J n ℂ
  inv := -Matrix.J n ℂ
  val_inv := by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  inv_val := by rw [Matrix.neg_mul, Matrix.J_squared, neg_neg]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Symplectic preservation of the complex adjoint range under `drazinInverse`**: for every
square quaternion matrix `A : Matrix n n ℍ[ℝ]`, `drazinInverse A.quatToComplex` lies in the range
of `Matrix.quatToComplex`. -/
theorem drazinInverse_quatToComplex_mem_range (A : Matrix n n ℍ[ℝ]) :
    drazinInverse A.quatToComplex ∈
      Set.range (quatToComplex : Matrix n n ℍ[ℝ] → Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  rw [mem_range_quatToComplex_iff]
  set J := symplecticJUnit n
  have hJval : J.val = Matrix.J n ℂ := rfl
  have hA : A.quatToComplex =
      J.val * (A.quatToComplex.map star) * (↑J⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    calc A.quatToComplex
        = A.quatToComplex * (J.val * (↑J⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
            rw [Units.mul_inv, Matrix.mul_one]
      _ = (A.quatToComplex * Matrix.J n ℂ) * (↑J⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
            rw [Matrix.mul_assoc, hJval]
      _ = J.val * (A.quatToComplex.map star) * (↑J⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
            rw [quatToComplex_mul_J, hJval]
  have hconj : drazinInverse (A.quatToComplex.map star) =
      (drazinInverse A.quatToComplex).map star :=
    ((conjRingEquiv (n ⊕ n)).map_drazinInverse A.quatToComplex).symm
  have hD : drazinInverse A.quatToComplex =
      J.val * (drazinInverse A.quatToComplex).map star *
        (↑J⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    conv_lhs => rw [hA]
    rw [drazinInverse_units_conj, hconj]
  calc drazinInverse A.quatToComplex * Matrix.J n ℂ
      = J.val * (drazinInverse A.quatToComplex).map star *
          ((↑J⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℂ) * J.val) := by
          conv_lhs => rw [hD, ← hJval]; rw [Matrix.mul_assoc]
    _ = Matrix.J n ℂ * (drazinInverse A.quatToComplex).map star := by
          rw [Units.inv_mul, Matrix.mul_one, hJval]

/-- **Universal quaternionic Drazin invertibility**: every square quaternion matrix
`A : Matrix n n ℍ[ℝ]` is Drazin invertible. -/
theorem isDrazinInvertible_quaternion (A : Matrix n n ℍ[ℝ]) : IsDrazinInvertible A := by
  obtain ⟨X, hX⟩ := drazinInverse_quatToComplex_mem_range A
  have hC : IsDrazinInverseOf (quatToComplexStarAlgHom n A) (quatToComplexStarAlgHom n X)
      (drazinIndex A.quatToComplex) := by
    rw [quatToComplexStarAlgHom_apply, quatToComplexStarAlgHom_apply, hX]
    exact isDrazinInverseOf_drazinInverse A.quatToComplex
  exact ⟨X, drazinIndex A.quatToComplex,
    (isDrazinInverseOf_map_iff_of_injective (quatToComplexStarAlgHom_injective (n := n))).mp hC⟩

/-- For every square quaternion matrix `A : Matrix n n ℍ[ℝ]`, `drazinInverse A` is an algebraic
Drazin inverse of `A` of index `drazinIndex A`. -/
theorem isDrazinInverseOf_drazinInverse_quaternion (A : Matrix n n ℍ[ℝ]) :
    IsDrazinInverseOf A (drazinInverse A) (drazinIndex A) :=
  (isDrazinInvertible_quaternion A).isDrazinInverseOf_drazinInverse

/-- Complex adjoint equivariance of the quaternionic Drazin inverse:
`(drazinInverse A).quatToComplex = drazinInverse A.quatToComplex`. -/
@[simp, grind =]
theorem quatToComplex_drazinInverse (A : Matrix n n ℍ[ℝ]) :
    (drazinInverse A).quatToComplex = drazinInverse A.quatToComplex := by
  rw [← quatToComplexStarAlgHom_apply, ← quatToComplexStarAlgHom_apply]
  exact (isDrazinInvertible_quaternion A).map_drazinInverse (quatToComplexStarAlgHom n)

/-- Complex adjoint invariance of the quaternionic Drazin index:
`drazinIndex A.quatToComplex = drazinIndex A`. -/
@[simp, grind =]
theorem drazinIndex_quatToComplex (A : Matrix n n ℍ[ℝ]) :
    drazinIndex A.quatToComplex = drazinIndex A := by
  refine le_antisymm ?_ ?_
  · have hQ := isDrazinInverseOf_drazinInverse_quaternion A
    have hM := hQ.map (quatToComplexStarAlgHom n)
    rw [quatToComplexStarAlgHom_apply, quatToComplexStarAlgHom_apply] at hM
    exact hM.drazinIndex_le
  · obtain ⟨X, hX⟩ := drazinInverse_quatToComplex_mem_range A
    have hC : IsDrazinInverseOf (quatToComplexStarAlgHom n A) (quatToComplexStarAlgHom n X)
        (drazinIndex A.quatToComplex) := by
      rw [quatToComplexStarAlgHom_apply, quatToComplexStarAlgHom_apply, hX]
      exact isDrazinInverseOf_drazinInverse A.quatToComplex
    exact ((isDrazinInverseOf_map_iff_of_injective
      (quatToComplexStarAlgHom_injective (n := n))).mp hC).drazinIndex_le

/-- **Division-ring rank stabilization criterion for the quaternionic Drazin index**:
`drazinIndex A ≤ k ↔ (A ^ k).divRingRank = (A ^ (k + 1)).divRingRank`. -/
theorem drazinIndex_quaternion_le_iff_divRingRank_pow_eq {A : Matrix n n ℍ[ℝ]} {k : ℕ} :
    drazinIndex A ≤ k ↔ (A ^ k).divRingRank = (A ^ (k + 1)).divRingRank := by
  rw [← drazinIndex_quatToComplex A, drazinIndex_le_iff_rank_pow_eq]
  have h1 : (A.quatToComplex ^ k).rank = 2 * (A ^ k).divRingRank := by
    rw [← quatToComplexStarAlgHom_apply A, ← map_pow, quatToComplexStarAlgHom_apply]
    exact (two_mul_divRingRank_eq_rank_quatToComplex (A ^ k)).symm
  have h2 : (A.quatToComplex ^ (k + 1)).rank = 2 * (A ^ (k + 1)).divRingRank := by
    rw [← quatToComplexStarAlgHom_apply A, ← map_pow, quatToComplexStarAlgHom_apply]
    exact (two_mul_divRingRank_eq_rank_quatToComplex (A ^ (k + 1))).symm
  rw [h1, h2]
  omega

/-- **Quaternionic rank stabilization criterion (`quatRank` form)**:
`drazinIndex A ≤ k ↔ (A ^ k).quatRank = (A ^ (k + 1)).quatRank`. -/
theorem drazinIndex_quaternion_le_iff_quatRank_pow_eq {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ]} {k : ℕ} :
    drazinIndex A ≤ k ↔ (A ^ k).quatRank = (A ^ (k + 1)).quatRank := by
  rw [drazinIndex_quaternion_le_iff_divRingRank_pow_eq, quatRank_eq_divRingRank,
    quatRank_eq_divRingRank]

/-- `drazinIndex A` is the least `k : ℕ` where `(A ^ k).divRingRank = (A ^ (k + 1)).divRingRank`.
-/
theorem isLeast_drazinIndex_divRingRank_pow_eq (A : Matrix n n ℍ[ℝ]) :
    IsLeast {k : ℕ | (A ^ k).divRingRank = (A ^ (k + 1)).divRingRank} (drazinIndex A) :=
  ⟨drazinIndex_quaternion_le_iff_divRingRank_pow_eq.mp le_rfl,
    fun _ hk ↦ drazinIndex_quaternion_le_iff_divRingRank_pow_eq.mpr hk⟩

/-- `drazinIndex A` is the least `k : ℕ` where `(A ^ k).quatRank = (A ^ (k + 1)).quatRank`. -/
theorem isLeast_drazinIndex_quatRank_pow_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    IsLeast {k : ℕ | (A ^ k).quatRank = (A ^ (k + 1)).quatRank} (drazinIndex A) :=
  ⟨drazinIndex_quaternion_le_iff_quatRank_pow_eq.mp le_rfl,
    fun _ hk ↦ drazinIndex_quaternion_le_iff_quatRank_pow_eq.mpr hk⟩

/-- **Sharp dimension bound on the quaternionic Drazin index**: every `A : Matrix n n ℍ[ℝ]`
satisfies `drazinIndex A ≤ Fintype.card n`. -/
theorem drazinIndex_quaternion_le_card (A : Matrix n n ℍ[ℝ]) :
    drazinIndex A ≤ Fintype.card n := by
  by_contra hlt
  have hdec : ∀ k ≤ Fintype.card n, (A ^ (k + 1)).divRingRank + 1 ≤ (A ^ k).divRingRank := by
    intro k hk
    have hle : (A ^ (k + 1)).divRingRank ≤ (A ^ k).divRingRank := by
      rw [pow_succ]
      exact divRingRank_mul_le_left (A ^ k) A
    have hne : (A ^ k).divRingRank ≠ (A ^ (k + 1)).divRingRank :=
      fun heq ↦ hlt ((drazinIndex_quaternion_le_iff_divRingRank_pow_eq.mpr heq).trans hk)
    omega
  have hbound : ∀ k ≤ Fintype.card n, (A ^ k).divRingRank + k ≤ Fintype.card n := by
    intro k hk
    induction k with
    | zero =>
      rw [pow_zero, divRingRank_one, add_zero]
    | succ k ih =>
      have hk' : k ≤ Fintype.card n := Nat.le_of_succ_le hk
      have ihk := ih hk'
      have hdk := hdec k hk'
      omega
  have hcard : (A ^ Fintype.card n).divRingRank = 0 := by
    have h := hbound (Fintype.card n) le_rfl
    omega
  have hzero : A ^ Fintype.card n = 0 := (divRingRank_eq_zero_iff _).mp hcard
  have hstab : (A ^ Fintype.card n).divRingRank = (A ^ (Fintype.card n + 1)).divRingRank := by
    rw [pow_succ, hzero, Matrix.zero_mul, divRingRank_zero]
  exact hlt (drazinIndex_quaternion_le_iff_divRingRank_pow_eq.mpr hstab)

/-- A square quaternion matrix `A : Matrix n n ℍ[ℝ]` is group invertible if and only if
`drazinIndex A ≤ 1`. -/
theorem isGroupInvertible_quaternion_iff_drazinIndex_le_one {A : Matrix n n ℍ[ℝ]} :
    IsGroupInvertible A ↔ drazinIndex A ≤ 1 :=
  ⟨fun h ↦ let ⟨_, hX⟩ := isGroupInvertible_iff.mp h; hX.drazinIndex_le,
    fun hle ↦ isGroupInvertible_iff.mpr
      ⟨drazinInverse A, (isDrazinInverseOf_drazinInverse_quaternion A).mono hle⟩⟩

/-- For `A : Matrix n n ℍ[ℝ]`, `drazinIndex A = 0` holds if and only if `A` is a unit. -/
theorem drazinIndex_quaternion_eq_zero_iff_isUnit {A : Matrix n n ℍ[ℝ]} :
    drazinIndex A = 0 ↔ IsUnit A :=
  (isDrazinInvertible_quaternion A).drazinIndex_eq_zero_iff_isUnit

end QuatDrazin

/-! ### 3. Quaternionic core–nilpotent decomposition and Fitting block diagonalization -/

section QuatCoreNilpotent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex adjoint equivariance of `PaperLib.Matrix.corePart` for quaternion matrices:
`(corePart A).quatToComplex = corePart A.quatToComplex`. -/
@[simp, grind =]
theorem quatToComplex_corePart (A : Matrix n n ℍ[ℝ]) :
    (corePart A).quatToComplex = corePart A.quatToComplex := by
  rw [corePart_def, corePart_def, quatToComplex_mul, quatToComplex_mul,
    quatToComplex_drazinInverse]

/-- Complex adjoint equivariance of `PaperLib.Matrix.nilpotentPart` for quaternion matrices:
`(nilpotentPart A).quatToComplex = nilpotentPart A.quatToComplex`. -/
@[simp, grind =]
theorem quatToComplex_nilpotentPart (A : Matrix n n ℍ[ℝ]) :
    (nilpotentPart A).quatToComplex = nilpotentPart A.quatToComplex := by
  rw [nilpotentPart_def, nilpotentPart_def, quatToComplex_sub, quatToComplex_corePart]

/-- Additive core–nilpotent recovery `corePart A + nilpotentPart A = A` over `ℍ[ℝ]`. -/
@[simp, grind =]
theorem corePart_add_nilpotentPart_quaternion (A : Matrix n n ℍ[ℝ]) :
    corePart A + nilpotentPart A = A := by
  rw [nilpotentPart_def, add_sub_cancel]

/-- Right orthogonality `corePart A * nilpotentPart A = 0` over `ℍ[ℝ]`. -/
@[simp, grind =]
theorem corePart_mul_nilpotentPart_quaternion (A : Matrix n n ℍ[ℝ]) :
    corePart A * nilpotentPart A = 0 := by
  apply quatToComplex_injective
  rw [quatToComplex_mul, quatToComplex_corePart, quatToComplex_nilpotentPart, quatToComplex_zero,
    corePart_mul_nilpotentPart]

/-- Left orthogonality `nilpotentPart A * corePart A = 0` over `ℍ[ℝ]`. -/
@[simp, grind =]
theorem nilpotentPart_mul_corePart_quaternion (A : Matrix n n ℍ[ℝ]) :
    nilpotentPart A * corePart A = 0 := by
  apply quatToComplex_injective
  rw [quatToComplex_mul, quatToComplex_nilpotentPart, quatToComplex_corePart, quatToComplex_zero,
    nilpotentPart_mul_corePart]

private lemma isDrazinInverseOf_one_corePart_quaternion (A : Matrix n n ℍ[ℝ]) :
    IsDrazinInverseOf (corePart A) (drazinInverse A) 1 := by
  have hC : IsDrazinInverseOf (quatToComplexStarAlgHom n (corePart A))
      (quatToComplexStarAlgHom n (drazinInverse A)) 1 := by
    rw [quatToComplexStarAlgHom_apply, quatToComplexStarAlgHom_apply, quatToComplex_corePart,
      quatToComplex_drazinInverse]
    exact isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨commute_corePart_drazinInverse A.quatToComplex,
        by rw [drazinInverse_mul_corePart, drazinInverse_mul_self],
        by rw [pow_succ, pow_one, Matrix.mul_assoc,
          (commute_corePart_drazinInverse A.quatToComplex).eq,
          ← Matrix.mul_assoc, corePart_mul_drazinInverse_mul_corePart]⟩
  exact (isDrazinInverseOf_map_iff_of_injective (quatToComplexStarAlgHom_injective (n := n))).mp hC

/-- For every `A : Matrix n n ℍ[ℝ]`, the core part `corePart A` is group invertible. -/
theorem isGroupInvertible_corePart_quaternion (A : Matrix n n ℍ[ℝ]) :
    IsGroupInvertible (corePart A) :=
  isGroupInvertible_iff.mpr ⟨drazinInverse A, isDrazinInverseOf_one_corePart_quaternion A⟩

/-- For every `A : Matrix n n ℍ[ℝ]`, `drazinInverse (corePart A) = drazinInverse A`. -/
@[simp, grind =]
theorem drazinInverse_corePart_quaternion (A : Matrix n n ℍ[ℝ]) :
    drazinInverse (corePart A) = drazinInverse A :=
  (isDrazinInverseOf_one_corePart_quaternion A).eq_drazinInverse.symm

/-- For every `A : Matrix n n ℍ[ℝ]` and `m : ℕ` with `1 ≤ m` and `drazinIndex A ≤ m`,
`nilpotentPart A ^ m = 0`. -/
theorem nilpotentPart_pow_eq_zero_of_le_quaternion {A : Matrix n n ℍ[ℝ]} {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : drazinIndex A ≤ m) : nilpotentPart A ^ m = 0 := by
  apply quatToComplex_injective
  rw [← quatToComplexStarAlgHom_apply, map_pow, quatToComplexStarAlgHom_apply,
    quatToComplex_nilpotentPart, quatToComplex_zero]
  exact nilpotentPart_pow_eq_zero_of_le hm1 (by rwa [drazinIndex_quatToComplex])

/-- For every non-unit `A : Matrix n n ℍ[ℝ]`, `nilpotentPart A ^ drazinIndex A = 0`. -/
theorem nilpotentPart_pow_drazinIndex_quaternion {A : Matrix n n ℍ[ℝ]} (hnu : ¬ IsUnit A) :
    nilpotentPart A ^ drazinIndex A = 0 :=
  nilpotentPart_pow_eq_zero_of_le_quaternion
    ((isDrazinInvertible_quaternion A).one_le_drazinIndex_iff_not_isUnit.mpr hnu) le_rfl

/-- For every `A : Matrix n n ℍ[ℝ]`, `nilpotentPart A` is nilpotent. -/
theorem isNilpotent_nilpotentPart_quaternion (A : Matrix n n ℍ[ℝ]) :
    IsNilpotent (nilpotentPart A) :=
  ⟨max (drazinIndex A) 1,
    nilpotentPart_pow_eq_zero_of_le_quaternion (le_max_right _ _) (le_max_left _ _)⟩

/-- **Unique Core–Nilpotent Decomposition over `ℍ[ℝ]`**: if `A = C + N` with `drazinIndex C ≤ 1`,
`IsNilpotent N`, `C * N = 0`, and `N * C = 0`, then `C = corePart A` and `N = nilpotentPart A`.
-/
theorem eq_corePart_and_nilpotentPart_of_decomp_quaternion {A C N : Matrix n n ℍ[ℝ]}
    (hC : drazinIndex C ≤ 1) (hN : IsNilpotent N) (hsum : A = C + N) (hCN : C * N = 0)
    (hNC : N * C = 0) : C = corePart A ∧ N = nilpotentPart A := by
  have hC' : drazinIndex C.quatToComplex ≤ 1 := by rwa [drazinIndex_quatToComplex]
  have hN' : IsNilpotent N.quatToComplex := by
    obtain ⟨k, hk⟩ := hN
    refine ⟨k, ?_⟩
    rw [← quatToComplexStarAlgHom_apply, ← map_pow, hk, map_zero]
  have hsum' : A.quatToComplex = C.quatToComplex + N.quatToComplex := by
    rw [hsum, quatToComplex_add]
  have hCN' : C.quatToComplex * N.quatToComplex = 0 := by
    rw [← quatToComplex_mul, hCN, quatToComplex_zero]
  have hNC' : N.quatToComplex * C.quatToComplex = 0 := by
    rw [← quatToComplex_mul, hNC, quatToComplex_zero]
  obtain ⟨h1, h2⟩ := eq_corePart_and_nilpotentPart_of_decomp hC' hN' hsum' hCN' hNC'
  exact ⟨quatToComplex_injective (h1.trans (quatToComplex_corePart A).symm),
    quatToComplex_injective (h2.trans (quatToComplex_nilpotentPart A).symm)⟩

end QuatCoreNilpotent

section FittingBlockDecomp

private def piOpQuatEquiv (m : ℕ) : (Fin m → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin m → ℍ[ℝ]ᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i)
  invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    refine funext fun i ↦ ?_
    change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

private noncomputable def toQuatMatrix {k : Type*} [DecidableEq k]
    (T : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ])) : Matrix k k ℍ[ℝ] :=
  Matrix.of fun i j ↦ T (Pi.single j 1) i

private lemma toQuatMatrix_rightMulVecLin {k : Type*} [Fintype k] [DecidableEq k]
    (T : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ])) :
    (toQuatMatrix T).rightMulVecLin = T := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  have hx : x = ∑ j : k, MulOpposite.op (x j) • Pi.single j (1 : ℍ[ℝ]) := by
    refine funext fun l ↦ ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hTx : T x = ∑ j : k, MulOpposite.op (x j) • T (Pi.single j 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ T.map_smul _ _
  rw [rightMulVecLin_apply, mulVec_eq_sum_smul_col, hTx, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toQuatMatrix]

private lemma toQuatMatrix_comp {k : Type*} [Fintype k] [DecidableEq k]
    (T₁ T₂ : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ])) :
    toQuatMatrix (T₁ ∘ₗ T₂) = toQuatMatrix T₁ * toQuatMatrix T₂ := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrFun (congrArg (fun f : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ]) ↦ f (Pi.single j 1))
    (toQuatMatrix_rightMulVecLin T₁)) i
  rw [rightMulVecLin_apply] at h
  have hmul : (toQuatMatrix T₁ * toQuatMatrix T₂) i j =
      (toQuatMatrix T₁ *ᵥ (toQuatMatrix T₂).col j) i := rfl
  have hcol : (toQuatMatrix T₂).col j = T₂ (Pi.single j 1) := funext fun _ ↦ rfl
  rw [hmul, hcol, ← rightMulVecLin_apply, toQuatMatrix_rightMulVecLin]
  rfl

private lemma toQuatMatrix_id {k : Type*} [DecidableEq k] :
    toQuatMatrix (LinearMap.id : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ])) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp [toQuatMatrix, Matrix.one_apply, Pi.single_apply]

private lemma toQuatMatrix_pow {k : Type*} [Fintype k] [DecidableEq k]
    (T : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ])) (m : ℕ) :
    toQuatMatrix (T ^ m) = (toQuatMatrix T) ^ m := by
  induction m with
  | zero => exact toQuatMatrix_id
  | succ m ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, toQuatMatrix_comp, ih]

private lemma toQuatMatrix_zero {k : Type*} [DecidableEq k] :
    toQuatMatrix (0 : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ])) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  simp [toQuatMatrix]

private lemma rightMulVecLin_injective {k : Type*} [Fintype k] :
    Function.Injective (rightMulVecLin : Matrix k k ℍ[ℝ] → (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ])) := by
  classical
  intro A B hAB
  refine Matrix.ext fun i j ↦ ?_
  have h := congrFun (congrArg (fun f : (k → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ]) ↦ f (Pi.single j 1))
    hAB) i
  simpa [rightMulVecLin_apply, mulVec_single_one] using h

private lemma rightMulVecLin_fromBlocks {k l : ℕ}
    (C : Matrix (Fin k) (Fin k) ℍ[ℝ]) (N : Matrix (Fin l) (Fin l) ℍ[ℝ])
    (x : Fin k → ℍ[ℝ]) (y : Fin l → ℍ[ℝ]) :
    (Matrix.fromBlocks C 0 0 N).rightMulVecLin (Sum.elim x y) =
      Sum.elim (C.rightMulVecLin x) (N.rightMulVecLin y) := by
  rw [rightMulVecLin_apply, fromBlocks_mulVec]
  simp [rightMulVecLin_apply]

/-- **Fitting Core–Nilpotent Block Decomposition over `ℍ[ℝ]`**: every `n × n` quaternion matrix
`A` is simultaneously similar over `ℍ[ℝ]` to a `2 × 2` block-diagonal matrix `diag(C, N)` of
block sizes `r = (corePart A).divRingRank` and `n - r`, where `C` is invertible and
`N ^ drazinIndex A = 0`, matching `corePart A` (`diag(C, 0)`), `nilpotentPart A` (`diag(0, N)`),
and `drazinInverse A` (`diag(C⁻¹, 0)`). -/
theorem exists_quatCoreNilpotentBlockDecomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ (r : ℕ) (hr : r ≤ n) (P : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ)
      (C : (Matrix (Fin r) (Fin r) ℍ[ℝ])ˣ)
      (N : Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ]),
      let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
      r = (corePart A).divRingRank ∧
      N ^ drazinIndex A = 0 ∧
      A = P.val * Matrix.reindex e e (Matrix.fromBlocks C.val 0 0 N) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      corePart A = P.val * Matrix.reindex e e (Matrix.fromBlocks C.val 0 0 0) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      nilpotentPart A = P.val * Matrix.reindex e e (Matrix.fromBlocks 0 0 0 N) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      drazinInverse A = P.val * Matrix.reindex e e
            (Matrix.fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) ℍ[ℝ]) 0 0 0) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  classical
  set E : Matrix (Fin n) (Fin n) ℍ[ℝ] := A * drazinInverse A
  have hEE : E * E = E := isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self A)
  have hAE : A * E = E * A := by
    calc A * (A * drazinInverse A) = A * (drazinInverse A * A) := by
          rw [(commute_drazinInverse A).eq]
      _ = (A * drazinInverse A) * A := (Matrix.mul_assoc _ _ _).symm
  have hDE : drazinInverse A * E = drazinInverse A := by
    simp only [E, ← Matrix.mul_assoc, drazinInverse_mul_self]
  have hED : E * drazinInverse A = drazinInverse A := by
    calc (A * drazinInverse A) * drazinInverse A
        = (drazinInverse A * A) * drazinInverse A := by
          rw [(commute_drazinInverse A).eq]
      _ = drazinInverse A := drazinInverse_mul_self A
  have hEA_core : E * A = corePart A := (corePart_def A).symm
  have hAkE : A ^ drazinIndex A * E = A ^ drazinIndex A := by
    have hpow := (isDrazinInverseOf_drazinInverse_quaternion A).pow_succ_mul_eq_pow le_rfl
    simpa only [E, pow_succ, Matrix.mul_assoc] using hpow
  set U : Submodule ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) := LinearMap.range E.rightMulVecLin
  set V : Submodule ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) := LinearMap.ker E.rightMulVecLin
  set r : ℕ := (corePart A).divRingRank
  have hErk : E.divRingRank = r := by
    refine le_antisymm ?_ ?_
    · have hEcore : E = corePart A * drazinInverse A := by
        calc E = A * (drazinInverse A * A * drazinInverse A) := by
              rw [drazinInverse_mul_self]
          _ = corePart A * drazinInverse A := by
              rw [corePart_def]; simp only [Matrix.mul_assoc]
      rw [hEcore]
      exact divRingRank_mul_le_left (corePart A) (drazinInverse A)
    · dsimp only [r]
      rw [← hEA_core]
      exact divRingRank_mul_le_left E A
  have hr : r ≤ n := hErk ▸ (divRingRank_le_card_rows E).trans_eq (Fintype.card_fin n)
  have : Module.Finite ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) := Module.Finite.equiv (piOpQuatEquiv n).symm
  have : Module.Finite ℍ[ℝ]ᵐᵒᵖ U := Submodule.finiteDimensional_of_le le_top
  have : Module.Finite ℍ[ℝ]ᵐᵒᵖ V := Submodule.finiteDimensional_of_le le_top
  have hfinU : Module.finrank ℍ[ℝ]ᵐᵒᵖ U = r := by
    change Module.finrank ℍ[ℝ]ᵐᵒᵖ E.rightColSpace = r
    exact (divRingRank_def E).symm.trans hErk
  have hfinV : Module.finrank ℍ[ℝ]ᵐᵒᵖ V = n - r := by
    have hsum := finrank_ker_rightMulVecLin_add_divRingRank E
    rw [Fintype.card_fin, hErk] at hsum
    change Module.finrank ℍ[ℝ]ᵐᵒᵖ V + r = n at hsum
    omega
  let bU : Module.Basis (Fin r) ℍ[ℝ]ᵐᵒᵖ U := (Module.finBasis ℍ[ℝ]ᵐᵒᵖ U).reindex (finCongr hfinU)
  let bV : Module.Basis (Fin (n - r)) ℍ[ℝ]ᵐᵒᵖ V :=
    (Module.finBasis ℍ[ℝ]ᵐᵒᵖ V).reindex (finCongr hfinV)
  let eU : (Fin r → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] U := (piOpQuatEquiv r).trans bU.equivFun.symm
  let eV : (Fin (n - r) → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] V := (piOpQuatEquiv (n - r)).trans bV.equivFun.symm
  have hEU : ∀ u ∈ U, E *ᵥ u = u := by
    rintro _ ⟨y, rfl⟩
    rw [rightMulVecLin_apply, mulVec_mulVec, hEE]
  have hEV : ∀ v ∈ V, E *ᵥ v = 0 := fun _ hv ↦ hv
  let splitEquiv : (Fin n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] U × V :=
    { toFun := fun x ↦ (⟨E *ᵥ x, x, rfl⟩, ⟨x - E *ᵥ x, by
        rw [LinearMap.mem_ker, rightMulVecLin_apply, mulVec_sub, mulVec_mulVec, hEE, sub_self]⟩)
      invFun := fun p ↦ (p.1 : Fin n → ℍ[ℝ]) + p.2
      left_inv := fun x ↦ add_sub_cancel (E *ᵥ x) x
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (by
          dsimp only
          rw [mulVec_add, hEU _ p.1.2, hEV _ p.2.2, add_zero]))
        (Subtype.ext (by
          dsimp only
          rw [mulVec_add, hEU _ p.1.2, hEV _ p.2.2, add_zero, add_sub_cancel_left]))
      map_add' := fun x y ↦ Prod.ext
        (Subtype.ext (mulVec_add E x y))
        (Subtype.ext (by
          dsimp only [Prod.snd_add, Submodule.coe_add]
          rw [mulVec_add]
          abel))
      map_smul' := fun c x ↦ Prod.ext
        (Subtype.ext (E.rightMulVecLin.map_smul c x))
        (Subtype.ext (by
          dsimp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul]
          rw [smul_sub, ← rightMulVecLin_apply, E.rightMulVecLin.map_smul,
            rightMulVecLin_apply])) }
  let sumProdEquiv :
      (Fin r ⊕ Fin (n - r) → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin r → ℍ[ℝ]) × (Fin (n - r) → ℍ[ℝ]) :=
    { toFun := fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun f ↦ funext fun s ↦ by rcases s with i | i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let prodMapUV :
      ((Fin r → ℍ[ℝ]) × (Fin (n - r) → ℍ[ℝ])) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (U × V) :=
    eU.prodCongr eV
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let coordEquiv : (Fin n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin r ⊕ Fin (n - r) → ℍ[ℝ]) :=
    LinearEquiv.funCongrLeft ℍ[ℝ]ᵐᵒᵖ ℍ[ℝ] e
  let Ψ : (Fin r ⊕ Fin (n - r) → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin n → ℍ[ℝ]) :=
    sumProdEquiv.trans (prodMapUV.trans splitEquiv.symm)
  let Φ : (Fin n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin n → ℍ[ℝ]) := coordEquiv.trans Ψ
  have hAU_mem : ∀ u ∈ U, A *ᵥ u ∈ U := by
    rintro _ ⟨y, rfl⟩
    refine ⟨A *ᵥ y, ?_⟩
    rw [rightMulVecLin_apply, rightMulVecLin_apply, mulVec_mulVec, ← hAE, ← mulVec_mulVec]
  have hAV_mem : ∀ v ∈ V, A *ᵥ v ∈ V := by
    intro v hv
    rw [LinearMap.mem_ker, rightMulVecLin_apply, mulVec_mulVec, ← hAE, ← mulVec_mulVec, hEV v hv,
      mulVec_zero]
  have hDU_mem : ∀ u ∈ U, drazinInverse A *ᵥ u ∈ U := by
    rintro _ ⟨y, rfl⟩
    refine ⟨drazinInverse A *ᵥ y, ?_⟩
    rw [rightMulVecLin_apply, rightMulVecLin_apply, mulVec_mulVec, mulVec_mulVec, hED, hDE]
  let AonU : U →ₗ[ℍ[ℝ]ᵐᵒᵖ] U :=
    { toFun := fun u ↦ ⟨A *ᵥ u.1, hAU_mem u.1 u.2⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (mulVec_add A u₁.1 u₂.1)
      map_smul' := fun c u ↦ Subtype.ext (A.rightMulVecLin.map_smul c u.1) }
  let DonU : U →ₗ[ℍ[ℝ]ᵐᵒᵖ] U :=
    { toFun := fun u ↦ ⟨drazinInverse A *ᵥ u.1, hDU_mem u.1 u.2⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (mulVec_add (drazinInverse A) u₁.1 u₂.1)
      map_smul' := fun c u ↦ Subtype.ext ((drazinInverse A).rightMulVecLin.map_smul c u.1) }
  let AonV : V →ₗ[ℍ[ℝ]ᵐᵒᵖ] V :=
    { toFun := fun v ↦ ⟨A *ᵥ v.1, hAV_mem v.1 v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (mulVec_add A v₁.1 v₂.1)
      map_smul' := fun c v ↦ Subtype.ext (A.rightMulVecLin.map_smul c v.1) }
  let AU : (Fin r → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin r → ℍ[ℝ]) := eU.symm.toLinearMap ∘ₗ AonU ∘ₗ eU
  let DU : (Fin r → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin r → ℍ[ℝ]) := eU.symm.toLinearMap ∘ₗ DonU ∘ₗ eU
  let AV : (Fin (n - r) → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin (n - r) → ℍ[ℝ]) :=
    eV.symm.toLinearMap ∘ₗ AonV ∘ₗ eV
  have hAD : AonU ∘ₗ DonU = LinearMap.id := by
    ext1 ⟨u, hu⟩
    apply Subtype.ext
    change A *ᵥ (drazinInverse A *ᵥ u) = u
    rw [mulVec_mulVec]
    exact hEU u hu
  have hDA : DonU ∘ₗ AonU = LinearMap.id := by
    ext1 ⟨u, hu⟩
    apply Subtype.ext
    change drazinInverse A *ᵥ (A *ᵥ u) = u
    rw [mulVec_mulVec, ← (commute_drazinInverse A).eq]
    exact hEU u hu
  have hAUDU : AU ∘ₗ DU = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 : AonU (DonU (eU x)) = eU x := by
      change (AonU ∘ₗ DonU) (eU x) = eU x
      rw [hAD, LinearMap.id_apply]
    simp only [AU, DU, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
      eU.apply_symm_apply]
    rw [h1, eU.symm_apply_apply]
  have hDUAU : DU ∘ₗ AU = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 : DonU (AonU (eU x)) = eU x := by
      change (DonU ∘ₗ AonU) (eU x) = eU x
      rw [hDA, LinearMap.id_apply]
    simp only [AU, DU, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
      eU.apply_symm_apply]
    rw [h1, eU.symm_apply_apply]
  have hAonV_pow : ∀ m (v : V), ((AonV ^ m) v).1 = A ^ m *ᵥ v.1 := by
    intro m v
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', ← mulVec_mulVec]
      exact congrArg (A *ᵥ ·) ih
  have hAV_pow : AV ^ drazinIndex A = 0 := by
    have hAonV_nil : AonV ^ drazinIndex A = 0 := by
      ext1 v
      apply Subtype.ext
      rw [hAonV_pow, LinearMap.zero_apply, ZeroMemClass.coe_zero, ← hAkE, ← mulVec_mulVec,
        hEV v.1 v.2, mulVec_zero]
    have hpow : ∀ m, AV ^ m = eV.symm.toLinearMap ∘ₗ (AonV ^ m) ∘ₗ eV.toLinearMap := by
      intro m
      induction m with
      | zero =>
        refine LinearMap.ext fun x ↦ ?_
        simp
      | succ m ih =>
        rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih]
        refine LinearMap.ext fun x ↦ ?_
        simp [AV]
    rw [hpow (drazinIndex A), hAonV_nil]
    simp
  let P : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ :=
    { val := toQuatMatrix Φ.toLinearMap
      inv := toQuatMatrix Φ.symm.toLinearMap
      val_inv := by
        rw [← toQuatMatrix_comp, ← toQuatMatrix_id]
        congr 1
        refine LinearMap.ext fun x ↦ ?_
        simp
      inv_val := by
        rw [← toQuatMatrix_comp, ← toQuatMatrix_id]
        congr 1
        refine LinearMap.ext fun x ↦ ?_
        simp }
  let C : (Matrix (Fin r) (Fin r) ℍ[ℝ])ˣ :=
    { val := toQuatMatrix AU
      inv := toQuatMatrix DU
      val_inv := by rw [← toQuatMatrix_comp, hAUDU, toQuatMatrix_id]
      inv_val := by rw [← toQuatMatrix_comp, hDUAU, toQuatMatrix_id] }
  let N : Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ] := toQuatMatrix AV
  have hN : N ^ drazinIndex A = 0 := by
    dsimp only [N]
    rw [← toQuatMatrix_pow, hAV_pow, toQuatMatrix_zero]
  have hA_eq : A = P.val * Matrix.reindex e e (Matrix.fromBlocks C.val 0 0 N) *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    apply rightMulVecLin_injective
    rw [rightMulVecLin_mul, rightMulVecLin_mul]
    have hPval : P.val.rightMulVecLin = Φ.toLinearMap := toQuatMatrix_rightMulVecLin _
    have hPinv : (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]).rightMulVecLin = Φ.symm.toLinearMap :=
      toQuatMatrix_rightMulVecLin _
    rw [hPval, hPinv, rightMulVecLin_reindex]
    refine LinearMap.ext fun z ↦ ?_
    have hre : (Matrix.fromBlocks C.val 0 0 N).rightMulVecLin
        (coordEquiv (Φ.symm z)) =
        Sum.elim (AU (eU.symm (splitEquiv z).1)) (AV (eV.symm (splitEquiv z).2)) := by
      have hcoord : coordEquiv (Φ.symm z) =
          Sum.elim (eU.symm (splitEquiv z).1) (eV.symm (splitEquiv z).2) := by
        dsimp only [Φ, Ψ]
        rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        rfl
      rw [hcoord, rightMulVecLin_fromBlocks]
      change Sum.elim ((toQuatMatrix AU).rightMulVecLin (eU.symm (splitEquiv z).1))
          ((toQuatMatrix AV).rightMulVecLin (eV.symm (splitEquiv z).2)) = _
      rw [toQuatMatrix_rightMulVecLin, toQuatMatrix_rightMulVecLin]
    have hblocks : (Matrix.fromBlocks C.val 0 0 N).rightMulVecLin (coordEquiv (Φ.symm z)) =
        Sum.elim (eU.symm (splitEquiv (A *ᵥ z)).1) (eV.symm (splitEquiv (A *ᵥ z)).2) := by
      rw [hre]
      congr 1
      · change eU.symm (AonU (eU (eU.symm (splitEquiv z).1))) = eU.symm (splitEquiv (A *ᵥ z)).1
        rw [eU.apply_symm_apply]
        refine congrArg eU.symm (Subtype.ext ?_)
        change A *ᵥ (E *ᵥ z) = E *ᵥ (A *ᵥ z)
        rw [mulVec_mulVec, hAE, ← mulVec_mulVec]
      · change eV.symm (AonV (eV (eV.symm (splitEquiv z).2))) = eV.symm (splitEquiv (A *ᵥ z)).2
        rw [eV.apply_symm_apply]
        refine congrArg eV.symm (Subtype.ext ?_)
        change A *ᵥ (z - E *ᵥ z) = A *ᵥ z - E *ᵥ (A *ᵥ z)
        rw [mulVec_sub, mulVec_mulVec, hAE, ← mulVec_mulVec]
    have hinv : Ψ (Sum.elim (eU.symm (splitEquiv (A *ᵥ z)).1)
        (eV.symm (splitEquiv (A *ᵥ z)).2)) = A *ᵥ z := by
      dsimp only [Ψ, sumProdEquiv, prodMapUV]
      simp [splitEquiv]
    change A *ᵥ z =
      Φ (coordEquiv.symm ((Matrix.fromBlocks C.val 0 0 N).rightMulVecLin
        (coordEquiv (Φ.symm z))))
    rw [hblocks]
    change A *ᵥ z = Ψ (coordEquiv (coordEquiv.symm
      (Sum.elim (eU.symm (splitEquiv (A *ᵥ z)).1) (eV.symm (splitEquiv (A *ᵥ z)).2))))
    rw [coordEquiv.apply_symm_apply, hinv]
  have hD_eq : drazinInverse A = P.val * Matrix.reindex e e
      (Matrix.fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) ℍ[ℝ]) 0 0 0) *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    conv_lhs => rw [hA_eq]
    rw [drazinInverse_units_conj, drazinInverse_reindex,
      drazinInverse_fromBlocks_isUnit_nilpotent C.isUnit hN]
    have hCunit : C.isUnit.unit = C := Units.ext rfl
    rw [hCunit]
  have hCore_eq : corePart A = P.val * Matrix.reindex e e (Matrix.fromBlocks C.val 0 0 0) *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [corePart_def]
    calc A * drazinInverse A * A
        = (P.val * Matrix.reindex e e (fromBlocks C.val 0 0 N) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ])) *
          (P.val * Matrix.reindex e e
            (fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) ℍ[ℝ]) 0 0 0) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ])) *
          (P.val * Matrix.reindex e e (fromBlocks C.val 0 0 N) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ])) := by
            conv_lhs => arg 1; arg 1; rw [hA_eq]
            conv_lhs => arg 1; arg 2; rw [hD_eq]
            conv_lhs => arg 2; rw [hA_eq]
      _ = P.val * ((Matrix.reindex e e (fromBlocks C.val 0 0 N) *
            Matrix.reindex e e
              (fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) ℍ[ℝ]) 0 0 0) *
            Matrix.reindex e e (fromBlocks C.val 0 0 N))) *
          (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) P.val, Units.inv_mul,
              Matrix.one_mul, ← Matrix.mul_assoc (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) P.val,
              Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.reindex e e _)]
      _ = P.val * Matrix.reindex e e (fromBlocks C.val 0 0 0) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
            congr 2
            change (reindexRingEquiv ℍ[ℝ] e (fromBlocks C.val 0 0 N)) *
                (reindexRingEquiv ℍ[ℝ] e
                  (fromBlocks (↑C⁻¹ : Matrix (Fin r) (Fin r) ℍ[ℝ]) 0 0 0)) *
                (reindexRingEquiv ℍ[ℝ] e (fromBlocks C.val 0 0 N)) =
              reindexRingEquiv ℍ[ℝ] e (fromBlocks C.val 0 0 0)
            rw [← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply]
            simp [Units.mul_inv]
  have hNil_eq : nilpotentPart A = P.val * Matrix.reindex e e (Matrix.fromBlocks 0 0 0 N) *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [nilpotentPart_def]
    conv_lhs => arg 1; rw [hA_eq]
    conv_lhs => arg 2; rw [hCore_eq]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    change reindexRingEquiv ℍ[ℝ] e (fromBlocks C.val 0 0 N) -
        reindexRingEquiv ℍ[ℝ] e (fromBlocks C.val 0 0 0) =
      reindexRingEquiv ℍ[ℝ] e (fromBlocks 0 0 0 N)
    rw [← map_sub]
    congr 1
    refine Matrix.ext fun a b ↦ ?_
    rcases a with i | i <;> rcases b with j | j <;> simp
  exact ⟨r, hr, P, C, N, rfl, hN, hA_eq, hCore_eq, hNil_eq, hD_eq⟩

end FittingBlockDecomp

section NoncommutativeWitness

private abbrev qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

private abbrev qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

private def witnessQuatCoreNilp : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![qJ, 0, 0], ![0, 0, qK], ![0, 0, 0]]

private def witnessQuatCoreNilpDrazin : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![-qJ, 0, 0], ![0, 0, 0], ![0, 0, 0]]

private lemma witnessQuatCoreNilp_sq :
    witnessQuatCoreNilp ^ 2 = Matrix.of ![![(-1 : ℍ[ℝ]), 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    · simp only [sq, witnessQuatCoreNilp, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      ext <;> simp [qJ, qK]

private lemma witnessQuatCoreNilp_pow_zero_zero :
    ∀ k : ℕ, (witnessQuatCoreNilp ^ k) 0 0 = qJ ^ k
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, witnessQuatCoreNilp_pow_zero_zero k,
      pow_succ]
    simp [witnessQuatCoreNilp]

private lemma isDrazinInverseOf_witnessQuatCoreNilp :
    IsDrazinInverseOf witnessQuatCoreNilp witnessQuatCoreNilpDrazin 2 := by
  rw [isDrazinInverseOf_iff, Commute, SemiconjBy, witnessQuatCoreNilp_sq]
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        · simp only [witnessQuatCoreNilp, witnessQuatCoreNilpDrazin, Matrix.mul_apply,
            Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
          ext <;> simp [qJ, qK]

/-- **Noncommutative `3 × 3` index-`2` quaternionic core–nilpotent witness**: there exists
`A : Matrix (Fin 3) (Fin 3) ℍ[ℝ]` with noncommuting entries `A 0 0 * A 1 2 ≠ A 1 2 * A 0 0`,
exact Drazin index `2`, neither group invertible nor nilpotent, nontrivial core and nilpotent parts,
`(corePart A).divRingRank = 1`, and `nilpotentPart A ^ 2 = 0`. -/
theorem exists_quatCoreNilpotent_fin_three_index_two_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℍ[ℝ],
      A 0 0 * A 1 2 ≠ A 1 2 * A 0 0 ∧
      drazinIndex A = 2 ∧
      ¬ IsGroupInvertible A ∧
      ¬ IsNilpotent A ∧
      corePart A ≠ 0 ∧
      nilpotentPart A ≠ 0 ∧
      (corePart A).divRingRank = 1 ∧
      nilpotentPart A ^ 2 = 0 := by
  have hd : drazinInverse witnessQuatCoreNilp = witnessQuatCoreNilpDrazin :=
    isDrazinInverseOf_witnessQuatCoreNilp.eq_drazinInverse.symm
  have hcore : corePart witnessQuatCoreNilp =
      Matrix.of ![![qJ, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
    rw [corePart_def, hd]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      · simp only [witnessQuatCoreNilp, witnessQuatCoreNilpDrazin, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        ext <;> simp [qJ, qK]
  have hnilp : nilpotentPart witnessQuatCoreNilp =
      Matrix.of ![![(0 : ℍ[ℝ]), 0, 0], ![0, 0, qK], ![0, 0, 0]] := by
    rw [nilpotentPart_def, hcore]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [witnessQuatCoreNilp]
  have hnot_group : ¬ IsGroupInvertible witnessQuatCoreNilp := by
    intro h
    obtain ⟨X, hX⟩ := isGroupInvertible_iff.mp h
    have hXd : X = drazinInverse witnessQuatCoreNilp := hX.eq_drazinInverse
    have hpow : witnessQuatCoreNilp * X * witnessQuatCoreNilp = witnessQuatCoreNilp := by
      simpa using hX.pow_mul_self
    rw [hXd, ← corePart_def, hcore] at hpow
    have h12 := congrFun (congrFun hpow 1) 2
    have himK := congrArg QuaternionAlgebra.imK h12
    simp [witnessQuatCoreNilp] at himK
  have hidx : drazinIndex witnessQuatCoreNilp = 2 := by
    refine le_antisymm isDrazinInverseOf_witnessQuatCoreNilp.drazinIndex_le ?_
    by_contra! hlt
    exact hnot_group (isGroupInvertible_quaternion_iff_drazinIndex_le_one.mpr (by omega))
  have hnot_nil : ¬ IsNilpotent witnessQuatCoreNilp := by
    rintro ⟨k, hk⟩
    have h00 := congrFun (congrFun hk 0) 0
    rw [witnessQuatCoreNilp_pow_zero_zero, Matrix.zero_apply] at h00
    have hqJ : qJ ≠ 0 := fun h0 ↦ by
      have himJ := congrArg QuaternionAlgebra.imJ h0
      simp at himJ
    exact pow_ne_zero k hqJ h00
  have hcore_ne : corePart witnessQuatCoreNilp ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hcore] at h00
    have himJ := congrArg QuaternionAlgebra.imJ h00
    simp [qJ] at himJ
  have hnilp_ne : nilpotentPart witnessQuatCoreNilp ≠ 0 := by
    intro h0
    have h12 := congrFun (congrFun h0 1) 2
    rw [hnilp] at h12
    have himK := congrArg QuaternionAlgebra.imK h12
    simp [qK] at himK
  have hcore_rk : (corePart witnessQuatCoreNilp).divRingRank = 1 := by
    have hrange : (corePart witnessQuatCoreNilp).rightColSpace =
        Submodule.span ℍ[ℝ]ᵐᵒᵖ ({Pi.single 0 (1 : ℍ[ℝ])} : Set (Fin 3 → ℍ[ℝ])) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hv : corePart witnessQuatCoreNilp *ᵥ v =
            MulOpposite.op (qJ * v 0) • Pi.single 0 (1 : ℍ[ℝ]) := by
          refine funext fun i ↦ ?_
          fin_cases i <;>
            simp [hcore, mulVec, dotProduct, Fin.sum_univ_three]
        rw [rightMulVecLin_apply, hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_le]
        rintro _ ⟨rfl⟩
        refine ⟨Pi.single 0 (-qJ), ?_⟩
        refine funext fun i ↦ ?_
        fin_cases i <;>
          · simp only [rightMulVecLin_apply, hcore, mulVec, dotProduct, Fin.sum_univ_three,
              Matrix.of_apply, Pi.single_apply]
            refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qJ]
    rw [divRingRank_def, hrange, finrank_span_singleton]
    intro h0
    have h1 : (1 : ℍ[ℝ]) = 0 := by simpa using congrFun h0 0
    exact one_ne_zero h1
  refine ⟨witnessQuatCoreNilp, ?_, hidx, hnot_group, hnot_nil, hcore_ne, hnilp_ne, hcore_rk, ?_⟩
  · intro hcomm
    have himI := congrArg QuaternionAlgebra.imI hcomm
    simp [witnessQuatCoreNilp, qJ, qK] at himI
    norm_num at himI
  · rw [hnilp]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three]

end NoncommutativeWitness

end Matrix
