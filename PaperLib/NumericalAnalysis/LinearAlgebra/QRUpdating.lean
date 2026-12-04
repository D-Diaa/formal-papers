module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.Analysis.Matrix.SubmatrixNorms
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# QR Updating, Givens Column-Deletion Downdating, and Block Singular-Value Bounds

This module develops structural updating and downdating algorithms for rectangular QR factorizations
over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), together with quantitative lower bounds on the smallest
singular value of block upper-triangular matrices:

1. **Matrix reindexing, column concatenation, and block unitary lifting**: `Matrix.appendCols`,
   `Matrix.diagUnitUnitary`, and invariance of `LinearMap.singularValues`,
   `Matrix.minSingularValue`, and the Euclidean spectral norm under index-equivalence reindexing.
2. **Block Householder / rectangular QR column-append updating and column sign-flip preservation**:
   updating `A = Q * R` upon appending `B` via unitary block lifting of the QR factorization of
   the bottom `(m - n) × k` block `C` of `Qᴴ * B` (`Matrix.qrAppendQ`, `Matrix.qrAppendR`,
   `Matrix.exists_qr_append_update`), plus general `Type*` column sign-flip QR preservation
   (`Matrix.colSignFlip_eq_mul_colSignFlip`, `Matrix.updateCol_neg_eq_mul_updateCol_neg`).
3. **Givens rotation QR column-deletion downdating**: single-step subdiagonal annihilation
   `Matrix.givensStepLeft`, column-major bottom-up Givens sweep (`Matrix.givensAdjStep`,
   `Matrix.givensColBottomUp`, `Matrix.givensSubdiagSweep`, `Matrix.givensSubdiagG`),
   single-column deletion `Matrix.exists_qr_deleteCol`, and multi-column deletion
   `Matrix.exists_qr_deleteCols` along any strictly monotone column map.
4. **Block upper-triangular smallest singular value lower bound**: exact sum-of-squares
   algebraic identity `Matrix.block_upperTriangular_quadratic_identity`, scalar bound
   `Matrix.block_upperTriangular_quadratic_bound`, rectangular and `Fin (r + s)` block lower bounds
   `Matrix.minSingularValue_fromBlocks_upperTriangular`,
   `Matrix.minSingularValue_fromBlocks_upperTriangular_of_opNorm`, and
   `Matrix.minSingularValue_reindex_fromBlocks_upperTriangular`, and QR-append coupling
   `Matrix.minSingularValue_appendCols_ge_of_qr`.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` and `Fin 3` witnesses over `ℝ`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### 1. Matrix column concatenation, block unitary lifting, and reindexing invariance -/

section AppendCols

variable {m n k : ℕ} {R : Type*}

/-- Horizontal concatenation `(A | B)` of `A : Matrix (Fin m) (Fin n) R` and
`B : Matrix (Fin m) (Fin k) R` into a `Fin m × Fin (n + k)` matrix. -/
def appendCols (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin k) R) :
    Matrix (Fin m) (Fin (n + k)) R :=
  of fun i ↦ Fin.append (A i) (B i)

/-- Definitional formula for `Matrix.appendCols`. -/
theorem appendCols_def (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin k) R) :
    appendCols A B = of fun i ↦ Fin.append (A i) (B i) := by rfl

/-- Evaluation of `Matrix.appendCols A B` on the left `Fin n` columns. -/
@[simp, grind =]
theorem appendCols_apply_castAdd (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin k) R)
    (i : Fin m) (j : Fin n) : appendCols A B i (Fin.castAdd k j) = A i j := by
  simp [appendCols_def]

/-- Evaluation of `Matrix.appendCols A B` on the right `Fin k` columns. -/
@[simp, grind =]
theorem appendCols_apply_natAdd (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin k) R)
    (i : Fin m) (j : Fin k) : appendCols A B i (Fin.natAdd n j) = B i j := by
  simp [appendCols_def]

/-- Identification of `Matrix.appendCols` with `Matrix.fromCols` reindexed along
`finSumFinEquiv`. -/
theorem appendCols_eq_reindex_fromCols (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin m) (Fin k) R) :
    appendCols A B = (fromCols A B).reindex (Equiv.refl _) finSumFinEquiv := by
  ext i j
  cases j using Fin.addCases with
  | left j => simp
  | right j => simp

/-- Left multiplication distributes over horizontal column concatenation:
`M * (A | B) = (M * A | M * B)`. -/
theorem mul_appendCols {l : ℕ} [NonUnitalNonAssocSemiring R] (M : Matrix (Fin l) (Fin m) R)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin k) R) :
    M * appendCols A B = appendCols (M * A) (M * B) := by
  ext i j
  cases j using Fin.addCases with
  | left j => simp [Matrix.mul_apply]
  | right j => simp [Matrix.mul_apply]

end AppendCols

section DiagUnitUnitary

variable {m n : ℕ} {R : Type*}

private def mSplitEquiv (hmn : n ≤ m) : Fin n ⊕ Fin (m - n) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))

@[simp]
private lemma mSplitEquiv_inl (hmn : n ≤ m) (i : Fin n) :
    mSplitEquiv hmn (Sum.inl i) = Fin.castLE hmn i := by
  ext; simp [mSplitEquiv]

@[simp]
private lemma mSplitEquiv_inr (hmn : n ≤ m) (i : Fin (m - n)) :
    mSplitEquiv hmn (Sum.inr i) = Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i) := by
  ext; simp [mSplitEquiv]

/-- Block-diagonal lifting `diag(I_n, U)` of an `(m - n) × (m - n)` matrix `U` into
`Matrix (Fin m) (Fin m) R` when `n ≤ m`. -/
def diagUnitUnitary [Zero R] [One R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) : Matrix (Fin m) (Fin m) R :=
  (fromBlocks 1 0 0 U).reindex (mSplitEquiv hmn) (mSplitEquiv hmn)

/-- Definitional formula for `Matrix.diagUnitUnitary`. -/
theorem diagUnitUnitary_def [Zero R] [One R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) :
    diagUnitUnitary hmn U =
      (fromBlocks 1 0 0 U).reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))) := by rfl

private lemma diagUnitUnitary_eq_reindex [Zero R] [One R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) :
    diagUnitUnitary hmn U = (fromBlocks 1 0 0 U).reindex (mSplitEquiv hmn) (mSplitEquiv hmn) := by
  rfl

/-- The identity matrix lifts to the identity matrix under `Matrix.diagUnitUnitary`. -/
@[simp, grind =]
theorem diagUnitUnitary_one [Zero R] [One R] (hmn : n ≤ m) :
    diagUnitUnitary hmn (1 : Matrix (Fin (m - n)) (Fin (m - n)) R) = 1 := by
  rw [diagUnitUnitary_eq_reindex]; simp [fromBlocks_one]

/-- Top-left block evaluation of `Matrix.diagUnitUnitary`. -/
@[simp, grind =]
theorem diagUnitUnitary_apply_castLE_castLE [Zero R] [One R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) (i j : Fin n) :
    diagUnitUnitary hmn U (Fin.castLE hmn i) (Fin.castLE hmn j) =
      (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [diagUnitUnitary_eq_reindex, ← mSplitEquiv_inl hmn i, ← mSplitEquiv_inl hmn j,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₁₁]

/-- Top-right block evaluation of `Matrix.diagUnitUnitary`. -/
@[simp, grind =]
theorem diagUnitUnitary_apply_castLE_natAdd [Zero R] [One R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) (i : Fin n) (j : Fin (m - n)) :
    diagUnitUnitary hmn U (Fin.castLE hmn i)
      (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n j)) = 0 := by
  rw [diagUnitUnitary_eq_reindex, ← mSplitEquiv_inl hmn i, ← mSplitEquiv_inr hmn j,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

/-- Bottom-left block evaluation of `Matrix.diagUnitUnitary`. -/
@[simp, grind =]
theorem diagUnitUnitary_apply_natAdd_castLE [Zero R] [One R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) (i : Fin (m - n)) (j : Fin n) :
    diagUnitUnitary hmn U (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i))
      (Fin.castLE hmn j) = 0 := by
  rw [diagUnitUnitary_eq_reindex, ← mSplitEquiv_inr hmn i, ← mSplitEquiv_inl hmn j,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

/-- Bottom-right block evaluation of `Matrix.diagUnitUnitary`. -/
@[simp, grind =]
theorem diagUnitUnitary_apply_natAdd_natAdd [Zero R] [One R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) (i j : Fin (m - n)) :
    diagUnitUnitary hmn U (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i))
      (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n j)) = U i j := by
  rw [diagUnitUnitary_eq_reindex, ← mSplitEquiv_inr hmn i, ← mSplitEquiv_inr hmn j,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₂₂]

/-- Multiplicativity of `Matrix.diagUnitUnitary`. -/
theorem diagUnitUnitary_mul [NonAssocSemiring R] (hmn : n ≤ m)
    (U V : Matrix (Fin (m - n)) (Fin (m - n)) R) :
    diagUnitUnitary hmn U * diagUnitUnitary hmn V = diagUnitUnitary hmn (U * V) := by
  rw [diagUnitUnitary_eq_reindex, diagUnitUnitary_eq_reindex, diagUnitUnitary_eq_reindex,
    reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp [reindex_apply]

/-- Conjugate transposition commutes with `Matrix.diagUnitUnitary`. -/
@[simp, grind =]
theorem conjTranspose_diagUnitUnitary [NonAssocSemiring R] [StarRing R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) :
    (diagUnitUnitary hmn U)ᴴ = diagUnitUnitary hmn Uᴴ := by
  rw [diagUnitUnitary_eq_reindex, diagUnitUnitary_eq_reindex, conjTranspose_reindex,
    fromBlocks_conjTranspose]
  simp only [conjTranspose_one, conjTranspose_zero]

/-- `Matrix.diagUnitUnitary hmn U` is unitary if and only if `U` is unitary. -/
theorem diagUnitUnitary_mem_unitaryGroup_iff [CommRing R] [StarRing R] (hmn : n ≤ m)
    (U : Matrix (Fin (m - n)) (Fin (m - n)) R) :
    diagUnitUnitary hmn U ∈ unitaryGroup (Fin m) R ↔ U ∈ unitaryGroup (Fin (m - n)) R := by
  rw [diagUnitUnitary_eq_reindex, reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff]
  exact and_iff_right (Submonoid.one_mem _)

end DiagUnitUnitary

section ReindexSingularValues

variable {m n m' n' 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

private lemma singularValues_toEuclideanLin_reindex [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n 𝕜) :
    (A.reindex e₁ e₂).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  rw [reindex_apply, singularValues_toEuclideanLin_submatrix_equiv]

/-- Reindexing rows and columns along equivalences preserves `Matrix.minSingularValue`. -/
theorem minSingularValue_reindex [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n 𝕜) :
    (A.reindex e₁ e₂).minSingularValue = A.minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def, singularValues_toEuclideanLin_reindex,
    Fintype.card_congr e₂]

/-- Taking a submatrix along equivalences preserves `Matrix.minSingularValue`. -/
theorem minSingularValue_submatrix_equiv [DecidableEq n] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n 𝕜) :
    (A.submatrix e₁ e₂).minSingularValue = A.minSingularValue := by
  simpa [reindex_apply] using minSingularValue_reindex e₁.symm e₂.symm A

/-- Reindexing rows and columns along equivalences preserves the Euclidean operator norm. -/
theorem l2_opNorm_reindex_equiv [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n 𝕜) :
    ‖A.reindex e₁ e₂‖ = ‖A‖ := by
  rw [reindex_apply, l2_opNorm_submatrix_equiv]

end ReindexSingularValues

/-! ### 2. Rectangular QR column-append updating and column sign-flip preservation -/

section QRAppendUpdate

variable {m n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Bottom `(m - n) × k` block of `Qᴴ * B` when `n ≤ m`. -/
def qrBottomBlock (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) : Matrix (Fin (m - n)) (Fin k) 𝕜 :=
  (Qᴴ * B).submatrix (fun i ↦ Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i)) id

/-- Definitional formula for `Matrix.qrBottomBlock`. -/
theorem qrBottomBlock_def (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrBottomBlock hmn Q B =
      (Qᴴ * B).submatrix (fun i ↦ Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i)) id := by rfl

/-- Entrywise formula for `Matrix.qrBottomBlock`. -/
@[simp, grind =]
theorem qrBottomBlock_apply (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) (i : Fin (m - n)) (j : Fin k) :
    qrBottomBlock hmn Q B i j =
      (Qᴴ * B) (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i)) j := by rfl

/-- Unitary QR factor of the bottom `(m - n) × k` block `qrBottomBlock hmn Q B`. -/
noncomputable def qrAppendSubQ (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) : Matrix (Fin (m - n)) (Fin (m - n)) 𝕜 :=
  Classical.choose (exists_qr_factorization (qrBottomBlock hmn Q B))

/-- Upper-trapezoidal QR factor of the bottom `(m - n) × k` block `qrBottomBlock hmn Q B`. -/
noncomputable def qrAppendSubR (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) : Matrix (Fin (m - n)) (Fin k) 𝕜 :=
  Classical.choose (Classical.choose_spec (exists_qr_factorization (qrBottomBlock hmn Q B))).2

/-- Specification of the bottom-block QR factors `qrAppendSubQ` and `qrAppendSubR`. -/
theorem qrAppendSub_spec (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendSubQ hmn Q B ∈ unitaryGroup (Fin (m - n)) 𝕜 ∧
      (qrAppendSubR hmn Q B).IsUpperTrapezoidal ∧
      (∀ (i : Fin (m - n)) (j : Fin k), (i : ℕ) = (j : ℕ) →
        0 ≤ qrAppendSubR hmn Q B i j) ∧
      qrBottomBlock hmn Q B = qrAppendSubQ hmn Q B * qrAppendSubR hmn Q B := by
  have hspec := Classical.choose_spec (exists_qr_factorization (qrBottomBlock hmn Q B))
  have hrspec := Classical.choose_spec hspec.2
  exact ⟨hspec.1, hrspec.1, hrspec.2.1, hrspec.2.2⟩

/-- Updated unitary factor `Q'` for appending `B : Matrix (Fin m) (Fin k) 𝕜` to `A = Q * R`. -/
noncomputable def qrAppendQ (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  if hmn : n ≤ m then Q * diagUnitUnitary hmn (qrAppendSubQ hmn Q B) else Q

/-- Definitional formula for `Matrix.qrAppendQ`. -/
theorem qrAppendQ_def (Q : Matrix (Fin m) (Fin m) 𝕜) (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendQ (n := n) Q B =
      if hmn : n ≤ m then Q * diagUnitUnitary hmn (qrAppendSubQ hmn Q B) else Q := by rfl

/-- When `n ≤ m`, `qrAppendQ` multiplies `Q` on the right by the block-diagonal lift of
`qrAppendSubQ`. -/
theorem qrAppendQ_of_le (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendQ (n := n) Q B = Q * diagUnitUnitary hmn (qrAppendSubQ hmn Q B) := by
  rw [qrAppendQ_def, dite_eq_left hmn]

/-- When `m < n`, `qrAppendQ` leaves `Q` unchanged. -/
theorem qrAppendQ_of_lt (hmn : m < n) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendQ (n := n) Q B = Q := by
  rw [qrAppendQ_def, dite_eq_right (Nat.not_le_of_lt hmn)]

/-- Updated upper-trapezoidal factor `R'` for appending `B : Matrix (Fin m) (Fin k) 𝕜` to
`A = Q * R`. -/
noncomputable def qrAppendR (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) : Matrix (Fin m) (Fin (n + k)) 𝕜 :=
  if hmn : n ≤ m then
    (diagUnitUnitary hmn (qrAppendSubQ hmn Q B))ᴴ * appendCols R (Qᴴ * B)
  else
    appendCols R (Qᴴ * B)

/-- Definitional formula for `Matrix.qrAppendR`. -/
theorem qrAppendR_def (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendR Q R B =
      if hmn : n ≤ m then
        (diagUnitUnitary hmn (qrAppendSubQ hmn Q B))ᴴ * appendCols R (Qᴴ * B)
      else
        appendCols R (Qᴴ * B) := by rfl

/-- When `n ≤ m`, `qrAppendR` multiplies `appendCols R (Qᴴ * B)` on the left by the conjugate
transpose of the block-diagonal unitary lift. -/
theorem qrAppendR_of_le (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (R : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendR Q R B =
      (diagUnitUnitary hmn (qrAppendSubQ hmn Q B))ᴴ * appendCols R (Qᴴ * B) := by
  rw [qrAppendR_def, dite_eq_left hmn]

/-- When `m < n`, `qrAppendR` equals `appendCols R (Qᴴ * B)`. -/
theorem qrAppendR_of_lt (hmn : m < n) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (R : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendR Q R B = appendCols R (Qᴴ * B) := by
  rw [qrAppendR_def, dite_eq_right (Nat.not_le_of_lt hmn)]

/-- If `Q ∈ unitaryGroup (Fin m) 𝕜`, then `qrAppendQ Q B ∈ unitaryGroup (Fin m) 𝕜`. -/
theorem qrAppendQ_mem_unitaryGroup {Q : Matrix (Fin m) (Fin m) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin m) 𝕜) (B : Matrix (Fin m) (Fin k) 𝕜) :
    qrAppendQ (n := n) Q B ∈ unitaryGroup (Fin m) 𝕜 := by
  by_cases hmn : n ≤ m
  · rw [qrAppendQ_of_le hmn]
    exact Submonoid.mul_mem _ hQ
      ((diagUnitUnitary_mem_unitaryGroup_iff hmn _).mpr (qrAppendSub_spec hmn Q B).1)
  · rw [qrAppendQ_of_lt (Nat.lt_of_not_le hmn)]
    exact hQ

private lemma qrAppendR_blocks_eq (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    (qrAppendR Q R B).submatrix (mSplitEquiv hmn) (finSumFinEquiv (m := n) (n := k)) =
      fromBlocks (R.submatrix (Fin.castLE hmn) id)
        ((Qᴴ * B).submatrix (Fin.castLE hmn) id) 0 (qrAppendSubR hmn Q B) := by
  have hsub := qrAppendSub_spec hmn Q B
  have hU_re : (diagUnitUnitary hmn (qrAppendSubQ hmn Q B)).submatrix
      (mSplitEquiv hmn) (mSplitEquiv hmn) = fromBlocks 1 0 0 (qrAppendSubQ hmn Q B) := by
    rw [diagUnitUnitary_eq_reindex]; simp
  have hU_conj_re : (diagUnitUnitary hmn (qrAppendSubQ hmn Q B))ᴴ.submatrix
      (mSplitEquiv hmn) (mSplitEquiv hmn) = fromBlocks 1 0 0 (qrAppendSubQ hmn Q B)ᴴ := by
    rw [← conjTranspose_submatrix, hU_re, fromBlocks_conjTranspose]
    simp only [conjTranspose_one, conjTranspose_zero]
  have hbot_R : (R.submatrix (mSplitEquiv hmn ∘ Sum.inr) id) = 0 := by
    ext i j; simp only [Function.comp_apply, submatrix_apply, mSplitEquiv_inr, id_eq]
    exact isUpperTrapezoidal_iff.mp hR_trap _ _ (by simp; omega)
  have hApp_re : (appendCols R (Qᴴ * B)).submatrix (mSplitEquiv hmn) finSumFinEquiv =
      fromBlocks (R.submatrix (Fin.castLE hmn) id)
        ((Qᴴ * B).submatrix (Fin.castLE hmn) id) 0 (qrBottomBlock hmn Q B) := by
    ext (i | i) (j | j) <;> simp [fromBlocks, mSplitEquiv_inl, mSplitEquiv_inr]
    simpa using congrFun (congrFun hbot_R i) j
  rw [qrAppendR_of_le hmn, ← submatrix_mul_equiv _ _ _ (mSplitEquiv hmn), hU_conj_re, hApp_re,
    fromBlocks_multiply]
  have hQR : (qrAppendSubQ hmn Q B)ᴴ * qrBottomBlock hmn Q B = qrAppendSubR hmn Q B := by
    rw [hsub.2.2.2, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hsub.1, Matrix.one_mul]
  simp [hQR]

/-- Top-left `n × n` block of `Matrix.qrAppendR` agrees with `R` when `n ≤ m`. -/
theorem qrAppendR_submatrix_topLeft (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    (qrAppendR Q R B).submatrix (Fin.castLE hmn) (Fin.castAdd k) =
      R.submatrix (Fin.castLE hmn) id := by
  ext i j; simpa [mSplitEquiv_inl] using
    congrFun (congrFun (qrAppendR_blocks_eq hmn Q hR_trap B) (Sum.inl i)) (Sum.inl j)

/-- Top-right `n × k` block of `Matrix.qrAppendR` agrees with `Qᴴ * B` when `n ≤ m`. -/
theorem qrAppendR_submatrix_topRight (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    (qrAppendR Q R B).submatrix (Fin.castLE hmn) (Fin.natAdd n) =
      (Qᴴ * B).submatrix (Fin.castLE hmn) id := by
  ext i j; simpa [mSplitEquiv_inl] using
    congrFun (congrFun (qrAppendR_blocks_eq hmn Q hR_trap B) (Sum.inl i)) (Sum.inr j)

/-- Bottom-left `(m - n) × n` block of `Matrix.qrAppendR` vanishes when `n ≤ m`. -/
theorem qrAppendR_submatrix_bottomLeft (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    (qrAppendR Q R B).submatrix
        (fun i ↦ Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i)) (Fin.castAdd k) = 0 := by
  ext i j; simpa [mSplitEquiv_inr] using
    congrFun (congrFun (qrAppendR_blocks_eq hmn Q hR_trap B) (Sum.inr i)) (Sum.inl j)

/-- Bottom-right `(m - n) × k` block of `Matrix.qrAppendR` equals `qrAppendSubR hmn Q B`. -/
theorem qrAppendR_submatrix_bottomRight (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    (qrAppendR Q R B).submatrix
        (fun i ↦ Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i)) (Fin.natAdd n) =
      qrAppendSubR hmn Q B := by
  ext i j; simpa [mSplitEquiv_inr] using
    congrFun (congrFun (qrAppendR_blocks_eq hmn Q hR_trap B) (Sum.inr i)) (Sum.inr j)

/-- `Matrix.qrAppendR Q R B` is upper trapezoidal whenever `R` is upper trapezoidal. -/
theorem qrAppendR_isUpperTrapezoidal (Q : Matrix (Fin m) (Fin m) 𝕜)
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (B : Matrix (Fin m) (Fin k) 𝕜) : (qrAppendR Q R B).IsUpperTrapezoidal := by
  by_cases hmn : n ≤ m
  · have hblk := qrAppendR_blocks_eq hmn Q hR_trap B
    have hsub := qrAppendSub_spec hmn Q B
    rw [isUpperTrapezoidal_iff]; intro i j hji
    obtain ⟨si, rfl⟩ := (mSplitEquiv hmn).surjective i
    obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective j
    have hent := congrFun (congrFun hblk si) sj
    simp only [submatrix_apply] at hent; rw [hent]
    rcases si with i' | i' <;> rcases sj with j' | j'
    · exact isUpperTrapezoidal_iff.mp hR_trap _ _ (by simpa [mSplitEquiv_inl] using hji)
    · simp only [mSplitEquiv_inl, finSumFinEquiv_apply_right, Fin.val_castLE,
        Fin.val_natAdd] at hji; omega
    · simp
    · simp only [fromBlocks_apply₂₂]
      refine isUpperTrapezoidal_iff.mp hsub.2.1 i' j' ?_
      simp only [mSplitEquiv_inr, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd] at hji
      omega
  · rw [qrAppendR_of_lt (Nat.lt_of_not_le hmn), isUpperTrapezoidal_iff]; intro i j hji
    cases j using Fin.addCases with
    | left j' => simpa using isUpperTrapezoidal_iff.mp hR_trap i j' (by simpa using hji)
    | right j' =>
      have := i.isLt; have := Nat.lt_of_not_le hmn; simp only [Fin.val_natAdd] at hji; omega

/-- `Matrix.qrAppendR Q R B` has nonnegative real diagonal entries whenever `R` is upper
trapezoidal with nonnegative real diagonal entries. -/
theorem qrAppendR_diag_nonneg (Q : Matrix (Fin m) (Fin m) 𝕜)
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (hR_diag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ R i j)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    ∀ (i : Fin m) (j : Fin (n + k)), (i : ℕ) = (j : ℕ) → 0 ≤ qrAppendR Q R B i j := by
  by_cases hmn : n ≤ m
  · have hblk := qrAppendR_blocks_eq hmn Q hR_trap B
    have hsub := qrAppendSub_spec hmn Q B
    intro i j hij
    obtain ⟨si, rfl⟩ := (mSplitEquiv hmn).surjective i
    obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective j
    have hent := congrFun (congrFun hblk si) sj
    simp only [submatrix_apply] at hent; rw [hent]
    rcases si with i' | i' <;> rcases sj with j' | j'
    · exact hR_diag (Fin.castLE hmn i') j' (by simpa [mSplitEquiv_inl] using hij)
    · simp only [mSplitEquiv_inl, finSumFinEquiv_apply_right, Fin.val_castLE,
        Fin.val_natAdd] at hij; omega
    · simp only [mSplitEquiv_inr, finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_natAdd,
        Fin.val_castAdd] at hij; omega
    · simp only [fromBlocks_apply₂₂]
      refine hsub.2.2.1 i' j' ?_
      simp only [mSplitEquiv_inr, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd] at hij
      omega
  · rw [qrAppendR_of_lt (Nat.lt_of_not_le hmn)]; intro i j hij
    cases j using Fin.addCases with
    | left j' => simpa using hR_diag i j' (by simpa using hij)
    | right j' =>
      have := i.isLt; have := Nat.lt_of_not_le hmn; simp only [Fin.val_natAdd] at hij; omega

/-- Factorization identity for column-append QR updating:
`appendCols A B = qrAppendQ Q B * qrAppendR Q R B`. -/
theorem mul_qrAppend {A : Matrix (Fin m) (Fin n) 𝕜} {Q : Matrix (Fin m) (Fin m) 𝕜}
    {R : Matrix (Fin m) (Fin n) 𝕜} (hQ : Q ∈ unitaryGroup (Fin m) 𝕜) (hA : A = Q * R)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    appendCols A B = qrAppendQ (n := n) Q B * qrAppendR Q R B := by
  have hQQ : Q * Qᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.mp hQ
  have hbase : Q * appendCols R (Qᴴ * B) = appendCols A B := by
    rw [mul_appendCols, ← hA, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  by_cases hmn : n ≤ m
  · rw [qrAppendQ_of_le hmn, qrAppendR_of_le hmn]
    let U := diagUnitUnitary hmn (qrAppendSubQ hmn Q B)
    have hU : U ∈ unitaryGroup (Fin m) 𝕜 :=
      (diagUnitUnitary_mem_unitaryGroup_iff hmn _).mpr (qrAppendSub_spec hmn Q B).1
    have hUU : U * Uᴴ = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.mp hU
    calc appendCols A B = Q * appendCols R (Qᴴ * B) := hbase.symm
      _ = Q * ((U * Uᴴ) * appendCols R (Qᴴ * B)) := by rw [hUU, Matrix.one_mul]
      _ = (Q * U) * (Uᴴ * appendCols R (Qᴴ * B)) := by simp only [Matrix.mul_assoc]
  · rw [qrAppendQ_of_lt (Nat.lt_of_not_le hmn), qrAppendR_of_lt (Nat.lt_of_not_le hmn), hbase]

/-- Left multiplication by the unitary bottom-block factor preserves `minSingularValue`:
`(qrBottomBlock hmn Q B).minSingularValue = (qrAppendSubR hmn Q B).minSingularValue`. -/
theorem qrBottomBlock_minSingularValue_eq (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    (qrBottomBlock hmn Q B).minSingularValue = (qrAppendSubR hmn Q B).minSingularValue := by
  have hsub := qrAppendSub_spec hmn Q B
  rw [hsub.2.2.2, minSingularValue_def, minSingularValue_def,
    singularValues_toEuclideanLin_unitary_mul (qrAppendSubR hmn Q B) ⟨qrAppendSubQ hmn Q B, hsub.1⟩]

/-- Left multiplication by the unitary bottom-block factor preserves the Euclidean operator norm:
`‖qrBottomBlock hmn Q B‖ = ‖qrAppendSubR hmn Q B‖`. -/
theorem qrBottomBlock_l2_opNorm_eq (hmn : n ≤ m) (Q : Matrix (Fin m) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    ‖qrBottomBlock hmn Q B‖ = ‖qrAppendSubR hmn Q B‖ := by
  have hsub := qrAppendSub_spec hmn Q B
  rw [hsub.2.2.2, l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
    singularValues_toEuclideanLin_unitary_mul (qrAppendSubR hmn Q B) ⟨qrAppendSubQ hmn Q B, hsub.1⟩]

/-- **Block Householder / rectangular QR column-append updating theorem** (when `n ≤ m`):
given `A = Q * R` with `Q` unitary and `R` upper trapezoidal with nonnegative diagonal, appending
`B` yields an updated QR factorization `appendCols A B = Q' * R'` together with the bottom
`(m - n) × k` block factorization `C = Qsub * Rsub`, block equalities on `R'`, and preservation of
both `minSingularValue` and the Euclidean operator norm between `C` and `Rsub`. -/
theorem exists_qr_append_update (hmn : n ≤ m) {A : Matrix (Fin m) (Fin n) 𝕜}
    {Q : Matrix (Fin m) (Fin m) 𝕜} {R : Matrix (Fin m) (Fin n) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin m) 𝕜) (hR_trap : R.IsUpperTrapezoidal)
    (hR_diag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) (hA : A = Q * R)
    (B : Matrix (Fin m) (Fin k) 𝕜) :
    ∃ (Q' : Matrix (Fin m) (Fin m) 𝕜) (R' : Matrix (Fin m) (Fin (n + k)) 𝕜)
      (Qsub : Matrix (Fin (m - n)) (Fin (m - n)) 𝕜) (Rsub : Matrix (Fin (m - n)) (Fin k) 𝕜),
      Q' ∈ unitaryGroup (Fin m) 𝕜 ∧
      R'.IsUpperTrapezoidal ∧
      (∀ (i : Fin m) (j : Fin (n + k)), (i : ℕ) = (j : ℕ) → 0 ≤ R' i j) ∧
      appendCols A B = Q' * R' ∧
      Qsub ∈ unitaryGroup (Fin (m - n)) 𝕜 ∧
      Rsub.IsUpperTrapezoidal ∧
      (∀ (i : Fin (m - n)) (j : Fin k), (i : ℕ) = (j : ℕ) → 0 ≤ Rsub i j) ∧
      qrBottomBlock hmn Q B = Qsub * Rsub ∧
      Q' = Q * diagUnitUnitary hmn Qsub ∧
      R'.submatrix (Fin.castLE hmn) (Fin.castAdd k) = R.submatrix (Fin.castLE hmn) id ∧
      R'.submatrix (Fin.castLE hmn) (Fin.natAdd n) = (Qᴴ * B).submatrix (Fin.castLE hmn) id ∧
      R'.submatrix (fun i ↦ Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i))
        (Fin.castAdd k) = 0 ∧
      R'.submatrix (fun i ↦ Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd n i))
        (Fin.natAdd n) = Rsub ∧
      (qrBottomBlock hmn Q B).minSingularValue = Rsub.minSingularValue ∧
      ‖qrBottomBlock hmn Q B‖ = ‖Rsub‖ := by
  have hsub := qrAppendSub_spec hmn Q B
  exact ⟨qrAppendQ (n := n) Q B, qrAppendR Q R B, qrAppendSubQ hmn Q B, qrAppendSubR hmn Q B,
    qrAppendQ_mem_unitaryGroup hQ B, qrAppendR_isUpperTrapezoidal Q hR_trap B,
    qrAppendR_diag_nonneg Q hR_trap hR_diag B, mul_qrAppend hQ hA B, hsub.1, hsub.2.1, hsub.2.2.1,
    hsub.2.2.2, qrAppendQ_of_le hmn Q B, qrAppendR_submatrix_topLeft hmn Q hR_trap B,
    qrAppendR_submatrix_topRight hmn Q hR_trap B, qrAppendR_submatrix_bottomLeft hmn Q hR_trap B,
    qrAppendR_submatrix_bottomRight hmn Q hR_trap B, qrBottomBlock_minSingularValue_eq hmn Q B,
    qrBottomBlock_l2_opNorm_eq hmn Q B⟩

end QRAppendUpdate

section ColumnSignFlip

variable {l m n R : Type*}

/-- Flip the signs of all columns `j ∈ S` of a matrix `A : Matrix l n R`. -/
def colSignFlip [Neg R] [DecidableEq n] (S : Finset n) (A : Matrix l n R) : Matrix l n R :=
  of fun i j ↦ if j ∈ S then -A i j else A i j

/-- Definitional formula for `Matrix.colSignFlip`. -/
theorem colSignFlip_def [Neg R] [DecidableEq n] (S : Finset n) (A : Matrix l n R) :
    colSignFlip S A = of fun i j ↦ if j ∈ S then -A i j else A i j := by rfl

/-- Entrywise evaluation of `Matrix.colSignFlip`. -/
@[simp, grind =]
theorem colSignFlip_apply [Neg R] [DecidableEq n] (S : Finset n) (A : Matrix l n R)
    (i : l) (j : n) : colSignFlip S A i j = if j ∈ S then -A i j else A i j := by rfl

/-- Flipping a singleton column `{j₀}` equals `Matrix.updateCol A j₀ (-A.col j₀)`. -/
theorem colSignFlip_singleton [Neg R] [DecidableEq n] (j₀ : n) (A : Matrix l n R) :
    colSignFlip {j₀} A = A.updateCol j₀ (-A.col j₀) := by
  ext i j
  by_cases hj : j = j₀
  · subst hj; simp
  · simp [hj, updateCol_ne]

/-- Column sign flips preserve upper trapezoidality. -/
theorem colSignFlip_isUpperTrapezoidal {p q : ℕ} [NegZeroClass R]
    (S : Finset (Fin q)) {A : Matrix (Fin p) (Fin q) R} (hA : A.IsUpperTrapezoidal) :
    (colSignFlip S A).IsUpperTrapezoidal := by
  rw [isUpperTrapezoidal_iff]
  intro i j hji
  simp only [colSignFlip_apply]
  split_ifs <;> simp [isUpperTrapezoidal_iff.mp hA i j hji]

/-- Replacing a single column by its negation preserves upper trapezoidality. -/
theorem updateCol_neg_isUpperTrapezoidal {p q : ℕ} [NegZeroClass R]
    (j₀ : Fin q) {A : Matrix (Fin p) (Fin q) R} (hA : A.IsUpperTrapezoidal) :
    (A.updateCol j₀ (-A.col j₀)).IsUpperTrapezoidal := by
  simpa only [← colSignFlip_singleton] using colSignFlip_isUpperTrapezoidal {j₀} hA

/-- **Subset column sign-flip factorization preservation**: over any non-unital non-associative
ring, if `A = Q * R₀`, then flipping the signs of any subset `S` of columns preserves `Q` and
flips the signs of the same columns in `R₀`. -/
theorem colSignFlip_eq_mul_colSignFlip [Fintype m] [DecidableEq n] [NonUnitalNonAssocRing R]
    (S : Finset n) {A : Matrix l n R} {Q : Matrix l m R} {R₀ : Matrix m n R}
    (hA : A = Q * R₀) : colSignFlip S A = Q * colSignFlip S R₀ := by
  ext i j
  rw [colSignFlip_apply, hA, Matrix.mul_apply]
  by_cases hj : j ∈ S
  · simp [hj, Matrix.mul_apply, Finset.sum_neg_distrib, mul_neg]
  · simp [hj, Matrix.mul_apply]

/-- **Single-column sign-flip factorization preservation**: replacing column `j₀` of `A = Q * R₀`
by `-A.col j₀` preserves `Q` and replaces column `j₀` of `R₀` by `-R₀.col j₀`. -/
theorem updateCol_neg_eq_mul_updateCol_neg [Fintype m] [DecidableEq n] [NonUnitalNonAssocRing R]
    (j₀ : n) {A : Matrix l n R} {Q : Matrix l m R} {R₀ : Matrix m n R}
    (hA : A = Q * R₀) :
    A.updateCol j₀ (-A.col j₀) = Q * R₀.updateCol j₀ (-R₀.col j₀) := by
  simpa only [← colSignFlip_singleton] using colSignFlip_eq_mul_colSignFlip {j₀} hA

end ColumnSignFlip

/-! ### 3. Givens rotation QR column-deletion downdating -/

section GivensDeleteCol

section GivensMulApply

variable {m n 𝕜 : Type*} [Fintype m] [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜]

/-- Row `p` of `givensMatrix p q c s * R` equals `c • row p + s • row q` when `p ≠ q`. -/
theorem givensMatrix_mul_apply_left {p q : m} (hpq : p ≠ q) (c s : 𝕜) (R : Matrix m n 𝕜)
    (j : n) : (givensMatrix p q c s * R) p j = c * R p j + s * R q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase p).erase q, givensMatrix p q c s p x * R x j = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [givensMatrix_apply_of_ne_col hxp hxq, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hxp),
      zero_mul]
  rw [givensMatrix_apply_pp, givensMatrix_apply_pq hpq, hrest, add_zero]

/-- Row `q` of `givensMatrix p q c s * R` equals `(-star s) • row p + star c • row q` when
`p ≠ q`. -/
theorem givensMatrix_mul_apply_right {p q : m} (hpq : p ≠ q) (c s : 𝕜) (R : Matrix m n 𝕜)
    (j : n) : (givensMatrix p q c s * R) q j = -star s * R p j + star c * R q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase p).erase q, givensMatrix p q c s q x * R x j = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [givensMatrix_apply_of_ne_col hxp hxq, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hxq),
      zero_mul]
  rw [givensMatrix_apply_qp hpq, givensMatrix_apply_qq hpq, hrest, add_zero]

/-- Left multiplication by `givensMatrix p q c s` leaves every row `r ≠ p, q` unchanged. -/
theorem givensMatrix_mul_apply_of_ne {p q r : m} (hrp : r ≠ p) (hrq : r ≠ q) (c s : 𝕜)
    (R : Matrix m n 𝕜) (j : n) : (givensMatrix p q c s * R) r j = R r j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [givensMatrix_apply_of_ne_row hrp hrq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  · intro x _ hxr
    rw [givensMatrix_apply_of_ne_row hrp hrq, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hxr),
      zero_mul]
  · intro hr_not
    exact absurd (Finset.mem_univ r) hr_not

end GivensMulApply

section GivensSweep

variable {m n : Type*} [Fintype m] [DecidableEq m] {𝕜 : Type*} [RCLike 𝕜]

/-- **Single-step Givens subdiagonal annihilation**: for `p ≠ q`, left-multiplying `R` by
`G = givensMatrix p q (givensCos (R p col) (R q col)) (givensSin (R p col) (R q col))` produces a
unitary matrix `G ∈ unitaryGroup m 𝕜` that annihilates `(G * R) q col = 0`, sets the pivot to
`(G * R) p col = √(‖R p col‖² + ‖R q col‖²)`, preserves all rows `r ≠ p, q`, and preserves
simultaneous zeros `R p col' = 0 ∧ R q col' = 0`. -/
theorem givensStepLeft (R : Matrix m n 𝕜) {p q : m} (hpq : p ≠ q) (col : n) :
    let G := givensMatrix p q (givensCos (R p col) (R q col)) (givensSin (R p col) (R q col))
    G ∈ unitaryGroup m 𝕜 ∧
      (G * R) q col = 0 ∧
      (G * R) p col = (Real.sqrt (‖R p col‖ ^ 2 + ‖R q col‖ ^ 2) : 𝕜) ∧
      (∀ (r : m) (j : n), r ≠ p → r ≠ q → (G * R) r j = R r j) ∧
      (∀ col' : n, R p col' = 0 → R q col' = 0 → (G * R) p col' = 0 ∧ (G * R) q col' = 0) := by
  intro G
  refine ⟨givensMatrix_mem_unitaryGroup hpq (norm_sq_givensCos_add_norm_sq_givensSin _ _),
    ?_, ?_, ?_, ?_⟩
  · rw [givensMatrix_mul_apply_right hpq]
    exact neg_star_givensSin_mul_add_star_givensCos_mul (R p col) (R q col)
  · rw [givensMatrix_mul_apply_left hpq]
    exact givensCos_mul_add_givensSin_mul (R p col) (R q col)
  · intro r j hrp hrq
    exact givensMatrix_mul_apply_of_ne hrp hrq _ _ R j
  · intro col' hp0 hq0
    rw [givensMatrix_mul_apply_left hpq, givensMatrix_mul_apply_right hpq, hp0, hq0]
    simp

end GivensSweep

section GivensDeleteFin

variable {m r : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- One adjacent-row planar Givens step eliminating row `row + 1` in column `c` using row `row`
as pivot when `row + 1 < m`. -/
noncomputable def givensAdjStep (c : Fin r) (row : ℕ)
    (acc : Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin r) 𝕜) :
    Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin r) 𝕜 :=
  if h : row + 1 < m then
    let p : Fin m := ⟨row, Nat.lt_of_succ_lt h⟩
    let q : Fin m := ⟨row + 1, h⟩
    let step := givensMatrix p q (givensCos (acc.2 p c) (acc.2 q c))
      (givensSin (acc.2 p c) (acc.2 q c))
    (step * acc.1, step * acc.2)
  else acc

/-- Definitional formula for `Matrix.givensAdjStep`. -/
theorem givensAdjStep_def (c : Fin r) (row : ℕ)
    (acc : Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin r) 𝕜) :
    givensAdjStep c row acc =
      if h : row + 1 < m then
        let p : Fin m := ⟨row, Nat.lt_of_succ_lt h⟩
        let q : Fin m := ⟨row + 1, h⟩
        let step := givensMatrix p q (givensCos (acc.2 p c) (acc.2 q c))
          (givensSin (acc.2 p c) (acc.2 q c))
        (step * acc.1, step * acc.2)
      else acc := by rfl

/-- Bottom-up Givens sweep on column `c`: eliminates rows `(c : ℕ) + k` down to `(c : ℕ) + 1`
in column `c` via `k` adjacent-row rotations. -/
noncomputable def givensColBottomUp (c : Fin r) :
    ℕ → Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin r) 𝕜 →
      Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin r) 𝕜
  | 0, acc => acc
  | k + 1, acc => givensColBottomUp c k (givensAdjStep c (c + k) acc)

/-- Column-major Givens sweep eliminating all subdiagonal entries below the band boundary
`b : Fin r → ℕ` across the first `t` columns of `R₀`. -/
noncomputable def givensSubdiagSweep (b : Fin r → ℕ) (R₀ : Matrix (Fin m) (Fin r) 𝕜) :
    ℕ → Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin r) 𝕜
  | 0 => (1, R₀)
  | t + 1 =>
    let acc := givensSubdiagSweep b R₀ t
    if ht : t < r then givensColBottomUp ⟨t, ht⟩ (b ⟨t, ht⟩ - t) acc else acc

/-- Left unitary product of planar Givens rotations produced by the column-major bottom-up
sweep on `R₀` with subdiagonal bandwidth profile `b`. -/
noncomputable def givensSubdiagG (b : Fin r → ℕ) (R₀ : Matrix (Fin m) (Fin r) 𝕜) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  (givensSubdiagSweep b R₀ r).1

/-- Definitional formula for `Matrix.givensSubdiagG`. -/
theorem givensSubdiagG_def (b : Fin r → ℕ) (R₀ : Matrix (Fin m) (Fin r) 𝕜) :
    givensSubdiagG b R₀ = (givensSubdiagSweep b R₀ r).1 := by rfl

private lemma givensColBottomUp_inv (b : Fin r → ℕ) (hb : Monotone b)
    (R₀ : Matrix (Fin m) (Fin r) 𝕜) (c : Fin r) :
    ∀ k ≤ b c - (c : ℕ),
    ∀ acc : Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin r) 𝕜,
      acc.1 ∈ unitaryGroup (Fin m) 𝕜 →
      acc.2 = acc.1 * R₀ →
      (∀ (i : Fin m) (j : Fin r), (j : ℕ) < (c : ℕ) → (j : ℕ) < (i : ℕ) → acc.2 i j = 0) →
      (∀ (i : Fin m) (j : Fin r), (c : ℕ) < (j : ℕ) → b j < (i : ℕ) → acc.2 i j = 0) →
      (∀ i : Fin m, (c : ℕ) + k < (i : ℕ) → acc.2 i c = 0) →
      let res := givensColBottomUp c k acc
      res.1 ∈ unitaryGroup (Fin m) 𝕜 ∧
        res.2 = res.1 * R₀ ∧
        (∀ (i : Fin m) (j : Fin r), (j : ℕ) < (c : ℕ) + 1 → (j : ℕ) < (i : ℕ) → res.2 i j = 0) ∧
        (∀ (i : Fin m) (j : Fin r), (c : ℕ) < (j : ℕ) → b j < (i : ℕ) → res.2 i j = 0) := by
  intro k
  induction k with
  | zero =>
    intro _ acc hG hM hleft hright hc
    refine ⟨hG, hM, fun i j hj hji ↦ ?_, hright⟩
    by_cases hjc : (j : ℕ) < (c : ℕ)
    · exact hleft i j hjc hji
    · obtain rfl : j = c := Fin.ext (by omega)
      exact hc i (by simpa using hji)
  | succ k ih =>
    intro hk acc hG hM hleft hright hc
    let row : ℕ := (c : ℕ) + k
    let acc' := givensAdjStep c row acc
    have hinv : acc'.1 ∈ unitaryGroup (Fin m) 𝕜 ∧ acc'.2 = acc'.1 * R₀ ∧
        (∀ (i : Fin m) (j : Fin r), (j : ℕ) < (c : ℕ) → (j : ℕ) < (i : ℕ) → acc'.2 i j = 0) ∧
        (∀ (i : Fin m) (j : Fin r), (c : ℕ) < (j : ℕ) → b j < (i : ℕ) → acc'.2 i j = 0) ∧
        (∀ i : Fin m, (c : ℕ) + k < (i : ℕ) → acc'.2 i c = 0) := by
      by_cases hrow : row + 1 < m
      · let p : Fin m := ⟨row, Nat.lt_of_succ_lt hrow⟩
        let q : Fin m := ⟨row + 1, hrow⟩
        let step := givensMatrix p q (givensCos (acc.2 p c) (acc.2 q c))
          (givensSin (acc.2 p c) (acc.2 q c))
        have hacc' : acc' = (step * acc.1, step * acc.2) := by
          simp only [acc', givensAdjStep_def, dite_eq_left hrow, step, p, q]
        rw [hacc']; dsimp only
        have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
        obtain ⟨hstep_unit, hstep_q, -, hstep_ne, hstep_zero⟩ := givensStepLeft acc.2 hpq c
        refine ⟨Submonoid.mul_mem _ hstep_unit hG, by rw [Matrix.mul_assoc, ← hM],
          fun i j hj hji ↦ ?_, fun i j hcj hbi ↦ ?_, fun i hi ↦ ?_⟩
        · have hp0 : acc.2 p j = 0 := hleft p j hj (by simp only [p, row]; omega)
          have hq0 : acc.2 q j = 0 := hleft q j hj (by simp only [q, row]; omega)
          by_cases hip : i = p
          · subst hip; exact (hstep_zero j hp0 hq0).1
          · by_cases hiq : i = q
            · subst hiq; exact (hstep_zero j hp0 hq0).2
            · rw [hstep_ne i j hip hiq]; exact hleft i j hj hji
        · have hbcj : row + 1 ≤ b j :=
            (by dsimp only [row]; omega : row + 1 ≤ b c).trans (hb (Fin.le_def.mpr hcj.le))
          have hip : i ≠ p := fun h ↦ by simp only [p, Fin.ext_iff] at h; omega
          have hiq : i ≠ q := fun h ↦ by simp only [q, Fin.ext_iff] at h; omega
          rw [hstep_ne i j hip hiq]; exact hright i j hcj hbi
        · by_cases hiq : i = q
          · subst hiq; exact hstep_q
          · have hi_ne : (i : ℕ) ≠ row + 1 := fun h ↦ hiq (Fin.ext h)
            have hip : i ≠ p := fun h ↦ by simp only [p, row, Fin.ext_iff] at h; omega
            have hi_gt : (c : ℕ) + (k + 1) < (i : ℕ) := by dsimp only [row] at hi_ne; omega
            rw [hstep_ne i c hip hiq]; exact hc i hi_gt
      · have hacc' : acc' = acc := by simp only [acc', givensAdjStep_def, dite_eq_right hrow]
        rw [hacc']; refine ⟨hG, hM, hleft, hright, fun i hi ↦ ?_⟩
        exfalso; have := i.isLt; dsimp only [row] at hrow; omega
    exact ih (by omega) acc' hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1 hinv.2.2.2.2

private lemma givensSubdiagSweep_inv (b : Fin r → ℕ) (hb : Monotone b)
    (R₀ : Matrix (Fin m) (Fin r) 𝕜)
    (hR₀ : ∀ (i : Fin m) (j : Fin r), b j < (i : ℕ) → R₀ i j = 0) (t : ℕ) :
    let res := givensSubdiagSweep b R₀ t
    res.1 ∈ unitaryGroup (Fin m) 𝕜 ∧
      res.2 = res.1 * R₀ ∧
      (∀ (i : Fin m) (j : Fin r), (j : ℕ) < t → (j : ℕ) < (i : ℕ) → res.2 i j = 0) ∧
      (∀ (i : Fin m) (j : Fin r), t ≤ (j : ℕ) → b j < (i : ℕ) → res.2 i j = 0) := by
  induction t with
  | zero =>
    refine ⟨Submonoid.one_mem _, ?_, ?_, ?_⟩
    · simp [givensSubdiagSweep, Matrix.one_mul]
    · intro _ j hj; omega
    · intro i j _ hbi; exact hR₀ i j hbi
  | succ t ih =>
    rcases ih with ⟨hG, hM, hleft, hright⟩
    let acc := givensSubdiagSweep b R₀ t
    by_cases ht : t < r
    · have hinv := givensColBottomUp_inv b hb R₀ ⟨t, ht⟩ (b ⟨t, ht⟩ - t) le_rfl acc hG hM hleft
        (fun i j hj hbi ↦ hright i j (Nat.le_of_lt hj) hbi)
        (fun i hi ↦ hright i ⟨t, ht⟩ le_rfl (by dsimp at hi ⊢; omega))
      change (givensColBottomUp ⟨t, ht⟩ (b ⟨t, ht⟩ - t) acc).1 ∈ _ ∧ _ at hinv
      simp only [givensSubdiagSweep, dite_eq_left ht]
      exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun i j hj hbi ↦ hinv.2.2.2 i j hj hbi⟩
    · rw [show givensSubdiagSweep b R₀ (t + 1) = acc by
        simp only [givensSubdiagSweep, dite_eq_right ht, acc]]
      refine ⟨hG, hM, fun i j hj hji ↦ hleft i j (by omega) hji, fun i j hj ↦ ?_⟩
      omega

/-- Unitarity of the column-major bottom-up Givens sweep product `givensSubdiagG`. -/
theorem givensSubdiagG_mem_unitaryGroup (b : Fin r → ℕ) (hb : Monotone b)
    (R₀ : Matrix (Fin m) (Fin r) 𝕜)
    (hR₀ : ∀ (i : Fin m) (j : Fin r), b j < (i : ℕ) → R₀ i j = 0) :
    givensSubdiagG b R₀ ∈ unitaryGroup (Fin m) 𝕜 :=
  (givensSubdiagSweep_inv b hb R₀ hR₀ r).1

/-- Upper trapezoidality of `givensSubdiagG b R₀ * R₀` whenever `b` is monotone and `R₀` vanishes
strictly below row `b j` in column `j`. -/
theorem givensSubdiagG_mul_isUpperTrapezoidal (b : Fin r → ℕ) (hb : Monotone b)
    (R₀ : Matrix (Fin m) (Fin r) 𝕜)
    (hR₀ : ∀ (i : Fin m) (j : Fin r), b j < (i : ℕ) → R₀ i j = 0) :
    (givensSubdiagG b R₀ * R₀).IsUpperTrapezoidal := by
  have hinv := givensSubdiagSweep_inv b hb R₀ hR₀ r
  rw [givensSubdiagG_def, ← hinv.2.1, isUpperTrapezoidal_iff]
  exact fun i j hji ↦ hinv.2.2.1 i j j.isLt hji

/-- **Givens upper-triangularization for deleted columns**: for any upper trapezoidal matrix
`R : Matrix (Fin m) (Fin n) 𝕜` and strictly monotone column selection `f : Fin r → Fin n`, the
column-major bottom-up Givens sweep `G := givensSubdiagG (fun c ↦ (f c : ℕ)) (R.submatrix id f)`
lies in `unitaryGroup (Fin m) 𝕜` and makes `G * R.submatrix id f` upper trapezoidal. -/
theorem exists_givens_deleteCols_upperTrapezoidal {n : ℕ}
    {R : Matrix (Fin m) (Fin n) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (f : Fin r → Fin n) (hf : StrictMono f) :
    let R₀ := R.submatrix id f
    let G := givensSubdiagG (fun c ↦ (f c : ℕ)) R₀
    G ∈ unitaryGroup (Fin m) 𝕜 ∧ (G * R₀).IsUpperTrapezoidal := by
  have hR₀ : ∀ (i : Fin m) (j : Fin r), (f j : ℕ) < (i : ℕ) → (R.submatrix id f) i j = 0 :=
    fun i j h ↦ isUpperTrapezoidal_iff.mp hR_trap i (f j) h
  exact ⟨givensSubdiagG_mem_unitaryGroup _ (fun _ _ h ↦ hf.monotone h) _ hR₀,
    givensSubdiagG_mul_isUpperTrapezoidal _ (fun _ _ h ↦ hf.monotone h) _ hR₀⟩

/-- **Givens upper-triangularization for a single deleted column**: removing column `j₀` from an
upper trapezoidal matrix `R` reduces `R.submatrix id j₀.succAbove` to upper trapezoidal form via
the column-major bottom-up Givens sweep `givensSubdiagG`. -/
theorem exists_givens_deleteCol_upperTrapezoidal {n : ℕ}
    {R : Matrix (Fin m) (Fin (n + 1)) 𝕜} (hR_trap : R.IsUpperTrapezoidal)
    (j₀ : Fin (n + 1)) :
    let R₀ := R.submatrix id j₀.succAbove
    let G := givensSubdiagG (fun c ↦ (j₀.succAbove c : ℕ)) R₀
    G ∈ unitaryGroup (Fin m) 𝕜 ∧ (G * R₀).IsUpperTrapezoidal :=
  exists_givens_deleteCols_upperTrapezoidal hR_trap j₀.succAbove (Fin.strictMono_succAbove j₀)

/-- **Givens QR multi-column deletion downdating**: given `A = Q * R` with
`Q ∈ unitaryGroup (Fin m) 𝕜` and `R` upper trapezoidal, deleting any columns outside a strictly
monotone map `f : Fin r → Fin n` yields a unitary Givens/phase matrix
`U ∈ unitaryGroup (Fin m) 𝕜` such that `Q' := Q * Uᴴ` is unitary, `R' := U * R.submatrix id f`
is upper trapezoidal with nonnegative real diagonal, and `A.submatrix id f = Q' * R'`. -/
theorem exists_qr_deleteCols {n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜}
    {Q : Matrix (Fin m) (Fin m) 𝕜} {R : Matrix (Fin m) (Fin n) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin m) 𝕜) (hR_trap : R.IsUpperTrapezoidal)
    (hA : A = Q * R) (f : Fin r → Fin n) (hf : StrictMono f) :
    ∃ U ∈ unitaryGroup (Fin m) 𝕜,
      let R₀ := R.submatrix id f
      let Q' := Q * Uᴴ
      let R' := U * R₀
      Q' ∈ unitaryGroup (Fin m) 𝕜 ∧
      R'.IsUpperTrapezoidal ∧
      (∀ (i : Fin m) (j : Fin r), (i : ℕ) = (j : ℕ) → 0 ≤ R' i j) ∧
      A.submatrix id f = Q' * R' := by
  let R₀ : Matrix (Fin m) (Fin r) 𝕜 := R.submatrix id f
  obtain ⟨hG, hGM_trap⟩ := exists_givens_deleteCols_upperTrapezoidal hR_trap f hf
  let G := givensSubdiagG (fun c ↦ (f c : ℕ)) R₀
  let M : Matrix (Fin m) (Fin r) 𝕜 := G * R₀
  let d : Fin m → 𝕜 := fun i ↦
    if h : (i : ℕ) < r then star (householderPhase (M i ⟨i, h⟩)) else 1
  let D : Matrix (Fin m) (Fin m) 𝕜 := diagonal d
  have hdi : ∀ i : Fin m, star (d i) * d i = 1 := by
    intro i
    by_cases hi : (i : ℕ) < r
    · have hd : d i = star (householderPhase (M i ⟨i, hi⟩)) := by simp only [d, dite_eq_left hi]
      rw [hd, RCLike.star_def, RCLike.conj_conj, RCLike.mul_conj]
      exact_mod_cast (by simp : ‖householderPhase (M i ⟨i, hi⟩)‖ ^ 2 = 1)
    · have hd : d i = 1 := by simp only [d, dite_eq_right hi]
      simp [hd]
  have hD : D ∈ unitaryGroup (Fin m) 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    convert diagonal_one (n := Fin m) (α := 𝕜) with i; exact hdi i
  let U : Matrix (Fin m) (Fin m) 𝕜 := D * G
  have hU : U ∈ unitaryGroup (Fin m) 𝕜 := Submonoid.mul_mem _ hD hG
  have hUU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hU
  refine ⟨U, hU, Submonoid.mul_mem _ hQ (Unitary.star_mem hU), ?_, ?_, ?_⟩
  · rw [show U * R₀ = D * M from Matrix.mul_assoc D G R₀, isUpperTrapezoidal_iff]
    intro i j hji
    simp only [D, diagonal_mul]
    rw [show M i j = 0 from isUpperTrapezoidal_iff.mp hGM_trap i j hji, mul_zero]
  · intro i j hij
    have hi : (i : ℕ) < r := hij ▸ j.isLt
    have hj_eq : (⟨i, hi⟩ : Fin r) = j := Fin.ext hij
    have hd : d i = star (householderPhase (M i ⟨i, hi⟩)) := by simp only [d, dite_eq_left hi]
    rw [show U * R₀ = D * M from Matrix.mul_assoc D G R₀]
    simp only [D, diagonal_mul, hd, hj_eq]
    rw [star_householderPhase_mul]; exact RCLike.ofReal_nonneg.mpr (norm_nonneg _)
  · calc A.submatrix id f = (Q * R).submatrix id f := by rw [hA]
      _ = Q * R₀ := by ext i j; simp [R₀, Matrix.mul_apply]
      _ = Q * ((Uᴴ * U) * R₀) := by rw [hUU, Matrix.one_mul]
      _ = (Q * Uᴴ) * (U * R₀) := by simp only [Matrix.mul_assoc]

/-- **Givens QR single-column deletion downdating**: specialization of `exists_qr_deleteCols`
to deleting column `j₀ : Fin (n + 1)` along `j₀.succAbove`. -/
theorem exists_qr_deleteCol {n : ℕ} {A : Matrix (Fin m) (Fin (n + 1)) 𝕜}
    {Q : Matrix (Fin m) (Fin m) 𝕜} {R : Matrix (Fin m) (Fin (n + 1)) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin m) 𝕜) (hR_trap : R.IsUpperTrapezoidal)
    (hA : A = Q * R) (j₀ : Fin (n + 1)) :
    ∃ U ∈ unitaryGroup (Fin m) 𝕜,
      let R₀ := R.submatrix id j₀.succAbove
      let Q' := Q * Uᴴ
      let R' := U * R₀
      Q' ∈ unitaryGroup (Fin m) 𝕜 ∧
      R'.IsUpperTrapezoidal ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ R' i j) ∧
      A.submatrix id j₀.succAbove = Q' * R' :=
  exists_qr_deleteCols hQ hR_trap hA j₀.succAbove (Fin.strictMono_succAbove j₀)

end GivensDeleteFin

end GivensDeleteCol

/-! ### 4. Block upper-triangular smallest singular value lower bound -/

section BlockMinSingularValue

/-- Exact sum-of-squares algebraic identity underlying the block upper-triangular singular value
lower bound. -/
theorem block_upperTriangular_quadratic_identity (s₀ b y p r : ℝ) :
    (s₀ ^ 2 + b ^ 2) *
        ((s₀ ^ 2 + b ^ 2 + y ^ 2) * ((s₀ * p - b * r) ^ 2 + y ^ 2 * r ^ 2) -
          s₀ ^ 2 * y ^ 2 * (p ^ 2 + r ^ 2)) =
      (s₀ * (s₀ ^ 2 + b ^ 2) * p - b * (s₀ ^ 2 + b ^ 2 + y ^ 2) * r) ^ 2 +
        s₀ ^ 2 * y ^ 4 * r ^ 2 := by
  ring

/-- Scalar quadratic lower bound for block upper-triangular energy estimation:
for `0 ≤ s₀ ≤ M`, `0 ≤ c ≤ y`, `b^2 + y^2 ≤ M^2`, and arbitrary `p, r : ℝ`,
`s₀^2 * c^2 * (p^2 + r^2) ≤ 2 * M^2 * ((s₀ * p - b * r)^2 + y^2 * r^2)`. -/
theorem block_upperTriangular_quadratic_bound {s₀ c M b y p r : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₀M : s₀ ≤ M) (hc : 0 ≤ c) (hc_y : c ≤ y) (hby : b ^ 2 + y ^ 2 ≤ M ^ 2) :
    s₀ ^ 2 * c ^ 2 * (p ^ 2 + r ^ 2) ≤
      2 * M ^ 2 * ((s₀ * p - b * r) ^ 2 + y ^ 2 * r ^ 2) := by
  rcases eq_or_lt_of_le hs₀ with rfl | hs₀_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · have hpos : 0 < s₀ ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hs₀_pos) (sq_nonneg _)
    have hid := block_upperTriangular_quadratic_identity s₀ b y p r
    have hrhs : 0 ≤ (s₀ * (s₀ ^ 2 + b ^ 2) * p - b * (s₀ ^ 2 + b ^ 2 + y ^ 2) * r) ^ 2 +
        s₀ ^ 2 * y ^ 4 * r ^ 2 := by positivity
    have hdiff : 0 ≤ (s₀ ^ 2 + b ^ 2 + y ^ 2) * ((s₀ * p - b * r) ^ 2 + y ^ 2 * r ^ 2) -
        s₀ ^ 2 * y ^ 2 * (p ^ 2 + r ^ 2) :=
      nonneg_of_mul_nonneg_right (hid ▸ hrhs) hpos
    have hmid : s₀ ^ 2 * y ^ 2 * (p ^ 2 + r ^ 2) ≤
        (s₀ ^ 2 + b ^ 2 + y ^ 2) * ((s₀ * p - b * r) ^ 2 + y ^ 2 * r ^ 2) :=
      sub_nonneg.mp hdiff
    have hc_sq : c ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hc hc_y 2
    have hM_sum : s₀ ^ 2 + b ^ 2 + y ^ 2 ≤ 2 * M ^ 2 := by
      have hsM_sq : s₀ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs₀ hs₀M 2
      linarith
    have h1 : s₀ ^ 2 * c ^ 2 * (p ^ 2 + r ^ 2) ≤ s₀ ^ 2 * y ^ 2 * (p ^ 2 + r ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hc_sq (sq_nonneg s₀)
    have h2 : (s₀ ^ 2 + b ^ 2 + y ^ 2) * ((s₀ * p - b * r) ^ 2 + y ^ 2 * r ^ 2) ≤
        2 * M ^ 2 * ((s₀ * p - b * r) ^ 2 + y ^ 2 * r ^ 2) :=
      mul_le_mul_of_nonneg_right hM_sum (by positivity)
    exact h1.trans (hmid.trans h2)

/-- Lower bound on `Matrix.minSingularValue` from uniform Euclidean coercivity. -/
theorem le_minSingularValue_of_forall_mul_norm_le {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n 𝕜) {α : ℝ} (h : ∀ x : EuclideanSpace 𝕜 n, α * ‖x‖ ≤ ‖A.toEuclideanLin x‖) :
    α ≤ A.minSingularValue := by
  have hfin : 0 < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
    rw [finrank_euclideanSpace]
    exact Fintype.card_pos
  let k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    ⟨Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1, Nat.sub_lt hfin Nat.one_pos⟩
  let v : EuclideanSpace 𝕜 n := A.toEuclideanLin.rightSingularBasis k
  have hv_norm : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one k
  have hAv : ‖A.toEuclideanLin v‖ = A.minSingularValue := by
    have hk_val : (k : ℕ) = Fintype.card n - 1 := by simp [k, finrank_euclideanSpace]
    rw [A.toEuclideanLin.norm_apply_rightSingularBasis k, hk_val, minSingularValue_def]
  simpa only [hv_norm, mul_one, hAv] using h v

private lemma fromBlocks_upper_norm_sq {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (R : Matrix m₁ n₁ 𝕜) (B : Matrix m₁ n₂ 𝕜) (C : Matrix m₂ n₂ 𝕜)
    (z₁ : EuclideanSpace 𝕜 n₁) (z₂ : EuclideanSpace 𝕜 n₂) :
    let z : EuclideanSpace 𝕜 (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim z₁.ofLp z₂.ofLp)
    ‖z‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 ∧
      ‖(fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C).toEuclideanLin z‖ ^ 2 =
        ‖R.toEuclideanLin z₁ + B.toEuclideanLin z₂‖ ^ 2 + ‖C.toEuclideanLin z₂‖ ^ 2 := by
  intro z
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    rfl
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [toLpLin_apply, Matrix.mulVec, dotProduct, fromBlocks, z, Fintype.sum_sum_type]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [toLpLin_apply, Matrix.mulVec, dotProduct, fromBlocks, z, Fintype.sum_sum_type]

/-- **Block upper-triangular smallest singular value lower bound** for rectangular or square
block matrices `fromBlocks R B 0 C` over `𝕜 ∈ {ℝ, ℂ}`:
`R.minSingularValue * C.minSingularValue / (Real.sqrt 2 * M) ≤
(fromBlocks R B 0 C).minSingularValue`. -/
theorem minSingularValue_fromBlocks_upperTriangular {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (R : Matrix m₁ n₁ 𝕜) (B : Matrix m₁ n₂ 𝕜) (C : Matrix m₂ n₂ 𝕜)
    {M : ℝ} (hM : 0 < M) (hRM : R.minSingularValue ≤ M) (hCM : C.minSingularValue ≤ M)
    (hcol : ∀ z₂ : EuclideanSpace 𝕜 n₂,
      ‖B.toEuclideanLin z₂‖ ^ 2 + ‖C.toEuclideanLin z₂‖ ^ 2 ≤ M ^ 2 * ‖z₂‖ ^ 2) :
    R.minSingularValue * C.minSingularValue / (Real.sqrt 2 * M) ≤
      (Matrix.fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C).minSingularValue := by
  by_cases hn₁ : IsEmpty n₁
  · simp [minSingularValue_of_isEmpty, minSingularValue_nonneg]
  by_cases hn₂ : IsEmpty n₂
  · simp [minSingularValue_of_isEmpty, minSingularValue_nonneg]
  have : Nonempty n₁ := not_isEmpty_iff.mp hn₁
  have : Nonempty n₂ := not_isEmpty_iff.mp hn₂
  refine le_minSingularValue_of_forall_mul_norm_le _ fun z ↦ ?_
  let z₁ : EuclideanSpace 𝕜 n₁ := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
  let z₂ : EuclideanSpace 𝕜 n₂ := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
  have hz_eq : WithLp.toLp 2 (Sum.elim z₁.ofLp z₂.ofLp) = z := by ext (i | i) <;> rfl
  obtain ⟨hz_sq, hAz_sq⟩ := by
    simpa only [hz_eq] using fromBlocks_upper_norm_sq R B C z₁ z₂
  set s₀ := R.minSingularValue; set c := C.minSingularValue; set p := ‖z₁‖; set r := ‖z₂‖
  have hs₀ : 0 ≤ s₀ := R.minSingularValue_nonneg
  have hc : 0 ≤ c := C.minSingularValue_nonneg
  have hp : 0 ≤ p := norm_nonneg _; have hr : 0 ≤ r := norm_nonneg _
  have hden_pos : 0 < Real.sqrt 2 * M := mul_pos (Real.sqrt_pos.mpr two_pos) hM
  have hden_sq : (Real.sqrt 2 * M) ^ 2 = 2 * M ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hsq_bound : (s₀ * c / (Real.sqrt 2 * M) * ‖z‖) ^ 2 ≤
      ‖(fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C).toEuclideanLin z‖ ^ 2 := by
    rw [mul_pow, div_pow, hden_sq, mul_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
      hz_sq, hAz_sq, mul_comm _ (2 * M ^ 2)]
    by_cases hr0 : r = 0
    · have hz₂_zero : z₂ = 0 := norm_eq_zero.mp hr0
      have hRz₁ : (s₀ * p) ^ 2 ≤ ‖R.toEuclideanLin z₁‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hs₀ hp) (R.minSingularValue_mul_norm_le z₁) 2
      have hc_sq : c ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hc hCM 2
      rw [mul_pow] at hRz₁
      calc s₀ ^ 2 * c ^ 2 * (p ^ 2 + r ^ 2) = c ^ 2 * (s₀ ^ 2 * p ^ 2) := by simp [hr0]; ring
        _ ≤ M ^ 2 * ‖R.toEuclideanLin z₁‖ ^ 2 :=
          mul_le_mul hc_sq hRz₁ (by positivity) (by positivity)
        _ ≤ 2 * M ^ 2 * ‖R.toEuclideanLin z₁‖ ^ 2 := by
          nlinarith [sq_nonneg M, sq_nonneg ‖R.toEuclideanLin z₁‖]
        _ = 2 * M ^ 2 * (‖R.toEuclideanLin z₁ + B.toEuclideanLin z₂‖ ^ 2 +
            ‖C.toEuclideanLin z₂‖ ^ 2) := by simp [hz₂_zero]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      set b := ‖B.toEuclideanLin z₂‖ / r; set y := ‖C.toEuclideanLin z₂‖ / r
      have hby : b ^ 2 + y ^ 2 ≤ M ^ 2 := by
        rw [div_pow, div_pow, ← add_div, div_le_iff₀ (sq_pos_of_pos hr_pos)]; exact hcol z₂
      have hc_y : c ≤ y := (le_div_iff₀ hr_pos).mpr (C.minSingularValue_mul_norm_le z₂)
      have hBr : b * r = ‖B.toEuclideanLin z₂‖ := div_mul_cancel₀ _ hr0
      have hyr : y * r = ‖C.toEuclideanLin z₂‖ := div_mul_cancel₀ _ hr0
      by_cases hsp : b * r ≤ s₀ * p
      · have htri : s₀ * p - b * r ≤ ‖R.toEuclideanLin z₁ + B.toEuclideanLin z₂‖ := by
          have h1 : s₀ * p - b * r ≤ ‖R.toEuclideanLin z₁‖ - ‖B.toEuclideanLin z₂‖ := by
            linarith [R.minSingularValue_mul_norm_le z₁, hBr]
          have h2 : ‖R.toEuclideanLin z₁‖ - ‖B.toEuclideanLin z₂‖ ≤
              ‖R.toEuclideanLin z₁ + B.toEuclideanLin z₂‖ := by
            simpa only [norm_neg, sub_neg_eq_add] using
              norm_sub_norm_le (R.toEuclideanLin z₁) (-B.toEuclideanLin z₂)
          exact h1.trans h2
        have htri_sq := pow_le_pow_left₀ (sub_nonneg.mpr hsp) htri 2
        have hquad := block_upperTriangular_quadratic_bound hs₀ hRM hc hc_y hby (p := p) (r := r)
        calc s₀ ^ 2 * c ^ 2 * (p ^ 2 + r ^ 2) = (s₀ * c) ^ 2 * (p ^ 2 + r ^ 2) := by ring
          _ ≤ 2 * M ^ 2 * ((s₀ * p - b * r) ^ 2 + y ^ 2 * r ^ 2) := by
            simpa only [mul_pow] using hquad
          _ ≤ 2 * M ^ 2 * (‖R.toEuclideanLin z₁ + B.toEuclideanLin z₂‖ ^ 2 +
              ‖C.toEuclideanLin z₂‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← mul_pow, hyr]; exact add_le_add htri_sq le_rfl
      · have hsp_sq : s₀ ^ 2 * p ^ 2 ≤ b ^ 2 * r ^ 2 := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hs₀ hp) (lt_of_not_ge hsp).le 2
        have hb_sq : b ^ 2 ≤ M ^ 2 := le_trans (le_add_of_nonneg_right (sq_nonneg y)) hby
        have hs₀_sq : s₀ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs₀ hRM 2
        have hc_sq : c ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hc hc_y 2
        calc s₀ ^ 2 * c ^ 2 * (p ^ 2 + r ^ 2)
            = c ^ 2 * (s₀ ^ 2 * p ^ 2 + s₀ ^ 2 * r ^ 2) := by ring
          _ ≤ c ^ 2 * (b ^ 2 * r ^ 2 + s₀ ^ 2 * r ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hsp_sq le_rfl) (sq_nonneg c)
          _ = c ^ 2 * (b ^ 2 + s₀ ^ 2) * r ^ 2 := by ring
          _ ≤ y ^ 2 * (M ^ 2 + M ^ 2) * r ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hc_sq (add_le_add hb_sq hs₀_sq) (by positivity) (sq_nonneg y))
              (sq_nonneg r)
          _ = 2 * M ^ 2 * ‖C.toEuclideanLin z₂‖ ^ 2 := by rw [← hyr]; ring
          _ ≤ 2 * M ^ 2 * (‖R.toEuclideanLin z₁ + B.toEuclideanLin z₂‖ ^ 2 +
              ‖C.toEuclideanLin z₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  exact (pow_le_pow_iff_left₀ (mul_nonneg (div_nonneg (mul_nonneg hs₀ hc) hden_pos.le)
    (norm_nonneg z)) (norm_nonneg _) two_ne_zero).mp hsq_bound

/-- **Block upper-triangular smallest singular value lower bound from full operator norm**:
if `‖fromBlocks R B 0 C‖ ≤ M` with `0 < M`, then
`R.minSingularValue * C.minSingularValue / (Real.sqrt 2 * M) ≤
(fromBlocks R B 0 C).minSingularValue`. -/
theorem minSingularValue_fromBlocks_upperTriangular_of_opNorm {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (R : Matrix m₁ n₁ 𝕜) (B : Matrix m₁ n₂ 𝕜) (C : Matrix m₂ n₂ 𝕜)
    {M : ℝ} (hM : 0 < M) (hnorm : ‖Matrix.fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C‖ ≤ M) :
    R.minSingularValue * C.minSingularValue / (Real.sqrt 2 * M) ≤
      (Matrix.fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C).minSingularValue := by
  let A := Matrix.fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C
  have hcol : ∀ z₂ : EuclideanSpace 𝕜 n₂,
      ‖B.toEuclideanLin z₂‖ ^ 2 + ‖C.toEuclideanLin z₂‖ ^ 2 ≤ M ^ 2 * ‖z₂‖ ^ 2 := by
    intro z₂
    let z : EuclideanSpace 𝕜 (n₁ ⊕ n₂) :=
      WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace 𝕜 n₁).ofLp z₂.ofLp)
    obtain ⟨hz, hAz⟩ := fromBlocks_upper_norm_sq R B C 0 z₂
    have hzn : ‖z‖ = ‖z₂‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg z₂)).mp <| by
      dsimp only [z]; rw [hz, norm_zero, zero_pow two_ne_zero, zero_add]
    have hAz_eq : ‖A.toEuclideanLin z‖ ^ 2 =
        ‖B.toEuclideanLin z₂‖ ^ 2 + ‖C.toEuclideanLin z₂‖ ^ 2 := by
      change ‖(fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C).toEuclideanLin z‖ ^ 2 = _
      rw [hAz]; simp
    have hAz_le : ‖A.toEuclideanLin z‖ ≤ ‖A‖ * ‖z‖ := by
      simpa [toLpLin_apply] using A.l2_opNorm_mulVec z
    rw [hzn] at hAz_le
    have hle := hAz_le.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z₂))
    simpa [hAz_eq, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hRM : R.minSingularValue ≤ M := by
    refine R.minSingularValue_le_opNorm.trans ?_
    rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hM.le]
    intro z₁
    let z : EuclideanSpace 𝕜 (n₁ ⊕ n₂) :=
      WithLp.toLp 2 (Sum.elim z₁.ofLp (0 : EuclideanSpace 𝕜 n₂).ofLp)
    obtain ⟨hz, hAz⟩ := fromBlocks_upper_norm_sq R B C z₁ 0
    have hzn : ‖z‖ = ‖z₁‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg z₁)).mp <| by
      dsimp only [z]; rw [hz, norm_zero, zero_pow two_ne_zero, add_zero]
    have hAz_sq : ‖A.toEuclideanLin z‖ ^ 2 = ‖R.toEuclideanLin z₁‖ ^ 2 := by
      change ‖(fromBlocks R B (0 : Matrix m₂ n₁ 𝕜) C).toEuclideanLin z‖ ^ 2 = _
      rw [hAz]; simp
    have hAz_eq := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hAz_sq.symm
    have hAz_le : ‖A.toEuclideanLin z‖ ≤ ‖A‖ * ‖z‖ := by
      simpa [toLpLin_apply] using A.l2_opNorm_mulVec z
    rw [hzn] at hAz_le
    have hle := hAz_le.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z₁))
    simpa [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', hAz_eq] using hle
  have hCM : C.minSingularValue ≤ M := by
    refine C.minSingularValue_le_opNorm.trans ?_
    rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hM.le]
    intro z₂
    have hsq : ‖C.toEuclideanLin z₂‖ ^ 2 ≤ (M * ‖z₂‖) ^ 2 := by
      rw [mul_pow]; exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hcol z₂)
    simpa [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap'] using
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _)) two_ne_zero).mp hsq
  exact minSingularValue_fromBlocks_upperTriangular R B C hM hRM hCM hcol

/-- `Fin (r + s)` reindexed version of `Matrix.minSingularValue_fromBlocks_upperTriangular`. -/
theorem minSingularValue_reindex_fromBlocks_upperTriangular {r₁ r₂ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (R : Matrix (Fin r₁) (Fin s) 𝕜) (B : Matrix (Fin r₁) (Fin r₂) 𝕜)
    (C : Matrix (Fin r₂) (Fin r₂) 𝕜) {M : ℝ} (hM : 0 < M)
    (hRM : R.minSingularValue ≤ M) (hCM : C.minSingularValue ≤ M)
    (hcol : ∀ z₂ : EuclideanSpace 𝕜 (Fin r₂),
      ‖B.toEuclideanLin z₂‖ ^ 2 + ‖C.toEuclideanLin z₂‖ ^ 2 ≤ M ^ 2 * ‖z₂‖ ^ 2) :
    R.minSingularValue * C.minSingularValue / (Real.sqrt 2 * M) ≤
      ((Matrix.fromBlocks R B (0 : Matrix (Fin r₂) (Fin s) 𝕜) C).reindex
        finSumFinEquiv finSumFinEquiv).minSingularValue := by
  rw [minSingularValue_reindex]
  exact minSingularValue_fromBlocks_upperTriangular R B C hM hRM hCM hcol

/-- Coupling QR column-append updating with the block upper-triangular singular value bound:
for `n ≤ m`, `A = Q * R` (`Q ∈ unitaryGroup`), and `‖appendCols A B‖ ≤ M` (`0 < M`), the
smallest singular value of `appendCols A B` is bounded below in terms of the leading `n × n` block
`R.submatrix (Fin.castLE hmn) id` and the bottom `(m - n) × k` block `qrBottomBlock hmn Q B`. -/
theorem minSingularValue_appendCols_ge_of_qr {m n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hmn : n ≤ m) {A : Matrix (Fin m) (Fin n) 𝕜} {Q : Matrix (Fin m) (Fin m) 𝕜}
    {R : Matrix (Fin m) (Fin n) 𝕜} (hQ : Q ∈ unitaryGroup (Fin m) 𝕜)
    (hR_trap : R.IsUpperTrapezoidal) (hA : A = Q * R)
    (B : Matrix (Fin m) (Fin k) 𝕜) {M : ℝ} (hM : 0 < M) (hnorm : ‖appendCols A B‖ ≤ M) :
    (R.submatrix (Fin.castLE hmn) id).minSingularValue *
        (qrBottomBlock hmn Q B).minSingularValue / (Real.sqrt 2 * M) ≤
      (appendCols A B).minSingularValue := by
  have hblk := qrAppendR_blocks_eq hmn Q hR_trap B
  have hQ' := qrAppendQ_mem_unitaryGroup (n := n) hQ B
  have hmul : appendCols A B = qrAppendQ (n := n) Q B * qrAppendR Q R B := mul_qrAppend hQ hA B
  have hsv_app : (appendCols A B).minSingularValue = (qrAppendR Q R B).minSingularValue := by
    rw [hmul, minSingularValue_def, minSingularValue_def,
      singularValues_toEuclideanLin_unitary_mul _ ⟨qrAppendQ (n := n) Q B, hQ'⟩]
  have hsv_blocks : (qrAppendR Q R B).minSingularValue =
      (fromBlocks (R.submatrix (Fin.castLE hmn) id) ((Qᴴ * B).submatrix (Fin.castLE hmn) id) 0
        (qrAppendSubR hmn Q B)).minSingularValue := by
    rw [← hblk, minSingularValue_submatrix_equiv]
  have hnorm_blocks : ‖fromBlocks (R.submatrix (Fin.castLE hmn) id)
      ((Qᴴ * B).submatrix (Fin.castLE hmn) id) 0 (qrAppendSubR hmn Q B)‖ ≤ M := by
    rw [← hblk, l2_opNorm_submatrix_equiv]
    have hnorm_eq : ‖appendCols A B‖ = ‖qrAppendR Q R B‖ := by
      rw [hmul, l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
        singularValues_toEuclideanLin_unitary_mul _ ⟨qrAppendQ (n := n) Q B, hQ'⟩]
    rwa [← hnorm_eq]
  rw [hsv_app, hsv_blocks, qrBottomBlock_minSingularValue_eq hmn Q B]
  exact minSingularValue_fromBlocks_upperTriangular_of_opNorm _ _ _ hM hnorm_blocks

end BlockMinSingularValue

/-! ### 5. Non-vacuity and sharpness witnesses (`Fin 2` and `Fin 3`) -/

section Witnesses

/-- Concrete `Fin 3` non-vacuity witness for QR column-append updating: appending `(1, 3, 4)ᵀ` to
`(1, 0, 0)ᵀ` produces a non-upper-trapezoidal concatenation whose bottom `2 × 1` block
`C = (3, 4)ᵀ` satisfies `C.minSingularValue = 5 = Rsub 0 0`. -/
theorem qrAppend_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin 3) (Fin 1) ℝ := of fun i _ ↦ ![1, 3, 4] i
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    let R : Matrix (Fin 3) (Fin 1) ℝ := A
    let C := qrBottomBlock (by decide : 1 ≤ 3) Q B
    let Q' := qrAppendQ (n := 1) Q B
    let R' := qrAppendR Q R B
    Q' ∈ unitaryGroup (Fin 3) ℝ ∧
      R'.IsUpperTrapezoidal ∧
      (∀ (i : Fin 3) (j : Fin 2), (i : ℕ) = (j : ℕ) → 0 ≤ R' i j) ∧
      appendCols A B = Q' * R' ∧
      ¬ (appendCols A B).IsUpperTrapezoidal ∧
      R' 0 0 = 1 ∧ R' 0 1 = 1 ∧ R' 1 1 = 5 ∧ R' 2 1 = 0 ∧
      C.minSingularValue = 5 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 3) (Fin 1) ℝ := of fun i _ ↦ ![1, 3, 4] i
  let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
  let R : Matrix (Fin 3) (Fin 1) ℝ := A
  have hQ : Q ∈ unitaryGroup (Fin 3) ℝ := Submonoid.one_mem _
  have hR_trap : R.IsUpperTrapezoidal := isUpperTrapezoidal_iff.mpr fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [R, A]
  have hR_diag : ∀ (i : Fin 3) (j : Fin 1), (i : ℕ) = (j : ℕ) → 0 ≤ R i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [R, A]
  have hA : A = Q * R := by simp [Q, R]
  have hnot_trap : ¬ (appendCols A B).IsUpperTrapezoidal := fun h ↦ by
    have h21 := isUpperTrapezoidal_iff.mp h 2 (Fin.natAdd 1 0) (by decide)
    rw [appendCols_apply_natAdd] at h21; simp [B] at h21
  let hmn : 1 ≤ 3 := by decide
  let C := qrBottomBlock hmn Q B
  have hC_entries : C 0 0 = 3 ∧ C 1 0 = 4 := by simp [C, qrBottomBlock_apply, Q, B]
  have hC_min : C.minSingularValue = 5 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hCe0 : ‖C.toEuclideanLin e0‖ = 5 := by
      have hsq : ‖C.toEuclideanLin e0‖ ^ 2 = 25 := by
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ i : Fin 2, ‖(C.toEuclideanLin e0).ofLp i‖ ^ 2 = 25
        rw [Fin.sum_univ_two]; simp [e0, toLpLin_apply, hC_entries.1, hC_entries.2]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)
    rw [minSingularValue_def, Fintype.card_fin, Nat.sub_self,
      C.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one
        (by simp [finrank_euclideanSpace]) he0, Finsupp.single_eq_same, hCe0]
  have hsub := qrAppendSub_spec hmn Q B
  let Rsub := qrAppendSubR hmn Q B
  have hRsub_10 : Rsub 1 0 = 0 := isUpperTrapezoidal_iff.mp hsub.2.1 1 0 (by decide)
  have hgram : Rsubᵀ * Rsub = Cᵀ * C := by
    have h1 := congrArg (fun M ↦ Mᵀ * M) hsub.2.2.2
    have hQsub_unit : (qrAppendSubQ hmn Q B)ᴴ * qrAppendSubQ hmn Q B = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hsub.1
    rw [conjTranspose_eq_transpose_of_trivial] at hQsub_unit
    calc Rsubᵀ * Rsub = Rsubᵀ * ((1 : Matrix (Fin (3 - 1)) (Fin (3 - 1)) ℝ) * Rsub) := by
          rw [Matrix.one_mul]
      _ = (qrAppendSubQ hmn Q B * Rsub)ᵀ * (qrAppendSubQ hmn Q B * Rsub) := by
        rw [← hQsub_unit, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Cᵀ * C := h1.symm
  have hRsub_00_sq : Rsub 0 0 ^ 2 = 25 := by
    have h00 : ∑ j : Fin 2, Rsub j 0 ^ 2 = ∑ j : Fin 2, C j 0 ^ 2 := by
      simpa [← sq, Matrix.mul_apply] using congrFun (congrFun hgram 0) 0
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hRsub_10, hC_entries.1, hC_entries.2] at h00
    linarith
  have hRsub_00 : Rsub 0 0 = 5 := by nlinarith [hsub.2.2.1 0 0 rfl]
  exact ⟨qrAppendQ_mem_unitaryGroup hQ B, qrAppendR_isUpperTrapezoidal Q hR_trap B,
    qrAppendR_diag_nonneg Q hR_trap hR_diag B, mul_qrAppend hQ hA B, hnot_trap,
    by simpa [R, A] using congrFun (congrFun (qrAppendR_submatrix_topLeft hmn Q hR_trap B) 0) 0,
    by simpa [Q, B] using congrFun (congrFun (qrAppendR_submatrix_topRight hmn Q hR_trap B) 0) 0,
    by simpa [Rsub, hRsub_00] using
      congrFun (congrFun (qrAppendR_submatrix_bottomRight hmn Q hR_trap B) 0) 0,
    by simpa [Rsub, hRsub_10] using
      congrFun (congrFun (qrAppendR_submatrix_bottomRight hmn Q hR_trap B) 1) 0,
    hC_min⟩

/-- Concrete `Fin 2` witness for `Matrix.givensStepLeft` eliminating `4` against `3` to yield
`(5, 0)ᵀ`. -/
theorem givensStepLeft_fin_two_witness :
    let R : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 3 else 4
    let G := givensMatrix (0 : Fin 2) 1 (givensCos (R 0 0) (R 1 0)) (givensSin (R 0 0) (R 1 0))
    G ∈ unitaryGroup (Fin 2) ℝ ∧ (G * R) 1 0 = 0 ∧ (G * R) 0 0 = 5 := by
  dsimp only
  let R : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 3 else 4
  obtain ⟨hG, hq, hp, -, -⟩ := givensStepLeft R (by decide : (0 : Fin 2) ≠ 1) 0
  refine ⟨hG, hq, ?_⟩
  rw [hp, show R 0 0 = 3 by simp [R], show R 1 0 = 4 by simp [R]]
  norm_num
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete `Fin 3` witness for Givens QR column-deletion downdating (`exists_qr_deleteCol`),
deleting column `0` from an upper-triangular `3 × 3` matrix whose `submatrix` is not upper
trapezoidal. -/
theorem qrDeleteCol_fin_three_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
      if i = 0 then ![2, 3, 1] j else if i = 1 then ![0, 4, 2] j else ![0, 0, 5] j
    ¬ (R.submatrix id (0 : Fin 3).succAbove).IsUpperTrapezoidal ∧
      ∃ U ∈ unitaryGroup (Fin 3) ℝ,
        let R₀ := R.submatrix id (0 : Fin 3).succAbove
        let Q' := (1 : Matrix (Fin 3) (Fin 3) ℝ) * Uᴴ
        let R' := U * R₀
        Q' ∈ unitaryGroup (Fin 3) ℝ ∧
        R'.IsUpperTrapezoidal ∧
        (∀ (i : Fin 3) (j : Fin 2), (i : ℕ) = (j : ℕ) → 0 ≤ R' i j) ∧
        R.submatrix id (0 : Fin 3).succAbove = Q' * R' := by
  dsimp only
  let R : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    if i = 0 then ![2, 3, 1] j else if i = 1 then ![0, 4, 2] j else ![0, 0, 5] j
  have hR_trap : R.IsUpperTrapezoidal := isUpperTrapezoidal_iff.mpr fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hnot_trap : ¬ (R.submatrix id (0 : Fin 3).succAbove).IsUpperTrapezoidal := fun h ↦ by
    have h10 := isUpperTrapezoidal_iff.mp h 1 0 (by decide)
    simp [R] at h10
  exact ⟨hnot_trap, exists_qr_deleteCol (Submonoid.one_mem _) hR_trap (Matrix.one_mul R).symm 0⟩

/-- Concrete `Fin 2` non-diagonal witness for `Matrix.minSingularValue_fromBlocks_upperTriangular`:
with `R = 1`, `B = 1`, `C = 1` over `Fin 1 × Fin 1`, `B ≠ 0` and
`1 / (√2 * √2) ≤ ((fromBlocks R B 0 C).reindex finSumFinEquiv finSumFinEquiv).minSingularValue`. -/
theorem minSingularValue_fromBlocks_upperTriangular_fin_two_witness :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    B ≠ 0 ∧
      1 / (Real.sqrt 2 * Real.sqrt 2) ≤
        ((fromBlocks R B (0 : Matrix (Fin 1) (Fin 1) ℝ) C).reindex
          finSumFinEquiv finSumFinEquiv).minSingularValue := by
  dsimp only
  refine ⟨one_ne_zero, ?_⟩
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).minSingularValue = 1 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    rw [minSingularValue_def, Fintype.card_fin, Nat.sub_self,
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one
        (by simp [finrank_euclideanSpace]) he0,
      Finsupp.single_eq_same]
    simp [toEuclideanLin, toLpLin_one, he0]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hcol : ∀ z₂ : EuclideanSpace ℝ (Fin 1),
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin z₂‖ ^ 2 +
        ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin z₂‖ ^ 2 ≤
      Real.sqrt 2 ^ 2 * ‖z₂‖ ^ 2 := fun z₂ ↦ by
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Real.sq_sqrt zero_le_two]
    linarith [sq_nonneg ‖z₂‖]
  have hle : (1 : Matrix (Fin 1) (Fin 1) ℝ).minSingularValue ≤ Real.sqrt 2 := by
    rw [h1]; nlinarith [Real.sq_sqrt zero_le_two]
  simpa only [h1, one_mul] using
    minSingularValue_reindex_fromBlocks_upperTriangular
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 hsqrt hle hle hcol

/-- Concrete sharpness witness for `Matrix.block_upperTriangular_quadratic_bound` achieving exact
equality `0 = 0` at `s₀ = 1, c = 0, M = 1, b = 1, y = 0, p = 1, r = 1` and strict satisfaction at
`s₀ = 1, c = 1, M = 2, b = 1, y = 1, p = 2, r = 1`. -/
theorem block_upperTriangular_quadratic_bound_witness :
    (1 : ℝ) ^ 2 * 0 ^ 2 * (1 ^ 2 + 1 ^ 2) =
        2 * 1 ^ 2 * ((1 * 1 - 1 * 1) ^ 2 + 0 ^ 2 * 1 ^ 2) ∧
      (1 : ℝ) ^ 2 * 1 ^ 2 * (2 ^ 2 + 1 ^ 2) ≤
        2 * 2 ^ 2 * ((1 * 2 - 1 * 1) ^ 2 + 1 ^ 2 * 1 ^ 2) :=
  ⟨by norm_num, block_upperTriangular_quadratic_bound
    (s₀ := 1) (c := 1) (M := 2) (b := 1) (y := 1) (p := 2) (r := 1)
    zero_le_one (by norm_num) zero_le_one le_rfl (by norm_num)⟩

end Witnesses

end Matrix
