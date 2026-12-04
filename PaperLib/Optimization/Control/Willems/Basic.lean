module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Gramian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Stacked Windows, Block Hankel Matrices, Persistency of Excitation, and LTI Trajectory Operators

Reusable foundational theory for discrete-time behavioral and data-driven control,
developing:

1. **Stacked windows and block Hankel matrices**: `Matrix.stackedWindow` and `Matrix.colBlockHankel`
   over arbitrary base types, with definitional APIs, linearity (`_zero`, `_add`, `_neg`, `_sub`,
   `_smul`), column-combination `mulVec` formulas, block-row splitting, and `Fin 1` window
   identifications.
2. **Persistency of excitation**: `Matrix.IsColPersistentlyExciting` over commutative semirings,
   with field characterizations via left-nullspace injectivity (`vecMul`), `mulVec` surjectivity,
   row linear independence, sample-length lower bounds, and downward depth monotonicity.
3. **Induced `ℓ₁` / `ℓ∞` operator norm complements and Hankel bounds**: `Matrix.entrySupNorm`,
   bridges from `Matrix.maxRowL1Norm` and `Matrix.maxColL1Norm` to `Matrix.Norms.Operator`,
   exact induced-norm attainability over `ℝ`, submultiplicativity under matrix multiplication,
   and quantitative `ℓ₁` / `ℓ∞` norm bounds for `Matrix.colBlockHankel`.
4. **LTI trajectory operators, observability left inverses, and state-estimation stability**:
   `Matrix.seqLtiOutput`, `Matrix.IsLtiTrajectory`, `Matrix.seqLtiBehavior`,
   `Matrix.extendedObservabilityMatrix`, `Matrix.revControllabilityMatrix`,
   `Matrix.ltiToeplitzMatrix`, finite-horizon trajectory and Hankel factorizations, the Gramian
   left inverse `Matrix.observabilityGramianLeftInv`, and quantitative `ℓ₁` / `ℓ∞` perturbation
   bounds for `Matrix.initStateEstimator` and `Matrix.termStateEstimator`.

## Main declarations

- `Matrix.stackedWindow`, `Matrix.colBlockHankel`, `Matrix.colBlockHankel_col`,
  `Matrix.colBlockHankel_mulVec_eq_sum`, `Matrix.colBlockHankel_split_rows`.
- `Matrix.IsColPersistentlyExciting`, `Matrix.isColPersistentlyExciting_iff_vecMul_injective`,
  `Matrix.isColPersistentlyExciting_iff_mulVec_surjective`,
  `Matrix.IsColPersistentlyExciting.mono_rows`, `Matrix.IsColPersistentlyExciting.mono_cols`,
  `Matrix.IsColPersistentlyExciting.mono_depth`,
  `Matrix.IsColPersistentlyExciting.mono_totalLength`.
- `Matrix.entrySupNorm`, `Matrix.norm_mulVec_le_entrySupNorm_mul`,
  `Matrix.maxRowL1Norm_mul_le_of_seminormed`,
  `Matrix.maxColL1Norm_mul_le_of_seminormed`, `Matrix.exists_norm_le_one_mulVec_eq_maxRowL1Norm`,
  `Matrix.exists_sum_norm_le_one_mulVec_eq_maxColL1Norm`, `Matrix.norm_blockHankel_mulVec_le`,
  `Matrix.maxColL1Norm_blockHankel_le`, `Matrix.maxRowL1Norm_blockHankel_le`.
- `Matrix.seqLtiOutput`, `Matrix.IsLtiTrajectory`, `Matrix.seqLtiBehavior`,
  `Matrix.extendedObservabilityMatrix`, `Matrix.revControllabilityMatrix`,
  `Matrix.ltiToeplitzMatrix`,
  `Matrix.stackedWindow_output_eq_extendedObservability_add_ltiToeplitz`,
  `Matrix.colBlockHankel_output_eq_extendedObservability_add_ltiToeplitz`,
  `Matrix.observabilityGramianLeftInv`,
  `Matrix.observabilityGramianLeftInv_mul_extendedObservabilityMatrix`,
  `Matrix.initStateEstimator`, `Matrix.termStateEstimator`,
  `Matrix.norm_initStateEstimator_sub_le`, `Matrix.sum_norm_initStateEstimator_sub_le`,
  `Matrix.norm_termStateEstimator_sub_le`, `Matrix.sum_norm_termStateEstimator_sub_le`.

## Source notes

None.
-/

@[expose] public section

namespace Matrix

open scoped NNReal

/-! ### 1. Stacked windows and block Hankel matrices -/

section StackedWindow

variable {R q : Type*}

/-- Equivalence reindexing `(Fin L₁ × q) ⊕ (Fin L₂ × q)` to `Fin (L₁ + L₂) × q`. -/
def blockRowEquiv (L₁ L₂ : ℕ) (q : Type*) :
    (Fin L₁ × q) ⊕ (Fin L₂ × q) ≃ Fin (L₁ + L₂) × q :=
  (Equiv.sumProdDistrib (Fin L₁) (Fin L₂) q).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl q))

/-- Left-summand evaluation of `Matrix.blockRowEquiv`. -/
@[simp]
lemma blockRowEquiv_inl (L₁ L₂ : ℕ) (q : Type*) (i : Fin L₁) (r : q) :
    blockRowEquiv L₁ L₂ q (Sum.inl (i, r)) = (Fin.castAdd L₂ i, r) := rfl

/-- Right-summand evaluation of `Matrix.blockRowEquiv`. -/
@[simp]
lemma blockRowEquiv_inr (L₁ L₂ : ℕ) (q : Type*) (j : Fin L₂) (r : q) :
    blockRowEquiv L₁ L₂ q (Sum.inr (j, r)) = (Fin.natAdd L₁ j, r) := rfl

/-- The stacked window of length `L` starting at index `a` extracted from a vector-valued
sequence `z : ℕ → q → R`, indexed by `(Fin L × q)`. -/
def stackedWindow (z : ℕ → q → R) (a L : ℕ) : Fin L × q → R :=
  fun p ↦ z (a + p.1) p.2

/-- Definitional unfolding of `Matrix.stackedWindow`. -/
theorem stackedWindow_def (z : ℕ → q → R) (a L : ℕ) :
    stackedWindow z a L = fun p ↦ z (a + p.1) p.2 := rfl

/-- Pointwise evaluation of `Matrix.stackedWindow`. -/
@[simp, grind =]
lemma stackedWindow_apply (z : ℕ → q → R) (a L : ℕ) (p : Fin L × q) :
    stackedWindow z a L p = z (a + p.1) p.2 := rfl

/-- Congruence for `Matrix.stackedWindow`: equality on `[a, a + L)` yields equal windows. -/
theorem stackedWindow_congr {z₁ z₂ : ℕ → q → R} {a L : ℕ}
    (hz : ∀ k, a ≤ k → k < a + L → z₁ k = z₂ k) :
    stackedWindow z₁ a L = stackedWindow z₂ a L := by
  ext ⟨i, r⟩
  exact congrFun (hz (a + i) (Nat.le_add_right a i) (Nat.add_lt_add_left i.isLt a)) r

/-- Time-shift compatibility for `Matrix.stackedWindow`. -/
theorem stackedWindow_add_time (z : ℕ → q → R) (a b L : ℕ) :
    stackedWindow z (a + b) L = stackedWindow (fun k ↦ z (a + k)) b L := by
  ext ⟨i, r⟩
  simp [Nat.add_assoc]

/-- Depth-1 stacked window identification. -/
theorem stackedWindow_fin_one (z : ℕ → q → R) (a : ℕ) (r : q) :
    stackedWindow z a 1 (0, r) = z a r := by
  simp

/-- Stacked window of the zero sequence is zero. -/
@[simp]
lemma stackedWindow_zero [Zero R] (a L : ℕ) :
    stackedWindow (0 : ℕ → q → R) a L = 0 := rfl

/-- Additivity of `Matrix.stackedWindow` in the sequence argument. -/
theorem stackedWindow_add [Add R] (z₁ z₂ : ℕ → q → R) (a L : ℕ) :
    stackedWindow (z₁ + z₂) a L = stackedWindow z₁ a L + stackedWindow z₂ a L := rfl

/-- Negation compatibility of `Matrix.stackedWindow`. -/
theorem stackedWindow_neg [Neg R] (z : ℕ → q → R) (a L : ℕ) :
    stackedWindow (-z) a L = -stackedWindow z a L := rfl

/-- Subtraction compatibility of `Matrix.stackedWindow`. -/
theorem stackedWindow_sub [Sub R] (z₁ z₂ : ℕ → q → R) (a L : ℕ) :
    stackedWindow (z₁ - z₂) a L = stackedWindow z₁ a L - stackedWindow z₂ a L := rfl

/-- Scalar homogeneity of `Matrix.stackedWindow`. -/
theorem stackedWindow_smul {S : Type*} [SMul S R] (c : S) (z : ℕ → q → R) (a L : ℕ) :
    stackedWindow (c • z) a L = c • stackedWindow z a L := rfl

/-- Splitting a stacked window of length `L₁ + L₂` along `Matrix.blockRowEquiv`. -/
theorem stackedWindow_comp_blockRowEquiv (z : ℕ → q → R) (a L₁ L₂ : ℕ) :
    stackedWindow z a (L₁ + L₂) ∘ blockRowEquiv L₁ L₂ q =
      Sum.elim (stackedWindow z a L₁) (stackedWindow z (a + L₁) L₂) := by
  funext p
  rcases p with ⟨i, r⟩ | ⟨j, r⟩ <;> simp [Nat.add_assoc]

/-- Prefix restriction of a stacked window of length `L₁ + L₂`. -/
@[simp]
lemma stackedWindow_castAdd (z : ℕ → q → R) (a L₁ L₂ : ℕ) (i : Fin L₁) (r : q) :
    stackedWindow z a (L₁ + L₂) (Fin.castAdd L₂ i, r) = stackedWindow z a L₁ (i, r) := rfl

/-- Suffix restriction of a stacked window of length `L₁ + L₂`. -/
theorem stackedWindow_natAdd (z : ℕ → q → R) (a L₁ L₂ : ℕ) (j : Fin L₂) (r : q) :
    stackedWindow z a (L₁ + L₂) (Fin.natAdd L₁ j, r) = stackedWindow z (a + L₁) L₂ (j, r) := by
  simp [Nat.add_assoc]

end StackedWindow

section ColBlockHankel

variable {R q : Type*}

/-- The depth-`L`, `M`-column block Hankel matrix of a sequence `z : ℕ → q → R`, whose `(i, r), j`
entry is `z (i + j) r`. -/
def colBlockHankel (z : ℕ → q → R) (L M : ℕ) : Matrix (Fin L × q) (Fin M) R :=
  Matrix.of fun p j ↦ z (p.1 + j) p.2

/-- Definitional unfolding of `Matrix.colBlockHankel`. -/
theorem colBlockHankel_def (z : ℕ → q → R) (L M : ℕ) :
    colBlockHankel z L M = Matrix.of fun (p : Fin L × q) (j : Fin M) ↦ z (p.1 + j) p.2 := rfl

/-- Entrywise evaluation of `Matrix.colBlockHankel`. -/
@[simp, grind =]
lemma colBlockHankel_apply (z : ℕ → q → R) (L M : ℕ) (p : Fin L × q) (j : Fin M) :
    colBlockHankel z L M p j = z (p.1 + j) p.2 := rfl

/-- Congruence for `Matrix.colBlockHankel` on the active time range `k < L + M - 1`. -/
theorem colBlockHankel_congr {z₁ z₂ : ℕ → q → R} {L M : ℕ}
    (hz : ∀ k < L + M - 1, z₁ k = z₂ k) :
    colBlockHankel z₁ L M = colBlockHankel z₂ L M := by
  ext ⟨i, r⟩ j
  exact congrFun (hz (i + j) (by omega)) r

/-- The `j`-th column of `Matrix.colBlockHankel z L M` is `Matrix.stackedWindow z j L`. -/
@[simp]
lemma colBlockHankel_col (z : ℕ → q → R) (L M : ℕ) (j : Fin M) :
    (colBlockHankel z L M).col j = stackedWindow z j L := by
  ext ⟨i, r⟩
  simp [Nat.add_comm]

/-- Block Hankel matrix of the zero sequence is zero. -/
@[simp]
lemma colBlockHankel_zero [Zero R] (L M : ℕ) :
    colBlockHankel (0 : ℕ → q → R) L M = 0 := rfl

/-- Additivity of `Matrix.colBlockHankel` in the sequence argument. -/
theorem colBlockHankel_add [Add R] (z₁ z₂ : ℕ → q → R) (L M : ℕ) :
    colBlockHankel (z₁ + z₂) L M = colBlockHankel z₁ L M + colBlockHankel z₂ L M := rfl

/-- Negation compatibility of `Matrix.colBlockHankel`. -/
theorem colBlockHankel_neg [Neg R] (z : ℕ → q → R) (L M : ℕ) :
    colBlockHankel (-z) L M = -colBlockHankel z L M := rfl

/-- Subtraction compatibility of `Matrix.colBlockHankel`. -/
theorem colBlockHankel_sub [Sub R] (z₁ z₂ : ℕ → q → R) (L M : ℕ) :
    colBlockHankel (z₁ - z₂) L M = colBlockHankel z₁ L M - colBlockHankel z₂ L M := rfl

/-- Scalar homogeneity of `Matrix.colBlockHankel`. -/
theorem colBlockHankel_smul {S : Type*} [SMul S R] (c : S) (z : ℕ → q → R) (L M : ℕ) :
    colBlockHankel (c • z) L M = c • colBlockHankel z L M := rfl

/-- Reindexing the rows of `Matrix.colBlockHankel z (L₁ + L₂) M` via `Matrix.blockRowEquiv`
partitions it into `fromRows (colBlockHankel z L₁ M) (colBlockHankel (fun k ↦ z (L₁ + k)) L₂ M)`. -/
theorem colBlockHankel_split_rows (z : ℕ → q → R) (L₁ L₂ M : ℕ) :
    (colBlockHankel z (L₁ + L₂) M).submatrix (blockRowEquiv L₁ L₂ q) id =
      Matrix.fromRows (colBlockHankel z L₁ M) (colBlockHankel (fun k ↦ z (L₁ + k)) L₂ M) := by
  ext (⟨i, r⟩ | ⟨j, r⟩) c
  · simp
  · simp [Nat.add_assoc]

/-- Column-truncation submatrix identity for `Matrix.colBlockHankel`. -/
theorem colBlockHankel_submatrix_cols_castLE (z : ℕ → q → R) (L : ℕ) {M' M : ℕ} (hM : M' ≤ M) :
    (colBlockHankel z L M).submatrix id (Fin.castLE hM) = colBlockHankel z L M' := by
  ext ⟨i, r⟩ j
  simp

/-- Row-truncation submatrix identity for `Matrix.colBlockHankel`. -/
theorem colBlockHankel_submatrix_rows_castLE (z : ℕ → q → R) {L' L : ℕ} (hL : L' ≤ L) (M : ℕ) :
    (colBlockHankel z L M).submatrix (fun p : Fin L' × q ↦ (Fin.castLE hL p.1, p.2)) id =
      colBlockHankel z L' M := by
  ext ⟨i, r⟩ j
  simp

/-- Entrywise expansion of `colBlockHankel z L M *ᵥ g` over any non-unital non-associative
semiring. -/
theorem colBlockHankel_mulVec_apply [NonUnitalNonAssocSemiring R] (z : ℕ → q → R) (L M : ℕ)
    (g : Fin M → R) (i : Fin L) (r : q) :
    (colBlockHankel z L M *ᵥ g) (i, r) = ∑ j : Fin M, z (i + j) r * g j := rfl

/-- Column-combination expansion `colBlockHankel z L M *ᵥ g = ∑ j, g j • stackedWindow z j L`. -/
theorem colBlockHankel_mulVec_eq_sum [CommSemiring R] (z : ℕ → q → R) (L M : ℕ) (g : Fin M → R) :
    colBlockHankel z L M *ᵥ g = ∑ j : Fin M, g j • stackedWindow z j L := by
  ext ⟨i, r⟩
  simp [mulVec, dotProduct, mul_comm, Nat.add_comm]

/-- Depth-1 `Matrix.colBlockHankel` submatrix identification with horizontal vector snapshots. -/
theorem colBlockHankel_fin_one_submatrix (z : ℕ → q → R) (M : ℕ) :
    (colBlockHankel z 1 M).submatrix (fun r : q ↦ (0, r)) id =
      Matrix.of fun r (j : Fin M) ↦ z j r := by
  ext r j
  simp

/-- Rank of `Matrix.colBlockHankel z 1 M` equals the rank of the snapshot matrix `z j r`. -/
theorem rank_blockHankel_fin_one [CommSemiring R] (z : ℕ → q → R) (M : ℕ) :
    (colBlockHankel z 1 M).rank = (Matrix.of fun r (j : Fin M) ↦ z j r).rank := by
  let e : q ≃ Fin 1 × q :=
    { toFun := fun r ↦ (0, r)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl }
  have hsub : (colBlockHankel z 1 M).submatrix e (Equiv.refl (Fin M)) =
      Matrix.of fun r (j : Fin M) ↦ z j r :=
    colBlockHankel_fin_one_submatrix z M
  rw [← hsub, Matrix.rank_submatrix]

/-- Depth-1 `colBlockHankel z 1 M *ᵥ g` evaluated at `(0, r)` equals `∑ j, g j * z j r`. -/
theorem colBlockHankel_fin_one_mulVec_apply [CommSemiring R] (z : ℕ → q → R) (M : ℕ)
    (g : Fin M → R) (r : q) :
    (colBlockHankel z 1 M *ᵥ g) (0, r) = (∑ j : Fin M, g j • z j) r := by
  simp [colBlockHankel_mulVec_apply, mul_comm]

end ColBlockHankel

/-! ### 2. Persistency of excitation -/

section PersistencyOfExcitation

/-- A sequence `u : ℕ → m → R` is *persistently exciting* of depth `L` on `M` Hankel columns over
`R` if `colBlockHankel u L M` has full row rank `Fintype.card (Fin L × m)`. -/
def IsColPersistentlyExciting {R m : Type*} [CommSemiring R] [Fintype m]
    (u : ℕ → m → R) (L M : ℕ) : Prop :=
  (colBlockHankel u L M).rank = Fintype.card (Fin L × m)

/-- Definitional characterization of `Matrix.IsColPersistentlyExciting`. -/
theorem isColPersistentlyExciting_def {R m : Type*} [CommSemiring R] [Fintype m]
    (u : ℕ → m → R) (L M : ℕ) :
    IsColPersistentlyExciting u L M ↔
      (colBlockHankel u L M).rank = Fintype.card (Fin L × m) := Iff.rfl

/-- Characterization of `Matrix.IsColPersistentlyExciting u L M`. -/
@[simp, grind =]
theorem isColPersistentlyExciting_iff {R m : Type*} [CommSemiring R] [Fintype m]
    {u : ℕ → m → R} {L M : ℕ} :
    IsColPersistentlyExciting u L M ↔
      (colBlockHankel u L M).rank = Fintype.card (Fin L × m) := Iff.rfl

/-- Every sequence is persistently exciting of depth `0`. -/
theorem isColPersistentlyExciting_zero {R m : Type*} [CommRing R] [StrongRankCondition R]
    [Fintype m] (u : ℕ → m → R) (M : ℕ) : IsColPersistentlyExciting u 0 M := by
  rw [isColPersistentlyExciting_iff, Fintype.card_prod, Fintype.card_fin, zero_mul]
  exact Nat.eq_zero_of_le_zero (by simpa using (colBlockHankel u 0 M).rank_le_card_height)

/-- Congruence for `Matrix.IsColPersistentlyExciting` on `[0, L + M - 1)`. -/
theorem isColPersistentlyExciting_congr {R m : Type*} [CommSemiring R] [Fintype m]
    {u₁ u₂ : ℕ → m → R} {L M : ℕ} (hu : ∀ k < L + M - 1, u₁ k = u₂ k) :
    IsColPersistentlyExciting u₁ L M ↔ IsColPersistentlyExciting u₂ L M := by
  simp [isColPersistentlyExciting_iff, colBlockHankel_congr hu]

section Field

variable {K m : Type*} [Field K] [Fintype m]

/-- Over a field, persistency of excitation of depth `L` on `M` columns is equivalent to
injectivity of `vecMul` on `colBlockHankel u L M`. -/
theorem isColPersistentlyExciting_iff_vecMul_injective {u : ℕ → m → K} {L M : ℕ} :
    IsColPersistentlyExciting u L M ↔ Function.Injective (colBlockHankel u L M).vecMul := by
  rw [isColPersistentlyExciting_iff, Matrix.rank_eq_card_iff_vecMul_injective]

/-- Over a field, persistency of excitation of depth `L` on `M` columns is equivalent to
surjectivity of `mulVec` on `colBlockHankel u L M`. -/
theorem isColPersistentlyExciting_iff_mulVec_surjective {u : ℕ → m → K} {L M : ℕ} :
    IsColPersistentlyExciting u L M ↔ Function.Surjective (colBlockHankel u L M).mulVec := by
  rw [isColPersistentlyExciting_iff, Matrix.mulVec_surjective_iff_rank_eq_card]

/-- Over a field, persistency of excitation is equivalent to linear independence of the rows of
`colBlockHankel u L M`. -/
theorem isColPersistentlyExciting_iff_linearIndependent_rows {u : ℕ → m → K} {L M : ℕ} :
    IsColPersistentlyExciting u L M ↔ LinearIndependent K (colBlockHankel u L M).row := by
  rw [isColPersistentlyExciting_iff_vecMul_injective, Matrix.vecMul_injective_iff]

/-- Persistency of excitation forces the column count `M` to be at least `Fintype.card m * L`. -/
theorem IsColPersistentlyExciting.card_mul_le {u : ℕ → m → K} {L M : ℕ}
    (hu : IsColPersistentlyExciting u L M) : Fintype.card m * L ≤ M := by
  have hle := (colBlockHankel u L M).rank_le_card_width
  rw [hu, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hle
  exact hle

/-- Downward depth monotonicity on fixed columns: if `u` is persistently exciting of depth `L` on
`M` columns and `L' ≤ L`, then `u` is persistently exciting of depth `L'` on `M` columns. -/
theorem IsColPersistentlyExciting.mono_rows {u : ℕ → m → K} {L' L M : ℕ} (hL : L' ≤ L)
    (hu : IsColPersistentlyExciting u L M) : IsColPersistentlyExciting u L' M := by
  rw [isColPersistentlyExciting_iff_linearIndependent_rows] at hu ⊢
  let f : Fin L' × m → Fin L × m := fun p ↦ (Fin.castLE hL p.1, p.2)
  have hf : Function.Injective f := fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h ↦ by
    simp only [f, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
    exact Prod.ext (Fin.ext h.1) h.2
  have hrow : (colBlockHankel u L' M).row = (colBlockHankel u L M).row ∘ f := rfl
  rw [hrow]
  exact hu.comp f hf

/-- Upward column monotonicity: enlarging the number of Hankel columns preserves persistency of
excitation. -/
theorem IsColPersistentlyExciting.mono_cols {u : ℕ → m → K} {L M M' : ℕ} (hM : M ≤ M')
    (hu : IsColPersistentlyExciting u L M) : IsColPersistentlyExciting u L M' := by
  refine le_antisymm (colBlockHankel u L M').rank_le_card_height ?_
  calc Fintype.card (Fin L × m) = (colBlockHankel u L M).rank := hu.symm
    _ = ((colBlockHankel u L M').submatrix id (Fin.castLE hM)).rank := by
        rw [colBlockHankel_submatrix_cols_castLE]
    _ ≤ (colBlockHankel u L M').rank := Matrix.rank_submatrix_le _ _ _

/-- Downward depth monotonicity along a fixed sample horizon: if `u` is persistently exciting of
depth `L` on `M` columns and `L' ≤ L`, then `u` is persistently exciting of depth `L'` on
`M + (L - L')` columns. -/
theorem IsColPersistentlyExciting.mono_depth {u : ℕ → m → K} {L' L M : ℕ} (hL : L' ≤ L)
    (hu : IsColPersistentlyExciting u L M) : IsColPersistentlyExciting u L' (M + (L - L')) :=
  (hu.mono_rows hL).mono_cols (Nat.le_add_right M (L - L'))

/-- Total-sample-horizon formulation of downward depth monotonicity: if `0 < M`, `L' ≤ L`, and
`L' + M' - 1 = L + M - 1`, then `IsColPersistentlyExciting u L M` implies
`IsColPersistentlyExciting u L' M'`. -/
theorem IsColPersistentlyExciting.mono_totalLength {u : ℕ → m → K} {L' L M M' : ℕ}
    (hM : 0 < M) (hL : L' ≤ L) (hsum : L' + M' - 1 = L + M - 1)
    (hu : IsColPersistentlyExciting u L M) : IsColPersistentlyExciting u L' M' := by
  by_cases hL0 : L' = 0
  · subst hL0; exact isColPersistentlyExciting_zero u M'
  · have hM' : M + (L - L') ≤ M' := by omega
    exact (hu.mono_depth hL).mono_cols hM'

end Field

end PersistencyOfExcitation

/-! ### 3. Induced `ℓ₁` / `ℓ∞` matrix norm complements and Hankel operator bounds -/

section MatrixNormComplements

open scoped Matrix.Norms.Elementwise Matrix.Norms.Operator

section EntrySupNorm

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup α]

/-- The elementwise maximum entry norm `max_{i, j} ‖A i j‖` (`Matrix.Norms.Elementwise` norm)
of a finite matrix `A : Matrix ι κ α`. -/
noncomputable def entrySupNorm (A : Matrix ι κ α) : ℝ :=
  @Norm.norm _ Matrix.seminormedAddCommGroup.toNorm A

/-- Definitional expansion of `Matrix.entrySupNorm`. -/
theorem entrySupNorm_def (A : Matrix ι κ α) :
    entrySupNorm A = @Norm.norm _ Matrix.seminormedAddCommGroup.toNorm A := rfl

/-- Supremum characterization of `Matrix.entrySupNorm`. -/
theorem entrySupNorm_eq_sup (A : Matrix ι κ α) :
    entrySupNorm A = Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ ‖A i j‖₊ := by
  let _ := Matrix.seminormedAddCommGroup (m := ι) (n := κ) (α := α)
  exact Matrix.norm_eq_sup_sup_nnNorm A

/-- Nonnegativity of `Matrix.entrySupNorm`. -/
@[simp]
theorem entrySupNorm_nonneg (A : Matrix ι κ α) : 0 ≤ entrySupNorm A := by
  let _ := Matrix.seminormedAddCommGroup (m := ι) (n := κ) (α := α)
  exact norm_nonneg A

/-- Entrywise bound `‖A i j‖ ≤ entrySupNorm A`. -/
theorem norm_apply_le_entrySupNorm (A : Matrix ι κ α) (i : ι) (j : κ) :
    ‖A i j‖ ≤ entrySupNorm A := by
  let _ := Matrix.seminormedAddCommGroup (m := ι) (n := κ) (α := α)
  exact Matrix.norm_apply_le_norm A

/-- Universal upper-bound characterization of `Matrix.entrySupNorm`. -/
theorem entrySupNorm_le_iff {r : ℝ} (hr : 0 ≤ r) {A : Matrix ι κ α} :
    entrySupNorm A ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := by
  let _ := Matrix.seminormedAddCommGroup (m := ι) (n := κ) (α := α)
  exact Matrix.norm_le_iff hr

/-- Transpose invariance of `Matrix.entrySupNorm`. -/
@[simp, grind =]
theorem entrySupNorm_transpose (A : Matrix ι κ α) :
    entrySupNorm Aᵀ = entrySupNorm A := by
  let _ := Matrix.seminormedAddCommGroup (m := ι) (n := κ) (α := α)
  let _ := Matrix.seminormedAddCommGroup (m := κ) (n := ι) (α := α)
  exact Matrix.norm_transpose A

/-- `ℓ¹ → ℓ∞` entry-sup bound: `‖A *ᵥ x‖ ≤ entrySupNorm A * ∑ j, ‖x j‖`. -/
theorem norm_mulVec_le_entrySupNorm_mul {β : Type*} [SeminormedRing β]
    (A : Matrix ι κ β) (x : κ → β) :
    ‖A *ᵥ x‖ ≤ entrySupNorm A * ∑ j, ‖x j‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (entrySupNorm_nonneg A) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).mpr
    fun i ↦ ?_
  calc ‖(A *ᵥ x) i‖ = ‖∑ j, A i j * x j‖ := rfl
    _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
    _ ≤ ∑ j, entrySupNorm A * ‖x j‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (norm_apply_le_entrySupNorm A i j) (norm_nonneg _)
    _ = entrySupNorm A * ∑ j, ‖x j‖ := by rw [Finset.mul_sum]

end EntrySupNorm

section MaxL1Bridges

variable {ι κ l α : Type*} [Fintype ι] [Fintype κ] [Fintype l]

private lemma maxRowL1Norm_eq_linfty_opNorm [SeminormedAddCommGroup α] (A : Matrix ι κ α) :
    let _ := Matrix.linftyOpSeminormedAddCommGroup (m := ι) (n := κ) (α := α)
    maxRowL1Norm A = ‖A‖ := by
  dsimp only
  have hdef := @Matrix.linfty_opNorm_def ι κ α _ _ _ A
  rw [hdef, maxRowL1Norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  ext
  simp [rowL1Norm_def]

/-- Submultiplicativity `maxRowL1Norm (A * B) ≤ maxRowL1Norm A * maxRowL1Norm B`. -/
theorem maxRowL1Norm_mul_le_of_seminormed [NonUnitalSeminormedRing α]
    (A : Matrix ι κ α) (B : Matrix κ l α) :
    maxRowL1Norm (A * B) ≤ maxRowL1Norm A * maxRowL1Norm B := by
  rw [maxRowL1Norm_eq_linfty_opNorm, maxRowL1Norm_eq_linfty_opNorm,
    maxRowL1Norm_eq_linfty_opNorm]
  exact @Matrix.linfty_opNorm_mul ι κ l α _ _ _ _ A B

/-- Submultiplicativity `maxColL1Norm (A * B) ≤ maxColL1Norm A * maxColL1Norm B`. -/
theorem maxColL1Norm_mul_le_of_seminormed [NonUnitalSeminormedRing α]
    (A : Matrix ι κ α) (B : Matrix κ l α) :
    maxColL1Norm (A * B) ≤ maxColL1Norm A * maxColL1Norm B := by
  refine (maxColL1Norm_le_iff (A * B)).mpr
    ⟨mul_nonneg (maxColL1Norm_nonneg A) (maxColL1Norm_nonneg B), fun k ↦ ?_⟩
  calc colL1Norm (A * B) k
      = ∑ i, ‖∑ j, A i j * B j k‖ := rfl
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖B j k‖ := Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    _ = ∑ j, colL1Norm A j * ‖B j k‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
    _ ≤ ∑ j, maxColL1Norm A * ‖B j k‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (colL1Norm_le_maxColL1Norm A j) (norm_nonneg _)
    _ = maxColL1Norm A * colL1Norm B k := by rw [← Finset.mul_sum, colL1Norm_def]
    _ ≤ maxColL1Norm A * maxColL1Norm B :=
        mul_le_mul_of_nonneg_left (colL1Norm_le_maxColL1Norm B k) (maxColL1Norm_nonneg A)

/-- Exact attainability of `Matrix.maxRowL1Norm` as the `ℓ∞ → ℓ∞` operator norm over `ℝ`. -/
theorem exists_norm_le_one_mulVec_eq_maxRowL1Norm (A : Matrix ι κ ℝ) :
    ∃ x : κ → ℝ, ‖x‖ ≤ 1 ∧ ‖A *ᵥ x‖ = maxRowL1Norm A := by
  rcases isEmpty_or_nonempty ι with _ | hι
  · refine ⟨0, by simp, ?_⟩
    rw [maxRowL1Norm_of_isEmpty, Pi.norm_def]
    simp
  · obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun i : ι ↦ (⟨rowL1Norm A i, rowL1Norm_nonneg A i⟩ : ℝ≥0)
    have hrow_eq : rowL1Norm A i₀ = maxRowL1Norm A := by
      rw [maxRowL1Norm_def]
      exact congrArg ((↑) : ℝ≥0 → ℝ) hi₀.symm
    let x : κ → ℝ := fun j ↦ if 0 ≤ A i₀ j then 1 else -1
    have hx_norm : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      dsimp [x]; split_ifs <;> norm_num
    have hAx_i0 : (A *ᵥ x) i₀ = rowL1Norm A i₀ := by
      simp only [mulVec, dotProduct, rowL1Norm_def, Real.norm_eq_abs, x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    refine ⟨x, hx_norm, le_antisymm ?_ ?_⟩
    · calc ‖A *ᵥ x‖ ≤ maxRowL1Norm A * ‖x‖ := norm_mulVec_le_maxRowL1Norm_mul A x
        _ ≤ maxRowL1Norm A * 1 := mul_le_mul_of_nonneg_left hx_norm (maxRowL1Norm_nonneg A)
        _ = maxRowL1Norm A := mul_one _
    · calc maxRowL1Norm A = rowL1Norm A i₀ := hrow_eq.symm
        _ = |rowL1Norm A i₀| := (abs_of_nonneg (rowL1Norm_nonneg A i₀)).symm
        _ = ‖(A *ᵥ x) i₀‖ := by rw [hAx_i0, Real.norm_eq_abs]
        _ ≤ ‖A *ᵥ x‖ := norm_le_pi_norm (A *ᵥ x) i₀

/-- Exact attainability of `Matrix.maxColL1Norm` as the `ℓ¹ → ℓ¹` operator norm over `ℝ`. -/
theorem exists_sum_norm_le_one_mulVec_eq_maxColL1Norm (A : Matrix ι κ ℝ) :
    ∃ x : κ → ℝ, (∑ j, ‖x j‖) ≤ 1 ∧ (∑ i, ‖(A *ᵥ x) i‖) = maxColL1Norm A := by
  classical
  rcases isEmpty_or_nonempty κ with _ | hκ
  · refine ⟨0, by simp, ?_⟩
    rw [maxColL1Norm_of_isEmpty]
    simp [mulVec_zero]
  · obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun j : κ ↦ (⟨colL1Norm A j, colL1Norm_nonneg A j⟩ : ℝ≥0)
    have hcol_eq : colL1Norm A j₀ = maxColL1Norm A := by
      rw [maxColL1Norm_def]
      exact congrArg ((↑) : ℝ≥0 → ℝ) hj₀.symm
    let x : κ → ℝ := Pi.single j₀ 1
    have hx_sum : (∑ j, ‖x j‖) ≤ 1 := by
      have hx1 : (∑ j, ‖x j‖) = ‖x j₀‖ :=
        Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [x, hj]) (by simp)
      rw [hx1]
      simp [x]
    have hAx : (∑ i, ‖(A *ᵥ x) i‖) = colL1Norm A j₀ := by
      simp [x, mulVec_single, colL1Norm_def]
    exact ⟨x, hx_sum, hAx.trans hcol_eq⟩

end MaxL1Bridges

section HankelBounds

variable {q α : Type*} [Fintype q]

/-- Entrywise sup-norm bound for `Matrix.colBlockHankel`: when `‖z k‖ ≤ B` for all `k < L + M - 1`
(with `0 ≤ B`), `entrySupNorm (colBlockHankel z L M) ≤ B`. -/
theorem entrySupNorm_blockHankel_le [SeminormedAddCommGroup α] (z : ℕ → q → α) (L M : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k < L + M - 1, ‖z k‖ ≤ B) :
    entrySupNorm (colBlockHankel z L M) ≤ B := by
  refine (entrySupNorm_le_iff hB0).mpr fun ⟨i, r⟩ j ↦ ?_
  exact (norm_le_pi_norm (z (i + j)) r).trans (hB (i + j) (by omega))

/-- Row-wise `ℓ∞` bound for `colBlockHankel z L M *ᵥ g` in terms of window-local `‖z (i + j)‖`. -/
theorem norm_blockHankel_mulVec_le_local [SeminormedRing α] (z : ℕ → q → α) (L M : ℕ)
    (g : Fin M → α) (i : Fin L) (r : q) :
    ‖(colBlockHankel z L M *ᵥ g) (i, r)‖ ≤
      ((Finset.univ.sup fun j : Fin M ↦ ‖z (i + j)‖₊ : ℝ≥0) : ℝ) * ∑ j : Fin M, ‖g j‖ := by
  let S : ℝ≥0 := Finset.univ.sup fun j : Fin M ↦ ‖z (i + j)‖₊
  calc ‖(colBlockHankel z L M *ᵥ g) (i, r)‖
      = ‖∑ j : Fin M, z (i + j) r * g j‖ := rfl
    _ ≤ ∑ j : Fin M, ‖z (i + j) r * g j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin M, ‖z (i + j) r‖ * ‖g j‖ := Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
    _ ≤ ∑ j : Fin M, (S : ℝ) * ‖g j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (norm_le_pi_norm (z (i + j)) r).trans
          (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin M ↦ ‖z (i + j)‖₊)
            (Finset.mem_univ j)))
    _ = (S : ℝ) * ∑ j : Fin M, ‖g j‖ := by rw [Finset.mul_sum]

/-- Uniform `ℓ¹ → ℓ∞` bound for `colBlockHankel z L M *ᵥ g` when `∀ k < L + M - 1, ‖z k‖ ≤ B`. -/
theorem norm_blockHankel_mulVec_le [SeminormedRing α] (z : ℕ → q → α) (L M : ℕ)
    (g : Fin M → α) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k < L + M - 1, ‖z k‖ ≤ B) :
    ‖colBlockHankel z L M *ᵥ g‖ ≤ B * ∑ j : Fin M, ‖g j‖ := by
  calc ‖colBlockHankel z L M *ᵥ g‖
      ≤ entrySupNorm (colBlockHankel z L M) * ∑ j : Fin M, ‖g j‖ :=
        norm_mulVec_le_entrySupNorm_mul (colBlockHankel z L M) g
    _ ≤ B * ∑ j : Fin M, ‖g j‖ :=
        mul_le_mul_of_nonneg_right (entrySupNorm_blockHankel_le z L M hB0 hB)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Exact `ℓ¹` column-sum formula for `Matrix.colBlockHankel z L M`. -/
theorem colL1Norm_blockHankel_eq [SeminormedAddCommGroup α] (z : ℕ → q → α) (L M : ℕ)
    (j : Fin M) :
    colL1Norm (colBlockHankel z L M) j = ∑ i : Fin L, ∑ r : q, ‖z (i + j) r‖ := by
  rw [colL1Norm_def, Fintype.sum_prod_type]
  simp

/-- Upper bound `maxColL1Norm (colBlockHankel z L M) ≤ (L : ℝ) * B` whenever `∑ r, ‖z k r‖ ≤ B`
on `[0, L + M - 1)`. -/
theorem maxColL1Norm_blockHankel_le [SeminormedAddCommGroup α] (z : ℕ → q → α) (L M : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k < L + M - 1, (∑ r : q, ‖z k r‖) ≤ B) :
    maxColL1Norm (colBlockHankel z L M) ≤ (L : ℝ) * B := by
  refine (maxColL1Norm_le_iff _).mpr ⟨mul_nonneg (Nat.cast_nonneg L) hB0, fun j ↦ ?_⟩
  rw [colL1Norm_blockHankel_eq]
  calc ∑ i : Fin L, ∑ r : q, ‖z (i + j) r‖
      ≤ ∑ _ : Fin L, B := Finset.sum_le_sum fun i _ ↦ hB (i + j) (by omega)
    _ = (L : ℝ) * B := by simp

/-- Upper bound `maxRowL1Norm (colBlockHankel z L M) ≤ (M : ℝ) * B` whenever `‖z k‖ ≤ B` on
`[0, L + M - 1)`. -/
theorem maxRowL1Norm_blockHankel_le [SeminormedAddCommGroup α] (z : ℕ → q → α) (L M : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k < L + M - 1, ‖z k‖ ≤ B) :
    maxRowL1Norm (colBlockHankel z L M) ≤ (M : ℝ) * B := by
  refine (maxRowL1Norm_le_iff _).mpr ⟨mul_nonneg (Nat.cast_nonneg M) hB0, fun ⟨i, r⟩ ↦ ?_⟩
  rw [rowL1Norm_def]
  calc ∑ j : Fin M, ‖colBlockHankel z L M (i, r) j‖
      ≤ ∑ _ : Fin M, B := Finset.sum_le_sum fun j _ ↦
        (norm_le_pi_norm (z (i + j)) r).trans (hB (i + j) (by omega))
    _ = (M : ℝ) * B := by simp

end HankelBounds

end MatrixNormComplements

/-! ### 4. Discrete-time LTI trajectories, operator matrices, and state estimation -/

section LtiOperators

section SeqDefinitions

variable {R n m p : Type*} [Semiring R] [Fintype n] [Fintype m]

/-- Discrete-time LTI output readout `C *ᵥ x k + D *ᵥ u k` at step `k`. -/
def seqLtiOutput (C : Matrix p n R) (D : Matrix p m R) (x : ℕ → n → R) (u : ℕ → m → R)
    (k : ℕ) : p → R :=
  C *ᵥ x k + D *ᵥ u k

/-- Definitional unfolding of `Matrix.seqLtiOutput`. -/
theorem seqLtiOutput_def (C : Matrix p n R) (D : Matrix p m R) (x : ℕ → n → R)
    (u : ℕ → m → R) (k : ℕ) :
    seqLtiOutput C D x u k = C *ᵥ x k + D *ᵥ u k := rfl

/-- Pointwise evaluation of `Matrix.seqLtiOutput`. -/
@[simp, grind =]
lemma seqLtiOutput_apply (C : Matrix p n R) (D : Matrix p m R) (x : ℕ → n → R)
    (u : ℕ → m → R) (k : ℕ) :
    seqLtiOutput C D x u k = C *ᵥ x k + D *ᵥ u k := rfl

/-- Additivity of `Matrix.seqLtiOutput` in `(x, u)`. -/
theorem seqLtiOutput_add (C : Matrix p n R) (D : Matrix p m R) (x₁ x₂ : ℕ → n → R)
    (u₁ u₂ : ℕ → m → R) (k : ℕ) :
    seqLtiOutput C D (x₁ + x₂) (u₁ + u₂) k =
      seqLtiOutput C D x₁ u₁ k + seqLtiOutput C D x₂ u₂ k := by
  simp only [seqLtiOutput_apply, Pi.add_apply, mulVec_add]
  abel

/-- Scalar homogeneity of `Matrix.seqLtiOutput` over a commutative semiring. -/
theorem seqLtiOutput_smul {R₀ : Type*} [CommSemiring R₀] (C : Matrix p n R₀) (D : Matrix p m R₀)
    (c : R₀) (x : ℕ → n → R₀) (u : ℕ → m → R₀) (k : ℕ) :
    seqLtiOutput C D (c • x) (c • u) k = c • seqLtiOutput C D x u k := by
  simp [seqLtiOutput_apply, mulVec_smul, smul_add]

/-- A triple `(x, u, y)` is a finite-horizon LTI trajectory of `(A, B, C, D)` on `{0, ..., T - 1}`
when `x (k + 1) = A *ᵥ x k + B *ᵥ u k` for `k + 1 < T` and `y k = C *ᵥ x k + D *ᵥ u k` for
`k < T`. -/
def IsLtiTrajectory (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (x : ℕ → n → R) (u : ℕ → m → R) (y : ℕ → p → R) (T : ℕ) : Prop :=
  (∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k) ∧
    (∀ k < T, y k = seqLtiOutput C D x u k)

/-- Definitional characterization of `Matrix.IsLtiTrajectory`. -/
theorem isLtiTrajectory_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (x : ℕ → n → R) (u : ℕ → m → R) (y : ℕ → p → R) (T : ℕ) :
    IsLtiTrajectory A B C D x u y T ↔
      (∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k) ∧
        (∀ k < T, y k = seqLtiOutput C D x u k) := Iff.rfl

/-- Characterization of `Matrix.IsLtiTrajectory`. -/
@[simp, grind =]
theorem isLtiTrajectory_iff {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R} {T : ℕ} :
    IsLtiTrajectory A B C D x u y T ↔
      (∀ k, k + 1 < T → x (k + 1) = A *ᵥ x k + B *ᵥ u k) ∧
        (∀ k < T, y k = seqLtiOutput C D x u k) := Iff.rfl

/-- Every triple is an LTI trajectory on horizon `0`. -/
theorem isLtiTrajectory_zero (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (x : ℕ → n → R) (u : ℕ → m → R) (y : ℕ → p → R) :
    IsLtiTrajectory A B C D x u y 0 :=
  ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩

/-- Shifting a trajectory on `{0, ..., T - 1}` by `a` gives a trajectory on `{0, ..., L - 1}`
whenever `a + L ≤ T`. -/
theorem IsLtiTrajectory.shift {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R} {T a L : ℕ}
    (h : IsLtiTrajectory A B C D x u y T) (haL : a + L ≤ T) :
    IsLtiTrajectory A B C D (fun k ↦ x (a + k)) (fun k ↦ u (a + k)) (fun k ↦ y (a + k)) L :=
  ⟨fun k hk ↦ by simpa [Nat.add_assoc] using h.1 (a + k) (by omega),
   fun k hk ↦ h.2 (a + k) (by omega)⟩

/-- Restriction of a trajectory from horizon `T` to `L ≤ T`. -/
theorem IsLtiTrajectory.mono {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R} {L T : ℕ}
    (h : IsLtiTrajectory A B C D x u y T) (hLT : L ≤ T) :
    IsLtiTrajectory A B C D x u y L := by
  simpa using h.shift (a := 0) (L := L) (by omega)

/-- The zero triple `(0, 0, 0)` is an LTI trajectory on any horizon. -/
theorem isLtiTrajectory_zero_traj (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (T : ℕ) :
    IsLtiTrajectory A B C D 0 0 0 T :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Linearity of `Matrix.IsLtiTrajectory` under sums. -/
theorem IsLtiTrajectory.add {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {x₁ x₂ : ℕ → n → R} {u₁ u₂ : ℕ → m → R} {y₁ y₂ : ℕ → p → R} {T : ℕ}
    (h₁ : IsLtiTrajectory A B C D x₁ u₁ y₁ T) (h₂ : IsLtiTrajectory A B C D x₂ u₂ y₂ T) :
    IsLtiTrajectory A B C D (x₁ + x₂) (u₁ + u₂) (y₁ + y₂) T := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [Pi.add_apply, h₁.1 k hk, h₂.1 k hk, mulVec_add]
    abel
  · simp only [Pi.add_apply, h₁.2 k hk, h₂.2 k hk, seqLtiOutput_add]

/-- Linearity of `Matrix.IsLtiTrajectory` under scalar multiplication over a commutative
semiring. -/
theorem IsLtiTrajectory.smul {R₀ : Type*} [CommSemiring R₀] {A : Matrix n n R₀}
    {B : Matrix n m R₀} {C : Matrix p n R₀} {D : Matrix p m R₀} {x : ℕ → n → R₀}
    {u : ℕ → m → R₀} {y : ℕ → p → R₀} {T : ℕ} (c : R₀)
    (h : IsLtiTrajectory A B C D x u y T) :
    IsLtiTrajectory A B C D (c • x) (c • u) (c • y) T := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp [h.1 k hk, mulVec_smul, smul_add]
  · rw [Pi.smul_apply, h.2 k hk, ← seqLtiOutput_smul]

/-- Finite linear combinations of LTI trajectories remain LTI trajectories. -/
theorem isLtiTrajectory_sum {R₀ ι : Type*} [CommSemiring R₀] {A : Matrix n n R₀}
    {B : Matrix n m R₀} {C : Matrix p n R₀} {D : Matrix p m R₀}
    (s : Finset ι) (g : ι → R₀) (x : ι → ℕ → n → R₀) (u : ι → ℕ → m → R₀)
    (y : ι → ℕ → p → R₀) {T : ℕ}
    (h : ∀ j ∈ s, IsLtiTrajectory A B C D (x j) (u j) (y j) T) :
    IsLtiTrajectory A B C D (∑ j ∈ s, g j • x j) (∑ j ∈ s, g j • u j)
      (∑ j ∈ s, g j • y j) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact ((h j (Finset.mem_insert_self j s)).smul (g j)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

end SeqDefinitions

section OperatorMatrices

variable {R n m p : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- Variable-depth extended observability matrix `O_L(A, C)` stacking `C, C A, ..., C A^(L - 1)`. -/
def extendedObservabilityMatrix (A : Matrix n n R) (C : Matrix p n R) (L : ℕ) :
    Matrix (Fin L × p) n R :=
  Matrix.of fun q j ↦ (C * A ^ (q.1 : ℕ)) q.2 j

/-- Definitional unfolding of `Matrix.extendedObservabilityMatrix`. -/
theorem extendedObservabilityMatrix_def (A : Matrix n n R) (C : Matrix p n R) (L : ℕ) :
    extendedObservabilityMatrix A C L = Matrix.of fun q j ↦ (C * A ^ (q.1 : ℕ)) q.2 j := rfl

/-- Entrywise evaluation of `Matrix.extendedObservabilityMatrix`. -/
@[simp, grind =]
lemma extendedObservabilityMatrix_apply (A : Matrix n n R) (C : Matrix p n R) (L : ℕ)
    (q : Fin L × p) (j : n) :
    extendedObservabilityMatrix A C L q j = (C * A ^ (q.1 : ℕ)) q.2 j := rfl

/-- Action of `Matrix.extendedObservabilityMatrix A C L` on a state vector `v`. -/
theorem extendedObservabilityMatrix_mulVec_apply (A : Matrix n n R) (C : Matrix p n R) (L : ℕ)
    (v : n → R) (i : Fin L) (r : p) :
    (extendedObservabilityMatrix A C L *ᵥ v) (i, r) = ((C * A ^ (i : ℕ)) *ᵥ v) r := by
  simp [Matrix.mulVec, dotProduct]

/-- At depth `Fintype.card n`, `Matrix.extendedObservabilityMatrix` agrees with
`Matrix.observabilityMatrix`. -/
theorem extendedObservabilityMatrix_card_eq {R₀ : Type*} [CommRing R₀]
    (A : Matrix n n R₀) (C : Matrix p n R₀) :
    extendedObservabilityMatrix A C (Fintype.card n) = observabilityMatrix A C := rfl

/-- Reversed `L`-step controllability matrix `[A^(L-1) B, ..., A B, B]` of `(A, B)`. -/
def revControllabilityMatrix (A : Matrix n n R) (B : Matrix n m R) (L : ℕ) :
    Matrix n (Fin L × m) R :=
  Matrix.of fun i q ↦ (A ^ (L - 1 - (q.1 : ℕ)) * B) i q.2

/-- Definitional unfolding of `Matrix.revControllabilityMatrix`. -/
theorem revControllabilityMatrix_def (A : Matrix n n R) (B : Matrix n m R) (L : ℕ) :
    revControllabilityMatrix A B L =
      Matrix.of fun i q ↦ (A ^ (L - 1 - (q.1 : ℕ)) * B) i q.2 := rfl

/-- Entrywise evaluation of `Matrix.revControllabilityMatrix`. -/
@[simp, grind =]
lemma revControllabilityMatrix_apply (A : Matrix n n R) (B : Matrix n m R) (L : ℕ)
    (i : n) (q : Fin L × m) :
    revControllabilityMatrix A B L i q = (A ^ (L - 1 - (q.1 : ℕ)) * B) i q.2 := rfl

/-- Action of `Matrix.revControllabilityMatrix` on a stacked input window. -/
theorem revControllabilityMatrix_mulVec [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    (L : ℕ) (uBar : Fin L × m → R) :
    revControllabilityMatrix A B L *ᵥ uBar =
      ∑ j : Fin L, (A ^ (L - 1 - (j : ℕ)) * B) *ᵥ fun c ↦ uBar (j, c) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-- Block-lower-triangular Toeplitz impulse-response matrix `T_L(A, B, C, D)`. -/
def ltiToeplitzMatrix (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (L : ℕ) : Matrix (Fin L × p) (Fin L × m) R :=
  Matrix.of fun r c ↦
    if c.1 < r.1 then (C * A ^ ((r.1 : ℕ) - (c.1 : ℕ) - 1) * B) r.2 c.2
    else if c.1 = r.1 then D r.2 c.2
    else 0

/-- Definitional unfolding of `Matrix.ltiToeplitzMatrix`. -/
theorem ltiToeplitzMatrix_def (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (D : Matrix p m R) (L : ℕ) :
    ltiToeplitzMatrix A B C D L = Matrix.of fun r c ↦
      if c.1 < r.1 then (C * A ^ ((r.1 : ℕ) - (c.1 : ℕ) - 1) * B) r.2 c.2
      else if c.1 = r.1 then D r.2 c.2
      else 0 := rfl

/-- Entrywise evaluation of `Matrix.ltiToeplitzMatrix`. -/
@[simp, grind =]
lemma ltiToeplitzMatrix_apply (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (D : Matrix p m R) (L : ℕ) (r : Fin L × p) (c : Fin L × m) :
    ltiToeplitzMatrix A B C D L r c =
      if c.1 < r.1 then (C * A ^ ((r.1 : ℕ) - (c.1 : ℕ) - 1) * B) r.2 c.2
      else if c.1 = r.1 then D r.2 c.2
      else 0 := rfl

/-- Action of `Matrix.ltiToeplitzMatrix A B C D L` on a stacked input window. -/
theorem ltiToeplitzMatrix_mulVec_apply [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (D : Matrix p m R) (L : ℕ) (uBar : Fin L × m → R) (i : Fin L) (a : p) :
    (ltiToeplitzMatrix A B C D L *ᵥ uBar) (i, a) =
      (∑ j : Fin L, if j < i then
        ((C * A ^ ((i : ℕ) - 1 - (j : ℕ)) * B) *ᵥ fun c ↦ uBar (j, c)) a else 0) +
        (D *ᵥ fun c ↦ uBar (i, c)) a := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ltiToeplitzMatrix_apply]
  calc (∑ j : Fin L, ∑ c : m,
        (if j < i then (C * A ^ ((i : ℕ) - (j : ℕ) - 1) * B) a c
          else if j = i then D a c else 0) * uBar (j, c))
      = ∑ j : Fin L,
          ((if j < i then ((C * A ^ ((i : ℕ) - 1 - (j : ℕ)) * B) *ᵥ fun c ↦ uBar (j, c)) a
            else 0) +
            (if j = i then (D *ᵥ fun c ↦ uBar (j, c)) a else 0)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hlt : j < i
          · have hne : j ≠ i := ne_of_lt hlt
            simp [hlt, hne, Matrix.mulVec, dotProduct, Nat.sub_right_comm]
          · by_cases heq : j = i
            · subst heq; simp [Matrix.mulVec, dotProduct]
            · simp [hlt, heq]
    _ = (∑ j : Fin L, if j < i then
          ((C * A ^ ((i : ℕ) - 1 - (j : ℕ)) * B) *ᵥ fun c ↦ uBar (j, c)) a else 0) +
        ∑ j : Fin L, if j = i then (D *ᵥ fun c ↦ uBar (j, c)) a else 0 :=
        Finset.sum_add_distrib
    _ = _ := by
        congr 1
        rw [Finset.sum_ite_eq']
        simp [Matrix.mulVec, dotProduct]

end OperatorMatrices

section BehaviorAndFactorization

variable {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- Extend a finite stacked vector `zBar : Fin L × q → R` by `0` outside `Fin L`. -/
def windowExtend {q : Type*} {L : ℕ} (zBar : Fin L × q → R) (k : ℕ) : q → R :=
  fun r ↦ if hk : k < L then zBar (⟨k, hk⟩, r) else 0

/-- Definitional unfolding of `Matrix.windowExtend`. -/
theorem windowExtend_def {q : Type*} {L : ℕ} (zBar : Fin L × q → R) (k : ℕ) :
    windowExtend zBar k = fun r ↦ if hk : k < L then zBar (⟨k, hk⟩, r) else 0 := rfl

/-- Pointwise evaluation of `Matrix.windowExtend`. -/
@[simp, grind =]
lemma windowExtend_apply {q : Type*} {L : ℕ} (zBar : Fin L × q → R) (k : ℕ) (r : q) :
    windowExtend zBar k r = if hk : k < L then zBar (⟨k, hk⟩, r) else 0 := rfl

@[simp]
lemma stackedWindow_windowExtend {q : Type*} {L : ℕ} (zBar : Fin L × q → R) :
    stackedWindow (windowExtend zBar) 0 L = zBar := by
  ext ⟨i, r⟩
  simp [i.isLt]

/-- The `L`-step input-output behavior `B_L(A, B, C, D)` as a submodule of
`(Fin L × m → R) × (Fin L × p → R)`. -/
def seqLtiBehavior (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (D : Matrix p m R)
    (L : ℕ) : Submodule R ((Fin L × m → R) × (Fin L × p → R)) where
  carrier := { w | ∃ x u y, IsLtiTrajectory A B C D x u y L ∧
    stackedWindow u 0 L = w.1 ∧ stackedWindow y 0 L = w.2 }
  zero_mem' := ⟨0, 0, 0, isLtiTrajectory_zero_traj A B C D L, rfl, rfl⟩
  add_mem' := by
    rintro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ ⟨x₁, su₁, sy₁, h₁, hu₁, hy₁⟩ ⟨x₂, su₂, sy₂, h₂, hu₂, hy₂⟩
    exact ⟨x₁ + x₂, su₁ + su₂, sy₁ + sy₂, h₁.add h₂, by simp [stackedWindow_add, hu₁, hu₂],
      by simp [stackedWindow_add, hy₁, hy₂]⟩
  smul_mem' := by
    rintro c ⟨u₁, y₁⟩ ⟨x₁, su₁, sy₁, h₁, hu₁, hy₁⟩
    exact ⟨c • x₁, c • su₁, c • sy₁, h₁.smul c, by simp [stackedWindow_smul, hu₁],
      by simp [stackedWindow_smul, hy₁]⟩

/-- Membership characterization for `Matrix.seqLtiBehavior`. -/
theorem mem_seqLtiBehavior_iff (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (L : ℕ) (uBar : Fin L × m → R) (yBar : Fin L × p → R) :
    (uBar, yBar) ∈ seqLtiBehavior A B C D L ↔
      ∃ x u y, IsLtiTrajectory A B C D x u y L ∧
        stackedWindow u 0 L = uBar ∧ stackedWindow y 0 L = yBar := Iff.rfl

/-- Equivalent `windowExtend` characterization of `Matrix.seqLtiBehavior`. -/
theorem mem_seqLtiBehavior_iff_exists_state (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (D : Matrix p m R) (L : ℕ) (uBar : Fin L × m → R)
    (yBar : Fin L × p → R) :
    (uBar, yBar) ∈ seqLtiBehavior A B C D L ↔
      ∃ x : ℕ → n → R,
        IsLtiTrajectory A B C D x (windowExtend uBar) (windowExtend yBar) L := by
  constructor
  · rintro ⟨x, u, y, htraj, rfl, rfl⟩
    have hu : ∀ k < L, windowExtend (stackedWindow u 0 L) k = u k := fun k hk ↦ by
      ext r; simp [windowExtend, hk]
    have hy : ∀ k < L, windowExtend (stackedWindow y 0 L) k = y k := fun k hk ↦ by
      ext r; simp [windowExtend, hk]
    refine ⟨x, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hu k (by omega), htraj.1 k hk]
    · simp only [seqLtiOutput_apply, hy k hk, hu k hk]
      exact htraj.2 k hk
  · rintro ⟨x, htraj⟩
    exact ⟨x, windowExtend uBar, windowExtend yBar, htraj,
      stackedWindow_windowExtend uBar, stackedWindow_windowExtend yBar⟩

/-- Pointwise variation-of-constants recovery along a prefix where
`x (k + 1) = A *ᵥ x k + B *ᵥ u k` holds for all `k < T`. -/
theorem eq_controlTrajectory_of_lt {A : Matrix n n R} {B : Matrix n m R} {x : ℕ → n → R}
    {u : ℕ → m → R} {T : ℕ} (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    {t : ℕ} (ht : t ≤ T) :
    x t = controlTrajectory A B (x 0) u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hx t ht, ih (Nat.le_of_succ_le ht), controlTrajectory_succ]

variable [DecidableEq n]

/-- State evolution at step `L` expressed via `Matrix.revControllabilityMatrix`. -/
theorem controlTrajectory_eq_pow_add_revControllabilityMatrix (A : Matrix n n R)
    (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (L : ℕ) :
    controlTrajectory A B x₀ u L =
      (A ^ L) *ᵥ x₀ + revControllabilityMatrix A B L *ᵥ stackedWindow u 0 L := by
  rw [controlTrajectory_eq_pow_add_sum, revControllabilityMatrix_mulVec]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (f := fun k ↦ (A ^ (L - 1 - k) * B) *ᵥ fun c ↦ u k c)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Finite-horizon state identity `x L = A^L x 0 + C_L^rev u_[0, L-1]` whenever
`x (k + 1) = A *ᵥ x k + B *ᵥ u k` holds for `k < L`. -/
theorem state_eq_pow_add_revControllabilityMatrix {A : Matrix n n R} {B : Matrix n m R}
    {x : ℕ → n → R} {u : ℕ → m → R} {L : ℕ}
    (hx : ∀ k < L, x (k + 1) = A *ᵥ x k + B *ᵥ u k) :
    x L = (A ^ L) *ᵥ x 0 + revControllabilityMatrix A B L *ᵥ stackedWindow u 0 L := by
  rw [eq_controlTrajectory_of_lt hx le_rfl, controlTrajectory_eq_pow_add_revControllabilityMatrix]

/-- Stacked output identity along any `IsLtiTrajectory` on `{0, ..., L - 1}`:
`y_[0, L-1] = O_L(A, C) x 0 + T_L(A, B, C, D) u_[0, L-1]`. -/
theorem stackedWindow_output_eq_extendedObservability_add_ltiToeplitz
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} {D : Matrix p m R}
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R} {L : ℕ}
    (h : IsLtiTrajectory A B C D x u y L) :
    stackedWindow y 0 L =
      extendedObservabilityMatrix A C L *ᵥ x 0 +
        ltiToeplitzMatrix A B C D L *ᵥ stackedWindow u 0 L := by
  ext ⟨i, a⟩
  simp only [stackedWindow_apply, zero_add, Pi.add_apply,
    extendedObservabilityMatrix_mulVec_apply, ltiToeplitzMatrix_mulVec_apply]
  have hx_i : x i.1 = controlTrajectory A B (x 0) u i.1 :=
    eq_controlTrajectory_of_lt (fun k hk ↦ h.1 k (by omega)) le_rfl
  rw [h.2 i.1 i.isLt, seqLtiOutput_apply, hx_i, controlTrajectory_eq_pow_add_sum,
    mulVec_add, mulVec_mulVec]
  have hCsum : C *ᵥ ∑ k ∈ Finset.range i.1, (A ^ (i.1 - 1 - k) * B) *ᵥ u k =
      ∑ k ∈ Finset.range i.1, (C * A ^ (i.1 - 1 - k) * B) *ᵥ u k := by
    change C.mulVecLin (∑ k ∈ Finset.range i.1, (A ^ (i.1 - 1 - k) * B) *ᵥ u k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mulVec_mulVec, Matrix.mul_assoc]
  rw [hCsum]
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [add_assoc]
  congr 1
  congr 1
  symm
  simp_rw [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (f := fun j ↦
    if j < i.1 then ((C * A ^ (i.1 - 1 - j) * B) *ᵥ fun c ↦ u j c) a else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hk ↦ hk.2, fun hk ↦ ⟨hk.trans i.isLt, hk⟩⟩

/-- Behavioral membership characterized explicitly as
`yBar = O_L(A, C) x₀ + T_L(A, B, C, D) uBar`. -/
theorem mem_seqLtiBehavior_iff_eq_extendedObservability_add_ltiToeplitz
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (D : Matrix p m R)
    (L : ℕ) (uBar : Fin L × m → R) (yBar : Fin L × p → R) :
    (uBar, yBar) ∈ seqLtiBehavior A B C D L ↔
      ∃ x₀ : n → R, yBar =
        extendedObservabilityMatrix A C L *ᵥ x₀ + ltiToeplitzMatrix A B C D L *ᵥ uBar := by
  constructor
  · rintro ⟨x, u, y, htraj, rfl, rfl⟩
    exact ⟨x 0, stackedWindow_output_eq_extendedObservability_add_ltiToeplitz htraj⟩
  · rintro ⟨x₀, hy⟩
    let u := windowExtend uBar
    let x := controlTrajectory A B x₀ u
    let y := seqLtiOutput C D x u
    have htraj : IsLtiTrajectory A B C D x u y L :=
      ⟨fun k _ ↦ controlTrajectory_succ A B x₀ u k, fun k _ ↦ rfl⟩
    refine ⟨x, u, y, htraj, stackedWindow_windowExtend uBar, ?_⟩
    rw [stackedWindow_output_eq_extendedObservability_add_ltiToeplitz htraj,
      stackedWindow_windowExtend uBar]
    exact hy.symm

/-- Block Hankel factorization along any trajectory on `{0, ..., T - 1}` with `L ≤ T`:
`H_L(y) = O_L(A, C) * X_0 + T_L(A, B, C, D) * H_L(u)`, where `X_0` is the `n × (T + 1 - L)`
matrix `(colBlockHankel x 1 (T + 1 - L)).submatrix (Prod.mk 0) id`. -/
theorem colBlockHankel_output_eq_extendedObservability_add_ltiToeplitz
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} {D : Matrix p m R}
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R} {L T : ℕ}
    (htraj : IsLtiTrajectory A B C D x u y T) (hLT : L ≤ T) :
    let M := T + 1 - L
    colBlockHankel y L M =
      extendedObservabilityMatrix A C L * (colBlockHankel x 1 M).submatrix (Prod.mk 0) id +
        ltiToeplitzMatrix A B C D L * colBlockHankel u L M := by
  intro M
  ext ⟨i, a⟩ j
  have hshift := htraj.shift (a := j.1) (L := L) (by omega)
  have hcol := congrFun
    (stackedWindow_output_eq_extendedObservability_add_ltiToeplitz hshift) (i, a)
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Nat.add_comm] using hcol

end BehaviorAndFactorization

section ObservabilityAndLeftInverse

variable {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Kernel of `Matrix.extendedObservabilityMatrix A C N` coincides with
`Matrix.unobservableSubmoduleUpTo A C N`. -/
theorem ker_extendedObservabilityMatrix_eq_unobservableSubmoduleUpTo
    (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    LinearMap.ker (extendedObservabilityMatrix A C N).mulVecLin =
      unobservableSubmoduleUpTo A C N := by
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, mem_unobservableSubmoduleUpTo_iff]
  constructor
  · intro hv k hk
    ext a
    have hq := congrFun hv (⟨k, hk⟩, a)
    simpa [extendedObservabilityMatrix_mulVec_apply] using hq
  · intro hv
    ext ⟨k, hk⟩
    rw [extendedObservabilityMatrix_mulVec_apply, hv k.1 k.isLt]
    rfl

/-- Over any commutative ring, `(O_N(A, C))ᵀ * O_N(A, C) = W_o(A, C, N)`. -/
theorem extendedObservabilityMatrix_transpose_mul_self [Fintype p]
    (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    (extendedObservabilityMatrix A C N)ᵀ * extendedObservabilityMatrix A C N =
      observabilityGramian A C N := by
  ext i j
  simp only [observabilityGramian_def, Matrix.sum_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, extendedObservabilityMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (f := fun k ↦
    ∑ a : p, (C * A ^ k) a i * (C * A ^ k) a j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply]

/-- Over any commutative ring, `Matrix.IsObservable A C` holds if and only if
`extendedObservabilityMatrix A C (Fintype.card n)` has trivial kernel. -/
theorem isObservable_iff_ker_extendedObservabilityMatrix (A : Matrix n n R)
    (C : Matrix p n R) :
    IsObservable A C ↔
      LinearMap.ker (extendedObservabilityMatrix A C (Fintype.card n)).mulVecLin = ⊥ := by
  rw [isObservable_iff_unobservableSubmoduleUpTo_card,
    ker_extendedObservabilityMatrix_eq_unobservableSubmoduleUpTo]

/-- Over a field, `Matrix.IsObservable A C` holds if and only if
`extendedObservabilityMatrix A C (Fintype.card n)` has full column rank `Fintype.card n`. -/
theorem isObservable_iff_rank_extendedObservabilityMatrix {K : Type*} [Field K]
    (A : Matrix n n K) (C : Matrix p n K) :
    IsObservable A C ↔
      (extendedObservabilityMatrix A C (Fintype.card n)).rank = Fintype.card n := by
  rw [isObservable_iff_ker_extendedObservabilityMatrix, LinearMap.ker_eq_bot]
  exact (Matrix.rank_eq_card_iff_mulVec_injective _).symm

end ObservabilityAndLeftInverse

section RealGramianLeftInverse

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Over `ℝ`, the observability-Gramian left inverse
`W_o(A, C, |n|)⁻¹ * (O_{|n|}(A, C))ᵀ`. -/
noncomputable def observabilityGramianLeftInv (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    Matrix n (Fin (Fintype.card n) × p) ℝ :=
  (observabilityGramian A C (Fintype.card n))⁻¹ *
    (extendedObservabilityMatrix A C (Fintype.card n))ᵀ

/-- Definitional unfolding of `Matrix.observabilityGramianLeftInv`. -/
theorem observabilityGramianLeftInv_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    observabilityGramianLeftInv A C =
      (observabilityGramian A C (Fintype.card n))⁻¹ *
        (extendedObservabilityMatrix A C (Fintype.card n))ᵀ := rfl

/-- Whenever `(A, C)` is observable over `ℝ`, `observabilityGramianLeftInv A C` is a left inverse
of `extendedObservabilityMatrix A C (Fintype.card n)`. -/
theorem observabilityGramianLeftInv_mul_extendedObservabilityMatrix {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} (hobs : IsObservable A C) :
    observabilityGramianLeftInv A C * extendedObservabilityMatrix A C (Fintype.card n) = 1 := by
  have hpos : (observabilityGramian A C (Fintype.card n)).PosDef :=
    isObservable_iff_posDef_observabilityGramian_card.mp hobs
  rw [observabilityGramianLeftInv_def, Matrix.mul_assoc,
    extendedObservabilityMatrix_transpose_mul_self]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)

end RealGramianLeftInverse

section StateEstimationStability

variable {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- `|n|`-step initial-state estimator `M_obs *ᵥ (yTilde - T_{|n|}(A, B, C, D) *ᵥ uTilde)`. -/
def initStateEstimator (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (Mobs : Matrix n (Fin (Fintype.card n) × p) R)
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) : n → R :=
  Mobs *ᵥ (yTilde - ltiToeplitzMatrix A B C D (Fintype.card n) *ᵥ uTilde)

/-- Definitional unfolding of `Matrix.initStateEstimator`. -/
theorem initStateEstimator_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (Mobs : Matrix n (Fin (Fintype.card n) × p) R)
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    initStateEstimator A B C D Mobs uTilde yTilde =
      Mobs *ᵥ (yTilde - ltiToeplitzMatrix A B C D (Fintype.card n) *ᵥ uTilde) := rfl

/-- `|n|`-step terminal-state estimator
`A^|n| *ᵥ initStateEstimator(...) + C_{|n|}^rev *ᵥ uTilde`. -/
def termStateEstimator (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (Mobs : Matrix n (Fin (Fintype.card n) × p) R)
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) : n → R :=
  (A ^ Fintype.card n) *ᵥ initStateEstimator A B C D Mobs uTilde yTilde +
    revControllabilityMatrix A B (Fintype.card n) *ᵥ uTilde

/-- Definitional unfolding of `Matrix.termStateEstimator`. -/
theorem termStateEstimator_def (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (D : Matrix p m R) (Mobs : Matrix n (Fin (Fintype.card n) × p) R)
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    termStateEstimator A B C D Mobs uTilde yTilde =
      (A ^ Fintype.card n) *ᵥ initStateEstimator A B C D Mobs uTilde yTilde +
        revControllabilityMatrix A B (Fintype.card n) *ᵥ uTilde := rfl

/-- Exact noiseless initial-state recovery when `Mobs * O_{|n|}(A, C) = 1`. -/
theorem initStateEstimator_exact {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (htraj : IsLtiTrajectory A B C D x u y (Fintype.card n)) :
    initStateEstimator A B C D Mobs (stackedWindow u 0 (Fintype.card n))
      (stackedWindow y 0 (Fintype.card n)) = x 0 := by
  rw [initStateEstimator_def, stackedWindow_output_eq_extendedObservability_add_ltiToeplitz htraj,
    add_sub_cancel_right, mulVec_mulVec, hleft, one_mulVec]

/-- Exact noiseless terminal-state recovery when `Mobs * O_{|n|}(A, C) = 1` and the state
transition holds up to `|n| - 1`. -/
theorem termStateEstimator_exact {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (hx : ∀ k < Fintype.card n, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hy : ∀ k < Fintype.card n, y k = seqLtiOutput C D x u k) :
    termStateEstimator A B C D Mobs (stackedWindow u 0 (Fintype.card n))
      (stackedWindow y 0 (Fintype.card n)) = x (Fintype.card n) := by
  have htraj : IsLtiTrajectory A B C D x u y (Fintype.card n) :=
    ⟨fun k hk ↦ hx k (by omega), hy⟩
  rw [termStateEstimator_def, initStateEstimator_exact hleft htraj,
    ← state_eq_pow_add_revControllabilityMatrix hx]

/-- Error decomposition for `Matrix.initStateEstimator`. -/
theorem initStateEstimator_sub_eq {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (htraj : IsLtiTrajectory A B C D x u y (Fintype.card n))
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    initStateEstimator A B C D Mobs uTilde yTilde - x 0 =
      Mobs *ᵥ ((yTilde - stackedWindow y 0 (Fintype.card n)) -
        ltiToeplitzMatrix A B C D (Fintype.card n) *ᵥ
          (uTilde - stackedWindow u 0 (Fintype.card n))) := by
  have hex := initStateEstimator_exact hleft htraj
  conv_lhs => rw [← hex]
  rw [initStateEstimator_def, initStateEstimator_def, ← mulVec_sub]
  congr 1
  rw [mulVec_sub]
  abel

/-- Error decomposition for `Matrix.termStateEstimator`. -/
theorem termStateEstimator_sub_eq {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (hx : ∀ k < Fintype.card n, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hy : ∀ k < Fintype.card n, y k = seqLtiOutput C D x u k)
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    termStateEstimator A B C D Mobs uTilde yTilde - x (Fintype.card n) =
      ((A ^ Fintype.card n) * Mobs) *ᵥ (yTilde - stackedWindow y 0 (Fintype.card n)) +
        (revControllabilityMatrix A B (Fintype.card n) -
          (A ^ Fintype.card n) * Mobs * ltiToeplitzMatrix A B C D (Fintype.card n)) *ᵥ
          (uTilde - stackedWindow u 0 (Fintype.card n)) := by
  have htraj : IsLtiTrajectory A B C D x u y (Fintype.card n) :=
    ⟨fun k hk ↦ hx k (by omega), hy⟩
  have hex := termStateEstimator_exact hleft hx hy
  conv_lhs => rw [← hex]
  rw [termStateEstimator_def, termStateEstimator_def, add_sub_add_comm, ← mulVec_sub,
    ← mulVec_sub]
  have hinit := initStateEstimator_sub_eq hleft htraj uTilde yTilde
  rw [← initStateEstimator_exact hleft htraj] at hinit
  rw [hinit, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, sub_mulVec]
  abel

end StateEstimationStability

section QuantitativeStateEstimationBounds

variable {R n m p : Type*} [NormedCommRing R] [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Quantitative `ℓ∞` stability bound for `Matrix.initStateEstimator`. -/
theorem norm_initStateEstimator_sub_le {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (htraj : IsLtiTrajectory A B C D x u y (Fintype.card n))
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    ‖initStateEstimator A B C D Mobs uTilde yTilde - x 0‖ ≤
      maxRowL1Norm Mobs * (‖yTilde - stackedWindow y 0 (Fintype.card n)‖ +
        maxRowL1Norm (ltiToeplitzMatrix A B C D (Fintype.card n)) *
          ‖uTilde - stackedWindow u 0 (Fintype.card n)‖) := by
  rw [initStateEstimator_sub_eq hleft htraj]
  refine (norm_mulVec_le_maxRowL1Norm_mul Mobs _).trans
    (mul_le_mul_of_nonneg_left ?_ (maxRowL1Norm_nonneg Mobs))
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mulVec_le_maxRowL1Norm_mul _ _))

/-- Quantitative `ℓ¹` stability bound for `Matrix.initStateEstimator`. -/
theorem sum_norm_initStateEstimator_sub_le {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (htraj : IsLtiTrajectory A B C D x u y (Fintype.card n))
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    (∑ i : n, ‖(initStateEstimator A B C D Mobs uTilde yTilde - x 0) i‖) ≤
      maxColL1Norm Mobs *
        ((∑ q, ‖(yTilde - stackedWindow y 0 (Fintype.card n)) q‖) +
          maxColL1Norm (ltiToeplitzMatrix A B C D (Fintype.card n)) *
            (∑ q, ‖(uTilde - stackedWindow u 0 (Fintype.card n)) q‖)) := by
  rw [initStateEstimator_sub_eq hleft htraj]
  refine (sum_norm_mulVec_le_maxColL1Norm_mul Mobs _).trans
    (mul_le_mul_of_nonneg_left ?_ (maxColL1Norm_nonneg Mobs))
  calc (∑ q, ‖((yTilde - stackedWindow y 0 (Fintype.card n)) -
          ltiToeplitzMatrix A B C D (Fintype.card n) *ᵥ
            (uTilde - stackedWindow u 0 (Fintype.card n))) q‖)
      ≤ ∑ q, (‖(yTilde - stackedWindow y 0 (Fintype.card n)) q‖ +
          ‖(ltiToeplitzMatrix A B C D (Fintype.card n) *ᵥ
            (uTilde - stackedWindow u 0 (Fintype.card n))) q‖) :=
        Finset.sum_le_sum fun q _ ↦ norm_sub_le _ _
    _ = (∑ q, ‖(yTilde - stackedWindow y 0 (Fintype.card n)) q‖) +
          (∑ q, ‖(ltiToeplitzMatrix A B C D (Fintype.card n) *ᵥ
            (uTilde - stackedWindow u 0 (Fintype.card n))) q‖) := Finset.sum_add_distrib
    _ ≤ (∑ q, ‖(yTilde - stackedWindow y 0 (Fintype.card n)) q‖) +
          maxColL1Norm (ltiToeplitzMatrix A B C D (Fintype.card n)) *
            (∑ q, ‖(uTilde - stackedWindow u 0 (Fintype.card n)) q‖) :=
        add_le_add le_rfl (sum_norm_mulVec_le_maxColL1Norm_mul _ _)

/-- Quantitative `ℓ∞` stability bound for `Matrix.termStateEstimator`. -/
theorem norm_termStateEstimator_sub_le {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (hx : ∀ k < Fintype.card n, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hy : ∀ k < Fintype.card n, y k = seqLtiOutput C D x u k)
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    ‖termStateEstimator A B C D Mobs uTilde yTilde - x (Fintype.card n)‖ ≤
      maxRowL1Norm ((A ^ Fintype.card n) * Mobs) * ‖yTilde - stackedWindow y 0 (Fintype.card n)‖ +
        (maxRowL1Norm (revControllabilityMatrix A B (Fintype.card n)) +
          maxRowL1Norm ((A ^ Fintype.card n) * Mobs *
            ltiToeplitzMatrix A B C D (Fintype.card n))) *
          ‖uTilde - stackedWindow u 0 (Fintype.card n)‖ := by
  rw [termStateEstimator_sub_eq hleft hx hy]
  refine (norm_add_le _ _).trans (add_le_add (norm_mulVec_le_maxRowL1Norm_mul _ _) ?_)
  refine (norm_mulVec_le_maxRowL1Norm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [sub_eq_add_neg, maxRowL1Norm_neg] using
    maxRowL1Norm_add_le (revControllabilityMatrix A B (Fintype.card n))
      (-((A ^ Fintype.card n) * Mobs * ltiToeplitzMatrix A B C D (Fintype.card n)))

/-- Quantitative `ℓ¹` stability bound for `Matrix.termStateEstimator`. -/
theorem sum_norm_termStateEstimator_sub_le {A : Matrix n n R} {B : Matrix n m R}
    {C : Matrix p n R} {D : Matrix p m R} {Mobs : Matrix n (Fin (Fintype.card n) × p) R}
    (hleft : Mobs * extendedObservabilityMatrix A C (Fintype.card n) = 1)
    {x : ℕ → n → R} {u : ℕ → m → R} {y : ℕ → p → R}
    (hx : ∀ k < Fintype.card n, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hy : ∀ k < Fintype.card n, y k = seqLtiOutput C D x u k)
    (uTilde : Fin (Fintype.card n) × m → R) (yTilde : Fin (Fintype.card n) × p → R) :
    (∑ i : n, ‖(termStateEstimator A B C D Mobs uTilde yTilde - x (Fintype.card n)) i‖) ≤
      maxColL1Norm ((A ^ Fintype.card n) * Mobs) *
          (∑ q, ‖(yTilde - stackedWindow y 0 (Fintype.card n)) q‖) +
        (maxColL1Norm (revControllabilityMatrix A B (Fintype.card n)) +
          maxColL1Norm ((A ^ Fintype.card n) * Mobs *
            ltiToeplitzMatrix A B C D (Fintype.card n))) *
          (∑ q, ‖(uTilde - stackedWindow u 0 (Fintype.card n)) q‖) := by
  rw [termStateEstimator_sub_eq hleft hx hy]
  calc (∑ i : n, ‖(((A ^ Fintype.card n) * Mobs) *ᵥ
          (yTilde - stackedWindow y 0 (Fintype.card n)) +
          (revControllabilityMatrix A B (Fintype.card n) -
            (A ^ Fintype.card n) * Mobs * ltiToeplitzMatrix A B C D (Fintype.card n)) *ᵥ
            (uTilde - stackedWindow u 0 (Fintype.card n))) i‖)
      ≤ ∑ i : n, (‖(((A ^ Fintype.card n) * Mobs) *ᵥ
            (yTilde - stackedWindow y 0 (Fintype.card n))) i‖ +
          ‖((revControllabilityMatrix A B (Fintype.card n) -
            (A ^ Fintype.card n) * Mobs * ltiToeplitzMatrix A B C D (Fintype.card n)) *ᵥ
            (uTilde - stackedWindow u 0 (Fintype.card n))) i‖) :=
        Finset.sum_le_sum fun i _ ↦ norm_add_le _ _
    _ = (∑ i : n, ‖(((A ^ Fintype.card n) * Mobs) *ᵥ
            (yTilde - stackedWindow y 0 (Fintype.card n))) i‖) +
          (∑ i : n, ‖((revControllabilityMatrix A B (Fintype.card n) -
            (A ^ Fintype.card n) * Mobs * ltiToeplitzMatrix A B C D (Fintype.card n)) *ᵥ
            (uTilde - stackedWindow u 0 (Fintype.card n))) i‖) := Finset.sum_add_distrib
    _ ≤ maxColL1Norm ((A ^ Fintype.card n) * Mobs) *
            (∑ q, ‖(yTilde - stackedWindow y 0 (Fintype.card n)) q‖) +
          maxColL1Norm (revControllabilityMatrix A B (Fintype.card n) -
            (A ^ Fintype.card n) * Mobs * ltiToeplitzMatrix A B C D (Fintype.card n)) *
            (∑ q, ‖(uTilde - stackedWindow u 0 (Fintype.card n)) q‖) :=
        add_le_add (sum_norm_mulVec_le_maxColL1Norm_mul _ _)
          (sum_norm_mulVec_le_maxColL1Norm_mul _ _)
    _ ≤ maxColL1Norm ((A ^ Fintype.card n) * Mobs) *
            (∑ q, ‖(yTilde - stackedWindow y 0 (Fintype.card n)) q‖) +
          (maxColL1Norm (revControllabilityMatrix A B (Fintype.card n)) +
            maxColL1Norm ((A ^ Fintype.card n) * Mobs *
              ltiToeplitzMatrix A B C D (Fintype.card n))) *
            (∑ q, ‖(uTilde - stackedWindow u 0 (Fintype.card n)) q‖) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        simpa only [sub_eq_add_neg, maxColL1Norm_neg] using
          maxColL1Norm_add_le (revControllabilityMatrix A B (Fintype.card n))
            (-((A ^ Fintype.card n) * Mobs * ltiToeplitzMatrix A B C D (Fintype.card n)))

end QuantitativeStateEstimationBounds

end LtiOperators

end Matrix
