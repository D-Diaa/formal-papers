module

public import PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rectangular Weighing Designs, Structural Bounds, and Foldover Matrices

This module builds on `PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix`
(`Matrix.IsWeighingMatrix`) to formalize rectangular weighing designs `W(|m|, |n|, k)`
(`Matrix.WeighingDesign`), bridges between `Matrix.IsWeighingMatrix`, `Matrix.WeighingDesign`,
and `Matrix.IsHadamard`, structural parameter bounds, square specialization over
characteristic-zero fields, vertical concatenation, foldover designs with zero column sums and
interaction orthogonality, and explicit concrete weighing matrices of orders `4` and `6`.

## Main declarations

- **Core predicate (`Matrix`)**:
  - `Matrix.WeighingDesign`, `Matrix.weighingDesign_iff`.
- **Weighing matrix bridges and Hadamard links (`Matrix`)**:
  - `Matrix.IsWeighingMatrix.toWeighingDesign`, `Matrix.isWeighingMatrix_neg_iff`,
    `Matrix.isWeighingMatrix_reindex_iff`, `Matrix.IsHadamard.isWeighingMatrix`,
    `Matrix.IsWeighingMatrix.isHadamard`.
- **Weighing design API, inner products, and structural bounds (`Matrix`)**:
  - `Matrix.WeighingDesign.neg`, `Matrix.weighingDesign_neg_iff`,
    `Matrix.WeighingDesign.reindex`, `Matrix.weighingDesign_reindex_iff`,
    `Matrix.weighingDesign_submatrix_equiv_iff`,
    `Matrix.WeighingDesign.submatrix_cols`, `Matrix.WeighingDesign.entry_sq_eq_one`,
    `Matrix.WeighingDesign.entry_cube`, `Matrix.WeighingDesign.dotProduct_col_self`,
    `Matrix.WeighingDesign.dotProduct_col_ne`, `Matrix.WeighingDesign.weight_le_card`,
    `Matrix.WeighingDesign.card_le_of_weighingDesign`,
    `Matrix.WeighingDesign.card_le_of_weighingDesign_of_pos`,
    `Matrix.WeighingDesign.toIsWeighingMatrix`,
    `Matrix.WeighingDesign.toIsWeighingMatrix_of_equiv`,
    `Matrix.WeighingDesign.toIsWeighingMatrix_of_card_eq`,
    `Matrix.WeighingDesign.fromRows`, `Matrix.WeighingDesign.fromRows_nonempty`.
- **Foldover construction (`Matrix`)**:
  - `Matrix.foldover`, `Matrix.foldover_inl`, `Matrix.foldover_inr`,
    `Matrix.foldover_entry_mem`, `Matrix.foldover_sum_col_eq_zero`,
    `Matrix.foldover_transpose_mul`, `Matrix.foldover_dotProduct_interaction_eq_zero`,
    `Matrix.foldover_dotProduct_sq_eq_zero`, `Matrix.WeighingDesign.foldover`,
    `Matrix.WeighingDesign.foldover_nonempty`.
- **Concrete witnesses (`Matrix`)**:
  - `Matrix.weighing442`, `Matrix.isWeighingMatrix_weighing442`,
    `Matrix.conference6`, `Matrix.isWeighingMatrix_conference6`.
-/

@[expose] public section

namespace Matrix

/-! ### Core Definitions -/

/-- An `m × n` matrix `W` over `R` is a **weighing design** of weight `k` if every entry belongs
to `{-1, 0, 1}`, every column contains exactly `k` nonzero entries, every row contains at most
`Fintype.card m - k` zero entries, and `Wᵀ * W = (k : R) • 1`. -/
structure WeighingDesign {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] [DecidableEq R] (W : Matrix m n R) (k : ℕ) : Prop where
  /-- Every entry of `W` belongs to `{-1, 0, 1}`. -/
  entry_mem : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1
  /-- Every column of `W` contains exactly `k` nonzero entries. -/
  col_weight : ∀ j, (Finset.univ.filter fun i ↦ W i j ≠ 0).card = k
  /-- Every row of `W` contains at most `Fintype.card m - k` zero entries. -/
  row_zeros_le : ∀ i, (Finset.univ.filter fun j ↦ W i j = 0).card ≤ Fintype.card m - k
  /-- The columns of `W` are mutually orthogonal with squared norm `k`. -/
  transpose_mul : Wᵀ * W = (k : R) • (1 : Matrix n n R)

/-- Logical equivalence unfolding `Matrix.WeighingDesign`. -/
theorem weighingDesign_iff {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] [DecidableEq R] (W : Matrix m n R) (k : ℕ) :
    W.WeighingDesign k ↔
      (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
        (∀ j, (Finset.univ.filter fun i ↦ W i j ≠ 0).card = k) ∧
        (∀ i, (Finset.univ.filter fun j ↦ W i j = 0).card ≤ Fintype.card m - k) ∧
        Wᵀ * W = (k : R) • (1 : Matrix n n R) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-! ### Private Helper Lemmas -/

private lemma neg_entry_mem {R : Type*} [Ring R] {x : R}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) : -x = -1 ∨ -x = 0 ∨ -x = 1 := by
  rcases hx with rfl | rfl | rfl
  · exact Or.inr (Or.inr (neg_neg 1))
  · exact Or.inr (Or.inl neg_zero)
  · exact Or.inl rfl

private lemma card_filter_equiv {m m' : Type*} [Fintype m] [Fintype m']
    (e : m ≃ m') (p : m → Prop) (q : m' → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i ↔ p (e.symm i)) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp [hpq i]

private lemma transpose_mul_eq_smul_one_of_equiv {m n m' n' R : Type*} [Fintype m] [Fintype m']
    [DecidableEq n] [DecidableEq n'] [CommRing R]
    (e₁ : m ≃ m') (e₂ : n ≃ n') {W : Matrix m n R} {k : ℕ}
    (hW : Wᵀ * W = (k : R) • (1 : Matrix n n R)) :
    (reindex e₁ e₂ W)ᵀ * reindex e₁ e₂ W = (k : R) • (1 : Matrix n' n' R) := by
  rw [transpose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, hW]
  simp [submatrix_smul]

/-! ### Weighing Matrix Bridges and Hadamard Links -/

section WeighingMatrix

/-- Over a characteristic-zero integral domain, every square weighing matrix of order `n` and
weight `k` is a weighing design of size `n × n` and weight `k`. -/
theorem IsWeighingMatrix.toWeighingDesign {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]
    {W : Matrix n n R} {k : ℕ} (hW : W.IsWeighingMatrix k) :
    W.WeighingDesign k where
  entry_mem := hW.apply_mem
  col_weight j :=
    (congrArg Finset.card (Finset.ext fun i ↦ by
      rw [Finset.mem_filter, Finset.mem_filter]
      simp)).trans (hW.transpose.card_row_filter_ne_zero j)
  row_zeros_le i := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset n)) (fun j ↦ W i j = 0)
    have hnz : (Finset.univ.filter fun j ↦ ¬ W i j = 0).card = k := by
      simpa using hW.card_row_filter_ne_zero i
    rw [Finset.card_univ, hnz] at hcard
    omega
  transpose_mul := hW.transpose_mul

/-- A square matrix over any ring is a weighing matrix of weight `k` if and only if its negation
is. -/
theorem isWeighingMatrix_neg_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {W : Matrix n n R} {k : ℕ} :
    (-W).IsWeighingMatrix k ↔ W.IsWeighingMatrix k :=
  ⟨fun h ↦ by simpa using h.neg, IsWeighingMatrix.neg⟩

/-- Reindexing a square matrix over any ring by equivalences preserves
`Matrix.IsWeighingMatrix`. -/
theorem isWeighingMatrix_reindex_iff {n n' R : Type*} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Ring R] {W : Matrix n n R} {k : ℕ} (e₁ e₂ : n ≃ n') :
    (reindex e₁ e₂ W).IsWeighingMatrix k ↔ W.IsWeighingMatrix k :=
  ⟨fun h ↦ by simpa using h.reindex e₁.symm e₂.symm, fun h ↦ h.reindex e₁ e₂⟩

end WeighingMatrix

section Hadamard

/-- Every Hadamard matrix over an integral domain with trivial star is a weighing matrix whose
weight equals the order of the matrix. -/
theorem IsHadamard.isWeighingMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] [StarRing R] [TrivialStar R]
    {W : Matrix n n R} (hW : W.IsHadamard) :
    W.IsWeighingMatrix (Fintype.card n) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hW.apply_mem i j) with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact hW.mul_conjTranspose

/-- A square weighing matrix over a characteristic-zero integral domain with trivial star whose
weight equals the order of the matrix is a Hadamard matrix. -/
theorem IsWeighingMatrix.isHadamard {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] [TrivialStar R] [IsDomain R] [CharZero R]
    {W : Matrix n n R} {k : ℕ} (hk : k = Fintype.card n) (hW : W.IsWeighingMatrix k) :
    W.IsHadamard :=
  isWeighingMatrix_card_iff_isHadamard.mp (hk ▸ hW)

end Hadamard

/-! ### Rectangular Weighing Design API and Structural Bounds -/

section WeighingDesign

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [CommRing R] [DecidableEq R] {W : Matrix m n R} {k : ℕ}

/-- Negating a weighing design of weight `k` yields a weighing design of weight `k`. -/
theorem WeighingDesign.neg (hW : W.WeighingDesign k) :
    (-W).WeighingDesign k where
  entry_mem i j := neg_entry_mem (hW.entry_mem i j)
  col_weight j := by simp [hW.col_weight j]
  row_zeros_le i := by simpa using hW.row_zeros_le i
  transpose_mul := by simp [transpose_neg, hW.transpose_mul]

/-- A matrix is a weighing design of weight `k` if and only if its negation is. -/
@[simp]
theorem weighingDesign_neg_iff :
    (-W).WeighingDesign k ↔ W.WeighingDesign k :=
  ⟨fun h ↦ by simpa using h.neg, WeighingDesign.neg⟩

/-- Reindexing the rows and columns of a weighing design by equivalences preserves
`WeighingDesign`. -/
theorem WeighingDesign.reindex {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq m'] [DecidableEq n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (hW : W.WeighingDesign k) :
    (Matrix.reindex e₁ e₂ W).WeighingDesign k where
  entry_mem i j := by simpa [reindex_apply] using hW.entry_mem (e₁.symm i) (e₂.symm j)
  col_weight j :=
    (card_filter_equiv e₁ (fun i ↦ W i (e₂.symm j) ≠ 0)
      (fun i ↦ (Matrix.reindex e₁ e₂ W) i j ≠ 0) fun _ ↦ Iff.rfl).trans
      (hW.col_weight (e₂.symm j))
  row_zeros_le i := by
    have hcard := le_trans
      (card_filter_equiv e₂ (fun j ↦ W (e₁.symm i) j = 0)
        (fun j ↦ (Matrix.reindex e₁ e₂ W) i j = 0) fun _ ↦ Iff.rfl).le
      (hW.row_zeros_le (e₁.symm i))
    rwa [Fintype.card_congr e₁] at hcard
  transpose_mul := transpose_mul_eq_smul_one_of_equiv e₁ e₂ hW.transpose_mul

/-- Reindexing a matrix by equivalences preserves `WeighingDesign`. -/
theorem weighingDesign_reindex_iff {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq m'] [DecidableEq n'] (e₁ : m ≃ m') (e₂ : n ≃ n') :
    (Matrix.reindex e₁ e₂ W).WeighingDesign k ↔ W.WeighingDesign k :=
  ⟨fun h ↦ by simpa using h.reindex e₁.symm e₂.symm, fun h ↦ h.reindex e₁ e₂⟩

/-- Reindexing a matrix via `Matrix.submatrix` by equivalences preserves `WeighingDesign`. -/
@[simp]
theorem weighingDesign_submatrix_equiv_iff {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq m'] [DecidableEq n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (W.submatrix e₁ e₂).WeighingDesign k ↔ W.WeighingDesign k := by
  simpa [reindex_apply] using weighingDesign_reindex_iff e₁.symm e₂.symm

/-- Selecting an injective family of columns from a weighing design of weight `k` yields a
weighing design of weight `k`. -/
theorem WeighingDesign.submatrix_cols {n' : Type*} [Fintype n'] [DecidableEq n']
    (f : n' ↪ n) (hW : W.WeighingDesign k) :
    (W.submatrix id f).WeighingDesign k where
  entry_mem i j := hW.entry_mem i (f j)
  col_weight j := hW.col_weight (f j)
  row_zeros_le i := by
    refine le_trans ?_ (hW.row_zeros_le i)
    refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) f.injective.injOn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  transpose_mul := by
    ext j₁ j₂
    have h := congr($hW.transpose_mul (f j₁) (f j₂))
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    simp only [f.injective.eq_iff] at h
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simpa [Matrix.mul_apply] using h

/-- Every nonzero entry of a weighing design squares to `1`. -/
theorem WeighingDesign.entry_sq_eq_one (hW : W.WeighingDesign k) {i : m} {j : n}
    (hij : W i j ≠ 0) : W i j ^ 2 = 1 := by
  rcases hW.entry_mem i j with h | h | h
  · rw [h]
    ring
  · exact (hij h).elim
  · rw [h]
    ring

/-- Every entry `W i j` of a weighing design satisfies `W i j ^ 3 = W i j`. -/
theorem WeighingDesign.entry_cube (hW : W.WeighingDesign k) (i : m) (j : n) :
    W i j ^ 3 = W i j := by
  rcases hW.entry_mem i j with h | h | h <;> rw [h] <;> ring

/-- Each column of a weighing design of weight `k` has self dot product `k`. -/
theorem WeighingDesign.dotProduct_col_self (hW : W.WeighingDesign k) (j : n) :
    (fun i ↦ W i j) ⬝ᵥ (fun i ↦ W i j) = (k : R) := by
  simpa [dotProduct, Matrix.mul_apply] using congr($hW.transpose_mul j j)

/-- Distinct columns of a weighing design are orthogonal. -/
theorem WeighingDesign.dotProduct_col_ne (hW : W.WeighingDesign k) {j₁ j₂ : n} (hj : j₁ ≠ j₂) :
    (fun i ↦ W i j₁) ⬝ᵥ (fun i ↦ W i j₂) = 0 := by
  simpa [dotProduct, Matrix.mul_apply, hj] using congr($hW.transpose_mul j₁ j₂)

/-- If `n` is nonempty, the weight `k` of an `m × n` weighing design is at most `Fintype.card m`. -/
theorem WeighingDesign.weight_le_card [Nonempty n] (hW : W.WeighingDesign k) :
    k ≤ Fintype.card m := by
  obtain ⟨j⟩ := ‹Nonempty n›
  rw [← hW.col_weight j, ← Finset.card_univ]
  exact Finset.card_filter_le Finset.univ _

/-- Over a linearly ordered strictly ordered ring, a weighing design of positive weight `k` has
at most as many columns as rows. -/
theorem WeighingDesign.card_le_of_weighingDesign_of_pos
    [LinearOrder R] [IsStrictOrderedRing R]
    (hk : 0 < k) (hW : W.WeighingDesign k) :
    Fintype.card n ≤ Fintype.card m := by
  let cols : n → (m → R) := fun j i ↦ W i j
  have hli : LinearIndependent R cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    have hdot : (∑ j : n, c j • cols j) ⬝ᵥ cols j₀ = 0 := by
      rw [hc, zero_dotProduct]
    have hsum : (∑ j : n, c j • cols j) ⬝ᵥ cols j₀ = c j₀ * (k : R) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ j : n, (∑ i : m, c j * cols j i * cols j₀ i) =
          if j = j₀ then c j₀ * (k : R) else 0 := fun j ↦ by
        have hassoc : (∑ i : m, c j * cols j i * cols j₀ i) =
            c j * ((fun i ↦ W i j) ⬝ᵥ (fun i ↦ W i j₀)) := by
          simp [cols, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hassoc]
        by_cases hj : j = j₀
        · subst hj
          simp [hW.dotProduct_col_self j]
        · simp [hj, hW.dotProduct_col_ne hj]
      simp [hterm]
    have hk_ne : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    exact (mul_eq_zero.mp (hsum.symm.trans hdot)).resolve_right hk_ne
  let basisFinset : Finset (m → R) := Finset.univ.image (Pi.basisFun R m)
  have hspan : Submodule.span R (basisFinset : Set (m → R)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (Pi.basisFun R m).span_eq
  have hmk := linearIndependent_le_span_finset cols hli basisFinset hspan
  have hnat : Fintype.card n ≤ basisFinset.card := by simpa using hmk
  exact hnat.trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- Over a linearly ordered strictly ordered ring, a weighing design with nonempty row index
type has at most as many columns as rows. -/
theorem WeighingDesign.card_le_of_weighingDesign [Nonempty m]
    [LinearOrder R] [IsStrictOrderedRing R] (hW : W.WeighingDesign k) :
    Fintype.card n ≤ Fintype.card m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨i⟩ := ‹Nonempty m›
    have hzero : ∀ j : n, W i j = 0 := fun j ↦ by
      by_contra hij
      have hmem : i ∈ Finset.univ.filter fun i' ↦ W i' j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
      have hcard := hW.col_weight j
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty i hmem
    have hfull : Finset.univ.filter (fun j ↦ W i j = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ hzero j
    have hle := hW.row_zeros_le i
    rw [hfull, Finset.card_univ, Nat.sub_zero] at hle
    exact hle
  · exact hW.card_le_of_weighingDesign_of_pos hk

/-- Vertical concatenation of two weighing designs of weights `k₁` and `k₂` (with `k₁ ≤ |m₁|`
and `k₂ ≤ |m₂|`) yields a weighing design of weight `k₁ + k₂`. -/
theorem WeighingDesign.fromRows {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] {W₁ : Matrix m₁ n R} {W₂ : Matrix m₂ n R} {k₁ k₂ : ℕ}
    (hW₁ : W₁.WeighingDesign k₁) (hW₂ : W₂.WeighingDesign k₂)
    (hk₁ : k₁ ≤ Fintype.card m₁) (hk₂ : k₂ ≤ Fintype.card m₂) :
    (Matrix.fromRows W₁ W₂).WeighingDesign (k₁ + k₂) where
  entry_mem i j := by
    rcases i with i | i
    · simpa using hW₁.entry_mem i j
    · simpa using hW₂.entry_mem i j
  col_weight j := by
    have h1 := hW₁.col_weight j
    have h2 := hW₂.col_weight j
    rw [Finset.card_filter] at h1 h2
    rw [Finset.card_filter, Fintype.sum_sum_type]
    simp only [fromRows_apply_inl, fromRows_apply_inr]
    exact congrArg₂ (· + ·) h1 h2
  row_zeros_le i := by
    rw [Fintype.card_sum]
    rcases i with i | i
    · have hle := hW₁.row_zeros_le i
      have heq : (Finset.univ.filter fun j ↦ Matrix.fromRows W₁ W₂ (Sum.inl i) j = 0) =
          Finset.univ.filter fun j ↦ W₁ i j = 0 := rfl
      rw [heq]
      omega
    · have hle := hW₂.row_zeros_le i
      have heq : (Finset.univ.filter fun j ↦ Matrix.fromRows W₁ W₂ (Sum.inr i) j = 0) =
          Finset.univ.filter fun j ↦ W₂ i j = 0 := rfl
      rw [heq]
      omega
  transpose_mul := by
    rw [transpose_fromRows, fromCols_mul_fromRows, hW₁.transpose_mul, hW₂.transpose_mul,
      ← add_smul, Nat.cast_add]

/-- Vertical concatenation of two weighing designs with a nonempty column index type yields a
weighing design of weight `k₁ + k₂`. -/
theorem WeighingDesign.fromRows_nonempty {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] [Nonempty n]
    {W₁ : Matrix m₁ n R} {W₂ : Matrix m₂ n R} {k₁ k₂ : ℕ}
    (hW₁ : W₁.WeighingDesign k₁) (hW₂ : W₂.WeighingDesign k₂) :
    (Matrix.fromRows W₁ W₂).WeighingDesign (k₁ + k₂) :=
  hW₁.fromRows hW₂ hW₁.weight_le_card hW₂.weight_le_card

end WeighingDesign

/-! ### Square Specialization over Characteristic-Zero Fields -/

section SquareSpecialization

/-- Over a field of characteristic zero, every square weighing design is a classical weighing
matrix of the same weight. -/
theorem WeighingDesign.toIsWeighingMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [Field R] [CharZero R] [DecidableEq R] {W : Matrix n n R} {k : ℕ}
    (hW : W.WeighingDesign k) :
    W.IsWeighingMatrix k := by
  have hmul : W * Wᵀ = (k : R) • (1 : Matrix n n R) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hzero : W = 0 := by
        ext i j
        by_contra hij
        have hmem : i ∈ Finset.univ.filter fun i' ↦ W i' j ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
        have hcard := hW.col_weight j
        rw [Finset.card_eq_zero.mp hcard] at hmem
        exact Finset.notMem_empty i hmem
      simp [hzero]
    · have hk_ne : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hleft : ((k : R)⁻¹ • Wᵀ) * W = 1 := by
        rw [Matrix.smul_mul, hW.transpose_mul, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
      have hright : W * ((k : R)⁻¹ • Wᵀ) = 1 := mul_eq_one_comm.mp hleft
      calc
        W * Wᵀ = (k : R) • (W * ((k : R)⁻¹ • Wᵀ)) := by
          rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
        _ = (k : R) • (1 : Matrix n n R) := by rw [hright]
  exact ⟨hW.entry_mem, hmul⟩

/-- Reindexing a rectangular weighing design along an equivalence `m ≃ n` over a field of
characteristic zero produces a square weighing matrix. -/
theorem WeighingDesign.toIsWeighingMatrix_of_equiv {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field R] [CharZero R] [DecidableEq R]
    {W : Matrix m n R} {k : ℕ} (e : m ≃ n) (hW : W.WeighingDesign k) :
    (W.reindex e (Equiv.refl n)).IsWeighingMatrix k :=
  (hW.reindex e (Equiv.refl n)).toIsWeighingMatrix

/-- Reindexing a rectangular weighing design with `Fintype.card m = Fintype.card n` over a
field of characteristic zero produces a square weighing matrix. -/
theorem WeighingDesign.toIsWeighingMatrix_of_card_eq {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field R] [CharZero R] [DecidableEq R]
    {W : Matrix m n R} {k : ℕ} (hmn : Fintype.card m = Fintype.card n)
    (hW : W.WeighingDesign k) :
    (W.reindex (Fintype.equivOfCardEq hmn) (Equiv.refl n)).IsWeighingMatrix k :=
  hW.toIsWeighingMatrix_of_equiv (Fintype.equivOfCardEq hmn)

end SquareSpecialization

/-! ### Foldover Designs -/

section Foldover

/-- The **foldover** of a matrix `W`, formed by vertically stacking `W` and `-W`. -/
def foldover {m n R : Type*} [Neg R] (W : Matrix m n R) : Matrix (m ⊕ m) n R :=
  Matrix.fromRows W (-W)

/-- Top-block entry evaluation for `Matrix.foldover`. -/
@[simp]
theorem foldover_inl {m n R : Type*} [Neg R] (W : Matrix m n R) (i : m) (j : n) :
    foldover W (Sum.inl i) j = W i j :=
  rfl

/-- Bottom-block entry evaluation for `Matrix.foldover`. -/
@[simp]
theorem foldover_inr {m n R : Type*} [Neg R] (W : Matrix m n R) (i : m) (j : n) :
    foldover W (Sum.inr i) j = -W i j :=
  rfl

/-- If all entries of `W` lie in `{-1, 0, 1}`, then all entries of `foldover W` also lie in
`{-1, 0, 1}`. -/
theorem foldover_entry_mem {m n R : Type*} [Ring R] {W : Matrix m n R}
    (hW : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) (r : m ⊕ m) (j : n) :
    foldover W r j = -1 ∨ foldover W r j = 0 ∨ foldover W r j = 1 := by
  rcases r with i | i
  · exact hW i j
  · exact neg_entry_mem (hW i j)

/-- Every column of `foldover W` sums to zero. -/
theorem foldover_sum_col_eq_zero {m n R : Type*} [Fintype m] [AddCommGroup R]
    (W : Matrix m n R) (j : n) :
    ∑ r : m ⊕ m, foldover W r j = 0 := by
  simp [Fintype.sum_sum_type, Finset.sum_neg_distrib]

/-- For a weighing design `W` of weight `k`, `foldover W` has orthogonal columns of squared
norm `2 * k`. -/
theorem foldover_transpose_mul {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] [DecidableEq R] {W : Matrix m n R} {k : ℕ}
    (hW : W.WeighingDesign k) :
    (foldover W)ᵀ * foldover W = ((2 * k : ℕ) : R) • (1 : Matrix n n R) := by
  rw [foldover, transpose_fromRows, fromCols_mul_fromRows, transpose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, hW.transpose_mul, ← add_smul, ← Nat.cast_add, two_mul]

/-- Every column of `foldover W` is orthogonal to the entrywise product of any two columns of
`foldover W`. -/
theorem foldover_dotProduct_interaction_eq_zero {m n R : Type*} [Fintype m] [CommRing R]
    (W : Matrix m n R) (h i j : n) :
    (fun r ↦ foldover W r h) ⬝ᵥ (fun r ↦ foldover W r i * foldover W r j) = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, foldover_inl, foldover_inr, neg_mul, mul_neg,
    neg_neg, Finset.sum_neg_distrib, add_neg_cancel]

/-- Every column of `foldover W` is orthogonal to the entrywise square of any column of
`foldover W`. -/
theorem foldover_dotProduct_sq_eq_zero {m n R : Type*} [Fintype m] [CommRing R]
    (W : Matrix m n R) (h i : n) :
    (fun r ↦ foldover W r h) ⬝ᵥ (fun r ↦ foldover W r i ^ 2) = 0 := by
  simpa [sq] using foldover_dotProduct_interaction_eq_zero W h i i

/-- The foldover of a weighing design `W` of weight `k` (with `k ≤ Fintype.card m`) is a
weighing design of weight `2 * k`. -/
theorem WeighingDesign.foldover {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] [DecidableEq R] {W : Matrix m n R} {k : ℕ}
    (hW : W.WeighingDesign k) (hk : k ≤ Fintype.card m) :
    (Matrix.foldover W).WeighingDesign (2 * k) := by
  rw [two_mul]
  exact hW.fromRows hW.neg hk hk

/-- The foldover of a weighing design `W` of weight `k` with nonempty column index type is a
weighing design of weight `2 * k`. -/
theorem WeighingDesign.foldover_nonempty {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] [DecidableEq R] [Nonempty n] {W : Matrix m n R} {k : ℕ}
    (hW : W.WeighingDesign k) :
    (Matrix.foldover W).WeighingDesign (2 * k) :=
  hW.foldover hW.weight_le_card

end Foldover

/-! ### Concrete Weighing Matrix Witnesses -/

section Witnesses

/-- Integer entry function for the `4 × 4` weighing matrix `weighing442`. -/
def weighing442Entry (i j : Fin 4) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => -1
  | 2, 2 => 1 | 2, 3 => 1
  | 3, 2 => 1 | 3, 3 => -1
  | _, _ => 0

private def weighing442Int : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of weighing442Entry

/-- Integer entry function for the `6 × 6` Paley conference matrix `conference6`. -/
def conference6Entry (i j : Fin 6) : ℤ :=
  match i.1, j.1 with
  | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1
  | 1, 0 => 1 | 1, 2 => 1 | 1, 3 => -1 | 1, 4 => -1 | 1, 5 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1 | 2, 4 => -1 | 2, 5 => -1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | 3, 4 => 1 | 3, 5 => -1
  | 4, 0 => 1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => 1 | 4, 5 => 1
  | 5, 0 => 1 | 5, 1 => 1 | 5, 2 => -1 | 5, 3 => -1 | 5, 4 => 1
  | _, _ => 0

private def conference6Int : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of conference6Entry

private lemma isWeighingMatrix_of_int_eq {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (W₀ : Matrix n n ℤ) {k : ℕ}
    (hentry : ∀ i j, W₀ i j = -1 ∨ W₀ i j = 0 ∨ W₀ i j = 1)
    (hmul : ∀ i j, (W₀ * W₀ᵀ) i j = ((k : ℤ) • (1 : Matrix n n ℤ)) i j)
    (hEq : ∀ i j, W i j = (W₀ i j : ℝ)) :
    W.IsWeighingMatrix k := by
  have hW₀ : W₀.IsWeighingMatrix k := ⟨hentry, ext hmul⟩
  have hW : W = W₀.map Int.cast := ext hEq
  rw [hW]
  exact hW₀.map_intCast

/-- Explicit `4 × 4` weighing matrix of weight `2` over `ℝ`. -/
def weighing442 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (weighing442Entry i j : ℝ)

/-- Entrywise evaluation of `weighing442`. -/
@[simp, grind =]
theorem weighing442_apply (i j : Fin 4) :
    weighing442 i j = (weighing442Entry i j : ℝ) :=
  rfl

/-- `weighing442` is a `W(4, 2)` weighing matrix over `ℝ`. -/
theorem isWeighingMatrix_weighing442 : weighing442.IsWeighingMatrix 2 :=
  isWeighingMatrix_of_int_eq weighing442Int
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    fun _ _ ↦ rfl

/-- Explicit `6 × 6` symmetric Paley conference matrix of odd weight `5` over `ℝ`. -/
def conference6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ (conference6Entry i j : ℝ)

/-- Entrywise evaluation of `conference6`. -/
@[simp, grind =]
theorem conference6_apply (i j : Fin 6) :
    conference6 i j = (conference6Entry i j : ℝ) :=
  rfl

/-- `conference6` is a `W(6, 5)` weighing matrix of odd weight `5` over `ℝ`. -/
theorem isWeighingMatrix_conference6 : conference6.IsWeighingMatrix 5 :=
  isWeighingMatrix_of_int_eq conference6Int
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    fun _ _ ↦ rfl

end Witnesses

end Matrix
