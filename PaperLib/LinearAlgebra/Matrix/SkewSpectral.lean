module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Orthogonal Block-Diagonalization of Real Skew-Symmetric Matrices

Reusable infrastructure for `1 × 1` and `2 × 2` block-diagonal normal forms
(`Matrix.Block12`, `Matrix.IsBlock12Form`) and the real skew-symmetric spectral theorem under
standard Lean axioms:

* **Block lists and block-diagonal assembly** (`Matrix.Block12`): inductive type of `1 × 1`
  (`Block12.one`) and `2 × 2` (`Block12.two`) blocks over an arbitrary type `R`, with `size`,
  `totalSize`, `map`, `transpose`, single-block matrix realization `toBlockMatrix`, list assembly
  `toMatrix`, and a complete `@[simp, grind =]` / `_def` API (`toMatrix_nil`, `toMatrix_cons`,
  `toMatrix_append`, `toMatrix_map`, `toMatrix_transpose`, `toMatrix_one`, `toMatrix_diagonal`).
* **Predicated `Block12` normal forms** (`Matrix.IsBlock12Form`): predicate asserting that a
  square `n × n` matrix over `[Zero R]` is assembled from a list of `Block12 R` blocks each
  satisfying `P : Block12 R → Prop`, together with closure under zero dimension
  (`isBlock12Form_zero_dim`), singletons (`isBlock12Form_singleton`), block diagonal sums
  (`isBlock12Form_fromBlocks`, `isBlock12Form_cons`), entrywise maps (`isBlock12Form_map`),
  transposition (`isBlock12Form_transpose`), diagonal matrices (`isBlock12Form_diagonal`), and
  identity/zero matrices (`isBlock12Form_one`, `isBlock12Form_zero`).
* **Canonical skew-symmetric normal form** (`Matrix.IsSkewSymmBlock`,
  `Matrix.exists_orthogonal_mul_skewBlock_mul_transpose`): every real skew-symmetric matrix
  `A : Matrix (Fin n) (Fin n) ℝ` (`Aᵀ = -A`) is orthogonally conjugate via some
  `Q : Matrix.orthogonalGroup (Fin n) ℝ` to a matrix `S` in `IsBlock12Form IsSkewSymmBlock` form,
  whose blocks are either `1 × 1` zero blocks `Block12.one 0` or `2 × 2` skew-symmetric blocks
  `Block12.two 0 (-σ) σ 0` with `0 < σ`.
* **Concrete `Fin 2` and `Fin 3` witnesses**: non-vacuity and sharpness witnesses
  `Matrix.exists_fin_two_skewSymm_normalForm`, `Matrix.exists_fin_three_skewSymm_with_zero_block`,
  and `Matrix.not_isSkewSymmBlock_two_neg_pos`.

## Main declarations

* `Matrix.Block12`, `Matrix.Block12.size`, `Matrix.Block12.totalSize`, `Matrix.Block12.map`,
  `Matrix.Block12.transpose`, `Matrix.Block12.toBlockMatrix`, `Matrix.Block12.toMatrix`.
* `Matrix.IsBlock12Form`, `Matrix.isBlock12Form_def`, `Matrix.isBlock12Form_iff`,
  `Matrix.isBlock12Form_zero_dim`, `Matrix.isBlock12Form_singleton`,
  `Matrix.isBlock12Form_fromBlocks`, `Matrix.isBlock12Form_cons`, `Matrix.isBlock12Form_map`,
  `Matrix.isBlock12Form_transpose`, `Matrix.isBlock12Form_diagonal`, `Matrix.isBlock12Form_one`,
  `Matrix.isBlock12Form_zero`.
* `Matrix.IsSkewSymmBlock`, `Matrix.isSkewSymmBlock_def`, `Matrix.isSkewSymmBlock_iff`,
  `Matrix.exists_orthogonal_mul_skewBlock_mul_transpose`.
* `Matrix.exists_fin_two_skewSymm_normalForm`, `Matrix.exists_fin_three_skewSymm_with_zero_block`,
  `Matrix.not_isSkewSymmBlock_two_neg_pos`.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. `1 × 1` and `2 × 2` Block Lists and Block-Diagonal Matrix Assembly -/

/-- A single diagonal block of size `1 × 1` or `2 × 2` with entries in `R`. -/
inductive Block12 (R : Type*) : Type _
  | one (a : R) : Block12 R
  | two (a b c d : R) : Block12 R
  deriving DecidableEq, Repr

namespace Block12

section Operations

/-- Dimension (`1` or `2`) of a single `Block12` block. -/
@[expose]
def size {R : Type*} : Block12 R → ℕ
  | .one _ => 1
  | .two _ _ _ _ => 2

/-- Definitional equation for `Block12.size`. -/
theorem size_def {R : Type*} (b : Block12 R) :
    b.size = match b with | .one _ => 1 | .two _ _ _ _ => 2 := by
  cases b <;> rfl

@[simp, grind =]
theorem size_one {R : Type*} (a : R) : (one a).size = 1 := rfl

@[simp, grind =]
theorem size_two {R : Type*} (a b c d : R) : (two a b c d).size = 2 := rfl

/-- Every `Block12` block has strictly positive size. -/
theorem size_pos {R : Type*} (b : Block12 R) : 0 < b.size := by
  cases b <;> simp

/-- Every `Block12` block has size at least `1`. -/
theorem one_le_size {R : Type*} (b : Block12 R) : 1 ≤ b.size :=
  b.size_pos

/-- Total matrix dimension of a list of `1 × 1` and `2 × 2` blocks. -/
@[expose]
def totalSize {R : Type*} : List (Block12 R) → ℕ
  | [] => 0
  | b :: bs => b.size + totalSize bs

/-- Definitional recursion for `Block12.totalSize`. -/
theorem totalSize_def {R : Type*} (bs : List (Block12 R)) :
    totalSize bs = match bs with | [] => 0 | b :: rest => b.size + totalSize rest := by
  cases bs <;> rfl

@[simp, grind =]
theorem totalSize_nil {R : Type*} : totalSize ([] : List (Block12 R)) = 0 := rfl

@[simp, grind =]
theorem totalSize_cons {R : Type*} (b : Block12 R) (bs : List (Block12 R)) :
    totalSize (b :: bs) = b.size + totalSize bs := rfl

@[simp, grind =]
theorem totalSize_append {R : Type*} (bs₁ bs₂ : List (Block12 R)) :
    totalSize (bs₁ ++ bs₂) = totalSize bs₁ + totalSize bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons b bs ih => simp [ih, Nat.add_assoc]

/-- Expression for `Block12.totalSize` as the sum of mapped block sizes. -/
theorem totalSize_eq_sum_map {R : Type*} (bs : List (Block12 R)) :
    totalSize bs = (bs.map size).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Apply a function `f : R → S` entrywise to a `Block12 R`. -/
@[expose]
def map {R S : Type*} (f : R → S) : Block12 R → Block12 S
  | .one a => .one (f a)
  | .two a b c d => .two (f a) (f b) (f c) (f d)

/-- Definitional equation for `Block12.map`. -/
theorem map_def {R S : Type*} (f : R → S) (b : Block12 R) :
    b.map f = match b with
      | .one a => .one (f a)
      | .two a b c d => .two (f a) (f b) (f c) (f d) := by
  cases b <;> rfl

@[simp, grind =]
theorem map_one {R S : Type*} (f : R → S) (a : R) :
    (one a).map f = one (f a) := rfl

@[simp, grind =]
theorem map_two {R S : Type*} (f : R → S) (a b c d : R) :
    (two a b c d).map f = two (f a) (f b) (f c) (f d) := rfl

@[simp, grind =]
theorem map_id {R : Type*} (b : Block12 R) : b.map id = b := by
  cases b <;> rfl

@[simp, grind =]
theorem map_map {R S T : Type*} (g : S → T) (f : R → S) (b : Block12 R) :
    (b.map f).map g = b.map (g ∘ f) := by
  cases b <;> rfl

@[simp, grind =]
theorem size_map {R S : Type*} (f : R → S) (b : Block12 R) :
    (b.map f).size = b.size := by
  cases b <;> rfl

@[simp, grind =]
theorem totalSize_map {R S : Type*} (f : R → S) (bs : List (Block12 R)) :
    totalSize (bs.map (map f)) = totalSize bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Transpose a single `Block12 R` block. -/
@[expose]
def transpose {R : Type*} : Block12 R → Block12 R
  | .one a => .one a
  | .two a b c d => .two a c b d

/-- Definitional equation for `Block12.transpose`. -/
theorem transpose_def {R : Type*} (b : Block12 R) :
    b.transpose = match b with
      | .one a => .one a
      | .two a b c d => .two a c b d := by
  cases b <;> rfl

@[simp, grind =]
theorem transpose_one {R : Type*} (a : R) : (one a).transpose = one a := rfl

@[simp, grind =]
theorem transpose_two {R : Type*} (a b c d : R) :
    (two a b c d).transpose = two a c b d := rfl

@[simp, grind =]
theorem transpose_transpose {R : Type*} (b : Block12 R) : b.transpose.transpose = b := by
  cases b <;> rfl

@[simp, grind =]
theorem transpose_map {R S : Type*} (f : R → S) (b : Block12 R) :
    (b.map f).transpose = b.transpose.map f := by
  cases b <;> rfl

@[simp, grind =]
theorem size_transpose {R : Type*} (b : Block12 R) : b.transpose.size = b.size := by
  cases b <;> rfl

@[simp, grind =]
theorem totalSize_transpose {R : Type*} (bs : List (Block12 R)) :
    totalSize (bs.map transpose) = totalSize bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

@[simp, grind =]
theorem totalSize_replicate_one {R : Type*} (n : ℕ) (a : R) :
    totalSize (List.replicate n (one a)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, totalSize_cons, size_one, ih, Nat.add_comm]

theorem totalSize_ofFn_one {R : Type*} {n : ℕ} (d : Fin n → R) :
    totalSize (List.ofFn fun i => one (d i)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, totalSize_cons, size_one, ih, Nat.add_comm]

/-- Square `b.size × b.size` matrix represented by a single `Block12 R`. -/
@[expose]
def toBlockMatrix {R : Type*} : (b : Block12 R) → Matrix (Fin b.size) (Fin b.size) R
  | .one a => Matrix.of fun _ _ => a
  | .two a b c d => Matrix.of ![![a, b], ![c, d]]

/-- Definitional equation for `Block12.toBlockMatrix`. -/
theorem toBlockMatrix_def {R : Type*} (b : Block12 R) :
    b.toBlockMatrix = match b with
      | .one a => Matrix.of fun _ _ => a
      | .two a b c d => Matrix.of ![![a, b], ![c, d]] := by
  cases b <;> rfl

@[simp, grind =]
theorem toBlockMatrix_one {R : Type*} (a : R) :
    (one a).toBlockMatrix = Matrix.of fun _ _ => a := rfl

@[simp, grind =]
theorem toBlockMatrix_two {R : Type*} (a b c d : R) :
    (two a b c d).toBlockMatrix = Matrix.of ![![a, b], ![c, d]] := rfl

/-- Entrywise map on `Block12` commutes with `toBlockMatrix` up to `finCongr`. -/
@[simp, grind =]
theorem toBlockMatrix_map {R S : Type*} (f : R → S) (b : Block12 R) :
    (b.map f).toBlockMatrix =
      (b.toBlockMatrix.map f).reindex
        (finCongr (size_map f b).symm) (finCongr (size_map f b).symm) := by
  cases b with
  | one a => ext i j; fin_cases i; fin_cases j; rfl
  | two a b c d => ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Transposition on `Block12` commutes with `toBlockMatrix` up to `finCongr`. -/
@[simp, grind =]
theorem toBlockMatrix_transpose {R : Type*} (b : Block12 R) :
    b.transpose.toBlockMatrix =
      b.toBlockMatrixᵀ.reindex
        (finCongr (size_transpose b).symm) (finCongr (size_transpose b).symm) := by
  cases b with
  | one a => ext i j; fin_cases i; fin_cases j; rfl
  | two a b c d => ext i j; fin_cases i <;> fin_cases j <;> rfl

end Operations

section ToMatrix

private lemma fromBlocks_zero_right_reindex {R : Type*} [Zero R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    (fromBlocks A (0 : Matrix (Fin m) (Fin 0) R)
        (0 : Matrix (Fin 0) (Fin m) R) (0 : Matrix (Fin 0) (Fin 0) R)).reindex
        finSumFinEquiv finSumFinEquiv = A := by
  ext i j
  change fromBlocks A (0 : Matrix (Fin m) (Fin 0) R)
      (0 : Matrix (Fin 0) (Fin m) R) (0 : Matrix (Fin 0) (Fin 0) R)
      (finSumFinEquiv.symm (Fin.castAdd 0 i)) (finSumFinEquiv.symm (Fin.castAdd 0 j)) = A i j
  rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]
  rfl

private lemma fromBlocks_zero_left_reindex {R : Type*} [Zero R] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) :
    ((fromBlocks (0 : Matrix (Fin 0) (Fin 0) R) 0 0 B).reindex
        finSumFinEquiv finSumFinEquiv).reindex
        (finCongr (Nat.zero_add m)) (finCongr (Nat.zero_add m)) = B := by
  ext i j
  change fromBlocks (0 : Matrix (Fin 0) (Fin 0) R) 0 0 B
      (finSumFinEquiv.symm ((finCongr (Nat.zero_add m)).symm i))
      (finSumFinEquiv.symm ((finCongr (Nat.zero_add m)).symm j)) = B i j
  have hi : (finCongr (Nat.zero_add m)).symm i = Fin.natAdd 0 i :=
    Fin.ext (Nat.zero_add i.1).symm
  have hj : (finCongr (Nat.zero_add m)).symm j = Fin.natAdd 0 j :=
    Fin.ext (Nat.zero_add j.1).symm
  rw [hi, hj, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

private lemma finSumFinEquiv_symm_assoc_left {a b c : ℕ} (i : Fin a) :
    finSumFinEquiv.symm
        ((finCongr (Nat.add_assoc a b c)).symm (finSumFinEquiv (Sum.inl i))) =
      Sum.inl (finSumFinEquiv (Sum.inl i)) := by
  apply finSumFinEquiv.injective
  ext
  simp

private lemma finSumFinEquiv_symm_assoc_mid {a b c : ℕ} (j : Fin b) :
    finSumFinEquiv.symm
        ((finCongr (Nat.add_assoc a b c)).symm
          (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl j))))) =
      Sum.inl (finSumFinEquiv (Sum.inr j)) := by
  apply finSumFinEquiv.injective
  ext
  simp

private lemma finSumFinEquiv_symm_assoc_right {a b c : ℕ} (k : Fin c) :
    finSumFinEquiv.symm
        ((finCongr (Nat.add_assoc a b c)).symm
          (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr k))))) =
      Sum.inr k := by
  apply finSumFinEquiv.injective
  ext
  simp [Nat.add_assoc]

private lemma fromBlocks_assoc_fin {R : Type*} [Zero R] {a b c : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (C : Matrix (Fin c) (Fin c) R) :
    (fromBlocks A 0 0
        ((fromBlocks B 0 0 C).reindex finSumFinEquiv finSumFinEquiv)).reindex
        finSumFinEquiv finSumFinEquiv =
      ((fromBlocks ((fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv)
          0 0 C).reindex finSumFinEquiv finSumFinEquiv).reindex
        (finCongr (Nat.add_assoc a b c)) (finCongr (Nat.add_assoc a b c)) := by
  ext r s
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective s
  change fromBlocks A 0 0 ((fromBlocks B 0 0 C).reindex finSumFinEquiv finSumFinEquiv)
      (finSumFinEquiv.symm (finSumFinEquiv x)) (finSumFinEquiv.symm (finSumFinEquiv y)) =
    fromBlocks ((fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv) 0 0 C
      (finSumFinEquiv.symm ((finCongr (Nat.add_assoc a b c)).symm (finSumFinEquiv x)))
      (finSumFinEquiv.symm ((finCongr (Nat.add_assoc a b c)).symm (finSumFinEquiv y)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with i | jk
  · rcases y with i' | jk'
    · rw [finSumFinEquiv_symm_assoc_left, finSumFinEquiv_symm_assoc_left]
      simp
    · obtain ⟨j' | k', rfl⟩ := finSumFinEquiv.surjective jk'
      · rw [finSumFinEquiv_symm_assoc_left, finSumFinEquiv_symm_assoc_mid]
        simp
      · rw [finSumFinEquiv_symm_assoc_left, finSumFinEquiv_symm_assoc_right]
        simp
  · obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective jk
    · rcases y with i' | jk'
      · rw [finSumFinEquiv_symm_assoc_mid, finSumFinEquiv_symm_assoc_left]
        simp
      · obtain ⟨j' | k', rfl⟩ := finSumFinEquiv.surjective jk'
        · rw [finSumFinEquiv_symm_assoc_mid, finSumFinEquiv_symm_assoc_mid]
          simp
        · rw [finSumFinEquiv_symm_assoc_mid, finSumFinEquiv_symm_assoc_right]
          simp
    · rcases y with i' | jk'
      · rw [finSumFinEquiv_symm_assoc_right, finSumFinEquiv_symm_assoc_left]
        simp
      · obtain ⟨j' | k', rfl⟩ := finSumFinEquiv.surjective jk'
        · rw [finSumFinEquiv_symm_assoc_right, finSumFinEquiv_symm_assoc_mid]
          simp
        · rw [finSumFinEquiv_symm_assoc_right, finSumFinEquiv_symm_assoc_right]
          simp

private lemma reindex_fromBlocks_finCongr {R : Type*} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (h₁ : m₁ = n₁) (h₂ : m₂ = n₂)
    (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    ((fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv).reindex
        (finCongr (congrArg₂ (· + ·) h₁ h₂)) (finCongr (congrArg₂ (· + ·) h₁ h₂)) =
      (fromBlocks (A.reindex (finCongr h₁) (finCongr h₁)) 0 0
        (B.reindex (finCongr h₂) (finCongr h₂))).reindex finSumFinEquiv finSumFinEquiv := by
  subst h₁; subst h₂; rfl

private lemma reindex_finCongr_trans {R : Type*} {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (M : Matrix (Fin a) (Fin a) R) :
    (M.reindex (finCongr h₁) (finCongr h₁)).reindex (finCongr h₂) (finCongr h₂) =
      M.reindex (finCongr (h₁.trans h₂)) (finCongr (h₁.trans h₂)) := by
  subst h₁; subst h₂; rfl

/-- Assemble a list of `Block12 R` blocks into a block-diagonal square matrix of dimension
`totalSize bs × totalSize bs`. -/
@[expose]
def toMatrix {R : Type*} [Zero R] : (bs : List (Block12 R)) →
    Matrix (Fin (totalSize bs)) (Fin (totalSize bs)) R
  | [] => 0
  | b :: bs => (fromBlocks b.toBlockMatrix 0 0 (toMatrix bs)).reindex
      finSumFinEquiv finSumFinEquiv

/-- Definitional recursion for `Block12.toMatrix`. -/
theorem toMatrix_def {R : Type*} [Zero R] (bs : List (Block12 R)) :
    toMatrix bs = match bs with
      | [] => 0
      | b :: rest => (fromBlocks b.toBlockMatrix 0 0 (toMatrix rest)).reindex
          finSumFinEquiv finSumFinEquiv := by
  cases bs <;> rfl

@[simp, grind =]
theorem toMatrix_nil {R : Type*} [Zero R] :
    toMatrix ([] : List (Block12 R)) = 0 := rfl

@[simp, grind =]
theorem toMatrix_cons {R : Type*} [Zero R] (b : Block12 R) (bs : List (Block12 R)) :
    toMatrix (b :: bs) =
      (fromBlocks b.toBlockMatrix 0 0 (toMatrix bs)).reindex
        finSumFinEquiv finSumFinEquiv := rfl

/-- Singleton block list `[b]` assembles to `b.toBlockMatrix`. -/
theorem toMatrix_singleton {R : Type*} [Zero R] (b : Block12 R) :
    toMatrix [b] = b.toBlockMatrix := by
  change (fromBlocks b.toBlockMatrix 0 0 (0 : Matrix (Fin 0) (Fin 0) R)).reindex
    finSumFinEquiv finSumFinEquiv = b.toBlockMatrix
  exact fromBlocks_zero_right_reindex b.toBlockMatrix

/-- Block-diagonal assembly of a concatenated block list `bs₁ ++ bs₂`. -/
@[simp, grind =]
theorem toMatrix_append {R : Type*} [Zero R] (bs₁ bs₂ : List (Block12 R)) :
    toMatrix (bs₁ ++ bs₂) =
      ((fromBlocks (toMatrix bs₁) 0 0 (toMatrix bs₂)).reindex
          finSumFinEquiv finSumFinEquiv).reindex
        (finCongr (totalSize_append bs₁ bs₂).symm)
        (finCongr (totalSize_append bs₁ bs₂).symm) := by
  induction bs₁ with
  | nil =>
    change toMatrix bs₂ =
      ((fromBlocks (0 : Matrix (Fin 0) (Fin 0) R) 0 0 (toMatrix bs₂)).reindex
          finSumFinEquiv finSumFinEquiv).reindex
        (finCongr (Nat.zero_add (totalSize bs₂)))
        (finCongr (Nat.zero_add (totalSize bs₂)))
    exact (fromBlocks_zero_left_reindex (toMatrix bs₂)).symm
  | cons b bs ih =>
    have h0 := congrArg
      (fun M => (fromBlocks b.toBlockMatrix 0 0 M).reindex finSumFinEquiv finSumFinEquiv) ih
    have h1 := reindex_fromBlocks_finCongr (rfl : b.size = b.size)
      (totalSize_append bs bs₂).symm b.toBlockMatrix
      ((fromBlocks (toMatrix bs) 0 0 (toMatrix bs₂)).reindex finSumFinEquiv finSumFinEquiv)
    simp only [finCongr_refl, reindex_refl_refl] at h1
    have h2 := congrArg
      (fun M => M.reindex
        (finCongr (congrArg₂ (· + ·) (rfl : b.size = b.size) (totalSize_append bs bs₂).symm))
        (finCongr (congrArg₂ (· + ·) (rfl : b.size = b.size) (totalSize_append bs bs₂).symm)))
      (fromBlocks_assoc_fin b.toBlockMatrix (toMatrix bs) (toMatrix bs₂))
    have h3 := reindex_finCongr_trans
      (Nat.add_assoc b.size (totalSize bs) (totalSize bs₂))
      (congrArg₂ (· + ·) (rfl : b.size = b.size) (totalSize_append bs bs₂).symm)
      ((fromBlocks ((fromBlocks b.toBlockMatrix 0 0 (toMatrix bs)).reindex
        finSumFinEquiv finSumFinEquiv) 0 0 (toMatrix bs₂)).reindex
        finSumFinEquiv finSumFinEquiv)
    exact h0.trans (h1.symm.trans (h2.trans h3))

/-- Block-diagonal assembly of two block lists reindexed to `totalSize (bs₁ ++ bs₂)`. -/
theorem fromBlocks_toMatrix {R : Type*} [Zero R] (bs₁ bs₂ : List (Block12 R)) :
    (fromBlocks (toMatrix bs₁) 0 0 (toMatrix bs₂)).reindex
        finSumFinEquiv finSumFinEquiv =
      (toMatrix (bs₁ ++ bs₂)).reindex
        (finCongr (totalSize_append bs₁ bs₂))
        (finCongr (totalSize_append bs₁ bs₂)) := by
  rw [toMatrix_append]
  ext i j
  simp

private lemma reindex_cons_map_eq {R S : Type*} [Zero R] [Zero S]
    {m n : ℕ} (hb : m = n) {k l : ℕ} (hk : k = l)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) S) (f : R → S)
    (hAB : (A.map f).reindex (finCongr hb) (finCongr hb) = B)
    (M : Matrix (Fin k) (Fin k) R) (N : Matrix (Fin l) (Fin l) S)
    (hMN : (M.map f).reindex (finCongr hk) (finCongr hk) = N) (hf0 : f 0 = 0) :
    (((fromBlocks A 0 0 M).reindex finSumFinEquiv finSumFinEquiv).map f).reindex
        (finCongr (congrArg₂ (· + ·) hb hk)) (finCongr (congrArg₂ (· + ·) hb hk)) =
      (fromBlocks B 0 0 N).reindex finSumFinEquiv finSumFinEquiv := by
  subst hb; subst hk
  simp only [finCongr_refl, reindex_refl_refl] at hAB hMN ⊢
  ext i j
  obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective j
  · simpa using congrFun (congrFun hAB x) y
  · simp [hf0]
  · simp [hf0]
  · simpa using congrFun (congrFun hMN x) y

/-- Entrywise map with `f 0 = 0` commutes with `Block12.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_map {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (bs : List (Block12 R)) :
    toMatrix (bs.map (Block12.map f)) =
      ((toMatrix bs).map f).reindex
        (finCongr (totalSize_map f bs).symm) (finCongr (totalSize_map f bs).symm) := by
  induction bs with
  | nil => ext i; exact Fin.elim0 i
  | cons b bs ih =>
    have hstep := reindex_cons_map_eq (size_map f b).symm (totalSize_map f bs).symm
      b.toBlockMatrix (b.map f).toBlockMatrix f (toBlockMatrix_map f b).symm
      (toMatrix bs) (toMatrix (bs.map (Block12.map f))) ih.symm hf
    change toMatrix (b.map f :: bs.map (Block12.map f)) = _
    rw [toMatrix_cons, ← hstep, ← toMatrix_cons]
    rfl

/-- Reindexed form of `toMatrix_map`. -/
theorem map_toMatrix {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (bs : List (Block12 R)) :
    (toMatrix bs).map f =
      (toMatrix (bs.map (Block12.map f))).reindex
        (finCongr (totalSize_map f bs)) (finCongr (totalSize_map f bs)) := by
  rw [toMatrix_map f hf bs]
  ext i j
  simp

private lemma reindex_cons_transpose_eq {R : Type*} [Zero R]
    {m n : ℕ} (hb : m = n) {k l : ℕ} (hk : k = l)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (hAB : Aᵀ.reindex (finCongr hb) (finCongr hb) = B)
    (M : Matrix (Fin k) (Fin k) R) (N : Matrix (Fin l) (Fin l) R)
    (hMN : Mᵀ.reindex (finCongr hk) (finCongr hk) = N) :
    (((fromBlocks A 0 0 M).reindex finSumFinEquiv finSumFinEquiv)ᵀ).reindex
        (finCongr (congrArg₂ (· + ·) hb hk)) (finCongr (congrArg₂ (· + ·) hb hk)) =
      (fromBlocks B 0 0 N).reindex finSumFinEquiv finSumFinEquiv := by
  subst hb; subst hk
  simp only [finCongr_refl, reindex_refl_refl] at hAB hMN ⊢
  ext i j
  obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective j
  · simpa using congrFun (congrFun hAB x) y
  · simp
  · simp
  · simpa using congrFun (congrFun hMN x) y

/-- Transposition commutes with `Block12.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_transpose {R : Type*} [Zero R] (bs : List (Block12 R)) :
    toMatrix (bs.map Block12.transpose) =
      (toMatrix bs)ᵀ.reindex
        (finCongr (totalSize_transpose bs).symm) (finCongr (totalSize_transpose bs).symm) := by
  induction bs with
  | nil => ext i; exact Fin.elim0 i
  | cons b bs ih =>
    have hstep := reindex_cons_transpose_eq (size_transpose b).symm (totalSize_transpose bs).symm
      b.toBlockMatrix b.transpose.toBlockMatrix (toBlockMatrix_transpose b).symm
      (toMatrix bs) (toMatrix (bs.map Block12.transpose)) ih.symm
    change toMatrix (b.transpose :: bs.map Block12.transpose) = _
    rw [toMatrix_cons, ← hstep, ← toMatrix_cons]
    rfl

/-- Reindexed form of `toMatrix_transpose`. -/
theorem transpose_toMatrix {R : Type*} [Zero R] (bs : List (Block12 R)) :
    (toMatrix bs)ᵀ =
      (toMatrix (bs.map Block12.transpose)).reindex
        (finCongr (totalSize_transpose bs)) (finCongr (totalSize_transpose bs)) := by
  rw [toMatrix_transpose bs]
  ext i j
  simp

private lemma reindex_toMatrix_eq_of_list_eq {R : Type*} [Zero R] {n : ℕ}
    {bs₁ bs₂ : List (Block12 R)} (heq : bs₁ = bs₂)
    (h₁ : totalSize bs₁ = n) (h₂ : totalSize bs₂ = n) :
    (toMatrix bs₁).reindex (finCongr h₁) (finCongr h₁) =
      (toMatrix bs₂).reindex (finCongr h₂) (finCongr h₂) := by
  subst heq
  rfl

private lemma toMatrix_cons_one_eq_diagonal {R : Type*} [Zero R] {n : ℕ}
    (a : R) (d' : Fin n → R) (bs : List (Block12 R)) (hsz : totalSize bs = n)
    (h : totalSize (one a :: bs) = n + 1)
    (hbs : (toMatrix bs).reindex (finCongr hsz) (finCongr hsz) = Matrix.diagonal d') :
    (toMatrix (one a :: bs)).reindex (finCongr h) (finCongr h) =
      Matrix.diagonal (Fin.cases a d') := by
  subst hsz
  ext i j
  change fromBlocks (one a).toBlockMatrix 0 0 (toMatrix bs)
      (finSumFinEquiv.symm ((finCongr h).symm i))
      (finSumFinEquiv.symm ((finCongr h).symm j)) =
    Matrix.diagonal (Fin.cases a d') i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · have h0 : (finCongr h).symm (0 : Fin (totalSize bs + 1)) =
        Fin.castAdd (totalSize bs) ⟨0, size_pos (one a)⟩ := Fin.ext rfl
    rw [h0, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · have h0 : (finCongr h).symm (0 : Fin (totalSize bs + 1)) =
        Fin.castAdd (totalSize bs) ⟨0, size_pos (one a)⟩ := Fin.ext rfl
    have hj : (finCongr h).symm j'.succ = Fin.natAdd (one a).size j' :=
      Fin.ext (Nat.add_comm j'.1 1)
    rw [h0, hj, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    rfl
  · have hi : (finCongr h).symm i'.succ = Fin.natAdd (one a).size i' :=
      Fin.ext (Nat.add_comm i'.1 1)
    have h0 : (finCongr h).symm (0 : Fin (totalSize bs + 1)) =
        Fin.castAdd (totalSize bs) ⟨0, size_pos (one a)⟩ := Fin.ext rfl
    rw [hi, h0, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · have hi : (finCongr h).symm i'.succ = Fin.natAdd (one a).size i' :=
      Fin.ext (Nat.add_comm i'.1 1)
    have hj : (finCongr h).symm j'.succ = Fin.natAdd (one a).size j' :=
      Fin.ext (Nat.add_comm j'.1 1)
    have hrec := congrFun (congrFun hbs i') j'
    change toMatrix bs i' j' = Matrix.diagonal d' i' j' at hrec
    rw [hi, hj, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
    change toMatrix bs i' j' = Matrix.diagonal (Fin.cases a d') i'.succ j'.succ
    simp [Matrix.diagonal, hrec]

/-- Reindexed `toMatrix` of `1 × 1` diagonal blocks equals `Matrix.diagonal d`. -/
theorem reindex_toMatrix_diagonal {R : Type*} [Zero R] {n : ℕ} (d : Fin n → R) :
    (toMatrix (List.ofFn fun i => one (d i))).reindex
        (finCongr (totalSize_ofFn_one d)) (finCongr (totalSize_ofFn_one d)) =
      Matrix.diagonal d := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let d' : Fin n → R := fun i => d i.succ
    have hlist : (List.ofFn fun i : Fin (n + 1) => one (d i)) =
        one (d 0) :: List.ofFn fun i : Fin n => one (d' i) :=
      List.ofFn_succ
    have hsz' : totalSize (one (d 0) :: List.ofFn fun i : Fin n => one (d' i)) = n + 1 := by
      rw [totalSize_cons, size_one, totalSize_ofFn_one, Nat.add_comm]
    have hstep := toMatrix_cons_one_eq_diagonal (d 0) d'
      (List.ofFn fun i : Fin n => one (d' i)) (totalSize_ofFn_one d') hsz' (ih d')
    have hcases : Fin.cases (d 0) d' = d := by
      ext i
      refine Fin.cases rfl (fun i' => rfl) i
    rw [reindex_toMatrix_eq_of_list_eq hlist (totalSize_ofFn_one d) hsz', hstep, hcases]

/-- `Block12.toMatrix` of `List.ofFn (fun i => one (d i))` equals `Matrix.diagonal d` up to
`finCongr`. -/
theorem toMatrix_diagonal {R : Type*} [Zero R] {n : ℕ} (d : Fin n → R) :
    toMatrix (List.ofFn fun i => one (d i)) =
      (Matrix.diagonal d).reindex
        (finCongr (totalSize_ofFn_one d).symm) (finCongr (totalSize_ofFn_one d).symm) := by
  rw [← reindex_toMatrix_diagonal d]
  ext i j
  simp

/-- Reindexed `toMatrix` of `List.replicate n (one 1)` equals the `n × n` identity matrix. -/
theorem reindex_toMatrix_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    (toMatrix (List.replicate n (one (1 : R)))).reindex
        (finCongr (totalSize_replicate_one n (1 : R)))
        (finCongr (totalSize_replicate_one n (1 : R))) =
      (1 : Matrix (Fin n) (Fin n) R) := by
  have hrep : List.replicate n (one (1 : R)) = List.ofFn fun _ : Fin n => one (1 : R) :=
    (List.ofFn_const n (one (1 : R))).symm
  rw [reindex_toMatrix_eq_of_list_eq hrep (totalSize_replicate_one n 1)
    (totalSize_ofFn_one (fun _ : Fin n => (1 : R))),
    reindex_toMatrix_diagonal, Matrix.diagonal_one]

/-- `Block12.toMatrix` of `List.replicate n (one 1)` equals the `n × n` identity matrix up to
`finCongr`. -/
@[simp, grind =]
theorem toMatrix_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    toMatrix (List.replicate n (one (1 : R))) =
      (1 : Matrix (Fin n) (Fin n) R).reindex
        (finCongr (totalSize_replicate_one n (1 : R)).symm)
        (finCongr (totalSize_replicate_one n (1 : R)).symm) := by
  rw [← reindex_toMatrix_one n]
  ext i j
  simp

end ToMatrix

end Block12

/-! ### 2. Predicated `Block12` Normal Forms (`Matrix.IsBlock12Form`) -/

/-- A square `n × n` matrix `M` over `[Zero R]` is in **`Block12` normal form** with block
predicate `P : Block12 R → Prop` if `M` equals `Block12.toMatrix bs` (up to `finCongr`) for some
list `bs : List (Block12 R)` of total size `n` all of whose blocks satisfy `P`. -/
@[expose]
def IsBlock12Form {R : Type*} [Zero R] (P : Block12 R → Prop) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (bs : List (Block12 R)) (h : Block12.totalSize bs = n),
    (∀ b ∈ bs, P b) ∧ (Block12.toMatrix bs).reindex (finCongr h) (finCongr h) = M

/-- Definitional expansion of `Matrix.IsBlock12Form`. -/
theorem isBlock12Form_def {R : Type*} [Zero R] (P : Block12 R → Prop) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    IsBlock12Form P M ↔ ∃ (bs : List (Block12 R)) (h : Block12.totalSize bs = n),
      (∀ b ∈ bs, P b) ∧ (Block12.toMatrix bs).reindex (finCongr h) (finCongr h) = M :=
  Iff.rfl

/-- Characterization of `Matrix.IsBlock12Form`. -/
theorem isBlock12Form_iff {R : Type*} [Zero R] {P : Block12 R → Prop} {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    IsBlock12Form P M ↔ ∃ (bs : List (Block12 R)) (h : Block12.totalSize bs = n),
      (∀ b ∈ bs, P b) ∧ (Block12.toMatrix bs).reindex (finCongr h) (finCongr h) = M :=
  Iff.rfl

/-- Monotonicity of `Matrix.IsBlock12Form` with respect to the block predicate `P`. -/
theorem isBlock12Form_mono {R : Type*} [Zero R] {P Q : Block12 R → Prop}
    (hPQ : ∀ b, P b → Q b) {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : IsBlock12Form P M) : IsBlock12Form Q M := by
  rcases hM with ⟨bs, hsz, hP, rfl⟩
  exact ⟨bs, hsz, fun b hb => hPQ b (hP b hb), rfl⟩

/-- Every `0 × 0` matrix is vacuously in `Matrix.IsBlock12Form P`. -/
theorem isBlock12Form_zero_dim {R : Type*} [Zero R] (P : Block12 R → Prop)
    (M : Matrix (Fin 0) (Fin 0) R) : IsBlock12Form P M :=
  ⟨[], rfl, by simp, Subsingleton.elim _ _⟩

/-- Every single block `b : Block12 R` satisfying `P b` defines a matrix `b.toBlockMatrix` in
`Matrix.IsBlock12Form P`. -/
theorem isBlock12Form_singleton {R : Type*} [Zero R] {P : Block12 R → Prop}
    {b : Block12 R} (hb : P b) :
    IsBlock12Form P b.toBlockMatrix := by
  refine ⟨[b], rfl, fun b' hb' => ?_, ?_⟩
  · simp only [List.mem_singleton] at hb'
    exact hb' ▸ hb
  · rw [Block12.toMatrix_singleton]
    rfl

/-- Block-diagonal sum of two matrices in `Matrix.IsBlock12Form P` is in `IsBlock12Form P`. -/
theorem isBlock12Form_fromBlocks {R : Type*} [Zero R] {P : Block12 R → Prop}
    {n₁ n₂ : ℕ} {M₁ : Matrix (Fin n₁) (Fin n₁) R} {M₂ : Matrix (Fin n₂) (Fin n₂) R}
    (h₁ : IsBlock12Form P M₁) (h₂ : IsBlock12Form P M₂) :
    IsBlock12Form P ((fromBlocks M₁ 0 0 M₂).reindex finSumFinEquiv finSumFinEquiv) := by
  rcases h₁ with ⟨bs₁, rfl, hp₁, rfl⟩
  rcases h₂ with ⟨bs₂, rfl, hp₂, rfl⟩
  refine ⟨bs₁ ++ bs₂, Block12.totalSize_append bs₁ bs₂, fun b hb => ?_, ?_⟩
  · rcases List.mem_append.mp hb with hb₁ | hb₂
    · exact hp₁ b hb₁
    · exact hp₂ b hb₂
  · exact (Block12.fromBlocks_toMatrix bs₁ bs₂).symm

/-- Prepending a single block `b` satisfying `P b` to a matrix in `Matrix.IsBlock12Form P` yields
a matrix in `Matrix.IsBlock12Form P`. -/
theorem isBlock12Form_cons {R : Type*} [Zero R] {P : Block12 R → Prop}
    {b : Block12 R} {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hb : P b) (hM : IsBlock12Form P M) :
    IsBlock12Form P
      ((fromBlocks b.toBlockMatrix 0 0 M).reindex finSumFinEquiv finSumFinEquiv) :=
  isBlock12Form_fromBlocks (isBlock12Form_singleton hb) hM

/-- Reindexing along `finCongr h` preserves `Matrix.IsBlock12Form P`. -/
theorem isBlock12Form_finCongr {R : Type*} [Zero R] {P : Block12 R → Prop}
    {n m : ℕ} (h : n = m) {M : Matrix (Fin n) (Fin n) R} (hM : IsBlock12Form P M) :
    IsBlock12Form P (M.reindex (finCongr h) (finCongr h)) := by
  subst h
  simpa using hM

/-- Entrywise maps `f : R → S` with `f 0 = 0` preserve `Matrix.IsBlock12Form`. -/
theorem isBlock12Form_map {R S : Type*} [Zero R] [Zero S]
    {P : Block12 R → Prop} {Q : Block12 S → Prop}
    (f : R → S) (hf0 : f 0 = 0) (hfP : ∀ b, P b → Q (b.map f))
    {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (hM : IsBlock12Form P M) :
    IsBlock12Form Q (M.map f) := by
  rcases hM with ⟨bs, rfl, hP, rfl⟩
  refine ⟨bs.map (Block12.map f), Block12.totalSize_map f bs, fun b' hb' => ?_, ?_⟩
  · rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
    exact hfP b (hP b hb)
  · exact (Block12.map_toMatrix f hf0 bs).symm

/-- Transposition preserves `Matrix.IsBlock12Form P` if `P` is closed under `Block12.transpose`. -/
theorem isBlock12Form_transpose {R : Type*} [Zero R] {P : Block12 R → Prop}
    (hPt : ∀ b, P b → P b.transpose) {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : IsBlock12Form P M) :
    IsBlock12Form P Mᵀ := by
  rcases hM with ⟨bs, rfl, hP, rfl⟩
  refine ⟨bs.map Block12.transpose, Block12.totalSize_transpose bs, fun b' hb' => ?_, ?_⟩
  · rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
    exact hPt b (hP b hb)
  · exact (Block12.transpose_toMatrix bs).symm

/-- A diagonal matrix `Matrix.diagonal d` is in `Matrix.IsBlock12Form P` whenever every `1 × 1`
block `Block12.one (d i)` satisfies `P`. -/
theorem isBlock12Form_diagonal {R : Type*} [Zero R] {P : Block12 R → Prop}
    {n : ℕ} (d : Fin n → R) (hd : ∀ i, P (Block12.one (d i))) :
    IsBlock12Form P (Matrix.diagonal d) := by
  refine ⟨List.ofFn fun i => Block12.one (d i), Block12.totalSize_ofFn_one d,
    fun b hb => ?_, Block12.reindex_toMatrix_diagonal d⟩
  rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
  exact hd i

/-- The `n × n` identity matrix is in `Matrix.IsBlock12Form P` whenever `P (Block12.one 1)`. -/
theorem isBlock12Form_one {R : Type*} [Zero R] [One R] {P : Block12 R → Prop}
    (n : ℕ) (h1 : P (Block12.one 1)) :
    IsBlock12Form P (1 : Matrix (Fin n) (Fin n) R) := by
  rw [← Matrix.diagonal_one]
  exact isBlock12Form_diagonal (fun _ => 1) (fun _ => h1)

/-- The `n × n` zero matrix is in `Matrix.IsBlock12Form P` whenever `P (Block12.one 0)`. -/
theorem isBlock12Form_zero {R : Type*} [Zero R] {P : Block12 R → Prop}
    (n : ℕ) (h0 : P (Block12.one 0)) :
    IsBlock12Form P (0 : Matrix (Fin n) (Fin n) R) := by
  have hdiag : Matrix.diagonal (fun _ : Fin n => (0 : R)) = 0 := by
    ext i j
    simp
  rw [← hdiag]
  exact isBlock12Form_diagonal (fun _ => 0) (fun _ => h0)

/-! ### 3. Canonical Real Skew-Symmetric `Block12` Predicate -/

/-- A `Block12 ℝ` block `b` is a **canonical real skew-symmetric block** if `b` is either the
`1 × 1` zero block `Block12.one 0` or a `2 × 2` rotation-generator block `Block12.two 0 (-σ) σ 0`
with strictly positive parameter `0 < σ`. -/
@[expose]
def IsSkewSymmBlock (b : Block12 ℝ) : Prop :=
  b = .one 0 ∨ ∃ σ : ℝ, 0 < σ ∧ b = .two 0 (-σ) σ 0

/-- Definitional expansion of `Matrix.IsSkewSymmBlock`. -/
theorem isSkewSymmBlock_def (b : Block12 ℝ) :
    IsSkewSymmBlock b ↔ b = .one 0 ∨ ∃ σ : ℝ, 0 < σ ∧ b = .two 0 (-σ) σ 0 :=
  Iff.rfl

/-- Characterization of `Matrix.IsSkewSymmBlock`. -/
theorem isSkewSymmBlock_iff {b : Block12 ℝ} :
    IsSkewSymmBlock b ↔ b = .one 0 ∨ ∃ σ : ℝ, 0 < σ ∧ b = .two 0 (-σ) σ 0 :=
  Iff.rfl

/-- A `1 × 1` block `Block12.one a` satisfies `IsSkewSymmBlock` iff `a = 0`. -/
@[simp, grind =]
theorem isSkewSymmBlock_one_iff (a : ℝ) :
    IsSkewSymmBlock (Block12.one a) ↔ a = 0 := by
  simp [IsSkewSymmBlock]

/-- A `2 × 2` block `Block12.two a b c d` satisfies `IsSkewSymmBlock` iff `0 < c`, `a = 0`,
`b = -c`, and `d = 0`. -/
@[simp, grind =]
theorem isSkewSymmBlock_two_iff (a b c d : ℝ) :
    IsSkewSymmBlock (Block12.two a b c d) ↔ 0 < c ∧ a = 0 ∧ b = -c ∧ d = 0 := by
  constructor
  · rintro (h | ⟨σ, hσ, h⟩)
    · cases h
    · cases h
      exact ⟨hσ, rfl, rfl, rfl⟩
  · rintro ⟨hc, rfl, rfl, rfl⟩
    exact Or.inr ⟨c, hc, rfl⟩

/-- The `1 × 1` zero block satisfies `Matrix.IsSkewSymmBlock`. -/
theorem isSkewSymmBlock_one_zero : IsSkewSymmBlock (Block12.one 0) := by
  simp

/-- Every `2 × 2` block `Block12.two 0 (-σ) σ 0` with `0 < σ` satisfies `Matrix.IsSkewSymmBlock`. -/
theorem isSkewSymmBlock_two_of_pos {σ : ℝ} (hσ : 0 < σ) :
    IsSkewSymmBlock (Block12.two 0 (-σ) σ 0) := by
  simp [hσ]

/-- The matrix of any `IsSkewSymmBlock` block is skew-symmetric (`Mᵀ = -M`). -/
theorem IsSkewSymmBlock.transpose_toBlockMatrix_eq_neg {b : Block12 ℝ}
    (hb : IsSkewSymmBlock b) :
    b.toBlockMatrixᵀ = -b.toBlockMatrix := by
  rcases hb with rfl | ⟨σ, _, rfl⟩
  · ext i j
    fin_cases i
    fin_cases j
    change (0 : ℝ) = -0
    simp
  · ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℝ) = -0
      simp
    · change σ = -(-σ)
      simp
    · change -σ = -σ
      rfl
    · change (0 : ℝ) = -0
      simp

private lemma transpose_toMatrix_of_isSkewSymmBlock :
    ∀ (bs : List (Block12 ℝ)), (∀ b ∈ bs, IsSkewSymmBlock b) →
      (Block12.toMatrix bs)ᵀ = -Block12.toMatrix bs
  | [], _ => by ext i; exact Fin.elim0 i
  | b :: bs, hbs => by
    have hb : IsSkewSymmBlock b := hbs b List.mem_cons_self
    have ih := transpose_toMatrix_of_isSkewSymmBlock bs
      (fun b' hb' => hbs b' (List.mem_cons_of_mem b hb'))
    ext i j
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
    change fromBlocks b.toBlockMatrix 0 0 (Block12.toMatrix bs)
        (finSumFinEquiv.symm (finSumFinEquiv y)) (finSumFinEquiv.symm (finSumFinEquiv x)) =
      -(fromBlocks b.toBlockMatrix 0 0 (Block12.toMatrix bs)
        (finSumFinEquiv.symm (finSumFinEquiv x)) (finSumFinEquiv.symm (finSumFinEquiv y)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with x | x <;> rcases y with y | y
    · exact congrFun (congrFun hb.transpose_toBlockMatrix_eq_neg x) y
    · simp
    · simp
    · exact congrFun (congrFun ih x) y

/-- Every matrix `S` in `IsBlock12Form IsSkewSymmBlock` form is skew-symmetric (`Sᵀ = -S`). -/
theorem IsBlock12Form.transpose_eq_neg_of_isSkewSymmBlock {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsBlock12Form IsSkewSymmBlock S) :
    Sᵀ = -S := by
  rcases hS with ⟨bs, rfl, hbs, rfl⟩
  simpa using transpose_toMatrix_of_isSkewSymmBlock bs hbs

/-- Orthogonal conjugation preserves skew-symmetry (`Aᵀ = -A`). -/
theorem transpose_conj_eq_neg_of_mem_orthogonalGroup {n : ℕ}
    {Q S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = -S) :
    (Q * S * Qᵀ)ᵀ = -(Q * S * Qᵀ) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

/-! ### 4. Orthogonal Block-Diagonalization of Real Skew-Symmetric Matrices -/

private lemma transpose_mul_self_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) :
    Aᵀ * A ≠ 0 := by
  intro h
  apply hA
  ext i j
  have hjj : (Aᵀ * A) j j = 0 := by rw [h, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hjj
  have hsum : ∑ k : Fin n, A k j * A k j = 0 := by
    simpa [Matrix.transpose_apply] using hjj
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (A k j))).mp hsum
    i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hnonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine lt_of_le_of_ne hnonneg (Ne.symm fun h0 => hv (funext fun i => ?_))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).mp h0
    i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

private lemma dotProduct_mulVec_eq_zero_of_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
    calc x ⬝ᵥ (A *ᵥ x) = (x ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec x A x
      _ = (-(A *ᵥ x)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec]
      _ = -((A *ᵥ x) ⬝ᵥ x) := neg_dotProduct _ _
      _ = -(x ⬝ᵥ (A *ᵥ x)) := by rw [dotProduct_comm]
  linarith

private lemma mem_orthogonalGroup_fromBlocks_fin {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    {U : Matrix (Fin a) (Fin a) ℝ} {V : Matrix (Fin b) (Fin b) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin a) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    (fromBlocks U 0 0 V).reindex e e ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hU' : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin a) ℝ).mp hU
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin b) ℝ).mp hV
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply]
  rw [← e.sum_comp]
  simp only [Fintype.sum_sum_type]
  rcases x with x | x <;> rcases y with y | y
  · have h := congrFun (congrFun hU' x) y
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · simp
  · simp
  · have h := congrFun (congrFun hV' x) y
    simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- **Spectral normal form for real skew-symmetric matrices**: every real skew-symmetric
matrix `A : Matrix (Fin n) (Fin n) ℝ` (`Aᵀ = -A`) is orthogonally conjugate via some
`Q : Matrix.orthogonalGroup (Fin n) ℝ` to a block-diagonal matrix `S` in
`IsBlock12Form IsSkewSymmBlock` form (`A = Q * S * Qᵀ`). -/
theorem exists_orthogonal_mul_skewBlock_mul_transpose {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    ∃ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
      IsBlock12Form IsSkewSymmBlock S ∧
        A = (Q : Matrix (Fin n) (Fin n) ℝ) * S * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  classical
  revert A
  refine Nat.strong_induction_on n fun n ih A hA => ?_
  by_cases hA0 : A = 0
  · refine ⟨1, 0, isBlock12Form_zero n isSkewSymmBlock_one_zero, ?_⟩
    simp [hA0]
  · have hS_herm : (Aᵀ * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    obtain ⟨v, μ, hμ_ne, hv_ne, hv_eig⟩ :=
      hS_herm.exists_eigenvector_of_ne_zero (transpose_mul_self_ne_zero hA0)
    have hvv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
    have hμ_nonneg : 0 ≤ μ := by
      have hquad : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = μ * (v ⬝ᵥ v) := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul]
      have hsq : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
        calc v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
          _ = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := Matrix.dotProduct_mulVec v Aᵀ (A *ᵥ v)
          _ = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.vecMul_transpose]
      have hnonneg : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg ((A *ᵥ v) i)
      rw [← hsq, hquad] at hnonneg
      exact nonneg_of_mul_nonneg_left hnonneg hvv_pos
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg hμ_ne.symm
    set σ : ℝ := √μ
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hμ_pos
    have hσ_sq : σ * σ = μ := Real.mul_self_sqrt hμ_pos.le
    set c : ℝ := 1 / √(v ⬝ᵥ v)
    have hc_sq : c * c * (v ⬝ᵥ v) = 1 := by
      have hsq : √(v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv_pos.le
      have hne : √(v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.mpr hvv_pos).ne'
      dsimp [c]
      field_simp
      exact hsq.symm
    set u₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (c • v)
    set u₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((1 / σ) • (A *ᵥ u₁.ofLp))
    have hu₁_eig : (Aᵀ * A) *ᵥ u₁.ofLp = μ • u₁.ofLp := by
      change (Aᵀ * A) *ᵥ (c • v) = μ • (c • v)
      rw [Matrix.mulVec_smul, hv_eig, smul_comm]
    have hAu₁ : A *ᵥ u₁.ofLp = σ • u₂.ofLp := by
      change A *ᵥ u₁.ofLp = σ • ((1 / σ) • (A *ᵥ u₁.ofLp))
      rw [smul_smul, mul_one_div_cancel hσ_pos.ne', one_smul]
    have hAu₂ : A *ᵥ u₂.ofLp = (-σ) • u₁.ofLp := by
      change A *ᵥ ((1 / σ) • (A *ᵥ u₁.ofLp)) = (-σ) • u₁.ofLp
      have hnegA : A = -Aᵀ := by rw [hA, neg_neg]
      have hAA : A *ᵥ (A *ᵥ u₁.ofLp) = (-μ) • u₁.ofLp := by
        calc A *ᵥ (A *ᵥ u₁.ofLp) = (-Aᵀ) *ᵥ (A *ᵥ u₁.ofLp) := by
              conv_lhs => lhs; rw [hnegA]
          _ = -(Aᵀ *ᵥ (A *ᵥ u₁.ofLp)) := by rw [Matrix.neg_mulVec]
          _ = -((Aᵀ * A) *ᵥ u₁.ofLp) := by rw [Matrix.mulVec_mulVec]
          _ = (-μ) • u₁.ofLp := by rw [hu₁_eig, neg_smul]
      have hcoeff : (1 / σ) * (-μ) = -σ := by
        rw [← hσ_sq, mul_neg, ← mul_assoc, one_div_mul_cancel hσ_pos.ne', one_mul]
      rw [Matrix.mulVec_smul, hAA, smul_smul, hcoeff]
    have hu₁_inner : inner ℝ u₁ u₁ = 1 := by
      rw [PiLp.inner_apply]
      have hsum : (∑ i : Fin n, inner ℝ (u₁ i) (u₁ i)) = c * c * (v ⬝ᵥ v) := by
        simp only [u₁, Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
          Real.norm_eq_abs, sq_abs, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum, hc_sq]
    have hu₁u₂_inner : inner ℝ u₁ u₂ = 0 := by
      rw [PiLp.inner_apply]
      have hsum : (∑ i : Fin n, inner ℝ (u₁ i) (u₂ i)) =
          (1 / σ) * (u₁.ofLp ⬝ᵥ (A *ᵥ u₁.ofLp)) := by
        simp only [u₂, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
          conj_trivial, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum, dotProduct_mulVec_eq_zero_of_skew hA u₁.ofLp, mul_zero]
    have hu₂_inner : inner ℝ u₂ u₂ = 1 := by
      rw [PiLp.inner_apply]
      have hsum : (∑ i : Fin n, inner ℝ (u₂ i) (u₂ i)) =
          (1 / σ) * (1 / σ) * ((A *ᵥ u₁.ofLp) ⬝ᵥ (A *ᵥ u₁.ofLp)) := by
        simp only [u₂, Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
          Real.norm_eq_abs, sq_abs, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hgram : (A *ᵥ u₁.ofLp) ⬝ᵥ (A *ᵥ u₁.ofLp) = μ * (u₁.ofLp ⬝ᵥ u₁.ofLp) := by
        calc (A *ᵥ u₁.ofLp) ⬝ᵥ (A *ᵥ u₁.ofLp) =
              (u₁.ofLp ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ u₁.ofLp) := by rw [Matrix.vecMul_transpose]
          _ = u₁.ofLp ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ u₁.ofLp)) :=
              (Matrix.dotProduct_mulVec u₁.ofLp Aᵀ (A *ᵥ u₁.ofLp)).symm
          _ = u₁.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ u₁.ofLp) := by rw [← Matrix.mulVec_mulVec]
          _ = μ * (u₁.ofLp ⬝ᵥ u₁.ofLp) := by rw [hu₁_eig, dotProduct_smul, smul_eq_mul]
      have hu₁_dot : u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := by
        have h := hu₁_inner
        rw [PiLp.inner_apply] at h
        simpa [dotProduct, sq] using h
      rw [hsum, hgram, hu₁_dot, mul_one, ← hσ_sq]
      calc (1 / σ) * (1 / σ) * (σ * σ) = (1 / σ * σ) * (1 / σ * σ) := by ring
        _ = 1 * 1 := by rw [one_div_mul_cancel hσ_pos.ne']
        _ = 1 := one_mul 1
    have hortho2 : Orthonormal ℝ ![u₁, u₂] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [real_inner_self_eq_norm_sq] using hu₁_inner
      · simp [hu₁u₂_inner]
      · simp [real_inner_comm, hu₁u₂_inner]
      · simpa [real_inner_self_eq_norm_sq] using hu₂_inner
    have hcard2 : 2 ≤ n := by
      simpa using hortho2.linearIndependent.fintype_card_le_finrank
    set k : ℕ := n - 2
    have hk : 2 + k = n := by omega
    have hcard_ext : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
        Fintype.card (Fin 2 ⊕ Fin k) := by
      simp [hk]
    let vExt : Fin 2 ⊕ Fin k → EuclideanSpace ℝ (Fin n) := Sum.elim ![u₁, u₂] (fun _ => 0)
    let sExt : Set (Fin 2 ⊕ Fin k) := Set.range Sum.inl
    have hsExt_ortho : Orthonormal ℝ (sExt.domRestrict vExt) := by
      rw [orthonormal_iff_ite]
      rintro ⟨x, i, rfl⟩ ⟨y, j, rfl⟩
      simp only [Set.domRestrict_apply, vExt, Sum.elim_inl]
      convert (orthonormal_iff_ite.mp hortho2) i j
      simp only [Subtype.ext_iff, Sum.inl.injEq]
    obtain ⟨b, hb⟩ := hsExt_ortho.exists_orthonormalBasis_extension_of_card_eq hcard_ext
    have hb0 : b (Sum.inl 0) = u₁ := hb (Sum.inl 0) ⟨0, rfl⟩
    have hb1 : b (Sum.inl 1) = u₂ := hb (Sum.inl 1) ⟨1, rfl⟩
    let e : Fin 2 ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hk)
    let b' : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b.reindex e
    let Q₀ : Matrix (Fin n) (Fin n) ℝ :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b'.toBasis
    have hQ₀_mem : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_orthogonal b'
    have hQ₀_entry : ∀ (r : Fin n) (x : Fin 2 ⊕ Fin k), Q₀ r (e x) = b x r := by
      intro r x
      simp [Q₀, Module.Basis.toMatrix_apply, b']
    let M : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℝ := (Q₀ᵀ * A * Q₀).submatrix e e
    have hM_inner : ∀ x y : Fin 2 ⊕ Fin k, M x y = inner ℝ (b x) (A.toEuclideanLin (b y)) := by
      intro x y
      have hL : (Q₀ᵀ * A * Q₀) (e x) (e y) =
          ∑ s : Fin n, ∑ r : Fin n, b x r * (A r s * b y s) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.transpose_apply, hQ₀_entry, hQ₀_entry]
        ring
      have hR : inner ℝ (b x) (A.toEuclideanLin (b y)) =
          ∑ s : Fin n, ∑ r : Fin n, b x r * (A r s * b y s) := by
        rw [PiLp.inner_apply]
        have hterm : ∀ r : Fin n,
            inner ℝ (b x r) ((A.toEuclideanLin (b y)) r) =
              ∑ s : Fin n, b x r * (A r s * b y s) := by
          intro r
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
          change (b x).ofLp r * ((A *ᵥ (b y).ofLp) r) =
            ∑ s : Fin n, (b x).ofLp r * (A r s * (b y).ofLp s)
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        simp_rw [hterm]
        exact Finset.sum_comm
      change (Q₀ᵀ * A * Q₀) (e x) (e y) = inner ℝ (b x) (A.toEuclideanLin (b y))
      exact hL.trans hR.symm
    have hM_skew : Mᵀ = -M := by
      ext x y
      simp only [M, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply]
      have hconj : (Q₀ᵀ * A * Q₀)ᵀ = -(Q₀ᵀ * A * Q₀) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
          Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      exact congrFun (congrFun hconj (e x)) (e y)
    have hAu₁_lin : A.toEuclideanLin u₁ = σ • u₂ := by
      ext r
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hAu₁ r
    have hAu₂_lin : A.toEuclideanLin u₂ = (-σ) • u₁ := by
      ext r
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hAu₂ r
    have horth_b := orthonormal_iff_ite.mp b.orthonormal
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := (Block12.two 0 (-σ) σ 0).toBlockMatrix
    have hM_11 : toBlocks₁₁ M = B₂ := by
      ext i j
      change M (Sum.inl i) (Sum.inl j) = (Block12.two 0 (-σ) σ 0).toBlockMatrix i j
      rw [hM_inner]
      fin_cases i <;> fin_cases j <;> dsimp
      · rw [hb0, hAu₁_lin, inner_smul_right, hu₁u₂_inner, mul_zero]
      · rw [hb0, hb1, hAu₂_lin, inner_smul_right, hu₁_inner, mul_one]
      · rw [hb0, hb1, hAu₁_lin, inner_smul_right, hu₂_inner, mul_one]
      · rw [hb1, hAu₂_lin, inner_smul_right, real_inner_comm, hu₁u₂_inner, mul_zero]
    have hM_21 : toBlocks₂₁ M = 0 := by
      ext i j
      change M (Sum.inr i) (Sum.inl j) = 0
      rw [hM_inner]
      fin_cases j <;> dsimp
      · rw [hb0, hAu₁_lin, inner_smul_right, ← hb1, horth_b]; simp
      · rw [hb1, hAu₂_lin, inner_smul_right, ← hb0, horth_b]; simp
    have hM_12 : toBlocks₁₂ M = 0 := by
      ext i j
      change M (Sum.inl i) (Sum.inr j) = 0
      have h21 : M (Sum.inr j) (Sum.inl i) = 0 := congrFun (congrFun hM_21 j) i
      have hskew : M (Sum.inl i) (Sum.inr j) = -M (Sum.inr j) (Sum.inl i) :=
        congrFun (congrFun hM_skew (Sum.inr j)) (Sum.inl i)
      linarith
    let A' : Matrix (Fin k) (Fin k) ℝ := toBlocks₂₂ M
    have hA'_skew : A'ᵀ = -A' := by
      ext i j
      exact congrFun (congrFun hM_skew (Sum.inr i)) (Sum.inr j)
    obtain ⟨Q₁, S₁, hS₁_form, hA'_eq⟩ := ih k (by omega) A' hA'_skew
    let Q₂_blk : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℝ :=
      fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₁.1
    let Q₂ : Matrix (Fin n) (Fin n) ℝ := Q₂_blk.reindex e e
    have hQ₂_mem : Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      mem_orthogonalGroup_fromBlocks_fin e (1 : Matrix.orthogonalGroup (Fin 2) ℝ).2 Q₁.2
    let Q : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Q₀, hQ₀_mem⟩ * ⟨Q₂, hQ₂_mem⟩
    let S_blk : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℝ := fromBlocks B₂ 0 0 S₁
    let S : Matrix (Fin n) (Fin n) ℝ := S_blk.reindex e e
    have hS_form : IsBlock12Form IsSkewSymmBlock S := by
      have hdecomp : S = ((fromBlocks (Block12.two 0 (-σ) σ 0).toBlockMatrix 0 0 S₁).reindex
          finSumFinEquiv finSumFinEquiv).reindex (finCongr hk) (finCongr hk) := by
        ext i j
        rfl
      rw [hdecomp]
      exact isBlock12Form_finCongr hk
        (isBlock12Form_cons (isSkewSymmBlock_two_of_pos hσ_pos) hS₁_form)
    refine ⟨Q, S, hS_form, ?_⟩
    have hM_blk : M = Q₂_blk * S_blk * Q₂_blkᵀ := by
      have hM_from : M = fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M) :=
        (fromBlocks_toBlocks M).symm
      rw [hM_from, hM_11, hM_12, hM_21]
      change fromBlocks B₂ 0 0 A' =
        fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₁.1 * fromBlocks B₂ 0 0 S₁ *
          (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₁.1)ᵀ
      rw [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
        fromBlocks_multiply]
      simp [hA'_eq]
    have hconj : Q₀ᵀ * A * Q₀ = Q₂ * S * Q₂ᵀ := by
      ext i j
      obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      have hM_xy := congrFun (congrFun hM_blk x) y
      have hQ₂_mul : (Q₂ * S * Q₂ᵀ) (e x) (e y) = (Q₂_blk * S_blk * Q₂_blkᵀ) x y := by
        simp only [Q₂, S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← e.sum_comp]
        simp
      simpa [M] using hM_xy.trans hQ₂_mul.symm
    have hQ₀_mul : Q₀ * Q₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ₀_mem
    calc A = (Q₀ * Q₀ᵀ) * A * (Q₀ * Q₀ᵀ) := by rw [hQ₀_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Q₀ * (Q₀ᵀ * A * Q₀) * Q₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q₀ * (Q₂ * S * Q₂ᵀ) * Q₀ᵀ := by rw [hconj]
      _ = (Q : Matrix (Fin n) (Fin n) ℝ) * S * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          simp only [Q, Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### 5. Concrete `Fin 2` and `Fin 3` Non-Vacuity and Sharpness Witnesses -/

/-- Concrete `Fin 2` non-vacuity witness: the nonzero skew-symmetric matrix
`A = !![0, 2; -2, 0]` admits an explicit orthogonal matrix `Q ∈ orthogonalGroup (Fin 2) ℝ` and
block normal form `S = !![0, -2; 2, 0]` satisfying `IsBlock12Form IsSkewSymmBlock S` and
`A = Q * S * Qᵀ`. -/
theorem exists_fin_two_skewSymm_normalForm :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
      (S : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧ Aᵀ = -A ∧ IsBlock12Form IsSkewSymmBlock S ∧
        A = (Q : Matrix (Fin 2) (Fin 2) ℝ) * S * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 2; -2, 0]
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q₀, Matrix.mul_apply, Fin.sum_univ_two]
  let b : Block12 ℝ := Block12.two 0 (-2) 2 0
  have hb : IsSkewSymmBlock b := isSkewSymmBlock_two_of_pos (by norm_num)
  refine ⟨A, ⟨Q₀, hQ₀⟩, b.toBlockMatrix, ?_, ?_, isBlock12Form_singleton hb, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A] at h01
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Q₀, b, Block12.toBlockMatrix_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `Fin 3` witness exhibiting both a `2 × 2` skew-symmetric block and a `1 × 1` zero
block: `A = !![0, 0, -3; 0, 0, 0; 3, 0, 0]` is orthogonally conjugate to the `Block12` assembly of
`[Block12.two 0 (-3) 3 0, Block12.one 0]`. -/
theorem exists_fin_three_skewSymm_with_zero_block :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
      (bs : List (Block12 ℝ)) (h : Block12.totalSize bs = 3),
      A ≠ 0 ∧ Aᵀ = -A ∧ (∀ b ∈ bs, IsSkewSymmBlock b) ∧ Block12.one 0 ∈ bs ∧
        A = (Q : Matrix (Fin 3) (Fin 3) ℝ) *
          ((Block12.toMatrix bs).reindex (finCongr h) (finCongr h)) *
          (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![(0 : ℝ), 0, -3; 0, 0, 0; 3, 0, 0]
  let Q₀ : Matrix (Fin 3) (Fin 3) ℝ := !![(1 : ℝ), 0, 0; 0, 0, 1; 0, 1, 0]
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q₀, Matrix.mul_apply, Fin.sum_univ_three]
  let bs : List (Block12 ℝ) := [Block12.two 0 (-3) 3 0, Block12.one 0]
  have hsz : Block12.totalSize bs = 3 := rfl
  have hS : (Block12.toMatrix bs).reindex (finCongr hsz) (finCongr hsz) =
      !![(0 : ℝ), -3, 0; 3, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨A, ⟨Q₀, hQ₀⟩, bs, hsz, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    norm_num [A] at h02
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro b hb
    simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact isSkewSymmBlock_two_of_pos (by norm_num)
    · exact isSkewSymmBlock_one_zero
  · simp [bs]
  · rw [hS]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Q₀, Matrix.mul_apply, Fin.sum_univ_three]

/-- Sharpness witness: any `2 × 2` block `Block12.two 0 (-a) b 0` with unequal parameters `a ≠ b`
fails `Matrix.IsSkewSymmBlock`. -/
theorem not_isSkewSymmBlock_two_of_ne {a b : ℝ} (hab : a ≠ b) :
    ¬ IsSkewSymmBlock (Block12.two 0 (-a) b 0) := by
  intro h
  rw [isSkewSymmBlock_two_iff] at h
  exact hab (neg_inj.mp h.2.2.1)

/-- Concrete sharpness witness: `Block12.two 0 (-1) 2 0` has negative upper-right entry and
positive lower-left entry yet fails `Matrix.IsSkewSymmBlock` because `1 ≠ 2`. -/
theorem not_isSkewSymmBlock_two_neg_pos :
    ¬ IsSkewSymmBlock (Block12.two 0 (-1) 2 0) :=
  not_isSkewSymmBlock_two_of_ne (by norm_num)

/-- Concrete orientation sharpness witness: `Block12.two 0 1 (-1) 0` is skew-symmetric with
opposite off-diagonal sign convention and fails `Matrix.IsSkewSymmBlock`. -/
theorem not_isSkewSymmBlock_two_pos_neg :
    ¬ IsSkewSymmBlock (Block12.two 0 1 (-1) 0) := by
  intro h
  rw [isSkewSymmBlock_two_iff] at h
  linarith [h.1]

/-- Concrete degeneracy sharpness witness: the `2 × 2` zero block `Block12.two 0 0 0 0` fails
`Matrix.IsSkewSymmBlock` because `0 < σ` is required for `2 × 2` blocks. -/
theorem not_isSkewSymmBlock_two_zero :
    ¬ IsSkewSymmBlock (Block12.two 0 0 0 0) := by
  intro h
  rw [isSkewSymmBlock_two_iff] at h
  exact lt_irrefl 0 h.1

/-- Concrete diagonal sharpness witness: `Block12.one 1` fails `Matrix.IsSkewSymmBlock`. -/
theorem not_isSkewSymmBlock_one_one :
    ¬ IsSkewSymmBlock (Block12.one 1) := by
  simp

end Matrix
