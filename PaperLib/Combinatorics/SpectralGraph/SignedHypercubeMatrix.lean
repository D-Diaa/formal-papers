module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Cauchy Interlacing and Iterative Signed Hypercube Matrices

This module develops Cauchy's interlacing theorem for real symmetric principal submatrices and Hao
Huang's recursive $2^n \times 2^n$ signed hypercube matrices $A_n$ satisfying $A_n^2 = n I$,
$\mathrm{tr}(A_n) = 0$, and $\chi_{A_n}(X) = (X - \sqrt{n})^{2^{n-1}}(X + \sqrt{n})^{2^{n-1}}$.
All results are proved under standard Lean axioms inside `namespace PaperLib`.

## Main definitions

- `PaperLib.SimpleGraph.splitBoolCube`: coordinate-$0$ subcube decomposition of
  $\mathrm{Fin}\,(n + 1) \to \mathrm{Bool}$.
- `PaperLib.Matrix.huangBlockEquiv`, `PaperLib.Matrix.huangCubeEquiv`,
  `PaperLib.Matrix.huangBlockMatrix`, `PaperLib.Matrix.huangMatrix`: recursive $2^n \times 2^n$
  block matrix $A_n$ and its canonical realization indexed by $\mathrm{Fin}\,n \to \mathrm{Bool}$.

## Main results

- `PaperLib.Matrix.IsSymm.eigenvalues₀_submatrix_interlace`: real-symmetric specialization of
  Cauchy's eigenvalue interlacing inequalities on principal submatrices.
- `PaperLib.SimpleGraph.hypercubeGraph_succ_adj_symm_splitBoolCube`: adjacency of
  `SimpleGraph.hypercubeGraph (n + 1)` transported across `PaperLib.SimpleGraph.splitBoolCube n`.
- `PaperLib.Matrix.isSymm_huangMatrix`, `PaperLib.Matrix.huangMatrix_sq`,
  `PaperLib.Matrix.trace_huangMatrix`: symmetry, involution identity $A_n^2 = n I$, and zero trace.
- `PaperLib.Matrix.eigenvalues₀_huangMatrix`, `PaperLib.Matrix.charpoly_huangMatrix`,
  `PaperLib.Matrix.count_roots_charpoly_huangMatrix_sqrt`,
  `PaperLib.Matrix.count_roots_charpoly_huangMatrix_neg_sqrt`: sorted eigenvalues and multiplicity
  $2^{n-1}$ at $\pm\sqrt{n}$ for $n \ge 1$.
- `PaperLib.Matrix.huangMatrix_apply_mem`, `PaperLib.Matrix.abs_huangMatrix_apply`: entries in
  $\{-1, 0, 1\}$ and entrywise absolute value equal to
  `(SimpleGraph.hypercubeGraph n).adjMatrix ℝ`.

## References

- H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Ann. of Math. (2) 190 (2019), no. 3, 949–955, doi:10.4007/annals.2019.190.3.6.
- W. H. Haemers, *Interlacing eigenvalues and graphs*, Linear Algebra Appl. 226–228 (1995),
  593–616, doi:10.1016/0024-3795(95)00199-2.
- Y. Bilu and N. Linial, *Lifts, discrepancy and nearly optimal spectral gap*, Combinatorica 26
  (2006), no. 5, 495–519, doi:10.1007/s00493-006-0029-7.
- F. R. K. Chung, Z. Füredi, R. L. Graham, and P. D. Seymour, *On induced subgraphs of the cube*,
  J. Combin. Theory Ser. A 49 (1988), no. 1, 180–187, doi:10.1016/0097-3165(88)90034-9.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2012,
  doi:10.1007/978-1-4614-1939-6.
- S. Jukna, *Extremal Combinatorics*, 2nd ed., Texts in Theoretical Computer Science, Springer,
  Berlin, 2011, doi:10.1007/978-3-642-17364-6.

## Tags

spectral graph theory, Cauchy interlacing, signed hypercube matrix, sensitivity conjecture
-/

public section

open scoped Matrix Polynomial

/-! ### 1. Principal-Submatrix Cauchy Interlacing for Real Symmetric Matrices -/

namespace PaperLib.Matrix.IsSymm

open _root_.Matrix

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {A : Matrix β β ℝ}

/-- Two-sided Cauchy interlacing for the nonincreasing real eigenvalues of a principal submatrix
`A.submatrix f f` of a real symmetric matrix `A` along an injection `f : α ↪ β`:
$\lambda_{i + |\beta| - |\alpha|}(A) \le \lambda_i(A[f]) \le \lambda_i(A)$ for every
$i \in \mathrm{Fin}\,|\alpha|$. -/
theorem eigenvalues₀_submatrix_interlace (hA : A.IsSymm) (f : α ↪ β)
    (i : Fin (Fintype.card α)) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    hH.eigenvalues₀
        (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
          (i.addNat (Fintype.card β - Fintype.card α))) ≤
      (hH.submatrix f).eigenvalues₀ i ∧
    (hH.submatrix f).eigenvalues₀ i ≤
      hH.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) :=
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  ⟨hH.eigenvalues₀_le_eigenvalues₀_submatrix f i, hH.eigenvalues₀_submatrix_le f i⟩

end PaperLib.Matrix.IsSymm

/-! ### 2. Subcube Decomposition and Iterative Signed Hypercube Matrices -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Coordinate-$0$ decomposition of the $(n + 1)$-dimensional Boolean hypercube into its two
$n$-dimensional subcubes $x_0 = \mathrm{false}$ (`Sum.inl`) and $x_0 = \mathrm{true}$
(`Sum.inr`). -/
def splitBoolCube (n : ℕ) : (Fin (n + 1) → Bool) ≃ ((Fin n → Bool) ⊕ (Fin n → Bool)) where
  toFun x := cond (x 0) (Sum.inr (Fin.tail x)) (Sum.inl (Fin.tail x))
  invFun s := Sum.elim (Fin.cons false) (Fin.cons true) s
  left_inv x := by
    cases hx : x 0
    · simpa only [hx, Bool.cond_false, Sum.elim_inl] using
        (hx ▸ Fin.cons_self_tail x : Fin.cons false (Fin.tail x) = x)
    · simpa only [hx, Bool.cond_true, Sum.elim_inr] using
        (hx ▸ Fin.cons_self_tail x : Fin.cons true (Fin.tail x) = x)
  right_inv s := by
    cases s <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Bool.cond_false,
      Bool.cond_true, Fin.tail_cons]

lemma splitBoolCube_def (n : ℕ) (x : Fin (n + 1) → Bool) :
    splitBoolCube n x = cond (x 0) (Sum.inr (Fin.tail x)) (Sum.inl (Fin.tail x)) := by
  rfl

@[simp, grind =]
lemma splitBoolCube_cons_false (n : ℕ) (y : Fin n → Bool) :
    splitBoolCube n (Fin.cons false y) = Sum.inl y := by
  simp only [splitBoolCube_def, Fin.cons_zero, Bool.cond_false, Fin.tail_cons]

@[simp, grind =]
lemma splitBoolCube_cons_true (n : ℕ) (y : Fin n → Bool) :
    splitBoolCube n (Fin.cons true y) = Sum.inr y := by
  simp only [splitBoolCube_def, Fin.cons_zero, Bool.cond_true, Fin.tail_cons]

@[simp, grind =]
lemma splitBoolCube_symm_inl (n : ℕ) (y : Fin n → Bool) :
    (splitBoolCube n).symm (Sum.inl y) = Fin.cons false y := by
  rfl

@[simp, grind =]
lemma splitBoolCube_symm_inr (n : ℕ) (y : Fin n → Bool) :
    (splitBoolCube n).symm (Sum.inr y) = Fin.cons true y := by
  rfl

private lemma hypercubeGraph_cons_same_adj {n : ℕ} (b : Bool) (x y : Fin n → Bool) :
    (hypercubeGraph (n + 1)).Adj (Fin.cons b x) (Fin.cons b y) ↔ (hypercubeGraph n).Adj x y := by
  simp only [hypercubeGraph_eq_hammingGraph, hammingGraph_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hne, hall⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp at hne
    · refine ⟨j, by simpa using hne, fun k hk ↦ ?_⟩
      have hsucc : k.succ ≠ j.succ := fun h ↦ hk (Fin.succ_injective _ h)
      simpa using hall k.succ hsucc
  · rintro ⟨j, hne, hall⟩
    refine ⟨j.succ, by simpa using hne, fun k hk ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · simp
    · have hmj : m ≠ j := fun h ↦ hk (congrArg Fin.succ h)
      simpa using hall m hmj

private lemma hypercubeGraph_cons_diff_adj {n : ℕ} {b c : Bool} (hbc : b ≠ c)
    (x y : Fin n → Bool) :
    (hypercubeGraph (n + 1)).Adj (Fin.cons b x) (Fin.cons c y) ↔ x = y := by
  simp only [hypercubeGraph_eq_hammingGraph, hammingGraph_adj]
  refine ⟨?_, fun hxy ↦ ?_⟩
  · rintro ⟨i, _, hall⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · ext k
      simpa using hall k.succ (Fin.succ_ne_zero k)
    · have h0 := hall 0 (Fin.succ_ne_zero j).symm
      simp only [Fin.cons_zero] at h0
      exact absurd h0 hbc
  · subst hxy
    refine ⟨0, by simpa using hbc, fun k hk ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · exact absurd rfl hk
    · simp

/-- Adjacency in `SimpleGraph.hypercubeGraph (n + 1)` transported across
`PaperLib.SimpleGraph.splitBoolCube n`. -/
theorem hypercubeGraph_succ_adj_symm_splitBoolCube {n : ℕ}
    (u v : (Fin n → Bool) ⊕ (Fin n → Bool)) :
    (hypercubeGraph (n + 1)).Adj ((splitBoolCube n).symm u) ((splitBoolCube n).symm v) ↔
      match u, v with
      | Sum.inl x, Sum.inl y => (hypercubeGraph n).Adj x y
      | Sum.inl x, Sum.inr y => x = y
      | Sum.inr x, Sum.inl y => x = y
      | Sum.inr x, Sum.inr y => (hypercubeGraph n).Adj x y := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact hypercubeGraph_cons_same_adj false x y
    | inr y => exact hypercubeGraph_cons_diff_adj Bool.false_ne_true x y
  | inr x =>
    cases v with
    | inl y => exact hypercubeGraph_cons_diff_adj Bool.false_ne_true.symm x y
    | inr y => exact hypercubeGraph_cons_same_adj true x y

end PaperLib.SimpleGraph

namespace PaperLib.Matrix

open _root_.Matrix

/-- Block-index equivalence identifying `Fin (2 ^ n) ⊕ Fin (2 ^ n)` with `Fin (2 ^ (n + 1))`. -/
def huangBlockEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring : 2 ^ n + 2 ^ n = 2 ^ (n + 1)))

lemma huangBlockEquiv_def (n : ℕ) :
    huangBlockEquiv n =
      finSumFinEquiv.trans (finCongr (by ring : 2 ^ n + 2 ^ n = 2 ^ (n + 1))) := by
  rfl

@[simp, grind =]
lemma huangBlockEquiv_inl_val (n : ℕ) (i : Fin (2 ^ n)) :
    (huangBlockEquiv n (Sum.inl i)).val = i.val := by
  simp [huangBlockEquiv_def]

@[simp, grind =]
lemma huangBlockEquiv_inr_val (n : ℕ) (i : Fin (2 ^ n)) :
    (huangBlockEquiv n (Sum.inr i)).val = 2 ^ n + i.val := by
  simp only [huangBlockEquiv_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSumFinEquiv_apply_right, Fin.val_natAdd]

lemma huangBlockEquiv_symm_def (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    (huangBlockEquiv n).symm k =
      finSumFinEquiv.symm (finCongr (by ring : 2 ^ (n + 1) = 2 ^ n + 2 ^ n) k) := by
  rfl

/-- Inverse evaluation of `PaperLib.Matrix.huangBlockEquiv` on the lower half $k < 2^n$. -/
lemma huangBlockEquiv_symm_of_lt (n : ℕ) (k : Fin (2 ^ (n + 1))) (hk : k.val < 2 ^ n) :
    (huangBlockEquiv n).symm k = Sum.inl ⟨k.val, hk⟩ := by
  apply (huangBlockEquiv n).injective
  rw [Equiv.apply_symm_apply]
  ext
  exact (huangBlockEquiv_inl_val n ⟨k.val, hk⟩).symm

/-- Inverse evaluation of `PaperLib.Matrix.huangBlockEquiv` on the upper half $2^n \le k$. -/
lemma huangBlockEquiv_symm_of_ge (n : ℕ) (k : Fin (2 ^ (n + 1))) (hk : 2 ^ n ≤ k.val) :
    (huangBlockEquiv n).symm k = Sum.inr ⟨k.val - 2 ^ n, by have := k.isLt; omega⟩ := by
  apply (huangBlockEquiv n).injective
  rw [Equiv.apply_symm_apply]
  ext
  rw [huangBlockEquiv_inr_val]
  dsimp
  omega

/-- Piecewise inverse evaluation of `PaperLib.Matrix.huangBlockEquiv`. -/
lemma huangBlockEquiv_symm_apply (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    (huangBlockEquiv n).symm k =
      if h : k.val < 2 ^ n then Sum.inl ⟨k.val, h⟩
      else Sum.inr ⟨k.val - 2 ^ n, by have := k.isLt; omega⟩ := by
  split_ifs with h
  · exact huangBlockEquiv_symm_of_lt n k h
  · exact huangBlockEquiv_symm_of_ge n k (Nat.le_of_not_lt h)

/-- Recursive equivalence between hypercube vertices `Fin n → Bool` and block indices
`Fin (2 ^ n)` compatible with `PaperLib.SimpleGraph.splitBoolCube` and
`PaperLib.Matrix.huangBlockEquiv`. -/
def huangCubeEquiv : (n : ℕ) → (Fin n → Bool) ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ i ↦ i.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun ⟨v, hv⟩ ↦ by ext; exact (Nat.lt_one_iff.mp hv).symm }
  | n + 1 =>
    (PaperLib.SimpleGraph.splitBoolCube n).trans
      ((Equiv.sumCongr (huangCubeEquiv n) (huangCubeEquiv n)).trans (huangBlockEquiv n))

lemma huangCubeEquiv_zero_apply (x : Fin 0 → Bool) :
    huangCubeEquiv 0 x = ⟨0, Nat.zero_lt_one⟩ := by
  rfl

@[simp, grind =]
lemma huangCubeEquiv_succ_apply (n : ℕ) (x : Fin (n + 1) → Bool) :
    huangCubeEquiv (n + 1) x =
      huangBlockEquiv n
        (Equiv.sumCongr (huangCubeEquiv n) (huangCubeEquiv n)
          (PaperLib.SimpleGraph.splitBoolCube n x)) := by
  rfl

lemma huangCubeEquiv_zero_symm_apply (k : Fin (2 ^ 0)) (i : Fin 0) :
    (huangCubeEquiv 0).symm k i = i.elim0 := by
  rfl

@[simp, grind =]
lemma huangCubeEquiv_succ_symm_apply (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    (huangCubeEquiv (n + 1)).symm k =
      (PaperLib.SimpleGraph.splitBoolCube n).symm
        ((Equiv.sumCongr (huangCubeEquiv n) (huangCubeEquiv n)).symm
          ((huangBlockEquiv n).symm k)) := by
  rfl

/-- Iterative $2^n \times 2^n$ real symmetric signed hypercube block matrix $A_n$:
$A_0 = [0]$ and $A_{n+1} = \begin{bmatrix} A_n & I \\ I & -A_n \end{bmatrix}$. -/
def huangBlockMatrix : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ
  | 0 => 0
  | n + 1 =>
    (Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n)).submatrix
      (huangBlockEquiv n).symm (huangBlockEquiv n).symm

@[simp]
lemma huangBlockMatrix_zero : huangBlockMatrix 0 = 0 := by
  rfl

lemma huangBlockMatrix_succ (n : ℕ) :
    huangBlockMatrix (n + 1) =
      (Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n)).submatrix
        (huangBlockEquiv n).symm (huangBlockEquiv n).symm := by
  rfl

@[simp, grind =]
lemma huangBlockMatrix_succ_apply_equiv (n : ℕ) (u v : Fin (2 ^ n) ⊕ Fin (2 ^ n)) :
    huangBlockMatrix (n + 1) (huangBlockEquiv n u) (huangBlockEquiv n v) =
      Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n) u v := by
  simp [huangBlockMatrix_succ]

/-- Explicit entries of the $2 \times 2$ base matrix $A_1 = \begin{bmatrix} 0 & 1 \\ 1 & 0
\end{bmatrix}$. -/
theorem huangBlockMatrix_one_apply (i j : Fin (2 ^ 1)) :
    huangBlockMatrix 1 i j = if i = j then 0 else 1 := by
  obtain ⟨u, rfl⟩ := (huangBlockEquiv 0).surjective i
  obtain ⟨v, rfl⟩ := (huangBlockEquiv 0).surjective j
  rw [huangBlockMatrix_succ_apply_equiv]
  have heq : (huangBlockEquiv 0 u = huangBlockEquiv 0 v) ↔ u = v :=
    (huangBlockEquiv 0).injective.eq_iff
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have hab : a = b := Fin.ext (by omega)
      subst hab
      simp [huangBlockMatrix_zero]
    | inr b =>
      have hab : a = b := Fin.ext (by omega)
      subst hab
      have hne : huangBlockEquiv 0 (Sum.inl a) ≠ huangBlockEquiv 0 (Sum.inr a) := by
        rw [ne_eq, heq]; simp
      simp only [hne, ↓reduceIte, fromBlocks_apply₁₂, Matrix.one_apply]
  | inr a =>
    cases v with
    | inl b =>
      have hab : a = b := Fin.ext (by omega)
      subst hab
      have hne : huangBlockEquiv 0 (Sum.inr a) ≠ huangBlockEquiv 0 (Sum.inl a) := by
        rw [ne_eq, heq]; simp
      simp only [hne, ↓reduceIte, fromBlocks_apply₂₁, Matrix.one_apply]
    | inr b =>
      have hab : a = b := Fin.ext (by omega)
      subst hab
      simp [huangBlockMatrix_zero]

/-- Iterative signed hypercube matrix $A_n$ indexed directly by hypercube vertices
`Fin n → Bool`. -/
def huangMatrix : (n : ℕ) → Matrix (Fin n → Bool) (Fin n → Bool) ℝ
  | 0 => 0
  | n + 1 =>
    (Matrix.fromBlocks (huangMatrix n) 1 1 (-huangMatrix n)).submatrix
      (PaperLib.SimpleGraph.splitBoolCube n) (PaperLib.SimpleGraph.splitBoolCube n)

@[simp]
lemma huangMatrix_zero : huangMatrix 0 = 0 := by
  rfl

lemma huangMatrix_succ (n : ℕ) :
    huangMatrix (n + 1) =
      (Matrix.fromBlocks (huangMatrix n) 1 1 (-huangMatrix n)).submatrix
        (PaperLib.SimpleGraph.splitBoolCube n) (PaperLib.SimpleGraph.splitBoolCube n) := by
  rfl

@[simp, grind =]
lemma huangMatrix_succ_apply_symm (n : ℕ) (u v : (Fin n → Bool) ⊕ (Fin n → Bool)) :
    huangMatrix (n + 1) ((PaperLib.SimpleGraph.splitBoolCube n).symm u)
        ((PaperLib.SimpleGraph.splitBoolCube n).symm v) =
      Matrix.fromBlocks (huangMatrix n) 1 1 (-huangMatrix n) u v := by
  simp [huangMatrix_succ]

/-- `PaperLib.Matrix.huangMatrix n` is obtained from `PaperLib.Matrix.huangBlockMatrix n` by
reindexing along `PaperLib.Matrix.huangCubeEquiv n`. -/
theorem huangMatrix_eq_submatrix_huangBlockMatrix (n : ℕ) :
    huangMatrix n = (huangBlockMatrix n).submatrix (huangCubeEquiv n) (huangCubeEquiv n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x y
    rw [huangMatrix_succ, submatrix_apply, submatrix_apply, huangCubeEquiv_succ_apply,
      huangCubeEquiv_succ_apply, huangBlockMatrix_succ_apply_equiv, ih]
    cases PaperLib.SimpleGraph.splitBoolCube n x with
    | inl a =>
      cases PaperLib.SimpleGraph.splitBoolCube n y with
      | inl b => simp
      | inr b =>
        simp only [fromBlocks_apply₁₂, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Matrix.one_apply, (huangCubeEquiv n).injective.eq_iff]
    | inr a =>
      cases PaperLib.SimpleGraph.splitBoolCube n y with
      | inl b =>
        simp only [fromBlocks_apply₂₁, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
          Matrix.one_apply, (huangCubeEquiv n).injective.eq_iff]
      | inr b => simp

/-- Every block matrix `PaperLib.Matrix.huangBlockMatrix n` is symmetric. -/
theorem isSymm_huangBlockMatrix (n : ℕ) : (huangBlockMatrix n).IsSymm := by
  induction n with
  | zero => exact isSymm_zero
  | succ n ih =>
    rw [IsSymm]
    ext i j
    obtain ⟨u, rfl⟩ := (huangBlockEquiv n).surjective i
    obtain ⟨v, rfl⟩ := (huangBlockEquiv n).surjective j
    rw [transpose_apply, huangBlockMatrix_succ_apply_equiv, huangBlockMatrix_succ_apply_equiv]
    cases u with
    | inl a =>
      cases v with
      | inl b => simpa using ih.apply a b
      | inr b => simp [Matrix.one_apply, eq_comm]
    | inr a =>
      cases v with
      | inl b => simp [Matrix.one_apply, eq_comm]
      | inr b => simpa using congrArg Neg.neg (ih.apply a b)

/-- Every matrix `PaperLib.Matrix.huangMatrix n` is symmetric. -/
theorem isSymm_huangMatrix (n : ℕ) : (huangMatrix n).IsSymm := by
  rw [huangMatrix_eq_submatrix_huangBlockMatrix]
  exact (isSymm_huangBlockMatrix n).submatrix (huangCubeEquiv n)

/-- Every block matrix `PaperLib.Matrix.huangBlockMatrix n` is real Hermitian. -/
theorem isHermitian_huangBlockMatrix (n : ℕ) : (huangBlockMatrix n).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_huangBlockMatrix n)

/-- Every matrix `PaperLib.Matrix.huangMatrix n` is real Hermitian. -/
theorem isHermitian_huangMatrix (n : ℕ) : (huangMatrix n).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_huangMatrix n)

/-- Quadratic identity $A_n \cdot A_n = n I$ for `PaperLib.Matrix.huangBlockMatrix n`. -/
theorem huangBlockMatrix_mul_self (n : ℕ) :
    huangBlockMatrix n * huangBlockMatrix n = (n : ℝ) • 1 := by
  induction n with
  | zero => simp [huangBlockMatrix_zero]
  | succ n ih =>
    let e := (huangBlockEquiv n).symm
    have hsub : huangBlockMatrix (n + 1) * huangBlockMatrix (n + 1) =
        ((Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n)) *
          (Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n))).submatrix e e := by
      rw [huangBlockMatrix_succ]
      exact (submatrix_mul (Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n))
        (Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n)) e e e
        e.bijective).symm
    have hblk :
        Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n) *
          Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n) =
        ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n))
          (Fin (2 ^ n) ⊕ Fin (2 ^ n)) ℝ) := by
      rw [fromBlocks_multiply]
      simp only [mul_one, one_mul, mul_neg, neg_mul, neg_neg, add_neg_cancel, ih]
      have h1 : (n : ℝ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) + 1 =
          ((n + 1 : ℕ) : ℝ) • 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have h2 : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) + (n : ℝ) • 1 =
          ((n + 1 : ℕ) : ℝ) • 1 := by
        rw [add_comm, h1]
      rw [h1, h2]
      ext u v
      cases u <;> cases v <;> simp [Matrix.one_apply]
    rw [hsub, hblk]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]

/-- Quadratic identity $A_n^2 = n I$ for `PaperLib.Matrix.huangBlockMatrix n`. -/
@[simp, grind =]
theorem huangBlockMatrix_sq (n : ℕ) : huangBlockMatrix n ^ 2 = (n : ℝ) • 1 := by
  rw [sq, huangBlockMatrix_mul_self]

/-- Quadratic identity $A_n \cdot A_n = n I$ for `PaperLib.Matrix.huangMatrix n`. -/
theorem huangMatrix_mul_self (n : ℕ) : huangMatrix n * huangMatrix n = (n : ℝ) • 1 := by
  rw [huangMatrix_eq_submatrix_huangBlockMatrix]
  have h := submatrix_mul (huangBlockMatrix n) (huangBlockMatrix n) (huangCubeEquiv n)
    (huangCubeEquiv n) (huangCubeEquiv n) (huangCubeEquiv n).bijective
  rw [← h, huangBlockMatrix_mul_self]
  ext x y
  simp [Matrix.one_apply, (huangCubeEquiv n).injective.eq_iff]

/-- Quadratic identity $A_n^2 = n I$ for `PaperLib.Matrix.huangMatrix n`. -/
@[simp, grind =]
theorem huangMatrix_sq (n : ℕ) : huangMatrix n ^ 2 = (n : ℝ) • 1 := by
  rw [sq, huangMatrix_mul_self]

/-- Every matrix `PaperLib.Matrix.huangBlockMatrix n` has zero trace. -/
@[simp, grind =]
theorem trace_huangBlockMatrix (n : ℕ) : (huangBlockMatrix n).trace = 0 := by
  induction n with
  | zero => simp [huangBlockMatrix_zero]
  | succ n _ =>
    rw [huangBlockMatrix_succ, trace]
    have hsum := Equiv.sum_comp (huangBlockEquiv n).symm
      (fun u ↦ Matrix.fromBlocks (huangBlockMatrix n) 1 1 (-huangBlockMatrix n) u u)
    simpa [trace, Fintype.sum_sum_type] using hsum

/-- Every matrix `PaperLib.Matrix.huangMatrix n` has zero trace. -/
@[simp, grind =]
theorem trace_huangMatrix (n : ℕ) : (huangMatrix n).trace = 0 := by
  rw [huangMatrix_eq_submatrix_huangBlockMatrix, trace]
  have hsum : (∑ x : Fin n → Bool, huangBlockMatrix n (huangCubeEquiv n x) (huangCubeEquiv n x)) =
      (huangBlockMatrix n).trace :=
    Equiv.sum_comp (huangCubeEquiv n) (fun i ↦ huangBlockMatrix n i i)
  simpa only [diag_apply, submatrix_apply, trace_huangBlockMatrix] using hsum

/-- Every entry of `PaperLib.Matrix.huangMatrix n` lies in $\{-1, 0, 1\}$. -/
theorem huangMatrix_apply_mem (n : ℕ) (x y : Fin n → Bool) :
    huangMatrix n x y ∈ ({-1, 0, 1} : Set ℝ) := by
  induction n with
  | zero => simp [huangMatrix_zero]
  | succ n ih =>
    obtain ⟨u, rfl⟩ := (PaperLib.SimpleGraph.splitBoolCube n).symm.surjective x
    obtain ⟨v, rfl⟩ := (PaperLib.SimpleGraph.splitBoolCube n).symm.surjective y
    rw [huangMatrix_succ_apply_symm]
    cases u with
    | inl x' =>
      cases v with
      | inl y' => exact ih x' y'
      | inr y' => by_cases h : x' = y' <;> simp [h]
    | inr x' =>
      cases v with
      | inl y' => by_cases h : x' = y' <;> simp [h]
      | inr y' =>
        have hmem := ih x' y'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        rcases hmem with h | h | h
        · right; right; simp [h]
        · right; left; simp [h]
        · left; simp [h]

/-- Entrywise absolute value of `PaperLib.Matrix.huangMatrix n` equals the real adjacency matrix
of `SimpleGraph.hypercubeGraph n`. -/
@[simp, grind =]
theorem abs_huangMatrix_apply (n : ℕ) (x y : Fin n → Bool) :
    |huangMatrix n x y| = (_root_.SimpleGraph.hypercubeGraph n).adjMatrix ℝ x y := by
  induction n with
  | zero =>
    rw [huangMatrix_zero, _root_.SimpleGraph.adjMatrix_apply]
    simp [_root_.SimpleGraph.hypercubeGraph_eq_hammingGraph]
  | succ n ih =>
    obtain ⟨u, rfl⟩ := (PaperLib.SimpleGraph.splitBoolCube n).symm.surjective x
    obtain ⟨v, rfl⟩ := (PaperLib.SimpleGraph.splitBoolCube n).symm.surjective y
    have hadj := PaperLib.SimpleGraph.hypercubeGraph_succ_adj_symm_splitBoolCube u v
    rw [huangMatrix_succ_apply_symm, _root_.SimpleGraph.adjMatrix_apply]
    cases u with
    | inl x' =>
      cases v with
      | inl y' =>
        rw [ite_congr (propext hadj) (fun _ ↦ rfl) (fun _ ↦ rfl)]
        simpa only [fromBlocks_apply₁₁, _root_.SimpleGraph.adjMatrix_apply] using ih x' y'
      | inr y' =>
        rw [ite_congr (propext hadj) (fun _ ↦ rfl) (fun _ ↦ rfl)]
        by_cases h : x' = y' <;>
          simp only [fromBlocks_apply₁₂, Matrix.one_apply, h, ↓reduceIte, abs_one, abs_zero]
    | inr x' =>
      cases v with
      | inl y' =>
        rw [ite_congr (propext hadj) (fun _ ↦ rfl) (fun _ ↦ rfl)]
        by_cases h : x' = y' <;>
          simp only [fromBlocks_apply₂₁, Matrix.one_apply, h, ↓reduceIte, abs_one, abs_zero]
      | inr y' =>
        rw [ite_congr (propext hadj) (fun _ ↦ rfl) (fun _ ↦ rfl)]
        simpa only [fromBlocks_apply₂₂, Matrix.neg_apply, abs_neg,
          _root_.SimpleGraph.adjMatrix_apply] using ih x' y'

/-- Whenever `x` and `y` are non-adjacent in `SimpleGraph.hypercubeGraph n`,
`PaperLib.Matrix.huangMatrix n x y = 0`. -/
theorem huangMatrix_apply_eq_zero_of_not_adj {n : ℕ} {x y : Fin n → Bool}
    (hxy : ¬ (_root_.SimpleGraph.hypercubeGraph n).Adj x y) :
    huangMatrix n x y = 0 := by
  rw [← abs_eq_zero, abs_huangMatrix_apply, _root_.SimpleGraph.adjMatrix_apply]
  simp only [hxy, ↓reduceIte]

/-! ### 3. Exact Spectrum and Multiplicities of Involutive Zero-Trace Matrices -/

section InvolutiveSpectrum

private lemma eigenvalues₀_eq_or_neg_of_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ} (hsq : A * A = (c ^ 2) • 1)
    (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k = c ∨ hA.eigenvalues₀ k = -c := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i : V := e k
  have hk : hA.eigenvalues i = hA.eigenvalues₀ k := by
    change hA.eigenvalues₀ (e.symm (e k)) = hA.eigenvalues₀ k
    rw [Equiv.symm_apply_apply]
  let v : V → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have hAv : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have hAAv : (A * A) *ᵥ v = (hA.eigenvalues i ^ 2) • v := by
    rw [← mulVec_mulVec, hAv, mulVec_smul, hAv, smul_smul, sq]
  rw [hsq, smul_mulVec, one_mulVec] at hAAv
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hv_ne
  have heq : c ^ 2 * v u = hA.eigenvalues i ^ 2 * v u := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAAv u
  have hsq_eq : hA.eigenvalues i ^ 2 = c ^ 2 := mul_right_cancel₀ hu heq.symm
  rw [← hk]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq

private lemma card_filter_lt_fin {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter (fun r : Fin N ↦ r.val < m)).card = m := by
  have heq : Finset.univ.filter (fun r : Fin N ↦ r.val < m) =
      Finset.univ.map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_filter_eigenvalues₀_eq_of_mul_self_and_trace {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hcard : Fintype.card V = 2 * m) (hsq : A * A = (c ^ 2) • 1) (htr : A.trace = 0) :
    (Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ hA.eigenvalues₀ k = c)).card = m := by
  set P := Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ hA.eigenvalues₀ k = c)
  set Q := Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ ¬ hA.eigenvalues₀ k = c)
  have hPQ_card : P.card + Q.card = 2 * m := by
    have h := Finset.card_filter_add_card_filter_not (fun k : Fin (Fintype.card V) ↦
      hA.eigenvalues₀ k = c) (s := Finset.univ)
    simpa only [Finset.card_univ, Fintype.card_fin, hcard] using h
  have hQ_val : ∀ k ∈ Q, hA.eigenvalues₀ k = -c := fun k hk ↦
    (eigenvalues₀_eq_or_neg_of_mul_self hA hsq k).resolve_left (Finset.mem_filter.mp hk).2
  have hsum₀ : ∑ k : Fin (Fintype.card V), hA.eigenvalues₀ k = 0 := by
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have htr_sum : A.trace = ∑ i : V, hA.eigenvalues i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_eq_sum_eigenvalues
    have heq : (∑ i : V, hA.eigenvalues i) = ∑ k, hA.eigenvalues₀ k := by
      change (∑ i : V, hA.eigenvalues₀ (e.symm i)) = ∑ k, hA.eigenvalues₀ k
      exact Equiv.sum_comp e.symm hA.eigenvalues₀
    linarith
  have hsplit : (∑ k : Fin (Fintype.card V), hA.eigenvalues₀ k) =
      (P.card : ℝ) * c + (Q.card : ℝ) * (-c) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ hA.eigenvalues₀ k = c)]
    have h1 : ∑ k ∈ P, hA.eigenvalues₀ k = (P.card : ℝ) * c := by
      rw [Finset.sum_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2), Finset.sum_const,
        nsmul_eq_mul]
    have h2 : ∑ k ∈ Q, hA.eigenvalues₀ k = (Q.card : ℝ) * (-c) := by
      rw [Finset.sum_congr rfl hQ_val, Finset.sum_const, nsmul_eq_mul]
    exact congrArg₂ (· + ·) h1 h2
  have hdiff : ((P.card : ℝ) - (Q.card : ℝ)) * c = 0 := by linarith
  have hPQ_real : (P.card : ℝ) = (Q.card : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hc.ne')
  have hPQ_nat : P.card = Q.card := Nat.cast_injective hPQ_real
  omega

private lemma eigenvalues₀_eq_ite_of_mul_self_and_trace {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hcard : Fintype.card V = 2 * m) (hsq : A * A = (c ^ 2) • 1) (htr : A.trace = 0)
    (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k = if k.val < m then c else -c := by
  set P := Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ hA.eigenvalues₀ j = c)
  have hP_card : P.card = m :=
    card_filter_eigenvalues₀_eq_of_mul_self_and_trace hA hc hcard hsq htr
  have h_lt : ∀ j : Fin (Fintype.card V), j.val < m → j ∈ P := by
    intro j hj
    by_contra hj_not
    have hj_neg : hA.eigenvalues₀ j = -c :=
      (eigenvalues₀_eq_or_neg_of_mul_self hA hsq j).resolve_left
        (fun h ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    have hsub : P ⊆ Finset.univ.filter (fun r : Fin (Fintype.card V) ↦ r.val < j.val) := by
      intro r hr
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ r, ?_⟩
      by_contra hge
      have hjr : j ≤ r := Fin.le_def.mpr (Nat.le_of_not_lt hge)
      have hle := hA.eigenvalues₀_antitone hjr
      rw [(Finset.mem_filter.mp hr).2, hj_neg] at hle
      linarith
    have hlt_card :
        (Finset.univ.filter (fun r : Fin (Fintype.card V) ↦ r.val < j.val)).card = j.val :=
      card_filter_lt_fin j.isLt.le
    have hle_card := (Finset.card_le_card hsub).trans_eq hlt_card
    omega
  split_ifs with hk
  · exact (Finset.mem_filter.mp (h_lt k hk)).2
  · have hInit_sub : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.val < m) ⊆ P :=
      fun j hj ↦ h_lt j (Finset.mem_filter.mp hj).2
    have hInit_card :
        (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.val < m)).card = m :=
      card_filter_lt_fin (by omega)
    have hP_eq : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.val < m) = P :=
      Finset.eq_of_subset_of_card_le hInit_sub (by omega)
    have hk_not : k ∉ P := by
      rw [← hP_eq, Finset.mem_filter]
      exact fun h ↦ hk h.2
    exact (eigenvalues₀_eq_or_neg_of_mul_self hA hsq k).resolve_left
      (fun h ↦ hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))

private lemma charpoly_eq_of_eigenvalues₀_ite {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ} {m : ℕ}
    (hcard : Fintype.card V = 2 * m)
    (heig : ∀ k : Fin (Fintype.card V), hA.eigenvalues₀ k = if k.val < m then c else -c) :
    A.charpoly =
      (Polynomial.X - Polynomial.C c) ^ m * (Polynomial.X + Polynomial.C c) ^ m := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hcp : A.charpoly = ∏ i : V, (Polynomial.X - Polynomial.C (hA.eigenvalues i)) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.charpoly_eq
  rw [hcp]
  have hprod : (∏ i : V, (Polynomial.X - Polynomial.C (hA.eigenvalues i))) =
      ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hA.eigenvalues₀ k)) := by
    change (∏ i : V, (Polynomial.X - Polynomial.C (hA.eigenvalues₀ (e.symm i)))) = _
    exact Equiv.prod_comp e.symm (fun k ↦ Polynomial.X - Polynomial.C (hA.eigenvalues₀ k))
  rw [hprod]
  let f : Fin (2 * m) ≃ Fin (Fintype.card V) := finCongr hcard.symm
  rw [← Equiv.prod_comp f]
  have hsplit : 2 * m = m + m := two_mul m
  let g : (Fin m ⊕ Fin m) ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr hsplit.symm)
  rw [← Equiv.prod_comp g, Fintype.prod_sum_type]
  have hleft : (∏ i : Fin m,
      (Polynomial.X - Polynomial.C (hA.eigenvalues₀ (f (g (Sum.inl i)))))) =
      (Polynomial.X - Polynomial.C c) ^ m := by
    have hcongr : ∀ i : Fin m,
        Polynomial.X - Polynomial.C (hA.eigenvalues₀ (f (g (Sum.inl i)))) =
          Polynomial.X - Polynomial.C c := fun i ↦ by
      rw [heig]
      have hval : (f (g (Sum.inl i))).val < m := by simp [f, g]
      simp [hval]
    simp [hcongr]
  have hright : (∏ i : Fin m,
      (Polynomial.X - Polynomial.C (hA.eigenvalues₀ (f (g (Sum.inr i)))))) =
      (Polynomial.X + Polynomial.C c) ^ m := by
    have hcongr : ∀ i : Fin m,
        Polynomial.X - Polynomial.C (hA.eigenvalues₀ (f (g (Sum.inr i)))) =
          Polynomial.X + Polynomial.C c := fun i ↦ by
      rw [heig]
      have hval : ¬ (f (g (Sum.inr i))).val < m := by
        have hv : (f (g (Sum.inr i))).val = m + i.val := by
          simp only [f, g, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega
      simp [hval, sub_neg_eq_add]
    simp [hcongr]
  rw [hleft, hright]

/-- For every $n \ge 1$, the nonincreasing sorted eigenvalues of
`PaperLib.Matrix.huangBlockMatrix n` are $\sqrt{n}$ on the first $2^{n-1}$ indices and
$-\sqrt{n}$ on the remaining $2^{n-1}$ indices. -/
theorem eigenvalues₀_huangBlockMatrix {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (Fintype.card (Fin (2 ^ n)))) :
    (isHermitian_huangBlockMatrix n).eigenvalues₀ k =
      if k.val < 2 ^ (n - 1) then Real.sqrt n else -Real.sqrt n := by
  have hc : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hcard : Fintype.card (Fin (2 ^ n)) = 2 * 2 ^ (n - 1) := by
    rw [Fintype.card_fin]
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hsq : huangBlockMatrix n * huangBlockMatrix n = (Real.sqrt n ^ 2) • 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), huangBlockMatrix_mul_self]
  exact eigenvalues₀_eq_ite_of_mul_self_and_trace (isHermitian_huangBlockMatrix n) hc hcard hsq
    (trace_huangBlockMatrix n) k

/-- For every $n \ge 1$, the nonincreasing sorted eigenvalues of `PaperLib.Matrix.huangMatrix n` are
$\sqrt{n}$ on the first $2^{n-1}$ indices and $-\sqrt{n}$ on the remaining $2^{n-1}$ indices. -/
theorem eigenvalues₀_huangMatrix {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (Fintype.card (Fin n → Bool))) :
    (isHermitian_huangMatrix n).eigenvalues₀ k =
      if k.val < 2 ^ (n - 1) then Real.sqrt n else -Real.sqrt n := by
  have hc : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hcard : Fintype.card (Fin n → Bool) = 2 * 2 ^ (n - 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hsq : huangMatrix n * huangMatrix n = (Real.sqrt n ^ 2) • 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), huangMatrix_mul_self]
  exact eigenvalues₀_eq_ite_of_mul_self_and_trace (isHermitian_huangMatrix n) hc hcard hsq
    (trace_huangMatrix n) k

/-- Characteristic polynomial of `PaperLib.Matrix.huangBlockMatrix n` for $n \ge 1$:
$(X - \sqrt{n})^{2^{n-1}} (X + \sqrt{n})^{2^{n-1}}$. -/
theorem charpoly_huangBlockMatrix {n : ℕ} (hn : 1 ≤ n) :
    (huangBlockMatrix n).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt n)) ^ (2 ^ (n - 1)) *
        (Polynomial.X + Polynomial.C (Real.sqrt n)) ^ (2 ^ (n - 1)) := by
  have hcard : Fintype.card (Fin (2 ^ n)) = 2 * 2 ^ (n - 1) := by
    rw [Fintype.card_fin]
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  exact charpoly_eq_of_eigenvalues₀_ite (isHermitian_huangBlockMatrix n) hcard
    (eigenvalues₀_huangBlockMatrix hn)

/-- Characteristic polynomial of `PaperLib.Matrix.huangMatrix n` for $n \ge 1$:
$(X - \sqrt{n})^{2^{n-1}} (X + \sqrt{n})^{2^{n-1}}$. -/
theorem charpoly_huangMatrix {n : ℕ} (hn : 1 ≤ n) :
    (huangMatrix n).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt n)) ^ (2 ^ (n - 1)) *
        (Polynomial.X + Polynomial.C (Real.sqrt n)) ^ (2 ^ (n - 1)) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 * 2 ^ (n - 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  exact charpoly_eq_of_eigenvalues₀_ite (isHermitian_huangMatrix n) hcard
    (eigenvalues₀_huangMatrix hn)

private lemma count_roots_mul_pow_sub_add {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Multiset.count c
        (((Polynomial.X - Polynomial.C c) ^ m * (Polynomial.X + Polynomial.C c) ^ m).roots) = m ∧
      Multiset.count (-c)
        (((Polynomial.X - Polynomial.C c) ^ m * (Polynomial.X + Polynomial.C c) ^ m).roots) =
          m := by
  have hpos : Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) := by
    rw [map_neg, sub_neg_eq_add]
  have hmul_ne : (Polynomial.X - Polynomial.C c) ^ m *
      (Polynomial.X - Polynomial.C (-c)) ^ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  rw [hpos, Polynomial.roots_mul hmul_ne, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  have hne1 : -c ≠ c := by linarith
  have hne2 : c ≠ -c := hne1.symm
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one,
    Multiset.count_eq_zero_of_notMem (Multiset.mem_singleton.not.mpr hne2),
    Multiset.count_eq_zero_of_notMem (Multiset.mem_singleton.not.mpr hne1), mul_zero, add_zero,
    zero_add, and_self]

/-- For $n \ge 1$, the eigenvalue $\sqrt{n}$ of `PaperLib.Matrix.huangBlockMatrix n` has algebraic
multiplicity $2^{n-1}$. -/
theorem count_roots_charpoly_huangBlockMatrix_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Multiset.count (Real.sqrt n) (huangBlockMatrix n).charpoly.roots = 2 ^ (n - 1) := by
  rw [charpoly_huangBlockMatrix hn]
  exact (count_roots_mul_pow_sub_add (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) _).1

/-- For $n \ge 1$, the eigenvalue $-\sqrt{n}$ of `PaperLib.Matrix.huangBlockMatrix n` has algebraic
multiplicity $2^{n-1}$. -/
theorem count_roots_charpoly_huangBlockMatrix_neg_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Multiset.count (-Real.sqrt n) (huangBlockMatrix n).charpoly.roots = 2 ^ (n - 1) := by
  rw [charpoly_huangBlockMatrix hn]
  exact (count_roots_mul_pow_sub_add (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) _).2

/-- For $n \ge 1$, the eigenvalue $\sqrt{n}$ of `PaperLib.Matrix.huangMatrix n` has algebraic
multiplicity $2^{n-1}$. -/
theorem count_roots_charpoly_huangMatrix_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Multiset.count (Real.sqrt n) (huangMatrix n).charpoly.roots = 2 ^ (n - 1) := by
  rw [charpoly_huangMatrix hn]
  exact (count_roots_mul_pow_sub_add (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) _).1

/-- For $n \ge 1$, the eigenvalue $-\sqrt{n}$ of `PaperLib.Matrix.huangMatrix n` has algebraic
multiplicity $2^{n-1}$. -/
theorem count_roots_charpoly_huangMatrix_neg_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Multiset.count (-Real.sqrt n) (huangMatrix n).charpoly.roots = 2 ^ (n - 1) := by
  rw [charpoly_huangMatrix hn]
  exact (count_roots_mul_pow_sub_add (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) _).2

end InvolutiveSpectrum

end PaperLib.Matrix
