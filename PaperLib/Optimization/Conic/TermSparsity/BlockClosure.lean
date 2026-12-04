module

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Partition.Finpartition

/-!
# Symmetric Binary Matrices, Transitive Block Closures, and Finpartitions

Foundational theory of adjacency relations, transitive block closures, partition block matrices,
positive semidefiniteness via block outer-product decompositions and the Schur product theorem,
and graph-connectivity bridges for term-sparsity sum-of-squares hierarchies. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.adjRel`: adjacency relation `B i j = 1` of a matrix `B`.
- `PaperLib.Matrix.blockClosure`: transitive block closure of a matrix `B`, taking value `1` on
  `Relation.TransGen (PaperLib.Matrix.adjRel B)` and `0` elsewhere.
- `PaperLib.Matrix.blockMatrixOfFinpartition`: `{0, 1}` block-diagonal indicator matrix
  associated with a finite partition `P : Finpartition (Finset.univ : Finset ι)`.
- `PaperLib.Matrix.finpartitionOfBlockClosure`: finite partition of `Finset.univ` induced by the
  equivalence classes of `Relation.TransGen (PaperLib.Matrix.adjRel B)`.
- `PaperLib.Matrix.adjSimpleGraph`: simple adjacency graph joining distinct `i ≠ j` with
  `B i j = 1`.

## Main results

- **Adjacency relation and block closure API**: `PaperLib.Matrix.adjRel_def`,
  `PaperLib.Matrix.adjRel_iff`, `PaperLib.Matrix.blockClosure_def`,
  `PaperLib.Matrix.blockClosure_apply`, `PaperLib.Matrix.blockClosure_apply_eq_one_iff`,
  `PaperLib.Matrix.blockClosure_apply_eq_zero_iff`, `PaperLib.Matrix.isBinaryMatrix_blockClosure`,
  `PaperLib.Matrix.isSymm_blockClosure`, `PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one`,
  `PaperLib.Matrix.le_blockClosure`, `PaperLib.Matrix.hadamard_blockClosure_left`,
  `PaperLib.Matrix.blockClosure_hadamard_self`, `PaperLib.Matrix.blockClosure_blockClosure`,
  `PaperLib.Matrix.blockClosure_mono`, `PaperLib.Matrix.blockClosure_le_blockClosure`,
  `PaperLib.Matrix.blockClosure_le_blockClosure_of_le`,
  `PaperLib.Matrix.blockClosure_eq_of_isBinaryMatrix_trans`,
  `PaperLib.Matrix.isEquiv_transGen_adjRel`, `PaperLib.Matrix.isEquiv_reflTransGen_adjRel`,
  `PaperLib.Matrix.transGen_adjRel_self_of_exists`,
  `PaperLib.Matrix.isEquiv_transGen_adjRel_active`.
- **Finpartition block matrices**: `PaperLib.Matrix.blockMatrixOfFinpartition_def`,
  `PaperLib.Matrix.blockMatrixOfFinpartition_apply`,
  `PaperLib.Matrix.blockMatrixOfFinpartition_apply_eq_one_iff`,
  `PaperLib.Matrix.blockMatrixOfFinpartition_apply_eq_zero_iff`,
  `PaperLib.Matrix.isBinaryMatrix_blockMatrixOfFinpartition`,
  `PaperLib.Matrix.isSymm_blockMatrixOfFinpartition`,
  `PaperLib.Matrix.diag_blockMatrixOfFinpartition`,
  `PaperLib.Matrix.blockClosure_blockMatrixOfFinpartition`,
  `PaperLib.Matrix.blockMatrixOfFinpartition_le_of_le`,
  `PaperLib.Matrix.hadamard_blockMatrixOfFinpartition_eq_left`.
- **Positive semidefiniteness and Hadamard preservation**:
  `PaperLib.Matrix.blockMatrixOfFinpartition_eq_sum_vecMulVec`,
  `PaperLib.Matrix.posSemidef_blockMatrixOfFinpartition`,
  `PaperLib.Matrix.blockClosure_eq_sum_vecMulVec`,
  `PaperLib.Matrix.dotProduct_mulVec_blockClosure`, `PaperLib.Matrix.posSemidef_blockClosure`,
  `PaperLib.Matrix.posSemidef_hadamard_blockClosure`,
  `PaperLib.Matrix.posSemidef_hadamard_blockMatrixOfFinpartition`,
  `PaperLib.Matrix.posSemidef_hadamard_blockMatrixOfFinpartition_of_le`.
- **Partition extraction and `SimpleGraph` bridge**:
  `PaperLib.Matrix.finpartitionOfBlockClosure_def`,
  `PaperLib.Matrix.mem_part_finpartitionOfBlockClosure_iff`,
  `PaperLib.Matrix.blockMatrixOfFinpartition_finpartitionOfBlockClosure`,
  `PaperLib.Matrix.adjSimpleGraph_adj`, `PaperLib.Matrix.transGen_adjRel_iff_reachable`,
  `PaperLib.Matrix.transGen_adjRel_iff_reachable_of_diag_eq_one`.
- **Non-vacuity and sharpness witnesses**:
  `PaperLib.Matrix.exists_blockClosure_finFive_example`,
  `PaperLib.Matrix.exists_isSymm_isBinaryMatrix_blockClosure_ne_finThree`,
  `PaperLib.Matrix.exists_not_isSymm_blockClosure_finTwo`,
  `PaperLib.Matrix.exists_isSymm_zero_diag_blockClosure_ne_finTwo`.

## References

- J. Wang, V. Magron, and J. B. Lasserre, *TSSOS: A Moment-SOS Hierarchy That Exploits Term
  Sparsity*, SIAM Journal on Optimization (2021), DOI: `10.1137/19m1307871`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College Press
  (2009), DOI: `10.1142/p665`.
- P. A. Parrilo, *Semidefinite programming relaxations for semialgebraic problems*, Mathematical
  Programming 96 (2003), 293–320, DOI: `10.1007/s10107-003-0387-5`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press (2012),
  DOI: `10.1017/cbo9781139020411`.
-/

public section

open _root_.Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### Adjacency relations and transitive block closures -/

section BlockClosureCore

variable {ι R : Type*}

/-- The adjacency relation `R_B` of a matrix `B : Matrix ι ι R`, relating `i` and `j` iff
`B i j = 1`. -/
@[expose]
def adjRel [One R] (B : Matrix ι ι R) (i j : ι) : Prop :=
  B i j = 1

/-- Definitional equality for `PaperLib.Matrix.adjRel`. -/
lemma adjRel_def [One R] (B : Matrix ι ι R) (i j : ι) :
    adjRel B i j = (B i j = 1) := rfl

@[simp, grind =]
lemma adjRel_iff [One R] (B : Matrix ι ι R) (i j : ι) :
    adjRel B i j ↔ B i j = 1 := Iff.rfl

private lemma stdSymm_adjRel [One R] {B : Matrix ι ι R} (hsym : B.IsSymm) :
    Std.Symm (adjRel B) :=
  ⟨fun i j hij ↦ by simpa [adjRel, hsym.apply j i] using hij⟩

/-- The transitive block closure of a matrix `B : Matrix ι ι R`, whose `(i, j)` entry is `1` if
`(i, j)` lies in the transitive closure of `adjRel B` and `0` otherwise. -/
noncomputable def blockClosure [Zero R] [One R] (B : Matrix ι ι R) : Matrix ι ι R := by
  classical exact Matrix.of fun i j ↦ if Relation.TransGen (adjRel B) i j then 1 else 0

/-- Definitional equality for `PaperLib.Matrix.blockClosure`. -/
lemma blockClosure_def [Zero R] [One R] (B : Matrix ι ι R) :
    blockClosure B =
      by classical exact Matrix.of fun i j ↦ if Relation.TransGen (adjRel B) i j then 1 else 0 := by
  rfl

/-- Entry `(i, j)` of `blockClosure B` is `1` if `Relation.TransGen (adjRel B) i j` and `0`
otherwise. -/
@[grind =]
lemma blockClosure_apply [Zero R] [One R] (B : Matrix ι ι R) (i j : ι) :
    blockClosure B i j =
      by classical exact if Relation.TransGen (adjRel B) i j then 1 else 0 := by rfl

/-- When `1 ≠ 0` in `R`, entry `(i, j)` of `blockClosure B` equals `1` if and only if
`Relation.TransGen (adjRel B) i j` holds. -/
theorem blockClosure_apply_eq_one_iff [Zero R] [One R] [NeZero (1 : R)]
    (B : Matrix ι ι R) (i j : ι) :
    blockClosure B i j = 1 ↔ Relation.TransGen (adjRel B) i j := by
  classical
  simp only [blockClosure_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (NeZero.ne (1 : R)).symm h

/-- When `1 ≠ 0` in `R`, entry `(i, j)` of `blockClosure B` equals `0` if and only if
`¬ Relation.TransGen (adjRel B) i j`. -/
theorem blockClosure_apply_eq_zero_iff [Zero R] [One R] [NeZero (1 : R)]
    (B : Matrix ι ι R) (i j : ι) :
    blockClosure B i j = 0 ↔ ¬ Relation.TransGen (adjRel B) i j := by
  classical
  simp only [blockClosure_apply]
  split_ifs with h
  · exact iff_of_false (NeZero.ne (1 : R)) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The block closure of any matrix is binary (`{0, 1}`-valued). -/
theorem isBinaryMatrix_blockClosure [Zero R] [One R] (B : Matrix ι ι R) :
    PaperLib.UnitCommitment.IsBinaryMatrix (blockClosure B) := by
  intro i j
  classical
  simp only [blockClosure_apply]
  split_ifs <;> simp

/-- The block closure of a symmetric matrix is symmetric. -/
theorem isSymm_blockClosure [Zero R] [One R] {B : Matrix ι ι R} (hsym : B.IsSymm) :
    (blockClosure B).IsSymm := by
  ext i j
  classical
  have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
  simp only [transpose_apply, blockClosure_apply]
  rw [Std.Symm.iff (r := Relation.TransGen (adjRel B)) j i]

/-- Every `1`-entry of `B` remains `1` in `blockClosure B`. -/
theorem apply_eq_one_blockClosure_of_eq_one [Zero R] [One R] {B : Matrix ι ι R} {i j : ι}
    (h : B i j = 1) : blockClosure B i j = 1 := by
  classical
  have htr : Relation.TransGen (adjRel B) i j := Relation.TransGen.single ((adjRel_iff B i j).mpr h)
  simp [blockClosure_apply, htr]

/-- Every binary matrix is bounded entrywise above by its block closure. -/
theorem le_blockClosure [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {B : Matrix ι ι R} (hbin : PaperLib.UnitCommitment.IsBinaryMatrix B) (i j : ι) :
    B i j ≤ blockClosure B i j := by
  rcases hbin i j with h0 | h1
  · rw [h0]
    rcases isBinaryMatrix_blockClosure B i j with hb0 | hb1
    · rw [hb0]
    · rw [hb1]; exact zero_le_one
  · rw [h1, apply_eq_one_blockClosure_of_eq_one h1]

/-- Hadamard multiplication on the right by `blockClosure B` fixes any binary matrix `B`. -/
theorem hadamard_blockClosure_left [MulZeroOneClass R] {B : Matrix ι ι R}
    (hbin : PaperLib.UnitCommitment.IsBinaryMatrix B) : B ⊙ blockClosure B = B := by
  ext i j
  rcases hbin i j with h0 | h1
  · simp [hadamard_apply, h0]
  · rw [hadamard_apply, h1, apply_eq_one_blockClosure_of_eq_one h1, mul_one]

/-- Hadamard multiplication on the left by `blockClosure B` fixes any binary matrix `B`. -/
theorem blockClosure_hadamard_self [MulZeroOneClass R] {B : Matrix ι ι R}
    (hbin : PaperLib.UnitCommitment.IsBinaryMatrix B) : blockClosure B ⊙ B = B := by
  ext i j
  rcases hbin i j with h0 | h1
  · simp [hadamard_apply, h0]
  · rw [hadamard_apply, h1, apply_eq_one_blockClosure_of_eq_one h1, mul_one]

/-- Taking the block closure is idempotent: `blockClosure (blockClosure B) = blockClosure B`. -/
theorem blockClosure_blockClosure [Zero R] [One R] (B : Matrix ι ι R) :
    blockClosure (blockClosure B) = blockClosure B := by
  ext i j
  classical
  by_cases h01 : (0 : R) = 1
  · simp only [blockClosure_apply]
    split_ifs <;> simp [h01]
  · have hadj : adjRel (blockClosure B) = Relation.TransGen (adjRel B) := by
      ext a b
      simp only [adjRel_iff, blockClosure_apply]
      constructor
      · intro h
        split_ifs at h with hab
        · exact hab
        · exact False.elim (h01 h)
      · intro hab
        simp [hab]
    simp only [blockClosure_apply, hadj, Relation.transGen_eq_self]

/-- Block closure preserves support inclusion: if every `1`-entry of `A` is `1` in `B`, then
every `1`-entry of `blockClosure A` is `1` in `blockClosure B`. -/
theorem blockClosure_mono [Zero R] [One R] {A B : Matrix ι ι R}
    (hAB : ∀ i j, A i j = 1 → B i j = 1) (i j : ι) (hA : blockClosure A i j = 1) :
    blockClosure B i j = 1 := by
  classical
  by_cases h01 : (0 : R) = 1
  · simp only [blockClosure_apply]
    split_ifs <;> simp [h01]
  · simp only [blockClosure_apply] at hA ⊢
    split_ifs at hA with hta
    · have htb : Relation.TransGen (adjRel B) i j :=
        Relation.TransGen.mono (fun a b hab ↦ hAB a b hab) i j hta
      simp [htb]
    · exact False.elim (h01 hA)

/-- Entrywise `≤` monotonicity of `blockClosure` under support inclusion. -/
theorem blockClosure_le_blockClosure [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {A B : Matrix ι ι R} (hAB : ∀ i j, A i j = 1 → B i j = 1) (i j : ι) :
    blockClosure A i j ≤ blockClosure B i j := by
  rcases isBinaryMatrix_blockClosure A i j with h0 | h1
  · rw [h0]
    rcases isBinaryMatrix_blockClosure B i j with hb0 | hb1
    · rw [hb0]
    · rw [hb1]; exact zero_le_one
  · rw [h1, blockClosure_mono hAB i j h1]

/-- Entrywise monotonicity of `blockClosure` when `A ≤ B` entrywise and `B` is binary with
`1 ≠ 0`. -/
theorem blockClosure_le_blockClosure_of_le [Zero R] [One R] [PartialOrder R] [ZeroLEOneClass R]
    [NeZero (1 : R)] {A B : Matrix ι ι R} (hbinB : PaperLib.UnitCommitment.IsBinaryMatrix B)
    (hle : ∀ i j, A i j ≤ B i j) (i j : ι) :
    blockClosure A i j ≤ blockClosure B i j := by
  refine blockClosure_le_blockClosure (fun a b ha ↦ ?_) i j
  rcases hbinB a b with hb0 | hb1
  · exfalso
    have h10 : (1 : R) ≤ 0 := by simpa [ha, hb0] using hle a b
    exact (NeZero.ne (1 : R)) (le_antisymm zero_le_one h10).symm
  · exact hb1

/-- A binary matrix whose adjacency relation is already transitive equals its own block
closure. -/
theorem blockClosure_eq_of_isBinaryMatrix_trans [Zero R] [One R] {B : Matrix ι ι R}
    (hbin : PaperLib.UnitCommitment.IsBinaryMatrix B)
    (htrans : ∀ i j k, B i j = 1 → B j k = 1 → B i k = 1) :
    blockClosure B = B := by
  ext i j
  classical
  by_cases h01 : (0 : R) = 1
  · rcases hbin i j with h0 | h1
    · simp only [blockClosure_apply, h0]; split_ifs <;> simp [h01]
    · simp only [blockClosure_apply, h1]; split_ifs <;> simp [h01]
  · have : IsTrans ι (adjRel B) := ⟨htrans⟩
    have htr : Relation.TransGen (adjRel B) = adjRel B := Relation.transGen_eq_self
    rcases hbin i j with h0 | h1
    · simp only [blockClosure_apply, htr, adjRel_iff, h0]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h01
    · rw [h1]
      exact apply_eq_one_blockClosure_of_eq_one h1

/-- For a symmetric matrix `B` with `1` everywhere on the diagonal, `Relation.TransGen (adjRel B)`
is an equivalence relation on `ι`. -/
theorem isEquiv_transGen_adjRel [One R] {B : Matrix ι ι R} (hsym : B.IsSymm)
    (hdiag : ∀ i, B i i = 1) : Equivalence (Relation.TransGen (adjRel B)) where
  refl i := Relation.TransGen.single ((adjRel_iff B i i).mpr (hdiag i))
  symm h := by
    have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
    exact symm h
  trans h₁ h₂ := h₁.trans h₂

/-- For a symmetric matrix `B`, `Relation.ReflTransGen (adjRel B)` is an equivalence relation on
`ι`. -/
theorem isEquiv_reflTransGen_adjRel [One R] {B : Matrix ι ι R} (hsym : B.IsSymm) :
    Equivalence (Relation.ReflTransGen (adjRel B)) where
  refl _ := Relation.ReflTransGen.refl
  symm h := by
    have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
    exact symm h
  trans h₁ h₂ := h₁.trans h₂

/-- For a symmetric matrix `B`, every vertex incident to at least one `1`-entry is related to
itself under `Relation.TransGen (adjRel B)`. -/
theorem transGen_adjRel_self_of_exists [One R] {B : Matrix ι ι R} (hsym : B.IsSymm) {i : ι}
    (hex : ∃ j, B i j = 1) : Relation.TransGen (adjRel B) i i := by
  obtain ⟨j, hij⟩ := hex
  have hji : B j i = 1 := by simpa [hsym.apply j i] using hij
  exact Relation.TransGen.tail (Relation.TransGen.single ((adjRel_iff B i j).mpr hij))
    ((adjRel_iff B j i).mpr hji)

/-- On the active vertex subtype `{i : ι // ∃ j, B i j = 1}`, `Relation.TransGen (adjRel B)`
restricts to an equivalence relation whenever `B` is symmetric. -/
theorem isEquiv_transGen_adjRel_active [One R] {B : Matrix ι ι R} (hsym : B.IsSymm) :
    Equivalence (fun a b : {i : ι // ∃ j, B i j = 1} ↦ Relation.TransGen (adjRel B) a.1 b.1) where
  refl a := transGen_adjRel_self_of_exists hsym a.2
  symm h := by
    have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
    exact symm h
  trans h₁ h₂ := h₁.trans h₂

end BlockClosureCore

/-! ### Finpartition block matrices -/

section FinpartitionBlockMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `{0, 1}` block-diagonal indicator matrix associated with a finite partition
`P : Finpartition (Finset.univ : Finset ι)`, having `(i, j)`-entry `1` if `i` and `j` lie in the
same part of `P` and `0` otherwise. -/
noncomputable def blockMatrixOfFinpartition (P : Finpartition (Finset.univ : Finset ι)) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if P.part i = P.part j then 1 else 0

/-- Definitional equality for `PaperLib.Matrix.blockMatrixOfFinpartition`. -/
lemma blockMatrixOfFinpartition_def (P : Finpartition (Finset.univ : Finset ι)) :
    blockMatrixOfFinpartition P =
      Matrix.of fun i j ↦ if P.part i = P.part j then 1 else 0 := by rfl

/-- Entry `(i, j)` of `blockMatrixOfFinpartition P` is `1` if `P.part i = P.part j` and `0`
otherwise. -/
@[grind =]
lemma blockMatrixOfFinpartition_apply (P : Finpartition (Finset.univ : Finset ι)) (i j : ι) :
    blockMatrixOfFinpartition P i j = if P.part i = P.part j then 1 else 0 := by rfl

private lemma part_eq_part_iff_exists_mem (P : Finpartition (Finset.univ : Finset ι)) (i j : ι) :
    P.part i = P.part j ↔ ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := by
  rw [← P.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ j),
    P.mem_part_iff_exists]

/-- Entry `(i, j)` of `blockMatrixOfFinpartition P` equals `1` if and only if some part of `P`
contains both `i` and `j`. -/
theorem blockMatrixOfFinpartition_apply_eq_one_iff
    (P : Finpartition (Finset.univ : Finset ι)) (i j : ι) :
    blockMatrixOfFinpartition P i j = 1 ↔ ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := by
  simp only [blockMatrixOfFinpartition_apply]
  have hiff := part_eq_part_iff_exists_mem P i j
  split_ifs with h
  · exact iff_of_true rfl (hiff.mp h)
  · exact iff_of_false zero_ne_one (mt hiff.mpr h)

/-- Entry `(i, j)` of `blockMatrixOfFinpartition P` equals `0` if and only if no part of `P`
contains both `i` and `j`. -/
theorem blockMatrixOfFinpartition_apply_eq_zero_iff
    (P : Finpartition (Finset.univ : Finset ι)) (i j : ι) :
    blockMatrixOfFinpartition P i j = 0 ↔ ¬ ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := by
  simp only [blockMatrixOfFinpartition_apply]
  have hiff := part_eq_part_iff_exists_mem P i j
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr (hiff.mp h))
  · exact iff_of_true rfl (mt hiff.mpr h)

/-- Every partition block matrix is binary. -/
theorem isBinaryMatrix_blockMatrixOfFinpartition
    (P : Finpartition (Finset.univ : Finset ι)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (blockMatrixOfFinpartition P) := by
  intro i j
  simp only [blockMatrixOfFinpartition_apply]
  split_ifs <;> simp

/-- Every partition block matrix is symmetric. -/
theorem isSymm_blockMatrixOfFinpartition (P : Finpartition (Finset.univ : Finset ι)) :
    (blockMatrixOfFinpartition P).IsSymm := by
  ext i j
  simp only [transpose_apply, blockMatrixOfFinpartition_apply]
  exact if_congr eq_comm rfl rfl

/-- Every partition block matrix has all-ones diagonal. -/
theorem diag_blockMatrixOfFinpartition (P : Finpartition (Finset.univ : Finset ι)) :
    (blockMatrixOfFinpartition P).diag = 1 := by
  ext i
  simp [diag_apply, blockMatrixOfFinpartition_apply]

/-- Every partition block matrix equals its own block closure. -/
theorem blockClosure_blockMatrixOfFinpartition (P : Finpartition (Finset.univ : Finset ι)) :
    blockClosure (blockMatrixOfFinpartition P) = blockMatrixOfFinpartition P := by
  refine blockClosure_eq_of_isBinaryMatrix_trans (isBinaryMatrix_blockMatrixOfFinpartition P)
    fun i j k hij hjk ↦ ?_
  rw [blockMatrixOfFinpartition_apply_eq_one_iff] at hij hjk ⊢
  obtain ⟨p, hp, hip, hjp⟩ := hij
  obtain ⟨q, hq, hjq, hkq⟩ := hjk
  obtain rfl : p = q := P.eq_of_mem_parts hp hq hjp hjq
  exact ⟨p, hp, hip, hkq⟩

/-- If `P` refines `P'`, then `blockMatrixOfFinpartition P ≤ blockMatrixOfFinpartition P'`
entrywise. -/
theorem blockMatrixOfFinpartition_le_of_le {P P' : Finpartition (Finset.univ : Finset ι)}
    (hle : P ≤ P') (i j : ι) :
    blockMatrixOfFinpartition P i j ≤ blockMatrixOfFinpartition P' i j := by
  rcases isBinaryMatrix_blockMatrixOfFinpartition P i j with h0 | h1
  · rw [h0]
    rcases isBinaryMatrix_blockMatrixOfFinpartition P' i j with h0' | h1'
    · rw [h0']
    · rw [h1']; exact zero_le_one
  · rw [h1]
    rw [blockMatrixOfFinpartition_apply_eq_one_iff] at h1
    obtain ⟨p, hp, hip, hjp⟩ := h1
    obtain ⟨q, hq, hpq⟩ := hle hp
    have h1' : blockMatrixOfFinpartition P' i j = 1 :=
      (blockMatrixOfFinpartition_apply_eq_one_iff P' i j).mpr ⟨q, hq, hpq hip, hpq hjp⟩
    rw [h1']

/-- If `P ≤ P'`, Hadamard multiplication with `blockMatrixOfFinpartition P'` fixes
`blockMatrixOfFinpartition P`. -/
theorem hadamard_blockMatrixOfFinpartition_eq_left {P P' : Finpartition (Finset.univ : Finset ι)}
    (hle : P ≤ P') :
    blockMatrixOfFinpartition P ⊙ blockMatrixOfFinpartition P' = blockMatrixOfFinpartition P := by
  ext i j
  rcases isBinaryMatrix_blockMatrixOfFinpartition P i j with h0 | h1
  · rw [hadamard_apply, h0, zero_mul]
  · have hle_ij := blockMatrixOfFinpartition_le_of_le hle i j
    rw [h1] at hle_ij
    rcases isBinaryMatrix_blockMatrixOfFinpartition P' i j with h0' | h1'
    · exfalso; linarith
    · rw [hadamard_apply, h1', mul_one]

end FinpartitionBlockMatrix

/-! ### Outer-product decomposition and positive semidefiniteness -/

section PosSemidef

private lemma sum_finpartition_indicator_mul {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (P : Finpartition S) (i j : ι) :
    (∑ p ∈ P.parts, (if i ∈ p then (1 : ℝ) else 0) * (if j ∈ p then 1 else 0)) =
      by classical exact if ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p then 1 else 0 := by
  classical
  split_ifs with hex
  · obtain ⟨p₀, hp₀, hip₀, hjp₀⟩ := hex
    rw [Finset.sum_eq_single p₀]
    · simp [hip₀, hjp₀]
    · intro p hp hne
      have hi_not : i ∉ p := fun hip ↦ hne (P.eq_of_mem_parts hp hp₀ hip hip₀)
      simp [hi_not]
    · intro hnot; exact absurd hp₀ hnot
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases hip : i ∈ p
    · have hjp : j ∉ p := fun hjp ↦ hex ⟨p, hp, hip, hjp⟩
      simp [hip, hjp]
    · simp [hip]

/-- Decomposition of `blockMatrixOfFinpartition P` as a sum of rank-one outer products over
the parts of `P`. -/
theorem blockMatrixOfFinpartition_eq_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) :
    blockMatrixOfFinpartition P =
      ∑ p ∈ P.parts, vecMulVec (fun i ↦ if i ∈ p then (1 : ℝ) else 0)
        (fun i ↦ if i ∈ p then (1 : ℝ) else 0) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply]
  have hsum_vec : (∑ p ∈ P.parts, vecMulVec (fun i ↦ if i ∈ p then (1 : ℝ) else 0)
      (fun i ↦ if i ∈ p then (1 : ℝ) else 0) i j) =
      ∑ p ∈ P.parts, (if i ∈ p then (1 : ℝ) else 0) * (if j ∈ p then 1 else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum_vec, sum_finpartition_indicator_mul P i j]
  classical
  by_cases hij : ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p
  · rw [(blockMatrixOfFinpartition_apply_eq_one_iff P i j).mpr hij]
    simp [hij]
  · rw [(blockMatrixOfFinpartition_apply_eq_zero_iff P i j).mpr hij]
    simp [hij]

/-- Every partition block matrix is positive semidefinite. -/
theorem posSemidef_blockMatrixOfFinpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) :
    (blockMatrixOfFinpartition P).PosSemidef := by
  rw [blockMatrixOfFinpartition_eq_sum_vecMulVec]
  refine posSemidef_sum P.parts fun p _ ↦ ?_
  simpa using posSemidef_vecMulVec_self_star (fun i : ι ↦ if i ∈ p then (1 : ℝ) else 0)

/-- Decomposition of `blockClosure B` (for symmetric `B`) as a sum of rank-one outer products over
the equivalence classes of active vertices `{i : ι | ∃ j, B i j = 1}`. -/
theorem blockClosure_eq_sum_vecMulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R] [One R]
    [NeZero (1 : R)] {B : Matrix ι ι R} (hsym : B.IsSymm) :
    (blockClosure B).map (fun r : R ↦ by classical exact if r = 1 then (1 : ℝ) else 0) =
      let s : Setoid ι := ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
      let S : Finset ι := by classical exact Finset.univ.filter fun i ↦ ∃ j, B i j = 1
      let P : Finpartition S := by classical exact Finpartition.ofSetSetoid s S
      ∑ p ∈ P.parts, vecMulVec (fun i ↦ if i ∈ p then (1 : ℝ) else 0)
        (fun i ↦ if i ∈ p then (1 : ℝ) else 0) := by
  classical
  dsimp only
  set s : Setoid ι := ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
  set S : Finset ι := Finset.univ.filter fun i ↦ ∃ j, B i j = 1
  set P : Finpartition S := Finpartition.ofSetSetoid s S
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.sum_apply]
  have hsum_vec : (∑ p ∈ P.parts, vecMulVec (fun i ↦ if i ∈ p then (1 : ℝ) else 0)
      (fun i ↦ if i ∈ p then (1 : ℝ) else 0) i j) =
      ∑ p ∈ P.parts, (if i ∈ p then (1 : ℝ) else 0) * (if j ∈ p then 1 else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum_vec, sum_finpartition_indicator_mul P i j]
  have hiff : Relation.TransGen (adjRel B) i j ↔ ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := by
    rw [← P.mem_part_iff_exists, Finpartition.mem_part_ofSetSetoid_iff_rel]
    constructor
    · intro htr
      obtain ⟨k, hik, _⟩ := Relation.TransGen.head'_iff.mp htr
      have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
      obtain ⟨l, hjl, _⟩ := Relation.TransGen.head'_iff.mp (symm htr)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, l, hjl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, hik⟩, (symm htr).to_reflTransGen⟩
    · rintro ⟨hjS, hiS, hji⟩
      have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
      have hij : Relation.ReflTransGen (adjRel B) i j := symm hji
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hij with rfl | htr
      · obtain ⟨k, hjk⟩ := (Finset.mem_filter.mp hjS).2
        exact transGen_adjRel_self_of_exists hsym ⟨k, hjk⟩
      · exact htr
  by_cases htr : Relation.TransGen (adjRel B) i j
  · have hex : ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := hiff.mp htr
    rw [blockClosure_apply]
    simp [htr, hex]
  · have hnex : ¬ ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := mt hiff.mpr htr
    rw [blockClosure_apply]
    simp [htr, hnex, (NeZero.ne (1 : R)).symm]

/-- Explicit sum-of-squares formula for the quadratic form of `blockClosure B` over `ℝ` when `B`
is symmetric and `ι` is finite. -/
theorem dotProduct_mulVec_blockClosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hsym : B.IsSymm) (x : ι → ℝ) :
    let s : Setoid ι := ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
    let S : Finset ι := by classical exact Finset.univ.filter fun i ↦ ∃ j, B i j = 1
    let P : Finpartition S := by classical exact Finpartition.ofSetSetoid s S
    x ⬝ᵥ (blockClosure B *ᵥ x) = ∑ p ∈ P.parts, (∑ i ∈ p, x i) ^ 2 := by
  classical
  have hsum := blockClosure_eq_sum_vecMulVec hsym
  have hmap : (blockClosure B).map (fun r : ℝ ↦ if r = 1 then (1 : ℝ) else 0) =
      blockClosure B := by
    apply Matrix.ext
    intro i j
    by_cases h : Relation.TransGen (adjRel B) i j <;> simp [map_apply, blockClosure_apply, h]
  rw [hmap] at hsum
  dsimp only at hsum ⊢
  rw [hsum]
  simp only [dotProduct, mulVec, Matrix.sum_apply, vecMulVec_apply, Finset.mul_sum,
    Finset.sum_mul]
  calc
    ∑ i : ι, ∑ j : ι, ∑ p ∈ (Finpartition.ofSetSetoid
        ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
        (Finset.univ.filter fun i ↦ ∃ j, B i j = 1)).parts,
        x i * ((if i ∈ p then (1 : ℝ) else 0) * (if j ∈ p then 1 else 0) * x j)
        = ∑ i : ι, ∑ p ∈ (Finpartition.ofSetSetoid
            ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
            (Finset.univ.filter fun i ↦ ∃ j, B i j = 1)).parts,
            ∑ j : ι, x i * ((if i ∈ p then (1 : ℝ) else 0) * (if j ∈ p then 1 else 0) * x j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p ∈ (Finpartition.ofSetSetoid
            ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
            (Finset.univ.filter fun i ↦ ∃ j, B i j = 1)).parts,
            ∑ i : ι, ∑ j : ι,
              (if i ∈ p then x i else 0) * (if j ∈ p then x j else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = ∑ p ∈ (Finpartition.ofSetSetoid
          ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
          (Finset.univ.filter fun i ↦ ∃ j, B i j = 1)).parts, (∑ i ∈ p, x i) ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_mul_sum, ← sq, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The block closure of any real symmetric matrix is positive semidefinite. -/
theorem posSemidef_blockClosure {ι : Type*} {B : Matrix ι ι ℝ} (hsym : B.IsSymm) :
    (blockClosure B).PosSemidef := by
  classical
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_blockClosure hsym), fun x ↦ ?_⟩
  let s : Setoid ι := ⟨Relation.ReflTransGen (adjRel B), isEquiv_reflTransGen_adjRel hsym⟩
  let S : Finset ι := x.support.filter fun i ↦ ∃ j, B i j = 1
  let P : Finpartition S := Finpartition.ofSetSetoid s S
  have hblk : ∀ i ∈ x.support, ∀ j ∈ x.support,
      blockClosure B i j =
        ∑ p ∈ P.parts, (if i ∈ p then (1 : ℝ) else 0) * (if j ∈ p then 1 else 0) := by
    intro i hi j hj
    rw [sum_finpartition_indicator_mul P i j, blockClosure_apply]
    have hiff : Relation.TransGen (adjRel B) i j ↔ ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := by
      rw [← P.mem_part_iff_exists, Finpartition.mem_part_ofSetSetoid_iff_rel]
      constructor
      · intro htr
        obtain ⟨k, hik, _⟩ := Relation.TransGen.head'_iff.mp htr
        have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
        obtain ⟨l, hjl, _⟩ := Relation.TransGen.head'_iff.mp (symm htr)
        exact ⟨Finset.mem_filter.mpr ⟨hj, l, hjl⟩,
          Finset.mem_filter.mpr ⟨hi, k, hik⟩, (symm htr).to_reflTransGen⟩
      · rintro ⟨hjS, hiS, hji⟩
        have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
        have hij : Relation.ReflTransGen (adjRel B) i j := symm hji
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hij with rfl | htr
        · obtain ⟨k, hjk⟩ := (Finset.mem_filter.mp hjS).2
          exact transGen_adjRel_self_of_exists hsym ⟨k, hjk⟩
        · exact htr
    by_cases htr : Relation.TransGen (adjRel B) i j
    · have hex : ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := hiff.mp htr
      simp [htr, hex]
    · have hnex : ¬ ∃ p ∈ P.parts, i ∈ p ∧ j ∈ p := mt hiff.mpr htr
      simp [htr, hnex]
  have hrewrite :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * blockClosure B i j * xj) =
        ∑ p ∈ P.parts, (∑ i ∈ p, x i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial]
    calc
      ∑ i ∈ x.support, ∑ j ∈ x.support, x i * blockClosure B i j * x j
          = ∑ i ∈ x.support, ∑ j ∈ x.support,
              ∑ p ∈ P.parts, (if i ∈ p then x i else 0) * (if j ∈ p then x j else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hblk i hi j hj, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
      _ = ∑ i ∈ x.support, ∑ p ∈ P.parts, ∑ j ∈ x.support,
            (if i ∈ p then x i else 0) * (if j ∈ p then x j else 0) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ p ∈ P.parts, ∑ i ∈ x.support, ∑ j ∈ x.support,
            (if i ∈ p then x i else 0) * (if j ∈ p then x j else 0) := Finset.sum_comm
      _ = ∑ p ∈ P.parts, (∑ i ∈ p, x i) ^ 2 := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hpS : p ⊆ x.support := (P.subset hp).trans (Finset.filter_subset _ _)
            have hpart : (∑ i ∈ x.support, if i ∈ p then x i else 0) = ∑ i ∈ p, x i := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hpS]
            rw [← Finset.sum_mul_sum, hpart, ← sq]
  rw [hrewrite]
  exact Finset.sum_nonneg fun p _ ↦ sq_nonneg _

/-- By the Schur product theorem, the Hadamard product `blockClosure B ⊙ Q` of the block closure
of a real symmetric matrix `B` with any positive semidefinite matrix `Q` is positive semidefinite.
-/
theorem posSemidef_hadamard_blockClosure {ι : Type*} {B Q : Matrix ι ι ℝ} (hsym : B.IsSymm)
    (hQ : Q.PosSemidef) : (blockClosure B ⊙ Q).PosSemidef :=
  (posSemidef_blockClosure hsym).hadamard hQ

/-- By the Schur product theorem, the Hadamard product `blockMatrixOfFinpartition P ⊙ Q` is
positive semidefinite whenever `Q` is positive semidefinite. -/
theorem posSemidef_hadamard_blockMatrixOfFinpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    (blockMatrixOfFinpartition P ⊙ Q).PosSemidef :=
  (posSemidef_blockMatrixOfFinpartition P).hadamard hQ

/-- Refinement monotonicity for block-diagonal Hadamard PSD constraints: if `P ≤ P'` and
`blockMatrixOfFinpartition P' ⊙ Q` is positive semidefinite, then so is
`blockMatrixOfFinpartition P ⊙ Q`. -/
theorem posSemidef_hadamard_blockMatrixOfFinpartition_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' : Finpartition (Finset.univ : Finset ι)} {Q : Matrix ι ι ℝ} (hle : P ≤ P')
    (hP' : (blockMatrixOfFinpartition P' ⊙ Q).PosSemidef) :
    (blockMatrixOfFinpartition P ⊙ Q).PosSemidef := by
  rw [← hadamard_blockMatrixOfFinpartition_eq_left hle, hadamard_assoc]
  exact (posSemidef_blockMatrixOfFinpartition P).hadamard hP'

end PosSemidef

/-! ### Partition extraction and `SimpleGraph` connectivity bridge -/

section PartitionAndGraph

variable {ι R : Type*}

/-- The finite partition of `Finset.univ : Finset ι` whose parts are the equivalence classes of
`Relation.TransGen (adjRel B)`, defined for any symmetric matrix `B` with all-ones diagonal. -/
noncomputable def finpartitionOfBlockClosure [Fintype ι] [DecidableEq ι] [One R]
    (B : Matrix ι ι R) (hsym : B.IsSymm) (hdiag : ∀ i, B i i = 1) :
    Finpartition (Finset.univ : Finset ι) := by
  classical
  exact Finpartition.ofSetoid ⟨Relation.TransGen (adjRel B), isEquiv_transGen_adjRel hsym hdiag⟩

/-- Definitional equality for `PaperLib.Matrix.finpartitionOfBlockClosure`. -/
theorem finpartitionOfBlockClosure_def [Fintype ι] [DecidableEq ι] [One R]
    (B : Matrix ι ι R) (hsym : B.IsSymm) (hdiag : ∀ i, B i i = 1) :
    finpartitionOfBlockClosure B hsym hdiag =
      (by
        classical
        exact Finpartition.ofSetoid
          ⟨Relation.TransGen (adjRel B), isEquiv_transGen_adjRel hsym hdiag⟩) := by
  rfl

/-- Membership in `part i` of `finpartitionOfBlockClosure` characterizes `Relation.TransGen`. -/
theorem mem_part_finpartitionOfBlockClosure_iff [Fintype ι] [DecidableEq ι] [One R]
    (B : Matrix ι ι R) (hsym : B.IsSymm) (hdiag : ∀ i, B i i = 1) (i j : ι) :
    j ∈ (finpartitionOfBlockClosure B hsym hdiag).part i ↔
      Relation.TransGen (adjRel B) i j := by
  classical
  let s : Setoid ι := ⟨Relation.TransGen (adjRel B), isEquiv_transGen_adjRel hsym hdiag⟩
  rw [Finpartition.mem_part_iff_exists]
  change (∃ p ∈ (Finpartition.ofSetoid s).parts, j ∈ p ∧ i ∈ p) ↔ s i j
  rw [← Finpartition.mem_part_iff_exists, Finpartition.mem_part_ofSetoid_iff_rel]

/-- Rebuilding the block matrix of `finpartitionOfBlockClosure` recovers `blockClosure B`. -/
@[simp]
theorem blockMatrixOfFinpartition_finpartitionOfBlockClosure [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hsym : B.IsSymm) (hdiag : ∀ i, B i i = 1) :
    blockMatrixOfFinpartition (finpartitionOfBlockClosure B hsym hdiag) = blockClosure B := by
  apply Matrix.ext
  intro i j
  classical
  have hiff : (∃ p ∈ (finpartitionOfBlockClosure B hsym hdiag).parts, i ∈ p ∧ j ∈ p) ↔
      Relation.TransGen (adjRel B) i j := by
    have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
    rw [← (finpartitionOfBlockClosure B hsym hdiag).mem_part_iff_exists,
      mem_part_finpartitionOfBlockClosure_iff,
      Std.Symm.iff (r := Relation.TransGen (adjRel B)) j i]
  by_cases htr : Relation.TransGen (adjRel B) i j
  · have h1 := (blockMatrixOfFinpartition_apply_eq_one_iff
      (finpartitionOfBlockClosure B hsym hdiag) i j).mpr (hiff.mpr htr)
    have h2 := (blockClosure_apply_eq_one_iff B i j).mpr htr
    rw [h1, h2]
  · have h0 := (blockMatrixOfFinpartition_apply_eq_zero_iff
      (finpartitionOfBlockClosure B hsym hdiag) i j).mpr (mt hiff.mp htr)
    have h2 := (blockClosure_apply_eq_zero_iff B i j).mpr htr
    rw [h0, h2]

/-- The simple adjacency graph of a symmetric matrix `B`, joining distinct vertices `i ≠ j`
exactly when `B i j = 1`. -/
@[expose]
def adjSimpleGraph [One R] (B : Matrix ι ι R) (hsym : B.IsSymm) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ B i j = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [hsym.apply] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Vertices `i` and `j` are adjacent in `adjSimpleGraph B hsym` if and only if `i ≠ j` and
`B i j = 1`. -/
@[grind =]
lemma adjSimpleGraph_adj [One R] (B : Matrix ι ι R) (hsym : B.IsSymm) (i j : ι) :
    (adjSimpleGraph B hsym).Adj i j ↔ i ≠ j ∧ B i j = 1 := Iff.rfl

private lemma transGen_adjRel_to_reachable [One R] (B : Matrix ι ι R) (hsym : B.IsSymm) {i j : ι}
    (htr : Relation.TransGen (adjRel B) i j) : (adjSimpleGraph B hsym).Reachable i j := by
  induction htr with
  | single hij =>
    rename_i b
    by_cases hib : i = b
    · subst hib; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ((adjSimpleGraph_adj B hsym i b).mpr ⟨hib, hij⟩)
  | @tail b c _ hbc ih =>
    by_cases hbc_eq : b = c
    · subst hbc_eq; exact ih
    · exact ih.trans (SimpleGraph.Adj.reachable ((adjSimpleGraph_adj B hsym b c).mpr ⟨hbc_eq, hbc⟩))

/-- Equivalence between `Relation.TransGen (adjRel B) i j` and reachability in
`adjSimpleGraph B hsym` under the exact condition `i ≠ j ∨ B i i = 1 ∨ ∃ k, B i k = 1`. -/
theorem transGen_adjRel_iff_reachable [One R] (B : Matrix ι ι R) (hsym : B.IsSymm) {i j : ι}
    (hcond : i ≠ j ∨ B i i = 1 ∨ ∃ k, B i k = 1) :
    Relation.TransGen (adjRel B) i j ↔ (adjSimpleGraph B hsym).Reachable i j := by
  constructor
  · exact transGen_adjRel_to_reachable B hsym
  · intro hreach
    have hr : Relation.ReflTransGen (adjRel B) i j := by
      refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) i j
        ((SimpleGraph.reachable_iff_reflTransGen i j).mp hreach)
      exact ((adjSimpleGraph_adj B hsym a b).mp hab).2
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with hij_eq | htr
    · subst hij_eq
      rcases hcond with hne | hdiag | hex
      · exact absurd rfl hne
      · exact Relation.TransGen.single ((adjRel_iff B _ _).mpr hdiag)
      · exact transGen_adjRel_self_of_exists hsym hex
    · exact htr

/-- When `B` is symmetric with `1` on the entire diagonal, `Relation.TransGen (adjRel B)` coincides
everywhere with reachability in `adjSimpleGraph B hsym`. -/
theorem transGen_adjRel_iff_reachable_of_diag_eq_one [One R] (B : Matrix ι ι R) (hsym : B.IsSymm)
    (hdiag : ∀ i, B i i = 1) (i j : ι) :
    Relation.TransGen (adjRel B) i j ↔ (adjSimpleGraph B hsym).Reachable i j :=
  transGen_adjRel_iff_reachable B hsym (Or.inr (Or.inl (hdiag i)))

end PartitionAndGraph

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private def finFiveAdj (i j : Fin 5) : Bool :=
  i == j || (i == 0 && (j == 2 || j == 3)) || (j == 0 && (i == 2 || i == 3)) ||
    (i == 1 && j == 3) || (j == 1 && i == 3)

private def finFiveBlock (i j : Fin 5) : Bool :=
  (i.1 < 4 && j.1 < 4) || (i == 4 && j == 4)

/-- Concrete `Fin 5` block-closure witness matching the two-component adjacency matrix with blocks
`{0, 1, 2, 3}` and `{4}`: its block closure equals the two-block matrix, is strictly larger than
`B`, is positive semidefinite, and induces a 2-part `Finpartition`. -/
theorem exists_blockClosure_finFive_example :
    ∃ B Bbar : Matrix (Fin 5) (Fin 5) ℝ,
      B.IsSymm ∧ PaperLib.UnitCommitment.IsBinaryMatrix B ∧ (∀ i, B i i = 1) ∧
        blockClosure B = Bbar ∧ Bbar ≠ B ∧ Bbar.PosSemidef ∧
        ∃ P : Finpartition (Finset.univ : Finset (Fin 5)),
          blockMatrixOfFinpartition P = Bbar ∧ P.parts.card = 2 := by
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ if finFiveAdj i j then 1 else 0
  let Bbar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ if finFiveBlock i j then 1 else 0
  have hsym_b : ∀ i j : Fin 5, finFiveAdj i j = finFiveAdj j i := by decide
  have hdiag_b : ∀ i : Fin 5, finFiveAdj i i = true := by decide
  have hadj_sub : ∀ i j : Fin 5, finFiveAdj i j = true → finFiveBlock i j = true := by decide
  have hblk_trans : ∀ i j k : Fin 5,
      finFiveBlock i j = true → finFiveBlock j k = true → finFiveBlock i k = true := by decide
  have hsym : B.IsSymm := by
    ext i j
    simp only [B, transpose_apply, of_apply, hsym_b]
  have hbin : PaperLib.UnitCommitment.IsBinaryMatrix B := fun i j ↦ by
    simp only [B, of_apply]; split_ifs <;> simp
  have hdiag : ∀ i, B i i = 1 := fun i ↦ by simp [B, hdiag_b i]
  have hadj_iff : ∀ i j : Fin 5, adjRel B i j ↔ finFiveAdj i j = true := fun i j ↦ by
    simp [adjRel, B]
  have hclosed_four : ∀ i j : Fin 5,
      Relation.TransGen (adjRel B) i j → finFiveBlock i j = true := by
    intro i j htr
    induction htr with
    | single hij => exact hadj_sub i _ ((hadj_iff i _).mp hij)
    | @tail b c _ hbc ih => exact hblk_trans i b c ih (hadj_sub b c ((hadj_iff b c).mp hbc))
  have hto_zero : ∀ x : Fin 5, x.1 < 4 → Relation.TransGen (adjRel B) x 0 := by
    intro x hx
    fin_cases x
    · exact Relation.TransGen.single ((hadj_iff 0 0).mpr (by decide))
    · exact Relation.TransGen.tail
        (Relation.TransGen.single ((hadj_iff 1 3).mpr (by decide)))
        ((hadj_iff 3 0).mpr (by decide))
    · exact Relation.TransGen.single ((hadj_iff 2 0).mpr (by decide))
    · exact Relation.TransGen.single ((hadj_iff 3 0).mpr (by decide))
    · simp at hx
  have hfrom_zero : ∀ y : Fin 5, y.1 < 4 → Relation.TransGen (adjRel B) 0 y := by
    intro y hy
    have : Std.Symm (adjRel B) := stdSymm_adjRel hsym
    exact symm (hto_zero y hy)
  have hiff_blk : ∀ i j : Fin 5,
      Relation.TransGen (adjRel B) i j ↔ finFiveBlock i j = true := by
    intro i j
    refine ⟨hclosed_four i j, fun hblk ↦ ?_⟩
    have hdisj : (i.1 < 4 ∧ j.1 < 4) ∨ (i = 4 ∧ j = 4) := by
      revert hblk; fin_cases i <;> fin_cases j <;> decide
    rcases hdisj with ⟨hi4, hj4⟩ | ⟨rfl, rfl⟩
    · exact (hto_zero i hi4).trans (hfrom_zero j hj4)
    · exact Relation.TransGen.single ((adjRel_iff B 4 4).mpr (hdiag 4))
  have hclosure : blockClosure B = Bbar := by
    ext i j
    classical
    simp only [blockClosure_apply, Bbar, of_apply]
    by_cases hblk : finFiveBlock i j = true
    · simp [(hiff_blk i j).mpr hblk, hblk]
    · simp [mt (hiff_blk i j).mp hblk, hblk]
  have hne : Bbar ≠ B := by
    intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    have hL : Bbar 0 1 = 1 := by simp [Bbar, finFiveBlock]
    have hR : B 0 1 = 0 := by simp [B, finFiveAdj]
    rw [hL, hR] at h01
    exact one_ne_zero h01
  have hpsd : Bbar.PosSemidef := hclosure ▸ posSemidef_blockClosure hsym
  let P := finpartitionOfBlockClosure B hsym hdiag
  have hPmat : blockMatrixOfFinpartition P = Bbar :=
    (blockMatrixOfFinpartition_finpartitionOfBlockClosure B hsym hdiag).trans hclosure
  have hPcard : P.parts.card = 2 := by
    let p0 : Finset (Fin 5) := {0, 1, 2, 3}
    let p4 : Finset (Fin 5) := {4}
    have hp04 : p0 ≠ p4 := by decide
    have hpart_mem_iff : ∀ p : Finset (Fin 5), p ∈ P.parts ↔ ∃ c : Fin 5, p = P.part c := by
      intro p
      constructor
      · intro hp
        obtain ⟨c, hc⟩ := P.nonempty_of_mem_parts hp
        exact ⟨c, (P.part_eq_of_mem hp hc).symm⟩
      · rintro ⟨c, rfl⟩
        exact P.part_mem.mpr (Finset.mem_univ c)
    have hpart0 : P.part 0 = p0 := by
      ext x
      rw [mem_part_finpartitionOfBlockClosure_iff, hiff_blk]
      fin_cases x <;> decide
    have hpart4 : P.part 4 = p4 := by
      ext x
      rw [mem_part_finpartitionOfBlockClosure_iff, hiff_blk]
      fin_cases x <;> decide
    have hparts : P.parts = {p0, p4} := by
      ext p
      rw [hpart_mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        fin_cases c
        · left; exact hpart0
        · left
          ext x
          rw [mem_part_finpartitionOfBlockClosure_iff, hiff_blk]
          fin_cases x <;> decide
        · left
          ext x
          rw [mem_part_finpartitionOfBlockClosure_iff, hiff_blk]
          fin_cases x <;> decide
        · left
          ext x
          rw [mem_part_finpartitionOfBlockClosure_iff, hiff_blk]
          fin_cases x <;> decide
        · right; exact hpart4
      · rintro (rfl | rfl)
        · exact ⟨0, hpart0.symm⟩
        · exact ⟨4, hpart4.symm⟩
    rw [hparts, Finset.card_pair hp04]
  exact ⟨B, Bbar, hsym, hbin, hdiag, hclosure, hne, hpsd, P, hPmat, hPcard⟩

/-- `Fin 3` sharpness witness: the path `0 — 1 — 2` with diagonal `1` is symmetric, binary, and
non-PSD, whereas its block closure is the all-ones matrix, strictly larger than `B` and PSD. -/
theorem exists_isSymm_isBinaryMatrix_blockClosure_ne_finThree :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
      B.IsSymm ∧ PaperLib.UnitCommitment.IsBinaryMatrix B ∧ (∀ i, B i i = 1) ∧
        blockClosure B ≠ B ∧ ¬ B.PosSemidef ∧ (blockClosure B).PosSemidef := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
    then 1 else 0
  have hsym : B.IsSymm := by
    ext i j
    simp only [B, transpose_apply, of_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hbin : PaperLib.UnitCommitment.IsBinaryMatrix B := fun i j ↦ by
    simp only [B, of_apply]; split_ifs <;> simp
  have hdiag : ∀ i, B i i = 1 := fun i ↦ by simp [B]
  have h02 : blockClosure B 0 2 = 1 := by
    classical
    have htr : Relation.TransGen (adjRel B) 0 2 :=
      Relation.TransGen.tail (Relation.TransGen.single ((adjRel_iff B 0 1).mpr (by simp [B])))
        ((adjRel_iff B 1 2).mpr (by simp [B]))
    exact (blockClosure_apply_eq_one_iff B 0 2).mpr htr
  have hne : blockClosure B ≠ B := by
    intro heq
    have h02' := congr_fun (congr_fun heq 0) 2
    rw [h02] at h02'
    simp [B] at h02'
  have hnot_psd : ¬ B.PosSemidef := by
    intro hpsd
    let x : Fin 3 → ℝ := ![1, -1, 1]
    have hx := (posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, x, B, of_apply] at hx
    norm_num at hx
  exact ⟨B, hsym, hbin, hdiag, hne, hnot_psd, posSemidef_blockClosure hsym⟩

/-- `Fin 2` sharpness witness for symmetry: a non-symmetric binary matrix whose block closure is
neither symmetric nor positive semidefinite. -/
theorem exists_not_isSymm_blockClosure_finTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      PaperLib.UnitCommitment.IsBinaryMatrix B ∧ ¬ B.IsSymm ∧
        ¬ (blockClosure B).IsSymm ∧ ¬ (blockClosure B).PosSemidef := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else 0
  have hbin : PaperLib.UnitCommitment.IsBinaryMatrix B := fun i j ↦ by
    simp only [B, of_apply]; split_ifs <;> simp
  have hnot_sym : ¬ B.IsSymm := fun h ↦ by
    have h10 := h.apply 0 1
    simp [B] at h10
  have hclosure : blockClosure B = B := by
    refine blockClosure_eq_of_isBinaryMatrix_trans hbin fun i j k hij hjk ↦ ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [B]
  have hnot_sym_bc : ¬ (blockClosure B).IsSymm := by rwa [hclosure]
  have hnot_psd : ¬ (blockClosure B).PosSemidef := fun hpsd ↦
    hnot_sym_bc hpsd.isHermitian.isSymm
  exact ⟨B, hbin, hnot_sym, hnot_sym_bc, hnot_psd⟩

/-- `Fin 2` sharpness witness for zero diagonal entries: the off-diagonal swap matrix is symmetric
and binary, satisfies `blockClosure B ≠ B` and `¬ B.PosSemidef`, while the zero matrix shows that
`∀ i, B i i = 1` is necessary for `Relation.TransGen (adjRel B)` to be reflexive. -/
theorem exists_isSymm_zero_diag_blockClosure_ne_finTwo :
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsSymm ∧ PaperLib.UnitCommitment.IsBinaryMatrix B ∧ blockClosure B ≠ B ∧ ¬ B.PosSemidef ∧
        (blockClosure B).PosSemidef) ∧
      ¬ ∀ i : Fin 2, Relation.TransGen (adjRel (0 : Matrix (Fin 2) (Fin 2) ℝ)) i i := by
  refine ⟨?_, ?_⟩
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    have hsym : B.IsSymm := by
      ext i j; simp only [B, transpose_apply, of_apply, ne_comm]
    have hbin : PaperLib.UnitCommitment.IsBinaryMatrix B := fun i j ↦ by
      simp only [B, of_apply]; split_ifs <;> simp
    have h00 : blockClosure B 0 0 = 1 :=
      (blockClosure_apply_eq_one_iff B 0 0).mpr
        (transGen_adjRel_self_of_exists hsym ⟨1, by simp [B]⟩)
    have hne : blockClosure B ≠ B := fun heq ↦ by
      have h0 := congr_fun (congr_fun heq 0) 0
      rw [h00] at h0
      norm_num [B] at h0
    have hnot_psd : ¬ B.PosSemidef := fun hpsd ↦ by
      let x : Fin 2 → ℝ := ![1, -1]
      have hx := (posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, x, B, of_apply] at hx
      norm_num at hx
    exact ⟨B, hsym, hbin, hne, hnot_psd, posSemidef_blockClosure hsym⟩
  · intro hrefl
    obtain ⟨k, hk, _⟩ := Relation.TransGen.head'_iff.mp (hrefl 0)
    simp [adjRel] at hk

end Witnesses

end PaperLib.Matrix
