module

public import PaperLib.Combinatorics.SignedGraph.SignedIncidence
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Totally $\Delta$-Modular Matrices, Two-Nonzero-Per-Row Systems, and Integer Programming

This module develops foundational definitions and structural properties for totally
$\Delta$-modular integer matrices, matrices with at most two nonzero entries per row, integer
linear program feasibility and optimality, and maximum weighted independent sets in simple graphs:

- **Totally $\Delta$-modular matrices (`Matrix.IsTotallyDeltaModular`)**: an integer matrix `A` is
  totally $\Delta$-modular if every $k \times k$ submatrix of `A` has determinant of absolute value
  at most $\Delta$. We establish equivalence with `Matrix.IsTotallyUnimodular` at $\Delta = 1$,
  monotonicity in $\Delta$, invariance under transposition, submatrices, reindexing, negation, and
  row sign-switching (`SignedGraph.switchMatrix`), and characterizations for `0` and `1` matrices.
- **Two-nonzero-per-row matrices (`Matrix.HasAtMostTwoNonzeroPerRow`)**: matrices in which every
  row has support of `Set.encard` at most `2`, together with closure under column-injective
  submatrices, reindexing, negation, row switching, and the fact that every signed edge-vertex
  incidence matrix (`SignedGraph.IsSignedEdgeVertexIncidence`) satisfies this property.
- **Integer linear programs and maximum weighted independent sets**:
  `Optimization.IntegerProgramming.IsIntegerProgramFeasible`,
  `Optimization.IntegerProgramming.IsIntegerProgramOptimum`, and
  `Optimization.IntegerProgramming.IsMaxWeightedIndepSet`, together with the equivalence between
  integer program feasibility and membership in `Matrix.halfspacePolyhedron` intersected with
  `intPoints`, basic optimality properties, and existence of a maximum weighted independent set on
  any finite graph.
- **Concrete witnesses**: we prove that `SignedGraph.allNegTriangleIncidence` is totally
  $2$-modular but not totally $1$-modular (its $3 \times 3$ triangle submatrix has determinant
  `2`), give positive and negative witnesses for `Matrix.HasAtMostTwoNonzeroPerRow`, and exhibit
  concrete optima for integer linear programming and maximum weighted independent set on
  `SimpleGraph.cycleGraph 3`.

All declarations in this module rely strictly on standard Lean axioms.

## Main declarations

- `Matrix.IsTotallyDeltaModular`, `Matrix.isTotallyDeltaModular_one_iff_isTotallyUnimodular`,
  `Matrix.IsTotallyDeltaModular.mono`, `Matrix.IsTotallyDeltaModular.transpose`,
  `Matrix.IsTotallyDeltaModular.submatrix`, `Matrix.IsTotallyDeltaModular.reindex`,
  `Matrix.IsTotallyDeltaModular.neg`, `Matrix.IsTotallyDeltaModular.switchMatrix`,
  `Matrix.IsTotallyDeltaModular.zero`, `Matrix.IsTotallyDeltaModular.one`.
- `Matrix.HasAtMostTwoNonzeroPerRow`, `Matrix.HasAtMostTwoNonzeroPerRow.submatrix`,
  `Matrix.HasAtMostTwoNonzeroPerRow.reindex`, `Matrix.HasAtMostTwoNonzeroPerRow.neg`,
  `SignedGraph.IsSignedEdgeVertexIncidence.hasAtMostTwoNonzeroPerRow`.
- `Optimization.IntegerProgramming.IsIntegerProgramFeasible`,
  `Optimization.IntegerProgramming.isIntegerProgramFeasible_iff_mem_polyhedron_inter_intPoints`
  (polyhedral equivalence), `Optimization.IntegerProgramming.IsIntegerProgramOptimum`,
  `Optimization.IntegerProgramming.IsMaxWeightedIndepSet`,
  `Optimization.IntegerProgramming.exists_isMaxWeightedIndepSet`.
- `SignedGraph.isTotallyDeltaModular_allNegTriangleIncidence_two`,
  `SignedGraph.not_isTotallyDeltaModular_allNegTriangleIncidence_one`,
  `Matrix.hasAtMostTwoNonzeroPerRow_one_fin_three`,
  `Matrix.not_hasAtMostTwoNonzeroPerRow_allOnes_fin_three`,
  `Optimization.IntegerProgramming.isIntegerProgramOptimum_triangle`,
  `Optimization.IntegerProgramming.isMaxWeightedIndepSet_cycleGraph_three`.
-/

public section

namespace Matrix

section TotallyDeltaModular

variable {m n m' n' : Type*}

/-- An integer matrix `A : Matrix m n ℤ` is *totally $\Delta$-modular* if every square
`k × k` submatrix of `A` has determinant of absolute value at most `Δ`. -/
@[expose]
def IsTotallyDeltaModular (A : Matrix m n ℤ) (Δ : ℕ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n), |(A.submatrix r c).det| ≤ (Δ : ℤ)

theorem isTotallyDeltaModular_def (A : Matrix m n ℤ) (Δ : ℕ) :
    A.IsTotallyDeltaModular Δ =
      (∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n), |(A.submatrix r c).det| ≤ (Δ : ℤ)) := rfl

@[simp, grind =]
theorem isTotallyDeltaModular_iff (A : Matrix m n ℤ) (Δ : ℕ) :
    A.IsTotallyDeltaModular Δ ↔
      ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n), |(A.submatrix r c).det| ≤ (Δ : ℤ) := Iff.rfl

/-- Extract the determinant bound for a specific square submatrix of a totally $\Delta$-modular
matrix. -/
theorem IsTotallyDeltaModular.abs_det_le {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ) {k : ℕ} (r : Fin k → m) (c : Fin k → n) :
    |(A.submatrix r c).det| ≤ (Δ : ℤ) :=
  hA k r c

/-- Every entry of a totally $\Delta$-modular integer matrix has absolute value at most `Δ`. -/
theorem IsTotallyDeltaModular.abs_entry_le {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ) (i : m) (j : n) : |A i j| ≤ (Δ : ℤ) := by
  simpa using hA 1 (fun _ ↦ i) (fun _ ↦ j)

/-- No matrix is totally $0$-modular, because the empty $0 \times 0$ submatrix has determinant
`1`. -/
theorem not_isTotallyDeltaModular_zero (A : Matrix m n ℤ) : ¬ A.IsTotallyDeltaModular 0 := by
  intro hA
  have h0 := hA 0 Fin.elim0 Fin.elim0
  simp at h0

private lemma int_abs_le_one_iff_mem_range_signType_cast (z : ℤ) :
    |z| ≤ 1 ↔ z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  constructor
  · intro hz
    have hlo : -1 ≤ z := neg_le_of_abs_le hz
    have hhi : z ≤ 1 := le_of_abs_le hz
    have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨.neg, rfl⟩
    · exact ⟨.zero, rfl⟩
    · exact ⟨.pos, rfl⟩
  · rintro ⟨s, rfl⟩
    cases s <;> simp

/-- An integer matrix is totally $1$-modular if and only if it is totally unimodular. -/
theorem isTotallyDeltaModular_one_iff_isTotallyUnimodular (A : Matrix m n ℤ) :
    A.IsTotallyDeltaModular 1 ↔ A.IsTotallyUnimodular := by
  rw [isTotallyDeltaModular_iff, isTotallyUnimodular_iff]
  simp only [Nat.cast_one, int_abs_le_one_iff_mem_range_signType_cast]

/-- Total $\Delta$-modularity is monotone in $\Delta$. -/
theorem IsTotallyDeltaModular.mono {A : Matrix m n ℤ} {Δ₁ Δ₂ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ₁) (h : Δ₁ ≤ Δ₂) : A.IsTotallyDeltaModular Δ₂ :=
  fun k r c ↦ (hA k r c).trans (Int.ofNat_le.mpr h)

/-- The transpose of a totally $\Delta$-modular matrix is totally $\Delta$-modular. -/
theorem IsTotallyDeltaModular.transpose {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ) : Aᵀ.IsTotallyDeltaModular Δ := by
  intro k r c
  have hdet : (Aᵀ.submatrix r c).det = (A.submatrix c r).det := by
    rw [← det_transpose, transpose_submatrix, transpose_transpose]
  rw [hdet]
  exact hA k c r

theorem isTotallyDeltaModular_transpose_iff (A : Matrix m n ℤ) (Δ : ℕ) :
    Aᵀ.IsTotallyDeltaModular Δ ↔ A.IsTotallyDeltaModular Δ :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Any submatrix of a totally $\Delta$-modular matrix is totally $\Delta$-modular. -/
theorem IsTotallyDeltaModular.submatrix {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ) (r : m' → m) (c : n' → n) :
    (A.submatrix r c).IsTotallyDeltaModular Δ := by
  intro k r' c'
  rw [submatrix_submatrix]
  exact hA k (r ∘ r') (c ∘ c')

/-- Reindexing rows and columns preserves total $\Delta$-modularity. -/
theorem IsTotallyDeltaModular.reindex {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ) (em : m ≃ m') (en : n ≃ n') :
    (A.reindex em en).IsTotallyDeltaModular Δ :=
  hA.submatrix em.symm en.symm

theorem isTotallyDeltaModular_reindex_iff (A : Matrix m n ℤ) (em : m ≃ m') (en : n ≃ n')
    (Δ : ℕ) : (A.reindex em en).IsTotallyDeltaModular Δ ↔ A.IsTotallyDeltaModular Δ :=
  ⟨fun h ↦ by simpa using h.reindex em.symm en.symm, fun h ↦ h.reindex em en⟩

/-- Negating a totally $\Delta$-modular matrix preserves total $\Delta$-modularity. -/
theorem IsTotallyDeltaModular.neg {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ) : (-A).IsTotallyDeltaModular Δ := by
  intro k r c
  have hsub : (-A).submatrix r c = -(A.submatrix r c) := rfl
  rw [hsub, det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hA k r c

theorem isTotallyDeltaModular_neg_iff (A : Matrix m n ℤ) (Δ : ℕ) :
    (-A).IsTotallyDeltaModular Δ ↔ A.IsTotallyDeltaModular Δ :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

private lemma abs_det_switchMatrix_submatrix (X : Set m) (A : Matrix m n ℤ) {k : ℕ}
    (r : Fin k → m) (c : Fin k → n) :
    |((SignedGraph.switchMatrix X A).submatrix r c).det| = |(A.submatrix r c).det| := by
  classical
  let d : Fin k → ℤ := fun i ↦ if r i ∈ X then -1 else 1
  have hsub : (SignedGraph.switchMatrix X A).submatrix r c =
      diagonal d * A.submatrix r c := by
    ext i j
    simp only [submatrix_apply, SignedGraph.switchMatrix_apply, diagonal_mul, d]
    split_ifs <;> ring
  have hprod : |∏ i : Fin k, d i| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [d]
    split_ifs <;> simp
  rw [hsub, det_mul, det_diagonal, abs_mul, hprod, one_mul]

/-- Row sign-switching preserves total $\Delta$-modularity. -/
theorem IsTotallyDeltaModular.switchMatrix {A : Matrix m n ℤ} {Δ : ℕ}
    (hA : A.IsTotallyDeltaModular Δ) (X : Set m) :
    (SignedGraph.switchMatrix X A).IsTotallyDeltaModular Δ := by
  intro k r c
  rw [abs_det_switchMatrix_submatrix]
  exact hA k r c

theorem isTotallyDeltaModular_switchMatrix_iff (X : Set m) (A : Matrix m n ℤ) (Δ : ℕ) :
    (SignedGraph.switchMatrix X A).IsTotallyDeltaModular Δ ↔ A.IsTotallyDeltaModular Δ :=
  ⟨fun h ↦ by simpa [SignedGraph.switchMatrix_idem] using h.switchMatrix X,
    fun h ↦ h.switchMatrix X⟩

/-- The zero integer matrix is totally $\Delta$-modular for every $\Delta \ge 1$. -/
theorem IsTotallyDeltaModular.zero {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (0 : Matrix m n ℤ).IsTotallyDeltaModular Δ := by
  intro k r c
  cases k with
  | zero =>
    have hdet : ((0 : Matrix m n ℤ).submatrix r c).det = 1 := det_isEmpty
    rw [hdet, abs_one]
    exact_mod_cast hΔ
  | succ k' =>
    have hsub : (0 : Matrix m n ℤ).submatrix r c = 0 := rfl
    rw [hsub, det_zero, abs_zero]
    exact Int.natCast_nonneg Δ

theorem isTotallyDeltaModular_zero_iff (Δ : ℕ) :
    (0 : Matrix m n ℤ).IsTotallyDeltaModular Δ ↔ 1 ≤ Δ := by
  constructor
  · intro h
    by_contra hlt
    have h0 : Δ = 0 := by omega
    subst h0
    exact not_isTotallyDeltaModular_zero (0 : Matrix m n ℤ) h
  · exact IsTotallyDeltaModular.zero

/-- The identity integer matrix is totally unimodular. -/
theorem isTotallyUnimodular_one [DecidableEq n] :
    (1 : Matrix n n ℤ).IsTotallyUnimodular := by
  have hempty : (of Empty.elim : Matrix Empty n ℤ).IsTotallyUnimodular :=
    emptyRows_isTotallyUnimodular _
  have hfrom :
      (fromRows (of Empty.elim : Matrix Empty n ℤ) (1 : Matrix n n ℤ)).IsTotallyUnimodular :=
    (fromRows_one_isTotallyUnimodular_iff _).mpr hempty
  have hsub : (fromRows (of Empty.elim : Matrix Empty n ℤ) (1 : Matrix n n ℤ)).submatrix
      Sum.inr id = (1 : Matrix n n ℤ) := by
    ext i j
    simp
  rw [← hsub]
  exact hfrom.submatrix Sum.inr id

/-- The identity integer matrix is totally $\Delta$-modular for every $\Delta \ge 1$. -/
theorem IsTotallyDeltaModular.one [DecidableEq n] {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (1 : Matrix n n ℤ).IsTotallyDeltaModular Δ :=
  ((isTotallyDeltaModular_one_iff_isTotallyUnimodular (1 : Matrix n n ℤ)).mpr
    isTotallyUnimodular_one).mono hΔ

theorem isTotallyDeltaModular_one_iff [DecidableEq n] (Δ : ℕ) :
    (1 : Matrix n n ℤ).IsTotallyDeltaModular Δ ↔ 1 ≤ Δ := by
  constructor
  · intro h
    by_contra hlt
    have h0 : Δ = 0 := by omega
    subst h0
    exact not_isTotallyDeltaModular_zero (1 : Matrix n n ℤ) h
  · exact IsTotallyDeltaModular.one

end TotallyDeltaModular

section HasAtMostTwoNonzeroPerRow

variable {m n m' n' R : Type*}

/-- A matrix `A : Matrix m n R` has *at most two nonzero entries per row* if the support of every
row has extended cardinality at most `2`. -/
@[expose]
def HasAtMostTwoNonzeroPerRow [Zero R] (A : Matrix m n R) : Prop :=
  ∀ i : m, {j : n | A i j ≠ 0}.encard ≤ 2

theorem hasAtMostTwoNonzeroPerRow_def [Zero R] (A : Matrix m n R) :
    A.HasAtMostTwoNonzeroPerRow = (∀ i : m, {j : n | A i j ≠ 0}.encard ≤ 2) := rfl

@[simp, grind =]
theorem hasAtMostTwoNonzeroPerRow_iff [Zero R] (A : Matrix m n R) :
    A.HasAtMostTwoNonzeroPerRow ↔ ∀ i : m, {j : n | A i j ≠ 0}.encard ≤ 2 := Iff.rfl

/-- Selecting arbitrary rows and an injective subset of columns preserves having at most two
nonzero entries per row. -/
theorem HasAtMostTwoNonzeroPerRow.submatrix [Zero R] {A : Matrix m n R}
    (hA : A.HasAtMostTwoNonzeroPerRow) (r : m' → m) {c : n' → n} (hc : Function.Injective c) :
    (A.submatrix r c).HasAtMostTwoNonzeroPerRow := by
  intro i
  calc
    {j : n' | A (r i) (c j) ≠ 0}.encard
      = (c '' {j : n' | A (r i) (c j) ≠ 0}).encard := (hc.encard_image _).symm
    _ ≤ {j : n | A (r i) j ≠ 0}.encard := by
        apply Set.encard_le_encard
        rintro _ ⟨j, hj, rfl⟩
        exact hj
    _ ≤ 2 := hA (r i)

/-- Reindexing rows and columns preserves having at most two nonzero entries per row. -/
theorem HasAtMostTwoNonzeroPerRow.reindex [Zero R] {A : Matrix m n R}
    (hA : A.HasAtMostTwoNonzeroPerRow) (em : m ≃ m') (en : n ≃ n') :
    (A.reindex em en).HasAtMostTwoNonzeroPerRow :=
  hA.submatrix em.symm en.symm.injective

theorem hasAtMostTwoNonzeroPerRow_reindex_iff [Zero R] (A : Matrix m n R)
    (em : m ≃ m') (en : n ≃ n') :
    (A.reindex em en).HasAtMostTwoNonzeroPerRow ↔ A.HasAtMostTwoNonzeroPerRow :=
  ⟨fun h ↦ by simpa using h.reindex em.symm en.symm, fun h ↦ h.reindex em en⟩

/-- Negating a matrix over an additive group preserves having at most two nonzero entries per
row. -/
theorem HasAtMostTwoNonzeroPerRow.neg [AddGroup R] {A : Matrix m n R}
    (hA : A.HasAtMostTwoNonzeroPerRow) : (-A).HasAtMostTwoNonzeroPerRow := by
  intro i
  have hset : {j : n | (-A) i j ≠ 0} = {j : n | A i j ≠ 0} := by
    ext j
    simp
  rw [hset]
  exact hA i

theorem hasAtMostTwoNonzeroPerRow_neg_iff [AddGroup R] (A : Matrix m n R) :
    (-A).HasAtMostTwoNonzeroPerRow ↔ A.HasAtMostTwoNonzeroPerRow :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Row sign-switching preserves having at most two nonzero entries per row. -/
theorem HasAtMostTwoNonzeroPerRow.switchMatrix {A : Matrix m n ℤ}
    (hA : A.HasAtMostTwoNonzeroPerRow) (X : Set m) :
    (SignedGraph.switchMatrix X A).HasAtMostTwoNonzeroPerRow := by
  classical
  intro i
  have hset : {j : n | SignedGraph.switchMatrix X A i j ≠ 0} = {j : n | A i j ≠ 0} := by
    ext j
    simp only [Set.mem_ofPred_eq, SignedGraph.switchMatrix_apply]
    split_ifs <;> simp
  rw [hset]
  exact hA i

/-- The zero matrix has at most two nonzero entries per row. -/
theorem HasAtMostTwoNonzeroPerRow.zero [Zero R] :
    (0 : Matrix m n R).HasAtMostTwoNonzeroPerRow := by
  intro i
  simp

/-- The identity matrix has at most two nonzero entries per row. -/
theorem HasAtMostTwoNonzeroPerRow.one [DecidableEq n] [Zero R] [One R] :
    (1 : Matrix n n R).HasAtMostTwoNonzeroPerRow := by
  intro i
  calc
    {j : n | (1 : Matrix n n R) i j ≠ 0}.encard
      ≤ ({i} : Set n).encard := by
        apply Set.encard_le_encard
        intro j hj
        by_contra hji
        apply hj
        simp [one_apply_ne (Ne.symm hji)]
    _ = 1 := Set.encard_singleton i
    _ ≤ 2 := by norm_num

/-- Positive witness: the $3 \times 3$ identity matrix has at most two nonzero entries per row. -/
theorem hasAtMostTwoNonzeroPerRow_one_fin_three :
    (1 : Matrix (Fin 3) (Fin 3) ℤ).HasAtMostTwoNonzeroPerRow :=
  HasAtMostTwoNonzeroPerRow.one

/-- Negative witness: the $3 \times 3$ all-ones matrix does not have at most two nonzero entries
per row. -/
theorem not_hasAtMostTwoNonzeroPerRow_allOnes_fin_three :
    ¬ (Matrix.of fun (_ _ : Fin 3) ↦ (1 : ℤ)).HasAtMostTwoNonzeroPerRow := by
  intro h
  have h0 := h 0
  have hset : {j : Fin 3 | (Matrix.of fun (_ _ : Fin 3) ↦ (1 : ℤ)) 0 j ≠ 0} = Set.univ := by
    ext j
    simp
  rw [hset, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h0
  norm_num at h0

end HasAtMostTwoNonzeroPerRow

end Matrix

namespace SignedGraph

open scoped Matrix

section IncidenceDeltaModular

variable {α β : Type*} {Sg : SignedGraph α β}

/-- Every signed edge-vertex incidence matrix has at most two nonzero entries per row. -/
theorem IsSignedEdgeVertexIncidence.hasAtMostTwoNonzeroPerRow {A : Matrix β α ℤ}
    (hA : Sg.IsSignedEdgeVertexIncidence A) : A.HasAtMostTwoNonzeroPerRow := by
  intro e
  have hcol := hA.col_support_finite_and_ncard_le_two e
  have hset : {w : α | A e w ≠ 0} = {w : α | Aᵀ w e ≠ 0} := rfl
  rw [hset, ← hcol.1.cast_ncard_eq]
  exact_mod_cast hcol.2

/-- The transpose of `allNegTriangleIncidence` has at most two nonzero entries per row. -/
theorem hasAtMostTwoNonzeroPerRow_allNegTriangleIncidence_transpose :
    allNegTriangleIncidenceᵀ.HasAtMostTwoNonzeroPerRow :=
  isSignedEdgeVertexIncidence_allNegTriangleIncidence_transpose.hasAtMostTwoNonzeroPerRow

private lemma allNegTriangleIncidence_entry_zero_or_one (v : Fin 3) (e : Sym2 (Fin 3)) :
    allNegTriangleIncidence v e = 0 ∨ allNegTriangleIncidence v e = 1 := by
  rw [allNegTriangleIncidence_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma abs_det_fin_two_of_zero_one (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) : |B.det| ≤ 2 := by
  rw [Matrix.det_fin_two]
  rcases hB 0 0 with h00 | h00 <;> rcases hB 0 1 with h01 | h01 <;>
    rcases hB 1 0 with h10 | h10 <;> rcases hB 1 1 with h11 | h11 <;>
    simp [h00, h01, h10, h11]

private lemma zero_or_one_mul_three {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    a * b * c = 0 ∨ a * b * c = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

private lemma mul_three_eq_one_of_zero_one {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (h : a * b * c = 1) : a = 1 ∧ b = 1 ∧ c = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp_all

private lemma abs_det_fin_three_of_zero_one (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) : |B.det| ≤ 2 := by
  rw [Matrix.det_fin_three]
  set p1 := B 0 0 * B 1 1 * B 2 2
  set p2 := B 0 1 * B 1 2 * B 2 0
  set p3 := B 0 2 * B 1 0 * B 2 1
  set q1 := B 0 0 * B 1 2 * B 2 1
  set q2 := B 0 1 * B 1 0 * B 2 2
  set q3 := B 0 2 * B 1 1 * B 2 0
  have heq : p1 - q1 - q2 + p2 + p3 - q3 = (p1 + p2 + p3) - (q1 + q2 + q3) := by ring
  rw [heq]
  have hp1 := zero_or_one_mul_three (hB 0 0) (hB 1 1) (hB 2 2)
  have hp2 := zero_or_one_mul_three (hB 0 1) (hB 1 2) (hB 2 0)
  have hp3 := zero_or_one_mul_three (hB 0 2) (hB 1 0) (hB 2 1)
  have hq1 := zero_or_one_mul_three (hB 0 0) (hB 1 2) (hB 2 1)
  have hq2 := zero_or_one_mul_three (hB 0 1) (hB 1 0) (hB 2 2)
  have hq3 := zero_or_one_mul_three (hB 0 2) (hB 1 1) (hB 2 0)
  by_cases hp : p1 = 1 ∧ p2 = 1 ∧ p3 = 1
  · have h1 := mul_three_eq_one_of_zero_one (hB 0 0) (hB 1 1) (hB 2 2) hp.1
    have h2 := mul_three_eq_one_of_zero_one (hB 0 1) (hB 1 2) (hB 2 0) hp.2.1
    have h3 := mul_three_eq_one_of_zero_one (hB 0 2) (hB 1 0) (hB 2 1) hp.2.2
    have hval : (p1 + p2 + p3) - (q1 + q2 + q3) = 0 := by
      simp [p1, p2, p3, q1, q2, q3, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
        h3.1, h3.2.1, h3.2.2]
    rw [hval, abs_zero]
    norm_num
  · by_cases hq : q1 = 1 ∧ q2 = 1 ∧ q3 = 1
    · have h1 := mul_three_eq_one_of_zero_one (hB 0 0) (hB 1 2) (hB 2 1) hq.1
      have h2 := mul_three_eq_one_of_zero_one (hB 0 1) (hB 1 0) (hB 2 2) hq.2.1
      have h3 := mul_three_eq_one_of_zero_one (hB 0 2) (hB 1 1) (hB 2 0) hq.2.2
      have hval : (p1 + p2 + p3) - (q1 + q2 + q3) = 0 := by
        simp [p1, p2, p3, q1, q2, q3, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
          h3.1, h3.2.1, h3.2.2]
      rw [hval, abs_zero]
      norm_num
    · rw [abs_le]
      omega

/-- The incidence matrix of the all-negative triangle is totally $2$-modular. -/
theorem isTotallyDeltaModular_allNegTriangleIncidence_two :
    allNegTriangleIncidence.IsTotallyDeltaModular 2 := by
  intro k r c
  match k with
  | 0 =>
    have hdet : (allNegTriangleIncidence.submatrix r c).det = 1 := Matrix.det_isEmpty
    rw [hdet]
    norm_num
  | 1 =>
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    rcases allNegTriangleIncidence_entry_zero_or_one (r 0) (c 0) with h | h <;>
      · rw [h]; norm_num
  | 2 =>
    exact abs_det_fin_two_of_zero_one _ (fun i j ↦
      allNegTriangleIncidence_entry_zero_or_one (r i) (c j))
  | 3 =>
    exact abs_det_fin_three_of_zero_one _ (fun i j ↦
      allNegTriangleIncidence_entry_zero_or_one (r i) (c j))
  | k + 4 =>
    have hcard : Fintype.card (Fin 3) < Fintype.card (Fin (k + 4)) := by simp
    obtain ⟨i, j, hij, hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r hcard
    have hrow : (allNegTriangleIncidence.submatrix r c) i =
        (allNegTriangleIncidence.submatrix r c) j := by
      ext t
      simp [Matrix.submatrix_apply, hr]
    rw [Matrix.det_zero_of_row_eq hij hrow, abs_zero]
    norm_num

/-- The incidence matrix of the all-negative triangle is not totally $1$-modular (equivalently,
not totally unimodular), as its three non-loop edges form a $3 \times 3$ submatrix of determinant
`2`. -/
theorem not_isTotallyDeltaModular_allNegTriangleIncidence_one :
    ¬ allNegTriangleIncidence.IsTotallyDeltaModular 1 := by
  intro h
  let r : Fin 3 → Fin 3 := id
  let c : Fin 3 → Sym2 (Fin 3) := ![s(0, 1), s(1, 2), s(0, 2)]
  have hle := h 3 r c
  have hdet : (allNegTriangleIncidence.submatrix r c).det = 2 := by
    rw [Matrix.det_fin_three]
    simp [r, c, Matrix.submatrix_apply, allNegTriangleIncidence_apply]
  rw [hdet] at hle
  norm_num at hle

end IncidenceDeltaModular

end SignedGraph

namespace Optimization.IntegerProgramming

open scoped Matrix

section IntegerProgram

variable {m n : Type*} [Fintype n]

/-- An integer vector `x : n → ℤ` is *feasible* for the integer linear program `A *ᵥ x ≤ b`. -/
@[expose]
def IsIntegerProgramFeasible (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℤ) : Prop :=
  A *ᵥ x ≤ b

theorem isIntegerProgramFeasible_def (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℤ) :
    IsIntegerProgramFeasible A b x = (A *ᵥ x ≤ b) := rfl

@[simp, grind =]
theorem isIntegerProgramFeasible_iff (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℤ) :
    IsIntegerProgramFeasible A b x ↔ A *ᵥ x ≤ b := Iff.rfl

private lemma map_intCast_mulVec (A : Matrix m n ℤ) (x : n → ℤ) (i : m) :
    ((A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (x j : ℝ))) i = ((A *ᵥ x) i : ℝ) := by
  simp [Matrix.mulVec, dotProduct]

/-- An integer vector `x` satisfies `A *ᵥ x ≤ b` if and only if its real embedding lies in the
integer points of the corresponding half-space polyhedron. -/
theorem isIntegerProgramFeasible_iff_mem_polyhedron_inter_intPoints
    (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℤ) :
    IsIntegerProgramFeasible A b x ↔
      (fun i ↦ (x i : ℝ)) ∈
        (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩ intPoints n := by
  rw [isIntegerProgramFeasible_iff]
  constructor
  · intro hx
    refine ⟨?_, intCast_mem_intPoints x⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    rw [map_intCast_mulVec]
    exact Int.cast_le.mpr (hx i)
  · rintro ⟨hP, _⟩
    rw [Matrix.mem_halfspacePolyhedron_iff] at hP
    intro i
    have hi := hP i
    rw [map_intCast_mulVec] at hi
    exact Int.cast_le.mp hi

/-- The image of the integer-program feasible set in `n → ℝ` coincides with the integer points of
the half-space polyhedron of `(A, b)`. -/
theorem image_intCast_isIntegerProgramFeasible (A : Matrix m n ℤ) (b : m → ℤ) :
    Pi.intCastAddMonoidHom n '' {x : n → ℤ | IsIntegerProgramFeasible A b x} =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩ intPoints n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hfun : (Pi.intCastAddMonoidHom n x : n → ℝ) = fun i ↦ (x i : ℝ) := by
      ext i
      exact Pi.intCastAddMonoidHom_apply x i
    rw [hfun]
    exact (isIntegerProgramFeasible_iff_mem_polyhedron_inter_intPoints A b x).mp hx
  · rintro ⟨hP, hy⟩
    rw [intPoints_def] at hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    have hfun : (Pi.intCastAddMonoidHom n x : n → ℝ) = fun i ↦ (x i : ℝ) := by
      ext i
      exact Pi.intCastAddMonoidHom_apply x i
    rw [Set.mem_ofPred_eq, isIntegerProgramFeasible_iff_mem_polyhedron_inter_intPoints,
      ← hfun]
    exact ⟨hP, ⟨x, rfl⟩⟩

/-- The integer hull of the half-space polyhedron of `(A, b)` equals the convex hull of the real
embeddings of all feasible integer vectors. -/
theorem integerHull_halfspacePolyhedron_eq_convexHull_feasible
    (A : Matrix m n ℤ) (b : m → ℤ) :
    integerHull ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) =
      convexHull ℝ (Pi.intCastAddMonoidHom n '' {x : n → ℤ | IsIntegerProgramFeasible A b x}) := by
  rw [integerHull_def, image_intCast_isIntegerProgramFeasible]

/-- An integer vector `x : n → ℤ` is an *optimum* of maximizing `w ⬝ᵥ x` subject to `A *ᵥ x ≤ b`
if `x` is feasible and achieves at least as large an objective value as every feasible integer
vector `y`. -/
@[expose]
def IsIntegerProgramOptimum (A : Matrix m n ℤ) (b : m → ℤ) (w : n → ℤ) (x : n → ℤ) : Prop :=
  IsIntegerProgramFeasible A b x ∧
    ∀ y : n → ℤ, IsIntegerProgramFeasible A b y → w ⬝ᵥ y ≤ w ⬝ᵥ x

theorem isIntegerProgramOptimum_def (A : Matrix m n ℤ) (b : m → ℤ) (w : n → ℤ) (x : n → ℤ) :
    IsIntegerProgramOptimum A b w x =
      (IsIntegerProgramFeasible A b x ∧
        ∀ y : n → ℤ, IsIntegerProgramFeasible A b y → w ⬝ᵥ y ≤ w ⬝ᵥ x) := rfl

@[simp, grind =]
theorem isIntegerProgramOptimum_iff (A : Matrix m n ℤ) (b : m → ℤ) (w : n → ℤ) (x : n → ℤ) :
    IsIntegerProgramOptimum A b w x ↔
      IsIntegerProgramFeasible A b x ∧
        ∀ y : n → ℤ, IsIntegerProgramFeasible A b y → w ⬝ᵥ y ≤ w ⬝ᵥ x := Iff.rfl

/-- An integer program optimum is feasible. -/
theorem IsIntegerProgramOptimum.feasible {A : Matrix m n ℤ} {b : m → ℤ} {w x : n → ℤ}
    (hx : IsIntegerProgramOptimum A b w x) : IsIntegerProgramFeasible A b x :=
  hx.1

/-- Every feasible integer vector has objective value at most that of an optimum. -/
theorem IsIntegerProgramOptimum.le_dotProduct {A : Matrix m n ℤ} {b : m → ℤ} {w x y : n → ℤ}
    (hx : IsIntegerProgramOptimum A b w x) (hy : IsIntegerProgramFeasible A b y) :
    w ⬝ᵥ y ≤ w ⬝ᵥ x :=
  hx.2 y hy

/-- Any two optima of the same integer linear program achieve the same objective value. -/
theorem IsIntegerProgramOptimum.dotProduct_eq {A : Matrix m n ℤ} {b : m → ℤ} {w x y : n → ℤ}
    (hx : IsIntegerProgramOptimum A b w x) (hy : IsIntegerProgramOptimum A b w y) :
    w ⬝ᵥ x = w ⬝ᵥ y :=
  le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

/-- Positive witness: maximizing `x 0 + x 1 + x 2` over the triangle edge-inequality system
`x 0 + x 1 ≤ 1`, `x 1 + x 2 ≤ 1`, `x 0 + x 2 ≤ 1` attains its integer optimum at `![1, 0, 0]`. -/
theorem isIntegerProgramOptimum_triangle :
    IsIntegerProgramOptimum
      (Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] : Matrix (Fin 3) (Fin 3) ℤ)
      (![1, 1, 1] : Fin 3 → ℤ)
      (![1, 1, 1] : Fin 3 → ℤ)
      (![1, 0, 0] : Fin 3 → ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [isIntegerProgramFeasible_iff]
    intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro y hy
    rw [isIntegerProgramFeasible_iff] at hy
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 ⊢
    omega

/-- Negative witness: `0` is feasible for the triangle edge-inequality system but is not optimal
for the all-ones objective. -/
theorem not_isIntegerProgramOptimum_triangle_zero :
    ¬ IsIntegerProgramOptimum
      (Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] : Matrix (Fin 3) (Fin 3) ℤ)
      (![1, 1, 1] : Fin 3 → ℤ)
      (![1, 1, 1] : Fin 3 → ℤ)
      (0 : Fin 3 → ℤ) := by
  intro h
  have hle := h.2 ![1, 0, 0] isIntegerProgramOptimum_triangle.1
  simp [dotProduct, Fin.sum_univ_three] at hle

end IntegerProgram

section MaxWeightedIndepSet

variable {V : Type*}

/-- A finite vertex set `S : Finset V` is a *maximum weighted independent set* of `G` with respect
to integer vertex weights `w : V → ℤ` if `S` is an independent set of `G` maximizing
`∑ v ∈ S, w v` among all finite independent sets of `G`. -/
@[expose]
def IsMaxWeightedIndepSet (G : SimpleGraph V) (w : V → ℤ) (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧
    ∀ T : Finset V, G.IsIndepSet (T : Set V) → (∑ v ∈ T, w v) ≤ (∑ v ∈ S, w v)

theorem isMaxWeightedIndepSet_def (G : SimpleGraph V) (w : V → ℤ) (S : Finset V) :
    IsMaxWeightedIndepSet G w S =
      (G.IsIndepSet (S : Set V) ∧
        ∀ T : Finset V, G.IsIndepSet (T : Set V) → (∑ v ∈ T, w v) ≤ (∑ v ∈ S, w v)) := rfl

@[simp, grind =]
theorem isMaxWeightedIndepSet_iff (G : SimpleGraph V) (w : V → ℤ) (S : Finset V) :
    IsMaxWeightedIndepSet G w S ↔
      G.IsIndepSet (S : Set V) ∧
        ∀ T : Finset V, G.IsIndepSet (T : Set V) → (∑ v ∈ T, w v) ≤ (∑ v ∈ S, w v) := Iff.rfl

/-- A maximum weighted independent set is an independent set. -/
theorem IsMaxWeightedIndepSet.isIndepSet {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    (hS : IsMaxWeightedIndepSet G w S) : G.IsIndepSet (S : Set V) :=
  hS.1

/-- Any finite independent set has total weight at most that of a maximum weighted independent
set. -/
theorem IsMaxWeightedIndepSet.sum_le {G : SimpleGraph V} {w : V → ℤ} {S T : Finset V}
    (hS : IsMaxWeightedIndepSet G w S) (hT : G.IsIndepSet (T : Set V)) :
    (∑ v ∈ T, w v) ≤ (∑ v ∈ S, w v) :=
  hS.2 T hT

/-- Any two maximum weighted independent sets of `(G, w)` have equal total weight. -/
theorem IsMaxWeightedIndepSet.sum_eq {G : SimpleGraph V} {w : V → ℤ} {S T : Finset V}
    (hS : IsMaxWeightedIndepSet G w S) (hT : IsMaxWeightedIndepSet G w T) :
    (∑ v ∈ S, w v) = (∑ v ∈ T, w v) :=
  le_antisymm (hT.2 S hS.1) (hS.2 T hT.1)

/-- The total weight of any maximum weighted independent set is nonnegative. -/
theorem IsMaxWeightedIndepSet.nonneg_sum {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    (hS : IsMaxWeightedIndepSet G w S) : 0 ≤ ∑ v ∈ S, w v := by
  have hempty : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp
  simpa using hS.2 ∅ hempty

/-- Every vertex belonging to a maximum weighted independent set has nonnegative weight. -/
theorem IsMaxWeightedIndepSet.weight_nonneg_of_mem {G : SimpleGraph V} {w : V → ℤ}
    {S : Finset V} (hS : IsMaxWeightedIndepSet G w S) {v : V} (hv : v ∈ S) : 0 ≤ w v := by
  classical
  have herase : G.IsIndepSet ((S.erase v : Finset V) : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    exact (G.isIndepSet_iff.mp hS.1).mono (by simp)
  have hle := hS.2 (S.erase v) herase
  have hsum : ∑ u ∈ S.erase v, w u + w v = ∑ u ∈ S, w u := Finset.sum_erase_add S w hv
  omega

/-- Every simple graph on a finite vertex type admits a maximum weighted independent set for any
integer vertex weight function. -/
theorem exists_isMaxWeightedIndepSet [Finite V] (G : SimpleGraph V) (w : V → ℤ) :
    ∃ S : Finset V, IsMaxWeightedIndepSet G w S := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let I : Finset (Finset V) := Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)
  have hne : I.Nonempty := ⟨∅, by simp [I]⟩
  obtain ⟨S, hSI, hmax⟩ := Finset.exists_max_image I (fun S ↦ ∑ v ∈ S, w v) hne
  refine ⟨S, (Finset.mem_filter.mp hSI).2, fun T hT ↦ ?_⟩
  exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

/-- Positive witness: `{1}` is a maximum weighted independent set of `SimpleGraph.cycleGraph 3`
for the vertex weights `![2, 5, 3]`. -/
theorem isMaxWeightedIndepSet_cycleGraph_three :
    IsMaxWeightedIndepSet (SimpleGraph.cycleGraph 3) (![2, 5, 3] : Fin 3 → ℤ) {1} := by
  refine ⟨by simp, fun T hT ↦ ?_⟩
  rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.isIndepSet_iff] at hT
  have hsub : (T : Set (Fin 3)).Subsingleton := by
    intro u hu v hv
    by_contra huv
    exact hT hu hv huv huv
  by_cases hTe : T = ∅
  · subst hTe
    simp
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
    have hTu : T = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv ↦ hsub hv hu⟩
    subst hTu
    fin_cases u <;> simp

/-- Negative witness: `{0}` is not a maximum weighted independent set of
`SimpleGraph.cycleGraph 3` for the vertex weights `![2, 5, 3]`. -/
theorem not_isMaxWeightedIndepSet_cycleGraph_three_zero :
    ¬ IsMaxWeightedIndepSet (SimpleGraph.cycleGraph 3) (![2, 5, 3] : Fin 3 → ℤ) {0} := by
  intro h
  have hle := h.2 {1} (by simp)
  simp at hle

end MaxWeightedIndepSet

end Optimization.IntegerProgramming

end
