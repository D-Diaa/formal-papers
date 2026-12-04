module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import PaperLib.Combinatorics.GraphMinor.BrambleDuality
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Balanced Cut-Rank, Neighborhood Equivalence Classes, and Biclique-Free Treewidth

Block-matrix rank inequalities, two-set graph cut-rank, neighborhood trace families and
Sauer–Shelah VC-dimension bounds, balanced bipartitions, minimum balanced cut-rank,
rank-expansion, rank-width upper bounds on induced balanced cut-rank, and Gurski–Wanke's
exponential treewidth bound for $K_{t,t}$-free graphs of bounded rank-width.

## Main definitions

* `PaperLib.SimpleGraph.cutMatrixPair`, `PaperLib.SimpleGraph.cutRankPairOver`,
  `PaperLib.SimpleGraph.cutRankPair`: cross-adjacency matrices and cut-rank between arbitrary
  vertex subsets `X, Y : Set V` over fields and `ZMod 2`.
* `PaperLib.SimpleGraph.neighborTraceFamily`, `PaperLib.SimpleGraph.neighborClassCard`:
  neighborhood intersection trace family on `X` induced by `Y`, and cardinality of neighborhood
  equivalence classes.
* `PaperLib.SimpleGraph.IsBalancedBipartition`, `PaperLib.SimpleGraph.minBalancedCutRank`,
  `PaperLib.SimpleGraph.rankExpansion`: `(1/3, 2/3)`-balanced vertex bipartitions, minimum
  balanced binary cut-rank, and binary rank-expansion.

## Main results

* `PaperLib.Matrix.rank_add_rank_le_rank_fromBlocks_add`,
  `PaperLib.Matrix.submatrixRank_disjoint_add_le`: $2 \times 2$ block-matrix rank inequality from
  Frobenius's rank inequality over fields.
* `PaperLib.SimpleGraph.cutRankPair_inter_add_le`: $2 \times 2$ partition cut-rank inequality
  `G.cutRankPair (A ∩ X) (A ∩ Y) + G.cutRankPair (B ∩ X) (B ∩ Y) ≤
    G.cutRankPair X Y + G.cutRankPair A B`.
* `PaperLib.SimpleGraph.card_neighborTraceFamily_le_sum_vcDim`,
  `PaperLib.SimpleGraph.cutRankPair_le_neighborClassCard`,
  `PaperLib.SimpleGraph.neighborClassCard_le_two_pow_cutRankPair`,
  `PaperLib.SimpleGraph.exists_subset_ncard_eq_cutRankPair`,
  `PaperLib.SimpleGraph.neighborClassCard_eq_of_cutRankPair_eq`,
  `PaperLib.SimpleGraph.exists_subset_forall_neighborSet_inter_eq`: Sauer–Shelah VC bound,
  linear-algebraic rank vs. neighborhood-class bounds, row-basis invariance, and representative
  compression.
* `PaperLib.SimpleGraph.IsRankLayout.exists_adj_isBalancedBipartition`,
  `PaperLib.SimpleGraph.minBalancedCutRank_le_rankwidth`,
  `PaperLib.SimpleGraph.minBalancedCutRank_induce_le_rankwidth`: every subcubic rank layout on at
  least two vertices has a `(1/3, 2/3)`-balanced tree-edge cut, bounding minimum balanced cut-rank
  on all induced subgraphs by rank-width.
* `PaperLib.SimpleGraph.treewidth_le_of_rankwidth_le_of_isEmpty_copy_completeBipartiteGraph`:
  Gurski–Wanke's theorem bounding `G.treewidth` by `3 * (t - 1) * 2 ^ k` whenever
  `G.rankwidth ≤ k` and `G` contains no `K_{t,t}` subgraph (`1 ≤ t`).

## References

* Frank Gurski and Egon Wanke, *The tree-width of clique-width bounded graphs without $K_{n,n}$*,
  in *Graph-Theoretic Concepts in Computer Science (WG 2000)*, Lecture Notes in Comput. Sci.
  **1928**, Springer, 2000, 196–205.
* Sang-il Oum and Paul Seymour, *Approximating clique-width and branch-width*, *J. Combin. Theory
  Ser. B* **96** (2006), no. 4, 514–528.
* Norbert Sauer, *On the density of families of sets*, *J. Combinatorial Theory Ser. A* **13**
  (1972), 145–147.
* Saharon Shelah, *A combinatorial problem; stability and order for models and theories in
  infinitary languages*, *Pacific J. Math.* **41** (1972), 247–261.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.Matrix

open scoped _root_.Matrix

section BlockRank

variable {K m₁ m₂ n₁ n₂ R C : Type*}

/-- **Block-matrix rank inequality.** Over a field `K`, for conforming blocks
`A : Matrix m₁ n₁ K`, `B : Matrix m₁ n₂ K`, `C : Matrix m₂ n₁ K`, and `D : Matrix m₂ n₂ K`,
`A.rank + D.rank ≤ (Matrix.fromBlocks A B C D).rank + B.rank`. -/
theorem rank_add_rank_le_rank_fromBlocks_add [Field K] [Finite m₁] [Finite m₂]
    [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₁ n₂ K) (C : Matrix m₂ n₁ K) (D : Matrix m₂ n₂ K) :
    A.rank + D.rank ≤ (Matrix.fromBlocks A B C D).rank + B.rank := by
  classical
  let _ : Fintype m₁ := Fintype.ofFinite m₁
  let _ : Fintype m₂ := Fintype.ofFinite m₂
  let M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K := Matrix.fromBlocks A B C D
  let U : Matrix m₁ (m₁ ⊕ m₂) K :=
    (1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) K).submatrix Sum.inl id
  let W : Matrix (n₁ ⊕ n₂) n₂ K :=
    (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) K).submatrix id Sum.inr
  have hUM : U * M = M.submatrix Sum.inl id := by
    ext i j
    simp [U, Matrix.mul_apply, Matrix.one_apply]
  have hMW : M * W = M.submatrix id Sum.inr := by
    ext i j
    simp [W, Matrix.mul_apply, Matrix.one_apply]
  have hUMW : U * M * W = B := by
    ext i j
    have h1 : (U * M * W) i j = ((U * M) * W) i j := rfl
    rw [h1, hUM]
    simp [W, M, Matrix.mul_apply, Matrix.one_apply]
  have hA_sub : (U * M).submatrix id Sum.inl = A := by
    rw [hUM]
    ext i j
    rfl
  have hD_sub : (M * W).submatrix Sum.inr id = D := by
    rw [hMW]
    ext i j
    rfl
  have hA : A.rank ≤ (U * M).rank := by
    rw [← hA_sub]
    exact Matrix.rank_submatrix_le (U * M) id Sum.inl
  have hD : D.rank ≤ (M * W).rank := by
    rw [← hD_sub]
    exact Matrix.rank_submatrix_le (M * W) Sum.inr id
  have hfrob := _root_.Matrix.rank_mul_add_rank_mul_le U M W
  rw [hUMW] at hfrob
  change A.rank + D.rank ≤ M.rank + B.rank
  omega

/-- Subset-indexed formulation of the $2 \times 2$ block-matrix rank inequality for disjoint row
subsets `R₁, R₂ : Set R` and disjoint column subsets `C₁, C₂ : Set C`. -/
theorem submatrixRank_disjoint_add_le [Field K] [Finite R] [Finite C]
    (M : Matrix R C K) {R₁ R₂ : Set R} {C₁ C₂ : Set C}
    (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂) :
    M.submatrixRank R₁ C₁ + M.submatrixRank R₂ C₂ ≤
      M.submatrixRank (R₁ ∪ R₂) (C₁ ∪ C₂) + M.submatrixRank R₁ C₂ := by
  classical
  let _ : Fintype R₁ := Fintype.ofFinite R₁
  let _ : Fintype R₂ := Fintype.ofFinite R₂
  let _ : Fintype C₁ := Fintype.ofFinite C₁
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  let _ : Fintype ↥(R₁ ∪ R₂) := Fintype.ofFinite _
  let _ : Fintype ↥(C₁ ∪ C₂) := Fintype.ofFinite _
  rw [Matrix.submatrixRank_eq_rank, Matrix.submatrixRank_eq_rank,
    Matrix.submatrixRank_eq_rank, Matrix.submatrixRank_eq_rank]
  let A := M.submatrix (Subtype.val : R₁ → R) (Subtype.val : C₁ → C)
  let B := M.submatrix (Subtype.val : R₁ → R) (Subtype.val : C₂ → C)
  let C' := M.submatrix (Subtype.val : R₂ → R) (Subtype.val : C₁ → C)
  let D := M.submatrix (Subtype.val : R₂ → R) (Subtype.val : C₂ → C)
  have hfb :
      M.submatrix (Subtype.val : ↥(R₁ ∪ R₂) → R) (Subtype.val : ↥(C₁ ∪ C₂) → C) =
        (Matrix.fromBlocks A B C' D).submatrix (Equiv.Set.union hR) (Equiv.Set.union hC) := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Matrix.submatrix_apply, Equiv.Set.union, Equiv.Set.union', Equiv.coe_fn_mk]
    split_ifs <;> rfl
  have hrk :
      (M.submatrix (Subtype.val : ↥(R₁ ∪ R₂) → R)
        (Subtype.val : ↥(C₁ ∪ C₂) → C)).rank =
        (Matrix.fromBlocks A B C' D).rank := by
    rw [hfb, Matrix.rank_submatrix]
  rw [hrk]
  exact rank_add_rank_le_rank_fromBlocks_add A B C' D

end BlockRank

end PaperLib.Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped _root_.Matrix Finset

section CutRankPair

variable {V : Type*}

/-- The cross-adjacency matrix `cutMatrixPair K G X Y : Matrix X Y K` between vertex subsets
`X, Y : Set V` of `G : SimpleGraph V`, with `(u, v)`-entry `1` if `G.Adj u.1 v.1` and `0`
otherwise. -/
noncomputable def cutMatrixPair (K : Type*) [Zero K] [One K] (G : SimpleGraph V)
    (X Y : Set V) : Matrix X Y K :=
  let _ := Classical.decRel G.Adj
  Matrix.of fun u v ↦ if G.Adj u.1 v.1 then 1 else 0

/-- Entry evaluation of `PaperLib.SimpleGraph.cutMatrixPair`. -/
@[simp, grind =]
theorem cutMatrixPair_apply (K : Type*) [Zero K] [One K] (G : SimpleGraph V)
    (X Y : Set V) (u : X) (v : Y) [Decidable (G.Adj u.1 v.1)] :
    cutMatrixPair K G X Y u v = if G.Adj u.1 v.1 then 1 else 0 := by
  unfold cutMatrixPair
  rw [Matrix.of_apply]
  congr

/-- The `K`-cut-rank `cutRankPairOver K G X Y` of the cross-adjacency matrix between `X` and `Y`. -/
noncomputable def cutRankPairOver (K : Type*) [Semiring K] (G : SimpleGraph V)
    (X Y : Set V) : ℕ :=
  (cutMatrixPair K G X Y).cRank.toNat

/-- Whenever `Y` carries a `Fintype` instance, `cutRankPairOver K G X Y` agrees with
`(cutMatrixPair K G X Y).rank`. -/
theorem cutRankPairOver_eq_rank (K : Type*) [CommSemiring K] (G : SimpleGraph V)
    (X Y : Set V) [Fintype Y] :
    cutRankPairOver K G X Y = (cutMatrixPair K G X Y).rank := by
  unfold cutRankPairOver
  exact Matrix.cRank_toNat_eq_rank _

/-- The binary (`ZMod 2`) cut-rank `cutRankPair G X Y` between subsets `X, Y : Set V`. -/
@[expose] noncomputable def cutRankPair (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  cutRankPairOver (ZMod 2) G X Y

/-- On `(S, Sᶜ)`, `cutRankPair G S Sᶜ` agrees with `G.cutRank S`. -/
@[simp]
theorem cutRankPair_compl_right (G : SimpleGraph V) (S : Set V) :
    cutRankPair G S Sᶜ = G.cutRank S := by
  unfold cutRankPair cutRankPairOver cutMatrixPair
  rw [SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_def, SimpleGraph.cutMatrix_def]

/-- For any complementary bipartition `Disjoint X Y` and `X ∪ Y = Set.univ`,
`cutRankPair G X Y = G.cutRank X`. -/
theorem cutRankPair_eq_cutRank_of_isCompl (G : SimpleGraph V) {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ) :
    cutRankPair G X Y = G.cutRank X := by
  have hY : Y = Xᶜ := by
    ext v
    simp only [Set.mem_compl_iff]
    exact ⟨fun hvY hvX ↦ Set.disjoint_left.mp hdisj hvX hvY,
      fun hnotX ↦ (huniv ▸ Set.mem_univ v).resolve_left hnotX⟩
  subst hY
  exact cutRankPair_compl_right G X

private lemma matrix_rank_eq_zero_iff {R C K : Type*} [Field K] [Fintype C] {A : Matrix R C K} :
    A.rank = 0 ↔ A = 0 := by
  let _ : Module.Finite K (Submodule.span K (Set.range A.col)) :=
    Module.Finite.span_of_finite K (Set.finite_range A.col)
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    exact congrFun (h (A.col j) ⟨j, rfl⟩) i
  · subst h
    rintro _ ⟨j, rfl⟩
    rfl

private lemma matrix_rank_add_le {R C K : Type*} [Field K] [Fintype C] (A B : Matrix R C K) :
    (A + B).rank ≤ A.rank + B.rank := by
  let _ : Module.Finite K (Submodule.span K (Set.range A.col)) :=
    Module.Finite.span_of_finite K (Set.finite_range A.col)
  let _ : Module.Finite K (Submodule.span K (Set.range B.col)) :=
    Module.Finite.span_of_finite K (Set.finite_range B.col)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span K (Set.range (A + B).col) ≤
      Submodule.span K (Set.range A.col) ⊔ Submodule.span K (Set.range B.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change A.col j + B.col j ∈ _
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (Set.range A.col)) (Submodule.span K (Set.range B.col))
  have hm := Submodule.finrank_mono hle
  omega

/-- Left-empty vanishing of `cutRankPair`. -/
@[simp]
theorem cutRankPair_empty_left [Finite V] (G : SimpleGraph V) (Y : Set V) :
    cutRankPair G ∅ Y = 0 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [cutRankPair, cutRankPairOver_eq_rank, matrix_rank_eq_zero_iff]
  ext ⟨_, hx⟩ _
  exact hx.elim

/-- Right-empty vanishing of `cutRankPair`. -/
@[simp]
theorem cutRankPair_empty_right [Finite V] (G : SimpleGraph V) (X : Set V) :
    cutRankPair G X ∅ = 0 := by
  let _ : Fintype (∅ : Set V) := Fintype.ofFinite _
  rw [cutRankPair, cutRankPairOver_eq_rank, matrix_rank_eq_zero_iff]
  ext _ ⟨_, hy⟩
  exact hy.elim

/-- Symmetry of `cutRankPair` on finite graphs: `cutRankPair G X Y = cutRankPair G Y X`. -/
theorem cutRankPair_symm [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    cutRankPair G X Y = cutRankPair G Y X := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [cutRankPair, cutRankPair, cutRankPairOver_eq_rank, cutRankPairOver_eq_rank]
  have htr : cutMatrixPair (ZMod 2) G Y X = (cutMatrixPair (ZMod 2) G X Y)ᵀ := by
    classical
    ext y x
    simp [adj_comm]
  rw [htr, Matrix.rank_transpose]

/-- Monotonicity of `cutRankPair` under shrinking both row and column vertex sets. -/
theorem cutRankPair_mono [Finite V] (G : SimpleGraph V) {X' X Y' Y : Set V}
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    cutRankPair G X' Y' ≤ cutRankPair G X Y := by
  let _ : Fintype Y' := Fintype.ofFinite Y'
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [cutRankPair, cutRankPair, cutRankPairOver_eq_rank, cutRankPairOver_eq_rank]
  have hsub :
      cutMatrixPair (ZMod 2) G X' Y' =
        (cutMatrixPair (ZMod 2) G X Y).submatrix (Set.inclusion hX) (Set.inclusion hY) := by
    classical
    ext u v
    simp [Set.inclusion]
  rw [hsub]
  exact Matrix.rank_submatrix_le _ _ _

/-- Left union subadditivity:
`cutRankPair G (X₁ ∪ X₂) Y ≤ cutRankPair G X₁ Y + cutRankPair G X₂ Y`. -/
theorem cutRankPair_union_left_le [Finite V] (G : SimpleGraph V) (X₁ X₂ Y : Set V) :
    cutRankPair G (X₁ ∪ X₂) Y ≤ cutRankPair G X₁ Y + cutRankPair G X₂ Y := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [cutRankPair, cutRankPair, cutRankPair, cutRankPairOver_eq_rank,
    cutRankPairOver_eq_rank, cutRankPairOver_eq_rank]
  let A₁ : Matrix ↥(X₁ ∪ X₂) Y (ZMod 2) :=
    Matrix.of fun u v ↦ if u.1 ∈ X₁ ∧ G.Adj u.1 v.1 then 1 else 0
  let A₂ : Matrix ↥(X₁ ∪ X₂) Y (ZMod 2) :=
    Matrix.of fun u v ↦ if u.1 ∉ X₁ ∧ G.Adj u.1 v.1 then 1 else 0
  have hsum : cutMatrixPair (ZMod 2) G (X₁ ∪ X₂) Y = A₁ + A₂ := by
    ext u v
    by_cases hu : u.1 ∈ X₁ <;> simp [A₁, A₂, hu]
  have hA₁ : A₁.rank ≤ (cutMatrixPair (ZMod 2) G X₁ Y).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    let f : (X₁ → ZMod 2) →ₗ[ZMod 2] (↥(X₁ ∪ X₂) → ZMod 2) :=
      { toFun := fun w u ↦ if hu : u.1 ∈ X₁ then w ⟨u.1, hu⟩ else 0
        map_add' := fun w₁ w₂ ↦ by ext u; by_cases hu : u.1 ∈ X₁ <;> simp [hu]
        map_smul' := fun c w ↦ by ext u; by_cases hu : u.1 ∈ X₁ <;> simp [hu] }
    have hmap : Submodule.span (ZMod 2) (Set.range A₁.col) =
        Submodule.map f (Submodule.span (ZMod 2)
          (Set.range (cutMatrixPair (ZMod 2) G X₁ Y).col)) := by
      rw [LinearMap.map_span]
      congr 1
      ext z
      simp only [Set.mem_range, Set.mem_image]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨(cutMatrixPair (ZMod 2) G X₁ Y).col y, ⟨y, rfl⟩, ?_⟩,
        fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, ?_⟩⟩
      · rw [← hy]
        ext u
        by_cases hu : u.1 ∈ X₁ <;> simp [f, A₁, hu]
      · rw [← hy]
        ext u
        by_cases hu : u.1 ∈ X₁ <;> simp [f, A₁, hu]
    let W := Submodule.span (ZMod 2) (Set.range (cutMatrixPair (ZMod 2) G X₁ Y).col)
    let _ : Module.Finite (ZMod 2) W :=
      Module.Finite.span_of_finite _ (Set.finite_range _)
    have hrng : Submodule.map f W = LinearMap.range (f.domRestrict W) := by
      ext z
      simp [Submodule.mem_map]
    rw [hmap, hrng]
    have hfr := (f.domRestrict W).finrank_range_add_finrank_ker
    change _ ≤ Module.finrank (ZMod 2) W
    omega
  have hA₂ : A₂.rank ≤ (cutMatrixPair (ZMod 2) G X₂ Y).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    let g : (X₂ → ZMod 2) →ₗ[ZMod 2] (↥(X₁ ∪ X₂) → ZMod 2) :=
      { toFun := fun w u ↦ if hu : u.1 ∉ X₁ then
          w ⟨u.1, u.2.resolve_left hu⟩ else 0
        map_add' := fun w₁ w₂ ↦ by ext u; by_cases hu : u.1 ∈ X₁ <;> simp [hu]
        map_smul' := fun c w ↦ by ext u; by_cases hu : u.1 ∈ X₁ <;> simp [hu] }
    have hmap : Submodule.span (ZMod 2) (Set.range A₂.col) =
        Submodule.map g (Submodule.span (ZMod 2)
          (Set.range (cutMatrixPair (ZMod 2) G X₂ Y).col)) := by
      rw [LinearMap.map_span]
      congr 1
      ext z
      simp only [Set.mem_range, Set.mem_image]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨(cutMatrixPair (ZMod 2) G X₂ Y).col y, ⟨y, rfl⟩, ?_⟩,
        fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, ?_⟩⟩
      · rw [← hy]
        ext u
        by_cases hu : u.1 ∈ X₁ <;> simp [g, A₂, hu]
      · rw [← hy]
        ext u
        by_cases hu : u.1 ∈ X₁ <;> simp [g, A₂, hu]
    let W := Submodule.span (ZMod 2) (Set.range (cutMatrixPair (ZMod 2) G X₂ Y).col)
    let _ : Module.Finite (ZMod 2) W :=
      Module.Finite.span_of_finite _ (Set.finite_range _)
    have hrng : Submodule.map g W = LinearMap.range (g.domRestrict W) := by
      ext z
      simp [Submodule.mem_map]
    rw [hmap, hrng]
    have hfr := (g.domRestrict W).finrank_range_add_finrank_ker
    change _ ≤ Module.finrank (ZMod 2) W
    omega
  rw [hsum]
  exact (matrix_rank_add_le A₁ A₂).trans (Nat.add_le_add hA₁ hA₂)

/-- Right union subadditivity:
`cutRankPair G X (Y₁ ∪ Y₂) ≤ cutRankPair G X Y₁ + cutRankPair G X Y₂`. -/
theorem cutRankPair_union_right_le [Finite V] (G : SimpleGraph V) (X Y₁ Y₂ : Set V) :
    cutRankPair G X (Y₁ ∪ Y₂) ≤ cutRankPair G X Y₁ + cutRankPair G X Y₂ := by
  rw [cutRankPair_symm G X (Y₁ ∪ Y₂), cutRankPair_symm G X Y₁, cutRankPair_symm G X Y₂]
  exact cutRankPair_union_left_le G Y₁ Y₂ X

/-- Induced-subgraph `cutRankPair` coincides with `cutRankPair` of the ambient vertex images. -/
theorem cutRankPair_induce_eq [Finite V] (G : SimpleGraph V) (U : Set V) (A B : Set U) :
    cutRankPair (G.induce U) A B =
      cutRankPair G (Subtype.val '' A) (Subtype.val '' B) := by
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype ↥(Subtype.val '' B) := Fintype.ofFinite _
  rw [cutRankPair, cutRankPair, cutRankPairOver_eq_rank, cutRankPairOver_eq_rank]
  let er : A ≃ ↥(Subtype.val '' A) := Equiv.Set.image Subtype.val A Subtype.val_injective
  let ec : B ≃ ↥(Subtype.val '' B) := Equiv.Set.image Subtype.val B Subtype.val_injective
  have hsub :
      (cutMatrixPair (ZMod 2) G (Subtype.val '' A) (Subtype.val '' B)).submatrix er ec =
        cutMatrixPair (ZMod 2) (G.induce U) A B := by
    classical
    ext a b
    simp [er, ec]
  rw [← hsub, Matrix.rank_submatrix]

/-- **$2 \times 2$ partition cut-rank inequality.** If `A, B : Set V` are disjoint and cover
both `X` and `Y`, then
`cutRankPair G (A ∩ X) (A ∩ Y) + cutRankPair G (B ∩ X) (B ∩ Y) ≤
  cutRankPair G X Y + cutRankPair G A B`. -/
theorem cutRankPair_inter_add_le [Finite V] (G : SimpleGraph V) {X Y A B : Set V}
    (hdisj : Disjoint A B) (hX : X ⊆ A ∪ B) (hY : Y ⊆ A ∪ B) :
    cutRankPair G (A ∩ X) (A ∩ Y) + cutRankPair G (B ∩ X) (B ∩ Y) ≤
      cutRankPair G X Y + cutRankPair G A B := by
  classical
  have hM : ∀ S T : Set V, cutRankPair G S T = (G.adjMatrix (ZMod 2)).submatrixRank S T := by
    intro S T
    let _ : Fintype T := Fintype.ofFinite T
    rw [cutRankPair, cutRankPairOver_eq_rank, Matrix.submatrixRank_eq_rank]
    congr 1
  have hXu : (A ∩ X) ∪ (B ∩ X) = X := by
    rw [← Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_right hX]
  have hYu : (A ∩ Y) ∪ (B ∩ Y) = Y := by
    rw [← Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_right hY]
  have hR : Disjoint (A ∩ X) (B ∩ X) :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  have hC : Disjoint (A ∩ Y) (B ∩ Y) :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  have hblk := PaperLib.Matrix.submatrixRank_disjoint_add_le (G.adjMatrix (ZMod 2)) hR hC
  rw [hXu, hYu, ← hM, ← hM, ← hM, ← hM] at hblk
  exact hblk.trans (Nat.add_le_add_left
    (cutRankPair_mono G Set.inter_subset_left Set.inter_subset_left) _)

end CutRankPair

/-! ### Neighborhood trace families, VC-dimension bounds, and representative compression -/

section NeighborhoodEquivalence

variable {V : Type*}

/-- The finitary trace family `{N_G(y) ∩ X | y ∈ Y}` viewed as subsets of `↥X`. -/
def neighborTraceFamily [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Finset (Finset {x // x ∈ X}) :=
  Y.image fun y ↦ Finset.univ.filter fun x : {x // x ∈ X} ↦ G.Adj x.1 y

/-- The number of distinct `X`-neighborhood equivalence classes `{N_G(y) ∩ X | y ∈ Y}`. -/
noncomputable def neighborClassCard (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  ({S : Set V | ∃ y ∈ Y, S = G.neighborSet y ∩ X}).ncard

/-- `neighborTraceFamily` has cardinality equal to `neighborClassCard`. -/
theorem card_neighborTraceFamily_eq_neighborClassCard [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    #(neighborTraceFamily G X Y) = neighborClassCard G (X : Set V) (Y : Set V) := by
  let f : Finset {x // x ∈ X} → Set V := fun F ↦ Subtype.val '' (F : Set {x // x ∈ X})
  have hinj : Function.Injective f := by
    intro F₁ F₂ h
    have hset : (F₁ : Set {x // x ∈ X}) = (F₂ : Set {x // x ∈ X}) :=
      Set.image_injective.mpr Subtype.val_injective h
    exact Finset.coe_inj.mp hset
  have himg :
      f '' (neighborTraceFamily G X Y : Set (Finset {x // x ∈ X})) =
        {S : Set V | ∃ y ∈ (Y : Set V), S = G.neighborSet y ∩ (X : Set V)} := by
    ext S
    simp only [neighborTraceFamily, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      ext v
      simp only [f, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Subtype.exists, Set.mem_inter_iff, mem_neighborSet]
      exact ⟨fun ⟨x, hx, hvy, hvx⟩ ↦ hvx ▸ ⟨hvy.symm, hx⟩,
        fun ⟨hvy, hvX⟩ ↦ ⟨v, hvX, hvy.symm, rfl⟩⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Finset.univ.filter fun x : {x // x ∈ X} ↦ G.Adj x.1 y, ⟨y, hy, rfl⟩, ?_⟩
      ext v
      simp only [f, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Subtype.exists, Set.mem_inter_iff, mem_neighborSet]
      exact ⟨fun ⟨x, hx, hvy, hvx⟩ ↦ hvx ▸ ⟨hvy.symm, hx⟩,
        fun ⟨hvy, hvX⟩ ↦ ⟨v, hvX, hvy.symm, rfl⟩⟩
  rw [neighborClassCard, ← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- **Sauer–Shelah bound for neighborhood equivalence classes**: the number of distinct
`X`-neighborhood patterns induced by `Y` is at most
`∑ k ∈ Finset.Iic (neighborTraceFamily G X Y).vcDim, X.card.choose k`. -/
theorem card_neighborTraceFamily_le_sum_vcDim [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    #(neighborTraceFamily G X Y) ≤
      ∑ k ∈ Finset.Iic (neighborTraceFamily G X Y).vcDim, X.card.choose k := by
  have h1 := Finset.card_le_card_shatterer (neighborTraceFamily G X Y)
  have h2 := Finset.card_shatterer_le_sum_vcDim (𝒜 := neighborTraceFamily G X Y)
  rw [Fintype.card_coe] at h2
  exact h1.trans h2

private lemma range_col_ncard_eq_neighborClassCard (G : SimpleGraph V)
    (X Y : Set V) :
    (Set.range (cutMatrixPair (ZMod 2) G X Y).col).ncard = neighborClassCard G X Y := by
  classical
  let φ : (X → ZMod 2) → Set V := fun c ↦ Subtype.val '' {x : X | c x = 1}
  have hbij : Set.BijOn φ (Set.range (cutMatrixPair (ZMod 2) G X Y).col)
      {S : Set V | ∃ y ∈ Y, S = G.neighborSet y ∩ X} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨y.1, y.2, ?_⟩
      ext v
      simp only [φ, Set.mem_image, Set.mem_ofPred_eq, Matrix.col_apply, cutMatrixPair_apply,
        ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not, Subtype.exists,
        Set.mem_inter_iff, mem_neighborSet]
      exact ⟨fun ⟨u, hu, huv, heq⟩ ↦ heq ▸ ⟨huv.symm, hu⟩,
        fun ⟨hvy, hvX⟩ ↦ ⟨v, hvX, hvy.symm, rfl⟩⟩
    · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ heq
      ext x
      have hx_iff : x.1 ∈ φ ((cutMatrixPair (ZMod 2) G X Y).col y₁) ↔
          x.1 ∈ φ ((cutMatrixPair (ZMod 2) G X Y).col y₂) := by rw [heq]
      simp only [φ, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, x.2, exists_true_left, Matrix.col_apply, cutMatrixPair_apply,
        ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] at hx_iff
      simp [Matrix.col_apply, cutMatrixPair_apply, hx_iff]
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨(cutMatrixPair (ZMod 2) G X Y).col ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
      ext v
      simp only [φ, Set.mem_image, Set.mem_ofPred_eq, Matrix.col_apply, cutMatrixPair_apply,
        ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not, Subtype.exists,
        Set.mem_inter_iff, mem_neighborSet]
      exact ⟨fun ⟨u, hu, huv, heq⟩ ↦ heq ▸ ⟨huv.symm, hu⟩,
        fun ⟨hvy, hvX⟩ ↦ ⟨v, hvX, hvy.symm, rfl⟩⟩
  exact hbij.ncard_eq

/-- Linear-algebraic upper bound on cut-rank by the number of neighborhood equivalence classes:
`cutRankPair G X Y ≤ neighborClassCard G X Y`. -/
theorem cutRankPair_le_neighborClassCard [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    cutRankPair G X Y ≤ neighborClassCard G X Y := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let S := Set.range (cutMatrixPair (ZMod 2) G X Y).col
  rw [cutRankPair, cutRankPairOver_eq_rank, Matrix.rank_eq_finrank_span_cols,
    ← range_col_ncard_eq_neighborClassCard]
  have hle := finrank_span_le_card (R := ZMod 2) S
  rwa [← Set.ncard_coe_finset, Set.coe_toFinset] at hle

/-- Over `ZMod 2`, at most `2 ^ cutRankPair G X Y` distinct `X`-neighborhood patterns can occur
among vertices of `Y`. -/
theorem neighborClassCard_le_two_pow_cutRankPair [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    neighborClassCard G X Y ≤ 2 ^ cutRankPair G X Y := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let M := cutMatrixPair (ZMod 2) G X Y
  let W : Submodule (ZMod 2) (X → ZMod 2) := Submodule.span (ZMod 2) (Set.range M.col)
  have hsub : Set.range M.col ⊆ (W : Set (X → ZMod 2)) := Submodule.subset_span
  have hle : (Set.range M.col).ncard ≤ (W : Set (X → ZMod 2)).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hWcard : (W : Set (X → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) W := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card W = 2 ^ Module.finrank (ZMod 2) W
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
  have hrk : Module.finrank (ZMod 2) W = cutRankPair G X Y := by
    rw [cutRankPair, cutRankPairOver_eq_rank, Matrix.rank_eq_finrank_span_cols]
  rw [← range_col_ncard_eq_neighborClassCard]
  dsimp only [M] at hle
  rw [hrk] at hWcard
  omega

/-- Every pair `(X, Y)` admits a row-basis subset `X' ⊆ X` of cardinality
`X'.ncard = cutRankPair G X Y` preserving `cutRankPair G X' Y = cutRankPair G X Y`. -/
theorem exists_subset_ncard_eq_cutRankPair [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    ∃ X' ⊆ X, X'.ncard = cutRankPair G X Y ∧ cutRankPair G X' Y = cutRankPair G X Y := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ X' ⊆ X, X'.ncard = k ∧ cutRankPair G X' Y = cutRankPair G X Y
  obtain ⟨X', hX'sub, hX'card, hX'rk⟩ :=
    Nat.sInf_mem (s := {k : ℕ | P k}) ⟨X.ncard, X, Set.Subset.rfl, rfl, rfl⟩
  refine ⟨X', hX'sub, le_antisymm ?_ ?_, hX'rk⟩
  · by_contra hgt
    push Not at hgt
    let _ : Fintype X' := Fintype.ofFinite X'
    let _ : Fintype Y := Fintype.ofFinite Y
    let M := cutMatrixPair (ZMod 2) G Y X'
    have hrk_eq : M.rank = cutRankPair G X' Y := by
      rw [← cutRankPairOver_eq_rank, ← cutRankPair, cutRankPair_symm]
    have hnot_li : ¬ LinearIndependent (ZMod 2) M.col := by
      intro hli
      have hfr : M.rank = Fintype.card X' := by
        rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli]
      rw [hrk_eq, hX'rk, X'.fintypeCard_eq_ncard] at hfr
      omega
    obtain ⟨g, hsum, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
    have hg1 : g x₀ = 1 := by
      revert hx₀
      generalize g x₀ = z
      decide +revert
    let X'' : Set V := X' \ {x₀.1}
    have hX''sub : X'' ⊆ X := Set.sdiff_subset.trans hX'sub
    have hX''card : X''.ncard = X'.ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem x₀.2
    have hcol_x₀ : M.col x₀ ∈
        Submodule.span (ZMod 2) (M.col '' {x : X' | x ≠ x₀}) := by
      have heq0 : g x₀ • M.col x₀ + ∑ x ∈ Finset.univ.erase x₀, g x • M.col x = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun x ↦ g x • M.col x) (Finset.mem_univ x₀)]
        exact hsum
      have heq1 : M.col x₀ = ∑ x ∈ Finset.univ.erase x₀, (-g x) • M.col x := by
        rw [hg1, one_smul] at heq0
        calc M.col x₀ = -(∑ x ∈ Finset.univ.erase x₀, g x • M.col x) :=
              eq_neg_of_add_eq_zero_left heq0
          _ = ∑ x ∈ Finset.univ.erase x₀, (-g x) • M.col x := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ (neg_smul (g x) (M.col x)).symm
      rw [heq1]
      refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨x, (Finset.mem_erase.mp hx).1, rfl⟩
    have hspan_eq :
        Submodule.span (ZMod 2) (Set.range M.col) =
          Submodule.span (ZMod 2) (M.col '' {x : X' | x ≠ x₀}) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        by_cases hx : x = x₀
        · subst hx
          exact hcol_x₀
        · exact Submodule.subset_span ⟨x, hx, rfl⟩
      · exact Submodule.span_mono (Set.image_subset_range _ _)
    let _ : Fintype X'' := Fintype.ofFinite X''
    have hrange_eq :
        Set.range (cutMatrixPair (ZMod 2) G Y X'').col = M.col '' {x : X' | x ≠ x₀} := by
      ext c
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h), ?_⟩
        ext y
        simp [M]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x.1, x.2, fun h ↦ hx (Subtype.ext h)⟩, ?_⟩
        ext y
        simp [M]
    have hrk'' : cutRankPair G X'' Y = cutRankPair G X Y := by
      rw [cutRankPair_symm G X'' Y, cutRankPair, cutRankPairOver_eq_rank,
        Matrix.rank_eq_finrank_span_cols, hrange_eq, ← hspan_eq,
        ← Matrix.rank_eq_finrank_span_cols, hrk_eq, hX'rk]
    have hmin := Nat.sInf_le (s := {k : ℕ | P k}) ⟨X'', hX''sub, rfl, hrk''⟩
    omega
  · let _ : Fintype X' := Fintype.ofFinite X'
    let _ : Fintype Y := Fintype.ofFinite Y
    rw [← hX'rk, cutRankPair, cutRankPairOver_eq_rank, ← X'.fintypeCard_eq_ncard]
    exact Matrix.rank_le_card_height _

/-- **Row-basis neighborhood-class invariance**: whenever `X' ⊆ X` preserves
`cutRankPair G X' Y = cutRankPair G X Y`, the number of `X'`-neighborhood equivalence classes on
`Y` equals the number of `X`-neighborhood equivalence classes on `Y`. -/
theorem neighborClassCard_eq_of_cutRankPair_eq [Finite V] (G : SimpleGraph V)
    {X' X Y : Set V} (hX' : X' ⊆ X) (hrk : cutRankPair G X' Y = cutRankPair G X Y) :
    neighborClassCard G X' Y = neighborClassCard G X Y := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype X' := Fintype.ofFinite X'
  let _ : Fintype Y := Fintype.ofFinite Y
  let M := cutMatrixPair (ZMod 2) G X Y
  let M' := cutMatrixPair (ZMod 2) G X' Y
  let W := Submodule.span (ZMod 2) (Set.range M.col)
  let W' := Submodule.span (ZMod 2) (Set.range M'.col)
  let res : (X → ZMod 2) →ₗ[ZMod 2] (X' → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (Set.inclusion hX')
  have hres_col : ∀ y : Y, res (M.col y) = M'.col y := fun y ↦ by
    ext x
    simp [res, M, M', Set.inclusion]
  have hrng : LinearMap.range (res.domRestrict W) = W' := by
    apply le_antisymm
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      have hmap : Submodule.map res W ≤ W' := by
        rw [LinearMap.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        rw [hres_col]
        exact Submodule.subset_span ⟨y, rfl⟩
      exact hmap ⟨v, hv, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨M.col y, Submodule.subset_span ⟨y, rfl⟩⟩, hres_col y⟩
  have hfrW : Module.finrank (ZMod 2) W = cutRankPair G X Y := by
    rw [cutRankPair, cutRankPairOver_eq_rank, Matrix.rank_eq_finrank_span_cols]
  have hfrW' : Module.finrank (ZMod 2) W' = cutRankPair G X' Y := by
    rw [cutRankPair, cutRankPairOver_eq_rank, Matrix.rank_eq_finrank_span_cols]
  have hrn := (res.domRestrict W).finrank_range_add_finrank_ker
  rw [hrng, hfrW', hfrW, hrk] at hrn
  have hker0 : LinearMap.ker (res.domRestrict W) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hcol_iff : ∀ y₁ y₂ : Y, M.col y₁ = M.col y₂ ↔ M'.col y₁ = M'.col y₂ := by
    intro y₁ y₂
    refine ⟨fun h ↦ by rw [← hres_col, ← hres_col, h], fun h ↦ ?_⟩
    have hmem : (⟨M.col y₁ - M.col y₂, Submodule.sub_mem W
        (Submodule.subset_span ⟨y₁, rfl⟩) (Submodule.subset_span ⟨y₂, rfl⟩)⟩ : W) ∈
        LinearMap.ker (res.domRestrict W) := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, map_sub, hres_col, hres_col, h,
        sub_self]
    rw [hker0, Submodule.mem_bot, Subtype.ext_iff] at hmem
    exact sub_eq_zero.mp hmem
  have hnbhd_iff : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      G.neighborSet y₁ ∩ X = G.neighborSet y₂ ∩ X ↔
        G.neighborSet y₁ ∩ X' = G.neighborSet y₂ ∩ X' := by
    intro y₁ hy₁ y₂ hy₂
    refine ⟨fun h ↦ by
      have hc := congrArg (· ∩ X') h
      simpa [Set.inter_assoc, Set.inter_eq_self_of_subset_right hX'] using hc, fun h ↦ ?_⟩
    have hm' : M'.col ⟨y₁, hy₁⟩ = M'.col ⟨y₂, hy₂⟩ := by
      ext x
      have hx : x.1 ∈ G.neighborSet y₁ ∩ X' ↔ x.1 ∈ G.neighborSet y₂ ∩ X' := by rw [h]
      simp only [Set.mem_inter_iff, x.2, and_true, mem_neighborSet] at hx
      simp [M', cutMatrixPair_apply, adj_comm, hx]
    have hm := (hcol_iff ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩).mpr hm'
    ext v
    by_cases hvX : v ∈ X
    · have hv := congrFun hm ⟨v, hvX⟩
      simp only [M, Matrix.col_apply, cutMatrixPair_apply, ite_eq_iff] at hv
      simp only [Set.mem_inter_iff, hvX, and_true, mem_neighborSet]
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true h1.symm (by by_contra hn; simp [adj_comm, hn] at h2)
      · exact iff_of_false (fun ha ↦ h1 ha.symm)
          (fun ha ↦ by simp [ha.symm] at h2)
    · simp [hvX]
  have hbij : Set.BijOn (fun S : Set V ↦ S ∩ X')
      {S : Set V | ∃ y ∈ Y, S = G.neighborSet y ∩ X}
      {S' : Set V | ∃ y ∈ Y, S' = G.neighborSet y ∩ X'} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      dsimp only
      rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hX']
    · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
      dsimp only at heq
      rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hX',
        Set.inter_assoc, Set.inter_eq_self_of_subset_right hX'] at heq
      exact (hnbhd_iff y₁ hy₁ y₂ hy₂).mpr heq
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨G.neighborSet y ∩ X, ⟨y, hy, rfl⟩, ?_⟩
      dsimp only
      rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hX']
  exact hbij.ncard_eq.symm

/-- **Representative compression preserves cut-rank**: if `X* ⊆ X` contains at least one
`Y`-neighborhood representative for every vertex of `X`, then
`cutRankPair G X* Y = cutRankPair G X Y`. -/
theorem cutRankPair_eq_of_forall_exists_neighborSet_inter_eq [Finite V] (G : SimpleGraph V)
    {Xstar X Y : Set V} (hsub : Xstar ⊆ X)
    (hrep : ∀ x ∈ X, ∃ x' ∈ Xstar, G.neighborSet x ∩ Y = G.neighborSet x' ∩ Y) :
    cutRankPair G Xstar Y = cutRankPair G X Y := by
  classical
  apply le_antisymm (cutRankPair_mono G hsub Set.Subset.rfl)
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Xstar := Fintype.ofFinite Xstar
  rw [cutRankPair_symm G X Y, cutRankPair_symm G Xstar Y, cutRankPair, cutRankPair,
    cutRankPairOver_eq_rank, cutRankPairOver_eq_rank, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨x', hx', hnb⟩ := hrep x.1 x.2
  refine ⟨⟨x', hx'⟩, ?_⟩
  ext y
  have hy : y.1 ∈ G.neighborSet x' ∩ Y ↔ y.1 ∈ G.neighborSet x.1 ∩ Y := by rw [hnb]
  simp only [Set.mem_inter_iff, y.2, and_true, mem_neighborSet] at hy
  simp [Matrix.col_apply, cutMatrixPair_apply, adj_comm, hy]

/-- Every vertex set `X` admits a subset `X* ⊆ X` of representatives (one per `Y`-neighborhood
equivalence class) with `X*.ncard ≤ 2 ^ cutRankPair G X Y` and
`cutRankPair G X* Y = cutRankPair G X Y`. -/
theorem exists_subset_forall_neighborSet_inter_eq [Finite V] (G : SimpleGraph V)
    (X Y : Set V) :
    ∃ Xstar ⊆ X, Xstar.ncard ≤ 2 ^ cutRankPair G X Y ∧
      (∀ x ∈ X, ∃ x' ∈ Xstar, G.neighborSet x ∩ Y = G.neighborSet x' ∩ Y) ∧
      cutRankPair G Xstar Y = cutRankPair G X Y := by
  classical
  let Classes : Set (Set V) := {S : Set V | ∃ x ∈ X, S = G.neighborSet x ∩ Y}
  let pick : Classes → V := fun C ↦ C.2.choose
  have hpick_mem : ∀ C : Classes, pick C ∈ X := fun C ↦ C.2.choose_spec.1
  have hpick_eq : ∀ C : Classes, G.neighborSet (pick C) ∩ Y = C.1 :=
    fun C ↦ C.2.choose_spec.2.symm
  have hpick_inj : Function.Injective pick := by
    intro C₁ C₂ h
    exact Subtype.ext (by rw [← hpick_eq C₁, ← hpick_eq C₂, h])
  let Xstar : Set V := Set.range pick
  have hsub : Xstar ⊆ X := by
    rintro _ ⟨C, rfl⟩
    exact hpick_mem C
  have hrep : ∀ x ∈ X, ∃ x' ∈ Xstar, G.neighborSet x ∩ Y = G.neighborSet x' ∩ Y := by
    intro x hx
    let C : Classes := ⟨G.neighborSet x ∩ Y, x, hx, rfl⟩
    exact ⟨pick C, ⟨C, rfl⟩, (hpick_eq C).symm⟩
  have hcard : Xstar.ncard ≤ 2 ^ cutRankPair G X Y := by
    have heq : Xstar.ncard = neighborClassCard G Y X := by
      rw [neighborClassCard, show Xstar = pick '' Set.univ from Set.image_univ.symm,
        Set.ncard_image_of_injective _ hpick_inj, Set.ncard_univ,
        Nat.card_coe_set_eq]
    rw [heq, cutRankPair_symm G X Y]
    exact neighborClassCard_le_two_pow_cutRankPair G Y X
  exact ⟨Xstar, hsub, hcard, hrep,
    cutRankPair_eq_of_forall_exists_neighborSet_inter_eq G hsub hrep⟩

end NeighborhoodEquivalence

/-! ### Balanced bipartitions, minimum balanced cut-rank, and rank-expansion -/

section BalancedAndRankExpansion

variable {V : Type*}

/-- A `(1/3, 2/3)`-balanced vertex bipartition `(X, Y)` of `V`: `X` and `Y` are disjoint,
`X ∪ Y = Set.univ`, `3 * X.ncard ≤ 2 * Nat.card V`, and `3 * Y.ncard ≤ 2 * Nat.card V`. -/
@[expose] def IsBalancedBipartition (X Y : Set V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Set.univ ∧
    3 * X.ncard ≤ 2 * Nat.card V ∧ 3 * Y.ncard ≤ 2 * Nat.card V

/-- Symmetry of `IsBalancedBipartition`. -/
theorem isBalancedBipartition_symm {X Y : Set V} (h : IsBalancedBipartition X Y) :
    IsBalancedBipartition Y X :=
  ⟨h.1.symm, Set.union_comm X Y ▸ h.2.1, h.2.2.2, h.2.2.1⟩

/-- Equivalence of `IsBalancedBipartition` with the simultaneous two-sided bounds
`Nat.card V ≤ 3 * X.ncard ≤ 2 * Nat.card V` and `Nat.card V ≤ 3 * Y.ncard ≤ 2 * Nat.card V`. -/
theorem isBalancedBipartition_iff_lower_and_upper [Finite V] {X Y : Set V} :
    IsBalancedBipartition X Y ↔
      Disjoint X Y ∧ X ∪ Y = Set.univ ∧
        Nat.card V ≤ 3 * X.ncard ∧ 3 * X.ncard ≤ 2 * Nat.card V ∧
        Nat.card V ≤ 3 * Y.ncard ∧ 3 * Y.ncard ≤ 2 * Nat.card V := by
  refine ⟨fun ⟨hd, hu, hX, hY⟩ ↦ ⟨hd, hu, ?_, hX, ?_, hY⟩,
    fun ⟨hd, hu, _, hX, _, hY⟩ ↦ ⟨hd, hu, hX, hY⟩⟩
  · have hsum : X.ncard + Y.ncard = Nat.card V := by
      rw [← Set.ncard_union_eq hd (Set.toFinite X) (Set.toFinite Y), hu, Set.ncard_univ]
    omega
  · have hsum : X.ncard + Y.ncard = Nat.card V := by
      rw [← Set.ncard_union_eq hd (Set.toFinite X) (Set.toFinite Y), hu, Set.ncard_univ]
    omega

/-- Every finite type with `2 ≤ Nat.card V` admits a `(1/3, 2/3)`-balanced bipartition. -/
theorem exists_isBalancedBipartition_of_two_le [Finite V] (hV : 2 ≤ Nat.card V) :
    ∃ X Y : Set V, IsBalancedBipartition X Y := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let X : Set V := {v : V | (e v).val < Fintype.card V / 2}
  have hXcard : X.ncard = Fintype.card V / 2 := by
    let S : Set (Fin (Fintype.card V)) := {i | i.val < Fintype.card V / 2}
    have hpre : X = e.symm '' S := by
      ext v
      simp only [X, S, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩,
        fun ⟨i, hi, heq⟩ ↦ by rw [← heq]; simpa using hi⟩
    have hS : S.ncard = Fintype.card V / 2 := by
      let f : Fin (Fintype.card V / 2) → Fin (Fintype.card V) :=
        fun j ↦ ⟨j.val, by omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (Fin.mk.inj h)
      have hS_eq : S = Set.range f := by
        ext i
        simp only [S, f, Set.mem_ofPred_eq, Set.mem_range]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hS_eq, Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    rw [hpre, Set.ncard_image_of_injective _ e.symm.injective, hS]
  have hcompl : (Xᶜ : Set V).ncard = Fintype.card V - Fintype.card V / 2 := by
    have hsum := Set.ncard_add_ncard_compl X
    rw [hXcard, Nat.card_eq_fintype_card] at hsum
    omega
  refine ⟨X, Xᶜ, disjoint_compl_right, Set.union_compl_self X, ?_, ?_⟩
  · rw [hXcard, Nat.card_eq_fintype_card]
    omega
  · rw [hcompl, Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card] at hV
    omega

/-- The *minimum balanced cut-rank* `minBalancedCutRank G` of `G : SimpleGraph V`, i.e., the
minimum of `cutRankPair G X Y` over all `(1/3, 2/3)`-balanced bipartitions `(X, Y)` of `V`
(taking `sInf ∅ = 0` when `Nat.card V = 1`). -/
noncomputable def minBalancedCutRank (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | ∃ X Y : Set V, IsBalancedBipartition X Y ∧ cutRankPair G X Y = r}

/-- Every `(1/3, 2/3)`-balanced bipartition `(X, Y)` bounds `minBalancedCutRank G` from above. -/
theorem minBalancedCutRank_le_of_isBalancedBipartition (G : SimpleGraph V) {X Y : Set V}
    (hXY : IsBalancedBipartition X Y) :
    minBalancedCutRank G ≤ cutRankPair G X Y :=
  Nat.sInf_le ⟨X, Y, hXY, rfl⟩

/-- When `2 ≤ Nat.card V`, `minBalancedCutRank G` is attained by some `(1/3, 2/3)`-balanced
bipartition `(X, Y)`. -/
theorem exists_isBalancedBipartition_cutRankPair_eq [Finite V] (G : SimpleGraph V)
    (hV : 2 ≤ Nat.card V) :
    ∃ X Y : Set V, IsBalancedBipartition X Y ∧ cutRankPair G X Y = minBalancedCutRank G := by
  obtain ⟨X₀, Y₀, h₀⟩ := exists_isBalancedBipartition_of_two_le hV
  exact Nat.sInf_mem
    (s := {r : ℕ | ∃ X Y : Set V, IsBalancedBipartition X Y ∧ cutRankPair G X Y = r})
    ⟨cutRankPair G X₀ Y₀, X₀, Y₀, h₀, rfl⟩

/-- The *rank-expansion* `rankExpansion G` of `G : SimpleGraph V`, defined as the supremum of
`(G.cutRank S : ℝ) / (S.ncard : ℝ)` over all vertex subsets `S : Set V` with
`2 * S.ncard ≤ Nat.card V`. -/
noncomputable def rankExpansion (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ S : Set V, 2 * S.ncard ≤ Nat.card V ∧ r = (G.cutRank S : ℝ) / (S.ncard : ℝ)}

/-- Any subset `S : Set V` with `2 * S.ncard ≤ Nat.card V` bounds `rankExpansion G` from below. -/
theorem le_rankExpansion_of_ncard_le [Finite V] (G : SimpleGraph V) {S : Set V}
    (hS : 2 * S.ncard ≤ Nat.card V) :
    (G.cutRank S : ℝ) / (S.ncard : ℝ) ≤ rankExpansion G := by
  have hfin :
      {r : ℝ | ∃ T : Set V, 2 * T.ncard ≤ Nat.card V ∧
        r = (G.cutRank T : ℝ) / (T.ncard : ℝ)}.Finite :=
    (Set.finite_range fun T : Set V ↦ (G.cutRank T : ℝ) / (T.ncard : ℝ)).subset
      fun _ ⟨T, _, hr⟩ ↦ ⟨T, hr.symm⟩
  exact le_csSup
    (s := {r : ℝ | ∃ T : Set V, 2 * T.ncard ≤ Nat.card V ∧
      r = (G.cutRank T : ℝ) / (T.ncard : ℝ)})
    hfin.bddAbove ⟨S, hS, rfl⟩

/-- `rankExpansion G` is always nonnegative on finite graphs. -/
theorem rankExpansion_nonneg [Finite V] (G : SimpleGraph V) : 0 ≤ rankExpansion G := by
  simpa using le_rankExpansion_of_ncard_le G (S := ∅) (by simp)

/-! ### Balanced cuts in subcubic rank layouts and rank-width bounds -/

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) (⋃ x ∈ s, f x)).trans (Nat.add_le_add_left ih _)

/-- Every subcubic rank layout `(T, lam)` of a finite vertex type `V` with `2 ≤ Nat.card V`
contains a tree edge `{s, u}` whose induced leaf partition is `(1/3, 2/3)`-balanced. -/
theorem IsRankLayout.exists_adj_isBalancedBipartition [Finite V] {I : Type*}
    {T : SimpleGraph I} {lam : V → I} (hL : IsRankLayout T lam) (hV : 2 ≤ Nat.card V) :
    ∃ s u : I, T.Adj s u ∧
      IsBalancedBipartition (lam ⁻¹' T.treeEdgeSide u s) (lam ⁻¹' T.treeEdgeSide s u) := by
  classical
  have : Finite I := hL.1.1
  have hTr : T.IsTree := hL.1.2.1
  let wt : I → I → ℕ := fun s u ↦ (lam ⁻¹' T.treeEdgeSide u s).ncard
  have hwt_sum : ∀ {s u : I}, T.Adj s u → wt s u + wt u s = Nat.card V := by
    intro s u hadj
    dsimp only [wt]
    rw [← hTr.compl_treeEdgeSide hadj, Set.preimage_compl, add_comm]
    exact Set.ncard_add_ncard_compl (lam ⁻¹' T.treeEdgeSide s u)
  have hex_sink : ∃ s : I, ∀ u : I, T.Adj s u → 3 * wt s u ≤ 2 * Nat.card V := by
    by_cases hex : ∃ s u : I, T.Adj s u ∧ 2 * Nat.card V < 3 * wt s u
    · let P : ℕ → Prop := fun m ↦ ∃ s u : I, T.Adj s u ∧ 2 * Nat.card V < 3 * wt s u ∧
        (T.treeEdgeSide u s).ncard = m
      obtain ⟨s₀, u₀, hadj₀, hgt₀⟩ := hex
      obtain ⟨s, t, hadj_st, hgt_st, hmin_st⟩ :=
        Nat.sInf_mem (s := {m : ℕ | P m}) ⟨(T.treeEdgeSide u₀ s₀).ncard, s₀, u₀, hadj₀, hgt₀, rfl⟩
      refine ⟨t, fun u hadj_tu ↦ ?_⟩
      by_cases hus : u = s
      · subst hus
        have hsum := hwt_sum hadj_st
        omega
      · by_contra hgt_tu
        push Not at hgt_tu
        have hssub := hTr.treeEdgeSide_ssubset_of_adj hadj_tu.symm hus
        have hlt_card : (T.treeEdgeSide u t).ncard < (T.treeEdgeSide t s).ncard :=
          Set.ncard_lt_ncard hssub (Set.toFinite _)
        have hle_min := Nat.sInf_le (s := {m : ℕ | P m}) ⟨t, u, hadj_tu, hgt_tu, rfl⟩
        omega
    · push Not at hex
      have hneV : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
      exact ⟨lam hneV.some, hex (lam hneV.some)⟩
  obtain ⟨s, hsink⟩ := hex_sink
  have hntI : Nontrivial I := by
    let _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne V
    exact ⟨lam v₁, lam v₂, hL.2.1.ne hne⟩
  obtain ⟨u₀, hadj₀⟩ := hTr.connected.preconnected.exists_adj_of_nontrivial s
  by_cases hs_img : s ∈ Set.range lam
  · obtain ⟨v₀, hv₀⟩ := hs_img
    have hdeg1 : (T.neighborSet s).ncard ≤ 1 := hv₀ ▸ hL.2.2 v₀
    have hsub1 : (T.neighborSet s).Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp hdeg1
    have hemp : T.neighborSet s \ {u₀} = ∅ := by
      ext z
      simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun hz hzu ↦ hzu (hsub1 hz hadj₀)
    have hpre_s : lam ⁻¹' T.treeEdgeSide s u₀ = {v₀} := by
      rw [hTr.treeEdgeSide_eq_singleton_union_biUnion hadj₀, hemp]
      ext w
      simp [← hv₀, hL.2.1.eq_iff]
    have hwt_s : wt u₀ s = 1 := by
      dsimp only [wt]
      rw [hpre_s, Set.ncard_singleton]
    have hwt_u₀ : wt s u₀ = Nat.card V - 1 := by
      have hsum := hwt_sum hadj₀
      omega
    have hle_u₀ : 3 * (Nat.card V - 1) ≤ 2 * Nat.card V := hwt_u₀ ▸ hsink u₀ hadj₀
    have hbal : IsBalancedBipartition
        (lam ⁻¹' T.treeEdgeSide u₀ s) (lam ⁻¹' T.treeEdgeSide s u₀) := by
      refine ⟨(hTr.disjoint_treeEdgeSide hadj₀.symm).preimage lam, ?_,
        hsink u₀ hadj₀, ?_⟩
      · rw [← hTr.compl_treeEdgeSide hadj₀, Set.preimage_compl, Set.compl_union_self]
      · change 3 * wt u₀ s ≤ 2 * Nat.card V
        omega
    exact ⟨s, u₀, hadj₀, hbal⟩
  · have hunion_I : {s} ∪ ⋃ u ∈ T.neighborSet s, T.treeEdgeSide u s = Set.univ := by
      have h1 := hTr.treeEdgeSide_eq_singleton_union_biUnion hadj₀
      have h2 := hTr.compl_treeEdgeSide hadj₀
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
        Set.mem_univ, iff_true]
      by_cases hx : x ∈ T.treeEdgeSide u₀ s
      · exact Or.inr ⟨u₀, hadj₀, hx⟩
      · have hxs : x ∈ T.treeEdgeSide s u₀ := by
          by_contra hnot
          exact hx (h2 ▸ hnot)
        rw [h1] at hxs
        rcases hxs with hxs | hbi
        · exact Or.inl (Set.mem_singleton_iff.mp hxs)
        · obtain ⟨u, ⟨hu, _⟩, hxu⟩ := Set.mem_iUnion₂.mp hbi
          exact Or.inr ⟨u, hu, hxu⟩
    have hunion_V : ⋃ u ∈ T.neighborSet s, lam ⁻¹' T.treeEdgeSide u s = Set.univ := by
      ext v
      simp only [Set.mem_iUnion, exists_prop, Set.mem_preimage, Set.mem_univ, iff_true]
      have hv : lam v ∈ {s} ∪ ⋃ u ∈ T.neighborSet s, T.treeEdgeSide u s :=
        hunion_I ▸ Set.mem_univ (lam v)
      rcases hv with hvs | hvU
      · exact (hs_img ⟨v, Set.mem_singleton_iff.mp hvs⟩).elim
      · obtain ⟨u, hu, hvu⟩ := Set.mem_iUnion₂.mp hvU
        exact ⟨u, hu, hvu⟩
    let hNfin := Set.toFinite (T.neighborSet s)
    let N : Finset I := hNfin.toFinset
    have hN_card : N.card ≤ 3 := by
      rw [← Set.ncard_coe_finset, hNfin.coe_toFinset]
      exact hL.1.2.2 s
    have hsum_ge : Nat.card V ≤ ∑ u ∈ N, wt s u := by
      have hcov : (Set.univ : Set V) = ⋃ u ∈ N, lam ⁻¹' T.treeEdgeSide u s := by
        rw [← hunion_V]
        ext v
        simp [N]
      rw [← Set.ncard_univ, hcov]
      exact ncard_biUnion_finset_le N fun u ↦ lam ⁻¹' T.treeEdgeSide u s
    have hex_ge : ∃ u ∈ N, Nat.card V ≤ 3 * wt s u := by
      by_contra hall_lt
      push Not at hall_lt
      have h1 : 3 * ∑ u ∈ N, wt s u = ∑ u ∈ N, 3 * wt s u := Finset.mul_sum _ _ _
      have h2 : ∑ u ∈ N, 3 * wt s u ≤ ∑ _u ∈ N, (Nat.card V - 1) :=
        Finset.sum_le_sum fun u hu ↦ Nat.le_sub_one_of_lt (hall_lt u hu)
      rw [Finset.sum_const, smul_eq_mul] at h2
      have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨u₀, hNfin.mem_toFinset.mpr hadj₀⟩
      have hmul : N.card * (Nat.card V - 1) ≤ 3 * (Nat.card V - 1) :=
        Nat.mul_le_mul_right _ hN_card
      omega
    obtain ⟨u, huN, hge_u⟩ := hex_ge
    have hadj_su : T.Adj s u := hNfin.mem_toFinset.mp huN
    refine ⟨s, u, hadj_su, (hTr.disjoint_treeEdgeSide hadj_su.symm).preimage lam, ?_,
      hsink u hadj_su, ?_⟩
    · rw [← hTr.compl_treeEdgeSide hadj_su, Set.preimage_compl, Set.compl_union_self]
    · have hsum := hwt_sum hadj_su
      change 3 * wt u s ≤ 2 * Nat.card V
      omega

/-- For every finite simple graph `G`, `minBalancedCutRank G ≤ G.rankwidth`. -/
theorem minBalancedCutRank_le_rankwidth [Finite V] (G : SimpleGraph V) :
    minBalancedCutRank G ≤ G.rankwidth := by
  rcases le_or_gt (Nat.card V) 1 with hle1 | hgt1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have huniv0 : (∅ : Set V) ∪ ∅ = Set.univ := by
        ext x
        exfalso
        have : Nonempty V := ⟨x⟩
        have hpos := Nat.card_pos (α := V)
        omega
      have hbal : IsBalancedBipartition (∅ : Set V) ∅ :=
        ⟨Set.disjoint_empty ∅, huniv0, by simp, by simp⟩
      exact (minBalancedCutRank_le_of_isBalancedBipartition G hbal).trans (by simp)
    · have hemp :
          {r : ℕ | ∃ X Y : Set V, IsBalancedBipartition X Y ∧ cutRankPair G X Y = r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro X Y hbal _
        obtain ⟨hsumX, _, hsumY, _⟩ := (isBalancedBipartition_iff_lower_and_upper.mp hbal).2.2
        have hXY : X.ncard + Y.ncard = Nat.card V := by
          rw [← Set.ncard_union_eq hbal.1 (Set.toFinite X) (Set.toFinite Y), hbal.2.1,
            Set.ncard_univ]
        omega
      simp [minBalancedCutRank, hemp]
  · rcases G.hasRankwidthLe_rankwidth with hsub | ⟨m, T, lam, hL, hcut⟩
    · exfalso
      have hle1 : Nat.card V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
      omega
    · obtain ⟨s, u, hadj, hbal⟩ := IsRankLayout.exists_adj_isBalancedBipartition hL hgt1
      refine (minBalancedCutRank_le_of_isBalancedBipartition G hbal).trans ?_
      rw [cutRankPair_eq_cutRank_of_isCompl G hbal.1 hbal.2.1]
      exact hcut hadj.symm

/-- For every finite simple graph `G` and vertex subset `U : Set V`,
`minBalancedCutRank (G.induce U) ≤ G.rankwidth`. -/
theorem minBalancedCutRank_induce_le_rankwidth [Finite V] (G : SimpleGraph V) (U : Set V) :
    minBalancedCutRank (G.induce U) ≤ G.rankwidth :=
  (minBalancedCutRank_le_rankwidth (G.induce U)).trans (G.rankwidth_induce_le U)

end BalancedAndRankExpansion

/-! ### Gurski–Wanke treewidth bound for $K_{t,t}$-free graphs of bounded rank-width -/

section GurskiWanke

variable {V : Type*}

private lemma exists_cutVertexCover_of_isEmpty_copy [Finite V] {G : SimpleGraph V} {k t : ℕ}
    (ht : 1 ≤ t) (hKtt : IsEmpty (Copy (completeBipartiteGraph (Fin t) (Fin t)) G))
    {X : Set V} (hrk : G.cutRank X ≤ k) :
    ∃ S : Set V, S.ncard ≤ (t - 1) * 2 ^ k ∧
      ∀ ⦃u v : V⦄, u ∈ X → v ∈ Xᶜ → G.Adj u v → u ∈ S ∨ v ∈ S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Patterns : Set (Set V) := {N : Set V | ∃ x ∈ X, N = G.neighborSet x ∩ Xᶜ}
  have hP_card : Patterns.ncard ≤ 2 ^ k := by
    have heq : Patterns.ncard = neighborClassCard G Xᶜ X := rfl
    have hrk_eq : cutRankPair G Xᶜ X = G.cutRank X := by
      rw [cutRankPair_symm, cutRankPair_compl_right]
    exact heq ▸ (neighborClassCard_le_two_pow_cutRankPair G Xᶜ X).trans
      (Nat.pow_le_pow_right (by omega) (hrk_eq ▸ hrk))
  let cls : Set V → Set V := fun N ↦ {x ∈ X | G.neighborSet x ∩ Xᶜ = N}
  let piece : Set V → Set V := fun N ↦ if (cls N).ncard ≤ t - 1 then cls N else N
  have hpiece_le : ∀ N ∈ Patterns, (piece N).ncard ≤ t - 1 := by
    intro N hN
    dsimp only [piece]
    split_ifs with hcls
    · exact hcls
    · by_contra hN_gt
      push Not at hcls hN_gt
      let hcls_fin := Set.toFinite (cls N)
      let hN_fin := Set.toFinite N
      have ht_cls : t ≤ hcls_fin.toFinset.card := by
        rw [← Set.ncard_coe_finset, hcls_fin.coe_toFinset]
        omega
      have ht_N : t ≤ hN_fin.toFinset.card := by
        rw [← Set.ncard_coe_finset, hN_fin.coe_toFinset]
        omega
      obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq ht_cls
      obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq ht_N
      obtain ⟨x₀, _, hNeq⟩ := hN
      have hcomp : G.IsCompleteBetween L R := by
        intro u hu v hv
        have hu_cls : u ∈ cls N := hcls_fin.mem_toFinset.mp (hL_sub hu)
        have hv_N : v ∈ N := hN_fin.mem_toFinset.mp (hR_sub hv)
        have hv_u : v ∈ G.neighborSet u ∩ Xᶜ := by rwa [hu_cls.2]
        exact hv_u.1
      have hcopy : Copy (completeBipartiteGraph (Fin t) (Fin t)) G :=
        Copy.completeBipartiteGraph L R (by simpa using hL_card) (by simpa using hR_card) hcomp
      exact hKtt.false hcopy
  let hPfin := Set.toFinite Patterns
  let Pfin : Finset (Set V) := hPfin.toFinset
  let S : Set V := ⋃ N ∈ Pfin, piece N
  refine ⟨S, ?_, ?_⟩
  · have h1 : S.ncard ≤ ∑ N ∈ Pfin, (piece N).ncard := ncard_biUnion_finset_le Pfin piece
    have h2 : ∑ N ∈ Pfin, (piece N).ncard ≤ ∑ _N ∈ Pfin, (t - 1) :=
      Finset.sum_le_sum fun N hN ↦ hpiece_le N (hPfin.mem_toFinset.mp hN)
    rw [Finset.sum_const, smul_eq_mul] at h2
    have hPf : Pfin.card = Patterns.ncard := by
      rw [← Set.ncard_coe_finset, hPfin.coe_toFinset]
    calc S.ncard ≤ Pfin.card * (t - 1) := h1.trans h2
      _ = (t - 1) * Patterns.ncard := by rw [hPf, mul_comm]
      _ ≤ (t - 1) * 2 ^ k := Nat.mul_le_mul_left _ hP_card
  · intro u v hu hv hadj
    let N : Set V := G.neighborSet u ∩ Xᶜ
    have hN : N ∈ Pfin := hPfin.mem_toFinset.mpr ⟨u, hu, rfl⟩
    have hu_cls : u ∈ cls N := ⟨hu, rfl⟩
    have hv_N : v ∈ N := ⟨hadj, hv⟩
    by_cases hcls : (cls N).ncard ≤ t - 1
    · exact Or.inl (Set.mem_biUnion hN (by simp [piece, hcls, hu_cls]))
    · exact Or.inr (Set.mem_biUnion hN (by simp [piece, hcls, hv_N]))

/-- **Gurski–Wanke theorem**: if a finite simple graph `G` has `G.rankwidth ≤ k` and contains no
subgraph isomorphic to `completeBipartiteGraph (Fin t) (Fin t)` (`1 ≤ t`), then
`G.treewidth ≤ 3 * (t - 1) * 2 ^ k`. -/
theorem treewidth_le_of_rankwidth_le_of_isEmpty_copy_completeBipartiteGraph [Finite V]
    {G : SimpleGraph V} {k t : ℕ} (ht : 1 ≤ t) (hrw : G.rankwidth ≤ k)
    (hKtt : IsEmpty (Copy (completeBipartiteGraph (Fin t) (Fin t)) G)) :
    G.treewidth ≤ 3 * (t - 1) * 2 ^ k := by
  classical
  rcases rankwidth_le_iff.mp hrw with hsub | ⟨m, T, lam, hL, hcut⟩
  · have hbot : G = ⊥ := by
      ext u v
      exact iff_of_false (fun hadj ↦ hadj.ne (Subsingleton.elim u v)) (by simp)
    rw [hbot, treewidth_bot]
    exact Nat.zero_le _
  · rw [treewidth_le_iff_forall_brambleOrder_le]
    intro ℬ hℬ
    by_contra hgt
    push Not at hgt
    have hTr : T.IsTree := hL.1.2.1
    let Xside : Fin m → Fin m → Set V := fun a b ↦ lam ⁻¹' T.treeEdgeSide a b
    have hex_cov : ∀ a b : Fin m, T.Adj a b →
        ∃ S : Set V, S.ncard ≤ (t - 1) * 2 ^ k ∧
          ∀ ⦃u v : V⦄, u ∈ Xside a b → v ∈ (Xside a b)ᶜ → G.Adj u v → u ∈ S ∨ v ∈ S :=
      fun a b hadj ↦ exists_cutVertexCover_of_isEmpty_copy ht hKtt (hcut hadj)
    let rawCover : Fin m → Fin m → Set V := fun a b ↦
      if hadj : T.Adj a b then (hex_cov a b hadj).choose else ∅
    let edgeCover : Fin m → Fin m → Set V := fun a b ↦
      rawCover (min a b) (max a b)
    have hedge_symm : ∀ a b : Fin m, edgeCover a b = edgeCover b a := fun a b ↦ by
      dsimp only [edgeCover]
      rw [min_comm, max_comm]
    have hedge_adj : ∀ {a b : Fin m}, T.Adj a b → T.Adj (min a b) (max a b) := by
      intro a b hadj
      by_cases hab : a ≤ b
      · rwa [min_eq_left hab, max_eq_right hab]
      · rw [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab)]
        exact hadj.symm
    have hedge_card : ∀ {a b : Fin m}, T.Adj a b → (edgeCover a b).ncard ≤ (t - 1) * 2 ^ k := by
      intro a b hadj
      have hm := hedge_adj hadj
      dsimp only [edgeCover, rawCover]
      simp only [hm, ↓reduceDIte]
      exact (hex_cov _ _ hm).choose_spec.1
    have hedge_sep : ∀ {a b : Fin m}, T.Adj a b →
        ∀ ⦃u v : V⦄, u ∈ Xside a b → v ∈ Xside b a → G.Adj u v →
          u ∈ edgeCover a b ∨ v ∈ edgeCover a b := by
      intro a b hadj u v hu hv huv
      have hm := hedge_adj hadj
      have hspec : ∀ ⦃x y : V⦄, x ∈ Xside (min a b) (max a b) →
          y ∈ (Xside (min a b) (max a b))ᶜ → G.Adj x y →
            x ∈ edgeCover a b ∨ y ∈ edgeCover a b := by
        dsimp only [edgeCover, rawCover]
        simp only [hm, ↓reduceDIte]
        exact (hex_cov _ _ hm).choose_spec.2
      have hcompl_ab : (Xside a b)ᶜ = Xside b a := by
        dsimp only [Xside]
        rw [← Set.preimage_compl, hTr.compl_treeEdgeSide hadj]
      have hcompl_ba : (Xside b a)ᶜ = Xside a b := by
        dsimp only [Xside]
        rw [← Set.preimage_compl, hTr.compl_treeEdgeSide hadj.symm]
      by_cases hab : a ≤ b
      · rw [min_eq_left hab, max_eq_right hab] at hspec
        exact hspec hu (hcompl_ab.symm ▸ hv) huv
      · rw [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab)] at hspec
        exact (hspec hv (hcompl_ba.symm ▸ hu) huv.symm).symm
    let Heavy : Fin m → Fin m → Prop := fun s u ↦
      T.Adj s u ∧ ∃ B ∈ ℬ, Disjoint B (edgeCover s u) ∧ B ⊆ Xside u s
    have hnot_both : ∀ {s u : Fin m}, Heavy s u → ¬ Heavy u s := by
      rintro s u ⟨hadj, B₁, hB₁, hdisj₁, hsub₁⟩ ⟨_, B₂, hB₂, hdisj₂, hsub₂⟩
      have hdisj_sides : Disjoint (Xside u s) (Xside s u) :=
        (hTr.disjoint_treeEdgeSide hadj.symm).preimage lam
      rcases hℬ.touches hB₁ hB₂ with ⟨x, hx₁, hx₂⟩ | ⟨x, hx₁, y, hy₂, hxy⟩
      · exact Set.disjoint_left.mp hdisj_sides (hsub₁ hx₁) (hsub₂ hx₂)
      · rcases hedge_sep hadj.symm (hsub₁ hx₁) (hsub₂ hy₂) hxy with hx_cov | hy_cov
        · exact Set.disjoint_left.mp hdisj₁ hx₁ (hedge_symm s u ▸ hx_cov)
        · exact Set.disjoint_left.mp hdisj₂ hy₂ hy_cov
    have hex_sink : ∃ s : Fin m, ∀ u : Fin m, ¬ Heavy s u := by
      by_cases hex : ∃ s u : Fin m, Heavy s u
      · let Q : ℕ → Prop := fun d ↦ ∃ s u : Fin m, Heavy s u ∧ (T.treeEdgeSide u s).ncard = d
        obtain ⟨s₀, u₀, hH₀⟩ := hex
        obtain ⟨s, u, hH_su, hmin_su⟩ :=
          Nat.sInf_mem (s := {d : ℕ | Q d}) ⟨(T.treeEdgeSide u₀ s₀).ncard, s₀, u₀, hH₀, rfl⟩
        refine ⟨u, fun w hH_uw ↦ ?_⟩
        by_cases hws : w = s
        · subst hws
          exact hnot_both hH_su hH_uw
        · have hssub := hTr.treeEdgeSide_ssubset_of_adj hH_uw.1.symm hws
          have hlt_card : (T.treeEdgeSide w u).ncard < (T.treeEdgeSide u s).ncard :=
            Set.ncard_lt_ncard hssub (Set.toFinite _)
          have hle_min := Nat.sInf_le (s := {d : ℕ | Q d}) ⟨u, w, hH_uw, rfl⟩
          omega
      · push Not at hex
        obtain ⟨B₀, hB₀⟩ : ℬ.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, brambleOrder_empty] at hgt
          omega
        obtain ⟨v₀, _⟩ := hℬ.nonempty_of_mem hB₀
        exact ⟨lam v₀, hex (lam v₀)⟩
    obtain ⟨s, hsink⟩ := hex_sink
    let hNfin := Set.toFinite (T.neighborSet s)
    let N : Finset (Fin m) := hNfin.toFinset
    let Z : Set V := (lam ⁻¹' {s}) ∪ ⋃ u ∈ N, edgeCover s u
    have hZ_card : Z.ncard ≤ 3 * (t - 1) * 2 ^ k + 1 := by
      have hlam_le : (lam ⁻¹' ({s} : Set (Fin m))).ncard ≤ 1 :=
        Set.ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb ↦ hL.2.1 (ha.trans hb.symm)
      have hbi_le : (⋃ u ∈ N, edgeCover s u).ncard ≤ ∑ u ∈ N, (edgeCover s u).ncard :=
        ncard_biUnion_finset_le N (edgeCover s)
      have hsum_le : ∑ u ∈ N, (edgeCover s u).ncard ≤ ∑ _u ∈ N, (t - 1) * 2 ^ k :=
        Finset.sum_le_sum fun u hu ↦ hedge_card (hNfin.mem_toFinset.mp hu)
      rw [Finset.sum_const, smul_eq_mul] at hsum_le
      have hN_le : N.card ≤ 3 := by
        rw [← Set.ncard_coe_finset, hNfin.coe_toFinset]
        exact hL.1.2.2 s
      calc Z.ncard
          ≤ (lam ⁻¹' {s}).ncard + (⋃ u ∈ N, edgeCover s u).ncard :=
            Set.ncard_union_le (lam ⁻¹' {s}) (⋃ u ∈ N, edgeCover s u)
        _ ≤ 1 + ∑ u ∈ N, (edgeCover s u).ncard := Nat.add_le_add hlam_le hbi_le
        _ ≤ 1 + N.card * ((t - 1) * 2 ^ k) := Nat.add_le_add_left hsum_le 1
        _ ≤ 1 + 3 * ((t - 1) * 2 ^ k) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hN_le) 1
        _ = 3 * (t - 1) * 2 ^ k + 1 := by ring
    have hZ_cov : IsBrambleCover ℬ Z := by
      intro B hB
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
      obtain ⟨v₀, hv₀⟩ := hℬ.nonempty_of_mem hB
      have hv₀_not_s : lam v₀ ≠ s := fun hs_eq ↦
        Set.disjoint_left.mp hnot (Or.inl hs_eq) hv₀
      have hnt : Nontrivial (Fin m) := ⟨lam v₀, s, hv₀_not_s⟩
      obtain ⟨u₀, hadj₀⟩ := hTr.connected.preconnected.exists_adj_of_nontrivial s
      have hv₀_branch : ∃ u ∈ N, v₀ ∈ Xside u s := by
        by_cases h0 : lam v₀ ∈ T.treeEdgeSide u₀ s
        · exact ⟨u₀, hNfin.mem_toFinset.mpr hadj₀, h0⟩
        · have h1 : lam v₀ ∈ T.treeEdgeSide s u₀ := by
            by_contra hn
            exact h0 (hTr.compl_treeEdgeSide hadj₀ ▸ hn)
          rw [hTr.treeEdgeSide_eq_singleton_union_biUnion hadj₀] at h1
          rcases h1 with hsingle | hbi
          · exact (hv₀_not_s (Set.mem_singleton_iff.mp hsingle)).elim
          · obtain ⟨u, ⟨hu, _⟩, hvu⟩ := Set.mem_iUnion₂.mp hbi
            exact ⟨u, hNfin.mem_toFinset.mpr hu, hvu⟩
      obtain ⟨u, huN, hv₀_u⟩ := hv₀_branch
      have hadj_su : T.Adj s u := hNfin.mem_toFinset.mp huN
      have hdisj_cov : Disjoint B (edgeCover s u) :=
        hnot.symm.mono_right (Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem huN) _)
      have hB_sub : B ⊆ Xside u s := by
        intro x hx
        have hconn := hℬ.connected_of_mem hB
        obtain ⟨p⟩ := hconn.preconnected ⟨v₀, hv₀⟩ ⟨x, hx⟩
        have hwalk : ∀ {a b : B}, (G.induce B).Walk a b → a.1 ∈ Xside u s → b.1 ∈ Xside u s := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a w b haw q ih =>
            intro ha_mem
            refine ih ?_
            by_contra hw_not
            have hw_other : w.1 ∈ Xside s u := by
              dsimp only [Xside] at hw_not ⊢
              rw [← hTr.compl_treeEdgeSide hadj_su.symm]
              exact hw_not
            rcases hedge_sep hadj_su.symm ha_mem hw_other haw with ha_cov | hw_cov
            · exact Set.disjoint_left.mp hdisj_cov a.2 (hedge_symm s u ▸ ha_cov)
            · exact Set.disjoint_left.mp hdisj_cov w.2 (hedge_symm s u ▸ hw_cov)
        exact hwalk p hv₀_u
      exact hsink u ⟨hadj_su, B, hB, hdisj_cov, hB_sub⟩
    have hord_le : brambleOrder ℬ ≤ Z.ncard := hZ_cov.brambleOrder_le_ncard
    omega

end GurskiWanke

/-! ### Non-vacuity examples -/

section Examples

example :
    ∃ (G : SimpleGraph (Fin 5)) (X Y : Set (Fin 5)),
      IsBalancedBipartition X Y ∧ cutRankPair G X Y = 2 ∧
      0 < minBalancedCutRank G ∧ 0 < rankExpansion G := by
  refine ⟨cycleGraph 5, ({0, 1} : Set (Fin 5)), ({0, 1} : Set (Fin 5))ᶜ, ?_, ?_, ?_, ?_⟩
  · have h2 : (({0, 1} : Set (Fin 5))).ncard = 2 := Set.ncard_pair (by decide)
    have h3 : (({0, 1} : Set (Fin 5))ᶜ).ncard = 3 := by
      have hs := Set.ncard_add_ncard_compl ({0, 1} : Set (Fin 5))
      rw [h2, Nat.card_fin] at hs
      omega
    exact ⟨disjoint_compl_right, Set.union_compl_self _,
      by rw [h2, Nat.card_fin]; omega, by rw [h3, Nat.card_fin]; omega⟩
  · rw [cutRankPair_compl_right]
    exact cutRank_cycleGraph_five_of_ncard_eq_two (Set.ncard_pair (by decide))
  · obtain ⟨X, Y, hbal, heq⟩ := exists_isBalancedBipartition_cutRankPair_eq (cycleGraph 5)
      (by rw [Nat.card_fin]; omega)
    rw [← heq, cutRankPair_eq_cutRank_of_isCompl _ hbal.1 hbal.2.1]
    by_contra h0
    have hr0 : (cycleGraph 5).cutRank X = 0 := by omega
    obtain ⟨hX_lo, hX_hi, _, _⟩ := (isBalancedBipartition_iff_lower_and_upper.mp hbal).2.2
    rw [Nat.card_fin] at hX_lo hX_hi
    have hconn := connected_cycleGraph_add_one (n := 4)
    obtain ⟨x, hx⟩ : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨y, hy⟩ : Xᶜ.Nonempty := by
      have hs := Set.ncard_add_ncard_compl X
      rw [Nat.card_fin] at hs
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨p⟩ := hconn.preconnected x y
    have hwalk : ∀ {a b : Fin 5}, (cycleGraph 5).Walk a b → a ∈ X → b ∈ X := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a w b haw q ih =>
        intro ha
        refine ih ?_
        by_contra hw
        exact cutRank_eq_zero_iff.mp hr0 a ha w hw haw
    exact hy (hwalk p hx)
  · have h2 : (({0, 1} : Set (Fin 5))).ncard = 2 := Set.ncard_pair (by decide)
    have hle := le_rankExpansion_of_ncard_le (cycleGraph 5) (S := ({0, 1} : Set (Fin 5)))
      (by rw [h2, Nat.card_fin]; omega)
    have hrk := cutRank_cycleGraph_five_of_ncard_eq_two (S := ({0, 1} : Set (Fin 5))) h2
    rw [hrk, h2] at hle
    linarith

end Examples

end PaperLib.SimpleGraph

