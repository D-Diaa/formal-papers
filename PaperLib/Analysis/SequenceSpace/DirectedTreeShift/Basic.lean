/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.FrechetShift
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Directed Trees, Trajectory Sets, and Closed-Graph Weighted Backward Shifts

Combinatorial directed trees (both rooted and unrooted, in the sense of Jabłoński–Jung–Stochel),
finite `n`-step directed trajectory sets, canonical unilateral (`ℕ`) and bilateral (`ℤ`) successor
tree models, and closed-graph weighted backward shifts on Fréchet sequence spaces over arbitrary
locally out-finite digraphs, proved under standard Lean axioms.

## Main declarations

* `Digraph.IsDirectedTree`, `Digraph.isDirectedTree_iff_isRootedTree`,
  `Digraph.Iso.isDirectedTree_iff`: directed trees (connected inclusive underlying simple graph,
  directed acyclicity, at most one parent per vertex, at most one source), equivalence with
  `Digraph.IsRootedTree`, and isomorphism invariance.
* `Digraph.walkTrajectories`, `Digraph.natSuccDigraph`, `Digraph.intSuccDigraph`,
  `Digraph.isDirectedTree_natSuccDigraph`, `Digraph.isDirectedTree_intSuccDigraph`,
  `Digraph.isDirectedTree_outStar`, `Digraph.not_isDirectedTree_inStar`,
  `Digraph.not_isDirectedTree_cycleFinThree`, `Digraph.not_isDirectedTree_bot_fin_two`: finite
  `n`-step directed trajectory sets, canonical rooted (`ℕ`) and unrooted (`ℤ`) successor trees,
  and positive/negative finite benchmarks.
* `SequenceSpace.IsTreeBackwardInv`, `SequenceSpace.treeBackwardShiftCLM`,
  `SequenceSpace.coord_treeBackwardShiftCLM_pow`,
  `SequenceSpace.coord_treeBackwardShiftCLM_pow_of_outNeighborSet_singleton`,
  `SequenceSpace.coord_treeBackwardShiftCLM_pow_eq_zero_of_outNeighborSet_singleton_isSink`,
  `SequenceSpace.exists_ne_zero_treeBackwardShiftCLM_eq_zero_of_branching`,
  `SequenceSpace.not_injective_treeBackwardShiftCLM_of_branching`,
  `SequenceSpace.treeBackwardShiftCLM_natSuccDigraph_eq_uniBackwardShiftCLM`,
  `SequenceSpace.treeBackwardShiftCLM_intSuccDigraph_eq_biBackwardShiftCLM`: closed-graph weighted
  backward shifts on Fréchet sequence spaces over locally out-finite digraphs, exact trajectory
  iterate formulas, eventual vanishing along finite branches, branching non-injectivity, and
  agreement with classical unilateral and bilateral weighted backward shifts.
-/

public section

open Function Relation

namespace Digraph

/-! ### Section 1: Directed Trees, Trajectory Sets, and Canonical Models (`ℕ`, `ℤ`) -/

section DirectedTree
variable {V : Type*}

/-- A digraph `D` is a **directed tree** (covering both rooted and unrooted directed trees on an
arbitrary vertex type `V`) if its inclusive underlying simple graph is connected, `D` is
directed-acyclic, every vertex has at most one parent, and `D` has at most one source (root). -/
@[expose] def IsDirectedTree (D : Digraph V) : Prop :=
  D.toSimpleGraphInclusive.Connected ∧ D.IsAcyclic ∧
    (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧ D.rootSet.Subsingleton

/-- Definitional unfolding of `Digraph.IsDirectedTree`. -/
theorem isDirectedTree_def (D : Digraph V) :
    D.IsDirectedTree = (D.toSimpleGraphInclusive.Connected ∧ D.IsAcyclic ∧
      (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧ D.rootSet.Subsingleton) := rfl

@[simp, grind =] theorem isDirectedTree_iff {D : Digraph V} :
    D.IsDirectedTree ↔ D.toSimpleGraphInclusive.Connected ∧ D.IsAcyclic ∧
      (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧ D.rootSet.Subsingleton := .rfl

/-- The inclusive underlying simple graph of a directed tree is connected. -/
theorem IsDirectedTree.connected {D : Digraph V} (h : D.IsDirectedTree) :
    D.toSimpleGraphInclusive.Connected := h.1

/-- Every directed tree is directed-acyclic. -/
theorem IsDirectedTree.isAcyclic {D : Digraph V} (h : D.IsDirectedTree) : D.IsAcyclic := h.2.1

/-- Every vertex in a directed tree has at most one parent (in-neighbor). -/
theorem IsDirectedTree.inNeighborSet_subsingleton {D : Digraph V} (h : D.IsDirectedTree) (v : V) :
    (D.inNeighborSet v).Subsingleton := h.2.2.1 v

/-- A directed tree has at most one source (root). -/
theorem IsDirectedTree.rootSet_subsingleton {D : Digraph V} (h : D.IsDirectedTree) :
    D.rootSet.Subsingleton := h.2.2.2

/-- Parent uniqueness in a directed tree: if `D.Adj u₁ v` and `D.Adj u₂ v`, then `u₁ = u₂`. -/
theorem IsDirectedTree.eq_of_adj_right {D : Digraph V} (h : D.IsDirectedTree) {u₁ u₂ v : V}
    (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v) : u₁ = u₂ := h.inNeighborSet_subsingleton v h₁ h₂

/-- Every directed tree is an out-forest (`Digraph.IsOutForest`). -/
theorem IsDirectedTree.isOutForest {D : Digraph V} (h : D.IsDirectedTree) : D.IsOutForest :=
  isOutForest_iff.mpr ⟨h.isAcyclic, fun _ _ _ h₁ h₂ ↦ h.eq_of_adj_right h₁ h₂⟩

/-- Every directed tree is asymmetric (`Digraph.IsOriented`). -/
theorem IsDirectedTree.isOriented {D : Digraph V} (h : D.IsDirectedTree) : D.IsOriented :=
  h.isAcyclic.isOriented

/-- Every directed tree is loopless (`Digraph.IsLoopless`). -/
theorem IsDirectedTree.isLoopless {D : Digraph V} (h : D.IsDirectedTree) : D.IsLoopless :=
  h.isAcyclic.isLoopless

/-- **Equivalence with `Digraph.IsRootedTree`**: on any vertex type `V`, `D` is a directed tree iff
`D` is an oriented tree in which every vertex has at most one parent. -/
theorem isDirectedTree_iff_isRootedTree {D : Digraph V} : D.IsDirectedTree ↔ D.IsRootedTree := by
  refine ⟨fun h ↦ isRootedTree_iff.mpr ⟨isOrientedTree_iff.mpr ⟨h.isOriented,
    ⟨h.connected, h.isOutForest.isAcyclic_toSimpleGraphInclusive⟩⟩, h.inNeighborSet_subsingleton⟩,
    fun h ↦ ?_⟩
  obtain ⟨hor, hpar⟩ := isRootedTree_iff.mp h
  obtain ⟨_, htree⟩ := isOrientedTree_iff.mp hor
  have hout : D.IsOutForest := isOutForest_iff.mpr ⟨h.isAcyclic, fun _ _ v h₁ h₂ ↦ hpar v h₁ h₂⟩
  refine isDirectedTree_iff.mpr ⟨htree.1, h.isAcyclic, hpar, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  exact hout.eq_of_isSource_of_toWCC_eq (mem_rootSet_iff.mp hr₁) (mem_rootSet_iff.mp hr₂)
    (toWCC_eq_iff_reachable.mpr (htree.1 r₁ r₂))

/-- Digraph isomorphisms preserve and reflect `Digraph.IsDirectedTree`. -/
theorem Iso.isDirectedTree_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsDirectedTree ↔ E.IsDirectedTree := by
  let ψ : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv,
          ne_eq, φ.injective.eq_iff, φ.map_rel_iff] }
  rw [Digraph.isDirectedTree_iff_isRootedTree, Digraph.isDirectedTree_iff_isRootedTree,
    isRootedTree_iff, isRootedTree_iff, isOrientedTree_iff, isOrientedTree_iff]
  refine ⟨fun ⟨⟨hor, htree⟩, hpar⟩ ↦ ⟨⟨?_, ψ.isTree_iff.mp htree⟩, ?_⟩,
    fun ⟨⟨hor, htree⟩, hpar⟩ ↦ ⟨⟨?_, ψ.isTree_iff.mpr htree⟩, ?_⟩⟩
  · refine Digraph.isOriented_iff.mpr fun x y hxy hyx ↦ ?_
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    exact Digraph.isOriented_iff.mp hor (φ.map_rel_iff.mp hxy) (φ.map_rel_iff.mp hyx)
  · intro w x₁ hx₁ x₂ hx₂
    obtain ⟨v, rfl⟩ := φ.surjective w; obtain ⟨u₁, rfl⟩ := φ.surjective x₁
    obtain ⟨u₂, rfl⟩ := φ.surjective x₂
    exact congrArg φ (hpar v (φ.map_rel_iff.mp hx₁) (φ.map_rel_iff.mp hx₂))
  · exact Digraph.isOriented_iff.mpr fun u v huv hvu ↦
      Digraph.isOriented_iff.mp hor (φ.map_rel_iff.mpr huv) (φ.map_rel_iff.mpr hvu)
  · intro v u₁ hu₁ u₂ hu₂
    exact φ.injective (hpar (φ v) (φ.map_rel_iff.mpr hu₁) (φ.map_rel_iff.mpr hu₂))

/-- The set of `n`-step directed trajectories `γ : Fin (n + 1) → V` in `D` starting at `v`. -/
def walkTrajectories (D : Digraph V) (n : ℕ) (v : V) : Set (Fin (n + 1) → V) :=
  {γ | γ 0 = v ∧ ∀ i : Fin n, D.Adj (γ i.castSucc) (γ i.succ)}

/-- Definitional unfolding of `Digraph.walkTrajectories`. -/
theorem walkTrajectories_def (D : Digraph V) (n : ℕ) (v : V) :
    D.walkTrajectories n v =
      {γ | γ 0 = v ∧ ∀ i : Fin n, D.Adj (γ i.castSucc) (γ i.succ)} := by rfl

@[simp, grind =] theorem mem_walkTrajectories_iff {D : Digraph V} {n : ℕ} {v : V}
    {γ : Fin (n + 1) → V} :
    γ ∈ D.walkTrajectories n v ↔
      γ 0 = v ∧ ∀ i : Fin n, D.Adj (γ i.castSucc) (γ i.succ) := by rfl

/-- Zero-step trajectories starting at `v` consist solely of `fun _ ↦ v`. -/
@[simp] theorem walkTrajectories_zero (D : Digraph V) (v : V) :
    D.walkTrajectories 0 v = {fun _ ↦ v} := by
  ext γ; simp only [mem_walkTrajectories_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h0, _⟩ ↦ funext fun i ↦ Fin.eq_zero i ▸ h0,
    fun h ↦ ⟨by simp [h], fun i ↦ Fin.elim0 i⟩⟩

/-- Recursive decomposition of `(n + 1)`-step trajectories starting at `v` over children. -/
theorem walkTrajectories_succ (D : Digraph V) (n : ℕ) (v : V) :
    D.walkTrajectories (n + 1) v =
      ⋃ u ∈ D.outNeighborSet v, Fin.cons v '' D.walkTrajectories n u := by
  ext γ; simp only [mem_walkTrajectories_iff, mem_outNeighborSet_iff, Set.mem_iUnion, Set.mem_image]
  refine ⟨fun ⟨h0, hstep⟩ ↦ ⟨γ 1, by simpa [h0] using hstep 0, Fin.tail γ,
    ⟨rfl, fun j ↦ by simpa [Fin.tail] using hstep j.succ⟩, h0 ▸ Fin.cons_self_tail γ⟩, ?_⟩
  rintro ⟨u, huv, η, ⟨hη0, hη⟩, rfl⟩
  exact ⟨rfl, Fin.cases (by simpa [hη0] using huv) (fun j ↦ by simpa [Fin.cons_succ] using hη j)⟩

/-- On a locally out-finite digraph `D`, `D.walkTrajectories n v` is finite for all `n`, `v`. -/
theorem IsOutLocallyFinite.finite_walkTrajectories {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    (n : ℕ) (v : V) : (D.walkTrajectories n v).Finite := by
  induction n generalizing v with
  | zero => rw [walkTrajectories_zero]; exact Set.finite_singleton _
  | succ n ih =>
    rw [walkTrajectories_succ]
    exact (IsOutLocallyFinite.outNeighborSet_finite hfin v).biUnion
      fun u _ ↦ (ih u).image (Fin.cons (α := fun _ ↦ V) v)

end DirectedTree

section CanonicalTrees

/-- The **unilateral successor digraph** on `ℕ` (`n → n + 1`), rooted at `0`. -/
def natSuccDigraph : Digraph ℕ where Adj n m := m = n + 1

/-- Definitional unfolding of `Digraph.natSuccDigraph`. -/
theorem natSuccDigraph_def : natSuccDigraph = ⟨fun n m ↦ m = n + 1⟩ := by rfl

@[simp, grind =] theorem natSuccDigraph_adj (n m : ℕ) :
    natSuccDigraph.Adj n m ↔ m = n + 1 := by rfl

@[simp, grind =] theorem outNeighborSet_natSuccDigraph (n : ℕ) :
    natSuccDigraph.outNeighborSet n = {n + 1} := by ext m; simp

@[simp, grind =] theorem inNeighborSet_natSuccDigraph_zero :
    natSuccDigraph.inNeighborSet 0 = ∅ := by ext m; simp

@[simp, grind =] theorem inNeighborSet_natSuccDigraph_succ (n : ℕ) :
    natSuccDigraph.inNeighborSet (n + 1) = {n} := by
  ext m; simp only [mem_inNeighborSet_iff, natSuccDigraph_adj, Set.mem_singleton_iff]; omega

/-- The root set of `natSuccDigraph` is `{0}`. -/
@[simp, grind =] theorem rootSet_natSuccDigraph : natSuccDigraph.rootSet = {0} := by
  ext n; simp only [mem_rootSet_iff, isSource_iff, natSuccDigraph_adj, Set.mem_singleton_iff]
  cases n with
  | zero => simp
  | succ m => exact ⟨fun h ↦ False.elim (h m rfl), fun h ↦ by omega⟩

/-- `natSuccDigraph` is locally out-finite. -/
theorem isOutLocallyFinite_natSuccDigraph : natSuccDigraph.IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff]; intro n; simp

private lemma transGen_natSuccDigraph_lt {n m : ℕ} (h : TransGen natSuccDigraph.Adj n m) :
    n < m := by
  induction h with
  | single hadj => simp only [natSuccDigraph_adj] at hadj; omega
  | tail _ hadj ih => simp only [natSuccDigraph_adj] at hadj; omega

private lemma reachable_zero_natSuccDigraph (n : ℕ) :
    natSuccDigraph.toSimpleGraphInclusive.Reachable 0 n := by
  induction n with
  | zero => exact .refl 0
  | succ m ih => exact ih.trans (SimpleGraph.Adj.reachable ⟨by omega, .inl rfl⟩)

/-- `natSuccDigraph` is a directed tree on `ℕ`. -/
theorem isDirectedTree_natSuccDigraph : natSuccDigraph.IsDirectedTree := by
  refine isDirectedTree_iff.mpr
    ⟨natSuccDigraph.toSimpleGraphInclusive.connected_iff_exists_forall_reachable.mpr
      ⟨0, reachable_zero_natSuccDigraph⟩,
      isAcyclic_iff.mpr fun n hn ↦ Nat.lt_irrefl n (transGen_natSuccDigraph_lt hn),
      fun v ↦ by cases v <;> simp, by rw [rootSet_natSuccDigraph]; exact Set.subsingleton_singleton⟩

/-- `natSuccDigraph` is a `Digraph.IsRootedTree`. -/
theorem isRootedTree_natSuccDigraph : natSuccDigraph.IsRootedTree :=
  isDirectedTree_iff_isRootedTree.mp isDirectedTree_natSuccDigraph

/-- The **bilateral successor digraph** on `ℤ` (`n → n + 1`), an unrooted directed tree. -/
def intSuccDigraph : Digraph ℤ where Adj n m := m = n + 1

/-- Definitional unfolding of `Digraph.intSuccDigraph`. -/
theorem intSuccDigraph_def : intSuccDigraph = ⟨fun n m ↦ m = n + 1⟩ := by rfl

@[simp, grind =] theorem intSuccDigraph_adj (n m : ℤ) :
    intSuccDigraph.Adj n m ↔ m = n + 1 := by rfl

@[simp, grind =] theorem outNeighborSet_intSuccDigraph (n : ℤ) :
    intSuccDigraph.outNeighborSet n = {n + 1} := by ext m; simp

@[simp, grind =] theorem inNeighborSet_intSuccDigraph (m : ℤ) :
    intSuccDigraph.inNeighborSet m = {m - 1} := by
  ext n; simp only [mem_inNeighborSet_iff, intSuccDigraph_adj, Set.mem_singleton_iff]; omega

/-- `intSuccDigraph` is unrooted (`rootSet = ∅`). -/
@[simp, grind =] theorem rootSet_intSuccDigraph : intSuccDigraph.rootSet = ∅ := by
  ext m
  simp only [mem_rootSet_iff, isSource_iff, intSuccDigraph_adj, Set.mem_empty_iff_false, iff_false,
    not_forall, Classical.not_not]
  exact ⟨m - 1, by omega⟩

/-- `intSuccDigraph` is locally out-finite. -/
theorem isOutLocallyFinite_intSuccDigraph : intSuccDigraph.IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff]; intro n; simp

private lemma transGen_intSuccDigraph_lt {n m : ℤ} (h : TransGen intSuccDigraph.Adj n m) :
    n < m := by
  induction h with
  | single hadj => simp only [intSuccDigraph_adj] at hadj; omega
  | tail _ hadj ih => simp only [intSuccDigraph_adj] at hadj; omega

private lemma reachable_zero_intSuccDigraph_natCast (k : ℕ) :
    intSuccDigraph.toSimpleGraphInclusive.Reachable 0 (k : ℤ) := by
  induction k with
  | zero => exact .refl 0
  | succ _ ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ⟨by omega, .inl ?_⟩)
    rw [intSuccDigraph_adj]; push_cast; ring

private lemma reachable_zero_intSuccDigraph_neg_natCast (k : ℕ) :
    intSuccDigraph.toSimpleGraphInclusive.Reachable 0 (-(k : ℤ)) := by
  induction k with
  | zero => exact .refl 0
  | succ _ ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ⟨by omega, .inr ?_⟩)
    rw [intSuccDigraph_adj]; push_cast; ring

/-- `intSuccDigraph` is a directed tree on `ℤ`. -/
theorem isDirectedTree_intSuccDigraph : intSuccDigraph.IsDirectedTree := by
  refine isDirectedTree_iff.mpr
    ⟨intSuccDigraph.toSimpleGraphInclusive.connected_iff_exists_forall_reachable.mpr
      ⟨0, fun z ↦ ?_⟩,
      isAcyclic_iff.mpr fun n hn ↦ lt_irrefl n (transGen_intSuccDigraph_lt hn),
      fun m ↦ by simp, by simp⟩
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  exacts [reachable_zero_intSuccDigraph_natCast k, reachable_zero_intSuccDigraph_neg_natCast k]

/-- Every finite out-star `outStar n` on `Fin (n + 1)` is a directed tree. -/
theorem isDirectedTree_outStar (n : ℕ) : (outStar n).IsDirectedTree :=
  isDirectedTree_iff_isRootedTree.mpr (isRootedTree_outStar n)

/-- For `2 ≤ n`, `inStar n` is not a directed tree (its sink `0` has multiple parents). -/
theorem not_isDirectedTree_inStar {n : ℕ} (hn : 2 ≤ n) : ¬ (inStar n).IsDirectedTree :=
  fun h ↦ not_isRootedForest_inStar hn (isDirectedTree_iff_isRootedTree.mp h).isRootedForest

/-- The directed `3`-cycle `cycleFinThree` is not a directed tree (it fails acyclicity). -/
theorem not_isDirectedTree_cycleFinThree : ¬ cycleFinThree.IsDirectedTree :=
  fun h ↦ not_isOutForest_cycleFinThree h.isOutForest

/-- `⊥` on `Fin 2` is not a directed tree (its underlying simple graph is disconnected). -/
theorem not_isDirectedTree_bot_fin_two : ¬ (⊥ : Digraph (Fin 2)).IsDirectedTree := fun h ↦ by
  obtain ⟨p⟩ := h.connected 0 1
  cases p with
  | cons hadj _ => exact hadj.2.elim id id

end CanonicalTrees

end Digraph

namespace SequenceSpace

/-! ### Section 2: Closed-Graph Weighted Backward Shifts on Locally Out-Finite Digraphs -/

/-- Invariance of a Fréchet sequence space `E` over `V` under `(B_{D, w} x)_v =
∑ᶠ u ∈ D.outNeighborSet v, w u * x_u`. -/
abbrev IsTreeBackwardInv (𝕜 V E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSequenceSpace 𝕜 V E] (D : Digraph V) (w : V → 𝕜) : Prop :=
  ∀ x : E, ∃ y : E, ∀ v : V,
    seqCoord 𝕜 V v y = ∑ᶠ u ∈ D.outNeighborSet v, w u * seqCoord 𝕜 V u x

section FrechetTreeShift
variable {𝕜 V E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 V E]

/-- **Closed-graph weighted backward shift** on a locally out-finite digraph `D`. -/
noncomputable def treeBackwardShiftCLM (D : Digraph V) (hfin : D.IsOutLocallyFinite) (w : V → 𝕜)
    (hmem : IsTreeBackwardInv 𝕜 V E D w) : E →L[𝕜] E :=
  let T : E →ₗ[𝕜] E :=
    { toFun := fun x ↦ (hmem x).choose
      map_add' := fun x y ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := V) fun v ↦ by
        have hf := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
        rw [map_add, (hmem _).choose_spec v, (hmem x).choose_spec v, (hmem y).choose_spec v,
          finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
          finsum_mem_eq_finite_toFinset_sum _ hf, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, mul_add]
      map_smul' := fun c x ↦ IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := V) fun v ↦ by
        have hf := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
        rw [RingHom.id_apply, map_smul, smul_eq_mul, (hmem _).choose_spec v, (hmem x).choose_spec v,
          finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_left_comm] }
  ⟨T, IsFrechetSequenceSpace.continuous_of_coord_continuous (𝕜 := 𝕜) (J := V) T fun v ↦ by
    classical
    have hf := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
    have heq : (fun x : E ↦ seqCoord 𝕜 V v (T x)) =
        fun x : E ↦ ∑ u ∈ hf.toFinset, w u * seqCoord 𝕜 V u x :=
      funext fun x ↦ ((hmem x).choose_spec v).trans (finsum_mem_eq_finite_toFinset_sum _ hf)
    rw [heq]
    refine Finset.induction_on hf.toFinset continuous_const fun u s hu ih ↦ ?_
    have hsum : (fun x : E ↦ ∑ z ∈ insert u s, w z * seqCoord 𝕜 V z x) =
        fun x : E ↦ w u * seqCoord 𝕜 V u x + ∑ z ∈ s, w z * seqCoord 𝕜 V z x :=
      funext fun _ ↦ Finset.sum_insert hu
    rw [hsum]
    exact (continuous_const.mul (seqCoord 𝕜 V (E := E) u).continuous).add ih⟩

@[simp, grind =] theorem coord_treeBackwardShiftCLM (D : Digraph V) (hfin : D.IsOutLocallyFinite)
    (w : V → 𝕜) (hmem : IsTreeBackwardInv 𝕜 V E D w) (x : E) (v : V) :
    seqCoord 𝕜 V v (treeBackwardShiftCLM D hfin w hmem x) =
      ∑ᶠ u ∈ D.outNeighborSet v, w u * seqCoord 𝕜 V u x := by
  exact (hmem x).choose_spec v

/-- Finite-`Finset` sum form of `coord_treeBackwardShiftCLM`. -/
theorem coord_treeBackwardShiftCLM_eq_sum (D : Digraph V) (hfin : D.IsOutLocallyFinite)
    (w : V → 𝕜) (hmem : IsTreeBackwardInv 𝕜 V E D w) (x : E) (v : V) :
    seqCoord 𝕜 V v (treeBackwardShiftCLM D hfin w hmem x) =
      ∑ u ∈ (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v).toFinset,
        w u * seqCoord 𝕜 V u x := by
  rw [coord_treeBackwardShiftCLM,
    finsum_mem_eq_finite_toFinset_sum _ (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v)]

/-- At any sink (leaf) `v` of `D`, `(B_{D, w} x)_v = 0` for every `x : E`. -/
theorem coord_treeBackwardShiftCLM_of_isSink {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    {w : V → 𝕜} (hmem : IsTreeBackwardInv 𝕜 V E D w) {v : V} (hv : D.IsSink v) (x : E) :
    seqCoord 𝕜 V v (treeBackwardShiftCLM D hfin w hmem x) = 0 := by
  rw [coord_treeBackwardShiftCLM, Digraph.isSink_iff_outNeighborSet_eq_empty.mp hv,
    finsum_mem_empty]

/-- **Exact trajectory-sum iterate formula** for `B_{D, w}^n` over `D.walkTrajectories n v`. -/
theorem coord_treeBackwardShiftCLM_pow (D : Digraph V) (hfin : D.IsOutLocallyFinite) (w : V → 𝕜)
    (hmem : IsTreeBackwardInv 𝕜 V E D w) (n : ℕ) (x : E) (v : V) :
    seqCoord 𝕜 V v (((treeBackwardShiftCLM D hfin w hmem) ^ n) x) =
      ∑ᶠ γ ∈ D.walkTrajectories n v,
        (∏ i : Fin n, w (γ i.succ)) * seqCoord 𝕜 V (γ (Fin.last n)) x := by
  induction n generalizing v with
  | zero => simp [Digraph.walkTrajectories_zero]
  | succ n ih =>
    classical
    rw [pow_succ', mul_apply_eq_comp, coord_treeBackwardShiftCLM_eq_sum]
    have hfin_out := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
    have hfin_traj := hfin.finite_walkTrajectories (n + 1) v
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin_traj]
    have hbi : hfin_traj.toFinset = hfin_out.toFinset.biUnion
        (fun u ↦ (hfin.finite_walkTrajectories n u).toFinset.image
          (fun η : Fin (n + 1) → V ↦ Fin.cons v η)) := by
      ext γ; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_image]
      rw [Digraph.walkTrajectories_succ]; simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨fun ⟨u, hu, η, hη, h⟩ ↦ ⟨u, hu, η, hη, h⟩,
        fun ⟨u, hu, η, hη, h⟩ ↦ ⟨u, hu, η, hη, h⟩⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih u, finsum_mem_eq_finite_toFinset_sum _ (hfin.finite_walkTrajectories n u),
        Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun η hη ↦ ?_
        have hη0 : η 0 = u := ((hfin.finite_walkTrajectories n u).mem_toFinset.mp hη).1
        have hprod : (∏ i : Fin (n + 1), w (Fin.cons (α := fun _ ↦ V) v η i.succ)) =
            w u * ∏ j : Fin n, w (η j.succ) := by rw [Fin.prod_univ_succ]; simp [hη0]
        have hlast : Fin.cons (α := fun _ ↦ V) v η (Fin.last (n + 1)) = η (Fin.last n) := rfl
        rw [hprod, hlast, mul_assoc]
      · intro η₁ _ η₂ _ hcons; funext j; simpa using congrFun hcons j.succ
    · intro u₁ _ u₂ _ hne s hs₁ hs₂ γ hγ
      obtain ⟨η₁, hη₁, rfl⟩ := Finset.mem_image.mp (hs₁ hγ)
      obtain ⟨η₂, hη₂, hcons⟩ := Finset.mem_image.mp (hs₂ hγ)
      have heq : Fin.cons (α := fun _ ↦ V) v η₂ 1 = Fin.cons (α := fun _ ↦ V) v η₁ 1 :=
        congrFun hcons 1
      simp only [Fin.cons_one, ((hfin.finite_walkTrajectories n u₁).mem_toFinset.mp hη₁).1,
        ((hfin.finite_walkTrajectories n u₂).mem_toFinset.mp hη₂).1] at heq
      exact (hne heq.symm).elim

/-- **Chain iterate formula**: along any chain `c : ℕ → V` with unique children `c (i + 1)` for
`i < n`, `(B_{D, w}^n x)_{c 0} = (∏ i ∈ Finset.range n, w (c (i + 1))) * x_{c n}`. -/
theorem coord_treeBackwardShiftCLM_pow_of_outNeighborSet_singleton {D : Digraph V}
    (hfin : D.IsOutLocallyFinite) {w : V → 𝕜} (hmem : IsTreeBackwardInv 𝕜 V E D w) {c : ℕ → V}
    {n : ℕ} (hc : ∀ i < n, D.outNeighborSet (c i) = {c (i + 1)}) (x : E) :
    seqCoord 𝕜 V (c 0) (((treeBackwardShiftCLM D hfin w hmem) ^ n) x) =
      (∏ i ∈ Finset.range n, w (c (i + 1))) * seqCoord 𝕜 V (c n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)),
      coord_treeBackwardShiftCLM, hc n (Nat.lt_succ_self n), finsum_mem_singleton,
      Finset.prod_range_succ, mul_assoc]

/-- **Eventual coordinate vanishing along a finite branch**: if `c i` has unique child `c (i + 1)`
for `i < k` and `c k` is a sink, then `(B_{D, w}^n x)_{c 0} = 0` for all `n > k` and `x : E`. -/
theorem coord_treeBackwardShiftCLM_pow_eq_zero_of_outNeighborSet_singleton_isSink {D : Digraph V}
    (hfin : D.IsOutLocallyFinite) {w : V → 𝕜} (hmem : IsTreeBackwardInv 𝕜 V E D w) {c : ℕ → V}
    {k n : ℕ} (hc : ∀ i < k, D.outNeighborSet (c i) = {c (i + 1)}) (hsink : D.IsSink (c k))
    (hn : k < n) (x : E) :
    seqCoord 𝕜 V (c 0) (((treeBackwardShiftCLM D hfin w hmem) ^ n) x) = 0 := by
  rw [show n = k + (1 + (n - (k + 1))) by omega, pow_add, pow_add, pow_one, mul_apply_eq_comp,
    mul_apply_eq_comp, coord_treeBackwardShiftCLM_pow_of_outNeighborSet_singleton hfin hmem hc,
    coord_treeBackwardShiftCLM_of_isSink hfin hmem hsink, mul_zero]

/-- Coordinate evaluation of `B_{D, w} eu` at a parent `v` of `u` (`D.Adj v u`). -/
theorem coord_treeBackwardShiftCLM_of_adj {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    {w : V → 𝕜} (hmem : IsTreeBackwardInv 𝕜 V E D w) {v u : V} (hvu : D.Adj v u) {eu : E}
    (heu_eq : seqCoord 𝕜 V u eu = 1) (heu_ne : ∀ z ≠ u, seqCoord 𝕜 V z eu = 0) :
    seqCoord 𝕜 V v (treeBackwardShiftCLM D hfin w hmem eu) = w u := by
  rw [coord_treeBackwardShiftCLM_eq_sum]
  have hf := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
  rw [Finset.sum_eq_single u
    (fun z _ hzu ↦ by rw [heu_ne z hzu, mul_zero])
    (fun hnot ↦ (hnot (hf.mem_toFinset.mpr hvu)).elim), heu_eq, mul_one]

/-- Coordinate evaluation of `B_{D, w} eu` at a vertex `v` not adjacent to `u` (`¬ D.Adj v u`). -/
theorem coord_treeBackwardShiftCLM_of_not_adj {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    {w : V → 𝕜} (hmem : IsTreeBackwardInv 𝕜 V E D w) {v u : V} (hvu : ¬ D.Adj v u) {eu : E}
    (heu_ne : ∀ z ≠ u, seqCoord 𝕜 V z eu = 0) :
    seqCoord 𝕜 V v (treeBackwardShiftCLM D hfin w hmem eu) = 0 := by
  rw [coord_treeBackwardShiftCLM_eq_sum]
  have hf := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
  exact Finset.sum_eq_zero fun z hz ↦ by
    have hzu : z ≠ u := fun h ↦ hvu (h ▸ hf.mem_toFinset.mp hz)
    rw [heu_ne z hzu, mul_zero]

/-- If `u` is a source of `D` and `eu : E` vanishes outside `{u}`, then `B_{D, w} eu = 0`. -/
theorem treeBackwardShiftCLM_eq_zero_of_isSource {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    {w : V → 𝕜} (hmem : IsTreeBackwardInv 𝕜 V E D w) {u : V} (hu : D.IsSource u) {eu : E}
    (heu_ne : ∀ z ≠ u, seqCoord 𝕜 V z eu = 0) :
    treeBackwardShiftCLM D hfin w hmem eu = 0 :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := V) fun v ↦
    (coord_treeBackwardShiftCLM_of_not_adj hfin hmem (hu.not_adj v) heu_ne).trans (map_zero _).symm

/-- If `u` has at most one parent in `D` and `D.Adj p u`, then `B_{D, w} eu = w u • ep` on
unit-coordinate vectors `eu, ep : E`. -/
theorem treeBackwardShiftCLM_eq_smul_of_adj {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    {p u : V} (hpar : (D.inNeighborSet u).Subsingleton) {w : V → 𝕜}
    (hmem : IsTreeBackwardInv 𝕜 V E D w) (hpu : D.Adj p u) {eu ep : E}
    (heu_eq : seqCoord 𝕜 V u eu = 1) (heu_ne : ∀ z ≠ u, seqCoord 𝕜 V z eu = 0)
    (hep_eq : seqCoord 𝕜 V p ep = 1) (hep_ne : ∀ z ≠ p, seqCoord 𝕜 V z ep = 0) :
    treeBackwardShiftCLM D hfin w hmem eu = w u • ep :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := V) fun v ↦ by
    rw [map_smul, smul_eq_mul]
    by_cases hvp : v = p
    · subst hvp
      rw [coord_treeBackwardShiftCLM_of_adj hfin hmem hpu heu_eq heu_ne, hep_eq, mul_one]
    · rw [coord_treeBackwardShiftCLM_of_not_adj hfin hmem (fun hvu ↦ hvp (hpar hvu hpu)) heu_ne,
        hep_ne v hvp, mul_zero]

/-- **Kernel witness on branching digraphs**: if `u₁ ≠ u₂` are distinct children of `v` with unique
parents in `D`, then `treeBackwardShiftCLM D hfin w hmem` annihilates a nonzero vector in `E` for
every weight family `w : V → 𝕜`. -/
theorem exists_ne_zero_treeBackwardShiftCLM_eq_zero_of_branching {D : Digraph V}
    (hfin : D.IsOutLocallyFinite) {v u₁ u₂ : V} (hne : u₁ ≠ u₂) (hv₁ : D.Adj v u₁)
    (hv₂ : D.Adj v u₂) (hpar₁ : (D.inNeighborSet u₁).Subsingleton)
    (hpar₂ : (D.inNeighborSet u₂).Subsingleton) (w : V → 𝕜) (hmem : IsTreeBackwardInv 𝕜 V E D w)
    {e₁ e₂ : E} (he₁_eq : seqCoord 𝕜 V u₁ e₁ = 1) (he₁_ne : ∀ z ≠ u₁, seqCoord 𝕜 V z e₁ = 0)
    (he₂_eq : seqCoord 𝕜 V u₂ e₂ = 1) (he₂_ne : ∀ z ≠ u₂, seqCoord 𝕜 V z e₂ = 0) :
    ∃ x : E, x ≠ 0 ∧ treeBackwardShiftCLM D hfin w hmem x = 0 := by
  by_cases hw₁ : w u₁ = 0
  · refine ⟨e₁, fun hz ↦ ?_, IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := V) fun z ↦ ?_⟩
    · have h1 := congrArg (seqCoord 𝕜 V u₁) hz
      rw [he₁_eq, map_zero] at h1
      exact one_ne_zero h1
    · rw [map_zero]
      by_cases hzv : z = v
      · subst hzv
        exact (coord_treeBackwardShiftCLM_of_adj hfin hmem hv₁ he₁_eq he₁_ne).trans hw₁
      · exact coord_treeBackwardShiftCLM_of_not_adj hfin hmem (fun hz₁ ↦ hzv (hpar₁ hz₁ hv₁))
          he₁_ne
  · refine ⟨w u₂ • e₁ - w u₁ • e₂, fun hz ↦ ?_,
      IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := V) fun z ↦ ?_⟩
    · have h2 := congrArg (seqCoord 𝕜 V u₂) hz
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he₁_ne u₂ hne.symm, he₂_eq,
        mul_zero, mul_one, zero_sub, map_zero, neg_eq_zero] at h2
      exact hw₁ h2
    · rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        map_zero]
      by_cases hzv : z = v
      · subst hzv
        rw [coord_treeBackwardShiftCLM_of_adj hfin hmem hv₁ he₁_eq he₁_ne,
          coord_treeBackwardShiftCLM_of_adj hfin hmem hv₂ he₂_eq he₂_ne, mul_comm, sub_self]
      · rw [coord_treeBackwardShiftCLM_of_not_adj hfin hmem (fun hz₁ ↦ hzv (hpar₁ hz₁ hv₁)) he₁_ne,
          coord_treeBackwardShiftCLM_of_not_adj hfin hmem (fun hz₂ ↦ hzv (hpar₂ hz₂ hv₂)) he₂_ne,
          mul_zero, mul_zero, sub_self]

/-- **Non-injectivity of weighted backward shifts on branching trees**. -/
theorem not_injective_treeBackwardShiftCLM_of_branching {D : Digraph V}
    (hfin : D.IsOutLocallyFinite) {v u₁ u₂ : V} (hne : u₁ ≠ u₂) (hv₁ : D.Adj v u₁)
    (hv₂ : D.Adj v u₂) (hpar₁ : (D.inNeighborSet u₁).Subsingleton)
    (hpar₂ : (D.inNeighborSet u₂).Subsingleton) (w : V → 𝕜) (hmem : IsTreeBackwardInv 𝕜 V E D w)
    {e₁ e₂ : E} (he₁_eq : seqCoord 𝕜 V u₁ e₁ = 1) (he₁_ne : ∀ z ≠ u₁, seqCoord 𝕜 V z e₁ = 0)
    (he₂_eq : seqCoord 𝕜 V u₂ e₂ = 1) (he₂_ne : ∀ z ≠ u₂, seqCoord 𝕜 V z e₂ = 0) :
    ¬ Injective (treeBackwardShiftCLM D hfin w hmem) := fun hinj ↦ by
  obtain ⟨x, hx, hBx⟩ := exists_ne_zero_treeBackwardShiftCLM_eq_zero_of_branching hfin hne hv₁ hv₂
    hpar₁ hpar₂ w hmem he₁_eq he₁_ne he₂_eq he₂_ne
  exact hx (hinj (hBx.trans (map_zero _).symm))

end FrechetTreeShift

section ClassicalShiftAgreement
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]

/-- On `Digraph.natSuccDigraph`, `IsTreeBackwardInv` coincides with `IsUniBackwardInv`. -/
theorem isTreeBackwardInv_natSuccDigraph_iff [IsFrechetSequenceSpace 𝕜 ℕ E] (w : ℕ → 𝕜) :
    IsTreeBackwardInv 𝕜 ℕ E Digraph.natSuccDigraph w ↔ IsUniBackwardInv 𝕜 E w :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦ by
    rw [Digraph.outNeighborSet_natSuccDigraph, finsum_mem_singleton]

/-- On `Digraph.natSuccDigraph`, `treeBackwardShiftCLM` equals `uniBackwardShiftCLM`. -/
theorem treeBackwardShiftCLM_natSuccDigraph_eq_uniBackwardShiftCLM [IsFrechetSequenceSpace 𝕜 ℕ E]
    (w : ℕ → 𝕜) (hmem : IsTreeBackwardInv 𝕜 ℕ E Digraph.natSuccDigraph w) :
    treeBackwardShiftCLM Digraph.natSuccDigraph Digraph.isOutLocallyFinite_natSuccDigraph w hmem =
      uniBackwardShiftCLM w ((isTreeBackwardInv_natSuccDigraph_iff w).mp hmem) := by
  ext x; exact IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℕ) fun _ ↦ by simp

/-- On `Digraph.intSuccDigraph`, `IsTreeBackwardInv` coincides with `IsBiBackwardInv`. -/
theorem isTreeBackwardInv_intSuccDigraph_iff [IsFrechetSequenceSpace 𝕜 ℤ E] (w : ℤ → 𝕜) :
    IsTreeBackwardInv 𝕜 ℤ E Digraph.intSuccDigraph w ↔ IsBiBackwardInv 𝕜 E w :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦ by
    rw [Digraph.outNeighborSet_intSuccDigraph, finsum_mem_singleton]

/-- On `Digraph.intSuccDigraph`, `treeBackwardShiftCLM` equals `biBackwardShiftCLM`. -/
theorem treeBackwardShiftCLM_intSuccDigraph_eq_biBackwardShiftCLM [IsFrechetSequenceSpace 𝕜 ℤ E]
    (w : ℤ → 𝕜) (hmem : IsTreeBackwardInv 𝕜 ℤ E Digraph.intSuccDigraph w) :
    treeBackwardShiftCLM Digraph.intSuccDigraph Digraph.isOutLocallyFinite_intSuccDigraph w hmem =
      biBackwardShiftCLM w ((isTreeBackwardInv_intSuccDigraph_iff w).mp hmem) := by
  ext x; exact IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun _ ↦ by simp

end ClassicalShiftAgreement

end SequenceSpace
