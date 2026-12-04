module

public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Penrose Tree-Graph Partition and Alternating-Sign Bounds

Combinatorial tree-graph partition for finite simple graphs, formalizing Penrose's rooted
breadth-first closure operator, the Boolean interval partition of connected spanning subgraphs
over spanning trees, the resulting alternating-sign identity for the Ursell function `φ(H)` and
connected spanning alternating sum `φ̃(H)`, spanning-tree upper bounds without a prescribed linear
order, and closed-form evaluations on trees and complete graphs.

## Main declarations

- **Spanning trees**: `PaperLib.SimpleGraph.spanningTreeFinset`,
  `PaperLib.SimpleGraph.spanningTreeFinset_def`, `PaperLib.SimpleGraph.mem_spanningTreeFinset`,
  `PaperLib.SimpleGraph.spanningTreeFinset_mono`,
  `PaperLib.SimpleGraph.spanningTreeFinset_eq_empty_of_not_connected`,
  `PaperLib.SimpleGraph.spanningTreeFinset_of_isEmpty`,
  `PaperLib.SimpleGraph.spanningTreeFinset_of_unique`,
  `PaperLib.SimpleGraph.spanningTreeFinset_self_of_isTree`.
- **Rooted tree parent and Penrose closure**: `PaperLib.SimpleGraph.penroseTreeParent`,
  `PaperLib.SimpleGraph.penroseTreeParent_def`,
  `PaperLib.SimpleGraph.IsTree.penroseTreeParent_adj`,
  `PaperLib.SimpleGraph.IsTree.dist_penroseTreeParent_add_one`,
  `PaperLib.SimpleGraph.IsTree.penroseTreeParent_unique`,
  `PaperLib.SimpleGraph.IsTree.adj_iff_penroseTreeParent`,
  `PaperLib.SimpleGraph.penroseClosure`, `PaperLib.SimpleGraph.penroseClosure_adj`,
  `PaperLib.SimpleGraph.penroseClosure_le`, `PaperLib.SimpleGraph.le_penroseClosure`,
  `PaperLib.SimpleGraph.IsPenroseCompatible`, `PaperLib.SimpleGraph.isPenroseCompatible_def`,
  `PaperLib.SimpleGraph.isPenroseCompatible_iff`, `PaperLib.SimpleGraph.penroseTrees`,
  `PaperLib.SimpleGraph.penroseTrees_def`, `PaperLib.SimpleGraph.mem_penroseTrees`,
  `PaperLib.SimpleGraph.penroseTrees_subset_spanningTreeFinset`,
  `PaperLib.SimpleGraph.card_penroseTrees_le_card_spanningTreeFinset`.
- **Penrose map and Boolean interval partition**: `PaperLib.SimpleGraph.penrosePredecessors`,
  `PaperLib.SimpleGraph.penrosePredecessors_def`,
  `PaperLib.SimpleGraph.mem_penrosePredecessors`, `PaperLib.SimpleGraph.penroseParent`,
  `PaperLib.SimpleGraph.penroseParent_def`, `PaperLib.SimpleGraph.penroseTreeOfConnected`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_def`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_adj`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_of_not_connected`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_le`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_connected`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_dist_eq`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_isTree`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_mem_spanningTreeFinset`,
  `PaperLib.SimpleGraph.penroseTreeParent_penroseTreeOfConnected`,
  `PaperLib.SimpleGraph.penroseTreeOfConnected_eq_iff`.
- **Penrose's tree-graph identity, Ursell bounds, and benchmarks**:
  `PaperLib.SimpleGraph.ursellSum_eq_neg_one_pow_mul_card_penroseTrees`,
  `PaperLib.SimpleGraph.ursell_eq_neg_one_pow_div_factorial_mul_card_penroseTrees`,
  `PaperLib.SimpleGraph.natAbs_ursellSum_le_card_spanningTreeFinset`,
  `PaperLib.SimpleGraph.abs_ursell_le_card_spanningTreeFinset_div_factorial`,
  `PaperLib.SimpleGraph.neg_one_pow_mul_ursellSum_nonneg`,
  `PaperLib.SimpleGraph.neg_one_pow_mul_ursell_nonneg`,
  `PaperLib.SimpleGraph.ursellSum_of_isTree`, `PaperLib.SimpleGraph.ursell_of_isTree`,
  `PaperLib.SimpleGraph.card_penroseTrees_top_fin_succ`,
  `PaperLib.SimpleGraph.ursellSum_top`, `PaperLib.SimpleGraph.ursell_top`.
-/

public section

open scoped Nat

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Spanning Trees -/

section SpanningTrees
variable {V : Type*}

/-- The finite set `𝒯(H)` of spanning trees `T ≤ H` of a finite simple graph `H`. -/
noncomputable def spanningTreeFinset [Fintype V] (H : SimpleGraph V) : Finset (SimpleGraph V) :=
  @Finset.filter _ (fun T : SimpleGraph V ↦ T ≤ H ∧ T.IsTree)
    (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite (SimpleGraph V)))

theorem spanningTreeFinset_def [Fintype V] (H : SimpleGraph V) :
    spanningTreeFinset H = @Finset.filter _ (fun T : SimpleGraph V ↦ T ≤ H ∧ T.IsTree)
      (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite (SimpleGraph V))) := by
  rfl

@[simp, grind =]
theorem mem_spanningTreeFinset [Fintype V] {H T : SimpleGraph V} :
    T ∈ spanningTreeFinset H ↔ T ≤ H ∧ T.IsTree := by simp [spanningTreeFinset_def]

/-- Adding edges to `H` preserves all spanning trees of `H`. -/
theorem spanningTreeFinset_mono [Fintype V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    spanningTreeFinset H₁ ⊆ spanningTreeFinset H₂ := fun _ hT ↦
  mem_spanningTreeFinset.mpr
    ⟨(mem_spanningTreeFinset.mp hT).1.trans hle, (mem_spanningTreeFinset.mp hT).2⟩

/-- A disconnected graph has no spanning trees. -/
theorem spanningTreeFinset_eq_empty_of_not_connected [Fintype V] {H : SimpleGraph V}
    (h : ¬ H.Connected) : spanningTreeFinset H = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hT ↦
    h ((mem_spanningTreeFinset.mp hT).2.connected.mono (mem_spanningTreeFinset.mp hT).1)

/-- An empty vertex type carries no spanning trees. -/
@[simp]
theorem spanningTreeFinset_of_isEmpty [Fintype V] [IsEmpty V] (H : SimpleGraph V) :
    spanningTreeFinset H = ∅ :=
  spanningTreeFinset_eq_empty_of_not_connected fun hconn ↦ IsEmpty.false hconn.nonempty.some

/-- On a `Unique` vertex type, `⊥` is the sole spanning tree of any graph `H`. -/
@[simp]
theorem spanningTreeFinset_of_unique [Fintype V] [Unique V] (H : SimpleGraph V) :
    spanningTreeFinset H = {⊥} := by
  ext T
  simp only [mem_spanningTreeFinset, Finset.mem_singleton]
  refine ⟨fun _ ↦ ?_, fun hT ↦ hT ▸ ⟨bot_le, IsTree.of_subsingleton⟩⟩
  ext u v; simp [Subsingleton.elim u v]

/-- A tree has itself as its unique spanning tree. -/
theorem spanningTreeFinset_self_of_isTree [Fintype V] {H : SimpleGraph V} (hH : H.IsTree) :
    spanningTreeFinset H = {H} := by
  classical
  ext T
  simp only [mem_spanningTreeFinset, Finset.mem_singleton]
  refine ⟨fun ⟨hle, hT⟩ ↦ ?_, fun hT ↦ by subst hT; exact ⟨le_rfl, hH⟩⟩
  have hc1 := hT.card_edgeFinset
  have hc2 := hH.card_edgeFinset
  exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (edgeFinset_mono hle) (by omega))

end SpanningTrees

/-! ### 2. Rooted Tree Parent and Penrose Closure -/

section TreeParentAndClosure
variable {V : Type*}

/-- Every vertex `w ≠ r₀` in a connected graph has a neighbor `p` one step closer to `r₀`. -/
private lemma exists_adj_dist_add_one {G : SimpleGraph V} (hG : G.Connected) (r₀ : V) {w : V}
    (hw : w ≠ r₀) :
    ∃ p : V, G.Adj p w ∧ G.dist r₀ p + 1 = G.dist r₀ w := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist r₀ w
  cases hrev : q.reverse with
  | nil => exact (hw rfl).elim
  | @cons _ p _ hadj q' =>
    have hqlen : q'.length + 1 = G.dist r₀ w := by
      have hrl := congrArg Walk.length hrev
      rw [Walk.length_reverse, hq, Walk.length_cons] at hrl
      exact hrl.symm
    have hle1 : G.dist r₀ p ≤ q'.length := by rw [dist_comm]; exact dist_le q'
    have hle2 : G.dist r₀ w ≤ G.dist r₀ p + 1 := by
      have htri := hG.dist_triangle (u := r₀) (v := p) (w := w)
      have hpw : G.dist p w = 1 := dist_eq_one_iff_adj.mpr hadj.symm
      omega
    exact ⟨p, hadj.symm, by omega⟩

/-- For a graph `T`, root `r₀`, and vertex `w`, `penroseTreeParent T r₀ w` chooses a neighbor `p`
of `w` in `T` with `T.dist r₀ p + 1 = T.dist r₀ w` if one exists, and returns `r₀` otherwise. -/
noncomputable def penroseTreeParent (T : SimpleGraph V) (r₀ w : V) : V :=
  let _ := Classical.propDecidable
  if h : ∃ p : V, T.Adj p w ∧ T.dist r₀ p + 1 = T.dist r₀ w then Classical.choose h else r₀

theorem penroseTreeParent_def (T : SimpleGraph V) (r₀ w : V) :
    penroseTreeParent T r₀ w =
      let _ := Classical.propDecidable
      if h : ∃ p : V, T.Adj p w ∧ T.dist r₀ p + 1 = T.dist r₀ w then
        Classical.choose h
      else r₀ := by
  rfl

/-- In a tree `T`, every `w ≠ r₀` has a unique neighbor `p` with
`T.dist r₀ p + 1 = T.dist r₀ w`. -/
private theorem IsTree.existsUnique_parent {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) {w : V}
    (hw : w ≠ r₀) :
    ∃! p : V, T.Adj p w ∧ T.dist r₀ p + 1 = T.dist r₀ w := by
  classical
  obtain ⟨p₀, hp₀_adj, hp₀_dist⟩ := exists_adj_dist_add_one hT.connected r₀ hw
  refine ⟨p₀, ⟨hp₀_adj, hp₀_dist⟩, fun p ⟨hp_adj, _hp_dist⟩ ↦ ?_⟩
  obtain ⟨P, hP_path, hP_len⟩ := (hT.connected r₀ p).exists_path_of_dist
  obtain ⟨P₀, hP₀_path, hP₀_len⟩ := (hT.connected r₀ p₀).exists_path_of_dist
  have hwP : w ∉ P.support := fun hmem ↦ by
    have h1 := dist_le (P.takeUntil w hmem)
    have h2 := P.length_takeUntil_le_length hmem
    omega
  have hwP₀ : w ∉ P₀.support := fun hmem ↦ by
    have h1 := dist_le (P₀.takeUntil w hmem)
    have h2 := P₀.length_takeUntil_le_length hmem
    omega
  have heq : P.concat hp_adj = P₀.concat hp₀_adj :=
    (hT.existsUnique_path r₀ w).unique (hP_path.concat hwP hp_adj) (hP₀_path.concat hwP₀ hp₀_adj)
  have hrev := congrArg Walk.reverse heq
  rw [Walk.reverse_concat, Walk.reverse_concat, Walk.cons.injEq] at hrev
  exact hrev.1

/-- In a tree `T`, `penroseTreeParent T r₀ w` is adjacent to `w` whenever `w ≠ r₀`. -/
theorem IsTree.penroseTreeParent_adj {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) {w : V}
    (hw : w ≠ r₀) : T.Adj (penroseTreeParent T r₀ w) w := by
  have hex : ∃ p : V, T.Adj p w ∧ T.dist r₀ p + 1 = T.dist r₀ w :=
    exists_adj_dist_add_one hT.connected r₀ hw
  simp only [penroseTreeParent_def, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

/-- In a tree `T`, `T.dist r₀ (penroseTreeParent T r₀ w) + 1 = T.dist r₀ w` whenever
`w ≠ r₀`. -/
theorem IsTree.dist_penroseTreeParent_add_one {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) {w : V}
    (hw : w ≠ r₀) :
    T.dist r₀ (penroseTreeParent T r₀ w) + 1 = T.dist r₀ w := by
  have hex : ∃ p : V, T.Adj p w ∧ T.dist r₀ p + 1 = T.dist r₀ w :=
    exists_adj_dist_add_one hT.connected r₀ hw
  simp only [penroseTreeParent_def, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

/-- Uniqueness of `penroseTreeParent T r₀ w` among neighbors of `w` one step closer to `r₀`. -/
theorem IsTree.penroseTreeParent_unique {T : SimpleGraph V} (hT : T.IsTree) {r₀ w p : V}
    (hadj : T.Adj p w) (hd : T.dist r₀ p + 1 = T.dist r₀ w) :
    penroseTreeParent T r₀ w = p := by
  have hw : w ≠ r₀ := by rintro rfl; simp at hd
  exact (IsTree.existsUnique_parent hT r₀ hw).unique
    ⟨IsTree.penroseTreeParent_adj hT r₀ hw, IsTree.dist_penroseTreeParent_add_one hT r₀ hw⟩
    ⟨hadj, hd⟩

/-- Adjacency in a tree `T` is completely determined by its `r₀`-rooted parent function. -/
theorem IsTree.adj_iff_penroseTreeParent {T : SimpleGraph V} (hT : T.IsTree) (r₀ u w : V) :
    T.Adj u w ↔
      (u ≠ r₀ ∧ w = penroseTreeParent T r₀ u) ∨ (w ≠ r₀ ∧ u = penroseTreeParent T r₀ w) := by
  refine ⟨fun hadj ↦ ?_, ?_⟩
  · rcases hT.dist_eq_dist_add_one_of_adj r₀ hadj with hdu | hdw
    · have hu : u ≠ r₀ := by rintro rfl; simp at hdu
      exact Or.inl ⟨hu, (IsTree.penroseTreeParent_unique hT hadj.symm hdu.symm).symm⟩
    · have hw : w ≠ r₀ := by rintro rfl; simp at hdw
      exact Or.inr ⟨hw, (IsTree.penroseTreeParent_unique hT hadj hdw.symm).symm⟩
  · rintro (⟨hu, rfl⟩ | ⟨hw, rfl⟩)
    · exact (IsTree.penroseTreeParent_adj hT r₀ hu).symm
    · exact IsTree.penroseTreeParent_adj hT r₀ hw

/-- The Penrose closure `R_{H, r₀}(T) ≤ H` of `T` inside `H` relative to root `r₀` and linear
order on `V`. -/
noncomputable def penroseClosure [LinearOrder V] (H : SimpleGraph V) (r₀ : V)
    (T : SimpleGraph V) : SimpleGraph V where
  Adj u w := H.Adj u w ∧
    (T.Adj u w ∨ T.dist r₀ u = T.dist r₀ w ∨
      (T.dist r₀ w = T.dist r₀ u + 1 ∧ penroseTreeParent T r₀ w < u) ∨
      (T.dist r₀ u = T.dist r₀ w + 1 ∧ penroseTreeParent T r₀ u < w))
  symm := ⟨by
    rintro u w ⟨hH, h | h | h | h⟩
    · exact ⟨hH.symm, Or.inl h.symm⟩
    · exact ⟨hH.symm, Or.inr (Or.inl h.symm)⟩
    · exact ⟨hH.symm, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨hH.symm, Or.inr (Or.inr (Or.inl h))⟩⟩
  loopless := ⟨fun _ ⟨hH, _⟩ ↦ hH.ne rfl⟩

theorem penroseClosure_adj [LinearOrder V] (H : SimpleGraph V) (r₀ : V) (T : SimpleGraph V)
    (u w : V) :
    (penroseClosure H r₀ T).Adj u w ↔
      H.Adj u w ∧ (T.Adj u w ∨ T.dist r₀ u = T.dist r₀ w ∨
        (T.dist r₀ w = T.dist r₀ u + 1 ∧ penroseTreeParent T r₀ w < u) ∨
        (T.dist r₀ u = T.dist r₀ w + 1 ∧ penroseTreeParent T r₀ u < w)) := by
  rfl

/-- The Penrose closure `penroseClosure H r₀ T` is always a spanning subgraph of `H`. -/
theorem penroseClosure_le [LinearOrder V] (H : SimpleGraph V) (r₀ : V) (T : SimpleGraph V) :
    penroseClosure H r₀ T ≤ H := fun _ _ h ↦ h.1

/-- Any spanning subgraph `T ≤ H` is contained in its Penrose closure `penroseClosure H r₀ T`. -/
theorem le_penroseClosure [LinearOrder V] {H T : SimpleGraph V} (hTH : T ≤ H) (r₀ : V) :
    T ≤ penroseClosure H r₀ T := fun _ _ hadj ↦ ⟨hTH hadj, Or.inl hadj⟩

/-- Predicate expressing that `T` is a Penrose-compatible spanning tree of `H` at root `r₀`. -/
def IsPenroseCompatible [Fintype V] [LinearOrder V] (H : SimpleGraph V) (r₀ : V)
    (T : SimpleGraph V) : Prop := T ∈ spanningTreeFinset H ∧ penroseClosure H r₀ T = T

theorem isPenroseCompatible_def [Fintype V] [LinearOrder V] (H : SimpleGraph V) (r₀ : V)
    (T : SimpleGraph V) :
    IsPenroseCompatible H r₀ T =
      (T ∈ spanningTreeFinset H ∧ penroseClosure H r₀ T = T) := by
  rfl

theorem isPenroseCompatible_iff [Fintype V] [LinearOrder V] {H : SimpleGraph V} {r₀ : V}
    {T : SimpleGraph V} :
    IsPenroseCompatible H r₀ T ↔ T ≤ H ∧ T.IsTree ∧ penroseClosure H r₀ T = T := by
  simp [isPenroseCompatible_def, and_assoc]

/-- The finite set `𝒯_Pen(H, r₀)` of Penrose-compatible spanning trees of `H` at root `r₀`. -/
noncomputable def penroseTrees [Fintype V] [LinearOrder V] (H : SimpleGraph V) (r₀ : V) :
    Finset (SimpleGraph V) :=
  @Finset.filter _ (fun T ↦ penroseClosure H r₀ T = T) (Classical.decPred _) (spanningTreeFinset H)

theorem penroseTrees_def [Fintype V] [LinearOrder V] (H : SimpleGraph V) (r₀ : V) :
    penroseTrees H r₀ = @Finset.filter _ (fun T ↦ penroseClosure H r₀ T = T)
      (Classical.decPred _) (spanningTreeFinset H) := by
  rfl

@[simp, grind =]
theorem mem_penroseTrees [Fintype V] [LinearOrder V] {H : SimpleGraph V} {r₀ : V}
    {T : SimpleGraph V} : T ∈ penroseTrees H r₀ ↔ IsPenroseCompatible H r₀ T := by
  simp [penroseTrees_def, isPenroseCompatible_def]

/-- Every Penrose-compatible spanning tree belongs to `spanningTreeFinset H`. -/
theorem penroseTrees_subset_spanningTreeFinset [Fintype V] [LinearOrder V] (H : SimpleGraph V)
    (r₀ : V) : penroseTrees H r₀ ⊆ spanningTreeFinset H := fun _ hT ↦ (mem_penroseTrees.mp hT).1

/-- The number of Penrose-compatible spanning trees is at most `(spanningTreeFinset H).card`. -/
theorem card_penroseTrees_le_card_spanningTreeFinset [Fintype V] [LinearOrder V] (H : SimpleGraph V)
    (r₀ : V) : (penroseTrees H r₀).card ≤ (spanningTreeFinset H).card :=
  Finset.card_le_card (penroseTrees_subset_spanningTreeFinset H r₀)

end TreeParentAndClosure

/-! ### 3. Penrose Map and Boolean Interval Partition -/

section PenroseMap
variable {V : Type*}

/-- The finite set `N_F^<(w)` of `F`-neighbors `u` of `w` with `F.dist r₀ u + 1 = F.dist r₀ w`. -/
noncomputable def penrosePredecessors [Fintype V] (F : SimpleGraph V) (r₀ w : V) : Finset V :=
  @Finset.filter _ (fun u : V ↦ F.Adj u w ∧ F.dist r₀ u + 1 = F.dist r₀ w)
    (Classical.decPred _) Finset.univ

theorem penrosePredecessors_def [Fintype V] (F : SimpleGraph V) (r₀ w : V) :
    penrosePredecessors F r₀ w =
      @Finset.filter _ (fun u : V ↦ F.Adj u w ∧ F.dist r₀ u + 1 = F.dist r₀ w)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_penrosePredecessors [Fintype V] {F : SimpleGraph V} {r₀ w u : V} :
    u ∈ penrosePredecessors F r₀ w ↔ F.Adj u w ∧ F.dist r₀ u + 1 = F.dist r₀ w := by
  simp [penrosePredecessors_def]

private lemma nonempty_penrosePredecessors [Fintype V] {F : SimpleGraph V} (hF : F.Connected)
    (r₀ : V) {w : V} (hw : w ≠ r₀) :
    (penrosePredecessors F r₀ w).Nonempty := by
  obtain ⟨p, hp_adj, hp_dist⟩ := exists_adj_dist_add_one hF r₀ hw
  exact ⟨p, mem_penrosePredecessors.mpr ⟨hp_adj, hp_dist⟩⟩

/-- The minimum-index `F`-predecessor `p_F(w) = min_< N_F^<(w)` relative to root `r₀`. -/
noncomputable def penroseParent [Fintype V] [LinearOrder V] (F : SimpleGraph V)
    (r₀ w : V) : V :=
  if h : (penrosePredecessors F r₀ w).Nonempty then
    (penrosePredecessors F r₀ w).min' h
  else r₀

theorem penroseParent_def [Fintype V] [LinearOrder V] (F : SimpleGraph V) (r₀ w : V) :
    penroseParent F r₀ w =
      if h : (penrosePredecessors F r₀ w).Nonempty then
        (penrosePredecessors F r₀ w).min' h
      else r₀ := by
  rfl

private lemma penroseParent_mem [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ : V) {w : V} (hw : w ≠ r₀) :
    penroseParent F r₀ w ∈ penrosePredecessors F r₀ w := by
  have hne := nonempty_penrosePredecessors hF r₀ hw
  simp only [penroseParent_def, hne, ↓reduceDIte]
  exact Finset.min'_mem _ hne

private lemma penroseParent_adj [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ : V) {w : V} (hw : w ≠ r₀) :
    F.Adj (penroseParent F r₀ w) w :=
  (mem_penrosePredecessors.mp (penroseParent_mem hF r₀ hw)).1

private lemma dist_penroseParent_add_one [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ : V) {w : V} (hw : w ≠ r₀) :
    F.dist r₀ (penroseParent F r₀ w) + 1 = F.dist r₀ w :=
  (mem_penrosePredecessors.mp (penroseParent_mem hF r₀ hw)).2

private lemma penroseParent_le [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) {r₀ u w : V} (hadj : F.Adj u w)
    (hd : F.dist r₀ u + 1 = F.dist r₀ w) :
    penroseParent F r₀ w ≤ u := by
  have hw : w ≠ r₀ := by rintro rfl; simp at hd
  have hne := nonempty_penrosePredecessors hF r₀ hw
  simp only [penroseParent_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (mem_penrosePredecessors.mpr ⟨hadj, hd⟩)

/-- The Penrose spanning tree `τ(F)` associated to a connected graph `F` at root `r₀`, having
edges `{w, penroseParent F r₀ w}` for `w ≠ r₀` when `F.Connected`, and `⊥` otherwise. -/
noncomputable def penroseTreeOfConnected [Fintype V] [LinearOrder V] (F : SimpleGraph V)
    (r₀ : V) : SimpleGraph V where
  Adj u w := F.Connected ∧
    ((u ≠ r₀ ∧ w = penroseParent F r₀ u) ∨ (w ≠ r₀ ∧ u = penroseParent F r₀ w))
  symm := ⟨by
    rintro u w ⟨hF, h | h⟩
    · exact ⟨hF, Or.inr h⟩
    · exact ⟨hF, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨hF, ⟨hu, hEq⟩ | ⟨hu, hEq⟩⟩
    · have hadj := penroseParent_adj hF r₀ hu
      rw [← hEq] at hadj
      exact F.loopless.irrefl u hadj
    · have hadj := penroseParent_adj hF r₀ hu
      rw [← hEq] at hadj
      exact F.loopless.irrefl u hadj⟩

theorem penroseTreeOfConnected_def [Fintype V] [LinearOrder V] (F : SimpleGraph V) (r₀ : V) :
    (penroseTreeOfConnected F r₀).Adj = fun u w ↦ F.Connected ∧
      ((u ≠ r₀ ∧ w = penroseParent F r₀ u) ∨ (w ≠ r₀ ∧ u = penroseParent F r₀ w)) := by
  rfl

theorem penroseTreeOfConnected_adj [Fintype V] [LinearOrder V] (F : SimpleGraph V)
    (r₀ u w : V) :
    (penroseTreeOfConnected F r₀).Adj u w ↔ F.Connected ∧
      ((u ≠ r₀ ∧ w = penroseParent F r₀ u) ∨ (w ≠ r₀ ∧ u = penroseParent F r₀ w)) := by
  rfl

/-- If `F` is disconnected, `penroseTreeOfConnected F r₀` reduces to `⊥`. -/
theorem penroseTreeOfConnected_of_not_connected [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : ¬ F.Connected) (r₀ : V) :
    penroseTreeOfConnected F r₀ = ⊥ := by
  ext u w
  simp [penroseTreeOfConnected_adj, hF]

/-- `penroseTreeOfConnected F r₀` is always a spanning subgraph of `F`. -/
theorem penroseTreeOfConnected_le [Fintype V] [LinearOrder V] (F : SimpleGraph V) (r₀ : V) :
    penroseTreeOfConnected F r₀ ≤ F := by
  rintro u w ⟨hF, ⟨hu, rfl⟩ | ⟨hw, rfl⟩⟩
  · exact (penroseParent_adj hF r₀ hu).symm
  · exact penroseParent_adj hF r₀ hw

private lemma penroseTreeOfConnected_walk_le [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ : V) :
    ∀ n : ℕ, ∀ w : V, F.dist r₀ w = n →
      ∃ p : (penroseTreeOfConnected F r₀).Walk r₀ w, p.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have hrw : r₀ = w := (hF.dist_eq_zero_iff).mp hw
    subst hrw
    exact ⟨Walk.nil, le_rfl⟩
  | succ k ih =>
    intro w hw
    have hne : w ≠ r₀ := by rintro rfl; simp at hw
    have hdp : F.dist r₀ (penroseParent F r₀ w) = k := by
      have h1 := dist_penroseParent_add_one hF r₀ hne
      omega
    obtain ⟨q, hqlen⟩ := ih (penroseParent F r₀ w) hdp
    have hadj : (penroseTreeOfConnected F r₀).Adj (penroseParent F r₀ w) w :=
      (penroseTreeOfConnected_adj F r₀ _ w).mpr ⟨hF, Or.inr ⟨hne, rfl⟩⟩
    refine ⟨q.concat hadj, ?_⟩
    rw [Walk.length_concat]
    omega

/-- When `F` is connected, `penroseTreeOfConnected F r₀` is connected. -/
theorem penroseTreeOfConnected_connected [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ : V) :
    (penroseTreeOfConnected F r₀).Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨r₀⟩ }
  obtain ⟨pu, -⟩ := penroseTreeOfConnected_walk_le hF r₀ (F.dist r₀ u) u rfl
  obtain ⟨pv, -⟩ := penroseTreeOfConnected_walk_le hF r₀ (F.dist r₀ v) v rfl
  exact (pu.reachable.symm).trans pv.reachable

/-- Rooted distances in `penroseTreeOfConnected F r₀` coincide with those in `F`. -/
theorem penroseTreeOfConnected_dist_eq [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ w : V) :
    (penroseTreeOfConnected F r₀).dist r₀ w = F.dist r₀ w := by
  obtain ⟨p, hp⟩ := penroseTreeOfConnected_walk_le hF r₀ (F.dist r₀ w) w rfl
  exact le_antisymm ((dist_le p).trans hp)
    (((penroseTreeOfConnected_connected hF r₀) r₀ w).dist_anti (penroseTreeOfConnected_le F r₀))

/-- When `F` is connected, `penroseTreeOfConnected F r₀` is a tree. -/
theorem penroseTreeOfConnected_isTree [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ : V) :
    (penroseTreeOfConnected F r₀).IsTree := by
  classical
  have hTconn := penroseTreeOfConnected_connected hF r₀
  have hsub : (penroseTreeOfConnected F r₀).edgeFinset ⊆
      (Finset.univ.erase r₀).image (fun w ↦ s(w, penroseParent F r₀ w)) := by
    intro e he
    cases e with
    | h u v =>
      have hadj := mem_edgeFinset.mp he
      rcases (penroseTreeOfConnected_adj F r₀ u v).mp hadj with ⟨_, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
      · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, Sym2.eq_swap⟩
  have hle_card : (penroseTreeOfConnected F r₀).edgeFinset.card + 1 ≤ Fintype.card V := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.univ.erase r₀)
      (f := fun w ↦ s(w, penroseParent F r₀ w))
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ] at h2
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r₀⟩
    omega
  have hge_card : Fintype.card V ≤ (penroseTreeOfConnected F r₀).edgeFinset.card + 1 := by
    have hc := hTconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet] at hc; exact hc
  refine isTree_iff_connected_and_card.mpr ⟨hTconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet]; omega

/-- Every connected spanning subgraph `F ≤ H` maps into `spanningTreeFinset H`. -/
theorem penroseTreeOfConnected_mem_spanningTreeFinset [Fintype V] [LinearOrder V]
    {H F : SimpleGraph V}
    (hFH : F ≤ H) (hF : F.Connected) (r₀ : V) :
    penroseTreeOfConnected F r₀ ∈ spanningTreeFinset H :=
  mem_spanningTreeFinset.mpr
    ⟨(penroseTreeOfConnected_le F r₀).trans hFH, penroseTreeOfConnected_isTree hF r₀⟩

/-- In `penroseTreeOfConnected F r₀`, the rooted tree parent of `w ≠ r₀` equals
`penroseParent F r₀ w`. -/
theorem penroseTreeParent_penroseTreeOfConnected [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : F.Connected) (r₀ : V) {w : V} (hw : w ≠ r₀) :
    penroseTreeParent (penroseTreeOfConnected F r₀) r₀ w = penroseParent F r₀ w := by
  have hT := penroseTreeOfConnected_isTree hF r₀
  refine IsTree.penroseTreeParent_unique hT
    ((penroseTreeOfConnected_adj F r₀ _ w).mpr ⟨hF, Or.inr ⟨hw, rfl⟩⟩) ?_
  rw [penroseTreeOfConnected_dist_eq hF, penroseTreeOfConnected_dist_eq hF]
  exact dist_penroseParent_add_one hF r₀ hw

private lemma penroseClosure_dist_le_add_one {V : Type*} [LinearOrder V] {H T : SimpleGraph V}
    (hT : T.IsTree) (r₀ : V) {a b : V} (hadj : (penroseClosure H r₀ T).Adj a b) :
    T.dist r₀ b ≤ T.dist r₀ a + 1 := by
  rcases (penroseClosure_adj H r₀ T a b).mp hadj with ⟨_, h | h | h | h⟩
  · rcases hT.dist_eq_dist_add_one_of_adj r₀ h with hda | hdb <;> omega
  all_goals omega

private lemma dist_le_walk_length_penroseClosure {V : Type*} [LinearOrder V] {H T F : SimpleGraph V}
    (hT : T.IsTree) (r₀ : V) (hFR : F ≤ penroseClosure H r₀ T) :
    ∀ {a b : V} (q : F.Walk a b), T.dist r₀ b ≤ T.dist r₀ a + q.length := by
  intro a b q
  induction q with
  | nil => exact Nat.le_add_right _ _
  | @cons u v w hadj q' ih =>
    have hstep := penroseClosure_dist_le_add_one hT r₀ (hFR hadj)
    rw [Walk.length_cons]; omega

/-- **Boolean interval partition**: for any connected spanning subgraph `F ≤ H` and spanning tree
`T ∈ spanningTreeFinset H`,
`penroseTreeOfConnected F r₀ = T ↔ T ≤ F ∧ F ≤ penroseClosure H r₀ T`. -/
theorem penroseTreeOfConnected_eq_iff [Fintype V] [LinearOrder V] {H F T : SimpleGraph V}
    {r₀ : V} (hFH : F ≤ H) (hF : F.Connected) (hT : T ∈ spanningTreeFinset H) :
    penroseTreeOfConnected F r₀ = T ↔ T ≤ F ∧ F ≤ penroseClosure H r₀ T := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hTF, hFR⟩ ↦ ?_⟩
  · refine ⟨hEq ▸ penroseTreeOfConnected_le F r₀, fun u w hadj ↦ ?_⟩
    have hdu : T.dist r₀ u = F.dist r₀ u := by rw [← hEq, penroseTreeOfConnected_dist_eq hF]
    have hdw : T.dist r₀ w = F.dist r₀ w := by rw [← hEq, penroseTreeOfConnected_dist_eq hF]
    refine (penroseClosure_adj H r₀ T u w).mpr ⟨hFH hadj, ?_⟩
    rcases hadj.diff_dist_adj (u := r₀) with heq | hinc | hdec
    · exact Or.inr (Or.inl (by omega))
    · have hw : w ≠ r₀ := by rintro rfl; simp at hinc
      have hpar : penroseTreeParent T r₀ w = penroseParent F r₀ w := by
        rw [← hEq, penroseTreeParent_penroseTreeOfConnected hF r₀ hw]
      by_cases hpu : u = penroseParent F r₀ w
      · have hTadj : (penroseTreeOfConnected F r₀).Adj u w :=
          (penroseTreeOfConnected_adj F r₀ u w).mpr ⟨hF, Or.inr ⟨hw, hpu⟩⟩
        exact Or.inl (hEq ▸ hTadj)
      · have hle : penroseParent F r₀ w ≤ u := penroseParent_le hF hadj hinc.symm
        exact Or.inr (Or.inr (Or.inl ⟨by omega, hpar ▸ lt_of_le_of_ne hle (Ne.symm hpu)⟩))
    · have hu0 : F.dist r₀ u ≠ 0 := by
        intro h0
        have hru : r₀ = u := (hF.dist_eq_zero_iff).mp h0
        subst hru
        have hpos := hF.pos_dist_of_ne hadj.ne
        omega
      have hu : u ≠ r₀ := by rintro rfl; simp at hu0
      have hdec' : F.dist r₀ w + 1 = F.dist r₀ u := by omega
      have hpar : penroseTreeParent T r₀ u = penroseParent F r₀ u := by
        rw [← hEq, penroseTreeParent_penroseTreeOfConnected hF r₀ hu]
      by_cases hpw : w = penroseParent F r₀ u
      · have hTadj : (penroseTreeOfConnected F r₀).Adj u w :=
          (penroseTreeOfConnected_adj F r₀ u w).mpr ⟨hF, Or.inl ⟨hu, hpw⟩⟩
        exact Or.inl (hEq ▸ hTadj)
      · have hle : penroseParent F r₀ u ≤ w := penroseParent_le hF hadj.symm hdec'
        exact Or.inr (Or.inr (Or.inr ⟨by omega, hpar ▸ lt_of_le_of_ne hle (Ne.symm hpw)⟩))
  · obtain ⟨_, hTtree⟩ := mem_spanningTreeFinset.mp hT
    have hdist : ∀ x : V, F.dist r₀ x = T.dist r₀ x := fun x ↦ by
      have h1 : F.dist r₀ x ≤ T.dist r₀ x := (hTtree.connected r₀ x).dist_anti hTF
      obtain ⟨q, hq⟩ := hF.exists_walk_length_eq_dist r₀ x
      have h2 := dist_le_walk_length_penroseClosure hTtree r₀ hFR q
      rw [dist_self, zero_add, hq] at h2
      exact le_antisymm h1 h2
    have hpar : ∀ w : V, w ≠ r₀ → penroseParent F r₀ w = penroseTreeParent T r₀ w := fun w hw ↦ by
      have hle1 : penroseParent F r₀ w ≤ penroseTreeParent T r₀ w := by
        refine penroseParent_le hF (hTF (IsTree.penroseTreeParent_adj hTtree r₀ hw)) ?_
        rw [hdist, hdist]
        exact IsTree.dist_penroseTreeParent_add_one hTtree r₀ hw
      have hle2 : penroseTreeParent T r₀ w ≤ penroseParent F r₀ w := by
        let u := penroseParent F r₀ w
        have hduT : T.dist r₀ u + 1 = T.dist r₀ w := by
          rw [← hdist u, ← hdist w]
          exact dist_penroseParent_add_one hF r₀ hw
        rcases (penroseClosure_adj H r₀ T u w).mp (hFR (penroseParent_adj hF r₀ hw)) with
          ⟨_, h1 | h2 | h3 | h4⟩
        · exact le_of_eq (IsTree.penroseTreeParent_unique hTtree h1 hduT)
        · omega
        · exact le_of_lt h3.2
        · omega
      exact le_antisymm hle1 hle2
    ext u w
    rw [penroseTreeOfConnected_adj, IsTree.adj_iff_penroseTreeParent hTtree r₀ u w]
    simp only [hF, true_and]
    exact ⟨by rintro (⟨hu, rfl⟩ | ⟨hw, rfl⟩) <;> [exact Or.inl ⟨hu, hpar u hu⟩;
        exact Or.inr ⟨hw, hpar w hw⟩],
      by rintro (⟨hu, rfl⟩ | ⟨hw, rfl⟩) <;> [exact Or.inl ⟨hu, (hpar u hu).symm⟩;
        exact Or.inr ⟨hw, (hpar w hw).symm⟩]⟩

end PenroseMap

/-! ### 4. Penrose's Tree-Graph Identity, Ursell Bounds, and Benchmarks -/

section UrsellPenroseBounds
variable {V : Type*}

/-- **Penrose's tree-graph identity (`ursellSum`)**: for any finite simple graph `H` on a nonempty
linearly ordered vertex set with root `r₀`,
`ursellSum H = (-1 : ℤ) ^ (Fintype.card V - 1) * (penroseTrees H r₀).card`. -/
theorem ursellSum_eq_neg_one_pow_mul_card_penroseTrees [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (r₀ : V) :
    ursellSum H = (-1 : ℤ) ^ (Fintype.card V - 1) * (penroseTrees H r₀).card := by
  classical
  have hmaps : ∀ F ∈ connectedSpanningSubgraphs H,
      penroseTreeOfConnected F r₀ ∈ spanningTreeFinset H := fun F hF ↦
    penroseTreeOfConnected_mem_spanningTreeFinset (mem_connectedSpanningSubgraphs.mp hF).1
      (mem_connectedSpanningSubgraphs.mp hF).2 r₀
  have hsplit : ursellSum H =
      ∑ T ∈ spanningTreeFinset H,
        ∑ F ∈ connectedSpanningSubgraphs H with penroseTreeOfConnected F r₀ = T,
          (-1 : ℤ) ^ F.edgeSet.ncard := by
    rw [ursellSum_def]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hfiber : ∀ T ∈ spanningTreeFinset H,
      (∑ F ∈ connectedSpanningSubgraphs H with penroseTreeOfConnected F r₀ = T,
        (-1 : ℤ) ^ F.edgeSet.ncard) =
        if penroseClosure H r₀ T = T then (-1 : ℤ) ^ (Fintype.card V - 1) else 0 := by
    intro T hT
    obtain ⟨hTH, hTtree⟩ := mem_spanningTreeFinset.mp hT
    let R := penroseClosure H r₀ T
    let Δ := R.edgeFinset \ T.edgeFinset
    have hTR : T ≤ R := le_penroseClosure hTH r₀
    have hTcard : T.edgeSet.ncard = Fintype.card V - 1 := by
      have hc := hTtree.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card] at hc
      omega
    have hsum_bij :
        (∑ F ∈ connectedSpanningSubgraphs H with penroseTreeOfConnected F r₀ = T,
          (-1 : ℤ) ^ F.edgeSet.ncard) =
          ∑ A ∈ Δ.powerset, (-1 : ℤ) ^ (T.edgeSet.ncard + A.card) := by
      refine Finset.sum_nbij' (fun F ↦ F.edgeFinset \ T.edgeFinset)
        (fun A ↦ T ⊔ fromEdgeSet (A : Set (Sym2 V))) ?_ ?_ ?_ ?_ ?_
      · intro F hF
        simp only [Finset.mem_filter, mem_connectedSpanningSubgraphs] at hF
        have hFR : F ≤ R := ((penroseTreeOfConnected_eq_iff hF.1.1 hF.1.2 hT).mp hF.2).2
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (edgeFinset_mono hFR) Finset.Subset.rfl
      · intro A hA
        rw [Finset.mem_powerset] at hA
        have hAR : fromEdgeSet (A : Set (Sym2 V)) ≤ R := by
          rw [fromEdgeSet_le]
          intro e he
          exact mem_edgeFinset.mp (Finset.sdiff_subset (hA he.1))
        have hFA_le_R : T ⊔ fromEdgeSet (A : Set (Sym2 V)) ≤ R := sup_le hTR hAR
        have hFA_le_H : T ⊔ fromEdgeSet (A : Set (Sym2 V)) ≤ H :=
          hFA_le_R.trans (penroseClosure_le H r₀ T)
        have hFA_conn : (T ⊔ fromEdgeSet (A : Set (Sym2 V))).Connected :=
          hTtree.connected.mono le_sup_left
        have htau :
            penroseTreeOfConnected (T ⊔ fromEdgeSet (A : Set (Sym2 V))) r₀ = T :=
          (penroseTreeOfConnected_eq_iff hFA_le_H hFA_conn hT).mpr ⟨le_sup_left, hFA_le_R⟩
        simp only [Finset.mem_filter, mem_connectedSpanningSubgraphs]
        exact ⟨⟨hFA_le_H, hFA_conn⟩, htau⟩
      · intro F hF
        simp only [Finset.mem_filter, mem_connectedSpanningSubgraphs] at hF
        have hTF : T ≤ F := ((penroseTreeOfConnected_eq_iff hF.1.1 hF.1.2 hT).mp hF.2).1
        apply edgeSet_inj.mp
        ext e
        simp only [edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
          Finset.mem_coe, Finset.mem_sdiff, mem_edgeFinset]
        refine ⟨fun h ↦ ?_, fun heF ↦ ?_⟩
        · rcases h with heT | ⟨⟨heF, _⟩, _⟩
          · exact edgeSet_mono hTF heT
          · exact heF
        · by_cases heT : e ∈ T.edgeSet
          · exact Or.inl heT
          · exact Or.inr ⟨⟨heF, heT⟩, F.not_isDiag_of_mem_edgeSet heF⟩
      · intro A hA
        rw [Finset.mem_powerset] at hA
        ext e
        simp only [Finset.mem_sdiff, mem_edgeFinset, edgeSet_sup, Set.mem_union,
          edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
        refine ⟨?_, fun heA ↦ ?_⟩
        · rintro ⟨heT | ⟨heA, _⟩, hnotT⟩
          · exact (hnotT heT).elim
          · exact heA
        · have heΔ := Finset.mem_sdiff.mp (hA heA)
          exact ⟨Or.inr ⟨heA, R.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp heΔ.1)⟩,
            fun heT ↦ heΔ.2 (mem_edgeFinset.mpr heT)⟩
      · intro F hF
        simp only [Finset.mem_filter, mem_connectedSpanningSubgraphs] at hF
        have hTF : T ≤ F := ((penroseTreeOfConnected_eq_iff hF.1.1 hF.1.2 hT).mp hF.2).1
        have hcard : F.edgeFinset.card = T.edgeFinset.card + (F.edgeFinset \ T.edgeFinset).card :=
          (Finset.card_sdiff_add_card_inter F.edgeFinset T.edgeFinset).symm.trans (by
            rw [Finset.inter_eq_right.mpr (edgeFinset_mono hTF), add_comm])
        rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset] at hcard
        rw [hcard]
    rw [hsum_bij]
    simp_rw [pow_add, ← Finset.mul_sum, hTcard, Finset.sum_powerset_neg_one_pow_card]
    have hΔ_empty : Δ = ∅ ↔ R = T := by
      simp only [Δ, Finset.sdiff_eq_empty_iff_subset, edgeFinset_subset_edgeFinset]
      exact ⟨fun h ↦ le_antisymm h hTR, fun h ↦ h.le⟩
    split_ifs with h1 h2 h2
    · ring
    · exact (h2 (hΔ_empty.mp h1)).elim
    · exact (h1 (hΔ_empty.mpr h2)).elim
    · ring
  rw [hsplit, Finset.sum_congr rfl hfiber, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, penroseTrees_def, mul_comm]

/-- **Penrose's tree-graph identity (`ursell`)**: for any finite simple graph `H` on a nonempty
linearly ordered vertex set with root `r₀`,
`ursell H = (-1) ^ (|V| - 1) / |V|! * (penroseTrees H r₀).card`. -/
theorem ursell_eq_neg_one_pow_div_factorial_mul_card_penroseTrees [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (r₀ : V) :
    ursell H = ((-1 : ℝ) ^ (Fintype.card V - 1) / ((Fintype.card V).factorial : ℝ)) *
      ((penroseTrees H r₀).card : ℝ) := by
  rw [ursell_def, ursellSum_eq_neg_one_pow_mul_card_penroseTrees H r₀]
  push_cast
  ring

/-- **Tree-count bound (`ursellSum`, order-free)**: for every finite simple graph `H` on `V`
(with no `LinearOrder V` assumption), `|ursellSum H| ≤ (spanningTreeFinset H).card`. -/
theorem natAbs_ursellSum_le_card_spanningTreeFinset [Fintype V] (H : SimpleGraph V) :
    (ursellSum H).natAbs ≤ (spanningTreeFinset H).card := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨r₀⟩⟩
  · simp [ursellSum_of_isEmpty]
  · let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    rw [ursellSum_eq_neg_one_pow_mul_card_penroseTrees H r₀, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast]
    exact card_penroseTrees_le_card_spanningTreeFinset H r₀

/-- **Tree-count bound (`ursell`, order-free)**: for every finite simple graph `H` on `V`,
`|ursell H| ≤ (spanningTreeFinset H).card / |V|!`. -/
theorem abs_ursell_le_card_spanningTreeFinset_div_factorial [Fintype V] (H : SimpleGraph V) :
    |ursell H| ≤ ((spanningTreeFinset H).card : ℝ) / ((Fintype.card V).factorial : ℝ) := by
  have hpos : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (Fintype.card V))
  rw [ursell_def, abs_div, abs_of_pos hpos]
  gcongr
  have hcast : |(ursellSum H : ℝ)| = ((ursellSum H).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast]
  exact Nat.cast_le.mpr (natAbs_ursellSum_le_card_spanningTreeFinset H)

/-- **Alternating-sign property (`ursellSum`, order-free)**: for every finite simple graph `H` on
a nonempty vertex set, `0 ≤ (-1) ^ (|V| - 1) * ursellSum H`. -/
theorem neg_one_pow_mul_ursellSum_nonneg [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    0 ≤ (-1 : ℤ) ^ (Fintype.card V - 1) * ursellSum H := by
  let r₀ : V := Classical.arbitrary V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [ursellSum_eq_neg_one_pow_mul_card_penroseTrees H r₀, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  have hsq : ((-1 : ℤ) ^ 2) ^ (Fintype.card V - 1) = 1 := by norm_num
  rw [hsq, one_mul]
  exact Int.natCast_nonneg _

/-- **Alternating-sign property (`ursell`, order-free)**: for every finite simple graph `H` on a
nonempty vertex set, `0 ≤ (-1) ^ (|V| - 1) * ursell H`. -/
theorem neg_one_pow_mul_ursell_nonneg [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    0 ≤ (-1 : ℝ) ^ (Fintype.card V - 1) * ursell H := by
  rw [ursell_def, ← mul_div_assoc]
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have h := neg_one_pow_mul_ursellSum_nonneg H
  exact_mod_cast h

/-- On any finite tree `H`, `ursellSum H = (-1) ^ (|V| - 1)`. -/
theorem ursellSum_of_isTree [Fintype V] {H : SimpleGraph V} (hH : H.IsTree) :
    ursellSum H = (-1 : ℤ) ^ (Fintype.card V - 1) := by
  let r₀ : V := hH.connected.nonempty.some
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hpen : penroseTrees H r₀ = {H} := by
    ext T
    simp only [mem_penroseTrees, isPenroseCompatible_def, spanningTreeFinset_self_of_isTree hH,
      Finset.mem_singleton]
    refine ⟨fun ⟨hEq, _⟩ ↦ hEq, fun hEq ↦ ?_⟩
    rw [hEq]
    exact ⟨rfl, le_antisymm (penroseClosure_le H r₀ H) (le_penroseClosure le_rfl r₀)⟩
  rw [ursellSum_eq_neg_one_pow_mul_card_penroseTrees H r₀, hpen, Finset.card_singleton,
    Nat.cast_one, mul_one]

/-- On any finite tree `H`, `ursell H = (-1) ^ (|V| - 1) / |V|!`. -/
theorem ursell_of_isTree [Fintype V] {H : SimpleGraph V} (hH : H.IsTree) :
    ursell H = (-1 : ℝ) ^ (Fintype.card V - 1) / ((Fintype.card V).factorial : ℝ) := by
  rw [ursell_def, ursellSum_of_isTree hH]
  push_cast
  rfl

private lemma pathGraph_dist_zero {n : ℕ} (k : Fin (n + 1)) :
    (pathGraph (n + 1)).dist 0 k = k.val := by
  have hle : (pathGraph (n + 1)).dist 0 k ≤ k.val := by
    cases k with
    | mk m hm =>
      induction m with
      | zero => simp
      | succ m' ih =>
        have hm' : m' < n + 1 := Nat.lt_of_succ_lt hm
        have hadj : (pathGraph (n + 1)).Adj ⟨m', hm'⟩ ⟨m' + 1, hm⟩ := by
          rw [pathGraph_adj]
          exact Or.inl rfl
        have htri := (connected_pathGraph_add_one n).dist_triangle
          (u := (0 : Fin (n + 1))) (v := ⟨m', hm'⟩) (w := ⟨m' + 1, hm⟩)
        have h1 : (pathGraph (n + 1)).dist ⟨m', hm'⟩ ⟨m' + 1, hm⟩ = 1 :=
          dist_eq_one_iff_adj.mpr hadj
        have hih := ih hm'
        dsimp only at hih ⊢
        omega
  have hge_walk : ∀ {a b : Fin (n + 1)} (q : (pathGraph (n + 1)).Walk a b),
      b.val ≤ a.val + q.length := by
    intro a b q
    induction q with
    | nil => exact Nat.le_add_right _ _
    | @cons u v _ hadj q' ih =>
      rw [pathGraph_adj] at hadj
      rw [Walk.length_cons]
      omega
  obtain ⟨q, hq⟩ := (connected_pathGraph_add_one n).exists_walk_length_eq_dist 0 k
  have hge := hge_walk q
  simp only [Fin.val_zero, zero_add, hq] at hge
  exact le_antisymm hle hge

private def liftPermZero {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (π i).succ)
  invFun := Fin.cases 0 (fun i ↦ (π.symm i).succ)
  left_inv x := by refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp
  right_inv x := by refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp

private def pathGraphMapIso {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) :
    pathGraph (n + 1) ≃g (pathGraph (n + 1)).map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp only [map_adj, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun ⟨_, _, hxy, hx, hy⟩ ↦ hx ▸ hy ▸ hxy, fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩

private lemma mem_penroseTrees_top_fin_succ_iff {n : ℕ} {T : SimpleGraph (Fin (n + 1))} :
    T ∈ penroseTrees (⊤ : SimpleGraph (Fin (n + 1))) 0 ↔
      T.IsTree ∧ Function.Injective (T.dist 0) := by
  simp only [mem_penroseTrees, isPenroseCompatible_def, mem_spanningTreeFinset, le_top, true_and]
  refine ⟨fun ⟨hT, hcl⟩ ↦ ⟨hT, fun u w hdist ↦ ?_⟩, fun ⟨hT, hinj⟩ ↦ ⟨hT, ?_⟩⟩
  · by_contra hne
    have hcl_adj : (penroseClosure (⊤ : SimpleGraph (Fin (n + 1))) 0 T).Adj u w :=
      (penroseClosure_adj (⊤ : SimpleGraph (Fin (n + 1))) 0 T u w).mpr
        ⟨hne, Or.inr (Or.inl hdist)⟩
    rw [hcl] at hcl_adj
    exact hT.dist_ne_of_adj 0 hcl_adj hdist
  · refine le_antisymm (fun u w hadj ↦ ?_) (le_penroseClosure le_top 0)
    rcases (penroseClosure_adj (⊤ : SimpleGraph (Fin (n + 1))) 0 T u w).mp hadj with
      ⟨huw, h1 | h2 | h3 | h4⟩
    · exact h1
    · exact (huw (hinj h2)).elim
    · have hw0 : w ≠ 0 := by rintro rfl; simp at h3
      have hpeq : penroseTreeParent T 0 w = u :=
        hinj (by linarith [IsTree.dist_penroseTreeParent_add_one hT 0 hw0, h3.1])
      exact (ne_of_lt h3.2 hpeq).elim
    · have hu0 : u ≠ 0 := by rintro rfl; simp at h4
      have hpeq : penroseTreeParent T 0 u = w :=
        hinj (by linarith [IsTree.dist_penroseTreeParent_add_one hT 0 hu0, h4.1])
      exact (ne_of_lt h4.2 hpeq).elim

private lemma tree_dist_lt_card {n : ℕ} {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (x : Fin (n + 1)) :
    T.dist 0 x < n + 1 := by
  obtain ⟨p, hp, hlen⟩ := (hT.connected 0 x).exists_path_of_dist
  have hsub : p.support.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hcard : p.support.length ≤ Fintype.card (Fin (n + 1)) := by
    rw [← List.toFinset_card_of_nodup hp.support_nodup]
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  rw [Walk.length_support, Fintype.card_fin] at hcard
  omega

/-- On the complete graph `K_{n+1}` on `Fin (n + 1)` rooted at `0`, there are exactly `n!`
Penrose-compatible spanning trees. -/
theorem card_penroseTrees_top_fin_succ (n : ℕ) :
    (penroseTrees (⊤ : SimpleGraph (Fin (n + 1))) 0).card = n.factorial := by
  classical
  let f : Equiv.Perm (Fin n) → SimpleGraph (Fin (n + 1)) :=
    fun π ↦ (pathGraph (n + 1)).map (liftPermZero π).toEmbedding
  have hf_dist : ∀ (π : Equiv.Perm (Fin n)) (x : Fin (n + 1)),
      (f π).dist 0 x = ((liftPermZero π).symm x).val := by
    intro π x
    have h0 : liftPermZero π 0 = 0 := rfl
    have heq : ((pathGraph (n + 1)).map (liftPermZero π).toEmbedding).dist
        (pathGraphMapIso (liftPermZero π) 0)
        (pathGraphMapIso (liftPermZero π) ((liftPermZero π).symm x)) =
        (pathGraph (n + 1)).dist 0 ((liftPermZero π).symm x) :=
      (pathGraphMapIso (liftPermZero π)).dist_eq 0 ((liftPermZero π).symm x)
    change (f π).dist (liftPermZero π 0) (liftPermZero π ((liftPermZero π).symm x)) = _ at heq
    rw [Equiv.apply_symm_apply, h0, pathGraph_dist_zero] at heq
    exact heq
  have hcard : (penroseTrees (⊤ : SimpleGraph (Fin (n + 1))) 0).card =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    refine Eq.symm (Finset.card_bij (fun π _ ↦ f π) ?_ ?_ ?_)
    · intro π _
      refine mem_penroseTrees_top_fin_succ_iff.mpr ⟨?_, ?_⟩
      · exact (pathGraphMapIso (liftPermZero π)).isTree_iff.mp (isTree_pathGraph_add_one n)
      · intro x y hxy
        rw [hf_dist, hf_dist, Fin.val_eq_val] at hxy
        exact (liftPermZero π).symm.injective hxy
    · intro π₁ _ π₂ _ hEq
      have hsym : ∀ x : Fin (n + 1), (liftPermZero π₁).symm x = (liftPermZero π₂).symm x :=
        fun x ↦ Fin.ext (by rw [← hf_dist π₁ x, ← hf_dist π₂ x, hEq])
      have hperm : liftPermZero π₁ = liftPermZero π₂ := Equiv.ext fun x ↦ by
        apply (liftPermZero π₁).symm.injective
        rw [Equiv.symm_apply_apply, hsym, Equiv.symm_apply_apply]
      refine Equiv.ext fun i ↦ Fin.succ_injective _ ?_
      exact congrArg (fun e : Equiv.Perm (Fin (n + 1)) ↦ e i.succ) hperm
    · intro T hT
      obtain ⟨hTtree, hinj⟩ := mem_penroseTrees_top_fin_succ_iff.mp hT
      let dFun : Fin (n + 1) → Fin (n + 1) := fun x ↦ ⟨T.dist 0 x, tree_dist_lt_card hTtree x⟩
      have hd_inj : Function.Injective dFun := fun _ _ hxy ↦ hinj (congrArg Fin.val hxy)
      let dEquiv : Equiv.Perm (Fin (n + 1)) :=
        Equiv.ofBijective dFun ((Fintype.bijective_iff_injective_and_card dFun).mpr ⟨hd_inj, rfl⟩)
      let e : Equiv.Perm (Fin (n + 1)) := dEquiv.symm
      have he0 : e 0 = 0 := dEquiv.symm_apply_eq.mpr (Fin.ext (by simp [dEquiv, dFun]))
      have hed : ∀ k : Fin (n + 1), T.dist 0 (e k) = k.val := fun k ↦
        congrArg Fin.val (Equiv.apply_symm_apply dEquiv k)
      have he_adj : ∀ k : Fin n, T.Adj (e k.castSucc) (e k.succ) := fun k ↦ by
        have hne : e k.succ ≠ 0 := fun hc ↦
          Fin.succ_ne_zero k (e.injective (hc.trans he0.symm))
        have hpar : penroseTreeParent T 0 (e k.succ) = e k.castSucc := by
          apply hinj
          have h1 := IsTree.dist_penroseTreeParent_add_one hTtree 0 hne
          rw [hed k.succ, Fin.val_succ] at h1
          rw [hed k.castSucc, Fin.val_castSucc]
          omega
        exact hpar ▸ IsTree.penroseTreeParent_adj hTtree 0 hne
      have hmap_le : (pathGraph (n + 1)).map e.toEmbedding ≤ T := by
        intro u v huv
        simp only [map_adj, Equiv.toEmbedding_apply] at huv
        obtain ⟨a, b, hab, rfl, rfl⟩ := huv
        rw [pathGraph_adj] at hab
        rcases hab with h | h
        · have ha : a.val < n := by omega
          exact (Fin.ext rfl : (⟨a.val, ha⟩ : Fin n).castSucc = a) ▸
            (Fin.ext (by simp [h]) : (⟨a.val, ha⟩ : Fin n).succ = b) ▸ he_adj ⟨a.val, ha⟩
        · have hb : b.val < n := by omega
          exact (Fin.ext rfl : (⟨b.val, hb⟩ : Fin n).castSucc = b) ▸
            (Fin.ext (by simp [h]) : (⟨b.val, hb⟩ : Fin n).succ = a) ▸ (he_adj ⟨b.val, hb⟩).symm
      have hT_eq : (pathGraph (n + 1)).map e.toEmbedding = T := by
        have hmem : (pathGraph (n + 1)).map e.toEmbedding ∈ spanningTreeFinset T :=
          mem_spanningTreeFinset.mpr
          ⟨hmap_le, (pathGraphMapIso e).isTree_iff.mp (isTree_pathGraph_add_one n)⟩
        rw [spanningTreeFinset_self_of_isTree hTtree, Finset.mem_singleton] at hmem; exact hmem
      have hne_succ : ∀ i : Fin n, e i.succ ≠ 0 := fun i hc ↦
        Fin.succ_ne_zero i (e.injective (hc.trans he0.symm))
      have hne_symm_succ : ∀ j : Fin n, e.symm j.succ ≠ 0 := fun j hc ↦ by
        have h1 := congrArg e hc; rw [Equiv.apply_symm_apply, he0] at h1
        exact Fin.succ_ne_zero j h1
      let π : Equiv.Perm (Fin n) :=
        { toFun := fun i ↦ (e i.succ).pred (hne_succ i)
          invFun := fun j ↦ (e.symm j.succ).pred (hne_symm_succ j)
          left_inv := fun i ↦ Fin.succ_injective _ (by simp)
          right_inv := fun j ↦ Fin.succ_injective _ (by simp) }
      have hlift : liftPermZero π = e := Equiv.ext fun x ↦
        Fin.cases he0.symm (fun i ↦ by simp [liftPermZero, π]) x
      refine ⟨π, Finset.mem_univ π, ?_⟩; simpa [f, hlift] using hT_eq
  rw [hcard, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- On the complete graph on any finite nonempty vertex type `V`,
`ursellSum (⊤ : SimpleGraph V) = (-1) ^ (|V| - 1) * (|V| - 1)!`. -/
theorem ursellSum_top [Fintype V] [Nonempty V] :
    ursellSum (⊤ : SimpleGraph V) =
      (-1 : ℤ) ^ (Fintype.card V - 1) * ((Fintype.card V - 1).factorial : ℤ) := by
  let n := Fintype.card V - 1
  have hcard : Fintype.card V = n + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (n + 1))) :=
    { toEquiv := Fintype.equivFinOfCardEq hcard, map_rel_iff' := by simp }
  rw [Iso.ursellSum_eq φ,
    ursellSum_eq_neg_one_pow_mul_card_penroseTrees (⊤ : SimpleGraph (Fin (n + 1))) 0,
    card_penroseTrees_top_fin_succ, Fintype.card_fin, Nat.add_sub_cancel]

/-- On the complete graph on any finite nonempty vertex type `V`,
`ursell (⊤ : SimpleGraph V) = (-1) ^ (|V| - 1) / |V|`. -/
theorem ursell_top [Fintype V] [Nonempty V] :
    ursell (⊤ : SimpleGraph V) =
      (-1 : ℝ) ^ (Fintype.card V - 1) / (Fintype.card V : ℝ) := by
  rw [ursell_def, ursellSum_top]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hfac_ne : (((Fintype.card V - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hfac : (Fintype.card V).factorial = Fintype.card V * (Fintype.card V - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ, Nat.sub_add_cancel hpos]
  push_cast; rw [hfac]; push_cast; field_simp [hne, hfac_ne]

end UrsellPenroseBounds

end PaperLib.SimpleGraph
