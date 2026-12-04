module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Directed Root Trees, Edge-Cut Bases, and Support Functionals in `sl n R`

Reusable combinatorial and Lie-theoretic theory of directed root trees, unit-step graphs,
edge-cut diagonal bases of `(TauCeti.diagonalCartan R n).comap (sl n R).incl`, principal tree
diagonals `D_S`, and support functionals `F_S`. All constructions on `sl n R` are unified over
arbitrary `[CommRing R]` (`IsUnit (Fintype.card n : R)` for `subsetCutDiag`/`edgeCutDiag`, and
`[NeZero (Fintype.card n : R)]` alone for automatic connectedness).

## Main declarations

* `SimpleGraph`: `IsSimpleDirected`, `directedEdgeGraph`, `IsDirectedTree`, `sourceSide`,
  `targetSide`, `edgeCutSign`, `sourceSideCount`, `treePathWeight`, `walkSignedWeight`,
  `unitStepGraph`, `exists_int_interval_of_connected_unitStepGraph`.
* `LieAlgebra.SpecialLinear`: `subsetCutDiag`, `edgeCutDiag`, `edgeCutDiagBasis`,
  `principalTreeDiag`, `supportFunctional`, `restrictSupportFunctional`,
  `connected_directedEdgeGraph_of_ker_kirillovForm_eq_bot`,
  `connected_unitStepGraph_of_ker_kirillovForm_eq_bot`,
  `single_symm_not_mem_of_forall_treePathWeight_le`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Connectedness potentials, directed graphs, and directed trees -/

section DirectedTrees
variable {n : Type*} {S : Finset (n × n)}

/-- Functions agreeing on adjacent differences of a connected graph agree on all differences. -/
theorem sub_eq_sub_of_connected {M : Type*} [AddCommGroup M] {G : SimpleGraph n}
    (hG : G.Connected) {d₀ d₁ : n → M}
    (h : ∀ {u v : n}, G.Adj u v → d₀ u - d₀ v = d₁ u - d₁ v) (u v : n) :
    d₀ u - d₀ v = d₁ u - d₁ v := by
  obtain ⟨p⟩ := hG u v
  induction p with
  | nil => simp
  | @cons a b c hab _ ih => rw [← sub_add_sub_cancel (d₀ a) (d₀ b), h hab, ih, sub_add_sub_cancel]

/-- Functions agreeing on adjacent differences of a connected graph differ by a constant. -/
theorem exists_const_add_eq_of_connected {M : Type*} [AddCommGroup M] {G : SimpleGraph n}
    (hG : G.Connected) {d₀ d₁ : n → M}
    (h : ∀ {u v : n}, G.Adj u v → d₀ u - d₀ v = d₁ u - d₁ v) :
    ∃ c : M, ∀ i : n, d₀ i = d₁ i + c := by
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨d₀ v₀ - d₁ v₀, fun i ↦ ?_⟩
  rw [← sub_add_cancel (d₀ i) (d₀ v₀), sub_eq_sub_of_connected hG h i v₀]; abel

/-- `S : Finset (n × n)` is simple directed: no self-loops and no anti-parallel pairs. -/
def IsSimpleDirected (S : Finset (n × n)) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2) ∧ (∀ p ∈ S, p.swap ∉ S)

/-- Every edge of a simple directed set has distinct endpoints. -/
theorem IsSimpleDirected.fst_ne_snd (hS : IsSimpleDirected S) {p : n × n} (hp : p ∈ S) :
    p.1 ≠ p.2 := hS.1 p hp

/-- The reverse of any edge in a simple directed set does not belong to `S`. -/
theorem IsSimpleDirected.swap_not_mem (hS : IsSimpleDirected S) {p : n × n} (hp : p ∈ S) :
    p.swap ∉ S := hS.2 p hp

/-- Underlying undirected simple graph of a finite set of directed edges `S : Finset (n × n)`. -/
def directedEdgeGraph (S : Finset (n × n)) : SimpleGraph n where
  Adj u v := u ≠ v ∧ ((u, v) ∈ S ∨ (v, u) ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `directedEdgeGraph S`. -/
@[simp] theorem directedEdgeGraph_adj {u v : n} :
    (directedEdgeGraph S).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ S ∨ (v, u) ∈ S) := Iff.rfl

/-- For simple directed `S`, the undirected edge count of `directedEdgeGraph S` equals `S.card`. -/
theorem card_directedEdgeGraph_edgeFinset (hS : IsSimpleDirected S)
    [Fintype (directedEdgeGraph S).edgeSet] : (directedEdgeGraph S).edgeFinset.card = S.card := by
  symm
  refine Finset.card_bij (fun s _ ↦ s(s.1, s.2)) (fun s hs ↦ mem_edgeFinset.mpr
    ⟨hS.fst_ne_snd hs, Or.inl hs⟩) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) fun e he ↦ ?_
  · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd ((show s₁.swap = s₂ from Prod.ext h2 h1) ▸ hs₂) (hS.swap_not_mem hs₁)
  · rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      change (directedEdgeGraph S).Adj u v at he
      rcases he.2 with huv | hvu
      · exact ⟨(u, v), huv, rfl⟩
      · exact ⟨(v, u), hvu, Sym2.eq_swap⟩

/-- `S` is a directed tree if it is simple directed and `directedEdgeGraph S` is a tree. -/
def IsDirectedTree (S : Finset (n × n)) : Prop := IsSimpleDirected S ∧ (directedEdgeGraph S).IsTree

/-- The underlying undirected graph of a directed tree is connected. -/
theorem IsDirectedTree.connected (hS : IsDirectedTree S) : (directedEdgeGraph S).Connected :=
  hS.2.connected

/-- The underlying undirected graph of a directed tree is acyclic. -/
theorem IsDirectedTree.isAcyclic (hS : IsDirectedTree S) : (directedEdgeGraph S).IsAcyclic :=
  hS.2.isAcyclic

/-- Every directed edge `p ∈ S` of a directed tree has distinct endpoints. -/
theorem IsDirectedTree.fst_ne_snd (hS : IsDirectedTree S) {p : n × n} (hp : p ∈ S) : p.1 ≠ p.2 :=
  hS.1.fst_ne_snd hp

/-- Every directed edge `s ∈ S` of a directed tree gives an adjacency in `directedEdgeGraph S`. -/
theorem IsDirectedTree.adj_of_mem (hS : IsDirectedTree S) {s : n × n} (hs : s ∈ S) :
    (directedEdgeGraph S).Adj s.1 s.2 := ⟨hS.fst_ne_snd hs, Or.inl hs⟩

/-- Every directed tree on a finite vertex type `n` satisfies `S.card + 1 = Fintype.card n`. -/
theorem IsDirectedTree.card_add_one_eq_card [Fintype n] (hS : IsDirectedTree S) :
    S.card + 1 = Fintype.card n := by
  classical rw [← card_directedEdgeGraph_edgeFinset hS.1]; exact hS.2.card_edgeFinset

/-- `S` is a directed tree iff it is simple directed, connected, and `S.card + 1 = card n`. -/
theorem isDirectedTree_iff_connected_and_card_add_one [Fintype n] (S : Finset (n × n)) :
    IsDirectedTree S ↔
      IsSimpleDirected S ∧ (directedEdgeGraph S).Connected ∧ S.card + 1 = Fintype.card n := by
  classical
  refine ⟨fun hS ↦ ⟨hS.1, hS.connected, hS.card_add_one_eq_card⟩, fun ⟨hsimp, hconn, hcard⟩ ↦ ?_⟩
  refine ⟨hsimp, isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_directedEdgeGraph_edgeFinset hsimp, hcard]

end DirectedTrees

/-! ### Edge-cut partitions and signed path weights -/

section WalkWeights
variable {n : Type*} {S : Finset (n × n)}

/-- Orientation sign of `(u, v)` relative to `S`: `+1` forward, `-1` backward, `0` otherwise. -/
noncomputable def directedEdgeSign (S : Finset (n × n)) (u v : n) : ℤ := by
  classical exact (if (u, v) ∈ S then (1 : ℤ) else 0) - (if (v, u) ∈ S then 1 else 0)

/-- `directedEdgeSign` is antisymmetric. -/
theorem directedEdgeSign_swap (S : Finset (n × n)) (u v : n) :
    directedEdgeSign S v u = -directedEdgeSign S u v := by
  classical simp only [directedEdgeSign]; ring

/-- Signed count of forward minus backward edges traversed along a walk in `directedEdgeGraph S`. -/
noncomputable def walkSignedWeight (S : Finset (n × n)) :
    ∀ {u v : n}, (directedEdgeGraph S).Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => directedEdgeSign S u w + walkSignedWeight S p

/-- The signed weight of the empty walk is `0`. -/
@[simp] theorem walkSignedWeight_nil (S : Finset (n × n)) (u : n) :
    walkSignedWeight S (Walk.nil : (directedEdgeGraph S).Walk u u) = 0 := rfl

/-- The signed weight of a cons step adds `directedEdgeSign S u w`. -/
@[simp] theorem walkSignedWeight_cons (S : Finset (n × n)) {u w v : n}
    (h : (directedEdgeGraph S).Adj u w) (p : (directedEdgeGraph S).Walk w v) :
    walkSignedWeight S (Walk.cons h p) = directedEdgeSign S u w + walkSignedWeight S p := rfl

end WalkWeights

section EdgeCutAndPathWeight
variable {n : Type*} {S : Finset (n × n)}

private lemma not_reach_del (hS : IsDirectedTree S) {s : n × n} (hs : s ∈ S) :
    ¬ ((directedEdgeGraph S).deleteEdges {s(s.1, s.2)}).Reachable s.1 s.2 :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hS.isAcyclic (hS.adj_of_mem hs))

variable [Fintype n]

/-- Vertices reachable from `s.1` after deleting `s(s.1, s.2)` from `directedEdgeGraph S`. -/
noncomputable def sourceSide (S : Finset (n × n)) (s : n × n) : Finset n :=
  @Finset.filter n (fun k ↦ ((directedEdgeGraph S).deleteEdges {s(s.1, s.2)}).Reachable s.1 k)
    (Classical.decPred _) Finset.univ

/-- Vertices reachable from `s.2` after deleting `s(s.1, s.2)` from `directedEdgeGraph S`. -/
noncomputable def targetSide (S : Finset (n × n)) (s : n × n) : Finset n :=
  @Finset.filter n (fun k ↦ ((directedEdgeGraph S).deleteEdges {s(s.1, s.2)}).Reachable s.2 k)
    (Classical.decPred _) Finset.univ

/-- Membership in `sourceSide S s`. -/
@[simp] theorem mem_sourceSide {s : n × n} {k : n} :
    k ∈ sourceSide S s ↔ ((directedEdgeGraph S).deleteEdges {s(s.1, s.2)}).Reachable s.1 k := by
  simp [sourceSide]

/-- Membership in `targetSide S s`. -/
@[simp] theorem mem_targetSide {s : n × n} {k : n} :
    k ∈ targetSide S s ↔ ((directedEdgeGraph S).deleteEdges {s(s.1, s.2)}).Reachable s.2 k := by
  simp [targetSide]

/-- `s.1` always lies in `sourceSide S s`. -/
theorem fst_mem_sourceSide (S : Finset (n × n)) (s : n × n) : s.1 ∈ sourceSide S s :=
  mem_sourceSide.mpr Reachable.rfl

/-- `s.2` always lies in `targetSide S s`. -/
theorem snd_mem_targetSide (S : Finset (n × n)) (s : n × n) : s.2 ∈ targetSide S s :=
  mem_targetSide.mpr Reachable.rfl

/-- For an edge `s ∈ S` of a directed tree, `s.2 ∉ sourceSide S s`. -/
theorem IsDirectedTree.snd_not_mem_sourceSide (hS : IsDirectedTree S) {s : n × n} (hs : s ∈ S) :
    s.2 ∉ sourceSide S s := by rw [mem_sourceSide]; exact not_reach_del hS hs

/-- For an edge `s ∈ S` of a directed tree, `s.1 ∉ targetSide S s`. -/
theorem IsDirectedTree.fst_not_mem_targetSide (hS : IsDirectedTree S) {s : n × n} (hs : s ∈ S) :
    s.1 ∉ targetSide S s := by rw [mem_targetSide]; exact fun h ↦ not_reach_del hS hs h.symm

/-- For an edge `s ∈ S` of a directed tree, `sourceSide S s` and `targetSide S s` are disjoint. -/
theorem IsDirectedTree.disjoint_sourceSide_targetSide (hS : IsDirectedTree S) {s : n × n}
    (hs : s ∈ S) : Disjoint (sourceSide S s) (targetSide S s) :=
  Finset.disjoint_left.mpr fun _ hk1 hk2 ↦
    not_reach_del hS hs ((mem_sourceSide.mp hk1).trans (mem_targetSide.mp hk2).symm)

private lemma mem_cut_of_walk {s : n × n} {u v : n} (p : (directedEdgeGraph S).Walk u v)
    (hv : v ∈ sourceSide S s ∨ v ∈ targetSide S s) : u ∈ sourceSide S s ∨ u ∈ targetSide S s := by
  induction p with
  | nil => exact hv
  | @cons a b _ hab _ ih =>
    by_cases heq : s(a, b) = s(s.1, s.2)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (fst_mem_sourceSide S s)
      · exact Or.inr (snd_mem_targetSide S s)
    · have hadj' : ((directedEdgeGraph S).deleteEdges {s(s.1, s.2)}).Adj b a :=
        deleteEdges_adj.mpr ⟨hab.symm, by simpa [Sym2.eq_swap] using heq⟩
      exact (ih hv).imp (fun h ↦ mem_sourceSide.mpr ((mem_sourceSide.mp h).trans hadj'.reachable))
        (fun h ↦ mem_targetSide.mpr ((mem_targetSide.mp h).trans hadj'.reachable))

/-- In a directed tree, `targetSide S s` is the complement of `sourceSide S s` for `s ∈ S`. -/
theorem IsDirectedTree.targetSide_eq_compl_sourceSide [DecidableEq n] (hS : IsDirectedTree S)
    {s : n × n} (hs : s ∈ S) : targetSide S s = (sourceSide S s)ᶜ := by
  ext k; rw [Finset.mem_compl]
  refine ⟨fun hkt hk ↦ Finset.disjoint_left.mp (hS.disjoint_sourceSide_targetSide hs) hk hkt,
    fun hk ↦ ?_⟩
  obtain ⟨p⟩ := hS.connected k s.1
  exact (mem_cut_of_walk p (Or.inl (fst_mem_sourceSide S s))).resolve_left hk

/-- In a directed tree, `sourceSide S s` and `targetSide S s` cover `Finset.univ`. -/
theorem IsDirectedTree.sourceSide_union_targetSide [DecidableEq n] (hS : IsDirectedTree S)
    {s : n × n} (hs : s ∈ S) : sourceSide S s ∪ targetSide S s = Finset.univ := by
  rw [hS.targetSide_eq_compl_sourceSide hs]; ext; simp

/-- No other edge `t ∈ S` (`t ≠ s`) of a directed tree crosses the cut defined by `s`. -/
theorem IsDirectedTree.mem_sourceSide_iff_of_ne (hS : IsDirectedTree S) {s t : n × n} (hs : s ∈ S)
    (ht : t ∈ S) (hne : t ≠ s) : t.1 ∈ sourceSide S s ↔ t.2 ∈ sourceSide S s := by
  have hne_edge : s(t.1, t.2) ≠ s(s.1, s.2) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext h1 h2)
    · exact absurd ((show s.swap = t from Prod.ext h1.symm h2.symm) ▸ ht) (hS.1.swap_not_mem hs)
  have hadj : ((directedEdgeGraph S).deleteEdges {s(s.1, s.2)}).Adj t.1 t.2 :=
    deleteEdges_adj.mpr ⟨hS.adj_of_mem ht, hne_edge⟩
  rw [mem_sourceSide, mem_sourceSide]
  exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩

/-- Indicator difference `1_{sourceSide S s}(i) - 1_{sourceSide S s}(j) ∈ ℤ`. -/
noncomputable def edgeCutSign (S : Finset (n × n)) (s : n × n) (i j : n) : ℤ := by
  classical
  exact (if i ∈ sourceSide S s then (1 : ℤ) else 0) - (if j ∈ sourceSide S s then 1 else 0)

/-- Explicit `ite` expansion of `edgeCutSign`. -/
theorem edgeCutSign_def [DecidableEq n] (S : Finset (n × n)) (s : n × n) (i j : n) :
    edgeCutSign S s i j =
      (if i ∈ sourceSide S s then (1 : ℤ) else 0) - (if j ∈ sourceSide S s then 1 else 0) := by
  classical simp only [edgeCutSign]; congr 1 <;> split_ifs <;> rfl

/-- `edgeCutSign` vanishes on equal vertices. -/
@[simp] theorem edgeCutSign_self_left (S : Finset (n × n)) (s : n × n) (i : n) :
    edgeCutSign S s i i = 0 := by classical simp [edgeCutSign_def]

/-- `edgeCutSign` is antisymmetric in its vertex arguments. -/
theorem edgeCutSign_swap (S : Finset (n × n)) (s : n × n) (i j : n) :
    edgeCutSign S s j i = -edgeCutSign S s i j := by classical simp only [edgeCutSign_def]; ring

/-- On the cut edge `s ∈ S` itself, `edgeCutSign S s s.1 s.2 = 1`. -/
theorem IsDirectedTree.edgeCutSign_self (hS : IsDirectedTree S) {s : n × n} (hs : s ∈ S) :
    edgeCutSign S s s.1 s.2 = 1 := by classical simp [edgeCutSign_def, hS.snd_not_mem_sourceSide hs]

/-- On the reverse of `s ∈ S`, `edgeCutSign S s s.2 s.1 = -1`. -/
theorem IsDirectedTree.edgeCutSign_self_swap (hS : IsDirectedTree S) {s : n × n} (hs : s ∈ S) :
    edgeCutSign S s s.2 s.1 = -1 := by rw [edgeCutSign_swap, hS.edgeCutSign_self hs]

/-- On every other edge `t ∈ S` (`t ≠ s`), `edgeCutSign S s t.1 t.2 = 0`. -/
theorem IsDirectedTree.edgeCutSign_of_ne (hS : IsDirectedTree S) {s t : n × n} (hs : s ∈ S)
    (ht : t ∈ S) (hne : t ≠ s) : edgeCutSign S s t.1 t.2 = 0 := by
  classical
  rw [edgeCutSign_def]; have hiff := hS.mem_sourceSide_iff_of_ne hs ht hne
  by_cases h1 : t.1 ∈ sourceSide S s
  · simp only [h1, hiff.mp h1, ite_true, sub_self]
  · simp only [h1, mt hiff.mpr h1, ite_false, sub_self]

/-- Number of edges `s ∈ S` for which `i` lies in `sourceSide S s`. -/
noncomputable def sourceSideCount (S : Finset (n × n)) (i : n) : ℕ :=
  (@Finset.filter (n × n) (fun s ↦ i ∈ sourceSide S s) (Classical.decPred _) S).card

/-- Signed path weight `treePathWeight S i j = sourceSideCount S i - sourceSideCount S j`. -/
noncomputable def treePathWeight (S : Finset (n × n)) (i j : n) : ℤ :=
  (sourceSideCount S i : ℤ) - (sourceSideCount S j : ℤ)

/-- `treePathWeight S i j` equals the sum of `edgeCutSign S s i j` over `s ∈ S`. -/
theorem treePathWeight_eq_sum_edgeCutSign (S : Finset (n × n)) (i j : n) :
    treePathWeight S i j = ∑ s ∈ S, edgeCutSign S s i j := by
  classical
  have hcast (v : n) : (sourceSideCount S v : ℤ) =
      ∑ s ∈ S, if v ∈ sourceSide S s then (1 : ℤ) else 0 := by
    unfold sourceSideCount; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases h : v ∈ sourceSide S s <;> simp [h]
  rw [treePathWeight, hcast i, hcast j, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ (edgeCutSign_def S s i j).symm

/-- `treePathWeight` vanishes on equal vertices. -/
@[simp] theorem treePathWeight_self (S : Finset (n × n)) (i : n) : treePathWeight S i i = 0 :=
  sub_self _

/-- `treePathWeight` is antisymmetric in its vertex arguments. -/
theorem treePathWeight_swap (S : Finset (n × n)) (i j : n) :
    treePathWeight S j i = -treePathWeight S i j := (neg_sub _ _).symm

/-- `treePathWeight` is additive along vertex triples. -/
theorem treePathWeight_add (S : Finset (n × n)) (i k j : n) :
    treePathWeight S i k + treePathWeight S k j = treePathWeight S i j := by
  simp only [treePathWeight]; ring

/-- Along every forward edge `s ∈ S` of a directed tree, `treePathWeight S s.1 s.2 = 1`. -/
theorem IsDirectedTree.treePathWeight_of_mem (hS : IsDirectedTree S) {s : n × n} (hs : s ∈ S) :
    treePathWeight S s.1 s.2 = 1 := by
  rw [treePathWeight_eq_sum_edgeCutSign, Finset.sum_eq_single s]
  · exact hS.edgeCutSign_self hs
  · exact fun t ht hne ↦ hS.edgeCutSign_of_ne ht hs hne.symm
  · exact fun hnot ↦ absurd hs hnot

/-- Along every backward edge of a directed tree, `treePathWeight S s.2 s.1 = -1`. -/
theorem IsDirectedTree.treePathWeight_of_mem_swap (hS : IsDirectedTree S) {s : n × n}
    (hs : s ∈ S) : treePathWeight S s.2 s.1 = -1 := by
  rw [treePathWeight_swap, hS.treePathWeight_of_mem hs]

/-- In a directed tree, every walk from `i` to `j` has signed weight `treePathWeight S i j`. -/
theorem IsDirectedTree.walkSignedWeight_eq_treePathWeight (hS : IsDirectedTree S) {i j : n}
    (p : (directedEdgeGraph S).Walk i j) : walkSignedWeight S p = treePathWeight S i j := by
  classical
  induction p with
  | nil => simp
  | @cons u w v hadj _ ih =>
    rw [walkSignedWeight_cons, ih, ← treePathWeight_add S u w v]; congr 1
    rcases hadj.2 with huw | hwu
    · rw [hS.treePathWeight_of_mem huw]
      simpa [directedEdgeSign, huw] using hS.1.swap_not_mem huw
    · rw [hS.treePathWeight_of_mem_swap hwu]
      simpa [directedEdgeSign, hwu] using hS.1.swap_not_mem hwu

/-- Uniqueness of integer potentials on a directed tree. -/
theorem IsDirectedTree.treePathWeight_eq_sub_of_forall_mem (hS : IsDirectedTree S) (f : n → ℤ)
    (hf : ∀ s ∈ S, f s.1 - f s.2 = 1) (i j : n) : treePathWeight S i j = f i - f j :=
  sub_eq_sub_of_connected hS.connected (d₀ := fun k ↦ (sourceSideCount S k : ℤ))
    (fun {u v} hadj ↦ by
      rcases hadj.2 with huw | hwu
      · exact (hS.treePathWeight_of_mem huw).trans (hf (u, v) huw).symm
      · have h1 : f v - f u = 1 := hf (v, u) hwu
        have h2 : (sourceSideCount S u : ℤ) - sourceSideCount S v = -1 :=
          hS.treePathWeight_of_mem_swap hwu
        omega) i j

end EdgeCutAndPathWeight

/-! ### Unit-step graph and unbroken integer difference strings -/

section UnitStepGraph
variable {n K : Type*}

/-- Unit-step graph of `w : n → K`: distinct `i ≠ j` are adjacent iff `w i - w j = ±1`. -/
def unitStepGraph [CommRing K] (w : n → K) : SimpleGraph n where
  Adj i j := i ≠ j ∧ (w i - w j = 1 ∨ w j - w i = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `unitStepGraph w`. -/
@[simp] theorem unitStepGraph_adj [CommRing K] {w : n → K} {i j : n} :
    (unitStepGraph w).Adj i j ↔ i ≠ j ∧ (w i - w j = 1 ∨ w j - w i = 1) := Iff.rfl

/-- Over a nontrivial commutative ring, `w i - w j = ±1` automatically forces `i ≠ j`. -/
theorem unitStepGraph_adj_iff [CommRing K] [Nontrivial K] {w : n → K} {i j : n} :
    (unitStepGraph w).Adj i j ↔ w i - w j = 1 ∨ w j - w i = 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun hij ↦ by
    subst hij; rcases h with h | h <;> rw [sub_self] at h <;> exact zero_ne_one h, h⟩⟩

/-- Reachable vertices in `unitStepGraph w` differ by an integer multiple of `1 : K`. -/
theorem exists_int_eq_sub_of_reachable_unitStepGraph [CommRing K] {w : n → K} {i j : n}
    (h : (unitStepGraph w).Reachable i j) : ∃ z : ℤ, (z : K) = w i - w j := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons _ _ _ huv _ ih =>
    obtain ⟨z, hz⟩ := ih
    rcases huv.2 with h1 | h1
    · exact ⟨z + 1, by push_cast; linear_combination hz - h1⟩
    · exact ⟨z - 1, by push_cast; linear_combination hz + h1⟩

/-- If `unitStepGraph w` is connected, every pairwise difference `w i - w j` is an integer. -/
theorem exists_int_eq_sub_of_connected_unitStepGraph [CommRing K] {w : n → K}
    (h : (unitStepGraph w).Connected) (i j : n) : ∃ z : ℤ, (z : K) = w i - w j :=
  exists_int_eq_sub_of_reachable_unitStepGraph (h i j)

private lemma exists_eq_sub_right_of_walk [CommRing K] [CharZero K] {w : n → K} {j u v : n}
    (p : (unitStepGraph w).Walk u v) {a b k : ℤ}
    (ha : (a : K) = w u - w j) (hb : (b : K) = w v - w j)
    (hk : (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a)) : ∃ x : n, (k : K) = w x - w j := by
  induction p generalizing a with
  | nil =>
    have : a = b := Int.cast_injective (ha.trans hb.symm)
    exact ⟨_, (show k = a by omega) ▸ ha⟩
  | @cons u _ _ huu' _ ih =>
    by_cases hka : k = a
    · exact ⟨u, hka ▸ ha⟩
    · rcases huu'.2 with h1 | h1
      · exact ih (a := a - 1) (by push_cast; linear_combination ha + h1) hb (by omega)
      · exact ih (a := a + 1) (by push_cast; linear_combination ha - h1) hb (by omega)

/-- **Discrete intermediate value theorem** for connected `unitStepGraph` in characteristic zero. -/
theorem exists_eq_sub_of_le_of_le_of_connected_unitStepGraph [CommRing K] [CharZero K]
    {w : n → K} (h : (unitStepGraph w).Connected) {i₁ j₁ i₂ j₂ : n} {z₁ z₂ k : ℤ}
    (h₁ : (z₁ : K) = w i₁ - w j₁) (h₂ : (z₂ : K) = w i₂ - w j₂)
    (hk₁ : z₁ ≤ k) (hk₂ : k ≤ z₂) : ∃ i j : n, (k : K) = w i - w j := by
  obtain ⟨zm, hzm⟩ := exists_int_eq_sub_of_connected_unitStepGraph h i₂ j₁
  by_cases hle : k ≤ zm
  · obtain ⟨p⟩ := h i₁ i₂
    obtain ⟨x, hx⟩ := exists_eq_sub_right_of_walk p h₁ hzm (Or.inl ⟨hk₁, hle⟩); exact ⟨x, j₁, hx⟩
  · obtain ⟨q⟩ := h j₁ j₂
    obtain ⟨y, hy⟩ := exists_eq_sub_right_of_walk (j := i₂) q (k := -k) (a := -zm) (b := -z₂)
      (by push_cast; linear_combination -hzm) (by push_cast; linear_combination -h₂)
      (Or.inr ⟨by omega, by omega⟩)
    exact ⟨i₂, y, by push_cast at hy; linear_combination -hy⟩

/-- Integer differences of a connected `unitStepGraph` form a symmetric interval `[-d, d]`. -/
theorem exists_int_interval_of_connected_unitStepGraph [Finite n] [Nonempty n]
    [CommRing K] [CharZero K] {w : n → K} (h : (unitStepGraph w).Connected) :
    ∃ d : ℤ, 0 ≤ d ∧ ∀ k : ℤ, (∃ i j : n, (k : K) = w i - w j) ↔ -d ≤ k ∧ k ≤ d := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  let zf (p : n × n) : ℤ := (exists_int_eq_sub_of_connected_unitStepGraph h p.1 p.2).choose
  have hzf (p : n × n) : (zf p : K) = w p.1 - w p.2 :=
    (exists_int_eq_sub_of_connected_unitStepGraph h p.1 p.2).choose_spec
  obtain ⟨v⟩ := ‹Nonempty n›
  obtain ⟨pm, _, hpm⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (n × n)) zf ⟨(v, v), Finset.mem_univ _⟩
  refine ⟨zf pm, ?_, fun k ↦ ⟨?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩⟩
  · exact (Int.cast_injective (α := K) (by rw [hzf (v, v), sub_self, Int.cast_zero]) :
      zf (v, v) = 0) ▸ hpm (v, v) (Finset.mem_univ _)
  · rintro ⟨i, j, hij⟩
    have : k = zf (i, j) := Int.cast_injective (α := K) (hij.trans (hzf (i, j)).symm)
    have : -k = zf (j, i) := Int.cast_injective (α := K) (by rw [Int.cast_neg, hij, hzf]; ring)
    have := hpm (i, j) (Finset.mem_univ _); have := hpm (j, i) (Finset.mem_univ _); omega
  · exact exists_eq_sub_of_le_of_le_of_connected_unitStepGraph h
      (by push_cast; linear_combination -(hzf pm) : ((-zf pm : ℤ) : K) = w pm.2 - w pm.1)
      (hzf pm) hk1 hk2

end UnitStepGraph
end SimpleGraph

/-! ### Edge-cut diagonal matrices, principal tree diagonal, and support functionals in `sl n R` -/

namespace LieAlgebra.SpecialLinear
attribute [local instance 100] LieRing.ofAssociativeRing

section CommRingTheory
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma val_lie_of_isDiag {D : sl n R} (hD : D.1.IsDiag) (X : sl n R) (a b : n) :
    (⁅D, X⁆ : sl n R).1 a b = (D.1 a a - D.1 b b) * X.1 a b := by
  simpa only [LieSubalgebra.coe_bracket] using
    TauCeti.lie_apply_of_mem_diagonalCartan (TauCeti.mem_diagonalCartan_iff_isDiag.mpr hD) X.1 a b

private def unscaledCutDiag (A : Finset n) : sl n R :=
  ⟨Matrix.diagonal fun k ↦ (if k ∈ A then (Fintype.card n : R) else 0) - (A.card : R), by
    rw [mem_sl_iff, Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, mul_comm, sub_self]⟩

private lemma unscaledCutDiag_val_sub_diag (A : Finset n) (i j : n) :
    (unscaledCutDiag (R := R) A).1 i i - (unscaledCutDiag (R := R) A).1 j j =
      (if i ∈ A then (Fintype.card n : R) else 0) -
        (if j ∈ A then (Fintype.card n : R) else 0) := by
  simp only [unscaledCutDiag, Matrix.diagonal_apply_eq]; ring

private lemma connected_of_unscaledCutDiag_ker [NeZero (Fintype.card n : R)]
    {G : SimpleGraph n} {f : LieSubalgebra R (sl n R)}
    (hf : (TauCeti.diagonalCartan R n).comap (sl n R).incl ≤ f)
    {F : Module.Dual R f} (hker : LinearMap.ker F.kirillovForm = ⊥)
    (hcut : ∀ A : Finset n, (∀ a b : n, G.Adj a b → (a ∈ A ↔ b ∈ A)) →
      ∀ y : f, F ⁅(⟨unscaledCutDiag A,
        hf (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (Matrix.isDiag_diagonal _))⟩ : f), y⁆ = 0) :
    G.Connected := by
  classical
  have hne : Nonempty n := by
    by_contra he; rw [not_nonempty_iff] at he
    exact NeZero.ne (Fintype.card n : R) (by rw [Fintype.card_eq_zero, Nat.cast_zero])
  refine SimpleGraph.Connected.mk fun u v ↦ by_contra fun hnot ↦ ?_
  let A := Finset.univ.filter fun k : n ↦ G.Reachable u k
  have hA : ∀ a b : n, G.Adj a b → (a ∈ A ↔ b ∈ A) := fun a b hab ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩
  have hmem : (⟨unscaledCutDiag A, hf (TauCeti.mem_diagonalCartan_iff_isDiag.mpr
      (Matrix.isDiag_diagonal _))⟩ : f) ∈ LinearMap.ker F.kirillovForm := by
    rw [LinearMap.mem_ker]; ext y
    rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply]; exact hcut A hA y
  rw [hker, Submodule.mem_bot] at hmem
  have h0 : (unscaledCutDiag (R := R) A).1 u u - (unscaledCutDiag (R := R) A).1 v v = 0 := by
    rw [show unscaledCutDiag (R := R) A = 0 from congr_arg Subtype.val hmem]; simp
  have h1 : (unscaledCutDiag (R := R) A).1 u u - (unscaledCutDiag (R := R) A).1 v v =
      (Fintype.card n : R) := by rw [unscaledCutDiag_val_sub_diag]; simp [A, hnot]
  exact NeZero.ne (Fintype.card n : R) (h1.symm.trans h0)

/-- Traceless diagonal matrix associated with `A : Finset n` when `IsUnit (Fintype.card n : R)`. -/
noncomputable def subsetCutDiag (hu : IsUnit (Fintype.card n : R)) (A : Finset n) : sl n R :=
  ⟨Matrix.diagonal fun k ↦
      (if k ∈ A then (1 : R) else 0) - (A.card : R) * (↑(hu.unit⁻¹) : R), by
    rw [mem_sl_iff, Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, ← mul_assoc, mul_comm (Fintype.card n : R) (A.card : R),
      mul_assoc, hu.mul_val_inv, mul_one, sub_self]⟩

section WithUnit
variable (hu : IsUnit (Fintype.card n : R))

/-- Matrix entries of `subsetCutDiag hu A`. -/
@[simp] theorem subsetCutDiag_apply (A : Finset n) (i j : n) :
    (subsetCutDiag hu A).1 i j =
      if i = j then (if i ∈ A then (1 : R) else 0) - (A.card : R) * (↑(hu.unit⁻¹) : R) else 0 := by
  simp [subsetCutDiag, Matrix.diagonal_apply]

/-- `subsetCutDiag hu A` is a diagonal matrix. -/
theorem subsetCutDiag_isDiag (A : Finset n) : (subsetCutDiag hu A).1.IsDiag :=
  Matrix.isDiag_diagonal _

/-- `subsetCutDiag hu A` lies in `(TauCeti.diagonalCartan R n).comap (sl n R).incl`. -/
theorem subsetCutDiag_mem_diagonalCartan (A : Finset n) :
    subsetCutDiag hu A ∈ (TauCeti.diagonalCartan R n).comap (sl n R).incl :=
  TauCeti.mem_diagonalCartan_iff_isDiag.mpr (subsetCutDiag_isDiag hu A)

/-- `subsetCutDiag hu ∅ = 0`. -/
@[simp] theorem subsetCutDiag_empty : subsetCutDiag hu (∅ : Finset n) = 0 := by ext; simp

/-- `subsetCutDiag hu Finset.univ = 0`. -/
@[simp] theorem subsetCutDiag_univ : subsetCutDiag hu (Finset.univ : Finset n) = 0 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [hu.mul_val_inv]
  · simp [hij]

/-- `subsetCutDiag` is additive on disjoint finsets. -/
theorem subsetCutDiag_union_of_disjoint {A B : Finset n} (h : Disjoint A B) :
    subsetCutDiag hu (A ∪ B) = subsetCutDiag hu A + subsetCutDiag hu B := by
  ext i j
  change (subsetCutDiag hu (A ∪ B)).1 i j = (subsetCutDiag hu A).1 i j + (subsetCutDiag hu B).1 i j
  by_cases hij : i = j
  · subst hij
    simp only [subsetCutDiag_apply, ite_true, Finset.card_union_of_disjoint h, Nat.cast_add]
    by_cases hiA : i ∈ A
    · simp [hiA, Finset.disjoint_left.mp h hiA]; ring
    · by_cases hiB : i ∈ B <;> simp [hiA, hiB] <;> ring
  · simp [hij]

/-- `subsetCutDiag hu A` equals the sum of the singleton traceless diagonal units over `A`. -/
theorem subsetCutDiag_eq_sum_singleton (A : Finset n) :
    subsetCutDiag hu A = ∑ k ∈ A, subsetCutDiag hu {k} := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ← ih, Finset.insert_eq,
      subsetCutDiag_union_of_disjoint hu (Finset.disjoint_singleton_left.mpr has)]

/-- Complementing a subset negates `subsetCutDiag`. -/
theorem subsetCutDiag_compl (A : Finset n) : subsetCutDiag hu Aᶜ = -subsetCutDiag hu A := by
  apply eq_neg_of_add_eq_zero_left
  rw [← subsetCutDiag_union_of_disjoint hu disjoint_compl_left,
    show Aᶜ ∪ A = Finset.univ from by ext x; simp, subsetCutDiag_univ]

/-- Diagonal entry difference of `subsetCutDiag hu A` is `1_A(i) - 1_A(j)`. -/
theorem subsetCutDiag_val_sub_diag (A : Finset n) (i j : n) :
    (subsetCutDiag hu A).1 i i - (subsetCutDiag hu A).1 j j =
      (if i ∈ A then (1 : R) else 0) - (if j ∈ A then 1 else 0) := by
  simp only [subsetCutDiag_apply, ite_true]; ring

/-- Edge-cut diagonal matrix `d_s = subsetCutDiag hu (SimpleGraph.sourceSide S s)` in `sl n R`. -/
noncomputable def edgeCutDiag (S : Finset (n × n)) (s : n × n) : sl n R :=
  subsetCutDiag hu (SimpleGraph.sourceSide S s)

/-- `edgeCutDiag hu S s` is a diagonal matrix. -/
theorem edgeCutDiag_isDiag (S : Finset (n × n)) (s : n × n) : (edgeCutDiag hu S s).1.IsDiag :=
  subsetCutDiag_isDiag hu _

/-- `edgeCutDiag hu S s` lies in `(TauCeti.diagonalCartan R n).comap (sl n R).incl`. -/
theorem edgeCutDiag_mem_diagonalCartan (S : Finset (n × n)) (s : n × n) :
    edgeCutDiag hu S s ∈ (TauCeti.diagonalCartan R n).comap (sl n R).incl :=
  subsetCutDiag_mem_diagonalCartan hu _

/-- Diagonal entry difference of `edgeCutDiag hu S s` as an indicator difference. -/
theorem edgeCutDiag_val_sub_diag (S : Finset (n × n)) (s : n × n) (i j : n) :
    (edgeCutDiag hu S s).1 i i - (edgeCutDiag hu S s).1 j j =
      (if i ∈ SimpleGraph.sourceSide S s then (1 : R) else 0) -
        (if j ∈ SimpleGraph.sourceSide S s then 1 else 0) :=
  subsetCutDiag_val_sub_diag hu (SimpleGraph.sourceSide S s) i j

/-- Diagonal entry difference of `edgeCutDiag hu S s` equals the cast of `edgeCutSign`. -/
theorem edgeCutDiag_val_sub_diag_eq_cast (S : Finset (n × n)) (s : n × n) (i j : n) :
    (edgeCutDiag hu S s).1 i i - (edgeCutDiag hu S s).1 j j =
      (SimpleGraph.edgeCutSign S s i j : R) := by
  rw [edgeCutDiag_val_sub_diag, SimpleGraph.edgeCutSign_def]; push_cast; rfl

/-- For an edge `s ∈ S` of a directed tree, `d_s = -∑_{k ∈ targetSide S s} ε_k`. -/
theorem edgeCutDiag_eq_neg_sum_targetSide {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    {s : n × n} (hs : s ∈ S) :
    edgeCutDiag hu S s = -∑ k ∈ SimpleGraph.targetSide S s, subsetCutDiag hu {k} := by
  rw [edgeCutDiag, ← subsetCutDiag_eq_sum_singleton, hS.targetSide_eq_compl_sourceSide hs,
    subsetCutDiag_compl, neg_neg]

/-- On `s ∈ S` of a directed tree, `(d_s)_{s.1, s.1} - (d_s)_{s.2, s.2} = 1`. -/
theorem edgeCutDiag_val_sub_diag_self {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    {s : n × n} (hs : s ∈ S) :
    (edgeCutDiag hu S s).1 s.1 s.1 - (edgeCutDiag hu S s).1 s.2 s.2 = 1 := by
  rw [edgeCutDiag_val_sub_diag_eq_cast, hS.edgeCutSign_self hs, Int.cast_one]

/-- On every other edge `t ∈ S` (`t ≠ s`), `(d_s)_{t.1, t.1} - (d_s)_{t.2, t.2} = 0`. -/
theorem edgeCutDiag_val_sub_diag_of_ne {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    {s t : n × n} (hs : s ∈ S) (ht : t ∈ S) (hne : t ≠ s) :
    (edgeCutDiag hu S s).1 t.1 t.1 - (edgeCutDiag hu S s).1 t.2 t.2 = 0 := by
  rw [edgeCutDiag_val_sub_diag_eq_cast, hS.edgeCutSign_of_ne hs ht hne, Int.cast_zero]

/-- Bracket `[d_s, E_{ab}] = edgeCutSign(S, s, a, b) • E_{ab}`. -/
theorem lie_edgeCutDiag_single (S : Finset (n × n)) (s : n × n) {a b : n} (hab : a ≠ b) (r : R) :
    ⁅edgeCutDiag hu S s, single a b hab r⁆ =
      (SimpleGraph.edgeCutSign S s a b : R) • single a b hab r := by
  rw [lie_single_of_isDiag (edgeCutDiag_isDiag hu S s) hab r, edgeCutDiag_val_sub_diag_eq_cast]

/-- Kronecker bracket formula `[d_s, E_t]` for `s, t ∈ S` in a directed tree. -/
theorem lie_edgeCutDiag_single_mem {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    {s t : n × n} (hs : s ∈ S) (ht : t ∈ S) (h : t.1 ≠ t.2) (r : R) :
    ⁅edgeCutDiag hu S s, single t.1 t.2 h r⁆ = if t = s then single t.1 t.2 h r else 0 := by
  by_cases heq : t = s
  · subst heq; simp [lie_edgeCutDiag_single, hS.edgeCutSign_self hs]
  · simp [heq, lie_edgeCutDiag_single, hS.edgeCutSign_of_ne hs ht heq]

/-! ### Linear independence and basis of the diagonal Cartan subalgebra -/

include hu in
/-- Traceless diagonals agreeing on all edge differences of a connected graph are equal. -/
theorem eq_of_isDiag_of_forall_mem_sub_diag_eq {S : Finset (n × n)}
    (hconn : (SimpleGraph.directedEdgeGraph S).Connected) {A B : sl n R}
    (hA : A.1.IsDiag) (hB : B.1.IsDiag)
    (hedge : ∀ s ∈ S, A.1 s.1 s.1 - A.1 s.2 s.2 = B.1 s.1 s.1 - B.1 s.2 s.2) : A = B := by
  have hsub := SimpleGraph.sub_eq_sub_of_connected hconn (d₀ := fun i ↦ A.1 i i)
    (d₁ := fun i ↦ B.1 i i) fun {u v} huv ↦ by
      rcases huv.2 with huw | hwu
      · exact hedge (u, v) huw
      · have := hedge (v, u) hwu; linear_combination -this
  ext i j; by_cases hij : i = j
  · subst hij
    have htr (X : sl n R) : ∑ k : n, (X.1 i i - X.1 k k) = (Fintype.card n : R) * X.1 i i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show ∑ k : n, X.1 k k = 0 from mem_sl_iff.mp X.2, sub_zero]
    exact hu.mul_left_cancel <| by
      rw [← htr A, ← htr B]; exact Finset.sum_congr rfl fun k _ ↦ hsub i k
  · rw [hA hij, hB hij]

private lemma sum_smul_edgeCutDiag_sub_diag {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    (c : n × n → R) {t : n × n} (ht : t ∈ S) :
    (∑ s ∈ S, c s • edgeCutDiag hu S s).1 t.1 t.1 -
      (∑ s ∈ S, c s • edgeCutDiag hu S s).1 t.2 t.2 = c t := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_eq_single t]
  · rw [edgeCutDiag_val_sub_diag_self hu hS ht, mul_one]
  · exact fun s hs hne ↦ by rw [edgeCutDiag_val_sub_diag_of_ne hu hS hs ht hne.symm, mul_zero]
  · exact fun hnot ↦ absurd ht hnot

/-- Explicit edge-cut coordinate expansion for traceless diagonal matrices over `R`. -/
theorem eq_sum_sub_diag_smul_edgeCutDiag {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    {D : sl n R} (hD : D.1.IsDiag) :
    D = ∑ s ∈ S, (D.1 s.1 s.1 - D.1 s.2 s.2) • edgeCutDiag hu S s := by
  have hmem : (∑ s ∈ S, (D.1 s.1 s.1 - D.1 s.2 s.2) • edgeCutDiag hu S s).1.IsDiag :=
    TauCeti.mem_diagonalCartan_iff_isDiag.mp <| sum_mem fun s _ ↦
      ((TauCeti.diagonalCartan R n).comap (sl n R).incl).smul_mem _
        (edgeCutDiag_mem_diagonalCartan hu S s)
  exact eq_of_isDiag_of_forall_mem_sub_diag_eq hu hS.connected hD hmem fun t ht ↦
    (sum_smul_edgeCutDiag_sub_diag hu hS (fun s ↦ D.1 s.1 s.1 - D.1 s.2 s.2) ht).symm

/-- `R`-linear equivalence identifying the diagonal Cartan of `sl n R` with `S → R`. -/
noncomputable def edgeCutDiagEquiv {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S) :
    ((TauCeti.diagonalCartan R n).comap (sl n R).incl) ≃ₗ[R] (S → R) where
  toFun D s := D.1.1 s.1.1 s.1.1 - D.1.1 s.1.2 s.1.2
  map_add' D₁ D₂ := funext fun s ↦ by
    change (D₁.1.1 s.1.1 s.1.1 + D₂.1.1 s.1.1 s.1.1) - (D₁.1.1 s.1.2 s.1.2 + D₂.1.1 s.1.2 s.1.2) =
      (D₁.1.1 s.1.1 s.1.1 - D₁.1.1 s.1.2 s.1.2) + (D₂.1.1 s.1.1 s.1.1 - D₂.1.1 s.1.2 s.1.2); ring
  map_smul' r D := funext fun s ↦ by
    change (r * D.1.1 s.1.1 s.1.1) - (r * D.1.1 s.1.2 s.1.2) =
      r * (D.1.1 s.1.1 s.1.1 - D.1.1 s.1.2 s.1.2); ring
  invFun c := ⟨∑ s : S, c s • edgeCutDiag hu S s.1, sum_mem fun s _ ↦
    ((TauCeti.diagonalCartan R n).comap (sl n R).incl).smul_mem _
      (edgeCutDiag_mem_diagonalCartan hu S s.1)⟩
  left_inv D := Subtype.ext <| by
    have h := eq_sum_sub_diag_smul_edgeCutDiag hu hS (TauCeti.mem_diagonalCartan_iff_isDiag.mp D.2)
    rw [← Finset.sum_attach S] at h; exact h.symm
  right_inv c := funext fun s ↦ by
    let c' : n × n → R := fun p ↦ if hp : p ∈ S then c ⟨p, hp⟩ else 0
    have hsum : (∑ t : S, c t • edgeCutDiag hu S t.1) = ∑ t ∈ S, c' t • edgeCutDiag hu S t := by
      rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun t _ ↦ by simp [c', t.2]
    change (∑ t : S, c t • edgeCutDiag hu S t.1).1 s.1.1 s.1.1 -
      (∑ t : S, c t • edgeCutDiag hu S t.1).1 s.1.2 s.1.2 = c s
    rw [hsum, sum_smul_edgeCutDiag_sub_diag hu hS c' s.2]; simp [c', s.2]

/-- Evaluation of `edgeCutDiagEquiv` reads off diagonal differences along `S`. -/
@[simp] theorem edgeCutDiagEquiv_apply {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    (D : (TauCeti.diagonalCartan R n).comap (sl n R).incl) (s : S) :
    edgeCutDiagEquiv hu hS D s = D.1.1 s.1.1 s.1.1 - D.1.1 s.1.2 s.1.2 := rfl

/-- Explicit `R`-basis `{edgeCutDiag hu S s}_{s ∈ S}` of the diagonal Cartan in `sl n R`. -/
noncomputable def edgeCutDiagBasis {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S) :
    Module.Basis S R ((TauCeti.diagonalCartan R n).comap (sl n R).incl) :=
  Module.Basis.ofEquivFun (edgeCutDiagEquiv hu hS)

/-- The basis vector of `edgeCutDiagBasis` at `s : S` is `edgeCutDiag hu S s.1`. -/
@[simp] theorem edgeCutDiagBasis_apply {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    (s : S) : (edgeCutDiagBasis hu hS s).1 = edgeCutDiag hu S s.1 := by
  rw [edgeCutDiagBasis, Module.Basis.coe_ofEquivFun]
  change ∑ t : S, (Pi.single s (1 : R) : S → R) t • edgeCutDiag hu S t.1 = edgeCutDiag hu S s.1
  rw [Finset.sum_eq_single s]
  · simp
  · exact fun t _ hne ↦ by simp [hne]
  · exact fun hns ↦ absurd (Finset.mem_univ s) hns

/-- Coordinates in `edgeCutDiagBasis` are the diagonal differences along the edges of `S`. -/
@[simp] theorem edgeCutDiagBasis_repr {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    (D : (TauCeti.diagonalCartan R n).comap (sl n R).incl) (s : S) :
    (edgeCutDiagBasis hu hS).repr D s = D.1.1 s.1.1 s.1.1 - D.1.1 s.1.2 s.1.2 := rfl

/-- The edge-cut diagonal matrices `{d_s}` of a directed tree are `R`-linearly independent. -/
theorem linearIndependent_edgeCutDiag {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S) :
    LinearIndependent R (fun s : S ↦ edgeCutDiag hu S s.1) :=
  (funext (edgeCutDiagBasis_apply hu hS)) ▸ (edgeCutDiagBasis hu hS).linearIndependent.map'
    ((TauCeti.diagonalCartan R n).comap (sl n R).incl).toSubmodule.subtype (Submodule.ker_subtype _)

/-- The edge-cut diagonal matrices span the diagonal Cartan subalgebra inside `sl n R`. -/
theorem span_edgeCutDiag_eq_diagonalCartan {S : Finset (n × n)}
    (hS : SimpleGraph.IsDirectedTree S) :
    Submodule.span R (Set.range fun s : S ↦ edgeCutDiag hu S s.1) =
      ((TauCeti.diagonalCartan R n).comap (sl n R).incl).toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun D hD ↦ ?_
  · rintro _ ⟨s, rfl⟩; exact edgeCutDiag_mem_diagonalCartan hu S s.1
  · rw [eq_sum_sub_diag_smul_edgeCutDiag hu hS (TauCeti.mem_diagonalCartan_iff_isDiag.mp hD),
      ← Finset.sum_attach S]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

include hu in
/-- Over a ring with the strong rank condition, `finrank` of the diagonal Cartan is `S.card`. -/
theorem finrank_comap_diagonalCartan_eq_card_of_isDirectedTree [StrongRankCondition R]
    {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S) :
    Module.finrank R ((TauCeti.diagonalCartan R n).comap (sl n R).incl) = S.card := by
  rw [Module.finrank_eq_card_basis (edgeCutDiagBasis hu hS), Fintype.card_coe]

/-! ### Principal tree diagonal and support functional -/

/-- Principal tree diagonal element `D_S = ∑ s ∈ S, edgeCutDiag hu S s ∈ sl n R`. -/
noncomputable def principalTreeDiag (S : Finset (n × n)) : sl n R := ∑ s ∈ S, edgeCutDiag hu S s

/-- `principalTreeDiag hu S` lies in `(TauCeti.diagonalCartan R n).comap (sl n R).incl`. -/
theorem principalTreeDiag_mem_diagonalCartan (S : Finset (n × n)) :
    principalTreeDiag hu S ∈ (TauCeti.diagonalCartan R n).comap (sl n R).incl :=
  sum_mem fun s _ ↦ edgeCutDiag_mem_diagonalCartan hu S s

/-- `principalTreeDiag hu S` is a diagonal matrix. -/
theorem principalTreeDiag_isDiag (S : Finset (n × n)) : (principalTreeDiag hu S).1.IsDiag :=
  TauCeti.mem_diagonalCartan_iff_isDiag.mp (principalTreeDiag_mem_diagonalCartan hu S)

/-- Diagonal entry difference `(D_S)_{ii} - (D_S)_{jj} = (treePathWeight S i j : R)`. -/
theorem principalTreeDiag_val_sub_diag (S : Finset (n × n)) (i j : n) :
    (principalTreeDiag hu S).1 i i - (principalTreeDiag hu S).1 j j =
      (SimpleGraph.treePathWeight S i j : R) := by
  simp only [principalTreeDiag, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
    ← Finset.sum_sub_distrib, edgeCutDiag_val_sub_diag_eq_cast,
    SimpleGraph.treePathWeight_eq_sum_edgeCutSign, Int.cast_sum]

/-- `single i j h r` is an eigenvector of `ad (principalTreeDiag hu S)` with `treePathWeight`. -/
theorem lie_principalTreeDiag_single (S : Finset (n × n)) {i j : n} (h : i ≠ j) (r : R) :
    ⁅principalTreeDiag hu S, single i j h r⁆ =
      (SimpleGraph.treePathWeight S i j : R) • single i j h r := by
  rw [lie_single_of_isDiag (principalTreeDiag_isDiag hu S) h r, principalTreeDiag_val_sub_diag]

/-- For every edge `s ∈ S` of a directed tree, `[D_S, E_s] = E_s`. -/
theorem lie_principalTreeDiag_single_mem {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    {s : n × n} (hs : s ∈ S) (h : s.1 ≠ s.2) (r : R) :
    ⁅principalTreeDiag hu S, single s.1 s.2 h r⁆ = single s.1 s.2 h r := by
  rw [lie_principalTreeDiag_single, hS.treePathWeight_of_mem hs, Int.cast_one, one_smul]

end WithUnit

/-- Support functional `F_S : Module.Dual R (sl n R)` sending `X ↦ ∑ p ∈ S, X.1 p.1 p.2`. -/
def supportFunctional (S : Finset (n × n)) : Module.Dual R (sl n R) where
  toFun X := ∑ p ∈ S, X.1 p.1 p.2
  map_add' X Y := by change ∑ p ∈ S, (X.1 p.1 p.2 + Y.1 p.1 p.2) = _; exact Finset.sum_add_distrib
  map_smul' r X := by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Evaluation of `supportFunctional S` on `X : sl n R`. -/
@[simp] theorem supportFunctional_apply (S : Finset (n × n)) (X : sl n R) :
    supportFunctional S X = ∑ p ∈ S, X.1 p.1 p.2 := rfl

/-- The support functional of the empty set is zero. -/
@[simp] theorem supportFunctional_empty :
    supportFunctional (∅ : Finset (n × n)) = (0 : Module.Dual R (sl n R)) := by ext; simp

/-- Restriction of `supportFunctional S` to a Lie subalgebra `f ≤ sl n R`. -/
def restrictSupportFunctional (f : LieSubalgebra R (sl n R)) (S : Finset (n × n)) :
    Module.Dual R f := (supportFunctional S).comp f.incl.toLinearMap

/-- Evaluation of `restrictSupportFunctional f S` on `x : f`. -/
@[simp] theorem restrictSupportFunctional_apply (f : LieSubalgebra R (sl n R))
    (S : Finset (n × n)) (x : f) : restrictSupportFunctional f S x = supportFunctional S x.1 := rfl

/-- **Automatic connectedness**: if `(card n : R) ≠ 0`, `f ≥ h`, and `F_S|_f` has trivial Kirillov
kernel, then `directedEdgeGraph S` is connected. -/
theorem connected_directedEdgeGraph_of_ker_kirillovForm_eq_bot [NeZero (Fintype.card n : R)]
    {f : LieSubalgebra R (sl n R)}
    (hf : (TauCeti.diagonalCartan R n).comap (sl n R).incl ≤ f) {S : Finset (n × n)}
    (hker : LinearMap.ker (restrictSupportFunctional f S).kirillovForm = ⊥) :
    (SimpleGraph.directedEdgeGraph S).Connected :=
  connected_of_unscaledCutDiag_ker hf hker fun A hA y ↦ by
    rw [restrictSupportFunctional_apply, LieSubalgebra.coe_bracket, supportFunctional_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [val_lie_of_isDiag (Matrix.isDiag_diagonal _) y.1 p.1 p.2, unscaledCutDiag_val_sub_diag]
    by_cases hsd : p.1 = p.2
    · simp [hsd]
    · have hiff := hA p.1 p.2 ⟨hsd, Or.inl hp⟩
      by_cases h1 : p.1 ∈ A
      · simp only [h1, hiff.mp h1, ite_true, sub_self, zero_mul]
      · simp only [h1, mt hiff.mpr h1, ite_false, sub_self, zero_mul]

/-- Automatic connectedness when `kirillovForm` of `restrictSupportFunctional f S` is bijective. -/
theorem connected_directedEdgeGraph_of_bijective_kirillovForm [NeZero (Fintype.card n : R)]
    {f : LieSubalgebra R (sl n R)}
    (hf : (TauCeti.diagonalCartan R n).comap (sl n R).incl ≤ f) {S : Finset (n × n)}
    (hbij : Function.Bijective (restrictSupportFunctional f S).kirillovForm) :
    (SimpleGraph.directedEdgeGraph S).Connected :=
  connected_directedEdgeGraph_of_ker_kirillovForm_eq_bot hf
    (LinearMap.ker_eq_bot.mpr hbij.injective)

/-- Simple directed `S` with `S.card + 1 = card n` and trivial Kirillov kernel is a tree. -/
theorem isDirectedTree_of_ker_kirillovForm_eq_bot [NeZero (Fintype.card n : R)]
    {f : LieSubalgebra R (sl n R)}
    (hf : (TauCeti.diagonalCartan R n).comap (sl n R).incl ≤ f)
    {S : Finset (n × n)} (hsimp : SimpleGraph.IsSimpleDirected S)
    (hcard : S.card + 1 = Fintype.card n)
    (hker : LinearMap.ker (restrictSupportFunctional f S).kirillovForm = ⊥) :
    SimpleGraph.IsDirectedTree S :=
  (SimpleGraph.isDirectedTree_iff_connected_and_card_add_one S).mpr
    ⟨hsimp, connected_directedEdgeGraph_of_ker_kirillovForm_eq_bot hf hker, hcard⟩

section WithUnitFunctional
variable (hu : IsUnit (Fintype.card n : R))

/-- If no edge of `S` crosses between `A` and `Aᶜ`, then `F_S([subsetCutDiag hu A, X]) = 0`. -/
theorem supportFunctional_lie_subsetCutDiag_eq_zero {S : Finset (n × n)} {A : Finset n}
    (hA : ∀ p ∈ S, p.1 ∈ A ↔ p.2 ∈ A) (X : sl n R) :
    supportFunctional S ⁅subsetCutDiag hu A, X⁆ = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [val_lie_of_isDiag (subsetCutDiag_isDiag hu A) X p.1 p.2, subsetCutDiag_val_sub_diag]
  have hiff := hA p hp
  by_cases h1 : p.1 ∈ A
  · simp only [h1, hiff.mp h1, ite_true, sub_self, zero_mul]
  · simp only [h1, mt hiff.mpr h1, ite_false, sub_self, zero_mul]

/-- For a directed tree `S` and edge `s ∈ S`, `F_S([edgeCutDiag hu S s, X]) = X.1 s.1 s.2`. -/
theorem supportFunctional_lie_edgeCutDiag {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    {s : n × n} (hs : s ∈ S) (X : sl n R) :
    supportFunctional S ⁅edgeCutDiag hu S s, X⁆ = X.1 s.1 s.2 := by
  rw [supportFunctional_apply, Finset.sum_eq_single s]
  · rw [val_lie_of_isDiag (edgeCutDiag_isDiag hu S s) X s.1 s.2,
      edgeCutDiag_val_sub_diag_self hu hS hs, one_mul]
  · exact fun t ht hne ↦ by rw [val_lie_of_isDiag (edgeCutDiag_isDiag hu S s) X t.1 t.2,
      edgeCutDiag_val_sub_diag_of_ne hu hS hs ht hne, zero_mul]
  · exact fun hnot ↦ absurd hs hnot

/-- For any directed tree `S` and any `X : sl n R`, `F_S([D_S, X]) = F_S(X)`. -/
theorem supportFunctional_lie_principalTreeDiag {S : Finset (n × n)}
    (hS : SimpleGraph.IsDirectedTree S) (X : sl n R) :
    supportFunctional S ⁅principalTreeDiag hu S, X⁆ = supportFunctional S X :=
  Finset.sum_congr rfl fun s hs ↦ by
    rw [val_lie_of_isDiag (principalTreeDiag_isDiag hu S) X s.1 s.2,
      principalTreeDiag_val_sub_diag, hS.treePathWeight_of_mem hs, Int.cast_one, one_mul]

/-- Uniqueness of the principal element for `F_S|_f` on `f ≥ h` with trivial Kirillov kernel. -/
theorem eq_principalTreeDiag_of_ker_kirillovForm_eq_bot {f : LieSubalgebra R (sl n R)}
    (hf : (TauCeti.diagonalCartan R n).comap (sl n R).incl ≤ f)
    {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    (hker : LinearMap.ker (restrictSupportFunctional f S).kirillovForm = ⊥) {D : f}
    (hD : ∀ y : f, restrictSupportFunctional f S ⁅D, y⁆ = restrictSupportFunctional f S y) :
    D = ⟨principalTreeDiag hu S, hf (principalTreeDiag_mem_diagonalCartan hu S)⟩ := by
  let D_S : f := ⟨principalTreeDiag hu S, hf (principalTreeDiag_mem_diagonalCartan hu S)⟩
  have hdiff : D - D_S ∈ LinearMap.ker (restrictSupportFunctional f S).kirillovForm := by
    rw [LinearMap.mem_ker]; ext y
    rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, sub_lie, map_sub, hD y,
      show restrictSupportFunctional f S ⁅D_S, y⁆ = restrictSupportFunctional f S y from
        supportFunctional_lie_principalTreeDiag hu hS y.1, sub_self]
  rw [hker, Submodule.mem_bot] at hdiff; exact sub_eq_zero.mp hdiff

/-- If `⁅D_S, x⁆ = a • x`, `⁅D_S, y⁆ = b • y`, and `a + b - 1` is a unit, then `F_S([x, y]) = 0`. -/
theorem supportFunctional_lie_eq_zero_of_lie_principalTreeDiag_eq_smul
    {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S) {x y : sl n R} {a b : R}
    (hx : ⁅principalTreeDiag hu S, x⁆ = a • x) (hy : ⁅principalTreeDiag hu S, y⁆ = b • y)
    (hab : IsUnit (a + b - 1)) : supportFunctional S ⁅x, y⁆ = 0 := by
  have h1 := supportFunctional_lie_principalTreeDiag hu hS ⁅x, y⁆
  rw [show ⁅principalTreeDiag hu S, ⁅x, y⁆⁆ = (a + b) • ⁅x, y⁆ by
    rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul], map_smul, smul_eq_mul] at h1
  exact hab.mul_right_eq_zero.mp (by linear_combination h1)

/-- Root-space extraction: `[ε_v, [ε_u, y] + [ε_u, [ε_u, y]]] = (-2 * y.1 u v) • E_{uv}`. -/
theorem lie_singletonCutDiag_extract (y : sl n R) {u v : n} (huv : u ≠ v) :
    ⁅subsetCutDiag hu {v},
        ⁅subsetCutDiag hu {u}, y⁆ +
          ⁅subsetCutDiag hu {u}, ⁅subsetCutDiag hu {u}, y⁆⁆⁆ =
      (-(2 : R) * y.1 u v) • single u v huv (1 : R) := by
  ext p q
  rw [val_lie_of_isDiag (subsetCutDiag_isDiag hu {v})]
  change ((subsetCutDiag hu {v}).1 p p - (subsetCutDiag hu {v}).1 q q) *
    (⁅subsetCutDiag hu {u}, y⁆.1 p q + ⁅subsetCutDiag hu {u}, ⁅subsetCutDiag hu {u}, y⁆⁆.1 p q) = _
  simp only [val_lie_of_isDiag (subsetCutDiag_isDiag hu {u}), subsetCutDiag_val_sub_diag,
    Finset.mem_singleton, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_single,
    Matrix.single_apply]
  by_cases hpu : p = u
  · subst hpu; by_cases hqu : q = p
    · subst hqu; simp [huv.symm]
    · by_cases hqv : q = v
      · subst hqv; simp [huv, hqu]; ring
      · simp [huv, hqu, hqv, Ne.symm hqv]
  · by_cases hqu : q = u
    · subst hqu; simp [hpu, Ne.symm hpu]
    · simp [hpu, hqu, Ne.symm hpu]

include hu in
/-- Root-space extraction over commutative rings: `y ∈ f` with `y.1 u v`, `2`, `card n` units
implies `E_{uv} ∈ f`. -/
theorem single_mem_of_diagonalCartan_le_of_isUnit (h2 : IsUnit (2 : R))
    {f : LieSubalgebra R (sl n R)}
    (hf : (TauCeti.diagonalCartan R n).comap (sl n R).incl ≤ f)
    {y : sl n R} (hy : y ∈ f) {u v : n} (huv : u ≠ v) (hyuv : IsUnit (y.1 u v)) :
    single u v huv (1 : R) ∈ f := by
  have hu_m := hf (subsetCutDiag_mem_diagonalCartan hu {u})
  have hv_m := hf (subsetCutDiag_mem_diagonalCartan hu {v})
  have hbr := f.lie_mem hv_m (f.add_mem (f.lie_mem hu_m hy) (f.lie_mem hu_m (f.lie_mem hu_m hy)))
  rw [lie_singletonCutDiag_extract hu y huv] at hbr
  have hc : IsUnit (-(2 : R) * y.1 u v) := h2.neg.mul hyuv
  have hsmul := f.smul_mem (↑(hc.unit⁻¹) : R) hbr
  rwa [smul_smul, hc.val_inv_mul, one_smul] at hsmul

end WithUnitFunctional
end CommRingTheory

/-! ### Field theory: unit-step connectedness and highest-weight transpose exclusion -/

section FieldTheory
variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private lemma dual_eq_zero_of_isDiag_of_single [NeZero (Fintype.card n : K)] [NeZero (2 : K)]
    {f : LieSubalgebra K (sl n K)} (hf : (TauCeti.diagonalCartan K n).comap (sl n K).incl ≤ f)
    (L : Module.Dual K f) (hdiag : ∀ d : f, d.1.1.IsDiag → L d = 0)
    (hsingle : ∀ u v : n, ∀ (huv : u ≠ v) (he : single u v huv (1 : K) ∈ f),
      L ⟨single u v huv (1 : K), he⟩ = 0) (y : f) : L y = 0 := by
  classical
  have hu : IsUnit (Fintype.card n : K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  let d : f := ⟨⟨Matrix.diagonal (Matrix.diag y.1.1), by
      rw [mem_sl_iff, Matrix.trace_diagonal]; exact mem_sl_iff.mp y.1.2⟩,
    hf (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (Matrix.isDiag_diagonal _))⟩
  let g (u v : n) : f := if h : u ≠ v ∧ y.1.1 u v ≠ 0 then
    y.1.1 u v • ⟨single u v h.1 (1 : K),
      single_mem_of_diagonalCartan_le_of_isUnit hu h2 hf y.2 h.1
        (isUnit_iff_ne_zero.mpr h.2)⟩ else 0
  have hy : y = d + ∑ u : n, ∑ v : n, g u v := Subtype.ext <| by
    ext i j
    change y.1.1 i j = d.1.1 i j + (∑ u : n, ∑ v : n, g u v : f).1.1 i j
    simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, d, Matrix.diagonal_apply,
      Matrix.diag_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · by_cases hij : i = j
        · simp [hij, g]
        · by_cases hv : y.1.1 i j = 0 <;> simp [hij, hv, g, val_single]
      · exact fun v _ hvj ↦ by by_cases h : i ≠ v ∧ y.1.1 i v ≠ 0 <;> simp [g, h, val_single, hvj]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    · exact fun u _ hui ↦ Finset.sum_eq_zero fun v _ ↦ by
        by_cases h : u ≠ v ∧ y.1.1 u v ≠ 0 <;> simp [g, h, val_single, hui]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [hy, map_add, hdiag d (Matrix.isDiag_diagonal _), zero_add, map_sum]
  refine Finset.sum_eq_zero fun u _ ↦ by
    rw [map_sum]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    dsimp only [g]; split_ifs with h
    · rw [map_smul, smul_eq_mul, hsingle u v h.1 _, mul_zero]
    · exact map_zero L

/-- If `f ≥ h`, `F` has trivial Kirillov kernel, and `D : f` is a diagonal principal element, then
`unitStepGraph` of the diagonal of `D` is connected. -/
theorem connected_unitStepGraph_of_ker_kirillovForm_eq_bot
    [NeZero (Fintype.card n : K)] [NeZero (2 : K)] {f : LieSubalgebra K (sl n K)}
    (hf : (TauCeti.diagonalCartan K n).comap (sl n K).incl ≤ f)
    {F : Module.Dual K f} (hker : LinearMap.ker F.kirillovForm = ⊥)
    {D : f} (hDdiag : D.1.1.IsDiag) (hD : ∀ y : f, F ⁅D, y⁆ = F y) :
    (SimpleGraph.unitStepGraph fun k ↦ D.1.1 k k).Connected :=
  connected_of_unscaledCutDiag_ker hf hker fun A hA y ↦ by
    let Hf : f := ⟨unscaledCutDiag A,
      hf (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (Matrix.isDiag_diagonal _))⟩
    rw [← Module.Dual.kirillovForm_apply]
    refine dual_eq_zero_of_isDiag_of_single hf (F.kirillovForm Hf) (fun d hd ↦ ?_)
      (fun a b hab he ↦ ?_) y
    · rw [Module.Dual.kirillovForm_apply, show ⁅Hf, d⁆ = 0 from Subtype.ext (Subtype.ext
        (TauCeti.lie_eq_zero_of_isDiag (Matrix.isDiag_diagonal _) hd)), map_zero]
    · rw [Module.Dual.kirillovForm_apply]
      set e : f := ⟨single a b hab (1 : K), he⟩
      have hHe : ⁅Hf, e⁆ = ((unscaledCutDiag (R := K) A).1 a a -
          (unscaledCutDiag (R := K) A).1 b b) • e :=
        Subtype.ext (lie_single_of_isDiag (Matrix.isDiag_diagonal _) hab (1 : K))
      rw [hHe, map_smul, smul_eq_mul]
      by_cases hiff : a ∈ A ↔ b ∈ A
      · rw [unscaledCutDiag_val_sub_diag]
        by_cases ha : a ∈ A
        · simp only [ha, hiff.mp ha, ite_true, sub_self, zero_mul]
        · simp only [ha, mt hiff.mpr ha, ite_false, sub_self, zero_mul]
      · have hne1 : D.1.1 a a - D.1.1 b b ≠ 1 := fun h1 ↦ hiff (hA a b ⟨hab, Or.inl h1⟩)
        have hFe := hD e
        rw [show ⁅D, e⁆ = (D.1.1 a a - D.1.1 b b) • e from
          Subtype.ext (lie_single_of_isDiag hDdiag hab (1 : K)), map_smul, smul_eq_mul] at hFe
        have hz : (D.1.1 a a - D.1.1 b b - 1) * F e = 0 := by linear_combination hFe
        rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne1), mul_zero]

/-- In characteristic zero, diagonal differences of a diagonal principal element form `[-d, d]`. -/
theorem exists_int_interval_of_ker_kirillovForm_eq_bot [CharZero K] [Nonempty n]
    {f : LieSubalgebra K (sl n K)} (hf : (TauCeti.diagonalCartan K n).comap (sl n K).incl ≤ f)
    {F : Module.Dual K f} (hker : LinearMap.ker F.kirillovForm = ⊥)
    {D : f} (hDdiag : D.1.1.IsDiag) (hD : ∀ y : f, F ⁅D, y⁆ = F y) :
    ∃ d : ℤ, 0 ≤ d ∧ ∀ k : ℤ, (∃ i j : n, (k : K) = D.1.1 i i - D.1.1 j j) ↔ -d ≤ k ∧ k ≤ d := by
  have _ : NeZero (Fintype.card n : K) := ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  exact SimpleGraph.exists_int_interval_of_connected_unitStepGraph
    (connected_unitStepGraph_of_ker_kirillovForm_eq_bot hf hker hDdiag hD)

/-- **Highest-weight transpose exclusion**: if `f ≥ h` over a characteristic-zero field has trivial
Kirillov kernel for a directed tree `S` and `i ≠ j` maximizes `treePathWeight`, `E_{ji} ∉ f`. -/
theorem single_symm_not_mem_of_forall_treePathWeight_le [CharZero K]
    {f : LieSubalgebra K (sl n K)} (hf : (TauCeti.diagonalCartan K n).comap (sl n K).incl ≤ f)
    {S : Finset (n × n)} (hS : SimpleGraph.IsDirectedTree S)
    (hker : LinearMap.ker (restrictSupportFunctional f S).kirillovForm = ⊥)
    {i j : n} (h : i ≠ j)
    (hmax : ∀ u v : n, ∀ (huv : u ≠ v), single u v huv (1 : K) ∈ f →
      SimpleGraph.treePathWeight S u v ≤ SimpleGraph.treePathWeight S i j) :
    single j i h.symm (1 : K) ∉ f := by
  have _ : Nonempty n := hS.connected.nonempty
  have _ : NeZero (Fintype.card n : K) := ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  have hu : IsUnit (Fintype.card n : K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr two_ne_zero
  have hne : SimpleGraph.treePathWeight S i j ≠ -1 := fun hneg ↦ by
    let H : f := ⟨singleSubSingle i j (1 : K), hf <| (TauCeti.diagonalCartan K n).sub_mem
      (TauCeti.single_self_mem_diagonalCartan i 1) (TauCeti.single_self_mem_diagonalCartan j 1)⟩
    have hH_ker : H ∈ LinearMap.ker (restrictSupportFunctional f S).kirillovForm := by
      rw [LinearMap.mem_ker]; ext y
      rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, restrictSupportFunctional_apply]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      by_cases hval : (⁅H, y⁆ : f).1.1 s.1 s.2 = 0
      · exact hval
      · have := hmax s.1 s.2 (hS.fst_ne_snd hs) <|
          single_mem_of_diagonalCartan_le_of_isUnit hu h2 hf
            (⁅H, y⁆ : f).2 (hS.fst_ne_snd hs) (isUnit_iff_ne_zero.mpr hval)
        have := hS.treePathWeight_of_mem hs; omega
    rw [hker, Submodule.mem_bot] at hH_ker
    have hev : (singleSubSingle i j (1 : K)).1 i i = 0 := congr_arg (fun z : f ↦ z.1.1 i i) hH_ker
    simp [val_singleSubSingle, h.symm] at hev
  intro hji_mem
  have hji_eig := lie_principalTreeDiag_single hu S h.symm (1 : K)
  have hmem_ker : (⟨single j i h.symm (1 : K), hji_mem⟩ : f) ∈
      LinearMap.ker (restrictSupportFunctional f S).kirillovForm := by
    rw [LinearMap.mem_ker]; ext y; rw [LinearMap.zero_apply]
    refine dual_eq_zero_of_isDiag_of_single hf
      ((restrictSupportFunctional f S).kirillovForm ⟨single j i h.symm (1 : K), hji_mem⟩)
      (fun d hd ↦ ?_) (fun u v huv he ↦ ?_) y
    · rw [Module.Dual.kirillovForm_apply, restrictSupportFunctional_apply,
        LieSubalgebra.coe_bracket]
      refine supportFunctional_lie_eq_zero_of_lie_principalTreeDiag_eq_smul hu hS hji_eig (b := 0)
        (by rw [zero_smul]; exact Subtype.ext (TauCeti.lie_eq_zero_of_isDiag
          (principalTreeDiag_isDiag hu S) hd)) ?_
      rw [isUnit_iff_ne_zero, add_zero, SimpleGraph.treePathWeight_swap S i j, Int.cast_neg]
      exact fun heq ↦ hne (Int.cast_injective (α := K) (by linear_combination -heq))
    · rw [Module.Dual.kirillovForm_apply, restrictSupportFunctional_apply,
        LieSubalgebra.coe_bracket]
      refine supportFunctional_lie_eq_zero_of_lie_principalTreeDiag_eq_smul hu hS hji_eig
        (lie_principalTreeDiag_single hu S huv (1 : K)) ?_
      rw [isUnit_iff_ne_zero, SimpleGraph.treePathWeight_swap S i j]
      have := hmax u v huv he
      exact_mod_cast (by omega :
        -SimpleGraph.treePathWeight S i j + SimpleGraph.treePathWeight S u v - 1 ≠ 0)
  rw [hker, Submodule.mem_bot] at hmem_ker
  have hev : (single j i h.symm (1 : K)).1 j i = 0 := congr_arg (fun z : f ↦ z.1.1 j i) hmem_ker
  simp [val_single] at hev

end FieldTheory
end LieAlgebra.SpecialLinear

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

namespace SimpleGraph

/-- Positive witness on `Fin 3`: the directed path `{(0, 1), (1, 2)}` is a directed tree. -/
theorem isDirectedTree_path_fin_three :
    IsDirectedTree ({((0 : Fin 3), (1 : Fin 3)), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  let S : Finset (Fin 3 × Fin 3) := {((0 : Fin 3), (1 : Fin 3)), (1, 2)}
  rw [isDirectedTree_iff_connected_and_card_add_one]
  refine ⟨⟨by decide, by decide⟩, Connected.mk fun u v ↦ ?_, by decide⟩
  have hreach (x : Fin 3) : (directedEdgeGraph S).Reachable 1 x := by
    fin_cases x
    · exact Adj.reachable (show (directedEdgeGraph S).Adj 1 0 from ⟨by decide, Or.inr (by decide)⟩)
    · exact Reachable.refl _
    · exact Adj.reachable (show (directedEdgeGraph S).Adj 1 2 from ⟨by decide, Or.inl (by decide)⟩)
  exact (hreach u).symm.trans (hreach v)

/-- On `{(0, 1), (1, 2)}` on `Fin 3`, `treePathWeight S 0 2 = 2`. -/
theorem treePathWeight_path_fin_three :
    treePathWeight ({((0 : Fin 3), (1 : Fin 3)), (1, 2)} : Finset (Fin 3 × Fin 3)) 0 2 = 2 := by
  have hf : ∀ s ∈ ({((0 : Fin 3), (1 : Fin 3)), (1, 2)} : Finset (Fin 3 × Fin 3)),
      (-(s.1 : ℤ)) - (-(s.2 : ℤ)) = 1 := by decide
  rw [isDirectedTree_path_fin_three.treePathWeight_eq_sub_of_forall_mem
    (fun k : Fin 3 ↦ -(k : ℤ)) hf]; norm_num

/-- Negative witness on `Fin 3`: the empty directed edge set is not a directed tree. -/
theorem not_isDirectedTree_empty_fin_three : ¬ IsDirectedTree (∅ : Finset (Fin 3 × Fin 3)) :=
  fun h ↦ by have hc := h.card_add_one_eq_card; simp at hc

/-- Negative witness on `Fin 3`: the 3-cycle `{(0, 1), (1, 2), (2, 0)}` is not a directed tree. -/
theorem not_isDirectedTree_triangle_fin_three :
    ¬ IsDirectedTree ({((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)) :=
  fun h ↦ by have hc := h.card_add_one_eq_card; revert hc; decide

/-- Negative witness on `Fin 2`: anti-parallel edges `{(0, 1), (1, 0)}` fail `IsSimpleDirected`. -/
theorem not_isSimpleDirected_antiparallel_fin_two :
    ¬ IsSimpleDirected ({((0 : Fin 2), (1 : Fin 2)), (1, 0)} : Finset (Fin 2 × Fin 2)) :=
  fun h ↦ h.swap_not_mem (p := (0, 1)) (by decide) (by decide)

/-- Positive witness for `unitStepGraph` on `Fin 3` over `ℚ`: `i ↦ (i : ℚ)` is connected. -/
theorem connected_unitStepGraph_fin_three :
    (unitStepGraph (fun i : Fin 3 ↦ (i : ℚ))).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hreach (x : Fin 3) : (unitStepGraph (fun i : Fin 3 ↦ (i : ℚ))).Reachable 1 x := by
    fin_cases x
    · exact Adj.reachable (show (unitStepGraph _).Adj 1 0 from ⟨by decide, Or.inl (by norm_num)⟩)
    · exact Reachable.refl _
    · exact Adj.reachable (show (unitStepGraph _).Adj 1 2 from ⟨by decide, Or.inr (by norm_num)⟩)
  exact (hreach u).symm.trans (hreach v)

/-- Negative witness for `unitStepGraph` on `Fin 3` over `ℚ`: the zero map is disconnected. -/
theorem not_connected_unitStepGraph_zero_fin_three :
    ¬ (unitStepGraph (fun _ : Fin 3 ↦ (0 : ℚ))).Connected := fun h ↦ by
  obtain ⟨p⟩ := h 0 1
  cases p with | cons hadj _ => rcases hadj.2 with h1 | h1 <;> norm_num at h1

end SimpleGraph

namespace LieAlgebra.SpecialLinear

/-- Positive witness on `sl (Fin 3) ℚ`: `{(0, 1), (1, 2)}` has `D_S` acting with weight `2`. -/
theorem principalTreeDiag_path_fin_three_witness :
    let S : Finset (Fin 3 × Fin 3) := {((0 : Fin 3), (1 : Fin 3)), (1, 2)}
    let hu : IsUnit (Fintype.card (Fin 3) : ℚ) := by norm_num
    ⁅principalTreeDiag hu S, single (0 : Fin 3) 2 (by decide) (1 : ℚ)⁆ =
      (2 : ℚ) • single (0 : Fin 3) 2 (by decide) (1 : ℚ) := by
  intro S hu; rw [lie_principalTreeDiag_single hu S (by decide) 1,
    SimpleGraph.treePathWeight_path_fin_three]; norm_num

end LieAlgebra.SpecialLinear
end Witnesses
