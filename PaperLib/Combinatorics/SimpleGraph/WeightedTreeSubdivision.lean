module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian

/-!
# Rooted Edge-Weighted Subdivisions of Trees

This module defines the rooted edge-weighted subdivision `SimpleGraph.IsTree.rootedWeightedSubdiv`
of a tree `(T, hT)` rooted at `r : I` with positive integer edge lengths
`len : {c : I // c ≠ r} → ℕ`,
replacing each parent–child edge `s(hT.treeParent r c.1, c.1)` by a path of `len c` edges, and
establishes its structural and metric properties under standard Lean axioms:

1. **Adjacency and treehood**:
   `SimpleGraph.RootedEdgeSubdivVert`, `SimpleGraph.IsTree.rootedWeightedSubdiv`, its `@[simp]`
   adjacency characterizations, `SimpleGraph.IsTree.isTree_rootedWeightedSubdiv`, and
   `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_treeParent`.
2. **Path preservation and ancestor-chain distance sums**:
   `SimpleGraph.IsTree.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem` and
   `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_inl_of_mem_uniquePath`.
3. **Exponential weights (`len c := 2 ^ (T.dist r (hT.treeParent r c.1))`)**:
   `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_root_inl` and
   `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_inl_inl`.
4. **Concrete witnesses**:
   exact distances in weighted subdivisions of `pathGraph 3`, plus a length-`1` tree isomorphism
   witness `rootedWeightedSubdivOneIso`.

## Main declarations

* `SimpleGraph.RootedEdgeSubdivVert`, `SimpleGraph.IsTree.rootedWeightedSubdiv`
* `SimpleGraph.IsTree.isTree_rootedWeightedSubdiv`
* `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_treeParent`
* `SimpleGraph.IsTree.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem`
* `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_inl_of_mem_uniquePath`
* `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_root_inl`
* `SimpleGraph.IsTree.dist_rootedWeightedSubdiv_inl_inl`
* `SimpleGraph.IsTree.rootedWeightedSubdivOneIso`,
  `SimpleGraph.dist_weightedSubdiv_pathGraph_three`
-/

public section

open Finset Function

universe u v

namespace SimpleGraph

section WeightedSubdiv

variable {I : Type v}

/-- Vertex type of the rooted edge-weighted subdivision of a tree rooted at `r : I` with positive
edge lengths `len : {c : I // c ≠ r} → ℕ`. -/
abbrev RootedEdgeSubdivVert (r : I) (len : {c : I // c ≠ r} → ℕ) : Type v :=
  I ⊕ Σ c : {c : I // c ≠ r}, Fin (len c - 1)

/-- The *rooted edge-weighted subdivision* of a tree `(T, hT)` rooted at `r : I` with edge
lengths `len c ≥ 1`, obtained by replacing each parent–child edge `s(hT.treeParent r c.1, c.1)`
with a path of length `len c`. -/
def IsTree.rootedWeightedSubdiv {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (_hlen : ∀ c, 1 ≤ len c) :
    SimpleGraph (RootedEdgeSubdivVert r len) where
  Adj
    | .inl x, .inl y =>
      ∃ c : {c : I // c ≠ r}, len c = 1 ∧
        ((x = hT.treeParent r c.1 ∧ y = c.1) ∨ (y = hT.treeParent r c.1 ∧ x = c.1))
    | .inl x, .inr p =>
      (x = hT.treeParent r p.1.1 ∧ p.2.1 = 0) ∨ (x = p.1.1 ∧ p.2.1 + 2 = len p.1)
    | .inr p, .inl y =>
      (y = hT.treeParent r p.1.1 ∧ p.2.1 = 0) ∨ (y = p.1.1 ∧ p.2.1 + 2 = len p.1)
    | .inr p, .inr q =>
      p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)
  symm := ⟨fun x y h ↦ by
    rcases x with x | p <;> rcases y with y | q
    · rcases h with ⟨c, hc, hxy | hyx⟩
      · exact ⟨c, hc, Or.inr hxy⟩
      · exact ⟨c, hc, Or.inl hyx⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | p
    · rcases h with ⟨c, _, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩
      · exact (hT.adj_treeParent c.2).ne (hx1.symm.trans hx2)
      · exact (hT.adj_treeParent c.2).ne (hx1.symm.trans hx2)
    · rcases h with ⟨_, h1 | h1⟩ <;> omega⟩

@[simp, grind =]
theorem IsTree.rootedWeightedSubdiv_adj_inl_inl {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (x y : I) :
    (hT.rootedWeightedSubdiv r len hlen).Adj (.inl x) (.inl y) ↔
      ∃ c : {c : I // c ≠ r}, len c = 1 ∧
        ((x = hT.treeParent r c.1 ∧ y = c.1) ∨ (y = hT.treeParent r c.1 ∧ x = c.1)) := by
  unfold IsTree.rootedWeightedSubdiv
  rfl

@[simp, grind =]
theorem IsTree.rootedWeightedSubdiv_adj_inl_inr {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (x : I)
    (p : Σ c : {c : I // c ≠ r}, Fin (len c - 1)) :
    (hT.rootedWeightedSubdiv r len hlen).Adj (.inl x) (.inr p) ↔
      (x = hT.treeParent r p.1.1 ∧ p.2.1 = 0) ∨ (x = p.1.1 ∧ p.2.1 + 2 = len p.1) := by
  unfold IsTree.rootedWeightedSubdiv
  rfl

@[simp, grind =]
theorem IsTree.rootedWeightedSubdiv_adj_inr_inl {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c)
    (p : Σ c : {c : I // c ≠ r}, Fin (len c - 1)) (y : I) :
    (hT.rootedWeightedSubdiv r len hlen).Adj (.inr p) (.inl y) ↔
      (y = hT.treeParent r p.1.1 ∧ p.2.1 = 0) ∨ (y = p.1.1 ∧ p.2.1 + 2 = len p.1) := by
  unfold IsTree.rootedWeightedSubdiv
  rfl

@[simp, grind =]
theorem IsTree.rootedWeightedSubdiv_adj_inr_inr {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c)
    (p q : Σ c : {c : I // c ≠ r}, Fin (len c - 1)) :
    (hT.rootedWeightedSubdiv r len hlen).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) := by
  unfold IsTree.rootedWeightedSubdiv
  rfl

private noncomputable def subdivPrefixWalk {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    ∀ (n : ℕ) (hn : n < len c - 1),
      (hT.rootedWeightedSubdiv r len hlen).Walk
        (.inl (hT.treeParent r c.1)) (.inr ⟨c, ⟨n, hn⟩⟩)
  | 0, _ => Walk.cons (by simp) .nil
  | n + 1, hn =>
    (subdivPrefixWalk hT r len hlen c n (by omega)).concat (by simp)

private lemma subdivPrefixWalk_length {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    ∀ (n : ℕ) (hn : n < len c - 1), (subdivPrefixWalk hT r len hlen c n hn).length = n + 1
  | 0, _ => rfl
  | n + 1, hn => by
    simp [subdivPrefixWalk, subdivPrefixWalk_length hT r len hlen c n (by omega)]

private lemma mem_support_subdivPrefixWalk {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    ∀ (n : ℕ) (hn : n < len c - 1) (z : RootedEdgeSubdivVert r len),
      z ∈ (subdivPrefixWalk hT r len hlen c n hn).support →
        z = .inl (hT.treeParent r c.1) ∨ ∃ j : Fin (len c - 1), z = .inr ⟨c, j⟩ ∧ j.1 ≤ n
  | 0, hn, z, hz => by
    simp only [subdivPrefixWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, hn⟩, rfl, le_rfl⟩
  | n + 1, hn, z, hz => by
    simp only [subdivPrefixWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · rcases mem_support_subdivPrefixWalk hT r len hlen c n (by omega) z hz' with
        rfl | ⟨j, rfl, hj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl, by omega⟩
    · exact Or.inr ⟨⟨n + 1, hn⟩, rfl, le_rfl⟩

private lemma subdivPrefixWalk_nodup {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    ∀ (n : ℕ) (hn : n < len c - 1), (subdivPrefixWalk hT r len hlen c n hn).support.Nodup
  | 0, _ => by simp [subdivPrefixWalk]
  | n + 1, hn => by
    rw [subdivPrefixWalk, Walk.support_concat, ← List.concat_eq_append]
    refine (subdivPrefixWalk_nodup hT r len hlen c n (by omega)).concat fun hmem ↦ ?_
    rcases mem_support_subdivPrefixWalk hT r len hlen c n (by omega) _ hmem with
      h1 | ⟨j, h2, hj⟩
    · cases h1
    · have h3 := congrArg (fun p : Σ d : {d : I // d ≠ r}, Fin (len d - 1) ↦ p.2.1)
        (Sum.inr.inj h2)
      dsimp only at h3
      omega

private noncomputable def subdivEdgeWalk {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    (hT.rootedWeightedSubdiv r len hlen).Walk (.inl (hT.treeParent r c.1)) (.inl c.1) :=
  if h1 : len c = 1 then
    Walk.cons ((hT.rootedWeightedSubdiv_adj_inl_inl r len hlen _ _).mpr
      ⟨c, h1, Or.inl ⟨rfl, rfl⟩⟩) .nil
  else
    have hc2 : 2 ≤ len c := by have := hlen c; omega
    (subdivPrefixWalk hT r len hlen c (len c - 2) (by omega)).concat
      ((hT.rootedWeightedSubdiv_adj_inr_inl r len hlen _ _).mpr (Or.inr ⟨rfl, by dsimp; omega⟩))

private lemma subdivEdgeWalk_length {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    (subdivEdgeWalk hT r len hlen c).length = len c := by
  dsimp only [subdivEdgeWalk]
  split_ifs with h1
  · simp [h1]
  · have hc2 : 2 ≤ len c := by have := hlen c; omega
    rw [Walk.length_concat, subdivPrefixWalk_length]
    omega

private lemma mem_support_subdivEdgeWalk {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r})
    {z : RootedEdgeSubdivVert r len} (hz : z ∈ (subdivEdgeWalk hT r len hlen c).support) :
    z = .inl (hT.treeParent r c.1) ∨ z = .inl c.1 ∨
      ∃ j : Fin (len c - 1), z = .inr ⟨c, j⟩ := by
  dsimp only [subdivEdgeWalk] at hz
  split_ifs at hz with h1
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · have hc2 : 2 ≤ len c := by have := hlen c; omega
      rcases mem_support_subdivPrefixWalk hT r len hlen c (len c - 2) (by omega) z hz' with
        rfl | ⟨j, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inl rfl)

private lemma subdivEdgeWalk_isPath {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    (subdivEdgeWalk hT r len hlen c).IsPath := by
  rw [Walk.isPath_def]
  dsimp only [subdivEdgeWalk]
  split_ifs with h1
  · simp [(hT.adj_treeParent c.2).ne]
  · have hc2 : 2 ≤ len c := by have := hlen c; omega
    rw [Walk.support_concat, ← List.concat_eq_append]
    refine (subdivPrefixWalk_nodup hT r len hlen c (len c - 2) (by omega)).concat fun hmem ↦ ?_
    rcases mem_support_subdivPrefixWalk hT r len hlen c (len c - 2) (by omega) _ hmem with
      hpar | ⟨_, hcontra, _⟩
    · exact (hT.adj_treeParent c.2).ne (Sum.inl.inj hpar).symm
    · cases hcontra

private lemma walk_invariant_of_deleteEdges {W : Type*} {G : SimpleGraph W} {P : W → Prop}
    {e : Sym2 W} (hstep : ∀ x y, (G.deleteEdges {e}).Adj x y → (P x ↔ P y)) :
    ∀ {x y}, (G.deleteEdges {e}).Walk x y → (P x ↔ P y)
  | _, _, .nil => Iff.rfl
  | _, _, .cons huw q => (hstep _ _ huw).trans (walk_invariant_of_deleteEdges hstep q)

private lemma treeParent_notMem_sector {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    {c : I} (hc : c ≠ r) : hT.treeParent r c ∉ hT.sector r c :=
  hT.notMem_sector_of_isChild (hT.isChild_treeParent hc)

private lemma sector_treeParent_iff_of_ne {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    {c c' : I} (hc' : c' ≠ r) (hne : c' ≠ c) :
    hT.treeParent r c' ∈ hT.sector r c ↔ c' ∈ hT.sector r c := by
  rw [hT.mem_sector_iff, hT.mem_sector_iff, hT.isAncestor_iff_eq_or_isAncestor_treeParent hc']
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hne.symm⟩

private lemma isBridge_subdiv_inl_inl {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c)
    (c : {c : I // c ≠ r}) (hc1 : len c = 1) :
    (hT.rootedWeightedSubdiv r len hlen).IsBridge s(.inl (hT.treeParent r c.1), .inl c.1) := by
  refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
  let P : RootedEdgeSubdivVert r len → Prop
    | .inl x => x ∈ hT.sector r c.1
    | .inr p => p.1.1 ∈ hT.sector r c.1
  have hinv := walk_invariant_of_deleteEdges (P := P)
    (e := s(.inl (hT.treeParent r c.1), .inl c.1)) (fun u v huv ↦ ?_) q
  · dsimp only [P] at hinv
    exact treeParent_notMem_sector hT r c.2 (hinv.mpr (hT.self_mem_sector r c.1))
  · obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huv
    rcases u with x | ⟨c₁, i₁⟩ <;> rcases v with y | ⟨c₂, i₂⟩
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inl] at hadj
      rcases hadj with ⟨d, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hdc : d ≠ c := by rintro rfl; exact hne rfl
        exact sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))
      · have hdc : d ≠ c := by rintro rfl; exact hne Sym2.eq_swap
        exact (sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))).symm
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inr] at hadj
      have hdc : c₂ ≠ c := by
        rintro rfl
        have hi := i₂.2
        omega
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact sector_treeParent_iff_of_ne hT r c₂.2 (fun h ↦ hdc (Subtype.ext h))
      · exact Iff.rfl
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inl] at hadj
      have hdc : c₁ ≠ c := by
        rintro rfl
        have hi := i₁.2
        omega
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (sector_treeParent_iff_of_ne hT r c₁.2 (fun h ↦ hdc (Subtype.ext h))).symm
      · exact Iff.rfl
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inr] at hadj
      obtain ⟨hce, _⟩ := hadj
      dsimp only [P] at *
      rw [hce]

private lemma isBridge_subdiv_inl_inr_zero {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c)
    (c : {c : I // c ≠ r}) (i : Fin (len c - 1)) (hi0 : i.1 = 0) :
    (hT.rootedWeightedSubdiv r len hlen).IsBridge
      s(.inl (hT.treeParent r c.1), .inr ⟨c, i⟩) := by
  refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
  let P : RootedEdgeSubdivVert r len → Prop
    | .inl x => x ∈ hT.sector r c.1
    | .inr p => p.1 = c ∨ p.1.1 ∈ hT.sector r c.1
  have hinv := walk_invariant_of_deleteEdges (P := P)
    (e := s(.inl (hT.treeParent r c.1), .inr ⟨c, i⟩)) (fun u v huv ↦ ?_) q
  · dsimp only [P] at hinv
    exact treeParent_notMem_sector hT r c.2 (hinv.mpr (Or.inl rfl))
  · obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huv
    rcases u with x | ⟨c₁, i₁⟩ <;> rcases v with y | ⟨c₂, i₂⟩
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inl] at hadj
      rcases hadj with ⟨d, hd1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hdc : d ≠ c := by
          rintro rfl
          have hi := i.2
          omega
        exact sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))
      · have hdc : d ≠ c := by
          rintro rfl
          have hi := i.2
          omega
        exact (sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))).symm
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inr] at hadj
      by_cases hcc : c₂ = c
      · subst hcc
        rcases hadj with ⟨rfl, hi20⟩ | ⟨rfl, _⟩
        · obtain rfl : i₂ = i := Fin.ext (hi20.trans hi0.symm)
          exact False.elim (hne rfl)
        · exact iff_of_true (hT.self_mem_sector r c₂.1) (Or.inl rfl)
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · dsimp only [P]
          simp only [hcc, false_or]
          exact sector_treeParent_iff_of_ne hT r c₂.2 (fun h ↦ hcc (Subtype.ext h))
        · dsimp only [P]
          simp only [hcc, false_or]
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inl] at hadj
      by_cases hcc : c₁ = c
      · subst hcc
        rcases hadj with ⟨rfl, hi10⟩ | ⟨rfl, _⟩
        · obtain rfl : i₁ = i := Fin.ext (hi10.trans hi0.symm)
          exact False.elim (hne Sym2.eq_swap)
        · exact iff_of_true (Or.inl rfl) (hT.self_mem_sector r c₁.1)
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · dsimp only [P]
          simp only [hcc, false_or]
          exact (sector_treeParent_iff_of_ne hT r c₁.2 (fun h ↦ hcc (Subtype.ext h))).symm
        · dsimp only [P]
          simp only [hcc, false_or]
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inr] at hadj
      obtain ⟨hce, _⟩ := hadj
      dsimp only [P] at *
      rw [hce]

private lemma isBridge_subdiv_inr_inl_last {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c)
    (c : {c : I // c ≠ r}) (i : Fin (len c - 1)) (hilast : i.1 + 2 = len c) :
    (hT.rootedWeightedSubdiv r len hlen).IsBridge s(.inr ⟨c, i⟩, .inl c.1) := by
  refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
  let P : RootedEdgeSubdivVert r len → Prop
    | .inl x => x ∈ hT.sector r c.1
    | .inr p => p.1 ≠ c ∧ p.1.1 ∈ hT.sector r c.1
  have hinv := walk_invariant_of_deleteEdges (P := P)
    (e := s(.inr ⟨c, i⟩, .inl c.1)) (fun u v huv ↦ ?_) q
  · dsimp only [P] at hinv
    have hcmem : P (.inr ⟨c, i⟩) := hinv.mpr (hT.self_mem_sector r c.1)
    exact hcmem.1 rfl
  · obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huv
    rcases u with x | ⟨c₁, i₁⟩ <;> rcases v with y | ⟨c₂, i₂⟩
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inl] at hadj
      rcases hadj with ⟨d, hd1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hdc : d ≠ c := by
          rintro rfl
          have hi := i.2
          omega
        exact sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))
      · have hdc : d ≠ c := by
          rintro rfl
          have hi := i.2
          omega
        exact (sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))).symm
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inr] at hadj
      by_cases hcc : c₂ = c
      · subst hcc
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, hi2l⟩
        · exact iff_of_false (treeParent_notMem_sector hT r c₂.2) (fun h ↦ h.1 rfl)
        · obtain rfl : i₂ = i := Fin.ext (by omega)
          exact False.elim (hne Sym2.eq_swap)
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · dsimp only [P]
          simp only [ne_eq, hcc, not_false_eq_true, true_and]
          exact sector_treeParent_iff_of_ne hT r c₂.2 (fun h ↦ hcc (Subtype.ext h))
        · dsimp only [P]
          simp only [ne_eq, hcc, not_false_eq_true, true_and]
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inl] at hadj
      by_cases hcc : c₁ = c
      · subst hcc
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, hi1l⟩
        · exact iff_of_false (fun h ↦ h.1 rfl) (treeParent_notMem_sector hT r c₁.2)
        · obtain rfl : i₁ = i := Fin.ext (by omega)
          exact False.elim (hne rfl)
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · dsimp only [P]
          simp only [ne_eq, hcc, not_false_eq_true, true_and]
          exact (sector_treeParent_iff_of_ne hT r c₁.2 (fun h ↦ hcc (Subtype.ext h))).symm
        · dsimp only [P]
          simp only [ne_eq, hcc, not_false_eq_true, true_and]
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inr] at hadj
      obtain ⟨hce, _⟩ := hadj
      dsimp only [P] at *
      rw [hce]

private lemma isBridge_subdiv_inr_inr_succ {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c)
    (c : {c : I // c ≠ r}) (i j : Fin (len c - 1)) (hij : i.1 + 1 = j.1) :
    (hT.rootedWeightedSubdiv r len hlen).IsBridge s(.inr ⟨c, i⟩, .inr ⟨c, j⟩) := by
  classical
  refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
  let P : RootedEdgeSubdivVert r len → Prop
    | .inl x => x ∈ hT.sector r c.1
    | .inr p => if p.1 = c then j.1 ≤ p.2.1 else p.1.1 ∈ hT.sector r c.1
  have hinv := walk_invariant_of_deleteEdges (P := P)
    (e := s(.inr ⟨c, i⟩, .inr ⟨c, j⟩)) (fun u v huv ↦ ?_) q
  · dsimp only [P] at hinv
    simp only [↓reduceIte, le_refl, iff_true] at hinv
    omega
  · obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huv
    rcases u with x | ⟨c₁, i₁⟩ <;> rcases v with y | ⟨c₂, i₂⟩
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inl] at hadj
      rcases hadj with ⟨d, hd1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hdc : d ≠ c := by
          rintro rfl
          have hj := j.2
          omega
        exact sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))
      · have hdc : d ≠ c := by
          rintro rfl
          have hj := j.2
          omega
        exact (sector_treeParent_iff_of_ne hT r d.2 (fun h ↦ hdc (Subtype.ext h))).symm
    · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inr] at hadj
      by_cases hcc : c₂ = c
      · subst hcc
        rcases hadj with ⟨rfl, hi0⟩ | ⟨rfl, hil⟩
        · dsimp only [P]
          simp only [↓reduceIte]
          exact iff_of_false (treeParent_notMem_sector hT r c₂.2) (by omega)
        · dsimp only [P]
          simp only [↓reduceIte]
          have hjlt : j.1 ≤ i₂.1 := by have := j.2; omega
          exact iff_of_true (hT.self_mem_sector r c₂.1) hjlt
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · dsimp only [P]
          simp only [hcc, ↓reduceIte]
          exact sector_treeParent_iff_of_ne hT r c₂.2 (fun h ↦ hcc (Subtype.ext h))
        · dsimp only [P]
          simp only [hcc, ↓reduceIte]
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inl] at hadj
      by_cases hcc : c₁ = c
      · subst hcc
        rcases hadj with ⟨rfl, hi0⟩ | ⟨rfl, hil⟩
        · dsimp only [P]
          simp only [↓reduceIte]
          exact iff_of_false (by omega) (treeParent_notMem_sector hT r c₁.2)
        · dsimp only [P]
          simp only [↓reduceIte]
          have hjlt : j.1 ≤ i₁.1 := by have := j.2; omega
          exact iff_of_true hjlt (hT.self_mem_sector r c₁.1)
      · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · dsimp only [P]
          simp only [hcc, ↓reduceIte]
          exact (sector_treeParent_iff_of_ne hT r c₁.2 (fun h ↦ hcc (Subtype.ext h))).symm
        · dsimp only [P]
          simp only [hcc, ↓reduceIte]
    · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inr] at hadj
      obtain ⟨hce, hstep⟩ := hadj
      subst hce
      by_cases hcc : c₁ = c
      · subst hcc
        dsimp only [P]
        simp only [↓reduceIte]
        rcases hstep with hstep | hstep
        · constructor <;> intro hle
          · omega
          · by_cases hi1 : i₁.1 < j.1
            · obtain rfl : i₁ = i := Fin.ext (by omega)
              obtain rfl : i₂ = j := Fin.ext (by omega)
              exact False.elim (hne rfl)
            · omega
        · constructor <;> intro hle
          · by_cases hi2 : i₂.1 < j.1
            · obtain rfl : i₁ = j := Fin.ext (by omega)
              obtain rfl : i₂ = i := Fin.ext (by omega)
              exact False.elim (hne Sym2.eq_swap)
            · omega
          · omega
      · dsimp only [P]
        simp only [hcc, ↓reduceIte]

private lemma reachable_inl_of_walk {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c)
    (hinl_adj : ∀ {u v : I}, T.Adj u v →
      (hT.rootedWeightedSubdiv r len hlen).Reachable (.inl u) (.inl v))
    {a b : I} (p : T.Walk a b) :
    (hT.rootedWeightedSubdiv r len hlen).Reachable (.inl a) (.inl b) := by
  induction p with
  | nil => exact .refl _
  | cons hadj _ ih => exact (hinl_adj hadj).trans ih

/-- Every rooted edge-weighted subdivision of a tree is a tree. -/
theorem IsTree.isTree_rootedWeightedSubdiv {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) :
    (hT.rootedWeightedSubdiv r len hlen).IsTree := by
  let T' := hT.rootedWeightedSubdiv r len hlen
  have hinl_adj : ∀ {u v : I}, T.Adj u v → T'.Reachable (.inl u) (.inl v) := by
    intro u v huv
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp huv with hchild | hchild
    · have hvr : v ≠ r := hchild.ne_root
      have hp : hT.treeParent r v = u := hT.isAncestor_treeParent_of_isChild hchild
      exact ⟨hp ▸ subdivEdgeWalk hT r len hlen ⟨v, hvr⟩⟩
    · have hur : u ≠ r := hchild.ne_root
      have hp : hT.treeParent r u = v := hT.isAncestor_treeParent_of_isChild hchild
      exact ⟨(hp ▸ subdivEdgeWalk hT r len hlen ⟨u, hur⟩).reverse⟩
  have hinl : ∀ x : I, T'.Reachable (.inl r) (.inl x) := fun x ↦
    reachable_inl_of_walk hT r len hlen hinl_adj (hT.uniquePath r x)
  have hconn : T'.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨.inl r, fun z ↦ ?_⟩
    rcases z with x | ⟨c, i⟩
    · exact hinl x
    · exact (hinl (hT.treeParent r c.1)).trans
        ⟨subdivPrefixWalk hT r len hlen c i.1 i.2⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | ⟨c₁, i₁⟩ <;> rcases b with y | ⟨c₂, i₂⟩
  · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inl] at hab
    rcases hab with ⟨c, hc1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact isBridge_subdiv_inl_inl hT r len hlen c hc1
    · rw [Sym2.eq_swap]
      exact isBridge_subdiv_inl_inl hT r len hlen c hc1
  · simp only [IsTree.rootedWeightedSubdiv_adj_inl_inr] at hab
    rcases hab with ⟨rfl, hi0⟩ | ⟨rfl, hil⟩
    · exact isBridge_subdiv_inl_inr_zero hT r len hlen c₂ i₂ hi0
    · rw [Sym2.eq_swap]
      exact isBridge_subdiv_inr_inl_last hT r len hlen c₂ i₂ hil
  · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inl] at hab
    rcases hab with ⟨rfl, hi0⟩ | ⟨rfl, hil⟩
    · rw [Sym2.eq_swap]
      exact isBridge_subdiv_inl_inr_zero hT r len hlen c₁ i₁ hi0
    · exact isBridge_subdiv_inr_inl_last hT r len hlen c₁ i₁ hil
  · simp only [IsTree.rootedWeightedSubdiv_adj_inr_inr] at hab
    obtain ⟨hce, hij | hij⟩ := hab
    · subst hce
      exact isBridge_subdiv_inr_inr_succ hT r len hlen c₁ i₁ i₂ hij
    · subst hce
      rw [Sym2.eq_swap]
      exact isBridge_subdiv_inr_inr_succ hT r len hlen c₁ i₂ i₁ hij

/-- In `hT.rootedWeightedSubdiv r len hlen`, the distance between `.inl (hT.treeParent r c.1)` and
`.inl c.1` equals `len c`. -/
theorem IsTree.dist_rootedWeightedSubdiv_treeParent {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) (c : {c : I // c ≠ r}) :
    (hT.rootedWeightedSubdiv r len hlen).dist (.inl (hT.treeParent r c.1)) (.inl c.1) =
      len c := by
  let hT' := hT.isTree_rootedWeightedSubdiv r len hlen
  let p := subdivEdgeWalk hT r len hlen c
  have hp := subdivEdgeWalk_isPath hT r len hlen c
  rw [← hT'.uniquePath_length_eq_dist, ← hT'.uniquePath_eq_of_isPath hp,
    subdivEdgeWalk_length]

private noncomputable def subdivEdgeStep {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) {u v : I} (huv : T.Adj u v) :
    (hT.rootedWeightedSubdiv r len hlen).Walk (.inl u) (.inl v) := by
  classical
  exact if h : hT.treeParent r v = u then
    have hvr : v ≠ r := fun hv ↦ huv.ne.symm (by rw [← h, hv, hT.treeParent_root])
    (congrArg (fun x ↦ (hT.rootedWeightedSubdiv r len hlen).Walk (.inl x) (.inl v)) h) ▸
      (subdivEdgeWalk hT r len hlen ⟨v, hvr⟩)
  else
    have hup : hT.treeParent r u = v := by
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp huv with hc | hc
      · exact False.elim (h (hT.isAncestor_treeParent_of_isChild hc))
      · exact hT.isAncestor_treeParent_of_isChild hc
    have hur : u ≠ r := fun hu ↦ huv.ne (by rw [← hup, hu, hT.treeParent_root])
    ((congrArg (fun x ↦ (hT.rootedWeightedSubdiv r len hlen).Walk (.inl x) (.inl u)) hup) ▸
      (subdivEdgeWalk hT r len hlen ⟨u, hur⟩)).reverse

private lemma subdivEdgeStep_spec {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) {u v : I} (huv : T.Adj u v) :
    (subdivEdgeStep hT r len hlen huv).IsPath ∧
      ∀ z ∈ (subdivEdgeStep hT r len hlen huv).support,
        z = .inl u ∨ z = .inl v ∨
          ∃ (c : {c : I // c ≠ r}) (j : Fin (len c - 1)),
            z = .inr ⟨c, j⟩ ∧ ((c.1 = v ∧ hT.treeParent r c.1 = u) ∨
              (c.1 = u ∧ hT.treeParent r c.1 = v)) := by
  dsimp only [subdivEdgeStep]
  split_ifs with h
  · have hvr : v ≠ r := fun hv ↦ huv.ne.symm (by rw [← h, hv, hT.treeParent_root])
    subst h
    refine ⟨subdivEdgeWalk_isPath hT r len hlen ⟨v, hvr⟩, fun z hz ↦ ?_⟩
    rcases mem_support_subdivEdgeWalk hT r len hlen ⟨v, hvr⟩ hz with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨⟨v, hvr⟩, j, rfl, Or.inl ⟨rfl, rfl⟩⟩)
  · have hup : hT.treeParent r u = v := by
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp huv with hc | hc
      · exact False.elim (h (hT.isAncestor_treeParent_of_isChild hc))
      · exact hT.isAncestor_treeParent_of_isChild hc
    have hur : u ≠ r := fun hu ↦ huv.ne (by rw [← hup, hu, hT.treeParent_root])
    subst hup
    refine ⟨(subdivEdgeWalk_isPath hT r len hlen ⟨u, hur⟩).reverse, fun z hz ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    rcases mem_support_subdivEdgeWalk hT r len hlen ⟨u, hur⟩ hz with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨⟨u, hur⟩, j, rfl, Or.inr ⟨rfl, rfl⟩⟩)

private noncomputable def liftSubdivWalk {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) :
    ∀ {x y : I}, T.Walk x y → (hT.rootedWeightedSubdiv r len hlen).Walk (.inl x) (.inl y)
  | _, _, .nil => .nil
  | _, _, .cons huv q => (subdivEdgeStep hT r len hlen huv).append (liftSubdivWalk hT r len hlen q)

private lemma mem_support_liftSubdivWalk_of_mem {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) {x y w : I} (p : T.Walk x y)
    (hw : w ∈ p.support) : .inl w ∈ (liftSubdivWalk hT r len hlen p).support := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    simp [liftSubdivWalk]
  | @cons u v _ huv q ih =>
    rw [Walk.support_cons, List.mem_cons] at hw
    rw [liftSubdivWalk, Walk.support_append, List.mem_append]
    rcases hw with rfl | hq
    · exact Or.inl (Walk.start_mem_support _)
    · by_cases hwt : .inl w ∈ (liftSubdivWalk hT r len hlen q).support.tail
      · exact Or.inr hwt
      · have hmem := ih hq
        have hhd : (liftSubdivWalk hT r len hlen q).support =
            .inl v :: (liftSubdivWalk hT r len hlen q).support.tail := by
          cases liftSubdivWalk hT r len hlen q <;> rfl
        rw [hhd, List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · cases Sum.inl.inj heq
          exact Or.inl (Walk.end_mem_support _)
        · exact False.elim (hwt hmem)

private lemma mem_support_liftSubdivWalk_subset {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) {x y : I} (p : T.Walk x y)
    {z : RootedEdgeSubdivVert r len} (hz : z ∈ (liftSubdivWalk hT r len hlen p).support) :
    (∃ w : I, z = .inl w ∧ w ∈ p.support) ∨
      ∃ (c : {c : I // c ≠ r}) (j : Fin (len c - 1)),
        z = .inr ⟨c, j⟩ ∧ c.1 ∈ p.support ∧ hT.treeParent r c.1 ∈ p.support := by
  induction p with
  | nil =>
    simp only [liftSubdivWalk, Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact Or.inl ⟨_, rfl, Walk.start_mem_support _⟩
  | @cons u v _ huv q ih =>
    rw [liftSubdivWalk, Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases (subdivEdgeStep_spec hT r len hlen huv).2 z h1 with rfl | rfl | ⟨c, j, rfl, hcv⟩
      · exact Or.inl ⟨u, rfl, Walk.start_mem_support _⟩
      · exact Or.inl ⟨v, rfl, List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩
      · refine Or.inr ⟨c, j, rfl, ?_⟩
        rcases hcv with ⟨rfl, hpar⟩ | ⟨rfl, hpar⟩
        · rw [hpar]
          exact ⟨List.mem_cons_of_mem _ (Walk.start_mem_support _), Walk.start_mem_support _⟩
        · rw [hpar]
          exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩
    · rcases ih (List.mem_of_mem_tail h2) with ⟨w, rfl, hw⟩ | ⟨c, j, rfl, hc1, hc2⟩
      · exact Or.inl ⟨w, rfl, List.mem_cons_of_mem _ hw⟩
      · exact Or.inr ⟨c, j, rfl, List.mem_cons_of_mem _ hc1, List.mem_cons_of_mem _ hc2⟩

private lemma liftSubdivWalk_isPath {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) {x y : I} (p : T.Walk x y)
    (hp : p.IsPath) : (liftSubdivWalk hT r len hlen p).IsPath := by
  rw [Walk.isPath_def]
  induction p with
  | nil => simp [liftSubdivWalk]
  | @cons u v _ huv q ih =>
    have hp_nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hp_nodup
    have hq_nodup : (liftSubdivWalk hT r len hlen q).support.Nodup :=
      ih ((Walk.isPath_def q).mpr hp_nodup.2)
    have hs_nodup : (subdivEdgeStep hT r len hlen huv).support.Nodup :=
      (subdivEdgeStep_spec hT r len hlen huv).1.support_nodup
    have hne : (subdivEdgeStep hT r len hlen huv).support ≠ [] := Walk.support_ne_nil _
    have hdrop_nodup : (subdivEdgeStep hT r len hlen huv).support.dropLast.Nodup :=
      hs_nodup.sublist (List.dropLast_sublist _)
    have hlast : (subdivEdgeStep hT r len hlen huv).support.getLast hne = .inl v :=
      Walk.getLast_support _
    have happ : (liftSubdivWalk hT r len hlen (Walk.cons huv q)).support =
        (subdivEdgeStep hT r len hlen huv).support.dropLast ++
          (liftSubdivWalk hT r len hlen q).support := by
      rw [liftSubdivWalk, Walk.support_append]
      have hq_hd : (liftSubdivWalk hT r len hlen q).support =
          .inl v :: (liftSubdivWalk hT r len hlen q).support.tail := by
        cases liftSubdivWalk hT r len hlen q <;> rfl
      conv_rhs => rw [hq_hd, ← List.singleton_append, ← List.append_assoc]
      have hstep_eq : (subdivEdgeStep hT r len hlen huv).support =
          (subdivEdgeStep hT r len hlen huv).support.dropLast ++ [.inl v] := by
        have hdrop := (List.dropLast_append_getLast hne).symm
        rwa [hlast] at hdrop
      rw [← hstep_eq]
    rw [happ, List.nodup_append]
    refine ⟨hdrop_nodup, hq_nodup, fun z₁ hz₁ z₂ hz₂ hzeq ↦ ?_⟩
    subst hzeq
    have hz_ne_v : z₁ ≠ .inl v := by
      intro hzv
      subst hzv
      have hs_eq := (List.dropLast_append_getLast hne).symm
      rw [hlast] at hs_eq
      rw [hs_eq, List.nodup_append] at hs_nodup
      exact hs_nodup.2.2 (.inl v) hz₁ (.inl v) (List.mem_singleton_self _) rfl
    have hz_step := (subdivEdgeStep_spec hT r len hlen huv).2 z₁ (List.dropLast_subset _ hz₁)
    rcases hz_step with rfl | rfl | ⟨c, j, rfl, hcv⟩
    · rcases mem_support_liftSubdivWalk_subset hT r len hlen q hz₂ with
        ⟨w, hw, hwq⟩ | ⟨_, _, hcontra, _⟩
      · cases Sum.inl.inj hw
        exact hp_nodup.1 hwq
      · cases hcontra
    · exact hz_ne_v rfl
    · rcases mem_support_liftSubdivWalk_subset hT r len hlen q hz₂ with
        ⟨_, hcontra, _⟩ | ⟨c', j', hc, hc1, hc2⟩
      · cases hcontra
      · have hceq : c' = c := (Sigma.mk.inj_iff.mp (Sum.inr.inj hc)).1.symm
        subst hceq
        rcases hcv with ⟨_, hpar⟩ | ⟨rfl, _⟩
        · exact hp_nodup.1 (hpar ▸ hc2)
        · exact hp_nodup.1 hc1

/-- Lifting the unique `x`–`y` path in `T` to `T' := hT.rootedWeightedSubdiv r len hlen` shows that
`.inl m` lies on `hT'.uniquePath (.inl x) (.inl y)` whenever `m` lies on `hT.uniquePath x y`. -/
theorem IsTree.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (len : {c : I // c ≠ r} → ℕ) (hlen : ∀ c, 1 ≤ len c) {x y m : I}
    (hm : m ∈ (hT.uniquePath x y).support) :
    .inl m ∈
      ((hT.isTree_rootedWeightedSubdiv r len hlen).uniquePath (.inl x) (.inl y)).support := by
  let hT' := hT.isTree_rootedWeightedSubdiv r len hlen
  have hpath := liftSubdivWalk_isPath hT r len hlen (hT.uniquePath x y) (hT.uniquePath_isPath x y)
  rw [← hT'.uniquePath_eq_of_isPath hpath]
  exact mem_support_liftSubdivWalk_of_mem hT r len hlen (hT.uniquePath x y) hm

/-- **Exact ancestor-chain distance formula**: if `x` is an ancestor of `y` in `(T, r)`, then the
distance between `.inl x` and `.inl y` in `hT.rootedWeightedSubdiv r len hlen` is the sum of `len`
along the path from `x` to `y`. -/
theorem IsTree.dist_rootedWeightedSubdiv_inl_of_mem_uniquePath {T : SimpleGraph I}
    [DecidableEq I] (hT : T.IsTree) (r : I) (len : {c : I // c ≠ r} → ℕ)
    (hlen : ∀ c, 1 ≤ len c) {x y : I} (hxy : x ∈ (hT.uniquePath r y).support) :
    (hT.rootedWeightedSubdiv r len hlen).dist (.inl x) (.inl y) =
      ((hT.uniquePath x y).support.tail.map
        fun c ↦ if hc : c = r then 0 else len ⟨c, hc⟩).sum := by
  let T' := hT.rootedWeightedSubdiv r len hlen
  let hT' := hT.isTree_rootedWeightedSubdiv r len hlen
  suffices h : ∀ (n : ℕ) (y : I), T.dist r y = n → x ∈ (hT.uniquePath r y).support →
      T'.dist (.inl x) (.inl y) =
        ((hT.uniquePath x y).support.tail.map
          fun c ↦ if hc : c = r then 0 else len ⟨c, hc⟩).sum from
    h (T.dist r y) y rfl hxy
  intro n
  induction n with
  | zero =>
    intro y hy0 hmem
    have hyr : y = r := (hT.connected.dist_eq_zero_iff.mp hy0).symm
    subst hyr
    rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hmem
    subst hmem
    simp [Walk.support_nil]
  | succ n ih =>
    intro y hyn hmem
    by_cases hxeq : x = y
    · subst hxeq
      simp [Walk.support_nil]
    · have hyr : y ≠ r := fun h ↦ by
        subst h
        rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hmem
        exact hxeq hmem
      let p := hT.treeParent r y
      have hpr : T.dist r p = n := by
        have hstep := hT.vertexLength_treeParent_add_one hyr
        rw [vertexLength_def, vertexLength_def] at hstep
        dsimp only [p]
        omega
      have hp_adj : T.Adj p y := hT.adj_treeParent hyr
      have hy_not_rp : y ∉ (hT.uniquePath r p).support := fun hy_mem ↦ by
        have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hy_mem
        omega
      have hrp_concat : hT.uniquePath r y = (hT.uniquePath r p).concat hp_adj :=
        (hT.uniquePath_eq_of_isPath
          (((hT.uniquePath r p).isPath_concat hp_adj).mpr
            ⟨hT.uniquePath_isPath r p, hy_not_rp⟩)).symm
      have hx_mem_rp : x ∈ (hT.uniquePath r p).support := by
        rw [hrp_concat, Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
        exact hmem.resolve_right hxeq
      have hx_split := hT.uniquePath_append_of_mem_support hx_mem_rp
      have hy_not_xp : y ∉ (hT.uniquePath x p).support := fun hy_mem ↦ by
        apply hy_not_rp
        rw [← hx_split, Walk.mem_support_append_iff]
        exact Or.inr hy_mem
      have hxy_eq : hT.uniquePath x y = (hT.uniquePath x p).concat hp_adj :=
        (hT.uniquePath_eq_of_isPath
          (((hT.uniquePath x p).isPath_concat hp_adj).mpr
            ⟨hT.uniquePath_isPath x p, hy_not_xp⟩)).symm
      have hp_mem_xy : p ∈ (hT.uniquePath x y).support := by
        rw [hxy_eq, Walk.support_concat, List.mem_append]
        exact Or.inl (Walk.end_mem_support _)
      have hp_mem_T' : .inl p ∈ (hT'.uniquePath (.inl x) (.inl y)).support :=
        hT.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem r len hlen hp_mem_xy
      have hdist_split := hT'.dist_add_dist_eq_of_mem_uniquePath_support hp_mem_T'
      have hpy_dist : T'.dist (.inl p) (.inl y) = len ⟨y, hyr⟩ :=
        hT.dist_rootedWeightedSubdiv_treeParent r len hlen ⟨y, hyr⟩
      rw [← hdist_split, ih p hpr hx_mem_rp, hpy_dist, hxy_eq, Walk.support_concat,
        List.tail_append_of_ne_nil (Walk.support_ne_nil _), List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, dite_eq_right hyr]

/-- **Exponential root-distance formula**: when `len c := 2 ^ (T.dist r (hT.treeParent r c.1))`,
the distance from `.inl r` to `.inl x` in `hT.rootedWeightedSubdiv r len hlen` equals
`2 ^ (T.dist r x) - 1`. -/
theorem IsTree.dist_rootedWeightedSubdiv_root_inl {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (hlen : ∀ c : {c : I // c ≠ r}, 1 ≤ 2 ^ (T.dist r (hT.treeParent r c.1))) (x : I) :
    (hT.rootedWeightedSubdiv r
      (fun c ↦ 2 ^ (T.dist r (hT.treeParent r c.1))) hlen).dist (.inl r) (.inl x) =
      2 ^ (T.dist r x) - 1 := by
  let len : {c : I // c ≠ r} → ℕ := fun c ↦ 2 ^ (T.dist r (hT.treeParent r c.1))
  let T' := hT.rootedWeightedSubdiv r len hlen
  let hT' := hT.isTree_rootedWeightedSubdiv r len hlen
  suffices h : ∀ (n : ℕ) (x : I), T.dist r x = n → T'.dist (.inl r) (.inl x) = 2 ^ n - 1 from
    h (T.dist r x) x rfl
  intro n
  induction n with
  | zero =>
    intro x hx0
    have hxr : x = r := (hT.connected.dist_eq_zero_iff.mp hx0).symm
    subst hxr
    simp
  | succ n ih =>
    intro x hxn
    have hxr : x ≠ r := fun h ↦ by subst h; rw [dist_self] at hxn; omega
    let p := hT.treeParent r x
    have hpr : T.dist r p = n := by
      have hstep := hT.vertexLength_treeParent_add_one hxr
      rw [vertexLength_def, vertexLength_def] at hstep
      dsimp only [p]
      omega
    have hp_anc : p ∈ (hT.uniquePath r x).support := hT.treeParent_isAncestor hxr
    have hp_mem_T' : .inl p ∈ (hT'.uniquePath (.inl r) (.inl x)).support :=
      hT.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem r len hlen hp_anc
    have hsplit := hT'.dist_add_dist_eq_of_mem_uniquePath_support hp_mem_T'
    have hpx := hT.dist_rootedWeightedSubdiv_treeParent r len hlen ⟨x, hxr⟩
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hpow_succ : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    rw [← hsplit, ih p hpr, hpx]
    dsimp [len, p]
    rw [hpr]
    omega

/-- **Exponential pairwise-distance formula**: for any `x, y : I`, letting `l := hT.median r x y`,
the distance between `.inl x` and `.inl y` in `hT.rootedWeightedSubdiv` with exponential weights
`2 ^ (T.dist r (hT.treeParent r c.1))` equals
`(2 ^ (T.dist r x) - 1 - (2 ^ (T.dist r l) - 1)) +
  (2 ^ (T.dist r y) - 1 - (2 ^ (T.dist r l) - 1))`. -/
theorem IsTree.dist_rootedWeightedSubdiv_inl_inl {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (hlen : ∀ c : {c : I // c ≠ r}, 1 ≤ 2 ^ (T.dist r (hT.treeParent r c.1))) (x y : I) :
    let l := hT.median r x y
    (hT.rootedWeightedSubdiv r
      (fun c ↦ 2 ^ (T.dist r (hT.treeParent r c.1))) hlen).dist (.inl x) (.inl y) =
      (2 ^ (T.dist r x) - 1 - (2 ^ (T.dist r l) - 1)) +
        (2 ^ (T.dist r y) - 1 - (2 ^ (T.dist r l) - 1)) := by
  intro l
  let len : {c : I // c ≠ r} → ℕ := fun c ↦ 2 ^ (T.dist r (hT.treeParent r c.1))
  let T' := hT.rootedWeightedSubdiv r len hlen
  let hT' := hT.isTree_rootedWeightedSubdiv r len hlen
  have hl_rx : .inl l ∈ (hT'.uniquePath (.inl r) (.inl x)).support :=
    hT.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem r len hlen
      (hT.median_mem_uniquePath_left r x y)
  have hl_xy : .inl l ∈ (hT'.uniquePath (.inl x) (.inl y)).support :=
    hT.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem r len hlen
      (hT.median_mem_uniquePath_mid r x y)
  have hl_ry : .inl l ∈ (hT'.uniquePath (.inl r) (.inl y)).support :=
    hT.inl_mem_uniquePath_rootedWeightedSubdiv_of_mem r len hlen
      (hT.median_mem_uniquePath_right r x y)
  have h1 := hT'.dist_add_dist_eq_of_mem_uniquePath_support hl_rx
  have h2 := hT'.dist_add_dist_eq_of_mem_uniquePath_support hl_xy
  have h3 := hT'.dist_add_dist_eq_of_mem_uniquePath_support hl_ry
  have hdl := hT.dist_rootedWeightedSubdiv_root_inl r hlen l
  have hdx := hT.dist_rootedWeightedSubdiv_root_inl r hlen x
  have hdy := hT.dist_rootedWeightedSubdiv_root_inl r hlen y
  have hcomm : T'.dist (.inl l) (.inl x) = T'.dist (.inl x) (.inl l) := SimpleGraph.dist_comm
  rw [hcomm] at h1
  dsimp only [T', len] at h1 h2 h3 hdl hdx hdy
  omega

end WeightedSubdiv

section Witnesses

/-- Unit-length rooted subdivision `len := fun _ ↦ 1` is isomorphic to the original tree `T`. -/
noncomputable def IsTree.rootedWeightedSubdivOneIso {I : Type v} {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) :
    hT.rootedWeightedSubdiv r (fun _ ↦ 1) (fun _ ↦ le_rfl) ≃g T where
  toFun
    | .inl x => x
    | .inr ⟨_, i⟩ => Fin.elim0 (Nat.sub_self 1 ▸ i)
  invFun x := .inl x
  left_inv
    | .inl _ => rfl
    | .inr ⟨_, i⟩ => Fin.elim0 (Nat.sub_self 1 ▸ i)
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    rcases a with x | ⟨_, i⟩ <;> rcases b with y | ⟨_, j⟩
    · dsimp only
      simp only [IsTree.rootedWeightedSubdiv_adj_inl_inl, true_and]
      constructor
      · intro hxy
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hxy with hc | hc
        · exact ⟨⟨y, hc.ne_root⟩, Or.inl ⟨(hT.isAncestor_treeParent_of_isChild hc).symm, rfl⟩⟩
        · exact ⟨⟨x, hc.ne_root⟩, Or.inr ⟨(hT.isAncestor_treeParent_of_isChild hc).symm, rfl⟩⟩
      · rintro ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hT.adj_treeParent c.2
        · exact (hT.adj_treeParent c.2).symm
    · exact Fin.elim0 (Nat.sub_self 1 ▸ j)
    · exact Fin.elim0 (Nat.sub_self 1 ▸ i)
    · exact Fin.elim0 (Nat.sub_self 1 ▸ i)

/-- Positive witness: in the exponentially weighted subdivision of `pathGraph 3` rooted at `0`,
the distance between `.inl 0` and `.inl 2` equals `2 ^ 2 - 1 = 3`. -/
theorem dist_weightedSubdiv_pathGraph_three :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
    let len : {c : Fin 3 // c ≠ 0} → ℕ :=
      fun c ↦ 2 ^ ((pathGraph 3).dist 0 (hT.treeParent 0 c.1))
    let hlen : ∀ c, 1 ≤ len c := fun _ ↦ Nat.one_le_pow _ 2 (by decide)
    (hT.rootedWeightedSubdiv 0 len hlen).dist (.inl 0) (.inl 2) = 3 := by
  intro hT len hlen
  have hdist : (pathGraph 3).dist (0 : Fin 3) 2 = 2 := by
    have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
    have h20 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
    have hle : (pathGraph 3).dist (0 : Fin 3) 2 ≤ 2 :=
      dist_le (Walk.cons h01 (Walk.cons h12 .nil))
    have hge : 2 ≤ (pathGraph 3).dist (0 : Fin 3) 2 := by
      have hne : (0 : Fin 3) ≠ 2 := by decide
      have hpos : 0 < (pathGraph 3).dist 0 2 :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (hT.connected.dist_eq_zero_iff.mp h0)
      have hne1 : (pathGraph 3).dist (0 : Fin 3) 2 ≠ 1 :=
        fun h1 ↦ h20 (dist_eq_one_iff_adj.mp h1)
      omega
    omega
  rw [hT.dist_rootedWeightedSubdiv_root_inl 0 hlen 2, hdist]
  decide

end Witnesses

end SimpleGraph
