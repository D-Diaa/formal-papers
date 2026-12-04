module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.List.Chain

/-!
# Backtrack-Free Walks, Longest Path Cycles, and Bridge Component Splits

Structural results on backtrack-free walks, minimum degree cycle lower bounds, and bridge edge
deletions in `SimpleGraph`:

1. **Backtrack-free walks** (`SimpleGraph.Walk.IsBacktrackFree`): walks whose edge list has no
   consecutive duplicate edges (`List.IsChain (· ≠ ·)`). Every backtrack-free walk is either a path
   or contains a cycle; every positive-length closed backtrack-free walk contains a cycle; and any
   two distinct backtrack-free walks (or paths) with the same endpoints yield a cycle.
2. **Longest path trick** (`SimpleGraph.exists_cycle_length_ge_of_minDegree_ge`): in a finite
   nonempty graph with minimum degree at least `d ≥ 2`, a longest path forces a cycle of length at
   least `d + 1`.
3. **Edge deletions and bridge component counts**:
   - Deleting a non-bridge edge preserves reachability and induces a support-preserving equivalence
     `(G.deleteEdges {e}).ConnectedComponent ≃ G.ConnectedComponent`.
   - Deleting a bridge edge `e ∈ G.edgeSet` induces an explicit equivalence
     `(G.deleteEdges {e}).ConnectedComponent ≃ Option G.ConnectedComponent` and increases the
     connected component count by `1` in finite graphs, characterizing bridges among edges.

## Main declarations

- `SimpleGraph.Walk.IsBacktrackFree`, `SimpleGraph.Walk.IsBacktrackFree.isPath_or_exists_cycle`,
  `SimpleGraph.Walk.IsBacktrackFree.exists_cycle_of_closed_pos`,
  `SimpleGraph.exists_cycle_of_two_distinct_backtrackFree`,
  `SimpleGraph.exists_cycle_of_two_distinct_paths`
- `SimpleGraph.exists_cycle_length_ge_of_minDegree_ge`,
  `SimpleGraph.exists_cycle_length_ge_of_two_le_minDegree`
- `SimpleGraph.reachable_deleteEdges_iff_of_not_isBridge`,
  `SimpleGraph.reachable_deleteEdges_iff_of_isCycle`,
  `SimpleGraph.deleteEdgeComponentEquiv`,
  `SimpleGraph.supp_deleteEdgeComponentEquiv`,
  `SimpleGraph.setOf_connectedComponent_supp_deleteEdges_of_not_isBridge`
- `SimpleGraph.deleteEdgeComponentEquivOptionMk`,
  `SimpleGraph.deleteEdgeComponentEquivOption`,
  `SimpleGraph.card_connectedComponent_deleteEdges_of_isBridge`,
  `SimpleGraph.fintypeCard_connectedComponent_deleteEdges_of_isBridge`,
  `SimpleGraph.isBridge_iff_natCard_connectedComponent_lt`,
  `SimpleGraph.isBridge_iff_card_connectedComponent_lt`
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### 1. Backtrack-free walks -/

namespace Walk

/-- A walk is *backtrack-free* if no two consecutive edges in its edge list are equal. -/
@[expose]
def IsBacktrackFree {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.edges.IsChain (· ≠ ·)

theorem isBacktrackFree_def {u v : V} (p : G.Walk u v) :
    p.IsBacktrackFree ↔ p.edges.IsChain (· ≠ ·) :=
  Iff.rfl

@[simp]
theorem isBacktrackFree_nil {u : V} : (nil : G.Walk u u).IsBacktrackFree := by
  simp [isBacktrackFree_def]

@[simp]
theorem isBacktrackFree_cons_nil {u v : V} (h : G.Adj u v) : (cons h nil).IsBacktrackFree := by
  simp [isBacktrackFree_def]

@[simp]
theorem isBacktrackFree_cons_cons {u v w z : V} (h₁ : G.Adj u v) (h₂ : G.Adj v w)
    (p : G.Walk w z) :
    (cons h₁ (cons h₂ p)).IsBacktrackFree ↔ u ≠ w ∧ (cons h₂ p).IsBacktrackFree := by
  simp only [isBacktrackFree_def, edges_cons, List.isChain_cons_cons, ne_eq, Sym2.eq_iff]
  have huv : u ≠ v := h₁.ne
  tauto

theorem IsBacktrackFree.of_cons {u v w : V} {h : G.Adj u v} {p : G.Walk v w}
    (hp : (cons h p).IsBacktrackFree) : p.IsBacktrackFree := by
  rw [isBacktrackFree_def, edges_cons] at hp
  exact hp.tail

theorem IsBacktrackFree.reverse {u v : V} {p : G.Walk u v} (hp : p.IsBacktrackFree) :
    p.reverse.IsBacktrackFree := by
  rw [isBacktrackFree_def, edges_reverse, List.isChain_reverse]
  exact hp.imp fun _ _ h ↦ h.symm

@[simp]
theorem isBacktrackFree_reverse_iff {u v : V} (p : G.Walk u v) :
    p.reverse.IsBacktrackFree ↔ p.IsBacktrackFree :=
  ⟨fun h ↦ p.reverse_reverse ▸ h.reverse, IsBacktrackFree.reverse⟩

private lemma isChain_ne_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) :
    l.IsChain (· ≠ ·) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton a
    | cons b l' =>
      exact .cons_cons (List.rel_of_pairwise_cons hl (by simp)) (ih hl.of_cons)

theorem IsTrail.isBacktrackFree {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    p.IsBacktrackFree :=
  isChain_ne_of_nodup hp.edges_nodup

theorem IsPath.isBacktrackFree {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.IsBacktrackFree :=
  hp.isTrail.isBacktrackFree

/-- Every backtrack-free walk is either a path or contains a cycle whose edges are a subset of
the walk's edges. -/
theorem IsBacktrackFree.isPath_or_exists_cycle {u v : V} {p : G.Walk u v}
    (hp : p.IsBacktrackFree) :
    p.IsPath ∨ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ ∀ e ∈ c.edges, e ∈ p.edges := by
  classical
  induction p with
  | nil => exact Or.inl IsPath.nil
  | @cons u x v hadj q ih =>
    rcases ih hp.of_cons with hq | ⟨w, c, hc, hce⟩
    · by_cases hu : u ∈ q.support
      · refine Or.inr ⟨u, Walk.cons hadj (q.takeUntil u hu), ?_, ?_⟩
        · refine (Walk.cons_isCycle_iff _ hadj).mpr ⟨hq.takeUntil hu, fun hmem ↦ ?_⟩
          rw [Sym2.eq_swap] at hmem
          have hsnd : u = (q.takeUntil u hu).snd :=
            (hq.takeUntil hu).eq_snd_of_mem_edges hmem
          rw [Walk.snd_takeUntil hadj.ne q hu] at hsnd
          cases q with
          | nil =>
            simp only [support_nil, List.mem_singleton] at hu
            exact hadj.ne hu
          | @cons _ y _ hadj' q' =>
            simp only [snd_cons] at hsnd
            subst hsnd
            exact ((isBacktrackFree_cons_cons hadj hadj' q').mp hp).1 rfl
        · intro e he
          simp only [edges_cons, List.mem_cons] at he ⊢
          rcases he with rfl | he
          · exact Or.inl rfl
          · exact Or.inr (q.edges_takeUntil_subset_edges hu he)
      · exact Or.inl (hq.cons hu)
    · exact Or.inr ⟨w, c, hc, fun e he ↦ List.mem_cons_of_mem _ (hce e he)⟩

/-- Every positive-length closed backtrack-free walk contains a cycle whose edges are a subset of
the walk's edges. -/
theorem IsBacktrackFree.exists_cycle_of_closed_pos {u : V} {p : G.Walk u u}
    (hp : p.IsBacktrackFree) (hlen : 0 < p.length) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ ∀ e ∈ c.edges, e ∈ p.edges := by
  rcases hp.isPath_or_exists_cycle with hpath | hcyc
  · have hnil : p = nil := (Walk.isPath_iff_nil.mp hpath).eq_nil
    rw [hnil, Walk.length_nil] at hlen
    exact absurd hlen (Nat.lt_irrefl 0)
  · exact hcyc

end Walk

/-- If two backtrack-free walks have the same endpoints and are distinct, then `G` contains a
cycle. -/
theorem exists_cycle_of_two_distinct_backtrackFree {u v : V} {p q : G.Walk u v}
    (hp : p.IsBacktrackFree) (hq : q.IsBacktrackFree) (hne : p ≠ q) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle := by
  rcases hp.isPath_or_exists_cycle with hp' | ⟨w, c, hc, _⟩
  · rcases hq.isPath_or_exists_cycle with hq' | ⟨w, c, hc, _⟩
    · obtain ⟨u', _, p', q', _, _, hcyc⟩ := hp'.exists_isCycle_of_ne hq' hne
      exact ⟨u', p'.append q'.reverse, hcyc⟩
    · exact ⟨w, c, hc⟩
  · exact ⟨w, c, hc⟩

/-- If two paths have the same endpoints and are distinct, then `G` contains a cycle. -/
theorem exists_cycle_of_two_distinct_paths {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle :=
  exists_cycle_of_two_distinct_backtrackFree hp.isBacktrackFree hq.isBacktrackFree hne

/-! ### 2. Longest path trick -/

/-- In a finite nonempty graph, if every vertex has degree at least `d ≥ 2`, then the graph
contains a cycle of length at least `d + 1`. -/
theorem exists_cycle_length_ge_of_minDegree_ge [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ d + 1 ≤ c.length := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hmem_supp : ∀ w ∈ G.neighborFinset u, w ∈ p.support := by
    intro w hw
    rw [mem_neighborFinset] at hw
    by_contra hnw
    have hp' : (Walk.cons hw.symm p).IsPath := hp.cons hnw
    have hle := hmax w v (Walk.cons hw.symm p) hp'
    simp only [Walk.length_cons] at hle
    omega
  have hex : ∃ w ∈ G.neighborFinset u, ∃ i ≤ p.length, p.getVert i = w ∧ d ≤ i := by
    by_contra! hno
    have hsub : G.neighborFinset u ⊆
        (Finset.range (d - 1)).image (fun k ↦ p.getVert (k + 1)) := by
      intro w hw
      have hadj : G.Adj u w := (mem_neighborFinset G u w).mp hw
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem_supp w hw)
      have hi_ne : i ≠ 0 := by
        rintro rfl
        rw [Walk.getVert_zero] at hi_eq
        exact G.ne_of_adj hadj hi_eq
      have hi_lt : i < d := hno w hw i hi_le hi_eq
      refine Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi_ne), hi_eq]
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hcard
    have himg :
        ((Finset.range (d - 1)).image (fun k ↦ p.getVert (k + 1))).card ≤
          (Finset.range (d - 1)).card :=
      Finset.card_image_le
    rw [Finset.card_range] at himg
    have hdu := hdeg u
    omega
  obtain ⟨w, hw_nbr, i, hi_le, hi_eq, hdi⟩ := hex
  have hadj : G.Adj w u := ((mem_neighborFinset G u w).mp hw_nbr).symm
  have hw_supp : w ∈ p.support := hmem_supp w hw_nbr
  let c : G.Walk w w := Walk.cons hadj (p.takeUntil w hw_supp)
  have hidx_le : p.support.idxOf w ≤ p.length := by
    have hlt := List.idxOf_lt_length_of_mem hw_supp
    rw [Walk.length_support] at hlt
    exact Nat.lt_succ_iff.mp hlt
  have hidx_eq : p.support.idxOf w = i :=
    hp.getVert_injOn hidx_le hi_le ((p.getVert_support_idxOf hw_supp).trans hi_eq.symm)
  have hlen : c.length = i + 1 := by
    simp [c, Walk.length_takeUntil, hidx_eq]
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    simpa [c] using hp.takeUntil hw_supp
  exact ⟨w, c, hcyc, by omega⟩

/-- In a finite nonempty graph, if `2 ≤ G.minDegree`, then `G` contains a cycle of length at
least `G.minDegree + 1`. -/
theorem exists_cycle_length_ge_of_two_le_minDegree [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hmin : 2 ≤ G.minDegree) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ G.minDegree + 1 ≤ c.length :=
  exists_cycle_length_ge_of_minDegree_ge hmin G.minDegree_le_degree

/-! ### 3. Edge deletions, bridges, and connected components -/

/-- Deleting a non-bridge edge preserves vertex reachability. -/
theorem reachable_deleteEdges_iff_of_not_isBridge {e : Sym2 V} (he : ¬ G.IsBridge e)
    {u v : V} :
    (G.deleteEdges {e}).Reachable u v ↔ G.Reachable u v :=
  ⟨fun h ↦ h.mono (deleteEdges_le {e}), fun h ↦ h.reachable_deleteEdges_of_not_isBridge he⟩

/-- Deleting an edge belonging to some cycle preserves vertex reachability. -/
theorem reachable_deleteEdges_iff_of_isCycle {w : V} {c : G.Walk w w} (hc : c.IsCycle)
    {e : Sym2 V} (he : e ∈ c.edges) {u v : V} :
    (G.deleteEdges {e}).Reachable u v ↔ G.Reachable u v :=
  reachable_deleteEdges_iff_of_not_isBridge (fun hb ↦ hb.notMem_edges_of_isCycle hc he)

/-- Deleting a non-bridge edge induces an equivalence between the connected components of
`G.deleteEdges {e}` and those of `G`. -/
@[expose]
def deleteEdgeComponentEquiv {e : Sym2 V} (he : ¬ G.IsBridge e) :
    (G.deleteEdges {e}).ConnectedComponent ≃ G.ConnectedComponent where
  toFun := ConnectedComponent.map (Hom.ofLE (deleteEdges_le {e}))
  invFun := ConnectedComponent.lift (G.deleteEdges {e}).connectedComponentMk fun _ _ p _ ↦
    ConnectedComponent.sound ((reachable_deleteEdges_iff_of_not_isBridge he).mpr p.reachable)
  left_inv := ConnectedComponent.ind fun _ ↦ rfl
  right_inv := ConnectedComponent.ind fun _ ↦ rfl

theorem deleteEdgeComponentEquiv_def {e : Sym2 V}
    (he : ¬ G.IsBridge e) :
    (deleteEdgeComponentEquiv he :
        (G.deleteEdges {e}).ConnectedComponent → G.ConnectedComponent) =
      ConnectedComponent.map (Hom.ofLE (deleteEdges_le {e})) :=
  rfl

@[simp]
theorem deleteEdgeComponentEquiv_apply {e : Sym2 V}
    (he : ¬ G.IsBridge e) (C : (G.deleteEdges {e}).ConnectedComponent) :
    deleteEdgeComponentEquiv he C =
      C.map (Hom.ofLE (deleteEdges_le {e})) :=
  rfl

@[simp]
theorem deleteEdgeComponentEquiv_mk {e : Sym2 V}
    (he : ¬ G.IsBridge e) (v : V) :
    deleteEdgeComponentEquiv he
        ((G.deleteEdges {e}).connectedComponentMk v) =
      G.connectedComponentMk v :=
  rfl

@[simp]
theorem deleteEdgeComponentEquiv_symm_mk {e : Sym2 V}
    (he : ¬ G.IsBridge e) (v : V) :
    (deleteEdgeComponentEquiv he).symm (G.connectedComponentMk v) =
      (G.deleteEdges {e}).connectedComponentMk v :=
  rfl

theorem supp_deleteEdgeComponentEquiv {e : Sym2 V}
    (he : ¬ G.IsBridge e) (C : (G.deleteEdges {e}).ConnectedComponent) :
    (deleteEdgeComponentEquiv he C).supp = C.supp := by
  induction C using ConnectedComponent.ind with
  | h v =>
    ext x
    simp only [deleteEdgeComponentEquiv_mk,
      ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      reachable_deleteEdges_iff_of_not_isBridge he]

@[simp]
theorem supp_symm_deleteEdgeComponentEquiv {e : Sym2 V}
    (he : ¬ G.IsBridge e) (C : G.ConnectedComponent) :
    ((deleteEdgeComponentEquiv he).symm C).supp = C.supp := by
  rw [← supp_deleteEdgeComponentEquiv he
    ((deleteEdgeComponentEquiv he).symm C),
    Equiv.apply_symm_apply]

/-- Deleting a non-bridge edge preserves the set of vertex supports of connected components. -/
theorem setOf_connectedComponent_supp_deleteEdges_of_not_isBridge {e : Sym2 V}
    (he : ¬ G.IsBridge e) :
    Set.range (ConnectedComponent.supp (G := G.deleteEdges {e})) =
      Set.range (ConnectedComponent.supp (G := G)) := by
  ext S
  simp only [Set.mem_range]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨deleteEdgeComponentEquiv he C, ?_⟩,
    fun ⟨C, hC⟩ ↦ ⟨(deleteEdgeComponentEquiv he).symm C, ?_⟩⟩
  · rw [supp_deleteEdgeComponentEquiv, hC]
  · rw [supp_symm_deleteEdgeComponentEquiv, hC]

private lemma reachable_deleteEdges_or_of_reachable {a b x : V} (hxa : G.Reachable x a) :
    (G.deleteEdges {s(a, b)}).Reachable x a ∨ (G.deleteEdges {s(a, b)}).Reachable x b := by
  classical
  obtain ⟨p⟩ := hxa
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons x y a hadj q ih =>
    rcases eq_or_ne s(x, y) s(a, b) with heq | hne
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)
    · have hadj' : (G.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.mpr ⟨hadj, hne⟩
      rcases ih with hya | hyb
      · exact Or.inl (hadj'.reachable.trans hya)
      · exact Or.inr (hadj'.reachable.trans hyb)

private lemma reachable_deleteEdges_of_reachable_of_not_reachable {a b x y : V}
    (hxa : ¬ G.Reachable x a) (hxy : G.Reachable x y) :
    (G.deleteEdges {s(a, b)}).Reachable x y := by
  rw [reachable_deleteEdges_iff_exists_walk]
  obtain ⟨p⟩ := hxy
  refine ⟨p, fun hmem ↦ hxa ?_⟩
  exact p.reachable_of_mem_support p.start_mem_support (p.fst_mem_support_of_mem_edges hmem)

/-- Deleting a bridge edge `s(a, b)` with `G.Adj a b` induces an explicit equivalence between
`(G.deleteEdges {s(a, b)}).ConnectedComponent` and `Option G.ConnectedComponent`, sending the
component of `b` to `none` and all other components to their image in `G`. -/
@[expose]
noncomputable def deleteEdgeComponentEquivOptionMk {a b : V}
    (hb : G.IsBridge s(a, b)) (hadj : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).ConnectedComponent ≃ Option G.ConnectedComponent := by
  classical
  let H := G.deleteEdges {s(a, b)}
  let toFun : H.ConnectedComponent → Option G.ConnectedComponent := fun C ↦
    if C = H.connectedComponentMk b then none
    else some (C.map (Hom.ofLE (deleteEdges_le {s(a, b)})))
  let invFun : Option G.ConnectedComponent → H.ConnectedComponent
    | none => H.connectedComponentMk b
    | some C' =>
      C'.lift
        (fun x ↦
          if G.connectedComponentMk x = G.connectedComponentMk a then H.connectedComponentMk a
          else H.connectedComponentMk x)
        fun x y p _ ↦ by
          have hxy : G.Reachable x y := p.reachable
          by_cases hxa : G.connectedComponentMk x = G.connectedComponentMk a
          · have hya : G.connectedComponentMk y = G.connectedComponentMk a :=
              (ConnectedComponent.sound hxy.symm).trans hxa
            simp only [hxa, ↓reduceIte, hya]
          · have hya : G.connectedComponentMk y ≠ G.connectedComponentMk a :=
              fun h ↦ hxa ((ConnectedComponent.sound hxy).trans h)
            simp only [hxa, ↓reduceIte, hya]
            have hnreach : ¬ G.Reachable x a := fun h ↦ hxa (ConnectedComponent.sound h)
            exact ConnectedComponent.sound
              (reachable_deleteEdges_of_reachable_of_not_reachable hnreach hxy)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun C ↦ by
        induction C using ConnectedComponent.ind with
        | h x =>
          dsimp only [toFun, H]
          by_cases hxb :
              (G.deleteEdges {s(a, b)}).connectedComponentMk x =
                (G.deleteEdges {s(a, b)}).connectedComponentMk b
          · simp only [hxb, ↓reduceIte, invFun, H]
          · simp only [hxb, ↓reduceIte, ConnectedComponent.map_mk, Hom.ofLE_apply, invFun,
              ConnectedComponent.lift_mk, H]
            split_ifs with hxa
            · have hreach : G.Reachable x a := ConnectedComponent.exact hxa
              rcases reachable_deleteEdges_or_of_reachable (b := b) hreach with h1 | h2
              · exact (ConnectedComponent.sound h1).symm
              · exact absurd (ConnectedComponent.sound h2) hxb
            · rfl
      right_inv := fun
        | none => by simp [invFun, toFun]
        | some C' => by
          induction C' using ConnectedComponent.ind with
          | h x =>
            dsimp only [invFun, toFun, H]
            simp only [ConnectedComponent.lift_mk]
            by_cases hxa : G.connectedComponentMk x = G.connectedComponentMk a
            · have hab :
                  (G.deleteEdges {s(a, b)}).connectedComponentMk a ≠
                    (G.deleteEdges {s(a, b)}).connectedComponentMk b :=
                fun h ↦ (isBridge_iff.mp hb) (ConnectedComponent.exact h)
              simp only [hxa, ↓reduceIte, hab, ConnectedComponent.map_mk, Hom.ofLE_apply]
            · have hxb :
                  (G.deleteEdges {s(a, b)}).connectedComponentMk x ≠
                    (G.deleteEdges {s(a, b)}).connectedComponentMk b := by
                intro h
                have hxb_G : G.Reachable x b := (ConnectedComponent.exact h).mono (deleteEdges_le _)
                exact hxa (ConnectedComponent.sound (hxb_G.trans hadj.symm.reachable))
              simp only [hxa, ↓reduceIte, hxb, ConnectedComponent.map_mk, Hom.ofLE_apply] }

@[simp]
theorem deleteEdgeComponentEquivOptionMk_right {a b : V}
    (hb : G.IsBridge s(a, b)) (hadj : G.Adj a b) :
    deleteEdgeComponentEquivOptionMk hb hadj
        ((G.deleteEdges {s(a, b)}).connectedComponentMk b) =
      none := by
  classical
  simp [deleteEdgeComponentEquivOptionMk]

@[simp]
theorem deleteEdgeComponentEquivOptionMk_left {a b : V}
    (hb : G.IsBridge s(a, b)) (hadj : G.Adj a b) :
    deleteEdgeComponentEquivOptionMk hb hadj
        ((G.deleteEdges {s(a, b)}).connectedComponentMk a) =
      some (G.connectedComponentMk a) := by
  classical
  have hab :
      (G.deleteEdges {s(a, b)}).connectedComponentMk a ≠
        (G.deleteEdges {s(a, b)}).connectedComponentMk b :=
    fun h ↦ (isBridge_iff.mp hb) (ConnectedComponent.exact h)
  simp [deleteEdgeComponentEquivOptionMk, hab]

@[simp]
theorem deleteEdgeComponentEquivOptionMk_symm_none {a b : V}
    (hb : G.IsBridge s(a, b)) (hadj : G.Adj a b) :
    (deleteEdgeComponentEquivOptionMk hb hadj).symm none =
      (G.deleteEdges {s(a, b)}).connectedComponentMk b :=
  rfl

@[simp]
theorem deleteEdgeComponentEquivOptionMk_symm_some_mk {a b : V}
    (hb : G.IsBridge s(a, b)) (hadj : G.Adj a b) (x : V) :
    (deleteEdgeComponentEquivOptionMk hb hadj).symm
        (some (G.connectedComponentMk x)) =
      by
        classical
        exact if G.connectedComponentMk x = G.connectedComponentMk a then
          (G.deleteEdges {s(a, b)}).connectedComponentMk a
        else
          (G.deleteEdges {s(a, b)}).connectedComponentMk x :=
  rfl

private lemma cast_connectedComponentMk {e₁ e₂ : Sym2 V} (h : e₁ = e₂) (v : V) :
    cast (congrArg (fun e' : Sym2 V ↦ (G.deleteEdges {e'}).ConnectedComponent) h)
      ((G.deleteEdges {e₁}).connectedComponentMk v) =
      (G.deleteEdges {e₂}).connectedComponentMk v := by
  subst h
  rfl

/-- Deleting a bridge edge `e ∈ G.edgeSet` induces an equivalence between
`(G.deleteEdges {e}).ConnectedComponent` and `Option G.ConnectedComponent`. -/
@[expose]
noncomputable def deleteEdgeComponentEquivOption {e : Sym2 V}
    (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).ConnectedComponent ≃ Option G.ConnectedComponent :=
  let p := Quot.out e
  have hout : s(p.1, p.2) = e := Quot.out_eq e
  have hb' : G.IsBridge s(p.1, p.2) := hout ▸ hb
  have hadj : G.Adj p.1 p.2 := G.mem_edgeSet.mp (hout ▸ he)
  (Equiv.cast
      (congrArg (fun e' : Sym2 V ↦ (G.deleteEdges {e'}).ConnectedComponent) hout.symm)).trans
    (deleteEdgeComponentEquivOptionMk hb' hadj)

theorem deleteEdgeComponentEquivOption_def {e : Sym2 V}
    (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    deleteEdgeComponentEquivOption hb he =
      let p := Quot.out e
      have hout : s(p.1, p.2) = e := Quot.out_eq e
      have hb' : G.IsBridge s(p.1, p.2) := hout ▸ hb
      have hadj : G.Adj p.1 p.2 := G.mem_edgeSet.mp (hout ▸ he)
      (Equiv.cast
          (congrArg (fun e' : Sym2 V ↦ (G.deleteEdges {e'}).ConnectedComponent) hout.symm)).trans
        (deleteEdgeComponentEquivOptionMk hb' hadj) :=
  rfl

@[simp]
theorem deleteEdgeComponentEquivOption_out_snd {e : Sym2 V}
    (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    deleteEdgeComponentEquivOption hb he
        ((G.deleteEdges {e}).connectedComponentMk (Quot.out e).2) =
      none := by
  rw [deleteEdgeComponentEquivOption_def]
  dsimp only [Equiv.trans_apply, Equiv.cast_apply]
  rw [cast_connectedComponentMk (G := G) (Quot.out_eq e).symm (Quot.out e).2,
    deleteEdgeComponentEquivOptionMk_right]

@[simp]
theorem deleteEdgeComponentEquivOption_out_fst {e : Sym2 V}
    (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    deleteEdgeComponentEquivOption hb he
        ((G.deleteEdges {e}).connectedComponentMk (Quot.out e).1) =
      some (G.connectedComponentMk (Quot.out e).1) := by
  rw [deleteEdgeComponentEquivOption_def]
  dsimp only [Equiv.trans_apply, Equiv.cast_apply]
  rw [cast_connectedComponentMk (G := G) (Quot.out_eq e).symm (Quot.out e).1,
    deleteEdgeComponentEquivOptionMk_left]

@[simp]
theorem deleteEdgeComponentEquivOption_symm_none {e : Sym2 V}
    (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    (deleteEdgeComponentEquivOption hb he).symm none =
      (G.deleteEdges {e}).connectedComponentMk (Quot.out e).2 := by
  rw [deleteEdgeComponentEquivOption_def, Equiv.symm_trans_apply,
    deleteEdgeComponentEquivOptionMk_symm_none]
  exact cast_connectedComponentMk (G := G) (Quot.out_eq e) (Quot.out e).2

/-- Deleting a bridge edge `e ∈ G.edgeSet` increases the number of connected components by `1`. -/
theorem card_connectedComponent_deleteEdges_of_isBridge [Finite V] {e : Sym2 V}
    (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    Nat.card (G.deleteEdges {e}).ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (deleteEdgeComponentEquivOption hb he),
    Fintype.card_option]

/-- `Fintype.card` version of `card_connectedComponent_deleteEdges_of_isBridge`. -/
theorem fintypeCard_connectedComponent_deleteEdges_of_isBridge {e : Sym2 V}
    [Fintype (G.deleteEdges {e}).ConnectedComponent] [Fintype G.ConnectedComponent]
    (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    Fintype.card (G.deleteEdges {e}).ConnectedComponent =
      Fintype.card G.ConnectedComponent + 1 := by
  rw [Fintype.card_congr (deleteEdgeComponentEquivOption hb he),
    Fintype.card_option]

/-- An edge `e ∈ G.edgeSet` of a finite graph is a bridge if and only if deleting `e` strictly
increases the number of connected components. -/
theorem isBridge_iff_natCard_connectedComponent_lt [Finite V] {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔
      Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges {e}).ConnectedComponent := by
  refine ⟨fun hb ↦ ?_, fun hlt ↦ ?_⟩
  · rw [card_connectedComponent_deleteEdges_of_isBridge hb he]
    exact Nat.lt_succ_self _
  · by_contra hnb
    have hcard :
        Nat.card (G.deleteEdges {e}).ConnectedComponent = Nat.card G.ConnectedComponent :=
      Nat.card_congr (deleteEdgeComponentEquiv hnb)
    omega

/-- `Fintype.card` version of `isBridge_iff_natCard_connectedComponent_lt`. -/
theorem isBridge_iff_card_connectedComponent_lt {e : Sym2 V}
    [Fintype (G.deleteEdges {e}).ConnectedComponent] [Fintype G.ConnectedComponent]
    (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔
      Fintype.card G.ConnectedComponent < Fintype.card (G.deleteEdges {e}).ConnectedComponent := by
  refine ⟨fun hb ↦ ?_, fun hlt ↦ ?_⟩
  · rw [fintypeCard_connectedComponent_deleteEdges_of_isBridge hb he]
    exact Nat.lt_succ_self _
  · by_contra hnb
    have hcard :
        Fintype.card (G.deleteEdges {e}).ConnectedComponent = Fintype.card G.ConnectedComponent :=
      Fintype.card_congr (deleteEdgeComponentEquiv hnb)
    omega

end SimpleGraph
