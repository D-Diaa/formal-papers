module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Minimally Strongly Connected Digraphs and Ear Decompositions

This module develops minimal strong connectivity (`Digraph.IsMinimallyStronglyConnected`),
chordless directed cycles, ear decompositions of nontrivial finite minimally strongly connected
digraphs, and the sharp `2 * n - 2` arc-count upper bound:

1. **Minimal strong connectivity (`Digraph.IsMinimallyStronglyConnected`)**:
   a strongly connected digraph `D` such that deleting any arc `(u, v)` destroys strong
   connectivity, with converse and `mapEquiv`/`Iso` invariance, looplessness, induced minimality,
   and chordlessness of every directed cycle
   (`IsMinimallyStronglyConnected.no_chord_of_isDirectedCycle` and
   `IsMinimallyStronglyConnected.arcCount_induce_of_isDirectedCycle`).
2. **Ear decomposition (`IsMinimallyStronglyConnected.exists_ear_decomposition`)**:
   on any nontrivial finite vertex type `[Fintype V] [DecidableEq V] [Nontrivial V]`, for every
   `v₀ : V`, a minimally strongly connected digraph admits a chain `Vs` of vertex subsets
   (`Vs.IsChain (· ⊂ ·)`) starting at a chordless directed cycle containing `v₀`, ending at
   `Finset.univ`, where each `D.induce (S : Set V)` is strongly connected, no strictly
   intermediate strongly connected induced subdigraph exists between `Vs[i]` and `Vs[i + 1]`,
   and each increment `Vs[i + 1] \ Vs[i]` is spanned by a unique open or closed ear adding
   `(Vs[i + 1] \ Vs[i]).card + 1` arcs.
3. **Arc-count upper bound (`IsMinimallyStronglyConnected.arcCount_le`)**:
   for every `[Fintype V] [Nonempty V]`, any minimally strongly connected digraph satisfies
   `D.arcCount ≤ 2 * Fintype.card V - 2`, proved at `card V = 1` from looplessness and for
   `Nontrivial V` by summing the ear arc increments.
4. **Non-vacuity and sharpness witnesses**:
   positive witness `directedCycle 3` (`IsMinimallyStronglyConnected` with `arcCount = 3 ≤ 4`),
   the 1-vertex boundary witness `(⊥ : Digraph (Fin 1))` (`IsMinimallyStronglyConnected` with
   `arcCount = 0` and no directed cycles), and the non-minimality witness
   `(⊤ : Digraph (Fin 3)).loopless` (strongly connected with `arcCount = 6 > 4`).

### Boundary regimes (`\label{rem:digraph_ear_boundary}`)
On a 1-vertex type (`Subsingleton V`, `[Nonempty V]`), `(⊥ : Digraph V)` is minimally strongly
connected with `arcCount = 0 = 2 * 1 - 2`, yet being loopless it admits no directed cycle. Thus
`[Nontrivial V]` is required for the cycle base `(P1)` in `exists_ear_decomposition`, while
`arcCount_le` holds uniformly for all `[Fintype V] [Nonempty V]`.

## Main declarations

- `Digraph.IsMinimallyStronglyConnected`, `Digraph.isMinimallyStronglyConnected_def`,
  `Digraph.isMinimallyStronglyConnected_iff`, `Digraph.IsMinimallyStronglyConnected.isLoopless`,
  `Digraph.IsMinimallyStronglyConnected.reverse`,
  `Digraph.isMinimallyStronglyConnected_reverse_iff`,
  `Digraph.IsMinimallyStronglyConnected.mapEquiv`,
  `Digraph.isMinimallyStronglyConnected_mapEquiv_iff`,
  `Digraph.IsMinimallyStronglyConnected.no_chord_of_isDirectedCycle`,
  `Digraph.IsMinimallyStronglyConnected.arcCount_induce_of_isDirectedCycle`
- `Digraph.IsMinimallyStronglyConnected.exists_ear_of_minimal_ssubset`,
  `Digraph.IsMinimallyStronglyConnected.exists_ear_decomposition`
- `Digraph.IsMinimallyStronglyConnected.arcCount_le`,
  `Digraph.isMinimallyStronglyConnected_directedCycle`, `Digraph.arcCount_directedCycle`
- `Digraph.isMinimallyStronglyConnected_directedCycle_fin3`,
  `Digraph.isMinimallyStronglyConnected_bot_fin1_witness`,
  `Digraph.not_isMinimallyStronglyConnected_top_loopless_fin3_witness`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Minimal Strong Connectivity and Chordless Cycles -/

section MinimallyStronglyConnected
variable {V W : Type*}

/-- A digraph `D` is minimally strongly connected if it is strongly connected and deleting any
single arc `(u, v)` destroys strong connectivity. -/
def IsMinimallyStronglyConnected (D : Digraph V) : Prop :=
  D.IsStronglyConnected ∧
    ∀ u v : V, D.Adj u v → ¬ (D \ ofArcSet {(u, v)}).IsStronglyConnected

/-- Definitional unfolding of `Digraph.IsMinimallyStronglyConnected`. -/
lemma isMinimallyStronglyConnected_def (D : Digraph V) :
    D.IsMinimallyStronglyConnected =
      (D.IsStronglyConnected ∧
        ∀ u v : V, D.Adj u v → ¬ (D \ ofArcSet {(u, v)}).IsStronglyConnected) := rfl

/-- Characterization of `Digraph.IsMinimallyStronglyConnected`. -/
@[simp low, grind =] theorem isMinimallyStronglyConnected_iff {D : Digraph V} :
    D.IsMinimallyStronglyConnected ↔
      D.IsStronglyConnected ∧
        ∀ u v : V, D.Adj u v → ¬ (D \ ofArcSet {(u, v)}).IsStronglyConnected := .rfl

/-- A minimally strongly connected digraph is strongly connected. -/
theorem IsMinimallyStronglyConnected.isStronglyConnected {D : Digraph V}
    (h : D.IsMinimallyStronglyConnected) : D.IsStronglyConnected := h.1

/-- Deleting any single arc from a minimally strongly connected digraph breaks strong connectivity.
-/
theorem IsMinimallyStronglyConnected.not_isStronglyConnected_sdiff_singleton {D : Digraph V}
    (h : D.IsMinimallyStronglyConnected) {u v : V} (huv : D.Adj u v) :
    ¬ (D \ ofArcSet {(u, v)}).IsStronglyConnected := h.2 u v huv

private lemma reflTransGen_sdiff_singleton_of_reflTransGen {D : Digraph V} {x y : V}
    (hxy : ReflTransGen (D \ ofArcSet {(x, y)}).Adj x y) {u v : V}
    (huv : ReflTransGen D.Adj u v) : ReflTransGen (D \ ofArcSet {(x, y)}).Adj u v := by
  induction huv with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    by_cases heq : a = x ∧ b = y
    · rcases heq with ⟨rfl, rfl⟩; exact ih.trans hxy
    · refine ih.tail ?_
      rw [sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨hab, heq⟩

/-- Every minimally strongly connected digraph is loopless. -/
theorem IsMinimallyStronglyConnected.isLoopless {D : Digraph V}
    (h : D.IsMinimallyStronglyConnected) : D.IsLoopless := by
  intro v hvv
  refine h.not_isStronglyConnected_sdiff_singleton hvv fun x y ↦ ?_
  exact reflTransGen_sdiff_singleton_of_reflTransGen .refl (h.isStronglyConnected x y)

private lemma reverse_sdiff_ofArcSet_singleton (D : Digraph V) (u v : V) :
    (D.reverse \ ofArcSet {(u, v)}).reverse = D \ ofArcSet {(v, u)} := by
  ext x y; simp only [reverse_adj, sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- Arc reversal preserves and reflects minimal strong connectivity. -/
@[simp] theorem isMinimallyStronglyConnected_reverse_iff {D : Digraph V} :
    D.reverse.IsMinimallyStronglyConnected ↔ D.IsMinimallyStronglyConnected := by
  rw [isMinimallyStronglyConnected_iff, isMinimallyStronglyConnected_iff,
    isStronglyConnected_reverse_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v huv hsc ↦ ?_, fun h u v huv hsc ↦ ?_⟩
  · refine h v u ((reverse_adj D v u).mpr huv) ?_
    rwa [← isStronglyConnected_reverse_iff, reverse_sdiff_ofArcSet_singleton]
  · refine h v u ((reverse_adj D u v).mp huv) ?_
    rwa [← reverse_sdiff_ofArcSet_singleton, isStronglyConnected_reverse_iff]

/-- The converse `D.reverse` of a minimally strongly connected digraph `D` is minimally strongly
connected. -/
theorem IsMinimallyStronglyConnected.reverse {D : Digraph V}
    (h : D.IsMinimallyStronglyConnected) : D.reverse.IsMinimallyStronglyConnected :=
  isMinimallyStronglyConnected_reverse_iff.mpr h

private lemma sdiff_ofArcSet_mapEquiv (D : Digraph V) (e : V ≃ W) (u v : W) :
    D.mapEquiv e \ ofArcSet {(u, v)} = (D \ ofArcSet {(e.symm u, e.symm v)}).mapEquiv e := by
  ext x y; simp only [sdiff_adj, mapEquiv_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  exact and_congr_right fun _ ↦ not_congr ⟨fun ⟨hx, hy⟩ ↦ ⟨hx ▸ rfl, hy ▸ rfl⟩,
    fun ⟨hx, hy⟩ ↦ ⟨e.symm.injective hx, e.symm.injective hy⟩⟩

/-- Transporting along a vertex bijection preserves and reflects minimal strong connectivity. -/
@[simp] theorem isMinimallyStronglyConnected_mapEquiv_iff {D : Digraph V} (e : V ≃ W) :
    (D.mapEquiv e).IsMinimallyStronglyConnected ↔ D.IsMinimallyStronglyConnected := by
  rw [isMinimallyStronglyConnected_iff, isMinimallyStronglyConnected_iff,
    isStronglyConnected_mapEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v huv hsc ↦ ?_, fun h u v huv hsc ↦ ?_⟩
  · refine h (e u) (e v) (by simpa [mapEquiv_adj] using huv) ?_
    rwa [sdiff_ofArcSet_mapEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      isStronglyConnected_mapEquiv_iff]
  · refine h (e.symm u) (e.symm v) ((mapEquiv_adj D e u v).mp huv) ?_
    rwa [sdiff_ofArcSet_mapEquiv, isStronglyConnected_mapEquiv_iff] at hsc

/-- Pushing a minimally strongly connected digraph along `e : V ≃ W` preserves minimal strong
connectivity. -/
theorem IsMinimallyStronglyConnected.mapEquiv {D : Digraph V}
    (h : D.IsMinimallyStronglyConnected) (e : V ≃ W) :
    (D.mapEquiv e).IsMinimallyStronglyConnected :=
  (isMinimallyStronglyConnected_mapEquiv_iff e).mpr h

/-- Digraph isomorphisms preserve and reflect minimal strong connectivity. -/
theorem Iso.isMinimallyStronglyConnected_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsMinimallyStronglyConnected ↔ E.IsMinimallyStronglyConnected := by
  have hEq : E = D.mapEquiv φ.toEquiv := by
    ext x y; rw [mapEquiv_adj]; exact φ.symm.map_rel_iff.symm
  rw [hEq, isMinimallyStronglyConnected_mapEquiv_iff]

/-- On a subsingleton vertex type, the empty digraph `⊥` is minimally strongly connected. -/
theorem isMinimallyStronglyConnected_bot_of_subsingleton [Subsingleton V] :
    (⊥ : Digraph V).IsMinimallyStronglyConnected :=
  ⟨isStronglyConnected_of_subsingleton ⊥, fun _ _ h ↦ h.elim⟩

/-- Any strongly connected induced subdigraph of a minimally strongly connected digraph is itself
minimally strongly connected. -/
theorem IsMinimallyStronglyConnected.induce {D : Digraph V}
    (hD : D.IsMinimallyStronglyConnected) {S : Set V} (hS : (D.induce S).IsStronglyConnected) :
    (D.induce S).IsMinimallyStronglyConnected := by
  refine ⟨hS, fun u v huv hsub ↦ ?_⟩
  refine hD.not_isStronglyConnected_sdiff_singleton (induce_adj.mp huv) fun x y ↦ ?_
  have haux : ∀ {a b : S}, ReflTransGen ((D.induce S) \ ofArcSet {(u, v)}).Adj a b →
      ReflTransGen (D \ ofArcSet {(u.1, v.1)}).Adj a.1 b.1 := by
    intro a b hab; induction hab with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      refine ih.tail ?_; rw [sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hcd ⊢
      exact ⟨induce_adj.mp hcd.1, fun ⟨hc, hd⟩ ↦ hcd.2 ⟨Subtype.ext hc, Subtype.ext hd⟩⟩
  exact reflTransGen_sdiff_singleton_of_reflTransGen (haux (hsub u v))
    (hD.isStronglyConnected x y)

private lemma reflTransGen_getElem_of_isChain {R : V → V → Prop} {l : List V}
    (hl : l.IsChain R) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    ReflTransGen R l[i] l[j] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp only [Nat.add_zero]; exact .refl
  | succ k ih => exact (ih (by omega) (by omega)).tail (List.isChain_iff_getElem.mp hl (i + k) hj)

private lemma isDirectedCycle_reflTransGen_of_mem {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    ReflTransGen D.Adj x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases le_or_gt i j with hij | hji
  · exact reflTransGen_getElem_of_isChain hC.isChain hij hj
  · have h1 : ReflTransGen D.Adj C[i] (C.getLast hC.ne_nil) := by
      rw [List.getLast_eq_getElem]
      exact reflTransGen_getElem_of_isChain hC.isChain (by omega) (by omega)
    have h2 : ReflTransGen D.Adj (C.head hC.ne_nil) C[j] := by
      rw [List.head_eq_getElem_zero]
      exact reflTransGen_getElem_of_isChain hC.isChain (Nat.zero_le j) hj
    exact (h1.tail hC.adj_getLast_head).trans h2

/-- **No-chord property of directed cycles**: if `D` is minimally strongly connected and `C` is a
directed cycle in `D`, then every arc `D.Adj x y` with `x ∈ C` and `y ∈ C` must be a consecutive
arc along `C`. -/
theorem IsMinimallyStronglyConnected.no_chord_of_isDirectedCycle {D : Digraph V}
    (hD : D.IsMinimallyStronglyConnected) {C : List V} (hC : D.IsDirectedCycle C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : D.Adj x y) :
    ∃ i : Fin C.length,
      C[i] = x ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y := by
  by_contra hno
  let D' : Digraph V := D \ ofArcSet {(x, y)}
  have hC' : D'.IsDirectedCycle C := by
    refine ⟨hC.ne_nil, hC.nodup, List.isChain_iff_getElem.mpr fun j hj ↦ ?_, ?_⟩
    · rw [sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨List.isChain_iff_getElem.mp hC.isChain j hj, fun ⟨hxj, hyj⟩ ↦ hno ?_⟩
      exact ⟨⟨j, by omega⟩, hxj, by simpa [Nat.mod_eq_of_lt hj] using hyj⟩
    · rw [sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨hC.adj_getLast_head, fun ⟨hlast, hhead⟩ ↦ hno ?_⟩
      have hpos : 0 < C.length := hC.isDirectedPath.length_pos
      have hmod : (C.length - 1 + 1) % C.length = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      refine ⟨⟨C.length - 1, Nat.sub_lt hpos Nat.one_pos⟩,
        by simpa [List.getLast_eq_getElem] using hlast,
        by simpa [hmod, List.head_eq_getElem_zero] using hhead⟩
  exact hD.not_isStronglyConnected_sdiff_singleton hxy fun u v ↦
    reflTransGen_sdiff_singleton_of_reflTransGen (isDirectedCycle_reflTransGen_of_mem hC' hx hy)
      (hD.isStronglyConnected u v)

/-- Equivalence characterizing adjacency between vertices of a directed cycle `C` in a minimally
strongly connected digraph `D`. -/
theorem IsMinimallyStronglyConnected.adj_iff_of_isDirectedCycle {D : Digraph V}
    (hD : D.IsMinimallyStronglyConnected) {C : List V} (hC : D.IsDirectedCycle C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) :
    D.Adj x y ↔
      ∃ i : Fin C.length,
        C[i] = x ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y := by
  refine ⟨hD.no_chord_of_isDirectedCycle hC hx hy, ?_⟩
  rintro ⟨i, rfl, rfl⟩
  have hpos : 0 < C.length := hC.isDirectedPath.length_pos
  by_cases hlast : i.1 + 1 < C.length
  · simpa [Nat.mod_eq_of_lt hlast] using List.isChain_iff_getElem.mp hC.isChain i.1 hlast
  · have hieq : i.1 = C.length - 1 := by omega
    have hmod : (i.1 + 1) % C.length = 0 := by rw [hieq, Nat.sub_add_cancel hpos, Nat.mod_self]
    have h1 : C[i] = C.getLast hC.ne_nil := by
      simp only [Fin.getElem_fin, hieq, List.getLast_eq_getElem]
    have h2 : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos) = C.head hC.ne_nil := by
      simp only [hmod, List.head_eq_getElem_zero]
    rw [h1, h2]; exact hC.adj_getLast_head

private lemma arcCount_induce_eq_card_filter (D : Digraph V) (S : Finset V) :
    (D.induce (S : Set V)).arcCount =
      (@Finset.filter (V × V) (fun a ↦ D.Adj a.1 a.2) (Classical.decPred _) (S ×ˢ S)).card := by
  classical
  rw [arcCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
    (fun p hp ↦ by
      simp only [mem_filter, mem_univ, true_and, induce_adj] at hp
      simp only [mem_filter, mem_product]
      exact ⟨⟨p.1.2, p.2.2⟩, hp⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun q hq ↦ by
      simp only [mem_filter, mem_product] at hq
      exact ⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩),
        by simp only [mem_filter, mem_univ, true_and, induce_adj]; exact hq.2, rfl⟩)

/-- The induced subdigraph on the vertex set of any directed cycle `C` in a minimally strongly
connected finite digraph `D` has exact arc count `C.length`. -/
theorem IsMinimallyStronglyConnected.arcCount_induce_of_isDirectedCycle [DecidableEq V]
    {D : Digraph V} (hD : D.IsMinimallyStronglyConnected) {C : List V} (hC : D.IsDirectedCycle C) :
    (D.induce (C.toFinset : Set V)).arcCount = C.length := by
  classical
  rw [arcCount_induce_eq_card_filter]
  have hpos : 0 < C.length := hC.isDirectedPath.length_pos
  symm
  calc C.length = (Finset.univ : Finset (Fin C.length)).card :=
        (Fintype.card_fin C.length).symm
    _ = (@Finset.filter (V × V) (fun a ↦ D.Adj a.1 a.2) (Classical.decPred _)
          (C.toFinset ×ˢ C.toFinset)).card := by
      refine Finset.card_bij (fun i _ ↦ (C[i], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos)))
        (fun i _ ↦ by
          simp only [mem_filter, mem_product, List.mem_toFinset]
          exact ⟨⟨List.getElem_mem i.isLt, List.getElem_mem (Nat.mod_lt _ hpos)⟩,
            (hD.adj_iff_of_isDirectedCycle hC
              (List.getElem_mem i.isLt) (List.getElem_mem (Nat.mod_lt _ hpos))).mpr ⟨i, rfl, rfl⟩⟩)
        (fun i j _ _ hij ↦ (List.nodup_iff_injective_getElem.mp hC.nodup) (congrArg Prod.fst hij))
        (fun ⟨x, y⟩ hp ↦ by
          simp only [mem_filter, mem_product, List.mem_toFinset] at hp
          obtain ⟨i, rfl, rfl⟩ := hD.no_chord_of_isDirectedCycle hC hp.1.1 hp.1.2 hp.2
          exact ⟨i, Finset.mem_univ i, rfl⟩)

end MinimallyStronglyConnected

/-! ### Section 2: Ear Decomposition of Nontrivial Finite Minimally Strongly Connected Digraphs -/

section EarDecomposition
variable {V : Type*}

private lemma isStronglyConnected_induce_of_isDirectedCycle [DecidableEq V]
    {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    (D.induce (C.toFinset : Set V)).IsStronglyConnected := by
  let C' : List (C.toFinset : Set V) :=
    C.attach.map fun x ↦ ⟨x.1, mem_coe.mpr (List.mem_toFinset.mpr x.2)⟩
  have hC'val : C'.map Subtype.val = C := by simp [C', Function.comp_def]
  have hC' : (D.induce (C.toFinset : Set V)).IsDirectedCycle C' := by
    have hne : C' ≠ [] := fun h ↦ hC.ne_nil (by simpa [h] using hC'val.symm)
    have hnd : C'.Nodup := by have h1 := hC.nodup; rw [← hC'val] at h1; exact h1.of_map Subtype.val
    have hch : C'.IsChain (D.induce (C.toFinset : Set V)).Adj := by
      have h1 := hC.isChain; rw [← hC'val, List.isChain_map] at h1
      exact h1.imp fun _ _ hadj ↦ induce_adj.mpr hadj
    have hcl : (D.induce (C.toFinset : Set V)).Adj (C'.getLast hne) (C'.head hne) := by
      rw [induce_adj]
      have hl : (C'.getLast hne).1 = C.getLast hC.ne_nil := by
        simpa [hC'val] using (List.getLast_map (f := Subtype.val)
          (ne_of_eq_of_ne hC'val hC.ne_nil)).symm
      have hh : (C'.head hne).1 = C.head hC.ne_nil := by
        simpa [hC'val] using (List.head_map (f := Subtype.val)
          (ne_of_eq_of_ne hC'val hC.ne_nil)).symm
      rw [hl, hh]; exact hC.adj_getLast_head
    exact ⟨hne, hnd, hch, hcl⟩
  intro x y
  have hxC : x.1 ∈ C := List.mem_toFinset.mp (Finset.mem_coe.mp x.2)
  have hyC : y.1 ∈ C := List.mem_toFinset.mp (Finset.mem_coe.mp y.2)
  exact isDirectedCycle_reflTransGen_of_mem hC'
    (List.mem_map.mpr ⟨⟨x.1, hxC⟩, List.mem_attach C ⟨x.1, hxC⟩, Subtype.ext rfl⟩)
    (List.mem_map.mpr ⟨⟨y.1, hyC⟩, List.mem_attach C ⟨y.1, hyC⟩, Subtype.ext rfl⟩)

private lemma list_take_drop_split {α : Type*} {L : List α} {w : α} (hw : w ∈ L) :
    ∃ A B : List α, L = A ++ w :: B ∧ w ∉ A := by
  classical induction L with
  | nil => simp at hw
  | cons a t ih =>
    by_cases haw : a = w
    · exact haw ▸ ⟨[], t, rfl, by simp⟩
    · obtain ⟨A, B, hEq, hwA⟩ := ih ((List.mem_cons.mp hw).resolve_left (Ne.symm haw))
      exact ⟨a :: A, B, by rw [hEq]; rfl, by simp [Ne.symm haw, hwA]⟩

private lemma prefix_pathFromTo {D : Digraph V} {P A B : List V} {u v w : V}
    (hP : D.IsDirectedPathFromTo P u v) (hEq : P = A ++ w :: B) :
    D.IsDirectedPathFromTo (A ++ [w]) u w := by
  have hsub : List.Sublist (A ++ [w]) P := by
    rw [hEq]; exact (List.Sublist.refl A).append (List.Sublist.cons_cons w (List.nil_sublist B))
  have hpref : A ++ [w] <+: P := ⟨B, by rw [hEq]; simp [List.append_assoc]⟩
  have hhead : (A ++ [w]).head? = some u := by
    cases A <;> { have h := hP.2.1; rw [hEq] at h; simpa using h }
  exact ⟨⟨by simp, hP.1.nodup.sublist hsub, hP.1.isChain.prefix hpref⟩, hhead, List.getLast?_concat⟩

private lemma pair_pathFromTo {D : Digraph V} {u v : V} (hne : u ≠ v)
    (hadj : D.Adj u v) : D.IsDirectedPathFromTo [u, v] u v :=
  ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩,
    List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩, rfl, rfl⟩

private lemma exists_directedPath_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  classical
  induction h with
  | refl => exact ⟨[u], ⟨isDirectedPath_singleton D u, rfl, rfl⟩⟩
  | @tail x y _ hxy ih =>
    obtain ⟨P, hP⟩ := ih
    if hy : y ∈ P then
      obtain ⟨A, B, hEq, _⟩ := list_take_drop_split hy; exact ⟨A ++ [y], prefix_pathFromTo hP hEq⟩
    else
      have hyx : x ≠ y := fun hEq ↦ hy (hEq ▸ List.mem_of_getLast? hP.2.2)
      exact ⟨P ++ [y], hP.append_tail (pair_pathFromTo hyx hxy) (by simp [hy])⟩

private lemma exists_isDirectedCycle_mem_of_isStronglyConnected [Nontrivial V]
    {D : Digraph V} (hsc : D.IsStronglyConnected) (hloop : D.IsLoopless) (v₀ : V) :
    ∃ C : List V, D.IsDirectedCycle C ∧ v₀ ∈ C ∧ 2 ≤ C.length := by
  obtain ⟨w, hwne⟩ := exists_ne v₀
  obtain ⟨u, hv₀u, -⟩ := (ReflTransGen.cases_head (hsc v₀ w)).resolve_left hwne.symm
  obtain ⟨P, hP⟩ := exists_directedPath_of_reflTransGen (hsc u v₀)
  have hhead : P.head hP.1.ne_nil = u := by
    simpa [List.head?_eq_some_head hP.1.ne_nil] using hP.2.1
  have hlast : P.getLast hP.1.ne_nil = v₀ := by
    simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2
  have hC : D.IsDirectedCycle P := ⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, by rwa [hlast, hhead]⟩
  exact ⟨P, hC, hlast ▸ List.getLast_mem hP.1.ne_nil, hC.two_le_length_of_isLoopless hloop⟩

private lemma exists_directedPath_to_set_aux {D : Digraph V} (A : Set V) :
    ∀ (P : List V) {u : V}, D.IsDirectedPath P → P.head? = some u → u ∉ A →
      (∃ x ∈ P, x ∈ A) →
      ∃ v ∈ A, ∃ Q : List V, Q ⊆ P ∧ D.IsDirectedPathFromTo Q u v ∧ ∀ w ∈ Q.dropLast, w ∉ A
  | [], _, hP, _, _, _ => absurd rfl hP.ne_nil
  | [a], u, _, hhead, hu, ⟨x, hx, hxA⟩ =>
    (hu ((by simpa using hhead : a = u) ▸ (by simpa using hx : x = a) ▸ hxA)).elim
  | a :: b :: t, u, hP, hhead, hu, ⟨x, hx, hxA⟩ => by
    classical
    have hau : a = u := by simpa using hhead
    subst hau
    have hchain_ab : D.Adj a b ∧ (b :: t).IsChain D.Adj := by
      simpa [List.isChain_cons_cons] using hP.isChain
    by_cases hb : b ∈ A
    · refine ⟨b, hb, [a, b], fun z hz ↦ ?_,
        pair_pathFromTo (fun heq ↦ hu (heq ▸ hb)) hchain_ab.1, fun w hw ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b []),
        List.dropLast_singleton, List.mem_singleton] at hw
      exact hw ▸ hu
    · have hex : ∃ y ∈ b :: t, y ∈ A :=
        ⟨x, (List.mem_cons.mp hx).resolve_left fun hxa ↦ hu (hxa ▸ hxA), hxA⟩
      have hP' : D.IsDirectedPath (b :: t) :=
        ⟨List.cons_ne_nil _ _, hP.nodup.of_cons, hchain_ab.2⟩
      obtain ⟨v, hvA, Q, hQsub, hQpath, hQdrop⟩ :=
        exists_directedPath_to_set_aux A (b :: t) hP' rfl hb hex
      have ha_not : a ∉ Q := fun haQ ↦ (List.nodup_cons.mp hP.nodup).1 (hQsub haQ)
      rcases Q with _ | ⟨q₀, qt⟩
      · exact absurd rfl hQpath.1.ne_nil
      · have hq₀ : q₀ = b := by simpa using hQpath.2.1
        rw [hq₀] at ha_not hQsub hQdrop hQpath
        refine ⟨v, hvA, a :: b :: qt, fun z hz ↦ (List.mem_cons.mp hz).elim
          (fun h ↦ h ▸ List.mem_cons_self ..) (fun h ↦ List.mem_cons_of_mem a (hQsub h)),
          ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_not, hQpath.1.nodup⟩,
            List.isChain_cons_cons.mpr ⟨hchain_ab.1, hQpath.1.isChain⟩⟩, rfl,
            by simpa [List.getLast?_cons_cons] using hQpath.2.2⟩, fun w hw ↦ ?_⟩
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b qt), List.mem_cons] at hw
        exact hw.elim (fun hwa ↦ hwa ▸ hu) (hQdrop w)

private lemma exists_directedPath_to_set_of_reflTransGen {D : Digraph V}
    (A : Set V) {u v₀ : V} (hu : u ∉ A) (hv₀ : v₀ ∈ A) (h : ReflTransGen D.Adj u v₀) :
    ∃ v ∈ A, ∃ Q : List V, D.IsDirectedPathFromTo Q u v ∧ ∀ w ∈ Q.dropLast, w ∉ A := by
  obtain ⟨P, hP⟩ := exists_directedPath_of_reflTransGen h
  obtain ⟨v, hvA, Q, -, hQ, hQdrop⟩ :=
    exists_directedPath_to_set_aux A P hP.1 hP.2.1 hu ⟨v₀, List.mem_of_getLast? hP.2.2, hv₀⟩
  exact ⟨v, hvA, Q, hQ, hQdrop⟩

private lemma isStronglyConnected_induce_union_ear [DecidableEq V]
    {D : Digraph V} {S : Finset V} {L : List V} (hL : L ≠ []) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hS : (D.induce (S : Set V)).IsStronglyConnected)
    (hpL : D.Adj p (L.head hL)) (hLch : L.IsChain D.Adj) (hLq : D.Adj (L.getLast hL) q) :
    (D.induce ((S ∪ L.toFinset : Finset V) : Set V)).IsStronglyConnected := by
  let W : Finset V := S ∪ L.toFinset
  have hSW : S ⊆ W := Finset.subset_union_left
  have hLW : ∀ x ∈ L, x ∈ W := fun x hx ↦ Finset.mem_union_right S (List.mem_toFinset.mpr hx)
  have hliftS : ∀ {x y : V} (hx : x ∈ S) (hy : y ∈ S),
      ReflTransGen (D.induce (W : Set V)).Adj ⟨x, hSW hx⟩ ⟨y, hSW hy⟩ := by
    intro x y hx hy
    suffices haux : ∀ {a b : (S : Set V)}, ReflTransGen (D.induce (S : Set V)).Adj a b →
        ReflTransGen (D.induce (W : Set V)).Adj ⟨a.1, hSW a.2⟩ ⟨b.1, hSW b.2⟩ from
      haux (hS ⟨x, hx⟩ ⟨y, hy⟩)
    intro a b hab; induction hab with
    | refl => exact .refl
    | tail _ hstep ih =>
      have hadj : D.Adj _ _ := induce_adj.mp hstep
      exact ih.tail (induce_adj.mpr hadj)
  have hfromP : ∀ (k : ℕ) (hk : k < L.length), ReflTransGen (D.induce (W : Set V)).Adj
      ⟨p, hSW hp⟩ ⟨L[k], hLW L[k] (List.getElem_mem hk)⟩ := by
    intro k hk; induction k with
    | zero => refine .single (induce_adj.mpr ?_); simpa [List.head_eq_getElem_zero] using hpL
    | succ k ih =>
      exact (ih (by omega)).tail (induce_adj.mpr (List.isChain_iff_getElem.mp hLch k hk))
  have htoQ : ∀ (d k : ℕ) (hk : k < L.length), L.length - 1 - k = d →
      ReflTransGen (D.induce (W : Set V)).Adj
        ⟨L[k], hLW L[k] (List.getElem_mem hk)⟩ ⟨q, hSW hq⟩ := by
    intro d; induction d with
    | zero =>
      intro k hk hd; have hkeq : k = L.length - 1 := by omega
      subst hkeq; refine .single (induce_adj.mpr ?_); simpa [List.getLast_eq_getElem] using hLq
    | succ d ih =>
      intro k hk hd; have hk1 : k + 1 < L.length := by omega
      exact .head (induce_adj.mpr (List.isChain_iff_getElem.mp hLch k hk1))
        (ih (k + 1) hk1 (by omega))
  intro u v
  have huq : ReflTransGen (D.induce (W : Set V)).Adj u ⟨q, hSW hq⟩ := by
    rcases Finset.mem_union.mp u.2 with huS | huL
    · exact hliftS huS hq
    · obtain ⟨k, hk, hku⟩ := List.getElem_of_mem (List.mem_toFinset.mp huL)
      rw [show u = ⟨L[k], hLW L[k] (List.getElem_mem hk)⟩ from Subtype.ext hku.symm]
      exact htoQ (L.length - 1 - k) k hk rfl
  have hpv : ReflTransGen (D.induce (W : Set V)).Adj ⟨p, hSW hp⟩ v := by
    rcases Finset.mem_union.mp v.2 with hvS | hvL
    · exact hliftS hp hvS
    · obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvL)
      rw [show v = ⟨L[k], hLW L[k] (List.getElem_mem hk)⟩ from Subtype.ext hkv.symm]
      exact hfromP k hk
  exact huq.trans ((hliftS hq hp).trans hpv)

private lemma map_fst_zip_tail {α : Type*} :
    ∀ (L : List α), (L.zip L.tail).map Prod.fst = L.dropLast
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t)]
    exact congrArg (a :: ·) (map_fst_zip_tail (b :: t))

private lemma mem_toFinset_zip_tail_iff {α : Type*} [DecidableEq α] {L : List α} {x y : α} :
    (x, y) ∈ (L.zip L.tail).toFinset ↔
      ∃ (j : ℕ) (hj : j + 1 < L.length), L[j] = x ∧ L[j + 1] = y := by
  rw [List.mem_toFinset]; constructor
  · intro h; obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
    simp only [List.length_zip, List.length_tail] at hk
    rw [List.getElem_zip, List.getElem_tail] at hget
    exact ⟨k, by omega, congrArg Prod.fst hget, congrArg Prod.snd hget⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    have hk : j < (L.zip L.tail).length := by simp only [List.length_zip, List.length_tail]; omega
    exact (by rw [List.getElem_zip, List.getElem_tail] : (L.zip L.tail)[j]'hk = (L[j], L[j + 1])) ▸
      List.getElem_mem hk

private lemma card_earArcs_eq [DecidableEq V] {S : Finset V} {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) {L : List V} (hL : L ≠ []) (hLnd : L.Nodup)
    (hLdisj : ∀ x ∈ L, x ∉ S) :
    ({(p, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset).card = L.length + 1 := by
  have hzip_nd : (L.zip L.tail).Nodup := by
    refine List.Nodup.of_map Prod.fst ?_; rw [map_fst_zip_tail]
    exact hLnd.sublist (List.dropLast_prefix L).sublist
  have hzip_card : (L.zip L.tail).toFinset.card = L.length - 1 := by
    rw [List.toFinset_card_of_nodup hzip_nd, List.length_zip, List.length_tail]; omega
  have hne_ends : (p, L.head hL) ≠ (L.getLast hL, q) := by
    intro h
    have h1 : p = L.getLast hL := congrArg Prod.fst h
    exact hLdisj (L.getLast hL) (List.getLast_mem hL) (h1 ▸ hp)
  have hnot1 : (p, L.head hL) ∉ (L.zip L.tail).toFinset := fun h ↦ by
    obtain ⟨j, hj, hjx, _⟩ := mem_toFinset_zip_tail_iff.mp h
    exact hLdisj L[j] (List.getElem_mem (by omega)) (hjx.symm ▸ hp)
  have hnot2 : (L.getLast hL, q) ∉ (L.zip L.tail).toFinset := fun h ↦ by
    obtain ⟨j, hj, _, hjy⟩ := mem_toFinset_zip_tail_iff.mp h
    exact hLdisj L[j + 1] (List.getElem_mem hj) (hjy.symm ▸ hq)
  have hdisj : Disjoint ({(p, L.head hL), (L.getLast hL, q)} : Finset (V × V))
      (L.zip L.tail).toFinset := Finset.disjoint_left.mpr fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_ends, hzip_card]
  have hpos : 1 ≤ L.length := List.length_pos_iff.mpr hL; omega

private lemma arcCount_induce_split (D : Digraph V) {S T : Finset V} (hST : S ⊆ T) :
    (D.induce (T : Set V)).arcCount = (D.induce (S : Set V)).arcCount +
      (@Finset.filter (V × V) (fun a ↦ D.Adj a.1 a.2 ∧ ¬ (a.1 ∈ S ∧ a.2 ∈ S))
        (Classical.decPred _) (T ×ˢ T)).card := by
  classical
  rw [arcCount_induce_eq_card_filter D T, arcCount_induce_eq_card_filter D S]
  let A_S := @Finset.filter (V × V) (fun a ↦ D.Adj a.1 a.2) (Classical.decPred _) (S ×ˢ S)
  let A_new := @Finset.filter (V × V)
    (fun a ↦ D.Adj a.1 a.2 ∧ ¬ (a.1 ∈ S ∧ a.2 ∈ S)) (Classical.decPred _) (T ×ˢ T)
  have hdisj : Disjoint A_S A_new := Finset.disjoint_left.mpr fun a haS haNew ↦ by
    simp only [A_S, A_new, mem_filter, mem_product] at haS haNew; exact haNew.2.2 haS.1
  have hunion : (@Finset.filter (V × V) (fun a ↦ D.Adj a.1 a.2) (Classical.decPred _) (T ×ˢ T)) =
      A_S ∪ A_new := by
    ext ⟨x, y⟩; simp only [A_S, A_new, mem_union, mem_filter, mem_product]
    exact ⟨fun ⟨hxyT, hxy⟩ ↦ if h : x ∈ S ∧ y ∈ S then .inl ⟨h, hxy⟩ else .inr ⟨hxyT, hxy, h⟩,
      fun h ↦ h.elim (fun ⟨⟨hx, hy⟩, hxy⟩ ↦ ⟨⟨hST hx, hST hy⟩, hxy⟩)
        (fun ⟨hT, hxy, _⟩ ↦ ⟨hT, hxy⟩)⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- **Minimal ear step**: if `D` is minimally strongly connected, `S ⊂ T` with `S.Nonempty`, both
`D.induce S` and `D.induce T` are strongly connected, and no strictly intermediate `W`
(`S ⊂ W ⊂ T`) induces a strongly connected subdigraph, then `T \ S` is spanned by a single
directed ear `(p, L, q)` with `p, q ∈ S` whose `L.length + 1` arcs are precisely the arcs in
`T ×ˢ T` outside `S ×ˢ S`. -/
theorem IsMinimallyStronglyConnected.exists_ear_of_minimal_ssubset [DecidableEq V]
    {D : Digraph V} (hD : D.IsMinimallyStronglyConnected)
    {S T : Finset V} (hSne : S.Nonempty) (hST : S ⊂ T)
    (hS_sc : (D.induce (S : Set V)).IsStronglyConnected)
    (hT_sc : (D.induce (T : Set V)).IsStronglyConnected)
    (hmin : ¬ ∃ W : Finset V, S ⊂ W ∧ W ⊂ T ∧ (D.induce (W : Set V)).IsStronglyConnected) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ (L : List V) (hL : L ≠ []),
      L.Nodup ∧ L.toFinset = T \ S ∧ D.Adj p (L.head hL) ∧ L.IsChain D.Adj ∧
      D.Adj (L.getLast hL) q ∧
      @Finset.filter (V × V)
        (fun a ↦ D.Adj a.1 a.2 ∧ ¬ (a.1 ∈ S ∧ a.2 ∈ S))
        (Classical.decPred _) (T ×ˢ T) =
        {(p, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset ∧
      ({(p, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset).card = L.length + 1 ∧
      (D.induce (T : Set V)).arcCount = (D.induce (S : Set V)).arcCount + (T \ S).card + 1 := by
  let S_T : Set (T : Set V) := {x : (T : Set V) | x.1 ∈ S}
  have hST_ne : S_T.Nonempty := let ⟨s₀, hs₀⟩ := hSne; ⟨⟨s₀, mem_coe.mpr (hST.subset hs₀)⟩, hs₀⟩
  have hST_nu : S_T ≠ Set.univ := fun hEq ↦ by
    obtain ⟨z, hzT, hzS⟩ := Finset.exists_of_ssubset hST
    exact hzS (show (⟨z, mem_coe.mpr hzT⟩ : (T : Set V)) ∈ S_T from hEq ▸ trivial)
  obtain ⟨p', hp'S, x₁', hx₁'S, hp'x₁'⟩ := hT_sc.exists_adj_mem_notMem hST_ne hST_nu
  have hpS : p'.1 ∈ S := hp'S
  have hpx₁ : D.Adj p'.1 x₁'.1 := induce_adj.mp hp'x₁'
  obtain ⟨q', hq'S, Q', hQ', hQ'drop⟩ :=
    exists_directedPath_to_set_of_reflTransGen S_T hx₁'S hp'S (hT_sc x₁' p')
  let q : V := q'.1
  have hqS : q ∈ S := hq'S
  let Q : List V := Q'.map Subtype.val
  have hQ : D.IsDirectedPathFromTo Q x₁'.1 q := hQ'.map_subtypeVal
  have hQT : ∀ w ∈ Q, w ∈ T := fun w hw ↦ by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hw; exact mem_coe.mp z.2
  have hQdrop : ∀ w ∈ Q.dropLast, w ∉ S := fun w hw ↦ by
    have hw' : w ∈ Q'.dropLast.map Subtype.val := by simpa [Q, List.map_dropLast] using hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw'; exact hQ'drop z hz
  have hQlen : 2 ≤ Q.length := by
    rcases Q' with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd rfl hQ'.1.ne_nil
    · exact (hx₁'S ((by simpa using hQ'.2.1 : a = x₁') ▸
        (by simpa using hQ'.2.2 : a = q') ▸ hq'S)).elim
    · simp [Q]
  let L : List V := Q.dropLast
  have hL : L ≠ [] := List.ne_nil_of_length_pos (by simp [L]; omega)
  have hLnd : L.Nodup := hQ.1.nodup.sublist (List.dropLast_prefix Q).sublist
  have hLch : L.IsChain D.Adj := hQ.1.isChain.prefix (List.dropLast_prefix Q)
  have hLT : ∀ w ∈ L, w ∈ T := fun w hw ↦ hQT w (List.mem_of_mem_dropLast hw)
  have hLnotS : ∀ w ∈ L, w ∉ S := hQdrop
  have hQeq : Q = L ++ [q] := by
    have hl : Q.getLast hQ.1.ne_nil = q := by
      simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil] using hQ.2.2
    exact hl ▸ (List.dropLast_append_getLast hQ.1.ne_nil).symm
  have hLhead : L.head hL = x₁'.1 := by
    have hQh : Q.head hQ.1.ne_nil = x₁'.1 := by
      simpa [List.head?_eq_some_head hQ.1.ne_nil] using hQ.2.1
    rw [← hQh]; have hQhead' : Q.head hQ.1.ne_nil =
        (L ++ [q]).head (List.append_ne_nil_of_left_ne_nil hL _) := by congr 1
    rw [hQhead', List.head_append_of_ne_nil hL]
  have hpL : D.Adj p'.1 (L.head hL) := hLhead.symm ▸ hpx₁
  have hLq : D.Adj (L.getLast hL) q := by
    have hch := hQ.1.isChain; rw [hQeq, List.isChain_append] at hch
    exact hch.2.2 (L.getLast hL) (List.getLast?_eq_some_getLast hL) q rfl
  let W : Finset V := S ∪ L.toFinset
  have hSW : S ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
    hLnotS (L.head hL) (List.head_mem hL)
      (heq ▸ Finset.mem_union_right S (List.mem_toFinset.mpr (List.head_mem hL)))⟩
  have hWT : W ⊆ T := Finset.union_subset hST.subset fun w hw ↦ hLT w (List.mem_toFinset.mp hw)
  have hW_sc : (D.induce (W : Set V)).IsStronglyConnected :=
    isStronglyConnected_induce_union_ear hL hpS hqS hS_sc hpL hLch hLq
  have hWT_eq : W = T := hWT.eq_or_ssubset.elim id fun hss ↦ (hmin ⟨W, hSW, hss, hW_sc⟩).elim
  have hLfin : L.toFinset = T \ S := by
    rw [← hWT_eq, Finset.union_sdiff_cancel_left]
    exact Finset.disjoint_left.mpr fun x hxS hxL ↦ hLnotS x (List.mem_toFinset.mp hxL) hxS
  let earSet : Finset (V × V) := {(p'.1, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset
  have hear_eq :
      (@Finset.filter (V × V) (fun a ↦ D.Adj a.1 a.2 ∧ ¬ (a.1 ∈ S ∧ a.2 ∈ S))
        (Classical.decPred _) (T ×ˢ T)) = earSet := by
    ext ⟨x, y⟩; simp only [mem_filter, mem_product]; constructor
    · rintro ⟨⟨hxT, hyT⟩, hxy, hnotS⟩; by_contra hnot_ear
      let D' : Digraph V := D \ ofArcSet {(x, y)}
      have hS_sc' : (D'.induce (S : Set V)).IsStronglyConnected := by
        have hEqS : D'.induce (S : Set V) = D.induce (S : Set V) := by
          ext a b; dsimp only [D']
          simp only [induce_adj, sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨ha, hb⟩ ↦ hnotS ⟨ha ▸ a.2, hb ▸ b.2⟩⟩⟩
        rw [hEqS]; exact hS_sc
      have hpL' : D'.Adj p'.1 (L.head hL) := by
        rw [sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff]
        exact ⟨hpL, fun h ↦ hnot_ear (Finset.mem_union_left _ (by simp [h]))⟩
      have hLq' : D'.Adj (L.getLast hL) q := by
        rw [sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff]
        exact ⟨hLq, fun h ↦ hnot_ear (Finset.mem_union_left _ (by simp [h]))⟩
      have hLch' : L.IsChain D'.Adj := List.isChain_iff_getElem.mpr fun j hj ↦ by
        rw [sdiff_adj, ofArcSet_adj, Set.mem_singleton_iff]
        exact ⟨List.isChain_iff_getElem.mp hLch j hj, fun h ↦ hnot_ear (Finset.mem_union_right _
          (mem_toFinset_zip_tail_iff.mpr ⟨j, hj, congrArg Prod.fst h, congrArg Prod.snd h⟩))⟩
      have hT_sc' : (D'.induce (T : Set V)).IsStronglyConnected :=
        hWT_eq ▸ isStronglyConnected_induce_union_ear hL hpS hqS hS_sc' hpL' hLch' hLq'
      have hreach_xy : ReflTransGen D'.Adj x y := by
        suffices haux : ∀ {a b : (T : Set V)}, ReflTransGen (D'.induce (T : Set V)).Adj a b →
            ReflTransGen D'.Adj a.1 b.1 from haux (hT_sc' ⟨x, hxT⟩ ⟨y, hyT⟩)
        intro a b hab; induction hab with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (induce_adj.mp hstep)
      exact hD.not_isStronglyConnected_sdiff_singleton hxy fun u v ↦
        reflTransGen_sdiff_singleton_of_reflTransGen hreach_xy (hD.isStronglyConnected u v)
    · intro hmem
      simp only [earSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hmem
      rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hzip
      · exact ⟨⟨hST.subset hpS, hLT _ (List.head_mem hL)⟩, hpL,
          fun ⟨_, h⟩ ↦ hLnotS _ (List.head_mem hL) h⟩
      · exact ⟨⟨hLT _ (List.getLast_mem hL), hST.subset hqS⟩, hLq,
          fun ⟨h, _⟩ ↦ hLnotS _ (List.getLast_mem hL) h⟩
      · obtain ⟨j, hj, rfl, rfl⟩ := mem_toFinset_zip_tail_iff.mp hzip
        exact ⟨⟨hLT _ (List.getElem_mem (by omega)), hLT _ (List.getElem_mem hj)⟩,
          List.isChain_iff_getElem.mp hLch j hj,
          fun ⟨h, _⟩ ↦ hLnotS _ (List.getElem_mem (by omega)) h⟩
  have hear_card : earSet.card = L.length + 1 := card_earArcs_eq hpS hqS hL hLnd hLnotS
  have harc : (D.induce (T : Set V)).arcCount =
      (D.induce (S : Set V)).arcCount + (T \ S).card + 1 := by
    rw [arcCount_induce_split D hST.subset, hear_eq, hear_card, ← hLfin,
      List.toFinset_card_of_nodup hLnd]; omega
  exact ⟨p'.1, hpS, q, hqS, L, hL, hLnd, hLfin, hpL, hLch, hLq, hear_eq, hear_card, harc⟩

private lemma isStronglyConnected_induce_univ [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    (D.induce ((Finset.univ : Finset V) : Set V)).IsStronglyConnected := by
  intro u v
  suffices haux : ∀ {a b : V} (ha : a ∈ (Finset.univ : Finset V))
      (hb : b ∈ (Finset.univ : Finset V)), ReflTransGen D.Adj a b →
      ReflTransGen (D.induce ((Finset.univ : Finset V) : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
    haux u.2 v.2 (hD u.1 v.1)
  intro a b ha hb hab; induction hab with
  | refl => exact .refl
  | @tail x y _ hxy ih => exact (ih (Finset.mem_univ x)).tail (induce_adj.mpr hxy)

private lemma exists_ear_chain_from [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsMinimallyStronglyConnected) :
    ∀ (n : ℕ) (S : Finset V), Fintype.card V - S.card ≤ n → S.Nonempty →
      (D.induce (S : Set V)).IsStronglyConnected →
      ∃ (Vs : List (Finset V)) (hVs : Vs ≠ []),
        Vs.head hVs = S ∧ Vs.getLast hVs = Finset.univ ∧ Vs.IsChain (· ⊂ ·) ∧
        (∀ T ∈ Vs, (D.induce (T : Set V)).IsStronglyConnected) ∧
        (∀ (i : ℕ) (hi : i + 1 < Vs.length),
          ¬ ∃ W : Finset V, Vs[i] ⊂ W ∧ W ⊂ Vs[i + 1] ∧
            (D.induce (W : Set V)).IsStronglyConnected) ∧
        (∀ (i : ℕ) (hi : i + 1 < Vs.length),
          ∃ p ∈ Vs[i], ∃ q ∈ Vs[i], ∃ (L : List V) (hL : L ≠ []),
            L.Nodup ∧ L.toFinset = Vs[i + 1] \ Vs[i] ∧
            @Finset.filter (V × V)
              (fun a ↦ D.Adj a.1 a.2 ∧ ¬ (a.1 ∈ Vs[i] ∧ a.2 ∈ Vs[i]))
              (Classical.decPred _) (Vs[i + 1] ×ˢ Vs[i + 1]) =
              {(p, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset ∧
            ({(p, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset).card =
              L.length + 1 ∧
            (D.induce (Vs[i + 1] : Set V)).arcCount =
              (D.induce (Vs[i] : Set V)).arcCount + (Vs[i + 1] \ Vs[i]).card + 1)
  | n, S, hn, hSne, hS_sc => by
    classical
    by_cases huniv : S = Finset.univ
    · subst huniv
      exact ⟨[Finset.univ], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _,
        fun T hT ↦ (List.mem_singleton.mp hT) ▸ hS_sc, fun _ hi ↦ by simp at hi,
        fun _ hi ↦ by simp at hi⟩
    · have hSuniv : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr huniv
      have hcard_lt : S.card < Fintype.card V := by
        simpa [Finset.card_univ] using Finset.card_lt_card hSuniv
      cases n with
      | zero => omega
      | succ m =>
        let cands : Finset (Finset V) := Finset.univ.filter fun T : Finset V ↦
          S ⊂ T ∧ (D.induce (T : Set V)).IsStronglyConnected
        have hcands_ne : cands.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hSuniv, isStronglyConnected_induce_univ hD.isStronglyConnected⟩⟩
        obtain ⟨T, hTcands, hTmin⟩ := cands.exists_min_image Finset.card hcands_ne
        have hST : S ⊂ T := (Finset.mem_filter.mp hTcands).2.1
        have hT_sc : (D.induce (T : Set V)).IsStronglyConnected :=
          (Finset.mem_filter.mp hTcands).2.2
        have hmin_W : ¬ ∃ W : Finset V, S ⊂ W ∧ W ⊂ T ∧
            (D.induce (W : Set V)).IsStronglyConnected := by
          rintro ⟨W, hSW, hWT, hW_sc⟩
          have := hTmin W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSW, hW_sc⟩)
          have := Finset.card_lt_card hWT; omega
        have hTcard_le : Fintype.card V - T.card ≤ m := by
          have := Finset.card_lt_card hST; omega
        obtain ⟨Vs', hVs', hVs'head, hVs'last, hVs'ch, hVs'sc, hVs'min, hVs'ear⟩ :=
          exists_ear_chain_from hD m T hTcard_le (hSne.mono hST.subset) hT_sc
        obtain ⟨p, hpS, q, hqS, L, hL, hLnd, hLfin, -, -, -, hear_eq, hear_card, harc⟩ :=
          hD.exists_ear_of_minimal_ssubset hSne hST hS_sc hT_sc hmin_W
        refine ⟨S :: Vs', List.cons_ne_nil _ _, rfl,
          by simpa [List.getLast_cons hVs'] using hVs'last,
          hVs'ch.isChain_cons (fun _ ↦ by simpa [hVs'head] using hST),
          fun U hU ↦ (List.mem_cons.mp hU).elim (· ▸ hS_sc) (hVs'sc U), ?_, ?_⟩
        · intro i hi; cases i with
          | zero =>
            have h1 : (S :: Vs')[1] = T := by
              change Vs'[0]'(by simpa using hi) = T; rw [← List.head_eq_getElem_zero hVs', hVs'head]
            simpa [h1] using hmin_W
          | succ j => exact hVs'min j (by simpa using hi)
        · intro i hi; cases i with
          | zero =>
            have h1 : (S :: Vs')[1] = T := by
              change Vs'[0]'(by simpa using hi) = T; rw [← List.head_eq_getElem_zero hVs', hVs'head]
            refine ⟨p, hpS, q, hqS, L, hL, hLnd, ?_, ?_, hear_card, ?_⟩ <;> rw [h1]
            exacts [hLfin, hear_eq, harc]
          | succ j => exact hVs'ear j (by simpa using hi)

/-- **Ear decomposition of nontrivial finite minimally strongly connected digraphs**:
for any minimally strongly connected digraph `D` on a nontrivial finite vertex type `V` and any
base vertex `v₀ : V`, there exists a nonempty strictly increasing chain `Vs` of vertex subsets
starting from a chordless directed cycle `C` containing `v₀` (with `2 ≤ (Vs.head hVs).card` and
`(D.induce (Vs.head hVs : Set V)).arcCount = (Vs.head hVs).card`) and ending at `Finset.univ`,
such that every `S ∈ Vs` induces a strongly connected subdigraph, no strictly intermediate
strongly connected induced subdigraph lies between `Vs[i]` and `Vs[i + 1]`, and each step adds
exactly one ear of `(Vs[i + 1] \ Vs[i]).card + 1` arcs. -/
theorem IsMinimallyStronglyConnected.exists_ear_decomposition
    [Fintype V] [DecidableEq V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsMinimallyStronglyConnected) (v₀ : V) :
    ∃ (Vs : List (Finset V)) (hVs : Vs ≠ []),
      Vs.IsChain (· ⊂ ·) ∧
      v₀ ∈ Vs.head hVs ∧
      Vs.getLast hVs = Finset.univ ∧
      2 ≤ (Vs.head hVs).card ∧
      (∃ C : List V, C.Nodup ∧ C.toFinset = Vs.head hVs ∧ D.IsDirectedCycle C ∧
        (∀ x ∈ Vs.head hVs, ∀ y ∈ Vs.head hVs,
          D.Adj x y ↔ ∃ i : Fin C.length, C[i] = x ∧
            C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y)) ∧
      (D.induce (Vs.head hVs : Set V)).arcCount = (Vs.head hVs).card ∧
      (∀ S ∈ Vs, (D.induce (S : Set V)).IsStronglyConnected) ∧
      (∀ (i : ℕ) (hi : i + 1 < Vs.length),
        ¬ ∃ W : Finset V, Vs[i] ⊂ W ∧ W ⊂ Vs[i + 1] ∧
          (D.induce (W : Set V)).IsStronglyConnected) ∧
      (∀ (i : ℕ) (hi : i + 1 < Vs.length),
        ∃ p ∈ Vs[i], ∃ q ∈ Vs[i], ∃ (L : List V) (hL : L ≠ []),
          L.Nodup ∧ L.toFinset = Vs[i + 1] \ Vs[i] ∧
          @Finset.filter (V × V)
            (fun a ↦ D.Adj a.1 a.2 ∧ ¬ (a.1 ∈ Vs[i] ∧ a.2 ∈ Vs[i]))
            (Classical.decPred _) (Vs[i + 1] ×ˢ Vs[i + 1]) =
            {(p, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset ∧
          ({(p, L.head hL), (L.getLast hL, q)} ∪ (L.zip L.tail).toFinset).card = L.length + 1 ∧
          (D.induce (Vs[i + 1] : Set V)).arcCount =
            (D.induce (Vs[i] : Set V)).arcCount + (Vs[i + 1] \ Vs[i]).card + 1) := by
  obtain ⟨C, hC, hv₀C, hClen⟩ :=
    exists_isDirectedCycle_mem_of_isStronglyConnected hD.isStronglyConnected hD.isLoopless v₀
  let V₀ : Finset V := C.toFinset
  have hV₀_ne : V₀.Nonempty := ⟨v₀, List.mem_toFinset.mpr hv₀C⟩
  have hV₀_sc : (D.induce (V₀ : Set V)).IsStronglyConnected :=
    isStronglyConnected_induce_of_isDirectedCycle hC
  obtain ⟨Vs, hVs, hVs_head, hVs_last, hVs_ch, hVs_sc, hVs_min, hVs_ear⟩ :=
    exists_ear_chain_from hD (Fintype.card V - V₀.card) V₀ le_rfl hV₀_ne hV₀_sc
  have hV₀_card : V₀.card = C.length := List.toFinset_card_of_nodup hC.nodup
  have hV₀_arc : (D.induce (V₀ : Set V)).arcCount = V₀.card := by
    rw [hD.arcCount_induce_of_isDirectedCycle hC, hV₀_card]
  refine ⟨Vs, hVs, hVs_ch, hVs_head ▸ List.mem_toFinset.mpr hv₀C, hVs_last,
    by rw [hVs_head, hV₀_card]; exact hClen, ?_, by rw [hVs_head]; exact hV₀_arc,
    hVs_sc, hVs_min, hVs_ear⟩
  refine ⟨C, hC.nodup, hVs_head.symm, hC, fun x hx y hy ↦ ?_⟩
  rw [hVs_head] at hx hy
  exact hD.adj_iff_of_isDirectedCycle hC (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)

end EarDecomposition

/-! ### Section 3: The `2n - 2` Arc-Count Upper Bound -/

section ArcCountBound

private lemma arcCount_induce_univ {V : Type*} [Fintype V] (D : Digraph V) :
    (D.induce ((Finset.univ : Finset V) : Set V)).arcCount = D.arcCount := by
  let φ : (D.induce ((Finset.univ : Finset V) : Set V)).Iso D :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := induce_adj.symm }
  exact φ.arcCount_eq.symm

/-- **Arc-count upper bound for minimally strongly connected digraphs**: every minimally strongly
connected digraph on a nonempty finite vertex type `V` satisfies `D.arcCount ≤ 2 * |V| - 2`. -/
theorem IsMinimallyStronglyConnected.arcCount_le {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsMinimallyStronglyConnected) :
    D.arcCount ≤ 2 * Fintype.card V - 2 := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hbot : D = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      rw [Subsingleton.elim u v]; exact hD.isLoopless v
    subst hbot; rw [arcCount_bot]; exact Nat.zero_le _
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨Vs, hVs, hVs_ch, -, hVs_last, hcard0, -, harc0, -, -, hVs_ear⟩ :=
      hD.exists_ear_decomposition v₀
    have hinv : ∀ (i : ℕ) (hi : i < Vs.length),
        2 ≤ Vs[i].card ∧ (D.induce (Vs[i] : Set V)).arcCount ≤ 2 * Vs[i].card - 2 := by
      intro i hi; induction i with
      | zero =>
        rw [show Vs[0] = Vs.head hVs from (List.head_eq_getElem_zero hVs).symm, harc0]
        exact ⟨hcard0, by omega⟩
      | succ k ih =>
        obtain ⟨hk_card, hk_arc⟩ := ih (Nat.lt_of_succ_lt hi)
        have hss : Vs[k] ⊂ Vs[k + 1] := List.isChain_iff_getElem.mp hVs_ch k hi
        obtain ⟨-, -, -, -, L, hL, -, hLfin, -, -, harc_succ⟩ := hVs_ear k hi
        have hcard_sdiff : 1 ≤ (Vs[k + 1] \ Vs[k]).card :=
          Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hss.not_subset)
        have hcard_succ : Vs[k + 1].card = Vs[k].card + (Vs[k + 1] \ Vs[k]).card := by
          rw [← Finset.card_sdiff_add_card_inter Vs[k + 1] Vs[k],
            Finset.inter_eq_right.mpr hss.subset]; omega
        rw [harc_succ, hcard_succ]; exact ⟨by omega, by omega⟩
    have hpos : 0 < Vs.length := List.length_pos_iff.mpr hVs
    have hlast_idx := hinv (Vs.length - 1) (Nat.sub_lt hpos Nat.one_pos)
    have hlast_eq : Vs[Vs.length - 1] = Finset.univ := by
      rw [← List.getLast_eq_getElem hVs, hVs_last]
    rw [hlast_eq, arcCount_induce_univ, Finset.card_univ] at hlast_idx
    exact hlast_idx.2

/-- Every directed cycle `directedCycle n` of order `n ≥ 2` is minimally strongly connected. -/
theorem isMinimallyStronglyConnected_directedCycle {n : ℕ} (hn : 2 ≤ n) :
    (directedCycle n).IsMinimallyStronglyConnected := by
  have hham : (directedCycle n).HasDirectedHamiltonCycle :=
    hasDirectedHamiltonCycle_cycle (by omega)
  refine ⟨isStronglyConnected_iff_quiver.mpr hham.isStronglyConnected, fun u v huv hsc ↦ ?_⟩
  have hne : u ≠ v := (isLoopless_directedCycle hn).ne_of_adj huv
  have hno_out : ∀ w : Fin n, ¬ ((directedCycle n) \ ofArcSet {(u, v)}).Adj u w := by
    intro w ⟨huw, hnot⟩; rw [directedCycle_adj] at huv huw
    apply hnot; rw [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨rfl, Fin.ext (huw.symm.trans huv)⟩
  obtain ⟨w, huw, -⟩ := (ReflTransGen.cases_head (hsc u v)).resolve_left hne
  exact hno_out w huw

/-- Every directed cycle `directedCycle n` of order `n ≥ 1` has exact arc count `n`. -/
theorem arcCount_directedCycle {n : ℕ} (hn : 1 ≤ n) : (directedCycle n).arcCount = n := by
  rw [← sum_outDegree_eq_arcCount]
  have hdeg : ∀ u : Fin n, (directedCycle n).outDegree u = 1 := fun u ↦ by
    classical
    rw [outDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun w : Fin n ↦ (directedCycle n).Adj u w) =
        {⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        directedCycle_adj, Fin.ext_iff]; exact eq_comm
    rw [hfilt, Finset.card_singleton]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

end ArcCountBound

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `directedCycle 3` is minimally strongly connected with
`arcCount = 3 ≤ 4 = 2 * 3 - 2`. -/
theorem isMinimallyStronglyConnected_directedCycle_fin3 :
    (directedCycle 3).IsMinimallyStronglyConnected ∧
      (directedCycle 3).arcCount = 3 ∧
      (directedCycle 3).arcCount ≤ 2 * Fintype.card (Fin 3) - 2 := by
  have hm := isMinimallyStronglyConnected_directedCycle (n := 3) (by decide)
  exact ⟨hm, arcCount_directedCycle (by decide), hm.arcCount_le⟩

/-- Sharpness boundary witness on `Fin 1`: the 1-vertex empty digraph `(⊥ : Digraph (Fin 1))`
is minimally strongly connected with `arcCount = 0 = 2 * 1 - 2`, yet contains no directed cycle
(witnessing the `[Nontrivial V]` requirement for `(P1)` in `exists_ear_decomposition`). -/
theorem isMinimallyStronglyConnected_bot_fin1_witness :
    (⊥ : Digraph (Fin 1)).IsMinimallyStronglyConnected ∧
      (⊥ : Digraph (Fin 1)).arcCount = 0 ∧
      ¬ ∃ C : List (Fin 1), (⊥ : Digraph (Fin 1)).IsDirectedCycle C :=
  ⟨isMinimallyStronglyConnected_bot_of_subsingleton, arcCount_bot,
    fun ⟨_, hC⟩ ↦ hC.adj_getLast_head⟩

/-- Non-minimality sharpness witness on `Fin 3`: the complete loopless digraph
`(⊤ : Digraph (Fin 3)).loopless` is strongly connected with `arcCount = 6 > 4`, hence fails to be
minimally strongly connected by `IsMinimallyStronglyConnected.arcCount_le`. -/
theorem not_isMinimallyStronglyConnected_top_loopless_fin3_witness :
    (⊤ : Digraph (Fin 3)).loopless.IsStronglyConnected ∧
      (⊤ : Digraph (Fin 3)).loopless.arcCount = 6 ∧
      2 * Fintype.card (Fin 3) - 2 < (⊤ : Digraph (Fin 3)).loopless.arcCount ∧
      ¬ (⊤ : Digraph (Fin 3)).loopless.IsMinimallyStronglyConnected := by
  have hsc : (⊤ : Digraph (Fin 3)).loopless.IsStronglyConnected := fun u v ↦ by
    by_cases huv : u = v; exacts [huv ▸ .refl, .single ⟨trivial, huv⟩]
  have harc : (⊤ : Digraph (Fin 3)).loopless.arcCount = 6 := by
    have hdec : DecidableRel (⊤ : Digraph (Fin 3)).loopless.Adj := fun u v ↦
      inferInstanceAs (Decidable (True ∧ u ≠ v))
    rw [arcCount_eq_card_filter (D := (⊤ : Digraph (Fin 3)).loopless)]
    simp only [loopless_adj, top_adj, true_and]; decide
  have hlt : 2 * Fintype.card (Fin 3) - 2 < (⊤ : Digraph (Fin 3)).loopless.arcCount := by
    rw [harc, Fintype.card_fin]; decide
  exact ⟨hsc, harc, hlt, fun hm ↦ by have hle := hm.arcCount_le; omega⟩

end Witnesses

end Digraph
