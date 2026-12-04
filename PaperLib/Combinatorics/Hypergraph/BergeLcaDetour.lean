module

public import PaperLib.Combinatorics.Hypergraph.BergeBfsTree

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Rainbow Lowest-Common-Ancestor Tree Detours in Linear `3`-Uniform Hypergraphs

This module constructs BFS ancestor walks `bfsTreeWalk`, lowest common ancestor depths
`bfsLcaDepth`, and rainbow LCA detour paths `IsLinear.rainbowDetour` (`Q(u, v)`) in linear
`3`-uniform hypergraphs, proving `IsLinear.rainbowDetour_spec` for Step 3.

## Main declarations

- `TauCeti.UniformHypergraph.bfsTreeWalk`, `length_bfsTreeWalk`, `mem_support_bfsTreeWalk_iff`,
  `isPath_bfsTreeWalk`, `IsLinear.getElem_darts_map_bfsTreeWalk`,
  `IsLinear.mem_bfsTreeEdges_of_mem_darts_bfsTreeWalk`,
  `IsLinear.nodup_darts_map_bfsTreeWalk`: rainbow ancestor walks in `H.primalGraph`.
- `TauCeti.UniformHypergraph.bfsLcaDepth`, `bfsLcaDepth_le_min`, `bfsLcaDepth_ancestor_eq`,
  `le_bfsLcaDepth_of_ancestor_eq`, `IsLinear.bfsLcaCollides`, `IsLinear.bfsLcaCollides_iff`,
  `IsLinear.rainbowDetour`, `IsLinear.rainbowDetour_spec`: Step 3 rainbow LCA detour lemma.
-/

public section

open Finset SimpleGraph PaperLib.Combinatorics.Hypergraph

namespace TauCeti.UniformHypergraph

section BfsDetours

variable {V : Type*}

/-- Tree walk in `H.primalGraph` ascending `t` parent steps from
`(bfsParent H.primalGraph r₀)^[t] x` down to `x` (`t ≤ m`). -/
noncomputable def bfsTreeWalk {H : UniformHypergraph 3 V} {r₀ x : V} {m : ℕ}
    (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) :
    ∀ (t : ℕ), t ≤ m → H.primalGraph.Walk ((bfsParent H.primalGraph r₀)^[t] x) x
  | 0, _ => .nil
  | t + 1, ht => .cons (adj_iterate_bfsParent hx (by omega)) (bfsTreeWalk hx t (by omega))

/-- Length of `bfsTreeWalk hx t ht` is `t`. -/
@[simp]
theorem length_bfsTreeWalk {H : UniformHypergraph 3 V} {r₀ x : V} {m : ℕ}
    (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ m), (bfsTreeWalk hx t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by
    rw [bfsTreeWalk, Walk.length_cons, length_bfsTreeWalk hx t (by omega)]

/-- Support membership for `bfsTreeWalk hx t ht`. -/
theorem mem_support_bfsTreeWalk_iff {H : UniformHypergraph 3 V} {r₀ x : V} {m : ℕ}
    (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ m) (z : V),
      z ∈ (bfsTreeWalk hx t ht).support ↔ ∃ s ≤ t, z = (bfsParent H.primalGraph r₀)^[s] x
  | 0, _, z => by simp [bfsTreeWalk]
  | t + 1, ht, z => by
    simp only [bfsTreeWalk, Walk.support_cons, List.mem_cons,
      mem_support_bfsTreeWalk_iff hx t (by omega)]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨t + 1, le_rfl, rfl⟩
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨s, by omega, rfl⟩

/-- `bfsTreeWalk hx t ht` is a simple path. -/
theorem isPath_bfsTreeWalk {H : UniformHypergraph 3 V} {r₀ x : V} {m : ℕ}
    (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ m), (bfsTreeWalk hx t ht).IsPath
  | 0, _ => .nil
  | t + 1, ht =>
    (isPath_bfsTreeWalk hx t (by omega)).cons fun hmem ↦ by
      rcases (mem_support_bfsTreeWalk_iff hx t (by omega) _).mp hmem with ⟨s, hs, hEq⟩
      have h1 := edist_iterate_bfsParent hx ht
      have h2 := edist_iterate_bfsParent hx (t := s) (by omega)
      rw [hEq] at h1
      have : m - (t + 1) = m - s := Nat.cast_injective (h1.symm.trans h2)
      omega

/-- Every dart `d` along `bfsTreeWalk hx t ht` has `d.snd = (bfsParent H.primalGraph r₀)^[s] x`
and `d.fst = bfsParent H.primalGraph r₀ d.snd` for `s = t - 1 - i < t`. -/
theorem darts_bfsTreeWalk_characterization {H : UniformHypergraph 3 V} {r₀ x : V} {m : ℕ}
    (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ m) (i : ℕ) (hi : i < (bfsTreeWalk hx t ht).darts.length),
      ((bfsTreeWalk hx t ht).darts[i]'hi).snd = (bfsParent H.primalGraph r₀)^[t - 1 - i] x ∧
      ((bfsTreeWalk hx t ht).darts[i]'hi).fst =
        bfsParent H.primalGraph r₀ ((bfsParent H.primalGraph r₀)^[t - 1 - i] x)
  | 0, _, i, hi => by simp [bfsTreeWalk] at hi
  | t + 1, ht, 0, hi => by
    have hidx : t + 1 - 1 - 0 = t := by omega
    rw [hidx]
    exact ⟨rfl, Function.iterate_succ_apply' (bfsParent H.primalGraph r₀) t x⟩
  | t + 1, ht, i + 1, hi => by
    have hi' : i < (bfsTreeWalk hx t (by omega)).darts.length := by
      rw [Walk.length_darts, length_bfsTreeWalk] at hi ⊢
      omega
    have hrec := darts_bfsTreeWalk_characterization hx t (by omega) i hi'
    have hget : ((bfsTreeWalk hx (t + 1) ht).darts[i + 1]'hi) =
        ((bfsTreeWalk hx t (by omega)).darts[i]'hi') := rfl
    have hidx : t + 1 - 1 - (i + 1) = t - 1 - i := by omega
    rw [hget, hidx]
    exact hrec

/-- Every dart witness along `bfsTreeWalk hx t ht` belongs to `bfsTreeEdges hlin hconn r₀` and
equals `hlin.uniqueEdge (bfsParent_adj_of_ne hconn _)` for
`(bfsParent H.primalGraph r₀)^[t - 1 - i] x`. -/
theorem IsLinear.getElem_darts_map_bfsTreeWalk {H : UniformHypergraph 3 V}
    (hlin : H.IsLinear) (hconn : H.primalGraph.Connected) {r₀ x : V} {m : ℕ}
    (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) {t : ℕ} (ht : t ≤ m)
    {i : ℕ} (hi : i < (bfsTreeWalk hx t ht).darts.length) :
    ∃ hne : (bfsParent H.primalGraph r₀)^[t - 1 - i] x ≠ r₀,
      dartEdgeWitness hlin ((bfsTreeWalk hx t ht).darts[i]'hi) =
        hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne) := by
  have htlen : (bfsTreeWalk hx t ht).darts.length = t := by
    rw [Walk.length_darts, length_bfsTreeWalk]
  have hs_lt : t - 1 - i < m := by omega
  have hne : (bfsParent H.primalGraph r₀)^[t - 1 - i] x ≠ r₀ := fun hEq ↦ by
    have hed := edist_iterate_bfsParent hx (t := t - 1 - i) (by omega)
    rw [hEq, SimpleGraph.edist_self] at hed
    have : 0 = m - (t - 1 - i) := by exact_mod_cast hed
    omega
  rcases darts_bfsTreeWalk_characterization hx t ht i hi with ⟨hsnd, hfst⟩
  have hwit : dartEdgeWitness hlin ((bfsTreeWalk hx t ht).darts[i]'hi) =
      hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne) := by
    apply hlin.uniqueEdge_eq_of_mem _ (hlin.uniqueEdge_mem _)
    · rw [hfst]; exact hlin.left_mem_uniqueEdge _
    · rw [hsnd]; exact hlin.right_mem_uniqueEdge _
  exact ⟨hne, hwit⟩

/-- Every dart witness along `bfsTreeWalk hx t ht` belongs to `bfsTreeEdges hlin hconn r₀`. -/
theorem IsLinear.mem_bfsTreeEdges_of_mem_darts_bfsTreeWalk [Fintype V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.primalGraph.Connected)
    {r₀ x : V} {m : ℕ} (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) {t : ℕ} (ht : t ≤ m)
    {e : Finset V} (he : e ∈ (bfsTreeWalk hx t ht).darts.map (dartEdgeWitness hlin)) :
    e ∈ bfsTreeEdges hlin hconn r₀ := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  rw [List.length_map] at hi
  rcases hlin.getElem_darts_map_bfsTreeWalk hconn hx ht hi with ⟨hne, hwit⟩
  rw [List.getElem_map, hwit]
  exact (mem_bfsTreeEdges_iff hlin hconn r₀).mpr ⟨_, hne, rfl⟩

/-- Every single `bfsTreeWalk` has pairwise distinct hyperedge witnesses (no two edges along an
ancestor chain share a BFS parent). -/
theorem IsLinear.nodup_darts_map_bfsTreeWalk
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.primalGraph.Connected)
    {r₀ x : V} {m : ℕ} (hx : H.primalGraph.edist r₀ x = (m : ℕ∞)) (t : ℕ) (ht : t ≤ m) :
    ((bfsTreeWalk hx t ht).darts.map (dartEdgeWitness hlin)).Nodup := by
  classical
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  have hi_d : i < (bfsTreeWalk hx t ht).darts.length := by rwa [List.length_map] at hi
  have hj_d : j < (bfsTreeWalk hx t ht).darts.length := by rwa [List.length_map] at hj
  have hi_t : i < t := by rwa [Walk.length_darts, length_bfsTreeWalk] at hi_d
  have hj_t : j < t := by rwa [Walk.length_darts, length_bfsTreeWalk] at hj_d
  rcases hlin.getElem_darts_map_bfsTreeWalk hconn hx ht hi_d with ⟨hne_i, hw_i⟩
  rcases hlin.getElem_darts_map_bfsTreeWalk hconn hx ht hj_d with ⟨hne_j, hw_j⟩
  simp only [List.getElem_map] at hEq
  rw [hw_i, hw_j] at hEq
  apply Fin.ext
  change i = j
  by_contra hij
  have hv_ne : (bfsParent H.primalGraph r₀)^[t - 1 - i] x ≠
      (bfsParent H.primalGraph r₀)^[t - 1 - j] x := fun hvEq ↦ by
    have hed_i := edist_iterate_bfsParent hx (t := t - 1 - i) (by omega)
    have hed_j := edist_iterate_bfsParent hx (t := t - 1 - j) (by omega)
    rw [hvEq] at hed_i
    have : m - (t - 1 - i) = m - (t - 1 - j) := Nat.cast_injective (hed_i.symm.trans hed_j)
    omega
  have hpEq := ((uniqueEdge_bfsParent_eq_iff hlin hconn hne_i hne_j hv_ne).mp hEq).1
  have hed_pi := edist_iterate_bfsParent hx (t := t - 1 - i + 1) (by omega)
  have hed_pj := edist_iterate_bfsParent hx (t := t - 1 - j + 1) (by omega)
  rw [Function.iterate_succ_apply'] at hed_pi hed_pj
  rw [hpEq] at hed_pi
  have : m - (t - 1 - i + 1) = m - (t - 1 - j + 1) :=
    Nat.cast_injective (hed_pi.symm.trans hed_pj)
  omega

/-- Lowest common ancestor depth `d ∈ {0, ..., min m₁ m₂}` of `u` (at layer `m₁`) and `v`
(at layer `m₂`): the greatest depth `d ≤ min m₁ m₂` such that the depth-`d` BFS ancestors of `u`
and `v` coincide. -/
noncomputable def bfsLcaDepth (H : UniformHypergraph 3 V) (r₀ u v : V) (m₁ m₂ : ℕ) : ℕ := by
  classical
  exact ((range (min m₁ m₂ + 1)).filter fun d ↦
    (bfsParent H.primalGraph r₀)^[m₁ - d] u = (bfsParent H.primalGraph r₀)^[m₂ - d] v).sup id

/-- `bfsLcaDepth` is at most `min m₁ m₂` (`m₁` and `m₂`). -/
theorem bfsLcaDepth_le_min (H : UniformHypergraph 3 V) (r₀ u v : V) (m₁ m₂ : ℕ) :
    H.bfsLcaDepth r₀ u v m₁ m₂ ≤ min m₁ m₂ := by
  classical
  dsimp only [bfsLcaDepth]
  refine Finset.sup_le fun d hd ↦ ?_
  have hmem := (mem_filter.mp hd).1
  rw [mem_range] at hmem
  dsimp only [id]
  omega

/-- At `d := H.bfsLcaDepth r₀ u v m₁ m₂`, the depth-`d` BFS ancestors of `u` and `v` coincide
whenever `edist r₀ u = m₁` and `edist r₀ v = m₂`. -/
theorem bfsLcaDepth_ancestor_eq {H : UniformHypergraph 3 V} {r₀ u v : V} {m₁ m₂ : ℕ}
    (hu : H.primalGraph.edist r₀ u = (m₁ : ℕ∞))
    (hv : H.primalGraph.edist r₀ v = (m₂ : ℕ∞)) :
    (bfsParent H.primalGraph r₀)^[m₁ - H.bfsLcaDepth r₀ u v m₁ m₂] u =
      (bfsParent H.primalGraph r₀)^[m₂ - H.bfsLcaDepth r₀ u v m₁ m₂] v := by
  classical
  let S := (range (min m₁ m₂ + 1)).filter fun d ↦
    (bfsParent H.primalGraph r₀)^[m₁ - d] u = (bfsParent H.primalGraph r₀)^[m₂ - d] v
  have h0 : 0 ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    simp [iterate_bfsParent_eq_root hu, iterate_bfsParent_eq_root hv]
  have hsup_eq : S.sup id = S.max' ⟨0, h0⟩ :=
    le_antisymm (Finset.sup_le fun d hd ↦ le_max' S d hd) (Finset.le_sup (f := id) (max'_mem S _))
  have hmem : H.bfsLcaDepth r₀ u v m₁ m₂ ∈ S := by
    change S.sup id ∈ S
    rw [hsup_eq]
    exact max'_mem S _
  exact (mem_filter.mp hmem).2

/-- Maximality of `H.bfsLcaDepth r₀ u v m₁ m₂`: any common BFS ancestor depth `d' ≤ min m₁ m₂`
satisfies `d' ≤ H.bfsLcaDepth r₀ u v m₁ m₂`. -/
theorem le_bfsLcaDepth_of_ancestor_eq {H : UniformHypergraph 3 V} {r₀ u v : V} {m₁ m₂ d' : ℕ}
    (hd' : d' ≤ min m₁ m₂)
    (heq : (bfsParent H.primalGraph r₀)^[m₁ - d'] u = (bfsParent H.primalGraph r₀)^[m₂ - d'] v) :
    d' ≤ H.bfsLcaDepth r₀ u v m₁ m₂ := by
  classical
  exact Finset.le_sup (f := id)
    (mem_filter.mpr ⟨mem_range.mpr (by omega), heq⟩)

/-- Predicate testing whether the depth-`(d + 1)` BFS child edges of `u` and `v` below their LCA
at depth `d := H.bfsLcaDepth r₀ u v m₁ m₂` collide in `E_T` (sharing a common `3`-edge witness). -/
def IsLinear.bfsLcaCollides {H : UniformHypergraph 3 V} (hlin : H.IsLinear)
    (hconn : H.primalGraph.Connected) {r₀ u v : V} {m₁ m₂ : ℕ}
    (hu : H.primalGraph.edist r₀ u = (m₁ : ℕ∞))
    (hv : H.primalGraph.edist r₀ v = (m₂ : ℕ∞)) : Prop :=
  ∃ (h1 : H.bfsLcaDepth r₀ u v m₁ m₂ < m₁) (h2 : H.bfsLcaDepth r₀ u v m₁ m₂ < m₂),
    hlin.uniqueEdge (bfsParent_adj_of_ne hconn
      (iterate_bfsParent_ne_root_of_lt hu (by omega : m₁ - 1 - H.bfsLcaDepth r₀ u v m₁ m₂ < m₁))) =
    hlin.uniqueEdge (bfsParent_adj_of_ne hconn
      (iterate_bfsParent_ne_root_of_lt hv (by omega : m₂ - 1 - H.bfsLcaDepth r₀ u v m₁ m₂ < m₂)))

/-- Explicit existential characterization of `IsLinear.bfsLcaCollides`. -/
theorem IsLinear.bfsLcaCollides_iff {H : UniformHypergraph 3 V} (hlin : H.IsLinear)
    (hconn : H.primalGraph.Connected) {r₀ u v : V} {m₁ m₂ : ℕ}
    (hu : H.primalGraph.edist r₀ u = (m₁ : ℕ∞))
    (hv : H.primalGraph.edist r₀ v = (m₂ : ℕ∞)) :
    hlin.bfsLcaCollides hconn hu hv ↔
      H.bfsLcaDepth r₀ u v m₁ m₂ < m₁ ∧ H.bfsLcaDepth r₀ u v m₁ m₂ < m₂ ∧
        ∃ (hne₁ : (bfsParent H.primalGraph r₀)^[m₁ - 1 - H.bfsLcaDepth r₀ u v m₁ m₂] u ≠ r₀)
          (hne₂ : (bfsParent H.primalGraph r₀)^[m₂ - 1 - H.bfsLcaDepth r₀ u v m₁ m₂] v ≠ r₀),
          hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁) =
            hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₂) :=
  ⟨fun ⟨h1, h2, hEq⟩ ↦ ⟨h1, h2, iterate_bfsParent_ne_root_of_lt hu (by omega),
    iterate_bfsParent_ne_root_of_lt hv (by omega), hEq⟩,
   fun ⟨h1, h2, _, _, hEq⟩ ↦ ⟨h1, h2, hEq⟩⟩

/-- **Step 3 (Rainbow LCA detour walk `Q(u, v)`)**: for `u ∈ L_{m₁}` and `v ∈ L_{m₂}` (`u ≠ v`)
with LCA depth `d := H.bfsLcaDepth r₀ u v m₁ m₂`, concatenates their BFS tree walks through `w_d`,
replacing the two-edge LCA turn `(u*, w_d, v*)` by the shortcut edge `(u*, v*)` whenever the two
child tree edges at `w_d` collide under `hlin.uniqueEdge`. -/
noncomputable def IsLinear.rainbowDetour {H : UniformHypergraph 3 V} (hlin : H.IsLinear)
    (hconn : H.primalGraph.Connected) {r₀ u v : V} {m₁ m₂ : ℕ}
    (hu : H.primalGraph.edist r₀ u = (m₁ : ℕ∞))
    (hv : H.primalGraph.edist r₀ v = (m₂ : ℕ∞)) :
    H.primalGraph.Walk u v := by
  classical
  let d := H.bfsLcaDepth r₀ u v m₁ m₂
  have hd_min : d ≤ min m₁ m₂ := H.bfsLcaDepth_le_min r₀ u v m₁ m₂
  have hw_eq : (bfsParent H.primalGraph r₀)^[m₁ - d] u =
      (bfsParent H.primalGraph r₀)^[m₂ - d] v :=
    bfsLcaDepth_ancestor_eq hu hv
  exact if hcol : hlin.bfsLcaCollides hconn hu hv then
    have h1 : d < m₁ := hcol.choose
    have h2 : d < m₂ := hcol.choose_spec.choose
    have hne_uv : (bfsParent H.primalGraph r₀)^[m₁ - 1 - d] u ≠
        (bfsParent H.primalGraph r₀)^[m₂ - 1 - d] v := fun hEq ↦ by
      have hd1 : d + 1 ≤ d := le_bfsLcaDepth_of_ancestor_eq (by omega)
        (by simpa [show m₁ - (d + 1) = m₁ - 1 - d by omega,
          show m₂ - (d + 1) = m₂ - 1 - d by omega] using hEq)
      omega
    have hadj_short : H.primalGraph.Adj ((bfsParent H.primalGraph r₀)^[m₁ - 1 - d] u)
        ((bfsParent H.primalGraph r₀)^[m₂ - 1 - d] v) :=
      primalGraph_adj.mpr ⟨hne_uv, _, hlin.uniqueEdge_mem
          (bfsParent_adj_of_ne hconn (iterate_bfsParent_ne_root_of_lt hu (by omega))),
        hlin.right_mem_uniqueEdge _, by
          rw [hcol.choose_spec.choose_spec]
          exact hlin.right_mem_uniqueEdge _⟩
    (bfsTreeWalk hu (m₁ - 1 - d) (by omega)).reverse.append
      (.cons hadj_short (bfsTreeWalk hv (m₂ - 1 - d) (by omega)))
  else
    (bfsTreeWalk hu (m₁ - d) (by omega)).reverse.append
      ((bfsTreeWalk hv (m₂ - d) (by omega)).copy hw_eq.symm rfl)

/-- **Step 3 (Rainbow LCA detour specification)**: `Q := hlin.rainbowDetour hconn hu hv` is a
simple path in `H.primalGraph` with pairwise distinct hyperedge witnesses all belonging to
`bfsTreeEdges hlin hconn r₀`, length `m₁ + m₂ - 2 * d - 1` when `hlin.bfsLcaCollides hconn hu hv`
and `m₁ + m₂ - 2 * d` otherwise, and every vertex of `Q.support` is a BFS ancestor of `u` or `v`
at depth at least `d + 1` (if colliding) or `d` (otherwise). -/
theorem IsLinear.rainbowDetour_spec [Fintype V] {H : UniformHypergraph 3 V} (hlin : H.IsLinear)
    (hconn : H.primalGraph.Connected) {r₀ u v : V} {m₁ m₂ : ℕ}
    (hu : H.primalGraph.edist r₀ u = (m₁ : ℕ∞))
    (hv : H.primalGraph.edist r₀ v = (m₂ : ℕ∞)) :
    let d := H.bfsLcaDepth r₀ u v m₁ m₂
    let Q := hlin.rainbowDetour hconn hu hv
    Q.IsPath ∧
      (Q.darts.map (dartEdgeWitness hlin)).Nodup ∧
      (∀ e ∈ Q.darts.map (dartEdgeWitness hlin), e ∈ bfsTreeEdges hlin hconn r₀) ∧
      (hlin.bfsLcaCollides hconn hu hv →
        Q.length = m₁ + m₂ - 2 * d - 1 ∧
        ∀ z ∈ Q.support, (∃ s ≤ m₁ - 1 - d, z = (bfsParent H.primalGraph r₀)^[s] u) ∨
          (∃ s ≤ m₂ - 1 - d, z = (bfsParent H.primalGraph r₀)^[s] v)) ∧
      (¬ hlin.bfsLcaCollides hconn hu hv →
        Q.length = m₁ + m₂ - 2 * d ∧
        ∀ z ∈ Q.support, (∃ s ≤ m₁ - d, z = (bfsParent H.primalGraph r₀)^[s] u) ∨
          (∃ s ≤ m₂ - d, z = (bfsParent H.primalGraph r₀)^[s] v)) := by
  classical
  set d := H.bfsLcaDepth r₀ u v m₁ m₂
  have hd_le₁ : d ≤ m₁ := (H.bfsLcaDepth_le_min r₀ u v m₁ m₂).trans (min_le_left _ _)
  have hd_le₂ : d ≤ m₂ := (H.bfsLcaDepth_le_min r₀ u v m₁ m₂).trans (min_le_right _ _)
  have hw_eq : (bfsParent H.primalGraph r₀)^[m₁ - d] u =
      (bfsParent H.primalGraph r₀)^[m₂ - d] v :=
    bfsLcaDepth_ancestor_eq hu hv
  have hdisj_strict : ∀ {s₁ s₂ : ℕ}, s₁ < m₁ - d → s₂ < m₂ - d →
      (bfsParent H.primalGraph r₀)^[s₁] u ≠ (bfsParent H.primalGraph r₀)^[s₂] v := by
    intro s₁ s₂ hs₁ hs₂ hEq
    have hed₁ := edist_iterate_bfsParent hu (t := s₁) (by omega)
    have hed₂ := edist_iterate_bfsParent hv (t := s₂) (by omega)
    rw [hEq] at hed₁
    have hdepth : m₁ - s₁ = m₂ - s₂ := Nat.cast_injective (hed₁.symm.trans hed₂)
    have hm₁_le : m₁ - s₁ ≤ m₁ := Nat.sub_le m₁ s₁
    have hm₂_le : m₁ - s₁ ≤ m₂ := hdepth ▸ Nat.sub_le m₂ s₂
    have hle := le_bfsLcaDepth_of_ancestor_eq (r₀ := r₀) (u := u) (v := v)
      (m₁ := m₁) (m₂ := m₂) (d' := m₁ - s₁) (le_min hm₁_le hm₂_le) (by
        have h1 : m₁ - (m₁ - s₁) = s₁ := by omega
        have h2 : m₂ - (m₁ - s₁) = s₂ := by omega
        rw [h1, h2]; exact hEq)
    change m₁ - s₁ ≤ d at hle
    omega
  -- Helper: witness on `bfsTreeWalk hx t ht` cannot have parent at depth `d` when `t ≤ m - 1 - d`
  have hwit_depth_ne : ∀ {x : V} {m t : ℕ} (hx : H.primalGraph.edist r₀ x = (m : ℕ∞))
      (ht : t ≤ m - 1 - d) {z : V} (hz_ne : z ≠ r₀)
      (hz_ed : H.primalGraph.edist r₀ (bfsParent H.primalGraph r₀ z) = (d : ℕ∞)),
      hlin.uniqueEdge (bfsParent_adj_of_ne hconn hz_ne) ∉
        (bfsTreeWalk hx t (by omega)).darts.map (dartEdgeWitness hlin) := by
    intro x m t hx ht z hz_ne hz_ed hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hEq⟩
    rw [List.length_map] at hi
    rcases hlin.getElem_darts_map_bfsTreeWalk hconn hx _ hi with ⟨hne_i, hw_i⟩
    simp only [List.getElem_map] at hEq
    rw [hw_i] at hEq
    have hi_len : i < t := by rwa [Walk.length_darts, length_bfsTreeWalk] at hi
    have hed_pi := edist_iterate_bfsParent hx (t := t - 1 - i + 1) (by omega)
    rw [Function.iterate_succ_apply'] at hed_pi
    by_cases hvEq : (bfsParent H.primalGraph r₀)^[t - 1 - i] x = z
    · rw [hvEq] at hed_pi
      have : m - (t - 1 - i + 1) = d := Nat.cast_injective (hed_pi.symm.trans hz_ed)
      omega
    · have hpEq := ((uniqueEdge_bfsParent_eq_iff hlin hconn hne_i hz_ne hvEq).mp hEq).1
      rw [hpEq] at hed_pi
      have : m - (t - 1 - i + 1) = d := Nat.cast_injective (hed_pi.symm.trans hz_ed)
      omega
  by_cases hcol : hlin.bfsLcaCollides hconn hu hv
  · have hQ_eq : hlin.rainbowDetour hconn hu hv =
        (bfsTreeWalk hu (m₁ - 1 - d) (by have := hcol.choose; omega)).reverse.append
          (.cons
            (primalGraph_adj.mpr ⟨hdisj_strict
                (by have := hcol.choose; omega) (by have := hcol.choose_spec.choose; omega), _,
              hlin.uniqueEdge_mem (bfsParent_adj_of_ne hconn
                (iterate_bfsParent_ne_root_of_lt hu (by have := hcol.choose; omega))),
              hlin.right_mem_uniqueEdge _, by
                rw [hcol.choose_spec.choose_spec]
                exact hlin.right_mem_uniqueEdge _⟩)
            (bfsTreeWalk hv (m₂ - 1 - d) (by have := hcol.choose_spec.choose; omega))) := by
      dsimp only [rainbowDetour]
      split_ifs
      rfl
    rcases hcol with ⟨hd1, hd2, hwit_col⟩
    have hcol' : hlin.bfsLcaCollides hconn hu hv := ⟨hd1, hd2, hwit_col⟩
    have hne₁ := iterate_bfsParent_ne_root_of_lt hu (by omega : m₁ - 1 - d < m₁)
    have hne₂ := iterate_bfsParent_ne_root_of_lt hv (by omega : m₂ - 1 - d < m₂)
    have hne_uv := hdisj_strict (s₁ := m₁ - 1 - d) (s₂ := m₂ - 1 - d) (by omega) (by omega)
    have hadj_short : H.primalGraph.Adj ((bfsParent H.primalGraph r₀)^[m₁ - 1 - d] u)
        ((bfsParent H.primalGraph r₀)^[m₂ - 1 - d] v) :=
      primalGraph_adj.mpr ⟨hne_uv, _, hlin.uniqueEdge_mem (bfsParent_adj_of_ne hconn hne₁),
        hlin.right_mem_uniqueEdge _, by rw [hwit_col]; exact hlin.right_mem_uniqueEdge _⟩
    let p₁ := bfsTreeWalk hu (m₁ - 1 - d) (by omega)
    let p₂ := bfsTreeWalk hv (m₂ - 1 - d) (by omega)
    have hQ_def : hlin.rainbowDetour hconn hu hv = p₁.reverse.append (.cons hadj_short p₂) := hQ_eq
    have hcons_path : (Walk.cons hadj_short p₂).IsPath :=
      (isPath_bfsTreeWalk hv _ _).cons fun hmem ↦ by
        rcases (mem_support_bfsTreeWalk_iff hv _ _ _).mp hmem with ⟨s, hs, hEq⟩
        exact hdisj_strict (by omega) (by omega) hEq
    have hQ_path : (p₁.reverse.append (.cons hadj_short p₂)).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨(isPath_bfsTreeWalk hu _ _).reverse, hcons_path.tail, fun z hzp₁ hztail ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse, mem_support_bfsTreeWalk_iff] at hzp₁
      rw [Walk.support_cons, List.tail_cons, mem_support_bfsTreeWalk_iff] at hztail
      rcases hzp₁ with ⟨s₁, hs₁, rfl⟩
      rcases hztail with ⟨s₂, hs₂, hEq⟩
      exact hdisj_strict (by omega) (by omega) hEq
    have hshort_wit : dartEdgeWitness hlin ⟨(_, _), hadj_short⟩ =
        hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁) :=
      hlin.uniqueEdge_eq_of_mem hadj_short
        (hlin.uniqueEdge_mem (bfsParent_adj_of_ne hconn hne₁))
        (hlin.right_mem_uniqueEdge _) (by rw [hwit_col]; exact hlin.right_mem_uniqueEdge _)
    have hp₁_ed : H.primalGraph.edist r₀
        (bfsParent H.primalGraph r₀ ((bfsParent H.primalGraph r₀)^[m₁ - 1 - d] u)) = (d : ℕ∞) := by
      rw [← Function.iterate_succ_apply' (bfsParent H.primalGraph r₀) (m₁ - 1 - d) u]
      simpa [show m₁ - (m₁ - 1 - d + 1) = d by omega] using
        edist_iterate_bfsParent hu (t := m₁ - 1 - d + 1) (by omega)
    have hp₂_ed : H.primalGraph.edist r₀
        (bfsParent H.primalGraph r₀ ((bfsParent H.primalGraph r₀)^[m₂ - 1 - d] v)) = (d : ℕ∞) := by
      rw [← Function.iterate_succ_apply' (bfsParent H.primalGraph r₀) (m₂ - 1 - d) v]
      simpa [show m₂ - (m₂ - 1 - d + 1) = d by omega] using
        edist_iterate_bfsParent hv (t := m₂ - 1 - d + 1) (by omega)
    have hnot_short_p₁ := hwit_depth_ne hu le_rfl hne₁ hp₁_ed
    have hnot_short_p₂ : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁) ∉
        p₂.darts.map (dartEdgeWitness hlin) := by
      rw [hwit_col]; exact hwit_depth_ne hv le_rfl hne₂ hp₂_ed
    have hdisj_wits : List.Disjoint (p₁.darts.map (dartEdgeWitness hlin))
        (p₂.darts.map (dartEdgeWitness hlin)) := by
      intro e he₁ he₂
      rcases List.mem_iff_getElem.mp he₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.mem_iff_getElem.mp he₂ with ⟨i₂, hi₂, hEq⟩
      rw [List.length_map] at hi₁ hi₂
      rcases hlin.getElem_darts_map_bfsTreeWalk hconn hu _ hi₁ with ⟨hne_i₁, hw_i₁⟩
      rcases hlin.getElem_darts_map_bfsTreeWalk hconn hv _ hi₂ with ⟨hne_i₂, hw_i₂⟩
      simp only [List.getElem_map] at hEq
      rw [hw_i₁, hw_i₂] at hEq
      have hi₁_len : i₁ < m₁ - 1 - d := by rwa [Walk.length_darts, length_bfsTreeWalk] at hi₁
      have hi₂_len : i₂ < m₂ - 1 - d := by rwa [Walk.length_darts, length_bfsTreeWalk] at hi₂
      have hv_ne := hdisj_strict (s₁ := m₁ - 1 - d - 1 - i₁) (s₂ := m₂ - 1 - d - 1 - i₂)
        (by omega) (by omega)
      have hpEq := ((uniqueEdge_bfsParent_eq_iff hlin hconn hne_i₁ hne_i₂ hv_ne).mp hEq.symm).1
      rw [← Function.iterate_succ_apply' (bfsParent H.primalGraph r₀),
        ← Function.iterate_succ_apply' (bfsParent H.primalGraph r₀)] at hpEq
      exact hdisj_strict (s₁ := m₁ - 1 - d - 1 - i₁ + 1) (s₂ := m₂ - 1 - d - 1 - i₂ + 1)
        (by omega) (by omega) hpEq
    have hQ_nodup : ((p₁.reverse.append (.cons hadj_short p₂)).darts.map
        (dartEdgeWitness hlin)).Nodup := by
      rw [darts_map_dartEdgeWitness_append, darts_map_dartEdgeWitness_reverse,
        Walk.darts_cons, List.map_cons, hshort_wit, List.nodup_append, List.nodup_cons]
      refine ⟨List.nodup_reverse.mpr (hlin.nodup_darts_map_bfsTreeWalk hconn hu _ _),
        ⟨hnot_short_p₂, hlin.nodup_darts_map_bfsTreeWalk hconn hv _ _⟩, ?_⟩
      intro e he₁ b hb hbe
      subst hbe
      rw [List.mem_reverse] at he₁
      rcases List.mem_cons.mp hb with rfl | he₂'
      · exact hnot_short_p₁ he₁
      · exact hdisj_wits he₁ he₂'
    have hQ_tree : ∀ e ∈ (p₁.reverse.append (.cons hadj_short p₂)).darts.map
        (dartEdgeWitness hlin), e ∈ bfsTreeEdges hlin hconn r₀ := by
      intro e he
      rw [darts_map_dartEdgeWitness_append, darts_map_dartEdgeWitness_reverse,
        Walk.darts_cons, List.map_cons, hshort_wit, List.mem_append, List.mem_reverse,
        List.mem_cons] at he
      rcases he with he₁ | rfl | he₂
      · exact hlin.mem_bfsTreeEdges_of_mem_darts_bfsTreeWalk hconn hu _ he₁
      · exact (mem_bfsTreeEdges_iff hlin hconn r₀).mpr ⟨_, hne₁, rfl⟩
      · exact hlin.mem_bfsTreeEdges_of_mem_darts_bfsTreeWalk hconn hv _ he₂
    rw [hQ_def]
    refine ⟨hQ_path, hQ_nodup, hQ_tree, fun _ ↦ ⟨?_, ?_⟩, fun hnot ↦ absurd hcol' hnot⟩
    · rw [Walk.length_append, Walk.length_reverse, Walk.length_cons,
        length_bfsTreeWalk, length_bfsTreeWalk]
      omega
    · intro z hz
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        Walk.support_cons, List.mem_cons, mem_support_bfsTreeWalk_iff,
        mem_support_bfsTreeWalk_iff] at hz
      rcases hz with ⟨s, hs, rfl⟩ | rfl | ⟨s, hs, rfl⟩
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inl ⟨m₁ - 1 - d, le_rfl, rfl⟩
      · exact Or.inr ⟨s, hs, rfl⟩
  · have hQ_def : hlin.rainbowDetour hconn hu hv =
        (bfsTreeWalk hu (m₁ - d) (by omega)).reverse.append
          ((bfsTreeWalk hv (m₂ - d) (by omega)).copy hw_eq.symm rfl) := by
      dsimp only [rainbowDetour]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hcol
    let p₁ := bfsTreeWalk hu (m₁ - d) (by omega)
    let p₂ := bfsTreeWalk hv (m₂ - d) (by omega)
    have hp₂_path : (p₂.copy hw_eq.symm rfl).IsPath := by
      rw [Walk.isPath_copy]; exact isPath_bfsTreeWalk hv _ _
    have hQ_path : (p₁.reverse.append (p₂.copy hw_eq.symm rfl)).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨(isPath_bfsTreeWalk hu _ _).reverse, hp₂_path.tail, fun z hzp₁ hztail ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse, mem_support_bfsTreeWalk_iff] at hzp₁
      rw [Walk.support_copy] at hztail
      rcases (mem_support_bfsTreeWalk_iff hv _ _ _).mp (List.mem_of_mem_tail hztail) with
        ⟨s₂, hs₂, rfl⟩
      have hs₂_lt : s₂ < m₂ - d := by
        rcases eq_or_lt_of_le hs₂ with rfl | hlt
        · exact False.elim ((isPath_bfsTreeWalk hv (m₂ - d) (by omega)).start_notMem_tail_support
            hztail)
        · exact hlt
      rcases hzp₁ with ⟨s₁, hs₁, hEq⟩
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁_lt
      · have hed1 := edist_iterate_bfsParent hu (t := m₁ - d) (by omega)
        have hed2 := edist_iterate_bfsParent hv (t := s₂) (by omega)
        rw [← hEq] at hed1
        have : m₁ - (m₁ - d) = m₂ - s₂ := Nat.cast_injective (hed1.symm.trans hed2)
        omega
      · exact hdisj_strict hs₁_lt hs₂_lt hEq.symm
    have hdisj_wits : List.Disjoint (p₁.darts.map (dartEdgeWitness hlin))
        (p₂.darts.map (dartEdgeWitness hlin)) := by
      intro e he₁ he₂
      rcases List.mem_iff_getElem.mp he₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.mem_iff_getElem.mp he₂ with ⟨i₂, hi₂, hEq⟩
      rw [List.length_map] at hi₁ hi₂
      rcases hlin.getElem_darts_map_bfsTreeWalk hconn hu _ hi₁ with ⟨hne_i₁, hw_i₁⟩
      rcases hlin.getElem_darts_map_bfsTreeWalk hconn hv _ hi₂ with ⟨hne_i₂, hw_i₂⟩
      simp only [List.getElem_map] at hEq
      rw [hw_i₁, hw_i₂] at hEq
      have hi₁_len : i₁ < m₁ - d := by rwa [Walk.length_darts, length_bfsTreeWalk] at hi₁
      have hi₂_len : i₂ < m₂ - d := by rwa [Walk.length_darts, length_bfsTreeWalk] at hi₂
      have hv_ne := hdisj_strict (s₁ := m₁ - d - 1 - i₁) (s₂ := m₂ - d - 1 - i₂)
        (by omega) (by omega)
      have hpEq := ((uniqueEdge_bfsParent_eq_iff hlin hconn hne_i₁ hne_i₂ hv_ne).mp hEq.symm).1
      rw [← Function.iterate_succ_apply' (bfsParent H.primalGraph r₀),
        ← Function.iterate_succ_apply' (bfsParent H.primalGraph r₀)] at hpEq
      by_cases htop : m₁ - d - 1 - i₁ + 1 < m₁ - d ∧ m₂ - d - 1 - i₂ + 1 < m₂ - d
      · exact hdisj_strict htop.1 htop.2 hpEq
      · by_cases hboth : m₁ - d - 1 - i₁ + 1 = m₁ - d ∧ m₂ - d - 1 - i₂ + 1 = m₂ - d
        · apply hcol
          refine ⟨by omega, by omega, ?_⟩
          have hi₁_0 : m₁ - d - 1 - i₁ = m₁ - 1 - d := by omega
          have hi₂_0 : m₂ - d - 1 - i₂ = m₂ - 1 - d := by omega
          simpa [hi₁_0, hi₂_0] using hEq.symm
        · have hed1 := edist_iterate_bfsParent hu (t := m₁ - d - 1 - i₁ + 1) (by omega)
          have hed2 := edist_iterate_bfsParent hv (t := m₂ - d - 1 - i₂ + 1) (by omega)
          rw [hpEq] at hed1
          have : m₁ - (m₁ - d - 1 - i₁ + 1) = m₂ - (m₂ - d - 1 - i₂ + 1) :=
            Nat.cast_injective (hed1.symm.trans hed2)
          omega
    have hQ_nodup : ((p₁.reverse.append (p₂.copy hw_eq.symm rfl)).darts.map
        (dartEdgeWitness hlin)).Nodup := by
      rw [darts_map_dartEdgeWitness_append, darts_map_dartEdgeWitness_reverse,
        darts_map_dartEdgeWitness_copy, List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (hlin.nodup_darts_map_bfsTreeWalk hconn hu _ _),
        hlin.nodup_darts_map_bfsTreeWalk hconn hv _ _, fun e he₁ b hb hbe ↦ ?_⟩
      subst hbe
      rw [List.mem_reverse] at he₁
      exact hdisj_wits he₁ hb
    have hQ_tree : ∀ e ∈ (p₁.reverse.append (p₂.copy hw_eq.symm rfl)).darts.map
        (dartEdgeWitness hlin), e ∈ bfsTreeEdges hlin hconn r₀ := by
      intro e he
      rw [darts_map_dartEdgeWitness_append, darts_map_dartEdgeWitness_reverse,
        darts_map_dartEdgeWitness_copy, List.mem_append, List.mem_reverse] at he
      rcases he with he₁ | he₂
      · exact hlin.mem_bfsTreeEdges_of_mem_darts_bfsTreeWalk hconn hu _ he₁
      · exact hlin.mem_bfsTreeEdges_of_mem_darts_bfsTreeWalk hconn hv _ he₂
    rw [hQ_def]
    refine ⟨hQ_path, hQ_nodup, hQ_tree, fun hc ↦ absurd hc hcol, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [Walk.length_append, Walk.length_reverse, Walk.length_copy,
        length_bfsTreeWalk, length_bfsTreeWalk]
      omega
    · intro z hz
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        Walk.support_copy, mem_support_bfsTreeWalk_iff, mem_support_bfsTreeWalk_iff] at hz
      rcases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr ⟨s, hs, rfl⟩

end BfsDetours

end TauCeti.UniformHypergraph
