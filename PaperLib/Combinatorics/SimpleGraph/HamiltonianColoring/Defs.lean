module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Detour Distance, Hamiltonian Colorings, Coloring Span, and Hamiltonian Chromatic Number

This module establishes the foundational definitions and basic API for detour distance,
Hamiltonian colorings, coloring span, and the Hamiltonian chromatic number on canonical
`Mathlib` `SimpleGraph` carriers under standard Lean axioms:

1. **Detour distance (`PaperLib.SimpleGraph.detourDist`)**: the supremum of lengths of simple paths
   joining `u` and `v`, together with boundedness on finite vertex sets, symmetry, realization
   on reachable pairs, comparison `G.dist u v ≤ detourDist G u v ≤ Nat.card V - 1`, coincidence
   with ordinary graph distance on trees (`PaperLib.SimpleGraph.detourDist_eq_dist_of_isTree`),
   isomorphism invariance (`PaperLib.SimpleGraph.Iso.detourDist_eq`), monotonicity under subgraph
   inclusion, and exact evaluation on complete graphs.
2. **Hamiltonian colorings (`PaperLib.SimpleGraph.IsHamiltonianColoring`)**: vertex labelings
   `h : V → ℕ` satisfying `Fintype.card V - 1 ≤ detourDist G u v + Nat.dist (h u) (h v)` for
   all `u ≠ v`, isomorphism transfer, translation invariance under `+ c` and `- c`, monotonicity,
   and universal existence on finite graphs.
3. **Coloring span (`PaperLib.SimpleGraph.coloringSpan`)**: the maximum pairwise difference
   `Nat.dist (h u) (h v)` over `V × V`, shift and permutation invariance, the extremal formula
   `sup' - inf'` on nonempty finite vertex types, and constancy characterization.
4. **Hamiltonian chromatic number (`PaperLib.SimpleGraph.hamiltonianChromaticNumber`) and optimal
   colorings (`PaperLib.SimpleGraph.IsOptimalHamiltonianColoring`)**: the minimum span of a
   Hamiltonian coloring, existence of optimal colorings normalized with minimum value `0` and
   maximum value `hamiltonianChromaticNumber G`, isomorphism invariance, antitonicity under
   subgraph inclusion, and exact evaluations on subsingleton and complete graphs.

## Main definitions

* `PaperLib.SimpleGraph.detourDist`: supremum of lengths of simple paths between two vertices.
* `PaperLib.SimpleGraph.IsHamiltonianColoring`: vertex labeling satisfying the detour-distance
  separation inequality `Fintype.card V - 1 ≤ detourDist G u v + Nat.dist (h u) (h v)`.
* `PaperLib.SimpleGraph.coloringSpan`: maximum pairwise color difference `Nat.dist (h u) (h v)`.
* `PaperLib.SimpleGraph.hamiltonianChromaticNumber`: minimum span of a Hamiltonian coloring.
* `PaperLib.SimpleGraph.IsOptimalHamiltonianColoring`: predicate for a Hamiltonian coloring
  achieving `hamiltonianChromaticNumber G`.

## Main results

* `PaperLib.SimpleGraph.detourDist_def`, `PaperLib.SimpleGraph.bddAbove_pathLength_set`,
  `PaperLib.SimpleGraph.detourDist_self`, `PaperLib.SimpleGraph.detourDist_comm`,
  `PaperLib.SimpleGraph.detourDist_eq_zero_of_not_reachable`,
  `PaperLib.SimpleGraph.le_detourDist_of_isPath`,
  `PaperLib.SimpleGraph.exists_isPath_length_eq_detourDist`,
  `PaperLib.SimpleGraph.dist_le_detourDist`, `PaperLib.SimpleGraph.detourDist_pos_of_ne`,
  `PaperLib.SimpleGraph.detourDist_eq_zero_iff_eq_or_not_reachable`,
  `PaperLib.SimpleGraph.detourDist_le_card_sub_one`,
  `PaperLib.SimpleGraph.detourDist_le_fintypeCard_sub_one`,
  `PaperLib.SimpleGraph.detourDist_lt_card`,
  `PaperLib.SimpleGraph.detourDist_eq_dist_of_isTree`,
  `PaperLib.SimpleGraph.Iso.detourDist_eq`, `PaperLib.SimpleGraph.detourDist_mono`,
  `PaperLib.SimpleGraph.detourDist_top`.
* `PaperLib.SimpleGraph.isHamiltonianColoring_def`,
  `PaperLib.SimpleGraph.isHamiltonianColoring_iff`,
  `PaperLib.SimpleGraph.IsHamiltonianColoring.comp_iso`,
  `PaperLib.SimpleGraph.Iso.isHamiltonianColoring_comp_iff`,
  `PaperLib.SimpleGraph.IsHamiltonianColoring.add_const`,
  `PaperLib.SimpleGraph.IsHamiltonianColoring.sub_const`,
  `PaperLib.SimpleGraph.IsHamiltonianColoring.mono`,
  `PaperLib.SimpleGraph.exists_isHamiltonianColoring`.
* `PaperLib.SimpleGraph.coloringSpan_def`, `PaperLib.SimpleGraph.natDist_le_coloringSpan`,
  `PaperLib.SimpleGraph.exists_natDist_eq_coloringSpan`,
  `PaperLib.SimpleGraph.coloringSpan_add_const`, `PaperLib.SimpleGraph.coloringSpan_sub_const`,
  `PaperLib.SimpleGraph.coloringSpan_comp_equiv`,
  `PaperLib.SimpleGraph.coloringSpan_eq_sup_sub_inf'`,
  `PaperLib.SimpleGraph.coloringSpan_eq_zero_iff`.
* `PaperLib.SimpleGraph.hamiltonianChromaticNumber_def`,
  `PaperLib.SimpleGraph.isOptimalHamiltonianColoring_def`,
  `PaperLib.SimpleGraph.isOptimalHamiltonianColoring_iff`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_le_of_isHamiltonianColoring`,
  `PaperLib.SimpleGraph.exists_optimalHamiltonianColoring`,
  `PaperLib.SimpleGraph.exists_optimalHamiltonianColoring_min_zero`,
  `PaperLib.SimpleGraph.Iso.hamiltonianChromaticNumber_eq`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_anti`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_of_subsingleton`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_top`.

## References

* Gary Chartrand and Ping Zhang, *Chromatic Graph Theory*, Chapman & Hall/CRC, 2008.
  DOI: `10.1201/9780429438868`.
* Béla Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
* Jerrold R. Griggs and Roger K. Yeh, *Labelling Graphs with a Condition at Distance 2*,
  SIAM Journal on Discrete Mathematics **5** (1992), 586–595. DOI: `10.1137/0405048`.
* Daphne Der-Fen Liu and Xuding Zhu, *Multilevel Distance Labelings for Paths and Cycles*,
  SIAM Journal on Discrete Mathematics **19** (2005), 610–621. DOI: `10.1137/s0895480102417768`.

## Tags

simple graph, detour distance, Hamiltonian coloring, coloring span, Hamiltonian chromatic number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Detour Distance -/

section DetourDist

variable {V W : Type*}

/-- The **detour distance** `detourDist G u v` between two vertices `u` and `v` in a simple graph
`G` is the supremum of lengths of simple paths joining `u` and `v` in `G` (equal to `0` if `u = v`,
if `u` and `v` are unreachable, or if path lengths are unbounded). -/
noncomputable def detourDist (G : SimpleGraph V) (u v : V) : ℕ :=
  sSup { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n }

/-- Definitional expansion of `PaperLib.SimpleGraph.detourDist`. -/
theorem detourDist_def (G : SimpleGraph V) (u v : V) :
    detourDist G u v = sSup { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n } := by
  rfl

/-- On a finite vertex type, the set of simple-path lengths between `u` and `v` is bounded above
by `Nat.card V - 1`. -/
theorem bddAbove_pathLength_set [Finite V] (G : SimpleGraph V) (u v : V) :
    BddAbove { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n } := by
  cases nonempty_fintype V
  refine ⟨Nat.card V - 1, ?_⟩
  rintro n ⟨p, hp, rfl⟩
  have hlt : p.length < Fintype.card V := hp.length_lt
  rw [Fintype.card_eq_nat_card] at hlt
  omega

/-- The detour distance from a vertex to itself is `0`. -/
@[simp, grind =]
theorem detourDist_self (G : SimpleGraph V) (v : V) : detourDist G v v = 0 := by
  have hset : { n : ℕ | ∃ p : G.Walk v v, p.IsPath ∧ p.length = n } = {0} := by
    ext n
    refine ⟨?_, fun hn ↦ ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hnil : p.Nil := Walk.isPath_iff_nil.mp hp
      simp [hnil.length_eq_zero]
    · rw [Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl⟩
  rw [detourDist_def, hset, csSup_singleton]

/-- Detour distance is symmetric in its two vertex arguments. -/
theorem detourDist_comm (G : SimpleGraph V) (u v : V) : detourDist G u v = detourDist G v u := by
  have hset : { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n } =
      { n : ℕ | ∃ p : G.Walk v u, p.IsPath ∧ p.length = n } := by
    ext n
    exact ⟨fun ⟨p, hp, hlen⟩ ↦ ⟨p.reverse, hp.reverse, by simp [hlen]⟩,
      fun ⟨p, hp, hlen⟩ ↦ ⟨p.reverse, hp.reverse, by simp [hlen]⟩⟩
  rw [detourDist_def, detourDist_def, hset]

/-- If `v` is not reachable from `u`, then `detourDist G u v = 0`. -/
theorem detourDist_eq_zero_of_not_reachable {G : SimpleGraph V} {u v : V}
    (h : ¬ G.Reachable u v) : detourDist G u v = 0 := by
  have hempty : { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n } = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p _ _
    exact h p.reachable
  rw [detourDist_def, hempty, csSup_empty]
  rfl

/-- Every simple path from `u` to `v` in a finite graph has length at most `detourDist G u v`. -/
theorem le_detourDist_of_isPath [Finite V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.length ≤ detourDist G u v :=
  le_csSup (bddAbove_pathLength_set G u v) ⟨p, hp, rfl⟩

/-- If `v` is reachable from `u` in a finite graph, then there exists a simple path from `u` to
`v` whose length equals `detourDist G u v`. -/
theorem exists_isPath_length_eq_detourDist [Finite V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) : ∃ p : G.Walk u v, p.IsPath ∧ p.length = detourDist G u v := by
  obtain ⟨p, hp, -⟩ := hr.exists_path_of_dist
  exact Nat.sSup_mem (s := { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n })
    ⟨p.length, p, hp, rfl⟩ (bddAbove_pathLength_set G u v)

/-- On any finite graph, shortest-path distance is bounded above by detour distance. -/
theorem dist_le_detourDist [Finite V] (G : SimpleGraph V) (u v : V) :
    G.dist u v ≤ detourDist G u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
    rw [← hlen]
    exact le_detourDist_of_isPath hp
  · rw [G.dist_eq_zero_of_not_reachable hr]
    exact Nat.zero_le _

/-- On a finite graph, distinct reachable vertices have strictly positive detour distance. -/
theorem detourDist_pos_of_ne [Finite V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) (hne : u ≠ v) : 0 < detourDist G u v :=
  lt_of_lt_of_le (hr.pos_dist_of_ne hne) (dist_le_detourDist G u v)

/-- On a finite graph, `detourDist G u v = 0` if and only if `u = v` or `u` and `v` are not
reachable. -/
theorem detourDist_eq_zero_iff_eq_or_not_reachable [Finite V] (G : SimpleGraph V) (u v : V) :
    detourDist G u v = 0 ↔ u = v ∨ ¬ G.Reachable u v := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hpos := detourDist_pos_of_ne hne.2 hne.1
    omega
  · rintro (rfl | hr)
    · exact detourDist_self G u
    · exact detourDist_eq_zero_of_not_reachable hr

/-- On a finite graph, `detourDist G u v ≤ Nat.card V - 1`. -/
theorem detourDist_le_card_sub_one [Finite V] (G : SimpleGraph V) (u v : V) :
    detourDist G u v ≤ Nat.card V - 1 := by
  cases nonempty_fintype V
  rw [detourDist_def]
  rcases { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n }.eq_empty_or_nonempty with
    hempty | hne
  · rw [hempty, csSup_empty]
    exact Nat.zero_le _
  · refine csSup_le hne ?_
    rintro n ⟨p, hp, rfl⟩
    have hlt : p.length < Fintype.card V := hp.length_lt
    rw [Fintype.card_eq_nat_card] at hlt
    omega

/-- On a `Fintype` vertex type, `detourDist G u v ≤ Fintype.card V - 1`. -/
theorem detourDist_le_fintypeCard_sub_one [Fintype V] (G : SimpleGraph V) (u v : V) :
    detourDist G u v ≤ Fintype.card V - 1 := by
  have h := detourDist_le_card_sub_one G u v
  rwa [← Fintype.card_eq_nat_card] at h

/-- On a `Fintype` vertex type, `detourDist G u v < Fintype.card V`. -/
theorem detourDist_lt_card [Fintype V] (G : SimpleGraph V) (u v : V) :
    detourDist G u v < Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hle := detourDist_le_fintypeCard_sub_one G u v
  omega

/-- In any tree (finite or infinite), detour distance coincides with ordinary graph distance. -/
theorem detourDist_eq_dist_of_isTree {G : SimpleGraph V} (hT : G.IsTree) (u v : V) :
    detourDist G u v = G.dist u v := by
  have hset : { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n } = { G.dist u v } := by
    ext n
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Set.mem_singleton_iff, hT.uniquePath_eq_of_isPath hp, hT.uniquePath_length_eq_dist]
    · intro hn
      rw [Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨hT.uniquePath u v, hT.uniquePath_isPath u v, hT.uniquePath_length_eq_dist u v⟩
  rw [detourDist_def, hset, csSup_singleton]

/-- Graph isomorphisms preserve detour distance. -/
@[simp]
theorem Iso.detourDist_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u v : V) :
    detourDist H (f u) (f v) = detourDist G u v := by
  have hset : { n : ℕ | ∃ q : H.Walk (f u) (f v), q.IsPath ∧ q.length = n } =
      { n : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n } := by
    ext n
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(q.map f.symm.toHom).copy (f.symm_apply_apply u) (f.symm_apply_apply v), ?_, ?_⟩
      · exact (Walk.isPath_copy _ _ _).mpr (hq.map f.symm.injective)
      · simp
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.map f.toHom, hp.map f.injective, Walk.length_map f.toHom p⟩
  rw [detourDist_def, detourDist_def, hset]

/-- Detour distance on a finite vertex set is monotone with respect to graph inclusion. -/
@[gcongr]
theorem detourDist_mono [Finite V] {G H : SimpleGraph V} (hle : G ≤ H) (u v : V) :
    detourDist G u v ≤ detourDist H u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp, hlen⟩ := exists_isPath_length_eq_detourDist hr
    rw [← hlen, ← Walk.length_mapLe hle p]
    exact le_detourDist_of_isPath (hp.mapLe hle)
  · rw [detourDist_eq_zero_of_not_reachable hr]
    exact Nat.zero_le _

private noncomputable def topWalkOfList {V : Type*} :
    ∀ (l : List V) (u v : V), u ∉ l → v ∉ l → u ≠ v → l.Nodup → (⊤ : SimpleGraph V).Walk u v
  | [], u, v, _, _, huv, _ => Walk.cons huv Walk.nil
  | a :: l, u, v, hu, hv, _, hnd => by
    have hua : u ≠ a := fun h ↦ hu (h ▸ List.mem_cons_self)
    have ha_not : a ∉ l := (List.nodup_cons.mp hnd).1
    have hv_not : v ∉ l := fun h ↦ hv (List.mem_cons_of_mem a h)
    have hav : a ≠ v := fun h ↦ hv (h ▸ List.mem_cons_self)
    exact Walk.cons hua (topWalkOfList l a v ha_not hv_not hav (List.nodup_cons.mp hnd).2)

private lemma topWalkOfList_length {V : Type*} :
    ∀ (l : List V) (u v : V) (hu : u ∉ l) (hv : v ∉ l) (huv : u ≠ v) (hnd : l.Nodup),
      (topWalkOfList l u v hu hv huv hnd).length = l.length + 1
  | [], _, _, _, _, _, _ => rfl
  | _ :: l, _, _, _, _, _, _ => by
    simp [topWalkOfList, topWalkOfList_length l]

private lemma topWalkOfList_support {V : Type*} :
    ∀ (l : List V) (u v : V) (hu : u ∉ l) (hv : v ∉ l) (huv : u ≠ v) (hnd : l.Nodup),
      (topWalkOfList l u v hu hv huv hnd).support = u :: l ++ [v]
  | [], _, _, _, _, _, _ => rfl
  | _ :: l, _, _, _, _, _, _ => by
    simp [topWalkOfList, topWalkOfList_support l]

/-- In the finite complete graph `⊤`, any two distinct vertices have detour distance
`Fintype.card V - 1`. -/
theorem detourDist_top [Fintype V] {u v : V} (hne : u ≠ v) :
    detourDist (⊤ : SimpleGraph V) u v = Fintype.card V - 1 := by
  classical
  refine le_antisymm (detourDist_le_fintypeCard_sub_one (⊤ : SimpleGraph V) u v) ?_
  let s : Finset V := (Finset.univ.erase u).erase v
  let l : List V := s.toList
  have hu : u ∉ l := by simp [l, s]
  have hv : v ∉ l := by simp [l, s]
  have hnd : l.Nodup := s.nodup_toList
  let p := topWalkOfList l u v hu hv hne hnd
  have hp_supp : p.support = u :: (l ++ [v]) := by
    simpa [List.cons_append] using topWalkOfList_support l u v hu hv hne hnd
  have hp_nd : p.support.Nodup := by
    rw [hp_supp, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp [hu, hne]
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton v, fun x hx y hy hxy ↦ by
        simp only [List.mem_singleton] at hy
        subst hxy hy
        exact hv hx⟩
  have hlen : p.length = Fintype.card V - 1 := by
    rw [topWalkOfList_length, show l.length = s.card from s.length_toList]
    have hs_card : s.card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hcard2 : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩
    omega
  rw [← hlen]
  exact le_detourDist_of_isPath (Walk.IsPath.mk' hp_nd)

end DetourDist

/-! ### Hamiltonian Colorings -/

section HamiltonianColoring

variable {V W : Type*}

/-- A **Hamiltonian coloring** of a finite simple graph `G` is a vertex coloring `h : V → ℕ`
satisfying `Fintype.card V - 1 ≤ detourDist G u v + Nat.dist (h u) (h v)` for every pair of
distinct vertices `u ≠ v`. -/
def IsHamiltonianColoring [Fintype V] (G : SimpleGraph V) (h : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → Fintype.card V - 1 ≤ detourDist G u v + Nat.dist (h u) (h v)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHamiltonianColoring`. -/
theorem isHamiltonianColoring_def [Fintype V] (G : SimpleGraph V) (h : V → ℕ) :
    IsHamiltonianColoring G h =
      (∀ ⦃u v : V⦄, u ≠ v → Fintype.card V - 1 ≤ detourDist G u v + Nat.dist (h u) (h v)) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsHamiltonianColoring`. -/
@[grind =]
theorem isHamiltonianColoring_iff [Fintype V] (G : SimpleGraph V) (h : V → ℕ) :
    IsHamiltonianColoring G h ↔
      ∀ ⦃u v : V⦄, u ≠ v → Fintype.card V - 1 ≤ detourDist G u v + Nat.dist (h u) (h v) := by
  rfl

/-- Pulling back a Hamiltonian coloring along a graph isomorphism yields a Hamiltonian coloring. -/
theorem IsHamiltonianColoring.comp_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {h : W → ℕ} (hh : IsHamiltonianColoring H h) (f : G ≃g H) :
    IsHamiltonianColoring G (h ∘ f) := by
  intro u v huv
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr f.toEquiv
  rw [hcard, ← Iso.detourDist_eq f u v]
  exact hh (f.injective.ne huv)

/-- Equivalence characterization of Hamiltonian colorings across a graph isomorphism. -/
theorem Iso.isHamiltonianColoring_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (h : W → ℕ) :
    IsHamiltonianColoring G (h ∘ f) ↔ IsHamiltonianColoring H h := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ hh.comp_iso f⟩
  have heq : (h ∘ f) ∘ f.symm = h := by
    ext w
    simp
  rw [← heq]
  exact hh.comp_iso f.symm

/-- Adding a constant to every color preserves the Hamiltonian coloring property. -/
theorem IsHamiltonianColoring.add_const [Fintype V] {G : SimpleGraph V} {h : V → ℕ}
    (hh : IsHamiltonianColoring G h) (c : ℕ) :
    IsHamiltonianColoring G (fun v ↦ h v + c) := by
  intro u v huv
  simpa [Nat.dist_add_add_right] using hh huv

/-- Subtracting a uniform lower bound `c` from every color preserves the Hamiltonian coloring
property. -/
theorem IsHamiltonianColoring.sub_const [Fintype V] {G : SimpleGraph V} {h : V → ℕ}
    (hh : IsHamiltonianColoring G h) {c : ℕ} (hc : ∀ v, c ≤ h v) :
    IsHamiltonianColoring G (fun v ↦ h v - c) := by
  intro u v huv
  have hdist : Nat.dist (h u - c) (h v - c) = Nat.dist (h u) (h v) := by
    rw [← Nat.dist_add_add_right (h u - c) c (h v - c), Nat.sub_add_cancel (hc u),
      Nat.sub_add_cancel (hc v)]
  rw [hdist]
  exact hh huv

/-- Passing to a supergraph preserves Hamiltonian colorings. -/
theorem IsHamiltonianColoring.mono [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    {h : V → ℕ} (hh : IsHamiltonianColoring G h) : IsHamiltonianColoring H h := by
  intro u v huv
  exact (hh huv).trans (Nat.add_le_add_right (detourDist_mono hle u v) _)

/-- Every finite simple graph admits at least one Hamiltonian coloring. -/
theorem exists_isHamiltonianColoring [Fintype V] (G : SimpleGraph V) :
    ∃ h : V → ℕ, IsHamiltonianColoring G h := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun v ↦ (Fintype.card V - 1) * (e v).val, fun u v huv ↦ ?_⟩
  have hne : (e u).val ≠ (e v).val := fun h ↦ huv (e.injective (Fin.ext h))
  have hpos : 1 ≤ Nat.dist (e u).val (e v).val := Nat.dist_pos_of_ne hne
  have hmul : Fintype.card V - 1 ≤ Nat.dist ((Fintype.card V - 1) * (e u).val)
      ((Fintype.card V - 1) * (e v).val) := by
    rw [Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_right _ hpos
  exact hmul.trans (Nat.le_add_left _ _)

end HamiltonianColoring

/-! ### Coloring Span -/

section ColoringSpan

variable {V W : Type*}

/-- The **coloring span** of `h : V → ℕ` on a finite vertex type `V` is the maximum pairwise
distance `Nat.dist (h u) (h v)` over all `u, v : V`. -/
def coloringSpan [Fintype V] (h : V → ℕ) : ℕ :=
  (Finset.univ ×ˢ Finset.univ).sup fun p : V × V ↦ Nat.dist (h p.1) (h p.2)

/-- Definitional expansion of `PaperLib.SimpleGraph.coloringSpan`. -/
theorem coloringSpan_def [Fintype V] (h : V → ℕ) :
    coloringSpan h =
      (Finset.univ ×ˢ Finset.univ).sup fun p : V × V ↦ Nat.dist (h p.1) (h p.2) := by
  rfl

/-- Every pairwise color distance is bounded above by `coloringSpan h`. -/
theorem natDist_le_coloringSpan [Fintype V] (h : V → ℕ) (u v : V) :
    Nat.dist (h u) (h v) ≤ coloringSpan h := by
  rw [coloringSpan_def]
  have hmem : (u, v) ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩
  exact Finset.le_sup (f := fun p : V × V ↦ Nat.dist (h p.1) (h p.2)) hmem

/-- On a nonempty finite vertex type, `coloringSpan h` is attained by some pair of vertices. -/
theorem exists_natDist_eq_coloringSpan [Fintype V] [Nonempty V] (h : V → ℕ) :
    ∃ u v : V, Nat.dist (h u) (h v) = coloringSpan h := by
  have hne : (Finset.univ ×ˢ Finset.univ : Finset (V × V)).Nonempty :=
    Finset.Nonempty.product Finset.univ_nonempty Finset.univ_nonempty
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup _ hne (fun p : V × V ↦ Nat.dist (h p.1) (h p.2))
  exact ⟨p.1, p.2, hp.symm⟩

/-- Adding a constant to a coloring does not change its span. -/
@[simp]
theorem coloringSpan_add_const [Fintype V] (h : V → ℕ) (c : ℕ) :
    coloringSpan (fun v ↦ h v + c) = coloringSpan h := by
  simp only [coloringSpan_def, Nat.dist_add_add_right]

/-- Subtracting a uniform lower bound `c` from a coloring does not change its span. -/
theorem coloringSpan_sub_const [Fintype V] {h : V → ℕ} {c : ℕ} (hc : ∀ v, c ≤ h v) :
    coloringSpan (fun v ↦ h v - c) = coloringSpan h := by
  refine Finset.sup_congr rfl fun p _ ↦ ?_
  rw [← Nat.dist_add_add_right (h p.1 - c) c (h p.2 - c), Nat.sub_add_cancel (hc p.1),
    Nat.sub_add_cancel (hc p.2)]

/-- Precomposing a coloring with a vertex equivalence leaves its span unchanged. -/
@[simp]
theorem coloringSpan_comp_equiv [Fintype V] [Fintype W] (h : W → ℕ) (e : V ≃ W) :
    coloringSpan (h ∘ e) = coloringSpan h := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p _ ↦ ?_
    exact natDist_le_coloringSpan h (e p.1) (e p.2)
  · refine Finset.sup_le fun p _ ↦ ?_
    have h1 : h p.1 = (h ∘ e) (e.symm p.1) := by simp
    have h2 : h p.2 = (h ∘ e) (e.symm p.2) := by simp
    rw [h1, h2]
    exact natDist_le_coloringSpan (h ∘ e) (e.symm p.1) (e.symm p.2)

/-- On a nonempty finite vertex type, `coloringSpan h` equals the maximum color minus the minimum
color. -/
theorem coloringSpan_eq_sup_sub_inf' [Fintype V] [Nonempty V] (h : V → ℕ) :
    coloringSpan h =
      Finset.univ.sup' Finset.univ_nonempty h - Finset.univ.inf' Finset.univ_nonempty h := by
  let M : ℕ := Finset.univ.sup' Finset.univ_nonempty h
  let m : ℕ := Finset.univ.inf' Finset.univ_nonempty h
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p _ ↦ ?_
    have hm1 : m ≤ h p.1 := Finset.inf'_le h (Finset.mem_univ p.1)
    have hM1 : h p.1 ≤ M := Finset.le_sup' h (Finset.mem_univ p.1)
    have hm2 : m ≤ h p.2 := Finset.inf'_le h (Finset.mem_univ p.2)
    have hM2 : h p.2 ≤ M := Finset.le_sup' h (Finset.mem_univ p.2)
    rw [Nat.dist_eq_max_sub_min]
    omega
  · have hle : h v ≤ h u := by
      rw [← hu, ← hv]
      exact (Finset.inf'_le h (Finset.mem_univ u)).trans (Finset.le_sup' h (Finset.mem_univ u))
    have hdist : M - m = Nat.dist (h u) (h v) := by
      dsimp [M, m]
      rw [hu, hv, Nat.dist_eq_sub_of_le_right hle]
    rw [hdist]
    exact natDist_le_coloringSpan h u v

/-- A coloring on a finite vertex type has span `0` if and only if it is constant. -/
theorem coloringSpan_eq_zero_iff [Fintype V] (h : V → ℕ) :
    coloringSpan h = 0 ↔ ∀ u v : V, h u = h v := by
  constructor
  · intro h0 u v
    have hle : Nat.dist (h u) (h v) ≤ 0 := h0 ▸ natDist_le_coloringSpan h u v
    exact Nat.eq_of_dist_eq_zero (Nat.le_zero.mp hle)
  · intro hconst
    refine Nat.le_zero.mp (Finset.sup_le fun p _ ↦ ?_)
    rw [hconst p.1 p.2, Nat.dist_self]

end ColoringSpan

/-! ### Hamiltonian Chromatic Number and Optimal Colorings -/

section HamiltonianChromaticNumber

variable {V W : Type*}

/-- The **Hamiltonian chromatic number** `hamiltonianChromaticNumber G` of a finite simple graph
`G` is the minimum span over all Hamiltonian colorings of `G`. -/
noncomputable def hamiltonianChromaticNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ h : V → ℕ, IsHamiltonianColoring G h ∧ coloringSpan h = k }

/-- Definitional expansion of `PaperLib.SimpleGraph.hamiltonianChromaticNumber`. -/
theorem hamiltonianChromaticNumber_def [Fintype V] (G : SimpleGraph V) :
    hamiltonianChromaticNumber G =
      sInf { k : ℕ | ∃ h : V → ℕ, IsHamiltonianColoring G h ∧ coloringSpan h = k } := by
  rfl

/-- A Hamiltonian coloring `h` of `G` is **optimal** if its span equals
`hamiltonianChromaticNumber G`. -/
def IsOptimalHamiltonianColoring [Fintype V] (G : SimpleGraph V) (h : V → ℕ) : Prop :=
  IsHamiltonianColoring G h ∧ coloringSpan h = hamiltonianChromaticNumber G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOptimalHamiltonianColoring`. -/
theorem isOptimalHamiltonianColoring_def [Fintype V] (G : SimpleGraph V) (h : V → ℕ) :
    IsOptimalHamiltonianColoring G h =
      (IsHamiltonianColoring G h ∧ coloringSpan h = hamiltonianChromaticNumber G) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsOptimalHamiltonianColoring`. -/
@[grind =]
theorem isOptimalHamiltonianColoring_iff [Fintype V] (G : SimpleGraph V) (h : V → ℕ) :
    IsOptimalHamiltonianColoring G h ↔
      IsHamiltonianColoring G h ∧ coloringSpan h = hamiltonianChromaticNumber G := by
  rfl

/-- The span of any Hamiltonian coloring upper-bounds `hamiltonianChromaticNumber G`. -/
theorem hamiltonianChromaticNumber_le_of_isHamiltonianColoring [Fintype V] {G : SimpleGraph V}
    {h : V → ℕ} (hh : IsHamiltonianColoring G h) :
    hamiltonianChromaticNumber G ≤ coloringSpan h :=
  Nat.sInf_le ⟨h, hh, rfl⟩

/-- Every finite simple graph admits an optimal Hamiltonian coloring. -/
theorem exists_optimalHamiltonianColoring [Fintype V] (G : SimpleGraph V) :
    ∃ h : V → ℕ, IsOptimalHamiltonianColoring G h := by
  obtain ⟨h₀, hh₀⟩ := exists_isHamiltonianColoring G
  exact Nat.sInf_mem
    (s := { k : ℕ | ∃ h : V → ℕ, IsHamiltonianColoring G h ∧ coloringSpan h = k })
    ⟨coloringSpan h₀, h₀, hh₀, rfl⟩

/-- Every nonempty finite simple graph admits an optimal Hamiltonian coloring whose minimum value
is `0` and whose values are all bounded by `hamiltonianChromaticNumber G`. -/
theorem exists_optimalHamiltonianColoring_min_zero [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ h : V → ℕ, IsOptimalHamiltonianColoring G h ∧ (∃ x₀ : V, h x₀ = 0) ∧
      ∀ v : V, h v ≤ hamiltonianChromaticNumber G := by
  obtain ⟨h₀, hh₀, hspan₀⟩ := exists_optimalHamiltonianColoring G
  let m : ℕ := Finset.univ.inf' Finset.univ_nonempty h₀
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h₀
  have hle : ∀ v : V, m ≤ h₀ v := fun v ↦ Finset.inf'_le h₀ (Finset.mem_univ v)
  let h : V → ℕ := fun v ↦ h₀ v - m
  have hh : IsHamiltonianColoring G h := hh₀.sub_const hle
  have hspan : coloringSpan h = hamiltonianChromaticNumber G := by
    rw [← hspan₀]
    exact coloringSpan_sub_const hle
  refine ⟨h, ⟨hh, hspan⟩, ⟨x₀, by simp [h, m, hx₀]⟩, fun v ↦ ?_⟩
  have hv0 : h x₀ = 0 := by simp [h, m, hx₀]
  calc
    h v = Nat.dist (h v) (h x₀) := by rw [hv0, Nat.dist_zero_right]
    _ ≤ coloringSpan h := natDist_le_coloringSpan h v x₀
    _ = hamiltonianChromaticNumber G := hspan

/-- Isomorphic finite graphs have equal Hamiltonian chromatic numbers. -/
theorem Iso.hamiltonianChromaticNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) :
    hamiltonianChromaticNumber G = hamiltonianChromaticNumber H := by
  have hset : { k : ℕ | ∃ h : V → ℕ, IsHamiltonianColoring G h ∧ coloringSpan h = k } =
      { k : ℕ | ∃ c : W → ℕ, IsHamiltonianColoring H c ∧ coloringSpan c = k } := by
    ext k
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h ∘ f.symm, ?_, ?_⟩
      · exact (Iso.isHamiltonianColoring_comp_iff f.symm _).mpr hh
      · exact coloringSpan_comp_equiv h f.symm.toEquiv
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c ∘ f, hc.comp_iso f, ?_⟩
      exact coloringSpan_comp_equiv c f.toEquiv
  rw [hamiltonianChromaticNumber_def, hamiltonianChromaticNumber_def, hset]

/-- Adding edges cannot increase the Hamiltonian chromatic number. -/
@[gcongr]
theorem hamiltonianChromaticNumber_anti [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    hamiltonianChromaticNumber H ≤ hamiltonianChromaticNumber G := by
  obtain ⟨h, hh, hspan⟩ := exists_optimalHamiltonianColoring G
  calc
    hamiltonianChromaticNumber H ≤ coloringSpan h :=
      hamiltonianChromaticNumber_le_of_isHamiltonianColoring (hh.mono hle)
    _ = hamiltonianChromaticNumber G := hspan

/-- Any graph on at most one vertex has Hamiltonian chromatic number `0`. -/
@[simp]
theorem hamiltonianChromaticNumber_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : hamiltonianChromaticNumber G = 0 := by
  refine Nat.le_zero.mp ?_
  have hh : IsHamiltonianColoring G (fun _ : V ↦ 0) := fun u v huv ↦
    (huv (Subsingleton.elim u v)).elim
  have hspan : coloringSpan (fun _ : V ↦ 0) = 0 := (coloringSpan_eq_zero_iff _).mpr fun _ _ ↦ rfl
  rw [← hspan]
  exact hamiltonianChromaticNumber_le_of_isHamiltonianColoring hh

/-- Every finite complete graph has Hamiltonian chromatic number `0`. -/
@[simp]
theorem hamiltonianChromaticNumber_top [Fintype V] :
    hamiltonianChromaticNumber (⊤ : SimpleGraph V) = 0 := by
  refine Nat.le_zero.mp ?_
  have hh : IsHamiltonianColoring (⊤ : SimpleGraph V) (fun _ : V ↦ 0) := by
    intro u v huv
    rw [detourDist_top huv]
    exact Nat.le_add_right _ _
  have hspan : coloringSpan (fun _ : V ↦ 0) = 0 := (coloringSpan_eq_zero_iff _).mpr fun _ _ ↦ rfl
  rw [← hspan]
  exact hamiltonianChromaticNumber_le_of_isHamiltonianColoring hh

end HamiltonianChromaticNumber

end PaperLib.SimpleGraph
