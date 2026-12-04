module

public import PaperLib.Combinatorics.SimpleGraph.HamiltonianColoring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tree Degree--Detour Dichotomy and Canonical Graph-Family Evaluations

This module builds on `PaperLib.Combinatorics.SimpleGraph.HamiltonianColoring.Defs` to establish
the structural dichotomy for finite trees and exact evaluations of the Hamiltonian chromatic number
on canonical graph families under standard Lean axioms:

1. **Path-length vs. maximum-degree characterization for finite trees**:
   * `PaperLib.SimpleGraph.IsTree.exists_isPath_length_eq_card_sub_one_imp`: if a finite tree `T`
     admits a simple path of length `Fintype.card V - 1`, then `T ≃g pathGraph (Fintype.card V)`
     and every vertex of `T` has degree at most `2`.
   * `PaperLib.SimpleGraph.IsTree.forall_detourDist_lt_card_sub_one_iff_exists_three_le_degree`:
     a finite tree satisfies `∀ u v, detourDist T u v < Fintype.card V - 1` if and only if some
     vertex has degree at least `3` (equivalently `3 ≤ T.maxDegree`), which also forces
     `4 ≤ Fintype.card V`.
   * `PaperLib.SimpleGraph.IsTree.IsHamiltonianColoring.injective_of_exists_three_le_degree` and
     `PaperLib.SimpleGraph.IsTree.IsHamiltonianColoring.injective_of_three_le_maxDegree`: every
     Hamiltonian coloring of a finite tree with a vertex of degree at least `3` is injective.
   * `PaperLib.SimpleGraph.IsTree.exists_optimal_order_of_exists_three_le_degree` and
     `PaperLib.SimpleGraph.IsTree.exists_optimal_order_of_three_le_maxDegree`: every finite tree
     with a vertex of degree at least `3` admits an optimal Hamiltonian coloring `h` and a vertex
     enumeration `x : Fin (Fintype.card V) ≃ V` with `h (x 0) = 0`, `StrictMono (h ∘ x)`, and
     `h (x ⟨Fintype.card V - 1, _⟩) = hamiltonianChromaticNumber T`.
2. **Canonical graph-family evaluations** (shifted to base color `0`):
   * `PaperLib.SimpleGraph.hamiltonianChromaticNumber_pathGraph_two`:
     `hamiltonianChromaticNumber (pathGraph 2) = 0`.
   * `PaperLib.SimpleGraph.hamiltonianChromaticNumber_pathGraph_three`:
     `hamiltonianChromaticNumber (pathGraph 3) = 1`.
   * `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph_of_card_le_two` and
     `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph`:
     `hamiltonianChromaticNumber (starGraph r)` equals `0` for `Fintype.card V ≤ 2`, and
     `(Fintype.card V - 2) ^ 2` for `2 ≤ Fintype.card V`.
3. **Sharpness and base-case witnesses**:
   * `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph_fin_one`:
     `hamiltonianChromaticNumber (starGraph (0 : Fin 1)) = 0`, witnessing sharpness of
     `2 ≤ Fintype.card V` for `(n - 2) ^ 2`.
   * `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph_fin_four`:
     `hamiltonianChromaticNumber (starGraph (0 : Fin 4)) = 4`.
   * `PaperLib.SimpleGraph.isHamiltonianColoring_const_zero_pathGraph_two`: `pathGraph 2` is a
     tree with `maxDegree = 1 < 3` admitting the non-injective Hamiltonian coloring `fun _ ↦ 0`,
     witnessing sharpness of `3 ≤ T.maxDegree` for injectivity.

## Main results

* `PaperLib.SimpleGraph.IsTree.exists_isPath_length_eq_card_sub_one_imp`,
  `PaperLib.SimpleGraph.IsTree.exists_isPath_length_eq_card_sub_one_iff`,
  `PaperLib.SimpleGraph.four_le_card_of_exists_three_le_degree`,
  `PaperLib.SimpleGraph.IsTree.four_le_card_of_three_le_maxDegree`,
  `PaperLib.SimpleGraph.IsTree.detourDist_lt_card_sub_one_of_exists_three_le_degree`,
  `PaperLib.SimpleGraph.IsTree.detourDist_lt_card_sub_one_of_three_le_maxDegree`,
  `PaperLib.SimpleGraph.IsTree.forall_detourDist_lt_card_sub_one_iff_exists_three_le_degree`,
  `PaperLib.SimpleGraph.IsTree.IsHamiltonianColoring.injective_of_exists_three_le_degree`,
  `PaperLib.SimpleGraph.IsTree.IsHamiltonianColoring.injective_of_three_le_maxDegree`,
  `PaperLib.SimpleGraph.IsTree.exists_optimal_order_of_exists_three_le_degree`,
  `PaperLib.SimpleGraph.IsTree.exists_optimal_order_of_three_le_maxDegree`.
* `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph_of_card_le_two`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_pathGraph_two`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_pathGraph_three`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph_fin_one`,
  `PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph_fin_four`,
  `PaperLib.SimpleGraph.isHamiltonianColoring_const_zero_pathGraph_two`.

## References

* Gary Chartrand and Ping Zhang, *Chromatic Graph Theory*, Chapman & Hall/CRC, 2008.
  DOI: `10.1201/9780429438868`.
* Béla Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
* Jerrold R. Griggs and Roger K. Yeh, *Labelling Graphs with a Condition at Distance 2*,
  SIAM Journal on Discrete Mathematics **5** (1992), 586–595. DOI: `10.1137/0405048`.
* Daphne Der-Fen Liu and Xuding Zhu, *Multilevel Distance Labelings for Paths and Cycles*,
  SIAM Journal on Discrete Mathematics **19** (2005), 610–621. DOI: `10.1137/s0895480102417768`.

## Tags

simple graph, tree, detour distance, Hamiltonian coloring, Hamiltonian chromatic number, star graph
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Path-Length vs. Maximum-Degree Characterization for Trees -/

section TreeCharacterization

variable {V : Type*} {T : SimpleGraph V}

private lemma degree_pathGraph_le_two (n : ℕ) (k : Fin n) : (pathGraph n).degree k ≤ 2 := by
  let s : Finset (Fin n) :=
    (if hk : k.val + 1 < n then {⟨k.val + 1, hk⟩} else ∅) ∪
      (if hk0 : 0 < k.val then {⟨k.val - 1, by omega⟩} else ∅)
  have hsub : (pathGraph n).neighborFinset k ⊆ s := by
    intro j hj
    rw [mem_neighborFinset, pathGraph_adj] at hj
    simp only [Finset.mem_union, s]
    rcases hj with h1 | h2
    · left
      split_ifs with hk
      · simp [h1]
      · omega
    · right
      split_ifs with hk0
      · simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      · omega
  have hcard : s.card ≤ 2 := by
    dsimp [s]
    refine (Finset.card_union_le _ _).trans ?_
    split_ifs <;> simp
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans hcard

private lemma pathGraph_exists_isPath_zero (n : ℕ) :
    ∀ k : ℕ, (hk : k < n) →
      ∃ p : (pathGraph n).Walk ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨k, hk⟩,
        p.IsPath ∧ p.length = k ∧ ∀ v ∈ p.support, v.val ≤ k
  | 0, hk => ⟨Walk.nil, Walk.IsPath.nil, rfl, fun v hv ↦ by simp_all⟩
  | k + 1, hk => by
    obtain ⟨p, hp, hlen, hle⟩ := pathGraph_exists_isPath_zero n k (Nat.lt_of_succ_lt hk)
    have hadj : (pathGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    have hnot : ⟨k + 1, hk⟩ ∉ p.support := fun hmem ↦ by
      have hle' := hle ⟨k + 1, hk⟩ hmem
      dsimp at hle'
      omega
    refine ⟨p.concat hadj, hp.concat hnot hadj, by simp [hlen], fun v hv ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact (hle v hv).trans (Nat.le_succ k)
    · exact le_rfl

/-- If a finite tree `T` contains a simple path of length `Fintype.card V - 1`, then `T` is
isomorphic to `pathGraph (Fintype.card V)` and every vertex of `T` has degree at most `2`. -/
theorem IsTree.exists_isPath_length_eq_card_sub_one_imp [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree)
    (h : ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧ p.length = Fintype.card V - 1) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) ∧ ∀ v : V, T.degree v ≤ 2 := by
  classical
  obtain ⟨u, v, p, hp, hlen⟩ := h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hcard : p.length + 1 = Fintype.card V := by omega
  have hham : p.IsHamiltonian := Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp, hlen⟩
  have hsupp : ∀ x : V, x ∈ p.support := hham.mem_support
  have heq : p.edges.toFinset = T.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
    · exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hp.support_nodup),
        Walk.length_edges]
      have htree := hT.card_edgeFinset
      omega
  have htop : p.toSubgraph = ⊤ := by
    ext a b
    · simpa using hsupp a
    · rw [Subgraph.top_adj]
      refine ⟨fun h ↦ h.adj_sub, fun h ↦ Walk.adj_toSubgraph_iff_mem_edges.mpr ?_⟩
      rw [← List.mem_toFinset, heq]
      exact mem_edgeFinset.mpr h
  have hiso : p.toSubgraph.coe ≃g T := by
    rw [htop]
    exact Subgraph.topIso
  have hne_iso : Nonempty (T ≃g pathGraph (Fintype.card V)) := by
    rw [← hcard]
    exact ⟨(hp.pathGraphIsoToSubgraph.trans hiso).symm⟩
  refine ⟨hne_iso, fun w ↦ ?_⟩
  obtain ⟨f⟩ := hne_iso
  rw [← f.degree_eq w]
  exact degree_pathGraph_le_two (Fintype.card V) (f w)

/-- A finite tree contains a simple path of length `Fintype.card V - 1` if and only if every
vertex has degree at most `2`. -/
theorem IsTree.exists_isPath_length_eq_card_sub_one_iff [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) :
    (∃ (u v : V) (p : T.Walk u v), p.IsPath ∧ p.length = Fintype.card V - 1) ↔
      ∀ v : V, T.degree v ≤ 2 := by
  refine ⟨fun h ↦ (IsTree.exists_isPath_length_eq_card_sub_one_imp hT h).2, fun hdeg ↦ ?_⟩
  obtain ⟨f⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  obtain ⟨p, hp, hlen, -⟩ := pathGraph_exists_isPath_zero (Fintype.card V)
    (Fintype.card V - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
  refine ⟨f.symm ⟨0, hpos⟩, f.symm ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩,
    p.map f.symm.toHom, hp.map f.symm.injective, ?_⟩
  simpa using hlen

/-- If a finite simple graph has a vertex of degree at least `3`, then it has at least `4`
vertices. -/
theorem four_le_card_of_exists_three_le_degree [Fintype V] [DecidableRel T.Adj]
    (hdeg : ∃ x : V, 3 ≤ T.degree x) : 4 ≤ Fintype.card V := by
  obtain ⟨x, hx⟩ := hdeg
  have hlt : T.degree x < Fintype.card V := T.degree_lt_card_verts x
  omega

/-- If a finite tree has maximum degree at least `3`, then it has at least `4` vertices. -/
theorem IsTree.four_le_card_of_three_le_maxDegree [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hmax : 3 ≤ T.maxDegree) : 4 ≤ Fintype.card V := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨x, hx⟩ := T.exists_maximal_degree_vertex
  exact four_le_card_of_exists_three_le_degree ⟨x, hx ▸ hmax⟩

/-- In a finite tree with a vertex of degree at least `3`, every pair of vertices has detour
distance strictly less than `Fintype.card V - 1`. -/
theorem IsTree.detourDist_lt_card_sub_one_of_exists_three_le_degree
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : ∃ x : V, 3 ≤ T.degree x)
    (u v : V) : detourDist T u v < Fintype.card V - 1 := by
  have hle : detourDist T u v ≤ Fintype.card V - 1 := detourDist_le_fintypeCard_sub_one T u v
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨p, hp, hlen⟩ := exists_isPath_length_eq_detourDist (hT.connected u v)
  have hle2 :=
    (IsTree.exists_isPath_length_eq_card_sub_one_imp hT ⟨u, v, p, hp, hlen.trans heq⟩).2
  obtain ⟨x, hx⟩ := hdeg
  have hx2 := hle2 x
  omega

/-- In a finite tree with maximum degree at least `3`, every pair of vertices has detour distance
strictly less than `Fintype.card V - 1`. -/
theorem IsTree.detourDist_lt_card_sub_one_of_three_le_maxDegree
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (hmax : 3 ≤ T.maxDegree)
    (u v : V) : detourDist T u v < Fintype.card V - 1 := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨x, hx⟩ := T.exists_maximal_degree_vertex
  exact IsTree.detourDist_lt_card_sub_one_of_exists_three_le_degree hT ⟨x, hx ▸ hmax⟩ u v

/-- A finite tree has all pairwise detour distances strictly below `Fintype.card V - 1` if and
only if it has a vertex of degree at least `3`. -/
theorem IsTree.forall_detourDist_lt_card_sub_one_iff_exists_three_le_degree
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    (∀ u v : V, detourDist T u v < Fintype.card V - 1) ↔ ∃ x : V, 3 ≤ T.degree x := by
  refine ⟨fun hlt ↦ ?_,
    fun hdeg ↦ IsTree.detourDist_lt_card_sub_one_of_exists_three_le_degree hT hdeg⟩
  by_contra hno
  push Not at hno
  have hdeg2 : ∀ x : V, T.degree x ≤ 2 := fun x ↦ Nat.lt_succ_iff.mp (hno x)
  obtain ⟨u, v, p, hp, hlen⟩ := (IsTree.exists_isPath_length_eq_card_sub_one_iff hT).mpr hdeg2
  have hle : Fintype.card V - 1 ≤ detourDist T u v := hlen ▸ le_detourDist_of_isPath hp
  have hlt_uv := hlt u v
  omega

/-- Every Hamiltonian coloring of a finite tree with a vertex of degree at least `3` is
injective. -/
theorem IsTree.IsHamiltonianColoring.injective_of_exists_three_le_degree
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : ∃ x : V, 3 ≤ T.degree x)
    {h : V → ℕ} (hh : IsHamiltonianColoring T h) : Function.Injective h := by
  intro u v huv
  by_contra hne
  have hcond := (isHamiltonianColoring_iff T h).mp hh hne
  have hdist0 : Nat.dist (h u) (h v) = 0 := Nat.dist_eq_zero huv
  have hlt := IsTree.detourDist_lt_card_sub_one_of_exists_three_le_degree hT hdeg u v
  omega

/-- Every Hamiltonian coloring of a finite tree with `3 ≤ T.maxDegree` is injective. -/
theorem IsTree.IsHamiltonianColoring.injective_of_three_le_maxDegree
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (hmax : 3 ≤ T.maxDegree)
    {h : V → ℕ} (hh : IsHamiltonianColoring T h) : Function.Injective h := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨x, hx⟩ := T.exists_maximal_degree_vertex
  exact IsTree.IsHamiltonianColoring.injective_of_exists_three_le_degree hT ⟨x, hx ▸ hmax⟩ hh

/-- Every finite tree with a vertex of degree at least `3` admits an optimal Hamiltonian coloring
`h` and a strictly increasing ordering `x : Fin (Fintype.card V) ≃ V` with `h (x 0) = 0`,
`StrictMono (h ∘ x)`, and `h (x ⟨Fintype.card V - 1, _⟩) = hamiltonianChromaticNumber T`. -/
theorem IsTree.exists_optimal_order_of_exists_three_le_degree
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : ∃ x : V, 3 ≤ T.degree x) :
    ∃ (h : V → ℕ) (x : Fin (Fintype.card V) ≃ V),
      IsOptimalHamiltonianColoring T h ∧
        h (x ⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩) = 0 ∧
        StrictMono (h ∘ x) ∧
        h (x ⟨Fintype.card V - 1,
          Nat.sub_lt (Fintype.card_pos_iff.mpr hT.connected.nonempty) Nat.zero_lt_one⟩) =
          hamiltonianChromaticNumber T := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨h, hh, ⟨x₀, hx₀⟩, hle⟩ := exists_optimalHamiltonianColoring_min_zero T
  obtain ⟨hh_col, hh_span⟩ := (isOptimalHamiltonianColoring_iff T h).mp hh
  have hinj : Function.Injective h :=
    IsTree.IsHamiltonianColoring.injective_of_exists_three_le_degree hT hdeg hh_col
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (h ∘ e)
  let x : Fin (Fintype.card V) ≃ V := σ.trans e
  have hmono : Monotone (h ∘ x) := by
    simpa [x, Function.comp_assoc] using Tuple.monotone_sort (h ∘ e)
  have hsmono : StrictMono (h ∘ x) := hmono.strictMono_of_injective (hinj.comp x.injective)
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩
  let iLast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1,
      Nat.sub_lt (Fintype.card_pos_iff.mpr hT.connected.nonempty) Nat.zero_lt_one⟩
  have hi0 : h (x i0) = 0 := by
    have h0le : h (x i0) ≤ h (x (x.symm x₀)) := hmono (Fin.zero_le _)
    simpa [hx₀] using h0le
  have hiLast : h (x iLast) = hamiltonianChromaticNumber T := by
    refine le_antisymm (hle (x iLast)) ?_
    rw [← hh_span]
    obtain ⟨u, v, huv⟩ := exists_natDist_eq_coloringSpan h
    rw [← huv]
    have hle_u : h u ≤ h (x iLast) := by
      have hidx : x.symm u ≤ iLast := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (x.symm u).isLt)
      simpa using hmono hidx
    have hle_v : h v ≤ h (x iLast) := by
      have hidx : x.symm v ≤ iLast := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (x.symm v).isLt)
      simpa using hmono hidx
    rw [Nat.dist_eq_max_sub_min]
    omega
  exact ⟨h, x, hh, hi0, hsmono, hiLast⟩

/-- `maxDegree` form of
`PaperLib.SimpleGraph.IsTree.exists_optimal_order_of_exists_three_le_degree`. -/
theorem IsTree.exists_optimal_order_of_three_le_maxDegree
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (hmax : 3 ≤ T.maxDegree) :
    ∃ (h : V → ℕ) (x : Fin (Fintype.card V) ≃ V),
      IsOptimalHamiltonianColoring T h ∧
        h (x ⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩) = 0 ∧
        StrictMono (h ∘ x) ∧
        h (x ⟨Fintype.card V - 1,
          Nat.sub_lt (Fintype.card_pos_iff.mpr hT.connected.nonempty) Nat.zero_lt_one⟩) =
          hamiltonianChromaticNumber T := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨x, hx⟩ := T.exists_maximal_degree_vertex
  exact IsTree.exists_optimal_order_of_exists_three_le_degree hT ⟨x, hx ▸ hmax⟩

end TreeCharacterization

/-! ### Canonical Graph-Family Evaluations and Sharpness Witnesses -/

section CanonicalFamilies

variable {V : Type*}

private lemma detourDist_starGraph_center_left {r v : V} (hv : v ≠ r) :
    detourDist (starGraph r) r v = 1 := by
  rw [detourDist_eq_dist_of_isTree (isTree_starGraph r)]
  exact dist_eq_one_iff_adj.mpr (starGraph_center_adj hv.symm)

private lemma detourDist_starGraph_center_right {r v : V} (hv : v ≠ r) :
    detourDist (starGraph r) v r = 1 := by
  rw [detourDist_comm]
  exact detourDist_starGraph_center_left hv

private lemma detourDist_starGraph_leaf {r u v : V} (hu : u ≠ r) (hv : v ≠ r) (huv : u ≠ v) :
    detourDist (starGraph r) u v = 2 := by
  rw [detourDist_eq_dist_of_isTree (isTree_starGraph r)]
  have hnadj : ¬ (starGraph r).Adj u v := by simp [starGraph_adj, hu, hv]
  have hgt : 1 < (starGraph r).dist u v :=
    (connected_starGraph r).one_lt_dist_of_ne_of_not_adj huv hnadj
  let w : (starGraph r).Walk u v :=
    Walk.cons (starGraph_center_adj' hu.symm) (Walk.cons (starGraph_center_adj hv.symm) Walk.nil)
  have hle : (starGraph r).dist u v ≤ 2 := by
    simpa [w] using dist_le w
  omega

private lemma starGraph_upper_bound [Fintype V] (r : V) (hc : 2 ≤ Fintype.card V) :
    hamiltonianChromaticNumber (starGraph r) ≤ (Fintype.card V - 2) ^ 2 := by
  classical
  let n : ℕ := Fintype.card V
  let L := { v : V // v ≠ r }
  have hcardL : Fintype.card L = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let eL : L ≃ Fin (n - 1) := (Fintype.equivFin L).trans (Fin.castOrderIso hcardL).toEquiv
  let h : V → ℕ := fun v ↦
    if hv : v = r then 0 else (n - 2) + (eL ⟨v, hv⟩).val * (n - 3)
  have hh : IsHamiltonianColoring (starGraph r) h := by
    rw [isHamiltonianColoring_iff]
    intro u v huv
    by_cases hur : u = r
    · subst hur
      have hv_ne : v ≠ u := huv.symm
      rw [detourDist_starGraph_center_left hv_ne]
      have hhu : h u = 0 := by simp [h]
      have hhv : n - 2 ≤ h v := by
        dsimp [h]
        rw [dite_eq_right (fun heq ↦ absurd heq hv_ne)]
        exact Nat.le_add_right _ _
      rw [hhu, Nat.dist_zero_left]
      exact (show Fintype.card V - 1 ≤ 1 + h v by dsimp [n] at hhv; omega)
    · by_cases hvr : v = r
      · subst hvr
        rw [detourDist_starGraph_center_right hur]
        have hhv : h v = 0 := by simp [h]
        have hhu : n - 2 ≤ h u := by
          dsimp [h]
          rw [dite_eq_right (fun heq ↦ absurd heq hur)]
          exact Nat.le_add_right _ _
        rw [hhv, Nat.dist_zero_right]
        exact (show Fintype.card V - 1 ≤ 1 + h u by dsimp [n] at hhu; omega)
      · rw [detourDist_starGraph_leaf hur hvr huv]
        rcases Nat.lt_or_ge n 3 with hn3 | hn3
        · have hn2 : Fintype.card V = 2 := by dsimp [n] at hn3; omega
          rw [hn2]
          omega
        · have hne_idx : (eL ⟨u, hur⟩).val ≠ (eL ⟨v, hvr⟩).val := fun heq ↦
            huv (congrArg Subtype.val (eL.injective (Fin.ext heq)))
          have hpos_idx : 1 ≤ Nat.dist (eL ⟨u, hur⟩).val (eL ⟨v, hvr⟩).val :=
            Nat.dist_pos_of_ne hne_idx
          have hhu : h u = (n - 2) + (eL ⟨u, hur⟩).val * (n - 3) := by
            dsimp [h]; exact dite_eq_right fun heq ↦ absurd heq hur
          have hhv : h v = (n - 2) + (eL ⟨v, hvr⟩).val * (n - 3) := by
            dsimp [h]; exact dite_eq_right fun heq ↦ absurd heq hvr
          have hdist : n - 3 ≤ Nat.dist (h u) (h v) := by
            rw [hhu, hhv, Nat.dist_add_add_left, Nat.dist_mul_right]
            exact Nat.le_mul_of_pos_left _ hpos_idx
          dsimp [n] at hdist hn3
          omega
  have hle_val : ∀ v : V, h v ≤ (n - 2) ^ 2 := by
    intro v
    by_cases hvr : v = r
    · simp [h, hvr]
    · have hv_eq : h v = (n - 2) + (eL ⟨v, hvr⟩).val * (n - 3) := by
        dsimp [h]; exact dite_eq_right fun heq ↦ absurd heq hvr
      rw [hv_eq]
      rcases Nat.lt_or_ge n 3 with hn3 | hn3
      · have hsub2 : n - 2 = 0 := by dsimp [n] at hc hn3; omega
        have hsub3 : n - 3 = 0 := by dsimp [n] at hc hn3; omega
        rw [hsub2, hsub3]
        simp
      · have hlt : (eL ⟨v, hvr⟩).val < n - 1 := (eL ⟨v, hvr⟩).isLt
        have hle_idx : (eL ⟨v, hvr⟩).val ≤ n - 2 := by omega
        let k : ℕ := n - 3
        have hk1 : n - 2 = k + 1 := by omega
        have hk0 : n - 3 = k := rfl
        rw [hk1, hk0]
        have hmul : (eL ⟨v, hvr⟩).val * k ≤ (k + 1) * k :=
          Nat.mul_le_mul_right k (hk1 ▸ hle_idx)
        have hsq : (k + 1) + (k + 1) * k = (k + 1) ^ 2 := by
          rw [pow_two, Nat.mul_add, Nat.mul_one, add_comm]
        omega
  have hspan : coloringSpan h ≤ (n - 2) ^ 2 := by
    rw [coloringSpan_def]
    refine Finset.sup_le fun p _ ↦ ?_
    have h1 := hle_val p.1
    have h2 := hle_val p.2
    rw [Nat.dist_eq_max_sub_min]
    omega
  exact (hamiltonianChromaticNumber_le_of_isHamiltonianColoring hh).trans hspan

private lemma starGraph_chain_step {V : Type*} {r : V} {n : ℕ} {h : V → ℕ}
    {y : Fin (n - 1) → V} (hy_ne : ∀ i, y i ≠ r) (hy_inj : Function.Injective y)
    (hy_mono : Monotone (h ∘ y))
    (hh : ∀ ⦃u v : V⦄, u ≠ v → n - 1 ≤ detourDist (starGraph r) u v + Nat.dist (h u) (h v)) :
    ∀ d (a b : Fin (n - 1)), b.val = a.val + d →
      h (y a) + d * (n - 3) ≤ h (y b)
  | 0, a, b, hba => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    simp
  | d + 1, a, b, hba => by
    let c : Fin (n - 1) := ⟨a.val + d, by omega⟩
    have hih := starGraph_chain_step hy_ne hy_inj hy_mono hh d a c rfl
    have hcb_lt : c < b := by dsimp [c]; exact Fin.mk_lt_mk.mpr (by omega)
    have hcond := hh (hy_inj.ne hcb_lt.ne)
    rw [detourDist_starGraph_leaf (hy_ne c) (hy_ne b) (hy_inj.ne hcb_lt.ne)] at hcond
    have hle_cb : h (y c) ≤ h (y b) := hy_mono hcb_lt.le
    rw [Nat.dist_eq_sub_of_le hle_cb] at hcond
    rw [Nat.add_one_mul]
    omega

private lemma starGraph_lower_bound [Fintype V] (r : V) (hc : 3 ≤ Fintype.card V) :
    (Fintype.card V - 2) ^ 2 ≤ hamiltonianChromaticNumber (starGraph r) := by
  classical
  let n : ℕ := Fintype.card V
  obtain ⟨h, hopt⟩ := exists_optimalHamiltonianColoring (starGraph r)
  obtain ⟨hh, hspan⟩ := (isOptimalHamiltonianColoring_iff (starGraph r) h).mp hopt
  rw [← hspan]
  let L := { v : V // v ≠ r }
  have hcardL : Fintype.card L = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let eL : Fin (n - 1) ≃ L := (Fin.castOrderIso hcardL.symm).toEquiv.trans (Fintype.equivFin L).symm
  let σ : Equiv.Perm (Fin (n - 1)) := Tuple.sort (fun i : Fin (n - 1) ↦ h (eL i).1)
  let y : Fin (n - 1) → V := fun i ↦ (eL (σ i)).1
  have hy_ne : ∀ i, y i ≠ r := fun i ↦ (eL (σ i)).2
  have hy_inj : Function.Injective y :=
    Subtype.val_injective.comp (eL.injective.comp σ.injective)
  have hy_mono : Monotone (h ∘ y) := Tuple.monotone_sort (fun i : Fin (n - 1) ↦ h (eL i).1)
  have hh' : ∀ ⦃u v : V⦄, u ≠ v →
      n - 1 ≤ detourDist (starGraph r) u v + Nat.dist (h u) (h v) :=
    (isHamiltonianColoring_iff (starGraph r) h).mp hh
  have hleaf_center : ∀ i : Fin (n - 1), n - 2 ≤ Nat.dist (h (y i)) (h r) := fun i ↦ by
    have hcond := hh' (hy_ne i)
    rw [detourDist_starGraph_center_right (hy_ne i)] at hcond
    omega
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let iLast : Fin (n - 1) := ⟨n - 2, by omega⟩
  let a : ℕ := h (y i0)
  let b : ℕ := h (y iLast)
  let c : ℕ := h r
  have hab_chain : a + (n - 2) * (n - 3) ≤ b :=
    starGraph_chain_step hy_ne hy_inj hy_mono hh' (n - 2) i0 iLast (by simp [i0, iLast])
  have hsq_expand : ∀ k : ℕ, (k + 1) ^ 2 = (k + 1) + (k + 1) * k := fun k ↦ by
    rw [pow_two, Nat.mul_add, Nat.mul_one, add_comm]
  rcases le_total c a with hca | hac
  · have hstep0 := hleaf_center i0
    rw [Nat.dist_eq_sub_of_le_right hca] at hstep0
    have hcb : c + (n - 2) ^ 2 ≤ b := by
      let k : ℕ := n - 3
      have hk1 : n - 2 = k + 1 := by omega
      have hk0 : n - 3 = k := rfl
      rw [hk1, hsq_expand k]
      rw [hk1, hk0] at hab_chain
      change n - 2 ≤ a - c at hstep0
      rw [hk1] at hstep0
      omega
    have hspan_ge : Nat.dist (h r) (h (y iLast)) ≤ coloringSpan h :=
      natDist_le_coloringSpan h r (y iLast)
    rw [Nat.dist_eq_sub_of_le (show c ≤ b by omega)] at hspan_ge
    change b - c ≤ coloringSpan h at hspan_ge
    change (n - 2) ^ 2 ≤ coloringSpan h
    omega
  · rcases le_total b c with hbc | hcb
    · have hstepL := hleaf_center iLast
      rw [Nat.dist_eq_sub_of_le hbc] at hstepL
      have hac_sq : a + (n - 2) ^ 2 ≤ c := by
        let k : ℕ := n - 3
        have hk1 : n - 2 = k + 1 := by omega
        have hk0 : n - 3 = k := rfl
        rw [hk1, hsq_expand k]
        rw [hk1, hk0] at hab_chain
        change n - 2 ≤ c - b at hstepL
        rw [hk1] at hstepL
        omega
      have hspan_ge : Nat.dist (h (y i0)) (h r) ≤ coloringSpan h :=
        natDist_le_coloringSpan h (y i0) r
      rw [Nat.dist_eq_sub_of_le (show a ≤ c by omega)] at hspan_ge
      change c - a ≤ coloringSpan h at hspan_ge
      change (n - 2) ^ 2 ≤ coloringSpan h
      omega
    · rcases eq_or_lt_of_le hac with hca_eq | hac_lt
      · have hstep0 := hleaf_center i0
        change n - 2 ≤ Nat.dist a c at hstep0
        rw [← hca_eq, Nat.dist_self] at hstep0
        omega
      · rcases eq_or_lt_of_le hcb with hcb_eq | hcb_lt
        · have hstepL := hleaf_center iLast
          change n - 2 ≤ Nat.dist b c at hstepL
          rw [hcb_eq, Nat.dist_self] at hstepL
          omega
        · let S : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ c < h (y j)
          have hS_ne : S.Nonempty := ⟨iLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb_lt⟩⟩
          let j : Fin (n - 1) := S.min' hS_ne
          have hj_mem : c < h (y j) := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
          have hj_ne0 : j ≠ i0 := fun heq ↦ by
            have ha_gt : c < a := by
              dsimp [a]
              rw [← heq]
              exact hj_mem
            omega
          have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj_ne0 (Fin.ext h0)
          let i : Fin (n - 1) := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
          have hij : i < j := Fin.lt_def.mpr (Nat.sub_lt hj_pos Nat.zero_lt_one)
          have hi_not : i ∉ S := fun hiS ↦ absurd (S.min'_le i hiS) (not_le_of_gt hij)
          have hi_le : h (y i) ≤ c := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
            exact hi_not
          have hstep_i := hleaf_center i
          rw [Nat.dist_eq_sub_of_le hi_le] at hstep_i
          have hstep_j := hleaf_center j
          rw [Nat.dist_eq_sub_of_le_right hj_mem.le] at hstep_j
          have hleft := starGraph_chain_step hy_ne hy_inj hy_mono hh' i.val i0 i
            (zero_add i.val).symm
          have hright := starGraph_chain_step hy_ne hy_inj hy_mono hh'
            (n - 2 - j.val) j iLast (by dsimp [iLast]; omega)
          have hab_sq : a + (n - 2) ^ 2 ≤ b := by
            let k : ℕ := n - 3
            have hk1 : n - 2 = k + 1 := by omega
            have hk0 : n - 3 = k := rfl
            have hsum_idx : i.val + (n - 2 - j.val) = k := by dsimp [i]; omega
            have hmul_sum : i.val * k + (n - 2 - j.val) * k = k * k := by
              rw [← Nat.add_mul, hsum_idx]
            have hsq_k : (k + 1) ^ 2 ≤ k * k + 2 * (k + 1) := by
              rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
              omega
            change n - 2 ≤ c - h (y i) at hstep_i
            change n - 2 ≤ h (y j) - c at hstep_j
            rw [hk1] at hstep_i hstep_j ⊢
            rw [hk0] at hleft hright
            change a + i.val * k ≤ h (y i) at hleft
            change h (y j) + (n - 2 - j.val) * k ≤ b at hright
            omega
          have hspan_ge : Nat.dist (h (y i0)) (h (y iLast)) ≤ coloringSpan h :=
            natDist_le_coloringSpan h (y i0) (y iLast)
          have hmono0 : a ≤ b := hy_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
          rw [Nat.dist_eq_sub_of_le hmono0] at hspan_ge
          change b - a ≤ coloringSpan h at hspan_ge
          change (n - 2) ^ 2 ≤ coloringSpan h
          omega

/-- Any star graph on at most `2` vertices has Hamiltonian chromatic number `0`. -/
theorem hamiltonianChromaticNumber_starGraph_of_card_le_two [Fintype V] (r : V)
    (hc : Fintype.card V ≤ 2) : hamiltonianChromaticNumber (starGraph r) = 0 := by
  classical
  rcases (by omega : Fintype.card V ≤ 1 ∨ Fintype.card V = 2) with hc1 | hc2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc1
    exact hamiltonianChromaticNumber_of_subsingleton (starGraph r)
  · have htop : starGraph r = (⊤ : SimpleGraph V) := by
      ext u v
      rw [starGraph_adj, top_adj]
      refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
      by_contra hno
      push Not at hno
      have hcard3 : 3 ≤ Fintype.card V := by
        have hsub : ({u, v, r} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        have h3 : ({u, v, r} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hno.2]
          simp [huv, hno.1]
        omega
      omega
    rw [htop, hamiltonianChromaticNumber_top]

/-- For `2 ≤ Fintype.card V`, the star graph `starGraph r` has Hamiltonian chromatic number
`(Fintype.card V - 2) ^ 2`. -/
theorem hamiltonianChromaticNumber_starGraph [Fintype V] (r : V) (hc : 2 ≤ Fintype.card V) :
    hamiltonianChromaticNumber (starGraph r) = (Fintype.card V - 2) ^ 2 := by
  rcases eq_or_lt_of_le hc with hc2 | hc3
  · rw [← hc2]
    exact hamiltonianChromaticNumber_starGraph_of_card_le_two r (by omega)
  · exact le_antisymm (starGraph_upper_bound r hc) (starGraph_lower_bound r hc3)

/-- The `2`-vertex path graph `pathGraph 2` has Hamiltonian chromatic number `0`. -/
@[simp]
theorem hamiltonianChromaticNumber_pathGraph_two :
    hamiltonianChromaticNumber (pathGraph 2) = 0 := by
  rw [pathGraph_two_eq_top, hamiltonianChromaticNumber_top]

/-- The `3`-vertex path graph `pathGraph 3` has Hamiltonian chromatic number `1`. -/
@[simp]
theorem hamiltonianChromaticNumber_pathGraph_three :
    hamiltonianChromaticNumber (pathGraph 3) = 1 := by
  have heq : pathGraph 3 = starGraph (1 : Fin 3) := by
    ext u v
    fin_cases u <;> fin_cases v <;> decide
  rw [heq, hamiltonianChromaticNumber_starGraph (1 : Fin 3) (by decide)]
  decide

/-- Sharpness witness for `2 ≤ Fintype.card V` in
`PaperLib.SimpleGraph.hamiltonianChromaticNumber_starGraph`: the `1`-vertex star graph
`starGraph (0 : Fin 1)` has Hamiltonian chromatic number `0`. -/
theorem hamiltonianChromaticNumber_starGraph_fin_one :
    hamiltonianChromaticNumber (starGraph (0 : Fin 1)) = 0 :=
  hamiltonianChromaticNumber_starGraph_of_card_le_two (0 : Fin 1) (by decide)

/-- Nontrivial star witness: `K_{1,3}` (`starGraph (0 : Fin 4)`) has Hamiltonian chromatic
number `4`. -/
theorem hamiltonianChromaticNumber_starGraph_fin_four :
    hamiltonianChromaticNumber (starGraph (0 : Fin 4)) = 4 := by
  rw [hamiltonianChromaticNumber_starGraph (0 : Fin 4) (by decide)]
  decide

/-- Sharpness witness for `3 ≤ T.maxDegree` in
`PaperLib.SimpleGraph.IsTree.IsHamiltonianColoring.injective_of_three_le_maxDegree`: `pathGraph 2`
is a finite tree with `maxDegree = 1 < 3` that admits the non-injective constant `0` Hamiltonian
coloring. -/
theorem isHamiltonianColoring_const_zero_pathGraph_two :
    (pathGraph 2).IsTree ∧ (pathGraph 2).maxDegree = 1 ∧
      IsHamiltonianColoring (pathGraph 2) (fun _ : Fin 2 ↦ 0) ∧
      ¬ Function.Injective (fun _ : Fin 2 ↦ (0 : ℕ)) := by
  have htree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  have hdeg : (pathGraph 2).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  have hmax : (pathGraph 2).maxDegree = 1 := hdeg.maxDegree_eq
  have hcol : IsHamiltonianColoring (pathGraph 2) (fun _ : Fin 2 ↦ 0) := by
    rw [isHamiltonianColoring_iff]
    intro u v huv
    rw [pathGraph_two_eq_top, detourDist_top huv]
    exact Nat.le_add_right _ _
  have hnot_inj : ¬ Function.Injective (fun _ : Fin 2 ↦ (0 : ℕ)) := fun hinj ↦
    absurd (hinj (rfl : (0 : ℕ) = 0)) (by decide : (0 : Fin 2) ≠ 1)
  exact ⟨htree, hmax, hcol, hnot_inj⟩

end CanonicalFamilies

end PaperLib.SimpleGraph
