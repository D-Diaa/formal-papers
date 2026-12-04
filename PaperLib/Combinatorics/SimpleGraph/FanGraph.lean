module

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Fan Graphs

Defines the fan graph $F_n$ (`SimpleGraph.fanGraph n : SimpleGraph (Option (Fin n))`), formed
by joining a universal apex `none` to every vertex of `SimpleGraph.pathGraph n`, matching the
`Option (Fin m)` convention of `SimpleGraph.wheelGraph` in
`PaperLib.Combinatorics.VertexSpan.Metric`, together with its recognition predicate
`SimpleGraph.IsFan` and structural invariants.

## Main declarations

* Definition and decidable adjacency: `SimpleGraph.fanGraph`, `SimpleGraph.fanGraph_def`,
  `SimpleGraph.fanGraph_adj`, `SimpleGraph.instDecidableRelFanGraphAdj`.
* Universality, connectivity, radius, and wheel comparison:
  `SimpleGraph.isUniversal_fanGraph_none`, `SimpleGraph.connected_fanGraph`,
  `SimpleGraph.radius_fanGraph`, `SimpleGraph.toNat_radius_fanGraph`,
  `SimpleGraph.fanGraph_le_wheelGraph`, `SimpleGraph.fanGraph_eq_wheelGraph_of_le_two`.
* Degrees, edge count, acyclicity, bipartiteness, and triangle count:
  `SimpleGraph.degree_fanGraph_none`, `SimpleGraph.degree_fanGraph_some`,
  `SimpleGraph.card_edgeFinset_fanGraph`, `SimpleGraph.isBipartite_fanGraph_iff`,
  `SimpleGraph.isAcyclic_fanGraph_iff`, `SimpleGraph.isTree_fanGraph_iff`,
  `SimpleGraph.copyCount_top_fin_three_fanGraph`.
* Recognition predicate: `SimpleGraph.IsFan`, `SimpleGraph.isFan_def`, `SimpleGraph.isFan_iff`,
  `SimpleGraph.isFan_fanGraph`, `SimpleGraph.IsFan.congr`, `SimpleGraph.IsFan.connected`,
  `SimpleGraph.IsFan.finite`, `SimpleGraph.IsFan.nontrivial`,
  `SimpleGraph.IsFan.radius_eq_one`, `SimpleGraph.IsFan.toNat_radius_eq_one`,
  `SimpleGraph.IsFan.exists_isUniversal`.
* Concrete examples and boundary cases: `SimpleGraph.isFan_fanGraph_six`,
  `SimpleGraph.card_edgeFinset_fanGraph_six`, `SimpleGraph.copyCount_top_fin_three_fanGraph_six`,
  `SimpleGraph.isAcyclic_fanGraph_one`, `SimpleGraph.not_isAcyclic_fanGraph_two`,
  `SimpleGraph.not_isBipartite_fanGraph_two`, `SimpleGraph.fanGraph_three_ne_wheelGraph_three`,
  `SimpleGraph.not_isFan_fanGraph_zero`, `SimpleGraph.not_isFan_cycleGraph_four`.
-/

public section

namespace SimpleGraph

/-! ### Definition and decidable adjacency -/

section Definition

/-- The fan graph $F_n$ on `Option (Fin n)`, with apex `none` adjacent to every path vertex
`some i` and path edges given by `SimpleGraph.pathGraph n`. -/
def fanGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (pathGraph n).Adj i j
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some i => exact (pathGraph n).loopless.irrefl i h⟩

/-- Adjacency characterization of `SimpleGraph.fanGraph`. -/
@[simp, grind =] theorem fanGraph_adj {n : ℕ} {u v : Option (Fin n)} :
    (fanGraph n).Adj u v ↔
      match u, v with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some i, some j => (pathGraph n).Adj i j := Iff.rfl

/-- Definitional expansion of `SimpleGraph.fanGraph`. -/
theorem fanGraph_def (n : ℕ) :
    fanGraph n =
      { Adj := fun u v ↦
          match u, v with
          | none, none => False
          | none, some _ => True
          | some _, none => True
          | some i, some j => (pathGraph n).Adj i j
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨fun u h ↦ by
          cases u with
          | none => exact h
          | some i => exact (pathGraph n).loopless.irrefl i h⟩ } := by
  ext u v
  exact fanGraph_adj

/-- Computable decidable adjacency for `SimpleGraph.fanGraph`. -/
instance instDecidableRelFanGraphAdj (n : ℕ) : DecidableRel (fanGraph n).Adj
  | none, none => decidable_of_iff' False fanGraph_adj
  | none, some _ => decidable_of_iff' True fanGraph_adj
  | some _, none => decidable_of_iff' True fanGraph_adj
  | some i, some j => decidable_of_iff' ((pathGraph n).Adj i j) fanGraph_adj

end Definition

/-! ### Universality, connectivity, radius, and wheel comparison -/

section BasicProperties

/-- The apex vertex `none` of `SimpleGraph.fanGraph n` is universal. -/
theorem isUniversal_fanGraph_none (n : ℕ) : (fanGraph n).IsUniversal none := fun v hv ↦ by
  cases v with
  | none => exact (hv rfl).elim
  | some _ => trivial

/-- Every fan graph `SimpleGraph.fanGraph n` is connected. -/
theorem connected_fanGraph (n : ℕ) : (fanGraph n).Connected :=
  Connected.of_isUniversal (isUniversal_fanGraph_none n)

/-- For `1 ≤ n`, the fan graph `SimpleGraph.fanGraph n` has radius `1`. -/
theorem radius_fanGraph {n : ℕ} (hn : 1 ≤ n) : (fanGraph n).radius = 1 := by
  have : Nontrivial (Option (Fin n)) := ⟨none, some ⟨0, hn⟩, by simp⟩
  exact (isUniversal_fanGraph_none n).radius_eq_one

/-- For `1 ≤ n`, the fan graph `SimpleGraph.fanGraph n` has `ℕ`-valued radius `1`. -/
theorem toNat_radius_fanGraph {n : ℕ} (hn : 1 ≤ n) : (fanGraph n).radius.toNat = 1 := by
  rw [radius_fanGraph hn, ENat.toNat_one]

/-- Every fan graph `SimpleGraph.fanGraph n` is a subgraph of `SimpleGraph.wheelGraph n`. -/
theorem fanGraph_le_wheelGraph (n : ℕ) : fanGraph n ≤ wheelGraph n := by
  intro u v huv
  cases u with
  | none => cases v with | none => exact huv | some _ => trivial
  | some i =>
    cases v with
    | none => trivial
    | some j => exact pathGraph_le_cycleGraph huv

/-- For `n ≤ 2`, `SimpleGraph.fanGraph n` coincides with `SimpleGraph.wheelGraph n`. -/
theorem fanGraph_eq_wheelGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    fanGraph n = wheelGraph n := by
  ext u v
  cases u with
  | none => cases v <;> simp
  | some i =>
    cases v with
    | none => simp
    | some j =>
      simp only [fanGraph_adj, wheelGraph_adj]
      have hpath : pathGraph n = cycleGraph n := by
        interval_cases n
        · ext a; exact Fin.elim0 a
        · ext a b
          have ha : a = b := Subsingleton.elim a b
          subst ha
          simp
        · rw [pathGraph_two_eq_top, cycleGraph_two_eq_top]
      rw [hpath]

end BasicProperties

/-! ### Degrees and edge count -/

section DegreesAndEdges

private theorem neighborFinset_fanGraph_none (n : ℕ) :
    (fanGraph n).neighborFinset none = Finset.univ.map ⟨some, Option.some_injective _⟩ := by
  ext u
  cases u with
  | none => simp
  | some i => simp

private theorem neighborFinset_fanGraph_some {n : ℕ} (i : Fin n) :
    (fanGraph n).neighborFinset (some i) =
      insert none (((pathGraph n).neighborFinset i).map ⟨some, Option.some_injective _⟩) := by
  ext u
  cases u with
  | none => simp
  | some j => simp

/-- The apex vertex `none` of `SimpleGraph.fanGraph n` has degree `n`. -/
theorem degree_fanGraph_none (n : ℕ) : (fanGraph n).degree none = n := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_fanGraph_none, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]

/-- Each path vertex `some i` of `SimpleGraph.fanGraph n` has degree
`(pathGraph n).degree i + 1`. -/
theorem degree_fanGraph_some {n : ℕ} (i : Fin n) :
    (fanGraph n).degree (some i) = (pathGraph n).degree i + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_fanGraph_some, Finset.card_insert_of_notMem,
    Finset.card_map, card_neighborFinset_eq_degree]
  simp

/-- The fan graph `SimpleGraph.fanGraph n` has exactly `2 * n - 1` edges. -/
theorem card_edgeFinset_fanGraph (n : ℕ) : (fanGraph n).edgeFinset.card = 2 * n - 1 := by
  have hsum : ∑ v : Option (Fin n), (fanGraph n).degree v = 2 * (fanGraph n).edgeFinset.card :=
    (fanGraph n).sum_degrees_eq_twice_card_edges
  have hpath : ∑ i : Fin n, (pathGraph n).degree i = 2 * (pathGraph n).edgeFinset.card :=
    (pathGraph n).sum_degrees_eq_twice_card_edges
  have hcards : (pathGraph n).edgeFinset.card = n - 1 := card_edgeFinset_pathGraph n
  rw [Fintype.sum_option, degree_fanGraph_none] at hsum
  simp_rw [degree_fanGraph_some, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, hpath, hcards] at hsum
  omega

end DegreesAndEdges

/-! ### Bipartiteness, acyclicity, and triangle count -/

section CyclesAndTriangles

/-- `SimpleGraph.fanGraph n` is bipartite if and only if `n ≤ 1`. -/
theorem isBipartite_fanGraph_iff {n : ℕ} : (fanGraph n).IsBipartite ↔ n ≤ 1 := by
  refine ⟨fun ⟨c⟩ ↦ ?_, fun hn ↦ ?_⟩
  · by_contra! hgt
    have h01 : (fanGraph n).Adj (some ⟨0, by omega⟩) (some ⟨1, hgt⟩) := by
      simp only [fanGraph_adj, pathGraph_adj]
      trivial
    have h0 : c none ≠ c (some ⟨0, by omega⟩) := c.valid (by simp)
    have h1 : c none ≠ c (some ⟨1, hgt⟩) := c.valid (by simp)
    have h2 : c (some ⟨0, by omega⟩) ≠ c (some ⟨1, hgt⟩) := c.valid h01
    generalize c none = a at h0 h1
    generalize c (some ⟨0, by omega⟩) = b at h0 h2
    generalize c (some ⟨1, hgt⟩) = d at h1 h2
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
  · refine ⟨Coloring.mk (fun u ↦ match u with | none => 0 | some _ => 1) fun {u v} hadj ↦ ?_⟩
    cases u with
    | none =>
      cases v with
      | none => exact False.elim hadj
      | some _ => simp
    | some i =>
      cases v with
      | none => simp
      | some j =>
        exfalso
        simp only [fanGraph_adj, pathGraph_adj] at hadj
        omega

/-- `SimpleGraph.fanGraph n` is acyclic if and only if `n ≤ 1`. -/
theorem isAcyclic_fanGraph_iff {n : ℕ} : (fanGraph n).IsAcyclic ↔ n ≤ 1 := by
  refine ⟨fun h ↦ isBipartite_fanGraph_iff.mp h.isBipartite, fun hn ↦ ?_⟩
  refine IsAcyclic.of_card_le_two ?_
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_fin]
  exact_mod_cast (by omega : n + 1 ≤ 2)

/-- `SimpleGraph.fanGraph n` is a tree if and only if `n ≤ 1`. -/
theorem isTree_fanGraph_iff {n : ℕ} : (fanGraph n).IsTree ↔ n ≤ 1 :=
  ⟨fun h ↦ isAcyclic_fanGraph_iff.mp h.isAcyclic,
    fun hn ↦ ⟨connected_fanGraph n, isAcyclic_fanGraph_iff.mpr hn⟩⟩

private theorem copyCount_eq_natCard_subgraph {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := by
  classical
  rw [copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem copyCount_top_fin_three_eq_card_cliqueFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.copyCount (⊤ : SimpleGraph (Fin 3)) = (G.cliqueFinset 3).card := by
  rw [copyCount_eq_natCard_subgraph]
  have hcard : (G.cliqueFinset 3).card = Nat.card (G.cliqueFinset 3) :=
    ((Nat.card_eq_fintype_card (α := G.cliqueFinset 3)).trans (Fintype.card_coe _)).symm
  rw [hcard]
  let toClique : {G' : G.Subgraph // Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g G'.coe)} →
      G.cliqueFinset 3 := fun ⟨G', hG'⟩ ↦
    let e := hG'.some
    ⟨Finset.univ.image (fun i ↦ (e i).1), (G.mem_cliqueFinset_iff).mpr
      ⟨fun x hx y hy hxy ↦ by
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        have hij : i ≠ j := fun h ↦ hxy (congrArg (fun k ↦ (e k).1) h)
        exact G'.adj_sub (e.map_rel_iff.mpr hij),
      by
        rw [Finset.card_image_of_injective _ (fun i j h ↦ e.injective (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin]⟩⟩
  let ofClique : G.cliqueFinset 3 →
      {G' : G.Subgraph // Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g G'.coe)} := fun ⟨s, hs⟩ ↦
    have hs' : G.IsNClique 3 s := (G.mem_cliqueFinset_iff).mp hs
    let G' : G.Subgraph :=
      { verts := (s : Set V)
        Adj := fun u v ↦ u ∈ s ∧ v ∈ s ∧ G.Adj u v
        adj_sub := fun h ↦ h.2.2
        edge_vert := fun h ↦ h.1
        symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
    let eqv : Fin 3 ≃ G'.verts :=
      (Fintype.equivFinOfCardEq (by simpa [G'] using hs'.card_eq)).symm
    let iso : (⊤ : SimpleGraph (Fin 3)) ≃g G'.coe :=
      { toEquiv := eqv
        map_rel_iff' := fun {a b} ↦ by
          change (↑(eqv a) ∈ s ∧ ↑(eqv b) ∈ s ∧ G.Adj (eqv a).1 (eqv b).1) ↔ a ≠ b
          refine ⟨fun h hab ↦ ?_, fun hab ↦ ?_⟩
          · have hne : (eqv a).1 ≠ (eqv b).1 := h.2.2.ne
            exact hne (congrArg Subtype.val (congrArg eqv hab))
          · refine ⟨(eqv a).2, (eqv b).2, ?_⟩
            exact hs'.isClique (eqv a).2 (eqv b).2
              (fun heq ↦ hab (eqv.injective (Subtype.ext heq))) }
    ⟨G', ⟨iso⟩⟩
  refine Nat.card_congr ⟨toClique, ofClique, ?_, ?_⟩
  · rintro ⟨G', hG'⟩
    apply Subtype.ext
    dsimp [toClique, ofClique]
    let e := hG'.some
    refine Subgraph.ext ?_ ?_
    · ext x
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2,
        fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
    · ext u v
      change (u ∈ Finset.univ.image (fun i ↦ (e i).1) ∧
          v ∈ Finset.univ.image (fun i ↦ (e i).1) ∧ G.Adj u v) ↔ G'.Adj u v
      constructor
      · rintro ⟨hu, hv, huv⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        obtain ⟨i, rfl⟩ := hu
        obtain ⟨j, rfl⟩ := hv
        have hij : i ≠ j := fun h ↦ huv.ne (congrArg (fun k ↦ (e k).1) h)
        exact e.map_rel_iff.mpr hij
      · intro huv
        have hu : u ∈ G'.verts := G'.edge_vert huv
        have hv : v ∈ G'.verts := G'.edge_vert huv.symm
        refine ⟨?_, ?_, G'.adj_sub huv⟩
        · exact Finset.mem_image.mpr
            ⟨e.symm ⟨u, hu⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩
        · exact Finset.mem_image.mpr
            ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
  · rintro ⟨s, hs⟩
    apply Subtype.ext
    dsimp [toClique, ofClique]
    ext x
    let e := (ofClique ⟨s, hs⟩).2.some
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

private def fanTriangle (n : ℕ) (k : Fin (n - 1)) : Finset (Option (Fin n)) :=
  {none, some ⟨k.1, by omega⟩, some ⟨k.1 + 1, by omega⟩}

private def fanTriangleEmb (n : ℕ) : Fin (n - 1) ↪ Finset (Option (Fin n)) where
  toFun := fanTriangle n
  inj' k₁ k₂ h := by
    have hmem1 : some ⟨k₁.1, by omega⟩ ∈ fanTriangle n k₁ := by simp [fanTriangle]
    have hmem2 : some ⟨k₁.1 + 1, by omega⟩ ∈ fanTriangle n k₁ := by simp [fanTriangle]
    rw [h] at hmem1 hmem2
    simp only [fanTriangle, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
      Fin.ext_iff, reduceCtorEq, false_or] at hmem1 hmem2
    exact Fin.ext (by omega)

private lemma fanTriangle_eq_triple {n : ℕ} {i j : Fin n} (hij : (pathGraph n).Adj i j) :
    ∃ k : Fin (n - 1), fanTriangle n k = {none, some i, some j} := by
  rw [pathGraph_adj] at hij
  rcases hij with h | h
  · refine ⟨⟨i.1, by omega⟩, ?_⟩
    ext x
    cases x with
    | none => simp [fanTriangle]
    | some m => simp [fanTriangle, Fin.ext_iff]; omega
  · refine ⟨⟨j.1, by omega⟩, ?_⟩
    ext x
    cases x with
    | none => simp [fanTriangle]
    | some m => simp [fanTriangle, Fin.ext_iff]; omega

private theorem cliqueFinset_three_fanGraph (n : ℕ) :
    (fanGraph n).cliqueFinset 3 = Finset.univ.map (fanTriangleEmb n) := by
  ext s
  simp only [mem_cliqueFinset_iff, is3Clique_iff, Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ a b c, _) ↔ ∃ k, fanTriangle n k = s
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, rfl⟩
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hab
      | some i =>
        cases c with
        | none => exact False.elim hac
        | some j => exact fanTriangle_eq_triple (by simpa using hbc)
    | some i =>
      cases b with
      | none =>
        cases c with
        | none => exact False.elim hbc
        | some j =>
          obtain ⟨k, hk⟩ := fanTriangle_eq_triple (by simpa using hac)
          refine ⟨k, hk.trans ?_⟩
          ext x; simp [or_left_comm]
      | some j =>
        cases c with
        | none =>
          obtain ⟨k, hk⟩ := fanTriangle_eq_triple (by simpa using hab)
          refine ⟨k, hk.trans ?_⟩
          ext x; simp [or_comm, or_left_comm]
        | some k =>
          exfalso
          have htri : (pathGraph n).IsNClique 3 {i, j, k} :=
            is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
          exact (isAcyclic_pathGraph n).cliqueFree_three {i, j, k} htri
  · rintro ⟨k, rfl⟩
    refine ⟨none, some ⟨k.1, by omega⟩, some ⟨k.1 + 1, by omega⟩, trivial, trivial, ?_, rfl⟩
    simp only [fanGraph_adj, pathGraph_adj]
    left
    trivial

/-- The fan graph `SimpleGraph.fanGraph n` contains exactly `n - 1` unlabelled triangles
(`K₃` copies). -/
theorem copyCount_top_fin_three_fanGraph (n : ℕ) :
    (fanGraph n).copyCount (⊤ : SimpleGraph (Fin 3)) = n - 1 := by
  rw [copyCount_top_fin_three_eq_card_cliqueFinset, cliqueFinset_three_fanGraph, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]

end CyclesAndTriangles

/-! ### Fan graph recognition predicate -/

section IsFan

/-- Predicate asserting that `G` is isomorphic to `SimpleGraph.fanGraph n` with `1 ≤ n`. -/
def IsFan {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g fanGraph n)

/-- Characterization of `SimpleGraph.IsFan`. -/
theorem isFan_iff {V : Type*} {G : SimpleGraph V} :
    G.IsFan ↔ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g fanGraph n) :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsFan`. -/
theorem isFan_def {V : Type*} (G : SimpleGraph V) :
    G.IsFan = ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g fanGraph n) :=
  propext isFan_iff

/-- Every `SimpleGraph.fanGraph n` with `1 ≤ n` satisfies `SimpleGraph.IsFan`. -/
theorem isFan_fanGraph {n : ℕ} (hn : 1 ≤ n) : (fanGraph n).IsFan := ⟨n, hn, ⟨Iso.refl⟩⟩

/-- `SimpleGraph.IsFan` is invariant under graph isomorphism. -/
theorem IsFan.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsFan) (e : G ≃g H) : H.IsFan :=
  let ⟨n, hn, ⟨f⟩⟩ := hG; ⟨n, hn, ⟨e.symm.trans f⟩⟩

/-- Every fan graph is connected. -/
theorem IsFan.connected {V : Type*} {G : SimpleGraph V} (hG : G.IsFan) : G.Connected :=
  let ⟨n, _, ⟨f⟩⟩ := hG; f.connected_iff.mpr (connected_fanGraph n)

/-- Every fan graph has a finite vertex type. -/
theorem IsFan.finite {V : Type*} {G : SimpleGraph V} (hG : G.IsFan) : Finite V :=
  let ⟨n, _, ⟨f⟩⟩ := hG; Finite.of_equiv (Option (Fin n)) f.symm.toEquiv

/-- Every fan graph has a nontrivial vertex type. -/
theorem IsFan.nontrivial {V : Type*} {G : SimpleGraph V} (hG : G.IsFan) : Nontrivial V := by
  obtain ⟨n, hn, ⟨f⟩⟩ := hG
  exact ⟨f.symm none, f.symm (some ⟨0, hn⟩),
    fun h ↦ Option.some_ne_none _ (f.symm.injective h).symm⟩

/-- Every fan graph has radius `1`. -/
theorem IsFan.radius_eq_one {V : Type*} {G : SimpleGraph V} (hG : G.IsFan) : G.radius = 1 :=
  let ⟨_, hn, ⟨f⟩⟩ := hG; f.radius_eq.symm.trans (radius_fanGraph hn)

/-- Every fan graph has `ℕ`-valued radius `1`. -/
theorem IsFan.toNat_radius_eq_one {V : Type*} {G : SimpleGraph V} (hG : G.IsFan) :
    G.radius.toNat = 1 := by
  rw [hG.radius_eq_one, ENat.toNat_one]

/-- Every fan graph admits a universal vertex. -/
theorem IsFan.exists_isUniversal {V : Type*} {G : SimpleGraph V} (hG : G.IsFan) :
    ∃ v : V, G.IsUniversal v := by
  obtain ⟨n, _, ⟨f⟩⟩ := hG
  refine ⟨f.symm none, fun w hw ↦ ?_⟩
  have hne : none ≠ f w := fun h ↦ hw (f.symm_apply_eq.mpr h)
  simpa using (f.symm.map_rel_iff).mpr (isUniversal_fanGraph_none n hne)

end IsFan

/-! ### Concrete examples and boundary cases -/

section Examples

/-- `SimpleGraph.fanGraph 6` is a fan graph. -/
theorem isFan_fanGraph_six : (fanGraph 6).IsFan := isFan_fanGraph (by decide)

/-- `SimpleGraph.fanGraph 6` has `11` edges. -/
theorem card_edgeFinset_fanGraph_six : (fanGraph 6).edgeFinset.card = 11 := by
  rw [card_edgeFinset_fanGraph]

/-- `SimpleGraph.fanGraph 6` contains `5` triangles. -/
theorem copyCount_top_fin_three_fanGraph_six :
    (fanGraph 6).copyCount (⊤ : SimpleGraph (Fin 3)) = 5 := by
  rw [copyCount_top_fin_three_fanGraph]

/-- `SimpleGraph.fanGraph 1` is acyclic. -/
theorem isAcyclic_fanGraph_one : (fanGraph 1).IsAcyclic :=
  isAcyclic_fanGraph_iff.mpr (by decide)

/-- `SimpleGraph.fanGraph 2` is not acyclic. -/
theorem not_isAcyclic_fanGraph_two : ¬ (fanGraph 2).IsAcyclic := by
  rw [isAcyclic_fanGraph_iff]
  decide

/-- `SimpleGraph.fanGraph 2` is not bipartite. -/
theorem not_isBipartite_fanGraph_two : ¬ (fanGraph 2).IsBipartite := by
  rw [isBipartite_fanGraph_iff]
  decide

/-- `SimpleGraph.fanGraph 3` is distinct from `SimpleGraph.wheelGraph 3`. -/
theorem fanGraph_three_ne_wheelGraph_three : fanGraph 3 ≠ wheelGraph 3 := by
  intro h
  have hadj : (wheelGraph 3).Adj (some 0) (some 2) := by
    simp only [wheelGraph_adj, cycleGraph_adj]
    left
    decide
  simp only [← h, fanGraph_adj, pathGraph_adj] at hadj
  revert hadj
  decide

/-- `SimpleGraph.fanGraph 0` does not satisfy `SimpleGraph.IsFan`. -/
theorem not_isFan_fanGraph_zero : ¬ (fanGraph 0).IsFan := by
  intro h
  have ⟨u, v, huv⟩ := h.nontrivial
  exact huv (Subsingleton.elim u v)

/-- The 4-cycle `SimpleGraph.cycleGraph 4` is not a fan graph. -/
theorem not_isFan_cycleGraph_four : ¬ (cycleGraph 4).IsFan := by
  intro h
  have h1 : (cycleGraph 4).radius = 1 := h.radius_eq_one
  rw [radius_cycleGraph (by decide)] at h1
  norm_num at h1

end Examples

end SimpleGraph
