module

public import PaperLib.Combinatorics.GraphMinor.TreeLayout
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Treewidth Upper Bounds and Exact Witnesses for Tree Vertex Congestion

Building on `PaperLib.Combinatorics.GraphMinor.TreeLayout` and
`PaperLib.Combinatorics.GraphMinor.Treewidth`, this module proves the Bienstock and Markov–Shi
treewidth upper bound on routed-edge tree vertex congestion and computes exact congestion values on
canonical finite simple graphs under standard Lean axioms:

1. **Bienstock and Markov–Shi treewidth upper bound (`thm:gm_vc_treewidth_bound`)**:
   - `SimpleGraph.HasTreewidthLe.hasTreeVertexCongestionLe_of_ncard_neighborSet_le`: expanding each
     node of a width-`k` tree decomposition into a bounded-degree path spine with dedicated vertex
     slots produces a subcubic tree layout of congestion at most `d * (k + 1)` whenever every
     vertex neighborhood has cardinality at most `d`.
   - `SimpleGraph.hasTreeVertexCongestionLe_maxDegree_mul_treewidth_add_one`,
     `SimpleGraph.treeVertexCongestion_le_maxDegree_mul_treewidth_add_one`, and
     `SimpleGraph.treeVertexCongestion_le_three_halves_maxDegree_mul_treewidth_add_one`:
     every finite simple graph `G` satisfies
     `G.treeVertexCongestion ≤ G.maxDegree * (G.treewidth + 1)` and, over any linearly ordered
     semifield `K`, `(G.treeVertexCongestion : K) ≤ (3 / 2 : K) * G.maxDegree * (G.treewidth + 1)`.
2. **Concrete witnesses and exact values (`prop:gm_vc_witnesses`)**:
   - `SimpleGraph.treeVertexCongestion_bot`, `SimpleGraph.treeVertexCongestion_eq_zero_iff`, and
     `SimpleGraph.IsSubcubicTree.treeVertexCongestion_eq_maxDegree`: zero-congestion
     characterization and equality `T.treeVertexCongestion = T.maxDegree` on finite subcubic trees.
   - `SimpleGraph.treeVertexCongestion_completeGraph_fin_two` (`= 1`),
     `SimpleGraph.treeVertexCongestion_pathGraph_three` (`= 2`),
     `SimpleGraph.treeVertexCongestion_completeGraph_fin_three` (`= 3`),
     `SimpleGraph.treeVertexCongestion_completeGraph_fin_four` (`= 5`), and
     `SimpleGraph.exists_nontrivial_hasTreeVertexCongestionLe_and_not`, witnessing strict
     separation `G.maxDegree < G.treeVertexCongestion < G.maxDegree * (G.treewidth + 1)`.

## Main declarations

* `SimpleGraph.HasTreewidthLe.hasTreeVertexCongestionLe_of_ncard_neighborSet_le`,
  `SimpleGraph.hasTreeVertexCongestionLe_maxDegree_mul_treewidth_add_one`,
  `SimpleGraph.treeVertexCongestion_le_maxDegree_mul_treewidth_add_one`,
  `SimpleGraph.treeVertexCongestion_le_three_halves_maxDegree_mul_treewidth_add_one`.
* `SimpleGraph.treeVertexCongestion_bot`, `SimpleGraph.treeVertexCongestion_eq_zero_iff`,
  `SimpleGraph.IsSubcubicTree.treeVertexCongestion_eq_maxDegree`,
  `SimpleGraph.treeVertexCongestion_completeGraph_fin_two`,
  `SimpleGraph.treeVertexCongestion_pathGraph_three`,
  `SimpleGraph.treeVertexCongestion_completeGraph_fin_three`,
  `SimpleGraph.treeVertexCongestion_completeGraph_fin_four`,
  `SimpleGraph.exists_nontrivial_hasTreeVertexCongestionLe_and_not`.
-/

public section

namespace SimpleGraph

/-! ### 1. The Bienstock and Markov–Shi Treewidth Bound -/

section TreewidthBound

variable {V : Type*}

/-- Any graph of bounded treewidth (witnessed by finite bags over `Fin m₀`) has a finite vertex
type. -/
theorem HasTreewidthLe.finite_verts {G : SimpleGraph V} {k : ℕ} (h : G.HasTreewidthLe k) :
    Finite V := by
  obtain ⟨m₀, T₀, X₀, hW⟩ := hasTreewidthLe_iff.mp h
  obtain ⟨hTD, hbags⟩ := isTreeDecompositionOfWidthLe_iff.mp hW
  have hV_fin : (Set.univ : Set V).Finite := by
    rw [← hTD.iUnion_eq_univ]
    exact Set.finite_iUnion fun i ↦ (hbags i).1
  exact Set.finite_univ_iff.mp hV_fin

private lemma ncard_biUnion_le_mul {α β : Type*} {A : Set α} (hA : A.Finite) {B : α → Set β}
    {d : ℕ} (hB : ∀ x ∈ A, (B x).Finite ∧ (B x).ncard ≤ d) :
    (⋃ x ∈ A, B x).Finite ∧ (⋃ x ∈ A, B x).ncard ≤ A.ncard * d := by
  classical
  refine ⟨hA.biUnion fun x hx ↦ (hB x hx).1, ?_⟩
  let S : Finset α := hA.toFinset
  have hS_card : S.card = A.ncard := (Set.ncard_eq_toFinset_card A hA).symm
  have heq : (⋃ x ∈ A, B x) = ⋃ x ∈ S, B x := by ext y; simp [S]
  rw [heq, ← hS_card]
  have hB' : ∀ x ∈ S, (B x).Finite ∧ (B x).ncard ≤ d := fun x hx ↦ hB x (hA.mem_toFinset.mp hx)
  revert hB'
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a S' ha ih =>
    intro hB'
    have h1 : ∀ x ∈ S', (B x).Finite ∧ (B x).ncard ≤ d :=
      fun x hx ↦ hB' x (Finset.mem_insert_of_mem hx)
    have ha_mem : a ∈ insert a S' := Finset.mem_insert_self a S'
    have hunion : (⋃ x ∈ insert a S', B x) = B a ∪ ⋃ x ∈ S', B x := by ext y; simp
    rw [hunion, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    calc (B a ∪ ⋃ x ∈ S', B x).ncard
        ≤ (B a).ncard + (⋃ x ∈ S', B x).ncard := Set.ncard_union_le (B a) (⋃ x ∈ S', B x)
      _ ≤ d + S'.card * d := Nat.add_le_add (hB' a ha_mem).2 (ih h1)
      _ = S'.card * d + d := Nat.add_comm _ _

private lemma ncard_neighborSet_pathGraph_le_two (n : ℕ) (i : Fin (n + 1)) :
    ((pathGraph (n + 1)).neighborSet i).ncard ≤ 2 := by
  let a : Fin (n + 1) := ⟨min n (i.val + 1), by omega⟩
  let b : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have hsub : (pathGraph (n + 1)).neighborSet i ⊆ {a, b} := fun j hj ↦ by
    rw [mem_neighborSet, pathGraph_adj] at hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hj with h1 | h2
    · left; ext; simp [a]; omega
    · right; ext; simp [b]; omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_insert_le a {b}).trans (by simp))

private lemma incidenceSet_eq_image_neighborSet (G : SimpleGraph V) (v : V) :
    G.incidenceSet v = (fun w ↦ s(v, w)) '' G.neighborSet v := by
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [G.mk'_mem_incidenceSet_iff, Set.mem_image, mem_neighborSet, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hadj, rfl | rfl⟩
    · exact ⟨b, hadj, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, hadj.symm, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨w, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, .inl rfl⟩
    · exact ⟨hadj.symm, .inr rfl⟩

private lemma sym2_mk_left_injective (v : V) : Function.Injective (fun w : V ↦ s(v, w)) := by
  intro w₁ w₂ heq
  rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨rfl, rfl⟩
  · exact h
  · rfl

private def spineGraph {m₀ : ℕ} (T₀ : SimpleGraph (Fin m₀)) (L : ℕ) :
    SimpleGraph (Fin m₀ × Fin L) where
  Adj x y :=
    (x.1 = y.1 ∧ (pathGraph L).Adj x.2 y.2) ∨
      ∃ (hx : x.2.val < m₀) (hy : y.2.val < m₀),
        y.1 = ⟨x.2.val, hx⟩ ∧ x.1 = ⟨y.2.val, hy⟩ ∧ T₀.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨hx, hy, h1, h2, hadj⟩
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr ⟨hy, hx, h2, h1, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨-, h2⟩ | ⟨-, -, -, -, hadj⟩
    · exact h2.ne rfl
    · exact hadj.ne rfl⟩

private lemma spineGraph_reachable_same {m₀ L : ℕ} (T₀ : SimpleGraph (Fin m₀)) (i : Fin m₀)
    (s s' : Fin L) : (spineGraph T₀ L).Reachable (i, s) (i, s') := by
  let φ : pathGraph L →g spineGraph T₀ L :=
    { toFun := fun t ↦ (i, t), map_rel' := fun h ↦ .inl ⟨rfl, h⟩ }
  obtain ⟨p⟩ := preconnected_pathGraph L s s'
  exact ⟨p.map φ⟩

private lemma spineGraph_connected {m₀ nV : ℕ} {T₀ : SimpleGraph (Fin m₀)} (hT₀ : T₀.IsTree) :
    (spineGraph T₀ (m₀ + nV + 1)).Connected := by
  let L := m₀ + nV + 1
  obtain ⟨i₀⟩ := hT₀.connected.nonempty
  have hstep : ∀ {i j : Fin m₀}, T₀.Adj i j →
      (spineGraph T₀ L).Reachable (i, ⟨0, by omega⟩) (j, ⟨0, by omega⟩) := by
    intro i j hadj
    let si : Fin L := ⟨j.val, by omega⟩
    let sj : Fin L := ⟨i.val, by omega⟩
    have hbridge : (spineGraph T₀ L).Adj (i, si) (j, sj) :=
      .inr ⟨j.isLt, i.isLt, rfl, rfl, hadj⟩
    exact (spineGraph_reachable_same T₀ i ⟨0, by omega⟩ si).trans
      (hbridge.reachable.trans (spineGraph_reachable_same T₀ j sj ⟨0, by omega⟩))
  have hwalk : ∀ {i j : Fin m₀}, T₀.Walk i j →
      (spineGraph T₀ L).Reachable (i, ⟨0, by omega⟩) (j, ⟨0, by omega⟩) := by
    intro i j p
    induction p with
    | nil => exact Reachable.rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨(i₀, ⟨0, by omega⟩)⟩⟩
  obtain ⟨p⟩ := hT₀.connected x.1 y.1
  exact (spineGraph_reachable_same T₀ x.1 x.2 ⟨0, by omega⟩).trans
    ((hwalk p).trans (spineGraph_reachable_same T₀ y.1 ⟨0, by omega⟩ y.2))

private lemma spineGraph_isSubcubicTree {m₀ nV : ℕ} {T₀ : SimpleGraph (Fin m₀)}
    (hT₀ : T₀.IsTree) : (spineGraph T₀ (m₀ + nV + 1)).IsSubcubicTree := by
  classical
  let L := m₀ + nV + 1
  let T₁ := spineGraph T₀ L
  have hm₀_pos : 1 ≤ m₀ := by
    obtain ⟨i₀⟩ := hT₀.connected.nonempty
    exact i₀.pos
  have hdeg_eq : ∀ (i : Fin m₀) (s : Fin L),
      T₁.degree (i, s) = (pathGraph L).degree s +
        if hs : s.val < m₀ then (if T₀.Adj i ⟨s.val, hs⟩ then 1 else 0) else 0 := by
    intro i s
    rw [← ncard_neighborSet, ← ncard_neighborSet]
    let H : Set (Fin m₀ × Fin L) := (fun t : Fin L ↦ (i, t)) '' (pathGraph L).neighborSet s
    have hH_card : H.ncard = ((pathGraph L).neighborSet s).ncard :=
      Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    by_cases hs : s.val < m₀
    · by_cases hadj : T₀.Adj i ⟨s.val, hs⟩
      · let b : Fin m₀ × Fin L := (⟨s.val, hs⟩, ⟨i.val, by omega⟩)
        have hN_eq : T₁.neighborSet (i, s) = insert b H := by
          ext y
          simp only [T₁, mem_neighborSet, spineGraph, Set.mem_insert_iff, H, Set.mem_image]
          constructor
          · rintro (⟨hy1, hy2⟩ | ⟨_, _, hy_fst, hi_eq, -⟩)
            · exact .inr ⟨y.2, hy2, Prod.ext hy1 rfl⟩
            · left
              ext
              · exact congrArg Fin.val hy_fst
              · exact (congrArg Fin.val hi_eq).symm
          · rintro (rfl | ⟨t, ht, rfl⟩)
            · exact .inr ⟨hs, i.isLt, rfl, rfl, hadj⟩
            · exact .inl ⟨rfl, ht⟩
        have hb_not : b ∉ H := by
          rintro ⟨t, -, hbt⟩
          exact hadj.ne (Prod.mk.inj hbt).1
        rw [hN_eq, Set.ncard_insert_of_notMem hb_not (Set.toFinite _), hH_card]
        simp [hs, hadj]
      · have hN_eq : T₁.neighborSet (i, s) = H := by
          ext y
          simp only [T₁, mem_neighborSet, spineGraph, H, Set.mem_image]
          constructor
          · rintro (⟨hy1, hy2⟩ | ⟨_, -, hy_fst, -, hadj'⟩)
            · exact ⟨y.2, hy2, Prod.ext hy1 rfl⟩
            · rw [hy_fst] at hadj'; exact (hadj hadj').elim
          · rintro ⟨t, ht, rfl⟩
            exact .inl ⟨rfl, ht⟩
        rw [hN_eq, hH_card]
        simp [hs, hadj]
    · have hN_eq : T₁.neighborSet (i, s) = H := by
        ext y
        simp only [T₁, mem_neighborSet, spineGraph, H, Set.mem_image]
        constructor
        · rintro (⟨hy1, hy2⟩ | ⟨hx', -⟩)
          · exact ⟨y.2, hy2, Prod.ext hy1 rfl⟩
          · exact (hs hx').elim
        · rintro ⟨t, ht, rfl⟩
          exact .inl ⟨rfl, ht⟩
      rw [hN_eq, hH_card]
      simp [hs]
  have hdeg_le3 : ∀ z : Fin m₀ × Fin L, (T₁.neighborSet z).ncard ≤ 3 := by
    intro ⟨i, s⟩
    rw [ncard_neighborSet, hdeg_eq i s, ← ncard_neighborSet]
    have hp : ((pathGraph L).neighborSet s).ncard ≤ 2 :=
      ncard_neighborSet_pathGraph_le_two (m₀ + nV) s
    split_ifs <;> omega
  have hT₁_tree : T₁.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨spineGraph_connected hT₀, ?_⟩
    have hsum_path : ∑ s : Fin L, (pathGraph L).degree s = 2 * (m₀ + nV) := by
      rw [(pathGraph L).sum_degrees_eq_twice_card_edges]
      have hcard_p : (pathGraph L).edgeFinset.card + 1 = L := by
        simpa [L] using (isTree_pathGraph_add_one (m₀ + nV)).card_edgeFinset
      omega
    have hsum_bridge : ∀ i : Fin m₀,
        (∑ s : Fin L, if hs : s.val < m₀ then (if T₀.Adj i ⟨s.val, hs⟩ then 1 else 0) else 0) =
          T₀.degree i := by
      intro i
      let emb : Fin m₀ ↪ Fin L :=
        ⟨fun j ↦ ⟨j.val, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub : (Finset.univ.filter fun s : Fin L ↦
          ∃ hs : s.val < m₀, T₀.Adj i ⟨s.val, hs⟩) = (T₀.neighborFinset i).map emb := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          mem_neighborFinset, emb]
        exact ⟨fun ⟨hs, hadj⟩ ↦ ⟨⟨s.val, hs⟩, hadj, Fin.ext rfl⟩,
          fun ⟨j, hadj, heq⟩ ↦ heq ▸ ⟨j.isLt, hadj⟩⟩
      calc (∑ s : Fin L,
              if hs : s.val < m₀ then (if T₀.Adj i ⟨s.val, hs⟩ then 1 else 0) else 0)
          = ∑ s : Fin L, if (∃ hs : s.val < m₀, T₀.Adj i ⟨s.val, hs⟩) then 1 else 0 :=
              Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s.val < m₀ <;> simp [hs]
        _ = (Finset.univ.filter fun s : Fin L ↦
              ∃ hs : s.val < m₀, T₀.Adj i ⟨s.val, hs⟩).card := by simp [Finset.sum_boole]
        _ = ((T₀.neighborFinset i).map emb).card := by rw [hsub]
        _ = T₀.degree i := by rw [Finset.card_map, card_neighborFinset_eq_degree]
    have hsum_T₀ : ∑ i : Fin m₀, T₀.degree i = 2 * (m₀ - 1) := by
      rw [T₀.sum_degrees_eq_twice_card_edges]
      have hcard_T₀ : T₀.edgeFinset.card + 1 = m₀ := by simpa using hT₀.card_edgeFinset
      omega
    have hm₀L_pos : 1 ≤ m₀ * L := Nat.mul_pos hm₀_pos (by dsimp only [L]; omega)
    have hsum_T₁ : ∑ z : Fin m₀ × Fin L, T₁.degree z = 2 * (m₀ * L - 1) := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i : Fin m₀,
          ∑ s : Fin L, T₁.degree (i, s) = 2 * (m₀ + nV) + T₀.degree i := fun i ↦ by
        simp_rw [hdeg_eq i, Finset.sum_add_distrib, hsum_path, hsum_bridge i]
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hsum_T₀]
      have hmul : m₀ * (2 * (m₀ + nV)) + 2 * m₀ = 2 * (m₀ * L) := by dsimp only [L]; ring
      omega
    have htwice := T₁.sum_degrees_eq_twice_card_edges
    have hnat_e : Nat.card T₁.edgeSet = T₁.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, card_edgeSet]
    have hnat_v : Nat.card (Fin m₀ × Fin L) = m₀ * L := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  exact isSubcubicTree_iff.mpr ⟨inferInstance, hT₁_tree, hdeg_le3⟩

private lemma spineGraph_preconnected_fiber {m₀ nV : ℕ} {G : SimpleGraph V}
    {T₀ : SimpleGraph (Fin m₀)} {X₀ : Fin m₀ → Set V} (hTD : G.IsTreeDecomposition T₀ X₀)
    (v : V) :
    ((spineGraph T₀ (m₀ + nV + 1)).induce
      {z : Fin m₀ × Fin (m₀ + nV + 1) | v ∈ X₀ z.1}).Preconnected := by
  let L := m₀ + nV + 1
  let F₁ : Set (Fin m₀ × Fin L) := {z | v ∈ X₀ z.1}
  let F₀ : Set (Fin m₀) := {i | v ∈ X₀ i}
  have hsame : ∀ (i : Fin m₀) (hi : v ∈ X₀ i) (s s' : Fin L),
      ((spineGraph T₀ L).induce F₁).Reachable ⟨(i, s), hi⟩ ⟨(i, s'), hi⟩ := by
    intro i hi s s'
    let ψ : pathGraph L →g (spineGraph T₀ L).induce F₁ :=
      { toFun := fun t ↦ ⟨(i, t), hi⟩, map_rel' := fun h ↦ .inl ⟨rfl, h⟩ }
    obtain ⟨p⟩ := preconnected_pathGraph L s s'
    exact ⟨p.map ψ⟩
  have hstep : ∀ {a b : F₀}, (T₀.induce F₀).Adj a b →
      ((spineGraph T₀ L).induce F₁).Reachable
        ⟨(a.1, ⟨0, by omega⟩), a.2⟩ ⟨(b.1, ⟨0, by omega⟩), b.2⟩ := by
    intro a b hadj
    let sa : Fin L := ⟨b.1.val, by omega⟩
    let sb : Fin L := ⟨a.1.val, by omega⟩
    have hbridge : ((spineGraph T₀ L).induce F₁).Adj ⟨(a.1, sa), a.2⟩ ⟨(b.1, sb), b.2⟩ :=
      .inr ⟨b.1.isLt, a.1.isLt, rfl, rfl, hadj⟩
    exact (hsame a.1 a.2 ⟨0, by omega⟩ sa).trans
      (hbridge.reachable.trans (hsame b.1 b.2 sb ⟨0, by omega⟩))
  have hwalk : ∀ {a b : F₀}, (T₀.induce F₀).Walk a b →
      ((spineGraph T₀ L).induce F₁).Reachable
        ⟨(a.1, ⟨0, by omega⟩), a.2⟩ ⟨(b.1, ⟨0, by omega⟩), b.2⟩ := by
    intro a b p
    induction p with
    | nil => exact Reachable.rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  intro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨p⟩ := hTD.preconnected_fiber v ⟨x.1, hx⟩ ⟨y.1, hy⟩
  exact (hsame x.1 hx x.2 ⟨0, by omega⟩).trans
    ((hwalk p).trans (hsame y.1 hy ⟨0, by omega⟩ y.2))

/-- Bounded-degree treewidth layout bound: if `G` has treewidth at most `k` and every vertex of
`G` has neighborhood cardinality at most `d` (which is automatically finite since `G.HasTreewidthLe`
implies `Finite V`), then `G` has tree vertex congestion at most `d * (k + 1)`. -/
theorem HasTreewidthLe.hasTreeVertexCongestionLe_of_ncard_neighborSet_le {G : SimpleGraph V}
    {k d : ℕ} (h : G.HasTreewidthLe k) (hd : ∀ v : V, (G.neighborSet v).ncard ≤ d) :
    G.HasTreeVertexCongestionLe (d * (k + 1)) := by
  classical
  have : Finite V := h.finite_verts
  obtain ⟨m₀, T₀, X₀, hW₀⟩ := hasTreewidthLe_iff.mp h
  obtain ⟨hTD, hW⟩ := isTreeDecompositionOfWidthLe_iff.mp hW₀
  let _ : Fintype V := Fintype.ofFinite V
  let nV : ℕ := Fintype.card V
  let β : V ≃ Fin nV := Fintype.equivFin V
  let α : V → Fin m₀ := fun v ↦ (hTD.exists_mem_of_vertex v).choose
  have hα : ∀ v : V, v ∈ X₀ (α v) := fun v ↦ (hTD.exists_mem_of_vertex v).choose_spec
  let L : ℕ := m₀ + nV + 1
  let T₁ : SimpleGraph (Fin m₀ × Fin L) := spineGraph T₀ L
  have hT₁_sub : T₁.IsSubcubicTree := spineGraph_isSubcubicTree hTD.isTree
  let η : V → Fin m₀ × Fin L := fun v ↦ (α v, ⟨m₀ + (β v).val, by omega⟩)
  have hη_inj : Function.Injective η := by
    intro u w heq
    have hval : m₀ + (β u).val = m₀ + (β w).val := congrArg (fun p ↦ p.2.val) heq
    exact β.injective (Fin.ext (by omega))
  have hL : G.IsTreeLayout T₁ η := isTreeLayout_iff.mpr ⟨hT₁_sub, hη_inj⟩
  refine HasTreeVertexCongestionLe.of_finite (isTreeLayoutOfCongestionLe_iff.mpr ⟨hL, fun z ↦ ?_⟩)
  have hsub : G.routedEdgesAt hL.isTree η z ⊆ ⋃ x ∈ X₀ z.1, G.incidenceSet x := by
    intro ed hed
    obtain ⟨u, w, hadj, rfl, hz⟩ := mem_routedEdgesAt_iff.mp hed
    obtain ⟨i_e, hu_ie, hw_ie⟩ := hTD.exists_bag_of_adj hadj
    let t_e : Fin m₀ × Fin L := (i_e, ⟨0, by omega⟩)
    rcases mem_treePathSupport_triangle hL.isTree t_e hz with hz_u | hz_w
    · have hu_z : u ∈ X₀ z.1 :=
        (hL.isTree.preconnected_induce_iff_forall_isPath_subset.mp
          (spineGraph_preconnected_fiber hTD u))
          (hα u) hu_ie (hL.isTree.uniquePath_isPath (η u) t_e) (mem_treePathSupport_iff.mp hz_u)
      exact Set.mem_biUnion hu_z (G.mk'_mem_incidenceSet_left_iff.mpr hadj)
    · have hw_z : w ∈ X₀ z.1 :=
        (hL.isTree.preconnected_induce_iff_forall_isPath_subset.mp
          (spineGraph_preconnected_fiber hTD w))
          hw_ie (hα w) (hL.isTree.uniquePath_isPath t_e (η w)) (mem_treePathSupport_iff.mp hz_w)
      exact Set.mem_biUnion hw_z (G.mk'_mem_incidenceSet_right_iff.mpr hadj)
  have hinc : ∀ x ∈ X₀ z.1, (G.incidenceSet x).Finite ∧ (G.incidenceSet x).ncard ≤ d := by
    intro x _
    rw [G.incidenceSet_eq_image_neighborSet x]
    exact ⟨Set.toFinite _,
      (Set.ncard_image_of_injective _ (sym2_mk_left_injective x)).trans_le (hd x)⟩
  obtain ⟨hfin_u, hcard_u⟩ := ncard_biUnion_le_mul (hW z.1).1 hinc
  calc (G.routedEdgesAt hL.isTree η z).ncard
      ≤ (⋃ x ∈ X₀ z.1, G.incidenceSet x).ncard := Set.ncard_le_ncard hsub hfin_u
    _ ≤ (X₀ z.1).ncard * d := hcard_u
    _ ≤ (k + 1) * d := Nat.mul_le_mul_right d (hW z.1).2
    _ = d * (k + 1) := Nat.mul_comm _ _

/-- Every finite simple graph `G` satisfies
`G.HasTreeVertexCongestionLe (G.maxDegree * (G.treewidth + 1))`. -/
theorem hasTreeVertexCongestionLe_maxDegree_mul_treewidth_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.HasTreeVertexCongestionLe (G.maxDegree * (G.treewidth + 1)) :=
  G.hasTreewidthLe_treewidth.hasTreeVertexCongestionLe_of_ncard_neighborSet_le fun v ↦ by
    rw [ncard_neighborSet]; exact G.degree_le_maxDegree v

/-- Bienstock and Markov–Shi treewidth upper bound on tree vertex congestion: for every finite
simple graph `G`, `G.treeVertexCongestion ≤ G.maxDegree * (G.treewidth + 1)`. -/
theorem treeVertexCongestion_le_maxDegree_mul_treewidth_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.treeVertexCongestion ≤ G.maxDegree * (G.treewidth + 1) :=
  treeVertexCongestion_le_iff.mpr G.hasTreeVertexCongestionLe_maxDegree_mul_treewidth_add_one

/-- Over any linearly ordered semifield `K` (including `ℚ` and `ℝ`), every finite simple graph `G`
satisfies `(G.treeVertexCongestion : K) ≤ (3 / 2 : K) * G.maxDegree * (G.treewidth + 1)`. -/
theorem treeVertexCongestion_le_three_halves_maxDegree_mul_treewidth_add_one {K : Type*}
    [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.treeVertexCongestion : K) ≤
      (3 / 2 : K) * (G.maxDegree : K) * ((G.treewidth : K) + 1) := by
  have hnat : (G.treeVertexCongestion : K) ≤ (G.maxDegree : K) * ((G.treewidth : K) + 1) := by
    exact_mod_cast G.treeVertexCongestion_le_maxDegree_mul_treewidth_add_one
  have h2le3 : (2 : K) ≤ 3 := by
    rw [← two_add_one_eq_three]
    exact le_add_of_nonneg_right zero_le_one
  have hone : (1 : K) ≤ 3 / 2 := (one_le_div zero_lt_two).mpr h2le3
  have hnonneg : (0 : K) ≤ (G.maxDegree : K) * ((G.treewidth : K) + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  calc (G.treeVertexCongestion : K)
      ≤ 1 * ((G.maxDegree : K) * ((G.treewidth : K) + 1)) := by simpa using hnat
    _ ≤ (3 / 2 : K) * ((G.maxDegree : K) * ((G.treewidth : K) + 1)) :=
        mul_le_mul_of_nonneg_right hone hnonneg
    _ = (3 / 2 : K) * (G.maxDegree : K) * ((G.treewidth : K) + 1) := (mul_assoc _ _ _).symm

end TreewidthBound

/-! ### 2. Concrete Witnesses and Exact Values -/

section ConcreteWitnesses

variable {V : Type*}

private lemma exists_max_nat_on_nonempty_list {α : Type*} (f : α → ℕ) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun y hy ↦ by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := exists_max_nat_on_nonempty_list f (List.cons_ne_nil b rest)
    by_cases hle : f m ≤ f a
    · exact ⟨a, List.mem_cons_self, fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact (hm_max y hy').trans hle⟩
    · exact ⟨m, List.mem_cons_of_mem a hm_mem, fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hm_max y hy'⟩

/-- The edgeless graph `⊥` on any finite vertex type has tree vertex congestion `0`. -/
@[simp]
theorem treeVertexCongestion_bot [Finite V] : (⊥ : SimpleGraph V).treeVertexCongestion = 0 := by
  simpa using (⊥ : SimpleGraph V).treeVertexCongestion_le_ncard_edgeSet

/-- On a finite vertex type `V`, `G.treeVertexCongestion = 0` if and only if `G = ⊥`. -/
theorem treeVertexCongestion_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.treeVertexCongestion = 0 ↔ G = ⊥ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ hbot ▸ treeVertexCongestion_bot⟩
  exact maxDegree_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero (G.maxDegree_le_treeVertexCongestion.trans_eq h0))

/-- Every finite subcubic tree `T` satisfies `T.treeVertexCongestion = T.maxDegree`. -/
theorem IsSubcubicTree.treeVertexCongestion_eq_maxDegree [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsSubcubicTree) : T.treeVertexCongestion = T.maxDegree := by
  refine le_antisymm ?_ T.maxDegree_le_treeVertexCongestion
  rw [treeVertexCongestion_le_iff]
  have hL : T.IsTreeLayout T id := isTreeLayout_iff.mpr ⟨hT, Function.injective_id⟩
  refine HasTreeVertexCongestionLe.of_finite (isTreeLayoutOfCongestionLe_iff.mpr ⟨hL, fun t ↦ ?_⟩)
  have hrouted : T.routedEdgesAt hL.isTree id t = T.incidenceSet t := by
    refine Set.Subset.antisymm ?_ (T.incidenceSet_subset_routedEdgesAt hL.isTree id t)
    intro ed hed
    obtain ⟨u, w, hadj, rfl, ht⟩ := mem_routedEdgesAt_iff.mp hed
    have hp : (Walk.cons hadj Walk.nil).IsPath :=
      Walk.IsPath.cons (by simp) (by simp [hadj.ne])
    rw [mem_treePathSupport_iff, id_eq, id_eq, ← hL.isTree.uniquePath_eq_of_isPath hp] at ht
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact T.mk'_mem_incidenceSet_left_iff.mpr hadj
    · exact T.mk'_mem_incidenceSet_right_iff.mpr hadj
  rw [hrouted, T.ncard_incidenceSet t]
  exact T.degree_le_maxDegree t

/-- The complete graph $K_2$ (`completeGraph (Fin 2)`) has tree vertex congestion `1`. -/
theorem treeVertexCongestion_completeGraph_fin_two :
    (completeGraph (Fin 2)).treeVertexCongestion = 1 := by
  have hsub : (completeGraph (Fin 2)).IsSubcubicTree := by
    change (⊤ : SimpleGraph (Fin 2)).IsSubcubicTree
    rw [← pathGraph_two_eq_top]
    exact isSubcubicTree_pathGraph_add_one 1
  rw [hsub.treeVertexCongestion_eq_maxDegree]
  simp

/-- The $3$-vertex path $P_3$ (`pathGraph 3`) has tree vertex congestion `2`. -/
theorem treeVertexCongestion_pathGraph_three : (pathGraph 3).treeVertexCongestion = 2 := by
  rw [(isSubcubicTree_pathGraph_add_one 2).treeVertexCongestion_eq_maxDegree]
  decide

/-- The triangle $K_3$ (`completeGraph (Fin 3)`) has tree vertex congestion `3`. -/
theorem treeVertexCongestion_completeGraph_fin_three :
    (completeGraph (Fin 3)).treeVertexCongestion = 3 := by
  refine le_antisymm ?_ ?_
  · refine (completeGraph (Fin 3)).treeVertexCongestion_le_ncard_edgeSet.trans ?_
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    decide
  · obtain ⟨m, T, η, hL⟩ :=
      hasTreeVertexCongestionLe_iff.mp
        (completeGraph (Fin 3)).hasTreeVertexCongestionLe_treeVertexCongestion
    obtain ⟨z, hz01, hz12, hz02⟩ := hL.isTree.exists_median_treePathSupport (η 0) (η 1) (η 2)
    let E3 : Set (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(0, 2)}
    have hsub : E3 ⊆ (completeGraph (Fin 3)).routedEdgesAt hL.isTree η z := by
      intro e he
      simp only [E3, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl
      · exact mk_mem_routedEdgesAt_iff.mpr ⟨by decide, hz01⟩
      · exact mk_mem_routedEdgesAt_iff.mpr ⟨by decide, hz12⟩
      · exact mk_mem_routedEdgesAt_iff.mpr ⟨by decide, hz02⟩
    have hcard3 : E3.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · decide
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    calc 3 = E3.ncard := hcard3.symm
      _ ≤ ((completeGraph (Fin 3)).routedEdgesAt hL.isTree η z).ncard :=
          Set.ncard_le_ncard hsub (hL.finite_routedEdgesAt z)
      _ ≤ (completeGraph (Fin 3)).treeVertexCongestion := hL.ncard_routedEdgesAt_le z

private lemma mem_treePathSupport_of_mem_sector_notMem {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r z s₁ s₂ : I} (h₁ : s₁ ∈ hT.sector r z) (h₂ : s₂ ∉ hT.sector r z) :
    z ∈ treePathSupport hT s₁ s₂ := by
  rw [hT.mem_sector_iff, hT.isAncestor_def] at h₁ h₂
  rcases mem_treePathSupport_triangle hT s₂ (u := r) (v := s₁) (w := z)
      (mem_treePathSupport_iff.mpr h₁) with hz_rs₂ | hz_s₂s₁
  · exact (h₂ (mem_treePathSupport_iff.mp hz_rs₂)).elim
  · exact (mem_treePathSupport_comm hT).mp hz_s₂s₁

private lemma mem_treePathSupport_of_isChild_ne {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r z c₁ c₂ s₁ s₂ : I} (hc₁ : hT.IsChild r z c₁) (hc₂ : hT.IsChild r z c₂)
    (hne : c₁ ≠ c₂) (h₁ : s₁ ∈ hT.sector r c₁) (h₂ : s₂ ∈ hT.sector r c₂) :
    z ∈ treePathSupport hT s₁ s₂ := by
  have hs₂_not : s₂ ∉ hT.sector r c₁ :=
    Set.disjoint_right.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) h₂
  have hs₁_not : s₁ ∉ hT.sector r c₂ :=
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) h₁
  have hc₁_mem : c₁ ∈ (hT.uniquePath s₁ s₂).support :=
    mem_treePathSupport_iff.mp (mem_treePathSupport_of_mem_sector_notMem hT h₁ hs₂_not)
  have hc₂_mem : c₂ ∈ (hT.uniquePath s₁ s₂).support :=
    mem_treePathSupport_iff.mp
      ((mem_treePathSupport_comm hT).mp (mem_treePathSupport_of_mem_sector_notMem hT h₂ hs₁_not))
  have hz_c₁c₂ : z ∈ treePathSupport hT c₁ c₂ := by
    let p2 : T.Walk c₁ c₂ := Walk.cons hc₁.adj.symm (Walk.cons hc₂.adj Walk.nil)
    have hp2 : p2.IsPath := by
      rw [Walk.isPath_def]
      simp [p2, hc₁.ne.symm, hc₂.ne, hne]
    rw [mem_treePathSupport_iff, ← hT.uniquePath_eq_of_isPath hp2]
    simp [p2]
  have hsub_c₁c₂ : treePathSupport hT c₁ c₂ ⊆ treePathSupport hT s₁ s₂ := by
    intro w hw
    have hsplit := hT.uniquePath_append_of_mem_support hc₁_mem
    rw [← hsplit, Walk.mem_support_append_iff] at hc₂_mem
    rcases hc₂_mem with hc₂_left | hc₂_right
    · have hw' : w ∈ (hT.uniquePath c₂ c₁).support :=
        mem_treePathSupport_iff.mp ((mem_treePathSupport_comm hT).mp hw)
      have hsplit2 := hT.uniquePath_append_of_mem_support hc₂_left
      rw [mem_treePathSupport_iff, ← hsplit, Walk.mem_support_append_iff]
      exact .inl (by rw [← hsplit2, Walk.mem_support_append_iff]; exact .inr hw')
    · have hsplit2 := hT.uniquePath_append_of_mem_support hc₂_right
      rw [mem_treePathSupport_iff, ← hsplit, Walk.mem_support_append_iff]
      exact .inr (by
        rw [← hsplit2, Walk.mem_support_append_iff]
        exact .inl (mem_treePathSupport_iff.mp hw))
  exact hsub_c₁c₂ hz_c₁c₂

/-- The complete graph $K_4$ (`completeGraph (Fin 4)`) has tree vertex congestion `5`. -/
theorem treeVertexCongestion_completeGraph_fin_four :
    (completeGraph (Fin 4)).treeVertexCongestion = 5 := by
  classical
  have hK4_edges : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  refine le_antisymm ?_ ?_
  · rw [treeVertexCongestion_le_iff]
    have hL : (completeGraph (Fin 4)).IsTreeLayout (pathGraph 4) id :=
      isTreeLayout_iff.mpr ⟨isSubcubicTree_pathGraph_add_one 3, Function.injective_id⟩
    refine hasTreeVertexCongestionLe_iff.mpr ⟨4, pathGraph 4, id,
      isTreeLayoutOfCongestionLe_iff.mpr ⟨hL, fun t ↦ ?_⟩⟩
    have hex_avoid : ∃ e ∈ (completeGraph (Fin 4)).edgeSet,
        e ∉ (completeGraph (Fin 4)).routedEdgesAt hL.isTree id t := by
      by_cases ht : t.val ≤ 1
      · refine ⟨s(2, 3), by decide, fun hmem ↦ ?_⟩
        have hadj23 : (pathGraph 4).Adj 2 3 := by rw [pathGraph_adj]; decide
        have hp23 : (Walk.cons hadj23 Walk.nil).IsPath :=
          Walk.IsPath.cons (by simp) (by simp [hadj23.ne])
        have ht_supp := (mk_mem_routedEdgesAt_iff.mp hmem).2
        rw [mem_treePathSupport_iff, id_eq, id_eq, ← hL.isTree.uniquePath_eq_of_isPath hp23]
          at ht_supp
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht_supp
        rcases ht_supp with rfl | rfl <;> omega
      · refine ⟨s(0, 1), by decide, fun hmem ↦ ?_⟩
        have hadj01 : (pathGraph 4).Adj 0 1 := by rw [pathGraph_adj]; decide
        have hp01 : (Walk.cons hadj01 Walk.nil).IsPath :=
          Walk.IsPath.cons (by simp) (by simp [hadj01.ne])
        have ht_supp := (mk_mem_routedEdgesAt_iff.mp hmem).2
        rw [mem_treePathSupport_iff, id_eq, id_eq, ← hL.isTree.uniquePath_eq_of_isPath hp01]
          at ht_supp
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht_supp
        rcases ht_supp with rfl | rfl <;> omega
    obtain ⟨e₀, he₀_mem, he₀_not⟩ := hex_avoid
    have hsub : (completeGraph (Fin 4)).routedEdgesAt hL.isTree id t ⊆
        (completeGraph (Fin 4)).edgeSet \ {e₀} := fun e he ↦
      ⟨routedEdgesAt_subset_edgeSet _ hL.isTree id t he, fun heq ↦ he₀_not (heq ▸ he)⟩
    have hdiff := Set.ncard_sdiff_singleton_add_one he₀_mem (Set.toFinite _)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · obtain ⟨m, T, η, hL⟩ :=
      hasTreeVertexCongestionLe_iff.mp
        (completeGraph (Fin 4)).hasTreeVertexCongestionLe_treeVertexCongestion
    let r : Fin m := η 0
    let cnt : Fin m → ℕ := fun z ↦
      (Finset.univ.filter fun v : Fin 4 ↦ η v ∈ hL.isTree.sector r z).card
    let valid : List (Fin m) := (List.finRange m).filter fun z ↦ decide (2 ≤ cnt z)
    have hr_valid : r ∈ valid := by
      rw [List.mem_filter]
      refine ⟨List.mem_finRange r, ?_⟩
      simp [cnt]
    obtain ⟨z, hz_mem, hz_max⟩ :=
      exists_max_nat_on_nonempty_list (T.vertexLength r) (List.ne_nil_of_mem hr_valid)
    have hz_cnt : 2 ≤ cnt z := by simpa using (List.mem_filter.mp hz_mem).2
    have hchild_le : ∀ c : Fin m, hL.isTree.IsChild r z c → cnt c ≤ 1 := by
      intro c hc
      by_contra hgt
      have hc2 : 2 ≤ cnt c := by omega
      have hc_valid : c ∈ valid :=
        List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hc2⟩
      have hlen_le := hz_max c hc_valid
      have hlen_eq := hc.vertexLength_eq
      omega
    let Out : Finset (Fin 4) :=
      Finset.univ.filter fun v : Fin 4 ↦ η v ∉ hL.isTree.sector r z
    have hOut_card : Out.card ≤ 2 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (p := fun v : Fin 4 ↦ η v ∈ hL.isTree.sector r z)
      change cnt z + Out.card = (Finset.univ : Finset (Fin 4)).card at hpart
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hroute_unless_out : ∀ u w : Fin 4, u ≠ w →
        ¬ (u ∈ Out ∧ w ∈ Out) →
        s(u, w) ∈ (completeGraph (Fin 4)).routedEdgesAt hL.isTree η z := by
      intro u w huw hnot_both
      rw [mk_mem_routedEdgesAt_iff]
      refine ⟨huw, ?_⟩
      by_cases hu_in : η u ∈ hL.isTree.sector r z
      · by_cases hw_in : η w ∈ hL.isTree.sector r z
        · by_cases huz : η u = z
          · rw [huz]; exact start_mem_treePathSupport hL.isTree z (η w)
          · by_cases hwz : η w = z
            · rw [hwz]; exact end_mem_treePathSupport hL.isTree (η u) z
            · obtain ⟨c₁, ⟨hc₁, huc₁⟩, -⟩ :=
                (hL.isTree.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨hu_in, huz⟩
              obtain ⟨c₂, ⟨hc₂, hwc₂⟩, -⟩ :=
                (hL.isTree.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨hw_in, hwz⟩
              have hc12_ne : c₁ ≠ c₂ := by
                intro heq; subst heq
                have hle1 := hchild_le c₁ hc₁
                have hpair_sub : ({u, w} : Finset (Fin 4)) ⊆
                    Finset.univ.filter fun v : Fin 4 ↦ η v ∈ hL.isTree.sector r c₁ := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hx with rfl | rfl
                  · exact huc₁
                  · exact hwc₂
                have h2le : 2 ≤ cnt c₁ := by
                  rw [← Finset.card_pair huw]
                  exact Finset.card_le_card hpair_sub
                omega
              exact mem_treePathSupport_of_isChild_ne hL.isTree hc₁ hc₂ hc12_ne huc₁ hwc₂
        · exact mem_treePathSupport_of_mem_sector_notMem hL.isTree hu_in hw_in
      · have hw_in : η w ∈ hL.isTree.sector r z := by
          by_contra hw_out
          exact hnot_both ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_in⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_out⟩⟩
        rw [mem_treePathSupport_comm]
        exact mem_treePathSupport_of_mem_sector_notMem hL.isTree hw_in hu_in
    let Bad : Set (Sym2 (Fin 4)) :=
      (completeGraph (Fin 4)).edgeSet \ (completeGraph (Fin 4)).routedEdgesAt hL.isTree η z
    have hBad_le : Bad.ncard ≤ 1 := by
      by_cases hBad_ne : Bad.Nonempty
      · obtain ⟨e₀, he₀⟩ := hBad_ne
        induction e₀ using Sym2.ind with | _ d₁ d₂ =>
        have hd_adj : (completeGraph (Fin 4)).Adj d₁ d₂ := he₀.1
        have hd_not : s(d₁, d₂) ∉ (completeGraph (Fin 4)).routedEdgesAt hL.isTree η z := he₀.2
        have hd_out : d₁ ∈ Out ∧ d₂ ∈ Out := by
          by_contra hnb
          exact hd_not (hroute_unless_out d₁ d₂ hd_adj hnb)
        have hOut_eq : Out = {d₁, d₂} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hd_out.1
            · exact hd_out.2
          · rw [Finset.card_pair hd_adj]
            exact hOut_card
        have hBad_sub : Bad ⊆ {s(d₁, d₂)} := by
          intro e he
          induction e using Sym2.ind with | _ x₁ x₂ =>
          have hx_adj : (completeGraph (Fin 4)).Adj x₁ x₂ := he.1
          have hx_out : x₁ ∈ Out ∧ x₂ ∈ Out := by
            by_contra hnb
            exact he.2 (hroute_unless_out x₁ x₂ hx_adj hnb)
          rw [hOut_eq] at hx_out
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_out
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rcases hx_out.1 with rfl | rfl <;> rcases hx_out.2 with rfl | rfl
          · exact (hx_adj rfl).elim
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr ⟨rfl, rfl⟩
          · exact (hx_adj rfl).elim
        exact (Set.ncard_le_ncard hBad_sub (Set.toFinite _)).trans (by simp)
      · rw [Set.not_nonempty_iff_eq_empty.mp hBad_ne]
        simp
    have hpart_edges := Set.ncard_sdiff_add_ncard_of_subset
      (routedEdgesAt_subset_edgeSet (completeGraph (Fin 4)) hL.isTree η z) (Set.toFinite _)
    change Bad.ncard + ((completeGraph (Fin 4)).routedEdgesAt hL.isTree η z).ncard =
      (completeGraph (Fin 4)).edgeSet.ncard at hpart_edges
    have h5le : 5 ≤ ((completeGraph (Fin 4)).routedEdgesAt hL.isTree η z).ncard := by omega
    exact h5le.trans (hL.ncard_routedEdgesAt_le z)

/-- Non-vacuity and sharpness witness for `SimpleGraph.HasTreeVertexCongestionLe` on $K_4$. -/
theorem exists_nontrivial_hasTreeVertexCongestionLe_and_not :
    (completeGraph (Fin 4)).HasTreeVertexCongestionLe 5 ∧
      ¬ (completeGraph (Fin 4)).HasTreeVertexCongestionLe 4 := by
  rw [← treeVertexCongestion_le_iff, ← treeVertexCongestion_le_iff,
    treeVertexCongestion_completeGraph_fin_four]
  decide

end ConcreteWitnesses

end SimpleGraph
