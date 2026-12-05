/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Maximal
public import PaperLib.Combinatorics.PlanarExtremal.OuterplanarMap
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity
import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import PaperLib.Combinatorics.PlanarExtremal.TreeOuterplanar
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import Mathlib.Tactic.FinCases

/-!
# Tokunaga's 4-Coloring Theorem for Maximal Outerplanar Graphs

Develops the connectivity, triangulated noncrossing enumeration, Euler edge-count equality,
degree-`2` ear neighborhood, and ear-peeling structure of finite maximal outerplanar simple graphs,
and proves Tokunaga's closed-neighborhood-rainbow $4$-coloring theorem under standard Lean axioms.

## Main results

- `PaperLib.SimpleGraph.IsMaximalOuterplanar.connected`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.isVertexConnected_two`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.two_le_degree`:
  finite maximal outerplanar graphs are connected when nonempty and $2$-vertex-connected (with
  minimum degree at least $2$) from order $3$ onward.
- `PaperLib.SimpleGraph.IsMaximalOuterplanar.exists_noncrossing_triangulation_enum`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.ncard_edgeSet_add_three_eq`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.card_edgeFinset_add_three_eq`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.isOuterplanarTriangulation`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.exists_degree_eq_two`:
  noncrossing Hamiltonian enumeration with the chord triangulation property, the exact Euler
  edge-count identity `|E(G)| + 3 = 2 |V|`, outerplanar triangulation structure, and existence of
  an ear vertex of degree `2`.
- `PaperLib.SimpleGraph.IsMaximalOuterplanar.adj_of_degree_eq_two`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.not_degree_eq_two_of_adj`,
  `PaperLib.SimpleGraph.IsMaximalOuterplanar.induce_compl_singleton_of_degree_eq_two`:
  every degree-`2` vertex lies in a triangle, adjacent vertices cannot both have degree `2` when
  `|V| ≥ 4`, and deleting a degree-`2` vertex preserves maximal outerplanarity.
- `PaperLib.SimpleGraph.IsMaximalOuterplanar.exists_fourColoring_closedNeighborhoodRainbow`:
  Tokunaga's $4$-coloring theorem: every finite maximal outerplanar graph admits a proper
  $4$-coloring in which every vertex of degree at least `3` sees all four colors in its closed
  neighborhood.
- `PaperLib.SimpleGraph.diamondGraph4`, `PaperLib.SimpleGraph.triangulatedHexagon6`,
  and benchmark theorems on $D_4$, $T_6$, $K_3$, $K_4$, and $K_5$.

## References

- S. Tokunaga, *Dominating sets of maximal outerplanar graphs*, Discrete Appl. Math. 161 (2013),
  3097–3099.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2017.
- M. M. Sysło, *Characterizations of outerplanar graphs*, Discrete Math. 26 (1979), 47–53.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Function Set

/-! ### 1. Connectivity and Degree Lower Bounds -/

section Connectivity

variable {V : Type*}

private lemma addEdgeGraph_join_eq {G : _root_.SimpleGraph V} (a b : V) :
    addEdgeGraph ((⊤ : _root_.SimpleGraph Unit).join G) (Sum.inr a) (Sum.inr b) =
      (⊤ : _root_.SimpleGraph Unit).join (addEdgeGraph G a b) := by
  ext x y
  rcases x with ⟨⟩ | u <;> rcases y with ⟨⟩ | v <;> simp [addEdgeGraph_adj]

private lemma reachable_of_reachable_induce_compl_inl {G : _root_.SimpleGraph V} {a b : V}
    (ha : (Sum.inr a : Unit ⊕ V) ∈ ({Sum.inl ()}ᶜ : Set (Unit ⊕ V)))
    (hb : (Sum.inr b : Unit ⊕ V) ∈ ({Sum.inl ()}ᶜ : Set (Unit ⊕ V)))
    (hr : (((⊤ : _root_.SimpleGraph Unit).join G).induce ({Sum.inl ()}ᶜ : Set (Unit ⊕ V))).Reachable
      ⟨Sum.inr a, ha⟩ ⟨Sum.inr b, hb⟩) :
    G.Reachable a b := by
  let ψ :
      ((⊤ : _root_.SimpleGraph Unit).join G).induce ({Sum.inl ()}ᶜ : Set (Unit ⊕ V)) →g G :=
    { toFun := fun x ↦ match hx : x.1 with | Sum.inl () => (x.2 hx).elim | Sum.inr v => v
      map_rel' := by
        rintro ⟨⟨⟩ | u, hu⟩ ⟨⟨⟩ | v, hv⟩ h
        · exact (hu rfl).elim
        · exact (hu rfl).elim
        · exact (hv rfl).elim
        · exact (join_adj_inr (G := (⊤ : _root_.SimpleGraph Unit)) (H := G)).mp h }
  exact ⟨hr.some.map ψ⟩

/-- Every nonempty finite maximal outerplanar simple graph is connected. -/
theorem IsMaximalOuterplanar.connected [Finite V] [Nonempty V] {G : _root_.SimpleGraph V}
    (hG : G.IsMaximalOuterplanar) : G.Connected := by
  cases nonempty_fintype V
  by_cases hle : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle
    exact (connected_iff G).mpr ⟨fun u v ↦ by rw [Subsingleton.elim u v], inferInstance⟩
  · by_contra hconn
    have hpre : ¬ G.Preconnected := fun hp ↦ hconn ((connected_iff G).mpr ⟨hp, inferInstance⟩)
    rw [Preconnected] at hpre
    push Not at hpre
    obtain ⟨a, b, hnot⟩ := hpre
    have hne : a ≠ b := fun hab ↦ hnot (hab ▸ Reachable.refl a)
    have hnadj : ¬ G.Adj a b := fun hadj ↦ hnot hadj.reachable
    let J := (⊤ : _root_.SimpleGraph Unit).join G
    have hJW : J.IsWagnerPlanar := IsOuterplanar.isWagnerPlanar_join hG.isOuterplanar
    have hac : J.Adj (Sum.inl ()) (Sum.inr a) := join_adj_inl_inr () a
    have hbc : J.Adj (Sum.inl ()) (Sum.inr b) := join_adj_inl_inr () b
    have hnot_ind : ¬ (J.induce ({Sum.inl ()}ᶜ : Set (Unit ⊕ V))).Reachable
        ⟨Sum.inr a, hac.ne'⟩ ⟨Sum.inr b, hbc.ne'⟩ :=
      fun hr ↦ hnot (reachable_of_reachable_induce_compl_inl hac.ne' hbc.ne' hr)
    have hWadd : (addEdgeGraph J (Sum.inr a) (Sum.inr b)).IsWagnerPlanar :=
      isWagnerPlanar_addEdge_cutVertex hJW hac hbc hnot_ind
    have hTadd : (addEdgeGraph J (Sum.inr a) (Sum.inr b)).IsTopologicallyPlanar := by
      obtain ⟨ν, hD⟩ := exists_straightLine_planarDrawing_of_isKuratowskiPlanar
        (fun _ hH ↦ isWagnerPlanar_of_not_isTopologicalMinor hH.1 hH.2) hWadd.isKuratowskiPlanar
      exact hD.isTopologicallyPlanar
    have hOadd : (addEdgeGraph G a b).IsOuterplanar := by
      rw [isOuterplanar_iff, ← addEdgeGraph_join_eq a b]
      exact hTadd
    have hlt : G < addEdgeGraph G a b := by
      refine lt_of_le_of_ne (le_addEdgeGraph G a b) fun heq ↦ hnadj ?_
      rw [heq]
      exact addEdgeGraph_adj_of_ne G hne
    exact hG.not_isOuterplanar_of_lt hlt hOadd

/-- Every finite maximal outerplanar simple graph on at least `3` vertices is
$2$-vertex-connected. -/
theorem IsMaximalOuterplanar.isVertexConnected_two [Finite V] {G : _root_.SimpleGraph V}
    (hG : G.IsMaximalOuterplanar) (hV : 3 ≤ Nat.card V) : G.IsVertexConnected 2 := by
  cases nonempty_fintype V
  have hcard3 : 3 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using hV
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := IsMaximalOuterplanar.connected hG
  by_contra h2
  rw [isVertexConnected_two_iff] at h2
  push Not at h2
  obtain ⟨c, hc⟩ := h2 (by simpa [ENat.card_eq_coe_natCard] using hV) hconn
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hc
  obtain ⟨u, w, huc, hwc, -, hcut⟩ := hc
  let A₀ : Set V := {x : V | ∃ hx : x ≠ c, (G.induce ({c}ᶜ : Set V)).Reachable ⟨u, huc⟩ ⟨x, hx⟩}
  let B₀ : Set V := ({c}ᶜ : Set V) \ A₀
  have huA : u ∈ A₀ := ⟨huc, Reachable.refl _⟩
  have hw_not_A : w ∉ A₀ := by
    rintro ⟨_, hr⟩
    have hmem : c ∈ ((hr.some).map (Embedding.induce _).toHom).support := hcut _
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨⟨z, hz⟩, -, hEq⟩ := hmem
    exact hz hEq
  have hwB : w ∈ B₀ := ⟨hwc, hw_not_A⟩
  have hno_G : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b := by
    rintro a ⟨ha, hra⟩ b ⟨hb, hnb⟩ hab
    have hadj : (G.induce ({c}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hnb ⟨hb, hra.trans hadj.reachable⟩
  let M := (⊤ : _root_.SimpleGraph Unit).join G
  let x₀ : Unit ⊕ V := Sum.inl ()
  let y₀ : Unit ⊕ V := Sum.inr c
  let A : Set (Unit ⊕ V) := Sum.inr '' A₀
  let B : Set (Unit ⊕ V) := Sum.inr '' B₀
  have hxy : M.Adj x₀ y₀ := join_adj_inl_inr () c
  have hAne : A.Nonempty := ⟨Sum.inr u, u, huA, rfl⟩
  have hBne : B.Nonempty := ⟨Sum.inr w, w, hwB, rfl⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hEq⟩⟩
    have hEq' : b = a := Sum.inr.inj hEq
    subst hEq'
    exact hb.2 ha
  have hxA : x₀ ∉ A := by rintro ⟨a, -, hEq⟩; exact Sum.inr_ne_inl hEq
  have hyA : y₀ ∉ A := by
    rintro ⟨a, ⟨ha, -⟩, hEq⟩
    exact ha (Sum.inr.inj hEq)
  have hxB : x₀ ∉ B := by rintro ⟨b, -, hEq⟩; exact Sum.inr_ne_inl hEq
  have hyB : y₀ ∉ B := by
    rintro ⟨b, ⟨hb, -⟩, hEq⟩
    exact hb (Sum.inr.inj hEq)
  have hcover : A ∪ B ∪ ({x₀, y₀} : Set (Unit ⊕ V)) = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases z with ⟨⟩ | v
    · exact Or.inr (Or.inl rfl)
    · by_cases hvc : v = c
      · exact Or.inr (Or.inr (congrArg Sum.inr hvc))
      · by_cases hvA : v ∈ A₀
        · exact Or.inl (Or.inl ⟨v, hvA, rfl⟩)
        · exact Or.inl (Or.inr ⟨v, ⟨hvc, hvA⟩, rfl⟩)
  have hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ M.Adj a b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hadj
    exact hno_G a ha b hb ((join_adj_inr (G := (⊤ : _root_.SimpleGraph Unit)) (H := G)).mp hadj)
  have hM_top : M.IsTopologicallyPlanar := hG.isOuterplanar
  have h1 : ∃ ν₁ : ↥(A ∪ ({x₀, y₀} : Set (Unit ⊕ V))) → ℂ,
      (M.induce (A ∪ {x₀, y₀})).IsPlanarDrawing ν₁
        (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)) :=
    exists_straightLine_planarDrawing_of_isKuratowskiPlanar
      (fun _ hH ↦ isWagnerPlanar_of_not_isTopologicalMinor hH.1 hH.2)
      (hM_top.induce _).isKuratowskiPlanar
  have h2' : ∃ ν₂ : ↥(B ∪ ({x₀, y₀} : Set (Unit ⊕ V))) → ℂ,
      (M.induce (B ∪ {x₀, y₀})).IsPlanarDrawing ν₂
        (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)) :=
    exists_straightLine_planarDrawing_of_isKuratowskiPlanar
      (fun _ hH ↦ isWagnerPlanar_of_not_isTopologicalMinor hH.1 hH.2)
      (hM_top.induce _).isKuratowskiPlanar
  obtain ⟨a', ha', b', hb', hsup⟩ :=
    exists_isTopologicallyPlanar_sup_edge_of_two_separator hxy hAne hBne hdisj hxA hyA hxB hyB
      hcover hnoedge h1 h2'
  obtain ⟨a, haA₀, rfl⟩ := ha'
  obtain ⟨b, hbB₀, rfl⟩ := hb'
  have hne_ab : a ≠ b := fun hEq ↦ hbB₀.2 (hEq ▸ haA₀)
  have hnadj_ab : ¬ G.Adj a b := hno_G a haA₀ b hbB₀
  have hOadd : (addEdgeGraph G a b).IsOuterplanar := by
    rw [isOuterplanar_iff, ← addEdgeGraph_join_eq a b]
    exact hsup
  have hlt : G < addEdgeGraph G a b := by
    refine lt_of_le_of_ne (le_addEdgeGraph G a b) fun heq ↦ hnadj_ab ?_
    rw [heq]
    exact addEdgeGraph_adj_of_ne G hne_ab
  exact hG.not_isOuterplanar_of_lt hlt hOadd

/-- Every vertex in a finite maximal outerplanar simple graph on at least `3` vertices has degree
at least `2`. -/
theorem IsMaximalOuterplanar.two_le_degree [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 3 ≤ Fintype.card V) (v : V) :
    2 ≤ G.degree v := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h2 : G.IsVertexConnected 2 :=
    IsMaximalOuterplanar.isVertexConnected_two hG (by simpa [Nat.card_eq_fintype_card] using hV)
  obtain ⟨_, hdel⟩ := (isVertexConnected_two_iff_card G).mp h2
  by_contra hlt
  have hle : (G.neighborFinset v).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree]
    omega
  rw [Finset.card_le_one_iff_subset_singleton] at hle
  obtain ⟨w, hw⟩ := hle
  obtain ⟨z, hzv, hzw⟩ : ∃ z : V, z ≠ v ∧ z ≠ w := by
    have hcard : 2 < Fintype.card V := by omega
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset V) ⊆ {v, w} := fun x _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      exact hne.2 (hnone x hne.1)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  by_cases hvw : v = w
  · subst hvw
    obtain ⟨y, hyv, hyz⟩ : ∃ y : V, y ≠ v ∧ y ≠ z := by
      by_contra hnone
      push Not at hnone
      have hsub : (Finset.univ : Finset V) ⊆ {v, z} := fun x _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push Not at hne
        exact hne.2 (hnone x hne.1)
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at this
      omega
    obtain ⟨p⟩ := (hdel z).preconnected ⟨v, hzv.symm⟩ ⟨y, hyz⟩
    cases p with
    | nil => exact hyv rfl
    | @cons _ b _ hadj _ =>
      have hadjG : G.Adj v b.1 := hadj
      have hb_mem : b.1 ∈ G.neighborFinset v := (mem_neighborFinset G v b.1).mpr hadjG
      have hbv : b.1 = v := by simpa using hw hb_mem
      exact (G.ne_of_adj hadjG) hbv.symm
  · obtain ⟨p⟩ := (hdel w).preconnected ⟨v, hvw⟩ ⟨z, hzw⟩
    cases p with
    | nil => exact hzv rfl
    | @cons _ b _ hadj _ =>
      have hadjG : G.Adj v b.1 := hadj
      have hb_mem : b.1 ∈ G.neighborFinset v := (mem_neighborFinset G v b.1).mpr hadjG
      have hbw : b.1 = w := by simpa using hw hb_mem
      exact b.2 hbw

end Connectivity

/-! ### 2. Triangulated Noncrossing Enumeration, Euler Equality, and Ear Existence -/

section TriangulationAndEuler

variable {V : Type*}

private lemma interval_sep_of_noncrossing {n : ℕ} {H : _root_.SimpleGraph (Fin n)}
    (hnc : ∀ ⦃a b p q : Fin n⦄, a.1 < b.1 → b.1 < p.1 → p.1 < q.1 → ¬ (H.Adj a p ∧ H.Adj b q))
    {a b x y : Fin n} (hHad : H.Adj a b) (hx1 : a.1 < x.1) (hx2 : x.1 < b.1)
    (hxy : H.Adj x y) : a.1 ≤ y.1 ∧ y.1 ≤ b.1 := by
  by_contra hnot
  rcases lt_or_ge y.1 a.1 with hya | hay
  · exact hnc hya hx1 hx2 ⟨hxy.symm, hHad⟩
  · have hby : b.1 < y.1 := by omega
    exact hnc hx1 hx2 hby ⟨hHad, hxy⟩

private lemma card_interval_edges_eq {n : ℕ} (H : _root_.SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnc : ∀ ⦃a b p q : Fin n⦄, a.1 < b.1 → b.1 < p.1 → p.1 < q.1 → ¬ (H.Adj a p ∧ H.Adj b q))
    (htri : ∀ ⦃a b : Fin n⦄, a.1 + 2 ≤ b.1 → H.Adj a b →
      ∃ c : Fin n, a.1 < c.1 ∧ c.1 < b.1 ∧ H.Adj a c ∧ H.Adj c b) :
    ∀ (d : ℕ), 1 ≤ d → ∀ (a b : Fin n), b.1 - a.1 = d → a.1 < b.1 → H.Adj a b →
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        a.1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b.1 ∧ H.Adj p.1 p.2).card = 2 * d - 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a b hdiff hab hHad
    let S (x y : Fin n) : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p : Fin n × Fin n ↦
        x.1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ y.1 ∧ H.Adj p.1 p.2
    change (S a b).card = 2 * d - 1
    by_cases hd1 : d = 1
    · subst hd1
      have hsub : S a b = {(a, b)} := by
        ext ⟨u, v⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hau, huv, hvb, -⟩
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨le_rfl, hab, le_rfl, hHad⟩
      rw [hsub, Finset.card_singleton]
    · have h2le : a.1 + 2 ≤ b.1 := by omega
      obtain ⟨c, hac, hcb, hHac, hHcb⟩ := htri h2le hHad
      have hpart : S a b = S a c ∪ S c b ∪ {(a, b)} := by
        ext ⟨u, v⟩
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hau, huv, hvb, huv_adj⟩
          by_cases hvc : v.1 ≤ c.1
          · exact Or.inl (Or.inl ⟨hau, huv, hvc, huv_adj⟩)
          · by_cases hcu : c.1 ≤ u.1
            · exact Or.inl (Or.inr ⟨hcu, huv, hvb, huv_adj⟩)
            · have huc : u.1 < c.1 := by omega
              have hcv : c.1 < v.1 := by omega
              by_cases hua : a.1 = u.1
              · by_cases hvb_eq : v.1 = b.1
                · exact Or.inr ⟨Fin.ext hua.symm, Fin.ext hvb_eq⟩
                · have hu' : u = a := Fin.ext hua.symm
                  subst hu'
                  exact (hnc hac hcv (by omega) ⟨huv_adj, hHcb⟩).elim
              · by_cases hvb_eq : v.1 = b.1
                · have hv' : v = b := Fin.ext hvb_eq
                  subst hv'
                  exact (hnc (by omega) huc hcb ⟨hHac, huv_adj⟩).elim
                · exact (hnc (by omega) huc hcv ⟨hHac, huv_adj⟩).elim
        · rintro ((⟨hau, huv, hvc, huv_adj⟩ | ⟨hcu, huv, hvb, huv_adj⟩) | ⟨rfl, rfl⟩)
          · exact ⟨hau, huv, by omega, huv_adj⟩
          · exact ⟨by omega, huv, hvb, huv_adj⟩
          · exact ⟨le_rfl, hab, le_rfl, hHad⟩
      have hdisj1 : Disjoint (S a c) (S c b) := by
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hdisj2 : Disjoint (S a c ∪ S c b) {(a, b)} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union]
        rintro (h1 | h2)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1; omega
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h2; omega
      have ih1 := ih (c.1 - a.1) (by omega) (by omega) a c rfl hac hHac
      have ih2 := ih (b.1 - c.1) (by omega) (by omega) c b rfl hcb hHcb
      rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton]
      change (S a c).card + (S c b).card + 1 = 2 * d - 1
      rw [ih1, ih2]
      omega

private lemma exists_deg_two_in_interval {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (hnc : ∀ ⦃a b p q : Fin n⦄, a.1 < b.1 → b.1 < p.1 → p.1 < q.1 → ¬ (H.Adj a p ∧ H.Adj b q))
    (htri : ∀ ⦃a b : Fin n⦄, a.1 + 2 ≤ b.1 → H.Adj a b →
      ∃ c : Fin n, a.1 < c.1 ∧ c.1 < b.1 ∧ H.Adj a c ∧ H.Adj c b) :
    ∀ (d : ℕ), 2 ≤ d → ∀ (a b : Fin n), b.1 - a.1 = d → H.Adj a b →
      ∃ v : Fin n, a.1 < v.1 ∧ v.1 < b.1 ∧ (H.neighborSet v).ncard = 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a b hdiff hHad
    have h2le : a.1 + 2 ≤ b.1 := by omega
    obtain ⟨c, hac, hcb, hHac, hHcb⟩ := htri h2le hHad
    by_cases hcL : 2 ≤ c.1 - a.1
    · obtain ⟨v, hav, hvc, hvdeg⟩ := ih (c.1 - a.1) (by omega) hcL a c rfl hHac
      exact ⟨v, hav, by omega, hvdeg⟩
    · by_cases hcR : 2 ≤ b.1 - c.1
      · obtain ⟨v, hcv, hvb, hvdeg⟩ := ih (b.1 - c.1) (by omega) hcR c b rfl hHcb
        exact ⟨v, by omega, hvb, hvdeg⟩
      · have hc_eq : c.1 = a.1 + 1 ∧ b.1 = a.1 + 2 := by omega
        have hN : H.neighborSet c = {a, b} := by
          ext y
          simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · intro hcy
            have hbound := interval_sep_of_noncrossing hnc hHad hac hcb hcy
            have hne : y ≠ c := hcy.ne'
            have hy_ne : y.1 ≠ c.1 := fun h ↦ hne (Fin.ext h)
            rcases Nat.eq_or_lt_of_le hbound.1 with hya | hay
            · exact Or.inl (Fin.ext hya.symm)
            · exact Or.inr (Fin.ext (by omega))
          · rintro (rfl | rfl)
            · exact hHac.symm
            · exact hHcb
        refine ⟨c, hac, hcb, ?_⟩
        rw [hN, Set.ncard_pair (Fin.ne_of_lt (by omega))]

/-- **Triangulated Noncrossing Enumeration and Ear Existence**: every finite maximal outerplanar
simple graph `G` on `n = Nat.card V ≥ 3` vertices admits a cyclic enumeration `e : Fin n ≃ V` such
that the pulled-back graph `H := G.comap e.toEmbedding` contains the outer cycle
`0 ~ 1 ~ ⋯ ~ n - 1 ~ 0`, has no crossing edges, satisfies the chord triangulation property, and
contains a vertex of degree `2` strictly inside every chord `[a, b]` with `a + 2 ≤ b`. -/
theorem IsMaximalOuterplanar.exists_noncrossing_triangulation_enum [Finite V]
    {G : _root_.SimpleGraph V} (hG : G.IsMaximalOuterplanar) (hV : 3 ≤ Nat.card V) :
    ∃ e : Fin (Nat.card V) ≃ V,
      let H := G.comap e.toEmbedding
      (∀ i : Fin (Nat.card V), H.Adj i ⟨(i.1 + 1) % Nat.card V, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ {a b p q : Fin (Nat.card V)},
        a.1 < b.1 → b.1 < p.1 → p.1 < q.1 → ¬ (H.Adj a p ∧ H.Adj b q)) ∧
      (∀ {a b : Fin (Nat.card V)}, a.1 + 2 ≤ b.1 → H.Adj a b →
        ∃ c : Fin (Nat.card V), a.1 < c.1 ∧ c.1 < b.1 ∧ H.Adj a c ∧ H.Adj c b) ∧
      (∀ {a b : Fin (Nat.card V)}, a.1 + 2 ≤ b.1 → H.Adj a b →
        ∃ v : Fin (Nat.card V), a.1 < v.1 ∧ v.1 < b.1 ∧ (H.neighborSet v).ncard = 2) := by
  have h2 : G.IsVertexConnected 2 := IsMaximalOuterplanar.isVertexConnected_two hG hV
  obtain ⟨M, d_out, hout⟩ := IsOuterplanar.exists_planarMap_isOuterplanarFace hG.isOuterplanar h2
  obtain ⟨e, -, -, -, he_def, he_cyc, -⟩ := hout.exists_hamiltonian_enum h2
  let H : _root_.SimpleGraph (Fin (Nat.card V)) := G.comap e.toEmbedding
  have hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hH_max : H.IsMaximalOuterplanar := (Iso.isMaximalOuterplanar_iff hiso).mpr hG
  have hnc : ∀ ⦃a b p q : Fin (Nat.card V)⦄,
      a.1 < b.1 → b.1 < p.1 → p.1 < q.1 → ¬ (H.Adj a p ∧ H.Adj b q) := fun _ _ _ _ hab hbp hpq ↦
    hout.not_adj_crossing h2 he_def hab hbp hpq
  have htri : ∀ ⦃a b : Fin (Nat.card V)⦄, a.1 + 2 ≤ b.1 → H.Adj a b →
      ∃ c : Fin (Nat.card V), a.1 < c.1 ∧ c.1 < b.1 ∧ H.Adj a c ∧ H.Adj c b := by
    classical
    intro a b h2le hab
    let S : Finset (Fin (Nat.card V)) :=
      Finset.univ.filter fun v : Fin (Nat.card V) ↦ a.1 < v.1 ∧ v.1 < b.1 ∧ H.Adj a v
    let a1 : Fin (Nat.card V) := ⟨(a.1 + 1) % Nat.card V, Nat.mod_lt _ (by omega)⟩
    have ha1_val : a1.1 = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have ha1_mem : a1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ha1_val]
      exact ⟨by omega, by omega, he_cyc a⟩
    let c : Fin (Nat.card V) := S.max' ⟨a1, ha1_mem⟩
    have hc_mem : c ∈ S := Finset.max'_mem S ⟨a1, ha1_mem⟩
    have hc_le : ∀ v ∈ S, v ≤ c := fun v hv ↦ Finset.le_max' S v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
    refine ⟨c, hc_mem.1, hc_mem.2.1, hc_mem.2.2, ?_⟩
    by_contra hnc_cb
    let H' := addEdgeGraph H c b
    have hH'_nc : H'.IsNoncrossingOrdering (fun i : Fin (Nat.card V) ↦ (i.1 : ℝ)) := by
      refine ⟨fun x y hxy ↦ Fin.ext (Nat.cast_injective hxy), ?_⟩
      intro p r q s hp_r hq_s hpr_lt hqs_lt ⟨hpq, hqr, hrs⟩
      have hpq_lt : p.1 < q.1 := Nat.cast_lt.mp hpq
      have hqr_lt : q.1 < r.1 := Nat.cast_lt.mp hqr
      have hrs_lt : r.1 < s.1 := Nat.cast_lt.mp hrs
      have hpr_lt' : p.1 < r.1 := Nat.cast_lt.mp hpr_lt
      have hqs_lt' : q.1 < s.1 := Nat.cast_lt.mp hqs_lt
      rw [addEdgeGraph_adj] at hp_r hq_s
      rcases hp_r with hprH | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases hq_s with hqsH | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hnc hpq_lt hqr_lt hrs_lt ⟨hprH, hqsH⟩
        · rcases lt_trichotomy p.1 a.1 with hpa | hpa | hap
          · exact hnc hpa (by omega) (by omega) ⟨hprH, hab⟩
          · have hpa' : p = a := Fin.ext hpa
            subst hpa'
            have hr_mem : r ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hpr_lt', hrs_lt, hprH⟩
            exact absurd (Fin.le_iff_val_le_val.mp (hc_le r hr_mem)) (by omega)
          · exact hnc hap (by omega) (by omega) ⟨hc_mem.2.2, hprH⟩
        · omega
      · rcases hq_s with hqsH | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hnc (by omega : a.1 < q.1) hqr_lt hrs_lt ⟨hab, hqsH⟩
        · omega
        · omega
      · omega
    have hH'_outer : H'.IsOuterplanar := hH'_nc.isOuterplanar
    have hlt : H < H' := by
      refine lt_of_le_of_ne (le_addEdgeGraph H c b) fun heq ↦ hnc_cb ?_
      rw [heq]
      exact addEdgeGraph_adj_of_ne H (Fin.ne_of_lt hc_mem.2.1)
    exact hH_max.not_isOuterplanar_of_lt hlt hH'_outer
  refine ⟨e, he_cyc, fun h1 h2 h3 ↦ hnc h1 h2 h3, fun h1 h2 ↦ htri h1 h2, fun {a b} h1 h2 ↦ ?_⟩
  exact exists_deg_two_in_interval H hnc htri (b.1 - a.1) (by omega) a b rfl h2

private lemma ncard_edgeSet_eq_card_ordered_pairs {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    H.edgeSet.ncard =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1.1 < p.2.1 ∧ H.Adj p.1 p.2).card := by
  classical
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (H.mem_edgeFinset).mpr hp.2
  · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · dsimp only at h₁ h₂; omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := (H.mem_edgeFinset).mp he
      rcases lt_trichotomy u.1 v.1 with huv | huv | hvu
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv, hadj⟩
      · exact (hadj.ne (Fin.ext huv)).elim
      · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hvu, hadj.symm⟩

/-- Exact Euler edge-count equality (`ncard` form): every finite maximal outerplanar simple graph
on at least `2` vertices satisfies `|E(G)| + 3 = 2 |V|`. -/
theorem IsMaximalOuterplanar.ncard_edgeSet_add_three_eq [Finite V] {G : _root_.SimpleGraph V}
    (hG : G.IsMaximalOuterplanar) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 3 = 2 * Nat.card V := by
  classical
  cases nonempty_fintype V
  have hn : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  by_cases hle : Fintype.card V ≤ 2
  · have hcard2 : Fintype.card V = 2 := by omega
    have htop : G = ⊤ := (isMaximalOuterplanar_iff_eq_top_of_card_le_three (by omega)).mp hG
    rw [htop, ← (⊤ : _root_.SimpleGraph V).coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_top_eq_card_choose_two, hn, hcard2]
    decide
  · have h3 : 3 ≤ Nat.card V := by omega
    obtain ⟨e, hcyc, hnc, htri, -⟩ :=
      IsMaximalOuterplanar.exists_noncrossing_triangulation_enum hG h3
    let H := G.comap e.toEmbedding
    have hcard_eq : G.edgeSet.ncard = H.edgeSet.ncard := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← H.coe_edgeFinset, Set.ncard_coe_finset]
      symm
      refine Finset.card_bij (fun x _ ↦ x.map e) ?_ ?_ ?_
      · intro x hx
        induction x using Sym2.ind with
        | _ u v => exact (G.mem_edgeFinset).mpr ((H.mem_edgeFinset).mp hx)
      · intro x₁ _ x₂ _ hEq
        exact Sym2.map.injective e.injective hEq
      · intro y hy
        induction y using Sym2.ind with
        | _ u v =>
          have hadj : H.Adj (e.symm u) (e.symm v) := by
            change G.Adj (e (e.symm u)) (e (e.symm v))
            rw [e.apply_symm_apply, e.apply_symm_apply]
            exact (G.mem_edgeFinset).mp hy
          exact ⟨s(e.symm u, e.symm v), (H.mem_edgeFinset).mpr hadj, by simp⟩
    rw [hcard_eq]
    let n := Nat.card V
    let z : Fin n := ⟨0, by omega⟩
    let l : Fin n := ⟨n - 1, by omega⟩
    have hzl_adj : H.Adj z l := by
      have := hcyc l
      have hmod : (l.1 + 1) % n = 0 := by
        change ((n - 1) + 1) % n = 0
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hl_next : (⟨(l.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = z := Fin.ext hmod
      rw [hl_next] at this
      exact this.symm
    have hcnt := card_interval_edges_eq H
      (fun _ _ _ _ h1 h2 h3 ↦ hnc h1 h2 h3) (fun _ _ h1 h2 ↦ htri h1 h2)
      (l.1 - z.1) (by change n - 1 - 0 ≥ 1; omega)
      z l rfl (by change 0 < n - 1; omega) hzl_adj
    have hfilt_eq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < p.2.1 ∧ H.Adj p.1 p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          z.1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ l.1 ∧ H.Adj p.1 p.2) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hu0 : z.1 ≤ u.1 := Nat.zero_le _
      have hvl : v.1 ≤ l.1 := Nat.le_sub_one_of_lt v.2
      tauto
    rw [ncard_edgeSet_eq_card_ordered_pairs, hfilt_eq, hcnt]
    change (2 * (n - 1 - 0) - 1) + 3 = 2 * Nat.card V
    omega

/-- Exact Euler edge-count equality (`edgeFinset` form): every finite maximal outerplanar simple
graph on at least `2` vertices satisfies `G.edgeFinset.card + 3 = 2 * Fintype.card V`. -/
theorem IsMaximalOuterplanar.card_edgeFinset_add_three_eq [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 2 ≤ Fintype.card V) :
    G.edgeFinset.card + 3 = 2 * Fintype.card V := by
  have h := IsMaximalOuterplanar.ncard_edgeSet_add_three_eq hG
    (by simpa [Nat.card_eq_fintype_card] using hV)
  rwa [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h

/-- Every finite maximal outerplanar simple graph on at least `3` vertices is an outerplanar
triangulation. -/
theorem IsMaximalOuterplanar.isOuterplanarTriangulation [Finite V] {G : _root_.SimpleGraph V}
    (hG : G.IsMaximalOuterplanar) (hV : 3 ≤ Nat.card V) : IsOuterplanarTriangulation G :=
  isOuterplanarTriangulation_iff_ncard_edgeSet.mpr
    ⟨hG.isOuterplanar, hV, IsMaximalOuterplanar.ncard_edgeSet_add_three_eq hG (by omega)⟩

/-- Every finite maximal outerplanar simple graph on at least `3` vertices has a vertex of degree
`2`. -/
theorem IsMaximalOuterplanar.exists_degree_eq_two [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 3 ≤ Fintype.card V) :
    ∃ v : V, G.degree v = 2 := by
  classical
  have hV' : 3 ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using hV
  obtain ⟨e, hcyc, -, -, hear⟩ :=
    IsMaximalOuterplanar.exists_noncrossing_triangulation_enum hG hV'
  let n := Nat.card V
  let z : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hzl_adj : (G.comap e.toEmbedding).Adj z l := by
    have := hcyc l
    have hmod : (l.1 + 1) % n = 0 := by
      change ((n - 1) + 1) % n = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hl_next : (⟨(l.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = z := Fin.ext hmod
    rw [hl_next] at this
    exact this.symm
  obtain ⟨v₀, -, -, hv₀⟩ := hear (by change 0 + 2 ≤ n - 1; omega) hzl_adj
  refine ⟨e v₀, ?_⟩
  let H := G.comap e.toEmbedding
  let hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hdeg_iso : G.degree (e v₀) = H.degree v₀ := hiso.degree_eq v₀
  rw [hdeg_iso]
  have hdeg : (H.neighborSet v₀).ncard = H.degree v₀ := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset (H.neighborFinset v₀)]
    exact congrArg Set.ncard (H.coe_neighborFinset v₀).symm
  rw [← hdeg]
  exact hv₀

end TriangulationAndEuler

/-! ### 3. Degree-2 Neighborhood Triangles, Non-Adjacency, and Ear Deletion -/

section EarDeletion

variable {V : Type*}

/-- In a finite maximal outerplanar simple graph on at least `3` vertices, the two distinct
neighbors of any vertex of degree `2` are adjacent. -/
theorem IsMaximalOuterplanar.adj_of_degree_eq_two [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 3 ≤ Fintype.card V)
    {v u w : V} (hv : G.degree v = 2) (huv : G.Adj v u) (hwv : G.Adj v w) (huw : u ≠ w) :
    G.Adj u w := by
  classical
  have hV' : 3 ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using hV
  obtain ⟨e, hcyc, -, htri, -⟩ :=
    IsMaximalOuterplanar.exists_noncrossing_triangulation_enum hG hV'
  let n := Nat.card V
  have hn3 : 3 ≤ n := hV'
  let H := G.comap e.toEmbedding
  let hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  let i : Fin n := e.symm v
  have hdeg_iso : G.degree (e i) = H.degree i := hiso.degree_eq i
  have hi_deg : H.degree i = 2 := by
    rw [← hdeg_iso]
    change G.degree (e (e.symm v)) = 2
    rw [e.apply_symm_apply, hv]
  have hzl_adj : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
    have hstep := hcyc ⟨n - 1, by omega⟩
    have hmod : (n - 1 + 1) % n = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hl_next : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext hmod
    rw [hl_next] at hstep
    exact hstep.symm
  have hex_tri : ∃ a b : Fin n, a ≠ b ∧ H.Adj i a ∧ H.Adj i b ∧ H.Adj a b := by
    by_cases hi0 : i.1 = 0
    · obtain ⟨c, hc1, hc2, h0c, hcl⟩ :=
        htri (a := ⟨0, by omega⟩) (b := ⟨n - 1, by omega⟩)
          (by change 0 + 2 ≤ n - 1; omega) hzl_adj
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [← hi_eq] at h0c hzl_adj
      exact ⟨c, ⟨n - 1, by omega⟩, Fin.ne_of_lt hc2, h0c, hzl_adj, hcl⟩
    · by_cases hil : i.1 = n - 1
      · obtain ⟨c, hc1, hc2, h0c, hcl⟩ :=
          htri (a := ⟨0, by omega⟩) (b := ⟨n - 1, by omega⟩)
            (by change 0 + 2 ≤ n - 1; omega) hzl_adj
        have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hil
        rw [← hi_eq] at hzl_adj hcl
        exact ⟨⟨0, by omega⟩, c, Fin.ne_of_lt hc1, hzl_adj.symm, hcl.symm, h0c⟩
      · let P : Finset (Fin n × Fin n) :=
          Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < i.1 ∧ i.1 < p.2.1 ∧ H.Adj p.1 p.2
        have hP_ne : P.Nonempty := ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, by omega, hzl_adj⟩⟩
        obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ := P.exists_min_image (fun p ↦ p.2.1 - p.1.1) hP_ne
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hab_mem
        obtain ⟨c, hac, hcb, hHac, hHcb⟩ := htri (by omega) hab_mem.2.2
        have hci : c = i := by
          rcases lt_trichotomy c.1 i.1 with hci | hci | hic
          · exfalso
            have hcb_mem : (c, b) ∈ P := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hci, hab_mem.2.1, hHcb⟩
            have hle := hab_min (c, b) hcb_mem
            dsimp only at hle
            omega
          · exact Fin.ext hci
          · exfalso
            have hac_mem : (a, c) ∈ P := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hab_mem.1, hic, hHac⟩
            have hle := hab_min (a, c) hac_mem
            dsimp only at hle
            omega
        subst hci
        exact ⟨a, b, Fin.ne_of_lt (by omega), hHac.symm, hHcb, hab_mem.2.2⟩
  obtain ⟨a, b, hab_ne, hia, hib, hab⟩ := hex_tri
  have hN_eq : H.neighborFinset i = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxa | hxb
      · rw [hxa]; exact (mem_neighborFinset H i a).mpr hia
      · rw [hxb]; exact (mem_neighborFinset H i b).mpr hib
    · rw [card_neighborFinset_eq_degree, hi_deg, Finset.card_pair hab_ne]
  have hu_mem : e.symm u ∈ H.neighborFinset i := by
    rw [mem_neighborFinset]
    change G.Adj (e i) (e (e.symm u))
    change G.Adj (e (e.symm v)) (e (e.symm u))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact huv
  have hw_mem : e.symm w ∈ H.neighborFinset i := by
    rw [mem_neighborFinset]
    change G.Adj (e i) (e (e.symm w))
    change G.Adj (e (e.symm v)) (e (e.symm w))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hwv
  rw [hN_eq, Finset.mem_insert, Finset.mem_singleton] at hu_mem hw_mem
  have huw_symm : e.symm u ≠ e.symm w := fun h ↦ huw (e.symm.injective h)
  rcases hu_mem with hu_a | hu_b <;> rcases hw_mem with hw_a | hw_b
  · exact (huw_symm (hu_a.trans hw_a.symm)).elim
  · have hG_ab : G.Adj (e a) (e b) := hab
    rw [← hu_a, ← hw_b, e.apply_symm_apply, e.apply_symm_apply] at hG_ab
    exact hG_ab
  · have hG_ba : G.Adj (e b) (e a) := hab.symm
    rw [← hu_b, ← hw_a, e.apply_symm_apply, e.apply_symm_apply] at hG_ba
    exact hG_ba
  · exact (huw_symm (hu_b.trans hw_b.symm)).elim

/-- In a finite maximal outerplanar simple graph on at least `4` vertices, no two adjacent vertices
can both have degree `2`. -/
theorem IsMaximalOuterplanar.not_degree_eq_two_of_adj [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 4 ≤ Fintype.card V)
    {u w : V} (huw : G.Adj u w) : ¬ (G.degree u = 2 ∧ G.degree w = 2) := by
  classical
  rintro ⟨hu2, hw2⟩
  have hN_u : (G.neighborFinset u).card = 2 := by rw [card_neighborFinset_eq_degree, hu2]
  have hw_mem_u : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr huw
  have hsub_one : (G.neighborFinset u \ {w}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw_mem_u),
      Finset.card_singleton, hN_u]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsub_one
  have hx_mem : x ∈ G.neighborFinset u \ {w} := hx_eq ▸ Finset.mem_singleton_self x
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (Finset.mem_sdiff.mp hx_mem).1
  have hxw : x ≠ w := fun h ↦ (Finset.mem_sdiff.mp hx_mem).2 (Finset.mem_singleton.mpr h)
  have hxu : x ≠ u := hux.ne'
  have hwx : G.Adj w x :=
    IsMaximalOuterplanar.adj_of_degree_eq_two hG (by omega) hu2 huw hux hxw.symm
  have hNu_set : G.neighborFinset u = {w, x} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      by_cases hyw : y = w
      · simp [hyw]
      · have hy_sdiff : y ∈ G.neighborFinset u \ {w} := Finset.mem_sdiff.mpr ⟨hy, by simp [hyw]⟩
        rw [hx_eq, Finset.mem_singleton] at hy_sdiff
        simp [hy_sdiff]
    · rw [hN_u, Finset.card_pair hxw.symm]
  have hNw_set : G.neighborFinset w = {u, x} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyu | hyx
      · rw [hyu]; exact (mem_neighborFinset G w u).mpr huw.symm
      · rw [hyx]; exact (mem_neighborFinset G w x).mpr hwx
    · rw [card_neighborFinset_eq_degree, hw2, Finset.card_pair hxu.symm]
  have hex_z : ∃ z : V, z ≠ u ∧ z ≠ w ∧ z ≠ x := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset V) ⊆ {u, w, x} := fun y _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push Not at h
      exact h.2.2 (hnone y h.1 h.2.1)
    have hcard := (Finset.card_le_card hsub).trans Finset.card_le_three
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨z, hzu, hzw, hzx⟩ := hex_z
  have h2 : G.IsVertexConnected 2 :=
    IsMaximalOuterplanar.isVertexConnected_two hG
      (by simpa [Nat.card_eq_fintype_card] using (by omega : 3 ≤ Fintype.card V))
  obtain ⟨_, hdel⟩ := (isVertexConnected_two_iff_card G).mp h2
  obtain ⟨p⟩ := (hdel x).preconnected ⟨u, hxu.symm⟩ ⟨z, hzx⟩
  have hstay : ∀ {a b : ({x}ᶜ : Set V)}, (a.1 = u ∨ a.1 = w) →
      (G.induce ({x}ᶜ : Set V)).Walk a b → b.1 = u ∨ b.1 = w := by
    intro a b ha q
    induction q with
    | nil => exact ha
    | @cons a b c hab _ ih =>
      refine ih ?_
      have hadj : G.Adj a.1 b.1 := hab
      rcases ha with hau | haw
      · have hmem : b.1 ∈ G.neighborFinset u := (mem_neighborFinset G u b.1).mpr (hau ▸ hadj)
        rw [hNu_set, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hbw | hbx
        · exact Or.inr hbw
        · exact (b.2 hbx).elim
      · have hmem : b.1 ∈ G.neighborFinset w := (mem_neighborFinset G w b.1).mpr (haw ▸ hadj)
        rw [hNw_set, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hbu | hbx
        · exact Or.inl hbu
        · exact (b.2 hbx).elim
  rcases hstay (Or.inl rfl) p with hzu' | hzw'
  · exact hzu hzu'
  · exact hzw hzw'

private lemma card_edgeFinset_induce_compl_singleton_add_degree [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  have hsplit := G.edgeFinset.card_filter_add_card_filter_not (fun e : Sym2 V ↦ v ∉ e)
  have h1 : (G.edgeFinset.filter fun e : Sym2 V ↦ v ∉ e).card =
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, G.mem_edgeFinset]
      have he' := (G.induce ({v}ᶜ : Set V)).mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨he', ?_⟩
        intro hmem
        rcases Sym2.mem_map.mp hmem with ⟨y, -, hyEq⟩
        exact y.2 hyEq
    · intro e₁ _ e₂ _ hEq
      exact Sym2.map.injective Subtype.coe_injective hEq
    · intro e he
      rw [Finset.mem_filter, G.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hnot : ¬ (v = a ∨ v = b) := by simpa [Sym2.mem_iff] using he.2
        rw [not_or] at hnot
        refine ⟨s(⟨a, Ne.symm hnot.1⟩, ⟨b, Ne.symm hnot.2⟩),
          (G.induce ({v}ᶜ : Set V)).mem_edgeFinset.mpr he.1, rfl⟩
  have h2 : (G.edgeFinset.filter fun e : Sym2 V ↦ ¬ v ∉ e).card = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, G.mem_edgeFinset, not_not]
      exact ⟨(mem_neighborFinset G v u).mp hu, Sym2.mem_mk_left v u⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨-, hu₁v⟩
      · rfl
      · exact ((G.ne_of_adj ((mem_neighborFinset G v u₁).mp hu₁)) hu₁v.symm).elim
    · intro e he
      rw [Finset.mem_filter, G.mem_edgeFinset, not_not] at he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨b, (mem_neighborFinset G v b).mpr he.1, rfl⟩
        · exact ⟨a, (mem_neighborFinset G v a).mpr he.1.symm, Sym2.eq_swap⟩
  rw [← h1, ← h2]
  exact hsplit

/-- Deleting a vertex of degree `2` from a finite maximal outerplanar simple graph on at least `4`
vertices yields a maximal outerplanar induced subgraph. -/
theorem IsMaximalOuterplanar.induce_compl_singleton_of_degree_eq_two [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar)
    (hV : 4 ≤ Fintype.card V) {v : V} (hv : G.degree v = 2) :
    (G.induce ({v}ᶜ : Set V)).IsMaximalOuterplanar := by
  classical
  have hO' : (G.induce ({v}ᶜ : Set V)).IsOuterplanar := hG.isOuterplanar.induce _
  have hcardV' : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
    have hcard_eq : Fintype.card ({v}ᶜ : Set V) = Fintype.card {x : V // ¬ x = v} :=
      Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard_eq, Fintype.card_subtype_compl (fun x ↦ x = v)]
    have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hedge_G : G.edgeFinset.card + 3 = 2 * Fintype.card V :=
    IsMaximalOuterplanar.card_edgeFinset_add_three_eq hG (by omega)
  have hedge_split := card_edgeFinset_induce_compl_singleton_add_degree G v
  rw [hv] at hedge_split
  refine hO'.isMaximalOuterplanar_of_card_edgeFinset (by omega) ?_
  omega

end EarDeletion

/-! ### 4. Tokunaga's 4-Coloring Theorem -/

section TokunagaTheorem

private lemma exists_fin_four_ne_two (a b : Fin 4) : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
  have hsub : ({a, b} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
  have hlt : ({a, b} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_fin]; omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

private lemma exists_fin_four_ne_three (a b c : Fin 4) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  have hsub : ({a, b, c} : Finset (Fin 4)).card ≤ 3 := Finset.card_le_three
  have hlt : ({a, b, c} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_fin]; omega
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  exact ⟨d, hd.1, hd.2.1, hd.2.2⟩

private lemma degree_induce_compl_singleton_eq_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {v : V} {z : ({v}ᶜ : Set V)}
    [DecidableRel (G.induce ({v}ᶜ : Set V)).Adj] (hnadj : ¬ G.Adj v z.1) :
    (G.induce ({v}ᶜ : Set V)).degree z = G.degree z.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    exact (mem_neighborFinset G z.1 x.1).mpr ((mem_neighborFinset _ z x).mp hx)
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro y hy
    have hzy : G.Adj z.1 y := (mem_neighborFinset G z.1 y).mp hy
    have hyv : y ≠ v := fun h ↦ hnadj (h ▸ hzy.symm)
    exact ⟨⟨y, hyv⟩, (mem_neighborFinset _ z ⟨y, hyv⟩).mpr hzy, rfl⟩

private lemma extend_coloring_case_asymmetric {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar)
    (hV : 4 ≤ Fintype.card V) {v u w : V} (hv : G.degree v = 2)
    (hN_v : G.neighborFinset v = {u, w}) (huw : u ≠ w)
    (hG' : (G.induce ({v}ᶜ : Set V)).IsMaximalOuterplanar)
    (hcard' : 4 ≤ Fintype.card ({v}ᶜ : Set V))
    (c' : (G.induce ({v}ᶜ : Set V)).Coloring (Fin 4))
    (hIH : ∀ z : ({v}ᶜ : Set V), 3 ≤ (G.induce ({v}ᶜ : Set V)).degree z → ∀ a : Fin 4,
      c' z = a ∨ ∃ y : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).Adj y z ∧ c' y = a)
    {u' w' : ({v}ᶜ : Set V)} (hu'_val : u'.1 = u) (hw'_val : w'.1 = w)
    (hu'_deg : (G.induce ({v}ᶜ : Set V)).degree u' = 2)
    (hw'_deg : 3 ≤ (G.induce ({v}ᶜ : Set V)).degree w') :
    ∃ c : G.Coloring (Fin 4),
      ∀ z : V, 3 ≤ G.degree z → ∀ a : Fin 4, c z = a ∨ ∃ y : V, G.Adj y z ∧ c y = a := by
  classical
  let G' := G.induce ({v}ᶜ : Set V)
  have huv : G.Adj v u := (mem_neighborFinset G v u).mp (by simp [hN_v])
  have hwv : G.Adj v w := (mem_neighborFinset G v w).mp (by simp [hN_v])
  have huw_adj : G.Adj u w :=
    IsMaximalOuterplanar.adj_of_degree_eq_two hG (by omega) hv huv hwv huw
  have huw' : G'.Adj u' w' := by change G.Adj u'.1 w'.1; simpa [hu'_val, hw'_val] using huw_adj
  have hNu'_card : (G'.neighborFinset u').card = 2 := by
    rw [card_neighborFinset_eq_degree, hu'_deg]
  have hw'_mem : w' ∈ G'.neighborFinset u' := (mem_neighborFinset G' u' w').mpr huw'
  have hsdiff : (G'.neighborFinset u' \ {w'}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw'_mem),
      Finset.card_singleton, hNu'_card]
  obtain ⟨x', hx'_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hx'_mem : x' ∈ G'.neighborFinset u' \ {w'} := hx'_eq ▸ Finset.mem_singleton_self x'
  have hux' : G'.Adj u' x' := (mem_neighborFinset G' u' x').mp (Finset.mem_sdiff.mp hx'_mem).1
  have hxw' : x' ≠ w' := fun h ↦ (Finset.mem_sdiff.mp hx'_mem).2 (Finset.mem_singleton.mpr h)
  have hwx' : G'.Adj w' x' :=
    IsMaximalOuterplanar.adj_of_degree_eq_two hG' (by omega) hu'_deg huw' hux' hxw'.symm
  obtain ⟨a₀, ha₀_u, ha₀_w, ha₀_x⟩ := exists_fin_four_ne_three (c' u') (c' w') (c' x')
  let f : V → Fin 4 := fun z ↦ if hz : z = v then a₀ else c' ⟨z, hz⟩
  have hf_pos : f v = a₀ := dite_eq_left rfl
  have hf_neg : ∀ {z : V} (hz : z ≠ v), f z = c' ⟨z, hz⟩ := fun hz ↦ dite_eq_right hz
  have hf_valid : ∀ {p q : V}, G.Adj p q → f p ≠ f q := by
    intro p q hpq
    by_cases hpv : p = v
    · have hqv : q ≠ v := hpv ▸ hpq.ne'
      have hq_mem : q ∈ G.neighborFinset v := (mem_neighborFinset G v q).mpr (hpv ▸ hpq)
      rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hq_mem
      rw [hpv, hf_pos, hf_neg hqv]
      rcases hq_mem with hqu | hqw
      · have : (⟨q, hqv⟩ : ({v}ᶜ : Set V)) = u' := Subtype.ext (hqu.trans hu'_val.symm)
        rw [this]; exact ha₀_u
      · have : (⟨q, hqv⟩ : ({v}ᶜ : Set V)) = w' := Subtype.ext (hqw.trans hw'_val.symm)
        rw [this]; exact ha₀_w
    · by_cases hqv : q = v
      · have hp_mem : p ∈ G.neighborFinset v := (mem_neighborFinset G v p).mpr (hqv ▸ hpq.symm)
        rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hp_mem
        rw [hf_neg hpv, hqv, hf_pos]
        rcases hp_mem with hpu | hpw
        · have : (⟨p, hpv⟩ : ({v}ᶜ : Set V)) = u' := Subtype.ext (hpu.trans hu'_val.symm)
          rw [this]; exact ha₀_u.symm
        · have : (⟨p, hpv⟩ : ({v}ᶜ : Set V)) = w' := Subtype.ext (hpw.trans hw'_val.symm)
          rw [this]; exact ha₀_w.symm
      · rw [hf_neg hpv, hf_neg hqv]
        exact c'.valid hpq
  refine ⟨Coloring.mk f hf_valid, fun z hz a ↦ ?_⟩
  have hzv : z ≠ v := fun h ↦ by subst h; omega
  let z' : ({v}ᶜ : Set V) := ⟨z, hzv⟩
  by_cases hzu : z = u
  · have hz'_eq : (⟨z, hzv⟩ : ({v}ᶜ : Set V)) = u' := Subtype.ext (hzu.trans hu'_val.symm)
    have hf_u : f z = c' u' := by rw [hf_neg hzv, hz'_eq]
    have hf_w : f w = c' w' := by
      have hwv' : w ≠ v := hwv.ne'
      rw [hf_neg hwv', show (⟨w, hwv'⟩ : ({v}ᶜ : Set V)) = w' from Subtype.ext hw'_val.symm]
    have hf_x : f x'.1 = c' x' := by rw [hf_neg x'.2]
    have hf_v : f v = a₀ := hf_pos
    have hne_cw : c' u' ≠ c' w' := c'.valid huw'
    have hne_cx : c' u' ≠ c' x' := c'.valid hux'
    have hne_wx : c' w' ≠ c' x' := c'.valid hwx'
    have hfin4 : ({c' u', c' w', c' x', a₀} : Finset (Fin 4)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · decide
      · simp [ha₀_x.symm]
      · simp [hne_wx, ha₀_w.symm]
      · simp [hne_cw, hne_cx, ha₀_u.symm]
    have ha_mem : a ∈ ({c' u', c' w', c' x', a₀} : Finset (Fin 4)) := by
      rw [hfin4]; exact Finset.mem_univ a
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases ha_mem with rfl | rfl | rfl | rfl
    · exact Or.inl hf_u
    · exact Or.inr ⟨w, by rw [hzu]; exact huw_adj.symm, hf_w⟩
    · exact Or.inr ⟨x'.1, by rw [hzu, ← hu'_val]; exact hux'.symm, hf_x⟩
    · exact Or.inr ⟨v, by rw [hzu]; exact huv, hf_v⟩
  · have hdeg' : 3 ≤ G'.degree z' := by
      by_cases hzw : z = w
      · have hz'_eq : z' = w' := Subtype.ext (hzw.trans hw'_val.symm)
        rwa [hz'_eq]
      · have hnadj : ¬ G.Adj v z := fun hadj ↦ by
          have hz_mem : z ∈ G.neighborFinset v := (mem_neighborFinset G v z).mpr hadj
          rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with h1 | h2 <;> contradiction
        rwa [degree_induce_compl_singleton_eq_of_not_adj hnadj]
    rcases hIH z' hdeg' a with hcz | ⟨y', hyz', hcy⟩
    · exact Or.inl (by change f z = a; rw [hf_neg hzv]; exact hcz)
    · exact Or.inr ⟨y'.1, hyz', by change f y'.1 = a; rw [hf_neg y'.2]; exact hcy⟩

private lemma exists_fourColoring_closedNeighborhoodRainbow_of_card :
    ∀ (n : ℕ) {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ {G : _root_.SimpleGraph V} [DecidableRel G.Adj], G.IsMaximalOuterplanar →
        ∃ c : G.Coloring (Fin 4),
          ∀ v : V, 3 ≤ G.degree v → ∀ a : Fin 4, c v = a ∨ ∃ u : V, G.Adj u v ∧ c u = a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G _ hG
    classical
    by_cases hle3 : n ≤ 3
    · let f : V ↪ Fin 4 :=
        (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb (by omega))
      refine ⟨Coloring.mk f (fun huv ↦ f.injective.ne (G.ne_of_adj huv)), fun v hv ↦ ?_⟩
      exfalso
      have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
      omega
    · have h4le : 4 ≤ Fintype.card V := by omega
      obtain ⟨v, hv⟩ := IsMaximalOuterplanar.exists_degree_eq_two hG (by omega)
      have hN_card : (G.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree, hv]
      obtain ⟨u, w, huw, hN_v⟩ := Finset.card_eq_two.mp hN_card
      have huv : G.Adj v u := (mem_neighborFinset G v u).mp (by simp [hN_v])
      have hwv : G.Adj v w := (mem_neighborFinset G v w).mp (by simp [hN_v])
      have huw_adj : G.Adj u w :=
        IsMaximalOuterplanar.adj_of_degree_eq_two hG (by omega) hv huv hwv huw
      let V' := ({v}ᶜ : Set V)
      let G' := G.induce V'
      have hcardV' : Fintype.card V' + 1 = Fintype.card V := by
        have hcard_eq : Fintype.card V' = Fintype.card {x : V // ¬ x = v} :=
          Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [hcard_eq, Fintype.card_subtype_compl (fun x ↦ x = v)]
        have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      have hG' : G'.IsMaximalOuterplanar :=
        IsMaximalOuterplanar.induce_compl_singleton_of_degree_eq_two hG (by omega) hv
      obtain ⟨c', hIH⟩ := ih (n - 1) (by omega) (by omega) hG'
      let u' : V' := ⟨u, huv.ne'⟩
      let w' : V' := ⟨w, hwv.ne'⟩
      have huw' : G'.Adj u' w' := huw_adj
      by_cases hboth : 3 ≤ G'.degree u' ∧ 3 ≤ G'.degree w'
      · obtain ⟨a₀, ha₀_u, ha₀_w⟩ := exists_fin_four_ne_two (c' u') (c' w')
        let f : V → Fin 4 := fun z ↦ if hz : z = v then a₀ else c' ⟨z, hz⟩
        have hf_pos : f v = a₀ := dite_eq_left rfl
        have hf_neg : ∀ {z : V} (hz : z ≠ v), f z = c' ⟨z, hz⟩ := fun hz ↦ dite_eq_right hz
        have hf_valid : ∀ {p q : V}, G.Adj p q → f p ≠ f q := by
          intro p q hpq
          by_cases hpv : p = v
          · have hqv : q ≠ v := hpv ▸ hpq.ne'
            have hq_mem : q ∈ G.neighborFinset v := (mem_neighborFinset G v q).mpr (hpv ▸ hpq)
            rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hq_mem
            rw [hpv, hf_pos, hf_neg hqv]
            rcases hq_mem with hqu | hqw
            · have : (⟨q, hqv⟩ : V') = u' := Subtype.ext hqu
              rw [this]; exact ha₀_u
            · have : (⟨q, hqv⟩ : V') = w' := Subtype.ext hqw
              rw [this]; exact ha₀_w
          · by_cases hqv : q = v
            · have hp_mem : p ∈ G.neighborFinset v :=
                (mem_neighborFinset G v p).mpr (hqv ▸ hpq.symm)
              rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hp_mem
              rw [hf_neg hpv, hqv, hf_pos]
              rcases hp_mem with hpu | hpw
              · have : (⟨p, hpv⟩ : V') = u' := Subtype.ext hpu
                rw [this]; exact ha₀_u.symm
              · have : (⟨p, hpv⟩ : V') = w' := Subtype.ext hpw
                rw [this]; exact ha₀_w.symm
            · rw [hf_neg hpv, hf_neg hqv]
              exact c'.valid hpq
        refine ⟨Coloring.mk f hf_valid, fun z hz a ↦ ?_⟩
        have hzv : z ≠ v := fun h ↦ by subst h; omega
        let z' : V' := ⟨z, hzv⟩
        have hdeg' : 3 ≤ G'.degree z' := by
          by_cases hzu : z = u
          · have : z' = u' := Subtype.ext hzu; rw [this]; exact hboth.1
          · by_cases hzw : z = w
            · have : z' = w' := Subtype.ext hzw; rw [this]; exact hboth.2
            · have hnadj : ¬ G.Adj v z := fun hadj ↦ by
                have hz_mem : z ∈ G.neighborFinset v := (mem_neighborFinset G v z).mpr hadj
                rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hz_mem
                rcases hz_mem with h1 | h2 <;> contradiction
              rwa [degree_induce_compl_singleton_eq_of_not_adj hnadj]
        rcases hIH z' hdeg' a with hcz | ⟨y', hyz', hcy⟩
        · exact Or.inl (by change f z = a; rw [hf_neg hzv]; exact hcz)
        · exact Or.inr ⟨y'.1, hyz', by change f y'.1 = a; rw [hf_neg y'.2]; exact hcy⟩
      · by_cases hn4 : n - 1 = 3
        · have hcardV'_eq : Fintype.card V' = 3 := by omega
          have htop' : G' = ⊤ :=
            (isMaximalOuterplanar_iff_eq_top_of_card_le_three (by omega)).mp hG'
          have hV'_sub : ({u', w'} : Finset V').card < (Finset.univ : Finset V').card := by
            rw [Finset.card_univ, hcardV'_eq]
            exact lt_of_le_of_lt Finset.card_le_two (by decide)
          obtain ⟨x', _, hx'_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hV'_sub
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'_not
          have hux' : G'.Adj u' x' := by rw [htop']; exact Ne.symm hx'_not.1
          have hwx' : G'.Adj w' x' := by rw [htop']; exact Ne.symm hx'_not.2
          obtain ⟨a₀, ha₀_u, ha₀_w, ha₀_x⟩ := exists_fin_four_ne_three (c' u') (c' w') (c' x')
          let f : V → Fin 4 := fun z ↦ if hz : z = v then a₀ else c' ⟨z, hz⟩
          have hf_pos : f v = a₀ := dite_eq_left rfl
          have hf_neg : ∀ {z : V} (hz : z ≠ v), f z = c' ⟨z, hz⟩ := fun hz ↦ dite_eq_right hz
          have hf_valid : ∀ {p q : V}, G.Adj p q → f p ≠ f q := by
            intro p q hpq
            by_cases hpv : p = v
            · have hqv : q ≠ v := hpv ▸ hpq.ne'
              have hq_mem : q ∈ G.neighborFinset v := (mem_neighborFinset G v q).mpr (hpv ▸ hpq)
              rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hq_mem
              rw [hpv, hf_pos, hf_neg hqv]
              rcases hq_mem with hqu | hqw
              · have : (⟨q, hqv⟩ : V') = u' := Subtype.ext hqu
                rw [this]; exact ha₀_u
              · have : (⟨q, hqv⟩ : V') = w' := Subtype.ext hqw
                rw [this]; exact ha₀_w
            · by_cases hqv : q = v
              · have hp_mem : p ∈ G.neighborFinset v :=
                  (mem_neighborFinset G v p).mpr (hqv ▸ hpq.symm)
                rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hp_mem
                rw [hf_neg hpv, hqv, hf_pos]
                rcases hp_mem with hpu | hpw
                · have : (⟨p, hpv⟩ : V') = u' := Subtype.ext hpu
                  rw [this]; exact ha₀_u.symm
                · have : (⟨p, hpv⟩ : V') = w' := Subtype.ext hpw
                  rw [this]; exact ha₀_w.symm
              · rw [hf_neg hpv, hf_neg hqv]
                exact c'.valid hpq
          refine ⟨Coloring.mk f hf_valid, fun z hz a ↦ ?_⟩
          have hzv : z ≠ v := fun h ↦ by subst h; omega
          let z' : V' := ⟨z, hzv⟩
          have hzx' : z' ≠ x' := by
            intro hzx'_eq
            have hzx_u : x'.1 ≠ u := fun h ↦ hx'_not.1 (Subtype.ext h)
            have hzx_w : x'.1 ≠ w := fun h ↦ hx'_not.2 (Subtype.ext h)
            have hnadj : ¬ G.Adj v x'.1 := fun hadj ↦ by
              have hmem : x'.1 ∈ G.neighborFinset v := (mem_neighborFinset G v x'.1).mpr hadj
              rw [hN_v, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2 <;> contradiction
            have hdeg_x : G.degree x'.1 = G'.degree x' :=
              (degree_induce_compl_singleton_eq_of_not_adj hnadj).symm
            have hlt_x : G'.degree x' < Fintype.card V' := G'.degree_lt_card_verts x'
            have hx_deg3 : 3 ≤ G.degree x'.1 := by
              rw [← congrArg Subtype.val hzx'_eq]
              exact hz
            omega
          have hfin4 : ({c' u', c' w', c' x', a₀} : Finset (Fin 4)) = Finset.univ := by
            refine Finset.eq_univ_of_card _ ?_
            have hne_uw : c' u' ≠ c' w' := c'.valid huw'
            have hne_ux : c' u' ≠ c' x' := c'.valid hux'
            have hne_wx : c' w' ≠ c' x' := c'.valid hwx'
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · decide
            · simp [ha₀_x.symm]
            · simp [hne_wx, ha₀_w.symm]
            · simp [hne_uw, hne_ux, ha₀_u.symm]
          have ha_mem : a ∈ ({c' u', c' w', c' x', a₀} : Finset (Fin 4)) := by
            rw [hfin4]; exact Finset.mem_univ a
          have hz_cases : z = u ∨ z = w := by
            have hsub : (Finset.univ : Finset V') ⊆ {u', w', x'} := fun y _ ↦ by
              by_contra hny
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hny
              have h4 : ({u', w', x', y} : Finset V').card ≤ Fintype.card V' :=
                Finset.card_le_univ _
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton] at h4
              · omega
              · simp only [Finset.mem_singleton]; exact Ne.symm hny.2.2
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨Ne.symm hx'_not.2, Ne.symm hny.2.1⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h ↦ huw (congrArg Subtype.val h), Ne.symm hx'_not.1, Ne.symm hny.1⟩
            have hz_in : z' ∈ ({u', w', x'} : Finset V') := hsub (Finset.mem_univ z')
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
            rcases hz_in with h1 | h2 | h3
            · exact Or.inl (congrArg Subtype.val h1)
            · exact Or.inr (congrArg Subtype.val h2)
            · exact (hzx' h3).elim
          have hf_u : f u = c' u' := hf_neg huv.ne'
          have hf_w : f w = c' w' := hf_neg hwv.ne'
          have hf_x : f x'.1 = c' x' := hf_neg x'.2
          have hf_v : f v = a₀ := hf_pos
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases hz_cases with rfl | rfl
          · rcases ha_mem with rfl | rfl | rfl | rfl
            · exact Or.inl hf_u
            · exact Or.inr ⟨w, huw_adj.symm, hf_w⟩
            · exact Or.inr ⟨x'.1, hux'.symm, hf_x⟩
            · exact Or.inr ⟨v, huv, hf_v⟩
          · rcases ha_mem with rfl | rfl | rfl | rfl
            · exact Or.inr ⟨u, huw_adj, hf_u⟩
            · exact Or.inl hf_w
            · exact Or.inr ⟨x'.1, hwx'.symm, hf_x⟩
            · exact Or.inr ⟨v, hwv, hf_v⟩
        · have hcard4' : 4 ≤ Fintype.card V' := by omega
          have h2u : 2 ≤ G'.degree u' := IsMaximalOuterplanar.two_le_degree hG' (by omega) u'
          have h2w : 2 ≤ G'.degree w' := IsMaximalOuterplanar.two_le_degree hG' (by omega) w'
          have hnot_both : ¬ (G'.degree u' = 2 ∧ G'.degree w' = 2) :=
            IsMaximalOuterplanar.not_degree_eq_two_of_adj hG' hcard4' huw'
          push Not at hboth
          by_cases hu_deg2 : G'.degree u' = 2
          · have hw_deg3 : 3 ≤ G'.degree w' := by
              have : G'.degree w' ≠ 2 := fun hw2 ↦ hnot_both ⟨hu_deg2, hw2⟩
              omega
            exact extend_coloring_case_asymmetric hG h4le hv hN_v huw hG' hcard4' c' hIH
              rfl rfl hu_deg2 hw_deg3
          · have hu_deg3 : 3 ≤ G'.degree u' := by omega
            have hw_deg2 : G'.degree w' = 2 := by
              have : G'.degree w' < 3 := hboth hu_deg3
              omega
            have hN_v' : G.neighborFinset v = {w, u} := by rw [hN_v, Finset.pair_comm]
            exact extend_coloring_case_asymmetric hG h4le hv hN_v' huw.symm hG' hcard4' c' hIH
              rfl rfl hw_deg2 hu_deg3

/-- **Tokunaga's $4$-Coloring Theorem**: every finite maximal outerplanar simple graph `G` admits
a proper $4$-coloring `c : G.Coloring (Fin 4)` such that for every vertex `v` of degree at least
`3`, all four colors of `Fin 4` appear in the closed neighborhood `N_G[v]`. -/
theorem IsMaximalOuterplanar.exists_fourColoring_closedNeighborhoodRainbow {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) :
    ∃ c : G.Coloring (Fin 4),
      ∀ v : V, 3 ≤ G.degree v → ∀ a : Fin 4, c v = a ∨ ∃ u : V, G.Adj u v ∧ c u = a :=
  exists_fourColoring_closedNeighborhoodRainbow_of_card (Fintype.card V) rfl hG

end TokunagaTheorem

/-! ### 5. Concrete Benchmarks and Boundary Sharpness -/

section ConcreteBenchmarks

/-- The diamond graph $K_4 - e$ on `Fin 4`, consisting of the outer $4$-cycle `0 - 1 - 2 - 3 - 0`
together with the chord `s(0, 2)`. -/
@[expose] def diamondGraph4 : _root_.SimpleGraph (Fin 4) :=
  cycleGraph 4 ⊔ _root_.SimpleGraph.fromEdgeSet {s(0, 2)}

/-- Definitional expansion of `PaperLib.SimpleGraph.diamondGraph4`. -/
theorem diamondGraph4_def :
    diamondGraph4 = cycleGraph 4 ⊔ _root_.SimpleGraph.fromEdgeSet {s(0, 2)} := rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.diamondGraph4`. -/
@[simp, grind =]
theorem diamondGraph4_adj (u v : Fin 4) :
    diamondGraph4.Adj u v ↔
      (cycleGraph 4).Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [diamondGraph4_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨hmem, -⟩)
    · exact Or.inl h
    · rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨h1, h2⟩, by simp [h1, h2]⟩
    · exact Or.inr ⟨Or.inr ⟨h1, h2⟩, by simp [h1, h2]⟩

/-- Decidability of adjacency in `PaperLib.SimpleGraph.diamondGraph4`. -/
instance instDecidableRelDiamondGraph4Adj : DecidableRel diamondGraph4.Adj :=
  fun u v ↦ decidable_of_iff' _ (diamondGraph4_adj u v)

private lemma cycleGraph_adj_fin4 {u v : Fin 4} (h : (cycleGraph 4).Adj u v) :
    (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0)) := by
  fin_cases u <;> fin_cases v <;> revert h <;> rw [cycleGraph_adj] <;> decide

/-- The diamond graph `PaperLib.SimpleGraph.diamondGraph4` is maximal outerplanar, has vertices `0`
and `2` of degree `3`, and admits the explicit closed-neighborhood-rainbow proper $4$-coloring
`id : Fin 4 → Fin 4`. -/
theorem diamondGraph4_isMaximalOuterplanar_and_rainbow :
    diamondGraph4.IsMaximalOuterplanar ∧
    diamondGraph4.degree 0 = 3 ∧
    diamondGraph4.degree 2 = 3 ∧
    ∃ c : diamondGraph4.Coloring (Fin 4),
      ∀ v : Fin 4, 3 ≤ diamondGraph4.degree v →
        ∀ a : Fin 4, c v = a ∨ ∃ u : Fin 4, diamondGraph4.Adj u v ∧ c u = a := by
  have hnc_real : diamondGraph4.IsNoncrossingOrdering (fun i : Fin 4 ↦ (i.1 : ℝ)) := by
    refine ⟨fun i j h ↦ Fin.ext (Nat.cast_injective h), ?_⟩
    intro a b c d hab hcd _ _ hcross
    have h1 : a.1 < c.1 ∧ c.1 < b.1 ∧ b.1 < d.1 :=
      ⟨Nat.cast_lt.mp hcross.1, Nat.cast_lt.mp hcross.2.1, Nat.cast_lt.mp hcross.2.2⟩
    have hc_eq : c.1 = 1 ∧ a.1 = 0 ∧ b.1 = 2 ∧ d.1 = 3 := by omega
    rw [diamondGraph4_adj] at hcd
    rcases hcd with hcd_cyc | ⟨hc0, -⟩ | ⟨hc2, -⟩
    · have := cycleGraph_adj_fin4 hcd_cyc; omega
    · omega
    · omega
  have hmax : diamondGraph4.IsMaximalOuterplanar :=
    hnc_real.isOuterplanar.isMaximalOuterplanar_of_card_edgeFinset (by decide) (by decide)
  refine ⟨hmax, by decide, by decide,
    Coloring.mk id (fun huv ↦ diamondGraph4.ne_of_adj huv), by decide⟩

/-- The triangulated hexagon $T_6$ on `Fin 6`, consisting of the outer $6$-cycle
`0 - 1 - 2 - 3 - 4 - 5 - 0` together with the internal triangle chords `s(0, 2)`, `s(2, 4)`, and
`s(4, 0)`. -/
@[expose] def triangulatedHexagon6 : _root_.SimpleGraph (Fin 6) :=
  cycleGraph 6 ⊔ _root_.SimpleGraph.fromEdgeSet {s(0, 2), s(2, 4), s(4, 0)}

/-- Definitional expansion of `PaperLib.SimpleGraph.triangulatedHexagon6`. -/
theorem triangulatedHexagon6_def :
    triangulatedHexagon6 =
      cycleGraph 6 ⊔ _root_.SimpleGraph.fromEdgeSet {s(0, 2), s(2, 4), s(4, 0)} := rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.triangulatedHexagon6`. -/
@[simp, grind =]
theorem triangulatedHexagon6_adj (u v : Fin 6) :
    triangulatedHexagon6.Adj u v ↔
      (cycleGraph 6).Adj u v ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) := by
  rw [triangulatedHexagon6_def, sup_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [Sym2.eq_iff]
  constructor
  · rintro (h | ⟨hmem, -⟩)
    · exact Or.inl h
    · rcases hmem with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))))
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl (Or.inl ⟨h1, h2⟩), by simp [h1, h2]⟩
    · exact Or.inr ⟨Or.inl (Or.inr ⟨h1, h2⟩), by simp [h1, h2]⟩
    · exact Or.inr ⟨Or.inr (Or.inl (Or.inl ⟨h1, h2⟩)), by simp [h1, h2]⟩
    · exact Or.inr ⟨Or.inr (Or.inl (Or.inr ⟨h1, h2⟩)), by simp [h1, h2]⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)), by simp [h1, h2]⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)), by simp [h1, h2]⟩

/-- Decidability of adjacency in `PaperLib.SimpleGraph.triangulatedHexagon6`. -/
instance instDecidableRelTriangulatedHexagon6Adj : DecidableRel triangulatedHexagon6.Adj :=
  fun u v ↦ decidable_of_iff' _ (triangulatedHexagon6_adj u v)

private def hexagonColoringFun : Fin 6 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 3
  | 4 => 2
  | 5 => 3

private lemma hexagonColoringFun_valid {u v : Fin 6} (h : triangulatedHexagon6.Adj u v) :
    hexagonColoringFun u ≠ hexagonColoringFun v := by
  revert u v h
  decide

private lemma hexagonColoringFun_rainbow :
    ∀ v : Fin 6, 3 ≤ triangulatedHexagon6.degree v →
      ∀ a : Fin 4, hexagonColoringFun v = a ∨
        ∃ u : Fin 6, triangulatedHexagon6.Adj u v ∧ hexagonColoringFun u = a := by
  decide

private lemma cycleGraph_adj_fin6 {u v : Fin 6} (h : (cycleGraph 6).Adj u v) :
    u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = 5) ∨ (u.1 = 5 ∧ v.1 = 0) := by
  fin_cases u <;> fin_cases v <;> revert h <;> rw [cycleGraph_adj] <;> decide

private lemma triangulatedHexagon6_edge_cases {u v : Fin 6} (h : triangulatedHexagon6.Adj u v)
    (hlt : u.1 < v.1) :
    u.1 + 1 = v.1 ∨ (u.1 = 0 ∧ v.1 = 5) ∨ (u.1 = 0 ∧ v.1 = 2) ∨
      (u.1 = 2 ∧ v.1 = 4) ∨ (u.1 = 0 ∧ v.1 = 4) := by
  rw [triangulatedHexagon6_adj] at h
  rcases h with hc | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases cycleGraph_adj_fin6 hc with h1 | h2 | h3 | h4 <;> omega
  · exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩))
  · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)))
  · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
  · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)))

/-- The triangulated hexagon `PaperLib.SimpleGraph.triangulatedHexagon6` is maximal outerplanar,
has vertices `0`, `2`, `4` of degree `4 ≥ 3`, and admits an explicit closed-neighborhood-rainbow
proper $4$-coloring. -/
theorem triangulatedHexagon6_isMaximalOuterplanar_and_rainbow :
    triangulatedHexagon6.IsMaximalOuterplanar ∧
    triangulatedHexagon6.degree 0 = 4 ∧
    triangulatedHexagon6.degree 2 = 4 ∧
    triangulatedHexagon6.degree 4 = 4 ∧
    ∃ c : triangulatedHexagon6.Coloring (Fin 4),
      ∀ v : Fin 6, 3 ≤ triangulatedHexagon6.degree v →
        ∀ a : Fin 4, c v = a ∨ ∃ u : Fin 6, triangulatedHexagon6.Adj u v ∧ c u = a := by
  have hnc_real : triangulatedHexagon6.IsNoncrossingOrdering (fun i : Fin 6 ↦ (i.1 : ℝ)) := by
    refine ⟨fun i j h ↦ Fin.ext (Nat.cast_injective h), ?_⟩
    intro a b c d hab hcd hab_lt hcd_lt hcross
    have ha_lt_b : a.1 < b.1 := Nat.cast_lt.mp hab_lt
    have hc_lt_d : c.1 < d.1 := Nat.cast_lt.mp hcd_lt
    have h1 : a.1 < c.1 ∧ c.1 < b.1 ∧ b.1 < d.1 :=
      ⟨Nat.cast_lt.mp hcross.1, Nat.cast_lt.mp hcross.2.1, Nat.cast_lt.mp hcross.2.2⟩
    rcases triangulatedHexagon6_edge_cases hab ha_lt_b with h_step | ⟨_, hb5⟩ | ⟨ha0, hb2⟩ |
        ⟨ha2, hb4⟩ | ⟨ha0, hb4⟩
    · omega
    · omega
    · have hc1 : c.1 = 1 := by omega
      rcases triangulatedHexagon6_edge_cases hcd hc_lt_d with h_step2 | _ | _ | _ | _ <;> omega
    · have hc3 : c.1 = 3 := by omega
      have hd5 : d.1 = 5 := by omega
      rcases triangulatedHexagon6_edge_cases hcd hc_lt_d with h_step2 | _ | _ | _ | _ <;> omega
    · have hd5 : d.1 = 5 := by omega
      rcases triangulatedHexagon6_edge_cases hcd hc_lt_d with h_step2 | _ | _ | _ | _ <;> omega
  have hmax : triangulatedHexagon6.IsMaximalOuterplanar :=
    hnc_real.isOuterplanar.isMaximalOuterplanar_of_card_edgeFinset (by decide) (by decide)
  refine ⟨hmax, by decide, by decide, by decide,
    Coloring.mk hexagonColoringFun hexagonColoringFun_valid, hexagonColoringFun_rainbow⟩

/-- **Sharpness of the `3 ≤ degree` threshold**: $K_3$ (`completeGraph (Fin 3)`) is maximal
outerplanar with every vertex of degree `2 < 3`, and no $4$-coloring of $K_3$ can realize all four
colors in any vertex's closed neighborhood. -/
theorem not_exists_rainbow_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsMaximalOuterplanar ∧
    (∀ v : Fin 3, (completeGraph (Fin 3)).degree v = 2) ∧
    ∀ (c : (completeGraph (Fin 3)).Coloring (Fin 4)) (v : Fin 3),
      ∃ a : Fin 4, c v ≠ a ∧ ∀ u : Fin 3, (completeGraph (Fin 3)).Adj u v → c u ≠ a := by
  refine ⟨isMaximalOuterplanar_completeGraph_fin_three, fun v ↦ by fin_cases v <;> decide, ?_⟩
  intro c v
  have hlt : (Finset.univ.image c).card < (Finset.univ : Finset (Fin 4)).card := by
    calc (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by decide
      _ < 4 := by decide
      _ = (Finset.univ : Finset (Fin 4)).card := by decide
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at ha
  exact ⟨a, ha v, fun u _ ↦ ha u⟩

/-- **Failure outside maximal outerplanarity**: $K_4$ (`completeGraph (Fin 4)`) is not maximal
outerplanar, and $K_5$ (`completeGraph (Fin 5)`) admits no proper $4$-coloring. -/
theorem not_isMaximalOuterplanar_fin_four_and_not_colorable_four_fin_five :
    ¬ (completeGraph (Fin 4)).IsMaximalOuterplanar ∧ ¬ (completeGraph (Fin 5)).Colorable 4 := by
  refine ⟨not_isMaximalOuterplanar_completeGraph_fin4, ?_⟩
  rintro ⟨c⟩
  have hinj : Injective c := c.injective_comp_of_pairwise_adj id fun _ _ h ↦ h
  have hle := Fintype.card_le_of_injective c hinj
  simp at hle

end ConcreteBenchmarks

end PaperLib.SimpleGraph
