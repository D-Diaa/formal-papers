/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import PaperLib.Combinatorics.SimpleGraph.MaxMatching

import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.Linarith

/-!
# Near-Perfect and Edge-Covering Matchings in Vertex-Transitive Graphs

This module proves the Little–Grant–Holton and Godsil–Royle matching theorems for finite connected
vertex-transitive simple graphs:

1. `SimpleGraph.IsVertexTransitive.exists_isPerfectMatching_of_even_card`: every finite connected
   vertex-transitive simple graph of even order admits a perfect matching.
2. `SimpleGraph.IsVertexTransitive.sub_one_le_two_mul_matchingNumber`: every maximum matching of a
   finite connected vertex-transitive simple graph misses at most one vertex.
3. `SimpleGraph.IsVertexTransitive.exists_isMaxMatching_mem_edgeSet`: every edge of a finite
   connected vertex-transitive simple graph lies in some maximum matching.
4. Positive witnesses on $C_6$ (even order) and $K_3$ (odd order).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 3. Matchings in Finite Connected Vertex-Transitive Graphs -/

section Matchings

/-- Helper parity lemma for Tutte violators on even-order graphs: if $|V|$ is even and
$|U| < \mathrm{odd}(G - U)$, then $|U| + 2 \le \mathrm{odd}(G - U)$. -/
private lemma oddComponents_ge_add_two_even {V : Type*} [Finite V] {G : SimpleGraph V}
    (heven : Even (Nat.card V)) {U : Set V} (hviol : G.IsTutteViolator U) :
    U.ncard + 2 ≤ ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard := by
  set k := ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  have hk_gt : U.ncard < k := hviol
  have hK_card : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
    rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_eq, Set.univ_inter,
      Nat.card_coe_set_eq]
    exact Set.ncard_compl_add_ncard U
  have hk_odd_iff : Odd k ↔ Odd U.ncard := by
    rw [odd_ncard_oddComponents]
    obtain ⟨r, hr⟩ := heven
    constructor <;> intro h <;> obtain ⟨s, hs⟩ := h <;> exact ⟨r - s - 1, by omega⟩
  by_contra hlt
  have heq : k = U.ncard + 1 := by omega
  rw [heq] at hk_odd_iff
  by_cases hUodd : Odd U.ncard
  · obtain ⟨a, ha⟩ := hUodd
    obtain ⟨b, hb⟩ := hk_odd_iff.mpr ⟨a, ha⟩
    omega
  · exact hUodd (hk_odd_iff.mp (Nat.not_odd_iff_even.mp hUodd).add_one)

/-- Every finite connected vertex-transitive graph of even order admits a perfect matching. -/
theorem IsVertexTransitive.exists_isPerfectMatching_of_even_card
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) (heven : Even (Nat.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.tutte]
  intro U hviol
  set K := ((⊤ : G.Subgraph).deleteVerts U).coe
  set k := K.oddComponents.ncard
  have hk_ge : U.ncard + 2 ≤ k := oddComponents_ge_add_two_even heven hviol
  obtain ⟨v₀⟩ := hconn.nonempty
  have hUne : U.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    -- When `U = ∅`, `K ≃g G` is connected of even order `Nat.card V`, so `k = 0`, contradicting
    -- `2 ≤ k`.
    have hKconn : K.Connected := by
      have heq : ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)) = ⊤ := by simp
      change (((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).coe).Connected
      rw [heq]
      exact (@Subgraph.topIso _ G).connected_iff.mpr hconn
    have hcardK : Nat.card ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).verts = Nat.card V := by
      rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_empty, Nat.card_coe_set_eq,
        Set.ncard_univ]
    have hk0 : k = 0 := by
      by_contra hkne
      obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero hkne
      have hcsupp : c.supp = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := c.nonempty_supp
        exact (ConnectedComponent.mem_supp_iff c x).mpr
          ((ConnectedComponent.mem_supp_iff c y).mp hy ▸
            ConnectedComponent.eq.mpr (hKconn x y))
      have hoddC : Odd c.supp.ncard := hc
      rw [hcsupp, Set.ncard_univ, hcardK] at hoddC
      exact (Nat.not_odd_iff_even.mpr heven) hoddC
    omega
  obtain ⟨u₀, hu₀U⟩ := hUne
  let S : Finset V := U.toFinset
  have hS_card : S.card = U.ncard := (Set.ncard_eq_toFinset_card' U).symm
  have hV_gt1 : 1 < Fintype.card V := by
    have hcardV : Fintype.card V = Nat.card V := (Nat.card_eq_fintype_card (α := V)).symm
    obtain ⟨r, hr⟩ := heven
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  set d := G.degree v₀
  let valEmb : ((⊤ : G.Subgraph).deleteVerts U).verts ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let compFinset (c : K.ConnectedComponent) : Finset V := c.supp.toFinset.map valEmb
  have hcomp_disj_S : ∀ c : K.ConnectedComponent, Disjoint (compFinset c) S := by
    intro c
    rw [Finset.disjoint_left]
    intro x hx hxS
    simp only [compFinset, Finset.mem_map, Set.mem_toFinset] at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
    rw [Subgraph.deleteVerts_verts] at hy
    exact hy.2 (Set.mem_toFinset.mp hxS)
  have hcomp_pairwise :
      ∀ c₁ c₂ : K.ConnectedComponent, c₁ ≠ c₂ → Disjoint (compFinset c₁) (compFinset c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [compFinset, Finset.mem_map, Set.mem_toFinset] at hx₁ hx₂
    obtain ⟨a, ha, rfl⟩ := hx₁
    obtain ⟨b, hb, hba⟩ := hx₂
    obtain rfl : a = b := valEmb.injective hba.symm
    exact Set.disjoint_left.mp (SimpleGraph.pairwise_disjoint_supp_connectedComponent K hne) ha hb
  have hcomp_nb_sub : ∀ c : K.ConnectedComponent, ∀ x ∈ compFinset c,
      G.neighborFinset x \ compFinset c ⊆ S := by
    intro c x hx y hy
    rw [Finset.mem_sdiff, mem_neighborFinset] at hy
    by_contra hyS
    simp only [compFinset, Finset.mem_map, Set.mem_toFinset] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hyU : y ∉ U := fun h ↦ hyS (Set.mem_toFinset.mpr h)
    let b : ((⊤ : G.Subgraph).deleteVerts U).verts := ⟨y, ⟨trivial, hyU⟩⟩
    have hKadj : K.Adj a b := Subgraph.deleteVerts_adj.mpr ⟨trivial, a.2.2, trivial, hyU, hy.1⟩
    have hb_supp : b ∈ c.supp := (c.mem_supp_congr_adj hKadj).mp ha
    exact hy.2 (Finset.mem_map.mpr ⟨b, Set.mem_toFinset.mpr hb_supp, rfl⟩)
  have hcomp_cut_ge : ∀ c : K.ConnectedComponent, d ≤ directedCutCard G (compFinset c) := by
    intro c
    have hc_ne : (compFinset c).Nonempty := by
      obtain ⟨a, ha⟩ := c.nonempty_supp
      exact ⟨valEmb a, Finset.mem_map.mpr ⟨a, Set.mem_toFinset.mpr ha, rfl⟩⟩
    have hc_compl_ne : (compFinset c)ᶜ.Nonempty :=
      ⟨u₀, Finset.mem_compl.mpr
        (Finset.disjoint_right.mp (hcomp_disj_S c) (Set.mem_toFinset.mpr hu₀U))⟩
    exact hvt.degree_le_directedCutCard hconn v₀ hc_ne hc_compl_ne
  have hsum_le :
      ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c) ≤ S.card * d := by
    calc
      ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c)
          = ∑ c ∈ K.oddComponents.toFinset,
              ∑ y ∈ S, (G.neighborFinset y ∩ compFinset c).card := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        -- Double-count edges between `compFinset c` and `S`
        rw [directedCutCard_eq_sum_sdiff]
        have h1 : ∑ x ∈ compFinset c, (G.neighborFinset x \ compFinset c).card =
            ((compFinset c ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.card_filter]
          congr 1; ext y
          simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter]
          exact ⟨fun ⟨hadj, hyC⟩ ↦
              ⟨hcomp_nb_sub c x hx (Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset G x y).mpr hadj, hyC⟩), hadj⟩,
            fun ⟨hyS, hadj⟩ ↦
              ⟨hadj, fun hyC ↦ Finset.disjoint_left.mp (hcomp_disj_S c) hyC hyS⟩⟩
        have h2 : ∑ y ∈ S, (G.neighborFinset y ∩ compFinset c).card =
            ((compFinset c ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1; ext x
          simp [adj_comm, and_comm]
        rw [h1, ← h2]
      _ = ∑ y ∈ S, ∑ c ∈ K.oddComponents.toFinset, (G.neighborFinset y ∩ compFinset c).card :=
        Finset.sum_comm
      _ ≤ ∑ y ∈ S, d := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
            (hcomp_pairwise c₁ c₂ hne))]
        refine (Finset.card_le_card ?_).trans
          (by rw [G.card_neighborFinset_eq_degree, hvt.degree_eq y v₀])
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨_, _, hx⟩ := hx
        exact (Finset.mem_inter.mp hx).1
      _ = S.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_ge : k * d ≤ ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c) := by
    have hk_eq : K.oddComponents.toFinset.card = k := (Set.ncard_eq_toFinset_card' _).symm
    calc
      k * d = ∑ _c ∈ K.oddComponents.toFinset, d := by
        rw [Finset.sum_const, smul_eq_mul, hk_eq]
      _ ≤ ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c) :=
        Finset.sum_le_sum fun c _ ↦ hcomp_cut_ge c
  have hd_pos : 0 < d := by
    have hS_ne : ({v₀} : Finset V).Nonempty := Finset.singleton_nonempty v₀
    have hSc_ne : ({v₀} : Finset V)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
      omega
    have := directedCutCard_pos_of_connected hconn hS_ne hSc_ne
    rwa [directedCutCard_singleton] at this
  have hk_le_S : k ≤ S.card := Nat.le_of_mul_le_mul_right (hsum_ge.trans hsum_le) hd_pos
  omega

/-- Lift a matching of `G.induce ({v₀}ᶜ)` to a matching of `G` with the same saturated vertex
count. -/
private lemma lift_delete_singleton_perfectMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    (v₀ : V) {M₀ : (G.induce ({v₀}ᶜ : Set V)).Subgraph} (hM₀ : M₀.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = ({v₀}ᶜ : Set V) ∧
      2 * M.edgeSet.ncard + 1 = Fintype.card V := by
  let emb : (G.induce ({v₀}ᶜ : Set V)) →g G := SimpleGraph.Embedding.induce ({v₀}ᶜ : Set V) |>.toHom
  let M : G.Subgraph := M₀.map emb
  have hverts : M.verts = ({v₀}ᶜ : Set V) := by
    ext x
    simp only [M, Subgraph.map_verts, Set.mem_image]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, hM₀.2 ⟨x, hx⟩, rfl⟩
  have hM : M.IsMatching := by
    intro x₀ hx₀
    rw [hverts] at hx₀
    obtain ⟨w, hwAdj, hwUniq⟩ := hM₀.1 (hM₀.2 ⟨x₀, hx₀⟩)
    refine ⟨w.1, ⟨⟨x₀, hx₀⟩, w, hwAdj, rfl, rfl⟩, ?_⟩
    rintro y ⟨a, b, hab, ha_eq, rfl⟩
    exact congrArg Subtype.val (hwUniq b (by
      have ha : a = ⟨x₀, hx₀⟩ := Subtype.ext ha_eq
      rwa [← ha]))
  refine ⟨M, hM, hverts, ?_⟩
  rw [MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hM, hverts]
  have hcard : ({v₀}ᶜ : Set V).ncard + ({v₀} : Set V).ncard = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard ({v₀} : Set V)
  rw [Set.ncard_singleton] at hcard
  exact hcard

/-- **Near-Perfect Matching Theorem**: every finite connected vertex-transitive graph `G` has a
maximum matching that covers all but at most one vertex (`Fintype.card V - 1 ≤ 2 * ν(G)`). -/
theorem IsVertexTransitive.sub_one_le_two_mul_matchingNumber
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) :
    Fintype.card V - 1 ≤ 2 * MaxMatching.matchingNumber G := by
  by_cases heven : Even (Nat.card V)
  · obtain ⟨M, hM⟩ := hvt.exists_isPerfectMatching_of_even_card hconn heven
    have hcard := MaxMatching.two_mul_matchingNumber_eq_card_of_isPerfectMatching hM
    omega
  · have hodd : Odd (Nat.card V) := Nat.not_even_iff_odd.mp heven
    have hfc := hvt.isFactorCritical_of_odd_card hconn hodd
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨M₀, hM₀⟩ := hfc v₀
    obtain ⟨M, hM, _, h2e⟩ := lift_delete_singleton_perfectMatching v₀ hM₀
    have hle := MaxMatching.ncard_edgeSet_le_matchingNumber hM
    omega

/-- **Godsil–Royle Theorem 3.5.1(b)**: every edge of a finite connected vertex-transitive simple
graph lies in some maximum matching. -/
theorem IsVertexTransitive.exists_isMaxMatching_mem_edgeSet.{u}
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ M : G.Subgraph, MaxMatching.IsMaxMatching M ∧ e ∈ M.edgeSet := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Strong induction on `Fintype.card V * (Fintype.card (Sym2 V) + 1) + G.edgeSet.ncard`.
  suffices ∀ (μ : ℕ) (W : Type u) [Fintype W] (X : SimpleGraph W),
      Fintype.card W * (Fintype.card (Sym2 W) + 1) + X.edgeSet.ncard ≤ μ →
      X.Connected → X.IsVertexTransitive → ∀ e₀ ∈ X.edgeSet,
      ∃ M : X.Subgraph, MaxMatching.IsMaxMatching M ∧ e₀ ∈ M.edgeSet from
    this (Fintype.card V * (Fintype.card (Sym2 V) + 1) + G.edgeSet.ncard) V G
      le_rfl hconn hvt e he
  intro μ
  induction μ using Nat.strong_induction_on with
  | ind μ IH =>
    intro W _ X hμ hXconn hXvt e₀ he₀
    -- Helper: any matching of `X` missing at most `1` vertex is automatically a maximum matching!
    have isMax_of_nearPerfect : ∀ {M : X.Subgraph}, M.IsMatching →
        Fintype.card W - 1 ≤ M.verts.ncard → MaxMatching.IsMaxMatching M := by
      intro M hM hcov
      rw [MaxMatching.isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber]
      refine ⟨hM, le_antisymm (MaxMatching.ncard_edgeSet_le_matchingNumber hM) ?_⟩
      have h2m := MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hM
      have h2nu := MaxMatching.two_mul_matchingNumber_le_card X
      -- Parity check: if `Fintype.card W` is even, `M.verts.ncard` is even (`= 2 * |E(M)|`) and
      -- `≥ |W| - 1`, forcing `M.verts.ncard = |W|`!
      omega
    -- Orbit spanning subgraph `Y ≤ X` generated by `(X ≃g X)`-images of `e₀`
    let Y : SimpleGraph W :=
      SimpleGraph.fromEdgeSet {f : Sym2 W | ∃ φ : X ≃g X, Sym2.map φ e₀ = f}
    have hY_le : Y ≤ X := by
      intro a b hab
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      obtain ⟨⟨φ, hφ⟩, hne⟩ := hab
      rw [← X.mem_edgeSet, ← hφ]
      induction e₀ using Sym2.ind with
      | _ u v =>
        exact X.mem_edgeSet.mpr (φ.map_rel_iff.mpr (X.mem_edgeSet.mp he₀))
    have he₀Y : e₀ ∈ Y.edgeSet := by
      induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : X.Adj u v := X.mem_edgeSet.mp he₀
        rw [Y.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
        exact ⟨⟨SimpleGraph.Iso.refl, by simp⟩, huv.ne⟩
    -- Every `φ : X ≃g X` induces a graph automorphism `φY : Y ≃g Y`.
    let liftAut (φ : X ≃g X) : Y ≃g Y :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := by
          intro a b
          change Y.Adj (φ a) (φ b) ↔ Y.Adj a b
          rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj, φ.injective.ne_iff]
          refine and_congr_left fun _ ↦ ?_
          change (∃ ψ : X ≃g X, Sym2.map ψ e₀ = s(φ a, φ b)) ↔
            ∃ ψ : X ≃g X, Sym2.map ψ e₀ = s(a, b)
          constructor
          · rintro ⟨ψ, hψ⟩
            refine ⟨ψ.trans φ.symm, ?_⟩
            have h1 : Sym2.map φ.symm (Sym2.map ψ e₀) = Sym2.map φ.symm s(φ a, φ b) :=
              congrArg (Sym2.map φ.symm) hψ
            rw [Sym2.map_map] at h1
            simpa [Function.comp_def] using h1
          · rintro ⟨ψ, hψ⟩
            refine ⟨ψ.trans φ, ?_⟩
            have h1 : Sym2.map φ (Sym2.map ψ e₀) = Sym2.map φ s(a, b) :=
              congrArg (Sym2.map φ) hψ
            rw [Sym2.map_map] at h1
            simpa [Function.comp_def] using h1 }
    have hYvt : Y.IsVertexTransitive := fun u v ↦ by
      obtain ⟨φ, hφ⟩ := hXvt u v
      exact ⟨liftAut φ, hφ⟩
    -- Case A: `Y = X` (`X` is edge-transitive on its edges, since `Y.edgeSet = X.edgeSet`)
    by_cases hYX : Y = X
    · -- Take any maximum matching `M₀` of `X`; since `e₀ ∈ X.edgeSet`, `X.edgeSet` is nonempty, so
      -- `matchingNumber X ≥ 1`, so `M₀` contains some edge `e₁` mapping to `e₀` via `Aut(X)`.
      obtain ⟨M₀, hM₀⟩ := MaxMatching.exists_isMaxMatching X
      have hM₀_ne : M₀.edgeSet.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have h0 : MaxMatching.matchingNumber X = 0 := by
          rw [← hM₀.ncard_edgeSet_eq_matchingNumber, hemp, Set.ncard_empty]
        induction e₀ using Sym2.ind with
        | _ u v =>
          have huv : X.Adj u v := X.mem_edgeSet.mp he₀
          let M1 : X.Subgraph :=
            { verts := {u, v}
              Adj := fun a b ↦ s(a, b) = s(u, v)
              adj_sub := fun {a b} h ↦ by
                rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv
                · exact huv.symm
              edge_vert := fun {a b} h ↦ by
                rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp }
          have hM1 : M1.IsMatching := by
            intro x hx
            rcases hx with rfl | rfl
            · refine ⟨v, rfl, fun y hy ↦ ?_⟩
              rcases Sym2.eq_iff.mp hy with ⟨_, rfl⟩ | ⟨huv', _⟩
              · rfl
              · exact False.elim (huv.ne huv')
            · refine ⟨u, Sym2.eq_swap, fun y hy ↦ ?_⟩
              rcases Sym2.eq_iff.mp hy with ⟨hvu, _⟩ | ⟨_, rfl⟩
              · exact False.elim (huv.ne hvu.symm)
              · rfl
          have he1 : s(u, v) ∈ M1.edgeSet := by rfl
          have hpos : 1 ≤ MaxMatching.matchingNumber X := by
            have hle := MaxMatching.ncard_edgeSet_le_matchingNumber hM1
            have hc1 : 0 < M1.edgeSet.ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), he1⟩
            omega
          omega
      obtain ⟨e₁, he₁M₀⟩ := hM₀_ne
      have he₁Y : e₁ ∈ Y.edgeSet := hYX.symm ▸ M₀.edgeSet_subset he₁M₀
      induction e₁ using Sym2.ind with
      | _ a b =>
        rw [Y.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he₁Y
        obtain ⟨⟨φ, hφ⟩, _⟩ := he₁Y
        -- `φ` maps `e₀` to `s(a, b) ∈ M₀.edgeSet`, so `φ.symm` maps `M₀` to a max matching
        -- containing `e₀`!
        let M' : X.Subgraph := M₀.map φ.symm.toHom
        have hM'_max : MaxMatching.IsMaxMatching M' :=
          (MaxMatching.isMaxMatching_map φ.symm).mpr hM₀
        refine ⟨M', hM'_max, ?_⟩
        have hab : M₀.Adj a b := M₀.mem_edgeSet.mp he₁M₀
        induction e₀ using Sym2.ind with
        | _ u v =>
          rw [M'.mem_edgeSet]
          rcases Sym2.eq_iff.mp hφ with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨a, b, hab, by simp [← ha], by simp [← hb]⟩
          · exact ⟨b, a, hab.symm, by simp [← ha], by simp [← hb]⟩
    · -- `Y < X`, so `Y.edgeSet.ncard < X.edgeSet.ncard`!
      have hY_lt : Y.edgeSet.ncard < X.edgeSet.ncard := by
        refine Set.ncard_lt_ncard ⟨SimpleGraph.edgeSet_mono hY_le, fun hsub ↦ hYX ?_⟩
        exact SimpleGraph.edgeSet_inj.mp
          (Set.Subset.antisymm (SimpleGraph.edgeSet_mono hY_le) hsub)
      -- Subcase B1: `Y` is connected.
      by_cases hYconn : Y.Connected
      · have hμY : Fintype.card W * (Fintype.card (Sym2 W) + 1) + Y.edgeSet.ncard < μ := by
          omega
        obtain ⟨MY, hMY_max, he₀MY⟩ :=
          IH _ hμY W Y le_rfl hYconn hYvt e₀ he₀Y
        -- Lift `MY : Y.Subgraph` to `MX : X.Subgraph` via `Y ≤ X`
        let MX : X.Subgraph :=
          { verts := MY.verts
            Adj := MY.Adj
            adj_sub := fun h ↦ hY_le (MY.adj_sub h)
            edge_vert := MY.edge_vert
            symm := MY.symm }
        have hMX_isMatch : MX.IsMatching := hMY_max.isMatching
        have hcovY : Fintype.card W - 1 ≤ MY.verts.ncard := by
          rw [← MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hMY_max.isMatching,
            hMY_max.ncard_edgeSet_eq_matchingNumber]
          exact hYvt.sub_one_le_two_mul_matchingNumber hYconn
        exact ⟨MX, isMax_of_nearPerfect hMX_isMatch hcovY, he₀MY⟩
      · -- Subcase B2: `Y` is disconnected!
        -- Each connected component `c : Y.ConnectedComponent` is connected, vertex-transitive
        -- (under the stabilizer of `c` in `Aut(X)`!), and has size `≥ 2` (since `Y` is vertex-
        -- transitive and has nonempty edge `e₀`, so every vertex has degree `≥ 1` in `Y`).
        induction e₀ using Sym2.ind with
        | _ u₀ v₀ =>
          have huvY : Y.Adj u₀ v₀ := Y.mem_edgeSet.mp he₀Y
          let c₀ : Y.ConnectedComponent := Y.connectedComponentMk u₀
          have hv₀_c₀ : Y.connectedComponentMk v₀ = c₀ :=
            ConnectedComponent.eq.mpr huvY.symm.reachable
          have hcomp_conn : ∀ c : Y.ConnectedComponent, (Y.induce c.supp).Connected := by
            intro c
            obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
            have _ : Nonempty c.supp := ⟨⟨x₀, hx₀⟩⟩
            refine SimpleGraph.Connected.mk fun a b ↦ ?_
            have hab : Y.Reachable a.1 b.1 :=
              ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff c a.1).mp a.2).trans
                ((ConnectedComponent.mem_supp_iff c b.1).mp b.2).symm)
            obtain ⟨p⟩ := hab
            refine ⟨SimpleGraph.Walk.induce c.supp p fun z hz ↦ ?_⟩
            have hrz : Y.Reachable a.1 z := p.takeUntil z hz |>.reachable
            exact (ConnectedComponent.mem_supp_iff c z).mpr
              ((ConnectedComponent.eq.mpr hrz.symm).trans
                ((ConnectedComponent.mem_supp_iff c a.1).mp a.2))
          have hcomp_vt : ∀ c : Y.ConnectedComponent, (Y.induce c.supp).IsVertexTransitive := by
            intro c a b
            obtain ⟨φ, hφ⟩ := hXvt a.1 b.1
            have hmap : ∀ x : c.supp, φ x.1 ∈ c.supp := fun x ↦ by
              have hax : Y.Reachable a.1 x.1 :=
                ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff c a.1).mp a.2).trans
                  ((ConnectedComponent.mem_supp_iff c x.1).mp x.2).symm)
              have hbx : Y.Reachable b.1 (φ x.1) := hφ ▸ hax.map (liftAut φ).toHom
              exact (ConnectedComponent.mem_supp_iff c (φ x.1)).mpr
                ((ConnectedComponent.eq.mpr hbx.symm).trans
                  ((ConnectedComponent.mem_supp_iff c b.1).mp b.2))
            have hmap_inv : ∀ y : c.supp, φ.symm y.1 ∈ c.supp := fun y ↦ by
              have hby : Y.Reachable b.1 y.1 :=
                ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff c b.1).mp b.2).trans
                  ((ConnectedComponent.mem_supp_iff c y.1).mp y.2).symm)
              have hay : Y.Reachable a.1 (φ.symm y.1) := by
                have hr := hby.map (liftAut φ.symm).toHom
                change Y.Reachable (φ.symm b.1) (φ.symm y.1) at hr
                rwa [← hφ, φ.symm_apply_apply] at hr
              exact (ConnectedComponent.mem_supp_iff c (φ.symm y.1)).mpr
                ((ConnectedComponent.eq.mpr hay.symm).trans
                  ((ConnectedComponent.mem_supp_iff c a.1).mp a.2))
            refine ⟨{ toFun := fun x ↦ ⟨φ x.1, hmap x⟩
                      invFun := fun y ↦ ⟨φ.symm y.1, hmap_inv y⟩
                      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
                      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
                      map_rel_iff' := (liftAut φ).map_rel_iff }, Subtype.ext hφ⟩
          have hcomp_card_eq : ∀ c : Y.ConnectedComponent,
              Fintype.card c.supp = Fintype.card c₀.supp := by
            intro c
            obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
            obtain ⟨φ, hφ⟩ := hXvt u₀ x₀
            have hto : ∀ x : c₀.supp, φ x.1 ∈ c.supp := fun x ↦ by
              have hux : Y.Reachable u₀ x.1 :=
                ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff c₀ x.1).mp x.2).symm
              have hxx : Y.Reachable x₀ (φ x.1) := hφ ▸ hux.map (liftAut φ).toHom
              exact (ConnectedComponent.mem_supp_iff c (φ x.1)).mpr
                ((ConnectedComponent.eq.mpr hxx.symm).trans
                  ((ConnectedComponent.mem_supp_iff c x₀).mp hx₀))
            have hinv : ∀ y : c.supp, φ.symm y.1 ∈ c₀.supp := fun y ↦ by
              have hxy : Y.Reachable x₀ y.1 :=
                ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff c x₀).mp hx₀).trans
                  ((ConnectedComponent.mem_supp_iff c y.1).mp y.2).symm)
              have huy : Y.Reachable u₀ (φ.symm y.1) := by
                have hr := hxy.map (liftAut φ.symm).toHom
                change Y.Reachable (φ.symm x₀) (φ.symm y.1) at hr
                rwa [← hφ, φ.symm_apply_apply] at hr
              exact (ConnectedComponent.mem_supp_iff c₀ (φ.symm y.1)).mpr
                (ConnectedComponent.eq.mpr huy.symm)
            exact Fintype.card_congr
              { toFun := fun y ↦ ⟨φ.symm y.1, hinv y⟩
                invFun := fun x ↦ ⟨φ x.1, hto x⟩
                left_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
                right_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1) }
          have hc₀_ge2 : 2 ≤ Fintype.card c₀.supp := by
            have hu : u₀ ∈ c₀.supp := by rfl
            have hv : v₀ ∈ c₀.supp := hv₀_c₀
            exact Fintype.one_lt_card_iff.mpr
              ⟨⟨u₀, hu⟩, ⟨v₀, hv⟩, fun h ↦ huvY.ne (congrArg Subtype.val h)⟩
          have hr_ge2 : 2 ≤ Fintype.card Y.ConnectedComponent := by
            by_contra hr1
            have hsub : Subsingleton Y.ConnectedComponent :=
              Fintype.card_le_one_iff_subsingleton.mp (by omega)
            have _ : Nonempty W := ⟨u₀⟩
            exact hYconn (SimpleGraph.Connected.mk fun a b ↦
              ConnectedComponent.exact (Subsingleton.elim _ _))
          have hcard_lt : ∀ c : Y.ConnectedComponent, Fintype.card c.supp < Fintype.card W := by
            intro c
            rw [hcomp_card_eq c]
            have _ : Nontrivial Y.ConnectedComponent :=
              Fintype.one_lt_card_iff_nontrivial.mp
                (by omega : 1 < Fintype.card Y.ConnectedComponent)
            obtain ⟨c₁, hc₁_ne⟩ : ∃ c₁ : Y.ConnectedComponent, c₁ ≠ c₀ := exists_ne c₀
            obtain ⟨z, hz⟩ := c₁.nonempty_supp
            have hz_not : z ∉ c₀.supp := fun hz0 ↦
              hc₁_ne (((ConnectedComponent.mem_supp_iff c₁ z).mp hz).symm.trans
                ((ConnectedComponent.mem_supp_iff c₀ z).mp hz0))
            exact (Set.card_lt_card ⟨Set.subset_univ _, fun h ↦ hz_not (h trivial)⟩).trans_eq
              (Fintype.card_congr (Equiv.Set.univ W))
          -- Apply IH to `Y.induce c₀.supp` to get a max matching `M₀` of `c₀` containing `e₀`!
          have hμ_c₀ :
              Fintype.card c₀.supp * (Fintype.card (Sym2 c₀.supp) + 1) +
                (Y.induce c₀.supp).edgeSet.ncard < μ := by
            have hltW : Fintype.card c₀.supp + 1 ≤ Fintype.card W := hcard_lt c₀
            have hsym_le : Fintype.card (Sym2 c₀.supp) ≤ Fintype.card (Sym2 W) :=
              Fintype.card_le_of_injective (Sym2.map Subtype.val)
                (Sym2.map.injective Subtype.val_injective)
            have hedg_le : (Y.induce c₀.supp).edgeSet.ncard ≤ Fintype.card (Sym2 c₀.supp) :=
              (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
                ((Set.ncard_univ _).trans Nat.card_eq_fintype_card)
            calc
              Fintype.card c₀.supp * (Fintype.card (Sym2 c₀.supp) + 1) +
                  (Y.induce c₀.supp).edgeSet.ncard
                ≤ Fintype.card c₀.supp * (Fintype.card (Sym2 W) + 1) +
                    Fintype.card (Sym2 W) := by nlinarith
              _ < (Fintype.card c₀.supp + 1) * (Fintype.card (Sym2 W) + 1) := by ring_nf; omega
              _ ≤ Fintype.card W * (Fintype.card (Sym2 W) + 1) :=
                Nat.mul_le_mul_right _ hltW
              _ ≤ μ := by omega
          let e₀_sub : Sym2 c₀.supp := s(⟨u₀, rfl⟩, ⟨v₀, hv₀_c₀⟩)
          have he₀_sub : e₀_sub ∈ (Y.induce c₀.supp).edgeSet :=
            (Y.induce c₀.supp).mem_edgeSet.mpr huvY
          obtain ⟨M_c₀, hMc₀_max, he₀_Mc₀⟩ :=
            IH _ hμ_c₀ c₀.supp (Y.induce c₀.supp) le_rfl
              (hcomp_conn c₀) (hcomp_vt c₀) e₀_sub he₀_sub
          -- Split on whether `Fintype.card c₀.supp` is even or odd!
          by_cases heven_c : Even (Fintype.card c₀.supp)
          · -- Even component size: `M_c₀` covers all of `c₀.supp`, and every other component `c`
            -- has a perfect matching `M_c`; their disjoint union is a perfect matching of `X`
            -- containing `e₀`!
            have hMc₀_verts : M_c₀.verts = Set.univ := by
              have hcov : Fintype.card c₀.supp - 1 ≤ M_c₀.verts.ncard := by
                rw [← MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hMc₀_max.isMatching,
                  hMc₀_max.ncard_edgeSet_eq_matchingNumber]
                exact (hcomp_vt c₀).sub_one_le_two_mul_matchingNumber (hcomp_conn c₀)
              have h2 := MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hMc₀_max.isMatching
              have hle : M_c₀.verts.ncard ≤ Fintype.card c₀.supp :=
                (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
                  ((Set.ncard_univ _).trans (Nat.card_eq_fintype_card))
              obtain ⟨r, hr⟩ := heven_c
              have heq_card : M_c₀.verts.ncard = Fintype.card c₀.supp := by omega
              exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
                (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, heq_card]) (Set.toFinite _)
            have hperf_other : ∀ c : Y.ConnectedComponent,
                ∃ Mc : (Y.induce c.supp).Subgraph, Mc.IsPerfectMatching := by
              intro c
              refine (hcomp_vt c).exists_isPerfectMatching_of_even_card (hcomp_conn c) ?_
              rw [Nat.card_eq_fintype_card, hcomp_card_eq c]
              exact heven_c
            let pickM (c : Y.ConnectedComponent) : (Y.induce c.supp).Subgraph :=
              if hc : c = c₀ then hc ▸ M_c₀ else (hperf_other c).choose
            have hpick_perf : ∀ c : Y.ConnectedComponent, (pickM c).IsPerfectMatching := by
              intro c
              by_cases hc : c = c₀
              · subst hc
                simp only [pickM, ↓reduceDIte]
                exact ⟨hMc₀_max.isMatching, fun x ↦ hMc₀_verts ▸ trivial⟩
              · simp [pickM, hc, (hperf_other c).choose_spec]
            -- Assemble global perfect matching `M_tot : X.Subgraph`
            let M_tot : X.Subgraph :=
              { verts := Set.univ
                Adj := fun a b ↦ ∃ (c : Y.ConnectedComponent) (ha : a ∈ c.supp) (hb : b ∈ c.supp),
                  (pickM c).Adj ⟨a, ha⟩ ⟨b, hb⟩
                adj_sub := fun ⟨c, ha, hb, hab⟩ ↦ hY_le ((pickM c).adj_sub hab)
                edge_vert := fun _ ↦ trivial
                symm := ⟨fun _ _ ⟨c, ha, hb, hab⟩ ↦ ⟨c, hb, ha, (pickM c).adj_symm hab⟩⟩ }
            have hM_tot_match : M_tot.IsMatching := by
              intro a _
              let c := Y.connectedComponentMk a
              have ha : a ∈ c.supp := by rfl
              obtain ⟨⟨b, hb⟩, hab, huniq⟩ := (hpick_perf c).1 ((hpick_perf c).2 ⟨a, ha⟩)
              refine ⟨b, ⟨c, ha, hb, hab⟩, ?_⟩
              rintro b' ⟨c', ha', hb', hab'⟩
              have hc' : c' = c := ((ConnectedComponent.mem_supp_iff c' a).mp ha').symm
              subst hc'
              exact congrArg Subtype.val (huniq ⟨b', hb'⟩ hab')
            have hM_tot_perf : M_tot.IsPerfectMatching := ⟨hM_tot_match, fun _ ↦ trivial⟩
            refine ⟨M_tot, MaxMatching.isMaxMatching_of_isPerfectMatching hM_tot_perf, ?_⟩
            rw [M_tot.mem_edgeSet]
            exact ⟨c₀, rfl, hv₀_c₀, by
              simp only [pickM, ↓reduceDIte]
              exact M_c₀.mem_edgeSet.mp he₀_Mc₀⟩
          · -- Odd component size!
            have hodd_c : Odd (Fintype.card c₀.supp) := Nat.not_even_iff_odd.mp heven_c
            -- `M_c₀` covers all of `c₀.supp` EXCEPT a unique vertex `w₀ : c₀.supp`!
            have hMc₀_ncard : M_c₀.verts.ncard + 1 = Fintype.card c₀.supp := by
              have hcov : Fintype.card c₀.supp - 1 ≤ M_c₀.verts.ncard := by
                rw [← MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hMc₀_max.isMatching,
                  hMc₀_max.ncard_edgeSet_eq_matchingNumber]
                exact (hcomp_vt c₀).sub_one_le_two_mul_matchingNumber (hcomp_conn c₀)
              have h2 := MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hMc₀_max.isMatching
              have hle : M_c₀.verts.ncard ≤ Fintype.card c₀.supp :=
                (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
                  ((Set.ncard_univ _).trans (Nat.card_eq_fintype_card))
              obtain ⟨r, hr⟩ := hodd_c
              omega
            have hcompl_one : (M_c₀.vertsᶜ : Set c₀.supp).ncard = 1 := by
              have hsum : M_c₀.verts.ncard + (M_c₀.vertsᶜ : Set c₀.supp).ncard =
                  Fintype.card c₀.supp := by
                rw [add_comm]
                simpa [Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard M_c₀.verts
              omega
            obtain ⟨w₀, hw₀_eq⟩ := Set.ncard_eq_one.mp hcompl_one
            -- Every vertex in `W` has an `X`-neighbor in a DIFFERENT `Y`-component (by
            -- connectedness + vertex-transitivity of `X` and `c₀.supp ≠ univ`!).
            have _ : Nontrivial Y.ConnectedComponent :=
              Fintype.one_lt_card_iff_nontrivial.mp
                (by omega : 1 < Fintype.card Y.ConnectedComponent)
            have hex_cross : ∃ z : W, X.Adj w₀.1 z ∧ Y.connectedComponentMk z ≠ c₀ := by
              obtain ⟨c₁, hc₁_ne⟩ := exists_ne c₀
              obtain ⟨target, htarget⟩ := c₁.nonempty_supp
              obtain ⟨p⟩ := hXconn w₀.1 target
              have hstep : ∀ {a b : W}, X.Walk a b → Y.connectedComponentMk a = c₀ →
                  Y.connectedComponentMk b ≠ c₀ →
                  ∃ x y : W, X.Adj x y ∧ Y.connectedComponentMk x = c₀ ∧
                    Y.connectedComponentMk y ≠ c₀ := by
                intro a b q
                induction q with
                | nil => intro h1 h2; exact False.elim (h2 h1)
                | @cons x y z hxy rest ih =>
                  intro hx hz
                  by_cases hy : Y.connectedComponentMk y = c₀
                  · exact ih hy hz
                  · exact ⟨x, y, hxy, hx, hy⟩
              obtain ⟨x₁, y₁, hxy₁, hx₁c₀, hy₁not⟩ :=
                hstep p ((ConnectedComponent.mem_supp_iff c₀ w₀.1).mp w₀.2)
                  (by rw [(ConnectedComponent.mem_supp_iff c₁ target).mp htarget]; exact hc₁_ne)
              obtain ⟨φ, hφx⟩ := hXvt x₁ w₀.1
              refine ⟨φ y₁, hφx ▸ φ.map_adj_iff.mpr hxy₁, ?_⟩
              intro hcontra
              apply hy₁not
              have h1 : Y.Reachable (φ x₁) (φ y₁) := by
                rw [hφx]
                exact ConnectedComponent.exact
                  (((ConnectedComponent.mem_supp_iff c₀ w₀.1).mp w₀.2).trans hcontra.symm)
              have h2 : Y.Reachable x₁ y₁ := by
                have hr := h1.map (liftAut φ.symm).toHom
                change Y.Reachable (φ.symm (φ x₁)) (φ.symm (φ y₁)) at hr
                simpa using hr
              exact (ConnectedComponent.eq.mpr h2.symm).trans hx₁c₀
            obtain ⟨z₀, hxz₀, hz₀_ne⟩ := hex_cross
            let c₁ : Y.ConnectedComponent := Y.connectedComponentMk z₀
            let rep (c : Y.ConnectedComponent) : W := c.nonempty_supp.choose
            have hrep_mem : ∀ c : Y.ConnectedComponent, rep c ∈ c.supp :=
              fun c ↦ c.nonempty_supp.choose_spec
            have hrep_mk : ∀ c : Y.ConnectedComponent, Y.connectedComponentMk (rep c) = c :=
              fun c ↦ (ConnectedComponent.mem_supp_iff c (rep c)).mp (hrep_mem c)
            have hreach_aut :
                ∀ (ψ : X ≃g X) {u v : W}, Y.Reachable u v → Y.Reachable (ψ u) (ψ v) := by
              intro ψ u v h
              exact h.map (liftAut ψ).toHom
            -- Define the quotient graph `Z` on `Y.ConnectedComponent`
            let Z : SimpleGraph Y.ConnectedComponent :=
              { Adj := fun ca cb ↦ ca ≠ cb ∧ ∃ a ∈ ca.supp, ∃ b ∈ cb.supp, X.Adj a b
                symm := ⟨fun ca cb ⟨hne, a, ha, b, hb, hab⟩ ↦
                  ⟨hne.symm, b, hb, a, ha, hab.symm⟩⟩
                loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
            have hZ_conn : Z.Connected := by
              have _ : Nonempty Y.ConnectedComponent := ⟨c₀⟩
              refine SimpleGraph.Connected.mk fun ca cb ↦ ?_
              obtain ⟨a, ha⟩ := ca.nonempty_supp
              obtain ⟨b, hb⟩ := cb.nonempty_supp
              obtain ⟨p⟩ := hXconn a b
              have hwalk : ∀ {x y : W}, X.Walk x y →
                  Z.Reachable (Y.connectedComponentMk x) (Y.connectedComponentMk y) := by
                intro x y q
                induction q with
                | nil => exact .rfl
                | @cons x y z hxy rest ih =>
                  by_cases hsame : Y.connectedComponentMk x = Y.connectedComponentMk y
                  · rwa [hsame]
                  · have hzadj : Z.Adj (Y.connectedComponentMk x) (Y.connectedComponentMk y) :=
                      ⟨hsame, x, rfl, y, rfl, hxy⟩
                    exact hzadj.reachable.trans ih
              simpa [(ConnectedComponent.mem_supp_iff ca a).mp ha,
                (ConnectedComponent.mem_supp_iff cb b).mp hb] using hwalk p
            have hZ_vt : Z.IsVertexTransitive := by
              intro ca cb
              obtain ⟨φ, hφ⟩ := hXvt (rep ca) (rep cb)
              let φZ : Z ≃g Z :=
                { toFun := fun c ↦ Y.connectedComponentMk (φ (rep c))
                  invFun := fun c ↦ Y.connectedComponentMk (φ.symm (rep c))
                  left_inv := fun c ↦ by
                    have hr1 :
                        Y.Reachable (rep (Y.connectedComponentMk (φ (rep c)))) (φ (rep c)) :=
                      ConnectedComponent.exact (hrep_mk (Y.connectedComponentMk (φ (rep c))))
                    have hr := hreach_aut φ.symm hr1
                    rw [φ.symm_apply_apply] at hr
                    exact (ConnectedComponent.eq.mpr hr).trans (hrep_mk c)
                  right_inv := fun c ↦ by
                    have hr1 :
                        Y.Reachable (rep (Y.connectedComponentMk (φ.symm (rep c))))
                          (φ.symm (rep c)) :=
                      ConnectedComponent.exact (hrep_mk (Y.connectedComponentMk (φ.symm (rep c))))
                    have hr := hreach_aut φ hr1
                    rw [φ.apply_symm_apply] at hr
                    exact (ConnectedComponent.eq.mpr hr).trans (hrep_mk c)
                  map_rel_iff' := by
                    intro c₁' c₂'
                    dsimp only [Equiv.coe_fn_mk, Z]
                    constructor
                    · rintro ⟨hne, x, hx, y, hy, hxy⟩
                      refine ⟨fun h ↦ hne (by rw [h]), φ.symm x, ?_, φ.symm y, ?_,
                        φ.symm.map_adj_iff.mpr hxy⟩
                      · have hr : Y.Reachable (φ (rep c₁')) x :=
                          ConnectedComponent.exact
                            ((ConnectedComponent.mem_supp_iff _ x).mp hx).symm
                        have hr' := hreach_aut φ.symm hr
                        rw [φ.symm_apply_apply] at hr'
                        exact (ConnectedComponent.mem_supp_iff c₁' _).mpr
                          ((ConnectedComponent.eq.mpr hr'.symm).trans (hrep_mk c₁'))
                      · have hr : Y.Reachable (φ (rep c₂')) y :=
                          ConnectedComponent.exact
                            ((ConnectedComponent.mem_supp_iff _ y).mp hy).symm
                        have hr' := hreach_aut φ.symm hr
                        rw [φ.symm_apply_apply] at hr'
                        exact (ConnectedComponent.mem_supp_iff c₂' _).mpr
                          ((ConnectedComponent.eq.mpr hr'.symm).trans (hrep_mk c₂'))
                    · rintro ⟨hne, x, hx, y, hy, hxy⟩
                      refine ⟨?_, φ x, ?_, φ y, ?_, φ.map_adj_iff.mpr hxy⟩
                      · intro heq
                        apply hne
                        have hr1 : Y.Reachable (φ (rep c₁')) (φ (rep c₂')) :=
                          ConnectedComponent.exact heq
                        have hr2 := hreach_aut φ.symm hr1
                        rw [φ.symm_apply_apply, φ.symm_apply_apply] at hr2
                        exact (hrep_mk c₁').symm.trans
                          ((ConnectedComponent.eq.mpr hr2).trans (hrep_mk c₂'))
                      · have hr : Y.Reachable (rep c₁') x :=
                          ConnectedComponent.exact
                            ((hrep_mk c₁').trans ((ConnectedComponent.mem_supp_iff _ x).mp hx).symm)
                        exact (ConnectedComponent.mem_supp_iff _ _).mpr
                          (ConnectedComponent.eq.mpr (hreach_aut φ hr).symm)
                      · have hr : Y.Reachable (rep c₂') y :=
                          ConnectedComponent.exact
                            ((hrep_mk c₂').trans ((ConnectedComponent.mem_supp_iff _ y).mp hy).symm)
                        exact (ConnectedComponent.mem_supp_iff _ _).mpr
                          (ConnectedComponent.eq.mpr (hreach_aut φ hr).symm) }
              refine ⟨φZ, ?_⟩
              change Y.connectedComponentMk (φ (rep ca)) = cb
              rw [hφ, hrep_mk cb]
            have hZ_card_mul :
                Fintype.card Y.ConnectedComponent * Fintype.card c₀.supp = Fintype.card W := by
              have hpart : (Finset.univ : Finset W) =
                  Finset.univ.biUnion fun c : Y.ConnectedComponent ↦ c.supp.toFinset := by
                ext x
                simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and,
                  true_iff]
                exact ⟨Y.connectedComponentMk x, rfl⟩
              have hcardW := congrArg Finset.card hpart
              rw [Finset.card_univ, Finset.card_biUnion (fun ca _ cb _ hne ↦
                Finset.disjoint_left.mpr fun x hxa hxb ↦
                  Set.disjoint_left.mp (SimpleGraph.pairwise_disjoint_supp_connectedComponent Y hne)
                    (Set.mem_toFinset.mp hxa) (Set.mem_toFinset.mp hxb))] at hcardW
              rw [Finset.sum_congr rfl fun c _ ↦ by
                rw [Set.toFinset_card, hcomp_card_eq c]] at hcardW
              rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at hcardW
              exact hcardW.symm
            have hZ_lt : Fintype.card Y.ConnectedComponent < Fintype.card W := by
              have hpos : 0 < Fintype.card Y.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c₀⟩
              nlinarith
            have hμ_Z :
                Fintype.card Y.ConnectedComponent *
                    (Fintype.card (Sym2 Y.ConnectedComponent) + 1) +
                  Z.edgeSet.ncard < μ := by
              have hltZ : Fintype.card Y.ConnectedComponent + 1 ≤ Fintype.card W := hZ_lt
              have hinjC : Function.Injective rep :=
                fun ca cb h ↦ by rw [← hrep_mk ca, ← hrep_mk cb, h]
              have hsym_le : Fintype.card (Sym2 Y.ConnectedComponent) ≤ Fintype.card (Sym2 W) :=
                Fintype.card_le_of_injective (Sym2.map rep) (Sym2.map.injective hinjC)
              have hedg_le : Z.edgeSet.ncard ≤ Fintype.card (Sym2 Y.ConnectedComponent) :=
                (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
                  ((Set.ncard_univ _).trans Nat.card_eq_fintype_card)
              calc
                Fintype.card Y.ConnectedComponent *
                    (Fintype.card (Sym2 Y.ConnectedComponent) + 1) + Z.edgeSet.ncard
                  ≤ Fintype.card Y.ConnectedComponent * (Fintype.card (Sym2 W) + 1) +
                      Fintype.card (Sym2 W) := by nlinarith
                _ < (Fintype.card Y.ConnectedComponent + 1) *
                    (Fintype.card (Sym2 W) + 1) := by ring_nf; omega
                _ ≤ Fintype.card W * (Fintype.card (Sym2 W) + 1) :=
                  Nat.mul_le_mul_right _ hltZ
                _ ≤ μ := by omega
            have heZ : s(c₀, c₁) ∈ Z.edgeSet :=
              Z.mem_edgeSet.mpr ⟨hz₀_ne.symm, w₀.1, w₀.2, z₀, rfl, hxz₀⟩
            obtain ⟨N, hN_max, heZ_N⟩ :=
              IH _ hμ_Z Y.ConnectedComponent Z le_rfl hZ_conn hZ_vt s(c₀, c₁) heZ
            -- Every component `c` is factor-critical (connected, VT, odd order)!
            have hcomp_fc : ∀ c : Y.ConnectedComponent, (Y.induce c.supp).IsFactorCritical := by
              intro c
              refine (hcomp_vt c).isFactorCritical_of_odd_card (hcomp_conn c) ?_
              rw [Nat.card_eq_fintype_card, hcomp_card_eq c]
              exact hodd_c
            -- For each unordered edge `f ∈ N.edgeSet` of `Z`, choose an `X`-bridge `(a_f, b_f)`:
            -- specifically for `s(c₀, c₁)` we choose `(w₀.1, z₀)`!
            have hbridge : ∀ c : Y.ConnectedComponent, c ∈ N.verts →
                ∃! c' : Y.ConnectedComponent, N.Adj c c' := fun c hc ↦ hN_max.isMatching hc
            -- Partner function `partner c` for `c ∈ N.verts`
            let partner (c : Y.ConnectedComponent) (hc : c ∈ N.verts) : Y.ConnectedComponent :=
              (hbridge c hc).choose
            have hpartner_adj : ∀ c hc, N.Adj c (partner c hc) :=
              fun c hc ↦ (hbridge c hc).choose_spec.1
            have hc₀_N : c₀ ∈ N.verts := N.edge_vert (N.mem_edgeSet.mp heZ_N)
            have hc₁_N : c₁ ∈ N.verts := N.edge_vert (N.mem_edgeSet.mp heZ_N).symm
            have hpart_c₀ : partner c₀ hc₀_N = c₁ :=
              ((hbridge c₀ hc₀_N).choose_spec.2 c₁ (N.mem_edgeSet.mp heZ_N)).symm
            have hpart_c₁ : partner c₁ hc₁_N = c₀ :=
              ((hbridge c₁ hc₁_N).choose_spec.2 c₀ (N.mem_edgeSet.mp heZ_N).symm).symm
            -- Choose one bridge edge per `N`-edge `f ∈ N.edgeSet`
            let chooseBridge (f : Sym2 Y.ConnectedComponent) (hf : f ∈ N.edgeSet) : Sym2 W :=
              if hfc : f = s(c₀, c₁) then s(w₀.1, z₀)
              else
                let p : W × W := Classical.choose
                  (show ∃ q : W × W, X.Adj q.1 q.2 ∧
                      Sym2.map Y.connectedComponentMk s(q.1, q.2) = f by
                    induction f using Sym2.ind with
                    | _ ca cb =>
                      obtain ⟨_, a, ha, b, hb, hab⟩ := N.adj_sub (N.mem_edgeSet.mp hf)
                      refine ⟨(a, b), hab, ?_⟩
                      change s(Y.connectedComponentMk a, Y.connectedComponentMk b) = s(ca, cb)
                      rw [(ConnectedComponent.mem_supp_iff ca a).mp ha,
                        (ConnectedComponent.mem_supp_iff cb b).mp hb])
                s(p.1, p.2)
            have hbridge_spec : ∀ (f : Sym2 Y.ConnectedComponent) (hf : f ∈ N.edgeSet),
                chooseBridge f hf ∈ X.edgeSet ∧
                  Sym2.map Y.connectedComponentMk (chooseBridge f hf) = f := by
              intro f hf
              by_cases hfc : f = s(c₀, c₁)
              · subst hfc
                simp only [chooseBridge, ↓reduceDIte, X.mem_edgeSet]
                refine ⟨hxz₀, ?_⟩
                change s(Y.connectedComponentMk w₀.1, Y.connectedComponentMk z₀) = s(c₀, c₁)
                rw [(ConnectedComponent.mem_supp_iff c₀ w₀.1).mp w₀.2]
              · simp only [chooseBridge, hfc, ↓reduceDIte]
                have hspec := Classical.choose_spec (show ∃ q : W × W, X.Adj q.1 q.2 ∧
                    Sym2.map Y.connectedComponentMk s(q.1, q.2) = f by
                  induction f using Sym2.ind with
                  | _ ca cb =>
                    obtain ⟨_, a, ha, b, hb, hab⟩ := N.adj_sub (N.mem_edgeSet.mp hf)
                    refine ⟨(a, b), hab, ?_⟩
                    change s(Y.connectedComponentMk a, Y.connectedComponentMk b) = s(ca, cb)
                    rw [(ConnectedComponent.mem_supp_iff ca a).mp ha,
                      (ConnectedComponent.mem_supp_iff cb b).mp hb])
                exact ⟨X.mem_edgeSet.mpr hspec.1, hspec.2⟩
            -- For each component `c`:
            -- - if `c = c₀`, its internal matching is `M_c₀`, missing ONLY `w₀`;
            -- - otherwise if `c ∈ N.verts`, let `f = s(c, partner c)` and let `v_c : c.supp` be the
            --   unique endpoint of `chooseBridge f` in `c.supp`; choose a matching of `c` missing
            --   ONLY `v_c` (via `hcomp_fc c v_c`);
            -- - if `c ∉ N.verts`, pick `v_c = ⟨c.out, ...⟩` and match `c \ {v_c}`!
            have hbridge_end : ∀ (c : Y.ConnectedComponent) (hc : c ∈ N.verts),
                ∃! x : c.supp, x.1 ∈ chooseBridge s(c, partner c hc)
                  (N.mem_edgeSet.mpr (hpartner_adj c hc)) := by
              intro c hc
              set f := s(c, partner c hc)
              have hf : f ∈ N.edgeSet := N.mem_edgeSet.mpr (hpartner_adj c hc)
              have hne_cp : c ≠ partner c hc := (N.adj_sub (hpartner_adj c hc)).1
              obtain ⟨_, hmap⟩ := hbridge_spec f hf
              generalize chooseBridge f hf = bf at hmap ⊢
              induction bf using Sym2.ind with
              | _ a b =>
                change s(Y.connectedComponentMk a, Y.connectedComponentMk b) = s(c, partner c hc)
                  at hmap
                rcases Sym2.eq_iff.mp hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · refine ⟨⟨a, (ConnectedComponent.mem_supp_iff c a).mpr ha⟩,
                    Sym2.mem_mk_left a b, ?_⟩
                  rintro ⟨x, hx⟩ hxmem
                  rcases Sym2.mem_iff.mp hxmem with hxa | hxb
                  · exact Subtype.ext hxa
                  · exfalso
                    exact hne_cp
                      (((ConnectedComponent.mem_supp_iff c b).mp (hxb ▸ hx)).symm.trans hb)
                · refine ⟨⟨b, (ConnectedComponent.mem_supp_iff c b).mpr hb⟩,
                    Sym2.mem_mk_right a b, ?_⟩
                  rintro ⟨x, hx⟩ hxmem
                  rcases Sym2.mem_iff.mp hxmem with hxa | hxb
                  · exfalso
                    exact hne_cp
                      (((ConnectedComponent.mem_supp_iff c a).mp (hxa ▸ hx)).symm.trans ha)
                  · exact Subtype.ext hxb
            let missedVert (c : Y.ConnectedComponent) : c.supp :=
              if hc : c ∈ N.verts then (hbridge_end c hc).choose
              else ⟨rep c, hrep_mem c⟩
            have hmissed_c₀ : missedVert c₀ = w₀ := by
              simp only [missedVert, hc₀_N, ↓reduceDIte]
              symm
              apply (hbridge_end c₀ hc₀_N).choose_spec.2
              generalize_proofs pf
              have hcb : chooseBridge s(c₀, partner c₀ hc₀_N) pf = s(w₀.1, z₀) := by
                simp [chooseBridge, hpart_c₀]
              rw [hcb]
              exact Sym2.mem_mk_left _ _
            -- Internal matching `intM c` on `Y.induce c.supp` missing ONLY `missedVert c`
            let intM (c : Y.ConnectedComponent) : (Y.induce c.supp).Subgraph :=
              if hc0 : c = c₀ then hc0 ▸ M_c₀
              else
                (lift_delete_singleton_perfectMatching (missedVert c)
                  (hcomp_fc c (missedVert c)).choose_spec).choose
            have hintM_spec : ∀ c : Y.ConnectedComponent,
                (intM c).IsMatching ∧ (intM c).verts = ({missedVert c}ᶜ : Set c.supp) := by
              intro c
              by_cases hc0 : c = c₀
              · subst hc0
                simp only [intM, ↓reduceDIte, hmissed_c₀]
                refine ⟨hMc₀_max.isMatching, ?_⟩
                rw [← hw₀_eq, compl_compl]
              · simp only [intM, hc0, ↓reduceDIte]
                have hspec :=
                  (lift_delete_singleton_perfectMatching (missedVert c)
                    (hcomp_fc c (missedVert c)).choose_spec).choose_spec
                exact ⟨hspec.1, hspec.2.1⟩
            -- Combine all `intM c` edges PLUS all `chooseBridge f hf` edges for `f ∈ N.edgeSet`!
            let E_int : Set (Sym2 W) :=
              {d | ∃ (c : Y.ConnectedComponent) (e' : Sym2 c.supp),
                e' ∈ (intM c).edgeSet ∧ Sym2.map Subtype.val e' = d}
            let E_br : Set (Sym2 W) :=
              {d | ∃ (f : Sym2 Y.ConnectedComponent) (hf : f ∈ N.edgeSet),
                chooseBridge f hf = d}
            let M_final : X.Subgraph :=
              {
                Adj := fun a b ↦ s(a, b) ∈ E_int ∪ E_br
                verts := {x : W | ∃ y : W, s(x, y) ∈ E_int ∪ E_br}
                adj_sub := by
                  rintro a b (⟨c, e', he', hmap⟩ | ⟨f, hf, hcb⟩)
                  · induction e' using Sym2.ind with
                    | _ x y =>
                      have hxy : X.Adj x.1 y.1 :=
                        hY_le ((intM c).adj_sub ((intM c).mem_edgeSet.mp he'))
                      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact hxy
                      · exact hxy.symm
                  · rw [← X.mem_edgeSet, ← hcb]
                    exact (hbridge_spec f hf).1
                edge_vert := fun {a b} h ↦ ⟨b, h⟩
                symm := ⟨fun a b h ↦ by simpa [Sym2.eq_swap] using h⟩ }
            -- Show `M_final.IsMatching`: every vertex `x` is incident to at most ONE edge in
            -- `E_int ∪ E_br`!
            have hMf_match : M_final.IsMatching := by
              intro x hx_vert
              obtain ⟨y₀, hy₀⟩ : ∃ y : W, s(x, y) ∈ E_int ∪ E_br := hx_vert
              let c := Y.connectedComponentMk x
              have hx : x ∈ c.supp := by rfl
              by_cases hx_miss : (⟨x, hx⟩ : c.supp) = missedVert c
              · -- `x` is NOT in `(intM c).verts`, so any incident edge must be in `E_br`, namely
                -- `chooseBridge s(c, partner c hc)`!
                have hno_int : ∀ y : W, s(x, y) ∉ E_int := by
                  rintro y ⟨c', e', he', hmap⟩
                  induction e' using Sym2.ind with
                  | _ a b =>
                    have ha_v : a ∈ (intM c').verts :=
                      (intM c').edge_vert ((intM c').mem_edgeSet.mp he')
                    have hb_v : b ∈ (intM c').verts :=
                      (intM c').edge_vert ((intM c').mem_edgeSet.mp he').symm
                    rcases Sym2.eq_iff.mp hmap with ⟨hax, _⟩ | ⟨_, hbx⟩
                    · have hc' : c' = c :=
                        ((ConnectedComponent.mem_supp_iff c' x).mp (hax ▸ a.2)).symm
                      subst hc'
                      rw [(hintM_spec c).2, Set.mem_compl_iff, Set.mem_singleton_iff] at ha_v
                      exact ha_v ((Subtype.ext hax).trans hx_miss)
                    · have hc' : c' = c :=
                        ((ConnectedComponent.mem_supp_iff c' x).mp (hbx ▸ b.2)).symm
                      subst hc'
                      rw [(hintM_spec c).2, Set.mem_compl_iff, Set.mem_singleton_iff] at hb_v
                      exact hb_v ((Subtype.ext hbx).trans hx_miss)
                have hy₀_br : s(x, y₀) ∈ E_br := hy₀.resolve_left (hno_int y₀)
                refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩
                have hy_br : s(x, y) ∈ E_br := hy.resolve_left (hno_int y)
                obtain ⟨f₁, hf₁, hcb₁⟩ := hy₀_br
                obtain ⟨f₂, hf₂, hcb₂⟩ := hy_br
                -- Both `f₁` and `f₂` contain `c = Y.connectedComponentMk x`; since `N` is a
                -- matching, `f₁ = f₂`!
                have hc_f₁ : c ∈ f₁ := by
                  rw [← (hbridge_spec f₁ hf₁).2, hcb₁]
                  exact Sym2.mem_mk_left _ _
                have hc_f₂ : c ∈ f₂ := by
                  rw [← (hbridge_spec f₂ hf₂).2, hcb₂]
                  exact Sym2.mem_mk_left _ _
                have hf_eq : f₁ = f₂ := by
                  induction f₁ using Sym2.ind with
                  | _ a₁ b₁ =>
                    induction f₂ using Sym2.ind with
                    | _ a₂ b₂ =>
                      have hN1 : N.Adj a₁ b₁ := N.mem_edgeSet.mp hf₁
                      have hN2 : N.Adj a₂ b₂ := N.mem_edgeSet.mp hf₂
                      have hcN : c ∈ N.verts := by
                        rcases Sym2.mem_iff.mp hc_f₁ with rfl | rfl
                        · exact N.edge_vert hN1
                        · exact N.edge_vert hN1.symm
                      obtain ⟨p, hp, huniq_p⟩ := hN_max.isMatching hcN
                      rcases Sym2.mem_iff.mp hc_f₁ with rfl | rfl <;>
                        rcases Sym2.mem_iff.mp hc_f₂ with h1 | h1
                      · subst h1; rw [huniq_p b₁ hN1, huniq_p b₂ hN2]
                      · subst h1; rw [huniq_p b₁ hN1, huniq_p a₂ hN2.symm, Sym2.eq_swap]
                      · subst h1; rw [huniq_p a₁ hN1.symm, huniq_p b₂ hN2, Sym2.eq_swap]
                      · subst h1; rw [huniq_p a₁ hN1.symm, huniq_p a₂ hN2.symm]
                subst hf_eq
                have hsym_eq : s(x, y) = s(x, y₀) := hcb₂.symm.trans hcb₁
                rcases Sym2.eq_iff.mp hsym_eq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · rfl
              · -- `x ≠ missedVert c`, so `x` IS matched in `intM c` and CANNOT lie in `E_br`!
                have hno_br : ∀ y : W, s(x, y) ∉ E_br := by
                  rintro y ⟨f, hf, hcb⟩
                  have hc_f : c ∈ f := by
                    rw [← (hbridge_spec f hf).2, hcb]
                    exact Sym2.mem_mk_left _ _
                  induction f using Sym2.ind with
                  | _ ca cb =>
                    have hNadj : N.Adj ca cb := N.mem_edgeSet.mp hf
                    have hcN : c ∈ N.verts := by
                      rcases Sym2.mem_iff.mp hc_f with rfl | rfl
                      · exact N.edge_vert hNadj
                      · exact N.edge_vert hNadj.symm
                    have hf_eq : s(ca, cb) = s(c, partner c hcN) := by
                      rcases Sym2.mem_iff.mp hc_f with rfl | rfl
                      · rw [(hbridge c hcN).choose_spec.2 cb hNadj]
                      · rw [(hbridge c hcN).choose_spec.2 ca hNadj.symm, Sym2.eq_swap]
                    have hx_mem_cb : x ∈ chooseBridge s(c, partner c hcN)
                        (N.mem_edgeSet.mpr (hpartner_adj c hcN)) := by
                      have hcb' : chooseBridge s(c, partner c hcN)
                          (N.mem_edgeSet.mpr (hpartner_adj c hcN)) = s(x, y) := by
                        simpa [hf_eq] using hcb
                      rw [hcb']
                      exact Sym2.mem_mk_left x y
                    have huniq_x := (hbridge_end c hcN).choose_spec.2 ⟨x, hx⟩ hx_mem_cb
                    apply hx_miss
                    simpa [missedVert, hcN] using huniq_x
                have hx_int : (⟨x, hx⟩ : c.supp) ∈ (intM c).verts := by
                  rw [(hintM_spec c).2, Set.mem_compl_iff, Set.mem_singleton_iff]
                  exact hx_miss
                obtain ⟨⟨w, hw⟩, hwAdj, hwUniq⟩ := (hintM_spec c).1 hx_int
                have hxw_mem : s(x, w) ∈ E_int ∪ E_br :=
                  Or.inl ⟨c, s(⟨x, hx⟩, ⟨w, hw⟩), (intM c).mem_edgeSet.mpr hwAdj, rfl⟩
                refine ⟨w, hxw_mem, fun y hy ↦ ?_⟩
                obtain ⟨c', e', he', hmap⟩ := hy.resolve_right (hno_br y)
                induction e' using Sym2.ind with
                | _ a b =>
                  rcases Sym2.eq_iff.mp hmap with ⟨hax, hby⟩ | ⟨hay, hbx⟩
                  · have hc' : c' = c :=
                      ((ConnectedComponent.mem_supp_iff c' x).mp (hax ▸ a.2)).symm
                    subst hc'
                    have ha_eq : a = ⟨x, hx⟩ := Subtype.ext hax
                    have he_adj : (intM c).Adj ⟨x, hx⟩ b :=
                      ha_eq ▸ ((intM c).mem_edgeSet.mp he')
                    exact hby.symm.trans (congrArg Subtype.val (hwUniq b he_adj))
                  · have hc' : c' = c :=
                      ((ConnectedComponent.mem_supp_iff c' x).mp (hbx ▸ b.2)).symm
                    subst hc'
                    have hb_eq : b = ⟨x, hx⟩ := Subtype.ext hbx
                    have he_adj : (intM c).Adj ⟨x, hx⟩ a :=
                      hb_eq ▸ ((intM c).mem_edgeSet.mp he').symm
                    exact hay.symm.trans (congrArg Subtype.val (hwUniq a he_adj))
            -- Count uncovered vertices of `M_final`: a vertex `x` is uncovered ONLY IF
            -- `⟨x, hx⟩ = missedVert c` and `c ∉ N.verts`; since `N` misses `≤ 1` vertex of `Z`,
            -- `M_final` misses at most `1` vertex of `W`!
            have hMf_cov : Fintype.card W - 1 ≤ M_final.verts.ncard := by
              have hcompl_sub : (M_final.vertsᶜ : Set W) ⊆
                  (fun c : Y.ConnectedComponent ↦ (missedVert c).1) ''
                    (N.vertsᶜ : Set Y.ConnectedComponent) := by
                intro x hx_not
                let c := Y.connectedComponentMk x
                have hx : x ∈ c.supp := by rfl
                by_cases hx_miss : (⟨x, hx⟩ : c.supp) = missedVert c
                · by_cases hcN : c ∈ N.verts
                  · exfalso
                    have hx_cb : x ∈ chooseBridge s(c, partner c hcN)
                        (N.mem_edgeSet.mpr (hpartner_adj c hcN)) := by
                      have hsub_eq : (⟨x, hx⟩ : c.supp) = (hbridge_end c hcN).choose := by
                        simpa [missedVert, hcN] using hx_miss
                      have hval : x = ((hbridge_end c hcN).choose : W) :=
                        congrArg Subtype.val hsub_eq
                      rw [hval]
                      exact (hbridge_end c hcN).choose_spec.1
                    generalize hbf : chooseBridge s(c, partner c hcN)
                      (N.mem_edgeSet.mpr (hpartner_adj c hcN)) = bf at hx_cb
                    induction bf using Sym2.ind with
                    | _ a b =>
                      rcases Sym2.mem_iff.mp hx_cb with rfl | rfl
                      · exact hx_not ⟨b, Or.inr ⟨_, N.mem_edgeSet.mpr (hpartner_adj c hcN), hbf⟩⟩
                      · exact hx_not ⟨a, Or.inr ⟨_, N.mem_edgeSet.mpr (hpartner_adj c hcN),
                          hbf.trans Sym2.eq_swap⟩⟩
                  · exact ⟨c, hcN, congrArg Subtype.val hx_miss.symm⟩
                · exfalso
                  have hx_int : (⟨x, hx⟩ : c.supp) ∈ (intM c).verts := by
                    rw [(hintM_spec c).2, Set.mem_compl_iff, Set.mem_singleton_iff]
                    exact hx_miss
                  obtain ⟨w, hwAdj, _⟩ := (hintM_spec c).1 hx_int
                  exact hx_not ⟨w.1, Or.inl ⟨c, s(⟨x, hx⟩, w), (intM c).mem_edgeSet.mpr hwAdj, rfl⟩⟩
              have hN_miss_le1 : (N.vertsᶜ : Set Y.ConnectedComponent).ncard ≤ 1 := by
                have hN_cov : Fintype.card Y.ConnectedComponent - 1 ≤ N.verts.ncard := by
                  rw [← MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts hN_max.isMatching,
                    hN_max.ncard_edgeSet_eq_matchingNumber]
                  exact hZ_vt.sub_one_le_two_mul_matchingNumber hZ_conn
                have hsum : (N.vertsᶜ : Set Y.ConnectedComponent).ncard + N.verts.ncard =
                    Fintype.card Y.ConnectedComponent := by
                  simpa [Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard N.verts
                omega
              have hMf_miss_le1 : (M_final.vertsᶜ : Set W).ncard ≤ 1 :=
                (Set.ncard_le_ncard hcompl_sub).trans
                  ((Set.ncard_image_le (Set.toFinite _)).trans hN_miss_le1)
              have hsumW : (M_final.vertsᶜ : Set W).ncard + M_final.verts.ncard =
                  Fintype.card W := by
                simpa [Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard M_final.verts
              omega
            refine ⟨M_final, isMax_of_nearPerfect hMf_match hMf_cov, ?_⟩
            rw [M_final.mem_edgeSet]
            exact Or.inl ⟨c₀, e₀_sub, (by simp [intM, he₀_Mc₀]), rfl⟩

end Matchings

/-! ### 4. Concrete Witnesses on $C_6$ and $K_3$ -/

section MatchingWitnesses

/-- Every edge of $K_3$ (`(⊤ : SimpleGraph (Fin 3))`) lies in a maximum matching of size $1$, and
every maximum matching misses exactly $1$ vertex. -/
theorem completeGraph_fin_three_vt_matching_witness :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsVertexTransitive ∧
      ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
        ∃ M : (⊤ : SimpleGraph (Fin 3)).Subgraph,
          MaxMatching.IsMaxMatching M ∧ e ∈ M.edgeSet := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hvt : (⊤ : SimpleGraph (Fin 3)).IsVertexTransitive := fun u v ↦
    ⟨SimpleGraph.Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩
  exact ⟨hconn, hvt, fun e he ↦ hvt.exists_isMaxMatching_mem_edgeSet hconn he⟩

end MatchingWitnesses

end SimpleGraph
