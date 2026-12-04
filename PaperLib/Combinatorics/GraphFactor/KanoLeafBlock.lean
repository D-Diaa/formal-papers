module

public import PaperLib.Combinatorics.GraphFactor.LovaszFactor
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Bridgeless Leaf-Block Extraction and Kano's Pending-Bridge Factor Lemmas

This module develops two structural ingredients for Kano's component-regular `{k - 1, k}`-factor
theorem on odd-regular graphs:

1. **Minimal bridgeless leaf-block extraction**
   (`SimpleGraph.exists_bridgeless_leafBlock_of_isBridge`): every finite connected simple graph
   containing a bridge admits a nonempty proper vertex subset `B` whose induced subgraph
   `H.induce B` is connected and bridgeless and is joined to `Bᶜ` by a unique cross-edge.
2. **Middle-band pending-bridge `(g, f)`-factor and `2m`-factor lemmas** on finite connected
   bridgeless simple graphs `B` with `Odd R`, `Odd d`, `3 ≤ d`, and `R ≤ 3 * d ≤ 2 * R`
   (`SimpleGraph.hasGFFactor_pendingBridge_closed`,
   `SimpleGraph.hasGFFactor_pendingBridge_leaf_unused_pos`,
   `SimpleGraph.exists_isKFactor_pendingBridge_leaf_zero`,
   `SimpleGraph.hasGFFactor_pendingBridge_leaf_used`).

## Main declarations

- `SimpleGraph.orderedEdgeCount_eq_one_iff`,
  `SimpleGraph.one_le_orderedEdgeCount_compl_of_connected`,
  `SimpleGraph.isBridge_of_orderedEdgeCount_compl_eq_one`,
  `SimpleGraph.two_le_orderedEdgeCount_compl_of_bridgeless`: cross-edge cut bounds for connected
  and bridgeless graphs.
- `SimpleGraph.exists_bridgeless_leafBlock_of_isBridge`,
  `SimpleGraph.ncard_neighborSet_induce_of_unique_cross_edge`: minimal bridgeless leaf-block
  extraction and induced neighborhood-cardinality splitting across a unique boundary bridge.
- `SimpleGraph.pendingBridgeUsedCap`,
  `SimpleGraph.hasGFFactor_pendingBridge_closed`,
  `SimpleGraph.hasGFFactor_pendingBridge_leaf_unused_pos`,
  `SimpleGraph.exists_isKFactor_pendingBridge_leaf_zero`,
  `SimpleGraph.hasGFFactor_pendingBridge_leaf_used`: Lovász and Tutte existence lemmas for
  closed blocks and leaf blocks with unused or used boundary bridges.
-/

public section

namespace SimpleGraph

section LeafBlockExtraction

variable {V : Type*}

private theorem reachable_induce_of_closed {W : Type*} {H' H : SimpleGraph W} (hle : H' ≤ H)
    {s : Set W} (hcl : ∀ ⦃a b⦄, a ∈ s → H'.Adj a b → b ∈ s) {a b : W} (ha : a ∈ s)
    (hb : b ∈ s) (hr : H'.Reachable a b) : (H.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | @cons u w _ hadj _ ih =>
    have hw : w ∈ s := hcl ha hadj
    exact (Adj.reachable (show (H.induce s).Adj ⟨u, ha⟩ ⟨w, hw⟩ from hle hadj)).trans (ih hw hb)

private theorem exists_cross_adj_of_walk {W : Type*} {G : SimpleGraph W} {A : Set W}
    {a b : W} (p : G.Walk a b) (ha : a ∈ A) (hb : b ∈ Aᶜ) :
    ∃ u ∈ A, ∃ v ∈ Aᶜ, G.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u w _ hadj _ ih =>
    by_cases hw : w ∈ A
    · exact ih hw hb
    · exact ⟨u, ha, w, hw, hadj⟩

/-- `G.orderedEdgeCount A B = 1` holds if and only if there is a unique ordered adjacent pair
`(u, v) ∈ A × B`. -/
theorem orderedEdgeCount_eq_one_iff {G : SimpleGraph V} {A B : Set V} :
    G.orderedEdgeCount' A B = 1 ↔
      ∃ u ∈ A, ∃ v ∈ B, G.Adj u v ∧ ∀ z ∈ A, ∀ w ∈ B, G.Adj z w → z = u ∧ w = v := by
  rw [orderedEdgeCount_def', Set.ncard_eq_one]
  constructor
  · rintro ⟨⟨u, v⟩, hp⟩
    have huv : (u, v) ∈ {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2} := by
      rw [hp]; exact Set.mem_singleton _
    refine ⟨u, huv.1, v, huv.2.1, huv.2.2, fun z hz w hw hzw ↦ ?_⟩
    have hmem : (z, w) ∈ ({(u, v)} : Set (V × V)) := hp ▸ ⟨hz, hw, hzw⟩
    exact Prod.mk.inj (Set.mem_singleton_iff.mp hmem)
  · rintro ⟨u, hu, v, hv, huv, huniq⟩
    refine ⟨(u, v), Set.ext fun ⟨z, w⟩ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hz, hw, hzw⟩ ↦ huniq z hz w hw hzw,
      fun ⟨rfl, rfl⟩ ↦ ⟨hu, hv, huv⟩⟩

/-- In a finite connected graph `G`, every nonempty proper vertex subset `A` sends at least one
edge to `Aᶜ`. -/
theorem one_le_orderedEdgeCount_compl_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {A : Set V} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    1 ≤ G.orderedEdgeCount' A Aᶜ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hAc
  obtain ⟨p⟩ := hconn.preconnected a b
  obtain ⟨u, hu, v, hv, huv⟩ := exists_cross_adj_of_walk p ha hb
  rw [orderedEdgeCount_def']
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨(u, v), hu, hv, huv⟩)

/-- If `(u, v)` is the unique cross-edge between `A` and `Aᶜ` in `G`, then `s(u, v)` is a bridge
of `G`. -/
theorem isBridge_of_orderedEdgeCount_compl_eq_one {G : SimpleGraph V} {A : Set V}
    {u v : V} (hu : u ∈ A) (hv : v ∈ Aᶜ) (huv : G.Adj u v)
    (hone : G.orderedEdgeCount' A Aᶜ = 1) : G.IsBridge s(u, v) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨u', -, v', -, -, huniq⟩ := orderedEdgeCount_eq_one_iff.mp hone
  obtain ⟨rfl, rfl⟩ := huniq u hu v hv huv
  obtain ⟨z, hz, w, hw, hzw⟩ := exists_cross_adj_of_walk p hu hv
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hzw
  obtain ⟨rfl, rfl⟩ := huniq z hz w hw hzw.1
  exact hzw.2 rfl

/-- In a finite connected bridgeless graph `G`, every nonempty proper vertex subset `A` sends at
least two edges to `Aᶜ`. -/
theorem two_le_orderedEdgeCount_compl_of_bridgeless [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbr : ∀ x y, G.Adj x y → ¬ G.IsBridge s(x, y))
    {A : Set V} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    2 ≤ G.orderedEdgeCount' A Aᶜ := by
  have h1 : 1 ≤ G.orderedEdgeCount' A Aᶜ :=
    one_le_orderedEdgeCount_compl_of_connected hconn hA hAc
  by_contra hlt
  have heq : G.orderedEdgeCount' A Aᶜ = 1 := by omega
  obtain ⟨u, hu, v, hv, huv, -⟩ := orderedEdgeCount_eq_one_iff.mp heq
  exact hbr u v huv (isBridge_of_orderedEdgeCount_compl_eq_one hu hv huv heq)

private theorem bridge_split_sides {W : Type*} {G : SimpleGraph W}
    (hconn : G.Connected) {x y : W} (hxy : G.Adj x y) (hbr : G.IsBridge s(x, y)) :
    let U : Set W := {z | (G.deleteEdges {s(x, y)}).Reachable x z}
    x ∈ U ∧ y ∈ Uᶜ ∧ (G.induce U).Connected ∧ (G.induce Uᶜ).Connected ∧
      G.orderedEdgeCount' U Uᶜ = 1 := by
  intro U
  let G' := G.deleteEdges {s(x, y)}
  have hxU : x ∈ U := Reachable.refl x
  have hyUc : y ∈ Uᶜ := isBridge_iff.mp hbr
  have hclU : ∀ ⦃a b⦄, a ∈ U → G'.Adj a b → b ∈ U := fun _ _ ha hab ↦ ha.trans hab.reachable
  have hconnU : (G.induce U).Connected :=
    { preconnected := fun a b ↦
        reachable_induce_of_closed (deleteEdges_le _) hclU a.2 b.2 (a.2.symm.trans b.2)
      nonempty := ⟨⟨x, hxU⟩⟩ }
  have hreach_or : ∀ z : W, G'.Reachable x z ∨ G'.Reachable y z := by
    have step : ∀ {w z : W}, G.Walk w z →
        (G'.Reachable x w ∨ G'.Reachable y w) → (G'.Reachable x z ∨ G'.Reachable y z) := by
      intro w z p
      induction p with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        intro ha
        apply ih
        by_cases hne : s(a, b) = s(x, y)
        · rcases Sym2.eq_iff.mp hne with ⟨_, hby⟩ | ⟨_, hbx⟩
          · subst hby; exact .inr (Reachable.refl _)
          · subst hbx; exact .inl (Reachable.refl _)
        · have hab' : G'.Adj a b :=
            deleteEdges_adj.mpr ⟨hab, Set.mem_singleton_iff.not.mpr hne⟩
          exact ha.imp (·.trans hab'.reachable) (·.trans hab'.reachable)
    intro z
    obtain ⟨p⟩ := hconn.preconnected x z
    exact step p (.inl (Reachable.refl x))
  have hUc_eq : ∀ z : W, z ∈ Uᶜ ↔ G'.Reachable y z := fun z ↦
    ⟨fun hz ↦ (hreach_or z).resolve_left hz,
      fun hyz hxz ↦ hyUc (hxz.trans hyz.symm)⟩
  have hclUc : ∀ ⦃a b⦄, a ∈ Uᶜ → G'.Adj a b → b ∈ Uᶜ := fun a b ha hab ↦
    (hUc_eq b).mpr (((hUc_eq a).mp ha).trans hab.reachable)
  have hconnUc : (G.induce Uᶜ).Connected :=
    { preconnected := fun a b ↦ reachable_induce_of_closed (deleteEdges_le _) hclUc a.2 b.2
        (((hUc_eq a.1).mp a.2).symm.trans ((hUc_eq b.1).mp b.2))
      nonempty := ⟨⟨y, hyUc⟩⟩ }
  have hone : G.orderedEdgeCount' U Uᶜ = 1 := by
    refine orderedEdgeCount_eq_one_iff.mpr ⟨x, hxU, y, hyUc, hxy, fun z hz w hw hzw ↦ ?_⟩
    by_cases hne : s(z, w) = s(x, y)
    · rcases Sym2.eq_iff.mp hne with ⟨hzx, hwy⟩ | ⟨hzy, hwx⟩
      · exact ⟨hzx, hwy⟩
      · exact (hyUc (hzy ▸ hz)).elim
    · have hzw' : G'.Adj z w :=
        deleteEdges_adj.mpr ⟨hzw, Set.mem_singleton_iff.not.mpr hne⟩
      exact (hw (hz.trans hzw'.reachable)).elim
  exact ⟨hxU, hyUc, hconnU, hconnUc, hone⟩

/-- **Minimal bridgeless leaf-block extraction**: in any finite connected graph `H` containing a
bridge `s(x, y)`, there exists a nonempty proper vertex subset `B` such that `H.induce B` is
connected and bridgeless and `H` has a unique cross-edge joining `B` to `Bᶜ`. -/
theorem exists_bridgeless_leafBlock_of_isBridge [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) {x y : V} (hxy : H.Adj x y) (hbridge : H.IsBridge s(x, y)) :
    ∃ B : Set V, B.Nonempty ∧ Bᶜ.Nonempty ∧ (H.induce B).Connected ∧
      (∀ a b : B, (H.induce B).Adj a b → ¬ (H.induce B).IsBridge s(a, b)) ∧
      ∃ u ∈ B, ∃ v ∈ Bᶜ, H.Adj u v ∧ ∀ z ∈ B, ∀ w ∈ Bᶜ, H.Adj z w → z = u ∧ w = v := by
  classical
  let P : Set V → Prop := fun A ↦
    A.Nonempty ∧ Aᶜ.Nonempty ∧ (H.induce A).Connected ∧ H.orderedEdgeCount' A Aᶜ = 1
  obtain ⟨hx0, hy0, hconn0, -, hone0⟩ := bridge_split_sides hconn hxy hbridge
  have hex : ∃ n : ℕ, ∃ B : Set V, P B ∧ B.ncard = n :=
    ⟨_, _, ⟨⟨x, hx0⟩, ⟨y, hy0⟩, hconn0, hone0⟩, rfl⟩
  obtain ⟨B, ⟨hB_ne, hBc_ne, hB_conn, hB_one⟩, hB_card⟩ := Nat.find_spec hex
  have hB_min : ∀ A : Set V, P A → B.ncard ≤ A.ncard := fun A hPA ↦
    hB_card ▸ Nat.find_min' hex ⟨A, hPA, rfl⟩
  refine ⟨B, hB_ne, hBc_ne, hB_conn, ?_, orderedEdgeCount_eq_one_iff.mp hB_one⟩
  intro a b hab hbrB
  obtain ⟨ha1, hb2, hU1_conn, hU2_conn, hU_one⟩ := bridge_split_sides hB_conn hab hbrB
  set U₁ : Set B := {z : B | ((H.induce B).deleteEdges {s(a, b)}).Reachable a z}
  let B₁ : Set V := Subtype.val '' U₁
  let B₂ : Set V := Subtype.val '' U₁ᶜ
  have hB1_sub : B₁ ⊆ B := Subtype.coe_image_subset B U₁
  have hB2_sub : B₂ ⊆ B := Subtype.coe_image_subset B U₁ᶜ
  have hdisj12 : Disjoint B₁ B₂ := Set.disjoint_image_of_injective Subtype.val_injective
    disjoint_compl_right
  have hunion12 : B₁ ∪ B₂ = B := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, Subtype.range_coe]
  have hcard_sum : B₁.ncard + B₂.ncard = B.ncard := by
    rw [← hunion12, Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _)]
  have hB1_ne : B₁.Nonempty := ⟨a.1, a, ha1, rfl⟩
  have hB2_ne : B₂.Nonempty := ⟨b.1, b, hb2, rfl⟩
  have hB1_pos : 1 ≤ B₁.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hB1_ne)
  have hB2_pos : 1 ≤ B₂.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hB2_ne)
  have hB1c_ne : B₁ᶜ.Nonempty := hBc_ne.mono (Set.compl_subset_compl.mpr hB1_sub)
  have hB2c_ne : B₂ᶜ.Nonempty := hBc_ne.mono (Set.compl_subset_compl.mpr hB2_sub)
  have lift_conn : ∀ U : Set B, ((H.induce B).induce U).Connected →
      (H.induce (Subtype.val '' U)).Connected := by
    intro U hUc
    let f : ((H.induce B).induce U) →g H.induce (Subtype.val '' U) :=
      { toFun := fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩
        map_rel' := fun h ↦ h }
    have hsurj : Function.Surjective f := by
      rintro ⟨w, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
    refine { preconnected := fun x y ↦ ?_, nonempty := hUc.nonempty.map f }
    obtain ⟨x', rfl⟩ := hsurj x; obtain ⟨y', rfl⟩ := hsurj y
    obtain ⟨p⟩ := hUc.preconnected x' y'
    exact ⟨p.map f⟩
  have hB1_conn : (H.induce B₁).Connected := lift_conn U₁ hU1_conn
  have hB2_conn : (H.induce B₂).Connected := lift_conn U₁ᶜ hU2_conn
  have hcross12 : H.orderedEdgeCount' B₁ B₂ = 1 := by
    obtain ⟨u0, hu0, v0, hv0, huv0, huniq0⟩ := orderedEdgeCount_eq_one_iff.mp hU_one
    refine orderedEdgeCount_eq_one_iff.mpr
      ⟨u0.1, ⟨u0, hu0, rfl⟩, v0.1, ⟨v0, hv0, rfl⟩, huv0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    obtain ⟨rfl, rfl⟩ := huniq0 z hz w hw hzw
    exact ⟨rfl, rfl⟩
  have hsplit_Bc : H.orderedEdgeCount' B₁ Bᶜ + H.orderedEdgeCount' B₂ Bᶜ = 1 := by
    rw [← orderedEdgeCount_union_left H Bᶜ hdisj12, hunion12, hB_one]
  have hB1c_eq : B₁ᶜ = B₂ ∪ Bᶜ := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hz; by_cases hzB : z ∈ B
      · have : z ∈ B₁ ∪ B₂ := hunion12.symm ▸ hzB
        exact Or.inl (this.resolve_left hz)
      · exact Or.inr hzB
    · rintro (hz2 | hzBc) hz1
      · exact Set.disjoint_left.mp hdisj12 hz1 hz2
      · exact hzBc (hB1_sub hz1)
  have hB2c_eq : B₂ᶜ = B₁ ∪ Bᶜ := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hz; by_cases hzB : z ∈ B
      · have : z ∈ B₁ ∪ B₂ := hunion12.symm ▸ hzB
        exact Or.inl (this.resolve_right hz)
      · exact Or.inr hzB
    · rintro (hz1 | hzBc) hz2
      · exact Set.disjoint_left.mp hdisj12 hz1 hz2
      · exact hzBc (hB2_sub hz2)
  have hdisj2c : Disjoint B₂ Bᶜ := Set.disjoint_left.mpr fun _ hz2 hzc ↦ hzc (hB2_sub hz2)
  have hdisj1c : Disjoint B₁ Bᶜ := Set.disjoint_left.mpr fun _ hz1 hzc ↦ hzc (hB1_sub hz1)
  rcases Nat.eq_zero_or_pos (H.orderedEdgeCount' B₁ Bᶜ) with h0 | hpos
  · have hone1 : H.orderedEdgeCount' B₁ B₁ᶜ = 1 := by
      rw [hB1c_eq, orderedEdgeCount_union_right H B₁ hdisj2c, hcross12, h0]
    have hle := hB_min B₁ ⟨hB1_ne, hB1c_ne, hB1_conn, hone1⟩
    omega
  · have h0' : H.orderedEdgeCount' B₂ Bᶜ = 0 := by omega
    have hone2 : H.orderedEdgeCount' B₂ B₂ᶜ = 1 := by
      rw [hB2c_eq, orderedEdgeCount_union_right H B₂ hdisj1c,
        orderedEdgeCount_comm H B₂ B₁, hcross12, h0']
    have hle := hB_min B₂ ⟨hB2_ne, hB2c_ne, hB2_conn, hone2⟩
    omega

/-- Across a cut `(B, Bᶜ)` with a unique cross-edge `(u, v)`, the neighborhood cardinality in
`H.induce B` of `z : B` differs from `(H.neighborSet z.1).ncard` by `1` at `u` and `0` elsewhere.
-/
theorem ncard_neighborSet_induce_of_unique_cross_edge [Finite V] [DecidableEq V]
    {H : SimpleGraph V} {B : Set V} {u v : V} (hu : u ∈ B) (hv : v ∈ Bᶜ) (huv : H.Adj u v)
    (huniq : ∀ z ∈ B, ∀ w ∈ Bᶜ, H.Adj z w → z = u ∧ w = v) (z : B) :
    ((H.induce B).neighborSet z).ncard + (if z.1 = u then 1 else 0) =
      (H.neighborSet z.1).ncard := by
  have himg : Subtype.val '' ((H.induce B).neighborSet z) = H.neighborSet z.1 ∩ B := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_inter_iff]
    exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hadj, hw⟩, fun ⟨hadj, hw⟩ ↦ ⟨hw, hadj⟩⟩
  have hncB : (H.neighborSet z.1 ∩ B).ncard = ((H.induce B).neighborSet z).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdisj : Disjoint (H.neighborSet z.1 ∩ B) (H.neighborSet z.1 ∩ Bᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hun : (H.neighborSet z.1 ∩ B) ∪ (H.neighborSet z.1 ∩ Bᶜ) = H.neighborSet z.1 := by
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  have hncBc : (H.neighborSet z.1 ∩ Bᶜ).ncard = if z.1 = u then 1 else 0 := by
    split_ifs with hzu
    · have hset : H.neighborSet z.1 ∩ Bᶜ = {v} := by
        ext w; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
        exact ⟨fun ⟨hadj, hw⟩ ↦ (huniq u hu w hw (hzu ▸ hadj)).2,
          fun hwv ↦ ⟨hzu ▸ hwv ▸ huv, hwv ▸ hv⟩⟩
      rw [hset, Set.ncard_singleton]
    · have hset : H.neighborSet z.1 ∩ Bᶜ = ∅ := by
        ext w; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun hadj hw ↦ hzu (huniq z.1 z.2 w hw hadj).1
      rw [hset, Set.ncard_empty]
  rw [← hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hncB, hncBc]

end LeafBlockExtraction

section PendingBridgeFactors

variable {V : Type*}

/-- Upper degree capacity on a leaf block `B` whose boundary bridge at `u` is included in the
factor: `d - 1` at `u` and `d` at every vertex `z ≠ u`. -/
noncomputable def pendingBridgeUsedCap (d : ℕ) (u z : V) : ℕ := by
  classical exact if z = u then d - 1 else d

/-- Value of `SimpleGraph.pendingBridgeUsedCap` at the boundary-bridge attachment vertex `u`. -/
@[simp, grind =]
theorem pendingBridgeUsedCap_self (d : ℕ) (u : V) :
    pendingBridgeUsedCap d u u = d - 1 := by
  classical simp [pendingBridgeUsedCap]

/-- Value of `SimpleGraph.pendingBridgeUsedCap` away from the boundary-bridge attachment vertex
`u`. -/
@[simp, grind =]
theorem pendingBridgeUsedCap_of_ne (d : ℕ) {u z : V} (hz : z ≠ u) :
    pendingBridgeUsedCap d u z = d := by
  classical simp [pendingBridgeUsedCap, hz]

/-- Pointwise `if`-expression form of `SimpleGraph.pendingBridgeUsedCap`. -/
theorem pendingBridgeUsedCap_eq_ite [DecidableEq V] (d : ℕ) (u z : V) :
    pendingBridgeUsedCap d u z = if z = u then d - 1 else d := by
  by_cases hz : z = u
  · subst hz; simp
  · simp [hz]

/-- Unapplied definitional form of `SimpleGraph.pendingBridgeUsedCap`. -/
theorem pendingBridgeUsedCap_def [DecidableEq V] (d : ℕ) (u : V) :
    pendingBridgeUsedCap d u = fun z ↦ if z = u then d - 1 else d :=
  funext (pendingBridgeUsedCap_eq_ite d u)

private theorem two_le_orderedEdgeCount_deletedCompVerts [Finite V] {B : SimpleGraph V}
    (hconn : B.Connected) (hbr : ∀ x y, B.Adj x y → ¬ B.IsBridge s(x, y))
    {S T : Finset V} (hST : Disjoint S T) (hne : S.Nonempty ∨ T.Nonempty)
    (C : ((⊤ : B.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent) :
    2 ≤ B.orderedEdgeCount' (deletedCompVerts C) (S : Set V) +
      B.orderedEdgeCount' (deletedCompVerts C) (T : Set V) := by
  let U : Set V := (S : Set V) ∪ (T : Set V)
  have hC_ne : (deletedCompVerts C).Nonempty := deletedCompVerts_nonempty C
  have hCc_ne : (deletedCompVerts C)ᶜ.Nonempty := by
    rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, fun hxC ↦ notMem_of_mem_deletedCompVerts hxC (Or.inl hx)⟩
    · exact ⟨x, fun hxC ↦ notMem_of_mem_deletedCompVerts hxC (Or.inr hx)⟩
  have h2 : 2 ≤ B.orderedEdgeCount' (deletedCompVerts C) (deletedCompVerts C)ᶜ :=
    two_le_orderedEdgeCount_compl_of_bridgeless hconn hbr hC_ne hCc_ne
  have heq_set : B.orderedEdgeCount' (deletedCompVerts C) (deletedCompVerts C)ᶜ =
      B.orderedEdgeCount' (deletedCompVerts C) U := by
    rw [orderedEdgeCount_def', orderedEdgeCount_def']
    congr 1; ext ⟨w, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    refine ⟨fun ⟨hw, hy, hadj⟩ ↦ ⟨hw, ?_, hadj⟩,
      fun ⟨hw, hyU, hadj⟩ ↦ ⟨hw, fun hyC ↦ notMem_of_mem_deletedCompVerts hyC hyU, hadj⟩⟩
    by_contra hyU
    exact hy (mem_deletedCompVerts_of_adj hw hadj hyU)
  rw [← orderedEdgeCount_union_right B (deletedCompVerts C) (Finset.disjoint_coe.mpr hST),
    ← heq_set]
  exact h2

private theorem deletedCompVerts_empty_eq_univ {B : SimpleGraph V}
    (hconn : B.Connected)
    (C : ((⊤ : B.Subgraph).deleteVerts ((∅ : Set V) ∪ (∅ : Set V))).coe.ConnectedComponent) :
    deletedCompVerts C = Set.univ := by
  obtain ⟨w₀, hw₀⟩ := deletedCompVerts_nonempty C
  ext z
  simp only [Set.mem_univ, iff_true]
  obtain ⟨q⟩ := hconn.preconnected w₀ z
  induction q with
  | nil => exact hw₀
  | cons hadj _ ih =>
    exact ih (mem_deletedCompVerts_of_adj hw₀ hadj (by simp))

private theorem p_eq_zero_of_isLovaszOdd [Finite V] [Nontrivial V] {B : SimpleGraph V}
    [B.LocallyFinite] (hconn : B.Connected) {R d : ℕ} (hd2 : 2 ≤ d) (hdR2 : d + 2 ≤ R)
    {p f : V → ℕ} (hdeg_lo : ∀ w, R - 1 ≤ B.degree w + p w)
    (hf_range : ∀ w, d - 1 ≤ f w ∧ f w ≤ d) {S T : Set V}
    {C : ((⊤ : B.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent}
    (hodd : B.IsLovaszOddComponent (fun z ↦ f z - p z) (fun z ↦ min (f z) (B.degree z)) S T C)
    {w : V} (hw : w ∈ deletedCompVerts C) :
    p w = 0 ∧ min (f w) (B.degree w) = f w := by
  obtain ⟨v, hwv⟩ := hconn.preconnected.exists_adj_of_nontrivial w
  have hdeg_pos : 1 ≤ B.degree w :=
    B.ncard_neighborSet w ▸ Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hwv⟩)
  have heq : f w - p w = min (f w) (B.degree w) := hodd.1 w hw
  have hlo := hdeg_lo w
  have ⟨hf1, hf2⟩ := hf_range w
  omega

private theorem weighted_lovasz_margin_ge [Finite V] {B : SimpleGraph V} [B.LocallyFinite]
    {R d : ℕ} (hd_le_R : d ≤ R) {g f : V → ℕ} {S T : Finset V} :
    let f_min : V → ℕ := fun z ↦ min (f z) (B.degree z)
    let 𝒞 := (Set.toFinite (B.lovaszOddComponents g f_min S T)).toFinset
    (∑ x ∈ S, ((R : ℤ) * f_min x - d * B.degree x)) +
      (∑ y ∈ T, ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y)) +
      (∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
        (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R)) ≤
    (R : ℤ) * ((∑ x ∈ S, (f_min x : ℤ)) + (∑ y ∈ T, ((B.degree y - g y : ℕ) : ℤ)) -
      B.orderedEdgeCount' S T - 𝒞.card) := by
  intro f_min 𝒞
  have hS : (B.orderedEdgeCount' S T : ℤ) +
      ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) S : ℤ) ≤
      ∑ x ∈ S, (B.degree x : ℤ) := by
    exact_mod_cast orderedEdgeCount_add_sum_deletedCompVerts_left_le_sum_degree B B 𝒞
  have hT : (B.orderedEdgeCount' S T : ℤ) +
      ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) T : ℤ) ≤
      ∑ y ∈ T, (B.degree y : ℤ) := by
    exact_mod_cast orderedEdgeCount_add_sum_deletedCompVerts_right_le_sum_degree B B 𝒞
  have hS_mul : (d : ℤ) * ((B.orderedEdgeCount' S T : ℤ) +
      ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) S : ℤ)) ≤
      (d : ℤ) * ∑ x ∈ S, (B.degree x : ℤ) :=
    mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg d)
  have hT_mul : ((R : ℤ) - d) * ((B.orderedEdgeCount' S T : ℤ) +
      ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) T : ℤ)) ≤
      ((R : ℤ) - d) * ∑ y ∈ T, (B.degree y : ℤ) :=
    mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr (Nat.cast_le.mpr hd_le_R))
  have hexpS : (∑ x ∈ S, ((R : ℤ) * f_min x - d * B.degree x)) =
      (R : ℤ) * (∑ x ∈ S, (f_min x : ℤ)) - (d : ℤ) * ∑ x ∈ S, (B.degree x : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hexpT : (∑ y ∈ T, ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y)) =
      (R : ℤ) * (∑ y ∈ T, ((B.degree y - g y : ℕ) : ℤ)) -
        ((R : ℤ) - d) * ∑ y ∈ T, (B.degree y : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hexpC : (∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
        (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R)) =
      (d : ℤ) * (∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) S : ℤ)) +
        ((R : ℤ) - d) * (∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) T : ℤ)) -
        (R : ℤ) * 𝒞.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private theorem odd_cross_S_of_modEq_two [Finite V] {B : SimpleGraph V} [B.LocallyFinite]
    {f_min : V → ℕ} {S T : Set V} (hST : Disjoint S T)
    {C : ((⊤ : B.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent}
    (hodd : Odd ((∑ w ∈ deletedCompFinset C, f_min w) +
      B.orderedEdgeCount' (deletedCompVerts C) T))
    (hmod_w : ∀ w ∈ deletedCompFinset C, B.degree w % 2 = f_min w % 2) :
    Odd (B.orderedEdgeCount' (deletedCompVerts C) S) := by
  have hdeg_mod := sum_degree_deletedCompFinset_modEq_two_of_disjoint (le_rfl : B ≤ B) hST C
  have hsum_mod : (∑ w ∈ deletedCompFinset C, B.degree w) % 2 =
      (∑ w ∈ deletedCompFinset C, f_min w) % 2 := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    exact congrArg (· % 2) (Finset.sum_congr rfl fun w hw ↦ hmod_w w hw)
  rw [Nat.ModEq] at hdeg_mod
  obtain ⟨k, hk⟩ := hodd
  rw [Nat.odd_iff]
  omega

private theorem termS_nonneg_of_eq_d {R d deg : ℕ} (hdR : d ≤ R) (hdeg : deg ≤ R) :
    0 ≤ (R : ℤ) * (min d deg : ℕ) - d * deg := by
  by_cases hle : d ≤ deg
  · rw [min_eq_left hle]; nlinarith
  · rw [min_eq_right (le_of_not_ge hle)]; nlinarith

private theorem termT_nonneg_of_eq_R {R d deg p : ℕ} (hdR : d ≤ R) (hdeg : deg + p = R) :
    0 ≤ (R : ℤ) * ((deg - (d - p) : ℕ) : ℤ) - (R - d) * deg := by
  by_cases hp : p ≤ d
  · have hsub : deg - (d - p) = R - d := by omega
    rw [hsub, Nat.cast_sub hdR]; nlinarith
  · have hsub : deg - (d - p) = deg := by omega
    rw [hsub]; nlinarith

private theorem termC_nonneg_of_odd_S {R d eS eT : ℕ} (hdR : d ≤ R) (hRd : R ≤ 3 * d)
    (h2 : 2 ≤ eS + eT) (hoddS : Odd eS) :
    0 ≤ (d : ℤ) * eS + (R - d) * eT - R := by
  obtain ⟨mS, rfl⟩ := hoddS
  by_cases hmS0 : mS = 0
  · subst hmS0
    have heT1 : (1 : ℤ) ≤ eT := by exact_mod_cast (by omega : 1 ≤ eT)
    have hdR' : (0 : ℤ) ≤ (R : ℤ) - d := sub_nonneg.mpr (Nat.cast_le.mpr hdR)
    push_cast; nlinarith
  · have heS3 : (3 : ℤ) ≤ 2 * mS + 1 := by omega
    have heT0 : (0 : ℤ) ≤ eT := Nat.cast_nonneg eT
    have hdR' : (0 : ℤ) ≤ (R : ℤ) - d := sub_nonneg.mpr (Nat.cast_le.mpr hdR)
    have hRd' : (R : ℤ) ≤ 3 * d := by exact_mod_cast hRd
    push_cast; nlinarith

private theorem nat_le_of_int_sub_gt_neg_one {a b c d : ℕ}
    (h : (-1 : ℤ) < (c : ℤ) + d - b - a) : a + b ≤ c + d := by
  omega

private theorem lovasz_bound_of_weighted_gt_neg_R [Finite V] {B : SimpleGraph V}
    [B.LocallyFinite] {R d : ℕ} (hR_pos : 0 < R) (hd_le_R : d ≤ R) {g f : V → ℕ}
    {S T : Finset V}
    (htotal : -(R : ℤ) <
      (∑ x ∈ S, ((R : ℤ) * (min (f x) (B.degree x) : ℕ) - d * B.degree x)) +
      (∑ y ∈ T, ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y)) +
      (∑ C ∈ (Set.toFinite
          (B.lovaszOddComponents g (fun z ↦ min (f z) (B.degree z)) S T)).toFinset,
        ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
          (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R))) :
    B.lovaszOddComponentsCard g (fun z ↦ min (f z) (B.degree z)) S T +
      B.orderedEdgeCount' S T ≤
      (∑ x ∈ S, min (f x) (B.degree x)) + ∑ y ∈ T, (B.degree y - g y) := by
  let f_min : V → ℕ := fun z ↦ min (f z) (B.degree z)
  let 𝒞 := (Set.toFinite (B.lovaszOddComponents g f_min S T)).toFinset
  have hq : B.lovaszOddComponentsCard g f_min S T = 𝒞.card :=
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)
  have hmargin := weighted_lovasz_margin_ge (B := B) (g := g) (f := f) (S := S) (T := T) hd_le_R
  have hR_pos' : (0 : ℤ) < R := Nat.cast_pos.mpr hR_pos
  have hγ_gt : (-1 : ℤ) < ((∑ x ∈ S, f_min x : ℕ) : ℤ) +
      ((∑ y ∈ T, (B.degree y - g y) : ℕ) : ℤ) - B.orderedEdgeCount' S T - 𝒞.card := by
    push_cast; nlinarith
  rw [hq]
  exact nat_le_of_int_sub_gt_neg_one hγ_gt

private theorem lovaszOddComponentsCard_empty_le_zero [Finite V] {B : SimpleGraph V}
    {g f : V → ℕ} (hno : ∀ C, ¬ B.IsLovaszOddComponent g f ∅ ∅ C) :
    B.lovaszOddComponentsCard g f ∅ ∅ ≤ 0 := by
  have hempty : B.lovaszOddComponents g f ∅ ∅ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr hno
  rw [lovaszOddComponentsCard_def]
  change (B.lovaszOddComponents g f ∅ ∅).ncard ≤ 0
  rw [hempty, Set.ncard_empty]

private theorem hasGFFactor_of_subsingleton [Subsingleton V] {B : SimpleGraph V}
    [B.LocallyFinite] {g f : V → ℕ} (hg0 : ∀ z, B.degree z = 0 → g z = 0) :
    B.HasGFFactor g f := by
  refine ⟨⊥, isGFFactor_iff.mpr ⟨bot_le, fun z ↦ ?_⟩⟩
  have hdeg0 : B.degree z = 0 := by
    rw [← B.ncard_neighborSet]
    have : B.neighborSet z = ∅ := Set.ext fun w ↦ by
      simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun hadj ↦ hadj.ne (Subsingleton.elim z w)
    rw [this, Set.ncard_empty]
  simp [hg0 z hdeg0]

/-- **Pending-bridge `(g, f)`-factor lemma for closed bridgeless blocks**: if `B` is a finite
connected bridgeless simple graph, `R` and `d` are odd integers satisfying `3 ≤ d` and
`R ≤ 3 * d ≤ 2 * R`, and `B.degree z + p z = R` for all `z`, then `B` admits a
`(fun z ↦ d - p z, fun _ ↦ d)`-factor. -/
theorem hasGFFactor_pendingBridge_closed [Finite V] {B : SimpleGraph V} [B.LocallyFinite]
    {R d : ℕ} {p : V → ℕ} (hconn : B.Connected)
    (hbr : ∀ x y, B.Adj x y → ¬ B.IsBridge s(x, y))
    (hR_odd : Odd R) (hd_odd : Odd d) (hd3 : 3 ≤ d) (hRd : R ≤ 3 * d) (hdR : 3 * d ≤ 2 * R)
    (hdeg : ∀ z, B.degree z + p z = R) :
    B.HasGFFactor (fun z ↦ d - p z) (fun _ ↦ d) := by
  classical
  obtain ⟨rR, hrR⟩ := hR_odd; obtain ⟨rd, hrd⟩ := hd_odd
  have hdR2 : d + 2 ≤ R := by omega
  by_cases hnt : Nontrivial V
  · rw [hasGFFactor_iff_lovasz_min (fun _ ↦ Nat.sub_le _ _)]
    refine ⟨fun z ↦ by have := hdeg z; omega, fun S T hST ↦ ?_⟩
    let g : V → ℕ := fun z ↦ d - p z
    let f_min : V → ℕ := fun z ↦ min d (B.degree z)
    by_cases hST_ne : S.Nonempty ∨ T.Nonempty
    · let 𝒞 := (Set.toFinite (B.lovaszOddComponents g f_min S T)).toFinset
      have hS_nn : 0 ≤ ∑ x ∈ S, ((R : ℤ) * f_min x - d * B.degree x) :=
        Finset.sum_nonneg fun x _ ↦
          termS_nonneg_of_eq_d (by omega) (by have := hdeg x; omega)
      have hT_nn : 0 ≤ ∑ y ∈ T, ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y) :=
        Finset.sum_nonneg fun y _ ↦ termT_nonneg_of_eq_R (by omega) (hdeg y)
      have hC_nn : 0 ≤ ∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
          (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R) :=
        Finset.sum_nonneg fun C hC ↦ by
          have hoddC : B.IsLovaszOddComponent g f_min S T C := (Set.Finite.mem_toFinset _).mp hC
          have h2 := two_le_orderedEdgeCount_deletedCompVerts hconn hbr hST hST_ne C
          refine termC_nonneg_of_odd_S (by omega) hRd h2 ?_
          refine odd_cross_S_of_modEq_two (Finset.disjoint_coe.mpr hST) hoddC.2 fun w hw ↦ ?_
          obtain ⟨hp0, hf0⟩ := p_eq_zero_of_isLovaszOdd (f := fun _ ↦ d) hconn (by omega) hdR2
            (fun z ↦ by have := hdeg z; omega) (fun _ ↦ ⟨by omega, le_rfl⟩) hoddC
            (mem_deletedCompFinset_iff.mp hw)
          have hdw := hdeg w; dsimp [f_min]; rw [hf0]; omega
      have hR_pos : (0 : ℤ) < R := by omega
      exact lovasz_bound_of_weighted_gt_neg_R (R := R) (d := d) (f := fun _ ↦ d)
        (by omega) (by omega) (by linarith)
    · push Not at hST_ne
      obtain ⟨rfl, rfl⟩ := hST_ne
      simp only [Finset.coe_empty, orderedEdgeCount_empty_right, Finset.sum_empty, add_zero]
      refine lovaszOddComponentsCard_empty_le_zero fun C hoddC ↦ ?_
      have hoddS : Odd (B.orderedEdgeCount' (deletedCompVerts C) ∅) := by
        refine odd_cross_S_of_modEq_two (Set.disjoint_empty ∅) hoddC.2 fun w hw ↦ ?_
        obtain ⟨hp0, hf0⟩ := p_eq_zero_of_isLovaszOdd (f := fun _ ↦ d) hconn (by omega) hdR2
          (fun z ↦ by have := hdeg z; omega) (fun _ ↦ ⟨by omega, le_rfl⟩) hoddC
          (mem_deletedCompFinset_iff.mp hw)
        have hdw := hdeg w; rw [hf0]; omega
      simp at hoddS
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    exact hasGFFactor_of_subsingleton fun z hz0 ↦ by have := hdeg z; omega

/-- **Pending-bridge `(g, f)`-factor lemma for leaf blocks with unused boundary bridge and positive
pending demand**: if `B` is a finite connected bridgeless simple graph, `R` and `d` are odd
integers satisfying `3 ≤ d` and `R ≤ 3 * d ≤ 2 * R`, `B.degree u + p u + 1 = R`,
`B.degree z + p z = R` for `z ≠ u`, and `0 < p z₀` for some vertex `z₀`, then `B` admits a
`(fun z ↦ d - p z, fun _ ↦ d)`-factor. -/
theorem hasGFFactor_pendingBridge_leaf_unused_pos [Finite V] {B : SimpleGraph V}
    [B.LocallyFinite] {R d : ℕ} {p : V → ℕ} {u : V} (hconn : B.Connected)
    (hbr : ∀ x y, B.Adj x y → ¬ B.IsBridge s(x, y))
    (hR_odd : Odd R) (hd_odd : Odd d) (hd3 : 3 ≤ d) (hRd : R ≤ 3 * d) (hdR : 3 * d ≤ 2 * R)
    (hdeg_u : B.degree u + p u + 1 = R) (hdeg_ne : ∀ z, z ≠ u → B.degree z + p z = R)
    (hp_pos : ∃ z, 0 < p z) :
    B.HasGFFactor (fun z ↦ d - p z) (fun _ ↦ d) := by
  classical
  obtain ⟨rR, hrR⟩ := hR_odd; obtain ⟨rd, hrd⟩ := hd_odd
  have hdR2 : d + 2 ≤ R := by omega
  have hdeg_bounds : ∀ z, R - 1 ≤ B.degree z + p z ∧ B.degree z + p z ≤ R := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; omega
    · have := hdeg_ne z hzu; omega
  by_cases hnt : Nontrivial V
  · rw [hasGFFactor_iff_lovasz_min (fun _ ↦ Nat.sub_le _ _)]
    refine ⟨fun z ↦ by have := (hdeg_bounds z).1; omega, fun S T hST ↦ ?_⟩
    let g : V → ℕ := fun z ↦ d - p z
    let f_min : V → ℕ := fun z ↦ min d (B.degree z)
    by_cases hST_ne : S.Nonempty ∨ T.Nonempty
    · let 𝒞 := (Set.toFinite (B.lovaszOddComponents g f_min S T)).toFinset
      have hS_nn : 0 ≤ ∑ x ∈ S, ((R : ℤ) * f_min x - d * B.degree x) :=
        Finset.sum_nonneg fun x _ ↦
          termS_nonneg_of_eq_d (by omega) (by have := (hdeg_bounds x).2; omega)
      have hT_ne_u : ∀ y, y ≠ u →
          0 ≤ (R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y := fun y hyu ↦
        termT_nonneg_of_eq_R (by omega) (hdeg_ne y hyu)
      have hT_u : -(d : ℤ) ≤ (R : ℤ) * ((B.degree u - g u : ℕ) : ℤ) - (R - d) * B.degree u := by
        by_cases hpu : p u ≤ d
        · have hsub : B.degree u - g u = R - 1 - d := by dsimp [g]; omega
          rw [hsub, Nat.cast_sub (by omega : d ≤ R - 1), Nat.cast_sub (by omega : 1 ≤ R)]
          push_cast
          have hbu' : (B.degree u : ℤ) ≤ (R : ℤ) - 1 := by omega
          nlinarith
        · have hsub : B.degree u - g u = B.degree u := by dsimp [g]; omega
          rw [hsub]; nlinarith
      have hC_not_u : ∀ C ∈ 𝒞, u ∉ deletedCompVerts C →
          0 ≤ (d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
            (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R := fun C hC huC ↦ by
        have hoddC : B.IsLovaszOddComponent g f_min S T C := (Set.Finite.mem_toFinset _).mp hC
        have h2 := two_le_orderedEdgeCount_deletedCompVerts hconn hbr hST hST_ne C
        refine termC_nonneg_of_odd_S (by omega) hRd h2 ?_
        refine odd_cross_S_of_modEq_two (Finset.disjoint_coe.mpr hST) hoddC.2 fun w hw ↦ ?_
        have hwC := mem_deletedCompFinset_iff.mp hw
        have hwu : w ≠ u := fun h ↦ huC (h ▸ hwC)
        obtain ⟨hp0, hf0⟩ := p_eq_zero_of_isLovaszOdd (f := fun _ ↦ d) hconn (by omega) hdR2
          (fun z ↦ (hdeg_bounds z).1) (fun _ ↦ ⟨by omega, le_rfl⟩) hoddC hwC
        have hdw := hdeg_ne w hwu; dsimp [f_min]; rw [hf0]; omega
      have hC_mem_u : ∀ C ∈ 𝒞, u ∈ deletedCompVerts C →
          -(R : ℤ) < (d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
            (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R := fun C hC huC ↦ by
        have hoddC : B.IsLovaszOddComponent g f_min S T C := (Set.Finite.mem_toFinset _).mp hC
        have h2 := two_le_orderedEdgeCount_deletedCompVerts hconn hbr hST hST_ne C
        have hdeg_mod :=
          sum_degree_deletedCompFinset_modEq_two_of_disjoint (le_rfl : B ≤ B)
            (Finset.disjoint_coe.mpr hST) C
        have huF : u ∈ deletedCompFinset C := mem_deletedCompFinset_iff.mpr huC
        have hsum_deg : (∑ w ∈ deletedCompFinset C, B.degree w) + 1 =
            ∑ w ∈ deletedCompFinset C, (if w = u then B.degree u + 1 else B.degree w) := by
          rw [← Finset.add_sum_erase _ _ huF, ← Finset.add_sum_erase _ _ huF]
          simp only [↓reduceIte]
          have heq_er : ∑ w ∈ (deletedCompFinset C).erase u,
              (if w = u then B.degree u + 1 else B.degree w) =
              ∑ w ∈ (deletedCompFinset C).erase u, B.degree w :=
            Finset.sum_congr rfl fun w hw ↦
              ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hw h).elim
          omega
        have hsum_mod : (∑ w ∈ deletedCompFinset C,
              (if w = u then B.degree u + 1 else B.degree w)) % 2 =
            (∑ w ∈ deletedCompFinset C, f_min w) % 2 := by
          conv_lhs => rw [Finset.sum_nat_mod]
          conv_rhs => rw [Finset.sum_nat_mod]
          refine congrArg (· % 2) (Finset.sum_congr rfl fun w hw ↦ ?_)
          have hwC := mem_deletedCompFinset_iff.mp hw
          obtain ⟨hp0, hf0⟩ := p_eq_zero_of_isLovaszOdd (f := fun _ ↦ d) hconn (by omega) hdR2
            (fun z ↦ (hdeg_bounds z).1) (fun _ ↦ ⟨by omega, le_rfl⟩) hoddC hwC
          dsimp [f_min]; rw [hf0]
          split_ifs with hwu
          · subst hwu; omega
          · have := hdeg_ne w hwu; omega
        rw [Nat.ModEq] at hdeg_mod
        obtain ⟨k_odd, hk_odd⟩ := hoddC.2
        have hevenS : B.orderedEdgeCount' (deletedCompVerts C) S % 2 = 0 := by omega
        by_cases heS0 : B.orderedEdgeCount' (deletedCompVerts C) S = 0
        · have heT2 : (2 : ℤ) ≤ B.orderedEdgeCount' (deletedCompVerts C) T := by
            exact_mod_cast (by omega : 2 ≤ B.orderedEdgeCount' (deletedCompVerts C) T)
          have heS0' : (B.orderedEdgeCount' (deletedCompVerts C) S : ℤ) = 0 := by
            exact_mod_cast heS0
          have hdR' : (3 : ℤ) * d ≤ 2 * R := by exact_mod_cast hdR
          have hd3' : (3 : ℤ) ≤ d := by exact_mod_cast hd3
          nlinarith
        · have heS2 : (2 : ℤ) ≤ B.orderedEdgeCount' (deletedCompVerts C) S := by
            exact_mod_cast (by omega : 2 ≤ B.orderedEdgeCount' (deletedCompVerts C) S)
          have heT0 : (0 : ℤ) ≤ B.orderedEdgeCount' (deletedCompVerts C) T := Nat.cast_nonneg _
          have hdR' : (0 : ℤ) ≤ (R : ℤ) - d := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
          have hd3' : (3 : ℤ) ≤ d := by exact_mod_cast hd3
          nlinarith
      have htotal_gt : -(R : ℤ) <
          (∑ x ∈ S, ((R : ℤ) * f_min x - d * B.degree x)) +
          (∑ y ∈ T, ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y)) +
          (∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
            (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R)) := by
        by_cases huT : u ∈ T
        · have hC_all : 0 ≤ ∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
              (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R) :=
            Finset.sum_nonneg fun C hC ↦ hC_not_u C hC fun huC ↦
              notMem_of_mem_deletedCompVerts huC (Or.inr huT)
          have hT_split : (∑ y ∈ T, ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) -
              (R - d) * B.degree y)) ≥ -(d : ℤ) := by
            rw [← Finset.add_sum_erase _ _ huT]
            have hrest : 0 ≤ ∑ y ∈ T.erase u,
                ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y) :=
              Finset.sum_nonneg fun y hy ↦ hT_ne_u y (Finset.ne_of_mem_erase hy)
            linarith
          have : (d : ℤ) < R := by omega
          linarith
        · have hT_all : 0 ≤ ∑ y ∈ T,
              ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y) :=
            Finset.sum_nonneg fun y hy ↦ hT_ne_u y (fun h ↦ huT (h ▸ hy))
          by_cases hexC : ∃ C₀ ∈ 𝒞, u ∈ deletedCompVerts C₀
          · obtain ⟨C₀, hC₀, huC₀⟩ := hexC
            have hC_split : -(R : ℤ) <
                ∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
                  (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R) := by
              rw [← Finset.add_sum_erase _ _ hC₀]
              have h0 := hC_mem_u C₀ hC₀ huC₀
              have hrest : 0 ≤ ∑ C ∈ 𝒞.erase C₀,
                  ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
                    (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R) :=
                Finset.sum_nonneg fun C hC ↦ hC_not_u C (Finset.mem_of_mem_erase hC) fun huC ↦
                  (Finset.ne_of_mem_erase hC) (eq_of_mem_deletedCompVerts huC huC₀)
              linarith
            linarith
          · push Not at hexC
            have hC_all : 0 ≤ ∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
                (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R) :=
              Finset.sum_nonneg fun C hC ↦ hC_not_u C hC (hexC C hC)
            have : (0 : ℤ) < R := by omega
            linarith
      exact lovasz_bound_of_weighted_gt_neg_R (f := fun _ ↦ d) (by omega) (by omega) htotal_gt
    · push Not at hST_ne
      obtain ⟨rfl, rfl⟩ := hST_ne
      simp only [Finset.coe_empty, orderedEdgeCount_empty_right, Finset.sum_empty, add_zero]
      obtain ⟨z₀, hz₀⟩ := hp_pos
      refine lovaszOddComponentsCard_empty_le_zero fun C hoddC ↦ ?_
      have hzC : z₀ ∈ deletedCompVerts C := by
        rw [deletedCompVerts_empty_eq_univ hconn C]; trivial
      obtain ⟨hpz0, -⟩ := p_eq_zero_of_isLovaszOdd (f := fun _ ↦ d) hconn (by omega) hdR2
        (fun z ↦ (hdeg_bounds z).1) (fun _ ↦ ⟨by omega, le_rfl⟩) hoddC hzC
      omega
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    exact hasGFFactor_of_subsingleton fun z hz0 ↦ by have := (hdeg_bounds z).1; omega

/-- **Even `2m`-factor lemma for leaf blocks with unused boundary bridge and zero pending demand**:
if `B` is a finite connected bridgeless simple graph, `0 < m`, `3 * m ≤ R`, `B.degree u = R - 1`,
and `B.degree z = R` for `z ≠ u`, then `B` contains a `(2 * m)`-factor. -/
theorem exists_isKFactor_pendingBridge_leaf_zero [Finite V] {B : SimpleGraph V}
    [B.LocallyFinite] {R m : ℕ} {u : V} (hconn : B.Connected)
    (hbr : ∀ x y, B.Adj x y → ¬ B.IsBridge s(x, y))
    (hm_pos : 0 < m) (hmR : 3 * m ≤ R)
    (hdeg_u : B.degree u = R - 1) (hdeg_ne : ∀ z, z ≠ u → B.degree z = R) :
    ∃ F : SimpleGraph V, B.IsKFactor F (2 * m) := by
  classical
  let e := 2 * m
  have he_le : ∀ z, e ≤ B.degree z := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; omega
    · have := hdeg_ne z hzu; omega
  rw [exists_isKFactor_iff_tutte he_le]
  intro S T hST
  by_cases hST_ne : S.Nonempty ∨ T.Nonempty
  · let 𝒞 := (Set.toFinite (B.lovaszOddComponents (fun _ ↦ e) (fun _ ↦ e) S T)).toFinset
    have hq : B.lovaszOddComponentsCard (fun _ ↦ e) (fun _ ↦ e) S T = 𝒞.card :=
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)
    have hS : (B.orderedEdgeCount' S T : ℤ) +
        ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) S : ℤ) ≤
        ∑ x ∈ S, (B.degree x : ℤ) := by
      exact_mod_cast orderedEdgeCount_add_sum_deletedCompVerts_left_le_sum_degree B B 𝒞
    have hT : (B.orderedEdgeCount' S T : ℤ) +
        ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) T : ℤ) ≤
        ∑ y ∈ T, (B.degree y : ℤ) := by
      exact_mod_cast orderedEdgeCount_add_sum_deletedCompVerts_right_le_sum_degree B B 𝒞
    have hS_mul : (e : ℤ) * ((B.orderedEdgeCount' S T : ℤ) +
        ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) S : ℤ)) ≤
        (e : ℤ) * ∑ x ∈ S, (B.degree x : ℤ) :=
      mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg e)
    have hT_mul : ((R : ℤ) - e) * ((B.orderedEdgeCount' S T : ℤ) +
        ∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) T : ℤ)) ≤
        ((R : ℤ) - e) * ∑ y ∈ T, (B.degree y : ℤ) :=
      mul_le_mul_of_nonneg_left hT (by dsimp [e]; omega)
    have hS_deg_le : ∑ x ∈ S, (B.degree x : ℤ) ≤ (R : ℤ) * S.card := by
      calc ∑ x ∈ S, (B.degree x : ℤ) ≤ ∑ _x ∈ S, (R : ℤ) :=
            Finset.sum_le_sum fun x _ ↦ by
              by_cases hxu : x = u
              · subst hxu; omega
              · have := hdeg_ne x hxu; omega
        _ = (R : ℤ) * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hS_term : (e : ℤ) * ∑ x ∈ S, (B.degree x : ℤ) ≤ (R : ℤ) * (e * S.card) := by
      have := mul_le_mul_of_nonneg_left hS_deg_le (Nat.cast_nonneg e)
      nlinarith
    have hT_term : -(e : ℤ) ≤
        (R : ℤ) * (∑ y ∈ T, ((B.degree y - e : ℕ) : ℤ)) -
          ((R : ℤ) - e) * ∑ y ∈ T, (B.degree y : ℤ) := by
      have hexp : (R : ℤ) * (∑ y ∈ T, ((B.degree y - e : ℕ) : ℤ)) -
            ((R : ℤ) - e) * ∑ y ∈ T, (B.degree y : ℤ) =
          ∑ y ∈ T, ((R : ℤ) * ((B.degree y - e : ℕ) : ℤ) - ((R : ℤ) - e) * B.degree y) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hexp]
      by_cases huT : u ∈ T
      · rw [← Finset.add_sum_erase _ _ huT]
        have hu_val : (R : ℤ) * ((B.degree u - e : ℕ) : ℤ) - ((R : ℤ) - e) * B.degree u =
            -(e : ℤ) := by
          rw [hdeg_u, Nat.cast_sub (by dsimp [e]; omega : e ≤ R - 1),
            Nat.cast_sub (by omega : 1 ≤ R)]
          ring
        have hrest : 0 ≤ ∑ y ∈ T.erase u,
            ((R : ℤ) * ((B.degree y - e : ℕ) : ℤ) - ((R : ℤ) - e) * B.degree y) :=
          Finset.sum_nonneg fun y hy ↦ by
            rw [hdeg_ne y (Finset.ne_of_mem_erase hy),
              Nat.cast_sub (by dsimp [e]; omega : e ≤ R)]
            ring_nf; exact le_rfl
        linarith
      · have hall : 0 ≤ ∑ y ∈ T,
            ((R : ℤ) * ((B.degree y - e : ℕ) : ℤ) - ((R : ℤ) - e) * B.degree y) :=
          Finset.sum_nonneg fun y hy ↦ by
            rw [hdeg_ne y (fun h ↦ huT (h ▸ hy)),
              Nat.cast_sub (by dsimp [e]; omega : e ≤ R)]
            ring_nf; exact le_rfl
        have : (0 : ℤ) ≤ e := Nat.cast_nonneg e
        linarith
    have hC_nn : 0 ≤ ∑ C ∈ 𝒞, ((e : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
        ((R : ℤ) - e) * B.orderedEdgeCount' (deletedCompVerts C) T - R) :=
      Finset.sum_nonneg fun C hC ↦ by
        have hoddC : B.IsLovaszOddComponent (fun _ ↦ e) (fun _ ↦ e) S T C :=
          (Set.Finite.mem_toFinset _).mp hC
        have h2 := two_le_orderedEdgeCount_deletedCompVerts hconn hbr hST hST_ne C
        have hsum_even : ∑ _w ∈ deletedCompFinset C, e = 2 * ((deletedCompFinset C).card * m) := by
          rw [Finset.sum_const, smul_eq_mul]; dsimp [e]; ring
        obtain ⟨k2, hk2⟩ := hoddC.2
        dsimp only at hk2
        have hoddT : Odd (B.orderedEdgeCount' (deletedCompVerts C) T) :=
          ⟨k2 - (deletedCompFinset C).card * m, by omega⟩
        obtain ⟨mT, hmT⟩ := hoddT
        by_cases hmT0 : mT = 0
        · subst hmT0
          have heS1 : (1 : ℤ) ≤ B.orderedEdgeCount' (deletedCompVerts C) S := by
            exact_mod_cast (by omega : 1 ≤ B.orderedEdgeCount' (deletedCompVerts C) S)
          have heT1 : (B.orderedEdgeCount' (deletedCompVerts C) T : ℤ) = 1 := by
            exact_mod_cast hmT
          have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg e
          nlinarith
        · have heT3 : (3 : ℤ) ≤ B.orderedEdgeCount' (deletedCompVerts C) T := by
            exact_mod_cast (by omega : 3 ≤ B.orderedEdgeCount' (deletedCompVerts C) T)
          have heS0 : (0 : ℤ) ≤ B.orderedEdgeCount' (deletedCompVerts C) S := Nat.cast_nonneg _
          have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg e
          have hRe : (R : ℤ) ≤ 3 * ((R : ℤ) - e) := by dsimp [e]; omega
          nlinarith
    have hexpC : (∑ C ∈ 𝒞, ((e : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
          ((R : ℤ) - e) * B.orderedEdgeCount' (deletedCompVerts C) T - R)) =
        (e : ℤ) * (∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) S : ℤ)) +
          ((R : ℤ) - e) * (∑ C ∈ 𝒞, (B.orderedEdgeCount' (deletedCompVerts C) T : ℤ)) -
          (R : ℤ) * 𝒞.card := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      ring
    have hR_margin : -(e : ℤ) ≤
        (R : ℤ) * ((e : ℤ) * S.card + (∑ y ∈ T, ((B.degree y - e : ℕ) : ℤ)) -
          B.orderedEdgeCount' S T - 𝒞.card) := by linarith
    have he_lt_R : (e : ℤ) < R := by dsimp [e]; omega
    have hR_pos : (0 : ℤ) < R := by omega
    have hγ_gt : (-1 : ℤ) < ((e * S.card : ℕ) : ℤ) +
        ((∑ y ∈ T, (B.degree y - e) : ℕ) : ℤ) - B.orderedEdgeCount' S T - 𝒞.card := by
      push_cast; nlinarith
    rw [hq]
    exact nat_le_of_int_sub_gt_neg_one hγ_gt
  · push Not at hST_ne
    obtain ⟨rfl, rfl⟩ := hST_ne
    simp only [Finset.coe_empty, orderedEdgeCount_empty_right, Finset.card_empty, mul_zero,
      Finset.sum_empty, add_zero]
    refine lovaszOddComponentsCard_empty_le_zero fun C ⟨_, k, hk⟩ ↦ ?_
    simp only [orderedEdgeCount_empty_right, add_zero, Finset.sum_const, smul_eq_mul] at hk
    have hev : (deletedCompFinset C).card * e = 2 * ((deletedCompFinset C).card * m) := by
      dsimp [e]; ring
    omega

/-- **Pending-bridge `(g, f)`-factor lemma for leaf blocks with used boundary bridge**: if `B` is
a finite connected bridgeless simple graph, `R` and `d` are odd integers satisfying `3 ≤ d` and
`R ≤ 3 * d ≤ 2 * R`, `B.degree u + p u + 1 = R`, and `B.degree z + p z = R` for `z ≠ u`, then `B`
admits a `(g, f)`-factor with upper capacity `pendingBridgeUsedCap d u` and lower capacity
`fun z ↦ pendingBridgeUsedCap d u z - p z`. -/
theorem hasGFFactor_pendingBridge_leaf_used [Finite V] {B : SimpleGraph V} [B.LocallyFinite]
    {R d : ℕ} {p : V → ℕ} {u : V} (hconn : B.Connected)
    (hbr : ∀ x y, B.Adj x y → ¬ B.IsBridge s(x, y))
    (hR_odd : Odd R) (hd_odd : Odd d) (hd3 : 3 ≤ d) (hRd : R ≤ 3 * d) (hdR : 3 * d ≤ 2 * R)
    (hdeg_u : B.degree u + p u + 1 = R) (hdeg_ne : ∀ z, z ≠ u → B.degree z + p z = R) :
    B.HasGFFactor (fun z ↦ pendingBridgeUsedCap d u z - p z)
      (pendingBridgeUsedCap d u) := by
  classical
  obtain ⟨rR, hrR⟩ := hR_odd; obtain ⟨rd, hrd⟩ := hd_odd
  have hdR2 : d + 2 ≤ R := by omega
  let f : V → ℕ := pendingBridgeUsedCap d u
  let g : V → ℕ := fun z ↦ f z - p z
  have hdeg_bounds : ∀ z, R - 1 ≤ B.degree z + p z ∧ B.degree z + p z ≤ R := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; omega
    · have := hdeg_ne z hzu; omega
  have hf_bounds : ∀ z, d - 1 ≤ f z ∧ f z ≤ d := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; simp [f]
    · simp [f, hzu]
  by_cases hnt : Nontrivial V
  · rw [hasGFFactor_iff_lovasz_min (fun _ ↦ Nat.sub_le _ _)]
    refine ⟨fun z ↦ by have := (hdeg_bounds z).1; have := (hf_bounds z).2; dsimp [f] at this; omega,
      fun S T hST ↦ ?_⟩
    let f_min : V → ℕ := fun z ↦ min (f z) (B.degree z)
    by_cases hST_ne : S.Nonempty ∨ T.Nonempty
    · let 𝒞 := (Set.toFinite (B.lovaszOddComponents g f_min S T)).toFinset
      have hS_ne_u : ∀ x, x ≠ u → 0 ≤ (R : ℤ) * f_min x - d * B.degree x := fun x hxu ↦ by
        have hfx : f x = d := pendingBridgeUsedCap_of_ne d hxu
        simpa [f_min, hfx] using termS_nonneg_of_eq_d (by omega) (by have := hdeg_ne x hxu; omega)
      have hS_u : (d : ℤ) - R ≤ (R : ℤ) * f_min u - d * B.degree u := by
        have hfu : f u = d - 1 := pendingBridgeUsedCap_self d u
        have hbu : B.degree u ≤ R - 1 := by omega
        by_cases hle : d - 1 ≤ B.degree u
        · have : f_min u = d - 1 := by dsimp [f_min]; rw [hfu]; exact min_eq_left hle
          rw [this, Nat.cast_sub (by omega : 1 ≤ d)]
          push_cast
          have hbu' : (B.degree u : ℤ) ≤ (R : ℤ) - 1 := by omega
          nlinarith
        · have : f_min u = B.degree u := by
            dsimp [f_min]; rw [hfu]; exact min_eq_right (le_of_not_ge hle)
          have hdR' : (0 : ℤ) ≤ (R : ℤ) - d := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
          have hb0 : (0 : ℤ) ≤ B.degree u := Nat.cast_nonneg _
          rw [this]; nlinarith
      have hS_sum : (d : ℤ) - R ≤ ∑ x ∈ S, ((R : ℤ) * f_min x - d * B.degree x) := by
        by_cases huS : u ∈ S
        · rw [← Finset.add_sum_erase _ _ huS]
          have hrest : 0 ≤ ∑ x ∈ S.erase u, ((R : ℤ) * f_min x - d * B.degree x) :=
            Finset.sum_nonneg fun x hx ↦ hS_ne_u x (Finset.ne_of_mem_erase hx)
          linarith
        · have hall : 0 ≤ ∑ x ∈ S, ((R : ℤ) * f_min x - d * B.degree x) :=
            Finset.sum_nonneg fun x hx ↦ hS_ne_u x (fun h ↦ huS (h ▸ hx))
          have : (d : ℤ) ≤ R := by omega
          linarith
      have hT_nn : 0 ≤ ∑ y ∈ T, ((R : ℤ) * ((B.degree y - g y : ℕ) : ℤ) - (R - d) * B.degree y) :=
        Finset.sum_nonneg fun y _ ↦ by
          by_cases hyu : y = u
          · subst y
            have hfu : f u = d - 1 := pendingBridgeUsedCap_self d u
            by_cases hpu : p u ≤ d - 1
            · have hsub : B.degree u - g u = R - d := by dsimp [g]; rw [hfu]; omega
              have hbu' : (B.degree u : ℤ) ≤ R := by omega
              rw [hsub, Nat.cast_sub (by omega : d ≤ R)]; nlinarith
            · have hsub : B.degree u - g u = B.degree u := by dsimp [g]; rw [hfu]; omega
              have hb0 : (0 : ℤ) ≤ B.degree u := Nat.cast_nonneg _
              rw [hsub]; nlinarith
          · have hfy : f y = d := pendingBridgeUsedCap_of_ne d hyu
            simpa [g, hfy] using termT_nonneg_of_eq_R (by omega) (hdeg_ne y hyu)
      have hC_nn : 0 ≤ ∑ C ∈ 𝒞, ((d : ℤ) * B.orderedEdgeCount' (deletedCompVerts C) S +
          (R - d) * B.orderedEdgeCount' (deletedCompVerts C) T - R) :=
        Finset.sum_nonneg fun C hC ↦ by
          have hoddC : B.IsLovaszOddComponent g f_min S T C := (Set.Finite.mem_toFinset _).mp hC
          have h2 := two_le_orderedEdgeCount_deletedCompVerts hconn hbr hST hST_ne C
          refine termC_nonneg_of_odd_S (by omega) hRd h2 ?_
          refine odd_cross_S_of_modEq_two (Finset.disjoint_coe.mpr hST) hoddC.2 fun w hw ↦ ?_
          have hwC := mem_deletedCompFinset_iff.mp hw
          obtain ⟨hp0, hf0⟩ := p_eq_zero_of_isLovaszOdd hconn (by omega) hdR2
            (fun z ↦ (hdeg_bounds z).1) hf_bounds hoddC hwC
          dsimp [f_min]; rw [hf0]
          by_cases hwu : w = u
          · subst w; simp [f]; omega
          · have := hdeg_ne w hwu; simp [f, hwu]; omega
      have hd_pos : (0 : ℤ) < d := by omega
      exact lovasz_bound_of_weighted_gt_neg_R (R := R) (d := d) (f := f)
        (by omega) (by omega) (by linarith)
    · push Not at hST_ne
      obtain ⟨rfl, rfl⟩ := hST_ne
      simp only [Finset.coe_empty, orderedEdgeCount_empty_right, Finset.sum_empty, add_zero]
      refine lovaszOddComponentsCard_empty_le_zero fun C hoddC ↦ ?_
      have hoddS : Odd (B.orderedEdgeCount' (deletedCompVerts C) ∅) := by
        refine odd_cross_S_of_modEq_two (Set.disjoint_empty ∅) hoddC.2 fun w hw ↦ ?_
        have hwC := mem_deletedCompFinset_iff.mp hw
        obtain ⟨hp0, hf0⟩ := p_eq_zero_of_isLovaszOdd hconn (by omega) hdR2
          (fun z ↦ (hdeg_bounds z).1) hf_bounds hoddC hwC
        rw [hf0]
        by_cases hwu : w = u
        · subst w; simp [f]; omega
        · have := hdeg_ne w hwu; simp [f, hwu]; omega
      simp at hoddS
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    exact hasGFFactor_of_subsingleton fun z hz0 ↦ by
      have := (hdeg_bounds z).1; have := (hf_bounds z).2; dsimp [f] at this; omega

end PendingBridgeFactors

end SimpleGraph
