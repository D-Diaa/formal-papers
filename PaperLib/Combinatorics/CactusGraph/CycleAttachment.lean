/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.Attach
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

import Mathlib.Order.Zorn
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Block Convexity, Cycle Metric, and Pointed Cycle Attachment

Reusable graph-theoretic foundations for block path convexity, dihedral automorphisms and
shortest-path distances on `cycleGraph m`, and general pointed `m`-cycle attachment
`attachCycle` on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Block existence without finiteness and block path convexity**:
  `SimpleGraph.exists_isBlock_superset_of_connected`,
  `SimpleGraph.IsBlock.mem_support_of_isPath`, `SimpleGraph.IsBlock.induce_dist_eq`.
- **Cycle automorphisms, shortest-path metric, and edge count**:
  `SimpleGraph.cycleGraphRotateIso`, `SimpleGraph.cycleGraphReflectIso`,
  `SimpleGraph.cycleGraph_dist_eq`, `SimpleGraph.cycleGraph_dist_le_half`,
  `SimpleGraph.cycleGraph_dist_pos_iff`, `SimpleGraph.exists_cycleGraph_iso_zero_and_dist`,
  `SimpleGraph.cycleGraph_edgeSet_ncard`.
- **Pointed `m`-cycle attachment and structural preservation**:
  `SimpleGraph.attachGraphCongrLeft`, `SimpleGraph.attachCycle`, `SimpleGraph.attachCycle_def`,
  `SimpleGraph.attachCycleCongrLeft`, `SimpleGraph.attachCycleIso`,
  `SimpleGraph.pathGraphRevIso`, `SimpleGraph.attachCycleSwapIso`,
  `SimpleGraph.connected_attachCycle`, `SimpleGraph.isBlock_attachCycle_iff`,
  `SimpleGraph.blockCount_attachCycle`, `SimpleGraph.isCutVertex_attachCycle_iff_of_connected`,
  `SimpleGraph.IsCactus.attachCycle`, `SimpleGraph.IsUniformCactus.attachCycle`,
  `SimpleGraph.edgeSet_ncard_attachCycle`, `SimpleGraph.dist_attachCycle_inl_inr`,
  `SimpleGraph.dist_attachCycle_inl_inl`, `SimpleGraph.dist_attachCycle_inl_inr_of_connected`.
- **Concrete two-cycle cactus witness**:
  `SimpleGraph.isUniformCactus_attachCycle_cycleGraph_four`,
  `SimpleGraph.edgeSet_ncard_attachCycle_cycleGraph_four`,
  `SimpleGraph.blockCount_attachCycle_cycleGraph_four`,
  `SimpleGraph.isCutVertex_attachCycle_cycleGraph_four_iff`,
  `SimpleGraph.dist_attachCycle_cycleGraph_four_zero_inr_one`,
  `SimpleGraph.dist_attachCycle_cycleGraph_four_two_inr_one`,
  `SimpleGraph.not_isUniformCactus_attachCycle_cycleGraph_four_three`.
-/

public section

namespace SimpleGraph

open Set

/-! ### 1. Block Existence Without Finiteness and Block Path Convexity -/

section BlockConvexity

variable {V : Type*} {G : SimpleGraph V} {B : Set V}

/-- Every connected induced subgraph without cut vertices is contained in a block, without any
finiteness assumption on `V`. -/
theorem exists_isBlock_superset_of_connected (hconn : (G.induce B).Connected)
    (hcut : ∀ v, ¬(G.induce B).IsCutVertex v) :
    ∃ C, G.IsBlock C ∧ B ⊆ C := by
  let P : Set (Set V) := {C | (G.induce C).Connected ∧ ∀ v, ¬(G.induce C).IsCutVertex v}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hch ⟨S₀, hS₀⟩
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · obtain ⟨v₀⟩ := (hcP hS₀).1.nonempty
      refine (connected_iff_exists_forall_reachable _).mpr
        ⟨⟨v₀.1, mem_sUnion_of_mem v₀.2 hS₀⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      obtain ⟨S₁, hS₁, hx₁⟩ := mem_sUnion.mp hx
      have htot := hch.total hS₀ hS₁
      obtain ⟨S, hS, h0S, h1S⟩ : ∃ S ∈ c, S₀ ⊆ S ∧ S₁ ⊆ S :=
        htot.elim (fun h ↦ ⟨S₁, hS₁, h, Subset.rfl⟩) (fun h ↦ ⟨S₀, hS₀, Subset.rfl, h⟩)
      obtain ⟨p⟩ := (hcP hS).1.preconnected ⟨v₀.1, h0S v₀.2⟩ ⟨x, h1S hx₁⟩
      exact ⟨(p.map (Embedding.induce S).toHom).induce (⋃₀ c) fun y hy ↦ by
        rw [Walk.support_map, List.mem_map] at hy
        obtain ⟨z, -, rfl⟩ := hy
        exact mem_sUnion_of_mem z.2 hS⟩
    · apply not_isCutVertex_induce_of_exists_walk
      intro x hx a ha b hb hax hbx
      obtain ⟨Sx, hSx, hxS⟩ := mem_sUnion.mp hx
      obtain ⟨Sa, hSa, haS⟩ := mem_sUnion.mp ha
      obtain ⟨Sb, hSb, hbS⟩ := mem_sUnion.mp hb
      obtain ⟨Sab, hSab, ha_ab, hb_ab⟩ : ∃ Sab ∈ c, Sa ⊆ Sab ∧ Sb ⊆ Sab :=
        (hch.total hSa hSb).elim (fun h ↦ ⟨Sb, hSb, h, Subset.rfl⟩)
          (fun h ↦ ⟨Sa, hSa, Subset.rfl, h⟩)
      obtain ⟨S, hS, hx_S, hab_S⟩ : ∃ S ∈ c, Sx ⊆ S ∧ Sab ⊆ S :=
        (hch.total hSx hSab).elim (fun h ↦ ⟨Sab, hSab, h, Subset.rfl⟩)
          (fun h ↦ ⟨Sx, hSx, Subset.rfl, h⟩)
      obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne (hcP hS).1 (hcP hS).2
        (hab_S (ha_ab haS)) (hab_S (hb_ab hbS)) hax hbx
      exact ⟨p, fun y hy ↦ ⟨mem_sUnion_of_mem (hp y hy).1 hS, (hp y hy).2⟩⟩
  obtain ⟨C, hBC, hCmax⟩ := zorn_subset_nonempty P hchain B ⟨hconn, hcut⟩
  rw [maximal_subset_iff] at hCmax
  exact ⟨C, isBlock_iff.mpr ⟨hCmax.1.1, hCmax.1.2,
    fun D hDc hDu hCD ↦ hCmax.2 ⟨hDc, hDu⟩ hCD⟩, hBC⟩

/-- Every simple path in `G` whose endpoints belong to a block `B` has its entire support
contained in `B`. -/
theorem IsBlock.mem_support_of_isPath (hB : G.IsBlock B) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    {p : G.Walk u v} (hp : p.IsPath) : ∀ x ∈ p.support, x ∈ B := by
  classical
  let C : Set V := B ∪ {y | y ∈ p.support}
  have hCconn : (G.induce C).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, Or.inl hu⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    rcases hz with hzB | hzp
    · obtain ⟨q⟩ := hB.connected.preconnected ⟨u, hu⟩ ⟨z, hzB⟩
      exact ⟨(q.map (Embedding.induce B).toHom).induce C fun y hy ↦ by
        rw [Walk.support_map, List.mem_map] at hy
        obtain ⟨w, -, rfl⟩ := hy; exact Or.inl w.2⟩
    · exact ⟨(p.takeUntil z hzp).induce C fun y hy ↦
        Or.inr (Walk.support_takeUntil_subset_support p hzp hy)⟩
  have hCcut : ∀ x, ¬(G.induce C).IsCutVertex x :=
    hp.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hu hv
  have hBC : B = C := hB.eq_of_subset hCconn hCcut subset_union_left
  intro x hx; rw [hBC]; exact Or.inr hx

private lemma walk_length_induce :
    ∀ {u v : V} (hu : u ∈ B) (hv : v ∈ B) (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ B),
      (p.induce B hp : (G.induce B).Walk ⟨u, hu⟩ ⟨v, hv⟩).length = p.length
  | _, _, _, _, .nil, _ => rfl
  | u, _, _, hw, .cons (v := v) _ q, hp => by
    have hv : v ∈ B := hp v (List.mem_cons_of_mem u q.start_mem_support)
    simp only [Walk.induce_cons, Walk.length_cons]
    exact congrArg (· + 1) (walk_length_induce hv hw q
      fun x hx ↦ hp x (List.mem_cons_of_mem u hx))

/-- Shortest-path distance in the subgraph induced by a block agrees with distance in the
ambient graph. -/
theorem IsBlock.induce_dist_eq (hB : G.IsBlock B) (u v : B) :
    (G.induce B).dist u v = G.dist u.1 v.1 := by
  refine le_antisymm ?_ (Hom.dist_le (Embedding.induce B).toHom (hB.connected.preconnected u v))
  have hrG : G.Reachable u.1 v.1 :=
    (hB.connected.preconnected u v).map (Embedding.induce B).toHom
  obtain ⟨p, hp, hlen⟩ := hrG.exists_path_of_dist
  have hmem := hB.mem_support_of_isPath u.2 v.2 hp
  calc (G.induce B).dist u v ≤ (p.induce B hmem).length := dist_le _
    _ = p.length := walk_length_induce u.2 v.2 p hmem
    _ = G.dist u.1 v.1 := hlen

end BlockConvexity

/-! ### 2. Cycle Automorphisms, Shortest-Path Metric, and Edge Count -/

section CycleMetric

/-- Rotation automorphism of `cycleGraph m` translating each vertex by `k`. -/
def cycleGraphShiftIso (m : ℕ) (k : Fin m) : cycleGraph m ≃g cycleGraph m :=
  match m with
  | 0 => Fin.elim0 k
  | _ + 1 =>
    { toFun x := x + k
      invFun x := x - k
      left_inv x := add_sub_cancel_right x k
      right_inv x := sub_add_cancel x k
      map_rel_iff' {x y} := by
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_right_eq_sub] }

@[simp] theorem cycleGraphShiftIso_apply {m : ℕ} (k x : Fin m) :
    cycleGraphShiftIso m k x = x + k := by
  cases m with | zero => exact Fin.elim0 k | succ _ => rfl

@[simp] theorem cycleGraphShiftIso_symm_apply {m : ℕ} (k x : Fin m) :
    (cycleGraphShiftIso m k).symm x = x - k := by
  cases m with | zero => exact Fin.elim0 k | succ _ => rfl

/-- Reflection automorphism of `cycleGraph m` negating each vertex modulo `m`. -/
def cycleGraphReflectIso (m : ℕ) : cycleGraph m ≃g cycleGraph m :=
  match m with
  | 0 => RelIso.refl _
  | _ + 1 =>
    { toFun x := -x
      invFun x := -x
      left_inv x := neg_neg x
      right_inv x := neg_neg x
      map_rel_iff' {x y} := by
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', neg_sub_neg, or_comm] }

@[simp] theorem cycleGraphReflectIso_apply {m : ℕ} (x : Fin m) :
    cycleGraphReflectIso m x = -x := by
  cases m with | zero => exact Fin.elim0 x | succ _ => rfl

@[simp] theorem cycleGraphReflectIso_symm_apply {m : ℕ} (x : Fin m) :
    (cycleGraphReflectIso m).symm x = -x := by
  cases m with | zero => exact Fin.elim0 x | succ _ => rfl

private lemma fin_neg_val {m : ℕ} (x : Fin m) :
    (-x).val = if x.val = 0 then 0 else m - x.val := by
  rw [Fin.neg_def]
  have := x.isLt
  split_ifs with hx
  · simp [hx]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_dist_zero_le_val {n : ℕ} :
    ∀ t (ht : t < n + 3), (cycleGraph (n + 3)).dist 0 ⟨t, ht⟩ ≤ t
  | 0, _ => by simp
  | t + 1, ht => by
    have hadj : (cycleGraph (n + 3)).Adj ⟨t, by omega⟩ ⟨t + 1, ht⟩ := by
      have h1 := TauCeti.cycleGraph_adj_add_one (m := n + 3) (by omega) ⟨t, by omega⟩
      have heq : (⟨t, by omega⟩ : Fin (n + 3)) + 1 = ⟨t + 1, ht⟩ := by
        ext; rw [Fin.val_add]; dsimp; exact Nat.mod_eq_of_lt ht
      exact heq ▸ h1
    calc (cycleGraph (n + 3)).dist 0 ⟨t + 1, ht⟩
        ≤ (cycleGraph (n + 3)).dist 0 ⟨t, by omega⟩ +
            (cycleGraph (n + 3)).dist ⟨t, by omega⟩ ⟨t + 1, ht⟩ :=
          connected_cycleGraph_add_one.dist_triangle
      _ ≤ t + 1 := Nat.add_le_add (cycleGraph_dist_zero_le_val t (by omega))
          (le_of_eq (dist_eq_one_iff_adj.mpr hadj))

private lemma cycleGraph_add_one_norm_step {n : ℕ} (x : Fin (n + 3)) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 3), x + 1 = y := ⟨x + 1, rfl⟩
  rw [hy, fin_neg_val x, fin_neg_val y]
  have hlt := x.isLt
  by_cases hx : x.val + 1 = n + 3
  · have hval : y.val = 0 := by
      rw [← hy, Fin.val_add]; change (x.val + 1) % (n + 3) = 0; simp [hx]
    simp only [hval, ↓reduceIte, min_def]
    split_ifs <;> omega
  · have hval : y.val = x.val + 1 := by
      rw [← hy, Fin.val_add]; change (x.val + 1) % (n + 3) = x.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hval, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, min_def]
    split_ifs <;> omega

private lemma cycleGraph_norm_step {n : ℕ} {x y : Fin (n + 3)}
    (hadj : (cycleGraph (n + 3)).Adj x y) :
    min y.val (-y).val ≤ min x.val (-x).val + 1 := by
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · exact (cycleGraph_add_one_norm_step x).1
  · exact (cycleGraph_add_one_norm_step y).2

private lemma cycleGraph_norm_walk {n : ℕ} :
    ∀ {u v : Fin (n + 3)} (p : (cycleGraph (n + 3)).Walk u v),
      min v.val (-v).val ≤ min u.val (-u).val + p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    have hstep := cycleGraph_norm_step hadj
    have hq := cycleGraph_norm_walk q
    simp only [Walk.length_cons]; omega

/-- In `cycleGraph m` (`m ≥ 3`), the shortest-path distance between `i` and `j` equals
`min (j - i).val (i - j).val`. -/
theorem cycleGraph_dist_eq {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).dist i j = min (j - i).val (i - j).val := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [← (cycleGraphShiftIso (n + 3) (-i)).dist_eq i j]
  simp only [cycleGraphShiftIso_apply, add_neg_cancel, sub_eq_add_neg]
  set k : Fin (n + 3) := j + -i
  have hneg : i + -j = -k := by dsimp [k]; abel
  rw [hneg]
  apply le_antisymm
  · refine le_min (cycleGraph_dist_zero_le_val k.val k.isLt) ?_
    rw [← (cycleGraphReflectIso (n + 3)).dist_eq 0 k]
    simpa using cycleGraph_dist_zero_le_val (-k).val (-k).isLt
  · obtain ⟨p, hp⟩ := connected_cycleGraph_add_one.exists_walk_length_eq_dist 0 k
    simpa [hp] using cycleGraph_norm_walk p

/-- Every pair of vertices in `cycleGraph m` (`m ≥ 3`) has distance at most `m / 2`. -/
theorem cycleGraph_dist_le_half {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).dist i j ≤ m / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [cycleGraph_dist_eq hm i j, show i - j = -(j - i) from (neg_sub j i).symm,
    fin_neg_val (j - i)]
  have := (j - i).isLt; simp only [min_def]; split_ifs <;> omega

/-- Distance in `cycleGraph m` (`m ≥ 3`) is strictly positive if and only if the vertices are
distinct. -/
theorem cycleGraph_dist_pos_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    0 < (cycleGraph m).dist i j ↔ i ≠ j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  exact ⟨fun h heq ↦ by simp [heq] at h, connected_cycleGraph_add_one.pos_dist_of_ne⟩

/-- For any two vertices `u, v` of `cycleGraph m` (`m ≥ 3`), there exists an automorphism
sending `u` to `0` and `v` to `⟨dist u v, _⟩`. -/
theorem exists_cycleGraph_iso_zero_and_dist {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    ∃ e : cycleGraph m ≃g cycleGraph m,
      e u = ⟨0, by omega⟩ ∧
        e v = ⟨(cycleGraph m).dist u v,
          Nat.lt_of_le_of_lt (cycleGraph_dist_le_half hm u v) (by omega)⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hdist := cycleGraph_dist_eq hm u v
  by_cases hle : (v - u).val ≤ (u - v).val
  · refine ⟨cycleGraphShiftIso (n + 3) (-u), by ext; simp, Fin.ext ?_⟩
    simp only [cycleGraphShiftIso_apply]
    rw [← sub_eq_add_neg, hdist, min_eq_left hle]
  · refine ⟨(cycleGraphShiftIso (n + 3) (-u)).trans (cycleGraphReflectIso (n + 3)),
      by ext; simp, Fin.ext ?_⟩
    simp only [RelIso.trans_apply, cycleGraphShiftIso_apply, cycleGraphReflectIso_apply]
    rw [show -(v + -u) = u - v by abel, hdist, min_eq_right (le_of_not_ge hle)]

/-- For `m ≥ 3`, `cycleGraph m` has exactly `m` edges. -/
theorem cycleGraph_edgeSet_ncard {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeSet.ncard = m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  let f : Fin (n + 3) → (cycleGraph (n + 3)).edgeSet :=
    fun i ↦ ⟨s(i, i + 1), (cycleGraph (n + 3)).mem_edgeSet.mpr
      (TauCeti.cycleGraph_adj_add_one hm i)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hs : (s(i, i + 1) : Sym2 (Fin (n + 3))) = s(j, j + 1) := congrArg Subtype.val hij
      rcases Sym2.eq_iff.mp hs with ⟨rfl, -⟩ | ⟨rfl, hji⟩
      · rfl
      · exfalso
        have h0 : (1 + 1 : Fin (n + 3)) = 0 := by
          calc (1 + 1 : Fin (n + 3)) = (j + 1 + 1) - j := by abel
            _ = j - j := by rw [hji]
            _ = 0 := sub_self j
        have hval : (1 + 1 : Fin (n + 3)).val = 2 := by
          rw [Fin.val_add]; change (1 + 1) % (n + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.ext_iff, hval] at h0; simp at h0
    · induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj he with rfl | rfl
        · exact ⟨a, rfl⟩
        · exact ⟨b, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

end CycleMetric

/-! ### 3. General `m`-Cycle Pointed Attachment (`attachCycle`) -/

section AttachCycle

/-- Pointed congruence of `attachGraph` in the base graph: an isomorphism `e : G ≃g G'` sending
`v₀` to `v₀'` induces `attachGraph G v₀ A H ≃g attachGraph G' v₀' A H`. -/
def attachGraphCongrLeft {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (A : Set W) (H : SimpleGraph W) :
    attachGraph G v₀ A H ≃g attachGraph G' v₀' A H where
  toFun := Sum.map e id
  invFun := Sum.map e.symm id
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' {a b} := by
    subst hv₀
    rcases a with x | u <;> rcases b with y | w <;> simp [e.map_adj_iff, e.injective.eq_iff]

@[simp] theorem attachGraphCongrLeft_apply_inl {V V' W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (A : Set W)
    (H : SimpleGraph W) (x : V) :
    attachGraphCongrLeft e hv₀ A H (Sum.inl x) = Sum.inl (e x) := by rfl

@[simp] theorem attachGraphCongrLeft_apply_inr {V V' W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (A : Set W)
    (H : SimpleGraph W) (w : W) :
    attachGraphCongrLeft e hv₀ A H (Sum.inr w) = Sum.inr w := by rfl

@[simp] theorem attachGraphCongrLeft_symm_apply_inl {V V' W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (A : Set W)
    (H : SimpleGraph W) (x : V') :
    (attachGraphCongrLeft e hv₀ A H).symm (Sum.inl x) = Sum.inl (e.symm x) := by rfl

@[simp] theorem attachGraphCongrLeft_symm_apply_inr {V V' W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (A : Set W)
    (H : SimpleGraph W) (w : W) :
    (attachGraphCongrLeft e hv₀ A H).symm (Sum.inr w) = Sum.inr w := by rfl

/-- Pointed attachment of an `m`-cycle (`m ≥ 3`) to `G` at `v₀`, formed by attaching
`pathGraph (m - 1)` along its endpoint set `{i | i.val = 0 ∨ i.val + 1 = m - 1}`. -/
def attachCycle {V : Type*} (G : SimpleGraph V) (v₀ : V) (m : ℕ) :
    SimpleGraph (V ⊕ Fin (m - 1)) :=
  attachGraph G v₀ {i : Fin (m - 1) | i.val = 0 ∨ i.val + 1 = m - 1} (pathGraph (m - 1))

/-- Unfolded characterization of `SimpleGraph.attachCycle` in terms of
`SimpleGraph.attachGraph`. -/
theorem attachCycle_def {V : Type*} (G : SimpleGraph V) (v₀ : V) (m : ℕ) :
    attachCycle G v₀ m =
      attachGraph G v₀ {i : Fin (m - 1) | i.val = 0 ∨ i.val + 1 = m - 1}
        (pathGraph (m - 1)) := by rfl

@[simp] theorem attachCycle_adj_inl_inl {V : Type*} {G : SimpleGraph V} (v₀ : V) (m : ℕ)
    (x y : V) : (attachCycle G v₀ m).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by rfl

@[simp] theorem attachCycle_adj_inr_inr {V : Type*} {G : SimpleGraph V} (v₀ : V) (m : ℕ)
    (i j : Fin (m - 1)) :
    (attachCycle G v₀ m).Adj (Sum.inr i) (Sum.inr j) ↔ (pathGraph (m - 1)).Adj i j := by rfl

@[simp] theorem attachCycle_adj_inl_inr {V : Type*} {G : SimpleGraph V} (v₀ : V) (m : ℕ)
    (x : V) (i : Fin (m - 1)) :
    (attachCycle G v₀ m).Adj (Sum.inl x) (Sum.inr i) ↔
      x = v₀ ∧ (i.val = 0 ∨ i.val + 1 = m - 1) := by rfl

@[simp] theorem attachCycle_adj_inr_inl {V : Type*} {G : SimpleGraph V} (v₀ : V) (m : ℕ)
    (i : Fin (m - 1)) (x : V) :
    (attachCycle G v₀ m).Adj (Sum.inr i) (Sum.inl x) ↔
      x = v₀ ∧ (i.val = 0 ∨ i.val + 1 = m - 1) := by rfl

/-- Decidable adjacency instance for `attachCycle G v₀ m`. -/
instance instDecidableRelAttachCycleAdj {V : Type*} (G : SimpleGraph V) (v₀ : V) (m : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (attachCycle G v₀ m).Adj :=
  inferInstanceAs (DecidableRel
    (attachGraph G v₀ {i : Fin (m - 1) | i.val = 0 ∨ i.val + 1 = m - 1}
      (pathGraph (m - 1))).Adj)

/-- Pointed congruence of `attachCycle` in the base graph: an isomorphism `e : G ≃g G'` sending
`v₀` to `v₀'` induces `attachCycle G v₀ m ≃g attachCycle G' v₀' m`. -/
def attachCycleCongrLeft {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (m : ℕ) :
    attachCycle G v₀ m ≃g attachCycle G' v₀' m :=
  attachGraphCongrLeft e hv₀ _ _

@[simp] theorem attachCycleCongrLeft_apply_inl {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (m : ℕ) (x : V) :
    attachCycleCongrLeft e hv₀ m (Sum.inl x) = Sum.inl (e x) := by rfl

@[simp] theorem attachCycleCongrLeft_apply_inr {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (m : ℕ)
    (i : Fin (m - 1)) :
    attachCycleCongrLeft e hv₀ m (Sum.inr i) = Sum.inr i := by rfl

@[simp] theorem attachCycleCongrLeft_symm_apply_inl {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (m : ℕ)
    (x : V') :
    (attachCycleCongrLeft e hv₀ m).symm (Sum.inl x) = Sum.inl (e.symm x) := by rfl

@[simp] theorem attachCycleCongrLeft_symm_apply_inr {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} (e : G ≃g G') (hv₀ : e v₀ = v₀') (m : ℕ)
    (i : Fin (m - 1)) :
    (attachCycleCongrLeft e hv₀ m).symm (Sum.inr i) = Sum.inr i := by rfl

/-- Canonical graph isomorphism between the newly attached block
`(attachCycle G v₀ m).induce (attachRightSet v₀ (Fin (m - 1)))` and `cycleGraph m` (`m ≥ 3`),
sending `Sum.inl v₀` to `0` and `Sum.inr i` to `i.val + 1`. -/
def attachCycleIso {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ} (hm : 3 ≤ m) :
    (attachCycle G v₀ m).induce (attachRightSet v₀ (Fin (m - 1))) ≃g cycleGraph m where
  toFun z := Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun i : Fin (m - 1) ↦ ⟨i.val + 1, by omega⟩) z.1
  invFun k :=
    if k.val = 0 then ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    else ⟨Sum.inr ⟨k.val - 1, by omega⟩, mem_attachRightSet_inr v₀ _⟩
  left_inv := by
    rintro ⟨x | i, hz⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp hz).symm; simp
    · ext; simp
  right_inv k := by
    by_cases hk : k.val = 0
    · ext; simp [hk]
    · ext; simp [hk]; omega
  map_rel_iff' {a b} := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have hsub_zero (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < n + 3) :
        ((⟨0, by omega⟩ : Fin (n + 3)) - ⟨t, ht2⟩).val = n + 3 - t := by
      have h := fin_neg_val (⟨t, ht2⟩ : Fin (n + 3))
      change (0 - ⟨t, ht2⟩ : Fin (n + 3)).val = n + 3 - t
      rw [zero_sub]; simpa [show t ≠ 0 by omega] using h
    have hsub_pos (s t : ℕ) (hs : s < n + 3) (ht : t < n + 3) :
        ((⟨s, hs⟩ : Fin (n + 3)) - ⟨t, ht⟩).val =
          if t ≤ s then s - t else n + 3 + s - t := by
      rw [Fin.val_sub]; dsimp
      split_ifs with hts
      · have hlt : (n + 3 - t) + s = n + 3 + (s - t) := by omega
        rw [hlt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rcases a with ⟨x | i, ha⟩ <;> rcases b with ⟨y | j, hb⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm; simp
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, cycleGraph_adj', comap_adj,
        Function.Embedding.subtype_apply, attachCycle_adj_inl_inr, true_and]
      rw [hsub_zero (j.val + 1) (by omega) (by omega),
        hsub_pos (j.val + 1) 0 (by omega) (by omega)]
      have := j.isLt; split_ifs <;> omega
    · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm
      simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, cycleGraph_adj', comap_adj,
        Function.Embedding.subtype_apply, attachCycle_adj_inr_inl, true_and]
      rw [hsub_zero (i.val + 1) (by omega) (by omega),
        hsub_pos (i.val + 1) 0 (by omega) (by omega)]
      have := i.isLt; split_ifs <;> omega
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, cycleGraph_adj', comap_adj,
        Function.Embedding.subtype_apply, attachCycle_adj_inr_inr, pathGraph_adj]
      rw [hsub_pos (i.val + 1) (j.val + 1) (by omega) (by omega),
        hsub_pos (j.val + 1) (i.val + 1) (by omega) (by omega)]
      have := i.isLt; have := j.isLt; split_ifs <;> omega

@[simp] theorem attachCycleIso_apply {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ}
    (hm : 3 ≤ m) (z : attachRightSet v₀ (Fin (m - 1))) :
    attachCycleIso G v₀ hm z =
      Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun i : Fin (m - 1) ↦ ⟨i.val + 1, by omega⟩) z.1 := by
  rfl

@[simp] theorem attachCycleIso_symm_apply {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ}
    (hm : 3 ≤ m) (k : Fin m) :
    (attachCycleIso G v₀ hm).symm k =
      if k.val = 0 then ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
      else ⟨Sum.inr ⟨k.val - 1, by omega⟩, mem_attachRightSet_inr v₀ _⟩ := by rfl

/-- Reversal automorphism of `pathGraph n` sending `i` to `i.rev`. -/
def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toFun := Fin.rev; invFun := Fin.rev; left_inv := Fin.rev_rev; right_inv := Fin.rev_rev
  map_rel_iff' {i j} := by
    simp only [Equiv.coe_fn_mk, pathGraph_adj, Fin.val_rev]
    have := i.isLt; have := j.isLt; omega

@[simp] theorem pathGraphRevIso_apply {n : ℕ} (i : Fin n) :
    pathGraphRevIso n i = i.rev := by rfl

@[simp] theorem pathGraphRevIso_symm_apply {n : ℕ} (i : Fin n) :
    (pathGraphRevIso n).symm i = i.rev := by rfl

/-- Reflection automorphism of `attachCycle G v₀ m` fixing `Sum.inl x` for every `x : V` and
reversing the attached path via `Fin.rev`. -/
def attachCycleSwapIso {V : Type*} (G : SimpleGraph V) (v₀ : V) (m : ℕ) :
    attachCycle G v₀ m ≃g attachCycle G v₀ m :=
  attachGraphCongrRight G v₀ (pathGraphRevIso (m - 1)) fun i ↦ by
    simp only [mem_ofPred_eq, pathGraphRevIso_apply, Fin.val_rev]
    have := i.isLt; omega

@[simp] theorem attachCycleSwapIso_apply_inl {V : Type*} (G : SimpleGraph V) (v₀ : V) (m : ℕ)
    (x : V) : attachCycleSwapIso G v₀ m (Sum.inl x) = Sum.inl x := by rfl

@[simp] theorem attachCycleSwapIso_apply_inr {V : Type*} (G : SimpleGraph V) (v₀ : V) (m : ℕ)
    (i : Fin (m - 1)) : attachCycleSwapIso G v₀ m (Sum.inr i) = Sum.inr i.rev := by rfl

@[simp] theorem attachCycleSwapIso_symm_apply_inl {V : Type*} (G : SimpleGraph V) (v₀ : V)
    (m : ℕ) (x : V) : (attachCycleSwapIso G v₀ m).symm (Sum.inl x) = Sum.inl x := by rfl

@[simp] theorem attachCycleSwapIso_symm_apply_inr {V : Type*} (G : SimpleGraph V) (v₀ : V)
    (m : ℕ) (i : Fin (m - 1)) :
    (attachCycleSwapIso G v₀ m).symm (Sum.inr i) = Sum.inr i.rev := by rfl

/-- The newly attached `m`-cycle block on `attachRightSet v₀ (Fin (m - 1))` is connected when
`m ≥ 3`. -/
theorem connected_induce_attachCycle {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ}
    (hm : 3 ≤ m) :
    ((attachCycle G v₀ m).induce (attachRightSet v₀ (Fin (m - 1)))).Connected := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  exact (attachCycleIso G v₀ hm).connected_iff.mpr connected_cycleGraph_add_one

/-- The newly attached `m`-cycle block on `attachRightSet v₀ (Fin (m - 1))` has no cut vertices
when `m ≥ 3`. -/
theorem not_isCutVertex_induce_attachCycle {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ}
    (hm : 3 ≤ m) (z : attachRightSet v₀ (Fin (m - 1))) :
    ¬((attachCycle G v₀ m).induce (attachRightSet v₀ (Fin (m - 1)))).IsCutVertex z := by
  rw [← (attachCycleIso G v₀ hm).isCutVertex_iff]; exact not_isCutVertex_cycleGraph hm _

/-- Attaching an `m`-cycle (`m ≥ 3`) to a connected graph yields a connected graph. -/
theorem connected_attachCycle {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (v₀ : V)
    {m : ℕ} (hm : 3 ≤ m) : (attachCycle G v₀ m).Connected :=
  connected_attachGraph hG (connected_induce_attachCycle G v₀ hm)

/-- On a nontrivial connected graph `G`, the blocks of `attachCycle G v₀ m` (`m ≥ 3`) are
`attachRightSet v₀ (Fin (m - 1))` together with `Sum.inl '' B` for blocks `B` of `G`. -/
theorem isBlock_attachCycle_iff {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v₀ : V) {m : ℕ} (hm : 3 ≤ m) {C : Set (V ⊕ Fin (m - 1))} :
    (attachCycle G v₀ m).IsBlock C ↔
      C = attachRightSet v₀ (Fin (m - 1)) ∨ ∃ B, G.IsBlock B ∧ C = Sum.inl '' B := by
  have : Nonempty (Fin (m - 1)) := ⟨⟨0, by omega⟩⟩
  exact isBlock_attachGraph_iff hG (connected_induce_attachCycle G v₀ hm)
    (not_isCutVertex_induce_attachCycle G v₀ hm)

/-- Attaching an `m`-cycle (`m ≥ 3`) to a nontrivial connected graph with finitely many blocks
increases `blockCount` by `1`. -/
theorem blockCount_attachCycle {V : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (hfin : {B : Set V | G.IsBlock B}.Finite) (v₀ : V) {m : ℕ} (hm : 3 ≤ m) :
    (attachCycle G v₀ m).blockCount = G.blockCount + 1 := by
  rw [blockCount_def, blockCount_def]
  have hset : {C : Set (V ⊕ Fin (m - 1)) | (attachCycle G v₀ m).IsBlock C} =
      insert (attachRightSet v₀ (Fin (m - 1)))
        ((fun B ↦ Sum.inl '' B) '' {B : Set V | G.IsBlock B}) := by
    ext C
    simp only [mem_ofPred_eq, mem_insert_iff, mem_image, isBlock_attachCycle_iff hG v₀ hm]
    exact or_congr_right (exists_congr fun B ↦ and_congr_right fun _ ↦ eq_comm)
  have hnotMem : attachRightSet v₀ (Fin (m - 1)) ∉
      (fun B ↦ Sum.inl '' B) '' {B : Set V | G.IsBlock B} := by
    rintro ⟨B, -, hB⟩
    have hw : Sum.inr (⟨0, by omega⟩ : Fin (m - 1)) ∈ attachRightSet v₀ (Fin (m - 1)) :=
      mem_attachRightSet_inr v₀ _
    rw [← hB] at hw; simp at hw
  rw [hset, Set.ncard_insert_of_notMem hnotMem (hfin.image _),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr Sum.inl_injective)]

/-- On a nontrivial connected graph `G`, the cut vertices of `attachCycle G v₀ m` (`m ≥ 3`) are
`Sum.inl v₀` together with `Sum.inl x` for cut vertices `x` of `G`. -/
theorem isCutVertex_attachCycle_iff_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (a : V ⊕ Fin (m - 1)) :
    (attachCycle G v₀ m).IsCutVertex a ↔
      ∃ x : V, a = Sum.inl x ∧ (G.IsCutVertex x ∨ x = v₀) :=
  isCutVertex_attachGraph_iff_of_not_isCutVertex hG ⟨⟨0, by omega⟩, Or.inl rfl⟩
    (not_isCutVertex_induce_attachCycle G v₀ hm) a

/-- Attaching an `m`-cycle (`m ≥ 3`) to a cactus graph preserves the cactus property. -/
theorem IsCactus.attachCycle {V : Type*} {G : SimpleGraph V} (hG : G.IsCactus) (v₀ : V)
    {m : ℕ} (hm : 3 ≤ m) : (SimpleGraph.attachCycle G v₀ m).IsCactus :=
  hG.attachGraph_of_iso_cycleGraph hm ⟨attachCycleIso G v₀ hm⟩

/-- Attaching an `m`-cycle to an `m`-uniform cactus preserves `m`-uniformity. -/
theorem IsUniformCactus.attachCycle {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hG : G.IsUniformCactus m) (v₀ : V) : (SimpleGraph.attachCycle G v₀ m).IsUniformCactus m :=
  hG.attachGraph ⟨attachCycleIso G v₀ hG.1⟩

private lemma iso_edgeSet_ncard_eq {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map e '' G₁.edgeSet = G₂.edgeSet := by
    ext z; induction z using Sym2.ind with | _ u w =>
      simp only [mem_image, mem_edgeSet]
      refine ⟨?_, fun huw ↦ ⟨s(e.symm u, e.symm w), e.symm.map_adj_iff.mpr huw, by simp⟩⟩
      rintro ⟨s, hs, hse⟩; induction s using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (hse : s(e a, e b) = s(u, w)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e.map_adj_iff.mpr hs
        · exact (e.map_adj_iff.mpr hs).symm
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Attaching an `m`-cycle (`m ≥ 3`) to a graph with finitely many edges adds `m` edges. -/
theorem edgeSet_ncard_attachCycle {V : Type*} {G : SimpleGraph V} (v₀ : V) {m : ℕ}
    (hG : G.edgeSet.Finite) (hm : 3 ≤ m) :
    (attachCycle G v₀ m).edgeSet.ncard = G.edgeSet.ncard + m := by
  let E₁ : Set (Sym2 (V ⊕ Fin (m - 1))) := Sym2.map Sum.inl '' G.edgeSet
  let R := attachRightSet v₀ (Fin (m - 1))
  let E₂ : Set (Sym2 (V ⊕ Fin (m - 1))) :=
    Sym2.map (Subtype.val : R → V ⊕ Fin (m - 1)) '' ((attachCycle G v₀ m).induce R).edgeSet
  have hunion : (attachCycle G v₀ m).edgeSet = E₁ ∪ E₂ := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [E₁, E₂, mem_union, mem_image, mem_edgeSet]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · rcases a with x | i <;> rcases b with y | j
        · exact Or.inl ⟨s(x, y), hab, rfl⟩
        · exact Or.inr ⟨s(⟨Sum.inl x, (mem_attachRightSet_inl v₀ x).mpr hab.1⟩,
            ⟨Sum.inr j, mem_attachRightSet_inr v₀ j⟩), hab, rfl⟩
        · exact Or.inr ⟨s(⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩,
            ⟨Sum.inl y, (mem_attachRightSet_inl v₀ y).mpr hab.1⟩), hab, rfl⟩
        · exact Or.inr ⟨s(⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩,
            ⟨Sum.inr j, mem_attachRightSet_inr v₀ j⟩), hab, rfl⟩
      · rintro (⟨s, hs, hse⟩ | ⟨s, hs, hse⟩)
        · induction s using Sym2.ind with | _ x' y' =>
            rcases Sym2.eq_iff.mp (hse : s(Sum.inl x', Sum.inl y') = s(a, b)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hs; exact hs.symm]
        · induction s using Sym2.ind with | _ a' b' =>
            rcases Sym2.eq_iff.mp (hse : s(a'.1, b'.1) = s(a, b)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hs; exact hs.symm]
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, -, heq⟩
    induction s₁ using Sym2.ind with | _ x y => induction s₂ using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at hs₁
      have heq' : s(a.1, b.1) = s(Sum.inl x, Sum.inl y) := heq
      rcases Sym2.eq_iff.mp heq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact G.ne_of_adj hs₁ (((mem_attachRightSet_inl v₀ x).mp (ha ▸ a.2)).trans
          ((mem_attachRightSet_inl v₀ y).mp (hb ▸ b.2)).symm)
      · exact G.ne_of_adj hs₁ (((mem_attachRightSet_inl v₀ x).mp (hb ▸ b.2)).trans
          ((mem_attachRightSet_inl v₀ y).mp (ha ▸ a.2)).symm)
  have hRfin : Finite R := (attachCycleIso G v₀ hm).toEquiv.finite_iff.mpr inferInstance
  rw [hunion, Set.ncard_union_eq hdisj (hG.image _) ((Set.toFinite _).image _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    iso_edgeSet_ncard_eq (attachCycleIso G v₀ hm), cycleGraph_edgeSet_ncard hm]

private abbrev collapseEndpointL {V W : Type*} (v₀ : V) (a : V ⊕ W) : V :=
  Sum.casesOn a id (fun _ ↦ v₀)

private def collapseLeftWalk {V W : Type*} {G : SimpleGraph V} {v₀ : V} {A : Set W}
    {H : SimpleGraph W} :
    ∀ {a b : V ⊕ W}, (attachGraph G v₀ A H).Walk a b →
      G.Walk (collapseEndpointL v₀ a) (collapseEndpointL v₀ b)
  | _, _, .nil => .nil
  | Sum.inl x, _, .cons (v := Sum.inl y) h q =>
    .cons ((attachGraph_adj_inl_inl v₀ A x y).mp h) (collapseLeftWalk q)
  | Sum.inl x, _, .cons (v := Sum.inr u) h q =>
    (collapseLeftWalk (a := Sum.inr u) q).copy
      ((attachGraph_adj_inl_inr v₀ A x u).mp h).1.symm rfl
  | Sum.inr u, _, .cons (v := Sum.inl y) h q =>
    (collapseLeftWalk (a := Sum.inl y) q).copy ((attachGraph_adj_inr_inl v₀ A u y).mp h).1 rfl
  | Sum.inr _, _, .cons (v := Sum.inr w) _ q => collapseLeftWalk (a := Sum.inr w) q

private abbrev collapseEndpointR {V : Type*} (v₀ : V) (W : Type*) :
    V ⊕ W → attachRightSet v₀ W
  | Sum.inl _ => ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
  | Sum.inr w => ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩

private def collapseRightWalk {V W : Type*} {G : SimpleGraph V} {v₀ : V} {A : Set W}
    {H : SimpleGraph W} :
    ∀ {a b : V ⊕ W}, (attachGraph G v₀ A H).Walk a b →
      ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Walk
        (collapseEndpointR v₀ W a) (collapseEndpointR v₀ W b)
  | _, _, .nil => .nil
  | Sum.inl _, _, .cons (v := Sum.inl y) _ q => collapseRightWalk (a := Sum.inl y) q
  | Sum.inl x, _, .cons (v := Sum.inr u) h q =>
    .cons (by simpa [induce_adj] using ((attachGraph_adj_inl_inr v₀ A x u).mp h).2)
      (collapseRightWalk (a := Sum.inr u) q)
  | Sum.inr u, _, .cons (v := Sum.inl y) h q =>
    .cons (by simpa [induce_adj] using ((attachGraph_adj_inr_inl v₀ A u y).mp h).2)
      (collapseRightWalk (a := Sum.inl y) q)
  | Sum.inr _, _, .cons (v := Sum.inr w) h q =>
    .cons (by simpa [induce_adj] using h) (collapseRightWalk (a := Sum.inr w) q)

private lemma length_collapseLeftWalk_add_collapseRightWalk {V W : Type*} {G : SimpleGraph V}
    {v₀ : V} {A : Set W} {H : SimpleGraph W} :
    ∀ {a b : V ⊕ W} (p : (attachGraph G v₀ A H).Walk a b),
      (collapseLeftWalk p).length + (collapseRightWalk p).length = p.length
  | _, _, .nil => rfl
  | Sum.inl _, _, .cons (v := Sum.inl _) _ q => by
    have ih := length_collapseLeftWalk_add_collapseRightWalk q
    simp only [collapseLeftWalk, collapseRightWalk, Walk.length_cons]; omega
  | Sum.inl _, _, .cons (v := Sum.inr _) _ q => by
    have ih := length_collapseLeftWalk_add_collapseRightWalk q
    simp only [collapseLeftWalk, collapseRightWalk, Walk.length_copy, Walk.length_cons]; omega
  | Sum.inr _, _, .cons (v := Sum.inl _) _ q => by
    have ih := length_collapseLeftWalk_add_collapseRightWalk q
    simp only [collapseLeftWalk, collapseRightWalk, Walk.length_copy, Walk.length_cons]; omega
  | Sum.inr _, _, .cons (v := Sum.inr _) _ q => by
    have ih := length_collapseLeftWalk_add_collapseRightWalk q
    simp only [collapseLeftWalk, collapseRightWalk, Walk.length_cons]; omega

private lemma length_collapseLeftWalk_le {V W : Type*} {G : SimpleGraph V} {v₀ : V} {A : Set W}
    {H : SimpleGraph W} {a b : V ⊕ W} (p : (attachGraph G v₀ A H).Walk a b) :
    (collapseLeftWalk p).length ≤ p.length := by
  have := length_collapseLeftWalk_add_collapseRightWalk p; omega

private lemma length_collapseRightWalk_le {V W : Type*} {G : SimpleGraph V} {v₀ : V} {A : Set W}
    {H : SimpleGraph W} {a b : V ⊕ W} (p : (attachGraph G v₀ A H).Walk a b) :
    (collapseRightWalk p).length ≤ p.length := by
  have := length_collapseLeftWalk_add_collapseRightWalk p; omega

/-- In `attachCycle G v₀ m` (`m ≥ 3`), the distance from `Sum.inl v₀` to `Sum.inr i` equals
`min (i.val + 1) (m - (i.val + 1))`. -/
theorem dist_attachCycle_inl_inr {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ} (hm : 3 ≤ m)
    (i : Fin (m - 1)) :
    (attachCycle G v₀ m).dist (Sum.inl v₀) (Sum.inr i) = min (i.val + 1) (m - (i.val + 1)) := by
  let a : attachRightSet v₀ (Fin (m - 1)) :=
    ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
  let b : attachRightSet v₀ (Fin (m - 1)) := ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩
  have hconn := connected_induce_attachCycle G v₀ hm
  have hdist_eq : (attachCycle G v₀ m).dist a.1 b.1 =
      ((attachCycle G v₀ m).induce (attachRightSet v₀ (Fin (m - 1)))).dist a b := by
    refine le_antisymm (Hom.dist_le (Embedding.induce _).toHom (hconn.preconnected a b)) ?_
    have hr : (attachCycle G v₀ m).Reachable a.1 b.1 :=
      (hconn.preconnected a b).map (Embedding.induce _).toHom
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact (dist_le (collapseRightWalk p)).trans ((length_collapseRightWalk_le p).trans hp.le)
  rw [hdist_eq, ← (attachCycleIso G v₀ hm).dist_eq a b]
  simp only [a, b, attachCycleIso_apply, Sum.elim_inl, Sum.elim_inr]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [cycleGraph_dist_eq hm]
  have h1 : ((⟨i.val + 1, by omega⟩ : Fin (n + 3)) - ⟨0, by omega⟩).val = i.val + 1 := by
    change (⟨i.val + 1, _⟩ - 0 : Fin (n + 3)).val = i.val + 1; simp
  have h2 : ((⟨0, by omega⟩ : Fin (n + 3)) - ⟨i.val + 1, by omega⟩).val =
      n + 3 - (i.val + 1) := by
    have h := fin_neg_val (⟨i.val + 1, by omega⟩ : Fin (n + 3))
    change (0 - ⟨i.val + 1, _⟩ : Fin (n + 3)).val = _
    simpa [show i.val + 1 ≠ 0 by omega] using h
  rw [h1, h2]

/-- Attaching an `m`-cycle (`m ≥ 3`) to a connected graph `G` preserves all pairwise distances
between vertices of `G`. -/
theorem dist_attachCycle_inl_inl {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (v₀ : V)
    {m : ℕ} (hm : 3 ≤ m) (x y : V) :
    (attachCycle G v₀ m).dist (Sum.inl x) (Sum.inl y) = G.dist x y := by
  refine le_antisymm (Hom.dist_le (attachGraphInlEmb G v₀ _ _).toHom (hG.preconnected x y)) ?_
  obtain ⟨p, hp⟩ := (connected_attachCycle hG v₀ hm).exists_walk_length_eq_dist
    (Sum.inl x) (Sum.inl y)
  exact (dist_le (collapseLeftWalk p)).trans ((length_collapseLeftWalk_le p).trans hp.le)

/-- In `attachCycle G v₀ m` (`m ≥ 3`) on a connected graph `G`, the distance from any base
vertex `Sum.inl x` to `Sum.inr i` equals `G.dist x v₀ + min (i.val + 1) (m - (i.val + 1))`. -/
theorem dist_attachCycle_inl_inr_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (x : V) (i : Fin (m - 1)) :
    (attachCycle G v₀ m).dist (Sum.inl x) (Sum.inr i) =
      G.dist x v₀ + min (i.val + 1) (m - (i.val + 1)) := by
  rw [← dist_attachCycle_inl_inr G v₀ hm i]
  apply le_antisymm
  · calc (attachCycle G v₀ m).dist (Sum.inl x) (Sum.inr i)
        ≤ (attachCycle G v₀ m).dist (Sum.inl x) (Sum.inl v₀) +
            (attachCycle G v₀ m).dist (Sum.inl v₀) (Sum.inr i) :=
          (connected_attachCycle hG v₀ hm).dist_triangle
      _ = G.dist x v₀ + (attachCycle G v₀ m).dist (Sum.inl v₀) (Sum.inr i) := by
          rw [dist_attachCycle_inl_inl hG v₀ hm x v₀]
  · obtain ⟨p, hp⟩ := (connected_attachCycle hG v₀ hm).exists_walk_length_eq_dist
      (Sum.inl x) (Sum.inr i)
    have hL : G.dist x v₀ ≤ (collapseLeftWalk p).length := dist_le (collapseLeftWalk p)
    let a : attachRightSet v₀ (Fin (m - 1)) :=
      ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    let b : attachRightSet v₀ (Fin (m - 1)) := ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩
    have hconn := connected_induce_attachCycle G v₀ hm
    have hR : (attachCycle G v₀ m).dist (Sum.inl v₀) (Sum.inr i) ≤
        (collapseRightWalk p).length :=
      (Hom.dist_le (Embedding.induce _).toHom (hconn.preconnected a b)).trans
        (dist_le (collapseRightWalk p))
    calc G.dist x v₀ + (attachCycle G v₀ m).dist (Sum.inl v₀) (Sum.inr i)
        ≤ (collapseLeftWalk p).length + (collapseRightWalk p).length := Nat.add_le_add hL hR
      _ = p.length := length_collapseLeftWalk_add_collapseRightWalk p
      _ = (attachCycle G v₀ m).dist (Sum.inl x) (Sum.inr i) := hp

end AttachCycle

/-! ### 4. Concrete Two-Cycle Cactus Witness (`attachCycle (cycleGraph 4) 0 4`) -/

section Witnesses

/-- Attaching a `4`-cycle at vertex `0` of `cycleGraph 4` produces a `4`-uniform cactus. -/
theorem isUniformCactus_attachCycle_cycleGraph_four :
    (attachCycle (cycleGraph 4) 0 4).IsUniformCactus 4 :=
  isUniformCactus_cycleGraph_four.attachCycle 0

/-- `attachCycle (cycleGraph 4) 0 4` is a cactus graph. -/
theorem isCactus_attachCycle_cycleGraph_four :
    (attachCycle (cycleGraph 4) 0 4).IsCactus :=
  isUniformCactus_attachCycle_cycleGraph_four.isCactus

/-- `attachCycle (cycleGraph 4) 0 4` has exactly `8` edges. -/
theorem edgeSet_ncard_attachCycle_cycleGraph_four :
    (attachCycle (cycleGraph 4) 0 4).edgeSet.ncard = 8 := by
  rw [edgeSet_ncard_attachCycle 0 (Set.toFinite _) (by decide),
    cycleGraph_edgeSet_ncard (by decide)]

/-- `attachCycle (cycleGraph 4) 0 4` has exactly `2` blocks. -/
theorem blockCount_attachCycle_cycleGraph_four :
    (attachCycle (cycleGraph 4) 0 4).blockCount = 2 := by
  rw [blockCount_attachCycle connected_cycleGraph_four (Set.toFinite _) 0 (by decide),
    blockCount_cycleGraph_four]

/-- `Sum.inl 0` is the unique cut vertex of `attachCycle (cycleGraph 4) 0 4`. -/
theorem isCutVertex_attachCycle_cycleGraph_four_iff (x : Fin 4 ⊕ Fin 3) :
    (attachCycle (cycleGraph 4) 0 4).IsCutVertex x ↔ x = Sum.inl 0 := by
  rw [isCutVertex_attachCycle_iff_of_connected connected_cycleGraph_four 0 (by decide)]
  rcases x with y | i <;> simp [not_isCutVertex_cycleGraph_four]

/-- In `attachCycle (cycleGraph 4) 0 4`, the distance from `Sum.inl 0` to `Sum.inr 1` is `2`. -/
theorem dist_attachCycle_cycleGraph_four_zero_inr_one :
    (attachCycle (cycleGraph 4) 0 4).dist (Sum.inl 0) (Sum.inr 1) = 2 := by
  rw [dist_attachCycle_inl_inr (cycleGraph 4) 0 (by decide) 1]; decide

/-- In `attachCycle (cycleGraph 4) 0 4`, the distance from `Sum.inl 2` to `Sum.inr 1` is `4`. -/
theorem dist_attachCycle_cycleGraph_four_two_inr_one :
    (attachCycle (cycleGraph 4) 0 4).dist (Sum.inl 2) (Sum.inr 1) = 4 := by
  rw [dist_attachCycle_inl_inr_of_connected connected_cycleGraph_four 0 (by decide) 2 1,
    cycleGraph_dist_eq (by decide) 2 0]; decide

/-- `attachCycle (cycleGraph 4) 0 4` is not a `3`-uniform cactus. -/
theorem not_isUniformCactus_attachCycle_cycleGraph_four_three :
    ¬(attachCycle (cycleGraph 4) 0 4).IsUniformCactus 3 := by
  intro h
  have hB : (attachCycle (cycleGraph 4) 0 4).IsBlock (attachRightSet 0 (Fin 3)) :=
    (isBlock_attachCycle_iff connected_cycleGraph_four 0 (by decide)).mpr (Or.inl rfl)
  have h1 := IsCycleBlock.ncard_eq (h.2.2 _ hB)
  have h2 := IsCycleBlock.ncard_eq ⟨attachCycleIso (cycleGraph 4) 0 (m := 4) (by decide)⟩
  rw [h1] at h2; exact absurd h2 (by decide)

end Witnesses

end SimpleGraph
