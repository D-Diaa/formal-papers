module

public import PaperLib.Combinatorics.StructuralDecomposition.TMinor
public import PaperLib.Combinatorics.StructuralDecomposition.TPerfect

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Gerards–Shepherd Theorem on t-Minor Closure of t-Perfection

This module proves under standard Lean axioms that t-perfection is preserved under t-contractions
and arbitrary t-minors across arbitrary (possibly infinite) vertex types (Gerards–Shepherd, 1998).

## Main declarations

* `PaperLib.SimpleGraph.IsTPerfect.tContract`: if `G` is t-perfect and `G.neighborSet v` is an
  independent set, then `G.tContract v` is t-perfect.
* `PaperLib.SimpleGraph.IsTPerfect.isTMinor`: if `G` is t-perfect and `IsTMinor H G`, then `H`
  is t-perfect.
* `PaperLib.SimpleGraph.isTPerfect_cycleGraph_four`,
  `PaperLib.SimpleGraph.isTPerfect_tContract_cycleGraph_four`: concrete t-contraction witnesses
  on $C_4$.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u v

/-! ### 1. List and Walk Helpers for t-Contractions -/

section WalkHelpers

private lemma list_isChain_isChain_tail {α : Type*} {r : α → α → Prop} {L : List α}
    (h : L.IsChain r) : L.tail.IsChain r := by
  cases L with
  | nil => simp
  | cons _ _ => simpa using h.tail

private lemma list_isChain_append_left {α : Type*} {r : α → α → Prop} :
    ∀ {L₁ L₂ : List α}, (L₁ ++ L₂).IsChain r → L₁.IsChain r
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | _ :: b :: rest, _, h => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
    rw [List.isChain_cons_cons]
    exact ⟨h.1, list_isChain_append_left h.2⟩

private lemma list_isChain_append_right {α : Type*} {r : α → α → Prop} {L₁ L₂ : List α}
    (h : (L₁ ++ L₂).IsChain r) : L₂.IsChain r := by
  induction L₁ with
  | nil => simpa using h
  | cons _ _ ih =>
    rw [List.cons_append] at h
    exact ih (list_isChain_isChain_tail h)

private lemma list_isChain_append_adj {α : Type*} {r : α → α → Prop} {L₁ L₂ : List α}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) (h : (L₁ ++ L₂).IsChain r) :
    r (L₁.getLast h₁) (L₂.head h₂) := by
  induction L₁ with
  | nil => exact absurd rfl h₁
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons b _ =>
        simp only [List.singleton_append, List.isChain_cons_cons] at h
        exact h.1
    | cons b rest' =>
      rw [List.cons_append] at h
      exact ih (List.cons_ne_nil _ _) (list_isChain_isChain_tail h)

private lemma mem_of_mem_takeWhile {α : Type*} {p : α → Bool} {L : List α} {a : α}
    (ha : a ∈ L.takeWhile p) : p a = true := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.takeWhile_cons] at ha
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact hpx
      · exact ih ha'
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp [hpxf] at ha

private lemma head_dropWhile_eq_false {α : Type*} {p : α → Bool} {L : List α}
    (h : L.dropWhile p ≠ []) : p ((L.dropWhile p).head h) = false := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hpx : p x = true
    · have hd : (x :: xs).dropWhile p = xs.dropWhile p := by simp [hpx]
      have h' : xs.dropWhile p ≠ [] := by rwa [← hd]
      have := ih h'
      simpa [hd] using this
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      have hd : (x :: xs).dropWhile p = x :: xs := by simp [hpxf]
      simpa [hd] using hpxf

private lemma list_sum_even_of_chain {W : Type*} {H : SimpleGraph W} {L : List W}
    (hchain : L.IsChain H.Adj) (heven : Even L.length) {f : W → ℝ}
    (hf_edge : ∀ a b : W, H.Adj a b → f a + f b ≤ 1) :
    2 * (L.map f).sum ≤ (L.length : ℝ) := by
  match L with
  | [] => simp
  | [_] => simp at heven
  | a :: b :: rest =>
    rw [List.isChain_cons_cons] at hchain
    have heven' : Even rest.length := by
      simp only [List.length_cons] at heven
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    have ih := list_sum_even_of_chain (list_isChain_isChain_tail hchain.2) heven' hf_edge
    simp only [List.tail_cons] at ih
    have hab : f a + f b ≤ 1 := hf_edge a b hchain.1
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma isCycle_of_odd_length_of_nodup_tail {W : Type*} {H : SimpleGraph W}
    {u : W} {w : H.Walk u u} (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) :
    w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact H.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact H.ne_of_adj h₁ hux
          · have hnodup' : (Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h
              exact h.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private def walkOfList {W : Type*} {H : SimpleGraph W} :
    ∀ (a : W) (L : List W) (b : W), (a :: L).IsChain H.Adj →
      (a :: L).getLast (List.cons_ne_nil a L) = b → H.Walk a b
  | a, [], b, _, hb => hb ▸ .nil
  | a, c :: rest, b, hchain, hb =>
    have hadj : H.Adj a c := (List.isChain_cons_cons.mp hchain).1
    have hchain' : (c :: rest).IsChain H.Adj := (List.isChain_cons_cons.mp hchain).2
    have hb' : (c :: rest).getLast (List.cons_ne_nil c rest) = b := by
      simpa using hb
    .cons hadj (walkOfList c rest b hchain' hb')

private lemma walkOfList_support {W : Type*} {H : SimpleGraph W} :
    ∀ (a : W) (L : List W) (b : W) (hchain : (a :: L).IsChain H.Adj)
      (hb : (a :: L).getLast (List.cons_ne_nil a L) = b),
      (walkOfList a L b hchain hb).support = a :: L
  | _, [], _, _, rfl => rfl
  | a, c :: rest, b, hchain, hb => by
    rw [walkOfList, Walk.support_cons,
      walkOfList_support c rest b (List.isChain_cons_cons.mp hchain).2 _]

private lemma walkOfList_length {W : Type*} {H : SimpleGraph W} (a : W) (L : List W) (b : W)
    (hchain : (a :: L).IsChain H.Adj) (hb : (a :: L).getLast (List.cons_ne_nil a L) = b) :
    (walkOfList a L b hchain hb).length = L.length := by
  have := (walkOfList a L b hchain hb).length_support
  rw [walkOfList_support] at this
  simp only [List.length_cons] at this
  omega

private lemma walk_lift_of_disjoint_closedNeighborSet {V : Type u} {G : SimpleGraph V} (v : V) :
    ∀ {a b : V} (p : G.Walk a b), (∀ w ∈ p.support, w ∉ G.closedNeighborSet v) →
      ∃ q : (G.tContract v).Walk (G.tContractProj v a) (G.tContractProj v b),
        q.length = p.length ∧ q.support = p.support.map (G.tContractProj v)
  | _, _, .nil, _ => ⟨.nil, rfl, rfl⟩
  | a, b, .cons (v := m) hadj p', hp => by
    have ha : a ∉ G.closedNeighborSet v := hp a (Walk.start_mem_support _)
    have hm : m ∉ G.closedNeighborSet v := hp m (by simp [Walk.support_cons])
    have hp' : ∀ w ∈ p'.support, w ∉ G.closedNeighborSet v :=
      fun w hw ↦ hp w (by simp [Walk.support_cons, hw])
    obtain ⟨q', hq'len, hq'supp⟩ := walk_lift_of_disjoint_closedNeighborSet v p' hp'
    have hne : G.tContractProj v a ≠ G.tContractProj v m := by
      intro heq
      rw [tContractProj_of_notMem_closedNeighborSet ha,
        tContractProj_of_notMem_closedNeighborSet hm] at heq
      simp only [Option.some.injEq, Subtype.mk.injEq] at heq
      exact G.ne_of_adj hadj heq
    have hadj' : (G.tContract v).Adj (G.tContractProj v a) (G.tContractProj v m) :=
      tContractProj_adj_of_ne hadj hne
    refine ⟨.cons hadj' q', by simp [hq'len], ?_⟩
    rw [Walk.support_cons, hq'supp, Walk.support_cons, List.map_cons]

private lemma list_isChain_map_tContractProj {V : Type u} {G : SimpleGraph V} (v : V) :
    ∀ (L : List V), L.IsChain G.Adj → (∀ a ∈ L, a ∉ G.closedNeighborSet v) →
      (L.map (G.tContractProj v)).IsChain (G.tContract v).Adj
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, hL, hLout => by
    rw [List.isChain_cons_cons] at hL
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    have ha : a ∉ G.closedNeighborSet v := hLout a (by simp)
    have hb : b ∉ G.closedNeighborSet v := hLout b (by simp)
    have hne : G.tContractProj v a ≠ G.tContractProj v b := by
      intro h
      rw [tContractProj_of_notMem_closedNeighborSet ha,
        tContractProj_of_notMem_closedNeighborSet hb] at h
      simp only [Option.some.injEq, Subtype.mk.injEq] at h
      exact G.ne_of_adj hL.1 h
    exact ⟨tContractProj_adj_of_ne hL.1 hne,
      list_isChain_map_tContractProj v (b :: rest) hL.2 fun z hz ↦ hLout z (by simp [hz])⟩

end WalkHelpers

/-! ### 2. Gerards–Shepherd Theorem -/

section GerardsShepherd

private lemma tContract_cycle_even_odd_block {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    (v : V) {x : Option {x : V // x ≠ v ∧ ¬ G.Adj v x} → ℝ}
    (hx : x ∈ tStableSetPolytope (G.tContract v))
    {A : List V} (hAne : A ≠ []) (hA_chain : A.IsChain G.Adj) (hA_nodup : A.Nodup)
    (hA_out : ∀ a ∈ A, a ∉ G.closedNeighborSet v)
    {wL wR : V} (hwL : wL ∈ G.neighborSet v) (hadjL : G.Adj wL (A.head hAne))
    (hwR : wR ∈ G.neighborSet v) (hadjR : G.Adj (A.getLast hAne) wR) :
    let y : V → ℝ := fun z ↦ if z = v then 1 - x none else x (G.tContractProj v z)
    2 * (x none + (A.map y).sum) ≤ (A.length : ℝ) + (if Even A.length then 0 else 1) := by
  classical
  intro y
  let proj : V → Option {x : V // x ≠ v ∧ ¬ G.Adj v x} := G.tContractProj v
  let PA : List (Option {x : V // x ≠ v ∧ ¬ G.Adj v x}) := A.map proj
  have hPA_ne : PA ≠ [] := by simp [PA, hAne]
  have hproj_inj : ∀ a ∈ A, ∀ b ∈ A, proj a = proj b → a = b := by
    intro a ha b hb heq
    dsimp [proj] at heq
    rw [tContractProj_of_notMem_closedNeighborSet (hA_out a ha),
      tContractProj_of_notMem_closedNeighborSet (hA_out b hb)] at heq
    simpa using heq
  have hPA_nodup : PA.Nodup := (List.nodup_map_iff_inj_on hA_nodup).mpr hproj_inj
  have hnone_notMem : none ∉ PA := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨a, ha, heq⟩ := hmem
    dsimp [proj] at heq
    rw [tContractProj_of_notMem_closedNeighborSet (hA_out a ha)] at heq
    exact Option.some_ne_none _ heq
  have hPA_chain : PA.IsChain (G.tContract v).Adj :=
    list_isChain_map_tContractProj v A hA_chain hA_out
  have hwL_proj : G.tContractProj v wL = none :=
    tContractProj_of_mem_closedNeighborSet ((mem_closedNeighborSet G v wL).mpr (Or.inr hwL))
  have hwR_proj : G.tContractProj v wR = none :=
    tContractProj_of_mem_closedNeighborSet ((mem_closedNeighborSet G v wR).mpr (Or.inr hwR))
  have hhead_out : A.head hAne ∉ G.closedNeighborSet v := hA_out _ (List.head_mem hAne)
  have hlast_out : A.getLast hAne ∉ G.closedNeighborSet v := hA_out _ (List.getLast_mem hAne)
  have hPA_head : PA.head hPA_ne = proj (A.head hAne) := by
    cases A with
    | nil => exact absurd rfl hAne
    | cons a _ => rfl
  have hPA_last : PA.getLast hPA_ne = proj (A.getLast hAne) := by
    simp [PA, List.getLast_map]
  have h_adj_head : (G.tContract v).Adj none (PA.head hPA_ne) := by
    rw [hPA_head]
    dsimp [proj]
    rw [← hwL_proj]
    refine tContractProj_adj_of_ne hadjL fun heq ↦ ?_
    rw [hwL_proj, tContractProj_of_notMem_closedNeighborSet hhead_out] at heq
    exact Option.some_ne_none _ heq.symm
  have h_adj_last : (G.tContract v).Adj (PA.getLast hPA_ne) none := by
    rw [hPA_last]
    dsimp [proj]
    rw [← hwR_proj]
    refine tContractProj_adj_of_ne hadjR fun heq ↦ ?_
    rw [hwR_proj, tContractProj_of_notMem_closedNeighborSet hlast_out] at heq
    exact Option.some_ne_none _ heq
  have hsum_PA : (PA.map x).sum = (A.map y).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a ha ↦ ?_)
    have ha_out : a ∉ G.closedNeighborSet v := hA_out a ha
    have hav : a ≠ v := fun h ↦ ha_out (h ▸ self_mem_closedNeighborSet G v)
    simp [y, proj, hav]
  rw [mem_tStableSetPolytope_iff] at hx
  by_cases heven : Even A.length
  · simp only [heven, ↓reduceIte, add_zero]
    cases hPA_eq : PA with
    | nil => exact absurd hPA_eq hPA_ne
    | cons p₀ pRest =>
      have hp₀ : p₀ = PA.head hPA_ne := by simp [hPA_eq]
      have h_adj₀ : (G.tContract v).Adj none p₀ := hp₀ ▸ h_adj_head
      have hPR_chain : (p₀ :: pRest).IsChain (G.tContract v).Adj := hPA_eq ▸ hPA_chain
      have hPR_last : (p₀ :: pRest).getLast (List.cons_ne_nil p₀ pRest) = PA.getLast hPA_ne := by
        simp [hPA_eq]
      let q := walkOfList p₀ pRest (PA.getLast hPA_ne) hPR_chain hPR_last
      let cA : (G.tContract v).Walk none none := Walk.cons h_adj₀ (q.concat h_adj_last)
      have hq_supp : q.support = PA := by
        simpa [q, hPA_eq] using walkOfList_support p₀ pRest (PA.getLast hPA_ne) hPR_chain hPR_last
      have hPR_len : pRest.length + 1 = A.length := by
        have := congrArg List.length hPA_eq
        simp only [PA, List.length_map, List.length_cons] at this
        omega
      have hcA_len : cA.length = A.length + 1 := by
        simp only [cA, Walk.length_cons, Walk.length_concat, q, walkOfList_length]
        omega
      have hcA_odd : Odd cA.length := by
        rw [hcA_len]
        obtain ⟨k, hk⟩ := heven
        exact ⟨k, by omega⟩
      have hcA_tail : cA.support.tail = PA ++ [none] := by
        simp only [cA, Walk.support_cons, List.tail_cons, Walk.support_concat, hq_supp]
      have hcA_nodup : cA.support.tail.Nodup := by
        rw [hcA_tail, List.nodup_append]
        refine ⟨hPA_nodup, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        intro heq
        subst heq
        exact hnone_notMem ha
      have hcA_cyc : cA.IsCycle := isCycle_of_odd_length_of_nodup_tail hcA_odd hcA_nodup
      have hcyc_ineq := hx.2.2 none cA hcA_cyc hcA_odd
      rw [hcA_tail, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        hsum_PA] at hcyc_ineq
      have hlen_sub : ((cA.length - 1 : ℕ) : ℝ) / 2 = (A.length : ℝ) / 2 := by
        rw [hcA_len, Nat.add_sub_cancel]
      rw [hlen_sub] at hcyc_ineq
      linarith
  · simp only [heven, ↓reduceIte]
    let L' := none :: PA
    have hL'_chain : L'.IsChain (G.tContract v).Adj := by
      dsimp [L']
      rw [List.isChain_cons]
      refine ⟨fun b hb ↦ ?_, hPA_chain⟩
      rw [List.head?_eq_some_head hPA_ne] at hb
      cases hb
      exact h_adj_head
    have hL'_even : Even L'.length := by
      simp only [L', List.length_cons, PA, List.length_map]
      have hodd : Odd A.length := Nat.not_even_iff_odd.mp heven
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    have hbound := list_sum_even_of_chain hL'_chain hL'_even hx.2.1
    simp only [L', List.map_cons, List.sum_cons, List.length_cons, PA, List.length_map,
      Nat.cast_add, Nat.cast_one, hsum_PA] at hbound
    exact hbound

private lemma tContract_B_block {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (hv : G.IsIndepSet (G.neighborSet v))
    {x : Option {x : V // x ≠ v ∧ ¬ G.Adj v x} → ℝ} :
    ∀ {B : List V} (hBne : B ≠ []), B.IsChain G.Adj → B.Nodup →
      (∀ z ∈ B, z ∈ G.closedNeighborSet v) → B.head hBne ≠ v → B.getLast hBne ≠ v →
      let y : V → ℝ := fun z ↦ if z = v then 1 - x none else x (G.tContractProj v z)
      B.head hBne ∈ G.neighborSet v ∧ B.getLast hBne ∈ G.neighborSet v ∧
        (B.length = 1 ∨ B.length = 3) ∧
        2 * (B.map y).sum = (B.length : ℝ) - 1 + 2 * x none := by
  intro B hBne hchain hnodup hclosed hhead hlast y
  have y_nb : ∀ {w : V}, w ∈ G.neighborSet v → y w = x none := fun {w} hw ↦ by
    have hne : w ≠ v := G.ne_of_adj hw.symm
    have hw_cl : w ∈ G.closedNeighborSet v := (mem_closedNeighborSet G v w).mpr (Or.inr hw)
    dsimp [y]
    simp [hne, hw_cl]
  have hhead_cl : B.head hBne ∈ G.closedNeighborSet v := hclosed _ (List.head_mem hBne)
  have hhead_nb : B.head hBne ∈ G.neighborSet v := by
    rw [mem_closedNeighborSet] at hhead_cl
    exact hhead_cl.resolve_left hhead
  have hlast_cl : B.getLast hBne ∈ G.closedNeighborSet v := hclosed _ (List.getLast_mem hBne)
  have hlast_nb : B.getLast hBne ∈ G.neighborSet v := by
    rw [mem_closedNeighborSet] at hlast_cl
    exact hlast_cl.resolve_left hlast
  match B with
  | [] => exact absurd rfl hBne
  | [w₁] =>
    refine ⟨hhead_nb, hlast_nb, Or.inl rfl, ?_⟩
    have hw₁ : w₁ ∈ G.neighborSet v := hhead_nb
    simp [y_nb hw₁]
  | w₁ :: w₂ :: rest =>
    rw [List.isChain_cons_cons] at hchain
    have hw₁ : w₁ ∈ G.neighborSet v := hhead_nb
    have hw₂_cl : w₂ ∈ G.closedNeighborSet v := hclosed w₂ (by simp)
    rw [mem_closedNeighborSet] at hw₂_cl
    have hw₂ : w₂ = v := by
      rcases hw₂_cl with rfl | hw₂_nb
      · rfl
      · exact absurd hchain.1 (hv hw₁ hw₂_nb (G.ne_of_adj hchain.1))
    subst w₂
    cases rest with
    | nil =>
      simp only [List.getLast_cons (List.cons_ne_nil v []), List.getLast_singleton] at hlast
      exact absurd rfl hlast
    | cons w₃ rest' =>
      rw [List.isChain_cons_cons] at hchain
      have hw₃ : w₃ ∈ G.neighborSet v := hchain.2.1
      cases rest' with
      | nil =>
        refine ⟨hhead_nb, hlast_nb, Or.inr rfl, ?_⟩
        have hy_v : y v = 1 - x none := by simp [y]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          y_nb hw₁, hy_v, y_nb hw₃, List.length_cons, List.length_nil]
        norm_num
        ring
      | cons w₄ rest'' =>
        rw [List.isChain_cons_cons] at hchain
        have hw₄_cl : w₄ ∈ G.closedNeighborSet v := hclosed w₄ (by simp)
        rw [mem_closedNeighborSet] at hw₄_cl
        have hw₄ : w₄ = v := by
          rcases hw₄_cl with rfl | hw₄_nb
          · rfl
          · exact absurd hchain.2.2.1 (hv hw₃ hw₄_nb (G.ne_of_adj hchain.2.2.1))
        subst w₄
        exfalso
        simp at hnodup

private lemma tContract_cycle_list_bound {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (hv : G.IsIndepSet (G.neighborSet v))
    {x : Option {x : V // x ≠ v ∧ ¬ G.Adj v x} → ℝ}
    (hx : x ∈ tStableSetPolytope (G.tContract v))
    {u₀ : V} (hu₀ : u₀ ∉ G.closedNeighborSet v)
    {w₀ : V} (hw₀ : w₀ ∈ G.neighborSet v) (hadj₀ : G.Adj u₀ w₀) :
    ∀ n : ℕ, ∀ (L : List V), L.length ≤ n → ∀ (hLne : L ≠ []),
      L.IsChain G.Adj → L.Nodup →
      L.head hLne ∈ G.closedNeighborSet v → L.getLast hLne = u₀ →
      (∃ prev : V, prev ∉ G.closedNeighborSet v ∧ G.Adj prev (L.head hLne)) →
      let y : V → ℝ := fun z ↦ if z = v then 1 - x none else x (G.tContractProj v z)
      2 * (L.map y).sum ≤ (L.length : ℝ) - (if Odd L.length then 1 else 0) := by
  classical
  intro n
  induction n with
  | zero =>
    intro L hlen hLne
    exfalso
    have : 1 ≤ L.length := List.length_pos_of_ne_nil hLne
    omega
  | succ m ih =>
    intro L hlen hLne hchain hnodup hhead_cl hlast_eq ⟨prev, hprev_out, hprev_adj⟩ y
    let p_in : V → Bool := fun z ↦ decide (z ∈ G.closedNeighborSet v)
    let B := L.takeWhile p_in
    let rest := L.dropWhile p_in
    have hL_split : B ++ rest = L := List.takeWhile_append_dropWhile
    have hB_ne : B ≠ [] := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons a tl =>
        have ha : p_in a = true := decide_eq_true hhead_cl
        simp [B, ha]
    have hrest_ne : rest ≠ [] := by
      intro hnil
      have hB_eq : B = L := by simpa [hnil] using hL_split
      have hmem : L.getLast hLne ∈ L.takeWhile p_in := by
        change L.getLast hLne ∈ B
        rw [hB_eq]
        exact List.getLast_mem hLne
      have hp : p_in (L.getLast hLne) = true := mem_of_mem_takeWhile hmem
      have hin : L.getLast hLne ∈ G.closedNeighborSet v := of_decide_eq_true hp
      rw [hlast_eq] at hin
      exact hu₀ hin
    have hB_chain : B.IsChain G.Adj := list_isChain_append_left (hL_split.symm ▸ hchain)
    have hrest_chain : rest.IsChain G.Adj := list_isChain_append_right (hL_split.symm ▸ hchain)
    have hB_nodup : B.Nodup := (List.nodup_append.mp (hL_split.symm ▸ hnodup)).1
    have hrest_nodup : rest.Nodup := (List.nodup_append.mp (hL_split.symm ▸ hnodup)).2.1
    have hB_cl : ∀ z ∈ B, z ∈ G.closedNeighborSet v := fun z hz ↦ by
      have hp : p_in z = true := mem_of_mem_takeWhile (by simpa [B] using hz)
      exact of_decide_eq_true hp
    have hB_head_eq : B.head hB_ne = L.head hLne := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons a tl =>
        have ha : p_in a = true := decide_eq_true hhead_cl
        simp [B, ha]
    have hB_head_ne_v : B.head hB_ne ≠ v := fun h ↦ by
      rw [hB_head_eq] at h
      rw [h] at hprev_adj
      exact hprev_out ((mem_closedNeighborSet G v prev).mpr (Or.inr hprev_adj.symm))
    have hrest_head_out : rest.head hrest_ne ∉ G.closedNeighborSet v := by
      have hnot := head_dropWhile_eq_false (p := p_in) (L := L) hrest_ne
      simp only [p_in, decide_eq_false_iff_not] at hnot
      exact hnot
    have h_adj_B_rest : G.Adj (B.getLast hB_ne) (rest.head hrest_ne) :=
      list_isChain_append_adj hB_ne hrest_ne (hL_split.symm ▸ hchain)
    have hB_last_ne_v : B.getLast hB_ne ≠ v := fun h ↦ by
      rw [h] at h_adj_B_rest
      exact hrest_head_out ((mem_closedNeighborSet G v _).mpr (Or.inr h_adj_B_rest))
    obtain ⟨hB_head_nb, hB_last_nb, hB_len, hB_sum⟩ :=
      tContract_B_block (x := x) hv hB_ne hB_chain hB_nodup hB_cl hB_head_ne_v hB_last_ne_v
    have hB_odd : Odd B.length := by
      rcases hB_len with h1 | h3
      · rw [h1]; decide
      · rw [h3]; decide
    let p_out : V → Bool := fun z ↦ decide (z ∉ G.closedNeighborSet v)
    let A := rest.takeWhile p_out
    let L' := rest.dropWhile p_out
    have hrest_split : A ++ L' = rest := List.takeWhile_append_dropWhile
    obtain ⟨a, tl, hrest⟩ := List.exists_cons_of_ne_nil hrest_ne
    have hrest_head : rest.head hrest_ne = a := by simp [hrest]
    have ha_out : p_out a = true := decide_eq_true (hrest_head ▸ hrest_head_out)
    have hA_ne : A ≠ [] := by simp [A, hrest, ha_out]
    have hA_chain : A.IsChain G.Adj := list_isChain_append_left (hrest_split.symm ▸ hrest_chain)
    have hA_nodup : A.Nodup := (List.nodup_append.mp (hrest_split.symm ▸ hrest_nodup)).1
    have hA_out : ∀ a ∈ A, a ∉ G.closedNeighborSet v := fun a ha ↦ by
      have hp : p_out a = true := mem_of_mem_takeWhile (by simpa [A] using ha)
      exact of_decide_eq_true hp
    have hA_head_eq : A.head hA_ne = rest.head hrest_ne := by
      simp [A, hrest, ha_out]
    have hadjL : G.Adj (B.getLast hB_ne) (A.head hA_ne) := hA_head_eq.symm ▸ h_adj_B_rest
    have hrest_last : rest.getLast hrest_ne = u₀ := by
      have hBL : L.getLast hLne = (B ++ rest).getLast (hL_split.symm ▸ hLne) :=
        List.getLast_congr hLne (hL_split.symm ▸ hLne) hL_split.symm
      rw [← hlast_eq, hBL, List.getLast_append_of_ne_nil _ hrest_ne]
    by_cases hL'nil : L' = []
    · have hA_eq_rest : A = rest := by simpa [hL'nil] using hrest_split
      have hA_last : A.getLast hA_ne = u₀ := by
        rw [← hrest_last]
        exact List.getLast_congr hA_ne hrest_ne hA_eq_rest
      have hadjR : G.Adj (A.getLast hA_ne) w₀ := hA_last.symm ▸ hadj₀
      have hA_bound := tContract_cycle_even_odd_block v hx hA_ne hA_chain hA_nodup hA_out
        hB_last_nb hadjL hw₀ hadjR
      have hL_eq : L = B ++ A := by rw [← hL_split, ← hA_eq_rest]
      have hL_len : L.length = B.length + A.length := by rw [hL_eq, List.length_append]
      have hL_sum : (L.map y).sum = (B.map y).sum + (A.map y).sum := by
        rw [hL_eq, List.map_append, List.sum_append]
      by_cases hevenA : Even A.length
      · have hL_odd : Odd L.length := hL_len ▸ hB_odd.add_even hevenA
        simp only [hevenA, ↓reduceIte, add_zero] at hA_bound
        simp only [hL_odd, ↓reduceIte]
        rw [hL_sum, hL_len]
        push_cast
        linarith
      · have hL_not_odd : ¬ Odd L.length := by
          rw [hL_len, Nat.not_odd_iff_even]
          exact hB_odd.add_odd (Nat.not_even_iff_odd.mp hevenA)
        simp only [hevenA, ↓reduceIte] at hA_bound
        simp only [hL_not_odd, ↓reduceIte, sub_zero]
        rw [hL_sum, hL_len]
        push_cast
        linarith
    · have hL'_head_cl : L'.head hL'nil ∈ G.closedNeighborSet v := by
        have hnot := head_dropWhile_eq_false (p := p_out) (L := rest) hL'nil
        simp only [p_out, decide_eq_false_iff_not, not_not] at hnot
        exact hnot
      have h_adj_A_L' : G.Adj (A.getLast hA_ne) (L'.head hL'nil) :=
        list_isChain_append_adj hA_ne hL'nil (hrest_split.symm ▸ hrest_chain)
      have hL'_head_ne_v : L'.head hL'nil ≠ v := fun h ↦ by
        rw [h] at h_adj_A_L'
        exact hA_out _ (List.getLast_mem hA_ne)
          ((mem_closedNeighborSet G v _).mpr (Or.inr h_adj_A_L'.symm))
      have hL'_head_nb : L'.head hL'nil ∈ G.neighborSet v := by
        rw [mem_closedNeighborSet] at hL'_head_cl
        exact hL'_head_cl.resolve_left hL'_head_ne_v
      have hA_bound := tContract_cycle_even_odd_block v hx hA_ne hA_chain hA_nodup hA_out
        hB_last_nb hadjL hL'_head_nb h_adj_A_L'
      have hL_eq : L = B ++ A ++ L' := by rw [← hL_split, ← hrest_split, List.append_assoc]
      have hL'_len_lt : L'.length ≤ m := by
        have hlen_sum : L.length = B.length + A.length + L'.length := by
          rw [hL_eq, List.length_append, List.length_append]
        have hBpos : 1 ≤ B.length := List.length_pos_of_ne_nil hB_ne
        have hApos : 1 ≤ A.length := List.length_pos_of_ne_nil hA_ne
        omega
      have hL'_chain : L'.IsChain G.Adj :=
        list_isChain_append_right (hrest_split.symm ▸ hrest_chain)
      have hL'_nodup : L'.Nodup := (List.nodup_append.mp (hrest_split.symm ▸ hrest_nodup)).2.1
      have hL'_last : L'.getLast hL'nil = u₀ := by
        have hAR : rest.getLast hrest_ne = (A ++ L').getLast (hrest_split.symm ▸ hrest_ne) :=
          List.getLast_congr hrest_ne (hrest_split.symm ▸ hrest_ne) hrest_split.symm
        rw [← hrest_last, hAR, List.getLast_append_of_ne_nil _ hL'nil]
      have hL'_ih := ih L' hL'_len_lt hL'nil hL'_chain hL'_nodup hL'_head_cl hL'_last
        ⟨A.getLast hA_ne, hA_out _ (List.getLast_mem hA_ne), h_adj_A_L'⟩
      have hL_sum : (L.map y).sum = (B.map y).sum + (A.map y).sum + (L'.map y).sum := by
        rw [hL_eq, List.map_append, List.map_append, List.sum_append, List.sum_append]
      have hL_len : L.length = B.length + A.length + L'.length := by
        rw [hL_eq, List.length_append, List.length_append]
      by_cases hevenA : Even A.length
      · simp only [hevenA, ↓reduceIte, add_zero] at hA_bound
        have hL'_simp : 2 * (L'.map y).sum ≤ (L'.length : ℝ) := by
          by_cases hoddL' : Odd L'.length
          · simp only [hoddL', ↓reduceIte] at hL'_ih; linarith
          · simp only [hoddL', ↓reduceIte, sub_zero] at hL'_ih; exact hL'_ih
        rw [hL_sum, hL_len]
        have hsub1 : ((B.length + A.length + L'.length : ℕ) : ℝ) -
            (if Odd (B.length + A.length + L'.length) then (1 : ℝ) else 0) ≥
            ((B.length + A.length + L'.length : ℕ) : ℝ) - 1 := by
          by_cases hoddL : Odd (B.length + A.length + L'.length)
          · simp [hoddL]
          · simp [hoddL]
        push_cast at hsub1 ⊢
        linarith
      · simp only [hevenA, ↓reduceIte] at hA_bound
        have hoddA : Odd A.length := Nat.not_even_iff_odd.mp hevenA
        have hBA_even : Even (B.length + A.length) := hB_odd.add_odd hoddA
        have hiff_odd : Odd L.length ↔ Odd L'.length := by
          rw [hL_len]
          exact ⟨fun h ↦ by
            obtain ⟨k, hk⟩ := hBA_even
            obtain ⟨t, ht⟩ := h
            exact ⟨t - k, by omega⟩, fun h ↦ hBA_even.add_odd h⟩
        have htail_ind : (if Odd L.length then (1 : ℝ) else 0) =
            (if Odd L'.length then 1 else 0) := by
          by_cases hoddL' : Odd L'.length
          · simp [hoddL', hiff_odd.mpr hoddL']
          · simp [hoddL', show ¬ Odd L.length from fun h ↦ hoddL' (hiff_odd.mp h)]
        rw [htail_ind, hL_sum, hL_len]
        push_cast
        linarith

private lemma tContract_lift_mem_tStableSetPolytope {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {v : V} (hv : G.IsIndepSet (G.neighborSet v))
    {x : Option {x : V // x ≠ v ∧ ¬ G.Adj v x} → ℝ}
    (hx : x ∈ tStableSetPolytope (G.tContract v)) :
    (fun z : V ↦ if z = v then 1 - x none else x (G.tContractProj v z)) ∈ tStableSetPolytope G := by
  classical
  let y : V → ℝ := fun z ↦ if z = v then 1 - x none else x (G.tContractProj v z)
  have hx_mem := (mem_tStableSetPolytope_iff _ x).mp hx
  rw [mem_tStableSetPolytope_iff]
  refine ⟨fun z ↦ ?_, fun a b hab ↦ ?_, fun u c hc hodd ↦ ?_⟩
  · by_cases hzv : z = v
    · simp only [hzv, ↓reduceIte]
      have h01 := hx_mem.1 none
      exact ⟨by linarith, by linarith⟩
    · simp only [hzv, ↓reduceIte]
      exact hx_mem.1 _
  · by_cases ha : a = v
    · subst a
      have hb_ne : b ≠ v := G.ne_of_adj hab.symm
      have hb_cl : b ∈ G.closedNeighborSet v := (mem_closedNeighborSet G v b).mpr (Or.inr hab)
      simp only [↓reduceIte, hb_ne, tContractProj_of_mem_closedNeighborSet hb_cl]
      linarith
    · by_cases hb : b = v
      · subst b
        have ha_cl : a ∈ G.closedNeighborSet v :=
          (mem_closedNeighborSet G v a).mpr (Or.inr hab.symm)
        simp only [ha, ↓reduceIte, tContractProj_of_mem_closedNeighborSet ha_cl]
        linarith
      · have hne : G.tContractProj v a ≠ G.tContractProj v b := by
          by_cases ha_cl : a ∈ G.closedNeighborSet v <;> by_cases hb_cl : b ∈ G.closedNeighborSet v
          · rw [mem_closedNeighborSet] at ha_cl hb_cl
            have ha_nb : a ∈ G.neighborSet v := ha_cl.resolve_left ha
            have hb_nb : b ∈ G.neighborSet v := hb_cl.resolve_left hb
            exact absurd hab (hv ha_nb hb_nb (G.ne_of_adj hab))
          · rw [tContractProj_of_mem_closedNeighborSet ha_cl,
              tContractProj_of_notMem_closedNeighborSet hb_cl]
            exact fun h ↦ Option.some_ne_none _ h.symm
          · rw [tContractProj_of_notMem_closedNeighborSet ha_cl,
              tContractProj_of_mem_closedNeighborSet hb_cl]
            exact Option.some_ne_none _
          · rw [tContractProj_of_notMem_closedNeighborSet ha_cl,
              tContractProj_of_notMem_closedNeighborSet hb_cl]
            simpa using G.ne_of_adj hab
        simp only [ha, hb, ↓reduceIte]
        exact hx_mem.2.1 _ _ (tContractProj_adj_of_ne hab hne)
  · by_cases hall_out : ∀ z ∈ c.support, z ∉ G.closedNeighborSet v
    · obtain ⟨q, hq_len, hq_supp⟩ := walk_lift_of_disjoint_closedNeighborSet v c hall_out
      have hq_tail : q.support.tail = c.support.tail.map (G.tContractProj v) := by
        rw [hq_supp, List.map_tail]
      have hq_nodup : q.support.tail.Nodup := by
        rw [hq_tail, List.nodup_map_iff_inj_on hc.support_nodup]
        intro a ha b hb heq
        have ha_out := hall_out a (List.mem_of_mem_tail ha)
        have hb_out := hall_out b (List.mem_of_mem_tail hb)
        rw [tContractProj_of_notMem_closedNeighborSet ha_out,
          tContractProj_of_notMem_closedNeighborSet hb_out] at heq
        simpa using heq
      have hq_odd : Odd q.length := hq_len ▸ hodd
      have hq_cyc : q.IsCycle := isCycle_of_odd_length_of_nodup_tail hq_odd hq_nodup
      have hq_ineq := hx_mem.2.2 _ q hq_cyc hq_odd
      have hsum_eq : (c.support.tail.map y).sum = (q.support.tail.map x).sum := by
        rw [hq_tail, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun z hz ↦ ?_)
        have hz_out := hall_out z (List.mem_of_mem_tail hz)
        have hzv : z ≠ v := fun h ↦ hz_out (h ▸ self_mem_closedNeighborSet G v)
        simp [y, hzv]
      rw [hsum_eq, ← hq_len]
      exact hq_ineq
    · push Not at hall_out
      obtain ⟨w₁, hw₁_supp, hw₁_cl⟩ := hall_out
      have hex_out : ∃ z ∈ c.support, z ∉ G.closedNeighborSet v := by
        by_contra hall_in
        push Not at hall_in
        have hcol : (G.induce (G.closedNeighborSet v)).Colorable 2 := by
          refine ⟨Coloring.mk (fun z ↦ if z.1 = v then (0 : Fin 2) else 1) ?_⟩
          intro a b hadj
          have hab := induce_adj.mp hadj
          by_cases hav : a.1 = v <;> by_cases hbv : b.1 = v
          · exact absurd (hav.trans hbv.symm) (G.ne_of_adj hab)
          · simp [hav, hbv]
          · simp [hav, hbv]
          · exfalso
            have ha_nb : a.1 ∈ G.neighborSet v :=
              (mem_closedNeighborSet G v a.1).mp a.2 |>.resolve_left hav
            have hb_nb : b.1 ∈ G.neighborSet v :=
              (mem_closedNeighborSet G v b.1).mp b.2 |>.resolve_left hbv
            exact hv ha_nb hb_nb (G.ne_of_adj hab) hab
        have hlift : ∃ q : (G.induce (G.closedNeighborSet v)).Walk
            ⟨u, hall_in u c.start_mem_support⟩ ⟨u, hall_in u c.start_mem_support⟩,
            q.length = c.length := by
          have lift : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ G.closedNeighborSet v)
              (hb : b ∈ G.closedNeighborSet v) (_ : ∀ z ∈ p.support, z ∈ G.closedNeighborSet v),
              ∃ q : (G.induce (G.closedNeighborSet v)).Walk ⟨a, ha⟩ ⟨b, hb⟩,
                q.length = p.length := by
            intro a b p
            induction p with
            | nil => intro ha hb _; obtain rfl : ha = hb := rfl; exact ⟨.nil, rfl⟩
            | @cons a m b hadj p' ih =>
              intro ha hb hp
              have hm : m ∈ G.closedNeighborSet v := hp m (by simp [Walk.support_cons])
              obtain ⟨q', hq'⟩ := ih hm hb fun z hz ↦ hp z (by simp [Walk.support_cons, hz])
              exact ⟨.cons (induce_adj.mpr hadj) q', by simp [hq']⟩
          exact lift c (hall_in u c.start_mem_support) (hall_in u c.start_mem_support) hall_in
        obtain ⟨q, hqlen⟩ := hlift
        have hcol_q : Even q.length := isBipartite_iff_forall_walk_even_length.mp hcol _ q
        exact (Nat.not_even_iff_odd.mpr hodd) (hqlen ▸ hcol_q)
      obtain ⟨z₀, hz₀_supp, hz₀_out⟩ := hex_out
      let c₀ := c.rotate z₀ hz₀_supp
      have hc₀ : c₀.IsCycle := (Walk.isCycle_rotate hz₀_supp).mpr hc
      have hlen₀ : c₀.length = c.length := Walk.length_rotate c z₀ hz₀_supp
      have hw₁_c₀ : w₁ ∈ c₀.support := by
        by_cases heq : w₁ = z₀
        · exact heq ▸ c₀.start_mem_support
        · have hmem_tail : w₁ ∈ c.support.tail := by
            cases c with
            | nil => exact absurd rfl hc.ne_nil
            | cons _ q =>
              simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hw₁_supp ⊢
              exact hw₁_supp.elim (fun h ↦ h ▸ q.end_mem_support) id
          have hmem_c₀_tail : w₁ ∈ c₀.support.tail :=
            (Walk.support_rotate c z₀ hz₀_supp).perm.mem_iff.mpr hmem_tail
          exact List.mem_of_mem_tail hmem_c₀_tail
      have hcross : ∃ i : ℕ, i < c₀.length ∧ c₀.getVert i ∉ G.closedNeighborSet v ∧
          c₀.getVert (i + 1) ∈ G.closedNeighborSet v := by
        by_contra hno
        push Not at hno
        have hall : ∀ i : ℕ, i ≤ c₀.length → c₀.getVert i ∉ G.closedNeighborSet v := by
          intro i
          induction i with
          | zero => intro _; simpa [c₀] using hz₀_out
          | succ k ih =>
            intro hk
            exact hno k (by omega) (ih (by omega))
        obtain ⟨i, hid, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw₁_c₀
        exact hall i hi (hid.symm ▸ hw₁_cl)
      obtain ⟨idx, hidx_lt, hu₀_out, hw_cl⟩ := hcross
      let u₀ := c₀.getVert idx
      let w := c₀.getVert (idx + 1)
      have hadj_uw : G.Adj u₀ w := c₀.adj_getVert_succ hidx_lt
      have hw_ne_v : w ≠ v := fun h ↦ by
        rw [h] at hadj_uw
        exact hu₀_out ((mem_closedNeighborSet G v u₀).mpr (Or.inr hadj_uw.symm))
      have hw_nb : w ∈ G.neighborSet v :=
        ((mem_closedNeighborSet G v w).mp hw_cl).resolve_left hw_ne_v
      have hu₀_supp : u₀ ∈ c₀.support := c₀.getVert_mem_support idx
      let c₁ := c₀.rotate u₀ hu₀_supp
      have hc₁ : c₁.IsCycle := (Walk.isCycle_rotate hu₀_supp).mpr hc₀
      have hedge_mem : s(u₀, w) ∈ c₁.edges := by
        rw [(Walk.rotate_edges c₀ u₀ hu₀_supp).mem_iff]
        exact (Walk.mk_mem_edges_iff_exists c₀).mpr ⟨idx, hidx_lt, rfl⟩
      have hw_end : w = c₁.snd ∨ w = c₁.penultimate :=
        hc₁.isPath_tail.eq_snd_or_eq_penultimate_of_end_mem_edges hedge_mem
      have hchoose : ∃ (c₂ : G.Walk u₀ u₀), c₂.IsCycle ∧ c₂.length = c.length ∧
          c₂.support.tail.Perm c.support.tail ∧ c₂.snd = w := by
        rcases hw_end with h | h
        · refine ⟨c₁, hc₁, ?_, ?_, h.symm⟩
          · rw [Walk.length_rotate, hlen₀]
          · have p1 := (Walk.support_rotate c₀ u₀ hu₀_supp).perm
            have p2 := (Walk.support_rotate c z₀ hz₀_supp).perm
            exact p1.trans p2
        · refine ⟨c₁.reverse, hc₁.reverse, ?_, ?_, ?_⟩
          · rw [Walk.length_reverse, Walk.length_rotate, hlen₀]
          · have p0 : c₁.reverse.support.tail.Perm c₁.support.tail := by
              refine (List.perm_ext_iff_of_nodup hc₁.reverse.support_nodup hc₁.support_nodup).mpr
                fun z ↦ ?_
              have h1 : ∀ {a : V} {d : G.Walk a a}, d.IsCycle →
                  (z ∈ d.support.tail ↔ z ∈ d.support) := by
                intro a d hd
                cases d with
                | nil => exact absurd rfl hd.ne_nil
                | cons _ q =>
                  simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
                  exact ⟨Or.inr, fun hz ↦ hz.elim (fun h ↦ h ▸ q.end_mem_support) id⟩
              rw [h1 hc₁.reverse, h1 hc₁, Walk.support_reverse, List.mem_reverse]
            exact p0.trans ((Walk.support_rotate c₀ u₀ hu₀_supp).perm.trans
              (Walk.support_rotate c z₀ hz₀_supp).perm)
          · rw [Walk.snd_reverse]
            exact h.symm
      obtain ⟨c₂, hc₂, hlen₂, hperm₂, hsnd₂⟩ := hchoose
      have hc₂_tail_ne : c₂.support.tail ≠ [] := by
        intro hnil
        have h1 : c₂.support.tail.length = c₂.length := by
          rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
        rw [hnil, List.length_nil] at h1
        have := hc₂.three_le_length
        omega
      have hc₂_chain : c₂.support.tail.IsChain G.Adj := by
        have isChain_walk : ∀ {a b : V} (p : G.Walk a b), p.support.IsChain G.Adj := by
          intro a b p
          induction p with
          | nil => simp
          | cons hadj_p q ih =>
            rw [Walk.support_cons, List.isChain_cons]
            refine ⟨fun z hz ↦ ?_, ih⟩
            rw [List.head?_eq_some_head (Walk.support_ne_nil q), q.head_support] at hz
            cases hz
            exact hadj_p
        cases c₂ with
        | nil => exact absurd rfl hc₂.ne_nil
        | cons _ q =>
          simp only [Walk.support_cons, List.tail_cons]
          exact isChain_walk q
      have hc₂_head : c₂.support.tail.head hc₂_tail_ne = w := by
        cases c₂ with
        | nil => exact absurd rfl hc₂.ne_nil
        | cons _ q =>
          cases q with
          | nil => exact absurd hc₂.three_le_length (by simp)
          | cons _ _ => simpa [Walk.support_cons] using hsnd₂
      have hc₂_last : c₂.support.tail.getLast hc₂_tail_ne = u₀ := by
        cases c₂ with
        | nil => exact absurd rfl hc₂.ne_nil
        | cons _ q =>
          simp only [Walk.support_cons, List.tail_cons]
          exact q.getLast_support
      have hc₂_head_cl : c₂.support.tail.head hc₂_tail_ne ∈ G.closedNeighborSet v := by
        rw [hc₂_head]
        exact (mem_closedNeighborSet G v w).mpr (Or.inr hw_nb)
      have hc₂_tail_len : c₂.support.tail.length = c.length := by
        rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel, hlen₂]
      have hbound := tContract_cycle_list_bound hv hx hu₀_out hw_nb hadj_uw
        c₂.support.tail.length c₂.support.tail le_rfl hc₂_tail_ne hc₂_chain hc₂.support_nodup
        hc₂_head_cl hc₂_last ⟨u₀, hu₀_out, hc₂_head ▸ hadj_uw⟩
      simp only [hc₂_tail_len, hodd, ↓reduceIte] at hbound
      have hsum_perm : (c.support.tail.map y).sum = (c₂.support.tail.map y).sum :=
        (hperm₂.map y).sum_eq.symm
      rw [hsum_perm]
      have hc_pos : 1 ≤ c.length := by have := hc.three_le_length; omega
      have hsub_cast : ((c.length - 1 : ℕ) : ℝ) = (c.length : ℝ) - 1 := by
        rw [Nat.cast_sub hc_pos, Nat.cast_one]
      rw [hsub_cast]
      linarith

/-- **Gerards–Shepherd Theorem (1998), single t-contraction**: if `G` is t-perfect and `v` is a
vertex whose open neighborhood `G.neighborSet v` is an independent set, then `G.tContract v` is
t-perfect. -/
theorem IsTPerfect.tContract {V : Type u} {G : SimpleGraph V} (hG : IsTPerfect G) (v : V)
    (hv : G.IsIndepSet (G.neighborSet v)) : IsTPerfect (G.tContract v) := by
  classical
  rw [isTPerfect_iff]
  refine Set.Subset.antisymm (stableSetPolytope_subset_tStableSetPolytope (G.tContract v))
    fun x hx ↦ ?_
  let y : V → ℝ := fun z ↦ if z = v then 1 - x none else x (G.tContractProj v z)
  have hy_t : y ∈ tStableSetPolytope G := tContract_lift_mem_tStableSetPolytope hv hx
  rw [isTPerfect_iff] at hG
  have hy_stab : y ∈ stableSetPolytope G := hG ▸ hy_t
  rw [stableSetPolytope_def, mem_convexHull_iff_exists_fintype] at hy_stab
  obtain ⟨ι, _, w, z, hw0, hw1, hz_mem, hy_comb⟩ := hy_stab
  choose I hI_ind hI_eq using hz_mem
  have hinter_nb : ∀ i : ι, 0 < w i → v ∉ I i → ∀ u ∈ G.neighborSet v, u ∈ I i := by
    intro i hi hvnot u hu
    by_contra hunot
    have hu_cl : u ∈ G.closedNeighborSet v := (mem_closedNeighborSet G v u).mpr (Or.inr hu)
    have hune : u ≠ v := G.ne_of_adj hu.symm
    have hy_sum : y v + y u = 1 := by
      dsimp [y]
      simp only [↓reduceIte, hune, tContractProj_of_mem_closedNeighborSet hu_cl]
      ring
    have hcomb_sum : y v + y u = ∑ j : ι, w j * (z j v + z j u) := by
      rw [← hy_comb]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, mul_add]
    have hbound : ∀ j : ι, z j v + z j u ≤ 1 := fun j ↦ by
      rw [← hI_eq j]
      by_cases hvj : v ∈ I j <;> by_cases huj : u ∈ I j
      · exact absurd hu (hI_ind j hvj huj (G.ne_of_adj hu))
      · simp [hvj, huj]
      · simp [hvj, huj]
      · simp [hvj, huj]
    have hi_zero : z i v + z i u = 0 := by
      rw [← hI_eq i]
      simp [Set.indicator, hvnot, hunot]
    have hstrict : ∑ j : ι, w j * (z j v + z j u) < ∑ j : ι, w j * (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hbound j) (hw0 j))
        ⟨i, Finset.mem_univ i, by rw [hi_zero]; linarith⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hstrict
    linarith
  let J : ι → Set (Option {x : V // x ≠ v ∧ ¬ G.Adj v x}) := fun i ↦
    if 0 < w i then
      {a | match a with | none => v ∉ I i | some s => s.1 ∈ I i}
    else ∅
  have hJ_ind : ∀ i : ι, (G.tContract v).IsIndepSet (J i) := fun i a ha b hb hab hadj ↦ by
    by_cases hwi : 0 < w i
    · cases a with
      | none =>
        have ha' : v ∉ I i := by simpa [J, hwi] using ha
        cases b with
        | none => exact hab rfl
        | some s =>
          have hb' : s.1 ∈ I i := by simpa [J, hwi] using hb
          rw [tContract_adj_none_some] at hadj
          obtain ⟨u, hvu, hus⟩ := hadj
          have huI : u ∈ I i := hinter_nb i hwi ha' u hvu
          exact hI_ind i huI hb' (G.ne_of_adj hus) hus
      | some s =>
        have ha' : s.1 ∈ I i := by simpa [J, hwi] using ha
        cases b with
        | none =>
          have hb' : v ∉ I i := by simpa [J, hwi] using hb
          rw [tContract_adj_some_none] at hadj
          obtain ⟨u, hvu, hsu⟩ := hadj
          have huI : u ∈ I i := hinter_nb i hwi hb' u hvu
          exact hI_ind i ha' huI (G.ne_of_adj hsu) hsu
        | some s' =>
          have hb' : s'.1 ∈ I i := by simpa [J, hwi] using hb
          rw [tContract_adj_some_some] at hadj
          exact hI_ind i ha' hb' (G.ne_of_adj hadj) hadj
    · simp only [J, hwi, ↓reduceIte] at ha
      exact ha
  have hcomb_x : ∑ i : ι, w i • Set.indicator (J i) 1 = x := by
    ext a
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    cases a with
    | none =>
      have hterm : ∀ i : ι, w i * Set.indicator (J i) 1 none = w i - w i * z i v := fun i ↦ by
        by_cases hwi : 0 < w i
        · have hne : Set.indicator (J i) (1 : Option _ → ℝ) none =
              1 - Set.indicator (I i) (1 : V → ℝ) v := by
            rw [Set.indicator_apply, Set.indicator_apply]
            have hmem_J : (none ∈ J i) ↔ v ∉ I i := by
              simp [J, hwi]
            simp only [hmem_J, Pi.one_apply]
            by_cases hvI : v ∈ I i <;> simp [hvI]
          rw [hne, show Set.indicator (I i) (1 : V → ℝ) = z i from hI_eq i]
          ring
        · have hwzero : w i = 0 := le_antisymm (not_lt.mp hwi) (hw0 i)
          simp [hwzero]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hw1]
      have hy_v : ∑ i : ι, w i * z i v = y v := by
        have hv_app := congrFun hy_comb v
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hv_app
      rw [hy_v]
      simp only [y, ↓reduceIte]
      ring
    | some s =>
      have hs_out : s.1 ∉ G.closedNeighborSet v := by
        intro hcl
        rw [mem_closedNeighborSet] at hcl
        exact hcl.elim s.2.1 s.2.2
      have hterm : ∀ i : ι, w i * Set.indicator (J i) 1 (some s) = w i * z i s.1 := fun i ↦ by
        by_cases hwi : 0 < w i
        · have hse : Set.indicator (J i) (1 : Option _ → ℝ) (some s) =
              Set.indicator (I i) (1 : V → ℝ) s.1 := by
            rw [Set.indicator_apply, Set.indicator_apply]
            have hmem_J : (some s ∈ J i) ↔ s.1 ∈ I i := by
              simp [J, hwi]
            simp only [hmem_J, Pi.one_apply]
          rw [hse, show Set.indicator (I i) (1 : V → ℝ) = z i from hI_eq i]
        · have hwzero : w i = 0 := le_antisymm (not_lt.mp hwi) (hw0 i)
          simp [hwzero]
      simp_rw [hterm]
      have hy_s : ∑ i : ι, w i * z i s.1 = y s.1 := by
        have hs_app := congrFun hy_comb s.1
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hs_app
      rw [hy_s]
      simp only [y, s.2.1, ↓reduceIte, tContractProj_of_notMem_closedNeighborSet hs_out]
  rw [stableSetPolytope_def]
  exact mem_convexHull_of_exists_fintype w (fun i ↦ Set.indicator (J i) 1) hw0 hw1
    (fun i ↦ ⟨J i, hJ_ind i, rfl⟩) hcomb_x

private lemma isSameUnivTMinor_isTPerfect {W' V' : Type u} {H : SimpleGraph W'}
    {G : SimpleGraph V'} (h : IsSameUnivTMinor H G) (hG : IsTPerfect G) : IsTPerfect H := by
  induction h with
  | iso e => exact (Iso.isTPerfect_iff e).mpr hG
  | induce G S => exact hG.induce S
  | tContract G v hv => exact hG.tContract v hv
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hG)

/-- **Gerards–Shepherd Theorem (1998)**: every t-minor `H` of a t-perfect graph `G` (across
arbitrary universes) is t-perfect. -/
theorem IsTPerfect.isTMinor {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsTPerfect G) (hHG : IsTMinor H G) : IsTPerfect H := by
  rw [isTMinor_iff] at hHG
  obtain ⟨W', H', ⟨e⟩, h⟩ := hHG
  exact (Iso.isTPerfect_iff e).mpr (isSameUnivTMinor_isTPerfect h hG)

end GerardsShepherd

/-! ### 3. Concrete t-Contraction Witnesses on $C_4$ -/

section Witnesses

/-- The $4$-cycle `cycleGraph 4` is t-perfect. -/
theorem isTPerfect_cycleGraph_four : IsTPerfect (cycleGraph 4) := by
  classical
  rw [isTPerfect_iff]
  refine Set.Subset.antisymm (stableSetPolytope_subset_tStableSetPolytope (cycleGraph 4))
    fun x hx ↦ ?_
  rw [mem_tStableSetPolytope_iff] at hx
  have h01 : x 0 + x 1 ≤ 1 := hx.2.1 0 1 (by decide)
  have h03 : x 0 + x 3 ≤ 1 := hx.2.1 0 3 (by decide)
  have h21 : x 2 + x 1 ≤ 1 := hx.2.1 2 1 (by decide)
  have h23 : x 2 + x 3 ≤ 1 := hx.2.1 2 3 (by decide)
  have hmax : max (x 0) (x 2) + max (x 1) (x 3) ≤ 1 := by
    rcases le_total (x 0) (x 2) with h02 | h20 <;> rcases le_total (x 1) (x 3) with h13 | h31
    · rw [max_eq_right h02, max_eq_right h13]; exact h23
    · rw [max_eq_right h02, max_eq_left h31]; exact h21
    · rw [max_eq_left h20, max_eq_right h13]; exact h03
    · rw [max_eq_left h20, max_eq_left h31]; exact h01
  let w : Fin 7 → ℝ := fun
    | 0 => min (x 0) (x 2)
    | 1 => x 0 - min (x 0) (x 2)
    | 2 => x 2 - min (x 0) (x 2)
    | 3 => min (x 1) (x 3)
    | 4 => x 1 - min (x 1) (x 3)
    | 5 => x 3 - min (x 1) (x 3)
    | 6 => 1 - max (x 0) (x 2) - max (x 1) (x 3)
  let I : Fin 7 → Set (Fin 4) := fun
    | 0 => {0, 2}
    | 1 => {0}
    | 2 => {2}
    | 3 => {1, 3}
    | 4 => {1}
    | 5 => {3}
    | 6 => ∅
  have hw0 : ∀ i : Fin 7, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact le_min (hx.1 0).1 (hx.1 2).1
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
    · exact le_min (hx.1 1).1 (hx.1 3).1
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
    · linarith
  have hw1 : ∑ i : Fin 7, w i = 1 := by
    have h02 : min (x 0) (x 2) + max (x 0) (x 2) = x 0 + x 2 := min_add_max (x 0) (x 2)
    have h13 : min (x 1) (x 3) + max (x 1) (x 3) = x 1 + x 3 := min_add_max (x 1) (x 3)
    simp only [Fin.sum_univ_seven, w]
    linarith
  have hI : ∀ i : Fin 7,
      Set.indicator (I i) (1 : Fin 4 → ℝ) ∈
        (fun S : Set (Fin 4) ↦ Set.indicator S (1 : Fin 4 → ℝ)) ''
          {S : Set (Fin 4) | (cycleGraph 4).IsIndepSet S} := by
    intro i
    refine ⟨I i, ?_, rfl⟩
    fin_cases i <;> intro a ha b hb hab <;> revert a b ha hb hab <;> decide
  have hcomb : ∑ i : Fin 7, w i • Set.indicator (I i) (1 : Fin 4 → ℝ) = x := by
    ext j
    rw [Finset.sum_apply, Fin.sum_univ_seven]
    fin_cases j <;> simp [w, I, Set.indicator]
  rw [stableSetPolytope_def]
  exact mem_convexHull_of_exists_fintype w (fun i ↦ Set.indicator (I i) (1 : Fin 4 → ℝ))
    hw0 hw1 hI hcomb

/-- Contracting the closed neighborhood of `0` in `cycleGraph 4` preserves t-perfection. -/
theorem isTPerfect_tContract_cycleGraph_four : IsTPerfect ((cycleGraph 4).tContract 0) := by
  have hv : (cycleGraph 4).IsIndepSet ((cycleGraph 4).neighborSet 0) := by
    intro a ha b hb hab
    revert a b ha hb hab
    decide
  exact isTPerfect_cycleGraph_four.tContract 0 hv

end Witnesses

end PaperLib.SimpleGraph
