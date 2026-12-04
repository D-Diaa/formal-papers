module

public import PaperLib.Combinatorics.Regularity.DegreeVersion
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Bipartite Alternating Paths, Reservoir Connectors, and Ring Gluing via Regularity

This module develops the path-building primitives used to lift connected matchings and
`2`-matchings in regularity-reduced graphs into long paths and cycles in host graphs:

1. **List slicing and ring gluing**: converting duplicate-free `G.Adj`-chains to simple `G.Walk`
   paths, closing closed walks of length at least `3` with duplicate-free tails into simple cycles,
   and concatenating pairwise disjoint path segments and connecting bridges around a ring.
2. **DFS bipartite alternating long-path lemma**: inside any balanced disjoint `(ε, d)`-regular
   pair `(A, B)` with `ε < d`, `ε * #A ≤ k ≤ #A`, an alternating depth-first search produces a
   simple alternating path from `A` to `B` of even length `2 * l` with `l ≥ #A - 2 * k`.
3. **Non-decaying reservoir path connector**: along any sequence `W : Fin (t + 1) → Finset V` of
   pairwise disjoint equal-size clusters with consecutive `(ε, d)`-regular pairs (`ε < d`),
   endpoint subsets of size `≥ ε * m'` connect via a simple path passing one vertex through each
   intermediate reservoir `S i` of size `≥ 2 * ε * m'`, with zero decay in `t`.

## Main declarations

* `SimpleGraph.isCycle_of_three_le_length_of_nodup_tail_support`: cycle criterion via length `≥ 3`
  and duplicate-free tail support.
* `SimpleGraph.walk_of_list_slice`: simple path extraction from any sub-interval of a
  duplicate-free `G.Adj`-chain.
* `SimpleGraph.walk_append_ring`: gluing pairwise disjoint paths and connecting bridges into a
  single simple cycle.
* `SimpleGraph.exists_bipartite_path_of_isRegularPair`: DFS bipartite alternating long-path lemma.
* `SimpleGraph.exists_path_via_reservoirs`: non-decaying reservoir path connector.
* `SimpleGraph.witness_bipartite_path_fin6`, `SimpleGraph.witness_reservoir_path_fin6`: concrete
  finite witnesses on `Fin 6`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Cycle Closing, List Slicing, and Ring Gluing -/

section WalkHelpers

/-- Any closed walk of length at least `3` whose tail support has no duplicates is a simple
cycle. -/
theorem isCycle_of_three_le_length_of_nodup_tail_support {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hlen : 3 ≤ c.length) (hnodup : c.support.tail.Nodup) :
    c.IsCycle := by
  cases c with
  | nil => simp at hlen
  | @cons _ v _ hadj q =>
    rw [Walk.length_cons] at hlen
    rw [Walk.support_cons, List.tail_cons] at hnodup
    have hq_path : q.IsPath := (Walk.isPath_def q).mpr hnodup
    refine (Walk.cons_isCycle_iff q hadj).mpr ⟨hq_path, ?_⟩
    have hedge : ∀ {a : V} (p : G.Walk a u), p.IsPath → 2 ≤ p.length →
        ∀ x : V, x ≠ u → x = a → s(u, x) ∉ p.edges := by
      intro a p hp hplen x hxu hxa he
      cases p with
      | nil => simp at hplen
      | @cons _ b _ hadj' p' =>
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨hub, rfl⟩
          · exact hxu hxa
          · cases p' with
            | nil =>
              rw [Walk.length_cons, Walk.length_nil] at hplen
              omega
            | cons hadj'' p'' =>
              rw [Walk.cons_isPath_iff, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp
              exact hp.1.1 (hub ▸ p''.end_mem_support)
        · have hx_mem : x ∈ p'.support :=
            p'.mem_support_of_mem_edges hmem (Sym2.mem_mk_right u x)
          rw [Walk.cons_isPath_iff] at hp
          exact hp.2 (hxa ▸ hx_mem)
    exact hedge q hq_path (by omega) v hadj.symm.ne rfl

/-- Extracting a simple path from indices `a ≤ b` along a duplicate-free `G.Adj`-chain. -/
theorem walk_of_list_slice {V : Type*} (G : SimpleGraph V) (l : List V)
    (hchain : l.IsChain G.Adj) (hnodup : l.Nodup) :
    ∀ (d a b : ℕ), b - a = d → (hab : a ≤ b) → (hb : b < l.length) →
      ∃ p : G.Walk l[a] l[b], p.IsPath ∧ p.length = d ∧
        ∀ x ∈ p.support, ∃ k, ∃ (_ : k < l.length), a ≤ k ∧ k ≤ b ∧ l[k] = x := by
  intro d
  induction d with
  | zero =>
    intro a b hba hab hb
    have haeq : a = b := by omega
    subst haeq
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun x hx ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hx
      exact ⟨a, hb, le_rfl, le_rfl, hx.symm⟩⟩
  | succ d ih =>
    intro a b hba hab hb
    have ha1 : a + 1 ≤ b := by omega
    have ha1_lt : a + 1 < l.length := by omega
    obtain ⟨p', hp'_path, hp'_len, hp'_mem⟩ := ih (a + 1) b (by omega) ha1 hb
    have hadj : G.Adj l[a] l[a + 1] := (List.isChain_iff_getElem.mp hchain) a ha1_lt
    have hnot : l[a] ∉ p'.support := by
      intro hmem
      obtain ⟨k, hkl, hka1, hkb, hlk⟩ := hp'_mem l[a] hmem
      have hfun : (fun i : Fin l.length ↦ l[i.1]) ⟨k, hkl⟩ =
          (fun i : Fin l.length ↦ l[i.1]) ⟨a, by omega⟩ := hlk
      have heq : (⟨k, hkl⟩ : Fin l.length) = ⟨a, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) hfun
      have : k = a := congrArg Fin.val heq
      omega
    refine ⟨Walk.cons hadj p', hp'_path.cons hnot, by simp [hp'_len], fun x hx ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨a, by omega, le_rfl, hab, rfl⟩
    · obtain ⟨k, hkl, hka1, hkb, hlk⟩ := hp'_mem x hx'
      exact ⟨k, hkl, by omega, hkb, hlk⟩

private lemma walk_tail_dropLast_concat_end {V : Type*} {G : SimpleGraph V} {u v : V}
    (Q : G.Walk u v) (hQ : 1 ≤ Q.length) :
    Q.support.tail = Q.support.tail.dropLast ++ [v] := by
  have hnot : ¬ Q.Nil := Walk.not_nil_iff_lt_length.mpr hQ
  have hne : Q.support.tail ≠ [] := by
    cases Q with
    | nil => exact (hnot .nil).elim
    | cons _ _ => simp
  simpa using (List.dropLast_concat_getLast hne).symm.trans
    (by congr 1; simp [Walk.getLast_support])

private lemma walk_tail_dropLast_disjoint_end {V : Type*} {G : SimpleGraph V} {u v : V}
    (Q : G.Walk u v) (hQp : Q.IsPath) (hQ : 1 ≤ Q.length) :
    Q.support.tail.dropLast.Disjoint [v] := by
  have hst := walk_tail_dropLast_concat_end Q hQ
  have hnd : Q.support.tail.Nodup := hQp.support_nodup.sublist (List.tail_sublist _)
  rw [hst, List.nodup_append] at hnd
  exact fun a ha hb ↦ hnd.2.2 a ha a hb rfl

/-- **Ring gluing lemma.** Given `s ≥ 2` pairwise disjoint simple paths `P j` of length `≥ 3` and
connecting simple paths `Q j` of length `≥ 1` whose internal vertices are pairwise disjoint and
disjoint from every `P k`, concatenating `P 0, Q 0, ..., P (s - 1), Q (s - 1)` yields a simple
cycle covering every `P j`. -/
theorem walk_append_ring {V : Type*} {G : SimpleGraph V}
    (s : ℕ) (hs : 2 ≤ s) (x y : Fin s → V)
    (P : ∀ j : Fin s, G.Walk (x j) (y j))
    (Q : ∀ j : Fin s, G.Walk (y j) (x ⟨(j.1 + 1) % s, Nat.mod_lt _ (by omega)⟩))
    (hP_path : ∀ j, (P j).IsPath) (hQ_path : ∀ j, (Q j).IsPath)
    (hP_len : ∀ j, 3 ≤ (P j).length)
    (hQ_len : ∀ j, 1 ≤ (Q j).length)
    (hP_disj : Pairwise (fun j k ↦ List.Disjoint (P j).support (P k).support))
    (hQ_disj : Pairwise (fun j k ↦
      List.Disjoint (Q j).support.tail.dropLast (Q k).support.tail.dropLast))
    (hPQ_disj : ∀ j k, List.Disjoint (Q j).support.tail.dropLast (P k).support) :
    ∃ c : G.Walk (x ⟨0, by omega⟩) (x ⟨0, by omega⟩),
      c.IsCycle ∧
      (∀ j : Fin s, ∀ v ∈ (P j).support, v ∈ c.support) ∧
      (∀ v ∈ c.support, (∃ j : Fin s, v ∈ (P j).support) ∨
        (∃ j : Fin s, v ∈ (Q j).support.tail.dropLast)) := by
  have hs_pos : 0 < s := by omega
  let step : ∀ k ≤ s, Σ' (w : G.Walk (x ⟨0, hs_pos⟩) (x ⟨k % s, Nat.mod_lt _ hs_pos⟩)),
      (∀ j : Fin s, j.1 < k → ∀ v ∈ (P j).support, v ∈ w.support) ∧
      (∀ v ∈ w.support.tail,
        (∃ j : Fin s, j.1 < k ∧ v ∈ (P j).support.tail) ∨
        (∃ j : Fin s, j.1 < k ∧ v ∈ (Q j).support.tail)) ∧
      w.support.tail.Nodup ∧ (0 < k → 3 ≤ w.length) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨(Walk.nil).copy rfl (by simp), fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
        fun _ hv ↦ by simp at hv, by simp, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
    | succ k ih =>
      intro hks
      obtain ⟨w₀, hw₀_mem, hw₀_tail, hw₀_nd, _⟩ := ih (Nat.le_of_succ_le hks)
      let jk : Fin s := ⟨k, by omega⟩
      have hk_mod : k % s = k := Nat.mod_eq_of_lt (by omega)
      let w₁ : G.Walk (x ⟨0, hs_pos⟩) (x jk) := w₀.copy rfl (by simp [jk, hk_mod])
      let Qk := Q jk
      have hQ_supp := walk_tail_dropLast_concat_end Qk (hQ_len jk)
      let seg : G.Walk (x jk) (x ⟨(k + 1) % s, Nat.mod_lt _ hs_pos⟩) := (P jk).append Qk
      have hseg_tail : seg.support.tail = (P jk).support.tail ++ Qk.support.tail := by
        simp [seg, Walk.tail_support_append]
      have hseg_nd : seg.support.tail.Nodup := by
        rw [hseg_tail, hQ_supp, List.nodup_append]
        refine ⟨(hP_path jk).support_nodup.tail, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨(hQ_path jk).support_nodup.tail.sublist (List.dropLast_sublist _),
            List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
          exact walk_tail_dropLast_disjoint_end Qk (hQ_path jk) (hQ_len jk) ha (hab ▸ hb)
        · intro a ha b hb hab
          subst hab
          rw [List.mem_append, List.mem_singleton] at hb
          have haP : a ∈ (P jk).support := List.mem_of_mem_tail ha
          rcases hb with hb_int | rfl
          · exact hPQ_disj jk jk hb_int haP
          · have hne_jk : jk ≠ ⟨(k + 1) % s, Nat.mod_lt _ hs_pos⟩ := by
              intro heq
              have : k = (k + 1) % s := congrArg Fin.val heq
              rcases eq_or_lt_of_le (show k + 1 ≤ s by omega) with hEq | hLt
              · rw [hEq, Nat.mod_self] at this; omega
              · rw [Nat.mod_eq_of_lt hLt] at this; omega
            exact hP_disj hne_jk haP (Walk.start_mem_support _)
      let w := w₁.append seg
      have hw_tail : w.support.tail = w₁.support.tail ++ seg.support.tail := by
        simp [w, Walk.tail_support_append]
      have hw₁_tail_eq : w₁.support.tail = w₀.support.tail := by simp [w₁]
      refine ⟨w, fun j hj v hv ↦ ?_, fun v hv ↦ ?_, ?_, fun _ ↦ ?_⟩
      · rw [Walk.mem_support_append_iff]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · exact Or.inl (by simpa [w₁] using hw₀_mem j hjlt v hv)
        · exact Or.inr ((Walk.mem_support_append_iff _ _).mpr (Or.inl hv))
      · rw [hw_tail, hw₁_tail_eq, List.mem_append, hseg_tail, List.mem_append] at hv
        rcases hv with hv₀ | (hvP | hvQ)
        · rcases hw₀_tail v hv₀ with ⟨j, hj, hmem⟩ | ⟨j, hj, hmem⟩
          · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
        · exact Or.inl ⟨jk, Nat.lt_succ_self k, hvP⟩
        · exact Or.inr ⟨jk, Nat.lt_succ_self k, hvQ⟩
      · rw [hw_tail, hw₁_tail_eq, List.nodup_append]
        refine ⟨hw₀_nd, hseg_nd, fun v hv₀ v' hvseg hveq ↦ ?_⟩
        subst hveq
        rw [hseg_tail, List.mem_append, hQ_supp, List.mem_append, List.mem_singleton] at hvseg
        rcases hw₀_tail v hv₀ with ⟨j, hj, hmemP⟩ | ⟨j, hj, hmemQ⟩
        · have hj_ne : j ≠ jk := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
          have hvPj : v ∈ (P j).support := List.mem_of_mem_tail hmemP
          rcases hvseg with hvPk | (hvQint | rfl)
          · exact hP_disj hj_ne hvPj (List.mem_of_mem_tail hvPk)
          · exact hPQ_disj jk j hvQint hvPj
          · rcases lt_or_eq_of_le hks with hk_lt | hks_eq
            · have hk1_lt : (k + 1) % s = k + 1 := Nat.mod_eq_of_lt hk_lt
              have hj_ne' : j ≠ ⟨(k + 1) % s, Nat.mod_lt _ hs_pos⟩ := fun h ↦ by
                have hv' : j.1 = (k + 1) % s := congrArg Fin.val h
                rw [hk1_lt] at hv'; omega
              exact hP_disj hj_ne' hvPj (Walk.start_mem_support _)
            · have hmod0 : (k + 1) % s = 0 := by rw [hks_eq, Nat.mod_self]
              by_cases hj0 : j.1 = 0
              · have hj_eq : j = ⟨0, hs_pos⟩ := Fin.ext hj0
                subst hj_eq
                exact (hP_path ⟨0, hs_pos⟩).start_notMem_tail_support
                  (by simpa [jk, hmod0] using hmemP)
              · have hj_ne0 : j ≠ ⟨0, hs_pos⟩ := fun h ↦ hj0 (congrArg Fin.val h)
                have hj_ne' : j ≠ ⟨(k + 1) % s, Nat.mod_lt _ hs_pos⟩ := fun h ↦
                  hj_ne0 (Fin.ext (by simpa [hmod0] using congrArg Fin.val h))
                exact hP_disj hj_ne' hvPj (Walk.start_mem_support _)
        · have hj_ne : j ≠ jk := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
          have hQj_supp := walk_tail_dropLast_concat_end (Q j) (hQ_len j)
          rw [hQj_supp, List.mem_append, List.mem_singleton] at hmemQ
          have hsucc_eq : ⟨(j.1 + 1) % s, Nat.mod_lt _ hs_pos⟩ =
              (⟨j.1 + 1, by omega⟩ : Fin s) := Fin.ext (Nat.mod_eq_of_lt (by omega))
          have hvP_j1 : x ⟨j.1 + 1, by omega⟩ ∈ (P ⟨j.1 + 1, by omega⟩).support :=
            Walk.start_mem_support _
          rcases hmemQ with hvQj_int | rfl
          · rcases hvseg with hvPk | (hvQint | rfl)
            · exact hPQ_disj j jk hvQj_int (List.mem_of_mem_tail hvPk)
            · exact hQ_disj hj_ne hvQj_int hvQint
            · exact hPQ_disj j ⟨(k + 1) % s, Nat.mod_lt _ hs_pos⟩ hvQj_int
                (Walk.start_mem_support _)
          · rcases hvseg with hvPk | (hvQint | heq)
            · have hv_mem : x ⟨(j.1 + 1) % s, Nat.mod_lt _ hs_pos⟩ ∈ (P jk).support :=
                List.mem_of_mem_tail hvPk
              by_cases hjeq : j.1 + 1 = k
              · have hjk' : jk = ⟨j.1 + 1, by omega⟩ := Fin.ext hjeq.symm
                rw [hsucc_eq] at hvPk
                exact (hP_path jk).start_notMem_tail_support (hjk' ▸ hvPk)
              · have hne : (⟨j.1 + 1, by omega⟩ : Fin s) ≠ jk := fun h ↦
                  hjeq (congrArg Fin.val h)
                rw [hsucc_eq] at hv_mem
                exact hP_disj hne hvP_j1 hv_mem
            · exact hPQ_disj jk ⟨(j.1 + 1) % s, Nat.mod_lt _ hs_pos⟩ hvQint (hsucc_eq ▸ hvP_j1)
            · have hne : (⟨j.1 + 1, by omega⟩ : Fin s) ≠ ⟨(k + 1) % s, Nat.mod_lt _ hs_pos⟩ := by
                intro h
                have hv : j.1 + 1 = (k + 1) % s := congrArg Fin.val h
                rcases eq_or_lt_of_le hks with heq' | hlt
                · have hmod0 : (k + 1) % s = 0 := by rw [heq', Nat.mod_self]
                  rw [hmod0] at hv; omega
                · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              have hv_end : x ⟨j.1 + 1, by omega⟩ ∈
                  (P ⟨(k + 1) % s, Nat.mod_lt _ hs_pos⟩).support := by
                rw [← hsucc_eq, heq]
                exact Walk.start_mem_support _
              exact hP_disj hne hvP_j1 hv_end
      · have := hP_len jk; simp [w, w₁, seg]; omega
  obtain ⟨c₀, hc₀_mem, hc₀_tail, hc₀_nd, hc₀_len⟩ := step s le_rfl
  let c : G.Walk (x ⟨0, hs_pos⟩) (x ⟨0, hs_pos⟩) := c₀.copy rfl (by simp)
  have hc_cyc : c.IsCycle := isCycle_of_three_le_length_of_nodup_tail_support
    (by simpa [c] using hc₀_len hs_pos) (by simpa [c] using hc₀_nd)
  refine ⟨c, hc_cyc, fun j v hv ↦ by simpa [c] using hc₀_mem j j.isLt v hv, fun v hv ↦ ?_⟩
  have hcons : v = x ⟨0, hs_pos⟩ ∨ v ∈ c.support.tail := by
    cases hcw : c with
    | nil =>
      exfalso
      have h0 : c.length = 0 := by rw [hcw, Walk.length_nil]
      have h3 : 3 ≤ c.length := by simpa [c] using hc₀_len hs_pos
      omega
    | cons _ _ =>
      have hv' : v ∈ (Walk.cons _ _).support := hcw ▸ hv
      rw [Walk.support_cons, List.mem_cons] at hv'
      rw [Walk.support_cons, List.tail_cons]
      exact hv'
  rcases hcons with rfl | hv_tail
  · exact Or.inl ⟨⟨0, hs_pos⟩, Walk.start_mem_support _⟩
  · have hv0 : v ∈ c₀.support.tail := by simpa [c] using hv_tail
    rcases hc₀_tail v hv0 with ⟨j, _, hvP⟩ | ⟨j, _, hvQ⟩
    · exact Or.inl ⟨j, List.mem_of_mem_tail hvP⟩
    · rw [walk_tail_dropLast_concat_end (Q j) (hQ_len j), List.mem_append,
        List.mem_singleton] at hvQ
      rcases hvQ with hv_int | rfl
      · exact Or.inr ⟨j, hv_int⟩
      · exact Or.inl ⟨⟨(j.1 + 1) % s, Nat.mod_lt _ hs_pos⟩, Walk.start_mem_support _⟩

end WalkHelpers

/-! ### Section 2: DFS Bipartite Alternating Long-Path Lemma -/

section DFSBipartitePath

private def dfsInv {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (L : List V) (DA DB : Finset V) : Prop :=
  DA ⊆ A ∧ DB ⊆ B ∧ L.Nodup ∧ L.IsChain G.Adj ∧
  (∀ (i : ℕ) (hi : i < L.length), L[i] ∈ if i % 2 = 0 then A else B) ∧
  Disjoint DA L.toFinset ∧ Disjoint DB L.toFinset ∧
  (∀ a ∈ DA, ∀ b ∈ B \ (DB ∪ L.toFinset), ¬ G.Adj a b) ∧
  (∀ b ∈ DB, ∀ a ∈ A \ (DA ∪ L.toFinset), ¬ G.Adj b a) ∧
  #DA ≤ k ∧ #DB ≤ k

private def dfsMeasure {V : Type*} [DecidableEq V] (A B : Finset V) (L : List V)
    (DA DB : Finset V) : ℕ :=
  2 * (#(A \ (DA ∪ L.toFinset)) + #(B \ (DB ∪ L.toFinset))) + L.length

private lemma dfs_step {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hdisj : Disjoint A B) (k : ℕ) (hk : k ≤ #A)
    (L : List V) (DA DB : Finset V) (hinv : dfsInv G A B k L DA DB)
    (hDA : #DA < k) (hDB : #DB < k) :
    ∃ L' DA' DB', dfsInv G A B k L' DA' DB' ∧
      dfsMeasure A B L' DA' DB' < dfsMeasure A B L DA DB := by
  classical
  rcases hinv with ⟨hDAA, hDBB, hLnd, hLch, hLalt, hDAL, hDBL, hnoA, hnoB, _, _⟩
  cases L with
  | nil =>
    have hsub : DA ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨hDAA, fun heq ↦ by rw [heq] at hDA; omega⟩
    obtain ⟨a, haA, haDA⟩ := exists_of_ssubset hsub
    have haB : a ∉ B := Finset.disjoint_left.mp hdisj haA
    refine ⟨[a], DA, DB, ⟨hDAA, hDBB, List.nodup_singleton a, List.isChain_singleton _, ?_, ?_,
      ?_, ?_, ?_, hDA.le, hDB.le⟩, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
      subst hi0; simpa using haA
    · simpa [Finset.disjoint_singleton_right] using haDA
    · simpa [Finset.disjoint_singleton_right] using fun haDB ↦ haB (hDBB haDB)
    · intro x hx y hy
      rw [Finset.mem_sdiff, Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq] at hy
      exact hnoA x hx y (mem_sdiff.mpr ⟨hy.1, fun h ↦ by
        rcases mem_union.mp h with h1 | h2
        · exact hy.2 (Or.inl h1)
        · simp at h2⟩)
    · intro y hy x hx
      rw [Finset.mem_sdiff, Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq] at hx
      exact hnoB y hy x (mem_sdiff.mpr ⟨hx.1, fun h ↦ by
        rcases mem_union.mp h with h1 | h2
        · exact hx.2 (Or.inl h1)
        · simp at h2⟩)
    · have hA_card : #(A \ (DA ∪ ([a] : List V).toFinset)) <
          #(A \ (DA ∪ ([] : List V).toFinset)) :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ by
            rw [mem_sdiff] at hx ⊢
            exact ⟨hx.1, fun h ↦ hx.2 (mem_union.mpr (Or.inl (by simpa using h)))⟩,
            fun heq ↦ by
              have : a ∈ A \ (DA ∪ ([a] : List V).toFinset) :=
                heq ▸ mem_sdiff.mpr ⟨haA, by simp [haDA]⟩
              simp at this⟩)
      have hB_eq : B \ (DB ∪ ([a] : List V).toFinset) = B \ (DB ∪ ([] : List V).toFinset) := by
        ext x; simp only [mem_sdiff, mem_union, List.toFinset_nil, List.toFinset_cons,
          insert_empty_eq, mem_singleton, notMem_empty, or_false]
        exact ⟨fun ⟨hxB, hx⟩ ↦ ⟨hxB, fun h ↦ hx (Or.inl h)⟩,
          fun ⟨hxB, hx⟩ ↦ ⟨hxB, fun h ↦ h.elim hx fun hxa ↦ haB (hxa ▸ hxB)⟩⟩
      simp only [dfsMeasure, hB_eq, List.length_singleton, List.length_nil]
      omega
  | cons hd tl =>
    set n := (hd :: tl).length - 1
    have hn_lt : n < (hd :: tl).length := by simp [n]
    let v := (hd :: tl)[n]
    by_cases heven : n % 2 = 0
    · have hvA : v ∈ A := by simpa [heven] using hLalt n hn_lt
      by_cases hex : ∃ w ∈ B \ (DB ∪ (hd :: tl).toFinset), G.Adj v w
      · obtain ⟨w, hw, hadj⟩ := hex
        rw [mem_sdiff, mem_union] at hw
        obtain ⟨hwB, hw2⟩ := hw
        have hwDB : w ∉ DB := fun h ↦ hw2 (Or.inl h)
        have hwL : w ∉ (hd :: tl).toFinset := fun h ↦ hw2 (Or.inr h)
        have hwA : w ∉ A := Finset.disjoint_right.mp hdisj hwB
        let L' := (hd :: tl) ++ [w]
        have hL'_to : L'.toFinset = insert w (hd :: tl).toFinset := by
          ext x; simp only [L', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, mem_union, mem_insert, mem_singleton]
          tauto
        have hL'_len : L'.length = (hd :: tl).length + 1 := by simp [L']
        refine ⟨L', DA, DB, ⟨hDAA, hDBB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDA.le, hDB.le⟩, ?_⟩
        · exact hLnd.append (List.nodup_singleton w) fun x hx hmem ↦
            hwL (List.mem_toFinset.mpr ((List.mem_singleton.mp hmem) ▸ hx))
        · rw [List.isChain_iff_getElem]
          intro i hi
          rw [hL'_len] at hi
          by_cases hil : i + 1 < (hd :: tl).length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
            exact (List.isChain_iff_getElem.mp hLch) i hil
          · have hin : i = n := by dsimp [n]; simp only [List.length_cons] at hi hil ⊢; omega
            subst hin
            have hlen_pos : 0 < (hd :: tl).length := by simp
            have hidx : n + 1 - (hd :: tl).length = 0 := by dsimp [n]; omega
            rw [List.getElem_append_left hn_lt,
              List.getElem_append_right (by dsimp [n]; omega)]
            simp only [hidx, List.getElem_cons_zero]
            exact hadj
        · intro i hi
          rw [hL'_len] at hi
          by_cases hil : i < (hd :: tl).length
          · rw [List.getElem_append_left hil]; exact hLalt i hil
          · have hieq : i = (hd :: tl).length := by
              simp only [List.length_cons] at hi hil ⊢; omega
            subst hieq
            have hmod : (tl.length + 1) % 2 ≠ 0 := by
              change (tl.length + 1 - 1) % 2 = 0 at heven; omega
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            simpa [hmod] using hwB
        · rw [hL'_to, disjoint_insert_right]
          exact ⟨fun h ↦ hwA (hDAA h), hDAL⟩
        · rw [hL'_to, disjoint_insert_right]
          exact ⟨hwDB, hDBL⟩
        · intro a ha b hb
          rw [mem_sdiff, mem_union, hL'_to] at hb
          exact hnoA a ha b (mem_sdiff.mpr ⟨hb.1, fun h ↦ hb.2 (by
            rcases mem_union.mp h with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (mem_insert_of_mem h2))⟩)
        · intro b hb a ha
          rw [mem_sdiff, mem_union, hL'_to] at ha
          exact hnoB b hb a (mem_sdiff.mpr ⟨ha.1, fun h ↦ ha.2 (by
            rcases mem_union.mp h with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (mem_insert_of_mem h2))⟩)
        · have hA_eq : A \ (DA ∪ L'.toFinset) = A \ (DA ∪ (hd :: tl).toFinset) := by
            ext x; simp only [hL'_to, mem_sdiff, mem_union, mem_insert]
            exact ⟨fun ⟨hxA, hx⟩ ↦ ⟨hxA, fun h ↦ hx (h.elim Or.inl fun h2 ↦ Or.inr (Or.inr h2))⟩,
              fun ⟨hxA, hx⟩ ↦ ⟨hxA, fun h ↦ hx (h.elim Or.inl fun h2 ↦
                h2.elim (fun hxw ↦ (hwA (hxw ▸ hxA)).elim) Or.inr)⟩⟩
          have hB_lt : #(B \ (DB ∪ L'.toFinset)) < #(B \ (DB ∪ (hd :: tl).toFinset)) :=
            card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨fun x hx ↦ by
                rw [hL'_to] at hx
                rw [mem_sdiff, mem_union] at hx ⊢
                exact ⟨hx.1, fun h ↦ hx.2 (h.elim Or.inl fun h2 ↦ Or.inr (mem_insert_of_mem h2))⟩,
                fun heq ↦ by
                  have hmem : w ∈ B \ (DB ∪ L'.toFinset) :=
                    heq ▸ mem_sdiff.mpr ⟨hwB, fun h ↦ by
                      rcases mem_union.mp h with h1 | h2
                      · exact hwDB h1
                      · exact hwL h2⟩
                  rw [hL'_to, mem_sdiff, mem_union, mem_insert] at hmem
                  exact hmem.2 (Or.inr (Or.inl rfl))⟩)
          simp only [dfsMeasure, hA_eq, hL'_len]
          omega
      · push Not at hex
        let L' := (hd :: tl).dropLast
        have hdrop : (hd :: tl) = L' ++ [v] := by
          simpa [L', v, n, List.getLast_eq_getElem] using
            (List.dropLast_concat_getLast (List.cons_ne_nil hd tl)).symm
        have hvL' : v ∉ L' := by
          have hnd := hLnd
          rw [hdrop, List.nodup_append] at hnd
          exact fun h ↦ hnd.2.2 v h v (List.mem_singleton_self v) rfl
        have hvDA : v ∉ DA := fun h ↦
          Finset.disjoint_left.mp hDAL h (List.mem_toFinset.mpr (List.getElem_mem hn_lt))
        have hto : (hd :: tl).toFinset = insert v L'.toFinset := by
          conv_lhs => rw [hdrop, List.toFinset_append]
          simp
        have hB_eq : B \ (DB ∪ L'.toFinset) = B \ (DB ∪ (hd :: tl).toFinset) := by
          ext x; rw [hto]; simp only [mem_sdiff, mem_union, mem_insert]
          exact ⟨fun ⟨hxB, hx⟩ ↦ ⟨hxB, fun h ↦ hx (h.elim Or.inl fun h2 ↦
              h2.elim (fun hxv ↦ (Finset.disjoint_right.mp hdisj hxB (hxv ▸ hvA)).elim) Or.inr)⟩,
            fun ⟨hxB, hx⟩ ↦ ⟨hxB, fun h ↦ hx (h.elim Or.inl fun h2 ↦ Or.inr (Or.inr h2))⟩⟩
        have hA_eq : A \ (insert v DA ∪ L'.toFinset) = A \ (DA ∪ (hd :: tl).toFinset) := by
          ext x; rw [hto]; simp only [mem_sdiff, mem_union, mem_insert]; tauto
        refine ⟨L', insert v DA, DB, ⟨insert_subset_iff.mpr ⟨hvA, hDAA⟩, hDBB, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, hDB.le⟩, ?_⟩
        · exact hLnd.sublist (List.dropLast_sublist _)
        · exact hLch.prefix (List.dropLast_prefix _)
        · intro i hi
          have hi' : i < (hd :: tl).length := by
            simp only [L', List.length_dropLast, List.length_cons] at hi ⊢; omega
          simpa [L', List.getElem_dropLast] using hLalt i hi'
        · rw [disjoint_insert_left]
          refine ⟨by simpa using hvL', hDAL.mono_right ?_⟩
          intro x hx; rw [List.mem_toFinset] at hx ⊢
          exact List.dropLast_subset _ hx
        · exact hDBL.mono_right fun x hx ↦ by
            rw [List.mem_toFinset] at hx ⊢; exact List.dropLast_subset _ hx
        · intro a ha b hb
          rw [hB_eq] at hb
          rcases mem_insert.mp ha with rfl | ha'
          · exact hex b hb
          · exact hnoA a ha' b hb
        · intro b hb a ha
          rw [hA_eq] at ha
          exact hnoB b hb a ha
        · rw [card_insert_of_notMem hvDA]; omega
        · simp only [dfsMeasure, hA_eq, hB_eq, L', List.length_dropLast, List.length_cons]
          omega
    · have hodd : n % 2 = 1 := by omega
      have hvB : v ∈ B := by simpa [hodd] using hLalt n hn_lt
      by_cases hex : ∃ u ∈ A \ (DA ∪ (hd :: tl).toFinset), G.Adj v u
      · obtain ⟨u, hu, hadj⟩ := hex
        rw [mem_sdiff, mem_union] at hu
        obtain ⟨huA, hu2⟩ := hu
        have huDA : u ∉ DA := fun h ↦ hu2 (Or.inl h)
        have huL : u ∉ (hd :: tl).toFinset := fun h ↦ hu2 (Or.inr h)
        have huB : u ∉ B := Finset.disjoint_left.mp hdisj huA
        let L' := (hd :: tl) ++ [u]
        have hL'_to : L'.toFinset = insert u (hd :: tl).toFinset := by
          ext x; simp only [L', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, mem_union, mem_insert, mem_singleton]
          tauto
        have hL'_len : L'.length = (hd :: tl).length + 1 := by simp [L']
        refine ⟨L', DA, DB, ⟨hDAA, hDBB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDA.le, hDB.le⟩, ?_⟩
        · exact hLnd.append (List.nodup_singleton u) fun x hx hmem ↦
            huL (List.mem_toFinset.mpr ((List.mem_singleton.mp hmem) ▸ hx))
        · rw [List.isChain_iff_getElem]
          intro i hi
          rw [hL'_len] at hi
          by_cases hil : i + 1 < (hd :: tl).length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
            exact (List.isChain_iff_getElem.mp hLch) i hil
          · have hin : i = n := by dsimp [n]; simp only [List.length_cons] at hi hil ⊢; omega
            subst hin
            have hlen_pos : 0 < (hd :: tl).length := by simp
            have hidx : n + 1 - (hd :: tl).length = 0 := by dsimp [n]; omega
            rw [List.getElem_append_left hn_lt,
              List.getElem_append_right (by dsimp [n]; omega)]
            simp only [hidx, List.getElem_cons_zero]
            exact hadj
        · intro i hi
          rw [hL'_len] at hi
          by_cases hil : i < (hd :: tl).length
          · rw [List.getElem_append_left hil]; exact hLalt i hil
          · have hieq : i = (hd :: tl).length := by
              simp only [List.length_cons] at hi hil ⊢; omega
            subst hieq
            have hmod : (tl.length + 1) % 2 = 0 := by
              change (tl.length + 1 - 1) % 2 = 1 at hodd; omega
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            simpa [hmod] using huA
        · rw [hL'_to, disjoint_insert_right]
          exact ⟨huDA, hDAL⟩
        · rw [hL'_to, disjoint_insert_right]
          exact ⟨fun h ↦ huB (hDBB h), hDBL⟩
        · intro a ha b hb
          rw [mem_sdiff, mem_union, hL'_to] at hb
          exact hnoA a ha b (mem_sdiff.mpr ⟨hb.1, fun h ↦ hb.2 (by
            rcases mem_union.mp h with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (mem_insert_of_mem h2))⟩)
        · intro b hb a ha
          rw [mem_sdiff, mem_union, hL'_to] at ha
          exact hnoB b hb a (mem_sdiff.mpr ⟨ha.1, fun h ↦ ha.2 (by
            rcases mem_union.mp h with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (mem_insert_of_mem h2))⟩)
        · have hB_eq : B \ (DB ∪ L'.toFinset) = B \ (DB ∪ (hd :: tl).toFinset) := by
            ext x; simp only [hL'_to, mem_sdiff, mem_union, mem_insert]
            exact ⟨fun ⟨hxB, hx⟩ ↦ ⟨hxB, fun h ↦ hx (h.elim Or.inl fun h2 ↦ Or.inr (Or.inr h2))⟩,
              fun ⟨hxB, hx⟩ ↦ ⟨hxB, fun h ↦ hx (h.elim Or.inl fun h2 ↦
                h2.elim (fun hxu ↦ (huB (hxu ▸ hxB)).elim) Or.inr)⟩⟩
          have hA_lt : #(A \ (DA ∪ L'.toFinset)) < #(A \ (DA ∪ (hd :: tl).toFinset)) :=
            card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨fun x hx ↦ by
                rw [hL'_to] at hx
                rw [mem_sdiff, mem_union] at hx ⊢
                exact ⟨hx.1, fun h ↦ hx.2 (h.elim Or.inl fun h2 ↦ Or.inr (mem_insert_of_mem h2))⟩,
                fun heq ↦ by
                  have hmem : u ∈ A \ (DA ∪ L'.toFinset) :=
                    heq ▸ mem_sdiff.mpr ⟨huA, fun h ↦ by
                      rcases mem_union.mp h with h1 | h2
                      · exact huDA h1
                      · exact huL h2⟩
                  rw [hL'_to, mem_sdiff, mem_union, mem_insert] at hmem
                  exact hmem.2 (Or.inr (Or.inl rfl))⟩)
          simp only [dfsMeasure, hB_eq, hL'_len]
          omega
      · push Not at hex
        let L' := (hd :: tl).dropLast
        have hdrop : (hd :: tl) = L' ++ [v] := by
          simpa [L', v, n, List.getLast_eq_getElem] using
            (List.dropLast_concat_getLast (List.cons_ne_nil hd tl)).symm
        have hvL' : v ∉ L' := by
          have hnd := hLnd
          rw [hdrop, List.nodup_append] at hnd
          exact fun h ↦ hnd.2.2 v h v (List.mem_singleton_self v) rfl
        have hvDB : v ∉ DB := fun h ↦
          Finset.disjoint_left.mp hDBL h (List.mem_toFinset.mpr (List.getElem_mem hn_lt))
        have hto : (hd :: tl).toFinset = insert v L'.toFinset := by
          conv_lhs => rw [hdrop, List.toFinset_append]
          simp
        have hA_eq : A \ (DA ∪ L'.toFinset) = A \ (DA ∪ (hd :: tl).toFinset) := by
          ext x; rw [hto]; simp only [mem_sdiff, mem_union, mem_insert]
          exact ⟨fun ⟨hxA, hx⟩ ↦ ⟨hxA, fun h ↦ hx (h.elim Or.inl fun h2 ↦
              h2.elim (fun hxv ↦ (Finset.disjoint_left.mp hdisj hxA (hxv ▸ hvB)).elim) Or.inr)⟩,
            fun ⟨hxA, hx⟩ ↦ ⟨hxA, fun h ↦ hx (h.elim Or.inl fun h2 ↦ Or.inr (Or.inr h2))⟩⟩
        have hB_eq : B \ (insert v DB ∪ L'.toFinset) = B \ (DB ∪ (hd :: tl).toFinset) := by
          ext x; rw [hto]; simp only [mem_sdiff, mem_union, mem_insert]; tauto
        refine ⟨L', DA, insert v DB, ⟨hDAA, insert_subset_iff.mpr ⟨hvB, hDBB⟩, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, hDA.le, ?_⟩, ?_⟩
        · exact hLnd.sublist (List.dropLast_sublist _)
        · exact hLch.prefix (List.dropLast_prefix _)
        · intro i hi
          have hi' : i < (hd :: tl).length := by
            simp only [L', List.length_dropLast, List.length_cons] at hi ⊢; omega
          simpa [L', List.getElem_dropLast] using hLalt i hi'
        · exact hDAL.mono_right fun x hx ↦ by
            rw [List.mem_toFinset] at hx ⊢; exact List.dropLast_subset _ hx
        · rw [disjoint_insert_left]
          refine ⟨by simpa using hvL', hDBL.mono_right ?_⟩
          intro x hx; rw [List.mem_toFinset] at hx ⊢
          exact List.dropLast_subset _ hx
        · intro a ha b hb
          rw [hB_eq] at hb
          exact hnoA a ha b hb
        · intro b hb a ha
          rw [hA_eq] at ha
          rcases mem_insert.mp hb with rfl | hb'
          · exact hex a ha
          · exact hnoB b hb' a ha
        · rw [card_insert_of_notMem hvDB]; omega
        · simp only [dfsMeasure, hA_eq, hB_eq, L', List.length_dropLast, List.length_cons]
          omega

private lemma exists_dfsInv_terminal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hdisj : Disjoint A B) (k : ℕ) (hk : k ≤ #A) :
    ∃ L DA DB, dfsInv G A B k L DA DB ∧ (#DA = k ∨ #DB = k) := by
  have hrec : ∀ m L DA DB, dfsMeasure A B L DA DB = m → dfsInv G A B k L DA DB →
      ∃ L' DA' DB', dfsInv G A B k L' DA' DB' ∧ (#DA' = k ∨ #DB' = k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro L DA DB hm hinv
      by_cases hdone : #DA = k ∨ #DB = k
      · exact ⟨L, DA, DB, hinv, hdone⟩
      · have hltA : #DA < k := lt_of_le_of_ne hinv.2.2.2.2.2.2.2.2.2.1 (fun h ↦ hdone (.inl h))
        have hltB : #DB < k := lt_of_le_of_ne hinv.2.2.2.2.2.2.2.2.2.2 (fun h ↦ hdone (.inr h))
        obtain ⟨L', DA', DB', hinv', hlt⟩ :=
          dfs_step G A B hdisj k hk L DA DB hinv hltA hltB
        exact ih _ (hm ▸ hlt) L' DA' DB' rfl hinv'
  exact hrec _ [] ∅ ∅ rfl ⟨empty_subset _, empty_subset _, List.nodup_nil, .nil,
    fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, disjoint_empty_left _, disjoint_empty_left _,
    fun _ h ↦ (notMem_empty _ h).elim, fun _ h ↦ (notMem_empty _ h).elim,
    Nat.zero_le _, Nat.zero_le _⟩

private lemma card_toFinset_inter_eq {V : Type*} [DecidableEq V] (A B : Finset V)
    (hdisj : Disjoint A B) (L : List V) (hLnd : L.Nodup)
    (hLalt : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ if i % 2 = 0 then A else B) :
    #(L.toFinset ∩ A) = (L.length + 1) / 2 ∧ #(L.toFinset ∩ B) = L.length / 2 := by
  have hcardA : #(L.toFinset ∩ A) = #(Finset.univ.filter fun i : Fin L.length ↦ i.1 % 2 = 0) := by
    refine (Finset.card_bij (fun i _ ↦ L[i.1]) (fun i hi ↦ ?_) (fun i j _ _ h ↦ ?_)
      (fun x hx ↦ ?_)).symm
    · rw [Finset.mem_filter] at hi
      refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
      simpa [hi.2] using hLalt i.1 i.2
    · exact List.nodup_iff_injective_getElem.mp hLnd h
    · rw [Finset.mem_inter, List.mem_toFinset, List.mem_iff_getElem] at hx
      obtain ⟨⟨i, hi, rfl⟩, hxA⟩ := hx
      refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hodd
      have hB : L[i] ∈ B := by simpa [hodd] using hLalt i hi
      exact Finset.disjoint_left.mp hdisj hxA hB
  have hcardB : #(L.toFinset ∩ B) = #(Finset.univ.filter fun i : Fin L.length ↦ i.1 % 2 = 1) := by
    refine (Finset.card_bij (fun i _ ↦ L[i.1]) (fun i hi ↦ ?_) (fun i j _ _ h ↦ ?_)
      (fun x hx ↦ ?_)).symm
    · rw [Finset.mem_filter] at hi
      refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
      have hne : i.1 % 2 ≠ 0 := by omega
      simpa [hne] using hLalt i.1 i.2
    · exact List.nodup_iff_injective_getElem.mp hLnd h
    · rw [Finset.mem_inter, List.mem_toFinset, List.mem_iff_getElem] at hx
      obtain ⟨⟨i, hi, rfl⟩, hxB⟩ := hx
      refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hnot
      dsimp at hnot
      have heven : i % 2 = 0 := by omega
      have hA : L[i] ∈ A := by simpa [heven] using hLalt i hi
      exact Finset.disjoint_left.mp hdisj hA hxB
  have hfin : ∀ m : ℕ,
      #(Finset.univ.filter fun i : Fin m ↦ i.1 % 2 = 0) = (m + 1) / 2 ∧
      #(Finset.univ.filter fun i : Fin m ↦ i.1 % 2 = 1) = m / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h0 : #(Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 % 2 = 0) =
          #(Finset.univ.filter fun i : Fin m ↦ i.1 % 2 = 0) + (if m % 2 = 0 then 1 else 0) := by
        simp only [Finset.card_filter]
        rw [Fin.sum_univ_castSucc]; simp
      have h1 : #(Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 % 2 = 1) =
          #(Finset.univ.filter fun i : Fin m ↦ i.1 % 2 = 1) + (if m % 2 = 1 then 1 else 0) := by
        simp only [Finset.card_filter]
        rw [Fin.sum_univ_castSucc]; simp
      rw [h0, h1, ih.1, ih.2]
      split_ifs <;> omega
  exact ⟨hcardA.trans (hfin L.length).1, hcardB.trans (hfin L.length).2⟩

/-- **DFS bipartite alternating long-path lemma.** In a balanced disjoint `(ε, d)`-regular pair
`(A, B)` with `ε < d` and `ε * #A ≤ k ≤ #A`, there exists a duplicate-free alternating path `L` in
`G` starting in `A` and ending in `B` of even length `2 * l` with `l ≥ #A - 2 * k`. -/
theorem exists_bipartite_path_of_isRegularPair {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hcard : #A = #B) {ε d : ℝ} (hreg : G.IsRegularPair' ε d A B) (hdε : ε < d)
    {k : ℕ} (hkA : ε * (#A : ℝ) ≤ (k : ℝ)) (hk_le : k ≤ #A) :
    ∃ (l : ℕ) (L : List V), #A - 2 * k ≤ l ∧ L.length = 2 * l ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ if i % 2 = 0 then A else B := by
  classical
  obtain ⟨L, DA, DB, hinv, hdone⟩ := exists_dfsInv_terminal G A B hdisj k hk_le
  rcases hinv with ⟨hDAA, hDBB, hLnd, hLch, hLalt, hDAL, hDBL, hnoA, hnoB, hDAk, hDBk⟩
  have ⟨hcA, hcB⟩ := card_toFinset_inter_eq A B hdisj L hLnd hLalt
  have hpartA : #DA + #(L.toFinset ∩ A) + #(A \ (DA ∪ L.toFinset)) = #A := by
    have h1 : #(A ∩ (DA ∪ L.toFinset)) + #(A \ (DA ∪ L.toFinset)) = #A :=
      Finset.card_inter_add_card_sdiff _ _
    have h2 : A ∩ (DA ∪ L.toFinset) = DA ∪ (L.toFinset ∩ A) := by
      ext x; simp only [mem_inter, mem_union]; exact ⟨by tauto, fun h ↦ h.elim
        (fun hD ↦ ⟨hDAA hD, Or.inl hD⟩) fun ⟨hxL, hxA⟩ ↦ ⟨hxA, Or.inr hxL⟩⟩
    have h3 : Disjoint DA (L.toFinset ∩ A) := hDAL.mono_right inter_subset_left
    rw [h2, Finset.card_union_of_disjoint h3] at h1
    exact h1
  have hpartB : #DB + #(L.toFinset ∩ B) + #(B \ (DB ∪ L.toFinset)) = #B := by
    have h1 : #(B ∩ (DB ∪ L.toFinset)) + #(B \ (DB ∪ L.toFinset)) = #B :=
      Finset.card_inter_add_card_sdiff _ _
    have h2 : B ∩ (DB ∪ L.toFinset) = DB ∪ (L.toFinset ∩ B) := by
      ext x; simp only [mem_inter, mem_union]; exact ⟨by tauto, fun h ↦ h.elim
        (fun hD ↦ ⟨hDBB hD, Or.inl hD⟩) fun ⟨hxL, hxB⟩ ↦ ⟨hxB, Or.inr hxL⟩⟩
    have h3 : Disjoint DB (L.toFinset ∩ B) := hDBL.mono_right inter_subset_left
    rw [h2, Finset.card_union_of_disjoint h3] at h1
    exact h1
  have hlen_half : #A - 2 * k ≤ L.length / 2 := by
    rcases hdone with hDAeq | hDBeq
    · have hUB : #(B \ (DB ∪ L.toFinset)) < k := by
        by_contra hge; push Not at hge
        have hDA_ge : (#A : ℝ) * ε ≤ (#DA : ℝ) := by
          rw [mul_comm, hDAeq]; exact hkA
        have hUB_ge : (#B : ℝ) * ε ≤ (#(B \ (DB ∪ L.toFinset)) : ℝ) := by
          rw [← hcard, mul_comm]
          exact hkA.trans (by exact_mod_cast hge)
        have hed0 : G.edgeDensity DA (B \ (DB ∪ L.toFinset)) = 0 := by
          rw [edgeDensity_def]
          have : G.interedges DA (B \ (DB ∪ L.toFinset)) = ∅ := by
            ext ⟨x, y⟩; simp only [mem_interedges_iff, notMem_empty, iff_false]
            rintro ⟨hx, hy, hadj⟩; exact hnoA x hx y hy hadj
          simp [this]
        have hunif := hreg.1 hDAA sdiff_subset hDA_ge hUB_ge
        rw [hed0, Rat.cast_zero, zero_sub, abs_neg,
          abs_of_nonneg (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg A B))] at hunif
        linarith [hreg.2]
      omega
    · have hUA : #(A \ (DA ∪ L.toFinset)) < k := by
        by_contra hge; push Not at hge
        have hDB_ge : (#B : ℝ) * ε ≤ (#DB : ℝ) := by
          rw [← hcard, mul_comm, hDBeq]; exact hkA
        have hUA_ge : (#A : ℝ) * ε ≤ (#(A \ (DA ∪ L.toFinset)) : ℝ) := by
          rw [mul_comm]; exact hkA.trans (by exact_mod_cast hge)
        have hed0 : G.edgeDensity (A \ (DA ∪ L.toFinset)) DB = 0 := by
          rw [edgeDensity_def]
          have : G.interedges (A \ (DA ∪ L.toFinset)) DB = ∅ := by
            ext ⟨x, y⟩; simp only [mem_interedges_iff, notMem_empty, iff_false]
            rintro ⟨hx, hy, hadj⟩; exact hnoB y hy x hx hadj.symm
          simp [this]
        have hunif := hreg.1 sdiff_subset hDBB hUA_ge hDB_ge
        rw [hed0, Rat.cast_zero, zero_sub, abs_neg,
          abs_of_nonneg (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg A B))] at hunif
        linarith [hreg.2]
      omega
  let l := L.length / 2
  refine ⟨l, L.take (2 * l), hlen_half, by rw [List.length_take]; omega,
    hLnd.sublist (List.take_sublist _ _), hLch.prefix (List.take_prefix _ _), fun i hi ↦ ?_⟩
  have hiL : i < L.length := lt_of_lt_of_le (by
    simpa only [List.length_take, inf_eq_left.mpr (by omega : 2 * l ≤ L.length)] using hi)
    (by omega)
  simpa [List.getElem_take] using hLalt i hiL

end DFSBipartitePath

/-! ### Section 3: Non-Decaying Reservoir Path Connector -/

section ReservoirConnector

/-- Any two subsets of relative size at least `ε` inside an `(ε, d)`-regular pair (`ε < d`)
contain an edge between them. -/
theorem exists_adj_of_isRegularPair {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε d : ℝ} {A B A' B' : Finset V} (hreg : G.IsRegularPair' ε d A B) (hdε : ε < d)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hcA : ε * (#A : ℝ) ≤ (#A' : ℝ))
    (hcB : ε * (#B : ℝ) ≤ (#B' : ℝ)) :
    ∃ a ∈ A', ∃ b ∈ B', G.Adj a b := by
  by_contra hnone; push Not at hnone
  have hed0 : G.edgeDensity A' B' = 0 := by
    rw [edgeDensity_def]
    have : G.interedges A' B' = ∅ := by
      ext ⟨x, y⟩; simp only [mem_interedges_iff, notMem_empty, iff_false]
      rintro ⟨hx, hy, hadj⟩; exact hnone x hx y hy hadj
    simp [this]
  rw [mul_comm] at hcA hcB
  have hunif := hreg.1 hA' hB' hcA hcB
  rw [hed0, Rat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg A B))] at hunif
  linarith [hreg.2]

/-- **Reservoir path connector.** Along a sequence `W : Fin (t + 1) → Finset V` (`1 ≤ t`) of
pairwise disjoint equal-size clusters of cardinality `m'` whose consecutive pairs are
`(ε, d)`-regular (`ε < d`), any endpoint subsets `A₀ ⊆ W 0`, `B_t ⊆ W (Fin.last t)` of size at
least `ε * m'` can be joined by a simple path `q : G.Walk a b` whose `t - 1` internal vertices lie
one in each intermediate reservoir `S i ⊆ W ⟨i + 1, _⟩` of size at least `2 * ε * m'`, with no
decay in `t`. -/
theorem exists_path_via_reservoirs {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε d : ℝ} (hdε : ε < d) (m' : ℕ) :
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (W : Fin (t + 1) → Finset V),
      Pairwise (fun i j ↦ Disjoint (W i) (W j)) →
      (∀ i, #(W i) = m') →
      (∀ i : Fin t, G.IsRegularPair' ε d (W i.castSucc) (W i.succ)) →
      ∀ {A₀ B_t : Finset V}, A₀ ⊆ W 0 → B_t ⊆ W (Fin.last t) →
      ε * (m' : ℝ) ≤ (#A₀ : ℝ) → ε * (m' : ℝ) ≤ (#B_t : ℝ) →
      ∀ (S : Fin (t - 1) → Finset V),
      (∀ i : Fin (t - 1), S i ⊆ W ⟨i.1 + 1, by omega⟩) →
      (∀ i : Fin (t - 1), 2 * ε * (m' : ℝ) ≤ (#(S i) : ℝ)) →
      ∃ (a : V) (b : V) (q : G.Walk a b),
        a ∈ A₀ ∧ b ∈ B_t ∧ q.IsPath ∧ q.length = t ∧
        (∀ i : Fin (t - 1), ∃ v ∈ S i, v ∈ q.support ∧ ∀ w ∈ q.support, w ∈ S i → w = v) ∧
        ∀ x ∈ q.support, x = a ∨ x = b ∨ ∃ i : Fin (t - 1), x ∈ S i := by
  classical
  intro t
  induction t with
  | zero => intro h0; omega
  | succ t ih =>
    intro _ W hdisj hcard hreg A₀ B_t hA₀ hB_t hcA₀ hcB_t S hS_sub hS_card
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · obtain ⟨a, ha, b, hb, hadj⟩ := exists_adj_of_isRegularPair (hreg 0) hdε hA₀ hB_t
        (by simpa [hcard 0] using hcA₀) (by simpa [hcard 1] using hcB_t)
      have hne : a ≠ b := G.ne_of_adj hadj
      exact ⟨a, b, Walk.cons hadj .nil, ha, hb, Walk.IsPath.nil.cons (by simp [hne]), rfl,
        fun i ↦ Fin.elim0 i, fun x hx ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hx
          tauto⟩
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
      let i0 : Fin (t' + 2 - 1) := ⟨0, by omega⟩
      let A₁ : Finset V := (S i0).filter fun v ↦ ∃ a ∈ A₀, G.Adj a v
      let miss : Finset V := S i0 \ A₁
      have hmiss_sub : miss ⊆ W ⟨1, by omega⟩ := sdiff_subset.trans (hS_sub i0)
      have hmiss_lt : (#miss : ℝ) < ε * (m' : ℝ) := by
        by_contra hge; push Not at hge
        have hno : ∀ a ∈ A₀, ∀ b ∈ miss, ¬ G.Adj a b := fun a ha b hb hadj ↦
          (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, a, ha, hadj⟩)
        obtain ⟨a, ha, b, hb, hadj⟩ := exists_adj_of_isRegularPair (hreg 0) hdε hA₀ hmiss_sub
          (by simpa [hcard 0] using hcA₀) (by simpa [hcard 1] using hge)
        exact hno a ha b hb hadj
      have hA₁_card : ε * (m' : ℝ) ≤ (#A₁ : ℝ) := by
        have hsum : #miss + #A₁ = #(S i0) :=
          card_sdiff_add_card_eq_card (filter_subset _ _)
        have hsumR : (#miss : ℝ) + (#A₁ : ℝ) = (#(S i0) : ℝ) := by exact_mod_cast hsum
        linarith [hS_card i0]
      let W' : Fin (t' + 2) → Finset V := fun i ↦ W i.succ
      let S' : Fin t' → Finset V := fun i ↦ S ⟨i.1 + 1, by omega⟩
      have hW'_disj : Pairwise (fun i j ↦ Disjoint (W' i) (W' j)) :=
        fun i j hij ↦ hdisj (Fin.succ_injective _ |>.ne hij)
      have hW'_card : ∀ i, #(W' i) = m' := fun i ↦ hcard i.succ
      have hW'_reg : ∀ i : Fin (t' + 1), G.IsRegularPair' ε d (W' i.castSucc) (W' i.succ) :=
        fun i ↦ hreg i.succ
      have hA₁_sub : A₁ ⊆ W' 0 := (filter_subset _ _).trans (hS_sub i0)
      have hB_sub : B_t ⊆ W' (Fin.last (t' + 1)) := by simpa [W'] using hB_t
      have hS'_sub : ∀ i : Fin t', S' i ⊆ W' ⟨i.1 + 1, by omega⟩ := fun i ↦ by
        simpa [S', W'] using hS_sub ⟨i.1 + 1, by omega⟩
      have hS'_card : ∀ i : Fin t', 2 * ε * (m' : ℝ) ≤ (#(S' i) : ℝ) :=
        fun i ↦ hS_card ⟨i.1 + 1, by omega⟩
      obtain ⟨u, b, q', hu, hb, hq'_path, hq'_len, hq'_S, hq'_mem⟩ :=
        ih (Nat.succ_pos t') W' hW'_disj hW'_card hW'_reg hA₁_sub hB_sub hA₁_card hcB_t S'
          hS'_sub hS'_card
      obtain ⟨huS, a, haA₀, hadj⟩ := mem_filter.mp hu
      have ha_notMem : a ∉ q'.support := by
        intro haq
        have haW₀ : a ∈ W 0 := hA₀ haA₀
        rcases hq'_mem a haq with rfl | rfl | ⟨i, hi⟩
        · have hne : (0 : Fin (t' + 3)) ≠ 1 := Fin.ne_of_val_ne (by simp)
          exact Finset.disjoint_left.mp (hdisj hne) haW₀ (hA₁_sub hu)
        · have hne : (0 : Fin (t' + 3)) ≠ Fin.last (t' + 2) := Fin.ne_of_val_ne (by simp)
          exact Finset.disjoint_left.mp (hdisj hne) haW₀ (hB_t hb)
        · have hne : (0 : Fin (t' + 3)) ≠ ⟨i.1 + 2, by omega⟩ := Fin.ne_of_val_ne (by simp)
          exact Finset.disjoint_left.mp (hdisj hne) haW₀ (hS_sub ⟨i.1 + 1, by omega⟩ hi)
      refine ⟨a, b, Walk.cons hadj q', haA₀, hb, hq'_path.cons ha_notMem,
        by simp [hq'_len], fun i ↦ ?_, fun x hx ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · have hieq : i = i0 := Fin.ext hi0
          refine hieq ▸ ⟨u, huS, by simp [Walk.support_cons], fun w hw hwS ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hwq'
          · exact False.elim (Finset.disjoint_left.mp (hdisj (Fin.ne_of_val_ne (by simp)))
              (hA₀ haA₀) (hS_sub i0 hwS))
          · rcases hq'_mem w hwq' with rfl | rfl | ⟨j, hj⟩
            · rfl
            · exact False.elim (Finset.disjoint_left.mp
                (hdisj (Fin.ne_of_val_ne (by simp))) (hS_sub i0 hwS) (hB_t hb))
            · exact False.elim (Finset.disjoint_left.mp
                (hdisj (Fin.ne_of_val_ne (by simp))) (hS_sub i0 hwS)
                (hS_sub ⟨j.1 + 1, by omega⟩ hj))
        · obtain ⟨v, hv, hvq, hv_uniq⟩ := hq'_S ⟨i.1 - 1, by omega⟩
          have hieq : S ⟨(i.1 - 1) + 1, by omega⟩ = S i := by
            congr 1; ext; dsimp; omega
          refine ⟨v, hieq ▸ hv, by simp [Walk.support_cons, hvq], fun w hw hwS ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hwq'
          · exact False.elim (Finset.disjoint_left.mp
              (hdisj (Fin.ne_of_val_ne (by simp))) (hA₀ haA₀) (hS_sub i hwS))
          · exact hv_uniq w hwq' (by simpa [S', hieq] using hwS)
      · rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · exact Or.inl rfl
        · rcases hq'_mem x hxq with rfl | rfl | ⟨i, hi⟩
          · exact Or.inr (Or.inr ⟨i0, huS⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨⟨i.1 + 1, by omega⟩, hi⟩)

end ReservoirConnector

/-! ### Section 4: Concrete Finite Witnesses on `Fin 6` -/

section Witnesses

private def k33Fin6 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3) ≠ (v.val < 3)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelK33Fin6Adj : DecidableRel k33Fin6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ < 3) ≠ (_ < 3)))

private def pathFin6 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val ∧ v.val < 4) ∨ (v.val < 2 ∧ 2 ≤ u.val ∧ u.val < 4) ∨
    (2 ≤ u.val ∧ u.val < 4 ∧ 4 ≤ v.val) ∨ (2 ≤ v.val ∧ v.val < 4 ∧ 4 ≤ u.val)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private instance instDecidableRelPathFin6Adj : DecidableRel pathFin6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable
    ((_ < 2 ∧ 2 ≤ _ ∧ _ < 4) ∨ (_ < 2 ∧ 2 ≤ _ ∧ _ < 4) ∨
     (2 ≤ _ ∧ _ < 4 ∧ 4 ≤ _) ∨ (2 ≤ _ ∧ _ < 4 ∧ 4 ≤ _)))

private lemma k33Fin6_isRegularPair :
    k33Fin6.IsRegularPair' (1 / 3) 1 ({0, 1, 2} : Finset (Fin 6)) {3, 4, 5} := by
  have hinter0 : k33Fin6.interedges ({0, 1, 2} : Finset (Fin 6)) {3, 4, 5} =
      ({0, 1, 2} : Finset (Fin 6)) ×ˢ ({3, 4, 5} : Finset (Fin 6)) := by decide
  have hed : k33Fin6.edgeDensity ({0, 1, 2} : Finset (Fin 6)) {3, 4, 5} = 1 := by
    rw [edgeDensity_def, hinter0]; norm_num
  refine ⟨fun A' hA' B' hB' hAc hBc ↦ ?_, by simp [hed]⟩
  have hA'_ne : A'.Nonempty := card_pos.mp <| (Nat.cast_pos (α := ℝ)).mp <| by
    have h3 : (#({0, 1, 2} : Finset (Fin 6)) : ℝ) = 3 := by norm_num
    rw [h3] at hAc; linarith
  have hB'_ne : B'.Nonempty := card_pos.mp <| (Nat.cast_pos (α := ℝ)).mp <| by
    have h3 : (#({3, 4, 5} : Finset (Fin 6)) : ℝ) = 3 := by norm_num
    rw [h3] at hBc; linarith
  have hinter : k33Fin6.interedges A' B' = A' ×ˢ B' := by
    ext ⟨x, y⟩
    simp only [mem_interedges_iff, mem_product]
    refine ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, ?_⟩⟩
    have hx' := hA' hx; have hy' := hB' hy
    fin_cases x <;> fin_cases y <;> simp_all [k33Fin6]
  have hed' : k33Fin6.edgeDensity A' B' = 1 := by
    rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hA'_ne.card_pos.ne')
      (Nat.cast_ne_zero.2 hB'_ne.card_pos.ne')
  simp [hed, hed']

/-- **Positive witness on `Fin 6`**: inside the complete bipartite graph `K_{3,3}` on `{0, 1, 2}`
and `{3, 4, 5}`, `SimpleGraph.exists_bipartite_path_of_isRegularPair` (`ε = 1/3`, `d = 1`, `k = 1`)
produces an alternating path of length `≥ 2` (`2 * l ≥ 2`). -/
theorem witness_bipartite_path_fin6 :
    ∃ (G : SimpleGraph (Fin 6)),
      (∀ u v : Fin 6, G.Adj u v ↔ (u.val < 3) ≠ (v.val < 3)) ∧
      ∃ (l : ℕ) (L : List (Fin 6)), 1 ≤ l ∧ L.length = 2 * l ∧ L.Nodup ∧
        L.IsChain G.Adj ∧
        ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ if i % 2 = 0 then ({0, 1, 2} : Finset (Fin 6))
          else {3, 4, 5} :=
  ⟨k33Fin6, fun _ _ ↦ Iff.rfl,
    exists_bipartite_path_of_isRegularPair (by decide) (by decide) k33Fin6_isRegularPair
      (by norm_num) (k := 1) (by norm_num) (by decide)⟩

/-- **Positive reservoir-connection witness on `Fin 6`**: along the three balanced pairs
`{0, 1}, {2, 3}, {4, 5}` in the complete `3`-part path graph on `Fin 6`,
`SimpleGraph.exists_path_via_reservoirs` (`ε = 1/4`, `d = 1`, `t = 2`) connects `{0}` to `{5}`
through a length-`2` simple path whose middle vertex lies in `{2, 3}`. -/
theorem witness_reservoir_path_fin6 :
    ∃ (G : SimpleGraph (Fin 6)),
      (∀ u v : Fin 6, G.Adj u v ↔
        (u.val < 2 ∧ 2 ≤ v.val ∧ v.val < 4) ∨ (v.val < 2 ∧ 2 ≤ u.val ∧ u.val < 4) ∨
        (2 ≤ u.val ∧ u.val < 4 ∧ 4 ≤ v.val) ∨ (2 ≤ v.val ∧ v.val < 4 ∧ 4 ≤ u.val)) ∧
      ∃ (a b : Fin 6) (q : G.Walk a b),
        a ∈ ({0} : Finset (Fin 6)) ∧ b ∈ ({5} : Finset (Fin 6)) ∧ q.IsPath ∧ q.length = 2 ∧
        ∃ v ∈ ({2, 3} : Finset (Fin 6)), v ∈ q.support := by
  refine ⟨pathFin6, fun _ _ ↦ Iff.rfl, ?_⟩
  let W : Fin 3 → Finset (Fin 6) := ![{0, 1}, {2, 3}, {4, 5}]
  have hreg : ∀ i : Fin 2, pathFin6.IsRegularPair' (1 / 4) 1 (W i.castSucc) (W i.succ) := by
    intro i
    have hcomp : ∀ (s t : Finset (Fin 6)), (∀ x ∈ s, ∀ y ∈ t, pathFin6.Adj x y) →
        s.Nonempty → t.Nonempty → pathFin6.IsRegularPair' (1 / 4) 1 s t := by
      intro s t hadj hs ht
      have hfull : pathFin6.interedges s t = s ×ˢ t := by
        ext ⟨x, y⟩; simp only [mem_interedges_iff, mem_product]
        exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, hadj x hx y hy⟩⟩
      have hed : pathFin6.edgeDensity s t = 1 := by
        rw [edgeDensity_def, hfull, card_product, Nat.cast_mul, div_self]
        exact mul_ne_zero (Nat.cast_ne_zero.2 hs.card_pos.ne')
          (Nat.cast_ne_zero.2 ht.card_pos.ne')
      refine ⟨fun A' hA' B' hB' hAc hBc ↦ ?_, by simp [hed]⟩
      have hA'_ne : A'.Nonempty := card_pos.mp <| (Nat.cast_pos (α := ℝ)).mp <| by
        have hs_pos : (0 : ℝ) < (#s : ℝ) * (1 / 4) := by
          have : 0 < #s := hs.card_pos; positivity
        linarith
      have hB'_ne : B'.Nonempty := card_pos.mp <| (Nat.cast_pos (α := ℝ)).mp <| by
        have ht_pos : (0 : ℝ) < (#t : ℝ) * (1 / 4) := by
          have : 0 < #t := ht.card_pos; positivity
        linarith
      have hinter : pathFin6.interedges A' B' = A' ×ˢ B' := by
        ext ⟨x, y⟩; simp only [mem_interedges_iff, mem_product]
        exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, hadj x (hA' hx) y (hB' hy)⟩⟩
      have hed' : pathFin6.edgeDensity A' B' = 1 := by
        rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
        exact mul_ne_zero (Nat.cast_ne_zero.2 hA'_ne.card_pos.ne')
          (Nat.cast_ne_zero.2 hB'_ne.card_pos.ne')
      simp [hed, hed']
    fin_cases i
    · exact hcomp _ _ (by decide) (by decide) (by decide)
    · exact hcomp _ _ (by decide) (by decide) (by decide)
  obtain ⟨a, b, q, ha, hb, hqp, hql, hqs, -⟩ := exists_path_via_reservoirs (G := pathFin6)
    (by norm_num : (1 / 4 : ℝ) < 1) 2 2 (by decide) W
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [W])
    (fun i ↦ by fin_cases i <;> decide) hreg (A₀ := {0}) (B_t := {5})
    (by decide) (by decide) (by norm_num) (by norm_num) (fun _ ↦ {2, 3})
    (fun i ↦ by fin_cases i; decide) (fun _ ↦ by norm_num)
  obtain ⟨v, hv, hvq, -⟩ := hqs 0
  exact ⟨a, b, q, ha, hb, hqp, hql, v, hv, hvq⟩

end Witnesses

end SimpleGraph
