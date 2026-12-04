module

public import PaperLib.Combinatorics.Digraph.SymmetricConnectivity

import PaperLib.Combinatorics.SimpleGraph.HamiltonConnected
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Jackson's Linking Lemma for Symmetric Digraph Covers

This module proves Jackson's linking lemma (Jackson 1987, Lemma 5): if a loopless finite digraph
`D` is partitioned into `m ≥ 2` nonempty pieces `P_0, ..., P_{m-1}` carrying loopless symmetric
subdigraphs `H_i ≤ D[P_i]` ordered by nonincreasing $2$-cycle independence number
`α₂(H_i) = (H_i).alphaTwo`, with pieces of index `≥ t` being singletons, every piece `H_i`
either complete symmetric or `((2m - 3) * α₂(H_i) + 1)`-vertex-strongly connected, and `D`
having vertex strong connectivity strictly exceeding the rearrangement bound
`2 * ∑_{i < t} (max(m - 2 - i, 0) * α₂(H_i) + 1) + (m - t)` (with truncated natural-number
subtraction `m - 2 - i`), then `D` contains a directed Hamiltonian cycle.

The proof constructs internally disjoint linking paths `R_0, ..., R_{m-1}` between pieces
inductively, shortcutting each path inside previously visited pieces via the `2 * indepNum`
path-length bound in induced subgraphs, bounding the forbidden vertex set via the antitone
rearrangement inequality, expanding each piece `H_{π(j)} - U_j` into a spanning directed path
using Chvátal–Erdős Hamilton-connectedness, and concatenating the resulting segments into a
directed Hamiltonian cycle. All proofs use only standard Lean axioms.

## Main declarations

- `Digraph.hasDirectedHamiltonCycle_of_symmetric_cover`: Jackson's symmetric-cover linking lemma.
- `Digraph.hasDirectedHamiltonCycle_of_symmetric_cover_fin6_witness`: non-degenerate witness on
  `Fin 6` with two $3$-vertex complete symmetric pieces.
-/

public section

namespace Digraph

/-! ### Path, Subpath, and Cycle Assembly Helpers -/

section PathHelpers

variable {V : Type*} {D : Digraph V}

private lemma pathInterior_sublist (P : List V) : List.Sublist (pathInterior P) P := by
  rw [pathInterior_def]
  exact (List.dropLast_sublist P.tail).trans (List.tail_sublist P)

private lemma eq_of_mem_of_card_eq_one {S : Finset V} (h1 : S.card = 1) {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  rcases Finset.card_eq_one.mp h1 with ⟨v₀, rfl⟩
  simp only [Finset.mem_singleton] at ha hb
  exact ha.trans hb.symm

private lemma nonempty_if_card_one_erase [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    (if S.card = 1 then ({v} : Finset V) else S.erase v).Nonempty := by
  split_ifs with h1
  · exact Finset.singleton_nonempty v
  · rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hc : (S.erase v).card = 0 := by simp [hemp]
    rw [Finset.card_erase_of_mem hv] at hc
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega

private lemma card_filter_fin_Ioo (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ a < r.val ∧ r.val < b).card = b - a - 1 := by
  rw [← Nat.card_Ioo]
  exact Finset.card_bij (fun r _ ↦ r.val)
    (fun _ hr ↦ Finset.mem_Ioo.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ let ⟨h1, h2⟩ := Finset.mem_Ioo.mp hk
      ⟨⟨k, lt_of_lt_of_le h2 hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩

private lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R a b → S (f a) (f b)) {l : List α}
    (hl : l.IsChain R) : (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      rw [List.isChain_cons_cons] at hl; simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨hf a b hl.1, ih hl.2⟩

private lemma isDirectedPathFromTo_take_get {P : List V} {a b : V}
    (hP : D.IsDirectedPathFromTo P a b) (i : Fin P.length) :
    D.IsDirectedPathFromTo (P.take (i.val + 1)) a P[i] := by
  refine ⟨hP.isDirectedPath.take (Nat.succ_pos _), ?_, ?_⟩
  · cases P with
    | nil => exact absurd rfl hP.isDirectedPath.ne_nil
    | cons x xs =>
      have hhead := hP.head?_eq; simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]
  · have hlen : (P.take (i.val + 1)).length = i.val + 1 := by
      rw [List.length_take]; exact Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)
    have hne : P.take (i.val + 1) ≠ [] := fun h ↦ by simp [h] at hlen
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; congr 1; simp [hlen]

private lemma isDirectedPathFromTo_drop_get {P : List V} {a b : V}
    (hP : D.IsDirectedPathFromTo P a b) (i : Fin P.length) :
    D.IsDirectedPathFromTo (P.drop i.val) P[i] b := by
  refine ⟨hP.isDirectedPath.drop i.isLt, by rw [List.head?_drop]; simp [i.isLt], ?_⟩
  have hne : P.drop i.val ≠ [] := by rw [ne_eq, List.drop_eq_nil_iff]; omega
  have hgl := hP.getLast?_eq
  rw [List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil, Option.some.injEq] at hgl
  rw [List.getLast?_eq_some_getLast hne, ← hgl]; congr 1; exact List.getLast_drop hne

private lemma exists_adj_across_of_path {P : List V} {a b : V}
    (hP : D.IsDirectedPathFromTo P a b) (S : Set V) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ y ∈ S, ∃ x ∉ S, D.Adj y x := by
  have hchain := hP.isDirectedPath.isChain
  have hhead := hP.head?_eq
  have hlast := hP.getLast?_eq
  clear hP
  induction P generalizing a with
  | nil => simp at hhead
  | cons u us ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases us with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact absurd ha hb
    | cons v vs =>
      rw [List.isChain_cons_cons] at hchain
      by_cases hv : v ∈ S
      · exact ih hv hchain.2 rfl (by simpa using hlast)
      · exact ⟨u, ha, v, hv, hchain.1⟩

private lemma exists_shortest_path_between {A B X : Finset V}
    (hex : ∃ Q a b, a ∈ A ∧ b ∈ B ∧ D.IsDirectedPathFromTo Q a b ∧ ∀ w ∈ Q, w ∉ X) :
    ∃ Q a b, a ∈ A ∧ b ∈ B ∧ D.IsDirectedPathFromTo Q a b ∧
      (∀ w ∈ Q, w ∉ X) ∧ ∀ w ∈ pathInterior Q, w ∉ A ∧ w ∉ B := by
  classical
  have hexL : ∃ L : ℕ, ∃ Q a b, a ∈ A ∧ b ∈ B ∧ D.IsDirectedPathFromTo Q a b ∧
      (∀ w ∈ Q, w ∉ X) ∧ Q.length = L :=
    let ⟨Q, a, b, ha, hb, hQ, hQX⟩ := hex; ⟨Q.length, Q, a, b, ha, hb, hQ, hQX, rfl⟩
  rcases Nat.find_spec hexL with ⟨Q, a, b, ha, hb, hQ, hQX, hQlen⟩
  refine ⟨Q, a, b, ha, hb, hQ, hQX, fun w hw ↦ ?_⟩
  have hwa : w ≠ a := fun h ↦ hQ.isDirectedPath.head_notMem_pathInterior hQ.head?_eq (h ▸ hw)
  have hwb : w ≠ b := fun h ↦ hQ.isDirectedPath.getLast_notMem_pathInterior hQ.getLast?_eq (h ▸ hw)
  rcases List.getElem_of_mem (pathInterior_subset Q hw) with ⟨idx, hidx, rfl⟩
  have hidx_pos : 0 < idx := by
    by_contra h0
    have hz : idx = 0 := by omega
    subst hz; have hhead := hQ.head?_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hidx, Option.some.injEq] at hhead
    exact hwa hhead
  have hidx_lt : idx + 1 < Q.length := by
    by_contra hge
    have heq : idx = Q.length - 1 := by omega
    have hlast := hQ.getLast?_eq
    rw [List.getLast?_eq_some_getLast hQ.isDirectedPath.ne_nil, Option.some.injEq,
      List.getLast_eq_getElem] at hlast
    exact hwb (by simpa [heq] using hlast)
  exact ⟨fun hwA ↦ Nat.find_min hexL (by rw [List.length_drop, ← hQlen]; omega)
      ⟨Q.drop idx, Q[idx], b, hwA, hb, isDirectedPathFromTo_drop_get hQ ⟨idx, hidx⟩,
        fun z hz ↦ hQX z (List.mem_of_mem_drop hz), rfl⟩,
    fun hwB ↦ Nat.find_min hexL (by rw [List.length_take, ← hQlen]; omega)
      ⟨Q.take (idx + 1), a, Q[idx], ha, hwB, isDirectedPathFromTo_take_get hQ ⟨idx, hidx⟩,
        fun z hz ↦ hQX z (List.mem_of_mem_take hz), rfl⟩⟩

private lemma isChain_append_of_adj {L₁ L₂ : List V} (h₁ : L₁.IsChain D.Adj)
    (h₂ : L₂.IsChain D.Adj)
    (hadj : ∀ (h₁ne : L₁ ≠ []) (h₂ne : L₂ ≠ []), D.Adj (L₁.getLast h₁ne) (L₂.head h₂ne)) :
    (L₁ ++ L₂).IsChain D.Adj := by
  rw [List.isChain_append]; refine ⟨h₁, h₂, fun x hx y hy ↦ ?_⟩
  have h₁ne : L₁ ≠ [] := fun h ↦ by simp [h] at hx
  have h₂ne : L₂ ≠ [] := fun h ↦ by simp [h] at hy
  simp only [List.getLast?_eq_some_getLast h₁ne, Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_eq_some_head h₂ne, Option.mem_def, Option.some.injEq] at hy
  subst hx; subst hy; exact hadj h₁ne h₂ne

private lemma segment_isChain_and_adj {Q R : List V} {x y z : V}
    (hQ : D.IsDirectedPathFromTo Q x y) (hR : D.IsDirectedPathFromTo R y z) (hyz : y ≠ z) :
    (Q ++ pathInterior R) ≠ [] ∧ (Q ++ pathInterior R).IsChain D.Adj ∧
      (Q ++ pathInterior R).head? = some x ∧
      ∀ hne : (Q ++ pathInterior R) ≠ [], D.Adj ((Q ++ pathInterior R).getLast hne) z := by
  have hQne : Q ≠ [] := hQ.isDirectedPath.ne_nil
  have hQlast : Q.getLast hQne = y := by
    have h := hQ.getLast?_eq; rwa [List.getLast?_eq_some_getLast hQne, Option.some.injEq] at h
  have hR_decomp : R = y :: (pathInterior R ++ [z]) := by
    cases R with
    | nil => exact absurd rfl hR.isDirectedPath.ne_nil
    | cons a as =>
      have ha : a = y := by simpa using hR.head?_eq
      subst ha
      cases as with
      | nil => exact absurd (by simpa using hR.getLast?_eq) hyz
      | cons b bs =>
        have hne_bbs : b :: bs ≠ [] := List.cons_ne_nil _ _
        have hgl : (b :: bs).getLast hne_bbs = z := by
          have h := hR.getLast?_eq
          rwa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne_bbs,
            Option.some.injEq] at h
        rw [pathInterior_def, List.tail_cons, ← hgl]
        congr 1; exact (List.dropLast_append_getLast hne_bbs).symm
  have hRchain : (y :: (pathInterior R ++ [z])).IsChain D.Adj :=
    hR_decomp ▸ hR.isDirectedPath.isChain
  cases hI : pathInterior R with
  | nil =>
    rw [hI] at hRchain; simp only [List.nil_append, List.isChain_cons_cons] at hRchain
    exact ⟨by simpa using hQne, by simpa using hQ.isDirectedPath.isChain,
      by simpa using hQ.head?_eq, fun _ ↦ by simpa [hQlast] using hRchain.1⟩
  | cons u us =>
    rw [hI] at hRchain; simp only [List.cons_append, List.isChain_cons_cons] at hRchain
    have hI_chain_z : ((u :: us) ++ [z]).IsChain D.Adj := by simpa using hRchain.2
    rw [List.isChain_append] at hI_chain_z; have hI_ne : u :: us ≠ [] := List.cons_ne_nil _ _
    refine ⟨List.append_ne_nil_of_left_ne_nil hQne _,
      isChain_append_of_adj hQ.isDirectedPath.isChain hI_chain_z.1
        (fun _ _ ↦ by simp [hQlast, hRchain.1]),
      by simp [List.head?_append, hQ.head?_eq], fun _ ↦ ?_⟩
    rw [List.getLast_append_of_ne_nil _ hI_ne]
    exact hI_chain_z.2.2 ((u :: us).getLast hI_ne) (List.getLast?_eq_some_getLast hI_ne) z (by simp)

private lemma isDirectedCycle_flatMap_segments {m : ℕ} (hm : 0 < m)
    (seg : Fin m → List V) (x : Fin m → V)
    (hseg_ne : ∀ j : Fin m, seg j ≠ []) (hseg_chain : ∀ j : Fin m, (seg j).IsChain D.Adj)
    (hseg_head : ∀ j : Fin m, (seg j).head? = some (x j))
    (hseg_adj : ∀ j : Fin m,
      D.Adj ((seg j).getLast (hseg_ne j)) (x ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩))
    (hseg_nodup : ∀ j : Fin m, (seg j).Nodup)
    (hseg_disj : Pairwise fun j₁ j₂ : Fin m ↦ List.Disjoint (seg j₁) (seg j₂)) :
    D.IsDirectedCycle ((List.finRange m).flatMap seg) := by
  have hprefix : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkm : k ≤ m) →
      let Ck := ((List.finRange m).take k).flatMap seg
      Ck ≠ [] ∧ Ck.IsChain D.Adj ∧ Ck.head? = some (x ⟨0, hm⟩) ∧
        Ck.getLast? = some ((seg ⟨k - 1, by omega⟩).getLast (hseg_ne ⟨k - 1, by omega⟩)) := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ n ih =>
      have htake_succ : (List.finRange m).take (n + 1) =
          (List.finRange m).take n ++ [⟨n, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      by_cases hn : n = 0
      · subst hn; simp only [htake_succ, List.take_zero, List.nil_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        exact ⟨hseg_ne ⟨0, hm⟩, hseg_chain ⟨0, hm⟩, hseg_head ⟨0, hm⟩,
          List.getLast?_eq_some_getLast (hseg_ne ⟨0, hm⟩)⟩
      · rcases ih (by omega) (by omega) with ⟨hne_n, hch_n, hhd_n, hgl_n⟩
        simp only [htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        refine ⟨List.append_ne_nil_of_left_ne_nil hne_n _, ?_,
          by simp [List.head?_append, hhd_n], ?_⟩
        · apply isChain_append_of_adj hch_n (hseg_chain ⟨n, by omega⟩); intro h1 h2
          rw [List.getLast?_eq_some_getLast h1, Option.some.injEq] at hgl_n
          have hh := hseg_head ⟨n, by omega⟩
          rw [List.head?_eq_some_head h2, Option.some.injEq] at hh; rw [hgl_n, hh]
          have hmod : (n - 1 + 1) % m = n := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact Nat.mod_eq_of_lt (by omega)
          convert hseg_adj ⟨n - 1, by omega⟩ using 2; exact Fin.ext hmod.symm
        · rw [List.getLast?_append_of_ne_nil _ (hseg_ne ⟨n, by omega⟩)]
          exact List.getLast?_eq_some_getLast (hseg_ne ⟨n, by omega⟩)
  have hm_take : (List.finRange m).take m = List.finRange m := by rw [List.take_of_length_le]; simp
  rcases hprefix m hm le_rfl with ⟨hne, hch, hhd, hgl⟩; rw [hm_take] at hne hch hhd hgl
  rw [isDirectedCycle_iff]
  refine ⟨hne, List.nodup_flatMap.mpr ⟨fun j _ ↦ hseg_nodup j,
    (List.nodup_finRange m).imp_of_mem fun _ _ hne' ↦ hseg_disj hne'⟩, hch, ?_⟩
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hgl
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hhd; rw [hgl, hhd]
  have hmod : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
  convert hseg_adj ⟨m - 1, by omega⟩ using 2; exact Fin.ext hmod.symm

end PathHelpers

/-! ### Piece Shortcutting Helpers -/

section Shortcutting

variable {V : Type*} {D : Digraph V}

private lemma walk_support_isChain {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) : p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | @cons _ _ _ hab q ih =>
    cases q with
    | nil => simp [hab]
    | cons _ _ => simpa [SimpleGraph.Walk.support_cons, List.isChain_cons_cons] using ⟨hab, ih⟩

private lemma walk_support_getLast? {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) : p.support.getLast? = some v := by
  induction p with
  | nil => simp
  | @cons _ _ _ _ q ih =>
    cases hq : q.support with
    | nil => exact absurd hq (SimpleGraph.Walk.support_ne_nil q)
    | cons _ _ => rw [SimpleGraph.Walk.support_cons, hq,
      List.getLast?_cons_cons]; simpa [hq] using ih

private lemma isDirectedPathFromTo_walk_support
    {Pj : Finset V} {Hj : Digraph Pj}
    (hloop : Hj.IsLoopless) (hsymm : Hj.IsSymmetric) (hle : Hj ≤ D.induce (Pj : Set V))
    {X : Finset V} {u v : {x : Pj | x.1 ∉ X}}
    (p : (Hj.toSimpleGraphStrict.induce {x : Pj | x.1 ∉ X}).Walk u v) (hp : p.IsPath) :
    let M : List V := p.support.map fun x ↦ x.1.1
    D.IsDirectedPathFromTo M u.1.1 v.1.1 ∧
      (∀ w ∈ M, w ∈ Pj ∧ w ∉ X) ∧ M.length = p.support.length := by
  intro M
  have hadj : ∀ a b : {x : Pj | x.1 ∉ X},
      (Hj.toSimpleGraphStrict.induce {x : Pj | x.1 ∉ X}).Adj a b → D.Adj a.1.1 b.1.1 :=
    fun a b hab ↦ induce_adj.mp (hle (eq_toDigraph_toSimpleGraphStrict hloop hsymm ▸
      (hab : Hj.toSimpleGraphStrict.toDigraph.Adj a.1 b.1)))
  have hhd : p.support.head? = some u := by cases p <;> simp
  refine ⟨⟨⟨by simp [M, SimpleGraph.Walk.support_ne_nil],
    hp.support_nodup.map (Subtype.val_injective.comp Subtype.val_injective),
    isChain_map _ hadj (walk_support_isChain p)⟩,
    by simp [M, List.head?_map, hhd], by simp [M, List.getLast?_map, walk_support_getLast?]⟩,
    fun w hw ↦ let ⟨x, _, hx⟩ := List.mem_map.mp hw; hx ▸ ⟨x.1.2, x.2⟩, by simp [M]⟩

private lemma shortcut_in_piece [DecidableEq V]
    {R : List V} {a b : V} (hR : D.IsDirectedPathFromTo R a b)
    {X : Finset V} (hRX : ∀ w ∈ R, w ∉ X)
    {Pj : Finset V} {Hj : Digraph Pj}
    (hloop : Hj.IsLoopless) (hsymm : Hj.IsSymmetric) (hle : Hj ≤ D.induce (Pj : Set V))
    (hconn : (Hj.toSimpleGraphStrict.induce {x : Pj | x.1 ∉ X}).Preconnected) :
    ∃ R' : List V, D.IsDirectedPathFromTo R' a b ∧ (∀ w ∈ R', w ∉ X) ∧
      (∀ w ∈ R', w ∉ Pj → w ∈ R) ∧ (R'.filter (· ∈ Pj)).length ≤ 2 * Hj.alphaTwo := by
  by_cases hhit : ∃ w ∈ R, w ∈ Pj
  · let I : Finset (Fin R.length) := Finset.univ.filter fun i ↦ R[i] ∈ Pj
    have hI : I.Nonempty := by
      rcases hhit with ⟨_, hwR, hwP⟩; rcases List.getElem_of_mem hwR with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwP⟩⟩
    let i₁ : Fin R.length := I.min' hI; let i₂ : Fin R.length := I.max' hI
    have hi₁_le_i₂ : i₁ ≤ i₂ := Finset.min'_le I i₂ (Finset.max'_mem I hI)
    let u' : {x : Pj | x.1 ∉ X} :=
      ⟨⟨R[i₁], (Finset.mem_filter.mp (Finset.min'_mem I hI)).2⟩, hRX _ (List.getElem_mem _)⟩
    let v' : {x : Pj | x.1 ∉ X} :=
      ⟨⟨R[i₂], (Finset.mem_filter.mp (Finset.max'_mem I hI)).2⟩, hRX _ (List.getElem_mem _)⟩
    rcases SimpleGraph.exists_path_support_length_le_two_mul_indepNum (hconn u' v') with
      ⟨p, hp, hplen⟩
    have hindep_le : (Hj.toSimpleGraphStrict.induce {x : Pj | x.1 ∉ X}).indepNum ≤ Hj.alphaTwo :=
      by rw [← alphaTwo_induce]; exact alphaTwo_induce_le Hj _
    set M : List V := p.support.map fun x ↦ x.1.1
    rcases isDirectedPathFromTo_walk_support hloop hsymm hle p hp with ⟨hM, hMPX, hMlen⟩
    have hM' : D.IsDirectedPathFromTo M R[i₁] R[i₂] := hM
    let L : List V := R.take (i₁.val + 1); let T : List V := R.drop i₂.val
    have hL : D.IsDirectedPathFromTo L a R[i₁] := isDirectedPathFromTo_take_get hR i₁
    have hT : D.IsDirectedPathFromTo T R[i₂] b := isDirectedPathFromTo_drop_get hR i₂
    have hlenL : L.length = i₁.val + 1 := by
      rw [List.length_take]; exact Nat.min_eq_left (Nat.succ_le_of_lt i₁.isLt)
    have hL_drop_notP : ∀ w ∈ L.dropLast, w ∉ Pj := fun w hw hmemP ↦ by
      rcases List.getElem_of_mem hw with ⟨idx, hidx, rfl⟩
      have hidx_lt : idx < i₁.val := by rw [List.length_dropLast, hlenL] at hidx; omega
      rw [List.getElem_dropLast, List.getElem_take] at hmemP
      exact absurd (Finset.min'_le I ⟨idx, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemP⟩)) (not_le_of_gt hidx_lt)
    have hT_tail_notP : ∀ w ∈ T.tail, w ∉ Pj := fun w hw hmemP ↦ by
      rcases List.getElem_of_mem hw with ⟨idx, hidx, rfl⟩
      have hidx_lt : i₂.val + 1 + idx < R.length := by
        rw [List.length_tail, List.length_drop] at hidx; omega
      have hget : T.tail[idx] = R[i₂.val + 1 + idx]'hidx_lt := by
        rw [List.getElem_tail, List.getElem_drop]; congr 1; omega
      rw [hget] at hmemP
      exact absurd (Finset.le_max' I ⟨i₂.val + 1 + idx, hidx_lt⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemP⟩))
        (not_le_of_gt (show i₂.val < i₂.val + 1 + idx by omega))
    have hL_eq : L = L.dropLast ++ [R[i₁]] := by
      have hneL : L ≠ [] := hL.isDirectedPath.ne_nil
      have hglL := hL.getLast?_eq
      rw [List.getLast?_eq_some_getLast hneL, Option.some.injEq] at hglL
      rw [← hglL]; exact (List.dropLast_append_getLast hneL).symm
    have hM_eq : M = R[i₁] :: M.tail := by
      have hhd := hM'.head?_eq
      cases hMc : M with
      | nil => exact absurd hMc hM'.isDirectedPath.ne_nil
      | cons m0 ms => rw [hMc, List.head?_cons, Option.some.injEq] at hhd; simp [hhd]
    have hdisj_LM : List.Disjoint L M.tail := fun w hwL hwM ↦ by
      rw [hL_eq] at hwL
      rcases List.mem_append.mp hwL with hwDrop | hwLast
      · exact hL_drop_notP w hwDrop (hMPX w (List.mem_of_mem_tail hwM)).1
      · rw [List.mem_singleton.mp hwLast] at hwM
        have hnd : M.Nodup := hM'.isDirectedPath.nodup
        rw [hM_eq, List.nodup_cons] at hnd; exact hnd.1 hwM
    have hLM : D.IsDirectedPathFromTo (L ++ M.tail) a R[i₂] := hL.append_tail hM' hdisj_LM
    have hLM_eq : L ++ M.tail = L.dropLast ++ M := by
      conv_lhs => rw [hL_eq]
      rw [List.append_assoc, List.singleton_append, ← hM_eq]
    have hdisj_LMT : List.Disjoint (L ++ M.tail) T.tail := by
      rw [hLM_eq]; intro w hwLM hwT
      rcases List.mem_append.mp hwLM with hwDrop | hwM
      · rcases List.getElem_of_mem hwDrop with ⟨j₁, hj₁, rfl⟩
        rcases List.getElem_of_mem hwT with ⟨j₂, hj₂, hEq⟩
        have hj₁_lt : j₁ < i₁.val := by rw [List.length_dropLast, hlenL] at hj₁; omega
        have hj₂_lt : i₂.val + 1 + j₂ < R.length := by
          rw [List.length_tail, List.length_drop] at hj₂; omega
        have h1 : L.dropLast[j₁] = R[j₁]'(by omega) := by
          rw [List.getElem_dropLast, List.getElem_take]
        have h2 : T.tail[j₂] = R[i₂.val + 1 + j₂]'hj₂_lt := by
          rw [List.getElem_tail, List.getElem_drop]; congr 1; omega
        rw [h1, h2] at hEq
        have hEq_idx : j₁ = i₂.val + 1 + j₂ :=
          (List.Nodup.getElem_inj_iff hR.isDirectedPath.nodup).mp hEq.symm
        have : i₁.val ≤ i₂.val := hi₁_le_i₂; omega
      · exact hT_tail_notP w hwT (hMPX w hwM).1
    let R' : List V := (L ++ M.tail) ++ T.tail
    have hR'_eq : R' = L.dropLast ++ M ++ T.tail := by simp only [R', hLM_eq]
    refine ⟨R', hLM.append_tail hT hdisj_LMT, fun w hw ↦ ?_, fun w hw hwNotP ↦ ?_, ?_⟩
    · rw [hR'_eq] at hw
      rcases List.mem_append.mp hw with hw1 | hwT
      · rcases List.mem_append.mp hw1 with hwL | hwM
        · exact hRX w (List.mem_of_mem_take (List.dropLast_subset L hwL))
        · exact (hMPX w hwM).2
      · exact hRX w (List.mem_of_mem_drop (List.mem_of_mem_tail hwT))
    · rw [hR'_eq] at hw
      rcases List.mem_append.mp hw with hw1 | hwT
      · rcases List.mem_append.mp hw1 with hwL | hwM
        · exact List.mem_of_mem_take (List.dropLast_subset L hwL)
        · exact absurd (hMPX w hwM).1 hwNotP
      · exact List.mem_of_mem_drop (List.mem_of_mem_tail hwT)
    · have hfilt : R'.filter (· ∈ Pj) = M := by
        rw [hR'_eq, List.filter_append, List.filter_append,
          List.filter_eq_nil_iff.mpr (fun w hw ↦ by simp [hL_drop_notP w hw]),
          List.filter_eq_self.mpr (fun w hw ↦ by simp [(hMPX w hw).1]),
          List.filter_eq_nil_iff.mpr (fun w hw ↦ by simp [hT_tail_notP w hw]),
          List.nil_append, List.append_nil]
      rw [hfilt, hMlen]; omega
  · push Not at hhit
    have hfilt : R.filter (· ∈ Pj) = [] :=
      List.filter_eq_nil_iff.mpr fun w hw ↦ by simp [hhit w hw]
    exact ⟨R, hR, hRX, fun _ hw _ ↦ hw, by simp [hfilt]⟩

private lemma shortcut_in_pieces [DecidableEq V] {m : ℕ}
    (P : Fin m → Finset V) (hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (H : ∀ i : Fin m, Digraph (P i))
    (hH_loop : ∀ i, (H i).IsLoopless) (hH_symm : ∀ i, (H i).IsSymmetric)
    (hH_le : ∀ i, H i ≤ D.induce (P i : Set V))
    {R : List V} {a b : V} (hR : D.IsDirectedPathFromTo R a b)
    {X : Finset V} (hRX : ∀ w ∈ R, w ∉ X)
    (J : List (Fin m)) (hJ : J.Nodup)
    (hconn : ∀ j ∈ J,
      ((H j).toSimpleGraphStrict.induce {x : P j | x.1 ∉ X}).Preconnected) :
    ∃ R' : List V, D.IsDirectedPathFromTo R' a b ∧ (∀ w ∈ R', w ∉ X) ∧
      (∀ w ∈ R', (∀ j ∈ J, w ∉ P j) → w ∈ R) ∧
      (∀ j ∈ J, (R'.filter (· ∈ P j)).length ≤ 2 * (H j).alphaTwo) := by
  induction J with
  | nil => exact ⟨R, hR, hRX, fun _ hw _ ↦ hw, fun _ hj ↦ by simp at hj⟩
  | cons j₀ Js ih =>
    rw [List.nodup_cons] at hJ
    rcases ih hJ.2 (fun j hj ↦ hconn j (List.mem_cons_of_mem _ hj)) with
      ⟨R₁, hR₁, hR₁X, hR₁_out, hR₁_card⟩
    rcases shortcut_in_piece hR₁ hR₁X (hH_loop j₀) (hH_symm j₀) (hH_le j₀)
        (hconn j₀ (List.mem_cons_self ..)) with ⟨R', hR', hR'X, hR'_out, hR'_card⟩
    refine ⟨R', hR', hR'X, fun w hw hout ↦
        hR₁_out w (hR'_out w hw (hout j₀ (List.mem_cons_self ..)))
          (fun j hj ↦ hout j (List.mem_cons_of_mem _ hj)), fun j hj ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hjJs
    · exact hR'_card
    · have hne : j ≠ j₀ := fun h ↦ hJ.1 (h ▸ hjJs)
      have hsub : (R'.filter (· ∈ P j)).toFinset ⊆ (R₁.filter (· ∈ P j)).toFinset := fun w hw ↦ by
        rw [List.mem_toFinset, List.mem_filter] at hw ⊢
        exact ⟨hR'_out w hw.1 (Finset.disjoint_left.mp (hP_disj hne) (of_decide_eq_true hw.2)),
          hw.2⟩
      have hlen_le : (R'.filter (· ∈ P j)).length ≤ (R₁.filter (· ∈ P j)).length := by
        have h1 := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup (hR'.isDirectedPath.nodup.filter _),
          List.toFinset_card_of_nodup (hR₁.isDirectedPath.nodup.filter _)] at h1
      exact hlen_le.trans (hR₁_card j hjJs)

private lemma pathInterior_mem_of_shortcut {m : ℕ} {P : Fin m → Finset V}
    {Q₀ R' : List V} {a b : V} (hQ₀ : D.IsDirectedPathFromTo Q₀ a b)
    (hR' : D.IsDirectedPathFromTo R' a b) {J : List (Fin m)}
    (hR'_out : ∀ w ∈ R', (∀ i ∈ J, w ∉ P i) → w ∈ Q₀)
    (hQ₀_loc : ∀ w ∈ pathInterior Q₀, ∃ i ∈ J, w ∈ P i) :
    ∀ w ∈ pathInterior R', ∃ i ∈ J, w ∈ P i := fun w hw ↦ by
  by_contra hnot; push Not at hnot
  have hwInt : w ∈ pathInterior Q₀ :=
    (mem_pathInterior_iff hQ₀.isDirectedPath.nodup hQ₀.head?_eq hQ₀.getLast?_eq).mpr
      ⟨hR'_out w (pathInterior_subset R' hw) hnot,
        fun h ↦ hR'.isDirectedPath.head_notMem_pathInterior hR'.head?_eq (h ▸ hw),
        fun h ↦ hR'.isDirectedPath.getLast_notMem_pathInterior hR'.getLast?_eq (h ▸ hw)⟩
  rcases hQ₀_loc w hwInt with ⟨i, hiJ, hiP⟩; exact hnot i hiJ hiP

end Shortcutting

/-! ### Connectivity, Rearrangement, and Hamilton-Connected Expansion Helpers -/

section ConnectivityBounds

variable {V : Type*} {D : Digraph V}

private lemma preconnected_induce_compl_of_conn [DecidableEq V]
    {m : ℕ} (hm3 : 3 ≤ m) {Pi : Finset V} {Hi : Digraph Pi}
    (hPi : Pi.Nonempty) (hloop : Hi.IsLoopless) (hsymm : Hi.IsSymmetric)
    (hconn : Hi.toSimpleGraphStrict = ⊤ ∨
      (((2 * m - 3) * Hi.alphaTwo : ℕ) : ℕ∞) < TauCeti.vertexStrongConnectivity Hi.AdjHom)
    {X : Finset V} (hXcard : (X.filter (· ∈ Pi)).card ≤ 2 + 2 * (m - 3) * Hi.alphaTwo) :
    (Hi.toSimpleGraphStrict.induce {x : Pi | x.1 ∉ X}).Preconnected := by
  have : Nonempty Pi := hPi.to_subtype
  by_cases htop : Hi.toSimpleGraphStrict = ⊤
  · intro u v; by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable; change Hi.toSimpleGraphStrict.Adj u.1 v.1
      rw [htop]; exact fun heq ↦ huv (Subtype.ext heq)
  · have hconn' := hconn.resolve_left htop
    rw [vertexStrongConnectivity_eq_toSimpleGraphStrict hloop hsymm] at hconn'
    have hα2 : 2 ≤ Hi.alphaTwo := by
      by_contra hlt; exact htop (toSimpleGraphStrict_eq_top_of_alphaTwo_le_one (by omega))
    set k := (2 * m - 3) * Hi.alphaTwo + 1
    have hvis : Hi.toSimpleGraphStrict.IsVertexConnected k := by
      rw [SimpleGraph.isVertexConnected_iff_le_vertexConnectivity]
      simpa [k, Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hconn'
    let S : Finset Pi := Pi.attach.filter fun x ↦ x.1 ∈ X
    have hScard : S.card = (X.filter (· ∈ Pi)).card := by
      apply Finset.card_bij (fun (x : Pi) _ ↦ x.1)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvX, hvP⟩
      exact ⟨⟨v, hvP⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvX⟩, rfl⟩
    have hS_lt_k : S.card < k := by
      rw [hScard]; have hsub : 2 * m - 3 = 2 * (m - 3) + 3 := by omega
      have h1 : 2 + 2 * (m - 3) * Hi.alphaTwo ≤ (2 * m - 3) * Hi.alphaTwo := by
        rw [hsub, Nat.add_mul]; nlinarith
      omega
    have hpre := ((SimpleGraph.isVertexConnected_iff).mp hvis).2
      (by rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_lt.mpr hS_lt_k)
    have hset_eq : ((S : Set Pi))ᶜ = {x : Pi | x.1 ∉ X} := by ext x; simp [S]
    rwa [hset_eq] at hpre

private lemma card_bound_rearrangement [DecidableEq V] {m t : ℕ} (ht : t ≤ m)
    (P : Fin m → Finset V) (hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hP_cover : ∀ v : V, ∃ i, v ∈ P i) (H : ∀ i : Fin m, Digraph (P i))
    (h_anti : Antitone fun i : Fin m ↦ (H i).alphaTwo)
    (h_sing : ∀ i : Fin m, t ≤ i.val → (P i).card = 1)
    (W : Finset V) (π : Equiv.Perm (Fin m))
    (hW_piece : ∀ j : Fin m,
      (W.filter (· ∈ P (π j))).card ≤ 2 * ((m - 2 - j.val) * (H (π j)).alphaTwo + 1)) :
    W.card ≤
      2 * ∑ i : Fin t,
        ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).alphaTwo + 1) + (m - t) := by
  have hW_eq : W.card = ∑ j : Fin m, (W.filter (· ∈ P (π j))).card := by
    have hbi : W = Finset.univ.biUnion (fun j : Fin m ↦ W.filter (· ∈ P (π j))) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hv ↦ let ⟨i, hi⟩ := hP_cover v; ⟨π.symm i, hv, by simpa using hi⟩,
        fun ⟨_, hv, _⟩ ↦ hv⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    exact fun j₁ _ j₂ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ hv1 hv2 ↦
      Finset.disjoint_left.mp (hP_disj fun h ↦ hne (π.injective h)) hv1 hv2
  rw [hW_eq]
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (π j).val < t
  let Sc : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ ¬ ((π j).val < t)
  have hsplit : ∑ j : Fin m, (W.filter (· ∈ P (π j))).card =
      (∑ j ∈ S, (W.filter (· ∈ P (π j))).card) + (∑ j ∈ Sc, (W.filter (· ∈ P (π j))).card) := by
    simpa [S, Sc] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin m ↦ (π j).val < t) (fun j : Fin m ↦ (W.filter (· ∈ P (π j))).card)).symm
  rw [hsplit]
  have hS_card : S.card = t := by
    have hbij : S.card = (Finset.univ : Finset (Fin t)).card :=
      Finset.card_bij (fun j hj ↦ (⟨(π j).val, (Finset.mem_filter.mp hj).2⟩ : Fin t))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun r _ ↦ ⟨π.symm ⟨r.val, lt_of_lt_of_le r.isLt ht⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r.isLt]⟩, by ext; simp⟩)
    simpa using hbij
  have hSc_card : Sc.card = m - t := by
    have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j : Fin m ↦ (π j).val < t) (f := fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
    change S.card + Sc.card = m at htot; omega
  have hSc_bound : ∑ j ∈ Sc, (W.filter (· ∈ P (π j))).card ≤ m - t := by
    calc ∑ j ∈ Sc, (W.filter (· ∈ P (π j))).card
        ≤ ∑ _j ∈ Sc, 1 := Finset.sum_le_sum fun j hj ↦ by
          have hge : t ≤ (π j).val := by have := (Finset.mem_filter.mp hj).2; omega
          have hle1 : (W.filter (· ∈ P (π j))).card ≤ (P (π j)).card :=
            Finset.card_le_card fun _ hv ↦ (Finset.mem_filter.mp hv).2
          rwa [h_sing (π j) hge] at hle1
      _ = m - t := by simp [hSc_card]
  let e : Fin t ↪o Fin m := S.orderEmbOfFin hS_card
  have he_mem : ∀ r : Fin t, e r ∈ S := Finset.orderEmbOfFin_mem S hS_card
  have he_val : ∀ r : Fin t, r.val ≤ (e r).val := fun r ↦ by
    have hsm : StrictMono (fun n : ℕ ↦ if hn : n < t then (e ⟨n, hn⟩).val else m + n) := by
      intro a b hab; dsimp only; split_ifs with ha hb hb
      · exact e.strictMono (show (⟨a, ha⟩ : Fin t) < ⟨b, hb⟩ from hab)
      · have := (e ⟨a, ha⟩).isLt; omega
      · omega
      · omega
    simpa [r.isLt] using hsm.id_le r.val
  let τfn : Fin t → Fin t := fun r ↦ ⟨(π (e r)).val, (Finset.mem_filter.mp (he_mem r)).2⟩
  let τ : Equiv.Perm (Fin t) := Equiv.ofBijective τfn (Finite.injective_iff_bijective.mp
    fun _ _ h ↦ e.injective (π.injective (Fin.ext (by simpa [τfn] using congrArg Fin.val h))))
  have hS_sum : ∑ j ∈ S, (W.filter (· ∈ P (π j))).card =
      ∑ r : Fin t, (W.filter (· ∈ P (π (e r)))).card :=
    (Finset.sum_bij (fun r _ ↦ e r) (fun r _ ↦ he_mem r) (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ let ⟨r, hr⟩ := (Finset.range_orderEmbOfFin S hS_card ▸ hj : j ∈ Set.range e)
        ⟨r, Finset.mem_univ r, hr⟩) (fun _ _ ↦ rfl)).symm
  have hS_bound :
      ∑ j ∈ S, (W.filter (· ∈ P (π j))).card ≤
        2 * ∑ i : Fin t,
          ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).alphaTwo + 1) := by
    rw [hS_sum]
    calc ∑ r : Fin t, (W.filter (· ∈ P (π (e r)))).card
        ≤ ∑ r : Fin t, 2 * ((m - 2 - r.val) *
            (H ⟨(τ r).val, lt_of_lt_of_le (τ r).isLt ht⟩).alphaTwo + 1) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h1 := hW_piece (e r)
          rw [show π (e r) = ⟨(τ r).val, lt_of_lt_of_le (τ r).isLt ht⟩ from Fin.ext rfl] at h1
          exact h1.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (he_val r) (m - 2))) 1))
      _ = 2 * ∑ r : Fin t, ((m - 2 - r.val) *
            (H ⟨(τ r).val, lt_of_lt_of_le (τ r).isLt ht⟩).alphaTwo + 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ i : Fin t,
            ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).alphaTwo + 1) := by
          apply Nat.mul_le_mul_left
          simp only [Finset.sum_add_distrib]
          exact Nat.add_le_add_right (sum_mul_comp_le_of_antitone
            (f := fun r : Fin t ↦ m - 2 - r.val)
            (g := fun r : Fin t ↦ (H ⟨r.val, lt_of_lt_of_le r.isLt ht⟩).alphaTwo)
            (fun _ _ hab ↦ Nat.sub_le_sub_left hab (m - 2))
            (fun _ _ hab ↦ h_anti (Fin.le_iff_val_le_val.mpr hab)) τ) _
  omega

private lemma hamiltonian_segment_of_piece {m : ℕ} (hm : 2 ≤ m)
    {Pi : Finset V} {Hi : Digraph Pi}
    (hloop : Hi.IsLoopless) (hsymm : Hi.IsSymmetric) (hle : Hi ≤ D.induce (Pi : Set V))
    (hconn : Hi.toSimpleGraphStrict = ⊤ ∨
      (((2 * m - 3) * Hi.alphaTwo : ℕ) : ℕ∞) < TauCeti.vertexStrongConnectivity Hi.AdjHom)
    (U : Finset Pi) (hU : U.card ≤ (2 * m - 4) * Hi.alphaTwo)
    {x y : V} (hx : x ∈ Pi) (hy : y ∈ Pi) (hxy : x = y ↔ Pi.card = 1)
    (hxU : ⟨x, hx⟩ ∉ U) (hyU : ⟨y, hy⟩ ∉ U) :
    ∃ Q : List V, D.IsDirectedPathFromTo Q x y ∧
      ∀ w : V, w ∈ Q ↔ ∃ hw : w ∈ Pi, ⟨w, hw⟩ ∉ U := by
  classical
  by_cases hcard1 : Pi.card = 1
  · have hxy_eq : x = y := hxy.mpr hcard1
    subst hxy_eq
    refine ⟨[x], ⟨isDirectedPath_singleton D x, rfl, rfl⟩, fun w ↦ ?_⟩
    simp only [List.mem_singleton]
    exact ⟨fun h ↦ h ▸ ⟨hx, hxU⟩, fun ⟨hw, _⟩ ↦ eq_of_mem_of_card_eq_one hcard1 hw hx⟩
  · have hxy_ne : x ≠ y := fun h ↦ hcard1 (hxy.mp h)
    let G : SimpleGraph Pi := Hi.toSimpleGraphStrict
    let S : Set Pi := (U : Set Pi)ᶜ
    let G' : SimpleGraph S := G.induce S
    have hHconn : G'.IsHamiltonianConnected := by
      rcases hconn with htop | hstr
      · have hG'top : G' = ⊤ := by
          ext a b
          simp only [G', G, SimpleGraph.induce_adj, SimpleGraph.top_adj, htop]
          exact ⟨fun h hab ↦ h (congrArg Subtype.val hab), fun h hab ↦ h (Subtype.ext hab)⟩
        rw [hG'top]; exact SimpleGraph.isHamiltonianConnected_top
      · rw [vertexStrongConnectivity_eq_toSimpleGraphStrict hloop hsymm] at hstr
        have hlt2 : (((2 * m - 3) * Hi.alphaTwo : ℕ) : ℕ∞) <
            G'.vertexConnectivity + (((2 * m - 4) * Hi.alphaTwo : ℕ) : ℕ∞) :=
          lt_of_lt_of_le (lt_of_lt_of_le hstr
            (SimpleGraph.vertexConnectivity_le_induce_compl_add_card G U))
            (add_le_add_right (Nat.cast_le.mpr hU) _)
        have hsplit : (2 * m - 3) * Hi.alphaTwo = Hi.alphaTwo + (2 * m - 4) * Hi.alphaTwo := by
          rw [show 2 * m - 3 = 1 + (2 * m - 4) by omega, Nat.add_mul, one_mul]
        rw [hsplit, Nat.cast_add] at hlt2
        have hα_add : (Hi.alphaTwo : ℕ∞) + 1 ≤ G'.vertexConnectivity :=
          Order.add_one_le_of_lt ((ENat.add_lt_add_iff_right (ENat.natCast_ne_top _)).mp hlt2)
        have hindep : G'.indepNum ≤ Hi.alphaTwo := by
          rw [← alphaTwo_induce]; exact alphaTwo_induce_le Hi S
        exact SimpleGraph.isHamiltonianConnected_of_indepNum_add_one_le_vertexConnectivity
          ((add_le_add_left (Nat.cast_le.mpr hindep) 1).trans hα_add)
    let x' : S := ⟨⟨x, hx⟩, hxU⟩
    let y' : S := ⟨⟨y, hy⟩, hyU⟩
    have hxy' : x' ≠ y' := fun h ↦ hxy_ne (congrArg (fun s : S ↦ s.1.1) h)
    obtain ⟨p, hp⟩ :=
      (SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian.mp hHconn) x' y' hxy'
    rcases hp.exists_directedPathFromTo_toDigraph with ⟨Q', hQ', hQ'len⟩
    have hG'le : G'.toDigraph ≤ (D.induce (Pi : Set V)).induce S := by
      intro a b hab
      have h1 : Hi.toSimpleGraphStrict.toDigraph.Adj a.1 b.1 := hab
      rw [eq_toDigraph_toSimpleGraphStrict hloop hsymm] at h1
      exact induce_adj.mpr (hle h1)
    let Q : List V := (Q'.map Subtype.val).map Subtype.val
    have hQ'_all : ∀ s : S, s ∈ Q' := fun s ↦ by
      have huniv : Q'.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [List.toFinset_card_of_nodup hQ'.isDirectedPath.nodup, hQ'len])
      rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ s
    refine ⟨Q, ((hQ'.mono hG'le).map_subtypeVal).map_subtypeVal, fun w ↦ ?_⟩
    simp only [Q, List.mem_map]
    refine ⟨?_, fun ⟨hwP, hwU⟩ ↦ ⟨⟨w, hwP⟩, ⟨⟨⟨w, hwP⟩, hwU⟩, hQ'_all _, rfl⟩, rfl⟩⟩
    rintro ⟨_, ⟨s, _, rfl⟩, rfl⟩
    exact ⟨s.1.2, s.2⟩

end ConnectivityBounds

/-! ### Inductive Linking Construction -/

section CoverData

variable {V : Type*} {D : Digraph V}

private structure SymmetricCover (D : Digraph V) (m t : ℕ) where
  hm : 2 ≤ m
  ht : t ≤ m
  P : Fin m → Finset V
  hP_nonempty : ∀ i, (P i).Nonempty
  hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j)
  hP_cover : ∀ v : V, ∃ i, v ∈ P i
  H : ∀ i : Fin m, Digraph (P i)
  hH_loop : ∀ i, (H i).IsLoopless
  hH_symm : ∀ i, (H i).IsSymmetric
  hH_le : ∀ i, H i ≤ D.induce (P i : Set V)
  h_anti : Antitone fun i : Fin m ↦ (H i).alphaTwo
  h_sing : ∀ i : Fin m, t ≤ i.val → (P i).card = 1
  h_conn : ∀ i : Fin m,
    (H i).toSimpleGraphStrict = ⊤ ∨
      (((2 * m - 3) * (H i).alphaTwo : ℕ) : ℕ∞) <
        TauCeti.vertexStrongConnectivity (H i).AdjHom
  h_Dconn :
    ((2 * ∑ i : Fin t,
        ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).alphaTwo + 1) +
        (m - t) : ℕ) : ℕ∞) <
      TauCeti.vertexStrongConnectivity D.AdjHom

private noncomputable def SymmetricCover.bound {m t : ℕ} (C : SymmetricCover D m t) : ℕ :=
  2 * ∑ i : Fin t,
    ((m - 2 - i.val) * (C.H ⟨i.val, lt_of_lt_of_le i.isLt C.ht⟩).alphaTwo + 1) + (m - t)

private lemma SymmetricCover.nonempty {m t : ℕ} (C : SymmetricCover D m t) : Nonempty V :=
  let ⟨v, _⟩ := C.hP_nonempty ⟨0, by have := C.hm; omega⟩; ⟨v⟩

private lemma SymmetricCover.disjoint_pi {m t : ℕ} (C : SymmetricCover D m t)
    (π : Equiv.Perm (Fin m)) {i j : Fin m} (h : i.val ≠ j.val) :
    Disjoint (C.P (π i)) (C.P (π j)) :=
  C.hP_disj fun heq ↦ h (congrArg Fin.val (π.injective heq))

private lemma SymmetricCover.exists_shortest_avoiding {m t : ℕ} (C : SymmetricCover D m t)
    {A B X : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hX : X.card ≤ C.bound)
    (hAX : Disjoint A X) (hBX : Disjoint B X) :
    ∃ Q a b, a ∈ A ∧ b ∈ B ∧ D.IsDirectedPathFromTo Q a b ∧
      (∀ w ∈ Q, w ∉ X) ∧ ∀ w ∈ pathInterior Q, w ∉ A ∧ w ∉ B := by
  have : Nonempty V := C.nonempty
  have hstrong : TauCeti.IsVertexStrong D.AdjHom (C.bound + 1) := by
    rw [TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity]
    simpa [SymmetricCover.bound, Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt C.h_Dconn
  rcases hA with ⟨a₀, ha₀⟩
  rcases hB with ⟨b₀, hb₀⟩
  rcases (isVertexStrong_iff_directedPath.mp hstrong).2 X (by omega)
      (Finset.disjoint_left.mp hAX ha₀) (Finset.disjoint_left.mp hBX hb₀) with ⟨Q, hQ, hQX⟩
  exact exists_shortest_path_between ⟨Q, a₀, b₀, ha₀, hb₀, hQ, hQX⟩

end CoverData

section Linking

variable {V : Type*} [DecidableEq V] {D : Digraph V}

private structure LinkingState {m t : ℕ} (C : SymmetricCover D m t)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) where
  π : Equiv.Perm (Fin m)
  x : Fin (k + 1) → V
  y : Fin k → V
  R : Fin k → List V
  hx_mem : ∀ j : Fin (k + 1), x j ∈ C.P (π ⟨j.val, by omega⟩)
  hy_mem : ∀ j : Fin k, y j ∈ C.P (π ⟨j.val, by omega⟩)
  hxy_eq : ∀ j : Fin k, x j.castSucc = y j ↔ (C.P (π ⟨j.val, by omega⟩)).card = 1
  hR_path : ∀ r : Fin k, D.IsDirectedPathFromTo (R r) (y r) (x r.succ)
  hR_int_loc : ∀ r : Fin k, ∀ w ∈ pathInterior (R r),
    ∃ j : Fin k, j.val < r.val ∧ w ∈ C.P (π ⟨j.val, by omega⟩)
  hR_int_card : ∀ r : Fin k, ∀ j : Fin k, j.val < r.val →
    ((pathInterior (R r)).filter (· ∈ C.P (π ⟨j.val, by omega⟩))).length ≤
      2 * (C.H (π ⟨j.val, by omega⟩)).alphaTwo
  hR_int_disj : Pairwise fun r₁ r₂ : Fin k ↦
    List.Disjoint (pathInterior (R r₁)) (pathInterior (R r₂))
  hR_int_not_x : ∀ r : Fin k, ∀ j : Fin (k + 1), x j ∉ pathInterior (R r)
  hR_int_not_y : ∀ r : Fin k, ∀ j : Fin k, y j ∉ pathInterior (R r)

private def LinkingState.W {m t k : ℕ} {hk1 : 1 ≤ k} {hkm : k < m}
    {C : SymmetricCover D m t} (st : LinkingState C k hk1 hkm) : Finset V :=
  (Finset.univ.image st.x) ∪ (Finset.univ.image st.y) ∪
    Finset.univ.biUnion fun r : Fin k ↦ (pathInterior (st.R r)).toFinset

private lemma LinkingState.mem_W_iff {m t k : ℕ} {hk1 : 1 ≤ k} {hkm : k < m}
    {C : SymmetricCover D m t} (st : LinkingState C k hk1 hkm) (w : V) :
    w ∈ st.W ↔ (∃ j : Fin (k + 1), st.x j = w) ∨ (∃ j : Fin k, st.y j = w) ∨
      (∃ r : Fin k, w ∈ pathInterior (st.R r)) := by
  simp [LinkingState.W]

private lemma LinkingState.card_W_filter_lt {m t k : ℕ} {hk1 : 1 ≤ k} {hkm : k < m}
    {C : SymmetricCover D m t} (st : LinkingState C k hk1 hkm) (j : Fin k) :
    (st.W.filter (· ∈ C.P (st.π ⟨j.val, by omega⟩))).card ≤
      2 + 2 * (k - 1 - j.val) * (C.H (st.π ⟨j.val, by omega⟩)).alphaTwo := by
  let Pj := C.P (st.π ⟨j.val, by omega⟩)
  let upper : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ j.val < r.val
  let S : Finset V := {st.x j.castSucc, st.y j} ∪
    upper.biUnion fun r ↦ ((pathInterior (st.R r)).filter (· ∈ Pj)).toFinset
  have hsub : st.W.filter (· ∈ Pj) ⊆ S := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwW, hwPj⟩
    rw [st.mem_W_iff] at hwW
    rcases hwW with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨r, hwr⟩
    · have hj'eq : j' = j.castSucc := Fin.ext (by
        by_contra h; exact Finset.disjoint_left.mp (C.disjoint_pi st.π h) (st.hx_mem j') hwPj)
      exact hj'eq ▸ Finset.mem_union_left _ (Finset.mem_insert_self ..)
    · have hj'eq : j' = j := Fin.ext (by
        by_contra h; exact Finset.disjoint_left.mp (C.disjoint_pi st.π h) (st.hy_mem j') hwPj)
      exact hj'eq ▸ Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rcases st.hR_int_loc r w hwr with ⟨j', hj'r, hwPj'⟩
      have hj'eq : j' = j := Fin.ext (by
        by_contra h; exact Finset.disjoint_left.mp (C.disjoint_pi st.π h) hwPj' hwPj)
      subst hj'eq
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'r⟩, by simp [hwr, hwPj]⟩)
  have hupper_eq : upper = Finset.univ.filter fun r : Fin k ↦ j.val < r.val ∧ r.val < k := by
    ext r; simp [upper]
  have hupper_card : upper.card = k - 1 - j.val := by
    rw [hupper_eq, card_filter_fin_Ioo k j.val k le_rfl]; omega
  calc (st.W.filter (· ∈ Pj)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ({st.x j.castSucc, st.y j} : Finset V).card +
          (upper.biUnion fun r ↦ ((pathInterior (st.R r)).filter (· ∈ Pj)).toFinset).card :=
        Finset.card_union_le _ _
    _ ≤ 2 + ∑ r ∈ upper, (((pathInterior (st.R r)).filter (· ∈ Pj)).toFinset).card :=
        Nat.add_le_add Finset.card_le_two Finset.card_biUnion_le
    _ ≤ 2 + ∑ _r ∈ upper, (2 * (C.H (st.π ⟨j.val, by omega⟩)).alphaTwo) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun r hr ↦
          (List.toFinset_card_le _).trans (st.hR_int_card r j (Finset.mem_filter.mp hr).2)) 2
    _ = 2 + 2 * (k - 1 - j.val) * (C.H (st.π ⟨j.val, by omega⟩)).alphaTwo := by
        simp [hupper_card]; ring

private lemma LinkingState.card_W_le_bound {m t k : ℕ} {hk1 : 1 ≤ k} {hkm : k < m}
    {C : SymmetricCover D m t} (st : LinkingState C k hk1 hkm) : st.W.card ≤ C.bound := by
  apply card_bound_rearrangement C.ht C.P C.hP_disj C.hP_cover C.H C.h_anti C.h_sing st.W st.π
  intro j
  by_cases hjk : j.val < k
  · have h1 := st.card_W_filter_lt ⟨j.val, hjk⟩; dsimp only at h1
    rw [show (⟨j.val, by omega⟩ : Fin m) = j from Fin.ext rfl, Nat.mul_assoc] at h1
    have hmul : (k - 1 - j.val) * (C.H (st.π j)).alphaTwo ≤
        (m - 2 - j.val) * (C.H (st.π j)).alphaTwo := Nat.mul_le_mul_right _ (by omega)
    omega
  · by_cases hjkeq : j.val = k
    · have hsub : st.W.filter (· ∈ C.P (st.π j)) ⊆ {st.x (Fin.last k)} := fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hwW, hwPj⟩; rw [st.mem_W_iff] at hwW
        rcases hwW with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨r, hwr⟩
        · have hj'eq : j' = Fin.last k := Fin.ext (by
            by_contra h; have hne : j'.val ≠ j.val := by simp [Fin.val_last] at h; omega
            exact Finset.disjoint_left.mp (C.disjoint_pi st.π hne) (st.hx_mem j') hwPj)
          exact hj'eq ▸ Finset.mem_singleton_self _
        · exact absurd hwPj (Finset.disjoint_left.mp
            (C.disjoint_pi st.π (by omega : j'.val ≠ j.val)) (st.hy_mem j'))
        · rcases st.hR_int_loc r w hwr with ⟨j', _, hwPj'⟩
          exact absurd hwPj (Finset.disjoint_left.mp
            (C.disjoint_pi st.π (by omega : j'.val ≠ j.val)) hwPj')
      have hle1 : (st.W.filter (· ∈ C.P (st.π j))).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
    · have hempty : st.W.filter (· ∈ C.P (st.π j)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun w hwW hwPj ↦ by
          rw [st.mem_W_iff] at hwW
          rcases hwW with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨r, hwr⟩
          · exact Finset.disjoint_left.mp
              (C.disjoint_pi st.π (by omega : j'.val ≠ j.val)) (st.hx_mem j') hwPj
          · exact Finset.disjoint_left.mp
              (C.disjoint_pi st.π (by omega : j'.val ≠ j.val)) (st.hy_mem j') hwPj
          · rcases st.hR_int_loc r w hwr with ⟨j', _, hwPj'⟩
            exact Finset.disjoint_left.mp
              (C.disjoint_pi st.π (by omega : j'.val ≠ j.val)) hwPj' hwPj
      simp [hempty]

private lemma linking_base {m t : ℕ} (C : SymmetricCover D m t) :
    Nonempty (LinkingState C 1 le_rfl (by have := C.hm; omega)) := by
  have hm := C.hm; have : Nonempty V := C.nonempty
  have hstrong1 : TauCeti.IsVertexStrong D.AdjHom 1 :=
    (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity 1).mpr
      (Order.add_one_le_of_lt (lt_of_le_of_lt (Nat.cast_nonneg _) C.h_Dconn))
  rcases C.hP_nonempty ⟨0, by omega⟩ with ⟨a₀, ha₀⟩
  rcases C.hP_nonempty ⟨1, by omega⟩ with ⟨b₀, hb₀⟩
  have hb₀_not : b₀ ∉ C.P ⟨0, by omega⟩ :=
    Finset.disjoint_left.mp (C.hP_disj (by intro h; have := congrArg Fin.val h; simp at this)) hb₀
  rcases (isVertexStrong_iff_directedPath.mp hstrong1).2 ∅ (by simp)
      (by simp : a₀ ∉ (∅ : Finset V)) (by simp : b₀ ∉ (∅ : Finset V)) with ⟨Q, hQ, _⟩
  rcases exists_adj_across_of_path hQ (C.P ⟨0, by omega⟩ : Set V) ha₀ hb₀_not with
    ⟨y₀, hy₀, x₁, hx₁_not, hadj⟩
  rcases C.hP_cover x₁ with ⟨i₁, hi₁⟩
  have hi₁_ne : i₁ ≠ ⟨0, by omega⟩ := fun h ↦ hx₁_not (h ▸ hi₁)
  let π : Equiv.Perm (Fin m) := Equiv.swap ⟨1, by omega⟩ i₁
  have hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; simp at this) hi₁_ne.symm
  have hπ1 : π ⟨1, by omega⟩ = i₁ := Equiv.swap_apply_left _ _
  rcases nonempty_if_card_one_erase hy₀ with ⟨x₀, hx₀⟩
  have hx₀_mem : x₀ ∈ C.P ⟨0, by omega⟩ := by
    split_ifs at hx₀ with h1
    · simpa [Finset.mem_singleton.mp hx₀] using hy₀
    · exact Finset.erase_subset _ _ hx₀
  have hx₀y₀ : x₀ = y₀ ↔ (C.P ⟨0, by omega⟩).card = 1 := by
    split_ifs at hx₀ with h1
    · simp [Finset.mem_singleton.mp hx₀, h1]
    · simp [(Finset.mem_erase.mp hx₀).1, h1]
  have hR0 : D.IsDirectedPathFromTo [y₀, x₁] y₀ x₁ :=
    ⟨⟨by simp, by simp [show y₀ ≠ x₁ from fun h ↦ hx₁_not (h ▸ hy₀)],
      by simp [List.isChain_cons_cons, hadj]⟩, rfl, rfl⟩
  exact ⟨⟨π, fun j ↦ if j.val = 0 then x₀ else x₁, fun _ ↦ y₀, fun _ ↦ [y₀, x₁],
    fun j ↦ by fin_cases j <;> simp [hπ0, hπ1, hx₀_mem, hi₁],
    fun j ↦ by fin_cases j; simpa [hπ0] using hy₀,
    fun j ↦ by fin_cases j; simpa [hπ0] using hx₀y₀,
    fun r ↦ by fin_cases r; simpa using hR0,
    fun _ _ hw ↦ by simp [pathInterior_pair] at hw, fun _ _ hj ↦ by omega,
    fun r₁ r₂ hne ↦ absurd (Subsingleton.elim r₁ r₂) hne,
    fun _ _ ↦ by simp [pathInterior_pair], fun _ _ ↦ by simp [pathInterior_pair]⟩⟩

private lemma linking_step {m t k : ℕ} (C : SymmetricCover D m t)
    (hk1 : 1 ≤ k) (hk_lt : k + 1 < m) (st : LinkingState C k hk1 (by omega)) :
    Nonempty (LinkingState C (k + 1) (by omega) hk_lt) := by
  have hm3 : 3 ≤ m := by omega
  let Pk : Finset V := C.P (st.π ⟨k, by omega⟩); let xk : V := st.x (Fin.last k)
  have hxk_mem : xk ∈ Pk := st.hx_mem (Fin.last k)
  let Ak : Finset V := if Pk.card = 1 then {xk} else Pk.erase xk
  have hAk_sub : Ak ⊆ Pk := by
    dsimp only [Ak]; split_ifs
    · exact Finset.singleton_subset_iff.mpr hxk_mem
    · exact Finset.erase_subset _ _
  let Uk : Finset V := (Finset.univ.filter fun j : Fin m ↦ k < j.val).biUnion fun j ↦ C.P (st.π j)
  have hUk_ne : Uk.Nonempty := by
    rcases C.hP_nonempty (st.π ⟨k + 1, hk_lt⟩) with ⟨b, hb⟩
    exact ⟨b, Finset.mem_biUnion.mpr ⟨⟨k + 1, hk_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k < k + 1 by omega⟩, hb⟩⟩
  have hUk_not_le : ∀ v ∈ Uk, ∀ j : Fin (k + 1), v ∉ C.P (st.π ⟨j.val, by omega⟩) :=
    fun _ hvU j hvP ↦ by
      rcases Finset.mem_biUnion.mp hvU with ⟨j', hj', hvP'⟩
      have hgt : k < j'.val := (Finset.mem_filter.mp hj').2
      exact Finset.disjoint_left.mp (C.disjoint_pi st.π (by omega : j'.val ≠ j.val)) hvP' hvP
  have hUk_disj_W : Disjoint Uk st.W := Finset.disjoint_left.mpr fun v hvU hvW ↦ by
    rw [st.mem_W_iff] at hvW
    rcases hvW with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨r, hwr⟩
    · exact hUk_not_le _ hvU j (st.hx_mem j)
    · exact hUk_not_le _ hvU j.castSucc (st.hy_mem j)
    · rcases st.hR_int_loc r v hwr with ⟨j, _, hvP⟩; exact hUk_not_le _ hvU j.castSucc hvP
  let Xk : Finset V := st.W \ Ak
  rcases C.exists_shortest_avoiding (nonempty_if_card_one_erase hxk_mem) hUk_ne
      ((Finset.card_le_card Finset.sdiff_subset).trans st.card_W_le_bound)
      Finset.disjoint_sdiff (hUk_disj_W.mono_right Finset.sdiff_subset) with
    ⟨Q₀, yk, xk1, hyk_A, hxk1_U, hQ₀, hQ₀X, hQ₀_min⟩
  have hyk_mem : yk ∈ Pk := hAk_sub hyk_A
  have hxyk : xk = yk ↔ Pk.card = 1 := by
    split_ifs at hyk_A with h1
    · simp [Finset.mem_singleton.mp hyk_A, h1]
    · simp [(Finset.mem_erase.mp hyk_A).1.symm, h1]
  rcases C.hP_cover xk1 with ⟨i_new, hxk1_P⟩
  let q : Fin m := st.π.symm i_new
  have hq_ge : k + 1 ≤ q.val := by
    by_contra hlt
    have hπq : st.π ⟨q.val, by omega⟩ = i_new := by
      rw [show (⟨q.val, by omega⟩ : Fin m) = q from Fin.ext rfl]; exact st.π.apply_symm_apply i_new
    exact hUk_not_le xk1 hxk1_U ⟨q.val, by omega⟩ (by rwa [hπq])
  let π' : Equiv.Perm (Fin m) := (Equiv.swap ⟨k + 1, hk_lt⟩ q).trans st.π
  have hπ'_lt : ∀ (n : ℕ) (hn : n < k + 1) (hm' : n < m),
      π' ⟨n, hm'⟩ = st.π ⟨n, hm'⟩ := fun n hn hm' ↦ by
    change st.π (Equiv.swap ⟨k + 1, hk_lt⟩ q ⟨n, hm'⟩) = st.π ⟨n, hm'⟩
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · intro h; have := congrArg Fin.val h; simp at this; omega
  have hπ'_last : π' ⟨k + 1, hk_lt⟩ = i_new := by
    change st.π (Equiv.swap ⟨k + 1, hk_lt⟩ q ⟨k + 1, hk_lt⟩) = i_new
    rw [Equiv.swap_apply_left]; exact st.π.apply_symm_apply i_new
  let J : List (Fin m) := (List.finRange k).map fun j ↦ st.π ⟨j.val, by omega⟩
  have hJ_nodup : J.Nodup := (List.nodup_finRange k).map fun _ _ h ↦
    Fin.ext (by simpa using congrArg Fin.val (st.π.injective h))
  have hQ₀_int_in_J : ∀ w ∈ pathInterior Q₀, ∃ i ∈ J, w ∈ C.P i := by
    intro w hw
    rcases hQ₀_min w hw with ⟨hwA, hwU⟩
    have hwW : w ∉ st.W :=
      fun h ↦ hQ₀X w (pathInterior_subset Q₀ hw) (Finset.mem_sdiff.mpr ⟨h, hwA⟩)
    have hwNotPk : w ∉ Pk := by
      intro hwPk; split_ifs at hwA with h1
      · exact hwA (Finset.mem_singleton.mpr (eq_of_mem_of_card_eq_one h1 hwPk hxk_mem))
      · by_cases hwx : w = xk
        · exact hwW ((st.mem_W_iff w).mpr (Or.inl ⟨Fin.last k, hwx.symm⟩))
        · exact hwA (Finset.mem_erase.mpr ⟨hwx, hwPk⟩)
    rcases C.hP_cover w with ⟨i, hi⟩
    let j : Fin m := st.π.symm i
    have hj_mem : w ∈ C.P (st.π j) := by simpa [j] using hi
    have hj_le : j.val ≤ k := by
      by_contra hgt
      exact hwU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        hj_mem⟩)
    have hj_lt : j.val < k := by
      by_contra hge
      have hjeq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hwNotPk (by rwa [hjeq] at hj_mem)
    exact ⟨st.π ⟨j.val, by omega⟩, List.mem_map.mpr ⟨⟨j.val, hj_lt⟩, List.mem_finRange _, rfl⟩,
      hj_mem⟩
  have hconn_J : ∀ i ∈ J,
      ((C.H i).toSimpleGraphStrict.induce {x : C.P i | x.1 ∉ Xk}).Preconnected := by
    intro i hi; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
    apply preconnected_induce_compl_of_conn hm3 (C.hP_nonempty _) (C.hH_loop _)
      (C.hH_symm _) (C.h_conn _)
    exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
      ((st.card_W_filter_lt j).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))) 2))
  rcases shortcut_in_pieces C.P C.hP_disj C.H C.hH_loop C.hH_symm C.hH_le hQ₀ hQ₀X J hJ_nodup
      hconn_J with ⟨Rk, hRk, hRkX, hRk_out, hRk_card⟩
  have hRk_int_loc : ∀ w ∈ pathInterior Rk, ∃ j : Fin k, w ∈ C.P (st.π ⟨j.val, by omega⟩) :=
    fun w hw ↦ by
      rcases pathInterior_mem_of_shortcut hQ₀ hRk hRk_out hQ₀_int_in_J w hw with ⟨i, hiJ, hiP⟩
      rcases List.mem_map.mp hiJ with ⟨j, _, rfl⟩; exact ⟨j, hiP⟩
  have hRk_int_not_W : ∀ w ∈ pathInterior Rk, w ∉ st.W := fun w hw hwW ↦ by
    have hwA : w ∈ Ak := by
      by_contra hnotA; exact hRkX w (pathInterior_subset Rk hw) (Finset.mem_sdiff.mpr ⟨hwW, hnotA⟩)
    rcases hRk_int_loc w hw with ⟨j, hj⟩
    exact Finset.disjoint_left.mp (C.disjoint_pi st.π (by omega : k ≠ j.val)) (hAk_sub hwA) hj
  have hπ_card_rw : ∀ {i₁ i₂ : Fin m} (_ : i₁ = i₂) {l : List V},
      (l.filter (· ∈ C.P i₁)).length ≤ 2 * (C.H i₁).alphaTwo →
      (l.filter (· ∈ C.P i₂)).length ≤ 2 * (C.H i₂).alphaTwo := by rintro _ _ rfl _ h; exact h
  let x' : Fin (k + 2) → V := Fin.snoc st.x xk1
  let y' : Fin (k + 1) → V := Fin.snoc st.y yk
  let R' : Fin (k + 1) → List V := Fin.snoc st.R Rk
  refine ⟨⟨π', x', y', R', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [x', Fin.snoc_last, Fin.val_last, hπ'_last] using hxk1_P
    · simpa [x', Fin.snoc_castSucc, Fin.val_castSucc, hπ'_lt i.val i.isLt _] using st.hx_mem i
  · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [y', Fin.snoc_last, Fin.val_last, hπ'_lt k (by omega) _] using hyk_mem
    · simpa [y', Fin.snoc_castSucc, Fin.val_castSucc, hπ'_lt i.val (by omega) _] using st.hy_mem i
  · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [x', y', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last,
        hπ'_lt k (by omega) _] using hxyk
    · simpa [x', y', Fin.snoc_castSucc, Fin.val_castSucc, hπ'_lt i.val (by omega) _] using
        st.hxy_eq i
  · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simpa [x', y', R', Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last] using hRk
    · have h1 : x' i.castSucc.succ = st.x i.succ := by
        rw [← Fin.castSucc_succ]; exact Fin.snoc_castSucc (α := fun _ ↦ V) xk1 st.x i.succ
      simpa [y', R', h1, Fin.snoc_castSucc] using st.hR_path i
  · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · intro w hw; simp only [R', Fin.snoc_last] at hw
      rcases hRk_int_loc w hw with ⟨j, hj⟩
      exact ⟨j.castSucc, j.isLt, by simpa [Fin.val_castSucc, hπ'_lt j.val (by omega) _] using hj⟩
    · intro w hw; simp only [R', Fin.snoc_castSucc] at hw
      rcases st.hR_int_loc i w hw with ⟨j, hjlt, hjmem⟩
      exact ⟨j.castSucc, hjlt, by simpa [Fin.val_castSucc, hπ'_lt j.val (by omega) _] using hjmem⟩
  · intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · intro j hjlt; simp only [Fin.val_last] at hjlt
      let jf : Fin k := ⟨j.val, hjlt⟩
      have hmemJ : st.π ⟨jf.val, by omega⟩ ∈ J := List.mem_map.mpr ⟨jf, List.mem_finRange _, rfl⟩
      have hsub : List.Sublist ((pathInterior Rk).filter (· ∈ C.P (st.π ⟨jf.val, by omega⟩)))
          (Rk.filter (· ∈ C.P (st.π ⟨jf.val, by omega⟩))) := (pathInterior_sublist Rk).filter _
      simp only [R', Fin.snoc_last]
      exact hπ_card_rw (hπ'_lt j.val j.isLt _).symm (hsub.length_le.trans (hRk_card _ hmemJ))
    · intro j hjlt; simp only [Fin.val_castSucc] at hjlt; simp only [R', Fin.snoc_castSucc]
      exact hπ_card_rw (hπ'_lt j.val j.isLt _).symm (st.hR_int_card i ⟨j.val,
        lt_trans hjlt i.isLt⟩ hjlt)
  · intro r₁ r₂
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) r₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) r₂
    · exact fun hne ↦ absurd rfl hne
    · intro _ w hw1 hw2; simp only [R', Fin.snoc_last, Fin.snoc_castSucc] at hw1 hw2
      exact hRk_int_not_W w hw1 ((st.mem_W_iff w).mpr (Or.inr (Or.inr ⟨i₂, hw2⟩)))
    · intro _ w hw1 hw2; simp only [R', Fin.snoc_last, Fin.snoc_castSucc] at hw1 hw2
      exact hRk_int_not_W w hw2 ((st.mem_W_iff w).mpr (Or.inr (Or.inr ⟨i₁, hw1⟩)))
    · intro hne; simp only [R', Fin.snoc_castSucc]
      exact st.hR_int_disj (fun h ↦ hne (congrArg Fin.castSucc h))
  · intro r j
    refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp only [x', R', Fin.snoc_last]
      exact hRk.isDirectedPath.getLast_notMem_pathInterior hRk.getLast?_eq
    · simp only [x', R', Fin.snoc_last, Fin.snoc_castSucc]
      exact fun hmem ↦ hRk_int_not_W (st.x l) hmem ((st.mem_W_iff _).mpr (Or.inl ⟨l, rfl⟩))
    · simp only [x', R', Fin.snoc_last, Fin.snoc_castSucc]; intro hmem
      rcases st.hR_int_loc i xk1 hmem with ⟨l, _,
        hlmem⟩; exact hUk_not_le xk1 hxk1_U l.castSucc hlmem
    · simp only [x', R', Fin.snoc_castSucc]; exact st.hR_int_not_x i l
  · intro r j
    refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp only [y', R', Fin.snoc_last]
      exact hRk.isDirectedPath.head_notMem_pathInterior hRk.head?_eq
    · simp only [y', R', Fin.snoc_last, Fin.snoc_castSucc]
      exact fun hmem ↦ hRk_int_not_W (st.y l) hmem ((st.mem_W_iff _).mpr (Or.inr (Or.inl ⟨l, rfl⟩)))
    · simp only [y', R', Fin.snoc_last, Fin.snoc_castSucc]; intro hmem
      rcases st.hR_int_loc i yk hmem with ⟨l, _, hlmem⟩
      exact Finset.disjoint_left.mp (C.disjoint_pi st.π (by omega : k ≠ l.val)) hyk_mem hlmem
    · simp only [y', R', Fin.snoc_castSucc]; exact st.hR_int_not_y i l

private lemma linking_exists {m t : ℕ} (C : SymmetricCover D m t) :
    ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkm : k < m) → Nonempty (LinkingState C k hk1 hkm) := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ n ih =>
    intro hk1 hkm
    by_cases hn : n = 0
    · subst hn; exact linking_base C
    · rcases ih (by omega) (by omega) with ⟨st⟩; exact linking_step C (by omega) hkm st

private lemma linking_close {m t : ℕ} (C : SymmetricCover D m t)
    (st : LinkingState C (m - 1) (by have := C.hm; omega) (by have := C.hm; omega)) :
    ∃ (π : Equiv.Perm (Fin m)) (x y : Fin m → V) (R : Fin m → List V),
      (∀ j : Fin m, x j ∈ C.P (π j)) ∧ (∀ j : Fin m, y j ∈ C.P (π j)) ∧
      (∀ j : Fin m, x j = y j ↔ (C.P (π j)).card = 1) ∧
      (∀ r : Fin m, D.IsDirectedPathFromTo (R r) (y r)
        (x ⟨(r.val + 1) % m, Nat.mod_lt _ (by have := C.hm; omega)⟩)) ∧
      (Pairwise fun r₁ r₂ : Fin m ↦ List.Disjoint (pathInterior (R r₁)) (pathInterior (R r₂))) ∧
      (∀ r j : Fin m, x j ∉ pathInterior (R r) ∧ y j ∉ pathInterior (R r)) ∧
      (∀ j : Fin m, ((Finset.univ.biUnion fun r : Fin m ↦
        ((pathInterior (R r)).filter (· ∈ C.P (π j))).toFinset)).card ≤
          (2 * m - 4) * (C.H (π j)).alphaTwo) := by
  have hm := C.hm
  let finLast : Fin m := ⟨m - 1, by omega⟩; let finZero : Fin m := ⟨0, by omega⟩
  let Blast : Finset V := C.P (st.π finLast); let Bzero : Finset V := C.P (st.π finZero)
  let xlast : V := st.x (Fin.last (m - 1)); let xzero : V := st.x ⟨0, by omega⟩
  let yzero : V := st.y ⟨0, by omega⟩
  have hxlast_mem : xlast ∈ Blast := st.hx_mem (Fin.last (m - 1))
  have hxzero_mem : xzero ∈ Bzero := st.hx_mem ⟨0, by omega⟩
  have hyzero_mem : yzero ∈ Bzero := st.hy_mem ⟨0, by omega⟩
  let A : Finset V := if Blast.card = 1 then {xlast} else Blast.erase xlast
  let B : Finset V := if Bzero.card = 1 then {yzero} else Bzero \ (st.W.erase xzero)
  have hA_sub : A ⊆ Blast := by
    dsimp only [A]; split_ifs
    · exact Finset.singleton_subset_iff.mpr hxlast_mem
    · exact Finset.erase_subset _ _
  have hB_sub : B ⊆ Bzero := by
    dsimp only [B]; split_ifs
    · exact Finset.singleton_subset_iff.mpr hyzero_mem
    · exact Finset.sdiff_subset
  have hB_ne : B.Nonempty := by
    dsimp only [B]; split_ifs
    · exact Finset.singleton_nonempty _
    · exact ⟨xzero, Finset.mem_sdiff.mpr ⟨hxzero_mem, by simp⟩⟩
  let X : Finset V := st.W \ (A ∪ B)
  rcases C.exists_shortest_avoiding (nonempty_if_card_one_erase hxlast_mem) hB_ne
      ((Finset.card_le_card Finset.sdiff_subset).trans st.card_W_le_bound)
      (Finset.disjoint_left.mpr fun _ hv hX ↦
        (Finset.mem_sdiff.mp hX).2 (Finset.mem_union_left _ hv))
      (Finset.disjoint_left.mpr fun _ hv hX ↦
        (Finset.mem_sdiff.mp hX).2 (Finset.mem_union_right _ hv)) with
    ⟨Q₀, ylast, xzero', hylast_A, hxzero'_B, hQ₀, hQ₀X, hQ₀_min⟩
  have hylast_mem : ylast ∈ Blast := hA_sub hylast_A
  have hxzero'_mem : xzero' ∈ Bzero := hB_sub hxzero'_B
  have hxylast : xlast = ylast ↔ Blast.card = 1 := by
    split_ifs at hylast_A with h1
    · simp [Finset.mem_singleton.mp hylast_A, h1]
    · simp [(Finset.mem_erase.mp hylast_A).1.symm, h1]
  have hxyzero' : xzero' = yzero ↔ Bzero.card = 1 := by
    simp only [B] at hxzero'_B; split_ifs at hxzero'_B with h1
    · simp [Finset.mem_singleton.mp hxzero'_B, h1]
    · rcases Finset.mem_sdiff.mp hxzero'_B with ⟨_, hnot⟩
      have hne : xzero' ≠ yzero := fun heq ↦ by
        subst heq
        have hxy0_ne : xzero ≠ yzero := fun h ↦ h1 ((st.hxy_eq ⟨0, by omega⟩).mp h)
        exact hnot (Finset.mem_erase.mpr
          ⟨hxy0_ne.symm, (st.mem_W_iff yzero).mpr (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl⟩))⟩)
      simp [hne, h1]
  have hxzero'_not_int : ∀ r : Fin (m - 1), xzero' ∉ pathInterior (st.R r) := fun r hr ↦ by
    simp only [B] at hxzero'_B; split_ifs at hxzero'_B with h1
    · exact st.hR_int_not_y r ⟨0, by omega⟩ (Finset.mem_singleton.mp hxzero'_B ▸ hr)
    · rcases Finset.mem_sdiff.mp hxzero'_B with ⟨_, hnot⟩
      have hne : xzero' ≠ xzero := fun h ↦ st.hR_int_not_x r ⟨0, by omega⟩ (h ▸ hr)
      exact hnot (Finset.mem_erase.mpr ⟨hne, (st.mem_W_iff xzero').mpr (Or.inr (Or.inr ⟨r, hr⟩))⟩)
  let J : List (Fin m) := (List.finRange (m - 2)).map fun j ↦ st.π ⟨j.val + 1, by omega⟩
  have hJ_nodup : J.Nodup := (List.nodup_finRange (m - 2)).map fun _ _ h ↦ by
    have := congrArg Fin.val (st.π.injective h); simp at this; exact Fin.ext (by omega)
  have hQ₀_int_in_J : ∀ w ∈ pathInterior Q₀, ∃ i ∈ J, w ∈ C.P i := fun w hw ↦ by
    rcases hQ₀_min w hw with ⟨hwA, hwB⟩
    have hwW : w ∉ st.W := fun h ↦ hQ₀X w (pathInterior_subset Q₀ hw)
      (Finset.mem_sdiff.mpr ⟨h, fun hu ↦ (Finset.mem_union.mp hu).elim hwA hwB⟩)
    have hwNotLast : w ∉ Blast := fun hmem ↦ by
      split_ifs at hwA with h1
      · exact hwA (Finset.mem_singleton.mpr (eq_of_mem_of_card_eq_one h1 hmem hxlast_mem))
      · by_cases hwx : w = xlast
        · exact hwW ((st.mem_W_iff w).mpr (Or.inl ⟨Fin.last (m - 1), hwx.symm⟩))
        · exact hwA (Finset.mem_erase.mpr ⟨hwx, hmem⟩)
    have hwNotZero : w ∉ Bzero := fun hmem ↦ by
      simp only [B] at hwB; split_ifs at hwB with h1
      · exact hwB (Finset.mem_singleton.mpr (eq_of_mem_of_card_eq_one h1 hmem hyzero_mem))
      · exact hwB (Finset.mem_sdiff.mpr ⟨hmem, fun h ↦ hwW (Finset.erase_subset _ _ h)⟩)
    rcases C.hP_cover w with ⟨i, hi⟩; let j : Fin m := st.π.symm i
    have hj_mem : w ∈ C.P (st.π j) := by simpa [j] using hi
    have hj_ne0 : j.val ≠ 0 :=
      fun h0 ↦ hwNotZero (by rwa [show j = finZero from Fin.ext h0] at hj_mem)
    have hj_nelast : j.val ≠ m - 1 :=
      fun hl ↦ hwNotLast (by rwa [show j = finLast from Fin.ext hl] at hj_mem)
    have hj_lt : j.val < m - 1 := by have := j.isLt; omega
    have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    exact ⟨st.π ⟨j.val - 1 + 1, by omega⟩,
      List.mem_map.mpr ⟨⟨j.val - 1, by omega⟩, List.mem_finRange _, rfl⟩, by rwa [hjeq]⟩
  have hconn_J : ∀ i ∈ J,
      ((C.H i).toSimpleGraphStrict.induce {x : C.P i | x.1 ∉ X}).Preconnected := fun i hi ↦ by
    rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
    have hjlt := j.isLt; have hm3 : 3 ≤ m := by omega
    apply preconnected_induce_compl_of_conn hm3 (C.hP_nonempty _) (C.hH_loop _)
      (C.hH_symm _) (C.h_conn _)
    have hle := st.card_W_filter_lt ⟨j.val + 1, by omega⟩
    dsimp only at hle
    exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
      (hle.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))) 2))
  rcases shortcut_in_pieces C.P C.hP_disj C.H C.hH_loop C.hH_symm C.hH_le hQ₀ hQ₀X J hJ_nodup
      hconn_J with ⟨Rlast, hRlast, hRlastX, hRlast_out, hRlast_card⟩
  have hRlast_int_loc : ∀ w ∈ pathInterior Rlast,
      ∃ j : Fin (m - 2), w ∈ C.P (st.π ⟨j.val + 1, by omega⟩) := fun w hw ↦ by
    rcases pathInterior_mem_of_shortcut hQ₀ hRlast hRlast_out hQ₀_int_in_J w hw with ⟨i, hiJ, hiP⟩
    rcases List.mem_map.mp hiJ with ⟨j, _, rfl⟩; exact ⟨j, hiP⟩
  have hRlast_int_not_W : ∀ w ∈ pathInterior Rlast, w ∉ st.W := fun w hw hwW ↦ by
    have hwAB : w ∈ A ∪ B := by
      by_contra hnotAB; exact hRlastX w (pathInterior_subset Rlast hw) (Finset.mem_sdiff.mpr ⟨hwW,
        hnotAB⟩)
    rcases hRlast_int_loc w hw with ⟨j, hj⟩
    rcases Finset.mem_union.mp hwAB with hwA | hwB
    · exact Finset.disjoint_left.mp
        (C.disjoint_pi st.π (by dsimp [finLast]; omega : finLast.val ≠ j.val + 1)) (hA_sub hwA) hj
    · exact Finset.disjoint_left.mp
        (C.disjoint_pi st.π (by dsimp [finZero]; omega : finZero.val ≠ j.val + 1)) (hB_sub hwB) hj
  let x : Fin m → V := fun j ↦ if j.val = 0 then xzero' else st.x ⟨j.val, by omega⟩
  let y : Fin m → V := fun j ↦ if hj : j.val < m - 1 then st.y ⟨j.val, hj⟩ else ylast
  let R : Fin m → List V := fun r ↦ if hr : r.val < m - 1 then st.R ⟨r.val, hr⟩ else Rlast
  have hx0 : ∀ j : Fin m, j.val = 0 → x j = xzero' := fun j h ↦ by simp [x, h]
  have hx_pos : ∀ j : Fin m, j.val ≠ 0 → x j = st.x ⟨j.val, by omega⟩ := fun j h ↦ by simp [x, h]
  have hy_lt : ∀ j : Fin m, (hj : j.val < m - 1) → y j = st.y ⟨j.val, hj⟩ :=
    fun j hj ↦ by simp [y, hj]
  have hy_last : ∀ j : Fin m, ¬ j.val < m - 1 → y j = ylast := fun j hj ↦ by simp [y, hj]
  have hR_lt : ∀ r : Fin m, (hr : r.val < m - 1) → R r = st.R ⟨r.val, hr⟩ :=
    fun r hr ↦ by simp [R, hr]
  have hR_last : ∀ r : Fin m, ¬ r.val < m - 1 → R r = Rlast := fun r hr ↦ by simp [R, hr]
  refine ⟨st.π, x, y, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; by_cases h0 : j.val = 0
    · rw [hx0 j h0]; exact (show finZero = j from Fin.ext h0.symm) ▸ hxzero'_mem
    · rw [hx_pos j h0]; exact st.hx_mem ⟨j.val, by omega⟩
  · intro j; by_cases hj : j.val < m - 1
    · rw [hy_lt j hj]; exact st.hy_mem ⟨j.val, hj⟩
    · rw [hy_last j hj]; exact (show finLast =
      j from Fin.ext (by dsimp [finLast]; omega)) ▸ hylast_mem
  · intro j; by_cases h0 : j.val = 0
    · have hj : j.val < m - 1 := by omega
      rw [hx0 j h0, hy_lt j hj, show (⟨j.val, hj⟩ : Fin (m - 1)) = ⟨0, by omega⟩ from Fin.ext h0]
      exact (show finZero = j from Fin.ext h0.symm) ▸ hxyzero'
    · by_cases hj : j.val < m - 1
      · rw [hx_pos j h0, hy_lt j hj]; exact st.hxy_eq ⟨j.val, hj⟩
      · rw [hx_pos j h0, hy_last j hj]
        have hlast : j = finLast := Fin.ext (by dsimp [finLast]; omega)
        rw [congrArg st.x (Fin.ext (by simp only [Fin.val_last]; omega) :
          (⟨j.val, by omega⟩ : Fin (m - 1 + 1)) = Fin.last (m - 1)), hlast]; exact hxylast
  · intro r; by_cases hr : r.val < m - 1
    · have hmod : (r.val + 1) % m = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hR_lt r hr, hy_lt r hr, hx_pos _ (by simp [hmod])]
      rw [show (⟨(r.val + 1) % m, by omega⟩ : Fin (m - 1 + 1)) = (⟨r.val, hr⟩ : Fin (m - 1)).succ
        from Fin.ext (by simp [hmod])]; exact st.hR_path ⟨r.val, hr⟩
    · have hmod0 : (r.val + 1) % m = 0 := by rw [show r.val + 1 = m by omega, Nat.mod_self]
      rw [hR_last r hr, hy_last r hr, hx0 _ (by simp [hmod0])]; exact hRlast
  · intro r₁ r₂ hne; by_cases h1 : r₁.val < m - 1 <;> by_cases h2 : r₂.val < m - 1
    · rw [hR_lt r₁ h1, hR_lt r₂ h2]
      exact st.hR_int_disj (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [hR_lt r₁ h1, hR_last r₂ h2]
      exact fun w hw1 hw2 ↦
        hRlast_int_not_W w hw2 ((st.mem_W_iff w).mpr (Or.inr (Or.inr ⟨⟨r₁.val, h1⟩, hw1⟩)))
    · rw [hR_last r₁ h1, hR_lt r₂ h2]
      exact fun w hw1 hw2 ↦
        hRlast_int_not_W w hw1 ((st.mem_W_iff w).mpr (Or.inr (Or.inr ⟨⟨r₂.val, h2⟩, hw2⟩)))
    · exact absurd (Fin.ext (by omega)) hne
  · intro r j; constructor
    · by_cases hr : r.val < m - 1 <;> by_cases h0 : j.val = 0
      · rw [hR_lt r hr, hx0 j h0]; exact hxzero'_not_int ⟨r.val, hr⟩
      · rw [hR_lt r hr, hx_pos j h0]; exact st.hR_int_not_x ⟨r.val, hr⟩ ⟨j.val, by omega⟩
      · rw [hR_last r hr, hx0 j h0]
        exact hRlast.isDirectedPath.getLast_notMem_pathInterior hRlast.getLast?_eq
      · rw [hR_last r hr, hx_pos j h0]
        exact fun hmem ↦
          hRlast_int_not_W _ hmem ((st.mem_W_iff _).mpr (Or.inl ⟨⟨j.val, by omega⟩, rfl⟩))
    · by_cases hr : r.val < m - 1 <;> by_cases hj : j.val < m - 1
      · rw [hR_lt r hr, hy_lt j hj]; exact st.hR_int_not_y ⟨r.val, hr⟩ ⟨j.val, hj⟩
      · rw [hR_lt r hr, hy_last j hj]; intro hmem
        rcases st.hR_int_loc ⟨r.val, hr⟩ ylast hmem with ⟨l, _, hlmem⟩
        exact Finset.disjoint_left.mp
          (C.disjoint_pi st.π (by dsimp [finLast]; omega : finLast.val ≠ l.val)) hylast_mem hlmem
      · rw [hR_last r hr, hy_lt j hj]
        exact fun hmem ↦
          hRlast_int_not_W _ hmem ((st.mem_W_iff _).mpr (Or.inr (Or.inl ⟨⟨j.val, hj⟩, rfl⟩)))
      · rw [hR_last r hr, hy_last j hj]
        exact hRlast.isDirectedPath.head_notMem_pathInterior hRlast.head?_eq
  · intro j
    let Pj := C.P (st.π j)
    let hitR : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦
      if r.val < m - 1 then j.val < r.val else 1 ≤ j.val ∧ j.val < m - 1
    have hsub :
        (Finset.univ.biUnion fun r : Fin m ↦ ((pathInterior (R r)).filter (· ∈ Pj)).toFinset) ⊆
          hitR.biUnion fun r : Fin m ↦ ((pathInterior (R r)).filter (· ∈ Pj)).toFinset := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨r, _, hwr⟩
      rw [List.mem_toFinset, List.mem_filter] at hwr
      have hwPj : w ∈ Pj := of_decide_eq_true hwr.2
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwr.1, hwr.2⟩)⟩
      by_cases hr : r.val < m - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
        rcases st.hR_int_loc ⟨r.val, hr⟩ w (hR_lt r hr ▸ hwr.1) with ⟨j', hj'r, hj'P⟩
        have heq : j'.val = j.val := by
          by_contra h; exact Finset.disjoint_left.mp (C.disjoint_pi st.π h) hj'P hwPj
        have : j'.val < r.val := hj'r; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
        rcases hRlast_int_loc w (hR_last r hr ▸ hwr.1) with ⟨j', hj'P⟩
        have heq : j'.val + 1 = j.val := by
          by_contra h; exact Finset.disjoint_left.mp (C.disjoint_pi st.π h) hj'P hwPj
        omega
    have hhit_card : hitR.card ≤ m - 2 := by
      by_cases hj0 : j.val = 0
      · have hsub' : hitR ⊆ Finset.univ.filter fun r : Fin m ↦ 0 < r.val ∧ r.val < m - 1 := by
          intro r hr; have h := (Finset.mem_filter.mp hr).2
          split_ifs at h with hrlt
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hrlt⟩
          · omega
        have := card_filter_fin_Ioo m 0 (m - 1) (by omega)
        have := Finset.card_le_card hsub'; omega
      · by_cases hjlast : j.val = m - 1
        · have hemp : hitR = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro r _; split_ifs <;> omega
          simp [hemp]
        · have hsub' : hitR ⊆ Finset.univ.filter fun r : Fin m ↦ j.val < r.val ∧ r.val < m := by
            intro r hr; have h := (Finset.mem_filter.mp hr).2
            split_ifs at h with hrlt
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, r.isLt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, r.isLt⟩
          have := card_filter_fin_Ioo m j.val m le_rfl
          have := Finset.card_le_card hsub'; omega
    have hterm : ∀ r ∈ hitR,
        (((pathInterior (R r)).filter (· ∈ Pj)).toFinset).card ≤ 2 * (C.H (st.π j)).alphaTwo := by
      intro r hr; have hcond := (Finset.mem_filter.mp hr).2
      by_cases hrlt : r.val < m - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrlt h] at hcond; rw [hR_lt r hrlt]
        exact (List.toFinset_card_le _).trans (st.hR_int_card ⟨r.val, hrlt⟩ ⟨j.val, by omega⟩ hcond)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrlt] at hcond; rw [hR_last r hrlt]
        let jf : Fin (m - 2) := ⟨j.val - 1, by omega⟩
        have hmemJ : st.π j ∈ J := List.mem_map.mpr
          ⟨jf, List.mem_finRange _, congrArg st.π (Fin.ext (by dsimp [jf]; omega))⟩
        have hsubl : List.Sublist ((pathInterior Rlast).filter (· ∈ Pj)) (Rlast.filter (· ∈ Pj)) :=
          (pathInterior_sublist Rlast).filter _
        exact ((List.toFinset_card_le _).trans hsubl.length_le).trans (hRlast_card _ hmemJ)
    calc (Finset.univ.biUnion fun r : Fin m ↦
            ((pathInterior (R r)).filter (· ∈ Pj)).toFinset).card
        ≤ (hitR.biUnion fun r : Fin m ↦
            ((pathInterior (R r)).filter (· ∈ Pj)).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ hitR, (((pathInterior (R r)).filter (· ∈ Pj)).toFinset).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ hitR, (2 * (C.H (st.π j)).alphaTwo) := Finset.sum_le_sum hterm
      _ ≤ (m - 2) * (2 * (C.H (st.π j)).alphaTwo) := by simpa using Nat.mul_le_mul_right _ hhit_card
      _ = (2 * m - 4) * (C.H (st.π j)).alphaTwo := by
          rw [show 2 * m - 4 = (m - 2) * 2 by omega, Nat.mul_assoc]

end Linking

/-! ### Main Theorem and Non-Degenerate Witness -/

/-- Jackson's linking lemma for symmetric digraph covers (Jackson 1987, Lemma 5): if a loopless
finite digraph `D` is partitioned into `m ≥ 2` nonempty pieces `P_0, ..., P_{m-1}` carrying
loopless symmetric subdigraphs `H_i ≤ D[P_i]` ordered by nonincreasing $2$-cycle independence
number `α₂(H_i)` with singleton pieces at indices `i ≥ t`, each `H_i` is either complete
symmetric or has vertex strong connectivity strictly exceeding `(2m - 3) * α₂(H_i)`, and `D`
has vertex strong connectivity strictly exceeding the rearrangement bound
`2 * ∑_{i < t} (max(m - 2 - i, 0) * α₂(H_i) + 1) + (m - t)` (truncated natural-number subtraction),
then `D` has a directed Hamiltonian cycle. -/
theorem hasDirectedHamiltonCycle_of_symmetric_cover
    {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless)
    {m t : ℕ} (hm : 2 ≤ m) (ht : t ≤ m)
    (P : Fin m → Finset V)
    (hP_nonempty : ∀ i, (P i).Nonempty)
    (hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hP_cover : ∀ v : V, ∃ i, v ∈ P i)
    (H : ∀ i : Fin m, Digraph (P i))
    (hH_loop : ∀ i, (H i).IsLoopless)
    (hH_symm : ∀ i, (H i).IsSymmetric)
    (hH_le : ∀ i, H i ≤ D.induce (P i : Set V))
    (h_anti : Antitone fun i : Fin m ↦ (H i).alphaTwo)
    (h_sing : ∀ i : Fin m, t ≤ i.val → (P i).card = 1)
    (h_conn : ∀ i : Fin m,
      (H i).toSimpleGraphStrict = ⊤ ∨
        (((2 * m - 3) * (H i).alphaTwo : ℕ) : ℕ∞) <
          TauCeti.vertexStrongConnectivity (H i).AdjHom)
    (h_Dconn :
      ((2 * ∑ i : Fin t,
          ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).alphaTwo + 1) +
          (m - t) : ℕ) : ℕ∞) <
        TauCeti.vertexStrongConnectivity D.AdjHom) :
    D.HasDirectedHamiltonCycle := by
  classical
  let C : SymmetricCover D m t := ⟨hm, ht, P, hP_nonempty, hP_disj, hP_cover, H, hH_loop,
    hH_symm, hH_le, h_anti, h_sing, h_conn, h_Dconn⟩
  rcases linking_exists C (m - 1) (by omega) (by omega) with ⟨st⟩
  rcases linking_close C st with
    ⟨π, x, y, R, hx_mem, hy_mem, hxy_eq, hR_path, hR_disj, hR_not_xy, hU_bound⟩
  let Uset : Fin m → Finset V := fun j ↦
    Finset.univ.biUnion fun r : Fin m ↦ ((pathInterior (R r)).filter (· ∈ P (π j))).toFinset
  let U : ∀ j : Fin m, Finset (P (π j)) := fun j ↦ (P (π j)).attach.filter fun v ↦ v.1 ∈ Uset j
  have hU_card : ∀ j : Fin m, (U j).card ≤ (2 * m - 4) * (H (π j)).alphaTwo := fun j ↦ by
    have heq : (U j).card = (Uset j).card := by
      apply Finset.card_bij (fun v _ ↦ v.1) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩
      rw [List.mem_toFinset, List.mem_filter] at hvr
      exact ⟨⟨v, of_decide_eq_true hvr.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩, rfl⟩
    rw [heq]; exact hU_bound j
  have hQ_ex : ∀ j : Fin m, ∃ Q : List V,
      D.IsDirectedPathFromTo Q (x j) (y j) ∧ ∀ w : V, w ∈ Q ↔ w ∈ P (π j) ∧ w ∉ Uset j :=
    fun j ↦ by
      have hxU : ⟨x j, hx_mem j⟩ ∉ U j := fun hmem ↦ by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hmem).2 with ⟨r, _, hr⟩
        rw [List.mem_toFinset, List.mem_filter] at hr; exact (hR_not_xy r j).1 hr.1
      have hyU : ⟨y j, hy_mem j⟩ ∉ U j := fun hmem ↦ by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hmem).2 with ⟨r, _, hr⟩
        rw [List.mem_toFinset, List.mem_filter] at hr; exact (hR_not_xy r j).2 hr.1
      have hHi_loop : (H (π j)).IsLoopless := (hloop.induce (P (π j) : Set V)).anti (hH_le (π j))
      rcases hamiltonian_segment_of_piece hm hHi_loop (hH_symm (π j)) (hH_le (π j))
          (h_conn (π j)) (U j) (hU_card j) (hx_mem j) (hy_mem j) (hxy_eq j) hxU hyU with
        ⟨Q, hQ, hQmem⟩
      exact ⟨Q, hQ, fun w ↦ by rw [hQmem w]; simp [U]⟩
  choose Q hQ hQmem using hQ_ex
  let seg : Fin m → List V := fun j ↦ Q j ++ pathInterior (R j)
  have hseg_props : ∀ j : Fin m,
      seg j ≠ [] ∧ (seg j).IsChain D.Adj ∧ (seg j).head? = some (x j) ∧
        ∀ hne : seg j ≠ [],
          D.Adj ((seg j).getLast hne) (x ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
    fun j ↦ by
      have hyz_ne : y j ≠ x ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := fun heq ↦ by
        have hne_val : j.val ≠ (j.val + 1) % m := by
          by_cases hlt : j.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show j.val + 1 = m by omega, Nat.mod_self]; omega
        exact Finset.disjoint_left.mp (C.disjoint_pi π hne_val) (hy_mem j) (heq ▸ hx_mem _)
      exact segment_isChain_and_adj (hQ j) (hR_path j) hyz_ne
  have hQ_disj_R : ∀ j r : Fin m, List.Disjoint (Q j) (pathInterior (R r)) :=
    fun j r w hwQ hwR ↦ by
      rcases (hQmem j w).mp hwQ with ⟨hwP, hwNotU⟩
      exact hwNotU (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by simp [hwR, hwP]⟩)
  have hQ_disj_Q : Pairwise fun j₁ j₂ : Fin m ↦ List.Disjoint (Q j₁) (Q j₂) :=
    fun _ _ hne _ hw1 hw2 ↦ Finset.disjoint_left.mp
      (hP_disj fun h ↦ hne (π.injective h)) ((hQmem _ _).mp hw1).1 ((hQmem _ _).mp hw2).1
  have hseg_nodup : ∀ j : Fin m, (seg j).Nodup := fun j ↦
    List.nodup_append.mpr ⟨(hQ j).isDirectedPath.nodup,
      (hR_path j).isDirectedPath.nodup.sublist (pathInterior_sublist _),
      fun _ ha _ hb heq ↦ hQ_disj_R j j ha (heq ▸ hb)⟩
  have hseg_disj : Pairwise fun j₁ j₂ : Fin m ↦ List.Disjoint (seg j₁) (seg j₂) := by
    intro j₁ j₂ hne w hw1 hw2
    rcases List.mem_append.mp hw1 with h1 | h1 <;> rcases List.mem_append.mp hw2 with h2 | h2
    · exact hQ_disj_Q hne h1 h2
    · exact hQ_disj_R j₁ j₂ h1 h2
    · exact hQ_disj_R j₂ j₁ h2 h1
    · exact hR_disj hne h1 h2
  let cyc : List V := (List.finRange m).flatMap seg
  have hcyc : D.IsDirectedCycle cyc :=
    isDirectedCycle_flatMap_segments (by omega) seg x (fun j ↦ (hseg_props j).1)
      (fun j ↦ (hseg_props j).2.1) (fun j ↦ (hseg_props j).2.2.1)
      (fun j ↦ (hseg_props j).2.2.2 (hseg_props j).1) hseg_nodup hseg_disj
  have hcyc_all : ∀ v : V, v ∈ cyc := fun v ↦ by
    rcases hP_cover v with ⟨i, hi⟩; let j : Fin m := π.symm i
    have hvP : v ∈ P (π j) := by simpa [j] using hi
    by_cases hvU : v ∈ Uset j
    · rcases Finset.mem_biUnion.mp hvU with ⟨r, _, hvr⟩
      rw [List.mem_toFinset, List.mem_filter] at hvr
      exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_append_right _ hvr.1⟩
    · exact List.mem_flatMap.mpr
        ⟨j, List.mem_finRange j, List.mem_append_left _ ((hQmem j v).mpr ⟨hvP, hvU⟩)⟩
  have hcyc_len : cyc.length = Fintype.card V := by
    have huniv : cyc.toFinset = Finset.univ := by ext v; simp [hcyc_all v]
    rw [← List.toFinset_card_of_nodup hcyc.nodup, huniv, Finset.card_univ]
  exact hcyc.hasDirectedHamiltonCycle_of_length_eq_card hcyc_len

/-- Non-degenerate concrete witness on `Fin 6`: partitioning the loopless complete digraph on
`Fin 6` into two $3$-vertex complete symmetric pieces satisfies all hypotheses of
`Digraph.hasDirectedHamiltonCycle_of_symmetric_cover` and yields a directed Hamiltonian cycle. -/
theorem hasDirectedHamiltonCycle_of_symmetric_cover_fin6_witness :
    ((⊤ : Digraph (Fin 6)).loopless).HasDirectedHamiltonCycle := by
  let D : Digraph (Fin 6) := (⊤ : Digraph (Fin 6)).loopless
  let P : Fin 2 → Finset (Fin 6) := fun i ↦ if i = 0 then {0, 1, 2} else {3, 4, 5}
  let H : ∀ i : Fin 2, Digraph (P i) := fun i ↦ (⊤ : SimpleGraph (P i)).toDigraph
  have hD_eq : D = (⊤ : SimpleGraph (Fin 6)).toDigraph :=
    (SimpleGraph.toDigraph_top_eq_loopless_top (V := Fin 6)).symm
  have hα : ∀ i : Fin 2, (H i).alphaTwo = 1 := fun i ↦ by
    have : Nonempty (P i) := by fin_cases i <;> [exact ⟨⟨0, by simp [P]⟩⟩; exact ⟨⟨3, by simp [P]⟩⟩]
    have hge : 1 ≤ (H i).alphaTwo := alphaTwo_pos (H i)
    have hle : (H i).alphaTwo ≤ 1 := by
      rw [alphaTwo_toDigraph]
      rcases SimpleGraph.exists_isNIndepSet_indepNum (G := (⊤ : SimpleGraph (P i))) with ⟨s, hs⟩
      rw [← hs.card_eq]
      exact Finset.card_le_one.mpr fun _ ha _ hb ↦ by_contra fun hne ↦ hs.isIndepSet ha hb hne hne
    omega
  refine hasDirectedHamiltonCycle_of_symmetric_cover (D := D) (m := 2) (t := 2)
      (isLoopless_loopless _) le_rfl le_rfl P ?_ ?_ ?_ H
      (fun _ ↦ SimpleGraph.isLoopless_toDigraph _)
      (fun _ ↦ SimpleGraph.isSymmetric_toDigraph _) ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [P]
  · intro i j hne; fin_cases i <;> fin_cases j <;> simp_all [P]
  · intro v; fin_cases v <;>
      [exact ⟨0, by simp [P]⟩; exact ⟨0, by simp [P]⟩; exact ⟨0, by simp [P]⟩;
       exact ⟨1, by simp [P]⟩; exact ⟨1, by simp [P]⟩; exact ⟨1, by simp [P]⟩]
  · intro i u v huv
    rw [induce_adj, hD_eq, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    exact fun h ↦ huv (Subtype.ext h)
  · intro _ _ _; simp [hα]
  · intro i hi; omega
  · intro _; exact Or.inl (SimpleGraph.toSimpleGraphStrict_toDigraph _)
  · rw [hD_eq, SimpleGraph.vertexStrongConnectivity_toDigraph, SimpleGraph.vertexConnectivity_top]
    simp only [tsub_self, zero_tsub, Fin.eta, zero_mul, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.reduceMul, add_zero,
      Nat.cast_ofNat, ENat.card_eq_coe_fintype_card]
    decide

end Digraph
