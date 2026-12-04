module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Odd-Length Paths Between High-Degree Vertices in Regular Pairs

Self-contained proof of Benevides–Łuczak–Scott–Skokan–White (2012, Lemma 2.2) for `ε`-uniform
bipartite pairs, together with a bipartite DFS long-path lemma, complete-bipartite base cases,
and a sharpness counterexample for unmatched part-size degree scaling.

## Main declarations

* `SimpleGraph.exists_between_isPath_of_forall_edge_asymm`,
  `SimpleGraph.exists_bipartite_isPath_of_forall_edge`,
  `SimpleGraph.exists_bipartite_isPath_length_two_mul_add_one_asymm`,
  `SimpleGraph.exists_bipartite_isPath_length_two_mul_add_one`: bipartite DFS long-path lemmas.
* `SimpleGraph.forall_adj_of_edgeDensity_eq_one`,
  `SimpleGraph.forall_adj_of_isUniform_of_mul_lt_one`,
  `SimpleGraph.exists_walk_isPath_length_two_mul_add_one_of_forall_adj`,
  `SimpleGraph.exists_walk_isPath_length_two_mul_add_one_of_edgeDensity_eq_one`,
  `SimpleGraph.isUniform_completeBipartite_witness`: complete-bipartite base cases and witness.
* `SimpleGraph.IsUniform.exists_walk_isPath_length_two_mul_add_one_of_le`,
  `SimpleGraph.IsUniform.exists_walk_isPath_length_two_mul_add_one`: BLSSW Lemma 2.2.
* `SimpleGraph.exists_isUniform_not_nonempty_walk_of_le_card`,
  `SimpleGraph.not_exists_walk_isPath_of_le_card_of_deg_m`: sharpness counterexamples.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Bipartite DFS Long Path Lemma -/

section BipartiteDfs

private lemma countP_add_countP_eq_length {V : Type*} [DecidableEq V] {A B : Finset V}
    (hAB : Disjoint A B) :
    ∀ (l : List V), (∀ v ∈ l, v ∈ A ∪ B) → l.countP (· ∈ A) + l.countP (· ∈ B) = l.length
  | [], _ => rfl
  | x :: xs, hx => by
    have ih := countP_add_countP_eq_length hAB xs fun v hv ↦ hx v (List.mem_cons_of_mem x hv)
    rcases mem_union.1 (hx x List.mem_cons_self) with hxA | hxB
    · have hxB := Finset.disjoint_left.1 hAB hxA; simp [hxA, hxB]; omega
    · have hxA := Finset.disjoint_right.1 hAB hxB; simp [hxA, hxB]; omega

private lemma alternating_countP_between {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) :
    ∀ (l : List V) (hne : l ≠ []),
      l.IsChain (G.between (A : Set V) (B : Set V)).Adj → (∀ v ∈ l, v ∈ A ∪ B) →
      (l.head hne ∈ A → (l.getLast hne ∈ B ∧ l.countP (· ∈ A) = l.countP (· ∈ B)) ∨
        (l.getLast hne ∈ A ∧ l.countP (· ∈ A) = l.countP (· ∈ B) + 1)) ∧
      (l.head hne ∈ B → (l.getLast hne ∈ A ∧ l.countP (· ∈ B) = l.countP (· ∈ A)) ∨
        (l.getLast hne ∈ B ∧ l.countP (· ∈ B) = l.countP (· ∈ A) + 1))
  | [], hne, _, _ => (hne rfl).elim
  | [x], _, _, _ => by
    constructor <;> intro hh <;> simp only [List.head_cons] at hh
    · exact Or.inr ⟨hh, by simp [hh, Finset.disjoint_left.1 hAB hh]⟩
    · exact Or.inr ⟨hh, by simp [hh, Finset.disjoint_right.1 hAB hh]⟩
  | x :: y :: t, _, hc, hx => by
    have ih := alternating_countP_between hAB (y :: t) (List.cons_ne_nil y t) hc.of_cons
      fun v hv ↦ hx v (List.mem_cons_of_mem x hv)
    have hlast := List.getLast_cons (a := x) (List.cons_ne_nil y t)
    rcases (between_adj.1 hc.rel).2 with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · rw [Finset.mem_coe] at hxA hyB; have hxnB := Finset.disjoint_left.1 hAB hxA
      constructor <;> intro hh
      · rcases ih.2 hyB with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
          [exact Or.inr ⟨hlast.symm ▸ hl, by simp [hxA, hxnB]; omega⟩;
            exact Or.inl ⟨hlast.symm ▸ hl, by simp [hxA, hxnB]; omega⟩]
      · exact (hxnB hh).elim
    · rw [Finset.mem_coe] at hxB hyA; have hxnA := Finset.disjoint_right.1 hAB hxB
      constructor <;> intro hh
      · exact (hxnA hh).elim
      · rcases ih.1 hyA with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
          [exact Or.inr ⟨hlast.symm ▸ hl, by simp [hxB, hxnA]; omega⟩;
            exact Or.inl ⟨hlast.symm ▸ hl, by simp [hxB, hxnA]; omega⟩]

private lemma walk_ofSupport_between {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {A B : Finset V} (l : List V) (hne : l ≠ []) (hnd : l.Nodup)
    (hc : l.IsChain (G.between (A : Set V) (B : Set V)).Adj) (hmem : ∀ v ∈ l, v ∈ A ∪ B)
    (ha : l.head hne ∈ A) (hb : l.getLast hne ∈ B) {k : ℕ} (hk : k + 1 ≤ l.length) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ P : (G.between (A : Set V) (B : Set V)).Walk a b,
      P.IsPath ∧ (∀ v ∈ P.support, v ∈ A ∪ B) ∧ k ≤ P.length :=
  ⟨l.head hne, ha, l.getLast hne, hb, Walk.ofSupport l hne hc,
    by rw [Walk.isPath_def, Walk.support_ofSupport]; exact hnd,
    fun v hv ↦ by rw [Walk.support_ofSupport] at hv; exact hmem v hv,
    by rw [Walk.length_ofSupport]; omega⟩

private lemma extract_between_walk_of_chain {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) (l : List V) (hnd : l.Nodup)
    (hc : l.IsChain (G.between (A : Set V) (B : Set V)).Adj) (hmem : ∀ v ∈ l, v ∈ A ∪ B)
    {d₀ : ℕ} (hcnt : d₀ + 2 ≤ l.countP (· ∈ A) ∨ d₀ + 2 ≤ l.countP (· ∈ B)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ P : (G.between (A : Set V) (B : Set V)).Walk a b,
      P.IsPath ∧ (∀ v ∈ P.support, v ∈ A ∪ B) ∧ 2 * d₀ + 1 ≤ P.length := by
  have hlen_sum := countP_add_countP_eq_length hAB l hmem
  have hne : l ≠ [] := fun h ↦ by subst h; simp at hcnt
  have halt := alternating_countP_between hAB l hne hc hmem
  rcases mem_union.1 (hmem (l.head hne) (List.head_mem hne)) with hheadA | hheadB
  · rcases halt.1 hheadA with ⟨hlastB, _⟩ | ⟨hlastA, _⟩
    · exact walk_ofSupport_between l hne hnd hc hmem hheadA hlastB (by omega)
    · have hlen : 2 * d₀ + 3 ≤ l.length := by omega
      match l with
      | [_] => simp at hlen
      | x :: y :: t =>
        exact walk_ofSupport_between (y :: t).reverse (by simp) (List.nodup_reverse.2 hnd.of_cons)
          (List.isChain_reverse.2 (hc.of_cons.imp fun _ _ h ↦ h.symm))
          (fun v hv ↦ hmem v (List.mem_cons_of_mem x (List.mem_reverse.1 hv)))
          (by rw [List.head_reverse]; simpa using hlastA)
          (by rw [List.getLast_reverse]
              exact ((between_adj.1 hc.rel).2).elim And.right
                (fun h ↦ (Finset.disjoint_left.1 hAB (by simpa using hheadA) h.1).elim))
          (by simp at hlen ⊢; omega)
  · rcases halt.2 hheadB with ⟨hlastA, _⟩ | ⟨hlastB, _⟩
    · exact walk_ofSupport_between l.reverse (by simp [hne]) (List.nodup_reverse.2 hnd)
        (List.isChain_reverse.2 (hc.imp fun _ _ h ↦ h.symm))
        (fun v hv ↦ hmem v (List.mem_reverse.1 hv)) (by rw [List.head_reverse]; exact hlastA)
        (by rw [List.getLast_reverse]; exact hheadB) (by simp; omega)
    · have hlen : 2 * d₀ + 3 ≤ l.length := by omega
      match l with
      | [_] => simp at hlen
      | x :: y :: t =>
        exact walk_ofSupport_between (y :: t) (List.cons_ne_nil y t) hnd.of_cons hc.of_cons
          (fun v hv ↦ hmem v (List.mem_cons_of_mem x hv))
          (((between_adj.1 hc.rel).2).elim
            (fun h ↦ (Finset.disjoint_right.1 hAB (by simpa using hheadB) h.1).elim) And.right)
          (by simpa using hlastB) (by simp at hlen ⊢; omega)

private def DfsInv {V : Type*} (G : SimpleGraph V) (A B : Finset V) [DecidableEq V]
    (U : Finset V) (P : List V) (W : Finset V) : Prop :=
  U ∪ P.toFinset ∪ W = A ∪ B ∧ Disjoint U P.toFinset ∧ Disjoint U W ∧
  Disjoint P.toFinset W ∧ P.Nodup ∧ P.IsChain (G.between (A : Set V) (B : Set V)).Adj ∧
  ∀ u ∈ U, ∀ w ∈ W, ¬ (G.between (A : Set V) (B : Set V)).Adj u w

private lemma dfsInv_pop_aux {V : Type*} {G : SimpleGraph V} [DecidableEq V] {A B U W : Finset V}
    {x : V} {t : List V} (hinv : DfsInv G A B U (x :: t) W)
    (hxW : ∀ w ∈ W, ¬ (G.between (A : Set V) (B : Set V)).Adj x w) :
    DfsInv G A B (insert x U) t W := by
  rcases hinv with ⟨hun, hdUP, hdUW, hdPW, hnd, hc, hno⟩
  have hxP : x ∈ (x :: t).toFinset := by simp
  have ht_eq : t.toFinset = (x :: t).toFinset.erase x := by
    ext v; simp only [List.mem_toFinset, mem_erase, List.mem_cons]
    exact ⟨fun hv ↦ ⟨fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ hv), Or.inr hv⟩,
      fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩
  refine ⟨?_, ?_, ?_, ?_, (List.nodup_cons.1 hnd).2, hc.of_cons, fun u hu w hw ↦ ?_⟩
  · rw [ht_eq, ← hun]; ext v; by_cases hv : v = x <;> simp [hv]
  · rw [ht_eq, disjoint_insert_left]; exact ⟨notMem_erase _ _, hdUP.mono_right (erase_subset _ _)⟩
  · exact disjoint_insert_left.2 ⟨Finset.disjoint_left.1 hdPW hxP, hdUW⟩
  · rw [ht_eq]; exact hdPW.mono_left (erase_subset _ _)
  · rcases mem_insert.1 hu with rfl | huU <;> [exact hxW w hw; exact hno u huU w hw]

private lemma card_insert_disjoint_inter {V : Type*} [DecidableEq V] {U S T : Finset V} {x : V}
    (hxU : x ∉ U) (hxS : x ∈ S) (hST : Disjoint S T) :
    #(insert x U ∩ S) = #(U ∩ S) + 1 ∧ #(insert x U ∩ T) = #(U ∩ T) := by
  have hxT := Finset.disjoint_left.1 hST hxS
  have heqS : insert x U ∩ S = insert x (U ∩ S) := by
    ext v; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hxS⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
  have heqT : insert x U ∩ T = U ∩ T := by
    ext v; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ hxT (h ▸ h2)), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
  exact ⟨by rw [heqS, card_insert_of_notMem (fun h ↦ hxU (mem_inter.1 h).1)], by rw [heqT]⟩

private lemma exists_dfs_stop {V : Type*} {G : SimpleGraph V} [DecidableEq V] {A B : Finset V}
    (hAB : Disjoint A B) {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ #A) :
    ∀ n : ℕ, ∀ U P W, DfsInv G A B U P W → 2 * #W + P.length = n →
      #(U ∩ A) < r₁ → #(U ∩ B) < r₂ → ∃ U' P' W', DfsInv G A B U' P' W' ∧
        ((#(U' ∩ A) = r₁ ∧ #(U' ∩ B) < r₂) ∨ (#(U' ∩ B) = r₂ ∧ #(U' ∩ A) < r₁)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U P W hinv hn hUA hUB; rcases hinv with ⟨hun, hdUP, hdUW, hdPW, hnd, hc, hno⟩
    have hinv' : DfsInv G A B U P W := ⟨hun, hdUP, hdUW, hdPW, hnd, hc, hno⟩
    cases P with
    | nil =>
      obtain ⟨w, hwW⟩ : W.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hW0; subst hW0
        simp only [List.toFinset_nil, union_empty] at hun
        have : #A ≤ #(U ∩ A) := by rw [inter_eq_right.2 (hun ▸ subset_union_left)]
        omega
      have hinv1 : DfsInv G A B U [w] (W.erase w) := by
        refine ⟨?_, ?_, hdUW.mono_right (erase_subset _ _), by simp, by simp, .singleton w,
          fun u hu z hz ↦ hno u hu z (mem_of_mem_erase hz)⟩
        · rw [← hun]; ext v; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            mem_union, mem_singleton, mem_erase]; by_cases hv : v = w <;> simp [hv, hwW]
        · simp [Finset.disjoint_right.1 hdUW hwW]
      have hWpos := Finset.card_pos.2 ⟨w, hwW⟩
      exact ih _ (by simp only [card_erase_of_mem hwW, List.length_singleton, List.length_nil,
        add_zero] at hn ⊢; omega) U [w] (W.erase w) hinv1 rfl hUA hUB
    | cons x t =>
      classical
      by_cases hex : ∃ w ∈ W, (G.between (A : Set V) (B : Set V)).Adj x w
      · obtain ⟨w, hwW, hadj⟩ := hex
        have hwPt : w ∉ x :: t := by simpa using Finset.disjoint_right.1 hdPW hwW
        have hinv1 : DfsInv G A B U (w :: x :: t) (W.erase w) := by
          refine ⟨?_, ?_, hdUW.mono_right (erase_subset _ _), ?_, List.nodup_cons.2 ⟨hwPt, hnd⟩,
            .cons_cons hadj.symm hc, fun u hu z hz ↦ hno u hu z (mem_of_mem_erase hz)⟩
          · rw [← hun]; ext v; simp only [List.toFinset_cons, mem_union, mem_insert, mem_erase]
            by_cases hv : v = w <;> simp [hv, hwW]
          · rw [List.toFinset_cons, disjoint_insert_right]
            exact ⟨Finset.disjoint_right.1 hdUW hwW, hdUP⟩
          · rw [List.toFinset_cons, disjoint_insert_left]
            exact ⟨notMem_erase _ _, hdPW.mono_right (erase_subset _ _)⟩
        have hWpos := Finset.card_pos.2 ⟨w, hwW⟩
        exact ih _ (by simp only [card_erase_of_mem hwW, List.length_cons] at hn ⊢; omega)
          U (w :: x :: t) (W.erase w) hinv1 rfl hUA hUB
      · push Not at hex; have hinv1 := dfsInv_pop_aux hinv' hex
        have hxAB : x ∈ A ∪ B := hun ▸ mem_union_left _ (mem_union_right _ (by simp))
        have hxU : x ∉ U := Finset.disjoint_right.1 hdUP (by simp)
        have hlt : 2 * #W + t.length < n := by simp only [List.length_cons] at hn; omega
        rcases mem_union.1 hxAB with hxA | hxB
        · obtain ⟨hA, hB⟩ := card_insert_disjoint_inter hxU hxA hAB
          by_cases hstop : #(insert x U ∩ A) = r₁
          · exact ⟨insert x U, t, W, hinv1, Or.inl ⟨hstop, hB ▸ hUB⟩⟩
          · exact ih _ hlt (insert x U) t W hinv1 rfl (by omega) (hB ▸ hUB)
        · obtain ⟨hB, hA⟩ := card_insert_disjoint_inter hxU hxB hAB.symm
          by_cases hstop : #(insert x U ∩ B) = r₂
          · exact ⟨insert x U, t, W, hinv1, Or.inr ⟨hstop, hA ▸ hUA⟩⟩
          · exact ih _ hlt (insert x U) t W hinv1 rfl (hA ▸ hUA) (by omega)

private lemma card_inter_partition_add {V : Type*} [DecidableEq V] {U P W A B S : Finset V}
    (hS : S ⊆ A ∪ B) (hun : U ∪ P ∪ W = A ∪ B)
    (hdUP : Disjoint U P) (hdUW : Disjoint U W) (hdPW : Disjoint P W) :
    #(U ∩ S) + #(P ∩ S) + #(W ∩ S) = #S := by
  have hunS : (U ∩ S) ∪ (P ∩ S) ∪ (W ∩ S) = S := by
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, hun, inter_eq_right.2 hS]
  have hd1 := hdUP.mono (inter_subset_left : U ∩ S ⊆ U) (inter_subset_left : P ∩ S ⊆ P)
  have hd2 := disjoint_union_left.2 ⟨hdUW.mono (inter_subset_left : U ∩ S ⊆ U)
    (inter_subset_left : W ∩ S ⊆ W), hdPW.mono (inter_subset_left : P ∩ S ⊆ P)
    (inter_subset_left : W ∩ S ⊆ W)⟩
  conv_rhs => rw [← hunS]
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]

/-- **Asymmetric bipartite DFS long-path lemma (in `G.between A B`)**. -/
theorem exists_between_isPath_of_forall_edge_asymm {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hm₁ : 2 * r₁ ≤ #A) (hm₂ : 2 * r₂ ≤ #B)
    (hedge : ∀ A' ⊆ A, ∀ B' ⊆ B, r₁ ≤ #A' → r₂ ≤ #B' → ∃ a ∈ A', ∃ b ∈ B', G.Adj a b) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ P : (G.between (A : Set V) (B : Set V)).Walk a b,
      P.IsPath ∧ (∀ v ∈ P.support, v ∈ A ∪ B) ∧
      2 * min (#A - 2 * r₁) (#B - 2 * r₂) + 1 ≤ P.length := by
  have hinit : DfsInv G A B ∅ [] (A ∪ B) :=
    ⟨by simp, disjoint_empty_left _, disjoint_empty_left _, disjoint_empty_left _,
      by simp, .nil, by simp⟩
  obtain ⟨U, P, W, hinv, hstop⟩ := exists_dfs_stop hAB (r₁ := r₁) (r₂ := r₂) (by omega)
    (2 * #(A ∪ B)) ∅ [] (A ∪ B) hinit rfl (by simp; omega) (by simp; omega)
  rcases hinv with ⟨hun, hdUP, hdUW, hdPW, hnd, hc, hno⟩
  have hcnt : min (#A - 2 * r₁) (#B - 2 * r₂) + 2 ≤ P.countP (· ∈ A) ∨
      min (#A - 2 * r₁) (#B - 2 * r₂) + 2 ≤ P.countP (· ∈ B) := by
    rcases hstop with ⟨hUA, hUB⟩ | ⟨hUB, hUA⟩
    · right; have hWB : #(W ∩ B) < r₂ := by
        by_contra! hge
        obtain ⟨a, ha, b, hb, hadj⟩ :=
          hedge (U ∩ A) inter_subset_right (W ∩ B) inter_subset_right (by omega) hge
        exact hno a (mem_inter.1 ha).1 b (mem_inter.1 hb).1
          (between_adj.2 ⟨hadj, Or.inl ⟨(mem_inter.1 ha).2, (mem_inter.1 hb).2⟩⟩)
      have hsumB := card_inter_partition_add subset_union_right hun hdUP hdUW hdPW
      have hP_eq : P.countP (· ∈ B) = #(P.toFinset ∩ B) := by rw [← hnd.card_eq_countP]; congr 1
      rw [hP_eq]; omega
    · left; have hWA : #(W ∩ A) < r₁ := by
        by_contra! hge
        obtain ⟨a, ha, b, hb, hadj⟩ :=
          hedge (W ∩ A) inter_subset_right (U ∩ B) inter_subset_right hge (by omega)
        exact hno b (mem_inter.1 hb).1 a (mem_inter.1 ha).1
          (between_adj.2 ⟨hadj.symm, Or.inr ⟨(mem_inter.1 hb).2, (mem_inter.1 ha).2⟩⟩)
      have hsumA := card_inter_partition_add subset_union_left hun hdUP hdUW hdPW
      have hP_eq : P.countP (· ∈ A) = #(P.toFinset ∩ A) := by rw [← hnd.card_eq_countP]; congr 1
      rw [hP_eq]; omega
  exact extract_between_walk_of_chain hAB P hnd hc
    (fun v hv ↦ hun ▸ mem_union_left _ (mem_union_right _ (List.mem_toFinset.2 hv))) hcnt

private lemma getVert_mem_between {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hAB : Disjoint A B) {a b : V} (ha : a ∈ A)
    (P : (G.between (A : Set V) (B : Set V)).Walk a b) :
    ∀ k ≤ P.length, (Even k → P.getVert k ∈ A) ∧ (Odd k → P.getVert k ∈ B) := by
  intro k; induction k with
  | zero => intro _; exact ⟨fun _ ↦ by simpa using ha, fun h ↦ by simp at h⟩
  | succ k ih =>
    intro hk; have hk' := ih (Nat.le_of_succ_le hk)
    have hadj := (between_adj.1 (P.adj_getVert_succ hk)).2
    constructor <;> intro hpar
    · rcases hadj with ⟨hkA, _⟩ | ⟨_, hk1A⟩
      · exact ((Finset.disjoint_right.1 hAB (hk'.2 (by simpa [Nat.even_add_one] using hpar)))
          hkA).elim
      · exact hk1A
    · rcases hadj with ⟨_, hk1B⟩ | ⟨hkB, _⟩
      · exact hk1B
      · exact ((Finset.disjoint_left.1 hAB (hk'.1 (by simpa [Nat.odd_add_one] using hpar)))
          hkB).elim

/-- **Asymmetric bipartite odd-length path extraction**. -/
theorem exists_bipartite_isPath_length_two_mul_add_one_asymm {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {A B : Finset V} (hAB : Disjoint A B) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hm₁ : 2 * r₁ ≤ #A + 1) (hm₂ : 2 * r₂ ≤ #B + 1)
    (hedge : ∀ A' ⊆ A, ∀ B' ⊆ B, r₁ ≤ #A' → r₂ ≤ #B' → ∃ a ∈ A', ∃ b ∈ B', G.Adj a b)
    {j : ℕ} (hj : j ≤ min (#A - 2 * r₁) (#B - 2 * r₂)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ Q : G.Walk a b, Q.IsPath ∧ (∀ v ∈ Q.support, v ∈ A ∪ B) ∧
      Q.length = 2 * j + 1 := by
  by_cases h2r : 2 * r₁ ≤ #A ∧ 2 * r₂ ≤ #B
  · obtain ⟨a, ha, b, hb, P, hP, hsupp, hlen⟩ :=
      exists_between_isPath_of_forall_edge_asymm hAB hr₁ hr₂ h2r.1 h2r.2 hedge
    have h2j : 2 * j + 1 ≤ P.length :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hj) 1).trans hlen
    exact ⟨a, ha, P.getVert (2 * j + 1),
      (getVert_mem_between hAB ha P (2 * j + 1) h2j).2 ⟨j, rfl⟩,
      (P.take (2 * j + 1)).mapLe between_le,
      by rw [Walk.isPath_def, Walk.support_mapLe_eq_support]; exact (hP.take _).support_nodup,
      fun v hv ↦ by
        rw [Walk.support_mapLe_eq_support] at hv
        exact hsupp v ((P.isSubwalk_take _).support_subset hv),
      by rw [Walk.length_mapLe, Walk.take_length, min_eq_left h2j]⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    obtain ⟨a, ha, b, hb, hadj⟩ := hedge A Subset.rfl B Subset.rfl (by omega) (by omega)
    refine ⟨a, ha, b, hb, hadj.toWalk, hadj.isPath_toWalk, fun v hv ↦ ?_, by simp⟩
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [ha, hb]

/-- **Bipartite DFS odd-length path extraction**. -/
theorem exists_bipartite_isPath_length_two_mul_add_one {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {A B : Finset V} (hAB : Disjoint A B) {m' r : ℕ} (hmA : #A = m')
    (hmB : #B = m') (hr : 1 ≤ r) (hrm : 2 * r ≤ m' + 1)
    (hedge : ∀ A' ⊆ A, ∀ B' ⊆ B, r ≤ #A' → r ≤ #B' → ∃ a ∈ A', ∃ b ∈ B', G.Adj a b)
    {j : ℕ} (hj : j ≤ m' - 2 * r) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ Q : G.Walk a b, Q.IsPath ∧ (∀ v ∈ Q.support, v ∈ A ∪ B) ∧
      Q.length = 2 * j + 1 :=
  exists_bipartite_isPath_length_two_mul_add_one_asymm hAB hr hr (hmA.symm ▸ hrm)
    (hmB.symm ▸ hrm) hedge (by simpa [hmA, hmB] using hj)

/-- **Bipartite DFS long-path lemma**. -/
theorem exists_bipartite_isPath_of_forall_edge {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) {m' r : ℕ} (hmA : #A = m') (hmB : #B = m')
    (hr : 1 ≤ r) (hrm : 2 * r ≤ m' + 1)
    (hedge : ∀ A' ⊆ A, ∀ B' ⊆ B, r ≤ #A' → r ≤ #B' → ∃ a ∈ A', ∃ b ∈ B', G.Adj a b) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ P : G.Walk a b, P.IsPath ∧ (∀ v ∈ P.support, v ∈ A ∪ B) ∧
      2 * (m' - 2 * r) + 1 ≤ P.length := by
  obtain ⟨a, ha, b, hb, Q, hQ, hsupp, hlen⟩ :=
    exists_bipartite_isPath_length_two_mul_add_one hAB hmA hmB hr hrm hedge le_rfl
  exact ⟨a, ha, b, hb, Q, hQ, hsupp, hlen.ge⟩

end BipartiteDfs

/-! ### Section 2: Complete Bipartite Base Cases and Joint Non-Vacuity Witness -/

section BaseCases

/-- If `G.edgeDensity V₁ V₂ = 1`, then every vertex of `V₁` is adjacent to every vertex of `V₂`. -/
theorem forall_adj_of_edgeDensity_eq_one {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (hd : G.edgeDensity V₁ V₂ = 1) : ∀ a ∈ V₁, ∀ b ∈ V₂, G.Adj a b := by
  have hcard : #(G.interedges V₁ V₂) = #(V₁ ×ˢ V₂) := by
    rw [card_product]; have hq := G.card_mul_card_mul_edgeDensity V₁ V₂
    rw [hd, mul_one] at hq; exact_mod_cast hq.symm
  have hinter : G.interedges V₁ V₂ = V₁ ×ˢ V₂ :=
    eq_of_subset_of_card_le (filter_subset _ _) hcard.ge
  intro a ha b hb; exact (G.mk_mem_interedges_iff.1 (hinter ▸ mem_product.2 ⟨ha, hb⟩)).2.2

/-- If `(V₁, V₂)` is `ε`-uniform with `(#V₁ : ℝ) * ε < 1`, `(#V₂ : ℝ) * ε < 1`, and
`ε ≤ G.edgeDensity V₁ V₂`, then every vertex of `V₁` is adjacent to every vertex of `V₂`. -/
theorem forall_adj_of_isUniform_of_mul_lt_one {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} {ε : ℝ} (hunif : G.IsUniform ε V₁ V₂) (h₁ : (#V₁ : ℝ) * ε < 1)
    (h₂ : (#V₂ : ℝ) * ε < 1) (hd : ε ≤ (G.edgeDensity V₁ V₂ : ℝ)) :
    ∀ a ∈ V₁, ∀ b ∈ V₂, G.Adj a b := by
  intro a ha b hb
  have hlt := hunif (singleton_subset_iff.2 ha) (singleton_subset_iff.2 hb)
    (by simpa using h₁.le) (by simpa using h₂.le)
  rw [abs_sub_lt_iff] at hlt
  have hpos : (0 : ℝ) < (G.edgeDensity {a} {b} : ℝ) := by linarith
  have hne : #(G.interedges {a} {b}) ≠ 0 := fun h0 ↦ by simp [edgeDensity_def, h0] at hpos
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
  rw [mem_interedges_iff, mem_singleton, mem_singleton] at hxy
  rcases hxy with ⟨rfl, rfl, hadj⟩; exact hadj

/-- **Complete-bipartite base case**. -/
theorem exists_walk_isPath_length_two_mul_add_one_of_forall_adj {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] :
    ∀ (l : ℕ) {V₁ V₂ : Finset V} {v₁ v₂ : V},
      Disjoint V₁ V₂ → v₁ ∈ V₁ → v₂ ∈ V₂ → l + 1 ≤ #V₁ → l + 1 ≤ #V₂ →
      (∀ a ∈ V₁, ∀ b ∈ V₂, G.Adj a b) →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂
  | 0, _, _, v₁, v₂, _, hv₁, hv₂, _, _, hadj => by
    refine ⟨(hadj v₁ hv₁ v₂ hv₂).toWalk, (hadj v₁ hv₁ v₂ hv₂).isPath_toWalk, rfl, fun w hw ↦ ?_⟩
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hv₁, hv₂]
  | l + 1, V₁, V₂, v₁, v₂, hdisj, hv₁, hv₂, hm₁, hm₂, hadj => by
    obtain ⟨a', ha'⟩ : (V₁.erase v₁).Nonempty := by
      rw [← Finset.card_pos, card_erase_of_mem hv₁]; omega
    obtain ⟨b', hb'⟩ : (V₂.erase v₂).Nonempty := by
      rw [← Finset.card_pos, card_erase_of_mem hv₂]; omega
    obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_walk_isPath_length_two_mul_add_one_of_forall_adj l
      (hdisj.mono (erase_subset _ _) (erase_subset _ _)) ha' hb'
      (by rw [card_erase_of_mem hv₁]; omega) (by rw [card_erase_of_mem hv₂]; omega)
      (fun a ha b hb ↦ hadj a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    have hv₁q : v₁ ∉ q.support := fun h ↦ (mem_union.1 (hqsupp v₁ h)).elim
      (fun h1 ↦ (mem_erase.1 h1).1 rfl)
      (fun h2 ↦ Finset.disjoint_left.1 hdisj hv₁ (mem_of_mem_erase h2))
    have hv₂q : v₂ ∉ q.support := fun h ↦ (mem_union.1 (hqsupp v₂ h)).elim
      (fun h1 ↦ Finset.disjoint_right.1 hdisj hv₂ (mem_of_mem_erase h1))
      (fun h2 ↦ (mem_erase.1 h2).1 rfl)
    let p := Walk.cons (hadj v₁ hv₁ b' (mem_of_mem_erase hb'))
      (q.reverse.concat (hadj a' (mem_of_mem_erase ha') v₂ hv₂))
    refine ⟨p, ?_, ?_, fun w hw ↦ ?_⟩
    · rw [Walk.cons_isPath_iff, Walk.isPath_concat]
      refine ⟨⟨hq.reverse, by simpa [Walk.support_reverse] using hv₂q⟩, ?_⟩
      simp only [Walk.support_concat, Walk.support_reverse, List.mem_append, List.mem_reverse,
        List.mem_singleton]
      rintro (h | rfl) <;> [exact hv₁q h; exact Finset.disjoint_left.1 hdisj hv₁ hv₂]
    · simp only [p, Walk.length_cons, Walk.length_concat, Walk.length_reverse, hqlen]; omega
    · simp only [p, Walk.support_cons, Walk.support_concat, Walk.support_reverse, List.mem_cons,
        List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | h | rfl
      · exact mem_union_left _ hv₁
      · exact union_subset_union (erase_subset _ _) (erase_subset _ _) (hqsupp w h)
      · exact mem_union_right _ hv₂

/-- Specialization of the complete-bipartite base case to `G.edgeDensity V₁ V₂ = 1`. -/
theorem exists_walk_isPath_length_two_mul_add_one_of_edgeDensity_eq_one {V : Type*}
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {V₁ V₂ : Finset V} {v₁ v₂ : V}
    {l : ℕ} (hdisj : Disjoint V₁ V₂) (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂)
    (hl₁ : l + 1 ≤ #V₁) (hl₂ : l + 1 ≤ #V₂) (hd : G.edgeDensity V₁ V₂ = 1) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ :=
  exists_walk_isPath_length_two_mul_add_one_of_forall_adj l hdisj hv₁ hv₂ hl₁ hl₂
    (forall_adj_of_edgeDensity_eq_one hd)

/-- **Joint non-vacuity and complete-bipartite witness**. -/
theorem isUniform_completeBipartite_witness {m : ℕ} (hm : 2 ≤ m) {β ε : ℝ}
    (hβ₁ : β < 1) (hε₀ : 0 < ε) (hεβ : ε < β / 4)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj] :
    let V₁ : Finset (Fin m ⊕ Fin m) := univ.image Sum.inl
    let V₂ : Finset (Fin m ⊕ Fin m) := univ.image Sum.inr
    let G := completeBipartiteGraph (Fin m) (Fin m)
    Disjoint V₁ V₂ ∧ #V₁ = m ∧ #V₂ = m ∧ G.IsUniform ε V₁ V₂ ∧
      β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ) ∧
      (∀ v₁ ∈ V₁, β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ)) ∧
      (∀ v₂ ∈ V₂, β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ)) ∧
      ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, ∀ l : ℕ, 1 ≤ l → l ≤ m - 1 →
        ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  intro V₁ V₂ G
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    rcases mem_image.1 hx₁ with ⟨a, -, rfl⟩; rcases mem_image.1 hx₂ with ⟨b, -, h⟩; cases h
  have hcard₁ : #V₁ = m := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hcard₂ : #V₂ = m := by
    rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hadj : ∀ a ∈ V₁, ∀ b ∈ V₂, G.Adj a b := fun a ha b hb ↦ by
    rcases mem_image.1 ha with ⟨i, -, rfl⟩; rcases mem_image.1 hb with ⟨j, -, rfl⟩; simp [G]
  have hdens_sub : ∀ s' ⊆ V₁, ∀ t' ⊆ V₂, s'.Nonempty → t'.Nonempty → G.edgeDensity s' t' = 1 :=
    fun s' hs' t' ht' hs'ne ht'ne ↦ by
      have hinter : G.interedges s' t' = s' ×ˢ t' := by
        ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product]
        exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hadj a (hs' ha) b (ht' hb)⟩⟩
      rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hs'ne.card_pos.ne')
        (Nat.cast_ne_zero.mpr ht'ne.card_pos.ne')
  have hm_pos : 0 < m := by omega
  have hdens1 : G.edgeDensity V₁ V₂ = 1 := hdens_sub V₁ Subset.rfl V₂ Subset.rfl
    (card_pos.1 (by rw [hcard₁]; exact hm_pos)) (card_pos.1 (by rw [hcard₂]; exact hm_pos))
  refine ⟨hdisj, hcard₁, hcard₂, ?_, by rw [hdens1, Rat.cast_one]; linarith, ?_, ?_, ?_⟩
  · intro s' hs' t' ht' hs'c ht'c
    have hs'ne := card_pos.1 <| Nat.cast_pos.1 <|
      (mul_pos (by rw [hcard₁]; exact Nat.cast_pos.2 hm_pos) hε₀).trans_le hs'c
    have ht'ne := card_pos.1 <| Nat.cast_pos.1 <|
      (mul_pos (by rw [hcard₂]; exact Nat.cast_pos.2 hm_pos) hε₀).trans_le ht'c
    rw [hdens_sub s' hs' t' ht' hs'ne ht'ne, hdens1, sub_self, abs_zero]; exact hε₀
  · intro v₁ hv₁
    have hle : (#V₂ : ℝ) ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ) := by
      exact_mod_cast card_le_card fun b hb ↦
        mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 (hadj v₁ hv₁ b hb), hb⟩
    rw [hcard₂] at hle; nlinarith
  · intro v₂ hv₂
    have hle : (#V₁ : ℝ) ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ) := by
      exact_mod_cast card_le_card fun a ha ↦
        mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 (hadj a ha v₂ hv₂).symm, ha⟩
    rw [hcard₁] at hle; nlinarith
  · intro v₁ hv₁ v₂ hv₂ l hl₁ hl₂
    exact exists_walk_isPath_length_two_mul_add_one_of_forall_adj l hdisj hv₁ hv₂
      (by omega) (by omega) hadj

end BaseCases

/-! ### Section 3: Benevides–Łuczak–Scott–Skokan–White Lemma 2.2 -/

section RegularPairPath

private lemma nonempty_sdiff_of_real_card_lt {V : Type*} [DecidableEq V] {U F : Finset V}
    (h : (#F : ℝ) < (#U : ℝ)) : (U \ F).Nonempty := by
  by_contra! hne; rw [sdiff_eq_empty_iff_subset] at hne
  exact absurd (Nat.cast_le.2 (card_le_card hne) : (#U : ℝ) ≤ (#F : ℝ)) (not_le.2 h)

private lemma eps_lt_beta_div_five {m l : ℕ} {β ε : ℝ} (hm : 0 < m) (hβ : 0 < β) (hl₁ : 1 ≤ l)
    (hl₂ : (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β) : ε < β / 5 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hl_ge : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl₁
  have h2 := (div_le_iff₀ hβ).1 (by linarith : 5 * ε * (m : ℝ) / β ≤ (m : ℝ) - 1)
  nlinarith

private lemma lt_m_of_le_sub {m l : ℕ} {β ε : ℝ} (hm : 0 < m) (hβ : 0 < β) (hε : 0 < ε)
    (hl₂ : (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β) : l + 1 ≤ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hpos : 0 < 5 * ε * (m : ℝ) / β := by positivity
  exact_mod_cast (by linarith : (l : ℝ) < (m : ℝ))

private lemma card_interedges_gt_of_isUniform {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {V₁ V₂ s t : Finset V} {ε : ℝ} (hunif : G.IsUniform ε V₁ V₂) (hs : s ⊆ V₁) (ht : t ⊆ V₂)
    (hsc : (#V₁ : ℝ) * ε ≤ #s) (htc : (#V₂ : ℝ) * ε ≤ #t)
    (hsne : s.Nonempty) (htne : t.Nonempty) :
    ((G.edgeDensity V₁ V₂ : ℝ) - ε) * (#s : ℝ) * (#t : ℝ) < (#(G.interedges s t) : ℝ) := by
  have h := hunif hs ht hsc htc; rw [abs_sub_lt_iff] at h
  have hd : (G.edgeDensity V₁ V₂ : ℝ) - ε < (G.edgeDensity s t : ℝ) := by linarith
  have h1 := mul_lt_mul_of_pos_right hd
    (mul_pos (Nat.cast_pos.2 hsne.card_pos) (Nat.cast_pos.2 htne.card_pos))
  have hcard := G.card_mul_card_mul_edgeDensity_real s t
  linarith

private lemma exists_adj_subset_of_isUniform {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {V₁ V₂ X Y : Finset V} {ε : ℝ} (hunif : G.IsUniform ε V₁ V₂) (hX : X ⊆ V₁) (hY : Y ⊆ V₂)
    (hεd : ε < (G.edgeDensity V₁ V₂ : ℝ)) (h1e₁ : 0 < ε * (#V₁ : ℝ)) (h1e₂ : 0 < ε * (#V₂ : ℝ)) :
    ∀ A' ⊆ X, ∀ B' ⊆ Y, Nat.ceil (ε * (#V₁ : ℝ)) ≤ #A' → Nat.ceil (ε * (#V₂ : ℝ)) ≤ #B' →
      ∃ a ∈ A', ∃ b ∈ B', G.Adj a b := by
  intro A' hA' B' hB' hAr hBr
  have hsne := card_pos.1 (le_trans (Nat.ceil_pos.2 h1e₁) hAr)
  have htne := card_pos.1 (le_trans (Nat.ceil_pos.2 h1e₂) hBr)
  have hlt := card_interedges_gt_of_isUniform hunif (hA'.trans hX) (hB'.trans hY)
    (by rw [mul_comm]; exact (Nat.le_ceil _).trans (Nat.cast_le.2 hAr))
    (by rw [mul_comm]; exact (Nat.le_ceil _).trans (Nat.cast_le.2 hBr)) hsne htne
  have hmul := mul_pos (mul_pos (sub_pos.2 hεd) (Nat.cast_pos.2 hsne.card_pos))
    (Nat.cast_pos.2 htne.card_pos)
  obtain ⟨⟨a, b⟩, hab⟩ := card_pos.1 (Nat.cast_pos.1 (hmul.trans hlt))
  rw [mem_interedges_iff] at hab; exact ⟨a, hab.1, b, hab.2.1, hab.2.2⟩

private lemma extend_bipartite_path {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {V₁ V₂ : Finset V} {v₁ v₂ y₁ x₁ y_mid x_l : V} {l : ℕ} (hdisj : Disjoint V₁ V₂)
    (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) (hy₁ : y₁ ∈ V₂) (hx_l : x_l ∈ V₁)
    (hy₁v₂ : y₁ ≠ v₂) (hx_lv₁ : x_l ≠ v₁) (hl2 : 2 ≤ l)
    {Q : G.Walk x₁ y_mid} (hQ : Q.IsPath) (hQlen : Q.length = 2 * (l - 2) + 1)
    (hQsupp : ∀ w ∈ Q.support, w ∈ V₁ ∪ V₂) (hv₁Q : v₁ ∉ Q.support) (hv₂Q : v₂ ∉ Q.support)
    (hy₁Q : y₁ ∉ Q.support) (hx_lQ : x_l ∉ Q.support)
    (h1 : G.Adj v₁ y₁) (h2 : G.Adj y₁ x₁) (h3 : G.Adj y_mid x_l) (h4 : G.Adj x_l v₂) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  let p := Walk.cons h1 (Walk.cons h2 ((Q.concat h3).concat h4))
  refine ⟨p, ?_, ?_, fun w hw ↦ ?_⟩
  · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.isPath_concat, Walk.isPath_concat]
    refine ⟨⟨⟨⟨hQ, hx_lQ⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩
    · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
      exact h.elim hv₂Q (fun h2 ↦ Finset.disjoint_left.1 hdisj hx_l (h2 ▸ hv₂))
    · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
      rcases h with (h | rfl) | rfl <;>
        [exact hy₁Q h; exact Finset.disjoint_right.1 hdisj hy₁ hx_l; exact hy₁v₂ rfl]
    · simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at h
      rcases h with rfl | (h | rfl) | rfl <;>
        [exact Finset.disjoint_left.1 hdisj hv₁ hy₁; exact hv₁Q h;
          exact hx_lv₁.symm rfl; exact Finset.disjoint_left.1 hdisj hv₁ hv₂]
  · simp only [p, Walk.length_cons, Walk.length_concat, hQlen]; omega
  · simp only [p, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | (hw | rfl) | rfl <;>
      [exact mem_union_left _ hv₁; exact mem_union_right _ hy₁; exact hQsupp w hw;
        exact mem_union_left _ hx_l; exact mem_union_right _ hv₂]

private lemma lt_ten_div_beta_of_erase_lt {V : Type*} [DecidableEq V] {m M l : ℕ} {β ε : ℝ}
    {S : Finset V} {v : V} (hβ₀ : 0 < β) (hεβ5 : ε < β / 5) (hmM : m ≤ M)
    (hl₂ : (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β) (hdeg : β * (M : ℝ) / 5 ≤ (#S : ℝ))
    (hSe_lt : #(S.erase v) < Nat.ceil (ε * (M : ℝ))) (h1e : 1 ≤ ε * (M : ℝ)) :
    (l : ℝ) < 10 / β := by
  have hS_le : (#S : ℝ) - 1 ≤ (#(S.erase v) : ℝ) := by
    have := pred_card_le_card_erase (s := S) (a := v)
    by_cases hS0 : #S = 0
    · rw [hS0]; simp only [Nat.cast_zero, zero_sub]
      linarith [show (0 : ℝ) ≤ (#(S.erase v) : ℝ) from Nat.cast_nonneg _]
    · rw [← Nat.cast_one, ← Nat.cast_sub (Nat.pos_of_ne_zero hS0)]; exact Nat.cast_le.2 this
  have hr_lt : (Nat.ceil (ε * (M : ℝ)) : ℝ) < ε * (M : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hSe_r : (#(S.erase v) : ℝ) < (Nat.ceil (ε * (M : ℝ)) : ℝ) := by exact_mod_cast hSe_lt
  have hdiff : (β / 5 - ε) * (M : ℝ) < 2 := by linarith
  have hdiff_m : (β / 5 - ε) * (m : ℝ) < 2 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hmM) (by linarith)).trans_lt hdiff
  have h5 : (l : ℝ) ≤ 5 / β * ((β / 5 - ε) * (m : ℝ)) := by
    calc (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β := hl₂
      _ = 5 / β * ((β / 5 - ε) * (m : ℝ)) := by field_simp
  have h5_lt := mul_lt_mul_of_pos_left hdiff_m (div_pos (by norm_num : (0 : ℝ) < 5) hβ₀)
  linarith [show (5 : ℝ) / β * 2 = 10 / β by ring]

private lemma dfs_bound_corner {M l X_card : ℕ} {β ε : ℝ} (hβ₀ : 0 < β) (hεβ5 : ε < β / 5)
    (hβ₁ : β < 1) (h25 : 25 / β + 8 < (M : ℝ)) (h1e : 1 ≤ ε * (M : ℝ))
    (hl_bound : (l : ℝ) < 10 / β) (hX : M - Nat.ceil (ε * (M : ℝ)) ≤ X_card) :
    2 * Nat.ceil (ε * (M : ℝ)) ≤ X_card ∧ l - 2 ≤ X_card - 2 * Nat.ceil (ε * (M : ℝ)) := by
  set r := Nat.ceil (ε * (M : ℝ))
  have hr_lt : (r : ℝ) < ε * (M : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have h25_pos : (0 : ℝ) < 25 / β := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have h3r : (3 * r : ℝ) < (3 / 5) * (M : ℝ) + 3 := by
    have hε5 : ε < 1 / 5 := by linarith
    have : 3 * ε * (M : ℝ) < 3 / 5 * (M : ℝ) := by nlinarith
    linarith
  have hV_le : r ≤ M := by exact_mod_cast (by linarith : (r : ℝ) < (M : ℝ)).le
  have hX_real : (M : ℝ) - (r : ℝ) ≤ (X_card : ℝ) := by rw [← Nat.cast_sub hV_le]; exact_mod_cast hX
  have hl_le : ((l - 2 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 2
  have h10_lt : 10 / β < (2 / 5) * (M : ℝ) - 3 := by
    have heq : 2 / 5 * (25 / β + 8) - 3 = 10 / β + 1 / 5 := by ring
    linarith
  have hl_real : ((l - 2 : ℕ) : ℝ) < (X_card : ℝ) - 2 * (r : ℝ) := by linarith
  have h2r_nat : 2 * r ≤ X_card := by
    have : (0 : ℝ) ≤ ((l - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (by linarith : (2 * r : ℝ) < (X_card : ℝ)).le
  refine ⟨h2r_nat, ?_⟩
  exact_mod_cast (by rw [Nat.cast_sub h2r_nat]; push_cast; linarith :
    ((l - 2 : ℕ) : ℝ) < ((X_card - 2 * r : ℕ) : ℝ)).le

private lemma le_sub_four_mul_ceil {m M l : ℕ} {β ε : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hε₀ : 0 < ε) (hεβ5 : ε < β / 5) (hm26 : 26 ≤ m) (hmM : m ≤ M) (h1eM : 1 ≤ ε * (M : ℝ))
    (hl_ge2 : 2 ≤ l) (hl₂ : (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β) :
    4 * Nat.ceil (ε * (M : ℝ)) ≤ M ∧ l - 2 ≤ M - 4 * Nat.ceil (ε * (M : ℝ)) := by
  set r := Nat.ceil (ε * (M : ℝ))
  have hr_lt : (r : ℝ) < ε * (M : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm_pos : 0 < m := by omega
  have hlt_m : l + 1 ≤ m := lt_m_of_le_sub hm_pos hβ₀ hε₀ hl₂
  have h4r_le : 4 * r ≤ M := by
    have : ε < 1 / 5 := by linarith
    have : (4 * r : ℝ) < (4 / 5) * (M : ℝ) + 4 := by nlinarith
    have hM_r : (26 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm26.trans hmM
    exact_mod_cast (by linarith : (4 * r : ℝ) < (M : ℝ)).le
  refine ⟨h4r_le, ?_⟩
  by_cases hr2 : r ≤ 2
  · by_cases hM5 : m + 5 ≤ M
    · omega
    · have hM4 : M ≤ m + 4 := by omega
      have hrat : (26 : ℝ) / 30 * (M : ℝ) ≤ (m : ℝ) := by
        have : (M : ℝ) ≤ (m : ℝ) + 4 := by exact_mod_cast hM4
        have : (26 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm26
        linarith
      have hεm : 13 / 15 ≤ ε * (m : ℝ) := by nlinarith
      by_cases hEq : M = m
      · subst hEq; have h5 : 5 < 5 * ε * (M : ℝ) / β := by rw [lt_div_iff₀ hβ₀]; nlinarith
        have : l + 5 < M := by exact_mod_cast (by linarith : (l : ℝ) + 5 < (M : ℝ))
        omega
      · have h4 : 4 < 5 * ε * (m : ℝ) / β := by rw [lt_div_iff₀ hβ₀]; nlinarith
        have : l + 4 < m := by exact_mod_cast (by linarith : (l : ℝ) + 4 < (m : ℝ))
        omega
  · have hr3 : 3 ≤ r := by omega
    have h2lt : 2 < ε * (M : ℝ) := by
      have hnot : ¬ ε * (M : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := fun h ↦ by have := Nat.ceil_le.2 h; omega
      have h2le : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r - 1)
      linarith
    have hcoeff : (5 / β - 4) * ε ≤ 1 - 4 * ε := by
      have : 5 / β * ε < 1 := by rw [div_mul_eq_mul_div]; exact (div_lt_one hβ₀).2 (by linarith)
      linarith
    have hMm : 0 ≤ (M : ℝ) - (m : ℝ) := sub_nonneg.2 (by exact_mod_cast hmM)
    have hineq : (5 / β - 4) * ε * (M : ℝ) ≤
        (1 - 4 * ε) * (M : ℝ) - (1 - 5 * ε / β) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hcoeff hMm
      calc (5 / β - 4) * ε * (M : ℝ)
          = (5 / β - 4) * ε * ((M : ℝ) - (m : ℝ)) + (5 / β - 4) * ε * (m : ℝ) := by ring
        _ ≤ (1 - 4 * ε) * ((M : ℝ) - (m : ℝ)) + (5 / β - 4) * ε * (m : ℝ) := by linarith
        _ = (1 - 4 * ε) * (M : ℝ) - (1 - 5 * ε / β) * (m : ℝ) := by ring
    have h2 : 2 < (5 / β - 4) * ε * (M : ℝ) := by
      have : 5 < 5 / β := (lt_div_iff₀ hβ₀).2 (by nlinarith); nlinarith
    have h5eq : 5 * ε * (m : ℝ) / β = (5 * ε / β) * (m : ℝ) := by ring
    have hM4r : ((M - 4 * r : ℕ) : ℝ) = (M : ℝ) - 4 * (r : ℝ) := by
      rw [Nat.cast_sub h4r_le]; push_cast; rfl
    have hl2_r : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    exact_mod_cast (by linarith : ((l - 2 : ℕ) : ℝ) < ((M - 4 * r : ℕ) : ℝ)).le

section RegularGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_interedges_eq_sum_card_neighborFinset (s t : Finset V) :
    #(G.interedges s t) = ∑ x ∈ s, #(G.neighborFinset x ∩ t) := by
  have heq : G.interedges s t =
      s.biUnion fun x ↦ (G.neighborFinset x ∩ t).map ⟨(x, ·), Prod.mk_right_injective x⟩ := by
    ext ⟨x, y⟩; simp only [mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hx, hy, hadj⟩ ↦ ⟨x, hx, y, ⟨hadj, hy⟩, rfl⟩,
      fun ⟨x', hx', y', ⟨hadj, hy'⟩, hxy⟩ ↦ by cases hxy; exact ⟨hx', hy', hadj⟩⟩
  rw [heq, card_biUnion]
  · refine sum_congr rfl fun x _ ↦ card_map _
  · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨a, b⟩ ha hb
    simp only [mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at ha hb
    rcases ha with ⟨_, _, rfl, _⟩; rcases hb with ⟨_, _, h, _⟩; exact hxy h.symm

private lemma card_sdiff_neighbor_gt_le {V₁ V₂ A S : Finset V} {ε c : ℝ}
    (hunif : G.IsUniform ε V₁ V₂) (hA : A ⊆ V₁) (hS : S ⊆ V₂) (hS_ε : (#V₂ : ℝ) * ε ≤ #S)
    (hSne : S.Nonempty) (hc : c ≤ ((G.edgeDensity V₁ V₂ : ℝ) - ε) * (#S : ℝ))
    (hε₀ : 0 < ε) (h1e : 1 ≤ ε * (#V₁ : ℝ)) :
    #A - (Nat.ceil (ε * (#V₁ : ℝ)) - 1) ≤ #{x ∈ A | c < (#(G.neighborFinset x ∩ S) : ℝ)} := by
  let X₁ := {x ∈ A | c < (#(G.neighborFinset x ∩ S) : ℝ)}; let B₁ := A \ X₁
  let r₁ := Nat.ceil (ε * (#V₁ : ℝ))
  have hr₁_pos : 1 ≤ r₁ := Nat.ceil_pos.2 (by linarith)
  have hV₁_pos : (0 : ℝ) < (#V₁ : ℝ) := by nlinarith
  have hB₁_lt : (#B₁ : ℝ) < (#V₁ : ℝ) * ε := by
    by_contra! hge
    have hB₁_ne := card_pos.1 <| Nat.cast_pos.1 <| (mul_pos hV₁_pos hε₀).trans_le hge
    have hgt := card_interedges_gt_of_isUniform hunif (sdiff_subset.trans hA) hS hge hS_ε
      hB₁_ne hSne
    have hsum : (#(G.interedges B₁ S) : ℝ) ≤
        ((G.edgeDensity V₁ V₂ : ℝ) - ε) * (#B₁ : ℝ) * (#S : ℝ) := by
      rw [card_interedges_eq_sum_card_neighborFinset, Nat.cast_sum]
      calc ∑ x ∈ B₁, (#(G.neighborFinset x ∩ S) : ℝ)
          ≤ ∑ _x ∈ B₁, c := sum_le_sum fun x hx ↦ by
            simp only [B₁, X₁, mem_sdiff, mem_filter, not_and, not_lt] at hx; exact hx.2 hx.1
        _ = (#B₁ : ℝ) * c := by simp
        _ ≤ (#B₁ : ℝ) * (((G.edgeDensity V₁ V₂ : ℝ) - ε) * (#S : ℝ)) :=
            mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
        _ = ((G.edgeDensity V₁ V₂ : ℝ) - ε) * (#B₁ : ℝ) * (#S : ℝ) := by ring
    linarith
  have hlt_r : (#B₁ : ℝ) < (r₁ : ℝ) := hB₁_lt.trans_le (by rw [mul_comm]; exact Nat.le_ceil _)
  have hlt_n : #B₁ < r₁ := by exact_mod_cast hlt_r
  have hB₁_le : #B₁ ≤ r₁ - 1 := by omega
  have hsplit : #X₁ + #B₁ = #A := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right,
      union_sdiff_of_subset (filter_subset _ _)]
  change #A - (r₁ - 1) ≤ #X₁; omega

private lemma exists_walk_length_three {m : ℕ} {V₁ V₂ : Finset V} {β ε : ℝ} {v₁ v₂ : V}
    (hβ₀ : 0 < β) (hm_pos : 0 < m) (hm_big : 2000 / β ^ 3 < (m : ℝ))
    (hdisj : Disjoint V₁ V₂) (hm₁ : m ≤ #V₁) (hm₂ : m ≤ #V₂) (hεβ5 : ε < β / 5)
    (hunif : G.IsUniform ε V₁ V₂) (hdens : β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ))
    (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂)
    (hdeg₁ : β * (#V₂ : ℝ) / 5 ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ))
    (hdeg₂ : β * (#V₁ : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ)) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 3 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  let S := G.neighborFinset v₁ ∩ V₂; let T := G.neighborFinset v₂ ∩ V₁
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hV₁_pos : (0 : ℝ) < (#V₁ : ℝ) := hm_r.trans_le (by exact_mod_cast hm₁)
  have hV₂_pos : (0 : ℝ) < (#V₂ : ℝ) := hm_r.trans_le (by exact_mod_cast hm₂)
  have hgt := card_interedges_gt_of_isUniform hunif inter_subset_right inter_subset_right
    ((by nlinarith : (#V₁ : ℝ) * ε ≤ β * (#V₁ : ℝ) / 5).trans hdeg₂)
    ((by nlinarith : (#V₂ : ℝ) * ε ≤ β * (#V₂ : ℝ) / 5).trans hdeg₁)
    (card_pos.1 <| Nat.cast_pos.1 <| (by positivity : 0 < β * (#V₁ : ℝ) / 5).trans_le hdeg₂)
    (card_pos.1 <| Nat.cast_pos.1 <| (by positivity : 0 < β * (#V₂ : ℝ) / 5).trans_le hdeg₁)
  have hlow : (β ^ 3 / 500) * (#V₁ : ℝ) * (#V₂ : ℝ) < (#(G.interedges T S) : ℝ) := by
    have hde : β / 20 ≤ (G.edgeDensity V₁ V₂ : ℝ) - ε := by linarith
    have hmul1 := mul_le_mul (mul_le_mul hde hdeg₂ (by positivity) (by linarith)) hdeg₁
      (by positivity) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    linarith [show (β / 20) * (β * (#V₁ : ℝ) / 5) * (β * (#V₂ : ℝ) / 5) =
      (β ^ 3 / 500) * (#V₁ : ℝ) * (#V₂ : ℝ) by ring]
  have hbig : (#V₁ : ℝ) + (#V₂ : ℝ) < (β ^ 3 / 500) * (#V₁ : ℝ) * (#V₂ : ℝ) := by
    have h4 : (4 : ℝ) < (β ^ 3 / 500) * (m : ℝ) := by
      have := (div_lt_iff₀ (pow_pos hβ₀ 3)).1 hm_big; linarith
    have hM₁ : (m : ℝ) ≤ (#V₁ : ℝ) := by exact_mod_cast hm₁
    have hM₂ : (m : ℝ) ≤ (#V₂ : ℝ) := by exact_mod_cast hm₂
    have hmul_sum : ((#V₁ : ℝ) + (#V₂ : ℝ)) * (m : ℝ) ≤ 2 * ((#V₁ : ℝ) * (#V₂ : ℝ)) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h4 (mul_pos hV₁_pos hV₂_pos)]
  have hbad_le : #({e ∈ G.interedges T S | e.1 = v₁ ∨ e.2 = v₂}) ≤ #S + #T := by
    have hsub : {e ∈ G.interedges T S | e.1 = v₁ ∨ e.2 = v₂} ⊆ ({v₁} ×ˢ S) ∪ (T ×ˢ {v₂}) :=
      fun ⟨a, b⟩ hab ↦ by
        simp only [mem_filter, mem_interedges_iff, mem_union, mem_product, mem_singleton] at hab ⊢
        rcases hab with ⟨⟨haT, hbS, _⟩, rfl | rfl⟩ <;>
          [exact Or.inl ⟨rfl, hbS⟩; exact Or.inr ⟨haT, rfl⟩]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans_eq (by simp))
  have hgood_ne : ({e ∈ G.interedges T S | ¬ (e.1 = v₁ ∨ e.2 = v₂)}).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h0
    have hsub : G.interedges T S ⊆ {e ∈ G.interedges T S | e.1 = v₁ ∨ e.2 = v₂} := fun e he ↦ by
      by_contra hnot
      have hem : e ∈ {e ∈ G.interedges T S | ¬ (e.1 = v₁ ∨ e.2 = v₂)} := by
        simp only [mem_filter, not_or] at hnot ⊢; exact ⟨he, by tauto⟩
      rw [h0] at hem; exact notMem_empty _ hem
    have hST_le : (#S : ℝ) + (#T : ℝ) ≤ (#V₂ : ℝ) + (#V₁ : ℝ) := by
      exact_mod_cast Nat.add_le_add
        (card_le_card (inter_subset_right : S ⊆ V₂)) (card_le_card (inter_subset_right : T ⊆ V₁))
    have hle : (#(G.interedges T S) : ℝ) ≤ (#S : ℝ) + (#T : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans hbad_le
    linarith
  obtain ⟨⟨x₁, y₁⟩, hxy⟩ := hgood_ne
  simp only [mem_filter, mem_interedges_iff, not_or] at hxy
  rcases hxy with ⟨⟨hxT, hyS, hadj⟩, hxv₁, hyv₂⟩
  have hxV₁ : x₁ ∈ V₁ := inter_subset_right hxT; have hyV₂ : y₁ ∈ V₂ := inter_subset_right hyS
  have hyS' : y₁ ∈ G.neighborFinset v₁ ∩ V₂ := hyS
  have hxT' : x₁ ∈ G.neighborFinset v₂ ∩ V₁ := hxT
  let p : G.Walk v₁ v₂ := Walk.cons ((G.mem_neighborFinset _ _).1 (mem_inter.1 hyS').1)
    (Walk.cons hadj.symm
      (Walk.cons ((G.mem_neighborFinset _ _).1 (mem_inter.1 hxT').1).symm Walk.nil))
  have hv₁y₁ : v₁ ≠ y₁ := fun h ↦ Finset.disjoint_left.1 hdisj hv₁ (h ▸ hyV₂)
  have hv₁v₂ : v₁ ≠ v₂ := fun h ↦ Finset.disjoint_left.1 hdisj hv₁ (h ▸ hv₂)
  have hy₁x₁ : y₁ ≠ x₁ := fun h ↦ Finset.disjoint_right.1 hdisj hyV₂ (h ▸ hxV₁)
  have hx₁v₂ : x₁ ≠ v₂ := fun h ↦ Finset.disjoint_left.1 hdisj hxV₁ (h ▸ hv₂)
  refine ⟨p, ?_, rfl, fun w hw ↦ ?_⟩
  · rw [Walk.isPath_def]; simp [p, hv₁y₁, Ne.symm hxv₁, hv₁v₂, hy₁x₁, hyv₂, hx₁v₂]
  · simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp [hv₁, hyV₂, hxV₁, hv₂]

private lemma card_sdiff_neighborFinset_lt_of_mul_lt_one {V₁ V₂ : Finset V} {ε : ℝ}
    (hunif : G.IsUniform ε V₁ V₂) (hmul₁ : (#V₁ : ℝ) * ε < 1)
    (hεd : ε < (G.edgeDensity V₁ V₂ : ℝ)) {a : V} (ha : a ∈ V₁) :
    (#(V₂ \ G.neighborFinset a) : ℝ) < (#V₂ : ℝ) * ε := by
  by_contra! hge
  have hV₂ne : V₂.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0; subst h0
    simp only [edgeDensity_empty_right, Rat.cast_zero] at hεd; linarith [hunif.pos]
  have hB_ne : (V₂ \ G.neighborFinset a).Nonempty :=
    card_pos.1 <| Nat.cast_pos.1 <| (mul_pos (Nat.cast_pos.2 hV₂ne.card_pos) hunif.pos).trans_le hge
  have hlt := card_interedges_gt_of_isUniform hunif (singleton_subset_iff.2 ha) sdiff_subset
    (by simpa using hmul₁.le) hge (singleton_nonempty a) hB_ne
  have hmul := mul_pos (mul_pos (sub_pos.2 hεd) (by norm_num : (0 : ℝ) < (#({a} : Finset V) : ℝ)))
    (Nat.cast_pos.2 hB_ne.card_pos)
  obtain ⟨⟨u, b⟩, hub⟩ := card_pos.1 (Nat.cast_pos.1 (hmul.trans hlt))
  rw [mem_interedges_iff, mem_singleton] at hub; rcases hub with ⟨rfl, hb, hadj⟩
  exact (mem_sdiff.1 hb).2 ((G.mem_neighborFinset _ _).2 hadj)

private lemma exists_common_neighbor_sdiff {V₁ V₂ F : Finset V} {ε : ℝ} {u u' : V}
    (hsmall : ∀ a ∈ V₁, (#(V₂ \ G.neighborFinset a) : ℝ) < (#V₂ : ℝ) * ε)
    (hu : u ∈ V₁) (hu' : u' ∈ V₁) (hbound : (#F : ℝ) < (1 - 2 * ε) * (#V₂ : ℝ)) :
    ∃ y ∈ V₂, y ∉ F ∧ G.Adj u y ∧ G.Adj y u' := by
  have hmiss_u := hsmall u hu; have hmiss_u' := hsmall u' hu'
  have hne : (V₂ \ (F ∪ (V₂ \ G.neighborFinset u) ∪ (V₂ \ G.neighborFinset u'))).Nonempty := by
    refine nonempty_sdiff_of_real_card_lt ?_
    have hcard_le : (#(F ∪ (V₂ \ G.neighborFinset u) ∪ (V₂ \ G.neighborFinset u')) : ℝ) ≤
        (#F : ℝ) + (#(V₂ \ G.neighborFinset u) : ℝ) + (#(V₂ \ G.neighborFinset u') : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    linarith
  obtain ⟨y, hy⟩ := hne
  simp only [mem_sdiff, mem_union, not_or, not_and, Classical.not_not] at hy
  rcases hy with ⟨hyV₂, ⟨hyF, hyu⟩, hyu'⟩
  exact ⟨y, hyV₂, hyF, (G.mem_neighborFinset _ _).1 (hyu hyV₂),
    ((G.mem_neighborFinset _ _).1 (hyu' hyV₂)).symm⟩

private lemma exists_even_walk_of_small_nonneighbors {V₁ V₂ : Finset V} {ε : ℝ} {v₁ v₂ x_l : V}
    (hdisj : Disjoint V₁ V₂) (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) (hx_lV₁ : x_l ∈ V₁)
    (hxv₁ : x_l ≠ v₁) (hsmall : ∀ a ∈ V₁, (#(V₂ \ G.neighborFinset a) : ℝ) < (#V₂ : ℝ) * ε)
    {l : ℕ} (hl_ge2 : 2 ≤ l) (hlV₁ : l + 1 ≤ #V₁)
    (hV₂_bound : (l : ℝ) + 1 < (1 - 2 * ε) * (#V₂ : ℝ)) :
    ∀ k ≤ l - 1, ∃ u ∈ V₁, ∃ p : G.Walk v₁ u, p.IsPath ∧ p.length = 2 * k ∧
      (∀ w ∈ p.support, w ∈ V₁.erase x_l ∪ V₂.erase v₂) ∧
      #(p.support.toFinset ∩ V₁) ≤ k + 1 ∧ #(p.support.toFinset ∩ V₂) ≤ k
  | 0, _ => by
    refine ⟨v₁, hv₁, Walk.nil, Walk.IsPath.nil, rfl, fun w hw ↦ ?_, ?_, ?_⟩
    · simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw
      exact mem_union_left _ (mem_erase.2 ⟨hxv₁.symm, hv₁⟩)
    · have : ({v₁} ∩ V₁ : Finset V) ⊆ {v₁} := inter_subset_left
      exact (by simpa using card_le_card this)
    · simp [Finset.disjoint_left.1 hdisj hv₁]
  | k + 1, hk => by
    obtain ⟨u, huV₁, p, hp, hplen, hpsupp, hc₁, hc₂⟩ :=
      exists_even_walk_of_small_nonneighbors hdisj hv₁ hv₂ hx_lV₁ hxv₁ hsmall hl_ge2 hlV₁
        hV₂_bound k (Nat.le_of_succ_le hk)
    obtain ⟨u', hu'⟩ : (V₁ \ insert x_l (p.support.toFinset ∩ V₁)).Nonempty :=
      nonempty_sdiff_of_real_card_lt <| by
        have hlt : #(insert x_l (p.support.toFinset ∩ V₁)) ≤ 1 + (k + 1) :=
          (card_insert_le _ _).trans (by omega)
        exact_mod_cast (by omega : #(insert x_l (p.support.toFinset ∩ V₁)) < #V₁)
    rw [mem_sdiff, mem_insert, mem_inter, List.mem_toFinset, not_or, not_and] at hu'
    rcases hu' with ⟨hu'V₁, hu'x_l, hu'p⟩
    have hF_lt : (#(insert v₂ (p.support.toFinset ∩ V₂)) : ℝ) < (1 - 2 * ε) * (#V₂ : ℝ) := by
      have h1 : (#(insert v₂ (p.support.toFinset ∩ V₂)) : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast (card_insert_le _ _).trans (Nat.add_le_add_right hc₂ 1)
      have h2 : (k : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ l)
      linarith
    obtain ⟨y, hyV₂, hyF, hadj₁, hadj₂⟩ := exists_common_neighbor_sdiff hsmall huV₁ hu'V₁ hF_lt
    simp only [mem_insert, mem_inter, List.mem_toFinset, not_or, not_and] at hyF
    let q := (p.concat hadj₁).concat hadj₂
    have hqsupp_eq : q.support = p.support ++ [y, u'] := by simp [q, Walk.support_concat]
    refine ⟨u', hu'V₁, q, ?_, (by simp [q, hplen]; omega), ?_, ?_, ?_⟩
    · rw [Walk.isPath_concat, Walk.isPath_concat]
      refine ⟨⟨hp, fun h ↦ hyF.2 h hyV₂⟩, fun h ↦ ?_⟩
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
      exact h.elim (fun h1 ↦ hu'p h1 hu'V₁)
        (fun h2 ↦ Finset.disjoint_right.1 hdisj hyV₂ (h2 ▸ hu'V₁))
    · intro w hw; rw [hqsupp_eq, List.mem_append, List.mem_cons, List.mem_singleton] at hw
      rcases hw with hw | rfl | rfl
      · exact hpsupp w hw
      · exact mem_union_right _ (mem_erase.2 ⟨hyF.1, hyV₂⟩)
      · exact mem_union_left _ (mem_erase.2 ⟨hu'x_l, hu'V₁⟩)
    · have hsub : q.support.toFinset ∩ V₁ ⊆ insert u' (p.support.toFinset ∩ V₁) := fun w hw ↦ by
        rw [mem_inter, List.mem_toFinset, hqsupp_eq, List.mem_append, List.mem_cons,
          List.mem_singleton] at hw
        rcases hw with ⟨hw | rfl | rfl, hwV₁⟩
        · exact mem_insert_of_mem (mem_inter.2 ⟨List.mem_toFinset.2 hw, hwV₁⟩)
        · exact (Finset.disjoint_left.1 hdisj hwV₁ hyV₂).elim
        · exact mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · have hsub : q.support.toFinset ∩ V₂ ⊆ insert y (p.support.toFinset ∩ V₂) := fun w hw ↦ by
        rw [mem_inter, List.mem_toFinset, hqsupp_eq, List.mem_append, List.mem_cons,
          List.mem_singleton] at hw
        rcases hw with ⟨hw | rfl | rfl, hwV₂⟩
        · exact mem_insert_of_mem (mem_inter.2 ⟨List.mem_toFinset.2 hw, hwV₂⟩)
        · exact mem_insert_self _ _
        · exact (Finset.disjoint_left.1 hdisj hu'V₁ hwV₂).elim
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))

private lemma exists_walk_of_mul_lt_one {m l : ℕ} {V₁ V₂ : Finset V} {β ε : ℝ} {v₁ v₂ : V}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hm_big : 2000 / β ^ 3 < (m : ℝ))
    (hdisj : Disjoint V₁ V₂) (hm₁ : m ≤ #V₁) (hm₂ : m ≤ #V₂) (hε₀ : 0 < ε) (hεβ5 : ε < β / 5)
    (hunif : G.IsUniform ε V₁ V₂) (hdens : β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ))
    (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) (hdeg₂ : β * (#V₁ : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ))
    (hl₂ : (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β) (hl_ge2 : 2 ≤ l) (hmul₁ : (#V₁ : ℝ) * ε < 1) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  have hm_pos : 0 < m := Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 2000 / β ^ 3).trans hm_big)
  have hlt_m : l + 1 ≤ m := lt_m_of_le_sub hm_pos hβ₀ hε₀ hl₂
  by_cases hmul₂ : (#V₂ : ℝ) * ε < 1
  · exact exists_walk_isPath_length_two_mul_add_one_of_forall_adj l hdisj hv₁ hv₂
      (hlt_m.trans hm₁) (hlt_m.trans hm₂)
      (forall_adj_of_isUniform_of_mul_lt_one hunif hmul₁ hmul₂ (by linarith))
  · push Not at hmul₂
    have hsmall : ∀ a ∈ V₁, (#(V₂ \ G.neighborFinset a) : ℝ) < (#V₂ : ℝ) * ε :=
      fun a ha ↦ card_sdiff_neighborFinset_lt_of_mul_lt_one hunif hmul₁ (by linarith) ha
    have hm10 : 10 / β < (m : ℝ) := by
      have : 10 / β ≤ 2000 / β ^ 3 := by
        rw [div_le_div_iff₀ hβ₀ (pow_pos hβ₀ 3)]; nlinarith [sq_nonneg β]
      exact this.trans_lt hm_big
    let T := G.neighborFinset v₂ ∩ V₁
    have hT_big : 2 ≤ #T := by
      have hM₁ : (m : ℝ) ≤ (#V₁ : ℝ) := by exact_mod_cast hm₁
      have : 2 < β * (m : ℝ) / 5 := by rw [div_lt_iff₀ hβ₀] at hm10; linarith
      exact_mod_cast (by nlinarith : (2 : ℝ) < (#T : ℝ)).le
    obtain ⟨x_l, hx_lT, hxv₁⟩ : ∃ x ∈ T, x ≠ v₁ := by
      obtain ⟨x, hx⟩ : (T.erase v₁).Nonempty := by
        rw [← Finset.card_pos]; have := pred_card_le_card_erase (s := T) (a := v₁); omega
      exact ⟨x, mem_of_mem_erase hx, (mem_erase.1 hx).1⟩
    have hx_lV₁ : x_l ∈ V₁ := (mem_inter.1 hx_lT).2
    have hV₂_bound : (l : ℝ) + 1 < (1 - 2 * ε) * (#V₂ : ℝ) := by
      have hM₂ : (m : ℝ) ≤ (#V₂ : ℝ) := by exact_mod_cast hm₂
      by_cases hM₂_big : 2 * (m : ℝ) ≤ (#V₂ : ℝ)
      · have h1 : (l : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt_m
        have : 3 / 5 < 1 - 2 * ε := by linarith
        nlinarith
      · have hM₂_lt : (#V₂ : ℝ) < 2 * (m : ℝ) := lt_of_not_ge hM₂_big
        have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
        have h5 : 5 * ε * (m : ℝ) < 5 * ε * (m : ℝ) / β :=
          (lt_div_iff₀ hβ₀).2 (by nlinarith [mul_pos hε₀ hm_r])
        have hl_sub : (l : ℝ) < (m : ℝ) - 5 * ε * (m : ℝ) := by linarith
        have heps_m : (1 : ℝ) < 3 * ε * (m : ℝ) := by nlinarith
        have hrem : 0 ≤ (1 - 2 * ε) * ((#V₂ : ℝ) - (m : ℝ)) :=
          mul_nonneg (by linarith) (sub_nonneg.2 hM₂)
        nlinarith
    obtain ⟨u, huV₁, p, hp, hplen, hpsupp, _, hc₂⟩ :=
      exists_even_walk_of_small_nonneighbors hdisj hv₁ hv₂ hx_lV₁ hxv₁ hsmall hl_ge2
        (hlt_m.trans hm₁) hV₂_bound (l - 1) le_rfl
    have hF_lt : (#(insert v₂ (p.support.toFinset ∩ V₂)) : ℝ) < (1 - 2 * ε) * (#V₂ : ℝ) := by
      have h1 : (#(insert v₂ (p.support.toFinset ∩ V₂)) : ℝ) ≤ (l : ℝ) := by
        have := (card_insert_le v₂ (p.support.toFinset ∩ V₂)).trans (Nat.add_le_add_right hc₂ 1)
        exact_mod_cast (by omega : #(insert v₂ (p.support.toFinset ∩ V₂)) ≤ l)
      linarith
    obtain ⟨y_l, hy_lV₂, hyF, hadj₁, hadj₂⟩ := exists_common_neighbor_sdiff hsmall huV₁ hx_lV₁ hF_lt
    simp only [mem_insert, mem_inter, List.mem_toFinset, not_or, not_and] at hyF
    have hx_lp : x_l ∉ p.support := fun h ↦ (mem_union.1 (hpsupp x_l h)).elim
      (fun h1 ↦ (mem_erase.1 h1).1 rfl)
      (fun h2 ↦ Finset.disjoint_left.1 hdisj hx_lV₁ (mem_of_mem_erase h2))
    have hv₂p : v₂ ∉ p.support := fun h ↦ (mem_union.1 (hpsupp v₂ h)).elim
      (fun h1 ↦ Finset.disjoint_right.1 hdisj hv₂ (mem_of_mem_erase h1))
      (fun h2 ↦ (mem_erase.1 h2).1 rfl)
    let q := ((p.concat hadj₁).concat hadj₂).concat
      ((G.mem_neighborFinset _ _).1 (mem_inter.1 hx_lT).1).symm
    refine ⟨q, ?_, (by simp [q, hplen]; omega), fun w hw ↦ ?_⟩
    · rw [Walk.isPath_concat, Walk.isPath_concat, Walk.isPath_concat]
      refine ⟨⟨⟨hp, fun h ↦ hyF.2 h hy_lV₂⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩
      · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
        exact h.elim hx_lp (fun h2 ↦ Finset.disjoint_right.1 hdisj hy_lV₂ (h2 ▸ hx_lV₁))
      · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
        rcases h with (h | rfl) | rfl <;>
          [exact hv₂p h; exact hyF.1 rfl; exact Finset.disjoint_left.1 hdisj hx_lV₁ hv₂]
    · simp only [q, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with ((hw | rfl) | rfl) | rfl
      · exact union_subset_union (erase_subset _ _) (erase_subset _ _) (hpsupp w hw)
      · exact mem_union_right _ hy_lV₂
      · exact mem_union_left _ hx_lV₁
      · exact mem_union_right _ hv₂

private lemma exists_neighbor_sdiff_insert {S V₂ : Finset V} {x₁ v₂ : V}
    {m l : ℕ} {β d ε : ℝ} (hβ₀ : 0 < β) (hm_big : 2000 / β ^ 3 < (m : ℝ)) (hm₂ : m ≤ #V₂)
    (hde : β / 20 ≤ d - ε) (hdeg : β * (#V₂ : ℝ) / 5 ≤ (#S : ℝ))
    (hx₁ : (d - ε) * (#S : ℝ) < (#(G.neighborFinset x₁ ∩ S) : ℝ))
    (hl_bound : (l : ℝ) < 10 / β) (hl_ge2 : 2 ≤ l) {Q_supp : List V}
    (hQ_len : Q_supp.length = 2 * (l - 2) + 2) :
    ∃ y₁ ∈ G.neighborFinset x₁ ∩ S, y₁ ≠ v₂ ∧ y₁ ∉ Q_supp := by
  have hQ_card : (#(insert v₂ Q_supp.toFinset) : ℝ) < 20 / β := by
    have h1 := (card_insert_le v₂ Q_supp.toFinset).trans
      (Nat.add_le_add_right Q_supp.toFinset_card_le 1)
    have h3 : (#(insert v₂ Q_supp.toFinset) : ℝ) ≤ ((2 * l - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : #(insert v₂ Q_supp.toFinset) ≤ 2 * l - 1)
    rw [Nat.cast_sub (by omega)] at h3; push_cast at h3
    linarith [show 2 * (10 / β) = 20 / β by ring]
  have h20_lt : 20 / β < (β ^ 2 / 100) * (m : ℝ) := by
    have := (div_lt_iff₀ (pow_pos hβ₀ 3)).1 hm_big; rw [div_lt_iff₀ hβ₀]; nlinarith [pow_pos hβ₀ 2]
  have hlow : (β ^ 2 / 100) * (#V₂ : ℝ) ≤ (d - ε) * (#S : ℝ) := by
    have h2 : β / 20 * (β * (#V₂ : ℝ) / 5) ≤ (d - ε) * (#S : ℝ) := by gcongr; linarith
    linarith
  have hM₂ : (m : ℝ) ≤ (#V₂ : ℝ) := by exact_mod_cast hm₂
  have hlow_m : (β ^ 2 / 100) * (m : ℝ) ≤ (β ^ 2 / 100) * (#V₂ : ℝ) := by gcongr
  obtain ⟨y, hy⟩ := nonempty_sdiff_of_real_card_lt (by linarith :
    (#(insert v₂ Q_supp.toFinset) : ℝ) < (#(G.neighborFinset x₁ ∩ S) : ℝ))
  simp only [mem_sdiff, mem_insert, List.mem_toFinset, not_or] at hy
  exact ⟨y, hy.1, hy.2.1, hy.2.2⟩

private lemma exists_walk_of_dfs_sets {V₁ V₂ X₁ Y₁ : Finset V} {ε : ℝ} {v₁ v₂ : V} {l : ℕ}
    (hdisj : Disjoint V₁ V₂) (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂)
    (hX₁ : X₁ ⊆ V₁.erase v₁) (hY₁ : Y₁ ⊆ V₂.erase v₂)
    (hX₁_2r : 2 * Nat.ceil (ε * (#V₁ : ℝ)) ≤ #X₁) (hY₁_2r : 2 * Nat.ceil (ε * (#V₂ : ℝ)) ≤ #Y₁)
    (hl_X : l - 2 ≤ #X₁ - 2 * Nat.ceil (ε * (#V₁ : ℝ)))
    (hl_Y : l - 2 ≤ #Y₁ - 2 * Nat.ceil (ε * (#V₂ : ℝ)))
    (hunif : G.IsUniform ε V₁ V₂) (hεd : ε < (G.edgeDensity V₁ V₂ : ℝ))
    (h1e₁ : 0 < ε * (#V₁ : ℝ)) (h1e₂ : 0 < ε * (#V₂ : ℝ)) (hl_ge2 : 2 ≤ l)
    (hy_pick : ∀ x₁ ∈ X₁, ∀ Q_supp : List V, Q_supp.length = 2 * (l - 2) + 2 →
      (∀ w ∈ Q_supp, w ∈ X₁ ∪ Y₁) →
      ∃ y₁ ∈ G.neighborFinset x₁ ∩ (G.neighborFinset v₁ ∩ V₂), y₁ ≠ v₂ ∧ y₁ ∉ Q_supp)
    (hx_pick : ∀ y_mid ∈ Y₁, ∀ Q_supp : List V, Q_supp.length = 2 * (l - 2) + 2 →
      (∀ w ∈ Q_supp, w ∈ X₁ ∪ Y₁) →
      ∃ x_l ∈ G.neighborFinset y_mid ∩ (G.neighborFinset v₂ ∩ V₁), x_l ≠ v₁ ∧ x_l ∉ Q_supp) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  have hedge := exists_adj_subset_of_isUniform hunif (hX₁.trans (erase_subset _ _))
    (hY₁.trans (erase_subset _ _)) hεd h1e₁ h1e₂
  obtain ⟨x₁, hx₁, y_mid, hy_mid, Q, hQ, hQsupp, hQlen⟩ :=
    exists_bipartite_isPath_length_two_mul_add_one_asymm
      (hdisj.mono (hX₁.trans (erase_subset _ _)) (hY₁.trans (erase_subset _ _)))
      (Nat.ceil_pos.2 h1e₁) (Nat.ceil_pos.2 h1e₂) (Nat.le_succ_of_le hX₁_2r)
      (Nat.le_succ_of_le hY₁_2r) hedge (le_min hl_X hl_Y)
  have hQ_len' : Q.support.length = 2 * (l - 2) + 2 := by rw [Walk.length_support, hQlen]
  obtain ⟨y₁, hy₁_mem, hy₁v₂, hy₁Q⟩ := hy_pick x₁ hx₁ Q.support hQ_len' hQsupp
  obtain ⟨x_l, hx_l_mem, hx_lv₁, hx_lQ⟩ := hx_pick y_mid hy_mid Q.support hQ_len' hQsupp
  rw [mem_inter, G.mem_neighborFinset] at hy₁_mem hx_l_mem
  exact extend_bipartite_path hdisj hv₁ hv₂ (inter_subset_right hy₁_mem.2)
    (inter_subset_right hx_l_mem.2) hy₁v₂ hx_lv₁ hl_ge2 hQ hQlen
    (fun w hw ↦ union_subset_union (hX₁.trans (erase_subset _ _))
      (hY₁.trans (erase_subset _ _)) (hQsupp w hw))
    (fun h ↦ (mem_union.1 (hQsupp v₁ h)).elim (fun h1 ↦ ne_of_mem_erase (hX₁ h1) rfl)
      (fun h2 ↦ Finset.disjoint_left.1 hdisj hv₁ (mem_of_mem_erase (hY₁ h2))))
    (fun h ↦ (mem_union.1 (hQsupp v₂ h)).elim
      (fun h1 ↦ Finset.disjoint_right.1 hdisj hv₂ (mem_of_mem_erase (hX₁ h1)))
      (fun h2 ↦ ne_of_mem_erase (hY₁ h2) rfl))
    hy₁Q hx_lQ ((G.mem_neighborFinset _ _).1 (mem_inter.1 hy₁_mem.2).1) hy₁_mem.1.symm
    hx_l_mem.1 ((G.mem_neighborFinset _ _).1 (mem_inter.1 hx_l_mem.2).1).symm

private lemma exists_walk_corner_case {m l : ℕ} {V₁ V₂ : Finset V} {β ε : ℝ} {v₁ v₂ : V}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hm_big : 2000 / β ^ 3 < (m : ℝ))
    (hdisj : Disjoint V₁ V₂) (hm₁ : m ≤ #V₁) (hm₂ : m ≤ #V₂) (hε₀ : 0 < ε) (hεβ5 : ε < β / 5)
    (hunif : G.IsUniform ε V₁ V₂) (hdens : β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ))
    (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂)
    (hdeg₁ : β * (#V₂ : ℝ) / 5 ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ))
    (hdeg₂ : β * (#V₁ : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ))
    (hl_ge2 : 2 ≤ l) (hl₂ : (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β)
    (h1e₁ : 1 ≤ (#V₁ : ℝ) * ε) (h1e₂ : 1 ≤ (#V₂ : ℝ) * ε)
    (hsmall_ST : #((G.neighborFinset v₁ ∩ V₂).erase v₂) < Nat.ceil (ε * (#V₂ : ℝ)) ∨
      #((G.neighborFinset v₂ ∩ V₁).erase v₁) < Nat.ceil (ε * (#V₁ : ℝ))) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  let S := G.neighborFinset v₁ ∩ V₂; let T := G.neighborFinset v₂ ∩ V₁
  let r₁ := Nat.ceil (ε * (#V₁ : ℝ)); let r₂ := Nat.ceil (ε * (#V₂ : ℝ))
  have hr₁_pos : 1 ≤ r₁ := Nat.ceil_pos.2 (by linarith)
  have hr₂_pos : 1 ≤ r₂ := Nat.ceil_pos.2 (by linarith)
  have hl_bound : (l : ℝ) < 10 / β := hsmall_ST.elim
    (fun h ↦ lt_ten_div_beta_of_erase_lt hβ₀ hεβ5 hm₂ hl₂ hdeg₁ h (by linarith))
    (fun h ↦ lt_ten_div_beta_of_erase_lt hβ₀ hεβ5 hm₁ hl₂ hdeg₂ h (by linarith))
  let d : ℝ := (G.edgeDensity V₁ V₂ : ℝ)
  let X₁ := {x ∈ V₁.erase v₁ | (d - ε) * (#S : ℝ) < (#(G.neighborFinset x ∩ S) : ℝ)}
  let Y₁ := {y ∈ V₂.erase v₂ | (d - ε) * (#T : ℝ) < (#(G.neighborFinset y ∩ T) : ℝ)}
  have hM₁ : (m : ℝ) ≤ (#V₁ : ℝ) := by exact_mod_cast hm₁
  have hM₂ : (m : ℝ) ≤ (#V₂ : ℝ) := by exact_mod_cast hm₂
  have hm_r : (0 : ℝ) < (m : ℝ) := (by positivity : (0 : ℝ) < 2000 / β ^ 3).trans hm_big
  have hV₂_pos := hm_r.trans_le hM₂; have hV₁_pos := hm_r.trans_le hM₁
  have hSne : S.Nonempty := card_pos.1 <| Nat.cast_pos.1 <|
    (by positivity : 0 < β * (#V₂ : ℝ) / 5).trans_le hdeg₁
  have hTne : T.Nonempty := card_pos.1 <| Nat.cast_pos.1 <|
    (by positivity : 0 < β * (#V₁ : ℝ) / 5).trans_le hdeg₂
  have hX₁_card : #V₁ - r₁ ≤ #X₁ := by
    have h1 := card_sdiff_neighbor_gt_le (A := V₁.erase v₁) hunif (erase_subset _ _)
      inter_subset_right (by nlinarith) hSne le_rfl hε₀ (by linarith)
    rw [card_erase_of_mem hv₁] at h1
    have hV₁_ge1 := Finset.card_pos.2 ⟨v₁, hv₁⟩
    change #V₁ - 1 - (r₁ - 1) ≤ #X₁ at h1; omega
  have hY₁_card : #V₂ - r₂ ≤ #Y₁ := by
    have h1 := card_sdiff_neighbor_gt_le (A := V₂.erase v₂) hunif.symm (erase_subset _ _)
      inter_subset_right (by nlinarith) hTne le_rfl hε₀ (by linarith)
    rw [card_erase_of_mem hv₂, G.edgeDensity_comm] at h1
    have hV₂_ge1 := Finset.card_pos.2 ⟨v₂, hv₂⟩
    change #V₂ - 1 - (r₂ - 1) ≤ #Y₁ at h1; omega
  have hm25 : 25 / β + 8 < (m : ℝ) := by
    have h1 : 25 / β ≤ 25 / β ^ 3 := div_le_div_of_nonneg_left (by norm_num) (pow_pos hβ₀ 3)
      (by nlinarith [pow_le_one₀ hβ₀.le hβ₁.le (n := 2)])
    have h2 : (8 : ℝ) ≤ 8 / β ^ 3 := (le_div_iff₀ (pow_pos hβ₀ 3)).2
      (by nlinarith [pow_le_one₀ hβ₀.le hβ₁.le (n := 3)])
    have h3 : (33 : ℝ) / β ^ 3 ≤ 2000 / β ^ 3 :=
      div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hβ₀.le 3)
    linarith [add_div (25 : ℝ) 8 (β ^ 3)]
  have hX₁_dfs := dfs_bound_corner hβ₀ hεβ5 hβ₁ (hm25.trans_le hM₁) (by linarith) hl_bound hX₁_card
  have hY₁_dfs := dfs_bound_corner hβ₀ hεβ5 hβ₁ (hm25.trans_le hM₂) (by linarith) hl_bound hY₁_card
  exact exists_walk_of_dfs_sets hdisj hv₁ hv₂ (filter_subset _ _) (filter_subset _ _)
    hX₁_dfs.1 hY₁_dfs.1 hX₁_dfs.2 hY₁_dfs.2 hunif (by linarith) (by linarith) (by linarith) hl_ge2
    (fun x₁ hx₁ Q_supp hQ_len _ ↦ exists_neighbor_sdiff_insert hβ₀ hm_big hm₂ (by linarith)
      hdeg₁ (mem_filter.1 hx₁).2 hl_bound hl_ge2 hQ_len)
    (fun y_mid hy_mid Q_supp hQ_len _ ↦ exists_neighbor_sdiff_insert hβ₀ hm_big hm₁ (by linarith)
      hdeg₂ (mem_filter.1 hy_mid).2 hl_bound hl_ge2 hQ_len)

private lemma exists_walk_main_case {m l : ℕ} {V₁ V₂ : Finset V} {β ε : ℝ} {v₁ v₂ : V}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hm26 : 26 ≤ m)
    (hdisj : Disjoint V₁ V₂) (hm₁ : m ≤ #V₁) (hm₂ : m ≤ #V₂) (hε₀ : 0 < ε) (hεβ5 : ε < β / 5)
    (hunif : G.IsUniform ε V₁ V₂) (hdens : β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ))
    (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂)
    (hl_ge2 : 2 ≤ l) (hl₂ : (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β)
    (h1e₁ : 1 ≤ (#V₁ : ℝ) * ε) (h1e₂ : 1 ≤ (#V₂ : ℝ) * ε)
    (hbig_S : Nat.ceil (ε * (#V₂ : ℝ)) ≤ #((G.neighborFinset v₁ ∩ V₂).erase v₂))
    (hbig_T : Nat.ceil (ε * (#V₁ : ℝ)) ≤ #((G.neighborFinset v₂ ∩ V₁).erase v₁)) :
    ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  set r₁ := Nat.ceil (ε * (#V₁ : ℝ)); set r₂ := Nat.ceil (ε * (#V₂ : ℝ))
  have hr₁_pos : 1 ≤ r₁ := Nat.ceil_pos.2 (by linarith)
  have hr₂_pos : 1 ≤ r₂ := Nat.ceil_pos.2 (by linarith)
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := exists_subset_card_eq hbig_S
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq hbig_T
  let A := V₁ \ insert v₁ T₀; let B := V₂ \ insert v₂ S₀
  let X₁ := {x ∈ A | (0 : ℝ) < (#(G.neighborFinset x ∩ S₀) : ℝ)}
  let Y₁ := {y ∈ B | (0 : ℝ) < (#(G.neighborFinset y ∩ T₀) : ℝ)}
  have hA_card : #A = #V₁ - (r₁ + 1) := by
    rw [card_sdiff_of_subset (insert_subset_iff.2 ⟨hv₁,
      hT₀_sub.trans ((erase_subset _ _).trans inter_subset_right)⟩),
      card_insert_of_notMem (fun h ↦ (mem_erase.1 (hT₀_sub h)).1 rfl), hT₀_card]
  have hB_card : #B = #V₂ - (r₂ + 1) := by
    rw [card_sdiff_of_subset (insert_subset_iff.2 ⟨hv₂,
      hS₀_sub.trans ((erase_subset _ _).trans inter_subset_right)⟩),
      card_insert_of_notMem (fun h ↦ (mem_erase.1 (hS₀_sub h)).1 rfl), hS₀_card]
  have hX₁_card : #V₁ - 2 * r₁ ≤ #X₁ := by
    have h1 := card_sdiff_neighbor_gt_le (A := A) hunif sdiff_subset
      (hS₀_sub.trans ((erase_subset _ _).trans inter_subset_right))
      (by rw [mul_comm]; exact (Nat.le_ceil _).trans (Nat.cast_le.2 hS₀_card.symm.le))
      (card_pos.1 (hS₀_card ▸ hr₂_pos)) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      hε₀ (by linarith)
    change #A - (r₁ - 1) ≤ #X₁ at h1; omega
  have hY₁_card : #V₂ - 2 * r₂ ≤ #Y₁ := by
    have h1 := card_sdiff_neighbor_gt_le (A := B) hunif.symm sdiff_subset
      (hT₀_sub.trans ((erase_subset _ _).trans inter_subset_right))
      (by rw [mul_comm]; exact (Nat.le_ceil _).trans (Nat.cast_le.2 hT₀_card.symm.le))
      (card_pos.1 (hT₀_card ▸ hr₁_pos))
      (mul_nonneg (by rw [G.edgeDensity_comm]; linarith) (Nat.cast_nonneg _)) hε₀ (by linarith)
    change #B - (r₂ - 1) ≤ #Y₁ at h1; omega
  obtain ⟨h4r₁, hl_m₁⟩ := le_sub_four_mul_ceil hβ₀ hβ₁ hε₀ hεβ5 hm26 hm₁ (by linarith) hl_ge2 hl₂
  obtain ⟨h4r₂, hl_m₂⟩ := le_sub_four_mul_ceil hβ₀ hβ₁ hε₀ hεβ5 hm26 hm₂ (by linarith) hl_ge2 hl₂
  change 4 * r₁ ≤ #V₁ at h4r₁; change l - 2 ≤ #V₁ - 4 * r₁ at hl_m₁
  change 4 * r₂ ≤ #V₂ at h4r₂; change l - 2 ≤ #V₂ - 4 * r₂ at hl_m₂
  have hX₁_sub : X₁ ⊆ V₁.erase v₁ := fun x hx ↦
    mem_erase.2 ⟨fun h ↦ (mem_sdiff.1 (mem_filter.1 hx).1).2 (h ▸ mem_insert_self _ _),
      (mem_sdiff.1 (mem_filter.1 hx).1).1⟩
  have hY₁_sub : Y₁ ⊆ V₂.erase v₂ := fun y hy ↦
    mem_erase.2 ⟨fun h ↦ (mem_sdiff.1 (mem_filter.1 hy).1).2 (h ▸ mem_insert_self _ _),
      (mem_sdiff.1 (mem_filter.1 hy).1).1⟩
  exact exists_walk_of_dfs_sets hdisj hv₁ hv₂ hX₁_sub hY₁_sub (by omega) (by omega)
    (by omega) (by omega) hunif (by linarith) (by linarith) (by linarith) hl_ge2
    (fun x₁ hx₁ Q_supp _ hQsupp ↦ by
      obtain ⟨y₁, hy₁⟩ := card_pos.1 <| Nat.cast_pos.1 (mem_filter.1 hx₁).2
      rw [mem_inter, G.mem_neighborFinset] at hy₁
      have hy₁S := erase_subset _ _ (hS₀_sub hy₁.2)
      refine ⟨y₁, mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 hy₁.1, hy₁S⟩,
        (mem_erase.1 (hS₀_sub hy₁.2)).1, fun h ↦ (mem_union.1 (hQsupp y₁ h)).elim
          (fun h1 ↦ Finset.disjoint_right.1 hdisj (inter_subset_right hy₁S)
            (mem_sdiff.1 (mem_filter.1 h1).1).1)
          (fun h2 ↦ (mem_sdiff.1 (mem_filter.1 h2).1).2 (mem_insert_of_mem hy₁.2))⟩)
    (fun y_mid hy_mid Q_supp _ hQsupp ↦ by
      obtain ⟨x_l, hx_l⟩ := card_pos.1 <| Nat.cast_pos.1 (mem_filter.1 hy_mid).2
      rw [mem_inter, G.mem_neighborFinset] at hx_l
      have hx_lT := erase_subset _ _ (hT₀_sub hx_l.2)
      refine ⟨x_l, mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 hx_l.1, hx_lT⟩,
        (mem_erase.1 (hT₀_sub hx_l.2)).1, fun h ↦ (mem_union.1 (hQsupp x_l h)).elim
          (fun h1 ↦ (mem_sdiff.1 (mem_filter.1 h1).1).2 (mem_insert_of_mem hx_l.2))
          (fun h2 ↦ Finset.disjoint_left.1 hdisj (inter_subset_right hx_lT)
            (mem_sdiff.1 (mem_filter.1 h2).1).1)⟩)

end RegularGraph

end RegularPairPath

namespace IsUniform

/-- **Unequal-part regular-pair odd-path embedding.** For every `β ∈ (0, 1)`, there exists `m₀`
such that for all `m > m₀`, disjoint `V₁, V₂` with `m ≤ #V₁, #V₂` forming an `ε`-uniform pair
(`0 < ε < β / 4`) of edge density at least `β / 4`, and vertices `v₁ ∈ V₁`, `v₂ ∈ V₂` with
cross-degrees at least `β * #V₂ / 5` and `β * #V₁ / 5`, every `1 ≤ l ≤ m - 5 * ε * m / β`
yields a path of length `2 * l + 1` from `v₁` to `v₂` inside `V₁ ∪ V₂`. -/
theorem exists_walk_isPath_length_two_mul_add_one_of_le {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ m₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {m : ℕ} {V₁ V₂ : Finset V} {ε : ℝ} {v₁ v₂ : V} {l : ℕ},
      m₀ < m → Disjoint V₁ V₂ → m ≤ #V₁ → m ≤ #V₂ → 0 < ε → ε < β / 4 →
      G.IsUniform ε V₁ V₂ → β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ) → v₁ ∈ V₁ → v₂ ∈ V₂ →
      β * (#V₂ : ℝ) / 5 ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ) →
      β * (#V₁ : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ) →
      1 ≤ l → (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  refine ⟨Nat.ceil (2000 / β ^ 3) + 25, ?_⟩
  intro V _ _ G _ m V₁ V₂ ε v₁ v₂ l hm hdisj hm₁ hm₂ hε₀ _ hunif hdens hv₁ hv₂
    hdeg₁ hdeg₂ hl₁ hl₂
  have hm26 : 26 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_big : 2000 / β ^ 3 < (m : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (2000 / β ^ 3) < m))
  have hεβ5 : ε < β / 5 := eps_lt_beta_div_five hm_pos hβ₀ hl₁ hl₂
  rcases eq_or_lt_of_le hl₁ with rfl | hl_ge2
  · exact exists_walk_length_three hβ₀ hm_pos hm_big hdisj hm₁ hm₂ hεβ5 hunif hdens hv₁ hv₂
      hdeg₁ hdeg₂
  · by_cases hmul₁ : (#V₁ : ℝ) * ε < 1
    · exact exists_walk_of_mul_lt_one hβ₀ hβ₁ hm_big hdisj hm₁ hm₂ hε₀ hεβ5 hunif hdens hv₁ hv₂
        hdeg₂ hl₂ hl_ge2 hmul₁
    · by_cases hmul₂ : (#V₂ : ℝ) * ε < 1
      · have hdens' : β / 4 ≤ (G.edgeDensity V₂ V₁ : ℝ) := by rw [G.edgeDensity_comm]; exact hdens
        obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_walk_of_mul_lt_one hβ₀ hβ₁ hm_big hdisj.symm
          hm₂ hm₁ hε₀ hεβ5 hunif.symm hdens' hv₂ hv₁ hdeg₁ hl₂ hl_ge2 hmul₂
        refine ⟨q.reverse, hq.reverse, by simpa using hqlen, fun w hw ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hw; simpa [union_comm] using hqsupp w hw
      · push Not at hmul₁ hmul₂
        by_cases hbig : Nat.ceil (ε * (#V₂ : ℝ)) ≤ #((G.neighborFinset v₁ ∩ V₂).erase v₂) ∧
            Nat.ceil (ε * (#V₁ : ℝ)) ≤ #((G.neighborFinset v₂ ∩ V₁).erase v₁)
        · exact exists_walk_main_case hβ₀ hβ₁ hm26 hdisj hm₁ hm₂ hε₀ hεβ5 hunif hdens hv₁ hv₂
            hl_ge2 hl₂ hmul₁ hmul₂ hbig.1 hbig.2
        · rw [not_and_or, not_le, not_le] at hbig
          exact exists_walk_corner_case hβ₀ hβ₁ hm_big hdisj hm₁ hm₂ hε₀ hεβ5 hunif hdens
            hv₁ hv₂ hdeg₁ hdeg₂ hl_ge2 hl₂ hmul₁ hmul₂ hbig

/-- **Balanced regular-pair odd-path embedding.** Specialization of
`exists_walk_isPath_length_two_mul_add_one_of_le` to `#V₁ = #V₂ = m` with cross-degree lower bounds
`β * m / 5`. -/
theorem exists_walk_isPath_length_two_mul_add_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ m₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {m : ℕ} {V₁ V₂ : Finset V} {ε : ℝ} {v₁ v₂ : V} {l : ℕ},
      m₀ < m → Disjoint V₁ V₂ → #V₁ = m → #V₂ = m → 0 < ε → ε < β / 4 →
      G.IsUniform ε V₁ V₂ → β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ) → v₁ ∈ V₁ → v₂ ∈ V₂ →
      β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ) →
      β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ) →
      1 ≤ l → (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 ∧ ∀ w ∈ p.support, w ∈ V₁ ∪ V₂ := by
  obtain ⟨m₀, hm₀⟩ := exists_walk_isPath_length_two_mul_add_one_of_le hβ₀ hβ₁
  exact ⟨m₀, fun hm hdisj h1 h2 hε₀ hεβ hunif hdens hv₁ hv₂ hdeg₁ hdeg₂ hl₁ hl₂ ↦
    hm₀ hm hdisj h1.ge h2.ge hε₀ hεβ hunif hdens hv₁ hv₂ (h2 ▸ hdeg₁) (h1 ▸ hdeg₂) hl₁ hl₂⟩

end IsUniform

/-! ### Section 4: Sharpness Counterexample for Unmatched Part-Size Degrees -/

section Sharpness

private def disconnectedStarGraph (M m : ℕ) : SimpleGraph (Fin M ⊕ Fin M) where
  Adj u v := match u, v with
    | .inl i, .inr j => (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ m) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ m) ∨
        (m + 1 ≤ i.1 ∧ m + 1 ≤ j.1)
    | .inr j, .inl i => (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ m) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ m) ∨
        (m + 1 ≤ i.1 ∧ m + 1 ≤ j.1)
    | _, _ => False
  symm.symm u v h := by cases u <;> cases v <;> simp only at h ⊢ <;> tauto
  loopless.irrefl u h := by cases u <;> simp at h

private instance instDecDisconnectedStarGraph (M m : ℕ) :
    DecidableRel (disconnectedStarGraph M m).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp only [disconnectedStarGraph] <;> infer_instance

private lemma disconnectedStarGraph_walk_closed {M m : ℕ} (hm : m < M)
    {u v : Fin M ⊕ Fin M} (p : (disconnectedStarGraph M m).Walk u v)
    (hu : u = .inl ⟨0, Nat.zero_lt_of_lt hm⟩ ∨ ∃ j : Fin M, u = .inr j ∧ 1 ≤ j.1 ∧ j.1 ≤ m) :
    v = .inl ⟨0, Nat.zero_lt_of_lt hm⟩ ∨ ∃ j : Fin M, v = .inr j ∧ 1 ≤ j.1 ∧ j.1 ≤ m := by
  induction p with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih; rcases hu with rfl | ⟨j, rfl, hj1, hjm⟩
    · cases b with
      | inl i => simp [disconnectedStarGraph] at hab
      | inr j =>
        simp only [disconnectedStarGraph] at hab
        rcases hab with ⟨-, hj1, hjm⟩ | ⟨hj0, hi1, -⟩ | ⟨hge, -⟩ <;>
          [exact Or.inr ⟨j, rfl, hj1, hjm⟩; omega; omega]
    · cases b with
      | inl i =>
        simp only [disconnectedStarGraph] at hab
        rcases hab with ⟨hi0, -, -⟩ | ⟨hj0, -, -⟩ | ⟨-, hjm'⟩ <;>
          [exact Or.inl (congrArg Sum.inl (Fin.ext hi0)); omega; omega]
      | inr k => simp [disconnectedStarGraph] at hab

private lemma card_sdiff_image_filter_le {M m : ℕ} {f : Fin M → Fin M ⊕ Fin M} :
    #((univ.image f) \ ((univ.filter fun i : Fin M ↦ m + 1 ≤ i.1).image f)) ≤ m + 1 := by
  have hsub : (univ.image f) \ ((univ.filter fun i : Fin M ↦ m + 1 ≤ i.1).image f) ⊆
      (univ.filter fun i : Fin M ↦ i.1 ≤ m).image f := fun x hx ↦ by
    rcases mem_image.1 (mem_sdiff.1 hx).1 with ⟨i, -, rfl⟩
    have hnot : ¬ (m + 1 ≤ i.1) := fun h ↦
      (mem_sdiff.1 hx).2 (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, by omega⟩, rfl⟩
  have hsub2 : (univ.filter fun i : Fin M ↦ i.1 ≤ m).image (fun i : Fin M ↦ i.1) ⊆
      Finset.range (m + 1) := fun n hn ↦ by
    rcases mem_image.1 hn with ⟨i, hi, rfl⟩
    exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hi).2)
  calc #((univ.image f) \ ((univ.filter fun i : Fin M ↦ m + 1 ≤ i.1).image f))
      ≤ #((univ.filter fun i : Fin M ↦ i.1 ≤ m).image f) := card_le_card hsub
    _ ≤ #(univ.filter fun i : Fin M ↦ i.1 ≤ m) := card_image_le
    _ = #((univ.filter fun i : Fin M ↦ i.1 ≤ m).image fun i : Fin M ↦ i.1) :=
        (card_image_of_injective _ Fin.val_injective).symm
    _ ≤ #(range (m + 1)) := card_le_card hsub2
    _ = m + 1 := card_range (m + 1)

private lemma card_deg_star_ge {M m : ℕ} (hm : m < M) {f : Fin M → Fin M ⊕ Fin M}
    (hf : Function.Injective f) (G : SimpleGraph (Fin M ⊕ Fin M)) [DecidableRel G.Adj]
    {v : Fin M ⊕ Fin M} {β : ℝ} (hβ₁ : β < 1)
    (hadj : ∀ j : Fin M, 1 ≤ j.1 → j.1 ≤ m → G.Adj v (f j)) :
    β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v ∩ univ.image f) : ℝ) := by
  have hbij : (univ.filter fun i : Fin M ↦ 1 ≤ i.1 ∧ i.1 ≤ m).image (fun i : Fin M ↦ i.1) =
      Icc 1 m := by
    ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Icc]
    exact ⟨fun ⟨i, hi, hin⟩ ↦ hin ▸ hi,
      fun ⟨hn1, hnm⟩ ↦ ⟨⟨n, hnm.trans_lt hm⟩, ⟨hn1, hnm⟩, rfl⟩⟩
  have hIcc : m ≤ #(univ.filter fun i : Fin M ↦ 1 ≤ i.1 ∧ i.1 ≤ m) := by
    rw [← card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Icc]; omega
  have hsub : (univ.filter fun i : Fin M ↦ 1 ≤ i.1 ∧ i.1 ≤ m).image f ⊆
      G.neighborFinset v ∩ univ.image f := fun y hy ↦ by
    rcases mem_image.1 hy with ⟨j, hj, rfl⟩; rw [mem_filter] at hj
    exact mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 (hadj j hj.2.1 hj.2.2),
      mem_image_of_mem _ (mem_univ _)⟩
  have : (m : ℝ) ≤ (#(G.neighborFinset v ∩ univ.image f) : ℝ) := by
    exact_mod_cast hIcc.trans ((card_image_of_injective _ hf).symm.trans_le (card_le_card hsub))
  nlinarith

private lemma card_inter_R_ge {V : Type*} [DecidableEq V] {A' V₁ R₁ : Finset V} {m M : ℕ} {β : ℝ}
    (hA' : A' ⊆ V₁) (hmiss : #(V₁ \ R₁) ≤ m + 1) (hcard : #V₁ = M)
    (heM : (200 / β) * ((m : ℝ) + 1) ≤ (M : ℝ) * (β / 8)) (hAc : (#V₁ : ℝ) * (β / 8) ≤ #A')
    (hβ₀ : 0 < β) :
    (1 - β / 200) * (#A' : ℝ) ≤ (#(A' ∩ R₁) : ℝ) ∧ (0 : ℝ) < (#A' : ℝ) := by
  have h1 : (200 / β) * ((m : ℝ) + 1) ≤ (#A' : ℝ) := by linarith [hcard ▸ hAc]
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) :=
    (by positivity : (0 : ℝ) < (200 / β) * ((m : ℝ) + 1)).trans_le h1
  have hle : (m : ℝ) + 1 ≤ (β / 200) * (#A' : ℝ) := by
    calc (m : ℝ) + 1 = (β / 200) * ((200 / β) * ((m : ℝ) + 1)) := by field_simp
      _ ≤ (β / 200) * (#A' : ℝ) := by gcongr
  have hsub : A' \ (A' ∩ R₁) ⊆ V₁ \ R₁ := fun x hx ↦ mem_sdiff.2 ⟨hA' (mem_sdiff.1 hx).1,
    fun hxR ↦ (mem_sdiff.1 hx).2 (mem_inter.2 ⟨(mem_sdiff.1 hx).1, hxR⟩)⟩
  have hsplit : #(A' ∩ R₁) + #(A' \ (A' ∩ R₁)) = #A' := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset inter_subset_left]
  have hm1 : (#(A' \ (A' ∩ R₁)) : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (card_le_card hsub).trans hmiss
  have hsp : (#(A' ∩ R₁) : ℝ) + (#(A' \ (A' ∩ R₁)) : ℝ) = (#A' : ℝ) := by exact_mod_cast hsplit
  exact ⟨by linarith, hA'_pos⟩

/-- **Sharpness counterexample**. -/
theorem exists_isUniform_not_nonempty_walk_of_le_card {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (m₀ : ℕ) :
    ∃ (M m : ℕ) (G : SimpleGraph (Fin M ⊕ Fin M)) (_ : DecidableRel G.Adj)
      (V₁ V₂ : Finset (Fin M ⊕ Fin M)) (ε : ℝ) (v₁ v₂ : Fin M ⊕ Fin M) (l : ℕ),
      m₀ < m ∧ Disjoint V₁ V₂ ∧ m ≤ #V₁ ∧ m ≤ #V₂ ∧ 0 < ε ∧ ε < β / 4 ∧
      G.IsUniform ε V₁ V₂ ∧ β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ) ∧ v₁ ∈ V₁ ∧ v₂ ∈ V₂ ∧
      β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ) ∧
      β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ) ∧
      1 ≤ l ∧ (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β ∧ IsEmpty (G.Walk v₁ v₂) := by
  let m := max (m₀ + 1) 10; let k := Nat.ceil (1600 / β ^ 2); let M := k * (m + 1)
  have hk_pos : 1 ≤ k := Nat.ceil_pos.2 (div_pos (by norm_num) (pow_pos hβ₀ 2))
  have hm_lt_M : m < M := by have : m + 1 ≤ k * (m + 1) := Nat.le_mul_of_pos_left _ hk_pos; omega
  have hM_pos : 0 < M := by omega
  let G := disconnectedStarGraph M m
  let V₁ : Finset (Fin M ⊕ Fin M) := univ.image Sum.inl
  let V₂ : Finset (Fin M ⊕ Fin M) := univ.image Sum.inr
  let v₁ : Fin M ⊕ Fin M := .inl ⟨0, hM_pos⟩; let v₂ : Fin M ⊕ Fin M := .inr ⟨0, hM_pos⟩
  let ε := β / 8
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    rcases mem_image.1 hx₁ with ⟨a, -, rfl⟩; rcases mem_image.1 hx₂ with ⟨b, -, h⟩; cases h
  have hcard₁ : #V₁ = M := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hcard₂ : #V₂ = M := by
    rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  let R₁ : Finset (Fin M ⊕ Fin M) := (univ.filter fun i : Fin M ↦ m + 1 ≤ i.1).image Sum.inl
  let R₂ : Finset (Fin M ⊕ Fin M) := (univ.filter fun j : Fin M ↦ m + 1 ≤ j.1).image Sum.inr
  have hdens_low : ∀ A' ⊆ V₁, ∀ B' ⊆ V₂, (#V₁ : ℝ) * ε ≤ #A' → (#V₂ : ℝ) * ε ≤ #B' →
      1 - β / 100 < (G.edgeDensity A' B' : ℝ) := by
    intro A' hA' B' hB' hAc hBc
    have heM : (200 / β) * ((m : ℝ) + 1) ≤ (M : ℝ) * (β / 8) := by
      calc (200 / β) * ((m : ℝ) + 1)
          = (1600 / β ^ 2) * ((m : ℝ) + 1) * (β / 8) := by field_simp; ring
        _ ≤ (k : ℝ) * ((m : ℝ) + 1) * (β / 8) := by gcongr; exact Nat.le_ceil _
        _ = (M : ℝ) * (β / 8) := by push_cast [M]; rfl
    obtain ⟨hA'R, hA'_pos⟩ := card_inter_R_ge hA' card_sdiff_image_filter_le hcard₁ heM hAc hβ₀
    obtain ⟨hB'R, hB'_pos⟩ := card_inter_R_ge hB' card_sdiff_image_filter_le hcard₂ heM hBc hβ₀
    have hinter_sub : (A' ∩ R₁) ×ˢ (B' ∩ R₂) ⊆ G.interedges A' B' := by
      intro ⟨x, y⟩ hxy; rcases mem_product.1 hxy with ⟨hx, hy⟩
      rcases mem_inter.1 hx with ⟨hxA', hxR⟩; rcases mem_inter.1 hy with ⟨hyB', hyR⟩
      rcases mem_image.1 hxR with ⟨i, hi, rfl⟩; rcases mem_image.1 hyR with ⟨j, hj, rfl⟩
      exact G.mem_interedges_iff.2
        ⟨hxA', hyB', Or.inr (Or.inr ⟨(mem_filter.1 hi).2, (mem_filter.1 hj).2⟩)⟩
    have hcard_e : ((1 - β / 200) * (#A' : ℝ)) * ((1 - β / 200) * (#B' : ℝ)) ≤
        (#(G.interedges A' B') : ℝ) :=
      (mul_le_mul hA'R hB'R (mul_nonneg (by linarith) hB'_pos.le) (by positivity)).trans
        (by exact_mod_cast (card_product _ _).symm.trans_le (card_le_card hinter_sub))
    have hd_ge : (1 - β / 200) ^ 2 ≤ (G.edgeDensity A' B' : ℝ) := by
      have hcard_eq := G.card_mul_card_mul_edgeDensity_real A' B'
      nlinarith [mul_pos hA'_pos hB'_pos]
    nlinarith [sq_pos_of_pos hβ₀]
  have hdens_V := hdens_low V₁ Subset.rfl V₂ Subset.rfl
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by dsimp [ε]; linarith))
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by dsimp [ε]; linarith))
  have hunif : G.IsUniform ε V₁ V₂ := fun A' hA' B' hB' hAc hBc ↦ by
    have h1 := hdens_low A' hA' B' hB' hAc hBc
    have h2 : (G.edgeDensity A' B' : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A' B'
    have h3 : (G.edgeDensity V₁ V₂ : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one V₁ V₂
    rw [abs_sub_lt_iff]; dsimp [ε]; constructor <;> linarith
  have hemp : IsEmpty (G.Walk v₁ v₂) := ⟨fun p ↦ by
    rcases disconnectedStarGraph_walk_closed hm_lt_M p (Or.inl rfl) with h | ⟨j, h, hj1, _⟩
    · dsimp [v₂] at h; cases h
    · dsimp [v₂] at h; cases h; simp at hj1⟩
  refine ⟨M, m, G, instDecDisconnectedStarGraph M m, V₁, V₂, ε, v₁, v₂, 1,
    by omega, hdisj, by rw [hcard₁]; exact hm_lt_M.le, by rw [hcard₂]; exact hm_lt_M.le,
    by dsimp [ε]; positivity, by dsimp [ε]; linarith, hunif, by linarith,
    mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
    card_deg_star_ge hm_lt_M Sum.inr_injective G hβ₁ (fun j hj1 hjm ↦ Or.inl ⟨rfl, hj1, hjm⟩),
    card_deg_star_ge hm_lt_M Sum.inl_injective G hβ₁
      (fun i hi1 him ↦ Or.inr (Or.inl ⟨rfl, hi1, him⟩)),
    le_rfl, ?_, hemp⟩
  have h38 : 5 * ε * (m : ℝ) / β = 5 / 8 * (m : ℝ) := by dsimp [ε]; field_simp
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10 ≤ m)
  push_cast; linarith

/-- **Refutation of the unguarded unequal-part statement**. -/
theorem not_exists_walk_isPath_of_le_card_of_deg_m {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ¬ ∃ m₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {m : ℕ} {V₁ V₂ : Finset V} {ε : ℝ} {v₁ v₂ : V} {l : ℕ},
      m₀ < m → Disjoint V₁ V₂ → m ≤ #V₁ → m ≤ #V₂ → 0 < ε → ε < β / 4 →
      G.IsUniform ε V₁ V₂ → β / 4 ≤ (G.edgeDensity V₁ V₂ : ℝ) → v₁ ∈ V₁ → v₂ ∈ V₂ →
      β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₁ ∩ V₂) : ℝ) →
      β * (m : ℝ) / 5 ≤ (#(G.neighborFinset v₂ ∩ V₁) : ℝ) →
      1 ≤ l → (l : ℝ) ≤ (m : ℝ) - 5 * ε * (m : ℝ) / β →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = 2 * l + 1 := by
  rintro ⟨m₀, hm₀⟩
  obtain ⟨M, m, G, instG, V₁, V₂, ε, v₁, v₂, l, hm, hdisj, hm₁, hm₂, hε₀, hεβ, hunif, hdens,
    hv₁, hv₂, hdeg₁, hdeg₂, hl₁, hl₂, hemp⟩ :=
    exists_isUniform_not_nonempty_walk_of_le_card hβ₀ hβ₁ m₀
  exact hemp.false (hm₀ hm hdisj hm₁ hm₂ hε₀ hεβ hunif hdens hv₁ hv₂ hdeg₁ hdeg₂ hl₁ hl₂).choose

end Sharpness

end SimpleGraph
