module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.Ramsey.StahlMatching
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Connectivity, Circumference, and Matching Numbers of Extremal Split Graphs

This module establishes, under standard Lean axioms, canonical structural properties of the
extremal split graphs `SimpleGraph.extremalSplitGraph` ($H_{n,k,a}$): absence of cycles of
length at least $k$, $2$-vertex-connectivity, exact matching number $\lfloor k / 2 \rfloor$,
matching number after deleting a hub vertex, and concrete sharpness witnesses.

## Main declarations

* `SimpleGraph.isLongCycleFree_extremalSplitGraph`: for $1 \le a$ and $2a + 1 \le k$,
  $H_{n,k,a}$ has no cycle of length at least $k$.
* `SimpleGraph.isVertexConnected_two_extremalSplitGraph`: for $2 \le a$, $2a + 1 \le k$, and
  $k \le n$, $H_{n,k,a}$ is $2$-vertex-connected.
* `SimpleGraph.matchingNumber_extremalSplitGraph`: for $2a + 1 \le k \le n$, the matching
  number of $H_{n,k,a}$ equals $\lfloor k / 2 \rfloor$.
* `SimpleGraph.matchingNumber_extremalSplitGraph_delete_partA`: deleting a hub vertex of
  $H_{n,k,a}$ reduces its matching number to $\lfloor k / 2 \rfloor - 1$.
* `SimpleGraph.extremalSplitGraph_six_five_two_witness`,
  `SimpleGraph.extremalSplitGraph_seven_six_two_witness`: concrete non-vacuity and sharpness
  witnesses.
-/

public section

namespace SimpleGraph

private lemma getVert_inj_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    Function.Injective (fun i : Fin c.length ↦ c.getVert i.1) := by
  intro i j hij
  have hnd : c.support.dropLast.Nodup := by
    have hrot := hc.support_nodup
    have hsup : c.support = u :: c.support.tail := by cases c <;> simp
    have hlast : c.support.getLast (Walk.support_ne_nil c) = u := Walk.getLast_support c
    have h1 : c.support.dropLast ++ [u] = c.support := by
      have h := List.dropLast_append_getLast (Walk.support_ne_nil c)
      rwa [hlast] at h
    have h2 : (c.support.dropLast ++ [u]).Perm (c.support.tail ++ [u]) := by
      rw [h1, hsup]
      simpa using (List.perm_append_singleton u c.support.tail).symm
    exact ((List.perm_append_right_iff [u]).mp h2).nodup_iff.mpr hrot
  have hi : i.1 < c.support.dropLast.length := by
    rw [List.length_dropLast, Walk.length_support]; omega
  have hj : j.1 < c.support.dropLast.length := by
    rw [List.length_dropLast, Walk.length_support]; omega
  have hgi : c.support.dropLast[i.1] = c.getVert i.1 := by
    rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem c (by omega)]
  have hgj : c.support.dropLast[j.1] = c.getVert j.1 := by
    rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem c (by omega)]
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by rw [hgi, hgj]; exact hij))

private lemma adj_getVert_mod_succ {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (i : Fin c.length) :
    G.Adj (c.getVert i.1) (c.getVert ((i.1 + 1) % c.length)) := by
  have h3 := hc.three_le_length
  by_cases hlt : i.1 + 1 < c.length
  · rw [Nat.mod_eq_of_lt hlt]
    exact c.adj_getVert_succ (by omega)
  · have hi : i.1 + 1 = c.length := by omega
    rw [hi, Nat.mod_self, Walk.getVert_zero]
    have hstep := c.adj_getVert_succ (show i.1 < c.length by omega)
    rwa [hi, Walk.getVert_length] at hstep

/-- For $1 \le a$ and $2a + 1 \le k$, the extremal split graph $H_{n,k,a}$ has no cycle of length
at least $k$. -/
theorem isLongCycleFree_extremalSplitGraph {n k a : ℕ} (ha : 1 ≤ a) (hka : 2 * a + 1 ≤ k) :
    (extremalSplitGraph n k a).IsLongCycleFree k := by
  intro u c hc
  set L := c.length
  have hL3 : 3 ≤ L := hc.three_le_length
  have hinj := getVert_inj_of_isCycle hc
  let f : Fin L → Fin n := fun i ↦ c.getVert i.1
  let Ac : Finset (Fin L) := Finset.univ.filter fun i ↦ (f i).1 < a
  let Cc : Finset (Fin L) := Finset.univ.filter fun i ↦ a ≤ (f i).1 ∧ (f i).1 < k - a
  let Bc : Finset (Fin L) := Finset.univ.filter fun i ↦ k - a ≤ (f i).1
  have hAc_le : Ac.card ≤ a := by
    calc Ac.card ≤ (Finset.range a).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin L ↦ (f i).1) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
          · intro i _ j _ hij; exact hinj (Fin.ext hij)
      _ = a := Finset.card_range a
  have hCc_le : Cc.card ≤ k - 2 * a := by
    calc Cc.card ≤ (Finset.Ico a (k - a)).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin L ↦ (f i).1) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hi.2)
          · intro i _ j _ hij; exact hinj (Fin.ext hij)
      _ = k - 2 * a := by rw [Nat.card_Ico]; omega
  have hsum : Ac.card + Cc.card + Bc.card = L := by
    have h1 : Disjoint Ac Cc := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Ac, Cc, Finset.mem_filter] at hi1 hi2; omega
    have h2 : Disjoint (Ac ∪ Cc) Bc := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Ac, Cc, Bc, Finset.mem_union, Finset.mem_filter] at hi1 hi2; omega
    have hun : (Ac ∪ Cc) ∪ Bc = Finset.univ := by
      ext i
      simp only [Ac, Cc, Bc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hun,
      Finset.card_univ, Fintype.card_fin]
  let nxt : Fin L → Fin L := fun i ↦ ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let prv : Fin L → Fin L := fun i ↦ ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hnxt_prv : ∀ i : Fin L, nxt (prv i) = i := fun i ↦ Fin.ext <| by
    change ((i.1 + L - 1) % L + 1) % L = i.1
    by_cases hi : i.1 = 0
    · have hsub : 0 + L - 1 = L - 1 := by omega
      rw [hi, hsub, Nat.mod_eq_of_lt (show L - 1 < L by omega),
        Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have h1 : i.1 + L - 1 = (i.1 - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < L by omega),
        Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]
  have hprv_nxt : ∀ i : Fin L, prv (nxt i) = i := fun i ↦ Fin.ext <| by
    change ((i.1 + 1) % L + L - 1) % L = i.1
    by_cases hlt : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : i.1 + 1 + L - 1 = i.1 + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have hi : i.1 + 1 = L := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hnxt_inj : Function.Injective nxt := Function.LeftInverse.injective hprv_nxt
  have hprv_inj : Function.Injective prv := Function.LeftInverse.injective hnxt_prv
  have hnxt_mem : ∀ i ∈ Bc, nxt i ∈ Ac := by
    intro i hi
    simp only [Bc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hadj := adj_getVert_mod_succ hc i
    rw [extremalSplitGraph_adj] at hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (c.getVert ((i.1 + 1) % L)).1 < a
    have hfi : k - a ≤ (c.getVert i.1).1 := hi
    have hstep := hadj.2
    dsimp only [L] at hstep ⊢
    omega
  have hprv_mem : ∀ i ∈ Bc, prv i ∈ Ac := by
    intro i hi
    simp only [Bc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hadj := adj_getVert_mod_succ hc (prv i)
    have hmod : ((prv i).1 + 1) % L = i.1 := congrArg Fin.val (hnxt_prv i)
    rw [hmod] at hadj
    rw [extremalSplitGraph_adj] at hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfi : k - a ≤ (c.getVert i.1).1 := hi
    change (c.getVert (prv i).1).1 < a
    omega
  have hBc_le_Ac : Bc.card ≤ Ac.card :=
    Finset.card_le_card_of_injOn nxt (fun i hi ↦ Finset.mem_coe.mpr (hnxt_mem i hi))
      (fun _ _ _ _ h ↦ hnxt_inj h)
  by_cases hlt : Bc.card < a
  · omega
  · have hBc_eq : Bc.card = a := by omega
    have hAc_eq : Ac.card = a := by omega
    have hprv_img : Bc.image prv = Ac := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        exact hprv_mem i hi
      · rw [Finset.card_image_of_injective _ hprv_inj, hBc_eq, hAc_eq]
    have hclosed : ∀ i ∈ Ac ∪ Bc, nxt i ∈ Ac ∪ Bc := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiA | hiB
      · rw [← hprv_img] at hiA
        rcases Finset.mem_image.mp hiA with ⟨j, hjB, rfl⟩
        rw [hnxt_prv]
        exact Finset.mem_union_right _ hjB
      · exact Finset.mem_union_left _ (hnxt_mem i hiB)
    have hBc_ne : Bc.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hBc_ne
    have hiter : ∀ d : ℕ, (⟨(i₀.1 + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ Ac ∪ Bc := by
      intro d
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt i₀.2] using Finset.mem_union_right Ac hi₀
      | succ d ih =>
        have hstep := hclosed _ ih
        have hEq : nxt ⟨(i₀.1 + d) % L, Nat.mod_lt _ (by omega)⟩ =
            ⟨(i₀.1 + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
          change ((i₀.1 + d) % L + 1) % L = (i₀.1 + (d + 1)) % L
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rwa [hEq] at hstep
    have hall : Ac ∪ Bc = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      have hmem := hiter (j.1 + L - i₀.1)
      have hEq : (⟨(i₀.1 + (j.1 + L - i₀.1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j :=
        Fin.ext <| by
          have hadd : i₀.1 + (j.1 + L - i₀.1) = j.1 + L := by omega
          change (i₀.1 + (j.1 + L - i₀.1)) % L = j.1
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      rwa [hEq] at hmem
    have hL_le : L ≤ Ac.card + Bc.card := by
      calc L = (Finset.univ : Finset (Fin L)).card := by simp
        _ = (Ac ∪ Bc).card := by rw [hall]
        _ ≤ Ac.card + Bc.card := Finset.card_union_le Ac Bc
    omega

/-- For $2 \le a$, $2a + 1 \le k$, and $k \le n$, the extremal split graph $H_{n,k,a}$ is
$2$-vertex-connected. -/
theorem isVertexConnected_two_extremalSplitGraph {n k a : ℕ} (ha : 2 ≤ a) (hka : 2 * a + 1 ≤ k)
    (hn : k ≤ n) : (extremalSplitGraph n k a).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · have h3 : 3 ≤ n := by omega
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast h3
  · intro s hs
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := by
      intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    have hex : ∃ w : Fin n, w.1 < a ∧ w ∉ s := by
      by_cases h0 : v0 ∈ s
      · by_cases h1 : v1 ∈ s
        · exfalso
          have hsub : ({v0, v1} : Set (Fin n)) ⊆ s := by
            intro x hx; rcases hx with rfl | rfl <;> assumption
          have h2 : (2 : ℕ∞) ≤ s.encard := by
            calc (2 : ℕ∞) = ({v0, v1} : Set (Fin n)).encard := by
                  rw [Set.encard_pair hv01]
              _ ≤ s.encard := Set.encard_le_encard hsub
          exact not_le_of_gt hs h2
        · exact ⟨v1, by dsimp [v1]; omega, h1⟩
      · exact ⟨v0, by dsimp [v0]; omega, h0⟩
    obtain ⟨w, hwa, hws⟩ := hex
    have hreach : ∀ u : (sᶜ : Set (Fin n)),
        ((extremalSplitGraph n k a).induce sᶜ).Reachable ⟨w, hws⟩ u := by
      intro u
      by_cases huw : u.1 = w
      · have : u = ⟨w, hws⟩ := Subtype.ext huw
        rw [this]
      · refine Adj.reachable ?_
        rw [induce_adj, extremalSplitGraph_adj]
        exact ⟨Ne.symm huw, Or.inl hwa⟩
    intro u v
    exact (hreach u).symm.trans (hreach v)

/-- For $2a + 1 \le k \le n$, the matching number of $H_{n,k,a}$ equals $\lfloor k / 2 \rfloor$. -/
theorem matchingNumber_extremalSplitGraph {n k a : ℕ} (hka : 2 * a + 1 ≤ k) (hn : k ≤ n) :
    (extremalSplitGraph n k a).matchingNumber = k / 2 := by
  apply le_antisymm
  · rw [matchingNumber_le_iff]
    intro j hj
    rcases cliqueUnion_two_isContained_iff.mp hj with ⟨f, g, hf, hg, hfg, hadj⟩
    let S_A : Finset (Fin j) := Finset.univ.filter fun i ↦ (f i).1 < a ∨ (g i).1 < a
    let S_C : Finset (Fin j) := Finset.univ.filter fun i ↦ ¬ ((f i).1 < a ∨ (g i).1 < a)
    have htot : S_A.card + S_C.card = j := by
      have hdisj : Disjoint S_A S_C := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [S_A, S_C, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hun : S_A ∪ S_C = Finset.univ := by
        ext i; simp only [S_A, S_C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    have hSA_le : S_A.card ≤ a := by
      let φ : Fin j → ℕ := fun i ↦ if (f i).1 < a then (f i).1 else (g i).1
      calc S_A.card ≤ (Finset.range a).card := by
            refine Finset.card_le_card_of_injOn φ ?_ ?_
            · intro i hi
              rw [Finset.mem_coe, Finset.mem_filter] at hi
              simp only [Finset.mem_coe, Finset.mem_range, φ]
              split_ifs with h1
              · exact h1
              · exact hi.2.resolve_left h1
            · intro i₁ _ i₂ _ heq
              dsimp [φ] at heq
              split_ifs at heq with h1 h2 h2
              · exact hf (Fin.ext heq)
              · exact absurd (Fin.ext heq) (hfg i₁ i₂)
              · exact absurd (Fin.ext heq.symm) (hfg i₂ i₁)
              · exact hg (Fin.ext heq)
        _ = a := Finset.card_range a
    have hSC_le : 2 * S_C.card ≤ k - 2 * a := by
      let imgF := S_C.image f
      let imgG := S_C.image g
      have hdisj : Disjoint imgF imgG := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨i', _, heq⟩
        exact hfg i i' heq.symm
      have hsub : imgF ∪ imgG ⊆ extremalSplitGraphPartC n k a := by
        intro x hx
        rw [mem_extremalSplitGraphPartC]
        rcases Finset.mem_union.mp hx with hxF | hxG
        · rcases Finset.mem_image.mp hxF with ⟨i, hi, rfl⟩
          simp only [S_C, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
          have h := hadj i; rw [extremalSplitGraph_adj] at h; omega
        · rcases Finset.mem_image.mp hxG with ⟨i, hi, rfl⟩
          simp only [S_C, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
          have h := hadj i; rw [extremalSplitGraph_adj] at h; omega
      have hcard : 2 * S_C.card = (imgF ∪ imgG).card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf,
          Finset.card_image_of_injective _ hg]; omega
      rw [hcard]
      exact (Finset.card_le_card hsub).trans (by rw [card_extremalSplitGraphPartC (by omega)])
    omega
  · rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
    let f : Fin (k / 2) → Fin n := fun i ↦
      if h : i.1 < a then ⟨i.1, by omega⟩ else ⟨a + 2 * (i.1 - a), by omega⟩
    let g : Fin (k / 2) → Fin n := fun i ↦
      if h : i.1 < a then ⟨k - a + i.1, by omega⟩ else ⟨a + 2 * (i.1 - a) + 1, by omega⟩
    refine ⟨f, g, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hval := congrArg Fin.val hij
      dsimp only [f] at hval
      split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega)
    · intro i j hij
      have hval := congrArg Fin.val hij
      dsimp only [g] at hval
      split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega)
    · intro i j hij
      have hval := congrArg Fin.val hij
      dsimp only [f, g] at hval
      split_ifs at hval <;> simp only at hval <;> omega
    · intro i
      rw [extremalSplitGraph_adj]
      dsimp only [f, g]
      split_ifs with h
      · refine ⟨fun heq ↦ ?_, Or.inl (by simpa using h)⟩
        have := congrArg Fin.val heq; simp only at this; omega
      · refine ⟨fun heq ↦ ?_, Or.inr (Or.inr ⟨by simp only; omega, by simp only; omega⟩)⟩
        have := congrArg Fin.val heq; simp only at this; omega

/-- Deleting a vertex $v$ from the hub part $A$ of $H_{n,k,a}$ reduces the matching number by $1$,
to $\lfloor k / 2 \rfloor - 1$. -/
theorem matchingNumber_extremalSplitGraph_delete_partA {n k a : ℕ} (ha : 1 ≤ a)
    (hka : 2 * a + 1 ≤ k) (hn : k ≤ n) (v : Fin n) (hv : v.1 < a) :
    ((extremalSplitGraph n k a).induce ({v}ᶜ : Set (Fin n))).matchingNumber = k / 2 - 1 := by
  let toFun : ({v}ᶜ : Set (Fin n)) → Fin (n - 1) := fun u ↦
    if h : u.1.1 < v.1 then ⟨u.1.1, by omega⟩ else ⟨u.1.1 - 1, by
      have hne : u.1 ≠ v := u.2; have := Fin.val_ne_of_ne hne; omega⟩
  let invFun : Fin (n - 1) → ({v}ᶜ : Set (Fin n)) := fun j ↦
    if h : j.1 < v.1 then ⟨⟨j.1, by omega⟩, fun heq ↦ by
      have := congrArg Fin.val heq; dsimp at this; omega⟩
    else ⟨⟨j.1 + 1, by omega⟩, fun heq ↦ by
      have := congrArg Fin.val heq; dsimp at this; omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro ⟨u, hu⟩
    have hne : u.1 ≠ v.1 := fun h ↦ hu (Fin.ext h)
    apply Subtype.ext; apply Fin.ext
    by_cases h1 : u.1 < v.1
    · simp only [toFun, invFun, h1, ↓reduceDIte]
    · have h2 : ¬ (u.1 - 1 < v.1) := by omega
      simp only [toFun, invFun, h1, h2, ↓reduceDIte]; omega
  have hright : Function.RightInverse invFun toFun := by
    intro j
    apply Fin.ext
    by_cases h1 : j.1 < v.1
    · simp only [toFun, invFun, h1, ↓reduceDIte]
    · have h2 : ¬ (j.1 + 1 < v.1) := by omega
      simp only [toFun, invFun, h1, h2, ↓reduceDIte]; omega
  let e : ((extremalSplitGraph n k a).induce ({v}ᶜ : Set (Fin n))) ≃g
      extremalSplitGraph (n - 1) (k - 2) (a - 1) :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        have hne1 : u₁.1 ≠ v.1 := fun h ↦ hu₁ (Fin.ext h)
        have hne2 : u₂.1 ≠ v.1 := fun h ↦ hu₂ (Fin.ext h)
        change (extremalSplitGraph (n - 1) (k - 2) (a - 1)).Adj
            (toFun ⟨u₁, hu₁⟩) (toFun ⟨u₂, hu₂⟩) ↔
          (extremalSplitGraph n k a).Adj u₁ u₂
        rw [extremalSplitGraph_adj, extremalSplitGraph_adj]
        dsimp only [toFun]
        split_ifs <;>
          simp only [ne_eq, Fin.ext_iff] <;>
          constructor <;> intro h <;> exact ⟨by omega, by omega⟩ }
  rw [e.matchingNumber_eq, matchingNumber_extremalSplitGraph (by omega) (by omega)]
  omega

/-- Concrete non-vacuity and sharpness witness for $H_{6,5,2}$: it is $2$-vertex-connected,
$C_{\ge 5}$-free, has matching number $2$, $9$ edges, and $4$ triangles. -/
theorem extremalSplitGraph_six_five_two_witness :
    (extremalSplitGraph 6 5 2).IsVertexConnected 2 ∧
    (extremalSplitGraph 6 5 2).IsLongCycleFree 5 ∧
    (extremalSplitGraph 6 5 2).matchingNumber = 2 ∧
    ((extremalSplitGraph 6 5 2).cliqueFinset 2).card = 9 ∧
    ((extremalSplitGraph 6 5 2).cliqueFinset 3).card = 4 := by
  refine ⟨isVertexConnected_two_extremalSplitGraph (by omega) (by omega) (by omega),
    isLongCycleFree_extremalSplitGraph (by omega) (by omega),
    matchingNumber_extremalSplitGraph (by omega) (by omega), ?_, ?_⟩
  · rw [card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
      extremalCliqueCount_eq_of_le (by omega) (by omega)]
    decide
  · rw [card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
      extremalCliqueCount_eq_of_le (by omega) (by omega)]
    decide

/-- Concrete non-vacuity and sharpness witness for $H_{7,6,2}$: it is $2$-vertex-connected,
$C_{\ge 6}$-free, has matching number $3$ (dropping to $2$ after deleting hub vertex $0$),
and has $7$ triangles. -/
theorem extremalSplitGraph_seven_six_two_witness :
    (extremalSplitGraph 7 6 2).IsVertexConnected 2 ∧
    (extremalSplitGraph 7 6 2).IsLongCycleFree 6 ∧
    (extremalSplitGraph 7 6 2).matchingNumber = 3 ∧
    ((extremalSplitGraph 7 6 2).induce ({(0 : Fin 7)}ᶜ : Set (Fin 7))).matchingNumber = 2 ∧
    ((extremalSplitGraph 7 6 2).cliqueFinset 3).card = 7 := by
  refine ⟨isVertexConnected_two_extremalSplitGraph (by omega) (by omega) (by omega),
    isLongCycleFree_extremalSplitGraph (by omega) (by omega),
    matchingNumber_extremalSplitGraph (by omega) (by omega),
    matchingNumber_extremalSplitGraph_delete_partA (by omega) (by omega) (by omega) 0 (by decide),
    ?_⟩
  rw [card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
    extremalCliqueCount_eq_of_le (by omega) (by omega)]
  decide

end SimpleGraph
