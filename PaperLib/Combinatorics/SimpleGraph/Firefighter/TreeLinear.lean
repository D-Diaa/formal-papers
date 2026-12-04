/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.Basic
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Distance-Path-Restricted Firefighting on Trees with Singleton Fire

Exact structural characterization and linear-time computable solver for `DPRMVS(T, {u}; b, d)` on
finite trees `T` with a single initial burning vertex `{u}` and arbitrary movement bound `d : ℕ∞`:

1. **Top-`b` Branch Characterization (`SimpleGraph.maxVerticesSavedPath_tree_singleton`)**:
   Under path restrictions with singleton initial fire `{u}`, no firefighter can cross the burning
   vertex `u` after turn `0`, so `maxVerticesSavedPath T {u} b d` equals the sum of the
   `min b (T.degree u)` largest component sizes `(T.bridgeReachSet v u).ncard`
   (`v ∈ T.neighborFinset u`), independent of `d`.
2. **Linear-Time Computable Algorithm (`SimpleGraph.treeDprSolve`)**:
   Given an adjacency-list representation `A : AdjListGraph n` of a finite tree `T` on `Fin n`, a
   single disjoint-branch BFS pass over neighbors of `u` followed by linear-time bucket top-`b`
   selection (`SimpleGraph.bucketTopKSum`) computes `maxVerticesSavedPath T {u} b d` with explicit
   linear work bound `≤ 4 * n`.

## Main declarations

- **Top-`b` sum API**: `SimpleGraph.topKSum`, `SimpleGraph.topKSum_def`,
  `SimpleGraph.topKSum_perm`, `SimpleGraph.sum_le_topKSum_of_sub_multiset`.
- **Tree characterization**: `SimpleGraph.maxVerticesSavedPath_tree_singleton`.
- **Linear-time adjacency-list solver**: `SimpleGraph.treeBranchBfsLoop`,
  `SimpleGraph.treeBranchSizesLoop`, `SimpleGraph.treeBranchSizes`, `SimpleGraph.bucketTopKSum`,
  `SimpleGraph.treeDprSolve`, `SimpleGraph.treeDprSolve_def`, `SimpleGraph.treeDprSolve_spec`.
- **Concrete witnesses**: `SimpleGraph.treeDprSolve_pathGraph_five_two`,
  `SimpleGraph.treeDprSolve_pathGraph_six_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Top-`b` Sum Combinatorial API -/

section TopKSum

/-- Descending comparator on `ℕ` for `List.mergeSort`. -/
def descLe (x y : ℕ) : Bool := decide (y ≤ x)

lemma descLe_def (x y : ℕ) : descLe x y = decide (y ≤ x) := rfl

@[simp]
lemma descLe_eq_true (x y : ℕ) : descLe x y = true ↔ y ≤ x := decide_eq_true_iff

private lemma descLe_total (a b : ℕ) : (descLe a b || descLe b a) = true := by
  simp only [descLe, Bool.or_eq_true, decide_eq_true_eq]
  exact Nat.le_total b a

private lemma descLe_trans {a b c : ℕ} (hab : descLe a b = true) (hbc : descLe b c = true) :
    descLe a c = true := by
  simp only [descLe, decide_eq_true_eq] at hab hbc ⊢
  exact hbc.trans hab

private lemma descLe_antisymm {a b : ℕ} (hab : descLe a b = true) (hba : descLe b a = true) :
    a = b := by
  simp only [descLe, decide_eq_true_eq] at hab hba
  exact le_antisymm hba hab

/-- Sum of the `b` largest elements of a list `L : List ℕ` (summing all elements if
`L.length ≤ b`). -/
def topKSum (b : ℕ) (L : List ℕ) : ℕ :=
  ((L.mergeSort descLe).take b).sum

lemma topKSum_def (b : ℕ) (L : List ℕ) :
    topKSum b L = ((L.mergeSort descLe).take b).sum := rfl

@[simp]
theorem topKSum_nil (b : ℕ) : topKSum b [] = 0 := by
  simp [topKSum_def]

@[simp]
theorem topKSum_zero (L : List ℕ) : topKSum 0 L = 0 := by
  simp [topKSum_def]

private lemma pairwise_mergeSort_descLe (L : List ℕ) :
    (L.mergeSort descLe).Pairwise (fun x y ↦ descLe x y = true) :=
  List.pairwise_mergeSort (le := descLe) (fun _ _ _ ↦ descLe_trans) descLe_total L

private lemma mergeSort_descLe_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    L₁.mergeSort descLe = L₂.mergeSort descLe := by
  have hp₁ : (L₁.mergeSort descLe).Perm L₁ := List.mergeSort_perm L₁ descLe
  have hp₂ : (L₂.mergeSort descLe).Perm L₂ := List.mergeSort_perm L₂ descLe
  have hperm : (L₁.mergeSort descLe).Perm (L₂.mergeSort descLe) :=
    (hp₁.trans h).trans hp₂.symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ descLe_antisymm hab hba)
    (pairwise_mergeSort_descLe L₁) (pairwise_mergeSort_descLe L₂)

/-- `topKSum b` is invariant under list permutations. -/
theorem topKSum_perm (b : ℕ) {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    topKSum b L₁ = topKSum b L₂ := by
  rw [topKSum_def, topKSum_def, mergeSort_descLe_eq_of_perm h]

private lemma sum_le_take_sum_of_pairwise_ge :
    ∀ (L : List ℕ) (b : ℕ) (s : Multiset ℕ),
      L.Pairwise (· ≥ ·) → s ≤ Multiset.ofList L → Multiset.card s ≤ b →
      s.sum ≤ (L.take b).sum
  | [], _, s, _, hsub, _ => by
    have hs0 : s = 0 := Multiset.le_zero.mp (by simpa using hsub)
    simp [hs0]
  | _ :: _, 0, s, _, _, hcard => by
    have hs0 : s = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [hs0]
  | a :: t, b + 1, s, hp, hsub, hcard => by
    obtain ⟨hmax, hpt⟩ := List.pairwise_cons.mp hp
    by_cases ha : a ∈ s
    · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
      have hsub' : s' ≤ Multiset.ofList t := by
        have h1 : a ::ₘ s' ≤ a ::ₘ Multiset.ofList t := by simpa using hsub
        exact (Multiset.cons_le_cons_iff a).mp h1
      have hcard' : Multiset.card s' ≤ b := by simpa using hcard
      have ih := sum_le_take_sum_of_pairwise_ge t b s' hpt hsub' hcard'
      simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
      omega
    · have hsub_t : s ≤ Multiset.ofList t := by
        rw [Multiset.le_iff_count] at hsub ⊢
        intro x
        have hx := hsub x
        by_cases hxa : x = a
        · subst hxa
          have h0 : Multiset.count x s = 0 := Multiset.count_eq_zero.mpr ha
          omega
        · rw [Multiset.coe_count, List.count_cons_of_ne (Ne.symm hxa)] at hx
          rwa [Multiset.coe_count]
      rcases eq_or_ne s 0 with rfl | hsne
      · simp
      · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hsne
        obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hx
        have hxt : x ∈ t := by
          have := Multiset.mem_of_le hsub_t hx
          simpa using this
        have hxa : x ≤ a := hmax x hxt
        have hsub' : s' ≤ Multiset.ofList t := (Multiset.le_cons_self s' x).trans hsub_t
        have hcard' : Multiset.card s' ≤ b := by simpa using hcard
        have ih := sum_le_take_sum_of_pairwise_ge t b s' hpt hsub' hcard'
        simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
        omega

/-- Any sub-multiset `s ≤ Multiset.ofList L` of cardinality at most `b` has sum at most
`topKSum b L`. -/
theorem sum_le_topKSum_of_sub_multiset {b : ℕ} {L : List ℕ} {s : Multiset ℕ}
    (hsub : s ≤ Multiset.ofList L) (hcard : Multiset.card s ≤ b) :
    s.sum ≤ topKSum b L := by
  rw [topKSum_def]
  have hperm : L.Perm (L.mergeSort descLe) := (List.mergeSort_perm L descLe).symm
  have hsub' : s ≤ Multiset.ofList (L.mergeSort descLe) :=
    hsub.trans_eq (Quot.sound hperm)
  have hpw : (L.mergeSort descLe).Pairwise (· ≥ ·) :=
    (pairwise_mergeSort_descLe L).imp fun {x y} hxy ↦ by simpa [descLe] using hxy
  exact sum_le_take_sum_of_pairwise_ge (L.mergeSort descLe) b s hpw hsub' hcard

end TopKSum

/-! ### 2. Exact `DPRMVS` Characterization on Finite Trees (`|F| = 1`) -/

section TreeCharacterization

variable {V : Type*}

private lemma bridgeReachSet_walk_stays {T : SimpleGraph V}
    {u : V} {S : Set V} (huS : u ∈ S) {a b : V} (ha : a ∉ S) (hb : b ∉ S)
    (w : (T.induce Sᶜ).Walk ⟨a, ha⟩ ⟨b, hb⟩) {v : V}
    (ha_mem : a ∈ T.bridgeReachSet v u) :
    b ∈ T.bridgeReachSet v u := by
  let f : T.induce Sᶜ →g T := (Embedding.induce Sᶜ).toHom
  let q : T.Walk a b := w.map f
  have hnot_edge : s(v, u) ∉ q.edges := by
    intro hmem
    have hu_supp : u ∈ q.support := Walk.snd_mem_support_of_mem_edges q hmem
    have hsupp : (w.map f).support = w.support.map f := Walk.support_map f w
    change u ∈ (w.map f).support at hu_supp
    rw [hsupp] at hu_supp
    obtain ⟨z, -, hz⟩ := List.mem_map.mp hu_supp
    change (z : V) = u at hz
    exact z.2 (hz ▸ huS)
  have hreach_del : (T.deleteEdges {s(v, u)}).Reachable a b :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hnot_edge⟩
  rw [mem_bridgeReachSet] at ha_mem ⊢
  exact ha_mem.trans hreach_del

private lemma mem_finalBurntSet_walk_from_v {T : SimpleGraph V}
    {u v : V} (huv : T.Adj u v) {b : ℕ} {pos : ℕ → Fin b → V}
    (hdisj : ∀ s : ℕ, Disjoint (Set.range (pos s)) (T.bridgeReachSet v u))
    {y : V} (hy : y ∈ T.bridgeReachSet v u) :
    ∃ t, y ∈ burntSeq T {u} pos t := by
  have hv_mem : v ∈ T.bridgeReachSet v u := T.self_mem_bridgeReachSet v u
  have hv1 : v ∈ burntSeq T {u} pos 1 := by
    rw [burntSeq_succ]
    refine Or.inr ⟨⟨u, rfl, huv⟩, ?_⟩
    rw [defendSeq_zero]
    exact Set.disjoint_right.mp (hdisj 0) hv_mem
  have hstep : ∀ {a c : V}, c ∈ T.bridgeReachSet v u → T.Adj a c →
      ∀ t, a ∈ burntSeq T {u} pos t → c ∈ burntSeq T {u} pos (t + 1) := by
    intro a c hc hadj t ha
    rw [burntSeq_succ]
    refine Or.inr ⟨⟨a, ha, hadj⟩, ?_⟩
    intro hdef
    obtain ⟨s, _, i, rfl⟩ := (mem_defendSeq_iff pos).mp hdef
    exact Set.disjoint_left.mp (hdisj s) ⟨i, rfl⟩ hc
  rw [mem_bridgeReachSet, reachable_deleteEdges_iff_exists_walk] at hy
  obtain ⟨w, hw⟩ := hy
  suffices ∀ {a c : V} (q : T.Walk a c), a ∈ T.bridgeReachSet v u → s(v, u) ∉ q.edges →
      (∃ t, a ∈ burntSeq T {u} pos t) → ∃ t, c ∈ burntSeq T {u} pos t from
    this w hv_mem hw ⟨1, hv1⟩
  intro a c q ha_mem hq ⟨t, ht⟩
  induction q generalizing t with
  | nil => exact ⟨t, ht⟩
  | @cons x y z hxy q' ih =>
    have hy_mem : y ∈ T.bridgeReachSet v u := by
      rw [mem_bridgeReachSet] at ha_mem ⊢
      have hne : s(x, y) ≠ s(v, u) := fun h ↦ hq (by simp [h])
      exact ha_mem.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hxy, hne⟩))
    have hy_burn : y ∈ burntSeq T {u} pos (t + 1) := hstep hy_mem hxy t ht
    exact ih hy_mem (fun hmem ↦ hq (List.mem_cons_of_mem _ hmem)) (t + 1) hy_burn

private lemma card_biUnion_bridgeReachSet_of_pairwise [Finite V] {T : SimpleGraph V} {u : V} :
    ∀ cs : List V,
      cs.Pairwise (fun v₁ v₂ ↦ Disjoint (T.bridgeReachSet v₁ u) (T.bridgeReachSet v₂ u)) →
      (cs.map fun v ↦ (T.bridgeReachSet v u).ncard).sum =
        (⋃ v ∈ cs, T.bridgeReachSet v u).ncard
  | [], _ => by simp
  | v :: vs, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hhead_d, htail_d⟩
    have hunion : (⋃ w ∈ (v :: vs), T.bridgeReachSet w u) =
        T.bridgeReachSet v u ∪ ⋃ w ∈ vs, T.bridgeReachSet w u := by
      ext x; simp
    have hdisj_vs : Disjoint (T.bridgeReachSet v u)
        (⋃ w ∈ vs, T.bridgeReachSet w u) := by
      rw [Set.disjoint_iUnion_right]
      intro w
      rw [Set.disjoint_iUnion_right]
      intro hw
      exact hhead_d w hw
    rw [List.map_cons, List.sum_cons, hunion,
      Set.ncard_union_eq hdisj_vs (Set.toFinite _) (Set.toFinite _),
      card_biUnion_bridgeReachSet_of_pairwise vs htail_d]

/-- **Exact `DPRMVS` Formula on Finite Trees with Singleton Fire**: for any finite tree `T`,
root vertex `u`, firefighter count `b : ℕ`, and distance bound `d : ℕ∞`,
`maxVerticesSavedPath T {u} b d` equals the sum of the `min b (T.degree u)` largest branch sizes
`(T.bridgeReachSet v u).ncard` over neighbors `v` of `u`. -/
theorem maxVerticesSavedPath_tree_singleton [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (u : V) (b : ℕ) (d : ℕ∞) :
    maxVerticesSavedPath T {u} b d =
      topKSum b ((T.neighborFinset u).toList.map fun v ↦ (T.bridgeReachSet v u).ncard) := by
  classical
  let L : List ℕ := (T.neighborFinset u).toList.map fun v ↦ (T.bridgeReachSet v u).ncard
  have hbi : (⋃ v ∈ T.neighborSet u, T.bridgeReachSet v u) = {u}ᶜ :=
    hT.biUnion_bridgeReachSet_neighborSet u
  have hbranch_of_ne : ∀ {x : V}, x ≠ u → ∃ v ∈ T.neighborFinset u, x ∈ T.bridgeReachSet v u := by
    intro x hxu
    have hx : x ∈ ({u}ᶜ : Set V) := hxu
    rw [← hbi, Set.mem_iUnion] at hx
    rcases hx with ⟨v, hv⟩
    rw [Set.mem_iUnion] at hv
    rcases hv with ⟨huv, hxv⟩
    exact ⟨v, (mem_neighborFinset T u v).mpr huv, hxv⟩
  apply le_antisymm
  · refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
    have hu_burn : ∀ t, u ∈ burntSeq T {u} pos t := fun t ↦
      burntSeq_mono T {u} pos (Nat.zero_le t) (Set.mem_singleton u)
    have hstay_branch : ∀ (i : Fin b) (v : V),
        pos 0 i ∈ T.bridgeReachSet v u →
        ∀ t, pos t i ∈ T.bridgeReachSet v u := by
      intro i v h0 t
      induction t with
      | zero => exact h0
      | succ t ih =>
        rcases (hpos.2 t i).2 with ⟨ha, hb, w, _⟩
        exact bridgeReachSet_walk_stays (hu_burn (t + 1)) ha hb w ih
    have hne0 : ∀ i : Fin b, pos 0 i ≠ u := fun i heq ↦
      hpos.1 i (by simp [heq])
    let branchOf (i : Fin b) : V := (hbranch_of_ne (hne0 i)).choose
    have hbranchOf_spec (i : Fin b) :
        branchOf i ∈ T.neighborFinset u ∧ pos 0 i ∈ T.bridgeReachSet (branchOf i) u :=
      (hbranch_of_ne (hne0 i)).choose_spec
    let used : Finset V := Finset.univ.image branchOf
    have hused_sub : used ⊆ T.neighborFinset u := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (hbranchOf_spec i).1
    have hused_card : used.card ≤ b :=
      Finset.card_image_le.trans (by simp)
    have hsaved_sub : finalSavedSet T {u} pos ⊆ ⋃ v ∈ used, T.bridgeReachSet v u := by
      intro x hx
      have hxu : x ≠ u := by
        intro hxu'
        rw [hxu'] at hx
        exact hx (burntSeq_subset_finalBurntSet T {u} pos 0 (Set.mem_singleton u))
      obtain ⟨v, hv_nbr, hxv⟩ := hbranch_of_ne hxu
      refine Set.mem_biUnion ?_ hxv
      by_contra hv_not_used
      have hdisj_v : ∀ s : ℕ, Disjoint (Set.range (pos s)) (T.bridgeReachSet v u) := by
        intro s
        rw [Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ hmem_v
        have hi_mem : pos s i ∈ T.bridgeReachSet (branchOf i) u :=
          hstay_branch i (branchOf i) (hbranchOf_spec i).2 s
        have hne_br : branchOf i ≠ v := fun h ↦
          hv_not_used (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
        have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet u
          (i := ⟨branchOf i, (mem_neighborFinset T u _).mp (hbranchOf_spec i).1⟩)
          (j := ⟨v, (mem_neighborFinset T u v).mp hv_nbr⟩)
          (fun h ↦ hne_br (congrArg Subtype.val h))
        exact Set.disjoint_left.mp hd hi_mem hmem_v
      have hburn_x := mem_finalBurntSet_walk_from_v ((mem_neighborFinset T u v).mp hv_nbr)
        hdisj_v hxv
      rcases hburn_x with ⟨t, ht⟩
      exact hx (burntSeq_subset_finalBurntSet T {u} pos t ht)
    have hle_sum : finalSavedCount T {u} pos ≤
        ∑ v ∈ used, (T.bridgeReachSet v u).ncard := by
      rw [finalSavedCount_def]
      calc
        (finalSavedSet T {u} pos).ncard
            ≤ (⋃ v ∈ used, T.bridgeReachSet v u).ncard :=
              Set.ncard_le_ncard hsaved_sub (Set.toFinite _)
        _ ≤ ∑ v ∈ used, (T.bridgeReachSet v u).ncard := by
              calc
                (⋃ v ∈ used, T.bridgeReachSet v u).ncard
                    = (used.biUnion fun v ↦ (T.bridgeReachSet v u).toFinset).card := by
                      rw [← Set.ncard_coe_finset]
                      congr 1
                      ext x
                      simp
                _ ≤ ∑ v ∈ used, (T.bridgeReachSet v u).toFinset.card := Finset.card_biUnion_le
                _ = ∑ v ∈ used, (T.bridgeReachSet v u).ncard := by
                      refine Finset.sum_congr rfl fun v _ ↦ ?_
                      rw [Set.ncard_eq_toFinset_card']
    have hmult_le :
        used.val.map (fun v ↦ (T.bridgeReachSet v u).ncard) ≤ Multiset.ofList L := by
      have hsub_list : used.val ≤ Multiset.ofList (T.neighborFinset u).toList := by
        rw [Multiset.le_iff_count]
        intro v
        by_cases hv : v ∈ used
        · have hv2 : v ∈ (T.neighborFinset u).toList := Finset.mem_toList.mpr (hused_sub hv)
          rw [Multiset.count_eq_one_of_mem used.nodup hv,
            Multiset.coe_count, List.count_eq_one_of_mem (Finset.nodup_toList _) hv2]
        · rw [Multiset.count_eq_zero.mpr hv]
          exact Nat.zero_le _
      have hmap := Multiset.map_le_map hsub_list (f := fun v ↦ (T.bridgeReachSet v u).ncard)
      change used.val.map (fun v ↦ (T.bridgeReachSet v u).ncard) ≤ Multiset.ofList L
      exact hmap
    have hsum_mult := sum_le_topKSum_of_sub_multiset hmult_le (by simpa using hused_card)
    have hsum_eq : (used.val.map (fun v ↦ (T.bridgeReachSet v u).ncard)).sum =
        ∑ v ∈ used, (T.bridgeReachSet v u).ncard := rfl
    exact hle_sum.trans (hsum_eq ▸ hsum_mult)
  · rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · simp
    · by_cases hdeg0 : (T.neighborFinset u).Nonempty
      · let L' := (T.neighborFinset u).toList.mergeSort
          (fun x y ↦ descLe (T.bridgeReachSet x u).ncard (T.bridgeReachSet y u).ncard)
        have hL'_perm : L'.Perm (T.neighborFinset u).toList := List.mergeSort_perm _ _
        have hmap_perm : (L'.map fun v ↦ (T.bridgeReachSet v u).ncard).Perm L := hL'_perm.map _
        have hmap_pw : (L'.map fun v ↦ (T.bridgeReachSet v u).ncard).Pairwise
            (fun x y ↦ descLe x y = true) := by
          have hpw := List.pairwise_mergeSort
            (le := fun x y ↦ descLe (T.bridgeReachSet x u).ncard (T.bridgeReachSet y u).ncard)
            (fun _ _ _ hab hbc ↦ descLe_trans hab hbc)
            (fun a b ↦ descLe_total _ _) (T.neighborFinset u).toList
          exact List.pairwise_map.mpr hpw
        have htop_eq :
            topKSum b L = ((L'.take b).map fun v ↦ (T.bridgeReachSet v u).ncard).sum := by
          rw [topKSum_def, mergeSort_descLe_eq_of_perm hmap_perm.symm]
          have hsorted_eq :
              (L'.map fun v ↦ (T.bridgeReachSet v u).ncard).mergeSort descLe =
                L'.map fun v ↦ (T.bridgeReachSet v u).ncard := by
            have h1 := List.mergeSort_perm (L'.map fun v ↦ (T.bridgeReachSet v u).ncard) descLe
            have h2 := pairwise_mergeSort_descLe (L'.map fun v ↦ (T.bridgeReachSet v u).ncard)
            exact h1.eq_of_pairwise (fun _ _ _ _ hab hba ↦ descLe_antisymm hab hba) h2 hmap_pw
          rw [hsorted_eq, List.map_take]
        let chosenList := L'.take b
        have hchosen_nodup : chosenList.Nodup :=
          (hL'_perm.nodup_iff.mpr (Finset.nodup_toList _)).sublist (List.take_sublist _ _)
        have hchosen_ne : chosenList ≠ [] := by
          intro hemp
          have hlen := congrArg List.length hemp
          simp only [chosenList, List.length_take, List.length_nil] at hlen
          have hL'_len : L'.length = (T.neighborFinset u).card := by
            rw [hL'_perm.length_eq, Finset.length_toList]
          have hpos_card : 0 < (T.neighborFinset u).card := Finset.card_pos.mpr hdeg0
          omega
        let headV : V := chosenList.head hchosen_ne
        let pos : ℕ → Fin b → V := fun _ i ↦
          if hi : i.1 < chosenList.length then chosenList[i.1]'hi else headV
        have hpos_mem : ∀ i : Fin b, pos 0 i ∈ chosenList := fun i ↦ by
          dsimp only [pos]
          split_ifs with hi
          · exact List.getElem_mem hi
          · exact List.head_mem hchosen_ne
        have hchosen_sub : ∀ v ∈ chosenList, v ∈ T.neighborFinset u := fun v hv ↦ by
          have := hL'_perm.subset (List.mem_of_mem_take hv)
          simpa using this
        have hpos_ne_u : ∀ i : Fin b, pos 0 i ≠ u := fun i heq ↦ by
          have hadj : T.Adj u (pos 0 i) :=
            (mem_neighborFinset T u _).mp (hchosen_sub _ (hpos_mem i))
          exact T.loopless.irrefl u (heq ▸ hadj)
        have hpos_strat : IsFirefighterStrategy T {u} b (.pathRestricted d) pos := by
          refine ⟨fun i ↦ hpos_ne_u i, fun t i ↦ ?_⟩
          have hnot_burn : pos (t + 1) i ∉ burntSeq T {u} pos (t + 1) := by
            have h0 : pos 0 i ∉ ({u} : Set V) := hpos_ne_u i
            change pos 0 i ∉ burntSeq T {u} pos (t + 1)
            induction t with
            | zero =>
              rintro (hF | ⟨_, hndef⟩)
              · exact h0 hF
              · exact hndef ⟨i, rfl⟩
            | succ t ih =>
              rintro (hprev | ⟨_, hndef⟩)
              · exact ih hprev
              · exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, i, rfl⟩)
          exact ⟨hnot_burn, canStepMove_self hnot_burn⟩
        have hbranch_saved : ∀ v ∈ chosenList, T.bridgeReachSet v u ⊆ finalSavedSet T {u} pos := by
          intro v hv
          have hv_pos : ∃ i : Fin b, pos 0 i = v := by
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
            have hidx_b : idx < b := lt_of_lt_of_le hidx (List.length_take_le (i := b) (l := L'))
            refine ⟨⟨idx, hidx_b⟩, ?_⟩
            simp [pos, hidx]
          rcases hv_pos with ⟨i₀, hi₀⟩
          have hv_burn_never : ∀ t, burntSeq T {u} pos t ∩ T.bridgeReachSet v u = ∅ := by
            intro t
            induction t with
            | zero =>
              rw [burntSeq_zero, Set.eq_empty_iff_forall_notMem]
              rintro x ⟨hxu, hx_br⟩
              have hxu' : x = u := hxu
              rw [hxu'] at hx_br
              exact (hT.isBridge_of_adj ((mem_neighborFinset T u v).mp
                (hchosen_sub v hv))).notMem_bridgeReachSet_swap hx_br
            | succ t ih =>
              rw [Set.eq_empty_iff_forall_notMem]
              rintro x ⟨hx_burn, hx_br⟩
              rw [burntSeq_succ] at hx_burn
              rcases hx_burn with hx_prev | ⟨⟨a, ha, hax⟩, hndef⟩
              · exact (Set.eq_empty_iff_forall_notMem.mp ih x) ⟨hx_prev, hx_br⟩
              · have ha_not : a ∉ T.bridgeReachSet v u := fun ha_br ↦
                  (Set.eq_empty_iff_forall_notMem.mp ih a) ⟨ha, ha_br⟩
                have huv : T.Adj u v := (mem_neighborFinset T u v).mp (hchosen_sub v hv)
                have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj huv
                have ha_swap : a ∈ T.bridgeReachSet u v :=
                  (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
                    (hT.isBridge_of_adj huv.symm) a).mpr ha_not
                have hxa_eq : x = v ∧ a = u := by
                  have hne_e : s(a, x) = s(u, v) := by
                    by_contra hne_e
                    have hx_swap : x ∈ T.bridgeReachSet u v := by
                      rw [mem_bridgeReachSet] at ha_swap ⊢
                      exact ha_swap.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hax, hne_e⟩))
                    exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hx_swap hx_br
                  rw [Sym2.eq_iff] at hne_e
                  rcases hne_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨rfl, rfl⟩
                  · exact absurd hx_br hbr.notMem_bridgeReachSet_swap
                obtain ⟨rfl, rfl⟩ := hxa_eq
                exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, i₀, hi₀⟩)
          intro x hx hburn
          rw [finalBurntSet_def, Set.mem_iUnion] at hburn
          rcases hburn with ⟨t, ht⟩
          exact (Set.eq_empty_iff_forall_notMem.mp (hv_burn_never t) x) ⟨ht, hx⟩
        have hdisj_pair : chosenList.Pairwise fun v₁ v₂ ↦
            Disjoint (T.bridgeReachSet v₁ u) (T.bridgeReachSet v₂ u) := by
          refine List.pairwise_iff_getElem.mpr fun j₁ j₂ hj₁ hj₂ hlt ↦ ?_
          have hne : chosenList[j₁] ≠ chosenList[j₂] :=
            hchosen_nodup.getElem_inj_iff.ne.mpr hlt.ne
          have hadj₁ : T.Adj u chosenList[j₁] :=
            (mem_neighborFinset T u _).mp (hchosen_sub _ (List.getElem_mem hj₁))
          have hadj₂ : T.Adj u chosenList[j₂] :=
            (mem_neighborFinset T u _).mp (hchosen_sub _ (List.getElem_mem hj₂))
          exact hT.pairwise_disjoint_bridgeReachSet_neighborSet u
            (i := ⟨chosenList[j₁], hadj₁⟩) (j := ⟨chosenList[j₂], hadj₂⟩)
            (fun h ↦ hne (congrArg Subtype.val h))
        have hsaved_ge :
            (chosenList.map fun v ↦ (T.bridgeReachSet v u).ncard).sum ≤
              finalSavedCount T {u} pos := by
          have hsub_u : (⋃ v ∈ chosenList, T.bridgeReachSet v u) ⊆ finalSavedSet T {u} pos := by
            intro x hx
            simp only [Set.mem_iUnion] at hx
            rcases hx with ⟨v, hv, hxv⟩
            exact hbranch_saved v hv hxv
          have hcard_u : (chosenList.map fun v ↦ (T.bridgeReachSet v u).ncard).sum =
              (⋃ v ∈ chosenList, T.bridgeReachSet v u).ncard :=
            card_biUnion_bridgeReachSet_of_pairwise chosenList hdisj_pair
          rw [finalSavedCount_def, hcard_u]
          exact Set.ncard_le_ncard hsub_u (Set.toFinite _)
        rw [htop_eq]
        exact (le_maxVerticesSavedMode_iff
          (Or.inr (Or.inr ⟨pos 0 ⟨0, hbpos⟩, hpos_ne_u ⟨0, hbpos⟩⟩))).mpr
          ⟨pos, hpos_strat, hsaved_ge⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hdeg0
        have hnil : (T.neighborFinset u).toList = [] := by simp [hdeg0]
        rw [hnil, List.map_nil, topKSum_nil]
        exact Nat.zero_le _

end TreeCharacterization

/-! ### 3. Linear-Time Computable Algorithm on `AdjListGraph n` -/

section LinearTimeSolver

/-- Scan neighbor list `ws`, returning unvisited vertices in `ws` and updated `vis` map. -/
def relaxTreeNeighbors {n : ℕ} :
    List (Fin n) → (Fin n → Bool) → List (Fin n) × (Fin n → Bool)
  | [], vis => ([], vis)
  | w :: ws, vis =>
    match vis w with
    | true => relaxTreeNeighbors ws vis
    | false =>
      let res := relaxTreeNeighbors ws (Function.update vis w true)
      (w :: res.1, res.2)

@[simp, grind =]
lemma relaxTreeNeighbors_nil {n : ℕ} (vis : Fin n → Bool) :
    relaxTreeNeighbors [] vis = ([], vis) := rfl

@[simp, grind =]
lemma relaxTreeNeighbors_cons {n : ℕ} (w : Fin n) (ws : List (Fin n)) (vis : Fin n → Bool) :
    relaxTreeNeighbors (w :: ws) vis =
      match vis w with
      | true => relaxTreeNeighbors ws vis
      | false =>
        let res := relaxTreeNeighbors ws (Function.update vis w true)
        (w :: res.1, res.2) := rfl

private lemma relaxTreeNeighbors_spec {n : ℕ} (ws : List (Fin n)) (hnd : ws.Nodup)
    (vis : Fin n → Bool) :
    let res := relaxTreeNeighbors ws vis
    res.1.Nodup ∧
      (∀ x, x ∈ res.1 ↔ x ∈ ws ∧ vis x = false) ∧
      (∀ x, res.2 x = (vis x || decide (x ∈ ws))) := by
  induction ws generalizing vis with
  | nil => simp [relaxTreeNeighbors]
  | cons w ws ih =>
    rcases List.nodup_cons.mp hnd with ⟨hw, hnd'⟩
    cases hvw : vis w with
    | true =>
      have ⟨h1, h2, h3⟩ := ih hnd' vis
      refine ⟨by simpa [relaxTreeNeighbors, hvw] using h1, fun x ↦ ?_, fun x ↦ ?_⟩
      · simp only [relaxTreeNeighbors, hvw, List.mem_cons]
        rw [h2 x]
        exact ⟨fun ⟨hx, hvx⟩ ↦ ⟨Or.inr hx, hvx⟩,
          fun ⟨h, hvx⟩ ↦ ⟨h.resolve_left (fun hxw ↦ by rw [hxw, hvw] at hvx; cases hvx), hvx⟩⟩
      · simp only [relaxTreeNeighbors, hvw, List.mem_cons]
        rw [h3 x]
        by_cases hxw : x = w
        · subst hxw; simp [hvw]
        · simp [hxw]
    | false =>
      let vis₁ := Function.update vis w true
      have ⟨h1, h2, h3⟩ := ih hnd' vis₁
      have hvis₁_ne : ∀ {x}, x ≠ w → vis₁ x = vis x := fun hx ↦ by simp [vis₁, hx]
      refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
      · simp only [relaxTreeNeighbors, hvw, List.nodup_cons]
        exact ⟨fun hmem ↦ hw ((h2 w).mp hmem).1, h1⟩
      · simp only [relaxTreeNeighbors, hvw, List.mem_cons]
        by_cases hxw : x = w
        · subst hxw; simp [hvw]
        · simp only [hxw, false_or]
          exact (h2 x).trans (by simp [hvis₁_ne hxw])
      · simp only [relaxTreeNeighbors, hvw, List.mem_cons]
        rw [h3 x]
        by_cases hxw : x = w
        · subst hxw; simp [vis₁]
        · simp [hxw, hvis₁_ne hxw]

/-- Fuel-bounded BFS branch-size counter on an adjacency-list graph `A`, accumulating the vertex
cardinality `cnt`, updated visited table `vis`, and neighbor inspection count `steps`. -/
def treeBranchBfsLoop {n : ℕ} (A : AdjListGraph n) :
    ℕ → List (Fin n) → (Fin n → Bool) → ℕ → ℕ → ℕ × (Fin n → Bool) × ℕ
  | 0, _, vis, cnt, steps => (cnt, vis, steps)
  | _ + 1, [], vis, cnt, steps => (cnt, vis, steps)
  | fuel + 1, x :: rest, vis, cnt, steps =>
    let res := relaxTreeNeighbors (A.adj x) vis
    treeBranchBfsLoop A fuel (rest ++ res.1) res.2 (cnt + 1) (steps + (A.adj x).length)

@[simp, grind =]
lemma treeBranchBfsLoop_zero {n : ℕ} (A : AdjListGraph n) (q : List (Fin n)) (vis : Fin n → Bool)
    (cnt steps : ℕ) :
    treeBranchBfsLoop A 0 q vis cnt steps = (cnt, vis, steps) := rfl

@[simp, grind =]
lemma treeBranchBfsLoop_nil {n : ℕ} (A : AdjListGraph n) (fuel : ℕ) (vis : Fin n → Bool)
    (cnt steps : ℕ) :
    treeBranchBfsLoop A fuel [] vis cnt steps = (cnt, vis, steps) := by
  cases fuel <;> rfl

@[simp, grind =]
lemma treeBranchBfsLoop_succ {n : ℕ} (A : AdjListGraph n) (fuel : ℕ) (x : Fin n)
    (rest : List (Fin n)) (vis : Fin n → Bool) (cnt steps : ℕ) :
    treeBranchBfsLoop A (fuel + 1) (x :: rest) vis cnt steps =
      let res := relaxTreeNeighbors (A.adj x) vis
      treeBranchBfsLoop A fuel (rest ++ res.1) res.2 (cnt + 1) (steps + (A.adj x).length) :=
  rfl

/-- Sequential loop over neighbors of root `u`, collecting each branch size and threading the
shared `visited` array in linear total time. -/
def treeBranchSizesLoop {n : ℕ} (A : AdjListGraph n) :
    List (Fin n) → (Fin n → Bool) → ℕ → List ℕ × ℕ
  | [], _, steps => ([], steps)
  | v :: vs, vis, steps =>
    match vis v with
    | true => treeBranchSizesLoop A vs vis steps
    | false =>
      let res := treeBranchBfsLoop A n [v] (Function.update vis v true) 0 steps
      let tail := treeBranchSizesLoop A vs res.2.1 res.2.2
      (res.1 :: tail.1, tail.2)

@[simp, grind =]
lemma treeBranchSizesLoop_nil {n : ℕ} (A : AdjListGraph n) (vis : Fin n → Bool) (steps : ℕ) :
    treeBranchSizesLoop A [] vis steps = ([], steps) := rfl

@[simp, grind =]
lemma treeBranchSizesLoop_cons {n : ℕ} (A : AdjListGraph n) (v : Fin n) (vs : List (Fin n))
    (vis : Fin n → Bool) (steps : ℕ) :
    treeBranchSizesLoop A (v :: vs) vis steps =
      match vis v with
      | true => treeBranchSizesLoop A vs vis steps
      | false =>
        let res := treeBranchBfsLoop A n [v] (Function.update vis v true) 0 steps
        let tail := treeBranchSizesLoop A vs res.2.1 res.2.2
        (res.1 :: tail.1, tail.2) := rfl

/-- Computable branch-size vector `(sizes, steps)` for all components of `A ∖ {u}`. -/
def treeBranchSizes {n : ℕ} (A : AdjListGraph n) (u : Fin n) : List ℕ × ℕ :=
  treeBranchSizesLoop A (A.adj u) (Function.update (fun _ ↦ false) u true) 0

lemma treeBranchSizes_def {n : ℕ} (A : AdjListGraph n) (u : Fin n) :
    treeBranchSizes A u =
      treeBranchSizesLoop A (A.adj u) (Function.update (fun _ ↦ false) u true) 0 := rfl

private noncomputable def branchVisitedCount {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n)
    (vis : Fin n → Bool) : ℕ :=
  ({x : Fin n | x ∈ T.bridgeReachSet v u ∧ vis x = true}).ncard

private noncomputable def branchUnvisCount {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n)
    (vis : Fin n → Bool) : ℕ :=
  ({x : Fin n | x ∈ T.bridgeReachSet v u ∧ vis x = false}).ncard

private noncomputable def branchStepWork {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n)
    (vis : Fin n → Bool) (queue : List (Fin n)) : ℕ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x ↦
    x ∈ T.bridgeReachSet v u ∧ vis x = true ∧ x ∉ queue), T.degree x

private noncomputable def branchDegSum {n : ℕ} (T : SimpleGraph (Fin n)) (v u : Fin n) : ℕ := by
  classical
  exact ∑ x ∈ (T.bridgeReachSet v u).toFinset, T.degree x

private structure BranchBfsInv {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n)
    (vis₀ vis : Fin n → Bool) (queue : List (Fin n)) (cnt steps₀ steps : ℕ) : Prop where
  vis_u : vis u = true
  vis_v : vis v = true
  vis_eq_outside : ∀ x, x ∉ T.bridgeReachSet v u → vis x = vis₀ x
  vis_init_sub : ∀ x ∈ T.bridgeReachSet v u, vis₀ x = false
  queue_nodup : queue.Nodup
  queue_vis : ∀ x ∈ queue, x ∈ T.bridgeReachSet v u ∧ vis x = true
  expanded_closed : ∀ x ∈ T.bridgeReachSet v u, vis x = true → x ∉ queue →
    ∀ w, T.Adj x w → vis w = true
  cnt_eq : cnt + queue.length = branchVisitedCount T u v vis
  steps_eq : steps = steps₀ + branchStepWork T u v vis queue

private lemma branchBfsInv_init {n : ℕ} {T : SimpleGraph (Fin n)}
    {u v : Fin n} (huv : T.Adj u v) (vis₀ : Fin n → Bool)
    (hu : vis₀ u = true) (hinit : ∀ x ∈ T.bridgeReachSet v u, vis₀ x = false) (steps₀ : ℕ) :
    BranchBfsInv T u v vis₀ (Function.update vis₀ v true) [v] 0 steps₀ steps₀ where
  vis_u := by
    have hne : u ≠ v := T.ne_of_adj huv
    simp [hne, hu]
  vis_v := by simp
  vis_eq_outside x hx := by
    have hxv : x ≠ v := fun h ↦ hx (h ▸ T.self_mem_bridgeReachSet v u)
    simp [hxv]
  vis_init_sub := hinit
  queue_nodup := List.nodup_singleton v
  queue_vis x hx := by
    rw [List.mem_singleton] at hx
    rw [hx]
    exact ⟨T.self_mem_bridgeReachSet v u, by simp⟩
  expanded_closed x hx_br hvis hnq := by
    have hxv : x ≠ v := fun h ↦ hnq (by simp [h])
    simp [hxv] at hvis
    have := hinit x hx_br
    simp_all
  cnt_eq := by
    classical
    have hf : ({x : Fin n | x ∈ T.bridgeReachSet v u ∧
        Function.update vis₀ v true x = true}) = {v} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases hxv : x = v
      · rw [hxv]; simp [T.self_mem_bridgeReachSet v u]
      · simp only [hxv, iff_false, not_and]
        intro hbr; rw [Function.update_of_ne hxv, hinit x hbr]; decide
    rw [zero_add, List.length_singleton, branchVisitedCount, hf, Set.ncard_singleton]
  steps_eq := by
    classical
    dsimp only [branchStepWork]
    have hf : (Finset.univ.filter fun x ↦ x ∈ T.bridgeReachSet v u ∧
        Function.update vis₀ v true x = true ∧ x ∉ ([v] : List (Fin n))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton] at hx
      rw [Function.update_of_ne hx.2.2, hinit x hx.1] at hx
      simp at hx
    rw [hf, Finset.sum_empty, add_zero]

private lemma branchBfsInv_step {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) {u v : Fin n} (huv : T.Adj u v)
    {vis₀ vis : Fin n → Bool} {x : Fin n} {rest : List (Fin n)} {cnt steps₀ steps : ℕ}
    (hinv : BranchBfsInv T u v vis₀ vis (x :: rest) cnt steps₀ steps) :
    let res := relaxTreeNeighbors (A.adj x) vis
    BranchBfsInv T u v vis₀ res.2 (rest ++ res.1) (cnt + 1) steps₀ (steps + (A.adj x).length) := by
  classical
  dsimp only
  have ⟨hx_br, hx_vis⟩ := hinv.queue_vis x (by simp)
  rcases List.nodup_cons.mp hinv.queue_nodup with ⟨hx_rest, hrest_nd⟩
  have ⟨hf_nd, hf_mem, hvis'_eq⟩ := relaxTreeNeighbors_spec (A.adj x) (hA.nodup x) vis
  set res := relaxTreeNeighbors (A.adj x) vis
  have hbr_adj : ∀ w, T.Adj x w → w ∈ T.bridgeReachSet v u ∨ w = u := by
    intro w hxw
    by_cases hwu : s(x, w) = s(v, u)
    · rw [Sym2.eq_iff] at hwu
      rcases hwu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr rfl
      · exact absurd hx_br (hT.isBridge_of_adj huv).notMem_bridgeReachSet_swap
    · left
      rw [mem_bridgeReachSet] at hx_br ⊢
      exact hx_br.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hxw, hwu⟩))
  have hf_br : ∀ w ∈ res.1, w ∈ T.bridgeReachSet v u ∧ vis w = false := fun w hw ↦ by
    have ⟨hw_adj_l, hw_f⟩ := (hf_mem w).mp hw
    have hadj : T.Adj x w := (hA.mem_adj_iff x w).mp hw_adj_l
    refine ⟨(hbr_adj w hadj).resolve_right (fun hwu ↦ ?_), hw_f⟩
    subst hwu
    rw [hinv.vis_u] at hw_f
    cases hw_f
  have hvis'_out : ∀ z, z ∉ T.bridgeReachSet v u → res.2 z = vis₀ z := fun z hz ↦ by
    rw [hvis'_eq z, hinv.vis_eq_outside z hz]
    by_cases hzx : z ∈ A.adj x
    · have hadj : T.Adj x z := (hA.mem_adj_iff x z).mp hzx
      obtain hzu : z = u := (hbr_adj z hadj).resolve_left hz
      rw [hzu] at hz ⊢
      rw [← hinv.vis_eq_outside u hz, hinv.vis_u]
      simp
    · simp [hzx]
  have hf_disj_rest : ∀ z ∈ rest, z ∉ res.1 := fun z hz hzf ↦ by
    have hzv := (hinv.queue_vis z (List.mem_cons_of_mem x hz)).2
    rw [(hf_br z hzf).2] at hzv
    cases hzv
  have hx_not_f : x ∉ res.1 := fun hxf ↦ by
    rw [(hf_br x hxf).2] at hx_vis
    cases hx_vis
  have hvis'_true_iff : ∀ z ∈ T.bridgeReachSet v u,
      res.2 z = true ↔ vis z = true ∨ z ∈ res.1 := fun z _ ↦ by
    rw [hvis'_eq z, hf_mem z]
    by_cases hzv : vis z = true <;> by_cases hza : z ∈ A.adj x <;> simp [hzv, hza]
  refine
    { vis_u := by rw [hvis'_eq u, hinv.vis_u]; simp
      vis_v := by rw [hvis'_eq v, hinv.vis_v]; simp
      vis_eq_outside := hvis'_out
      vis_init_sub := hinv.vis_init_sub
      queue_nodup := List.nodup_append.mpr ⟨hrest_nd, hf_nd, fun a ha b hb hab ↦
        hf_disj_rest a ha (hab ▸ hb)⟩
      queue_vis := fun z hz ↦ by
        rcases List.mem_append.mp hz with h1 | h2
        · have hz0 := hinv.queue_vis z (List.mem_cons_of_mem x h1)
          exact ⟨hz0.1, (hvis'_true_iff z hz0.1).mpr (Or.inl hz0.2)⟩
        · have hz1 := hf_br z h2
          exact ⟨hz1.1, (hvis'_true_iff z hz1.1).mpr (Or.inr h2)⟩
      expanded_closed := fun z hz_br hzv hnq w hzw ↦ by
        rw [List.mem_append, not_or] at hnq
        by_cases hzx : z = x
        · subst hzx
          rw [hvis'_eq w]
          simp [(hA.mem_adj_iff z w).mpr hzw]
        · have hzv0 : vis z = true :=
            ((hvis'_true_iff z hz_br).mp hzv).resolve_right hnq.2
          have hnq0 : z ∉ x :: rest := by simp [hzx, hnq.1]
          have hw0 := hinv.expanded_closed z hz_br hzv0 hnq0 w hzw
          rw [hvis'_eq w, hw0]
          simp
      cnt_eq := ?_
      steps_eq := ?_ }
  · have hfilter_eq :
        ({z : Fin n | z ∈ T.bridgeReachSet v u ∧ res.2 z = true}) =
          ({z : Fin n | z ∈ T.bridgeReachSet v u ∧ vis z = true}) ∪
            (res.1.toFinset : Set (Fin n)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, List.mem_toFinset]
      constructor
      · rintro ⟨hz1, hz2⟩
        rcases (hvis'_true_iff z hz1).mp hz2 with h | h
        · exact Or.inl ⟨hz1, h⟩
        · exact Or.inr h
      · rintro (⟨hz1, hz2⟩ | h)
        · exact ⟨hz1, (hvis'_true_iff z hz1).mpr (Or.inl hz2)⟩
        · exact ⟨(hf_br z h).1, (hvis'_true_iff z (hf_br z h).1).mpr (Or.inr h)⟩
    have hdisj_fin : Disjoint
        ({z : Fin n | z ∈ T.bridgeReachSet v u ∧ vis z = true}) (res.1.toFinset : Set (Fin n)) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset] at hz1 hz2
      rw [(hf_br z hz2).2] at hz1
      cases hz1.2
    rw [branchVisitedCount, hfilter_eq,
      Set.ncard_union_eq hdisj_fin (Set.toFinite _) (Set.toFinite _),
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hf_nd]
    have hcnt0 := hinv.cnt_eq
    dsimp only [branchVisitedCount] at hcnt0
    rw [List.length_append, ← hcnt0]
    simp only [List.length_cons]
    omega
  · dsimp only [branchStepWork]
    have hfilter_eq :
        (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧ res.2 z = true ∧ z ∉ rest ++ res.1) =
          insert x (Finset.univ.filter fun z ↦
            z ∈ T.bridgeReachSet v u ∧ vis z = true ∧ z ∉ x :: rest) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        List.mem_append, List.mem_cons, not_or]
      constructor
      · rintro ⟨hz_br, hzv, hzr, hzf⟩
        by_cases hzx : z = x
        · exact Or.inl hzx
        · exact Or.inr ⟨hz_br, ((hvis'_true_iff z hz_br).mp hzv).resolve_right hzf, hzx, hzr⟩
      · rintro (hzx | ⟨hz_br, hzv, hzx, hzr⟩)
        · rw [hzx]
          exact ⟨hx_br, (hvis'_true_iff x hx_br).mpr (Or.inl hx_vis), hx_rest, hx_not_f⟩
        · refine ⟨hz_br, (hvis'_true_iff z hz_br).mpr (Or.inl hzv), hzr, fun hzf ↦ ?_⟩
          rw [(hf_br z hzf).2] at hzv
          cases hzv
    have hx_not_mem : x ∉ Finset.univ.filter (fun z ↦
        z ∈ T.bridgeReachSet v u ∧ vis z = true ∧ z ∉ x :: rest) := by
      simp
    have hst0 := hinv.steps_eq
    dsimp only [branchStepWork] at hst0
    rw [hfilter_eq, Finset.sum_insert hx_not_mem, hst0, hA.length_adj_eq_degree x]
    omega

private lemma branchBfsLoop_inv {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) {u v : Fin n} (huv : T.Adj u v) :
    ∀ (fuel : ℕ) (vis₀ vis : Fin n → Bool) (queue : List (Fin n)) (cnt steps₀ steps : ℕ),
      BranchBfsInv T u v vis₀ vis queue cnt steps₀ steps →
      queue.length + branchUnvisCount T u v vis ≤ fuel →
      let res := treeBranchBfsLoop A fuel queue vis cnt steps
      BranchBfsInv T u v vis₀ res.2.1 [] res.1 steps₀ res.2.2
  | 0, _, _, queue, _, _, _, hinv, hfuel => by
    have hq : queue = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hq
    simpa [treeBranchBfsLoop] using hinv
  | _ + 1, _, _, [], _, _, _, hinv, _ => by
    simpa [treeBranchBfsLoop] using hinv
  | fuel + 1, vis₀, vis, x :: rest, cnt, steps₀, steps, hinv, hfuel => by
    classical
    have hinv' := branchBfsInv_step hA hT huv hinv
    have ⟨hf_nd, hf_mem, hvis'_eq⟩ := relaxTreeNeighbors_spec (A.adj x) (hA.nodup x) vis
    set res := relaxTreeNeighbors (A.adj x) vis
    have hsub : res.1.toFinset ⊆
        Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧ vis z = false := fun z hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hz ⊢
      have hadj : T.Adj x z := (hA.mem_adj_iff x z).mp ((hf_mem z).mp hz).1
      have hx_br := (hinv.queue_vis x (by simp)).1
      have hbr_z : z ∈ T.bridgeReachSet v u := by
        by_cases hzu : s(x, z) = s(v, u)
        · rw [Sym2.eq_iff] at hzu
          rcases hzu with ⟨rfl, hzu⟩ | ⟨rfl, rfl⟩
          · rw [hzu] at hz
            exfalso
            have hvu := ((hf_mem u).mp hz).2
            rw [hinv.vis_u] at hvu
            cases hvu
          · exact absurd hx_br (hT.isBridge_of_adj huv).notMem_bridgeReachSet_swap
        · rw [mem_bridgeReachSet] at hx_br ⊢
          exact hx_br.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, hzu⟩))
      exact ⟨hbr_z, ((hf_mem z).mp hz).2⟩
    have hsdiff :
        (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧ res.2 z = false) =
          (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧ vis z = false) \
            res.1.toFinset := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        List.mem_toFinset]
      change (z ∈ T.bridgeReachSet v u ∧ (relaxTreeNeighbors (A.adj x) vis).2 z = false) ↔
        (z ∈ T.bridgeReachSet v u ∧ vis z = false) ∧
          z ∉ (relaxTreeNeighbors (A.adj x) vis).1
      rw [hvis'_eq z, hf_mem z]
      by_cases hz : z ∈ T.bridgeReachSet v u <;>
        by_cases hzv : vis z = false <;>
        by_cases hza : z ∈ A.adj x <;>
        simp [hz, hzv, hza]
    have hcard_f : res.1.length = res.1.toFinset.card :=
      (List.toFinset_card_of_nodup hf_nd).symm
    have hcard_le : res.1.toFinset.card ≤
        (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧ vis z = false).card :=
      Finset.card_le_card hsub
    have hbu0 : branchUnvisCount T u v vis =
        (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧ vis z = false).card := by
      simp [branchUnvisCount, Set.ncard_eq_toFinset_card']
    have hbu1 : branchUnvisCount T u v res.2 =
        (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧ res.2 z = false).card := by
      simp [branchUnvisCount, Set.ncard_eq_toFinset_card']
    have hfuel' : (rest ++ res.1).length + branchUnvisCount T u v res.2 ≤ fuel := by
      rw [hbu1, List.length_append, hsdiff, Finset.card_sdiff_of_subset hsub, ← hcard_f, ← hbu0]
      rw [List.length_cons] at hfuel
      omega
    simpa only [treeBranchBfsLoop] using
      branchBfsLoop_inv hA hT huv fuel vis₀ res.2 (rest ++ res.1) (cnt + 1) steps₀
        (steps + (A.adj x).length) hinv' hfuel'

private lemma treeBranchBfs_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) {u v : Fin n} (huv : T.Adj u v)
    (vis₀ : Fin n → Bool) (hu : vis₀ u = true)
    (hinit : ∀ x ∈ T.bridgeReachSet v u, vis₀ x = false) (steps₀ : ℕ) :
    let res := treeBranchBfsLoop A n [v] (Function.update vis₀ v true) 0 steps₀
    res.1 = (T.bridgeReachSet v u).ncard ∧
      res.2.1 u = true ∧
      (∀ x ∈ T.bridgeReachSet v u, res.2.1 x = true) ∧
      (∀ x ∉ T.bridgeReachSet v u, res.2.1 x = vis₀ x) ∧
      res.2.2 = steps₀ + branchDegSum T v u := by
  classical
  have hinv0 := branchBfsInv_init huv vis₀ hu hinit steps₀
  have hfuel : ([v] : List (Fin n)).length +
      branchUnvisCount T u v (Function.update vis₀ v true) ≤ n := by
    have hsub : (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧
        Function.update vis₀ v true z = false) ⊆ (Finset.univ.erase u).erase v := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hz ⊢
      have hzv : z ≠ v := by rintro rfl; simp at hz
      have hzu : z ≠ u := by
        rintro rfl; exact (hT.isBridge_of_adj huv).notMem_bridgeReachSet_swap hz.1
      exact ⟨hzv, hzu, trivial⟩
    have hc : branchUnvisCount T u v (Function.update vis₀ v true) ≤ n - 2 := by
      have hbu : branchUnvisCount T u v (Function.update vis₀ v true) =
          (Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet v u ∧
            Function.update vis₀ v true z = false).card := by
        simp [branchUnvisCount, Set.ncard_eq_toFinset_card']
      rw [hbu]
      calc
        _ ≤ ((Finset.univ.erase u).erase v).card := Finset.card_le_card hsub
        _ = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(T.ne_of_adj huv).symm,
            Finset.mem_univ v⟩), Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin]
          omega
    have h2 : 2 ≤ n := by
      have : ({u, v} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [Finset.card_pair (T.ne_of_adj huv), Fintype.card_fin] at this
      exact this
    simp only [List.length_singleton]
    omega
  have hinv := branchBfsLoop_inv hA hT huv n vis₀ (Function.update vis₀ v true) [v] 0 steps₀ steps₀
    hinv0 hfuel
  set res := treeBranchBfsLoop A n [v] (Function.update vis₀ v true) 0 steps₀
  have hall_vis : ∀ x ∈ T.bridgeReachSet v u, res.2.1 x = true := fun x hx ↦ by
    rw [mem_bridgeReachSet, reachable_deleteEdges_iff_exists_walk] at hx
    obtain ⟨w, hw⟩ := hx
    suffices ∀ {a c : Fin n} (q : T.Walk a c), a ∈ T.bridgeReachSet v u → s(v, u) ∉ q.edges →
        res.2.1 a = true → res.2.1 c = true from
      this w (T.self_mem_bridgeReachSet v u) hw hinv.vis_v
    intro a c q
    induction q with
    | nil => intro _ _ ha; exact ha
    | @cons x y z hxy q' ih =>
      intro hx_br hq hxv
      have hne : s(x, y) ≠ s(v, u) := fun h ↦ hq (by simp [h])
      have hy_br : y ∈ T.bridgeReachSet v u := by
        rw [mem_bridgeReachSet] at hx_br ⊢
        exact hx_br.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hxy, hne⟩))
      have hyv : res.2.1 y = true := hinv.expanded_closed x hx_br hxv (by simp) y hxy
      exact ih hy_br (fun hmem ↦ hq (List.mem_cons_of_mem _ hmem)) hyv
  have hset_eq : ({x : Fin n | x ∈ T.bridgeReachSet v u ∧ res.2.1 x = true}) =
      T.bridgeReachSet v u := by
    ext x
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hall_vis x hx⟩⟩
  have hfilter_eq₂ :
      (Finset.univ.filter fun x ↦
          x ∈ T.bridgeReachSet v u ∧ res.2.1 x = true ∧ x ∉ ([] : List (Fin n))) =
        (T.bridgeReachSet v u).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.not_mem_nil,
      not_false_eq_true, and_true, Set.mem_toFinset]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hall_vis x hx⟩⟩
  refine ⟨?_, hinv.vis_u, hall_vis, hinv.vis_eq_outside, ?_⟩
  · have hc := hinv.cnt_eq
    dsimp only [branchVisitedCount] at hc
    rw [List.length_nil, add_zero, hset_eq] at hc
    exact hc
  · have hs := hinv.steps_eq
    dsimp only [branchStepWork] at hs
    dsimp only [branchDegSum]
    convert hs using 2
    rw [hfilter_eq₂]

private lemma treeBranchSizesLoop_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) (u : Fin n) :
    ∀ (vs : List (Fin n)) (vis : Fin n → Bool) (steps : ℕ),
      vs.Nodup →
      (∀ v ∈ vs, T.Adj u v) →
      vis u = true →
      (∀ v ∈ vs, ∀ x ∈ T.bridgeReachSet v u, vis x = false) →
      let out := treeBranchSizesLoop A vs vis steps
      out.1 = (vs.map fun v ↦ (T.bridgeReachSet v u).ncard) ∧
        out.2 = steps + ∑ v ∈ vs.toFinset, branchDegSum T v u
  | [], _, steps, _, _, _, _ => by simp [treeBranchSizesLoop]
  | v :: vs, vis, steps, hnd, hadj, hu, hinit => by
    rcases List.nodup_cons.mp hnd with ⟨hv_not_vs, hvs_nd⟩
    have huv : T.Adj u v := hadj v (by simp)
    have hv_vis : vis v = false := hinit v (by simp) v (T.self_mem_bridgeReachSet v u)
    have ⟨hc, hvu, _, hvis_out, hs⟩ :=
      treeBranchBfs_spec hA hT huv vis hu (hinit v (by simp)) steps
    set res := treeBranchBfsLoop A n [v] (Function.update vis v true) 0 steps
    have hinit_vs : ∀ w ∈ vs, ∀ x ∈ T.bridgeReachSet w u, res.2.1 x = false := by
      intro w hw x hx
      have hvw : w ≠ v := fun h ↦ hv_not_vs (h ▸ hw)
      have hdisj : Disjoint (T.bridgeReachSet w u) (T.bridgeReachSet v u) :=
        hT.pairwise_disjoint_bridgeReachSet_neighborSet u
          (i := ⟨w, hadj w (List.mem_cons_of_mem v hw)⟩) (j := ⟨v, huv⟩)
          (fun h ↦ hvw (congrArg Subtype.val h))
      rw [hvis_out x (Set.disjoint_left.mp hdisj hx)]
      exact hinit w (List.mem_cons_of_mem v hw) x hx
    have ⟨htail_sizes, htail_steps⟩ :=
      treeBranchSizesLoop_spec hA hT u vs res.2.1 res.2.2 hvs_nd
        (fun w hw ↦ hadj w (List.mem_cons_of_mem v hw)) hvu hinit_vs
    dsimp only [treeBranchSizesLoop]
    rw [hv_vis]
    dsimp only
    refine ⟨by rw [hc, htail_sizes]; simp, ?_⟩
    rw [htail_steps, hs, List.toFinset_cons, Finset.sum_insert (by simp [hv_not_vs])]
    omega

/-- Exactness and linear step bound (`≤ 2 * (n - 1)`) for `treeBranchSizes`. -/
theorem treeBranchSizes_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hA : A.Represents T) (hT : T.IsTree) (u : Fin n) :
    let out := treeBranchSizes A u
    out.1.Perm ((T.neighborFinset u).toList.map fun v ↦ (T.bridgeReachSet v u).ncard) ∧
      (∀ s ∈ out.1, s < n) ∧
      out.2 ≤ 2 * (n - 1) := by
  classical
  have ⟨hsizes, hsteps⟩ := treeBranchSizesLoop_spec hA hT u (A.adj u)
    (Function.update (fun _ ↦ false) u true) 0 (hA.nodup u)
    (fun v hv ↦ (hA.mem_adj_iff u v).mp hv) (by simp)
    (fun v hv x hx ↦ by
      have huv : T.Adj u v := (hA.mem_adj_iff u v).mp hv
      have hxu : x ≠ u := fun h ↦ (hT.isBridge_of_adj huv).notMem_bridgeReachSet_swap (h ▸ hx)
      simp [hxu])
  have hperm_nbr : (A.adj u).Perm (T.neighborFinset u).toList := by
    refine List.perm_ext_iff_of_nodup (hA.nodup u) (Finset.nodup_toList _) |>.mpr fun v ↦ ?_
    rw [Finset.mem_toList, mem_neighborFinset, hA.mem_adj_iff]
  have htoFin : (A.adj u).toFinset = T.neighborFinset u := by
    ext v; simp [hA.mem_adj_iff]
  have hlt : ∀ s ∈ (treeBranchSizes A u).1, s < n := by
    intro s hs
    rw [treeBranchSizes, hsizes, List.mem_map] at hs
    rcases hs with ⟨v, hv, rfl⟩
    have huv : T.Adj u v := (hA.mem_adj_iff u v).mp hv
    have hsub : (T.bridgeReachSet v u).toFinset ⊆ Finset.univ.erase u := by
      intro x hx
      rw [Set.mem_toFinset] at hx
      exact Finset.mem_erase.mpr ⟨fun h ↦ (hT.isBridge_of_adj huv).notMem_bridgeReachSet_swap
        (h ▸ hx), Finset.mem_univ x⟩
    rw [Set.ncard_eq_toFinset_card']
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hle
    have hn : 0 < n := by simpa using Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  refine ⟨?_, hlt, ?_⟩
  · rw [treeBranchSizes, hsizes]
    exact hperm_nbr.map _
  · rw [treeBranchSizes, hsteps, zero_add, htoFin]
    have hdisj : Set.PairwiseDisjoint (T.neighborFinset u : Set (Fin n))
        fun v ↦ (T.bridgeReachSet v u).toFinset := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Function.onFun, ← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
      exact hT.pairwise_disjoint_bridgeReachSet_neighborSet u
        (i := ⟨v₁, (mem_neighborFinset T u v₁).mp hv₁⟩)
        (j := ⟨v₂, (mem_neighborFinset T u v₂).mp hv₂⟩)
        (fun h ↦ hne (congrArg Subtype.val h))
    have hbranch_eq : ∀ v, branchDegSum T v u =
        ∑ x ∈ (T.bridgeReachSet v u).toFinset, T.degree x := fun v ↦ by
      dsimp only [branchDegSum]
      convert rfl
    have hsum_eq :
        ∑ v ∈ T.neighborFinset u, branchDegSum T v u =
          ∑ x ∈ (T.neighborFinset u).biUnion (fun v ↦ (T.bridgeReachSet v u).toFinset),
            T.degree x := by
      rw [Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun v _ ↦ hbranch_eq v
    rw [hsum_eq]
    calc
      ∑ x ∈ (T.neighborFinset u).biUnion (fun v ↦ (T.bridgeReachSet v u).toFinset), T.degree x
          ≤ ∑ x : Fin n, T.degree x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
      _ = 2 * (n - 1) := by have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega

/-- Increment the bucket counter at index `k`. -/
def addBucketCount : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, 0 => (c + 1) :: cs
  | c :: cs, k + 1 => c :: addBucketCount cs k

@[simp, grind =]
lemma addBucketCount_nil (k : ℕ) : addBucketCount [] k = [] := rfl

@[simp, grind =]
lemma addBucketCount_cons_zero (c : ℕ) (cs : List ℕ) :
    addBucketCount (c :: cs) 0 = (c + 1) :: cs := rfl

@[simp, grind =]
lemma addBucketCount_cons_succ (c : ℕ) (cs : List ℕ) (k : ℕ) :
    addBucketCount (c :: cs) (k + 1) = c :: addBucketCount cs k := rfl

private lemma addBucketCount_length (L : List ℕ) (k : ℕ) :
    (addBucketCount L k).length = L.length := by
  induction L generalizing k with
  | nil => simp [addBucketCount]
  | cons _ _ ih => cases k <;> simp [addBucketCount, ih]

private lemma addBucketCount_getElem (L : List ℕ) (k j : ℕ) (hj : j < L.length) :
    (addBucketCount L k)[j]'(by rw [addBucketCount_length]; exact hj) =
      L[j]'hj + if j = k then 1 else 0 := by
  induction L generalizing k j with
  | nil => cases hj
  | cons c cs ih =>
    cases k with
    | zero =>
      cases j with
      | zero => simp [addBucketCount]
      | succ j => simp [addBucketCount]
    | succ k =>
      cases j with
      | zero => simp [addBucketCount]
      | succ j =>
        simp only [addBucketCount, List.getElem_cons_succ]
        rw [ih k j (Nat.lt_of_succ_lt_succ hj)]
        simp

/-- Accumulate frequency histogram buckets over a list of branch sizes. -/
def buildBuckets : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], buckets, steps => (buckets, steps)
  | s :: rest, buckets, steps => buildBuckets rest (addBucketCount buckets s) (steps + 1)

@[simp, grind =]
lemma buildBuckets_nil (buckets : List ℕ) (steps : ℕ) :
    buildBuckets [] buckets steps = (buckets, steps) := rfl

@[simp, grind =]
lemma buildBuckets_cons (s : ℕ) (rest buckets : List ℕ) (steps : ℕ) :
    buildBuckets (s :: rest) buckets steps =
      buildBuckets rest (addBucketCount buckets s) (steps + 1) := rfl

private lemma buildBuckets_length (sizes buckets : List ℕ) (steps : ℕ) :
    (buildBuckets sizes buckets steps).1.length = buckets.length := by
  induction sizes generalizing buckets steps with
  | nil => simp [buildBuckets]
  | cons s rest ih =>
    simpa [buildBuckets, addBucketCount_length] using ih (addBucketCount buckets s) (steps + 1)

private lemma buildBuckets_spec (sizes buckets : List ℕ) (steps : ℕ) :
    let res := buildBuckets sizes buckets steps
    res.1.length = buckets.length ∧
      res.2 = steps + sizes.length ∧
      ∀ j (hj : j < buckets.length),
        res.1[j]'(by rw [buildBuckets_length]; exact hj) =
          buckets[j]'hj + sizes.count j := by
  induction sizes generalizing buckets steps with
  | nil => simp [buildBuckets]
  | cons s rest ih =>
    obtain ⟨hlen, hst, hget⟩ := ih (addBucketCount buckets s) (steps + 1)
    refine ⟨by simpa [buildBuckets, addBucketCount_length] using hlen, by
      simpa [buildBuckets, List.length_cons] using by omega, fun j hj ↦ ?_⟩
    have hj' : j < (addBucketCount buckets s).length := by rw [addBucketCount_length]; exact hj
    have hget' := hget j hj'
    rw [addBucketCount_getElem buckets s j hj] at hget'
    simp only [buildBuckets, List.count_cons, beq_iff_eq]
    by_cases hjs : j = s
    · subst hjs; simp only [↓reduceIte] at hget' ⊢; exact hget'.trans (by omega)
    · have hne : s ≠ j := Ne.symm hjs
      simp only [hjs, hne, ↓reduceIte, add_zero] at hget' ⊢; exact hget'

/-- Drain reversed histogram buckets from largest value downward to sum the top `rem` counts. -/
def drainBucketsRev : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, steps => (0, steps)
  | c :: cs, rem, steps =>
    let take := min rem c
    let sub := drainBucketsRev cs (rem - take) (steps + 1)
    (take * cs.length + sub.1, sub.2)

@[simp, grind =]
lemma drainBucketsRev_nil (rem steps : ℕ) :
    drainBucketsRev [] rem steps = (0, steps) := rfl

@[simp, grind =]
lemma drainBucketsRev_cons (c : ℕ) (cs : List ℕ) (rem steps : ℕ) :
    drainBucketsRev (c :: cs) rem steps =
      let take := min rem c
      let sub := drainBucketsRev cs (rem - take) (steps + 1)
      (take * cs.length + sub.1, sub.2) := rfl

private def expandRevBuckets : List ℕ → List ℕ
  | [] => []
  | c :: cs => List.replicate c cs.length ++ expandRevBuckets cs

private lemma expandRevBuckets_lt (L : List ℕ) :
    ∀ y ∈ expandRevBuckets L, y < L.length := by
  induction L with
  | nil => simp [expandRevBuckets]
  | cons c cs ih =>
    intro y hy
    simp only [expandRevBuckets, List.mem_append, List.mem_replicate, List.length_cons] at hy ⊢
    rcases hy with ⟨_, rfl⟩ | hy'
    · omega
    · exact Nat.lt_succ_of_lt (ih y hy')

private lemma expandRevBuckets_pairwise (L : List ℕ) :
    (expandRevBuckets L).Pairwise (· ≥ ·) := by
  induction L with
  | nil => simp [expandRevBuckets]
  | cons c cs ih =>
    rw [expandRevBuckets, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih, fun a ha b hb ↦ ?_⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
    exact (expandRevBuckets_lt cs b hb).le

private lemma expandRevBuckets_count (L : List ℕ) (j : ℕ) (hj : j < L.length) :
    (expandRevBuckets L).count j = L[L.length - 1 - j]'(by omega) := by
  induction L generalizing j with
  | nil => cases hj
  | cons c cs ih =>
    rw [expandRevBuckets, List.count_append, List.count_replicate]
    simp only [List.length_cons] at hj ⊢
    by_cases hjc : j = cs.length
    · subst hjc
      have hnot : cs.length ∉ expandRevBuckets cs :=
        fun hm ↦ (expandRevBuckets_lt cs cs.length hm).ne rfl
      rw [List.count_eq_zero.mpr hnot, add_zero]
      simp
    · have hj_lt : j < cs.length := by omega
      have ihj := ih j hj_lt
      have hne : (cs.length == j) = false := beq_false_of_ne (Ne.symm hjc)
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ihj]
      have hidx : cs.length + 1 - 1 - j = (cs.length - 1 - j) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]

private lemma drainBucketsRev_spec (L : List ℕ) (rem steps : ℕ) :
    (drainBucketsRev L rem steps).1 = ((expandRevBuckets L).take rem).sum ∧
      (drainBucketsRev L rem steps).2 = steps + L.length := by
  induction L generalizing rem steps with
  | nil => simp [drainBucketsRev, expandRevBuckets]
  | cons c cs ih =>
    dsimp only [drainBucketsRev, expandRevBuckets]
    have hrem : rem - min rem c = rem - c := by omega
    have ih' := ih (rem - min rem c) (steps + 1)
    have htake : (List.replicate c cs.length ++ expandRevBuckets cs).take rem =
        List.replicate (min rem c) cs.length ++ (expandRevBuckets cs).take (rem - c) := by
      rw [List.take_append, List.take_replicate, List.length_replicate]
    refine ⟨?_, ?_⟩
    · rw [htake, List.sum_append, List.sum_replicate, smul_eq_mul, ih'.1, hrem]
    · rw [ih'.2, List.length_cons]
      omega

/-- Linear-time bucket-counting top-`b` sum for lists `sizes` whose entries lie strictly below `n`.
Returns `(total, steps)` where `steps = sizes.length + n`. -/
def bucketTopKSum (n b : ℕ) (sizes : List ℕ) : ℕ × ℕ :=
  let (buckets, s₁) := buildBuckets sizes (List.replicate n 0) 0
  let (total, s₂) := drainBucketsRev buckets.reverse b 0
  (total, s₁ + s₂)

lemma bucketTopKSum_def (n b : ℕ) (sizes : List ℕ) :
    bucketTopKSum n b sizes =
      let (buckets, s₁) := buildBuckets sizes (List.replicate n 0) 0
      let (total, s₂) := drainBucketsRev buckets.reverse b 0
      (total, s₁ + s₂) := rfl

@[simp]
theorem bucketTopKSum_zero (n : ℕ) (sizes : List ℕ) :
    (bucketTopKSum n 0 sizes).1 = 0 := by
  simp [bucketTopKSum_def, (drainBucketsRev_spec _ 0 0).1]

/-- Correctness and exact step count `sizes.length + n` for `bucketTopKSum`. -/
theorem bucketTopKSum_spec (n b : ℕ) (sizes : List ℕ) (hlt : ∀ s ∈ sizes, s < n) :
    (bucketTopKSum n b sizes).1 = topKSum b sizes ∧
      (bucketTopKSum n b sizes).2 = sizes.length + n := by
  rw [bucketTopKSum_def]
  have hbuild := buildBuckets_spec sizes (List.replicate n 0) 0
  set buckets := (buildBuckets sizes (List.replicate n 0) 0).1
  set s₁ := (buildBuckets sizes (List.replicate n 0) 0).2
  have hlen_b : buckets.length = n := by simpa using hbuild.1
  have hs₁ : s₁ = sizes.length := by simpa using hbuild.2.1
  have hdrain := drainBucketsRev_spec buckets.reverse b 0
  have hperm : (expandRevBuckets buckets.reverse).Perm sizes := by
    rw [List.perm_iff_count]
    intro j
    by_cases hj : j < n
    · have hj_rev : j < buckets.reverse.length := by simpa [hlen_b] using hj
      rw [expandRevBuckets_count buckets.reverse j hj_rev]
      have hidx_rev : buckets.reverse.length - 1 - j < buckets.length := by
        simp [hlen_b]; omega
      have hget_rev : buckets.reverse[buckets.reverse.length - 1 - j]'(by omega) =
          buckets[j]'(by omega) := by
        rw [List.getElem_reverse]
        congr 1
        simp only [List.length_reverse, hlen_b]
        omega
      rw [hget_rev]
      have hj_rep : j < (List.replicate n 0).length := by simpa using hj
      have hcnt := hbuild.2.2 j hj_rep
      simpa [buckets] using hcnt
    · have hnot1 : j ∉ expandRevBuckets buckets.reverse := fun hm ↦
        hj (by simpa [hlen_b] using expandRevBuckets_lt buckets.reverse j hm)
      have hnot2 : j ∉ sizes := fun hm ↦ hj (hlt j hm)
      rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
  have hpw : (expandRevBuckets buckets.reverse).Pairwise (fun x y ↦ descLe x y = true) :=
    (expandRevBuckets_pairwise buckets.reverse).imp fun {x y} hxy ↦ by simpa [descLe] using hxy
  have hms_pw : (sizes.mergeSort descLe).Pairwise (fun x y ↦ descLe x y = true) :=
    pairwise_mergeSort_descLe sizes
  have hms_eq : expandRevBuckets buckets.reverse = sizes.mergeSort descLe :=
    (hperm.trans (List.mergeSort_perm sizes descLe).symm).eq_of_pairwise
      (fun _ _ _ _ hab hba ↦ descLe_antisymm hab hba) hpw hms_pw
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [hdrain.1, hms_eq, topKSum_def]
  · dsimp only
    rw [hdrain.2, zero_add, List.length_reverse, hlen_b]
    change s₁ + n = sizes.length + n
    rw [hs₁]

/-- Linear-time computable solver for `DPRMVS(T, {u}; b, d)` on a finite tree represented by
adjacency-list graph `A : AdjListGraph n`. Returns `(savedCount, steps)`. -/
def treeDprSolve {n : ℕ} (A : AdjListGraph n) (u : Fin n) (b : ℕ) : ℕ × ℕ :=
  let (sizes, s₁) := treeBranchSizes A u
  let (total, s₂) := bucketTopKSum n b sizes
  (total, s₁ + s₂)

lemma treeDprSolve_def {n : ℕ} (A : AdjListGraph n) (u : Fin n) (b : ℕ) :
    treeDprSolve A u b =
      let (sizes, s₁) := treeBranchSizes A u
      let (total, s₂) := bucketTopKSum n b sizes
      (total, s₁ + s₂) := rfl

/-- Full correctness and linear-time work bound (`≤ 4 * n`) for `treeDprSolve`: on any finite
tree `T` on `Fin n` represented by `A : AdjListGraph n`, `treeDprSolve A u b` computes
`maxVerticesSavedPath T {u} b d` for every `d : ℕ∞` in at most `4 * n` steps. -/
theorem treeDprSolve_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) (u : Fin n) (b : ℕ) (d : ℕ∞) :
    (treeDprSolve A u b).1 = maxVerticesSavedPath T {u} b d ∧
      (treeDprSolve A u b).2 ≤ 4 * n := by
  classical
  have ⟨hperm, hlt, hs₁_le⟩ := treeBranchSizes_spec hA hT u
  have ⟨hb_val, hb_st⟩ := bucketTopKSum_spec n b (treeBranchSizes A u).1 hlt
  have hchar := maxVerticesSavedPath_tree_singleton hT u b d
  have hlen_le : (treeBranchSizes A u).1.length ≤ n := by
    rw [hperm.length_eq, List.length_map, Finset.length_toList]
    exact (Finset.card_le_univ (T.neighborFinset u)).trans_eq (Fintype.card_fin n)
  refine ⟨?_, ?_⟩
  · rw [treeDprSolve_def]
    dsimp only
    rw [hb_val, topKSum_perm b hperm, ← hchar]
  · rw [treeDprSolve_def]
    dsimp only
    rw [hb_st]
    omega

end LinearTimeSolver

/-! ### 4. Concrete Finite-Tree Solver Witnesses -/

section Witnesses

/-- On `P_5` (`pathGraphAdjList 5`) with initial fire at center `2` and `b = 1`, `treeDprSolve`
computes `2 = maxVerticesSavedPath (pathGraph 5) {2} 1 d` in `15 ≤ 4 * 5` steps. -/
theorem treeDprSolve_pathGraph_five_two (d : ℕ∞) :
    (treeDprSolve (pathGraphAdjList 5) 2 1).1 = 2 ∧
      (treeDprSolve (pathGraphAdjList 5) 2 1).1 = maxVerticesSavedPath (pathGraph 5) {2} 1 d ∧
      (treeDprSolve (pathGraphAdjList 5) 2 1).2 ≤ 4 * 5 := by
  have hspec := treeDprSolve_spec (represents_pathGraphAdjList 5)
    (isTree_pathGraph_add_one 4) (2 : Fin 5) 1 d
  have hval : (treeDprSolve (pathGraphAdjList 5) 2 1).1 = 2 := by decide
  exact ⟨hval, hspec.1, hspec.2⟩

/-- On `P_6` (`pathGraphAdjList 6`) with initial fire at `2` and `b = 1`, `treeDprSolve` computes
`3 = maxVerticesSavedPath (pathGraph 6) {2} 1 d` in linear time. -/
theorem treeDprSolve_pathGraph_six_two (d : ℕ∞) :
    (treeDprSolve (pathGraphAdjList 6) 2 1).1 = 3 ∧
      (treeDprSolve (pathGraphAdjList 6) 2 1).1 = maxVerticesSavedPath (pathGraph 6) {2} 1 d ∧
      (treeDprSolve (pathGraphAdjList 6) 2 1).2 ≤ 4 * 6 := by
  have hspec := treeDprSolve_spec (represents_pathGraphAdjList 6)
    (isTree_pathGraph_add_one 5) (2 : Fin 6) 1 d
  have hval : (treeDprSolve (pathGraphAdjList 6) 2 1).1 = 3 := by decide
  exact ⟨hval, hspec.1, hspec.2⟩

end Witnesses

end SimpleGraph


