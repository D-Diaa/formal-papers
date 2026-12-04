/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.JamisonBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Haslegrave's Lower Bound for Series-Reduced Trees

This module defines series-reduced (homeomorphically irreducible) trees
`SimpleGraph.IsSeriesReducedTree` and proves Haslegrave's sharpened lower bound
`((Nat.card V : ℝ) + 1) / 2 + ((i : ℝ) - 1) / 10 ≤ T.localMeanSubtreeOrder r`, where `i` is the
number of internal (degree at least `2`) vertices of `T`. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

- `SimpleGraph.IsSeriesReducedTree`: predicate that a simple graph is a tree with no vertex of
  degree `2`.

## Main results

- `SimpleGraph.isSeriesReducedTree_def`, `SimpleGraph.IsSeriesReducedTree.isTree`: definitional
  characterization and tree projection for `SimpleGraph.IsSeriesReducedTree`.
- `SimpleGraph.IsSeriesReducedTree.haslegrave_lower_bound`: Haslegrave's lower bound on
  `T.localMeanSubtreeOrder r` for finite series-reduced trees.

## References

- J. Haslegrave (2014), lower bound on the rooted mean subtree order of series-reduced trees.
- R. E. Jamison (1983), lower bound on the average number of nodes in a subtree of a tree
  (formalized in `PaperLib.Combinatorics.SimpleGraph.SubtreeMean.JamisonBounds`).

## Tags

simple graph, tree, series-reduced tree, mean subtree order, Haslegrave bound
-/

public section

namespace SimpleGraph

section SeriesReducedBounds

universe u
variable {V : Type u}

/-- A simple graph `G` is a *series-reduced tree* if it is a tree with no vertex of degree `2`. -/
@[expose] def IsSeriesReducedTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∀ v : V, (G.neighborSet v).ncard ≠ 2

/-- Definitional characterization of `SimpleGraph.IsSeriesReducedTree`. -/
theorem isSeriesReducedTree_def (G : SimpleGraph V) :
    G.IsSeriesReducedTree ↔ G.IsTree ∧ ∀ v : V, (G.neighborSet v).ncard ≠ 2 := Iff.rfl

/-- Every series-reduced tree is a tree. -/
theorem IsSeriesReducedTree.isTree {G : SimpleGraph V} (hSR : G.IsSeriesReducedTree) : G.IsTree :=
  hSR.1

private theorem prod_one_add_ge_two_mul_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (hs : 2 ≤ s.card) (ha : ∀ i ∈ s, 1 ≤ a i) :
    2 * ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  have h2 : ∀ x y : ι, x ≠ y → 1 ≤ a x → 1 ≤ a y →
      2 * (a x + a y) ≤ (1 + a x) * (1 + a y) := fun x y _ hx hy ↦ by nlinarith
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert z s hz ih =>
    rw [Finset.card_insert_of_notMem hz] at hs; rw [Finset.sum_insert hz, Finset.prod_insert hz]
    rcases Nat.eq_or_lt_of_le (show 1 ≤ s.card by omega) with hs1 | hs2
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hs1.symm
      simpa [Finset.sum_singleton, Finset.prod_singleton] using h2 z y
        (fun h ↦ hz (h ▸ Finset.mem_singleton_self y)) (ha z (Finset.mem_insert_self _ _))
        (ha y (by simp))
    · have hP := ih hs2 fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hS : 2 ≤ ∑ i ∈ s, a i := calc 2 ≤ s.card := hs2
        _ = ∑ _i ∈ s, 1 := by simp
        _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have haz := ha z (Finset.mem_insert_self _ _); nlinarith

private theorem branchGraph_neighborSet_ncard [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) {o c : V} (hc : hG.IsChild o o c) (x : hG.sector o c) :
    (G.neighborSet x.1).ncard =
      (if x.1 = c then 1 else 0) + ((hG.branchGraph o c).neighborSet x).ncard := by
  by_cases hxc : x.1 = c
  · have hxeq : x = ⟨c, hG.self_mem_sector o c⟩ := Subtype.ext hxc
    subst hxeq; simp only [↓reduceIte]
    have hset : G.neighborSet c =
        insert o (Subtype.val ''
          ((hG.branchGraph o c).neighborSet ⟨c, hG.self_mem_sector o c⟩)) := by
      ext y; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_image]
      refine ⟨fun hadj ↦ ?_, ?_⟩
      · by_cases hyo : y = o
        · exact Or.inl hyo
        · right
          rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hcy | hyc
          · exact ⟨⟨y, ((hG.isChild_def o c y).mp hcy).2⟩, hadj, rfl⟩
          · exact (hyo ((hG.isAncestor_treeParent_of_isChild hyc).symm.trans
              (hG.isAncestor_treeParent_of_isChild hc))).elim
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hc.adj.symm
        · exact hy
    have hnot_o : o ∉ Subtype.val ''
        ((hG.branchGraph o c).neighborSet ⟨c, hG.self_mem_sector o c⟩) := by
      rintro ⟨y, _, hyo⟩
      have hanc : hG.IsAncestor o c o := by
        have := (y.2 : hG.IsAncestor o c y.1); rwa [hyo] at this
      exact hc.ne_root ((hG.isAncestor_root_iff (o := o)).mp hanc)
    rw [hset, add_comm 1, Set.ncard_insert_of_notMem hnot_o (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.val_injective]
  · simp only [hxc, ↓reduceIte, zero_add]
    have hset : G.neighborSet x.1 = Subtype.val '' ((hG.branchGraph o c).neighborSet x) := by
      ext y; simp only [mem_neighborSet, Set.mem_image]
      refine ⟨fun hadj ↦ ?_, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
      rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hxy | hyx
      · exact ⟨⟨y, hG.isAncestor_trans (o := o) (x.2 : hG.IsAncestor o c x.1)
          ((hG.isChild_def o x.1 y).mp hxy).2⟩, hadj, rfl⟩
      · have hy_eq :
            y = ((hG.isTree_branchGraph o c).treeParent ⟨c, hG.self_mem_sector o c⟩ x).1 := by
          rw [hG.branchGraph_treeParent_val o c x hxc]
          exact (hG.isAncestor_treeParent_of_isChild hyx).symm
        refine ⟨((hG.isTree_branchGraph o c).treeParent ⟨c, hG.self_mem_sector o c⟩ x),
          ?_, hy_eq.symm⟩
        change G.Adj x.1
          ((hG.isTree_branchGraph o c).treeParent ⟨c, hG.self_mem_sector o c⟩ x).1
        rw [← hy_eq]; exact hadj
    rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]

private theorem haslegrave_inductive {W : Type u} [Finite W] (G : SimpleGraph W) (hG : G.IsTree)
    (o : W) (h_int : ∀ w : W, w ≠ o → (G.neighborSet w).ncard ≠ 2) :
    (1 ≤ {w : W | 2 ≤ (G.neighborSet w).ncard}.ncard →
      2 * {w : W | 2 ≤ (G.neighborSet w).ncard}.ncard + 1 ≤ Nat.card W) ∧
    (2 ≤ (Set.toFinite (hG.children o o)).toFinset.card →
      2 * Nat.card W - 2 ≤ G.rootedSubtreeCount o) ∧
    (((Nat.card W : ℝ) - 1) / 2 +
      (({w : W | 2 ≤ (G.neighborSet w).ncard}.ncard : ℝ) - 1) / 10 ≤
        G.localMeanSubtreeExcess o) := by
  classical
  suffices h : ∀ (n : ℕ) {U : Type u} [Finite U] (F : SimpleGraph U) (hF : F.IsTree) (r : U),
      Nat.card U = n → (∀ w : U, w ≠ r → (F.neighborSet w).ncard ≠ 2) →
      (1 ≤ {w : U | 2 ≤ (F.neighborSet w).ncard}.ncard →
        2 * {w : U | 2 ≤ (F.neighborSet w).ncard}.ncard + 1 ≤ Nat.card U) ∧
      (2 ≤ (Set.toFinite (hF.children r r)).toFinset.card →
        2 * Nat.card U - 2 ≤ F.rootedSubtreeCount r) ∧
      (((Nat.card U : ℝ) - 1) / 2 +
        (({w : U | 2 ≤ (F.neighborSet w).ncard}.ncard : ℝ) - 1) / 10 ≤
          F.localMeanSubtreeExcess r) from h (Nat.card W) G hG o rfl h_int
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ F hF r hn hF_int
    let _ : Fintype U := Fintype.ofFinite U
    let _ : Fintype (hF.children r r) := Fintype.ofFinite _
    let C := (Set.toFinite (hF.children r r)).toFinset
    let I_F : Set U := {w : U | 2 ≤ (F.neighborSet w).ncard}
    let ic : hF.children r r → ℕ := fun c ↦
      {x : hF.sector r c.1 | 2 ≤ ((hF.branchGraph r c.1).neighborSet x).ncard}.ncard
    -- Step 1: Apply the strong induction hypothesis to each child branch `(F_c, c)`.
    have h_ih_c : ∀ c : hF.children r r,
        (1 ≤ ic c → 2 * ic c + 1 ≤ Nat.card (hF.sector r c.1)) ∧
        (2 ≤ (Set.toFinite ((hF.isTree_branchGraph r c.1).children
          ⟨c.1, hF.self_mem_sector r c.1⟩ ⟨c.1, hF.self_mem_sector r c.1⟩)).toFinset.card →
          2 * Nat.card (hF.sector r c.1) - 2 ≤
            (hF.branchGraph r c.1).rootedSubtreeCount ⟨c.1, hF.self_mem_sector r c.1⟩) ∧
        (((Nat.card (hF.sector r c.1) : ℝ) - 1) / 2 + ((ic c : ℝ) - 1) / 10 ≤
          (hF.branchGraph r c.1).localMeanSubtreeExcess ⟨c.1, hF.self_mem_sector r c.1⟩) :=
      fun c ↦ by
        refine ih (Nat.card (hF.sector r c.1)) (hn ▸ hF.card_sector_lt c.2)
          (hF.branchGraph r c.1) (hF.isTree_branchGraph r c.1)
          ⟨c.1, hF.self_mem_sector r c.1⟩ rfl fun x hx ↦ ?_
        have hxc : x.1 ≠ c.1 := fun h ↦ hx (Subtype.ext h)
        have hxr : x.1 ≠ r := fun h ↦ c.2.ne_root ((hF.isAncestor_root_iff (o := r)).mp
          (by simpa [h] using (x.2 : hF.IsAncestor r c.1 x.1)))
        have hd := branchGraph_neighborSet_ncard hF c.2 x
        rw [ite_eq_right_iff.mpr (fun h ↦ (hxc h).elim), zero_add] at hd; rw [← hd]
        exact hF_int x.1 hxr
    have hC_card_eq : (Finset.univ : Finset (hF.children r r)).card = C.card := by
      rw [← Set.ncard_coe_finset C, Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]; congr 1; ext x; simp [C]
    have hdeg_r : (F.neighborSet r).ncard = C.card := by
      rw [hF.neighborSet_ncard_root r, Nat.card_eq_fintype_card, ← Finset.card_univ, hC_card_eq]
    -- Step 2: Decompose the internal-vertex count `I_F.ncard` across the root and child sectors.
    have hI_eq : I_F.ncard = (if 2 ≤ C.card then 1 else 0) + ∑ c : hF.children r r, ic c := by
      let piece : hF.children r r → Set U := fun c ↦
        Subtype.val '' {x : hF.sector r c.1 | 2 ≤ ((hF.branchGraph r c.1).neighborSet x).ncard}
      have hpiece_sub : ∀ c, piece c ⊆ hF.sector r c.1 := fun c _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
      have h_iff : ∀ (c : hF.children r r) (x : hF.sector r c.1),
          x.1 ∈ I_F ↔ 2 ≤ ((hF.branchGraph r c.1).neighborSet x).ncard := fun c x ↦ by
        have hd := branchGraph_neighborSet_ncard hF c.2 x
        by_cases hxc : x.1 = c.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxc).elim)] at hd
          have hne2 : (F.neighborSet x.1).ncard ≠ 2 := by rw [hxc]; exact hF_int c.1 c.2.ne_root
          change 2 ≤ (F.neighborSet x.1).ncard ↔ _; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hxc h).elim), zero_add] at hd
          change 2 ≤ (F.neighborSet x.1).ncard ↔ _; omega
      have hdecomp : I_F = (if r ∈ I_F then {r} else ∅) ∪
          ⋃ c ∈ (Finset.univ : Finset (hF.children r r)), piece c := by
        ext v; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left, piece,
          Set.mem_image]
        by_cases hvr : v = r
        · subst hvr; split_ifs with hr
          · simp only [Set.mem_singleton_iff, true_or, hr]
          · simp only [Set.mem_empty_iff_false, false_or, hr, false_iff, not_exists]
            rintro c y ⟨_, hyr⟩
            exact c.2.ne_root ((hF.isAncestor_root_iff (o := v)).mp (by simpa [hyr] using y.2))
        · have hleft : v ∉ (if r ∈ I_F then ({r} : Set U) else ∅) := by split_ifs <;> simp [hvr]
          simp only [hleft, false_or]
          refine ⟨fun hv ↦ ?_, fun ⟨c, x, hx, hxv⟩ ↦ hxv ▸ (h_iff c x).mpr hx⟩
          obtain ⟨c, ⟨hrc, hvc⟩, -⟩ :=
            (hF.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨by simp, hvr⟩
          exact ⟨⟨c, hrc⟩, ⟨v, hvc⟩, (h_iff ⟨c, hrc⟩ ⟨v, hvc⟩).mp hv, rfl⟩
      have hunion_card : ∀ s : Finset (hF.children r r),
          (⋃ c ∈ s, piece c).ncard = ∑ c ∈ s, ic c := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          have hbi : (⋃ c ∈ insert a s, piece c) = piece a ∪ ⋃ c ∈ s, piece c := by ext x; simp
          have hdisj : Disjoint (piece a) (⋃ c ∈ s, piece c) := by
            rw [Set.disjoint_iUnion_right]; intro c; rw [Set.disjoint_iUnion_right]; intro hc
            exact (hF.disjoint_sector_of_isChild_ne a.2 c.2
              (Subtype.coe_ne_coe.mpr fun h ↦ ha (h ▸ hc))).mono (hpiece_sub a) (hpiece_sub c)
          rw [hbi, Finset.sum_insert ha,
            Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            Set.ncard_image_of_injective _ Subtype.val_injective, ihs]
      have hdisj_r : Disjoint (if r ∈ I_F then ({r} : Set U) else ∅)
          (⋃ c ∈ (Finset.univ : Finset (hF.children r r)), piece c) := by
        split_ifs with hr
        · rw [Set.disjoint_singleton_left, Set.mem_iUnion]; rintro ⟨c, hc⟩
          rw [Set.mem_iUnion] at hc; obtain ⟨_, hrp⟩ := hc
          exact c.2.ne_root ((hF.isAncestor_root_iff (o := r)).mp (hpiece_sub c hrp))
        · exact Set.empty_disjoint _
      rw [hdecomp, Set.ncard_union_eq hdisj_r (Set.toFinite _) (Set.toFinite _), hunion_card]
      congr 1; change (if 2 ≤ (F.neighborSet r).ncard then ({r} : Set U) else ∅).ncard = _
      rw [hdeg_r]; split_ifs <;> simp
    have hcard_sum : Nat.card U = 1 + ∑ c : hF.children r r, Nat.card (hF.sector r c.1) := by
      rw [hF.card_eq_one_add_sum_children r]
      exact congrArg (1 + ·) (Finset.sum_subtype C (fun c ↦ Set.Finite.mem_toFinset _) _)
    -- Step 3: Prove the vertex-count bound (a) and rooted-subtree-count bound (b).
    have hA : 1 ≤ I_F.ncard → 2 * I_F.ncard + 1 ≤ Nat.card U := fun hi1 ↦ by
      by_cases hk2 : 2 ≤ C.card
      · rw [hI_eq, ite_eq_left_iff.mpr (fun h ↦ (h hk2).elim)] at hi1 ⊢
        have hterm_le : ∀ c : hF.children r r, 2 * ic c + 1 ≤ Nat.card (hF.sector r c.1) :=
          fun c ↦ by
            by_cases hic0 : ic c = 0
            · have : 1 ≤ Nat.card (hF.sector r c.1) :=
                Nat.card_pos_iff.mpr ⟨⟨⟨c.1, hF.self_mem_sector r c.1⟩⟩, inferInstance⟩
              omega
            · exact (h_ih_c c).1 (by omega)
        calc 2 * (1 + ∑ c : hF.children r r, ic c) + 1
            ≤ 1 + ∑ c : hF.children r r, (2 * ic c + 1) := by
              rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                mul_one, hC_card_eq]; omega
          _ ≤ 1 + ∑ c : hF.children r r, Nat.card (hF.sector r c.1) :=
              Nat.add_le_add_left (Finset.sum_le_sum fun c _ ↦ hterm_le c) 1
          _ = Nat.card U := hcard_sum.symm
      · rw [hI_eq, ite_eq_right_iff.mpr (fun h ↦ (hk2 h).elim), zero_add] at hi1 ⊢
        rcases Nat.eq_zero_or_pos C.card with hk0 | hk1
        · have hempty : IsEmpty (hF.children r r) :=
            Fintype.card_eq_zero_iff.mp (by rw [← Finset.card_univ, hC_card_eq, hk0])
          rw [Finset.univ_eq_empty_iff.mpr hempty, Finset.sum_empty] at hi1; simp at hi1
        · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by rw [hC_card_eq]; omega)
          rw [hc_eq, Finset.sum_singleton] at hi1 ⊢
          rw [hcard_sum, hc_eq, Finset.sum_singleton]; have := (h_ih_c c).1 hi1; omega
    have hB : 2 ≤ C.card → 2 * Nat.card U - 2 ≤ F.rootedSubtreeCount r := fun hk2 ↦ by
      rw [hF.rootedSubtreeCount_eq_prod_children r, hF.card_eq_one_add_sum_children r]
      calc 2 * (1 + ∑ c ∈ C, Nat.card (hF.sector r c)) - 2
          = 2 * ∑ c ∈ C, Nat.card (hF.sector r c) := by omega
        _ ≤ ∏ c ∈ C, (1 + Nat.card (hF.sector r c)) :=
            prod_one_add_ge_two_mul_sum C (fun c ↦ Nat.card (hF.sector r c)) hk2 fun c _ ↦
              Nat.card_pos_iff.mpr ⟨⟨⟨c, hF.self_mem_sector r c⟩⟩, inferInstance⟩
        _ ≤ ∏ c ∈ C, (1 + (hF.branchGraph r c).rootedSubtreeCount ⟨c, hF.self_mem_sector r c⟩) :=
            Finset.prod_le_prod fun c _ ↦ Nat.add_le_add_left
              ((hF.isTree_branchGraph r c).card_le_rootedSubtreeCount _) 1
    refine ⟨hA, hB, ?_⟩
    -- Step 4: Bound each child branch's contribution to `F.localMeanSubtreeExcess r`.
    have hbranch : ∀ c : hF.children r r,
        (Nat.card (hF.sector r c.1) : ℝ) / 2 +
          ((if 2 ≤ C.card then (ic c : ℝ) else ((ic c : ℝ) - 1)) / 10) ≤
        (((hF.branchGraph r c.1).rootedSubtreeCount ⟨c.1, hF.self_mem_sector r c.1⟩ : ℝ) /
          (1 + ((hF.branchGraph r c.1).rootedSubtreeCount
            ⟨c.1, hF.self_mem_sector r c.1⟩ : ℝ))) *
        (1 + (hF.branchGraph r c.1).localMeanSubtreeExcess ⟨c.1, hF.self_mem_sector r c.1⟩) := by
      intro c
      let Fc := hF.branchGraph r c.1; let hFc := hF.isTree_branchGraph r c.1
      let rc : hF.sector r c.1 := ⟨c.1, hF.self_mem_sector r c.1⟩
      let mR : ℝ := Nat.card (hF.sector r c.1); let NR : ℝ := Fc.rootedSubtreeCount rc
      have hm_pos : 0 < mR := Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨rc⟩, inferInstance⟩)
      have hN_pos : 0 < NR := Nat.cast_pos.mpr (hFc.one_le_rootedSubtreeCount rc)
      by_cases hic0 : ic c = 0
      · have hJam := hFc.jamison_average_1983 rc
        have hEx : Fc.localMeanSubtreeExcess rc = Fc.localMeanSubtreeOrder rc - 1 :=
          localMeanSubtreeExcess_def Fc rc
        have hN_ge : mR ≤ NR := Nat.cast_le.mpr (hFc.card_le_rootedSubtreeCount rc)
        have hfrac : mR / (mR + 1) ≤ NR / (1 + NR) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith [mul_nonneg hm_pos.le (sub_nonneg.mpr hN_ge)]
        have hprod : mR / 2 ≤ (NR / (1 + NR)) * (1 + Fc.localMeanSubtreeExcess rc) := by
          calc mR / 2 = (mR / (mR + 1)) * ((mR + 1) / 2) := by
                field_simp [show mR + 1 ≠ 0 by linarith]
            _ ≤ (NR / (1 + NR)) * (1 + Fc.localMeanSubtreeExcess rc) :=
                mul_le_mul hfrac (by linarith) (by linarith) (div_nonneg hN_pos.le (by linarith))
        change mR / 2 + ((if 2 ≤ C.card then (ic c : ℝ) else ((ic c : ℝ) - 1)) / 10) ≤
          (NR / (1 + NR)) * (1 + Fc.localMeanSubtreeExcess rc)
        simp only [hic0, Nat.cast_zero]; split_ifs <;> linarith
      · have hic1 : 1 ≤ ic c := by omega
        have hn_ge3 : 3 ≤ Nat.card (hF.sector r c.1) := by have := (h_ih_c c).1 hic1; omega
        have hCc_ge2 : 2 ≤ (Set.toFinite (hFc.children rc rc)).toFinset.card := by
          by_contra hlt
          have hcard_lt : Nat.card (hFc.children rc rc) < 2 := by
            rw [Nat.card_coe_set_eq, ← Set.Finite.coe_toFinset (Set.toFinite (hFc.children rc rc)),
              Set.ncard_coe_finset]; omega
          have hd_c := branchGraph_neighborSet_ncard hF c.2 rc
          simp only [rc, ↓reduceIte, hFc.neighborSet_ncard_root rc] at hd_c
          have hdeg_rc : (Fc.neighborSet rc).ncard = Nat.card (hFc.children rc rc) :=
            hFc.neighborSet_ncard_root rc
          have hne2 := hF_int c.1 c.2.ne_root
          have h_empty : IsEmpty {x : hF.sector r c.1 // 2 ≤ (Fc.neighborSet x).ncard} :=
            ⟨fun x ↦ by
              by_cases hxr : x.1 = rc
              · have h2 := x.2; rw [hxr] at h2; omega
              · change (F.neighborSet c.1).ncard = 1 + Nat.card (hFc.children rc rc) at hd_c
                have hcard0 : Nat.card (hFc.children rc rc) = 0 := by omega
                obtain ⟨b, ⟨hb, _⟩, -⟩ :=
                  (hFc.mem_sector_ne_iff_existsUnique_child (o := rc)).mp ⟨by simp, hxr⟩
                have hpos : 0 < Nat.card (hFc.children rc rc) :=
                  Nat.card_pos_iff.mpr ⟨⟨⟨b, hb⟩⟩, inferInstance⟩
                exact Nat.not_lt_zero _ (hcard0 ▸ hpos)⟩
          have : ic c = 0 := by
            change Nat.card {x : hF.sector r c.1 // 2 ≤ (Fc.neighborSet x).ncard} = 0
            rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero_iff.mpr h_empty
          omega
        have hN_ge : 2 * mR - 2 ≤ NR := by
          have hcast : ((2 * Nat.card (hF.sector r c.1) - 2 : ℕ) : ℝ) + 2 = 2 * mR := by
            have hnat := congrArg (Nat.cast (R := ℝ)) (by omega :
              (2 * Nat.card (hF.sector r c.1) - 2 : ℕ) + 2 = 2 * Nat.card (hF.sector r c.1))
            push_cast at hnat; exact hnat
          have hleR : ((2 * Nat.card (hF.sector r c.1) - 2 : ℕ) : ℝ) ≤ NR :=
            Nat.cast_le.mpr ((h_ih_c c).2.1 hCc_ge2)
          linarith
        have hE_ih := (h_ih_c c).2.2; have hnR : (3 : ℝ) ≤ mR := Nat.cast_le.mpr hn_ge3
        have hiR : 2 * (ic c : ℝ) + 1 ≤ mR := by
          have h := Nat.cast_le (α := ℝ).mpr ((h_ih_c c).1 hic1); push_cast at h; exact h
        have h1ic : (1 : ℝ) ≤ (ic c : ℝ) := by exact_mod_cast hic1
        have hfrac : (2 * mR - 2) / (2 * mR - 1) ≤ NR / (1 + NR) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hprod : ((2 * mR - 2) / (2 * mR - 1)) * ((mR + 1) / 2 + ((ic c : ℝ) - 1) / 10) ≤
            (NR / (1 + NR)) * (1 + Fc.localMeanSubtreeExcess rc) :=
          mul_le_mul hfrac (by linarith) (by linarith) (div_nonneg hN_pos.le (by linarith))
        have hpoly : mR / 2 + (ic c : ℝ) / 10 ≤
            ((2 * mR - 2) / (2 * mR - 1)) * ((mR + 1) / 2 + ((ic c : ℝ) - 1) / 10) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
        change mR / 2 + ((if 2 ≤ C.card then (ic c : ℝ) else ((ic c : ℝ) - 1)) / 10) ≤
          (NR / (1 + NR)) * (1 + Fc.localMeanSubtreeExcess rc)
        split_ifs <;> linarith
    -- Step 5: Sum child branch bounds via the recursive excess formula.
    have hn_sub : (Nat.card U : ℝ) - 1 =
        ∑ c : hF.children r r, (Nat.card (hF.sector r c.1) : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hcard_sum; push_cast at hcast; linarith
    rw [hF.localMeanSubtreeExcess_eq_sum_children r, hF.finset_sum_children_eq, hn_sub,
      div_eq_mul_inv, Finset.sum_mul]
    by_cases hk2 : 2 ≤ C.card
    · have hi_sub : (I_F.ncard : ℝ) - 1 = ∑ c : hF.children r r, (ic c : ℝ) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) hI_eq
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hk2).elim)] at hcast; push_cast at hcast; linarith
      rw [hi_sub, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hb := hbranch c; rw [ite_eq_left_iff.mpr (fun h ↦ (h hk2).elim)] at hb; linarith
    · rcases Nat.eq_zero_or_pos C.card with hk0 | hk1
      · have hempty : IsEmpty (hF.children r r) :=
          Fintype.card_eq_zero_iff.mp (by rw [← Finset.card_univ, hC_card_eq, hk0])
        have huniv0 : (Finset.univ : Finset (hF.children r r)) = ∅ :=
          Finset.univ_eq_empty_iff.mpr hempty
        have hi0 : I_F.ncard = 0 := by
          rw [hI_eq, ite_eq_right_iff.mpr (fun h ↦ (hk2 h).elim), huniv0]; simp
        rw [huniv0, Finset.sum_empty, Finset.sum_empty, zero_add]
        change ((I_F.ncard : ℝ) - 1) / 10 ≤ 0
        rw [hi0]; norm_num
      · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by rw [hC_card_eq]; omega)
        have hi_eq_c : I_F.ncard = ic c := by
          rw [hI_eq, ite_eq_right_iff.mpr (fun h ↦ (hk2 h).elim), zero_add, hc_eq,
            Finset.sum_singleton]
        rw [hi_eq_c, hc_eq, Finset.sum_singleton, Finset.sum_singleton]
        have hb := hbranch c; rw [ite_eq_right_iff.mpr (fun h ↦ (hk2 h).elim)] at hb; linarith

/-- Haslegrave's lower bound on the local mean subtree order of a finite series-reduced tree `T`
with `i` vertices of degree at least `2`:
`((Nat.card V : ℝ) + 1) / 2 + ((i : ℝ) - 1) / 10 ≤ T.localMeanSubtreeOrder r`. -/
theorem IsSeriesReducedTree.haslegrave_lower_bound [Finite V] {T : SimpleGraph V}
    (hSR : T.IsSeriesReducedTree) (r : V) :
    ((Nat.card V : ℝ) + 1) / 2 +
      (({v : V | 2 ≤ (T.neighborSet v).ncard}.ncard : ℝ) - 1) / 10 ≤
        T.localMeanSubtreeOrder r := by
  have hE := (haslegrave_inductive T hSR.1 r fun w _ ↦ hSR.2 w).2.2
  rw [localMeanSubtreeExcess_def] at hE; linarith

end SeriesReducedBounds

end SimpleGraph
