/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.CoarseWiring.Basic
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divide-and-Conquer Separation-Profile Lower Bounds for Coarse Wirings

This module establishes the divide-and-conquer cut-number and separation-profile lower bounds for
coarse `k`-wirings into bounded-degree graphs.

## Main declarations

* `PaperLib.SimpleGraph.cutNumber_le_sum_separationProfile_of_wiring`,
  `PaperLib.SimpleGraph.cutNumber_le_tsum_separationProfile_of_wiring`:
  divide-and-conquer cut bound for any finite graph `Γ` and coarse `k`-wiring into a graph `Y`
  of maximum degree at most `Δ_Y`.
* `PaperLib.SimpleGraph.tsum_separationProfile_dyadic_eq_sum`:
  finite-support equality for the dyadic separation-profile series.
* `PaperLib.SimpleGraph.separationProfile_le_sum_of_wiringProfile`,
  `PaperLib.SimpleGraph.separationProfile_le_tsum_of_wiringProfile`:
  wiring-profile form (`\label{prop:sp-wl-sep-lb}`).
-/

public section

open Finset Set
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Divide-and-Conquer Separation Bound for Coarse Wirings -/

section DivideAndConquer

variable {V W : Type*}

private lemma cutNumber_induce_finset_le_separationProfile (Y : SimpleGraph W) (S : Finset W) :
    (cutNumber (Y.induce (S : Set W)) : ℝ) ≤ separationProfile Y (S.card : ℝ) :=
  separationProfile_le_of_subgraph_embed
    (⟨Subtype.val, fun h ↦ h⟩ : Y.induce (S : Set W) →g Y) Subtype.val_injective (by simp)

private lemma encard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ (s : Set α), f a).encard ≤ ∑ a ∈ s, (f a).encard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat iht =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hat]
    exact (Set.encard_union_le _ _).trans (add_le_add_right iht _)

private lemma mem_support_walk_iff_eq_or_exists_edge {Y : SimpleGraph W} {w₁ w₂ y : W}
    (q : Y.Walk w₁ w₂) (hy : y ∈ q.support) :
    (y = w₁ ∧ w₁ = w₂) ∨ ∃ e' ∈ q.edges, y ∈ e' := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hy
    exact Or.inl ⟨hy, rfl⟩
  | @cons a b c hab q' ih =>
    simp only [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact Or.inr ⟨s(y, b), by simp, Sym2.mem_mk_left _ _⟩
    · rcases ih hy' with ⟨rfl, _⟩ | ⟨e', he', hye'⟩
      · exact Or.inr ⟨s(a, y), by simp, Sym2.mem_mk_right _ _⟩
      · exact Or.inr ⟨e', by simp [he'], hye'⟩

private lemma exists_cut_finset_of_wiring_aux [Fintype V] (Y : SimpleGraph W) (f : V → W) :
    ∀ (n : ℕ) (S : Finset W), S.card ≤ n →
      ∃ C' : Finset W, C' ⊆ S ∧
        (∀ c : (Y.induce {w : W | w ∈ S ∧ w ∉ C'}).ConnectedComponent,
          2 * ({v : V | ∃ h : f v ∈ S ∧ f v ∉ C',
            (⟨f v, h⟩ : {w : W | w ∈ S ∧ w ∉ C'}) ∈ c.supp}).ncard ≤ Fintype.card V) ∧
        (C'.card : ℝ) ≤ ∑ s ∈ Finset.range (Nat.clog 2 (S.card + 1) + 1),
          separationProfile Y ((S.card : ℝ) / (2 : ℝ) ^ s) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hS0
    refine ⟨∅, Finset.Subset.rfl, ?_, by simp [separationProfile_of_lt_one]⟩
    intro c
    obtain ⟨⟨w, hw, _⟩, _⟩ := c.exists_rep
    simp at hw
  | succ n ih =>
    intro S hS
    by_cases hS0 : S.card = 0
    · exact ih S (by omega)
    have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
    let G_S : SimpleGraph (S : Set W) := Y.induce (S : Set W)
    obtain ⟨Bsub, hBsub_card, hBsub_cut⟩ := exists_isCutSet_card_eq_cutNumber G_S
    let B : Finset W := Bsub.image Subtype.val
    have hB_sub : B ⊆ S := by
      intro w hw
      obtain ⟨⟨w', hw'⟩, _, rfl⟩ := Finset.mem_image.mp hw
      exact hw'
    have hB_card : B.card = cutNumber G_S := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hBsub_card]
    have hB_le_sep : (B.card : ℝ) ≤ separationProfile Y (S.card : ℝ) := by
      rw [hB_card]
      exact cutNumber_induce_finset_le_separationProfile Y S
    let eSB : G_S.induce {x : (S : Set W) | x ∉ Bsub} ≃g
        Y.induce {w : W | w ∈ S ∧ w ∉ B} :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun hmem ↦ by
          obtain ⟨y, hyB, hyval⟩ := Finset.mem_image.mp hmem
          exact x.2 ((Subtype.ext hyval : y = x.1) ▸ hyB)⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun hmem ↦
          y.2.2 (Finset.mem_image.mpr ⟨⟨y.1, y.2.1⟩, hmem, rfl⟩)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    let preimCount (c : (Y.induce {w : W | w ∈ S ∧ w ∉ B}).ConnectedComponent) : ℕ :=
      ({v : V | ∃ h : f v ∈ S ∧ f v ∉ B,
        (⟨f v, h⟩ : {w : W | w ∈ S ∧ w ∉ B}) ∈ c.supp}).ncard
    by_cases hbig : ∃ c : (Y.induce {w : W | w ∈ S ∧ w ∉ B}).ConnectedComponent,
        Fintype.card V < 2 * preimCount c
    · obtain ⟨c₀, hc₀_big⟩ := hbig
      let c₀' : (G_S.induce {x : (S : Set W) | x ∉ Bsub}).ConnectedComponent :=
        eSB.connectedComponentEquiv.symm c₀
      have hc₀_card_le : 2 * Nat.card c₀.supp ≤ S.card := by
        have h1 := (isCutSet_iff G_S Bsub).mp hBsub_cut c₀'
        have h2 : Nat.card c₀.supp = Nat.card c₀'.supp := by
          have hs : eSB.connectedComponentEquiv c₀' = c₀ :=
            eSB.connectedComponentEquiv.apply_symm_apply c₀
          calc Nat.card c₀.supp = Nat.card (eSB.connectedComponentEquiv c₀').supp := by rw [hs]
            _ = Nat.card c₀'.supp := (Nat.card_congr (ConnectedComponent.isoEquivSupp eSB c₀')).symm
        simpa [h2, Fintype.card_coe] using h1
      let S₁ : Finset W := S.filter fun w ↦
        ∃ h : w ∈ S ∧ w ∉ B, (⟨w, h⟩ : {w : W | w ∈ S ∧ w ∉ B}) ∈ c₀.supp
      have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ S
      have hS₁_card : S₁.card = Nat.card c₀.supp := by
        let eS₁ : (S₁ : Set W) ≃ c₀.supp :=
          { toFun := fun x ↦
              have hx := (Finset.mem_filter.mp x.2).2
              ⟨⟨x.1, hx.1⟩, hx.2⟩
            invFun := fun y ↦ ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2.1, y.1.2, y.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr eS₁
      have h2S₁_le : 2 * S₁.card ≤ S.card := by omega
      have hS₁_le_n : S₁.card ≤ n := by omega
      obtain ⟨C₁, hC₁_sub, hC₁_cut, hC₁_bound⟩ := ih S₁ hS₁_le_n
      refine ⟨B ∪ C₁, Finset.union_subset hB_sub (hC₁_sub.trans hS₁_sub), ?_, ?_⟩
      · intro d
        obtain ⟨⟨w₀, hw₀S, hw₀BC⟩, hw₀_mem⟩ := d.exists_rep
        have hw₀B : w₀ ∉ B := fun h ↦ hw₀BC (Finset.mem_union_left C₁ h)
        have hw₀C₁ : w₀ ∉ C₁ := fun h ↦ hw₀BC (Finset.mem_union_right B h)
        let d_comp : (Y.induce {w : W | w ∈ S ∧ w ∉ B}).ConnectedComponent :=
          (Y.induce {w : W | w ∈ S ∧ w ∉ B}).connectedComponentMk ⟨w₀, hw₀S, hw₀B⟩
        let incl : Y.induce {w : W | w ∈ S ∧ w ∉ B ∪ C₁} →g Y.induce {w : W | w ∈ S ∧ w ∉ B} :=
          { toFun := fun z ↦ ⟨z.1, z.2.1, fun h ↦ z.2.2 (Finset.mem_union_left C₁ h)⟩
            map_rel' := fun h ↦ h }
        have hd_sub_comp : ∀ (x : {w : W | w ∈ S ∧ w ∉ B ∪ C₁}), x ∈ d.supp →
            incl x ∈ d_comp.supp := by
          intro x hx
          have hreach : (Y.induce {w : W | w ∈ S ∧ w ∉ B ∪ C₁}).Reachable ⟨w₀, hw₀S, hw₀BC⟩ x := by
            rw [ConnectedComponent.mem_supp_iff] at hx
            exact ConnectedComponent.exact (hw₀_mem.trans hx.symm)
          obtain ⟨p⟩ := hreach
          have hreach' : (Y.induce {w : W | w ∈ S ∧ w ∉ B}).Reachable
              ⟨w₀, hw₀S, hw₀B⟩ (incl x) := ⟨p.map incl⟩
          rw [ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.sound hreach'.symm
        by_cases hd_eq : d_comp = c₀
        · have hw₀S₁ : w₀ ∈ S₁ := by
            refine Finset.mem_filter.mpr ⟨hw₀S, ⟨hw₀S, hw₀B⟩, ?_⟩
            rw [← hd_eq, ConnectedComponent.mem_supp_iff]
          let d₁ : (Y.induce {w : W | w ∈ S₁ ∧ w ∉ C₁}).ConnectedComponent :=
            (Y.induce {w : W | w ∈ S₁ ∧ w ∉ C₁}).connectedComponentMk ⟨w₀, hw₀S₁, hw₀C₁⟩
          have hset_sub :
              {v : V | ∃ h : f v ∈ S ∧ f v ∉ B ∪ C₁,
                (⟨f v, h⟩ : {w : W | w ∈ S ∧ w ∉ B ∪ C₁}) ∈ d.supp} ⊆
              {v : V | ∃ h : f v ∈ S₁ ∧ f v ∉ C₁,
                (⟨f v, h⟩ : {w : W | w ∈ S₁ ∧ w ∉ C₁}) ∈ d₁.supp} := by
            intro v ⟨hmem, hdv⟩
            have hreach : (Y.induce {w : W | w ∈ S ∧ w ∉ B ∪ C₁}).Reachable
                ⟨w₀, hw₀S, hw₀BC⟩ ⟨f v, hmem⟩ := by
              rw [ConnectedComponent.mem_supp_iff] at hdv
              exact ConnectedComponent.exact (hw₀_mem.trans hdv.symm)
            obtain ⟨p⟩ := hreach
            have hp_S₁ : ∀ z ∈ p.support, z.1 ∈ S₁ ∧ z.1 ∉ C₁ := by
              intro z hz
              have hz_reach : (Y.induce {w : W | w ∈ S ∧ w ∉ B ∪ C₁}).Reachable
                  ⟨w₀, hw₀S, hw₀BC⟩ z := ⟨p.takeUntil z hz⟩
              have hz_d : z ∈ d.supp := by
                rw [ConnectedComponent.mem_supp_iff]
                exact (ConnectedComponent.sound hz_reach.symm).trans hw₀_mem
              have hz_c₀ := hd_sub_comp z hz_d
              rw [hd_eq] at hz_c₀
              exact ⟨Finset.mem_filter.mpr
                ⟨z.2.1, ⟨z.2.1, fun h ↦ z.2.2 (Finset.mem_union_left C₁ h)⟩, hz_c₀⟩,
                fun h ↦ z.2.2 (Finset.mem_union_right B h)⟩
            have hfv_S₁ : f v ∈ S₁ ∧ f v ∉ C₁ := hp_S₁ ⟨f v, hmem⟩ p.end_mem_support
            have hwalk₁ : ∀ {a b : {w : W | w ∈ S ∧ w ∉ B ∪ C₁}}
                (q : (Y.induce {w : W | w ∈ S ∧ w ∉ B ∪ C₁}).Walk a b),
                (∀ z ∈ q.support, z.1 ∈ S₁ ∧ z.1 ∉ C₁) →
                ∀ ha : a.1 ∈ S₁ ∧ a.1 ∉ C₁, ∀ hb : b.1 ∈ S₁ ∧ b.1 ∉ C₁,
                (Y.induce {w : W | w ∈ S₁ ∧ w ∉ C₁}).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
              intro a b q
              induction q with
              | nil => intro _ ha hb; exact Reachable.refl _
              | @cons x y z hxy r ihr =>
                intro hsupp hx hz
                have hy := hsupp y (by simp)
                exact (Adj.reachable (show (Y.induce {w : W | w ∈ S₁ ∧ w ∉ C₁}).Adj
                  ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy)).trans
                  (ihr (fun w hw ↦ hsupp w (by simp [hw])) hy hz)
            have hreach₁ := hwalk₁ p hp_S₁ ⟨hw₀S₁, hw₀C₁⟩ hfv_S₁
            refine ⟨hfv_S₁, ?_⟩
            rw [ConnectedComponent.mem_supp_iff]
            exact ConnectedComponent.sound hreach₁.symm
          exact (Nat.mul_le_mul_left 2
            (Set.ncard_le_ncard hset_sub (Set.toFinite _))).trans (hC₁_cut d₁)
        · have hdisj : Disjoint
              {v : V | ∃ h : f v ∈ S ∧ f v ∉ B ∪ C₁,
                (⟨f v, h⟩ : {w : W | w ∈ S ∧ w ∉ B ∪ C₁}) ∈ d.supp}
              {v : V | ∃ h : f v ∈ S ∧ f v ∉ B,
                (⟨f v, h⟩ : {w : W | w ∈ S ∧ w ∉ B}) ∈ c₀.supp} := by
            refine Set.disjoint_left.mpr fun v ⟨h1, hd1⟩ ⟨h2, hc2⟩ ↦ ?_
            have hd_in := hd_sub_comp ⟨f v, h1⟩ hd1
            rw [ConnectedComponent.mem_supp_iff] at hd_in hc2
            exact hd_eq (hd_in.symm.trans hc2)
          have hsum_le :
              ({v : V | ∃ h : f v ∈ S ∧ f v ∉ B ∪ C₁,
                (⟨f v, h⟩ : {w : W | w ∈ S ∧ w ∉ B ∪ C₁}) ∈ d.supp}).ncard + preimCount c₀ ≤
                Fintype.card V := by
            rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
            simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set V))
          omega
      · have hclog_lt : Nat.clog 2 (S₁.card + 1) + 1 ≤ Nat.clog 2 (S.card + 1) := by
          have h2le : 2 * S₁.card + 1 ≤ S.card + 1 := by omega
          by_cases hS₁0 : S₁.card = 0
          · rw [hS₁0]
            have h1 : 1 ≤ Nat.clog 2 (S.card + 1) := Nat.clog_pos (by norm_num) (by omega)
            simpa using h1
          · have hstep : Nat.clog 2 (S₁.card + 1) + 1 = Nat.clog 2 (2 * (S₁.card + 1)) := by
              rw [Nat.clog_of_two_le (by norm_num) (by omega : 1 < 2 * (S₁.card + 1))]
              have hdiv : (2 * (S₁.card + 1) + 2 - 1) / 2 = S₁.card + 1 := by omega
              rw [hdiv]
            rw [hstep]
            have hle_pow : 2 * S₁.card + 1 ≤ 2 ^ Nat.clog 2 (S.card + 1) :=
              h2le.trans (Nat.le_pow_clog (by norm_num) _)
            have h2pow_even : 2 * (S₁.card + 1) ≤ 2 ^ Nat.clog 2 (S.card + 1) := by
              have hpos : 0 < Nat.clog 2 (S.card + 1) := Nat.clog_pos (by norm_num) (by omega)
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              have hdvd : 2 ∣ 2 ^ Nat.clog 2 (S.card + 1) := by
                rw [hk, pow_succ]
                exact dvd_mul_left 2 _
              obtain ⟨m, hm⟩ := hdvd
              omega
            exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr h2pow_even
        have hshift :
            ∑ s ∈ Finset.range (Nat.clog 2 (S₁.card + 1) + 1),
                separationProfile Y ((S₁.card : ℝ) / (2 : ℝ) ^ s) ≤
              ∑ s ∈ Finset.range (Nat.clog 2 (S.card + 1)),
                separationProfile Y ((S.card : ℝ) / (2 : ℝ) ^ (s + 1)) := by
          calc ∑ s ∈ Finset.range (Nat.clog 2 (S₁.card + 1) + 1),
                  separationProfile Y ((S₁.card : ℝ) / (2 : ℝ) ^ s)
              ≤ ∑ s ∈ Finset.range (Nat.clog 2 (S₁.card + 1) + 1),
                  separationProfile Y ((S.card : ℝ) / (2 : ℝ) ^ (s + 1)) := by
                refine Finset.sum_le_sum fun s _ ↦ separationProfile_mono Y ?_
                have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
                rw [pow_succ', ← div_div]
                refine div_le_div_of_nonneg_right ?_ h2s.le
                have : (2 : ℝ) * (S₁.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2S₁_le
                linarith
            _ ≤ ∑ s ∈ Finset.range (Nat.clog 2 (S.card + 1)),
                  separationProfile Y ((S.card : ℝ) / (2 : ℝ) ^ (s + 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hclog_lt) fun _ _ _ ↦
                  separationProfile_nonneg Y _
        have hunion_card : ((B ∪ C₁).card : ℝ) ≤ (B.card : ℝ) + (C₁.card : ℝ) := by
          exact_mod_cast Finset.card_union_le B C₁
        rw [Finset.sum_range_succ']
        simp only [pow_zero, div_one]
        linarith
    · push Not at hbig
      refine ⟨B, hB_sub, fun c ↦ hbig c, ?_⟩
      rw [Finset.sum_range_succ']
      simp only [pow_zero, div_one]
      have hnn : 0 ≤ ∑ s ∈ Finset.range (Nat.clog 2 (S.card + 1)),
          separationProfile Y ((S.card : ℝ) / (2 : ℝ) ^ (s + 1)) :=
        Finset.sum_nonneg fun _ _ ↦ separationProfile_nonneg Y _
      linarith

/-- Finite-sum divide-and-conquer separation bound for any coarse `k`-wiring of a finite graph `Γ`
into a bounded-degree graph `Y`. -/
theorem cutNumber_le_sum_separationProfile_of_wiring [Fintype V]
    {Γ : SimpleGraph V} {Y : SimpleGraph W} {Δ_Y k : ℕ}
    (hY : Y.HasMaxDegreeLE Δ_Y) {ψ : Wiring Γ Y} (hψ : ψ.IsCoarse k) :
    (cutNumber Γ : ℝ) ≤ ((2 * Δ_Y + 1) * k : ℝ) *
      ∑ s ∈ Finset.range (Nat.clog 2 (ψ.volume + 1) + 1),
        separationProfile Y ((ψ.volume : ℝ) / (2 : ℝ) ^ s) := by
  classical
  have hfin : ψ.imageVerts.Finite := ψ.imageVerts_finite
  let S : Finset W := hfin.toFinset
  have hS_card : S.card = ψ.volume := by
    rw [Wiring.volume_def, ← Set.ncard_coe_finset, hfin.coe_toFinset]
  obtain ⟨C', _, hC'_cut, hC'_bound⟩ :=
    exists_cut_finset_of_wiring_aux Y ψ.vertexMap S.card S le_rfl
  let C : Finset V := Finset.univ.filter fun u : V ↦
    ψ.vertexMap u ∈ C' ∨ ∃ e : Γ.edgeSet, u ∈ e.1 ∧ ∃ w ∈ C', w ∈ (ψ.edgeWalk e).support
  have hC_cut : IsCutSet Γ C := by
    rw [isCutSet_iff]
    intro d
    obtain ⟨⟨u₀, hu₀C⟩, hu₀_mem⟩ := d.exists_rep
    have hu₀_notC' : ψ.vertexMap u₀ ∉ C' := fun h ↦
      hu₀C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have hu₀_S : ψ.vertexMap u₀ ∈ S := hfin.mem_toFinset.mpr (ψ.vertexMap_mem_imageVerts u₀)
    let cY : (Y.induce {w : W | w ∈ S ∧ w ∉ C'}).ConnectedComponent :=
      (Y.induce {w : W | w ∈ S ∧ w ∉ C'}).connectedComponentMk ⟨ψ.vertexMap u₀, hu₀_S, hu₀_notC'⟩
    have hsub_d : ∀ u : {v : V | v ∉ C}, u ∈ d.supp →
        ∃ h : ψ.vertexMap u.1 ∈ S ∧ ψ.vertexMap u.1 ∉ C',
          (⟨ψ.vertexMap u.1, h⟩ : {w : W | w ∈ S ∧ w ∉ C'}) ∈ cY.supp := by
      intro u hu
      have hreach : (Γ.induce {v : V | v ∉ C}).Reachable ⟨u₀, hu₀C⟩ u := by
        rw [ConnectedComponent.mem_supp_iff] at hu
        exact ConnectedComponent.exact (hu₀_mem.trans hu.symm)
      obtain ⟨p⟩ := hreach
      have hlift : ∀ {w₁ w₂ : W} (qY : Y.Walk w₁ w₂),
          (∀ w ∈ qY.support, w ∈ S ∧ w ∉ C') →
          ∀ hw₁ : w₁ ∈ S ∧ w₁ ∉ C', ∀ hw₂ : w₂ ∈ S ∧ w₂ ∉ C',
          (Y.induce {w : W | w ∈ S ∧ w ∉ C'}).Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ := by
        intro w₁ w₂ qY
        induction qY with
        | nil => intro _ hw₁ hw₂; exact Reachable.refl _
        | @cons s₁ s₂ s₃ hs qY' ihqY =>
          intro hav hs₁ hs₃
          have hs₂ := hav s₂ (by simp)
          exact (Adj.reachable (show (Y.induce {w : W | w ∈ S ∧ w ∉ C'}).Adj
            ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ from hs)).trans
            (ihqY (fun w hw ↦ hav w (by simp [hw])) hs₂ hs₃)
      have hwalk_reach : ∀ {a b : {v : V | v ∉ C}},
          (Γ.induce {v : V | v ∉ C}).Walk a b →
          ∀ ha : ψ.vertexMap a.1 ∈ S ∧ ψ.vertexMap a.1 ∉ C',
          ∀ hb : ψ.vertexMap b.1 ∈ S ∧ ψ.vertexMap b.1 ∉ C',
          (Y.induce {w : W | w ∈ S ∧ w ∉ C'}).Reachable
            ⟨ψ.vertexMap a.1, ha⟩ ⟨ψ.vertexMap b.1, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact Reachable.refl _
        | @cons x y z hxy r ihr =>
          intro hx hz
          have hyS : ψ.vertexMap y.1 ∈ S := hfin.mem_toFinset.mpr (ψ.vertexMap_mem_imageVerts y.1)
          have hyNotC' : ψ.vertexMap y.1 ∉ C' :=
            fun h ↦ y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
          let e : Γ.edgeSet := ⟨s(x.1, y.1), Γ.mem_edgeSet.mpr hxy⟩
          have he_avoid : ∀ w ∈ (ψ.edgeWalk e).support, w ∈ S ∧ w ∉ C' := by
            intro w hw
            refine ⟨hfin.mem_toFinset.mpr (Or.inr (Set.mem_iUnion.mpr ⟨e, hw⟩)), fun hwC' ↦ ?_⟩
            exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr ⟨e, Sym2.mem_mk_left _ _, w, hwC', hw⟩⟩)
          have hxy_reach :
              (Y.induce {w : W | w ∈ S ∧ w ∉ C'}).Reachable
                ⟨ψ.vertexMap x.1, hx⟩ ⟨ψ.vertexMap y.1, ⟨hyS, hyNotC'⟩⟩ := by
            have hsym := mk_edgeFst_edgeSnd Γ e
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · let q := (ψ.edgeWalk e).copy (congrArg ψ.vertexMap h1) (congrArg ψ.vertexMap h2)
              exact hlift q (fun w hw ↦ he_avoid w (by simpa [q] using hw)) hx ⟨hyS, hyNotC'⟩
            · let q := (ψ.edgeWalk e).reverse.copy
                (congrArg ψ.vertexMap h2) (congrArg ψ.vertexMap h1)
              refine hlift q (fun w hw ↦ he_avoid w ?_) hx ⟨hyS, hyNotC'⟩
              simpa [q, Walk.support_reverse] using hw
          exact hxy_reach.trans (ihr ⟨hyS, hyNotC'⟩ hz)
      have huS : ψ.vertexMap u.1 ∈ S := hfin.mem_toFinset.mpr (ψ.vertexMap_mem_imageVerts u.1)
      have huNotC' : ψ.vertexMap u.1 ∉ C' :=
        fun h ↦ u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
      refine ⟨⟨huS, huNotC'⟩, ?_⟩
      rw [ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (hwalk_reach p ⟨hu₀_S, hu₀_notC'⟩ ⟨huS, huNotC'⟩).symm
    let target : Set V := {v : V |
      ∃ h : ψ.vertexMap v ∈ S ∧ ψ.vertexMap v ∉ C',
        (⟨ψ.vertexMap v, h⟩ : {w : W | w ∈ S ∧ w ∉ C'}) ∈ cY.supp}
    have hcard_le : Nat.card d.supp ≤ target.ncard := by
      rw [Set.ncard_def]
      have hinj : Function.Injective (fun x : d.supp ↦ (⟨x.1.1, hsub_d x.1 x.2⟩ : target)) := by
        intro a b hab
        exact Subtype.ext (Subtype.ext (congrArg (fun z : target ↦ z.1) hab))
      exact Nat.card_le_card_of_injective _ hinj
    exact (Nat.mul_le_mul_left 2 hcard_le).trans (hC'_cut cY)
  have hC_card_le : C.card ≤ (2 * Δ_Y + 1) * k * C'.card := by
    let B_vert (y : W) : Set V := {u : V | ψ.vertexMap u = y}
    let B_edge (y : W) : Set V :=
      ⋃ e' ∈ {e' : Sym2 W | e' ∈ Y.edgeSet ∧ y ∈ e'},
        ⋃ e ∈ {e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges}, {edgeFst Γ e, edgeSnd Γ e}
    have hC_sub : (C : Set V) ⊆ ⋃ y ∈ (C' : Set W), (B_vert y ∪ B_edge y) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with huC' | ⟨e, hue, y, hyC', hy_supp⟩
      · exact Set.mem_biUnion huC' (Or.inl rfl)
      · refine Set.mem_biUnion hyC' ?_
        rcases mem_support_walk_iff_eq_or_exists_edge (ψ.edgeWalk e) hy_supp with
            ⟨hy_eq, hend⟩ | ⟨e', he'_mem, hye'⟩
        · left
          rw [← mk_edgeFst_edgeSnd Γ e] at hue
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact hy_eq.symm
          · exact hend.symm.trans hy_eq.symm
        · right
          have he'_edge : e' ∈ Y.edgeSet := by
            cases e' using Sym2.ind with
            | _ x₁ x₂ => exact Y.mem_edgeSet.mpr ((ψ.edgeWalk e).adj_of_mem_edges he'_mem)
          refine Set.mem_biUnion ⟨he'_edge, hye'⟩ (Set.mem_biUnion he'_mem ?_)
          rw [← mk_edgeFst_edgeSnd Γ e] at hue
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hBy_le : ∀ y : W, (B_vert y ∪ B_edge y).encard ≤ ((2 * Δ_Y + 1) * k : ℕ) := by
      intro y
      have h1 : (B_vert y).encard ≤ k := hψ.1 y
      have hinc_le : ({e' : Sym2 W | e' ∈ Y.edgeSet ∧ y ∈ e'}).encard ≤ Δ_Y := by
        have hsub_img : {e' : Sym2 W | e' ∈ Y.edgeSet ∧ y ∈ e'} ⊆
            (fun w ↦ s(y, w)) '' Y.neighborSet y := by
          intro e' ⟨he', hye'⟩
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hye'
          exact ⟨w, Y.mem_edgeSet.mp he', rfl⟩
        exact (Set.encard_le_encard hsub_img).trans
          ((Set.encard_image_le _ _).trans (hY y))
      have hfin_inc : ({e' : Sym2 W | e' ∈ Y.edgeSet ∧ y ∈ e'}).Finite :=
        Set.finite_of_encard_le_coe hinc_le
      have h2 : (B_edge y).encard ≤ (2 * Δ_Y * k : ℕ) := by
        have hinner : ∀ e' ∈ ({e' : Sym2 W | e' ∈ Y.edgeSet ∧ y ∈ e'}),
            (⋃ e ∈ {e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges},
              ({edgeFst Γ e, edgeSnd Γ e} : Set V)).encard ≤ (2 * k : ℕ) := by
          intro e' _
          have hfin_e : ({e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges}).Finite :=
            Set.finite_of_encard_le_coe (hψ.2 e')
          calc (⋃ e ∈ {e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges},
                  ({edgeFst Γ e, edgeSnd Γ e} : Set V)).encard
              = (⋃ e ∈ (hfin_e.toFinset : Set Γ.edgeSet),
                  ({edgeFst Γ e, edgeSnd Γ e} : Set V)).encard := by simp
            _ ≤ ∑ e ∈ hfin_e.toFinset, ({edgeFst Γ e, edgeSnd Γ e} : Set V).encard :=
                encard_biUnion_finset_le _ _
            _ ≤ ∑ _e ∈ hfin_e.toFinset, (2 : ℕ∞) :=
                Finset.sum_le_sum fun _ _ ↦ (Set.encard_insert_le _ _).trans
                  (by rw [Set.encard_singleton]; norm_num)
            _ = (hfin_e.toFinset.card : ℕ∞) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ({e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges}).encard * 2 := by
                rw [← Set.encard_coe_eq_coe_finsetCard, hfin_e.coe_toFinset]
            _ ≤ (k : ℕ∞) * 2 := mul_le_mul_left (hψ.2 e') 2
            _ = ((2 * k : ℕ) : ℕ∞) := by push_cast; ring
        calc (B_edge y).encard
            = (⋃ e' ∈ (hfin_inc.toFinset : Set (Sym2 W)),
                ⋃ e ∈ {e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges},
                  ({edgeFst Γ e, edgeSnd Γ e} : Set V)).encard := by simp [B_edge]
          _ ≤ ∑ e' ∈ hfin_inc.toFinset,
                (⋃ e ∈ {e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges},
                  ({edgeFst Γ e, edgeSnd Γ e} : Set V)).encard :=
              encard_biUnion_finset_le _ _
          _ ≤ ∑ _e' ∈ hfin_inc.toFinset, ((2 * k : ℕ) : ℕ∞) :=
              Finset.sum_le_sum fun e' he' ↦ hinner e' (hfin_inc.mem_toFinset.mp he')
          _ = (hfin_inc.toFinset.card : ℕ∞) * ((2 * k : ℕ) : ℕ∞) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ({e' : Sym2 W | e' ∈ Y.edgeSet ∧ y ∈ e'}).encard * ((2 * k : ℕ) : ℕ∞) := by
              rw [← Set.encard_coe_eq_coe_finsetCard, hfin_inc.coe_toFinset]
          _ ≤ (Δ_Y : ℕ∞) * ((2 * k : ℕ) : ℕ∞) := mul_le_mul_left hinc_le _
          _ = ((2 * Δ_Y * k : ℕ) : ℕ∞) := by push_cast; ring
      calc (B_vert y ∪ B_edge y).encard
          ≤ (B_vert y).encard + (B_edge y).encard := Set.encard_union_le _ _
        _ ≤ (k : ℕ∞) + ((2 * Δ_Y * k : ℕ) : ℕ∞) := add_le_add h1 h2
        _ = (((2 * Δ_Y + 1) * k : ℕ) : ℕ∞) := by push_cast; ring
    have hC_encard : (C.card : ℕ∞) ≤ (((2 * Δ_Y + 1) * k * C'.card : ℕ) : ℕ∞) := by
      calc (C.card : ℕ∞) = (C : Set V).encard := (Set.encard_coe_eq_coe_finsetCard C).symm
        _ ≤ (⋃ y ∈ (C' : Set W), (B_vert y ∪ B_edge y)).encard := Set.encard_le_encard hC_sub
        _ ≤ ∑ y ∈ C', (B_vert y ∪ B_edge y).encard := encard_biUnion_finset_le _ _
        _ ≤ ∑ _y ∈ C', (((2 * Δ_Y + 1) * k : ℕ) : ℕ∞) := Finset.sum_le_sum fun y _ ↦ hBy_le y
        _ = (C'.card : ℕ∞) * (((2 * Δ_Y + 1) * k : ℕ) : ℕ∞) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((2 * Δ_Y + 1) * k * C'.card : ℕ) : ℕ∞) := by push_cast; ring
    exact Nat.cast_le.mp hC_encard
  have hcut_le : (cutNumber Γ : ℝ) ≤ ((2 * Δ_Y + 1) * k : ℝ) * (C'.card : ℝ) := by
    exact_mod_cast (cutNumber_le_of_isCutSet hC_cut).trans hC_card_le
  rw [hS_card] at hC'_bound
  exact hcut_le.trans (mul_le_mul_of_nonneg_left hC'_bound (by positivity))

/-- The dyadic separation series `s ↦ separationProfile Y (N / 2^s)` has finite support contained
in `Finset.range (Nat.clog 2 (N + 1) + 1)`, so its `tsum` equals the finite sum. -/
theorem tsum_separationProfile_dyadic_eq_sum (Y : SimpleGraph W) (N : ℕ) :
    (∑' s : ℕ, separationProfile Y ((N : ℝ) / (2 : ℝ) ^ s)) =
      ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
        separationProfile Y ((N : ℝ) / (2 : ℝ) ^ s) := by
  refine tsum_eq_sum fun s hs ↦ ?_
  rw [Finset.mem_range, not_lt] at hs
  refine separationProfile_of_lt_one Y ?_
  rw [div_lt_one (by positivity)]
  have hle : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog (by norm_num) (N + 1)
  have hpow : 2 ^ Nat.clog 2 (N + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (show N < 2 ^ s by omega)

/-- Infinite-series (`tsum`) divide-and-conquer separation bound for any coarse `k`-wiring of a
finite graph `Γ` into a bounded-degree graph `Y`. -/
theorem cutNumber_le_tsum_separationProfile_of_wiring [Fintype V]
    {Γ : SimpleGraph V} {Y : SimpleGraph W} {Δ_Y k : ℕ}
    (hY : Y.HasMaxDegreeLE Δ_Y) {ψ : Wiring Γ Y} (hψ : ψ.IsCoarse k) :
    (cutNumber Γ : ℝ) ≤ ((2 * Δ_Y + 1) * k : ℝ) *
      ∑' s : ℕ, separationProfile Y ((ψ.volume : ℝ) / (2 : ℝ) ^ s) := by
  rw [tsum_separationProfile_dyadic_eq_sum]
  exact cutNumber_le_sum_separationProfile_of_wiring hY hψ

/-- Divide-and-conquer separation bound for the coarse `k`-wiring profile
(`\label{prop:sp-wl-sep-lb}`): if `wiringProfile k X Y n < ⊤` with value `W`, then
`separationProfile X n ≤ (2 * Δ_Y + 1) * k * ∑' s, separationProfile Y (W / 2^s)`. -/
theorem separationProfile_le_tsum_of_wiringProfile {X : SimpleGraph V} {Y : SimpleGraph W}
    {Δ_Y k : ℕ} (hY : Y.HasMaxDegreeLE Δ_Y) {n : ℕ} (hfin : wiringProfile k X Y n < ⊤) :
    separationProfile X (n : ℝ) ≤ ((2 * Δ_Y + 1) * k : ℝ) *
      ∑' s : ℕ, separationProfile Y (((wiringProfile k X Y n).toNat : ℝ) / (2 : ℝ) ^ s) := by
  set W : ℕ := (wiringProfile k X Y n).toNat
  have hW_eq : (W : ℕ∞) = wiringProfile k X Y n := ENat.natCast_toNat hfin.ne
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, separationProfile_of_lt_one X (by norm_num),
      tsum_separationProfile_dyadic_eq_sum]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ separationProfile_nonneg Y _)
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨H, hHfin, hHcard, hHcut⟩ := exists_subgraph_cutNumber_eq_separationProfile X h1
  have hHfinite : H.verts.Finite := Set.toFinite H.verts
  have hHcard_n : H.verts.ncard ≤ n := by
    have hcard_le : Fintype.card H.verts ≤ n := by exact_mod_cast hHcard
    simpa [Set.ncard_def, Nat.card_eq_fintype_card] using hcard_le
  have hmin_le : minWiringVolume k H.coe Y ≤ W := by
    rw [hW_eq]
    exact le_iSup₂_of_le H hHfinite (le_iSup_of_le hHcard_n le_rfl)
  have hmin_lt : (⨅ (f : Wiring H.coe Y) (_ : f.IsCoarse k), f.evolume) < ((W + 1 : ℕ) : ℕ∞) :=
    hmin_le.trans_lt (by exact_mod_cast Nat.lt_succ_self W)
  simp only [iInf_lt_iff] at hmin_lt
  obtain ⟨ψ, hψ_c, hψ_lt⟩ := hmin_lt
  have hvol_le : ψ.volume ≤ W := by
    rw [Wiring.evolume_eq_volume ψ] at hψ_lt
    have : ψ.volume < W + 1 := by exact_mod_cast hψ_lt
    omega
  have hcut := cutNumber_le_tsum_separationProfile_of_wiring hY hψ_c
  rw [← hHcut]
  refine hcut.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [tsum_separationProfile_dyadic_eq_sum, tsum_separationProfile_dyadic_eq_sum]
  have hclog_le : Nat.clog 2 (ψ.volume + 1) + 1 ≤ Nat.clog 2 (W + 1) + 1 :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hvol_le 1)) 1
  calc ∑ s ∈ Finset.range (Nat.clog 2 (ψ.volume + 1) + 1),
          separationProfile Y ((ψ.volume : ℝ) / (2 : ℝ) ^ s)
      ≤ ∑ s ∈ Finset.range (Nat.clog 2 (ψ.volume + 1) + 1),
          separationProfile Y ((W : ℝ) / (2 : ℝ) ^ s) :=
        Finset.sum_le_sum fun s _ ↦ separationProfile_mono Y
          (div_le_div_of_nonneg_right (by exact_mod_cast hvol_le) (by positivity))
    _ ≤ ∑ s ∈ Finset.range (Nat.clog 2 (W + 1) + 1),
          separationProfile Y ((W : ℝ) / (2 : ℝ) ^ s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hclog_le) fun _ _ _ ↦
          separationProfile_nonneg Y _

/-- Finite-sum form of `PaperLib.SimpleGraph.separationProfile_le_tsum_of_wiringProfile`. -/
theorem separationProfile_le_sum_of_wiringProfile {X : SimpleGraph V} {Y : SimpleGraph W}
    {Δ_Y k : ℕ} (hY : Y.HasMaxDegreeLE Δ_Y) {n : ℕ} (hfin : wiringProfile k X Y n < ⊤) :
    separationProfile X (n : ℝ) ≤ ((2 * Δ_Y + 1) * k : ℝ) *
      ∑ s ∈ Finset.range (Nat.clog 2 ((wiringProfile k X Y n).toNat + 1) + 1),
        separationProfile Y (((wiringProfile k X Y n).toNat : ℝ) / (2 : ℝ) ^ s) := by
  rw [← tsum_separationProfile_dyadic_eq_sum]
  exact separationProfile_le_tsum_of_wiringProfile hY hfin

private theorem cutNumber_le_sum_separationProfile_witness :
    (cutNumber (⊤ : SimpleGraph (Fin 4)) : ℝ) ≤ (7 : ℝ) *
      ∑ s ∈ Finset.range
          (Nat.clog 2 ((Wiring.id (Γ := (⊤ : SimpleGraph (Fin 4)))).volume + 1) + 1),
        separationProfile (⊤ : SimpleGraph (Fin 4))
          (((Wiring.id (Γ := (⊤ : SimpleGraph (Fin 4)))).volume : ℝ) / (2 : ℝ) ^ s) := by
  have hdeg : (⊤ : SimpleGraph (Fin 4)).HasMaxDegreeLE 3 := by
    rw [hasMaxDegreeLE_iff_degree_le]
    intro v
    fin_cases v <;> decide
  have h := cutNumber_le_sum_separationProfile_of_wiring hdeg
    (Wiring.id_isCoarse_one (Γ := (⊤ : SimpleGraph (Fin 4))))
  norm_num at h
  exact h

end DivideAndConquer

end PaperLib.SimpleGraph
