/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexTransitiveConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Tactic.Linarith

/-!
# Babai's $\sqrt{3n}$ Cycle-Length Lower Bound for Vertex-Transitive Graphs

This module proves Babai's (1979) cycle-length lower bound $\ell \ge \sqrt{3n}$ for finite
connected vertex-transitive simple graphs on $n \ge 3$ vertices:

1. `SimpleGraph.card_mul_le_sq_card_of_forall_smul_inter`: transitive translate-intersection
   inequality $c \cdot |V| \le |S|^2$.
2. `SimpleGraph.two_le_card_inter_of_max_isCycle` and
   `SimpleGraph.three_le_card_inter_of_max_isCycle`: any two maximum-length cycles in a
   $2$-vertex-connected (resp. $3$-vertex-connected) finite graph share at least $2$ (resp. $3$)
   vertices.
3. `SimpleGraph.IsVertexTransitive.exists_isCycle_three_mul_card_le_sq_length`: every finite
   connected vertex-transitive simple graph on $n \ge 3$ vertices contains a simple cycle $C$ with
   $3n \le C.\mathrm{length}^2$.
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 4. Babai's (1979) Longest-Cycle Lower Bound -/

section BabaiLongestCycle

/-- **Transitive Translate-Intersection Lemma**: if a group $H$ acts pretransitively on a finite
type $V$ and a subset $S : \mathrm{Finset}\ V$ satisfies $|(g \bullet S) \cap S| \ge c$ for all
$g \in H$, then $c \cdot |V| \le |S|^2$. -/
theorem card_mul_le_sq_card_of_forall_smul_inter
    {H V : Type*} [Group H] [Finite H] [MulAction H V] [Fintype V] [DecidableEq V]
    [MulAction.IsPretransitive H V] {S : Finset V} {c : ℕ}
    (hinter : ∀ g : H, c ≤ ((S.map ⟨fun x ↦ g • x, MulAction.injective g⟩) ∩ S).card) :
    c * Fintype.card V ≤ S.card ^ 2 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  by_cases hV : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · rw [not_isEmpty_iff] at hV
    -- Orbit-stabilizer: for every `x : V` and `y : V`, the fiber `{g : H | g • x = y}` has constant
    -- cardinality `|H| / |V|` (`|H| = k_stab * |V|`).
    obtain ⟨v₀⟩ := hV
    let k_stab : ℕ := (Finset.univ.filter fun g : H ↦ g • v₀ = v₀).card
    have hfiber_card : ∀ x y : V, (Finset.univ.filter fun g : H ↦ g • x = y).card = k_stab := by
      intro x y
      obtain ⟨gx, rfl⟩ := MulAction.exists_smul_eq H v₀ x
      obtain ⟨gy, rfl⟩ := MulAction.exists_smul_eq H v₀ y
      refine Finset.card_bij (fun g _ ↦ gy⁻¹ * g * gx) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [mul_smul, mul_smul, hg, inv_smul_smul]
      · intro g₁ _ g₂ _ heq
        have h1 := congrArg (fun z ↦ gy * z * gx⁻¹) heq
        simpa [mul_assoc] using h1
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        refine ⟨gy * h * gx⁻¹, ?_, by group⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mul_smul, mul_smul, inv_smul_smul, hh]
    have hH_card : Fintype.card H = Fintype.card V * k_stab := by
      have hpart : (Finset.univ : Finset H).card =
          ∑ y : V, (Finset.univ.filter fun g : H ↦ g • v₀ = y).card := by
        rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦
          Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦
            hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2))]
        congr 1; ext g; simp
      rw [Finset.card_univ] at hpart
      rw [hpart, Finset.sum_congr rfl fun y _ ↦ hfiber_card v₀ y, Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    have hk_pos : 0 < k_stab := by
      rw [Finset.card_pos]
      exact ⟨1, by simp⟩
    -- Double count `∑ g : H, ((g • S) ∩ S).card = |S|^2 * k_stab`.
    have hsum_eq :
        (∑ g : H, ((S.map ⟨fun x ↦ g • x, MulAction.injective g⟩) ∩ S).card) =
          S.card ^ 2 * k_stab := by
      calc
        (∑ g : H, ((S.map ⟨fun x ↦ g • x, MulAction.injective g⟩) ∩ S).card)
            = ∑ g : H, ∑ x ∈ S, if g • x ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
          refine Finset.card_bij (fun y hy ↦ g⁻¹ • y) ?_ ?_ ?_
          · intro y hy
            obtain ⟨⟨x, hxS, rfl⟩, hyS⟩ := by
              simpa only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk] using hy
            simp [inv_smul_smul, hxS, hyS]
          · intro y₁ _ y₂ _ h
            exact MulAction.injective g⁻¹ h
          · intro x hx
            obtain ⟨hxS, hgxS⟩ := Finset.mem_filter.mp hx
            refine ⟨g • x, ?_, inv_smul_smul g x⟩
            simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk]
            exact ⟨⟨x, hxS, rfl⟩, hgxS⟩
        _ = ∑ x ∈ S, ∑ g : H, ∑ y ∈ S, if g • x = y then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
          by_cases hmem : g • x ∈ S
          · rw [Finset.sum_eq_single (g • x) (fun y _ hy ↦ by simp [hy.symm])
              (fun h ↦ False.elim (h hmem))]
            simp [hmem]
          · rw [Finset.sum_eq_zero fun y hy ↦ by
              have hne : g • x ≠ y := fun h ↦ hmem (h ▸ hy)
              simp [hne]]
            simp [hmem]
        _ = ∑ x ∈ S, ∑ y ∈ S, (Finset.univ.filter fun g : H ↦ g • x = y).card := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
        _ = S.card ^ 2 * k_stab := by
          simp only [hfiber_card, Finset.sum_const, smul_eq_mul]
          ring
    have hsum_ge : c * Fintype.card H ≤
        ∑ g : H, ((S.map ⟨fun x ↦ g • x, MulAction.injective g⟩) ∩ S).card := by
      calc
        c * Fintype.card H = ∑ _g : H, c := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ g : H, ((S.map ⟨fun x ↦ g • x, MulAction.injective g⟩) ∩ S).card :=
          Finset.sum_le_sum fun g _ ↦ hinter g
    have hmul : (c * Fintype.card V) * k_stab ≤ (S.card ^ 2) * k_stab := by
      calc
        (c * Fintype.card V) * k_stab = c * Fintype.card H := by rw [hH_card, mul_assoc]
        _ ≤ S.card ^ 2 * k_stab := hsum_eq ▸ hsum_ge
    exact Nat.le_of_mul_le_mul_right hmul hk_pos

/-- Decompose a simple cycle `C : G.Walk u u` at a distinct vertex `v ∈ C.support` (`v ≠ u`)
into two simple paths `p, q : G.Walk u v` whose lengths sum to `C.length` and whose supports lie in
`C.support` and share only `{u, v}`. -/
private lemma split_isCycle_at_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    {C : G.Walk u u} (hC : C.IsCycle) (hv : v ∈ C.support) (huv : u ≠ v) :
    ∃ (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ p.length + q.length = C.length ∧
      1 ≤ p.length ∧ 1 ≤ q.length ∧
      (∀ x ∈ p.support, x ∈ C.support) ∧ (∀ x ∈ q.support, x ∈ C.support) ∧
      (∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = v) ∧
      (∀ x ∈ C.support, x ∈ p.support ∨ x ∈ q.support) := by
  classical
  let p : G.Walk u v := C.takeUntil v hv
  let q_rev : G.Walk v u := C.dropUntil v hv
  let q : G.Walk u v := q_rev.reverse
  have hcat : p.append q_rev = C := C.take_spec hv
  have hplen : 1 ≤ p.length := by
    by_contra h0
    have heq : u = v := Walk.eq_of_length_eq_zero (by omega : p.length = 0)
    exact huv heq
  have hqlen : 1 ≤ q_rev.length := by
    by_contra h0
    have hnil : q_rev.Nil := Walk.length_eq_zero_iff.mp (by omega)
    exact huv.symm hnil.eq
  have hp : p.IsPath := hC.isPath_takeUntil hv
  have hq : q.IsPath := by
    -- Rotate `C` to `v` or use `isPath_append_of_append_append`!
    have hcat' : (Walk.nil.append (p.append q_rev)).IsCycle := by simpa [hcat] using hC
    have hp_not_nil : ¬ p.Nil := fun h ↦ huv (h.eq)
    have hq_rev_path : q_rev.IsPath := by
      simpa using Walk.IsCycle.isPath_append_of_append_append hcat' hp_not_nil
    exact hq_rev_path.reverse
  have hidisj : p.InternallyDisjoint q := hC.takeUntil_internallyDisjoint_dropUntil_reverse hv
  refine ⟨p, q, hp, hq, ?_, hplen, by simpa [q] using hqlen, ?_, ?_, ?_, ?_⟩
  · have hlen := congrArg Walk.length hcat
    rw [Walk.length_append] at hlen
    simpa [q] using hlen
  · intro x hx
    rw [← hcat]
    exact Walk.mem_support_append_iff _ _ |>.mpr (Or.inl hx)
  · intro x hx
    rw [← hcat]
    refine (Walk.mem_support_append_iff _ _).mpr (Or.inr ?_)
    simpa [q] using hx
  · exact Walk.internallyDisjoint_def.mp hidisj
  · intro x hx
    rw [← hcat, Walk.mem_support_append_iff] at hx
    rcases hx with hxp | hxq
    · exact Or.inl hxp
    · exact Or.inr (by simpa [q] using hxq)

/-- Shortest bridge path outside a deleted set `I : Finset V`: if `G - I` is preconnected and
`A, B : Finset V` both contain vertices outside `I` and are disjoint outside `I`, then there is a
simple path `P : G.Walk u₀ v₀` with `u₀ ∈ A \ I`, `v₀ ∈ B \ I`, `1 ≤ P.length`, avoiding `I` and
meeting `A ∪ B` only at `{u₀, v₀}`. -/
private lemma exists_clean_bridge_avoiding {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B I : Finset V}
    (hpre : (G.induce (I : Set V)ᶜ).Preconnected)
    (hA : (A \ I).Nonempty) (hB : (B \ I).Nonempty)
    (hdisj : Disjoint (A \ I) (B \ I)) :
    ∃ (u₀ v₀ : V) (P : G.Walk u₀ v₀),
      u₀ ∈ A \ I ∧ v₀ ∈ B \ I ∧ u₀ ≠ v₀ ∧ P.IsPath ∧ 1 ≤ P.length ∧
      (∀ x ∈ P.support, x ∉ I) ∧
      (∀ x ∈ P.support, x ∈ A → x = u₀) ∧
      (∀ x ∈ P.support, x ∈ B → x = v₀) := by
  -- Choose a minimum-length walk in `G.induce Iᶜ` from `A \ I` to `B \ I`.
  let Pred (n : ℕ) : Prop :=
    ∃ (a b : ↥(I : Set V)ᶜ) (W : (G.induce (I : Set V)ᶜ).Walk a b),
      a.1 ∈ A \ I ∧ b.1 ∈ B \ I ∧ W.length = n
  have hex : ∃ n, Pred n := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have haI : a ∈ (I : Set V)ᶜ := (Finset.mem_sdiff.mp ha).2
    have hbI : b ∈ (I : Set V)ᶜ := (Finset.mem_sdiff.mp hb).2
    obtain ⟨W⟩ := hpre ⟨a, haI⟩ ⟨b, hbI⟩
    exact ⟨W.length, ⟨a, haI⟩, ⟨b, hbI⟩, W, ha, hb, rfl⟩
  classical
  obtain ⟨a, b, W, ha, hb, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ (a' b' : ↥(I : Set V)ᶜ) (W' : (G.induce (I : Set V)ᶜ).Walk a' b'),
      a'.1 ∈ A \ I → b'.1 ∈ B \ I → W.length ≤ W'.length := by
    intro a' b' W' ha' hb'
    rw [hlen]
    exact Nat.find_min' hex ⟨a', b', W', ha', hb', rfl⟩
  have hab_ne : a.1 ≠ b.1 := fun h ↦
    Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hW_path : W.IsPath := by
    by_contra hnot
    have hbp : W.bypass = W :=
      W.length_le_bypass_length_iff.mp (hmin a b W.bypass ha hb)
    exact hnot (hbp ▸ W.bypass_isPath)
  let fInd : G.induce (I : Set V)ᶜ →g G := ⟨Subtype.val, fun h ↦ h⟩
  let P : G.Walk a.1 b.1 := W.map fInd
  have hP_path : P.IsPath := hW_path.map Subtype.val_injective
  have hPlen : 1 ≤ P.length := by
    by_contra h0
    exact hab_ne (Walk.eq_of_length_eq_zero (by omega : P.length = 0))
  refine ⟨a.1, b.1, P, ha, hb, hab_ne, hP_path, hPlen, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (W.map fInd).support := hx
    rw [Walk.support_map, List.mem_map] at hx'
    obtain ⟨z, _, rfl⟩ := hx'
    exact z.2
  · intro x hxP hxA
    have hxP' : x ∈ (W.map fInd).support := hxP
    rw [Walk.support_map, List.mem_map] at hxP'
    obtain ⟨z, hzW, rfl⟩ := hxP'
    by_contra hne
    have hza : z ≠ a := fun h ↦ hne (congrArg Subtype.val h)
    let W₂ := W.dropUntil z hzW
    have hcat := W.take_spec hzW
    have hlen1 : 1 ≤ (W.takeUntil z hzW).length := by
      by_contra h0
      exact hza (Walk.eq_of_length_eq_zero (by omega : (W.takeUntil z hzW).length = 0)).symm
    have hlenW : (W.takeUntil z hzW).length + W₂.length = W.length := by
      have hlen' := congrArg Walk.length hcat
      rwa [Walk.length_append] at hlen'
    have hzAI : z.1 ∈ A \ I := Finset.mem_sdiff.mpr ⟨hxA, z.2⟩
    have hle := hmin z b W₂ hzAI hb
    omega
  · intro x hxP hxB
    have hxP' : x ∈ (W.map fInd).support := hxP
    rw [Walk.support_map, List.mem_map] at hxP'
    obtain ⟨z, hzW, rfl⟩ := hxP'
    by_contra hne
    have hzb : z ≠ b := fun h ↦ hne (congrArg Subtype.val h)
    let W₁ := W.takeUntil z hzW
    have hcat := W.take_spec hzW
    have hlen2 : 1 ≤ (W.dropUntil z hzW).length := by
      by_contra h0
      have hnil : (W.dropUntil z hzW).Nil := Walk.length_eq_zero_iff.mp (by omega)
      exact hzb hnil.eq
    have hlenW : W₁.length + (W.dropUntil z hzW).length = W.length := by
      have hlen' := congrArg Walk.length hcat
      rwa [Walk.length_append] at hlen'
    have hzBI : z.1 ∈ B \ I := Finset.mem_sdiff.mpr ⟨hxB, z.2⟩
    have hle := hmin a z W₁ ha hzBI
    omega

/-- In a finite $2$-vertex-connected simple graph $G$, any two cycles of maximum length share at
least $2$ vertices. -/
theorem two_le_card_inter_of_max_isCycle {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {u₁ u₂ : V} {C₁ : G.Walk u₁ u₁} {C₂ : G.Walk u₂ u₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hmax₁ : ∀ (w : V) (C : G.Walk w w), C.IsCycle → C.length ≤ C₁.length)
    (hmax₂ : C₂.length = C₁.length) :
    2 ≤ (C₁.support.toFinset ∩ C₂.support.toFinset).card := by
  let _ : Fintype V := Fintype.ofFinite V
  set S₁ := C₁.support.toFinset
  set S₂ := C₂.support.toFinset
  set L := C₁.length
  have hL3 : 3 ≤ L := hC₁.three_le_length
  have hsupp_card : ∀ {w : V} {C : G.Walk w w}, C.IsCycle → C.support.toFinset.card = C.length := by
    intro w C hC
    have htail_eq : C.support.toFinset = C.support.tail.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      rw [← Walk.cons_tail_support C, List.mem_cons]
      refine ⟨fun h ↦ h.elim (fun hxw ↦ hxw ▸ C.end_mem_tail_support hC.not_nil) id, Or.inr⟩
    rw [htail_eq, List.toFinset_card_of_nodup hC.support_nodup, List.length_tail,
      Walk.length_support, Nat.add_sub_cancel]
  have hS₁_card : S₁.card = L := hsupp_card hC₁
  have hS₂_card : S₂.card = L := (hsupp_card hC₂).trans hmax₂
  set I := S₁ ∩ S₂
  by_contra hlt2
  rcases (by omega : I.card = 0 ∨ I.card = 1) with hI0 | hI1
  · -- Case `I = ∅`: use Menger set-to-set (`forall_exists_walk_iff_exists_paths`) to get `2`
    -- completely vertex-disjoint `S₁–S₂` paths `P 0` and `P 1`!
    have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hI0)
    obtain ⟨a, b, P, ha, hb, hP, hint, hPdisj⟩ :=
      (forall_exists_walk_iff_exists_paths (G := G) S₁ S₂ 2).1 fun X hX ↦ by
        obtain ⟨x, hx, hxX⟩ := exists_mem_notMem_of_card_lt_card
          (by omega : X.card < S₁.card)
        obtain ⟨y, hy, hyX⟩ := exists_mem_notMem_of_card_lt_card
          (by omega : X.card < S₂.card)
        obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1 (hG.isVertexReachable x y)
          (s := ↑X) (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX)
          (by simpa using hxX) (by simpa using hyX)
        exact ⟨x, hx, y, hy, p, fun w hw ↦ by simpa using hp w hw⟩
    have hdisj01 := hPdisj (by decide : (0 : Fin 2) ≠ 1)
    have ha01 : a 0 ≠ a 1 := by
      intro h
      have h0 : a 1 ∈ (P 0).support := h ▸ (P 0).start_mem_support
      exact hdisj01 h0 (P 1).start_mem_support
    have hb01 : b 0 ≠ b 1 := by
      intro h
      have h0 : b 1 ∈ (P 0).support := h ▸ (P 0).end_mem_support
      exact hdisj01 h0 (P 1).end_mem_support
    have hPlen : ∀ i : Fin 2, 1 ≤ (P i).length := fun i ↦ by
      by_contra h0
      have heq : a i = b i := Walk.eq_of_length_eq_zero (by omega : (P i).length = 0)
      exact Finset.disjoint_left.mp hdisjS (ha i) (heq ▸ hb i)
    -- Rotate `C₁` to `a 0`, split at `a 1`, pick longer arc `A₁` (`2 * A₁.length ≥ L`)
    have ha0_supp : a 0 ∈ C₁.support := List.mem_toFinset.mp (ha 0)
    let C₁' := C₁.rotate (a 0) ha0_supp
    have hC₁' : C₁'.IsCycle := hC₁.rotate ha0_supp
    have ha1_supp : a 1 ∈ C₁'.support :=
      (C₁.mem_support_rotate_iff (a 0) ha0_supp).mpr (List.mem_toFinset.mp (ha 1))
    obtain ⟨p₁, q₁, hp₁, hq₁, hsum₁, _, _, hp₁S, hq₁S, _, _⟩ :=
      split_isCycle_at_ne hC₁' ha1_supp ha01
    let A₁ : G.Walk (a 0) (a 1) := if p₁.length ≤ q₁.length then q₁ else p₁
    have hA₁_path : A₁.IsPath := by dsimp [A₁]; split_ifs <;> assumption
    have hA₁_len : L ≤ 2 * A₁.length := by
      have hC₁'len : C₁'.length = L := by simp [C₁', L]
      dsimp [A₁]; split_ifs <;> omega
    have hA₁_S₁ : ∀ x ∈ A₁.support, x ∈ S₁ := by
      intro x hx
      have hx' : x ∈ C₁'.support := by
        dsimp [A₁] at hx
        split_ifs at hx with h
        · exact hq₁S x hx
        · exact hp₁S x hx
      exact List.mem_toFinset.mpr ((C₁.mem_support_rotate_iff (a 0) ha0_supp).mp hx')
    -- Rotate `C₂` to `b 0`, split at `b 1`, pick longer arc `A₂` (`2 * A₂.length ≥ L`)
    have hb0_supp : b 0 ∈ C₂.support := List.mem_toFinset.mp (hb 0)
    let C₂' := C₂.rotate (b 0) hb0_supp
    have hC₂' : C₂'.IsCycle := hC₂.rotate hb0_supp
    have hb1_supp : b 1 ∈ C₂'.support :=
      (C₂.mem_support_rotate_iff (b 0) hb0_supp).mpr (List.mem_toFinset.mp (hb 1))
    obtain ⟨p₂, q₂, hp₂, hq₂, hsum₂, _, _, hp₂S, hq₂S, _, _⟩ :=
      split_isCycle_at_ne hC₂' hb1_supp hb01
    let A₂ : G.Walk (b 0) (b 1) := if p₂.length ≤ q₂.length then q₂ else p₂
    have hA₂_path : A₂.IsPath := by dsimp [A₂]; split_ifs <;> assumption
    have hA₂_len : L ≤ 2 * A₂.length := by
      have hC₂'len : C₂'.length = L := by simp [C₂', hmax₂, L]
      dsimp [A₂]; split_ifs <;> omega
    have hA₂_S₂ : ∀ x ∈ A₂.support, x ∈ S₂ := by
      intro x hx
      have hx' : x ∈ C₂'.support := by
        dsimp [A₂] at hx
        split_ifs at hx with h
        · exact hq₂S x hx
        · exact hp₂S x hx
      exact List.mem_toFinset.mpr ((C₂.mem_support_rotate_iff (b 0) hb0_supp).mp hx')
    -- Concatenate `R = A₂.append (P 1).reverse : G.Walk (b 0) (a 1)`
    let R : G.Walk (b 0) (a 1) := A₂.append (P 1).reverse
    have hR_path : R.IsPath := by
      refine (Walk.isPath_append _ _).2 ⟨hA₂_path, (hP 1).reverse.tail, fun v hvA₂ hvP1 ↦ ?_⟩
      have hvS₂ : v ∈ S₂ := hA₂_S₂ v hvA₂
      have hvP1_supp : v ∈ (P 1).support := by
        simpa using List.mem_of_mem_tail hvP1
      have hvb1 : v ≠ b 1 := fun h ↦
        (hP 1).reverse.start_notMem_tail_support (h ▸ hvP1)
      by_cases hva1 : v = a 1
      · exact Finset.disjoint_left.mp hdisjS (hva1 ▸ ha 1) hvS₂
      · exact (hint 1 v hvP1_supp hva1 hvb1).2 hvS₂
    -- Close cycle with `Walk.IsPath.isCycle_append_append_reverse` on `A₁`, `P 0`, `R`!
    have hbig : (((P 0).append R).append A₁.reverse).IsCycle := by
      refine Walk.IsPath.isCycle_append_append_reverse hA₁_path (hP 0) hR_path
        (fun h ↦ Finset.disjoint_left.mp hdisjS (ha 1) (h ▸ hb 0)) ?_ ?_ ?_
      · intro v hvA₁ hvP0
        by_contra hne0
        have hvS₁ : v ∈ S₁ := hA₁_S₁ v hvA₁
        by_cases hvb0 : v = b 0
        · exact Finset.disjoint_left.mp hdisjS hvS₁ (hvb0 ▸ hb 0)
        · exact (hint 0 v hvP0 hne0 hvb0).1 hvS₁
      · intro v hvA₁ hvR
        rw [Walk.mem_support_append_iff] at hvR
        rcases hvR with hvA₂ | hvP1
        · exact False.elim (Finset.disjoint_left.mp hdisjS (hA₁_S₁ v hvA₁) (hA₂_S₂ v hvA₂))
        · have hvP1' : v ∈ (P 1).support := by simpa using hvP1
          by_contra hnea1
          by_cases hvb1 : v = b 1
          · exact Finset.disjoint_left.mp hdisjS (hA₁_S₁ v hvA₁) (hvb1 ▸ hb 1)
          · exact (hint 1 v hvP1' hnea1 hvb1).1 (hA₁_S₁ v hvA₁)
      · intro v hvP0 hvR
        rw [Walk.mem_support_append_iff] at hvR
        rcases hvR with hvA₂ | hvP1
        · by_contra hneb0
          by_cases hva0 : v = a 0
          · exact Finset.disjoint_left.mp hdisjS (hva0 ▸ ha 0) (hA₂_S₂ v hvA₂)
          · exact (hint 0 v hvP0 hva0 hneb0).2 (hA₂_S₂ v hvA₂)
        · exact False.elim (hdisj01 hvP0 (by simpa using hvP1))
    have hbig_le := hmax₁ (a 0) _ hbig
    simp only [R, Walk.length_append, Walk.length_reverse] at hbig_le
    have := hPlen 0
    have := hPlen 1
    omega
  · -- Case `I.card = 1`: `I = {w}`, delete `{w}` (`G - {w}` is preconnected!) and take a clean
    -- bridge `P₀` from `u₀ ∈ S₁ \ {w}` to `v₀ ∈ S₂ \ {w}`!
    obtain ⟨w, hwI⟩ := Finset.card_eq_one.mp hI1
    have hpre : (G.induce (I : Set V)ᶜ).Preconnected := by
      refine (isVertexConnected_iff.mp hG).2 ?_
      rw [Set.encard_coe_eq_coe_finsetCard, hI1]
      decide
    have hS₁_ne : (S₁ \ I).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset (show I ⊆ S₁ from Finset.inter_subset_left)]; omega)
    have hS₂_ne : (S₂ \ I).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset (show I ⊆ S₂ from Finset.inter_subset_right)]; omega)
    have hdisj_diff : Disjoint (S₁ \ I) (S₂ \ I) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hx₁).1, (Finset.mem_sdiff.mp hx₂).1⟩)
    obtain ⟨u₀, v₀, P₀, hu₀, hv₀, huv₀, hP₀_path, hP₀_len, hP₀_noI, hP₀_S₁, hP₀_S₂⟩ :=
      exists_clean_bridge_avoiding hpre hS₁_ne hS₂_ne hdisj_diff
    have hw_in_I : w ∈ I := hwI ▸ Finset.mem_singleton_self w
    have hwS₁ : w ∈ C₁.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw_in_I).1
    have hwS₂ : w ∈ C₂.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw_in_I).2
    have hwu₀ : w ≠ u₀ := fun h ↦ (Finset.mem_sdiff.mp hu₀).2 (h ▸ hw_in_I)
    have hwv₀ : w ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp hv₀).2 (h ▸ hw_in_I)
    -- Split `C₁.rotate w` at `u₀`, pick longer arc `A₁ : G.Walk w u₀`
    let C₁' := C₁.rotate w hwS₁
    have hC₁' : C₁'.IsCycle := hC₁.rotate hwS₁
    have hu₀_supp : u₀ ∈ C₁'.support :=
      (C₁.mem_support_rotate_iff w hwS₁).mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu₀).1)
    obtain ⟨p₁, q₁, hp₁, hq₁, hsum₁, _, _, hp₁S, hq₁S, _, _⟩ :=
      split_isCycle_at_ne hC₁' hu₀_supp hwu₀
    let A₁ : G.Walk w u₀ := if p₁.length ≤ q₁.length then q₁ else p₁
    have hA₁_path : A₁.IsPath := by dsimp [A₁]; split_ifs <;> assumption
    have hA₁_len : L ≤ 2 * A₁.length := by
      have : C₁'.length = L := by simp [C₁', L]
      dsimp [A₁]; split_ifs <;> omega
    have hA₁_S₁ : ∀ x ∈ A₁.support, x ∈ S₁ := by
      intro x hx
      have hx' : x ∈ C₁'.support := by
        dsimp [A₁] at hx; split_ifs at hx <;> [exact hq₁S x hx; exact hp₁S x hx]
      exact List.mem_toFinset.mpr ((C₁.mem_support_rotate_iff w hwS₁).mp hx')
    -- Split `C₂.rotate w` at `v₀`, pick longer arc `A₂ : G.Walk w v₀`
    let C₂' := C₂.rotate w hwS₂
    have hC₂' : C₂'.IsCycle := hC₂.rotate hwS₂
    have hv₀_supp : v₀ ∈ C₂'.support :=
      (C₂.mem_support_rotate_iff w hwS₂).mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hv₀).1)
    obtain ⟨p₂, q₂, hp₂, hq₂, hsum₂, _, _, hp₂S, hq₂S, _, _⟩ :=
      split_isCycle_at_ne hC₂' hv₀_supp hwv₀
    let A₂ : G.Walk w v₀ := if p₂.length ≤ q₂.length then q₂ else p₂
    have hA₂_path : A₂.IsPath := by dsimp [A₂]; split_ifs <;> assumption
    have hA₂_len : L ≤ 2 * A₂.length := by
      have : C₂'.length = L := by simp [C₂', hmax₂, L]
      dsimp [A₂]; split_ifs <;> omega
    have hA₂_S₂ : ∀ x ∈ A₂.support, x ∈ S₂ := by
      intro x hx
      have hx' : x ∈ C₂'.support := by
        dsimp [A₂] at hx; split_ifs at hx <;> [exact hq₂S x hx; exact hp₂S x hx]
      exact List.mem_toFinset.mpr ((C₂.mem_support_rotate_iff w hwS₂).mp hx')
    have hbig : ((A₂.append P₀.reverse).append A₁.reverse).IsCycle := by
      refine Walk.IsPath.isCycle_append_append_reverse hA₁_path hA₂_path hP₀_path.reverse huv₀
        ?_ ?_ ?_
      · intro x hx₁ hx₂
        have hxI : x ∈ I := Finset.mem_inter.mpr ⟨hA₁_S₁ x hx₁, hA₂_S₂ x hx₂⟩
        rwa [hwI, Finset.mem_singleton] at hxI
      · intro x hx₁ hxP
        exact hP₀_S₁ x (by simpa using hxP) (hA₁_S₁ x hx₁)
      · intro x hx₂ hxP
        exact hP₀_S₂ x (by simpa using hxP) (hA₂_S₂ x hx₂)
    have hbig_le := hmax₁ w _ hbig
    simp only [Walk.length_append, Walk.length_reverse] at hbig_le
    omega

/-- In a finite $3$-vertex-connected simple graph $G$, any two cycles of maximum length share at
least $3$ vertices. -/
theorem three_le_card_inter_of_max_isCycle {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 3)
    {u₁ u₂ : V} {C₁ : G.Walk u₁ u₁} {C₂ : G.Walk u₂ u₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hmax₁ : ∀ (w : V) (C : G.Walk w w), C.IsCycle → C.length ≤ C₁.length)
    (hmax₂ : C₂.length = C₁.length) :
    3 ≤ (C₁.support.toFinset ∩ C₂.support.toFinset).card := by
  let _ : Fintype V := Fintype.ofFinite V
  have h2le : 2 ≤ (C₁.support.toFinset ∩ C₂.support.toFinset).card :=
    two_le_card_inter_of_max_isCycle (hG.anti (by decide : (2 : ℕ∞) ≤ 3)) hC₁ hC₂ hmax₁ hmax₂
  set S₁ := C₁.support.toFinset
  set S₂ := C₂.support.toFinset
  set I := S₁ ∩ S₂
  set L := C₁.length
  have hL3 : 3 ≤ L := hC₁.three_le_length
  have hsupp_card : ∀ {w : V} {C : G.Walk w w}, C.IsCycle → C.support.toFinset.card = C.length := by
    intro w C hC
    have htail_eq : C.support.toFinset = C.support.tail.toFinset := by
      ext x; simp only [List.mem_toFinset]
      rw [← Walk.cons_tail_support C, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun hxw ↦ hxw ▸ C.end_mem_tail_support hC.not_nil) id, Or.inr⟩
    rw [htail_eq, List.toFinset_card_of_nodup hC.support_nodup, List.length_tail,
      Walk.length_support, Nat.add_sub_cancel]
  have hS₁_card : S₁.card = L := hsupp_card hC₁
  have hS₂_card : S₂.card = L := (hsupp_card hC₂).trans hmax₂
  by_contra hlt3
  have hI2 : I.card = 2 := by omega
  obtain ⟨w₁, w₂, hw₁₂, hwI⟩ := Finset.card_eq_two.mp hI2
  have hpre : (G.induce (I : Set V)ᶜ).Preconnected := by
    refine (isVertexConnected_iff.mp hG).2 ?_
    rw [Set.encard_coe_eq_coe_finsetCard, hI2]
    decide
  have hS₁_ne : (S₁ \ I).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_sdiff_of_subset (show I ⊆ S₁ from Finset.inter_subset_left)]; omega)
  have hS₂_ne : (S₂ \ I).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_sdiff_of_subset (show I ⊆ S₂ from Finset.inter_subset_right)]; omega)
  have hdisj_diff : Disjoint (S₁ \ I) (S₂ \ I) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hx₁).1, (Finset.mem_sdiff.mp hx₂).1⟩)
  obtain ⟨u₀, v₀, P₀, hu₀, hv₀, huv₀, hP₀_path, hP₀_len, hP₀_noI, hP₀_S₁, hP₀_S₂⟩ :=
    exists_clean_bridge_avoiding hpre hS₁_ne hS₂_ne hdisj_diff
  have hw₁_I : w₁ ∈ I := hwI ▸ Finset.mem_insert_self w₁ {w₂}
  have hw₂_I : w₂ ∈ I := hwI ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
  have hw₁S₁ : w₁ ∈ C₁.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw₁_I).1
  have hw₂S₁ : w₂ ∈ C₁.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw₂_I).1
  have hw₁S₂ : w₁ ∈ C₂.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw₁_I).2
  have hw₂S₂ : w₂ ∈ C₂.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw₂_I).2
  have hw₁u₀ : w₁ ≠ u₀ := fun h ↦ (Finset.mem_sdiff.mp hu₀).2 (h ▸ hw₁_I)
  have hw₂u₀ : w₂ ≠ u₀ := fun h ↦ (Finset.mem_sdiff.mp hu₀).2 (h ▸ hw₂_I)
  have hw₁v₀ : w₁ ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp hv₀).2 (h ▸ hw₁_I)
  have hw₂v₀ : w₂ ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp hv₀).2 (h ▸ hw₂_I)
  -- Split `C₁.rotate w₁` at `u₀` into `p₁, q₁ : G.Walk w₁ u₀`; exactly one avoids `w₂`!
  let C₁' := C₁.rotate w₁ hw₁S₁
  have hC₁' : C₁'.IsCycle := hC₁.rotate hw₁S₁
  have hu₀_supp : u₀ ∈ C₁'.support :=
    (C₁.mem_support_rotate_iff w₁ hw₁S₁).mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu₀).1)
  obtain ⟨p₁, q₁, hp₁, hq₁, hsum₁, _, _, hp₁S, hq₁S, hpq₁_disj, _⟩ :=
    split_isCycle_at_ne hC₁' hu₀_supp hw₁u₀
  have hC₁'len : C₁'.length = L := by simp [C₁', L]
  -- Pick `β₁` avoiding `w₂` and `Q₁` as the complementary `w₁ → u₀` path.
  let β₁ : G.Walk w₁ u₀ := if w₂ ∈ p₁.support then q₁ else p₁
  let Q₁ : G.Walk w₁ u₀ := if w₂ ∈ p₁.support then p₁ else q₁
  have hβ₁_path : β₁.IsPath := by dsimp [β₁]; split_ifs <;> assumption
  have hQ₁_path : Q₁.IsPath := by dsimp [Q₁]; split_ifs <;> assumption
  have hβQ_sum : β₁.length + Q₁.length = L := by dsimp [β₁, Q₁]; split_ifs <;> omega
  have hw₂_not_β₁ : w₂ ∉ β₁.support := by
    dsimp [β₁]
    split_ifs with hw₂p
    · intro hw₂q
      rcases hpq₁_disj w₂ hw₂p hw₂q with rfl | rfl
      · exact hw₁₂ rfl
      · exact hw₂u₀ rfl
    · exact hw₂p
  have hβ₁_S₁ : ∀ x ∈ β₁.support, x ∈ S₁ := by
    intro x hx
    have hx' : x ∈ C₁'.support := by
      dsimp [β₁] at hx; split_ifs at hx <;> [exact hq₁S x hx; exact hp₁S x hx]
    exact List.mem_toFinset.mpr ((C₁.mem_support_rotate_iff w₁ hw₁S₁).mp hx')
  have hQ₁_S₁ : ∀ x ∈ Q₁.support, x ∈ S₁ := by
    intro x hx
    have hx' : x ∈ C₁'.support := by
      dsimp [Q₁] at hx; split_ifs at hx <;> [exact hp₁S x hx; exact hq₁S x hx]
    exact List.mem_toFinset.mpr ((C₁.mem_support_rotate_iff w₁ hw₁S₁).mp hx')
  -- Symmetrically split `C₂.rotate w₁` at `v₀` into `δ₁` (avoiding `w₂`) and `R₁`!
  let C₂' := C₂.rotate w₁ hw₁S₂
  have hC₂' : C₂'.IsCycle := hC₂.rotate hw₁S₂
  have hv₀_supp : v₀ ∈ C₂'.support :=
    (C₂.mem_support_rotate_iff w₁ hw₁S₂).mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hv₀).1)
  obtain ⟨p₂, q₂, hp₂, hq₂, hsum₂, _, _, hp₂S, hq₂S, hpq₂_disj, _⟩ :=
    split_isCycle_at_ne hC₂' hv₀_supp hw₁v₀
  have hC₂'len : C₂'.length = L := by simp [C₂', hmax₂, L]
  let δ₁ : G.Walk w₁ v₀ := if w₂ ∈ p₂.support then q₂ else p₂
  let R₁ : G.Walk w₁ v₀ := if w₂ ∈ p₂.support then p₂ else q₂
  have hδ₁_path : δ₁.IsPath := by dsimp [δ₁]; split_ifs <;> assumption
  have hR₁_path : R₁.IsPath := by dsimp [R₁]; split_ifs <;> assumption
  have hδR_sum : δ₁.length + R₁.length = L := by dsimp [δ₁, R₁]; split_ifs <;> omega
  have hw₂_not_δ₁ : w₂ ∉ δ₁.support := by
    dsimp [δ₁]
    split_ifs with hw₂p
    · intro hw₂q
      rcases hpq₂_disj w₂ hw₂p hw₂q with rfl | rfl
      · exact hw₁₂ rfl
      · exact hw₂v₀ rfl
    · exact hw₂p
  have hδ₁_S₂ : ∀ x ∈ δ₁.support, x ∈ S₂ := by
    intro x hx
    have hx' : x ∈ C₂'.support := by
      dsimp [δ₁] at hx; split_ifs at hx <;> [exact hq₂S x hx; exact hp₂S x hx]
    exact List.mem_toFinset.mpr ((C₂.mem_support_rotate_iff w₁ hw₁S₂).mp hx')
  have hR₁_S₂ : ∀ x ∈ R₁.support, x ∈ S₂ := by
    intro x hx
    have hx' : x ∈ C₂'.support := by
      dsimp [R₁] at hx; split_ifs at hx <;> [exact hp₂S x hx; exact hq₂S x hx]
    exact List.mem_toFinset.mpr ((C₂.mem_support_rotate_iff w₁ hw₁S₂).mp hx')
  -- Cycle A1: `Q₁` (`w₁ → u₀`) + `δ₁` (`w₁ → v₀`, avoids `w₂`) + `P₀⁻¹` (`v₀ → u₀`)
  have hCycA : ((δ₁.append P₀.reverse).append Q₁.reverse).IsCycle := by
    refine Walk.IsPath.isCycle_append_append_reverse hQ₁_path hδ₁_path hP₀_path.reverse huv₀
      ?_ ?_ ?_
    · intro x hxQ hxδ
      have hxI : x ∈ I := Finset.mem_inter.mpr ⟨hQ₁_S₁ x hxQ, hδ₁_S₂ x hxδ⟩
      rw [hwI, Finset.mem_insert, Finset.mem_singleton] at hxI
      exact hxI.resolve_right fun hxw₂ ↦ hw₂_not_δ₁ (hxw₂ ▸ hxδ)
    · intro x hxQ hxP
      exact hP₀_S₁ x (by simpa using hxP) (hQ₁_S₁ x hxQ)
    · intro x hxδ hxP
      exact hP₀_S₂ x (by simpa using hxP) (hδ₁_S₂ x hxδ)
  -- Cycle B1: `β₁` (`w₁ → u₀`, avoids `w₂`) + `R₁` (`w₁ → v₀`) + `P₀⁻¹` (`v₀ → u₀`)
  have hCycB : ((R₁.append P₀.reverse).append β₁.reverse).IsCycle := by
    refine Walk.IsPath.isCycle_append_append_reverse hβ₁_path hR₁_path hP₀_path.reverse huv₀
      ?_ ?_ ?_
    · intro x hxβ hxR
      have hxI : x ∈ I := Finset.mem_inter.mpr ⟨hβ₁_S₁ x hxβ, hR₁_S₂ x hxR⟩
      rw [hwI, Finset.mem_insert, Finset.mem_singleton] at hxI
      exact hxI.resolve_right fun hxw₂ ↦ hw₂_not_β₁ (hxw₂ ▸ hxβ)
    · intro x hxβ hxP
      exact hP₀_S₁ x (by simpa using hxP) (hβ₁_S₁ x hxβ)
    · intro x hxR hxP
      exact hP₀_S₂ x (by simpa using hxP) (hR₁_S₂ x hxR)
  have hleA := hmax₁ w₁ _ hCycA
  have hleB := hmax₁ w₁ _ hCycB
  simp only [Walk.length_append, Walk.length_reverse] at hleA hleB
  omega

/-- Every finite connected $2$-regular graph on $n \ge 3$ vertices has a Hamiltonian cycle (a simple
cycle of length $n$). -/
private lemma exists_hamiltonian_isCycle_of_two_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 2) (_hn : 3 ≤ Fintype.card V) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ C.length = Fintype.card V := by
  classical
  -- Every finite graph of minimum degree `≥ 2` is not acyclic (`|E| = |V| > |V| - 1`), hence
  -- contains a cycle `C`; in a connected `2`-regular graph, any cycle's vertices have all `2`
  -- neighbors inside `C`, so `C` spans `V`!
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have htree : G.IsTree := ⟨hconn, hacyc⟩
    have hedg := htree.card_edgeFinset
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum2 : ∑ v : V, G.degree v = 2 * Fintype.card V := by
      rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm]
    omega
  rw [SimpleGraph.IsAcyclic] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨u, C, hC⟩ := hnot_acyc
  refine ⟨u, C, hC, ?_⟩
  -- Every vertex `x ∈ C.support` has `2` distinct neighbors in `C.support`; since `G.degree x = 2`,
  -- `G.neighborSet x ⊆ C.support`! By `G.Connected`, `C.support` covers `V`!
  let S : Set V := {x | x ∈ C.support}
  have hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    set C' := C.rotate x hx
    have hrot : C'.IsCycle := hC.rotate hx
    cases hC'eq : C' with
    | nil =>
      rw [hC'eq] at hrot
      exact False.elim (hrot.not_nil Walk.Nil.nil)
    | @cons _ a _ hadj₁ rest =>
      have ha_ne : a ≠ x := (G.ne_of_adj hadj₁).symm
      -- Also last step of `C'` gives a second neighbor `b` of `x`!
      cases hrev : C'.reverse with
      | nil =>
        have h0len : C'.length = 0 := by simpa using congrArg Walk.length hrev
        have h0nil : C'.Nil := Walk.length_eq_zero_iff.mp h0len
        exact False.elim (hrot.not_nil h0nil)
      | @cons _ b _ hadj₂ _ =>
        -- `a` is the first edge `s(x, a)` and `b` is the last edge `s(b, x) = s(x, b)`!
        have hab_ne : a ≠ b := by
          intro hab_eq
          subst hab_eq
          have hlen3 : 3 ≤ C'.length := hrot.three_le_length
          have hedg_rev : C'.reverse.edges = C'.edges.reverse := Walk.edges_reverse C'
          rw [hrev] at hedg_rev
          have h1 : C'.edges = s(x, a) :: rest.edges := by simp [hC'eq]
          have hnd : C'.edges.Nodup := hrot.edges_nodup
          rw [h1, List.nodup_cons] at hnd
          have hlast_mem : s(x, a) ∈ rest.edges := by
            have h2 : (C'.edges.reverse).head? = some s(x, a) := by
              rw [← hedg_rev]
              simp
            rw [h1, List.reverse_cons] at h2
            have hne_rest : rest.edges ≠ [] := by
              intro hemp
              have : C'.edges.length = 1 := by simp [h1, hemp]
              rw [Walk.length_edges] at this
              omega
            rw [List.head?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hne_rest)] at h2
            exact List.mem_reverse.mp (List.mem_of_head? h2)
          exact hnd.1 hlast_mem
        have haS : a ∈ S :=
          (C.mem_support_rotate_iff x hx).mp (by change a ∈ C'.support; rw [hC'eq]; simp)
        have hbS : b ∈ S := by
          have hb_rev : b ∈ C'.reverse.support := by rw [hrev]; simp
          have hb_C' : b ∈ C'.support := by simpa using hb_rev
          exact (C.mem_support_rotate_iff x hx).mp hb_C'
        have hpair_sub : ({a, b} : Finset V) ⊆ G.neighborFinset x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hadj₁
          · exact hadj₂
        have hpair_eq : ({a, b} : Finset V) = G.neighborFinset x :=
          Finset.eq_of_subset_of_card_le hpair_sub
            (by rw [G.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hab_ne])
        have hy_mem : y ∈ ({a, b} : Finset V) := by
          rw [hpair_eq, mem_neighborFinset]
          exact hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | rfl <;> assumption
  have hS_univ : ∀ v : V, v ∈ S := by
    intro v
    obtain ⟨p⟩ := hconn u v
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy rest ih => exact fun hx ↦ ih (hclosed x hx y hxy)
    exact hwalk p C.start_mem_support
  have htail_eq : C.support.tail.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    have hv : v ∈ C.support := hS_univ v
    rw [← Walk.cons_tail_support C, List.mem_cons] at hv
    exact hv.elim (fun hvu ↦ hvu ▸ C.end_mem_tail_support hC.not_nil) id
  have hcard := congrArg Finset.card htail_eq
  rw [List.toFinset_card_of_nodup hC.support_nodup, List.length_tail, Walk.length_support,
    Nat.add_sub_cancel, Finset.card_univ] at hcard
  exact hcard

/-- **Babai's (1979) Cycle-Length Lower Bound**: every finite connected vertex-transitive simple
graph $G$ on $n \ge 3$ vertices contains a simple cycle $C$ satisfying $3 n \le C.\mathrm{length}^2$
(i.e. $C.\mathrm{length} \ge \sqrt{3n}$). -/
theorem IsVertexTransitive.exists_isCycle_three_mul_card_le_sq_length
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) (hn : 3 ≤ Fintype.card V) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ 3 * Fintype.card V ≤ C.length ^ 2 := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  set k := G.degree v₀
  have hreg : G.IsRegularOfDegree k := fun v ↦ hvt.degree_eq v v₀
  -- Since `G` is connected and `|V| ≥ 3`, `k ≥ 2`.
  have hk2 : 2 ≤ k := by
    by_contra hlt
    rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
    · have : Fintype.card V ≤ 1 := by
        refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ ?_⟩
        obtain ⟨p⟩ := hconn x y
        cases p with
        | nil => rfl
        | @cons _ w _ hadj _ =>
          have hmem : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hadj
          have hcard0 : (G.neighborFinset x).card = 0 :=
            (G.card_neighborFinset_eq_degree x).trans ((hreg x).trans hk0)
          exact False.elim (Finset.notMem_empty w (Finset.card_eq_zero.mp hcard0 ▸ hmem))
      omega
    · have hsum := G.sum_degrees_eq_twice_card_edges
      rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        hk1, mul_one] at hsum
      have htree_le : Fintype.card V - 1 ≤ G.edgeFinset.card := by
        obtain ⟨w₀, hw₀⟩ := G.degree_pos_iff_exists_adj v₀ |>.mp (by omega)
        have hnv : G.neighborFinset v₀ = {w₀} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G v₀ w₀).mpr hw₀))
            (by rw [G.card_neighborFinset_eq_degree, hreg v₀, hk1, Finset.card_singleton])).symm
        have hnw : G.neighborFinset w₀ = {v₀} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G w₀ v₀).mpr hw₀.symm))
            (by rw [G.card_neighborFinset_eq_degree, hreg w₀, hk1, Finset.card_singleton])).symm
        have hsub : (Finset.univ : Finset V) ⊆ {v₀, w₀} := by
          intro z _
          obtain ⟨p⟩ := hconn v₀ z
          have hstay : ∀ {a b : V}, G.Walk a b → a ∈ ({v₀, w₀} : Finset V) →
              b ∈ ({v₀, w₀} : Finset V) := by
            intro a b q
            induction q with
            | nil => exact id
            | @cons x y c hxy rest ih =>
              intro hx
              apply ih
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl
              · right; exact Finset.mem_singleton.mp (hnv ▸ (mem_neighborFinset G x y).mpr hxy)
              · left; exact Finset.mem_singleton.mp (hnw ▸ (mem_neighborFinset G x y).mpr hxy)
          exact hstay p (by simp)
        have hle2 : Fintype.card V ≤ 2 :=
          (Finset.card_le_card hsub).trans (Finset.card_le_two)
        omega
      omega
  by_cases hk_eq2 : k = 2
  · obtain ⟨u, C, hC, hlen⟩ := exists_hamiltonian_isCycle_of_two_regular hconn (hk_eq2 ▸ hreg) hn
    refine ⟨u, C, hC, ?_⟩
    rw [hlen]
    nlinarith
  · have hk3 : 3 ≤ k := by omega
    have h3conn : G.IsVertexConnected 3 :=
      hvt.isVertexConnected_three_of_three_le_degree hconn hreg hk3
    -- `G` contains at least one cycle (since `3`-connected on `≥ 4` vertices), and simple cycle
    -- lengths are bounded above by `Fintype.card V`!
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₁, hv₁_ne⟩ : ∃ v₁ : V, v₁ ≠ v₀ := exists_ne v₀
    obtain ⟨C₀, hC₀, _⟩ :=
      (h3conn.anti (by decide : (2 : ℕ∞) ≤ 3)).exists_isCycle_mem_support hv₁_ne.symm
    let cycLens : Set ℕ := {ℓ : ℕ | ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ C.length = ℓ}
    have hbdd : BddAbove cycLens := by
      refine ⟨Fintype.card V, ?_⟩
      rintro ℓ ⟨u, C, hC, rfl⟩
      have hnd := hC.support_nodup
      have hle := List.Nodup.length_le_card hnd
      rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel] at hle
      exact hle
    have hne_lens : cycLens.Nonempty := ⟨C₀.length, v₀, C₀, hC₀, rfl⟩
    obtain ⟨u_max, C_max, hC_max, hlen_max⟩ := Nat.sSup_mem hne_lens hbdd
    have hmax : ∀ (w : V) (C : G.Walk w w), C.IsCycle → C.length ≤ C_max.length := by
      intro w C hC
      rw [hlen_max]
      exact le_csSup hbdd ⟨w, C, hC, rfl⟩
    have _ : Finite (G ≃g G) :=
      Finite.of_injective (fun φ : G ≃g G ↦ (φ : V → V)) DFunLike.coe_injective
    have _ : MulAction.IsPretransitive (G ≃g G) V := ⟨fun x y ↦ hvt x y⟩
    have hsupp_card : C_max.support.toFinset.card = C_max.length := by
      have htail_eq : C_max.support.toFinset = C_max.support.tail.toFinset := by
        ext x; simp only [List.mem_toFinset]
        rw [← Walk.cons_tail_support C_max, List.mem_cons]
        exact ⟨fun h ↦
          h.elim (fun hxu ↦ hxu ▸ C_max.end_mem_tail_support hC_max.not_nil) id, Or.inr⟩
      rw [htail_eq, List.toFinset_card_of_nodup hC_max.support_nodup, List.length_tail,
        Walk.length_support, Nat.add_sub_cancel]
    refine ⟨u_max, C_max, hC_max, ?_⟩
    rw [← hsupp_card]
    refine card_mul_le_sq_card_of_forall_smul_inter (H := G ≃g G) fun φ ↦ ?_
    let C_φ : G.Walk (φ u_max) (φ u_max) := C_max.map φ.toHom
    have hC_φ : C_φ.IsCycle := hC_max.map φ.injective
    have hlen_φ : C_φ.length = C_max.length := Walk.length_map _ _
    have hmap_eq :
        C_max.support.toFinset.map ⟨fun x ↦ φ • x, MulAction.injective φ⟩ =
          C_φ.support.toFinset := by
      ext y
      simp only [Finset.mem_map, List.mem_toFinset, Function.Embedding.coeFn_mk, C_φ,
        Walk.support_map, List.mem_map]
      rfl
    rw [hmap_eq]
    exact three_le_card_inter_of_max_isCycle h3conn hC_φ hC_max
      (fun w C hC ↦ (hmax w C hC).trans_eq hlen_φ.symm) hlen_φ.symm

end BabaiLongestCycle

/-! ### 5. Boundary Sharpness on $K_2$ and Tight Witness on $K_3$ -/

section LongCycleWitnesses

/-- Acyclic boundary at $n = 2$: $K_2$ is connected and vertex-transitive on $2$ vertices yet
contains no cycles, showing $n \ge 3$ is sharp in Babai's bound. -/
theorem completeGraph_fin_two_acyclic_boundary :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).IsVertexTransitive ∧
      (⊤ : SimpleGraph (Fin 2)).IsAcyclic := by
  refine ⟨SimpleGraph.connected_top, fun u v ↦
    ⟨SimpleGraph.Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩, ?_⟩
  intro u C hC
  have h3 := hC.three_le_length
  have hle := List.Nodup.length_le_card hC.support_nodup
  rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel, Fintype.card_fin] at hle
  omega

/-- Tight equality at $n = 3$: $K_3$ on $\mathrm{Fin}\,3$ attains $3 \cdot 3 = 3^2$. -/
theorem completeGraph_fin_three_babai_tight :
    ∃ (u : Fin 3) (C : (⊤ : SimpleGraph (Fin 3)).Walk u u),
      C.IsCycle ∧ 3 * Fintype.card (Fin 3) = C.length ^ 2 := by
  have hvt : (⊤ : SimpleGraph (Fin 3)).IsVertexTransitive := fun u v ↦
    ⟨SimpleGraph.Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩
  obtain ⟨u, C, hC, hge⟩ :=
    hvt.exists_isCycle_three_mul_card_le_sq_length SimpleGraph.connected_top (by decide)
  have hle : C.length ≤ 3 := by
    have hnd := List.Nodup.length_le_card hC.support_nodup
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel, Fintype.card_fin] at hnd
    exact hnd
  have h3 : 3 ≤ C.length := hC.three_le_length
  have heq : C.length = 3 := by omega
  exact ⟨u, C, hC, by rw [Fintype.card_fin, heq]; decide⟩

end LongCycleWitnesses

end SimpleGraph
