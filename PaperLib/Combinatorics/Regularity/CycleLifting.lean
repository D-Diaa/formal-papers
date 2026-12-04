module

public import PaperLib.Combinatorics.GraphFactor.TwoMatching
public import PaperLib.Combinatorics.Regularity.ComponentLifting
public import PaperLib.Combinatorics.Regularity.PathLifting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Lifting from Monochromatic Two-Matchings via Regularity

This module establishes the two-colour cycle-lifting theorems for balanced `(ε, d)`-regular
reduced partitions (`PaperLib.SimpleGraph.exists_pairwiseDisjoint_cycles_of_twoMatching`,
`PaperLib.SimpleGraph.exists_cycleLifting_twoColor_le`, and
`PaperLib.SimpleGraph.exists_cycleLifting_twoColor`), together with a concrete finite witness on
`Fin 6`.

Given a union `H = unionComponents R₁ R₂ c₁ c₂` of `m₁` connected components of `R₁` and `m₂`
connected components of `R₂` carrying a `2`-matching `w` covering at least `(1 - η) * r` vertices,
`PaperLib.Combinatorics.Regularity.tagSlots` and
`PaperLib.Combinatorics.Regularity.splitClusters` assign disjoint half-cluster slots and
reservoirs across components, and iterating `PaperLib.SimpleGraph.connectComponentStep` lifts every
component to a generalized cycle so that all `m₁ + m₂` cycles are pairwise vertex-disjoint and
together cover at least `(1 - β) * |V|` vertices of `G₁ ∪ G₂`.

## Main declarations

* `PaperLib.SimpleGraph.exists_pairwiseDisjoint_cycles_of_twoMatching`: explicit-bound cycle
  lifting from a two-colour balanced regular `Rᵢ`-partition and `2`-matching.
* `PaperLib.SimpleGraph.exists_cycleLifting_twoColor_le`: uniform-in-`r ≤ r₁`
  hierarchy-quantified cycle-lifting lemma (`1/n ≪ 1/r₁ ≪ ε ≪ d ≪ η ≪ β`).
* `PaperLib.SimpleGraph.exists_cycleLifting_twoColor`: hierarchy-quantified cycle-lifting lemma
  (`1/n ≪ 1/r ≪ ε ≪ d ≪ η ≪ β`).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

open PaperLib.Combinatorics.Regularity

/-! ### Section 1: Two-Colour Cycle-Lifting Theorems -/

section CycleLifting

private lemma sum_filter_length_eq {α β : Type*} [Fintype β] [DecidableEq β]
    (L : List α) (f : α → β) :
    ∑ b : β, (L.filter fun a ↦ f a = b).length = L.length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have hsum : (∑ b : β, ((a :: rest).filter fun x ↦ f x = b).length) =
        ∑ b : β, ((rest.filter fun x ↦ f x = b).length + if f a = b then 1 else 0) :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [List.filter_cons]
        split_ifs with h1 h2 <;> simp_all
    rw [hsum, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, List.length_cons]
    simp

private lemma flatMap_filter_spec {α β : Type*} [DecidableEq α]
    (L : List (α × (β × β))) (hnd : (L.flatMap fun e ↦ [e.2.1, e.2.2]).Nodup) :
    (∀ t : α, (((L.filter fun e ↦ e.1 = t).map Prod.snd).flatMap fun q ↦ [q.1, q.2]).Nodup) ∧
    (∀ t₁ t₂ : α, t₁ ≠ t₂ →
      List.Disjoint
        (((L.filter fun e ↦ e.1 = t₁).map Prod.snd).flatMap fun q ↦ [q.1, q.2])
        (((L.filter fun e ↦ e.1 = t₂).map Prod.snd).flatMap fun q ↦ [q.1, q.2])) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨tag, a, b⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons] at hnd
    have ha_ne : a ≠ b := fun h ↦ hnd.1 (Or.inl h)
    have ha_tl : a ∉ tl.flatMap fun e ↦ [e.2.1, e.2.2] := fun h ↦ hnd.1 (Or.inr h)
    have hb_tl : b ∉ tl.flatMap fun e ↦ [e.2.1, e.2.2] := hnd.2.1
    obtain ⟨ih_nd, ih_disj⟩ := ih hnd.2.2
    have hmem_sub : ∀ t x,
        x ∈ (((tl.filter fun e ↦ e.1 = t).map Prod.snd).flatMap fun q ↦ [q.1, q.2]) →
        x ∈ tl.flatMap fun e ↦ [e.2.1, e.2.2] := by
      intro t x hx
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx ⊢
      obtain ⟨q, ⟨e, ⟨he, _⟩, rfl⟩, hxq⟩ := hx
      exact ⟨e, he, hxq⟩
    refine ⟨fun t ↦ ?_, fun t₁ t₂ hne x hx1 hx2 ↦ ?_⟩
    · simp only [List.filter_cons, decide_eq_true_eq]
      split_ifs with htag
      · simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons]
        exact ⟨not_or.mpr ⟨ha_ne, fun h ↦ ha_tl (hmem_sub t a h)⟩,
          fun h ↦ hb_tl (hmem_sub t b h), ih_nd t⟩
      · exact ih_nd t
    · simp only [List.filter_cons, decide_eq_true_eq] at hx1 hx2
      by_cases h1 : tag = t₁ <;> by_cases h2 : tag = t₂
      · exact hne (h1.symm.trans h2)
      · subst h1
        simp only [↓reduceIte, h2, List.map_cons, List.flatMap_cons, List.cons_append,
          List.nil_append, List.mem_cons] at hx1 hx2
        rcases hx1 with rfl | rfl | hx1'
        · exact ha_tl (hmem_sub t₂ x hx2)
        · exact hb_tl (hmem_sub t₂ x hx2)
        · exact ih_disj tag t₂ hne hx1' hx2
      · subst h2
        simp only [h1, ↓reduceIte, List.map_cons, List.flatMap_cons, List.cons_append,
          List.nil_append, List.mem_cons] at hx1 hx2
        rcases hx2 with rfl | rfl | hx2'
        · exact ha_tl (hmem_sub t₁ x hx1)
        · exact hb_tl (hmem_sub t₁ x hx1)
        · exact ih_disj t₁ tag hne hx1 hx2'
      · simp only [h1, h2, ↓reduceIte] at hx1 hx2
        exact ih_disj t₁ t₂ hne hx1 hx2

/-- **Explicit-bound two-colour cycle-lifting theorem.** Given balanced `(ε, d)`-regular reduced
partitions of `(ε, d + ε)`-approximations `G'₁ ≤ G₁`, `G'₂ ≤ G₂` (`ε ≤ 1/50`, `5 * ε ≤ d`,
`16 * r ^ 2 ≤ ε * |V|`) and a `2`-matching `w` of size at least `(1 - η) * r` in the union `H` of
`m₁` components of `R₁` and `m₂` components of `R₂`, there exist pairwise vertex-disjoint
generalized cycles `C₁ : Fin m₁ → Finset V` in `G₁` and `C₂ : Fin m₂ → Finset V` in `G₂` together
covering at least `(1 - β) * |V|` vertices whenever `η + 35 * ε ≤ β`. -/
theorem exists_pairwiseDisjoint_cycles_of_twoMatching {V : Type*} [Fintype V] [DecidableEq V]
    {r m₁ m₂ : ℕ} {G₁ G₂ G'₁ G'₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G'₁.Adj] [DecidableRel G'₂.Adj]
    {Vfam : Fin r → Finset V} {R₁ R₂ : SimpleGraph (Fin r)}
    [DecidableRel R₁.Adj] [DecidableRel R₂.Adj]
    {c₁ : Fin m₁ → R₁.ConnectedComponent} {c₂ : Fin m₂ → R₂.ConnectedComponent}
    {ε d η β : ℝ} (hr : 1 ≤ r) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 50) (hεd : 5 * ε ≤ d)
    (hη_nn : 0 ≤ η) (hβ : η + 35 * ε ≤ β) (hn : 16 * (r : ℝ) ^ 2 ≤ ε * (Fintype.card V : ℝ))
    (happ₁ : G₁.IsApproxSubgraph G'₁ (Finset.univ.biUnion Vfam) ε (d + ε))
    (happ₂ : G₂.IsApproxSubgraph G'₂ (Finset.univ.biUnion Vfam) ε (d + ε))
    (hbal₁ : G'₁.IsBalancedRegularReduced Vfam R₁ ε d)
    (hbal₂ : G'₂.IsBalancedRegularReduced Vfam R₂ ε d)
    {w : Sym2 (Fin r) → ℕ} (hw : (unionComponents R₁ R₂ c₁ c₂).spanningCoe.IsTwoMatching w)
    (hw_size : (1 - η) * (r : ℝ) ≤
      ((unionComponents R₁ R₂ c₁ c₂).spanningCoe.twoMatchingSize w : ℝ)) :
    ∃ (C₁ : Fin m₁ → Finset V) (C₂ : Fin m₂ → Finset V),
      (∀ i, G₁.IsGeneralizedCycle (C₁ i)) ∧
      (∀ j, G₂.IsGeneralizedCycle (C₂ j)) ∧
      Pairwise (fun i₁ i₂ ↦ Disjoint (C₁ i₁) (C₁ i₂)) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (C₂ j₁) (C₂ j₂)) ∧
      (∀ i j, Disjoint (C₁ i) (C₂ j)) ∧
      (1 - β) * (Fintype.card V : ℝ) ≤
        (((∑ i : Fin m₁, #(C₁ i)) + ∑ j : Fin m₂, #(C₂ j) : ℕ) : ℝ) := by
  classical
  let m : ℕ := #(Vfam ⟨0, hr⟩)
  have hm_eq : ∀ i : Fin r, #(Vfam i) = m := fun i ↦ hbal₁.2.1 i ⟨0, hr⟩
  have hm_bounds := card_part_bounds (Vfam := Vfam) rfl happ₁ hbal₁ ⟨0, hr⟩
  change (1 - ε) * (Fintype.card V : ℝ) / (r : ℝ) ≤ (m : ℝ) ∧
    (m : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ) at hm_bounds
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h8r : 8 * (r : ℝ) ≤ ε * (m : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (16 * (r : ℝ) ^ 2) ≤ (1 - ε) * (ε * (Fintype.card V : ℝ)) := by
      have hnonneg : 0 ≤ ε * (Fintype.card V : ℝ) := by positivity
      nlinarith
    have h2 : 8 * (r : ℝ) ^ 2 ≤ (r : ℝ) * (ε * (m : ℝ)) := by
      have h3 : (1 - ε) * (Fintype.card V : ℝ) ≤ (r : ℝ) * (m : ℝ) := by
        linarith [(div_le_iff₀ hr_pos).mp hm_bounds.1]
      nlinarith
    exact le_of_mul_le_mul_left (by nlinarith : (r : ℝ) * (8 * (r : ℝ)) ≤ (r : ℝ) * (ε * (m : ℝ)))
      hr_pos
  have hm_ge400 : 400 ≤ m := by
    have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hm_real : (400 : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hm_real
  let resSize : ℕ := Nat.ceil (6 * ε * (m : ℝ)) + r
  let m' : ℕ := (m - resSize) / 2
  let k : ℕ := Nat.ceil (3 * ε * (m' : ℝ))
  have hceil_res : (Nat.ceil (6 * ε * (m : ℝ)) : ℝ) < 6 * ε * (m : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hres_le_real : (resSize : ℝ) ≤ (6 + 1 / 4) * ε * (m : ℝ) := by
    have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : (resSize : ℝ) = (Nat.ceil (6 * ε * (m : ℝ)) : ℝ) + (r : ℝ) := by push_cast [resSize]; rfl
    linarith
  have hres_le_m8 : (resSize : ℝ) ≤ (1 / 8 : ℝ) * (m : ℝ) := by
    have : (6 + 1 / 4) * ε ≤ 1 / 8 := by linarith
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hres_le_m : resSize ≤ m := by
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have : (resSize : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hsplit : 2 * m' + resSize ≤ m := by dsimp [m']; omega
  have hm'_ge_third : (1 / 3 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by
    have h2m' : m - resSize ≤ 2 * m' + 1 := by dsimp [m']; omega
    have h2m'R : (m : ℝ) - (resSize : ℝ) ≤ 2 * (m' : ℝ) + 1 := by exact_mod_cast h2m'
    have hmR : (400 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge400
    linarith
  have hres_le_m' : resSize ≤ m' := by
    have : (resSize : ℝ) ≤ (m' : ℝ) := by linarith
    exact_mod_cast this
  have hm'_pos : 0 < m' := by
    have hmR : (400 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge400
    have : (0 : ℝ) < (m' : ℝ) := by linarith
    exact_mod_cast this
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk_low : 3 * ε * (m' : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hceil_k : (k : ℝ) < 3 * ε * (m' : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4k : 4 * k ≤ m' := by
    have hmR : (400 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge400
    have : 4 * (k : ℝ) ≤ (m' : ℝ) := by nlinarith
    exact_mod_cast this
  have hres_cap : 6 * ε * (m' : ℝ) + (r : ℝ) ≤ (resSize : ℝ) := by
    have hm'm : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m' ≤ m)
    have hle : 6 * ε * (m' : ℝ) ≤ 6 * ε * (m : ℝ) := by nlinarith
    have hceil : 6 * ε * (m : ℝ) ≤ (Nat.ceil (6 * ε * (m : ℝ)) : ℝ) := Nat.le_ceil _
    have : (resSize : ℝ) = (Nat.ceil (6 * ε * (m : ℝ)) : ℝ) + (r : ℝ) := by push_cast [resSize]; rfl
    linarith
  have hdε : 3 * ε < d - ε := by linarith
  have hm'_tail_bound : (1 - 20 * ε) * (m : ℝ) ≤ (2 * (m' - 4 * k) : ℕ) := by
    have h2m' : m - resSize ≤ 2 * m' + 1 := by dsimp [m']; omega
    have h2m'R : (m : ℝ) - (resSize : ℝ) ≤ 2 * (m' : ℝ) + 1 := by exact_mod_cast h2m'
    have h2m'_le : 2 * (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * m' ≤ m)
    have h8k : 8 * (k : ℝ) < 12 * ε * (m : ℝ) + 8 := by nlinarith
    have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr10 : (r : ℝ) + 10 ≤ 11 * (r : ℝ) := by linarith
    have h11r : 11 * (r : ℝ) ≤ 2 * ε * (m : ℝ) := by linarith
    have hcast : ((2 * (m' - 4 * k) : ℕ) : ℝ) = 2 * ((m' : ℝ) - 4 * (k : ℝ)) := by
      have : 4 * k ≤ m' := h4k
      push_cast [this]; ring
    rw [hcast]
    linarith
  obtain ⟨Res, M, Sub, hRes_sub, hM_sub, hSub_spec, hM_disj, hMR_disj, _⟩ :=
    splitClusters Vfam hbal₁.1.1 m resSize m' hm_eq hsplit hres_le_m'
  have hmax_eps : max (2 * ε) (ε / (1 / 3)) = 3 * ε := by
    have hdiv : ε / (1 / 3 : ℝ) = 3 * ε := by ring
    rw [hdiv, max_eq_right (by linarith)]
  have hslice₁ : ∀ {x y : Fin r} {A B : Finset V},
      R₁.Adj x y → A ⊆ Vfam x → B ⊆ Vfam y → #A = m' → #B = m' →
      G'₁.IsRegularPair' (3 * ε) (d - ε) A B := fun {x y A B} hadj hA hB hcA hcB ↦ by
    have hreg := (hbal₁.2.2 x y hadj).subset_of_card_le hA hB (by norm_num : (0 : ℝ) < 1 / 3)
      (by rw [hm_eq x, hcA]; exact hm'_ge_third) (by rw [hm_eq y, hcB]; exact hm'_ge_third)
      (by linarith)
    rwa [hmax_eps] at hreg
  have hslice₂ : ∀ {x y : Fin r} {A B : Finset V},
      R₂.Adj x y → A ⊆ Vfam x → B ⊆ Vfam y → #A = m' → #B = m' →
      G'₂.IsRegularPair' (3 * ε) (d - ε) A B := fun {x y A B} hadj hA hB hcA hcB ↦ by
    have hreg := (hbal₂.2.2 x y hadj).subset_of_card_le hA hB (by norm_num : (0 : ℝ) < 1 / 3)
      (by rw [hm_eq x, hcA]; exact hm'_ge_third) (by rw [hm_eq y, hcB]; exact hm'_ge_third)
      (by linarith)
    rwa [hmax_eps] at hreg
  obtain ⟨L₀, hL₀_len, hL₀_adj, hL₀_cnt⟩ := hw.exists_edgeCopyList
  have hL₀_le_r : L₀.length ≤ r := by
    rw [hL₀_len]
    simpa using hw.twoMatchingSize_le_card
  let pickTag : ∀ p ∈ L₀,
      {t : Fin m₁ ⊕ Fin m₂ //
        match t with
        | Sum.inl i => p.1 ∈ (c₁ i).supp ∧ p.2 ∈ (c₁ i).supp ∧ R₁.Adj p.1 p.2
        | Sum.inr j => p.1 ∈ (c₂ j).supp ∧ p.2 ∈ (c₂ j).supp ∧ R₂.Adj p.1 p.2} := by
    intro p hp
    have hadj : (unionComponents R₁ R₂ c₁ c₂).Adj p.1 p.2 := hL₀_adj p hp
    rw [unionComponents_adj_iff] at hadj
    by_cases h1 : ∃ i : Fin m₁, p.1 ∈ (c₁ i).supp ∧ R₁.Adj p.1 p.2
    · let i := h1.choose
      have hi := h1.choose_spec
      exact ⟨Sum.inl i, hi.1, (c₁ i).mem_supp_of_adj_mem_supp hi.1 hi.2, hi.2⟩
    · have h2 : ∃ j : Fin m₂, p.1 ∈ (c₂ j).supp ∧ R₂.Adj p.1 p.2 :=
        hadj.resolve_left h1
      let j := h2.choose
      have hj := h2.choose_spec
      exact ⟨Sum.inr j, hj.1, (c₂ j).mem_supp_of_adj_mem_supp hj.1 hj.2, hj.2⟩
  let L_tag : List ((Fin m₁ ⊕ Fin m₂) × (Fin r × Fin r)) :=
    L₀.attach.map fun ⟨p, hp⟩ ↦ ((pickTag p hp).1, p)
  have hL_tag_len : L_tag.length = L₀.length := by simp [L_tag]
  have hL_tag_ne : ∀ q ∈ L_tag, q.2.1 ≠ q.2.2 := by
    intro q hq
    simp only [L_tag, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rcases ht : (pickTag p hp).1 with i | j
    · have hspec := (pickTag p hp).2
      rw [ht] at hspec
      exact R₁.ne_of_adj hspec.2.2
    · have hspec := (pickTag p hp).2
      rw [ht] at hspec
      exact R₂.ne_of_adj hspec.2.2
  have hL_tag_cnt : ∀ v : Fin r,
      (fun _ ↦ 0) v + L_tag.countP (fun p ↦ decide (p.2.1 = v ∨ p.2.2 = v)) ≤ 2 := by
    intro v
    rw [zero_add]
    have hmap_snd : L_tag.map Prod.snd = L₀ := by
      change (L₀.attach.map fun x : {p // p ∈ L₀} ↦
        ((pickTag x.1 x.2).1, x.1)).map Prod.snd = L₀
      rw [List.map_map]
      exact (List.attach_map_val (l := L₀) (f := id)).trans (List.map_id L₀)
    have hmap_cnt : L_tag.countP (fun q ↦ decide (q.2.1 = v ∨ q.2.2 = v)) =
        (L_tag.map Prod.snd).countP (fun p ↦ decide (p.1 = v ∨ p.2 = v)) := by
      conv_rhs => rw [List.countP_map]
      rfl
    rw [hmap_cnt, hmap_snd]
    exact hL₀_cnt v
  obtain ⟨hslot_len, hslot_nd, hslot_j⟩ := tagSlots_spec L_tag (fun _ ↦ 0) hL_tag_ne hL_tag_cnt
  let L_slot := tagSlots (fun _ ↦ 0) L_tag
  let tEdges : Fin m₁ ⊕ Fin m₂ → List ((Fin r × Fin 2) × (Fin r × Fin 2)) :=
    fun t ↦ (L_slot.filter fun q ↦ q.1 = t).map Prod.snd
  obtain ⟨ht_nd, ht_disj⟩ := flatMap_filter_spec L_slot hslot_nd
  have ht_comp : ∀ t q, q ∈ tEdges t → match t with
      | Sum.inl i => q.1.1 ∈ (c₁ i).supp ∧ q.2.1 ∈ (c₁ i).supp ∧ R₁.Adj q.1.1 q.2.1
      | Sum.inr j => q.1.1 ∈ (c₂ j).supp ∧ q.2.1 ∈ (c₂ j).supp ∧ R₂.Adj q.1.1 q.2.1 := by
    intro t q hq
    simp only [tEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨e, ⟨he_mem, rfl⟩, rfl⟩ := hq
    obtain ⟨idx, hidx_lt, he_eq⟩ := List.mem_iff_getElem.mp he_mem
    obtain ⟨h1, h2, h3⟩ := hslot_j ⟨idx, hidx_lt⟩
    have hidx_tag : idx < L_tag.length := by
      have : L_slot.length = L_tag.length := hslot_len
      omega
    have hidx_L₀ : idx < L₀.length := hL_tag_len ▸ hidx_tag
    have htag_eval : L_tag[idx]'hidx_tag =
        ((pickTag L₀[idx] (List.getElem_mem hidx_L₀)).1, L₀[idx]) := by
      change (L₀.attach.map fun x : {p // p ∈ L₀} ↦
        ((pickTag x.1 x.2).1, x.1))[idx]'hidx_tag = _
      rw [List.getElem_map, List.getElem_attach]
    have h1' : e.1 = (pickTag L₀[idx] (List.getElem_mem hidx_L₀)).1 := by
      have h1a : (L_slot[idx]'hidx_lt).1 = (L_tag[idx]'hidx_tag).1 := h1
      rwa [he_eq, htag_eval] at h1a
    have h2' : e.2.1.1 = (L₀[idx]'hidx_L₀).1 := by
      have h2a : (L_slot[idx]'hidx_lt).2.1.1 = (L_tag[idx]'hidx_tag).2.1 := h2
      rwa [he_eq, htag_eval] at h2a
    have h3' : e.2.2.1 = (L₀[idx]'hidx_L₀).2 := by
      have h3a : (L_slot[idx]'hidx_lt).2.2.1 = (L_tag[idx]'hidx_tag).2.2 := h3
      rwa [he_eq, htag_eval] at h3a
    have hspec := (pickTag L₀[idx] (List.getElem_mem hidx_L₀)).2
    rcases hpk : (pickTag L₀[idx] (List.getElem_mem hidx_L₀)).1 with i | j
    · rw [hpk] at h1' hspec
      rw [h1']
      dsimp only
      rw [h2', h3']
      exact hspec
    · rw [hpk] at h1' hspec
      rw [h1']
      dsimp only
      rw [h2', h3']
      exact hspec
  let eComp : Fin (m₁ + m₂) ≃ Fin m₁ ⊕ Fin m₂ := finSumFinEquiv.symm
  let prefLen : ℕ → ℕ := fun n_st ↦
    ∑ x : Fin (m₁ + m₂), if x.1 < n_st then (tEdges (eComp x)).length else 0
  have hprefLen_tot : prefLen (m₁ + m₂) = L₀.length := by
    have hif : prefLen (m₁ + m₂) = ∑ x : Fin (m₁ + m₂), (tEdges (eComp x)).length :=
      Finset.sum_congr rfl fun x _ ↦ by simp [x.isLt]
    rw [hif, Fintype.sum_equiv eComp _ (fun t ↦ (tEdges t).length) (fun _ ↦ rfl)]
    have hmap_len : ∀ t, (tEdges t).length = (L_slot.filter fun q ↦ q.1 = t).length :=
      fun t ↦ by simp [tEdges]
    simp_rw [hmap_len]
    rw [sum_filter_length_eq L_slot Prod.fst, hslot_len, hL_tag_len]
  have hprefLen_le : ∀ n_st ≤ m₁ + m₂, prefLen n_st ≤ r := fun n_st _ ↦ by
    have hle : prefLen n_st ≤ prefLen (m₁ + m₂) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs <;> omega
    exact hle.trans (hprefLen_tot ▸ hL₀_le_r)
  have liftLoop : ∀ k_st ≤ m₁ + m₂,
      ∃ (used : Finset V) (C : ∀ x : Fin (m₁ + m₂), x.1 < k_st → Finset V),
        (∀ v ∈ used, ∃ y : Fin r, v ∈ Res y) ∧
        (∀ y : Fin r, #(used ∩ Res y) ≤ prefLen k_st) ∧
        (∀ x hx, match eComp x with
          | Sum.inl _ => G₁.IsGeneralizedCycle (C x hx)
          | Sum.inr _ => G₂.IsGeneralizedCycle (C x hx)) ∧
        (∀ x hx v, v ∈ C x hx →
          (∃ q ∈ (tEdges (eComp x)).flatMap (fun p ↦ [p.1, p.2]), v ∈ M q) ∨ v ∈ used) ∧
        (∀ x₁ hx₁ x₂ hx₂, x₁ ≠ x₂ → Disjoint (C x₁ hx₁) (C x₂ hx₂)) ∧
        (∀ x hx, (tEdges (eComp x)).length * (2 * (m' - 4 * k)) ≤ #(C x hx)) := by
    intro k_st
    induction k_st with
    | zero =>
      intro _
      refine ⟨∅, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ by simp at h,
        fun _ ↦ by simp, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ k_st ih =>
      intro hks
      obtain ⟨used_k, C_k, hu_res, hu_cnt, hGC_k, hC_sub_k, hC_disj_k, hC_card_k⟩ :=
        ih (Nat.le_of_succ_le hks)
      let xk : Fin (m₁ + m₂) := ⟨k_st, by omega⟩
      have hpref_add : prefLen k_st + (tEdges (eComp xk)).length = prefLen (k_st + 1) := by
        have hdiff : prefLen (k_st + 1) = ∑ x : Fin (m₁ + m₂),
            ((if x.1 < k_st then (tEdges (eComp x)).length else 0) +
              if x = xk then (tEdges (eComp xk)).length else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x.1 < k_st
          · have hne : x ≠ xk := fun h ↦ by subst h; exact Nat.lt_irrefl _ hx
            simp [hx, hne, Nat.lt_succ_of_lt hx]
          · by_cases hxe : x = xk
            · subst hxe; simp [xk]
            · have hnlt : ¬ x.1 < k_st + 1 := fun h ↦
                hxe (Fin.ext (by dsimp [xk]; omega))
              simp [hx, hxe, hnlt]
        rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [prefLen]
      have hn₀ : prefLen k_st + (tEdges (eComp xk)).length ≤ r :=
        hpref_add ▸ hprefLen_le (k_st + 1) hks
      have hstep : ∃ (C_new used_next : Finset V),
          (match eComp xk with
            | Sum.inl _ => G₁.IsGeneralizedCycle C_new
            | Sum.inr _ => G₂.IsGeneralizedCycle C_new) ∧
          used_k ⊆ used_next ∧
          (∀ v ∈ used_next \ used_k, ∃ y, v ∈ Res y) ∧
          (∀ y, #(used_next ∩ Res y) ≤ prefLen k_st + (tEdges (eComp xk)).length) ∧
          (∀ v ∈ C_new, (∃ q ∈ (tEdges (eComp xk)).flatMap (fun p ↦ [p.1, p.2]), v ∈ M q) ∨
            v ∈ used_next \ used_k) ∧
          (tEdges (eComp xk)).length * (2 * (m' - 4 * k)) ≤ #C_new := by
        rcases htx : eComp xk with i | j
        · obtain ⟨C_new, used_next, hgc', hsub', hres', hcnt', hmem', hcard'⟩ :=
            connectComponentStep G'₁ R₁ (c₁ i) Vfam Res M Sub hbal₁.1.1 hRes_sub hM_sub
              hSub_spec hM_disj hMR_disj
              (fun p q hadj ↦ hslice₁ hadj (hM_sub p).1 (hM_sub q).1 (hM_sub p).2 (hM_sub q).2)
              (fun p y hadj ↦ hslice₁ hadj (hM_sub p).1 (hSub_spec y).2.1
                (hM_sub p).2 (hSub_spec y).2.2)
              (fun x q hadj ↦ hslice₁ hadj (hSub_spec x).2.1 (hM_sub q).1
                (hSub_spec x).2.2 (hM_sub q).2)
              (fun x y hadj ↦ hslice₁ hadj (hSub_spec x).2.1 (hSub_spec y).2.1
                (hSub_spec x).2.2 (hSub_spec y).2.2)
              hdε hk_pos hk_low h4k r (by linarith only [hres_cap]) (tEdges (Sum.inl i)) (ht_nd _)
              (fun q hq ↦ ht_comp (Sum.inl i) q hq) used_k hu_cnt (by simpa [htx] using hn₀)
          exact ⟨C_new, used_next, hgc'.mono happ₁.1, hsub', hres',
            by simpa [htx] using hcnt', by simpa [htx] using hmem',
            by simpa [htx] using hcard'⟩
        · obtain ⟨C_new, used_next, hgc', hsub', hres', hcnt', hmem', hcard'⟩ :=
            connectComponentStep G'₂ R₂ (c₂ j) Vfam Res M Sub hbal₂.1.1 hRes_sub hM_sub
              hSub_spec hM_disj hMR_disj
              (fun p q hadj ↦ hslice₂ hadj (hM_sub p).1 (hM_sub q).1 (hM_sub p).2 (hM_sub q).2)
              (fun p y hadj ↦ hslice₂ hadj (hM_sub p).1 (hSub_spec y).2.1
                (hM_sub p).2 (hSub_spec y).2.2)
              (fun x q hadj ↦ hslice₂ hadj (hSub_spec x).2.1 (hM_sub q).1
                (hSub_spec x).2.2 (hM_sub q).2)
              (fun x y hadj ↦ hslice₂ hadj (hSub_spec x).2.1 (hSub_spec y).2.1
                (hSub_spec x).2.2 (hSub_spec y).2.2)
              hdε hk_pos hk_low h4k r (by linarith only [hres_cap]) (tEdges (Sum.inr j)) (ht_nd _)
              (fun q hq ↦ ht_comp (Sum.inr j) q hq) used_k hu_cnt (by simpa [htx] using hn₀)
          exact ⟨C_new, used_next, hgc'.mono happ₂.1, hsub', hres',
            by simpa [htx] using hcnt', by simpa [htx] using hmem',
            by simpa [htx] using hcard'⟩
      obtain ⟨C_new, used_next, hGC_new, hsub_new, hres_new, hcnt_new, hmem_new, hcard_new⟩ := hstep
      refine ⟨used_next, fun x hx ↦ if hlt : x.1 < k_st then C_k x hlt else C_new, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hvk : v ∈ used_k
        · exact hu_res v hvk
        · exact hres_new v (mem_sdiff.mpr ⟨hv, hvk⟩)
      · intro y; rw [← hpref_add]; exact hcnt_new y
      · intro x hx
        by_cases hlt : x.1 < k_st
        · simpa [hlt] using hGC_k x hlt
        · have hxeq : x = xk := Fin.ext (by dsimp [xk]; omega)
          subst hxeq; simpa [xk, hlt] using hGC_new
      · intro x hx v hv
        by_cases hlt : x.1 < k_st
        · rcases hC_sub_k x hlt v (by simpa [hlt] using hv) with ⟨q, hq, hvm⟩ | hvu
          · exact Or.inl ⟨q, hq, hvm⟩
          · exact Or.inr (hsub_new hvu)
        · have hxeq : x = xk := Fin.ext (by dsimp [xk]; omega)
          subst hxeq
          rcases hmem_new v (by simpa [xk, hlt] using hv) with hq | hvs
          · exact Or.inl hq
          · exact Or.inr (mem_sdiff.mp hvs).1
      · intro x₁ hx₁ x₂ hx₂ hne
        have hdisj_prev : ∀ x₀ (hx₀ : x₀.1 < k_st), Disjoint (C_k x₀ hx₀) C_new := by
          intro x₀ hx₀
          have hx₀_ne : eComp x₀ ≠ eComp xk :=
            eComp.injective.ne (Fin.ne_of_val_ne (by dsimp [xk]; omega))
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases hC_sub_k x₀ hx₀ v hv1 with ⟨q₁, hq₁, hvm1⟩ | hv_u
          · rcases hmem_new v hv2 with ⟨q₂, hq₂, hvm2⟩ | hv_res
            · have hqne : q₁ ≠ q₂ := fun h ↦ ht_disj _ _ hx₀_ne hq₁ (h ▸ hq₂)
              exact Finset.disjoint_left.mp (hM_disj hqne) hvm1 hvm2
            · obtain ⟨y, hy⟩ := hres_new v hv_res
              exact Finset.disjoint_left.mp (hMR_disj q₁ y) hvm1 hy
          · obtain ⟨y, hy⟩ := hu_res v hv_u
            rcases hmem_new v hv2 with ⟨q₂, _, hvm2⟩ | hv_res
            · exact Finset.disjoint_left.mp (hMR_disj q₂ y) hvm2 hy
            · exact (mem_sdiff.mp hv_res).2 hv_u
        by_cases h1 : x₁.1 < k_st <;> by_cases h2 : x₂.1 < k_st
        · simpa [h1, h2] using hC_disj_k x₁ h1 x₂ h2 hne
        · have hx2 : x₂ = xk := Fin.ext (by dsimp [xk]; omega)
          subst hx2; simpa [h1, h2] using hdisj_prev x₁ h1
        · have hx1 : x₁ = xk := Fin.ext (by dsimp [xk]; omega)
          subst hx1; simpa [h1, h2] using (hdisj_prev x₂ h2).symm
        · exfalso
          exact hne (Fin.ext (by omega))
      · intro x hx
        by_cases hlt : x.1 < k_st
        · simpa [hlt] using hC_card_k x hlt
        · have hxeq : x = xk := Fin.ext (by dsimp [xk]; omega)
          subst hxeq; simpa [xk, hlt] using hcard_new
  obtain ⟨used_f, C_f, _, _, hGC_f, _, hC_disj_f, hC_card_f⟩ := liftLoop (m₁ + m₂) le_rfl
  let C₁ : Fin m₁ → Finset V := fun i ↦ C_f (finSumFinEquiv (Sum.inl i)) (Fin.isLt _)
  let C₂ : Fin m₂ → Finset V := fun j ↦ C_f (finSumFinEquiv (Sum.inr j)) (Fin.isLt _)
  refine ⟨C₁, C₂, fun i ↦ ?_, fun j ↦ ?_, fun i₁ i₂ hne ↦ ?_, fun j₁ j₂ hne ↦ ?_,
    fun i j ↦ ?_, ?_⟩
  · simpa [C₁, eComp] using hGC_f (finSumFinEquiv (Sum.inl i)) (Fin.isLt _)
  · simpa [C₂, eComp] using hGC_f (finSumFinEquiv (Sum.inr j)) (Fin.isLt _)
  · exact hC_disj_f _ _ _ _ (finSumFinEquiv.injective.ne (Sum.inl_injective.ne hne))
  · exact hC_disj_f _ _ _ _ (finSumFinEquiv.injective.ne (Sum.inr_injective.ne hne))
  · exact hC_disj_f _ _ _ _ (finSumFinEquiv.injective.ne (by simp))
  · have hsum_eq : (∑ i : Fin m₁, #(C₁ i)) + (∑ j : Fin m₂, #(C₂ j)) =
        ∑ x : Fin (m₁ + m₂), #(C_f x x.isLt) := by
      have h1 : (∑ i : Fin m₁, #(C₁ i)) + (∑ j : Fin m₂, #(C₂ j)) =
          ∑ t : Fin m₁ ⊕ Fin m₂, #(C_f (finSumFinEquiv t) (Fin.isLt _)) :=
        (Fintype.sum_sum_type fun t ↦ #(C_f (finSumFinEquiv t) (Fin.isLt _))).symm
      rw [h1]
      exact Fintype.sum_equiv finSumFinEquiv _ (fun x ↦ #(C_f x x.isLt)) (fun _ ↦ rfl)
    have hsum_lb : L₀.length * (2 * (m' - 4 * k)) ≤
        ∑ x : Fin (m₁ + m₂), #(C_f x x.isLt) := by
      have hpref_sum : ∑ x : Fin (m₁ + m₂), (tEdges (eComp x)).length = L₀.length := by
        simpa [prefLen] using hprefLen_tot
      calc L₀.length * (2 * (m' - 4 * k))
          = (∑ x : Fin (m₁ + m₂), (tEdges (eComp x)).length) * (2 * (m' - 4 * k)) := by
              rw [hpref_sum]
        _ = ∑ x : Fin (m₁ + m₂), (tEdges (eComp x)).length * (2 * (m' - 4 * k)) := by
              rw [Finset.sum_mul]
        _ ≤ ∑ x : Fin (m₁ + m₂), #(C_f x x.isLt) :=
              Finset.sum_le_sum fun x _ ↦ hC_card_f x x.isLt
    rw [hsum_eq]
    have hL₀_sz : (1 - η) * (r : ℝ) ≤ (L₀.length : ℝ) := hL₀_len ▸ hw_size
    have hnat_lb : ((L₀.length * (2 * (m' - 4 * k)) : ℕ) : ℝ) ≤
        ((∑ x : Fin (m₁ + m₂), #(C_f x x.isLt) : ℕ) : ℝ) := by exact_mod_cast hsum_lb
    by_cases hη1 : 1 ≤ η
    · have h1β : 1 - β ≤ 0 := by linarith only [hη1, hβ, hε_pos]
      have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      have hprod : (1 - β) * (Fintype.card V : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1β hn_nonneg
      exact hprod.trans (Nat.cast_nonneg _)
    · push Not at hη1
      have h120 : 0 ≤ (1 - 20 * ε) * (m : ℝ) :=
        mul_nonneg (by linarith only [hε_le]) (Nat.cast_nonneg m)
      have hmul1 : ((1 - η) * (r : ℝ)) * ((1 - 20 * ε) * (m : ℝ)) ≤
          (L₀.length : ℝ) * ((2 * (m' - 4 * k) : ℕ) : ℝ) :=
        mul_le_mul hL₀_sz hm'_tail_bound h120 (Nat.cast_nonneg _)
      have hcast_mul : ((L₀.length * (2 * (m' - 4 * k)) : ℕ) : ℝ) =
          (L₀.length : ℝ) * ((2 * (m' - 4 * k) : ℕ) : ℝ) :=
        Nat.cast_mul L₀.length (2 * (m' - 4 * k))
      have hrm : (1 - ε) * (Fintype.card V : ℝ) ≤ (r : ℝ) * (m : ℝ) := by
        have hdiv := (div_le_iff₀ hr_pos).mp hm_bounds.1
        linarith only [hdiv]
      have hprod_le : (1 - β) * (Fintype.card V : ℝ) ≤
          (1 - η) * (1 - 20 * ε) * ((1 - ε) * (Fintype.card V : ℝ)) := by
        have hcoeff : 1 - β ≤ (1 - η) * (1 - 20 * ε) * (1 - ε) := by
          have heq : (1 - η) * (1 - 20 * ε) * (1 - ε) =
              (1 - η - 21 * ε) + 21 * η * ε + 20 * ε ^ 2 * (1 - η) := by ring
          have h1 : 0 ≤ 21 * η * ε :=
            mul_nonneg (mul_nonneg (by norm_num) hη_nn) hε_pos.le
          have h2 : 0 ≤ 20 * ε ^ 2 * (1 - η) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ε)) (by linarith only [hη1])
          linarith only [heq, h1, h2, hβ, hε_pos]
        have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
        exact (mul_le_mul_of_nonneg_right hcoeff hcard_nn).trans_eq (mul_assoc _ _ _)
      have hcombine : (1 - η) * (1 - 20 * ε) * ((1 - ε) * (Fintype.card V : ℝ)) ≤
          ((1 - η) * (r : ℝ)) * ((1 - 20 * ε) * (m : ℝ)) := by
        have hpos_coeff : 0 ≤ (1 - η) * (1 - 20 * ε) :=
          mul_nonneg (by linarith only [hη1]) (by linarith only [hε_le])
        calc (1 - η) * (1 - 20 * ε) * ((1 - ε) * (Fintype.card V : ℝ))
            ≤ (1 - η) * (1 - 20 * ε) * ((r : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hrm hpos_coeff
          _ = ((1 - η) * (r : ℝ)) * ((1 - 20 * ε) * (m : ℝ)) := by ring
      exact ((hprod_le.trans hcombine).trans (hmul1.trans_eq hcast_mul.symm)).trans hnat_lb

/-- **Uniform-in-`r` cycle-lifting lemma (`1/n ≪ 1/r₁ ≪ ε ≪ d ≪ η ≪ β`).** Produces thresholds
depending sequentially on `β, η, d, ε` and a uniform `N₀` working simultaneously for all
`1 ≤ r ≤ r₁`. -/
theorem exists_cycleLifting_twoColor_le {β : ℝ} (hβ : 0 < β) :
    ∃ η₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {η : ℝ}, η ∈ Set.Ioc 0 η₀ →
    ∃ d₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {d : ℝ}, d ∈ Set.Ioc 0 d₀ →
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ →
    ∀ {r₁ : ℕ}, 1 ≤ r₁ →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {r : ℕ}, 1 ≤ r → r ≤ r₁ →
    ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
    ∀ {m₁ m₂ : ℕ} {G₁ G₂ G'₁ G'₂ : SimpleGraph V}
      [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G'₁.Adj] [DecidableRel G'₂.Adj]
      {Vfam : Fin r → Finset V} {R₁ R₂ : SimpleGraph (Fin r)}
      [DecidableRel R₁.Adj] [DecidableRel R₂.Adj]
      {c₁ : Fin m₁ → R₁.ConnectedComponent} {c₂ : Fin m₂ → R₂.ConnectedComponent},
      G₁.IsApproxSubgraph G'₁ (Finset.univ.biUnion Vfam) ε (d + ε) →
      G₂.IsApproxSubgraph G'₂ (Finset.univ.biUnion Vfam) ε (d + ε) →
      G'₁.IsBalancedRegularReduced Vfam R₁ ε d →
      G'₂.IsBalancedRegularReduced Vfam R₂ ε d →
      ∀ {w : Sym2 (Fin r) → ℕ},
        (unionComponents R₁ R₂ c₁ c₂).spanningCoe.IsTwoMatching w →
        (1 - η) * (r : ℝ) ≤
          ((unionComponents R₁ R₂ c₁ c₂).spanningCoe.twoMatchingSize w : ℝ) →
        ∃ (C₁ : Fin m₁ → Finset V) (C₂ : Fin m₂ → Finset V),
          (∀ i, G₁.IsGeneralizedCycle (C₁ i)) ∧
          (∀ j, G₂.IsGeneralizedCycle (C₂ j)) ∧
          Pairwise (fun i₁ i₂ ↦ Disjoint (C₁ i₁) (C₁ i₂)) ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (C₂ j₁) (C₂ j₂)) ∧
          (∀ i j, Disjoint (C₁ i) (C₂ j)) ∧
          (1 - β) * (Fintype.card V : ℝ) ≤
            (((∑ i : Fin m₁, #(C₁ i)) + ∑ j : Fin m₂, #(C₂ j) : ℕ) : ℝ) := by
  refine ⟨min (β / 2) (1 / 2), ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    fun {η} hη ↦ ?_⟩
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun {d} hd ↦ ?_⟩
  let ε₀ := min (β / 70) (min (1 / 50) (d / 6))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min (by norm_num) (by linarith [hd.1]))
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt1⟩, fun {ε} hε r₁ hr₁ ↦ ?_⟩
  let N₀ := Nat.ceil (16 * (r₁ : ℝ) ^ 2 / ε) + 1
  refine ⟨N₀, by omega, fun {r} hr hrr₁ V _ _ hn m₁ m₂ G₁ G₂ G'₁ G'₂ _ _ _ _ Vfam R₁ R₂ _ _
    c₁ c₂ happ₁ happ₂ hbal₁ hbal₂ w hw hw_sz ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le_ε₀ : ε ≤ ε₀ := hε.2
  have hε_le50 : ε ≤ 1 / 50 := hε_le_ε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : 5 * ε ≤ d := by
    have : ε ≤ d / 6 := hε_le_ε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hηβ : η + 35 * ε ≤ β := by
    have h1 : η ≤ β / 2 := hη.2.trans (min_le_left _ _)
    have h2 : ε ≤ β / 70 := hε_le_ε₀.trans (min_le_left _ _)
    linarith
  have h16r : 16 * (r : ℝ) ^ 2 ≤ ε * (Fintype.card V : ℝ) := by
    have hr_le : (r : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hrr₁
    have hceil : 16 * (r₁ : ℝ) ^ 2 / ε ≤ (N₀ : ℝ) := by
      have hc : 16 * (r₁ : ℝ) ^ 2 / ε ≤ (Nat.ceil (16 * (r₁ : ℝ) ^ 2 / ε) : ℝ) := Nat.le_ceil _
      have hN : (N₀ : ℝ) = (Nat.ceil (16 * (r₁ : ℝ) ^ 2 / ε) : ℝ) + 1 := by
        push_cast [N₀]; rfl
      linarith
    have hnR : (N₀ : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hdiv : 16 * (r : ℝ) ^ 2 / ε ≤ (Fintype.card V : ℝ) := by
      have hsq : 16 * (r : ℝ) ^ 2 ≤ 16 * (r₁ : ℝ) ^ 2 := by nlinarith
      calc 16 * (r : ℝ) ^ 2 / ε ≤ 16 * (r₁ : ℝ) ^ 2 / ε :=
            div_le_div_of_nonneg_right hsq hε_pos.le
        _ ≤ (Fintype.card V : ℝ) := hceil.trans hnR
    linarith [(div_le_iff₀ hε_pos).mp hdiv]
  exact exists_pairwiseDisjoint_cycles_of_twoMatching hr hε_pos hε_le50 hεd hη.1.le hηβ h16r
    happ₁ happ₂ hbal₁ hbal₂ hw hw_sz

/-- **Cycle-lifting lemma for monochromatic `2`-matchings (`1/n ≪ 1/r ≪ ε ≪ d ≪ η ≪ β`).** -/
theorem exists_cycleLifting_twoColor {β : ℝ} (hβ : 0 < β) :
    ∃ η₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {η : ℝ}, η ∈ Set.Ioc 0 η₀ →
    ∃ d₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {d : ℝ}, d ∈ Set.Ioc 0 d₀ →
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ →
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ (r : ℕ), r₀ ≤ r →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
    ∀ {m₁ m₂ : ℕ} {G₁ G₂ G'₁ G'₂ : SimpleGraph V}
      [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G'₁.Adj] [DecidableRel G'₂.Adj]
      {Vfam : Fin r → Finset V} {R₁ R₂ : SimpleGraph (Fin r)}
      [DecidableRel R₁.Adj] [DecidableRel R₂.Adj]
      {c₁ : Fin m₁ → R₁.ConnectedComponent} {c₂ : Fin m₂ → R₂.ConnectedComponent},
      G₁.IsApproxSubgraph G'₁ (Finset.univ.biUnion Vfam) ε (d + ε) →
      G₂.IsApproxSubgraph G'₂ (Finset.univ.biUnion Vfam) ε (d + ε) →
      G'₁.IsBalancedRegularReduced Vfam R₁ ε d →
      G'₂.IsBalancedRegularReduced Vfam R₂ ε d →
      ∀ {w : Sym2 (Fin r) → ℕ},
        (unionComponents R₁ R₂ c₁ c₂).spanningCoe.IsTwoMatching w →
        (1 - η) * (r : ℝ) ≤
          ((unionComponents R₁ R₂ c₁ c₂).spanningCoe.twoMatchingSize w : ℝ) →
        ∃ (C₁ : Fin m₁ → Finset V) (C₂ : Fin m₂ → Finset V),
          (∀ i, G₁.IsGeneralizedCycle (C₁ i)) ∧
          (∀ j, G₂.IsGeneralizedCycle (C₂ j)) ∧
          Pairwise (fun i₁ i₂ ↦ Disjoint (C₁ i₁) (C₁ i₂)) ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (C₂ j₁) (C₂ j₂)) ∧
          (∀ i j, Disjoint (C₁ i) (C₂ j)) ∧
          (1 - β) * (Fintype.card V : ℝ) ≤
            (((∑ i : Fin m₁, #(C₁ i)) + ∑ j : Fin m₂, #(C₂ j) : ℕ) : ℝ) := by
  obtain ⟨η₀, hη₀, h1⟩ := exists_cycleLifting_twoColor_le hβ
  refine ⟨η₀, hη₀, fun hη ↦ ?_⟩
  obtain ⟨d₀, hd₀, h2⟩ := h1 hη
  refine ⟨d₀, hd₀, fun hd ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h3⟩ := h2 hd
  refine ⟨ε₀, hε₀, fun hε ↦ ⟨1, le_rfl, fun r hr ↦ ?_⟩⟩
  obtain ⟨N₀, hN₀, h4⟩ := h3 hε hr
  exact ⟨N₀, hN₀, fun hn ↦ h4 hr le_rfl hn⟩

end CycleLifting

/-! ### Section 2: Concrete Finite Witness on `Fin 6` -/

section Witnesses

private def k33Fin6 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3) ≠ (v.val < 3)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelK33Fin6Adj : DecidableRel k33Fin6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ < 3) ≠ (_ < 3)))

private lemma k33Fin6_connected_zero :
    (k33Fin6.connectedComponentMk 0).supp = Set.univ := by
  ext v
  simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true, ConnectedComponent.eq]
  fin_cases v
  · exact Reachable.rfl
  · exact ((Adj.reachable (by decide : k33Fin6.Adj 0 3)).trans
      (Adj.reachable (by decide : k33Fin6.Adj 3 1))).symm
  · exact ((Adj.reachable (by decide : k33Fin6.Adj 0 3)).trans
      (Adj.reachable (by decide : k33Fin6.Adj 3 2))).symm
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)

private lemma k33Fin6_not_isContracting :
    ∀ S : Finset (Fin 6), ¬ k33Fin6.IsContracting S := by
  intro S hS
  rw [isContracting_iff_card] at hS
  rcases hS with ⟨hI, hlt⟩
  by_cases hA : ∀ v ∈ S, v.val < 3
  · have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ k33Fin6.externalNeighbors S := by
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #S)
      intro y hy
      rw [mem_externalNeighbors_iff]
      refine ⟨fun hyS ↦ by have := hA y hyS; fin_cases y <;> simp at hy this, u, hu, ?_⟩
      have hu3 := hA u hu
      fin_cases u <;> fin_cases y <;> simp_all [k33Fin6]
    have hcardS : #S ≤ 3 := by
      have hsubS : S ⊆ ({0, 1, 2} : Finset (Fin 6)) := fun v hv ↦ by
        have := hA v hv; fin_cases v <;> simp_all
      simpa using card_le_card hsubS
    have hcardN : 3 ≤ #(k33Fin6.externalNeighbors S) := by
      simpa using card_le_card hsub
    omega
  · push Not at hA
    obtain ⟨v, hv, hvge⟩ := hA
    by_cases hB : ∀ u ∈ S, 3 ≤ u.val
    · have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ k33Fin6.externalNeighbors S := by
        intro y hy
        rw [mem_externalNeighbors_iff]
        refine ⟨fun hyS ↦ by have := hB y hyS; fin_cases y <;> simp at hy this, v, hv, ?_⟩
        fin_cases v <;> fin_cases y <;> simp_all [k33Fin6]
      have hcardS : #S ≤ 3 := by
        have hsubS : S ⊆ ({3, 4, 5} : Finset (Fin 6)) := fun u hu ↦ by
          have := hB u hu; fin_cases u <;> simp_all
        simpa using card_le_card hsubS
      have hcardN : 3 ≤ #(k33Fin6.externalNeighbors S) := by
        simpa using card_le_card hsub
      omega
    · push Not at hB
      obtain ⟨u, hu, hult⟩ := hB
      have hne : u ≠ v := fun h ↦ by subst h; omega
      have hadj : k33Fin6.Adj u v := by
        fin_cases u <;> fin_cases v <;> simp_all [k33Fin6]
      exact hI hu hv hne hadj

/-- **Positive union-component and 2-matching witness on `Fin 6`**: for `R₁ = K_{3,3}` (`m₁ = 1`)
and `R₂ = ⊥` (`m₂ = 0`), the single red component of `0` spans `Fin 6`, `H = unionComponents R₁ R₂`
has a `2`-matching on `H.spanningCoe` of size `6`, and `Finset.univ` is a generalized cycle of
`R₁`. -/
private theorem witness_unionComponents_fin6 :
    ∃ (R₁ : SimpleGraph (Fin 6)) (_ : DecidableRel R₁.Adj),
      (∀ u v : Fin 6, R₁.Adj u v ↔ (u.val < 3) ≠ (v.val < 3)) ∧
      let R₂ : SimpleGraph (Fin 6) := ⊥
      let c₁ : Fin 1 → R₁.ConnectedComponent := fun _ ↦ R₁.connectedComponentMk 0
      let H := unionComponents R₁ R₂ c₁ Fin.elim0
      H.verts = Set.univ ∧
      (∃ w : Sym2 (Fin 6) → ℕ, H.spanningCoe.IsTwoMatching w ∧
        H.spanningCoe.twoMatchingSize w = 6) ∧
      R₁.IsGeneralizedCycle Finset.univ := by
  refine ⟨k33Fin6, instDecidableRelK33Fin6Adj, fun _ _ ↦ Iff.rfl, ?_⟩
  dsimp only
  let R₁ : SimpleGraph (Fin 6) := k33Fin6
  let R₂ : SimpleGraph (Fin 6) := ⊥
  let c₁ : Fin 1 → R₁.ConnectedComponent := fun _ ↦ R₁.connectedComponentMk 0
  let H := unionComponents R₁ R₂ c₁ Fin.elim0
  have hverts : H.verts = Set.univ := by
    ext v
    simp only [H, mem_unionComponents_verts_iff, Set.mem_univ, iff_true]
    exact Or.inl ⟨0, k33Fin6_connected_zero.symm ▸ Set.mem_univ v⟩
  have hspan : H.spanningCoe = R₁ := by
    ext u v
    simp only [Subgraph.spanningCoe_adj, unionComponents_adj_iff, H]
    constructor
    · rintro (⟨_, _, hadj⟩ | ⟨j, _⟩)
      · exact hadj
      · exact Fin.elim0 j
    · intro hadj
      exact Or.inl ⟨0, k33Fin6_connected_zero.symm ▸ Set.mem_univ u, hadj⟩
  obtain ⟨w, hw, hsz⟩ := exists_twoMatching_spanningCoe_of_not_isContractingWith H (c := 0)
    (fun S _ hcon ↦ k33Fin6_not_isContracting S (by
      rw [hspan] at hcon
      rw [isContracting_iff]
      rw [isContractingWith_iff] at hcon
      exact ⟨hcon.1, by exact_mod_cast hcon.2⟩))
  have hsz_eq : H.spanningCoe.twoMatchingSize w = 6 := by
    have hle : H.spanningCoe.twoMatchingSize w ≤ 6 :=
      hw.twoMatchingSize_le_card.trans_eq (Fintype.card_fin 6)
    have hge : 6 ≤ H.spanningCoe.twoMatchingSize w := by
      have hnc : H.verts.ncard = 6 := by rw [hverts, Set.ncard_univ, Nat.card_fin]
      rw [hnc, sub_zero] at hsz
      exact Nat.cast_le.mp hsz
    omega
  have hcyc : R₁.IsGeneralizedCycle Finset.univ := by
    rw [isGeneralizedCycle_iff]
    let cyc : R₁.Walk 0 0 :=
      Walk.cons (by decide : R₁.Adj 0 3) <| Walk.cons (by decide : R₁.Adj 3 1) <|
      Walk.cons (by decide : R₁.Adj 1 4) <| Walk.cons (by decide : R₁.Adj 4 2) <|
      Walk.cons (by decide : R₁.Adj 2 5) <| Walk.cons (by decide : R₁.Adj 5 0) .nil
    have hnd : cyc.support.tail.Nodup := by decide
    have hlen : 3 ≤ cyc.length := by decide
    refine Or.inr (Or.inr (Or.inr ⟨0, cyc,
      isCycle_of_three_le_length_of_nodup_tail_support hlen hnd, ?_⟩))
    ext v
    exact ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ List.mem_toFinset.mpr (by fin_cases v <;> decide)⟩
  exact ⟨hverts, ⟨w, hw, hsz_eq⟩, hcyc⟩

end Witnesses

end PaperLib.SimpleGraph
