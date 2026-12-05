module

public import PaperLib.Combinatorics.EdgeColoring.ColoringTemplate.Gallai
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keevash–Saks–Sudakov–Verstraëte Edge-Sum Bounds for Gallai Templates

This module establishes sharp global palette-sum and color-graph edge-sum bounds for Gallai
(rainbow-triangle-free) coloring templates on finite complete graphs across both the three-color
regime (`|K| ≤ 3`) and the Mantel-average regime (`4 ≤ |K|`), together with general-order
extremal families and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main declarations

- **Three-color bounds (`|K| ≤ 3`, `3 ≤ |V|`)**:
  `SimpleGraph.EdgeLabeling.IsGallaiTemplate.triangle_card_sum_le_six`,
  `SimpleGraph.TopColoringTemplate.sum_card_le_two_mul_choose_two`,
  `SimpleGraph.TopColoringTemplate.sum_natCard_edgeSet_le_of_isGallaiTemplate_ofGraphs`,
  `SimpleGraph.TopColoringTemplate.sum_card_edgeFinset_le_of_isGallaiTemplate_ofGraphs`.
- **Four-or-more-color bounds (`4 ≤ |K|`)**:
  `SimpleGraph.EdgeLabeling.IsGallaiTemplate.card_eq_one_of_three_le`,
  `SimpleGraph.EdgeLabeling.IsGallaiTemplate.card_add_card_le_of_three_le`,
  `SimpleGraph.TopColoringTemplate.sum_card_le_card_mul_sq_div_four`,
  `SimpleGraph.TopColoringTemplate.sum_natCard_edgeSet_le_of_four_le_card`,
  `SimpleGraph.TopColoringTemplate.sum_card_edgeFinset_le_of_four_le_card`.
- **Extremal constructions and sharpness witnesses**: `SimpleGraph.kssvThreeExtremalGraphs`,
  `SimpleGraph.isGallaiTemplate_ofGraphs_kssvThreeExtremalGraphs`,
  `SimpleGraph.sum_card_edgeFinset_kssvThreeExtremalGraphs`,
  `SimpleGraph.card_mul_sq_div_four_lt_sum_kssvThreeExtremalGraphs_fin5`,
  `SimpleGraph.topFinThreeKssvGraphs`, `SimpleGraph.topFinTwoAllGraphs`,
  `SimpleGraph.isGallaiTemplate_ofGraphs_const_of_cliqueFree`,
  `SimpleGraph.isGallaiTemplate_ofGraphs_const_turanGraph_two`,
  `SimpleGraph.sum_natCard_edgeSet_const_turanGraph_two`,
  `SimpleGraph.sum_card_edgeFinset_const_turanGraph_two`.
-/

open Finset

namespace SimpleGraph

/-! ### 1. Three-Color Triangle Palette-Sum and KSSV Edge-Sum Bounds -/

section KssvThreeColorBound

variable {V K : Type*} {G : SimpleGraph V}

/-- **Three-color triangle palette-sum bound**: if `Fintype.card K ≤ 3` and
`T : G.ColoringTemplate K` is a Gallai template (possibly with empty palettes on some edges), then
on every triangle of `G` the sum of the three edge-palette sizes is at most `6`. -/
public theorem EdgeLabeling.IsGallaiTemplate.triangle_card_sum_le_six [Fintype K]
    {T : G.ColoringTemplate K} (hK : Fintype.card K ≤ 3) (hT : T.IsGallaiTemplate)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    (T.get u v huv).card + (T.get v w hvw).card + (T.get w u hwu).card ≤ 6 := by
  classical
  have ha : (T.get u v huv).card ≤ 3 := (T.get u v huv).card_le_univ.trans hK
  have hb : (T.get v w hvw).card ≤ 3 := (T.get v w hvw).card_le_univ.trans hK
  have hc : (T.get w u hwu).card ≤ 3 := (T.get w u hwu).card_le_univ.trans hK
  by_cases hne₁ : (T.get u v huv).Nonempty
  · by_cases hne₂ : (T.get v w hvw).Nonempty
    · by_cases hne₃ : (T.get w u hwu).Nonempty
      · rcases hT.triangle_union_card_le_two_or_two_singletons' huv hvw hwu hne₁ hne₂ hne₃ with
          ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩ | hu <;> try omega
        have h1 := (Finset.card_le_card
          (Finset.subset_union_left.trans Finset.subset_union_left)).trans hu
        have h2 := (Finset.card_le_card
          (Finset.subset_union_right.trans Finset.subset_union_left)).trans hu
        have h3 := (Finset.card_le_card Finset.subset_union_right).trans hu
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne₃, Finset.card_empty]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne₂, Finset.card_empty]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne₁, Finset.card_empty]; omega

namespace TopColoringTemplate

private lemma two_mul_sum_card_eq_sum_pairs [Fintype V] [DecidableEq V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (T : TopColoringTemplate V K) :
    2 * ∑ e : (⊤ : SimpleGraph V).edgeSet, (T e).card =
      ∑ u : V, ∑ v : V, if h : u ≠ v then (T.get u v h).card else 0 := by
  let g : Sym2 V → ℕ :=
    fun z ↦ if hz : z ∈ (⊤ : SimpleGraph V).edgeSet then (T ⟨z, hz⟩).card else 0
  have hedge : ∑ e : (⊤ : SimpleGraph V).edgeSet, (T e).card =
      ∑ z ∈ (⊤ : SimpleGraph V).edgeFinset, g z := by
    refine Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ mem_edgeFinset.mpr e.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ⟨⟨z, mem_edgeFinset.mp hz⟩, mem_univ _, rfl⟩)
      fun e _ ↦ ?_
    dsimp only [g]; split_ifs with hz; exacts [rfl, absurd e.2 hz]
  have hpairs : (∑ u : V, ∑ v : V, if h : u ≠ v then (T.get u v h).card else 0) =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, g s(p.1, p.2) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun ⟨u, v⟩ hp ↦ ?_
      have huv : u ≠ v := (Finset.mem_offDiag.mp hp).2.2
      dsimp only [g]; split_ifs with hz; exacts [rfl, absurd huv hz]
    · intro ⟨u, v⟩ _ hp
      simp [show ¬ u ≠ v from fun h ↦ hp (Finset.mem_offDiag.mpr ⟨mem_univ u, mem_univ v, h⟩)]
  rw [hedge, hpairs, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : V × V ↦ s(p.1, p.2)) (t := (⊤ : SimpleGraph V).edgeFinset)
    (fun p hp ↦ mem_edgeFinset.mpr (Finset.mem_offDiag.mp hp).2.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  induction z using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := mem_edgeFinset.mp hz
    have hfib : {p ∈ (Finset.univ : Finset V).offDiag | s(p.1, p.2) = s(u, v)} =
        ({(u, v), (v, u)} : Finset (V × V)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv,
        huv.symm], h⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ huv (congrArg Prod.fst h)), Sym2.eq_swap, two_mul]

private lemma sum_triple_rotate [Fintype V] (g : V → V → V → ℕ) :
    (∑ u : V, ∑ v : V, ∑ w : V, g v w u) = ∑ u : V, ∑ v : V, ∑ w : V, g u v w := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_triple_first [Fintype V] [DecidableEq V] (f : V → V → ℕ)
    (hf : ∀ u, f u u = 0) :
    (∑ u : V, ∑ v : V, ∑ w : V, if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v else 0) =
      (Fintype.card V - 2) * ∑ u : V, ∑ v : V, f u v := by
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u ≠ v
  · have hfilt : (∑ w : V, if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v else 0) =
        ∑ _w ∈ (Finset.univ \ ({u, v} : Finset V)), f u v := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun ⟨_, hvw, hwu⟩ ↦ ⟨hwu, Ne.symm hvw⟩, fun ⟨hwu, hwv⟩ ↦ ⟨huv, Ne.symm hwv, hwu⟩⟩
    rw [hfilt, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]
  · push Not at huv; subst huv; simp [hf u]

/-- **Keevash–Saks–Sudakov–Verstraëte `r = 3` palette-sum bound**: on a finite complete graph with
`3 ≤ Fintype.card V` vertices, any Gallai template `T : TopColoringTemplate V K` over a palette of
size `Fintype.card K ≤ 3` satisfies `∑ e, (T e).card ≤ 2 * (Fintype.card V).choose 2`. -/
public theorem sum_card_le_two_mul_choose_two [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet]
    [Fintype K] {T : TopColoringTemplate V K} (hK : Fintype.card K ≤ 3)
    (hT : T.IsGallaiTemplate) (hV : 3 ≤ Fintype.card V) :
    ∑ e : (⊤ : SimpleGraph V).edgeSet, (T e).card ≤ 2 * (Fintype.card V).choose 2 := by
  classical
  let f : V → V → ℕ := fun u v ↦ if h : u ≠ v then (T.get u v h).card else 0
  have hf : ∀ u, f u u = 0 := fun u ↦ by simp [f]
  let g : V → V → V → ℕ := fun u v w ↦ if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v else 0
  have htri_le : (∑ u : V, ∑ v : V, ∑ w : V,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v + f v w + f w u else 0) ≤
      ∑ u : V, ∑ v : V, ∑ w : V, if u ≠ v ∧ v ≠ w ∧ w ≠ u then 6 else 0 := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      Finset.sum_le_sum fun w _ ↦ ?_
    split_ifs with h
    · rcases h with ⟨huv, hvw, hwu⟩
      simpa [f, huv, hvw, hwu] using hT.triangle_card_sum_le_six hK huv hvw hwu
    · exact Nat.zero_le 0
  have hsplit : (∑ u : V, ∑ v : V, ∑ w : V,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v + f v w + f w u else 0) =
      3 * ∑ u : V, ∑ v : V, ∑ w : V, g u v w := by
    have hpt : ∀ u v w : V,
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v + f v w + f w u else 0) =
          g u v w + g v w u + g w u v := fun u v w ↦ by
      dsimp only [g]
      by_cases h : u ≠ v ∧ v ≠ w ∧ w ≠ u
      · rcases h with ⟨h₁, h₂, h₃⟩; simp [h₁, h₂, h₃]
      · simp [h, show ¬ (v ≠ w ∧ w ≠ u ∧ u ≠ v) from fun ⟨h₂, h₃, h₁⟩ ↦ h ⟨h₁, h₂, h₃⟩,
          show ¬ (w ≠ u ∧ u ≠ v ∧ v ≠ w) from fun ⟨h₃, h₁, h₂⟩ ↦ h ⟨h₁, h₂, h₃⟩]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hr1 := sum_triple_rotate g
    have hr2 := (sum_triple_rotate (fun u v w ↦ g v w u)).trans hr1
    rw [hr1, hr2]; ring
  have hlhs : 3 * ∑ u : V, ∑ v : V, ∑ w : V, g u v w =
      6 * (Fintype.card V - 2) * ∑ e : (⊤ : SimpleGraph V).edgeSet, (T e).card := by
    rw [sum_triple_first f hf, ← two_mul_sum_card_eq_sum_pairs T]; ring
  have hrhs : (∑ u : V, ∑ v : V, ∑ w : V, if u ≠ v ∧ v ≠ w ∧ w ≠ u then 6 else 0) =
      6 * (Fintype.card V - 2) * (2 * (Fintype.card V).choose 2) := by
    let f₆ : V → V → ℕ := fun u v ↦ if u ≠ v then 6 else 0
    have hf₆ : (∑ u : V, ∑ v : V, ∑ w : V, if u ≠ v ∧ v ≠ w ∧ w ≠ u then 6 else 0) =
        ∑ u : V, ∑ v : V, ∑ w : V, if u ≠ v ∧ v ≠ w ∧ w ≠ u then f₆ u v else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : u ≠ v <;> simp [f₆, h]
    have hp₆ : (∑ u : V, ∑ v : V, f₆ u v) = 6 * (2 * (Fintype.card V).choose 2) := by
      have hrow : ∀ u : V, (∑ v : V, f₆ u v) = (Fintype.card V - 1) * 6 := fun u ↦ by
        have hflt : (∑ v : V, f₆ u v) = ∑ _v ∈ Finset.univ.erase u, 6 := by
          dsimp only [f₆]; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext v; simp [ne_comm]
        rw [hflt, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (mem_univ u),
          Finset.card_univ]
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.choose_two_right, mul_comm 2,
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))]
      ring
    rw [hf₆, sum_triple_first f₆ (fun u ↦ by simp [f₆]), hp₆]; ring
  rw [hsplit, hlhs, hrhs] at htri_le
  exact Nat.le_of_mul_le_mul_left htri_le (by omega)

/-- **Keevash–Saks–Sudakov–Verstraëte `r = 3` edge-sum bound (`Nat.card` form)**: for any indexed
family `G : K → SimpleGraph V` of at most `3` color graphs on `3 ≤ Fintype.card V` vertices whose
associated template `ofGraphs G` is rainbow-triangle-free, the sum of edge counts satisfies
`∑ k, Nat.card (G k).edgeSet ≤ 2 * (Fintype.card V).choose 2`. -/
public theorem sum_natCard_edgeSet_le_of_isGallaiTemplate_ofGraphs [Fintype V] [Fintype K]
    {G : K → SimpleGraph V} (hK : Fintype.card K ≤ 3) (hG : (ofGraphs G).IsGallaiTemplate)
    (hV : 3 ≤ Fintype.card V) :
    ∑ k : K, Nat.card (G k).edgeSet ≤ 2 * (Fintype.card V).choose 2 := by
  classical
  rw [sum_natCard_edgeSet_eq_sum_card_ofGraphs]
  exact sum_card_le_two_mul_choose_two hK hG hV

/-- **Keevash–Saks–Sudakov–Verstraëte `r = 3` edge-sum bound (`edgeFinset` form)**: for any indexed
family `G : K → SimpleGraph V` of at most `3` decidable color graphs on `3 ≤ Fintype.card V`
vertices whose associated template `ofGraphs G` is rainbow-triangle-free,
`∑ k, (G k).edgeFinset.card ≤ 2 * (Fintype.card V).choose 2`. -/
public theorem sum_card_edgeFinset_le_of_isGallaiTemplate_ofGraphs [Fintype V] [Fintype K]
    {G : K → SimpleGraph V} [∀ k, DecidableRel (G k).Adj] (hK : Fintype.card K ≤ 3)
    (hG : (ofGraphs G).IsGallaiTemplate) (hV : 3 ≤ Fintype.card V) :
    ∑ k : K, (G k).edgeFinset.card ≤ 2 * (Fintype.card V).choose 2 := by
  simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
    sum_natCard_edgeSet_le_of_isGallaiTemplate_ofGraphs hK hG hV

end TopColoringTemplate

end KssvThreeColorBound

/-! ### 2. Four-or-More-Color Mantel-Average Bound for Gallai Templates -/

section KssvFourOrMoreColorBound

variable {V K : Type*} {G : SimpleGraph V}

/-- On any triangle `{u, v, w}` of a Gallai template `T`, if the edge `{u, v}` has at least `3`
allowed colors and both remaining edges `{v, w}` and `{w, u}` have nonempty palettes, then both
`T.get v w hvw` and `T.get w u hwu` are singletons (`card = 1`). -/
public theorem EdgeLabeling.IsGallaiTemplate.card_eq_one_of_three_le
    {T : G.ColoringTemplate K} (hT : T.IsGallaiTemplate)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (h3 : 3 ≤ (T.get u v huv).card)
    (hne₂ : (T.get v w hvw).Nonempty) (hne₃ : (T.get w u hwu).Nonempty) :
    (T.get v w hvw).card = 1 ∧ (T.get w u hwu).card = 1 := by
  classical
  have hne₁ : (T.get u v huv).Nonempty := Finset.card_pos.mp (by omega)
  rcases hT.triangle_union_card_le_two_or_two_singletons' huv hvw hwu hne₁ hne₂ hne₃ with
    ⟨h1, _⟩ | ⟨h2, h3'⟩ | ⟨_, h1⟩ | hu
  · omega
  · exact ⟨h2, h3'⟩
  · omega
  · have hle := (Finset.card_le_card
      (Finset.subset_union_left.trans Finset.subset_union_left)).trans hu
    omega

/-- **Heavy-edge triangle palette bound**: on any triangle `{u, v, w}` of a Gallai template `T`
over a finite color set `K`, if `3 ≤ (T.get u v huv).card`, then the sum of the palette sizes on
the other two edges `{v, w}` and `{w, u}` is at most `Fintype.card K`. -/
public theorem EdgeLabeling.IsGallaiTemplate.card_add_card_le_of_three_le [Fintype K]
    {T : G.ColoringTemplate K} (hT : T.IsGallaiTemplate)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (h3 : 3 ≤ (T.get u v huv).card) :
    (T.get v w hvw).card + (T.get w u hwu).card ≤ Fintype.card K := by
  have hK : 3 ≤ Fintype.card K := h3.trans (T.get u v huv).card_le_univ
  have hb : (T.get v w hvw).card ≤ Fintype.card K := (T.get v w hvw).card_le_univ
  have hc : (T.get w u hwu).card ≤ Fintype.card K := (T.get w u hwu).card_le_univ
  by_cases hne₂ : (T.get v w hvw).Nonempty
  · by_cases hne₃ : (T.get w u hwu).Nonempty
    · obtain ⟨h2, h3'⟩ := hT.card_eq_one_of_three_le huv hvw hwu h3 hne₂ hne₃
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne₃, Finset.card_empty]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne₂, Finset.card_empty]; omega

namespace TopColoringTemplate

private lemma two_mul_choose_two_le_four_mul_sq_div_four (n : ℕ) :
    2 * n.choose 2 ≤ 4 * (n ^ 2 / 4) := by
  rw [Nat.choose_two_right, mul_comm,
    Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_right _ (by decide : 0 < 4)]
    rcases k with _ | k
    · simp
    · change (2 * k + 2) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2; nlinarith
  · rw [show (2 * k + 1) ^ 2 = 1 + (k ^ 2 + k) * 4 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
    simp only [Nat.reduceDiv, zero_add, add_tsub_cancel_right]
    nlinarith

private lemma sum_insert_pair_symm [DecidableEq V] {a : V} {B : Finset V} (ha : a ∉ B)
    (g : V → V → ℕ) (h0 : g a a = 0) (hsym : ∀ x y, g x y = g y x) :
    (∑ x ∈ insert a B, ∑ y ∈ insert a B, g x y) =
      2 * (∑ y ∈ B, g a y) + ∑ x ∈ B, ∑ y ∈ B, g x y := by
  rw [Finset.sum_insert ha, Finset.sum_insert ha, h0, zero_add]
  have hinner : ∀ x ∈ B, (∑ y ∈ insert a B, g x y) = g a x + ∑ y ∈ B, g x y :=
    fun x _ ↦ by rw [Finset.sum_insert ha, hsym x a]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]; ring

private lemma sum_card_decomp_of_ne [Fintype V] [DecidableEq V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (T : TopColoringTemplate V K)
    {u v : V} (huv : u ≠ v) :
    ∑ e : (⊤ : SimpleGraph V).edgeSet, (T e).card =
      (T.get u v huv).card +
        (∑ w ∈ (Finset.univ.erase u).erase v,
          if h : w ≠ u ∧ w ≠ v then
            (T.get v w h.2.symm).card + (T.get w u h.1).card
          else 0) +
        ∑ e : (⊤ : SimpleGraph {w : V // w ∈ (Finset.univ.erase u).erase v}).edgeSet,
          ((EdgeLabeling.pullback T
            { toFun := Subtype.val
              map_rel' := fun h ↦ Subtype.coe_ne_coe.mpr h }) e).card := by
  let S : Finset V := (Finset.univ.erase u).erase v
  let fT : V → V → ℕ := fun x y ↦ if h : x ≠ y then (T.get x y h).card else 0
  have hf0 : ∀ x, fT x x = 0 := fun x ↦ by simp [fT]
  have hfsym : ∀ x y, fT x y = fT y x := fun x y ↦ by
    dsimp only [fT]; split_ifs with h₁ h₂ h₂
    exacts [by rw [EdgeLabeling.get_comm], absurd h₁.symm h₂, absurd h₂.symm h₁, rfl]
  have hvS : v ∉ S := Finset.notMem_erase v _
  have hivS : insert v S = Finset.univ.erase u :=
    Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
  have hu_ivS : u ∉ insert v S := by rw [hivS]; exact Finset.notMem_erase u _
  have huniv : insert u (insert v S) = Finset.univ := by
    rw [hivS]; exact Finset.insert_erase (Finset.mem_univ u)
  have hp1 : (∑ x : V, ∑ y : V, fT x y) =
      2 * (fT u v + ∑ w ∈ S, (fT u w + fT v w)) + ∑ x ∈ S, ∑ y ∈ S, fT x y := by
    rw [← huniv, sum_insert_pair_symm hu_ivS fT (hf0 u) hfsym, Finset.sum_insert hvS,
      sum_insert_pair_symm hvS fT (hf0 v) hfsym, Finset.sum_add_distrib]; ring
  let hom : (⊤ : SimpleGraph {w : V // w ∈ S}) →g (⊤ : SimpleGraph V) :=
    { toFun := Subtype.val, map_rel' := fun h ↦ Subtype.coe_ne_coe.mpr h }
  let TW : TopColoringTemplate {w : V // w ∈ S} K := EdgeLabeling.pullback T hom
  have hpW : (∑ x ∈ S, ∑ y ∈ S, fT x y) =
      2 * ∑ e : (⊤ : SimpleGraph {w : V // w ∈ S}).edgeSet, (TW e).card := by
    rw [two_mul_sum_card_eq_sum_pairs TW, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [fT]; split_ifs with hval hxy hxy
    exacts [rfl, absurd (Subtype.coe_ne_coe.mp hval) hxy,
      absurd (Subtype.coe_ne_coe.mpr hxy) hval, rfl]
  have hmid : (∑ w ∈ S, (fT u w + fT v w)) =
      ∑ w ∈ S, if h : w ≠ u ∧ w ≠ v then
        (T.get v w h.2.symm).card + (T.get w u h.1).card else 0 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    dsimp only [fT]; split_ifs with huw hvw hcond hcond hvw hcond hcond
    · rw [EdgeLabeling.get_comm u w, add_comm]
    all_goals first | exact absurd ⟨hwu, hwv⟩ hcond | exact absurd hwv.symm hvw |
      exact absurd hwu.symm huw
  have hfuv : fT u v = (T.get u v huv).card := by dsimp only [fT]; split_ifs; rfl
  have h2 := two_mul_sum_card_eq_sum_pairs T
  rw [hp1, hpW, hmid, hfuv] at h2
  dsimp only [TW, hom, S] at h2; omega

/-- **Keevash–Saks–Sudakov–Verstraëte / Frankl `r ≥ 4` palette-sum bound**: on any finite complete
graph, any Gallai template `T : TopColoringTemplate V K` over a palette of size
`4 ≤ Fintype.card K` satisfies `∑ e, (T e).card ≤ Fintype.card K * (Fintype.card V ^ 2 / 4)`. -/
public theorem sum_card_le_card_mul_sq_div_four [Fintype V]
    [instE : Fintype (⊤ : SimpleGraph V).edgeSet] [Fintype K] {T : TopColoringTemplate V K}
    (hK : 4 ≤ Fintype.card K) (hT : T.IsGallaiTemplate) :
    ∑ e : (⊤ : SimpleGraph V).edgeSet, (T e).card ≤
      Fintype.card K * (Fintype.card V ^ 2 / 4) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hall2 : ∀ e : (⊤ : SimpleGraph V).edgeSet, (T e).card ≤ 2
    · have hcardE : Fintype.card (⊤ : SimpleGraph V).edgeSet = n.choose 2 := by
        let decV : DecidableEq V := Classical.decEq V
        have h1 := @SimpleGraph.card_edgeFinset_top_eq_card_choose_two V _ decV
        have h2 := @SimpleGraph.edgeFinset_card V ⊤ (⊤ : SimpleGraph V).fintypeEdgeSet
        rw [hn] at h1
        exact (congrArg (@Fintype.card _) (Subsingleton.elim instE _)).trans (h2.symm.trans h1)
      calc
        ∑ e : (⊤ : SimpleGraph V).edgeSet, (T e).card
            ≤ ∑ _e : (⊤ : SimpleGraph V).edgeSet, 2 := Finset.sum_le_sum fun e _ ↦ hall2 e
        _ = 2 * n.choose 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardE, mul_comm]
        _ ≤ 4 * (n ^ 2 / 4) := two_mul_choose_two_le_four_mul_sq_div_four n
        _ ≤ Fintype.card K * (n ^ 2 / 4) := Nat.mul_le_mul_right _ hK
    · push Not at hall2
      obtain ⟨⟨z₀, hz₀⟩, h3⟩ := hall2
      induction z₀ using Sym2.inductionOn with
      | hf u v =>
        let decV : DecidableEq V := Classical.decEq V
        have huv : u ≠ v := hz₀
        have h3' : 3 ≤ (T.get u v huv).card := h3
        have hn2 : 2 ≤ n := hn ▸ Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
        let S : Finset V := (Finset.univ.erase u).erase v
        have hScard : S.card = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn]
          omega
        let hom : (⊤ : SimpleGraph {w : V // w ∈ S}) →g (⊤ : SimpleGraph V) :=
          { toFun := Subtype.val, map_rel' := fun h ↦ Subtype.coe_ne_coe.mpr h }
        let finW : Fintype (⊤ : SimpleGraph {w : V // w ∈ S}).edgeSet := Fintype.ofFinite _
        have hdecomp := @sum_card_decomp_of_ne V K _ decV instE T u v huv
        have he₀ : (T.get u v huv).card ≤ Fintype.card K := (T.get u v huv).card_le_univ
        have hcross : (∑ w ∈ S, if h : w ≠ u ∧ w ≠ v then
              (T.get v w h.2.symm).card + (T.get w u h.1).card else 0) ≤
            Fintype.card K * (n - 2) := by
          calc
            (∑ w ∈ S, if h : w ≠ u ∧ w ≠ v then
                (T.get v w h.2.symm).card + (T.get w u h.1).card else 0)
                ≤ ∑ _w ∈ S, Fintype.card K := by
                  refine Finset.sum_le_sum fun w _ ↦ ?_
                  split_ifs with h
                  exacts [hT.card_add_card_le_of_three_le huv h.2.symm h.1 h3', Nat.zero_le _]
            _ = Fintype.card K * (n - 2) := by
                rw [Finset.sum_const, smul_eq_mul, hScard, mul_comm]
        have hWcard : Fintype.card {w : V // w ∈ S} = n - 2 := by rw [Fintype.card_coe, hScard]
        have hih : @Finset.sum _ _ _ (@Finset.univ _ finW) (fun e ↦
              ((EdgeLabeling.pullback T hom) e).card) ≤
            Fintype.card K * ((n - 2) ^ 2 / 4) :=
          @ih (n - 2) (by omega) {w : V // w ∈ S} _ finW _ (hT.pullback hom) hWcard
        have hsq : 1 + (n - 2) + (n - 2) ^ 2 / 4 = n ^ 2 / 4 := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          rw [show m + 2 - 2 = m by omega, show (m + 2) ^ 2 = m ^ 2 + (m + 1) * 4 by ring,
            Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
          omega
        rw [hdecomp]
        calc
          (T.get u v huv).card +
              (∑ w ∈ S, if h : w ≠ u ∧ w ≠ v then
                (T.get v w h.2.symm).card + (T.get w u h.1).card else 0) +
              _ ≤ Fintype.card K + Fintype.card K * (n - 2) +
                  Fintype.card K * ((n - 2) ^ 2 / 4) := by
                refine Nat.add_le_add (Nat.add_le_add he₀ hcross) ?_
                convert hih using 2
                exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
          _ = Fintype.card K * (1 + (n - 2) + (n - 2) ^ 2 / 4) := by ring
          _ = Fintype.card K * (n ^ 2 / 4) := by rw [hsq]

/-- **Keevash–Saks–Sudakov–Verstraëte / Frankl `r ≥ 4` edge-sum bound (`Nat.card` form)**: for any
indexed family `G : K → SimpleGraph V` of `4 ≤ Fintype.card K` color graphs on a finite vertex
type `V` whose associated template `ofGraphs G` is rainbow-triangle-free,
`∑ k, Nat.card (G k).edgeSet ≤ Fintype.card K * (Fintype.card V ^ 2 / 4)`. -/
public theorem sum_natCard_edgeSet_le_of_four_le_card [Fintype V] [Fintype K]
    {G : K → SimpleGraph V} (hK : 4 ≤ Fintype.card K) (hG : (ofGraphs G).IsGallaiTemplate) :
    ∑ k : K, Nat.card (G k).edgeSet ≤ Fintype.card K * (Fintype.card V ^ 2 / 4) := by
  classical
  rw [sum_natCard_edgeSet_eq_sum_card_ofGraphs]
  exact sum_card_le_card_mul_sq_div_four hK hG

/-- **Keevash–Saks–Sudakov–Verstraëte / Frankl `r ≥ 4` edge-sum bound (`edgeFinset` form)**: for
any indexed family `G : K → SimpleGraph V` of `4 ≤ Fintype.card K` decidable color graphs on a
finite vertex type `V` whose associated template `ofGraphs G` is rainbow-triangle-free,
`∑ k, (G k).edgeFinset.card ≤ Fintype.card K * (Fintype.card V ^ 2 / 4)`. -/
public theorem sum_card_edgeFinset_le_of_four_le_card [Fintype V] [Fintype K]
    {G : K → SimpleGraph V} [∀ k, DecidableRel (G k).Adj] (hK : 4 ≤ Fintype.card K)
    (hG : (ofGraphs G).IsGallaiTemplate) :
    ∑ k : K, (G k).edgeFinset.card ≤ Fintype.card K * (Fintype.card V ^ 2 / 4) := by
  simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
    sum_natCard_edgeSet_le_of_four_le_card hK hG

end TopColoringTemplate

end KssvFourOrMoreColorBound

/-! ### 3. Extremal Constructions and Sharpness Witnesses -/

section Witnesses

/-- Extremal `3`-color family `(⊤, ⊤, ⊥)` on an arbitrary vertex type `V`: two complete graphs and
one edgeless graph. -/
@[expose] public def kssvThreeExtremalGraphs (V : Type*) : Fin 3 → SimpleGraph V
  | 0 => ⊤ | 1 => ⊤ | 2 => ⊥

@[simp, grind =] public lemma kssvThreeExtremalGraphs_zero (V : Type*) :
    kssvThreeExtremalGraphs V 0 = ⊤ := rfl

@[simp, grind =] public lemma kssvThreeExtremalGraphs_one (V : Type*) :
    kssvThreeExtremalGraphs V 1 = ⊤ := rfl

@[simp, grind =] public lemma kssvThreeExtremalGraphs_two (V : Type*) :
    kssvThreeExtremalGraphs V 2 = ⊥ := rfl

/-- Decidable adjacency for `kssvThreeExtremalGraphs V k` when `V` has decidable equality. -/
public instance instDecidableRelKssvThreeExtremalGraphs {V : Type*} [DecidableEq V] (k : Fin 3) :
    DecidableRel (kssvThreeExtremalGraphs V k).Adj :=
  match k with
  | 0 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph V).Adj)
  | 1 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph V).Adj)
  | 2 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph V).Adj)

/-- For every vertex type `V`, `ofGraphs (kssvThreeExtremalGraphs V)` is a Gallai template because
the third color graph is edgeless. -/
public theorem isGallaiTemplate_ofGraphs_kssvThreeExtremalGraphs (V : Type*) :
    (TopColoringTemplate.ofGraphs (kssvThreeExtremalGraphs V)).IsGallaiTemplate := by
  rw [TopColoringTemplate.isGallaiTemplate_ofGraphs_iff]
  intro _ _ _ _ _ _ k₁ k₂ k₃ h₁₂ h₂₃ h₃₁ ⟨ha₁, ha₂, ha₃⟩
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃ <;> simp_all [kssvThreeExtremalGraphs]

/-- On any finite vertex type `V`, `kssvThreeExtremalGraphs V` attains the three-color edge-sum
bound `2 * (Fintype.card V).choose 2` (`Nat.card` form). -/
public theorem sum_natCard_edgeSet_kssvThreeExtremalGraphs (V : Type*) [Fintype V] :
    ∑ k : Fin 3, Nat.card (kssvThreeExtremalGraphs V k).edgeSet =
      2 * (Fintype.card V).choose 2 := by
  classical
  have htop : Nat.card (⊤ : SimpleGraph V).edgeSet = (Fintype.card V).choose 2 := by
    have h1 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h1; exact h1
  have hbot : Nat.card (⊥ : SimpleGraph V).edgeSet = 0 := by simp
  rw [Fin.sum_univ_three, kssvThreeExtremalGraphs_zero, kssvThreeExtremalGraphs_one,
    kssvThreeExtremalGraphs_two, htop, hbot]; omega

/-- On any finite vertex type `V` with decidable equality, `kssvThreeExtremalGraphs V` attains the
three-color edge-sum bound `2 * (Fintype.card V).choose 2` (`edgeFinset` form). -/
public theorem sum_card_edgeFinset_kssvThreeExtremalGraphs (V : Type*)
    [Fintype V] [DecidableEq V] :
    ∑ k : Fin 3, (kssvThreeExtremalGraphs V k).edgeFinset.card =
      2 * (Fintype.card V).choose 2 := by
  simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
    sum_natCard_edgeSet_kssvThreeExtremalGraphs V

/-- Hypothesis-sharpness witness for `4 ≤ Fintype.card K`: on `V = Fin 5` with `K = Fin 3`,
`kssvThreeExtremalGraphs (Fin 5)` is rainbow-triangle-free and has `20` total edges, strictly
exceeding the Mantel-average expression `3 * (5 ^ 2 / 4) = 18`. -/
public theorem card_mul_sq_div_four_lt_sum_kssvThreeExtremalGraphs_fin5 :
    Fintype.card (Fin 3) * (Fintype.card (Fin 5) ^ 2 / 4) <
      ∑ k : Fin 3, (kssvThreeExtremalGraphs (Fin 5) k).edgeFinset.card := by
  rw [sum_card_edgeFinset_kssvThreeExtremalGraphs]; decide

/-- Extremal KSSV `3`-color family `(⊤, ⊤, ⊥)` specialized to `Fin 3`, attaining
`2 * (3 choose 2) = 6`. -/
public abbrev topFinThreeKssvGraphs : Fin 3 → SimpleGraph (Fin 3) :=
  kssvThreeExtremalGraphs (Fin 3)

/-- Sharpness witness (part 1): `ofGraphs topFinThreeKssvGraphs` is a Gallai template. -/
public theorem isGallaiTemplate_ofGraphs_topFinThreeKssvGraphs :
    (TopColoringTemplate.ofGraphs topFinThreeKssvGraphs).IsGallaiTemplate :=
  isGallaiTemplate_ofGraphs_kssvThreeExtremalGraphs (Fin 3)

/-- Sharpness witness (part 2): `topFinThreeKssvGraphs` attains the KSSV upper bound
`∑ k, |E(G k)| = 2 * (3 choose 2) = 6`. -/
public theorem sum_card_edgeFinset_topFinThreeKssvGraphs :
    ∑ k : Fin 3, (topFinThreeKssvGraphs k).edgeFinset.card =
      2 * (Fintype.card (Fin 3)).choose 2 :=
  sum_card_edgeFinset_kssvThreeExtremalGraphs (Fin 3)

/-- Small-order `3`-color family `(⊤, ⊤, ⊤)` on `Fin 2`, showing that `3 ≤ Fintype.card V` is
essential in `sum_card_edgeFinset_le_of_isGallaiTemplate_ofGraphs`. -/
public abbrev topFinTwoAllGraphs : Fin 3 → SimpleGraph (Fin 2) := fun _ ↦ ⊤

/-- Hypothesis-sharpness witness (part 1): on `Fin 2`, `ofGraphs topFinTwoAllGraphs` is vacuously
a Gallai template since `Fin 2` has no `3` pairwise distinct vertices. -/
public theorem isGallaiTemplate_ofGraphs_topFinTwoAllGraphs :
    (TopColoringTemplate.ofGraphs topFinTwoAllGraphs).IsGallaiTemplate := by
  rw [TopColoringTemplate.isGallaiTemplate_ofGraphs_iff]; intro u v w huv hvw hwu
  fin_cases u <;> fin_cases v <;> fin_cases w <;> contradiction

/-- Hypothesis-sharpness witness (part 2): on `Fin 2`, `∑ k, |E(G k)| = 3 > 2 = 2 * (2 choose 2)`,
refuting the KSSV `2 * (|V| choose 2)` bound when `3 ≤ Fintype.card V` is dropped. -/
public theorem two_mul_choose_two_lt_sum_card_edgeFinset_topFinTwoAllGraphs :
    2 * (Fintype.card (Fin 2)).choose 2 <
      ∑ k : Fin 3, (topFinTwoAllGraphs k).edgeFinset.card := by
  have hcard : ∀ k : Fin 3, (topFinTwoAllGraphs k).edgeFinset.card = 1 := fun _ ↦ by
    rw [card_edgeFinset_top_eq_card_choose_two]; decide
  simp_rw [hcard]; decide

/-- Replicating any triangle-free (`CliqueFree 3`) simple graph `A : SimpleGraph V` across all
colors `k : K` yields a rainbow-triangle-free complete-graph coloring template. -/
public theorem isGallaiTemplate_ofGraphs_const_of_cliqueFree {V K : Type*} [Fintype K]
    {A : SimpleGraph V} (hA : A.CliqueFree 3) :
    (TopColoringTemplate.ofGraphs (fun _ : K ↦ A)).IsGallaiTemplate := by
  classical
  rw [TopColoringTemplate.isGallaiTemplate_ofGraphs_iff]
  intro u v w huv hvw hwu _ _ _ _ _ _ ⟨ha₁, ha₂, ha₃⟩
  refine hA {u, v, w} ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [absurd rfl hxy, ha₁, ha₃.symm, ha₁.symm, absurd rfl hxy, ha₂,
      ha₃, ha₂.symm, absurd rfl hxy]
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
    simp [huv, hwu.symm]

/-- Replicating the balanced complete bipartite Turán graph `turanGraph n 2` across all colors
`k : K` yields a rainbow-triangle-free complete-graph coloring template for every `n : ℕ`. -/
public theorem isGallaiTemplate_ofGraphs_const_turanGraph_two {K : Type*} [Fintype K] (n : ℕ) :
    (TopColoringTemplate.ofGraphs (fun _ : K ↦ turanGraph n 2)).IsGallaiTemplate :=
  isGallaiTemplate_ofGraphs_const_of_cliqueFree (turanGraph_cliqueFree (by decide : 0 < 2))

/-- Tightness of `TopColoringTemplate.sum_natCard_edgeSet_le_of_four_le_card`: replicating
`turanGraph n 2` across all colors `k : K` achieves exact equality
`∑ _k : K, Nat.card (turanGraph n 2).edgeSet = Fintype.card K * (n ^ 2 / 4)` for every
`n : ℕ`. -/
public theorem sum_natCard_edgeSet_const_turanGraph_two (K : Type*) [Fintype K] (n : ℕ) :
    ∑ _k : K, Nat.card (turanGraph n 2).edgeSet = Fintype.card K * (n ^ 2 / 4) := by
  have hcard : Nat.card (turanGraph n 2).edgeSet = n ^ 2 / 4 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact SimpleGraph.turanNumber_two
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard]

/-- Tightness of `TopColoringTemplate.sum_card_edgeFinset_le_of_four_le_card`: replicating
`turanGraph n 2` across all colors `k : K` achieves exact equality
`∑ _k : K, (turanGraph n 2).edgeFinset.card = Fintype.card K * (n ^ 2 / 4)` for every
`n : ℕ`. -/
public theorem sum_card_edgeFinset_const_turanGraph_two (K : Type*) [Fintype K] (n : ℕ) :
    ∑ _k : K, (turanGraph n 2).edgeFinset.card = Fintype.card K * (n ^ 2 / 4) := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact congrArg (Fintype.card K * ·) SimpleGraph.turanNumber_two

end Witnesses

end SimpleGraph
