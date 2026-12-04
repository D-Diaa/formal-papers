/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TwistedTopologicalGraph.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Data.Sym.Sym2

/-!
# Complete Twisted and Convex Topological Graphs

This module establishes the crossing degree formulas, quartic crossing bijections,
Harborth–Mengersen uncrossed-edge characterizations, weak crossing isomorphism dichotomy, and
maximum crossing clique size for complete twisted and convex topological graphs on `Fin n`.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.topTwistedCrossingEdgeEquiv`: canonical bijection between crossings of
  `T_n` and `4`-element subsets of `Fin n`.
* `PaperLib.SimpleGraph.topConvexCrossingEdgeEquiv`: canonical bijection between crossings of
  `C_n` and `4`-element subsets of `Fin n`.
* `PaperLib.SimpleGraph.twistedUncrossedEdges`: finset of uncrossed edges of `K_n` in `T_n`.
* `PaperLib.SimpleGraph.convexUncrossedEdges`: finset of uncrossed edges of `K_n` in `C_n`.
* `PaperLib.SimpleGraph.twistedConvexFourIso`: graph automorphism of `K_4` swapping `2` and `3`,
  realizing a weak crossing isomorphism from `T_4` to `C_4`.
* `PaperLib.SimpleGraph.twistedRainbowMatchingEmb`: injective embedding `k ↦ s(k, n - 1 - k)`
  from `Fin (n / 2)` into `Sym2 (Fin n)`.
* `PaperLib.SimpleGraph.twistedRainbowMatching`: concentric rainbow matching `R_n` on `Fin n`.

## Main results

* `PaperLib.SimpleGraph.degree_top_twistedCrossing_of_lt`,
  `PaperLib.SimpleGraph.degree_top_convexCrossing_of_lt`: crossing degree formulas in `T_n` and
  `C_n`.
* `PaperLib.SimpleGraph.card_edgeFinset_top_twistedCrossing`,
  `PaperLib.SimpleGraph.card_edgeFinset_top_convexCrossing`: exact crossing count `n.choose 4` in
  `T_n` and `C_n`.
* `PaperLib.SimpleGraph.degree_top_twistedCrossing_eq_zero_iff`,
  `PaperLib.SimpleGraph.twistedUncrossedEdges_eq_of_four_le`,
  `PaperLib.SimpleGraph.card_twistedUncrossedEdges_of_four_le`: Harborth–Mengersen
  characterization and constant count `4` of uncrossed edges in `T_n` for `n ≥ 4`.
* `PaperLib.SimpleGraph.degree_top_convexCrossing_eq_zero_iff`,
  `PaperLib.SimpleGraph.convexUncrossedEdges_eq_of_three_le`,
  `PaperLib.SimpleGraph.card_convexUncrossedEdges_of_three_le`: characterization and count `n` of
  uncrossed edges in `C_n` for `n ≥ 3`.
* `PaperLib.SimpleGraph.isWeakCrossingIso_twistedConvexFourIso`,
  `PaperLib.SimpleGraph.isWeaklyCrossingIso_top_twisted_convex_four`,
  `PaperLib.SimpleGraph.not_isWeaklyCrossingIso_top_twisted_convex_of_five_le`,
  `PaperLib.SimpleGraph.not_isTwistedTopological_top_convexCrossing_of_five_le`: weak crossing
  isomorphism at `n = 4` and non-isomorphism for all `n ≥ 5`.
* `PaperLib.SimpleGraph.isClique_twistedRainbowMatching`,
  `PaperLib.SimpleGraph.card_le_div_two_of_isClique_top_twistedCrossing`: concentric rainbow
  matching `R_n` attains the maximum crossing clique size `n / 2` in `T_n`.

## References

* H. Harborth and I. Mengersen, *Edges without crossings in drawings of complete graphs*, Journal of
  Combinatorial Theory, Series B (1974), doi:10.1016/0095-8956(74)90035-5.
* B. Aronov, P. Erdős, W. Goddard, D. J. Kleitman, M. Klugerman, J. Pach, and L. J. Schulman,
  *Crossing families*, Combinatorica (1994), doi:10.1007/bf01215345.
* J. Pach and P. K. Agarwal, *Combinatorial Geometry*, John Wiley & Sons, 1995,
  doi:10.1002/9781118033203.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences, Springer, Berlin, 2004, doi:10.1007/978-3-540-38361-1.
* E. Ackerman, *On the Maximum Number of Edges in Topological Graphs with no Four Pairwise
  Crossing Edges*, Discrete & Computational Geometry (2009), doi:10.1007/s00454-009-9143-9.

## Tags

complete graph, twisted topological graph, convex crossing graph, crossing degree,
uncrossed edges, rainbow matching
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CrossingDegrees

private theorem mk_inf_sup {α : Type*} [LinearOrder α] (e : Sym2 α) : s(e.inf, e.sup) = e :=
  Sym2.sortEquiv.left_inv e

private theorem mem_top_edgeSet_iff_inf_lt_sup {α : Type*} [LinearOrder α] {e : Sym2 α} :
    e ∈ (⊤ : SimpleGraph α).edgeSet ↔ e.inf < e.sup := by
  conv_lhs => rw [← mk_inf_sup e]
  rw [mem_edgeSet, top_adj]
  exact (Sym2.inf_le_sup e).lt_iff_ne.symm

private theorem sym2_inf_mk_of_lt {α : Type*} [LinearOrder α] {a b : α} (h : a < b) :
    s(a, b).inf = a := by
  simp [inf_of_le_left h.le]

private theorem sym2_sup_mk_of_lt {α : Type*} [LinearOrder α] {a b : α} (h : a < b) :
    s(a, b).sup = b := by
  simp [sup_of_le_right h.le]

private theorem sym2_mk_eq_iff_of_lt {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a < b) (hcd : c < d) : s(a, b) = s(c, d) ↔ a = c ∧ b = d := by
  rw [← Sym2.inf_eq_inf_and_sup_eq_sup, sym2_inf_mk_of_lt hab, sym2_sup_mk_of_lt hab,
    sym2_inf_mk_of_lt hcd, sym2_sup_mk_of_lt hcd]

private theorem card_filter_prod_lt {α : Type*} [Fintype α] [LinearOrder α] (A B : Finset α)
    (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    (Finset.univ.filter (fun f : Sym2 α ↦ f.inf ∈ A ∧ f.sup ∈ B)).card = A.card * B.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun f ↦ (f.inf, f.sup)) (fun p ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter] at hf
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hf.2.1, hf.2.2⟩)
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨ha, hb⟩
    have hab : a < b := hlt a ha b hb
    rw [Finset.mem_coe, Finset.mem_filter, sym2_inf_mk_of_lt hab, sym2_sup_mk_of_lt hab]
    exact ⟨Finset.mem_univ _, ha, hb⟩
  · intro f _
    exact mk_inf_sup f
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    have hab : a < b := hlt a hp.1 b hp.2
    exact Prod.ext (sym2_inf_mk_of_lt hab) (sym2_sup_mk_of_lt hab)

private theorem card_filter_enclosed {α : Type*} [Fintype α] [LinearOrder α] (I : Finset α) :
    (Finset.univ.filter (fun f : Sym2 α ↦ f.inf ∈ I ∧ f.sup ∈ I ∧ f.inf < f.sup)).card =
      I.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 I]
  refine Finset.card_bij' (fun f _ ↦ f.toFinset)
    (fun s hs ↦
      let hs2 := (Finset.mem_powersetCard.mp hs).2
      s(s.orderEmbOfFin hs2 0, s.orderEmbOfFin hs2 1))
    ?_ ?_ ?_ ?_
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨_, hinf, hsup, hlt⟩
    have hnd : ¬ f.IsDiag := by rw [← mk_inf_sup f, Sym2.mk_isDiag_iff]; exact hlt.ne
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, Sym2.card_toFinset_of_not_isDiag f hnd⟩
    rw [Sym2.mem_toFinset, ← mk_inf_sup f, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hs2⟩
    have hlt : s.orderEmbOfFin hs2 0 < s.orderEmbOfFin hs2 1 :=
      (s.orderEmbOfFin hs2).strictMono (by decide)
    rw [Finset.mem_filter, sym2_inf_mk_of_lt hlt, sym2_sup_mk_of_lt hlt]
    exact ⟨Finset.mem_univ _, hsub (Finset.orderEmbOfFin_mem s hs2 0),
      hsub (Finset.orderEmbOfFin_mem s hs2 1), hlt⟩
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨_, _, _, hlt⟩
    have hs2 : f.toFinset.card = 2 := by
      apply Sym2.card_toFinset_of_not_isDiag
      rw [← mk_inf_sup f, Sym2.mk_isDiag_iff]; exact hlt.ne
    let g : Fin 2 → α := fun k ↦ if k = 0 then f.inf else f.sup
    have hg_mem : ∀ k, g k ∈ f.toFinset := by
      intro ⟨k, hk⟩
      rw [Sym2.mem_toFinset, ← mk_inf_sup f, Sym2.mem_iff]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
      · obtain rfl : k = 0 := by omega
        exact .inl rfl
      · exact .inr rfl
    have hg_mono : StrictMono g := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      change a < b at hab
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      exact hlt
    have huniq := Finset.orderEmbOfFin_unique hs2 hg_mem hg_mono
    have h0 : f.toFinset.orderEmbOfFin hs2 0 = f.inf := (congr_fun huniq 0).symm
    have h1 : f.toFinset.orderEmbOfFin hs2 1 = f.sup := (congr_fun huniq 1).symm
    dsimp only
    rw [h0, h1, mk_inf_sup]
  · intro s hs
    have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    change (s(s.orderEmbOfFin hs2 0, s.orderEmbOfFin hs2 1) : Sym2 α).toFinset = s
    rw [Sym2.toFinset_mk_eq]
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s hs2]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩], ?_⟩
    rintro ⟨⟨k, hk⟩, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := by omega
      exact .inl rfl
    · exact .inr rfl

/-- Crossing degree formula in the complete twisted crossing graph `T_n`: for `i < j` in `Fin n`,
the edge `s(i, j)` crosses `(j - i - 1).choose 2` enclosed edges and `i * (n - 1 - j)` enclosing
edges. -/
theorem degree_top_twistedCrossing_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (twistedCrossing (⊤ : SimpleGraph (Fin n))).degree s(i, j) =
      (j.val - i.val - 1).choose 2 + i.val * (n - 1 - j.val) := by
  rw [← card_neighborFinset_eq_degree]
  let E_in := Finset.univ.filter
    (fun f : Sym2 (Fin n) ↦ f.inf ∈ Finset.Ioo i j ∧ f.sup ∈ Finset.Ioo i j ∧ f.inf < f.sup)
  let E_out := Finset.univ.filter
    (fun f : Sym2 (Fin n) ↦ f.inf ∈ Finset.Iio i ∧ f.sup ∈ Finset.Ioi j)
  have hpart : (twistedCrossing (⊤ : SimpleGraph (Fin n))).neighborFinset s(i, j) =
      E_in ∪ E_out := by
    ext f
    have hlhs : f ∈ (twistedCrossing (⊤ : SimpleGraph (Fin n))).neighborFinset s(i, j) ↔
        f.inf < f.sup ∧ ((i < f.inf ∧ f.inf < f.sup ∧ f.sup < j) ∨
          (f.inf < i ∧ i < j ∧ j < f.sup)) := by
      rw [mem_neighborFinset, twistedCrossing_adj, mem_top_edgeSet_iff_inf_lt_sup,
        mem_top_edgeSet_iff_inf_lt_sup, PaperLib.Sym2.isNested_iff, sym2_inf_mk_of_lt hij,
        sym2_sup_mk_of_lt hij]
      exact ⟨fun ⟨_, hf, h⟩ ↦ ⟨hf, h⟩, fun ⟨hf, h⟩ ↦ ⟨hij, hf, h⟩⟩
    have hrhs : f ∈ E_in ∪ E_out ↔
        ((i < f.inf ∧ f.inf < j) ∧ (i < f.sup ∧ f.sup < j) ∧ f.inf < f.sup) ∨
          (f.inf < i ∧ j < f.sup) := by
      simp only [Finset.mem_union, E_in, E_out, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ioo, Finset.mem_Iio, Finset.mem_Ioi]
    rw [hlhs, hrhs]
    refine ⟨?_, ?_⟩
    · rintro ⟨hlt, ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩⟩
      · exact .inl ⟨⟨h1, hlt.trans h3⟩, ⟨h1.trans hlt, h3⟩, hlt⟩
      · exact .inr ⟨h1, h3⟩
    · rintro (⟨⟨h1, _⟩, ⟨_, h3⟩, hlt⟩ | ⟨h1, h3⟩)
      · exact ⟨hlt, .inl ⟨h1, hlt, h3⟩⟩
      · exact ⟨(h1.trans hij).trans h3, .inr ⟨h1, hij, h3⟩⟩
  have hdisj : Disjoint E_in E_out := by
    rw [Finset.disjoint_left]
    intro f hfin hfout
    simp only [E_in, E_out, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iio] at hfin hfout
    exact lt_asymm hfin.2.1.1 hfout.2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  rw [card_filter_enclosed (Finset.Ioo i j), Fin.card_Ioo,
    card_filter_prod_lt (Finset.Iio i) (Finset.Ioi j)
      (fun _ ha _ hb ↦ (Finset.mem_Iio.mp ha).trans (hij.trans (Finset.mem_Ioi.mp hb))),
    Fin.card_Iio, Fin.card_Ioi]

/-- Crossing degree formula in the complete convex crossing graph `C_n`: for `i < j` in `Fin n`,
the edge `s(i, j)` has crossing degree `(j - i - 1) * (n - 1 - j + i)`. -/
theorem degree_top_convexCrossing_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (convexCrossing (⊤ : SimpleGraph (Fin n))).degree s(i, j) =
      (j.val - i.val - 1) * (n - 1 - j.val + i.val) := by
  rw [← card_neighborFinset_eq_degree]
  let C₁ := Finset.univ.filter
    (fun f : Sym2 (Fin n) ↦ f.inf ∈ Finset.Ioo i j ∧ f.sup ∈ Finset.Ioi j)
  let C₂ := Finset.univ.filter
    (fun f : Sym2 (Fin n) ↦ f.inf ∈ Finset.Iio i ∧ f.sup ∈ Finset.Ioo i j)
  have hpart : (convexCrossing (⊤ : SimpleGraph (Fin n))).neighborFinset s(i, j) = C₁ ∪ C₂ := by
    ext f
    have hlhs : f ∈ (convexCrossing (⊤ : SimpleGraph (Fin n))).neighborFinset s(i, j) ↔
        f.inf < f.sup ∧ ((i < f.inf ∧ f.inf < j ∧ j < f.sup) ∨
          (f.inf < i ∧ i < f.sup ∧ f.sup < j)) := by
      rw [mem_neighborFinset, convexCrossing_adj, mem_top_edgeSet_iff_inf_lt_sup,
        mem_top_edgeSet_iff_inf_lt_sup, PaperLib.Sym2.isInterleaved_iff, sym2_inf_mk_of_lt hij,
        sym2_sup_mk_of_lt hij]
      exact ⟨fun ⟨_, hf, h⟩ ↦ ⟨hf, h⟩, fun ⟨hf, h⟩ ↦ ⟨hij, hf, h⟩⟩
    have hrhs : f ∈ C₁ ∪ C₂ ↔
        ((i < f.inf ∧ f.inf < j) ∧ j < f.sup) ∨
          (f.inf < i ∧ (i < f.sup ∧ f.sup < j)) := by
      simp only [Finset.mem_union, C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ioo, Finset.mem_Iio, Finset.mem_Ioi]
    rw [hlhs, hrhs]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
      · exact .inl ⟨⟨h1, h2⟩, h3⟩
      · exact .inr ⟨h1, ⟨h2, h3⟩⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, ⟨h2, h3⟩⟩)
      · exact ⟨h2.trans h3, .inl ⟨h1, h2, h3⟩⟩
      · exact ⟨h1.trans h2, .inr ⟨h1, h2, h3⟩⟩
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [C₁, C₂, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iio] at hf1 hf2
    exact lt_asymm hf1.2.1.1 hf2.2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  rw [card_filter_prod_lt (Finset.Ioo i j) (Finset.Ioi j)
      (fun _ ha _ hb ↦ (Finset.mem_Ioo.mp ha).2.trans (Finset.mem_Ioi.mp hb)),
    card_filter_prod_lt (Finset.Iio i) (Finset.Ioo i j)
      (fun _ ha _ hb ↦ (Finset.mem_Iio.mp ha).trans (Finset.mem_Ioo.mp hb).1),
    Fin.card_Ioo, Fin.card_Ioi, Fin.card_Iio, Nat.mul_comm i.val _, ← Nat.mul_add]

end CrossingDegrees

section QuarticCount

private theorem biUnion_toFinset_mk {α : Type*} [DecidableEq α] (e f : Sym2 α) :
    (s(e, f) : Sym2 (Sym2 α)).toFinset.biUnion Sym2.toFinset = e.toFinset ∪ f.toFinset := by
  rw [Sym2.toFinset_mk_eq, Finset.biUnion_insert, Finset.singleton_biUnion]

private theorem card_biUnion_toFinset_of_disjoint {α : Type*} [DecidableEq α] {e f : Sym2 α}
    (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) (hdisj : ∀ x : α, ¬ (x ∈ e ∧ x ∈ f)) :
    ((s(e, f) : Sym2 (Sym2 α)).toFinset.biUnion Sym2.toFinset).card = 4 := by
  rw [biUnion_toFinset_mk]
  have hd : Disjoint e.toFinset f.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxe hxf
    exact hdisj x ⟨Sym2.mem_toFinset.mp hxe, Sym2.mem_toFinset.mp hxf⟩
  rw [Finset.card_union_of_disjoint hd, Sym2.card_toFinset_of_not_isDiag e he,
    Sym2.card_toFinset_of_not_isDiag f hf]

private theorem biUnion_eq_quad_union {α : Type*} [LinearOrder α] (e f : Sym2 α) :
    (s(e, f) : Sym2 (Sym2 α)).toFinset.biUnion Sym2.toFinset =
      {e.inf, e.sup} ∪ {f.inf, f.sup} := by
  rw [biUnion_toFinset_mk]
  conv_lhs => rw [← mk_inf_sup e, ← mk_inf_sup f]
  rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq]

private theorem orderEmbOfFin_four_eq {α : Type*} [LinearOrder α] {Q : Finset α} (hQ : Q.card = 4)
    {a b c d : α} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hQa : a ∈ Q) (hQb : b ∈ Q) (hQc : c ∈ Q) (hQd : d ∈ Q) :
    Q.orderEmbOfFin hQ 0 = a ∧ Q.orderEmbOfFin hQ 1 = b ∧
      Q.orderEmbOfFin hQ 2 = c ∧ Q.orderEmbOfFin hQ 3 = d := by
  let g : Fin 4 → α := fun k ↦
    if k = 0 then a else if k = 1 then b else if k = 2 then c else d
  have hg_mem : ∀ k, g k ∈ Q := by
    intro ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k
    exacts [hQa, hQb, hQc, hQd, by omega]
  have hg_mono : StrictMono g := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    have hac : a < c := hab.trans hbc
    have had : a < d := hac.trans hcd
    have hbd : b < d := hbc.trans hcd
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
    all_goals try omega
    all_goals dsimp [g]
    exacts [hab, hac, had, hbc, hbd, hcd]
  have huniq := Finset.orderEmbOfFin_unique hQ hg_mem hg_mono
  exact ⟨(congr_fun huniq 0).symm, (congr_fun huniq 1).symm,
    (congr_fun huniq 2).symm, (congr_fun huniq 3).symm⟩

private theorem four_pair_union_eq {α : Type*} [LinearOrder α]
    {Q : Finset α} (hQ : Q.card = 4) (i₀ i₁ i₂ i₃ : Fin 4)
    (hall : ∀ k : Fin 4, k = i₀ ∨ k = i₁ ∨ k = i₂ ∨ k = i₃) :
    (s(Q.orderEmbOfFin hQ i₀, Q.orderEmbOfFin hQ i₁) : Sym2 α).toFinset ∪
      (s(Q.orderEmbOfFin hQ i₂, Q.orderEmbOfFin hQ i₃) : Sym2 α).toFinset = Q := by
  rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq]
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ Q hQ]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | (rfl | rfl))
    exacts [⟨i₀, rfl⟩, ⟨i₁, rfl⟩, ⟨i₂, rfl⟩, ⟨i₃, rfl⟩]
  · rintro ⟨k, rfl⟩
    rcases hall k with rfl | rfl | rfl | rfl
    exacts [.inl (.inl rfl), .inl (.inr rfl), .inr (.inl rfl), .inr (.inr rfl)]

private theorem card_subtype_finset_four (n : ℕ) :
    Fintype.card {Q : Finset (Fin n) // Q.card = 4} = n.choose 4 := by
  have heq : Fintype.card {Q : Finset (Fin n) // Q.card = 4} =
      ((Finset.univ : Finset (Fin n)).powersetCard 4).card := by
    refine Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard 4) ?_
    intro Q
    simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Canonical bijection between the crossing edges of the complete twisted crossing graph `T_n` on
`Fin n` and the `4`-element subsets of `Fin n`: a crossing `{e, f}` maps to the `4`-vertex union
`e ∪ f`, while a `4`-element subset `{a < b < c < d}` maps to the nested crossing
`{{a, d}, {b, c}}`. -/
@[expose]
def topTwistedCrossingEdgeEquiv (n : ℕ) :
    (twistedCrossing (⊤ : SimpleGraph (Fin n))).edgeSet ≃
      {Q : Finset (Fin n) // Q.card = 4} where
  toFun x := ⟨x.1.toFinset.biUnion Sym2.toFinset, by
    rcases x with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ e f =>
      rw [mem_edgeSet] at hz
      have hsc := isSimpleCrossing_twistedCrossing (⊤ : SimpleGraph (Fin n))
      exact card_biUnion_toFinset_of_disjoint
        (hsc.not_isDiag_left hz) (hsc.not_isDiag_right hz) (hsc.not_mem_and_mem hz)⟩
  invFun Q := ⟨s(s(Q.1.orderEmbOfFin Q.2 0, Q.1.orderEmbOfFin Q.2 3),
      s(Q.1.orderEmbOfFin Q.2 1, Q.1.orderEmbOfFin Q.2 2)), by
    set emb := Q.1.orderEmbOfFin Q.2
    have h01 : emb 0 < emb 1 := emb.strictMono (by decide)
    have h12 : emb 1 < emb 2 := emb.strictMono (by decide)
    have h23 : emb 2 < emb 3 := emb.strictMono (by decide)
    have h03 : emb 0 < emb 3 := (h01.trans h12).trans h23
    rw [mem_edgeSet, twistedCrossing_adj, mem_edgeSet, top_adj, mem_edgeSet, top_adj]
    exact ⟨h03.ne, h12.ne,
      (PaperLib.Sym2.isNested_mk_iff_of_lt h03 h12).mpr (.inl ⟨h01, h23⟩)⟩⟩
  left_inv := by
    rintro ⟨z, hz⟩
    apply Subtype.ext
    induction z using Sym2.ind with
    | _ e f =>
      rw [mem_edgeSet] at hz
      have hsc := isSimpleCrossing_twistedCrossing (⊤ : SimpleGraph (Fin n))
      have hQ : ((s(e, f) : Sym2 (Sym2 (Fin n))).toFinset.biUnion Sym2.toFinset).card = 4 :=
        card_biUnion_toFinset_of_disjoint
          (hsc.not_isDiag_left hz) (hsc.not_isDiag_right hz) (hsc.not_mem_and_mem hz)
      have hQeq := biUnion_eq_quad_union e f
      have hnest := (twistedCrossing_adj _ e f).mp hz |>.2.2
      rw [PaperLib.Sym2.isNested_iff] at hnest
      dsimp only
      rcases hnest with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨h0, h1', h2', h3'⟩ := orderEmbOfFin_four_eq hQ h1 h2 h3
          (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq])
        rw [h0, h1', h2', h3', mk_inf_sup, mk_inf_sup]
      · obtain ⟨h0, h1', h2', h3'⟩ := orderEmbOfFin_four_eq hQ h1 h2 h3
          (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq])
        rw [h0, h1', h2', h3', mk_inf_sup, mk_inf_sup, Sym2.eq_swap]
  right_inv := by
    rintro ⟨Q, hQ⟩
    apply Subtype.ext
    dsimp only
    rw [biUnion_toFinset_mk]
    refine four_pair_union_eq hQ 0 3 1 2 ?_
    intro ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k
    exacts [.inl rfl, .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)), .inr (.inl rfl), by omega]

/-- Forward action of `PaperLib.SimpleGraph.topTwistedCrossingEdgeEquiv` taking a crossing to its
`4`-vertex union. -/
@[simp, grind =]
theorem topTwistedCrossingEdgeEquiv_apply (n : ℕ)
    (x : (twistedCrossing (⊤ : SimpleGraph (Fin n))).edgeSet) :
    (topTwistedCrossingEdgeEquiv n x : Finset (Fin n)) = x.1.toFinset.biUnion Sym2.toFinset := by
  rfl

/-- Inverse action of `PaperLib.SimpleGraph.topTwistedCrossingEdgeEquiv` sending a `4`-element
subset to its unique nested crossing pair. -/
@[simp, grind =]
theorem topTwistedCrossingEdgeEquiv_symm_apply (n : ℕ)
    (Q : {Q : Finset (Fin n) // Q.card = 4}) :
    ((topTwistedCrossingEdgeEquiv n).symm Q : Sym2 (Sym2 (Fin n))) =
      s(s(Q.1.orderEmbOfFin Q.2 0, Q.1.orderEmbOfFin Q.2 3),
        s(Q.1.orderEmbOfFin Q.2 1, Q.1.orderEmbOfFin Q.2 2)) :=
  rfl

/-- The complete twisted crossing graph `T_n` on `Fin n` has exactly `n.choose 4` crossings. -/
@[simp]
theorem card_edgeFinset_top_twistedCrossing (n : ℕ) :
    (twistedCrossing (⊤ : SimpleGraph (Fin n))).edgeFinset.card = n.choose 4 := by
  rw [edgeFinset_card, Fintype.card_congr (topTwistedCrossingEdgeEquiv n),
    card_subtype_finset_four]

/-- Canonical bijection between the crossing edges of the complete convex crossing graph `C_n` on
`Fin n` and the `4`-element subsets of `Fin n`: a crossing `{e, f}` maps to the `4`-vertex union
`e ∪ f`, while a `4`-element subset `{a < b < c < d}` maps to the interleaved crossing
`{{a, c}, {b, d}}`. -/
@[expose]
def topConvexCrossingEdgeEquiv (n : ℕ) :
    (convexCrossing (⊤ : SimpleGraph (Fin n))).edgeSet ≃
      {Q : Finset (Fin n) // Q.card = 4} where
  toFun x := ⟨x.1.toFinset.biUnion Sym2.toFinset, by
    rcases x with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ e f =>
      rw [mem_edgeSet] at hz
      have hsc := isSimpleCrossing_convexCrossing (⊤ : SimpleGraph (Fin n))
      exact card_biUnion_toFinset_of_disjoint
        (hsc.not_isDiag_left hz) (hsc.not_isDiag_right hz) (hsc.not_mem_and_mem hz)⟩
  invFun Q := ⟨s(s(Q.1.orderEmbOfFin Q.2 0, Q.1.orderEmbOfFin Q.2 2),
      s(Q.1.orderEmbOfFin Q.2 1, Q.1.orderEmbOfFin Q.2 3)), by
    set emb := Q.1.orderEmbOfFin Q.2
    have h01 : emb 0 < emb 1 := emb.strictMono (by decide)
    have h12 : emb 1 < emb 2 := emb.strictMono (by decide)
    have h23 : emb 2 < emb 3 := emb.strictMono (by decide)
    have h02 : emb 0 < emb 2 := h01.trans h12
    have h13 : emb 1 < emb 3 := h12.trans h23
    rw [mem_edgeSet, convexCrossing_adj, mem_edgeSet, top_adj, mem_edgeSet, top_adj]
    exact ⟨h02.ne, h13.ne,
      (PaperLib.Sym2.isInterleaved_mk_iff_of_lt h02 h13).mpr (.inl ⟨h01, h12, h23⟩)⟩⟩
  left_inv := by
    rintro ⟨z, hz⟩
    apply Subtype.ext
    induction z using Sym2.ind with
    | _ e f =>
      rw [mem_edgeSet] at hz
      have hsc := isSimpleCrossing_convexCrossing (⊤ : SimpleGraph (Fin n))
      have hQ : ((s(e, f) : Sym2 (Sym2 (Fin n))).toFinset.biUnion Sym2.toFinset).card = 4 :=
        card_biUnion_toFinset_of_disjoint
          (hsc.not_isDiag_left hz) (hsc.not_isDiag_right hz) (hsc.not_mem_and_mem hz)
      have hQeq := biUnion_eq_quad_union e f
      have hint := (convexCrossing_adj _ e f).mp hz |>.2.2
      rw [PaperLib.Sym2.isInterleaved_iff] at hint
      dsimp only
      rcases hint with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨h0, h1', h2', h3'⟩ := orderEmbOfFin_four_eq hQ h1 h2 h3
          (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq])
        rw [h0, h1', h2', h3', mk_inf_sup, mk_inf_sup]
      · obtain ⟨h0, h1', h2', h3'⟩ := orderEmbOfFin_four_eq hQ h1 h2 h3
          (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq]) (by simp [hQeq])
        rw [h0, h1', h2', h3', mk_inf_sup, mk_inf_sup, Sym2.eq_swap]
  right_inv := by
    rintro ⟨Q, hQ⟩
    apply Subtype.ext
    dsimp only
    rw [biUnion_toFinset_mk]
    refine four_pair_union_eq hQ 0 2 1 3 ?_
    intro ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k
    exacts [.inl rfl, .inr (.inr (.inl rfl)), .inr (.inl rfl), .inr (.inr (.inr rfl)), by omega]

/-- Forward action of `PaperLib.SimpleGraph.topConvexCrossingEdgeEquiv` taking a crossing to its
`4`-vertex union. -/
@[simp, grind =]
theorem topConvexCrossingEdgeEquiv_apply (n : ℕ)
    (x : (convexCrossing (⊤ : SimpleGraph (Fin n))).edgeSet) :
    (topConvexCrossingEdgeEquiv n x : Finset (Fin n)) = x.1.toFinset.biUnion Sym2.toFinset := by
  rfl

/-- Inverse action of `PaperLib.SimpleGraph.topConvexCrossingEdgeEquiv` sending a `4`-element subset
to its unique interleaved crossing pair. -/
@[simp, grind =]
theorem topConvexCrossingEdgeEquiv_symm_apply (n : ℕ)
    (Q : {Q : Finset (Fin n) // Q.card = 4}) :
    ((topConvexCrossingEdgeEquiv n).symm Q : Sym2 (Sym2 (Fin n))) =
      s(s(Q.1.orderEmbOfFin Q.2 0, Q.1.orderEmbOfFin Q.2 2),
        s(Q.1.orderEmbOfFin Q.2 1, Q.1.orderEmbOfFin Q.2 3)) :=
  rfl

/-- The complete convex crossing graph `C_n` on `Fin n` has exactly `n.choose 4` crossings. -/
@[simp]
theorem card_edgeFinset_top_convexCrossing (n : ℕ) :
    (convexCrossing (⊤ : SimpleGraph (Fin n))).edgeFinset.card = n.choose 4 := by
  rw [edgeFinset_card, Fintype.card_congr (topConvexCrossingEdgeEquiv n),
    card_subtype_finset_four]

end QuarticCount

section UncrossedEdges

/-- The finset of uncrossed edges of `K_n` in the complete twisted crossing graph `T_n` on
`Fin n`. -/
@[expose]
def twistedUncrossedEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset.filter
    (fun e ↦ (twistedCrossing (⊤ : SimpleGraph (Fin n))).degree e = 0)

/-- Definitional equality for `PaperLib.SimpleGraph.twistedUncrossedEdges`. -/
theorem twistedUncrossedEdges_def (n : ℕ) :
    twistedUncrossedEdges n =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.filter
        (fun e ↦ (twistedCrossing (⊤ : SimpleGraph (Fin n))).degree e = 0) :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.twistedUncrossedEdges`. -/
@[simp, grind =]
theorem mem_twistedUncrossedEdges {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ twistedUncrossedEdges n ↔
      e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ∧
        (twistedCrossing (⊤ : SimpleGraph (Fin n))).degree e = 0 := by
  rw [twistedUncrossedEdges_def, Finset.mem_filter, mem_edgeFinset]

/-- Harborth–Mengersen characterization of uncrossed edges in `T_n`: an edge `s(i, j)` with `i < j`
has twisted crossing degree `0` if and only if `j - i ≤ 2` and `i = 0 ∨ j = n - 1`. -/
theorem degree_top_twistedCrossing_eq_zero_iff {n : ℕ} {i j : Fin n} (hij : i < j) :
    (twistedCrossing (⊤ : SimpleGraph (Fin n))).degree s(i, j) = 0 ↔
      j.val - i.val ≤ 2 ∧ (i.val = 0 ∨ j.val = n - 1) := by
  rw [degree_top_twistedCrossing_of_lt hij, Nat.add_eq_zero_iff, Nat.choose_eq_zero_iff,
    Nat.mul_eq_zero]
  have : i.val < j.val := hij
  have : j.val < n := j.2
  omega

/-- Explicit enumeration of the `4` uncrossed edges of `K_n` in `T_n` for `n ≥ 4`. -/
theorem twistedUncrossedEdges_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    twistedUncrossedEdges n =
      {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨0, by omega⟩, ⟨2, by omega⟩),
        s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩), s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)} := by
  have hlt01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp
  have hlt02 : (⟨0, by omega⟩ : Fin n) < ⟨2, by omega⟩ := by simp
  have hlt31 : (⟨n - 3, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by simp; omega
  have hlt21 : (⟨n - 2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by simp; omega
  ext e
  rw [mem_twistedUncrossedEdges]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨he, hdeg⟩
    have hlt : e.inf < e.sup := mem_top_edgeSet_iff_inf_lt_sup.mp he
    rw [← mk_inf_sup e] at hdeg ⊢
    rw [degree_top_twistedCrossing_eq_zero_iff hlt] at hdeg
    rcases hdeg with ⟨hdiff, hi0 | hjn⟩
    · have hjv : e.sup.val = 1 ∨ e.sup.val = 2 := by
        have : e.inf.val < e.sup.val := hlt
        omega
      rcases hjv with hj1 | hj2
      · exact .inl ((sym2_mk_eq_iff_of_lt hlt hlt01).mpr ⟨Fin.ext hi0, Fin.ext hj1⟩)
      · exact .inr (.inl ((sym2_mk_eq_iff_of_lt hlt hlt02).mpr ⟨Fin.ext hi0, Fin.ext hj2⟩))
    · have hiv : e.inf.val = n - 3 ∨ e.inf.val = n - 2 := by
        have : e.inf.val < e.sup.val := hlt
        omega
      rcases hiv with hi3 | hi2
      · exact .inr (.inr (.inl ((sym2_mk_eq_iff_of_lt hlt hlt31).mpr ⟨Fin.ext hi3, Fin.ext hjn⟩)))
      · exact .inr (.inr (.inr ((sym2_mk_eq_iff_of_lt hlt hlt21).mpr ⟨Fin.ext hi2, Fin.ext hjn⟩)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨hlt01.ne, (degree_top_twistedCrossing_eq_zero_iff hlt01).mpr ⟨by simp, .inl rfl⟩⟩
    · exact ⟨hlt02.ne, (degree_top_twistedCrossing_eq_zero_iff hlt02).mpr ⟨by simp, .inl rfl⟩⟩
    · exact ⟨hlt31.ne,
        (degree_top_twistedCrossing_eq_zero_iff hlt31).mpr ⟨by simp; omega, .inr rfl⟩⟩
    · exact ⟨hlt21.ne,
        (degree_top_twistedCrossing_eq_zero_iff hlt21).mpr ⟨by simp; omega, .inr rfl⟩⟩

/-- For every `n ≥ 4`, the complete twisted crossing graph `T_n` has exactly `4` uncrossed
edges. -/
theorem card_twistedUncrossedEdges_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (twistedUncrossedEdges n).card = 4 := by
  rw [twistedUncrossedEdges_eq_of_four_le hn]
  have hlt01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp
  have hlt02 : (⟨0, by omega⟩ : Fin n) < ⟨2, by omega⟩ := by simp
  have hlt31 : (⟨n - 3, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by simp; omega
  have hlt21 : (⟨n - 2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by simp; omega
  have hne : ∀ {a b c d : Fin n}, a < b → c < d → (a.val ≠ c.val ∨ b.val ≠ d.val) →
      (s(a, b) : Sym2 (Fin n)) ≠ s(c, d) := fun hab hcd h eq ↦ by
    rcases (sym2_mk_eq_iff_of_lt hab hcd).mp eq with ⟨rfl, rfl⟩
    rcases h with h1 | h2 <;> exact False.elim (by trivial)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr (hne hlt31 hlt21 (.inl (by dsimp; omega)))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne hlt02 hlt31 (.inl (by dsimp; omega)), hne hlt02 hlt21 (.inl (by dsimp; omega))⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne hlt01 hlt02 (.inr (by dsimp; omega)), hne hlt01 hlt31 (.inl (by dsimp; omega)),
      hne hlt01 hlt21 (.inl (by dsimp; omega))⟩

/-- The finset of uncrossed edges of `K_n` in the complete convex crossing graph `C_n` on
`Fin n`. -/
@[expose]
def convexUncrossedEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset.filter
    (fun e ↦ (convexCrossing (⊤ : SimpleGraph (Fin n))).degree e = 0)

/-- Definitional equality for `PaperLib.SimpleGraph.convexUncrossedEdges`. -/
theorem convexUncrossedEdges_def (n : ℕ) :
    convexUncrossedEdges n =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.filter
        (fun e ↦ (convexCrossing (⊤ : SimpleGraph (Fin n))).degree e = 0) :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.convexUncrossedEdges`. -/
@[simp, grind =]
theorem mem_convexUncrossedEdges {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ convexUncrossedEdges n ↔
      e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ∧
        (convexCrossing (⊤ : SimpleGraph (Fin n))).degree e = 0 := by
  rw [convexUncrossedEdges_def, Finset.mem_filter, mem_edgeFinset]

/-- Characterization of uncrossed edges in `C_n`: for `i < j` in `Fin n`, the edge `s(i, j)` has
convex crossing degree `0` if and only if `j = i + 1` or `(i = 0 ∧ j = n - 1)`. -/
theorem degree_top_convexCrossing_eq_zero_iff {n : ℕ} {i j : Fin n} (hij : i < j) :
    (convexCrossing (⊤ : SimpleGraph (Fin n))).degree s(i, j) = 0 ↔
      j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = n - 1) := by
  rw [degree_top_convexCrossing_of_lt hij, Nat.mul_eq_zero]
  have : i.val < j.val := hij
  have : j.val < n := j.2
  omega

/-- For `3 ≤ n`, the uncrossed edges of `K_n` in the convex crossing graph `C_n` consist
precisely of the wrap-around edge `{0, n - 1}` together with the `n - 1` consecutive edges
`{i, i + 1}` (`0 ≤ i ≤ n - 2`). -/
theorem convexUncrossedEdges_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    convexUncrossedEdges n =
      insert s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)
        ((Finset.univ : Finset (Fin (n - 1))).image
          fun i ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)) := by
  have hltw : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hltc : ∀ i : Fin (n - 1), (⟨i.val, by omega⟩ : Fin n) < ⟨i.val + 1, by omega⟩ :=
    fun i ↦ Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  ext e
  rw [mem_convexUncrossedEdges, Finset.mem_insert, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨he, hdeg⟩
    have hlt : e.inf < e.sup := mem_top_edgeSet_iff_inf_lt_sup.mp he
    rw [← mk_inf_sup e] at hdeg ⊢
    rcases (degree_top_convexCrossing_eq_zero_iff hlt).mp hdeg with hconsec | ⟨hi0, hjn⟩
    · have hi : e.inf.val < n - 1 := by have := e.sup.2; omega
      exact .inr ⟨⟨e.inf.val, hi⟩,
        (sym2_mk_eq_iff_of_lt (hltc ⟨e.inf.val, hi⟩) hlt).mpr ⟨rfl, Fin.ext hconsec.symm⟩⟩
    · exact .inl ((sym2_mk_eq_iff_of_lt hlt hltw).mpr ⟨Fin.ext hi0, Fin.ext hjn⟩)
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨hltw.ne, (degree_top_convexCrossing_eq_zero_iff hltw).mpr (.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨(hltc i).ne, (degree_top_convexCrossing_eq_zero_iff (hltc i)).mpr (.inl rfl)⟩

/-- For every `n ≥ 3`, the complete convex crossing graph `C_n` has exactly `n` uncrossed edges
(the `n - 1` consecutive polygon edges `{i, i + 1}` together with `{0, n - 1}`). -/
theorem card_convexUncrossedEdges_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (convexUncrossedEdges n).card = n := by
  have hltw : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hltc : ∀ i : Fin (n - 1), (⟨i.val, by omega⟩ : Fin n) < ⟨i.val + 1, by omega⟩ :=
    fun i ↦ Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  rw [convexUncrossedEdges_eq_of_three_le hn, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  · omega
  · intro i j hij
    have h1 := ((sym2_mk_eq_iff_of_lt (hltc i) (hltc j)).mp hij).1
    exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h1)
  · rw [Finset.mem_image]
    rintro ⟨i, _, hiw⟩
    rcases (sym2_mk_eq_iff_of_lt (hltc i) hltw).mp hiw with ⟨hi0, hin⟩
    have hv0 := congr_arg Fin.val hi0
    have hvn := congr_arg Fin.val hin
    dsimp at hv0 hvn
    omega

end UncrossedEdges

section TwistedVsConvexIso

/-- The graph automorphism of `K_4` swapping vertices `2` and `3`, realizing a weak crossing
isomorphism between the complete twisted crossing graph `T_4` and the complete convex crossing
graph `C_4`. -/
@[expose]
def twistedConvexFourIso : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)) :=
  _root_.SimpleGraph.Iso.completeGraph (Equiv.swap (2 : Fin 4) 3)

/-- Definitional equality for `PaperLib.SimpleGraph.twistedConvexFourIso`. -/
theorem twistedConvexFourIso_def :
    twistedConvexFourIso = _root_.SimpleGraph.Iso.completeGraph (Equiv.swap (2 : Fin 4) 3) :=
  rfl

/-- Vertex evaluation of `PaperLib.SimpleGraph.twistedConvexFourIso`. -/
@[simp, grind =]
theorem twistedConvexFourIso_apply (x : Fin 4) :
    twistedConvexFourIso x = Equiv.swap (2 : Fin 4) 3 x :=
  rfl

/-- `PaperLib.SimpleGraph.twistedConvexFourIso` is an involution. -/
@[simp, grind =]
theorem twistedConvexFourIso_symm :
    twistedConvexFourIso.symm = twistedConvexFourIso := by
  ext ⟨x, hx⟩
  rcases x with _ | _ | _ | _ | x <;> [rfl; rfl; rfl; rfl; omega]

/-- `PaperLib.SimpleGraph.twistedConvexFourIso` is a weak crossing isomorphism from `T_4` to
`C_4`. -/
theorem isWeakCrossingIso_twistedConvexFourIso :
    Iso.IsWeakCrossingIso twistedConvexFourIso
      (twistedCrossing (⊤ : SimpleGraph (Fin 4)))
      (convexCrossing (⊤ : SimpleGraph (Fin 4))) := by
  rw [Iso.isWeakCrossingIso_iff]
  decide

/-- At `n = 4`, `(K_4, T_4)` and `(K_4, C_4)` are weakly crossing-isomorphic. -/
theorem isWeaklyCrossingIso_top_twisted_convex_four :
    IsWeaklyCrossingIso
      (⊤ : SimpleGraph (Fin 4)) (twistedCrossing (⊤ : SimpleGraph (Fin 4)))
      (⊤ : SimpleGraph (Fin 4)) (convexCrossing (⊤ : SimpleGraph (Fin 4))) :=
  isWeaklyCrossingIso_iff.mpr ⟨twistedConvexFourIso, isWeakCrossingIso_twistedConvexFourIso⟩

/-- For every `n ≥ 5`, `(K_n, T_n)` and `(K_n, C_n)` are not weakly crossing-isomorphic, separated
by their counts `4` vs `n` of uncrossed edges. -/
theorem not_isWeaklyCrossingIso_top_twisted_convex_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsWeaklyCrossingIso
      (⊤ : SimpleGraph (Fin n)) (twistedCrossing (⊤ : SimpleGraph (Fin n)))
      (⊤ : SimpleGraph (Fin n)) (convexCrossing (⊤ : SimpleGraph (Fin n))) := by
  intro h
  rw [isWeaklyCrossingIso_iff] at h
  rcases h with ⟨φ, hφ⟩
  have hcard : (twistedUncrossedEdges n).card = (convexUncrossedEdges n).card := by
    refine Finset.card_equiv (Sym2.equivCongr φ.toEquiv) ?_
    intro e
    rw [mem_twistedUncrossedEdges, mem_convexUncrossedEdges, Sym2.equivCongr_apply]
    have hmem : e.map φ.toEquiv ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ↔
        e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet :=
      φ.map_mem_edgeSet_iff
    have hdeg0 := hφ.crossingIso.degree_eq e
    rw [Iso.IsWeakCrossingIso.crossingIso_apply] at hdeg0
    have hdeg : (convexCrossing (⊤ : SimpleGraph (Fin n))).degree (e.map φ.toEquiv) =
        (twistedCrossing (⊤ : SimpleGraph (Fin n))).degree e := hdeg0
    rw [hmem, hdeg]
  rw [card_twistedUncrossedEdges_of_four_le (by omega),
    card_convexUncrossedEdges_of_three_le (by omega)] at hcard
  omega

/-- For every `n ≥ 5`, the complete convex topological graph `(K_n, C_n)` is not a twisted
topological graph under any linear order on `Fin n`. -/
theorem not_isTwistedTopological_top_convexCrossing_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsTwistedTopological (⊤ : SimpleGraph (Fin n))
      (convexCrossing (⊤ : SimpleGraph (Fin n))) := by
  intro h
  have hconv : convexCrossing (⊤ : SimpleGraph (Fin n)) =
      @convexCrossing (Fin n) Fin.instLinearOrder ⊤ := rfl
  have htwist : twistedCrossing (⊤ : SimpleGraph (Fin n)) =
      @twistedCrossing (Fin n) Fin.instLinearOrder ⊤ := rfl
  rw [hconv, isTwistedTopological_iff] at h
  rcases h with ⟨inst, hC⟩
  let σ : @OrderIso (Fin n) (Fin n) Fin.instLinearOrder.toLE inst.toLE :=
    @Fintype.orderIsoFinOfCardEq (Fin n) inst _ n (Fintype.card_fin n)
  let φ : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin n)) :=
    _root_.SimpleGraph.Iso.completeGraph σ.toEquiv
  have hmono : @StrictMono (Fin n) (Fin n) Fin.instLinearOrder.toPreorder inst.toPreorder σ := by
    intro i j hij
    rw [@lt_iff_le_not_ge (Fin n) inst.toPreorder]
    exact ⟨σ.map_rel_iff.mpr hij.le, fun hji ↦ hij.not_ge (σ.map_rel_iff.mp hji)⟩
  have hcomapG : (⊤ : SimpleGraph (Fin n)).comap σ = (⊤ : SimpleGraph (Fin n)) := by
    ext u v
    rw [comap_adj, top_adj, top_adj]
    exact σ.toEquiv.injective.ne_iff
  have hcomapC :=
    @comap_twistedCrossing_of_strictMono (Fin n) Fin.instLinearOrder (Fin n) inst ⊤ σ hmono
  have hcomapC' :
      @twistedCrossing (Fin n) Fin.instLinearOrder ⊤ =
        _root_.SimpleGraph.comap (Sym2.map σ) (@twistedCrossing (Fin n) inst ⊤) := by
    rw [← hcomapC, hcomapG]
  have hweak : Iso.IsWeakCrossingIso φ
      (@twistedCrossing (Fin n) Fin.instLinearOrder ⊤)
      (@convexCrossing (Fin n) Fin.instLinearOrder ⊤) := by
    rw [Iso.isWeakCrossingIso_iff, hC, hcomapC']
    intro e f
    rfl
  refine not_isWeaklyCrossingIso_top_twisted_convex_of_five_le hn ?_
  rw [hconv, htwist, isWeaklyCrossingIso_iff]
  exact ⟨φ, hweak⟩

end TwistedVsConvexIso

section RainbowClique

/-- Injective embedding sending `k : Fin (n / 2)` to the concentric rainbow edge
`s(k, n - 1 - k)` of `K_n`. -/
@[expose]
def twistedRainbowMatchingEmb (n : ℕ) : Fin (n / 2) ↪ Sym2 (Fin n) where
  toFun k := s(⟨k.val, by omega⟩, ⟨n - 1 - k.val, by omega⟩)
  inj' := by
    intro a b hab
    dsimp at hab
    have hlta : (⟨a.val, by omega⟩ : Fin n) < ⟨n - 1 - a.val, by omega⟩ := by simp; omega
    have hltb : (⟨b.val, by omega⟩ : Fin n) < ⟨n - 1 - b.val, by omega⟩ := by simp; omega
    have h1 := ((sym2_mk_eq_iff_of_lt hlta hltb).mp hab).1
    exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h1)

/-- Evaluation of `PaperLib.SimpleGraph.twistedRainbowMatchingEmb` on `k : Fin (n / 2)`. -/
@[simp, grind =]
theorem twistedRainbowMatchingEmb_apply (n : ℕ) (k : Fin (n / 2)) :
    twistedRainbowMatchingEmb n k = s(⟨k.val, by omega⟩, ⟨n - 1 - k.val, by omega⟩) :=
  rfl

/-- The concentric rainbow matching `R_n` on `Fin n`, pairing `k` with `n - 1 - k` for
`0 ≤ k < n / 2`. -/
@[expose]
def twistedRainbowMatching (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin (n / 2))).map (twistedRainbowMatchingEmb n)

/-- Definitional equality for `PaperLib.SimpleGraph.twistedRainbowMatching`. -/
theorem twistedRainbowMatching_def (n : ℕ) :
    twistedRainbowMatching n =
      (Finset.univ : Finset (Fin (n / 2))).map (twistedRainbowMatchingEmb n) :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.twistedRainbowMatching`. -/
@[simp, grind =]
theorem mem_twistedRainbowMatching {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ twistedRainbowMatching n ↔
      ∃ k : Fin (n / 2), s(⟨k.val, by omega⟩, ⟨n - 1 - k.val, by omega⟩) = e := by
  simp [twistedRainbowMatching_def]

/-- The concentric rainbow matching `R_n` has cardinality `n / 2`. -/
@[simp]
theorem card_twistedRainbowMatching (n : ℕ) :
    (twistedRainbowMatching n).card = n / 2 := by
  rw [twistedRainbowMatching_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every pair in `PaperLib.SimpleGraph.twistedRainbowMatching` is an edge of `K_n`. -/
theorem twistedRainbowMatching_subset_edgeSet (n : ℕ) :
    (↑(twistedRainbowMatching n) : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := by
  intro e he
  rcases mem_twistedRainbowMatching.mp (Finset.mem_coe.mp he) with ⟨k, rfl⟩
  rw [mem_edgeSet, top_adj]
  intro h
  have hv := congr_arg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega

/-- The concentric rainbow matching `R_n` is a clique in the complete twisted crossing graph
`T_n`. -/
theorem isClique_twistedRainbowMatching (n : ℕ) :
    (twistedCrossing (⊤ : SimpleGraph (Fin n))).IsClique
      (↑(twistedRainbowMatching n) : Set (Sym2 (Fin n))) := by
  intro e he f hf hef
  have heE := twistedRainbowMatching_subset_edgeSet n he
  have hfE := twistedRainbowMatching_subset_edgeSet n hf
  rw [Finset.mem_coe, mem_twistedRainbowMatching] at he hf
  rcases he with ⟨a, rfl⟩
  rcases hf with ⟨b, rfl⟩
  have hab : a.val ≠ b.val := fun h ↦ hef (by rw [Fin.ext h])
  have hlta : (⟨a.val, by omega⟩ : Fin n) < ⟨n - 1 - a.val, by omega⟩ := by simp; omega
  have hltb : (⟨b.val, by omega⟩ : Fin n) < ⟨n - 1 - b.val, by omega⟩ := by simp; omega
  rw [twistedCrossing_adj]
  refine ⟨heE, hfE, (PaperLib.Sym2.isNested_mk_iff_of_lt hlta hltb).mpr ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact .inl ⟨hlt, by simp; omega⟩
  · exact .inr ⟨hgt, by simp; omega⟩

/-- Every clique of pairwise-crossing edges of `K_n` in `T_n` has cardinality at most `n / 2`. -/
theorem card_le_div_two_of_isClique_top_twistedCrossing {n : ℕ} {S : Finset (Sym2 (Fin n))}
    (hS : (↑S : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet)
    (hcl : (twistedCrossing (⊤ : SimpleGraph (Fin n))).IsClique (↑S : Set (Sym2 (Fin n)))) :
    S.card ≤ n / 2 := by
  have h2 :=
    (isSimpleCrossing_twistedCrossing (⊤ : SimpleGraph (Fin n))).two_mul_card_le_of_isClique hS hcl
  rw [Fintype.card_fin] at h2; omega

end RainbowClique

end PaperLib.SimpleGraph
