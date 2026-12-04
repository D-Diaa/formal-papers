/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import PaperLib.Combinatorics.SimpleGraph.DoubleCover
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Triangle-Free Twin-Free Minimal Maximal Independent Set Conjecture

This module defines the open conjecture of Cambie and Wagner (2024) on the minimum number of
inclusion-maximal independent sets in connected twin-free triangle-free graphs of order `n ≥ 2`,
establishes its universe-polymorphic elimination and equivalence across finite vertex types,
proves its conditional consequence for general (possibly disconnected) twin-free triangle-free
graphs, and supplies unconditional small-order witnesses under standard Lean axioms illustrating
sharpness at `n = 2`, strict inequality on the non-bipartite `5`-cycle `C_5`, and necessity of the
hypothesis `n ≥ 2`.

## Main definitions

* `SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture`: Open conjecture asserting that every
  connected twin-free triangle-free graph of order `n ≥ 2` satisfies
  `(n + 1) / 2 + 1 ≤ G.misCount` and, for even `n`, equality forces bipartiteness.

## Main results

* `SimpleGraph.triangleFreeTwinFreeMinMaxIndepSetConjecture_def`,
  `SimpleGraph.triangleFreeTwinFreeMinMaxIndepSetConjecture_iff`: definitional expansions.
* `SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture.card_le_and_isBipartite`,
  `SimpleGraph.triangleFreeTwinFreeMinMaxIndepSetConjecture_iff_forall_finite`: universe-polymorphic
  transfer to arbitrary finite vertex types.
* `SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture.floor_half_add_one_le_misCount`:
  conditional bound `n / 2 + 1 ≤ G.misCount` without assuming connectedness.
* `SimpleGraph.not_triangleFreeTwinFreeMinMaxIndepSetConjecture_at_one`,
  `SimpleGraph.misCount_completeGraph_fin_two_eq_bound`,
  `SimpleGraph.cycleGraph_five_twinFree_triangleFree_bound`: unconditional witnesses under standard
  Lean axioms.

## References

* S. Cambie and S. Wagner, *On the minimum number of maximal independent sets in triangle-free
  graphs*, Electron. J. Combin. 31 (2024), no. 4, DOI `10.37236/12789`, Conjecture 15 and
  Section 3.
-/

public section

namespace SimpleGraph

section Conjecture

/-- **Cambie–Wagner Triangle-Free Twin-Free Conjecture** (Cambie and Wagner, *The Electronic
Journal of Combinatorics* 31(4), 2024, DOI `10.37236/12789`, Conjecture 15): Every connected,
twin-free, triangle-free finite graph `G` of order `n ≥ 2` satisfies
`(n + 1) / 2 + 1 ≤ G.misCount` (i.e., `⌈n / 2⌉ + 1 ≤ i_max(G)`), and whenever `n` is even and
`G.misCount = (n + 1) / 2 + 1`, the graph `G` is bipartite. -/
@[expose]
def TriangleFreeTwinFreeMinMaxIndepSetConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    2 ≤ n → G.Connected → G.IsTwinFree → G.CliqueFree 3 →
      (n + 1) / 2 + 1 ≤ G.misCount ∧
        (Even n → G.misCount = (n + 1) / 2 + 1 → G.IsBipartite)

/-- Definitional expansion of `SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture`. -/
lemma triangleFreeTwinFreeMinMaxIndepSetConjecture_def :
    TriangleFreeTwinFreeMinMaxIndepSetConjecture =
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        2 ≤ n → G.Connected → G.IsTwinFree → G.CliqueFree 3 →
          (n + 1) / 2 + 1 ≤ G.misCount ∧
            (Even n → G.misCount = (n + 1) / 2 + 1 → G.IsBipartite) := rfl

/-- Characterization of `SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture`. -/
@[simp, grind =]
lemma triangleFreeTwinFreeMinMaxIndepSetConjecture_iff :
    TriangleFreeTwinFreeMinMaxIndepSetConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        2 ≤ n → G.Connected → G.IsTwinFree → G.CliqueFree 3 →
          (n + 1) / 2 + 1 ≤ G.misCount ∧
            (Even n → G.misCount = (n + 1) / 2 + 1 → G.IsBipartite) := Iff.rfl

private lemma isBipartite_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsBipartite) : H.IsBipartite :=
  hG.elim fun c ↦ ⟨c.comp e.symm.toHom⟩

/-- Universe-polymorphic elimination of `SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture`
to any finite vertex type `V`. -/
theorem TriangleFreeTwinFreeMinMaxIndepSetConjecture.card_le_and_isBipartite
    {V : Type*} [Finite V] (hconj : TriangleFreeTwinFreeMinMaxIndepSetConjecture)
    {G : SimpleGraph V} (hn : 2 ≤ Nat.card V) (hconn : G.Connected)
    (htf : G.IsTwinFree) (hcf : G.CliqueFree 3) :
    (Nat.card V + 1) / 2 + 1 ≤ G.misCount ∧
      (Even (Nat.card V) → G.misCount = (Nat.card V + 1) / 2 + 1 → G.IsBipartite) := by
  obtain ⟨n, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  let H : SimpleGraph (Fin n) := G.comap eV.symm
  let iso : G ≃g H := ⟨eV, by simp [H]⟩
  have hcard : Nat.card V = n := by simpa using Nat.card_congr eV
  have hH := hconj H (hcard ▸ hn) (iso.connected_iff.mp hconn) (iso.isTwinFree_iff.mp htf)
    (hcf.comap iso.symm.toEmbedding.isContained)
  rw [← misCount_congr iso] at hH
  rw [hcard]
  exact ⟨hH.1, fun hev heq ↦ isBipartite_of_iso iso.symm (hH.2 hev heq)⟩

/-- Equivalence between `SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture` and its
formulation over all finite graphs in any universe `Type u`. -/
theorem triangleFreeTwinFreeMinMaxIndepSetConjecture_iff_forall_finite.{u} :
    TriangleFreeTwinFreeMinMaxIndepSetConjecture ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        2 ≤ Nat.card V → G.Connected → G.IsTwinFree → G.CliqueFree 3 →
          (Nat.card V + 1) / 2 + 1 ≤ G.misCount ∧
            (Even (Nat.card V) → G.misCount = (Nat.card V + 1) / 2 + 1 → G.IsBipartite) := by
  refine ⟨fun hconj V _ G hn hconn htf hcf ↦
      hconj.card_le_and_isBipartite hn hconn htf hcf,
    fun h n G hn hconn htf hcf ↦ ?_⟩
  let iso : G ≃g G.comap Equiv.ulift.{u} := ⟨Equiv.ulift.{u}.symm, by simp⟩
  have hcard : Nat.card (ULift.{u} (Fin n)) = n := by simp
  have hres := h (G.comap Equiv.ulift.{u}) (hcard.symm ▸ hn) (iso.connected_iff.mp hconn)
    (iso.isTwinFree_iff.mp htf) (hcf.comap iso.symm.toEmbedding.isContained)
  rw [← misCount_congr iso, hcard] at hres
  exact ⟨hres.1, fun hev heq ↦ isBipartite_of_iso iso.symm (hres.2 hev heq)⟩

end Conjecture

section DisconnectedConsequence

private lemma connected_induce_supp {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  refine { preconnected := fun a b ↦ ?_, nonempty := c.nonempty_supp.to_subtype }
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((c.mem_supp_iff a.1).mp a.2).trans ((c.mem_supp_iff b.1).mp b.2).symm)
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  dsimp only at p
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v z huv _ ih =>
    have hv : v ∈ c.supp := (c.mem_supp_iff v).mpr
      ((ConnectedComponent.sound (Adj.reachable huv)).symm.trans ((c.mem_supp_iff u).mp hx))
    exact (Adj.reachable (show (G.induce c.supp).Adj ⟨u, hx⟩ ⟨v, hv⟩ from huv)).trans (ih hv hy)

private lemma isTwinFree_induce_supp {V : Type*} {G : SimpleGraph V} (htf : G.IsTwinFree)
    (c : G.ConnectedComponent) : (G.induce c.supp).IsTwinFree := by
  intro a b hN
  apply Subtype.ext
  apply htf
  ext z
  simp only [mem_neighborSet]
  by_cases hz : z ∈ c.supp
  · simpa [mem_neighborSet] using Set.ext_iff.mp hN ⟨z, hz⟩
  · exact iff_of_false
      (fun h ↦ hz ((c.mem_supp_congr_adj h).mp a.2))
      (fun h ↦ hz ((c.mem_supp_congr_adj h).mp b.2))

private lemma ceil_half_add_one_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (a + b + 1) / 2 + 1 ≤ ((a + 1) / 2 + 1) * ((b + 1) / 2 + 1) := by
  set p := (a + 1) / 2
  set q := (b + 1) / 2
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hpq : 1 ≤ p * q := Nat.mul_pos hp1 hq1
  have hexp : (p + 1) * (q + 1) = p * q + p + q + 1 := by ring
  omega

private lemma prod_ceil_half_add_one_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (S : Finset G.ConnectedComponent) (hS : S.Nonempty)
    (hge2 : ∀ c ∈ S, 2 ≤ Nat.card c.supp)
    (hbound : ∀ c ∈ S, (Nat.card c.supp + 1) / 2 + 1 ≤ (G.induce c.supp).misCount) :
    ((∑ c ∈ S, Nat.card c.supp) + 1) / 2 + 1 ≤ ∏ c ∈ S, (G.induce c.supp).misCount := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton c =>
    simpa using hbound c (Finset.mem_singleton_self c)
  | cons c T hcT hT ih =>
    have hc_ge2 : 2 ≤ Nat.card c.supp := hge2 c (Finset.mem_cons_self c T)
    have hT_ge2 : 2 ≤ ∑ x ∈ T, Nat.card x.supp := by
      obtain ⟨x₀, hx₀⟩ := hT
      exact (hge2 x₀ (Finset.mem_cons_of_mem hx₀)).trans
        (Finset.single_le_sum (f := fun x : G.ConnectedComponent ↦ Nat.card x.supp)
          (fun _ _ ↦ Nat.zero_le _) hx₀)
    have hih := ih (fun x hx ↦ hge2 x (Finset.mem_cons_of_mem hx))
      (fun x hx ↦ hbound x (Finset.mem_cons_of_mem hx))
    have h1 := hbound c (Finset.mem_cons_self c T)
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (ceil_half_add_one_mul hc_ge2 hT_ge2).trans (Nat.mul_le_mul h1 hih)

private lemma card_filter_eq_one_connectedComponent_le_one {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent] (htf : G.IsTwinFree) :
    (Finset.univ.filter fun c : G.ConnectedComponent ↦ Nat.card c.supp = 1).card ≤ 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  have hc₁_card : Nat.card c₁.supp = 1 := (Finset.mem_filter.mp hc₁).2
  have hc₂_card : Nat.card c₂.supp = 1 := (Finset.mem_filter.mp hc₂).2
  obtain ⟨v₁, hv₁⟩ := c₁.nonempty_supp
  obtain ⟨v₂, hv₂⟩ := c₂.nonempty_supp
  have hN_empty (c : G.ConnectedComponent) (hc1 : Nat.card c.supp = 1)
      (v : V) (hv : v ∈ c.supp) : G.neighborSet v = ∅ := by
    ext w
    simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hvw
    have hw : w ∈ c.supp := (c.mem_supp_congr_adj hvw).mp hv
    have hlt : 1 < Fintype.card c.supp :=
      Fintype.one_lt_card_iff.mpr ⟨⟨v, hv⟩, ⟨w, hw⟩, Subtype.coe_ne_coe.mp hvw.ne⟩
    rw [Nat.card_eq_fintype_card] at hc1
    omega
  have hv_eq : v₁ = v₂ :=
    htf ((hN_empty c₁ hc₁_card v₁ hv₁).trans (hN_empty c₂ hc₂_card v₂ hv₂).symm)
  subst hv_eq
  exact ((c₁.mem_supp_iff v₁).mp hv₁).symm.trans ((c₂.mem_supp_iff v₁).mp hv₂)

private lemma card_eq_sum_connectedComponent_supp {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    (∑ c : G.ConnectedComponent, Nat.card c.supp) = Nat.card V := by
  have e : V ≃ Σ c : G.ConnectedComponent, c.supp :=
    { toFun := fun v ↦
        ⟨G.connectedComponentMk v, ⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨c, ⟨v, hv⟩⟩
        have hc : G.connectedComponentMk v = c := (c.mem_supp_iff v).mp hv
        subst hc
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]

/-- Conditional disconnected bound (Cambie and Wagner 2024, Section 3): under
`SimpleGraph.TriangleFreeTwinFreeMinMaxIndepSetConjecture`, every finite twin-free triangle-free
graph `G` of order `n` (without assuming connectedness) satisfies `n / 2 + 1 ≤ G.misCount`. -/
theorem TriangleFreeTwinFreeMinMaxIndepSetConjecture.floor_half_add_one_le_misCount
    {V : Type*} [Finite V] (hconj : TriangleFreeTwinFreeMinMaxIndepSetConjecture)
    {G : SimpleGraph V} (htf : G.IsTwinFree) (hcf : G.CliqueFree 3) :
    Nat.card V / 2 + 1 ≤ G.misCount := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hn2 : Nat.card V ≤ 1
  · have hpos := G.misCount_pos
    omega
  · -- Step 1: Partition connected components into size ≥ 2 and size = 1; at most one size-1
    -- component exists since any two isolated vertices are twins.
    let bigComps : Finset G.ConnectedComponent :=
      Finset.univ.filter fun c ↦ 2 ≤ Nat.card c.supp
    let smallComps : Finset G.ConnectedComponent :=
      Finset.univ.filter fun c ↦ Nat.card c.supp = 1
    have hcomp_pos (c : G.ConnectedComponent) : 1 ≤ Nat.card c.supp := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr c.nonempty_supp.to_subtype
    have huniv_split : (Finset.univ : Finset G.ConnectedComponent) = bigComps ∪ smallComps := by
      ext c
      simp only [bigComps, smallComps, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      have hpos := hcomp_pos c
      omega
    have hdisj : Disjoint bigComps smallComps :=
      Finset.disjoint_left.mpr fun c h1 h2 ↦ by
        simp only [bigComps, smallComps, Finset.mem_filter] at h1 h2
        omega
    have hsmall_le_one : smallComps.card ≤ 1 :=
      card_filter_eq_one_connectedComponent_le_one htf
    -- Step 2: Conclude ∑_{c ∈ bigComps} |c| ≥ |V| - 1, so bigComps is nonempty.
    have hsum_all : (∑ c : G.ConnectedComponent, Nat.card c.supp) = Nat.card V :=
      card_eq_sum_connectedComponent_supp G
    have hsum_big : Nat.card V - 1 ≤ ∑ c ∈ bigComps, Nat.card c.supp := by
      have hsplit_sum :
          (∑ c : G.ConnectedComponent, Nat.card c.supp) =
            (∑ c ∈ bigComps, Nat.card c.supp) + ∑ c ∈ smallComps, Nat.card c.supp := by
        rw [← Finset.sum_union hdisj, ← huniv_split]
      have hsmall_sum : ∑ c ∈ smallComps, Nat.card c.supp ≤ 1 := by
        calc ∑ c ∈ smallComps, Nat.card c.supp
            = ∑ _c ∈ smallComps, 1 := Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
          _ = smallComps.card := by simp
          _ ≤ 1 := hsmall_le_one
      omega
    have hbig_ne : bigComps.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [hempty, Finset.sum_empty] at hsum_big
      omega
    -- Step 3: Apply the conjecture to each component in bigComps and multiply bounds.
    have hcomp_ge2 : ∀ c ∈ bigComps, 2 ≤ Nat.card c.supp := fun c hc ↦
      (Finset.mem_filter.mp hc).2
    have hcomp_bound : ∀ c ∈ bigComps,
        (Nat.card c.supp + 1) / 2 + 1 ≤ (G.induce c.supp).misCount := fun c hc ↦
      (hconj.card_le_and_isBipartite (hcomp_ge2 c hc) (connected_induce_supp c)
        (isTwinFree_induce_supp htf c) (hcf.comap (Embedding.induce c.supp).isContained)).1
    have hbig_prod := prod_ceil_half_add_one_le bigComps hbig_ne hcomp_ge2 hcomp_bound
    have hprod_le : (∏ c ∈ bigComps, (G.induce c.supp).misCount) ≤ G.misCount := by
      rw [G.misCount_eq_prod_connectedComponent]
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        fun c _ _ ↦ (G.induce c.supp).misCount_pos
    have hdiv_step : Nat.card V / 2 + 1 ≤ ((∑ c ∈ bigComps, Nat.card c.supp) + 1) / 2 + 1 := by
      omega
    exact hdiv_step.trans (hbig_prod.trans hprod_le)

end DisconnectedConsequence

section UnconditionalWitnesses

/-- Sharpness witness for the `2 ≤ n` hypothesis: the 1-vertex graph `⊥ : SimpleGraph Unit`
is connected, twin-free, and triangle-free, yet `misCount = 1 < (1 + 1) / 2 + 1 = 2`. -/
theorem not_triangleFreeTwinFreeMinMaxIndepSetConjecture_at_one :
    (⊥ : SimpleGraph Unit).Connected ∧
      (⊥ : SimpleGraph Unit).IsTwinFree ∧
      (⊥ : SimpleGraph Unit).CliqueFree 3 ∧
      (⊥ : SimpleGraph Unit).misCount < (Nat.card Unit + 1) / 2 + 1 := by
  refine ⟨⟨fun u v ↦ by simp [Subsingleton.elim u v]⟩,
    fun u v _ ↦ Subsingleton.elim u v, cliqueFree_bot (by omega), ?_⟩
  rw [misCount_bot, Nat.card_unique]
  omega

/-- Equality witness at `n = 2`: the complete graph `⊤ : SimpleGraph (Fin 2)` (i.e., `K_2`) is
connected, twin-free, triangle-free, bipartite, and satisfies `misCount = 2 = (2 + 1) / 2 + 1`. -/
theorem misCount_completeGraph_fin_two_eq_bound :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).IsTwinFree ∧
      (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 ∧
      (⊤ : SimpleGraph (Fin 2)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 2)).misCount = (2 + 1) / 2 + 1 := by
  refine ⟨connected_top, isTwinFree_completeGraph (Fin 2), cliqueFree_of_card_lt (by simp),
    ⟨Coloring.mk id fun h ↦ h⟩, ?_⟩
  rw [misCount_top, Fintype.card_fin]

private lemma cycleGraph_five_adj_iff (a b : Fin 5) :
    (cycleGraph 5).Adj a b ↔ (a - b).val = 1 ∨ (b - a).val = 1 :=
  cycleGraph_adj'

private lemma cycleGraph_five_adj_of_dec {a b : Fin 5}
    (h : (a - b).val = 1 ∨ (b - a).val = 1) : (cycleGraph 5).Adj a b :=
  (cycleGraph_five_adj_iff a b).mpr h

private lemma cycleGraph_five_isTwinFree_dec :
    ∀ u v : Fin 5, u ≠ v →
      ¬ ∀ w : Fin 5, (((u - w).val = 1 ∨ (w - u).val = 1) ↔
        ((v - w).val = 1 ∨ (w - v).val = 1)) := by
  decide

private lemma cycleGraph_five_cliqueFree_dec :
    ¬ ∃ a b c : Fin 5,
      ((a - b).val = 1 ∨ (b - a).val = 1) ∧
      ((a - c).val = 1 ∨ (c - a).val = 1) ∧
      ((b - c).val = 1 ∨ (c - b).val = 1) := by
  decide

/-- Odd-order non-bipartite witness: the 5-cycle `cycleGraph 5` is connected, twin-free,
triangle-free, and non-bipartite, with `misCount = 5 > 4 = (5 + 1) / 2 + 1`. -/
theorem cycleGraph_five_twinFree_triangleFree_bound :
    (cycleGraph 5).Connected ∧
      (cycleGraph 5).IsTwinFree ∧
      (cycleGraph 5).CliqueFree 3 ∧
      ¬ (cycleGraph 5).IsBipartite ∧
      (5 + 1) / 2 + 1 < (cycleGraph 5).misCount := by
  have h01 : (cycleGraph 5).Adj 0 1 := cycleGraph_five_adj_of_dec (by decide)
  have h12 : (cycleGraph 5).Adj 1 2 := cycleGraph_five_adj_of_dec (by decide)
  have h23 : (cycleGraph 5).Adj 2 3 := cycleGraph_five_adj_of_dec (by decide)
  have h34 : (cycleGraph 5).Adj 3 4 := cycleGraph_five_adj_of_dec (by decide)
  have h40 : (cycleGraph 5).Adj 4 0 := cycleGraph_five_adj_of_dec (by decide)
  have hconn : (cycleGraph 5).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hr : ∀ w : Fin 5, (cycleGraph 5).Reachable 0 w := by
      intro w; fin_cases w
      · exact Reachable.refl _
      · exact Adj.reachable h01
      · exact (Adj.reachable h01).trans (Adj.reachable h12)
      · exact (Adj.reachable h40.symm).trans (Adj.reachable h34.symm)
      · exact Adj.reachable h40.symm
    exact (hr u).symm.trans (hr v)
  have htf : (cycleGraph 5).IsTwinFree := by
    intro u v hN
    by_contra huv
    refine cycleGraph_five_isTwinFree_dec u v huv fun w ↦ ?_
    have h1 : (cycleGraph 5).Adj u w ↔ (cycleGraph 5).Adj v w := by
      change w ∈ (cycleGraph 5).neighborSet u ↔ w ∈ (cycleGraph 5).neighborSet v
      rw [hN]
    simpa only [cycleGraph_five_adj_iff] using h1
  have hcf : (cycleGraph 5).CliqueFree 3 := by
    intro t ht
    rw [is3Clique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := ht
    simp only [cycleGraph_five_adj_iff] at hab hac hbc
    exact cycleGraph_five_cliqueFree_dec ⟨a, b, c, hab, hac, hbc⟩
  have hnbip : ¬ (cycleGraph 5).IsBipartite := by
    rintro ⟨col⟩
    have h01' := Fin.val_ne_of_ne (col.valid h01)
    have h12' := Fin.val_ne_of_ne (col.valid h12)
    have h23' := Fin.val_ne_of_ne (col.valid h23)
    have h34' := Fin.val_ne_of_ne (col.valid h34)
    have h40' := Fin.val_ne_of_ne (col.valid h40)
    have h0lt := (col 0).isLt
    have h1lt := (col 1).isLt
    have h2lt := (col 2).isLt
    have h3lt := (col 3).isLt
    have h4lt := (col 4).isLt
    omega
  refine ⟨hconn, htf, hcf, hnbip, ?_⟩
  rw [misCount_cycleGraph_five]
  omega

end UnconditionalWitnesses

end SimpleGraph
