/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Order.Betweenness.HuntingtonConvexity.BetweennessMedianBridge

import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.GilmoreHoffman
import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.OrderDual

/-!
# Order Betweenness Convexity and Helly Intersections for Interval Graphs

This module connects linear-order interval representations
(`PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr`,
`PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr`) with axiomatic linear betweenness
convexity (`PaperLib.Order.AntisymCompareBetween.IsBetweenConvex`,
`PaperLib.Order.AntisymCompareBetween.IsHuntingtonLinear`) under standard Lean axioms:

1. **Order-connectedness and betweenness convexity**: `ordConnected_iff_isBetweenConvex` equates
   `Set.OrdConnected` in any linear order `α` with `IsBetweenConvex` for
   `betweennessOfLinearOrder α`, together with order-dual invariance (`ordConnected_dual_iff`,
   `isIntervalRepr_dual`, `isIntervalRepr_dual_iff`).
2. **Helly intersection for interval cliques**: `biInter_isBetweenConvex`,
   `isIntervalRepr_betweenness_helly_inter`, `isClosedIntervalRepr_biInter_eq_Icc`, and
   `isClosedIntervalRepr_helly_sup_le_inf` establish common-point and convexity closure for finite
   cliques of interval representations.
3. **Huntington–Kline interval representation**: `isHuntingtonLinear_convexFamily_isIntervalGraph`
   and `isHuntingtonLinear_convexFamily_isIntervalGraph_of_finite` lift intersection graphs of
   betweenness-convex families in abstract `IsHuntingtonLinear` spaces to linear-order interval
   representations and real interval graphs, complemented by
   `not_exists_isIntervalRepr_cycleGraph_four`.

## Main results

* `PaperLib.Combinatorics.IntervalGraph.ordConnected_iff_isBetweenConvex`,
  `PaperLib.Combinatorics.IntervalGraph.ordConnected_dual_iff`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalRepr_iff_isBetweenConvex`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalRepr_isBetweenConvex`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalRepr_dual`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalRepr_dual_iff`.
* `PaperLib.Combinatorics.IntervalGraph.biInter_isBetweenConvex`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalRepr_betweenness_helly_inter`,
  `PaperLib.Combinatorics.IntervalGraph.isClosedIntervalRepr_biInter_eq_Icc`,
  `PaperLib.Combinatorics.IntervalGraph.isClosedIntervalRepr_helly_sup_le_inf`.
* `PaperLib.Combinatorics.IntervalGraph.isHuntingtonLinear_convexFamily_isIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isHuntingtonLinear_convexFamily_isIntervalGraph_of_finite`,
  `PaperLib.Combinatorics.IntervalGraph.not_exists_isIntervalRepr_cycleGraph_four`.

## References

* E. V. Huntington and J. R. Kline, *Sets of independent postulates for betweenness*,
  Trans. Amer. Math. Soc. **18** (1917), 301–325.
* P. C. Gilmore and A. J. Hoffman, *A characterization of comparability graphs and of interval
  graphs*, Canad. J. Math. **16** (1964), 539–548.
* M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 2nd ed., Annals of Discrete
  Mathematics **57**, Elsevier, 2004, Chapter 8.

## Tags

interval graph, order betweenness, Huntington-Kline, Helly theorem, chordal graph
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open PaperLib.Order.AntisymCompareBetween

section BetweennessConvexity

variable {V α : Type*}

/-- In any linear order `α`, order-connectedness `S.OrdConnected` coincides identically with
betweenness convexity `@IsBetweenConvex α (betweennessOfLinearOrder α) S`. -/
theorem ordConnected_iff_isBetweenConvex [LinearOrder α] (S : Set α) :
    S.OrdConnected ↔ @IsBetweenConvex α (betweennessOfLinearOrder α) S := by
  let _ := betweennessOfLinearOrder α
  rw [isBetweenConvex_iff]
  constructor
  · intro hS a b c ha hc habc
    rw [betweennessOfLinearOrder_between_iff] at habc
    rcases habc with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
    · exact hS.out ha hc ⟨hab, hbc⟩
    · exact hS.out hc ha ⟨hcb, hba⟩
  · intro hS
    refine ⟨fun a ha c hc b hb ↦ hS ha hc ?_⟩
    rw [betweennessOfLinearOrder_between_iff]
    exact Or.inl hb

/-- Passing to the order dual `αᵒᵈ` preserves and reflects `Set.OrdConnected`. -/
theorem ordConnected_dual_iff [LinearOrder α] (S : Set α) :
    (OrderDual.toDual '' S).OrdConnected ↔ S.OrdConnected := by
  constructor
  · intro hS
    refine ⟨fun a ha c hc b hb ↦ ?_⟩
    have hmem : OrderDual.toDual b ∈
        Set.Icc (OrderDual.toDual c) (OrderDual.toDual a) := ⟨hb.2, hb.1⟩
    rcases hS.out ⟨c, hc, rfl⟩ ⟨a, ha, rfl⟩ hmem with ⟨b', hb', hbb'⟩
    exact (OrderDual.toDual.injective hbb') ▸ hb'
  · intro hS
    refine ⟨?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ b ⟨hab, hbc⟩
    refine ⟨OrderDual.ofDual b, hS.out hc ha ⟨hbc, hab⟩, rfl⟩

/-- An interval representation of `G` in `α` is equivalently a family of nonempty
`betweennessOfLinearOrder α`-convex sets realizing adjacency by intersection. -/
theorem isIntervalRepr_iff_isBetweenConvex [LinearOrder α] {G : SimpleGraph V}
    {I : V → Set α} :
    IsIntervalRepr G I ↔
      (∀ v, (I v).Nonempty ∧ @IsBetweenConvex α (betweennessOfLinearOrder α) (I v)) ∧
        ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty) := by
  simp only [isIntervalRepr_iff, ordConnected_iff_isBetweenConvex]

/-- Every vertex set `I v` in an interval representation `IsIntervalRepr G I` is convex for
`betweennessOfLinearOrder α`. -/
theorem isIntervalRepr_isBetweenConvex [LinearOrder α] {G : SimpleGraph V}
    {I : V → Set α} (hI : IsIntervalRepr G I) (v : V) :
    @IsBetweenConvex α (betweennessOfLinearOrder α) (I v) :=
  (ordConnected_iff_isBetweenConvex (I v)).mp (hI.ordConnected v)

/-- Reversing the ambient linear order `α` to `αᵒᵈ` preserves interval representations. -/
theorem isIntervalRepr_dual [LinearOrder α] {G : SimpleGraph V} {I : V → Set α}
    (hI : IsIntervalRepr G I) :
    @IsIntervalRepr V αᵒᵈ _ G (fun v ↦ OrderDual.toDual '' I v) := by
  refine ⟨fun v ↦ ⟨(hI.nonempty v).image OrderDual.toDual,
    (ordConnected_dual_iff (I v)).mpr (hI.ordConnected v)⟩, fun u v hne ↦ ?_⟩
  rw [hI.adj_iff hne, ← Set.image_inter OrderDual.toDual.injective]
  exact ⟨fun hx ↦ hx.image OrderDual.toDual, fun hx ↦ hx.of_image⟩

/-- Interval representations in `α` correspond iff their order-dual images do in `αᵒᵈ`. -/
theorem isIntervalRepr_dual_iff [LinearOrder α] {G : SimpleGraph V} {I : V → Set α} :
    @IsIntervalRepr V αᵒᵈ _ G (fun v ↦ OrderDual.toDual '' I v) ↔
      IsIntervalRepr G I := by
  refine ⟨fun hI ↦ ?_, isIntervalRepr_dual⟩
  refine ⟨fun v ↦ ⟨?_, ?_⟩, fun u v hne ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hI.nonempty v
    rcases hx with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  · exact (ordConnected_dual_iff (I v)).mp (hI.ordConnected v)
  · rw [hI.adj_iff hne, ← Set.image_inter OrderDual.toDual.injective]
    exact ⟨fun hx ↦ hx.of_image, fun hx ↦ hx.image OrderDual.toDual⟩

/-- Finite indexed intersections of betweenness-convex sets are betweenness-convex. -/
theorem biInter_isBetweenConvex {X : Type*} [BetweennessSpace X] {ι : Type*}
    {s : Finset ι} {C : ι → Set X} (hC : ∀ i ∈ s, IsBetweenConvex (C i)) :
    IsBetweenConvex (⋂ i ∈ s, C i) := by
  rw [isBetweenConvex_iff]
  intro a b c ha hc habc
  rw [Set.mem_iInter₂] at ha hc ⊢
  intro i hi
  exact (isBetweenConvex_iff.mp (hC i hi)) (ha i hi) (hc i hi) habc

/-- **Order-Betweenness Helly Theorem for Interval Cliques**: for any nonempty finite clique `s`
of `G` under an interval representation `I : V → Set α`, the common intersection `⋂ v ∈ s, I v` is
both nonempty (via Huntington–Kline Helly number `2`) and betweenness-convex. -/
theorem isIntervalRepr_betweenness_helly_inter [LinearOrder α] {G : SimpleGraph V}
    {I : V → Set α} (hI : IsIntervalRepr G I) {s : Finset V} (hs : s.Nonempty)
    (hcl : G.IsClique (s : Set V)) :
    (⋂ v ∈ s, I v).Nonempty ∧
      @IsBetweenConvex α (betweennessOfLinearOrder α) (⋂ v ∈ s, I v) := by
  let _ := betweennessOfLinearOrder α
  have hH : IsHuntingtonLinear α := (betweennessOfLinearOrder_satisfies_huntington α).1
  have hconv : ∀ v ∈ s, IsBetweenConvex (I v) := fun v _ ↦ isIntervalRepr_isBetweenConvex hI v
  have hpw : ∀ u ∈ s, ∀ v ∈ s, (I u ∩ I v).Nonempty := fun u hu v hv ↦ by
    by_cases huv : u = v
    · subst huv; simpa using hI.nonempty u
    · exact hI.inter_nonempty_of_adj (hcl hu hv huv)
  exact ⟨isBetweenConvex_sInter_finset_nonempty_of_pairwise_nonempty_inter hH hs hconv hpw,
    biInter_isBetweenConvex hconv⟩

/-- A nonempty finite intersection of closed intervals `Set.Icc (l v) (r v)` in a linear order
equals `Set.Icc (s.sup' hs l) (s.inf' hs r)`. -/
theorem isClosedIntervalRepr_biInter_eq_Icc [LinearOrder α] {l r : V → α} {s : Finset V}
    (hs : s.Nonempty) :
    (⋂ v ∈ s, Set.Icc (l v) (r v)) = Set.Icc (s.sup' hs l) (s.inf' hs r) := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Icc, Finset.sup'_le_iff, Finset.le_inf'_iff]
  exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩,
    fun ⟨h₁, h₂⟩ v hv ↦ ⟨h₁ v hv, h₂ v hv⟩⟩

/-- In a closed-interval representation `IsClosedIntervalRepr G l r`, every nonempty finite clique
`s` satisfies `s.sup' hs l ≤ s.inf' hs r`, with nonempty betweenness-convex intersection. -/
theorem isClosedIntervalRepr_helly_sup_le_inf [LinearOrder α] {G : SimpleGraph V}
    {l r : V → α} (hlr : IsClosedIntervalRepr G l r) {s : Finset V} (hs : s.Nonempty)
    (hcl : G.IsClique (s : Set V)) :
    s.sup' hs l ≤ s.inf' hs r ∧
      (⋂ v ∈ s, Set.Icc (l v) (r v)).Nonempty ∧
      @IsBetweenConvex α (betweennessOfLinearOrder α) (⋂ v ∈ s, Set.Icc (l v) (r v)) := by
  obtain ⟨hne, hconv⟩ := isIntervalRepr_betweenness_helly_inter hlr.isIntervalRepr hs hcl
  have hne' := hne
  rw [isClosedIntervalRepr_biInter_eq_Icc hs, Set.nonempty_Icc] at hne'
  exact ⟨hne', hne, hconv⟩

/-- **Huntington–Kline Convex-Family Representation**: any graph `G` realized as the intersection
graph of a family of nonempty `IsBetweenConvex` subsets `I : V → Set X` in an abstract
`IsHuntingtonLinear` space `X` admits an inducing linear order `L : LinearOrder X` turning `I`
into a `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr` with the Helly clique intersection
property. -/
theorem isHuntingtonLinear_convexFamily_isIntervalGraph {X V : Type*} [BetweennessSpace X]
    (hH : IsHuntingtonLinear X) {G : SimpleGraph V} {I : V → Set X}
    (hne : ∀ v, (I v).Nonempty) (hconv : ∀ v, IsBetweenConvex (I v))
    (hadj : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty)) :
    ∃ L : LinearOrder X,
      (∀ a b c : X, between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a)) ∧
      @IsIntervalRepr V X L G I ∧
      ∀ ⦃s : Finset V⦄, s.Nonempty → G.IsClique (s : Set V) → (⋂ v ∈ s, I v).Nonempty := by
  obtain ⟨L, hL⟩ := exists_linearOrder_of_isHuntingtonLinear X hH
  have hord (v : V) : @Set.OrdConnected X L.toPreorder (I v) := by
    refine @Set.OrdConnected.mk X L.toPreorder (I v) fun a ha c hc b hb ↦ ?_
    exact (isBetweenConvex_iff.mp (hconv v)) ha hc ((hL a b c).mpr (Or.inl hb))
  have hrepr : @IsIntervalRepr V X L G I :=
    ⟨fun v ↦ ⟨hne v, hord v⟩, hadj⟩
  refine ⟨L, hL, hrepr, fun s hs hcl ↦ ?_⟩
  exact (@IsIntervalRepr.biInter_nonempty_of_isClique V X L G I hrepr s hs hcl)

/-- On a finite vertex type `V`, any intersection graph of nonempty `IsBetweenConvex` subsets in an
`IsHuntingtonLinear` space `X` is a real interval graph `IsIntervalGraph G`. -/
theorem isHuntingtonLinear_convexFamily_isIntervalGraph_of_finite {X V : Type*}
    [BetweennessSpace X] [Finite V] (hH : IsHuntingtonLinear X) {G : SimpleGraph V}
    {I : V → Set X} (hne : ∀ v, (I v).Nonempty) (hconv : ∀ v, IsBetweenConvex (I v))
    (hadj : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty)) :
    IsIntervalGraph G := by
  obtain ⟨L, -, hrepr, -⟩ := isHuntingtonLinear_convexFamily_isIntervalGraph hH hne hconv hadj
  obtain ⟨l, r, hlr⟩ :=
    (@exists_isClosedIntervalRepr_iff_exists_isIntervalRepr V X L G _).mpr ⟨I, hrepr⟩
  obtain ⟨ord, hord⟩ :=
    @IsClosedIntervalRepr.exists_isIntervalOrdering V G X L l r hlr
  exact isIntervalGraph_iff_exists_isIntervalOrdering.mpr ⟨ord, hord⟩

/-- No linear order `α` (in any universe) admits an interval representation of `cycleGraph 4`. -/
theorem not_exists_isIntervalRepr_cycleGraph_four.{u} :
    ¬ ∃ (α : Type u) (_ : LinearOrder α) (I : Fin 4 → Set α),
      IsIntervalRepr (SimpleGraph.cycleGraph 4) I := by
  rintro ⟨α, _, I, hI⟩
  exact SimpleGraph.not_isChordal_cycleGraph_four hI.isChordal

end BetweennessConvexity

end PaperLib.Combinatorics.IntervalGraph
