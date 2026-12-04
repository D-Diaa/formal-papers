/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Tactic.FinCases

/-!
# Elementary Edge Contraction Degree Formulas and Cycle Lifting

This module develops degree formulas and simple-cycle lifting along the canonical single-edge
contraction `SimpleGraph.contractEdge G s(u, v)` (`SimpleGraph.edgeSetoid`,
`SimpleGraph.contractProj`) from `PaperLib.Combinatorics.GraphMinor.Contraction`:

1. **Projection identities, order, and degree formulas under triangle-free contraction**:
   characterization of the contracted class `SimpleGraph.contractProj s(u, v) u`, vertex-count
   reduction for arbitrary distinct pairs `u ≠ v`
   (`SimpleGraph.card_quotient_edgeSetoid_add_one_of_ne`), degree preservation
   `SimpleGraph.degree_contractEdge_of_ne_of_disjoint` at vertices `w ∉ {u, v}`, and the
   contracted-vertex degree identity `SimpleGraph.degree_contractEdge_contractProj_of_disjoint`
   when `G.Adj u v` and `Disjoint (G.neighborSet u) (G.neighborSet v)`.
2. **Cycle lifting (`SimpleGraph.exists_cycle_of_contractEdge_cycle_notMem`,
   `SimpleGraph.exists_cycle_of_contractEdge_cycle_mem`,
   `SimpleGraph.exists_cycle_length_or_succ_of_contractEdge_cycle`)**: lifting any simple cycle
   `c` in `G.contractEdge s(u, v)` to a simple cycle in `G` of length `c.length` (when `c` avoids
   `contractProj s(u, v) u`, or when both neighbors of `contractProj s(u, v) u` on `c` attach to
   the same endpoint of `s(u, v)`) or of length `c.length + 1` traversing `s(u, v)`.
3. **Edge contraction on `cycleGraph 4`**: contracting an edge of `cycleGraph 4` yields a graph
   isomorphic to `cycleGraph 3` and `completeGraph (Fin 3)`, illustrating the vertex count,
   triangle-free degree formulas, and cycle-lifting theorems.

## Main declarations

* `SimpleGraph.contractProj_pair_right`, `SimpleGraph.contractProj_pair_eq_left_iff`,
  `SimpleGraph.card_quotient_edgeSetoid_add_one_of_ne`,
  `SimpleGraph.card_quotient_edgeSetoid_eq_sub_one_of_ne`,
  `SimpleGraph.degree_contractEdge_of_ne_of_not_adj_both`,
  `SimpleGraph.degree_contractEdge_of_ne_of_disjoint`,
  `SimpleGraph.degree_contractEdge_contractProj_of_disjoint`,
  `SimpleGraph.degree_contractEdge_contractProj_eq_of_disjoint`,
  `SimpleGraph.add_sub_two_le_degree_contractEdge_contractProj_of_disjoint`,
  `SimpleGraph.four_le_degree_contractEdge_contractProj_of_disjoint`.
* `SimpleGraph.exists_cycle_of_contractEdge_cycle_notMem`,
  `SimpleGraph.exists_cycle_of_contractEdge_cycle_mem`,
  `SimpleGraph.exists_cycle_length_or_succ_of_contractEdge_cycle`,
  `SimpleGraph.exists_cycle_succ_of_contractEdge_cycle_of_not_exists`.
* Contraction on `cycleGraph 4`: `SimpleGraph.contractEdgeCycleGraphFourIso`,
  `SimpleGraph.contractEdgeCycleGraphFourTopIso`,
  `SimpleGraph.natCard_quotient_edgeSetoid_fin_four`,
  `SimpleGraph.ncard_neighborSet_contractEdge_cycleGraph_four_zero`,
  `SimpleGraph.ncard_neighborSet_contractEdge_cycleGraph_four_two`,
  `SimpleGraph.exists_cycle_length_four_of_contractEdge_cycleGraph_four`.
-/

public section

namespace SimpleGraph

/-! ### 1. Projection Identities, Order, and Triangle-Free Degree Formulas -/

section DegreeFormulas

/-- The second endpoint `v` projects to the same contracted class as `u` under
`SimpleGraph.contractProj s(u, v)`. -/
theorem contractProj_pair_right {V : Type*} (u v : V) :
    contractProj s(u, v) v = contractProj s(u, v) u :=
  contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)

/-- A vertex `x` projects to the contracted class `contractProj s(u, v) u` if and only if
`x = u` or `x = v`. -/
theorem contractProj_pair_eq_left_iff {V : Type*} {u v x : V} :
    contractProj s(u, v) x = contractProj s(u, v) u ↔ x = u ∨ x = v := by
  rw [contractProj_eq_iff]
  constructor
  · rintro (rfl | hpair)
    · exact Or.inl rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap

private lemma contractProj_eq_iff_of_ne {V : Type*} {u v x y : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    contractProj s(u, v) y = contractProj s(u, v) x ↔ y = x := by
  rw [contractProj_eq_iff]
  constructor
  · rintro (rfl | hpair)
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hxv rfl).elim
      · exact (hxu rfl).elim
  · rintro rfl
    exact Or.inl rfl

private lemma contractProj_ne_left_of_ne {V : Type*} {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    contractProj s(u, v) x ≠ contractProj s(u, v) u := by
  rw [ne_eq, contractProj_pair_eq_left_iff]
  exact not_or.mpr ⟨hxu, hxv⟩

private lemma ne_of_contractProj_ne_left {V : Type*} {u v x : V}
    (hne : contractProj s(u, v) x ≠ contractProj s(u, v) u) : x ≠ u ∧ x ≠ v := by
  rw [ne_eq, contractProj_pair_eq_left_iff, not_or] at hne
  exact hne

/-- Identifying any pair of distinct vertices `u ≠ v` on a finite vertex type reduces the vertex
cardinality by `1`: `Fintype.card (Quotient (edgeSetoid s(u, v))) + 1 = Fintype.card V`. -/
theorem card_quotient_edgeSetoid_add_one_of_ne {V : Type*} [Fintype V] {u v : V}
    [Fintype (Quotient (edgeSetoid s(u, v)))] (hne : u ≠ v) :
    Fintype.card (Quotient (edgeSetoid s(u, v))) + 1 = Fintype.card V :=
  ((top_adj u v).mpr hne).card_quotient_edgeSetoid_add_one

/-- Subtraction form of `SimpleGraph.card_quotient_edgeSetoid_add_one_of_ne`: for `u ≠ v` on a
finite vertex type, `Fintype.card (Quotient (edgeSetoid s(u, v))) = Fintype.card V - 1`. -/
theorem card_quotient_edgeSetoid_eq_sub_one_of_ne {V : Type*} [Fintype V] {u v : V}
    [Fintype (Quotient (edgeSetoid s(u, v)))] (hne : u ≠ v) :
    Fintype.card (Quotient (edgeSetoid s(u, v))) = Fintype.card V - 1 := by
  have h := card_quotient_edgeSetoid_add_one_of_ne hne
  omega

private noncomputable def neighborSetEquivOfNe {V : Type*} (G : SimpleGraph V)
    {u v w : V} (hnot : ¬ (G.Adj w u ∧ G.Adj w v))
    (hwu : w ≠ u) (hwv : w ≠ v) :
    G.neighborSet w ≃
      (G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) w) := by
  refine Equiv.ofBijective
    (fun z ↦ ⟨contractProj s(u, v) z.1, ?_⟩) ⟨?_, ?_⟩
  · rw [mem_neighborSet, contractEdge_adj_iff]
    refine ⟨?_, w, z.1, z.2, rfl, rfl⟩
    intro hmk
    have hzw : z.1 = w := (contractProj_eq_iff_of_ne hwu hwv).mp hmk.symm
    exact G.ne_of_adj z.2 hzw.symm
  · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    have hmk : contractProj s(u, v) z₁ = contractProj s(u, v) z₂ :=
      congrArg Subtype.val heq
    rw [contractProj_eq_iff] at hmk
    apply Subtype.ext
    rcases hmk with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnot ⟨hz₁, hz₂⟩)
      · exact False.elim (hnot ⟨hz₂, hz₁⟩)
  · rintro ⟨q, hq⟩
    rw [mem_neighborSet, contractEdge_adj_iff] at hq
    rcases hq with ⟨_, a, b, hab, ha, hb⟩
    have haw : a = w := (contractProj_eq_iff_of_ne hwu hwv).mp ha
    subst haw
    exact ⟨⟨b, hab⟩, Subtype.ext hb⟩

/-- If a vertex `w ∉ {u, v}` is not adjacent to both `u` and `v`, then `w` retains its exact
degree in `G.contractEdge s(u, v)`. -/
theorem degree_contractEdge_of_ne_of_not_adj_both {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hnot : ¬ (G.Adj w u ∧ G.Adj w v)) (hwu : w ≠ u) (hwv : w ≠ v)
    [Fintype (G.neighborSet w)]
    [Fintype ((G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) w))] :
    (G.contractEdge s(u, v)).degree (contractProj s(u, v) w) = G.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborSetEquivOfNe G hnot hwu hwv).symm

/-- When `u` and `v` have no common neighbor in `G`, every vertex `w ∉ {u, v}` retains its
exact degree in `G.contractEdge s(u, v)`. -/
theorem degree_contractEdge_of_ne_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v)) (hwu : w ≠ u) (hwv : w ≠ v)
    [Fintype (G.neighborSet w)]
    [Fintype ((G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) w))] :
    (G.contractEdge s(u, v)).degree (contractProj s(u, v) w) = G.degree w :=
  degree_contractEdge_of_ne_of_not_adj_both
    (fun ⟨hwu', hwv'⟩ ↦ Set.disjoint_left.mp hdisj hwu'.symm hwv'.symm) hwu hwv

private noncomputable def neighborSetContractVertexEquiv {V : Type*} (G : SimpleGraph V)
    {u v : V} (hadj : G.Adj u v) (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v)) :
    {x : G.neighborSet u // x ≠ ⟨v, hadj⟩} ⊕ {y : G.neighborSet v // y ≠ ⟨u, hadj.symm⟩} ≃
      (G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) u) := by
  let f : {x : G.neighborSet u // x ≠ ⟨v, hadj⟩} ⊕ {y : G.neighborSet v // y ≠ ⟨u, hadj.symm⟩} →
      (G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) u)
    | Sum.inl ⟨⟨x, hux⟩, hxv⟩ =>
      ⟨contractProj s(u, v) x, by
        rw [mem_neighborSet, contractEdge_adj_iff]
        have hxv' : x ≠ v := fun h ↦ hxv (Subtype.ext h)
        exact ⟨(contractProj_ne_left_of_ne hux.ne.symm hxv').symm, u, x, hux, rfl, rfl⟩⟩
    | Sum.inr ⟨⟨y, hvy⟩, hyu⟩ =>
      ⟨contractProj s(u, v) y, by
        rw [mem_neighborSet, contractEdge_adj_iff]
        have hyu' : y ≠ u := fun h ↦ hyu (Subtype.ext h)
        exact ⟨(contractProj_ne_left_of_ne hyu' hvy.ne.symm).symm,
          v, y, hvy, contractProj_pair_right u v, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (⟨⟨x₁, hux₁⟩, hx₁v⟩ | ⟨⟨y₁, hvy₁⟩, hy₁u⟩)
      (⟨⟨x₂, hux₂⟩, hx₂v⟩ | ⟨⟨y₂, hvy₂⟩, hy₂u⟩) heq
    · have hmk : contractProj s(u, v) x₁ = contractProj s(u, v) x₂ := congrArg Subtype.val heq
      have hx : x₁ = x₂ :=
        (contractProj_eq_iff_of_ne hux₂.ne.symm (fun h ↦ hx₂v (Subtype.ext h))).mp hmk
      subst hx
      rfl
    · have hmk : contractProj s(u, v) x₁ = contractProj s(u, v) y₂ := congrArg Subtype.val heq
      have hxy : x₁ = y₂ :=
        (contractProj_eq_iff_of_ne (fun h ↦ hy₂u (Subtype.ext h)) hvy₂.ne.symm).mp hmk
      subst hxy
      exact False.elim (Set.disjoint_left.mp hdisj hux₁ hvy₂)
    · have hmk : contractProj s(u, v) y₁ = contractProj s(u, v) x₂ := congrArg Subtype.val heq
      have hyx : y₁ = x₂ :=
        (contractProj_eq_iff_of_ne hux₂.ne.symm (fun h ↦ hx₂v (Subtype.ext h))).mp hmk
      subst hyx
      exact False.elim (Set.disjoint_left.mp hdisj hux₂ hvy₁)
    · have hmk : contractProj s(u, v) y₁ = contractProj s(u, v) y₂ := congrArg Subtype.val heq
      have hy : y₁ = y₂ :=
        (contractProj_eq_iff_of_ne (fun h ↦ hy₂u (Subtype.ext h)) hvy₂.ne.symm).mp hmk
      subst hy
      rfl
  · rintro ⟨q, hq⟩
    rw [mem_neighborSet, contractEdge_adj_iff] at hq
    rcases hq with ⟨hqne, a, b, hab, ha, hb⟩
    have hqne' : contractProj s(u, v) b ≠ contractProj s(u, v) u := by
      rw [hb]
      exact hqne.symm
    obtain ⟨hbu, hbv⟩ := ne_of_contractProj_ne_left hqne'
    rcases contractProj_pair_eq_left_iff.mp ha with rfl | rfl
    · exact ⟨Sum.inl ⟨⟨b, hab⟩, fun h ↦ hbv (congrArg Subtype.val h)⟩, Subtype.ext hb⟩
    · exact ⟨Sum.inr ⟨⟨b, hab⟩, fun h ↦ hbu (congrArg Subtype.val h)⟩, Subtype.ext hb⟩

/-- When `u` and `v` are adjacent and have no common neighbor in `G`, the contracted vertex
`contractProj s(u, v) u` satisfies
`(G.contractEdge s(u, v)).degree (contractProj s(u, v) u) + 2 = G.degree u + G.degree v`. -/
theorem degree_contractEdge_contractProj_of_disjoint {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v))
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    [Fintype ((G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) u))] :
    (G.contractEdge s(u, v)).degree (contractProj s(u, v) u) + 2 = G.degree u + G.degree v := by
  classical
  have hcard : Fintype.card ((G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) u)) =
      Fintype.card {x : G.neighborSet u // x ≠ ⟨v, hadj⟩} +
        Fintype.card {y : G.neighborSet v // y ≠ ⟨u, hadj.symm⟩} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (neighborSetContractVertexEquiv G hadj hdisj).symm
  have h1 : Fintype.card {x : G.neighborSet u // x = ⟨v, hadj⟩} = 1 := Fintype.card_unique
  have h2 : Fintype.card {y : G.neighborSet v // y = ⟨u, hadj.symm⟩} = 1 := Fintype.card_unique
  rw [← card_neighborSet_eq_degree, hcard,
    Fintype.card_subtype_compl (fun x : G.neighborSet u ↦ x = ⟨v, hadj⟩),
    Fintype.card_subtype_compl (fun y : G.neighborSet v ↦ y = ⟨u, hadj.symm⟩),
    h1, h2, card_neighborSet_eq_degree, card_neighborSet_eq_degree]
  have hu : 0 < G.degree u := hadj.degree_pos_left
  have hv : 0 < G.degree v := hadj.degree_pos_right
  omega

/-- Subtraction form of `SimpleGraph.degree_contractEdge_contractProj_of_disjoint`: when
`G.Adj u v` and `Disjoint (G.neighborSet u) (G.neighborSet v)`,
`(G.contractEdge s(u, v)).degree (contractProj s(u, v) u) = G.degree u + G.degree v - 2`. -/
theorem degree_contractEdge_contractProj_eq_of_disjoint
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v))
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    [Fintype ((G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) u))] :
    (G.contractEdge s(u, v)).degree (contractProj s(u, v) u) = G.degree u + G.degree v - 2 := by
  have h := degree_contractEdge_contractProj_of_disjoint hadj hdisj
  omega

/-- If `G.Adj u v`, `Disjoint (G.neighborSet u) (G.neighborSet v)`, `a ≤ G.degree u`, and
`b ≤ G.degree v`, then `a + b - 2 ≤ (G.contractEdge s(u, v)).degree (contractProj s(u, v) u)`. -/
theorem add_sub_two_le_degree_contractEdge_contractProj_of_disjoint {V : Type*}
    {G : SimpleGraph V} {u v : V} {a b : ℕ}
    (hadj : G.Adj u v) (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v))
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    [Fintype ((G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) u))]
    (hu : a ≤ G.degree u) (hv : b ≤ G.degree v) :
    a + b - 2 ≤ (G.contractEdge s(u, v)).degree (contractProj s(u, v) u) := by
  have h := degree_contractEdge_contractProj_of_disjoint hadj hdisj
  omega

/-- If `G.Adj u v`, `Disjoint (G.neighborSet u) (G.neighborSet v)`, `3 ≤ G.degree u`, and
`3 ≤ G.degree v`, then `4 ≤ (G.contractEdge s(u, v)).degree (contractProj s(u, v) u)`. -/
theorem four_le_degree_contractEdge_contractProj_of_disjoint {V : Type*} {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v))
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    [Fintype ((G.contractEdge s(u, v)).neighborSet (contractProj s(u, v) u))]
    (hu : 3 ≤ G.degree u) (hv : 3 ≤ G.degree v) :
    4 ≤ (G.contractEdge s(u, v)).degree (contractProj s(u, v) u) := by
  have h := add_sub_two_le_degree_contractEdge_contractProj_of_disjoint hadj hdisj hu hv
  omega

end DegreeFormulas

/-! ### 2. Lifting Simple Cycles Across an Edge Contraction -/

section CycleLifting

private lemma contractProj_out {V : Type*} {e : Sym2 V} (q : Quotient (edgeSetoid e)) :
    contractProj e (Quotient.out q) = q := by
  rw [contractProj_def, Quotient.out_eq]

private lemma adj_out_of_ne_contractProj {V : Type*} {G : SimpleGraph V} {u v : V}
    {q₁ q₂ : Quotient (edgeSetoid s(u, v))}
    (hq₁ : q₁ ≠ contractProj s(u, v) u) (hq₂ : q₂ ≠ contractProj s(u, v) u)
    (hadj : (G.contractEdge s(u, v)).Adj q₁ q₂) :
    G.Adj (Quotient.out q₁) (Quotient.out q₂) := by
  rw [contractEdge_adj_iff] at hadj
  rcases hadj with ⟨_, a, b, hab, ha, hb⟩
  have h₁ : Quotient.out q₁ ≠ u ∧ Quotient.out q₁ ≠ v :=
    ne_of_contractProj_ne_left (by simpa [contractProj_out] using hq₁)
  have h₂ : Quotient.out q₂ ≠ u ∧ Quotient.out q₂ ≠ v :=
    ne_of_contractProj_ne_left (by simpa [contractProj_out] using hq₂)
  have ha' : a = Quotient.out q₁ :=
    (contractProj_eq_iff_of_ne h₁.1 h₁.2).mp (ha.trans (contractProj_out q₁).symm)
  have hb' : b = Quotient.out q₂ :=
    (contractProj_eq_iff_of_ne h₂.1 h₂.2).mp (hb.trans (contractProj_out q₂).symm)
  rwa [← ha', ← hb']

private noncomputable def liftWalkNotMem {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {q₁ q₂ : Quotient (edgeSetoid s(u, v))} (p : (G.contractEdge s(u, v)).Walk q₁ q₂),
      contractProj s(u, v) u ∉ p.support → G.Walk (Quotient.out q₁) (Quotient.out q₂)
  | _, _, .nil, _ => Walk.nil
  | q₁, _, @Walk.cons _ _ _ q₂ _ hadj p', hnot =>
    have hq₁ : q₁ ≠ contractProj s(u, v) u := fun h ↦ hnot (h ▸ Walk.start_mem_support _)
    have hnot' : contractProj s(u, v) u ∉ p'.support :=
      fun h ↦ hnot (List.mem_cons_of_mem _ h)
    have hq₂ : q₂ ≠ contractProj s(u, v) u := fun h ↦ hnot' (h ▸ Walk.start_mem_support _)
    Walk.cons (adj_out_of_ne_contractProj hq₁ hq₂ hadj) (liftWalkNotMem p' hnot')

private lemma length_liftWalkNotMem {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {q₁ q₂ : Quotient (edgeSetoid s(u, v))} (p : (G.contractEdge s(u, v)).Walk q₁ q₂)
      (hnot : contractProj s(u, v) u ∉ p.support),
      (liftWalkNotMem p hnot).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hnot => by
    simp only [liftWalkNotMem, Walk.length_cons]
    rw [length_liftWalkNotMem p' _]

private lemma support_liftWalkNotMem {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {q₁ q₂ : Quotient (edgeSetoid s(u, v))} (p : (G.contractEdge s(u, v)).Walk q₁ q₂)
      (hnot : contractProj s(u, v) u ∉ p.support),
      (liftWalkNotMem p hnot).support = p.support.map Quotient.out
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hnot => by
    simp only [liftWalkNotMem, Walk.support_cons, List.map_cons]
    rw [support_liftWalkNotMem p' _]

private lemma notMem_support_liftWalkNotMem {V : Type*} {G : SimpleGraph V} {u v : V}
    {q₁ q₂ : Quotient (edgeSetoid s(u, v))} (p : (G.contractEdge s(u, v)).Walk q₁ q₂)
    (hnot : contractProj s(u, v) u ∉ p.support) :
    u ∉ (liftWalkNotMem p hnot).support ∧ v ∉ (liftWalkNotMem p hnot).support := by
  rw [support_liftWalkNotMem p hnot, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨q, hq, hqu⟩
    apply hnot
    have hmk : q = contractProj s(u, v) u := by
      rw [← contractProj_out q, hqu]
    rwa [← hmk]
  · rintro ⟨q, hq, hqv⟩
    apply hnot
    have hmk : q = contractProj s(u, v) u := by
      rw [← contractProj_out q, hqv, contractProj_pair_right]
    rwa [← hmk]

private lemma adj_contractProj_left_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : Quotient (edgeSetoid s(u, v))} (hq : q ≠ contractProj s(u, v) u) :
    (G.contractEdge s(u, v)).Adj (contractProj s(u, v) u) q ↔
      G.Adj u (Quotient.out q) ∨ G.Adj v (Quotient.out q) := by
  rw [contractEdge_adj_iff]
  have hq' : Quotient.out q ≠ u ∧ Quotient.out q ≠ v :=
    ne_of_contractProj_ne_left (by simpa [contractProj_out] using hq)
  constructor
  · rintro ⟨_, a, b, hab, ha, hb⟩
    have hb' : b = Quotient.out q :=
      (contractProj_eq_iff_of_ne hq'.1 hq'.2).mp (hb.trans (contractProj_out q).symm)
    subst hb'
    rcases contractProj_pair_eq_left_iff.mp ha with rfl | rfl
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (huq | hvq)
    · exact ⟨hq.symm, u, Quotient.out q, huq, rfl, contractProj_out q⟩
    · exact ⟨hq.symm, v, Quotient.out q, hvq, contractProj_pair_right u v, contractProj_out q⟩

private lemma adj_contractProj_right_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : Quotient (edgeSetoid s(u, v))} (hq : q ≠ contractProj s(u, v) u) :
    (G.contractEdge s(u, v)).Adj q (contractProj s(u, v) u) ↔
      G.Adj (Quotient.out q) u ∨ G.Adj (Quotient.out q) v := by
  rw [adj_comm, adj_contractProj_left_iff hq, adj_comm G u, adj_comm G v]

private lemma isCycle_cons_concat_of_notMem {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) {w : G.Walk b c} (hw : w.IsPath) (hca : G.Adj c a)
    (ha : a ∉ w.support) (hwlen : 1 ≤ w.length) :
    (Walk.cons hab (w.concat hca)).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · rw [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons, List.tail_cons,
      Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
    exact ⟨ha, hw.support_nodup⟩
  · rw [Walk.length_cons, Walk.length_concat]
    omega

private lemma isCycle_cons_concat_concat_of_notMem {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) {w : G.Walk b c} (hw : w.IsPath) (hcd : G.Adj c d) (hda : G.Adj d a)
    (ha : a ∉ w.support) (hd : d ∉ w.support) :
    (Walk.cons hab ((w.concat hcd).concat hda)).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · rw [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons, List.tail_cons,
      Walk.support_concat, Walk.support_concat, ← List.concat_eq_append, ← List.concat_eq_append,
      List.nodup_concat, List.nodup_concat]
    refine ⟨?_, hd, hw.support_nodup⟩
    simp only [List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (haw | rfl)
    · exact ha haw
    · exact hda.ne rfl
  · rw [Walk.length_cons, Walk.length_concat, Walk.length_concat]
    omega

/-- Any simple cycle in `G.contractEdge s(u, v)` whose support does not contain
`contractProj s(u, v) u` lifts to a simple cycle of the same length in `G`. -/
theorem exists_cycle_of_contractEdge_cycle_notMem {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : Quotient (edgeSetoid s(u, v))} {c : (G.contractEdge s(u, v)).Walk q q}
    (hc : c.IsCycle) (hnot : contractProj s(u, v) u ∉ c.support) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = c.length := by
  refine ⟨Quotient.out q, liftWalkNotMem c hnot, ?_, length_liftWalkNotMem c hnot⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · rw [Walk.support_tail_of_not_nil _ (by
        rw [Walk.not_nil_iff_lt_length, length_liftWalkNotMem]
        exact lt_of_lt_of_le (by omega) hc.three_le_length),
      support_liftWalkNotMem c hnot, ← List.map_tail]
    exact hc.support_nodup.map (Function.RightInverse.injective Quotient.out_eq)
  · rw [length_liftWalkNotMem]
    exact hc.three_le_length

/-- When `G.Adj u v`, any simple cycle `c` in `G.contractEdge s(u, v)` passing through
`contractProj s(u, v) u` lifts to a simple cycle in `G` either of length `c.length` or of length
`c.length + 1` traversing the edge `s(u, v)`. -/
theorem exists_cycle_of_contractEdge_cycle_mem {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {q : Quotient (edgeSetoid s(u, v))}
    {c : (G.contractEdge s(u, v)).Walk q q}
    (hc : c.IsCycle) (hmem : contractProj s(u, v) u ∈ c.support) :
    (∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = c.length) ∨
      (∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = c.length + 1 ∧ s(u, v) ∈ p.edges) := by
  classical
  let v₀ : Quotient (edgeSetoid s(u, v)) := contractProj s(u, v) u
  let c₁ : (G.contractEdge s(u, v)).Walk v₀ v₀ := c.rotate v₀ hmem
  have hc₁ : c₁.IsCycle := (Walk.isCycle_rotate hmem).mpr hc
  have hlen₁ : c₁.length = c.length := Walk.length_rotate c v₀ hmem
  cases hc₁_eq : c₁ with
  | nil =>
    exact False.elim (hc₁.not_nil (hc₁_eq ▸ Walk.Nil.nil))
  | @cons _ q₁ _ hadj₁ p₁ =>
    have hc₁' : (Walk.cons hadj₁ p₁).IsCycle := hc₁_eq ▸ hc₁
    have hp₁ : p₁.IsPath := (Walk.cons_isCycle_iff p₁ hadj₁).mp hc₁' |>.1
    have hlen_p₁ : p₁.length + 1 = c.length := by
      have h := congrArg Walk.length hc₁_eq
      rw [Walk.length_cons, hlen₁] at h
      exact h.symm
    have hp₁_not_nil : ¬ p₁.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      have h3 : 3 ≤ c.length := hc.three_le_length
      omega
    let p₂ := p₁.dropLast
    have hp₂ : p₂.IsPath := hp₁.dropLast
    have hadj₂ : (G.contractEdge s(u, v)).Adj p₁.penultimate v₀ := p₁.adj_penultimate hp₁_not_nil
    have hv₀_not_mem : v₀ ∉ p₂.support := by
      have hnodup : p₁.support.Nodup := hp₁.support_nodup
      rw [← Walk.support_dropLast_concat hp₁_not_nil, List.nodup_append] at hnodup
      intro hmem₂
      exact hnodup.2.2 v₀ hmem₂ v₀ (List.mem_singleton_self v₀) rfl
    have hq₁_ne : q₁ ≠ v₀ := fun h ↦ hv₀_not_mem (h ▸ p₂.start_mem_support)
    have hq₂_ne : p₁.penultimate ≠ v₀ :=
      fun h ↦ hv₀_not_mem (Eq.mp (congrArg (· ∈ p₂.support) h) p₂.end_mem_support)
    let w : G.Walk (Quotient.out q₁) (Quotient.out p₁.penultimate) :=
      liftWalkNotMem p₂ hv₀_not_mem
    have hw : w.IsPath := by
      rw [Walk.isPath_def, support_liftWalkNotMem]
      exact hp₂.support_nodup.map (Function.RightInverse.injective Quotient.out_eq)
    obtain ⟨hu_not_mem, hv_not_mem⟩ := notMem_support_liftWalkNotMem p₂ hv₀_not_mem
    have hw_len : w.length + 2 = c.length := by
      have hdl : p₂.length + 1 = p₁.length := Walk.length_dropLast_add_one hp₁_not_nil
      rw [length_liftWalkNotMem]
      omega
    have hw_pos : 1 ≤ w.length := by
      have h3 : 3 ≤ c.length := hc.three_le_length
      omega
    rcases (adj_contractProj_left_iff hq₁_ne).mp hadj₁ with hu₁ | hv₁ <;>
      rcases (adj_contractProj_right_iff hq₂_ne).mp hadj₂ with hx₂u | hx₂v
    · refine Or.inl ⟨u, Walk.cons hu₁ (w.concat hx₂u),
        isCycle_cons_concat_of_notMem hu₁ hw hx₂u hu_not_mem hw_pos, ?_⟩
      rw [Walk.length_cons, Walk.length_concat]
      omega
    · refine Or.inr ⟨u, Walk.cons hu₁ ((w.concat hx₂v).concat hadj.symm),
        isCycle_cons_concat_concat_of_notMem hu₁ hw hx₂v hadj.symm hu_not_mem hv_not_mem, ?_, ?_⟩
      · rw [Walk.length_cons, Walk.length_concat, Walk.length_concat]
        omega
      · simp [Walk.edges_cons, Walk.edges_concat, Sym2.eq_swap]
    · refine Or.inr ⟨v, Walk.cons hv₁ ((w.concat hx₂u).concat hadj),
        isCycle_cons_concat_concat_of_notMem hv₁ hw hx₂u hadj hv_not_mem hu_not_mem, ?_, ?_⟩
      · rw [Walk.length_cons, Walk.length_concat, Walk.length_concat]
        omega
      · simp [Walk.edges_cons, Walk.edges_concat]
    · refine Or.inl ⟨v, Walk.cons hv₁ (w.concat hx₂v),
        isCycle_cons_concat_of_notMem hv₁ hw hx₂v hv_not_mem hw_pos, ?_⟩
      rw [Walk.length_cons, Walk.length_concat]
      omega

/-- When `G.Adj u v`, every simple cycle `c` in `G.contractEdge s(u, v)` lifts to a simple cycle
in `G` either of length `c.length` or of length `c.length + 1` traversing the edge `s(u, v)`. -/
theorem exists_cycle_length_or_succ_of_contractEdge_cycle {V : Type*} {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) {q : Quotient (edgeSetoid s(u, v))}
    {c : (G.contractEdge s(u, v)).Walk q q} (hc : c.IsCycle) :
    (∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = c.length) ∨
      (∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = c.length + 1 ∧ s(u, v) ∈ p.edges) := by
  classical
  by_cases hmem : contractProj s(u, v) u ∈ c.support
  · exact exists_cycle_of_contractEdge_cycle_mem hadj hc hmem
  · exact Or.inl (exists_cycle_of_contractEdge_cycle_notMem hc hmem)

/-- When `G.Adj u v`, if `G.contractEdge s(u, v)` contains a simple cycle `c` and `G` contains no
simple cycle of length `c.length`, then `G` contains a simple cycle of length `c.length + 1`
traversing the edge `s(u, v)`. -/
theorem exists_cycle_succ_of_contractEdge_cycle_of_not_exists {V : Type*} {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) {q : Quotient (edgeSetoid s(u, v))}
    {c : (G.contractEdge s(u, v)).Walk q q} (hc : c.IsCycle)
    (hno : ¬ ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = c.length) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = c.length + 1 ∧ s(u, v) ∈ p.edges :=
  (exists_cycle_length_or_succ_of_contractEdge_cycle hadj hc).resolve_left hno

end CycleLifting

/-! ### 3. Edge Contraction on `cycleGraph 4` -/

section CycleGraphFour

/-- Explicit graph isomorphism `(cycleGraph 4).contractEdge s(0, 1) ≃g cycleGraph 3` showing that
contracting an edge of the $4$-cycle yields the $3$-cycle. -/
def contractEdgeCycleGraphFourIso : (cycleGraph 4).contractEdge s(0, 1) ≃g cycleGraph 3 :=
  let f : Fin 4 → Fin 3 := fun x ↦ if x.val = 0 then 0 else ⟨x.val - 1, by omega⟩
  let g : Fin 3 → Fin 4 := fun j ↦ if j.val = 0 then 0 else ⟨j.val + 1, by omega⟩
  { toEquiv :=
      { toFun := Quotient.lift f fun x y hxy ↦ by
          change (edgeSetoid s((0 : Fin 4), 1)).r x y at hxy
          rw [edgeSetoid_rel_iff, Sym2.eq_iff] at hxy
          fin_cases x <;> fin_cases y <;> simp_all [f]
        invFun := fun j ↦ contractProj s((0 : Fin 4), 1) (g j)
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          change contractProj s((0 : Fin 4), 1) (g (f x)) = contractProj s((0 : Fin 4), 1) x
          rw [contractProj_eq_iff, Sym2.eq_iff]
          fin_cases x <;> decide
        right_inv := fun j ↦ by
          fin_cases j <;> rfl }
    map_rel_iff' := by
      intro p q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep p
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      change (cycleGraph 3).Adj (f x) (f y) ↔
        ((cycleGraph 4).contractEdge s(0, 1)).Adj
          (contractProj s((0 : Fin 4), 1) x) (contractProj s((0 : Fin 4), 1) y)
      rw [contractEdge_adj_iff]
      simp_rw [ne_eq, contractProj_eq_iff, Sym2.eq_iff]
      have hraw : ∀ a b : Fin 4,
          (cycleGraph 3).Adj (f a) (f b) ↔
            ¬ (a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧
              ∃ u v : Fin 4, (cycleGraph 4).Adj u v ∧
                (u = a ∨ u = 0 ∧ a = 1 ∨ u = 1 ∧ a = 0) ∧
                (v = b ∨ v = 0 ∧ b = 1 ∨ v = 1 ∧ b = 0) := by
        decide
      exact hraw x y }

/-- Contracting an edge of `cycleGraph 4` yields a graph isomorphic to `completeGraph (Fin 3)`. -/
def contractEdgeCycleGraphFourTopIso :
    (cycleGraph 4).contractEdge s(0, 1) ≃g completeGraph (Fin 3) where
  toEquiv := contractEdgeCycleGraphFourIso.toEquiv
  map_rel_iff' := by
    intro p q
    change (⊤ : SimpleGraph (Fin 3)).Adj _ _ ↔ _
    rw [← cycleGraph_three_eq_top, contractEdgeCycleGraphFourIso.map_rel_iff']

/-- The contracted vertex set of `cycleGraph 4` along `s(0, 1)` has cardinality `3 = 4 - 1`. -/
theorem natCard_quotient_edgeSetoid_fin_four :
    Nat.card (Quotient (edgeSetoid s((0 : Fin 4), 1))) = 3 := by
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  have h := hadj.natCard_quotient_edgeSetoid_add_one
  rw [Nat.card_fin] at h
  omega

/-- In `(cycleGraph 4).contractEdge s(0, 1)`, the contracted vertex `contractProj s(0, 1) 0` has
degree `2 = 2 + 2 - 2`, instantiating the triangle-free contracted-vertex degree formula. -/
theorem ncard_neighborSet_contractEdge_cycleGraph_four_zero :
    (((cycleGraph 4).contractEdge s(0, 1)).neighborSet (contractProj s((0 : Fin 4), 1) 0)).ncard =
      2 := by
  classical
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  have hdisj : Disjoint ((cycleGraph 4).neighborSet 0) ((cycleGraph 4).neighborSet 1) :=
    Set.disjoint_left.mpr (by decide)
  have h := degree_contractEdge_contractProj_eq_of_disjoint hadj hdisj
  have hd0 : (cycleGraph 4).degree 0 = 2 := cycleGraph_degree_three_le
  have hd1 : (cycleGraph 4).degree 1 = 2 := cycleGraph_degree_three_le
  rw [ncard_neighborSet]
  omega

/-- In `(cycleGraph 4).contractEdge s(0, 1)`, the uncontracted vertex `2` retains degree `2`,
instantiating `SimpleGraph.degree_contractEdge_of_ne_of_disjoint`. -/
theorem ncard_neighborSet_contractEdge_cycleGraph_four_two :
    (((cycleGraph 4).contractEdge s(0, 1)).neighborSet (contractProj s((0 : Fin 4), 1) 2)).ncard =
      2 := by
  classical
  have hdisj : Disjoint ((cycleGraph 4).neighborSet 0) ((cycleGraph 4).neighborSet 1) :=
    Set.disjoint_left.mpr (by decide)
  rw [ncard_neighborSet, degree_contractEdge_of_ne_of_disjoint hdisj (by decide) (by decide)]
  exact cycleGraph_degree_three_le

/-- Lifting the $3$-cycle of `(cycleGraph 4).contractEdge s(0, 1)` yields a $4$-cycle in
`cycleGraph 4` traversing `s(0, 1)`. -/
theorem exists_cycle_length_four_of_contractEdge_cycleGraph_four :
    ∃ (x : Fin 4) (p : (cycleGraph 4).Walk x x),
      p.IsCycle ∧ p.length = 4 ∧ s((0 : Fin 4), 1) ∈ p.edges := by
  let c : ((cycleGraph 4).contractEdge s(0, 1)).Walk
      (contractEdgeCycleGraphFourIso.symm 0) (contractEdgeCycleGraphFourIso.symm 0) :=
    (cycleGraph.cycle 0).map contractEdgeCycleGraphFourIso.symm.toHom
  have hc : c.IsCycle := cycleGraph.isCycle_cycle.map contractEdgeCycleGraphFourIso.symm.injective
  have hlen : c.length = 3 := by simp [c]
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  have hpar : ∀ {a b : Fin 4}, (cycleGraph 4).Adj a b → a.val % 2 ≠ b.val % 2 := by decide
  have hno : ¬ ∃ (y : Fin 4) (q : (cycleGraph 4).Walk y y), q.IsCycle ∧ q.length = 3 := by
    rintro ⟨y, q, _, hqlen⟩
    cases q with
    | nil => simp at hqlen
    | @cons _ y₁ _ h₁ q₁ =>
      cases q₁ with
      | nil => simp at hqlen
      | @cons _ y₂ _ h₂ q₂ =>
        cases q₂ with
        | nil => simp at hqlen
        | @cons _ y₃ _ h₃ q₃ =>
          cases q₃ with
          | cons _ _ => simp at hqlen
          | nil =>
            have p₁ := hpar h₁
            have p₂ := hpar h₂
            have p₃ := hpar h₃
            omega
  obtain ⟨x, p, hp, hplen, hedge⟩ :=
    exists_cycle_succ_of_contractEdge_cycle_of_not_exists hadj hc (hlen.symm ▸ hno)
  rw [hlen] at hplen
  exact ⟨x, p, hp, hplen, hedge⟩

end CycleGraphFour

end SimpleGraph
