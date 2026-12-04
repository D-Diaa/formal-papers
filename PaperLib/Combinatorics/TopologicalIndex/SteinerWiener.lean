/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SteinerDistance.Basic
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Data.Fintype.Powerset

/-!
# Distance-Based Topological Indices: The Steiner Wiener Index

Theory (under standard Lean axioms) of the $m$-th **Steiner Wiener index**
$SW_m(G) = \sum_{S \subseteq V,\, |S| = m} d_G(S)$ (Li–Mao–Gutman) on finite simple graphs
`G : SimpleGraph V` (`[Fintype V]`):

1. **Definition and basic API**: `SimpleGraph.steinerWienerIndex` defined as the sum of
   Steiner distances `PaperLib.SimpleGraph.steinerDist G (S : Set V)` over `m`-element vertex
   subsets `S ⊆ V`, with definitional unfolding (`steinerWienerIndex_def`), subtype-sum
   presentation (`steinerWienerIndex_eq_sum_subtype`), vanishing at `m = 0` and `m = 1`
   (`steinerWienerIndex_zero`, `steinerWienerIndex_one`), vanishing when `Fintype.card V < m`
   (`steinerWienerIndex_eq_zero_of_card_lt`), on subsingletons
   (`steinerWienerIndex_eq_zero_of_subsingleton`), and on edgeless graphs
   (`bot_steinerWienerIndex`), graph isomorphism invariance (`Iso.steinerWienerIndex_eq`), and
   supergraph antitonicity (`Connected.steinerWienerIndex_anti`).
2. **Bounds, complete-graph formula, and equivalence with the Wiener index**: universal lower
   bound `(Fintype.card V).choose m * (m - 1) ≤ G.steinerWienerIndex m` for connected graphs and
   `1 ≤ m` (`Connected.steinerWienerIndex_lower_bound`), exact complete-graph evaluation
   `(⊤ : SimpleGraph V).steinerWienerIndex m = (Fintype.card V).choose m * (m - 1)`
   (`steinerWienerIndex_top`), and exact coincidence at `m = 2` with the classical Wiener index
   for connected graphs (`Connected.steinerWienerIndex_two_eq_wienerIndex`).
3. **Concrete evaluations and sharpness witnesses**: exact values on `K₄` at order `3`
   (`steinerWienerIndex_top_fin_four_three`), `P₃` at order `2`
   (`steinerWienerIndex_pathGraph_three_two`), `P₄` at order `3`
   (`steinerWienerIndex_pathGraph_four_three`), and `K̄₄` at order `3`
   (`steinerWienerIndex_bot_fin_four_three`).

## Main declarations

- `SimpleGraph.steinerWienerIndex`, `SimpleGraph.steinerWienerIndex_def`,
  `SimpleGraph.steinerWienerIndex_eq_sum_subtype`, `SimpleGraph.steinerWienerIndex_zero`,
  `SimpleGraph.steinerWienerIndex_one`, `SimpleGraph.steinerWienerIndex_eq_zero_of_card_lt`,
  `SimpleGraph.steinerWienerIndex_eq_zero_of_subsingleton`, `SimpleGraph.bot_steinerWienerIndex`,
  `SimpleGraph.Iso.steinerWienerIndex_eq`, `SimpleGraph.Connected.steinerWienerIndex_anti`.
- `SimpleGraph.Connected.steinerWienerIndex_lower_bound`, `SimpleGraph.steinerWienerIndex_top`,
  `SimpleGraph.Connected.steinerWienerIndex_two_eq_wienerIndex`.
- `SimpleGraph.steinerWienerIndex_top_fin_four_three`,
  `SimpleGraph.steinerWienerIndex_pathGraph_three_two`,
  `SimpleGraph.steinerWienerIndex_pathGraph_four_three`,
  `SimpleGraph.steinerWienerIndex_bot_fin_four_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Definition and Basic API -/

section Basic

variable {V W : Type*}

/-- The **`m`-th Steiner Wiener index** of a finite simple graph `G`, defined as the sum of
Steiner distances `PaperLib.SimpleGraph.steinerDist G (S : Set V)` over all `m`-element vertex
subsets `S ⊆ V`. -/
noncomputable def steinerWienerIndex (G : SimpleGraph V) [Fintype V] (m : ℕ) : ℕ :=
  ∑ S ∈ (Finset.univ : Finset V).powersetCard m,
    PaperLib.SimpleGraph.steinerDist G (S : Set V)

/-- Definitional expansion of `SimpleGraph.steinerWienerIndex`. -/
theorem steinerWienerIndex_def (G : SimpleGraph V) [Fintype V] (m : ℕ) :
    G.steinerWienerIndex m =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard m,
        PaperLib.SimpleGraph.steinerDist G (S : Set V) := by
  rfl

/-- The `m`-th Steiner Wiener index expressed as a `Fintype` sum over the subtype of `m`-element
vertex subsets `{S : Finset V // S.card = m}`. -/
theorem steinerWienerIndex_eq_sum_subtype (G : SimpleGraph V) [Fintype V] (m : ℕ) :
    G.steinerWienerIndex m =
      ∑ S : {S : Finset V // S.card = m},
        PaperLib.SimpleGraph.steinerDist G (S.1 : Set V) := by
  rw [steinerWienerIndex_def, ← Finset.sum_coe_sort ((Finset.univ : Finset V).powersetCard m)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powersetCard_univ)
    _ _ fun _ ↦ rfl

/-- The `0`-th Steiner Wiener index of any finite simple graph is `0`. -/
@[simp]
theorem steinerWienerIndex_zero (G : SimpleGraph V) [Fintype V] :
    G.steinerWienerIndex 0 = 0 := by
  rw [steinerWienerIndex_def, Finset.powersetCard_zero, Finset.sum_singleton]
  simp

/-- The `1`-st Steiner Wiener index of any finite simple graph is `0`. -/
@[simp]
theorem steinerWienerIndex_one (G : SimpleGraph V) [Fintype V] :
    G.steinerWienerIndex 1 = 0 := by
  rw [steinerWienerIndex_def, Finset.powersetCard_one, Finset.sum_map]
  simp

/-- When `m` exceeds the number of vertices of `G`, the `m`-th Steiner Wiener index vanishes. -/
theorem steinerWienerIndex_eq_zero_of_card_lt (G : SimpleGraph V) [Fintype V] {m : ℕ}
    (hm : Fintype.card V < m) : G.steinerWienerIndex m = 0 := by
  rw [steinerWienerIndex_def,
    Finset.powersetCard_eq_empty.mpr (by simpa [Finset.card_univ] using hm), Finset.sum_empty]

/-- Any graph on a subsingleton vertex type has `m`-th Steiner Wiener index `0` for every `m`. -/
@[simp]
theorem steinerWienerIndex_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (m : ℕ) : G.steinerWienerIndex m = 0 := by
  rw [steinerWienerIndex_def]
  exact Finset.sum_eq_zero fun S _ ↦
    PaperLib.SimpleGraph.steinerDist_eq_zero_of_subsingleton Set.subsingleton_of_subsingleton

private lemma bot_steinerDist (S : Set V) :
    PaperLib.SimpleGraph.steinerDist (⊥ : SimpleGraph V) S = 0 := by
  rcases S.subsingleton_or_nontrivial with hsub | hnt
  · exact PaperLib.SimpleGraph.steinerDist_eq_zero_of_subsingleton hsub
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    have hemp : {n : ℕ | ∃ H : (⊥ : SimpleGraph V).Subgraph,
        H.Connected ∧ H.verts.Finite ∧ S ⊆ H.verts ∧ H.edgeSet.ncard = n} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun _ ⟨H, hconn, _, hSH, _⟩ ↦ ?_
      obtain ⟨p⟩ := hconn ⟨x, hSH hx⟩ ⟨y, hSH hy⟩
      cases p with
      | nil => exact hxy rfl
      | cons hadj _ => exact (H.adj_sub hadj).elim
    rw [PaperLib.SimpleGraph.steinerDist_def, hemp, Nat.sInf_empty]

/-- The edgeless graph `⊥` has `m`-th Steiner Wiener index `0` for every `m`. -/
@[simp]
theorem bot_steinerWienerIndex [Fintype V] (m : ℕ) :
    (⊥ : SimpleGraph V).steinerWienerIndex m = 0 := by
  rw [steinerWienerIndex_def]
  exact Finset.sum_eq_zero fun S _ ↦ bot_steinerDist (S : Set V)

/-- Graph isomorphisms preserve the Steiner Wiener index. -/
theorem Iso.steinerWienerIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    G.steinerWienerIndex m = H.steinerWienerIndex m := by
  rw [steinerWienerIndex_def, steinerWienerIndex_def]
  have huniv : (Finset.univ : Finset W) = (Finset.univ : Finset V).map e.toEquiv.toEmbedding := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_map, true_and, true_iff]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  rw [huniv, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  exact (PaperLib.SimpleGraph.Iso.steinerDist_coe_map e S).symm

/-- Adding edges to a connected finite simple graph `G` can only decrease or preserve its `m`-th
Steiner Wiener index. -/
theorem Connected.steinerWienerIndex_anti {G G' : SimpleGraph V} [Fintype V] (hle : G ≤ G')
    (hG : G.Connected) (m : ℕ) :
    G'.steinerWienerIndex m ≤ G.steinerWienerIndex m := by
  rw [steinerWienerIndex_def, steinerWienerIndex_def]
  exact Finset.sum_le_sum fun S _ ↦
    PaperLib.SimpleGraph.Connected.steinerDist_anti hle hG S.finite_toSet

end Basic

/-! ### 2. Lower Bound, Complete-Graph Formula, and Equivalence with the Wiener Index -/

section MainTheorems

variable {V : Type*}

/-- Universal lower bound on the `m`-th Steiner Wiener index of a connected finite simple graph
`G` for `1 ≤ m`: `(Fintype.card V).choose m * (m - 1) ≤ G.steinerWienerIndex m`. -/
theorem Connected.steinerWienerIndex_lower_bound {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card V).choose m * (m - 1) ≤ G.steinerWienerIndex m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [steinerWienerIndex_def]
  calc
    (Fintype.card V).choose (k + 1) * (k + 1 - 1)
        = ∑ _S ∈ (Finset.univ : Finset V).powersetCard (k + 1), k := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul,
            Nat.add_sub_cancel]
    _ ≤ ∑ S ∈ (Finset.univ : Finset V).powersetCard (k + 1),
        PaperLib.SimpleGraph.steinerDist G (S : Set V) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hcard : (S : Set V).ncard = k + 1 := by
            rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp hS).2]
          simpa [hcard] using
            PaperLib.SimpleGraph.Connected.ncard_sub_one_le_steinerDist hG S.finite_toSet

/-- The `m`-th Steiner Wiener index of the complete graph `⊤ : SimpleGraph V` equals
`(Fintype.card V).choose m * (m - 1)`. -/
theorem steinerWienerIndex_top [Fintype V] (m : ℕ) :
    (⊤ : SimpleGraph V).steinerWienerIndex m = (Fintype.card V).choose m * (m - 1) := by
  rw [steinerWienerIndex_def]
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard m,
      PaperLib.SimpleGraph.steinerDist (⊤ : SimpleGraph V) (S : Set V) = m - 1 := fun S hS ↦ by
    rw [PaperLib.SimpleGraph.steinerDist_top_coe, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, smul_eq_mul]

/-- For any connected finite simple graph `G`, the `2`-nd Steiner Wiener index coincides with the
classical Wiener index `G.wienerIndex`. -/
theorem Connected.steinerWienerIndex_two_eq_wienerIndex {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) : G.steinerWienerIndex 2 = G.wienerIndex := by
  classical
  rw [steinerWienerIndex_def, wienerIndex_eq_sum_sym2]
  let f : Sym2 V → ℕ := Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩
  change ∑ S ∈ (Finset.univ : Finset V).powersetCard 2,
      PaperLib.SimpleGraph.steinerDist G (S : Set V) =
    ∑ e : Sym2 V, f e
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Sym2 V)) (fun e ↦ ¬ e.IsDiag)]
  have hdiag : ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ ¬ e.IsDiag), f e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hde : e.IsDiag := by simpa using (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hde
      subst hde
      exact G.dist_self
  rw [hdiag, add_zero]
  refine (Finset.sum_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_ ?_).symm
  · intro e he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    exact Finset.mem_powersetCard_univ.mpr (Sym2.card_toFinset_of_not_isDiag e hnd)
  · intro e₁ he₁ e₂ he₂ heq
    have hnd₁ : ¬ e₁.IsDiag := (Finset.mem_filter.mp he₁).2
    have hnd₂ : ¬ e₂.IsDiag := (Finset.mem_filter.mp he₂).2
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    rw [Sym2.mk_isDiag_iff] at hnd₁ hnd₂
    rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
    have ha : a = c ∨ a = d := by
      have hmem : a ∈ ({c, d} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
      simpa using hmem
    have hb : b = c ∨ b = d := by
      have hmem : b ∈ ({c, d} : Finset V) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simpa using hmem
    rw [Sym2.eq_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hnd₁
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hnd₁
  · intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    refine ⟨s(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Sym2.toFinset_mk_eq⟩
    simpa [Sym2.mk_isDiag_iff] using hxy
  · intro e _
    induction e using Sym2.ind with | _ u v =>
    change Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ s(u, v) =
      PaperLib.SimpleGraph.steinerDist G ((s(u, v).toFinset : Finset V) : Set V)
    rw [Sym2.lift_mk, Sym2.toFinset_mk_eq, Finset.coe_insert, Finset.coe_singleton,
      PaperLib.SimpleGraph.Connected.steinerDist_pair_eq_dist hG u v]

end MainTheorems

/-! ### 3. Concrete Evaluations and Sharpness Witnesses -/

section Witnesses

/-- Concrete complete-graph evaluation: `(⊤ : SimpleGraph (Fin 4)).steinerWienerIndex 3 = 8`. -/
theorem steinerWienerIndex_top_fin_four_three :
    (⊤ : SimpleGraph (Fin 4)).steinerWienerIndex 3 = 8 := by
  rw [steinerWienerIndex_top]
  decide

/-- Concrete `m = 2` evaluation on `P₃`: `(pathGraph 3).steinerWienerIndex 2 = 4`. -/
theorem steinerWienerIndex_pathGraph_three_two :
    (pathGraph 3).steinerWienerIndex 2 = 4 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  rw [hconn.steinerWienerIndex_two_eq_wienerIndex, wienerIndex_pathGraph 2]
  decide

/-- Concrete `m = 3` evaluation on `P₄`: `(pathGraph 4).steinerWienerIndex 3 = 10` (strictly
exceeding the connected lower bound `4.choose 3 * (3 - 1) = 8`). -/
theorem steinerWienerIndex_pathGraph_four_three :
    (pathGraph 4).steinerWienerIndex 3 = 10 := by
  rw [steinerWienerIndex_def]
  have hpow : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 4))) := by
    decide
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : PaperLib.SimpleGraph.steinerDist (pathGraph 4)
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 2 := by
    rw [PaperLib.SimpleGraph.steinerDist_pathGraph_coe _ ⟨0, by decide⟩]
    decide
  have h2 : PaperLib.SimpleGraph.steinerDist (pathGraph 4)
      (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) = 3 := by
    rw [PaperLib.SimpleGraph.steinerDist_pathGraph_coe _ ⟨0, by decide⟩]
    decide
  have h3 : PaperLib.SimpleGraph.steinerDist (pathGraph 4)
      (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) = 3 := by
    rw [PaperLib.SimpleGraph.steinerDist_pathGraph_coe _ ⟨0, by decide⟩]
    decide
  have h4 : PaperLib.SimpleGraph.steinerDist (pathGraph 4)
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) = 2 := by
    rw [PaperLib.SimpleGraph.steinerDist_pathGraph_coe _ ⟨1, by decide⟩]
    decide
  rw [h1, h2, h3, h4]
  decide

/-- Concrete disconnected sharpness witness: `(⊥ : SimpleGraph (Fin 4)).steinerWienerIndex 3 = 0`
(showing connectedness cannot be dropped from `Connected.steinerWienerIndex_lower_bound`). -/
theorem steinerWienerIndex_bot_fin_four_three :
    (⊥ : SimpleGraph (Fin 4)).steinerWienerIndex 3 = 0 :=
  bot_steinerWienerIndex 3

end Witnesses

end SimpleGraph
