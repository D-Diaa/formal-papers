/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Independent Mutual-Visibility Number, Small-Diameter Graphs, Cycles, and Trees

This module develops the independent mutual-visibility number $\mu_{\mathrm{i}}(G)$ of a simple
graph, its exact coincidence with the independence number $\alpha(G)$ on graphs of diameter at most
$3$, exact evaluations for cycles $C_k$ and trees, and non-vacuity and sharpness witnesses:

1. **Independent mutual-visibility number (`PaperLib.SimpleGraph.indepMutualVisibilityNumber`)**:
   maximum cardinality of a finite independent mutual-visibility set of `G` (totalized to `0` if
   unbounded), attainment on finite graphs, upper bounds against
   `PaperLib.SimpleGraph.mutualVisibilityNumber`, `indepNum`, and `Nat.card V`, isomorphism
   invariance, and exact evaluations on `⊤` and `⊥`.
2. **Small-diameter characterization ($\mathrm{diam}(G) \le 3$)**:
   every independent set in a graph with `G.ediam ≤ 3` is a mutual-visibility set
   (`PaperLib.SimpleGraph.IsIndepSet.isMutualVisibilitySet_of_ediam_le_three`), yielding
   `indepMutualVisibilityNumber G = G.indepNum` whenever `G.ediam ≤ 3` (or `G.Connected` and
   `G.diam ≤ 3`).
3. **Cycles $C_k$ and trees**:
   exact evaluation `mutualVisibilityNumber (cycleGraph k) = 3` for all `3 ≤ k`,
   `indepMutualVisibilityNumber (cycleGraph k) = 3` for all `6 ≤ k`, and the tree formula
   `indepMutualVisibilityNumber G = G.leafSet.ncard = mutualVisibilityNumber G` for finite trees
   with at least `3` vertices.
4. **Concrete non-vacuity and sharpness witnesses**:
   - `pathGraph 5` (diameter `4`): `indepMutualVisibilityNumber = 2 < 3 = indepNum`;
   - `cycleGraph 6`: `indepMutualVisibilityNumber = 3`;
   - `cycleGraph 5`: `indepMutualVisibilityNumber = 2 < 3 = mutualVisibilityNumber`;
   - `pathGraph 2` ($2$-vertex tree):
     `indepMutualVisibilityNumber = 1 < 2 = mutualVisibilityNumber`;
   - `(⊥ : SimpleGraph (Fin 2))`:
     `diam = 0 ≤ 3` yet `indepMutualVisibilityNumber = 1 < 2 = indepNum`.

## Main declarations

- **Definition & basic API**: `PaperLib.SimpleGraph.indepMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_def`,
  `PaperLib.SimpleGraph.card_le_indepMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.ncard_le_indepMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.exists_isIndepSet_isMutualVisibilitySet_ncard_eq`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_le_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_le_indepNum`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_le_min`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_le_card`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_of_isEmpty`,
  `PaperLib.SimpleGraph.one_le_indepMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.Iso.indepMutualVisibilityNumber_eq`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_top`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_bot`.
- **Small-diameter characterization**:
  `PaperLib.SimpleGraph.IsIndepSet.isMutualVisibilitySet_of_ediam_le_three`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_eq_indepNum_of_ediam_le_three`,
  `PaperLib.SimpleGraph.IsIndepSet.isMutualVisibilitySet_of_diam_le_three`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_eq_indepNum_of_diam_le_three`.
- **Cycles & trees**:
  `PaperLib.SimpleGraph.mutualVisibilityNumber_cycleGraph`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_cycleGraph_of_six_le`,
  `PaperLib.SimpleGraph.IsTree.indepMutualVisibilityNumber_eq_ncard_leafSet`,
  `PaperLib.SimpleGraph.IsTree.indepMutualVisibilityNumber_eq_mutualVisibilityNumber`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_pathGraph_five`,
  `PaperLib.SimpleGraph.indepNum_pathGraph_five`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_lt_indepNum_pathGraph_five`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_cycleGraph_six`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_cycleGraph_five`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_lt_mutualVisibilityNumber_cycleGraph_five`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_pathGraph_two`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_pathGraph_two_lt`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_lt_indepNum_bot_fin_two`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Independent Mutual-Visibility Number and Basic API -/

section IndepMutualVisibilityNumber

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *independent mutual-visibility number* `indepMutualVisibilityNumber G`
($\mu_{\mathrm{i}}(G)$): the maximum cardinality of a finite independent mutual-visibility set
of `G` (totalized to `0` if unbounded). -/
@[expose]
noncomputable def indepMutualVisibilityNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
    G.IsMutualVisibilitySet (S : Set V)}

/-- Definitional expansion of `PaperLib.SimpleGraph.indepMutualVisibilityNumber`. -/
lemma indepMutualVisibilityNumber_def (G : SimpleGraph V) :
    indepMutualVisibilityNumber G =
      sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
        G.IsMutualVisibilitySet (S : Set V)} :=
  rfl

private lemma bddAbove_imvCardSet (G : SimpleGraph V) [Finite V] :
    BddAbove {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
      G.IsMutualVisibilitySet (S : Set V)} := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, h, _, _⟩ ↦ h ▸ Finset.card_le_univ S⟩

private lemma nonempty_imvCardSet (G : SimpleGraph V) :
    {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
      G.IsMutualVisibilitySet (S : Set V)}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simp [Set.pairwise_empty], by simp⟩

private lemma nat_sSup_le {S : Set ℕ} {k : ℕ} (h : ∀ n ∈ S, n ≤ k) : sSup S ≤ k := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma iso_isIndepSet_image_iff (e : G ≃g H) {S : Set V} :
    H.IsIndepSet (e '' S) ↔ G.IsIndepSet S := by
  refine ⟨fun h u hu v hv huv hadj ↦
      h (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)
        (e.injective.ne huv) (e.map_adj_iff.mpr hadj),
    fun h _ ⟨u, hu, hux⟩ _ ⟨v, hv, hvy⟩ huv hadj ↦ ?_⟩
  subst hux hvy
  exact h hu hv (e.injective.ne_iff.mp huv) (e.map_adj_iff.mp hadj)

/-- The cardinality of any finite independent mutual-visibility set is at most
`indepMutualVisibilityNumber G`. -/
theorem card_le_indepMutualVisibilityNumber [Finite V] {S : Finset V}
    (hInd : G.IsIndepSet (S : Set V)) (hMV : G.IsMutualVisibilitySet (S : Set V)) :
    S.card ≤ indepMutualVisibilityNumber G :=
  le_csSup (bddAbove_imvCardSet G) ⟨S, rfl, hInd, hMV⟩

/-- On a finite vertex type, the `ncard` of any independent mutual-visibility set is at most
`indepMutualVisibilityNumber G`. -/
theorem ncard_le_indepMutualVisibilityNumber [Finite V] {S : Set V}
    (hInd : G.IsIndepSet S) (hMV : G.IsMutualVisibilitySet S) :
    S.ncard ≤ indepMutualVisibilityNumber G := by
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact card_le_indepMutualVisibilityNumber (by simpa using hInd) (by simpa using hMV)

/-- Every finite graph admits an independent mutual-visibility set attaining
`indepMutualVisibilityNumber G`. -/
theorem exists_isIndepSet_isMutualVisibilitySet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsIndepSet S ∧ G.IsMutualVisibilitySet S ∧
      S.ncard = indepMutualVisibilityNumber G := by
  obtain ⟨S, hcard, hInd, hMV⟩ :=
    Nat.sSup_mem (nonempty_imvCardSet G) (bddAbove_imvCardSet G)
  exact ⟨S, hInd, hMV, by rw [Set.ncard_coe_finset, hcard, ← indepMutualVisibilityNumber_def]⟩

/-- On a finite vertex type, `indepMutualVisibilityNumber G ≤ mutualVisibilityNumber G`. -/
theorem indepMutualVisibilityNumber_le_mutualVisibilityNumber [Finite V] (G : SimpleGraph V) :
    indepMutualVisibilityNumber G ≤ mutualVisibilityNumber G := by
  rw [indepMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, _, hMV⟩
  exact PaperLib.SimpleGraph.IsMutualVisibilitySet.card_le_mutualVisibilityNumber hMV

/-- On a finite vertex type, `indepMutualVisibilityNumber G ≤ G.indepNum`. -/
theorem indepMutualVisibilityNumber_le_indepNum [Finite V] (G : SimpleGraph V) :
    indepMutualVisibilityNumber G ≤ G.indepNum := by
  rw [indepMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hInd, _⟩
  exact IsIndepSet.card_le_indepNum hInd

/-- On a finite vertex type,
`indepMutualVisibilityNumber G ≤ min (mutualVisibilityNumber G) G.indepNum`. -/
theorem indepMutualVisibilityNumber_le_min [Finite V] (G : SimpleGraph V) :
    indepMutualVisibilityNumber G ≤ min (mutualVisibilityNumber G) G.indepNum :=
  le_min (indepMutualVisibilityNumber_le_mutualVisibilityNumber G)
    (indepMutualVisibilityNumber_le_indepNum G)

/-- On a finite vertex type, `indepMutualVisibilityNumber G ≤ Nat.card V`. -/
theorem indepMutualVisibilityNumber_le_card [Finite V] (G : SimpleGraph V) :
    indepMutualVisibilityNumber G ≤ Nat.card V :=
  (indepMutualVisibilityNumber_le_mutualVisibilityNumber G).trans (mutualVisibilityNumber_le_card G)

/-- On an empty vertex type, `indepMutualVisibilityNumber G = 0`. -/
@[simp] theorem indepMutualVisibilityNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    indepMutualVisibilityNumber G = 0 := by
  simpa using indepMutualVisibilityNumber_le_card G

/-- On any finite nonempty graph, `1 ≤ indepMutualVisibilityNumber G`. -/
theorem one_le_indepMutualVisibilityNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ indepMutualVisibilityNumber G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using ncard_le_indepMutualVisibilityNumber (Set.pairwise_singleton v _)
    (G.isMutualVisibilitySet_singleton v)

/-- Graph isomorphisms preserve `indepMutualVisibilityNumber`. -/
theorem Iso.indepMutualVisibilityNumber_eq (e : G ≃g H) :
    indepMutualVisibilityNumber G = indepMutualVisibilityNumber H := by
  rw [indepMutualVisibilityNumber_def, indepMutualVisibilityNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hInd, hMV⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact (iso_isIndepSet_image_iff e).mpr hInd
    · rw [Finset.coe_map]
      exact e.isMutualVisibilitySet_image_iff.mpr hMV
  · rintro ⟨T, rfl, hInd, hMV⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact (iso_isIndepSet_image_iff e.symm).mpr hInd
    · rw [Finset.coe_map]
      exact e.symm.isMutualVisibilitySet_image_iff.mpr hMV

/-- On any finite nonempty vertex type, `indepMutualVisibilityNumber (⊤ : SimpleGraph V) = 1`. -/
@[simp] theorem indepMutualVisibilityNumber_top [Nonempty V] [Finite V] :
    indepMutualVisibilityNumber (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_indepMutualVisibilityNumber ⊤)
  rw [indepMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hInd, _⟩
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  exact hInd ha hb hab ((top_adj a b).mpr hab)

/-- On any finite nonempty vertex type, `indepMutualVisibilityNumber (⊥ : SimpleGraph V) = 1`. -/
@[simp] theorem indepMutualVisibilityNumber_bot [Nonempty V] [Finite V] :
    indepMutualVisibilityNumber (⊥ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_indepMutualVisibilityNumber ⊥)
  rw [indepMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, _, hMV⟩
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  obtain ⟨p, _, _⟩ := hMV ha hb
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

end IndepMutualVisibilityNumber

/-! ### 2. Small-Diameter Characterization ($\mathrm{diam}(G) \le 3$) -/

section SmallDiameter

variable {V : Type*} {G : SimpleGraph V}

/-- When `G.ediam ≤ 3`, every independent set of `G` is a mutual-visibility set. -/
theorem IsIndepSet.isMutualVisibilitySet_of_ediam_le_three {S : Set V}
    (hdiam : G.ediam ≤ 3) (hInd : G.IsIndepSet S) : G.IsMutualVisibilitySet S := by
  intro u v hu hv
  by_cases huv : u = v
  · exact huv ▸ G.isMutualVisible_self S u
  · have hnadj : ¬ G.Adj u v := hInd hu hv huv
    have hle3 : G.edist u v ≤ 3 := G.edist_le_ediam.trans hdiam
    have hne_top : G.edist u v ≠ ⊤ := (lt_of_le_of_lt hle3 (by decide : (3 : ℕ∞) < ⊤)).ne
    obtain ⟨p, hlen⟩ := (edist_ne_top_iff_reachable.mp hne_top).exists_walk_length_eq_edist
    have hplen : p.length ≤ 3 := by
      have : (p.length : ℕ∞) ≤ 3 := hlen.symm ▸ hle3
      exact_mod_cast this
    refine ⟨p, hlen, fun x hx hxS ↦ ?_⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ m _ h₁ q =>
      cases q with
      | nil => exact hnadj h₁
      | @cons _ m₂ _ h₂ r =>
        cases r with
        | nil =>
          rw [Walk.internalVertices_cons_cons_nil] at hx
          rcases List.mem_singleton.mp hx with rfl
          exact hInd hu hxS h₁.ne h₁
        | @cons _ m₃ _ h₃ s =>
          cases s with
          | nil =>
            have hint : (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil))).internalVertices =
                [m, m₂] := rfl
            rw [hint, List.mem_cons, List.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hInd hu hxS h₁.ne h₁
            · exact hInd hv hxS h₃.symm.ne h₃.symm
          | cons _ _ =>
            simp only [Walk.length_cons] at hplen
            omega

/-- For every finite graph with `G.ediam ≤ 3`, `indepMutualVisibilityNumber G = G.indepNum`. -/
theorem indepMutualVisibilityNumber_eq_indepNum_of_ediam_le_three [Finite V]
    (hdiam : G.ediam ≤ 3) : indepMutualVisibilityNumber G = G.indepNum := by
  refine le_antisymm (indepMutualVisibilityNumber_le_indepNum G) ?_
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact card_le_indepMutualVisibilityNumber hS.isIndepSet
    (IsIndepSet.isMutualVisibilitySet_of_ediam_le_three hdiam hS.isIndepSet)

/-- In a finite connected graph with `G.diam ≤ 3`, every independent set is a mutual-visibility
set. -/
theorem IsIndepSet.isMutualVisibilitySet_of_diam_le_three [Finite V] (hconn : G.Connected)
    (hdiam : G.diam ≤ 3) {S : Set V} (hInd : G.IsIndepSet S) : G.IsMutualVisibilitySet S := by
  have _ : Nonempty V := hconn.nonempty
  have hed : G.ediam ≤ 3 := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)]
    exact_mod_cast hdiam
  exact IsIndepSet.isMutualVisibilitySet_of_ediam_le_three hed hInd

/-- For every finite connected graph with `G.diam ≤ 3`,
`indepMutualVisibilityNumber G = G.indepNum`. -/
theorem indepMutualVisibilityNumber_eq_indepNum_of_diam_le_three [Finite V]
    (hconn : G.Connected) (hdiam : G.diam ≤ 3) :
    indepMutualVisibilityNumber G = G.indepNum := by
  have _ : Nonempty V := hconn.nonempty
  have hed : G.ediam ≤ 3 := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)]
    exact_mod_cast hdiam
  exact indepMutualVisibilityNumber_eq_indepNum_of_ediam_le_three hed

end SmallDiameter

/-! ### 3. Exact Formulas for Cycles $C_k$ and Trees -/

section CyclesAndTrees

variable {V : Type*} {G : SimpleGraph V}

private lemma mem_support_of_mem_internalVertices {V : Type*} {G : SimpleGraph V} :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.internalVertices → x ∈ p.support
  | _, _, _, .nil, hx => by simp at hx
  | _, _, _, .cons _ .nil, hx => by simp at hx
  | _, _, _, .cons _ (.cons _ _), hx => by
    rw [Walk.internalVertices_def] at hx
    exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

private lemma mem_internalVertices_of_mem_support_ne {V : Type*} {G : SimpleGraph V} :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.support → x ≠ u → x ≠ v → x ∈ p.internalVertices
  | _, _, _, .nil, hx, hxu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | _, _, _, .cons _ .nil, hx, hxu, hxv => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact (hxu rfl).elim
    · exact (hxv rfl).elim
  | _, _, x, .cons (v := m) h₁ (.cons h₂ r), hx, hxu, hxv => by
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · exact (hxu rfl).elim
    · have htail_eq : (Walk.cons h₁ (Walk.cons h₂ r)).internalVertices =
          m :: (Walk.cons h₂ r).internalVertices := by
        simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
        exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)
      rw [htail_eq, List.mem_cons]
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr (mem_internalVertices_of_mem_support_ne hx_tail hxm hxv)

private def cycleGraphShiftIso' (n : ℕ) (u : Fin (n + 1)) :
    cycleGraph (n + 1) ≃g cycleGraph (n + 1) where
  toEquiv := Equiv.addRight u
  map_rel_iff' {a b} := by
    cases n with
    | zero => simp [cycleGraph_one_eq_bot]
    | succ m => simp [cycleGraph_adj]

private lemma cycleGraph_walk_separates {m : ℕ} {x z : Fin (m + 4)}
    (hx : 0 < x.val) :
    ∀ {u v : Fin (m + 4)} (p : (cycleGraph (m + 4)).Walk u v),
      x ∉ p.support → z ∉ p.support →
      (u.val < x.val ∨ z.val < u.val) → (v.val < x.val ∨ z.val < v.val) := by
  intro u v p hxp hzp hu
  induction p with
  | nil => exact hu
  | @cons a b _ hab p' ih =>
    have hbx : b ≠ x := fun h ↦ hxp (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support p'))
    have hbz : b ≠ z := fun h ↦ hzp (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support p'))
    have hsucc_lt : ∀ w : Fin (m + 4), w.val + 1 < m + 4 → (w + 1).val = w.val + 1 :=
      fun w hw ↦ by
        rw [Fin.val_add, Fin.val_one' (m + 4), Nat.mod_eq_of_lt (by omega : 1 < m + 4),
          Nat.mod_eq_of_lt hw]
    have hsucc_ge : ∀ w : Fin (m + 4), m + 4 ≤ w.val + 1 → (w + 1).val = 0 :=
      fun w hw ↦ by
        have hlast : w.val + 1 = m + 4 := by omega
        rw [Fin.val_add, Fin.val_one' (m + 4), Nat.mod_eq_of_lt (by omega : 1 < m + 4),
          hlast, Nat.mod_self]
    have hb : b.val < x.val ∨ z.val < b.val := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | hba
      · rcases Nat.lt_or_ge (a.val + 1) (m + 4) with h | h
        · have hval : (a + 1).val = a.val + 1 := hsucc_lt a h
          have hne : (a + 1).val ≠ x.val := fun heq ↦ hbx (Fin.ext heq)
          rw [hval] at hne ⊢
          rcases hu with hu1 | hu2 <;> omega
        · left; rw [hsucc_ge a h]; exact hx
      · have hnez : b.val ≠ z.val := fun heq ↦ hbz (Fin.ext heq)
        rcases Nat.lt_or_ge (b.val + 1) (m + 4) with h | h
        · have hbval : a.val = b.val + 1 := by rw [hba, hsucc_lt b h]
          rcases hu with hu1 | hu2 <;> omega
        · have hbval : a.val = 0 := by rw [hba, hsucc_ge b h]
          have := z.isLt
          right; omega
    exact ih (fun h ↦ hxp (List.mem_cons_of_mem _ h))
      (fun h ↦ hzp (List.mem_cons_of_mem _ h)) hb

private lemma cycleGraph_not_mv_four_ordered {m : ℕ} {S : Set (Fin (m + 4))}
    (hS : (cycleGraph (m + 4)).IsMutualVisibilitySet S)
    (h0 : 0 ∈ S) {x y z : Fin (m + 4)} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (h0x : 0 < x.val) (hxy : x.val < y.val) (hyz : y.val < z.val) : False := by
  obtain ⟨p, _, hint⟩ := hS h0 hy
  by_cases hxp : x ∈ p.support
  · have hxint : x ∈ p.internalVertices := mem_internalVertices_of_mem_support_ne hxp
      (fun h ↦ by simp [h] at h0x) (fun h ↦ by simp [h] at hxy)
    exact hint x hxint hx
  · by_cases hzp : z ∈ p.support
    · have hzint : z ∈ p.internalVertices := mem_internalVertices_of_mem_support_ne hzp
        (fun h ↦ by simp [h] at h0x hxy hyz) (fun h ↦ by simp [h] at hyz)
      exact hint z hzint hz
    · have hy_arc := cycleGraph_walk_separates h0x p hxp hzp (Or.inl h0x)
      omega

private lemma mutualVisibilityNumber_cycleGraph_le_three (k : ℕ) :
    mutualVisibilityNumber (cycleGraph k) ≤ 3 := by
  by_cases hk : k ≤ 3
  · calc mutualVisibilityNumber (cycleGraph k)
        ≤ Nat.card (Fin k) := mutualVisibilityNumber_le_card (cycleGraph k)
      _ = k := Nat.card_fin k
      _ ≤ 3 := hk
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    rw [mutualVisibilityNumber_def]
    refine nat_sSup_le ?_
    rintro n ⟨S, rfl, hS⟩
    by_contra! hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let e := cycleGraphShiftIso' (m + 3) (-a)
    let S' : Finset (Fin (m + 4)) := S.map e.toEquiv.toEmbedding
    have hS' : (cycleGraph (m + 4)).IsMutualVisibilitySet (S' : Set (Fin (m + 4))) := by
      rw [Finset.coe_map]
      exact e.isMutualVisibilitySet_image_iff.mpr hS
    have h0 : (0 : Fin (m + 4)) ∈ S' :=
      Finset.mem_map.mpr ⟨a, ha, by simp [e, cycleGraphShiftIso']⟩
    have hcard_erase : 2 < (S'.erase 0).card := by
      rw [Finset.card_erase_of_mem h0, Finset.card_map]
      omega
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp hcard_erase
    have huS : u ∈ (S' : Set (Fin (m + 4))) := (Finset.mem_erase.mp hu).2
    have hvS : v ∈ (S' : Set (Fin (m + 4))) := (Finset.mem_erase.mp hv).2
    have hwS : w ∈ (S' : Set (Fin (m + 4))) := (Finset.mem_erase.mp hw).2
    have h0u : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)
    have h0v : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h)
    have h0w : 0 < w.val := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hw).1 (Fin.ext h)
    have huv' : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    have huw' : u.val ≠ w.val := fun h ↦ huw (Fin.ext h)
    have hvw' : v.val ≠ w.val := fun h ↦ hvw (Fin.ext h)
    rcases lt_or_gt_of_ne huv' with huv_lt | hvu_lt
    · rcases lt_or_gt_of_ne hvw' with hvw_lt | hwv_lt
      · exact cycleGraph_not_mv_four_ordered hS' h0 huS hvS hwS h0u huv_lt hvw_lt
      · rcases lt_or_gt_of_ne huw' with huw_lt | hwu_lt
        · exact cycleGraph_not_mv_four_ordered hS' h0 huS hwS hvS h0u huw_lt hwv_lt
        · exact cycleGraph_not_mv_four_ordered hS' h0 hwS huS hvS h0w hwu_lt huv_lt
    · rcases lt_or_gt_of_ne huw' with huw_lt | hwu_lt
      · exact cycleGraph_not_mv_four_ordered hS' h0 hvS huS hwS h0v hvu_lt huw_lt
      · rcases lt_or_gt_of_ne hvw' with hvw_lt | hwv_lt
        · exact cycleGraph_not_mv_four_ordered hS' h0 hvS hwS huS h0v hvw_lt hwu_lt
        · exact cycleGraph_not_mv_four_ordered hS' h0 hwS hvS huS h0w hwv_lt hvu_lt

private def cycleArcWalk {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (m : ℕ) → (cycleGraph k).Walk i (i + Fin.ofNat k m)
  | 0 => Walk.nil.copy rfl (Fin.ext (by simp))
  | m + 1 =>
    have hadj : (cycleGraph k).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hk i
    have hEq : i + 1 + Fin.ofNat k m = i + Fin.ofNat k (m + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' k,
        Nat.mod_eq_of_lt (by omega : 1 < k), Nat.add_mod_mod]
      rw [Nat.add_comm 1 m]
    (Walk.cons hadj (cycleArcWalk hk (i + 1) m)).copy rfl hEq

private lemma cycleArcWalk_length {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) (m : ℕ) :
    (cycleArcWalk hk i m).length = m := by
  induction m generalizing i with
  | zero => rw [cycleArcWalk, Walk.length_copy, Walk.length_nil]
  | succ m ih =>
    rw [cycleArcWalk, Walk.length_copy, Walk.length_cons, ih]

private lemma mem_support_cycleArcWalk {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) (m : ℕ) :
    ∀ z ∈ (cycleArcWalk hk i m).support, ∃ t : ℕ, t ≤ m ∧ z = i + Fin.ofNat k t := by
  induction m generalizing i with
  | zero =>
    intro z hz
    rw [cycleArcWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, hz.trans (by ext; simp)⟩
  | succ m ih =>
    intro z hz
    rw [cycleArcWalk, Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨0, Nat.zero_le _, by ext; simp⟩
    · obtain ⟨t, ht, rfl⟩ := ih (i + 1) z hz'
      refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
      rw [add_assoc]
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' k,
        Nat.mod_eq_of_lt (by omega : 1 < k), Nat.add_mod_mod]
      rw [Nat.add_comm 1 t]

private def cycleDistLocal (n : ℕ) (i j : Fin n) : ℕ := min (j - i).val (i - j).val

private lemma cycleDistLocal_zero_step_le {n : ℕ} [NeZero n] (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1; simp [Subsingleton.elim x 0]
  · have h2 : 1 < n := by omega
    have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
      rw [Fin.val_neg]; split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (by simp [h1])).elim
      · exact (h1 (Fin.ext h2)).elim
      · rfl
    have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt h2]
      by_cases h : x.val + 1 < n
      · simp [h, Nat.mod_eq_of_lt h]
      · have hlast : x.val + 1 = n := by omega
        simp [hlast]
    rw [hneg x, hneg (x + 1), hadd]
    by_cases h : x.val + 1 < n
    · have hne : x.val + 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
    · have hlast : x.val + 1 = n := by omega
      have hx0 : x.val ≠ 0 := by omega
      simp only [h, hx0, ↓reduceIte]
      omega

private lemma cycleDistLocal_le_walk_length {n : ℕ} {i j : Fin n} (w : (cycleGraph n).Walk i j) :
    cycleDistLocal n i j ≤ w.length := by
  have : NeZero n := i.neZero
  induction w with
  | nil => simp [cycleDistLocal]
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleDistLocal_zero_step_le (c - (a + 1))).1
      have hsub : c - (a + 1) + 1 = c - a := by abel
      have hneg1 : -(c - a) = a - c := by abel
      have hneg2 : -(c - (a + 1)) = a + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleDistLocal_zero_step_le (c - (b + 1))).2
      have hsub : c - (b + 1) + 1 = c - b := by abel
      have hneg1 : -(c - b) = b - c := by abel
      have hneg2 : -(c - (b + 1)) = b + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma cycleDistLocal_add_ofNat_eq {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) {m : ℕ}
    (hm : m ≤ k / 2) : cycleDistLocal k i (i + Fin.ofNat k m) = m := by
  rw [cycleDistLocal]
  have h1 : (i + Fin.ofNat k m - i).val = m := by
    rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i - (i + Fin.ofNat k m)).val = (-Fin.ofNat k m).val := by
    congr 1; abel
  rw [h1, h2, Fin.val_neg, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  split_ifs with h0
  · have hv := congrArg Fin.val h0
    simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega : m < k)] at hv
    simp [hv]
  · exact min_eq_left (by omega)

private lemma isMutualVisible_cycleArcWalk {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) {m : ℕ}
    (hm : m ≤ k / 2) (S : Set (Fin k))
    (havoid : ∀ t : ℕ, 0 < t → t < m → i + Fin.ofNat k t ∉ S) :
    (cycleGraph k).IsMutualVisible S i (i + Fin.ofNat k m) := by
  let p := cycleArcWalk hk i m
  have hdist : cycleDistLocal k i (i + Fin.ofNat k m) = m := cycleDistLocal_add_ofNat_eq hk i hm
  have hed : (cycleGraph k).edist i (i + Fin.ofNat k m) = m := by
    refine le_antisymm ((edist_le p).trans_eq (by rw [cycleArcWalk_length])) ?_
    refine le_iInf fun w ↦ Nat.cast_le.mpr ?_
    have hle := cycleDistLocal_le_walk_length w
    omega
  have hlen : (p.length : ℕ∞) = (cycleGraph k).edist i (i + Fin.ofNat k m) := by
    rw [hed, cycleArcWalk_length]
  have hp : p.IsPath := p.isPath_of_length_eq_edist hlen
  refine ⟨p, hlen, fun z hz hzS ↦ ?_⟩
  obtain ⟨t, htm, rfl⟩ := mem_support_cycleArcWalk hk i m z (mem_support_of_mem_internalVertices hz)
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    have h0 : Fin.ofNat k 0 = 0 := by ext; simp
    rw [Walk.internalVertices_def, h0, add_zero] at hz
    exact hp.start_notMem_tail_support (List.mem_of_mem_dropLast hz)
  have htm' : t < m := lt_of_le_of_ne htm fun h ↦ by
    subst h
    have hzrev : i + Fin.ofNat k t ∈ p.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse, List.mem_reverse]; exact hz
    rw [Walk.internalVertices_def] at hzrev
    exact hp.reverse.start_notMem_tail_support (List.mem_of_mem_dropLast hzrev)
  exact havoid t ht0 htm' hzS

private lemma isIndep_isMV_cycleGraph_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    ∃ S : Finset (Fin k), S.card = 3 ∧ (cycleGraph k).IsIndepSet (S : Set (Fin k)) ∧
      (cycleGraph k).IsMutualVisibilitySet (S : Set (Fin k)) := by
  have : NeZero k := ⟨by omega⟩
  let q := k / 3
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨q, by omega⟩
  let c : Fin k := ⟨2 * q, by omega⟩
  let S : Finset (Fin k) := {a, b, c}
  have hq2 : 2 ≤ q := by omega
  have h3q : 3 * q ≤ k := Nat.mul_div_le k 3
  have ha_val : a.val = 0 := rfl
  have hb_val : b.val = q := rfl
  have hc_val : c.val = 2 * q := rfl
  have hab_ne : a ≠ b := fun h ↦ by have := congrArg Fin.val h; rw [ha_val, hb_val] at this; omega
  have hac_ne : a ≠ c := fun h ↦ by have := congrArg Fin.val h; rw [ha_val, hc_val] at this; omega
  have hbc_ne : b ≠ c := fun h ↦ by have := congrArg Fin.val h; rw [hb_val, hc_val] at this; omega
  have hcard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
  have hnadj : ∀ u v : Fin k, u ∈ S → v ∈ S → u ≠ v → ¬ (cycleGraph k).Adj u v := by
    intro u v hu hv huv hadj
    rw [cycleGraph_adj'] at hadj
    have hgap : ∀ x y : Fin k, x ∈ S → y ∈ S → x ≠ y → (x - y).val ≠ 1 := by
      intro x y hx hy hxy h1
      have hsub_le : y.val ≤ x.val → (x - y).val = x.val - y.val := Fin.coe_sub_iff_le.mpr
      have hsub_lt : x.val < y.val → (x - y).val = k - y.val + x.val := fun h ↦
        (Fin.coe_sub_iff_lt.mpr h).trans (by omega)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · have h := hsub_lt (by rw [ha_val, hb_val]; omega); rw [ha_val, hb_val] at h; omega
      · have h := hsub_lt (by rw [ha_val, hc_val]; omega); rw [ha_val, hc_val] at h; omega
      · have h := hsub_le (by rw [ha_val, hb_val]; omega); rw [ha_val, hb_val] at h; omega
      · exact hxy rfl
      · have h := hsub_lt (by rw [hb_val, hc_val]; omega); rw [hb_val, hc_val] at h; omega
      · have h := hsub_le (by rw [ha_val, hc_val]; omega); rw [ha_val, hc_val] at h; omega
      · have h := hsub_le (by rw [hb_val, hc_val]; omega); rw [hb_val, hc_val] at h; omega
      · exact hxy rfl
    rcases hadj with h1 | h1
    · exact hgap u v hu hv huv h1
    · exact hgap v u hv hu huv.symm h1
  have hb_eq : b = a + Fin.ofNat k q := Fin.ext (by
    rw [Fin.val_add, ha_val, hb_val, zero_add, Fin.val_ofNat,
      Nat.mod_eq_of_lt (by omega : q < k), Nat.mod_eq_of_lt (by omega : q < k)])
  have hc_eq : c = b + Fin.ofNat k q := Fin.ext (by
    rw [Fin.val_add, hb_val, hc_val, Fin.val_ofNat,
      Nat.mod_eq_of_lt (by omega : q < k), Nat.mod_eq_of_lt (by omega : q + q < k), two_mul])
  have ha_eq : a = c + Fin.ofNat k (k - 2 * q) := Fin.ext (by
    rw [Fin.val_add, ha_val, hc_val, Fin.val_ofNat,
      Nat.mod_eq_of_lt (by omega : k - 2 * q < k),
      show 2 * q + (k - 2 * q) = k by omega, Nat.mod_self])
  have hmv_ab : (cycleGraph k).IsMutualVisible (S : Set (Fin k)) a b := by
    rw [hb_eq]
    refine isMutualVisible_cycleArcWalk (by omega) a (by omega) (S : Set (Fin k))
      fun t ht0 htq htS ↦ ?_
    have htv : (a + Fin.ofNat k t).val = t := by
      rw [Fin.val_add, ha_val, Fin.val_ofNat, zero_add,
        Nat.mod_eq_of_lt (by omega : t < k), Nat.mod_eq_of_lt (by omega : t < k)]
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at htS
    rcases htS with heq | heq | heq
    · have := congrArg Fin.val heq; rw [htv, ha_val] at this; omega
    · have := congrArg Fin.val heq; rw [htv, hb_val] at this; omega
    · have := congrArg Fin.val heq; rw [htv, hc_val] at this; omega
  have hmv_bc : (cycleGraph k).IsMutualVisible (S : Set (Fin k)) b c := by
    rw [hc_eq]
    refine isMutualVisible_cycleArcWalk (by omega) b (by omega) (S : Set (Fin k))
      fun t ht0 htq htS ↦ ?_
    have htv : (b + Fin.ofNat k t).val = q + t := by
      rw [Fin.val_add, hb_val, Fin.val_ofNat,
        Nat.mod_eq_of_lt (by omega : t < k), Nat.mod_eq_of_lt (by omega : q + t < k)]
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at htS
    rcases htS with heq | heq | heq
    · have := congrArg Fin.val heq; rw [htv, ha_val] at this; omega
    · have := congrArg Fin.val heq; rw [htv, hb_val] at this; omega
    · have := congrArg Fin.val heq; rw [htv, hc_val] at this; omega
  have hmv_ca : (cycleGraph k).IsMutualVisible (S : Set (Fin k)) c a := by
    rw [ha_eq]
    refine isMutualVisible_cycleArcWalk (by omega) c (by omega) (S : Set (Fin k))
      fun t ht0 htk htS ↦ ?_
    have htv : (c + Fin.ofNat k t).val = 2 * q + t := by
      rw [Fin.val_add, hc_val, Fin.val_ofNat,
        Nat.mod_eq_of_lt (by omega : t < k), Nat.mod_eq_of_lt (by omega : 2 * q + t < k)]
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at htS
    rcases htS with heq | heq | heq
    · have := congrArg Fin.val heq; rw [htv, ha_val] at this; omega
    · have := congrArg Fin.val heq; rw [htv, hb_val] at this; omega
    · have := congrArg Fin.val heq; rw [htv, hc_val] at this; omega
  refine ⟨S, hcard, fun u hu v hv huv ↦ hnadj u v hu hv huv, fun u v hu hv ↦ ?_⟩
  simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (cycleGraph k).isMutualVisible_self _ _
  · exact hmv_ab
  · exact hmv_ca.symm
  · exact hmv_ab.symm
  · exact (cycleGraph k).isMutualVisible_self _ _
  · exact hmv_bc
  · exact hmv_ca
  · exact hmv_bc.symm
  · exact (cycleGraph k).isMutualVisible_self _ _

/-- For every `3 ≤ k`, the cycle graph `cycleGraph k` has mutual-visibility number `3`. -/
theorem mutualVisibilityNumber_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    mutualVisibilityNumber (cycleGraph k) = 3 := by
  refine le_antisymm (mutualVisibilityNumber_cycleGraph_le_three k) ?_
  by_cases hk6 : 6 ≤ k
  · obtain ⟨S, hcard, _, hMV⟩ := isIndep_isMV_cycleGraph_of_six_le hk6
    exact hcard ▸ PaperLib.SimpleGraph.IsMutualVisibilitySet.card_le_mutualVisibilityNumber hMV
  · have hcases : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hmv : (cycleGraph 3).IsMutualVisibilitySet Set.univ :=
        cycleGraph_three_eq_top ▸ isMutualVisibilitySet_top Set.univ
      simpa using PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hmv
    · have hmv : (cycleGraph 4).IsMutualVisibilitySet ({0, 1, 2} : Set (Fin 4)) := by
        intro x y hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (cycleGraph 4).isMutualVisible_self _ _
        · exact Adj.isMutualVisible (by decide) _
        · have h03 : (cycleGraph 4).Adj 0 3 := by decide
          have h32 : (cycleGraph 4).Adj 3 2 := by decide
          have hed : (cycleGraph 4).edist 0 2 = 2 :=
            edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨3, h03, h32.symm⟩⟩
          exact ⟨Walk.cons h03 (Walk.cons h32 Walk.nil), by simp [hed], by simp⟩
        · exact Adj.isMutualVisible (by decide) _
        · exact (cycleGraph 4).isMutualVisible_self _ _
        · exact Adj.isMutualVisible (by decide) _
        · have h23 : (cycleGraph 4).Adj 2 3 := by decide
          have h30 : (cycleGraph 4).Adj 3 0 := by decide
          have hed : (cycleGraph 4).edist 2 0 = 2 :=
            edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨3, h23, h30.symm⟩⟩
          exact ⟨Walk.cons h23 (Walk.cons h30 Walk.nil), by simp [hed], by simp⟩
        · exact Adj.isMutualVisible (by decide) _
        · exact (cycleGraph 4).isMutualVisible_self _ _
      have hcard := PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hmv
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)] at hcard
      exact hcard
    · have hmv : (cycleGraph 5).IsMutualVisibilitySet ({0, 1, 3} : Set (Fin 5)) := by
        intro x y hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (cycleGraph 5).isMutualVisible_self _ _
        · exact Adj.isMutualVisible (by decide) _
        · have h04 : (cycleGraph 5).Adj 0 4 := by decide
          have h43 : (cycleGraph 5).Adj 4 3 := by decide
          have hed : (cycleGraph 5).edist 0 3 = 2 :=
            edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨4, h04, h43.symm⟩⟩
          exact ⟨Walk.cons h04 (Walk.cons h43 Walk.nil), by simp [hed], by simp⟩
        · exact Adj.isMutualVisible (by decide) _
        · exact (cycleGraph 5).isMutualVisible_self _ _
        · have h12 : (cycleGraph 5).Adj 1 2 := by decide
          have h23 : (cycleGraph 5).Adj 2 3 := by decide
          have hed : (cycleGraph 5).edist 1 3 = 2 :=
            edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, h12, h23.symm⟩⟩
          exact ⟨Walk.cons h12 (Walk.cons h23 Walk.nil), by simp [hed], by simp⟩
        · have h34 : (cycleGraph 5).Adj 3 4 := by decide
          have h40 : (cycleGraph 5).Adj 4 0 := by decide
          have hed : (cycleGraph 5).edist 3 0 = 2 :=
            edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨4, h34, h40.symm⟩⟩
          exact ⟨Walk.cons h34 (Walk.cons h40 Walk.nil), by simp [hed], by simp⟩
        · have h32 : (cycleGraph 5).Adj 3 2 := by decide
          have h21 : (cycleGraph 5).Adj 2 1 := by decide
          have hed : (cycleGraph 5).edist 3 1 = 2 :=
            edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, h32, h21.symm⟩⟩
          exact ⟨Walk.cons h32 (Walk.cons h21 Walk.nil), by simp [hed], by simp⟩
        · exact (cycleGraph 5).isMutualVisible_self _ _
      have hcard := PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hmv
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)] at hcard
      exact hcard

/-- For every `6 ≤ k`, the cycle graph `cycleGraph k` has independent mutual-visibility number
`3`. -/
theorem indepMutualVisibilityNumber_cycleGraph_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    indepMutualVisibilityNumber (cycleGraph k) = 3 := by
  refine le_antisymm ?_ ?_
  · calc indepMutualVisibilityNumber (cycleGraph k)
        ≤ mutualVisibilityNumber (cycleGraph k) :=
          indepMutualVisibilityNumber_le_mutualVisibilityNumber (cycleGraph k)
      _ = 3 := mutualVisibilityNumber_cycleGraph (by omega)
  · obtain ⟨S, hcard, hInd, hMV⟩ := isIndep_isMV_cycleGraph_of_six_le hk
    exact hcard ▸ card_le_indepMutualVisibilityNumber hInd hMV

/-- For every finite tree `T` with at least `3` vertices,
`indepMutualVisibilityNumber T = T.leafSet.ncard`. -/
theorem IsTree.indepMutualVisibilityNumber_eq_ncard_leafSet [Finite V] (hT : G.IsTree)
    (hcard : 3 ≤ Nat.card V) : indepMutualVisibilityNumber G = G.leafSet.ncard := by
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm ?_ ?_
  · calc indepMutualVisibilityNumber G
        ≤ mutualVisibilityNumber G := indepMutualVisibilityNumber_le_mutualVisibilityNumber G
      _ = G.leafSet.ncard := PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT
  · exact ncard_le_indepMutualVisibilityNumber
      (hT.connected.isIndepSet_leafSet hcard)
      (PaperLib.SimpleGraph.IsTree.isMutualVisibilitySet_leafSet hT)

/-- For every finite tree `T` with at least `3` vertices,
`indepMutualVisibilityNumber T = mutualVisibilityNumber T`. -/
theorem IsTree.indepMutualVisibilityNumber_eq_mutualVisibilityNumber [Finite V] (hT : G.IsTree)
    (hcard : 3 ≤ Nat.card V) : indepMutualVisibilityNumber G = mutualVisibilityNumber G := by
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [IsTree.indepMutualVisibilityNumber_eq_ncard_leafSet hT hcard,
    PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT]

end CyclesAndTrees

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- The $5$-vertex path `pathGraph 5` has independent mutual-visibility number `2`. -/
theorem indepMutualVisibilityNumber_pathGraph_five :
    indepMutualVisibilityNumber (pathGraph 5) = 2 := by
  have hT : (pathGraph 5).IsTree := isTree_pathGraph.mpr (by decide)
  rw [IsTree.indepMutualVisibilityNumber_eq_ncard_leafSet hT (by simp)]
  have hleaf : (pathGraph 5).leafSet = ({0, 4} : Set (Fin 5)) := by
    ext v
    rw [PaperLib.SimpleGraph.mem_leafSet_iff_degree_eq_one]
    fin_cases v <;> decide
  rw [hleaf, Set.ncard_pair (by decide)]

/-- The $5$-vertex path `pathGraph 5` has independence number `3`. -/
theorem indepNum_pathGraph_five : (pathGraph 5).indepNum = 3 := by
  refine le_antisymm ?_ ?_
  · rw [indepNum]
    refine nat_sSup_le ?_
    rintro n ⟨S, hInd, rfl⟩
    by_contra! hgt
    have hcard_le : S.card ≤ 3 := by
      have hsub01 : (S ∩ {0, 1}).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        rw [Finset.mem_inter] at ha hb
        by_contra hab
        have hadj : (pathGraph 5).Adj a b := by
          rcases Finset.mem_insert.mp ha.2 with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb.2 with rfl | hb1 <;>
            simp_all [pathGraph_adj]
        exact hInd ha.1 hb.1 hab hadj
      have hsub23 : (S ∩ {2, 3}).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        rw [Finset.mem_inter] at ha hb
        by_contra hab
        have hadj : (pathGraph 5).Adj a b := by
          rcases Finset.mem_insert.mp ha.2 with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb.2 with rfl | hb1 <;>
            simp_all [pathGraph_adj]
        exact hInd ha.1 hb.1 hab hadj
      have hsub4 : (S ∩ {4}).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        rw [Finset.mem_inter, Finset.mem_singleton] at ha hb
        exact ha.2.trans hb.2.symm
      have huniv : S = (S ∩ {0, 1}) ∪ ((S ∩ {2, 3}) ∪ (S ∩ {4})) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          fin_cases x
          · exact Or.inl ⟨hx, by decide⟩
          · exact Or.inl ⟨hx, by decide⟩
          · exact Or.inr (Or.inl ⟨hx, by decide⟩)
          · exact Or.inr (Or.inl ⟨hx, by decide⟩)
          · exact Or.inr (Or.inr ⟨hx, by decide⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      calc S.card = ((S ∩ {0, 1}) ∪ ((S ∩ {2, 3}) ∪ (S ∩ {4}))).card := by rw [← huniv]
        _ ≤ (S ∩ {0, 1}).card + ((S ∩ {2, 3}) ∪ (S ∩ {4})).card := Finset.card_union_le _ _
        _ ≤ (S ∩ {0, 1}).card + ((S ∩ {2, 3}).card + (S ∩ {4}).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 1 + (1 + 1) := by omega
    omega
  · have hInd : (pathGraph 5).IsIndepSet (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro a ha b hb hab
      fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
    have hcard : ({0, 2, 4} : Finset (Fin 5)).card = 3 := by decide
    exact hcard ▸ hInd.card_le_indepNum

/-- Diameter-$4$ gap witness: `indepMutualVisibilityNumber (pathGraph 5) = 2 < 3 =
(pathGraph 5).indepNum`, showing the `diam ≤ 3` hypothesis cannot be relaxed to `4`. -/
theorem indepMutualVisibilityNumber_lt_indepNum_pathGraph_five :
    indepMutualVisibilityNumber (pathGraph 5) < (pathGraph 5).indepNum := by
  rw [indepMutualVisibilityNumber_pathGraph_five, indepNum_pathGraph_five]
  decide

/-- Positive cycle witness: `indepMutualVisibilityNumber (cycleGraph 6) = 3`. -/
theorem indepMutualVisibilityNumber_cycleGraph_six :
    indepMutualVisibilityNumber (cycleGraph 6) = 3 :=
  indepMutualVisibilityNumber_cycleGraph_of_six_le le_rfl

/-- Negative / sharpness witness for `6 ≤ k`: `indepMutualVisibilityNumber (cycleGraph 5) = 2`. -/
theorem indepMutualVisibilityNumber_cycleGraph_five :
    indepMutualVisibilityNumber (cycleGraph 5) = 2 := by
  rw [indepMutualVisibilityNumber_eq_indepNum_of_ediam_le_three
    (ediam_cycleGraph_five.le.trans (by decide))]
  refine le_antisymm ?_ ?_
  · rw [indepNum]
    refine nat_sSup_le ?_
    rintro n ⟨S, hInd, rfl⟩
    by_contra! hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    have hab' := hInd ha hb hab
    have hac' := hInd ha hc hac
    have hbc' := hInd hb hc hbc
    revert hab hac hbc hab' hac' hbc'
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · have hInd : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · decide
      · decide
      · exact absurd rfl hab
    have hcard : ({0, 2} : Finset (Fin 5)).card = 2 := by decide
    exact hcard ▸ hInd.card_le_indepNum

/-- Sharpness witness: on `cycleGraph 5`, `indepMutualVisibilityNumber = 2 < 3 =
mutualVisibilityNumber (cycleGraph 5)`. -/
theorem indepMutualVisibilityNumber_lt_mutualVisibilityNumber_cycleGraph_five :
    indepMutualVisibilityNumber (cycleGraph 5) < mutualVisibilityNumber (cycleGraph 5) := by
  rw [indepMutualVisibilityNumber_cycleGraph_five, mutualVisibilityNumber_cycleGraph (by decide)]
  decide

/-- On `pathGraph 2`, `indepMutualVisibilityNumber = 1`. -/
theorem indepMutualVisibilityNumber_pathGraph_two :
    indepMutualVisibilityNumber (pathGraph 2) = 1 := by
  rw [pathGraph_two_eq_top, indepMutualVisibilityNumber_top]

/-- Sharpness witness for `3 ≤ Nat.card V` in
`IsTree.indepMutualVisibilityNumber_eq_mutualVisibilityNumber`: on `pathGraph 2`,
`indepMutualVisibilityNumber = 1 < 2 = mutualVisibilityNumber`. -/
theorem indepMutualVisibilityNumber_pathGraph_two_lt :
    indepMutualVisibilityNumber (pathGraph 2) < mutualVisibilityNumber (pathGraph 2) := by
  have hT : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  have hmv : mutualVisibilityNumber (pathGraph 2) = 2 := by
    rw [PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT]
    have hleaf : (pathGraph 2).leafSet = ({0, 1} : Set (Fin 2)) := by
      ext v
      rw [PaperLib.SimpleGraph.mem_leafSet_iff_degree_eq_one]
      fin_cases v <;> decide
    rw [hleaf, Set.ncard_pair (by decide)]
  rw [indepMutualVisibilityNumber_pathGraph_two, hmv]
  decide

/-- Connectedness-sharpness witness for `indepMutualVisibilityNumber_eq_indepNum_of_diam_le_three`:
`(⊥ : SimpleGraph (Fin 2))` has `diam = 0 ≤ 3` yet `indepMutualVisibilityNumber = 1 < 2 =
indepNum`. -/
theorem indepMutualVisibilityNumber_lt_indepNum_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).diam ≤ 3 ∧
      indepMutualVisibilityNumber (⊥ : SimpleGraph (Fin 2)) <
        (⊥ : SimpleGraph (Fin 2)).indepNum := by
  refine ⟨by simp, ?_⟩
  rw [indepMutualVisibilityNumber_bot]
  have hInd : (⊥ : SimpleGraph (Fin 2)).IsIndepSet (Finset.univ : Finset (Fin 2)) := by
    simp [Set.Pairwise]
  have h2 : 2 ≤ (⊥ : SimpleGraph (Fin 2)).indepNum := by
    simpa using hInd.card_le_indepNum
  omega

end ConcreteWitnesses

end PaperLib.SimpleGraph
