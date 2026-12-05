module

public import PaperLib.Combinatorics.ImpartialGame.GraphNim.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Williams's Triangle Theorem for Graph Nim

This module formalizes Williams's complete P/N-classification for Graph Nim on a triangle $K_3$:
a weight configuration on a triangle graph is losing if and only if all three edge weights are
equal.

1. **Canonical triangle (`⊤ : SimpleGraph (Fin 3)`)**:
   `SimpleGraph.isGraphNimLosing_top_fin_three_iff_const` and
   `SimpleGraph.isGraphNimLosing_top_fin_three_iff`, proved by strong induction on total edge
   weight: from an equal-weight position every move alters at most two edges and destroys
   equality, while from any unequal-weight position choosing the vertex opposite a minimum-weight
   edge allows equalizing all three edges to that minimum.
2. **Isomorphism and cardinal-3 invariance**:
   `SimpleGraph.isGraphNimLosing_iff_const_of_iso_top_fin_three` extends the result across any
   graph isomorphism `G ≃g (⊤ : SimpleGraph (Fin 3))`, and
   `SimpleGraph.isGraphNimLosing_iff_const_of_card_three` establishes the intrinsic combinatorial
   form on any simple graph on a 3-element vertex type with 3 edges.
3. **Concrete benchmarks**:
   `SimpleGraph.exists_top_fin_three_graphNim_witness` on `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.isGraphNimLosing_top_fin_three_iff_const`,
  `SimpleGraph.isGraphNimLosing_top_fin_three_iff`,
  `SimpleGraph.isGraphNimWinning_top_fin_three_iff`
- `SimpleGraph.isGraphNimLosing_iff_const_of_iso_top_fin_three`,
  `SimpleGraph.isGraphNimWinning_iff_of_iso_top_fin_three`,
  `SimpleGraph.isGraphNimLosing_iff_const_of_card_three`,
  `SimpleGraph.isGraphNimWinning_iff_of_card_three`
- `SimpleGraph.exists_top_fin_three_graphNim_witness`
-/

@[expose] public section

namespace SimpleGraph

section TriangleFinThree

private def triE01 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩

private def triE02 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩

private def triE12 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩

private lemma top_fin_three_edge_cases (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    e = triE01 ∨ e = triE02 ∨ e = triE12 := by
  rcases e with ⟨e, hab⟩
  induction e using Sym2.ind with | _ a b =>
  have hne : a ≠ b := hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Or.inl (Subtype.ext rfl))
  · exact Or.inl (Subtype.ext Sym2.eq_swap)
  · exact absurd rfl hne
  · exact Or.inr (Or.inr (Subtype.ext rfl))
  · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
  · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
  · exact absurd rfl hne

private lemma exists_not_mem_of_fin_three (u : Fin 3) :
    ∃ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, u ∉ (e : Sym2 (Fin 3)) := by
  fin_cases u
  · exact ⟨triE12, by decide⟩
  · exact ⟨triE02, by decide⟩
  · exact ⟨triE01, by decide⟩

private lemma exists_equalizing_move_fin_three (w : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℕ)
    (hneq : ¬ ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet, w e₁ = w e₂) :
    ∃ w' : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℕ,
      (⊤ : SimpleGraph (Fin 3)).graphNimAdj w w' ∧
      ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet, w' e₁ = w' e₂ := by
  let a := w triE01
  let b := w triE02
  let c := w triE12
  have habc : ¬ (a = b ∧ b = c) := by
    intro ⟨h1, h2⟩
    refine hneq fun e₁ e₂ ↦ ?_
    rcases top_fin_three_edge_cases e₁ with rfl | rfl | rfl <;>
      rcases top_fin_three_edge_cases e₂ with rfl | rfl | rfl <;> omega
  let m := min a (min b c)
  let w' : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℕ := fun _ ↦ m
  have hw'_const : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet, w' e₁ = w' e₂ := fun _ _ ↦ rfl
  have hw'_le : ∀ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, w' e ≤ w e := by
    intro e
    rcases top_fin_three_edge_cases e with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hex : ∃ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, w' e < w e := by
    by_contra hno
    push Not at hno
    have ha : a = m := le_antisymm (hno triE01) (min_le_left _ _)
    have hb : b = m := le_antisymm (hno triE02) ((min_le_right _ _).trans (min_le_left _ _))
    have hc : c = m := le_antisymm (hno triE12) ((min_le_right _ _).trans (min_le_right _ _))
    exact habc ⟨ha.trans hb.symm, hb.trans hc.symm⟩
  refine ⟨w', ?_, hw'_const⟩
  by_cases ha_eq : m = a
  · refine ⟨2, hw'_le, ?_, hex⟩
    intro e he
    rcases top_fin_three_edge_cases e with rfl | rfl | rfl
    · exact absurd he (by simp [w', a, ha_eq])
    · decide
    · decide
  · by_cases hb_eq : m = b
    · refine ⟨1, hw'_le, ?_, hex⟩
      intro e he
      rcases top_fin_three_edge_cases e with rfl | rfl | rfl
      · decide
      · exact absurd he (by simp [w', b, hb_eq])
      · decide
    · have hc_eq : m = c := by omega
      refine ⟨0, hw'_le, ?_, hex⟩
      intro e he
      rcases top_fin_three_edge_cases e with rfl | rfl | rfl
      · decide
      · decide
      · exact absurd he (by simp [w', c, hc_eq])

/-- **Williams's Triangle Theorem (canonical `K₃`)**: a Graph Nim configuration on
`⊤ : SimpleGraph (Fin 3)` is losing if and only if all three edges carry equal weights. -/
theorem isGraphNimLosing_top_fin_three_iff_const
    (w : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℕ) :
    (⊤ : SimpleGraph (Fin 3)).IsGraphNimLosing w ↔
      ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet, w e₁ = w e₂ := by
  have hmain : ∀ N : ℕ, ∀ w : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℕ,
      (⊤ : SimpleGraph (Fin 3)).graphNimWeight w = N →
      ((⊤ : SimpleGraph (Fin 3)).IsGraphNimLosing w ↔
        ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet, w e₁ = w e₂) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro w hN
      constructor
      · intro hlos
        by_contra hneq
        obtain ⟨w', hadj, hw'_const⟩ := exists_equalizing_move_fin_three w hneq
        have hlt : (⊤ : SimpleGraph (Fin 3)).graphNimWeight w' < N := by
          rw [← hN]
          exact graphNimWeight_lt_of_adj hadj
        have hw'_los : (⊤ : SimpleGraph (Fin 3)).IsGraphNimLosing w' :=
          (ih _ hlt w' rfl).mpr hw'_const
        exact (isGraphNimLosing_iff.mp hlos w' hadj) hw'_los
      · intro hconst
        rw [isGraphNimLosing_iff]
        intro w' hadj
        have hlt : (⊤ : SimpleGraph (Fin 3)).graphNimWeight w' < N := by
          rw [← hN]
          exact graphNimWeight_lt_of_adj hadj
        rw [ih _ hlt w' rfl]
        intro hconst'
        obtain ⟨u, hle, hinc, e₀, he₀⟩ := hadj
        obtain ⟨e₁, he₁⟩ := exists_not_mem_of_fin_three u
        have hw'1 : w' e₁ = w e₁ := by
          by_contra hne1
          have hlt1 : w' e₁ < w e₁ := Nat.lt_of_le_of_ne (hle e₁) hne1
          exact he₁ (hinc e₁ hlt1)
        have h01 : w e₀ = w e₁ := hconst e₀ e₁
        have hw'01 : w' e₀ = w' e₁ := hconst' e₀ e₁
        omega
  exact hmain _ w rfl

/-- Explicit three-edge characterization of Graph Nim losing positions on
`⊤ : SimpleGraph (Fin 3)`. -/
theorem isGraphNimLosing_top_fin_three_iff (w : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℕ) :
    (⊤ : SimpleGraph (Fin 3)).IsGraphNimLosing w ↔
      w ⟨s(0, 1), by decide⟩ = w ⟨s(1, 2), by decide⟩ ∧
      w ⟨s(1, 2), by decide⟩ = w ⟨s(0, 2), by decide⟩ := by
  rw [isGraphNimLosing_top_fin_three_iff_const]
  constructor
  · intro h
    exact ⟨h triE01 triE12, h triE12 triE02⟩
  · rintro ⟨h1, h2⟩ e₁ e₂
    rcases top_fin_three_edge_cases e₁ with rfl | rfl | rfl <;>
      rcases top_fin_three_edge_cases e₂ with rfl | rfl | rfl <;>
      first | rfl | exact h1 | exact h2 | exact h1.symm | exact h2.symm |
        exact h1.trans h2 | exact (h1.trans h2).symm

/-- Explicit three-edge characterization of Graph Nim winning positions on
`⊤ : SimpleGraph (Fin 3)`. -/
theorem isGraphNimWinning_top_fin_three_iff (w : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℕ) :
    (⊤ : SimpleGraph (Fin 3)).IsGraphNimWinning w ↔
      ¬ (w ⟨s(0, 1), by decide⟩ = w ⟨s(1, 2), by decide⟩ ∧
        w ⟨s(1, 2), by decide⟩ = w ⟨s(0, 2), by decide⟩) := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing, isGraphNimLosing_top_fin_three_iff]

end TriangleFinThree

section GeneralTriangle

variable {V : Type*}

/-- **Williams's Triangle Theorem (isomorphism form)**: on any simple graph isomorphic to
`⊤ : SimpleGraph (Fin 3)`, a weight configuration is Graph Nim losing if and only if all edges
carry equal weight. -/
theorem isGraphNimLosing_iff_const_of_iso_top_fin_three [Finite V] {G : SimpleGraph V}
    (φ : G ≃g (⊤ : SimpleGraph (Fin 3))) (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w ↔ ∀ e₁ e₂ : G.edgeSet, w e₁ = w e₂ := by
  rw [← φ.isGraphNimLosing_iff w, isGraphNimLosing_top_fin_three_iff_const]
  constructor
  · intro h e₁ e₂
    let f₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨Sym2.map φ e₁.1, by
      rcases e₁ with ⟨e₁, he₁⟩
      induction e₁ using Sym2.ind with | _ a b => exact φ.map_rel_iff.mpr he₁⟩
    let f₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨Sym2.map φ e₂.1, by
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₂ using Sym2.ind with | _ a b => exact φ.map_rel_iff.mpr he₂⟩
    have hf := h f₁ f₂
    have hmap1 : φ.mapWeight w f₁ = w e₁ := by
      rcases e₁ with ⟨e₁, he₁⟩
      induction e₁ using Sym2.ind with | _ a b =>
      simp [Iso.mapWeight_apply, f₁]
    have hmap2 : φ.mapWeight w f₂ = w e₂ := by
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₂ using Sym2.ind with | _ a b =>
      simp [Iso.mapWeight_apply, f₂]
    omega
  · intro h f₁ f₂
    rcases f₁ with ⟨f₁, hf₁⟩
    rcases f₂ with ⟨f₂, hf₂⟩
    induction f₁ using Sym2.ind with | _ a₁ b₁ =>
    induction f₂ using Sym2.ind with | _ a₂ b₂ =>
    simp only [Iso.mapWeight_apply, Sym2.map_mk]
    exact h _ _

/-- Any simple graph isomorphic to `⊤ : SimpleGraph (Fin 3)` is Graph Nim winning if and only if
some two edges carry distinct weights. -/
theorem isGraphNimWinning_iff_of_iso_top_fin_three [Finite V] {G : SimpleGraph V}
    (φ : G ≃g (⊤ : SimpleGraph (Fin 3))) (w : G.edgeSet → ℕ) :
    G.IsGraphNimWinning w ↔ ∃ e₁ e₂ : G.edgeSet, w e₁ ≠ w e₂ := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing,
    isGraphNimLosing_iff_const_of_iso_top_fin_three φ w]
  push Not
  rfl

/-- **Williams's Triangle Theorem (intrinsic cardinal-3 form)**: if `G` is a simple graph on a
3-element finite vertex type having 3 edges, then a weight configuration on `G` is Graph Nim losing
if and only if all edge weights are equal. -/
theorem isGraphNimLosing_iff_const_of_card_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 3)
    (hE : G.edgeFinset.card = 3) (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w ↔ ∀ e₁ e₂ : G.edgeSet, w e₁ = w e₂ := by
  classical
  let eV : V ≃ Fin 3 := Fintype.equivFinOfCardEq hV
  have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = 3 := by
    have hbij : (⊤ : SimpleGraph V).edgeFinset.card =
        (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map eV e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, top_adj, Sym2.map_mk] at he ⊢
        exact eV.injective.ne he
      · intro e₁ _ e₂ _ heq
        exact (Sym2.map.injective eV.injective) heq
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        refine ⟨s(eV.symm a, eV.symm b), ?_, by simp⟩
        simp only [mem_edgeFinset, mem_edgeSet, top_adj] at he ⊢
        exact eV.symm.injective.ne he
    rw [hbij]
    decide
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, top_adj] at he ⊢
    exact he.ne
  have heq_finset : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hE, htop_card])
  have hG_top : G = ⊤ := by
    ext a b
    constructor
    · intro hab
      exact hab.ne
    · intro hab
      have hmem : s(a, b) ∈ G.edgeFinset := by
        rw [heq_finset]
        simpa [mem_edgeFinset, mem_edgeSet] using hab
      simpa [mem_edgeFinset, mem_edgeSet] using hmem
  let φ : G ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro a b
        rw [hG_top]
        exact eV.injective.ne_iff }
  exact isGraphNimLosing_iff_const_of_iso_top_fin_three φ w

/-- Intrinsic cardinal-3 form of Williams's Triangle Theorem for winning positions. -/
theorem isGraphNimWinning_iff_of_card_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 3)
    (hE : G.edgeFinset.card = 3) (w : G.edgeSet → ℕ) :
    G.IsGraphNimWinning w ↔ ∃ e₁ e₂ : G.edgeSet, w e₁ ≠ w e₂ := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing,
    isGraphNimLosing_iff_const_of_card_three hV hE w]
  push Not
  rfl

end GeneralTriangle

section Witnesses

/-- Concrete benchmark on `⊤ : SimpleGraph (Fin 3)`: uniform edge weights `(5, 5, 5)` are Graph
Nim losing, while unequal edge weights `(5, 5, 4)` (weight `4` on `s(0, 2)` and `5` elsewhere) are
Graph Nim winning. -/
theorem exists_top_fin_three_graphNim_witness :
    let K3 : SimpleGraph (Fin 3) := ⊤
    K3.IsGraphNimLosing (fun _ ↦ 5) ∧
      K3.IsGraphNimWinning (fun e ↦ if (e : Sym2 (Fin 3)) = s(0, 2) then 4 else 5) := by
  intro K3
  refine ⟨?_, ?_⟩
  · rw [isGraphNimLosing_top_fin_three_iff]
    exact ⟨rfl, rfl⟩
  · rw [isGraphNimWinning_top_fin_three_iff]
    decide

end Witnesses

end SimpleGraph
