/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Defs
import TauCeti.Combinatorics.Network.Rounding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/-!
# Edge Colorings, Multiplicity Counts, and Bahmanian's Vertex Detachment Theorem

This module develops edge colorings, vertex/pair multiplicity counts, and vertex detachments for
generalized graphs with semi-edges (`PaperLib.SemiEdgeGraph`), culminating in Bahmanian's vertex
detachment theorem (Bahmanian 2012, Theorem 4.1) proved unconditionally under standard Lean axioms
via rational network circulation rounding.

## Main definitions

* `PaperLib.SemiEdgeGraph.IsEdgeColoring`, `PaperLib.SemiEdgeGraph.colorSubgraph`: mate-invariant
  edge colorings and monochromatic spanning subgraphs.
* `PaperLib.SemiEdgeGraph.semiEdgeCount`, `PaperLib.SemiEdgeGraph.loopCount`,
  `PaperLib.SemiEdgeGraph.betweenDartCount`: $1$-loop, $2$-loop, and ordinary edge counts.
* `PaperLib.SemiEdgeGraph.IsVertexDetachment`: $p$-vertex detachment of `G` at `α`.

## Main results

* `PaperLib.SemiEdgeGraph.two_mul_loopCount`,
  `PaperLib.SemiEdgeGraph.degree_eq_semiEdgeCount_add_two_mul_loopCount_add_sum_betweenDartCount`,
  `PaperLib.SemiEdgeGraph.isSimple_iff_counts`: loop parity, degree decomposition, and simplicity.
* `PaperLib.SemiEdgeGraph.IsVertexDetachment.degree_colorSubgraph_inl`,
  `PaperLib.SemiEdgeGraph.IsVertexDetachment.semiEdgeCount_inl`,
  `PaperLib.SemiEdgeGraph.IsVertexDetachment.loopCount_inl`,
  `PaperLib.SemiEdgeGraph.IsVertexDetachment.betweenDartCount_inl_inl`: invariance away from `α`.
* `PaperLib.SemiEdgeGraph.exists_vertexDetachment`,
  `PaperLib.SemiEdgeGraph.exists_vertexDetachment_exact`: Bahmanian's vertex detachment theorem and
  its exact-divisibility specialization.

## References

* Bahmanian, M. A. (2012). Detachments of hypergraphs I: The Berge–Johnson problem.
  *Combinatorics, Probability and Computing*, 21(4), 483–495. DOI: `10.1017/s0963548312000041`.
* Malnič, A., Nedela, R., & Škoviera, M. (2000). Lifting graph automorphisms by voltage
  assignments. *European Journal of Combinatorics*, 21(7), 927–947. DOI: `10.1006/eujc.2000.0390`.
* Bondy, J. A., & Murty, U. S. R. (2007). *Graph Theory*. Springer.
  DOI: `10.1007/978-1-84628-970-5`.
* Chartrand, G., Lesniak, L., & Zhang, P. (2015). *Graphs & Digraphs*. CRC Press.
  DOI: `10.1201/b19731`.
-/

public section

namespace PaperLib

open scoped Function

universe u v w

namespace SemiEdgeGraph

/-! ### 1. Edge colorings and monochromatic subgraphs -/

section Coloring

variable {V : Type u} {D : Type v} {κ : Type w}

/-- A map `c : D → κ` is an edge coloring of a generalized graph `G` if `c` is invariant under
the dart-pairing involution `G.mate`. -/
@[expose] def IsEdgeColoring (G : SemiEdgeGraph V D) (c : D → κ) : Prop :=
  ∀ d : D, c (G.mate d) = c d

theorem isEdgeColoring_def (G : SemiEdgeGraph V D) (c : D → κ) :
    G.IsEdgeColoring c = ∀ d : D, c (G.mate d) = c d := rfl

theorem isEdgeColoring_iff {G : SemiEdgeGraph V D} {c : D → κ} :
    G.IsEdgeColoring c ↔ ∀ d : D, c (G.mate d) = c d := Iff.rfl

/-- Paired darts receive the same color under an edge coloring. -/
theorem IsEdgeColoring.mate_eq {G : SemiEdgeGraph V D} {c : D → κ}
    (hc : G.IsEdgeColoring c) (d : D) : c (G.mate d) = c d := hc d

/-- Every color fiber `{d : D | c d = ℓ}` of an edge coloring is mate-closed. -/
theorem IsEdgeColoring.isMateClosed_fiber {G : SemiEdgeGraph V D} {c : D → κ}
    (hc : G.IsEdgeColoring c) (ℓ : κ) : G.IsMateClosed {d : D | c d = ℓ} :=
  fun d hd ↦ (hc d).trans hd

/-- The monochromatic spanning subgraph of `G` formed by all darts of color `ℓ`. -/
@[expose] def colorSubgraph (G : SemiEdgeGraph V D) (c : D → κ)
    (hc : G.IsEdgeColoring c) (ℓ : κ) : SemiEdgeGraph V {d : D // c d = ℓ} :=
  G.restrictDarts {d : D | c d = ℓ} (hc.isMateClosed_fiber ℓ)

theorem colorSubgraph_def (G : SemiEdgeGraph V D) (c : D → κ) (hc : G.IsEdgeColoring c) (ℓ : κ) :
    G.colorSubgraph c hc ℓ = G.restrictDarts {d : D | c d = ℓ} (hc.isMateClosed_fiber ℓ) := rfl

@[simp, grind =] theorem colorSubgraph_inc (G : SemiEdgeGraph V D) (c : D → κ)
    (hc : G.IsEdgeColoring c) (ℓ : κ) (d : {d : D // c d = ℓ}) :
    (G.colorSubgraph c hc ℓ).inc d = G.inc d.1 := rfl

@[simp, grind =] theorem colorSubgraph_mate_coe (G : SemiEdgeGraph V D) (c : D → κ)
    (hc : G.IsEdgeColoring c) (ℓ : κ) (d : {d : D // c d = ℓ}) :
    ((G.colorSubgraph c hc ℓ).mate d : D) = G.mate d.1 := rfl

@[simp] theorem degree_colorSubgraph (G : SemiEdgeGraph V D) (c : D → κ)
    (hc : G.IsEdgeColoring c) (ℓ : κ) (v : V) :
    (G.colorSubgraph c hc ℓ).degree v = (G.dartSet v ∩ {d : D | c d = ℓ}).ncard :=
  G.degree_restrictDarts {d : D | c d = ℓ} (hc.isMateClosed_fiber ℓ) v

end Coloring

/-! ### 2. Multiplicity counts and degree decomposition -/

section Multiplicities

variable {V : Type u} {D : Type v}

/-- The number of $1$-loops (semi-edges) incident to `v` in `G`. -/
noncomputable def semiEdgeCount (G : SemiEdgeGraph V D) (v : V) : ℕ :=
  {d : D | G.inc d = v ∧ G.IsSemiEdge d}.ncard

theorem semiEdgeCount_def (G : SemiEdgeGraph V D) (v : V) :
    G.semiEdgeCount v = {d : D | G.inc d = v ∧ G.IsSemiEdge d}.ncard := by
  rw [semiEdgeCount]

/-- The number of $2$-loops incident to `v` in `G` (half the number of loop darts at `v`). -/
noncomputable def loopCount (G : SemiEdgeGraph V D) (v : V) : ℕ :=
  {d : D | G.inc d = v ∧ G.IsLoopDart d}.ncard / 2

theorem loopCount_def (G : SemiEdgeGraph V D) (v : V) :
    G.loopCount v = {d : D | G.inc d = v ∧ G.IsLoopDart d}.ncard / 2 := by
  rw [loopCount]

/-- The number of ordinary edges between `u` and `v` in `G` (zero when `u = v`). -/
noncomputable def betweenDartCount (G : SemiEdgeGraph V D) (u v : V) : ℕ :=
  {d : D | G.inc d = u ∧ G.inc (G.mate d) = v ∧ G.IsOrdinaryDart d}.ncard

theorem betweenDartCount_def (G : SemiEdgeGraph V D) (u v : V) :
    G.betweenDartCount u v =
      {d : D | G.inc d = u ∧ G.inc (G.mate d) = v ∧ G.IsOrdinaryDart d}.ncard := by
  rw [betweenDartCount]

@[simp] theorem betweenDartCount_self (G : SemiEdgeGraph V D) (v : V) :
    G.betweenDartCount v v = 0 := by
  have hempty : {d : D | G.inc d = v ∧ G.inc (G.mate d) = v ∧ G.IsOrdinaryDart d} = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ho ↦ ho (h2.trans h1.symm)
  rw [betweenDartCount_def, hempty, Set.ncard_empty]

/-- For distinct vertices `u ≠ v`, `G.betweenDartCount u v` counts all darts from `u` to `v`. -/
theorem betweenDartCount_eq_ncard_of_ne (G : SemiEdgeGraph V D) {u v : V} (hne : u ≠ v) :
    G.betweenDartCount u v = {d : D | G.inc d = u ∧ G.inc (G.mate d) = v}.ncard := by
  rw [betweenDartCount_def]; congr 1; ext d
  simp only [Set.mem_ofPred_eq, isOrdinaryDart_iff, and_congr_right_iff]
  exact fun hu ↦ ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, by rw [hu, hv]; exact hne.symm⟩⟩

/-- Symmetry of ordinary edge multiplicities between vertex pairs. -/
theorem betweenDartCount_symm (G : SemiEdgeGraph V D) (u v : V) :
    G.betweenDartCount u v = G.betweenDartCount v u := by
  rw [betweenDartCount_def, betweenDartCount_def]
  exact Set.ncard_congr (fun d _ ↦ G.mate d)
    (fun d hd ↦ ⟨hd.2.1, by rw [G.mate_mate]; exact hd.1, hd.2.2.mate⟩)
    (fun _ _ _ _ h ↦ G.mate_injective h)
    (fun d hd ↦ ⟨G.mate d, ⟨hd.2.1, by rw [G.mate_mate]; exact hd.1, hd.2.2.mate⟩, G.mate_mate d⟩)

private lemma two_dvd_ncard_loopDart [Finite D] (G : SemiEdgeGraph V D) (P : D → Prop)
    (hP : ∀ d : D, G.IsLoopDart d → (P (G.mate d) ↔ P d)) :
    2 ∣ {d : D | G.IsLoopDart d ∧ P d}.ncard := by
  classical
  cases nonempty_fintype D
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let S : Finset D := Finset.univ.filter fun d ↦ G.IsLoopDart d ∧ P d
  let Slt : Finset D := S.filter fun d ↦ (eD d).val < (eD (G.mate d)).val
  let Sgt : Finset D := S.filter fun d ↦ (eD (G.mate d)).val < (eD d).val
  have hS_eq : {d : D | G.IsLoopDart d ∧ P d}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext d; simp [S]
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
  have hunion : Slt ∪ Sgt = S := by
    ext d; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hd ↦ ?_⟩
    have hl : G.IsLoopDart d := (Finset.mem_filter.mp hd).2.1
    have hval : (eD (G.mate d)).val ≠ (eD d).val := fun hv ↦ hl.1 (eD.injective (Fin.ext hv))
    rcases lt_or_gt_of_ne hval with hlt | hgt <;> [exact Or.inr ⟨hd, hlt⟩; exact Or.inl ⟨hd, hgt⟩]
  have hcard_eq : Sgt.card = Slt.card :=
    Finset.card_bij (fun d _ ↦ G.mate d)
      (fun d hd ↦ by
        simp only [Sgt, Slt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact ⟨⟨hd.1.1.mate, (hP d hd.1.1).mpr hd.1.2⟩, by rw [G.mate_mate]; exact hd.2⟩)
      (fun _ _ _ _ h ↦ G.mate_injective h)
      (fun d hd ↦ by
        simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact ⟨G.mate d, ⟨⟨hd.1.1.mate, (hP d hd.1.1).mpr hd.1.2⟩, by rw [G.mate_mate]; exact hd.2⟩,
          G.mate_mate d⟩)
  rw [hS_eq, ← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, ← two_mul]
  exact dvd_mul_right 2 Slt.card

/-- On a finite dart type, the number of loop darts at `v` is twice `G.loopCount v`. -/
theorem two_mul_loopCount [Finite D] (G : SemiEdgeGraph V D) (v : V) :
    2 * G.loopCount v = {d : D | G.inc d = v ∧ G.IsLoopDart d}.ncard := by
  rw [loopCount_def]
  have hdvd : 2 ∣ {d : D | G.IsLoopDart d ∧ G.inc d = v}.ncard :=
    two_dvd_ncard_loopDart G (fun d ↦ G.inc d = v) fun _ hl ↦ by rw [hl.2]
  have heq : {d : D | G.inc d = v ∧ G.IsLoopDart d} = {d : D | G.IsLoopDart d ∧ G.inc d = v} := by
    ext d; exact and_comm
  rw [heq]; exact Nat.mul_div_cancel' hdvd

/-- Exact vertex degree decomposition into $1$-loops (semi-edges), $2$-loops, and ordinary
edges to distinct neighbors. -/
theorem degree_eq_semiEdgeCount_add_two_mul_loopCount_add_sum_betweenDartCount
    [Fintype V] [DecidableEq V] [Finite D] (G : SemiEdgeGraph V D) (v : V) :
    G.degree v =
      G.semiEdgeCount v + 2 * G.loopCount v +
        ∑ u ∈ Finset.univ.erase v, G.betweenDartCount v u := by
  classical
  cases nonempty_fintype D
  have hcard_set : ∀ P : D → Prop, {d : D | P d}.ncard = (Finset.univ.filter P).card := fun P ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext d; simp
  rw [degree_def, semiEdgeCount_def, G.two_mul_loopCount v]
  simp_rw [betweenDartCount_def, hcard_set]
  let S := Finset.univ.filter fun d : D ↦ G.inc d = v
  let Ssemi := Finset.univ.filter fun d : D ↦ G.inc d = v ∧ G.IsSemiEdge d
  let Sloop := Finset.univ.filter fun d : D ↦ G.inc d = v ∧ G.IsLoopDart d
  let Sord := Finset.univ.filter fun d : D ↦ G.inc d = v ∧ G.IsOrdinaryDart d
  have hpart1 : Ssemi ∪ Sloop ∪ Sord = S := by
    ext d; simp only [S, Ssemi, Sloop, Sord, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ((h | h) | h) <;> exact h.1, fun hv ↦ ?_⟩
    rcases G.isSemiEdge_or_isLoopDart_or_isOrdinaryDart d with hs | hl | ho
    · exact Or.inl (Or.inl ⟨hv, hs⟩)
    · exact Or.inl (Or.inr ⟨hv, hl⟩)
    · exact Or.inr ⟨hv, ho⟩
  have hdisj12 : Disjoint Ssemi Sloop := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Ssemi, Sloop, Finset.mem_filter] at h1 h2; exact h1.2.2.not_isLoopDart h2.2.2
  have hdisj123 : Disjoint (Ssemi ∪ Sloop) Sord := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Ssemi, Sloop, Sord, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> exact h1.2.2.not_isOrdinaryDart h2.2.2
  have hfib : Sord.card = ∑ u ∈ Finset.univ.erase v,
      (Finset.univ.filter fun d : D ↦
        G.inc d = v ∧ G.inc (G.mate d) = u ∧ G.IsOrdinaryDart d).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun d ↦ G.inc (G.mate d))
      (t := Finset.univ.erase v)]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1; ext d; simp only [Sord, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · intro d hd
      have hd' := (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).2
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun heq ↦ hd'.2 (heq.trans hd'.1.symm), Finset.mem_univ _⟩
  have hS_goal : (Finset.univ.filter (G.dartSet v).Mem).card = S.card := by
    congr 1; ext d; simp [S]
  rw [hS_goal, ← hpart1, Finset.card_union_of_disjoint hdisj123,
    Finset.card_union_of_disjoint hdisj12, hfib]
  dsimp only [Ssemi, Sloop]
  congr 1
  · congr 1 <;> exact congrArg Finset.card (by ext; simp)
  · exact Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card (by ext; simp)

/-- On a finite dart type, `G` has no semi-edges if and only if `G.semiEdgeCount v = 0` for
every vertex `v`. -/
theorem noSemiEdges_iff_semiEdgeCount_eq_zero [Finite D] {G : SemiEdgeGraph V D} :
    G.NoSemiEdges ↔ ∀ v : V, G.semiEdgeCount v = 0 := by
  refine ⟨fun hNS v ↦ ?_, fun h d hd ↦ ?_⟩
  · have hempty : {d : D | G.inc d = v ∧ G.IsSemiEdge d} = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ hd ↦ hNS d hd
    rw [semiEdgeCount_def, hempty, Set.ncard_empty]
  · have hv := h (G.inc d); rw [semiEdgeCount_def, Set.ncard_eq_zero] at hv
    have hmem : d ∈ {d' : D | G.inc d' = G.inc d ∧ G.IsSemiEdge d'} := ⟨rfl, hd⟩
    rw [hv] at hmem; exact hmem

/-- On a finite dart type, `G` is loopless if and only if `G.loopCount v = 0` for every
vertex `v`. -/
theorem loopless_iff_loopCount_eq_zero [Finite D] {G : SemiEdgeGraph V D} :
    G.Loopless ↔ ∀ v : V, G.loopCount v = 0 := by
  refine ⟨fun hL v ↦ ?_, fun h d hd ↦ ?_⟩
  · have hempty : {d : D | G.inc d = v ∧ G.IsLoopDart d} = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ hd ↦ hL d hd
    rw [loopCount_def, hempty, Set.ncard_empty, Nat.zero_div]
  · have hv := G.two_mul_loopCount (G.inc d)
    rw [h (G.inc d), mul_zero, eq_comm, Set.ncard_eq_zero] at hv
    have hmem : d ∈ {d' : D | G.inc d' = G.inc d ∧ G.IsLoopDart d'} := ⟨rfl, hd⟩
    rw [hv] at hmem; exact hmem

/-- Characterization of simple finite generalized graphs in terms of multiplicity counts. -/
theorem isSimple_iff_counts [Finite D] {G : SemiEdgeGraph V D} :
    G.IsSimple ↔
      (∀ v : V, G.semiEdgeCount v = 0) ∧
      (∀ v : V, G.loopCount v = 0) ∧
      (∀ u v : V, u ≠ v → G.betweenDartCount u v ≤ 1) := by
  rw [isSimple_iff, noSemiEdges_iff_semiEdgeCount_eq_zero, loopless_iff_loopCount_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hpar u v _ ↦ ?_, fun h d₁ d₂ ho₁ ho₂ hsrc htgt ↦ ?_⟩
  · rw [betweenDartCount_def, Set.ncard_le_one_iff (hs := Set.toFinite _)]
    exact fun hd₁ hd₂ ↦
      hpar hd₁.2.2 hd₂.2.2 (hd₁.1.trans hd₂.1.symm) (hd₁.2.1.trans hd₂.2.1.symm)
  · have hle := h (G.inc d₁) (G.inc (G.mate d₁)) ho₁.symm
    rw [betweenDartCount_def, Set.ncard_le_one_iff (hs := Set.toFinite _)] at hle
    exact hle ⟨rfl, rfl, ho₁⟩ ⟨hsrc.symm, htgt.symm, ho₂⟩

end Multiplicities

/-! ### 3. Vertex detachments and invariance away from the split vertex -/

section Detachment

variable {V : Type u} {D : Type v} {κ : Type w}

/-- A generalized graph `F` on vertex type `{v : V // v ≠ α} ⊕ Fin p` with the same dart set `D`
is a `p`-vertex detachment of `G` at `α` if `F.mate = G.mate`, every dart not incident to `α`
keeps its original endpoint in `{v : V // v ≠ α}`, and every dart incident to `α` is reassigned to
one of the `p` split copies `Sum.inr i` (`i : Fin p`). -/
@[expose] def IsVertexDetachment (G : SemiEdgeGraph V D) (α : V) (p : ℕ)
    (F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin p) D) : Prop :=
  F.mate = G.mate ∧
    (∀ d : D, G.inc d ≠ α → ∃ h : G.inc d ≠ α, F.inc d = Sum.inl ⟨G.inc d, h⟩) ∧
    ∀ d : D, G.inc d = α → ∃ i : Fin p, F.inc d = Sum.inr i

theorem isVertexDetachment_def (G : SemiEdgeGraph V D) (α : V) (p : ℕ)
    (F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin p) D) :
    G.IsVertexDetachment α p F =
      (F.mate = G.mate ∧
        (∀ d : D, G.inc d ≠ α → ∃ h : G.inc d ≠ α, F.inc d = Sum.inl ⟨G.inc d, h⟩) ∧
        ∀ d : D, G.inc d = α → ∃ i : Fin p, F.inc d = Sum.inr i) := rfl

section
variable {G : SemiEdgeGraph V D} {α : V} {p : ℕ}
    {F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin p) D}

theorem IsVertexDetachment.mate_eq (hdet : G.IsVertexDetachment α p F) : F.mate = G.mate := hdet.1

theorem IsVertexDetachment.inc_eq_inl (hdet : G.IsVertexDetachment α p F) {d : D}
    (hd : G.inc d ≠ α) : F.inc d = Sum.inl ⟨G.inc d, hd⟩ := (hdet.2.1 d hd).2

theorem IsVertexDetachment.inc_inl_iff (hdet : G.IsVertexDetachment α p F) (d : D)
    (u : {v : V // v ≠ α}) : F.inc d = Sum.inl u ↔ G.inc d = u.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hd : G.inc d = α
    · obtain ⟨i, hi⟩ := hdet.2.2 d hd; rw [hi] at h; cases h
    · rw [hdet.inc_eq_inl hd] at h; injection h with hu; exact congrArg Subtype.val hu
  · have hd : G.inc d ≠ α := h ▸ u.2
    rw [hdet.inc_eq_inl hd]; congr 1; exact Subtype.ext h

theorem IsVertexDetachment.proj_inc (hdet : G.IsVertexDetachment α p F) (d : D) :
    Sum.elim Subtype.val (fun _ : Fin p ↦ α) (F.inc d) = G.inc d := by
  by_cases hd : G.inc d = α
  · obtain ⟨i, hi⟩ := hdet.2.2 d hd; rw [hi, Sum.elim_inr, hd]
  · rw [hdet.inc_eq_inl hd, Sum.elim_inl]

/-- Any edge coloring of `G` remains an edge coloring of any vertex detachment `F` of `G`. -/
theorem IsEdgeColoring.of_isVertexDetachment {c : D → κ} (hc : G.IsEdgeColoring c)
    (hdet : G.IsVertexDetachment α p F) : F.IsEdgeColoring c :=
  fun d ↦ by rw [hdet.mate_eq]; exact hc d

/-- Monochromatic degrees of unsplit vertices are preserved under vertex detachment. -/
theorem IsVertexDetachment.degree_colorSubgraph_inl (hdet : G.IsVertexDetachment α p F) (c : D → κ)
    (hc : G.IsEdgeColoring c) (ℓ : κ) (u : {v : V // v ≠ α}) :
    (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inl u) =
      (G.colorSubgraph c hc ℓ).degree u.1 := by
  rw [degree_colorSubgraph, degree_colorSubgraph]; congr 1; ext d; simp [hdet.inc_inl_iff d u]

/-- Semi-edge counts of unsplit vertices are preserved under vertex detachment. -/
theorem IsVertexDetachment.semiEdgeCount_inl (hdet : G.IsVertexDetachment α p F)
    (u : {v : V // v ≠ α}) : F.semiEdgeCount (Sum.inl u) = G.semiEdgeCount u.1 := by
  rw [semiEdgeCount_def, semiEdgeCount_def]; congr 1; ext d
  simp [hdet.inc_inl_iff d u, hdet.mate_eq]

/-- Loop counts of unsplit vertices are preserved under vertex detachment. -/
theorem IsVertexDetachment.loopCount_inl (hdet : G.IsVertexDetachment α p F)
    (u : {v : V // v ≠ α}) : F.loopCount (Sum.inl u) = G.loopCount u.1 := by
  rw [loopCount_def, loopCount_def]; congr 2; ext d
  simp only [Set.mem_ofPred_eq, isLoopDart_iff, hdet.mate_eq]
  rw [hdet.inc_inl_iff d u]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
  · have h3' : F.inc (G.mate d) = Sum.inl u := h3.trans ((hdet.inc_inl_iff d u).mpr h1)
    exact ((hdet.inc_inl_iff (G.mate d) u).mp h3').trans h1.symm
  · rw [(hdet.inc_inl_iff d u).mpr h1, (hdet.inc_inl_iff (G.mate d) u).mpr (h3.trans h1)]

/-- Ordinary edge multiplicities between unsplit vertices are preserved under vertex detachment. -/
theorem IsVertexDetachment.betweenDartCount_inl_inl (hdet : G.IsVertexDetachment α p F)
    (u w : {v : V // v ≠ α}) :
    F.betweenDartCount (Sum.inl u) (Sum.inl w) = G.betweenDartCount u.1 w.1 := by
  rw [betweenDartCount_def, betweenDartCount_def]; congr 1; ext d
  simp only [Set.mem_ofPred_eq, isOrdinaryDart_iff, hdet.mate_eq]
  rw [hdet.inc_inl_iff d u, hdet.inc_inl_iff (G.mate d) w]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun h ↦ h3 ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun h ↦ h3 ?_⟩⟩
  · rw [(hdet.inc_inl_iff (G.mate d) w).mpr h2, (hdet.inc_inl_iff d u).mpr h1]
    exact congrArg Sum.inl (Subtype.ext (h2.symm.trans (h.trans h1)))
  · rw [(hdet.inc_inl_iff (G.mate d) w).mpr h2, (hdet.inc_inl_iff d u).mpr h1] at h
    injection h with hwu; exact h2.trans ((congrArg Subtype.val hwu).trans h1.symm)

/-- If every $2$-loop at `α` is split across distinct copies in `Fin p`, then each split vertex
`Sum.inr i` has zero $2$-loops. -/
theorem IsVertexDetachment.loopCount_inr_eq_zero (hdet : G.IsVertexDetachment α p F)
    (hloop : ∀ d : D, G.IsLoopDart d → G.inc d = α → F.inc (F.mate d) ≠ F.inc d)
    (i : Fin p) : F.loopCount (Sum.inr i) = 0 := by
  have hempty : {d : D | F.inc d = Sum.inr i ∧ F.IsLoopDart d} = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hi hl
    have hα : G.inc d = α := by
      have hp := hdet.proj_inc d; rw [hi, Sum.elim_inr] at hp; exact hp.symm
    have hGl : G.IsLoopDart d := ⟨hdet.mate_eq ▸ hl.1, by
      have hp := hdet.proj_inc (F.mate d)
      rw [hl.2, hi, Sum.elim_inr, hdet.mate_eq] at hp; exact hp.symm.trans hα.symm⟩
    exact hloop d hGl hα hl.2
  rw [loopCount_def, hempty, Set.ncard_empty, Nat.zero_div]

end

end Detachment

/-! ### 4. Network-flow rounding and Bahmanian's vertex detachment theorem -/

section MainTheorem

private inductive BinNetV (U : Type u) (κ : Type w) : Type (max u w)
  | src | snk | cat (t : Unit ⊕ U ⊕ Unit) | col (ℓ : κ)
  deriving DecidableEq

private def binNetVEquiv (U : Type u) (κ : Type w) :
    BinNetV U κ ≃ Unit ⊕ Unit ⊕ (Unit ⊕ U ⊕ Unit) ⊕ κ where
  toFun | .src => .inl () | .snk => .inr (.inl ())
        | .cat t => .inr (.inr (.inl t)) | .col ℓ => .inr (.inr (.inr ℓ))
  invFun | .inl () => .src | .inr (.inl ()) => .snk
         | .inr (.inr (.inl t)) => .cat t | .inr (.inr (.inr ℓ)) => .col ℓ
  left_inv | .src | .snk | .cat _ | .col _ => rfl
  right_inv | .inl () | .inr (.inl ()) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => rfl

private instance instFintypeBinNetV (U : Type u) (κ : Type w) [Fintype U] [Fintype κ] :
    Fintype (BinNetV U κ) := Fintype.ofEquiv _ (binNetVEquiv U κ).symm

private def BinNetQ (U : Type u) (κ : Type w) : BinNetV U κ → BinNetV U κ → Type
  | .src, .cat _ | .cat _, .col _ | .col _, .snk | .snk, .src => Unit
  | _, _ => Empty

private instance instFintypeBinNetQ (U : Type u) (κ : Type w) (x y : BinNetV U κ) :
    Fintype (BinNetQ U κ x y) := by cases x <;> cases y <;> dsimp [BinNetQ] <;> infer_instance

private lemma sum_binNetV {U : Type u} {κ : Type w} {M : Type*}
    [Fintype U] [Fintype κ] [AddCommMonoid M] (φ : BinNetV U κ → M) :
    (∑ x : BinNetV U κ, φ x) =
      φ .src + φ .snk + (∑ t : Unit ⊕ U ⊕ Unit, φ (.cat t)) + (∑ ℓ : κ, φ (.col ℓ)) := by
  rw [← Equiv.sum_comp (binNetVEquiv U κ).symm]
  simp only [binNetVEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type,
    Fintype.sum_unique, PUnit.default_eq_unit]; ac_rfl

private lemma sum_binNetQ_empty {U : Type u} {κ : Type w} {K : Type*} [AddCommMonoid K]
    (g : TauCeti.Assignment (BinNetQ U κ) K) (x y : BinNetV U κ)
    (h : BinNetQ U κ x y = Empty) : (∑ e : BinNetQ U κ x y, g e) = 0 :=
  Finset.sum_eq_zero fun e _ ↦ Empty.elim (h ▸ e)

private lemma sum_binNetQ_unit {U : Type u} {κ : Type w} {K : Type*} [AddCommMonoid K]
    (g : TauCeti.Assignment (BinNetQ U κ) K) (x y : BinNetV U κ)
    (e₀ : BinNetQ U κ x y) (h : ∀ e : BinNetQ U κ x y, e = e₀) :
    (∑ e : BinNetQ U κ x y, g e) = g e₀ :=
  Finset.sum_eq_single e₀ (fun e _ he ↦ absurd (h e) he) (fun h0 ↦ absurd (Finset.mem_univ e₀) h0)

private lemma excessAt_binNet {U : Type u} {κ : Type w} {K : Type*}
    [Fintype U] [Fintype κ] [AddCommGroup K]
    (g : TauCeti.Assignment (BinNetQ U κ) K) :
    TauCeti.excessAt g .src =
      g (x := .snk) (y := .src) () - ∑ t, g (x := .src) (y := .cat t) () ∧
    TauCeti.excessAt g .snk =
      (∑ ℓ, g (x := .col ℓ) (y := .snk) ()) - g (x := .snk) (y := .src) () ∧
    (∀ t, TauCeti.excessAt g (.cat t) =
      g (x := .src) (y := .cat t) () - ∑ ℓ, g (x := .cat t) (y := .col ℓ) ()) ∧
    (∀ ℓ, TauCeti.excessAt g (.col ℓ) =
      (∑ t, g (x := .cat t) (y := .col ℓ) ()) - g (x := .col ℓ) (y := .snk) ()) := by
  refine ⟨?_, ?_, fun t ↦ ?_, fun ℓ ↦ ?_⟩ <;> simp only [TauCeti.excessAt_def, sum_binNetV]
  · simp only [sum_binNetQ_empty g .src .src rfl, sum_binNetQ_empty g .src .snk rfl,
      sum_binNetQ_empty g (.cat _) .src rfl, sum_binNetQ_empty g (.col _) .src rfl,
      sum_binNetQ_empty g .src (.col _) rfl, sum_binNetQ_unit g .snk .src () fun () ↦ rfl]
    simp_rw [fun t ↦ sum_binNetQ_unit g .src (.cat t) () fun () ↦ rfl]
    simp only [Finset.sum_const_zero, add_zero, zero_add]
  · simp only [sum_binNetQ_empty g .src .snk rfl, sum_binNetQ_empty g .snk .snk rfl,
      sum_binNetQ_empty g (.cat _) .snk rfl, sum_binNetQ_empty g .snk (.cat _) rfl,
      sum_binNetQ_empty g .snk (.col _) rfl, sum_binNetQ_unit g .snk .src () fun () ↦ rfl]
    simp_rw [fun ℓ ↦ sum_binNetQ_unit g (.col ℓ) .snk () fun () ↦ rfl]
    simp only [Finset.sum_const_zero, add_zero, zero_add]
  · simp only [sum_binNetQ_empty g .snk (.cat t) rfl, sum_binNetQ_empty g (.cat t) .src rfl,
      sum_binNetQ_empty g (.cat t) .snk rfl, sum_binNetQ_empty g (.cat _) (.cat t) rfl,
      sum_binNetQ_empty g (.col _) (.cat t) rfl, sum_binNetQ_empty g (.cat t) (.cat _) rfl,
      sum_binNetQ_unit g .src (.cat t) () fun () ↦ rfl]
    simp_rw [fun ℓ ↦ sum_binNetQ_unit g (.cat t) (.col ℓ) () fun () ↦ rfl]
    simp only [Finset.sum_const_zero, add_zero, zero_add]
  · simp only [sum_binNetQ_empty g .src (.col ℓ) rfl, sum_binNetQ_empty g .snk (.col ℓ) rfl,
      sum_binNetQ_empty g (.col ℓ) .src rfl, sum_binNetQ_empty g (.col _) (.col ℓ) rfl,
      sum_binNetQ_empty g (.col ℓ) (.cat _) rfl, sum_binNetQ_empty g (.col ℓ) (.col _) rfl,
      sum_binNetQ_unit g (.col ℓ) .snk () fun () ↦ rfl]
    simp_rw [fun t ↦ sum_binNetQ_unit g (.cat t) (.col ℓ) () fun () ↦ rfl]
    simp only [Finset.sum_const_zero, add_zero, zero_add]

private lemma exists_matrix_rounding_rat {U : Type u} {κ : Type w}
    [Fintype U] [Fintype κ]
    (w : Unit ⊕ U ⊕ Unit → ℚ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (a : Unit ⊕ U ⊕ Unit → κ → ℕ) :
    ∃ x : Unit ⊕ U ⊕ Unit → κ → ℕ,
      (∀ t ℓ, x t ℓ ≤ a t ℓ) ∧
      (∀ t, ⌊∑ ℓ : κ, w t * (a t ℓ : ℚ)⌋ ≤ ((∑ ℓ : κ, x t ℓ : ℕ) : ℤ) ∧
        ((∑ ℓ : κ, x t ℓ : ℕ) : ℤ) ≤ ⌈∑ ℓ : κ, w t * (a t ℓ : ℚ)⌉) ∧
      (∀ ℓ, ⌊∑ t : Unit ⊕ U ⊕ Unit, w t * (a t ℓ : ℚ)⌋ ≤
        ((∑ t : Unit ⊕ U ⊕ Unit, x t ℓ : ℕ) : ℤ) ∧
        ((∑ t : Unit ⊕ U ⊕ Unit, x t ℓ : ℕ) : ℤ) ≤
        ⌈∑ t : Unit ⊕ U ⊕ Unit, w t * (a t ℓ : ℚ)⌉) := by
  let f : TauCeti.Assignment (BinNetQ U κ) ℚ := fun x y ↦
    match x, y with
    | .src, .cat t => fun () ↦ ∑ ℓ : κ, w t * (a t ℓ : ℚ)
    | .cat t, .col ℓ => fun () ↦ w t * (a t ℓ : ℚ)
    | .col ℓ, .snk => fun () ↦ ∑ t : Unit ⊕ U ⊕ Unit, w t * (a t ℓ : ℚ)
    | .snk, .src => fun () ↦ ∑ t : Unit ⊕ U ⊕ Unit, ∑ ℓ : κ, w t * (a t ℓ : ℚ)
    | .src, .src | .src, .snk | .src, .col _ | .cat _, .src | .cat _, .snk | .cat _, .cat _
    | .col _, .src | .col _, .cat _ | .col _, .col _ | .snk, .snk | .snk, .cat _
    | .snk, .col _ => Empty.elim
  have hcirc : TauCeti.IsCirculation f := by
    rw [TauCeti.isCirculation_iff]
    obtain ⟨hsrc, hsnk, hcat, hcol⟩ := excessAt_binNet f
    rintro (_ | _ | t | ℓ)
    · rw [hsrc]; simp [f]
    · rw [hsnk]; simp [f, Finset.sum_comm]
    · rw [hcat]; simp [f]
    · rw [hcol]; simp [f]
  obtain ⟨g, hgcirc, hgbound⟩ := TauCeti.exists_integerRounding_isCirculation f hcirc
  have hgex := (TauCeti.isCirculation_iff g).1 hgcirc
  obtain ⟨_, _, hgcat, hgcol⟩ := excessAt_binNet g
  let xZ : Unit ⊕ U ⊕ Unit → κ → ℤ := fun t ℓ ↦ g (x := .cat t) (y := .col ℓ) ()
  have hxZ_nonneg : ∀ t ℓ, 0 ≤ xZ t ℓ := fun t ℓ ↦
    (Int.le_floor.mpr (mul_nonneg (hw0 t) (Nat.cast_nonneg _))).trans
      (hgbound (x := .cat t) (y := .col ℓ) ()).1
  have hxZ_le : ∀ t ℓ, xZ t ℓ ≤ (a t ℓ : ℤ) := fun t ℓ ↦
    (hgbound (x := .cat t) (y := .col ℓ) ()).2.trans (Int.ceil_le.mpr (by
      simpa using mul_le_mul_of_nonneg_right (hw1 t) (Nat.cast_nonneg (α := ℚ) (a t ℓ))))
  let x : Unit ⊕ U ⊕ Unit → κ → ℕ := fun t ℓ ↦ (xZ t ℓ).toNat
  have hx_coe : ∀ t ℓ, (x t ℓ : ℤ) = xZ t ℓ := fun t ℓ ↦ Int.toNat_of_nonneg (hxZ_nonneg t ℓ)
  refine ⟨x, fun t ℓ ↦ Int.ofNat_le.mp ((hx_coe t ℓ).trans_le (hxZ_le t ℓ)), fun t ↦ ?_, fun ℓ ↦ ?_⟩
  · have hrow : ((∑ ℓ : κ, x t ℓ : ℕ) : ℤ) = g (x := .src) (y := .cat t) () := by
      have h1 := hgcat t; rw [hgex (.cat t)] at h1; simp only [Nat.cast_sum, hx_coe] at h1 ⊢
      exact (sub_eq_zero.mp h1.symm).symm
    rw [hrow]; exact hgbound (x := .src) (y := .cat t) ()
  · have hcol : ((∑ t : Unit ⊕ U ⊕ Unit, x t ℓ : ℕ) : ℤ) = g (x := .col ℓ) (y := .snk) () := by
      have h1 := hgcol ℓ; rw [hgex (.col ℓ)] at h1; simp only [Nat.cast_sum, hx_coe] at h1 ⊢
      exact sub_eq_zero.mp h1.symm
    rw [hcol]; exact hgbound (x := .col ℓ) (y := .snk) ()

private lemma nat_div_le_floor_div (n p : ℕ) (hp : 1 ≤ p) :
    ((n / p : ℕ) : ℤ) ≤ ⌊(n : ℚ) / (p : ℚ)⌋ := by
  rw [Int.le_floor, Int.cast_natCast, le_div_iff₀ (by exact_mod_cast (by omega : 0 < p))]
  exact_mod_cast Nat.div_mul_le_self n p

private lemma ceil_div_le_nat_div (n p : ℕ) (hp : 1 ≤ p) :
    ⌈(n : ℚ) / (p : ℚ)⌉ ≤ (((n + p - 1) / p : ℕ) : ℤ) := by
  rw [Int.ceil_le, Int.cast_natCast, div_le_iff₀ (by exact_mod_cast (by omega : 0 < p))]
  have hlt : n + p - 1 < p * ((n + p - 1) / p + 1) := Nat.lt_mul_div_succ (n + p - 1) (by omega)
  have hmul : p * ((n + p - 1) / p + 1) = (n + p - 1) / p * p + p := by ring
  exact_mod_cast (by omega : n ≤ (n + p - 1) / p * p)

private lemma ceil_div_choose_two_eq (m c : ℕ) (hc : 1 ≤ c) :
    (m + c - 1) / c = if m % c = 0 then m / c else m / c + 1 := by
  have hm : m = m / c * c + m % c := by rw [mul_comm]; exact (Nat.div_add_mod m c).symm
  have hr : m % c < c := Nat.mod_lt m (by omega)
  split_ifs with hr0
  · exact Nat.le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.succ_mul]; omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  · exact Nat.le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        rw [Nat.succ_mul, Nat.succ_mul]; omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.succ_mul]; omega))

private lemma ceil_div_le_of_le_mul {a b d : ℕ} (hd : 1 ≤ d) (h : a ≤ b * d) :
    (a + d - 1) / d ≤ b :=
  Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.succ_mul]; omega))

private lemma nat_div_sub_bounds {n p n₀ : ℕ} (hp : 2 ≤ p)
    (hlo : n / p ≤ n₀) (hhi : n₀ ≤ (n + p - 1) / p) :
    n / p ≤ (n - n₀) / (p - 1) ∧
      ((n - n₀) + (p - 1) - 1) / (p - 1) ≤ (n + p - 1) / p := by
  rw [ceil_div_choose_two_eq n p (by omega)] at hhi ⊢
  obtain ⟨q, r, hq, hr_eq, hn, hr⟩ : ∃ q r, q = n / p ∧ r = n % p ∧
      n = q * p + r ∧ r < p :=
    ⟨n / p, n % p, rfl, rfl, by rw [mul_comm]; exact (Nat.div_add_mod n p).symm,
      Nat.mod_lt n (by omega)⟩
  rw [← hq] at hlo ⊢; rw [← hr_eq] at hhi ⊢
  have hqp : q * p = q * (p - 1) + q := by zify [show 1 ≤ p by omega]; ring
  have _h2q : 2 * q ≤ q * p := by simpa [mul_comm] using Nat.mul_le_mul_left q hp
  have hn₀_le : n₀ ≤ n := by split_ifs at hhi with hr0 <;> omega
  have hq1 : (q + 1) * (p - 1) = q * (p - 1) + (p - 1) := by ring
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by split_ifs at hhi with hr0 <;> omega),
    ceil_div_le_of_le_mul (by omega) (by split_ifs at hhi ⊢ with hr0 <;> omega)⟩

private lemma nat_choose_two_sub_bounds {m p m₀ : ℕ} (hp : 2 ≤ p)
    (hlo : (2 * m) / p ≤ m₀) (hhi : m₀ ≤ (2 * m + p - 1) / p) :
    m / p.choose 2 ≤ m₀ / (p - 1) ∧
      (m₀ + (p - 1) - 1) / (p - 1) ≤ (m + p.choose 2 - 1) / p.choose 2 ∧
      (3 ≤ p → m / p.choose 2 ≤ (m - m₀) / (p - 1).choose 2 ∧
        ((m - m₀) + (p - 1).choose 2 - 1) / (p - 1).choose 2 ≤
          (m + p.choose 2 - 1) / p.choose 2) ∧
      (p = 2 → m - m₀ = 0) := by
  have hc_eq : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd]
  have hc_pos : 1 ≤ p.choose 2 := by
    have : 2 ≤ p * (p - 1) := Nat.mul_le_mul hp (by omega : 1 ≤ p - 1); omega
  rw [ceil_div_choose_two_eq m (p.choose 2) hc_pos]
  obtain ⟨q, r, hq, hr_eq, hm_eq, hr_lt⟩ : ∃ q r, q = m / p.choose 2 ∧
      r = m % p.choose 2 ∧ m = q * p.choose 2 + r ∧ r < p.choose 2 :=
    ⟨m / p.choose 2, m % p.choose 2, rfl, rfl,
      by rw [mul_comm]; exact (Nat.div_add_mod m (p.choose 2)).symm, Nat.mod_lt m (by omega)⟩
  rw [← hq, ← hr_eq]
  have h2m : 2 * m = q * p * (p - 1) + 2 * r := by
    rw [hm_eq, mul_add, mul_left_comm 2 q, hc_eq]; ring
  have hm₀_mul_hi : m₀ * p + 1 ≤ 2 * m + p := by
    have h1 := Nat.mul_le_mul_right p hhi; have h2 := Nat.div_mul_le_self (2 * m + p - 1) p; omega
  have hm₀_lo : q * (p - 1) ≤ m₀ := by
    refine le_trans ?_ hlo; rw [Nat.le_div_iff_mul_le (by omega)]
    have : q * (p - 1) * p = q * p * (p - 1) := by ring
    omega
  have hm₀_hi : m₀ ≤ (q + 1) * (p - 1) := by
    have _h2 : ((q + 1) * (p - 1) + 1) * p = q * p * (p - 1) + p * (p - 1) + p := by ring
    have _h1 : 2 * r + 2 ≤ p * (p - 1) := by omega
    refine Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (a := p) ?_)
    rw [Nat.succ_eq_add_one]; linarith
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr hm₀_lo, ?_, fun hp3 ↦ ?_, fun hp2 ↦ ?_⟩
  · apply ceil_div_le_of_le_mul (by omega)
    split_ifs with hr0
    · have _h2 : (q * (p - 1) + 1) * p = q * p * (p - 1) + p := by ring
      refine Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (a := p) ?_)
      rw [Nat.succ_eq_add_one]; linarith
    · exact hm₀_hi
  · have hc'_eq : 2 * (p - 1).choose 2 = (p - 1) * (p - 2) := by
      have hp12 : p - 1 - 1 = p - 2 := by omega
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (p - 1)).two_dvd, hp12]
    have hc'_pos : 1 ≤ (p - 1).choose 2 := by
      have : 2 ≤ (p - 1) * (p - 2) := Nat.mul_le_mul (by omega : 2 ≤ p - 1) (by omega : 1 ≤ p - 2)
      omega
    have hsplit_c : 2 * p.choose 2 = 2 * (p - 1) + 2 * (p - 1).choose 2 := by
      have : p * (p - 1) = 2 * (p - 1) + (p - 1) * (p - 2) := by zify [show 2 ≤ p by omega]; ring
      omega
    have hq_split : q * p.choose 2 = q * (p - 1) + q * (p - 1).choose 2 := by
      have : p.choose 2 = (p - 1) + (p - 1).choose 2 := by omega
      rw [this]; ring
    have h2m_lo : 2 * m ≤ m₀ * p + (p - 1) := by
      have hlt := Nat.lt_mul_div_succ (2 * m) (by omega : 0 < p)
      have hmp := Nat.mul_le_mul_left p hlo
      have hpm : p * ((2 * m) / p + 1) = p * ((2 * m) / p) + p := by ring
      have hcomm : p * m₀ = m₀ * p := mul_comm p m₀
      omega
    have hm₀_le_m : m₀ ≤ m := by
      have h3m : 3 * m ≤ m * p := by simpa [mul_comm] using Nat.mul_le_mul_right m hp3
      have _h2 : (m + 1) * p = m * p + p := by ring
      refine Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (a := p) ?_)
      rw [Nat.succ_eq_add_one]; linarith
    have hpm_step : p * (q * (p - 1).choose 2) = (p - 2) * (q * p.choose 2) := by
      have h2x : 2 * (p * (p - 1).choose 2) = 2 * ((p - 2) * p.choose 2) := by
        calc 2 * (p * (p - 1).choose 2) = p * ((p - 1) * (p - 2)) := by rw [← hc'_eq]; ring
          _ = (p - 2) * (2 * p.choose 2) := by rw [hc_eq]; ring
          _ = 2 * ((p - 2) * p.choose 2) := by ring
      have h1x : p * (p - 1).choose 2 = (p - 2) * p.choose 2 := by omega
      rw [mul_left_comm, h1x]; ring
    refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr ?_, ?_⟩
    · rcases eq_or_ne r 0 with hr0 | hrpos
      · have _h2 : (q * (p - 1) + 1) * p = q * p * (p - 1) + p := by ring
        have hm₀_le' : m₀ ≤ q * (p - 1) := by
          refine Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (a := p) ?_)
          rw [Nat.succ_eq_add_one]; linarith
        rw [hm_eq, hq_split]; omega
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hrpos
        have h3r : 3 * r ≤ p * r := Nat.mul_le_mul_right r hp3
        have hp2_eq : p * (q * p.choose 2) = (p - 2) * (q * p.choose 2) + 2 * (q * p.choose 2) := by
          zify [show 2 ≤ p by omega]; ring
        have h2q_eq : 2 * (q * p.choose 2) = q * p * (p - 1) := by
          rw [mul_left_comm, hc_eq]; ring
        have hpm_expand : p * m = p * (q * (p - 1).choose 2) + q * p * (p - 1) + p * r := by
          calc p * m = p * (q * p.choose 2) + p * r := by rw [hm_eq]; ring
            _ = p * (q * (p - 1).choose 2) + q * p * (p - 1) + p * r := by
                rw [hp2_eq, ← hpm_step, h2q_eq]
        have hpm_sub : p * (m - m₀) + m₀ * p = p * m := by
          rw [mul_comm m₀ p, ← mul_add, Nat.sub_add_cancel hm₀_le_m]
        have h2 : p * (m - m₀ + 1) = p * (m - m₀) + p := by ring
        have _hm₀_b : m₀ * p + 1 ≤ q * p * (p - 1) + 2 * r + p := by omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (a := p) (by linarith))
    · apply ceil_div_le_of_le_mul hc'_pos
      split_ifs with hr0
      · omega
      · have h1 : p * (2 * (m - m₀)) + 2 * (m₀ * p) = 2 * (p * m) := by zify [hm₀_le_m]; ring
        have h2 : 2 * (p * m) = 2 * (p - 2) * m + 4 * m := by zify [show 2 ≤ p by omega]; ring
        have _h2pm : p * (2 * (m - m₀)) ≤ 2 * (p - 2) * m + 2 * p - 2 := by omega
        have hrhs_expand : p * (2 * (q + 1) * (p - 1).choose 2) =
            2 * (p - 2) * (q * p.choose 2) + p * (p - 1) * (p - 2) := by
          calc p * (2 * (q + 1) * (p - 1).choose 2)
              = 2 * (p * (q * (p - 1).choose 2)) + p * (2 * (p - 1).choose 2) := by ring
            _ = 2 * (p - 2) * (q * p.choose 2) + p * (p - 1) * (p - 2) := by
                rw [hpm_step, hc'_eq]; ring
        have hmul : (p - 2) * (2 * r + 2) ≤ (p - 2) * (p * (p - 1)) :=
          Nat.mul_le_mul_left (p - 2) (by omega)
        have hl : (p - 2) * (2 * r + 2) + 2 = 2 * (p - 2) * r + 2 * (p - 1) := by
          zify [show 2 ≤ p by omega, show 1 ≤ p by omega]; ring
        have hr' : (p - 2) * (p * (p - 1)) = p * (p - 1) * (p - 2) := by ring
        have _hrem : 2 * (p - 2) * r + 2 * p ≤ p * (p - 1) * (p - 2) + 4 := by omega
        have hm_expand : 2 * (p - 2) * m = 2 * (p - 2) * (q * p.choose 2) + 2 * (p - 2) * r := by
          rw [hm_eq]; ring
        have _h3 : p * (2 * (q + 1) * (p - 1).choose 2 + 1) =
            p * (2 * (q + 1) * (p - 1).choose 2) + p := by ring
        have hlt1 : 2 * (m - m₀) < 2 * (q + 1) * (p - 1).choose 2 + 1 :=
          Nat.lt_of_mul_lt_mul_left (a := p) (by linarith)
        have hs_eq : 2 * (q + 1) * (p - 1).choose 2 = 2 * ((q + 1) * (p - 1).choose 2) := by ring
        omega
  · subst hp2; have _h2 : 2 * m / 2 = m := Nat.mul_div_right m (by omega); omega

private lemma sum_cat {U : Type u} {M : Type*}
    [Fintype U] [AddCommMonoid M] (φ : Unit ⊕ U ⊕ Unit → M) :
    (∑ t : Unit ⊕ U ⊕ Unit, φ t) =
      φ (Sum.inl ()) + (∑ u : U, φ (Sum.inr (Sum.inl u))) + φ (Sum.inr (Sum.inr ())) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit]; ac_rfl

private lemma exists_binaryVertexDetachment {V : Type u} {D : Type v} {κ : Type w}
    [Finite V] [Finite D] [Finite κ]
    (G : SemiEdgeGraph V D) (c : D → κ) (hc : G.IsEdgeColoring c)
    (α : V) (p : ℕ) (hp : 2 ≤ p) :
    ∃ F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin 2) D,
      ∃ hdet : G.IsVertexDetachment α 2 F,
        F.loopCount (Sum.inr 0) = 0 ∧
        (∀ ℓ : κ,
          (G.colorSubgraph c hc ℓ).degree α / p ≤
            (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 0) ∧
          (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 0) ≤
            ((G.colorSubgraph c hc ℓ).degree α + p - 1) / p ∧
          (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 1) =
            (G.colorSubgraph c hc ℓ).degree α -
              (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 0)) ∧
        (G.semiEdgeCount α / p ≤ F.semiEdgeCount (Sum.inr 0) ∧
          F.semiEdgeCount (Sum.inr 0) ≤ (G.semiEdgeCount α + p - 1) / p ∧
          F.semiEdgeCount (Sum.inr 1) = G.semiEdgeCount α - F.semiEdgeCount (Sum.inr 0)) ∧
        (∀ u : {v : V // v ≠ α},
          G.betweenDartCount α u.1 / p ≤ F.betweenDartCount (Sum.inr 0) (Sum.inl u) ∧
          F.betweenDartCount (Sum.inr 0) (Sum.inl u) ≤
            (G.betweenDartCount α u.1 + p - 1) / p ∧
          F.betweenDartCount (Sum.inr 1) (Sum.inl u) =
            G.betweenDartCount α u.1 - F.betweenDartCount (Sum.inr 0) (Sum.inl u)) ∧
        ((2 * G.loopCount α) / p ≤ F.betweenDartCount (Sum.inr 0) (Sum.inr 1) ∧
          F.betweenDartCount (Sum.inr 0) (Sum.inr 1) ≤
            (2 * G.loopCount α + p - 1) / p ∧
          F.loopCount (Sum.inr 1) =
            G.loopCount α - F.betweenDartCount (Sum.inr 0) (Sum.inr 1)) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype D; cases nonempty_fintype κ
  let U := {v : V // v ≠ α}
  let Cat := Unit ⊕ U ⊕ Unit
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let bucket : Cat → κ → Finset D
    | Sum.inl (), ℓ => Finset.univ.filter fun d ↦ G.inc d = α ∧ G.IsSemiEdge d ∧ c d = ℓ
    | Sum.inr (Sum.inl u), ℓ =>
        Finset.univ.filter fun d ↦ G.inc d = α ∧ G.inc (G.mate d) = u.1 ∧ c d = ℓ
    | Sum.inr (Sum.inr ()), ℓ => Finset.univ.filter fun d ↦
        G.inc d = α ∧ G.IsLoopDart d ∧ (eD d).val < (eD (G.mate d)).val ∧ c d = ℓ
  let w : Cat → ℚ
    | Sum.inl () => 1 / (p : ℚ)
    | Sum.inr (Sum.inl _) => 1 / (p : ℚ)
    | Sum.inr (Sum.inr ()) => 2 / (p : ℚ)
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hw0 : ∀ t, 0 ≤ w t := by rintro (⟨⟩ | u | ⟨⟩) <;> dsimp [w] <;> positivity
  have hw1 : ∀ t, w t ≤ 1 := by
    rintro (⟨⟩ | u | ⟨⟩) <;> dsimp [w] <;> rw [div_le_one hp_pos]
    · exact_mod_cast (by omega : 1 ≤ p)
    · exact_mod_cast (by omega : 1 ≤ p)
    · exact_mod_cast hp
  obtain ⟨x, hxle, hxrow, hxcol⟩ :=
    exists_matrix_rounding_rat (U := U) (κ := κ) w hw0 hw1 fun t ℓ ↦ (bucket t ℓ).card
  choose sub hsub_subset hsub_card using fun t ℓ ↦ Finset.exists_subset_card_eq (hxle t ℓ)
  have hsub_disj : ∀ t ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → Disjoint (sub t ℓ₁) (sub t ℓ₂) := by
    intro t ℓ₁ ℓ₂ hne; rw [Finset.disjoint_left]; intro d h1 h2
    have f1 := hsub_subset t ℓ₁ h1
    have f2 := hsub_subset t ℓ₂ h2
    rcases t with ⟨⟩ | u | ⟨⟩ <;> simp only [bucket, Finset.mem_filter] at f1 f2
    · exact hne (f1.2.2.2.symm.trans f2.2.2.2)
    · exact hne (f1.2.2.2.symm.trans f2.2.2.2)
    · exact hne (f1.2.2.2.2.symm.trans f2.2.2.2.2)
  let A₀ : Finset D :=
    (Finset.univ.biUnion fun ℓ ↦ sub (Sum.inl ()) ℓ) ∪
    ((Finset.univ.biUnion fun u : U ↦ Finset.univ.biUnion fun ℓ ↦ sub (Sum.inr (Sum.inl u)) ℓ) ∪
     (Finset.univ.biUnion fun ℓ ↦ sub (Sum.inr (Sum.inr ())) ℓ))
  have hA₀_inc : ∀ d ∈ A₀, G.inc d = α := by
    intro d hd
    simp only [A₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hd
    rcases hd with ⟨ℓ, h⟩ | ⟨u, ℓ, h⟩ | ⟨ℓ, h⟩ <;>
      exact (Finset.mem_filter.mp (hsub_subset _ _ h)).2.1
  let F : SemiEdgeGraph (U ⊕ Fin 2) D :=
    { inc := fun d ↦ if h : G.inc d ≠ α then Sum.inl ⟨G.inc d, h⟩
        else if d ∈ A₀ then Sum.inr 0 else Sum.inr 1
      mate := G.mate
      mate_involutive := G.mate_involutive }
  have hdet : G.IsVertexDetachment α 2 F := by
    refine ⟨rfl, fun d hd ↦ ⟨hd, ?_⟩, fun d hd ↦ ?_⟩
    · dsimp [F]; rw [dite_eq_left hd]
    · dsimp [F]; rw [dite_eq_right (not_not.mpr hd)]; split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hF_inr0 : ∀ d, F.inc d = Sum.inr 0 ↔ d ∈ A₀ := by
    intro d; dsimp [F]; split_ifs with hne hdA
    · simp [hdA]
    · simp [hdA]
    · exact ⟨fun h ↦ (by cases h), fun hdA ↦ absurd (hA₀_inc d hdA) hne⟩
  have hF_inr1 : ∀ d, F.inc d = Sum.inr 1 ↔ G.inc d = α ∧ d ∉ A₀ := by
    intro d; dsimp [F]; split_ifs with hne hdA <;> simp_all
  have hloop_char : ∀ d, G.inc d = α → G.IsLoopDart d →
      (d ∈ A₀ ↔ (eD d).val < (eD (G.mate d)).val ∧ d ∈ sub (Sum.inr (Sum.inr ())) (c d)) := by
    intro d hα hl
    simp only [A₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ Or.inr (Or.inr ⟨c d, h⟩)⟩
    rcases h with ⟨ℓ, h⟩ | ⟨u, ℓ, h⟩ | ⟨ℓ, h⟩
    · exact absurd (Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.1 hl.not_isSemiEdge
    · exact absurd ((Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.1.symm.trans (hl.2.trans hα)) u.2
    · have hf := Finset.mem_filter.mp (hsub_subset _ _ h)
      refine ⟨hf.2.2.2.1, ?_⟩; rwa [hf.2.2.2.2]
  have hloop_inr0 : F.loopCount (Sum.inr 0) = 0 := by
    have hempty : {d : D | F.inc d = Sum.inr 0 ∧ F.IsLoopDart d} = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hd0 hl
      have hα := hA₀_inc d ((hF_inr0 d).mp hd0)
      have hgl : G.IsLoopDart d := ⟨hl.1, by
        have hp1 := hdet.proj_inc d; have hp2 := hdet.proj_inc (F.mate d)
        rw [hd0, Sum.elim_inr] at hp1; rw [hl.2, hd0,
          Sum.elim_inr] at hp2; exact hp2.symm.trans hp1⟩
      have h1 := (hloop_char d hα hgl).mp ((hF_inr0 d).mp hd0)
      have h2 := (hloop_char (G.mate d) (hgl.2.trans hα) hgl.mate).mp
        ((hF_inr0 (G.mate d)).mp (hl.2.trans hd0))
      rw [G.mate_mate] at h2; omega
    rw [loopCount_def, hempty, Set.ncard_empty]
  have hrow_semi : (∑ ℓ : κ, (bucket (Sum.inl ()) ℓ).card) = G.semiEdgeCount α := by
    rw [semiEdgeCount_def, Set.ncard_eq_toFinset_card', ← Finset.card_biUnion]
    · congr 1; ext d
      simp only [bucket, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨c d, h1, h2, rfl⟩⟩
    · intro ℓ₁ _ ℓ₂ _ hne; rw [Function.onFun_apply, Finset.disjoint_left]; intro d h1 h2
      simp only [bucket, Finset.mem_filter] at h1 h2; exact hne (h1.2.2.2.symm.trans h2.2.2.2)
  have hrow_ord : ∀ u : U,
      (∑ ℓ : κ, (bucket (Sum.inr (Sum.inl u)) ℓ).card) = G.betweenDartCount α u.1 := by
    intro u; rw [G.betweenDartCount_eq_ncard_of_ne u.2.symm, Set.ncard_eq_toFinset_card',
      ← Finset.card_biUnion]
    · congr 1; ext d
      simp only [bucket, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨c d, h1, h2, rfl⟩⟩
    · intro ℓ₁ _ ℓ₂ _ hne; rw [Function.onFun_apply, Finset.disjoint_left]; intro d h1 h2
      simp only [bucket, Finset.mem_filter] at h1 h2; exact hne (h1.2.2.2.symm.trans h2.2.2.2)
  have hrow_loop : (∑ ℓ : κ, (bucket (Sum.inr (Sum.inr ())) ℓ).card) = G.loopCount α := by
    have h2 : 2 * (∑ ℓ : κ, (bucket (Sum.inr (Sum.inr ())) ℓ).card) =
        {d : D | G.inc d = α ∧ G.IsLoopDart d}.ncard := by
      rw [Set.ncard_eq_toFinset_card', ← Finset.card_biUnion]
      · let S := Finset.univ.biUnion fun ℓ : κ ↦ bucket (Sum.inr (Sum.inr ())) ℓ
        change 2 * S.card = _
        have hdisj : Disjoint S (S.image G.mate) := Finset.disjoint_left.mpr fun d hd1 hd2 ↦ by
          obtain ⟨d', hd', hmate⟩ := Finset.mem_image.mp hd2
          simp only [S, bucket, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter] at hd1 hd'
          subst d; rw [G.mate_mate] at hd1; omega
        have hunion : S ∪ S.image G.mate = {d : D | G.inc d = α ∧ G.IsLoopDart d}.toFinset := by
          ext d
          simp only [S, bucket, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
          refine ⟨fun h ↦ ?_, fun ⟨hα, hl⟩ ↦ ?_⟩
          · rcases h with ⟨_, h1, h2, _, _⟩ | ⟨d', ⟨_, h1, h2, _, _⟩, rfl⟩
            · exact ⟨h1, h2⟩
            · exact ⟨h2.2.trans h1, h2.mate⟩
          · have hne : (eD (G.mate d)).val ≠ (eD d).val :=
              fun hv ↦ hl.1 (eD.injective (Fin.ext hv))
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine Or.inr ⟨G.mate d, ⟨c (G.mate d), hl.2.trans hα, hl.mate, ?_, rfl⟩,
              G.mate_mate d⟩
              rw [G.mate_mate]; exact hlt
            · exact Or.inl ⟨c d, hα, hl, hgt, rfl⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective S G.mate_injective, two_mul]
      · intro ℓ₁ _ ℓ₂ _ hne; rw [Function.onFun_apply, Finset.disjoint_left]; intro d h1 h2
        simp only [bucket, Finset.mem_filter] at h1 h2; exact hne (h1.2.2.2.2.symm.trans h2.2.2.2.2)
    rw [loopCount_def, ← h2, Nat.mul_div_right _ (by omega)]
  have hcol_deg : ∀ ℓ : κ,
      (bucket (Sum.inl ()) ℓ).card + (∑ u : U, (bucket (Sum.inr (Sum.inl u)) ℓ).card) +
        2 * (bucket (Sum.inr (Sum.inr ())) ℓ).card = (G.colorSubgraph c hc ℓ).degree α := by
    intro ℓ; rw [degree_colorSubgraph, Set.ncard_eq_toFinset_card']
    let Bsemi := bucket (Sum.inl ()) ℓ
    let Bord := Finset.univ.biUnion fun u : U ↦ bucket (Sum.inr (Sum.inl u)) ℓ
    let Bloop₁ := bucket (Sum.inr (Sum.inr ())) ℓ
    have hBord_card : (∑ u : U, (bucket (Sum.inr (Sum.inl u)) ℓ).card) = Bord.card := by
      rw [Finset.card_biUnion]
      intro u₁ _ u₂ _ hne; rw [Function.onFun_apply, Finset.disjoint_left]; intro d h1 h2
      simp only [bucket, Finset.mem_filter] at h1 h2
      exact hne (Subtype.ext (h1.2.2.1.symm.trans h2.2.2.1))
    have hd1 : Disjoint Bsemi Bord := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Bsemi, Bord, bucket, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at h1 h2
      obtain ⟨u, h2'⟩ := h2; have hm : G.mate d = d := h1.2.1; rw [hm] at h2'
      exact u.2 (h2'.2.1.symm.trans h2'.1)
    have hd2 : Disjoint (Bsemi ∪ Bord) Bloop₁ := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Bsemi, Bord, Bloop₁, bucket, Finset.mem_union, Finset.mem_filter,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | ⟨u, h1⟩
      · exact h1.2.1.not_isLoopDart h2.2.1
      · exact u.2 (h1.2.1.symm.trans (h2.2.1.2.trans h2.1))
    have hd3 : Disjoint (Bsemi ∪ Bord ∪ Bloop₁) (Bloop₁.image G.mate) := by
      rw [Finset.disjoint_left]; intro d h1 hd2
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd2
      simp only [Bsemi, Bord, Bloop₁, bucket, Finset.mem_union, Finset.mem_filter,
        Finset.mem_biUnion] at h1 hd'
      rcases h1 with (h1 | ⟨u, _, h1⟩) | h1
      · exact h1.2.2.1.not_isLoopDart hd'.2.2.1.mate
      · rw [G.mate_mate] at h1; exact u.2 (h1.2.2.1.symm.trans hd'.2.1)
      · rw [G.mate_mate] at h1; exact Nat.lt_asymm h1.2.2.2.1 hd'.2.2.2.1
    have hunion : Bsemi ∪ Bord ∪ Bloop₁ ∪ Bloop₁.image G.mate =
        (G.dartSet α ∩ {d : D | c d = ℓ}).toFinset := by
      ext d
      simp only [Bsemi, Bord, Bloop₁, bucket, Finset.mem_union, Finset.mem_filter,
        Finset.mem_biUnion, Finset.mem_image, Set.mem_toFinset,
        Set.mem_inter_iff, mem_dartSet, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun ⟨hα, hcℓ⟩ ↦ ?_⟩
      · rcases h with ((h | ⟨_, _, h⟩) | h) | ⟨d', h, rfl⟩
        · exact ⟨h.2.1, h.2.2.2⟩
        · exact ⟨h.2.1, h.2.2.2⟩
        · exact ⟨h.2.1, h.2.2.2.2⟩
        · exact ⟨h.2.2.1.2.trans h.2.1, (hc d').trans h.2.2.2.2⟩
      · rcases G.isSemiEdge_or_isLoopDart_or_isOrdinaryDart d with hs | hl | ho
        · exact Or.inl (Or.inl (Or.inl ⟨Finset.mem_univ _, hα, hs, hcℓ⟩))
        · have hne : (eD (G.mate d)).val ≠ (eD d).val :=
            fun hv ↦ hl.1 (eD.injective (Fin.ext hv))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine Or.inr ⟨G.mate d,
              ⟨Finset.mem_univ _, hl.2.trans hα, hl.mate, ?_, (hc d).trans hcℓ⟩, G.mate_mate d⟩
            rw [G.mate_mate]; exact hlt
          · exact Or.inl (Or.inr ⟨Finset.mem_univ _, hα, hl, hgt, hcℓ⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨⟨G.inc (G.mate d), fun h ↦ ho (h.trans hα.symm)⟩,
            Finset.mem_univ _, Finset.mem_univ _, hα, rfl, hcℓ⟩))
    rw [hBord_card, two_mul, ← add_assoc]
    nth_rw 2 [← Finset.card_image_of_injective Bloop₁ G.mate_injective]
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      ← Finset.card_union_of_disjoint hd3, hunion]
  have hpart_A₀ : ∀ (P : D → Prop),
      {d : D | F.inc d = Sum.inr 0 ∧ P d}.ncard +
        {d : D | F.inc d = Sum.inr 1 ∧ P d}.ncard =
        {d : D | G.inc d = α ∧ P d}.ncard := by
    intro P
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    have hdisj : Disjoint {d : D | F.inc d = Sum.inr 0 ∧ P d}.toFinset
        {d : D | F.inc d = Sum.inr 1 ∧ P d}.toFinset := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at h1 h2; rw [h1.1] at h2; cases h2.1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext d
    simp only [Finset.mem_union, Set.mem_toFinset, Set.mem_ofPred_eq, hF_inr0, hF_inr1]
    refine ⟨fun h ↦ h.elim (fun h ↦ ⟨hA₀_inc d h.1, h.2⟩) (fun h ↦ ⟨h.1.1, h.2⟩),
      fun ⟨hα, hP⟩ ↦ by
        by_cases hdA : d ∈ A₀ <;> [exact Or.inl ⟨hdA, hP⟩; exact Or.inr ⟨⟨hα, hdA⟩, hP⟩]⟩
  have hsemi0_eq : F.semiEdgeCount (Sum.inr 0) = ∑ ℓ : κ, x (Sum.inl ()) ℓ := by
    rw [semiEdgeCount_def, Set.ncard_eq_toFinset_card',
      ← Finset.sum_congr rfl fun ℓ _ ↦ hsub_card (Sum.inl ()) ℓ,
      ← Finset.card_biUnion (fun ℓ₁ _ ℓ₂ _ h ↦ hsub_disj _ ℓ₁ ℓ₂ h)]
    congr 1; ext d
    simp only [A₀, Set.mem_toFinset, Set.mem_ofPred_eq, hF_inr0, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hdA, hs⟩ ↦ ?_, fun ⟨ℓ, hd⟩ ↦
      ⟨Or.inl ⟨ℓ, hd⟩, (Finset.mem_filter.mp (hsub_subset _ _ hd)).2.2.1⟩⟩
    rcases hdA with ⟨ℓ, h⟩ | ⟨u, ℓ, h⟩ | ⟨ℓ, h⟩
    · exact ⟨ℓ, h⟩
    · have hf := Finset.mem_filter.mp (hsub_subset _ _ h); have hm : G.mate d = d := hs
      exact absurd (hm ▸ hf.2.2.1) (hf.2.1 ▸ u.2.symm)
    · exact absurd (hs : G.mate d = d) (Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.1.1
  have hsemi1_eq :
      F.semiEdgeCount (Sum.inr 1) = G.semiEdgeCount α - F.semiEdgeCount (Sum.inr 0) := by
    have hsum := hpart_A₀ (fun d ↦ G.IsSemiEdge d)
    simp only [semiEdgeCount_def, isSemiEdge_iff, hdet.mate_eq] at hsum ⊢; omega
  have hord0_eq : ∀ u : U,
      F.betweenDartCount (Sum.inr 0) (Sum.inl u) = ∑ ℓ : κ, x (Sum.inr (Sum.inl u)) ℓ := by
    intro u; rw [F.betweenDartCount_eq_ncard_of_ne (by simp), Set.ncard_eq_toFinset_card',
      ← Finset.sum_congr rfl fun ℓ _ ↦ hsub_card (Sum.inr (Sum.inl u)) ℓ,
      ← Finset.card_biUnion (fun ℓ₁ _ ℓ₂ _ h ↦ hsub_disj _ ℓ₁ ℓ₂ h)]
    congr 1; ext d
    simp only [A₀, Set.mem_toFinset, Set.mem_ofPred_eq, hF_inr0, hdet.inc_inl_iff, hdet.mate_eq,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hdA, hu⟩ ↦ ?_, fun ⟨ℓ, hd⟩ ↦
      ⟨Or.inr (Or.inl ⟨u, ℓ, hd⟩), (Finset.mem_filter.mp (hsub_subset _ _ hd)).2.2.1⟩⟩
    rcases hdA with ⟨ℓ, h⟩ | ⟨u', ℓ, h⟩ | ⟨ℓ, h⟩
    · have hf := Finset.mem_filter.mp (hsub_subset _ _ h)
      exact absurd (fun hne ↦ u.2 (hu.symm.trans (hne.trans hf.2.1))) hf.2.2.1.not_isOrdinaryDart
    · have hu' : u' = u :=
        Subtype.ext ((Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.1.symm.trans hu)
      subst hu'; exact ⟨ℓ, h⟩
    · have hf := Finset.mem_filter.mp (hsub_subset _ _ h)
      exact absurd (hu.symm.trans (hf.2.2.1.2.trans hf.2.1)) u.2
  have hord1_eq : ∀ u : U, F.betweenDartCount (Sum.inr 1) (Sum.inl u) =
      G.betweenDartCount α u.1 - F.betweenDartCount (Sum.inr 0) (Sum.inl u) := by
    intro u; have hsum := hpart_A₀ (fun d ↦ G.inc (G.mate d) = u.1)
    rw [F.betweenDartCount_eq_ncard_of_ne (by simp), F.betweenDartCount_eq_ncard_of_ne (by simp),
      G.betweenDartCount_eq_ncard_of_ne u.2.symm]
    simp only [hdet.inc_inl_iff, hdet.mate_eq] at hsum ⊢; omega
  have hbet01_eq : F.betweenDartCount (Sum.inr 0) (Sum.inr 1) =
      ∑ ℓ : κ, x (Sum.inr (Sum.inr ())) ℓ := by
    rw [F.betweenDartCount_eq_ncard_of_ne (by simp), Set.ncard_eq_toFinset_card',
      ← Finset.sum_congr rfl fun ℓ _ ↦ hsub_card (Sum.inr (Sum.inr ())) ℓ,
      ← Finset.card_biUnion (fun ℓ₁ _ ℓ₂ _ h ↦ hsub_disj _ ℓ₁ ℓ₂ h)]
    congr 1; ext d
    simp only [A₀, Set.mem_toFinset, Set.mem_ofPred_eq, hF_inr0, hF_inr1, hdet.mate_eq,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hdA, hαm, hnmA⟩ ↦ ?_, fun ⟨ℓ, hd⟩ ↦ ?_⟩
    · rcases hdA with ⟨ℓ, h⟩ | ⟨u, ℓ, h⟩ | ⟨ℓ, h⟩
      · have hf := Finset.mem_filter.mp (hsub_subset _ _ h)
        exact absurd (hf.2.2.1.symm ▸ (Or.inl ⟨ℓ, h⟩)) hnmA
      · exact absurd (hαm.symm.trans (Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.1) u.2.symm
      · exact ⟨ℓ, h⟩
    · have hf := Finset.mem_filter.mp (hsub_subset _ _ hd)
      refine ⟨Or.inr (Or.inr ⟨ℓ, hd⟩), hf.2.2.1.2.trans hf.2.1, fun hmA ↦ ?_⟩
      have hmA' : G.mate d ∈ A₀ := by
        simp only [A₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact hmA
      have h1 := (hloop_char (G.mate d) (hf.2.2.1.2.trans hf.2.1) hf.2.2.1.mate).mp hmA'
      rw [G.mate_mate] at h1; have _h2 := hf.2.2.2.1; omega
  have hloop1_eq : F.loopCount (Sum.inr 1) =
      G.loopCount α - F.betweenDartCount (Sum.inr 0) (Sum.inr 1) := by
    have hsum : 2 * F.betweenDartCount (Sum.inr 0) (Sum.inr 1) + 2 * F.loopCount (Sum.inr 1) =
        2 * G.loopCount α := by
      rw [F.two_mul_loopCount (Sum.inr 1), G.two_mul_loopCount α,
        F.betweenDartCount_eq_ncard_of_ne (by simp),
        Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      let S01 := {d : D | F.inc d = Sum.inr 0 ∧ F.inc (F.mate d) = Sum.inr 1}.toFinset
      let S11 := {d : D | F.inc d = Sum.inr 1 ∧ F.IsLoopDart d}.toFinset
      have hd1 : Disjoint S01 (S01.image G.mate) := Finset.disjoint_left.mpr fun d hd1 hd2 ↦ by
        obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd2
        simp only [S01, Set.mem_toFinset,
          Set.mem_ofPred_eq] at hd1 hd'; rw [hd1.1] at hd'; cases hd'.2
      have hd2 : Disjoint (S01 ∪ S01.image G.mate) S11 := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
        simp only [S01, S11, Finset.mem_union, Finset.mem_image,
          Set.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
        rcases h1 with h1 | ⟨d', h1, rfl⟩
        · rw [h1.1] at h2; cases h2.1
        · have hinc := h2.2.2; rw [hdet.mate_eq, G.mate_mate, h1.1, h1.2] at hinc; cases hinc
      have hunion : S01 ∪ S01.image G.mate ∪ S11 =
          {d : D | G.inc d = α ∧ G.IsLoopDart d}.toFinset := by
        ext d
        simp only [S01, S11, Finset.mem_union, Finset.mem_image,
          Set.mem_toFinset, Set.mem_ofPred_eq, hF_inr0, hF_inr1, hdet.mate_eq]
        have hα_of_inr : ∀ {d i}, F.inc d = Sum.inr i → G.inc d = α := fun {d i} hi ↦ by
          have hp := hdet.proj_inc d; rw [hi, Sum.elim_inr] at hp; exact hp.symm
        refine ⟨fun h ↦ ?_, fun ⟨hα, hl⟩ ↦ ?_⟩
        · rcases h with (⟨hdA, hαm, hnmA⟩ | ⟨d', ⟨hdA', hαm', hnmA'⟩, rfl⟩) | ⟨⟨hα, _⟩, hl⟩
          · exact ⟨hA₀_inc d hdA, fun hm ↦ hnmA (by rwa [hm]),
              (hα_of_inr ((hF_inr1 _).mpr ⟨hαm, hnmA⟩)).trans
                (hα_of_inr ((hF_inr0 d).mpr hdA)).symm⟩
          · refine ⟨hαm', fun hm ↦ hnmA' (by rw [G.mate_mate] at hm; rwa [← hm]), ?_⟩
            rw [G.mate_mate]
            exact (hα_of_inr ((hF_inr0 d').mpr hdA')).trans
              (hα_of_inr ((hF_inr1 _).mpr ⟨hαm', hnmA'⟩)).symm
          · have hp1 := hdet.proj_inc d; have hp2 := hdet.proj_inc (F.mate d)
            rw [hl.2, hdet.mate_eq] at hp2; exact ⟨hα, hl.1, hp2.symm.trans hp1⟩
        · by_cases hdA : d ∈ A₀
          · refine Or.inl (Or.inl ⟨hdA, hl.2.trans hα, fun hmA ↦ ?_⟩)
            have h1 := (hloop_char d hα hl).mp hdA
            have h2 := (hloop_char (G.mate d) (hl.2.trans hα) hl.mate).mp hmA
            rw [G.mate_mate] at h2; omega
          · by_cases hmA : G.mate d ∈ A₀
            · refine Or.inl (Or.inr ⟨G.mate d, ⟨hmA, ?_, ?_⟩, G.mate_mate d⟩) <;> rwa [G.mate_mate]
            · refine Or.inr ⟨⟨hα, hdA⟩, ⟨hl.1, ?_⟩⟩
              rw [hdet.mate_eq, (hF_inr1 d).mpr ⟨hα, hdA⟩,
                (hF_inr1 (G.mate d)).mpr ⟨hl.2.trans hα, hmA⟩]
      rw [two_mul]; nth_rw 2 [← Finset.card_image_of_injective S01 G.mate_injective]
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]
    omega
  have hcol0_eq : ∀ ℓ : κ,
      (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 0) =
        ∑ t : Cat, x t ℓ := by
    intro ℓ; rw [degree_colorSubgraph, Set.ncard_eq_toFinset_card']
    let Ssemi := sub (Sum.inl ()) ℓ
    let Sord := Finset.univ.biUnion fun u : U ↦ sub (Sum.inr (Sum.inl u)) ℓ
    let Sloop := sub (Sum.inr (Sum.inr ())) ℓ
    have hSord_card : Sord.card = ∑ u : U, x (Sum.inr (Sum.inl u)) ℓ := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun u _ ↦ hsub_card _ _
      · intro u₁ _ u₂ _ hne; rw [Function.onFun_apply, Finset.disjoint_left]; intro d h1 h2
        exact hne (Subtype.ext ((Finset.mem_filter.mp (hsub_subset _ _ h1)).2.2.1.symm.trans
          (Finset.mem_filter.mp (hsub_subset _ _ h2)).2.2.1))
    have hd1 : Disjoint Ssemi Sord := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Ssemi, Sord, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨u, h2⟩ := h2
      have f1 := Finset.mem_filter.mp (hsub_subset _ _ h1)
      have f2 := Finset.mem_filter.mp (hsub_subset _ _ h2)
      have hm : G.mate d = d := f1.2.2.1; have h2m : G.inc (G.mate d) = u.1 := f2.2.2.1
      rw [hm] at h2m; exact u.2 (h2m.symm.trans f2.2.1)
    have hd2 : Disjoint (Ssemi ∪ Sord) Sloop := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Ssemi, Sord, Sloop, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at h1 h2
      have f2 := Finset.mem_filter.mp (hsub_subset _ _ h2)
      rcases h1 with h1 | ⟨u, h1⟩
      · exact (Finset.mem_filter.mp (hsub_subset _ _ h1)).2.2.1.not_isLoopDart f2.2.2.1
      · exact u.2 ((Finset.mem_filter.mp (hsub_subset _ _ h1)).2.2.1.symm.trans
          (f2.2.2.1.2.trans (Finset.mem_filter.mp (hsub_subset _ _ h1)).2.1))
    have hsub_c : ∀ t ℓ' d, d ∈ sub t ℓ' → c d = ℓ' := fun t ℓ' d h ↦ by
      rcases t with ⟨⟩ | u | ⟨⟩ <;> [exact (Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.2;
        exact (Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.2;
        exact (Finset.mem_filter.mp (hsub_subset _ _ h)).2.2.2.2]
    have hunion : Ssemi ∪ Sord ∪ Sloop =
        (F.dartSet (Sum.inr 0) ∩ {d : D | c d = ℓ}).toFinset := by
      ext d
      simp only [A₀, Ssemi, Sord, Sloop, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Set.mem_toFinset, Set.mem_inter_iff, mem_dartSet, Set.mem_ofPred_eq, hF_inr0]
      refine ⟨fun h ↦ ?_, fun ⟨hdA, hcℓ⟩ ↦ ?_⟩
      · rcases h with (h | ⟨u, h⟩) | h
        · exact ⟨Or.inl ⟨ℓ, h⟩, hsub_c _ _ _ h⟩
        · exact ⟨Or.inr (Or.inl ⟨u, ℓ, h⟩), hsub_c _ _ _ h⟩
        · exact ⟨Or.inr (Or.inr ⟨ℓ, h⟩), hsub_c _ _ _ h⟩
      · rcases hdA with ⟨ℓ', h⟩ | ⟨u, ℓ', h⟩ | ⟨ℓ', h⟩
        · obtain rfl := (hsub_c _ _ _ h).symm.trans hcℓ; exact Or.inl (Or.inl h)
        · obtain rfl := (hsub_c _ _ _ h).symm.trans hcℓ; exact Or.inl (Or.inr ⟨u, h⟩)
        · obtain rfl := (hsub_c _ _ _ h).symm.trans hcℓ; exact Or.inr h
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hsub_card (Sum.inl ()) ℓ, hSord_card, hsub_card (Sum.inr (Sum.inr ())) ℓ,
      sum_cat (U := U) (fun t ↦ x t ℓ)]
  have hcol1_eq : ∀ ℓ : κ,
      (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 1) =
        (G.colorSubgraph c hc ℓ).degree α -
          (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 0) := fun ℓ ↦ by
    have hsum := hpart_A₀ (fun d ↦ c d = ℓ)
    simp only [degree_colorSubgraph, Set.inter_def, mem_dartSet, Set.mem_ofPred_eq] at hsum ⊢; omega
  have hbound (n m : ℕ) (q : ℚ) (hlo : ⌊q⌋ ≤ (m : ℤ)) (hhi : (m : ℤ) ≤ ⌈q⌉)
      (hq : q = (n : ℚ) / (p : ℚ)) : n / p ≤ m ∧ m ≤ (n + p - 1) / p := by
    rw [hq] at hlo hhi
    exact ⟨Int.ofNat_le.mp ((nat_div_le_floor_div _ p (by omega)).trans hlo),
      Int.ofNat_le.mp (hhi.trans (ceil_div_le_nat_div _ p (by omega)))⟩
  refine ⟨F, hdet, hloop_inr0, fun ℓ ↦ ?_, ?_, fun u ↦ ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := hxcol ℓ; rw [← hcol0_eq ℓ] at hlo hhi
    have hb := hbound ((G.colorSubgraph c hc ℓ).degree α) _ _ hlo hhi (by
      rw [sum_cat (U := U) (fun t ↦ w t * ((bucket t ℓ).card : ℚ)), ← hcol_deg ℓ]
      dsimp [w]; rw [← Finset.mul_sum]; push_cast; ring)
    exact ⟨hb.1, hb.2, hcol1_eq ℓ⟩
  · obtain ⟨hlo, hhi⟩ := hxrow (Sum.inl ()); rw [← hsemi0_eq] at hlo hhi
    have hb := hbound (G.semiEdgeCount α) _ _ hlo hhi
      (by rw [← Finset.mul_sum, ← Nat.cast_sum, hrow_semi]; dsimp [w]; ring)
    exact ⟨hb.1, hb.2, hsemi1_eq⟩
  · obtain ⟨hlo, hhi⟩ := hxrow (Sum.inr (Sum.inl u)); rw [← hord0_eq u] at hlo hhi
    have hb := hbound (G.betweenDartCount α u.1) _ _ hlo hhi
      (by rw [← Finset.mul_sum, ← Nat.cast_sum, hrow_ord u]; dsimp [w]; ring)
    exact ⟨hb.1, hb.2, hord1_eq u⟩
  · obtain ⟨hlo, hhi⟩ := hxrow (Sum.inr (Sum.inr ())); rw [← hbet01_eq] at hlo hhi
    have hb := hbound (2 * G.loopCount α) _ _ hlo hhi
      (by rw [← Finset.mul_sum, ← Nat.cast_sum, hrow_loop]; dsimp [w]; push_cast; ring)
    exact ⟨hb.1, hb.2, hloop1_eq⟩

private def detachStepEquiv {U : Type u} (k : ℕ) :
    ({w : U ⊕ Fin 2 // w ≠ Sum.inr 1} ⊕ Fin (k + 1)) ≃ (U ⊕ Fin (k + 2)) where
  toFun
    | Sum.inl ⟨Sum.inl u, _⟩ => Sum.inl u
    | Sum.inl ⟨Sum.inr ⟨0, _⟩, _⟩ => Sum.inr 0
    | Sum.inl ⟨Sum.inr ⟨1, _⟩, h⟩ => absurd rfl h
    | Sum.inr r => Sum.inr r.succ
  invFun
    | Sum.inl u => Sum.inl ⟨Sum.inl u, by simp⟩
    | Sum.inr ⟨0, _⟩ => Sum.inl ⟨Sum.inr 0, by simp⟩
    | Sum.inr ⟨r + 1, hr⟩ => Sum.inr ⟨r, Nat.lt_of_succ_lt_succ hr⟩
  left_inv
    | Sum.inl ⟨Sum.inl _, _⟩ | Sum.inl ⟨Sum.inr ⟨0, _⟩, _⟩ | Sum.inr _ => rfl
    | Sum.inl ⟨Sum.inr ⟨1, _⟩, h⟩ => absurd rfl h
  right_inv | Sum.inl _ | Sum.inr ⟨0, _⟩ | Sum.inr ⟨_ + 1, _⟩ => rfl

/-- **Bahmanian's Vertex Detachment Theorem** (Bahmanian 2012, Theorem 4.1):
given a finite generalized graph `G` with an edge coloring `c : D → κ`, a vertex `α`, and an
integer `p ≥ 1` such that either `G.loopCount α = 0` or `2 ≤ p`, there exists a `p`-vertex
detachment `F` of `G` at `α` having no $2$-loops at the split vertices `Sum.inr i` and
distributing monochromatic degrees, $1$-loops, cross-edges to every `u ≠ α`, and $2$-loops at `α`
equitably across the `p` split vertices and $\binom{p}{2}$ split pairs. -/
theorem exists_vertexDetachment {V : Type u} {D : Type v} {κ : Type w}
    [Finite V] [Finite D] [Finite κ]
    (G : SemiEdgeGraph V D) (c : D → κ) (hc : G.IsEdgeColoring c)
    (α : V) (p : ℕ) (hp : 1 ≤ p) (hp2 : G.loopCount α = 0 ∨ 2 ≤ p) :
    ∃ F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin p) D,
      ∃ hdet : G.IsVertexDetachment α p F,
        (∀ i : Fin p, F.loopCount (Sum.inr i) = 0) ∧
        (∀ (i : Fin p) (ℓ : κ),
          (G.colorSubgraph c hc ℓ).degree α / p ≤
            (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr i) ∧
          (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr i) ≤
            ((G.colorSubgraph c hc ℓ).degree α + p - 1) / p) ∧
        (∀ i : Fin p,
          G.semiEdgeCount α / p ≤ F.semiEdgeCount (Sum.inr i) ∧
          F.semiEdgeCount (Sum.inr i) ≤ (G.semiEdgeCount α + p - 1) / p) ∧
        (∀ (i : Fin p) (u : {v : V // v ≠ α}),
          G.betweenDartCount α u.1 / p ≤ F.betweenDartCount (Sum.inr i) (Sum.inl u) ∧
          F.betweenDartCount (Sum.inr i) (Sum.inl u) ≤
            (G.betweenDartCount α u.1 + p - 1) / p) ∧
        (∀ (i j : Fin p), i ≠ j →
          (2 ≤ p →
            G.loopCount α / p.choose 2 ≤ F.betweenDartCount (Sum.inr i) (Sum.inr j) ∧
            F.betweenDartCount (Sum.inr i) (Sum.inr j) ≤
              (G.loopCount α + p.choose 2 - 1) / p.choose 2) ∧
          (p ≤ 1 → F.betweenDartCount (Sum.inr i) (Sum.inr j) = 0)) := by
  classical
  induction p generalizing V with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hloop0 : G.loopCount α = 0 := hp2.resolve_right (by omega)
      let F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin 1) D :=
        { inc := fun d ↦ if h : G.inc d ≠ α then Sum.inl ⟨G.inc d, h⟩ else Sum.inr 0
          mate := G.mate
          mate_involutive := G.mate_involutive }
      have hdet : G.IsVertexDetachment α 1 F := by
        refine ⟨rfl, fun d hd ↦ ⟨hd, ?_⟩, fun d hd ↦ ⟨0, ?_⟩⟩ <;>
          (dsimp [F]; split_ifs <;> simp_all)
      have hF_inr0 : ∀ d : D, F.inc d = Sum.inr 0 ↔ G.inc d = α := by
        intro d; dsimp [F]; split_ifs with h <;> simp [h]
      have hi0 : ∀ x : Fin (0 + 1), x = 0 := fun x ↦ Fin.ext (by omega)
      refine ⟨F, hdet, fun i ↦ ?_, fun i ℓ ↦ ?_, fun i ↦ ?_, fun i u ↦ ?_,
        fun i j hne ↦ absurd (Fin.ext (by omega)) hne⟩
      · rw [hi0 i]; refine hdet.loopCount_inr_eq_zero (fun d hl hα _ ↦ ?_) 0
        have h2 := G.two_mul_loopCount α; rw [hloop0, mul_zero, eq_comm, Set.ncard_eq_zero] at h2
        have hmem : d ∈ ({d' : D | G.inc d' = α ∧ G.IsLoopDart d'} : Set D) := ⟨hα, hl⟩
        rw [h2] at hmem; exact hmem
      · rw [hi0 i]
        have hdeg : (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr 0) =
            (G.colorSubgraph c hc ℓ).degree α := by
          rw [degree_colorSubgraph, degree_colorSubgraph]; congr 1; ext d; simp [hF_inr0]
        simp [hdeg]
      · rw [hi0 i]
        have hsemi : F.semiEdgeCount (Sum.inr 0) = G.semiEdgeCount α := by
          rw [semiEdgeCount_def, semiEdgeCount_def]; congr 1; ext d; simp [hF_inr0, hdet.mate_eq]
        simp [hsemi]
      · rw [hi0 i]
        have hbet : F.betweenDartCount (Sum.inr 0) (Sum.inl u) = G.betweenDartCount α u.1 := by
          rw [F.betweenDartCount_eq_ncard_of_ne (by simp),
            G.betweenDartCount_eq_ncard_of_ne u.2.symm]
          congr 1; ext d; simp [hF_inr0, hdet.inc_inl_iff, hdet.mate_eq]
        simp [hbet]
    | succ k =>
      cases nonempty_fintype V
      obtain ⟨F₁, hdet₁, hloop₁0, hcol₁, hsemi₁, hord₁, hbet₁01, hbet₁01_hi, hloop₁1⟩ :=
        exists_binaryVertexDetachment G c hc α (k + 2) (by omega)
      have hc₁ : F₁.IsEdgeColoring c := hc.of_isVertexDetachment hdet₁
      have hp2' : F₁.loopCount (Sum.inr 1) = 0 ∨ 2 ≤ k + 1 := by
        by_cases hk0 : k = 0
        · subst hk0; left; rw [hloop₁1]
          exact (nat_choose_two_sub_bounds (by omega) hbet₁01 hbet₁01_hi).2.2.2 rfl
        · right; omega
      obtain ⟨F₂, hdet₂, hloop₂, hcol₂, hsemi₂, hord₂, hbet₂⟩ :=
        ih F₁ hc₁ (Sum.inr 1) (by omega) hp2'
      let eV := detachStepEquiv (U := {v : V // v ≠ α}) k
      let F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin (k + 2)) D :=
        { inc := fun d ↦ eV (F₂.inc d), mate := F₂.mate, mate_involutive := F₂.mate_involutive }
      have hcF : F.IsEdgeColoring c := fun d ↦ (hc₁.of_isVertexDetachment hdet₂) d
      have hdet : G.IsVertexDetachment α (k + 2) F := by
        refine ⟨hdet₂.mate_eq.trans hdet₁.mate_eq, fun d hd ↦ ⟨hd, ?_⟩, fun d hd ↦ ?_⟩
        · have hd₁ : F₁.inc d = Sum.inl ⟨G.inc d, hd⟩ := hdet₁.inc_eq_inl hd
          have hd₂ := hdet₂.inc_eq_inl (d := d) (by simp [hd₁])
          change eV (F₂.inc d) = _; rw [hd₂]; simp only [hd₁]; dsimp [eV, detachStepEquiv]
        · obtain ⟨⟨_ | ⟨_ | _⟩, _⟩, hi₁⟩ := hdet₁.2.2 d hd
          · have hd₂ := hdet₂.inc_eq_inl (d := d) (by simp [hi₁])
            refine ⟨0, ?_⟩; change eV (F₂.inc d) = Sum.inr 0
            rw [hd₂]; simp only [hi₁]; dsimp [eV, detachStepEquiv]
          · obtain ⟨r, hr⟩ := hdet₂.2.2 d hi₁
            refine ⟨r.succ, ?_⟩; change eV (F₂.inc d) = Sum.inr r.succ; rw [hr]; rfl
          · omega
      have hdeg_eV : ∀ w ℓ, (F.colorSubgraph c hcF ℓ).degree (eV w) =
          (F₂.colorSubgraph c (hc₁.of_isVertexDetachment hdet₂) ℓ).degree w := fun w ℓ ↦ by
        rw [degree_colorSubgraph, degree_colorSubgraph]; congr 1; ext d
        simp [F, eV.injective.eq_iff]
      have hsemi_eV : ∀ w, F.semiEdgeCount (eV w) = F₂.semiEdgeCount w := fun w ↦ by
        rw [semiEdgeCount_def, semiEdgeCount_def]; congr 1; ext d; simp [F, eV.injective.eq_iff]
      have hloop_eV : ∀ w, F.loopCount (eV w) = F₂.loopCount w := fun w ↦ by
        rw [loopCount_def, loopCount_def]; congr 2; ext d
        simp [F, isLoopDart_iff, eV.injective.eq_iff]
      have hbet_eV : ∀ w₁ w₂, F.betweenDartCount (eV w₁) (eV w₂) = F₂.betweenDartCount w₁ w₂ :=
        fun w₁ w₂ ↦ by
          rw [betweenDartCount_def, betweenDartCount_def]; congr 1; ext d
          simp [F, isOrdinaryDart_iff, eV.injective.eq_iff]
      let w₀ : {w : ({v : V // v ≠ α} ⊕ Fin 2) // w ≠ Sum.inr 1} := ⟨Sum.inr 0, by simp⟩
      have heV_w₀ : eV (Sum.inl w₀) = Sum.inr 0 := rfl
      have heV_inr : ∀ r : Fin (k + 1), eV (Sum.inr r) = Sum.inr r.succ := fun _ ↦ rfl
      have heV_inl (u : {v : V // v ≠ α}) : eV (Sum.inl ⟨Sum.inl u, by simp⟩) = Sum.inl u := rfl
      refine ⟨F, hdet, fun i ↦ ?_, fun i ℓ ↦ ?_, fun i ↦ ?_, fun i u ↦ ?_, fun i j hne ↦ ?_⟩
      · refine Fin.cases ?_ (fun r ↦ ?_) i
        · rw [← heV_w₀, hloop_eV, hdet₂.loopCount_inl w₀]; exact hloop₁0
        · rw [← heV_inr r, hloop_eV]; exact hloop₂ r
      · refine Fin.cases ?_ (fun r ↦ ?_) i
        · rw [← heV_w₀, hdeg_eV, hdet₂.degree_colorSubgraph_inl c hc₁ ℓ w₀]
          exact ⟨(hcol₁ ℓ).1, (hcol₁ ℓ).2.1⟩
        · rw [← heV_inr r, hdeg_eV]
          obtain ⟨hlo₂, hhi₂⟩ := hcol₂ r ℓ; rw [(hcol₁ ℓ).2.2] at hlo₂ hhi₂
          obtain ⟨hsub_lo, hsub_hi⟩ :=
            nat_div_sub_bounds (by omega : 2 ≤ k + 2) (hcol₁ ℓ).1 (hcol₁ ℓ).2.1
          exact ⟨hsub_lo.trans hlo₂, hhi₂.trans hsub_hi⟩
      · refine Fin.cases ?_ (fun r ↦ ?_) i
        · rw [← heV_w₀, hsemi_eV, hdet₂.semiEdgeCount_inl w₀]; exact ⟨hsemi₁.1, hsemi₁.2.1⟩
        · rw [← heV_inr r, hsemi_eV]; obtain ⟨hlo₂, hhi₂⟩ := hsemi₂ r; rw [hsemi₁.2.2] at hlo₂ hhi₂
          obtain ⟨hsub_lo, hsub_hi⟩ := nat_div_sub_bounds (by omega : 2 ≤ k + 2) hsemi₁.1 hsemi₁.2.1
          exact ⟨hsub_lo.trans hlo₂, hhi₂.trans hsub_hi⟩
      · refine Fin.cases ?_ (fun r ↦ ?_) i
        · rw [← heV_w₀, ← heV_inl u, hbet_eV, hdet₂.betweenDartCount_inl_inl]
          exact ⟨(hord₁ u).1, (hord₁ u).2.1⟩
        · rw [← heV_inr r, ← heV_inl u, hbet_eV]
          obtain ⟨hlo₂, hhi₂⟩ := hord₂ r ⟨Sum.inl u, by simp⟩; rw [(hord₁ u).2.2] at hlo₂ hhi₂
          obtain ⟨hsub_lo, hsub_hi⟩ :=
            nat_div_sub_bounds (by omega : 2 ≤ k + 2) (hord₁ u).1 (hord₁ u).2.1
          exact ⟨hsub_lo.trans hlo₂, hhi₂.trans hsub_hi⟩
      · refine ⟨fun _ ↦ ?_, fun hle1 ↦ by omega⟩
        obtain ⟨hm_lo, hm_hi, hm_step, _⟩ :=
          nat_choose_two_sub_bounds (by omega : 2 ≤ k + 2) hbet₁01 hbet₁01_hi
        have hw₀_bet : F₁.betweenDartCount (Sum.inr 1) w₀.1 =
            F₁.betweenDartCount (Sum.inr 0) (Sum.inr 1) := F₁.betweenDartCount_symm _ _
        revert hne
        refine Fin.cases ?_ (fun r₁ ↦ ?_) i <;> refine Fin.cases ?_ (fun r₂ ↦ ?_) j <;> intro hne
        · exact absurd rfl hne
        · rw [← heV_w₀, ← heV_inr r₂, hbet_eV, betweenDartCount_symm]
          obtain ⟨hlo₂, hhi₂⟩ := hord₂ r₂ w₀; rw [hw₀_bet] at hlo₂ hhi₂
          exact ⟨hm_lo.trans hlo₂, hhi₂.trans hm_hi⟩
        · rw [← heV_inr r₁, ← heV_w₀, hbet_eV]
          obtain ⟨hlo₂, hhi₂⟩ := hord₂ r₁ w₀; rw [hw₀_bet] at hlo₂ hhi₂
          exact ⟨hm_lo.trans hlo₂, hhi₂.trans hm_hi⟩
        · have hrne : r₁ ≠ r₂ := fun h ↦ hne (congrArg Fin.succ h)
          rcases eq_or_ne k 0 with rfl | hkpos
          · exact absurd (Fin.ext (by omega)) hrne
          · rw [← heV_inr r₁, ← heV_inr r₂, hbet_eV]
            obtain ⟨hlo₂, hhi₂⟩ := (hbet₂ r₁ r₂ hrne).1 (by omega)
            rw [hloop₁1] at hlo₂ hhi₂; obtain ⟨hs_lo, hs_hi⟩ := hm_step (by omega)
            exact ⟨hs_lo.trans hlo₂, hhi₂.trans hs_hi⟩

private lemma one_le_choose_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ n.choose 2 := by
  rw [Nat.choose_two_right]
  have : 2 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 1 ≤ n - 1); omega

/-- **Exact-Divisibility Specialization of Bahmanian's Vertex Detachment Theorem**:
when `p` divides `G.semiEdgeCount α` and every `G.betweenDartCount α u.1`, $\binom{p}{2}$ divides
`G.loopCount α`, and each monochromatic degree at `α` is at most `p`, there exists a
`p`-detachment `F` of `G` at `α` that is properly edge-colored at every split vertex
(`(F.colorSubgraph c _ ℓ).degree (Sum.inr i) ≤ 1`), has zero $2$-loops at every split vertex,
and divides all $1$-loops, cross-edges, and $2$-loops evenly. -/
theorem exists_vertexDetachment_exact {V : Type u} {D : Type v} {κ : Type w}
    [Finite V] [Finite D] [Finite κ]
    (G : SemiEdgeGraph V D) (c : D → κ) (hc : G.IsEdgeColoring c)
    (α : V) (p : ℕ) (hp : 1 ≤ p)
    (hdiv_semi : p ∣ G.semiEdgeCount α)
    (hdiv_bet : ∀ u : {v : V // v ≠ α}, p ∣ G.betweenDartCount α u.1)
    (hdiv_loop : p.choose 2 ∣ G.loopCount α)
    (hcol_le : ∀ ℓ : κ, (G.colorSubgraph c hc ℓ).degree α ≤ p) :
    ∃ F : SemiEdgeGraph ({v : V // v ≠ α} ⊕ Fin p) D,
      ∃ hdet : G.IsVertexDetachment α p F,
        (∀ i : Fin p, F.loopCount (Sum.inr i) = 0) ∧
        (∀ (i : Fin p) (ℓ : κ),
          (F.colorSubgraph c (hc.of_isVertexDetachment hdet) ℓ).degree (Sum.inr i) ≤ 1) ∧
        (∀ i : Fin p, F.semiEdgeCount (Sum.inr i) = G.semiEdgeCount α / p) ∧
        (∀ (i : Fin p) (u : {v : V // v ≠ α}),
          F.betweenDartCount (Sum.inr i) (Sum.inl u) = G.betweenDartCount α u.1 / p) ∧
        (∀ (i j : Fin p), i ≠ j →
          F.betweenDartCount (Sum.inr i) (Sum.inr j) = G.loopCount α / p.choose 2) := by
  have hp2 : G.loopCount α = 0 ∨ 2 ≤ p := by
    by_cases h2 : 2 ≤ p
    · exact Or.inr h2
    · left; have hp1 : p = 1 := (by omega); subst hp1; simpa using hdiv_loop
  obtain ⟨F, hdet, hloop0, hcol, hsemi, hord, hbet⟩ := exists_vertexDetachment G c hc α p hp hp2
  have hceil_div : ∀ {n d : ℕ}, 1 ≤ d → d ∣ n → (n + d - 1) / d = n / d := by
    rintro n d hd ⟨k, rfl⟩
    rw [ceil_div_choose_two_eq (d * k) d hd, Nat.mul_mod_right, ite_eq_left rfl]
  refine ⟨F, hdet, hloop0, fun i ℓ ↦ ?_, fun i ↦ ?_, fun i u ↦ ?_, fun i j hne ↦ ?_⟩
  · have hle : ((G.colorSubgraph c hc ℓ).degree α + p - 1) / p ≤ 1 :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (by have := hcol_le ℓ; omega))
    exact (hcol i ℓ).2.trans hle
  · obtain ⟨hlo, hhi⟩ := hsemi i; rw [hceil_div hp hdiv_semi] at hhi; exact Nat.le_antisymm hhi hlo
  · obtain ⟨hlo, hhi⟩ := hord i u
    rw [hceil_div hp (hdiv_bet u)] at hhi; exact Nat.le_antisymm hhi hlo
  · by_cases h2 : 2 ≤ p
    · obtain ⟨hlo, hhi⟩ := (hbet i j hne).1 h2
      rw [hceil_div (one_le_choose_two h2) hdiv_loop] at hhi; exact Nat.le_antisymm hhi hlo
    · exact absurd (Fin.ext (by omega)) hne

end MainTheorem

/-! ### 5. Concrete bouquet detachment witnesses -/

section BouquetWitnesses

/-- The single-vertex bouquet `bouquet b a` has `a` semi-edges at `()`. -/
@[simp] theorem semiEdgeCount_bouquet (b a : ℕ) : (bouquet b a).semiEdgeCount () = a := by
  classical
  rw [semiEdgeCount_def, Set.ncard_eq_toFinset_card']
  have heq : {d : Fin b × Bool ⊕ Fin a |
      (bouquet b a).inc d = () ∧ (bouquet b a).IsSemiEdge d}.toFinset =
      Finset.univ.image Sum.inr := by ext (⟨_, _ | _⟩ | i) <;> simp
  rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]

/-- The single-vertex bouquet `bouquet b a` has `b` $2$-loops at `()`. -/
@[simp] theorem loopCount_bouquet (b a : ℕ) : (bouquet b a).loopCount () = b := by
  classical
  rw [loopCount_def, Set.ncard_eq_toFinset_card']
  have heq : {d : Fin b × Bool ⊕ Fin a |
      (bouquet b a).inc d = () ∧ (bouquet b a).IsLoopDart d}.toFinset =
      Finset.univ.image Sum.inl := by ext (⟨_, _ | _⟩ | i) <;> simp [isLoopDart_iff]
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_div_left _ (by omega)]

/-- Splitting a single-vertex bouquet of $\binom{n}{2}$ distinct-colored $2$-loops into `n ≥ 2`
vertices produces a simple generalized graph on `{v : Unit // v ≠ ()} ⊕ Fin n` in which every
pair of distinct split vertices is joined by a unique ordinary edge. -/
theorem exists_simple_detachment_bouquet (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : SemiEdgeGraph ({v : Unit // v ≠ ()} ⊕ Fin n) (Fin (n.choose 2) × Bool ⊕ Fin 0),
      F.IsSimple ∧
      ∀ (i j : Fin n), i ≠ j → F.betweenDartCount (Sum.inr i) (Sum.inr j) = 1 := by
  classical
  let G := bouquet (n.choose 2) 0
  let c : Fin (n.choose 2) × Bool ⊕ Fin 0 → Fin (n.choose 2) := Sum.elim Prod.fst Fin.elim0
  have hc : G.IsEdgeColoring c := fun d ↦ by rcases d with ⟨_, _⟩ | i <;> [rfl; exact i.elim0]
  have hcol_le : ∀ ℓ : Fin (n.choose 2), (G.colorSubgraph c hc ℓ).degree () ≤ n := by
    intro ℓ; rw [degree_colorSubgraph, Set.ncard_eq_toFinset_card']
    have heq : (G.dartSet () ∩ {d | c d = ℓ}).toFinset =
        {Sum.inl (ℓ, false), Sum.inl (ℓ, true)} := by
      ext (⟨j, _ | _⟩ | i) <;> [simp [G, c, eq_comm]; simp [G, c, eq_comm]; exact i.elim0]
    rw [heq]; exact Finset.card_le_two.trans hn
  obtain ⟨F, _, hloop0, _, hsemi0, _, hbet⟩ :=
    exists_vertexDetachment_exact G c hc () n (by omega)
      (by simp [G]) (fun u ↦ absurd rfl u.2) (by simp [G]) hcol_le
  have hbet1 : ∀ (i j : Fin n), i ≠ j → F.betweenDartCount (Sum.inr i) (Sum.inr j) = 1 :=
    fun i j hne ↦ by rw [hbet i j hne, loopCount_bouquet, Nat.div_self (one_le_choose_two hn)]
  refine ⟨F, F.isSimple_iff_counts.mpr ⟨?_, ?_, ?_⟩, hbet1⟩
  · exact Sum.rec (fun u ↦ absurd rfl u.2) fun i ↦ by rw [hsemi0 i, semiEdgeCount_bouquet]; simp
  · exact Sum.rec (fun u ↦ absurd rfl u.2) hloop0
  · refine Sum.rec (fun u ↦ absurd rfl u.2) fun i ↦ Sum.rec (fun w ↦ absurd rfl w.2) fun j hne ↦ ?_
    exact (hbet1 i j fun h ↦ hne (congrArg Sum.inr h)).le

/-- Splitting a single-vertex bouquet with $\binom{n}{2}$ $2$-loops and `n` $1$-loops into `n ≥ 2`
vertices produces a loopless generalized graph in which every split vertex carries a unique
$1$-loop and every pair of distinct split vertices is joined by a unique ordinary edge. -/
theorem exists_detachment_bouquet_with_semiEdges (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : SemiEdgeGraph ({v : Unit // v ≠ ()} ⊕ Fin n) (Fin (n.choose 2) × Bool ⊕ Fin n),
      F.Loopless ∧
      (∀ i : Fin n, F.semiEdgeCount (Sum.inr i) = 1) ∧
      (∀ (i j : Fin n), i ≠ j → F.betweenDartCount (Sum.inr i) (Sum.inr j) = 1) := by
  let G := bouquet (n.choose 2) n
  obtain ⟨F, _, hloop0, _, hsemi, _, hbet⟩ :=
    exists_vertexDetachment G (fun _ ↦ ()) (fun _ ↦ rfl) () n (by omega) (Or.inr hn)
  have hc_pos := one_le_choose_two hn
  refine ⟨F, F.loopless_iff_loopCount_eq_zero.mpr (Sum.rec (fun u ↦ absurd rfl u.2) hloop0),
    fun i ↦ ?_, fun i j hne ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := hsemi i
    rw [semiEdgeCount_bouquet, Nat.div_self (by omega)] at hlo; rw [semiEdgeCount_bouquet] at hhi
    exact Nat.le_antisymm
      (hhi.trans (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))) hlo
  · obtain ⟨hlo, hhi⟩ := (hbet i j hne).1 hn
    rw [loopCount_bouquet, Nat.div_self hc_pos] at hlo; rw [loopCount_bouquet] at hhi
    exact Nat.le_antisymm
      (hhi.trans (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hc_pos).mpr (by omega)))) hlo

end BouquetWitnesses

end SemiEdgeGraph

end PaperLib
