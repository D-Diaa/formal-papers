/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card

/-!
# Greedy Coloring of Countable Bounded-Degree Graphs

Constructive greedy coloring under standard Lean axioms for countable simple graphs whose
neighborhoods are covered by finite sets of cardinality strictly less than `N`, together with the
locally finite degree specialization and the general symmetric-relation coloring corollary.

## Main results

* `PaperLib.SimpleGraph.colorable_of_countable_of_forall_exists_finset_card_lt`: every simple
  graph on a countable vertex type whose vertex neighborhoods each lie in a finite set of
  cardinality `< N` is `N`-colorable.
* `PaperLib.SimpleGraph.colorable_of_countable_of_degree_lt`: every locally finite simple graph
  on a countable vertex type with `G.degree v < N` for all vertices `v` is `N`-colorable.
* `PaperLib.SimpleGraph.exists_coloring_of_bounded_degree`: every symmetric relation on a
  countable type whose off-diagonal neighbor sets lie in finite sets of cardinality `< N` admits a
  proper `N`-coloring.

## References

* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, DOI: 10.1007/978-3-662-53622-3.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2008, DOI: 10.1007/978-1-84628-970-5.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private noncomputable def greedyUsed {V : Type*} (G : SimpleGraph V) (N : ℕ)
    (hdeg : ∀ v : V, ∃ F : Finset V, F.card < N ∧ ∀ w : V, G.Adj v w → w ∈ F)
    (e : V → ℕ) (v : V) (rec : ∀ w : V, e w < e v → Fin N) : Finset (Fin N) := by
  classical
  let F : Finset V := Classical.choose (hdeg v)
  let earlier : Finset V := F.filter (fun w ↦ e w < e v)
  exact earlier.attach.image fun w ↦
    rec w.val
      (Finset.mem_filter.mp (show w.val ∈ F.filter (fun x ↦ e x < e v) from w.property)).right

private lemma greedyUsed_sdiff_nonempty {V : Type*} (G : SimpleGraph V) (N : ℕ)
    (hdeg : ∀ v : V, ∃ F : Finset V, F.card < N ∧ ∀ w : V, G.Adj v w → w ∈ F)
    (e : V → ℕ) (v : V) (rec : ∀ w : V, e w < e v → Fin N) :
    (Finset.univ \ greedyUsed G N hdeg e v rec).Nonempty := by
  classical
  let F : Finset V := Classical.choose (hdeg v)
  have hF : F.card < N ∧ ∀ w : V, G.Adj v w → w ∈ F := Classical.choose_spec (hdeg v)
  let earlier : Finset V := F.filter (fun w ↦ e w < e v)
  have hused_lt :
      (greedyUsed G N hdeg e v rec).card < (Finset.univ : Finset (Fin N)).card := by
    dsimp only [greedyUsed]
    calc
      (earlier.attach.image _).card ≤ earlier.attach.card := Finset.card_image_le
      _ = earlier.card := Finset.card_attach
      _ ≤ F.card := Finset.card_filter_le _ _
      _ < N := hF.left
      _ = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
  exact Finset.sdiff_nonempty.mpr fun hsub ↦ (Finset.card_le_card hsub).not_gt hused_lt

private noncomputable def greedyStep {V : Type*} (G : SimpleGraph V) (N : ℕ)
    (hdeg : ∀ v : V, ∃ F : Finset V, F.card < N ∧ ∀ w : V, G.Adj v w → w ∈ F)
    (e : V → ℕ) (v : V) (rec : ∀ w : V, e w < e v → Fin N) : Fin N :=
  Classical.choose (greedyUsed_sdiff_nonempty G N hdeg e v rec)

private lemma greedyStep_ne {V : Type*} (G : SimpleGraph V) (N : ℕ)
    (hdeg : ∀ v : V, ∃ F : Finset V, F.card < N ∧ ∀ w : V, G.Adj v w → w ∈ F)
    (e : V → ℕ) (v : V) (rec : ∀ w : V, e w < e v → Fin N)
    {u : V} (hu_adj : G.Adj v u) (hu_lt : e u < e v) :
    greedyStep G N hdeg e v rec ≠ rec u hu_lt := by
  classical
  have hnotmem : greedyStep G N hdeg e v rec ∉ greedyUsed G N hdeg e v rec :=
    (Finset.mem_sdiff.mp (Classical.choose_spec (greedyUsed_sdiff_nonempty G N hdeg e v rec))).right
  intro heq
  apply hnotmem
  rw [heq]
  dsimp only [greedyUsed]
  rw [Finset.mem_image]
  have hu_F : u ∈ Classical.choose (hdeg v) := (Classical.choose_spec (hdeg v)).right u hu_adj
  have hu_earlier : u ∈ (Classical.choose (hdeg v)).filter (fun w ↦ e w < e v) :=
    Finset.mem_filter.mpr ⟨hu_F, hu_lt⟩
  exact ⟨⟨u, hu_earlier⟩, Finset.mem_attach _ _, rfl⟩

/-- Every simple graph `G` on a countable vertex type `V` such that every vertex neighborhood lies
in a finite set of cardinality strictly less than `N` is `N`-colorable. -/
theorem colorable_of_countable_of_forall_exists_finset_card_lt
    {V : Type*} [Countable V] (G : SimpleGraph V) (N : ℕ)
    (hdeg : ∀ v : V, ∃ F : Finset V, F.card < N ∧ ∀ w : V, G.Adj v w → w ∈ F) :
    G.Colorable N := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  let wf : WellFounded (fun u v : V ↦ e u < e v) := InvImage.wf e Nat.lt_wfRel.wf
  let col : V → Fin N := wf.fix (greedyStep G N hdeg e)
  refine ⟨Coloring.mk col ?_⟩
  intro u v huv
  have hne_e : e u ≠ e v := fun h ↦ G.ne_of_adj huv (he h)
  wlog hlt : e u < e v generalizing u v
  · exact (this huv.symm hne_e.symm (lt_of_le_of_ne (not_lt.mp hlt) hne_e.symm)).symm
  have hcol_v : col v = greedyStep G N hdeg e v (fun w _ ↦ col w) := wf.fix_eq _ v
  rw [hcol_v]
  exact (greedyStep_ne G N hdeg e v (fun w _ ↦ col w) huv.symm hlt).symm

/-- Every locally finite simple graph `G` on a countable vertex type `V` with `G.degree v < N`
for every vertex `v` is `N`-colorable. -/
theorem colorable_of_countable_of_degree_lt
    {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (N : ℕ)
    (hdeg : ∀ v : V, G.degree v < N) :
    G.Colorable N :=
  colorable_of_countable_of_forall_exists_finset_card_lt G N fun v ↦
    ⟨G.neighborFinset v, by simpa [G.card_neighborFinset_eq_degree] using hdeg v,
      fun w hw ↦ (G.mem_neighborFinset v w).mpr hw⟩

/-- Every symmetric binary relation `adj` on a countable type `α` whose off-diagonal neighbor sets
each lie in a finite set of cardinality strictly less than `N` admits a proper coloring into
`Fin N`. -/
theorem exists_coloring_of_bounded_degree
    {α : Type*} [Countable α] (adj : α → α → Prop)
    (h_symm : ∀ ⦃x y⦄, adj x y → adj y x) (N : ℕ)
    (hdeg : ∀ x : α, ∃ F : Finset α, F.card < N ∧ ∀ y, y ≠ x → adj x y → y ∈ F) :
    ∃ col : α → Fin N, ∀ x y, x ≠ y → adj x y → col x ≠ col y := by
  let G : SimpleGraph α :=
    { Adj := fun x y ↦ x ≠ y ∧ adj x y
      symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, h_symm hadj⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  obtain ⟨C⟩ := colorable_of_countable_of_forall_exists_finset_card_lt G N fun x ↦
    let ⟨F, hFcard, hFmem⟩ := hdeg x
    ⟨F, hFcard, fun y ⟨hxy, hadj⟩ ↦ hFmem y hxy.symm hadj⟩
  exact ⟨C, fun x y hxy hadj ↦ C.valid ⟨hxy, hadj⟩⟩

/-- Non-vacuity witness: the bi-infinite path on `ℤ` admits a proper `3`-coloring. -/
example : ∃ col : ℤ → Fin 3, ∀ i j : ℤ, i ≠ j → Int.natAbs (i - j) = 1 → col i ≠ col j := by
  refine exists_coloring_of_bounded_degree (fun i j : ℤ ↦ Int.natAbs (i - j) = 1)
    (fun i j h ↦ by rwa [← Int.natAbs_neg, neg_sub]) 3 fun i ↦ ?_
  refine ⟨{i - 1, i + 1}, ?_, fun j _ hj ↦ ?_⟩
  · exact lt_of_le_of_lt Finset.card_le_two (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end PaperLib.SimpleGraph
