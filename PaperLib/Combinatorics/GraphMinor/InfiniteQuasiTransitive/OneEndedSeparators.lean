/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedStructure

import Mathlib.Tactic.FinCases

/-!
# One-Ended Graph Separators, Isolation Pigeonhole, and Nested-Shell Distance

Under standard Lean axioms, general separator, isolation pigeonhole, and nested-shell distance
principles for one-ended simple graphs built on `SimpleGraph.uniqueInfiniteComp` and
`SimpleGraph.graphBall`:

1. **Walk hitting and trapped-interior disjointness**:
   - `PaperLib.SimpleGraph.walk_hits_sep_of_notMem_mem_uniqueInfiniteComp`: every walk starting
     outside `uniqueInfiniteComp G h1 K hK` and ending inside it meets `K`.
   - `PaperLib.SimpleGraph.disjoint_trappedInterior_of_mutual_inf` and
     `PaperLib.SimpleGraph.disjoint_trappedInterior_inter_uniqueInfiniteComp`: if two finite
     separators `C₁, C₂` satisfy `C₁ ⊆ uniqueInfiniteComp G h1 (C₂ ∪ F) _` and
     `C₂ ⊆ uniqueInfiniteComp G h1 (C₁ ∪ F) _`, their trapped interiors in `U_F` are disjoint.
   - `PaperLib.SimpleGraph.trappedInterior_closed_under_adj` and
     `PaperLib.SimpleGraph.walk_exit_subset_of_closed`: adjacency closure of an isolated trapped
     interior and prefix exit walks from adjacency-closed subsets.
2. **Disjointness pigeonhole and isolated separators**:
   - `PaperLib.SimpleGraph.exists_disjoint_of_pairwise_disjoint_encard_lt` and
     `PaperLib.SimpleGraph.exists_disjoint_of_four_pairwise_disjoint`: pigeonhole disjointness
     for pairwise disjoint set families against a small set `K`.
   - `PaperLib.SimpleGraph.finite_uniqueInfiniteComp_adj` and
     `PaperLib.SimpleGraph.exists_isolated_separator_of_mutual_inf`: finiteness of `F`-neighbors
     in `uniqueInfiniteComp G h1 F hF` and existence of an `F`-isolated trapped interior among `N`
     mutually infinite separators.
3. **Nested-shell walk bounds and ball containment**:
   - `PaperLib.SimpleGraph.walk_length_ge_of_nested_separators`: walk length lower bound across
     `r` disjoint nested separators.
   - `PaperLib.SimpleGraph.graphBall_subset_trappedInterior` and
     `PaperLib.SimpleGraph.graphBall_notMem_uniqueInfiniteComp`: containment of `G.graphBall v R₀`
     inside an isolated trapped interior and exclusion from outer infinite components.

## Main results

* `PaperLib.SimpleGraph.walk_hits_sep_of_notMem_mem_uniqueInfiniteComp`
* `PaperLib.SimpleGraph.disjoint_trappedInterior_of_mutual_inf`
* `PaperLib.SimpleGraph.disjoint_trappedInterior_inter_uniqueInfiniteComp`
* `PaperLib.SimpleGraph.trappedInterior_closed_under_adj`
* `PaperLib.SimpleGraph.walk_exit_subset_of_closed`
* `PaperLib.SimpleGraph.exists_disjoint_of_pairwise_disjoint_encard_lt`
* `PaperLib.SimpleGraph.exists_disjoint_of_four_pairwise_disjoint`
* `PaperLib.SimpleGraph.finite_uniqueInfiniteComp_adj`
* `PaperLib.SimpleGraph.exists_isolated_separator_of_mutual_inf`
* `PaperLib.SimpleGraph.walk_length_ge_of_nested_separators`
* `PaperLib.SimpleGraph.graphBall_subset_trappedInterior`
* `PaperLib.SimpleGraph.graphBall_notMem_uniqueInfiniteComp`

## References

* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`, Chapter 8 (Infinite Graphs).
* R. Halin, *Über die Maximalzahl fremder unendlicher Wege in Graphen*, Math. Nachr. **30**
  (1965), 63–85, `doi:10.1002/mana.19650300106`.

## Tags

one-ended graph, unique infinite component, graph separator, pigeonhole, graph ball, walk length
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section WalkAndTrappedInterior

variable {V : Type*}

/-- Every walk starting outside `uniqueInfiniteComp G h1 K hK` and ending inside it must hit
`K`. -/
theorem walk_hits_sep_of_notMem_mem_uniqueInfiniteComp {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {K : Set V} (hK : K.Finite) {a b : V} (p : G.Walk a b)
    (ha : a ∉ uniqueInfiniteComp G h1 K hK) (hb : b ∈ uniqueInfiniteComp G h1 K hK) :
    ∃ z ∈ p.support, z ∈ K := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons u v _ huv _ ih =>
    by_cases hv : v ∈ uniqueInfiniteComp G h1 K hK
    · refine ⟨u, Walk.start_mem_support _, ?_⟩
      by_contra huK
      exact not_adj_uniqueInfiniteComp_compl h1 hK hv (fun h ↦ h.elim huK ha) huv.symm
    · obtain ⟨z, hz, hzK⟩ := ih hv hb
      exact ⟨z, List.mem_cons_of_mem _ hz, hzK⟩

private lemma walk_prefix_first_hit {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (T : Set V) (hb : b ∈ T) :
    ∃ (w : V) (q : G.Walk a w), w ∈ T ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, z ≠ w → z ∉ T) := by
  classical
  induction p with
  | nil =>
    exact ⟨_, .nil, hb, fun _ h ↦ h, fun z hz hne ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact (hne hz).elim⟩
  | @cons a x _ hax tail ih =>
    by_cases haT : a ∈ T
    · exact ⟨a, .nil, haT, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact Walk.start_mem_support _,
        fun z hz hne ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact (hne hz).elim⟩
    · obtain ⟨w, q', hwT, hq'_sub, hq'_avoid⟩ := ih hb
      refine ⟨w, .cons hax q', hwT, fun z hz ↦ ?_, fun z hz hne ↦ ?_⟩
      · simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem a (hq'_sub z hz')
      · simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact haT
        · exact hq'_avoid z hz' hne

/-- Inside `U_F = uniqueInfiniteComp G h1 F hF` of a one-ended graph `G`, if two finite sets
`C₁, C₂` each lie in the unique infinite component of the other union `F`, then their trapped
interiors `Dᵢ ∪ Cᵢ` are disjoint. -/
theorem disjoint_trappedInterior_of_mutual_inf {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {F C₁ C₂ : Set V} (hF : F.Finite) (hC₁ : C₁.Finite) (hC₂ : C₂.Finite)
    (hC₁_in : C₁ ⊆ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF))
    (hC₂_in : C₂ ⊆ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)) :
    let U_F := uniqueInfiniteComp G h1 F hF
    let D₁ := U_F \ (C₁ ∪ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF))
    let D₂ := U_F \ (C₂ ∪ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF))
    Disjoint (D₁ ∪ C₁) (D₂ ∪ C₂) := by
  intro U_F D₁ D₂
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hx_in_U₂ : x ∈ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF) := by
    rcases hx₁ with hxD₁ | hxC₁
    · obtain ⟨y, hyU₁⟩ := (uniqueInfiniteComp_infinite h1 (hC₁.union hF)).nonempty
      have hyUF : y ∈ U_F := by
        have hdisjF : Disjoint (uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)) F :=
          ((uniqueInfiniteComp_disjoint h1 (hC₁.union hF)).mono_left Set.subset_union_right).symm
        have hrep : ∃ r : G.Ray, r.toEnd = (Classical.choice h1).default := by
          induction (Classical.choice h1).default using GraphEnd.ind with
          | h r => exact ⟨r, rfl⟩
        obtain ⟨r, hr⟩ := hrep
        obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent (hC₁.union hF)
        obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hF
        let N := max N₁ N₂
        have hr_in_U₁ : r.val N ∈ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF) := by
          rw [uniqueInfiniteComp_def, ← hr, GraphEnd.endComponent_toEnd]
          exact hN₁ N (le_max_left _ _)
        have hr_in_UF : r.val N ∈ U_F := by
          dsimp only [U_F]
          rw [uniqueInfiniteComp_def, ← hr, GraphEnd.endComponent_toEnd]
          exact hN₂ N (le_max_right _ _)
        exact subset_uniqueInfiniteComp_of_connected h1 hF hdisjF
          (uniqueInfiniteComp_connected h1 (hC₁.union hF)) hr_in_U₁ hr_in_UF hyU₁
      obtain ⟨p_in⟩ := (uniqueInfiniteComp_connected h1 hF).preconnected ⟨x, hxD₁.left⟩ ⟨y, hyUF⟩
      let pG : G.Walk x y := p_in.map ⟨Subtype.val, fun h ↦ h⟩
      have hpG_UF : ∀ z ∈ pG.support, z ∈ U_F := fun z hz ↦ by
        simp only [pG, Walk.support_map, List.mem_map] at hz
        obtain ⟨w, -, rfl⟩ := hz
        exact w.property
      have hpG_disj_F : ∀ z ∈ pG.support, z ∉ F := fun z hz ↦
        Set.disjoint_right.mp (uniqueInfiniteComp_disjoint h1 hF) (hpG_UF z hz)
      let T₁ : Set V := C₁ ∪ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)
      obtain ⟨w, q, hwT₁, hq_sub, hq_avoid⟩ := walk_prefix_first_hit pG T₁ (.inr hyU₁)
      have hq_notF : ∀ z ∈ q.support, z ∉ F := fun z hz ↦ hpG_disj_F z (hq_sub z hz)
      have hwC₁ : w ∈ C₁ := by
        rcases hwT₁ with hwC₁ | hwU₁
        · exact hwC₁
        · have hx_notU₁ : x ∉ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF) :=
            fun hU ↦ hxD₁.right (.inr hU)
          obtain ⟨z, hzq, hzCF⟩ := walk_hits_sep_of_notMem_mem_uniqueInfiniteComp h1
            (hC₁.union hF) q hx_notU₁ hwU₁
          have hzC₁ : z ∈ C₁ := hzCF.resolve_right (hq_notF z hzq)
          have hzw : z ≠ w := fun heq ↦ by
            subst heq
            exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 (hC₁.union hF))
              (.inl hzC₁) hwU₁
          exact (hq_avoid z hzq hzw (.inl hzC₁)).elim
      by_contra hx_notU₂
      obtain ⟨z, hzq, hzCF⟩ := walk_hits_sep_of_notMem_mem_uniqueInfiniteComp h1
        (hC₂.union hF) q hx_notU₂ (hC₁_in hwC₁)
      rcases hzCF with hzC₂ | hzF
      · have hzU₁ : z ∈ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF) := hC₂_in hzC₂
        have hzw : z ≠ w := fun heq ↦ by
          subst heq
          exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 (hC₁.union hF))
            (.inl hwC₁) hzU₁
        exact hq_avoid z hzq hzw (.inr hzU₁)
      · exact hq_notF z hzq hzF
    · exact hC₁_in hxC₁
  rcases hx₂ with hxD₂ | hxC₂
  · exact hxD₂.right (.inr hx_in_U₂)
  · exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 (hC₂.union hF)) (.inl hxC₂) hx_in_U₂

/-- Complemented trapped interiors intersected with `uniqueInfiniteComp G h1 F hF` are disjoint for
mutually infinite separators `C₁, C₂`. -/
theorem disjoint_trappedInterior_inter_uniqueInfiniteComp {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {F C₁ C₂ : Set V} (hF : F.Finite) (hC₁ : C₁.Finite) (hC₂ : C₂.Finite)
    (hC₁_in : C₁ ⊆ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF))
    (hC₂_in : C₂ ⊆ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)) :
    Disjoint
      (((C₁ ∪ F) ∪ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF))ᶜ ∩
        uniqueInfiniteComp G h1 F hF)
      (((C₂ ∪ F) ∪ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF))ᶜ ∩
        uniqueInfiniteComp G h1 F hF) := by
  refine (disjoint_trappedInterior_of_mutual_inf h1 hF hC₁ hC₂ hC₁_in hC₂_in).mono ?_ ?_
  · rintro x ⟨hxC, hxU⟩
    exact .inl ⟨hxU, fun h ↦ h.elim (fun hC ↦ hxC (.inl (.inl hC))) (fun hU ↦ hxC (.inr hU))⟩
  · rintro x ⟨hxC, hxU⟩
    exact .inl ⟨hxU, fun h ↦ h.elim (fun hC ↦ hxC (.inl (.inl hC))) (fun hU ↦ hxC (.inr hU))⟩

/-- Every `G`-neighbor of a vertex in an `F`-isolated trapped interior lies in that trapped
interior or its boundary `C`. -/
theorem trappedInterior_closed_under_adj {G : SimpleGraph V} (h1 : G.IsOneEnded) {F C : Set V}
    (hF : F.Finite) (hC : C.Finite)
    (hiso : ∀ x ∈ ((C ∪ F) ∪ uniqueInfiniteComp G h1 (C ∪ F) (hC.union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF, ∀ f ∈ F, ¬ G.Adj x f)
    {x y : V}
    (hx : x ∈ ((C ∪ F) ∪ uniqueInfiniteComp G h1 (C ∪ F) (hC.union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF)
    (hxy : G.Adj x y) :
    y ∈ (((C ∪ F) ∪ uniqueInfiniteComp G h1 (C ∪ F) (hC.union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF) ∪ C := by
  classical
  have hy_notF : y ∉ F := fun hyF ↦ hiso x hx y hyF hxy
  have hyU₀ : y ∈ uniqueInfiniteComp G h1 F hF := by
    by_contra hynot
    exact not_adj_uniqueInfiniteComp_compl h1 hF hx.right (fun h ↦ h.elim hy_notF hynot) hxy
  by_cases hyD : y ∈ ((C ∪ F) ∪ uniqueInfiniteComp G h1 (C ∪ F) (hC.union hF))ᶜ
  · exact .inl ⟨hyD, hyU₀⟩
  · rw [Set.mem_compl_iff, not_not] at hyD
    rcases hyD with (hyC | hyF) | hyU
    · exact .inr hyC
    · exact (hy_notF hyF).elim
    · exact (not_adj_uniqueInfiniteComp_compl h1 (hC.union hF) hyU hx.left hxy.symm).elim

/-- Any walk starting inside a `C`-closed set `D` and ending outside `D` has a prefix of at most
the same length ending in `C` and staying inside `D ∪ C`. -/
theorem walk_exit_subset_of_closed {G : SimpleGraph V} {D C : Set V}
    (hclosed : ∀ ⦃x y : V⦄, x ∈ D → G.Adj x y → y ∈ D ∪ C) {a b : V} (p : G.Walk a b)
    (ha : a ∈ D) (hb : b ∉ D) :
    ∃ (c : V) (q : G.Walk a c), c ∈ C ∧ q.length ≤ p.length ∧
      (∀ z ∈ q.support, z ∈ D ∪ C) ∧ (∀ z ∈ q.support, z ∈ p.support) := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ huv tail ih =>
    by_cases hv : v ∈ D
    · obtain ⟨c, q, hc, hqlen, hqsub, hqsupp⟩ := ih hv hb
      refine ⟨c, .cons huv q, hc, by simp only [Walk.length_cons]; omega, fun z hz ↦ ?_,
        fun z hz ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact .inl ha
        · exact hqsub z hz'
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hqsupp z hz')
    · have hvC : v ∈ C := (hclosed ha huv).resolve_left hv
      refine ⟨v, .cons huv .nil, hvC, by simp only [Walk.length_cons, Walk.length_nil]; omega,
        fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact .inl ha
        · rw [Walk.support_nil, List.mem_singleton] at hz'
          subst hz'
          exact .inr hvC
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · rw [Walk.support_nil, List.mem_singleton] at hz'
          subst hz'
          exact List.mem_cons_of_mem _ tail.start_mem_support

end WalkAndTrappedInterior

section IsolationPigeonhole

variable {α : Type*} {V : Type*}

/-- Pigeonhole disjointness: if `n` sets `A i` are pairwise disjoint and `K.encard < n`, at least
one `A i` is disjoint from `K`. -/
theorem exists_disjoint_of_pairwise_disjoint_encard_lt {n : ℕ} {A : Fin n → Set α}
    (hpw : Pairwise (fun i j ↦ Disjoint (A i) (A j))) {K : Set α} (hK : K.encard < n) :
    ∃ i : Fin n, Disjoint (A i) K := by
  classical
  by_contra hall
  push Not at hall
  have hK_fin : K.Finite := Set.encard_ne_top_iff.mp (ne_top_of_lt hK)
  have hwit : ∀ i : Fin n, ∃ x : hK_fin.toFinset, x.val ∈ A i := by
    intro i
    obtain ⟨x, hxA, hxK⟩ := Set.not_disjoint_iff.mp (hall i)
    exact ⟨⟨x, hK_fin.mem_toFinset.mpr hxK⟩, hxA⟩
  let φ : Fin n → hK_fin.toFinset := fun i ↦ (hwit i).choose
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hi : (φ i).val ∈ A i := (hwit i).choose_spec
    have hj : (φ j).val ∈ A j := (hwit j).choose_spec
    rw [hij] at hi
    exact Set.disjoint_left.mp (hpw hne) hi hj
  have hcard : n ≤ hK_fin.toFinset.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  have hencard : K.encard = (hK_fin.toFinset.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hK_fin.coe_toFinset]
  rw [hencard, Nat.cast_lt] at hK
  omega

/-- Four-set pigeonhole disjointness: if four sets `A₀, A₁, A₂, A₃` are pairwise disjoint and
`K.encard ≤ 3`, then `K` is disjoint from at least one of them. -/
theorem exists_disjoint_of_four_pairwise_disjoint {A₀ A₁ A₂ A₃ K : Set α}
    (h01 : Disjoint A₀ A₁) (h02 : Disjoint A₀ A₂) (h03 : Disjoint A₀ A₃)
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃)
    (hK : K.encard ≤ 3) :
    Disjoint A₀ K ∨ Disjoint A₁ K ∨ Disjoint A₂ K ∨ Disjoint A₃ K := by
  let A : Fin 4 → Set α := fun i ↦ match i with
    | 0 => A₀
    | 1 => A₁
    | 2 => A₂
    | 3 => A₃
  have hpw : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact h01 | exact h02 | exact h03
      | exact h12 | exact h13 | exact h23
      | exact h01.symm | exact h02.symm | exact h03.symm
      | exact h12.symm | exact h13.symm | exact h23.symm
  have hKlt : K.encard < (4 : ℕ) :=
    lt_of_le_of_lt hK (by norm_num)
  obtain ⟨i, hi⟩ := exists_disjoint_of_pairwise_disjoint_encard_lt hpw hKlt
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

/-- In a locally finite one-ended graph, the set of vertices in `uniqueInfiniteComp G h1 F hF`
adjacent to a finite set `F` is finite. -/
theorem finite_uniqueInfiniteComp_adj {G : SimpleGraph V} [G.LocallyFinite] (h1 : G.IsOneEnded)
    {F : Set V} (hF : F.Finite) :
    {x : V | x ∈ uniqueInfiniteComp G h1 F hF ∧ ∃ f ∈ F, G.Adj x f}.Finite := by
  refine (hF.biUnion fun f _ ↦ (G.neighborSet f).toFinite).subset ?_
  rintro x ⟨-, f, hf, hxf⟩
  exact Set.mem_biUnion hf hxf.symm

/-- Given `N` finite sets `C a` each lying in `uniqueInfiniteComp G h1 (C b ∪ F) _` for `a ≠ b`,
where `N` exceeds the number of `F`-neighbors in `uniqueInfiniteComp G h1 F hF`, some `C a` has
its trapped interior isolated from `F`. -/
theorem exists_isolated_separator_of_mutual_inf {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {F : Set V} (hF : F.Finite) {N : ℕ}
    (hN : {x : V | x ∈ uniqueInfiniteComp G h1 F hF ∧ ∃ f ∈ F, G.Adj x f}.encard < N)
    {C : Fin N → Set V} (hC_fin : ∀ a, (C a).Finite)
    (hC_mut : ∀ ⦃a b : Fin N⦄, a ≠ b →
      C a ⊆ uniqueInfiniteComp G h1 (C b ∪ F) ((hC_fin b).union hF)) :
    ∃ a : Fin N, ∀ x ∈ ((C a ∪ F) ∪ uniqueInfiniteComp G h1 (C a ∪ F) ((hC_fin a).union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF, ∀ f ∈ F, ¬ G.Adj x f := by
  let A : Fin N → Set V := fun a ↦
    ((C a ∪ F) ∪ uniqueInfiniteComp G h1 (C a ∪ F) ((hC_fin a).union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF
  have hpw : Pairwise (fun a b : Fin N ↦ Disjoint (A a) (A b)) := fun a b hab ↦
    disjoint_trappedInterior_inter_uniqueInfiniteComp h1 hF (hC_fin a) (hC_fin b)
      (hC_mut hab) (hC_mut hab.symm)
  obtain ⟨a, ha_disj⟩ := exists_disjoint_of_pairwise_disjoint_encard_lt hpw hN
  exact ⟨a, fun x hx f hf hadj ↦ Set.disjoint_left.mp ha_disj hx ⟨hx.right, f, hf, hadj⟩⟩

end IsolationPigeonhole

section NestedShellDistance

variable {V : Type*}

/-- Any `F`-avoiding walk from `v` (outside `C j ∪ U(C j ∪ F)` for `1 ≤ j ≤ r`) to `b ∈ C r`
(inside `U(C j ∪ F)` for `1 ≤ j < r`) across pairwise disjoint finite separators `C 1, ..., C r`
has length at least `r`. -/
theorem walk_length_ge_of_nested_separators {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {F : Set V} (hF : F.Finite) {r : ℕ} {C : ℕ → Set V}
    (hC_fin : ∀ j, 1 ≤ j → j ≤ r → (C j).Finite)
    (hC_disj : ∀ ⦃j₁ j₂ : ℕ⦄, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ r → Disjoint (C j₁) (C j₂))
    {v b : V} (hv_notC : ∀ j, 1 ≤ j → j ≤ r → v ∉ C j)
    (hv_notU : ∀ j (hj1 : 1 ≤ j) (hjr : j ≤ r),
      v ∉ uniqueInfiniteComp G h1 (C j ∪ F) ((hC_fin j hj1 hjr).union hF))
    (hbC : 1 ≤ r → b ∈ C r)
    (hbU : ∀ j (hj1 : 1 ≤ j) (hjr : j < r),
      b ∈ uniqueInfiniteComp G h1 (C j ∪ F) ((hC_fin j hj1 (le_of_lt hjr)).union hF))
    (p : G.Walk v b) (hpF : ∀ z ∈ p.support, z ∉ F) : r ≤ p.length := by
  classical
  let shell : Fin (r + 1) → Set V := fun k ↦ if hk : k.val = 0 then {v} else C k.val
  have hshell_pw : Pairwise (fun i j : Fin (r + 1) ↦ Disjoint (shell i) (shell j)) := by
    intro i j hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
      simp only [shell, dite_eq_left hi, dite_eq_right hj, Set.disjoint_singleton_left]
      exact hv_notC j.val (by omega) (by omega)
    · by_cases hj : j.val = 0
      · simp only [shell, dite_eq_right hi, dite_eq_left hj, Set.disjoint_singleton_right]
        exact hv_notC i.val (by omega) (by omega)
      · simp only [shell, dite_eq_right hi, dite_eq_right hj]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hC_disj (by omega) hlt (by omega)
        · exact (hC_disj (by omega) hgt (by omega)).symm
  have hhit : ∀ k : Fin (r + 1), ∃ z : p.support.toFinset, z.val ∈ shell k := by
    intro k
    by_cases hk0 : k.val = 0
    · refine ⟨⟨v, List.mem_toFinset.mpr p.start_mem_support⟩, ?_⟩
      simp only [shell, dite_eq_left hk0, Set.mem_singleton_iff]
    · by_cases hkr : k.val = r
      · refine ⟨⟨b, List.mem_toFinset.mpr p.end_mem_support⟩, ?_⟩
        simp only [shell, dite_eq_right hk0, hkr]
        exact hbC (by omega)
      · have hlt : k.val < r := by omega
        obtain ⟨z, hzp, hzCF⟩ := walk_hits_sep_of_notMem_mem_uniqueInfiniteComp h1
          ((hC_fin k.val (by omega) (le_of_lt hlt)).union hF) p
          (hv_notU k.val (by omega) (le_of_lt hlt))
          (hbU k.val (by omega) hlt)
        refine ⟨⟨z, List.mem_toFinset.mpr hzp⟩, ?_⟩
        simp only [shell, dite_eq_right hk0]
        exact hzCF.resolve_right (hpF z hzp)
  let φ : Fin (r + 1) → p.support.toFinset := fun k ↦ (hhit k).choose
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hi : (φ i).val ∈ shell i := (hhit i).choose_spec
    have hj : (φ j).val ∈ shell j := (hhit j).choose_spec
    rw [hij] at hi
    exact Set.disjoint_left.mp (hshell_pw hne) hi hj
  have hcard1 := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard1
  have hcard2 : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le p.support
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  omega

/-- If the trapped interior `D_S` of `C_S` is isolated from `F`, contains `v`, and every
`F`-avoiding walk from `v` to `C_S` has length at least `S`, then `G.graphBall v R₀ ⊆ D_S` for
every `R₀ < S`. -/
theorem graphBall_subset_trappedInterior {G : SimpleGraph V} (h1 : G.IsOneEnded) {F C_S : Set V}
    (hF : F.Finite) (hC : C_S.Finite) (hCF_disj : Disjoint C_S F)
    (hiso : ∀ x ∈ ((C_S ∪ F) ∪ uniqueInfiniteComp G h1 (C_S ∪ F) (hC.union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF, ∀ f ∈ F, ¬ G.Adj x f)
    {v : V}
    (hvD : v ∈ ((C_S ∪ F) ∪ uniqueInfiniteComp G h1 (C_S ∪ F) (hC.union hF))ᶜ ∩
      uniqueInfiniteComp G h1 F hF)
    {S R₀ : ℕ} (hR₀S : R₀ < S)
    (hdist : ∀ ⦃c : V⦄ (q : G.Walk v c), (∀ z ∈ q.support, z ∉ F) → c ∈ C_S → S ≤ q.length) :
    G.graphBall v R₀ ⊆
      ((C_S ∪ F) ∪ uniqueInfiniteComp G h1 (C_S ∪ F) (hC.union hF))ᶜ ∩
        uniqueInfiniteComp G h1 F hF := by
  let D_S := ((C_S ∪ F) ∪ uniqueInfiniteComp G h1 (C_S ∪ F) (hC.union hF))ᶜ ∩
    uniqueInfiniteComp G h1 F hF
  have hclosed : ∀ ⦃x y : V⦄, x ∈ D_S → G.Adj x y → y ∈ D_S ∪ C_S :=
    fun _ _ hx hxy ↦ trappedInterior_closed_under_adj h1 hF hC hiso hx hxy
  intro a ha
  by_contra ha_notD
  obtain ⟨p, hplen⟩ := mem_graphBall_iff.mp ha
  obtain ⟨c, q, hc_CS, hqlen, hqDC, -⟩ := walk_exit_subset_of_closed hclosed p hvD ha_notD
  have hqF : ∀ z ∈ q.support, z ∉ F := fun z hz hf ↦ by
    rcases hqDC z hz with hzD | hzC
    · exact hzD.left (.inl (.inr hf))
    · exact Set.disjoint_left.mp hCF_disj hzC hf
  have hge := hdist q hqF hc_CS
  omega

/-- If `G.graphBall v R₀` is disjoint from `F`, `v ∉ uniqueInfiniteComp G h1 (C_r ∪ F) _`, and
every `F`-avoiding walk from `v` to `C_r` has length at least `r ≥ R₀ + 1`, then no vertex of
`G.graphBall v R₀` belongs to `uniqueInfiniteComp G h1 (C_r ∪ F) _`. -/
theorem graphBall_notMem_uniqueInfiniteComp {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {F C_r : Set V} (hF : F.Finite) (hC : C_r.Finite) {v : V} {R₀ r : ℕ}
    (hr : R₀ + 1 ≤ r) (hball_disj : Disjoint (G.graphBall v R₀) F)
    (hv_notU : v ∉ uniqueInfiniteComp G h1 (C_r ∪ F) (hC.union hF))
    (hdist : ∀ ⦃c : V⦄ (q : G.Walk v c), (∀ z ∈ q.support, z ∉ F) → c ∈ C_r → r ≤ q.length)
    {a : V} (ha : a ∈ G.graphBall v R₀) :
    a ∉ uniqueInfiniteComp G h1 (C_r ∪ F) (hC.union hF) := by
  classical
  intro haU
  obtain ⟨p, hplen⟩ := mem_graphBall_iff.mp ha
  have hpF : ∀ z ∈ p.support, z ∉ F := fun z hz hf ↦ by
    have hz_ball : z ∈ G.graphBall v R₀ :=
      ⟨p.takeUntil z hz, (Walk.length_takeUntil_le_length p hz).trans hplen⟩
    exact Set.disjoint_left.mp hball_disj hz_ball hf
  obtain ⟨z, hzp, hzCF⟩ := walk_hits_sep_of_notMem_mem_uniqueInfiniteComp h1
    (hC.union hF) p hv_notU haU
  have hzC : z ∈ C_r := hzCF.resolve_right (hpF z hzp)
  let q := p.takeUntil z hzp
  have hqF : ∀ w ∈ q.support, w ∉ F := fun w hw ↦
    hpF w (Walk.support_takeUntil_subset_support p hzp hw)
  have hge := hdist q hqF hzC
  have hle : q.length ≤ R₀ := (Walk.length_takeUntil_le_length p hzp).trans hplen
  omega

end NestedShellDistance

end PaperLib.SimpleGraph
