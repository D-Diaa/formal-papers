module

public import PaperLib.Combinatorics.Domination.Basic

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Complete Buoys and Fouquet's Structural Decomposition of `(P₅, C₄)`-Free Graphs

This module develops complete buoys, maximal complete buoys, `(P₅, C₄)`-free simple graphs,
and the structural decomposition theorem of Fouquet, Giakoumakis, Maire, and Thuillier (1995)
(*On graphs without $P_5$ and $\overline{P_5}$*, Discrete Math. 146, 33–44) for finite
connected `(P₅, C₄)`-free graphs: every finite connected `(P₅, C₄)`-free graph `G` admits a
vertex partition `V = V₁ ⊔ V₂` such that `G[V₁]` is chordal (equivalently, `C_t`-free for all
`t ≥ 4`), `V₂` is partitioned into the maximal complete buoys of `G` (each a nontrivial module
whose exterior open neighborhood `G.setNeighborSet B \ B` is a clique contained in `V₁`), and
whenever `V₁` is nonempty there exists a clique `C ⊆ V₁` whose open neighborhood contains `V₂`.

## Main declarations

* `SimpleGraph.IsCompleteBuoyPartition`, `SimpleGraph.IsCompleteBuoy`,
  `SimpleGraph.IsMaximalCompleteBuoy`, with `_def`/`_iff` APIs, `Iso.isCompleteBuoy_iff`,
  `isCompleteBuoy_cycleGraph_five`, `IsCompleteBuoy.indepNum_eq_two`,
  `IsCompleteBuoy.mem_hasInducedCycle_five`, and cardinality bounds.
* `SimpleGraph.IsP5C4Free`, with `_def`/`_iff` API, hereditary closure, tuple characterizations
  (`nonempty_embedding_pathGraph_five_iff`), and witnesses
  `isP5C4Free_cycleGraph_five`, `not_isP5C4Free_pathGraph_five`, `not_isP5C4Free_cycleGraph_four`.
* `SimpleGraph.IsP5C4Free.adj_cycleGraph_five_trichotomy`,
  `SimpleGraph.IsP5C4Free.completeBuoy_ext_adj_trichotomy`,
  `SimpleGraph.IsP5C4Free.isModule_of_isMaximalCompleteBuoy`,
  `SimpleGraph.IsP5C4Free.isClique_extNeighborSet_of_isMaximalCompleteBuoy`,
  `SimpleGraph.IsP5C4Free.disjoint_and_not_adj_of_isMaximalCompleteBuoy_ne`,
  `SimpleGraph.IsP5C4Free.exists_isMaximalCompleteBuoy_of_cycleGraph_five`.
* `SimpleGraph.isChordal_iff_forall_ge_four_isInducedSubgraphFree`,
  `SimpleGraph.fouquet_decomposition_of_connected_p5_c4_free`,
  `SimpleGraph.IsP5C4Free.fouquet_decomposition`,
  `SimpleGraph.fouquet_decomposition_sharpness_cycleGraph_five`.

## Axioms

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Complete Buoy Partitions, Complete Buoys, and Maximal Complete Buoys -/

/-- A `5`-tuple of vertex subsets `A : Fin 5 → Set V` is a **complete buoy partition** of
`G : SimpleGraph V` if the parts `A 0, ..., A 4` are nonempty, pairwise disjoint, cover `V`,
induce cliques in `G`, are completely adjacent between cyclic neighbors `A i` and `A (i + 1)`,
and have no edges between opposite parts `A i` and `A (i + 2)`. -/
def IsCompleteBuoyPartition (G : SimpleGraph V) (A : Fin 5 → Set V) : Prop :=
  (∀ i, (A i).Nonempty) ∧
  Set.PairwiseDisjoint Set.univ A ∧
  (⋃ i, A i) = Set.univ ∧
  (∀ i, G.IsClique (A i)) ∧
  (∀ i, ∀ u ∈ A i, ∀ v ∈ A (i + 1), G.Adj u v) ∧
  (∀ i, ∀ u ∈ A i, ∀ v ∈ A (i + 2), ¬ G.Adj u v)

/-- Logical characterization of `SimpleGraph.IsCompleteBuoyPartition`. -/
theorem isCompleteBuoyPartition_iff (G : SimpleGraph V) (A : Fin 5 → Set V) :
    G.IsCompleteBuoyPartition A ↔
      (∀ i, (A i).Nonempty) ∧
      Set.PairwiseDisjoint Set.univ A ∧
      (⋃ i, A i) = Set.univ ∧
      (∀ i, G.IsClique (A i)) ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A (i + 1), G.Adj u v) ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A (i + 2), ¬ G.Adj u v) := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsCompleteBuoyPartition`. -/
theorem isCompleteBuoyPartition_def (G : SimpleGraph V) (A : Fin 5 → Set V) :
    G.IsCompleteBuoyPartition A =
      ((∀ i, (A i).Nonempty) ∧
      Set.PairwiseDisjoint Set.univ A ∧
      (⋃ i, A i) = Set.univ ∧
      (∀ i, G.IsClique (A i)) ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A (i + 1), G.Adj u v) ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A (i + 2), ¬ G.Adj u v)) :=
  propext (isCompleteBuoyPartition_iff G A)

section BuoyPartitionAPI

variable {G : SimpleGraph V} {A : Fin 5 → Set V}

/-- Each part of a complete buoy partition is nonempty. -/
theorem IsCompleteBuoyPartition.nonempty (hA : G.IsCompleteBuoyPartition A) (i : Fin 5) :
    (A i).Nonempty := hA.1 i

/-- The parts of a complete buoy partition are pairwise disjoint. -/
theorem IsCompleteBuoyPartition.pairwiseDisjoint (hA : G.IsCompleteBuoyPartition A) :
    Set.PairwiseDisjoint Set.univ A := hA.2.1

/-- Distinct indices in a complete buoy partition correspond to disjoint parts. -/
theorem IsCompleteBuoyPartition.disjoint (hA : G.IsCompleteBuoyPartition A) {i j : Fin 5}
    (hij : i ≠ j) : Disjoint (A i) (A j) :=
  hA.2.1 (Set.mem_univ i) (Set.mem_univ j) hij

/-- The parts of a complete buoy partition cover `Set.univ`. -/
theorem IsCompleteBuoyPartition.iUnion_eq_univ (hA : G.IsCompleteBuoyPartition A) :
    (⋃ i, A i) = Set.univ := hA.2.2.1

/-- Each part of a complete buoy partition induces a clique in `G`. -/
theorem IsCompleteBuoyPartition.isClique (hA : G.IsCompleteBuoyPartition A) (i : Fin 5) :
    G.IsClique (A i) := hA.2.2.2.1 i

/-- Every vertex in `A i` is adjacent to every vertex in `A (i + 1)`. -/
theorem IsCompleteBuoyPartition.adj_succ (hA : G.IsCompleteBuoyPartition A) (i : Fin 5)
    {u v : V} (hu : u ∈ A i) (hv : v ∈ A (i + 1)) : G.Adj u v :=
  hA.2.2.2.2.1 i u hu v hv

/-- No vertex in `A i` is adjacent to any vertex in `A (i + 2)`. -/
theorem IsCompleteBuoyPartition.not_adj_add_two (hA : G.IsCompleteBuoyPartition A) (i : Fin 5)
    {u v : V} (hu : u ∈ A i) (hv : v ∈ A (i + 2)) : ¬ G.Adj u v :=
  hA.2.2.2.2.2 i u hu v hv

/-- A vertex belongs to at most one part of a complete buoy partition. -/
theorem IsCompleteBuoyPartition.eq_of_mem (hA : G.IsCompleteBuoyPartition A) {i j : Fin 5}
    {v : V} (hi : v ∈ A i) (hj : v ∈ A j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (hA.disjoint hij) hi hj

/-- Every vertex `v : V` belongs to a unique part `A i` of a complete buoy partition. -/
theorem IsCompleteBuoyPartition.exists_unique_part (hA : G.IsCompleteBuoyPartition A) (v : V) :
    ∃! i : Fin 5, v ∈ A i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hA.iUnion_eq_univ.symm ▸ Set.mem_univ v)
  exact ⟨i, hi, fun j hj ↦ hA.eq_of_mem hj hi⟩

private lemma cycleGraph_five_cases {i j : Fin 5} (hij : i ≠ j) :
    (j = i + 1 ∨ i = j + 1) ∨ (j = i + 2 ∨ i = j + 2) := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

private lemma cycleGraph_five_adj_iff_eq_add_one {i j : Fin 5} :
    (cycleGraph 5).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- For distinct parts `i ≠ j` of a complete buoy partition, `u ∈ A i` and `v ∈ A j` are
adjacent in `G` if and only if `i` and `j` are adjacent in `cycleGraph 5`. -/
theorem IsCompleteBuoyPartition.adj_iff_of_ne (hA : G.IsCompleteBuoyPartition A)
    {i j : Fin 5} (hij : i ≠ j) {u v : V} (hu : u ∈ A i) (hv : v ∈ A j) :
    G.Adj u v ↔ (cycleGraph 5).Adj i j := by
  rw [cycleGraph_five_adj_iff_eq_add_one]
  rcases cycleGraph_five_cases hij with (rfl | rfl) | (rfl | rfl)
  · exact iff_of_true (hA.adj_succ i hu hv) (Or.inl rfl)
  · exact iff_of_true (hA.adj_succ j hv hu).symm (Or.inr rfl)
  · exact iff_of_false (hA.not_adj_add_two i hu hv) (by fin_cases i <;> decide)
  · exact iff_of_false (fun hadj ↦ hA.not_adj_add_two j hv hu hadj.symm)
      (by fin_cases j <;> decide)

/-- Every part `A i` of a complete buoy partition is a module of `G`. -/
theorem IsCompleteBuoyPartition.isModule (hA : G.IsCompleteBuoyPartition A) (i : Fin 5) :
    G.IsModule (A i) := by
  intro x hx u v hu hv
  obtain ⟨j, hj, _⟩ := hA.exists_unique_part x
  have hji : j ≠ i := fun heq ↦ hx (heq ▸ hj)
  rw [hA.adj_iff_of_ne hji hj hu, hA.adj_iff_of_ne hji hj hv]

/-- A complete buoy partition is a modular partition of `G`. -/
theorem IsCompleteBuoyPartition.isModularPartition (hA : G.IsCompleteBuoyPartition A) :
    G.IsModularPartition A :=
  ⟨hA.nonempty, fun _ _ hij ↦ hA.disjoint hij, hA.iUnion_eq_univ, hA.isModule⟩

/-- The modular quotient of a complete buoy partition equals `cycleGraph 5`. -/
theorem IsCompleteBuoyPartition.modularQuotient_eq (hA : G.IsCompleteBuoyPartition A) :
    G.modularQuotient A = cycleGraph 5 := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [modularQuotient_adj]
    refine ⟨fun ⟨_, u, hu, v, hv, hadj⟩ ↦ (hA.adj_iff_of_ne hij hu hv).mp hadj, fun h ↦ ?_⟩
    obtain ⟨u, hu⟩ := hA.nonempty i
    obtain ⟨v, hv⟩ := hA.nonempty j
    exact ⟨hij, u, hu, v, hv, (hA.adj_iff_of_ne hij hu hv).mpr h⟩

/-- Cyclically shifting the indices of a complete buoy partition yields another complete buoy
partition. -/
theorem IsCompleteBuoyPartition.shift (hA : G.IsCompleteBuoyPartition A) (k : Fin 5) :
    G.IsCompleteBuoyPartition (fun i ↦ A (k + i)) := by
  refine ⟨fun i ↦ hA.nonempty (k + i), fun i _ j _ hij ↦ hA.disjoint ?_, ?_,
    fun i ↦ hA.isClique (k + i), fun i u hu v hv ↦ ?_, fun i u hu v hv ↦ ?_⟩
  · intro heq; exact hij (add_left_cancel heq)
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj, _⟩ := hA.exists_unique_part v
    exact ⟨j - k, by simpa only [add_sub_cancel] using hj⟩
  · dsimp only at hu hv; rw [← add_assoc] at hv; exact hA.adj_succ (k + i) hu hv
  · dsimp only at hu hv; rw [← add_assoc] at hv; exact hA.not_adj_add_two (k + i) hu hv

/-- Graph isomorphisms push forward complete buoy partitions via direct image. -/
theorem IsCompleteBuoyPartition.image_iso (hA : G.IsCompleteBuoyPartition A) {H : SimpleGraph W}
    (e : G ≃g H) : H.IsCompleteBuoyPartition (fun i ↦ e '' A i) := by
  refine ⟨fun i ↦ (hA.nonempty i).image e, fun i _ j _ hij ↦ ?_, ?_, fun i ↦ ?_, ?_, ?_⟩
  · exact Set.disjoint_image_of_injective e.injective (hA.disjoint hij)
  · rw [← Set.image_iUnion, hA.iUnion_eq_univ, Set.image_univ, e.surjective.range_eq]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact e.map_adj_iff.mpr (hA.isClique i hu hv (fun h ↦ huv (congrArg e h)))
  · intro i; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact e.map_adj_iff.mpr (hA.adj_succ i hu hv)
  · intro i; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact mt e.map_adj_iff.mp (hA.not_adj_add_two i hu hv)

end BuoyPartitionAPI

/-- A simple graph `G : SimpleGraph V` is a **complete buoy** if it admits a complete buoy
partition `A : Fin 5 → Set V`. -/
def IsCompleteBuoy (G : SimpleGraph V) : Prop :=
  ∃ A : Fin 5 → Set V, G.IsCompleteBuoyPartition A

/-- Logical characterization of `SimpleGraph.IsCompleteBuoy`. -/
theorem isCompleteBuoy_iff (G : SimpleGraph V) :
    G.IsCompleteBuoy ↔ ∃ A : Fin 5 → Set V, G.IsCompleteBuoyPartition A := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsCompleteBuoy`. -/
theorem isCompleteBuoy_def (G : SimpleGraph V) :
    G.IsCompleteBuoy = ∃ A : Fin 5 → Set V, G.IsCompleteBuoyPartition A :=
  propext (isCompleteBuoy_iff G)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCompleteBuoy`. -/
theorem Iso.isCompleteBuoy_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCompleteBuoy ↔ H.IsCompleteBuoy :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨fun i ↦ e '' A i, hA.image_iso e⟩,
   fun ⟨B, hB⟩ ↦ ⟨fun i ↦ e.symm '' B i, hB.image_iso e.symm⟩⟩

/-- The `5`-cycle `cycleGraph 5` is a complete buoy (with singleton parts `{i}`). -/
theorem isCompleteBuoy_cycleGraph_five : (cycleGraph 5).IsCompleteBuoy := by
  refine ⟨fun i ↦ {i}, fun i ↦ Set.singleton_nonempty i, ?_, ?_, fun i ↦ ?_, ?_, ?_⟩
  · intro i _ j _ hij; exact Set.disjoint_singleton.mpr hij
  · ext i; simp
  · intro u hu v hv huv; rw [Set.mem_singleton_iff] at hu hv; exact (huv (hu.trans hv.symm)).elim
  · intro i u hu v hv; rw [Set.mem_singleton_iff] at hu hv; rw [hu, hv]
    fin_cases i <;> decide
  · intro i u hu v hv; rw [Set.mem_singleton_iff] at hu hv; rw [hu, hv]
    fin_cases i <;> decide

/-- Any complete buoy graph has a nonempty vertex type. -/
theorem IsCompleteBuoy.nonempty {G : SimpleGraph V} (h : G.IsCompleteBuoy) : Nonempty V := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨v, _⟩ := hA.nonempty 0
  exact ⟨v⟩

/-- Any complete buoy graph has a nontrivial vertex type. -/
theorem IsCompleteBuoy.nontrivial {G : SimpleGraph V} (h : G.IsCompleteBuoy) : Nontrivial V := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨u, hu⟩ := hA.nonempty 0
  obtain ⟨v, hv⟩ := hA.nonempty 1
  exact ⟨⟨u, v, fun heq ↦ Set.disjoint_left.mp (hA.disjoint (by decide)) hu (heq ▸ hv)⟩⟩

/-- Any complete buoy graph is both nonempty and nontrivial. -/
theorem IsCompleteBuoy.nonempty_and_nontrivial {G : SimpleGraph V} (h : G.IsCompleteBuoy) :
    Nonempty V ∧ Nontrivial V := ⟨h.nonempty, h.nontrivial⟩

/-- Any finite complete buoy graph has at least `5` vertices. -/
theorem IsCompleteBuoy.five_le_natCard [Finite V] {G : SimpleGraph V} (h : G.IsCompleteBuoy) :
    5 ≤ Nat.card V := by
  obtain ⟨A, hA⟩ := h
  choose f hf using hA.nonempty
  have hinj : Function.Injective f := fun i j heq ↦ hA.eq_of_mem (hf i) (heq ▸ hf j)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hinj

/-- If `G.induce B` is a complete buoy, then `B` is both nonempty and nontrivial. -/
theorem IsCompleteBuoy.induce_nonempty_and_nontrivial {G : SimpleGraph V} {B : Set V}
    (h : (G.induce B).IsCompleteBuoy) : B.Nonempty ∧ B.Nontrivial := by
  obtain ⟨⟨u⟩, ⟨a, b, hab⟩⟩ := h.nonempty_and_nontrivial
  exact ⟨⟨u.1, u.2⟩, ⟨a.1, a.2, b.1, b.2, fun heq ↦ hab (Subtype.ext heq)⟩⟩

/-- If `G.induce B` is a complete buoy on a finite vertex type, then `5 ≤ B.ncard`. -/
theorem IsCompleteBuoy.five_le_ncard [Finite V] {G : SimpleGraph V} {B : Set V}
    (h : (G.induce B).IsCompleteBuoy) : 5 ≤ B.ncard := by
  simpa only [Set.ncard_def, Nat.card_coe_set_eq] using h.five_le_natCard

private lemma cycleGraph_five_indep_finset_card_le_two :
    ∀ t : Finset (Fin 5), (∀ i ∈ t, ∀ j ∈ t, ¬ (cycleGraph 5).Adj i j) → t.card ≤ 2 := by
  decide

/-- Every finite complete buoy graph has independence number `2`. -/
theorem IsCompleteBuoy.indepNum_eq_two [Finite V] {G : SimpleGraph V} (h : G.IsCompleteBuoy) :
    G.indepNum = 2 := by
  classical
  obtain ⟨A, hA⟩ := h
  apply le_antisymm
  · obtain ⟨s, hs_ind, hs_card⟩ := G.exists_isNIndepSet_indepNum
    let part : V → Fin 5 := fun v ↦ (hA.exists_unique_part v).exists.choose
    have hpart (v : V) : v ∈ A (part v) := (hA.exists_unique_part v).exists.choose_spec
    have hinj : Set.InjOn part (s : Set V) := by
      intro u hu v hv heq
      by_contra hne
      exact hs_ind hu hv hne (hA.isClique (part u) (hpart u) (heq ▸ hpart v) hne)
    let t : Finset (Fin 5) := s.image part
    have ht_ind : ∀ i ∈ t, ∀ j ∈ t, ¬ (cycleGraph 5).Adj i j := by
      rintro i hi j hj hadj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      exact hs_ind hu hv (fun h ↦ hadj.ne (congrArg part h))
        ((hA.adj_iff_of_ne hadj.ne (hpart u) (hpart v)).mpr hadj)
    calc G.indepNum
        = s.card := hs_card.symm
      _ = t.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ 2 := cycleGraph_five_indep_finset_card_le_two t ht_ind
  · obtain ⟨u, hu⟩ := hA.nonempty 0
    obtain ⟨v, hv⟩ := hA.nonempty 2
    have huv : u ≠ v := fun heq ↦
      Set.disjoint_left.mp (hA.disjoint (by decide)) hu (heq ▸ hv)
    have hind : G.IsIndepSet ({u, v} : Finset V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hA.not_adj_add_two 0 hu hv
      · exact fun hba ↦ hA.not_adj_add_two 0 hu hv hba.symm
      · exact (hab rfl).elim
    simpa only [Finset.card_pair huv] using hind.card_le_indepNum

/-- Every vertex of a complete buoy graph belongs to an induced `5`-cycle. -/
theorem IsCompleteBuoy.mem_hasInducedCycle_five {G : SimpleGraph V} (h : G.IsCompleteBuoy)
    (v : V) : ∃ f : cycleGraph 5 ↪g G, v ∈ Set.range f := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨k, hk, _⟩ := hA.exists_unique_part v
  have hA' := hA.shift k
  let r : Fin 5 → V := fun i ↦ if hi : i = 0 then v else (hA'.nonempty i).some
  have hr (i : Fin 5) : r i ∈ A (k + i) := by
    by_cases hi : i = 0
    · subst hi; simp only [r, ↓reduceDIte, add_zero]; exact hk
    · simp only [r, hi, ↓reduceDIte]; exact (hA'.nonempty i).some_mem
  have hinj : Function.Injective r := fun i j heq ↦ hA'.eq_of_mem (hr i) (heq ▸ hr j)
  refine ⟨⟨⟨r, hinj⟩, fun {i j} ↦ ?_⟩, 0, by simp [r]⟩
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact hA'.adj_iff_of_ne hij (hr i) (hr j)

/-- Every vertex `v ∈ B` of an induced complete buoy `G.induce B` belongs to an induced
`5`-cycle whose vertex range lies in `B`. -/
theorem IsCompleteBuoy.mem_hasInducedCycle_five_of_induce {G : SimpleGraph V} {B : Set V}
    (h : (G.induce B).IsCompleteBuoy) {v : V} (hv : v ∈ B) :
    ∃ f : cycleGraph 5 ↪g G, Set.range f ⊆ B ∧ v ∈ Set.range f := by
  obtain ⟨f, i, hfi⟩ := h.mem_hasInducedCycle_five ⟨v, hv⟩
  refine ⟨(Embedding.induce B).comp f, ?_, i, ?_⟩
  · rintro _ ⟨j, rfl⟩; exact (f j).2
  · simp [hfi]

/-- A subset `B : Set V` is a **maximal complete buoy** of `G : SimpleGraph V` if `G.induce B`
is a complete buoy and no strictly larger subset `B' ⊇ B` induces a complete buoy. -/
def IsMaximalCompleteBuoy (G : SimpleGraph V) (B : Set V) : Prop :=
  (G.induce B).IsCompleteBuoy ∧
    ∀ ⦃B' : Set V⦄, B ⊆ B' → (G.induce B').IsCompleteBuoy → B' = B

/-- Logical characterization of `SimpleGraph.IsMaximalCompleteBuoy`. -/
theorem isMaximalCompleteBuoy_iff (G : SimpleGraph V) (B : Set V) :
    G.IsMaximalCompleteBuoy B ↔
      (G.induce B).IsCompleteBuoy ∧
        ∀ ⦃B' : Set V⦄, B ⊆ B' → (G.induce B').IsCompleteBuoy → B' = B := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsMaximalCompleteBuoy`. -/
theorem isMaximalCompleteBuoy_def (G : SimpleGraph V) (B : Set V) :
    G.IsMaximalCompleteBuoy B =
      ((G.induce B).IsCompleteBuoy ∧
        ∀ ⦃B' : Set V⦄, B ⊆ B' → (G.induce B').IsCompleteBuoy → B' = B) :=
  propext (isMaximalCompleteBuoy_iff G B)

/-- Every maximal complete buoy induces a complete buoy. -/
theorem IsMaximalCompleteBuoy.isCompleteBuoy {G : SimpleGraph V} {B : Set V}
    (hB : G.IsMaximalCompleteBuoy B) : (G.induce B).IsCompleteBuoy := hB.1

/-- A maximal complete buoy equals any larger subset inducing a complete buoy. -/
theorem IsMaximalCompleteBuoy.eq_of_subset {G : SimpleGraph V} {B B' : Set V}
    (hB : G.IsMaximalCompleteBuoy B) (hsub : B ⊆ B') (hB' : (G.induce B').IsCompleteBuoy) :
    B' = B := hB.2 hsub hB'

/-- Every maximal complete buoy is nonempty. -/
theorem IsMaximalCompleteBuoy.nonempty {G : SimpleGraph V} {B : Set V}
    (hB : G.IsMaximalCompleteBuoy B) : B.Nonempty :=
  hB.isCompleteBuoy.induce_nonempty_and_nontrivial.1

/-- Every maximal complete buoy is nontrivial. -/
theorem IsMaximalCompleteBuoy.nontrivial {G : SimpleGraph V} {B : Set V}
    (hB : G.IsMaximalCompleteBuoy B) : B.Nontrivial :=
  hB.isCompleteBuoy.induce_nonempty_and_nontrivial.2

/-- Every maximal complete buoy in a finite graph has at least `5` vertices. -/
theorem IsMaximalCompleteBuoy.five_le_ncard [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsMaximalCompleteBuoy B) : 5 ≤ B.ncard :=
  hB.isCompleteBuoy.five_le_ncard

private def isoInduceImage {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.induce S ≃g H.induce (e '' S) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {_ _} := e.map_adj_iff

/-- Graph isomorphisms preserve and reflect maximal complete buoys under direct image. -/
theorem Iso.isMaximalCompleteBuoy_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {B : Set V} : H.IsMaximalCompleteBuoy (e '' B) ↔ G.IsMaximalCompleteBuoy B := by
  refine ⟨fun ⟨hC, hmax⟩ ↦ ⟨(isoInduceImage e B).isCompleteBuoy_iff.mpr hC, fun B' hsub hB' ↦ ?_⟩,
    fun ⟨hC, hmax⟩ ↦ ⟨(isoInduceImage e B).isCompleteBuoy_iff.mp hC, fun B' hsub hB' ↦ ?_⟩⟩
  · exact Set.image_injective.mpr e.injective
      (hmax (Set.image_mono hsub) ((isoInduceImage e B').isCompleteBuoy_iff.mp hB'))
  · have hpre : e.symm '' B' = B := hmax
      (fun v hv ↦ ⟨e v, hsub ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩)
      ((isoInduceImage e.symm B').isCompleteBuoy_iff.mp hB')
    simpa only [Set.image_image, e.apply_symm_apply, Set.image_id'] using congrArg (e '' ·) hpre

/-! ### 2. `(P₅, C₄)`-Free Graphs: API, Tuple Characterizations, and Witnesses -/

/-- A simple graph `G` is **`(P₅, C₄)`-free** if it contains neither `pathGraph 5` nor
`cycleGraph 4` as an induced subgraph. -/
def IsP5C4Free (G : SimpleGraph V) : Prop :=
  G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree (cycleGraph 4)

/-- Logical characterization of `SimpleGraph.IsP5C4Free`. -/
@[simp, grind =] theorem isP5C4Free_iff (G : SimpleGraph V) :
    G.IsP5C4Free ↔
      G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree (cycleGraph 4) := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsP5C4Free`. -/
theorem isP5C4Free_def (G : SimpleGraph V) :
    G.IsP5C4Free =
      (G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree (cycleGraph 4)) :=
  propext (isP5C4Free_iff G)

/-- A `(P₅, C₄)`-free graph is `P₅`-free. -/
theorem IsP5C4Free.isInducedSubgraphFree_pathGraph {G : SimpleGraph V} (h : G.IsP5C4Free) :
    G.IsInducedSubgraphFree (pathGraph 5) := h.1

/-- A `(P₅, C₄)`-free graph is `C₄`-free. -/
theorem IsP5C4Free.isInducedSubgraphFree_cycleGraph {G : SimpleGraph V} (h : G.IsP5C4Free) :
    G.IsInducedSubgraphFree (cycleGraph 4) := h.2

/-- Pulling back along an induced graph embedding preserves `(P₅, C₄)`-freeness. -/
theorem IsP5C4Free.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.IsP5C4Free) (f : G ↪g H) : G.IsP5C4Free :=
  ⟨hH.1.of_embedding f, hH.2.of_embedding f⟩

/-- Graph isomorphisms preserve and reflect `(P₅, C₄)`-freeness. -/
theorem Iso.isP5C4Free_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsP5C4Free ↔ H.IsP5C4Free :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Every induced subgraph of a `(P₅, C₄)`-free graph is `(P₅, C₄)`-free. -/
theorem IsP5C4Free.induce {G : SimpleGraph V} (h : G.IsP5C4Free) (S : Set V) :
    (G.induce S).IsP5C4Free := h.of_embedding (Embedding.induce S)

private lemma twin_free_pathGraph_five :
    ∀ i j : Fin 5, (∀ k : Fin 5, (pathGraph 5).Adj i k ↔ (pathGraph 5).Adj j k) → i = j := by
  decide

/-- A simple graph has an induced `4`-cycle iff there exist vertices `v₀ ~ v₁ ~ v₂ ~ v₃ ~ v₀`
with opposite vertices distinct (`v₀ ≠ v₂`, `v₁ ≠ v₃`) and non-adjacent. -/
private lemma hasInducedCycle_four_iff (G : SimpleGraph V) :
    G.HasInducedCycle 4 ↔
      ∃ v₀ v₁ v₂ v₃ : V,
        v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀ ∧
        ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₁ v₃ := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f 3,
    f.injective.ne (by decide), f.injective.ne (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩, ?_⟩
  rintro ⟨v₀, v₁, v₂, v₃, hn02_ne, hn13_ne, h01, h12, h23, h30, hn02, hn13⟩
  have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
  have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
  let f : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    · rfl
    · exact (G.ne_of_adj h01 hij).elim
    · exact (hn02_ne hij).elim
    · exact (G.ne_of_adj h30 hij.symm).elim
    · exact (G.ne_of_adj h01 hij.symm).elim
    · rfl
    · exact (G.ne_of_adj h12 hij).elim
    · exact (hn13_ne hij).elim
    · exact (hn02_ne hij.symm).elim
    · exact (G.ne_of_adj h12 hij.symm).elim
    · rfl
    · exact (G.ne_of_adj h23 hij).elim
    · exact (G.ne_of_adj h30 hij).elim
    · exact (hn13_ne hij.symm).elim
    · exact (G.ne_of_adj h23 hij.symm).elim
    · rfl
  refine ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp only [f] <;>
    first
    | exact iff_of_false (SimpleGraph.irrefl _) (by decide)
    | exact iff_of_true h01 (by decide) | exact iff_of_true h01.symm (by decide)
    | exact iff_of_true h12 (by decide) | exact iff_of_true h12.symm (by decide)
    | exact iff_of_true h23 (by decide) | exact iff_of_true h23.symm (by decide)
    | exact iff_of_true h30 (by decide) | exact iff_of_true h30.symm (by decide)
    | exact iff_of_false hn02 (by decide) | exact iff_of_false hn20 (by decide)
    | exact iff_of_false hn13 (by decide) | exact iff_of_false hn31 (by decide)

/-- A simple graph contains `pathGraph 5` as an induced subgraph iff there exist five vertices
`v₀ ~ v₁ ~ v₂ ~ v₃ ~ v₄` with no chords (distinctness is automatic from twin-freeness). -/
theorem nonempty_embedding_pathGraph_five_iff (G : SimpleGraph V) :
    Nonempty (pathGraph 5 ↪g G) ↔
      ∃ v₀ v₁ v₂ v₃ v₄ : V,
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧
        ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₀ v₄ ∧
        ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₁ v₄ ∧ ¬ G.Adj v₂ v₄ := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f 3, f 4,
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩, ?_⟩
  rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, hn02, hn03, hn04, hn13, hn14, hn24⟩
  have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
  have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
  have hn40 : ¬ G.Adj v₄ v₀ := fun h ↦ hn04 h.symm
  have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
  have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
  have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
  let f : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hadj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ (pathGraph 5).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [f] <;>
      first
      | exact iff_of_false (SimpleGraph.irrefl _) (by decide)
      | exact iff_of_true h01 (by decide) | exact iff_of_true h01.symm (by decide)
      | exact iff_of_true h12 (by decide) | exact iff_of_true h12.symm (by decide)
      | exact iff_of_true h23 (by decide) | exact iff_of_true h23.symm (by decide)
      | exact iff_of_true h34 (by decide) | exact iff_of_true h34.symm (by decide)
      | exact iff_of_false hn02 (by decide) | exact iff_of_false hn20 (by decide)
      | exact iff_of_false hn03 (by decide) | exact iff_of_false hn30 (by decide)
      | exact iff_of_false hn04 (by decide) | exact iff_of_false hn40 (by decide)
      | exact iff_of_false hn13 (by decide) | exact iff_of_false hn31 (by decide)
      | exact iff_of_false hn14 (by decide) | exact iff_of_false hn41 (by decide)
      | exact iff_of_false hn24 (by decide) | exact iff_of_false hn42 (by decide)
  exact ⟨⟨⟨f, fun i j hij ↦ twin_free_pathGraph_five i j fun k ↦ by
    rw [← hadj i k, ← hadj j k, hij]⟩, hadj _ _⟩⟩

/-- A `(P₅, C₄)`-free graph contains no induced `4`-cycle tuple. -/
theorem IsP5C4Free.not_c4 {G : SimpleGraph V} (h : G.IsP5C4Free) {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀) (hn02 : ¬ G.Adj v₀ v₂) (hn13 : ¬ G.Adj v₁ v₃) :
    False :=
  ((isInducedSubgraphFree_iff G (cycleGraph 4)).mp h.2).false
    ((hasInducedCycle_four_iff G).mpr
      ⟨v₀, v₁, v₂, v₃, hne02, hne13, h01, h12, h23, h30, hn02, hn13⟩).some

/-- A `(P₅, C₄)`-free graph contains no induced `P₅` tuple. -/
theorem IsP5C4Free.not_p5 {G : SimpleGraph V} (h : G.IsP5C4Free) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) : False :=
  ((isInducedSubgraphFree_iff G (pathGraph 5)).mp h.1).false
    ((nonempty_embedding_pathGraph_five_iff G).mpr
      ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, hn02, hn03, hn04, hn13, hn14, hn24⟩).some

/-- Positive witness: `cycleGraph 5` is `(P₅, C₄)`-free. -/
theorem isP5C4Free_cycleGraph_five : (cycleGraph 5).IsP5C4Free := by
  refine ⟨(isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩,
    (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  · have hsurj : Function.Surjective f := Finite.surjective_of_injective f.injective
    have h4 : ∀ i : Fin 5, (cycleGraph 5).Adj (f 0) i → i = f 1 := by
      intro i hi
      obtain ⟨k, rfl⟩ := hsurj i
      have hk : (pathGraph 5).Adj 0 k := f.map_adj_iff.mp hi
      have hk1 : k = 1 := by revert hk; fin_cases k <;> decide
      subst hk1; rfl
    have hadj_p : (cycleGraph 5).Adj (f 0) (f 0 + 1) := by
      rw [cycleGraph_adj']; right; simp
    have hadj_m : (cycleGraph 5).Adj (f 0) (f 0 - 1) := by
      rw [cycleGraph_adj']; left; simp
    have heq : f 0 + 1 = f 0 - 1 := (h4 _ hadj_p).trans (h4 _ hadj_m).symm
    have h2 : (2 : Fin 5) = 0 := by
      calc (2 : Fin 5) = (f 0 + 1) - (f 0 - 1) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    exact absurd h2 (by decide)
  · have hadj : ∀ i : Fin 5, (cycleGraph 5).Adj (f 0) i → i = f 0 + 1 ∨ i = f 0 - 1 := by
      intro i hi
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hi with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (eq_sub_of_add_eq h.symm)
    have h1 := hadj (f 1) (f.map_adj_iff.mpr (by decide))
    have h3' := hadj (f 3) (f.map_adj_iff.mpr (by decide))
    have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
    have h21 : (cycleGraph 5).Adj (f 2) (f 1) := f.map_adj_iff.mpr (by decide)
    have h23 : (cycleGraph 5).Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide)
    have h20 : f 2 ≠ f 0 := f.injective.ne (by decide)
    have key (a : Fin 5) (ha1 : (cycleGraph 5).Adj a (f 0 + 1))
        (ha2 : (cycleGraph 5).Adj a (f 0 - 1)) (hne : a ≠ f 0) : False := by
      have ha' := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha1
      have hb' := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha2
      revert hne ha' hb'
      generalize f 0 = x
      fin_cases x <;> fin_cases a <;> decide
    rcases h1 with h1eq | h1eq <;> rcases h3' with h3eq | h3eq
    · exact h13 (h1eq.trans h3eq.symm)
    · rw [h1eq] at h21; rw [h3eq] at h23; exact key (f 2) h21 h23 h20
    · rw [h1eq] at h21; rw [h3eq] at h23; exact key (f 2) h23 h21 h20
    · exact h13 (h1eq.trans h3eq.symm)

/-- Negative witness: `pathGraph 5` is not `(P₅, C₄)`-free. -/
theorem not_isP5C4Free_pathGraph_five : ¬ (pathGraph 5).IsP5C4Free :=
  fun h ↦ ((isInducedSubgraphFree_iff _ _).mp h.1).false Embedding.refl

/-- Negative witness: `cycleGraph 4` is not `(P₅, C₄)`-free. -/
theorem not_isP5C4Free_cycleGraph_four : ¬ (cycleGraph 4).IsP5C4Free :=
  fun h ↦ ((isInducedSubgraphFree_iff _ _).mp h.2).false Embedding.refl

/-- Every complete buoy graph is `(P₅, C₄)`-free. -/
theorem IsCompleteBuoy.isP5C4Free {G : SimpleGraph V} (h : G.IsCompleteBuoy) :
    G.IsP5C4Free := by
  obtain ⟨A, hA⟩ := h
  let part : V → Fin 5 := fun v ↦ (hA.exists_unique_part v).exists.choose
  have hpart (v : V) : v ∈ A (part v) := (hA.exists_unique_part v).exists.choose_spec
  refine ⟨(isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩,
    (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  · have hstep_aux : ∀ a b c : Fin 5, (pathGraph 5).Adj b c → ¬ (pathGraph 5).Adj a c →
        a ≠ c → part (f a) = part (f b) → False := by
      intro a b c hbc hnac hac heq
      have hx : f c ∉ A (part (f a)) := fun hmem ↦
        (f.map_adj_iff.not.mpr hnac) (hA.isClique _ (hpart _) hmem (f.injective.ne hac))
      have hfb : f b ∈ A (part (f a)) := by rw [heq]; exact hpart (f b)
      exact (f.map_adj_iff.not.mpr hnac)
        (((hA.isModule (part (f a)) hx (hpart (f a)) hfb).mpr (f.map_adj_iff.mpr hbc.symm)).symm)
    have hinj : Function.Injective (fun i : Fin 5 ↦ part (f i)) := by
      intro i j heq; dsimp only at heq
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · have hpij : (pathGraph 5).Adj i j := f.map_adj_iff.mp
          (hA.isClique (part (f i)) (hpart (f i)) (by rw [heq]; exact hpart (f j))
            (f.injective.ne hij))
        have htri : ∀ a b : Fin 5, (pathGraph 5).Adj a b → ∃ c : Fin 5,
            ((pathGraph 5).Adj a c ∧ ¬ (pathGraph 5).Adj b c ∧ b ≠ c) ∨
            ((pathGraph 5).Adj b c ∧ ¬ (pathGraph 5).Adj a c ∧ a ≠ c) := by
          intro a b hab; revert hab; fin_cases a <;> fin_cases b <;> decide
        obtain ⟨c, ⟨hac, hnbc, hbc⟩ | ⟨hbc, hnac, hac⟩⟩ := htri i j hpij
        · exact False.elim (hstep_aux j i c hac hnbc hbc heq.symm)
        · exact False.elim (hstep_aux i j c hbc hnac hac heq)
    let g : pathGraph 5 ↪g cycleGraph 5 :=
      ⟨⟨fun i ↦ part (f i), hinj⟩, fun {i j} ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact (hA.adj_iff_of_ne (hinj.ne hij) (hpart (f i)) (hpart (f j))).symm.trans
            f.map_adj_iff⟩
    exact ((isInducedSubgraphFree_iff _ _).mp isP5C4Free_cycleGraph_five.1).false g
  · have hinj : Function.Injective (fun i : Fin 4 ↦ part (f i)) := by
      intro i j heq; dsimp only at heq
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · have hadj : (cycleGraph 4).Adj i j := f.map_adj_iff.mp
          (hA.isClique (part (f i)) (hpart (f i)) (by rw [heq]; exact hpart (f j))
            (f.injective.ne hij))
        have hc : ∃ c : Fin 4, i ≠ c ∧ (cycleGraph 4).Adj j c ∧ ¬ (cycleGraph 4).Adj i c := by
          revert hadj; fin_cases i <;> fin_cases j <;> decide
        obtain ⟨c, hic, hjc, hnic⟩ := hc
        have hc_not : f c ∉ A (part (f i)) := fun hcA ↦
          (f.map_adj_iff.not.mpr hnic) (hA.isClique _ (hpart (f i)) hcA (f.injective.ne hic))
        have hfj : f j ∈ A (part (f i)) := by rw [heq]; exact hpart (f j)
        exact False.elim ((f.map_adj_iff.not.mpr hnic)
          (((hA.isModule (part (f i)) hc_not (hpart (f i)) hfj).mpr
            (f.map_adj_iff.mpr hjc.symm)).symm))
    let g : cycleGraph 4 ↪g cycleGraph 5 :=
      ⟨⟨fun i ↦ part (f i), hinj⟩, fun {i j} ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact (hA.adj_iff_of_ne (hinj.ne hij) (hpart (f i)) (hpart (f j))).symm.trans
            f.map_adj_iff⟩
    exact ((isInducedSubgraphFree_iff _ _).mp isP5C4Free_cycleGraph_five.2).false g

/-! ### 3. External Neighborhoods and Structure of Maximal Complete Buoys -/

private lemma bool_fin5_trichotomy : ∀ b0 b1 b2 b3 b4 : Bool,
    let p : Fin 5 → Bool := fun i ↦ if i = 0 then b0 else if i = 1 then b1
      else if i = 2 then b2 else if i = 3 then b3 else b4
    (∀ i, p i = false) ∨
    (∃ i : Fin 5, ∀ j : Fin 5, p j = decide (j = i - 1 ∨ j = i ∨ j = i + 1)) ∨
    (∀ i, p i = true) ∨
    (∃ i : Fin 5, p i = true ∧ p (i + 1) = false ∧ p (i + 2) = true) ∨
    (∃ i : Fin 5, p i = true ∧ p (i + 1) = false ∧ p (i + 2) = false ∧ p (i + 3) = false) := by
  intro b0 b1 b2 b3 b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma cycleGraph_five_not_adj_add_two (i : Fin 5) :
    ¬ (cycleGraph 5).Adj i (i + 2) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_not_adj_add_three (i : Fin 5) :
    ¬ (cycleGraph 5).Adj i (i + 3) := by
  fin_cases i <;> decide

/-- In a `(P₅, C₄)`-free graph, any vertex `x` outside an induced `5`-cycle `f` is adjacent
to `0`, `3` consecutive, or all `5` vertices of `f`. -/
theorem IsP5C4Free.adj_cycleGraph_five_trichotomy {G : SimpleGraph V} (hG : G.IsP5C4Free)
    (f : cycleGraph 5 ↪g G) {x : V} (hx : x ∉ Set.range f) :
    (∀ i : Fin 5, ¬ G.Adj x (f i)) ∨
    (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (f j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1) ∨
    (∀ i : Fin 5, G.Adj x (f i)) := by
  classical
  let p : Fin 5 → Bool := fun i ↦ decide (G.Adj x (f i))
  have hp : ∀ i : Fin 5, p i = true ↔ G.Adj x (f i) := fun i ↦ decide_eq_true_iff
  have hpF : ∀ i : Fin 5, p i = false ↔ ¬ G.Adj x (f i) := fun i ↦ decide_eq_false_iff_not
  have hpeq : ∀ i : Fin 5, (if i = 0 then p 0 else if i = 1 then p 1
      else if i = 2 then p 2 else if i = 3 then p 3 else p 4) = p i := by
    intro i; fin_cases i <;> rfl
  have hcases := bool_fin5_trichotomy (p 0) (p 1) (p 2) (p 3) (p 4)
  dsimp only at hcases
  simp only [hpeq] at hcases
  rcases hcases with h0 | ⟨i, hi⟩ | h5 | ⟨i, h0, h1, h2⟩ | ⟨i, h0, h1, h2, h3⟩
  · exact Or.inl fun i ↦ (hpF i).mp (h0 i)
  · refine Or.inr (Or.inl ⟨i, fun j ↦ ?_⟩)
    rw [← hp j, hi j, decide_eq_true_eq]
  · exact Or.inr (Or.inr fun i ↦ (hp i).mp (h5 i))
  · exfalso
    have hnxf : x ≠ f (i + 1) := fun heq ↦ hx ⟨i + 1, heq.symm⟩
    have hne : f i ≠ f (i + 2) := f.injective.ne (by fin_cases i <;> decide)
    have hadj01 : G.Adj (f i) (f (i + 1)) :=
      f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by decide) i)
    have hadj12 : G.Adj (f (i + 1)) (f (i + 2)) := by
      rw [show i + 2 = (i + 1) + 1 by abel]
      exact f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by decide) (i + 1))
    exact hG.not_c4 hnxf hne ((hp i).mp h0) hadj01 hadj12 ((hp (i + 2)).mp h2).symm
      ((hpF (i + 1)).mp h1) (mt f.map_adj_iff.mp (cycleGraph_five_not_adj_add_two i))
  · exfalso
    have hadj01 : G.Adj (f i) (f (i + 1)) :=
      f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by decide) i)
    have hadj12 : G.Adj (f (i + 1)) (f (i + 2)) := by
      rw [show i + 2 = (i + 1) + 1 by abel]
      exact f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by decide) (i + 1))
    have hadj23 : G.Adj (f (i + 2)) (f (i + 3)) := by
      rw [show i + 3 = (i + 2) + 1 by abel]
      exact f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by decide) (i + 2))
    have hn02 : ¬ G.Adj (f i) (f (i + 2)) :=
      mt f.map_adj_iff.mp (cycleGraph_five_not_adj_add_two i)
    have hn03 : ¬ G.Adj (f i) (f (i + 3)) :=
      mt f.map_adj_iff.mp (cycleGraph_five_not_adj_add_three i)
    have hn13 : ¬ G.Adj (f (i + 1)) (f (i + 3)) := by
      rw [show i + 3 = (i + 1) + 2 by abel]
      exact mt f.map_adj_iff.mp (cycleGraph_five_not_adj_add_two (i + 1))
    exact hG.not_p5 ((hp i).mp h0) hadj01 hadj12 hadj23
      ((hpF (i + 1)).mp h1) ((hpF (i + 2)).mp h2) ((hpF (i + 3)).mp h3)
      hn02 hn03 hn13

/-- In a `(P₅, C₄)`-free graph, every external vertex `x ∉ B` is uniform on each part of a
complete buoy `B`, and is adjacent to none of `B`, three consecutive parts of `B`, or all
of `B`. -/
theorem IsP5C4Free.completeBuoy_ext_adj_trichotomy {G : SimpleGraph V} (hG : G.IsP5C4Free)
    {B : Set V} {A : Fin 5 → Set B} (hA : (G.induce B).IsCompleteBuoyPartition A)
    {x : V} (hx : x ∉ B) :
    (∀ b ∈ B, ¬ G.Adj x b) ∨
    (∃ i : Fin 5, ∀ j : Fin 5, ∀ b : B, b ∈ A j →
      (G.Adj x b.1 ↔ j = i - 1 ∨ j = i ∨ j = i + 1)) ∨
    (∀ b ∈ B, G.Adj x b) := by
  have hunif : ∀ i : Fin 5, (∀ u : B, u ∈ A i → G.Adj x u.1) ∨
      (∀ u : B, u ∈ A i → ¬ G.Adj x u.1) := by
    intro i
    by_contra hmixed
    push Not at hmixed
    obtain ⟨⟨v, hv, hnxv⟩, ⟨u, hu, hxu⟩⟩ := hmixed
    have hA' := hA.shift i
    obtain ⟨w1, hw1⟩ := hA'.nonempty 1
    obtain ⟨w2, hw2⟩ := hA'.nonempty 2
    obtain ⟨w3, hw3⟩ := hA'.nonempty 3
    obtain ⟨w4, hw4⟩ := hA'.nonempty 4
    let r : Fin 5 → B | 0 => u | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4
    have hr (k : Fin 5) : r k ∈ A (i + k) := by
      fin_cases k <;> simp only [r]
      · simpa using hu
      · exact hw1
      · exact hw2
      · exact hw3
      · exact hw4
    have hinj : Function.Injective r := fun a b heq ↦ hA'.eq_of_mem (hr a) (heq ▸ hr b)
    let fB : cycleGraph 5 ↪g G.induce B :=
      ⟨⟨r, hinj⟩, fun {a b} ↦ by
        rcases eq_or_ne a b with rfl | hab
        · simp
        · exact hA'.adj_iff_of_ne hab (hr a) (hr b)⟩
    let f : cycleGraph 5 ↪g G := (Embedding.induce B).comp fB
    have hxf : x ∉ Set.range f := by rintro ⟨k, hk⟩; exact hx (hk ▸ (fB k).2)
    have h0 : G.Adj x (f 0) := by simpa [f, fB, r] using hxu
    have adj_part {a b : Fin 5} (hab : (cycleGraph 5).Adj a b) (pa : B) (ha : pa ∈ A (i + a))
        (pb : B) (hb : pb ∈ A (i + b)) : G.Adj pa.1 pb.1 :=
      (hA'.adj_iff_of_ne hab.ne ha hb).mpr hab
    have nadj_part {a b : Fin 5} (hne : a ≠ b) (hnab : ¬ (cycleGraph 5).Adj a b)
        (pa : B) (ha : pa ∈ A (i + a)) (pb : B) (hb : pb ∈ A (i + b)) : ¬ G.Adj pa.1 pb.1 :=
      mt (hA'.adj_iff_of_ne hne ha hb).mp hnab
    have hv0 : v ∈ A (i + 0) := by simpa only [add_zero] using hv
    have hxv : x ≠ v.1 := fun h ↦ hx (h ▸ v.2)
    have hw41 : w4.1 ≠ w1.1 := fun h ↦
      Set.disjoint_left.mp (hA'.disjoint (by decide)) hw4
        ((show w4 = w1 from Subtype.ext h) ▸ hw1)
    rcases hG.adj_cycleGraph_five_trichotomy f hxf with hnone | ⟨k, hk⟩ | hall
    · exact hnone 0 h0
    · have hk0 : (0 : Fin 5) = k - 1 ∨ (0 : Fin 5) = k ∨ (0 : Fin 5) = k + 1 := (hk 0).mp h0
      rcases hk0 with hk1 | hk0 | hk4
      · have hk_eq : k = 1 := by revert hk1; fin_cases k <;> decide
        subst hk_eq
        exact hG.not_p5 ((hk 2).mpr (Or.inr (Or.inr rfl)))
          (adj_part (by decide) w2 hw2 w3 hw3) (adj_part (by decide) w3 hw3 w4 hw4)
          (adj_part (by decide) w4 hw4 v hv0)
          (mt (hk 3).mp (by decide)) (mt (hk 4).mp (by decide)) hnxv
          (nadj_part (by decide) (by decide) w2 hw2 w4 hw4)
          (nadj_part (by decide) (by decide) w2 hw2 v hv0)
          (nadj_part (by decide) (by decide) w3 hw3 v hv0)
      · subst hk0
        exact hG.not_c4 hxv hw41
          ((hk 4).mpr (Or.inl rfl)) (adj_part (by decide) w4 hw4 v hv0)
          (adj_part (by decide) v hv0 w1 hw1) ((hk 1).mpr (Or.inr (Or.inr rfl))).symm
          hnxv (nadj_part (by decide) (by decide) w4 hw4 w1 hw1)
      · have hk_eq : k = 4 := by revert hk4; fin_cases k <;> decide
        subst hk_eq
        exact hG.not_p5 ((hk 3).mpr (Or.inl rfl))
          (adj_part (by decide) w3 hw3 w2 hw2) (adj_part (by decide) w2 hw2 w1 hw1)
          (adj_part (by decide) w1 hw1 v hv0)
          (mt (hk 2).mp (by decide)) (mt (hk 1).mp (by decide)) hnxv
          (nadj_part (by decide) (by decide) w3 hw3 w1 hw1)
          (nadj_part (by decide) (by decide) w3 hw3 v hv0)
          (nadj_part (by decide) (by decide) w2 hw2 v hv0)
    · exact hG.not_c4 hxv hw41
        (hall 4) (adj_part (by decide) w4 hw4 v hv0) (adj_part (by decide) v hv0 w1 hw1)
        (hall 1).symm hnxv (nadj_part (by decide) (by decide) w4 hw4 w1 hw1)
  choose rep hrep using hA.nonempty
  have hinj : Function.Injective rep := fun i j heq ↦ hA.eq_of_mem (hrep i) (heq ▸ hrep j)
  let fB : cycleGraph 5 ↪g G.induce B :=
    ⟨⟨rep, hinj⟩, fun {i j} ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · exact hA.adj_iff_of_ne hij (hrep i) (hrep j)⟩
  let f : cycleGraph 5 ↪g G := (Embedding.induce B).comp fB
  have hxf : x ∉ Set.range f := by rintro ⟨k, hk⟩; exact hx (hk ▸ (fB k).2)
  have huni_adj : ∀ j : Fin 5, ∀ b : B, b ∈ A j → (G.Adj x b.1 ↔ G.Adj x (f j)) := by
    intro j b hb
    rcases hunif j with hpos | hneg
    · exact iff_of_true (hpos b hb) (hpos (rep j) (hrep j))
    · exact iff_of_false (hneg b hb) (hneg (rep j) (hrep j))
  rcases hG.adj_cycleGraph_five_trichotomy f hxf with h0 | ⟨i, hi⟩ | h5
  · refine Or.inl fun b hb ↦ ?_
    obtain ⟨j, hj, _⟩ := hA.exists_unique_part ⟨b, hb⟩
    exact (huni_adj j ⟨b, hb⟩ hj).not.mpr (h0 j)
  · refine Or.inr (Or.inl ⟨i, fun j b hb ↦ ?_⟩)
    rw [huni_adj j b hb, hi j]
  · refine Or.inr (Or.inr fun b hb ↦ ?_)
    obtain ⟨j, hj, _⟩ := hA.exists_unique_part ⟨b, hb⟩
    exact (huni_adj j ⟨b, hb⟩ hj).mpr (h5 j)

/-- Every maximal complete buoy `B` in a `(P₅, C₄)`-free graph is a module (`G.IsModule B`). -/
theorem IsP5C4Free.isModule_of_isMaximalCompleteBuoy {G : SimpleGraph V} (hG : G.IsP5C4Free)
    {B : Set V} (hB : G.IsMaximalCompleteBuoy B) : G.IsModule B := by
  rw [isModule_iff_forall_or_forall_not]
  intro x hx
  obtain ⟨A, hA⟩ := hB.isCompleteBuoy
  rcases hG.completeBuoy_ext_adj_trichotomy hA hx with hnone | ⟨i₀, hi₀⟩ | hall
  · exact Or.inr hnone
  · exfalso
    let B' : Set V := insert x B
    let A' : Fin 5 → Set B' := fun j ↦
      {y : B' | (∃ hy : y.1 ∈ B, (⟨y.1, hy⟩ : B) ∈ A j) ∨ (j = i₀ ∧ y.1 = x)}
    have hB'_buoy : (G.induce B').IsCompleteBuoy := by
      refine ⟨A', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; obtain ⟨z, hz⟩ := hA.nonempty j
        exact ⟨⟨z.1, Or.inr z.2⟩, Or.inl ⟨z.2, hz⟩⟩
      · intro j _ k _ hjk
        refine Set.disjoint_left.mpr fun y ↦ ?_
        rintro (⟨hyB, hyAj⟩ | ⟨hj, hyx⟩) (⟨hyB', hyAk⟩ | ⟨hk, hyx'⟩)
        · exact hjk (hA.eq_of_mem hyAj hyAk)
        · exact hx (hyx' ▸ hyB)
        · exact hx (hyx ▸ hyB')
        · exact hjk (hj.trans hk.symm)
      · ext ⟨y, rfl | hyB⟩
        · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨i₀, Or.inr ⟨rfl, rfl⟩⟩
        · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          obtain ⟨j, hj, _⟩ := hA.exists_unique_part ⟨y, hyB⟩
          exact ⟨j, Or.inl ⟨hyB, hj⟩⟩
      · intro j y1 hy1 y2 hy2 hy12
        rcases hy1 with ⟨hy1B, hy1A⟩ | ⟨hj1, hy1x⟩
        · rcases hy2 with ⟨hy2B, hy2A⟩ | ⟨hj2, hy2x⟩
          · exact hA.isClique j hy1A hy2A (fun h ↦ hy12 (Subtype.ext (Subtype.mk.inj h)))
          · change G.Adj y1.1 y2.1; rw [hy2x]
            exact ((hi₀ j ⟨y1.1, hy1B⟩ hy1A).mpr (Or.inr (Or.inl hj2))).symm
        · rcases hy2 with ⟨hy2B, hy2A⟩ | ⟨_, hy2x⟩
          · change G.Adj y1.1 y2.1; rw [hy1x]
            exact (hi₀ j ⟨y2.1, hy2B⟩ hy2A).mpr (Or.inr (Or.inl hj1))
          · exact (hy12 (Subtype.ext (hy1x.trans hy2x.symm))).elim
      · intro j u hu v hv
        rcases hu with ⟨huB, huA⟩ | ⟨rfl, hux⟩
        · rcases hv with ⟨hvB, hvA⟩ | ⟨hj1, hvx⟩
          · exact hA.adj_succ j huA hvA
          · change G.Adj u.1 v.1; rw [hvx]
            exact ((hi₀ j ⟨u.1, huB⟩ huA).mpr (Or.inl (eq_sub_of_add_eq hj1))).symm
        · rcases hv with ⟨hvB, hvA⟩ | ⟨hji, _⟩
          · change G.Adj u.1 v.1; rw [hux]
            exact (hi₀ (j + 1) ⟨v.1, hvB⟩ hvA).mpr (Or.inr (Or.inr rfl))
          · exact absurd hji (by fin_cases j <;> decide)
      · intro j u hu v hv
        rcases hu with ⟨huB, huA⟩ | ⟨rfl, hux⟩
        · rcases hv with ⟨hvB, hvA⟩ | ⟨hj2, hvx⟩
          · exact hA.not_adj_add_two j huA hvA
          · have hnot : ¬ (j = i₀ - 1 ∨ j = i₀ ∨ j = i₀ + 1) := by
              have hji : j = i₀ - 2 := eq_sub_of_add_eq hj2
              rw [hji]; fin_cases i₀ <;> decide
            change ¬ G.Adj u.1 v.1; rw [hvx]
            exact fun hadj ↦ hnot ((hi₀ j ⟨u.1, huB⟩ huA).mp hadj.symm)
        · rcases hv with ⟨hvB, hvA⟩ | ⟨hji, _⟩
          · have hnot : ¬ (j + 2 = j - 1 ∨ j + 2 = j ∨ j + 2 = j + 1) := by
              fin_cases j <;> decide
            change ¬ G.Adj u.1 v.1; rw [hux]
            exact fun hadj ↦ hnot ((hi₀ (j + 2) ⟨v.1, hvB⟩ hvA).mp hadj)
          · exact absurd hji (by fin_cases j <;> decide)
    have heq := hB.eq_of_subset (Set.subset_insert x B) hB'_buoy
    exact hx (heq ▸ Set.mem_insert x B)
  · exact Or.inl hall

/-- For any maximal complete buoy `B` in a `(P₅, C₄)`-free graph, a vertex `u` belongs to the
exterior open neighborhood `G.setNeighborSet B \ B` iff `u ∉ B` and `u` is adjacent to every
vertex of `B`. -/
theorem IsP5C4Free.mem_extNeighborSet_iff_forall_adj {G : SimpleGraph V} (hG : G.IsP5C4Free)
    {B : Set V} (hB : G.IsMaximalCompleteBuoy B) {u : V} :
    u ∈ G.setNeighborSet B \ B ↔ u ∉ B ∧ ∀ b ∈ B, G.Adj u b := by
  have hmod := hG.isModule_of_isMaximalCompleteBuoy hB
  refine ⟨fun ⟨huN, huB⟩ ↦ ⟨huB, fun b hb ↦ ?_⟩, fun ⟨huB, hall⟩ ↦ ?_⟩
  · obtain ⟨b₀, hb₀, hadj⟩ := (G.mem_setNeighborSet B u).mp huN
    exact (hmod.adj_iff huB hb₀ hb).mp hadj.symm
  · obtain ⟨b₀, hb₀⟩ := hB.nonempty
    exact ⟨(G.mem_setNeighborSet B u).mpr ⟨b₀, hb₀, (hall b₀ hb₀).symm⟩, huB⟩

/-- In a `(P₅, C₄)`-free graph, the exterior open neighborhood `G.setNeighborSet B \ B` of
any maximal complete buoy `B` is a clique in `G`. -/
theorem IsP5C4Free.isClique_extNeighborSet_of_isMaximalCompleteBuoy {G : SimpleGraph V}
    (hG : G.IsP5C4Free) {B : Set V} (hB : G.IsMaximalCompleteBuoy B) :
    G.IsClique (G.setNeighborSet B \ B) := by
  intro u hu v hv huv
  obtain ⟨_, hall_u⟩ := (hG.mem_extNeighborSet_iff_forall_adj hB).mp hu
  obtain ⟨_, hall_v⟩ := (hG.mem_extNeighborSet_iff_forall_adj hB).mp hv
  obtain ⟨A, hA⟩ := hB.isCompleteBuoy
  obtain ⟨b₀, hb₀⟩ := hA.nonempty 0
  obtain ⟨b₂, hb₂⟩ := hA.nonempty 2
  have hb02 : b₀.1 ≠ b₂.1 := fun h ↦
    Set.disjoint_left.mp (hA.disjoint (by decide)) hb₀ (Subtype.ext h ▸ hb₂)
  have hn02 : ¬ G.Adj b₀.1 b₂.1 := hA.not_adj_add_two 0 hb₀ hb₂
  by_contra hnuv
  exact hG.not_c4 huv hb02 (hall_u b₀.1 b₀.2) (hall_v b₀.1 b₀.2).symm
    (hall_v b₂.1 b₂.2) (hall_u b₂.1 b₂.2).symm hnuv hn02

private lemma not_adj_of_mem_sdiff_of_isMaximalCompleteBuoy {G : SimpleGraph V}
    (hG : G.IsP5C4Free) {B₁ B₂ : Set V} (hB₁ : G.IsMaximalCompleteBuoy B₁)
    (hB₂ : G.IsMaximalCompleteBuoy B₂) {y₀ : V} (hy₀2 : y₀ ∈ B₂) (hy₀1 : y₀ ∉ B₁) :
    ∀ x ∈ B₁, ¬ G.Adj x y₀ := by
  intro x hx hadj
  have hcl := hG.isClique_extNeighborSet_of_isMaximalCompleteBuoy hB₁
  have hy₀_ext : y₀ ∈ G.setNeighborSet B₁ \ B₁ :=
    ⟨(G.mem_setNeighborSet B₁ y₀).mpr ⟨x, hx, hadj⟩, hy₀1⟩
  have hy₀_all : ∀ u ∈ B₁, G.Adj y₀ u :=
    ((hG.mem_extNeighborSet_iff_forall_adj hB₁).mp hy₀_ext).2
  obtain ⟨A₂, hA₂⟩ := hB₂.isCompleteBuoy
  obtain ⟨j, hj, _⟩ := hA₂.exists_unique_part ⟨y₀, hy₀2⟩
  have hA₂' := hA₂.shift j
  have hy₀A : (⟨y₀, hy₀2⟩ : B₂) ∈ A₂ (j + 0) := by simpa only [add_zero] using hj
  obtain ⟨m₂, hm₂⟩ := hA₂'.nonempty 1
  obtain ⟨z₂, hz₂⟩ := hA₂'.nonempty 2
  obtain ⟨n₂, hn₂⟩ := hA₂'.nonempty 3
  obtain ⟨t₂, ht₂⟩ := hA₂'.nonempty 4
  have adj2 {a b : Fin 5} (hab : (cycleGraph 5).Adj a b) (pa : B₂) (ha : pa ∈ A₂ (j + a))
      (pb : B₂) (hb : pb ∈ A₂ (j + b)) : G.Adj pa.1 pb.1 :=
    (hA₂'.adj_iff_of_ne hab.ne ha hb).mpr hab
  have nadj2 {a b : Fin 5} (hne : a ≠ b) (hnab : ¬ (cycleGraph 5).Adj a b)
      (pa : B₂) (ha : pa ∈ A₂ (j + a)) (pb : B₂) (hb : pb ∈ A₂ (j + b)) : ¬ G.Adj pa.1 pb.1 :=
    mt (hA₂'.adj_iff_of_ne hne ha hb).mp hnab
  have hnyz : ¬ G.Adj y₀ z₂.1 := nadj2 (by decide) (by decide) ⟨y₀, hy₀2⟩ hy₀A z₂ hz₂
  have hnyn : ¬ G.Adj y₀ n₂.1 := nadj2 (by decide) (by decide) ⟨y₀, hy₀2⟩ hy₀A n₂ hn₂
  have hyz_ne : y₀ ≠ z₂.1 := fun heq ↦ Set.disjoint_left.mp (hA₂'.disjoint (by decide))
    hy₀A ((show (⟨y₀, hy₀2⟩ : B₂) = z₂ from Subtype.ext heq) ▸ hz₂)
  have hyn_ne : y₀ ≠ n₂.1 := fun heq ↦ Set.disjoint_left.mp (hA₂'.disjoint (by decide))
    hy₀A ((show (⟨y₀, hy₀2⟩ : B₂) = n₂ from Subtype.ext heq) ▸ hn₂)
  have hmt_ne : m₂.1 ≠ t₂.1 := fun heq ↦ Set.disjoint_left.mp (hA₂'.disjoint (by decide))
    hm₂ ((show m₂ = t₂ from Subtype.ext heq) ▸ ht₂)
  have hz_no : ∀ u ∈ B₁, ¬ G.Adj u z₂.1 := fun u hu huz ↦ by
    have hz1 : z₂.1 ∉ B₁ := fun hzB ↦ hnyz (hy₀_all z₂.1 hzB)
    exact hnyz (hcl hy₀_ext ⟨(G.mem_setNeighborSet B₁ z₂.1).mpr ⟨u, hu, huz⟩, hz1⟩ hyz_ne)
  have hn_no : ∀ u ∈ B₁, ¬ G.Adj u n₂.1 := fun u hu hun ↦ by
    have hn1 : n₂.1 ∉ B₁ := fun hnB ↦ hnyn (hy₀_all n₂.1 hnB)
    exact hnyn (hcl hy₀_ext ⟨(G.mem_setNeighborSet B₁ n₂.1).mpr ⟨u, hu, hun⟩, hn1⟩ hyn_ne)
  have hm1 : m₂.1 ∉ B₁ := fun hmB ↦ hz_no m₂.1 hmB (adj2 (by decide) m₂ hm₂ z₂ hz₂)
  have ht1 : t₂.1 ∉ B₁ := fun htB ↦ hn_no t₂.1 htB (adj2 (by decide) t₂ ht₂ n₂ hn₂)
  have hnmt : ¬ G.Adj m₂.1 t₂.1 := nadj2 (by decide) (by decide) m₂ hm₂ t₂ ht₂
  by_cases hm_adj : ∃ u ∈ B₁, G.Adj u m₂.1
  · obtain ⟨um, hum, hadjm⟩ := hm_adj
    have hm_ext : m₂.1 ∈ G.setNeighborSet B₁ \ B₁ :=
      ⟨(G.mem_setNeighborSet B₁ m₂.1).mpr ⟨um, hum, hadjm⟩, hm1⟩
    have ht_no : ∀ u ∈ B₁, ¬ G.Adj u t₂.1 := fun u hu hut ↦
      hnmt (hcl hm_ext ⟨(G.mem_setNeighborSet B₁ t₂.1).mpr ⟨u, hu, hut⟩, ht1⟩ hmt_ne)
    exact hG.not_p5 (hy₀_all x hx).symm (adj2 (by decide) ⟨y₀, hy₀2⟩ hy₀A t₂ ht₂)
      (adj2 (by decide) t₂ ht₂ n₂ hn₂) (adj2 (by decide) n₂ hn₂ z₂ hz₂)
      (ht_no x hx) (hn_no x hx) (hz_no x hx)
      (nadj2 (by decide) (by decide) ⟨y₀, hy₀2⟩ hy₀A n₂ hn₂) hnyz
      (nadj2 (by decide) (by decide) t₂ ht₂ z₂ hz₂)
  · push Not at hm_adj
    exact hG.not_p5 (hy₀_all x hx).symm (adj2 (by decide) ⟨y₀, hy₀2⟩ hy₀A m₂ hm₂)
      (adj2 (by decide) m₂ hm₂ z₂ hz₂) (adj2 (by decide) z₂ hz₂ n₂ hn₂)
      (hm_adj x hx) (hz_no x hx) (hn_no x hx)
      hnyz hnyn (nadj2 (by decide) (by decide) m₂ hm₂ n₂ hn₂)

/-- Distinct maximal complete buoys in a `(P₅, C₄)`-free graph are disjoint and have no edges
between them. -/
theorem IsP5C4Free.disjoint_and_not_adj_of_isMaximalCompleteBuoy_ne {G : SimpleGraph V}
    (hG : G.IsP5C4Free) {B₁ B₂ : Set V} (hB₁ : G.IsMaximalCompleteBuoy B₁)
    (hB₂ : G.IsMaximalCompleteBuoy B₂) (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, ¬ G.Adj x y := by
  have hnsub : ¬ B₁ ⊆ B₂ := fun hsub ↦ hne (hB₁.eq_of_subset hsub hB₂.isCompleteBuoy).symm
  obtain ⟨x₀, hx₀1, hx₀2⟩ := Set.not_subset.mp hnsub
  have hdisj : Disjoint B₁ B₂ := by
    refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    have hnx₀w : ¬ G.Adj x₀ w := fun hadj ↦
      not_adj_of_mem_sdiff_of_isMaximalCompleteBuoy hG hB₂ hB₁ hx₀1 hx₀2 w hw2 hadj.symm
    obtain ⟨A₁, hA₁⟩ := hB₁.isCompleteBuoy
    obtain ⟨i, hi, _⟩ := hA₁.exists_unique_part ⟨x₀, hx₀1⟩
    obtain ⟨k, hk, _⟩ := hA₁.exists_unique_part ⟨w, hw1⟩
    have hik : i ≠ k := fun heq ↦
      hnx₀w (hA₁.isClique i hi (heq ▸ hk) fun h ↦
        hx₀2 ((show x₀ = w from Subtype.mk.inj h) ▸ hw2))
    have hncyc : ¬ (cycleGraph 5).Adj i k := fun hadj ↦
      hnx₀w ((hA₁.adj_iff_of_ne hik hi hk).mpr hadj)
    have hex_mid : ∃ j : Fin 5, (cycleGraph 5).Adj i j ∧ (cycleGraph 5).Adj j k := by
      revert hik hncyc; fin_cases i <;> fin_cases k <;> decide
    obtain ⟨j, hij, hjk⟩ := hex_mid
    obtain ⟨p, hp⟩ := hA₁.nonempty j
    have hx₀p : G.Adj x₀ p.1 := (hA₁.adj_iff_of_ne hij.ne hi hp).mpr hij
    have hpw : G.Adj p.1 w := (hA₁.adj_iff_of_ne hjk.ne hp hk).mpr hjk
    by_cases hp2 : p.1 ∈ B₂
    · exact not_adj_of_mem_sdiff_of_isMaximalCompleteBuoy hG hB₂ hB₁ hx₀1 hx₀2 p.1 hp2 hx₀p.symm
    · exact not_adj_of_mem_sdiff_of_isMaximalCompleteBuoy hG hB₂ hB₁ p.2 hp2 w hw2 hpw.symm
  refine ⟨hdisj, fun x hx y hy ↦ ?_⟩
  have hx2 : x ∉ B₂ := Set.disjoint_left.mp hdisj hx
  exact fun hadj ↦ not_adj_of_mem_sdiff_of_isMaximalCompleteBuoy hG hB₂ hB₁ hx hx2 y hy hadj.symm

/-- In a finite `(P₅, C₄)`-free graph, every subset inducing a complete buoy is contained in a
maximal complete buoy. -/
theorem IsP5C4Free.exists_isMaximalCompleteBuoy_of_isCompleteBuoy [Finite V]
    {G : SimpleGraph V} (_hG : G.IsP5C4Free) {H : Set V} (hH : (G.induce H).IsCompleteBuoy) :
    ∃ B : Set V, H ⊆ B ∧ G.IsMaximalCompleteBuoy B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset V) :=
    Finset.univ.filter fun K : Finset V ↦ H ⊆ (K : Set V) ∧ (G.induce (K : Set V)).IsCompleteBuoy
  have hH_coe : (H.toFinset : Set V) = H := Set.coe_toFinset H
  have hSne : S.Nonempty := by
    refine ⟨H.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [hH_coe]
    · rw [hH_coe]; exact hH
  obtain ⟨K, hKS, hKmax⟩ := S.exists_max_image Finset.card hSne
  rw [Finset.mem_filter] at hKS
  refine ⟨(K : Set V), hKS.2.1, hKS.2.2, fun B' hKB' hB' ↦ ?_⟩
  have hB'_coe : (B'.toFinset : Set V) = B' := Set.coe_toFinset B'
  have hB'S : B'.toFinset ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun v hv ↦ Set.mem_toFinset.mpr (hKB' (hKS.2.1 hv)), by rw [hB'_coe]; exact hB'⟩
  have heq : K = B'.toFinset :=
    Finset.eq_of_subset_of_card_le (fun v hv ↦ Set.mem_toFinset.mpr (hKB' hv)) (hKmax _ hB'S)
  have hset := congrArg (fun (T : Finset V) ↦ (T : Set V)) heq.symm
  rwa [hB'_coe] at hset

/-- In a finite `(P₅, C₄)`-free graph, every induced `5`-cycle is contained in a maximal
complete buoy. -/
theorem IsP5C4Free.exists_isMaximalCompleteBuoy_of_cycleGraph_five [Finite V]
    {G : SimpleGraph V} (hG : G.IsP5C4Free) (f : cycleGraph 5 ↪g G) :
    ∃ B : Set V, Set.range f ⊆ B ∧ G.IsMaximalCompleteBuoy B := by
  have hrange : (G.induce (Set.range f)).IsCompleteBuoy :=
    (Iso.isCompleteBuoy_iff f.isoInduceRange).mp isCompleteBuoy_cycleGraph_five
  exact hG.exists_isMaximalCompleteBuoy_of_isCompleteBuoy hrange

/-! ### 4. Chordal Clique-Hitting and Fouquet–Giakoumakis–Maire–Thuillier Decomposition -/

/-- A simple graph `G` is chordal if and only if it is `C_t`-free for all `t ≥ 4`. -/
theorem isChordal_iff_forall_ge_four_isInducedSubgraphFree (G : SimpleGraph V) :
    G.IsChordal ↔ ∀ t : ℕ, 4 ≤ t → G.IsInducedSubgraphFree (cycleGraph t) := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  simp only [isInducedSubgraphFree_iff]

private lemma dist_getVert_le_sub {G : SimpleGraph V} {u v : V} :
    ∀ (p : G.Walk u v) {i j : ℕ}, i ≤ j → j ≤ p.length →
      G.dist (p.getVert i) (p.getVert j) ≤ j - i
  | .nil, 0, 0, _, _ => by simp
  | .nil, _ + 1, _, hij, hj => by simp at hj; omega
  | .nil, 0, _ + 1, _, hj => by simp at hj
  | .cons _ _, 0, 0, _, _ => by simp
  | .cons (v := v') hadj q, 0, j + 1, _, hj => by
    classical
    have htri := hadj.reachable.dist_triangle_left (q.getVert j)
    have h1 : G.dist u v' = 1 := dist_eq_one_iff_adj.mpr hadj
    have hq_len : j ≤ q.length := by
      have : j + 1 ≤ q.length + 1 := by simpa only [Walk.length_cons] using hj
      omega
    have hq := dist_getVert_le_sub q (Nat.zero_le j) hq_len
    rw [Walk.getVert_zero] at hq
    rw [Walk.getVert_zero, Walk.getVert_cons_succ]
    omega
  | .cons _ q, i + 1, j + 1, hij, hj => by
    rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ]
    have hq_len : j ≤ q.length := by
      have : j + 1 ≤ q.length + 1 := by simpa only [Walk.length_cons] using hj
      omega
    have hq := dist_getVert_le_sub q (Nat.le_of_succ_le_succ hij) hq_len
    omega

private lemma not_isInducedSubgraphFree_pathGraph_five_of_four_le_dist {G : SimpleGraph V}
    {u v : V} (hr : G.Reachable u v) (hle : 4 ≤ G.dist u v) :
    ¬ G.IsInducedSubgraphFree (pathGraph 5) := by
  classical
  intro hfree
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hlen : 4 ≤ p.length := hp ▸ hle
  have hno_chord : ∀ i j : ℕ, i + 2 ≤ j → j ≤ p.length →
      ¬ G.Adj (p.getVert i) (p.getVert j) := by
    intro i j hij hj hadj
    have hreach_ui : G.Reachable u (p.getVert i) :=
      (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).reachable
    have hreach_uj : G.Reachable u (p.getVert j) := hreach_ui.trans hadj.reachable
    have h1 := hreach_ui.dist_triangle_left (p.getVert j)
    have h2 := hreach_uj.dist_triangle_left v
    have hd_ui : G.dist u (p.getVert i) ≤ i := by
      simpa only [Walk.getVert_zero, Nat.sub_zero] using
        dist_getVert_le_sub p (Nat.zero_le i) (by omega)
    have hd_jv : G.dist (p.getVert j) v ≤ p.length - j := by
      simpa only [Walk.getVert_length] using dist_getVert_le_sub p hj (le_refl _)
    have hd_ij : G.dist (p.getVert i) (p.getVert j) = 1 := dist_eq_one_iff_adj.mpr hadj
    omega
  exact ((isInducedSubgraphFree_iff G (pathGraph 5)).mp hfree).false
    ((nonempty_embedding_pathGraph_five_iff G).mpr
      ⟨p.getVert 0, p.getVert 1, p.getVert 2, p.getVert 3, p.getVert 4,
        p.adj_getVert_succ (by omega), p.adj_getVert_succ (by omega),
        p.adj_getVert_succ (by omega), p.adj_getVert_succ (by omega),
        hno_chord 0 2 (by omega) (by omega), hno_chord 0 3 (by omega) (by omega),
        hno_chord 0 4 (by omega) (by omega), hno_chord 1 3 (by omega) (by omega),
        hno_chord 1 4 (by omega) (by omega), hno_chord 2 4 (by omega) (by omega)⟩).some

private lemma isClique_closedNeighborSet_of_isSimplicial {U : Type*} {F : SimpleGraph U}
    {v : U} (hv : F.IsSimplicial v) : F.IsClique (F.closedNeighborSet v) := by
  intro a ha b hb hab
  rw [mem_closedNeighborSet] at ha hb
  rcases ha with rfl | hva <;> rcases hb with rfl | hvb
  · exact (hab rfl).elim
  · exact hvb
  · exact hva.symm
  · exact hv hva hvb hab

private lemma exists_isClique_inter_nonempty_of_isChordal_aux :
    ∀ n : ℕ, ∀ {U ι : Type*} [Finite U] {F : SimpleGraph U},
      Nat.card U = n → F.IsChordal → Nonempty U →
      ∀ S : ι → Set U, (∀ i, (S i).Nonempty) → (∀ i, F.IsClique (S i)) →
      (∀ i j, ∃ x ∈ S i, ∃ y ∈ S j, x = y ∨ F.Adj x y) →
      ∃ C : Set U, F.IsClique C ∧ ∀ i, (S i ∩ C).Nonempty := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U ι _ F hn hF hU S hSne hScl hSdist
    classical
    obtain ⟨v, hv⟩ := hF.exists_isSimplicial
    by_cases hall : ∀ i : ι, (S i ∩ F.closedNeighborSet v).Nonempty
    · exact ⟨F.closedNeighborSet v, isClique_closedNeighborSet_of_isSimplicial hv, hall⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hdisj_j : Disjoint (S j) (F.closedNeighborSet v) :=
        Set.disjoint_iff_inter_eq_empty.mpr hj
      let U' : Set U := {v}ᶜ
      have hv_not : v ∉ U' := by simp [U']
      have hU'ne : Nonempty U' := by
        obtain ⟨w, hw⟩ := hSne j
        exact ⟨⟨w, fun heq ↦
          Set.disjoint_left.mp hdisj_j hw (heq ▸ F.self_mem_closedNeighborSet v)⟩⟩
      have hcard_lt : Nat.card U' < n := by
        let _ : Fintype U := Fintype.ofFinite U
        let _ : Fintype U' := Fintype.ofFinite U'
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : U' → U)
          Subtype.coe_injective (by rwa [Subtype.range_coe])
      let F' : SimpleGraph U' := F.induce U'
      let S' : ι → Set U' := fun i ↦ Subtype.val ⁻¹' (S i)
      have hS'ne : ∀ i : ι, (S' i).Nonempty := by
        intro i
        obtain ⟨x, hx, y, hy, hxy⟩ := hSdist i j
        have hxv : x ≠ v := fun heq ↦ by
          subst heq
          exact Set.disjoint_left.mp hdisj_j hy
            ((F.mem_closedNeighborSet x y).mpr (hxy.elim (fun h ↦ Or.inl h.symm) Or.inr))
        exact ⟨⟨x, hxv⟩, hx⟩
      have hS'cl : ∀ i : ι, F'.IsClique (S' i) := fun i _ ha _ hb hab ↦
        hScl i ha hb (Subtype.coe_ne_coe.mpr hab)
      have hS'dist : ∀ i₁ i₂ : ι, ∃ x ∈ S' i₁, ∃ y ∈ S' i₂, x = y ∨ F'.Adj x y := by
        intro i₁ i₂
        obtain ⟨x, hx, y, hy, hxy⟩ := hSdist i₁ i₂
        obtain ⟨⟨x₀, hx₀v⟩, hx₀⟩ := hS'ne i₁
        obtain ⟨⟨y₀, hy₀v⟩, hy₀⟩ := hS'ne i₂
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · have hx₀_adj : F.Adj v x₀ := hScl i₁ (hxv ▸ hx) hx₀ (Ne.symm hx₀v)
          have hy₀_adj : F.Adj v y₀ := hScl i₂ (hyv ▸ hy) hy₀ (Ne.symm hy₀v)
          refine ⟨⟨x₀, hx₀v⟩, hx₀, ⟨y₀, hy₀v⟩, hy₀, ?_⟩
          rcases eq_or_ne x₀ y₀ with hxy0 | hxy0
          · exact Or.inl (Subtype.ext hxy0)
          · exact Or.inr (hv hx₀_adj hy₀_adj hxy0)
        · have hvy : F.Adj v y :=
            hxy.elim (fun heq ↦ (hyv (hxv ▸ heq).symm).elim) (fun hadj ↦ hxv ▸ hadj)
          have hx₀_adj : F.Adj v x₀ := hScl i₁ (hxv ▸ hx) hx₀ (Ne.symm hx₀v)
          refine ⟨⟨x₀, hx₀v⟩, hx₀, ⟨y, hyv⟩, hy, ?_⟩
          rcases eq_or_ne x₀ y with hxy0 | hxy0
          · exact Or.inl (Subtype.ext hxy0)
          · exact Or.inr (hv hx₀_adj hvy hxy0)
        · have hvx : F.Adj v x :=
            hxy.elim (fun heq ↦ (hxv (hyv ▸ heq)).elim) (fun hadj ↦ (hyv ▸ hadj).symm)
          have hy₀_adj : F.Adj v y₀ := hScl i₂ (hyv ▸ hy) hy₀ (Ne.symm hy₀v)
          refine ⟨⟨x, hxv⟩, hx, ⟨y₀, hy₀v⟩, hy₀, ?_⟩
          rcases eq_or_ne x y₀ with hxy0 | hxy0
          · exact Or.inl (Subtype.ext hxy0)
          · exact Or.inr (hv hvx hy₀_adj hxy0)
        · refine ⟨⟨x, hxv⟩, hx, ⟨y, hyv⟩, hy, ?_⟩
          exact hxy.imp (fun h ↦ Subtype.ext h) id
      obtain ⟨C', hC'cl, hC'inter⟩ :=
        ih (Nat.card U') hcard_lt rfl (hF.induce U') hU'ne S' hS'ne hS'cl hS'dist
      refine ⟨Subtype.val '' C', ?_, fun i ↦ ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hC'cl ha hb (fun h ↦ hab (congrArg Subtype.val h))
      · obtain ⟨w, hwS, hwC⟩ := hC'inter i
        exact ⟨w.1, hwS, w, hwC, rfl⟩

/-- **Fouquet–Giakoumakis–Maire–Thuillier Decomposition Theorem** (1995): every finite
connected `(P₅, C₄)`-free graph `G` admits a partition `V = V₁ ⊔ V₂` and a finite partition `ℬ`
of `V₂` into nonempty sets such that:
1. `G.induce V₁` is chordal (equivalently, `C_t`-free for all `t ≥ 4`);
2. every `B ∈ ℬ` is a maximal complete buoy, a nontrivial module of `G`, and its exterior open
   neighborhood `G.setNeighborSet B \ B` is a clique contained in `V₁`;
3. every vertex set `H` inducing a complete buoy in `G` is contained in `V₂`; and
4. whenever `V₁` is nonempty, there exists a clique `C ⊆ V₁` whose open neighborhood contains `V₂`.
-/
theorem fouquet_decomposition_of_connected_p5_c4_free [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hC4 : G.IsInducedSubgraphFree (cycleGraph 4)) :
    ∃ (V₁ V₂ : Set V) (ℬ : Set (Set V)),
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      ℬ.Finite ∧ ⋃₀ ℬ = V₂ ∧ ℬ.PairwiseDisjoint id ∧ (∀ B ∈ ℬ, B.Nonempty) ∧
      (G.induce V₁).IsChordal ∧
      (∀ t : ℕ, 4 ≤ t → (G.induce V₁).IsInducedSubgraphFree (cycleGraph t)) ∧
      (∀ B ∈ ℬ, G.IsMaximalCompleteBuoy B ∧ G.IsModule B ∧ B.Nontrivial ∧
        G.IsClique (G.setNeighborSet B \ B) ∧ G.setNeighborSet B \ B ⊆ V₁) ∧
      (∀ H : Set V, (G.induce H).IsCompleteBuoy → H ⊆ V₂) ∧
      (V₁.Nonempty → ∃ C ⊆ V₁, G.IsClique C ∧ V₂ ⊆ G.setNeighborSet C) := by
  classical
  have hG : G.IsP5C4Free := ⟨hP5, hC4⟩
  let ℬ : Set (Set V) := {B : Set V | G.IsMaximalCompleteBuoy B}
  let V₂ : Set V := ⋃₀ ℬ
  let V₁ : Set V := V₂ᶜ
  have hdisj : Disjoint V₁ V₂ := disjoint_compl_left
  have hunion : V₁ ∪ V₂ = Set.univ := Set.compl_union_self V₂
  have hℬ_fin : ℬ.Finite := Set.toFinite ℬ
  have hℬ_disj : ℬ.PairwiseDisjoint id := fun B₁ hB₁ B₂ hB₂ hne ↦
    (hG.disjoint_and_not_adj_of_isMaximalCompleteBuoy_ne hB₁ hB₂ hne).1
  have hℬ_ne : ∀ B ∈ ℬ, B.Nonempty := fun _ hB ↦ hB.nonempty
  have hbuoy_sub : ∀ H : Set V, (G.induce H).IsCompleteBuoy → H ⊆ V₂ := by
    intro H hH v hv
    obtain ⟨B, hHB, hBmax⟩ := hG.exists_isMaximalCompleteBuoy_of_isCompleteBuoy hH
    exact Set.mem_sUnion.mpr ⟨B, hBmax, hHB hv⟩
  have hV₁_cfree : ∀ t : ℕ, 4 ≤ t → (G.induce V₁).IsInducedSubgraphFree (cycleGraph t) := by
    intro t ht
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    let g : cycleGraph t ↪g G := (Embedding.induce V₁).comp f
    rcases lt_trichotomy t 5 with ht4 | rfl | ht6
    · have ht_eq : t = 4 := by omega
      subst ht_eq
      exact ((isInducedSubgraphFree_iff G (cycleGraph 4)).mp hC4).false g
    · obtain ⟨B, hBg, hBmax⟩ := hG.exists_isMaximalCompleteBuoy_of_cycleGraph_five g
      have h0V₁ : g 0 ∈ V₁ := (f 0).2
      have h0V₂ : g 0 ∈ V₂ := Set.mem_sUnion.mpr ⟨B, hBmax, hBg ⟨0, rfl⟩⟩
      exact h0V₁ h0V₂
    · let f5 : Fin 5 → Fin t := fun i ↦ ⟨i.val, by omega⟩
      have hf5_inj : Function.Injective f5 := fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
      let e5 : pathGraph 5 ↪g cycleGraph t :=
        ⟨⟨f5, hf5_inj⟩, fun {i j} ↦ by
          rw [pathGraph_adj, cycleGraph_adj']
          have hmod : ∀ a b : Fin 5, ((f5 a - f5 b).val = 1) ↔ a.val = b.val + 1 := by
            intro a b
            rcases le_or_gt b.val a.val with hle | hlt
            · rw [Fin.sub_val_of_le (show f5 b ≤ f5 a from Fin.le_def.mpr hle)]
              dsimp only [f5]; omega
            · rw [Fin.coe_sub_iff_lt.mpr (show f5 a < f5 b from Fin.lt_def.mpr hlt)]
              dsimp only [f5]; have := a.isLt; have := b.isLt; omega
          change (f5 i - f5 j).val = 1 ∨ (f5 j - f5 i).val = 1 ↔
            i.val + 1 = j.val ∨ j.val + 1 = i.val
          rw [hmod i j, hmod j i]; omega⟩
      exact ((isInducedSubgraphFree_iff G (pathGraph 5)).mp hP5).false (g.comp e5)
  have hV₁_chordal : (G.induce V₁).IsChordal :=
    (isChordal_iff_forall_ge_four_isInducedSubgraphFree (G.induce V₁)).mpr hV₁_cfree
  have hℬ_prop : ∀ B ∈ ℬ, G.IsMaximalCompleteBuoy B ∧ G.IsModule B ∧ B.Nontrivial ∧
      G.IsClique (G.setNeighborSet B \ B) ∧ G.setNeighborSet B \ B ⊆ V₁ := by
    intro B hB
    refine ⟨hB, hG.isModule_of_isMaximalCompleteBuoy hB, hB.nontrivial,
      hG.isClique_extNeighborSet_of_isMaximalCompleteBuoy hB, fun u hu huV₂ ↦ ?_⟩
    obtain ⟨B', hB', huB'⟩ := Set.mem_sUnion.mp huV₂
    have hBB' : B ≠ B' := fun heq ↦ hu.2 (heq ▸ huB')
    obtain ⟨b, hb, hadj⟩ := (G.mem_setNeighborSet B u).mp hu.1
    exact (hG.disjoint_and_not_adj_of_isMaximalCompleteBuoy_ne hB hB' hBB').2 b hb u huB' hadj
  have hclique_hit : V₁.Nonempty → ∃ C ⊆ V₁, G.IsClique C ∧ V₂ ⊆ G.setNeighborSet C := by
    rintro ⟨v₀, hv₀⟩
    let S : ℬ → Set V₁ := fun B ↦ Subtype.val ⁻¹' (G.setNeighborSet B.1 \ B.1)
    have hSne : ∀ B : ℬ, (S B).Nonempty := by
      intro ⟨B, hB⟩
      obtain ⟨b, hb⟩ := hB.nonempty
      obtain ⟨p⟩ := hconn b v₀
      have hv₀B : v₀ ∉ B := fun hmem ↦ hv₀ (Set.mem_sUnion.mpr ⟨B, hB, hmem⟩)
      obtain ⟨d, _, hfst, hsnd⟩ := p.exists_boundary_dart B hb hv₀B
      have hd_ext : d.snd ∈ G.setNeighborSet B \ B :=
        ⟨(G.mem_setNeighborSet B d.snd).mpr ⟨d.fst, hfst, d.adj⟩, hsnd⟩
      exact ⟨⟨d.snd, (hℬ_prop B hB).2.2.2.2 hd_ext⟩, hd_ext⟩
    have hScl : ∀ B : ℬ, (G.induce V₁).IsClique (S B) := fun ⟨B, hB⟩ _ ha _ hb hab ↦
      (hℬ_prop B hB).2.2.2.1 ha hb (Subtype.coe_ne_coe.mpr hab)
    have hSdist : ∀ B₁ B₂ : ℬ, ∃ x ∈ S B₁, ∃ y ∈ S B₂, x = y ∨ (G.induce V₁).Adj x y := by
      intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
      rcases eq_or_ne B₁ B₂ with rfl | hne
      · obtain ⟨x, hx⟩ := hSne ⟨B₁, hB₁⟩
        exact ⟨x, hx, x, hx, Or.inl rfl⟩
      · by_contra hfar
        push Not at hfar
        have hdisjS : Disjoint (G.setNeighborSet B₁ \ B₁) (G.setNeighborSet B₂ \ B₂) := by
          refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
          have hzV₁ : z ∈ V₁ := (hℬ_prop B₁ hB₁).2.2.2.2 hz1
          exact (hfar ⟨z, hzV₁⟩ hz1 ⟨z, hzV₁⟩ hz2).1 rfl
        have hnadjS : ∀ x ∈ G.setNeighborSet B₁ \ B₁,
            ∀ y ∈ G.setNeighborSet B₂ \ B₂, ¬ G.Adj x y := by
          intro x hx y hy hadj
          exact (hfar ⟨x, (hℬ_prop B₁ hB₁).2.2.2.2 hx⟩ hx
            ⟨y, (hℬ_prop B₂ hB₂).2.2.2.2 hy⟩ hy).2 hadj
        let _ : Fintype V := Fintype.ofFinite V
        let D : Finset ℕ := ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : V × V ↦ p.1 ∈ B₁ ∧ p.2 ∈ B₂)).image fun p ↦ G.dist p.1 p.2
        have hDne : D.Nonempty := by
          obtain ⟨b₁, hb₁⟩ := hB₁.nonempty
          obtain ⟨b₂, hb₂⟩ := hB₂.nonempty
          exact ⟨G.dist b₁ b₂, Finset.mem_image.mpr ⟨(b₁, b₂),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hb₁, hb₂⟩, rfl⟩⟩
        obtain ⟨⟨u₀, v₀'⟩, huv_mem, hd_eq⟩ := Finset.mem_image.mp (D.min'_mem hDne)
        rw [Finset.mem_filter] at huv_mem
        obtain ⟨_, hu₀1, hv₀2⟩ := huv_mem
        have hd_min : ∀ u ∈ B₁, ∀ v ∈ B₂, G.dist u₀ v₀' ≤ G.dist u v := by
          intro u hu v hv
          rw [hd_eq]
          exact D.min'_le _ (Finset.mem_image.mpr ⟨(u, v),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hu, hv⟩, rfl⟩)
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ v₀'
        have hno12 := hG.disjoint_and_not_adj_of_isMaximalCompleteBuoy_ne hB₁ hB₂ hne
        rcases Nat.lt_trichotomy (G.dist u₀ v₀') 2 with hdlt2 | hd2 | hdgt2
        · have hd01 : G.dist u₀ v₀' = 0 ∨ G.dist u₀ v₀' = 1 := by omega
          rcases hd01 with hd0 | hd1
          · exact Set.disjoint_left.mp hno12.1 hu₀1 (hconn.dist_eq_zero_iff.mp hd0 ▸ hv₀2)
          · exact hno12.2 u₀ hu₀1 v₀' hv₀2 (dist_eq_one_iff_adj.mp hd1)
        · have hlen2 : p.length = 2 := hp.trans hd2
          let x := p.getVert 1
          have hux : G.Adj u₀ x := by
            simpa only [Walk.getVert_zero] using p.adj_getVert_succ (by omega : 0 < p.length)
          have hxv : G.Adj x v₀' := by
            have h12 : G.Adj x (p.getVert 2) := p.adj_getVert_succ (by omega : 1 < p.length)
            rwa [← hlen2, Walk.getVert_length] at h12
          have hx1 : x ∉ B₁ := fun hxB₁ ↦ by
            have := hd_min x hxB₁ v₀' hv₀2
            have hdxv : G.dist x v₀' = 1 := dist_eq_one_iff_adj.mpr hxv
            omega
          have hx2 : x ∉ B₂ := fun hxB₂ ↦ by
            have := hd_min u₀ hu₀1 x hxB₂
            have hdux : G.dist u₀ x = 1 := dist_eq_one_iff_adj.mpr hux
            omega
          exact Set.disjoint_left.mp hdisjS
            ⟨(G.mem_setNeighborSet B₁ x).mpr ⟨u₀, hu₀1, hux⟩, hx1⟩
            ⟨(G.mem_setNeighborSet B₂ x).mpr ⟨v₀', hv₀2, hxv.symm⟩, hx2⟩
        · rcases Nat.lt_trichotomy (G.dist u₀ v₀') 3 with _ | hd3 | _
          · omega
          · have hlen3 : p.length = 3 := hp.trans hd3
            let x := p.getVert 1
            let y := p.getVert 2
            have hux : G.Adj u₀ x := by
              simpa only [Walk.getVert_zero] using p.adj_getVert_succ (by omega : 0 < p.length)
            have hxy : G.Adj x y := p.adj_getVert_succ (by omega : 1 < p.length)
            have hyv : G.Adj y v₀' := by
              have h23 : G.Adj y (p.getVert 3) := p.adj_getVert_succ (by omega : 2 < p.length)
              rwa [← hlen3, Walk.getVert_length] at h23
            have hx1 : x ∉ B₁ := fun hxB₁ ↦ by
              have hdxv : G.dist x v₀' ≤ 2 := by
                have hsub : G.dist x (p.getVert 3) ≤ 2 :=
                  dist_getVert_le_sub p (i := 1) (j := 3) (by omega) (by omega)
                rwa [← hlen3, Walk.getVert_length] at hsub
              have := hd_min x hxB₁ v₀' hv₀2
              omega
            have hy2 : y ∉ B₂ := fun hyB₂ ↦ by
              have hduy : G.dist u₀ y ≤ 2 := by
                simpa only [y, Walk.getVert_zero, Nat.sub_zero] using
                  dist_getVert_le_sub p (i := 0) (j := 2) (by omega) (by omega)
              have := hd_min u₀ hu₀1 y hyB₂
              omega
            exact hnadjS x ⟨(G.mem_setNeighborSet B₁ x).mpr ⟨u₀, hu₀1, hux⟩, hx1⟩
              y ⟨(G.mem_setNeighborSet B₂ y).mpr ⟨v₀', hv₀2, hyv.symm⟩, hy2⟩ hxy
          · exact not_isInducedSubgraphFree_pathGraph_five_of_four_le_dist (hconn u₀ v₀')
              (by omega) hP5
    obtain ⟨C', hC'cl, hC'inter⟩ := exists_isClique_inter_nonempty_of_isChordal_aux
      (Nat.card V₁) rfl hV₁_chordal ⟨⟨v₀, hv₀⟩⟩ S hSne hScl hSdist
    refine ⟨Subtype.val '' C', Subtype.coe_image_subset V₁ C', ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hC'cl ha hb (fun h ↦ hab (congrArg Subtype.val h))
    · intro w hw
      obtain ⟨B, hB, hwB⟩ := Set.mem_sUnion.mp hw
      obtain ⟨u, huS, huC'⟩ := hC'inter ⟨B, hB⟩
      have hu_all : ∀ b ∈ B, G.Adj u.1 b :=
        ((hG.mem_extNeighborSet_iff_forall_adj hB).mp huS).2
      exact (G.mem_setNeighborSet (Subtype.val '' C') w).mpr
        ⟨u.1, ⟨u, huC', rfl⟩, hu_all w hwB⟩
  exact ⟨V₁, V₂, ℬ, hdisj, hunion, hℬ_fin, rfl, hℬ_disj, hℬ_ne, hV₁_chordal, hV₁_cfree,
    hℬ_prop, hbuoy_sub, hclique_hit⟩

/-- Bundled `IsP5C4Free` form of `SimpleGraph.fouquet_decomposition_of_connected_p5_c4_free`. -/
theorem IsP5C4Free.fouquet_decomposition [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsP5C4Free) :
    ∃ (V₁ V₂ : Set V) (ℬ : Set (Set V)),
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      ℬ.Finite ∧ ⋃₀ ℬ = V₂ ∧ ℬ.PairwiseDisjoint id ∧ (∀ B ∈ ℬ, B.Nonempty) ∧
      (G.induce V₁).IsChordal ∧
      (∀ t : ℕ, 4 ≤ t → (G.induce V₁).IsInducedSubgraphFree (cycleGraph t)) ∧
      (∀ B ∈ ℬ, G.IsMaximalCompleteBuoy B ∧ G.IsModule B ∧ B.Nontrivial ∧
        G.IsClique (G.setNeighborSet B \ B) ∧ G.setNeighborSet B \ B ⊆ V₁) ∧
      (∀ H : Set V, (G.induce H).IsCompleteBuoy → H ⊆ V₂) ∧
      (V₁.Nonempty → ∃ C ⊆ V₁, G.IsClique C ∧ V₂ ⊆ G.setNeighborSet C) :=
  fouquet_decomposition_of_connected_p5_c4_free hconn hG.1 hG.2

/-- Sharpness of the `V₁.Nonempty` hypothesis in Clause (4) of
`fouquet_decomposition_of_connected_p5_c4_free`: for `G = cycleGraph 5`, `V₁ = ∅` and
`V₂ = Set.univ` (`Set.univ` is the unique maximal complete buoy), so no clique `C ⊆ V₁` can
satisfy `V₂ ⊆ G.setNeighborSet C`. -/
theorem fouquet_decomposition_sharpness_cycleGraph_five :
    (cycleGraph 5).Connected ∧ (cycleGraph 5).IsP5C4Free ∧
    (cycleGraph 5).IsMaximalCompleteBuoy Set.univ ∧
    ¬ ∃ C ⊆ (∅ : Set (Fin 5)),
      (cycleGraph 5).IsClique C ∧ Set.univ ⊆ (cycleGraph 5).setNeighborSet C := by
  let e : (cycleGraph 5).induce Set.univ ≃g cycleGraph 5 :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨⟨preconnected_cycleGraph⟩, isP5C4Free_cycleGraph_five, ?_, ?_⟩
  · refine ⟨e.isCompleteBuoy_iff.mpr isCompleteBuoy_cycleGraph_five, fun B' _ _ ↦ ?_⟩
    exact Set.univ_subset_iff.mp ‹Set.univ ⊆ B'›
  · rintro ⟨C, hC, _, hcov⟩
    rw [Set.subset_empty_iff.mp hC, setNeighborSet_empty, Set.univ_subset_iff] at hcov
    exact Set.univ_nonempty.ne_empty hcov.symm

end SimpleGraph
