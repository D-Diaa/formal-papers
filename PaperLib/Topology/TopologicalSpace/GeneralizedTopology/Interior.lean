module

public import PaperLib.Topology.TopologicalSpace.GeneralizedTopology.Basic

/-!
# Generalized Interior Operator and Closure-Interior Duality

This module develops Császár's generalized interior operator
(`PaperLib.GeneralizedTopology.interior`) on a generalized topological space `(X, μ)`,
establishing its order-theoretic characterization as the largest `μ`-open subset of a set, De
Morgan duality with `PaperLib.GeneralizedTopology.closure`, unilateral compatibility with binary
intersections and unions, agreement with the classical topological interior and closure on
`PaperLib.GeneralizedTopology.ofTopologicalSpace`, and sharpness results showing that even in a
strong generalized topology, binary intersections need not commute with `μ.interior` and binary
unions need not commute with `μ.closure`.

## Main definitions

* `PaperLib.GeneralizedTopology.interior`: the `μ`-interior of `A : Set X`, defined as the union of
  all `μ`-open subsets of `A`.
* `PaperLib.GeneralizedTopology.twoOverlapStrongGT`: the strong generalized topology on `Fin 3`
  with open sets `∅`, `{0, 1}`, `{1, 2}`, and `Set.univ`.

## Main results

* `PaperLib.GeneralizedTopology.mem_interior_iff`,
  `PaperLib.GeneralizedTopology.interior_eq_iff_isOpen`,
  `PaperLib.GeneralizedTopology.interior_interior`: pointwise characterization, fixed-point
  criterion, and idempotence of `μ.interior`.
* `PaperLib.GeneralizedTopology.interior_eq_compl_closure_compl`,
  `PaperLib.GeneralizedTopology.closure_eq_compl_interior_compl`: complement duality between
  `μ.interior` and `μ.closure`.
* `PaperLib.GeneralizedTopology.interior_ofTopologicalSpace`,
  `PaperLib.GeneralizedTopology.closure_ofTopologicalSpace`: agreement with topological `interior`
  and `closure` when `μ` arises from an ordinary `TopologicalSpace`.
* `PaperLib.GeneralizedTopology.twoOverlapStrongGT_interior_inter_ne`,
  `PaperLib.GeneralizedTopology.twoOverlapStrongGT_closure_union_ne`,
  `PaperLib.GeneralizedTopology.exists_isStrong_interior_inter_ne`,
  `PaperLib.GeneralizedTopology.exists_isStrong_closure_union_ne`: explicit and existential
  sharpness results for `interior_inter_subset` and `closure_union_subset` on strong generalized
  topologies.

## References

* Á. Császár, *Generalized topology, generalized continuity*, Acta Math. Hungar. 96 (2002),
  351–357, DOI `10.1023/a:1019713018007`.
* Á. Császár, *Generalized open sets in generalized topologies*, Acta Math. Hungar. 106 (2005),
  53–66, DOI `10.1007/s10474-005-0005-5`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.
* N. Bourbaki, *Elements of Mathematics. General Topology. Chapters 1–4*, Hermann, Paris /
  Addison-Wesley, Reading, MA, 1966, ISBN `978-3-540-64241-1`.
-/

public section

open Set

namespace PaperLib.GeneralizedTopology

section Interior

variable {X : Type*} (μ : GeneralizedTopology X)

/-- The `μ`-interior of `A`: union of all `μ`-open subsets of `A`. -/
def interior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | μ.IsOpen U ∧ U ⊆ A}

/-- Formula expressing `μ.interior A` as the union of all `μ`-open subsets of `A`. -/
theorem interior_eq_sUnion (A : Set X) :
    μ.interior A = ⋃₀ {U : Set X | μ.IsOpen U ∧ U ⊆ A} := by rfl

/-- Pointwise characterization of `μ.interior A`: `x ∈ μ.interior A` iff there exists a `μ`-open
subset `U ⊆ A` containing `x`. -/
theorem mem_interior_iff {A : Set X} {x : X} :
    x ∈ μ.interior A ↔ ∃ U : Set X, μ.IsOpen U ∧ x ∈ U ∧ U ⊆ A := by
  simp only [interior, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩,
    fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩

/-- `μ.interior A` is a subset of `A`. -/
theorem interior_subset (A : Set X) : μ.interior A ⊆ A :=
  sUnion_subset fun _ hU ↦ hU.2

/-- `μ.interior A` is always `μ`-open. -/
theorem isOpen_interior (A : Set X) : μ.IsOpen (μ.interior A) :=
  μ.isOpen_sUnion _ fun _ hU ↦ hU.1

/-- Every `μ`-open subset of `A` is contained in `μ.interior A`. -/
theorem interior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : μ.IsOpen U) :
    U ⊆ μ.interior A :=
  subset_sUnion_of_mem ⟨hU, hUA⟩

/-- `μ.interior A = A` if and only if `A` is `μ`-open. -/
@[simp]
theorem interior_eq_iff_isOpen {A : Set X} : μ.interior A = A ↔ μ.IsOpen A :=
  ⟨fun h ↦ h ▸ μ.isOpen_interior A,
    fun h ↦ Subset.antisymm (μ.interior_subset A) (μ.interior_maximal Subset.rfl h)⟩

/-- Monotonicity of `μ.interior`. -/
theorem interior_mono {A B : Set X} (hAB : A ⊆ B) : μ.interior A ⊆ μ.interior B :=
  μ.interior_maximal ((μ.interior_subset A).trans hAB) (μ.isOpen_interior A)

/-- Idempotence of `μ.interior`. -/
@[simp]
theorem interior_interior (A : Set X) : μ.interior (μ.interior A) = μ.interior A :=
  (μ.interior_eq_iff_isOpen).mpr (μ.isOpen_interior A)

/-- The `μ`-interior of `∅` is `∅`. -/
@[simp]
theorem interior_empty : μ.interior ∅ = ∅ :=
  (μ.interior_eq_iff_isOpen).mpr μ.isOpen_empty

/-- If `μ` is strong, then the `μ`-interior of `Set.univ` is `Set.univ`. -/
theorem interior_univ_of_isStrong (h : μ.IsStrong) : μ.interior Set.univ = Set.univ :=
  (μ.interior_eq_iff_isOpen).mpr (μ.isOpen_univ_of_isStrong h)

/-- De Morgan duality expressing `μ.interior A` via `μ.closure` of the complement. -/
theorem interior_eq_compl_closure_compl (A : Set X) : μ.interior A = (μ.closure Aᶜ)ᶜ := by
  apply Subset.antisymm
  · rw [subset_compl_comm]
    exact μ.closure_minimal (compl_subset_compl.mpr (μ.interior_subset A))
      ((μ.isClosed_compl_iff).mpr (μ.isOpen_interior A))
  · exact μ.interior_maximal (compl_subset_comm.mp (μ.subset_closure Aᶜ))
      ((μ.isClosed_iff).mp (μ.isClosed_closure Aᶜ))

/-- De Morgan duality expressing `μ.closure A` via `μ.interior` of the complement. -/
theorem closure_eq_compl_interior_compl (A : Set X) : μ.closure A = (μ.interior Aᶜ)ᶜ := by
  rw [μ.interior_eq_compl_closure_compl Aᶜ, compl_compl, compl_compl]

/-- The `μ`-interior of a binary intersection is contained in the intersection of the
`μ`-interiors. -/
theorem interior_inter_subset (A B : Set X) :
    μ.interior (A ∩ B) ⊆ μ.interior A ∩ μ.interior B :=
  subset_inter (μ.interior_mono inter_subset_left) (μ.interior_mono inter_subset_right)

/-- The union of the `μ`-closures of two sets is contained in the `μ`-closure of their union. -/
theorem closure_union_subset (A B : Set X) :
    μ.closure A ∪ μ.closure B ⊆ μ.closure (A ∪ B) :=
  union_subset (μ.closure_mono subset_union_left) (μ.closure_mono subset_union_right)

end Interior

section TopologicalSpace

variable {X : Type*}

/-- For an ordinary topology `t`, the generalized interior on `ofTopologicalSpace t` coincides
with the topological interior. -/
theorem interior_ofTopologicalSpace (t : TopologicalSpace X) (A : Set X) :
    (ofTopologicalSpace t).interior A = @_root_.interior X t A := by
  let _ := t
  apply Subset.antisymm
  · exact _root_.interior_maximal ((ofTopologicalSpace t).interior_subset A)
      ((isOpen_ofTopologicalSpace_iff t _).mp ((ofTopologicalSpace t).isOpen_interior A))
  · exact (ofTopologicalSpace t).interior_maximal _root_.interior_subset
      ((isOpen_ofTopologicalSpace_iff t _).mpr _root_.isOpen_interior)

/-- For an ordinary topology `t`, the generalized closure on `ofTopologicalSpace t` coincides
with the topological closure. -/
theorem closure_ofTopologicalSpace (t : TopologicalSpace X) (A : Set X) :
    (ofTopologicalSpace t).closure A = @_root_.closure X t A := by
  let _ := t
  rw [(ofTopologicalSpace t).closure_eq_compl_interior_compl A, interior_ofTopologicalSpace t Aᶜ,
    _root_.closure_eq_compl_interior_compl]

end TopologicalSpace

section Sharpness

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Strong generalized topology on `Fin 3` whose open sets are `∅`, `{0, 1}`, `{1, 2}`, and
`Set.univ`. Since `{0, 1} ∩ {1, 2} = {1}` is not open, this generalized topology is not an
ordinary topology. -/
def twoOverlapStrongGT : GeneralizedTopology (Fin 3) where
  carrier := {U | U = ∅ ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = Set.univ}
  sUnion_mem' s hs := by
    by_cases h1 : (1 : Fin 3) ∈ ⋃₀ s
    · by_cases h0 : (0 : Fin 3) ∈ ⋃₀ s
      · by_cases h2 : (2 : Fin 3) ∈ ⋃₀ s
        · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x ↦ ?_)))
          rcases fin3_cases x with rfl | rfl | rfl <;> assumption
        · refine Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_) ?_))
          · rcases fin3_cases x with rfl | rfl | rfl
            · exact mem_insert 0 {1}
            · exact mem_insert_of_mem 0 (mem_singleton 1)
            · exact (h2 hx).elim
          · intro x hx
            rcases hx with rfl | hx1
            · exact h0
            · rw [mem_singleton_iff.mp hx1]
              exact h1
      · by_cases h2 : (2 : Fin 3) ∈ ⋃₀ s
        · refine Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_) ?_)))
          · rcases fin3_cases x with rfl | rfl | rfl
            · exact (h0 hx).elim
            · exact mem_insert 1 {2}
            · exact mem_insert_of_mem 1 (mem_singleton 2)
          · intro x hx
            rcases hx with rfl | hx2
            · exact h1
            · rw [mem_singleton_iff.mp hx2]
              exact h2
        · exfalso
          obtain ⟨t, hts, h1t⟩ := mem_sUnion.mp h1
          rcases hs t hts with rfl | rfl | rfl | rfl
          · exact notMem_empty 1 h1t
          · exact h0 (mem_sUnion_of_mem (mem_insert 0 {1}) hts)
          · exact h2 (mem_sUnion_of_mem (mem_insert_of_mem 1 (mem_singleton 2)) hts)
          · exact h0 (mem_sUnion_of_mem (mem_univ 0) hts)
    · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx ↦ h1 ?_)
      obtain ⟨t, hts, hxt⟩ := mem_sUnion.mp hx
      rcases hs t hts with rfl | rfl | rfl | rfl
      · exact (notMem_empty x hxt).elim
      · exact mem_sUnion_of_mem (mem_insert_of_mem 0 (mem_singleton 1)) hts
      · exact mem_sUnion_of_mem (mem_insert 1 {2}) hts
      · exact mem_sUnion_of_mem (mem_univ 1) hts

/-- Characterization of the open sets of `twoOverlapStrongGT`. -/
theorem isOpen_twoOverlapStrongGT_iff (U : Set (Fin 3)) :
    twoOverlapStrongGT.IsOpen U ↔ U = ∅ ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = Set.univ := by rfl

/-- `twoOverlapStrongGT` is a strong generalized topology. -/
theorem isStrong_twoOverlapStrongGT : twoOverlapStrongGT.IsStrong :=
  twoOverlapStrongGT.isStrong_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- In `twoOverlapStrongGT`, the interior of `{0, 1} ∩ {1, 2}` differs from the intersection
of the interiors of `{0, 1}` and `{1, 2}`. -/
theorem twoOverlapStrongGT_interior_inter_ne :
    twoOverlapStrongGT.interior ({0, 1} ∩ {1, 2}) ≠
      twoOverlapStrongGT.interior {0, 1} ∩ twoOverlapStrongGT.interior {1, 2} := by
  intro h
  have h01 : twoOverlapStrongGT.interior {0, 1} = {0, 1} :=
    (twoOverlapStrongGT.interior_eq_iff_isOpen).mpr (Or.inr (Or.inl rfl))
  have h12 : twoOverlapStrongGT.interior {1, 2} = {1, 2} :=
    (twoOverlapStrongGT.interior_eq_iff_isOpen).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h1_rhs : (1 : Fin 3) ∈
      twoOverlapStrongGT.interior {0, 1} ∩ twoOverlapStrongGT.interior {1, 2} := by
    rw [h01, h12]
    exact ⟨mem_insert_of_mem 0 (mem_singleton 1), mem_insert 1 {2}⟩
  have h1_lhs : (1 : Fin 3) ∈ twoOverlapStrongGT.interior ({0, 1} ∩ {1, 2}) := h ▸ h1_rhs
  obtain ⟨U, hU, h1U, hUsub⟩ := (twoOverlapStrongGT.mem_interior_iff).mp h1_lhs
  rw [isOpen_twoOverlapStrongGT_iff] at hU
  rcases hU with rfl | rfl | rfl | rfl
  · exact notMem_empty 1 h1U
  · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := (hUsub (mem_insert 0 {1})).2
    rcases h0 with h01' | h02'
    · exact absurd h01' (by decide)
    · exact absurd (mem_singleton_iff.mp h02') (by decide)
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      (hUsub (mem_insert_of_mem 1 (mem_singleton 2))).1
    rcases h2 with h20 | h21
    · exact absurd h20 (by decide)
    · exact absurd (mem_singleton_iff.mp h21) (by decide)
  · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := (hUsub (mem_univ 0)).2
    rcases h0 with h01' | h02'
    · exact absurd h01' (by decide)
    · exact absurd (mem_singleton_iff.mp h02') (by decide)

/-- In `twoOverlapStrongGT`, the union of the closures of `{0}` and `{2}` differs from the
closure of `{0} ∪ {2}`. -/
theorem twoOverlapStrongGT_closure_union_ne :
    twoOverlapStrongGT.closure {0} ∪ twoOverlapStrongGT.closure {2} ≠
      twoOverlapStrongGT.closure ({0} ∪ {2}) := by
  intro h
  have h1_rhs : (1 : Fin 3) ∈ twoOverlapStrongGT.closure ({0} ∪ {2}) := by
    rw [twoOverlapStrongGT.mem_closure_iff]
    intro U hU h1U
    rw [isOpen_twoOverlapStrongGT_iff] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · exact (notMem_empty 1 h1U).elim
    · exact ⟨0, mem_insert 0 {1}, Or.inl (mem_singleton 0)⟩
    · exact ⟨2, mem_insert_of_mem 1 (mem_singleton 2), Or.inr (mem_singleton 2)⟩
    · exact ⟨0, mem_univ 0, Or.inl (mem_singleton 0)⟩
  have h1_lhs : (1 : Fin 3) ∈ twoOverlapStrongGT.closure {0} ∪ twoOverlapStrongGT.closure {2} :=
    h.symm ▸ h1_rhs
  rcases h1_lhs with h10 | h12
  · obtain ⟨x, hx12, hx0⟩ := (twoOverlapStrongGT.mem_closure_iff.mp h10) {1, 2}
      (Or.inr (Or.inr (Or.inl rfl))) (mem_insert 1 {2})
    rw [mem_singleton_iff.mp hx0] at hx12
    rcases hx12 with h01 | h02
    · exact absurd h01 (by decide)
    · exact absurd (mem_singleton_iff.mp h02) (by decide)
  · obtain ⟨x, hx01, hx2⟩ := (twoOverlapStrongGT.mem_closure_iff.mp h12) {0, 1}
      (Or.inr (Or.inl rfl)) (mem_insert_of_mem 0 (mem_singleton 1))
    rw [mem_singleton_iff.mp hx2] at hx01
    rcases hx01 with h20 | h21
    · exact absurd h20 (by decide)
    · exact absurd (mem_singleton_iff.mp h21) (by decide)

/-- There exists a strong generalized topology whose interior operator does not distribute over
binary intersections. -/
theorem exists_isStrong_interior_inter_ne :
    ∃ (X : Type) (μ : GeneralizedTopology X) (A B : Set X),
      μ.IsStrong ∧ μ.interior (A ∩ B) ≠ μ.interior A ∩ μ.interior B :=
  ⟨Fin 3, twoOverlapStrongGT, {0, 1}, {1, 2}, isStrong_twoOverlapStrongGT,
    twoOverlapStrongGT_interior_inter_ne⟩

/-- There exists a strong generalized topology whose closure operator does not distribute over
binary unions. -/
theorem exists_isStrong_closure_union_ne :
    ∃ (X : Type) (μ : GeneralizedTopology X) (A B : Set X),
      μ.IsStrong ∧ μ.closure A ∪ μ.closure B ≠ μ.closure (A ∪ B) :=
  ⟨Fin 3, twoOverlapStrongGT, {0}, {2}, isStrong_twoOverlapStrongGT,
    twoOverlapStrongGT_closure_union_ne⟩

end Sharpness

end PaperLib.GeneralizedTopology
