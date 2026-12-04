module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import PaperLib.Combinatorics.SetFamily.Trace

/-!
# Sperner Minimalization, Sub-Transversals, and Conformal Hypergraphs

This module develops three interconnected chapters of finite hypergraph duality in `namespace
Finset`:

1. **Sperner minimalization (`Finset.minimalMembers`)**: the operator retaining the
   inclusion-minimal hyperedges of `H : Finset (Finset V)`, establishing its Sperner antichain
   retraction properties, preservation of transversals, minimal transversals, and `transversalDual`,
   the general double-blocker identity `H.transversalDual.transversalDual = H.minimalMembers`, and
   monotonicity of Vapnik–Chervonenkis dimension `H.minimalMembers.vcDim ≤ H.vcDim`.
2. **Sub-transversals, trace minimal-transversal duality, and Boros–Gurvich–Hammer (1998)**
   (`Finset.IsSubtransversal`): subsets of minimal transversals, downward closure, empty-edge
   obstructions, exact compatibility of `IsMinimalTransversal` and `transversalDual` with set-family
   traces `H.trace W`, and the Boros–Gurvich–Hammer characterization of sub-transversals via
   critical hyperedge selections `f : T → Finset V` (and `f : V → Finset V`).
3. **Berge `k`-conformality (`Finset.IsConformal`) and VC-dimension separation**: minimal
   non-covered subsets of cardinality at most `k`, equivalences with `H.complFamily.transversalDual`
   and Berge's `k`-section covering property, and the disjoint-pair hypergraph `pairEdges m` and
   exact pair-transversal family `pairTransversals m` on `Fin (2 * m)` providing Sperner
   `2`-conformal hypergraphs of exact VC-dimension `m` for every `m : ℕ`, alongside sharpness
   witnesses.

## Main declarations

- `Finset.minimalMembers`, `Finset.mem_minimalMembers_iff`, `Finset.minimalMembers_subset`,
  `Finset.isAntichain_minimalMembers`, `Finset.minimalMembers_eq_self_iff_isAntichain`,
  `Finset.minimalMembers_minimalMembers`, `Finset.exists_mem_minimalMembers_subset`,
  `Finset.isTransversal_minimalMembers_iff`, `Finset.isMinimalTransversal_minimalMembers_iff`,
  `Finset.transversalDual_minimalMembers`, `Finset.transversalDual_transversalDual`,
  `Finset.vcDim_minimalMembers_le`: Sperner minimalization and invariance of transversal duality.
- `Finset.IsSubtransversal`, `Finset.isSubtransversal_iff`, `Finset.IsSubtransversal.anti`,
  `Finset.IsMinimalTransversal.isSubtransversal`, `Finset.isSubtransversal_empty_iff`,
  `Finset.not_isSubtransversal_of_empty_mem`: sub-transversals and empty-hyperedge criteria.
- `Finset.isTransversal_iff_empty_notMem_trace`, `Finset.isTransversal_trace_iff_of_subset`,
  `Finset.subset_of_isMinimalTransversal_trace`, `Finset.isMinimalTransversal_trace_iff`,
  `Finset.transversalDual_trace`: trace subhypergraph minimal-transversal duality.
- `Finset.subset_of_isTransversal_subset_compl_critUnion`,
  `Finset.isSubtransversal_iff_exists_critMap`,
  `Finset.isSubtransversal_iff_exists_edgeChoice`: the Boros–Gurvich–Hammer sub-transversal
  characterization.
- `Finset.IsConformal`, `Finset.isConformal_iff`, `Finset.IsConformal.mono`,
  `Finset.isConformal_empty`, `Finset.isConformal_of_univ_mem`, `Finset.isConformal_card_univ`,
  `Finset.isConformal_iff_complFamily_transversalDual`,
  `Finset.isConformal_iff_forall_subset_covered`: Berge `k`-conformality and its dual and
  `k`-section characterizations.
- `Finset.pairEdge`, `Finset.pairEdges`, `Finset.pairTransversals`, `Finset.card_pairEdges`,
  `Finset.isAntichain_pairEdges`, `Finset.isAntichain_pairTransversals`,
  `Finset.card_pairTransversals`, `Finset.complFamily_pairTransversals`,
  `Finset.transversalDual_pairEdges`, `Finset.transversalDual_pairTransversals`,
  `Finset.complFamily_transversalDual_pairTransversals`,
  `Finset.isConformal_two_pairTransversals`, `Finset.vcDim_pairTransversals`,
  `Finset.not_isConformal_one_pairTransversals_one`,
  `Finset.isAntichain_two_pairs_fin_three`, `Finset.isConformal_three_two_pairs_fin_three`,
  `Finset.not_isConformal_two_pairs_fin_three`,
  `Finset.two_pairs_fin_three_sperner_conformal_three_not_two`: Sperner `2`-conformal families of
  arbitrary VC-dimension and negative witnesses.
-/

@[expose] public section

open Finset

namespace Finset

/-! ### 1. Sperner Minimalization (`Finset.minimalMembers`) -/

section MinimalMembers

variable {V : Type*} [DecidableEq V]

/-- The *Sperner minimalization* `min(H)` of a finite hypergraph `H : Finset (Finset V)`,
consisting of all inclusion-minimal hyperedges of `H`. -/
def minimalMembers (H : Finset (Finset V)) : Finset (Finset V) :=
  {E ∈ H | ∀ E' ∈ H, E' ⊆ E → E' = E}

/-- Definitional unfolding of `Finset.minimalMembers`. -/
lemma minimalMembers_def (H : Finset (Finset V)) :
    H.minimalMembers = {E ∈ H | ∀ E' ∈ H, E' ⊆ E → E' = E} :=
  rfl

/-- Membership in `H.minimalMembers` holds iff `E ∈ H` and no distinct hyperedge of `H` is
contained in `E`. -/
@[simp, grind =]
theorem mem_minimalMembers_iff {H : Finset (Finset V)} {E : Finset V} :
    E ∈ H.minimalMembers ↔ E ∈ H ∧ ∀ E' ∈ H, E' ⊆ E → E' = E := by
  rw [minimalMembers_def, mem_filter]

/-- Strict-subset formulation of membership in `H.minimalMembers`. -/
theorem mem_minimalMembers_iff_not_ssubset {H : Finset (Finset V)} {E : Finset V} :
    E ∈ H.minimalMembers ↔ E ∈ H ∧ ∀ E' ∈ H, ¬ E' ⊂ E := by
  rw [mem_minimalMembers_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun E' _ ↦ ?_
  exact ⟨fun h hssub ↦ hssub.ne (h hssub.subset),
    fun h hsub ↦ by_contra fun hne ↦ h (hsub.ssubset_of_ne hne)⟩

/-- Every minimal member of `H` belongs to `H`. -/
theorem minimalMembers_subset (H : Finset (Finset V)) : H.minimalMembers ⊆ H :=
  filter_subset _ H

/-- The Sperner minimalization of the empty family is empty. -/
@[simp]
theorem minimalMembers_empty : (∅ : Finset (Finset V)).minimalMembers = ∅ := by
  simp [minimalMembers_def]

/-- The Sperner minimalization of a singleton family `{E}` is `{E}`. -/
@[simp]
theorem minimalMembers_singleton (E : Finset V) :
    ({E} : Finset (Finset V)).minimalMembers = {E} := by
  ext F; simp only [mem_minimalMembers_iff, mem_singleton, forall_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ h.symm⟩⟩

/-- The family `H.minimalMembers` is a Sperner antichain under set inclusion. -/
theorem isAntichain_minimalMembers (H : Finset (Finset V)) :
    IsAntichain (· ⊆ ·) (H.minimalMembers : Set (Finset V)) := fun A hA B hB hne hsub ↦ by
  rw [mem_coe, mem_minimalMembers_iff] at hA hB
  exact hne (hB.2 A hA.1 hsub)

/-- `H.minimalMembers = H` if and only if `H` is a Sperner antichain under inclusion. -/
theorem minimalMembers_eq_self_iff_isAntichain {H : Finset (Finset V)} :
    H.minimalMembers = H ↔ IsAntichain (· ⊆ ·) (H : Set (Finset V)) := by
  refine ⟨fun hEq ↦ hEq ▸ isAntichain_minimalMembers H, fun hH ↦ ?_⟩
  refine Subset.antisymm (minimalMembers_subset H) fun E hE ↦ ?_
  exact mem_minimalMembers_iff.mpr ⟨hE, fun E' hE' hsub ↦ hH.eq hE' hE hsub⟩

/-- If `H` is a Sperner antichain under inclusion, its minimalization equals `H`. -/
theorem minimalMembers_eq_self_of_isAntichain {H : Finset (Finset V)}
    (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V))) : H.minimalMembers = H :=
  minimalMembers_eq_self_iff_isAntichain.mpr hH

/-- Sperner minimalization is idempotent: `H.minimalMembers.minimalMembers = H.minimalMembers`. -/
@[simp]
theorem minimalMembers_minimalMembers (H : Finset (Finset V)) :
    H.minimalMembers.minimalMembers = H.minimalMembers :=
  minimalMembers_eq_self_of_isAntichain (isAntichain_minimalMembers H)

/-- Every hyperedge `E ∈ H` contains at least one minimal member `E' ∈ H.minimalMembers` with
`E' ⊆ E`. -/
theorem exists_mem_minimalMembers_subset {H : Finset (Finset V)} {E : Finset V} (hE : E ∈ H) :
    ∃ E' ∈ H.minimalMembers, E' ⊆ E := by
  let S : Finset (Finset V) := {F ∈ H | F ⊆ E}
  obtain ⟨E', hE'S, hE'min⟩ := S.exists_min_image card ⟨E, mem_filter.mpr ⟨hE, Subset.rfl⟩⟩
  rw [mem_filter] at hE'S
  refine ⟨E', mem_minimalMembers_iff.mpr ⟨hE'S.1, fun F hFH hFE' ↦ ?_⟩, hE'S.2⟩
  exact eq_of_subset_of_card_le hFE' (hE'min F (mem_filter.mpr ⟨hFH, hFE'.trans hE'S.2⟩))

/-- `H.minimalMembers` is nonempty if and only if `H` is nonempty. -/
@[simp]
theorem minimalMembers_nonempty_iff {H : Finset (Finset V)} :
    H.minimalMembers.Nonempty ↔ H.Nonempty := by
  refine ⟨fun h ↦ h.mono (minimalMembers_subset H), fun ⟨E, hE⟩ ↦ ?_⟩
  obtain ⟨E', hE', _⟩ := exists_mem_minimalMembers_subset hE; exact ⟨E', hE'⟩

/-- `H.minimalMembers` is empty if and only if `H` is empty. -/
@[simp]
theorem minimalMembers_eq_empty_iff {H : Finset (Finset V)} :
    H.minimalMembers = ∅ ↔ H = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, minimalMembers_nonempty_iff]

/-- The empty edge belongs to `H.minimalMembers` if and only if it belongs to `H`. -/
theorem empty_mem_minimalMembers_iff {H : Finset (Finset V)} :
    ∅ ∈ H.minimalMembers ↔ ∅ ∈ H := by
  rw [mem_minimalMembers_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun E' _ hsub ↦ subset_empty.mp hsub⟩⟩

/-- If `∅ ∈ H`, then `{∅}` is the unique minimal member of `H`. -/
theorem minimalMembers_eq_singleton_empty_of_empty_mem {H : Finset (Finset V)} (h : ∅ ∈ H) :
    H.minimalMembers = {∅} := by
  ext E; rw [mem_minimalMembers_iff, mem_singleton]
  exact ⟨fun hE ↦ (hE.2 ∅ h (empty_subset E)).symm,
    fun hE ↦ ⟨hE ▸ h, fun E' _ hsub ↦ subset_empty.mp (hE ▸ hsub) ▸ hE.symm⟩⟩

/-- Weak hypergraph independence is invariant under passing to `H.minimalMembers`. -/
@[simp]
theorem isIndepFamily_minimalMembers_iff {H : Finset (Finset V)} {I : Finset V} :
    H.minimalMembers.IsIndepFamily I ↔ H.IsIndepFamily I := by
  rw [isIndepFamily_iff, isIndepFamily_iff]
  refine ⟨fun h E hE hEI ↦ ?_, fun h E hE ↦ h E (minimalMembers_subset H hE)⟩
  obtain ⟨E', hE', hE'E⟩ := exists_mem_minimalMembers_subset hE
  exact h E' hE' (hE'E.trans hEI)

/-- Transversality is preserved under Sperner minimalization: `T` hits every edge of
`H.minimalMembers` if and only if `T` hits every edge of `H`. -/
@[simp]
theorem isTransversal_minimalMembers_iff {H : Finset (Finset V)} {T : Finset V} :
    H.minimalMembers.IsTransversal T ↔ H.IsTransversal T := by
  rw [isTransversal_iff, isTransversal_iff]
  refine ⟨fun h E hE ↦ ?_, fun h E hE ↦ h E (minimalMembers_subset H hE)⟩
  obtain ⟨E', hE', hE'E⟩ := exists_mem_minimalMembers_subset hE
  exact (h E' hE').mono (inter_subset_inter Subset.rfl hE'E)

/-- Inclusion-minimal transversals of `H.minimalMembers` coincide with inclusion-minimal
transversals of `H`. -/
@[simp]
theorem isMinimalTransversal_minimalMembers_iff {H : Finset (Finset V)} {T : Finset V} :
    H.minimalMembers.IsMinimalTransversal T ↔ H.IsMinimalTransversal T := by
  simp only [isMinimalTransversal_iff, isTransversal_minimalMembers_iff]

/-- Passing to `H.minimalMembers` preserves the transversal dual `transversalDual`. -/
@[simp]
theorem transversalDual_minimalMembers [Fintype V] (H : Finset (Finset V)) :
    H.minimalMembers.transversalDual = H.transversalDual := by
  ext T; simp only [mem_transversalDual_iff, isMinimalTransversal_minimalMembers_iff]

/-- **General double-blocker theorem.** For any finite hypergraph `H : Finset (Finset V)` on a
finite ground type `V`, its double transversal dual `Hᵈᵈ` equals its Sperner minimalization
`H.minimalMembers`. -/
theorem transversalDual_transversalDual [Fintype V] (H : Finset (Finset V)) :
    H.transversalDual.transversalDual = H.minimalMembers := by
  rw [← transversalDual_minimalMembers H,
    transversalDual_transversalDual_of_isAntichain (isAntichain_minimalMembers H)]

/-- Passing to `H.minimalMembers` does not increase the Vapnik–Chervonenkis dimension. -/
theorem vcDim_minimalMembers_le (H : Finset (Finset V)) :
    H.minimalMembers.vcDim ≤ H.vcDim := by
  rw [vcDim, vcDim]; refine sup_mono fun S hS ↦ ?_
  rw [mem_shatterer] at hS ⊢; exact hS.mono_left (minimalMembers_subset H)

end MinimalMembers

/-! ### 2. Sub-Transversals, Trace Minimal-Transversal Duality, and Boros–Gurvich–Hammer -/

section SubtransversalBasic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `T : Finset V` is a *sub-transversal* of `H : Finset (Finset V)` if `T` is contained
in at least one inclusion-minimal transversal `E ∈ H.transversalDual`. -/
def IsSubtransversal (H : Finset (Finset V)) (T : Finset V) : Prop :=
  ∃ E ∈ H.transversalDual, T ⊆ E

/-- Definitional unfolding of `Finset.IsSubtransversal`. -/
lemma isSubtransversal_def (H : Finset (Finset V)) (T : Finset V) :
    H.IsSubtransversal T ↔ ∃ E ∈ H.transversalDual, T ⊆ E := Iff.rfl

/-- Characterization of `Finset.IsSubtransversal` via containment in a member of
`H.transversalDual`. -/
@[simp, grind =]
theorem isSubtransversal_iff {H : Finset (Finset V)} {T : Finset V} :
    H.IsSubtransversal T ↔ ∃ E ∈ H.transversalDual, T ⊆ E := Iff.rfl

/-- Sub-transversals form a downward-closed family under inclusion. -/
theorem IsSubtransversal.anti {H : Finset (Finset V)} {T₁ T₂ : Finset V}
    (hsub : T₁ ⊆ T₂) (hT₂ : H.IsSubtransversal T₂) : H.IsSubtransversal T₁ := by
  obtain ⟨E, hE, hT₂E⟩ := hT₂; exact ⟨E, hE, hsub.trans hT₂E⟩

/-- Every inclusion-minimal transversal of `H` is a sub-transversal of `H`. -/
theorem IsMinimalTransversal.isSubtransversal {H : Finset (Finset V)} {T : Finset V}
    (hT : H.IsMinimalTransversal T) : H.IsSubtransversal T :=
  ⟨T, mem_transversalDual_iff.mpr hT, Subset.rfl⟩

/-- `H.transversalDual` is nonempty if and only if `∅ ∉ H`. -/
theorem transversalDual_nonempty_iff {H : Finset (Finset V)} :
    H.transversalDual.Nonempty ↔ ∅ ∉ H := by
  constructor
  · rintro ⟨E, hE⟩ hemp
    obtain ⟨x, hx⟩ := (mem_transversalDual_iff.mp hE).isTransversal ∅ hemp
    exact notMem_empty x (inter_empty E ▸ hx)
  · intro hno
    have huniv : H.IsTransversal univ := isTransversal_iff.mpr fun E hE ↦ by
      rw [univ_inter, nonempty_iff_ne_empty]; exact fun hEq ↦ hno (hEq ▸ hE)
    obtain ⟨E, _, hE⟩ := exists_isMinimalTransversal_subset_of_isTransversal huniv
    exact ⟨E, mem_transversalDual_iff.mpr hE⟩

/-- `H.transversalDual` is empty if and only if `∅ ∈ H`. -/
theorem transversalDual_eq_empty_iff {H : Finset (Finset V)} :
    H.transversalDual = ∅ ↔ ∅ ∈ H := by
  rw [← not_nonempty_iff_eq_empty, transversalDual_nonempty_iff, not_not]

/-- The empty set `∅` is a sub-transversal of `H` if and only if `∅ ∉ H`. -/
theorem isSubtransversal_empty_iff {H : Finset (Finset V)} :
    H.IsSubtransversal ∅ ↔ ∅ ∉ H := by
  rw [isSubtransversal_iff, ← transversalDual_nonempty_iff]
  exact ⟨fun ⟨E, hE, _⟩ ↦ ⟨E, hE⟩, fun ⟨E, hE⟩ ↦ ⟨E, hE, empty_subset E⟩⟩

/-- If `∅ ∈ H`, then `H` admits no sub-transversals. -/
theorem not_isSubtransversal_of_empty_mem {H : Finset (Finset V)} (h : ∅ ∈ H) (T : Finset V) :
    ¬ H.IsSubtransversal T := fun hT ↦
  isSubtransversal_empty_iff.mp (hT.anti (empty_subset T)) h

/-- Sub-transversals of `H.minimalMembers` coincide with sub-transversals of `H`. -/
theorem isSubtransversal_minimalMembers_iff {H : Finset (Finset V)} {T : Finset V} :
    H.minimalMembers.IsSubtransversal T ↔ H.IsSubtransversal T := by
  simp only [isSubtransversal_iff, transversalDual_minimalMembers]

end SubtransversalBasic

section TraceTransversalDuality

variable {V : Type*} [DecidableEq V]

/-- A finite subset `W` is a transversal of `H` if and only if `∅` does not belong to the trace
`H.trace W`. -/
theorem isTransversal_iff_empty_notMem_trace {H : Finset (Finset V)} {W : Finset V} :
    H.IsTransversal W ↔ ∅ ∉ H.trace W := by
  rw [isTransversal_iff, mem_trace, not_exists]
  exact forall_congr' fun A ↦ by rw [not_and, nonempty_iff_ne_empty]

/-- For any subset `E ⊆ W`, `E` is a transversal of the trace hypergraph `H.trace W` if and only if
`E` is a transversal of `H`. -/
theorem isTransversal_trace_iff_of_subset {H : Finset (Finset V)} {W E : Finset V}
    (hEW : E ⊆ W) : (H.trace W).IsTransversal E ↔ H.IsTransversal E := by
  rw [isTransversal_iff, isTransversal_iff]
  refine ⟨fun h A hA ↦ ?_, fun h F hF ↦ ?_⟩
  · have htr := h (W ∩ A) (mem_trace.mpr ⟨A, hA, rfl⟩)
    rwa [← inter_assoc, inter_eq_left.mpr hEW] at htr
  · obtain ⟨A, hA, rfl⟩ := mem_trace.mp hF
    rw [← inter_assoc, inter_eq_left.mpr hEW]; exact h A hA

/-- Every inclusion-minimal transversal `E` of the trace hypergraph `H.trace W` is contained in
`W`. -/
theorem subset_of_isMinimalTransversal_trace {H : Finset (Finset V)} {W E : Finset V}
    (hE : (H.trace W).IsMinimalTransversal E) :
    E ⊆ W := by
  rw [isMinimalTransversal_iff] at hE
  have hEW_tr : (H.trace W).IsTransversal (E ∩ W) := by
    rw [isTransversal_iff]
    rintro F hF
    obtain ⟨A, hA, rfl⟩ := mem_trace.mp hF
    have hEA : (E ∩ (W ∩ A)).Nonempty :=
      isTransversal_iff.mp hE.1 (W ∩ A) (mem_trace.mpr ⟨A, hA, rfl⟩)
    exact (show (E ∩ W) ∩ (W ∩ A) = E ∩ (W ∩ A) by ext x; simp only [mem_inter]; tauto) ▸ hEA
  by_contra hnsub
  exact hE.2 (E ∩ W) (inter_subset_left.ssubset_of_ne fun hEq ↦ hnsub (inter_eq_left.mp hEq)) hEW_tr

/-- A finite set `E` is an inclusion-minimal transversal of `H.trace W` if and only if `E ⊆ W` and
`E` is an inclusion-minimal transversal of `H`. -/
theorem isMinimalTransversal_trace_iff {H : Finset (Finset V)} {W E : Finset V} :
    (H.trace W).IsMinimalTransversal E ↔ E ⊆ W ∧ H.IsMinimalTransversal E := by
  constructor
  · intro hE
    have hEW : E ⊆ W := subset_of_isMinimalTransversal_trace hE
    rw [isMinimalTransversal_iff] at hE ⊢
    refine ⟨hEW, (isTransversal_trace_iff_of_subset hEW).mp hE.1, fun E' hssub hE' ↦ ?_⟩
    exact hE.2 E' hssub ((isTransversal_trace_iff_of_subset (hssub.subset.trans hEW)).mpr hE')
  · rintro ⟨hEW, hE⟩
    rw [isMinimalTransversal_iff] at hE ⊢
    refine ⟨(isTransversal_trace_iff_of_subset hEW).mpr hE.1, fun E' hssub hE' ↦ ?_⟩
    exact hE.2 E' hssub ((isTransversal_trace_iff_of_subset (hssub.subset.trans hEW)).mp hE')

/-- On a finite ground type `V`, the transversal dual of the trace hypergraph `H.trace W` consists
precisely of those minimal transversals of `H` that are subsets of `W`. -/
theorem transversalDual_trace [Fintype V] (H : Finset (Finset V)) (W : Finset V) :
    (H.trace W).transversalDual = {E ∈ H.transversalDual | E ⊆ W} := by
  ext E
  simp only [mem_transversalDual_iff, mem_filter, isMinimalTransversal_trace_iff, and_comm]

private lemma exists_crit_edge_of_isMinimalTransversal {H : Finset (Finset V)} {E : Finset V}
    (hE : H.IsMinimalTransversal E) {v : V} (hv : v ∈ E) :
    ∃ A ∈ H, A ∩ E = {v} := by
  rw [isMinimalTransversal_iff] at hE
  have hnot := hE.2 (E \ {v}) (sdiff_ssubset (singleton_subset_iff.mpr hv) (singleton_nonempty v))
  rw [isTransversal_iff] at hnot
  push Not at hnot
  obtain ⟨A, hAH, hdisj⟩ := hnot
  have hsub : A ∩ E ⊆ {v} := fun z hz ↦ by
    rw [mem_inter] at hz; rw [mem_singleton]
    by_contra hzv
    have hz_in : z ∈ (E \ {v}) ∩ A :=
      mem_inter.mpr ⟨mem_sdiff.mpr ⟨hz.2, mem_singleton.not.mpr hzv⟩, hz.1⟩
    exact notMem_empty z (hdisj ▸ hz_in)
  obtain ⟨y, hyEA⟩ := hE.1 A hAH
  have hyv : y = v := mem_singleton.mp (hsub (inter_comm E A ▸ hyEA))
  exact ⟨A, hAH, Subset.antisymm hsub
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyv ▸ (mem_inter.mp hyEA).2, hv⟩))⟩

end TraceTransversalDuality

section BorosGurvichHammer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Boros–Gurvich–Hammer containment lemma.** Given `f : T → Finset V` assigning to each `x : T`
a hyperedge `f x ∈ H` with `f x ∩ T = {x.1}`, any transversal `E` of `H` avoiding
`⋃ x ∈ T.attach, (f x \ {x.1})` necessarily contains `T`. -/
theorem subset_of_isTransversal_subset_compl_critUnion {H : Finset (Finset V)} {T E : Finset V}
    {f : T → Finset V} (hf : ∀ x : T, f x ∈ H ∧ f x ∩ T = {x.1})
    (hE : H.IsTransversal E)
    (hsub : E ⊆ Finset.univ \ T.attach.biUnion fun x ↦ f x \ {x.1}) :
    T ⊆ E := by
  intro v hv
  let x : T := ⟨v, hv⟩
  obtain ⟨y, hy⟩ := hE (f x) (hf x).1
  rw [mem_inter] at hy
  by_cases hyv : y = v
  · exact hyv ▸ hy.1
  · exfalso
    have hy_sdiff : y ∈ f x \ {x.1} := mem_sdiff.mpr ⟨hy.2, by simpa [x] using hyv⟩
    have hy_union : y ∈ T.attach.biUnion fun z ↦ f z \ {z.1} :=
      mem_biUnion.mpr ⟨x, mem_attach T x, hy_sdiff⟩
    exact (mem_sdiff.mp (hsub hy.1)).2 hy_union

/-- **Boros–Gurvich–Hammer theorem (1998).** A subset `T : Finset V` is a sub-transversal of `H` if
and only if there exists a family `f : T → Finset V` of hyperedges `f x ∈ H` with
`f x ∩ T = {x.1}` for each `x : T` such that `Finset.univ \ T.attach.biUnion (fun x ↦ f x \ {x.1})`
is a transversal of `H`. -/
theorem isSubtransversal_iff_exists_critMap {H : Finset (Finset V)} {T : Finset V} :
    H.IsSubtransversal T ↔
      ∃ f : T → Finset V, (∀ x : T, f x ∈ H ∧ f x ∩ T = {x.1}) ∧
        H.IsTransversal (Finset.univ \ T.attach.biUnion fun x ↦ f x \ {x.1}) := by
  constructor
  · rintro ⟨E, hEd, hTE⟩
    rw [mem_transversalDual_iff] at hEd
    have hex : ∀ x : T, ∃ A ∈ H, A ∩ E = {x.1} := fun x ↦
      exists_crit_edge_of_isMinimalTransversal hEd (hTE x.2)
    let f : T → Finset V := fun x ↦ (hex x).choose
    have hfH : ∀ x : T, f x ∈ H := fun x ↦ (hex x).choose_spec.1
    have hfE : ∀ x : T, f x ∩ E = {x.1} := fun x ↦ (hex x).choose_spec.2
    refine ⟨f, fun x ↦ ⟨hfH x, ?_⟩, ?_⟩
    · refine Subset.antisymm ?_ ?_
      · calc
          f x ∩ T ⊆ f x ∩ E := inter_subset_inter Subset.rfl hTE
          _ = {x.1} := hfE x
      · rw [singleton_subset_iff, mem_inter]
        have hx : x.1 ∈ f x ∩ E := by rw [hfE x]; exact mem_singleton_self x.1
        exact ⟨(mem_inter.mp hx).1, x.2⟩
    · refine hEd.isTransversal.mono fun y hyE ↦ ?_
      rw [mem_sdiff]
      refine ⟨mem_univ y, fun hyU ↦ ?_⟩
      obtain ⟨x, _, hyfx⟩ := mem_biUnion.mp hyU
      rw [mem_sdiff, mem_singleton] at hyfx
      have hy_in : y ∈ f x ∩ E := mem_inter.mpr ⟨hyfx.1, hyE⟩
      rw [hfE x, mem_singleton] at hy_in
      exact hyfx.2 hy_in
  · rintro ⟨f, hf, htr⟩
    obtain ⟨E, hEW, hEmin⟩ := exists_isMinimalTransversal_subset_of_isTransversal htr
    exact ⟨E, mem_transversalDual_iff.mpr hEmin,
      subset_of_isTransversal_subset_compl_critUnion hf hEmin.isTransversal hEW⟩

/-- Function-on-`V` formulation of the Boros–Gurvich–Hammer sub-transversal theorem: `T` is a
sub-transversal of `H` if and only if there exists `f : V → Finset V` choosing a hyperedge
`f x ∈ H` with `f x ∩ T = {x}` for each `x ∈ T` such that
`Finset.univ \ T.biUnion (fun x ↦ f x \ {x})` is a transversal of `H`. -/
theorem isSubtransversal_iff_exists_edgeChoice {H : Finset (Finset V)} {T : Finset V} :
    H.IsSubtransversal T ↔
      ∃ f : V → Finset V, (∀ x ∈ T, f x ∈ H ∧ f x ∩ T = {x}) ∧
        H.IsTransversal (Finset.univ \ T.biUnion fun x ↦ f x \ {x}) := by
  rw [isSubtransversal_iff_exists_critMap]
  constructor
  · rintro ⟨f, hf, htr⟩
    let g : V → Finset V := fun x ↦ if hx : x ∈ T then f ⟨x, hx⟩ else ∅
    have hbi : (T.biUnion fun x ↦ g x \ {x}) = T.attach.biUnion fun x ↦ f x \ {x.1} := by
      ext y; simp only [mem_biUnion, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, by simpa only [g, hx, ↓reduceDIte] using hy⟩,
        fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, by simpa only [g, hx, ↓reduceDIte] using hy⟩⟩
    exact ⟨g, fun x hx ↦ by simpa only [g, hx, ↓reduceDIte] using hf ⟨x, hx⟩, hbi ▸ htr⟩
  · rintro ⟨g, hg, htr⟩
    have hbi : (T.attach.biUnion fun x ↦ g x.1 \ {x.1}) = T.biUnion fun x ↦ g x \ {x} := by
      ext y; simp only [mem_biUnion, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, hy⟩, fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, hy⟩⟩
    exact ⟨fun x ↦ g x.1, fun x ↦ hg x.1 x.2, hbi ▸ htr⟩

end BorosGurvichHammer

/-! ### 3. Berge `k`-Conformality (`Finset.IsConformal`) -/

section IsConformalGeneral

variable {V : Type*}

/-- A finite hypergraph `H : Finset (Finset V)` is *`k`-conformal* if every minimal non-covered
finite subset `S : Finset V` (contained in no hyperedge of `H`, while every strict subset `S' ⊂ S`
is contained in some hyperedge of `H`) has cardinality `#S ≤ k`. -/
def IsConformal (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ S : Finset V, ((∀ E ∈ H, ¬ S ⊆ E) ∧ ∀ S' ⊂ S, ∃ E ∈ H, S' ⊆ E) → #S ≤ k

/-- Definitional unfolding of `Finset.IsConformal`. -/
lemma isConformal_def (H : Finset (Finset V)) (k : ℕ) :
    H.IsConformal k ↔
      ∀ S : Finset V, ((∀ E ∈ H, ¬ S ⊆ E) ∧ ∀ S' ⊂ S, ∃ E ∈ H, S' ⊆ E) → #S ≤ k :=
  Iff.rfl

/-- Characterization of `Finset.IsConformal`. -/
@[grind =]
theorem isConformal_iff {H : Finset (Finset V)} {k : ℕ} :
    H.IsConformal k ↔
      ∀ S : Finset V, ((∀ E ∈ H, ¬ S ⊆ E) ∧ ∀ S' ⊂ S, ∃ E ∈ H, S' ⊆ E) → #S ≤ k :=
  Iff.rfl

/-- Monotonicity of `k`-conformality in the parameter `k`. -/
theorem IsConformal.mono {H : Finset (Finset V)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hH : H.IsConformal k₁) :
    H.IsConformal k₂ :=
  fun S hS ↦ (hH S hS).trans hk

/-- The empty hypergraph is `k`-conformal for every `k : ℕ`. -/
@[simp]
theorem isConformal_empty (k : ℕ) : (∅ : Finset (Finset V)).IsConformal k := by
  intro S ⟨_, hmin⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨E, hE, _⟩ := hmin ∅ (empty_ssubset.mpr hSne)
    exact False.elim (notMem_empty E hE)
  · rw [not_nonempty_iff_eq_empty.mp hSne, card_empty]
    exact Nat.zero_le k

/-- **Berge `k`-section covering characterization.** A hypergraph `H` is `k`-conformal if and only
if for every finite set `X : Finset V`, whenever every subset `Y ⊆ X` of cardinality `#Y ≤ k` is
contained in some hyperedge of `H`, the set `X` itself is contained in some hyperedge of `H`. -/
theorem isConformal_iff_forall_subset_covered {H : Finset (Finset V)} {k : ℕ} :
    H.IsConformal k ↔
      ∀ X : Finset V, (∀ Y ⊆ X, #Y ≤ k → ∃ E ∈ H, Y ⊆ E) → ∃ E ∈ H, X ⊆ E := by
  classical
  rw [isConformal_iff]
  constructor
  · intro hH X hcov
    by_contra hncov
    push Not at hncov
    let ℱ : Finset (Finset V) := {S ∈ X.powerset | ∀ E ∈ H, ¬ S ⊆ E}
    have hℱne : ℱ.Nonempty := ⟨X, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hncov⟩⟩
    obtain ⟨S, hSℱ, hSmin⟩ := ℱ.exists_min_image card hℱne
    rw [mem_filter, mem_powerset] at hSℱ
    have hSk : #S ≤ k := by
      refine hH S ⟨hSℱ.2, fun S' hssub ↦ ?_⟩
      by_contra hnS'
      push Not at hnS'
      have hS'ℱ : S' ∈ ℱ :=
        mem_filter.mpr ⟨mem_powerset.mpr (hssub.subset.trans hSℱ.1), hnS'⟩
      exact Nat.not_lt_of_ge (hSmin S' hS'ℱ) (card_lt_card hssub)
    obtain ⟨E, hEH, hSE⟩ := hcov S hSℱ.1 hSk
    exact hSℱ.2 E hEH hSE
  · intro hcov S ⟨hncov, hsubcov⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨E, hEH, hSE⟩ := hcov S fun Y hYS hYk ↦ by
      have hne : Y ≠ S := fun hEq ↦ Nat.not_lt_of_ge hYk (hEq ▸ hgt)
      exact hsubcov Y (hYS.ssubset_of_ne hne)
    exact hncov E hEH hSE

end IsConformalGeneral

section IsConformalFinite

variable {V : Type*} [Fintype V]

/-- If `Finset.univ ∈ H`, then `H` is `k`-conformal for every `k : ℕ`. -/
theorem isConformal_of_univ_mem {H : Finset (Finset V)} (huniv : Finset.univ ∈ H) (k : ℕ) :
    H.IsConformal k :=
  fun S ⟨hncov, _⟩ ↦ False.elim (hncov Finset.univ huniv (subset_univ S))

/-- Every hypergraph `H` on a finite ground type `V` is `(Fintype.card V)`-conformal. -/
theorem isConformal_card_univ (H : Finset (Finset V)) : H.IsConformal (Fintype.card V) :=
  fun S _ ↦ S.card_le_univ

/-- **Dual blocker characterization of `k`-conformality.** On a finite ground type `V`, `H` is
`k`-conformal if and only if every minimal transversal `S ∈ H.complFamily.transversalDual` of the
complement family `Hᶜ` satisfies `#S ≤ k`. -/
theorem isConformal_iff_complFamily_transversalDual [DecidableEq V] {H : Finset (Finset V)}
    {k : ℕ} :
    H.IsConformal k ↔ ∀ S ∈ H.complFamily.transversalDual, #S ≤ k := by
  rw [isConformal_iff]
  refine forall_congr' fun S ↦ ?_
  rw [mem_complFamily_transversalDual_iff]

end IsConformalFinite

/-! ### 4. Sperner `2`-Conformal Hypergraphs of Arbitrary VC-Dimension -/

section PairTransversals

/-- The `i`-th disjoint pair hyperedge `{2i, 2i + 1}` in `Fin (2 * m)`. -/
def pairEdge (m : ℕ) (i : Fin m) : Finset (Fin (2 * m)) :=
  {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}

/-- Definitional unfolding of `Finset.pairEdge`. -/
lemma pairEdge_def (m : ℕ) (i : Fin m) :
    pairEdge m i = {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} :=
  rfl

/-- Every pair edge `pairEdge m i` has exact cardinality `2`. -/
@[simp]
theorem card_pairEdge (m : ℕ) (i : Fin m) : #(pairEdge m i) = 2 := by
  rw [pairEdge_def, card_pair]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

/-- Every pair edge `pairEdge m i` is nonempty. -/
theorem pairEdge_nonempty (m : ℕ) (i : Fin m) : (pairEdge m i).Nonempty := by
  rw [← card_pos, card_pairEdge]; omega

private lemma div_two_of_mem_pairEdge {m : ℕ} {i : Fin m} {v : Fin (2 * m)}
    (hv : v ∈ pairEdge m i) : v.1 / 2 = i.1 := by
  rw [pairEdge_def, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl <;> dsimp <;> omega

/-- Distinct indices in `Fin m` determine disjoint pair edges in `Fin (2 * m)`. -/
theorem disjoint_pairEdge {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Disjoint (pairEdge m i) (pairEdge m j) := by
  rw [disjoint_left]; intro v hvi hvj
  exact hij (Fin.ext ((div_two_of_mem_pairEdge hvi).symm.trans (div_two_of_mem_pairEdge hvj)))

/-- The map `pairEdge m : Fin m → Finset (Fin (2 * m))` is injective. -/
theorem pairEdge_injective (m : ℕ) : Function.Injective (pairEdge m) := fun i j hEq ↦ by
  by_contra hij
  obtain ⟨v, hv⟩ := pairEdge_nonempty m i
  exact disjoint_left.mp (disjoint_pairEdge hij) hv (hEq ▸ hv)

private lemma mem_pairEdge_div_two {m : ℕ} (v : Fin (2 * m)) :
    v ∈ pairEdge m ⟨v.1 / 2, by omega⟩ := by
  rw [pairEdge_def, mem_insert, mem_singleton]
  rcases Nat.mod_two_eq_zero_or_one v.1 with hmod | hmod
  · exact Or.inl (by ext; dsimp; omega)
  · exact Or.inr (by ext; dsimp; omega)

private lemma card_eq_sum_card_inter_pairEdge {m : ℕ} (F : Finset (Fin (2 * m))) :
    #F = ∑ i : Fin m, #(F ∩ pairEdge m i) := by
  have hpart : F = Finset.univ.biUnion fun i : Fin m ↦ F ∩ pairEdge m i := by
    ext v; simp only [mem_biUnion, mem_univ, mem_inter, true_and]
    exact ⟨fun hv ↦ ⟨⟨v.1 / 2, by omega⟩, hv, mem_pairEdge_div_two v⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  conv_lhs => rw [hpart]
  exact card_biUnion fun i _ j _ hij ↦
    (disjoint_pairEdge hij).mono inter_subset_right inter_subset_right

/-- The *disjoint-pair hypergraph* `P_m` on `Fin (2 * m)`, consisting of the `m` disjoint pairs
`{2i, 2i + 1}` for `i : Fin m`. -/
def pairEdges (m : ℕ) : Finset (Finset (Fin (2 * m))) :=
  Finset.univ.image (pairEdge m)

/-- Definitional unfolding of `Finset.pairEdges`. -/
lemma pairEdges_def (m : ℕ) : pairEdges m = Finset.univ.image (pairEdge m) := rfl

/-- Membership characterization for `Finset.pairEdges`. -/
@[simp, grind =]
theorem mem_pairEdges_iff {m : ℕ} {E : Finset (Fin (2 * m))} :
    E ∈ pairEdges m ↔ ∃ i : Fin m, pairEdge m i = E := by simp [pairEdges_def]

/-- At `m = 0`, `pairEdges 0` is the empty hypergraph. -/
@[simp]
theorem pairEdges_zero : pairEdges 0 = ∅ := by simp [pairEdges_def]

/-- `pairEdges m` has exact cardinality `m`. -/
@[simp]
theorem card_pairEdges (m : ℕ) : #(pairEdges m) = m := by
  rw [pairEdges_def, card_image_of_injective _ (pairEdge_injective m), card_univ, Fintype.card_fin]

/-- `pairEdges m` is a Sperner antichain under set inclusion. -/
theorem isAntichain_pairEdges (m : ℕ) :
    IsAntichain (· ⊆ ·) (pairEdges m : Set (Finset (Fin (2 * m)))) := fun A hA B hB hne hsub ↦ by
  obtain ⟨i, rfl⟩ := mem_pairEdges_iff.mp hA
  obtain ⟨j, rfl⟩ := mem_pairEdges_iff.mp hB
  exact hne (eq_of_subset_of_card_le hsub (by simp))

/-- The *exact pair-transversal family* `T_m` on `Fin (2 * m)`, consisting of all subsets `F`
meeting every disjoint pair `pairEdge m i` in exactly one vertex. -/
def pairTransversals (m : ℕ) : Finset (Finset (Fin (2 * m))) :=
  {F : Finset (Fin (2 * m)) | ∀ i : Fin m, #(F ∩ pairEdge m i) = 1}

/-- Definitional unfolding of `Finset.pairTransversals`. -/
lemma pairTransversals_def (m : ℕ) :
    pairTransversals m =
      ({F : Finset (Fin (2 * m)) | ∀ i : Fin m, #(F ∩ pairEdge m i) = 1} :
        Finset (Finset (Fin (2 * m)))) := rfl

/-- Membership characterization for `Finset.pairTransversals`. -/
@[simp, grind =]
theorem mem_pairTransversals_iff {m : ℕ} {F : Finset (Fin (2 * m))} :
    F ∈ pairTransversals m ↔ ∀ i : Fin m, #(F ∩ pairEdge m i) = 1 := by
  rw [pairTransversals_def]; simp

/-- At `m = 0`, `pairTransversals 0 = {∅}`. -/
@[simp]
theorem pairTransversals_zero : pairTransversals 0 = {∅} := by
  ext F; simp only [mem_pairTransversals_iff, mem_singleton]
  exact ⟨fun _ ↦ by ext x; exact absurd x.2 (by omega), fun _ i ↦ absurd i.2 (by omega)⟩

/-- Every hyperedge `F ∈ pairTransversals m` has exact cardinality `m`. -/
theorem card_of_mem_pairTransversals {m : ℕ} {F : Finset (Fin (2 * m))}
    (hF : F ∈ pairTransversals m) : #F = m := by
  rw [mem_pairTransversals_iff] at hF; rw [card_eq_sum_card_inter_pairEdge F]; simp [hF]

/-- `pairTransversals m` is a Sperner antichain under set inclusion. -/
theorem isAntichain_pairTransversals (m : ℕ) :
    IsAntichain (· ⊆ ·) (pairTransversals m : Set (Finset (Fin (2 * m)))) :=
  fun A hA B hB hne hsub ↦ hne (eq_of_subset_of_card_le hsub
    (by rw [card_of_mem_pairTransversals hA, card_of_mem_pairTransversals hB]))

private def pairChoiceVertex (m : ℕ) (b : Bool) (i : Fin m) : Fin (2 * m) :=
  if b then ⟨2 * i.1 + 1, by omega⟩ else ⟨2 * i.1, by omega⟩

private def pairChoiceSet (m : ℕ) (b : Fin m → Bool) : Finset (Fin (2 * m)) :=
  Finset.univ.image fun i : Fin m ↦ pairChoiceVertex m (b i) i

private lemma pairChoiceVertex_mem_pairEdge (m : ℕ) (b : Bool) (i : Fin m) :
    pairChoiceVertex m b i ∈ pairEdge m i := by
  cases b <;> simp [pairChoiceVertex, pairEdge_def]

private lemma pairChoiceSet_inter_pairEdge (m : ℕ) (b : Fin m → Bool) (i : Fin m) :
    pairChoiceSet m b ∩ pairEdge m i = {pairChoiceVertex m (b i) i} := by
  ext v; simp only [pairChoiceSet, mem_inter, mem_image, mem_univ, true_and, mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨i, rfl⟩, pairChoiceVertex_mem_pairEdge m (b i) i⟩⟩
  rintro ⟨⟨j, rfl⟩, hvi⟩
  have hji : j = i := by
    ext
    have h1 := div_two_of_mem_pairEdge (pairChoiceVertex_mem_pairEdge m (b j) j)
    have h2 := div_two_of_mem_pairEdge hvi
    omega
  exact hji ▸ rfl

private lemma pairChoiceSet_mem_pairTransversals (m : ℕ) (b : Fin m → Bool) :
    pairChoiceSet m b ∈ pairTransversals m := by
  rw [mem_pairTransversals_iff]; intro i; rw [pairChoiceSet_inter_pairEdge, card_singleton]

private lemma pairChoiceSet_injective (m : ℕ) : Function.Injective (pairChoiceSet m) := by
  intro b₁ b₂ hEq; funext i
  have hinter := congrArg (· ∩ pairEdge m i) hEq
  rw [pairChoiceSet_inter_pairEdge, pairChoiceSet_inter_pairEdge, singleton_inj] at hinter
  cases h1 : b₁ i <;> cases h2 : b₂ i <;> first | rfl | (
    rw [h1, h2] at hinter; have hv := congrArg Fin.val hinter; simp [pairChoiceVertex] at hv)

private lemma eq_pairChoiceSet_of_mem_pairTransversals {m : ℕ} {F : Finset (Fin (2 * m))}
    (hF : F ∈ pairTransversals m) :
    F = pairChoiceSet m (fun i : Fin m ↦ decide ((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ∈ F)) := by
  let b : Fin m → Bool := fun i ↦ decide ((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ∈ F)
  suffices h : ∀ i : Fin m, F ∩ pairEdge m i = pairChoiceSet m b ∩ pairEdge m i by
    ext v
    have hvi := mem_pairEdge_div_two v
    have hv_iff : ∀ G : Finset (Fin (2 * m)), v ∈ G ↔ v ∈ G ∩ pairEdge m ⟨v.1 / 2, by omega⟩ :=
      fun G ↦ ⟨fun hvG ↦ mem_inter.mpr ⟨hvG, hvi⟩, fun hvG ↦ (mem_inter.mp hvG).1⟩
    rw [hv_iff F, hv_iff (pairChoiceSet m b), h]
  intro i
  rw [pairChoiceSet_inter_pairEdge]
  have hcard1 : #(F ∩ pairEdge m i) = 1 := (mem_pairTransversals_iff.mp hF) i
  refine (eq_of_subset_of_card_le ?_ (by rw [hcard1, card_singleton])).symm
  rw [singleton_subset_iff, mem_inter]
  by_cases hodd : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ∈ F
  · rw [show b i = true from decide_eq_true hodd]
    exact ⟨hodd, pairChoiceVertex_mem_pairEdge m true i⟩
  · rw [show b i = false from decide_eq_false hodd]
    obtain ⟨v, hv⟩ := card_pos.mp (hcard1 ▸ Nat.zero_lt_one)
    rw [mem_inter, pairEdge_def, mem_insert, mem_singleton] at hv
    rcases hv.2 with rfl | rfl
    · exact ⟨hv.1, pairChoiceVertex_mem_pairEdge m false i⟩
    · exact (hodd hv.1).elim

/-- `pairTransversals m` has exact cardinality `2 ^ m`. -/
@[simp]
theorem card_pairTransversals (m : ℕ) : #(pairTransversals m) = 2 ^ m := by
  have himg : pairTransversals m = Finset.univ.image (pairChoiceSet m) := by
    ext F; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun hF ↦ ⟨_, (eq_pairChoiceSet_of_mem_pairTransversals hF).symm⟩,
      fun ⟨b, hb⟩ ↦ hb ▸ pairChoiceSet_mem_pairTransversals m b⟩
  rw [himg, card_image_of_injective _ (pairChoiceSet_injective m), card_univ, Fintype.card_pi]; simp

/-- `pairTransversals m` is self-complementary: `(pairTransversals m)ᶜ = pairTransversals m`. -/
@[simp]
theorem complFamily_pairTransversals (m : ℕ) :
    (pairTransversals m).complFamily = pairTransversals m := by
  ext F; rw [mem_complFamily_iff, mem_pairTransversals_iff, mem_pairTransversals_iff]
  refine forall_congr' fun i ↦ ?_
  have hsum : #(F ∩ pairEdge m i) + #(Fᶜ ∩ pairEdge m i) = 2 := by
    have hunion : (F ∩ pairEdge m i) ∪ (Fᶜ ∩ pairEdge m i) = pairEdge m i := by
      ext v; simp only [mem_union, mem_inter, mem_compl]; tauto
    rw [← card_union_of_disjoint (disjoint_compl_right.mono inter_subset_left inter_subset_left),
      hunion, card_pairEdge]
  omega

/-- The transversal dual of `pairEdges m` is `pairTransversals m`. -/
theorem transversalDual_pairEdges (m : ℕ) :
    (pairEdges m).transversalDual = pairTransversals m := by
  ext T; rw [mem_transversalDual_iff, isMinimalTransversal_iff]
  have htr_iff : ∀ X : Finset (Fin (2 * m)),
      (pairEdges m).IsTransversal X ↔ ∀ i : Fin m, (X ∩ pairEdge m i).Nonempty := fun X ↦ by
    rw [isTransversal_iff]; simp only [mem_pairEdges_iff, forall_exists_index,
      forall_apply_eq_imp_iff]
  have hcard_ge : ∀ X : Finset (Fin (2 * m)), (pairEdges m).IsTransversal X → m ≤ #X :=
    fun X hX ↦ by
      rw [card_eq_sum_card_inter_pairEdge X]
      exact (by simp : m = ∑ _i : Fin m, 1).trans_le
        (sum_le_sum fun i _ ↦ card_pos.mpr ((htr_iff X).mp hX i))
  constructor
  · rintro ⟨hTtr, hTmin⟩
    have hne := (htr_iff T).mp hTtr
    let b : Fin m → Bool := fun i ↦ decide ((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T)
    let F : Finset (Fin (2 * m)) := pairChoiceSet m b
    have hFT : F ⊆ T := by
      intro v hv
      simp only [F, pairChoiceSet, mem_image, mem_univ, true_and] at hv
      obtain ⟨i, rfl⟩ := hv
      by_cases hodd : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T
      · simpa [b, pairChoiceVertex, decide_eq_true hodd] using hodd
      · obtain ⟨w, hw⟩ := hne i
        rw [mem_inter, pairEdge_def, mem_insert, mem_singleton] at hw
        rcases hw.2 with rfl | rfl
        · simpa [b, pairChoiceVertex, decide_eq_false hodd] using hw.1
        · exact (hodd hw.1).elim
    have hFmem : F ∈ pairTransversals m := pairChoiceSet_mem_pairTransversals m b
    have hFtr : (pairEdges m).IsTransversal F := (htr_iff F).mpr fun i ↦
      card_pos.mp ((mem_pairTransversals_iff.mp hFmem i).symm ▸ Nat.zero_lt_one)
    have hEq : F = T := by_contra fun hneFT ↦ hTmin F (hFT.ssubset_of_ne hneFT) hFtr
    exact hEq ▸ hFmem
  · intro hTmem
    refine ⟨(htr_iff T).mpr fun i ↦
      card_pos.mp ((mem_pairTransversals_iff.mp hTmem i).symm ▸ Nat.zero_lt_one),
      fun T' hssub hT'tr ↦ Nat.not_lt_of_ge (hcard_ge T' hT'tr)
        ((card_lt_card hssub).trans_eq (card_of_mem_pairTransversals hTmem))⟩

/-- The transversal dual of `pairTransversals m` is `pairEdges m`. -/
theorem transversalDual_pairTransversals (m : ℕ) :
    (pairTransversals m).transversalDual = pairEdges m := by
  rw [← transversalDual_pairEdges m,
    transversalDual_transversalDual_of_isAntichain (isAntichain_pairEdges m)]

/-- Minimal non-covered subsets (`complFamily.transversalDual`) of `pairTransversals m` are
precisely the disjoint pairs `pairEdges m`. -/
theorem complFamily_transversalDual_pairTransversals (m : ℕ) :
    (pairTransversals m).complFamily.transversalDual = pairEdges m := by
  rw [complFamily_pairTransversals, transversalDual_pairTransversals]

/-- For every `m : ℕ`, the Sperner family `pairTransversals m` is `2`-conformal. -/
theorem isConformal_two_pairTransversals (m : ℕ) :
    (pairTransversals m).IsConformal 2 := by
  rw [isConformal_iff_complFamily_transversalDual, complFamily_transversalDual_pairTransversals]
  intro S hS; obtain ⟨i, rfl⟩ := mem_pairEdges_iff.mp hS; rw [card_pairEdge]

private def evenPairVertices (m : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.image fun i : Fin m ↦ (⟨2 * i.1, by omega⟩ : Fin (2 * m))

private lemma card_evenPairVertices (m : ℕ) : #(evenPairVertices m) = m := by
  rw [evenPairVertices, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hEq; have hv := congrArg Fin.val hEq; dsimp at hv; ext; omega

private lemma shatters_evenPairVertices (m : ℕ) :
    (pairTransversals m).Shatters (evenPairVertices m) := by
  intro U hU
  let b : Fin m → Bool := fun i ↦ decide ((⟨2 * i.1, by omega⟩ : Fin (2 * m)) ∉ U)
  refine ⟨pairChoiceSet m b, pairChoiceSet_mem_pairTransversals m b, ?_⟩
  ext v
  simp only [mem_inter, evenPairVertices, pairChoiceSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    by_cases hbi : b j = true
    · have hv := congrArg Fin.val hj; simp [pairChoiceVertex, hbi] at hv; omega
    · have hbf : b j = false := Bool.eq_false_iff.mpr hbi
      have hji : j = i := by
        have hv := congrArg Fin.val hj; simp [pairChoiceVertex, hbf] at hv; ext; omega
      exact hji ▸ not_not.mp (of_decide_eq_false hbf)
  · intro hvU
    obtain ⟨i, rfl⟩ : ∃ i : Fin m, (⟨2 * i.1, by omega⟩ : Fin (2 * m)) = v := by
      simpa only [evenPairVertices, mem_image, mem_univ, true_and] using hU hvU
    have hbf : b i = false := decide_eq_false (not_not.mpr hvU)
    exact ⟨⟨i, rfl⟩, ⟨i, by simp [pairChoiceVertex, hbf]⟩⟩

/-- For every `m : ℕ`, the Sperner `2`-conformal family `pairTransversals m` has exact
Vapnik–Chervonenkis dimension `m`. -/
@[simp]
theorem vcDim_pairTransversals (m : ℕ) : (pairTransversals m).vcDim = m := by
  apply le_antisymm
  · rw [vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    have hpow : 2 ^ #S ≤ 2 ^ m := by
      have htr := shatters_iff_card_trace_eq.mp (mem_shatterer.mp hS)
      calc
        2 ^ #S = #((pairTransversals m).trace S) := htr.symm
        _ ≤ #(pairTransversals m) := card_trace_le_card (pairTransversals m) S
        _ = 2 ^ m := card_pairTransversals m
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  · exact (card_evenPairVertices m).symm.trans_le (shatters_evenPairVertices m).card_le_vcDim

/-- Whenever `1 ≤ m`, `pairTransversals m` is not `1`-conformal. -/
theorem not_isConformal_one_pairTransversals {m : ℕ} (hm : 1 ≤ m) :
    ¬ (pairTransversals m).IsConformal 1 := by
  rw [isConformal_iff_complFamily_transversalDual, complFamily_transversalDual_pairTransversals]
  intro h
  have hle := h (pairEdge m ⟨0, hm⟩) (mem_pairEdges_iff.mpr ⟨⟨0, hm⟩, rfl⟩)
  rw [card_pairEdge] at hle; omega

/-- Negative witness at `m = 1`: `pairTransversals 1` is `2`-conformal yet not `1`-conformal. -/
theorem not_isConformal_one_pairTransversals_one : ¬ (pairTransversals 1).IsConformal 1 :=
  not_isConformal_one_pairTransversals (le_refl 1)

/-- On `Fin 3`, the `2`-uniform complete hypergraph `{{0, 1}, {1, 2}, {0, 2}}` is a Sperner
antichain under inclusion. -/
theorem isAntichain_two_pairs_fin_three :
    IsAntichain (· ⊆ ·) (({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) :
      Set (Finset (Fin 3))) := by
  intro A hA B hB hne hsub
  simp only [mem_coe, mem_insert, mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    first | exact hne rfl | exact absurd hsub (by decide)

/-- On `Fin 3`, the `2`-uniform complete hypergraph `{{0, 1}, {1, 2}, {0, 2}}` is `3`-conformal. -/
theorem isConformal_three_two_pairs_fin_three :
    ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).IsConformal 3 := by
  simpa using isConformal_card_univ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3)))

/-- Negative witness on `Fin 3`: the `2`-uniform complete hypergraph `{{0, 1}, {1, 2}, {0, 2}}`
is not `2`-conformal. -/
theorem not_isConformal_two_pairs_fin_three :
    ¬ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).IsConformal 2 := by
  rw [isConformal_iff]; intro h
  have hle := h Finset.univ ⟨?_, ?_⟩
  · simp at hle
  · intro E hE hunivE
    have hcard : 3 ≤ #E := by simpa using card_le_card hunivE
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> revert hcard <;> decide
  · intro S' hssub
    obtain ⟨v, _, hvS'⟩ := exists_of_ssubset hssub
    fin_cases v
    · exact ⟨{1, 2}, by simp, fun x hx ↦ by fin_cases x <;> first | exact (hvS' hx).elim | simp⟩
    · exact ⟨{0, 2}, by simp, fun x hx ↦ by fin_cases x <;> first | exact (hvS' hx).elim | simp⟩
    · exact ⟨{0, 1}, by simp, fun x hx ↦ by fin_cases x <;> first | exact (hvS' hx).elim | simp⟩

/-- Combined sharpness witness on `Fin 3`: `{{0, 1}, {1, 2}, {0, 2}}` is Sperner and `3`-conformal,
yet not `2`-conformal. -/
theorem two_pairs_fin_three_sperner_conformal_three_not_two :
    IsAntichain (· ⊆ ·) (({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) :
        Set (Finset (Fin 3))) ∧
      ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).IsConformal 3 ∧
      ¬ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).IsConformal 2 :=
  ⟨isAntichain_two_pairs_fin_three, isConformal_three_two_pairs_fin_three,
    not_isConformal_two_pairs_fin_three⟩

/-- Separation witness on `Fin 3`: `{0}` is a sub-transversal of `{{0, 1}, {1, 2}}` that is not a
transversal. -/
theorem isSubtransversal_and_not_isTransversal_fin_three :
    ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).IsSubtransversal {0} ∧
      ¬ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).IsTransversal {0} := by
  refine ⟨?_, ?_⟩
  · rw [isSubtransversal_iff, transversalDual_sperner_pair_fin_three]
    exact ⟨{0, 2}, by simp, by simp⟩
  · rw [isTransversal_iff]; intro h
    obtain ⟨x, hx⟩ := h {1, 2} (by simp)
    fin_cases x <;> simp at hx

/-- Separation witness on `Fin 3`: `{0, 1}` is a transversal of `{{0, 1}, {1, 2}}` that is not a
sub-transversal. -/
theorem isTransversal_and_not_isSubtransversal_fin_three :
    ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).IsTransversal {0, 1} ∧
      ¬ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).IsSubtransversal {0, 1} := by
  refine ⟨?_, ?_⟩
  · rw [isTransversal_iff]; intro E hE
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · rw [isSubtransversal_iff, transversalDual_sperner_pair_fin_three]
    rintro ⟨E, hE, hsub⟩
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl
    · have h0 : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := hsub (by simp)
      revert h0; decide
    · have h1 : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := hsub (by simp)
      revert h1; decide

end PairTransversals

end Finset
