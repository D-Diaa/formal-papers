module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Compactification.StoneCech
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Dynamics.Amenable.TopologicallyAmenable

import TauCeti.GroupTheory.Amenable.Int

/-!
# Stone–Čech Boundary of a Set and Equivariant Pullback of Topological Amenability

This module develops the **Stone–Čech boundary** (corona) `Ultrafilter.Boundary Z` of an arbitrary
set `Z : Type u` directly on `Ultrafilter Z` without requiring a prior topology on `Z`, proves its
clopen-partition approximation property for continuous maps into pseudometric spaces, establishes
covariant functoriality along finite-fiber and injective maps together with left group actions and
comparison homeomorphisms to `StoneCech Z` in the discrete case, and proves equivariant pullback
and finite-index coset permanence for `MulAction.IsTopologicallyAmenable` under standard Lean
axioms.

## Main declarations

* `Ultrafilter.boundary`, `Ultrafilter.boundary_def`, `Ultrafilter.mem_boundary_iff`,
  `Ultrafilter.mem_boundary_iff_forall_finite`, `Ultrafilter.pure_notMem_boundary`,
  `Ultrafilter.boundary_eq_compl_range_pure`, `Ultrafilter.isClosed_boundary`:
  the Stone–Čech corona `{ω : Ultrafilter Z | (ω : Filter Z) ≤ Filter.cofinite}` inside
  `Ultrafilter Z`.
* `Ultrafilter.Boundary`, `Ultrafilter.instCompactSpaceBoundary`,
  `Ultrafilter.nonempty_boundary_iff`, `Ultrafilter.isEmpty_boundary_iff`:
  the compact Hausdorff totally disconnected subtype `↥(Ultrafilter.boundary Z)` and its
  nonemptiness characterization `Nonempty (Boundary Z) ↔ Infinite Z`.
* `Ultrafilter.basicClopen`, `Ultrafilter.isOpen_basicClopen`,
  `Ultrafilter.isClosed_basicClopen`, `Ultrafilter.isClopen_basicClopen`,
  `Ultrafilter.nonempty_basicClopen_iff`,
  `Ultrafilter.exists_disjoint_clopen_partition_of_continuous`:
  basic clopen subsets of `Boundary Z` and finite pairwise-disjoint infinite-set clopen
  approximations of continuous maps into pseudometric spaces.
* `Ultrafilter.map_mem_boundary`, `Ultrafilter.continuous_ultrafilterMap`,
  `Ultrafilter.Boundary.map`, `Ultrafilter.Boundary.isClosedEmbedding_map`,
  `Ultrafilter.Boundary.range_map_of_injective`:
  continuous functoriality of `Boundary` along finite-fiber maps and closed-clopen embeddings
  along injective maps.
* `Ultrafilter.smulUltrafilter`, `Ultrafilter.instMulActionBoundary`,
  `Ultrafilter.instContinuousConstSMulBoundary`, `Ultrafilter.Boundary.map_smul`,
  `Ultrafilter.stoneCechHomeomorph`, `Ultrafilter.stoneCechBoundaryHomeomorph`:
  induced left group actions on `Boundary Z` and canonical homeomorphisms with `StoneCech Z` and
  its compactification remainder for discrete `Z`.
* `MulAction.IsTopologicallyAmenable.of_equivariant_continuousMap`,
  `MulAction.IsTopologicallyAmenable.subMulAction`,
  `MulAction.IsTopologicallyAmenable.invariantSubspace`,
  `MulAction.finite_preimage_quotientMapOfLE`,
  `MulAction.IsTopologicallyAmenable.ultrafilterBoundary_quotient_of_finiteIndex`:
  equivariant continuous pullback and finite-index subgroup coset boundary permanence for
  topological amenability, together with concrete positive and negative witnesses on
  `Ultrafilter.Boundary ℕ` and `Ultrafilter.Boundary Bool`.
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace
open scoped Topology

universe u v w

namespace Ultrafilter

/-! ### 1. Stone–Čech boundary of a set -/

section BoundarySet

/-- The **Stone–Čech boundary** (corona) of a type `Z`, defined as the set of cofinite
(non-principal) ultrafilters on `Z`. -/
def boundary (Z : Type u) : Set (Ultrafilter Z) :=
  {ω : Ultrafilter Z | (ω : Filter Z) ≤ Filter.cofinite}

/-- Definitional unfolding of `Ultrafilter.boundary`. -/
theorem boundary_def (Z : Type u) :
    boundary Z = {ω : Ultrafilter Z | (ω : Filter Z) ≤ Filter.cofinite} := (rfl)

/-- Membership in `Ultrafilter.boundary Z` means being finer than `Filter.cofinite`. -/
@[simp, grind =]
theorem mem_boundary_iff {Z : Type u} {ω : Ultrafilter Z} :
    ω ∈ boundary Z ↔ (ω : Filter Z) ≤ Filter.cofinite := Iff.rfl

/-- An ultrafilter on `Z` lies in the Stone–Čech boundary if and only if it contains the
complement of every finite subset of `Z`. -/
theorem mem_boundary_iff_forall_finite {Z : Type u} {ω : Ultrafilter Z} :
    ω ∈ boundary Z ↔ ∀ s : Set Z, s.Finite → sᶜ ∈ ω := by
  rw [mem_boundary_iff]
  refine ⟨fun h s hs ↦ h hs.compl_mem_cofinite, fun h t ht ↦ ?_⟩
  have hmem : tᶜᶜ ∈ ω := h tᶜ (Filter.mem_cofinite.mp ht)
  rwa [compl_compl] at hmem

/-- Principal ultrafilters do not belong to the Stone–Čech boundary. -/
theorem pure_notMem_boundary {Z : Type u} (z : Z) :
    (pure z : Ultrafilter Z) ∉ boundary Z := by
  rw [mem_boundary_iff_forall_finite]
  intro h
  have hz : ({z}ᶜ : Set Z) ∈ (pure z : Ultrafilter Z) := h {z} (Set.finite_singleton z)
  exact (Ultrafilter.mem_pure.mp hz) rfl

/-- The Stone–Čech boundary `boundary Z` is the exact complement of the principal ultrafilters
`Set.range (pure : Z → Ultrafilter Z)`. -/
theorem boundary_eq_compl_range_pure (Z : Type u) :
    boundary Z = (Set.range (pure : Z → Ultrafilter Z))ᶜ := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_range, not_exists]
  refine ⟨fun hω z hz ↦ pure_notMem_boundary z (hz ▸ hω), fun hnot ↦ ?_⟩
  rw [mem_boundary_iff_forall_finite]
  intro s hs
  by_contra hsc
  have hsω : s ∈ ω := Ultrafilter.compl_notMem_iff.mp hsc
  obtain ⟨z, -, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hs hsω
  exact hnot z rfl

/-- The Stone–Čech boundary `boundary Z` is a closed subset of `Ultrafilter Z`. -/
theorem isClosed_boundary (Z : Type u) : IsClosed (boundary Z) := by
  have heq : boundary Z = ⋂ z : Z, {ω : Ultrafilter Z | ({z}ᶜ : Set Z) ∈ ω} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred]
    refine ⟨fun hω z ↦ (mem_boundary_iff_forall_finite.mp hω) {z} (Set.finite_singleton z),
      fun hz ↦ ?_⟩
    rw [boundary_eq_compl_range_pure]
    rintro ⟨z, rfl⟩
    exact (Ultrafilter.mem_pure.mp (hz z)) rfl
  rw [heq]
  exact isClosed_iInter fun z ↦ ultrafilter_isClosed_basic ({z}ᶜ)

/-- The **Stone–Čech boundary** `βZ \ Z` as a compact Hausdorff totally disconnected space. -/
abbrev Boundary (Z : Type u) : Type u := ↥(boundary Z)

/-- `Ultrafilter.Boundary Z` is compact as a closed subspace of the compact space
`Ultrafilter Z`. -/
instance instCompactSpaceBoundary (Z : Type u) : CompactSpace (Boundary Z) :=
  isCompact_iff_compactSpace.mp (isClosed_boundary Z).isCompact

/-- `Ultrafilter.Boundary Z` is nonempty if and only if `Z` is infinite. -/
theorem nonempty_boundary_iff (Z : Type u) :
    Nonempty (Boundary Z) ↔ Infinite Z := by
  refine ⟨fun ⟨ω⟩ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← not_finite_iff_infinite]
    intro hfin
    have hcompl : (Set.univ : Set Z)ᶜ ∈ ω.1 :=
      (mem_boundary_iff_forall_finite.mp ω.2) Set.univ Set.finite_univ
    rw [Set.compl_univ] at hcompl
    exact ω.1.empty_notMem hcompl
  · exact ⟨⟨Ultrafilter.of Filter.cofinite, Ultrafilter.of_le Filter.cofinite⟩⟩

/-- `Ultrafilter.Boundary Z` is empty if and only if `Z` is finite. -/
theorem isEmpty_boundary_iff (Z : Type u) :
    IsEmpty (Boundary Z) ↔ Finite Z := by
  rw [← not_nonempty_iff, nonempty_boundary_iff, not_infinite_iff_finite]

end BoundarySet

/-! ### 2. Functoriality along finite-fiber maps and basic clopen sets -/

section FunctorialityAndClopen

/-- Pushing a cofinite ultrafilter forward along a map with finite point-fibers yields a cofinite
ultrafilter. -/
theorem map_mem_boundary {Z₁ : Type u} {Z₂ : Type v} {f : Z₁ → Z₂}
    (hf : ∀ y : Z₂, (f ⁻¹' {y}).Finite) {ω : Ultrafilter Z₁} (hω : ω ∈ boundary Z₁) :
    ω.map f ∈ boundary Z₂ := by
  rw [mem_boundary_iff_forall_finite] at hω ⊢
  intro s hs
  have hpre : (f ⁻¹' s).Finite := by
    have heq : f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} := by ext x; simp
    rw [heq]
    exact hs.biUnion fun y _ ↦ hf y
  exact hω (f ⁻¹' s) hpre

/-- `Ultrafilter.map f` is continuous with respect to the Stone–Čech ultrafilter topologies. -/
theorem continuous_ultrafilterMap {Z₁ : Type u} {Z₂ : Type v} (f : Z₁ → Z₂) :
    Continuous (Ultrafilter.map f) := by
  rw [ultrafilterBasis_is_basis.continuous_iff]
  rintro _ ⟨s, rfl⟩
  exact ultrafilter_isOpen_basic (f ⁻¹' s)

/-- The basic clopen subset of `Ultrafilter.Boundary Z` associated to a subset `s : Set Z`. -/
def basicClopen {Z : Type u} (s : Set Z) : Set (Boundary Z) :=
  {ω : Boundary Z | s ∈ (ω.1 : Ultrafilter Z)}

/-- Definitional unfolding of `Ultrafilter.basicClopen`. -/
theorem basicClopen_def {Z : Type u} (s : Set Z) :
    basicClopen s = {ω : Boundary Z | s ∈ (ω.1 : Ultrafilter Z)} := (rfl)

/-- Membership in `Ultrafilter.basicClopen s`. -/
@[simp, grind =]
theorem mem_basicClopen_iff {Z : Type u} {s : Set Z} {ω : Boundary Z} :
    ω ∈ basicClopen s ↔ s ∈ (ω.1 : Ultrafilter Z) := Iff.rfl

/-- Every `basicClopen s` is open in `Boundary Z`. -/
theorem isOpen_basicClopen {Z : Type u} (s : Set Z) : IsOpen (basicClopen s) :=
  (ultrafilter_isOpen_basic s).preimage continuous_subtype_val

/-- Every `basicClopen s` is closed in `Boundary Z`. -/
theorem isClosed_basicClopen {Z : Type u} (s : Set Z) : IsClosed (basicClopen s) :=
  (ultrafilter_isClosed_basic s).preimage continuous_subtype_val

/-- Every `basicClopen s` is clopen in `Boundary Z`. -/
theorem isClopen_basicClopen {Z : Type u} (s : Set Z) : IsClopen (basicClopen s) :=
  ⟨isClosed_basicClopen s, isOpen_basicClopen s⟩

/-- Monotonicity of `Ultrafilter.basicClopen`. -/
theorem basicClopen_mono {Z : Type u} {s t : Set Z} (hst : s ⊆ t) :
    basicClopen s ⊆ basicClopen t :=
  fun _ hω ↦ Filter.mem_of_superset hω hst

/-- Complement law for `Ultrafilter.basicClopen`. -/
@[simp]
theorem basicClopen_compl {Z : Type u} (s : Set Z) :
    basicClopen sᶜ = (basicClopen s)ᶜ := by
  ext ω
  simp [Ultrafilter.compl_mem_iff_notMem]

/-- `basicClopen` maps `Set.univ` to `Set.univ`. -/
@[simp]
theorem basicClopen_univ (Z : Type u) :
    basicClopen (Set.univ : Set Z) = Set.univ := by
  ext ω
  simp only [mem_basicClopen_iff, Set.mem_univ, iff_true]
  exact Filter.univ_mem

/-- `basicClopen` maps `∅` to `∅`. -/
@[simp]
theorem basicClopen_empty (Z : Type u) :
    basicClopen (∅ : Set Z) = ∅ := by
  ext ω
  simp [ω.1.empty_notMem]

/-- `basicClopen` preserves binary intersections. -/
@[simp]
theorem basicClopen_inter {Z : Type u} (s t : Set Z) :
    basicClopen (s ∩ t) = basicClopen s ∩ basicClopen t := by
  ext ω
  simp only [mem_basicClopen_iff, Set.mem_inter_iff]
  exact Filter.inter_mem_iff

/-- `basicClopen` preserves binary unions. -/
@[simp]
theorem basicClopen_union {Z : Type u} (s t : Set Z) :
    basicClopen (s ∪ t) = basicClopen s ∪ basicClopen t := by
  ext ω
  simp [Ultrafilter.union_mem_iff]

/-- Disjoint subsets of `Z` induce disjoint basic clopen subsets of `Boundary Z`. -/
theorem disjoint_basicClopen_of_disjoint {Z : Type u} {s t : Set Z} (h : Disjoint s t) :
    Disjoint (basicClopen s) (basicClopen t) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← basicClopen_inter, h.eq_bot, Set.bot_eq_empty,
    basicClopen_empty]

/-- `basicClopen s` is nonempty in `Boundary Z` if and only if `s` is infinite. -/
theorem nonempty_basicClopen_iff {Z : Type u} {s : Set Z} :
    (basicClopen s).Nonempty ↔ s.Infinite := by
  refine ⟨fun ⟨ω, hω⟩ hsfin ↦ ?_, fun hsinf ↦ ?_⟩
  · have hsc : sᶜ ∈ ω.1 := (mem_boundary_iff_forall_finite.mp ω.2) s hsfin
    exact (Ultrafilter.compl_mem_iff_notMem.mp hsc) hω
  · have _ : Infinite ↥s := hsinf.to_subtype
    obtain ⟨ω₀⟩ := (nonempty_boundary_iff ↥s).mpr inferInstance
    have hval_fin : ∀ z : Z, ((Subtype.val : ↥s → Z) ⁻¹' {z}).Finite :=
      fun _ ↦ Set.Subsingleton.finite fun _ hx₁ _ hx₂ ↦ Subtype.ext (hx₁.trans hx₂.symm)
    refine ⟨⟨ω₀.1.map Subtype.val, map_mem_boundary hval_fin ω₀.2⟩, ?_⟩
    rw [mem_basicClopen_iff, Ultrafilter.mem_map]
    have hpre : (Subtype.val : ↥s → Z) ⁻¹' s = Set.univ := by ext x; simp
    rw [hpre]
    exact Filter.univ_mem

/-- `basicClopen s` is empty in `Boundary Z` if and only if `s` is finite. -/
theorem basicClopen_eq_empty_iff {Z : Type u} {s : Set Z} :
    basicClopen s = ∅ ↔ s.Finite := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_basicClopen_iff, Set.not_infinite]

private lemma exists_basicClopen_diam_lt {Z : Type u} {E : Type v} [PseudoMetricSpace E]
    (f : C(Boundary Z, E)) {ε : ℝ} (hε : 0 < ε) (ω : Boundary Z) :
    ∃ S : Set Z, ω ∈ basicClopen S ∧
      ∀ ω₁ ∈ basicClopen S, ∀ ω₂ ∈ basicClopen S, dist (f ω₁) (f ω₂) < ε := by
  have hopen : IsOpen (f ⁻¹' Metric.ball (f ω) (ε / 2)) :=
    Metric.isOpen_ball.preimage f.continuous
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUopen, hUeq⟩ := hopen
  have hωU : ω.1 ∈ U := by
    have hmem : ω ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact Metric.mem_ball_self (half_pos hε)
    exact hmem
  obtain ⟨_, ⟨S, rfl⟩, hωS, hSU⟩ :=
    ultrafilterBasis_is_basis.isOpen_iff.mp hUopen ω.1 hωU
  refine ⟨S, hωS, fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
  have h₁ : f ω₁ ∈ Metric.ball (f ω) (ε / 2) := by
    have hmem : ω₁ ∈ Subtype.val ⁻¹' U := hSU hω₁
    rwa [hUeq] at hmem
  have h₂ : f ω₂ ∈ Metric.ball (f ω) (ε / 2) := by
    have hmem : ω₂ ∈ Subtype.val ⁻¹' U := hSU hω₂
    rwa [hUeq] at hmem
  calc
    dist (f ω₁) (f ω₂) ≤ dist (f ω₁) (f ω) + dist (f ω) (f ω₂) := dist_triangle _ _ _
    _ = dist (f ω₁) (f ω) + dist (f ω₂) (f ω) := by rw [dist_comm (f ω) (f ω₂)]
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp h₁) (Metric.mem_ball.mp h₂)
    _ = ε := add_halves ε

/-- **Clopen partition approximation on the Stone–Čech boundary**: for every continuous map
`f : C(Boundary Z, E)` into a pseudometric space and every `ε > 0`, there exist finitely many
pairwise disjoint infinite subsets `A₀, …, A_{r-1} ⊆ Z` with finite complement
`Z \ ⋃ i, A i` such that `f` has oscillation strictly less than `ε` on each `basicClopen (A i)`. -/
theorem exists_disjoint_clopen_partition_of_continuous
    {Z : Type u} {E : Type v} [PseudoMetricSpace E]
    (f : C(Boundary Z, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (A : Fin r → Set Z),
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ i, (A i).Infinite) ∧
      (Set.univ \ ⋃ i, A i).Finite ∧
      ∀ i, ∀ ω₁ ∈ basicClopen (A i), ∀ ω₂ ∈ basicClopen (A i), dist (f ω₁) (f ω₂) < ε := by
  classical
  choose S hS_mem hS_diam using exists_basicClopen_diam_lt f hε
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun ω : Boundary Z ↦ basicClopen (S ω))
    (fun ω ↦ isOpen_basicClopen (S ω))
    (fun ω _ ↦ Set.mem_iUnion.mpr ⟨ω, hS_mem ω⟩)
  let m : ℕ := t.card
  let e₁ : t ≃ Fin m := t.equivFin
  let S' : Fin m → Set Z := fun k ↦ S (e₁.symm k).1
  let B : Fin m → Set Z := fun k ↦ S' k \ ⋃ j ∈ Finset.univ.filter (· < k), S' j
  have hB_sub : ∀ k, B k ⊆ S' k := fun _ ↦ Set.sdiff_subset
  have hB_disj : Pairwise (fun k₁ k₂ : Fin m ↦ Disjoint (B k₁) (B k₂)) := by
    intro k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₂.2 ?_
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hlt⟩) (hB_sub k₁ hz₁)
    · refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₁.2 ?_
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hgt⟩) (hB_sub k₂ hz₂)
  have hB_union : (⋃ k : Fin m, B k) = ⋃ k : Fin m, S' k := by
    refine Set.Subset.antisymm (Set.iUnion_mono hB_sub) fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    let hits : Finset (Fin m) := Finset.univ.filter fun j ↦ z ∈ S' j
    have hhits : hits.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ : Fin m := hits.min' hhits
    have hk₀_mem : z ∈ S' k₀ := (Finset.mem_filter.mp (hits.min'_mem hhits)).2
    refine Set.mem_iUnion.mpr ⟨k₀, hk₀_mem, ?_⟩
    intro hlt_mem
    obtain ⟨j, hj_lt, hjS⟩ := Set.mem_iUnion₂.mp hlt_mem
    exact not_le_of_gt (Finset.mem_filter.mp hj_lt).2
      (hits.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS⟩))
  have hcompl_S'_fin : (Set.univ \ ⋃ k : Fin m, S' k).Finite := by
    rw [← basicClopen_eq_empty_iff]
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hmem
    obtain ⟨x, hx_t, hx_ω⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ ω))
    let k : Fin m := e₁ ⟨x, hx_t⟩
    have hkS : S' k ∈ ω.1 := by
      have heq : (e₁.symm k).1 = x := by simp [k]
      simpa [S', heq] using hx_ω
    have huniv : (⋃ j : Fin m, S' j) ∈ ω.1 :=
      Filter.mem_of_superset hkS (Set.subset_iUnion S' k)
    have hdisj_mem : (Set.univ \ ⋃ j : Fin m, S' j) ∩ (⋃ j : Fin m, S' j) ∈ ω.1 :=
      Filter.inter_mem hmem huniv
    rw [Set.sdiff_inter_self] at hdisj_mem
    exact ω.1.empty_notMem hdisj_mem
  let idx : Finset (Fin m) := Finset.univ.filter fun k ↦ (B k).Infinite
  let r : ℕ := idx.card
  let e₂ : idx ≃ Fin r := idx.equivFin
  let A : Fin r → Set Z := fun i ↦ B (e₂.symm i).1
  refine ⟨r, A, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hB_disj fun hval ↦ hij (e₂.symm.injective (Subtype.ext hval))
  · intro i
    exact (Finset.mem_filter.mp (e₂.symm i).2).2
  · have hsub : (Set.univ \ ⋃ i : Fin r, A i) ⊆
        (Set.univ \ ⋃ k : Fin m, B k) ∪
          ⋃ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ (B k).Infinite), B k := by
      intro z hz
      by_cases hzB : z ∈ ⋃ k : Fin m, B k
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzB
        by_cases hinf : (B k).Infinite
        · exfalso
          apply hz.2
          let i : Fin r := e₂ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hinf⟩⟩
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          have heq : (e₂.symm i).1 = k := by simp [i]
          simpa [A, heq] using hk
        · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hinf⟩) hk)
      · exact Or.inl ⟨Set.mem_univ z, hzB⟩
    refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
    · rwa [hB_union]
    · refine Finset.finite_toSet _ |>.biUnion fun k hk ↦ ?_
      exact Set.not_infinite.mp (Finset.mem_filter.mp hk).2
  · intro i ω₁ hω₁ ω₂ hω₂
    exact hS_diam _ _ (basicClopen_mono (hB_sub _) hω₁) _ (basicClopen_mono (hB_sub _) hω₂)

namespace Boundary

/-- Functorial continuous map `Boundary Z₁ → Boundary Z₂` induced by a map `f : Z₁ → Z₂` with
finite point-fibers. -/
def map {Z₁ : Type u} {Z₂ : Type v} (f : Z₁ → Z₂)
    (hf : ∀ y : Z₂, (f ⁻¹' {y}).Finite) : C(Boundary Z₁, Boundary Z₂) where
  toFun ω := ⟨ω.1.map f, map_mem_boundary hf ω.2⟩
  continuous_toFun :=
    ((continuous_ultrafilterMap f).comp continuous_subtype_val).subtype_mk fun ω ↦
      map_mem_boundary hf ω.2

/-- Underlying ultrafilter of `Ultrafilter.Boundary.map f hf ω`. -/
@[simp, grind =]
theorem coe_map_apply {Z₁ : Type u} {Z₂ : Type v} (f : Z₁ → Z₂)
    (hf : ∀ y : Z₂, (f ⁻¹' {y}).Finite) (ω : Boundary Z₁) :
    ((Boundary.map f hf ω : Boundary Z₂) : Ultrafilter Z₂) = ω.1.map f := (rfl)

/-- Set membership in `Ultrafilter.Boundary.map f hf ω`. -/
theorem mem_map_apply_iff {Z₁ : Type u} {Z₂ : Type v} (f : Z₁ → Z₂)
    (hf : ∀ y : Z₂, (f ⁻¹' {y}).Finite) (ω : Boundary Z₁) (s : Set Z₂) :
    s ∈ ((Boundary.map f hf ω : Boundary Z₂) : Ultrafilter Z₂) ↔ f ⁻¹' s ∈ ω.1 := Iff.rfl

/-- `Ultrafilter.Boundary.map` preserves the identity map. -/
@[simp]
theorem map_id (Z : Type u)
    (hid : ∀ z : Z, ((id : Z → Z) ⁻¹' {z}).Finite := fun z ↦ Set.finite_singleton z) :
    Boundary.map (id : Z → Z) hid = ContinuousMap.id (Boundary Z) := by
  ext1 ω
  exact Subtype.ext (Ultrafilter.map_id ω.1)

/-- `Ultrafilter.Boundary.map` commutes with composition of finite-fiber maps. -/
theorem map_comp {Z₁ : Type u} {Z₂ : Type v} {Z₃ : Type w}
    {f : Z₁ → Z₂} {g : Z₂ → Z₃}
    (hf : ∀ y : Z₂, (f ⁻¹' {y}).Finite) (hg : ∀ z : Z₃, (g ⁻¹' {z}).Finite)
    (hcomp : ∀ z : Z₃, ((g ∘ f) ⁻¹' {z}).Finite := fun z ↦ by
      have heq : (g ∘ f) ⁻¹' {z} = ⋃ y ∈ g ⁻¹' {z}, f ⁻¹' {y} := by ext x; simp
      rw [heq]
      exact (hg z).biUnion fun y _ ↦ hf y) :
    Boundary.map (g ∘ f) hcomp = (Boundary.map g hg).comp (Boundary.map f hf) := by
  ext1 ω
  refine Subtype.ext ?_
  ext s
  rfl

/-- An injective map `f : Z₁ → Z₂` induces a closed topological embedding
`Boundary.map f _ : Boundary Z₁ → Boundary Z₂`. -/
theorem isClosedEmbedding_map {Z₁ : Type u} {Z₂ : Type v} {f : Z₁ → Z₂}
    (hf : Function.Injective f)
    (hf_fin : ∀ y : Z₂, (f ⁻¹' {y}).Finite :=
      fun _ ↦ Set.Subsingleton.finite fun _ hx₁ _ hx₂ ↦ hf (hx₁.trans hx₂.symm)) :
    Topology.IsClosedEmbedding (Boundary.map f hf_fin) := by
  refine (Boundary.map f hf_fin).continuous.isClosedEmbedding fun ω₁ ω₂ h ↦ Subtype.ext ?_
  have hval : ω₁.1.map f = ω₂.1.map f := congrArg Subtype.val h
  ext s
  have h1 : f '' s ∈ ω₁.1.map f ↔ f '' s ∈ ω₂.1.map f := by rw [hval]
  simpa only [Ultrafilter.mem_map, hf.preimage_image] using h1

/-- For an injective map `f : Z₁ → Z₂`, the range of `Boundary.map f _` is the basic clopen set
`basicClopen (Set.range f)`. -/
theorem range_map_of_injective {Z₁ : Type u} {Z₂ : Type v} {f : Z₁ → Z₂}
    (hf : Function.Injective f)
    (hf_fin : ∀ y : Z₂, (f ⁻¹' {y}).Finite :=
      fun _ ↦ Set.Subsingleton.finite fun _ hx₁ _ hx₂ ↦ hf (hx₁.trans hx₂.symm)) :
    Set.range (Boundary.map f hf_fin) =
      {ω : Boundary Z₂ | Set.range f ∈ (ω.1 : Ultrafilter Z₂)} := by
  ext ω
  simp only [Set.mem_range, Set.mem_ofPred]
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro ⟨ω₀, rfl⟩
    rw [coe_map_apply, Ultrafilter.mem_map]
    have hpre : f ⁻¹' Set.range f = Set.univ := by ext x; simp
    rw [hpre]
    exact Filter.univ_mem
  · classical
    obtain ⟨_, ⟨z₀, -⟩⟩ := ω.1.nonempty_of_mem hr
    let g : Z₂ → Z₁ := fun y ↦ if hy : y ∈ Set.range f then hy.choose else z₀
    have hfg : ∀ y ∈ Set.range f, f (g y) = y := fun y hy ↦ by
      simp only [g, hy, ↓reduceDIte]
      exact hy.choose_spec
    have hgf : ∀ x : Z₁, g (f x) = x := fun x ↦ hf (hfg (f x) ⟨x, rfl⟩)
    let ω₀ : Ultrafilter Z₁ := ω.1.map g
    have hω₀_bd : ω₀ ∈ boundary Z₁ := by
      rw [mem_boundary_iff_forall_finite]
      intro s hs
      rw [Ultrafilter.mem_map]
      have hsc : (f '' s)ᶜ ∈ ω.1 := (mem_boundary_iff_forall_finite.mp ω.2) (f '' s) (hs.image f)
      refine Filter.mem_of_superset (Filter.inter_mem hr hsc) ?_
      rintro _ ⟨⟨x, rfl⟩, hxnot⟩
      change g (f x) ∈ sᶜ
      rw [hgf x]
      exact fun hxs ↦ hxnot ⟨x, hxs, rfl⟩
    refine ⟨⟨ω₀, hω₀_bd⟩, Subtype.ext ?_⟩
    ext s
    simp only [coe_map_apply, ω₀, Ultrafilter.mem_map]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · refine Filter.mem_of_superset (Filter.inter_mem hr hs) fun y ⟨hyr, hys⟩ ↦ ?_
      have hgy : f (g y) ∈ s := hys
      rwa [hfg y hyr] at hgy
    · refine Filter.mem_of_superset (Filter.inter_mem hr hs) fun y ⟨hyr, hys⟩ ↦ ?_
      change f (g y) ∈ s
      rwa [hfg y hyr]

end Boundary

end FunctorialityAndClopen

/-! ### 3. Group actions and comparison with `StoneCech` -/

section GroupActionAndStoneCech

/-- Action of a scalar `g : G` on an ultrafilter `ω : Ultrafilter Z` via
`Ultrafilter.map (g • ·)`. -/
def smulUltrafilter {G : Type*} {Z : Type u} [SMul G Z] (g : G) (ω : Ultrafilter Z) :
    Ultrafilter Z :=
  ω.map (g • ·)

/-- Definitional unfolding of `Ultrafilter.smulUltrafilter`. -/
theorem smulUltrafilter_def {G : Type*} {Z : Type u} [SMul G Z] (g : G) (ω : Ultrafilter Z) :
    smulUltrafilter g ω = ω.map (g • ·) := (rfl)

/-- Membership in `Ultrafilter.smulUltrafilter g ω`. -/
@[simp, grind =]
theorem mem_smulUltrafilter_iff {G : Type*} {Z : Type u} [SMul G Z]
    {g : G} {ω : Ultrafilter Z} {s : Set Z} :
    s ∈ smulUltrafilter g ω ↔ (g • ·) ⁻¹' s ∈ ω := Iff.rfl

/-- `Ultrafilter.smulUltrafilter` on principal ultrafilters commutes with `pure`. -/
@[simp]
theorem smulUltrafilter_pure {G : Type*} {Z : Type u} [SMul G Z] (g : G) (z : Z) :
    smulUltrafilter g (pure z) = pure (g • z) :=
  Ultrafilter.map_pure (g • ·) z

/-- `Ultrafilter.smulUltrafilter` is continuous on `Ultrafilter Z`. -/
theorem continuous_smulUltrafilter {G : Type*} {Z : Type u} [SMul G Z] (g : G) :
    Continuous (smulUltrafilter g : Ultrafilter Z → Ultrafilter Z) :=
  continuous_ultrafilterMap (g • ·)

/-- `Ultrafilter.smulUltrafilter` by a group element preserves `Ultrafilter.boundary Z`. -/
theorem smulUltrafilter_mem_boundary {G : Type*} {Z : Type u} [Group G] [MulAction G Z]
    (g : G) {ω : Ultrafilter Z} (hω : ω ∈ boundary Z) :
    smulUltrafilter g ω ∈ boundary Z :=
  map_mem_boundary (fun _ ↦ Set.Subsingleton.finite fun _ hx₁ _ hx₂ ↦
    MulAction.injective g (hx₁.trans hx₂.symm)) hω

/-- `Ultrafilter.smulUltrafilter` by `1` is the identity. -/
@[simp]
theorem smulUltrafilter_one {G : Type*} {Z : Type u} [Monoid G] [MulAction G Z]
    (ω : Ultrafilter Z) :
    smulUltrafilter (1 : G) ω = ω := by
  ext s
  simp

/-- Composition law for `Ultrafilter.smulUltrafilter`. -/
@[simp]
theorem smulUltrafilter_mul {G : Type*} {Z : Type u} [Monoid G] [MulAction G Z]
    (g₁ g₂ : G) (ω : Ultrafilter Z) :
    smulUltrafilter (g₁ * g₂) ω = smulUltrafilter g₁ (smulUltrafilter g₂ ω) := by
  ext s
  simp [Set.preimage_preimage, mul_smul]

/-- Induced left `G`-action on the Stone–Čech boundary `Ultrafilter.Boundary Z`. -/
instance instMulActionBoundary {G : Type*} {Z : Type u} [Group G] [MulAction G Z] :
    MulAction G (Boundary Z) where
  smul g ω := ⟨smulUltrafilter g ω.1, smulUltrafilter_mem_boundary g ω.2⟩
  one_smul ω := Subtype.ext (smulUltrafilter_one ω.1)
  mul_smul g₁ g₂ ω := Subtype.ext (smulUltrafilter_mul g₁ g₂ ω.1)

/-- Underlying ultrafilter of `g • ω` in `Ultrafilter.Boundary Z`. -/
@[simp, grind =]
theorem coe_smul_boundary {G : Type*} {Z : Type u} [Group G] [MulAction G Z]
    (g : G) (ω : Boundary Z) :
    ((g • ω : Boundary Z) : Ultrafilter Z) = smulUltrafilter g ω.1 := (rfl)

/-- The induced left `G`-action on `Ultrafilter.Boundary Z` acts by homeomorphisms (continuous
scalar multiplication). -/
instance instContinuousConstSMulBoundary {G : Type*} {Z : Type u} [Group G] [MulAction G Z] :
    ContinuousConstSMul G (Boundary Z) where
  continuous_const_smul g :=
    ((continuous_smulUltrafilter g).comp continuous_subtype_val).subtype_mk fun ω ↦
      smulUltrafilter_mem_boundary g ω.2

/-- Any `G`-equivariant finite-fiber map `f : Z₁ → Z₂` induces a `G`-equivariant continuous map
`Boundary.map f hf : C(Boundary Z₁, Boundary Z₂)`. -/
theorem Boundary.map_smul {G : Type*} {Z₁ : Type u} {Z₂ : Type v}
    [Group G] [MulAction G Z₁] [MulAction G Z₂]
    {f : Z₁ → Z₂} (hf : ∀ y : Z₂, (f ⁻¹' {y}).Finite)
    (hequiv : ∀ (g : G) (z : Z₁), f (g • z) = g • f z) (g : G) (ω : Boundary Z₁) :
    Boundary.map f hf (g • ω) = g • Boundary.map f hf ω := by
  refine Subtype.ext ?_
  ext s
  simp only [Boundary.coe_map_apply, coe_smul_boundary, mem_smulUltrafilter_iff,
    Ultrafilter.mem_map]
  have hpre : (fun x : Z₁ ↦ g • x) ⁻¹' (f ⁻¹' s) = f ⁻¹' ((fun y : Z₂ ↦ g • y) ⁻¹' s) := by
    ext z
    simp [hequiv]
  rw [hpre]

/-- For a discrete topological space `Z`, `Ultrafilter Z` is canonically homeomorphic to
`StoneCech Z` via `Ultrafilter.extend stoneCechUnit`. -/
def stoneCechHomeomorph (Z : Type u) [TopologicalSpace Z] [DiscreteTopology Z] :
    Ultrafilter Z ≃ₜ StoneCech Z := by
  refine Homeomorph.mk
    ⟨Ultrafilter.extend (stoneCechUnit : Z → StoneCech Z),
      stoneCechExtend (continuous_of_discreteTopology (f := (pure : Z → Ultrafilter Z))), ?_, ?_⟩
    (continuous_ultrafilter_extend _) (continuous_stoneCechExtend _)
  · intro ω
    have hEq : stoneCechExtend (continuous_of_discreteTopology (f := (pure : Z → Ultrafilter Z))) ∘
        Ultrafilter.extend (stoneCechUnit : Z → StoneCech Z) = id := by
      refine Continuous.ext_on denseRange_pure
        ((continuous_stoneCechExtend _).comp (continuous_ultrafilter_extend _)) continuous_id ?_
      rintro _ ⟨z, rfl⟩
      simp [ultrafilter_extend_pure, stoneCechExtend_stoneCechUnit]
    exact congrFun hEq ω
  · intro x
    have hEq : Ultrafilter.extend (stoneCechUnit : Z → StoneCech Z) ∘
        stoneCechExtend (continuous_of_discreteTopology (f := (pure : Z → Ultrafilter Z))) = id :=
      stoneCech_hom_ext ((continuous_ultrafilter_extend _).comp (continuous_stoneCechExtend _))
        continuous_id (by ext z; simp [stoneCechExtend_stoneCechUnit, ultrafilter_extend_pure])
    exact congrFun hEq x

/-- `stoneCechHomeomorph Z` sends `pure z` to `stoneCechUnit z`. -/
@[simp]
theorem stoneCechHomeomorph_pure {Z : Type u} [TopologicalSpace Z] [DiscreteTopology Z] (z : Z) :
    stoneCechHomeomorph Z (pure z) = stoneCechUnit z :=
  ultrafilter_extend_pure stoneCechUnit z

/-- `(stoneCechHomeomorph Z).symm` sends `stoneCechUnit z` to `pure z`. -/
@[simp]
theorem stoneCechHomeomorph_symm_stoneCechUnit {Z : Type u} [TopologicalSpace Z]
    [DiscreteTopology Z] (z : Z) :
    (stoneCechHomeomorph Z).symm (stoneCechUnit z) = pure z :=
  stoneCechExtend_stoneCechUnit
    (continuous_of_discreteTopology (f := (pure : Z → Ultrafilter Z))) z

/-- Equivariance of `stoneCechHomeomorph Z` with respect to `smulUltrafilter` and
`stoneCechExtend` on discrete `Z`. -/
theorem stoneCechHomeomorph_smulUltrafilter {G : Type*} {Z : Type u}
    [TopologicalSpace Z] [DiscreteTopology Z] [SMul G Z] (g : G) (ω : Ultrafilter Z) :
    stoneCechHomeomorph Z (smulUltrafilter g ω) =
      stoneCechExtend (continuous_of_discreteTopology (f := fun z : Z ↦ stoneCechUnit (g • z)))
        (stoneCechHomeomorph Z ω) := by
  have hEq : (fun u : Ultrafilter Z ↦ stoneCechHomeomorph Z (smulUltrafilter g u)) =
      fun u : Ultrafilter Z ↦
        stoneCechExtend (continuous_of_discreteTopology (f := fun z : Z ↦ stoneCechUnit (g • z)))
          (stoneCechHomeomorph Z u) := by
    refine Continuous.ext_on denseRange_pure
      ((stoneCechHomeomorph Z).continuous.comp (continuous_smulUltrafilter g))
      ((continuous_stoneCechExtend _).comp (stoneCechHomeomorph Z).continuous) ?_
    rintro _ ⟨z, rfl⟩
    simp [stoneCechExtend_stoneCechUnit]
  exact congrFun hEq ω

/-- For a discrete topological space `Z`, `Ultrafilter.Boundary Z` is canonically homeomorphic to
the Stone–Čech compactification remainder `compactificationRemainder stoneCechUnit`. -/
def stoneCechBoundaryHomeomorph (Z : Type u) [TopologicalSpace Z] [DiscreteTopology Z] :
    Boundary Z ≃ₜ ↥(TopologicalSpace.compactificationRemainder (stoneCechUnit : Z → StoneCech Z)) :=
  Homeomorph.subtype (stoneCechHomeomorph Z) <| by
    intro ω
    rw [boundary_eq_compl_range_pure, TopologicalSpace.compactificationRemainder_def,
      Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_range, Set.mem_range]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (stoneCechHomeomorph_pure z).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      exact (stoneCechHomeomorph_symm_stoneCechUnit z).symm.trans
        ((congrArg (stoneCechHomeomorph Z).symm hz).trans
          ((stoneCechHomeomorph Z).symm_apply_apply ω))

/-- Underlying evaluation of `Ultrafilter.stoneCechBoundaryHomeomorph`. -/
@[simp]
theorem coe_stoneCechBoundaryHomeomorph {Z : Type u} [TopologicalSpace Z] [DiscreteTopology Z]
    (ω : Boundary Z) :
    (stoneCechBoundaryHomeomorph Z ω : StoneCech Z) = stoneCechHomeomorph Z ω.1 := (rfl)

/-- Equivariance of `stoneCechBoundaryHomeomorph Z` with respect to the induced group action on
`Boundary Z` and `stoneCechExtend` on `StoneCech Z`. -/
theorem coe_stoneCechBoundaryHomeomorph_smul {G : Type*} {Z : Type u}
    [TopologicalSpace Z] [DiscreteTopology Z] [Group G] [MulAction G Z]
    (g : G) (ω : Boundary Z) :
    (stoneCechBoundaryHomeomorph Z (g • ω) : StoneCech Z) =
      stoneCechExtend (continuous_of_discreteTopology (f := fun z : Z ↦ stoneCechUnit (g • z)))
        (stoneCechBoundaryHomeomorph Z ω) := by
  rw [coe_stoneCechBoundaryHomeomorph, coe_stoneCechBoundaryHomeomorph, coe_smul_boundary]
  exact stoneCechHomeomorph_smulUltrafilter g ω.1

end GroupActionAndStoneCech

end Ultrafilter

/-! ### 4. Equivariant pullback and coset boundary permanence for topological amenability -/

namespace MulAction

section PullbackPermanence

/-- **Equivariant continuous pullback of topological amenability**: if `G` acts topologically
amenably on `Y` and `φ : C(X, Y)` is `G`-equivariant, then `G` acts topologically amenably on
`X`. -/
theorem IsTopologicallyAmenable.of_equivariant_continuousMap
    {G : Type u} {X : Type v} {Y : Type w}
    [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hY : IsTopologicallyAmenable G Y) (φ : C(X, Y))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    IsTopologicallyAmenable G X := by
  rw [isTopologicallyAmenable_iff] at hY ⊢
  obtain ⟨μ, hprob, hlim⟩ := hY
  refine ⟨fun n ↦ (μ n).comp φ, fun n x ↦ hprob n (φ x), fun g ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim g ε hε
  refine ⟨N, fun n hn x ↦ ?_⟩
  simp only [ContinuousMap.comp_apply, hφ g x]
  exact hN n hn (φ x)

/-- Topological amenability passes to any `G`-invariant `SubMulAction G Y`. -/
theorem IsTopologicallyAmenable.subMulAction
    {G : Type u} {Y : Type v} [Group G] [TopologicalSpace Y] [MulAction G Y]
    (hY : IsTopologicallyAmenable G Y) (S : SubMulAction G Y) :
    IsTopologicallyAmenable G S :=
  hY.of_equivariant_continuousMap ⟨Subtype.val, continuous_subtype_val⟩ fun _ _ ↦ rfl

/-- Restricted `MulAction G ↥S` on an invariant subset `S : Set Y`. -/
@[instance_reducible]
def restrictSet {G : Type u} {Y : Type v} [Group G] [MulAction G Y]
    (S : Set Y) (hS : ∀ g : G, ∀ y ∈ S, g • y ∈ S) : MulAction G ↥S :=
  (SubMulAction.mk S hS).mulAction

/-- Coercion compatibility for `MulAction.restrictSet`. -/
@[simp, grind =]
theorem coe_restrictSet_smul {G : Type u} {Y : Type v} [Group G] [MulAction G Y]
    {S : Set Y} (hS : ∀ g : G, ∀ y ∈ S, g • y ∈ S) (g : G) (y : ↥S) :
    ((let _ := restrictSet S hS; g • y) : Y) = g • (y : Y) := (rfl)

/-- Topological amenability passes to any `G`-invariant subspace `S : Set Y`. -/
theorem IsTopologicallyAmenable.invariantSubspace
    {G : Type u} {Y : Type v} [Group G] [TopologicalSpace Y] [MulAction G Y]
    (hY : IsTopologicallyAmenable G Y) (S : Set Y)
    (hS : ∀ g : G, ∀ y ∈ S, g • y ∈ S) :
    @IsTopologicallyAmenable G ↥S _ _ (restrictSet S hS) := by
  let _ : MulAction G ↥S := restrictSet S hS
  exact hY.of_equivariant_continuousMap ⟨Subtype.val, continuous_subtype_val⟩ fun _ _ ↦ rfl

private lemma quotientMapOfLE_smul {G : Type u} [Group G] {H₀ H : Subgroup G}
    (hle : H₀ ≤ H) (g : G) (x : G ⧸ H₀) :
    Subgroup.quotientMapOfLE hle (g • x) = g • Subgroup.quotientMapOfLE hle x :=
  Quotient.inductionOn' x fun _ ↦ rfl

/-- When `H₀ ≤ H` has finite relative index `[H : H₀] < ∞` (`(H₀.subgroupOf H).FiniteIndex`), every
fiber of `Subgroup.quotientMapOfLE hle : G ⧸ H₀ → G ⧸ H` is finite. -/
theorem finite_preimage_quotientMapOfLE {G : Type u} [Group G] {H₀ H : Subgroup G}
    (hle : H₀ ≤ H) [(H₀.subgroupOf H).FiniteIndex] (y : G ⧸ H) :
    (Subgroup.quotientMapOfLE hle ⁻¹' {y}).Finite := by
  let e := Subgroup.quotientEquivProdOfLE hle
  have hsub : Subgroup.quotientMapOfLE hle ⁻¹' {y} ⊆
      e.symm '' ({y} ×ˢ (Set.univ : Set (H ⧸ H₀.subgroupOf H))) := by
    intro x hx
    refine ⟨e x, ⟨?_, Set.mem_univ _⟩, e.symm_apply_apply x⟩
    have hfst : (e x).1 = Subgroup.quotientMapOfLE hle x :=
      Quotient.inductionOn' x fun _ ↦ rfl
    rw [Set.mem_singleton_iff, hfst]
    exact hx
  exact ((Set.finite_singleton y).prod Set.finite_univ |>.image e.symm).subset hsub

/-- **Finite-index subgroup coset boundary permanence**: if `H₀ ≤ H` has finite index in `H` and
`G` acts topologically amenably on `Ultrafilter.Boundary (G ⧸ H)`, then `G` acts topologically
amenably on `Ultrafilter.Boundary (G ⧸ H₀)`. -/
theorem IsTopologicallyAmenable.ultrafilterBoundary_quotient_of_finiteIndex
    {G : Type u} [Group G] {H₀ H : Subgroup G}
    (hle : H₀ ≤ H) [(H₀.subgroupOf H).FiniteIndex]
    (hH : IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H))) :
    IsTopologicallyAmenable G (Ultrafilter.Boundary (G ⧸ H₀)) :=
  hH.of_equivariant_continuousMap
    (Ultrafilter.Boundary.map (Subgroup.quotientMapOfLE hle)
      (finite_preimage_quotientMapOfLE hle))
    (Ultrafilter.Boundary.map_smul (finite_preimage_quotientMapOfLE hle)
      (quotientMapOfLE_smul hle))

end PullbackPermanence

/-! ### 5. Concrete witnesses on `Ultrafilter.Boundary` -/

section Witnesses

/-- `Ultrafilter.Boundary ℕ` is nontrivial (contains at least two distinct cofinite ultrafilters,
supported on the even and odd natural numbers respectively). -/
instance instNontrivialBoundaryNat : Nontrivial (Ultrafilter.Boundary ℕ) := by
  have heven : ({n : ℕ | Even n}).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun a b h ↦ Nat.mul_left_cancel (by decide : 0 < 2) h) (fun k ↦ ⟨k, by ring⟩)
  have hodd : ({n : ℕ | Even n}ᶜ : Set ℕ).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
      (fun a b h ↦ Nat.mul_left_cancel (by decide : 0 < 2) (Nat.add_right_cancel h))
      (fun k ⟨m, hm⟩ ↦ by omega)
  obtain ⟨ω₁, hω₁⟩ := Ultrafilter.nonempty_basicClopen_iff.mpr heven
  obtain ⟨ω₂, hω₂⟩ := Ultrafilter.nonempty_basicClopen_iff.mpr hodd
  refine ⟨⟨ω₁, ω₂, fun h ↦ ?_⟩⟩
  rw [← h] at hω₂
  exact (Ultrafilter.compl_mem_iff_notMem.mp hω₂) hω₁

/-- Positive witness: `IsTopologicallyAmenable G (Ultrafilter.Boundary Bool)` holds for every group
action on `Bool`, since `Ultrafilter.Boundary Bool` is empty. -/
theorem isTopologicallyAmenable_boundary_bool (G : Type u) [Group G] [MulAction G Bool] :
    IsTopologicallyAmenable G (Ultrafilter.Boundary Bool) := by
  have hempty : IsEmpty (Ultrafilter.Boundary Bool) :=
    (Ultrafilter.isEmpty_boundary_iff Bool).mpr inferInstance
  rw [isTopologicallyAmenable_iff]
  exact ⟨fun _ ↦ ⟨hempty.elim, continuous_of_discreteTopology⟩,
    fun _ x ↦ hempty.elim x, fun _ _ _ ↦ ⟨0, fun _ _ x ↦ hempty.elim x⟩⟩

/-- `[Nontrivial]` positive witness: the action on the nontrivial compact Hausdorff space
`Ultrafilter.Boundary ℕ` induced by the trivial action of `Multiplicative ℤ` on `ℕ` is
topologically amenable. -/
theorem isTopologicallyAmenable_multiplicative_int_boundary_nat :
    (let _ : MulAction (Multiplicative ℤ) ℕ := trivialMulAction (Multiplicative ℤ) ℕ
     IsTopologicallyAmenable (Multiplicative ℤ) (Ultrafilter.Boundary ℕ)) := by
  let _ : MulAction (Multiplicative ℤ) ℕ := trivialMulAction (Multiplicative ℤ) ℕ
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  have _ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  exact isTopologicallyAmenable_of_amenable

/-- `[Nontrivial]` negative witness: the trivial action of `FreeGroup (Fin 2)` on `ℕ` induces an
action on the nontrivial compact Hausdorff space `Ultrafilter.Boundary ℕ` that is not
topologically amenable. -/
theorem not_isTopologicallyAmenable_freeGroup_boundary_nat :
    ¬ (let _ : MulAction (FreeGroup (Fin 2)) ℕ := trivialMulAction (FreeGroup (Fin 2)) ℕ
       IsTopologicallyAmenable (FreeGroup (Fin 2)) (Ultrafilter.Boundary ℕ)) := by
  let _ : MulAction (FreeGroup (Fin 2)) ℕ := trivialMulAction (FreeGroup (Fin 2)) ℕ
  obtain ⟨ω₀⟩ := (Ultrafilter.nonempty_boundary_iff ℕ).mpr inferInstance
  let ms : MeasurableSpace (Ultrafilter.Boundary ℕ) := ⊤
  have hopen : @OpensMeasurableSpace (Ultrafilter.Boundary ℕ) _ ms := ⟨fun _ _ ↦ trivial⟩
  let μ : @MeasureTheory.Measure (Ultrafilter.Boundary ℕ) ms :=
    @MeasureTheory.Measure.dirac (Ultrafilter.Boundary ℕ) ms ω₀
  have hprob : @MeasureTheory.IsProbabilityMeasure (Ultrafilter.Boundary ℕ) ms μ :=
    @MeasureTheory.Measure.dirac.isProbabilityMeasure (Ultrafilter.Boundary ℕ) ms ω₀
  have hfix : ∀ (g : FreeGroup (Fin 2)) (ω : Ultrafilter.Boundary ℕ), g • ω = ω := fun g ω ↦ by
    refine Subtype.ext ?_
    have hact : (fun n : ℕ ↦ g • n) = id := funext (trivialMulAction_smul g)
    rw [Ultrafilter.coe_smul_boundary, Ultrafilter.smulUltrafilter_def, hact, Ultrafilter.map_id]
  have hinv : @MeasureTheory.SMulInvariantMeasure (FreeGroup (Fin 2))
      (Ultrafilter.Boundary ℕ) _ ms μ :=
    ⟨fun g s _ ↦ by
      have hpre : ((fun ω : Ultrafilter.Boundary ℕ ↦ g • ω) ⁻¹' s) = s := by
        ext ω; simp [hfix g ω]
      rw [hpre]⟩
  exact @not_isTopologicallyAmenable_of_exists_invariantProbMeasure
    (FreeGroup (Fin 2)) (Ultrafilter.Boundary ℕ) _ _ _ _ ms hopen
    (MonoidHom.id (FreeGroup (Fin 2))) Function.injective_id μ hprob hinv

end Witnesses

end MulAction
