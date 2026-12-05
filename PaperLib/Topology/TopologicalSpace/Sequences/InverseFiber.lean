module

public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.TopologicalSpace.Sequences.FrechetUrysohn
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Inverse Fiber Properties, Closed-Map Lifting, and Hausdorff Non-Regular Counterexamples

This module develops inverse fiber properties for surjective continuous maps between Hausdorff
spaces, proves closedness and sequential-convergence lifting theorems, and constructs a genuine
Hausdorff non-regular counterexample demonstrating the necessity of regularity.

## Main definitions

- `PaperLib.TopologicalSpace.IsInverseFiberProperty`,
  `PaperLib.TopologicalSpace.IsCompactInverseFiberProperty`,
  `PaperLib.TopologicalSpace.IsCountablyCompactInverseFiberProperty`,
  `PaperLib.TopologicalSpace.IsSeqCompactInverseFiberProperty`,
  `PaperLib.TopologicalSpace.IsRegularInverseFiberProperty`,
  `PaperLib.TopologicalSpace.IsRegularCompactInverseFiberProperty`,
  `PaperLib.TopologicalSpace.IsRegularCountablyCompactInverseFiberProperty`,
  `PaperLib.TopologicalSpace.IsRegularSeqCompactInverseFiberProperty`: inverse fiber transfer
  properties across compact, countably compact, sequentially compact, and regular Hausdorff
  domains.
- `PaperLib.TopologicalSpace.OmegaSeqSplitSpace`: the split-apex ordinal space
  $\Omega_{\mathrm{seq}} = (\Omega_0 \times \mathrm{OnePoint}\,\mathbb{N}) \oplus \mathrm{Unit}$
  with its topology `PaperLib.TopologicalSpace.instTopologicalSpaceOmegaSeqSplitSpace`, canonical
  inclusion `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.inl`, apex
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.apex`, basic neighborhoods
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.basicNbhd`, and projection
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.proj`.

## Main results

- **Closedness and inverse-fiber preservation**:
  `PaperLib.TopologicalSpace.isSeqCompact_inter_isClosed`,
  `PaperLib.TopologicalSpace.isCountablyCompact_inter_isClosed`,
  `PaperLib.TopologicalSpace.mem_of_mem_closure_of_isClosed_fiber_of_isClosed_image`,
  `PaperLib.TopologicalSpace.isClosed_of_isSeqCompact_of_forall_sequentialSpace`,
  `PaperLib.TopologicalSpace.isClosed_of_isCountablyCompact_of_forall_frechetUrysohnSpace`,
  `PaperLib.TopologicalSpace.isCompact_of_isSeqCompact_inverseFiber`,
  `PaperLib.TopologicalSpace.isClosed_of_isSeqCompact_regularInverseFiber`,
  `PaperLib.TopologicalSpace.isClosed_of_isCountablyCompact_regularInverseFiber`,
  `PaperLib.TopologicalSpace.firstCountableTopology_of_compact_inverseFiber`,
  `PaperLib.TopologicalSpace.firstCountableTopology_of_countablyCompact_regularInverseFiber`,
  `PaperLib.TopologicalSpace.firstCountableTopology_of_seqCompact_regularInverseFiber`.
- **Closed-map lifting and positive witnesses**:
  `PaperLib.TopologicalSpace.stronglyFrechetUrysohnSpace_of_isClosedMap_firstCountable_fibers`,
  `PaperLib.TopologicalSpace.strictlyFrechetUrysohnSpace_of_isClosedMap_firstCountable_fibers`,
  `PaperLib.TopologicalSpace.positiveWitness_unitInterval_prod`,
  `PaperLib.TopologicalSpace.positiveWitness_real_prod`.
- **Counterexample**:
  `PaperLib.TopologicalSpace.instT2SpaceOmegaSeqSplitSpace`,
  `PaperLib.TopologicalSpace.not_regularSpace_omegaSeqSplitSpace`,
  `PaperLib.TopologicalSpace.instSeqCompactSpaceOmegaSeqSplitSpace`,
  `PaperLib.TopologicalSpace.instCountablyCompactSpaceOmegaSeqSplitSpace`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.continuous_proj`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.surjective_proj`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.isClosedMap_proj`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.firstCountableTopology_fiber`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.not_firstCountableTopology`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.isSeqCompact_range_inl`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.not_isClosed_range_inl`,
  `PaperLib.TopologicalSpace.OmegaSeqSplitSpace.not_sequentialSpace`,
  `PaperLib.TopologicalSpace.not_isCountablyCompactInverseFiberProperty_firstCountableTopology`,
  `PaperLib.TopologicalSpace.not_isSeqCompactInverseFiberProperty_firstCountableTopology`,
  `PaperLib.TopologicalSpace.not_isSeqCompactInverseFiberProperty_isClosed_of_isSeqCompact`,
  and the countably compact closedness counterexample
  (`not_isCountablyCompactInverseFiberProperty_isClosed_of_isCountablyCompact` in
  `PaperLib.TopologicalSpace`).

## References

- A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*,
  Atlantis Press, Paris, 2008, DOI `10.2991/978-94-91216-35-0`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.
- S. Gabriyelyan and J. Kąkol, *On topological spaces and topological groups with certain local
  countable networks*, Topology and its Applications **190** (2015), 59–73,
  DOI `10.1016/j.topol.2015.04.015`.
-/

public section

namespace PaperLib.TopologicalSpace

open Filter Function PaperLib Set _root_.Topology
open _root_.TopologicalSpace (FirstUncountableOrdinal seqCompactSpace_firstUncountableOrdinal)
open scoped OnePoint

universe u

/-! ### Inverse fiber properties and bridge implications -/

section InverseFiberProperties

/-- A property $P$ is an **inverse fiber property** if it transfers from the codomain and all
fibers of any continuous surjection between Hausdorff spaces to the domain. -/
def IsInverseFiberProperty (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isInverseFiberProperty_def (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y] {f : X → Y},
      Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : IsInverseFiberProperty P ↔
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
        {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

/-- An inverse fiber property restricted to compact Hausdorff domains. -/
def IsCompactInverseFiberProperty (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isCompactInverseFiberProperty_def (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsCompactInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y] [CompactSpace X] {f : X → Y},
      Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isCompactInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : IsCompactInverseFiberProperty P ↔
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
        [CompactSpace X] {f : X → Y},
        Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

/-- An inverse fiber property restricted to countably compact Hausdorff domains. -/
def IsCountablyCompactInverseFiberProperty
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CountablyCompactSpace X] {f : X → Y},
    Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isCountablyCompactInverseFiberProperty_def (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsCountablyCompactInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X]
      [TopologicalSpace Y] [T2Space X] [T2Space Y] [CountablyCompactSpace X] {f : X → Y},
      Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isCountablyCompactInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : IsCountablyCompactInverseFiberProperty P ↔
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
        [CountablyCompactSpace X] {f : X → Y},
        Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

/-- An inverse fiber property restricted to sequentially compact Hausdorff domains. -/
def IsSeqCompactInverseFiberProperty (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [SeqCompactSpace X] {f : X → Y},
    Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isSeqCompactInverseFiberProperty_def (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsSeqCompactInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y] [SeqCompactSpace X] {f : X → Y},
      Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isSeqCompactInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : IsSeqCompactInverseFiberProperty P ↔
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
        [SeqCompactSpace X] {f : X → Y},
        Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

/-- An inverse fiber property restricted to regular Hausdorff domains. -/
def IsRegularInverseFiberProperty (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T2Space X]
    [T2Space Y] {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isRegularInverseFiberProperty_def (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsRegularInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [RegularSpace X] [T2Space X] [T2Space Y] {f : X → Y},
      Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isRegularInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : IsRegularInverseFiberProperty P ↔
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T2Space X]
        [T2Space Y] {f : X → Y},
        Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

/-- An inverse fiber property restricted to regular compact Hausdorff domains. -/
def IsRegularCompactInverseFiberProperty
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T2Space X]
    [T2Space Y] [CompactSpace X] {f : X → Y},
    Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isRegularCompactInverseFiberProperty_def (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsRegularCompactInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X]
      [TopologicalSpace Y] [RegularSpace X] [T2Space X] [T2Space Y] [CompactSpace X] {f : X → Y},
      Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isRegularCompactInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : IsRegularCompactInverseFiberProperty P ↔
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T2Space X]
        [T2Space Y] [CompactSpace X] {f : X → Y},
        Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

/-- An inverse fiber property restricted to regular countably compact Hausdorff domains. -/
def IsRegularCountablyCompactInverseFiberProperty
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T2Space X]
    [T2Space Y] [CountablyCompactSpace X] {f : X → Y},
    Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isRegularCountablyCompactInverseFiberProperty_def
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsRegularCountablyCompactInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X]
      [TopologicalSpace Y] [RegularSpace X] [T2Space X] [T2Space Y] [CountablyCompactSpace X]
      {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isRegularCountablyCompactInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsRegularCountablyCompactInverseFiberProperty P ↔ ∀ {X Y : Type u} [TopologicalSpace X]
      [TopologicalSpace Y] [RegularSpace X] [T2Space X] [T2Space Y] [CountablyCompactSpace X]
      {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

/-- An inverse fiber property restricted to regular sequentially compact Hausdorff domains. -/
def IsRegularSeqCompactInverseFiberProperty
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T2Space X]
    [T2Space Y] [SeqCompactSpace X] {f : X → Y},
    Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X

lemma isRegularSeqCompactInverseFiberProperty_def
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsRegularSeqCompactInverseFiberProperty P = (∀ {X Y : Type u} [TopologicalSpace X]
      [TopologicalSpace Y] [RegularSpace X] [T2Space X] [T2Space Y] [SeqCompactSpace X]
      {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X) := by rfl

@[grind =] theorem isRegularSeqCompactInverseFiberProperty_iff
    (P : (Z : Type u) → [TopologicalSpace Z] → Prop) :
    IsRegularSeqCompactInverseFiberProperty P ↔ ∀ {X Y : Type u} [TopologicalSpace X]
      [TopologicalSpace Y] [RegularSpace X] [T2Space X] [T2Space Y] [SeqCompactSpace X]
      {f : X → Y}, Continuous f → Surjective f → P Y → (∀ y : Y, P (f ⁻¹' {y})) → P X := Iff.rfl

variable {P : (Z : Type u) → [TopologicalSpace Z] → Prop}

/-- Any inverse fiber property holds on compact Hausdorff domains. -/
theorem IsInverseFiberProperty.isCompactInverseFiberProperty (h : IsInverseFiberProperty P) :
    IsCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any inverse fiber property holds on countably compact Hausdorff domains. -/
theorem IsInverseFiberProperty.isCountablyCompactInverseFiberProperty
    (h : IsInverseFiberProperty P) : IsCountablyCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any inverse fiber property holds on sequentially compact Hausdorff domains. -/
theorem IsInverseFiberProperty.isSeqCompactInverseFiberProperty (h : IsInverseFiberProperty P) :
    IsSeqCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any inverse fiber property is a regular inverse fiber property. -/
theorem IsInverseFiberProperty.isRegularInverseFiberProperty (h : IsInverseFiberProperty P) :
    IsRegularInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any countably compact inverse fiber property holds on compact domains. -/
theorem IsCountablyCompactInverseFiberProperty.isCompactInverseFiberProperty
    (h : IsCountablyCompactInverseFiberProperty P) :
    IsCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any countably compact inverse fiber property holds on sequentially compact domains. -/
theorem IsCountablyCompactInverseFiberProperty.isSeqCompactInverseFiberProperty
    (h : IsCountablyCompactInverseFiberProperty P) :
    IsSeqCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any countably compact inverse fiber property is regular countably compact. -/
theorem IsCountablyCompactInverseFiberProperty.isRegularCountablyCompactInverseFiberProperty
    (h : IsCountablyCompactInverseFiberProperty P) :
    IsRegularCountablyCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any compact inverse fiber property is regular compact. -/
theorem IsCompactInverseFiberProperty.isRegularCompactInverseFiberProperty
    (h : IsCompactInverseFiberProperty P) :
    IsRegularCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any sequentially compact inverse fiber property is regular sequentially compact. -/
theorem IsSeqCompactInverseFiberProperty.isRegularSeqCompactInverseFiberProperty
    (h : IsSeqCompactInverseFiberProperty P) :
    IsRegularSeqCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any regular inverse fiber property holds on regular compact domains. -/
theorem IsRegularInverseFiberProperty.isRegularCompactInverseFiberProperty
    (h : IsRegularInverseFiberProperty P) :
    IsRegularCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any regular inverse fiber property holds on regular countably compact domains. -/
theorem IsRegularInverseFiberProperty.isRegularCountablyCompactInverseFiberProperty
    (h : IsRegularInverseFiberProperty P) :
    IsRegularCountablyCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any regular inverse fiber property holds on regular sequentially compact domains. -/
theorem IsRegularInverseFiberProperty.isRegularSeqCompactInverseFiberProperty
    (h : IsRegularInverseFiberProperty P) :
    IsRegularSeqCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any regular countably compact inverse fiber property holds on regular compact domains. -/
theorem IsRegularCountablyCompactInverseFiberProperty.isRegularCompactInverseFiberProperty
    (h : IsRegularCountablyCompactInverseFiberProperty P) :
    IsRegularCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

/-- Any regular countably compact inverse fiber property holds on regular sequentially compact
domains. -/
theorem IsRegularCountablyCompactInverseFiberProperty.isRegularSeqCompactInverseFiberProperty
    (h : IsRegularCountablyCompactInverseFiberProperty P) :
    IsRegularSeqCompactInverseFiberProperty P := fun hf hs ↦ h hf hs

end InverseFiberProperties

/-! ### Closedness lemmas for sequentially and countably compact sets -/

section ClosednessLemmas

/-- The intersection of a sequentially compact set with a closed set is sequentially compact. -/
theorem isSeqCompact_inter_isClosed {X : Type*} [TopologicalSpace X] {s F : Set X}
    (hs : IsSeqCompact s) (hF : IsClosed F) : IsSeqCompact (s ∩ F) := fun _ hu ↦
  let ⟨a, has, φ, hφ, hlim⟩ := hs fun n ↦ (hu n).1
  ⟨a, ⟨has, hF.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hu (φ n)).2)⟩, φ, hφ, hlim⟩

/-- The intersection of a countably compact set with a closed set is countably compact. -/
theorem isCountablyCompact_inter_isClosed {X : Type*} [TopologicalSpace X] {s F : Set X}
    (hs : IsCountablyCompact s) (hF : IsClosed F) : IsCountablyCompact (s ∩ F) := fun _ _ _ hle ↦
  let ⟨a, has, hac⟩ := hs (hle.trans (principal_mono.mpr inter_subset_left))
  ⟨a, ⟨has, hF.closure_eq ▸
    (hac.mono (hle.trans (principal_mono.mpr inter_subset_right))).mem_closure⟩, hac⟩

private lemma mem_closure_preimage_insert {X : Type*} [TopologicalSpace X] {K : Set X} {x : X}
    (hx : x ∈ closure K) :
    (⟨x, mem_insert x K⟩ : ↥(insert x K)) ∈ closure ((↑) ⁻¹' K : Set ↥(insert x K)) := by
  refine mem_closure_iff.mpr fun U hUo hxU ↦ ?_
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨y, hyV, hyK⟩ := mem_closure_iff.mp hx V hVo hxU
  exact ⟨⟨y, mem_insert_of_mem x hyK⟩, hyV, hyK⟩

/-- In a Hausdorff space, if every sequentially compact subset is sequential in the subspace
topology, then every sequentially compact subset is closed. -/
theorem isClosed_of_isSeqCompact_of_forall_sequentialSpace {X : Type*} [TopologicalSpace X]
    [T2Space X] (h : ∀ K : Set X, IsSeqCompact K → SequentialSpace K) {K : Set X}
    (hK : IsSeqCompact K) : IsClosed K := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  have hKx : IsSeqCompact (insert x K) := fun u hu ↦ by
    by_cases hfx : ∃ᶠ n in atTop, u n = x
    · obtain ⟨φ, hφ, hux⟩ := extraction_of_frequently_atTop hfx
      exact ⟨x, mem_insert x K, φ, hφ, tendsto_const_nhds.congr fun n ↦ (hux n).symm⟩
    · rw [not_frequently] at hfx; obtain ⟨N, hN⟩ := eventually_atTop.mp hfx
      obtain ⟨a, has, φ, hφ, hlim⟩ :=
        hK fun k ↦ (hu (k + N)).resolve_left (hN (k + N) (Nat.le_add_left N k))
      exact ⟨a, mem_insert_of_mem x has, fun k ↦ φ k + N,
        fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) N, hlim⟩
  have : SequentialSpace ↥(insert x K) := h (insert x K) hKx
  have hS_cl : IsClosed (((↑) : ↥(insert x K) → X) ⁻¹' K) := IsSeqClosed.isClosed fun u a hu ha ↦
    let ⟨b, hbK, φ, hφ, hb_lim⟩ := hK hu
    show (a : X) ∈ K from (tendsto_nhds_unique
      (((continuous_subtype_val.tendsto a).comp ha).comp hφ.tendsto_atTop) hb_lim) ▸ hbK
  exact show (⟨x, mem_insert x K⟩ : ↥(insert x K)) ∈ (↑) ⁻¹' K from
    hS_cl.closure_eq ▸ mem_closure_preimage_insert hx

/-- In a Hausdorff space, if every countably compact subset is Fréchet–Urysohn in the subspace
topology, then every countably compact subset is closed. -/
theorem isClosed_of_isCountablyCompact_of_forall_frechetUrysohnSpace {X : Type*}
    [TopologicalSpace X] [T2Space X] (h : ∀ K : Set X, IsCountablyCompact K → FrechetUrysohnSpace K)
    {K : Set X} (hK : IsCountablyCompact K) : IsClosed K := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  have : FrechetUrysohnSpace ↥(insert x K) :=
    h (insert x K) ((singleton_union (a := x) (s := K)) ▸ isCountablyCompact_singleton.union hK)
  obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_preimage_insert hx)
  have hx_lim : Tendsto (fun n ↦ (u n : X)) atTop (𝓝 x) :=
    (continuous_subtype_val.tendsto ⟨x, mem_insert x K⟩).comp hu_lim
  obtain ⟨a, haK, ha_cl⟩ := hK.seq_clusterPt (fun n ↦ (u n : X)) (Eventually.of_forall huS)
  exact (eq_of_nhds_neBot (ha_cl.clusterPt.mono hx_lim)) ▸ haK

end ClosednessLemmas

/-! ### Inverse-fiber preservation theorems -/

section InverseFiberPreservation

/-- In Hausdorff spaces, compactness of sequentially compact subsets is an inverse fiber property
for sequentially compact spaces. -/
theorem isCompact_of_isSeqCompact_inverseFiber :
    IsSeqCompactInverseFiberProperty.{u}
      (fun Z _ ↦ ∀ s : Set Z, IsSeqCompact s → IsCompact s) := by
  intro X Y _ _ _ _ _ f hf _ hY hfib s hs
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hsU ↦ ?_
  have hfy_comp : ∀ y : Y, IsCompact (s ∩ f ⁻¹' {y}) := fun y ↦ by
    have hsy : IsSeqCompact (((↑) : ↥(f ⁻¹' {y}) → X) ⁻¹' s) := by
      rw [Subtype.isSeqCompact_iff, Subtype.image_preimage_coe, inter_comm]
      exact isSeqCompact_inter_isClosed hs (isClosed_singleton.preimage hf)
    have hcy : IsCompact (((↑) : ↥(f ⁻¹' {y}) → X) ⁻¹' s) := hfib y _ hsy
    rwa [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_comm] at hcy
  choose F hF using fun y : Y ↦
    (hfy_comp y).elim_finite_subcover U hUo (inter_subset_left.trans hsU)
  let W : Y → Set X := fun y ↦ ⋃ i ∈ F y, U i
  have hVcl : ∀ y, IsClosed (f '' (s \ W y)) := fun y ↦ (hY _ ((isSeqCompact_inter_isClosed hs
    (isOpen_biUnion fun i _ ↦ hUo i).isClosed_compl).image hf.seqContinuous)).isClosed
  obtain ⟨G, hG⟩ := (hY _ (hs.image hf.seqContinuous)).elim_finite_subcover
    (fun y ↦ (f '' (s \ W y))ᶜ) (fun y ↦ (hVcl y).isOpen_compl) fun z _ ↦
      mem_iUnion.mpr ⟨z, fun ⟨x, ⟨hxs, hxW⟩, hfx⟩ ↦ hxW (hF z ⟨hxs, hfx⟩)⟩
  classical
  refine ⟨G.biUnion F, fun x hxs ↦ ?_⟩
  obtain ⟨y, hyG, hxy⟩ := mem_iUnion₂.mp (hG (mem_image_of_mem f hxs))
  obtain ⟨i, hiF, hiU⟩ := mem_iUnion₂.mp (by_contra fun hx_not ↦ hxy ⟨x, ⟨hxs, hx_not⟩, rfl⟩)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨y, hyG, hiF⟩, hiU⟩

private lemma isClosed_inter_fiber_of_subtype {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (s : Set X) (y : Y)
    (hsub : IsClosed (((↑) : ↥(f ⁻¹' {y}) → X) ⁻¹' s)) : IsClosed (s ∩ f ⁻¹' {y}) := by
  obtain ⟨F, hFcl, hFeq⟩ := isClosed_induced_iff.mp hsub
  have heq : s ∩ f ⁻¹' {y} = F ∩ f ⁻¹' {y} := by
    ext z; constructor <;> rintro ⟨hz, hzf⟩
    · exact ⟨show (⟨z, hzf⟩ : ↥(f ⁻¹' {y})) ∈ ((↑) : ↥(f ⁻¹' {y}) → X) ⁻¹' F from hFeq ▸ hz, hzf⟩
    · exact ⟨show (⟨z, hzf⟩ : ↥(f ⁻¹' {y})) ∈ ((↑) : ↥(f ⁻¹' {y}) → X) ⁻¹' s from hFeq.symm ▸ hz,
        hzf⟩
  exact heq ▸ hFcl.inter (isClosed_singleton.preimage hf)

/-- Closure criterion via closed fibers and closed local images: in a regular domain, if
`x ∈ closure s`, `s ∩ f ⁻¹' {f x}` is closed in `X`, and `f '' (s ∩ closure W)` is closed in `Y`
for every open neighborhood `W` of `x`, then `x ∈ s`. -/
theorem mem_of_mem_closure_of_isClosed_fiber_of_isClosed_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] {f : X → Y} (hf : Continuous f)
    {s : Set X} {x : X} (hx : x ∈ closure s) (hfcl : IsClosed (s ∩ f ⁻¹' {f x}))
    (himg : ∀ W : Set X, IsOpen W → x ∈ W → IsClosed (f '' (s ∩ closure W))) : x ∈ s := by
  by_contra hxs
  obtain ⟨C, hC_nhds, hC_cl, hC_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hfcl.isOpen_compl.mem_nhds fun h ↦ hxs h.1)
  have hxW : x ∈ interior C := mem_interior_iff_mem_nhds.mpr hC_nhds
  have hx_clW : x ∈ closure (s ∩ closure (interior C)) := closure_mono
    (inter_subset_inter_right s subset_closure) (mem_closure_iff.mpr fun G hGo hxG ↦ by
      obtain ⟨y, ⟨hyG, hyW⟩, hys⟩ :=
        mem_closure_iff.mp hx (G ∩ interior C) (hGo.inter isOpen_interior) ⟨hxG, hxW⟩
      exact ⟨y, hyG, hys, hyW⟩)
  have hfx_cl : f x ∈ closure (f '' (s ∩ closure (interior C))) :=
    image_closure_subset_closure_image hf ⟨x, hx_clW, rfl⟩
  rw [(himg (interior C) isOpen_interior hxW).closure_eq] at hfx_cl
  obtain ⟨z, ⟨hzs, hzW⟩, hfz⟩ := hfx_cl
  exact ((closure_minimal interior_subset hC_cl).trans hC_sub) hzW ⟨hzs, hfz⟩

/-- For regular Hausdorff spaces, closedness of sequentially compact subsets is a regular
sequentially compact inverse fiber property. -/
theorem isClosed_of_isSeqCompact_regularInverseFiber :
    IsRegularSeqCompactInverseFiberProperty.{u}
      (fun Z _ ↦ ∀ s : Set Z, IsSeqCompact s → IsClosed s) := by
  intro X Y _ _ _ _ _ _ f hf _ hY hfib s hs; rw [← closure_subset_iff_isClosed]; intro x hx
  have hfy_seq : IsSeqCompact (((↑) : ↥(f ⁻¹' {f x}) → X) ⁻¹' s) := by
    rw [Subtype.isSeqCompact_iff, Subtype.image_preimage_coe, inter_comm]
    exact isSeqCompact_inter_isClosed hs (isClosed_singleton.preimage hf)
  exact mem_of_mem_closure_of_isClosed_fiber_of_isClosed_image hf hx
    (isClosed_inter_fiber_of_subtype hf s (f x) (hfib (f x) _ hfy_seq)) fun W _ _ ↦
      hY _ ((isSeqCompact_inter_isClosed hs isClosed_closure).image hf.seqContinuous)

/-- For regular Hausdorff spaces, closedness of countably compact subsets is a regular countably
compact inverse fiber property. -/
theorem isClosed_of_isCountablyCompact_regularInverseFiber :
    IsRegularCountablyCompactInverseFiberProperty.{u}
      (fun Z _ ↦ ∀ s : Set Z, IsCountablyCompact s → IsClosed s) := by
  intro X Y _ _ _ _ _ _ f hf _ hY hfib s hs; rw [← closure_subset_iff_isClosed]; intro x hx
  have hfy_cc : IsCountablyCompact (((↑) : ↥(f ⁻¹' {f x}) → X) ⁻¹' s) := by
    rw [Subtype.isCountablyCompact_iff, Subtype.image_preimage_coe, inter_comm]
    exact isCountablyCompact_inter_isClosed hs (isClosed_singleton.preimage hf)
  exact mem_of_mem_closure_of_isClosed_fiber_of_isClosed_image hf hx
    (isClosed_inter_fiber_of_subtype hf s (f x) (hfib (f x) _ hfy_cc)) fun W _ _ ↦
      hY _ ((isCountablyCompact_inter_isClosed hs isClosed_closure).image hf)

private lemma exists_antitone_closed_basis_regular_fiber {X Y : Type*} [TopologicalSpace X]
    [RegularSpace X] {f : X → Y} (x : X)
    (hfib : FirstCountableTopology (f ⁻¹' {f x})) :
    ∃ (W : ℕ → Set (f ⁻¹' {f x})) (O C : ℕ → Set X),
      (𝓝 (⟨x, rfl⟩ : f ⁻¹' {f x})).HasAntitoneBasis W ∧ (∀ n, Subtype.val ⁻¹' O n ⊆ W n) ∧
        (∀ n, C n ∈ 𝓝 x ∧ IsClosed (C n) ∧ C n ⊆ O n) := by
  have : FirstCountableTopology (f ⁻¹' {f x}) := hfib
  obtain ⟨W, hW_anti, hW_mem⟩ := (𝓝 (⟨x, rfl⟩ : f ⁻¹' {f x})).exists_antitone_seq
  have hW_basis : (𝓝 (⟨x, rfl⟩ : f ⁻¹' {f x})).HasAntitoneBasis W :=
    ⟨⟨fun S ↦ ⟨fun hS ↦ let ⟨n, hn⟩ := hW_mem.mp hS; ⟨n, trivial, hn⟩,
      fun ⟨n, _, hn⟩ ↦ mem_of_superset (hW_mem.mpr ⟨n, Subset.rfl⟩) hn⟩⟩, hW_anti⟩
  choose O hO_nhds hOW using fun n ↦ by
    have hWn : W n ∈ 𝓝 (⟨x, rfl⟩ : f ⁻¹' {f x}) := hW_basis.mem n
    rwa [IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hWn
  choose C hC_nhds hC_cl hCO using fun n ↦ exists_mem_nhds_isClosed_subset (hO_nhds n)
  exact ⟨W, O, C, hW_basis, hOW, fun n ↦ ⟨hC_nhds n, hC_cl n, hCO n⟩⟩

/-- First-countability is a regular countably compact inverse fiber property on Hausdorff spaces. -/
theorem firstCountableTopology_of_countablyCompact_regularInverseFiber :
    IsRegularCountablyCompactInverseFiberProperty.{u} (fun Z _ ↦ FirstCountableTopology Z) := by
  intro X Y _ _ _ _ _ hcc f hf _ hY hfib; refine ⟨fun x ↦ ?_⟩
  let y : Y := f x; have : FirstCountableTopology Y := hY
  obtain ⟨V, hV_anti, hV_mem⟩ := (𝓝 y).exists_antitone_seq
  obtain ⟨W, O, C, hW_basis, hOW, hC⟩ := exists_antitone_closed_basis_regular_fiber x (hfib y)
  let F : ℕ → Set X := fun n ↦ ⋂ k ∈ Finset.range (n + 1), C k
  have hF_cl : ∀ n, IsClosed (F n) := fun n ↦ isClosed_biInter fun k _ ↦ (hC k).2.1
  have hF_anti : Antitone F := fun _ _ hmn ↦
    biInter_subset_biInter_left (Finset.range_mono (Nat.succ_le_succ hmn))
  let B : ℕ → Set X := fun n ↦ F n ∩ f ⁻¹' V n
  have hB_nhds : ∀ n, B n ∈ 𝓝 x := fun n ↦ inter_mem
    ((Filter.biInter_finset_mem (Finset.range (n + 1))).mpr fun k _ ↦ (hC k).1)
    (hf.continuousAt.preimage_mem_nhds (hV_mem.mpr ⟨n, Subset.rfl⟩))
  have hB_basis : ∀ G ∈ 𝓝 x, ∃ n, B n ⊆ G := fun G hG ↦ by
    by_contra hnot; push Not at hnot
    choose a haB haG using fun n ↦ show ∃ z, z ∈ B n ∧ z ∉ interior G from by
      by_contra hall; push Not at hall; exact hnot n fun z hz ↦ interior_subset (hall z hz)
    obtain ⟨z, -, hz_cl⟩ :=
      hcc.isCountablyCompact_univ.seq_clusterPt a (Eventually.of_forall fun _ ↦ mem_univ _)
    have hzF : ∀ n, z ∈ F n := fun n ↦ (hF_cl n).closure_eq ▸ (hz_cl.clusterPt.mono
      (tendsto_principal.mpr <| eventually_atTop.mpr
        ⟨n, fun k hk ↦ hF_anti hk (haB k).1⟩)).mem_closure
    have hfa_lim : Tendsto (f ∘ a) atTop (𝓝 y) := tendsto_nhds.mpr fun U hUo hyU ↦
      let ⟨N, hNU⟩ := hV_mem.mp (hUo.mem_nhds hyU)
      eventually_atTop.mpr ⟨N, fun k hk ↦ hNU (hV_anti hk (haB k).2)⟩
    have hfz : f z = y :=
      eq_of_nhds_neBot ((hz_cl.clusterPt.map hf.continuousAt tendsto_map).mono hfa_lim)
    have hzx : z = x := by
      by_contra hne
      obtain ⟨n, hn⟩ := hW_basis.mem_iff.mp (isClosed_singleton.isOpen_compl.mem_nhds
        (fun h ↦ hne (congrArg Subtype.val h.symm) : (⟨x, rfl⟩ : f ⁻¹' {y}) ≠ ⟨z, hfz⟩))
      exact hn (hOW n ((biInter_subset_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (hC n).2.2 (hzF n))) rfl
    exact ((isOpen_interior : IsOpen (interior G)).isClosed_compl.closure_eq ▸
      (hz_cl.clusterPt.mono (tendsto_principal.mpr (Eventually.of_forall haG))).mem_closure)
      (hzx ▸ mem_interior_iff_mem_nhds.mpr hG)
  exact (⟨⟨fun S ↦ ⟨fun hS ↦ let ⟨n, hn⟩ := hB_basis S hS; ⟨n, trivial, hn⟩,
    fun ⟨n, _, hn⟩ ↦ mem_of_superset (hB_nhds n) hn⟩⟩,
    fun _ _ hmn ↦ inter_subset_inter (hF_anti hmn) (preimage_mono (hV_anti hmn))⟩ :
      (𝓝 x).HasAntitoneBasis B).isCountablyGenerated

/-- First-countability is an inverse fiber property for compact Hausdorff spaces. -/
theorem firstCountableTopology_of_compact_inverseFiber :
    IsCompactInverseFiberProperty.{u} (fun Z _ ↦ FirstCountableTopology Z) :=
  fun hf hs hY hfib ↦ firstCountableTopology_of_countablyCompact_regularInverseFiber hf hs hY hfib

/-- First-countability is a regular sequentially compact inverse fiber property on Hausdorff
spaces. -/
theorem firstCountableTopology_of_seqCompact_regularInverseFiber :
    IsRegularSeqCompactInverseFiberProperty.{u} (fun Z _ ↦ FirstCountableTopology Z) :=
  fun hf hs hY hfib ↦ firstCountableTopology_of_countablyCompact_regularInverseFiber hf hs hY hfib

end InverseFiberPreservation

/-! ### Closed-map lifting of strongly and strictly Fréchet–Urysohn spaces -/

section ClosedMapLifting

private lemma exists_antitone_open_basis_regular_fiber {X Y : Type*} [TopologicalSpace X]
    [RegularSpace X] {f : X → Y} (x : X)
    (hfib : FirstCountableTopology (f ⁻¹' {f x})) :
    ∃ (W : ℕ → Set (f ⁻¹' {f x})) (O U : ℕ → Set X),
      (𝓝 (⟨x, rfl⟩ : f ⁻¹' {f x})).HasAntitoneBasis W ∧ (∀ n, Subtype.val ⁻¹' O n ⊆ W n) ∧
        (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧ Antitone U ∧ (∀ n, closure (U n) ⊆ O n) := by
  obtain ⟨W, O, C, hW_basis, hOW, hC⟩ := exists_antitone_closed_basis_regular_fiber x hfib
  exact ⟨W, O, fun n ↦ ⋂ k ∈ Finset.range (n + 1), interior (C k), hW_basis, hOW,
    fun n ↦ ⟨isOpen_biInter_finset fun _ _ ↦ isOpen_interior,
      mem_iInter₂.mpr fun k _ ↦ mem_interior_iff_mem_nhds.mpr (hC k).1⟩,
    fun _ _ hmn ↦ biInter_subset_biInter_left (Finset.range_mono (Nat.succ_le_succ hmn)),
    fun n ↦ (closure_mono (biInter_subset_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans
      ((closure_minimal interior_subset (hC n).2.1).trans (hC n).2.2)⟩

private lemma tendsto_of_isClosedMap_fiber_basis {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hclosed : IsClosedMap f) {x : X}
    {W : ℕ → Set (f ⁻¹' {f x})} {O U : ℕ → Set X}
    (hW_basis : (𝓝 (⟨x, rfl⟩ : f ⁻¹' {f x})).HasAntitoneBasis W)
    (hOW : ∀ n, Subtype.val ⁻¹' O n ⊆ W n) (hU_anti : Antitone U) (hU_cl : ∀ n, closure (U n) ⊆ O n)
    {u : ℕ → X} (huU : ∀ n, u n ∈ U n) (hfu : Tendsto (f ∘ u) atTop (𝓝 (f x))) :
    Tendsto u atTop (𝓝 x) := by
  by_contra hnot; rw [tendsto_atTop_nhds] at hnot; push Not at hnot
  obtain ⟨G, hGx, hGo, hfreq⟩ := hnot
  obtain ⟨φ, hφ, huG⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
  obtain ⟨m, hm⟩ := hW_basis.mem_iff.mp
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hGo.mem_nhds hGx))
  let F : Set X := closure ((u ∘ φ) '' Ici m)
  have hF_sub_O : F ⊆ O m := by
    refine (closure_minimal ?_ isClosed_closure).trans (hU_cl m)
    rintro _ ⟨k, hk, rfl⟩; exact subset_closure (hU_anti (hk.trans (hφ.id_le k)) (huU (φ k)))
  obtain ⟨z, hzF, hfz⟩ := (hclosed F isClosed_closure).mem_of_tendsto (hfu.comp hφ.tendsto_atTop)
    (eventually_atTop.mpr ⟨m, fun k hk ↦ ⟨u (φ k), subset_closure ⟨k, hk, rfl⟩, rfl⟩⟩)
  exact closure_minimal (by rintro _ ⟨k, -, rfl⟩; exact huG k) hGo.isClosed_compl hzF
    (hm (hOW m (show (⟨z, hfz⟩ : f ⁻¹' {f x}) ∈ Subtype.val ⁻¹' O m from hF_sub_O hzF)))

private lemma mem_closure_image_inter_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {A U : Set X} {x : X} (hxA : x ∈ closure A) (hUo : IsOpen U)
    (hxU : x ∈ U) : f x ∈ closure (f '' (A ∩ U)) :=
  image_closure_subset_closure_image hf ⟨x, mem_closure_iff.mpr fun G hGo hxG ↦
    let ⟨z, ⟨hzG, hzU⟩, hzA⟩ := mem_closure_iff.mp hxA (G ∩ U) (hGo.inter hUo) ⟨hxG, hxU⟩
    ⟨z, hzG, hzA, hzU⟩, rfl⟩

/-- Closed-map lifting of the strongly Fréchet–Urysohn property: if `f : X → Y` is a continuous
closed map from a regular space `X` into a strongly Fréchet–Urysohn space `Y` and every fiber
`f ⁻¹' {y}` is first-countable, then `X` is strongly Fréchet–Urysohn. -/
theorem stronglyFrechetUrysohnSpace_of_isClosedMap_firstCountable_fibers {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    {f : X → Y} (hf : Continuous f) (hclosed : IsClosedMap f)
    (hfib : ∀ y : Y, FirstCountableTopology (f ⁻¹' {y})) [StronglyFrechetUrysohnSpace Y] :
    StronglyFrechetUrysohnSpace X := by
  refine stronglyFrechetUrysohnSpace_iff.mpr fun x A hA_anti hxA ↦ ?_
  obtain ⟨W, O, U, hW_basis, hOW, hU_open, hU_anti, hU_cl⟩ :=
    exists_antitone_open_basis_regular_fiber x (hfib (f x))
  obtain ⟨v, hv_mem, hv_lim⟩ :=
    stronglyFrechetUrysohnAt_iff.mp
      (StronglyFrechetUrysohnSpace.stronglyFrechetUrysohnAt (f x)) (fun n ↦ f '' (A n ∩ U n))
      (fun _ _ hmn ↦ image_mono (inter_subset_inter (hA_anti hmn) (hU_anti hmn)))
      fun n ↦ mem_closure_image_inter_open hf (hxA n) (hU_open n).1 (hU_open n).2
  choose u hu_mem huv using hv_mem
  exact ⟨u, fun n ↦ (hu_mem n).1, tendsto_of_isClosedMap_fiber_basis hclosed hW_basis hOW
    hU_anti hU_cl (fun n ↦ (hu_mem n).2) (by simpa only [Function.comp_def, huv] using hv_lim)⟩

/-- Closed-map lifting of the strictly Fréchet–Urysohn property: if `f : X → Y` is a continuous
closed map from a regular space `X` into a strictly Fréchet–Urysohn space `Y` and every fiber
`f ⁻¹' {y}` is first-countable, then `X` is strictly Fréchet–Urysohn. -/
theorem strictlyFrechetUrysohnSpace_of_isClosedMap_firstCountable_fibers {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    {f : X → Y} (hf : Continuous f) (hclosed : IsClosedMap f)
    (hfib : ∀ y : Y, FirstCountableTopology (f ⁻¹' {y})) [StrictlyFrechetUrysohnSpace Y] :
    StrictlyFrechetUrysohnSpace X := by
  refine strictlyFrechetUrysohnSpace_iff.mpr fun x A hxA ↦ ?_
  obtain ⟨W, O, U, hW_basis, hOW, hU_open, hU_anti, hU_cl⟩ :=
    exists_antitone_open_basis_regular_fiber x (hfib (f x))
  obtain ⟨v, hv_mem, hv_lim⟩ :=
    strictlyFrechetUrysohnAt_iff.mp
      (StrictlyFrechetUrysohnSpace.strictlyFrechetUrysohnAt (f x)) (fun n ↦ f '' (A n ∩ U n))
      fun n ↦ mem_closure_image_inter_open hf (hxA n) (hU_open n).1 (hU_open n).2
  choose u hu_mem huv using hv_mem
  exact ⟨u, fun n ↦ (hu_mem n).1, tendsto_of_isClosedMap_fiber_basis hclosed hW_basis hOW
    hU_anti hU_cl (fun n ↦ (hu_mem n).2) (by simpa only [Function.comp_def, huv] using hv_lim)⟩

end ClosedMapLifting

/-! ### Positive witnesses on `[0, 1] × [0, 1] → [0, 1]` and `ℝ × ℝ → ℝ` -/

section PositiveWitnesses

/-- Positive witness on `[0, 1] × [0, 1] → [0, 1]`: the first projection on
`Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1` witnesses first-countability, closed-map Fréchet–Urysohn
lifting, and compactness/closedness of sequentially and countably compact subsets. -/
theorem positiveWitness_unitInterval_prod :
    let I := Set.Icc (0 : ℝ) 1
    Nontrivial I ∧ Continuous (Prod.fst : I × I → I) ∧ Surjective (Prod.fst : I × I → I) ∧
      IsClosedMap (Prod.fst : I × I → I) ∧
      (∀ y : I, FirstCountableTopology ((Prod.fst : I × I → I) ⁻¹' {y})) ∧
      FirstCountableTopology (I × I) ∧ StronglyFrechetUrysohnSpace (I × I) ∧
      StrictlyFrechetUrysohnSpace (I × I) ∧
      (∀ s : Set (I × I), IsSeqCompact s → IsCompact s) ∧
      (∀ s : Set (I × I), IsCountablyCompact s → IsClosed s) := by
  intro I; have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous (Prod.fst : I × I → I) := continuous_fst
  have hsurj : Surjective (Prod.fst : I × I → I) := fun y ↦ ⟨(y, y), rfl⟩
  have hcl : IsClosedMap (Prod.fst : I × I → I) := hcont.isClosedMap
  have hfib : ∀ y : I, FirstCountableTopology ((Prod.fst : I × I → I) ⁻¹' {y}) :=
    fun _ ↦ inferInstance
  exact ⟨⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩,
    hcont, hsurj, hcl, hfib,
    firstCountableTopology_of_compact_inverseFiber hcont hsurj inferInstance hfib,
    stronglyFrechetUrysohnSpace_of_isClosedMap_firstCountable_fibers hcont hcl hfib,
    strictlyFrechetUrysohnSpace_of_isClosedMap_firstCountable_fibers hcont hcl hfib,
    fun _ hs ↦ hs.isCompact, fun _ hs ↦
      isClosed_of_isCountablyCompact_of_forall_frechetUrysohnSpace (fun _ _ ↦ inferInstance) hs⟩

/-- Positive witness on `ℝ × ℝ → ℝ`: the first projection `Prod.fst : ℝ × ℝ → ℝ` is a continuous
surjection with first-countable fibers onto `ℝ`. -/
theorem positiveWitness_real_prod :
    Continuous (Prod.fst : ℝ × ℝ → ℝ) ∧ Surjective (Prod.fst : ℝ × ℝ → ℝ) ∧
      FirstCountableTopology ℝ ∧
      (∀ y : ℝ, FirstCountableTopology ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {y})) ∧
      FirstCountableTopology (ℝ × ℝ) ∧ StronglyFrechetUrysohnSpace (ℝ × ℝ) ∧
      StrictlyFrechetUrysohnSpace (ℝ × ℝ) ∧
      (∀ s : Set (ℝ × ℝ), IsSeqCompact s → IsCompact s) ∧
      (∀ s : Set (ℝ × ℝ), IsCountablyCompact s → IsClosed s) :=
  ⟨continuous_fst, fun y ↦ ⟨(y, 0), rfl⟩, inferInstance, fun _ ↦ inferInstance, inferInstance,
    inferInstance, inferInstance, fun _ hs ↦ hs.isCompact, fun _ hs ↦
      isClosed_of_isCountablyCompact_of_forall_frechetUrysohnSpace (fun _ _ ↦ by infer_instance) hs⟩

end PositiveWitnesses

/-! ### Genuine Hausdorff non-regular counterexample `OmegaSeqSplitSpace` -/

section OmegaSeqSplitSpace

private lemma succ_lt_aleph_one_ord {a : Ordinal.{0}}
    (ha : a < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    Order.succ a < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ha

private lemma countable_Iio_firstUncountableOrdinal (α : FirstUncountableOrdinal) :
    Countable ↥(Set.Iio α) := by
  have hmk : Cardinal.mk ↥(Set.Iio α.1) ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le]
    exact Order.lt_succ_iff.mp ((Cardinal.lt_ord.mp α.2).trans_eq Cardinal.succ_aleph0.symm)
  have : Countable ↥(Set.Iio α.1) := Cardinal.mk_le_aleph0_iff.mp (by simpa using hmk)
  exact Injective.countable (f := fun x : ↥(Set.Iio α) ↦ (⟨x.1.1, x.2⟩ : ↥(Set.Iio α.1)))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥(Set.Iio α.1) ↦ z.1) h))

/-- The space `FirstUncountableOrdinal` of all countable ordinals is first-countable. -/
theorem firstCountableTopology_firstUncountableOrdinal :
    FirstCountableTopology FirstUncountableOrdinal := ⟨fun α ↦ by
  by_cases hα0 : (α : Ordinal.{0}) = 0
  · let a₁ : FirstUncountableOrdinal := ⟨1, by
      change (1 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord
      rw [Cardinal.lt_ord, Ordinal.card_one]
      exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)⟩
    have hIio : Set.Iio a₁ = {α} := by
      ext β; simp only [Set.mem_Iio, Set.mem_singleton_iff, Subtype.ext_iff, hα0]
      change (β : Ordinal.{0}) < 1 ↔ (β : Ordinal.{0}) = 0
      have hsucc0 : Order.succ (0 : Ordinal.{0}) = 1 := by simp [Order.succ_eq_add_one]
      exact ⟨fun h ↦ le_zero_iff.mp (Order.lt_succ_iff.mp (hsucc0.symm ▸ h)),
        fun h ↦ h ▸ zero_lt_one⟩
    have hmem : ({α} : Set FirstUncountableOrdinal) ∈ 𝓝 α :=
      hIio ▸ isOpen_Iio.mem_nhds (by change (α : Ordinal.{0}) < 1; rw [hα0]; exact zero_lt_one)
    rw [le_antisymm (le_pure_iff.mpr hmem) (pure_le_nhds α)]; infer_instance
  · have hα_pos : (⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩ :
        FirstUncountableOrdinal) < α :=
      lt_of_le_of_ne (bot_le : (0 : Ordinal.{0}) ≤ α.1) fun h ↦ hα0 (congrArg Subtype.val h).symm
    let α' : FirstUncountableOrdinal := ⟨Order.succ α.1, succ_lt_aleph_one_ord α.2⟩
    have hα_lt : α < α' := Order.lt_succ α.1
    have : Countable ↥(Set.Iio α) := countable_Iio_firstUncountableOrdinal α
    exact (Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ by
      obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' ⟨_, hα_pos⟩ ⟨_, hα_lt⟩).mp hS
      exact ⟨⟨l, hl⟩, trivial, fun _ hz ↦ hlu ⟨hz.1, lt_of_lt_of_le hz.2
        (Order.succ_le_of_lt (show α.1 < u.1 from hu) : α'.1 ≤ u.1)⟩⟩,
     fun ⟨β, _, hβS⟩ ↦ mem_of_superset (isOpen_Ioo.mem_nhds ⟨β.2, hα_lt⟩) hβS⟩ :
      (𝓝 α).HasBasis (fun _ : ↥(Set.Iio α) ↦ True) fun β ↦ Set.Ioo β.1 α').isCountablyGenerated⟩

/-- The one-point compactification `OnePoint ℕ` of the discrete space `ℕ` is first-countable. -/
theorem firstCountableTopology_onePoint_nat : FirstCountableTopology (OnePoint ℕ) := ⟨fun x ↦ by
  induction x using OnePoint.rec with
  | infty =>
    exact (Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ by
        obtain ⟨s, ⟨_, hs_comp⟩, hsS⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hS
        obtain ⟨M, hM⟩ := hs_comp.finite_of_discrete.bddAbove
        refine ⟨M + 1, trivial, subset_trans ?_ hsS⟩
        rintro z (⟨n, hn, rfl⟩ | rfl)
        · simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hn
          exact Or.inl ⟨n, fun hns ↦ by have := hM hns; omega, rfl⟩
        · exact Or.inr rfl,
       fun ⟨N, _, hNS⟩ ↦ OnePoint.hasBasis_nhds_infty.mem_iff.mpr
        ⟨Finset.range N, ⟨isClosed_discrete _, (Finset.finite_toSet _).isCompact⟩, hNS⟩⟩ :
      (𝓝 (∞ : OnePoint ℕ)).HasBasis (fun _ : ℕ ↦ True)
        fun N ↦ (↑) '' (Finset.range N : Set ℕ)ᶜ ∪ {∞}).isCountablyGenerated
  | coe n => rw [OnePoint.nhds_coe_eq, nhds_discrete, Filter.map_pure]; infer_instance⟩

/-- The Hausdorff non-regular counterexample space $\Omega_{\mathrm{seq}}$ on
$(\Omega_0 \times \mathrm{OnePoint}\,\mathbb{N}) \oplus \mathrm{Unit}$. -/
@[expose] def OmegaSeqSplitSpace : Type 1 := (FirstUncountableOrdinal × OnePoint ℕ) ⊕ Unit

namespace OmegaSeqSplitSpace

/-- Canonical inclusion of `FirstUncountableOrdinal × OnePoint ℕ` into `OmegaSeqSplitSpace`. -/
def inl (p : FirstUncountableOrdinal × OnePoint ℕ) : OmegaSeqSplitSpace := Sum.inl p

theorem inl_def (p : FirstUncountableOrdinal × OnePoint ℕ) : inl p = Sum.inl p := by rfl

/-- The unique non-isolated apex `Sum.inr ()` of `OmegaSeqSplitSpace`. -/
def apex : OmegaSeqSplitSpace := Sum.inr ()

theorem apex_def : apex = Sum.inr () := by rfl

/-- Base ordinal `0` in `FirstUncountableOrdinal`. -/
def zeroOrd : FirstUncountableOrdinal := ⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩

@[simp, grind =] theorem inl_inj {p q : FirstUncountableOrdinal × OnePoint ℕ} :
    inl p = inl q ↔ p = q := Sum.inl_injective.eq_iff

@[simp] theorem inl_ne_apex (p : FirstUncountableOrdinal × OnePoint ℕ) :
    inl p ≠ apex := Sum.inl_ne_inr

@[simp] theorem apex_ne_inl (p : FirstUncountableOrdinal × OnePoint ℕ) :
    apex ≠ inl p := Sum.inr_ne_inl

/-- `OmegaSeqSplitSpace.inl` is injective. -/
theorem inl_injective : Injective inl := Sum.inl_injective

/-- Every point of `OmegaSeqSplitSpace` is either `inl p` for some `p` or `apex`. -/
theorem eq_inl_or_apex (x : OmegaSeqSplitSpace) : (∃ p, x = inl p) ∨ x = apex := by
  change (∃ p, x = Sum.inl p) ∨ x = Sum.inr ()
  rcases x with p | ⟨⟩
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr rfl

/-- Basic neighborhood `{apex} ∪ {inl (α, ↑n) | β < α ∧ N ≤ n}` of `OmegaSeqSplitSpace.apex`. -/
def basicNbhd (β : FirstUncountableOrdinal) (N : ℕ) : Set OmegaSeqSplitSpace :=
  {apex} ∪ {x : OmegaSeqSplitSpace | ∃ (α : FirstUncountableOrdinal) (n : ℕ),
    β < α ∧ N ≤ n ∧ x = inl (α, (n : OnePoint ℕ))}

theorem basicNbhd_def (β : FirstUncountableOrdinal) (N : ℕ) :
    basicNbhd β N = {apex} ∪ {x : OmegaSeqSplitSpace | ∃ (α : FirstUncountableOrdinal) (n : ℕ),
      β < α ∧ N ≤ n ∧ x = inl (α, (n : OnePoint ℕ))} := by rfl

@[simp] theorem apex_mem_basicNbhd (β : FirstUncountableOrdinal) (N : ℕ) :
    apex ∈ basicNbhd β N := Or.inl rfl

@[grind =] theorem mem_basicNbhd_iff {β : FirstUncountableOrdinal} {N : ℕ}
    {x : OmegaSeqSplitSpace} : x ∈ basicNbhd β N ↔ x = apex ∨
      ∃ (α : FirstUncountableOrdinal) (n : ℕ), β < α ∧ N ≤ n ∧ x = inl (α, (n : OnePoint ℕ)) :=
  Iff.rfl

@[simp, grind =] theorem inl_coe_mem_basicNbhd_iff {β α : FirstUncountableOrdinal} {N n : ℕ} :
    inl (α, (n : OnePoint ℕ)) ∈ basicNbhd β N ↔ β < α ∧ N ≤ n :=
  ⟨fun h ↦ by
    rcases h with hEq | ⟨α', n', hβα', hNn', hEq⟩
    · exact False.elim (inl_ne_apex _ hEq)
    · obtain ⟨rfl, hn⟩ := Prod.ext_iff.mp (inl_inj.mp hEq)
      exact ⟨hβα', (OnePoint.coe_eq_coe.mp hn) ▸ hNn'⟩,
   fun ⟨hβα, hNn⟩ ↦ Or.inr ⟨α, n, hβα, hNn, rfl⟩⟩

@[simp] theorem inl_infty_notMem_basicNbhd (β α : FirstUncountableOrdinal) (N : ℕ) :
    inl (α, ∞) ∉ basicNbhd β N := fun h ↦ by
  rcases h with hEq | ⟨_, n, _, _, hEq⟩
  · exact inl_ne_apex _ hEq
  · exact OnePoint.coe_ne_infty n (Prod.ext_iff.mp (inl_inj.mp hEq)).2.symm

end OmegaSeqSplitSpace

/-- The split-apex topology on `OmegaSeqSplitSpace`. -/
instance instTopologicalSpaceOmegaSeqSplitSpace : TopologicalSpace OmegaSeqSplitSpace where
  IsOpen S := IsOpen (OmegaSeqSplitSpace.inl ⁻¹' S) ∧ (OmegaSeqSplitSpace.apex ∈ S →
    ∃ (β : FirstUncountableOrdinal) (N : ℕ), OmegaSeqSplitSpace.basicNbhd β N ⊆ S)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ ⟨OmegaSeqSplitSpace.zeroOrd, 0, subset_univ _⟩⟩
  isOpen_inter S T hS hT := ⟨hS.1.inter hT.1, fun hST ↦ by
    obtain ⟨β₁, N₁, h₁⟩ := hS.2 hST.1; obtain ⟨β₂, N₂, h₂⟩ := hT.2 hST.2
    refine ⟨max β₁ β₂, max N₁ N₂, fun x hx ↦ ⟨h₁ ?_, h₂ ?_⟩⟩ <;>
      · rcases hx with rfl | ⟨α, n, hβα, hNn, rfl⟩
        · exact OmegaSeqSplitSpace.apex_mem_basicNbhd _ _
        · exact OmegaSeqSplitSpace.inl_coe_mem_basicNbhd_iff.mpr
            ⟨lt_of_le_of_lt (by simp) hβα, le_trans (by simp) hNn⟩⟩
  isOpen_sUnion 𝒮 h𝒮 :=
    ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun S hS ↦ (h𝒮 S hS).1, fun hmem ↦
      let ⟨S, hS𝒮, hS⟩ := mem_sUnion.mp hmem
      let ⟨β, N, hBN⟩ := (h𝒮 S hS𝒮).2 hS
      ⟨β, N, hBN.trans (subset_sUnion_of_mem hS𝒮)⟩⟩

/-- `OmegaSeqSplitSpace` is nontrivial. -/
instance instNontrivialOmegaSeqSplitSpace : Nontrivial OmegaSeqSplitSpace :=
  ⟨⟨OmegaSeqSplitSpace.apex, OmegaSeqSplitSpace.inl (OmegaSeqSplitSpace.zeroOrd, ∞),
    OmegaSeqSplitSpace.apex_ne_inl _⟩⟩

namespace OmegaSeqSplitSpace

theorem isOpen_iff {S : Set OmegaSeqSplitSpace} : IsOpen S ↔ IsOpen (inl ⁻¹' S) ∧
    (apex ∈ S → ∃ (β : FirstUncountableOrdinal) (N : ℕ), basicNbhd β N ⊆ S) := Iff.rfl

/-- Every `OmegaSeqSplitSpace.basicNbhd β N` is open in `OmegaSeqSplitSpace`. -/
theorem isOpen_basicNbhd (β : FirstUncountableOrdinal) (N : ℕ) : IsOpen (basicNbhd β N) := by
  refine isOpen_iff.mpr ⟨?_, fun _ ↦ ⟨β, N, Subset.rfl⟩⟩
  have hpre : inl ⁻¹' basicNbhd β N = Set.Ioi β ×ˢ ((↑) '' Set.Ici N) := by
    ext ⟨α, y⟩; induction y using OnePoint.rec with
    | infty => simp
    | coe n => simp only [mem_preimage, inl_coe_mem_basicNbhd_iff, mem_prod, mem_Ioi, mem_image,
        mem_Ici, OnePoint.coe_eq_coe, exists_eq_right]
  rw [hpre]; exact isOpen_Ioi.prod (OnePoint.isOpen_image_coe.mpr (isOpen_discrete _))

/-- The canonical inclusion `OmegaSeqSplitSpace.inl` is an open embedding. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding inl :=
  .of_continuous_injective_isOpenMap (continuous_def.mpr fun _ hS ↦ hS.1) inl_injective fun U hUo ↦
    isOpen_iff.mpr ⟨by simpa only [preimage_image_eq _ inl_injective] using hUo,
      fun ⟨_, _, hEq⟩ ↦ False.elim (inl_ne_apex _ hEq)⟩

/-- Neighborhood characterization at `OmegaSeqSplitSpace.apex`. -/
theorem mem_nhds_apex_iff {S : Set OmegaSeqSplitSpace} :
    S ∈ 𝓝 apex ↔ ∃ (β : FirstUncountableOrdinal) (N : ℕ), basicNbhd β N ⊆ S :=
  ⟨fun hS ↦ let ⟨_, hVS, hVo, haV⟩ := mem_nhds_iff.mp hS
    let ⟨β, N, hBN⟩ := (isOpen_iff.mp hVo).2 haV; ⟨β, N, hBN.trans hVS⟩,
   fun ⟨β, N, hBN⟩ ↦ mem_nhds_iff.mpr ⟨basicNbhd β N, hBN, isOpen_basicNbhd β N,
    apex_mem_basicNbhd β N⟩⟩

end OmegaSeqSplitSpace

private lemma t2_sep_inl_apex (α₁ : FirstUncountableOrdinal) (z₁ : OnePoint ℕ) :
    ∃ U V : Set OmegaSeqSplitSpace, IsOpen U ∧ IsOpen V ∧
      OmegaSeqSplitSpace.inl (α₁, z₁) ∈ U ∧ OmegaSeqSplitSpace.apex ∈ V ∧ Disjoint U V := by
  induction z₁ using OnePoint.rec with
  | infty =>
    let U := Set.Iio (⟨Order.succ α₁.1, succ_lt_aleph_one_ord α₁.2⟩ : FirstUncountableOrdinal) ×ˢ
      (Set.univ : Set (OnePoint ℕ))
    refine ⟨OmegaSeqSplitSpace.inl '' U, OmegaSeqSplitSpace.basicNbhd α₁ 0,
      OmegaSeqSplitSpace.isOpenEmbedding_inl.isOpenMap U (isOpen_Iio.prod isOpen_univ),
      OmegaSeqSplitSpace.isOpen_basicNbhd α₁ 0, ⟨(α₁, ∞), ⟨Order.lt_succ α₁.1, trivial⟩, rfl⟩,
      OmegaSeqSplitSpace.apex_mem_basicNbhd _ _, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨⟨α, z⟩, ⟨hα, -⟩, rfl⟩ hB
    rcases OmegaSeqSplitSpace.mem_basicNbhd_iff.mp hB with hEq | ⟨α', _, hα', -, hEq⟩
    · exact OmegaSeqSplitSpace.inl_ne_apex _ hEq
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.mp (OmegaSeqSplitSpace.inl_inj.mp hEq)
      exact not_lt_of_ge (Order.lt_succ_iff.mp (show α.1 < Order.succ α₁.1 from hα)) hα'
  | coe m =>
    let U : Set (FirstUncountableOrdinal × OnePoint ℕ) := Set.univ ×ˢ {(m : OnePoint ℕ)}
    refine ⟨OmegaSeqSplitSpace.inl '' U,
      OmegaSeqSplitSpace.basicNbhd OmegaSeqSplitSpace.zeroOrd (m + 1),
      OmegaSeqSplitSpace.isOpenEmbedding_inl.isOpenMap U (isOpen_univ.prod (by
        simpa only [image_singleton] using OnePoint.isOpen_image_coe.mpr (isOpen_discrete {m}))),
      OmegaSeqSplitSpace.isOpen_basicNbhd _ _, ⟨(α₁, ↑m), ⟨trivial, rfl⟩, rfl⟩,
      OmegaSeqSplitSpace.apex_mem_basicNbhd _ _, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨⟨α, z⟩, ⟨-, hz⟩, rfl⟩ hB; rw [mem_singleton_iff] at hz; subst hz
    rw [OmegaSeqSplitSpace.inl_coe_mem_basicNbhd_iff] at hB; omega

/-- `OmegaSeqSplitSpace` is Hausdorff (`T2Space`). -/
instance instT2SpaceOmegaSeqSplitSpace : T2Space OmegaSeqSplitSpace := ⟨fun x y hxy ↦ by
  rcases OmegaSeqSplitSpace.eq_inl_or_apex x with ⟨⟨α₁, z₁⟩, rfl⟩ | rfl <;>
    rcases OmegaSeqSplitSpace.eq_inl_or_apex y with ⟨⟨α₂, z₂⟩, rfl⟩ | rfl
  · obtain ⟨U, V, hUo, hVo, h1, h2, hUV⟩ :=
      t2_separation (fun h ↦ hxy (congrArg OmegaSeqSplitSpace.inl h) : (α₁, z₁) ≠ (α₂, z₂))
    exact ⟨OmegaSeqSplitSpace.inl '' U, OmegaSeqSplitSpace.inl '' V,
      OmegaSeqSplitSpace.isOpenEmbedding_inl.isOpenMap U hUo,
      OmegaSeqSplitSpace.isOpenEmbedding_inl.isOpenMap V hVo, mem_image_of_mem _ h1,
      mem_image_of_mem _ h2, disjoint_image_of_injective OmegaSeqSplitSpace.inl_injective hUV⟩
  · exact t2_sep_inl_apex α₁ z₁
  · obtain ⟨U, V, hUo, hVo, h1, h2, hUV⟩ := t2_sep_inl_apex α₂ z₂
    exact ⟨V, U, hVo, hUo, h2, h1, hUV.symm⟩
  · exact False.elim (hxy rfl)⟩

private lemma tendsto_nat_coe_infty :
    Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 (∞ : OnePoint ℕ)) := by
  simpa [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
    (OnePoint.tendsto_coe_infty (X := ℕ))

/-- `OmegaSeqSplitSpace` is not regular. -/
theorem not_regularSpace_omegaSeqSplitSpace : ¬ RegularSpace OmegaSeqSplitSpace := by
  intro _
  let F : Set OmegaSeqSplitSpace :=
    Set.range fun α : FirstUncountableOrdinal ↦ OmegaSeqSplitSpace.inl (α, ∞)
  have hF_cl : IsClosed F := by
    rw [← isOpen_compl_iff, OmegaSeqSplitSpace.isOpen_iff]
    refine ⟨?_, fun _ ↦ ⟨OmegaSeqSplitSpace.zeroOrd, 0, fun x hx ↦ ?_⟩⟩
    · have hpre : OmegaSeqSplitSpace.inl ⁻¹' Fᶜ = Set.univ ×ˢ Set.range ((↑) : ℕ → OnePoint ℕ) := by
        ext ⟨α, y⟩; simp only [F, mem_preimage, mem_compl_iff, mem_range, mem_prod, mem_univ,
          true_and]
        induction y using OnePoint.rec with
        | infty => exact ⟨fun h ↦ False.elim (h ⟨α, rfl⟩),
            fun ⟨n, hn⟩ ↦ False.elim (OnePoint.coe_ne_infty n hn)⟩
        | coe n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ⟨_, hEq⟩ ↦
            OnePoint.coe_ne_infty n (Prod.ext_iff.mp (OmegaSeqSplitSpace.inl_inj.mp hEq)).2.symm⟩
      rw [hpre]; exact isOpen_univ.prod OnePoint.isOpen_range_coe
    · rintro ⟨α, hEq⟩; rcases OmegaSeqSplitSpace.mem_basicNbhd_iff.mp hx with h | ⟨_, n, _, _, h⟩
      · exact OmegaSeqSplitSpace.inl_ne_apex _ (hEq.trans h)
      · exact OnePoint.coe_ne_infty n
          (Prod.ext_iff.mp (OmegaSeqSplitSpace.inl_inj.mp (hEq.trans h))).2.symm
  obtain ⟨C, hC_nhds, hC_cl, hC_sub⟩ := exists_mem_nhds_isClosed_subset
    (hF_cl.isOpen_compl.mem_nhds fun ⟨_, h⟩ ↦ OmegaSeqSplitSpace.inl_ne_apex _ h)
  obtain ⟨β, N, hBN⟩ := OmegaSeqSplitSpace.mem_nhds_apex_iff.mp hC_nhds
  let α : FirstUncountableOrdinal := ⟨Order.succ β.1, succ_lt_aleph_one_ord β.2⟩
  exact hC_sub (hC_cl.mem_of_tendsto ((OmegaSeqSplitSpace.isOpenEmbedding_inl.continuous.tendsto
    (α, ∞)).comp ((tendsto_const_nhds (x := α)).prodMk_nhds (tendsto_nat_coe_infty.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_add_left n N)⟩))))
    (Eventually.of_forall fun n ↦ hBN (OmegaSeqSplitSpace.inl_coe_mem_basicNbhd_iff.mpr
      ⟨Order.lt_succ β.1, Nat.le_add_right N n⟩))) ⟨α, rfl⟩

private lemma seqCompactSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SeqCompactSpace X] [SeqCompactSpace Y] : SeqCompactSpace (X × Y) := ⟨fun u _ ↦ by
  obtain ⟨a, φ, hφ, hlim₁⟩ := SeqCompactSpace.tendsto_subseq (fun n ↦ (u n).1)
  obtain ⟨b, ψ, hψ, hlim₂⟩ := SeqCompactSpace.tendsto_subseq (fun k ↦ (u (φ k)).2)
  exact ⟨(a, b), mem_univ _, φ ∘ ψ, hφ.comp hψ, (hlim₁.comp hψ.tendsto_atTop).prodMk_nhds hlim₂⟩⟩

/-- `OmegaSeqSplitSpace` is sequentially compact. -/
instance instSeqCompactSpaceOmegaSeqSplitSpace : SeqCompactSpace OmegaSeqSplitSpace := ⟨fun u _ ↦ by
  by_cases hfx : ∃ᶠ n in atTop, u n = OmegaSeqSplitSpace.apex
  · obtain ⟨φ, hφ, hu⟩ := extraction_of_frequently_atTop hfx
    exact ⟨OmegaSeqSplitSpace.apex, mem_univ _, φ, hφ, tendsto_const_nhds.congr fun n ↦ (hu n).symm⟩
  · rw [not_frequently] at hfx; obtain ⟨N, hN⟩ := eventually_atTop.mp hfx
    choose p hp using fun k ↦ show ∃ p, u (k + N) = OmegaSeqSplitSpace.inl p from
      (OmegaSeqSplitSpace.eq_inl_or_apex (u (k + N))).resolve_right
        (hN (k + N) (Nat.le_add_left N k))
    have : SeqCompactSpace FirstUncountableOrdinal := seqCompactSpace_firstUncountableOrdinal
    have : FirstCountableTopology (OnePoint ℕ) := firstCountableTopology_onePoint_nat
    have : SeqCompactSpace (OnePoint ℕ) := inferInstance
    have : SeqCompactSpace (FirstUncountableOrdinal × OnePoint ℕ) := seqCompactSpace_prod
    obtain ⟨q, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq p
    exact ⟨OmegaSeqSplitSpace.inl q, mem_univ _, fun k ↦ φ k + N,
      fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) N,
      ((OmegaSeqSplitSpace.isOpenEmbedding_inl.continuous.tendsto q).comp hlim).congr
        fun k ↦ (hp (φ k)).symm⟩⟩

/-- `OmegaSeqSplitSpace` is countably compact. -/
instance instCountablyCompactSpaceOmegaSeqSplitSpace : CountablyCompactSpace OmegaSeqSplitSpace :=
  inferInstance

namespace OmegaSeqSplitSpace

/-- The canonical projection `OmegaSeqSplitSpace → OnePoint ℕ`. -/
def proj : OmegaSeqSplitSpace → OnePoint ℕ
  | Sum.inl p => p.2
  | Sum.inr () => ∞

lemma proj_def (x : OmegaSeqSplitSpace) :
    proj x = match x with | Sum.inl p => p.2 | Sum.inr () => ∞ := by rfl

@[simp] theorem proj_inl (α : FirstUncountableOrdinal) (y : OnePoint ℕ) :
    proj (inl (α, y)) = y := by rfl

@[simp] theorem proj_apex : proj apex = ∞ := by rfl

/-- `OmegaSeqSplitSpace.proj` is continuous. -/
theorem continuous_proj : Continuous proj := by
  refine continuous_def.mpr fun V hVo ↦ isOpen_iff.mpr ⟨hVo.preimage continuous_snd, fun ha ↦ ?_⟩
  obtain ⟨_, hs_comp⟩ := (OnePoint.isOpen_iff_of_mem (ha : (∞ : OnePoint ℕ) ∈ V)).mp hVo
  obtain ⟨M, hM⟩ := hs_comp.finite_of_discrete.bddAbove
  refine ⟨zeroOrd, M + 1, fun x hx ↦ ?_⟩
  rcases mem_basicNbhd_iff.mp hx with rfl | ⟨α, n, _, hNn, rfl⟩
  · exact ha
  · by_contra hnV; exact Nat.not_succ_le_self M (hNn.trans (hM hnV))

/-- `OmegaSeqSplitSpace.proj` is surjective. -/
theorem surjective_proj : Surjective proj := fun y ↦ ⟨inl (zeroOrd, y), rfl⟩

/-- `OmegaSeqSplitSpace.proj` is a closed map. -/
theorem isClosedMap_proj : IsClosedMap proj := by
  intro F hFcl; by_cases hinfty : (∞ : OnePoint ℕ) ∈ proj '' F
  · exact (OnePoint.isClosed_iff_of_mem hinfty).mpr (isClosed_discrete _)
  · rw [OnePoint.isClosed_iff_of_notMem hinfty]; refine ⟨isClosed_discrete _, ?_⟩
    by_cases hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' (proj '' F)).Finite
    · exact hfin.isCompact
    · have hinf_set : (((↑) : ℕ → OnePoint ℕ) ⁻¹' (proj '' F)).Infinite := hfin
      let emb := hinf_set.natEmbedding _; let n : ℕ → ℕ := fun k ↦ (emb k).1
      choose x hxF hpx using fun k ↦ show ∃ x ∈ F, proj x = (n k : OnePoint ℕ) from (emb k).2
      choose α hα using fun k ↦ show ∃ α : FirstUncountableOrdinal,
          x k = inl (α, (n k : OnePoint ℕ)) from by
        rcases eq_inl_or_apex (x k) with ⟨⟨α, y⟩, hxk⟩ | hxk
        · have hy : y = (n k : OnePoint ℕ) := by have := hpx k; rw [hxk] at this; exact this
          exact ⟨α, by subst hy; exact hxk⟩
        · have := hpx k; rw [hxk] at this; exact False.elim (OnePoint.infty_ne_coe (n k) this)
      have : SeqCompactSpace FirstUncountableOrdinal := seqCompactSpace_firstUncountableOrdinal
      obtain ⟨α₀, φ, hφ, hα_lim⟩ := SeqCompactSpace.tendsto_subseq α
      have hsub_inj : Injective (fun k ↦ n (φ k)) :=
        (Subtype.val_injective.comp emb.injective).comp hφ.injective
      have hsub : Tendsto (fun k ↦ n (φ k)) atTop atTop := by
        simpa only [Nat.cofinite_eq_atTop] using hsub_inj.tendsto_cofinite
      exact False.elim (hinfty ⟨inl (α₀, ∞), hFcl.mem_of_tendsto
        (((isOpenEmbedding_inl.continuous.tendsto (α₀, ∞)).comp
          (hα_lim.prodMk_nhds (tendsto_nat_coe_infty.comp hsub))).congr fun k ↦ (hα (φ k)).symm)
        (Eventually.of_forall fun k ↦ hxF (φ k)), rfl⟩)

/-- Every fiber of `OmegaSeqSplitSpace.proj` is first-countable. -/
theorem firstCountableTopology_fiber (y : OnePoint ℕ) : FirstCountableTopology (proj ⁻¹' {y}) := by
  have : FirstCountableTopology FirstUncountableOrdinal :=
    firstCountableTopology_firstUncountableOrdinal
  have g_emb : IsEmbedding (fun α : FirstUncountableOrdinal ↦ (α, y)) := .of_leftInverse
    (f := Prod.fst) (fun _ ↦ rfl) continuous_fst (continuous_id.prodMk continuous_const)
  let f : FirstUncountableOrdinal → proj ⁻¹' {y} := fun α ↦ ⟨inl (α, y), rfl⟩
  have hf_open : IsOpenEmbedding f := ⟨.of_comp
    ((isOpenEmbedding_inl.continuous.comp g_emb.continuous).subtype_mk _)
    continuous_subtype_val (isOpenEmbedding_inl.isEmbedding.comp g_emb), by
    have hr : Set.range f = Subtype.val ⁻¹' Set.range inl := by
      ext ⟨x, hx⟩; rcases eq_inl_or_apex x with ⟨⟨α, z⟩, rfl⟩ | rfl
      · have hzy : z = y := hx; subst hzy; exact ⟨fun _ ↦ ⟨(α, z), rfl⟩, fun _ ↦ ⟨α, rfl⟩⟩
      · exact ⟨fun ⟨_, h⟩ ↦ False.elim (inl_ne_apex _ (congrArg Subtype.val h)),
          fun ⟨_, h⟩ ↦ False.elim (inl_ne_apex _ h)⟩
    exact hr ▸ isOpenEmbedding_inl.isOpen_range.preimage continuous_subtype_val⟩
  refine ⟨fun ⟨x, hz⟩ ↦ ?_⟩
  rcases eq_inl_or_apex x with ⟨⟨α, z'⟩, rfl⟩ | rfl
  · have hzy : z' = y := hz; subst hzy
    change (𝓝 (f α)).IsCountablyGenerated; rw [← hf_open.map_nhds_eq α]; infer_instance
  · have hsing : ({⟨apex, hz⟩} : Set (proj ⁻¹' {y})) = Subtype.val ⁻¹' basicNbhd zeroOrd 0 := by
      ext ⟨x', hz'⟩; rcases eq_inl_or_apex x' with ⟨⟨α, z'⟩, rfl⟩ | rfl
      · refine ⟨fun h ↦ False.elim (inl_ne_apex _ (congrArg Subtype.val h)), fun h ↦ ?_⟩
        have hzy : z' = ∞ := hz'.trans hz.symm; subst hzy
        exact False.elim (inl_infty_notMem_basicNbhd _ _ _ h)
      · exact ⟨fun _ ↦ apex_mem_basicNbhd _ _, fun _ ↦ rfl⟩
    have hmem : ({⟨apex, hz⟩} : Set (proj ⁻¹' {y})) ∈ 𝓝 (⟨apex, hz⟩ : proj ⁻¹' {y}) := hsing ▸
      ((isOpen_basicNbhd _ _).preimage continuous_subtype_val).mem_nhds (apex_mem_basicNbhd _ _)
    rw [le_antisymm (le_pure_iff.mpr hmem) (pure_le_nhds _)]; infer_instance

/-- Every sequentially compact subset of `OnePoint ℕ` is closed. -/
theorem isClosed_of_isSeqCompact_onePoint_nat :
    ∀ s : Set (OnePoint ℕ), IsSeqCompact s → IsClosed s := by
  have : FirstCountableTopology (OnePoint ℕ) := firstCountableTopology_onePoint_nat
  exact fun _ hs ↦ isClosed_of_isSeqCompact_of_forall_sequentialSpace (fun _ _ ↦ inferInstance) hs

/-- Every sequentially compact subset of any fiber of `OmegaSeqSplitSpace.proj` is closed. -/
theorem isClosed_of_isSeqCompact_fiber (y : OnePoint ℕ) :
    ∀ s : Set (proj ⁻¹' {y}), IsSeqCompact s → IsClosed s := by
  have : FirstCountableTopology (proj ⁻¹' {y}) := firstCountableTopology_fiber y
  exact fun _ hs ↦ isClosed_of_isSeqCompact_of_forall_sequentialSpace (fun _ _ ↦ inferInstance) hs

/-- `OmegaSeqSplitSpace` is not first-countable. -/
theorem not_firstCountableTopology : ¬ FirstCountableTopology OmegaSeqSplitSpace := by
  intro _; obtain ⟨W, _, hW_mem⟩ := (𝓝 apex).exists_antitone_seq
  choose β N hBN using fun n : ℕ ↦ mem_nhds_apex_iff.mp (hW_mem.mpr ⟨n, Subset.rfl⟩)
  let b : Ordinal.{0} := ⨆ n : ℕ, (β n).1
  have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun n ↦ (Cardinal.ord_aleph 1 ▸ (β n).2)
  let γ : FirstUncountableOrdinal := ⟨Order.succ b, succ_lt_aleph_one_ord hb_lt⟩
  have hβγ : ∀ n, β n < γ := fun n ↦ by
    change (β n).1 < Order.succ b
    exact lt_of_le_of_lt (le_ciSup Ordinal.bddAbove_of_small n) (Order.lt_succ b)
  obtain ⟨k, hk⟩ := hW_mem.mp (mem_nhds_apex_iff.mpr ⟨γ, 0, Subset.rfl⟩)
  exact lt_irrefl γ (inl_coe_mem_basicNbhd_iff.mp
    (hk (hBN k (inl_coe_mem_basicNbhd_iff.mpr ⟨hβγ k, le_rfl⟩)))).1

/-- The range of `Sum.inl : FirstUncountableOrdinal × OnePoint ℕ → OmegaSeqSplitSpace` is
sequentially compact. -/
theorem isSeqCompact_range_inl : IsSeqCompact (Set.range (Sum.inl :
    FirstUncountableOrdinal × OnePoint ℕ → OmegaSeqSplitSpace) : Set OmegaSeqSplitSpace) := by
  have : SeqCompactSpace FirstUncountableOrdinal := seqCompactSpace_firstUncountableOrdinal
  have : FirstCountableTopology (OnePoint ℕ) := firstCountableTopology_onePoint_nat
  have : SeqCompactSpace (OnePoint ℕ) := inferInstance
  have : SeqCompactSpace (FirstUncountableOrdinal × OnePoint ℕ) := seqCompactSpace_prod
  change IsSeqCompact (Set.range inl)
  rw [← image_univ, ← isOpenEmbedding_inl.isInducing.isSeqCompact_iff]; exact isSeqCompact_univ

/-- The range of `Sum.inl : FirstUncountableOrdinal × OnePoint ℕ → OmegaSeqSplitSpace` is not
closed (`apex` belongs to its closure). -/
theorem not_isClosed_range_inl : ¬ IsClosed (Set.range (Sum.inl :
    FirstUncountableOrdinal × OnePoint ℕ → OmegaSeqSplitSpace) : Set OmegaSeqSplitSpace) := by
  intro hcl; change IsClosed (Set.range inl) at hcl
  have hcomp : (Set.range inl)ᶜ = {apex} := by
    ext x; rcases eq_inl_or_apex x with ⟨p, rfl⟩ | rfl <;> simp
  obtain ⟨β, N, hBN⟩ := (isOpen_iff.mp (hcomp ▸ hcl.isOpen_compl :
    IsOpen ({apex} : Set OmegaSeqSplitSpace))).2 rfl
  let α : FirstUncountableOrdinal := ⟨Order.succ β.1, succ_lt_aleph_one_ord β.2⟩
  have hβα : β < α := Order.lt_succ β.1
  have hmem : inl (α, (N : OnePoint ℕ)) ∈ basicNbhd β N :=
    inl_coe_mem_basicNbhd_iff.mpr ⟨hβα, le_rfl⟩
  exact inl_ne_apex _ (hBN hmem)

/-- `OmegaSeqSplitSpace` is not sequential. -/
theorem not_sequentialSpace : ¬ SequentialSpace OmegaSeqSplitSpace := by
  intro _; refine not_isClosed_range_inl (IsSeqClosed.isClosed fun u a hu ha ↦ ?_)
  choose p hp using hu
  let b : Ordinal.{0} := ⨆ k : ℕ, (p k).1.1
  have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun k ↦ (Cardinal.ord_aleph 1 ▸ (p k).1.2)
  rcases eq_inl_or_apex a with ⟨q, rfl⟩ | rfl
  · exact mem_range_self q
  · have hev : ∀ᶠ k in atTop, u k ∈ basicNbhd ⟨b, hb_lt⟩ 0 :=
      ha (mem_nhds_apex_iff.mpr ⟨⟨b, hb_lt⟩, 0, Subset.rfl⟩)
    obtain ⟨k, hk⟩ := hev.exists
    rcases mem_basicNbhd_iff.mp (hp k ▸ hk) with hEq | ⟨α, _, hγα, _, hEq⟩
    · exact False.elim (inl_ne_apex _ hEq)
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.mp (inl_inj.mp hEq)
      exact False.elim (not_lt_of_ge (le_ciSup Ordinal.bddAbove_of_small k) hγα)

end OmegaSeqSplitSpace

private lemma exists_proj_ulift_omegaSeqSplitSpace :
    ∃ f : OmegaSeqSplitSpace → ULift.{1} (OnePoint ℕ), Continuous f ∧ Surjective f ∧
      FirstCountableTopology (ULift.{1} (OnePoint ℕ)) ∧
      (∀ y : ULift.{1} (OnePoint ℕ), FirstCountableTopology (f ⁻¹' {y})) := by
  let e : ULift.{1} (OnePoint ℕ) ≃ₜ OnePoint ℕ := Homeomorph.ulift
  let f : OmegaSeqSplitSpace → ULift.{1} (OnePoint ℕ) := e.symm ∘ OmegaSeqSplitSpace.proj
  have : FirstCountableTopology (OnePoint ℕ) := firstCountableTopology_onePoint_nat
  refine ⟨f, e.symm.continuous.comp OmegaSeqSplitSpace.continuous_proj,
    e.symm.surjective.comp OmegaSeqSplitSpace.surjective_proj,
    e.isInducing.firstCountableTopology, fun y ↦ ?_⟩
  have heq : f ⁻¹' {y} = OmegaSeqSplitSpace.proj ⁻¹' {e y} := by ext x; simp [f, e.symm_apply_eq]
  rw [heq]; exact OmegaSeqSplitSpace.firstCountableTopology_fiber (e y)

private lemma isClosed_seq_of_fc {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (_ : FirstCountableTopology Z) : ∀ s : Set Z, IsSeqCompact s → IsClosed s :=
  fun _ hs ↦ isClosed_of_isSeqCompact_of_forall_sequentialSpace (fun _ _ ↦ inferInstance) hs

private lemma isClosed_cc_of_fc {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (_ : FirstCountableTopology Z) : ∀ s : Set Z, IsCountablyCompact s → IsClosed s :=
  fun _ hs ↦
    isClosed_of_isCountablyCompact_of_forall_frechetUrysohnSpace (fun _ _ ↦ inferInstance) hs

/-- Without regularity on the domain, first-countability fails to be a countably compact inverse
fiber property. -/
theorem not_isCountablyCompactInverseFiberProperty_firstCountableTopology :
    ¬ IsCountablyCompactInverseFiberProperty.{1} (fun Z _ ↦ FirstCountableTopology Z) := by
  intro h; obtain ⟨f, hf, hsurj, hY, hfib⟩ := exists_proj_ulift_omegaSeqSplitSpace
  exact OmegaSeqSplitSpace.not_firstCountableTopology (h hf hsurj hY hfib)

/-- Without regularity on the domain, first-countability fails to be a sequentially compact
inverse fiber property. -/
theorem not_isSeqCompactInverseFiberProperty_firstCountableTopology :
    ¬ IsSeqCompactInverseFiberProperty.{1} (fun Z _ ↦ FirstCountableTopology Z) := by
  intro h; obtain ⟨f, hf, hsurj, hY, hfib⟩ := exists_proj_ulift_omegaSeqSplitSpace
  exact OmegaSeqSplitSpace.not_firstCountableTopology (h hf hsurj hY hfib)

/-- Without regularity on the domain, closedness of sequentially compact subsets fails to be a
sequentially compact inverse fiber property. -/
theorem not_isSeqCompactInverseFiberProperty_isClosed_of_isSeqCompact :
    ¬ IsSeqCompactInverseFiberProperty.{1}
      (fun Z _ ↦ ∀ s : Set Z, IsSeqCompact s → IsClosed s) := by
  intro h; obtain ⟨f, hf, hsurj, hYfc, hfib⟩ := exists_proj_ulift_omegaSeqSplitSpace
  exact OmegaSeqSplitSpace.not_isClosed_range_inl (h hf hsurj (isClosed_seq_of_fc hYfc)
    (fun y ↦ isClosed_seq_of_fc (hfib y)) _ OmegaSeqSplitSpace.isSeqCompact_range_inl)

/-- Without regularity on the domain, closedness of countably compact subsets fails to be a
countably compact inverse fiber property. -/
theorem not_isCountablyCompactInverseFiberProperty_isClosed_of_isCountablyCompact :
    ¬ IsCountablyCompactInverseFiberProperty.{1}
      (fun Z _ ↦ ∀ s : Set Z, IsCountablyCompact s → IsClosed s) := by
  intro h; obtain ⟨f, hf, hsurj, hYfc, hfib⟩ := exists_proj_ulift_omegaSeqSplitSpace
  exact OmegaSeqSplitSpace.not_isClosed_range_inl (h hf hsurj (isClosed_cc_of_fc hYfc)
    (fun y ↦ isClosed_cc_of_fc (hfib y)) _
    OmegaSeqSplitSpace.isSeqCompact_range_inl.isCountablyCompact)

end OmegaSeqSplitSpace

end PaperLib.TopologicalSpace
