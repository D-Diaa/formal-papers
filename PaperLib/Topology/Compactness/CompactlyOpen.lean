/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactness.Compact

/-!
# Compactly Open Sets, Compactly Closed Sets, and Compact Interior

This module develops compactly open sets, compactly closed sets, and the compact interior operator
in arbitrary topological spaces. A subset $D$ of a topological space $X$ is compactly open
(respectively, compactly closed) if its trace $D \cap K$ is open (respectively, closed) in the
subspace topology of every compact subset $K \subseteq X$. The compact interior of $D$ is the
union of all compactly open subsets of $D$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `IsCompactlyOpen`: predicate that the preimage of $D$ in every compact subspace $K \subseteq X$
  is open in $K$.
- `IsCompactlyClosed`: predicate that the preimage of $D$ in every compact subspace $K \subseteq X$
  is closed in $K$.
- `compactInterior`: the union of all compactly open subsets of $D$.

## Main results

- `isCompactlyOpen_compl_iff`, `isCompactlyClosed_compl_iff`: complement duality between
  compactly open and compactly closed subsets.
- `IsOpen.isCompactlyOpen`, `IsClosed.isCompactlyClosed`, `IsCompactlyOpen.univ`,
  `IsCompactlyOpen.empty`, `IsCompactlyOpen.inter`, `IsCompactlyOpen.sUnion`,
  `IsCompactlyOpen.iUnion`, `IsCompactlyOpen.isOpen_of_compactSpace`: closure properties of
  compactly open sets and agreement with open sets in compact spaces.
- `mem_compactInterior_iff`, `compactInterior_subset`, `isCompactlyOpen_compactInterior`,
  `IsCompactlyOpen.compactInterior_eq`, `isCompactlyOpen_iff_compactInterior_eq`,
  `compactInterior_mono`, `interior_subset_compactInterior`,
  `preimage_compactInterior_subset_interior_preimage`,
  `compactInterior_eq_interior_of_compactSpace`: properties of the compact interior operator,
  monotonicity, containment of the topological interior, and coincidence with the topological
  interior on compact spaces.

## References

- R. F. Arens, *A Topology for Spaces of Transformations*, Ann. of Math. **47** (1946), no. 3,
  480–495, `doi:10.2307/1969087`.
- S. Warner, *The topology of compact convergence on continuous function spaces*, Duke Math. J.
  **25** (1958), no. 2, 265–282, `doi:10.1215/s0012-7094-58-02523-7`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  `ISBN 978-3-88538-006-1`.
- S. Willard, *General Topology*, Dover Publications, Mineola, NY, 2004,
  `ISBN 978-0-486-43479-7`.

## Tags

compactly open, compactly closed, compact interior, k-space, compactly generated
-/

public section

open Set TopologicalSpace

section CompactlyOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $D$ of a topological space $X$ is *compactly open* if for every compact subset
$K \subseteq X$, the preimage of $D$ in the subspace $K$ is open in $K$. -/
def IsCompactlyOpen (D : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → IsOpen (((↑) : K → X) ⁻¹' D)

/-- Definitional unfolding of `IsCompactlyOpen`. -/
lemma isCompactlyOpen_def (D : Set X) :
    IsCompactlyOpen D = ∀ K : Set X, IsCompact K → IsOpen (((↑) : K → X) ⁻¹' D) := by
  rfl

/-- Characterization of `IsCompactlyOpen` in terms of subspace openness on compact sets. -/
@[grind =]
lemma isCompactlyOpen_iff {D : Set X} :
    IsCompactlyOpen D ↔ ∀ K : Set X, IsCompact K → IsOpen (((↑) : K → X) ⁻¹' D) := by
  rfl

/-- A subset $D$ of a topological space $X$ is *compactly closed* if for every compact subset
$K \subseteq X$, the preimage of $D$ in the subspace $K$ is closed in $K$. -/
def IsCompactlyClosed (D : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → IsClosed (((↑) : K → X) ⁻¹' D)

/-- Definitional unfolding of `IsCompactlyClosed`. -/
lemma isCompactlyClosed_def (D : Set X) :
    IsCompactlyClosed D = ∀ K : Set X, IsCompact K → IsClosed (((↑) : K → X) ⁻¹' D) := by
  rfl

/-- Characterization of `IsCompactlyClosed` in terms of subspace closedness on compact sets. -/
@[grind =]
lemma isCompactlyClosed_iff {D : Set X} :
    IsCompactlyClosed D ↔ ∀ K : Set X, IsCompact K → IsClosed (((↑) : K → X) ⁻¹' D) := by
  rfl

/-- A subset is compactly open if and only if its complement is compactly closed. -/
lemma isCompactlyOpen_compl_iff {D : Set X} :
    IsCompactlyOpen Dᶜ ↔ IsCompactlyClosed D := by
  simp only [isCompactlyOpen_iff, isCompactlyClosed_iff, preimage_compl, isOpen_compl_iff]

/-- A subset is compactly closed if and only if its complement is compactly open. -/
lemma isCompactlyClosed_compl_iff {D : Set X} :
    IsCompactlyClosed Dᶜ ↔ IsCompactlyOpen D := by
  rw [← isCompactlyOpen_compl_iff, compl_compl]

/-- Every open subset of $X$ is compactly open. -/
lemma IsOpen.isCompactlyOpen {D : Set X} (hD : IsOpen D) : IsCompactlyOpen D :=
  fun _ _ ↦ hD.preimage continuous_subtype_val

/-- Every closed subset of $X$ is compactly closed. -/
lemma IsClosed.isCompactlyClosed {D : Set X} (hD : IsClosed D) : IsCompactlyClosed D :=
  fun _ _ ↦ hD.preimage continuous_subtype_val

/-- The whole space `Set.univ` is compactly open. -/
lemma IsCompactlyOpen.univ : IsCompactlyOpen (Set.univ : Set X) :=
  isOpen_univ.isCompactlyOpen

/-- The empty set is compactly open. -/
lemma IsCompactlyOpen.empty : IsCompactlyOpen (∅ : Set X) :=
  isOpen_empty.isCompactlyOpen

/-- The intersection of two compactly open sets is compactly open. -/
lemma IsCompactlyOpen.inter {D₁ D₂ : Set X} (h₁ : IsCompactlyOpen D₁) (h₂ : IsCompactlyOpen D₂) :
    IsCompactlyOpen (D₁ ∩ D₂) :=
  fun K hK ↦ (h₁ K hK).inter (h₂ K hK)

/-- An arbitrary union of compactly open sets is compactly open. -/
lemma IsCompactlyOpen.sUnion {𝒮 : Set (Set X)} (h𝒮 : ∀ G ∈ 𝒮, IsCompactlyOpen G) :
    IsCompactlyOpen (⋃₀ 𝒮) := by
  intro K hK
  rw [preimage_sUnion]
  exact isOpen_biUnion fun G hG ↦ h𝒮 G hG K hK

/-- An indexed union of compactly open sets is compactly open. -/
lemma IsCompactlyOpen.iUnion {ι : Type*} {G : ι → Set X} (hG : ∀ i, IsCompactlyOpen (G i)) :
    IsCompactlyOpen (⋃ i, G i) := by
  intro K hK
  rw [preimage_iUnion]
  exact isOpen_iUnion fun i ↦ hG i K hK

/-- In a compact space, every compactly open set is open. -/
lemma IsCompactlyOpen.isOpen_of_compactSpace [CompactSpace X] {D : Set X}
    (hD : IsCompactlyOpen D) : IsOpen D := by
  simpa using isOpen_univ.isOpenMap_subtype_val _ (hD Set.univ isCompact_univ)

/-- The *compact interior* $\mathrm{cint}(D)$ of a subset $D \subseteq X$ is the union of all
compactly open subsets of $D$. -/
def compactInterior (D : Set X) : Set X :=
  ⋃₀ {G : Set X | G ⊆ D ∧ IsCompactlyOpen G}

/-- Definitional unfolding of `compactInterior`. -/
lemma compactInterior_def (D : Set X) :
    compactInterior D = ⋃₀ {G : Set X | G ⊆ D ∧ IsCompactlyOpen G} := by
  rfl

/-- Membership characterization of `compactInterior`. -/
@[simp, grind =]
lemma mem_compactInterior_iff {D : Set X} {x : X} :
    x ∈ compactInterior D ↔ ∃ G : Set X, G ⊆ D ∧ IsCompactlyOpen G ∧ x ∈ G := by
  simp only [compactInterior, mem_sUnion, mem_ofPred_eq, and_assoc]

/-- The compact interior of $D$ is contained in $D$. -/
lemma compactInterior_subset (D : Set X) : compactInterior D ⊆ D := by
  rintro x hx
  obtain ⟨G, hGD, -, hxG⟩ := mem_compactInterior_iff.mp hx
  exact hGD hxG

/-- The compact interior of any subset $D \subseteq X$ is compactly open. -/
lemma isCompactlyOpen_compactInterior (D : Set X) : IsCompactlyOpen (compactInterior D) :=
  IsCompactlyOpen.sUnion fun _ hG ↦ hG.2

/-- If $D$ is compactly open, then `compactInterior D = D`. -/
lemma IsCompactlyOpen.compactInterior_eq {D : Set X} (hD : IsCompactlyOpen D) :
    compactInterior D = D :=
  Subset.antisymm (compactInterior_subset D) fun _ hx ↦
    mem_compactInterior_iff.mpr ⟨D, Subset.rfl, hD, hx⟩

/-- A subset $D \subseteq X$ is compactly open if and only if `compactInterior D = D`. -/
lemma isCompactlyOpen_iff_compactInterior_eq {D : Set X} :
    IsCompactlyOpen D ↔ compactInterior D = D :=
  ⟨IsCompactlyOpen.compactInterior_eq, fun h ↦ h ▸ isCompactlyOpen_compactInterior D⟩

/-- Monotonicity of `compactInterior`. -/
lemma compactInterior_mono {D₁ D₂ : Set X} (h : D₁ ⊆ D₂) :
    compactInterior D₁ ⊆ compactInterior D₂ := by
  intro x hx
  obtain ⟨G, hGD₁, hGopen, hxG⟩ := mem_compactInterior_iff.mp hx
  exact mem_compactInterior_iff.mpr ⟨G, hGD₁.trans h, hGopen, hxG⟩

/-- The topological interior of $D$ is contained in its compact interior. -/
lemma interior_subset_compactInterior (D : Set X) : interior D ⊆ compactInterior D :=
  fun _ hx ↦ mem_compactInterior_iff.mpr
    ⟨interior D, interior_subset, isOpen_interior.isCompactlyOpen, hx⟩

/-- For every compact subset $K \subseteq X$ and arbitrary subset $D \subseteq X$, the preimage of
`compactInterior D` in $K$ is contained in the interior in $K$ of the preimage of $D$. -/
theorem preimage_compactInterior_subset_interior_preimage {K D : Set X} (hK : IsCompact K) :
    ((↑) : K → X) ⁻¹' compactInterior D ⊆ interior (((↑) : K → X) ⁻¹' D) :=
  interior_maximal
    (preimage_mono (compactInterior_subset D))
    (isCompactlyOpen_compactInterior D K hK)

/-- In a compact topological space, the compact interior coincides with the topological
interior. -/
theorem compactInterior_eq_interior_of_compactSpace [CompactSpace X] (D : Set X) :
    compactInterior D = interior D :=
  Subset.antisymm
    (interior_maximal (compactInterior_subset D)
      (isCompactlyOpen_compactInterior D).isOpen_of_compactSpace)
    (interior_subset_compactInterior D)

end CompactlyOpen
