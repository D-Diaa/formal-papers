/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Irreducible

/-!
# Connectedness and Local Preirreducibility

This module proves that connectedness bridges local preirreducibility to global preirreducibility
and irreducibility. In an arbitrary topological space, a preconnected subset (or space) in which
every point has an open neighborhood whose intersection with the subset is preirreducible is itself
globally preirreducible; adding nonemptiness (i.e., connectedness) yields global irreducibility.
Open-cover formulations and whole-space corollaries are also provided, all proved under standard
Lean axioms.

## Main results

- `PaperLib.Topology.isPreirreducible_of_isPreconnected_of_locallyPreirreducible`:
  a preconnected, locally preirreducible subset is preirreducible.
- `PaperLib.Topology.isIrreducible_of_isConnected_of_locallyPreirreducible`:
  a connected, locally preirreducible subset is irreducible.
- `PaperLib.Topology.isPreirreducible_of_isPreconnected_of_isOpen_cover`:
  open-cover version for preconnected subsets.
- `PaperLib.Topology.isIrreducible_of_isConnected_of_isOpen_cover`:
  open-cover version for connected subsets.
- `PaperLib.Topology.preirreducibleSpace_of_preconnectedSpace_of_locallyPreirreducible`:
  a preconnected, locally preirreducible space is preirreducible.
- `PaperLib.Topology.irreducibleSpace_of_connectedSpace_of_locallyPreirreducible`:
  a connected, locally preirreducible space is irreducible.

## References

- Nicolas Bourbaki, *Elements of mathematics. General topology. Part 1*, Hermann /
  Addison-Wesley, 1966 (`MR0205210`).
- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  1977 (`DOI: 10.1007/978-1-4757-3849-0`, `MR463157`).

## Tags

irreducible, preirreducible, connected, preconnected, local irreducibility
-/

namespace PaperLib.Topology

open Set

variable {X : Type*} [TopologicalSpace X]

/-- A preconnected subset `R` of a topological space is preirreducible if every point of `R`
admits an open neighborhood `U` such that `R ∩ U` is preirreducible. -/
public theorem isPreirreducible_of_isPreconnected_of_locallyPreirreducible {R : Set X}
    (hR : IsPreconnected R)
    (hloc : ∀ x ∈ R, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible (R ∩ U)) :
    IsPreirreducible R := by
  intro V W hV hW hRV hRW
  let A : Set X := ⋃₀ {U : Set X | IsOpen U ∧ IsPreirreducible (R ∩ U) ∧ (R ∩ U ∩ V).Nonempty}
  let B : Set X := ⋃₀ {U : Set X | IsOpen U ∧ IsPreirreducible (R ∩ U) ∧ ¬ (R ∩ U ∩ V).Nonempty}
  have hA : IsOpen A := isOpen_sUnion fun _ hU ↦ hU.1
  have hB : IsOpen B := isOpen_sUnion fun _ hU ↦ hU.1
  have hsub : R ⊆ A ∪ B := by
    intro x hxR
    obtain ⟨U, hUo, hxU, hRU⟩ := hloc x hxR
    by_cases hne : (R ∩ U ∩ V).Nonempty
    · exact Or.inl ⟨U, ⟨hUo, hRU, hne⟩, hxU⟩
    · exact Or.inr ⟨U, ⟨hUo, hRU, hne⟩, hxU⟩
  have hRA : (R ∩ A).Nonempty := by
    obtain ⟨x, hxR, hxV⟩ := hRV
    obtain ⟨U, hUo, hxU, hRU⟩ := hloc x hxR
    exact ⟨x, hxR, U, ⟨hUo, hRU, ⟨x, ⟨hxR, hxU⟩, hxV⟩⟩, hxU⟩
  have hdisj : ¬ (R ∩ (A ∩ B)).Nonempty := by
    rintro ⟨y, hyR, ⟨U₁, ⟨_, hRU₁, hU₁V⟩, hyU₁⟩, ⟨U₂, ⟨hU₂o, _, hU₂V⟩, hyU₂⟩⟩
    obtain ⟨z, ⟨hzR, _⟩, hzV, hzU₂⟩ := hRU₁ V U₂ hV hU₂o hU₁V ⟨y, ⟨hyR, hyU₁⟩, hyU₂⟩
    exact hU₂V ⟨z, ⟨hzR, hzU₂⟩, hzV⟩
  have hRB_empty : ¬ (R ∩ B).Nonempty := fun hRB ↦ hdisj (hR A B hA hB hsub hRA hRB)
  have hRA_sub : R ⊆ A := by
    intro x hxR
    rcases hsub hxR with hxA | hxB
    · exact hxA
    · exact False.elim (hRB_empty ⟨x, hxR, hxB⟩)
  obtain ⟨x₁, hx₁R, hx₁W⟩ := hRW
  obtain ⟨U₁, ⟨_, hRU₁, hU₁V⟩, hx₁U₁⟩ := hRA_sub hx₁R
  obtain ⟨z, ⟨hzR, _⟩, hzV, hzW⟩ := hRU₁ V W hV hW hU₁V ⟨x₁, ⟨hx₁R, hx₁U₁⟩, hx₁W⟩
  exact ⟨z, hzR, hzV, hzW⟩

/-- A connected subset `R` of a topological space is irreducible if every point of `R` admits an
open neighborhood `U` such that `R ∩ U` is preirreducible. -/
public theorem isIrreducible_of_isConnected_of_locallyPreirreducible {R : Set X}
    (hR : IsConnected R)
    (hloc : ∀ x ∈ R, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible (R ∩ U)) :
    IsIrreducible R :=
  ⟨hR.1, isPreirreducible_of_isPreconnected_of_locallyPreirreducible hR.2 hloc⟩

/-- A preconnected subset `R` covered by open sets `U i` such that each `R ∩ U i` is
preirreducible is itself preirreducible. -/
public theorem isPreirreducible_of_isPreconnected_of_isOpen_cover {ι : Type*} {R : Set X}
    {U : ι → Set X} (hR : IsPreconnected R) (hU : ∀ i, IsOpen (U i))
    (hcov : R ⊆ ⋃ i, U i) (hirr : ∀ i, IsPreirreducible (R ∩ U i)) :
    IsPreirreducible R := by
  refine isPreirreducible_of_isPreconnected_of_locallyPreirreducible hR fun x hx ↦ ?_
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hx)
  exact ⟨U i, hU i, hxi, hirr i⟩

/-- A connected subset `R` covered by open sets `U i` such that each `R ∩ U i` is
preirreducible is itself irreducible. -/
public theorem isIrreducible_of_isConnected_of_isOpen_cover {ι : Type*} {R : Set X}
    {U : ι → Set X} (hR : IsConnected R) (hU : ∀ i, IsOpen (U i))
    (hcov : R ⊆ ⋃ i, U i) (hirr : ∀ i, IsPreirreducible (R ∩ U i)) :
    IsIrreducible R :=
  ⟨hR.1, isPreirreducible_of_isPreconnected_of_isOpen_cover hR.2 hU hcov hirr⟩

/-- A preconnected topological space in which every point admits a preirreducible open neighborhood
is a preirreducible space. -/
public theorem preirreducibleSpace_of_preconnectedSpace_of_locallyPreirreducible
    [PreconnectedSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U) :
    PreirreducibleSpace X := by
  refine ⟨isPreirreducible_of_isPreconnected_of_locallyPreirreducible isPreconnected_univ ?_⟩
  intro x _
  obtain ⟨U, hUo, hxU, hU⟩ := hloc x
  refine ⟨U, hUo, hxU, ?_⟩
  simpa only [univ_inter] using hU

/-- A connected topological space in which every point admits a preirreducible open neighborhood
is an irreducible space. -/
public theorem irreducibleSpace_of_connectedSpace_of_locallyPreirreducible
    [ConnectedSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U) :
    IrreducibleSpace X :=
  { toPreirreducibleSpace :=
      preirreducibleSpace_of_preconnectedSpace_of_locallyPreirreducible hloc
    toNonempty := inferInstance }

end PaperLib.Topology
