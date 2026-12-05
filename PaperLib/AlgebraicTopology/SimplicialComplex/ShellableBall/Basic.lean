/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarShelling
import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Combinatorial Björner--Danaraj--Klee Ball Theorem and Uniform Dichotomy

Augmented weak pseudomanifolds and augmented boundaries across all dimensions `d : ℕ` (including
`d = 0`), strong ridge-connectedness of shellable complexes, closed shelling prefixes, spanning
closure, and the combinatorial Björner--Danaraj--Klee ball theorem and uniform sphere--ball
dichotomy, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.PreAbstractSimplicialComplex.IsAugmentedWeakPseudomanifold`,
  `HasNonemptyAugmentedBoundary`, `IsAugmentedClosedWeakPseudomanifold` (and lifts in
  `PaperLib.AbstractSimplicialComplex`): augmented weak `d`-pseudomanifolds and augmented
  `d`-boundaries capturing the empty `(-1)`-face at `d = 0` while coinciding with the unaugmented
  notions for all `d ≥ 1`.
- `PaperLib.PreAbstractSimplicialComplex.ofFacetsPrefixLe`: the closed prefix precomplex
  `⟨F_0, ..., F_k⟩` of a facet family `F : Fin m → Finset ι`.

## Main results

- `PaperLib.PreAbstractSimplicialComplex.isAugmentedWeakPseudomanifold_iff_isWeakPseudomanifold`,
  `hasNonemptyAugmentedBoundary_iff_pseudomanifoldBoundary_ne_bot`,
  `isAugmentedClosedWeakPseudomanifold_iff_isClosedWeakPseudomanifold`,
  `isAugmentedWeakPseudomanifold_zero_iff`, `hasNonemptyAugmentedBoundary_zero_iff_exists_simplex`,
  `isAugmentedClosedWeakPseudomanifold_zero_iff_exists_simplexBoundary`: exact comparison for
  `d ≥ 1` and exact characterization at `d = 0`.
- `PaperLib.PreAbstractSimplicialComplex.IsShellable.ridgeAdjacent_reflTransGen`,
  `IsShellable.isWeakPseudomanifold_iff_isPseudomanifold`: strong ridge-connectedness of shellable
  complexes in every dimension `d : ℕ`.
- `IsShellingOrder.isCombinatorialBall_ofFacetsPrefixLe_or_closed`,
  `IsShellable.isCombinatorialBall_of_isWeakPseudomanifold`,
  `IsShellable.isCombinatorialSphere_pseudomanifoldBoundary_of_isWeakPseudomanifold`,
  `IsShellable.isCombinatorialBall_of_isAugmentedWeakPseudomanifold`,
  `IsShellable.isCombinatorialSphere_of_isAugmentedClosedWeakPseudomanifold`,
  `IsShellable.isCombinatorialBall_or_isCombinatorialSphere_of_isAugmentedWeakPseudomanifold`:
  Björner--Danaraj--Klee combinatorial ball theorem and uniform sphere--ball dichotomy.

## References

* A. Björner, *Topological methods*, in *Handbook of Combinatorics*, Vol. 2, Elsevier, Amsterdam
  (1995), pp. 1819--1872, Theorem 11.4, Zbl 0851.52016.
* G. Danaraj and V. Klee, *Shellings of spheres and polytopes*, Duke Mathematical Journal 41
  (1974), 443--451, `doi:10.1215/s0012-7094-74-04150-7`.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
  Springer-Verlag, Berlin (1972), `doi:10.1007/978-3-642-81735-9`.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics 21,
  Springer-Verlag, Berlin (2007), `doi:10.1007/978-3-540-71962-5`.

## Tags

simplicial complex, shellable, pseudomanifold, combinatorial ball, combinatorial sphere,
Björner's theorem, Danaraj--Klee theorem
-/

public section

open Finset

/-! ### 1. Augmented pseudomanifolds, boundaries, and strong ridge-connectedness -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section AugmentedPseudomanifold

variable {ι : Type*}

/-- A simplicial precomplex `K` on `ι` is an *augmented weak `d`-pseudomanifold* if `K` is pure of
dimension `d` and every `d`-element finite subset `ρ : Finset ι` (including `ρ = ∅` when `d = 0`)
lies in at most two `d`-simplices of `K`. -/
def IsAugmentedWeakPseudomanifold (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, ρ.card = d → (K.incidentFacets d ρ).encard ≤ 2

/-- Unfolding characterization of `IsAugmentedWeakPseudomanifold`. -/
theorem isAugmentedWeakPseudomanifold_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    IsAugmentedWeakPseudomanifold K d ↔
      K.IsPure d ∧ ∀ ⦃ρ : Finset ι⦄, ρ.card = d → (K.incidentFacets d ρ).encard ≤ 2 := Iff.rfl

/-- Every augmented weak `d`-pseudomanifold is pure of dimension `d`. -/
theorem IsAugmentedWeakPseudomanifold.isPure {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : IsAugmentedWeakPseudomanifold K d) : K.IsPure d := h.left

/-- In an augmented weak `d`-pseudomanifold, every `d`-element subset lies in at most two
`d`-simplices. -/
theorem IsAugmentedWeakPseudomanifold.encard_incidentFacets_le_two
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsAugmentedWeakPseudomanifold K d)
    {ρ : Finset ι} (hρ : ρ.card = d) : (K.incidentFacets d ρ).encard ≤ 2 := h.right hρ

/-- Every augmented weak `d`-pseudomanifold is a weak `d`-pseudomanifold (for all `d : ℕ`). -/
theorem IsAugmentedWeakPseudomanifold.isWeakPseudomanifold {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} (h : IsAugmentedWeakPseudomanifold K d) : K.IsWeakPseudomanifold d :=
  isWeakPseudomanifold_iff.mpr ⟨h.left, fun _ hρ ↦ h.right (isRidge_iff.mp hρ).right⟩

/-- A simplicial precomplex `K` on `ι` has *nonempty augmented `d`-boundary* if some `d`-element
finite subset `ρ : Finset ι` (including `ρ = ∅` when `d = 0`) belongs to a unique `d`-simplex of
`K`. -/
def HasNonemptyAugmentedBoundary (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ ρ : Finset ι, ρ.card = d ∧ (K.incidentFacets d ρ).encard = 1

/-- Unfolding characterization of `HasNonemptyAugmentedBoundary`. -/
theorem hasNonemptyAugmentedBoundary_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    HasNonemptyAugmentedBoundary K d ↔
      ∃ ρ : Finset ι, ρ.card = d ∧ (K.incidentFacets d ρ).encard = 1 := Iff.rfl

/-- A simplicial precomplex `K` on `ι` is an *augmented closed weak `d`-pseudomanifold* if it is an
augmented weak `d`-pseudomanifold with empty augmented `d`-boundary. -/
def IsAugmentedClosedWeakPseudomanifold (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  IsAugmentedWeakPseudomanifold K d ∧ ¬ HasNonemptyAugmentedBoundary K d

/-- Unfolding characterization of `IsAugmentedClosedWeakPseudomanifold`. -/
theorem isAugmentedClosedWeakPseudomanifold_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    IsAugmentedClosedWeakPseudomanifold K d ↔
      IsAugmentedWeakPseudomanifold K d ∧ ¬ HasNonemptyAugmentedBoundary K d := Iff.rfl

/-- Every augmented closed weak `d`-pseudomanifold is an augmented weak `d`-pseudomanifold. -/
theorem IsAugmentedClosedWeakPseudomanifold.isAugmentedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsAugmentedClosedWeakPseudomanifold K d) :
    IsAugmentedWeakPseudomanifold K d := h.left

/-- Every augmented closed weak `d`-pseudomanifold has empty augmented `d`-boundary. -/
theorem IsAugmentedClosedWeakPseudomanifold.not_hasNonemptyAugmentedBoundary
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsAugmentedClosedWeakPseudomanifold K d) :
    ¬ HasNonemptyAugmentedBoundary K d := h.right

/-- For `1 ≤ d`, `IsAugmentedWeakPseudomanifold K d` coincides with `K.IsWeakPseudomanifold d`. -/
theorem isAugmentedWeakPseudomanifold_iff_isWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) :
    IsAugmentedWeakPseudomanifold K d ↔ K.IsWeakPseudomanifold d := by
  refine ⟨IsAugmentedWeakPseudomanifold.isWeakPseudomanifold, fun hweak ↦ ?_⟩
  obtain ⟨hpure, hle⟩ := isWeakPseudomanifold_iff.mp hweak
  refine ⟨hpure, fun ρ hρc ↦ ?_⟩
  by_cases hemp : K.incidentFacets d ρ = ∅
  · rw [hemp, Set.encard_empty]; exact bot_le
  · obtain ⟨σ, hσ⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hσK, hρσ, -⟩ := mem_incidentFacets_iff.mp hσ
    exact hle (isRidge_iff.mpr
      ⟨(K.isRelLowerSet_faces hσK).right hρσ (Finset.card_pos.mp (by omega)), hρc⟩)

/-- For `1 ≤ d`, `HasNonemptyAugmentedBoundary K d` coincides with
`K.pseudomanifoldBoundary d ≠ ⊥`. -/
theorem hasNonemptyAugmentedBoundary_iff_pseudomanifoldBoundary_ne_bot
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) :
    HasNonemptyAugmentedBoundary K d ↔ K.pseudomanifoldBoundary d ≠ ⊥ := by
  rw [ne_eq, pseudomanifoldBoundary_eq_bot_iff]
  push Not
  constructor
  · rintro ⟨ρ, hρc, hcard⟩
    obtain ⟨σ, hσ⟩ := Set.encard_eq_one.mp hcard
    have hmem : σ ∈ K.incidentFacets d ρ := hσ ▸ Set.mem_singleton σ
    obtain ⟨hσK, hρσ, -⟩ := mem_incidentFacets_iff.mp hmem
    exact ⟨ρ, isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr
      ⟨(K.isRelLowerSet_faces hσK).right hρσ (Finset.card_pos.mp (by omega)), hρc⟩, hcard⟩⟩
  · rintro ⟨ρ, hbdry⟩
    obtain ⟨hρ, hcard⟩ := isBoundaryRidge_iff.mp hbdry
    exact ⟨ρ, (isRidge_iff.mp hρ).right, hcard⟩

/-- For `1 ≤ d`, `IsAugmentedClosedWeakPseudomanifold K d` coincides with
`K.IsClosedWeakPseudomanifold d`. -/
theorem isAugmentedClosedWeakPseudomanifold_iff_isClosedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) :
    IsAugmentedClosedWeakPseudomanifold K d ↔ K.IsClosedWeakPseudomanifold d := by
  rw [isAugmentedClosedWeakPseudomanifold_iff, isClosedWeakPseudomanifold_iff,
    isAugmentedWeakPseudomanifold_iff_isWeakPseudomanifold hd,
    hasNonemptyAugmentedBoundary_iff_pseudomanifoldBoundary_ne_bot hd, not_not]

private lemma incidentFacets_zero_empty (K : PreAbstractSimplicialComplex ι) :
    K.incidentFacets 0 ∅ = {σ : Finset ι | σ ∈ K ∧ σ.card = 1} := by
  ext σ
  simp only [mem_incidentFacets_iff, Finset.empty_subset, true_and, Set.mem_ofPred_eq]

private lemma encard_singletons_eq_encard_activeVertices (K : PreAbstractSimplicialComplex ι) :
    {σ : Finset ι | σ ∈ K ∧ σ.card = 1}.encard = {v : ι | ({v} : Finset ι) ∈ K}.encard := by
  have himg : (fun v : ι ↦ ({v} : Finset ι)) '' {v : ι | ({v} : Finset ι) ∈ K} =
      {σ : Finset ι | σ ∈ K ∧ σ.card = 1} := by
    ext σ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩,
      fun ⟨hσK, hc⟩ ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp hc; ⟨v, hv ▸ hσK, hv.symm⟩⟩
  rw [← himg, Set.InjOn.encard_image fun _ _ _ _ h ↦ Finset.singleton_injective h]

/-- At `d = 0`, `IsAugmentedWeakPseudomanifold K 0` is equivalent to `K.IsPure 0` together with
`{σ | σ ∈ K ∧ σ.card = 1}.encard ≤ 2`. -/
theorem isAugmentedWeakPseudomanifold_zero_iff {K : PreAbstractSimplicialComplex ι} :
    IsAugmentedWeakPseudomanifold K 0 ↔
      K.IsPure 0 ∧ {σ : Finset ι | σ ∈ K ∧ σ.card = 1}.encard ≤ 2 := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ρ hρ ↦ ?_⟩
  · simpa only [incidentFacets_zero_empty] using h Finset.card_empty
  · rwa [Finset.card_eq_zero.mp hρ, incidentFacets_zero_empty]

/-- At `d = 0`, `IsAugmentedWeakPseudomanifold K 0` is equivalent to `K.IsPure 0` together with
having at most two active vertices. -/
theorem isAugmentedWeakPseudomanifold_zero_iff_activeVertices
    {K : PreAbstractSimplicialComplex ι} :
    IsAugmentedWeakPseudomanifold K 0 ↔
      K.IsPure 0 ∧ {v : ι | ({v} : Finset ι) ∈ K}.encard ≤ 2 := by
  rw [isAugmentedWeakPseudomanifold_zero_iff, encard_singletons_eq_encard_activeVertices]

/-- For a pure `0`-dimensional precomplex `K`, `HasNonemptyAugmentedBoundary K 0` holds if and only
if `K = simplex {v}` for some `v : ι`. -/
theorem hasNonemptyAugmentedBoundary_zero_iff_exists_simplex
    {K : PreAbstractSimplicialComplex ι} (hpure : K.IsPure 0) :
    HasNonemptyAugmentedBoundary K 0 ↔ ∃ v : ι, K = simplex {v} := by
  have hp := isPure_iff.mp hpure
  constructor
  · rintro ⟨ρ, hρ, hcard⟩
    rw [Finset.card_eq_zero.mp hρ, incidentFacets_zero_empty, Set.encard_eq_one] at hcard
    obtain ⟨σ₀, hσ₀⟩ := hcard
    have hσ₀_mem : σ₀ ∈ ({σ : Finset ι | σ ∈ K ∧ σ.card = 1} : Set (Finset ι)) :=
      hσ₀ ▸ Set.mem_singleton σ₀
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hσ₀_mem.right
    refine ⟨v, le_antisymm (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)⟩
    · obtain ⟨σ, hσK, hτσ, hσc⟩ := hp _ hτ
      have hσ_eq : σ = {v} := Set.mem_singleton_iff.mp (hσ₀ ▸ (⟨hσK, hσc⟩ : _))
      exact mem_simplex.mpr ⟨(K.isRelLowerSet_faces hτ).left, hσ_eq ▸ hτσ⟩
    · obtain ⟨hτne, hτsub⟩ := mem_simplex.mp hτ
      rw [Finset.eq_of_subset_of_card_le hτsub (Nat.succ_le_of_lt (Finset.card_pos.mpr hτne))]
      exact hσ₀_mem.left
  · rintro ⟨v, rfl⟩
    refine ⟨∅, Finset.card_empty, ?_⟩
    rw [incidentFacets_zero_empty]
    have hset : {σ : Finset ι | σ ∈ simplex ({v} : Finset ι) ∧ σ.card = 1} = {{v}} := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_simplex, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨_, hs⟩, hc⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_singleton, hc])
      · subst h
        exact ⟨⟨Finset.singleton_nonempty v, Finset.Subset.rfl⟩, Finset.card_singleton v⟩
    rw [hset, Set.encard_singleton]

private lemma singleton_mem_simplexBoundary_pair {u v w : ι} [DecidableEq ι] (huv : u ≠ v)
    (hw : w ∈ ({u, v} : Finset ι)) : ({w} : Finset ι) ∈ simplexBoundary {u, v} := by
  refine mem_simplexBoundary.mpr ⟨Finset.singleton_nonempty w, Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.singleton_subset_iff.mpr hw, fun h ↦ ?_⟩⟩
  have hc := congrArg Finset.card h
  rw [Finset.card_singleton, Finset.card_pair huv] at hc
  omega

/-- For a nonvoid pure `0`-dimensional precomplex `K`, `IsAugmentedClosedWeakPseudomanifold K 0`
holds if and only if `K = simplexBoundary V` for some `2`-element finset `V : Finset ι`. -/
theorem isAugmentedClosedWeakPseudomanifold_zero_iff_exists_simplexBoundary_card_two
    {K : PreAbstractSimplicialComplex ι} (hKne : K ≠ ⊥) (hpure : K.IsPure 0) :
    IsAugmentedClosedWeakPseudomanifold K 0 ↔
      ∃ V : Finset ι, V.card = 2 ∧ K = simplexBoundary V := by
  classical
  have hp := isPure_iff.mp hpure
  constructor
  · rintro ⟨hweak, hnobdry⟩
    have hle : (K.incidentFacets 0 ∅).encard ≤ 2 := hweak.encard_incidentFacets_le_two rfl
    have hne1 : (K.incidentFacets 0 ∅).encard ≠ 1 := fun h1 ↦ hnobdry ⟨∅, rfl, h1⟩
    have hne0 : (K.incidentFacets 0 ∅).encard ≠ 0 := by
      intro h0
      rw [Set.encard_eq_zero, incidentFacets_zero_empty] at h0
      apply hKne
      refine SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, False.elim⟩
      obtain ⟨σ, hσK, -, hσc⟩ := hp _ hτ
      have hmem : σ ∈ ({σ : Finset ι | σ ∈ K ∧ σ.card = 1} : Set (Finset ι)) := ⟨hσK, hσc⟩
      rw [h0] at hmem; exact hmem.elim
    have heq2 : (K.incidentFacets 0 ∅).encard = 2 := by
      have hlt : (K.incidentFacets 0 ∅).encard < ⊤ :=
        lt_of_le_of_lt hle (WithTop.coe_lt_top (2 : ℕ))
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      rw [← hn] at hle hne1 hne0 ⊢
      have hnle : n ≤ 2 := by exact_mod_cast hle
      have hn1 : n ≠ 1 := fun h ↦ hne1 (by exact_mod_cast h)
      have hn0 : n ≠ 0 := fun h ↦ hne0 (by exact_mod_cast h)
      exact_mod_cast (by omega : n = 2)
    rw [incidentFacets_zero_empty, Set.encard_eq_two] at heq2
    obtain ⟨σ₁, σ₂, hσne, hset⟩ := heq2
    have h1 : σ₁ ∈ ({σ : Finset ι | σ ∈ K ∧ σ.card = 1} : Set (Finset ι)) :=
      hset ▸ Set.mem_insert σ₁ {σ₂}
    have h2 : σ₂ ∈ ({σ : Finset ι | σ ∈ K ∧ σ.card = 1} : Set (Finset ι)) :=
      hset ▸ Set.mem_insert_of_mem σ₁ (Set.mem_singleton σ₂)
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1.right
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h2.right
    have huv : u ≠ v := fun h ↦ hσne (congrArg _ h)
    refine ⟨{u, v}, Finset.card_pair huv, le_antisymm (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)⟩
    · obtain ⟨σ, hσK, hτσ, hσc⟩ := hp _ hτ
      have hσmem : σ ∈ ({σ : Finset ι | σ ∈ K ∧ σ.card = 1} : Set (Finset ι)) := ⟨hσK, hσc⟩
      rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hσmem
      have hτne := (K.isRelLowerSet_faces hτ).left
      rcases hσmem with rfl | rfl
      · rw [Finset.eq_of_subset_of_card_le hτσ (Nat.succ_le_of_lt (Finset.card_pos.mpr hτne))]
        exact singleton_mem_simplexBoundary_pair huv (mem_insert_self u {v})
      · rw [Finset.eq_of_subset_of_card_le hτσ (Nat.succ_le_of_lt (Finset.card_pos.mpr hτne))]
        exact singleton_mem_simplexBoundary_pair huv (mem_insert_of_mem (mem_singleton_self v))
    · obtain ⟨hτne, hτssub⟩ := mem_simplexBoundary.mp hτ
      have hlt : τ.card < 2 := Finset.card_pair huv ▸ Finset.card_lt_card hτssub
      have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
      rcases mem_insert.mp (hτssub.subset (mem_singleton_self w)) with rfl | hw
      · exact h1.left
      · exact mem_singleton.mp hw ▸ h2.left
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hV
    have hset : (simplexBoundary ({u, v} : Finset ι)).incidentFacets 0 ∅ = {{u}, {v}} := by
      ext σ
      rw [incidentFacets_zero_empty, Set.mem_ofPred_eq, mem_simplexBoundary,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨_, hssub⟩, hc⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
        rcases mem_insert.mp (hssub.subset (mem_singleton_self w)) with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (congrArg _ (mem_singleton.mp hw))
      · rcases h with rfl | rfl
        · exact ⟨mem_simplexBoundary.mp
            (singleton_mem_simplexBoundary_pair huv (mem_insert_self u {v})), card_singleton u⟩
        · exact ⟨mem_simplexBoundary.mp
            (singleton_mem_simplexBoundary_pair huv (mem_insert_of_mem (mem_singleton_self v))),
            card_singleton v⟩
    have hpairne : ({u} : Finset ι) ≠ {v} := fun h ↦ huv (Finset.singleton_injective h)
    refine ⟨⟨hpure, fun ρ hρ ↦ ?_⟩, fun ⟨ρ, hρ, hcard⟩ ↦ ?_⟩
    · rw [Finset.card_eq_zero.mp hρ, hset, Set.encard_pair hpairne]
    · rw [Finset.card_eq_zero.mp hρ, hset, Set.encard_pair hpairne] at hcard
      exact absurd hcard (by decide)

/-- Under `[DecidableEq ι]`, a nonvoid pure `0`-dimensional precomplex `K` is an augmented closed
weak `0`-pseudomanifold if and only if `K = simplexBoundary {u, v}` for distinct `u ≠ v`. -/
theorem isAugmentedClosedWeakPseudomanifold_zero_iff_exists_simplexBoundary [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hKne : K ≠ ⊥) (hpure : K.IsPure 0) :
    IsAugmentedClosedWeakPseudomanifold K 0 ↔
      ∃ u v : ι, u ≠ v ∧ K = simplexBoundary {u, v} := by
  rw [isAugmentedClosedWeakPseudomanifold_zero_iff_exists_simplexBoundary_card_two hKne hpure]
  exact ⟨fun ⟨V, hV, hK⟩ ↦ let ⟨u, v, huv, h⟩ := Finset.card_eq_two.mp hV; ⟨u, v, huv, h ▸ hK⟩,
    fun ⟨u, v, huv, hK⟩ ↦ ⟨{u, v}, Finset.card_pair huv, hK⟩⟩

/-- Nonempty augmented `d`-boundary implies the existence of at least one `d`-simplex in `K`. -/
theorem HasNonemptyAugmentedBoundary.exists_simplex {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : HasNonemptyAugmentedBoundary K d) : ∃ σ ∈ K, σ.card = d + 1 := by
  obtain ⟨ρ, -, hcard⟩ := h
  obtain ⟨σ, hσ⟩ := Set.encard_eq_one.mp hcard
  have hmem : σ ∈ K.incidentFacets d ρ := hσ ▸ Set.mem_singleton σ
  obtain ⟨hσK, -, hσc⟩ := mem_incidentFacets_iff.mp hmem
  exact ⟨σ, hσK, hσc⟩

/-- Nonempty augmented `d`-boundary implies `K ≠ ⊥`. -/
theorem HasNonemptyAugmentedBoundary.ne_bot {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : HasNonemptyAugmentedBoundary K d) : K ≠ ⊥ := by
  obtain ⟨σ, hσ, -⟩ := h.exists_simplex
  intro hbot; rw [hbot] at hσ; exact hσ.elim

/-- Nonempty augmented `d`-boundary implies the ambient vertex type `ι` is nonempty. -/
theorem HasNonemptyAugmentedBoundary.nonempty_vertex {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : HasNonemptyAugmentedBoundary K d) : Nonempty ι := by
  obtain ⟨σ, -, hσc⟩ := h.exists_simplex
  obtain ⟨v, -⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
  exact ⟨v⟩

end AugmentedPseudomanifold

section StrongRidgeConnectedness

variable {ι : Type*}

private lemma exists_facet_eq_of_mem_ofFacets {d m : ℕ} {F : Fin m → Finset ι}
    (hcard : ∀ j : Fin m, (F j).card = d + 1) {σ : Finset ι}
    (hσ : σ ∈ ofFacets F) (hσc : σ.card = d + 1) : ∃ j : Fin m, σ = F j := by
  obtain ⟨-, j, hsub⟩ := mem_ofFacets_iff.mp hσ
  exact ⟨j, Finset.eq_of_subset_of_card_le hsub (by rw [hcard j, hσc])⟩

/-- **Strong ridge-connectedness of shellable complexes**: in any `d`-shellable simplicial
precomplex `K` (`d : ℕ`, including `d = 0`), any two `d`-simplices of `K` are joined by a finite
gallery of `d`-ridge-adjacent `d`-simplices in `K`. -/
theorem IsShellable.ridgeAdjacent_reflTransGen {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hshell : K.IsShellable d)
    (σ₁ σ₂ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1}) :
    Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent d τ₁.val τ₂.val) σ₁ σ₂ := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
  obtain ⟨hcard, hstep_cond⟩ := isShellingOrder_iff.mp hF
  let mkFacet (j : Fin m) : {σ : Finset ι // σ ∈ ofFacets F ∧ σ.card = d + 1} :=
    ⟨F j, mem_ofFacets_iff.mpr ⟨Finset.card_pos.mp (by rw [hcard j]; omega), j,
      Finset.Subset.rfl⟩, hcard j⟩
  obtain ⟨a, ha⟩ := exists_facet_eq_of_mem_ofFacets hcard σ₁.property.left σ₁.property.right
  obtain ⟨b, hb⟩ := exists_facet_eq_of_mem_ofFacets hcard σ₂.property.left σ₂.property.right
  have hm : 0 < m := Fin.pos a
  let f0 := mkFacet ⟨0, hm⟩
  have hreach : ∀ n : ℕ, (hn : n < m) →
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent d τ₁.val τ₂.val) f0 (mkFacet ⟨n, hn⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Relation.ReflTransGen.refl
      · obtain ⟨k, x, hklt, hxFj, -, hkj⟩ :=
          hstep_cond ⟨0, hm⟩ ⟨n, hn⟩ (show (⟨0, hm⟩ : Fin m) < ⟨n, hn⟩ from hpos)
        have hstep : RidgeAdjacent d (mkFacet k).val (mkFacet ⟨n, hn⟩).val := by
          rw [ridgeAdjacent_iff]
          refine ⟨fun heq ↦ ?_, ?_⟩
          · change F k = F ⟨n, hn⟩ at heq
            have hxFk : x ∈ (F k : Set ι) := by change x ∈ F k; rw [heq]; exact hxFj
            have hmem : x ∈ (F k : Set ι) ∩ (F ⟨n, hn⟩ : Set ι) := ⟨hxFk, hxFj⟩
            rw [hkj] at hmem; exact hmem.right rfl
          · rw [hkj]
            have hxS : x ∈ (F ⟨n, hn⟩ : Set ι) := hxFj
            have hdiff : ((F ⟨n, hn⟩ : Set ι) \ {x}).ncard + 1 = (F ⟨n, hn⟩ : Set ι).ncard := by
              rw [← Set.ncard_insert_of_notMem (Set.notMem_sdiff_of_mem (Set.mem_singleton x))
                (F ⟨n, hn⟩).finite_toSet.sdiff, Set.insert_sdiff_singleton,
                Set.insert_eq_of_mem hxS]
            rw [Set.ncard_coe_finset, hcard ⟨n, hn⟩] at hdiff; omega
        exact (ih k.val hklt k.isLt).tail hstep
  have hsymm : ∀ {τ₁ τ₂ : {σ : Finset ι // σ ∈ ofFacets F ∧ σ.card = d + 1}},
      Relation.ReflTransGen (fun x y ↦ RidgeAdjacent d x.val y.val) τ₁ τ₂ →
      Relation.ReflTransGen (fun x y ↦ RidgeAdjacent d x.val y.val) τ₂ τ₁ := by
    intro τ₁ τ₂ h
    induction h with
    | refl => exact .refl
    | @tail b c _ hs ih =>
      exact (Relation.ReflTransGen.single
        (r := fun x y : {σ : Finset ι // σ ∈ ofFacets F ∧ σ.card = d + 1} ↦
          RidgeAdjacent d x.val y.val) (a := c) (b := b) hs.symm).trans ih
  rw [show σ₁ = mkFacet a from Subtype.ext ha, show σ₂ = mkFacet b from Subtype.ext hb]
  exact (hsymm (hreach a.val a.isLt)).trans (hreach b.val b.isLt)

/-- For any `d`-shellable simplicial precomplex `K` (`d : ℕ`, including `d = 0`), `K` is a weak
`d`-pseudomanifold if and only if `K` is a strong `d`-pseudomanifold. -/
theorem IsShellable.isWeakPseudomanifold_iff_isPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d) :
    K.IsWeakPseudomanifold d ↔ K.IsPseudomanifold d :=
  ⟨fun hweak ↦ isPseudomanifold_iff.mpr ⟨hweak, IsShellable.ridgeAdjacent_reflTransGen hshell⟩,
    IsPseudomanifold.isWeakPseudomanifold⟩

/-- Every shellable augmented weak `d`-pseudomanifold is a strong `d`-pseudomanifold (for all
`d : ℕ`, including `d = 0`). -/
theorem IsShellable.isPseudomanifold_of_isAugmentedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hshell : K.IsShellable d) (hweak : IsAugmentedWeakPseudomanifold K d) :
    K.IsPseudomanifold d :=
  (IsShellable.isWeakPseudomanifold_iff_isPseudomanifold hshell).mp hweak.isWeakPseudomanifold

end StrongRidgeConnectedness

/-! ### 2. Closed prefix precomplexes, spanning closure, and the combinatorial ball theorem -/

section CombinatorialBallTheorem

variable {ι : Type*}

/-- The closed prefix precomplex `K_{≤ k} = ⟨F_0, ..., F_k⟩` generated by the facets `F i` with
`i.val ≤ k`. -/
def ofFacetsPrefixLe {m : ℕ} (F : Fin m → Finset ι) (k : ℕ) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ ∃ i : Fin m, i.val ≤ k ∧ σ ⊆ F i}
  isRelLowerSet_faces := fun _ ⟨hσ, i, hi, hσi⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, i, hi, hτσ.trans hσi⟩⟩

/-- Membership characterization for `ofFacetsPrefixLe F k`. -/
theorem mem_ofFacetsPrefixLe_iff {m : ℕ} {F : Fin m → Finset ι} {k : ℕ} {σ : Finset ι} :
    σ ∈ ofFacetsPrefixLe F k ↔ σ.Nonempty ∧ ∃ i : Fin m, i.val ≤ k ∧ σ ⊆ F i := Iff.rfl

/-- An empty facet family has void closed prefixes. -/
@[simp]
theorem ofFacetsPrefixLe_fin_zero (F : Fin 0 → Finset ι) (k : ℕ) :
    ofFacetsPrefixLe F k = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacetsPrefixLe_iff]
  exact ⟨fun ⟨_, i, _⟩ ↦ Fin.elim0 i, False.elim⟩

/-- Every closed prefix `ofFacetsPrefixLe F k` is a subcomplex of `ofFacets F`. -/
theorem ofFacetsPrefixLe_le_ofFacets {m : ℕ} (F : Fin m → Finset ι) (k : ℕ) :
    ofFacetsPrefixLe F k ≤ ofFacets F := by
  intro σ hσ
  obtain ⟨hne, i, -, hsub⟩ := mem_ofFacetsPrefixLe_iff.mp hσ
  exact mem_ofFacets_iff.mpr ⟨hne, i, hsub⟩

/-- For `0 < m`, the initial closed prefix `ofFacetsPrefixLe F 0` equals `simplex (F ⟨0, hm⟩)`. -/
theorem ofFacetsPrefixLe_zero {m : ℕ} (F : Fin m → Finset ι) (hm : 0 < m) :
    ofFacetsPrefixLe F 0 = simplex (F ⟨0, hm⟩) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacetsPrefixLe_iff, mem_simplex]
  refine and_congr_right fun _ ↦ ⟨fun ⟨i, hi, hsub⟩ ↦ ?_, fun hsub ↦ ⟨⟨0, hm⟩, le_rfl, hsub⟩⟩
  rwa [← show i = ⟨0, hm⟩ from Fin.ext (Nat.eq_zero_of_le_zero hi)]

/-- When `m ≤ k + 1`, the closed prefix `ofFacetsPrefixLe F k` coincides with `ofFacets F`. -/
theorem ofFacetsPrefixLe_eq_ofFacets {m : ℕ} (F : Fin m → Finset ι) {k : ℕ} (hk : m ≤ k + 1) :
    ofFacetsPrefixLe F k = ofFacets F := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacetsPrefixLe_iff, mem_ofFacets_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, _, hs⟩ ↦ ⟨i, hs⟩, fun ⟨i, hs⟩ ↦ ⟨i, by omega, hs⟩⟩

/-- For `k + 1 < m`, the closed prefix `ofFacetsPrefixLe F k` coincides with the strict prefix
`ofFacetsPrefix F ⟨k + 1, hk1⟩`. -/
theorem ofFacetsPrefixLe_eq_ofFacetsPrefix {m : ℕ} (F : Fin m → Finset ι) {k : ℕ}
    (hk1 : k + 1 < m) : ofFacetsPrefixLe F k = ofFacetsPrefix F ⟨k + 1, hk1⟩ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacetsPrefixLe_iff, mem_ofFacetsPrefix_iff]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦
    and_congr_left fun _ ↦ Nat.le_iff_lt_add_one

/-- **Prefix attachment (1a)**: for `k + 1 < m`, `K_{≤ k + 1} = K_{≤ k} ⊔ Δ(F_{k + 1})`. -/
theorem ofFacetsPrefixLe_succ_eq_sup {m : ℕ} (F : Fin m → Finset ι) {k : ℕ} (hk1 : k + 1 < m) :
    ofFacetsPrefixLe F (k + 1) = ofFacetsPrefixLe F k ⊔ simplex (F ⟨k + 1, hk1⟩) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacetsPrefixLe_iff, PreAbstractSimplicialComplex.mem_sup, mem_ofFacetsPrefixLe_iff,
    mem_simplex]
  refine ⟨fun ⟨hne, i, hi, hs⟩ ↦ ?_, ?_⟩
  · rcases lt_or_eq_of_le hi with hlt | heq
    · exact Or.inl ⟨hne, i, Nat.le_of_lt_succ hlt, hs⟩
    · exact Or.inr ⟨hne, (Fin.ext heq : i = ⟨k + 1, hk1⟩) ▸ hs⟩
  · rintro (⟨hne, i, hi, hs⟩ | ⟨hne, hs⟩)
    · exact ⟨hne, i, Nat.le_succ_of_le hi, hs⟩
    · exact ⟨hne, ⟨k + 1, hk1⟩, le_rfl, hs⟩

/-- **Prefix attachment (1b)**: in a shelling order `F`, the new facet `F_{k + 1}` does not lie in
the closed prefix `K_{≤ k}`. -/
theorem IsShellingOrder.notMem_ofFacetsPrefixLe {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {k : ℕ} (hk1 : k + 1 < m) :
    F ⟨k + 1, hk1⟩ ∉ ofFacetsPrefixLe F k := by
  rintro ⟨-, i, hi, hsub⟩
  have hcard := (isShellingOrder_iff.mp hF).left
  have heq : F ⟨k + 1, hk1⟩ = F i :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard i, hcard ⟨k + 1, hk1⟩])
  have : k + 1 = i.val := congrArg Fin.val (hF.injective heq)
  omega

/-- **Prefix attachment (2a)**: for `k + 1 < m` in a `d`-shelling order, the restriction set
`restrictionSet F ⟨k + 1, hk1⟩` satisfies `1 ≤ |R| ≤ d + 1`. -/
theorem IsShellingOrder.restrictionSet_card_bounds {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {k : ℕ} (hk1 : k + 1 < m) :
    1 ≤ (restrictionSet F ⟨k + 1, hk1⟩).card ∧ (restrictionSet F ⟨k + 1, hk1⟩).card ≤ d + 1 :=
  ⟨Finset.card_pos.mpr (hF.restrictionSet_nonempty (Nat.succ_pos k)),
    (Finset.card_le_card (restrictionSet_subset F ⟨k + 1, hk1⟩)).trans
      ((isShellingOrder_iff.mp hF).left ⟨k + 1, hk1⟩).le⟩

private lemma mem_iSup_precomplex {α : Sort*} (P : α → PreAbstractSimplicialComplex ι)
    {σ : Finset ι} : σ ∈ ⨆ i, P i ↔ ∃ i, σ ∈ P i := by
  change σ ∈ ⋃ K ∈ Set.range P, K.faces ↔ ∃ i, σ ∈ P i
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨P i, ⟨i, rfl⟩, hi⟩⟩

private lemma mem_biSup_precomplex {α : Type*} (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ ⨆ x ∈ S, P x ↔ ∃ x ∈ S, σ ∈ P x := by
  simp only [mem_iSup_precomplex, exists_prop]

/-- **Prefix attachment (2b)**: in a shelling order `F`, the attachment intersection
`K_{≤ k} ⊓ Δ(W)` equals `⨆ x ∈ R, Δ(W \ {x})` where `W = F_{k + 1}` and
`R = restrictionSet F ⟨k + 1, hk1⟩`. -/
theorem IsShellingOrder.ofFacetsPrefixLe_inf_simplex_eq_biSup [DecidableEq ι] {d m : ℕ}
    {F : Fin m → Finset ι} (hF : IsShellingOrder d F) {k : ℕ} (hk1 : k + 1 < m) :
    ofFacetsPrefixLe F k ⊓ simplex (F ⟨k + 1, hk1⟩) =
      ⨆ x ∈ restrictionSet F ⟨k + 1, hk1⟩, simplex ((F ⟨k + 1, hk1⟩).erase x) := by
  let j1 : Fin m := ⟨k + 1, hk1⟩
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_inf, mem_ofFacetsPrefixLe_iff, mem_simplex,
    mem_biSup_precomplex]
  constructor
  · rintro ⟨⟨hne, i, hi, hσi⟩, ⟨-, hσW⟩⟩
    obtain ⟨r, x, hrj, hxW, hsub, hrW⟩ :=
      (isShellingOrder_iff_finset.mp hF).right i j1 (Nat.lt_succ_of_le hi)
    refine ⟨x, mem_restrictionSet_iff_erase_subset.mpr
      ⟨hxW, r, hrj, hrW ▸ Finset.inter_subset_left⟩, mem_simplex.mpr ⟨hne, ?_⟩⟩
    rw [← hrW]; exact (Finset.subset_inter hσi hσW).trans hsub
  · rintro ⟨x, hxR, hσx⟩
    obtain ⟨hne, hσe⟩ := mem_simplex.mp hσx
    obtain ⟨-, i, hij, hie⟩ := mem_restrictionSet_iff_erase_subset.mp hxR
    exact ⟨⟨hne, i, Nat.le_of_lt_succ hij, hσe.trans hie⟩,
      ⟨hne, hσe.trans (Finset.erase_subset x (F j1))⟩⟩

private lemma not_three_incidentFacets_of_weak {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hweak : K.IsWeakPseudomanifold d) {ρ σ₁ σ₂ σ₃ : Finset ι} (hρ : K.IsRidge d ρ)
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃)
    (h1 : σ₁ ∈ K.incidentFacets d ρ) (h2 : σ₂ ∈ K.incidentFacets d ρ)
    (h3 : σ₃ ∈ K.incidentFacets d ρ) : False := by
  have hsub : ({σ₁, σ₂, σ₃} : Set (Finset ι)) ⊆ K.incidentFacets d ρ := by
    rintro η (rfl | rfl | rfl) <;> assumption
  have hc3 : ({σ₁, σ₂, σ₃} : Set (Finset ι)).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_pair h23]
    · rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨h12, h13⟩
  have hle := (isWeakPseudomanifold_iff.mp hweak).right hρ
  exact absurd (hc3 ▸ (Set.encard_le_encard hsub).trans hle) (by decide)

/-- **Prefix attachment (3a)**: in a shelling order `F` whose generated complex `ofFacets F` is a
weak `d`-pseudomanifold (`1 ≤ d`), every facet `W \ {x}` (`x ∈ R`) is a boundary `d`-ridge of
`K_{≤ k}`. -/
theorem IsShellingOrder.isBoundaryRidge_erase_of_mem_restrictionSet [DecidableEq ι] {d m : ℕ}
    {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk1 : k + 1 < m)
    {x : ι} (hx : x ∈ restrictionSet F ⟨k + 1, hk1⟩) :
    (ofFacetsPrefixLe F k).IsBoundaryRidge d ((F ⟨k + 1, hk1⟩).erase x) := by
  let j1 : Fin m := ⟨k + 1, hk1⟩
  let ρ := (F j1).erase x
  have hcard := (isShellingOrder_iff.mp hF).left
  obtain ⟨hxW, i0, hi0j, hρi0⟩ := mem_restrictionSet_iff_erase_subset.mp hx
  have hρc : ρ.card = d := by rw [Finset.card_erase_of_mem hxW, hcard j1]; omega
  have hρ_pre : ρ ∈ ofFacetsPrefixLe F k :=
    mem_ofFacetsPrefixLe_iff.mpr ⟨Finset.card_pos.mp (by omega), i0, Nat.le_of_lt_succ hi0j, hρi0⟩
  have hinc_eq : (ofFacetsPrefixLe F k).incidentFacets d ρ = {F i0} := by
    ext τ; rw [mem_incidentFacets_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hτpre, hρτ, hτc⟩ ↦ ?_, fun h ↦ h ▸ ⟨mem_ofFacetsPrefixLe_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hcard i0]; omega), i0, Nat.le_of_lt_succ hi0j,
        Finset.Subset.rfl⟩, hρi0, hcard i0⟩⟩
    obtain ⟨-, i, hi, hτi⟩ := mem_ofFacetsPrefixLe_iff.mp hτpre
    have hτeq : τ = F i := Finset.eq_of_subset_of_card_le hτi (by rw [hcard i, hτc])
    subst hτeq; by_contra hne
    exact not_three_incidentFacets_of_weak hweak
      (isRidge_iff.mpr ⟨ofFacetsPrefixLe_le_ofFacets F k hρ_pre, hρc⟩)
      hne (fun h ↦ (Nat.ne_of_lt (Nat.lt_succ_of_le hi)) (congrArg Fin.val (hF.injective h)))
      (fun h ↦ (Nat.ne_of_lt hi0j) (congrArg Fin.val (hF.injective h)))
      (mem_incidentFacets_iff.mpr ⟨ofFacetsPrefixLe_le_ofFacets F k hτpre, hρτ, hcard i⟩)
      (mem_incidentFacets_iff.mpr ⟨mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hcard i0]; omega), i0, Finset.Subset.rfl⟩, hρi0, hcard i0⟩)
      (mem_incidentFacets_iff.mpr ⟨mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hcard j1]; omega), j1, Finset.Subset.rfl⟩,
        Finset.erase_subset x (F j1), hcard j1⟩)
  exact isBoundaryRidge_iff.mpr
    ⟨isRidge_iff.mpr ⟨hρ_pre, hρc⟩, by rw [hinc_eq, Set.encard_singleton]⟩

/-- **Prefix attachment (3b)**: under the hypotheses of prefix attachment, the attachment
intersection `K_{≤ k} ⊓ Δ(F_{k + 1})` is contained in `∂_d K_{≤ k}`. -/
theorem IsShellingOrder.ofFacetsPrefixLe_inf_simplex_le_pseudomanifoldBoundary {d m : ℕ}
    {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk1 : k + 1 < m) :
    ofFacetsPrefixLe F k ⊓ simplex (F ⟨k + 1, hk1⟩) ≤
      (ofFacetsPrefixLe F k).pseudomanifoldBoundary d := by
  classical
  rw [IsShellingOrder.ofFacetsPrefixLe_inf_simplex_eq_biSup hF hk1]
  intro σ hσ
  obtain ⟨x, hxR, hσx⟩ := (mem_biSup_precomplex _ _).mp hσ
  obtain ⟨hσne, hσsub⟩ := mem_simplex.mp hσx
  exact mem_pseudomanifoldBoundary_iff.mpr ⟨hσne, (F ⟨k + 1, hk1⟩).erase x,
    IsShellingOrder.isBoundaryRidge_erase_of_mem_restrictionSet hd hF hweak hk1 hxR, hσsub⟩

private lemma simplexBoundary_eq_biSup_erase [DecidableEq ι] (W : Finset ι) :
    simplexBoundary W = ⨆ x ∈ W, simplex (W.erase x) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_simplexBoundary, mem_biSup_precomplex]
  refine ⟨fun ⟨hne, hss⟩ ↦ let ⟨x, hxW, hxσ⟩ := Finset.exists_of_ssubset hss
    ⟨x, hxW, mem_simplex.mpr ⟨hne, Finset.subset_erase.mpr ⟨hss.subset, hxσ⟩⟩⟩,
    fun ⟨x, hxW, hσx⟩ ↦ let ⟨hne, hs⟩ := mem_simplex.mp hσx
    ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hs.trans (Finset.erase_subset x W),
      fun h ↦ Finset.notMem_erase x W (hs (h ▸ hxW))⟩⟩⟩

/-- **Spanning-facet closure (1)**: if `K_{≤ k}` is a combinatorial `d`-ball (`1 ≤ d`) and the next
facet `W = F_{k + 1}` is spanning (`restrictionSet F ⟨k + 1, hk1⟩ = W`), then
`∂_d K_{≤ k} = ∂Δ(W)`. -/
theorem IsShellingOrder.pseudomanifoldBoundary_ofFacetsPrefixLe_eq_simplexBoundary [DecidableEq ι]
    {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk1 : k + 1 < m)
    (hball : IsCombinatorialBall (ofFacetsPrefixLe F k) d)
    (hReq : restrictionSet F ⟨k + 1, hk1⟩ = F ⟨k + 1, hk1⟩) :
    (ofFacetsPrefixLe F k).pseudomanifoldBoundary d = simplexBoundary (F ⟨k + 1, hk1⟩) := by
  let W := F ⟨k + 1, hk1⟩
  have hle : simplexBoundary W ≤ (ofFacetsPrefixLe F k).pseudomanifoldBoundary d := by
    have hEq : simplexBoundary W =
        ⨆ x ∈ restrictionSet F ⟨k + 1, hk1⟩, simplex (W.erase x) := by
      rw [hReq, simplexBoundary_eq_biSup_erase]
    rw [hEq, ← IsShellingOrder.ofFacetsPrefixLe_inf_simplex_eq_biSup hF hk1]
    exact IsShellingOrder.ofFacetsPrefixLe_inf_simplex_le_pseudomanifoldBoundary hd hF hweak hk1
  exact (eq_of_le_of_isCombinatorialSphere hle
    (isCombinatorialSphere_simplexBoundary
      (by rw [(isShellingOrder_iff.mp hF).left ⟨k + 1, hk1⟩]; omega))
    (IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hball hd)).symm

/-- **Spanning-facet closure (2a)**: under spanning-facet closure, every `d`-ridge of `K_{≤ k + 1}`
lies in exactly two `d`-simplices of `K_{≤ k + 1}`. -/
theorem IsShellingOrder.encard_incidentFacets_ofFacetsPrefixLe_succ_eq_two [DecidableEq ι]
    {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk1 : k + 1 < m)
    (hball : IsCombinatorialBall (ofFacetsPrefixLe F k) d)
    (hReq : restrictionSet F ⟨k + 1, hk1⟩ = F ⟨k + 1, hk1⟩)
    {ρ : Finset ι} (hρ : (ofFacetsPrefixLe F (k + 1)).IsRidge d ρ) :
    ((ofFacetsPrefixLe F (k + 1)).incidentFacets d ρ).encard = 2 := by
  let j1 : Fin m := ⟨k + 1, hk1⟩
  let W := F j1
  have hcard := (isShellingOrder_iff.mp hF).left
  obtain ⟨hρmem, hρc⟩ := isRidge_iff.mp hρ
  have hle2 : ((ofFacetsPrefixLe F (k + 1)).incidentFacets d ρ).encard ≤ 2 := by
    refine (Set.encard_le_encard fun σ hσ ↦ ?_).trans
      ((isWeakPseudomanifold_iff.mp hweak).right
        (isRidge_iff.mpr ⟨ofFacetsPrefixLe_le_ofFacets F (k + 1) hρmem, hρc⟩))
    obtain ⟨hσpre, hρσ, hσc⟩ := mem_incidentFacets_iff.mp hσ
    exact mem_incidentFacets_iff.mpr ⟨ofFacetsPrefixLe_le_ofFacets F (k + 1) hσpre, hρσ, hσc⟩
  have hsup := ofFacetsPrefixLe_succ_eq_sup F hk1
  by_cases hρW : ρ ∈ simplex W
  · obtain ⟨-, hρsub⟩ := mem_simplex.mp hρW
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hρsub, hcard j1, hρc]; omega : (W \ ρ).card = 1)
    have hxW : x ∈ W := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).left
    have hρ_eq : ρ = W.erase x := by
      ext y; rw [Finset.mem_erase]
      refine ⟨fun hy ↦ ⟨fun hxy ↦ (Finset.mem_sdiff.mp
        (hx_eq ▸ Finset.mem_singleton_self x)).right (hxy ▸ hy), hρsub hy⟩, fun ⟨hyx, hyW⟩ ↦ ?_⟩
      by_contra hyρ
      exact hyx (Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨hyW, hyρ⟩))
    have hxR : x ∈ restrictionSet F j1 := by rwa [hReq]
    obtain ⟨-, i0, hi0j, hρi0⟩ := mem_restrictionSet_iff_erase_subset.mp hxR
    rw [← hρ_eq] at hρi0
    have hne : F i0 ≠ W := fun h ↦ (Nat.ne_of_lt hi0j) (congrArg Fin.val (hF.injective h))
    have hpair : ({F i0, W} : Set (Finset ι)) ⊆
        (ofFacetsPrefixLe F (k + 1)).incidentFacets d ρ := by
      rintro η (rfl | rfl)
      · exact mem_incidentFacets_iff.mpr ⟨mem_ofFacetsPrefixLe_iff.mpr
          ⟨Finset.card_pos.mp (by rw [hcard i0]; omega), i0, Nat.le_of_lt hi0j, Finset.Subset.rfl⟩,
          hρi0, hcard i0⟩
      · exact mem_incidentFacets_iff.mpr ⟨mem_ofFacetsPrefixLe_iff.mpr
          ⟨Finset.card_pos.mp (by rw [hcard j1]; omega), j1, le_rfl, Finset.Subset.rfl⟩,
          hρsub, hcard j1⟩
    exact le_antisymm hle2 ((Set.encard_pair hne) ▸ Set.encard_le_encard hpair)
  · have hρ_pre : ρ ∈ ofFacetsPrefixLe F k :=
      (PreAbstractSimplicialComplex.mem_sup.mp (hsup ▸ hρmem)).resolve_right hρW
    have hnot_bdry : ¬ (ofFacetsPrefixLe F k).IsBoundaryRidge d ρ := by
      intro hbdry
      have hρ_bdry : ρ ∈ (ofFacetsPrefixLe F k).pseudomanifoldBoundary d :=
        mem_pseudomanifoldBoundary_iff.mpr
          ⟨((ofFacetsPrefixLe F k).isRelLowerSet_faces hρ_pre).left, ρ, hbdry, Finset.Subset.rfl⟩
      rw [IsShellingOrder.pseudomanifoldBoundary_ofFacetsPrefixLe_eq_simplexBoundary
        hd hF hweak hk1 hball hReq] at hρ_bdry
      exact hρW (mem_simplex.mpr ⟨(mem_simplexBoundary.mp hρ_bdry).left,
        (mem_simplexBoundary.mp hρ_bdry).right.subset⟩)
    have hweak_pre := IsCombinatorialBall.isWeakPseudomanifold hball
    have hint := hweak_pre.isInteriorRidge_iff_not_isBoundaryRidge.mpr
      ⟨isRidge_iff.mpr ⟨hρ_pre, hρc⟩, hnot_bdry⟩
    have hsub : (ofFacetsPrefixLe F k).incidentFacets d ρ ⊆
        (ofFacetsPrefixLe F (k + 1)).incidentFacets d ρ := by
      intro σ hσ
      obtain ⟨hσpre, hρσ, hσc⟩ := mem_incidentFacets_iff.mp hσ
      exact mem_incidentFacets_iff.mpr
        ⟨hsup.symm ▸ PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl hσpre), hρσ, hσc⟩
    exact le_antisymm hle2 ((isInteriorRidge_iff.mp hint).right ▸ Set.encard_le_encard hsub)

/-- **Spanning-facet closure (2b)**: under spanning-facet closure, `∂_d K_{≤ k + 1} = ⊥`. -/
theorem IsShellingOrder.pseudomanifoldBoundary_ofFacetsPrefixLe_succ_eq_bot [DecidableEq ι]
    {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk1 : k + 1 < m)
    (hball : IsCombinatorialBall (ofFacetsPrefixLe F k) d)
    (hReq : restrictionSet F ⟨k + 1, hk1⟩ = F ⟨k + 1, hk1⟩) :
    (ofFacetsPrefixLe F (k + 1)).pseudomanifoldBoundary d = ⊥ := by
  rw [pseudomanifoldBoundary_eq_bot_iff]
  intro ρ hbdry
  obtain ⟨hρ, h1⟩ := isBoundaryRidge_iff.mp hbdry
  have h2 := IsShellingOrder.encard_incidentFacets_ofFacetsPrefixLe_succ_eq_two
    hd hF hweak hk1 hball hReq hρ
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- **Spanning-facet closure (3)**: under spanning-facet closure, `k + 2 = m`, `ofFacets F` equals
`K_{≤ k + 1}`, and `∂_d (ofFacets F) = ⊥`. -/
theorem IsShellingOrder.succ_succ_eq_of_spanning_restrictionSet [DecidableEq ι]
    {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk1 : k + 1 < m)
    (hball : IsCombinatorialBall (ofFacetsPrefixLe F k) d)
    (hReq : restrictionSet F ⟨k + 1, hk1⟩ = F ⟨k + 1, hk1⟩) :
    k + 2 = m ∧ ofFacets F = ofFacetsPrefixLe F (k + 1) ∧
      (ofFacets F).pseudomanifoldBoundary d = ⊥ := by
  have hcard := (isShellingOrder_iff.mp hF).left
  have hk2 : k + 2 = m := by
    by_contra hne
    let j2 : Fin m := ⟨k + 2, by omega⟩
    obtain ⟨y, hyR⟩ := hF.restrictionSet_nonempty (show 0 < j2.val from Nat.succ_pos (k + 1))
    obtain ⟨hyFj2, i, hij2, hyi⟩ := mem_restrictionSet_iff_erase_subset.mp hyR
    let ρ := (F j2).erase y
    have hρc : ρ.card = d := by rw [Finset.card_erase_of_mem hyFj2, hcard j2]; omega
    have hρ_pre : ρ ∈ ofFacetsPrefixLe F (k + 1) :=
      mem_ofFacetsPrefixLe_iff.mpr
        ⟨Finset.card_pos.mp (by omega), i, Nat.le_of_lt_succ hij2, hyi⟩
    obtain ⟨σ₁, σ₂, hσne, hpair⟩ := Set.encard_eq_two.mp
      (IsShellingOrder.encard_incidentFacets_ofFacetsPrefixLe_succ_eq_two
        hd hF hweak hk1 hball hReq (isRidge_iff.mpr ⟨hρ_pre, hρc⟩))
    have h1 : σ₁ ∈ (ofFacetsPrefixLe F (k + 1)).incidentFacets d ρ := hpair ▸ Set.mem_insert σ₁ {σ₂}
    have h2 : σ₂ ∈ (ofFacetsPrefixLe F (k + 1)).incidentFacets d ρ :=
      hpair ▸ Set.mem_insert_of_mem σ₁ (Set.mem_singleton σ₂)
    obtain ⟨h1pre, h1sub, h1c⟩ := mem_incidentFacets_iff.mp h1
    obtain ⟨h2pre, h2sub, h2c⟩ := mem_incidentFacets_iff.mp h2
    obtain ⟨-, i1, hi1, hσ1sub⟩ := mem_ofFacetsPrefixLe_iff.mp h1pre
    obtain ⟨-, i2, hi2, hσ2sub⟩ := mem_ofFacetsPrefixLe_iff.mp h2pre
    have hσ1eq : σ₁ = F i1 := Finset.eq_of_subset_of_card_le hσ1sub (by rw [hcard i1, h1c])
    have hσ2eq : σ₂ = F i2 := Finset.eq_of_subset_of_card_le hσ2sub (by rw [hcard i2, h2c])
    have hne1 : F j2 ≠ σ₁ := by
      rw [hσ1eq]; intro h
      have hval : j2.val = i1.val := congrArg Fin.val (hF.injective h)
      dsimp only [j2] at hval; omega
    have hne2 : F j2 ≠ σ₂ := by
      rw [hσ2eq]; intro h
      have hval : j2.val = i2.val := congrArg Fin.val (hF.injective h)
      dsimp only [j2] at hval; omega
    exact not_three_incidentFacets_of_weak hweak
      (isRidge_iff.mpr ⟨ofFacetsPrefixLe_le_ofFacets F (k + 1) hρ_pre, hρc⟩) hne1 hne2 hσne
      (mem_incidentFacets_iff.mpr ⟨mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hcard j2]; omega), j2, Finset.Subset.rfl⟩,
        Finset.erase_subset y (F j2), hcard j2⟩)
      (mem_incidentFacets_iff.mpr ⟨ofFacetsPrefixLe_le_ofFacets F (k + 1) h1pre, h1sub, h1c⟩)
      (mem_incidentFacets_iff.mpr ⟨ofFacetsPrefixLe_le_ofFacets F (k + 1) h2pre, h2sub, h2c⟩)
  have hKeq : ofFacets F = ofFacetsPrefixLe F (k + 1) :=
    (ofFacetsPrefixLe_eq_ofFacets F (by omega)).symm
  exact ⟨hk2, hKeq, hKeq ▸ IsShellingOrder.pseudomanifoldBoundary_ofFacetsPrefixLe_succ_eq_bot
    hd hF hweak hk1 hball hReq⟩

/-- **Prefix dichotomy (`d ≥ 1`)**: along a `d`-shelling order `F` of a weak `d`-pseudomanifold,
every closed prefix `K_{≤ k}` (`k < m`) is a combinatorial `d`-ball unless `k + 1 = m` and
`∂_d (ofFacets F) = ⊥`. -/
theorem IsShellingOrder.isCombinatorialBall_ofFacetsPrefixLe_or_closed [DecidableEq ι]
    {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk : k < m) :
    IsCombinatorialBall (ofFacetsPrefixLe F k) d ∨
      (k + 1 = m ∧ (ofFacets F).pseudomanifoldBoundary d = ⊥) := by
  have hcard := (isShellingOrder_iff.mp hF).left
  induction k with
  | zero =>
    left; rw [ofFacetsPrefixLe_zero F hk]; exact isCombinatorialBall_simplex (hcard ⟨0, hk⟩)
  | succ k ih =>
    have hprev : IsCombinatorialBall (ofFacetsPrefixLe F k) d := by
      rcases ih (Nat.lt_of_succ_lt hk) with hball | ⟨hlast, -⟩
      · exact hball
      · omega
    let j1 : Fin m := ⟨k + 1, hk⟩
    have hbounds := IsShellingOrder.restrictionSet_card_bounds hF hk
    by_cases hRle : (restrictionSet F j1).card ≤ d
    · left; rw [ofFacetsPrefixLe_succ_eq_sup F hk]
      exact IsCombinatorialBall.sup_simplex_of_inter_eq_biUnion_erase hprev hd (hcard j1)
        (IsShellingOrder.notMem_ofFacetsPrefixLe hF hk) (restrictionSet_subset F j1)
        hbounds.left hRle (IsShellingOrder.ofFacetsPrefixLe_inf_simplex_eq_biSup hF hk)
        (IsShellingOrder.ofFacetsPrefixLe_inf_simplex_le_pseudomanifoldBoundary hd hF hweak hk)
    · right
      have hReq : restrictionSet F j1 = F j1 :=
        Finset.eq_of_subset_of_card_le (restrictionSet_subset F j1) (by rw [hcard j1]; omega)
      obtain ⟨hk2, -, hbdry⟩ :=
        IsShellingOrder.succ_succ_eq_of_spanning_restrictionSet hd hF hweak hk hprev hReq
      exact ⟨hk2, hbdry⟩

/-- Every strict prefix `K_{≤ k}` (`k + 1 < m`) of a `d`-shelling order (`1 ≤ d`) of a weak
`d`-pseudomanifold is a combinatorial `d`-ball. -/
theorem IsShellingOrder.isCombinatorialBall_ofFacetsPrefixLe_of_succ_lt [DecidableEq ι]
    {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d) (hF : IsShellingOrder d F)
    (hweak : (ofFacets F).IsWeakPseudomanifold d) {k : ℕ} (hk1 : k + 1 < m) :
    IsCombinatorialBall (ofFacetsPrefixLe F k) d := by
  rcases IsShellingOrder.isCombinatorialBall_ofFacetsPrefixLe_or_closed hd hF hweak
      (Nat.lt_of_succ_lt hk1) with hball | ⟨hlast, -⟩
  · exact hball
  · omega

/-- **Björner--Danaraj--Klee combinatorial ball theorem (`1 ≤ d`, unaugmented boundary)**: every
`d`-shellable weak `d`-pseudomanifold with nonempty pseudomanifold boundary `∂_d K ≠ ⊥` is a
combinatorial `d`-ball. -/
theorem IsShellable.isCombinatorialBall_of_isWeakPseudomanifold [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hshell : K.IsShellable d) (hweak : K.IsWeakPseudomanifold d)
    (hbdry : K.pseudomanifoldBoundary d ≠ ⊥) : IsCombinatorialBall K d := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    apply hbdry
    rw [ofFacets_zero, pseudomanifoldBoundary_eq_bot_iff]
    intro ρ hρ
    exact (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).left).left.elim
  rcases IsShellingOrder.isCombinatorialBall_ofFacetsPrefixLe_or_closed hd hF hweak
      (Nat.sub_lt hm Nat.one_pos) with hball | ⟨-, hbot⟩
  · rwa [ofFacetsPrefixLe_eq_ofFacets F (by omega)] at hball
  · exact absurd hbot hbdry

/-- Under the hypotheses of `isCombinatorialBall_of_isWeakPseudomanifold`, the pseudomanifold
boundary `∂_d K` is a combinatorial `(d - 1)`-sphere. -/
theorem IsShellable.isCombinatorialSphere_pseudomanifoldBoundary_of_isWeakPseudomanifold
    [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hshell : K.IsShellable d) (hweak : K.IsWeakPseudomanifold d)
    (hbdry : K.pseudomanifoldBoundary d ≠ ⊥) :
    IsCombinatorialSphere (K.pseudomanifoldBoundary d) (d - 1) :=
  IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary
    (IsShellable.isCombinatorialBall_of_isWeakPseudomanifold hd hshell hweak hbdry) hd

/-- **Uniform combinatorial ball theorem (all `d : ℕ`, including `d = 0`)**: every `d`-shellable
augmented weak `d`-pseudomanifold with nonempty augmented `d`-boundary is a combinatorial
`d`-ball. -/
theorem IsShellable.isCombinatorialBall_of_isAugmentedWeakPseudomanifold [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d)
    (hweak : IsAugmentedWeakPseudomanifold K d) (hbdry : HasNonemptyAugmentedBoundary K d) :
    IsCombinatorialBall K d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨v, rfl⟩ := (hasNonemptyAugmentedBoundary_zero_iff_exists_simplex hweak.isPure).mp hbdry
    exact isCombinatorialBall_simplex (Finset.card_singleton v)
  · exact IsShellable.isCombinatorialBall_of_isWeakPseudomanifold hd hshell
      hweak.isWeakPseudomanifold
      ((hasNonemptyAugmentedBoundary_iff_pseudomanifoldBoundary_ne_bot hd).mp hbdry)

/-- **Uniform combinatorial sphere theorem (all `d : ℕ`, including `d = 0`)**: every nonvoid
`d`-shellable augmented closed weak `d`-pseudomanifold is a combinatorial `d`-sphere. -/
theorem IsShellable.isCombinatorialSphere_of_isAugmentedClosedWeakPseudomanifold [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hKne : K ≠ ⊥) (hshell : K.IsShellable d)
    (hclosed : IsAugmentedClosedWeakPseudomanifold K d) : IsCombinatorialSphere K d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨u, v, huv, rfl⟩ := (isAugmentedClosedWeakPseudomanifold_zero_iff_exists_simplexBoundary
      hKne hclosed.isAugmentedWeakPseudomanifold.isPure).mp hclosed
    exact isCombinatorialSphere_simplexBoundary (Finset.card_pair huv)
  · exact hshell.isCombinatorialSphere_of_isClosedWeakPseudomanifold hd hKne
      ((isAugmentedClosedWeakPseudomanifold_iff_isClosedWeakPseudomanifold hd).mp hclosed)

/-- **Uniform combinatorial sphere--ball dichotomy (all `d : ℕ`, including `d = 0`)**: a nonvoid
`d`-shellable augmented weak `d`-pseudomanifold is a combinatorial `d`-ball if its augmented
`d`-boundary is nonempty and a combinatorial `d`-sphere if its augmented `d`-boundary is empty. -/
theorem IsShellable.isCombinatorialBall_or_isCombinatorialSphere_of_isAugmentedWeakPseudomanifold
    [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hKne : K ≠ ⊥)
    (hshell : K.IsShellable d) (hweak : IsAugmentedWeakPseudomanifold K d) :
    (HasNonemptyAugmentedBoundary K d → IsCombinatorialBall K d) ∧
      (¬ HasNonemptyAugmentedBoundary K d → IsCombinatorialSphere K d) :=
  ⟨fun hbdry ↦ IsShellable.isCombinatorialBall_of_isAugmentedWeakPseudomanifold hshell hweak hbdry,
    fun hnobdry ↦ IsShellable.isCombinatorialSphere_of_isAugmentedClosedWeakPseudomanifold
      hKne hshell ⟨hweak, hnobdry⟩⟩

end CombinatorialBallTheorem

end PaperLib.PreAbstractSimplicialComplex

/-! ### 3. Abstract simplicial complex augmented pseudomanifold predicates -/

namespace PaperLib.AbstractSimplicialComplex

section Lifts

variable {ι : Type*}

/-- An abstract simplicial complex `K` is an augmented weak `d`-pseudomanifold if its underlying
simplicial precomplex is. -/
def IsAugmentedWeakPseudomanifold (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  PaperLib.PreAbstractSimplicialComplex.IsAugmentedWeakPseudomanifold
    K.toPreAbstractSimplicialComplex d

/-- Characterization of `AbstractSimplicialComplex.IsAugmentedWeakPseudomanifold`. -/
@[simp]
theorem isAugmentedWeakPseudomanifold_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    IsAugmentedWeakPseudomanifold K d ↔
      PaperLib.PreAbstractSimplicialComplex.IsAugmentedWeakPseudomanifold
        K.toPreAbstractSimplicialComplex d := Iff.rfl

/-- An abstract simplicial complex `K` has nonempty augmented `d`-boundary if its underlying
simplicial precomplex does. -/
def HasNonemptyAugmentedBoundary (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  PaperLib.PreAbstractSimplicialComplex.HasNonemptyAugmentedBoundary
    K.toPreAbstractSimplicialComplex d

/-- Characterization of `AbstractSimplicialComplex.HasNonemptyAugmentedBoundary`. -/
@[simp]
theorem hasNonemptyAugmentedBoundary_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    HasNonemptyAugmentedBoundary K d ↔
      PaperLib.PreAbstractSimplicialComplex.HasNonemptyAugmentedBoundary
        K.toPreAbstractSimplicialComplex d := Iff.rfl

/-- An abstract simplicial complex `K` is an augmented closed weak `d`-pseudomanifold if its
underlying simplicial precomplex is. -/
def IsAugmentedClosedWeakPseudomanifold (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  PaperLib.PreAbstractSimplicialComplex.IsAugmentedClosedWeakPseudomanifold
    K.toPreAbstractSimplicialComplex d

/-- Characterization of `AbstractSimplicialComplex.IsAugmentedClosedWeakPseudomanifold`. -/
@[simp]
theorem isAugmentedClosedWeakPseudomanifold_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    IsAugmentedClosedWeakPseudomanifold K d ↔
      PaperLib.PreAbstractSimplicialComplex.IsAugmentedClosedWeakPseudomanifold
        K.toPreAbstractSimplicialComplex d := Iff.rfl

end Lifts

end PaperLib.AbstractSimplicialComplex
