module

public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Relative

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Conley Index Theory for Continuous Flows

This module develops the foundational definitions and basic theorems of classical Conley index
theory for continuous $\mathbb{R}$-flows (Conley 1978; Salamon 1985; Mischaikow--Mrozek 2002):

1. **Maximal invariant subsets (`Flow.maximalInvariantSet`)**: the largest $\varphi$-invariant
   subset $\mathrm{Inv}(N, \varphi) = \{x \in N \mid \forall t \in \mathbb{R}, \varphi_t(x) \in N\}$
   of a subset $N \subseteq X$, together with monotonicity, intersection, closedness, compactness,
   and time-reversal invariance.
2. **Isolating neighborhoods and isolated invariant sets (`Flow.IsIsolatingNeighborhood`,
   `Flow.IsIsolatedInvariantSet`)**: compact sets whose maximal invariant subset lies in their
   interior, and the invariant sets realized in this way.
3. **Positive invariance in a neighborhood, exit sets, and index pairs (`Flow.IsPosInvariantIn`,
   `Flow.IsExitSet`, `Flow.IsIndexPair`, `Flow.IndexPair`)**: compact pairs $(N, L)$ isolating an
   invariant set $S$ with positively invariant exit set $L \subseteq N$, together with the
   deduction that every index pair isolates $S$ via $\overline{N \setminus L}$.
4. **Homological Conley index (`Flow.IndexPair.toTopPair`, `Flow.IndexPair.conleyHomology`,
   `Flow.IndexPair.isIso_singularHomologyMap_of_homotopyEquiv`)**: the topological pair
   $(N, L)$ associated to an index pair, its relative singular homology $H_q(N, L; R)$ in any
   preadditive category with homology and coproducts, and topological pair homotopy invariance.
5. **Attractor--repeller pairs and connecting orbits (`Flow.IsAttractorIn`, `Flow.dualRepeller`,
   `Flow.connectingSet`)**: compact attractors inside an invariant set $S$, their dual repellers
   with invariance, disjointness, and compactness, and the set of connecting orbits between two
   invariant subsets inside a neighborhood $N$.
6. **Concrete witnesses on $\mathbb{R}$**: explicit index pairs and isolating neighborhoods for the
   hyperbolic sink and source $\{0\}$ of the contracting and expanding linear flows
   $x \mapsto e^{-t} x$ and $x \mapsto e^{t} x$, together with a negative witness showing that the
   empty set is not an exit set of $[-1, 1]$ for the expanding flow.

## Main declarations

* `Flow.maximalInvariantSet`, `Flow.isInvariant_maximalInvariantSet`,
  `Flow.isClosed_maximalInvariantSet_of_isClosed`,
  `Flow.isCompact_maximalInvariantSet_of_isCompact`, `Flow.maximalInvariantSet_reverse`.
* `Flow.IsIsolatingNeighborhood`, `Flow.IsIsolatedInvariantSet`,
  `Flow.IsIsolatedInvariantSet.isInvariant`, `Flow.IsIsolatedInvariantSet.isCompact`.
* `Flow.IsPosInvariantIn`, `Flow.IsExitSet`, `Flow.IsIndexPair`, `Flow.IndexPair`,
  `Flow.IndexPair.isIndexPair`, `Flow.IsIndexPair.isIsolatedInvariantSet`.
* `Flow.IndexPair.toTopPair`, `Flow.IndexPair.conleyHomology`,
  `Flow.IndexPair.isIso_singularHomologyMap_of_homotopyEquiv`.
* `Flow.IsAttractorIn`, `Flow.dualRepeller`, `Flow.disjoint_dualRepeller`,
  `Flow.isInvariant_dualRepeller`, `Flow.isCompact_dualRepeller`, `Flow.connectingSet`,
  `Flow.isInvariant_connectingSet`, `Flow.connectingSet_reverse`.
* `Flow.contractingZeroIndexPair`, `Flow.expandingZeroIndexPair`,
  `Flow.not_isExitSet_expScalingFlow_empty_Icc`.

## Axioms

All results in this module use only standard Lean axioms.
-/

public section

open CategoryTheory Filter Set Topology

universe u v w

namespace Flow

/-! ### Maximal invariant subsets -/

section MaximalInvariant

variable {X : Type u} [TopologicalSpace X] (φ : Flow ℝ X)

/-- The maximal invariant subset $\mathrm{Inv}(N, \varphi)$ of $N \subseteq X$, consisting of all
points in $N$ whose entire $\mathbb{R}$-orbit remains in $N$. -/
def maximalInvariantSet (N : Set X) : Set X :=
  {x ∈ N | ∀ t : ℝ, φ t x ∈ N}

theorem maximalInvariantSet_def (N : Set X) :
    φ.maximalInvariantSet N = {x ∈ N | ∀ t : ℝ, φ t x ∈ N} := by
  ext x; rfl

@[simp, grind =]
theorem mem_maximalInvariantSet_iff {φ : Flow ℝ X} {N : Set X} {x : X} :
    x ∈ φ.maximalInvariantSet N ↔ ∀ t : ℝ, φ t x ∈ N :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa using h 0, h⟩⟩

/-- The maximal invariant subset of $N$ is contained in $N$. -/
theorem maximalInvariantSet_subset (N : Set X) : φ.maximalInvariantSet N ⊆ N :=
  fun _ hx ↦ hx.1

/-- The maximal invariant subset of $N$ is $\varphi$-invariant. -/
theorem isInvariant_maximalInvariantSet (N : Set X) :
    IsInvariant φ (φ.maximalInvariantSet N) := by
  intro t x hx
  rw [mem_maximalInvariantSet_iff] at hx ⊢
  intro s
  rw [← φ.map_add]
  exact hx (s + t)

/-- Every $\varphi$-invariant subset of $N$ is contained in $\mathrm{Inv}(N, \varphi)$. -/
theorem subset_maximalInvariantSet_of_isInvariant {S N : Set X}
    (hS : IsInvariant φ S) (hSN : S ⊆ N) :
    S ⊆ φ.maximalInvariantSet N :=
  fun _ hx ↦ mem_maximalInvariantSet_iff.mpr fun t ↦ hSN (hS t hx)

/-- Taking the maximal invariant subset is monotone with respect to inclusion. -/
theorem maximalInvariantSet_mono {N₁ N₂ : Set X} (h : N₁ ⊆ N₂) :
    φ.maximalInvariantSet N₁ ⊆ φ.maximalInvariantSet N₂ :=
  fun _ hx ↦ mem_maximalInvariantSet_iff.mpr fun t ↦ h (mem_maximalInvariantSet_iff.mp hx t)

/-- The maximal invariant subset distributes over binary intersections. -/
theorem maximalInvariantSet_inter (N₁ N₂ : Set X) :
    φ.maximalInvariantSet (N₁ ∩ N₂) = φ.maximalInvariantSet N₁ ∩ φ.maximalInvariantSet N₂ := by
  ext x
  simp only [mem_maximalInvariantSet_iff, mem_inter_iff, forall_and]

/-- An invariant set equals its own maximal invariant subset. -/
theorem maximalInvariantSet_eq_self_of_isInvariant {S : Set X} (hS : IsInvariant φ S) :
    φ.maximalInvariantSet S = S :=
  Subset.antisymm (φ.maximalInvariantSet_subset S)
    (φ.subset_maximalInvariantSet_of_isInvariant hS Subset.rfl)

@[simp]
theorem maximalInvariantSet_empty : φ.maximalInvariantSet ∅ = ∅ :=
  subset_empty_iff.mp (φ.maximalInvariantSet_subset ∅)

@[simp]
theorem maximalInvariantSet_univ : φ.maximalInvariantSet Set.univ = Set.univ := by
  ext x; simp

/-- The maximal invariant subset of a closed set is closed. -/
theorem isClosed_maximalInvariantSet_of_isClosed {N : Set X} (hN : IsClosed N) :
    IsClosed (φ.maximalInvariantSet N) := by
  have heq : φ.maximalInvariantSet N = ⋂ t : ℝ, (φ t) ⁻¹' N := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun t ↦
    hN.preimage (φ.continuous continuous_const continuous_id)

/-- On a Hausdorff space, the maximal invariant subset of a compact set is compact. -/
theorem isCompact_maximalInvariantSet_of_isCompact [T2Space X] {N : Set X} (hN : IsCompact N) :
    IsCompact (φ.maximalInvariantSet N) :=
  hN.of_isClosed_subset (φ.isClosed_maximalInvariantSet_of_isClosed hN.isClosed)
    (φ.maximalInvariantSet_subset N)

@[simp, grind =]
theorem maximalInvariantSet_reverse (N : Set X) :
    φ.reverse.maximalInvariantSet N = φ.maximalInvariantSet N := by
  ext x
  simp only [mem_maximalInvariantSet_iff, reverse_apply]
  exact ⟨fun h t ↦ by simpa using h (-t), fun h t ↦ h (-t)⟩

end MaximalInvariant

/-! ### Isolating neighborhoods and isolated invariant sets -/

section Isolating

variable {X : Type u} [TopologicalSpace X] (φ : Flow ℝ X)

/-- A compact subset $N \subseteq X$ is an isolating neighborhood for $\varphi$ if its maximal
invariant subset lies in the interior of $N$. -/
def IsIsolatingNeighborhood (N : Set X) : Prop :=
  IsCompact N ∧ φ.maximalInvariantSet N ⊆ interior N

theorem isIsolatingNeighborhood_def (N : Set X) :
    φ.IsIsolatingNeighborhood N = (IsCompact N ∧ φ.maximalInvariantSet N ⊆ interior N) :=
  propext Iff.rfl

@[simp, grind =]
theorem isIsolatingNeighborhood_iff {φ : Flow ℝ X} {N : Set X} :
    φ.IsIsolatingNeighborhood N ↔ IsCompact N ∧ φ.maximalInvariantSet N ⊆ interior N := Iff.rfl

theorem IsIsolatingNeighborhood.isCompact {φ : Flow ℝ X} {N : Set X}
    (hN : φ.IsIsolatingNeighborhood N) : IsCompact N :=
  hN.1

theorem IsIsolatingNeighborhood.subset_interior {φ : Flow ℝ X} {N : Set X}
    (hN : φ.IsIsolatingNeighborhood N) : φ.maximalInvariantSet N ⊆ interior N :=
  hN.2

/-- Isolating neighborhoods are preserved under time reversal. -/
theorem isIsolatingNeighborhood_reverse_iff (N : Set X) :
    φ.reverse.IsIsolatingNeighborhood N ↔ φ.IsIsolatingNeighborhood N := by
  simp only [isIsolatingNeighborhood_iff, maximalInvariantSet_reverse]

/-- A subset $S \subseteq X$ is an isolated invariant set for $\varphi$ if $S = \mathrm{Inv}(N,
\varphi)$ for some isolating neighborhood $N$. -/
def IsIsolatedInvariantSet (S : Set X) : Prop :=
  ∃ N : Set X, φ.IsIsolatingNeighborhood N ∧ φ.maximalInvariantSet N = S

theorem isIsolatedInvariantSet_def (S : Set X) :
    φ.IsIsolatedInvariantSet S =
      ∃ N : Set X, φ.IsIsolatingNeighborhood N ∧ φ.maximalInvariantSet N = S :=
  propext Iff.rfl

theorem isIsolatedInvariantSet_iff {φ : Flow ℝ X} {S : Set X} :
    φ.IsIsolatedInvariantSet S ↔
      ∃ N : Set X, φ.IsIsolatingNeighborhood N ∧ φ.maximalInvariantSet N = S := Iff.rfl

/-- Every isolated invariant set is $\varphi$-invariant. -/
theorem IsIsolatedInvariantSet.isInvariant {φ : Flow ℝ X} {S : Set X}
    (hS : φ.IsIsolatedInvariantSet S) : IsInvariant φ S := by
  rcases hS with ⟨N, _, rfl⟩
  exact φ.isInvariant_maximalInvariantSet N

/-- On a Hausdorff space, every isolated invariant set is compact. -/
theorem IsIsolatedInvariantSet.isCompact [T2Space X] {φ : Flow ℝ X} {S : Set X}
    (hS : φ.IsIsolatedInvariantSet S) : IsCompact S := by
  rcases hS with ⟨N, hN, rfl⟩
  exact φ.isCompact_maximalInvariantSet_of_isCompact hN.isCompact

/-- Isolated invariant sets are preserved under time reversal. -/
theorem isIsolatedInvariantSet_reverse_iff (S : Set X) :
    φ.reverse.IsIsolatedInvariantSet S ↔ φ.IsIsolatedInvariantSet S := by
  simp only [isIsolatedInvariantSet_iff, isIsolatingNeighborhood_reverse_iff,
    maximalInvariantSet_reverse]

/-- The empty set is always an isolated invariant set (isolated by $\emptyset$). -/
theorem isIsolatedInvariantSet_empty : φ.IsIsolatedInvariantSet ∅ :=
  ⟨∅, ⟨isCompact_empty, by simp⟩, φ.maximalInvariantSet_empty⟩

end Isolating

/-! ### Positive invariance in a neighborhood, exit sets, and index pairs -/

section IndexPair

variable {X : Type u} [TopologicalSpace X] (φ : Flow ℝ X)

/-- A subset $L$ is positively invariant in $N$ under $\varphi$ if every forward trajectory
starting in $L$ that remains in $N$ on $[0, t]$ ends in $L$ at time $t$. -/
def IsPosInvariantIn (L N : Set X) : Prop :=
  ∀ x ∈ L, ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Set.Icc 0 t, φ s x ∈ N) → φ t x ∈ L

theorem isPosInvariantIn_def (L N : Set X) :
    φ.IsPosInvariantIn L N =
      ∀ x ∈ L, ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Set.Icc 0 t, φ s x ∈ N) → φ t x ∈ L :=
  propext Iff.rfl

theorem isPosInvariantIn_iff {φ : Flow ℝ X} {L N : Set X} :
    φ.IsPosInvariantIn L N ↔
      ∀ x ∈ L, ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Set.Icc 0 t, φ s x ∈ N) → φ t x ∈ L := Iff.rfl

/-- The empty set is positively invariant in every set $N$. -/
theorem isPosInvariantIn_empty (N : Set X) : φ.IsPosInvariantIn ∅ N :=
  fun _ hx ↦ hx.elim

/-- Every set $N$ is positively invariant in itself. -/
theorem isPosInvariantIn_self (N : Set X) : φ.IsPosInvariantIn N N :=
  fun _ _ t ht h ↦ h t ⟨ht, le_rfl⟩

/-- A subset $L$ is an exit set for $N$ under $\varphi$ if every trajectory starting in $N$ that
leaves $N$ at some time $t > 0$ first meets $L$ at some time $s \in [0, t]$ while staying inside
$N$ on $[0, s]$. -/
def IsExitSet (L N : Set X) : Prop :=
  ∀ x ∈ N, ∀ t : ℝ, 0 < t → φ t x ∉ N →
    ∃ s ∈ Set.Icc 0 t, φ s x ∈ L ∧ ∀ u ∈ Set.Icc 0 s, φ u x ∈ N

theorem isExitSet_def (L N : Set X) :
    φ.IsExitSet L N =
      ∀ x ∈ N, ∀ t : ℝ, 0 < t → φ t x ∉ N →
        ∃ s ∈ Set.Icc 0 t, φ s x ∈ L ∧ ∀ u ∈ Set.Icc 0 s, φ u x ∈ N :=
  propext Iff.rfl

theorem isExitSet_iff {φ : Flow ℝ X} {L N : Set X} :
    φ.IsExitSet L N ↔
      ∀ x ∈ N, ∀ t : ℝ, 0 < t → φ t x ∉ N →
        ∃ s ∈ Set.Icc 0 t, φ s x ∈ L ∧ ∀ u ∈ Set.Icc 0 s, φ u x ∈ N := Iff.rfl

/-- If $N$ is positively invariant under $\varphi$, then $\emptyset$ is an exit set for $N$. -/
theorem isExitSet_empty_of_posInvariant {N : Set X}
    (hN : ∀ x ∈ N, ∀ t : ℝ, 0 ≤ t → φ t x ∈ N) :
    φ.IsExitSet ∅ N :=
  fun x hx t ht hnot ↦ absurd (hN x hx t ht.le) hnot

/-- Every set $N$ is an exit set for itself. -/
theorem isExitSet_self (N : Set X) : φ.IsExitSet N N := by
  intro x hx t ht _
  refine ⟨0, ⟨le_rfl, ht.le⟩, by simpa using hx, fun u hu ↦ ?_⟩
  have hu0 : u = 0 := le_antisymm hu.2 hu.1
  simpa [hu0] using hx

/-- Predicate stating that $(N, L)$ is a Conley index pair for $S$ under $\varphi$: $N$ and $L$
are compact with $L \subseteq N$, $N \setminus L$ is a neighborhood of $S$ whose closure has
maximal invariant subset $S$, and $L$ is a positively invariant exit set in $N$. -/
def IsIndexPair (S N L : Set X) : Prop :=
  IsCompact N ∧ IsCompact L ∧ L ⊆ N ∧ N \ L ∈ nhdsSet S ∧
    φ.maximalInvariantSet (closure (N \ L)) = S ∧
    φ.IsPosInvariantIn L N ∧ φ.IsExitSet L N

theorem isIndexPair_def (S N L : Set X) :
    φ.IsIndexPair S N L =
      (IsCompact N ∧ IsCompact L ∧ L ⊆ N ∧ N \ L ∈ nhdsSet S ∧
        φ.maximalInvariantSet (closure (N \ L)) = S ∧
        φ.IsPosInvariantIn L N ∧ φ.IsExitSet L N) :=
  propext Iff.rfl

theorem isIndexPair_iff {φ : Flow ℝ X} {S N L : Set X} :
    φ.IsIndexPair S N L ↔
      IsCompact N ∧ IsCompact L ∧ L ⊆ N ∧ N \ L ∈ nhdsSet S ∧
        φ.maximalInvariantSet (closure (N \ L)) = S ∧
        φ.IsPosInvariantIn L N ∧ φ.IsExitSet L N := Iff.rfl

/-- On a Hausdorff space, if $(N, L)$ is an index pair for $S$, then $\overline{N \setminus L}$
is an isolating neighborhood for $S$. -/
theorem IsIndexPair.isIsolatingNeighborhood_closure_diff [T2Space X]
    {φ : Flow ℝ X} {S N L : Set X} (h : φ.IsIndexPair S N L) :
    φ.IsIsolatingNeighborhood (closure (N \ L)) := by
  rcases h with ⟨hNcpt, _, _, hnhds, hinv, _, _⟩
  refine ⟨hNcpt.of_isClosed_subset isClosed_closure
    (closure_minimal sdiff_subset hNcpt.isClosed), ?_⟩
  rw [hinv]
  exact (subset_interior_iff_mem_nhdsSet.mpr hnhds).trans (interior_mono subset_closure)

/-- On a Hausdorff space, any set admitting an index pair is an isolated invariant set. -/
theorem IsIndexPair.isIsolatedInvariantSet [T2Space X]
    {φ : Flow ℝ X} {S N L : Set X} (h : φ.IsIndexPair S N L) :
    φ.IsIsolatedInvariantSet S :=
  ⟨closure (N \ L), h.isIsolatingNeighborhood_closure_diff, h.2.2.2.2.1⟩

/-- A bundled Conley index pair $(N, L)$ for an invariant set $S$ of a flow $\varphi$. -/
structure IndexPair (S : Set X) where
  /-- The compact ambient neighborhood $N$. -/
  N : Set X
  /-- The compact exit set $L \subseteq N$. -/
  L : Set X
  /-- Compactness of $N$. -/
  isCompact_N : IsCompact N
  /-- Compactness of $L$. -/
  isCompact_L : IsCompact L
  /-- Inclusion $L \subseteq N$. -/
  subset : L ⊆ N
  /-- $N \setminus L$ is a neighborhood of $S$. -/
  mem_nhdsSet : N \ L ∈ nhdsSet S
  /-- The maximal invariant subset of $\overline{N \setminus L}$ is $S$. -/
  inv_eq : φ.maximalInvariantSet (closure (N \ L)) = S
  /-- $L$ is positively invariant in $N$. -/
  posInvariant : φ.IsPosInvariantIn L N
  /-- $L$ is an exit set for $N$. -/
  exitSet : φ.IsExitSet L N

/-- Every bundled `Flow.IndexPair` satisfies the predicate `Flow.IsIndexPair`. -/
theorem IndexPair.isIndexPair {φ : Flow ℝ X} {S : Set X} (P : φ.IndexPair S) :
    φ.IsIndexPair S P.N P.L :=
  ⟨P.isCompact_N, P.isCompact_L, P.subset, P.mem_nhdsSet, P.inv_eq, P.posInvariant, P.exitSet⟩

end IndexPair

/-! ### Homological Conley index -/

section ConleyHomology

variable {X : Type u} [TopologicalSpace X] {φ : Flow ℝ X} {S : Set X}

/-- The topological pair $(N, L)$ determined by an index pair $P = (N, L)$. -/
@[expose]
def IndexPair.toTopPair (P : φ.IndexPair S) : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of X) P.subset

theorem IndexPair.toTopPair_def (P : φ.IndexPair S) :
    P.toTopPair = TopPair.ofInclusion (X := TopCat.of X) P.subset := rfl

/-- The degree-$q$ homological Conley index $CH_q(P; R) = H_q(N, L; R)$ of an index pair $P$,
defined as the relative singular homology of the topological pair `P.toTopPair`. -/
@[expose]
noncomputable def IndexPair.conleyHomology (P : φ.IndexPair S)
    {C : Type v} [Category.{w} C] [CategoryTheory.Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (q : ℕ) : C :=
  P.toTopPair.singularHomology R q

theorem IndexPair.conleyHomology_def (P : φ.IndexPair S)
    {C : Type v} [Category.{w} C] [CategoryTheory.Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (q : ℕ) :
    P.conleyHomology R q = P.toTopPair.singularHomology R q := rfl

/-- A homotopy equivalence between the topological pairs underlying two index pairs induces an
isomorphism on their homological Conley indices in every degree.

This is a direct wrapper around topological pair homotopy invariance
(`TopPair.isIso_singularHomologyMap`), not Conley's theorem on independence of the choice of
index pair for a given isolated invariant set. -/
theorem IndexPair.isIso_singularHomologyMap_of_homotopyEquiv
    {Y : Type u} [TopologicalSpace Y] {ψ : Flow ℝ Y} {T : Set Y}
    {P : φ.IndexPair S} {P' : ψ.IndexPair T}
    {C : Type v} [Category.{w} C] [CategoryTheory.Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C]
    (f : P.toTopPair ⟶ P'.toTopPair) (f' : P'.toTopPair ⟶ P.toTopPair)
    (H : TopPair.Homotopy (f ≫ f') (𝟙 P.toTopPair))
    (H' : TopPair.Homotopy (f' ≫ f) (𝟙 P'.toTopPair))
    (R : C) (q : ℕ) :
    IsIso (P.toTopPair.singularHomologyMap f R q) :=
  TopPair.isIso_singularHomologyMap f f' H H' R q

end ConleyHomology

/-! ### Attractors, dual repellers, and connecting orbits -/

section AttractorRepeller

variable {X : Type u} [TopologicalSpace X] (φ : Flow ℝ X)

/-- A compact invariant subset $A \subseteq S$ is an attractor in $S$ (in Conley's uniform
neighborhood sense) if there is an open set $U \supseteq A$ such that $U \cap S$ is uniformly
attracted into every open neighborhood of $A$, and every point $x \in U \cap S$ has nonempty
$\omega$-limit set contained in $A$. -/
def IsAttractorIn (A S : Set X) : Prop :=
  A ⊆ S ∧ IsCompact A ∧ IsInvariant φ A ∧
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
      (∀ V : Set X, IsOpen V → A ⊆ V → ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ U ∩ S, φ t x ∈ V) ∧
      ∀ x ∈ U ∩ S, (φ.omegaLimitPt x).Nonempty ∧ φ.omegaLimitPt x ⊆ A

theorem isAttractorIn_def (A S : Set X) :
    φ.IsAttractorIn A S =
      (A ⊆ S ∧ IsCompact A ∧ IsInvariant φ A ∧
        ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
          (∀ V : Set X, IsOpen V → A ⊆ V → ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ U ∩ S, φ t x ∈ V) ∧
          ∀ x ∈ U ∩ S, (φ.omegaLimitPt x).Nonempty ∧ φ.omegaLimitPt x ⊆ A) :=
  propext Iff.rfl

theorem isAttractorIn_iff {φ : Flow ℝ X} {A S : Set X} :
    φ.IsAttractorIn A S ↔
      A ⊆ S ∧ IsCompact A ∧ IsInvariant φ A ∧
        ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
          (∀ V : Set X, IsOpen V → A ⊆ V → ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ U ∩ S, φ t x ∈ V) ∧
          ∀ x ∈ U ∩ S, (φ.omegaLimitPt x).Nonempty ∧ φ.omegaLimitPt x ⊆ A := Iff.rfl

theorem IsAttractorIn.subset {φ : Flow ℝ X} {A S : Set X} (hA : φ.IsAttractorIn A S) :
    A ⊆ S :=
  hA.1

theorem IsAttractorIn.isCompact {φ : Flow ℝ X} {A S : Set X} (hA : φ.IsAttractorIn A S) :
    IsCompact A :=
  hA.2.1

theorem IsAttractorIn.isInvariant {φ : Flow ℝ X} {A S : Set X} (hA : φ.IsAttractorIn A S) :
    IsInvariant φ A :=
  hA.2.2.1

/-- The dual repeller $A^* = \{x \in S \mid \omega_\varphi(x) \cap A = \emptyset\}$ of a subset
$A$ inside $S$. -/
def dualRepeller (A S : Set X) : Set X :=
  {x ∈ S | Disjoint (φ.omegaLimitPt x) A}

theorem dualRepeller_def (A S : Set X) :
    φ.dualRepeller A S = {x ∈ S | Disjoint (φ.omegaLimitPt x) A} := by
  ext x; rfl

@[simp, grind =]
theorem mem_dualRepeller_iff {φ : Flow ℝ X} {A S : Set X} {x : X} :
    x ∈ φ.dualRepeller A S ↔ x ∈ S ∧ Disjoint (φ.omegaLimitPt x) A := Iff.rfl

/-- The dual repeller of $A$ in $S$ is contained in $S$. -/
theorem dualRepeller_subset (A S : Set X) : φ.dualRepeller A S ⊆ S :=
  fun _ hx ↦ hx.1

/-- An attractor $A$ in $S$ is disjoint from its dual repeller $A^*$. -/
theorem disjoint_dualRepeller {A S : Set X} (hA : φ.IsAttractorIn A S) :
    Disjoint A (φ.dualRepeller A S) := by
  rcases hA with ⟨hAS, _, _, U, _, hAU, _, hU⟩
  rw [disjoint_left]
  intro x hxA hxR
  obtain ⟨⟨y, hy⟩, hsub⟩ := hU x ⟨hAU hxA, hAS hxA⟩
  exact disjoint_left.mp hxR.2 hy (hsub hy)

/-- If $S$ is $\varphi$-invariant, then the dual repeller of $A$ in $S$ is $\varphi$-invariant. -/
theorem isInvariant_dualRepeller {S : Set X} (hS : IsInvariant φ S) (A : Set X) :
    IsInvariant φ (φ.dualRepeller A S) := by
  intro t x hx
  rw [mem_dualRepeller_iff] at hx ⊢
  exact ⟨hS t hx.1, by simpa only [omegaLimitPt_apply] using hx.2⟩

/-- If $A$ is an attractor in a compact invariant set $S$, then its dual repeller is compact. -/
theorem isCompact_dualRepeller {A S : Set X} (hA : φ.IsAttractorIn A S)
    (hSinv : IsInvariant φ S) (hScpt : IsCompact S) :
    IsCompact (φ.dualRepeller A S) := by
  rcases hA with ⟨_, _, _, U, hUopen, hAU, _, hU⟩
  have heq : φ.dualRepeller A S = S ∩ ⋂ t : ℝ, (φ t) ⁻¹' Uᶜ := by
    ext x
    simp only [mem_dualRepeller_iff, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
    refine and_congr_right fun hxS ↦ ⟨fun hdisj t htU ↦ ?_, fun hnotU ↦ ?_⟩
    · obtain ⟨⟨y, hy⟩, hsub⟩ := hU (φ t x) ⟨htU, hSinv t hxS⟩
      rw [omegaLimitPt_apply] at hy hsub
      exact disjoint_left.mp hdisj hy (hsub hy)
    · rw [disjoint_left]
      intro y hyω hyA
      rw [mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently] at hyω
      obtain ⟨t, htU⟩ := (hyω U (hUopen.mem_nhds (hAU hyA))).exists
      exact hnotU t htU
  rw [heq]
  exact hScpt.inter_right
    (isClosed_iInter fun t ↦
      hUopen.isClosed_compl.preimage (φ.continuous continuous_const continuous_id))

/-- The set of connecting orbits from $S_1$ to $S_2$ inside $N$, consisting of points in
$\mathrm{Inv}(N, \varphi) \setminus (S_1 \cup S_2)$ with $\alpha$-limit set in $S_1$ and
$\omega$-limit set in $S_2$.

This definition is intended for compact $N$, where $\mathrm{Inv}(N, \varphi)$ is compact and
every orbit in $\mathrm{Inv}(N, \varphi)$ has nonempty $\alpha$- and $\omega$-limit sets; for
non-compact $N$, an escaping orbit with an empty limit set satisfies the corresponding inclusion
vacuously. -/
def connectingSet (S₁ S₂ N : Set X) : Set X :=
  {x ∈ φ.maximalInvariantSet N \ (S₁ ∪ S₂) |
    φ.alphaLimitPt x ⊆ S₁ ∧ φ.omegaLimitPt x ⊆ S₂}

theorem connectingSet_def (S₁ S₂ N : Set X) :
    φ.connectingSet S₁ S₂ N =
      {x ∈ φ.maximalInvariantSet N \ (S₁ ∪ S₂) |
        φ.alphaLimitPt x ⊆ S₁ ∧ φ.omegaLimitPt x ⊆ S₂} := by
  ext x; rfl

@[simp, grind =]
theorem mem_connectingSet_iff {φ : Flow ℝ X} {S₁ S₂ N : Set X} {x : X} :
    x ∈ φ.connectingSet S₁ S₂ N ↔
      x ∈ φ.maximalInvariantSet N \ (S₁ ∪ S₂) ∧
        φ.alphaLimitPt x ⊆ S₁ ∧ φ.omegaLimitPt x ⊆ S₂ := Iff.rfl

/-- Every connecting orbit inside $N$ lies in $\mathrm{Inv}(N, \varphi)$. -/
theorem connectingSet_subset (S₁ S₂ N : Set X) :
    φ.connectingSet S₁ S₂ N ⊆ φ.maximalInvariantSet N :=
  fun _ hx ↦ hx.1.1

/-- If $S_1$ and $S_2$ are $\varphi$-invariant, then the connecting set from $S_1$ to $S_2$ inside
$N$ is $\varphi$-invariant. -/
theorem isInvariant_connectingSet {S₁ S₂ : Set X} (hS₁ : IsInvariant φ S₁)
    (hS₂ : IsInvariant φ S₂) (N : Set X) :
    IsInvariant φ (φ.connectingSet S₁ S₂ N) := by
  intro t x hx
  rw [mem_connectingSet_iff] at hx ⊢
  refine ⟨⟨φ.isInvariant_maximalInvariantSet N t hx.1.1, ?_⟩, ?_, ?_⟩
  · rintro (h1 | h2)
    · exact hx.1.2 (Or.inl ((hS₁.flow_apply_mem_iff t).mp h1))
    · exact hx.1.2 (Or.inr ((hS₂.flow_apply_mem_iff t).mp h2))
  · simpa only [alphaLimitPt_apply] using hx.2.1
  · simpa only [omegaLimitPt_apply] using hx.2.2

/-- Reversing time swaps the source and target of the connecting set. -/
theorem connectingSet_reverse (S₁ S₂ N : Set X) :
    φ.reverse.connectingSet S₁ S₂ N = φ.connectingSet S₂ S₁ N := by
  ext x
  simp only [mem_connectingSet_iff, maximalInvariantSet_reverse, alphaLimitPt_reverse,
    omegaLimitPt_reverse, union_comm, and_comm]

end AttractorRepeller

/-! ### Concrete witnesses on linear flows on $\mathbb{R}$ -/

section Witnesses

private lemma mem_Icc_neg_one_one_iff {y : ℝ} :
    y ∈ Set.Icc (-1 : ℝ) 1 ↔ |y| ≤ 1 :=
  abs_le.symm

/-- For the linear expanding flow `Flow.expScalingFlow` ($t, x \mapsto e^t x$) on $\mathbb{R}$,
the maximal invariant subset of $[-1, 1]$ is $\{0\}$. -/
theorem maximalInvariantSet_expScalingFlow_Icc :
    expScalingFlow.maximalInvariantSet (Set.Icc (-1 : ℝ) 1) = ({0} : Set ℝ) := by
  ext x
  simp only [mem_maximalInvariantSet_iff, expScalingFlow_apply, mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    have hxpos : 0 < |x| := abs_pos.mpr hx
    set t : ℝ := 2 / |x|
    have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hbound : |Real.exp t * x| ≤ 1 := mem_Icc_neg_one_one_iff.mp (h t)
    rw [abs_mul, abs_of_pos (Real.exp_pos t)] at hbound
    have hgt : 1 < Real.exp t * |x| := by
      have h1 : (1 + t) * |x| ≤ Real.exp t * |x| := mul_le_mul_of_nonneg_right hexp hxpos.le
      have h2 : (1 + t) * |x| = |x| + 2 := by
        dsimp only [t]
        field_simp [hxpos.ne']
      linarith
    linarith
  · rintro rfl t; simp

/-- $[-1, 1]$ is an isolating neighborhood for the linear contracting flow
`Flow.expScalingFlow.reverse` ($t, x \mapsto e^{-t} x$). -/
theorem isIsolatingNeighborhood_expScalingFlow_reverse_Icc :
    expScalingFlow.reverse.IsIsolatingNeighborhood (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨isCompact_Icc, ?_⟩
  rw [maximalInvariantSet_reverse, maximalInvariantSet_expScalingFlow_Icc, interior_Icc]
  simp only [singleton_subset_iff, mem_Ioo]
  norm_num

/-- $\{0\}$ is an isolated invariant set for the linear contracting flow
`Flow.expScalingFlow.reverse`. -/
theorem isIsolatedInvariantSet_expScalingFlow_reverse_zero :
    expScalingFlow.reverse.IsIsolatedInvariantSet ({0} : Set ℝ) :=
  ⟨Set.Icc (-1 : ℝ) 1, isIsolatingNeighborhood_expScalingFlow_reverse_Icc, by
    rw [maximalInvariantSet_reverse, maximalInvariantSet_expScalingFlow_Icc]⟩

/-- For the linear contracting flow $t, x \mapsto e^{-t} x$, the pair $([-1, 1], \emptyset)$ is
a Conley index pair for the attracting equilibrium $\{0\}$. -/
@[expose]
def contractingZeroIndexPair : expScalingFlow.reverse.IndexPair ({0} : Set ℝ) where
  N := Set.Icc (-1 : ℝ) 1
  L := ∅
  isCompact_N := isCompact_Icc
  isCompact_L := isCompact_empty
  subset := empty_subset _
  mem_nhdsSet := by
    rw [sdiff_empty, nhdsSet_singleton]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  inv_eq := by
    rw [sdiff_empty, isClosed_Icc.closure_eq, maximalInvariantSet_reverse,
      maximalInvariantSet_expScalingFlow_Icc]
  posInvariant := expScalingFlow.reverse.isPosInvariantIn_empty _
  exitSet := by
    refine expScalingFlow.reverse.isExitSet_empty_of_posInvariant fun x hx t ht ↦ ?_
    rw [reverse_apply, expScalingFlow_apply, mem_Icc_neg_one_one_iff, abs_mul,
      abs_of_pos (Real.exp_pos (-t))]
    have hx' : |x| ≤ 1 := mem_Icc_neg_one_one_iff.mp hx
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    nlinarith [abs_nonneg x, Real.exp_pos (-t)]

theorem isIndexPair_expScalingFlow_reverse_zero :
    expScalingFlow.reverse.IsIndexPair ({0} : Set ℝ) (Set.Icc (-1 : ℝ) 1) ∅ :=
  contractingZeroIndexPair.isIndexPair

/-- $[-1, 1]$ is an isolating neighborhood for the linear expanding flow `Flow.expScalingFlow`. -/
theorem isIsolatingNeighborhood_expScalingFlow_Icc :
    expScalingFlow.IsIsolatingNeighborhood (Set.Icc (-1 : ℝ) 1) :=
  (expScalingFlow.isIsolatingNeighborhood_reverse_iff _).mp
    isIsolatingNeighborhood_expScalingFlow_reverse_Icc

/-- $\{0\}$ is an isolated invariant set for the linear expanding flow `Flow.expScalingFlow`. -/
theorem isIsolatedInvariantSet_expScalingFlow_zero :
    expScalingFlow.IsIsolatedInvariantSet ({0} : Set ℝ) :=
  (expScalingFlow.isIsolatedInvariantSet_reverse_iff _).mp
    isIsolatedInvariantSet_expScalingFlow_reverse_zero

private lemma Icc_diff_endpoints :
    Set.Icc (-1 : ℝ) 1 \ ({-1, 1} : Set ℝ) = Set.Ioo (-1 : ℝ) 1 := by
  ext x
  simp only [Set.mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff, mem_Ioo, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne1, hne2⟩
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.le, h2.le⟩, ne_of_gt h1, ne_of_lt h2⟩

/-- For the linear expanding flow $t, x \mapsto e^t x$, the pair $([-1, 1], \{-1, 1\})$ is a
Conley index pair for the repelling equilibrium $\{0\}$. -/
@[expose]
def expandingZeroIndexPair : expScalingFlow.IndexPair ({0} : Set ℝ) where
  N := Set.Icc (-1 : ℝ) 1
  L := {-1, 1}
  isCompact_N := isCompact_Icc
  isCompact_L := isCompact_singleton.union isCompact_singleton
  subset := by
    intro x hx
    rcases hx with rfl | rfl <;> simp
  mem_nhdsSet := by
    rw [Icc_diff_endpoints, nhdsSet_singleton]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  inv_eq := by
    rw [Icc_diff_endpoints, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
      maximalInvariantSet_expScalingFlow_Icc]
  posInvariant := by
    intro x hx t ht hstay
    have hxabs : |x| = 1 := by
      rcases hx with rfl | rfl <;> norm_num
    have hle : |Real.exp t * x| ≤ 1 := by
      simpa only [expScalingFlow_apply] using mem_Icc_neg_one_one_iff.mp (hstay t ⟨ht, le_rfl⟩)
    rw [abs_mul, abs_of_pos (Real.exp_pos t), hxabs, mul_one] at hle
    have hteq : t = 0 := le_antisymm (Real.exp_le_one_iff.mp hle) ht
    simpa [hteq] using hx
  exitSet := by
    intro x hx t ht hnot
    have hxle : |x| ≤ 1 := mem_Icc_neg_one_one_iff.mp hx
    have hgt : 1 < Real.exp t * |x| := by
      have hnot' : ¬ |Real.exp t * x| ≤ 1 := by
        simpa only [expScalingFlow_apply, mem_Icc_neg_one_one_iff] using hnot
      rw [abs_mul, abs_of_pos (Real.exp_pos t)] at hnot'
      linarith
    have hxpos : 0 < |x| := by
      by_contra h
      have hx0 : |x| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg x)
      rw [hx0, mul_zero] at hgt
      linarith
    refine ⟨-Real.log |x|, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact neg_nonneg.mpr (Real.log_nonpos hxpos.le hxle)
    · have hexp_lt : Real.exp (-Real.log |x|) < Real.exp t := by
        rw [Real.exp_neg, Real.exp_log hxpos]
        exact (inv_lt_iff_one_lt_mul₀ hxpos).mpr (by linarith)
      exact (Real.exp_lt_exp.mp hexp_lt).le
    · have habs : |Real.exp (-Real.log |x|) * x| = 1 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, Real.exp_log hxpos,
          inv_mul_cancel₀ hxpos.ne']
      rw [expScalingFlow_apply, mem_insert_iff, mem_singleton_iff]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · intro u hu
      rw [expScalingFlow_apply, mem_Icc_neg_one_one_iff, abs_mul, abs_of_pos (Real.exp_pos u)]
      have h1 : Real.exp u ≤ Real.exp (-Real.log |x|) := Real.exp_le_exp.mpr hu.2
      calc
        Real.exp u * |x| ≤ Real.exp (-Real.log |x|) * |x| :=
          mul_le_mul_of_nonneg_right h1 hxpos.le
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hxpos, inv_mul_cancel₀ hxpos.ne']

theorem isIndexPair_expScalingFlow_zero :
    expScalingFlow.IsIndexPair ({0} : Set ℝ) (Set.Icc (-1 : ℝ) 1) {-1, 1} :=
  expandingZeroIndexPair.isIndexPair

/-- Negative witness: $\emptyset$ is not an exit set of $[-1, 1]$ for the linear expanding flow
`Flow.expScalingFlow`. -/
theorem not_isExitSet_expScalingFlow_empty_Icc :
    ¬ expScalingFlow.IsExitSet ∅ (Set.Icc (-1 : ℝ) 1) := by
  intro hexit
  have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hnot : expScalingFlow (1 : ℝ) (1 : ℝ) ∉ Set.Icc (-1 : ℝ) 1 := by
    rw [expScalingFlow_apply, mul_one, mem_Icc_neg_one_one_iff, abs_of_pos (Real.exp_pos 1)]
    have hgt : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    linarith
  obtain ⟨_, _, hmem, _⟩ := hexit 1 h1mem 1 one_pos hnot
  exact hmem

/-- Positive witness: $\{0\}$ is a Conley attractor in $\mathbb{R}$ for the linear contracting flow
`Flow.expScalingFlow.reverse` with attracting neighborhood $(-1, 1)$. -/
theorem isAttractorIn_expScalingFlow_reverse_zero :
    expScalingFlow.reverse.IsAttractorIn ({0} : Set ℝ) Set.univ := by
  refine ⟨subset_univ _, isCompact_singleton, ?_, Set.Ioo (-1 : ℝ) 1, isOpen_Ioo, ?_, ?_, ?_⟩
  · intro t x hx
    simp only [mem_singleton_iff] at hx ⊢
    simp [hx]
  · intro x hx
    simp only [mem_singleton_iff] at hx
    subst hx
    norm_num
  · intro V hVopen h0V
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen 0 (h0V rfl)
    refine ⟨max 0 (-Real.log (ε / 2)), fun t ht x hx ↦ hball ?_⟩
    have htlog : -Real.log (ε / 2) ≤ t := le_trans (le_max_right _ _) ht
    have hxabs : |x| < 1 := abs_lt.mpr hx.1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, reverse_apply, expScalingFlow_apply,
      abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hexp : Real.exp (-t) ≤ ε / 2 := by
      calc
        Real.exp (-t) ≤ Real.exp (Real.log (ε / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = ε / 2 := Real.exp_log (half_pos hε)
    calc
      Real.exp (-t) * |x| ≤ Real.exp (-t) * 1 :=
        mul_le_mul_of_nonneg_left hxabs.le (Real.exp_pos _).le
      _ = Real.exp (-t) := mul_one _
      _ ≤ ε / 2 := hexp
      _ < ε := half_lt_self hε
  · intro x _
    have htend :
        Filter.Tendsto (fun t : ℝ ↦ expScalingFlow.reverse t x) Filter.atTop (nhds (0 : ℝ)) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) * x) Filter.atTop (nhds (0 * x)) :=
        (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).mul_const x
      simpa only [zero_mul, reverse_apply, expScalingFlow_apply] using h0
    have h0mem : (0 : ℝ) ∈ expScalingFlow.reverse.omegaLimitPt x := by
      rw [mem_omegaLimitPt_iff_mapClusterPt]
      exact htend.mapClusterPt
    refine ⟨⟨0, h0mem⟩, fun y hy ↦ ?_⟩
    rw [mem_omegaLimitPt_iff_mapClusterPt] at hy
    rw [mem_singleton_iff]
    exact eq_of_nhds_neBot (Filter.NeBot.mono hy (inf_le_inf_left (nhds y) htend))

/-- The homoclinic translation flow on the one-point compactification `OnePoint ℝ` ($\cong S^1$),
sending finite points `x ↦ x + t` and fixing `OnePoint.infty`. Every orbit has $\omega$-limit set
`{OnePoint.infty}`, yet `{OnePoint.infty}` is not Lyapunov stable and hence not a Conley
attractor. -/
def onePointTranslationFlow : Flow ℝ (OnePoint ℝ) where
  toFun t x := OnePoint.map (fun r : ℝ ↦ r + t) x
  cont' := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    cases x₀ with
    | infty =>
      rw [ContinuousAt]
      intro V hV
      obtain ⟨W, hWsub, hWopen, hWinft⟩ := mem_nhds_iff.mp hV
      have hK : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' W)ᶜ :=
        (OnePoint.isOpen_iff_of_mem hWinft).mp hWopen |>.2
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      let M : ℝ := max R 0 + |t₀| + 2
      let U₁ : Set ℝ := Set.Ioo (t₀ - 1) (t₀ + 1)
      let U₂ : Set (OnePoint ℝ) := (((↑) : ℝ → OnePoint ℝ) '' Set.Icc (-M) M)ᶜ
      have hU₁ : U₁ ∈ nhds t₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      have hU₂ : U₂ ∈ nhds (OnePoint.infty : OnePoint ℝ) :=
        (OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_Icc, isCompact_Icc⟩).mem_nhds
          (OnePoint.infty_notMem_image_coe)
      rw [Filter.mem_map]
      filter_upwards [prod_mem_nhds hU₁ hU₂] with ⟨t, x⟩ ⟨ht, hx⟩
      apply hWsub
      cases x with
      | infty => simpa [OnePoint.map_infty] using hWinft
      | coe r =>
        dsimp only [Function.uncurry]
        rw [OnePoint.map_some]
        by_contra hnot
        have hdist : |r + t| ≤ R := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hR hnot
        have hrnot : r ∉ Set.Icc (-M) M := fun hr ↦ hx ⟨r, hr, rfl⟩
        have htabs : |t| ≤ |t₀| + 1 := by
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2, neg_abs_le t₀, le_abs_self t₀]
        have hrabs : M < |r| := by
          by_contra hle
          exact hrnot (abs_le.mp (not_lt.mp hle))
        have htri : |r| - |t| ≤ |r + t| := by
          have := abs_sub_abs_le_abs_sub r (-t)
          simpa [sub_neg_eq_add, abs_neg] using this
        have hRle : R ≤ max R 0 := le_max_left _ _
        linarith [show M = max R 0 + |t₀| + 2 from rfl]
    | coe r₀ =>
      rw [ContinuousAt]
      intro V hV
      have hV' : (fun p : ℝ × ℝ ↦ ((p.2 + p.1 : ℝ) : OnePoint ℝ)) ⁻¹' V ∈ nhds (t₀, r₀) :=
        (OnePoint.continuous_coe.comp (continuous_snd.add continuous_fst)).continuousAt hV
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hV'
      rcases hV' with ⟨U₁, hU₁, W, hW, hUW⟩
      have hW' : ((↑) : ℝ → OnePoint ℝ) '' W ∈ nhds (r₀ : OnePoint ℝ) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hW
      rw [Filter.mem_map]
      filter_upwards [prod_mem_nhds hU₁ hW'] with ⟨t, x⟩ ⟨ht, r, hr, hrp⟩
      dsimp only at hrp
      change OnePoint.map (fun r : ℝ ↦ r + t) x ∈ V
      rw [← hrp, OnePoint.map_some]
      exact hUW (show (t, r) ∈ U₁ ×ˢ W from ⟨ht, hr⟩)
  map_add' t s x := by
    cases x with
    | infty => simp [OnePoint.map_infty]
    | coe r =>
      simp only [OnePoint.map_some, OnePoint.coe_eq_coe]
      ring
  map_zero' x := by
    cases x with
    | infty => simp [OnePoint.map_infty]
    | coe r => simp [OnePoint.map_some]

/-- Evaluation of `Flow.onePointTranslationFlow` at a finite point `r : ℝ`. -/
@[simp]
theorem onePointTranslationFlow_coe (t r : ℝ) :
    onePointTranslationFlow t (r : OnePoint ℝ) = ((r + t : ℝ) : OnePoint ℝ) := by
  exact OnePoint.map_some (fun x : ℝ ↦ x + t) r

/-- Evaluation of `Flow.onePointTranslationFlow` at `OnePoint.infty`. -/
@[simp]
theorem onePointTranslationFlow_infty (t : ℝ) :
    onePointTranslationFlow t (OnePoint.infty : OnePoint ℝ) = (OnePoint.infty : OnePoint ℝ) := by
  exact OnePoint.map_infty (fun x : ℝ ↦ x + t)

/-- Negative witness (homoclinic circle): under `Flow.onePointTranslationFlow` on `OnePoint ℝ`,
every orbit converges to `OnePoint.infty`, yet `{OnePoint.infty}` fails uniform neighborhood
attraction and is therefore not a Conley attractor in `Set.univ`. -/
theorem not_isAttractorIn_onePointTranslationFlow_infty :
    ¬ onePointTranslationFlow.IsAttractorIn
        ({(OnePoint.infty : OnePoint ℝ)} : Set (OnePoint ℝ)) Set.univ := by
  rintro ⟨_, _, _, U, hUopen, hAU, hUnif, _⟩
  have hK : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' U)ᶜ :=
    (OnePoint.isOpen_iff_of_mem (hAU rfl)).mp hUopen |>.2
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let V : Set (OnePoint ℝ) := {((0 : ℝ) : OnePoint ℝ)}ᶜ
  have hVopen : IsOpen V := isClosed_singleton.isOpen_compl
  have hAV : ({(OnePoint.infty : OnePoint ℝ)} : Set (OnePoint ℝ)) ⊆ V := by
    intro x hx
    simp only [mem_singleton_iff] at hx
    subst hx
    simp [V, OnePoint.infty_ne_coe]
  obtain ⟨T, hT⟩ := hUnif V hVopen hAV
  let t : ℝ := max T (max R 0 + 1)
  have htT : T ≤ t := le_max_left _ _
  have htmU : ((-t : ℝ) : OnePoint ℝ) ∈ U := by
    by_contra hnot
    have hdist : |-t| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hR hnot
    have htge : max R 0 + 1 ≤ t := le_max_right _ _
    have hRle : R ≤ max R 0 := le_max_left _ _
    have htpos : 0 < t := by linarith [le_max_right R 0]
    rw [abs_neg, abs_of_pos htpos] at hdist
    linarith
  have hmemV : onePointTranslationFlow t ((-t : ℝ) : OnePoint ℝ) ∈ V :=
    hT t htT _ ⟨htmU, trivial⟩
  rw [onePointTranslationFlow_coe, neg_add_cancel] at hmemV
  exact hmemV rfl

end Witnesses

end Flow
