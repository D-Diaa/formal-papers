/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Homotopy.RelativeTopologicalComplexity
public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Topology.MetricSpace.GeodesicPath

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Topology.LocallyClosed

/-!
# Locally Compact Partitions, Motion-Planning Partitions, and Geodesic Complexity

This module develops locally compact partitions, Farber's partition-based topological complexity,
Recio-Mitter's geodesic complexity, Euclidean neighborhood retract comparison with open-cover
topological complexity, similarity and isometry invariance, Arzelà--Ascoli unique-geodesic
continuity, and benchmarks on normed spaces and `AddCircle 1`. Note that the ENR assumption in
`topologicalComplexity X ≤ geodesicComplexity X` and `[LocallyCompactSpace E]` assumption in
`geodesicComplexity_eq_zero_of_locallyCompact_normedSpace` are both sharp (the Hawaiian earring
has `GC ≤ 2` and `TC = ⊤`, while non-locally-compact normed additive groups have `GC = ⊤`).
All results are proved under standard Lean axioms.

## Main definitions

- `Topology.LocallyCompactPartition` (`ofIsOpenCover`, `single`, `pad`, `mapHomeomorph`).
- `Topology.IsMotionPlanningRule`, `Topology.HasMotionPlanningRule`,
  `Topology.MotionPlanningPartition`, `Topology.partitionTopologicalComplexityCount`,
  `Topology.partitionTopologicalComplexity`.
- `Topology.IsGeodesicMotionPlanningRule`, `Topology.HasGeodesicMotionPlanningRule`,
  `Topology.GeodesicMotionPlanningPartition`, `Topology.geodesicComplexityCount`,
  `Topology.geodesicComplexity`.
- `Topology.IsEuclideanNeighborhoodRetract` (`prod`, `of_finiteDimensional`, `circle`,
  `addCircle`).

## Main results

- `Topology.isLocallyClosed_of_locallyCompactSpace`,
  `Topology.locallyCompactSpace_iff_isLocallyClosed`,
  `Topology.locallyCompactSpace_iff_isClosed_closure_sdiff`,
  `Topology.isOpen_of_dense_of_locallyCompactSpace`.
- `Topology.hasMotionPlanningRule_iff_hasStrictSectionOn`,
  `Topology.partitionTopologicalComplexity_le_topologicalComplexity`,
  `Topology.partitionTopologicalComplexity_le_geodesicComplexity`,
  `Topology.topologicalComplexity_eq_zero_of_geodesicComplexity_eq_zero`.
- `Topology.topologicalComplexity_le_partitionTopologicalComplexity`,
  `Topology.partitionTopologicalComplexity_eq_topologicalComplexity`,
  `Topology.topologicalComplexity_le_geodesicComplexity`.
- `Topology.geodesicComplexityCount_eq_of_dist_eq_mul`,
  `Topology.geodesicComplexity_eq_of_dist_eq_mul`, `IsometryEquiv.geodesicComplexityCount_eq`,
  `IsometryEquiv.geodesicComplexity_eq`, `Topology.continuousAt_of_unique_geodesic`.
- `Topology.geodesicComplexity_eq_zero_of_locallyCompact_normedSpace`,
  `Topology.geodesicComplexity_real`,
  `Topology.geodesicComplexity_eq_top_of_not_locallyCompactSpace`,
  `Topology.geodesicComplexity_unitAddCircle`.

## References

- Michael Farber, *Instabilities of robot motion*, Topology and its Applications 140 (2004),
  245–266, `doi:10.1016/j.topol.2003.07.011`.
- Michael Farber, *Invitation to Topological Robotics*, European Mathematical Society, Zürich,
  2008, `doi:10.4171/054`.
- David Recio-Mitter, *Geodesic complexity of motion planning*, Journal of Applied and
  Computational Topology 5 (2021), 141–178, `doi:10.1007/s41468-020-00064-w`.
- Dmitri Burago, Yuri Burago, and Sergei Ivanov, *A Course in Metric Geometry*, Graduate Studies
  in Mathematics 33, American Mathematical Society, Providence, RI, 2001,
  `doi:10.1090/gsm/033`.
- Albrecht Dold, *Lectures on Algebraic Topology*, Classics in Mathematics, Springer-Verlag,
  Berlin, 1995, `doi:10.1007/978-3-642-67821-9`.
-/

public section

open Set ContinuousMap TopologicalSpace Topology Filter Metric TauCeti
open scoped unitInterval Function BoundedContinuousFunction

namespace Topology

/-! ### 1. Locally Closed and Locally Compact Subspace Criteria -/

section LocallyCompactSubspaces

/-- In a Hausdorff space, every locally compact subspace is locally closed. -/
theorem isLocallyClosed_of_locallyCompactSpace {α : Type*} [TopologicalSpace α] [T2Space α]
    {s : Set α} (hlc : LocallyCompactSpace s) : IsLocallyClosed s := by
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro x hx
  obtain ⟨N, hN_nhds, -, hN_comp⟩ := hlc.local_compact_nhds ⟨x, hx⟩ univ univ_mem
  rw [nhds_subtype, mem_comap] at hN_nhds
  obtain ⟨W, hW_nhds, hWN⟩ := hN_nhds
  obtain ⟨U, hUW, hU_open, hxU⟩ := mem_nhds_iff.mp hW_nhds
  refine ⟨U, hU_open.mem_nhds hxU, Subtype.val '' N,
    (hN_comp.image continuous_subtype_val).isClosed, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyU, hys⟩; exact ⟨hyU, ⟨y, hys⟩, hWN (hUW hyU), rfl⟩
  · rintro y ⟨hyU, ⟨z, hz⟩, -, rfl⟩; exact ⟨hyU, hz⟩

/-- In a locally compact Hausdorff space, a subspace is locally compact iff it is locally closed. -/
theorem locallyCompactSpace_iff_isLocallyClosed {α : Type*} [TopologicalSpace α] [T2Space α]
    [LocallyCompactSpace α] {s : Set α} : LocallyCompactSpace s ↔ IsLocallyClosed s :=
  ⟨isLocallyClosed_of_locallyCompactSpace, IsLocallyClosed.locallyCompactSpace⟩

/-- In a locally compact Hausdorff space, `s` is locally compact iff `closure s \ s` is closed. -/
theorem locallyCompactSpace_iff_isClosed_closure_sdiff {α : Type*} [TopologicalSpace α] [T2Space α]
    [LocallyCompactSpace α] {s : Set α} :
    LocallyCompactSpace s ↔ IsClosed (closure s \ s) := by
  rw [locallyCompactSpace_iff_isLocallyClosed, isLocallyClosed_iff_isOpen_coborder, coborder,
    isOpen_compl_iff]

/-- In a Hausdorff space, every dense locally compact subspace is open. -/
theorem isOpen_of_dense_of_locallyCompactSpace {α : Type*} [TopologicalSpace α] [T2Space α]
    {s : Set α} (hd : Dense s) (hlc : LocallyCompactSpace s) :
    IsOpen s := by
  have hopen : IsOpen (coborder s) := (isLocallyClosed_of_locallyCompactSpace hlc).isOpen_coborder
  have hEq : coborder s = s := by simpa [hd.closure_eq] using coborder_inter_closure (s := s)
  exact hEq ▸ hopen

end LocallyCompactSubspaces

/-! ### 2. Locally Compact Partitions and Farber Partition Topological Complexity -/

/-- A finite *locally compact partition* of `α` of size `n`. -/
@[ext]
structure LocallyCompactPartition (α : Type*) [TopologicalSpace α] (n : ℕ) where
  /-- Subsets forming the partition. -/
  sets : Fin n → Set α
  /-- Distinct sets in the partition are disjoint. -/
  pairwiseDisjoint : Pairwise (Disjoint on sets)
  /-- The union of all partition pieces equals `Set.univ`. -/
  iUnion_eq : ⋃ i, sets i = Set.univ
  /-- Each piece carries a locally compact subspace topology. -/
  locallyCompact : ∀ i, LocallyCompactSpace (sets i)

namespace LocallyCompactPartition

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- Each point belongs to at most one piece of a `LocallyCompactPartition`. -/
theorem mem_sets_unique {n : ℕ} (P : LocallyCompactPartition α n) {x : α} {i j : Fin n}
    (hi : x ∈ P.sets i) (hj : x ∈ P.sets j) : i = j := by
  by_contra hne; exact Set.disjoint_left.mp (P.pairwiseDisjoint hne) hi hj

/-- Every point belongs to some piece of a `LocallyCompactPartition`. -/
theorem exists_mem_sets {n : ℕ} (P : LocallyCompactPartition α n) (x : α) :
    ∃ i : Fin n, x ∈ P.sets i := mem_iUnion.mp (P.iUnion_eq.symm ▸ mem_univ x)

/-- Greedy locally closed differencing of a finite open cover `U : Fin n → Opens α` covering `α`. -/
@[expose]
def ofIsOpenCover [LocallyCompactSpace α] {n : ℕ} (U : Fin n → Opens α)
    (hU : ⋃ i, (U i : Set α) = Set.univ) : LocallyCompactPartition α n where
  sets i := (U i : Set α) \ ⋃ j : {j : Fin n // j < i}, (U j : Set α)
  pairwiseDisjoint := by
    have hlt : ∀ {i j : Fin n}, i < j →
        Disjoint ((U i : Set α) \ ⋃ k : {k : Fin n // k < i}, (U k : Set α))
          ((U j : Set α) \ ⋃ k : {k : Fin n // k < j}, (U k : Set α)) := fun hij ↦
      disjoint_left.mpr fun _ hxi hxj ↦ hxj.2 (mem_iUnion.mpr ⟨⟨_, hij⟩, hxi.1⟩)
    intro i j hne; rcases lt_or_gt_of_ne hne with hij | hji
    · exact hlt hij
    · exact (hlt hji).symm
  iUnion_eq := by
    classical
    refine eq_univ_of_forall fun x ↦ ?_
    have hne : (Finset.univ.filter fun i : Fin n ↦ x ∈ (U i : Set α)).Nonempty := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hU.symm ▸ mem_univ x)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := (Finset.univ.filter fun i : Fin n ↦ x ∈ (U i : Set α)).min' hne
    refine mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun hx ↦ ?_⟩
    obtain ⟨⟨j, hj_lt⟩, hxj⟩ := mem_iUnion.mp hx
    exact hj_lt.not_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
  locallyCompact i := by
    have hopen : IsOpen (⋃ j : {j : Fin n // j < i}, (U j.1 : Set α)) :=
      isOpen_iUnion fun j ↦ (U j.1).isOpen
    exact ((U i).isOpen.isLocallyClosed.inter
      hopen.isClosed_compl.isLocallyClosed).locallyCompactSpace

@[simp, grind =]
theorem ofIsOpenCover_sets [LocallyCompactSpace α] {n : ℕ} (U : Fin n → Opens α)
    (hU : ⋃ i, (U i : Set α) = Set.univ) (i : Fin n) :
    (ofIsOpenCover U hU).sets i = (U i : Set α) \ ⋃ j : {j : Fin n // j < i}, (U j : Set α) := rfl

/-- Each piece of `LocallyCompactPartition.ofIsOpenCover U hU` is contained in `U i`. -/
theorem ofIsOpenCover_sets_subset [LocallyCompactSpace α] {n : ℕ} (U : Fin n → Opens α)
    (hU : ⋃ i, (U i : Set α) = Set.univ) (i : Fin n) :
    (ofIsOpenCover U hU).sets i ⊆ (U i : Set α) := Set.sdiff_subset

/-- Trivial one-piece locally compact partition `{Set.univ}` of a locally compact space. -/
@[expose]
def single [LocallyCompactSpace α] : LocallyCompactPartition α 1 where
  sets _ := Set.univ
  pairwiseDisjoint i j hij := (hij (Subsingleton.elim i j)).elim
  iUnion_eq := iUnion_const Set.univ
  locallyCompact _ := isOpen_univ.locallyCompactSpace

@[simp, grind =]
theorem single_sets [LocallyCompactSpace α] (i : Fin 1) :
    (single (α := α)).sets i = Set.univ := rfl

/-- Enlarging a `LocallyCompactPartition α m` to size `n ≥ m` by padding with `∅`. -/
@[expose]
def pad {m n : ℕ} (P : LocallyCompactPartition α m) (h : m ≤ n) :
    LocallyCompactPartition α n where
  sets i := if hi : (i : ℕ) < m then P.sets ⟨i, hi⟩ else ∅
  pairwiseDisjoint i j hij := by
    dsimp only [Function.onFun]; split_ifs with hi hj hj
    · exact P.pairwiseDisjoint fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
  iUnion_eq := eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hi⟩ := P.exists_mem_sets x
    refine mem_iUnion.mpr ⟨Fin.castLE h i, ?_⟩; simpa [Fin.val_castLE, i.isLt] using hi
  locallyCompact i := by
    by_cases hi : (i : ℕ) < m
    · rw [show (if hi : (i : ℕ) < m then P.sets ⟨i, hi⟩ else ∅) = P.sets ⟨i, hi⟩ from
        dite_eq_left hi]
      exact P.locallyCompact ⟨i, hi⟩
    · rw [show (if hi : (i : ℕ) < m then P.sets ⟨i, hi⟩ else ∅) = ∅ from dite_eq_right hi]
      infer_instance

/-- Pushing a `LocallyCompactPartition α n` forward along a homeomorphism `e : α ≃ₜ β`. -/
@[expose]
def mapHomeomorph {n : ℕ} (P : LocallyCompactPartition α n) (e : α ≃ₜ β) :
    LocallyCompactPartition β n where
  sets i := e '' P.sets i
  pairwiseDisjoint i j hij := disjoint_left.mpr fun _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
    Set.disjoint_left.mp (P.pairwiseDisjoint hij) hx₁ (e.injective (h₁.trans h₂.symm) ▸ hx₂)
  iUnion_eq := by rw [← image_iUnion, P.iUnion_eq, image_univ_of_surjective e.surjective]
  locallyCompact i := by
    have : LocallyCompactSpace (P.sets i) := P.locallyCompact i
    let hi : P.sets i ≃ₜ (e '' P.sets i) :=
      { toFun := fun x ↦ ⟨e x.1, mem_image_of_mem e x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
          fun y ↦ by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx }
    exact hi.symm.isClosedEmbedding.locallyCompactSpace

@[simp, grind =]
theorem mapHomeomorph_sets {n : ℕ} (P : LocallyCompactPartition α n) (e : α ≃ₜ β)
    (i : Fin n) : (P.mapHomeomorph e).sets i = e '' P.sets i := rfl

end LocallyCompactPartition

section MotionPlanningRules

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map `φ : C(E, C(I, X))` on `E ⊆ X × X` is a *motion-planning rule* if
`φ q 0 = q.1.1` and `φ q 1 = q.1.2` for all `q : E`. -/
@[expose]
def IsMotionPlanningRule {E : Set (X × X)} (φ : C(E, C(I, X))) : Prop :=
  ∀ q : E, φ q 0 = q.1.1 ∧ φ q 1 = q.1.2

theorem isMotionPlanningRule_iff {E : Set (X × X)} (φ : C(E, C(I, X))) :
    IsMotionPlanningRule φ ↔ ∀ q : E, φ q 0 = q.1.1 ∧ φ q 1 = q.1.2 := Iff.rfl

/-- `E ⊆ X × X` *admits a motion-planning rule*. -/
@[expose]
def HasMotionPlanningRule (E : Set (X × X)) : Prop := ∃ φ : C(E, C(I, X)), IsMotionPlanningRule φ

theorem hasMotionPlanningRule_iff (E : Set (X × X)) :
    HasMotionPlanningRule E ↔ ∃ φ : C(E, C(I, X)), IsMotionPlanningRule φ := Iff.rfl

/-- Admitting a motion-planning rule on `E ⊆ X × X` is equivalent to admitting a strict continuous
section of `freePathEndpoints X` on `E`. -/
theorem hasMotionPlanningRule_iff_hasStrictSectionOn (E : Set (X × X)) :
    HasMotionPlanningRule E ↔ (freePathEndpoints X).HasStrictSectionOn E := by
  rw [hasMotionPlanningRule_iff, ContinuousMap.hasStrictSectionOn_iff]
  refine exists_congr fun φ ↦ ⟨fun hφ ↦ ContinuousMap.ext fun q ↦ ?_, fun hφ q ↦ ?_⟩
  · exact Prod.ext (hφ q).1 (hφ q).2
  · have hq := DFunLike.congr_fun hφ q; exact ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩

/-- Restriction of a motion-planning rule to a subset `E₁ ⊆ E₂`. -/
theorem HasMotionPlanningRule.mono {E₁ E₂ : Set (X × X)} (h : HasMotionPlanningRule E₂)
    (hsub : E₁ ⊆ E₂) : HasMotionPlanningRule E₁ :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.comp ⟨Set.inclusion hsub, continuous_inclusion hsub⟩, fun q ↦ hφ ⟨q.1, hsub q.2⟩⟩

end MotionPlanningRules

/-- A *motion-planning partition* of `X` of size `n`. -/
structure MotionPlanningPartition (X : Type*) [TopologicalSpace X] (n : ℕ) extends
    LocallyCompactPartition (X × X) n where
  /-- Continuous motion-planning rule on each piece. -/
  rules : ∀ i, C(sets i, C(I, X))
  /-- Each rule connects the first endpoint to the second endpoint. -/
  isRule : ∀ i, IsMotionPlanningRule (rules i)

namespace MotionPlanningPartition

variable {X : Type*} [TopologicalSpace X]

@[ext (iff := false)]
theorem ext {n : ℕ} {P Q : MotionPlanningPartition X n} (hsets : P.sets = Q.sets)
    (hrules : ∀ i (q : P.sets i), P.rules i q = Q.rules i ⟨q.1, hsets ▸ q.2⟩) : P = Q := by
  rcases P with ⟨⟨sP, dP, uP, lcP⟩, rP, irP⟩; rcases Q with ⟨⟨sQ, dQ, uQ, lcQ⟩, rQ, irQ⟩
  dsimp at hsets hrules; subst hsets; congr 1; funext i; exact ContinuousMap.ext (hrules i)

/-- Enlarging a `MotionPlanningPartition X m` to size `n ≥ m` by padding with `∅`. -/
@[expose]
def pad {m n : ℕ} (P : MotionPlanningPartition X m) (h : m ≤ n) :
    MotionPlanningPartition X n where
  toLocallyCompactPartition := P.toLocallyCompactPartition.pad h
  rules i :=
    dite ((i : ℕ) < m)
      (fun hi ↦
        have hmem : ∀ q : (P.toLocallyCompactPartition.pad h).sets i, q.1 ∈ P.sets ⟨i, hi⟩ :=
          fun q ↦ by
            have hq := q.2; simp only [LocallyCompactPartition.pad, hi, ↓reduceDIte] at hq
            exact hq
        (P.rules ⟨i, hi⟩).comp ⟨fun q ↦ ⟨q.1, hmem q⟩, continuous_subtype_val.subtype_mk hmem⟩)
      (fun hi ↦
        have hbot : ∀ q : (P.toLocallyCompactPartition.pad h).sets i, False := fun q ↦ by
          have hq := q.2; simp only [LocallyCompactPartition.pad, hi, ↓reduceDIte] at hq; exact hq
        ⟨fun q ↦ (hbot q).elim, continuous_iff_continuousAt.mpr fun q ↦ (hbot q).elim⟩)
  isRule i q := by
    by_cases hi : (i : ℕ) < m
    · simp only [dite_eq_left hi, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      exact P.isRule ⟨i, hi⟩ _
    · have hq : q.1 ∈ (P.toLocallyCompactPartition.pad h).sets i := q.2
      simp only [LocallyCompactPartition.pad, hi, ↓reduceDIte] at hq; exact False.elim hq

end MotionPlanningPartition

section PartitionTC

variable (X : Type*) [TopologicalSpace X]

/-- Unnormalized Farber partition topological complexity count. -/
@[expose]
noncomputable def partitionTopologicalComplexityCount : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (MotionPlanningPartition X n)), (n : ℕ∞)

theorem partitionTopologicalComplexityCount_def :
    partitionTopologicalComplexityCount X =
      ⨅ (n : ℕ) (_ : Nonempty (MotionPlanningPartition X n)), (n : ℕ∞) := rfl

/-- Normalized Farber partition topological complexity: `partitionTopologicalComplexityCount X - 1`.
-/
@[expose]
noncomputable def partitionTopologicalComplexity : ℕ∞ :=
  partitionTopologicalComplexityCount X - 1

theorem partitionTopologicalComplexity_def :
    partitionTopologicalComplexity X = partitionTopologicalComplexityCount X - 1 := rfl

variable {X}

/-- Any `MotionPlanningPartition X n` bounds `partitionTopologicalComplexityCount X` by `n`. -/
theorem MotionPlanningPartition.partitionTopologicalComplexityCount_le {n : ℕ}
    (P : MotionPlanningPartition X n) : partitionTopologicalComplexityCount X ≤ n := iInf₂_le n ⟨P⟩

/-- For any locally compact space `X`, `partitionTopologicalComplexity X ≤ topologicalComplexity X`.
-/
theorem partitionTopologicalComplexity_le_topologicalComplexity [LocallyCompactSpace X] :
    partitionTopologicalComplexity X ≤ topologicalComplexity X := by
  have hcount : partitionTopologicalComplexityCount X ≤ topologicalComplexityCount X := by
    cases htc : topologicalComplexityCount X with
    | top => exact le_top
    | coe n =>
      rw [topologicalComplexityCount_def] at htc
      obtain ⟨c⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq htc
      let P := LocallyCompactPartition.ofIsOpenCover c.opens (univ_subset_iff.mp c.subset_iUnion)
      choose s hs using fun i : Fin n ↦
        hasHomotopySectionOn_freePathEndpoints_iff.mp (c.hasHomotopySection i)
      let M : MotionPlanningPartition X n :=
        { toLocallyCompactPartition := P
          rules := fun i ↦ (s i).comp ⟨Set.inclusion
            (LocallyCompactPartition.ofIsOpenCover_sets_subset _ _ i), continuous_inclusion _⟩
          isRule := fun i q ↦ hs i _ }
      exact M.partitionTopologicalComplexityCount_le
  rw [partitionTopologicalComplexity_def, topologicalComplexity_def, sectionalCategory_def,
    ← topologicalComplexityCount_def]
  exact tsub_le_tsub_right hcount 1

end PartitionTC

/-! ### 3. Geodesic Motion-Planning Rules and Recio-Mitter Geodesic Complexity -/

section GeodesicRules

variable {X : Type*} [PseudoMetricSpace X]

/-- A continuous map `φ : C(E, C(I, X))` on `E ⊆ X × X` is a *geodesic motion-planning rule* if
it is a motion-planning rule whose values all lie in `TauCeti.geodesicPaths X`. -/
@[expose]
def IsGeodesicMotionPlanningRule {E : Set (X × X)} (φ : C(E, C(I, X))) : Prop :=
  IsMotionPlanningRule φ ∧ ∀ q : E, φ q ∈ geodesicPaths X

theorem isGeodesicMotionPlanningRule_iff {E : Set (X × X)} (φ : C(E, C(I, X))) :
    IsGeodesicMotionPlanningRule φ ↔
      (∀ q : E, φ q 0 = q.1.1 ∧ φ q 1 = q.1.2) ∧ ∀ q : E, φ q ∈ geodesicPaths X := Iff.rfl

/-- `E ⊆ X × X` *admits a geodesic motion-planning rule*. -/
@[expose]
def HasGeodesicMotionPlanningRule (E : Set (X × X)) : Prop :=
  ∃ φ : C(E, C(I, X)), IsGeodesicMotionPlanningRule φ

theorem hasGeodesicMotionPlanningRule_iff (E : Set (X × X)) :
    HasGeodesicMotionPlanningRule E ↔ ∃ φ : C(E, C(I, X)), IsGeodesicMotionPlanningRule φ :=
  Iff.rfl

/-- Every geodesic motion-planning rule is a motion-planning rule. -/
theorem IsGeodesicMotionPlanningRule.isMotionPlanningRule {E : Set (X × X)}
    {φ : C(E, C(I, X))} (h : IsGeodesicMotionPlanningRule φ) : IsMotionPlanningRule φ := h.1

end GeodesicRules

/-- A *geodesic motion-planning partition* of a pseudometric space `X` of size `n`. -/
structure GeodesicMotionPlanningPartition (X : Type*) [PseudoMetricSpace X] (n : ℕ) where
  /-- Locally compact subsets partitioning `X × X`. -/
  sets : Fin n → Set (X × X)
  /-- Distinct sets in the partition are disjoint. -/
  pairwiseDisjoint : Pairwise (Disjoint on sets)
  /-- The union of `sets` equals `Set.univ`. -/
  iUnion_eq : ⋃ i, sets i = Set.univ
  /-- Each piece carries a locally compact subspace topology. -/
  locallyCompact : ∀ i, LocallyCompactSpace (sets i)
  /-- Continuous geodesic motion-planning rule on each piece. -/
  rules : ∀ i, C(sets i, C(I, X))
  /-- Each rule produces geodesic paths joining the first coordinate to the second. -/
  isGeodesicRule : ∀ i, IsGeodesicMotionPlanningRule (rules i)

namespace GeodesicMotionPlanningPartition

variable {X : Type*} [PseudoMetricSpace X]

@[ext (iff := false)]
theorem ext {n : ℕ} {P Q : GeodesicMotionPlanningPartition X n} (hsets : P.sets = Q.sets)
    (hrules : ∀ i (q : P.sets i), P.rules i q = Q.rules i ⟨q.1, hsets ▸ q.2⟩) : P = Q := by
  rcases P with ⟨sP, dP, uP, lcP, rP, irP⟩; rcases Q with ⟨sQ, dQ, uQ, lcQ, rQ, irQ⟩
  dsimp at hsets hrules; subst hsets; congr 1; funext i; exact ContinuousMap.ext (hrules i)

/-- View a `GeodesicMotionPlanningPartition` as a `LocallyCompactPartition (X × X) n`. -/
@[expose]
def toLocallyCompactPartition {n : ℕ} (P : GeodesicMotionPlanningPartition X n) :
    LocallyCompactPartition (X × X) n where
  sets := P.sets; pairwiseDisjoint := P.pairwiseDisjoint; iUnion_eq := P.iUnion_eq
  locallyCompact := P.locallyCompact

/-- View a `GeodesicMotionPlanningPartition` as a `MotionPlanningPartition X n`. -/
@[expose]
def toMotionPlanningPartition {n : ℕ} (P : GeodesicMotionPlanningPartition X n) :
    MotionPlanningPartition X n where
  toLocallyCompactPartition := P.toLocallyCompactPartition; rules := P.rules
  isRule i := (P.isGeodesicRule i).isMotionPlanningRule

@[simp, grind =]
theorem toMotionPlanningPartition_sets {n : ℕ} (P : GeodesicMotionPlanningPartition X n) :
    P.toMotionPlanningPartition.sets = P.sets := rfl

@[simp, grind =]
theorem toMotionPlanningPartition_rules {n : ℕ} (P : GeodesicMotionPlanningPartition X n) :
    P.toMotionPlanningPartition.rules = P.rules := rfl

/-- Enlarging a `GeodesicMotionPlanningPartition X m` to size `n ≥ m` by padding with `∅`. -/
@[expose]
def pad {m n : ℕ} (P : GeodesicMotionPlanningPartition X m) (h : m ≤ n) :
    GeodesicMotionPlanningPartition X n :=
  let M := P.toMotionPlanningPartition.pad h
  { sets := M.sets, pairwiseDisjoint := M.pairwiseDisjoint, iUnion_eq := M.iUnion_eq,
    locallyCompact := M.locallyCompact, rules := M.rules,
    isGeodesicRule := fun i ↦ ⟨M.isRule i, fun q ↦ by
      by_cases hi : (i : ℕ) < m
      · simp only [M, MotionPlanningPartition.pad, dite_eq_left hi, toMotionPlanningPartition_rules]
        exact (P.isGeodesicRule ⟨i, hi⟩).2 _
      · have hq : q.1 ∈ M.sets i := q.2
        simp only [M, MotionPlanningPartition.pad, toMotionPlanningPartition,
          LocallyCompactPartition.pad, hi, ↓reduceDIte] at hq; exact False.elim hq⟩ }

end GeodesicMotionPlanningPartition

section GeodesicComplexityDefs

variable (X : Type*) [PseudoMetricSpace X]

/-- Unnormalized Recio-Mitter geodesic complexity count. -/
@[expose]
noncomputable def geodesicComplexityCount : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (GeodesicMotionPlanningPartition X n)), (n : ℕ∞)

theorem geodesicComplexityCount_def :
    geodesicComplexityCount X =
      ⨅ (n : ℕ) (_ : Nonempty (GeodesicMotionPlanningPartition X n)), (n : ℕ∞) := rfl

/-- Normalized Recio-Mitter geodesic complexity `GC(X) := geodesicComplexityCount X - 1`. -/
@[expose]
noncomputable def geodesicComplexity : ℕ∞ := geodesicComplexityCount X - 1

theorem geodesicComplexity_def : geodesicComplexity X = geodesicComplexityCount X - 1 := rfl

variable {X}

/-- Any `GeodesicMotionPlanningPartition X n` bounds `geodesicComplexityCount X` by `n`. -/
theorem GeodesicMotionPlanningPartition.geodesicComplexityCount_le {n : ℕ}
    (P : GeodesicMotionPlanningPartition X n) : geodesicComplexityCount X ≤ n := iInf₂_le n ⟨P⟩

private lemma enat_iInf_attained_gc {P : ℕ → Prop} {n : ℕ}
    (h : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = n) : P n := by
  rw [iInf_subtype'] at h
  cases isEmpty_or_nonempty {k : ℕ // P k} with
  | inl _ => simp at h
  | inr _ =>
    obtain ⟨⟨k, hk⟩, hk'⟩ := ENat.exists_eq_iInf fun k : {k // P k} ↦ (k.1 : ℕ∞)
    rwa [← Nat.cast_inj.mp (hk'.trans h)]

/-- Every finite `geodesicComplexityCount X = n` is attained. -/
theorem nonempty_geodesicMotionPlanningPartition_of_geodesicComplexityCount_eq {n : ℕ}
    (h : geodesicComplexityCount X = n) : Nonempty (GeodesicMotionPlanningPartition X n) :=
  enat_iInf_attained_gc h

/-- `geodesicComplexityCount X ≤ n` iff `X` admits a geodesic motion-planning partition of size
`n`. -/
theorem nonempty_geodesicMotionPlanningPartition_iff {n : ℕ} :
    Nonempty (GeodesicMotionPlanningPartition X n) ↔ geodesicComplexityCount X ≤ n := by
  refine ⟨fun ⟨P⟩ ↦ P.geodesicComplexityCount_le, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨P⟩ := nonempty_geodesicMotionPlanningPartition_of_geodesicComplexityCount_eq hm.symm
  exact ⟨P.pad (by exact_mod_cast hm ▸ h)⟩

/-- On a nonempty space `X`, `geodesicComplexityCount X = geodesicComplexity X + 1`. -/
theorem geodesicComplexityCount_eq_geodesicComplexity_add_one [Nonempty X] :
    geodesicComplexityCount X = geodesicComplexity X + 1 := by
  have hpos : 1 ≤ geodesicComplexityCount X := by
    refine le_iInf₂ fun n ⟨P⟩ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso; have hx := P.iUnion_eq.symm ▸ mem_univ (Classical.arbitrary (X × X)); simp at hx
    · exact_mod_cast hn
  exact (tsub_add_cancel_of_le hpos).symm

/-- On an empty space `X`, normalized geodesic complexity vanishes: `geodesicComplexity X = 0`. -/
@[simp, grind =]
theorem geodesicComplexity_of_isEmpty [IsEmpty X] : geodesicComplexity X = 0 := by
  let P : GeodesicMotionPlanningPartition X 0 :=
    { sets := Fin.elim0, pairwiseDisjoint := fun i ↦ i.elim0,
      iUnion_eq := by simp [Set.eq_empty_of_isEmpty],
      locallyCompact := fun i ↦ i.elim0, rules := fun i ↦ i.elim0,
      isGeodesicRule := fun i ↦ i.elim0 }
  rw [geodesicComplexity_def, nonpos_iff_eq_zero.mp P.geodesicComplexityCount_le, zero_tsub]

/-- Any `GeodesicMotionPlanningPartition X n` bounds `geodesicComplexity X` by `n - 1`. -/
theorem GeodesicMotionPlanningPartition.geodesicComplexity_le {n : ℕ}
    (P : GeodesicMotionPlanningPartition X n) : geodesicComplexity X ≤ (n : ℕ∞) - 1 := by
  rw [geodesicComplexity_def]
  exact tsub_le_tsub_right P.geodesicComplexityCount_le 1

/-- Upper-bound equivalence for `geodesicComplexity X ≤ n` on a nonempty space `X`. -/
theorem geodesicComplexity_le_iff [Nonempty X] {n : ℕ∞} :
    geodesicComplexity X ≤ n ↔ geodesicComplexityCount X ≤ n + 1 := by
  rw [geodesicComplexityCount_eq_geodesicComplexity_add_one]
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).symm

/-- Partition characterization of `geodesicComplexity X ≤ n` for natural numbers `n`. -/
theorem geodesicComplexity_le_natCast_iff [Nonempty X] {n : ℕ} :
    geodesicComplexity X ≤ n ↔ Nonempty (GeodesicMotionPlanningPartition X (n + 1)) := by
  rw [geodesicComplexity_le_iff, nonempty_geodesicMotionPlanningPartition_iff]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Lower-bound equivalence for `n ≤ geodesicComplexity X` on a nonempty space `X`. -/
theorem le_geodesicComplexity_iff [Nonempty X] {n : ℕ∞} :
    n ≤ geodesicComplexity X ↔ n + 1 ≤ geodesicComplexityCount X := by
  rw [geodesicComplexityCount_eq_geodesicComplexity_add_one]
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).symm

/-- `partitionTopologicalComplexity X ≤ geodesicComplexity X`. -/
theorem partitionTopologicalComplexity_le_geodesicComplexity :
    partitionTopologicalComplexity X ≤ geodesicComplexity X := by
  have hcount : partitionTopologicalComplexityCount X ≤ geodesicComplexityCount X :=
    le_iInf₂ fun _ ⟨P⟩ ↦ P.toMotionPlanningPartition.partitionTopologicalComplexityCount_le
  rw [partitionTopologicalComplexity_def, geodesicComplexity_def]; exact tsub_le_tsub_right hcount 1

/-- Unconditionally, `geodesicComplexity X = 0` implies `topologicalComplexity X = 0`. -/
theorem topologicalComplexity_eq_zero_of_geodesicComplexity_eq_zero
    (h : geodesicComplexity X = 0) : topologicalComplexity X = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact topologicalComplexity_of_isEmpty
  · obtain ⟨P⟩ := geodesicComplexity_le_natCast_iff.mp h.le
    have huniv : P.sets 0 = Set.univ := by
      rw [← P.iUnion_eq]; ext q; simp only [mem_iUnion]
      exact ⟨fun hq ↦ ⟨0, hq⟩, fun ⟨i, hi⟩ ↦ by simpa only [Fin.eq_zero i] using hi⟩
    have hrule : (freePathEndpoints X).HasHomotopySectionOn (Set.univ : Set (X × X)) := by
      rw [hasHomotopySectionOn_freePathEndpoints_iff]
      let toSet : C((Set.univ : Set (X × X)), P.sets 0) :=
        ⟨fun q ↦ ⟨q.1, show q.1 ∈ P.sets 0 from huniv.symm ▸ q.2⟩,
          continuous_subtype_val.subtype_mk _⟩
      exact ⟨(P.rules 0).comp toSet, fun q ↦ (P.isGeodesicRule 0).1 (toSet q)⟩
    have hc := SectionalCover.single (A := Set.univ) (p := freePathEndpoints X) ⊤ (subset_univ _)
      hrule
    rw [topologicalComplexity_def, sectionalCategory_def]
    exact nonpos_iff_eq_zero.mp
      (tsub_le_iff_right.mpr (by simpa using hc.sectionalCategoryCount_le))

end GeodesicComplexityDefs

section ENRComparison

/-- A topological space `X` is a *Euclidean neighborhood retract* (ENR) if it admits a closed
embedding into a finite-dimensional real normed space `E` whose image is a retract of an open
neighborhood `N ⊆ E`. -/
class IsEuclideanNeighborhoodRetract (X : Type*) [TopologicalSpace X] : Prop where
  exists_retract :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (N : Set E) (ι : X → E) (r : C(N, X)),
      IsOpen N ∧ Topology.IsClosedEmbedding ι ∧
        ∃ hrange : Set.range ι ⊆ N, ∀ x : X, r ⟨ι x, hrange ⟨x, rfl⟩⟩ = x

/-- Homeomorphisms preserve `IsEuclideanNeighborhoodRetract`. -/
theorem IsEuclideanNeighborhoodRetract.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hX : IsEuclideanNeighborhoodRetract X] (e : X ≃ₜ Y) :
    IsEuclideanNeighborhoodRetract Y where
  exists_retract := by
    obtain ⟨E, _, _, _, N, ι, r, hN, hι, hrange, hr⟩ := hX.exists_retract
    refine ⟨E, inferInstance, inferInstance, inferInstance, N, ι ∘ e.symm,
      (⟨e, e.continuous⟩ : C(X, Y)).comp r, hN, hι.comp e.symm.isClosedEmbedding,
      fun _ ⟨y, hy⟩ ↦ hy ▸ hrange ⟨e.symm y, rfl⟩, fun y ↦ ?_⟩
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Function.comp_apply]
    rw [hr (e.symm y), e.apply_symm_apply]

/-- Binary products of ENRs are ENRs. -/
instance IsEuclideanNeighborhoodRetract.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hX : IsEuclideanNeighborhoodRetract X] [hY : IsEuclideanNeighborhoodRetract Y] :
    IsEuclideanNeighborhoodRetract (X × Y) where
  exists_retract := by
    obtain ⟨E₁, _, _, _, N₁, ι₁, r₁, hN₁, hι₁, hr₁_sub, hr₁⟩ := hX.exists_retract
    obtain ⟨E₂, _, _, _, N₂, ι₂, r₂, hN₂, hι₂, hr₂_sub, hr₂⟩ := hY.exists_retract
    let toPair : C(↥(N₁ ×ˢ N₂), ↥N₁ × ↥N₂) :=
      ⟨fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩),
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
    refine ⟨E₁ × E₂, inferInstance, inferInstance, inferInstance, N₁ ×ˢ N₂, Prod.map ι₁ ι₂,
      (r₁.prodMap r₂).comp toPair, hN₁.prod hN₂, hι₁.prodMap hι₂,
      fun _ ⟨⟨x, y⟩, hxy⟩ ↦ hxy ▸ ⟨hr₁_sub ⟨x, rfl⟩, hr₂_sub ⟨y, rfl⟩⟩,
      fun ⟨x, y⟩ ↦ Prod.ext (hr₁ x) (hr₂ y)⟩

/-- Every finite-dimensional real normed space is an ENR. -/
instance IsEuclideanNeighborhoodRetract.of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : IsEuclideanNeighborhoodRetract E := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have he : IsEuclideanNeighborhoodRetract (Fin (Module.finrank ℝ E) → ℝ) :=
    ⟨Fin (Module.finrank ℝ E) → ℝ, inferInstance, inferInstance, inferInstance, Set.univ, id,
      ⟨Subtype.val, continuous_subtype_val⟩, isOpen_univ, IsClosedEmbedding.id,
      Set.subset_univ _, fun _ ↦ rfl⟩
  exact he.of_homeomorph e.toHomeomorph.symm

/-- The complex unit circle `Circle` is an ENR. -/
instance IsEuclideanNeighborhoodRetract.circle : IsEuclideanNeighborhoodRetract Circle where
  exists_retract := by
    let N : Set ℂ := ({0} : Set ℂ)ᶜ
    have hnorm : ∀ z : N, ‖‖z.1‖⁻¹ • z.1‖ = 1 := fun z ↦ by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp z.2))]
    have hcont : Continuous fun z : N ↦ ‖z.1‖⁻¹ • z.1 :=
      (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
        fun z ↦ norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp z.2)).smul continuous_subtype_val
    let r : C(N, Circle) :=
      ⟨fun z ↦ ⟨‖z.1‖⁻¹ • z.1, mem_sphere_zero_iff_norm.mpr (hnorm z)⟩, hcont.subtype_mk _⟩
    have hcl : IsClosed (Metric.sphere (0 : ℂ) 1) := isClosed_sphere
    refine ⟨ℂ, inferInstance, inferInstance, inferInstance, N, Subtype.val, r,
      isOpen_compl_singleton, hcl.isClosedEmbedding_subtypeVal,
      fun _ ⟨z, hz⟩ ↦ hz ▸ z.coe_ne_zero, fun z ↦ Subtype.ext ?_⟩
    change (‖(z : ℂ)‖⁻¹ • (z : ℂ) : ℂ) = z; simp [z.norm_coe]

/-- Any real additive circle of nonzero period is an ENR. -/
instance IsEuclideanNeighborhoodRetract.addCircle (p : ℝ) [hp : Fact (0 < p)] :
    IsEuclideanNeighborhoodRetract (AddCircle p) :=
  IsEuclideanNeighborhoodRetract.circle.of_homeomorph (AddCircle.homeomorphCircle hp.out.ne').symm

/-- Every ENR is metrizable. -/
theorem IsEuclideanNeighborhoodRetract.metrizableSpace {X : Type*} [TopologicalSpace X]
    [hX : IsEuclideanNeighborhoodRetract X] : MetrizableSpace X :=
  let ⟨_, _, _, _, _, _, _, _, hι, _, _⟩ := hX.exists_retract; hι.isEmbedding.metrizableSpace

/-- Every ENR is locally compact. -/
theorem IsEuclideanNeighborhoodRetract.locallyCompactSpace {X : Type*} [TopologicalSpace X]
    [hX : IsEuclideanNeighborhoodRetract X] : LocallyCompactSpace X := by
  obtain ⟨E, _, _, _, _, _, _, _, hι, _, _⟩ := hX.exists_retract
  have : LocallyCompactSpace E := inferInstance; exact hι.locallyCompactSpace

private lemma exists_tube_subset_of_isOpen {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    {Ω : Set (Z × I)} (hΩ : IsOpen Ω) (hAΩ : A ×ˢ (Set.univ : Set I) ⊆ Ω) :
    ∃ U : Set Z, IsOpen U ∧ A ⊆ U ∧ U ×ˢ (Set.univ : Set I) ⊆ Ω := by
  have key : ∀ z ∈ A, ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ V ×ˢ (Set.univ : Set I) ⊆ Ω := fun z hz ↦ by
    obtain ⟨V, _, hV_open, _, hzV, hUW, hVΩ⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ hΩ (by rintro ⟨x, t⟩ ⟨rfl, _⟩; exact hAΩ ⟨hz, trivial⟩)
    exact ⟨V, hV_open, hzV (mem_singleton z), fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ hVΩ ⟨hx, hUW ht⟩⟩
  choose V hV_open hzV hVΩ using key
  refine ⟨⋃ z : A, V z.1 z.2, isOpen_iUnion fun z ↦ hV_open z.1 z.2,
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzV z hz⟩, fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_⟩
  obtain ⟨z, hxz⟩ := mem_iUnion.mp hx; exact hVΩ z.1 z.2 ⟨hxz, ht⟩

private lemma exists_open_extension_enr {Z Y : Type*} [TopologicalSpace Z] [NormalSpace Z]
    [TopologicalSpace Y] (hY : IsEuclideanNeighborhoodRetract Y) {A : Set Z} (hA : IsClosed A)
    (f : C(A, Y)) :
    ∃ U : Set Z, IsOpen U ∧ ∃ hAU : A ⊆ U, ∃ F : C(U, Y), ∀ a : A, F ⟨a.1, hAU a.2⟩ = f a := by
  obtain ⟨E, _, _, _, N, ι, r, hN, _, hrange, hr⟩ := hY.exists_retract
  obtain ⟨G, hG⟩ := ((⟨ι, by fun_prop⟩ : C(Y, E)).comp f).exists_restrict_eq hA
  let U : Set Z := G ⁻¹' N
  have hAU : A ⊆ U := fun a ha ↦ by
    have heq : G a = ι (f ⟨a, ha⟩) := DFunLike.congr_fun hG ⟨a, ha⟩
    change G a ∈ N; rw [heq]; exact hrange ⟨f ⟨a, ha⟩, rfl⟩
  let G_U : C(U, N) :=
    ⟨fun u ↦ ⟨G u.1, u.2⟩, (G.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨U, hN.preimage G.continuous, hAU, r.comp G_U, fun a ↦ ?_⟩
  have hsub : G_U ⟨a.1, hAU a.2⟩ = ⟨ι (f a), hrange ⟨f a, rfl⟩⟩ :=
    Subtype.ext (DFunLike.congr_fun hG a)
  change r (G_U ⟨a.1, hAU a.2⟩) = f a; rw [hsub, hr (f a)]

private lemma exists_open_path_extension_enr {X : Type*} [TopologicalSpace X]
    [hX : IsEuclideanNeighborhoodRetract X] {S : Set (X × X)} (hlc : LocallyCompactSpace S)
    (φ : C(S, C(I, X))) :
    ∃ (U₁ : Opens (X × X)) (hSU₁ : S ⊆ (U₁ : Set (X × X))) (ψ : C(U₁, C(I, X))),
      (U₁ : Set (X × X)) ⊆ coborder S ∧ IsClosed ((Subtype.val : U₁ → X × X) ⁻¹' S) ∧
        ∀ q : S, ψ ⟨q.1, hSU₁ q.2⟩ = φ q := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : T2Space (X × X) := inferInstance
  let W : Set (X × X) := coborder S
  have hW_open : IsOpen W := (isLocallyClosed_of_locallyCompactSpace hlc).isOpen_coborder
  have hSW : S ⊆ W := subset_coborder
  let SW : Set W := (Subtype.val : W → X × X) ⁻¹' S
  have hSW_closed : IsClosed SW := by
    rw [isClosed_preimage_val, inter_eq_right.mpr hSW, coborder_inter_closure]
  have : MetrizableSpace W := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let _ : MetricSpace (W × I) := TopologicalSpace.metrizableSpaceMetric (W × I)
  let eSW : SW ≃ₜ S :=
    { toFun := fun q ↦ ⟨q.1.1, q.2⟩, invFun := fun q ↦ ⟨⟨q.1, hSW q.2⟩, q.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let Φ : C(↥(SW ×ˢ (Set.univ : Set I)), X) :=
    ⟨fun p ↦ φ (eSW ⟨p.1.1, p.2.1⟩) p.1.2, continuous_eval.comp ((φ.continuous.comp
      (eSW.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
        fun p ↦ p.2.1))).prodMk (continuous_snd.comp continuous_subtype_val))⟩
  obtain ⟨Ω, hΩ_open, hSI_Ω, Ψ, hΨ⟩ :=
    exists_open_extension_enr hX (hSW_closed.prod isClosed_univ) Φ
  obtain ⟨U₀, hU₀_open, hSU₀, hU₀Ω⟩ := exists_tube_subset_of_isOpen hΩ_open hSI_Ω
  let U₁ : Opens (X × X) := ⟨Subtype.val '' U₀, hW_open.isOpenMap_subtype_val U₀ hU₀_open⟩
  have hSU₁ : S ⊆ (U₁ : Set (X × X)) := fun _ hq ↦ ⟨⟨_, hSW hq⟩, hSU₀ hq, rfl⟩
  have hU₁W : (U₁ : Set (X × X)) ⊆ W := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hmem₀ : ∀ u : U₁, (⟨u.1, hU₁W u.2⟩ : W) ∈ U₀ := fun u ↦ by
    obtain ⟨w, hwU, hwu⟩ := u.2; exact (Subtype.ext hwu.symm : (⟨u.1, hU₁W u.2⟩ : W) = w) ▸ hwU
  let toU₀ : C(U₁, U₀) := ⟨fun u ↦ ⟨⟨u.1, hU₁W u.2⟩, hmem₀ u⟩,
    (continuous_subtype_val.subtype_mk fun u ↦ hU₁W u.2).subtype_mk hmem₀⟩
  let Ψ_raw : C(U₁ × I, X) :=
    ⟨fun p ↦ Ψ ⟨(⟨p.1.1, hU₁W p.1.2⟩, p.2), hU₀Ω ⟨(toU₀ p.1).2, trivial⟩⟩,
      Ψ.continuous.comp ((((continuous_subtype_val.comp continuous_fst).subtype_mk
        fun p ↦ hU₁W p.1.2).prodMk continuous_snd).subtype_mk
        fun p ↦ hU₀Ω ⟨(toU₀ p.1).2, trivial⟩)⟩
  let ψ : C(U₁, C(I, X)) := Ψ_raw.curry
  refine ⟨U₁, hSU₁, ψ, hU₁W,
    hSW_closed.preimage (continuous_subtype_val.subtype_mk fun u ↦ hU₁W u.2), fun q ↦ ?_⟩
  exact ContinuousMap.ext fun t ↦ by
    simpa [ψ, Ψ_raw, Φ, eSW] using hΨ ⟨(⟨q.1, hSW q.2⟩, t), q.2, trivial⟩

private lemma hasHomotopySectionOn_open_of_locallyCompact {X : Type*} [TopologicalSpace X]
    [hX : IsEuclideanNeighborhoodRetract X] {S : Set (X × X)} (hlc : LocallyCompactSpace S)
    (φ : C(S, C(I, X))) (hφ : IsMotionPlanningRule φ) :
    ∃ U : Opens (X × X), S ⊆ (U : Set (X × X)) ∧ (freePathEndpoints X).HasHomotopySectionOn U := by
  -- Step 1: extend `φ` from `S` to an open neighborhood `U₁ ⊆ coborder S`.
  have : MetrizableSpace X := hX.metrizableSpace
  obtain ⟨U₁, hSU₁, ψ, -, hSU₁_closed, hψ_ext⟩ := exists_open_path_extension_enr hlc φ
  have : MetrizableSpace U₁ := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let _ : MetricSpace (U₁ × I) := TopologicalSpace.metrizableSpaceMetric (U₁ × I)
  let SU₁ : Set U₁ := (Subtype.val : U₁ → X × X) ⁻¹' S
  -- Step 2: paste the endpoint homotopy on `(U₁ × {0}) ∪ (SU₁ × I) ∪ (U₁ × {1})`.
  let K : Set (U₁ × I) :=
    (Set.univ ×ˢ ({0} : Set I)) ∪ (SU₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({1} : Set I))
  have hK_closed : IsClosed K :=
    ((isClosed_univ.prod isClosed_singleton).union (hSU₁_closed.prod isClosed_univ)).union
      (isClosed_univ.prod isClosed_singleton)
  let H₀_fun : K → X × X := fun p ↦ if p.1.2 = 0 then freePathEndpoints X (ψ p.1.1) else p.1.1.1
  have hH₀_zero : ∀ p : K, p.1.2 = 0 → H₀_fun p = freePathEndpoints X (ψ p.1.1) :=
    fun _ hp ↦ ite_eq_left hp
  have hH₀_one : ∀ p : K, p.1.2 = 1 → H₀_fun p = p.1.1.1 :=
    fun _ hp ↦ by simp [H₀_fun, hp, zero_ne_one.symm]
  have hH₀_mem : ∀ p : K, p.1.1 ∈ SU₁ → H₀_fun p = p.1.1.1 := fun p hp ↦ by
    dsimp [H₀_fun]; split_ifs
    · rw [hψ_ext ⟨p.1.1.1, hp⟩]; exact Prod.ext (hφ ⟨p.1.1.1, hp⟩).1 (hφ ⟨p.1.1.1, hp⟩).2
    · rfl
  have hH₀_cont : Continuous H₀_fun := by
    let C₁ : Set K := {p : K | p.1.2 = 0}; let C₂ : Set K := {p : K | p.1.1 ∈ SU₁}
    let C₃ : Set K := {p : K | p.1.2 = 1}
    have hC₁ : IsClosed C₁ :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have hC₂ : IsClosed C₂ := hSU₁_closed.preimage (continuous_fst.comp continuous_subtype_val)
    have hC₃ : IsClosed C₃ :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have hcov : C₁ ∪ C₂ ∪ C₃ = Set.univ := eq_univ_of_forall fun p ↦ by
      rcases p.2 with (⟨_, ht⟩ | ⟨hu, _⟩) | ⟨_, ht⟩
      · exact Or.inl (Or.inl (mem_singleton_iff.mp ht))
      · exact Or.inl (Or.inr hu)
      · exact Or.inr (mem_singleton_iff.mp ht)
    have hc₁ : ContinuousOn H₀_fun C₁ := ((freePathEndpoints X).continuous.comp
      (ψ.continuous.comp (continuous_fst.comp continuous_subtype_val))).continuousOn.congr hH₀_zero
    have hc₂ : ContinuousOn H₀_fun C₂ := (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)).continuousOn.congr hH₀_mem
    have hc₃ : ContinuousOn H₀_fun C₃ := (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)).continuousOn.congr hH₀_one
    rw [← continuousOn_univ, ← hcov]
    exact (hc₁.union_of_isClosed hc₂ hC₁ hC₂).union_of_isClosed hc₃ (hC₁.union hC₂) hC₃
  -- Step 3: extend `H₀_fun` via the ENR `X × X` and shrink via the tube lemma to `U ⊆ U₁`.
  obtain ⟨Ω', hΩ'_open, hKΩ', H_ext, hH_ext⟩ := exists_open_extension_enr
    (inferInstance : IsEuclideanNeighborhoodRetract (X × X)) hK_closed ⟨H₀_fun, hH₀_cont⟩
  obtain ⟨U₂, hU₂_open, hSU₁_U₂, hU₂_Ω'⟩ := exists_tube_subset_of_isOpen hΩ'_open
    ((subset_union_of_subset_left subset_union_right _).trans hKΩ')
  let U : Opens (X × X) := ⟨Subtype.val '' U₂, U₁.isOpen.isOpenMap_subtype_val U₂ hU₂_open⟩
  have hUU₁ : (U : Set (X × X)) ⊆ (U₁ : Set (X × X)) := by rintro _ ⟨u, -, rfl⟩; exact u.2
  let inclU : C(U, U₁) := ⟨Set.inclusion hUU₁, continuous_inclusion hUU₁⟩
  have hmem₂ : ∀ u : U, inclU u ∈ U₂ := fun u ↦ by
    obtain ⟨w, hw₂, hwu⟩ := u.2; exact (Subtype.ext hwu.symm : inclU u = w) ▸ hw₂
  let inclU₂ : C(U, U₂) := ⟨fun u ↦ ⟨inclU u, hmem₂ u⟩, inclU.continuous.subtype_mk hmem₂⟩
  let H_hom : ((freePathEndpoints X).comp (ψ.comp inclU)).Homotopy (subtypeVal (U : Set (X × X))) :=
    { toFun := fun p ↦ H_ext ⟨(inclU p.2, p.1), hU₂_Ω' ⟨(inclU₂ p.2).2, trivial⟩⟩
      continuous_toFun := H_ext.continuous.comp
        (((inclU.continuous.comp continuous_snd).prodMk continuous_fst).subtype_mk _)
      map_zero_left := fun u ↦ by
        have hk : (inclU u, (0 : I)) ∈ K := Or.inl (Or.inl ⟨trivial, mem_singleton 0⟩)
        exact (hH_ext ⟨(inclU u, 0), hk⟩).trans (hH₀_zero ⟨(inclU u, 0), hk⟩ rfl)
      map_one_left := fun u ↦ by
        have hk : (inclU u, (1 : I)) ∈ K := Or.inr ⟨trivial, mem_singleton 1⟩
        exact (hH_ext ⟨(inclU u, 1), hk⟩).trans (hH₀_one ⟨(inclU u, 1), hk⟩ rfl) }
  exact ⟨U, fun q hq ↦ ⟨⟨q, hSU₁ hq⟩, hSU₁_U₂ hq, rfl⟩, ψ.comp inclU, ⟨H_hom⟩⟩

/-- **Farber's ENR theorem**: for any Euclidean neighborhood retract `X`,
`topologicalComplexity X ≤ partitionTopologicalComplexity X`. -/
theorem topologicalComplexity_le_partitionTopologicalComplexity {X : Type*} [TopologicalSpace X]
    [IsEuclideanNeighborhoodRetract X] :
    topologicalComplexity X ≤ partitionTopologicalComplexity X := by
  have hcount : topologicalComplexityCount X ≤ partitionTopologicalComplexityCount X := by
    refine le_iInf₂ fun n ⟨P⟩ ↦ ?_
    choose U hSU hsec using fun i ↦
      hasHomotopySectionOn_open_of_locallyCompact (P.locallyCompact i) (P.rules i) (P.isRule i)
    exact (⟨U, fun q _ ↦ let ⟨i, hi⟩ := P.exists_mem_sets q; mem_iUnion.mpr ⟨i, hSU i hi⟩,
      hsec⟩ : SectionalCover (freePathEndpoints X) Set.univ n).sectionalCategoryCount_le
  rw [topologicalComplexity_def, sectionalCategory_def, ← topologicalComplexityCount_def,
    partitionTopologicalComplexity_def]
  exact tsub_le_tsub_right hcount 1

/-- For an ENR `X`, `partitionTopologicalComplexity X = topologicalComplexity X`. -/
theorem partitionTopologicalComplexity_eq_topologicalComplexity {X : Type*} [TopologicalSpace X]
    [hX : IsEuclideanNeighborhoodRetract X] :
    partitionTopologicalComplexity X = topologicalComplexity X := by
  have : LocallyCompactSpace X := hX.locallyCompactSpace
  exact le_antisymm partitionTopologicalComplexity_le_topologicalComplexity
    topologicalComplexity_le_partitionTopologicalComplexity

/-- **Recio-Mitter lower bound**: for any Euclidean neighborhood retract pseudometric space `X`,
`topologicalComplexity X ≤ geodesicComplexity X`. -/
theorem topologicalComplexity_le_geodesicComplexity {X : Type*} [PseudoMetricSpace X]
    [IsEuclideanNeighborhoodRetract X] :
    topologicalComplexity X ≤ geodesicComplexity X :=
  topologicalComplexity_le_partitionTopologicalComplexity.trans
    partitionTopologicalComplexity_le_geodesicComplexity

end ENRComparison

/-! ### 4. Similarity and Isometry Invariance -/

section SimilarityAndIsometry

private theorem continuous_of_dist_eq_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {c : ℝ} (hdist : ∀ x₁ x₂, dist (f x₁) (f x₂) = c * dist x₁ x₂) :
    Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  have hpos : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  refine ⟨ε / max c 1, div_pos hε hpos, fun y hy ↦ ?_⟩; rw [hdist]
  calc c * dist y x ≤ max c 1 * dist y x := mul_le_mul_of_nonneg_right (le_max_left c 1) dist_nonneg
    _ < max c 1 * (ε / max c 1) := mul_lt_mul_of_pos_left hy hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

private def homeomorphOfDistEqMul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ Y) {c : ℝ} (hc : 0 < c) (hdist : ∀ x₁ x₂, dist (e x₁) (e x₂) = c * dist x₁ x₂) :
    X ≃ₜ Y where
  toEquiv := e; continuous_toFun := continuous_of_dist_eq_mul hdist
  continuous_invFun := continuous_of_dist_eq_mul (c := c⁻¹) fun y₁ y₂ ↦ by
    have h := hdist (e.symm y₁) (e.symm y₂); simp only [Equiv.apply_symm_apply] at h
    change dist (e.symm y₁) (e.symm y₂) = c⁻¹ * dist y₁ y₂
    rw [h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private theorem geodesicComplexityCount_le_of_dist_eq_mul {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ Y) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ x₁ x₂, dist (e x₁) (e x₂) = c * dist x₁ x₂) :
    geodesicComplexityCount Y ≤ geodesicComplexityCount X := by
  let eH : X ≃ₜ Y := homeomorphOfDistEqMul e hc hdist
  let eProd : X × X ≃ₜ Y × Y := eH.prodCongr eH
  let post : C(C(I, X), C(I, Y)) :=
    ⟨fun γ ↦ (⟨eH, eH.continuous⟩ : C(X, Y)).comp γ, ContinuousMap.continuous_postcomp _⟩
  refine le_iInf₂ fun n ⟨P⟩ ↦ ?_
  let Q := P.toLocallyCompactPartition.mapHomeomorph eProd
  let back : ∀ i, C(Q.sets i, P.sets i) := fun i ↦
    have hmem : ∀ q : Q.sets i, eProd.symm q.1 ∈ P.sets i := fun q ↦ by
      obtain ⟨x, hx, hxq⟩ := (q.2 : q.1 ∈ eProd '' P.sets i); rw [← hxq, eProd.symm_apply_apply]
      exact hx
    ⟨fun q ↦ ⟨eProd.symm q.1, hmem q⟩,
      (eProd.symm.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  let G : GeodesicMotionPlanningPartition Y n :=
    { sets := Q.sets, pairwiseDisjoint := Q.pairwiseDisjoint, iUnion_eq := Q.iUnion_eq,
      locallyCompact := Q.locallyCompact, rules := fun i ↦ post.comp ((P.rules i).comp (back i)),
      isGeodesicRule := fun i ↦ ⟨fun q ↦ by
        have hq := (P.isGeodesicRule i).1 (back i q)
        change e (P.rules i (back i q) 0) = q.1.1 ∧ e (P.rules i (back i q) 1) = q.1.2
        rw [hq.1, hq.2]; exact ⟨e.apply_symm_apply q.1.1, e.apply_symm_apply q.1.2⟩,
      fun q ↦ mem_geodesicPaths_iff.mpr fun s t ↦ by
        have hgeo := mem_geodesicPaths_iff.mp ((P.isGeodesicRule i).2 (back i q)) s t
        change dist (e (P.rules i (back i q) s)) (e (P.rules i (back i q) t)) =
          |(s : ℝ) - t| * dist (e (P.rules i (back i q) 0)) (e (P.rules i (back i q) 1))
        rw [hdist, hdist, hgeo]; ring⟩ }
  exact G.geodesicComplexityCount_le

/-- **Similarity invariance of unnormalized geodesic complexity**. -/
theorem geodesicComplexityCount_eq_of_dist_eq_mul {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ Y) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ x₁ x₂, dist (e x₁) (e x₂) = c * dist x₁ x₂) :
    geodesicComplexityCount X = geodesicComplexityCount Y := by
  refine le_antisymm ?_ (geodesicComplexityCount_le_of_dist_eq_mul e hc hdist)
  refine geodesicComplexityCount_le_of_dist_eq_mul e.symm (inv_pos.mpr hc) fun y₁ y₂ ↦ ?_
  have h := hdist (e.symm y₁) (e.symm y₂); simp only [Equiv.apply_symm_apply] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- **Similarity invariance of normalized geodesic complexity**. -/
theorem geodesicComplexity_eq_of_dist_eq_mul {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ Y) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ x₁ x₂, dist (e x₁) (e x₂) = c * dist x₁ x₂) :
    geodesicComplexity X = geodesicComplexity Y := by
  rw [geodesicComplexity_def, geodesicComplexity_def,
    geodesicComplexityCount_eq_of_dist_eq_mul e hc hdist]

end SimilarityAndIsometry

end Topology

namespace IsometryEquiv

/-- **Isometry invariance of unnormalized geodesic complexity**. -/
theorem geodesicComplexityCount_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    Topology.geodesicComplexityCount X = Topology.geodesicComplexityCount Y :=
  Topology.geodesicComplexityCount_eq_of_dist_eq_mul e.toEquiv zero_lt_one fun x₁ x₂ ↦ by
    simpa using e.dist_eq x₁ x₂

/-- **Isometry invariance of normalized geodesic complexity**. -/
theorem geodesicComplexity_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    Topology.geodesicComplexity X = Topology.geodesicComplexity Y :=
  Topology.geodesicComplexity_eq_of_dist_eq_mul e.toEquiv zero_lt_one fun x₁ x₂ ↦ by
    simpa using e.dist_eq x₁ x₂

end IsometryEquiv

namespace Topology

/-! ### 5. Unique-Geodesic Automatic Continuity -/

section UniqueGeodesicContinuity

/-- **Automatic continuity at unique-geodesic pairs**: on a compact metric space `X`, any
geodesic selector `φ : S → C(I, X)` is continuous at every pair `q₀ ∈ S` joined by a unique
geodesic path in `X`. -/
theorem continuousAt_of_unique_geodesic {X : Type*} [MetricSpace X] [CompactSpace X]
    {S : Set (X × X)} {φ : S → C(I, X)} (hφ_end : ∀ q : S, φ q 0 = q.1.1 ∧ φ q 1 = q.1.2)
    (hφ_geo : ∀ q : S, φ q ∈ geodesicPaths X) {q₀ : S}
    (huniq : ∃! γ ∈ geodesicPaths X, γ 0 = q₀.1.1 ∧ γ 1 = q₀.1.2) : ContinuousAt φ q₀ := by
  -- Step 1: negate continuity at `q₀` and extract a subsequence outside a neighborhood `V`.
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]; intro u hu; by_contra hnot
  rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
  obtain ⟨V, hV_nhds, hV_freq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_not⟩ := extraction_of_frequently_atTop hV_freq
  -- Step 2: deduce compactness of `geodesicPaths X` via Arzelà--Ascoli and pass to a limit.
  let e : C(I, X) ≃ᵢ BoundedContinuousFunction I X :=
    ContinuousMap.isometryEquivBoundedOfCompact I X
  let A : Set (BoundedContinuousFunction I X) := e.symm ⁻¹' geodesicPaths X
  obtain ⟨D, hD⟩ := isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  have hA_equi : Equicontinuous (fun (f : A) (t : I) ↦ (f.1 : I → X) t) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ max D 0 * r) ?_ _ fun s t f ↦ ?_
    · have hc : Continuous fun r : ℝ ↦ max D 0 * r := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    · have hdist := mem_geodesicPaths_iff.mp
        (show f.1.toContinuousMap ∈ geodesicPaths X from f.2) s t
      have hbd : dist (f.1.toContinuousMap 0) (f.1.toContinuousMap 1) ≤ max D 0 :=
        (hD (mem_univ _) (mem_univ _)).trans (le_max_left D 0)
      change dist (f.1.toContinuousMap s) (f.1.toContinuousMap t) ≤ max D 0 * dist s t
      rw [hdist, Subtype.dist_eq, Real.dist_eq, mul_comm (max D 0)]
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have hA_comp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₁ A (isClosed_geodesicPaths.preimage e.symm.continuous)
      hA_equi
  have hG_comp : IsCompact (geodesicPaths X) :=
    (e.symm.surjective.image_preimage (geodesicPaths X)) ▸ hA_comp.image e.symm.continuous
  obtain ⟨γ_lim, hγ_mem, θ, hθ_mono, hθ_lim⟩ :=
    hG_comp.isSeqCompact (fun k ↦ hφ_geo (u (ψ k)))
  -- Step 3: match endpoints of `γ_lim` with `q₀` and contradict uniqueness of the geodesic.
  have hu_sub : Tendsto (fun k ↦ u (ψ (θ k))) atTop (𝓝 q₀) :=
    hu.comp (hψ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop)
  have heval : ∀ t : I, Continuous (fun γ : C(I, X) ↦ γ t) := fun t ↦
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  have h0_a := (heval 0).continuousAt.tendsto.comp hθ_lim
  have h0_b : Tendsto (fun k ↦ φ (u (ψ (θ k))) 0) atTop (𝓝 q₀.1.1) := by
    rw [show (fun k ↦ φ (u (ψ (θ k))) 0) = fun k ↦ (u (ψ (θ k))).1.1 from
      funext fun k ↦ (hφ_end (u (ψ (θ k)))).1]
    exact (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hu_sub
  have h1_a := (heval 1).continuousAt.tendsto.comp hθ_lim
  have h1_b : Tendsto (fun k ↦ φ (u (ψ (θ k))) 1) atTop (𝓝 q₀.1.2) := by
    rw [show (fun k ↦ φ (u (ψ (θ k))) 1) = fun k ↦ (u (ψ (θ k))).1.2 from
      funext fun k ↦ (hφ_end (u (ψ (θ k)))).2]
    exact (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hu_sub
  obtain ⟨γ₀, _, hγ₀_uniq⟩ := huniq
  have heq_lim := hγ₀_uniq γ_lim ⟨hγ_mem, tendsto_nhds_unique h0_a h0_b,
    tendsto_nhds_unique h1_a h1_b⟩
  have heq_q₀ := hγ₀_uniq (φ q₀) ⟨hφ_geo q₀, (hφ_end q₀).1, (hφ_end q₀).2⟩
  have hlim_q₀ : Tendsto (fun k ↦ φ (u (ψ (θ k)))) atTop (𝓝 (φ q₀)) :=
    (heq_lim.trans heq_q₀.symm) ▸ hθ_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_q₀.eventually hV_nhds)
  exact hψ_not (θ N) (hN N le_rfl)

end UniqueGeodesicContinuity

/-! ### 6. Positive and Negative Benchmark Witnesses -/

section Benchmarks

/-- Every locally compact real seminormed space has geodesic complexity `0`. -/
theorem geodesicComplexity_eq_zero_of_locallyCompact_normedSpace {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E] :
    geodesicComplexity E = 0 := by
  let P : GeodesicMotionPlanningPartition E 1 :=
    { sets := fun _ ↦ Set.univ
      pairwiseDisjoint := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      iUnion_eq := iUnion_const Set.univ
      locallyCompact := fun _ ↦ isOpen_univ.locallyCompactSpace
      rules := fun _ ↦ segmentPath.comp ⟨Subtype.val, continuous_subtype_val⟩,
      isGeodesicRule := fun _ ↦ ⟨fun q ↦ ⟨by simp, by simp⟩,
        fun q ↦ segmentPath_mem_geodesicPaths q.1⟩ }
  exact nonpos_iff_eq_zero.mp (by simpa using P.geodesicComplexity_le)

/-- Explicit benchmark on the Euclidean line: `geodesicComplexity ℝ = 0`. -/
@[simp, grind =]
theorem geodesicComplexity_real : geodesicComplexity ℝ = 0 :=
  geodesicComplexity_eq_zero_of_locallyCompact_normedSpace

/-- Any normed additive commutative group that is not locally compact has
`geodesicComplexity E = ⊤`. -/
theorem geodesicComplexity_eq_top_of_not_locallyCompactSpace {E : Type*} [NormedAddCommGroup E]
    (h : ¬ LocallyCompactSpace E) : geodesicComplexity E = ⊤ := by
  suffices hcount : geodesicComplexityCount E = ⊤ by rw [geodesicComplexity_def, hcount]; rfl
  rw [geodesicComplexityCount_def]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false, not_nonempty_iff]
  refine fun n ↦ ⟨fun P ↦ h ?_⟩
  -- Step 1: some locally closed partition piece `P.sets i` has nonempty interior in `E × E`.
  obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_isLocallyClosed
    (fun j ↦ isLocallyClosed_of_locallyCompactSpace (P.locallyCompact j)) P.iUnion_eq
  -- Step 2: translate a compact neighborhood of `p` in `P.sets i` to `0` to deduce `E × E` is LC.
  have hlc_prod : LocallyCompactSpace (E × E) := by
    obtain ⟨K, hK_nhds, -, hK_comp⟩ :=
      (P.locallyCompact i).local_compact_nhds ⟨p, interior_subset hp⟩ Set.univ Filter.univ_mem
    rw [nhds_subtype, mem_comap] at hK_nhds; obtain ⟨W, hW_nhds, hWK⟩ := hK_nhds
    have hK₀_nhds : Subtype.val '' K ∈ 𝓝 p := by
      refine Filter.mem_of_superset (inter_mem hW_nhds (isOpen_interior.mem_nhds hp)) ?_
      rintro q ⟨hqW, hqint⟩; exact ⟨⟨q, interior_subset hqint⟩, hWK hqW, rfl⟩
    let T : (E × E) ≃ₜ (E × E) := Homeomorph.subRight p
    have hK'_nhds : T '' (Subtype.val '' K) ∈ 𝓝 (0 : E × E) := by
      simpa [T, Homeomorph.subRight_apply] using T.isOpenMap.image_mem_nhds hK₀_nhds
    exact ((hK_comp.image continuous_subtype_val).image
      T.continuous).locallyCompactSpace_of_mem_nhds_of_addGroup hK'_nhds
  -- Step 3: pull local compactness back along the closed slice `x ↦ (x, 0)`.
  let f : E → E × E := fun x ↦ (x, 0)
  have hf_emb : Topology.IsEmbedding f :=
    Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  have hf : Topology.IsClosedEmbedding f :=
    { eq_induced := hf_emb.eq_induced, injective := hf_emb.injective
      isClosed_range := by
        have hrng : Set.range f = {q : E × E | q.2 = 0} := Set.ext fun ⟨x, y⟩ ↦
          ⟨fun ⟨z, hz⟩ ↦ (Prod.ext_iff.mp hz).2.symm, fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩⟩
        rw [hrng]; exact isClosed_eq continuous_snd continuous_const }
  exact hf.locallyCompactSpace

private noncomputable def unitAddCircleLift : AddCircle (1 : ℝ) → ℝ :=
  fun z ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)) z : ℝ)

private lemma continuousOn_unitAddCircleLift :
    ContinuousOn unitAddCircleLift
      {z : AddCircle (1 : ℝ) | z ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} := by
  intro z hz
  have hz' : z ≠ ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    have heq : ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub]; norm_num
    rwa [heq]
  exact (continuousAt_subtype_val.comp
    (AddCircle.continuousAt_equivIco (1 : ℝ) (-(1 / 2 : ℝ)) hz')).continuousWithinAt

private lemma abs_unitAddCircleLift_le_half (z : AddCircle (1 : ℝ)) :
    |unitAddCircleLift z| ≤ 1 / 2 := by
  have hz : unitAddCircleLift z ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
    (AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)) z).2
  rw [mem_Ico] at hz; exact abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩

private lemma isGeodesicRule_unitAddCircle_linear
    {E : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))} (f : C(E, ℝ))
    (hf_abs : ∀ q : E, |f q| ≤ 1 / 2)
    (hf_coe : ∀ q : E, (f q : AddCircle (1 : ℝ)) = q.1.2 - q.1.1) :
    ∃ φ : C(E, C(I, AddCircle (1 : ℝ))), IsGeodesicMotionPlanningRule φ := by
  let raw : C(E × I, AddCircle (1 : ℝ)) :=
    ⟨fun q ↦ q.1.1.1 + (((q.2 : ℝ) * f q.1 : ℝ) : AddCircle (1 : ℝ)),
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
        ((AddCircle.continuous_mk' 1).comp
          ((continuous_subtype_val.comp continuous_snd).mul (f.continuous.comp continuous_fst)))⟩
  have h0 : ∀ q : E, raw.curry q 0 = q.1.1 := fun q ↦ by
    change q.1.1 + (((0 : ℝ) * f q : ℝ) : AddCircle (1 : ℝ)) = q.1.1; simp
  have h1 : ∀ q : E, raw.curry q 1 = q.1.2 := fun q ↦ by
    change q.1.1 + (((1 : ℝ) * f q : ℝ) : AddCircle (1 : ℝ)) = q.1.2; simp [hf_coe q]
  refine ⟨raw.curry, fun q ↦ ⟨h0 q, h1 q⟩, fun q ↦ mem_geodesicPaths_iff.mpr fun s t ↦ ?_⟩
  have h01 : dist (raw.curry q 0) (raw.curry q 1) = |f q| := by
    rw [h0 q, h1 q, dist_eq_norm, norm_sub_rev, ← hf_coe q]
    exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hf_abs q)
  have hst_sub : |(s : ℝ) - t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
  have hst : |(s : ℝ) - t| * |f q| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one]
    exact (mul_le_mul hst_sub (hf_abs q) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [h01]
  change dist (q.1.1 + (((s : ℝ) * f q : ℝ) : AddCircle (1 : ℝ)))
      (q.1.1 + (((t : ℝ) * f q : ℝ) : AddCircle (1 : ℝ))) = |(s : ℝ) - t| * |f q|
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub, ← sub_mul,
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa [abs_mul] using hst),
    abs_mul]

/-- **Unit circle geodesic complexity benchmark**: `geodesicComplexity (AddCircle 1) = 1`. -/
@[simp, grind =]
theorem geodesicComplexity_unitAddCircle : geodesicComplexity (AddCircle (1 : ℝ)) = 1 := by
  -- Step 1: partition into antipodal locus `E₁` and open complement `E₀` for the upper bound `≤ 1`.
  let E₁ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    {p | p.2 - p.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}
  let E₀ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := E₁ᶜ
  have hE₁_closed : IsClosed E₁ := isClosed_eq (continuous_snd.sub continuous_fst) continuous_const
  have hE₀_open : IsOpen E₀ := hE₁_closed.isOpen_compl
  have hE₀_cont : Continuous (fun p : E₀ ↦ unitAddCircleLift (p.1.2 - p.1.1)) :=
    continuousOn_unitAddCircleLift.comp_continuous
      ((continuous_snd.sub continuous_fst).comp continuous_subtype_val) fun p ↦ p.2
  obtain ⟨φ₀, hφ₀⟩ := isGeodesicRule_unitAddCircle_linear ⟨_, hE₀_cont⟩
    (fun q ↦ abs_unitAddCircleLift_le_half _) fun q ↦ AddCircle.coe_equivIco
  obtain ⟨φ₁, hφ₁⟩ := isGeodesicRule_unitAddCircle_linear
    (ContinuousMap.const E₁ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) fun q ↦ q.2.symm
  let sets : Fin 2 → Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    fun i ↦ if i = 0 then E₀ else E₁
  let rules : ∀ i : Fin 2, C(sets i, C(I, AddCircle (1 : ℝ))) := fun i ↦
    if hi : i = 0 then
      have hm : ∀ q : sets i, q.1 ∈ E₀ := fun q ↦ by simpa [sets, hi] using q.2
      φ₀.comp ⟨fun q ↦ ⟨q.1, hm q⟩, continuous_subtype_val.subtype_mk hm⟩
    else
      have hm : ∀ q : sets i, q.1 ∈ E₁ := fun q ↦ by simpa [sets, hi] using q.2
      φ₁.comp ⟨fun q ↦ ⟨q.1, hm q⟩, continuous_subtype_val.subtype_mk hm⟩
  let P : GeodesicMotionPlanningPartition (AddCircle (1 : ℝ)) 2 :=
    { sets := sets, pairwiseDisjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change Disjoint E₀ E₁; exact disjoint_compl_left
        · change Disjoint E₁ E₀; exact disjoint_compl_right
        · exact (hij rfl).elim
      iUnion_eq := by
        ext p; simp only [sets, mem_iUnion, Fin.exists_fin_two, Fin.isValue, ↓reduceIte,
          Fin.one_eq_zero_iff, mem_univ, iff_true]; exact em' (p ∈ E₁)
      locallyCompact := fun i ↦ by
        fin_cases i; exacts [hE₀_open.locallyCompactSpace, hE₁_closed.locallyCompactSpace]
      rules := rules, isGeodesicRule := fun i ↦ by
        fin_cases i
        · refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;> dsimp only [rules] <;> split_ifs with h <;>
            first | exact hφ₀.1 _ | exact hφ₀.2 _ | exact False.elim (h rfl)
        · refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;> dsimp only [rules] <;> split_ifs with h <;>
            first | exact absurd h (by decide) | exact hφ₁.1 _ | exact hφ₁.2 _ }
  have hle : geodesicComplexity (AddCircle (1 : ℝ)) ≤ 1 :=
    P.geodesicComplexity_le.trans_eq (by
      have h2 : ((2 : ℕ) : ℕ∞) - ((1 : ℕ) : ℕ∞) = ((2 - 1 : ℕ) : ℕ∞) :=
        (ENat.natCast_sub 2 1).symm
      simpa only [Nat.cast_one] using h2.trans (by norm_num))
  -- Step 2: deduce the lower bound `1 ≤ GC` from `TC(S¹) = 1`.
  have hge : (1 : ℕ∞) ≤ geodesicComplexity (AddCircle (1 : ℝ)) := by
    by_contra hlt; rw [not_le] at hlt
    have h0 : geodesicComplexity (AddCircle (1 : ℝ)) = 0 := by
      cases hgc : geodesicComplexity (AddCircle (1 : ℝ)) with
      | top => exact (not_top_lt (hgc ▸ hlt)).elim
      | coe k =>
        rw [hgc] at hlt; have hk : k = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt); subst hk; rfl
    have htc0 := topologicalComplexity_eq_zero_of_geodesicComplexity_eq_zero h0
    have htc1 : topologicalComplexity (AddCircle (1 : ℝ)) = 1 := by
      have he := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toHomotopyEquiv
      rw [he.topologicalComplexity_eq, topologicalComplexity_circle]
    rw [htc1] at htc0; exact one_ne_zero htc0
  exact le_antisymm hle hge

end Benchmarks

end Topology
