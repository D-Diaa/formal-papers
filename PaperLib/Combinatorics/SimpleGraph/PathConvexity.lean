module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Order.Closure

import Mathlib.Tactic.FinCases

/-!
# Abstract Convexity Spaces and Path Convexities in Simple Graphs

This module develops abstract convexity spaces on arbitrary carriers and the unified
$\mathcal{P}$-path convexity framework on simple graphs `SimpleGraph V`, specialized to the
canonical geodesic, monophonic, and all-path systems:

1. **Abstract convexity spaces (`PaperLib.PathConvexity.IsConvexitySpace`, `closureOperator`)**:
   families `C : Set (Set V)` containing `∅` and `Set.univ` and closed under nonempty intersections
   (hence all `⋂₀ ℱ` via `⋂₀ ∅ = Set.univ`), equivalence with binary intersection closure on
   `[Finite V]`, and the associated hull `ClosureOperator (Set V)`.
2. **Path intervals, convex sets, and hulls (`PaperLib.SimpleGraph.pathInterval`,
   `PaperLib.SimpleGraph.IsPathConvex`, `PaperLib.SimpleGraph.pathConvexHull`)**: for
   `P : Set (GraphPath G)`, `pathInterval G P` adjoins vertices on paths in `P` with endpoints in
   `S`; its fixed points `pathConvexSets G P` form a convexity space whose hull
   `pathConvexHull G P` stabilizes within `Nat.card V - 2` steps on `[Finite V]`.
3. **Convexity sets and invariants (`PaperLib.SimpleGraph.IsPathIntervalSet`,
   `PaperLib.SimpleGraph.IsPathHullSet`, `PaperLib.SimpleGraph.pathConvexityNumber`,
   `PaperLib.SimpleGraph.pathIntervalNumber`, `PaperLib.SimpleGraph.pathHullNumber`,
   `PaperLib.SimpleGraph.pathGin`, `PaperLib.SimpleGraph.IsPathIntervalMonotone`)**: attainment,
   sharp bounds, `pathHullNumber ≤ pathIntervalNumber`, and fixed-point and monotonicity
   characterizations.
4. **Canonical path systems, dedicated all-path API, invariance, and benchmarks**: `allPaths`,
   `geodesicPaths`, and `monophonicPaths` (`geodesicPaths G ⊆ monophonicPaths G ⊆ allPaths G`),
   dedicated `allPath*` APIs, `G ≃g G'` invariance, `⊥` and `⊤` evaluations, and the $K_{2,3}$
   benchmark witnessing `pathGin = 2` for `geodesicPaths` versus one-step `allPathInterval`.

## Main declarations

- `PaperLib.PathConvexity.IsConvexitySpace`,
  `PaperLib.PathConvexity.isConvexitySpace_iff_inter_mem`,
  `PaperLib.PathConvexity.IsConvexitySpace.closureOperator`,
  `PaperLib.PathConvexity.isClosed_closureOperator_iff`
- `PaperLib.SimpleGraph.GraphPath`, `PaperLib.SimpleGraph.pathInterval`,
  `PaperLib.SimpleGraph.IsPathConvex`, `PaperLib.SimpleGraph.pathConvexSets`,
  `PaperLib.SimpleGraph.isConvexitySpace_pathConvexSets`, `PaperLib.SimpleGraph.pathConvexHull`,
  `PaperLib.SimpleGraph.exists_iterate_pathInterval_eq_pathConvexHull`
- `PaperLib.SimpleGraph.IsPathIntervalSet`, `PaperLib.SimpleGraph.IsPathHullSet`,
  `PaperLib.SimpleGraph.pathConvexityNumber`, `PaperLib.SimpleGraph.pathIntervalNumber`,
  `PaperLib.SimpleGraph.pathHullNumber`,
  `PaperLib.SimpleGraph.pathHullNumber_le_pathIntervalNumber`, `PaperLib.SimpleGraph.pathGin`,
  `PaperLib.SimpleGraph.pathGin_eq_sInf_iterate_eq`, `PaperLib.SimpleGraph.IsPathIntervalMonotone`
- `PaperLib.SimpleGraph.allPaths`, `PaperLib.SimpleGraph.geodesicPaths`,
  `PaperLib.SimpleGraph.monophonicPaths`,
  `PaperLib.SimpleGraph.geodesicPaths_subset_monophonicPaths`,
  `PaperLib.SimpleGraph.allPathInterval`, `PaperLib.SimpleGraph.IsAllPathConvex`,
  `PaperLib.SimpleGraph.allPathConvexSets`, `PaperLib.SimpleGraph.allPathConvexHull`,
  `PaperLib.SimpleGraph.IsAllPathIntervalSet`, `PaperLib.SimpleGraph.IsAllPathHullSet`,
  `PaperLib.SimpleGraph.allPathConvexityNumber`, `PaperLib.SimpleGraph.allPathIntervalNumber`,
  `PaperLib.SimpleGraph.allPathHullNumber`, `PaperLib.SimpleGraph.allPathGin`,
  `PaperLib.SimpleGraph.IsAllPathIntervalMonotone`
- `PaperLib.SimpleGraph.Iso.graphPathEquiv`, `PaperLib.SimpleGraph.Iso.allPathInterval_image`,
  `PaperLib.SimpleGraph.Iso.isAllPathConvex_image_iff`,
  `PaperLib.SimpleGraph.Iso.allPathConvexityNumber_eq`,
  `PaperLib.SimpleGraph.Iso.allPathIntervalNumber_eq`,
  `PaperLib.SimpleGraph.Iso.allPathHullNumber_eq`, `PaperLib.SimpleGraph.Iso.allPathGin_eq`,
  `PaperLib.SimpleGraph.notMem_pathInterval_geodesicPaths_k23`,
  `PaperLib.SimpleGraph.iterate_two_pathInterval_geodesicPaths_k23`,
  `PaperLib.SimpleGraph.not_isPathIntervalMonotone_geodesicPaths_k23`,
  `PaperLib.SimpleGraph.pathGin_geodesicPaths_k23_eq_two`
-/

public section

/-! ### 1. Abstract Convexity Spaces and Hull Closure Operators -/

namespace PaperLib.PathConvexity

section AbstractConvexitySpace

variable {V : Type*} {C ℱ : Set (Set V)} {A B S T : Set V}

/-- An abstract convexity space on `V` is a collection `C` of subsets of `V` containing `∅` and
`Set.univ` and closed under intersections of nonempty subfamilies. -/
@[expose] def IsConvexitySpace (C : Set (Set V)) : Prop :=
  ∅ ∈ C ∧ Set.univ ∈ C ∧ ∀ ℱ ⊆ C, ℱ.Nonempty → ⋂₀ ℱ ∈ C

theorem isConvexitySpace_def (C : Set (Set V)) :
    IsConvexitySpace C = (∅ ∈ C ∧ Set.univ ∈ C ∧ ∀ ℱ ⊆ C, ℱ.Nonempty → ⋂₀ ℱ ∈ C) := rfl
@[grind =] theorem isConvexitySpace_iff :
    IsConvexitySpace C ↔ ∅ ∈ C ∧ Set.univ ∈ C ∧ ∀ ℱ ⊆ C, ℱ.Nonempty → ⋂₀ ℱ ∈ C := Iff.rfl

/-- An abstract convexity space contains the empty set. -/
theorem IsConvexitySpace.empty_mem (hC : IsConvexitySpace C) : ∅ ∈ C := hC.1
/-- An abstract convexity space contains `Set.univ`. -/
theorem IsConvexitySpace.univ_mem (hC : IsConvexitySpace C) : Set.univ ∈ C := hC.2.1

/-- An abstract convexity space is closed under arbitrary set intersections `⋂₀ ℱ`, including
`ℱ = ∅` via `⋂₀ ∅ = Set.univ`. -/
theorem IsConvexitySpace.sInter_mem (hC : IsConvexitySpace C) (hℱ : ℱ ⊆ C) : ⋂₀ ℱ ∈ C := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simpa using hC.univ_mem
  · exact hC.2.2 ℱ hℱ hne

/-- An abstract convexity space is closed under binary intersections. -/
theorem IsConvexitySpace.inter_mem (hC : IsConvexitySpace C) (hA : A ∈ C) (hB : B ∈ C) :
    A ∩ B ∈ C := Set.sInter_pair A B ▸ hC.sInter_mem (Set.pair_subset hA hB)

/-- An abstract convexity space is closed under arbitrary indexed intersections. -/
theorem IsConvexitySpace.iInter_mem {ι : Sort*} (hC : IsConvexitySpace C) {f : ι → Set V}
    (hf : ∀ i, f i ∈ C) : (⋂ i, f i) ∈ C :=
  Set.sInter_range f ▸ hC.sInter_mem (Set.range_subset_iff.mpr hf)

/-- On a finite ground type, `C` is an abstract convexity space iff it contains `∅` and `Set.univ`
and is closed under binary intersections. -/
theorem isConvexitySpace_iff_inter_mem [Finite V] :
    IsConvexitySpace C ↔ ∅ ∈ C ∧ Set.univ ∈ C ∧ ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C := by
  refine ⟨fun hC ↦ ⟨hC.empty_mem, hC.univ_mem, fun _ hA _ hB ↦ hC.inter_mem hA hB⟩, ?_⟩
  rintro ⟨h0, huniv, hinter⟩
  have hall : ∀ 𝒢 : Set (Set V), 𝒢 ⊆ C → ⋂₀ 𝒢 ∈ C := fun 𝒢 ↦
    Set.Finite.induction_on 𝒢 𝒢.toFinite (fun _ ↦ by simpa using huniv)
      fun {D 𝒢'} _ _ ih h𝒢 ↦ Set.sInter_insert D 𝒢' ▸
        hinter D (h𝒢 (Set.mem_insert D 𝒢')) (⋂₀ 𝒢') (ih ((Set.subset_insert D 𝒢').trans h𝒢))
  exact ⟨h0, huniv, fun 𝒢 h𝒢 _ ↦ hall 𝒢 h𝒢⟩

/-- The convex hull closure operator associated to an abstract convexity space `C`, sending each
subset `S` to `⋂₀ {T ∈ C | S ⊆ T}`. -/
@[expose]
def IsConvexitySpace.closureOperator (hC : IsConvexitySpace C) : ClosureOperator (Set V) where
  toFun S := ⋂₀ {T ∈ C | S ⊆ T}
  monotone' _ _ h₁₂ := Set.sInter_subset_sInter fun _ hT ↦ ⟨hT.1, h₁₂.trans hT.2⟩
  le_closure' _ := Set.subset_sInter fun _ hT ↦ hT.2
  idempotent' _ := Set.Subset.antisymm
    (Set.sInter_subset_of_mem ⟨hC.sInter_mem fun _ hT ↦ hT.1, le_rfl⟩)
    (Set.subset_sInter fun _ hT ↦ hT.2)
  IsClosed S := S ∈ C
  isClosed_iff := ⟨fun hS ↦ Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨hS, le_rfl⟩)
      (Set.subset_sInter fun _ hT ↦ hT.2), fun h ↦ h ▸ hC.sInter_mem fun _ hT ↦ hT.1⟩

@[simp, grind =] theorem IsConvexitySpace.closureOperator_apply (hC : IsConvexitySpace C)
    (S : Set V) : hC.closureOperator S = ⋂₀ {T ∈ C | S ⊆ T} := rfl
@[simp, grind =] theorem isClosed_closureOperator_iff (hC : IsConvexitySpace C) :
    hC.closureOperator.IsClosed S ↔ S ∈ C := Iff.rfl

/-- Every hull `hC.closureOperator S` belongs to `C`. -/
theorem IsConvexitySpace.closureOperator_mem (hC : IsConvexitySpace C) (S : Set V) :
    hC.closureOperator S ∈ C :=
  (isClosed_closureOperator_iff hC).mp (hC.closureOperator.isClosed_closure S)
/-- Minimality of `hC.closureOperator S` among supersets of `S` in `C`. -/
theorem IsConvexitySpace.closureOperator_min (hC : IsConvexitySpace C) (hST : S ⊆ T)
    (hT : T ∈ C) : hC.closureOperator S ⊆ T :=
  hC.closureOperator.closure_min hST ((isClosed_closureOperator_iff hC).mpr hT)

end AbstractConvexitySpace

end PaperLib.PathConvexity

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.PathConvexity

/-! ### 2. Path-Collection Interval Operators, Convexity Spaces, and Iterated Hulls -/

section PathIntervalAndHull

variable {V : Type*} {G : SimpleGraph V}

/-- Bundled simple paths in `G`, carrying endpoints `u, w : V` and `p : G.Path u w`. -/
abbrev GraphPath (G : SimpleGraph V) : Type _ := Σ u w : V, G.Path u w

variable {P P₁ P₂ : Set (GraphPath G)} {S S₁ S₂ T : Set V} {v : V}

/-- The `P`-interval of `S ⊆ V` in `G` adjoins to `S` every vertex lying on the support of a path
in `P` whose start and end vertices both belong to `S`. -/
@[expose] def pathInterval (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) : Set V :=
  S ∪ {v | ∃ p ∈ P, p.1 ∈ S ∧ p.2.1 ∈ S ∧ v ∈ (p.2.2 : G.Walk p.1 p.2.1).support}

theorem pathInterval_def (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) :
    pathInterval G P S =
      S ∪ {v | ∃ p ∈ P, p.1 ∈ S ∧ p.2.1 ∈ S ∧ v ∈ (p.2.2 : G.Walk p.1 p.2.1).support} := rfl
@[grind =] theorem mem_pathInterval_iff :
    v ∈ pathInterval G P S ↔
      v ∈ S ∨ ∃ p ∈ P, p.1 ∈ S ∧ p.2.1 ∈ S ∧ v ∈ (p.2.2 : G.Walk p.1 p.2.1).support := Iff.rfl

/-- Every set is contained in its `P`-path interval. -/
theorem subset_pathInterval : S ⊆ pathInterval G P S := Set.subset_union_left
/-- The `P`-path interval operator is monotone with respect to vertex-set inclusion. -/
theorem pathInterval_mono : Monotone (pathInterval G P) := fun _ _ h₁₂ _ hv ↦
  hv.imp (fun h ↦ h₁₂ h) fun ⟨p, hp, hu, hw, hv⟩ ↦ ⟨p, hp, h₁₂ hu, h₁₂ hw, hv⟩
/-- Enlarging the path collection `P` enlarges `G.pathInterval P S`. -/
theorem pathInterval_mono_paths (hP : P₁ ⊆ P₂) (S : Set V) :
    pathInterval G P₁ S ⊆ pathInterval G P₂ S := fun _ hv ↦
  hv.imp_right fun ⟨p, hp, hu, hw, hv⟩ ↦ ⟨p, hP hp, hu, hw, hv⟩

@[simp] theorem pathInterval_empty (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathInterval G P ∅ = ∅ := by ext; simp [mem_pathInterval_iff]
@[simp] theorem pathInterval_univ (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathInterval G P Set.univ = Set.univ := Set.univ_subset_iff.mp subset_pathInterval
@[simp] theorem pathInterval_singleton (G : SimpleGraph V) (P : Set (GraphPath G)) (x : V) :
    pathInterval G P {x} = {x} := by
  refine Set.Subset.antisymm ?_ subset_pathInterval
  rintro v (rfl | ⟨⟨u, w, p⟩, _, hu, hw, hv⟩)
  · exact Set.mem_singleton v
  · dsimp only at hu hw hv
    rw [Set.mem_singleton_iff] at hu hw; subst hu hw; rw [p.loop_eq] at hv; simpa using hv

/-- Every subsingleton vertex set is fixed by `G.pathInterval P`. -/
theorem pathInterval_of_subsingleton (hS : S.Subsingleton) : pathInterval G P S = S := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp

/-- Membership in `G.pathInterval P S` is witnessed either by membership in `S` or by a path in `P`
between distinct endpoints in `S`. -/
theorem mem_pathInterval_iff_mem_or_exists_ne :
    v ∈ pathInterval G P S ↔
      v ∈ S ∨ ∃ p ∈ P, p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.1 ≠ p.2.1 ∧
        v ∈ (p.2.2 : G.Walk p.1 p.2.1).support := by
  rw [mem_pathInterval_iff]
  refine ⟨?_, Or.imp_right fun ⟨p, hp, hu, hw, _, hv⟩ ↦ ⟨p, hp, hu, hw, hv⟩⟩
  rintro (hv | ⟨⟨u, w, p⟩, hp, hu, hw, hv⟩)
  · exact Or.inl hv
  · dsimp only at hu hw hv
    by_cases hne : u = w
    · subst hne; rw [p.loop_eq] at hv
      have hvu : v = u := by simpa using hv
      exact Or.inl (hvu ▸ hu)
    · exact Or.inr ⟨⟨u, w, p⟩, hp, hu, hw, hne, hv⟩

/-- A subset `S ⊆ V` is `P`-path convex in `G` if `G.pathInterval P S = S`. -/
@[expose] def IsPathConvex (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) : Prop :=
  pathInterval G P S = S
/-- The family of all `P`-path convex subsets of `V` in `G`. -/
@[expose] def pathConvexSets (G : SimpleGraph V) (P : Set (GraphPath G)) : Set (Set V) :=
  {S | IsPathConvex G P S}

theorem isPathConvex_def (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) :
    IsPathConvex G P S = (pathInterval G P S = S) := rfl
theorem pathConvexSets_def (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathConvexSets G P = {S | IsPathConvex G P S} := rfl
@[simp, grind =] theorem mem_pathConvexSets_iff :
    S ∈ pathConvexSets G P ↔ IsPathConvex G P S := Iff.rfl
theorem isPathConvex_iff_subset : IsPathConvex G P S ↔ pathInterval G P S ⊆ S :=
  ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h subset_pathInterval⟩
theorem isPathConvex_iff_forall_mem_support :
    IsPathConvex G P S ↔
      ∀ p ∈ P, p.1 ∈ S → p.2.1 ∈ S → ∀ v ∈ (p.2.2 : G.Walk p.1 p.2.1).support, v ∈ S := by
  rw [isPathConvex_iff_subset, Set.subset_def]; simp only [mem_pathInterval_iff]
  exact ⟨fun h p hp hu hw v hv ↦ h v (Or.inr ⟨p, hp, hu, hw, hv⟩),
    fun h v hv ↦ hv.elim id fun ⟨p, hp, hu, hw, hv⟩ ↦ h p hp hu hw v hv⟩

@[simp] theorem isPathConvex_empty (G : SimpleGraph V) (P : Set (GraphPath G)) :
    IsPathConvex G P ∅ := pathInterval_empty G P
@[simp] theorem isPathConvex_univ (G : SimpleGraph V) (P : Set (GraphPath G)) :
    IsPathConvex G P Set.univ := pathInterval_univ G P
@[simp] theorem isPathConvex_singleton (G : SimpleGraph V) (P : Set (GraphPath G)) (x : V) :
    IsPathConvex G P {x} := pathInterval_singleton G P x
/-- Every subsingleton subset of `V` is `P`-path convex. -/
theorem isPathConvex_of_subsingleton (hS : S.Subsingleton) : IsPathConvex G P S :=
  pathInterval_of_subsingleton hS
/-- Binary intersections preserve `P`-path convexity. -/
theorem IsPathConvex.inter (h₁ : IsPathConvex G P S₁) (h₂ : IsPathConvex G P S₂) :
    IsPathConvex G P (S₁ ∩ S₂) :=
  isPathConvex_iff_subset.mpr <| Set.subset_inter
    ((pathInterval_mono Set.inter_subset_left).trans h₁.le)
    ((pathInterval_mono Set.inter_subset_right).trans h₂.le)
/-- Arbitrary intersections `⋂₀ ℱ` preserve `P`-path convexity. -/
theorem IsPathConvex.sInter {ℱ : Set (Set V)} (hℱ : ∀ S ∈ ℱ, IsPathConvex G P S) :
    IsPathConvex G P (⋂₀ ℱ) :=
  isPathConvex_iff_subset.mpr <| Set.subset_sInter fun S hS ↦
    (pathInterval_mono (Set.sInter_subset_of_mem hS)).trans (hℱ S hS).le
/-- Shrinking the path collection `P` preserves path convexity. -/
theorem IsPathConvex.anti_paths (hP : P₁ ⊆ P₂) (hS : IsPathConvex G P₂ S) :
    IsPathConvex G P₁ S := isPathConvex_iff_subset.mpr ((pathInterval_mono_paths hP S).trans hS.le)

/-- The family `G.pathConvexSets P` of `P`-path convex subsets forms an abstract convexity space on
`V`. -/
theorem isConvexitySpace_pathConvexSets (G : SimpleGraph V) (P : Set (GraphPath G)) :
    IsConvexitySpace (pathConvexSets G P) :=
  ⟨isPathConvex_empty G P, isPathConvex_univ G P, fun _ hℱ _ ↦ IsPathConvex.sInter hℱ⟩

/-- The `P`-path convex hull closure operator on `Set V`, sending `S` to the intersection of all
`P`-path convex supersets of `S`. -/
@[expose]
def pathConvexHull (G : SimpleGraph V) (P : Set (GraphPath G)) : ClosureOperator (Set V) :=
  (isConvexitySpace_pathConvexSets G P).closureOperator

theorem pathConvexHull_def (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathConvexHull G P = (isConvexitySpace_pathConvexSets G P).closureOperator := rfl
theorem pathConvexHull_apply (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) :
    pathConvexHull G P S = ⋂₀ {T | IsPathConvex G P T ∧ S ⊆ T} := rfl
/-- Every set is contained in its `P`-path convex hull. -/
theorem subset_pathConvexHull : S ⊆ pathConvexHull G P S := (pathConvexHull G P).le_closure S
/-- The `P`-path convex hull of any set is `P`-path convex. -/
theorem isPathConvex_pathConvexHull (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) :
    IsPathConvex G P (pathConvexHull G P S) :=
  (isConvexitySpace_pathConvexSets G P).closureOperator_mem S
/-- Minimality of `G.pathConvexHull P S` among `P`-path convex supersets of `S`. -/
theorem pathConvexHull_min (hST : S ⊆ T) (hT : IsPathConvex G P T) : pathConvexHull G P S ⊆ T :=
  (isConvexitySpace_pathConvexSets G P).closureOperator_min hST hT
/-- Enlarging `P` enlarges `G.pathConvexHull P S`. -/
theorem pathConvexHull_mono_paths (hP : P₁ ⊆ P₂) (S : Set V) :
    pathConvexHull G P₁ S ⊆ pathConvexHull G P₂ S :=
  pathConvexHull_min subset_pathConvexHull ((isPathConvex_pathConvexHull G P₂ S).anti_paths hP)

@[simp] theorem pathConvexHull_eq_self_iff : pathConvexHull G P S = S ↔ IsPathConvex G P S :=
  ⟨fun h ↦ h ▸ isPathConvex_pathConvexHull G P S,
    fun h ↦ Set.Subset.antisymm (pathConvexHull_min le_rfl h) subset_pathConvexHull⟩
/-- The one-step `P`-path interval of `S` lies inside `G.pathConvexHull P S`. -/
theorem pathInterval_subset_pathConvexHull : pathInterval G P S ⊆ pathConvexHull G P S :=
  (pathInterval_mono subset_pathConvexHull).trans (isPathConvex_pathConvexHull G P S).le
@[simp] theorem pathConvexHull_pathInterval (G : SimpleGraph V) (P : Set (GraphPath G))
    (S : Set V) :
    pathConvexHull G P (pathInterval G P S) = pathConvexHull G P S :=
  Set.Subset.antisymm
    (pathConvexHull_min pathInterval_subset_pathConvexHull (isPathConvex_pathConvexHull G P S))
    ((pathConvexHull G P).monotone subset_pathInterval)
@[simp] theorem pathConvexHull_empty (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathConvexHull G P ∅ = ∅ := pathConvexHull_eq_self_iff.mpr (isPathConvex_empty G P)
@[simp] theorem pathConvexHull_univ (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathConvexHull G P Set.univ = Set.univ :=
  pathConvexHull_eq_self_iff.mpr (isPathConvex_univ G P)
@[simp] theorem pathConvexHull_singleton (G : SimpleGraph V) (P : Set (GraphPath G)) (x : V) :
    pathConvexHull G P {x} = {x} := pathConvexHull_eq_self_iff.mpr (isPathConvex_singleton G P x)
/-- Every subsingleton set equals its `P`-path convex hull. -/
theorem pathConvexHull_of_subsingleton (hS : S.Subsingleton) : pathConvexHull G P S = S :=
  pathConvexHull_eq_self_iff.mpr (isPathConvex_of_subsingleton hS)

/-- Every set is contained in each iterated `P`-path interval `(G.pathInterval P)^[i] S`. -/
theorem subset_iterate_pathInterval (G : SimpleGraph V) (P : Set (GraphPath G)) (i : ℕ)
    (S : Set V) : S ⊆ (pathInterval G P)^[i] S := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans ((Function.iterate_succ_apply' (pathInterval G P) i S) ▸
      subset_pathInterval)
/-- Each step of `(G.pathInterval P)^[i] S` is extensive. -/
theorem iterate_pathInterval_le_succ (G : SimpleGraph V) (P : Set (GraphPath G)) (i : ℕ)
    (S : Set V) : (pathInterval G P)^[i] S ⊆ (pathInterval G P)^[i + 1] S := by
  rw [Function.iterate_succ_apply']; exact subset_pathInterval
/-- Iterated `P`-path intervals grow monotonically with the iteration count. -/
theorem iterate_pathInterval_mono_step {i j : ℕ} (hij : i ≤ j) (S : Set V) :
    (pathInterval G P)^[i] S ⊆ (pathInterval G P)^[j] S :=
  monotone_nat_of_le_succ (fun k ↦ iterate_pathInterval_le_succ G P k S) hij
/-- Every iterated `P`-path interval of `S` is contained in `G.pathConvexHull P S`. -/
theorem iterate_pathInterval_subset_pathConvexHull (G : SimpleGraph V) (P : Set (GraphPath G))
    (i : ℕ) (S : Set V) : (pathInterval G P)^[i] S ⊆ pathConvexHull G P S := by
  induction i with
  | zero => exact subset_pathConvexHull
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (pathInterval_mono ih).trans (isPathConvex_pathConvexHull G P S).le
/-- Stabilization of `(G.pathInterval P)^[i] S` at step `i + 1` implies `P`-path convexity. -/
theorem isPathConvex_of_iterate_pathInterval_eq_succ {i : ℕ}
    (h : (pathInterval G P)^[i] S = (pathInterval G P)^[i + 1] S) :
    IsPathConvex G P ((pathInterval G P)^[i] S) :=
  (h.trans (Function.iterate_succ_apply' (pathInterval G P) i S)).symm
/-- Stabilization at step `i + 1` identifies `G.pathConvexHull P S` with `(G.pathInterval P)^[i] S`.
-/
theorem pathConvexHull_eq_of_iterate_pathInterval_eq_succ {i : ℕ}
    (h : (pathInterval G P)^[i] S = (pathInterval G P)^[i + 1] S) :
    pathConvexHull G P S = (pathInterval G P)^[i] S :=
  Set.Subset.antisymm
    (pathConvexHull_min (subset_iterate_pathInterval G P i S)
      (isPathConvex_of_iterate_pathInterval_eq_succ h))
    (iterate_pathInterval_subset_pathConvexHull G P i S)
theorem pathConvexHull_eq_iterate_iff_iterate_eq_succ {i : ℕ} :
    pathConvexHull G P S = (pathInterval G P)^[i] S ↔
      (pathInterval G P)^[i] S = (pathInterval G P)^[i + 1] S := by
  refine ⟨fun h ↦ ?_, pathConvexHull_eq_of_iterate_pathInterval_eq_succ⟩
  rw [Function.iterate_succ_apply', ← h]; exact (isPathConvex_pathConvexHull G P S).symm

/-- On `[Finite V]`, `Nat.card V - 2` iterations of `G.pathInterval P` suffice uniformly to compute
`G.pathConvexHull P S` for every `S : Set V`. -/
theorem pathConvexHull_eq_iterate_sub_two_natCard [Finite V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) (S : Set V) :
    pathConvexHull G P S = (pathInterval G P)^[Nat.card V - 2] S := by
  by_cases hsub : S.Subsingleton
  · exact Set.Subset.antisymm ((pathConvexHull_of_subsingleton hsub).le.trans
      (subset_iterate_pathInterval G P _ S)) (iterate_pathInterval_subset_pathConvexHull G P _ S)
  · have hcardS : 2 ≤ S.ncard :=
      Set.one_lt_ncard_iff_nontrivial.mpr (Set.not_subsingleton_iff.mp hsub)
    have hcardV : 2 ≤ Nat.card V :=
      hcardS.trans ((Set.ncard_le_ncard (Set.subset_univ S)).trans_eq (Set.ncard_univ V))
    suffices ∃ k ≤ Nat.card V - 2, (pathInterval G P)^[k] S = (pathInterval G P)^[k + 1] S by
      rcases this with ⟨k, hk, heq⟩
      exact Set.Subset.antisymm ((pathConvexHull_eq_of_iterate_pathInterval_eq_succ heq).le.trans
        (iterate_pathInterval_mono_step hk S)) (iterate_pathInterval_subset_pathConvexHull G P _ S)
    by_contra! hne
    have hgrow : ∀ m ≤ Nat.card V - 2 + 1, 2 + m ≤ ((pathInterval G P)^[m] S).ncard := by
      intro m hm; induction m with
      | zero => simpa using hcardS
      | succ m ih =>
        have hlt := Set.ncard_lt_ncard (ssubset_of_subset_of_ne
          (iterate_pathInterval_le_succ G P m S) (hne m (Nat.le_of_succ_le_succ hm)))
        have ih' := ih (Nat.le_of_succ_le hm); omega
    have htop := hgrow (Nat.card V - 2 + 1) le_rfl
    have hbound : ((pathInterval G P)^[Nat.card V - 2 + 1] S).ncard ≤ Nat.card V :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ V)
    omega

/-- On `[Finite V]`, `G.pathInterval P` stabilizes uniformly to `G.pathConvexHull P` in at most
`Nat.card V` iterations. -/
theorem exists_iterate_pathInterval_eq_pathConvexHull [Finite V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) :
    ∃ i ≤ Nat.card V, ∀ S : Set V, pathConvexHull G P S = (pathInterval G P)^[i] S :=
  ⟨Nat.card V - 2, Nat.sub_le _ _, pathConvexHull_eq_iterate_sub_two_natCard G P⟩

end PathIntervalAndHull

/-! ### 3. Path Interval Sets, Hull Sets, and Numerical Convexity Parameters -/

section Parameters

variable {V : Type*} {G : SimpleGraph V} {P P₁ P₂ : Set (GraphPath G)} {S : Set V}

/-- A subset `S ⊆ V` is a `P`-path interval set if `G.pathInterval P S = Set.univ`. -/
@[expose] def IsPathIntervalSet (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) : Prop :=
  pathInterval G P S = Set.univ
/-- A subset `S ⊆ V` is a `P`-path hull set if `G.pathConvexHull P S = Set.univ`. -/
@[expose] def IsPathHullSet (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) : Prop :=
  pathConvexHull G P S = Set.univ

theorem isPathIntervalSet_def (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) :
    IsPathIntervalSet G P S = (pathInterval G P S = Set.univ) := rfl
theorem isPathHullSet_def (G : SimpleGraph V) (P : Set (GraphPath G)) (S : Set V) :
    IsPathHullSet G P S = (pathConvexHull G P S = Set.univ) := rfl
@[simp] theorem isPathIntervalSet_univ (G : SimpleGraph V) (P : Set (GraphPath G)) :
    IsPathIntervalSet G P Set.univ := pathInterval_univ G P
@[simp] theorem isPathHullSet_univ (G : SimpleGraph V) (P : Set (GraphPath G)) :
    IsPathHullSet G P Set.univ := pathConvexHull_univ G P

/-- Every `P`-path interval set is a `P`-path hull set. -/
theorem IsPathIntervalSet.isPathHullSet (hS : IsPathIntervalSet G P S) : IsPathHullSet G P S :=
  Set.univ_subset_iff.mp (hS.symm.le.trans pathInterval_subset_pathConvexHull)
/-- Enlarging `P` preserves `P`-path interval sets. -/
theorem IsPathIntervalSet.mono_paths (hP : P₁ ⊆ P₂) (hS : IsPathIntervalSet G P₁ S) :
    IsPathIntervalSet G P₂ S := Set.univ_subset_iff.mp (hS.symm.le.trans
      (pathInterval_mono_paths hP S))
/-- Enlarging `P` preserves `P`-path hull sets. -/
theorem IsPathHullSet.mono_paths (hP : P₁ ⊆ P₂) (hS : IsPathHullSet G P₁ S) :
    IsPathHullSet G P₂ S := Set.univ_subset_iff.mp (hS.symm.le.trans
      (pathConvexHull_mono_paths hP S))
/-- On `[Nonempty V]`, every `P`-path hull set is nonempty. -/
theorem IsPathHullSet.nonempty [Nonempty V] (hS : IsPathHullSet G P S) : S.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; rintro rfl
  exact Set.empty_ne_univ ((pathConvexHull_empty G P).symm.trans hS)
/-- On `[Nonempty V]`, every `P`-path interval set is nonempty. -/
theorem IsPathIntervalSet.nonempty [Nonempty V] (hS : IsPathIntervalSet G P S) : S.Nonempty :=
  hS.isPathHullSet.nonempty
/-- On `[Nontrivial V]`, every `P`-path hull set has at least two distinct elements. -/
theorem IsPathHullSet.nontrivial [Nontrivial V] (hS : IsPathHullSet G P S) : S.Nontrivial := by
  rw [← Set.not_subsingleton_iff]; intro hsub
  have huniv : S = Set.univ := (pathConvexHull_of_subsingleton hsub).symm.trans hS
  rw [huniv] at hsub; exact not_subsingleton V (Set.subsingleton_univ_iff.mp hsub)
/-- On `[Nontrivial V]`, every `P`-path interval set has at least two distinct elements. -/
theorem IsPathIntervalSet.nontrivial [Nontrivial V] (hS : IsPathIntervalSet G P S) :
    S.Nontrivial := hS.isPathHullSet.nontrivial

/-- The `P`-path convexity number `con_P(G)` of `G`. -/
@[expose] noncomputable def pathConvexityNumber (G : SimpleGraph V) (P : Set (GraphPath G)) : ℕ :=
  sSup (Set.ncard '' {S : Set V | IsPathConvex G P S ∧ S ≠ Set.univ})
/-- The `P`-path interval number `in_P(G)` of `G`. -/
@[expose] noncomputable def pathIntervalNumber (G : SimpleGraph V) (P : Set (GraphPath G)) : ℕ :=
  sInf (Set.ncard '' {S : Set V | IsPathIntervalSet G P S})
/-- The `P`-path hull number `h_P(G)` of `G`. -/
@[expose] noncomputable def pathHullNumber (G : SimpleGraph V) (P : Set (GraphPath G)) : ℕ :=
  sInf (Set.ncard '' {S : Set V | IsPathHullSet G P S})
/-- The `P`-path iteration number `gin_P(G)` of `G`. -/
@[expose] noncomputable def pathGin (G : SimpleGraph V) (P : Set (GraphPath G)) : ℕ :=
  sInf {i : ℕ | ∀ S : Set V, pathConvexHull G P S = (pathInterval G P)^[i] S}
/-- `P`-path interval monotonicity (`G.pathGin P ≤ 1`). -/
@[expose]
def IsPathIntervalMonotone (G : SimpleGraph V) (P : Set (GraphPath G)) : Prop := (pathGin G) P ≤ 1

theorem pathConvexityNumber_def (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathConvexityNumber G P =
      sSup (Set.ncard '' {S : Set V | IsPathConvex G P S ∧ S ≠ Set.univ}) := rfl
theorem pathIntervalNumber_def (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathIntervalNumber G P = sInf (Set.ncard '' {S : Set V | IsPathIntervalSet G P S}) := rfl
theorem pathHullNumber_def (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathHullNumber G P = sInf (Set.ncard '' {S : Set V | IsPathHullSet G P S}) := rfl
theorem pathGin_def (G : SimpleGraph V) (P : Set (GraphPath G)) :
    (pathGin G) P = sInf {i : ℕ | ∀ S : Set V, pathConvexHull G P S = (pathInterval G P)^[i] S} :=
  rfl
theorem isPathIntervalMonotone_def (G : SimpleGraph V) (P : Set (GraphPath G)) :
    IsPathIntervalMonotone G P = ((pathGin G) P ≤ 1) := rfl

/-- Proper `P`-path convex sets on `[Finite V]` have size at most `G.pathConvexityNumber P`. -/
theorem ncard_le_pathConvexityNumber [Finite V] (hS : IsPathConvex G P S) (hne : S ≠ Set.univ) :
    S.ncard ≤ pathConvexityNumber G P := by
  refine le_csSup ⟨Nat.card V, ?_⟩ ⟨S, ⟨hS, hne⟩, rfl⟩
  rintro _ ⟨T, _, rfl⟩; exact (Set.ncard_le_ncard (Set.subset_univ T)).trans_eq (Set.ncard_univ V)
/-- Attainment of `G.pathConvexityNumber P` on `[Finite V] [Nonempty V]`. -/
theorem exists_isPathConvex_ne_univ_ncard_eq [Finite V] [Nonempty V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) :
    ∃ S : Set V, IsPathConvex G P S ∧ S ≠ Set.univ ∧ S.ncard = pathConvexityNumber G P := by
  have hne : (Set.ncard '' {S : Set V | IsPathConvex G P S ∧ S ≠ Set.univ}).Nonempty :=
    ⟨(∅ : Set V).ncard, ∅, ⟨isPathConvex_empty G P, Set.empty_ne_univ⟩, rfl⟩
  have hbdd : BddAbove (Set.ncard '' {S : Set V | IsPathConvex G P S ∧ S ≠ Set.univ}) :=
    ⟨Nat.card V, by rintro _ ⟨T, _, rfl⟩; exact (Set.ncard_le_ncard
      (Set.subset_univ T)).trans_eq (Set.ncard_univ V)⟩
  rcases Nat.sSup_mem hne hbdd with ⟨S, ⟨hS, hSne⟩, hcard⟩; exact ⟨S, hS, hSne, hcard⟩
/-- Strict upper bound `G.pathConvexityNumber P < Nat.card V` on `[Finite V] [Nonempty V]`. -/
theorem pathConvexityNumber_lt_natCard [Finite V] [Nonempty V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) : pathConvexityNumber G P < Nat.card V := by
  rcases exists_isPathConvex_ne_univ_ncard_eq G P with ⟨S, _, hSne, hcard⟩
  rw [← hcard, ← Set.ncard_univ V]; exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hSne)
/-- Lower bound `1 ≤ G.pathConvexityNumber P` on `[Finite V] [Nontrivial V]`. -/
theorem one_le_pathConvexityNumber [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) : 1 ≤ pathConvexityNumber G P := by
  rcases exists_pair_ne V with ⟨x, y, hxy⟩
  have hne : ({x} : Set V) ≠ Set.univ := fun h ↦
    hxy.symm (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ y))
  simpa using ncard_le_pathConvexityNumber (isPathConvex_singleton G P x) hne
/-- Anti-monotonicity of `pathConvexityNumber` in `P` on `[Finite V]`. -/
theorem pathConvexityNumber_anti_paths [Finite V] (hP : P₁ ⊆ P₂) :
    pathConvexityNumber G P₂ ≤ pathConvexityNumber G P₁ := by
  by_cases hV : Nonempty V
  · rcases exists_isPathConvex_ne_univ_ncard_eq G P₂ with ⟨S, hS, hSne, hcard⟩
    exact hcard ▸ ncard_le_pathConvexityNumber (hS.anti_paths hP) hSne
  · rw [not_nonempty_iff] at hV
    have hemp : ∀ P' : Set (GraphPath G),
        {S : Set V | IsPathConvex G P' S ∧ S ≠ Set.univ} = ∅ := fun P' ↦ by
      ext S; simp [Set.eq_empty_of_isEmpty S, Set.eq_empty_of_isEmpty (Set.univ : Set V)]
    simp [pathConvexityNumber_def, hemp]

/-- Every `P`-path interval set has `ncard` at least `G.pathIntervalNumber P`. -/
theorem pathIntervalNumber_le_ncard (hS : IsPathIntervalSet G P S) :
    pathIntervalNumber G P ≤ S.ncard := Nat.sInf_le ⟨S, hS, rfl⟩
/-- Attainment of `G.pathIntervalNumber P` by a finite `P`-path interval set on `[Finite V]`. -/
theorem exists_isPathIntervalSet_ncard_eq [Finite V] (G : SimpleGraph V) (P : Set (GraphPath G)) :
    ∃ S : Set V, S.Finite ∧ IsPathIntervalSet G P S ∧ S.ncard = pathIntervalNumber G P := by
  rcases Nat.sInf_mem (s := Set.ncard '' {S : Set V | IsPathIntervalSet G P S})
    ⟨_, Set.univ, isPathIntervalSet_univ G P, rfl⟩ with ⟨S, hS, hcard⟩
  exact ⟨S, Set.toFinite S, hS, hcard⟩
/-- Upper bound `G.pathIntervalNumber P ≤ Nat.card V`. -/
theorem pathIntervalNumber_le_natCard (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathIntervalNumber G P ≤ Nat.card V :=
  (pathIntervalNumber_le_ncard (isPathIntervalSet_univ G P)).trans_eq (Set.ncard_univ V)
/-- Lower bound `1 ≤ G.pathIntervalNumber P` on `[Finite V] [Nonempty V]`. -/
theorem one_le_pathIntervalNumber [Finite V] [Nonempty V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) : 1 ≤ pathIntervalNumber G P := by
  rcases exists_isPathIntervalSet_ncard_eq G P with ⟨S, hSfin, hS, hcard⟩
  exact hcard ▸ hS.nonempty.ncard_pos hSfin
/-- Lower bound `2 ≤ G.pathIntervalNumber P` on `[Finite V] [Nontrivial V]`. -/
theorem two_le_pathIntervalNumber [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) : 2 ≤ pathIntervalNumber G P := by
  rcases exists_isPathIntervalSet_ncard_eq G P with ⟨S, _, hS, hcard⟩
  exact hcard ▸ Set.one_lt_ncard_iff_nontrivial.mpr hS.nontrivial
/-- Anti-monotonicity of `pathIntervalNumber` in `P` on `[Finite V]`. -/
theorem pathIntervalNumber_anti_paths [Finite V] (hP : P₁ ⊆ P₂) :
    pathIntervalNumber G P₂ ≤ pathIntervalNumber G P₁ := by
  rcases exists_isPathIntervalSet_ncard_eq G P₁ with ⟨S, _, hS, hcard⟩
  exact hcard ▸ pathIntervalNumber_le_ncard (hS.mono_paths hP)

/-- Every `P`-path hull set has `ncard` at least `G.pathHullNumber P`. -/
theorem pathHullNumber_le_ncard (hS : IsPathHullSet G P S) :
    pathHullNumber G P ≤ S.ncard := Nat.sInf_le ⟨S, hS, rfl⟩
/-- Attainment of `G.pathHullNumber P` by a finite `P`-path hull set on `[Finite V]`. -/
theorem exists_isPathHullSet_ncard_eq [Finite V] (G : SimpleGraph V) (P : Set (GraphPath G)) :
    ∃ S : Set V, S.Finite ∧ IsPathHullSet G P S ∧ S.ncard = pathHullNumber G P := by
  rcases Nat.sInf_mem (s := Set.ncard '' {S : Set V | IsPathHullSet G P S})
    ⟨_, Set.univ, isPathHullSet_univ G P, rfl⟩ with ⟨S, hS, hcard⟩
  exact ⟨S, Set.toFinite S, hS, hcard⟩
/-- Upper bound `G.pathHullNumber P ≤ Nat.card V`. -/
theorem pathHullNumber_le_natCard (G : SimpleGraph V) (P : Set (GraphPath G)) :
    pathHullNumber G P ≤ Nat.card V :=
  (pathHullNumber_le_ncard (isPathHullSet_univ G P)).trans_eq (Set.ncard_univ V)
/-- Lower bound `1 ≤ G.pathHullNumber P` on `[Finite V] [Nonempty V]`. -/
theorem one_le_pathHullNumber [Finite V] [Nonempty V] (G : SimpleGraph V) (P : Set (GraphPath G)) :
    1 ≤ pathHullNumber G P := by
  rcases exists_isPathHullSet_ncard_eq G P with ⟨S, hSfin, hS, hcard⟩
  exact hcard ▸ hS.nonempty.ncard_pos hSfin
/-- Lower bound `2 ≤ G.pathHullNumber P` on `[Finite V] [Nontrivial V]`. -/
theorem two_le_pathHullNumber [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) :
    2 ≤ pathHullNumber G P := by
  rcases exists_isPathHullSet_ncard_eq G P with ⟨S, _, hS, hcard⟩
  exact hcard ▸ Set.one_lt_ncard_iff_nontrivial.mpr hS.nontrivial
/-- Fundamental inequality `G.pathHullNumber P ≤ G.pathIntervalNumber P` on `[Finite V]`. -/
theorem pathHullNumber_le_pathIntervalNumber [Finite V] (G : SimpleGraph V)
    (P : Set (GraphPath G)) :
    pathHullNumber G P ≤ pathIntervalNumber G P := by
  rcases exists_isPathIntervalSet_ncard_eq G P with ⟨S, _, hS, hcard⟩
  exact hcard ▸ pathHullNumber_le_ncard hS.isPathHullSet
/-- Anti-monotonicity of `pathHullNumber` in `P` on `[Finite V]`. -/
theorem pathHullNumber_anti_paths [Finite V] (hP : P₁ ⊆ P₂) :
    pathHullNumber G P₂ ≤ pathHullNumber G P₁ := by
  rcases exists_isPathHullSet_ncard_eq G P₁ with ⟨S, _, hS, hcard⟩
  exact hcard ▸ pathHullNumber_le_ncard (hS.mono_paths hP)

/-- Attainment of `G.pathGin P` on `[Finite V]`. -/
theorem pathConvexHull_eq_iterate_pathGin [Finite V] (G : SimpleGraph V) (P : Set (GraphPath G))
    (S : Set V) : pathConvexHull G P S = (pathInterval G P)^[(pathGin G) P] S := by
  rcases exists_iterate_pathInterval_eq_pathConvexHull G P with ⟨i, _, hi⟩
  exact (Nat.sInf_mem (s := {j : ℕ | ∀ T, pathConvexHull G P T = (pathInterval G P)^[j] T})
    ⟨i, hi⟩) S
/-- Upper bound criterion for `G.pathGin P` on `[Finite V]`. -/
theorem pathGin_le_iff [Finite V] {k : ℕ} :
    (pathGin G) P ≤ k ↔ ∀ S : Set V, pathConvexHull G P S = (pathInterval G P)^[k] S :=
  ⟨fun hk S ↦ Set.Subset.antisymm ((pathConvexHull_eq_iterate_pathGin G P S).le.trans
    (iterate_pathInterval_mono_step hk S)) (iterate_pathInterval_subset_pathConvexHull G P k S),
    fun hk ↦ Nat.sInf_le hk⟩
/-- Refined bound `G.pathGin P ≤ Nat.card V - 2` on `[Finite V]`. -/
theorem pathGin_le_sub_two_natCard [Finite V] (G : SimpleGraph V) (P : Set (GraphPath G)) :
    (pathGin G) P ≤ Nat.card V - 2 :=
  pathGin_le_iff.mpr (pathConvexHull_eq_iterate_sub_two_natCard G P)
/-- Upper bound `G.pathGin P ≤ Nat.card V` on `[Finite V]`. -/
theorem pathGin_le_natCard [Finite V] (G : SimpleGraph V) (P : Set (GraphPath G)) :
    (pathGin G) P ≤ Nat.card V := (pathGin_le_sub_two_natCard G P).trans (Nat.sub_le _ _)
/-- Fixed-point characterization of `G.pathGin P`. -/
theorem pathGin_eq_sInf_iterate_eq (G : SimpleGraph V) (P : Set (GraphPath G)) :
    (pathGin G) P =
      sInf {i : ℕ | ∀ S : Set V, (pathInterval G P)^[i] S = (pathInterval G P)^[i + 1] S} := by
  rw [pathGin_def]; congr 1; ext i
  exact forall_congr' fun _ ↦ pathConvexHull_eq_iterate_iff_iterate_eq_succ
/-- `G` is `P`-path interval monotone iff `G.pathConvexHull P S = G.pathInterval P S` for all `S`.
-/
theorem isPathIntervalMonotone_iff_forall_pathConvexHull_eq_pathInterval [Finite V] :
    IsPathIntervalMonotone G P ↔ ∀ S : Set V, pathConvexHull G P S = pathInterval G P S := by
  rw [isPathIntervalMonotone_def, pathGin_le_iff]; rfl
/-- `G` is `P`-path interval monotone iff every `G.pathInterval P S` is `P`-path convex. -/
theorem isPathIntervalMonotone_iff_forall_isPathConvex_pathInterval [Finite V] :
    IsPathIntervalMonotone G P ↔ ∀ S : Set V, IsPathConvex G P (pathInterval G P S) := by
  rw [isPathIntervalMonotone_iff_forall_pathConvexHull_eq_pathInterval]
  refine ⟨fun h S ↦ h S ▸ isPathConvex_pathConvexHull G P S, fun h S ↦ ?_⟩
  rw [← pathConvexHull_pathInterval G P S, pathConvexHull_eq_self_iff.mpr (h S)]
/-- Under `P`-path interval monotonicity on `[Finite V]`, `pathHullNumber = pathIntervalNumber`. -/
theorem IsPathIntervalMonotone.pathHullNumber_eq_pathIntervalNumber [Finite V]
    (h : IsPathIntervalMonotone G P) : pathHullNumber G P = pathIntervalNumber G P := by
  have heq := isPathIntervalMonotone_iff_forall_pathConvexHull_eq_pathInterval.mp h
  simp only [pathHullNumber_def, pathIntervalNumber_def, isPathHullSet_def, isPathIntervalSet_def,
    heq]

end Parameters

/-! ### 4. Canonical Path Collections, Dedicated All-Path API, and Isomorphism Invariance -/

section CanonicalCollections

variable {V : Type*} {G : SimpleGraph V} {S S₁ S₂ T : Set V} {v : V}

/-- The canonical collection of all simple paths in `G`. -/
@[expose] def allPaths (G : SimpleGraph V) : Set (GraphPath G) := Set.univ
/-- The canonical collection of geodesic (shortest) simple paths in `G`. -/
@[expose] def geodesicPaths (G : SimpleGraph V) : Set (GraphPath G) :=
  {p | (p.2.2 : G.Walk p.1 p.2.1).length = G.dist p.1 p.2.1}
/-- The canonical collection of monophonic (induced / chordless) simple paths in `G`. -/
@[expose] def monophonicPaths (G : SimpleGraph V) : Set (GraphPath G) :=
  {p | ∀ u ∈ (p.2.2 : G.Walk p.1 p.2.1).support, ∀ v ∈ (p.2.2 : G.Walk p.1 p.2.1).support,
    G.Adj u v → s(u, v) ∈ (p.2.2 : G.Walk p.1 p.2.1).edges}

theorem allPaths_def (G : SimpleGraph V) : (allPaths G) = Set.univ := rfl
@[simp] theorem mem_allPaths (G : SimpleGraph V) (p : (GraphPath G)) : p ∈ (allPaths G) := trivial
theorem geodesicPaths_def (G : SimpleGraph V) :
    (geodesicPaths G) = {p | (p.2.2 : G.Walk p.1 p.2.1).length = G.dist p.1 p.2.1} := rfl
@[simp, grind =] theorem mem_geodesicPaths_iff {p : (GraphPath G)} :
    p ∈ (geodesicPaths G) ↔ (p.2.2 : G.Walk p.1 p.2.1).length = G.dist p.1 p.2.1 := Iff.rfl
theorem monophonicPaths_def (G : SimpleGraph V) :
    (monophonicPaths G) =
      {p | ∀ u ∈ (p.2.2 : G.Walk p.1 p.2.1).support, ∀ v ∈ (p.2.2 : G.Walk p.1 p.2.1).support,
        G.Adj u v → s(u, v) ∈ (p.2.2 : G.Walk p.1 p.2.1).edges} := rfl
@[grind =] theorem mem_monophonicPaths_iff {p : (GraphPath G)} :
    p ∈ (monophonicPaths G) ↔
      ∀ u ∈ (p.2.2 : G.Walk p.1 p.2.1).support, ∀ v ∈ (p.2.2 : G.Walk p.1 p.2.1).support,
        G.Adj u v → s(u, v) ∈ (p.2.2 : G.Walk p.1 p.2.1).edges := Iff.rfl
theorem mem_monophonicPaths_iff_isChordless {p : (GraphPath G)} :
    p ∈ (monophonicPaths G) ↔ (p.2.2 : G.Walk p.1 p.2.1).IsChordless := by
  rw [mem_monophonicPaths_iff, Walk.isChordless_iff_forall_mem_edges]
  exact ⟨fun h u v hu hv hadj ↦ h u hu v hv hadj, fun h u hu v hv hadj ↦ h hu hv hadj⟩

private lemma walk_pos_length_of_ne : ∀ {x y : V} (p : G.Walk x y), x ≠ y → 1 ≤ p.length
  | _, _, .nil, hne => (hne rfl).elim
  | _, _, .cons _ _, _ => Nat.succ_pos _

private lemma walk_mem_edges_cons_start_of_length_eq_dist {a c b y : V}
    (h : G.Adj a c) (w' : G.Walk c b) (hlen : (Walk.cons h w').length = G.dist a b)
    (hy : y ∈ w'.support) (hadj : G.Adj a y) : s(a, y) ∈ (Walk.cons h w').edges := by
  classical
  by_cases hyc : y = c
  · subst hyc; simp
  · exfalso
    let w₁ := w'.takeUntil y hy; let w₂ := w'.dropUntil y hy
    have hspec : w₁.length + w₂.length = w'.length := by
      rw [← Walk.length_append, w'.take_spec hy]
    have hw₁_pos : 1 ≤ w₁.length := walk_pos_length_of_ne w₁ (Ne.symm hyc)
    have hshort : (Walk.cons hadj w₂).length < G.dist a b := by
      rw [Walk.length_cons, ← hlen, Walk.length_cons]; omega
    exact (G.dist_le (Walk.cons hadj w₂)).not_gt hshort

private lemma walk_mem_edges_of_length_eq_dist :
    ∀ {a b : V} (w : G.Walk a b), w.length = G.dist a b →
      ∀ {u y : V}, u ∈ w.support → y ∈ w.support → G.Adj u y → s(u, y) ∈ w.edges
  | _, _, .nil, _, _, _, hu, hy, hadj => by
    simp only [Walk.support_nil, List.mem_singleton] at hu hy
    exact (hadj.ne (hu.trans hy.symm)).elim
  | a, b, @Walk.cons _ _ _ c _ h w', hlen, u, y, hu, hy, hadj => by
    have hw' : w'.length = G.dist c b := by
      have hle := G.dist_le w'; have htri := h.reachable.dist_triangle_left b
      rw [G.dist_eq_one_iff_adj.mpr h] at htri; rw [Walk.length_cons] at hlen; omega
    simp only [Walk.support_cons, List.mem_cons] at hu hy
    rcases hu with rfl | hu' <;> rcases hy with rfl | hy'
    · exact (hadj.ne rfl).elim
    · exact walk_mem_edges_cons_start_of_length_eq_dist h w' hlen hy' hadj
    · rw [Sym2.eq_swap]; exact walk_mem_edges_cons_start_of_length_eq_dist h w' hlen hu' hadj.symm
    · exact List.mem_cons_of_mem _ (walk_mem_edges_of_length_eq_dist w' hw' hu' hy' hadj)

/-- Every geodesic path in `G` is monophonic (chordless). -/
theorem geodesicPaths_subset_monophonicPaths (G : SimpleGraph V) :
    (geodesicPaths G) ⊆ (monophonicPaths G) :=
  fun _ hp _ hu _ hv hadj ↦ walk_mem_edges_of_length_eq_dist _ hp hu hv hadj
/-- Every monophonic path belongs to `G.allPaths`. -/
theorem monophonicPaths_subset_allPaths (G : SimpleGraph V) : (monophonicPaths G) ⊆ (allPaths G) :=
  Set.subset_univ _
/-- Every geodesic path belongs to `G.allPaths`. -/
theorem geodesicPaths_subset_allPaths (G : SimpleGraph V) : (geodesicPaths G) ⊆ (allPaths G) :=
  Set.subset_univ _

/-- The all-path interval operator on `G`. -/
@[expose]
def allPathInterval (G : SimpleGraph V) (S : Set V) : Set V := pathInterval G (allPaths G) S

theorem allPathInterval_def (G : SimpleGraph V) (S : Set V) :
    (allPathInterval G) S = pathInterval G (allPaths G) S := rfl
@[grind =] theorem mem_allPathInterval_iff :
    v ∈ (allPathInterval G) S ↔
      v ∈ S ∨ ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ∃ p : G.Walk u w, p.IsPath ∧ v ∈ p.support := by
  rw [allPathInterval_def, mem_pathInterval_iff_mem_or_exists_ne]
  exact or_congr_right ⟨fun ⟨⟨u, w, p, hp⟩, _, hu, hw, hne, hv⟩ ↦ ⟨u, hu, w, hw, hne, p, hp, hv⟩,
    fun ⟨u, hu, w, hw, hne, p, hp, hv⟩ ↦ ⟨⟨u, w, p, hp⟩, trivial, hu, hw, hne, hv⟩⟩
/-- Extensivity of `G.allPathInterval`. -/
theorem subset_allPathInterval : S ⊆ (allPathInterval G) S := subset_pathInterval
/-- Monotonicity of `G.allPathInterval`. -/
theorem allPathInterval_mono : Monotone (allPathInterval G) := pathInterval_mono
@[simp] theorem allPathInterval_empty (G : SimpleGraph V) : (allPathInterval G) ∅ = ∅ :=
  pathInterval_empty G (allPaths G)
@[simp] theorem allPathInterval_univ (G : SimpleGraph V) :
    allPathInterval G Set.univ = Set.univ :=
  pathInterval_univ G (allPaths G)
@[simp] theorem allPathInterval_singleton (G : SimpleGraph V) (x : V) :
    (allPathInterval G) {x} = {x} := pathInterval_singleton G (allPaths G) x
/-- Every subsingleton subset is fixed by `G.allPathInterval`. -/
theorem allPathInterval_of_subsingleton (hS : S.Subsingleton) : (allPathInterval G) S = S :=
  pathInterval_of_subsingleton hS

/-- A subset `S ⊆ V` is all-path convex in `G` if `G.allPathInterval S = S`. -/
@[expose]
def IsAllPathConvex (G : SimpleGraph V) (S : Set V) : Prop := IsPathConvex G (allPaths G) S
/-- The family of all-path convex subsets of `V` in `G`. -/
@[expose] def allPathConvexSets (G : SimpleGraph V) : Set (Set V) := pathConvexSets G (allPaths G)

theorem isAllPathConvex_def (G : SimpleGraph V) (S : Set V) :
    IsAllPathConvex G S = IsPathConvex G (allPaths G) S := rfl
theorem allPathConvexSets_def (G : SimpleGraph V) :
    (allPathConvexSets G) = pathConvexSets G (allPaths G) := rfl
@[simp, grind =] theorem mem_allPathConvexSets_iff :
    S ∈ (allPathConvexSets G) ↔ IsAllPathConvex G S := Iff.rfl
theorem isAllPathConvex_iff_subset : IsAllPathConvex G S ↔ (allPathInterval G) S ⊆ S :=
  isPathConvex_iff_subset
/-- A subset `S ⊆ V` is all-path convex iff every simple path with endpoints in `S` has its entire
support contained in `S`. -/
theorem isAllPathConvex_iff_forall_isPath :
    IsAllPathConvex G S ↔
      ∀ ⦃u w : V⦄, u ∈ S → w ∈ S → ∀ (p : G.Walk u w), p.IsPath → ∀ ⦃v : V⦄, v ∈ p.support →
        v ∈ S := by
  rw [isAllPathConvex_def, isPathConvex_iff_forall_mem_support]
  exact ⟨fun h u w hu hw p hp v hv ↦ h ⟨u, w, p, hp⟩ trivial hu hw v hv,
    fun h ⟨u, w, p, hp⟩ _ hu hw v hv ↦ h hu hw p hp hv⟩

@[simp] theorem isAllPathConvex_empty (G : SimpleGraph V) : IsAllPathConvex G ∅ :=
  isPathConvex_empty G (allPaths G)
@[simp] theorem isAllPathConvex_univ (G : SimpleGraph V) : IsAllPathConvex G Set.univ :=
  isPathConvex_univ G (allPaths G)
@[simp] theorem isAllPathConvex_singleton (G : SimpleGraph V) (x : V) : IsAllPathConvex G {x} :=
  isPathConvex_singleton G (allPaths G) x
/-- Every subsingleton subset of `V` is all-path convex. -/
theorem isAllPathConvex_of_subsingleton (hS : S.Subsingleton) : IsAllPathConvex G S :=
  isPathConvex_of_subsingleton hS
/-- Binary intersections preserve all-path convexity. -/
theorem IsAllPathConvex.inter (h₁ : IsAllPathConvex G S₁) (h₂ : IsAllPathConvex G S₂) :
    IsAllPathConvex G (S₁ ∩ S₂) := IsPathConvex.inter h₁ h₂
/-- Arbitrary intersections preserve all-path convexity. -/
theorem IsAllPathConvex.sInter {ℱ : Set (Set V)} (hℱ : ∀ S ∈ ℱ, IsAllPathConvex G S) :
    IsAllPathConvex G (⋂₀ ℱ) := IsPathConvex.sInter hℱ
/-- The all-path convex subsets of `G` form an abstract convexity space on `V`. -/
theorem isConvexitySpace_allPathConvexSets (G : SimpleGraph V) :
    IsConvexitySpace (allPathConvexSets G) := isConvexitySpace_pathConvexSets G (allPaths G)

/-- The all-path convex hull closure operator on `Set V`. -/
@[expose]
def allPathConvexHull (G : SimpleGraph V) : ClosureOperator (Set V) := pathConvexHull G (allPaths G)

theorem allPathConvexHull_def (G : SimpleGraph V) :
    (allPathConvexHull G) = pathConvexHull G (allPaths G) := rfl
theorem allPathConvexHull_apply (G : SimpleGraph V) (S : Set V) :
    (allPathConvexHull G) S = ⋂₀ {T | IsAllPathConvex G T ∧ S ⊆ T} := rfl
/-- Extensivity of `G.allPathConvexHull`. -/
theorem subset_allPathConvexHull : S ⊆ (allPathConvexHull G) S := subset_pathConvexHull
/-- Every all-path convex hull is all-path convex. -/
theorem isAllPathConvex_allPathConvexHull (G : SimpleGraph V) (S : Set V) :
    IsAllPathConvex G ((allPathConvexHull G) S) := isPathConvex_pathConvexHull G (allPaths G) S
/-- Minimality of `G.allPathConvexHull S` among all-path convex supersets of `S`. -/
theorem allPathConvexHull_min (hST : S ⊆ T) (hT : IsAllPathConvex G T) :
    (allPathConvexHull G) S ⊆ T := pathConvexHull_min hST hT
@[simp] theorem allPathConvexHull_eq_self_iff : (allPathConvexHull G) S = S ↔ IsAllPathConvex G S :=
  pathConvexHull_eq_self_iff
/-- `G.allPathInterval S` lies inside `G.allPathConvexHull S`. -/
theorem allPathInterval_subset_allPathConvexHull :
    allPathInterval G S ⊆ allPathConvexHull G S :=
  pathInterval_subset_pathConvexHull
@[simp] theorem allPathConvexHull_allPathInterval (G : SimpleGraph V) (S : Set V) :
    (allPathConvexHull G) ((allPathInterval G) S) = (allPathConvexHull G) S :=
  pathConvexHull_pathInterval G (allPaths G) S
@[simp] theorem allPathConvexHull_empty (G : SimpleGraph V) : (allPathConvexHull G) ∅ = ∅ :=
  pathConvexHull_empty G (allPaths G)
@[simp] theorem allPathConvexHull_univ (G : SimpleGraph V) :
    (allPathConvexHull G) Set.univ = Set.univ := pathConvexHull_univ G (allPaths G)
@[simp] theorem allPathConvexHull_singleton (G : SimpleGraph V) (x : V) :
    (allPathConvexHull G) {x} = {x} := pathConvexHull_singleton G (allPaths G) x
/-- Every subsingleton set equals its all-path convex hull. -/
theorem allPathConvexHull_of_subsingleton (hS : S.Subsingleton) : (allPathConvexHull G) S = S :=
  pathConvexHull_of_subsingleton hS
/-- Uniform stabilization of `(allPathInterval G)^[i]` to `G.allPathConvexHull` on `[Finite V]`. -/
theorem exists_iterate_allPathInterval_eq_allPathConvexHull [Finite V] (G : SimpleGraph V) :
    ∃ i ≤ Nat.card V, ∀ S : Set V, (allPathConvexHull G) S = (allPathInterval G)^[i] S :=
  exists_iterate_pathInterval_eq_pathConvexHull G (allPaths G)

/-- A subset `S ⊆ V` is an all-path interval set if `G.allPathInterval S = Set.univ`. -/
@[expose] def IsAllPathIntervalSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsPathIntervalSet G (allPaths G) S
/-- A subset `S ⊆ V` is an all-path hull set if `G.allPathConvexHull S = Set.univ`. -/
@[expose]
def IsAllPathHullSet (G : SimpleGraph V) (S : Set V) : Prop := IsPathHullSet G (allPaths G) S

theorem isAllPathIntervalSet_def (G : SimpleGraph V) (S : Set V) :
    IsAllPathIntervalSet G S = IsPathIntervalSet G (allPaths G) S := rfl
theorem isAllPathHullSet_def (G : SimpleGraph V) (S : Set V) :
    IsAllPathHullSet G S = IsPathHullSet G (allPaths G) S := rfl
theorem isAllPathIntervalSet_iff : IsAllPathIntervalSet G S ↔ (allPathInterval G) S = Set.univ :=
  Iff.rfl
theorem isAllPathHullSet_iff : IsAllPathHullSet G S ↔ (allPathConvexHull G) S = Set.univ := Iff.rfl
@[simp] theorem isAllPathIntervalSet_univ (G : SimpleGraph V) : IsAllPathIntervalSet G Set.univ :=
  isPathIntervalSet_univ G (allPaths G)
@[simp] theorem isAllPathHullSet_univ (G : SimpleGraph V) : IsAllPathHullSet G Set.univ :=
  isPathHullSet_univ G (allPaths G)
/-- Every all-path interval set is an all-path hull set. -/
theorem IsAllPathIntervalSet.isAllPathHullSet (hS : IsAllPathIntervalSet G S) :
    IsAllPathHullSet G S := IsPathIntervalSet.isPathHullSet hS
/-- On `[Nonempty V]`, every all-path hull set is nonempty. -/
theorem IsAllPathHullSet.nonempty [Nonempty V] (hS : IsAllPathHullSet G S) : S.Nonempty :=
  IsPathHullSet.nonempty hS
/-- On `[Nonempty V]`, every all-path interval set is nonempty. -/
theorem IsAllPathIntervalSet.nonempty [Nonempty V] (hS : IsAllPathIntervalSet G S) : S.Nonempty :=
  IsPathIntervalSet.nonempty hS

/-- The all-path convexity number `con_a(G)`. -/
@[expose] noncomputable def allPathConvexityNumber (G : SimpleGraph V) : ℕ :=
  pathConvexityNumber G (allPaths G)
/-- The all-path interval number `in_a(G)`. -/
@[expose]
noncomputable def allPathIntervalNumber (G : SimpleGraph V) : ℕ := pathIntervalNumber G (allPaths G)
/-- The all-path hull number `h_a(G)`. -/
@[expose]
noncomputable def allPathHullNumber (G : SimpleGraph V) : ℕ := pathHullNumber G (allPaths G)
/-- The all-path iteration number `gin_a(G)`. -/
@[expose] noncomputable def allPathGin (G : SimpleGraph V) : ℕ := (pathGin G) (allPaths G)
/-- All-path interval monotonicity (`G.allPathGin ≤ 1`). -/
@[expose]
def IsAllPathIntervalMonotone (G : SimpleGraph V) : Prop := IsPathIntervalMonotone G (allPaths G)

theorem allPathConvexityNumber_def (G : SimpleGraph V) :
    (allPathConvexityNumber G) = pathConvexityNumber G (allPaths G) := rfl
theorem allPathIntervalNumber_def (G : SimpleGraph V) :
    (allPathIntervalNumber G) = pathIntervalNumber G (allPaths G) := rfl
theorem allPathHullNumber_def (G : SimpleGraph V) :
    (allPathHullNumber G) = pathHullNumber G (allPaths G) := rfl
theorem allPathGin_def (G : SimpleGraph V) : (allPathGin G) = (pathGin G) (allPaths G) := rfl
theorem isAllPathIntervalMonotone_def (G : SimpleGraph V) :
    IsAllPathIntervalMonotone G = IsPathIntervalMonotone G (allPaths G) := rfl
theorem isAllPathIntervalMonotone_iff_allPathGin_le_one :
    IsAllPathIntervalMonotone G ↔ (allPathGin G) ≤ 1 := Iff.rfl

/-- Proper all-path convex sets on `[Finite V]` have size at most `G.allPathConvexityNumber`. -/
theorem ncard_le_allPathConvexityNumber [Finite V] (hS : IsAllPathConvex G S) (hne : S ≠ Set.univ) :
    S.ncard ≤ (allPathConvexityNumber G) := ncard_le_pathConvexityNumber hS hne
/-- Attainment of `G.allPathConvexityNumber` on `[Finite V] [Nonempty V]`. -/
theorem exists_isAllPathConvex_ne_univ_ncard_eq [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Set V, IsAllPathConvex G S ∧ S ≠ Set.univ ∧ S.ncard = (allPathConvexityNumber G) :=
  exists_isPathConvex_ne_univ_ncard_eq G (allPaths G)
/-- Strict upper bound `G.allPathConvexityNumber < Nat.card V` on `[Finite V] [Nonempty V]`. -/
theorem allPathConvexityNumber_lt_natCard [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (allPathConvexityNumber G) < Nat.card V := pathConvexityNumber_lt_natCard G (allPaths G)
/-- Lower bound `1 ≤ G.allPathConvexityNumber` on `[Finite V] [Nontrivial V]`. -/
theorem one_le_allPathConvexityNumber [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ (allPathConvexityNumber G) := one_le_pathConvexityNumber G (allPaths G)
/-- Every all-path interval set has `ncard` at least `G.allPathIntervalNumber`. -/
theorem allPathIntervalNumber_le_ncard (hS : IsAllPathIntervalSet G S) :
    (allPathIntervalNumber G) ≤ S.ncard := pathIntervalNumber_le_ncard hS
/-- Attainment of `G.allPathIntervalNumber` by a finite interval set on `[Finite V]`. -/
theorem exists_isAllPathIntervalSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, S.Finite ∧ IsAllPathIntervalSet G S ∧ S.ncard = (allPathIntervalNumber G) :=
  exists_isPathIntervalSet_ncard_eq G (allPaths G)
/-- Upper bound `G.allPathIntervalNumber ≤ Nat.card V`. -/
theorem allPathIntervalNumber_le_natCard (G : SimpleGraph V) :
    (allPathIntervalNumber G) ≤ Nat.card V := pathIntervalNumber_le_natCard G (allPaths G)
/-- Lower bound `1 ≤ G.allPathIntervalNumber` on `[Finite V] [Nonempty V]`. -/
theorem one_le_allPathIntervalNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ (allPathIntervalNumber G) := one_le_pathIntervalNumber G (allPaths G)
/-- Lower bound `2 ≤ G.allPathIntervalNumber` on `[Finite V] [Nontrivial V]`. -/
theorem two_le_allPathIntervalNumber [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ (allPathIntervalNumber G) := two_le_pathIntervalNumber G (allPaths G)
/-- Every all-path hull set has `ncard` at least `G.allPathHullNumber`. -/
theorem allPathHullNumber_le_ncard (hS : IsAllPathHullSet G S) :
    (allPathHullNumber G) ≤ S.ncard := pathHullNumber_le_ncard hS
/-- Attainment of `G.allPathHullNumber` by a finite hull set on `[Finite V]`. -/
theorem exists_isAllPathHullSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, S.Finite ∧ IsAllPathHullSet G S ∧ S.ncard = (allPathHullNumber G) :=
  exists_isPathHullSet_ncard_eq G (allPaths G)
/-- Upper bound `G.allPathHullNumber ≤ Nat.card V`. -/
theorem allPathHullNumber_le_natCard (G : SimpleGraph V) :
    (allPathHullNumber G) ≤ Nat.card V := pathHullNumber_le_natCard G (allPaths G)
/-- Lower bound `1 ≤ G.allPathHullNumber` on `[Finite V] [Nonempty V]`. -/
theorem one_le_allPathHullNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ (allPathHullNumber G) := one_le_pathHullNumber G (allPaths G)
/-- Lower bound `2 ≤ G.allPathHullNumber` on `[Finite V] [Nontrivial V]`. -/
theorem two_le_allPathHullNumber [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ (allPathHullNumber G) := two_le_pathHullNumber G (allPaths G)
/-- Fundamental inequality `G.allPathHullNumber ≤ G.allPathIntervalNumber` on `[Finite V]`. -/
theorem allPathHullNumber_le_allPathIntervalNumber [Finite V] (G : SimpleGraph V) :
    (allPathHullNumber G) ≤ (allPathIntervalNumber G) :=
  pathHullNumber_le_pathIntervalNumber G (allPaths G)
/-- Attainment of `G.allPathGin` on `[Finite V]`. -/
theorem allPathConvexHull_eq_iterate_allPathGin [Finite V] (G : SimpleGraph V) (S : Set V) :
    (allPathConvexHull G) S = (allPathInterval G)^[(allPathGin G)] S :=
  pathConvexHull_eq_iterate_pathGin G (allPaths G) S
theorem allPathGin_le_iff [Finite V] {k : ℕ} :
    (allPathGin G) ≤ k ↔ ∀ S : Set V, (allPathConvexHull G) S = (allPathInterval G)^[k] S :=
  pathGin_le_iff
/-- Upper bound `G.allPathGin ≤ Nat.card V` on `[Finite V]`. -/
theorem allPathGin_le_natCard [Finite V] (G : SimpleGraph V) : (allPathGin G) ≤ Nat.card V :=
  pathGin_le_natCard G (allPaths G)
/-- Fixed-point reformulation of `G.allPathGin`. -/
theorem allPathGin_eq_sInf_iterate_eq (G : SimpleGraph V) :
    (allPathGin G) =
      sInf {i : ℕ | ∀ S : Set V, (allPathInterval G)^[i] S = (allPathInterval G)^[i + 1] S} :=
  pathGin_eq_sInf_iterate_eq G (allPaths G)
theorem isAllPathIntervalMonotone_iff_forall_allPathConvexHull_eq_allPathInterval [Finite V] :
    IsAllPathIntervalMonotone G ↔ ∀ S : Set V, (allPathConvexHull G) S = (allPathInterval G) S :=
  isPathIntervalMonotone_iff_forall_pathConvexHull_eq_pathInterval
theorem isAllPathIntervalMonotone_iff_forall_isAllPathConvex_allPathInterval [Finite V] :
    IsAllPathIntervalMonotone G ↔ ∀ S : Set V, IsAllPathConvex G ((allPathInterval G) S) :=
  isPathIntervalMonotone_iff_forall_isPathConvex_pathInterval

end CanonicalCollections

section IsomorphismInvariance

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Bijection between bundled simple paths induced by a graph isomorphism `φ : G ≃g G'`. -/
@[expose] def Iso.graphPathEquiv (φ : G ≃g G') : (GraphPath G) ≃ (GraphPath G') where
  toFun p := ⟨φ p.1, φ p.2.1, Path.map φ.toHom φ.injective p.2.2⟩
  invFun q := ⟨φ.symm q.1, φ.symm q.2.1, Path.map φ.symm.toHom φ.symm.injective q.2.2⟩
  left_inv := by
    rintro ⟨u, w, p, hp⟩
    have hext : ∀ {u' w' : V} (q' : G.Path u' w') (h₁ : u' = u) (h₂ : w' = w),
        Walk.copy (q' : G.Walk u' w') h₁ h₂ = p →
          (⟨u', w', q'⟩ : (GraphPath G)) = ⟨u, w, p, hp⟩ := by
      rintro _ _ ⟨q', hq'⟩ rfl rfl h₃; rw [Walk.copy_rfl_rfl] at h₃; subst h₃; rfl
    refine hext _ (φ.symm_apply_apply u) (φ.symm_apply_apply w) (Walk.ext_support ?_)
    rw [Walk.support_copy]; change ((p.map φ.toHom).map φ.symm.toHom).support = p.support
    rw [Walk.support_map, Walk.support_map, List.map_map]; simp [Function.comp_def]
  right_inv := by
    rintro ⟨u, w, q, hq⟩
    have hext : ∀ {u' w' : V'} (p' : G'.Path u' w') (h₁ : u' = u) (h₂ : w' = w),
        Walk.copy (p' : G'.Walk u' w') h₁ h₂ = q →
          (⟨u', w', p'⟩ : (GraphPath G')) = ⟨u, w, q, hq⟩ := by
      rintro _ _ ⟨p', hp'⟩ rfl rfl h₃; rw [Walk.copy_rfl_rfl] at h₃; subst h₃; rfl
    refine hext _ (φ.apply_symm_apply u) (φ.apply_symm_apply w) (Walk.ext_support ?_)
    rw [Walk.support_copy]; change ((q.map φ.symm.toHom).map φ.toHom).support = q.support
    rw [Walk.support_map, Walk.support_map, List.map_map]; simp [Function.comp_def]

@[simp] theorem Iso.graphPathEquiv_fst (φ : G ≃g G') (p : (GraphPath G)) :
    (Iso.graphPathEquiv φ p).1 = φ p.1 := rfl
@[simp] theorem Iso.graphPathEquiv_snd_fst (φ : G ≃g G') (p : (GraphPath G)) :
    (Iso.graphPathEquiv φ p).2.1 = φ p.2.1 := rfl
theorem Iso.support_graphPathEquiv (φ : G ≃g G') (p : (GraphPath G)) :
    ((Iso.graphPathEquiv φ p).2.2 :
        G'.Walk (Iso.graphPathEquiv φ p).1 (Iso.graphPathEquiv φ p).2.1).support =
      (p.2.2 : G.Walk p.1 p.2.1).support.map φ := Walk.support_map φ.toHom _
theorem Iso.length_graphPathEquiv (φ : G ≃g G') (p : (GraphPath G)) :
    ((Iso.graphPathEquiv φ p).2.2 :
        G'.Walk (Iso.graphPathEquiv φ p).1 (Iso.graphPathEquiv φ p).2.1).length =
      (p.2.2 : G.Walk p.1 p.2.1).length := Walk.length_map _ _
theorem Iso.edges_graphPathEquiv (φ : G ≃g G') (p : (GraphPath G)) :
    ((Iso.graphPathEquiv φ p).2.2 :
        G'.Walk (Iso.graphPathEquiv φ p).1 (Iso.graphPathEquiv φ p).2.1).edges =
      (p.2.2 : G.Walk p.1 p.2.1).edges.map (Sym2.map φ) := Walk.edges_map φ.toHom _

/-- Equivariance of `pathInterval` under a graph isomorphism `φ : G ≃g G'`. -/
theorem Iso.pathInterval_image (φ : G ≃g G') (P : Set (GraphPath G)) (S : Set V) :
    φ '' pathInterval G P S = pathInterval G' (Iso.graphPathEquiv φ '' P) (φ '' S) := by
  ext v'; obtain ⟨v, rfl⟩ := φ.surjective v'
  simp only [φ.injective.mem_set_image, mem_pathInterval_iff]
  refine or_congr_right ⟨fun ⟨p, hp, hu, hw, hv⟩ ↦
    ⟨Iso.graphPathEquiv φ p, ⟨p, hp, rfl⟩, ⟨p.1, hu, rfl⟩, ⟨p.2.1, hw, rfl⟩, by
      rw [support_graphPathEquiv]; exact List.mem_map_of_mem hv⟩, ?_⟩
  rintro ⟨_, ⟨p, hp, rfl⟩, hu, hw, hv⟩
  rw [graphPathEquiv_fst, φ.injective.mem_set_image] at hu
  rw [graphPathEquiv_snd_fst, φ.injective.mem_set_image] at hw
  rw [support_graphPathEquiv, List.mem_map_of_injective φ.injective] at hv
  exact ⟨p, hp, hu, hw, hv⟩

/-- Equivariance of `IsPathConvex` under a graph isomorphism `φ : G ≃g G'`. -/
theorem Iso.isPathConvex_image_iff (φ : G ≃g G') {P : Set (GraphPath G)} {S : Set V} :
    IsPathConvex G' (Iso.graphPathEquiv φ '' P) (φ '' S) ↔ IsPathConvex G P S := by
  rw [isPathConvex_def, isPathConvex_def, ← Iso.pathInterval_image φ,
    Set.image_eq_image φ.injective]

/-- Equivariance of `pathConvexHull` under a graph isomorphism `φ : G ≃g G'`. -/
theorem Iso.pathConvexHull_image (φ : G ≃g G') (P : Set (GraphPath G)) (S : Set V) :
    φ '' pathConvexHull G P S = pathConvexHull G' (Iso.graphPathEquiv φ '' P) (φ '' S) := by
  refine Set.Subset.antisymm ?_ (pathConvexHull_min (Set.image_mono subset_pathConvexHull)
    ((Iso.isPathConvex_image_iff φ).mpr (isPathConvex_pathConvexHull G P S)))
  rw [Set.image_subset_iff]
  refine pathConvexHull_min ((Set.subset_preimage_image φ S).trans
    (Set.preimage_mono subset_pathConvexHull)) ?_
  rw [← Iso.isPathConvex_image_iff φ, Set.image_preimage_eq _ φ.surjective]
  exact isPathConvex_pathConvexHull G' (Iso.graphPathEquiv φ '' P) (φ '' S)

/-- Equivariance of iterated `pathInterval` under a graph isomorphism `φ : G ≃g G'`. -/
theorem Iso.iterate_pathInterval_image (φ : G ≃g G') (P : Set (GraphPath G)) (i : ℕ) (S : Set V) :
    φ '' ((pathInterval G P)^[i] S) =
      (pathInterval G' (Iso.graphPathEquiv φ '' P))^[i] (φ '' S) := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Iso.pathInterval_image φ, ih]

@[simp] theorem Iso.image_allPaths (φ : G ≃g G') :
    Iso.graphPathEquiv φ '' (allPaths G) = allPaths G' :=
  ((Iso.graphPathEquiv φ).image_eq_preimage_symm _).trans (by simp [allPaths_def])

/-- A graph isomorphism transports `geodesicPaths` onto `geodesicPaths`. -/
theorem Iso.image_geodesicPaths (φ : G ≃g G') :
    Iso.graphPathEquiv φ '' (geodesicPaths G) = (geodesicPaths G') := by
  ext q; obtain ⟨p, rfl⟩ := (Iso.graphPathEquiv φ).surjective q
  rw [(Iso.graphPathEquiv φ).injective.mem_set_image, mem_geodesicPaths_iff, mem_geodesicPaths_iff,
    length_graphPathEquiv]
  change (p.2.2 : G.Walk p.1 p.2.1).length = G.dist p.1 p.2.1 ↔
    (p.2.2 : G.Walk p.1 p.2.1).length = G'.dist (φ p.1) (φ p.2.1)
  rw [dist, dist, φ.edist_eq]

/-- A graph isomorphism transports `monophonicPaths` onto `monophonicPaths`. -/
theorem Iso.image_monophonicPaths (φ : G ≃g G') :
    Iso.graphPathEquiv φ '' (monophonicPaths G) = (monophonicPaths G') := by
  ext q; obtain ⟨p, rfl⟩ := (Iso.graphPathEquiv φ).surjective q
  rw [(Iso.graphPathEquiv φ).injective.mem_set_image, mem_monophonicPaths_iff,
    mem_monophonicPaths_iff,
    support_graphPathEquiv, edges_graphPathEquiv]
  refine ⟨fun h u' hu' v' hv' hadj ↦ ?_, fun h u hu v hv hadj ↦ ?_⟩
  · rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩; rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
    exact List.mem_map.mpr ⟨s(u, v), h u hu v hv (φ.map_adj_iff.mp hadj), rfl⟩
  · have hmem := h (φ u) (List.mem_map_of_mem hu) (φ v) (List.mem_map_of_mem hv)
      (φ.map_adj_iff.mpr hadj)
    rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
    have heq' : Sym2.map φ e = Sym2.map φ s(u, v) := heq
    exact (Sym2.map.injective φ.injective heq') ▸ he

/-- Graph isomorphisms commute with `allPathInterval`. -/
theorem Iso.allPathInterval_image (φ : G ≃g G') (S : Set V) :
    φ '' (allPathInterval G) S = (allPathInterval G') (φ '' S) := by
  rw [allPathInterval_def, allPathInterval_def, Iso.pathInterval_image φ, Iso.image_allPaths φ]
/-- Graph isomorphisms preserve and reflect `IsAllPathConvex`. -/
theorem Iso.isAllPathConvex_image_iff (φ : G ≃g G') {S : Set V} :
    IsAllPathConvex G' (φ '' S) ↔ IsAllPathConvex G S := by
  rw [isAllPathConvex_def, isAllPathConvex_def, ← Iso.image_allPaths φ,
    Iso.isPathConvex_image_iff φ]
/-- Graph isomorphisms commute with `allPathConvexHull`. -/
theorem Iso.allPathConvexHull_image (φ : G ≃g G') (S : Set V) :
    φ '' (allPathConvexHull G) S = (allPathConvexHull G') (φ '' S) := by
  rw [allPathConvexHull_def, allPathConvexHull_def, Iso.pathConvexHull_image φ,
    Iso.image_allPaths φ]

private def setImageEquiv (φ : G ≃g G') : Set V ≃ Set V' where
  toFun := (φ '' ·)
  invFun := (φ.symm '' ·)
  left_inv S := by ext x; simp
  right_inv T := by ext y; simp

private lemma image_ncard_set_eq (φ : G ≃g G') {P : Set V → Prop} {Q : Set V' → Prop}
    (hPQ : ∀ S, P S ↔ Q (φ '' S)) :
    Set.ncard '' {S | P S} = Set.ncard '' {T | Q T} := by
  ext k; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine (setImageEquiv φ).exists_congr fun S ↦ ?_
  simp [setImageEquiv, ← hPQ S, Set.ncard_image_of_injective S φ.injective]

/-- Graph isomorphisms preserve `allPathConvexityNumber`. -/
theorem Iso.allPathConvexityNumber_eq (φ : G ≃g G') :
    (allPathConvexityNumber G) = (allPathConvexityNumber G') := by
  rw [allPathConvexityNumber_def, allPathConvexityNumber_def, pathConvexityNumber_def,
    pathConvexityNumber_def]
  refine congrArg sSup (image_ncard_set_eq φ fun S ↦ ?_)
  rw [← isAllPathConvex_def, ← isAllPathConvex_def, Iso.isAllPathConvex_image_iff φ,
    ← Set.image_univ_of_surjective φ.surjective, ne_eq, ne_eq, Set.image_eq_image φ.injective]

/-- Graph isomorphisms preserve `allPathIntervalNumber`. -/
theorem Iso.allPathIntervalNumber_eq (φ : G ≃g G') :
    (allPathIntervalNumber G) = (allPathIntervalNumber G') := by
  rw [allPathIntervalNumber_def, allPathIntervalNumber_def, pathIntervalNumber_def,
    pathIntervalNumber_def]
  refine congrArg sInf (image_ncard_set_eq φ fun S ↦ ?_)
  rw [isPathIntervalSet_def, isPathIntervalSet_def, ← allPathInterval_def, ← allPathInterval_def,
    ← Iso.allPathInterval_image φ, ← Set.image_univ_of_surjective φ.surjective,
    Set.image_eq_image φ.injective]

/-- Graph isomorphisms preserve `allPathHullNumber`. -/
theorem Iso.allPathHullNumber_eq (φ : G ≃g G') :
    (allPathHullNumber G) = (allPathHullNumber G') := by
  rw [allPathHullNumber_def, allPathHullNumber_def, pathHullNumber_def, pathHullNumber_def]
  refine congrArg sInf (image_ncard_set_eq φ fun S ↦ ?_)
  rw [isPathHullSet_def, isPathHullSet_def, ← allPathConvexHull_def, ← allPathConvexHull_def,
    ← Iso.allPathConvexHull_image φ, ← Set.image_univ_of_surjective φ.surjective,
    Set.image_eq_image φ.injective]

/-- Graph isomorphisms preserve `allPathGin`. -/
theorem Iso.allPathGin_eq (φ : G ≃g G') : (allPathGin G) = (allPathGin G') := by
  rw [allPathGin_def, allPathGin_def, pathGin_def, pathGin_def]
  congr 1; ext i; simp only [Set.mem_ofPred_eq, ← allPathConvexHull_def]
  refine (setImageEquiv φ).forall_congr fun S ↦ ?_
  change (allPathConvexHull G) S = (pathInterval G (allPaths G))^[i] S ↔
    (allPathConvexHull G') (φ '' S) = (pathInterval G' (allPaths G'))^[i] (φ '' S)
  rw [← Iso.allPathConvexHull_image φ, ← Iso.image_allPaths φ, ← Iso.iterate_pathInterval_image φ,
    Set.image_eq_image φ.injective]

/-- Graph isomorphisms preserve `IsAllPathIntervalMonotone`. -/
theorem Iso.isAllPathIntervalMonotone_iff (φ : G ≃g G') :
    IsAllPathIntervalMonotone G ↔ IsAllPathIntervalMonotone G' := by
  rw [isAllPathIntervalMonotone_iff_allPathGin_le_one,
    isAllPathIntervalMonotone_iff_allPathGin_le_one, Iso.allPathGin_eq φ]

end IsomorphismInvariance

/-! ### 5. Extremal Regimes and the Complete Bipartite $K_{2,3}$ Benchmark -/

section BotAndTop

variable {V : Type*}

@[simp] theorem bot_allPathInterval (S : Set V) : allPathInterval (⊥ : SimpleGraph V) S = S := by
  refine Set.Subset.antisymm ?_ subset_allPathInterval
  intro v hv; rw [mem_allPathInterval_iff] at hv
  rcases hv with hv | ⟨_, _, _, _, hne, p, _, _⟩
  · exact hv
  · cases p with
    | nil => exact (hne rfl).elim
    | cons h _ => exact h.elim

/-- On a complete graph `⊤`, the all-path interval of any nontrivial subset is `Set.univ`. -/
theorem top_allPathInterval_of_nontrivial {S : Set V} (hS : S.Nontrivial) :
    allPathInterval (⊤ : SimpleGraph V) S = Set.univ := by
  ext v; simp only [Set.mem_univ, iff_true]
  by_cases hvS : v ∈ S
  · exact subset_allPathInterval hvS
  · rcases hS with ⟨u, hu, w, hw, huw⟩
    have hvu : v ≠ u := fun h ↦ hvS (h ▸ hu); have hvw : v ≠ w := fun h ↦ hvS (h ▸ hw)
    rw [mem_allPathInterval_iff]
    refine Or.inr ⟨u, hu, w, hw, huw, Walk.cons hvu.symm (Walk.cons hvw .nil), ?_, by simp⟩
    rw [Walk.isPath_def]; simp [huw, hvu.symm, hvw]

/-- On `⊤ : SimpleGraph V`, a subset is all-path convex iff it is subsingleton or `Set.univ`. -/
theorem top_isAllPathConvex_iff {S : Set V} :
    IsAllPathConvex (⊤ : SimpleGraph V) S ↔ S.Subsingleton ∨ S = Set.univ :=
  ⟨fun h ↦ by
    by_cases hsub : S.Subsingleton
    · exact Or.inl hsub
    · exact Or.inr (h.symm.trans (top_allPathInterval_of_nontrivial
        (Set.not_subsingleton_iff.mp hsub))),
    fun h ↦ h.elim isAllPathConvex_of_subsingleton fun h' ↦ h' ▸ isAllPathConvex_univ _⟩

/-- Every finite complete graph `⊤` is all-path interval monotone. -/
theorem top_isAllPathIntervalMonotone [Finite V] :
    IsAllPathIntervalMonotone (⊤ : SimpleGraph V) := by
  rw [isAllPathIntervalMonotone_iff_forall_isAllPathConvex_allPathInterval]; intro S
  by_cases hsub : S.Subsingleton
  · rw [allPathInterval_of_subsingleton hsub]; exact isAllPathConvex_of_subsingleton hsub
  · rw [top_allPathInterval_of_nontrivial (Set.not_subsingleton_iff.mp hsub)]
    exact isAllPathConvex_univ _

end BotAndTop

section CompleteBipartiteBenchmark

private abbrev k23 : SimpleGraph (Fin 2 ⊕ Fin 3) := completeBipartiteGraph (Fin 2) (Fin 3)

private lemma k23_adj_inl_inr (a : Fin 2) (j : Fin 3) : k23.Adj (Sum.inl a) (Sum.inr j) := by simp
private lemma k23_adj_inr_inl (i : Fin 3) (a : Fin 2) : k23.Adj (Sum.inr i) (Sum.inl a) := by simp

private lemma dist_k23_inr_ne {i j : Fin 3} (hij : i ≠ j) :
    k23.dist (Sum.inr i) (Sum.inr j) = 2 := by
  have h1 := k23_adj_inr_inl i 0; have h2 := k23_adj_inl_inr 0 j
  have hle : k23.dist (Sum.inr i) (Sum.inr j) ≤ 2 := k23.dist_le (.cons h1 (.cons h2 .nil))
  have hgt := (h1.reachable.trans h2.reachable).one_lt_dist_of_ne_of_not_adj
    (Sum.inr_injective.ne hij) (by simp)
  omega

private lemma dist_k23_inl_ne {a b : Fin 2} (hab : a ≠ b) :
    k23.dist (Sum.inl a) (Sum.inl b) = 2 := by
  have h1 := k23_adj_inl_inr a 0; have h2 := k23_adj_inr_inl 0 b
  have hle : k23.dist (Sum.inl a) (Sum.inl b) ≤ 2 := k23.dist_le (.cons h1 (.cons h2 .nil))
  have hgt := (h1.reachable.trans h2.reachable).one_lt_dist_of_ne_of_not_adj
    (Sum.inl_injective.ne hab) (by simp)
  omega

private lemma inl_mem_pathInterval_geodesicPaths_k23_inr_pair {i j : Fin 3} (hij : i ≠ j)
    {S : Set (Fin 2 ⊕ Fin 3)} (hi : Sum.inr i ∈ S) (hj : Sum.inr j ∈ S) (a : Fin 2) :
    Sum.inl a ∈ pathInterval k23 (geodesicPaths k23) S := by
  rw [mem_pathInterval_iff]
  let w : k23.Walk (Sum.inr i) (Sum.inr j) := .cons (k23_adj_inr_inl i a)
    (.cons (k23_adj_inl_inr a j) .nil)
  have hwpath : w.IsPath := by rw [Walk.isPath_def]; dsimp only [w]; simp [hij]
  refine Or.inr ⟨⟨Sum.inr i, Sum.inr j, w, hwpath⟩, ?_, hi, hj, by dsimp only [w]; simp⟩
  rw [mem_geodesicPaths_iff, dist_k23_inr_ne hij]; rfl

private lemma inr_mem_pathInterval_geodesicPaths_k23_inl_pair
    {S : Set (Fin 2 ⊕ Fin 3)} (h0 : Sum.inl 0 ∈ S) (h1 : Sum.inl 1 ∈ S) (j : Fin 3) :
    Sum.inr j ∈ pathInterval k23 (geodesicPaths k23) S := by
  rw [mem_pathInterval_iff]
  let w : k23.Walk (Sum.inl 0) (Sum.inl 1) := .cons (k23_adj_inl_inr 0 j)
    (.cons (k23_adj_inr_inl j 1) .nil)
  have hwpath : w.IsPath := by rw [Walk.isPath_def]; dsimp only [w]; simp
  refine Or.inr ⟨⟨Sum.inl 0, Sum.inl 1, w, hwpath⟩, ?_, h0, h1, by dsimp only [w]; simp⟩
  rw [mem_geodesicPaths_iff, dist_k23_inl_ne (by decide)]; rfl

private lemma k23_interval_eq_univ_of_inl_mem {S : Set (Fin 2 ⊕ Fin 3)}
    (h0 : Sum.inl 0 ∈ S) (h1 : Sum.inl 1 ∈ S) :
    pathInterval k23 (geodesicPaths k23) S = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true]; rcases x with a | j
  · fin_cases a; exacts [subset_pathInterval h0, subset_pathInterval h1]
  · exact inr_mem_pathInterval_geodesicPaths_k23_inl_pair h0 h1 j

/-- On `completeBipartiteGraph (Fin 2) (Fin 3)`, the first geodesic interval of
`{Sum.inr 0, Sum.inr 1}` omits `Sum.inr 2`. -/
theorem notMem_pathInterval_geodesicPaths_k23 :
    (Sum.inr 2 : Fin 2 ⊕ Fin 3) ∉
      pathInterval (completeBipartiteGraph (Fin 2) (Fin 3))
        (geodesicPaths (completeBipartiteGraph (Fin 2) (Fin 3))) {Sum.inr 0, Sum.inr 1} := by
  rw [mem_pathInterval_iff_mem_or_exists_ne]
  rintro (hmem | ⟨⟨u, w, p, hp⟩, hgeo, hu, hw, hne, hsup⟩)
  · simp at hmem
  · dsimp only at hgeo hu hw hne hsup; rw [mem_geodesicPaths_iff] at hgeo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
    have hlen : p.length = 2 := by
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (hne rfl).elim
      · exact hgeo.trans (dist_k23_inr_ne (by decide))
      · exact hgeo.trans (dist_k23_inr_ne (by decide))
      · exact (hne rfl).elim
    match p, hlen, hsup with
    | @Walk.cons _ _ _ _ _ h₁ (@Walk.cons _ _ _ _ _ _ .nil), _, hsup =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hsup
      rcases hsup with rfl | rfl | rfl
      · simp at hu
      · rcases u with a | i
        · rcases hu with hu | hu <;> simp at hu
        · simp at h₁
      · simp at hw
    | .nil, hlen, _ => simp at hlen
    | .cons _ .nil, hlen, _ => simp at hlen
    | .cons _ (.cons _ (.cons _ _)), hlen, _ => simp only [Walk.length_cons] at hlen; omega

/-- On `completeBipartiteGraph (Fin 2) (Fin 3)`, the second iterated geodesic interval of
`{Sum.inr 0, Sum.inr 1}` equals `Set.univ`. -/
theorem iterate_two_pathInterval_geodesicPaths_k23 :
    (pathInterval (completeBipartiteGraph (Fin 2) (Fin 3))
      (geodesicPaths (completeBipartiteGraph (Fin 2) (Fin 3))))^[2]
      ({Sum.inr 0, Sum.inr 1} : Set (Fin 2 ⊕ Fin 3)) = Set.univ :=
  k23_interval_eq_univ_of_inl_mem
    (inl_mem_pathInterval_geodesicPaths_k23_inr_pair (i := 0) (j := 1) (by decide)
      (by simp) (by simp) 0)
    (inl_mem_pathInterval_geodesicPaths_k23_inr_pair (i := 0) (j := 1) (by decide)
      (by simp) (by simp) 1)

/-- `completeBipartiteGraph (Fin 2) (Fin 3)` is not geodesic-interval monotone. -/
theorem not_isPathIntervalMonotone_geodesicPaths_k23 :
    ¬IsPathIntervalMonotone (completeBipartiteGraph (Fin 2) (Fin 3))
      (geodesicPaths (completeBipartiteGraph (Fin 2) (Fin 3))) := by
  rw [isPathIntervalMonotone_iff_forall_isPathConvex_pathInterval]; intro h
  have huniv := (h {Sum.inr 0, Sum.inr 1}).symm.trans iterate_two_pathInterval_geodesicPaths_k23
  exact notMem_pathInterval_geodesicPaths_k23 (huniv ▸ Set.mem_univ _)

/-- The geodesic iteration number of `completeBipartiteGraph (Fin 2) (Fin 3)` is at least `2`. -/
theorem two_le_pathGin_geodesicPaths_k23 :
    2 ≤ pathGin (completeBipartiteGraph (Fin 2) (Fin 3))
      (geodesicPaths (completeBipartiteGraph (Fin 2) (Fin 3))) := by
  have h := not_isPathIntervalMonotone_geodesicPaths_k23
  rw [isPathIntervalMonotone_def] at h; omega

/-- Exact geodesic iteration number of `completeBipartiteGraph (Fin 2) (Fin 3)`: `pathGin = 2`. -/
theorem pathGin_geodesicPaths_k23_eq_two :
    pathGin (completeBipartiteGraph (Fin 2) (Fin 3))
      (geodesicPaths (completeBipartiteGraph (Fin 2) (Fin 3))) = 2 := by
  refine le_antisymm (pathGin_le_iff.mpr fun S ↦ ?_) two_le_pathGin_geodesicPaths_k23
  by_cases hinl : Sum.inl 0 ∈ S ∧ Sum.inl 1 ∈ S
  · have huniv2 : (pathInterval k23 (geodesicPaths k23))^[2] S = Set.univ := by
      change pathInterval k23 (geodesicPaths k23)
        (pathInterval k23 (geodesicPaths k23) S) = Set.univ
      rw [k23_interval_eq_univ_of_inl_mem hinl.1 hinl.2, pathInterval_univ]
    exact Set.Subset.antisymm ((Set.subset_univ _).trans huniv2.symm.le)
      (iterate_pathInterval_subset_pathConvexHull k23 (geodesicPaths k23) 2 S)
  · by_cases hinr : ∃ i j : Fin 3, i ≠ j ∧ Sum.inr i ∈ S ∧ Sum.inr j ∈ S
    · rcases hinr with ⟨i, j, hij, hi, hj⟩
      have huniv2 : (pathInterval k23 (geodesicPaths k23))^[2] S = Set.univ :=
        k23_interval_eq_univ_of_inl_mem
          (inl_mem_pathInterval_geodesicPaths_k23_inr_pair hij hi hj 0)
          (inl_mem_pathInterval_geodesicPaths_k23_inr_pair hij hi hj 1)
      exact Set.Subset.antisymm ((Set.subset_univ _).trans huniv2.symm.le)
        (iterate_pathInterval_subset_pathConvexHull k23 (geodesicPaths k23) 2 S)
    · have hconv : IsPathConvex k23 (geodesicPaths k23) S := by
        rw [isPathConvex_iff_subset]; intro v hv; rw [mem_pathInterval_iff_mem_or_exists_ne] at hv
        rcases hv with hv | ⟨⟨u, w, p, hp⟩, hgeo, hu, hw, hne, hsup⟩
        · exact hv
        · dsimp only at hu hw hne hsup; rw [mem_geodesicPaths_iff] at hgeo; dsimp only at hgeo
          have hadj : k23.Adj u w := by
            rcases u with a | i <;> rcases w with b | j
            · fin_cases a <;> fin_cases b
              · exact (hne rfl).elim
              · exact (hinl ⟨hu, hw⟩).elim
              · exact (hinl ⟨hw, hu⟩).elim
              · exact (hne rfl).elim
            · exact k23_adj_inl_inr a j
            · exact k23_adj_inr_inl i b
            · exact (hinr ⟨i, j, fun h ↦ hne (congrArg Sum.inr h), hu, hw⟩).elim
          have hlen1 : p.length = 1 := hgeo.trans (k23.dist_eq_one_iff_adj.mpr hadj)
          rcases p with _ | ⟨_, _ | _⟩
          · simp at hlen1
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hsup
            rcases hsup with rfl | rfl <;> assumption
          · simp only [Walk.length_cons] at hlen1; omega
      rw [pathConvexHull_eq_self_iff.mpr hconv]
      change S = pathInterval k23 (geodesicPaths k23) (pathInterval k23 (geodesicPaths k23) S)
      rw [hconv, hconv]

/-- By contrast with geodesic intervals, `{Sum.inr 0, Sum.inr 1}` already generates `Set.univ` in a
single `allPathInterval` step on `completeBipartiteGraph (Fin 2) (Fin 3)`. -/
theorem allPathInterval_k23_pair :
    allPathInterval (completeBipartiteGraph (Fin 2) (Fin 3))
      ({Sum.inr 0, Sum.inr 1} : Set (Fin 2 ⊕ Fin 3)) = Set.univ := by
  let w : k23.Walk (Sum.inr 0) (Sum.inr 1) :=
    .cons (k23_adj_inr_inl 0 0) (.cons (k23_adj_inl_inr 0 2)
      (.cons (k23_adj_inr_inl 2 1) (.cons (k23_adj_inl_inr 1 1) .nil)))
  have hwpath : w.IsPath := by rw [Walk.isPath_def]; dsimp only [w]; decide
  ext x; simp only [Set.mem_univ, iff_true, mem_allPathInterval_iff]
  refine Or.inr ⟨Sum.inr 0, by simp, Sum.inr 1, by simp, by decide, w, hwpath, ?_⟩
  dsimp only [w]; rcases x with a | j
  · fin_cases a <;> simp
  · fin_cases j <;> simp

end CompleteBipartiteBenchmark

end PaperLib.SimpleGraph
