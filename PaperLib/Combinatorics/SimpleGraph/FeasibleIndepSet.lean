module

public import PaperLib.Combinatorics.SimpleGraph.IndepHitting

import Mathlib.Tactic.FinCases

/-!
# Feasible Independent Sets and Equivalence-Restricted Exclusions

This module develops independent sets constrained by a forbidden vertex set `F` and a pairwise
conflict relation `R` (typically an equivalence relation), together with maximal and maximum
feasible independent sets and restricted exclusion neighborhoods on canonical `SimpleGraph`
carriers:

1. **Feasible independent sets (`SimpleGraph.IsFeasibleIndepSet`)**: independent vertex sets
   disjoint from `F` whose distinct elements are pairwise `R`-unrelated, with downward
   monotonicity, empty/singleton criteria, isomorphism invariance, and
   `SimpleGraph.feasibleIndepFinsets`.
2. **Maximal and maximum feasible independent sets (`SimpleGraph.IsMaximalFeasibleIndepSet`,
   `SimpleGraph.IsFeasibleMaxIndepSet`)**: inclusion-maximal feasible independent sets,
   single-vertex insertion characterization, maximum independent sets that are feasible, and the
   finset `SimpleGraph.feasibleMaxIndepFinsets`.
3. **Restricted equivalence-class exclusions (`SimpleGraph.equivClassSet`,
   `SimpleGraph.exclRestricted`, `SimpleGraph.setExclRestricted`)**: for each vertex `v`, the set
   `SimpleGraph.equivClassSet R v \ (G.closedNeighborSet v ∪ F)` of vertices in the `R`-class of
   `v` lying outside both `N[v]` and `F`, finset versions, basic set algebra, disjointness and
   insertion/maximality characterizations under `Equivalence R`, induced-subgraph restriction
   formulas, and non-vacuity witnesses on `cycleGraph 4`.

## Main declarations

* `SimpleGraph.IsFeasibleIndepSet`, `SimpleGraph.isFeasibleIndepSet_def`,
  `SimpleGraph.isFeasibleIndepSet_iff`, `SimpleGraph.IsFeasibleIndepSet.isIndepSet`,
  `SimpleGraph.IsFeasibleIndepSet.disjoint`, `SimpleGraph.IsFeasibleIndepSet.not_rel`,
  `SimpleGraph.IsFeasibleIndepSet.mono`, `SimpleGraph.isFeasibleIndepSet_empty`,
  `SimpleGraph.isFeasibleIndepSet_singleton_iff`, `SimpleGraph.Iso.isFeasibleIndepSet_image_iff`,
  `SimpleGraph.feasibleIndepFinsets`, `SimpleGraph.feasibleIndepFinsets_def`,
  `SimpleGraph.mem_feasibleIndepFinsets_iff`.
* `SimpleGraph.IsMaximalFeasibleIndepSet`, `SimpleGraph.isMaximalFeasibleIndepSet_def`,
  `SimpleGraph.isMaximalFeasibleIndepSet_iff`,
  `SimpleGraph.isMaximalFeasibleIndepSet_iff_insert`, `SimpleGraph.IsFeasibleMaxIndepSet`,
  `SimpleGraph.isFeasibleMaxIndepSet_def`, `SimpleGraph.isFeasibleMaxIndepSet_iff`,
  `SimpleGraph.IsFeasibleMaxIndepSet.isMaximumIndepSet`,
  `SimpleGraph.IsFeasibleMaxIndepSet.isFeasibleIndepSet`,
  `SimpleGraph.IsFeasibleMaxIndepSet.isMaximalFeasibleIndepSet`,
  `SimpleGraph.feasibleMaxIndepFinsets`, `SimpleGraph.feasibleMaxIndepFinsets_def`,
  `SimpleGraph.mem_feasibleMaxIndepFinsets_iff`,
  `SimpleGraph.feasibleMaxIndepFinsets_subset_feasibleIndepFinsets`,
  `SimpleGraph.feasibleMaxIndepFinsets_subset_maxIndepFinsets`.
* `SimpleGraph.equivClassSet`, `SimpleGraph.equivClassSet_def`,
  `SimpleGraph.mem_equivClassSet_iff`, `SimpleGraph.equivClassFinset`,
  `SimpleGraph.equivClassFinset_def`, `SimpleGraph.coe_equivClassFinset`,
  `SimpleGraph.mem_equivClassFinset_iff`.
* `SimpleGraph.exclRestricted`, `SimpleGraph.exclRestricted_def`,
  `SimpleGraph.mem_exclRestricted_iff`, `SimpleGraph.exclRestrictedFinset`,
  `SimpleGraph.exclRestrictedFinset_def`, `SimpleGraph.coe_exclRestrictedFinset`,
  `SimpleGraph.mem_exclRestrictedFinset_iff`, `SimpleGraph.setExclRestricted`,
  `SimpleGraph.setExclRestricted_def`, `SimpleGraph.mem_setExclRestricted_iff`,
  `SimpleGraph.mem_setExclRestricted_iff_exists`, `SimpleGraph.finsetExclRestricted`,
  `SimpleGraph.finsetExclRestricted_def`, `SimpleGraph.coe_finsetExclRestricted`,
  `SimpleGraph.mem_finsetExclRestricted_iff`, `SimpleGraph.mem_finsetExclRestricted_iff_exists`.
* `SimpleGraph.exclRestricted_disjoint_closedNeighborSet`,
  `SimpleGraph.exclRestricted_disjoint_forbidden`, `SimpleGraph.self_notMem_exclRestricted`,
  `SimpleGraph.setExclRestricted_disjoint_forbidden`, `SimpleGraph.setExclRestricted_empty`,
  `SimpleGraph.setExclRestricted_singleton`, `SimpleGraph.setExclRestricted_union`,
  `SimpleGraph.mem_exclRestricted_comm`,
  `SimpleGraph.IsFeasibleIndepSet.pairwiseDisjoint_exclRestricted`,
  `SimpleGraph.IsFeasibleIndepSet.disjoint_setExclRestricted`,
  `SimpleGraph.IsFeasibleIndepSet.insert_iff`,
  `SimpleGraph.isMaximalFeasibleIndepSet_iff_compl_subset`,
  `SimpleGraph.finsetExclRestricted_empty`, `SimpleGraph.finsetExclRestricted_singleton`,
  `SimpleGraph.finsetExclRestricted_union`,
  `SimpleGraph.IsFeasibleIndepSet.pairwiseDisjoint_exclRestrictedFinset`,
  `SimpleGraph.IsFeasibleIndepSet.disjoint_finsetExclRestricted`,
  `SimpleGraph.IsFeasibleIndepSet.card_finsetExclRestricted_eq_sum`,
  `SimpleGraph.isMaximalFeasibleIndepSet_coe_iff_forall`,
  `SimpleGraph.image_induce_exclRestricted_eq`, `SimpleGraph.map_induce_exclRestrictedFinset`,
  `SimpleGraph.card_induce_exclRestrictedFinset`, `SimpleGraph.cycleGraph_four_feasible_witness`.
-/

public section

namespace SimpleGraph

/-! ### 1. Feasible Independent Sets -/

section FeasibleIndepSet

variable {V W : Type*}

/-- A vertex set `S` is a **feasible independent set** of `G` with respect to a forbidden set
`F` and a relation `R` if `S` is independent in `G`, disjoint from `F`, and contains no two
distinct `R`-related vertices. -/
def IsFeasibleIndepSet (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ Disjoint S F ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R u v

/-- Definitional expansion of `SimpleGraph.IsFeasibleIndepSet`. -/
theorem isFeasibleIndepSet_def (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (S : Set V) :
    G.IsFeasibleIndepSet F R S =
      (G.IsIndepSet S ∧ Disjoint S F ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R u v) := by
  rw [IsFeasibleIndepSet]

/-- Logical characterization of `SimpleGraph.IsFeasibleIndepSet`. -/
@[simp, grind =]
theorem isFeasibleIndepSet_iff (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (S : Set V) :
    G.IsFeasibleIndepSet F R S ↔
      G.IsIndepSet S ∧ Disjoint S F ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R u v := by
  rw [isFeasibleIndepSet_def]

/-- Every feasible independent set is an independent set. -/
theorem IsFeasibleIndepSet.isIndepSet {G : SimpleGraph V} {F : Set V} {R : V → V → Prop}
    {S : Set V} (h : G.IsFeasibleIndepSet F R S) : G.IsIndepSet S :=
  ((isFeasibleIndepSet_iff G F R S).mp h).1

/-- Every feasible independent set is disjoint from the forbidden set `F`. -/
theorem IsFeasibleIndepSet.disjoint {G : SimpleGraph V} {F : Set V} {R : V → V → Prop}
    {S : Set V} (h : G.IsFeasibleIndepSet F R S) : Disjoint S F :=
  ((isFeasibleIndepSet_iff G F R S).mp h).2.1

/-- Distinct vertices of a feasible independent set are unrelated under `R`. -/
theorem IsFeasibleIndepSet.not_rel {G : SimpleGraph V} {F : Set V} {R : V → V → Prop}
    {S : Set V} (h : G.IsFeasibleIndepSet F R S) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) : ¬ R u v :=
  ((isFeasibleIndepSet_iff G F R S).mp h).2.2 u hu v hv huv

/-- Every subset of a feasible independent set is feasible independent. -/
theorem IsFeasibleIndepSet.mono {G : SimpleGraph V} {F : Set V} {R : V → V → Prop}
    {S T : Set V} (hS : G.IsFeasibleIndepSet F R S) (hTS : T ⊆ S) :
    G.IsFeasibleIndepSet F R T := by
  rw [isFeasibleIndepSet_iff]
  refine ⟨hS.isIndepSet.mono hTS, hS.disjoint.mono_left hTS, ?_⟩
  intro u hu v hv huv
  exact hS.not_rel (hTS hu) (hTS hv) huv

/-- The empty vertex set is always a feasible independent set. -/
theorem isFeasibleIndepSet_empty (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) :
    G.IsFeasibleIndepSet F R ∅ := by
  simp [IsIndepSet]

/-- A singleton `{v}` is a feasible independent set if and only if `v ∉ F`. -/
theorem isFeasibleIndepSet_singleton_iff (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (v : V) : G.IsFeasibleIndepSet F R {v} ↔ v ∉ F := by
  simp [IsIndepSet]

/-- Graph isomorphisms preserve and reflect feasible independent sets under the transported
forbidden set and relation. -/
theorem Iso.isFeasibleIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set V) (R : V → V → Prop) (S : Set V) :
    H.IsFeasibleIndepSet (e '' F) (fun x y ↦ R (e.symm x) (e.symm y)) (e '' S) ↔
      G.IsFeasibleIndepSet F R S := by
  simp only [isFeasibleIndepSet_iff]
  refine ⟨fun ⟨hind, hdisj, hrel⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hind, hdisj, hrel⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb hab hadj
    exact hind (Set.mem_image_of_mem e ha) (Set.mem_image_of_mem e hb) (e.injective.ne hab)
      (e.map_adj_iff.mpr hadj)
  · rw [Set.disjoint_left] at hdisj ⊢
    intro a haS haF
    exact hdisj (Set.mem_image_of_mem e haS) (Set.mem_image_of_mem e haF)
  · intro u hu v hv huv hRuv
    have he := hrel (e u) (Set.mem_image_of_mem e hu) (e v) (Set.mem_image_of_mem e hv)
      (e.injective.ne huv)
    simp only [e.symm_apply_apply] at he
    exact he hRuv
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact hind ha hb (fun h' ↦ hab (congrArg e h')) (e.map_adj_iff.mp hadj)
  · exact (Set.disjoint_image_iff e.injective).mpr hdisj
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hR
    simp only [e.symm_apply_apply] at hR
    exact hrel a ha b hb (fun h' ↦ hab (congrArg e h')) hR

/-- The finset of all feasible independent subsets of a finite graph `G`. -/
noncomputable def feasibleIndepFinsets [Finite V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) : Finset (Finset V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun S : Finset V ↦ G.IsFeasibleIndepSet F R (S : Set V)

/-- Definitional expansion of `SimpleGraph.feasibleIndepFinsets`. -/
theorem feasibleIndepFinsets_def [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) [DecidablePred fun S : Finset V ↦ G.IsFeasibleIndepSet F R (S : Set V)] :
    G.feasibleIndepFinsets F R =
      Finset.univ.filter fun S : Finset V ↦ G.IsFeasibleIndepSet F R (S : Set V) := by
  classical
  ext S
  simp [feasibleIndepFinsets]

/-- Membership characterization for `SimpleGraph.feasibleIndepFinsets`. -/
@[simp, grind =]
theorem mem_feasibleIndepFinsets_iff [Finite V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (S : Finset V) :
    S ∈ G.feasibleIndepFinsets F R ↔ G.IsFeasibleIndepSet F R (S : Set V) := by
  classical
  simp [feasibleIndepFinsets]

end FeasibleIndepSet

/-! ### 2. Maximal and Maximum Feasible Independent Sets -/

section MaximalAndMaximum

variable {V : Type*}

/-- A vertex set `S` is a **maximal feasible independent set** of `(G, F, R)` if it is
inclusion-maximal among feasible independent sets. -/
def IsMaximalFeasibleIndepSet (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (S : Set V) : Prop :=
  Maximal (G.IsFeasibleIndepSet F R) S

/-- Definitional expansion of `SimpleGraph.IsMaximalFeasibleIndepSet`. -/
theorem isMaximalFeasibleIndepSet_def (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (S : Set V) :
    G.IsMaximalFeasibleIndepSet F R S = Maximal (G.IsFeasibleIndepSet F R) S := by
  rw [IsMaximalFeasibleIndepSet]

/-- Logical characterization of `SimpleGraph.IsMaximalFeasibleIndepSet`. -/
@[simp, grind =]
theorem isMaximalFeasibleIndepSet_iff (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (S : Set V) :
    G.IsMaximalFeasibleIndepSet F R S ↔
      G.IsFeasibleIndepSet F R S ∧
        ∀ ⦃T : Set V⦄, G.IsFeasibleIndepSet F R T → S ⊆ T → T ⊆ S := by
  rw [isMaximalFeasibleIndepSet_def, Maximal]

/-- Single-vertex insertion characterization of `SimpleGraph.IsMaximalFeasibleIndepSet`: a set `S`
is maximal feasible independent iff it is feasible independent and no single vertex outside `S` can
be inserted while preserving feasibility. -/
theorem isMaximalFeasibleIndepSet_iff_insert (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (S : Set V) :
    G.IsMaximalFeasibleIndepSet F R S ↔
      G.IsFeasibleIndepSet F R S ∧ ∀ v, v ∉ S → ¬ G.IsFeasibleIndepSet F R (insert v S) := by
  rw [isMaximalFeasibleIndepSet_iff]
  refine and_congr_right fun hS ↦ ⟨fun hmax v hv hins ↦ ?_, fun hno T hT hST v hvT ↦ ?_⟩
  · exact hv (hmax hins (Set.subset_insert v S) (Set.mem_insert v S))
  · by_contra hvS
    exact hno v hvS (hT.mono (Set.insert_subset_iff.mpr ⟨hvT, hST⟩))

/-- A finite vertex finset `S` is a **feasible maximum independent set** of `(G, F, R)` if it is
simultaneously a maximum independent set of `G` and a feasible independent set for `(F, R)`. -/
def IsFeasibleMaxIndepSet [Finite V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (S : Finset V) : Prop :=
  G.IsMaximumIndepSet S ∧ G.IsFeasibleIndepSet F R (S : Set V)

/-- Definitional expansion of `SimpleGraph.IsFeasibleMaxIndepSet`. -/
theorem isFeasibleMaxIndepSet_def [Finite V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (S : Finset V) :
    G.IsFeasibleMaxIndepSet F R S =
      (G.IsMaximumIndepSet S ∧ G.IsFeasibleIndepSet F R (S : Set V)) := by
  rw [IsFeasibleMaxIndepSet]

/-- Logical characterization of `SimpleGraph.IsFeasibleMaxIndepSet`. -/
@[simp, grind =]
theorem isFeasibleMaxIndepSet_iff [Finite V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (S : Finset V) :
    G.IsFeasibleMaxIndepSet F R S ↔
      G.IsMaximumIndepSet S ∧ G.IsFeasibleIndepSet F R (S : Set V) := by
  rw [isFeasibleMaxIndepSet_def]

/-- A feasible maximum independent set is a maximum independent set of `G`. -/
theorem IsFeasibleMaxIndepSet.isMaximumIndepSet [Finite V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {S : Finset V} (h : G.IsFeasibleMaxIndepSet F R S) :
    G.IsMaximumIndepSet S :=
  ((isFeasibleMaxIndepSet_iff G F R S).mp h).1

/-- A feasible maximum independent set is a feasible independent set. -/
theorem IsFeasibleMaxIndepSet.isFeasibleIndepSet [Finite V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {S : Finset V} (h : G.IsFeasibleMaxIndepSet F R S) :
    G.IsFeasibleIndepSet F R (S : Set V) :=
  ((isFeasibleMaxIndepSet_iff G F R S).mp h).2

/-- Every feasible maximum independent set is inclusion-maximal among feasible independent sets. -/
theorem IsFeasibleMaxIndepSet.isMaximalFeasibleIndepSet [Finite V] {G : SimpleGraph V}
    {F : Set V} {R : V → V → Prop} {S : Finset V} (h : G.IsFeasibleMaxIndepSet F R S) :
    G.IsMaximalFeasibleIndepSet F R (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isMaximalFeasibleIndepSet_iff]
  refine ⟨h.isFeasibleIndepSet, fun T hT hST v hvT ↦ ?_⟩
  by_contra hvS
  let T' : Finset V := T.toFinite.toFinset
  have hT'ind : G.IsIndepSet (T' : Set V) := by
    simpa [T'] using hT.isIndepSet
  have hsub : S ⊂ T' := (Finset.ssubset_iff_of_subset fun x hx ↦
    T.toFinite.mem_toFinset.mpr (hST hx)).mpr ⟨v, T.toFinite.mem_toFinset.mpr hvT, hvS⟩
  have hle := h.isMaximumIndepSet.maximum T' hT'ind
  exact absurd (Finset.card_lt_card hsub) (Nat.not_lt.mpr hle)

/-- The finset of all feasible maximum independent sets of `(G, F, R)`. -/
noncomputable def feasibleMaxIndepFinsets [Finite V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) : Finset (Finset V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun S : Finset V ↦ G.IsFeasibleMaxIndepSet F R S

/-- Definitional expansion of `SimpleGraph.feasibleMaxIndepFinsets`. -/
theorem feasibleMaxIndepFinsets_def [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) [DecidablePred fun S : Finset V ↦ G.IsFeasibleMaxIndepSet F R S] :
    G.feasibleMaxIndepFinsets F R =
      Finset.univ.filter fun S : Finset V ↦ G.IsFeasibleMaxIndepSet F R S := by
  classical
  ext S
  simp [feasibleMaxIndepFinsets]

/-- Membership characterization for `SimpleGraph.feasibleMaxIndepFinsets`. -/
@[simp, grind =]
theorem mem_feasibleMaxIndepFinsets_iff [Finite V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (S : Finset V) :
    S ∈ G.feasibleMaxIndepFinsets F R ↔ G.IsFeasibleMaxIndepSet F R S := by
  classical
  simp [feasibleMaxIndepFinsets]

/-- Every feasible maximum independent finset belongs to `G.feasibleIndepFinsets F R`. -/
theorem feasibleMaxIndepFinsets_subset_feasibleIndepFinsets [Finite V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) :
    G.feasibleMaxIndepFinsets F R ⊆ G.feasibleIndepFinsets F R := by
  intro S hS
  rw [mem_feasibleIndepFinsets_iff]
  exact ((G.mem_feasibleMaxIndepFinsets_iff F R S).mp hS).isFeasibleIndepSet

/-- Every feasible maximum independent finset belongs to `G.maxIndepFinsets`. -/
theorem feasibleMaxIndepFinsets_subset_maxIndepFinsets [Finite V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) :
    G.feasibleMaxIndepFinsets F R ⊆ G.maxIndepFinsets := by
  intro S hS
  rw [mem_maxIndepFinsets_iff]
  exact ((G.mem_feasibleMaxIndepFinsets_iff F R S).mp hS).isMaximumIndepSet

end MaximalAndMaximum

/-! ### 3. Equivalence Classes and Restricted Exclusions -/

section ExclRestricted

variable {V : Type*}

/-- The set `{w | R v w}` of vertices `R`-related to `v`. -/
def equivClassSet (R : V → V → Prop) (v : V) : Set V :=
  {w | R v w}

/-- Definitional expansion of `SimpleGraph.equivClassSet`. -/
theorem equivClassSet_def (R : V → V → Prop) (v : V) :
    equivClassSet R v = {w | R v w} := by
  rw [equivClassSet]

/-- Membership characterization for `SimpleGraph.equivClassSet`. -/
@[simp, grind =]
theorem mem_equivClassSet_iff (R : V → V → Prop) (v w : V) :
    w ∈ equivClassSet R v ↔ R v w := by
  rw [equivClassSet_def, Set.mem_ofPred_eq]

/-- The finset of vertices `R`-related to `v` in a `Fintype`. -/
noncomputable def equivClassFinset [Fintype V] (R : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ R v w

/-- Definitional expansion of `SimpleGraph.equivClassFinset`. -/
theorem equivClassFinset_def [Fintype V] (R : V → V → Prop) (v : V) [DecidablePred (R v)] :
    equivClassFinset R v = Finset.univ.filter fun w ↦ R v w := by
  classical
  ext w
  simp [equivClassFinset]

/-- Coercion of `SimpleGraph.equivClassFinset` to `Set V`. -/
@[simp, norm_cast]
theorem coe_equivClassFinset [Fintype V] (R : V → V → Prop) (v : V) :
    (equivClassFinset R v : Set V) = equivClassSet R v := by
  classical
  ext w
  simp [equivClassFinset]

/-- Membership characterization for `SimpleGraph.equivClassFinset`. -/
@[simp, grind =]
theorem mem_equivClassFinset_iff [Fintype V] (R : V → V → Prop) (v w : V) :
    w ∈ equivClassFinset R v ↔ R v w := by
  classical
  simp [equivClassFinset]

/-- The **restricted exclusion set** of a vertex `v` relative to `(G, F, R)`: all vertices
`R`-related to `v` outside the closed neighborhood `G.closedNeighborSet v` and outside `F`. -/
def exclRestricted (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (v : V) : Set V :=
  equivClassSet R v \ (G.closedNeighborSet v ∪ F)

/-- Definitional expansion of `SimpleGraph.exclRestricted`. -/
theorem exclRestricted_def (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (v : V) :
    G.exclRestricted F R v = equivClassSet R v \ (G.closedNeighborSet v ∪ F) := by
  rw [exclRestricted]

/-- Membership characterization for `SimpleGraph.exclRestricted`. -/
@[simp, grind =]
theorem mem_exclRestricted_iff (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (v w : V) :
    w ∈ G.exclRestricted F R v ↔ R v w ∧ w ≠ v ∧ ¬ G.Adj v w ∧ w ∉ F := by
  rw [exclRestricted_def, Set.mem_sdiff, mem_equivClassSet_iff, Set.mem_union,
    G.mem_closedNeighborSet v w]
  tauto

/-- The restricted exclusion set of a vertex `v` as a `Finset V`. -/
noncomputable def exclRestrictedFinset [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ w ∈ G.exclRestricted F R v

/-- Definitional expansion of `SimpleGraph.exclRestrictedFinset`. -/
theorem exclRestrictedFinset_def [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (v : V) [DecidablePred fun w ↦ w ∈ G.exclRestricted F R v] :
    G.exclRestrictedFinset F R v = Finset.univ.filter fun w ↦ w ∈ G.exclRestricted F R v := by
  classical
  ext w
  simp [exclRestrictedFinset]

/-- Coercion of `SimpleGraph.exclRestrictedFinset` to `Set V`. -/
@[simp, norm_cast]
theorem coe_exclRestrictedFinset [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (v : V) :
    (G.exclRestrictedFinset F R v : Set V) = G.exclRestricted F R v := by
  classical
  ext w
  simp [exclRestrictedFinset]

/-- Membership characterization for `SimpleGraph.exclRestrictedFinset`. -/
@[simp, grind =]
theorem mem_exclRestrictedFinset_iff [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (v w : V) :
    w ∈ G.exclRestrictedFinset F R v ↔ R v w ∧ w ≠ v ∧ ¬ G.Adj v w ∧ w ∉ F := by
  classical
  simp [exclRestrictedFinset]

/-- The **restricted exclusion set** of a vertex set `U`: the union of `G.exclRestricted F R u`
over all `u ∈ U`. -/
def setExclRestricted (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (U : Set V) : Set V :=
  ⋃ u ∈ U, G.exclRestricted F R u

/-- Definitional expansion of `SimpleGraph.setExclRestricted`. -/
theorem setExclRestricted_def (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (U : Set V) :
    G.setExclRestricted F R U = ⋃ u ∈ U, G.exclRestricted F R u := by
  rw [setExclRestricted]

/-- Membership characterization for `SimpleGraph.setExclRestricted` in terms of `exclRestricted`. -/
theorem mem_setExclRestricted_iff_exists (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (U : Set V) (w : V) :
    w ∈ G.setExclRestricted F R U ↔ ∃ u ∈ U, w ∈ G.exclRestricted F R u := by
  rw [setExclRestricted_def]
  simp only [Set.mem_iUnion, exists_prop]

/-- Membership characterization for `SimpleGraph.setExclRestricted`. -/
@[simp, grind =]
theorem mem_setExclRestricted_iff (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (U : Set V)
    (w : V) :
    w ∈ G.setExclRestricted F R U ↔ ∃ u ∈ U, R u w ∧ w ≠ u ∧ ¬ G.Adj u w ∧ w ∉ F := by
  simp [mem_setExclRestricted_iff_exists]

/-- The restricted exclusion finset of a vertex finset `U`. -/
noncomputable def finsetExclRestricted [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (U : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ w ∈ G.setExclRestricted F R (U : Set V)

/-- Definitional expansion of `SimpleGraph.finsetExclRestricted` as a `biUnion`. -/
theorem finsetExclRestricted_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (U : Finset V) :
    G.finsetExclRestricted F R U = U.biUnion (G.exclRestrictedFinset F R) := by
  classical
  ext w
  simp [finsetExclRestricted]

/-- Coercion of `SimpleGraph.finsetExclRestricted` to `Set V`. -/
@[simp, norm_cast]
theorem coe_finsetExclRestricted [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (U : Finset V) :
    (G.finsetExclRestricted F R U : Set V) = G.setExclRestricted F R (U : Set V) := by
  classical
  ext w
  simp [finsetExclRestricted]

/-- Membership characterization for `SimpleGraph.finsetExclRestricted` in terms of
`exclRestricted`. -/
theorem mem_finsetExclRestricted_iff_exists [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (U : Finset V) (w : V) :
    w ∈ G.finsetExclRestricted F R U ↔ ∃ u ∈ U, w ∈ G.exclRestricted F R u := by
  classical
  simp [finsetExclRestricted]

/-- Membership characterization for `SimpleGraph.finsetExclRestricted`. -/
@[simp, grind =]
theorem mem_finsetExclRestricted_iff [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (U : Finset V) (w : V) :
    w ∈ G.finsetExclRestricted F R U ↔ ∃ u ∈ U, R u w ∧ w ≠ u ∧ ¬ G.Adj u w ∧ w ∉ F := by
  classical
  simp [finsetExclRestricted]

/-- `G.exclRestricted F R v` is disjoint from the closed neighborhood `G.closedNeighborSet v`. -/
theorem exclRestricted_disjoint_closedNeighborSet (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (v : V) :
    Disjoint (G.exclRestricted F R v) (G.closedNeighborSet v) := by
  rw [Set.disjoint_left]
  intro w hw hv
  rw [mem_exclRestricted_iff] at hw
  rw [G.mem_closedNeighborSet v w] at hv
  tauto

/-- `G.exclRestricted F R v` is disjoint from the forbidden set `F`. -/
theorem exclRestricted_disjoint_forbidden (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (v : V) : Disjoint (G.exclRestricted F R v) F := by
  rw [Set.disjoint_left]
  intro w hw
  exact ((mem_exclRestricted_iff G F R v w).mp hw).2.2.2

/-- A vertex never lies in its own restricted exclusion set. -/
theorem self_notMem_exclRestricted (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (v : V) :
    v ∉ G.exclRestricted F R v := by
  intro hv
  exact ((mem_exclRestricted_iff G F R v v).mp hv).2.1 rfl

/-- `G.setExclRestricted F R U` is disjoint from the forbidden set `F`. -/
theorem setExclRestricted_disjoint_forbidden (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (U : Set V) : Disjoint (G.setExclRestricted F R U) F := by
  rw [Set.disjoint_left]
  intro w hw
  obtain ⟨u, _, huw⟩ := (G.mem_setExclRestricted_iff_exists F R U w).mp hw
  exact ((mem_exclRestricted_iff G F R u w).mp huw).2.2.2

/-- The restricted exclusion set of the empty vertex set is empty. -/
@[simp]
theorem setExclRestricted_empty (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) :
    G.setExclRestricted F R ∅ = ∅ := by
  ext w
  simp

/-- The restricted exclusion set of a singleton `{v}` is `G.exclRestricted F R v`. -/
@[simp]
theorem setExclRestricted_singleton (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (v : V) :
    G.setExclRestricted F R {v} = G.exclRestricted F R v := by
  ext w
  simp

/-- The restricted exclusion set distributes over set union. -/
theorem setExclRestricted_union (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (U W : Set V) :
    G.setExclRestricted F R (U ∪ W) =
      G.setExclRestricted F R U ∪ G.setExclRestricted F R W := by
  ext w
  simp only [Set.mem_union, mem_setExclRestricted_iff_exists]
  constructor
  · rintro ⟨u, huU | huW, hw⟩
    · exact Or.inl ⟨u, huU, hw⟩
    · exact Or.inr ⟨u, huW, hw⟩
  · rintro (⟨u, huU, hw⟩ | ⟨u, huW, hw⟩)
    · exact ⟨u, Or.inl huU, hw⟩
    · exact ⟨u, Or.inr huW, hw⟩

/-- When `R` is an equivalence relation and `v, w ∉ F`, restricted exclusion membership is
symmetric. -/
theorem mem_exclRestricted_comm (G : SimpleGraph V) (F : Set V) {R : V → V → Prop}
    (hR : Equivalence R) {v w : V} (hv : v ∉ F) (hw : w ∉ F) :
    w ∈ G.exclRestricted F R v ↔ v ∈ G.exclRestricted F R w := by
  simp only [mem_exclRestricted_iff]
  constructor
  · rintro ⟨hvw, hne, hadj, -⟩
    exact ⟨hR.symm hvw, hne.symm, fun h ↦ hadj h.symm, hv⟩
  · rintro ⟨hwv, hne, hadj, -⟩
    exact ⟨hR.symm hwv, hne.symm, fun h ↦ hadj h.symm, hw⟩

/-- When `R` is an equivalence relation, the restricted exclusion sets of vertices in a feasible
independent set `S` are pairwise disjoint. -/
theorem IsFeasibleIndepSet.pairwiseDisjoint_exclRestricted {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {S : Set V} (hS : G.IsFeasibleIndepSet F R S) (hR : Equivalence R) :
    Set.Pairwise S (Function.onFun Disjoint (G.exclRestricted F R)) := by
  intro u hu v hv huv
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro w hwu hwv
  rw [mem_exclRestricted_iff] at hwu hwv
  exact hS.not_rel hu hv huv (hR.trans hwu.1 (hR.symm hwv.1))

/-- Every feasible independent set `S` is disjoint from its own restricted exclusion set
`G.setExclRestricted F R S`. -/
theorem IsFeasibleIndepSet.disjoint_setExclRestricted {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {S : Set V} (hS : G.IsFeasibleIndepSet F R S) :
    Disjoint S (G.setExclRestricted F R S) := by
  rw [Set.disjoint_left]
  intro v hvS hvE
  obtain ⟨u, huS, hRuv, hvu, -, -⟩ := (G.mem_setExclRestricted_iff F R S v).mp hvE
  exact hS.not_rel huS hvS hvu.symm hRuv

/-- When `R` is an equivalence relation, a vertex `v ∉ S` can be inserted into a feasible
independent set `S` while preserving feasibility if and only if `v` lies outside
`G.setClosedNeighborSet S`, outside `F`, and outside `G.setExclRestricted F R S`. -/
theorem IsFeasibleIndepSet.insert_iff {G : SimpleGraph V} {F : Set V} {R : V → V → Prop}
    {S : Set V} (hS : G.IsFeasibleIndepSet F R S) (hR : Equivalence R) {v : V} (hv : v ∉ S) :
    G.IsFeasibleIndepSet F R (insert v S) ↔
      v ∉ G.setClosedNeighborSet S ∧ v ∉ F ∧ v ∉ G.setExclRestricted F R S := by
  rw [isFeasibleIndepSet_iff, G.mem_setClosedNeighborSet S v,
    G.mem_setExclRestricted_iff F R S v]
  constructor
  · rintro ⟨hind, hdisj, hrel⟩
    have hvF : v ∉ F := (Set.disjoint_left.mp hdisj) (Set.mem_insert v S)
    have hno_adj : ¬ ∃ u ∈ S, G.Adj u v := by
      rintro ⟨u, huS, huv⟩
      exact hind (Set.mem_insert_of_mem v huS) (Set.mem_insert v S) (G.ne_of_adj huv) huv
    refine ⟨not_or.mpr ⟨hv, hno_adj⟩, hvF, ?_⟩
    rintro ⟨u, huS, hRuv, -, -, -⟩
    have hvu : u ≠ v := fun heq ↦ hv (heq ▸ huS)
    exact hrel u (Set.mem_insert_of_mem v huS) v (Set.mem_insert v S) hvu hRuv
  · rintro ⟨hnotN, hvF, hnotE⟩
    rw [not_or] at hnotN
    have hno_adj : ∀ u ∈ S, ¬ G.Adj u v := by
      intro u huS huv
      exact hnotN.2 ⟨u, huS, huv⟩
    have hno_rel : ∀ u ∈ S, ¬ R u v := by
      intro u huS hRuv
      have hvu : v ≠ u := fun heq ↦ hv (heq ▸ huS)
      exact hnotE ⟨u, huS, hRuv, hvu, hno_adj u huS, hvF⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact fun hadj ↦ hno_adj b hb hadj.symm
      · exact hno_adj a ha
      · exact hS.isIndepSet ha hb hab
    · rw [Set.disjoint_insert_left]
      exact ⟨hvF, hS.disjoint⟩
    · rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact fun hRvb ↦ hno_rel b hb (hR.symm hRvb)
      · exact hno_rel a ha
      · exact hS.not_rel ha hb hab

/-- When `R` is an equivalence relation and `S` is a feasible independent set, `S` is maximal
feasible independent if and only if every vertex outside `G.setClosedNeighborSet S` lies in
`F ∪ G.setExclRestricted F R S`. -/
theorem isMaximalFeasibleIndepSet_iff_compl_subset {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} (hR : Equivalence R) {S : Set V} (hS : G.IsFeasibleIndepSet F R S) :
    G.IsMaximalFeasibleIndepSet F R S ↔
      Set.univ \ G.setClosedNeighborSet S ⊆ F ∪ G.setExclRestricted F R S := by
  rw [isMaximalFeasibleIndepSet_iff_insert]
  refine ⟨fun ⟨_, hno⟩ v hv ↦ ?_, fun hsub ↦ ⟨hS, fun v hvS hins ↦ ?_⟩⟩
  · rw [Set.mem_sdiff] at hv
    have hvS : v ∉ S := fun hvS ↦
      hv.2 ((G.mem_setClosedNeighborSet S v).mpr (Or.inl hvS))
    have hnot := hno v hvS
    rw [hS.insert_iff hR hvS] at hnot
    by_contra hvFE
    rw [Set.mem_union, not_or] at hvFE
    exact hnot ⟨hv.2, hvFE.1, hvFE.2⟩
  · have hins' := (hS.insert_iff hR hvS).mp hins
    have hvmem : v ∈ Set.univ \ G.setClosedNeighborSet S := ⟨Set.mem_univ v, hins'.1⟩
    have hvFE := hsub hvmem
    rcases hvFE with hvF | hvE
    · exact hins'.2.1 hvF
    · exact hins'.2.2 hvE

/-- The restricted exclusion finset of the empty finset is empty. -/
@[simp]
theorem finsetExclRestricted_empty [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) : G.finsetExclRestricted F R ∅ = ∅ := by
  rw [← Finset.coe_inj, coe_finsetExclRestricted, Finset.coe_empty, setExclRestricted_empty]

/-- The restricted exclusion finset of a singleton `{v}` is `G.exclRestrictedFinset F R v`. -/
@[simp]
theorem finsetExclRestricted_singleton [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (v : V) :
    G.finsetExclRestricted F R {v} = G.exclRestrictedFinset F R v := by
  rw [← Finset.coe_inj, coe_finsetExclRestricted, Finset.coe_singleton,
    setExclRestricted_singleton, coe_exclRestrictedFinset]

/-- The restricted exclusion finset distributes over finset union. -/
theorem finsetExclRestricted_union [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (U W : Finset V) :
    G.finsetExclRestricted F R (U ∪ W) =
      G.finsetExclRestricted F R U ∪ G.finsetExclRestricted F R W := by
  rw [← Finset.coe_inj, coe_finsetExclRestricted, Finset.coe_union, setExclRestricted_union,
    Finset.coe_union, coe_finsetExclRestricted, coe_finsetExclRestricted]

/-- When `R` is an equivalence relation, the restricted exclusion finsets of vertices in a
feasible independent finset `S` are pairwise disjoint. -/
theorem IsFeasibleIndepSet.pairwiseDisjoint_exclRestrictedFinset [Fintype V] {G : SimpleGraph V}
    {F : Set V} {R : V → V → Prop} {S : Finset V} (hS : G.IsFeasibleIndepSet F R (S : Set V))
    (hR : Equivalence R) :
    (S : Set V).Pairwise (Function.onFun Disjoint (G.exclRestrictedFinset F R)) := by
  intro u hu v hv huv
  dsimp only [Function.onFun]
  rw [← Finset.disjoint_coe, coe_exclRestrictedFinset, coe_exclRestrictedFinset]
  exact hS.pairwiseDisjoint_exclRestricted hR hu hv huv

/-- Every feasible independent finset `S` is disjoint from `G.finsetExclRestricted F R S`. -/
theorem IsFeasibleIndepSet.disjoint_finsetExclRestricted [Fintype V] {G : SimpleGraph V}
    {F : Set V} {R : V → V → Prop} {S : Finset V} (hS : G.IsFeasibleIndepSet F R (S : Set V)) :
    Disjoint S (G.finsetExclRestricted F R S) := by
  rw [← Finset.disjoint_coe, coe_finsetExclRestricted]
  exact hS.disjoint_setExclRestricted

/-- When `R` is an equivalence relation, the cardinality of `G.finsetExclRestricted F R S` for a
feasible independent finset `S` is the sum of `(G.exclRestrictedFinset F R u).card` over
`u ∈ S`. -/
theorem IsFeasibleIndepSet.card_finsetExclRestricted_eq_sum [Fintype V]
    {G : SimpleGraph V} {F : Set V} {R : V → V → Prop} {S : Finset V}
    (hS : G.IsFeasibleIndepSet F R (S : Set V)) (hR : Equivalence R) :
    (G.finsetExclRestricted F R S).card = ∑ u ∈ S, (G.exclRestrictedFinset F R u).card := by
  classical
  rw [G.finsetExclRestricted_def F R S]
  exact Finset.card_biUnion (hS.pairwiseDisjoint_exclRestrictedFinset hR)

/-- Finset-neighborhood characterization of maximal feasible independent finsets when `R` is an
equivalence relation. -/
theorem isMaximalFeasibleIndepSet_coe_iff_forall [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set V} {R : V → V → Prop} (hR : Equivalence R) {S : Finset V}
    (hS : G.IsFeasibleIndepSet F R (S : Set V)) :
    G.IsMaximalFeasibleIndepSet F R (S : Set V) ↔
      ∀ v : V, v ∉ G.finsetClosedNeighborFinset S → v ∈ F ∨ v ∈ G.finsetExclRestricted F R S := by
  rw [isMaximalFeasibleIndepSet_iff_compl_subset hR hS, Set.subset_def]
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
    ← G.coe_finsetClosedNeighborFinset S, ← G.coe_finsetExclRestricted F R S, Finset.mem_coe]

/-- Image of a restricted exclusion set of an induced subgraph under subtype inclusion. -/
theorem image_induce_exclRestricted_eq (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (V' : Set V) (v : V') :
    Subtype.val '' ((G.induce V').exclRestricted {x : V' | x.1 ∈ F}
      (fun x y ↦ R x.1 y.1) v) =
      G.exclRestricted F R v.1 ∩ V' := by
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, mem_exclRestricted_iff, Set.mem_ofPred_eq,
    induce_adj, Subtype.exists]
  constructor
  · rintro ⟨x, hxV', ⟨hR, hne, hadj, hxF⟩, rfl⟩
    exact ⟨⟨hR, fun heq ↦ hne (Subtype.ext heq), hadj, hxF⟩, hxV'⟩
  · rintro ⟨⟨hR, hne, hadj, hwF⟩, hwV'⟩
    exact ⟨w, hwV', ⟨hR, fun heq ↦ hne (congrArg Subtype.val heq), hadj, hwF⟩, rfl⟩

/-- `Finset.map` form of induced-subgraph restricted exclusion finsets. -/
theorem map_induce_exclRestrictedFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) (V' : Set V) [Fintype V'] (v : V') :
    ((G.induce V').exclRestrictedFinset {x : V' | x.1 ∈ F}
      (fun x y ↦ R x.1 y.1) v).map (Function.Embedding.subtype (· ∈ V')) =
      G.exclRestrictedFinset F R v.1 ∩ V'.toFinset := by
  rw [← Finset.coe_inj, Finset.coe_map, Finset.coe_inter, coe_exclRestrictedFinset,
    coe_exclRestrictedFinset, Set.coe_toFinset]
  exact G.image_induce_exclRestricted_eq F R V' v

/-- Cardinality of a restricted exclusion finset in an induced subgraph. -/
theorem card_induce_exclRestrictedFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) (V' : Set V) [Fintype V'] (v : V') :
    ((G.induce V').exclRestrictedFinset {x : V' | x.1 ∈ F}
      (fun x y ↦ R x.1 y.1) v).card =
      (G.exclRestrictedFinset F R v.1 ∩ V'.toFinset).card := by
  rw [← G.map_induce_exclRestrictedFinset F R V' v, Finset.card_map]

/-- Non-vacuity witness on `cycleGraph 4` with forbidden set `{0}` and equivalence relation
identifying `{1, 3}`: `R` is an equivalence relation, `{1}` is maximal feasible independent while
`{0, 2}` and `{1, 3}` fail feasibility, `exclRestricted` at `1` equals `{3}`, and `{0, 2}` is a
feasible maximum independent set when restricting only `{1}` with equality `R`. -/
theorem cycleGraph_four_feasible_witness :
    let F : Set (Fin 4) := {0}
    let R : Fin 4 → Fin 4 → Prop := fun u v ↦ u = v ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
    Equivalence R ∧
      (cycleGraph 4).IsMaximalFeasibleIndepSet F R {1} ∧
      ¬ (cycleGraph 4).IsFeasibleIndepSet F R ({0, 2} : Set (Fin 4)) ∧
      ¬ (cycleGraph 4).IsFeasibleIndepSet F R ({1, 3} : Set (Fin 4)) ∧
      (cycleGraph 4).exclRestricted F R 1 = {3} ∧
      (cycleGraph 4).IsFeasibleMaxIndepSet {1} (fun u v ↦ u = v) {0, 2} := by
  intro F R
  have hR : Equivalence R := by
    refine ⟨fun _ ↦ Or.inl rfl, fun {x y} h ↦ ?_, fun {x y z} hxy hyz ↦ ?_⟩
    · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hyz with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [R]
  have h1 : (cycleGraph 4).IsFeasibleIndepSet F R {1} := by
    rw [isFeasibleIndepSet_singleton_iff]
    decide
  have hexcl : (cycleGraph 4).exclRestricted F R 1 = {3} := by
    ext w
    rw [mem_exclRestricted_iff, Set.mem_singleton_iff]
    fin_cases w <;> decide
  have hmax1 : (cycleGraph 4).IsMaximalFeasibleIndepSet F R {1} := by
    rw [isMaximalFeasibleIndepSet_iff_compl_subset hR h1]
    intro v hv
    rw [Set.mem_sdiff, mem_setClosedNeighborSet] at hv
    rw [Set.mem_union, setExclRestricted_singleton, hexcl, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    fin_cases v <;>
      first
      | exact absurd (by decide : _ ∨ ∃ u ∈ ({1} : Set (Fin 4)), (cycleGraph 4).Adj u _) hv.2
      | decide
  have hnot02 : ¬ (cycleGraph 4).IsFeasibleIndepSet F R ({0, 2} : Set (Fin 4)) := by
    intro h
    exact (Set.disjoint_left.mp h.disjoint) (by decide : (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)))
      (by decide : (0 : Fin 4) ∈ F)
  have hnot13 : ¬ (cycleGraph 4).IsFeasibleIndepSet F R ({1, 3} : Set (Fin 4)) := by
    intro h
    exact h.not_rel (by decide) (by decide) (by decide) (by decide : R 1 3)
  have hfmax : (cycleGraph 4).IsFeasibleMaxIndepSet {1} (fun u v ↦ u = v) {0, 2} := by
    rw [isFeasibleMaxIndepSet_iff, ← mem_maxIndepFinsets_iff, maxIndepFinsets_cycleGraph_four]
    refine ⟨by simp, ?_⟩
    rw [isFeasibleIndepSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab hadj
      fin_cases a <;> fin_cases b <;> revert ha hb hab hadj <;> decide
    · rw [Set.disjoint_left]
      intro a ha
      fin_cases a <;> revert ha <;> decide
    · intro u hu v hv huv heq
      exact huv heq
  exact ⟨hR, hmax1, hnot02, hnot13, hexcl, hfmax⟩

end ExclRestricted

end SimpleGraph
