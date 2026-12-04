module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Multitype Neveu Plane Trees, Offspring Projections, and Bienaymé–Galton–Watson Tree Measures

Combinatorial and measure-theoretic foundations of multitype plane trees and Bienaymé–Galton–Watson
(BGW) random trees in Neveu's Ulam–Harris formalism on `List ℕ`:

1. **Neveu multitype plane trees and finite multitype trees**: `MultitypePlaneTree` and
   `FiniteMultitypeTree` with `label` extensionality, canonical embedding `toMultitypePlaneTree`,
   `rootType`, `vertexType`, `outdegree`, `childrenTypes`, `typeCount`, constructors `singleVertex`
   and `ofRootChildren`, radius-$r$ ball truncation `truncTree`, product-label and discrete
   measurable structures, countability, and `measurable_truncTree`.
2. **Offspring projections, PGFs, mean matrices, incidence matrices, and criticality**:
   count projection `wordProj` and `multitypeProj`, `IsNondegenerateMultitype`,
   `HasSmallExpMomentsMultitype`, `multitypePGF` and `multitypeProjPGF`, `multitypeMeanMatrix` and
   `multitypeProjMeanMatrix`, `multitypeIncidenceMatrix` and `multitypeProjIncidenceMatrix`, and
   `IsCriticalMultitype`, `IsIrreducibleMultitype`, `IsCriticalMultitypeProj`,
   `IsIrreducibleMultitypeProj`, plus support invariance and equivalence with mean-matrix
   irreducibility under finite first moments.
3. **Canonical multitype BGW tree measure and finite tree weights**: environment space
   `MultitypeEnv` and `multitypeEnvMeasure`, recursive realization `evalMultitypeLabel` and
   `buildMultitypeTree`, pushforward law `multitypeBGWMeasure`, finite tree weight `treeWeight`,
   exact singleton mass `multitypeBGWMeasure_singleton_finite`, countable finite-tree summation
   `multitypeBGWMeasure_setOf_finite_eq_tsum`, and concrete `Fin 2` witnesses.

## Main declarations

- `ProbabilityTheory.MultitypePlaneTree`, `ProbabilityTheory.FiniteMultitypeTree`,
  `ProbabilityTheory.FiniteMultitypeTree.toMultitypePlaneTree`,
  `ProbabilityTheory.FiniteMultitypeTree.singleVertex`,
  `ProbabilityTheory.FiniteMultitypeTree.ofRootChildren`, `ProbabilityTheory.truncTree`,
  `ProbabilityTheory.measurable_truncTree`.
- `ProbabilityTheory.wordProj`, `ProbabilityTheory.multitypeProj`,
  `ProbabilityTheory.IsNondegenerateMultitype`, `ProbabilityTheory.HasSmallExpMomentsMultitype`,
  `ProbabilityTheory.multitypePGF`, `ProbabilityTheory.multitypeProjPGF`,
  `ProbabilityTheory.multitypeMeanMatrix`, `ProbabilityTheory.multitypeProjMeanMatrix`,
  `ProbabilityTheory.multitypeIncidenceMatrix`, `ProbabilityTheory.multitypeProjIncidenceMatrix`,
  `ProbabilityTheory.IsCriticalMultitype`, `ProbabilityTheory.IsIrreducibleMultitype`,
  `ProbabilityTheory.IsCriticalMultitypeProj`, `ProbabilityTheory.IsIrreducibleMultitypeProj`,
  `ProbabilityTheory.isIrreducibleMultitype_iff_multitypeMeanMatrix`,
  `ProbabilityTheory.isIrreducibleMultitype_iff_of_eq_zero_iff`.
- `ProbabilityTheory.MultitypeEnv`, `ProbabilityTheory.multitypeEnvMeasure`,
  `ProbabilityTheory.evalMultitypeLabel`, `ProbabilityTheory.buildMultitypeTree`,
  `ProbabilityTheory.multitypeBGWMeasure`, `ProbabilityTheory.treeWeight`,
  `ProbabilityTheory.treeWeight_singleVertex`, `ProbabilityTheory.treeWeight_ofRootChildren`,
  `ProbabilityTheory.multitypeBGWMeasure_singleton_finite`,
  `ProbabilityTheory.multitypeBGWMeasure_setOf_finite_eq_tsum`,
  `ProbabilityTheory.finTwoBalancedMultitype`, `ProbabilityTheory.finTwoBalancedMultitype_apply`,
  `ProbabilityTheory.finTwoBalancedMultitype_properties`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Neveu plane trees, finite multitype trees, and radius-$r$ ball truncations -/

section PlaneTrees

private lemma list_ofFn_getElem_map {α β : Type*} (l : List α) (g : α → β) :
    (List.ofFn fun k : Fin l.length ↦ g l[k.1]) = l.map g :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Possibly infinite rooted plane tree in Neveu's formalism on `List ℕ` with types in `ι`. -/
structure MultitypePlaneTree (ι : Type*) where
  /-- Underlying set of Ulam–Harris words belonging to the plane tree. -/
  vertices : Set (List ℕ)
  /-- The root word `[]` belongs to `vertices`. -/
  nil_mem : [] ∈ vertices
  /-- Prefix closure: every ancestor of a vertex in `vertices` belongs to `vertices`. -/
  prefix_mem : ∀ {u v : List ℕ}, u <+: v → v ∈ vertices → u ∈ vertices
  /-- Plane-order child interval condition: children of `u` are `u ++ [i]` for `i < k`. -/
  exists_outdegree : ∀ u ∈ vertices, ∃ k : ℕ, ∀ i : ℕ, u ++ [i] ∈ vertices ↔ i < k
  /-- Optional vertex-type labeling on `List ℕ`, equal to `none` outside `vertices`. -/
  label : List ℕ → Option ι
  /-- Support compatibility: `(label u).isSome` holds if and only if `u ∈ vertices`. -/
  label_isSome_iff : ∀ u, (label u).isSome ↔ u ∈ vertices

namespace MultitypePlaneTree
variable {ι : Type*}

/-- Two multitype plane trees are equal if and only if they have the same `label` function. -/
@[ext] theorem ext {T₁ T₂ : MultitypePlaneTree ι} (h : ∀ u, T₁.label u = T₂.label u) : T₁ = T₂ := by
  have hvert : T₁.vertices = T₂.vertices := by
    ext u; rw [← T₁.label_isSome_iff, ← T₂.label_isSome_iff, h u]
  cases T₁; cases T₂; simp only [mk.injEq]; exact ⟨hvert, funext h⟩

/-- `MultitypePlaneTree.label` is injective. -/
theorem label_injective : Function.Injective (MultitypePlaneTree.label (ι := ι)) :=
  fun _ _ h ↦ ext (congrFun h)
@[simp, grind =] theorem label_eq_none_iff (T : MultitypePlaneTree ι) (u : List ℕ) :
    T.label u = none ↔ u ∉ T.vertices := by rw [← T.label_isSome_iff u]; cases T.label u <;> simp

/-- Type assigned to a vertex `u ∈ T.vertices`. -/
def vertexType (T : MultitypePlaneTree ι) (u : List ℕ) (hu : u ∈ T.vertices) : ι :=
  (T.label u).get ((T.label_isSome_iff u).mpr hu)
theorem vertexType_def (T : MultitypePlaneTree ι) (u : List ℕ) (hu : u ∈ T.vertices) :
    T.vertexType u hu = (T.label u).get ((T.label_isSome_iff u).mpr hu) := by rfl
/-- On any vertex `u ∈ T.vertices`, `T.label u` equals `some (T.vertexType u hu)`. -/
theorem label_eq_some_vertexType (T : MultitypePlaneTree ι) {u : List ℕ} (hu : u ∈ T.vertices) :
    T.label u = some (T.vertexType u hu) := (Option.some_get _).symm

/-- Type of the root vertex `[]` of `T`. -/
def rootType (T : MultitypePlaneTree ι) : ι := T.vertexType [] T.nil_mem
theorem rootType_def (T : MultitypePlaneTree ι) : T.rootType = T.vertexType [] T.nil_mem := by rfl
@[simp, grind =] theorem vertexType_nil (T : MultitypePlaneTree ι) :
    T.vertexType [] T.nil_mem = T.rootType := by rfl
@[simp, grind =] theorem label_nil (T : MultitypePlaneTree ι) :
    T.label [] = some T.rootType := T.label_eq_some_vertexType T.nil_mem

private lemma outdegree_unique {P : ℕ → Prop} {k₁ k₂ : ℕ}
    (h₁ : ∀ i, P i ↔ i < k₁) (h₂ : ∀ i, P i ↔ i < k₂) : k₁ = k₂ := by
  have h12 : ¬ k₁ < k₂ := fun hlt ↦ Nat.lt_irrefl k₁ ((h₁ k₁).mp ((h₂ k₁).mpr hlt))
  have h21 : ¬ k₂ < k₁ := fun hlt ↦ Nat.lt_irrefl k₂ ((h₂ k₂).mp ((h₁ k₂).mpr hlt)); omega

/-- Outdegree (number of children) $k_u(T)$ of a word $u \in \mathrm{List}\;\mathbb{N}$ in $T$,
equal to $0$ when $u \notin T.\mathrm{vertices}$. -/
noncomputable def outdegree (T : MultitypePlaneTree ι) (u : List ℕ) : ℕ := by
  classical
  exact if hu : u ∈ T.vertices then Classical.choose (T.exists_outdegree u hu) else 0
/-- A child word `u ++ [i]` belongs to `T.vertices` if and only if `i < T.outdegree u`. -/
@[simp, grind =] theorem snoc_mem_vertices_iff (T : MultitypePlaneTree ι) (u : List ℕ) (i : ℕ) :
    u ++ [i] ∈ T.vertices ↔ i < T.outdegree u := by
  classical
  rw [outdegree]; split_ifs with hu
  · exact Classical.choose_spec (T.exists_outdegree u hu) i
  · exact ⟨fun hm ↦ (hu (T.prefix_mem ⟨[_], rfl⟩ hm)).elim, by omega⟩
@[simp, grind =] theorem singleton_mem_vertices_iff (T : MultitypePlaneTree ι) (i : ℕ) :
    [i] ∈ T.vertices ↔ i < T.outdegree [] := T.snoc_mem_vertices_iff [] i
/-- Uniqueness characterization of `MultitypePlaneTree.outdegree`. -/
theorem outdegree_eq_iff (T : MultitypePlaneTree ι) (u : List ℕ) (k : ℕ) :
    T.outdegree u = k ↔ ∀ i : ℕ, u ++ [i] ∈ T.vertices ↔ i < k :=
  ⟨fun h ↦ h ▸ T.snoc_mem_vertices_iff u, fun hk ↦ outdegree_unique (T.snoc_mem_vertices_iff u) hk⟩
/-- Words outside `T.vertices` have outdegree `0`. -/
theorem outdegree_eq_zero_of_notMem {T : MultitypePlaneTree ι} {u : List ℕ} (hu : u ∉ T.vertices) :
    T.outdegree u = 0 :=
  (T.outdegree_eq_iff u 0).mpr fun _ ↦ ⟨fun hm ↦ (hu (T.prefix_mem ⟨[_], rfl⟩ hm)).elim, by omega⟩

/-- Ordered list of child types of `u` in `T`, equal to `[]` when `u ∉ T.vertices` or a leaf. -/
noncomputable def childrenTypes (T : MultitypePlaneTree ι) (u : List ℕ) : List ι :=
  List.ofFn fun i : Fin (T.outdegree u) ↦
    T.vertexType (u ++ [i.1]) ((T.snoc_mem_vertices_iff u i.1).mpr i.2)
theorem childrenTypes_def (T : MultitypePlaneTree ι) (u : List ℕ) : T.childrenTypes u =
    List.ofFn fun i : Fin (T.outdegree u) ↦
      T.vertexType (u ++ [i.1]) ((T.snoc_mem_vertices_iff u i.1).mpr i.2) := by rfl
@[simp, grind =] theorem length_childrenTypes (T : MultitypePlaneTree ι) (u : List ℕ) :
    (T.childrenTypes u).length = T.outdegree u := by simp [childrenTypes_def]
/-- The `i`-th optional entry of `T.childrenTypes u` equals `T.label (u ++ [i])`. -/
@[simp, grind =] theorem getElem?_childrenTypes (T : MultitypePlaneTree ι) (u : List ℕ) (i : ℕ) :
    (T.childrenTypes u)[i]? = T.label (u ++ [i]) := by
  rw [childrenTypes_def]; by_cases hi : i < T.outdegree u
  · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn,
      T.label_eq_some_vertexType ((T.snoc_mem_vertices_iff u i).mpr hi)]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi), eq_comm, label_eq_none_iff]
    simp [Nat.le_of_not_lt hi]
/-- Words outside `T.vertices` have empty `childrenTypes`. -/
theorem childrenTypes_eq_nil_of_notMem {T : MultitypePlaneTree ι} {u : List ℕ}
    (hu : u ∉ T.vertices) : T.childrenTypes u = [] := by
  rw [← List.length_eq_zero_iff, length_childrenTypes, outdegree_eq_zero_of_notMem hu]

/-- Cardinality $N_i(T)$ of the set of vertices of $T$ carrying type $i$ (via `Set.ncard`). -/
noncomputable def typeCount (T : MultitypePlaneTree ι) (i : ι) : ℕ :=
  ({u ∈ T.vertices | T.label u = some i}).ncard
theorem typeCount_def (T : MultitypePlaneTree ι) (i : ι) :
    T.typeCount i = ({u ∈ T.vertices | T.label u = some i}).ncard := by rfl

/-- Finiteness predicate for a multitype plane tree: `T.vertices` is a finite set. -/
def IsFinite (T : MultitypePlaneTree ι) : Prop := T.vertices.Finite
@[simp, grind =] theorem isFinite_iff (T : MultitypePlaneTree ι) :
    T.IsFinite ↔ T.vertices.Finite := by rfl

end MultitypePlaneTree

/-- Finite rooted plane tree in Neveu's formalism on `List ℕ` with vertex labels in `ι`. -/
structure FiniteMultitypeTree (ι : Type*) where
  /-- Finite `Finset` of Ulam–Harris words belonging to the tree. -/
  vertices : Finset (List ℕ)
  /-- The root word `[]` belongs to `vertices`. -/
  nil_mem : [] ∈ vertices
  /-- Prefix closure: every prefix of a vertex in `vertices` belongs to `vertices`. -/
  prefix_mem : ∀ {u v : List ℕ}, u <+: v → v ∈ vertices → u ∈ vertices
  /-- Plane-order child interval condition on `vertices`. -/
  exists_outdegree : ∀ u ∈ vertices, ∃ k : ℕ, ∀ i : ℕ, u ++ [i] ∈ vertices ↔ i < k
  /-- Optional vertex-type labeling on `List ℕ`. -/
  label : List ℕ → Option ι
  /-- Support compatibility: `(label u).isSome` holds if and only if `u ∈ vertices`. -/
  label_isSome_iff : ∀ u, (label u).isSome ↔ u ∈ vertices

namespace FiniteMultitypeTree
variable {ι : Type*}

/-- Two finite multitype plane trees are equal if and only if their `label` maps agree. -/
@[ext] theorem ext {T₁ T₂ : FiniteMultitypeTree ι} (h : ∀ u, T₁.label u = T₂.label u) :
    T₁ = T₂ := by
  have hvert : T₁.vertices = T₂.vertices := by
    ext u; rw [← T₁.label_isSome_iff, ← T₂.label_isSome_iff, h u]
  cases T₁; cases T₂; simp only [mk.injEq]; exact ⟨hvert, funext h⟩

/-- Canonical embedding of a finite multitype tree into `MultitypePlaneTree ι`. -/
def toMultitypePlaneTree (T : FiniteMultitypeTree ι) : MultitypePlaneTree ι where
  vertices := (T.vertices : Set (List ℕ)); nil_mem := T.nil_mem
  prefix_mem huv hv := T.prefix_mem huv hv; exists_outdegree u hu := T.exists_outdegree u hu
  label := T.label; label_isSome_iff := T.label_isSome_iff
theorem toMultitypePlaneTree_def (T : FiniteMultitypeTree ι) : T.toMultitypePlaneTree =
    ⟨T.vertices, T.nil_mem, T.prefix_mem, T.exists_outdegree, T.label, T.label_isSome_iff⟩ := by rfl
/-- `FiniteMultitypeTree.toMultitypePlaneTree` is injective. -/
theorem toMultitypePlaneTree_injective : Function.Injective (toMultitypePlaneTree (ι := ι)) :=
  fun _ _ h ↦ ext fun u ↦ congrFun (congrArg MultitypePlaneTree.label h) u
@[simp, grind =] theorem toMultitypePlaneTree_inj {T₁ T₂ : FiniteMultitypeTree ι} :
    T₁.toMultitypePlaneTree = T₂.toMultitypePlaneTree ↔ T₁ = T₂ :=
  toMultitypePlaneTree_injective.eq_iff
@[simp, grind =] theorem vertices_toMultitypePlaneTree (T : FiniteMultitypeTree ι) :
    T.toMultitypePlaneTree.vertices = (T.vertices : Set (List ℕ)) := by rfl
@[simp, grind =] theorem label_toMultitypePlaneTree (T : FiniteMultitypeTree ι) :
    T.toMultitypePlaneTree.label = T.label := by rfl
theorem isFinite_toMultitypePlaneTree (T : FiniteMultitypeTree ι) :
    T.toMultitypePlaneTree.IsFinite := T.vertices.finite_toSet
@[simp, grind =] theorem label_eq_none_iff (T : FiniteMultitypeTree ι) (u : List ℕ) :
    T.label u = none ↔ u ∉ T.vertices := T.toMultitypePlaneTree.label_eq_none_iff u

/-- Type assigned to a vertex `u ∈ T.vertices`. -/
def vertexType (T : FiniteMultitypeTree ι) (u : List ℕ) (hu : u ∈ T.vertices) : ι :=
  (T.label u).get ((T.label_isSome_iff u).mpr hu)
theorem vertexType_def (T : FiniteMultitypeTree ι) (u : List ℕ) (hu : u ∈ T.vertices) :
    T.vertexType u hu = (T.label u).get ((T.label_isSome_iff u).mpr hu) := by rfl
theorem label_eq_some_vertexType (T : FiniteMultitypeTree ι) {u : List ℕ} (hu : u ∈ T.vertices) :
    T.label u = some (T.vertexType u hu) := (Option.some_get _).symm
@[simp, grind =] theorem vertexType_toMultitypePlaneTree (T : FiniteMultitypeTree ι) (u : List ℕ)
    (hu : u ∈ T.vertices) :
    T.toMultitypePlaneTree.vertexType u (by rwa [vertices_toMultitypePlaneTree]) =
      T.vertexType u hu := by rfl

/-- Type of the root vertex `[]` of `T`. -/
def rootType (T : FiniteMultitypeTree ι) : ι := T.vertexType [] T.nil_mem
theorem rootType_def (T : FiniteMultitypeTree ι) : T.rootType = T.vertexType [] T.nil_mem := by rfl
@[simp, grind =] theorem vertexType_nil (T : FiniteMultitypeTree ι) :
    T.vertexType [] T.nil_mem = T.rootType := by rfl
@[simp, grind =] theorem label_nil (T : FiniteMultitypeTree ι) :
    T.label [] = some T.rootType := T.label_eq_some_vertexType T.nil_mem
@[simp, grind =] theorem rootType_toMultitypePlaneTree (T : FiniteMultitypeTree ι) :
    T.toMultitypePlaneTree.rootType = T.rootType := by rfl

/-- Computable outdegree $k_u(T)$ of a word $u$ in a finite multitype tree $T$. -/
def outdegree (T : FiniteMultitypeTree ι) (u : List ℕ) : ℕ :=
  ((T.vertices.image fun v ↦ v.getLastD 0).filter fun i ↦ u ++ [i] ∈ T.vertices).card
theorem outdegree_def (T : FiniteMultitypeTree ι) (u : List ℕ) : T.outdegree u =
    ((T.vertices.image fun v ↦ v.getLastD 0).filter fun i ↦ u ++ [i] ∈ T.vertices).card := by rfl
@[simp, grind =] theorem outdegree_toMultitypePlaneTree (T : FiniteMultitypeTree ι) (u : List ℕ) :
    T.toMultitypePlaneTree.outdegree u = T.outdegree u := by
  have heq : ((T.vertices.image fun v ↦ v.getLastD 0).filter fun i ↦ u ++ [i] ∈ T.vertices) =
      Finset.range (T.toMultitypePlaneTree.outdegree u) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range,
      ← T.toMultitypePlaneTree.snoc_mem_vertices_iff u i, vertices_toMultitypePlaneTree,
      Finset.mem_coe]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨u ++ [i], h, by simp⟩, h⟩⟩
  rw [outdegree_def, heq, Finset.card_range]
@[simp, grind =] theorem snoc_mem_vertices_iff (T : FiniteMultitypeTree ι) (u : List ℕ) (i : ℕ) :
    u ++ [i] ∈ T.vertices ↔ i < T.outdegree u := by
  rw [← T.outdegree_toMultitypePlaneTree u, ← T.toMultitypePlaneTree.snoc_mem_vertices_iff u i,
    vertices_toMultitypePlaneTree, Finset.mem_coe]
@[simp, grind =] theorem singleton_mem_vertices_iff (T : FiniteMultitypeTree ι) (i : ℕ) :
    [i] ∈ T.vertices ↔ i < T.outdegree [] := T.snoc_mem_vertices_iff [] i
theorem outdegree_eq_iff (T : FiniteMultitypeTree ι) (u : List ℕ) (k : ℕ) :
    T.outdegree u = k ↔ ∀ i : ℕ, u ++ [i] ∈ T.vertices ↔ i < k := by
  simp_rw [← T.outdegree_toMultitypePlaneTree u, T.toMultitypePlaneTree.outdegree_eq_iff,
    vertices_toMultitypePlaneTree, Finset.mem_coe]

/-- Computable ordered list of child types of `u` in `T`. -/
def childrenTypes (T : FiniteMultitypeTree ι) (u : List ℕ) : List ι :=
  List.ofFn fun i : Fin (T.outdegree u) ↦
    T.vertexType (u ++ [i.1]) ((T.snoc_mem_vertices_iff u i.1).mpr i.2)
theorem childrenTypes_def (T : FiniteMultitypeTree ι) (u : List ℕ) :
    T.childrenTypes u = List.ofFn fun i : Fin (T.outdegree u) ↦
      T.vertexType (u ++ [i.1]) ((T.snoc_mem_vertices_iff u i.1).mpr i.2) := by rfl
@[simp, grind =] theorem length_childrenTypes (T : FiniteMultitypeTree ι) (u : List ℕ) :
    (T.childrenTypes u).length = T.outdegree u := by simp [childrenTypes_def]
@[simp, grind =] theorem getElem?_childrenTypes (T : FiniteMultitypeTree ι) (u : List ℕ) (i : ℕ) :
    (T.childrenTypes u)[i]? = T.label (u ++ [i]) := by
  rw [childrenTypes_def]; by_cases hi : i < T.outdegree u
  · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn,
      T.label_eq_some_vertexType ((T.snoc_mem_vertices_iff u i).mpr hi)]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi), eq_comm, label_eq_none_iff,
      snoc_mem_vertices_iff]; exact hi
@[simp, grind =] theorem childrenTypes_toMultitypePlaneTree (T : FiniteMultitypeTree ι)
    (u : List ℕ) : T.toMultitypePlaneTree.childrenTypes u = T.childrenTypes u :=
  List.ext_getElem? fun i ↦ by simp [MultitypePlaneTree.getElem?_childrenTypes]

/-- Maximum vertex word length $\max_{u \in T.\mathrm{vertices}} |u|$ of a finite multitype tree. -/
def depth (T : FiniteMultitypeTree ι) : ℕ := T.vertices.sup List.length
theorem depth_def (T : FiniteMultitypeTree ι) : T.depth = T.vertices.sup List.length := by rfl
theorem length_le_depth {T : FiniteMultitypeTree ι} {u : List ℕ} (hu : u ∈ T.vertices) :
    u.length ≤ T.depth := Finset.le_sup (f := List.length) hu

/-- Number of vertices $N_i(T)$ of $T$ carrying type $i$. -/
noncomputable def typeCount (T : FiniteMultitypeTree ι) (i : ι) : ℕ := by
  classical exact (T.vertices.filter fun u ↦ T.label u = some i).card
theorem typeCount_def [DecidableEq ι] (T : FiniteMultitypeTree ι) (i : ι) :
    T.typeCount i = (T.vertices.filter fun u ↦ T.label u = some i).card := by
  simp only [typeCount]; congr 1; ext u; simp
/-- Compatibility of `typeCount` with `FiniteMultitypeTree.toMultitypePlaneTree`. -/
@[simp, grind =] theorem typeCount_toMultitypePlaneTree (T : FiniteMultitypeTree ι) (i : ι) :
    T.toMultitypePlaneTree.typeCount i = T.typeCount i := by
  classical
  let s : Finset (List ℕ) := T.vertices.filter fun u ↦ T.label u = some i
  have hset : {u ∈ T.toMultitypePlaneTree.vertices | T.toMultitypePlaneTree.label u = some i} =
      (s : Set (List ℕ)) := by ext u; simp [s]
  rw [MultitypePlaneTree.typeCount_def, hset, Set.ncard_coe_finset, typeCount_def]

/-- Single-vertex finite multitype tree consisting only of the root `[]` with label `i`. -/
def singleVertex (i : ι) : FiniteMultitypeTree ι where
  vertices := {[]}; nil_mem := Finset.mem_singleton_self []
  prefix_mem huv hv := by rw [Finset.mem_singleton] at hv ⊢; subst hv; simpa using huv
  exists_outdegree _ _ := ⟨0, fun _ ↦ by simp⟩
  label | [] => some i | _ :: _ => none
  label_isSome_iff | [] => by simp | _ :: _ => by simp
@[simp, grind =] theorem vertices_singleVertex (i : ι) : (singleVertex i).vertices = {[]} := by rfl
@[grind =] theorem label_singleVertex_nil (i : ι) : (singleVertex i).label [] = some i := by rfl
@[simp, grind =] theorem label_singleVertex_cons (i : ι) (k : ℕ) (u : List ℕ) :
    (singleVertex i).label (k :: u) = none := by rfl
@[simp, grind =] theorem rootType_singleVertex (i : ι) : (singleVertex i).rootType = i := by rfl
@[simp, grind =] theorem outdegree_singleVertex (i : ι) (u : List ℕ) :
    (singleVertex i).outdegree u = 0 := by rw [outdegree_eq_iff]; simp
@[simp, grind =] theorem childrenTypes_singleVertex (i : ι) (u : List ℕ) :
    (singleVertex i).childrenTypes u = [] := by
  rw [← List.length_eq_zero_iff, length_childrenTypes, outdegree_singleVertex]
@[simp, grind =] theorem depth_singleVertex (i : ι) : (singleVertex i).depth = 0 :=
  by simp [depth_def]
@[simp, grind =] theorem typeCount_singleVertex [DecidableEq ι] (i j : ι) :
    (singleVertex i).typeCount j = if i = j then 1 else 0 := by
  rw [typeCount_def, vertices_singleVertex, Finset.filter_singleton]
  by_cases h : i = j <;> simp [h]

private def rootChildBlock (subtrees : List (FiniteMultitypeTree ι))
    (k : Fin subtrees.length) : Finset (List ℕ) := (subtrees[k.1]).vertices.image (k.1 :: ·)

private lemma pairwiseDisjoint_rootChildBlock (subtrees : List (FiniteMultitypeTree ι)) :
    (((Finset.univ : Finset (Fin subtrees.length)) : Set (Fin subtrees.length))).PairwiseDisjoint
      (rootChildBlock subtrees) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| Fin.ext <| by
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, heq⟩; exact (List.cons.inj heq).1.symm

private lemma nil_notMem_biUnion_rootChildBlock (subtrees : List (FiniteMultitypeTree ι)) :
    [] ∉ (Finset.univ : Finset (Fin subtrees.length)).biUnion (rootChildBlock subtrees) := by
  simp only [Finset.mem_biUnion, rootChildBlock, Finset.mem_image]
  rintro ⟨_, _, _, _, h⟩; exact List.cons_ne_nil _ _ h

/-- Finite multitype tree built from a root of type `i` and an ordered list `subtrees` of child
subtrees grafted at `[0], …, [subtrees.length - 1]`. -/
def ofRootChildren (i : ι) (subtrees : List (FiniteMultitypeTree ι)) : FiniteMultitypeTree ι where
  vertices := insert [] ((Finset.univ : Finset (Fin subtrees.length)).biUnion fun k ↦
    (subtrees[k.1]).vertices.image (k.1 :: ·))
  nil_mem := Finset.mem_insert_self [] _
  prefix_mem {u v} huv hv := by
    cases u with
    | nil => exact Finset.mem_insert_self [] _
    | cons k u' =>
      rcases huv with ⟨z, rfl⟩
      simp only [List.cons_append, Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, false_or] at hv ⊢
      rcases hv with ⟨idx, w, hw, hk_eq, hw_eq⟩
      exact ⟨idx, u', (subtrees[idx.1]).prefix_mem ⟨z, hw_eq.symm⟩ hw, hk_eq, rfl⟩
  exists_outdegree u hu := by
    cases u with
    | nil =>
      refine ⟨subtrees.length, fun m ↦ ?_⟩
      simp only [List.nil_append, Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, false_or]
      exact ⟨fun ⟨idx, _, _, hm, _⟩ ↦ hm ▸ idx.2,
        fun hm ↦ ⟨⟨m, hm⟩, [], (subtrees[m]).nil_mem, rfl, rfl⟩⟩
    | cons k u' =>
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, List.cons.injEq, false_or] at hu
      rcases hu with ⟨idx, w, hu', hk_eq, hw_eq⟩; subst hw_eq
      obtain ⟨d, hd⟩ := (subtrees[idx.1]).exists_outdegree w hu'; refine ⟨d, fun m ↦ ?_⟩
      simp only [List.cons_append, Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, false_or, ← hd m]
      refine ⟨fun ⟨idx', _, hw, hidx, hw_eq⟩ ↦ ?_, fun h ↦ ⟨idx, w ++ [m], h, hk_eq, rfl⟩⟩
      subst hw_eq; exact (Fin.ext (hidx.trans hk_eq.symm) : idx' = idx) ▸ hw
  label | [] => some i | k :: u => (subtrees[k]?).bind fun S ↦ S.label u
  label_isSome_iff
    | [] => by simp
    | k :: u => by
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, List.cons.injEq, false_or]
      by_cases hk : k < subtrees.length
      · rw [List.getElem?_eq_getElem hk]; change ((subtrees[k]).label u).isSome = true ↔ _
        rw [(subtrees[k]).label_isSome_iff u]
        refine ⟨fun hu ↦ ⟨⟨k, hk⟩, u, hu, rfl, rfl⟩, fun ⟨idx, w, hw, hidx, hw_eq⟩ ↦ ?_⟩
        have hfin : idx = ⟨k, hk⟩ := Fin.ext hidx; subst hfin; subst hw_eq; exact hw
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
        exact ⟨by simp, fun ⟨idx, _, _, hidx, _⟩ ↦ (hk (hidx ▸ idx.2)).elim⟩

theorem vertices_ofRootChildren (i : ι) (subtrees : List (FiniteMultitypeTree ι)) :
    (ofRootChildren i subtrees).vertices =
      insert [] ((Finset.univ : Finset (Fin subtrees.length)).biUnion fun k ↦
        (subtrees[k.1]).vertices.image (k.1 :: ·)) := by rfl
@[simp, grind =] theorem ofRootChildren_nil (i : ι) : ofRootChildren i [] = singleVertex i := by
  apply ext; intro u; cases u <;> rfl
@[simp, grind =] theorem cons_mem_vertices_ofRootChildren (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) (k : ℕ) (u : List ℕ) :
    k :: u ∈ (ofRootChildren i subtrees).vertices ↔
      ∃ hk : k < subtrees.length, u ∈ (subtrees[k]).vertices := by
  rw [← (ofRootChildren i subtrees).label_isSome_iff]
  change ((subtrees[k]?).bind fun S ↦ S.label u).isSome = true ↔ _
  by_cases hk : k < subtrees.length
  · simp [hk, (subtrees[k]).label_isSome_iff u]
  · simp [hk]
@[grind =] theorem label_ofRootChildren_nil (i : ι) (subtrees : List (FiniteMultitypeTree ι)) :
    (ofRootChildren i subtrees).label [] = some i := by rfl
@[simp, grind =] theorem label_ofRootChildren_cons (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) (k : ℕ) (u : List ℕ) :
    (ofRootChildren i subtrees).label (k :: u) = (subtrees[k]?).bind fun S ↦ S.label u := by rfl
@[simp, grind =] theorem rootType_ofRootChildren (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) : (ofRootChildren i subtrees).rootType = i := by rfl
@[simp, grind =] theorem outdegree_ofRootChildren_nil (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) :
    (ofRootChildren i subtrees).outdegree [] = subtrees.length := by
  rw [outdegree_eq_iff]; intro m; rw [List.nil_append, cons_mem_vertices_ofRootChildren]
  exact ⟨fun ⟨hm, _⟩ ↦ hm, fun hm ↦ ⟨hm, (subtrees[m]).nil_mem⟩⟩
@[simp, grind =] theorem outdegree_ofRootChildren_cons (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) {k : ℕ} (hk : k < subtrees.length) (u : List ℕ) :
    (ofRootChildren i subtrees).outdegree (k :: u) = (subtrees[k]).outdegree u := by
  rw [outdegree_eq_iff]; intro m
  rw [List.cons_append, cons_mem_vertices_ofRootChildren, ← (subtrees[k]).snoc_mem_vertices_iff u m]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hk, h⟩⟩
@[simp, grind =] theorem childrenTypes_ofRootChildren_nil (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) :
    (ofRootChildren i subtrees).childrenTypes [] = subtrees.map FiniteMultitypeTree.rootType := by
  refine List.ext_getElem? fun k ↦ ?_
  rw [getElem?_childrenTypes, List.nil_append, label_ofRootChildren_cons, List.getElem?_map]
  cases subtrees[k]? <;> simp
@[simp, grind =] theorem childrenTypes_ofRootChildren_cons (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) {k : ℕ} (hk : k < subtrees.length) (u : List ℕ) :
    (ofRootChildren i subtrees).childrenTypes (k :: u) = (subtrees[k]).childrenTypes u := by
  refine List.ext_getElem? fun m ↦ ?_
  rw [getElem?_childrenTypes, getElem?_childrenTypes, List.cons_append, label_ofRootChildren_cons,
    List.getElem?_eq_getElem hk]; rfl

/-- Per-type population formula for `FiniteMultitypeTree.ofRootChildren`:
$N_j(\mathrm{ofRootChildren}\;i\;\mathrm{subtrees}) = \mathbf{1}_{i = j} +
\sum_{S \in \mathrm{subtrees}} N_j(S)$. -/
@[simp, grind =] theorem typeCount_ofRootChildren [DecidableEq ι] (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) (j : ι) :
    (ofRootChildren i subtrees).typeCount j =
      (if i = j then 1 else 0) + (subtrees.map fun S ↦ S.typeCount j).sum := by
  let U : Finset (Fin subtrees.length) := Finset.univ
  let P : List ℕ → Prop := fun u ↦ (ofRootChildren i subtrees).label u = some j
  have hdisj := (pairwiseDisjoint_rootChildBlock subtrees).mono fun _ ↦ Finset.filter_subset P _
  have hroot : ((insert [] (U.biUnion (rootChildBlock subtrees))).filter P).card =
      (if i = j then 1 else 0) + ((U.biUnion (rootChildBlock subtrees)).filter P).card := by
    by_cases hij : i = j
    · subst hij; simp only [Finset.filter_insert, P, label_ofRootChildren_nil, ↓reduceIte]
      rw [Finset.card_insert_of_notMem
        (fun hm ↦ nil_notMem_biUnion_rootChildBlock subtrees (Finset.mem_filter.mp hm).1), add_comm]
    · simp [Finset.filter_insert, P, hij]
  have hsub (k : Fin subtrees.length) :
      ((rootChildBlock subtrees k).filter P).card = (subtrees[k.1]).typeCount j := by
    have heq : (rootChildBlock subtrees k).filter P = ((subtrees[k.1]).vertices.filter fun u ↦
        (subtrees[k.1]).label u = some j).image (k.1 :: ·) := by
      ext w; simp only [rootChildBlock, P, Finset.mem_filter, Finset.mem_image]; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hl⟩; exact ⟨u, ⟨hu, by simpa [k.2] using hl⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hl⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, by simpa [k.2] using hl⟩
    rw [heq, Finset.card_image_of_injective _ List.cons_injective, typeCount_def]
  rw [typeCount_def, vertices_ofRootChildren]
  change ((insert [] (U.biUnion (rootChildBlock subtrees))).filter P).card = _
  rw [hroot, Finset.filter_biUnion, Finset.card_biUnion hdisj,
    ← list_ofFn_getElem_map subtrees (fun S ↦ S.typeCount j), List.sum_ofFn]
  exact congrArg ((if i = j then 1 else 0) + ·) (Finset.sum_congr rfl fun k _ ↦ hsub k)

private lemma count_eq_card_filter_getElem? {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.count a = ((Finset.range l.length).filter fun k ↦ l[k]? = some a).card := by
  induction l using List.reverseRecOn with | nil => simp | append_singleton w x ih =>
    rw [List.count_append, List.count_singleton, ih, List.length_append, List.length_singleton,
      Finset.range_add_one, Finset.filter_insert]
    have hlast : (w ++ [x])[w.length]? = some x := by simp
    have hprev : ((Finset.range w.length).filter fun k ↦ (w ++ [x])[k]? = some a) =
        (Finset.range w.length).filter fun k ↦ w[k]? = some a :=
      Finset.filter_congr fun k hk ↦ by rw [List.getElem?_append_left (Finset.mem_range.mp hk)]
    simp only [hlast, hprev, Option.some.injEq]; by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte, beq_self_eq_true]
      rw [Finset.card_insert_of_notMem (by simp)]
    · simp [hxa, beq_false_of_ne hxa]

/-- Child-count decomposition of `FiniteMultitypeTree.typeCount`:
$N_j(T) = \mathbf{1}_{\mathrm{rootType}(T) = j} + \sum_{u \in T.\mathrm{vertices}}
\mathrm{count}_j(\mathrm{childrenTypes}(T, u))$. -/
theorem typeCount_eq_root_add_sum_count_childrenTypes [DecidableEq ι]
    (T : FiniteMultitypeTree ι) (j : ι) :
    T.typeCount j = (if T.rootType = j then 1 else 0) +
      ∑ u ∈ T.vertices, (T.childrenTypes u).count j := by
  let C : List ℕ → Finset (List ℕ) := fun u ↦
    ((Finset.range (T.outdegree u)).filter fun k ↦ T.label (u ++ [k]) = some j).image (u ++ [·])
  have hdisj : (T.vertices : Set (List ℕ)).PairwiseDisjoint C := fun u₁ _ u₂ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| by
      rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨k₂, _, heq⟩; simpa using (congrArg List.dropLast heq).symm
  have hcard_C (u : List ℕ) : (C u).card = (T.childrenTypes u).count j := by
    have hinj : Function.Injective (fun k : ℕ ↦ u ++ [k]) :=
      fun _ _ h ↦ List.singleton_inj.mp (List.append_cancel_left h)
    rw [count_eq_card_filter_getElem?, length_childrenTypes, Finset.card_image_of_injective _ hinj]
    congr 1; ext k; simp [getElem?_childrenTypes]
  have hbiU : T.vertices.biUnion C = T.vertices.filter (fun v ↦ v ≠ [] ∧ T.label v = some j) := by
    ext v; simp only [C, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨u, _, k, ⟨hk, hl⟩, rfl⟩; exact ⟨(T.snoc_mem_vertices_iff u k).mpr hk, by simp, hl⟩
    · rintro ⟨hv, hne, hl⟩
      have hsnoc : v.dropLast ++ [v.getLast hne] = v := List.dropLast_append_getLast hne
      exact ⟨v.dropLast, T.prefix_mem ⟨[v.getLast hne], hsnoc⟩ hv, v.getLast hne,
        ⟨(T.snoc_mem_vertices_iff _ _).mp (hsnoc.symm ▸ hv), hsnoc.symm ▸ hl⟩, hsnoc⟩
  have hpart : (T.vertices.filter fun v ↦ T.label v = some j).card =
      (if T.rootType = j then 1 else 0) +
      (T.vertices.filter fun v ↦ v ≠ [] ∧ T.label v = some j).card := by
    by_cases hr : T.rootType = j
    · have hmem : [] ∈ T.vertices.filter (fun v ↦ T.label v = some j) := by
        simp [T.nil_mem, T.label_nil, hr]
      have herase : (T.vertices.filter fun v ↦ T.label v = some j).erase [] =
          T.vertices.filter (fun v ↦ v ≠ [] ∧ T.label v = some j) := by
        ext v; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
      simp only [hr, ↓reduceIte]; rw [← herase, Finset.card_erase_of_mem hmem]
      have hpos := Finset.card_pos.mpr ⟨[], hmem⟩; omega
    · simp only [hr, ↓reduceIte, zero_add]; congr 1; ext v; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hv, hl⟩ ↦ ⟨hv, ⟨fun h0 ↦ hr (by subst h0; simpa using hl), hl⟩⟩,
        fun ⟨hv, _, hl⟩ ↦ ⟨hv, hl⟩⟩
  rw [typeCount_def, hpart, ← hbiU, Finset.card_biUnion hdisj]
  exact congrArg ((if T.rootType = j then 1 else 0) + ·) (Finset.sum_congr rfl fun u _ ↦ hcard_C u)

end FiniteMultitypeTree

/-- A `MultitypePlaneTree` is finite iff it is the image of some `FiniteMultitypeTree`. -/
theorem MultitypePlaneTree.isFinite_iff_exists_finiteMultitypeTree {ι : Type*}
    (T : MultitypePlaneTree ι) :
    T.IsFinite ↔ ∃ F : FiniteMultitypeTree ι, F.toMultitypePlaneTree = T := by
  refine ⟨fun hfin ↦ ⟨⟨hfin.toFinset, hfin.mem_toFinset.mpr T.nil_mem,
    fun huv hv ↦ hfin.mem_toFinset.mpr (T.prefix_mem huv (hfin.mem_toFinset.mp hv)),
    fun u hu ↦ ?_, T.label,
    fun u ↦ (T.label_isSome_iff u).trans hfin.mem_toFinset.symm⟩,
    MultitypePlaneTree.ext fun _ ↦ rfl⟩, fun ⟨F, hF⟩ ↦ hF ▸ F.isFinite_toMultitypePlaneTree⟩
  obtain ⟨k, hk⟩ := T.exists_outdegree u (hfin.mem_toFinset.mp hu)
  exact ⟨k, fun i ↦ hfin.mem_toFinset.trans (hk i)⟩

private lemma finite_vertices_length_eq {ι : Type*} (T : MultitypePlaneTree ι) :
    ∀ n : ℕ, {u ∈ T.vertices | u.length = n}.Finite
  | 0 => (Set.finite_singleton []).subset fun _ ⟨_, hlen⟩ ↦ List.length_eq_zero_iff.mp hlen
  | n + 1 => by
    refine ((finite_vertices_length_eq T n).biUnion fun u _ ↦
      (Set.finite_lt_nat (T.outdegree u)).image (fun i ↦ u ++ [i])).subset fun v ⟨hv, hlen⟩ ↦ ?_
    have hv_ne : v ≠ [] := fun h ↦ by simp [h] at hlen
    have hsnoc : v.dropLast ++ [v.getLast hv_ne] = v := List.dropLast_append_getLast hv_ne
    have hu_len : v.dropLast.length = n := by rw [List.length_dropLast, hlen]; omega
    exact Set.mem_biUnion ⟨T.prefix_mem ⟨[v.getLast hv_ne], hsnoc⟩ hv, hu_len⟩
      ⟨v.getLast hv_ne, (T.snoc_mem_vertices_iff v.dropLast _).mp (hsnoc.symm ▸ hv), hsnoc⟩

private lemma finite_vertices_length_le {ι : Type*} (r : ℕ) (T : MultitypePlaneTree ι) :
    {u ∈ T.vertices | u.length ≤ r}.Finite :=
  ((Set.finite_le_nat r).biUnion fun n _ ↦ finite_vertices_length_eq T n).subset
    fun _ ⟨hu, hle⟩ ↦ Set.mem_biUnion hle ⟨hu, rfl⟩

/-- Radius-$r$ ball truncation of a `MultitypePlaneTree`, retaining all vertices of length at most
$r$ with their labels. -/
noncomputable def truncTree {ι : Type*} (r : ℕ) (T : MultitypePlaneTree ι) :
    FiniteMultitypeTree ι where
  vertices := (finite_vertices_length_le r T).toFinset
  nil_mem := (finite_vertices_length_le r T).mem_toFinset.mpr ⟨T.nil_mem, Nat.zero_le r⟩
  prefix_mem huv hv := (finite_vertices_length_le r T).mem_toFinset.mpr <|
    ⟨T.prefix_mem huv ((finite_vertices_length_le r T).mem_toFinset.mp hv).1,
      huv.length_le.trans ((finite_vertices_length_le r T).mem_toFinset.mp hv).2⟩
  exists_outdegree u hu := by
    rcases (finite_vertices_length_le r T).mem_toFinset.mp hu with ⟨_, hlen⟩
    by_cases hlt : u.length < r
    · refine ⟨T.outdegree u, fun i ↦ ?_⟩
      rw [(finite_vertices_length_le r T).mem_toFinset, Set.mem_ofPred_eq,
        T.snoc_mem_vertices_iff u i]
      exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, by simp; omega⟩⟩
    · refine ⟨0, fun _ ↦ ?_⟩
      rw [(finite_vertices_length_le r T).mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hl⟩ ↦ by simp at hl; omega, fun hi ↦ by omega⟩
  label u := if u.length ≤ r then T.label u else none
  label_isSome_iff u := by
    rw [(finite_vertices_length_le r T).mem_toFinset, Set.mem_ofPred_eq]
    by_cases hle : u.length ≤ r <;> simp [hle, T.label_isSome_iff u]

@[simp, grind =] theorem mem_vertices_truncTree_iff {ι : Type*} (r : ℕ)
    (T : MultitypePlaneTree ι) (u : List ℕ) :
    u ∈ (truncTree r T).vertices ↔ u ∈ T.vertices ∧ u.length ≤ r :=
  (finite_vertices_length_le r T).mem_toFinset
@[simp, grind =] theorem label_truncTree {ι : Type*} (r : ℕ) (T : MultitypePlaneTree ι)
    (u : List ℕ) : (truncTree r T).label u = if u.length ≤ r then T.label u else none := by rfl
@[simp, grind =] theorem rootType_truncTree {ι : Type*} (r : ℕ) (T : MultitypePlaneTree ι) :
    (truncTree r T).rootType = T.rootType := by
  have h := (truncTree r T).label_nil
  simp only [label_truncTree, List.length_nil, Nat.zero_le, ↓reduceIte, T.label_nil,
    Option.some.injEq] at h; exact h.symm
/-- `truncTree r T` has depth at most `r`. -/
theorem depth_truncTree_le {ι : Type*} (r : ℕ) (T : MultitypePlaneTree ι) :
    (truncTree r T).depth ≤ r :=
  Finset.sup_le fun _ hu ↦ ((mem_vertices_truncTree_iff r T _).mp hu).2
/-- Functoriality of `truncTree` across radii: truncating to `s` then `r` equals `min r s`. -/
@[simp, grind =] theorem truncTree_toMultitypePlaneTree_truncTree {ι : Type*} (r s : ℕ)
    (T : MultitypePlaneTree ι) :
    truncTree r (truncTree s T).toMultitypePlaneTree = truncTree (min r s) T := by
  apply FiniteMultitypeTree.ext; intro u
  simp only [label_truncTree, FiniteMultitypeTree.label_toMultitypePlaneTree, Nat.le_min]
  split_ifs with hr hs <;> simp_all
/-- Idempotence of `truncTree` on `truncTree r T`. -/
theorem truncTree_idem {ι : Type*} (r : ℕ) (T : MultitypePlaneTree ι) :
    truncTree r (truncTree r T).toMultitypePlaneTree = truncTree r T := by simp
/-- `truncTree r` fixes a finite multitype tree `F` if and only if `F.depth ≤ r`. -/
@[simp] theorem truncTree_toMultitypePlaneTree_eq_self_iff {ι : Type*} (r : ℕ)
    (F : FiniteMultitypeTree ι) : truncTree r F.toMultitypePlaneTree = F ↔ F.depth ≤ r := by
  refine ⟨fun h ↦ h ▸ depth_truncTree_le r F.toMultitypePlaneTree, fun hr ↦ ?_⟩
  apply FiniteMultitypeTree.ext; intro u
  rw [label_truncTree, FiniteMultitypeTree.label_toMultitypePlaneTree]
  split_ifs with hle; · rfl
  · symm; rw [F.label_eq_none_iff u]; exact fun hu ↦ hle ((F.length_le_depth hu).trans hr)
/-- `truncTree r` acts as the identity on any finite multitype tree of depth at most `r`. -/
theorem truncTree_toMultitypePlaneTree_of_depth_le {ι : Type*} {r : ℕ}
    {F : FiniteMultitypeTree ι} (hr : F.depth ≤ r) : truncTree r F.toMultitypePlaneTree = F :=
  (truncTree_toMultitypePlaneTree_eq_self_iff r F).mpr hr
/-- `(truncTree r T).toMultitypePlaneTree = T` holds iff every vertex of `T` has length `≤ r`. -/
theorem toMultitypePlaneTree_truncTree_eq_self_iff {ι : Type*} (r : ℕ)
    (T : MultitypePlaneTree ι) :
    (truncTree r T).toMultitypePlaneTree = T ↔ ∀ u ∈ T.vertices, u.length ≤ r := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ MultitypePlaneTree.ext fun u ↦ ?_⟩
  · rw [← h, FiniteMultitypeTree.vertices_toMultitypePlaneTree, Finset.mem_coe,
      mem_vertices_truncTree_iff] at hu; exact hu.2
  · rw [FiniteMultitypeTree.label_toMultitypePlaneTree, label_truncTree]; split_ifs with hle
    · rfl
    · symm; rw [T.label_eq_none_iff u]; exact fun hu ↦ hle (h u hu)

/-- Product-label $\sigma$-algebra on `MultitypePlaneTree ι` induced by `label`. -/
instance instMeasurableSpaceMultitypePlaneTree {ι : Type*} [MeasurableSpace ι] :
    MeasurableSpace (MultitypePlaneTree ι) :=
  MeasurableSpace.comap MultitypePlaneTree.label inferInstance

private lemma measurable_label_apply {ι : Type*} [MeasurableSpace ι] (u : List ℕ) :
    Measurable fun T : MultitypePlaneTree ι ↦ T.label u :=
  (measurable_pi_apply u).comp (comap_measurable MultitypePlaneTree.label)

private lemma measurableSet_singleton_option {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] : ∀ a : Option ι, MeasurableSet ({a} : Set (Option ι))
  | none => Option.measurableSet_none
  | some x => by
    simpa using Option.measurableEmbedding_some.measurableSet_image' (measurableSet_singleton x)

/-- Singletons in `MultitypePlaneTree ι` are measurable whenever `ι` has measurable singletons. -/
instance instMeasurableSingletonClassMultitypePlaneTree {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] : MeasurableSingletonClass (MultitypePlaneTree ι) where
  measurableSet_singleton T₀ := by
    have heq : ({T₀} : Set (MultitypePlaneTree ι)) =
        ⋂ u : List ℕ, (fun T : MultitypePlaneTree ι ↦ T.label u) ⁻¹' {T₀.label u} := by
      ext T; simp [MultitypePlaneTree.ext_iff]
    rw [heq]; exact MeasurableSet.iInter fun u ↦
      measurable_label_apply u (measurableSet_singleton_option (T₀.label u))

/-- Discrete $\sigma$-algebra (`⊤`) on `FiniteMultitypeTree ι`. -/
instance instMeasurableSpaceFiniteMultitypeTree (ι : Type*) :
    MeasurableSpace (FiniteMultitypeTree ι) := ⊤
/-- `FiniteMultitypeTree ι` carries the discrete measurable structure. -/
instance instDiscreteMeasurableSpaceFiniteMultitypeTree (ι : Type*) :
    DiscreteMeasurableSpace (FiniteMultitypeTree ι) := ⟨fun _ ↦ trivial⟩

/-- `FiniteMultitypeTree ι` is countable whenever the type alphabet `ι` is countable. -/
instance instCountableFiniteMultitypeTree {ι : Type*} [Countable ι] :
    Countable (FiniteMultitypeTree ι) := by
  refine Function.Injective.countable
    (f := fun F : FiniteMultitypeTree ι ↦ (⟨F.vertices, fun u ↦ F.label u.1⟩ :
      Σ V : Finset (List ℕ), (V → Option ι))) fun F₁ F₂ h ↦ ?_
  have hV : F₁.vertices = F₂.vertices := congrArg Sigma.fst h
  apply FiniteMultitypeTree.ext; intro u; by_cases hu : u ∈ F₁.vertices
  · cases F₁ with | mk V₁ _ _ _ l₁ _ => cases F₂ with | mk V₂ _ _ _ l₂ _ =>
    dsimp at hV hu; subst hV
    exact congrFun (eq_of_heq (Sigma.mk.inj h).2 : (fun x : V₁ ↦ l₁ x.1) = _) ⟨u, hu⟩
  · rw [(F₁.label_eq_none_iff u).mpr hu, (F₂.label_eq_none_iff u).mpr (hV ▸ hu)]

/-- Every radius-$r$ ball cylinder `{T | truncTree r T = F}` is measurable in
`MultitypePlaneTree ι`. -/
theorem measurableSet_truncTree_eq {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (r : ℕ) (F : FiniteMultitypeTree ι) :
    MeasurableSet {T : MultitypePlaneTree ι | truncTree r T = F} := by
  by_cases hdepth : F.depth ≤ r
  · have heq : {T : MultitypePlaneTree ι | truncTree r T = F} =
        ⋂ u : {u : List ℕ // u.length ≤ r},
          (fun T : MultitypePlaneTree ι ↦ T.label u.1) ⁻¹' {F.label u.1} := by
      ext T; simp only [Set.mem_ofPred_eq, FiniteMultitypeTree.ext_iff, label_truncTree, mem_iInter,
        mem_preimage, mem_singleton_iff, Subtype.forall]
      refine ⟨fun h u hu ↦ by simpa [hu] using h u, fun h u ↦ ?_⟩
      split_ifs with hu; · exact h u hu
      · symm; rw [F.label_eq_none_iff u]; exact fun hm ↦ hu ((F.length_le_depth hm).trans hdepth)
    rw [heq]; exact MeasurableSet.iInter fun u ↦
      measurable_label_apply u.1 (measurableSet_singleton_option (F.label u.1))
  · have hempty : {T : MultitypePlaneTree ι | truncTree r T = F} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hEq ↦ hdepth (hEq ▸ depth_truncTree_le r T)
    rw [hempty]; exact MeasurableSet.empty

/-- Measurability of the radius-$r$ ball truncation `truncTree r` for every `r : ℕ` on a countable
type space with measurable singletons. -/
@[fun_prop] theorem measurable_truncTree {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (r : ℕ) : Measurable (truncTree (ι := ι) r) := fun s _ ↦ by
  have hpre : truncTree r ⁻¹' s = ⋃ F ∈ s, {T : MultitypePlaneTree ι | truncTree r T = F} := by
    ext T; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun F _ ↦ measurableSet_truncTree_eq r F

end PlaneTrees

/-! ### 2. Offspring laws, count projections, generating functions, mean matrices, criticality -/

section OffspringProjections

private lemma hasSum_pmf_toReal_aux {α : Type*} (p : PMF α) : HasSum (fun a ↦ (p a).toReal) 1 := by
  have h1 : HasSum (fun a ↦ ((p a).toNNReal : ℝ≥0∞)) ((1 : ℝ≥0) : ℝ≥0∞) := by
    simpa [ENNReal.coe_toNNReal (p.apply_ne_top _)] using p.hasSum_coe_one
  exact NNReal.hasSum_coe.mpr (ENNReal.hasSum_coe.mp h1)

private lemma pmf_map_eq_tsum_fiber {α β : Type*} (p : PMF α) (g : α → β) (b : β) :
    (p.map g) b = ∑' a : g ⁻¹' {b}, p a.1 := by
  classical rw [PMF.map_apply, tsum_subtype (g ⁻¹' {b}) p]; refine tsum_congr fun a ↦ ?_
  by_cases ha : g a = b; · simp [ha]
  · simp [Set.indicator_of_notMem (show a ∉ g ⁻¹' {b} from ha), Ne.symm ha]

private lemma pmf_map_toReal_eq_tsum_fiber {α β : Type*} (p : PMF α) (g : α → β) (b : β) :
    ((p.map g) b).toReal = ∑' a : g ⁻¹' {b}, (p a.1).toReal :=
  pmf_map_eq_tsum_fiber p g b ▸ ENNReal.tsum_toReal_eq fun a ↦ p.apply_ne_top a.1

private lemma hasSum_pmf_map_mul_of_summable {α β : Type*} (p : PMF α) (g : α → β) (φ : β → ℝ)
    (hsum : Summable fun a : α ↦ (p a).toReal * φ (g a)) :
    HasSum (fun b : β ↦ ((p.map g) b).toReal * φ b) (∑' a : α, (p a).toReal * φ (g a)) := by
  refine (hsum.hasSum.tsum_fiberwise g).congr_fun fun b ↦ ?_
  have hconst : (fun a : g ⁻¹' {b} ↦ (p a.1).toReal * φ (g a.1)) =
      fun a : g ⁻¹' {b} ↦ (p a.1).toReal * φ b := funext fun a ↦ by rw [show g a.1 = b from a.2]
  rw [hconst, tsum_mul_right, pmf_map_toReal_eq_tsum_fiber]

private lemma summable_pmf_mul_comp_iff_of_nonneg {α β : Type*} (p : PMF α) (g : α → β)
    {φ : β → ℝ} (hφ : ∀ b, 0 ≤ φ b) :
    (Summable fun a : α ↦ (p a).toReal * φ (g a)) ↔
      Summable fun b : β ↦ ((p.map g) b).toReal * φ b := by
  let u : α → ℝ≥0 := fun a ↦ (p a).toNNReal * Real.toNNReal (φ (g a))
  let v : β → ℝ≥0 := fun b ↦ ((p.map g) b).toNNReal * Real.toNNReal (φ b)
  have hu (a : α) : (u a : ℝ) = (p a).toReal * φ (g a) := by
    simp [u, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal (φ (g a)) (hφ (g a))]
  have hv (b : β) : (v b : ℝ) = ((p.map g) b).toReal * φ b := by
    simp [v, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal (φ b) (hφ b)]
  have htsum : (∑' a : α, (u a : ℝ≥0∞)) = ∑' b : β, (v b : ℝ≥0∞) := by
    rw [← tsum_fiberwise (fun a : α ↦ (u a : ℝ≥0∞)) g]; refine tsum_congr fun b ↦ ?_
    have hfib : (fun a : g ⁻¹' {b} ↦ (u a.1 : ℝ≥0∞)) =
        fun a : g ⁻¹' {b} ↦ p a.1 * ENNReal.ofReal (φ b) := funext fun a ↦ by
      simp [u, show g a.1 = b from a.2, ENNReal.coe_mul, ENNReal.coe_toNNReal (p.apply_ne_top _),
        ENNReal.ofReal]
    rw [hfib, ENNReal.tsum_mul_right, ← pmf_map_eq_tsum_fiber]
    dsimp [v]; rw [ENNReal.coe_toNNReal ((p.map g).apply_ne_top b)]; rfl
  simp_rw [← hu, ← hv, NNReal.summable_coe, ← ENNReal.tsum_coe_ne_top_iff_summable, htsum]

section GeneralAlphabet
variable {ι : Type*}

/-- Nondegeneracy of a multitype word offspring family $\zeta$: some parent type $i$ assigns
nonzero probability to a word $w$ of length $|w| \ne 1$. -/
def IsNondegenerateMultitype (ζ : ι → PMF (List ι)) : Prop :=
  ∃ i : ι, ∃ w : List ι, w.length ≠ 1 ∧ ζ i w ≠ 0
@[simp, grind =] theorem isNondegenerateMultitype_iff (ζ : ι → PMF (List ι)) :
    IsNondegenerateMultitype ζ ↔ ∃ i : ι, ∃ w : List ι, w.length ≠ 1 ∧ ζ i w ≠ 0 := by rfl

/-- Small exponential moments condition: there exists $z > 1$ such that
$\sum_{w \in \mathrm{List}\;\iota} \zeta^{(i)}(w)\, z^{|w|} < \infty$ for all $i \in \iota$. -/
def HasSmallExpMomentsMultitype (ζ : ι → PMF (List ι)) : Prop :=
  ∃ z : ℝ, 1 < z ∧ ∀ i : ι, Summable fun w : List ι ↦ (ζ i w).toReal * z ^ w.length
@[simp, grind =] theorem hasSmallExpMomentsMultitype_iff (ζ : ι → PMF (List ι)) :
    HasSmallExpMomentsMultitype ζ ↔
      ∃ z : ℝ, 1 < z ∧ ∀ i : ι, Summable fun w : List ι ↦ (ζ i w).toReal * z ^ w.length := by rfl

/-- Offspring mean matrix $M_{i,j} = \sum_{k \in \mathbb{N}^\iota} k_j\, \mu^{(i)}(k)$ of a
projected multitype offspring family $\mu$. -/
noncomputable def multitypeProjMeanMatrix (μ : ι → PMF (ι → ℕ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑' k : ι → ℕ, (k j : ℝ) * (μ i k).toReal
theorem multitypeProjMeanMatrix_def (μ : ι → PMF (ι → ℕ)) : multitypeProjMeanMatrix μ =
    Matrix.of fun i j ↦ ∑' k : ι → ℕ, (k j : ℝ) * (μ i k).toReal := by rfl
@[simp, grind =] theorem multitypeProjMeanMatrix_apply (μ : ι → PMF (ι → ℕ)) (i j : ι) :
    multitypeProjMeanMatrix μ i j = ∑' k : ι → ℕ, (k j : ℝ) * (μ i k).toReal := by rfl
/-- Every entry of `multitypeProjMeanMatrix μ` is nonnegative. -/
theorem multitypeProjMeanMatrix_nonneg (μ : ι → PMF (ι → ℕ)) (i j : ι) :
    0 ≤ multitypeProjMeanMatrix μ i j := tsum_nonneg fun _ ↦ by positivity

private lemma map_quiverPath {ι : Type*} (q₁ q₂ : Quiver ι)
    (h : ∀ {a b : ι}, q₁.Hom a b → q₂.Hom a b) {a b : ι} (p : @Quiver.Path ι q₁ a b) :
    ∃ p' : @Quiver.Path ι q₂ a b,
      @Quiver.Path.length ι q₂ a b p' = @Quiver.Path.length ι q₁ a b p := by
  induction p with
  | nil => exact ⟨@Quiver.Path.nil ι q₂ a, rfl⟩
  | cons _ e ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨@Quiver.Path.cons ι q₂ _ _ _ r (h e), by simp [hr]⟩

private lemma matrix_isIrreducible_iff_of_pos_iff {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j ↔ 0 < B i j) : A.IsIrreducible ↔ B.IsIrreducible := by
  have himp : ∀ {X Y : Matrix ι ι ℝ}, (∀ i j, 0 < X i j → 0 < Y i j) →
      (∀ i j, 0 ≤ Y i j) → X.IsIrreducible → Y.IsIrreducible := fun {X Y} hXY hY hX ↦
    ⟨hY, fun i j ↦ by
      obtain ⟨p, hp⟩ := hX.connected i j
      obtain ⟨q, hq⟩ := map_quiverPath (Matrix.toQuiver X) (Matrix.toQuiver Y)
        (fun e ↦ PLift.up (hXY _ _ e.down)) p
      exact ⟨q, hq ▸ hp⟩⟩
  exact ⟨himp (fun i j ↦ (hpos i j).mp) hB, himp (fun i j ↦ (hpos i j).mpr) hA⟩

/-- Exact $0$-$1$ positive-offspring incidence matrix of a projected multitype offspring family
$\mu$: entry $(i, j)$ is $1$ iff $\mu^{(i)}$ assigns positive probability to some vector $k$ with
$k_j > 0$. Unlike `multitypeProjMeanMatrix`, this avoids `tsum = 0` truncation on infinite-mean
distributions. -/
noncomputable def multitypeProjIncidenceMatrix (μ : ι → PMF (ι → ℕ)) : Matrix ι ι ℝ := by
  classical exact Matrix.of fun i j ↦ if ∃ k : ι → ℕ, 0 < k j ∧ μ i k ≠ 0 then 1 else 0
/-- Every entry of `multitypeProjIncidenceMatrix μ` is nonnegative. -/
theorem multitypeProjIncidenceMatrix_nonneg (μ : ι → PMF (ι → ℕ)) (i j : ι) :
    0 ≤ multitypeProjIncidenceMatrix μ i j := by
  classical dsimp [multitypeProjIncidenceMatrix]; split_ifs <;> norm_num
@[simp, grind =] theorem multitypeProjIncidenceMatrix_pos_iff (μ : ι → PMF (ι → ℕ)) (i j : ι) :
    0 < multitypeProjIncidenceMatrix μ i j ↔ ∃ k : ι → ℕ, 0 < k j ∧ μ i k ≠ 0 := by
  classical change (0 : ℝ) < (if ∃ k : ι → ℕ, 0 < k j ∧ μ i k ≠ 0 then 1 else 0) ↔ _
  split_ifs with h <;> simp [h]

/-- Irreducibility of a projected multitype offspring family $\mu$: irreducibility of its exact
positive-offspring incidence matrix `multitypeProjIncidenceMatrix μ` (robust to infinite means). -/
def IsIrreducibleMultitypeProj (μ : ι → PMF (ι → ℕ)) : Prop :=
  (multitypeProjIncidenceMatrix μ).IsIrreducible
@[simp, grind =] theorem isIrreducibleMultitypeProj_iff (μ : ι → PMF (ι → ℕ)) :
    IsIrreducibleMultitypeProj μ ↔ (multitypeProjIncidenceMatrix μ).IsIrreducible := by rfl

/-- Under finite first moments, `IsIrreducibleMultitypeProj μ` coincides with
`(multitypeProjMeanMatrix μ).IsIrreducible`. -/
theorem isIrreducibleMultitypeProj_iff_multitypeProjMeanMatrix {μ : ι → PMF (ι → ℕ)}
    (hsum : ∀ i j : ι, Summable fun k : ι → ℕ ↦ (k j : ℝ) * (μ i k).toReal) :
    IsIrreducibleMultitypeProj μ ↔ (multitypeProjMeanMatrix μ).IsIrreducible := by
  refine matrix_isIrreducible_iff_of_pos_iff (multitypeProjIncidenceMatrix_nonneg μ)
    (multitypeProjMeanMatrix_nonneg μ) fun i j ↦ ?_
  rw [multitypeProjIncidenceMatrix_pos_iff, multitypeProjMeanMatrix_apply]
  refine ⟨fun ⟨k, hkj, hk⟩ ↦ (mul_pos (Nat.cast_pos.mpr hkj)
      (ENNReal.toReal_pos hk ((μ i).apply_ne_top k))).trans_le
      ((hsum i j).le_tsum k fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
    fun hpos ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have h0 : ∀ k : ι → ℕ, (k j : ℝ) * (μ i k).toReal = 0 := fun k ↦ by
    by_cases hkj : 0 < k j; · simp [hnot k hkj]
    · simp [Nat.eq_zero_of_not_pos hkj]
  rw [tsum_congr h0, tsum_zero] at hpos; exact lt_irrefl 0 hpos

end GeneralAlphabet

section DecidableAlphabet
variable {ι : Type*} [DecidableEq ι]

/-- Coordinate-count word projection $p(w) \in \mathbb{N}^\iota$ mapping an offspring word
$w \in \mathrm{List}\;\iota$ to the multiplicity vector $j \mapsto \mathrm{count}_j(w)$. -/
def wordProj (w : List ι) : ι → ℕ := fun j ↦ w.count j
theorem wordProj_def (w : List ι) : wordProj w = fun j ↦ w.count j := by rfl
@[simp, grind =] theorem wordProj_apply (w : List ι) (j : ι) : wordProj w j = w.count j := by rfl
@[simp, grind =] theorem wordProj_nil : wordProj ([] : List ι) = 0 := by ext; simp
@[simp, grind =] theorem wordProj_append (w₁ w₂ : List ι) :
    wordProj (w₁ ++ w₂) = wordProj w₁ + wordProj w₂ := by ext j; simp [List.count_append]

/-- Projected multitype offspring distribution
$\mu^{(i)} = (\zeta^{(i)}).\mathrm{map}\;\mathrm{wordProj}$ on $\mathbb{N}^\iota$. -/
noncomputable def multitypeProj (ζ : ι → PMF (List ι)) (i : ι) : PMF (ι → ℕ) :=
  (ζ i).map wordProj
theorem multitypeProj_def (ζ : ι → PMF (List ι)) (i : ι) :
    multitypeProj ζ i = (ζ i).map wordProj := by rfl

/-- Offspring mean matrix $M_{i,j} = \sum_{w \in \mathrm{List}\;\iota} \mathrm{count}_j(w)\,
\zeta^{(i)}(w)$ of a multitype word offspring family $\zeta$. -/
noncomputable def multitypeMeanMatrix (ζ : ι → PMF (List ι)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑' w : List ι, (w.count j : ℝ) * (ζ i w).toReal
theorem multitypeMeanMatrix_def (ζ : ι → PMF (List ι)) : multitypeMeanMatrix ζ =
    Matrix.of fun i j ↦ ∑' w : List ι, (w.count j : ℝ) * (ζ i w).toReal := by rfl
@[simp, grind =] theorem multitypeMeanMatrix_apply (ζ : ι → PMF (List ι)) (i j : ι) :
    multitypeMeanMatrix ζ i j = ∑' w : List ι, (w.count j : ℝ) * (ζ i w).toReal := by rfl
/-- Every entry of `multitypeMeanMatrix ζ` is nonnegative. -/
theorem multitypeMeanMatrix_nonneg (ζ : ι → PMF (List ι)) (i j : ι) :
    0 ≤ multitypeMeanMatrix ζ i j := tsum_nonneg fun _ ↦ by positivity

/-- Equivalence of coordinate first-moment summability between `ζ` and `multitypeProj ζ`. -/
theorem summable_multitypeMeanMatrix_iff_multitypeProj (ζ : ι → PMF (List ι)) (i j : ι) :
    (Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) ↔
      Summable fun k : ι → ℕ ↦ (k j : ℝ) * (multitypeProj ζ i k).toReal := by
  simp_rw [mul_comm (_ : ℝ) ((_ : ℝ≥0∞).toReal)]
  exact summable_pmf_mul_comp_iff_of_nonneg (ζ i) wordProj fun k ↦ Nat.cast_nonneg (k j)

/-- `multitypeMeanMatrix ζ` equals `multitypeProjMeanMatrix (multitypeProj ζ)`. -/
@[simp, grind =] theorem multitypeMeanMatrix_eq_multitypeProjMeanMatrix (ζ : ι → PMF (List ι)) :
    multitypeMeanMatrix ζ = multitypeProjMeanMatrix (multitypeProj ζ) := by
  ext i j; rw [multitypeMeanMatrix_apply, multitypeProjMeanMatrix_apply]
  by_cases hs : Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal
  · have hs' : Summable fun w : List ι ↦ (ζ i w).toReal * (wordProj w j : ℝ) := by
      simpa [mul_comm] using hs
    simpa [mul_comm, multitypeProj_def] using
      (hasSum_pmf_map_mul_of_summable (ζ i) wordProj (fun k ↦ (k j : ℝ)) hs').tsum_eq.symm
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable fun h ↦
      hs ((summable_multitypeMeanMatrix_iff_multitypeProj ζ i j).mpr h)]

/-- Small exponential moments imply finite first moments for all entries of
`multitypeMeanMatrix ζ`. -/
theorem HasSmallExpMomentsMultitype.summable_multitypeMeanMatrix {ζ : ι → PMF (List ι)}
    (h : HasSmallExpMomentsMultitype ζ) (i j : ι) :
    Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal := by
  rcases h with ⟨z, hz, hsum⟩
  have hbern (n : ℕ) : (n : ℝ) ≤ (z - 1)⁻¹ * z ^ n := by
    rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hz)]
    have hb : 1 + (n : ℝ) * (z - 1) ≤ z ^ n := by
      induction n with | zero => simp | succ n ih =>
        have hnn : 0 ≤ (n : ℝ) * (z - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
        calc 1 + ((n + 1 : ℕ) : ℝ) * (z - 1)
            ≤ (1 + (n : ℝ) * (z - 1)) * (1 + (z - 1)) := by push_cast; nlinarith
          _ ≤ z ^ n * z := by rw [add_sub_cancel]; exact mul_le_mul_of_nonneg_right ih (by linarith)
          _ = z ^ (n + 1) := (pow_succ z n).symm
    linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    (fun w ↦ ?_) ((hsum i).mul_left (z - 1)⁻¹)
  calc (w.count j : ℝ) * (ζ i w).toReal
      ≤ (w.length : ℝ) * (ζ i w).toReal :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr List.count_le_length) ENNReal.toReal_nonneg
    _ ≤ ((z - 1)⁻¹ * z ^ w.length) * (ζ i w).toReal :=
        mul_le_mul_of_nonneg_right (hbern w.length) ENNReal.toReal_nonneg
    _ = (z - 1)⁻¹ * ((ζ i w).toReal * z ^ w.length) := by ring

/-- Small exponential moments imply finite first moments for `multitypeProjMeanMatrix`. -/
theorem HasSmallExpMomentsMultitype.summable_multitypeProjMeanMatrix {ζ : ι → PMF (List ι)}
    (h : HasSmallExpMomentsMultitype ζ) (i j : ι) :
    Summable fun k : ι → ℕ ↦ (k j : ℝ) * (multitypeProj ζ i k).toReal :=
  (summable_multitypeMeanMatrix_iff_multitypeProj ζ i j).mp (h.summable_multitypeMeanMatrix i j)

/-- Exact $0$-$1$ positive-offspring incidence matrix of a multitype word offspring family $\zeta$:
entry $(i, j)$ is $1$ iff $\zeta^{(i)}$ assigns positive probability to some word $w$ containing
type $j$ (`0 < w.count j`). -/
noncomputable def multitypeIncidenceMatrix (ζ : ι → PMF (List ι)) : Matrix ι ι ℝ := by
  classical exact Matrix.of fun i j ↦ if ∃ w : List ι, 0 < w.count j ∧ ζ i w ≠ 0 then 1 else 0
/-- Every entry of `multitypeIncidenceMatrix ζ` is nonnegative. -/
theorem multitypeIncidenceMatrix_nonneg (ζ : ι → PMF (List ι)) (i j : ι) :
    0 ≤ multitypeIncidenceMatrix ζ i j := by
  classical dsimp [multitypeIncidenceMatrix]; split_ifs <;> norm_num
@[simp, grind =] theorem multitypeIncidenceMatrix_pos_iff (ζ : ι → PMF (List ι)) (i j : ι) :
    0 < multitypeIncidenceMatrix ζ i j ↔ ∃ w : List ι, 0 < w.count j ∧ ζ i w ≠ 0 := by
  classical change (0 : ℝ) < (if ∃ w : List ι, 0 < w.count j ∧ ζ i w ≠ 0 then 1 else 0) ↔ _
  split_ifs with h
  · exact iff_of_true zero_lt_one h
  · exact iff_of_false (lt_irrefl 0) h

/-- `multitypeIncidenceMatrix ζ` equals `multitypeProjIncidenceMatrix (multitypeProj ζ)`. -/
theorem multitypeIncidenceMatrix_eq_multitypeProjIncidenceMatrix
    (ζ : ι → PMF (List ι)) :
    multitypeIncidenceMatrix ζ = multitypeProjIncidenceMatrix (multitypeProj ζ) := by
  classical ext i j
  have hiff : (∃ w : List ι, 0 < w.count j ∧ ζ i w ≠ 0) ↔
      ∃ k : ι → ℕ, 0 < k j ∧ multitypeProj ζ i k ≠ 0 := by
    refine ⟨fun ⟨w, hcnt, hw⟩ ↦ ⟨wordProj w, hcnt, ?_⟩, fun ⟨k, hk, hμ⟩ ↦ ?_⟩
    · rw [← PMF.mem_support_iff, multitypeProj_def, PMF.mem_support_map_iff]
      exact ⟨w, (PMF.mem_support_iff _ _).mpr hw, rfl⟩
    · rw [← PMF.mem_support_iff, multitypeProj_def, PMF.mem_support_map_iff] at hμ
      rcases hμ with ⟨w, hw, rfl⟩; exact ⟨w, hk, (PMF.mem_support_iff _ _).mp hw⟩
  by_cases hw : ∃ w : List ι, 0 < w.count j ∧ ζ i w ≠ 0
  · rw [multitypeIncidenceMatrix, multitypeProjIncidenceMatrix, Matrix.of_apply, Matrix.of_apply]
    simp only [hw, hiff.mp hw, ↓reduceIte]
  · rw [multitypeIncidenceMatrix, multitypeProjIncidenceMatrix, Matrix.of_apply, Matrix.of_apply]
    simp only [hw, mt hiff.mpr hw, ↓reduceIte]

/-- Irreducibility of a multitype word offspring family $\zeta$: irreducibility of its exact
positive-offspring incidence matrix `multitypeIncidenceMatrix ζ` (robust to infinite means). -/
def IsIrreducibleMultitype (ζ : ι → PMF (List ι)) : Prop :=
  (multitypeIncidenceMatrix ζ).IsIrreducible
@[simp, grind =] theorem isIrreducibleMultitype_iff (ζ : ι → PMF (List ι)) :
    IsIrreducibleMultitype ζ ↔ (multitypeIncidenceMatrix ζ).IsIrreducible := by rfl

/-- Irreducibility of `ζ` is equivalent to irreducibility of `multitypeProj ζ`. -/
theorem isIrreducibleMultitype_iff_multitypeProj (ζ : ι → PMF (List ι)) :
    IsIrreducibleMultitype ζ ↔ IsIrreducibleMultitypeProj (multitypeProj ζ) := by
  rw [isIrreducibleMultitype_iff, isIrreducibleMultitypeProj_iff,
    multitypeIncidenceMatrix_eq_multitypeProjIncidenceMatrix]

/-- Unconditional support invariance of `IsIrreducibleMultitype`: two offspring families with the
same zero/nonzero support have identical incidence matrices and irreducibility. -/
theorem isIrreducibleMultitype_iff_of_eq_zero_iff {ζ ζ' : ι → PMF (List ι)}
    (hsupp : ∀ i w, ζ i w = 0 ↔ ζ' i w = 0) :
    IsIrreducibleMultitype ζ ↔ IsIrreducibleMultitype ζ' := by
  have heq : multitypeIncidenceMatrix ζ = multitypeIncidenceMatrix ζ' := by
    classical ext i j
    have hiff : (∃ w : List ι, 0 < w.count j ∧ ζ i w ≠ 0) ↔
        ∃ w : List ι, 0 < w.count j ∧ ζ' i w ≠ 0 := by simp_rw [ne_eq, hsupp]
    rw [multitypeIncidenceMatrix, multitypeIncidenceMatrix, Matrix.of_apply, Matrix.of_apply]
    by_cases h : ∃ w : List ι, 0 < w.count j ∧ ζ i w ≠ 0
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [isIrreducibleMultitype_iff, isIrreducibleMultitype_iff, heq]

/-- Under finite first moments, `IsIrreducibleMultitype ζ` coincides with
`(multitypeMeanMatrix ζ).IsIrreducible`. -/
theorem isIrreducibleMultitype_iff_multitypeMeanMatrix {ζ : ι → PMF (List ι)}
    (hsum : ∀ i j : ι, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) :
    IsIrreducibleMultitype ζ ↔ (multitypeMeanMatrix ζ).IsIrreducible := by
  rw [isIrreducibleMultitype_iff_multitypeProj, multitypeMeanMatrix_eq_multitypeProjMeanMatrix]
  exact isIrreducibleMultitypeProj_iff_multitypeProjMeanMatrix fun i j ↦
    (summable_multitypeMeanMatrix_iff_multitypeProj ζ i j).mp (hsum i j)

/-- Under finite first moments, an irreducible multitype offspring family has an irreducible
real-valued mean matrix `multitypeMeanMatrix ζ`. -/
theorem IsIrreducibleMultitype.isIrreducible_multitypeMeanMatrix {ζ : ι → PMF (List ι)}
    (hirr : IsIrreducibleMultitype ζ)
    (hsum : ∀ i j : ι, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) :
    (multitypeMeanMatrix ζ).IsIrreducible :=
  (isIrreducibleMultitype_iff_multitypeMeanMatrix hsum).mp hirr

end DecidableAlphabet

section FintypeAlphabet
variable {ι : Type*} [Fintype ι]

/-- Multivariate probability generating function of a projected multitype offspring family $\mu$. -/
noncomputable def multitypeProjPGF (μ : ι → PMF (ι → ℕ)) (i : ι) (b : ι → ℝ) : ℝ :=
  ∑' k : ι → ℕ, (μ i k).toReal * ∏ j : ι, (b j) ^ (k j)
theorem multitypeProjPGF_def (μ : ι → PMF (ι → ℕ)) (i : ι) (b : ι → ℝ) :
    multitypeProjPGF μ i b = ∑' k : ι → ℕ, (μ i k).toReal * ∏ j : ι, (b j) ^ (k j) := by rfl
@[simp, grind =] theorem multitypeProjPGF_one (μ : ι → PMF (ι → ℕ)) (i : ι) :
    multitypeProjPGF μ i 1 = 1 := by
  simpa [multitypeProjPGF_def] using (hasSum_pmf_toReal_aux (μ i)).tsum_eq

/-- Criticality of a projected multitype offspring family $\mu$: every entry of
`multitypeProjMeanMatrix μ` is summable and its Perron root equals $1$. -/
def IsCriticalMultitypeProj (μ : ι → PMF (ι → ℕ)) : Prop :=
  (∀ i j : ι, Summable fun k : ι → ℕ ↦ (k j : ℝ) * (μ i k).toReal) ∧
    Matrix.perronRoot (multitypeProjMeanMatrix μ) = 1
@[simp, grind =] theorem isCriticalMultitypeProj_iff (μ : ι → PMF (ι → ℕ)) :
    IsCriticalMultitypeProj μ ↔
      (∀ i j : ι, Summable fun k : ι → ℕ ↦ (k j : ℝ) * (μ i k).toReal) ∧
        Matrix.perronRoot (multitypeProjMeanMatrix μ) = 1 := by rfl

end FintypeAlphabet

section FintypeDecidableAlphabet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The total coordinate sum $\sum_{j \in \iota} p(w)_j$ equals the word length $|w|$. -/
@[grind =] theorem sum_wordProj (w : List ι) : ∑ j : ι, wordProj w j = w.length := by
  induction w with | nil => simp | cons a u ih =>
    simp only [wordProj_apply, List.count_cons, beq_iff_eq, Finset.sum_add_distrib] at ih ⊢
    rw [ih, Finset.sum_ite_eq Finset.univ a]; simp

theorem multitypeProj_apply (ζ : ι → PMF (List ι)) (i : ι) (k : ι → ℕ) :
    multitypeProj ζ i k = ∑' w : List ι, if k = wordProj w then ζ i w else 0 := by
  rw [multitypeProj_def, PMF.map_apply]; exact tsum_congr fun _ ↦ by congr 1

/-- On a finite type space, `IsNondegenerateMultitype ζ` depends only on `multitypeProj ζ`. -/
theorem isNondegenerateMultitype_iff_multitypeProj (ζ : ι → PMF (List ι)) :
    IsNondegenerateMultitype ζ ↔
      ∃ i : ι, ∃ k : ι → ℕ, (∑ j : ι, k j) ≠ 1 ∧ multitypeProj ζ i k ≠ 0 := by
  refine ⟨fun ⟨i, w, _, hw⟩ ↦ ⟨i, wordProj w, by rwa [sum_wordProj], ?_⟩,
    fun ⟨i, k, _, hk⟩ ↦ ?_⟩
  · rw [← PMF.mem_support_iff, multitypeProj_def, PMF.mem_support_map_iff]
    exact ⟨w, (PMF.mem_support_iff _ _).mpr hw, rfl⟩
  · rw [← PMF.mem_support_iff, multitypeProj_def, PMF.mem_support_map_iff] at hk
    rcases hk with ⟨w, hw, rfl⟩
    exact ⟨i, w, by rwa [← sum_wordProj], (PMF.mem_support_iff _ _).mp hw⟩

/-- Multivariate probability generating function of a multitype word offspring family $\zeta$. -/
noncomputable def multitypePGF (ζ : ι → PMF (List ι)) (i : ι) (b : ι → ℝ) : ℝ :=
  ∑' w : List ι, (ζ i w).toReal * ∏ j : ι, (b j) ^ (w.count j)
theorem multitypePGF_def (ζ : ι → PMF (List ι)) (i : ι) (b : ι → ℝ) :
    multitypePGF ζ i b = ∑' w : List ι, (ζ i w).toReal * ∏ j : ι, (b j) ^ (w.count j) := by rfl
@[simp, grind =] theorem multitypePGF_one (ζ : ι → PMF (List ι)) (i : ι) :
    multitypePGF ζ i 1 = 1 := by
  simpa [multitypePGF_def] using (hasSum_pmf_toReal_aux (ζ i)).tsum_eq

/-- Summability of `multitypePGF ζ i b` on the closed unit cube `∀ j, |b j| ≤ 1`. -/
theorem summable_multitypePGF_of_abs_le_one (ζ : ι → PMF (List ι)) (i : ι) {b : ι → ℝ}
    (hb : ∀ j, |b j| ≤ 1) :
    Summable fun w : List ι ↦ (ζ i w).toReal * ∏ j : ι, (b j) ^ (w.count j) := by
  refine Summable.of_norm_bounded (hasSum_pmf_toReal_aux (ζ i)).summable fun w ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs, Finset.abs_prod]
  refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
  have hnn : ∏ j : ι, |b j ^ w.count j| = ((∏ j : ι, ‖b j‖₊ ^ w.count j : ℝ≥0) : ℝ) := by
    push_cast; exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, abs_pow]
  rw [hnn, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact Finset.prod_le_one fun j _ ↦
    pow_le_one₀ zero_le (by simpa [← NNReal.coe_le_coe] using hb j)

/-- Whenever the word PGF series at `b` is summable, `multitypePGF ζ i b` coincides with
`multitypeProjPGF (multitypeProj ζ) i b`. -/
theorem multitypePGF_eq_multitypeProjPGF (ζ : ι → PMF (List ι)) (i : ι) {b : ι → ℝ}
    (hsum : Summable fun w : List ι ↦ (ζ i w).toReal * ∏ j : ι, (b j) ^ (w.count j)) :
    multitypePGF ζ i b = multitypeProjPGF (multitypeProj ζ) i b :=
  (hasSum_pmf_map_mul_of_summable (ζ i) wordProj (fun k : ι → ℕ ↦ ∏ j : ι, (b j) ^ (k j))
    hsum).tsum_eq.symm

/-- For nonnegative evaluation vectors `0 ≤ b`, `multitypePGF ζ i b` equals
`multitypeProjPGF (multitypeProj ζ) i b` unconditionally. -/
theorem multitypePGF_eq_multitypeProjPGF_of_nonneg (ζ : ι → PMF (List ι)) (i : ι) {b : ι → ℝ}
    (hb : ∀ j, 0 ≤ b j) :
    multitypePGF ζ i b = multitypeProjPGF (multitypeProj ζ) i b := by
  have hφ : ∀ k : ι → ℕ, 0 ≤ ∏ j : ι, (b j) ^ (k j) :=
    fun _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hb j) _
  by_cases hs : Summable fun w : List ι ↦ (ζ i w).toReal * ∏ j : ι, (b j) ^ (w.count j)
  · exact multitypePGF_eq_multitypeProjPGF ζ i hs
  · have hs' : ¬ Summable fun k : ι → ℕ ↦
        (multitypeProj ζ i k).toReal * ∏ j : ι, (b j) ^ (k j) :=
      fun h ↦ hs ((summable_pmf_mul_comp_iff_of_nonneg (ζ i) wordProj hφ).mpr h)
    rw [multitypePGF_def, multitypeProjPGF_def, tsum_eq_zero_of_not_summable hs,
      tsum_eq_zero_of_not_summable hs']

/-- Criticality of a multitype word offspring family $\zeta$: every entry of `multitypeMeanMatrix ζ`
is summable and its Perron root equals $1$. -/
def IsCriticalMultitype (ζ : ι → PMF (List ι)) : Prop :=
  (∀ i j : ι, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) ∧
    Matrix.perronRoot (multitypeMeanMatrix ζ) = 1
@[simp, grind =] theorem isCriticalMultitype_iff (ζ : ι → PMF (List ι)) :
    IsCriticalMultitype ζ ↔
      (∀ i j : ι, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) ∧
        Matrix.perronRoot (multitypeMeanMatrix ζ) = 1 := by rfl

/-- Algebraic positive-power characterization of `IsIrreducibleMultitype` on a finite type space. -/
theorem isIrreducibleMultitype_iff_exists_pow_pos (ζ : ι → PMF (List ι)) :
    IsIrreducibleMultitype ζ ↔ ∀ i j : ι, ∃ p > 0, 0 < (multitypeIncidenceMatrix ζ ^ p) i j :=
  Matrix.isIrreducible_iff_exists_pow_pos (multitypeIncidenceMatrix_nonneg ζ)

/-- Algebraic positive-power characterization of `IsIrreducibleMultitypeProj`. -/
theorem isIrreducibleMultitypeProj_iff_exists_pow_pos (μ : ι → PMF (ι → ℕ)) :
    IsIrreducibleMultitypeProj μ ↔
      ∀ i j : ι, ∃ p > 0, 0 < (multitypeProjIncidenceMatrix μ ^ p) i j :=
  Matrix.isIrreducible_iff_exists_pow_pos (multitypeProjIncidenceMatrix_nonneg μ)

/-- Criticality of `ζ` is equivalent to criticality of `multitypeProj ζ`. -/
theorem isCriticalMultitype_iff_multitypeProj (ζ : ι → PMF (List ι)) :
    IsCriticalMultitype ζ ↔ IsCriticalMultitypeProj (multitypeProj ζ) := by
  rw [isCriticalMultitype_iff, isCriticalMultitypeProj_iff,
    multitypeMeanMatrix_eq_multitypeProjMeanMatrix]
  exact and_congr_left' <| forall₂_congr fun i j ↦
    summable_multitypeMeanMatrix_iff_multitypeProj ζ i j

end FintypeDecidableAlphabet
end OffspringProjections

/-! ### 3. Canonical multitype BGW tree measure, finite tree weights, and `Fin 2` witnesses -/

section BGWMeasure

/-- Canonical reproduction environment space $(X_u^i)_{(u, i) \in \mathrm{List}\;\mathbb{N} \times
\iota}$ assigning an offspring type word in `List ι` to each potential vertex-type pair. -/
abbrev MultitypeEnv (ι : Type*) : Type _ := List ℕ × ι → List ι

section EnvDefs
variable {ι : Type*}

private def evalMultitypeLabelAux (ω : MultitypeEnv ι) : List ℕ → Option ι → List ℕ → Option ι
  | _, cur, [] => cur
  | _, none, _ :: _ => none
  | pref, some j, k :: rest => evalMultitypeLabelAux ω (pref ++ [k]) ((ω (pref, j))[k]?) rest

private lemma evalMultitypeLabelAux_append (ω : MultitypeEnv ι)
    (pref : List ℕ) (cur : Option ι) (u v : List ℕ) :
    evalMultitypeLabelAux ω pref cur (u ++ v) =
      evalMultitypeLabelAux ω (pref ++ u) (evalMultitypeLabelAux ω pref cur u) v := by
  induction u generalizing pref cur with
  | nil => simp [evalMultitypeLabelAux]
  | cons k rest ih =>
    cases cur with | none => cases v <;> rfl | some j =>
      simp only [List.cons_append, evalMultitypeLabelAux]
      rw [ih (pref ++ [k]) ((ω (pref, j))[k]?), List.append_assoc, List.singleton_append]

/-- Recursive vertex-type evaluator constructing the label at word `u` of the multitype BGW tree
with root type `i₀` from environment `ω : MultitypeEnv ι`. -/
def evalMultitypeLabel (i₀ : ι) (ω : MultitypeEnv ι) (u : List ℕ) : Option ι :=
  evalMultitypeLabelAux ω [] (some i₀) u
@[simp, grind =] theorem evalMultitypeLabel_nil (i₀ : ι) (ω : MultitypeEnv ι) :
    evalMultitypeLabel i₀ ω [] = some i₀ := by rfl
/-- Parent-to-child recursion for `evalMultitypeLabel` at `u ++ [k]`. -/
@[simp, grind =] theorem evalMultitypeLabel_snoc (i₀ : ι) (ω : MultitypeEnv ι)
    (u : List ℕ) (k : ℕ) :
    evalMultitypeLabel i₀ ω (u ++ [k]) =
      (evalMultitypeLabel i₀ ω u).bind fun j ↦ (ω (u, j))[k]? := by
  change evalMultitypeLabelAux ω [] (some i₀) (u ++ [k]) = _
  rw [evalMultitypeLabelAux_append, List.nil_append]
  change evalMultitypeLabelAux ω u (evalMultitypeLabel i₀ ω u) [k] = _
  cases evalMultitypeLabel i₀ ω u <;> rfl

/-- Canonical multitype plane tree realized from root type `i₀` and environment `ω`. -/
def buildMultitypeTree (i₀ : ι) (ω : MultitypeEnv ι) : MultitypePlaneTree ι where
  vertices := {u : List ℕ | (evalMultitypeLabel i₀ ω u).isSome}
  nil_mem := by simp [Set.mem_ofPred_eq]
  prefix_mem {u v} huv hv := by
    rcases huv with ⟨w, rfl⟩; simp only [Set.mem_ofPred_eq] at hv ⊢; by_contra hnot
    have hnone : evalMultitypeLabel i₀ ω u = none := by
      cases h : evalMultitypeLabel i₀ ω u <;> simp_all
    have hvw : evalMultitypeLabel i₀ ω (u ++ w) = none := by
      change evalMultitypeLabelAux ω [] (some i₀) (u ++ w) = none; rw [evalMultitypeLabelAux_append]
      change evalMultitypeLabelAux ω ([] ++ u) (evalMultitypeLabel i₀ ω u) w = none
      rw [hnone]; cases w <;> rfl
    simp [hvw] at hv
  exists_outdegree u hu := by
    simp only [Set.mem_ofPred_eq] at hu; obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hu
    refine ⟨(ω (u, j)).length, fun k ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, evalMultitypeLabel_snoc, hj]
    change ((ω (u, j))[k]?).isSome = true ↔ _
    by_cases hk : k < (ω (u, j)).length <;> simp [hk]
  label := evalMultitypeLabel i₀ ω; label_isSome_iff _ := Iff.rfl

@[simp, grind =] theorem label_buildMultitypeTree (i₀ : ι) (ω : MultitypeEnv ι) (u : List ℕ) :
    (buildMultitypeTree i₀ ω).label u = evalMultitypeLabel i₀ ω u := by rfl
@[simp, grind =] theorem mem_vertices_buildMultitypeTree_iff (i₀ : ι) (ω : MultitypeEnv ι)
    (u : List ℕ) :
    u ∈ (buildMultitypeTree i₀ ω).vertices ↔ (evalMultitypeLabel i₀ ω u).isSome := by rfl
@[simp, grind =] theorem rootType_buildMultitypeTree (i₀ : ι) (ω : MultitypeEnv ι) :
    (buildMultitypeTree i₀ ω).rootType = i₀ := by rfl

/-- On any vertex `u` of `buildMultitypeTree i₀ ω`, its `childrenTypes` equals the environment word
`ω (u, vertexType)`. -/
theorem childrenTypes_buildMultitypeTree (i₀ : ι) (ω : MultitypeEnv ι)
    {u : List ℕ} (hu : u ∈ (buildMultitypeTree i₀ ω).vertices) :
    (buildMultitypeTree i₀ ω).childrenTypes u =
      ω (u, (buildMultitypeTree i₀ ω).vertexType u hu) := by
  have hj := (buildMultitypeTree i₀ ω).label_eq_some_vertexType hu
  rw [label_buildMultitypeTree] at hj; refine List.ext_getElem? fun k ↦ ?_
  rw [MultitypePlaneTree.getElem?_childrenTypes, label_buildMultitypeTree, evalMultitypeLabel_snoc,
    hj]; rfl

/-- Finite multitype tree weight
$w_\zeta(T) = \prod_{u \in T.\mathrm{vertices}} \zeta^{(\mathrm{vertexType}(T, u))}
(\mathrm{childrenTypes}(T, u)) \in [0, \infty]$. -/
noncomputable def treeWeight (ζ : ι → PMF (List ι)) (T : FiniteMultitypeTree ι) : ℝ≥0∞ :=
  ∏ u ∈ T.vertices.attach, ζ (T.vertexType u.1 u.2) (T.childrenTypes u.1)
theorem treeWeight_def (ζ : ι → PMF (List ι)) (T : FiniteMultitypeTree ι) : treeWeight ζ T =
    ∏ u ∈ T.vertices.attach, ζ (T.vertexType u.1 u.2) (T.childrenTypes u.1) := by rfl

private lemma treeWeight_eq_prod_option (ζ : ι → PMF (List ι)) (T : FiniteMultitypeTree ι) :
    treeWeight ζ T = ∏ u ∈ T.vertices, (T.label u).elim 1 (fun j ↦ ζ j (T.childrenTypes u)) := by
  rw [treeWeight_def, ← Finset.prod_attach T.vertices]
  exact Finset.prod_congr rfl fun u _ ↦ by rw [T.label_eq_some_vertexType u.2, Option.elim_some]

/-- Weight of a single-vertex tree `singleVertex i` under `ζ`. -/
@[simp, grind =] theorem treeWeight_singleVertex (ζ : ι → PMF (List ι)) (i : ι) :
    treeWeight ζ (FiniteMultitypeTree.singleVertex i) = ζ i [] :=
  by simp [treeWeight_eq_prod_option]

/-- Recursive multiplicativity of `treeWeight` on `FiniteMultitypeTree.ofRootChildren`. -/
@[simp, grind =] theorem treeWeight_ofRootChildren (ζ : ι → PMF (List ι)) (i : ι)
    (subtrees : List (FiniteMultitypeTree ι)) :
    treeWeight ζ (FiniteMultitypeTree.ofRootChildren i subtrees) =
      ζ i (subtrees.map FiniteMultitypeTree.rootType) * (subtrees.map (treeWeight ζ)).prod := by
  let T := FiniteMultitypeTree.ofRootChildren i subtrees
  let U : Finset (Fin subtrees.length) := Finset.univ
  let f : List ℕ → ℝ≥0∞ := fun u ↦ (T.label u).elim 1 (fun j ↦ ζ j (T.childrenTypes u))
  have hsub (k : Fin subtrees.length) :
      ∏ w ∈ FiniteMultitypeTree.rootChildBlock subtrees k, f w = treeWeight ζ (subtrees[k.1]) := by
    rw [FiniteMultitypeTree.rootChildBlock, Finset.prod_image fun _ _ _ _ h ↦ List.cons_injective h,
      treeWeight_eq_prod_option]
    exact Finset.prod_congr rfl fun u _ ↦ by
      simp [f, T, FiniteMultitypeTree.label_ofRootChildren_cons,
        FiniteMultitypeTree.childrenTypes_ofRootChildren_cons _ _ k.2]
  rw [treeWeight_eq_prod_option]
  change (∏ w ∈ insert [] (U.biUnion (FiniteMultitypeTree.rootChildBlock subtrees)), f w) = _
  rw [Finset.prod_insert (FiniteMultitypeTree.nil_notMem_biUnion_rootChildBlock subtrees),
    Finset.prod_biUnion (FiniteMultitypeTree.pairwiseDisjoint_rootChildBlock subtrees),
    ← list_ofFn_getElem_map subtrees (treeWeight ζ), List.prod_ofFn]
  have hf0 : f [] = ζ i (subtrees.map FiniteMultitypeTree.rootType) := by simp [f, T]
  rw [hf0]; exact congrArg (_ * ·) (Finset.prod_congr rfl fun k _ ↦ hsub k)

end EnvDefs

section MeasurableEnv
variable {ι : Type*} [MeasurableSpace ι]

/-- Canonical independent product measure $\bigotimes_{(u, i)} \zeta^{(i)}$ on `MultitypeEnv ι`. -/
noncomputable def multitypeEnvMeasure (ζ : ι → PMF (List ι)) : Measure (MultitypeEnv ι) :=
  Measure.infinitePi fun p : List ℕ × ι ↦ (ζ p.2).toMeasure
theorem multitypeEnvMeasure_def (ζ : ι → PMF (List ι)) :
    multitypeEnvMeasure ζ = Measure.infinitePi fun p : List ℕ × ι ↦ (ζ p.2).toMeasure := by rfl
/-- `multitypeEnvMeasure ζ` is a probability measure. -/
instance instIsProbabilityMeasureMultitypeEnvMeasure (ζ : ι → PMF (List ι)) :
    IsProbabilityMeasure (multitypeEnvMeasure ζ) := by rw [multitypeEnvMeasure_def]; infer_instance
/-- Coordinate evaluation at `(u, i)` pushes `multitypeEnvMeasure ζ` to `(ζ i).toMeasure`. -/
theorem measurePreserving_eval_multitypeEnvMeasure (ζ : ι → PMF (List ι)) (p : List ℕ × ι) :
    MeasurePreserving (fun ω : MultitypeEnv ι ↦ ω p) (multitypeEnvMeasure ζ) (ζ p.2).toMeasure :=
  measurePreserving_eval_infinitePi (fun q : List ℕ × ι ↦ (ζ q.2).toMeasure) p
/-- Coordinate evaluations `(ω ↦ ω p)` are mutually independent under `multitypeEnvMeasure ζ`. -/
theorem iIndepFun_eval_multitypeEnvMeasure (ζ : ι → PMF (List ι)) :
    iIndepFun (fun p (ω : MultitypeEnv ι) ↦ ω p) (multitypeEnvMeasure ζ) :=
  iIndepFun_infinitePi (P := fun q : List ℕ × ι ↦ (ζ q.2).toMeasure)
    (X := fun _ w ↦ w) fun _ ↦ measurable_id

/-- Law of the multitype Bienaymé–Galton–Watson plane tree $\mathcal{T}^{(i_0)}$ with offspring
family $\zeta$ and root type $i_0$. -/
noncomputable def multitypeBGWMeasure (ζ : ι → PMF (List ι)) (i₀ : ι) :
    Measure (MultitypePlaneTree ι) := (multitypeEnvMeasure ζ).map (buildMultitypeTree i₀)
theorem multitypeBGWMeasure_def (ζ : ι → PMF (List ι)) (i₀ : ι) :
    multitypeBGWMeasure ζ i₀ = (multitypeEnvMeasure ζ).map (buildMultitypeTree i₀) := by rfl

end MeasurableEnv

section CountableBGW
variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma measurable_evalMultitypeLabel (i₀ : ι) (u : List ℕ) :
    Measurable fun ω : MultitypeEnv ι ↦ evalMultitypeLabel i₀ ω u := by
  induction u using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton v k ih =>
    intro s hs
    have hget_meas (j : ι) : Measurable fun ω : MultitypeEnv ι ↦ (ω (v, j))[k]? :=
      (Measurable.of_discrete (f := fun w : List ι ↦ w[k]?)).comp (measurable_pi_apply (v, j))
    have hpre : (fun ω : MultitypeEnv ι ↦ evalMultitypeLabel i₀ ω (v ++ [k])) ⁻¹' s =
        (((fun ω ↦ evalMultitypeLabel i₀ ω v) ⁻¹' {none}) ∩ {ω | (none : Option ι) ∈ s}) ∪
          ⋃ j : ι, (((fun ω ↦ evalMultitypeLabel i₀ ω v) ⁻¹' {some j}) ∩
            (fun ω ↦ (ω (v, j))[k]?) ⁻¹' s) := by
      ext ω; simp only [mem_preimage, evalMultitypeLabel_snoc, mem_union, mem_inter_iff,
        mem_singleton_iff, Set.mem_ofPred_eq, mem_iUnion]
      cases evalMultitypeLabel i₀ ω v <;> simp
    rw [hpre]
    exact ((ih Option.measurableSet_none).inter (MeasurableSet.const ((none : Option ι) ∈ s))).union
      (MeasurableSet.iUnion fun j ↦
        (ih (measurableSet_singleton_option (some j))).inter (hget_meas j hs))

/-- Measurability of `buildMultitypeTree i₀ : MultitypeEnv ι → MultitypePlaneTree ι` on a
countable type space with measurable singletons. -/
@[fun_prop] theorem measurable_buildMultitypeTree (i₀ : ι) : Measurable (buildMultitypeTree i₀) :=
  measurable_comap_iff.mpr (measurable_pi_iff.mpr (measurable_evalMultitypeLabel i₀))

/-- `multitypeBGWMeasure ζ i₀` is a probability measure on `MultitypePlaneTree ι`. -/
instance instIsProbabilityMeasureMultitypeBGWMeasure (ζ : ι → PMF (List ι)) (i₀ : ι) :
    IsProbabilityMeasure (multitypeBGWMeasure ζ i₀) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_buildMultitypeTree i₀).aemeasurable).mpr
    inferInstance

/-- Exact singleton probability of a finite multitype tree under `multitypeBGWMeasure ζ i₀`:
$\mathbb{P}(\mathcal{T}^{(i_0)} = T) = w_\zeta(T)$ if $\mathrm{rootType}(T) = i_0$, else $0$. -/
theorem multitypeBGWMeasure_singleton_finite [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (i₀ : ι) (T : FiniteMultitypeTree ι) :
    multitypeBGWMeasure ζ i₀ {T.toMultitypePlaneTree} =
      if T.rootType = i₀ then treeWeight ζ T else 0 := by
  rw [multitypeBGWMeasure_def,
    Measure.map_apply (measurable_buildMultitypeTree i₀) (measurableSet_singleton _)]
  split_ifs with hroot
  · let emb : {u // u ∈ T.vertices} → List ℕ × ι := fun u ↦ (u.1, T.vertexType u.1 u.2)
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
    let S : Finset (List ℕ × ι) := T.vertices.attach.image emb
    have hpre : buildMultitypeTree i₀ ⁻¹' {T.toMultitypePlaneTree} =
        Set.pi (S : Set (List ℕ × ι)) (fun p ↦ {T.childrenTypes p.1}) := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, MultitypePlaneTree.ext_iff,
        label_buildMultitypeTree, FiniteMultitypeTree.label_toMultitypePlaneTree, Set.mem_pi,
        Finset.mem_coe, S, Finset.mem_image, Finset.mem_attach, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
      refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
      · have hu_mem : u.1 ∈ (buildMultitypeTree i₀ ω).vertices := by
          rw [mem_vertices_buildMultitypeTree_iff, h u.1, T.label_isSome_iff]; exact u.2
        have hvt : (buildMultitypeTree i₀ ω).vertexType u.1 hu_mem = T.vertexType u.1 u.2 := by
          have h1 := (buildMultitypeTree i₀ ω).label_eq_some_vertexType hu_mem
          rw [label_buildMultitypeTree, h u.1, T.label_eq_some_vertexType u.2,
            Option.some.injEq] at h1; exact h1.symm
        have hc := childrenTypes_buildMultitypeTree i₀ ω hu_mem
        have heq_T : buildMultitypeTree i₀ ω = T.toMultitypePlaneTree :=
          MultitypePlaneTree.ext fun v ↦ by simp [h v]
        rw [hvt] at hc; rw [← hc, heq_T, T.childrenTypes_toMultitypePlaneTree]
      · induction u using List.reverseRecOn with
        | nil => rw [evalMultitypeLabel_nil, T.label_nil, hroot]
        | append_singleton v k ih =>
          rw [evalMultitypeLabel_snoc, ih]; by_cases hv : v ∈ T.vertices
          · rw [T.label_eq_some_vertexType hv]; have hω := h ⟨v, hv⟩; dsimp [emb] at hω
            change (ω (v, T.vertexType v hv))[k]? = T.label (v ++ [k])
            rw [hω, T.getElem?_childrenTypes]
          · rw [(T.label_eq_none_iff v).mpr hv]; change none = T.label (v ++ [k])
            rw [eq_comm, T.label_eq_none_iff (v ++ [k])]
            exact fun hvk ↦ hv (T.prefix_mem ⟨[k], rfl⟩ hvk)
    rw [hpre, multitypeEnvMeasure_def,
      Measure.infinitePi_pi _ fun p _ ↦ measurableSet_singleton (T.childrenTypes p.1)]
    dsimp [S]; rw [Finset.prod_image fun _ _ _ _ h ↦ hemb_inj h, treeWeight_def]
    exact Finset.prod_congr rfl fun u _ ↦
      (ζ (T.vertexType u.1 u.2)).toMeasure_apply_singleton _ (measurableSet_singleton _)
  · have hempty : buildMultitypeTree i₀ ⁻¹' {T.toMultitypePlaneTree} = ∅ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hEq; have hr := congrArg MultitypePlaneTree.rootType hEq
      rw [rootType_buildMultitypeTree, T.rootType_toMultitypePlaneTree] at hr; exact hroot hr.symm
    rw [hempty, measure_empty]

/-- Countable summation formula for the `multitypeBGWMeasure` probability of any property `P` of
finite multitype trees. -/
theorem multitypeBGWMeasure_setOf_finite_eq_tsum [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (i₀ : ι) (P : FiniteMultitypeTree ι → Prop) [DecidablePred P] :
    multitypeBGWMeasure ζ i₀
        {T | ∃ F : FiniteMultitypeTree ι, F.toMultitypePlaneTree = T ∧ P F} =
      ∑' F : FiniteMultitypeTree ι, if F.rootType = i₀ ∧ P F then treeWeight ζ F else 0 := by
  let S : FiniteMultitypeTree ι → Set (MultitypePlaneTree ι) :=
    fun F ↦ if P F then {F.toMultitypePlaneTree} else ∅
  have hU : {T | ∃ F : FiniteMultitypeTree ι, F.toMultitypePlaneTree = T ∧ P F} =
      ⋃ F : FiniteMultitypeTree ι, S F := by
    ext T; simp only [Set.mem_ofPred_eq, mem_iUnion, S]
    refine ⟨fun ⟨F, hFT, hPF⟩ ↦ ⟨F, by simp [hPF, hFT]⟩, fun ⟨F, hF⟩ ↦ ?_⟩
    by_cases hPF : P F
    · simp only [hPF, ↓reduceIte, mem_singleton_iff] at hF; exact ⟨F, hF.symm, hPF⟩
    · simp [hPF] at hF
  have hmeas (F : FiniteMultitypeTree ι) : MeasurableSet (S F) := by
    dsimp [S]; split_ifs; exacts [measurableSet_singleton _, MeasurableSet.empty]
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun F₁ F₂ hne ↦ by
    dsimp only [Function.onFun, S]
    by_cases h1 : P F₁ <;> by_cases h2 : P F₂
    · simp only [h1, h2, ↓reduceIte, Set.disjoint_singleton]
      exact fun h ↦ hne (FiniteMultitypeTree.toMultitypePlaneTree_injective h)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hU, measure_iUnion hdisj hmeas]; refine tsum_congr fun F ↦ ?_
  dsimp [S]; by_cases hPF : P F <;> by_cases hr : F.rootType = i₀ <;>
    simp [hPF, hr, multitypeBGWMeasure_singleton_finite]
end CountableBGW
/-- Concrete `Fin 2` word offspring distribution assigning probability $1/2$ to `[]` and $1/2$ to
`[0, 1]` for both parent types. -/
noncomputable def finTwoBalancedMultitype : Fin 2 → PMF (List (Fin 2)) :=
  fun _ ↦ PMF.ofFinset (fun w ↦ if w = [0, 1] ∨ w = [] then 2⁻¹ else 0) {[0, 1], []}
    (by rw [Finset.sum_pair (by decide)]; simp [ENNReal.inv_two_add_inv_two])
    (fun w hw ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; simp [hw])
@[simp, grind =] theorem finTwoBalancedMultitype_apply (i : Fin 2) (w : List (Fin 2)) :
    finTwoBalancedMultitype i w = if w = [0, 1] ∨ w = [] then 2⁻¹ else 0 := by
  simp [finTwoBalancedMultitype]
/-- Joint non-vacuity and sharpness benchmark on `Fin 2`: `finTwoBalancedMultitype` is
simultaneously nondegenerate, critical, irreducible, and has small exponential moments, whereas
`i ↦ PMF.pure [i]` is neither nondegenerate nor irreducible. -/
theorem finTwoBalancedMultitype_properties :
    (IsNondegenerateMultitype finTwoBalancedMultitype ∧
      IsCriticalMultitype finTwoBalancedMultitype ∧
      IsIrreducibleMultitype finTwoBalancedMultitype ∧
      HasSmallExpMomentsMultitype finTwoBalancedMultitype) ∧
    (¬ IsNondegenerateMultitype (fun i : Fin 2 ↦ PMF.pure [i]) ∧
      ¬ IsIrreducibleMultitype (fun i : Fin 2 ↦ PMF.pure [i])) := by
  have hsupp (i : Fin 2) {w : List (Fin 2)} (hw : w ∉ ({[0, 1], []} : Finset (List (Fin 2)))) :
      finTwoBalancedMultitype i w = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; simp [hw.1, hw.2]
  have hexp : HasSmallExpMomentsMultitype finTwoBalancedMultitype :=
    ⟨2, by norm_num, fun i ↦ summable_of_ne_finset_zero (s := {[0, 1], []}) fun w hw ↦ by
      simp [hsupp i hw]⟩
  have hM (i j : Fin 2) : multitypeMeanMatrix finTwoBalancedMultitype i j = 1 / 2 := by
    rw [multitypeMeanMatrix_apply, tsum_eq_sum (s := {[0, 1], []}) fun w hw ↦ by simp [hsupp i hw],
      Finset.sum_pair (by decide)]; fin_cases j <;> simp
  have hirr : IsIrreducibleMultitype finTwoBalancedMultitype :=
    (isIrreducibleMultitype_iff_exists_pow_pos _).mpr fun i j ↦ ⟨1, Nat.one_pos, by
      rw [pow_one, multitypeIncidenceMatrix_pos_iff]
      exact ⟨[0, 1], by fin_cases j <;> decide, by simp⟩⟩
  have hcrit : IsCriticalMultitype finTwoBalancedMultitype := by
    refine ⟨hexp.summable_multitypeMeanMatrix, Matrix.perronRoot_eq_of_isIrreducible_mulVec
      (hirr.isIrreducible_multitypeMeanMatrix hexp.summable_multitypeMeanMatrix) zero_le_one
      (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_⟩
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      mul_one]; rw [hM i 0, hM i 1]; norm_num
  have hnondeg : IsNondegenerateMultitype finTwoBalancedMultitype := ⟨0, [], by simp, by simp⟩
  have hnot_nondeg : ¬ IsNondegenerateMultitype (fun i : Fin 2 ↦ PMF.pure [i]) := by
    rintro ⟨i, w, hlen, hw⟩; rw [PMF.pure_apply] at hw
    split_ifs at hw with heq; · subst heq; simp at hlen
    · exact hw rfl
  have hnot_irr : ¬ IsIrreducibleMultitype (fun i : Fin 2 ↦ PMF.pure [i]) := by
    rw [isIrreducibleMultitype_iff_exists_pow_pos]; intro h; obtain ⟨p, _, hpos⟩ := h 0 1
    have hdiag : multitypeIncidenceMatrix (fun i : Fin 2 ↦ PMF.pure [i]) = 1 := by
      classical ext a b; dsimp [multitypeIncidenceMatrix]; fin_cases a <;> fin_cases b <;> simp
    rw [hdiag, one_pow] at hpos; simp at hpos
  exact ⟨⟨hnondeg, hcrit, hirr, hexp⟩, ⟨hnot_nondeg, hnot_irr⟩⟩
end BGWMeasure
end ProbabilityTheory
