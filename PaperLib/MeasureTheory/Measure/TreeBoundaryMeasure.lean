module

public import PaperLib.SetTheory.Descriptive.PrunedTree
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.SetTheory.Descriptive.Tree
public import TauCeti.Topology.Instances.CantorSpace
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# Borel Measures on the Boundary of a Finitely Branching Tree

This file develops the combinatorial level structure, word-cylinder semiring, compact
second-countable Borel topology, and Carathéodory extension of consistent nonnegative node masses
to finite Borel measures on the infinite-path boundary `TreeBoundary T` of a finitely branching
descriptive tree `T : Descriptive.tree α`.

## Main definitions

* `Descriptive.Tree.root`: the root node `[]` of a nonempty tree `T`.
* `Descriptive.Tree.children`: the finite set of immediate one-letter extensions of a node in a
  finitely branching tree `T`.
* `Descriptive.Tree.level`: the finite set of nodes of length `n` in `T`.
* `Descriptive.Tree.TreeBoundary`: the infinite-path boundary `body T` as a type.
* `Descriptive.Tree.TreeBoundary.cylinder`: the word cylinder in `TreeBoundary T` determined by a
  node `w : T`.
* `Descriptive.Tree.boundaryMeasureOfConsistent`: the unique finite Borel measure on
  `TreeBoundary T` assigning mass `ENNReal.ofReal (wMass w)` to each cylinder
  `TreeBoundary.cylinder T w` for any nonnegative node-mass function `wMass : T → ℝ` satisfying the
  child-splitting identity.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set Finset MeasureTheory
open scoped ENNReal Function NNReal Topology

namespace Descriptive.Tree

universe u

variable {α : Type u}

/-! ### Root, children, and depth levels -/

/-- The root node `[]` of a descriptive tree `T` containing the empty word. -/
def root (T : tree α) (hroot : ([] : List α) ∈ T) : T :=
  ⟨[], hroot⟩

/-- The underlying word of the root node is the empty list. -/
@[simp]
theorem root_coe (T : tree α) (hroot : ([] : List α) ∈ T) :
    (root T hroot : List α) = [] := by
  rfl

/-- The root node has length zero. -/
theorem length_root (T : tree α) (hroot : ([] : List α) ∈ T) :
    (root T hroot).1.length = 0 := by
  rfl

private theorem finite_children_set (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (w : T) :
    {v : T | ∃ a : α, v.1 = w.1 ++ [a]}.Finite := by
  refine (((hfin w.1 w.2).image (fun a ↦ w.1 ++ [a])).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro v ⟨a, ha⟩
  exact ⟨a, by change w.1 ++ [a] ∈ T; rw [← ha]; exact v.2, ha.symm⟩

/-- The finite set of immediate one-letter children of a node `w : T` in a finitely branching
tree `T`. -/
noncomputable def children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (w : T) : Finset ↥T :=
  (finite_children_set T hfin w).toFinset

/-- A node `v : T` belongs to `children T hfin w` iff `v` extends `w` by a single letter. -/
@[simp]
theorem mem_children_iff (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w v : T} :
    v ∈ children T hfin w ↔ ∃ a : α, v.1 = w.1 ++ [a] :=
  Set.Finite.mem_toFinset (finite_children_set T hfin w)

/-- Every child of `w` has length `w.1.length + 1`. -/
theorem length_of_mem_children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w v : T}
    (hv : v ∈ children T hfin w) : v.1.length = w.1.length + 1 := by
  rcases (mem_children_iff T hfin).mp hv with ⟨a, ha⟩
  simp [ha]

/-- Truncating any child of `w` to length `w.1.length` recovers `w`. -/
theorem take_of_mem_children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w v : T}
    (hv : v ∈ children T hfin w) : v.1.take w.1.length = w.1 := by
  rcases (mem_children_iff T hfin).mp hv with ⟨a, ha⟩
  simp [ha]

/-- A node `v : T` is a child of `w` iff `v` has length `w.1.length + 1` and prefix `w`. -/
theorem mem_children_iff_length_and_take (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w v : T} :
    v ∈ children T hfin w ↔ v.1.length = w.1.length + 1 ∧ v.1.take w.1.length = w.1 := by
  refine ⟨fun hv ↦ ⟨length_of_mem_children T hfin hv, take_of_mem_children T hfin hv⟩, ?_⟩
  rintro ⟨hlen, htake⟩
  rw [mem_children_iff]
  have hlt : w.1.length < v.1.length := by omega
  refine ⟨v.1[w.1.length]'hlt, ?_⟩
  have hdrop : v.1.drop w.1.length = [v.1[w.1.length]'hlt] := by
    have hdl : (v.1.drop w.1.length).length = 1 := by simp [hlen]
    rcases List.length_eq_one_iff.mp hdl with ⟨b, hb⟩
    have h0 : (v.1.drop w.1.length)[0]'(by simp [hb]) = b := by simp [hb]
    rw [List.getElem_drop] at h0
    simpa [hb] using congrArg (fun x ↦ [x]) h0.symm
  calc
    v.1 = v.1.take w.1.length ++ v.1.drop w.1.length := (List.take_append_drop _ _).symm
    _ = w.1 ++ [v.1[w.1.length]'hlt] := by rw [htake, hdrop]

/-- Distinct nodes in `T` have disjoint child sets. -/
theorem disjoint_children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w₁ w₂ : T} (hne : w₁ ≠ w₂) :
    Disjoint (children T hfin w₁) (children T hfin w₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases (mem_children_iff T hfin).mp hv₁ with ⟨a₁, ha₁⟩
  rcases (mem_children_iff T hfin).mp hv₂ with ⟨a₂, ha₂⟩
  have heq : w₁.1 ++ [a₁] = w₂.1 ++ [a₂] := ha₁.symm.trans ha₂
  have hw : w₁.1 = w₂.1 := (List.append_inj_left' heq (by simp))
  exact hne (Subtype.ext hw)

/-- The child-set map `children T hfin` is pairwise disjoint across all nodes of `T`. -/
theorem pairwise_disjoint_children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    Pairwise (Disjoint on children T hfin) :=
  fun _ _ hne ↦ disjoint_children T hfin hne

/-- The child-set map `children T hfin` is pairwise disjoint on any set `s : Set ↥T`. -/
theorem pairwiseDisjoint_children_of_set (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (s : Set ↥T) :
    s.PairwiseDisjoint (children T hfin) :=
  fun _ _ _ _ hne ↦ disjoint_children T hfin hne

/-- The `n`-th depth level of a finitely branching tree `T`, defined inductively by taking
disjoint unions of child sets starting from `{root T hroot}`. -/
noncomputable def level (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) : ℕ → Finset ↥T
  | 0 => {root T hroot}
  | n + 1 =>
    (level T hroot hfin n).disjiUnion (children T hfin)
      (pairwiseDisjoint_children_of_set T hfin _)

/-- Level `0` consists solely of the root node. -/
@[simp]
theorem level_zero (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    level T hroot hfin 0 = {root T hroot} := by
  rfl

/-- Level `n + 1` is the disjoint union of the child sets of nodes at level `n`. -/
theorem level_succ_eq_disjiUnion (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (n : ℕ) :
    level T hroot hfin (n + 1) =
      (level T hroot hfin n).disjiUnion (children T hfin)
        (pairwiseDisjoint_children_of_set T hfin _) := by
  rfl

/-- Over an alphabet with decidable equality, level `n + 1` is the `Finset.biUnion` of child
sets of nodes at level `n`. -/
theorem level_succ [DecidableEq α] (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (n : ℕ) :
    level T hroot hfin (n + 1) = (level T hroot hfin n).biUnion (children T hfin) :=
  Finset.disjiUnion_eq_biUnion _ _ _

/-- A node lies in level `n + 1` iff it is a child of some node in level `n`. -/
theorem mem_level_succ (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {n : ℕ} {v : T} :
    v ∈ level T hroot hfin (n + 1) ↔ ∃ w ∈ level T hroot hfin n, v ∈ children T hfin w :=
  Finset.mem_disjiUnion

/-- A node `w : T` belongs to `level T hroot hfin n` iff `w.1.length = n`. -/
@[simp]
theorem mem_level_iff (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {n : ℕ} {w : T} :
    w ∈ level T hroot hfin n ↔ w.1.length = n := by
  induction n generalizing w with
  | zero =>
    rw [level_zero, Finset.mem_singleton]
    constructor
    · rintro rfl
      rfl
    · intro hlen
      exact Subtype.ext (List.length_eq_zero_iff.mp hlen)
  | succ n ih =>
    rw [mem_level_succ]
    constructor
    · rintro ⟨u, hu, hwu⟩
      rw [length_of_mem_children T hfin hwu, ih.mp hu]
    · intro hlen
      have hne : w.1 ≠ [] := by
        intro hnil
        simp [hnil] at hlen
      have hdrop : w.1.dropLast ++ [w.1.getLast hne] = w.1 :=
        List.dropLast_append_getLast hne
      have huT : w.1.dropLast ∈ T := mem_of_append (hdrop.symm ▸ w.2)
      refine ⟨⟨w.1.dropLast, huT⟩, ih.mpr ?_, (mem_children_iff T hfin).mpr ⟨w.1.getLast hne, ?_⟩⟩
      · simp [hlen]
      · exact hdrop.symm

/-- Summing a function over level `n + 1` factors as a double sum over level `n` and the
children of each level-`n` node. -/
theorem sum_level_succ {M : Type*} [AddCommMonoid M] (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (n : ℕ) (f : T → M) :
    ∑ v ∈ level T hroot hfin (n + 1), f v =
      ∑ w ∈ level T hroot hfin n, ∑ v ∈ children T hfin w, f v := by
  rw [level_succ_eq_disjiUnion, Finset.sum_disjiUnion]

/-- Every nonempty finitely branching descriptive tree has countably many nodes. -/
theorem instCountableCoeSort (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) : Countable T := by
  have huniv : (Set.univ : Set ↥T) = ⋃ n : ℕ, (level T hroot hfin n : Set ↥T) := by
    ext w
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, true_iff]
    exact ⟨w.1.length, (mem_level_iff T hroot hfin).mpr rfl⟩
  have hcnt : (Set.univ : Set ↥T).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun n ↦ (level T hroot hfin n).countable_toSet
  exact Set.countable_univ_iff.mp hcnt

/-! ### Path boundary and word cylinders -/

/-- The infinite-path boundary of a descriptive tree `T`, packaged as a type from `body T`. -/
@[expose]
def TreeBoundary (T : tree α) : Type u :=
  body T

/-- The underlying infinite sequence `ℕ → α` of a boundary point `ω : TreeBoundary T`. -/
def TreeBoundary.toFun (T : tree α) (ω : TreeBoundary T) : ℕ → α :=
  ω.1

/-- The underlying sequence of a boundary point lies in `body T`. -/
theorem TreeBoundary.toFun_mem_body (T : tree α) (ω : TreeBoundary T) :
    TreeBoundary.toFun T ω ∈ body T :=
  ω.2

/-- Two points of `TreeBoundary T` are equal iff their underlying sequences are equal. -/
@[ext]
theorem TreeBoundary.ext {T : tree α} {ω₁ ω₂ : TreeBoundary T}
    (h : TreeBoundary.toFun T ω₁ = TreeBoundary.toFun T ω₂) : ω₁ = ω₂ :=
  Subtype.ext h

/-- The underlying-sequence map `TreeBoundary.toFun T` is injective. -/
theorem TreeBoundary.toFun_injective (T : tree α) :
    Function.Injective (TreeBoundary.toFun T) :=
  Subtype.val_injective

/-- The range of `TreeBoundary.toFun T` is `body T`. -/
theorem range_treeBoundary_toFun (T : tree α) :
    Set.range (TreeBoundary.toFun T) = body T :=
  Subtype.range_coe

/-- The word cylinder in `TreeBoundary T` determined by a node `w : T`. -/
def TreeBoundary.cylinder (T : tree α) (w : T) : Set (TreeBoundary T) :=
  TreeBoundary.toFun T ⁻¹' PiNat.wordCylinder w.1

open TreeBoundary in
/-- `TreeBoundary.cylinder T w` is the preimage of `PiNat.wordCylinder w.1` under
`TreeBoundary.toFun T`. -/
theorem cylinder_eq_preimage_wordCylinder (T : tree α) (w : T) :
    cylinder T w = TreeBoundary.toFun T ⁻¹' PiNat.wordCylinder w.1 := by
  rfl

/-- `TreeBoundary.cylinder T w` consists of the boundary paths whose prefix of length `w.1.length`
is `w.1`. -/
theorem TreeBoundary.cylinder_def (T : tree α) (w : T) :
    TreeBoundary.cylinder T w =
      {ω : TreeBoundary T | seqPrefix (TreeBoundary.toFun T ω) w.1.length = w.1} := by
  ext ω
  exact Descriptive.mem_wordCylinder_iff_seqPrefix_eq

/-- Membership in `TreeBoundary.cylinder T w` reduces to membership of `TreeBoundary.toFun T ω` in
`PiNat.wordCylinder w.1`. -/
@[simp]
theorem TreeBoundary.mem_cylinder_iff {T : tree α} {w : T} {ω : TreeBoundary T} :
    ω ∈ TreeBoundary.cylinder T w ↔ TreeBoundary.toFun T ω ∈ PiNat.wordCylinder w.1 := by
  rfl

open TreeBoundary

/-- The cylinder of the root node is the entire boundary `TreeBoundary T`. -/
@[simp]
theorem cylinder_root (T : tree α) (hroot : ([] : List α) ∈ T) :
    cylinder T (root T hroot) = Set.univ := by
  rw [cylinder_eq_preimage_wordCylinder, root_coe, PiNat.wordCylinder_nil, Set.preimage_univ]

/-- If `w` is a prefix of `v` via `v.1.take w.1.length = w.1`, then
`cylinder T v ⊆ cylinder T w`. -/
theorem cylinder_subset_of_take_eq {T : tree α} {w v : T}
    (h : v.1.take w.1.length = w.1) : cylinder T v ⊆ cylinder T w := by
  have hpre : w.1 <+: v.1 := by
    rw [← h]
    exact List.take_prefix _ _
  exact Set.preimage_mono hpre.wordCylinder_subset

/-- The cylinder of any child of `w` is a subset of `cylinder T w`. -/
theorem cylinder_subset_of_mem_children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w v : T}
    (hv : v ∈ children T hfin w) : cylinder T v ⊆ cylinder T w :=
  cylinder_subset_of_take_eq (take_of_mem_children T hfin hv)

/-- The cylinder of a node `w` is the union of the cylinders of its children. -/
theorem cylinder_eq_biUnion_children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (w : T) :
    cylinder T w = ⋃ v ∈ children T hfin w, cylinder T v := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun v hv ↦
    cylinder_subset_of_mem_children T hfin hv)
  intro ω hω
  have hpref : seqPrefix (TreeBoundary.toFun T ω) w.1.length = w.1 :=
    Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hω
  let v : T := ⟨seqPrefix (TreeBoundary.toFun T ω) (w.1.length + 1),
    (mem_body_iff.mp (TreeBoundary.toFun_mem_body T ω)) (w.1.length + 1)⟩
  refine Set.mem_iUnion₂.mpr ⟨v, ?_, ?_⟩
  · rw [mem_children_iff]
    refine ⟨TreeBoundary.toFun T ω w.1.length, ?_⟩
    simp only [v, seqPrefix_succ, hpref]
  · rw [mem_cylinder_iff, Descriptive.mem_wordCylinder_iff_seqPrefix_eq]
    simp [v]

/-- Distinct nodes of the same length determine disjoint cylinders. -/
theorem disjoint_cylinder_of_ne_of_length_eq {T : tree α} {w₁ w₂ : T}
    (hlen : w₁.1.length = w₂.1.length) (hne : w₁ ≠ w₂) :
    Disjoint (cylinder T w₁) (cylinder T w₂) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  have hp₁ : seqPrefix (TreeBoundary.toFun T ω) w₁.1.length = w₁.1 :=
    Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp h₁
  have hp₂ : seqPrefix (TreeBoundary.toFun T ω) w₂.1.length = w₂.1 :=
    Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp h₂
  apply hne
  apply Subtype.ext
  rw [← hp₁, hlen, hp₂]

/-- Distinct children of the same node determine disjoint cylinders. -/
theorem disjoint_cylinder_of_mem_children (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w v₁ v₂ : T}
    (hv₁ : v₁ ∈ children T hfin w) (hv₂ : v₂ ∈ children T hfin w) (hne : v₁ ≠ v₂) :
    Disjoint (cylinder T v₁) (cylinder T v₂) :=
  disjoint_cylinder_of_ne_of_length_eq
    ((length_of_mem_children T hfin hv₁).trans (length_of_mem_children T hfin hv₂).symm) hne

/-- The cylinders of nodes of a fixed length `n` are pairwise disjoint. -/
theorem pairwise_disjoint_cylinder_of_length (T : tree α) (n : ℕ) :
    Set.PairwiseDisjoint {w : T | w.1.length = n} (cylinder T) :=
  fun _ hw₁ _ hw₂ hne ↦ disjoint_cylinder_of_ne_of_length_eq (hw₁.trans hw₂.symm) hne

/-- For every depth `n`, the cylinders of nodes at level `n` cover `TreeBoundary T`. -/
theorem iUnion_cylinder_level (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (n : ℕ) :
    (⋃ w ∈ level T hroot hfin n, cylinder T w) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun ω ↦ ?_
  let w : T := ⟨seqPrefix (TreeBoundary.toFun T ω) n,
    (mem_body_iff.mp (TreeBoundary.toFun_mem_body T ω)) n⟩
  refine Set.mem_iUnion₂.mpr ⟨w, (mem_level_iff T hroot hfin).mpr (length_seqPrefix _ n), ?_⟩
  rw [mem_cylinder_iff, Descriptive.mem_wordCylinder_iff_seqPrefix_eq]
  simp [w]

/-- Two cylinders with nonempty intersection are comparable, so their intersection equals one of
the two cylinders. -/
theorem cylinder_inter_cylinder_of_nonempty {T : tree α} {w₁ w₂ : T}
    (h : (cylinder T w₁ ∩ cylinder T w₂).Nonempty) :
    cylinder T w₁ ∩ cylinder T w₂ = cylinder T w₁ ∨
      cylinder T w₁ ∩ cylinder T w₂ = cylinder T w₂ := by
  rcases h with ⟨ω, h₁, h₂⟩
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder h₁ h₂ with hpre | hpre
  · right
    exact Set.inter_eq_right.mpr (Set.preimage_mono hpre.wordCylinder_subset)
  · left
    exact Set.inter_eq_left.mpr (Set.preimage_mono hpre.wordCylinder_subset)

/-- The collection of word cylinders in `TreeBoundary T` is a π-system. -/
theorem isPiSystem_range_cylinder (T : tree α) :
    IsPiSystem (Set.range (cylinder T)) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
  rcases cylinder_inter_cylinder_of_nonempty hne with h | h
  · exact ⟨w₁, h.symm⟩
  · exact ⟨w₂, h.symm⟩

/-- Inserting `∅` into the collection of word cylinders preserves the π-system property. -/
theorem isPiSystem_range_cylinder_insert_empty (T : tree α) :
    IsPiSystem (insert ∅ (Set.range (cylinder T))) := by
  rintro s (rfl | hs) t (rfl | ht) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · exact Set.mem_insert_of_mem _ (isPiSystem_range_cylinder T s hs t ht hne)

private theorem sdiff_cylinder_eq_sUnion_of_prefix (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    ∀ k : ℕ, ∀ w₁ w₂ : T, w₁.1 <+: w₂.1 → w₂.1.length - w₁.1.length = k →
      ∃ I : Finset (Set (TreeBoundary T)),
        ↑I ⊆ insert ∅ (Set.range (cylinder T)) ∧
        (∀ A ∈ I, A ⊆ cylinder T w₁) ∧
        Set.PairwiseDisjoint (I : Set (Set (TreeBoundary T))) id ∧
        cylinder T w₁ \ cylinder T w₂ = ⋃₀ ↑I := by
  classical
  intro k
  induction k with
  | zero =>
    intro w₁ w₂ hpre hk
    have hlen : w₁.1.length = w₂.1.length :=
      le_antisymm hpre.length_le (Nat.sub_eq_zero_iff_le.mp hk)
    have hweq : w₁ = w₂ := Subtype.ext (hpre.eq_of_length hlen)
    refine ⟨∅, by simp, by simp, by simp, ?_⟩
    simp [hweq]
  | succ k ih =>
    intro w₁ w₂ hpre hk
    have hlt : w₁.1.length < w₂.1.length := by omega
    let u : T := ⟨w₂.1.take (w₁.1.length + 1), take_mem w₂⟩
    have hu_len : u.1.length = w₁.1.length + 1 := by
      simp [u, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    have hu_take : u.1.take w₁.1.length = w₁.1 := by
      have h1 : w₂.1.take w₁.1.length = w₁.1 := by
        rcases hpre with ⟨t, ht⟩
        rw [← ht]
        exact List.take_left
      simpa [u, List.take_take, Nat.min_eq_left (Nat.le_succ _)] using h1
    have hu_child : u ∈ children T hfin w₁ :=
      (mem_children_iff_length_and_take T hfin).mpr ⟨hu_len, hu_take⟩
    have hu_pre : u.1 <+: w₂.1 := List.take_prefix _ _
    have hu_diff : w₂.1.length - u.1.length = k := by omega
    rcases ih u w₂ hu_pre hu_diff with ⟨Iu, hIu_mem, hIu_sub, hIu_disj, hIu_eq⟩
    let J : Finset (Set (TreeBoundary T)) :=
      ((children T hfin w₁).erase u).image (cylinder T)
    refine ⟨Iu ∪ J, ?_, ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with hAu | hAJ
      · exact hIu_mem hAu
      · rcases Finset.mem_image.mp hAJ with ⟨v, -, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨v, rfl⟩
    · intro A hA
      rcases Finset.mem_union.mp hA with hAu | hAJ
      · exact (hIu_sub A hAu).trans (cylinder_subset_of_mem_children T hfin hu_child)
      · rcases Finset.mem_image.mp hAJ with ⟨v, hv, rfl⟩
        exact cylinder_subset_of_mem_children T hfin (Finset.mem_of_mem_erase hv)
    · intro A hA B hB hAB
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with hAu | hAJ <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hB) with hBu | hBJ
      · exact hIu_disj hAu hBu hAB
      · rcases Finset.mem_image.mp hBJ with ⟨v, hv, rfl⟩
        exact (disjoint_cylinder_of_mem_children T hfin hu_child
          (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm).mono_left (hIu_sub A hAu)
      · rcases Finset.mem_image.mp hAJ with ⟨v, hv, rfl⟩
        exact (disjoint_cylinder_of_mem_children T hfin
          (Finset.mem_of_mem_erase hv) hu_child (Finset.ne_of_mem_erase hv)).mono_right
          (hIu_sub B hBu)
      · rcases Finset.mem_image.mp hAJ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hBJ with ⟨v₂, hv₂, rfl⟩
        have hvne : v₁ ≠ v₂ := fun h ↦ hAB (congrArg (cylinder T) h)
        exact disjoint_cylinder_of_mem_children T hfin
          (Finset.mem_of_mem_erase hv₁) (Finset.mem_of_mem_erase hv₂) hvne
    · have hsub_w₂ : cylinder T w₂ ⊆ cylinder T u :=
        Set.preimage_mono hu_pre.wordCylinder_subset
      rw [Finset.coe_union, Set.sUnion_union, ← hIu_eq]
      ext ω
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_sUnion, Finset.mem_coe, J,
        Finset.mem_image, Finset.mem_erase, exists_exists_and_eq_and]
      constructor
      · rintro ⟨hω₁, hω₂⟩
        rw [cylinder_eq_biUnion_children T hfin w₁, Set.mem_iUnion₂] at hω₁
        rcases hω₁ with ⟨v, hv, hωv⟩
        by_cases hvu : v = u
        · exact Or.inl ⟨hvu ▸ hωv, hω₂⟩
        · exact Or.inr ⟨v, ⟨hvu, hv⟩, hωv⟩
      · rintro (⟨hωu, hω₂⟩ | ⟨v, ⟨hvu, hv⟩, hωv⟩)
        · exact ⟨cylinder_subset_of_mem_children T hfin hu_child hωu, hω₂⟩
        · refine ⟨cylinder_subset_of_mem_children T hfin hv hωv, fun hω₂ ↦ ?_⟩
          exact Set.disjoint_left.mp
            (disjoint_cylinder_of_mem_children T hfin hv hu_child hvu) hωv (hsub_w₂ hω₂)

/-- For a finitely branching tree `T`, the family of word cylinders together with `∅` forms a
set semiring on `TreeBoundary T`. -/
theorem isSetSemiring_cylinder_insert_empty (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    IsSetSemiring (insert ∅ (Set.range (cylinder T))) where
  empty_mem := Set.mem_insert _ _
  inter_mem s hs t ht := by
    by_cases hne : (s ∩ t).Nonempty
    · exact isPiSystem_range_cylinder_insert_empty T s hs t ht hne
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.mem_insert _ _
  sdiff_eq_sUnion' s hs t ht := by
    rcases hs with rfl | ⟨w₁, rfl⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · by_cases hne : (cylinder T w₁ ∩ t).Nonempty
      · rcases ht with rfl | ⟨w₂, rfl⟩
        · simp at hne
        · rcases hne with ⟨ω, h₁, h₂⟩
          rcases PiNat.prefix_or_prefix_of_mem_wordCylinder h₁ h₂ with hpre | hpre
          · rcases sdiff_cylinder_eq_sUnion_of_prefix T hfin
              (w₂.1.length - w₁.1.length) w₁ w₂ hpre rfl with ⟨I, hI_mem, -, hI_disj, hI_eq⟩
            exact ⟨I, hI_mem, hI_disj, hI_eq⟩
          · refine ⟨∅, by simp, by simp, ?_⟩
            have hsub : cylinder T w₁ ⊆ cylinder T w₂ :=
              Set.preimage_mono hpre.wordCylinder_subset
            simp [Set.sdiff_eq_empty.mpr hsub]
      · refine ⟨{cylinder T w₁}, ?_, by simp, ?_⟩
        · simp
        · rw [Finset.coe_singleton, Set.sUnion_singleton]
          exact (Set.disjoint_iff_inter_eq_empty.mpr
            (Set.not_nonempty_iff_eq_empty.mp hne)).sdiff_eq_left

private def InfiniteBelow (T : tree α) (u : T) : Prop :=
  ∀ k : ℕ, ∃ v : T, v.1.length = u.1.length + k ∧ u.1 <+: v.1

private theorem exists_child_infiniteBelow (T : tree α)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {u : T} (hu : InfiniteBelow T u) :
    ∃ c ∈ children T hfin u, InfiniteBelow T c := by
  by_contra hnone
  simp only [InfiniteBelow, not_exists, not_and, not_forall] at hnone
  have hbound : ∀ c ∈ children T hfin u,
      ∃ k : ℕ, ∀ v : T, v.1.length = c.1.length + k → ¬ c.1 <+: v.1 := by
    intro c hc
    rcases hnone c hc with ⟨k, hk⟩
    exact ⟨k, fun v hv hpre ↦ hk v hv hpre⟩
  choose K hK using hbound
  let M : ℕ := (children T hfin u).attach.sup fun c ↦ K c.1 c.2
  rcases hu (M + 1) with ⟨v, hvlen, hupre⟩
  let c : T := ⟨v.1.take (u.1.length + 1), take_mem v⟩
  have hc_len : c.1.length = u.1.length + 1 := by
    simp [c, Nat.min_eq_left (by omega : u.1.length + 1 ≤ v.1.length)]
  have hc_take : c.1.take u.1.length = u.1 := by
    have h1 : v.1.take u.1.length = u.1 := by
      rcases hupre with ⟨t, ht⟩
      rw [← ht]
      exact List.take_left
    simpa [c, List.take_take, Nat.min_eq_left (Nat.le_succ _)] using h1
  have hc_mem : c ∈ children T hfin u :=
    (mem_children_iff_length_and_take T hfin).mpr ⟨hc_len, hc_take⟩
  have hKM : K c hc_mem ≤ M :=
    Finset.le_sup (f := fun x : {x // x ∈ children T hfin u} ↦ K x.1 x.2)
      (Finset.mem_attach _ ⟨c, hc_mem⟩)
  let v' : T := ⟨v.1.take (c.1.length + K c hc_mem), take_mem v⟩
  have hv'_len : v'.1.length = c.1.length + K c hc_mem := by
    simp [v', Nat.min_eq_left (by omega : c.1.length + K c hc_mem ≤ v.1.length)]
  have hc_pre : c.1 <+: v'.1 := by
    have htake' : v'.1.take c.1.length = c.1 := by
      simp [v', c, List.take_take, hc_len]
    rw [← htake']
    exact List.take_prefix _ _
  exact hK c hc_mem v' hv'_len hc_pre

/-- **König's lemma for empty cylinders**: if `cylinder T w = ∅` in a finitely branching tree `T`,
then some depth level `n ≥ w.1.length` contains no extensions of `w`. -/
theorem exists_level_disjoint_of_cylinder_empty (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) {w : T}
    (hempty : cylinder T w = ∅) :
    ∃ n : ℕ, w.1.length ≤ n ∧ ∀ v ∈ level T hroot hfin n, ¬ w.1 <+: v.1 := by
  by_contra hcontra
  push Not at hcontra
  have hw_inf : InfiniteBelow T w := by
    intro k
    rcases hcontra (w.1.length + k) (Nat.le_add_right _ _) with ⟨v, hv, hpre⟩
    exact ⟨v, (mem_level_iff T hroot hfin).mp hv, hpre⟩
  let step : {u : T // InfiniteBelow T u} → {u : T // InfiniteBelow T u} := fun u ↦
    let h := exists_child_infiniteBelow T hfin u.2
    ⟨h.choose, h.choose_spec.2⟩
  let f : ℕ → {u : T // InfiniteBelow T u} := fun n ↦ Nat.rec ⟨w, hw_inf⟩ (fun _ cur ↦ step cur) n
  have hf_child : ∀ n : ℕ, (f (n + 1)).1 ∈ children T hfin (f n).1 := fun n ↦
    (exists_child_infiniteBelow T hfin (f n).2).choose_spec.1
  have hf_len : ∀ n : ℕ, (f n).1.1.length = w.1.length + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [length_of_mem_children T hfin (hf_child n), ih]
      omega
  have hf_take : ∀ m n : ℕ, m ≤ n → (f n).1.1.take (w.1.length + m) = (f m).1.1 := by
    intro m n hmn
    induction n with
    | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm
      simp [f]
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · simp [hf_len]
      · have h1 : (f (n + 1)).1.1.take (w.1.length + n) = (f n).1.1 := by
          rw [← hf_len n]
          exact take_of_mem_children T hfin (hf_child n)
        have h2 : w.1.length + m ≤ w.1.length + n := by omega
        calc
          (f (n + 1)).1.1.take (w.1.length + m)
              = ((f (n + 1)).1.1.take (w.1.length + n)).take (w.1.length + m) := by
                rw [List.take_take, Nat.min_eq_left h2]
          _ = (f n).1.1.take (w.1.length + m) := by rw [h1]
          _ = (f m).1.1 := ih (Nat.le_of_lt_succ hlt)
  have hfi : ∀ i : ℕ, i < (f (i + 1)).1.1.length := fun i ↦ by
    have hlen := hf_len (i + 1)
    omega
  let x : ℕ → α := fun i ↦ (f (i + 1)).1.1[i]'(hfi i)
  have hx_pref : ∀ n : ℕ, seqPrefix x (w.1.length + n) = (f n).1.1 := by
    intro n
    apply List.ext_getElem
    · rw [length_seqPrefix, hf_len]
    · intro i hi₁ hi₂
      rw [getElem_seqPrefix]
      have hlt : i < w.1.length + n := by simpa [hf_len] using hi₂
      have hle : n ≤ i + 1 ∨ i + 1 ≤ n := le_total n (i + 1)
      rcases hle with h | h
      · have htk := hf_take n (i + 1) h
        have hget := congrArg (fun l : List α ↦ l[i]?) htk
        simp only [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hi₂,
          List.getElem?_eq_getElem (hfi i)] at hget
        exact Option.some.inj hget
      · have htk := hf_take (i + 1) n h
        have hget := congrArg (fun l : List α ↦ l[i]?) htk
        have hi' : i < w.1.length + (i + 1) := by omega
        simp only [List.getElem?_take_of_lt hi', List.getElem?_eq_getElem hi₂,
          List.getElem?_eq_getElem (hfi i)] at hget
        exact (Option.some.inj hget).symm
  have hx_body : x ∈ body T := by
    rw [mem_body_iff]
    intro n
    have hpre : seqPrefix x n <+: seqPrefix x (w.1.length + n) :=
      seqPrefix_prefix_of_le x (Nat.le_add_left n w.1.length)
    rw [hx_pref n] at hpre
    exact mem_of_prefix hpre (f n).1.2
  let ω : TreeBoundary T := ⟨x, hx_body⟩
  have hmem : ω ∈ cylinder T w := by
    rw [mem_cylinder_iff, Descriptive.mem_wordCylinder_iff_seqPrefix_eq]
    simpa [ω, TreeBoundary.toFun, f] using hx_pref 0
  rw [hempty] at hmem
  exact hmem

/-! ### Topology, compactness, second countability, and Borel structure -/

/-- The subspace topology on `TreeBoundary T` inherited from `body T ⊆ (ℕ → α)`. -/
instance instTopologicalSpaceTreeBoundary (T : tree α) [TopologicalSpace α] :
    TopologicalSpace (TreeBoundary T) :=
  inferInstanceAs (TopologicalSpace (body T))

/-- The underlying-sequence map `TreeBoundary.toFun T` is topologically inducing. -/
theorem isInducing_treeBoundary_toFun (T : tree α) [TopologicalSpace α] :
    Topology.IsInducing (TreeBoundary.toFun T) :=
  Topology.IsInducing.subtypeVal

/-- The underlying-sequence map `TreeBoundary.toFun T` is a topological embedding. -/
theorem isEmbedding_treeBoundary_toFun (T : tree α) [TopologicalSpace α] :
    Topology.IsEmbedding (TreeBoundary.toFun T) :=
  Topology.IsEmbedding.subtypeVal

/-- The underlying-sequence map `TreeBoundary.toFun T` is continuous. -/
theorem continuous_treeBoundary_toFun (T : tree α) [TopologicalSpace α] :
    Continuous (TreeBoundary.toFun T) :=
  continuous_subtype_val

/-- Over a discrete alphabet, `TreeBoundary T` is Hausdorff. -/
instance instT2SpaceTreeBoundary (T : tree α) [TopologicalSpace α] [DiscreteTopology α] :
    T2Space (TreeBoundary T) :=
  inferInstanceAs (T2Space (body T))

/-- Over a discrete alphabet, every word cylinder in `TreeBoundary T` is open. -/
theorem TreeBoundary.isOpen_cylinder (T : tree α) [TopologicalSpace α] [DiscreteTopology α]
    (w : T) : IsOpen (cylinder T w) :=
  (PiNat.isOpen_wordCylinder w.1).preimage (continuous_treeBoundary_toFun T)

/-- Over a discrete alphabet, every word cylinder in `TreeBoundary T` is closed. -/
theorem TreeBoundary.isClosed_cylinder (T : tree α) [TopologicalSpace α] [DiscreteTopology α]
    (w : T) : IsClosed (cylinder T w) :=
  (PiNat.isClosed_wordCylinder w.1).preimage (continuous_treeBoundary_toFun T)

/-- Over a discrete alphabet, the range of `cylinder T` is a topological basis for
`TreeBoundary T`. -/
theorem isTopologicalBasis_range_cylinder (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] :
    TopologicalSpace.IsTopologicalBasis (Set.range (cylinder T)) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact isOpen_cylinder T w
  · intro ω U hωU hU
    rcases (isInducing_treeBoundary_toFun T).isOpen_iff.mp hU with ⟨W, hW, rfl⟩
    rcases exists_wordCylinder_seqPrefix_subset hW hωU with ⟨n, hn⟩
    let w : T := ⟨seqPrefix (TreeBoundary.toFun T ω) n,
      (mem_body_iff.mp (TreeBoundary.toFun_mem_body T ω)) n⟩
    exact ⟨cylinder T w, ⟨w, rfl⟩, self_mem_wordCylinder_seqPrefix _ n, Set.preimage_mono hn⟩

/-- Over a discrete alphabet, the boundary of any finitely branching tree is compact. -/
theorem compactSpace_treeBoundary_of_finitelyBranching (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    CompactSpace (TreeBoundary T) :=
  isCompact_iff_compactSpace.mp (isCompact_body_of_finitelyBranching hfin)

/-- Over a finite discrete alphabet, `TreeBoundary T` is a compact topological space. -/
instance instCompactSpaceTreeBoundary (T : tree α) [TopologicalSpace α] [DiscreteTopology α]
    [Finite α] : CompactSpace (TreeBoundary T) :=
  compactSpace_body T

/-- In a finitely branching tree over a discrete alphabet, every word cylinder is compact. -/
theorem isCompact_cylinder (T : tree α) [TopologicalSpace α] [DiscreteTopology α]
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (w : T) :
    IsCompact (cylinder T w) := by
  have : CompactSpace (TreeBoundary T) :=
    compactSpace_treeBoundary_of_finitelyBranching T hfin
  exact (isClosed_cylinder T w).isCompact

/-- Over a discrete alphabet, the boundary of a nonempty finitely branching tree is second
countable. -/
theorem secondCountableTopology_treeBoundary_of_finitelyBranching (T : tree α)
    [TopologicalSpace α] [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    SecondCountableTopology (TreeBoundary T) := by
  have : Countable T := instCountableCoeSort T hroot hfin
  exact ⟨⟨Set.range (cylinder T), Set.countable_range _,
    (isTopologicalBasis_range_cylinder T).eq_generateFrom⟩⟩

/-- Over a countable discrete alphabet, `TreeBoundary T` is second countable. -/
instance instSecondCountableTopologyTreeBoundary (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] [Countable α] : SecondCountableTopology (TreeBoundary T) := by
  have : PolishSpace (body T) := polishSpace_body T
  exact inferInstanceAs (SecondCountableTopology (body T))

/-- The Borel measurable space on `TreeBoundary T`. -/
instance instMeasurableSpaceTreeBoundary (T : tree α) [TopologicalSpace α] :
    MeasurableSpace (TreeBoundary T) :=
  borel (TreeBoundary T)

/-- `TreeBoundary T` is equipped with its Borel σ-algebra. -/
instance instBorelSpaceTreeBoundary (T : tree α) [TopologicalSpace α] :
    BorelSpace (TreeBoundary T) :=
  ⟨rfl⟩

/-- Every word cylinder in `TreeBoundary T` is Borel measurable. -/
@[measurability]
theorem measurableSet_cylinder (T : tree α) [TopologicalSpace α] [DiscreteTopology α] (w : T) :
    MeasurableSet (cylinder T w) :=
  (isOpen_cylinder T w).measurableSet

/-- For a nonempty finitely branching tree over a discrete alphabet, the Borel σ-algebra on
`TreeBoundary T` is generated by the word cylinders. -/
theorem borel_eq_generateFrom_cylinder (T : tree α) [TopologicalSpace α] [DiscreteTopology α]
    (hroot : ([] : List α) ∈ T) (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    borel (TreeBoundary T) = MeasurableSpace.generateFrom (Set.range (cylinder T)) := by
  have : SecondCountableTopology (TreeBoundary T) :=
    secondCountableTopology_treeBoundary_of_finitelyBranching T hroot hfin
  exact (isTopologicalBasis_range_cylinder T).borel_eq_generateFrom

/-- The canonical measurable space on `TreeBoundary T` equals the σ-algebra generated by the
word cylinders. -/
theorem measurableSpace_treeBoundary_eq_generateFrom_cylinder (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    (inferInstance : MeasurableSpace (TreeBoundary T)) =
      MeasurableSpace.generateFrom (Set.range (cylinder T)) :=
  borel_eq_generateFrom_cylinder T hroot hfin

/-! ### Consistent Borel measure extension -/

private theorem measurableSpace_eq_generateFrom_insert_empty (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) :
    (inferInstance : MeasurableSpace (TreeBoundary T)) =
      MeasurableSpace.generateFrom (insert ∅ (Set.range (cylinder T))) := by
  rw [measurableSpace_treeBoundary_eq_generateFrom_cylinder T hroot hfin]
  refine le_antisymm (MeasurableSpace.generateFrom_mono (Set.subset_insert _ _)) ?_
  refine MeasurableSpace.generateFrom_le ?_
  rintro s (rfl | hs)
  · exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (Set.range (cylinder T)))
  · exact MeasurableSpace.measurableSet_generateFrom hs

private noncomputable def descendants (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (w : T) (k : ℕ) : Finset ↥T := by
  classical
  exact (level T hroot hfin (w.1.length + k)).filter fun v ↦ w.1 <+: v.1

private theorem mem_descendants_iff (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite) (w : T) (k : ℕ) (v : T) :
    v ∈ descendants T hroot hfin w k ↔ v.1.length = w.1.length + k ∧ w.1 <+: v.1 := by
  classical
  simp only [descendants, Finset.mem_filter, mem_level_iff T hroot hfin]

private theorem wMass_eq_sum_descendants (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v)
    (w : T) (k : ℕ) :
    wMass w = ∑ v ∈ descendants T hroot hfin w k, wMass v := by
  induction k with
  | zero =>
    have hdesc : descendants T hroot hfin w 0 = {w} := by
      ext v
      rw [mem_descendants_iff, Finset.mem_singleton]
      simp only [add_zero]
      constructor
      · rintro ⟨hlen, hpre⟩
        exact Subtype.ext (hpre.eq_of_length hlen.symm).symm
      · rintro rfl
        exact ⟨rfl, List.prefix_refl _⟩
    simp [hdesc]
  | succ k ih =>
    have hdesc : descendants T hroot hfin w (k + 1) =
        (descendants T hroot hfin w k).disjiUnion (children T hfin)
          (pairwiseDisjoint_children_of_set T hfin _) := by
      ext u
      rw [mem_descendants_iff, Finset.mem_disjiUnion]
      constructor
      · rintro ⟨hlen, hpre⟩
        have hu_mem : u ∈ level T hroot hfin (w.1.length + k + 1) :=
          (mem_level_iff T hroot hfin).mpr (by omega)
        rcases (mem_level_succ T hroot hfin).mp hu_mem with ⟨v, hv, huv⟩
        refine ⟨v, (mem_descendants_iff T hroot hfin w k v).mpr ⟨?_, ?_⟩, huv⟩
        · exact (mem_level_iff T hroot hfin).mp hv
        · have hvlen : v.1.length = w.1.length + k := (mem_level_iff T hroot hfin).mp hv
          have hutake : u.1.take v.1.length = v.1 := take_of_mem_children T hfin huv
          have hw_take : u.1.take w.1.length = w.1 := by
            rcases hpre with ⟨t, ht⟩
            rw [← ht]
            exact List.take_left
          have htk : v.1.take w.1.length = w.1 := by
            rw [← hutake, List.take_take, Nat.min_eq_left (by omega)]
            exact hw_take
          rw [← htk]
          exact List.take_prefix _ _
      · rintro ⟨v, hv, huv⟩
        rcases (mem_descendants_iff T hroot hfin w k v).mp hv with ⟨hvlen, hvpre⟩
        refine ⟨by rw [length_of_mem_children T hfin huv, hvlen]; omega, ?_⟩
        rcases (mem_children_iff T hfin).mp huv with ⟨a, ha⟩
        exact hvpre.trans (ha ▸ List.prefix_append _ _)
    rw [hdesc, Finset.sum_disjiUnion, ih]
    exact Finset.sum_congr rfl fun v _ ↦ hsplit v

private theorem wMass_eq_zero_of_cylinder_empty (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v)
    {w : T} (hempty : cylinder T w = ∅) : wMass w = 0 := by
  rcases exists_level_disjoint_of_cylinder_empty T hroot hfin hempty with ⟨n, hlen, hdisj⟩
  rw [wMass_eq_sum_descendants T hroot hfin wMass hsplit w (n - w.1.length)]
  have hdesc_empty : descendants T hroot hfin w (n - w.1.length) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases (mem_descendants_iff T hroot hfin w (n - w.1.length) v).mp hv with ⟨hvlen, hpre⟩
    exact hdisj v ((mem_level_iff T hroot hfin).mpr (by omega)) hpre
  simp [hdesc_empty]

private theorem wMass_eq_sum_of_cylinder_eq_biUnion (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v)
    {w : T} {F : Finset ↥T} (hdisj : Set.PairwiseDisjoint (F : Set ↥T) (cylinder T))
    (hcov : cylinder T w = ⋃ u ∈ F, cylinder T u) :
    wMass w = ∑ u ∈ F, wMass u := by
  classical
  let N : ℕ := max w.1.length (F.sup fun u ↦ u.1.length)
  have hwN : w.1.length ≤ N := le_max_left _ _
  have huN : ∀ u ∈ F, u.1.length ≤ N := fun u hu ↦
    (Finset.le_sup (f := fun u : T ↦ u.1.length) hu).trans (le_max_right _ _)
  let activeDesc : T → Finset ↥T := fun u ↦
    (descendants T hroot hfin u (N - u.1.length)).filter fun v ↦ (cylinder T v).Nonempty
  have hsum_active : ∀ u : T, u.1.length ≤ N → wMass u = ∑ v ∈ activeDesc u, wMass v := by
    intro u hu
    rw [wMass_eq_sum_descendants T hroot hfin wMass hsplit u (N - u.1.length)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hvnot ↦ ?_
    have hemp : cylinder T v = ∅ := by
      by_contra hne
      exact hvnot (Finset.mem_filter.mpr ⟨‹_›, Set.nonempty_iff_ne_empty.mpr hne⟩)
    exact wMass_eq_zero_of_cylinder_empty T hroot hfin wMass hsplit hemp
  have hmem_iff : ∀ u v : T, u.1.length ≤ v.1.length → (cylinder T v).Nonempty →
      (u.1 <+: v.1 ↔ cylinder T v ⊆ cylinder T u) := by
    intro u v huv hne
    constructor
    · exact fun hpre ↦ Set.preimage_mono hpre.wordCylinder_subset
    · intro hsub
      rcases hne with ⟨ω, hωv⟩
      rcases PiNat.prefix_or_prefix_of_mem_wordCylinder (hsub hωv) hωv with hpre | hpre
      · exact hpre
      · exact (hpre.eq_of_length (le_antisymm hpre.length_le huv)) ▸ List.prefix_refl _
  have hpair : Set.PairwiseDisjoint (F : Set ↥T) activeDesc := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (activeDesc u₁) (activeDesc u₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_filter.mp hv₁ with ⟨hd₁, hnv⟩
    rcases Finset.mem_filter.mp hv₂ with ⟨hd₂, -⟩
    rcases (mem_descendants_iff T hroot hfin u₁ (N - u₁.1.length) v).mp hd₁ with ⟨-, hpre₁⟩
    rcases (mem_descendants_iff T hroot hfin u₂ (N - u₂.1.length) v).mp hd₂ with ⟨-, hpre₂⟩
    rcases hnv with ⟨ω, hωv⟩
    exact Set.disjoint_left.mp (hdisj hu₁ hu₂ hne)
      (Set.preimage_mono hpre₁.wordCylinder_subset hωv)
      (Set.preimage_mono hpre₂.wordCylinder_subset hωv)
  have hpart : activeDesc w = F.disjiUnion activeDesc hpair := by
    ext v
    rw [Finset.mem_disjiUnion]
    constructor
    · intro hv
      rcases Finset.mem_filter.mp hv with ⟨hdw, hnv⟩
      rcases (mem_descendants_iff T hroot hfin w (N - w.1.length) v).mp hdw with ⟨hvlen, hwpre⟩
      rcases hnv with ⟨ω, hωv⟩
      have hωw : ω ∈ cylinder T w := Set.preimage_mono hwpre.wordCylinder_subset hωv
      rw [hcov, Set.mem_iUnion₂] at hωw
      rcases hωw with ⟨u, huF, hωu⟩
      have hvN : v.1.length = N := by omega
      have huN' : u.1.length ≤ N := huN u huF
      have huv : u.1.length ≤ v.1.length := hvN.symm ▸ huN'
      have hupre : u.1 <+: v.1 := by
        rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hωu hωv with hpre | hpre
        · exact hpre
        · exact (hpre.eq_of_length (le_antisymm hpre.length_le huv)) ▸ List.prefix_refl _
      refine ⟨u, huF, Finset.mem_filter.mpr ⟨(mem_descendants_iff ..).mpr ⟨by omega, hupre⟩,
        ⟨ω, hωv⟩⟩⟩
    · rintro ⟨u, huF, hvu⟩
      rcases Finset.mem_filter.mp hvu with ⟨hdu, hnv⟩
      rcases (mem_descendants_iff T hroot hfin u (N - u.1.length) v).mp hdu with ⟨hvlen, hupre⟩
      have huN' : u.1.length ≤ N := huN u huF
      have hvN : v.1.length = N := by omega
      have hsub_u : cylinder T v ⊆ cylinder T u := Set.preimage_mono hupre.wordCylinder_subset
      have hsub_w : cylinder T v ⊆ cylinder T w :=
        hsub_u.trans (by rw [hcov]; exact Set.subset_biUnion_of_mem huF)
      have hwpre : w.1 <+: v.1 := (hmem_iff w v (by omega) hnv).mpr hsub_w
      exact Finset.mem_filter.mpr ⟨(mem_descendants_iff ..).mpr ⟨by omega, hwpre⟩, hnv⟩
  rw [hsum_active w hwN, hpart, Finset.sum_disjiUnion]
  exact Finset.sum_congr rfl fun u hu ↦ (hsum_active u (huN u hu)).symm

private noncomputable def wContentFun (T : tree α) (wMass : T → ℝ)
    (S : Set (TreeBoundary T)) : ℝ≥0∞ := by
  classical
  exact if h : ∃ w : T, cylinder T w = S then ENNReal.ofReal (wMass h.choose) else 0

private theorem wContentFun_cylinder (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v)
    (w : T) :
    wContentFun T wMass (cylinder T w) = ENNReal.ofReal (wMass w) := by
  classical
  have hex : ∃ u : T, cylinder T u = cylinder T w := ⟨w, rfl⟩
  simp only [wContentFun, hex, ↓reduceDIte]
  have heq : wMass hex.choose = wMass w := by
    have hcov : cylinder T hex.choose = ⋃ u ∈ ({w} : Finset ↥T), cylinder T u := by
      simpa using hex.choose_spec
    simpa using wMass_eq_sum_of_cylinder_eq_biUnion T hroot hfin wMass hsplit
      (by simp) hcov
  rw [heq]

private theorem wContentFun_empty (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    wContentFun T wMass ∅ = 0 := by
  classical
  by_cases hex : ∃ w : T, cylinder T w = ∅
  · simp only [wContentFun, hex, ↓reduceDIte]
    rw [wMass_eq_zero_of_cylinder_empty T hroot hfin wMass hsplit hex.choose_spec]
    simp
  · simp [wContentFun, hex]

private noncomputable def wAddContent (T : tree α) (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    AddContent ℝ≥0∞ (insert ∅ (Set.range (cylinder T))) where
  toFun := wContentFun T wMass
  empty' := wContentFun_empty T hroot hfin wMass hsplit
  sUnion' I hI_sub hI_disj hI_mem := by
    classical
    rcases hI_mem with hI_empty | ⟨w, hw_eq⟩
    · rw [hI_empty, wContentFun_empty T hroot hfin wMass hsplit]
      symm
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hSe : S = ∅ := Set.subset_empty_iff.mp
        ((Set.subset_sUnion_of_mem (Finset.mem_coe.mpr hS)).trans hI_empty.le)
      rw [hSe, wContentFun_empty T hroot hfin wMass hsplit]
    · rw [← hw_eq, wContentFun_cylinder T hroot hfin wMass hsplit w]
      let I' : Finset (Set (TreeBoundary T)) := I.erase ∅
      have hI'_range : ∀ S ∈ I', ∃ u : T, cylinder T u = S := by
        intro S hS
        rcases hI_sub (Finset.mem_of_mem_erase hS) with rfl | hrange
        · exact False.elim ((Finset.ne_of_mem_erase hS) rfl)
        · exact hrange
      let rep : ∀ S : Set (TreeBoundary T), S ∈ I' → T := fun S hS ↦ (hI'_range S hS).choose
      have hrep_cyl : ∀ (S : Set (TreeBoundary T)) (hS : S ∈ I'),
          cylinder T (rep S hS) = S := fun S hS ↦ (hI'_range S hS).choose_spec
      let F : Finset ↥T := I'.attach.image fun S ↦ rep S.1 S.2
      have hinj : Set.InjOn (fun S : {S // S ∈ I'} ↦ rep S.1 S.2) (I'.attach : Set _) := by
        intro S₁ _ S₂ _ heq
        change rep S₁.1 S₁.2 = rep S₂.1 S₂.2 at heq
        apply Subtype.ext
        rw [← hrep_cyl S₁.1 S₁.2, ← hrep_cyl S₂.1 S₂.2, heq]
      have hF_disj : Set.PairwiseDisjoint (F : Set ↥T) (cylinder T) := by
        intro u₁ hu₁ u₂ hu₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨S₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨S₂, -, rfl⟩
        change Disjoint (cylinder T (rep S₁.1 S₁.2)) (cylinder T (rep S₂.1 S₂.2))
        rw [hrep_cyl S₁.1 S₁.2, hrep_cyl S₂.1 S₂.2]
        have hSne : S₁.1 ≠ S₂.1 := fun h ↦ hne (by
          have : S₁ = S₂ := Subtype.ext h
          subst this; rfl)
        exact hI_disj (Finset.mem_of_mem_erase S₁.2) (Finset.mem_of_mem_erase S₂.2) hSne
      have hF_cov : cylinder T w = ⋃ u ∈ F, cylinder T u := by
        rw [hw_eq]
        ext ω
        simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_iUnion, F, Finset.mem_image,
          Finset.mem_attach, true_and]
        constructor
        · rintro ⟨S, hSI, hωS⟩
          have hSne : S ≠ ∅ := by
            rintro rfl
            exact hωS
          have hSI' : S ∈ I' := Finset.mem_erase.mpr ⟨hSne, hSI⟩
          exact ⟨rep S hSI', ⟨⟨S, hSI'⟩, rfl⟩, (hrep_cyl S hSI').symm ▸ hωS⟩
        · rintro ⟨_, ⟨⟨S, hSI'⟩, rfl⟩, hωu⟩
          exact ⟨S, Finset.mem_of_mem_erase hSI', (hrep_cyl S hSI') ▸ hωu⟩
      have hmass : wMass w = ∑ u ∈ F, wMass u :=
        wMass_eq_sum_of_cylinder_eq_biUnion T hroot hfin wMass hsplit hF_disj hF_cov
      rw [hmass, ENNReal.ofReal_sum_of_nonneg (s := F) (fun u _ ↦ hw0 u)]
      dsimp only [F]
      rw [Finset.sum_image hinj]
      have hsumI' : ∑ S ∈ I', wContentFun T wMass S = ∑ S ∈ I, wContentFun T wMass S := by
        by_cases hemp : (∅ : Set (TreeBoundary T)) ∈ I
        · rw [← Finset.sum_erase_add _ _ hemp, wContentFun_empty T hroot hfin wMass hsplit,
            add_zero]
        · simp [I', Finset.erase_eq_of_notMem hemp]
      rw [← hsumI', ← Finset.sum_attach I']
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← wContentFun_cylinder T hroot hfin wMass hsplit (rep S.1 S.2), hrep_cyl S.1 S.2]

private theorem isSigmaSubadditive_wAddContent (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    (wAddContent T hroot hfin wMass hw0 hsplit).IsSigmaSubadditive := by
  classical
  intro f hf hU
  rcases hU with hU_empty | ⟨w, hw_eq⟩
  · rw [hU_empty, addContent_empty]
    exact zero_le
  · have hf_open : ∀ i : ℕ, IsOpen (f i) := by
      intro i
      rcases hf i with hi | ⟨u, hu⟩
      · rw [hi]; exact isOpen_empty
      · rw [← hu]; exact isOpen_cylinder T u
    have hcomp : IsCompact (cylinder T w) := isCompact_cylinder T hfin w
    rcases hcomp.elim_finite_subcover f hf_open (hw_eq.le) with ⟨s, hs⟩
    have hsub : cylinder T w ⊆ ⋃₀ ↑(s.image f) := by
      simpa [Finset.coe_image, Set.sUnion_image] using hs
    have hle1 := addContent_le_sum_of_subset_sUnion (m := wAddContent T hroot hfin wMass hw0 hsplit)
      (isSetSemiring_cylinder_insert_empty T hfin)
      (by
        intro S hS
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hS) with ⟨i, -, rfl⟩
        exact hf i)
      (Set.mem_insert_of_mem _ ⟨w, rfl⟩)
      hsub
    have hle2 : ∑ u ∈ s.image f, wAddContent T hroot hfin wMass hw0 hsplit u ≤
        ∑ i ∈ s, wAddContent T hroot hfin wMass hw0 hsplit (f i) :=
      Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le
    rw [← hw_eq]
    exact hle1.trans (hle2.trans (sum_le_tsum s))

/-- The finite Borel measure on `TreeBoundary T` extending a consistent nonnegative node-mass
function `wMass : T → ℝ` on a finitely branching tree `T`. -/
noncomputable def boundaryMeasureOfConsistent (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    Measure (TreeBoundary T) :=
  (wAddContent T hroot hfin wMass hw0 hsplit).measure
    (isSetSemiring_cylinder_insert_empty T hfin)
    (measurableSpace_eq_generateFrom_insert_empty T hroot hfin).le
    (isSigmaSubadditive_wAddContent T hroot hfin wMass hw0 hsplit)

/-- The measure `boundaryMeasureOfConsistent` assigns mass `ENNReal.ofReal (wMass w)` to each
word cylinder `cylinder T w`. -/
theorem boundaryMeasureOfConsistent_cylinder (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) (w : T) :
    boundaryMeasureOfConsistent T hroot hfin wMass hw0 hsplit (cylinder T w) =
      ENNReal.ofReal (wMass w) := by
  rw [boundaryMeasureOfConsistent, AddContent.measure_eq _
    (isSetSemiring_cylinder_insert_empty T hfin)
    (measurableSpace_eq_generateFrom_insert_empty T hroot hfin)
    (isSigmaSubadditive_wAddContent T hroot hfin wMass hw0 hsplit)
    (Set.mem_insert_of_mem _ ⟨w, rfl⟩)]
  exact wContentFun_cylinder T hroot hfin wMass hsplit w

/-- The real-valued mass of `cylinder T w` under `boundaryMeasureOfConsistent` equals
`wMass w`. -/
theorem boundaryMeasureOfConsistent_real_cylinder (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) (w : T) :
    (boundaryMeasureOfConsistent T hroot hfin wMass hw0 hsplit).real (cylinder T w) =
      wMass w := by
  rw [Measure.real, boundaryMeasureOfConsistent_cylinder, ENNReal.toReal_ofReal (hw0 w)]

/-- The total mass of `boundaryMeasureOfConsistent` equals
`ENNReal.ofReal (wMass (root T hroot))`. -/
theorem boundaryMeasureOfConsistent_univ (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    boundaryMeasureOfConsistent T hroot hfin wMass hw0 hsplit Set.univ =
      ENNReal.ofReal (wMass (root T hroot)) := by
  rw [← cylinder_root T hroot, boundaryMeasureOfConsistent_cylinder]

/-- The real-valued total mass of `boundaryMeasureOfConsistent` equals
`wMass (root T hroot)`. -/
theorem boundaryMeasureOfConsistent_real_univ (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    (boundaryMeasureOfConsistent T hroot hfin wMass hw0 hsplit).real Set.univ =
      wMass (root T hroot) := by
  rw [← cylinder_root T hroot, boundaryMeasureOfConsistent_real_cylinder]

/-- `boundaryMeasureOfConsistent` is always a finite measure. -/
instance isFiniteMeasure_boundaryMeasureOfConsistent (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (wMass : T → ℝ) (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    IsFiniteMeasure (boundaryMeasureOfConsistent T hroot hfin wMass hw0 hsplit) where
  measure_univ_lt_top := by
    rw [boundaryMeasureOfConsistent_univ]
    exact ENNReal.ofReal_lt_top

/-- Two Borel measures on `TreeBoundary T`, at least one of which is finite, are equal if they
agree on every word cylinder. -/
theorem eq_of_forall_cylinder (T : tree α) [TopologicalSpace α] [DiscreteTopology α]
    (hroot : ([] : List α) ∈ T) (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    {μ ν : Measure (TreeBoundary T)} [IsFiniteMeasure μ]
    (h : ∀ w : T, μ (cylinder T w) = ν (cylinder T w)) : μ = ν := by
  refine MeasureTheory.ext_of_generate_finite (Set.range (cylinder T))
    (measurableSpace_treeBoundary_eq_generateFrom_cylinder T hroot hfin)
    (isPiSystem_range_cylinder T) ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact h w
  · rw [← cylinder_root T hroot]
    exact h (root T hroot)

/-- Uniqueness of `boundaryMeasureOfConsistent`: any Borel measure on `TreeBoundary T` assigning
mass `ENNReal.ofReal (wMass w)` to every cylinder `cylinder T w` equals
`boundaryMeasureOfConsistent`. -/
theorem eq_boundaryMeasureOfConsistent_of_forall_cylinder (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    {wMass : T → ℝ} (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v)
    {μ : Measure (TreeBoundary T)}
    (hμ : ∀ w : T, μ (cylinder T w) = ENNReal.ofReal (wMass w)) :
    μ = boundaryMeasureOfConsistent T hroot hfin wMass hw0 hsplit := by
  have : IsFiniteMeasure μ := ⟨by
    rw [← cylinder_root T hroot, hμ (root T hroot)]
    exact ENNReal.ofReal_lt_top⟩
  refine eq_of_forall_cylinder T hroot hfin fun w ↦ ?_
  rw [hμ w, boundaryMeasureOfConsistent_cylinder]

/-- `boundaryMeasureOfConsistent` is additive in the consistent node-mass function. -/
theorem add_boundaryMeasureOfConsistent_eq (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    {wMass₁ wMass₂ : T → ℝ}
    (hw0₁ : ∀ w : T, 0 ≤ wMass₁ w)
    (hsplit₁ : ∀ w : T, wMass₁ w = ∑ v ∈ children T hfin w, wMass₁ v)
    (hw0₂ : ∀ w : T, 0 ≤ wMass₂ w)
    (hsplit₂ : ∀ w : T, wMass₂ w = ∑ v ∈ children T hfin w, wMass₂ v) :
    boundaryMeasureOfConsistent T hroot hfin wMass₁ hw0₁ hsplit₁ +
      boundaryMeasureOfConsistent T hroot hfin wMass₂ hw0₂ hsplit₂ =
      boundaryMeasureOfConsistent T hroot hfin (fun w ↦ wMass₁ w + wMass₂ w)
        (fun w ↦ add_nonneg (hw0₁ w) (hw0₂ w))
        (fun w ↦ by rw [Finset.sum_add_distrib, ← hsplit₁ w, ← hsplit₂ w]) := by
  refine eq_boundaryMeasureOfConsistent_of_forall_cylinder T hroot hfin _ _ fun w ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply, boundaryMeasureOfConsistent_cylinder,
    boundaryMeasureOfConsistent_cylinder, ← ENNReal.ofReal_add (hw0₁ w) (hw0₂ w)]

/-- `boundaryMeasureOfConsistent` commutes with nonnegative scalar multiplication. -/
theorem smul_boundaryMeasureOfConsistent_eq (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    (c : ℝ≥0) {wMass : T → ℝ}
    (hw0 : ∀ w : T, 0 ≤ wMass w)
    (hsplit : ∀ w : T, wMass w = ∑ v ∈ children T hfin w, wMass v) :
    c • boundaryMeasureOfConsistent T hroot hfin wMass hw0 hsplit =
      boundaryMeasureOfConsistent T hroot hfin (fun w ↦ (c : ℝ) * wMass w)
        (fun w ↦ mul_nonneg c.coe_nonneg (hw0 w))
        (fun w ↦ by rw [← Finset.mul_sum, ← hsplit w]) := by
  refine eq_boundaryMeasureOfConsistent_of_forall_cylinder T hroot hfin _ _ fun w ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, boundaryMeasureOfConsistent_cylinder, ENNReal.smul_def,
    ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rfl

/-- `boundaryMeasureOfConsistent` is monotone in the consistent node-mass function. -/
theorem boundaryMeasureOfConsistent_le_of_le (T : tree α) [TopologicalSpace α]
    [DiscreteTopology α] (hroot : ([] : List α) ∈ T)
    (hfin : ∀ w ∈ T, {a : α | w ++ [a] ∈ T}.Finite)
    {wMass₁ wMass₂ : T → ℝ}
    (hw0₁ : ∀ w : T, 0 ≤ wMass₁ w)
    (hsplit₁ : ∀ w : T, wMass₁ w = ∑ v ∈ children T hfin w, wMass₁ v)
    (hw0₂ : ∀ w : T, 0 ≤ wMass₂ w)
    (hsplit₂ : ∀ w : T, wMass₂ w = ∑ v ∈ children T hfin w, wMass₂ v)
    (hle : ∀ w : T, wMass₁ w ≤ wMass₂ w) :
    boundaryMeasureOfConsistent T hroot hfin wMass₁ hw0₁ hsplit₁ ≤
      boundaryMeasureOfConsistent T hroot hfin wMass₂ hw0₂ hsplit₂ := by
  have hdiff0 : ∀ w : T, 0 ≤ wMass₂ w - wMass₁ w := fun w ↦ sub_nonneg.mpr (hle w)
  have hdiff_split : ∀ w : T, wMass₂ w - wMass₁ w =
      ∑ v ∈ children T hfin w, (wMass₂ v - wMass₁ v) := fun w ↦ by
    rw [Finset.sum_sub_distrib, ← hsplit₁ w, ← hsplit₂ w]
  have hsum : boundaryMeasureOfConsistent T hroot hfin wMass₁ hw0₁ hsplit₁ +
      boundaryMeasureOfConsistent T hroot hfin (fun w ↦ wMass₂ w - wMass₁ w) hdiff0 hdiff_split =
      boundaryMeasureOfConsistent T hroot hfin wMass₂ hw0₂ hsplit₂ := by
    rw [add_boundaryMeasureOfConsistent_eq]
    refine eq_boundaryMeasureOfConsistent_of_forall_cylinder T hroot hfin _ _ fun w ↦ ?_
    rw [boundaryMeasureOfConsistent_cylinder]
    simp
  rw [← hsum]
  exact Measure.le_add_right le_rfl

end Descriptive.Tree
