/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Combinatorics.GraphMinor.MeshTangle
public import PaperLib.Combinatorics.Grid.ParityGrid

/-!
# Universal Parity Grids, Parity Handles, and Mesh Control

This module defines the horizontal and vertical path vertex sets of `universalParityGrid`, together
with mesh control predicates for minor models of universal parity grids and parity handles
(`PaperLib.SimpleGraph.IsUniversalParityGridControlledByMesh`,
`PaperLib.SimpleGraph.IsParityHandleControlledByMesh`), and proves that no low-order separation in
`PaperLib.SimpleGraph.meshTangle` captures any row, column, concentric cycle, or radial path on
its strict left side. All proofs use standard Lean axioms only.

## Main definitions

* `PaperLib.Combinatorics.Grid.universalParityGridHoriz`: the $i$-th horizontal path vertex set
  (including the corresponding bridge vertex on even rows) of
  `Combinatorics.Grid.universalParityGrid`.
* `PaperLib.Combinatorics.Grid.universalParityGridVert`: the $j$-th vertical column vertex set of
  `Combinatorics.Grid.universalParityGrid`.
* `PaperLib.SimpleGraph.IsUniversalParityGridControlledByMesh`: mesh control of a
  `universalParityGrid` branch-set family via $t$-linkage of every row and column union.
* `PaperLib.SimpleGraph.IsParityHandleControlledByMesh`: mesh control of a `parityHandle`
  branch-set family via $t$-linkage of every concentric cycle and radial path union.

## Main results

* `PaperLib.Combinatorics.Grid.universalParityGridHoriz_nonempty`,
  `PaperLib.Combinatorics.Grid.universalParityGridVert_nonempty`,
  `PaperLib.Combinatorics.Grid.universalParityGridHoriz_inter_vert_nonempty`,
  `PaperLib.Combinatorics.Grid.pairwise_disjoint_universalParityGridHoriz`,
  `PaperLib.Combinatorics.Grid.pairwise_disjoint_universalParityGridVert`: basic nonemptiness,
  intersection, and disjointness properties of universal parity grid rows and columns.
* `PaperLib.SimpleGraph.IsUniversalParityGridControlledByMesh.not_subset_left_of_mem_meshTangle`:
  no separation in `meshTangle` of order $< t$ captures a row or column union of a mesh-controlled
  universal parity grid on its strict left side.
* `PaperLib.SimpleGraph.IsParityHandleControlledByMesh.not_subset_left_of_mem_meshTangle`:
  no separation in `meshTangle` of order $< t$ captures a concentric cycle or radial path union of a
  mesh-controlled parity handle on its strict left side.

## References

* Reinhard Diestel, *Graph Theory*, 6th edition, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
* Jim Geelen, Bert Gerards, Bruce Reed, Paul Seymour, and Adrian Vetta, *On the odd-minor variant
  of Hadwiger's conjecture*, *J. Combin. Theory Ser. B* **99** (2009), no. 1, 20–29,
  doi:10.1016/j.jctb.2008.03.006.
* Ken-ichi Kawarabayashi, Bruce Reed, and Paul Wollan, *The Graph Minor Algorithm with Parity
  Conditions*, *2011 IEEE 52nd Annual Symposium on Foundations of Computer Science (FOCS)*, IEEE,
  2011, 27–36, doi:10.1109/focs.2011.52.
* Neil Robertson and Paul D. Seymour, *Graph Minors. X. Obstructions to tree-decomposition*,
  *J. Combin. Theory Ser. B* **52** (1991), no. 2, 153–190,
  doi:10.1016/0095-8956(91)90061-n.
-/

public section

universe u

namespace PaperLib

namespace Combinatorics.Grid

open _root_.Combinatorics.Grid

/-! ### Horizontal and vertical paths in universal parity grids -/

/-- The $i$-th horizontal path vertex set in `Combinatorics.Grid.universalParityGrid t`,
consisting of all grid cells in row `i` together with the bridge vertex `.inr b` whenever
`i.val = 2 * b.val`. -/
@[expose] def universalParityGridHoriz (t : ℕ) (i : Fin (2 * t)) :
    Set ((Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t) :=
  {x | match x with
    | .inl u => u.fst = i
    | .inr b => i.val = 2 * b.val}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.universalParityGridHoriz`. -/
lemma universalParityGridHoriz_def (t : ℕ) (i : Fin (2 * t)) :
    universalParityGridHoriz t i =
      {x | match x with
        | .inl u => u.fst = i
        | .inr b => i.val = 2 * b.val} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.Grid.universalParityGridHoriz`. -/
@[simp, grind =] lemma mem_universalParityGridHoriz_iff {t : ℕ} {i : Fin (2 * t)}
    {x : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t} :
    x ∈ universalParityGridHoriz t i ↔
      match x with
      | .inl u => u.fst = i
      | .inr b => i.val = 2 * b.val := Iff.rfl

/-- The $j$-th vertical path vertex set in `Combinatorics.Grid.universalParityGrid t`,
consisting of all grid cells in column `j`. -/
@[expose] def universalParityGridVert (t : ℕ) (j : Fin (2 * t + 1)) :
    Set ((Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t) :=
  {x | match x with
    | .inl u => u.snd = j
    | .inr _ => False}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.universalParityGridVert`. -/
lemma universalParityGridVert_def (t : ℕ) (j : Fin (2 * t + 1)) :
    universalParityGridVert t j =
      {x | match x with
        | .inl u => u.snd = j
        | .inr _ => False} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.Grid.universalParityGridVert`. -/
@[simp, grind =] lemma mem_universalParityGridVert_iff {t : ℕ} {j : Fin (2 * t + 1)}
    {x : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t} :
    x ∈ universalParityGridVert t j ↔
      match x with
      | .inl u => u.snd = j
      | .inr _ => False := Iff.rfl

/-- Every horizontal path vertex set of `Combinatorics.Grid.universalParityGrid t` is nonempty. -/
lemma universalParityGridHoriz_nonempty {t : ℕ} (i : Fin (2 * t)) :
    (universalParityGridHoriz t i).Nonempty :=
  ⟨.inl (i, ⟨0, Nat.zero_lt_succ _⟩), rfl⟩

/-- Every vertical path vertex set of `Combinatorics.Grid.universalParityGrid t` is nonempty
whenever `1 ≤ t`. -/
lemma universalParityGridVert_nonempty {t : ℕ} (ht : 1 ≤ t) (j : Fin (2 * t + 1)) :
    (universalParityGridVert t j).Nonempty :=
  ⟨.inl (⟨0, by omega⟩, j), rfl⟩

/-- Every horizontal path vertex set meets every vertical path vertex set in
`Combinatorics.Grid.universalParityGrid t`. -/
lemma universalParityGridHoriz_inter_vert_nonempty {t : ℕ} (i : Fin (2 * t))
    (j : Fin (2 * t + 1)) :
    (universalParityGridHoriz t i ∩ universalParityGridVert t j).Nonempty :=
  ⟨.inl (i, j), rfl, rfl⟩

/-- Distinct horizontal path vertex sets of `Combinatorics.Grid.universalParityGrid t` are
pairwise disjoint. -/
lemma pairwise_disjoint_universalParityGridHoriz (t : ℕ) :
    Pairwise (fun i₁ i₂ : Fin (2 * t) ↦
      Disjoint (universalParityGridHoriz t i₁) (universalParityGridHoriz t i₂)) := by
  intro i₁ i₂ hne
  refine Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne ?_
  cases x with
  | inl u => exact h₁.symm.trans h₂
  | inr b =>
      rw [mem_universalParityGridHoriz_iff] at h₁ h₂
      exact Fin.ext (h₁.trans h₂.symm)

/-- Distinct vertical path vertex sets of `Combinatorics.Grid.universalParityGrid t` are
pairwise disjoint. -/
lemma pairwise_disjoint_universalParityGridVert (t : ℕ) :
    Pairwise (fun j₁ j₂ : Fin (2 * t + 1) ↦
      Disjoint (universalParityGridVert t j₁) (universalParityGridVert t j₂)) := by
  intro j₁ j₂ hne
  refine Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne ?_
  cases x with
  | inl u => exact h₁.symm.trans h₂
  | inr _ => exact False.elim h₁

end Combinatorics.Grid

namespace SimpleGraph

open _root_.SimpleGraph
open _root_.Combinatorics.Grid
open PaperLib.Combinatorics.Grid

variable {V : Type u}

/-! ### Mesh control for universal parity grids and parity handles -/

/-- A branch-set family `B : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t → Set V` is *controlled by
a mesh* `M : Mesh G w h` as a universal parity grid if `t ≤ min w h` and every row union and every
column union along `universalParityGridHoriz` and `universalParityGridVert` is `t`-linked to
`M`. -/
@[expose] def IsUniversalParityGridControlledByMesh {G : SimpleGraph V} {w h t : ℕ}
    (M : Mesh G w h) (B : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t → Set V) : Prop :=
  t ≤ min w h ∧
    (∀ i : Fin (2 * t), M.IsLinkedTo t (⋃ x ∈ universalParityGridHoriz t i, B x)) ∧
    (∀ j : Fin (2 * t + 1), M.IsLinkedTo t (⋃ x ∈ universalParityGridVert t j, B x))

/-- Definitional unfolding of
`PaperLib.SimpleGraph.IsUniversalParityGridControlledByMesh`. -/
lemma isUniversalParityGridControlledByMesh_def {G : SimpleGraph V} {w h t : ℕ}
    (M : Mesh G w h) (B : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t → Set V) :
    IsUniversalParityGridControlledByMesh M B =
      (t ≤ min w h ∧
        (∀ i : Fin (2 * t), M.IsLinkedTo t (⋃ x ∈ universalParityGridHoriz t i, B x)) ∧
        (∀ j : Fin (2 * t + 1), M.IsLinkedTo t (⋃ x ∈ universalParityGridVert t j, B x))) :=
  rfl

/-- Unfolding characterization of
`PaperLib.SimpleGraph.IsUniversalParityGridControlledByMesh`. -/
@[grind =] lemma isUniversalParityGridControlledByMesh_iff {G : SimpleGraph V} {w h t : ℕ}
    {M : Mesh G w h} {B : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t → Set V} :
    IsUniversalParityGridControlledByMesh M B ↔
      t ≤ min w h ∧
        (∀ i : Fin (2 * t), M.IsLinkedTo t (⋃ x ∈ universalParityGridHoriz t i, B x)) ∧
        (∀ j : Fin (2 * t + 1), M.IsLinkedTo t (⋃ x ∈ universalParityGridVert t j, B x)) :=
  Iff.rfl

/-- A branch-set family `B : Fin t × Fin (4 * t) → Set V` is *controlled by a mesh*
`M : Mesh G w h` as a parity handle if `t ≤ min w h` and every concentric cycle union and every
radial path union along `cylindricalConcentricCycle` and `cylindricalRadialPath` is `t`-linked
to `M`. -/
@[expose] def IsParityHandleControlledByMesh {G : SimpleGraph V} {w h t : ℕ}
    (M : Mesh G w h) (B : Fin t × Fin (4 * t) → Set V) : Prop :=
  t ≤ min w h ∧
    (∀ i : Fin t, M.IsLinkedTo t (⋃ x ∈ cylindricalConcentricCycle t (4 * t) i, B x)) ∧
    (∀ j : Fin (4 * t), M.IsLinkedTo t (⋃ x ∈ cylindricalRadialPath t (4 * t) j, B x))

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsParityHandleControlledByMesh`. -/
lemma isParityHandleControlledByMesh_def {G : SimpleGraph V} {w h t : ℕ}
    (M : Mesh G w h) (B : Fin t × Fin (4 * t) → Set V) :
    IsParityHandleControlledByMesh M B =
      (t ≤ min w h ∧
        (∀ i : Fin t, M.IsLinkedTo t (⋃ x ∈ cylindricalConcentricCycle t (4 * t) i, B x)) ∧
        (∀ j : Fin (4 * t), M.IsLinkedTo t (⋃ x ∈ cylindricalRadialPath t (4 * t) j, B x))) :=
  rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsParityHandleControlledByMesh`. -/
@[grind =] lemma isParityHandleControlledByMesh_iff {G : SimpleGraph V} {w h t : ℕ}
    {M : Mesh G w h} {B : Fin t × Fin (4 * t) → Set V} :
    IsParityHandleControlledByMesh M B ↔
      t ≤ min w h ∧
        (∀ i : Fin t, M.IsLinkedTo t (⋃ x ∈ cylindricalConcentricCycle t (4 * t) i, B x)) ∧
        (∀ j : Fin (4 * t), M.IsLinkedTo t (⋃ x ∈ cylindricalRadialPath t (4 * t) j, B x)) :=
  Iff.rfl

/-- If `B` has nonempty branch sets and is controlled by `M` as a universal parity grid, then no
separation `(A, C) ∈ meshTangle G M r` of order `< t` contains any row or column union in its
strict left side `A \ C`. -/
theorem IsUniversalParityGridControlledByMesh.not_subset_left_of_mem_meshTangle
    {G : SimpleGraph V} {w h t r : ℕ} {M : Mesh G w h}
    {B : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t → Set V}
    (hctrl : IsUniversalParityGridControlledByMesh M B) (hne : ∀ x, (B x).Nonempty)
    {A C : Set V} (hAC : (A, C) ∈ meshTangle G M r)
    (hord : (A ∩ C).encard < (t : ℕ∞)) :
    (∀ i : Fin (2 * t), ¬ ((⋃ x ∈ universalParityGridHoriz t i, B x) ⊆ A \ C)) ∧
      (∀ j : Fin (2 * t + 1), ¬ ((⋃ x ∈ universalParityGridVert t j, B x) ⊆ A \ C)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [CharP.cast_eq_zero, not_lt_zero] at hord
  · rcases hctrl with ⟨_, hH, hV⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨u, hu⟩ := universalParityGridHoriz_nonempty i
      obtain ⟨v, hv⟩ := hne u
      exact (hH i).not_subset_left_of_mem_meshTangle ⟨v, Set.mem_biUnion hu hv⟩ hAC hord
    · obtain ⟨u, hu⟩ := universalParityGridVert_nonempty ht j
      obtain ⟨v, hv⟩ := hne u
      exact (hV j).not_subset_left_of_mem_meshTangle ⟨v, Set.mem_biUnion hu hv⟩ hAC hord

/-- If `B` has nonempty branch sets and is controlled by `M` as a parity handle, then no
separation `(A, C) ∈ meshTangle G M r` of order `< t` contains any concentric cycle or radial
path union in its strict left side `A \ C`. -/
theorem IsParityHandleControlledByMesh.not_subset_left_of_mem_meshTangle
    {G : SimpleGraph V} {w h t r : ℕ} {M : Mesh G w h}
    {B : Fin t × Fin (4 * t) → Set V}
    (hctrl : IsParityHandleControlledByMesh M B) (hne : ∀ x, (B x).Nonempty)
    {A C : Set V} (hAC : (A, C) ∈ meshTangle G M r)
    (hord : (A ∩ C).encard < (t : ℕ∞)) :
    (∀ i : Fin t, ¬ ((⋃ x ∈ cylindricalConcentricCycle t (4 * t) i, B x) ⊆ A \ C)) ∧
      (∀ j : Fin (4 * t), ¬ ((⋃ x ∈ cylindricalRadialPath t (4 * t) j, B x) ⊆ A \ C)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [CharP.cast_eq_zero, not_lt_zero] at hord
  · rcases hctrl with ⟨_, hC, hR⟩
    have : NeZero t := ⟨by omega⟩
    have : NeZero (4 * t) := ⟨by omega⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨u, hu⟩ := cylindricalConcentricCycle_nonempty (k := t) (ℓ := 4 * t) i
      obtain ⟨v, hv⟩ := hne u
      exact (hC i).not_subset_left_of_mem_meshTangle ⟨v, Set.mem_biUnion hu hv⟩ hAC hord
    · obtain ⟨u, hu⟩ := cylindricalRadialPath_nonempty (k := t) (ℓ := 4 * t) j
      obtain ⟨v, hv⟩ := hne u
      exact (hR j).not_subset_left_of_mem_meshTangle ⟨v, Set.mem_biUnion hu hv⟩ hAC hord

/-! ### Concrete sanity checks -/

section SanityChecks

example : (universalParityGridHoriz 1 0).Nonempty := universalParityGridHoriz_nonempty 0

example : (universalParityGridVert 1 0).Nonempty := universalParityGridVert_nonempty le_rfl 0

private lemma walk_eq_of_bot {u v : V} (p : (⊥ : SimpleGraph V).Walk u v) : u = v := by
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

example {w h t : ℕ} (ht : 1 ≤ t) (M : Mesh (⊥ : SimpleGraph V) w h)
    {B : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t → Set V}
    (hne : ∀ x, (B x).Nonempty) (hdisj : Pairwise (fun x y ↦ Disjoint (B x) (B y))) :
    ¬ IsUniversalParityGridControlledByMesh M B := by
  rintro ⟨hw, hH, _⟩
  have hw0 : 0 < w := lt_of_lt_of_le ht (le_trans hw (min_le_left w h))
  obtain ⟨y, hy⟩ := M.horizSet_nonempty ⟨0, hw0⟩
  let i₀ : Fin (2 * t) := ⟨0, by omega⟩
  let x₁ : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t := .inl (i₀, ⟨0, by omega⟩)
  let x₂ : (Fin (2 * t) × Fin (2 * t + 1)) ⊕ Fin t := .inl (i₀, ⟨1, by omega⟩)
  obtain ⟨v₁, hv₁⟩ := hne x₁
  obtain ⟨v₂, hv₂⟩ := hne x₂
  have hv₁U : v₁ ∈ ⋃ x ∈ universalParityGridHoriz t i₀, B x := Set.mem_biUnion rfl hv₁
  have hv₂U : v₂ ∈ ⋃ x ∈ universalParityGridHoriz t i₀, B x := Set.mem_biUnion rfl hv₂
  have hZ : (∅ : Set V).encard < (t : ℕ∞) := by simp only [Set.encard_empty, Nat.cast_pos]; omega
  obtain ⟨p₁, _⟩ := hH i₀ ∅ hZ (Set.disjoint_empty _) ⟨0, hw0⟩ (Set.disjoint_empty _) v₁ hv₁U y hy
  obtain ⟨p₂, _⟩ := hH i₀ ∅ hZ (Set.disjoint_empty _) ⟨0, hw0⟩ (Set.disjoint_empty _) v₂ hv₂U y hy
  have heq : v₁ = v₂ := (walk_eq_of_bot p₁).trans (walk_eq_of_bot p₂).symm
  have hxne : x₁ ≠ x₂ := by
    intro h
    simp only [x₁, x₂, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    omega
  exact Set.disjoint_left.mp (hdisj hxne) hv₁ (heq ▸ hv₂)

example {w h t : ℕ} (ht : 1 ≤ t) (M : Mesh (⊥ : SimpleGraph V) w h)
    {B : Fin t × Fin (4 * t) → Set V}
    (hne : ∀ x, (B x).Nonempty) (hdisj : Pairwise (fun x y ↦ Disjoint (B x) (B y))) :
    ¬ IsParityHandleControlledByMesh M B := by
  rintro ⟨hw, hC, _⟩
  have hw0 : 0 < w := lt_of_lt_of_le ht (le_trans hw (min_le_left w h))
  obtain ⟨y, hy⟩ := M.horizSet_nonempty ⟨0, hw0⟩
  let i₀ : Fin t := ⟨0, by omega⟩
  let x₁ : Fin t × Fin (4 * t) := (i₀, ⟨0, by omega⟩)
  let x₂ : Fin t × Fin (4 * t) := (i₀, ⟨1, by omega⟩)
  obtain ⟨v₁, hv₁⟩ := hne x₁
  obtain ⟨v₂, hv₂⟩ := hne x₂
  have hv₁U : v₁ ∈ ⋃ x ∈ cylindricalConcentricCycle t (4 * t) i₀, B x := Set.mem_biUnion rfl hv₁
  have hv₂U : v₂ ∈ ⋃ x ∈ cylindricalConcentricCycle t (4 * t) i₀, B x := Set.mem_biUnion rfl hv₂
  have hZ : (∅ : Set V).encard < (t : ℕ∞) := by simp only [Set.encard_empty, Nat.cast_pos]; omega
  obtain ⟨p₁, _⟩ := hC i₀ ∅ hZ (Set.disjoint_empty _) ⟨0, hw0⟩ (Set.disjoint_empty _) v₁ hv₁U y hy
  obtain ⟨p₂, _⟩ := hC i₀ ∅ hZ (Set.disjoint_empty _) ⟨0, hw0⟩ (Set.disjoint_empty _) v₂ hv₂U y hy
  have heq : v₁ = v₂ := (walk_eq_of_bot p₁).trans (walk_eq_of_bot p₂).symm
  have hxne : x₁ ≠ x₂ := by
    intro h
    simp only [x₁, x₂, Prod.mk.injEq, Fin.ext_iff] at h
    omega
  exact Set.disjoint_left.mp (hdisj hxne) hv₁ (heq ▸ hv₂)

end SanityChecks

end SimpleGraph

end PaperLib
