/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Oriented Spherical Cellular Maps, Corner Alternation, and Melon Maps

This module formalizes oriented spherical cellular maps ($2$-sphere maps) satisfying Euler's
formula $|V| - |E| + |F| = 2$, the four corner sign types $(++), (--), (+-), (-+)$ around vertices
together with stop-corner alternation and the sink/source dichotomy, and $(h + 1)$-sector spherical
melon cellular maps.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.GroupTheory.SphericalCellularMap`,
  `PaperLib.GroupTheory.SphericalCellularMap.IsSphericalMap`: oriented cellular maps
  and the combinatorial $2$-sphere cellular map axioms.
- `PaperLib.GroupTheory.SphericalCellularMap.interiorFaces`,
  `PaperLib.GroupTheory.SphericalCellularMap.vertCorners`,
  `PaperLib.GroupTheory.SphericalCellularMap.faceCorners`,
  `PaperLib.GroupTheory.SphericalCellularMap.AreAdjacentInteriorFaces`: interior faces,
  vertex and face corner fibers, and interior face adjacency.
- `PaperLib.GroupTheory.dipoleSphericalMap`,
  `PaperLib.GroupTheory.switchedDipoleSphericalMap`,
  `PaperLib.GroupTheory.melonSphericalMap`: dipole digon maps and $(h + 1)$-sector
  spherical melon cellular maps.
- `PaperLib.GroupTheory.CornerSignType`,
  `PaperLib.GroupTheory.CornerSignType.IsStopSign`,
  `PaperLib.GroupTheory.SphericalCellularMap.cornerSignType`,
  `PaperLib.GroupTheory.SphericalCellularMap.IsStopCorner`,
  `PaperLib.GroupTheory.SphericalCellularMap.ppCorners`,
  `PaperLib.GroupTheory.SphericalCellularMap.mmCorners`,
  `PaperLib.GroupTheory.SphericalCellularMap.IsSinkVertex`,
  `PaperLib.GroupTheory.SphericalCellularMap.IsSourceVertex`: corner sign types,
  stop corners, sinks, and sources.

## Main results

- `PaperLib.GroupTheory.SphericalCellularMap.cornerVert_pow_nextVertCorner`,
  `PaperLib.GroupTheory.SphericalCellularMap.cornerFace_pow_nextFaceCorner`,
  `PaperLib.GroupTheory.SphericalCellularMap.card_interiorFaces_add_one`,
  `PaperLib.GroupTheory.SphericalCellularMap.AreAdjacentInteriorFaces.symm`:
  orbit invariance, interior face counts, and adjacency symmetry.
- `PaperLib.GroupTheory.SphericalCellularMap` alternation around vertices:
  `PaperLib.GroupTheory.SphericalCellularMap.cornerSignType_iter_nextVertCorner_eq_mm_of_pp`,
  `PaperLib.GroupTheory.SphericalCellularMap.cornerSignType_iter_nextVertCorner_eq_pp_of_mm`.
- `PaperLib.GroupTheory.SphericalCellularMap.card_ppCorners_eq_card_mmCorners`,
  `PaperLib.GroupTheory.SphericalCellularMap.isSinkVertex_or_isSourceVertex_of_no_ppCorners`,
  `PaperLib.GroupTheory.SphericalCellularMap.exists_next_isStopCorner_of_pp`,
  `PaperLib.GroupTheory.SphericalCellularMap.exists_next_isStopCorner_of_mm`:
  equality of $(++)$ and $(--)$ corner counts, sink/source dichotomy, and next stop corners.
- `PaperLib.GroupTheory.areAdjacentInteriorFaces_melonSphericalMap`:
  adjacency of consecutive interior faces in `PaperLib.GroupTheory.melonSphericalMap`.

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics, vol.
  173, Springer, Chapter 4 (Planar Graphs), doi:10.1007/978-3-662-70107-2.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Chapter 1 & Chapter 2, Section 2.2 (Euler Characteristic), ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

spherical cellular map, Euler characteristic, corner sign alternation, dipole map, melon map
-/

public section

namespace PaperLib.GroupTheory

section OrientedSphericalCellularMaps

/-- An oriented spherical cellular map ($2$-sphere map) with cell types $V$, $E$, $C$, and $F$. -/
@[ext]
structure SphericalCellularMap (V E C F : Type*) where
  /-- The distinguished exterior face $f_{\mathrm{ext}} \in F$. -/
  extFace : F
  /-- The vertex incident to each corner. -/
  cornerVert : C → V
  /-- The face incident to each corner. -/
  cornerFace : C → F
  /-- The anticlockwise cyclic permutation of corners around each vertex. -/
  nextVertCorner : Equiv.Perm C
  /-- The anticlockwise cyclic permutation of corners around each face boundary. -/
  nextFaceCorner : Equiv.Perm C
  /-- Whether the first radial half-edge of corner $c$ is oriented into
  `PaperLib.GroupTheory.SphericalCellularMap.cornerVert`. -/
  cornerInOrientedIntoVert : C → Bool
  /-- The directed edge traversed along the face boundary starting from corner $c$. -/
  cornerEdge : C → E

namespace SphericalCellularMap

variable {V E C F : Type*}

/-- Default inhabited instance for `SphericalCellularMap`. -/
instance instInhabitedSphericalCellularMap [Inhabited V] [Inhabited E] [Inhabited F] :
    Inhabited (SphericalCellularMap V E C F) where
  default :=
    { extFace := default
      cornerVert := fun _ ↦ default
      cornerFace := fun _ ↦ default
      nextVertCorner := 1
      nextFaceCorner := 1
      cornerInOrientedIntoVert := fun _ ↦ false
      cornerEdge := fun _ ↦ default }

/-- Typeclass asserting that `M : SphericalCellularMap V E C F` on finite cell types is an oriented
combinatorial $2$-sphere cellular map: `nextVertCorner` and `nextFaceCorner` preserve `cornerVert`
and `cornerFace` and act transitively on the fibers of each vertex and face, each edge $e \in E$
has two incident corners in `cornerEdge` with opposite radial orientations (`true` and `false`),
$|C| = 2|E|$, and Euler's formula $|V| - |E| + |F| = 2$ holds on the $2$-sphere. -/
class IsSphericalMap [Fintype V] [Fintype E] [DecidableEq E] [Fintype C] [Fintype F]
    (M : SphericalCellularMap V E C F) : Prop where
  /-- `nextVertCorner` preserves `cornerVert`. -/
  cornerVert_nextVertCorner : ∀ c : C, M.cornerVert (M.nextVertCorner c) = M.cornerVert c
  /-- Corners incident to the same vertex lie in one `nextVertCorner`-orbit. -/
  exists_pow_nextVertCorner :
    ∀ c₁ c₂ : C, M.cornerVert c₁ = M.cornerVert c₂ → ∃ n : ℕ, (M.nextVertCorner ^ n) c₁ = c₂
  /-- `nextFaceCorner` preserves `cornerFace`. -/
  cornerFace_nextFaceCorner : ∀ c : C, M.cornerFace (M.nextFaceCorner c) = M.cornerFace c
  /-- Corners incident to the same face lie in one `nextFaceCorner`-orbit. -/
  exists_pow_nextFaceCorner :
    ∀ c₁ c₂ : C, M.cornerFace c₁ = M.cornerFace c₂ → ∃ n : ℕ, (M.nextFaceCorner ^ n) c₁ = c₂
  /-- Every directed edge in $E$ has exactly two incident corners. -/
  cornerEdge_card : ∀ e : E, (Finset.univ.filter fun c ↦ M.cornerEdge c = e).card = 2
  /-- Every directed edge in $E$ has two incident corners of opposite radial orientations. -/
  exists_cornerEdge_orient :
    ∀ e : E, ∃ c₁ c₂ : C, M.cornerEdge c₁ = e ∧ M.cornerEdge c₂ = e ∧
      M.cornerInOrientedIntoVert c₁ = true ∧ M.cornerInOrientedIntoVert c₂ = false
  /-- The number of corners equals twice the number of edges. -/
  card_corners_eq_two_mul_edges : Fintype.card C = 2 * Fintype.card E
  /-- Euler's formula $|V| - |E| + |F| = 2$ holds on the $2$-sphere. -/
  euler_characteristic :
    (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (Fintype.card F : ℤ) = 2

/-- Characterization of `SphericalCellularMap.IsSphericalMap` in terms of combinatorial $2$-sphere
cellular map axioms. -/
@[grind =]
theorem isSphericalMap_iff [Fintype V] [Fintype E] [DecidableEq E] [Fintype C]
    [Fintype F] (M : SphericalCellularMap V E C F) : M.IsSphericalMap ↔
      (∀ c : C, M.cornerVert (M.nextVertCorner c) = M.cornerVert c) ∧
        (∀ c₁ c₂ : C, M.cornerVert c₁ = M.cornerVert c₂ →
          ∃ n : ℕ, (M.nextVertCorner ^ n) c₁ = c₂) ∧
        (∀ c : C, M.cornerFace (M.nextFaceCorner c) = M.cornerFace c) ∧
        (∀ c₁ c₂ : C, M.cornerFace c₁ = M.cornerFace c₂ →
          ∃ n : ℕ, (M.nextFaceCorner ^ n) c₁ = c₂) ∧
        (∀ e : E, (Finset.univ.filter fun c ↦ M.cornerEdge c = e).card = 2) ∧
        (∀ e : E, ∃ c₁ c₂ : C, M.cornerEdge c₁ = e ∧ M.cornerEdge c₂ = e ∧
          M.cornerInOrientedIntoVert c₁ = true ∧ M.cornerInOrientedIntoVert c₂ = false) ∧
        Fintype.card C = 2 * Fintype.card E ∧
        (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (Fintype.card F : ℤ) = 2 :=
  ⟨fun h ↦
      ⟨h.cornerVert_nextVertCorner, h.exists_pow_nextVertCorner, h.cornerFace_nextFaceCorner,
        h.exists_pow_nextFaceCorner, h.cornerEdge_card, h.exists_cornerEdge_orient,
        h.card_corners_eq_two_mul_edges, h.euler_characteristic⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

/-- Iterating `SphericalCellularMap.nextVertCorner` preserves the incident vertex. -/
theorem cornerVert_pow_nextVertCorner [Fintype V] [Fintype E] [DecidableEq E] [Fintype C]
    [Fintype F] (M : SphericalCellularMap V E C F) [M.IsSphericalMap] (n : ℕ) (c : C) :
    M.cornerVert ((M.nextVertCorner ^ n) c) = M.cornerVert c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, IsSphericalMap.cornerVert_nextVertCorner, ih]

/-- Iterating `SphericalCellularMap.nextFaceCorner` preserves the incident face. -/
theorem cornerFace_pow_nextFaceCorner [Fintype V] [Fintype E] [DecidableEq E] [Fintype C]
    [Fintype F] (M : SphericalCellularMap V E C F) [M.IsSphericalMap] (n : ℕ) (c : C) :
    M.cornerFace ((M.nextFaceCorner ^ n) c) = M.cornerFace c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, IsSphericalMap.cornerFace_nextFaceCorner, ih]

end SphericalCellularMap

end OrientedSphericalCellularMaps

section SphericalCellularMapSubsets

namespace SphericalCellularMap

variable {V E C F : Type*}

/-- The finite set $I = F \setminus \{f_{\mathrm{ext}}\}$ of interior faces of a spherical map. -/
def interiorFaces [Fintype F] [DecidableEq F] (M : SphericalCellularMap V E C F) : Finset F :=
  Finset.univ.erase M.extFace

/-- Definitional unfolding of `SphericalCellularMap.interiorFaces`. -/
lemma interiorFaces_def [Fintype F] [DecidableEq F] (M : SphericalCellularMap V E C F) :
    M.interiorFaces = Finset.univ.erase M.extFace := by rw [interiorFaces]

/-- A face belongs to `M.interiorFaces` if and only if it is not `M.extFace`. -/
@[simp, grind =]
lemma mem_interiorFaces_iff [Fintype F] [DecidableEq F] (M : SphericalCellularMap V E C F)
    (f : F) : f ∈ M.interiorFaces ↔ f ≠ M.extFace := by simp [interiorFaces]

/-- The exterior face `M.extFace` does not belong to `M.interiorFaces`. -/
theorem extFace_notMem_interiorFaces [Fintype F] [DecidableEq F]
    (M : SphericalCellularMap V E C F) : M.extFace ∉ M.interiorFaces := by
  simp

/-- Adding one for the exterior face to the number of interior faces recovers $|F|$. -/
theorem card_interiorFaces_add_one [Fintype F] [DecidableEq F] (M : SphericalCellularMap V E C F) :
    M.interiorFaces.card + 1 = Fintype.card F :=
  Finset.card_erase_add_one (Finset.mem_univ M.extFace)

/-- The number of interior faces of a spherical cellular map is $|F| - 1$. -/
theorem card_interiorFaces [Fintype F] [DecidableEq F] (M : SphericalCellularMap V E C F) :
    M.interiorFaces.card = Fintype.card F - 1 := by
  have h := M.card_interiorFaces_add_one
  omega

/-- The finite set of corners incident to a vertex $v \in V$. -/
def vertCorners [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F) (v : V) : Finset C :=
  Finset.univ.filter fun c ↦ M.cornerVert c = v

/-- Definitional unfolding of `SphericalCellularMap.vertCorners`. -/
lemma vertCorners_def [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F) (v : V) :
    M.vertCorners v = Finset.univ.filter fun c ↦ M.cornerVert c = v := by rw [vertCorners]

/-- Membership characterization for the vertex corner fiber `M.vertCorners v`. -/
@[simp, grind =]
lemma mem_vertCorners_iff [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F)
    (v : V) (c : C) : c ∈ M.vertCorners v ↔ M.cornerVert c = v := by simp [vertCorners]

/-- Every corner belongs to the vertex corner fiber of its incident vertex. -/
theorem mem_vertCorners_self [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F)
    (c : C) : c ∈ M.vertCorners (M.cornerVert c) :=
  (M.mem_vertCorners_iff (M.cornerVert c) c).mpr rfl

/-- The finite set of corners incident to a face $f \in F$. -/
def faceCorners [Fintype C] [DecidableEq F] (M : SphericalCellularMap V E C F) (f : F) : Finset C :=
  Finset.univ.filter fun c ↦ M.cornerFace c = f

/-- Definitional unfolding of `SphericalCellularMap.faceCorners`. -/
lemma faceCorners_def [Fintype C] [DecidableEq F] (M : SphericalCellularMap V E C F) (f : F) :
    M.faceCorners f = Finset.univ.filter fun c ↦ M.cornerFace c = f := by rw [faceCorners]

/-- Membership characterization for the face corner fiber `M.faceCorners f`. -/
@[simp, grind =]
theorem mem_faceCorners_iff [Fintype C] [DecidableEq F] (M : SphericalCellularMap V E C F)
    (f : F) (c : C) : c ∈ M.faceCorners f ↔ M.cornerFace c = f := by simp [faceCorners]

/-- Every corner belongs to the face corner fiber of its incident face. -/
theorem mem_faceCorners_self [Fintype C] [DecidableEq F] (M : SphericalCellularMap V E C F)
    (c : C) : c ∈ M.faceCorners (M.cornerFace c) :=
  (M.mem_faceCorners_iff (M.cornerFace c) c).mpr rfl

/-- Two distinct interior faces $f_1, f_2$ are adjacent if they share a boundary edge. -/
def AreAdjacentInteriorFaces [Fintype F] [DecidableEq F]
    (M : SphericalCellularMap V E C F) (f₁ f₂ : F) : Prop :=
  f₁ ∈ M.interiorFaces ∧ f₂ ∈ M.interiorFaces ∧ f₁ ≠ f₂ ∧
    ∃ c₁ c₂ : C, M.cornerFace c₁ = f₁ ∧ M.cornerFace c₂ = f₂ ∧ M.cornerEdge c₁ = M.cornerEdge c₂

/-- Definitional unfolding of `SphericalCellularMap.AreAdjacentInteriorFaces`. -/
lemma areAdjacentInteriorFaces_def [Fintype F] [DecidableEq F]
    (M : SphericalCellularMap V E C F) (f₁ f₂ : F) :
    M.AreAdjacentInteriorFaces f₁ f₂ =
      (f₁ ∈ M.interiorFaces ∧ f₂ ∈ M.interiorFaces ∧ f₁ ≠ f₂ ∧
        ∃ c₁ c₂ : C, M.cornerFace c₁ = f₁ ∧ M.cornerFace c₂ = f₂ ∧
          M.cornerEdge c₁ = M.cornerEdge c₂) := by rw [AreAdjacentInteriorFaces]

/-- Characterization of adjacent interior faces in a spherical cellular map. -/
@[grind =] theorem areAdjacentInteriorFaces_iff [Fintype F] [DecidableEq F]
    (M : SphericalCellularMap V E C F) (f₁ f₂ : F) : M.AreAdjacentInteriorFaces f₁ f₂ ↔
      f₁ ∈ M.interiorFaces ∧ f₂ ∈ M.interiorFaces ∧ f₁ ≠ f₂ ∧
        ∃ c₁ c₂ : C, M.cornerFace c₁ = f₁ ∧ M.cornerFace c₂ = f₂ ∧
          M.cornerEdge c₁ = M.cornerEdge c₂ := Iff.rfl

/-- Symmetry of interior face adjacency in a spherical cellular map. -/
theorem AreAdjacentInteriorFaces.symm [Fintype F] [DecidableEq F]
    {M : SphericalCellularMap V E C F} {f₁ f₂ : F} (h : M.AreAdjacentInteriorFaces f₁ f₂) :
    M.AreAdjacentInteriorFaces f₂ f₁ := by
  rcases h with ⟨hf₁, hf₂, hne, c₁, c₂, hc₁, hc₂, hedge⟩
  exact ⟨hf₂, hf₁, hne.symm, c₂, c₁, hc₂, hc₁, hedge.symm⟩

end SphericalCellularMap

end SphericalCellularMapSubsets

section CornerSignTypesAndDipoles

/-- The $2$-vertex, $2$-edge, $4$-corner, $2$-face dipole digon map on the $2$-sphere. -/
@[expose, simps]
def dipoleSphericalMap : SphericalCellularMap Bool Bool (Bool × Bool) Bool where
  extFace := false
  cornerVert := Prod.fst
  cornerFace := Prod.snd
  nextVertCorner := Equiv.prodCongr (Equiv.refl Bool) Equiv.boolNot
  nextFaceCorner := Equiv.prodCongr Equiv.boolNot (Equiv.refl Bool)
  cornerInOrientedIntoVert := fun c ↦ !c.1
  cornerEdge := Prod.snd

namespace SphericalCellularMap

/-- The dipole spherical cellular map `dipoleSphericalMap` satisfies the combinatorial $2$-sphere
map axioms. -/
instance instIsSphericalMapDipoleSphericalMap : dipoleSphericalMap.IsSphericalMap where
  cornerVert_nextVertCorner _ := rfl
  exists_pow_nextVertCorner := by
    rintro ⟨v₁, f₁⟩ ⟨v₂, f₂⟩ (rfl : v₁ = v₂)
    cases f₁ <;> cases f₂ <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  cornerFace_nextFaceCorner _ := rfl
  exists_pow_nextFaceCorner := by
    rintro ⟨v₁, f₁⟩ ⟨v₂, f₂⟩ (rfl : f₁ = f₂)
    cases v₁ <;> cases v₂ <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  cornerEdge_card e := by cases e <;> decide
  exists_cornerEdge_orient e := ⟨(false, e), (true, e), rfl, rfl, rfl, rfl⟩
  card_corners_eq_two_mul_edges := by decide
  euler_characteristic := by decide

end SphericalCellularMap

/-- Non-vacuity witness for `SphericalCellularMap.IsSphericalMap` on nontrivial finite cell
types. -/
theorem exists_isSphericalMap :
    ∃ M : SphericalCellularMap Bool Bool (Bool × Bool) Bool, M.IsSphericalMap :=
  ⟨dipoleSphericalMap, inferInstance⟩

/-- Replacing `SphericalCellularMap.nextVertCorner` in `dipoleSphericalMap` by
`SphericalCellularMap.nextFaceCorner` violates vertex preservation. -/
theorem not_isSphericalMap_dipoleWithFaceVert :
    ¬ ({ dipoleSphericalMap with nextVertCorner := dipoleSphericalMap.nextFaceCorner } :
        SphericalCellularMap Bool Bool (Bool × Bool) Bool).IsSphericalMap :=
  fun hM ↦ Bool.false_ne_true (hM.cornerVert_nextVertCorner (false, false)).symm

/-- Non-tautology witness for `SphericalCellularMap.IsSphericalMap` on nontrivial finite cell
types. -/
theorem exists_not_isSphericalMap :
    ∃ M : SphericalCellularMap Bool Bool (Bool × Bool) Bool, ¬ M.IsSphericalMap :=
  ⟨_, not_isSphericalMap_dipoleWithFaceVert⟩

/-- Variant of the dipole spherical cellular map in which the two edges have opposite orientations
between the two poles, so that corners of sign types $(++)$ and $(--)$ alternate around each vertex
and each edge has two incident corners of opposite radial orientations. -/
@[expose, simps]
def switchedDipoleSphericalMap : SphericalCellularMap Bool Bool (Bool × Bool) Bool :=
  { dipoleSphericalMap with
    cornerInOrientedIntoVert := Prod.snd
    cornerEdge := fun c ↦ if c.1 then !c.2 else c.2 }

namespace SphericalCellularMap

/-- The switched dipole map `switchedDipoleSphericalMap` satisfies the combinatorial $2$-sphere
map axioms. -/
instance instIsSphericalMapSwitchedDipoleSphericalMap :
    switchedDipoleSphericalMap.IsSphericalMap where
  cornerVert_nextVertCorner _ := rfl
  exists_pow_nextVertCorner := instIsSphericalMapDipoleSphericalMap.exists_pow_nextVertCorner
  cornerFace_nextFaceCorner _ := rfl
  exists_pow_nextFaceCorner := instIsSphericalMapDipoleSphericalMap.exists_pow_nextFaceCorner
  cornerEdge_card e := by cases e <;> decide
  exists_cornerEdge_orient e := by
    cases e
    · exact ⟨(true, true), (false, false), rfl, rfl, rfl, rfl⟩
    · exact ⟨(false, true), (true, false), rfl, rfl, rfl, rfl⟩
  card_corners_eq_two_mul_edges := by decide
  euler_characteristic := by decide

end SphericalCellularMap

/-- The four corner sign types $(++), (--), (+-), (-+)$ at a vertex of a spherical map. -/
inductive CornerSignType : Type
  | pp : CornerSignType
  | mm : CornerSignType
  | pm : CornerSignType
  | mp : CornerSignType
  deriving Repr

/-- Explicit kernel-reducible `DecidableEq` on `CornerSignType`. -/
@[expose, instance_reducible] def instDecidableEqCornerSignType : DecidableEq CornerSignType
  | .pp, .pp => isTrue rfl
  | .pp, .mm => isFalse CornerSignType.noConfusion
  | .pp, .pm => isFalse CornerSignType.noConfusion
  | .pp, .mp => isFalse CornerSignType.noConfusion
  | .mm, .pp => isFalse CornerSignType.noConfusion
  | .mm, .mm => isTrue rfl
  | .mm, .pm => isFalse CornerSignType.noConfusion
  | .mm, .mp => isFalse CornerSignType.noConfusion
  | .pm, .pp => isFalse CornerSignType.noConfusion
  | .pm, .mm => isFalse CornerSignType.noConfusion
  | .pm, .pm => isTrue rfl
  | .pm, .mp => isFalse CornerSignType.noConfusion
  | .mp, .pp => isFalse CornerSignType.noConfusion
  | .mp, .mm => isFalse CornerSignType.noConfusion
  | .mp, .pm => isFalse CornerSignType.noConfusion
  | .mp, .mp => isTrue rfl

attribute [instance] instDecidableEqCornerSignType

namespace CornerSignType

/-- Default inhabitant `CornerSignType.pp` for `CornerSignType`. -/
instance instInhabitedCornerSignType : Inhabited CornerSignType := ⟨.pp⟩

/-- `CornerSignType` has distinct elements `CornerSignType.pp` and `CornerSignType.mm`. -/
instance instNontrivialCornerSignType : Nontrivial CornerSignType :=
  ⟨⟨.pp, .mm, CornerSignType.noConfusion⟩⟩

/-- A corner sign type is a stop sign type if it is $(++)$ or $(--)$. -/
@[expose]
def IsStopSign (s : CornerSignType) : Prop := s = pp ∨ s = mm

/-- Definitional unfolding of `CornerSignType.IsStopSign`. -/
lemma isStopSign_def (s : CornerSignType) : s.IsStopSign = (s = pp ∨ s = mm) := rfl

/-- Characterization of stop corner sign types as $(++)$ or $(--)$. -/
@[grind =] theorem isStopSign_iff (s : CornerSignType) : s.IsStopSign ↔ s = pp ∨ s = mm :=
  Iff.rfl

/-- Positive witness: the corner sign type $(++)$ is a stop sign type. -/
@[simp] theorem isStopSign_pp : pp.IsStopSign := Or.inl rfl

/-- Positive witness: the corner sign type $(--)$ is a stop sign type. -/
@[simp] theorem isStopSign_mm : mm.IsStopSign := Or.inr rfl

/-- Negative witness: the corner sign type $(+-)$ is not a stop sign type. -/
@[simp] theorem not_isStopSign_pm : ¬ pm.IsStopSign := by rintro (h | h) <;> cases h

/-- Negative witness: the corner sign type $(-+)$ is not a stop sign type. -/
@[simp] theorem not_isStopSign_mp : ¬ mp.IsStopSign := by rintro (h | h) <;> cases h

/-- Explicit kernel-reducible `DecidablePred` on `CornerSignType.IsStopSign`. -/
@[expose, instance_reducible] def instDecidablePredIsStopSign : DecidablePred IsStopSign
  | pp => isTrue isStopSign_pp
  | mm => isTrue isStopSign_mm
  | pm => isFalse not_isStopSign_pm
  | mp => isFalse not_isStopSign_mp

attribute [instance] instDecidablePredIsStopSign

end CornerSignType

namespace SphericalCellularMap

variable {V E C F : Type*}

/-- Sign type of a corner $c$ from the radial orientations of $c$ and
`SphericalCellularMap.nextVertCorner`. -/
@[expose]
def cornerSignType (M : SphericalCellularMap V E C F) (c : C) : CornerSignType :=
  match M.cornerInOrientedIntoVert c, M.cornerInOrientedIntoVert (M.nextVertCorner c) with
  | true, false => .pp
  | false, true => .mm
  | true, true => .pm
  | false, false => .mp

/-- Definitional unfolding of `SphericalCellularMap.cornerSignType`. -/
lemma cornerSignType_def (M : SphericalCellularMap V E C F) (c : C) :
    M.cornerSignType c =
      match M.cornerInOrientedIntoVert c, M.cornerInOrientedIntoVert (M.nextVertCorner c) with
      | true, false => .pp
      | false, true => .mm
      | true, true => .pm
      | false, false => .mp := rfl

/-- Characterization of corners of sign type $(++)$. -/
@[grind =] lemma cornerSignType_eq_pp_iff (M : SphericalCellularMap V E C F) (c : C) :
    M.cornerSignType c = .pp ↔
      M.cornerInOrientedIntoVert c = true ∧
        M.cornerInOrientedIntoVert (M.nextVertCorner c) = false := by
  rw [cornerSignType_def]
  cases M.cornerInOrientedIntoVert c <;>
    cases M.cornerInOrientedIntoVert (M.nextVertCorner c) <;> simp

/-- Characterization of corners of sign type $(--)$. -/
@[grind =] lemma cornerSignType_eq_mm_iff (M : SphericalCellularMap V E C F) (c : C) :
    M.cornerSignType c = .mm ↔
      M.cornerInOrientedIntoVert c = false ∧
        M.cornerInOrientedIntoVert (M.nextVertCorner c) = true := by
  rw [cornerSignType_def]
  cases M.cornerInOrientedIntoVert c <;>
    cases M.cornerInOrientedIntoVert (M.nextVertCorner c) <;> simp

/-- Characterization of corners of sign type $(+-)$. -/
@[grind =] lemma cornerSignType_eq_pm_iff (M : SphericalCellularMap V E C F) (c : C) :
    M.cornerSignType c = .pm ↔
      M.cornerInOrientedIntoVert c = true ∧
        M.cornerInOrientedIntoVert (M.nextVertCorner c) = true := by
  rw [cornerSignType_def]
  cases M.cornerInOrientedIntoVert c <;>
    cases M.cornerInOrientedIntoVert (M.nextVertCorner c) <;> simp

/-- Characterization of corners of sign type $(-+)$. -/
@[grind =] lemma cornerSignType_eq_mp_iff (M : SphericalCellularMap V E C F) (c : C) :
    M.cornerSignType c = .mp ↔
      M.cornerInOrientedIntoVert c = false ∧
        M.cornerInOrientedIntoVert (M.nextVertCorner c) = false := by
  rw [cornerSignType_def]
  cases M.cornerInOrientedIntoVert c <;>
    cases M.cornerInOrientedIntoVert (M.nextVertCorner c) <;> simp

/-- A corner $c$ is a stop corner if its sign type is $(++)$ or $(--)$. -/
@[expose]
def IsStopCorner (M : SphericalCellularMap V E C F) (c : C) : Prop :=
  (M.cornerSignType c).IsStopSign

/-- Definitional unfolding of `SphericalCellularMap.IsStopCorner`. -/
lemma isStopCorner_def (M : SphericalCellularMap V E C F) (c : C) :
    M.IsStopCorner c = (M.cornerSignType c).IsStopSign := rfl

/-- Explicit decidability instance for `SphericalCellularMap.IsStopCorner`. -/
@[expose, instance_reducible]
def instDecidableIsStopCorner (M : SphericalCellularMap V E C F) (c : C) :
    Decidable (M.IsStopCorner c) :=
  CornerSignType.instDecidablePredIsStopSign (M.cornerSignType c)

attribute [instance] instDecidableIsStopCorner

/-- Characterization of stop corners as corners of sign type $(++)$ or $(--)$. -/
@[grind =] theorem isStopCorner_iff (M : SphericalCellularMap V E C F) (c : C) :
    M.IsStopCorner c ↔ M.cornerSignType c = .pp ∨ M.cornerSignType c = .mm := by
  rw [IsStopCorner, CornerSignType.isStopSign_iff]

/-- Non-stop corners preserve radial orientation around a vertex. -/
lemma not_isStopCorner_iff_orient_eq (M : SphericalCellularMap V E C F) (c : C) :
    ¬ M.IsStopCorner c ↔
      M.cornerInOrientedIntoVert (M.nextVertCorner c) = M.cornerInOrientedIntoVert c := by
  rw [isStopCorner_iff, cornerSignType_eq_pp_iff, cornerSignType_eq_mm_iff]
  cases M.cornerInOrientedIntoVert c <;>
    cases M.cornerInOrientedIntoVert (M.nextVertCorner c) <;> simp

/-- The finite set of corners of type $(++)$ incident to a vertex $v \in V$. -/
def ppCorners [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F) (v : V) : Finset C :=
  (M.vertCorners v).filter fun c ↦ M.cornerSignType c = .pp

/-- Definitional unfolding of `SphericalCellularMap.ppCorners`. -/
lemma ppCorners_def [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F) (v : V) :
    M.ppCorners v = (M.vertCorners v).filter fun c ↦ M.cornerSignType c = .pp := by
  rw [ppCorners]

/-- The finite set of corners of type $(--)$ incident to a vertex $v \in V$. -/
def mmCorners [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F) (v : V) : Finset C :=
  (M.vertCorners v).filter fun c ↦ M.cornerSignType c = .mm

/-- Definitional unfolding of `SphericalCellularMap.mmCorners`. -/
lemma mmCorners_def [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F) (v : V) :
    M.mmCorners v = (M.vertCorners v).filter fun c ↦ M.cornerSignType c = .mm := by
  rw [mmCorners]

/-- Membership characterization for `M.ppCorners v`. -/
@[grind =]
lemma mem_ppCorners_iff [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F)
    (v : V) (c : C) : c ∈ M.ppCorners v ↔ M.cornerVert c = v ∧ M.cornerSignType c = .pp := by
  simp [ppCorners]

/-- Membership characterization for `M.mmCorners v`. -/
@[grind =]
lemma mem_mmCorners_iff [Fintype C] [DecidableEq V] (M : SphericalCellularMap V E C F)
    (v : V) (c : C) : c ∈ M.mmCorners v ↔ M.cornerVert c = v ∧ M.cornerSignType c = .mm := by
  simp [mmCorners]

/-- A vertex $v \in V$ is a sink if all corners incident to $v$ have sign type $(+-)$. -/
def IsSinkVertex (M : SphericalCellularMap V E C F) (v : V) : Prop :=
  ∀ c : C, M.cornerVert c = v → M.cornerSignType c = .pm

/-- Definitional unfolding of `SphericalCellularMap.IsSinkVertex`. -/
lemma isSinkVertex_def (M : SphericalCellularMap V E C F) (v : V) :
    M.IsSinkVertex v = ∀ c : C, M.cornerVert c = v → M.cornerSignType c = .pm := by
  rw [IsSinkVertex]

/-- Characterization of a sink vertex in an oriented spherical cellular map. -/
@[grind =] theorem isSinkVertex_iff (M : SphericalCellularMap V E C F) (v : V) :
    M.IsSinkVertex v ↔ ∀ c : C, M.cornerVert c = v → M.cornerSignType c = .pm := Iff.rfl

/-- A vertex $v \in V$ is a source if all corners incident to $v$ have sign type $(-+)$. -/
def IsSourceVertex (M : SphericalCellularMap V E C F) (v : V) : Prop :=
  ∀ c : C, M.cornerVert c = v → M.cornerSignType c = .mp

/-- Definitional unfolding of `SphericalCellularMap.IsSourceVertex`. -/
lemma isSourceVertex_def (M : SphericalCellularMap V E C F) (v : V) :
    M.IsSourceVertex v = ∀ c : C, M.cornerVert c = v → M.cornerSignType c = .mp := by
  rw [IsSourceVertex]

/-- Characterization of a source vertex in an oriented spherical cellular map. -/
@[grind =] theorem isSourceVertex_iff (M : SphericalCellularMap V E C F) (v : V) :
    M.IsSourceVertex v ↔ ∀ c : C, M.cornerVert c = v → M.cornerSignType c = .mp := Iff.rfl

end SphericalCellularMap

end CornerSignTypesAndDipoles

section DipoleSphericalMapWitnesses

/-- Vertex `false` of `dipoleSphericalMap` is a sink vertex. -/
theorem isSinkVertex_dipoleSphericalMap_false : dipoleSphericalMap.IsSinkVertex false := by
  rintro ⟨v, f⟩ (rfl : v = false); cases f <;> rfl

/-- Vertex `true` of `dipoleSphericalMap` is not a sink vertex. -/
theorem not_isSinkVertex_dipoleSphericalMap_true : ¬ dipoleSphericalMap.IsSinkVertex true :=
  fun h ↦ CornerSignType.noConfusion (h (true, false) rfl)

/-- Vertex `true` of `dipoleSphericalMap` is a source vertex. -/
theorem isSourceVertex_dipoleSphericalMap_true : dipoleSphericalMap.IsSourceVertex true := by
  rintro ⟨v, f⟩ (rfl : v = true); cases f <;> rfl

/-- Vertex `false` of `dipoleSphericalMap` is not a source vertex. -/
theorem not_isSourceVertex_dipoleSphericalMap_false : ¬ dipoleSphericalMap.IsSourceVertex false :=
  fun h ↦ CornerSignType.noConfusion (h (false, false) rfl)

/-- Corner `(false, true)` of `switchedDipoleSphericalMap` has corner sign type $(++)$. -/
theorem cornerSignType_switchedDipoleSphericalMap :
    switchedDipoleSphericalMap.cornerSignType (false, true) = .pp := rfl

/-- Corner `(false, true)` of `switchedDipoleSphericalMap` is a stop corner. -/
theorem isStopCorner_switchedDipoleSphericalMap :
    switchedDipoleSphericalMap.IsStopCorner (false, true) :=
  (SphericalCellularMap.isStopCorner_iff _ _).mpr (Or.inl cornerSignType_switchedDipoleSphericalMap)

/-- Corner `(false, true)` of `dipoleSphericalMap` is not a stop corner. -/
theorem not_isStopCorner_dipoleSphericalMap : ¬ dipoleSphericalMap.IsStopCorner (false, true) := by
  rw [SphericalCellularMap.isStopCorner_iff]; rintro (h | h) <;> exact CornerSignType.noConfusion h

end DipoleSphericalMapWitnesses

section CornerAlternation

namespace SphericalCellularMap

variable {V E C F : Type*}

/-- Radial orientation is constant along a run of $k$ consecutive non-stop corners. -/
theorem cornerInOrientedIntoVert_pow_nextVertCorner_of_nonStop
    (M : SphericalCellularMap V E C F) (c : C) (k : ℕ)
    (hnon : ∀ j < k, ¬ M.IsStopCorner ((M.nextVertCorner ^ (j + 1)) c)) :
    M.cornerInOrientedIntoVert ((M.nextVertCorner ^ (k + 1)) c) =
      M.cornerInOrientedIntoVert (M.nextVertCorner c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := (not_isStopCorner_iff_orient_eq M _).mp (hnon k (Nat.lt_succ_self k))
    have hstep : (M.nextVertCorner ^ (k + 1 + 1)) c =
        M.nextVertCorner ((M.nextVertCorner ^ (k + 1)) c) := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep, hk, ih fun j hj ↦ hnon j (Nat.lt_succ_of_lt hj)]

/-- Alternation around a vertex: the first stop corner after a $(++)$ corner has type $(--)$. -/
theorem cornerSignType_iter_nextVertCorner_eq_mm_of_pp
    (M : SphericalCellularMap V E C F) (c : C) (k : ℕ)
    (hnon : ∀ j < k, ¬ M.IsStopCorner ((M.nextVertCorner ^ (j + 1)) c))
    (hnext : M.IsStopCorner ((M.nextVertCorner ^ (k + 1)) c)) (hpp : M.cornerSignType c = .pp) :
    M.cornerSignType ((M.nextVertCorner ^ (k + 1)) c) = .mm := by
  have horient := M.cornerInOrientedIntoVert_pow_nextVertCorner_of_nonStop c k hnon
  rcases (M.isStopCorner_iff ((M.nextVertCorner ^ (k + 1)) c)).mp hnext with hpp' | hmm'
  · have hfalse := ((M.cornerSignType_eq_pp_iff c).mp hpp).2
    have htrue := ((M.cornerSignType_eq_pp_iff _).mp hpp').1
    rw [horient, hfalse] at htrue
    exact False.elim (Bool.false_ne_true htrue)
  · exact hmm'

/-- Alternation around a vertex: the first stop corner after a $(--)$ corner has type $(++)$. -/
theorem cornerSignType_iter_nextVertCorner_eq_pp_of_mm
    (M : SphericalCellularMap V E C F) (c : C) (k : ℕ)
    (hnon : ∀ j < k, ¬ M.IsStopCorner ((M.nextVertCorner ^ (j + 1)) c))
    (hnext : M.IsStopCorner ((M.nextVertCorner ^ (k + 1)) c)) (hmm : M.cornerSignType c = .mm) :
    M.cornerSignType ((M.nextVertCorner ^ (k + 1)) c) = .pp := by
  have horient := M.cornerInOrientedIntoVert_pow_nextVertCorner_of_nonStop c k hnon
  rcases (M.isStopCorner_iff ((M.nextVertCorner ^ (k + 1)) c)).mp hnext with hpp' | hmm'
  · exact hpp'
  · have htrue := ((M.cornerSignType_eq_mm_iff c).mp hmm).2
    have hfalse := ((M.cornerSignType_eq_mm_iff _).mp hmm').1
    rw [horient, htrue] at hfalse
    exact False.elim (Bool.false_ne_true hfalse.symm)

private lemma card_sign_union_pm [Fintype C] [DecidableEq V] [DecidableEq C]
    (M : SphericalCellularMap V E C F) (v : V) (s : CornerSignType) (hne : s ≠ .pm)
    (T : Finset C)
    (hpart : (M.vertCorners v).filter (fun c ↦ M.cornerSignType c = s) ∪
        (M.vertCorners v).filter (fun c ↦ M.cornerSignType c = .pm) = T) :
    ((M.vertCorners v).filter fun c ↦ M.cornerSignType c = s).card +
      ((M.vertCorners v).filter fun c ↦ M.cornerSignType c = .pm).card = T.card := by
  have hdisj : Disjoint
      ((M.vertCorners v).filter fun c ↦ M.cornerSignType c = s)
      ((M.vertCorners v).filter fun c ↦ M.cornerSignType c = .pm) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [← Finset.card_union_of_disjoint hdisj, hpart]

/-- At any vertex $v$ of an oriented spherical cellular map, $|C_{++}(v)| = |C_{--}(v)|$. -/
theorem card_ppCorners_eq_card_mmCorners [Fintype V] [Fintype E] [DecidableEq E] [Fintype C]
    [Fintype F] [DecidableEq V] (M : SphericalCellularMap V E C F) [M.IsSphericalMap] (v : V) :
    (M.ppCorners v).card = (M.mmCorners v).card := by
  classical
  let S := M.vertCorners v
  let S₁ := S.filter fun c ↦ M.cornerInOrientedIntoVert c = true
  let S₂ := S.filter fun c ↦ M.cornerInOrientedIntoVert (M.nextVertCorner c) = true
  -- Step 1: `M.nextVertCorner` bijects `S₂` onto `S₁`.
  have hbij : S₂.card = S₁.card := by
    refine Finset.card_bij (fun c _ ↦ M.nextVertCorner c)
      (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ M.nextVertCorner.injective h) (fun c hc ↦ ?_)
    · simp only [S₂, S₁, S, Finset.mem_filter, mem_vertCorners_iff] at hc ⊢
      exact ⟨(IsSphericalMap.cornerVert_nextVertCorner c).trans hc.1, hc.2⟩
    · refine ⟨M.nextVertCorner.symm c, ?_, M.nextVertCorner.apply_symm_apply c⟩
      simp only [S₂, S₁, S, Finset.mem_filter, mem_vertCorners_iff] at hc ⊢
      have hv : M.cornerVert (M.nextVertCorner.symm c) = v := by
        rw [← IsSphericalMap.cornerVert_nextVertCorner (M.nextVertCorner.symm c),
          M.nextVertCorner.apply_symm_apply, hc.1]
      rw [M.nextVertCorner.apply_symm_apply]
      exact ⟨hv, hc.2⟩
  -- Step 2: Partition `S₁` as `C_{++}(v) ⊔ C_{+-}(v)` and `S₂` as `C_{--}(v) ⊔ C_{+-}(v)`.
  have hpart₁ : M.ppCorners v ∪ S.filter (fun c ↦ M.cornerSignType c = .pm) = S₁ := by
    ext c
    simp only [Finset.mem_union, ppCorners, S₁, S, Finset.mem_filter, mem_vertCorners_iff,
      cornerSignType_eq_pp_iff, cornerSignType_eq_pm_iff]
    cases M.cornerInOrientedIntoVert c <;>
      cases M.cornerInOrientedIntoVert (M.nextVertCorner c) <;> simp
  have hpart₂ : M.mmCorners v ∪ S.filter (fun c ↦ M.cornerSignType c = .pm) = S₂ := by
    ext c
    simp only [Finset.mem_union, mmCorners, S₂, S, Finset.mem_filter, mem_vertCorners_iff,
      cornerSignType_eq_mm_iff, cornerSignType_eq_pm_iff]
    cases M.cornerInOrientedIntoVert c <;>
      cases M.cornerInOrientedIntoVert (M.nextVertCorner c) <;> simp
  have hcard₁ := M.card_sign_union_pm v .pp CornerSignType.noConfusion S₁ hpart₁
  have hcard₂ := M.card_sign_union_pm v .mm CornerSignType.noConfusion S₂ hpart₂
  rw [← M.ppCorners_def v] at hcard₁
  rw [← M.mmCorners_def v] at hcard₂
  -- Step 3: Cancel `|C_{+-}(v)|` across `|S₁| = |S₂|`.
  omega

/-- At any vertex $v$ of an oriented spherical cellular map,
$C_{++}(v) = \emptyset \iff C_{--}(v) = \emptyset$. -/
theorem ppCorners_eq_empty_iff_mmCorners_eq_empty [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype C] [Fintype F] [DecidableEq V] (M : SphericalCellularMap V E C F) [M.IsSphericalMap]
    (v : V) : M.ppCorners v = ∅ ↔ M.mmCorners v = ∅ := by
  rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, M.card_ppCorners_eq_card_mmCorners v]

/-- Sink/source dichotomy: a vertex with no $(++)$ corners is either a sink or a source. -/
theorem isSinkVertex_or_isSourceVertex_of_no_ppCorners
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype C] [Fintype F] [DecidableEq V]
    (M : SphericalCellularMap V E C F) [M.IsSphericalMap] (v : V)
    (hpp : M.ppCorners v = ∅) : M.IsSinkVertex v ∨ M.IsSourceVertex v := by
  -- Step 1: Absence of `(++)` corners also excludes `(--)` corners, so every corner is non-stop.
  have hmm : M.mmCorners v = ∅ := (M.ppCorners_eq_empty_iff_mmCorners_eq_empty v).mp hpp
  have hnonStop : ∀ c : C, M.cornerVert c = v → ¬ M.IsStopCorner c := by
    intro c hc hstop
    rcases (M.isStopCorner_iff c).mp hstop with h1 | h2
    · exact Finset.notMem_empty c (hpp ▸ (M.mem_ppCorners_iff v c).mpr ⟨hc, h1⟩)
    · exact Finset.notMem_empty c (hmm ▸ (M.mem_mmCorners_iff v c).mpr ⟨hc, h2⟩)
  -- Step 2: Radial orientation is invariant along `M.nextVertCorner`-orbits at `v`.
  have hstep : ∀ (n : ℕ) (c : C), M.cornerVert c = v →
      M.cornerInOrientedIntoVert ((M.nextVertCorner ^ n) c) = M.cornerInOrientedIntoVert c := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro c hc
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hvn : M.cornerVert ((M.nextVertCorner ^ n) c) = v := by
        rw [M.cornerVert_pow_nextVertCorner, hc]
      rw [(M.not_isStopCorner_iff_orient_eq _).mp (hnonStop _ hvn), ih c hc]
  -- Step 3: Transitivity on the vertex fiber forces all corners at `v` to be `(+-)` or `(-+)`.
  by_cases hex : ∃ c₀ : C, M.cornerVert c₀ = v
  · rcases hex with ⟨c₀, hc₀⟩
    have horient : ∀ c, M.cornerVert c = v →
        M.cornerInOrientedIntoVert c = M.cornerInOrientedIntoVert c₀ := by
      intro c hc
      rcases IsSphericalMap.exists_pow_nextVertCorner c₀ c (hc₀.trans hc.symm) with ⟨n, rfl⟩
      exact hstep n c₀ hc₀
    cases hdir : M.cornerInOrientedIntoVert c₀
    · exact Or.inr fun c hc ↦ (cornerSignType_eq_mp_iff M c).mpr
        ⟨(horient c hc).trans hdir,
          (horient _ ((IsSphericalMap.cornerVert_nextVertCorner c).trans hc)).trans hdir⟩
    · exact Or.inl fun c hc ↦ (cornerSignType_eq_pm_iff M c).mpr
        ⟨(horient c hc).trans hdir,
          (horient _ ((IsSphericalMap.cornerVert_nextVertCorner c).trans hc)).trans hdir⟩
  · exact Or.inl fun c hc ↦ False.elim (hex ⟨c, hc⟩)

/-- Sink/source dichotomy when there are no corners of type $(--)$ at $v$. -/
theorem isSinkVertex_or_isSourceVertex_of_no_mmCorners
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype C] [Fintype F] [DecidableEq V]
    (M : SphericalCellularMap V E C F) [M.IsSphericalMap] (v : V)
    (hmm : M.mmCorners v = ∅) : M.IsSinkVertex v ∨ M.IsSourceVertex v :=
  M.isSinkVertex_or_isSourceVertex_of_no_ppCorners v
    ((M.ppCorners_eq_empty_iff_mmCorners_eq_empty v).mpr hmm)

private lemma exists_next_isStopCorner_of_exists_ne
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype C] [Fintype F]
    (M : SphericalCellularMap V E C F) [M.IsSphericalMap]
    {c c₂ : C} (hvert : M.cornerVert c = M.cornerVert c₂) (hne : c ≠ c₂)
    (hstop₂ : M.IsStopCorner c₂) :
    ∃ k : ℕ, (∀ j < k, ¬ M.IsStopCorner ((M.nextVertCorner ^ (j + 1)) c)) ∧
      M.IsStopCorner ((M.nextVertCorner ^ (k + 1)) c) := by
  classical
  rcases IsSphericalMap.exists_pow_nextVertCorner c c₂ hvert with ⟨n, hn⟩
  have hnNe : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hn
    exact hne hn
  have hex : ∃ m : ℕ, M.IsStopCorner ((M.nextVertCorner ^ (m + 1)) c) :=
    ⟨n - 1, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hnNe), hn]⟩
  exact ⟨Nat.find hex, fun j hj ↦ Nat.find_min hex hj, Nat.find_spec hex⟩

/-- Every $(++)$ corner $c$ at $v$ has a first subsequent stop corner $\sigma_V^{k+1}(c)$. -/
theorem exists_next_isStopCorner_of_pp
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype C] [Fintype F]
    (M : SphericalCellularMap V E C F) [M.IsSphericalMap]
    {v : V} {c : C} (hcv : M.cornerVert c = v) (hpp : M.cornerSignType c = .pp) :
    ∃ k : ℕ, (∀ j < k, ¬ M.IsStopCorner ((M.nextVertCorner ^ (j + 1)) c)) ∧
      M.IsStopCorner ((M.nextVertCorner ^ (k + 1)) c) := by
  classical
  have hppNe : M.ppCorners v ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨c, (M.mem_ppCorners_iff v c).mpr ⟨hcv, hpp⟩⟩
  rcases Finset.nonempty_iff_ne_empty.mpr
      (mt (M.ppCorners_eq_empty_iff_mmCorners_eq_empty v).mpr hppNe) with ⟨c₂, hc₂Mem⟩
  rcases (M.mem_mmCorners_iff v c₂).mp hc₂Mem with ⟨hc₂v, hmm₂⟩
  exact M.exists_next_isStopCorner_of_exists_ne (hcv.trans hc₂v.symm)
    (fun h ↦ by rw [h, hmm₂] at hpp; exact CornerSignType.noConfusion hpp)
    ((M.isStopCorner_iff c₂).mpr (Or.inr hmm₂))

/-- Every $(--)$ corner $c$ at $v$ has a first subsequent stop corner $\sigma_V^{k+1}(c)$. -/
theorem exists_next_isStopCorner_of_mm
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype C] [Fintype F]
    (M : SphericalCellularMap V E C F) [M.IsSphericalMap]
    {v : V} {c : C} (hcv : M.cornerVert c = v) (hmm : M.cornerSignType c = .mm) :
    ∃ k : ℕ, (∀ j < k, ¬ M.IsStopCorner ((M.nextVertCorner ^ (j + 1)) c)) ∧
      M.IsStopCorner ((M.nextVertCorner ^ (k + 1)) c) := by
  classical
  have hmmNe : M.mmCorners v ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨c, (M.mem_mmCorners_iff v c).mpr ⟨hcv, hmm⟩⟩
  rcases Finset.nonempty_iff_ne_empty.mpr
      (mt (M.ppCorners_eq_empty_iff_mmCorners_eq_empty v).mp hmmNe) with ⟨c₂, hc₂Mem⟩
  rcases (M.mem_ppCorners_iff v c₂).mp hc₂Mem with ⟨hc₂v, hpp₂⟩
  exact M.exists_next_isStopCorner_of_exists_ne (hcv.trans hc₂v.symm)
    (fun h ↦ by rw [h, hpp₂] at hmm; exact CornerSignType.noConfusion hmm)
    ((M.isStopCorner_iff c₂).mpr (Or.inl hpp₂))

end SphericalCellularMap

end CornerAlternation

section MelonSphericalMaps

/-- The $(h + 1)$-sector spherical melon cellular map on $S^2$ with $h$ interior faces. -/
@[expose]
def melonSphericalMap (h : ℕ) :
    SphericalCellularMap Bool (Fin (h + 1)) (Bool × Fin (h + 1)) (Fin (h + 1)) where
  extFace := 0
  cornerVert := Prod.fst
  cornerFace := Prod.snd
  nextVertCorner := Equiv.prodCongr (Equiv.refl Bool) (finRotate (h + 1))
  nextFaceCorner := Equiv.prodCongr Equiv.boolNot (Equiv.refl (Fin (h + 1)))
  cornerInOrientedIntoVert := fun c ↦ !c.1
  cornerEdge := fun c ↦ if c.1 then (finRotate (h + 1)).symm c.2 else c.2

/-- Definitional unfolding of `melonSphericalMap`. -/
lemma melonSphericalMap_def (h : ℕ) :
    melonSphericalMap h =
      { extFace := 0
        cornerVert := Prod.fst
        cornerFace := Prod.snd
        nextVertCorner := Equiv.prodCongr (Equiv.refl Bool) (finRotate (h + 1))
        nextFaceCorner := Equiv.prodCongr Equiv.boolNot (Equiv.refl (Fin (h + 1)))
        cornerInOrientedIntoVert := fun c ↦ !c.1
        cornerEdge := fun c ↦ if c.1 then (finRotate (h + 1)).symm c.2 else c.2 } := rfl

namespace SphericalCellularMap

/-- For every $h \in \mathbb{N}$, `melonSphericalMap` satisfies the combinatorial $2$-sphere
cellular map axioms. -/
instance instIsSphericalMapMelonSphericalMap (h : ℕ) : (melonSphericalMap h).IsSphericalMap := by
  have hprodPow : ∀ (n : ℕ) (a : Bool) (b : Fin (h + 1)),
      ((Equiv.prodCongr (Equiv.refl Bool) (finRotate (h + 1))) ^ n) (a, b) =
        (a, ((finRotate (h + 1)) ^ n) b) := by
    intro n a b
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl, ?_, ?_,
    fun e ↦ ⟨(false, e), (true, finRotate (h + 1) e), rfl, by simp [melonSphericalMap], rfl, rfl⟩,
    by simp, by simp⟩
  · rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ (rfl : v₁ = v₂)
    refine ⟨(i₂ - i₁).val, ?_⟩
    dsimp only [melonSphericalMap]
    rw [hprodPow, Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply,
      add_sub_cancel]
  · rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ (rfl : i₁ = i₂)
    cases v₁ <;> cases v₂ <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  · intro e
    have hflt : Finset.univ.filter
        (fun c : Bool × Fin (h + 1) ↦ (melonSphericalMap h).cornerEdge c = e) =
        {(false, e), (true, finRotate (h + 1) e)} := by
      ext ⟨b, i⟩
      cases b <;> simp [melonSphericalMap, sub_eq_iff_eq_add]
    rw [hflt]
    simp

end SphericalCellularMap

/-- The exterior face of `melonSphericalMap h` is `0`. -/
@[simp, grind =] lemma extFace_melonSphericalMap (h : ℕ) :
    (melonSphericalMap h).extFace = 0 := rfl

/-- The incident vertex of corner `c` in `melonSphericalMap h` is `c.1`. -/
@[simp, grind =] lemma cornerVert_melonSphericalMap (h : ℕ) (c : Bool × Fin (h + 1)) :
    (melonSphericalMap h).cornerVert c = c.1 := rfl

/-- The incident face of corner `c` in `melonSphericalMap h` is `c.2`. -/
@[simp, grind =] lemma cornerFace_melonSphericalMap (h : ℕ) (c : Bool × Fin (h + 1)) :
    (melonSphericalMap h).cornerFace c = c.2 := rfl

/-- Applying `nextVertCorner` to corner `c` in `melonSphericalMap h` rotates the face coordinate by
`finRotate (h + 1)`. -/
@[simp, grind =] lemma nextVertCorner_melonSphericalMap (h : ℕ) (c : Bool × Fin (h + 1)) :
    (melonSphericalMap h).nextVertCorner c = (c.1, finRotate (h + 1) c.2) := rfl

/-- Applying `nextFaceCorner` to corner `c` in `melonSphericalMap h` flips the vertex coordinate. -/
@[simp, grind =] lemma nextFaceCorner_melonSphericalMap (h : ℕ) (c : Bool × Fin (h + 1)) :
    (melonSphericalMap h).nextFaceCorner c = (!c.1, c.2) := rfl

/-- The radial orientation at corner `c` in `melonSphericalMap h` is `!c.1`. -/
@[simp, grind =] lemma cornerInOrientedIntoVert_melonSphericalMap (h : ℕ)
    (c : Bool × Fin (h + 1)) :
    (melonSphericalMap h).cornerInOrientedIntoVert c = !c.1 := rfl

/-- In `melonSphericalMap`, the south corner at sector $i_1 + 1$ has boundary edge
`Fin.succ i₁`. -/
@[simp, grind =] theorem cornerEdge_melonSphericalMap_false_succ (h : ℕ) (i₁ : Fin h) :
    (melonSphericalMap h).cornerEdge (false, Fin.succ i₁) = Fin.succ i₁ := rfl

/-- For $i_1 + 1 = i_2$, the north corner at sector $i_2 + 1$ has boundary edge
`Fin.succ i₁`. -/
theorem cornerEdge_melonSphericalMap_true_succ_of_add_one_eq {h : ℕ} {i₁ i₂ : Fin h}
    (hstep : i₁.val + 1 = i₂.val) :
    (melonSphericalMap h).cornerEdge (true, Fin.succ i₂) = Fin.succ i₁ := by
  have hneLast : Fin.succ i₁ ≠ Fin.last h := by
    intro heq
    have hval : (Fin.succ i₁).val = (Fin.last h).val := congrArg Fin.val heq
    simp only [Fin.val_succ, Fin.val_last] at hval
    omega
  have hrot : finRotate (h + 1) (Fin.succ i₁) = Fin.succ i₂ := by
    ext
    rw [coe_finRotate_of_ne_last hneLast, Fin.val_succ, Fin.val_succ, hstep]
  simp [melonSphericalMap, ← hrot]

/-- Consecutive interior faces of `melonSphericalMap` are adjacent interior faces. -/
theorem areAdjacentInteriorFaces_melonSphericalMap {h : ℕ} {i₁ i₂ : Fin h}
    (hstep : i₁.val + 1 = i₂.val) :
    (melonSphericalMap h).AreAdjacentInteriorFaces (Fin.succ i₁) (Fin.succ i₂) := by
  refine ⟨?_, ?_, ?_, (false, Fin.succ i₁), (true, Fin.succ i₂), rfl, rfl, ?_⟩
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_ne_zero]
  · intro heq
    have hval : i₁.val = i₂.val := congrArg Fin.val (Fin.succ_inj.mp heq)
    omega
  · rw [cornerEdge_melonSphericalMap_false_succ,
      cornerEdge_melonSphericalMap_true_succ_of_add_one_eq hstep]

/-- On `melonSphericalMap 2`, interior faces $1$ and $2$ are adjacent interior faces. -/
theorem areAdjacentInteriorFaces_melonSphericalMap_two :
    (melonSphericalMap 2).AreAdjacentInteriorFaces 1 2 :=
  areAdjacentInteriorFaces_melonSphericalMap (i₁ := ⟨0, by decide⟩) (i₂ := ⟨1, by decide⟩) rfl

/-- On `melonSphericalMap 2`, faces $0$ and $1$ are not adjacent interior faces. -/
theorem not_areAdjacentInteriorFaces_melonSphericalMap_two :
    ¬ (melonSphericalMap 2).AreAdjacentInteriorFaces 0 1 :=
  fun h ↦ (SphericalCellularMap.mem_interiorFaces_iff (melonSphericalMap 2) 0).mp h.1 rfl

/-- Non-vacuity witness for `SphericalCellularMap.AreAdjacentInteriorFaces`. -/
theorem exists_areAdjacentInteriorFaces :
    ∃ f₁ f₂ : Fin 3, (melonSphericalMap 2).AreAdjacentInteriorFaces f₁ f₂ :=
  ⟨1, 2, areAdjacentInteriorFaces_melonSphericalMap_two⟩

/-- Non-tautology witness for `SphericalCellularMap.AreAdjacentInteriorFaces`. -/
theorem exists_not_areAdjacentInteriorFaces :
    ∃ f₁ f₂ : Fin 3, f₁ ≠ f₂ ∧ ¬ (melonSphericalMap 2).AreAdjacentInteriorFaces f₁ f₂ :=
  ⟨0, 1, by decide, not_areAdjacentInteriorFaces_melonSphericalMap_two⟩

end MelonSphericalMaps

end PaperLib.GroupTheory
