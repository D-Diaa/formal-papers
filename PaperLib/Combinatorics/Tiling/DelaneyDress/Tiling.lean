module

public import TauCeti.MeasureTheory.Group.DirichletDomain.Basic

import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topological and Equivariant Tilings, Subgroup Restriction, and Dirichlet Tilings

This module develops the general theory of topological tilings and group-equivariant tilings on
arbitrary topological spaces, together with subgroup restriction, tile-transitivity index formulas,
conjugation of tile stabilizers, and the canonical bridge from `TauCeti.dirichletDomain` to
locally finite fundamental equivariant tilings. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.TopologicalTiling`: a covering of a topological space `X` by closed tiles with
  nonempty, pairwise disjoint interiors.
* `PaperLib.TopologicalTiling.IsLocallyFinite`, `PaperLib.TopologicalTiling.vertices`,
  `PaperLib.TopologicalTiling.edges`: local finiteness, planar tiling vertices (points meeting at
  least three tiles), and pairwise tile overlaps (intersections of distinct tiles, proved closed
  with empty interior).
* `PaperLib.EquivariantTiling`: a topological tiling invariant under a group action `MulAction G X`.
* `PaperLib.EquivariantTiling.tileStabilizer`, `PaperLib.EquivariantTiling.tileStabilizer_smul`:
  the stabilizer of a tile in `G` and its conjugation law under translation.
* `PaperLib.EquivariantTiling.IsTileTransitive`, `PaperLib.EquivariantTiling.IsTileKTransitive`,
  `PaperLib.EquivariantTiling.IsFundamentalTiling`: tile transitivity, finite-orbit
  tile-$k$-transitivity, and fundamental tilings.
* `PaperLib.EquivariantTiling.restrictSubgroup`,
  `PaperLib.EquivariantTiling.IsFundamentalTiling.restrictSubgroupOrbitEquivQuotient`,
  `PaperLib.EquivariantTiling.IsFundamentalTiling.isTileKTransitive_restrictSubgroup`: restriction
  of an equivariant tiling to a subgroup `H ≤ G`, the bijection between `H`-tile orbits and cosets
  `G ⧸ H`, and the index-$k$ transitivity theorem.
* `PaperLib.EquivariantTiling.dirichletTiling`,
  `PaperLib.EquivariantTiling.isLocallyFinite_dirichletTiling`,
  `PaperLib.EquivariantTiling.isFundamentalTiling_dirichletTiling`,
  `PaperLib.EquivariantTiling.dirichletTiling_smul_eq`: canonical bridge proving that the
  translates of `TauCeti.dirichletDomain G p` form a locally finite fundamental equivariant tiling.
* `PaperLib.EquivariantTiling.intIntervalTiling`, `PaperLib.EquivariantTiling.zmulSubgroup`,
  `PaperLib.EquivariantTiling.dihedralIntervalTiling`: concrete examples on `ℝ` exhibiting
  fundamental, tile-$k$-transitive ($k \ge 1$), and reflection-stabilized non-fundamental
  equivariant tilings.

## References

* Andreas W. M. Dress, *Presentations of discrete groups, acting on simply connected manifolds, in
  terms of parametrized systems of Coxeter matrices—A systematic approach*, Advances in Mathematics
  63 (1987), 196–212, DOI: 10.1016/0001-8708(87)90053-3.
* Andreas W. M. Dress and Daniel H. Huson, *On tilings of the plane*, Geometriae Dedicata 24
  (1987), 295–310, DOI: 10.1007/bf00181602.
* H. S. M. Coxeter and William O. J. Moser, *Generators and Relations for Discrete Groups*,
  4th ed., Springer, 1980, DOI: 10.1007/978-3-662-21943-0.
* Lorenzo Sadun, *Topology of Tiling Spaces*, University Lecture Series 46, American Mathematical
  Society, 2008, DOI: 10.1090/ulect/046.
-/

public section

open Set MulAction
open scoped Pointwise Topology

namespace PaperLib

/-! ### Topological tilings -/

/-- A **topological tiling** of a topological space `X`: a family of closed subsets (`tiles`)
with nonempty, pairwise disjoint interiors covering `X`. -/
@[ext]
structure TopologicalTiling (X : Type*) [TopologicalSpace X] where
  /-- The collection of tiles covering `X`. -/
  tiles : Set (Set X)
  /-- Every tile is closed. -/
  isClosed_mem : ∀ T ∈ tiles, IsClosed T
  /-- Every tile has nonempty interior. -/
  nonempty_interior_mem : ∀ T ∈ tiles, (interior T).Nonempty
  /-- The tiles cover the entire space. -/
  sUnion_eq_univ : ⋃₀ tiles = Set.univ
  /-- Distinct tiles have disjoint interiors. -/
  pairwiseDisjoint_interior : tiles.Pairwise (Function.onFun Disjoint interior)

namespace TopologicalTiling

section Basic

variable {X : Type*} [TopologicalSpace X] (𝒯 : TopologicalTiling X)

/-- Every point of `X` belongs to at least one tile of `𝒯`. -/
theorem exists_mem_tile (x : X) : ∃ T ∈ 𝒯.tiles, x ∈ T := by
  have hx : x ∈ ⋃₀ 𝒯.tiles := by
    rw [𝒯.sUnion_eq_univ]
    trivial
  exact Set.mem_sUnion.mp hx

/-- Every tile of `𝒯` is nonempty. -/
theorem nonempty_mem {T : Set X} (hT : T ∈ 𝒯.tiles) : T.Nonempty :=
  (𝒯.nonempty_interior_mem T hT).mono interior_subset

/-- A topological tiling of a nonempty space has at least one tile. -/
theorem nonempty_tiles [Nonempty X] : 𝒯.tiles.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨T, hT, _⟩ := 𝒯.exists_mem_tile x
  exact ⟨T, hT⟩

/-- Distinct tiles in `𝒯` have disjoint interiors. -/
theorem disjoint_interior {T₁ T₂ : Set X} (h₁ : T₁ ∈ 𝒯.tiles) (h₂ : T₂ ∈ 𝒯.tiles)
    (hne : T₁ ≠ T₂) : Disjoint (interior T₁) (interior T₂) :=
  𝒯.pairwiseDisjoint_interior h₁ h₂ hne

/-- A point lying in the interior of two tiles of `𝒯` forces those tiles to coincide. -/
theorem eq_of_mem_interior {T₁ T₂ : Set X} {x : X} (h₁ : T₁ ∈ 𝒯.tiles) (h₂ : T₂ ∈ 𝒯.tiles)
    (hx₁ : x ∈ interior T₁) (hx₂ : x ∈ interior T₂) : T₁ = T₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (𝒯.disjoint_interior h₁ h₂ hne) hx₁ hx₂

/-- A topological tiling `𝒯` is **locally finite** if the family of its tiles is locally finite
in `X`. -/
def IsLocallyFinite : Prop :=
  LocallyFinite fun T : 𝒯.tiles ↦ (T : Set X)

theorem isLocallyFinite_def :
    𝒯.IsLocallyFinite ↔ LocallyFinite fun T : 𝒯.tiles ↦ (T : Set X) :=
  Iff.rfl

@[grind =]
theorem isLocallyFinite_iff :
    𝒯.IsLocallyFinite ↔ LocallyFinite fun T : 𝒯.tiles ↦ (T : Set X) :=
  Iff.rfl

/-- In a locally finite tiling, every point belongs to only finitely many tiles. -/
theorem IsLocallyFinite.finite_tiles_mem {𝒯 : TopologicalTiling X} (h : 𝒯.IsLocallyFinite)
    (x : X) : {T ∈ 𝒯.tiles | x ∈ T}.Finite := by
  obtain ⟨U, hxU, hfin⟩ := h x
  have hsub : {T : 𝒯.tiles | ((T : Set X) ∩ {x}).Nonempty} ⊆
      {T : 𝒯.tiles | ((T : Set X) ∩ U).Nonempty} := by
    intro T ⟨y, hyT, hyx⟩
    exact ⟨y, hyT, hyx ▸ mem_of_mem_nhds hxU⟩
  have hfin' : {T : 𝒯.tiles | x ∈ (T : Set X)}.Finite := by
    refine (hfin.subset hsub).subset ?_
    intro T hxT
    exact ⟨x, hxT, rfl⟩
  have himg : Subtype.val '' {T : 𝒯.tiles | x ∈ (T : Set X)} = {T ∈ 𝒯.tiles | x ∈ T} := by
    ext T
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      exists_prop]
  rw [← himg]
  exact hfin'.image Subtype.val

/-- The **vertices** of a topological tiling `𝒯` under the planar (2D) tiling convention: points
belonging to at least three tiles. Note that the threshold `3 ≤ encard` reflects the planar
convention rather than a dimension-independent notion on arbitrary topological spaces. -/
def vertices : Set X := {x : X | 3 ≤ {T ∈ 𝒯.tiles | x ∈ T}.encard}

theorem vertices_def : 𝒯.vertices = {x : X | 3 ≤ {T ∈ 𝒯.tiles | x ∈ T}.encard} := by
  unfold vertices; rfl

@[simp, grind =]
theorem mem_vertices_iff {x : X} : x ∈ 𝒯.vertices ↔ 3 ≤ {T ∈ 𝒯.tiles | x ∈ T}.encard := Iff.rfl

/-- In a tiling whose tiles are regular closed (`closure (interior S) = S`), no interior point of a
tile belongs to any other tile, and in particular no interior point is a vertex. -/
theorem notMem_vertices_of_mem_interior (hreg : ∀ S ∈ 𝒯.tiles, closure (interior S) = S)
    {T : Set X} {x : X} (hT : T ∈ 𝒯.tiles) (hx : x ∈ interior T) : x ∉ 𝒯.vertices := by
  intro hv
  have hsub : {S ∈ 𝒯.tiles | x ∈ S} ⊆ {T} := by
    intro S ⟨hS, hxS⟩
    rw [mem_singleton_iff]
    by_contra hne
    have hdisj : Disjoint (interior T) (closure (interior S)) :=
      (𝒯.disjoint_interior hT hS (Ne.symm hne)).closure_right isOpen_interior
    rw [hreg S hS] at hdisj
    exact Set.disjoint_left.mp hdisj hx hxS
  have hle : {S ∈ 𝒯.tiles | x ∈ S}.encard ≤ 1 := by
    calc {S ∈ 𝒯.tiles | x ∈ S}.encard ≤ ({T} : Set (Set X)).encard := Set.encard_le_encard hsub
      _ = 1 := Set.encard_singleton T
  exact absurd (hv.trans hle) (by decide)

/-- The **edges** (pairwise overlaps) of a topological tiling `𝒯`: all intersections `T₁ ∩ T₂`
of distinct tiles `T₁, T₂ ∈ 𝒯.tiles`. Note that `∅` belongs to `𝒯.edges` whenever `𝒯` contains
two disjoint tiles. -/
def edges : Set (Set X) :=
  {E : Set X | ∃ T₁ ∈ 𝒯.tiles, ∃ T₂ ∈ 𝒯.tiles, T₁ ≠ T₂ ∧ E = T₁ ∩ T₂}

theorem edges_def :
    𝒯.edges = {E : Set X | ∃ T₁ ∈ 𝒯.tiles, ∃ T₂ ∈ 𝒯.tiles, T₁ ≠ T₂ ∧ E = T₁ ∩ T₂} := by
  unfold edges; rfl

@[grind =]
theorem mem_edges_iff {E : Set X} :
    E ∈ 𝒯.edges ↔ ∃ T₁ ∈ 𝒯.tiles, ∃ T₂ ∈ 𝒯.tiles, T₁ ≠ T₂ ∧ E = T₁ ∩ T₂ := Iff.rfl

/-- Every tiling edge is closed. -/
theorem isClosed_of_mem_edges {E : Set X} (hE : E ∈ 𝒯.edges) : IsClosed E := by
  obtain ⟨T₁, h₁, T₂, h₂, _, rfl⟩ := hE
  exact (𝒯.isClosed_mem T₁ h₁).inter (𝒯.isClosed_mem T₂ h₂)

/-- Every tiling edge has empty interior, because distinct tiles have disjoint interiors. -/
theorem interior_eq_empty_of_mem_edges {E : Set X} (hE : E ∈ 𝒯.edges) : interior E = ∅ := by
  obtain ⟨T₁, h₁, T₂, h₂, hne, rfl⟩ := hE
  rw [interior_inter]
  exact Set.disjoint_iff_inter_eq_empty.mp (𝒯.disjoint_interior h₁ h₂ hne)

end Basic

end TopologicalTiling

/-! ### Equivariant tilings -/

/-- An **equivariant tiling** `(𝒯, G)` of a topological space `X`: a topological tiling whose tile
set is preserved by the group action `MulAction G X`. -/
@[ext]
structure EquivariantTiling (G : Type*) (X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] extends TopologicalTiling X where
  /-- The group action maps tiles to tiles. -/
  smul_mem : ∀ (g : G) {T : Set X}, T ∈ tiles → g • T ∈ tiles

namespace EquivariantTiling

section Action

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- The group `G` acts on the subtype of tiles `𝒯.tiles` of an equivariant tiling `𝒯`. -/
instance instMulActionTiles (𝒯 : EquivariantTiling G X) : MulAction G 𝒯.tiles where
  smul g T := ⟨g • (T : Set X), 𝒯.smul_mem g T.2⟩
  one_smul T := Subtype.ext (one_smul G (T : Set X))
  mul_smul g₁ g₂ T := Subtype.ext (mul_smul g₁ g₂ (T : Set X))

@[simp, grind =]
theorem coe_smul_tile (𝒯 : EquivariantTiling G X) (g : G) (T : 𝒯.tiles) :
    ((g • T : 𝒯.tiles) : Set X) = g • (T : Set X) := rfl

@[simp, grind =]
theorem smul_mem_iff (𝒯 : EquivariantTiling G X) (g : G) {T : Set X} :
    g • T ∈ 𝒯.tiles ↔ T ∈ 𝒯.tiles :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using 𝒯.smul_mem g⁻¹ h, 𝒯.smul_mem g⟩

/-- The symmetry group `G` preserves the vertex set of `𝒯`. -/
@[grind =]
theorem smul_mem_vertices_iff (𝒯 : EquivariantTiling G X) (g : G) {x : X} :
    g • x ∈ 𝒯.vertices ↔ x ∈ 𝒯.vertices := by
  simp only [TopologicalTiling.mem_vertices_iff]
  have himg : (fun T : Set X ↦ g • T) '' {T ∈ 𝒯.tiles | x ∈ T} =
      {T ∈ 𝒯.tiles | g • x ∈ T} := by
    ext T
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨S, ⟨hS, hxS⟩, rfl⟩
      exact ⟨𝒯.smul_mem g hS, smul_mem_smul_set hxS⟩
    · rintro ⟨hT, hgxT⟩
      refine ⟨g⁻¹ • T, ⟨𝒯.smul_mem g⁻¹ hT, ?_⟩, smul_inv_smul g T⟩
      simpa only [inv_smul_smul] using smul_mem_smul_set (a := g⁻¹) hgxT
  rw [← himg, Function.Injective.encard_image (MulAction.injective g) _]

/-- The symmetry group `G` preserves the set of tiling edges of `𝒯`. -/
@[grind =]
theorem smul_mem_edges_iff (𝒯 : EquivariantTiling G X) (g : G) {E : Set X} :
    g • E ∈ 𝒯.edges ↔ E ∈ 𝒯.edges := by
  constructor
  · rintro ⟨T₁, h₁, T₂, h₂, hne, heq⟩
    refine ⟨g⁻¹ • T₁, 𝒯.smul_mem g⁻¹ h₁, g⁻¹ • T₂, 𝒯.smul_mem g⁻¹ h₂,
      fun h ↦ hne ((MulAction.injective g⁻¹) h), ?_⟩
    rw [← smul_set_inter, ← heq, inv_smul_smul]
  · rintro ⟨T₁, h₁, T₂, h₂, hne, rfl⟩
    exact ⟨g • T₁, 𝒯.smul_mem g h₁, g • T₂, 𝒯.smul_mem g h₂,
      fun h ↦ hne ((MulAction.injective g) h), smul_set_inter⟩

/-- The **tile stabilizer** of a subset `T` under `G`: the subgroup `MulAction.stabilizer G T`.
This convenience wrapper on `EquivariantTiling` depends only on the group action on `X`. -/
def tileStabilizer (_𝒯 : EquivariantTiling G X) (T : Set X) : Subgroup G :=
  MulAction.stabilizer G T

theorem tileStabilizer_def (𝒯 : EquivariantTiling G X) (T : Set X) :
    𝒯.tileStabilizer T = MulAction.stabilizer G T := by
  unfold tileStabilizer; rfl

@[simp, grind =]
theorem mem_tileStabilizer_iff (𝒯 : EquivariantTiling G X) {T : Set X} {g : G} :
    g ∈ 𝒯.tileStabilizer T ↔ g • T = T := Iff.rfl

/-- Translating a tile conjugates its stabilizer by `MulAut.conj g`. -/
theorem tileStabilizer_smul (𝒯 : EquivariantTiling G X) (g : G) (T : Set X) :
    𝒯.tileStabilizer (g • T) = Subgroup.map (MulAut.conj g).toMonoidHom (𝒯.tileStabilizer T) := by
  ext h
  simp only [mem_tileStabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, by group⟩
    rw [mul_smul, mul_smul, hh, inv_smul_smul]
  · rintro ⟨k, hk, rfl⟩
    rw [mul_smul, mul_smul, inv_smul_smul, hk]

/-- An equivariant tiling `𝒯` is **tile-transitive** (isohedral) if `G` acts pretransitively on
the set of tiles `𝒯.tiles`. -/
def IsTileTransitive (𝒯 : EquivariantTiling G X) : Prop :=
  MulAction.IsPretransitive G 𝒯.tiles

theorem isTileTransitive_def (𝒯 : EquivariantTiling G X) :
    𝒯.IsTileTransitive ↔ MulAction.IsPretransitive G 𝒯.tiles := Iff.rfl

theorem isTileTransitive_iff (𝒯 : EquivariantTiling G X) :
    𝒯.IsTileTransitive ↔ ∀ T₁ ∈ 𝒯.tiles, ∀ T₂ ∈ 𝒯.tiles, ∃ g : G, g • T₁ = T₂ := by
  constructor
  · intro h T₁ h₁ T₂ h₂
    obtain ⟨g, hg⟩ := h.exists_smul_eq ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  · intro h
    refine ⟨fun T₁ T₂ ↦ ?_⟩
    obtain ⟨g, hg⟩ := h T₁.1 T₁.2 T₂.1 T₂.2
    exact ⟨g, Subtype.ext hg⟩

/-- An equivariant tiling `𝒯` is **tile-$k$-transitive** if the quotient of tiles by `G`-orbits is
finite and has cardinality `k` (guarding against the totalized value `Nat.card = 0` for infinite
quotients). -/
def IsTileKTransitive (𝒯 : EquivariantTiling G X) (k : ℕ) : Prop :=
  Finite (Quotient (MulAction.orbitRel G 𝒯.tiles)) ∧
    Nat.card (Quotient (MulAction.orbitRel G 𝒯.tiles)) = k

theorem isTileKTransitive_def (𝒯 : EquivariantTiling G X) (k : ℕ) :
    𝒯.IsTileKTransitive k ↔
      Finite (Quotient (MulAction.orbitRel G 𝒯.tiles)) ∧
        Nat.card (Quotient (MulAction.orbitRel G 𝒯.tiles)) = k := Iff.rfl

@[grind =]
theorem isTileKTransitive_iff (𝒯 : EquivariantTiling G X) (k : ℕ) :
    𝒯.IsTileKTransitive k ↔
      Finite (Quotient (MulAction.orbitRel G 𝒯.tiles)) ∧
        Nat.card (Quotient (MulAction.orbitRel G 𝒯.tiles)) = k := Iff.rfl

/-- On a nonempty space, tile-$1$-transitivity is equivalent to tile transitivity. -/
theorem isTileKTransitive_one_iff [Nonempty X] (𝒯 : EquivariantTiling G X) :
    𝒯.IsTileKTransitive 1 ↔ 𝒯.IsTileTransitive := by
  have hne : Nonempty (Quotient (MulAction.orbitRel G 𝒯.tiles)) := by
    obtain ⟨T, hT⟩ := 𝒯.toTopologicalTiling.nonempty_tiles
    exact ⟨Quotient.mk (MulAction.orbitRel G 𝒯.tiles) ⟨T, hT⟩⟩
  rw [isTileKTransitive_iff, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨_, hsub, _⟩
    rw [isTileTransitive_iff]
    intro T₁ h₁ T₂ h₂
    have heq : Quotient.mk (MulAction.orbitRel G 𝒯.tiles) ⟨T₁, h₁⟩ =
        Quotient.mk (MulAction.orbitRel G 𝒯.tiles) ⟨T₂, h₂⟩ := hsub.elim _ _
    obtain ⟨g, hg⟩ := Quotient.exact heq
    exact ⟨g⁻¹, by
      have hv : g • T₂ = T₁ := congrArg Subtype.val hg
      rw [← hv, inv_smul_smul]⟩
  · intro htr
    have hsub : Subsingleton (Quotient (MulAction.orbitRel G 𝒯.tiles)) := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      induction q₁ using Quotient.inductionOn with
      | h T₁ =>
        induction q₂ using Quotient.inductionOn with
        | h T₂ =>
          obtain ⟨g, hg⟩ := (isTileTransitive_iff 𝒯).mp htr T₂.1 T₂.2 T₁.1 T₁.2
          exact Quotient.sound ⟨g, Subtype.ext hg⟩
    exact ⟨inferInstance, hsub, hne⟩

/-- An equivariant tiling `𝒯` is a **fundamental tiling** if `G` acts transitively on `𝒯.tiles`
and every tile has trivial stabilizer. -/
def IsFundamentalTiling (𝒯 : EquivariantTiling G X) : Prop :=
  𝒯.IsTileTransitive ∧ ∀ T ∈ 𝒯.tiles, 𝒯.tileStabilizer T = ⊥

theorem isFundamentalTiling_def (𝒯 : EquivariantTiling G X) :
    𝒯.IsFundamentalTiling ↔ 𝒯.IsTileTransitive ∧ ∀ T ∈ 𝒯.tiles, 𝒯.tileStabilizer T = ⊥ := Iff.rfl

@[grind =]
theorem isFundamentalTiling_iff (𝒯 : EquivariantTiling G X) :
    𝒯.IsFundamentalTiling ↔ 𝒯.IsTileTransitive ∧ ∀ T ∈ 𝒯.tiles, 𝒯.tileStabilizer T = ⊥ := Iff.rfl

/-- In a fundamental tiling, distinct group elements send any tile to distinct tiles. -/
theorem IsFundamentalTiling.eq_of_smul_eq {𝒯 : EquivariantTiling G X}
    (h : 𝒯.IsFundamentalTiling) {T : Set X} (hT : T ∈ 𝒯.tiles) {g₁ g₂ : G}
    (heq : g₁ • T = g₂ • T) : g₁ = g₂ := by
  have hmem : g₂⁻¹ * g₁ ∈ 𝒯.tileStabilizer T := by
    rw [mem_tileStabilizer_iff, mul_smul, heq, inv_smul_smul]
  rw [h.2 T hT, Subgroup.mem_bot] at hmem
  exact (eq_of_inv_mul_eq_one hmem).symm

/-- Every fundamental tiling of a nonempty space is tile-$1$-transitive. -/
theorem IsFundamentalTiling.isTileKTransitive_one [Nonempty X] {𝒯 : EquivariantTiling G X}
    (h : 𝒯.IsFundamentalTiling) : 𝒯.IsTileKTransitive 1 :=
  (𝒯.isTileKTransitive_one_iff).mpr h.1

/-- Restriction of a `G`-equivariant tiling to a subgroup `H ≤ G`. -/
@[expose]
def restrictSubgroup (𝒯 : EquivariantTiling G X) (H : Subgroup G) : EquivariantTiling H X where
  toTopologicalTiling := 𝒯.toTopologicalTiling
  smul_mem h _ hT := 𝒯.smul_mem (h : G) hT

@[simp, grind =]
theorem restrictSubgroup_tiles (𝒯 : EquivariantTiling G X) (H : Subgroup G) :
    (𝒯.restrictSubgroup H).tiles = 𝒯.tiles := rfl

@[simp, grind =]
theorem restrictSubgroup_toTopologicalTiling (𝒯 : EquivariantTiling G X) (H : Subgroup G) :
    (𝒯.restrictSubgroup H).toTopologicalTiling = 𝒯.toTopologicalTiling := rfl

/-- The tile stabilizer under a subgroup `H ≤ G` is the comap of the full tile stabilizer. -/
theorem tileStabilizer_restrictSubgroup (𝒯 : EquivariantTiling G X) (H : Subgroup G) (T : Set X) :
    (𝒯.restrictSubgroup H).tileStabilizer T = (𝒯.tileStabilizer T).comap H.subtype := by
  unfold tileStabilizer; rfl

/-- For a fundamental tiling `𝒯` of a nonempty space and any subgroup `H ≤ G`, the `H`-tile
orbits of `𝒯.restrictSubgroup H` are in canonical bijection with the coset space `G ⧸ H`
(fixing a base tile `T₀ ∈ 𝒯.tiles`). -/
@[expose]
noncomputable def IsFundamentalTiling.restrictSubgroupOrbitEquivQuotient
    {𝒯 : EquivariantTiling G X} (h : 𝒯.IsFundamentalTiling) (H : Subgroup G)
    {T₀ : Set X} (hT₀ : T₀ ∈ 𝒯.tiles) :
    Quotient (MulAction.orbitRel H (𝒯.restrictSubgroup H).tiles) ≃ G ⧸ H := by
  have hrep : ∀ T : (𝒯.restrictSubgroup H).tiles, ∃ g : G, g • T₀ = (T : Set X) :=
    fun T ↦ (isTileTransitive_iff 𝒯).mp ((isFundamentalTiling_iff 𝒯).mp h).1 T₀ hT₀ T.1 T.2
  let coord : (𝒯.restrictSubgroup H).tiles → G := fun T ↦ Classical.choose (hrep T)
  have hcoord : ∀ T, coord T • T₀ = (T : Set X) := fun T ↦ Classical.choose_spec (hrep T)
  have hcoord_smul : ∀ (g : G), coord ⟨g • T₀, 𝒯.smul_mem g hT₀⟩ = g := fun g ↦
    h.eq_of_smul_eq hT₀ (hcoord ⟨g • T₀, 𝒯.smul_mem g hT₀⟩)
  refine Equiv.ofBijective
    (Quotient.lift
      (fun T : (𝒯.restrictSubgroup H).tiles ↦ (QuotientGroup.mk (coord T)⁻¹ : G ⧸ H)) ?_)
    ⟨?_, ?_⟩
  · intro T₁ T₂ hrel
    obtain ⟨k, hk⟩ := hrel
    have hmul : ((k : G) * coord T₂) • T₀ = coord T₁ • T₀ := by
      rw [mul_smul, hcoord T₂, hcoord T₁]
      exact congrArg Subtype.val hk
    have hkeq : (k : G) * coord T₂ = coord T₁ := h.eq_of_smul_eq hT₀ hmul
    rw [QuotientGroup.eq]
    have hmem : coord T₁ * (coord T₂)⁻¹ = (k : G) := by
      rw [← hkeq, mul_inv_cancel_right]
    simpa only [inv_inv, hmem] using k.2
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h T₁ =>
      induction q₂ using Quotient.inductionOn with
      | h T₂ =>
        change (QuotientGroup.mk (coord T₁)⁻¹ : G ⧸ H) = QuotientGroup.mk (coord T₂)⁻¹ at hq
        rw [QuotientGroup.eq, inv_inv] at hq
        refine Quotient.sound ⟨⟨coord T₁ * (coord T₂)⁻¹, hq⟩, Subtype.ext ?_⟩
        change (coord T₁ * (coord T₂)⁻¹) • (T₂ : Set X) = (T₁ : Set X)
        rw [← hcoord T₂, ← mul_smul, inv_mul_cancel_right, hcoord T₁]
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine ⟨Quotient.mk (MulAction.orbitRel H (𝒯.restrictSubgroup H).tiles)
        ⟨g⁻¹ • T₀, 𝒯.smul_mem g⁻¹ hT₀⟩, ?_⟩
      change (QuotientGroup.mk (coord ⟨g⁻¹ • T₀, 𝒯.smul_mem g⁻¹ hT₀⟩)⁻¹ : G ⧸ H) =
        QuotientGroup.mk g
      rw [hcoord_smul g⁻¹, inv_inv]

/-- **Index-$k$ Tile Transitivity Theorem**: restricting a fundamental `G`-equivariant tiling of a
nonempty space to a finite-index subgroup `H ≤ G` yields a tile-`H.index`-transitive
`H`-equivariant tiling. -/
theorem IsFundamentalTiling.isTileKTransitive_restrictSubgroup [Nonempty X]
    {𝒯 : EquivariantTiling G X} (h : 𝒯.IsFundamentalTiling) (H : Subgroup G) [H.FiniteIndex] :
    (𝒯.restrictSubgroup H).IsTileKTransitive H.index := by
  obtain ⟨T₀, hT₀⟩ := 𝒯.toTopologicalTiling.nonempty_tiles
  let e := h.restrictSubgroupOrbitEquivQuotient H hT₀
  refine ⟨Finite.of_equiv (G ⧸ H) e.symm, ?_⟩
  rw [Nat.card_congr e, Subgroup.index_eq_card]

end Action

/-! ### Canonical bridge to `TauCeti.dirichletDomain` -/

section DirichletStabilizer

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- If every nontrivial equidistant bisector `{x | dist x p = dist x (g • p)}` (`g ≠ 1`) has empty
interior, then the centre `p` has trivial stabilizer. -/
theorem stabilizer_eq_bot_of_interior_bisector_eq_empty (p : X)
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅) :
    MulAction.stabilizer G p = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  have hgp : g • p = p := hg
  have huniv : {x : X | dist x p = dist x (g • p)} = Set.univ := by ext x; simp [hgp]
  have hempty := hbis g hne
  rw [huniv, interior_univ] at hempty
  exact Set.notMem_empty p (hempty ▸ Set.mem_univ p)

/-- In a proper metric space with a properly discontinuous action, every centre `p` lies in the
interior of its own Dirichlet domain `TauCeti.dirichletDomain G p`. -/
theorem mem_interior_dirichletDomain [ProperSpace X] [ProperlyDiscontinuousSMul G X] (p : X) :
    p ∈ interior (TauCeti.dirichletDomain G p) :=
  TauCeti.mem_interior_dirichletDomain_of_forall_dist_lt fun _ hgp ↦ by
    simpa only [dist_self] using dist_pos.mpr (Ne.symm hgp)

/-- Under the empty-interior bisector condition, distinct translates of `TauCeti.dirichletDomain`
have disjoint interiors. -/
theorem disjoint_interior_smul_dirichletDomain [IsIsometricSMul G X] {p : X}
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅)
    {g₁ g₂ : G} (hne : g₁ ≠ g₂) :
    Disjoint (interior (g₁ • TauCeti.dirichletDomain G p))
      (interior (g₂ • TauCeti.dirichletDomain G p)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  have hmul : g₁⁻¹ * g₂ ≠ 1 := fun h ↦ hne (eq_of_inv_mul_eq_one h)
  have hsub : g₁ • TauCeti.dirichletDomain G p ∩ g₂ • TauCeti.dirichletDomain G p ⊆
      g₁ • {x : X | dist x p = dist x ((g₁⁻¹ * g₂) • p)} := by
    intro x ⟨hx₁, hx₂⟩
    have hy₁ : g₁⁻¹ • x ∈ TauCeti.dirichletDomain G p := mem_smul_set_iff_inv_smul_mem.mp hx₁
    have hy₂ : g₁⁻¹ • x ∈ TauCeti.dirichletDomain G ((g₁⁻¹ * g₂) • p) := by
      rw [← TauCeti.smul_dirichletDomain, mul_smul]
      exact smul_mem_smul_set hx₂
    exact mem_smul_set_iff_inv_smul_mem.mpr
      (TauCeti.dirichletDomain_inter_dirichletDomain_smul_subset p (g₁⁻¹ * g₂) ⟨hy₁, hy₂⟩)
  have hinter : interior (g₁ • {x : X | dist x p = dist x ((g₁⁻¹ * g₂) • p)}) = ∅ := by
    have heq : interior (g₁ • {x : X | dist x p = dist x ((g₁⁻¹ * g₂) • p)}) =
        g₁ • interior {x : X | dist x p = dist x ((g₁⁻¹ * g₂) • p)} :=
      ((Homeomorph.smul g₁).image_interior _).symm
    rw [heq, hbis _ hmul, smul_set_empty]
  exact eq_empty_of_subset (interior_mono hsub) hinter

end DirichletStabilizer

section DirichletBridge

variable {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X]
  [IsIsometricSMul G X] [ProperlyDiscontinuousSMul G X]

/-- The orbit map `g ↦ g • TauCeti.dirichletDomain G p` is injective whenever nontrivial
equidistant bisectors have empty interior. -/
theorem smul_dirichletDomain_injective {p : X}
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅) :
    Function.Injective fun g : G ↦ g • TauCeti.dirichletDomain G p := by
  intro g₁ g₂ heq
  dsimp only at heq
  by_contra hne
  have hdisj := disjoint_interior_smul_dirichletDomain hbis hne
  rw [heq] at hdisj
  have hsmul : interior (g₂ • TauCeti.dirichletDomain G p) =
      g₂ • interior (TauCeti.dirichletDomain G p) :=
    ((Homeomorph.smul g₂).image_interior _).symm
  have hx : g₂ • p ∈ interior (g₂ • TauCeti.dirichletDomain G p) :=
    hsmul ▸ smul_mem_smul_set (mem_interior_dirichletDomain p)
  exact Set.disjoint_left.mp hdisj hx hx

variable (G) in
/-- **Dirichlet Equivariant Tiling**: for a properly discontinuous isometric action on a proper
metric space and a centre `p` whose nontrivial equidistant bisectors have empty interior, the
translates `{g • TauCeti.dirichletDomain G p | g : G}` form a `G`-equivariant tiling of `X`,
manifestly independent of any choice of generating set for `G`. -/
@[expose]
def dirichletTiling (p : X)
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅) :
    EquivariantTiling G X where
  tiles := Set.range fun g : G ↦ g • TauCeti.dirichletDomain G p
  isClosed_mem := by
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [TauCeti.smul_dirichletDomain]
    exact TauCeti.isClosed_dirichletDomain G (g • p)
  nonempty_interior_mem := by
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [TauCeti.smul_dirichletDomain]
    exact ⟨g • p, mem_interior_dirichletDomain (G := G) (g • p)⟩
  sUnion_eq_univ := by
    rw [Set.sUnion_range]
    exact TauCeti.iUnion_smul_dirichletDomain p
  pairwiseDisjoint_interior := by
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ hne
    exact disjoint_interior_smul_dirichletDomain hbis fun hg ↦ hne (by rw [hg])
  smul_mem := by
    rintro g _ ⟨h, rfl⟩
    refine ⟨g * h, ?_⟩
    dsimp only
    exact mul_smul g h (TauCeti.dirichletDomain G p)

@[grind =]
theorem mem_dirichletTiling_tiles_iff (p : X)
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅) {T : Set X} :
    T ∈ (dirichletTiling G p hbis).tiles ↔ ∃ g : G, g • TauCeti.dirichletDomain G p = T := Iff.rfl

/-- The Dirichlet equivariant tiling is locally finite (directly from
`TauCeti.locallyFinite_smul_dirichletDomain`). -/
theorem isLocallyFinite_dirichletTiling (p : X)
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅) :
    (dirichletTiling G p hbis).IsLocallyFinite := by
  intro x
  obtain ⟨U, hxU, hfin⟩ := TauCeti.locallyFinite_smul_dirichletDomain (G := G) p x
  refine ⟨U, hxU, ?_⟩
  let f : G → (dirichletTiling G p hbis).tiles :=
    fun g ↦ ⟨g • TauCeti.dirichletDomain G p, ⟨g, rfl⟩⟩
  have hsub : {T : (dirichletTiling G p hbis).tiles | ((T : Set X) ∩ U).Nonempty} ⊆
      f '' {g : G | (g • TauCeti.dirichletDomain G p ∩ U).Nonempty} := by
    rintro ⟨_, ⟨g, rfl⟩⟩ hne
    exact ⟨g, hne, rfl⟩
  exact (hfin.image f).subset hsub

/-- The Dirichlet equivariant tiling is a fundamental tiling (tile-transitive with trivial tile
stabilizers). -/
theorem isFundamentalTiling_dirichletTiling (p : X)
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅) :
    (dirichletTiling G p hbis).IsFundamentalTiling := by
  refine ⟨?_, ?_⟩
  · rw [isTileTransitive_iff]
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  · rintro _ ⟨g, rfl⟩
    rw [eq_bot_iff]
    intro h hh
    rw [mem_tileStabilizer_iff, ← mul_smul] at hh
    have hmul : h * g = g := smul_dirichletDomain_injective hbis hh
    rw [Subgroup.mem_bot]
    exact mul_right_cancel (b := g) (by simpa only [one_mul] using hmul)

/-- Translating the centre `p` within its `G`-orbit produces the exact same Dirichlet equivariant
tiling. -/
theorem dirichletTiling_smul_eq (p : X) (g₀ : G)
    (hbis : ∀ g : G, g ≠ 1 → interior {x : X | dist x p = dist x (g • p)} = ∅)
    (hbis' : ∀ g : G, g ≠ 1 →
      interior {x : X | dist x (g₀ • p) = dist x (g • (g₀ • p))} = ∅) :
    dirichletTiling G (g₀ • p) hbis' = dirichletTiling G p hbis := by
  ext T
  simp only [mem_dirichletTiling_tiles_iff, ← TauCeti.smul_dirichletDomain, ← mul_smul]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g * g₀, hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g * g₀⁻¹, by rwa [mul_assoc, inv_mul_cancel, mul_one]⟩⟩

end DirichletBridge

/-! ### Concrete examples on `ℝ` -/

section RealWitnesses

/-- Integer translation action of `Multiplicative ℤ` on `ℝ`, scoped to `EquivariantTiling`. -/
scoped instance instMulActionMultiplicativeIntReal : MulAction (Multiplicative ℤ) ℝ where
  smul n x := ((Multiplicative.toAdd n : ℤ) : ℝ) + x
  one_smul x := by
    change (((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x) = x
    simp
  mul_smul m n x := by
    change ((Multiplicative.toAdd (m * n) : ℤ) : ℝ) + x =
      ((Multiplicative.toAdd m : ℤ) : ℝ) + (((Multiplicative.toAdd n : ℤ) : ℝ) + x)
    simp only [toAdd_mul, Int.cast_add, add_assoc]

@[simp, grind =]
theorem multiplicativeInt_smul_real (n : Multiplicative ℤ) (x : ℝ) :
    n • x = ((Multiplicative.toAdd n : ℤ) : ℝ) + x := rfl

private theorem smul_Icc_int (n : Multiplicative ℤ) (m : ℤ) :
    n • Set.Icc (m : ℝ) ((m : ℝ) + 1) =
      Set.Icc ((((Multiplicative.toAdd n : ℤ) + m : ℤ) : ℝ))
        ((((Multiplicative.toAdd n : ℤ) + m : ℤ) : ℝ) + 1) := by
  ext x
  simp only [mem_smul_set_iff_inv_smul_mem, multiplicativeInt_smul_real, toAdd_inv, Int.cast_neg,
    mem_Icc, Int.cast_add]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem Icc_int_injective :
    Function.Injective fun n : ℤ ↦ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
  intro m n h
  dsimp only at h
  have hm : (m : ℝ) ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) := h ▸ ⟨le_rfl, by linarith⟩
  have hn : (n : ℝ) ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := h.symm ▸ ⟨le_rfl, by linarith⟩
  exact_mod_cast le_antisymm hn.1 hm.1

/-- The unit-interval tiling `{[n, n + 1] | n ∈ ℤ}` of `ℝ`, equivariant under integer
translations `Multiplicative ℤ`. -/
@[expose]
def intIntervalTiling : EquivariantTiling (Multiplicative ℤ) ℝ where
  tiles := Set.range fun n : ℤ ↦ Set.Icc (n : ℝ) ((n : ℝ) + 1)
  isClosed_mem := by rintro _ ⟨n, rfl⟩; exact isClosed_Icc
  nonempty_interior_mem := by
    rintro _ ⟨n, rfl⟩
    rw [interior_Icc]
    exact ⟨(n : ℝ) + 1 / 2, by constructor <;> linarith⟩
  sUnion_eq_univ := by
    ext x
    simp only [mem_sUnion, mem_range, mem_univ, iff_true]
    exact ⟨Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1), ⟨⌊x⌋, rfl⟩, Int.floor_le x,
      (Int.lt_floor_add_one x).le⟩
  pairwiseDisjoint_interior := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    rw [Function.onFun, interior_Icc, interior_Icc, Set.disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro hm hn
    have hmn : m ≠ n := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
  smul_mem := by
    rintro n _ ⟨m, rfl⟩
    exact ⟨(Multiplicative.toAdd n : ℤ) + m, (smul_Icc_int n m).symm⟩

@[grind =]
theorem mem_intIntervalTiling_tiles_iff {T : Set ℝ} :
    T ∈ intIntervalTiling.tiles ↔ ∃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1) = T := Iff.rfl

/-- `intIntervalTiling` is locally finite on `ℝ`. -/
theorem isLocallyFinite_intIntervalTiling : intIntervalTiling.IsLocallyFinite := by
  intro x
  refine ⟨Set.Ioo (x - 1) (x + 1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
  let f : ℤ → intIntervalTiling.tiles := fun n ↦ ⟨Set.Icc (n : ℝ) ((n : ℝ) + 1), ⟨n, rfl⟩⟩
  have hsub : {T : intIntervalTiling.tiles | ((T : Set ℝ) ∩ Set.Ioo (x - 1) (x + 1)).Nonempty} ⊆
      f '' (Finset.Icc (⌊x⌋ - 2) (⌈x⌉ + 1) : Set ℤ) := by
    rintro ⟨_, ⟨n, rfl⟩⟩ ⟨y, ⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩
    refine ⟨n, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hfloor : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hceil : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    exact ⟨by exact_mod_cast (show ((⌊x⌋ - 2 : ℤ) : ℝ) < (n : ℝ) by push_cast; linarith).le,
      by exact_mod_cast (show (n : ℝ) < ((⌈x⌉ + 1 : ℤ) : ℝ) by push_cast; linarith).le⟩
  exact ((Finset.finite_toSet _).image f).subset hsub

/-- `intIntervalTiling` is a fundamental tiling of `ℝ` for integer translations. -/
theorem isFundamentalTiling_intIntervalTiling : intIntervalTiling.IsFundamentalTiling := by
  refine ⟨?_, ?_⟩
  · rw [isTileTransitive_iff]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨Multiplicative.ofAdd (n - m), ?_⟩
    rw [smul_Icc_int]; simp
  · rintro _ ⟨m, rfl⟩
    rw [eq_bot_iff]
    intro g hg
    rw [mem_tileStabilizer_iff, smul_Icc_int] at hg
    have hadd : (Multiplicative.toAdd g : ℤ) + m = m := Icc_int_injective hg
    have hzero : (Multiplicative.toAdd g : ℤ) = 0 := by omega
    rw [Subgroup.mem_bot]
    exact Multiplicative.toAdd.injective (by simpa only [toAdd_one] using hzero)

/-- `intIntervalTiling` is tile-$1$-transitive under `Multiplicative ℤ`. -/
theorem isTileKTransitive_intIntervalTiling : intIntervalTiling.IsTileKTransitive 1 :=
  isFundamentalTiling_intIntervalTiling.isTileKTransitive_one

/-- The subgroup `kℤ` inside `Multiplicative ℤ`. -/
@[expose]
def zmulSubgroup (k : ℕ) : Subgroup (Multiplicative ℤ) :=
  Subgroup.zpowers (Multiplicative.ofAdd (k : ℤ))

@[grind =]
theorem mem_zmulSubgroup_iff {k : ℕ} {g : Multiplicative ℤ} :
    g ∈ zmulSubgroup k ↔ ∃ m : ℤ, m * (k : ℤ) = (Multiplicative.toAdd g : ℤ) := by
  simp only [zmulSubgroup, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, by simp⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, Multiplicative.toAdd.injective (by simpa [zsmul_eq_mul] using hm)⟩

/-- For every `k ≥ 1`, `zmulSubgroup k` has finite index `k` in `Multiplicative ℤ`. -/
theorem index_zmulSubgroup {k : ℕ} (hk : 1 ≤ k) : (zmulSubgroup k).index = k := by
  have : NeZero k := ⟨by omega⟩
  let φ : Multiplicative ℤ →* Multiplicative (ZMod k) :=
    MonoidHom.mk'
      (fun g : Multiplicative ℤ ↦ Multiplicative.ofAdd (((Multiplicative.toAdd g : ℤ) : ZMod k)))
      (fun a b ↦ by simp [toAdd_mul, Int.cast_add, ofAdd_add])
  have hker : φ.ker = zmulSubgroup k := by
    ext g
    simp only [φ, MonoidHom.mem_ker, MonoidHom.mk'_apply, ofAdd_eq_one,
      ZMod.intCast_zmod_eq_zero_iff_dvd, mem_zmulSubgroup_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y : ZMod k).val : ℤ), by
      change Multiplicative.ofAdd ((((Multiplicative.toAdd y : ZMod k).val : ℤ) : ZMod k)) = y
      simp⟩
  have heq : (Multiplicative ℤ ⧸ zmulSubgroup k) ≃* Multiplicative (ZMod k) := by
    rw [← hker]
    exact QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  rw [Subgroup.index_eq_card, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card k]

/-- For every `k ≥ 1`, restricting `intIntervalTiling` to `kℤ` produces a tile-`k`-transitive
equivariant tiling of `ℝ`. -/
theorem isTileKTransitive_restrictSubgroup_intIntervalTiling {k : ℕ} (hk : 1 ≤ k) :
    (intIntervalTiling.restrictSubgroup (zmulSubgroup k)).IsTileKTransitive k := by
  have hidx : (zmulSubgroup k).index = k := index_zmulSubgroup hk
  have : (zmulSubgroup k).FiniteIndex := ⟨by omega⟩
  simpa only [hidx] using
    isFundamentalTiling_intIntervalTiling.isTileKTransitive_restrictSubgroup (zmulSubgroup k)

/-- Restricting `intIntervalTiling` to `2ℤ` yields a nontrivial equivariant tiling that is not
tile-transitive (and hence not fundamental). -/
theorem not_isTileTransitive_restrictSubgroup_two :
    ¬ (intIntervalTiling.restrictSubgroup (zmulSubgroup 2)).IsTileTransitive := by
  intro htr
  have h1 := (isTileKTransitive_one_iff _).mpr htr
  have h2 := isTileKTransitive_restrictSubgroup_intIntervalTiling (k := 2) (by omega)
  have heq : (1 : ℕ) = 2 := h1.2.symm.trans h2.2
  omega

/-- The unit shift `x ↦ x + 1` as a permutation of `ℝ`. -/
@[expose]
def realShiftPerm : Equiv.Perm ℝ where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by ring
  right_inv x := by ring

/-- The reflection `x ↦ 1 - x` fixing `[0, 1]` as a permutation of `ℝ`. -/
@[expose]
def realReflectPerm : Equiv.Perm ℝ where
  toFun x := 1 - x
  invFun x := 1 - x
  left_inv x := by ring
  right_inv x := by ring

/-- The infinite dihedral group generated by `x ↦ x + 1` and `x ↦ 1 - x` inside `Equiv.Perm ℝ`. -/
@[expose]
def dihedralIntSubgroup : Subgroup (Equiv.Perm ℝ) :=
  Subgroup.closure {realShiftPerm, realReflectPerm}

private theorem realShiftPerm_smul_Icc (m : ℤ) :
    realShiftPerm • Set.Icc (m : ℝ) ((m : ℝ) + 1) =
      Set.Icc (((m + 1 : ℤ) : ℝ)) (((m + 1 : ℤ) : ℝ) + 1) := by
  ext x
  simp only [mem_smul_set_iff_inv_smul_mem, mem_Icc, Equiv.Perm.smul_def, Int.cast_add,
    Int.cast_one]
  change x - 1 ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ↔ _
  simp only [mem_Icc]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem realReflectPerm_smul_Icc (m : ℤ) :
    realReflectPerm • Set.Icc (m : ℝ) ((m : ℝ) + 1) =
      Set.Icc (((-m : ℤ) : ℝ)) (((-m : ℤ) : ℝ) + 1) := by
  ext x
  simp only [mem_smul_set_iff_inv_smul_mem, mem_Icc, Equiv.Perm.smul_def, Int.cast_neg]
  change 1 - x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ↔ _
  simp only [mem_Icc]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Every element of `dihedralIntSubgroup` maps tiles of `intIntervalTiling` to tiles. -/
theorem dihedralIntSubgroup_smul_mem {g : Equiv.Perm ℝ} (hg : g ∈ dihedralIntSubgroup)
    {T : Set ℝ} (hT : T ∈ intIntervalTiling.tiles) : g • T ∈ intIntervalTiling.tiles := by
  let stabTiles : Subgroup (Equiv.Perm ℝ) :=
    { carrier := {σ : Equiv.Perm ℝ |
        (∀ S ∈ intIntervalTiling.tiles, σ • S ∈ intIntervalTiling.tiles) ∧
        (∀ S ∈ intIntervalTiling.tiles, σ⁻¹ • S ∈ intIntervalTiling.tiles)}
      one_mem' := ⟨fun _ h ↦ by simpa using h, fun _ h ↦ by simpa using h⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨fun S hS ↦ by rw [mul_smul]; exact ha.1 _ (hb.1 S hS),
         fun S hS ↦ by rw [mul_inv_rev, mul_smul]; exact hb.2 _ (ha.2 S hS)⟩
      inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
  have hle : dihedralIntSubgroup ≤ stabTiles := by
    rw [dihedralIntSubgroup, Subgroup.closure_le]
    rintro σ (rfl | rfl)
    · refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := hS; exact ⟨m + 1, (realShiftPerm_smul_Icc m).symm⟩
      · obtain ⟨m, rfl⟩ := hS
        refine ⟨m - 1, ?_⟩
        dsimp only
        have h1 := realShiftPerm_smul_Icc (m - 1)
        have h2 : (m - 1 + 1 : ℤ) = m := by ring
        rw [h2] at h1
        rw [← h1, inv_smul_smul]
    · refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := hS; exact ⟨-m, (realReflectPerm_smul_Icc m).symm⟩
      · obtain ⟨m, rfl⟩ := hS
        refine ⟨-m, ?_⟩
        dsimp only
        have h1 := realReflectPerm_smul_Icc (-m)
        rw [neg_neg] at h1
        rw [← h1, inv_smul_smul]
  exact (hle hg).1 T hT

/-- The unit-interval tiling of `ℝ` equipped with the infinite dihedral symmetry group
`dihedralIntSubgroup` generated by unit translation and reflection `x ↦ 1 - x`. -/
@[expose]
def dihedralIntervalTiling : EquivariantTiling dihedralIntSubgroup ℝ where
  toTopologicalTiling := intIntervalTiling.toTopologicalTiling
  smul_mem := fun ⟨_, hg⟩ _ hT ↦ dihedralIntSubgroup_smul_mem hg hT

/-- `dihedralIntervalTiling` is locally finite. -/
theorem isLocallyFinite_dihedralIntervalTiling : dihedralIntervalTiling.IsLocallyFinite :=
  isLocallyFinite_intIntervalTiling

/-- `dihedralIntervalTiling` is tile-transitive. -/
theorem isTileTransitive_dihedralIntervalTiling : dihedralIntervalTiling.IsTileTransitive := by
  rw [isTileTransitive_iff]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  have hshift : realShiftPerm ∈ dihedralIntSubgroup := Subgroup.subset_closure (by simp)
  refine ⟨⟨realShiftPerm, hshift⟩ ^ (n - m), ?_⟩
  have hpow : ∀ k : ℤ, ∀ a : ℤ,
      (realShiftPerm ^ k) • Set.Icc (a : ℝ) ((a : ℝ) + 1) =
        Set.Icc (((a + k : ℤ) : ℝ)) (((a + k : ℤ) : ℝ) + 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_smul, ih a, realShiftPerm_smul_Icc]
      congr 1 <;> push_cast <;> ring
    | pred k ih =>
      intro a
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, mul_smul, ih a]
      have h1 := realShiftPerm_smul_Icc (a - k - 1)
      have h2 : (a - k - 1 + 1 : ℤ) = a + (-k) := by ring
      rw [h2] at h1
      rw [← h1, inv_smul_smul]
      congr 1 <;> push_cast <;> ring
  change (realShiftPerm ^ (n - m)) • Set.Icc (m : ℝ) ((m : ℝ) + 1) = _
  rw [hpow (n - m) m]
  have hmn : m + (n - m) = n := by ring
  rw [hmn]

/-- `dihedralIntervalTiling` is not fundamental because the nontrivial reflection
`realReflectPerm` stabilizes `[0, 1]`. -/
theorem not_isFundamentalTiling_dihedralIntervalTiling :
    ¬ dihedralIntervalTiling.IsFundamentalTiling := by
  intro hfund
  have h01 : Set.Icc (0 : ℝ) ((0 : ℝ) + 1) ∈ dihedralIntervalTiling.tiles := ⟨0, by simp⟩
  have hrefl : realReflectPerm ∈ dihedralIntSubgroup := Subgroup.subset_closure (by simp)
  have hstab : (⟨realReflectPerm, hrefl⟩ : dihedralIntSubgroup) ∈
      dihedralIntervalTiling.tileStabilizer (Set.Icc (0 : ℝ) ((0 : ℝ) + 1)) := by
    rw [mem_tileStabilizer_iff, Subgroup.smul_def]
    simpa only [Int.cast_zero, neg_zero] using realReflectPerm_smul_Icc 0
  rw [hfund.2 _ h01, Subgroup.mem_bot] at hstab
  have h0 : realReflectPerm 0 = (1 : Equiv.Perm ℝ) 0 :=
    congrArg (fun σ : Equiv.Perm ℝ ↦ σ 0) (congrArg Subtype.val hstab)
  change (1 - 0 : ℝ) = 0 at h0
  norm_num at h0

end RealWitnesses

end EquivariantTiling

end PaperLib
