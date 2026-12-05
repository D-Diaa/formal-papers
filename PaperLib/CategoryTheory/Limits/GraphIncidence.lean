module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Bipartite Graph Flag and Incidence-Subdivision Categories

Given a vertex type `V`, an edge type `E`, and a flag (half-edge / dart) type `F` equipped with
vertex endpoint map `src : F → V` and edge endpoint map `tgt : F → E`, this module develops two
canonical small indexing categories and their categorical equivalence:

- `CategoryTheory.BipartiteFlagCat src tgt` ($J(G)$): objects are vertices `vertex v` and edges
  `edge e`, with identity endomorphisms, flags `f : F` with `src f = v` and `tgt f = e` as
  morphisms `vertex v ⟶ edge e`, and no morphisms from edges to vertices.
- `CategoryTheory.IncidenceWalkCat src tgt` ($I(G)$): objects are vertices `vertex v` and
  half-edges `halfEdge f`, with `halfEdge f₁ ⟶ halfEdge f₂` given by
  `ULift (PLift (tgt f₁ = tgt f₂))` and `vertex v ⟶ halfEdge f'` given by
  `{f : F // src f = v ∧ tgt f = tgt f'}`.
- `CategoryTheory.incidenceWalkToBipartiteFlag`: the canonical projection functor $I(G) \to J(G)$,
  unconditionally full and faithful, and an equivalence if and only if `tgt` is surjective
  (`CategoryTheory.incidenceWalkEquivBipartiteFlag`).
- Limit comparison along $I(G) \simeq J(G)$ (`CategoryTheory.hasLimit_incidenceWalk_iff`,
  `CategoryTheory.limitIncidenceWalkIso`) and explicit `Type`-valued limit sections
  (`CategoryTheory.bipartiteFlagLimitEquiv`).
- Specialization to simple graphs `G : SimpleGraph V` (`SimpleGraph.bipartiteFlagCat`,
  `SimpleGraph.incidenceWalkCat`, `SimpleGraph.incidenceWalkEquivBipartiteFlag`), positive
  witnesses on `⊤ : SimpleGraph (Fin 3)`, and sharpness witnesses for non-surjective `tgt`.

## Main declarations

- `CategoryTheory.BipartiteFlagObj`, `CategoryTheory.BipartiteFlagCat`,
  `CategoryTheory.BipartiteFlagCat.flagHom`
- `CategoryTheory.IncidenceWalkObj`, `CategoryTheory.IncidenceWalkCat`,
  `CategoryTheory.IncidenceWalkCat.flagHom`, `CategoryTheory.IncidenceWalkCat.halfEdgeIso`
- `CategoryTheory.incidenceWalkToBipartiteFlag`,
  `CategoryTheory.incidenceWalkToBipartiteFlag_full`,
  `CategoryTheory.incidenceWalkToBipartiteFlag_faithful`,
  `CategoryTheory.incidenceWalkToBipartiteFlag_essSurj`,
  `CategoryTheory.incidenceWalkToBipartiteFlag_isEquivalence`,
  `CategoryTheory.incidenceWalkEquivBipartiteFlag`,
  `CategoryTheory.not_essSurj_of_not_surjective`,
  `CategoryTheory.essSurj_incidenceWalkToBipartiteFlag_iff`
- `CategoryTheory.hasLimit_incidenceWalk_iff`, `CategoryTheory.limitIncidenceWalkIso`,
  `CategoryTheory.bipartiteFlagSectionsEquiv`, `CategoryTheory.bipartiteFlagLimitEquiv`
- `SimpleGraph.dartEdge`, `SimpleGraph.bipartiteFlagCat`, `SimpleGraph.incidenceWalkCat`,
  `SimpleGraph.incidenceWalkEquivBipartiteFlag`, `SimpleGraph.triangleBipartiteFlagEquiv`,
  `SimpleGraph.triangleOppositeDartsIso`, `CategoryTheory.not_essSurj_emptyFlags`,
  `CategoryTheory.not_essSurj_constEdge_finTwo`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe u v w

/-! ### Bipartite flag category $J(G)$ -/

/-- The underlying object type of the bipartite flag category on vertex type `V` and edge type `E`,
having one object `vertex v` per vertex and one object `edge e` per edge. -/
inductive BipartiteFlagObj (V : Type u) (E : Type u) : Type u where
  /-- The object corresponding to a vertex `v : V`. -/
  | vertex (v : V)
  /-- The object corresponding to an edge `e : E`. -/
  | edge (e : E)
  deriving DecidableEq

/-- The bipartite flag category $J(G)$ associated to vertex-incidence `src : F → V` and
edge-incidence `tgt : F → E`. Wrapped as a structure over `BipartiteFlagObj V E` so that its
`SmallCategory` instance carries the parameters `src` and `tgt`. -/
@[ext]
structure BipartiteFlagCat {V E F : Type u} (src : F → V) (tgt : F → E) : Type u where
  /-- The underlying vertex or edge object. -/
  as : BipartiteFlagObj V E

namespace BipartiteFlagCat

variable {V E F : Type u} {src : F → V} {tgt : F → E}

/-- The vertex object of `BipartiteFlagCat src tgt` associated to `v : V`. -/
def vertex (v : V) : BipartiteFlagCat src tgt := ⟨.vertex v⟩

/-- The edge object of `BipartiteFlagCat src tgt` associated to `e : E`. -/
def edge (e : E) : BipartiteFlagCat src tgt := ⟨.edge e⟩

@[simp] theorem vertex_as (v : V) : (vertex (src := src) (tgt := tgt) v).as = .vertex v := rfl

@[simp] theorem edge_as (e : E) : (edge (src := src) (tgt := tgt) e).as = .edge e := rfl

@[simp] theorem vertex_inj {v₁ v₂ : V} :
    (vertex (src := src) (tgt := tgt) v₁ = vertex v₂) ↔ v₁ = v₂ :=
  ⟨fun h ↦ by simpa using congrArg BipartiteFlagCat.as h, fun h ↦ h ▸ rfl⟩

@[simp] theorem edge_inj {e₁ e₂ : E} :
    (edge (src := src) (tgt := tgt) e₁ = edge e₂) ↔ e₁ = e₂ :=
  ⟨fun h ↦ by simpa using congrArg BipartiteFlagCat.as h, fun h ↦ h ▸ rfl⟩

@[simp] theorem vertex_ne_edge (v : V) (e : E) :
    vertex (src := src) (tgt := tgt) v ≠ edge e := fun h ↦ by
  simpa using congrArg BipartiteFlagCat.as h

@[simp] theorem edge_ne_vertex (e : E) (v : V) :
    edge (src := src) (tgt := tgt) e ≠ vertex v :=
  (vertex_ne_edge v e).symm

/-- Case analysis eliminator on objects of `BipartiteFlagCat src tgt`. -/
@[elab_as_elim]
def casesOn' {motive : BipartiteFlagCat src tgt → Sort*} (x : BipartiteFlagCat src tgt)
    (vertex : ∀ v, motive (vertex v)) (edge : ∀ e, motive (edge e)) : motive x :=
  match x with
  | ⟨.vertex v⟩ => vertex v
  | ⟨.edge e⟩ => edge e

/-- Morphism type between two objects of `BipartiteFlagCat src tgt`. -/
def Hom (X Y : BipartiteFlagCat src tgt) : Type u :=
  match X.as, Y.as with
  | .vertex v, .vertex v' => ULift.{u} (PLift (v = v'))
  | .edge e, .edge e' => ULift.{u} (PLift (e = e'))
  | .vertex v, .edge e => {f : F // src f = v ∧ tgt f = e}
  | .edge _, .vertex _ => PEmpty

/-- Identity morphism in `BipartiteFlagCat src tgt`. -/
def id (X : BipartiteFlagCat src tgt) : Hom X X :=
  match X with
  | ⟨.vertex _⟩ => ULift.up (PLift.up rfl)
  | ⟨.edge _⟩ => ULift.up (PLift.up rfl)

/-- Composition of morphisms in `BipartiteFlagCat src tgt`. -/
def comp {X Y Z : BipartiteFlagCat src tgt} (g : Hom X Y) (h : Hom Y Z) : Hom X Z :=
  match X, Y, Z, g, h with
  | ⟨.vertex _⟩, ⟨.vertex _⟩, ⟨.vertex _⟩, ⟨⟨h₁⟩⟩, ⟨⟨h₂⟩⟩ => ULift.up (PLift.up (h₁.trans h₂))
  | ⟨.vertex _⟩, ⟨.vertex _⟩, ⟨.edge _⟩, ⟨⟨h₁⟩⟩, ⟨f, hf₁, hf₂⟩ => ⟨f, hf₁.trans h₁.symm, hf₂⟩
  | ⟨.vertex _⟩, ⟨.edge _⟩, ⟨.edge _⟩, ⟨f, hf₁, hf₂⟩, ⟨⟨h₂⟩⟩ => ⟨f, hf₁, hf₂.trans h₂⟩
  | ⟨.vertex _⟩, ⟨.edge _⟩, ⟨.vertex _⟩, _, e => PEmpty.elim e
  | ⟨.edge _⟩, ⟨.vertex _⟩, _, e, _ => PEmpty.elim e
  | ⟨.edge _⟩, ⟨.edge _⟩, ⟨.vertex _⟩, _, e => PEmpty.elim e
  | ⟨.edge _⟩, ⟨.edge _⟩, ⟨.edge _⟩, ⟨⟨h₁⟩⟩, ⟨⟨h₂⟩⟩ => ULift.up (PLift.up (h₁.trans h₂))

/-- Small category structure on `BipartiteFlagCat src tgt`. -/
instance instSmallCategory : SmallCategory (BipartiteFlagCat src tgt) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ f
    · rcases f with ⟨⟨_⟩⟩; rfl
    · rcases f with ⟨_, _, _⟩; rfl
    · exact PEmpty.elim f
    · rcases f with ⟨⟨_⟩⟩; rfl
  comp_id := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ f
    · rcases f with ⟨⟨_⟩⟩; rfl
    · rcases f with ⟨_, _, _⟩; rfl
    · exact PEmpty.elim f
    · rcases f with ⟨⟨_⟩⟩; rfl
  assoc := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ f g h
    all_goals
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | (rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl)
      | (rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rcases h with ⟨_, _, _⟩; rfl)
      | (rcases f with ⟨⟨_⟩⟩; rcases g with ⟨_, _, _⟩; rcases h with ⟨⟨_⟩⟩; rfl)
      | (rcases f with ⟨_, _, _⟩; rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl)

theorem hom_def (X Y : BipartiteFlagCat src tgt) : (X ⟶ Y) = Hom X Y := rfl

@[simp] theorem id_vertex (v : V) :
    (𝟙 (vertex (src := src) (tgt := tgt) v) : ULift.{u} (PLift (v = v))) =
      ULift.up (PLift.up rfl) := rfl

@[simp] theorem id_edge (e : E) :
    (𝟙 (edge (src := src) (tgt := tgt) e) : ULift.{u} (PLift (e = e))) =
      ULift.up (PLift.up rfl) := rfl

@[simp] theorem comp_vertex_vertex_vertex {v₁ v₂ v₃ : V}
    (g : (vertex (src := src) (tgt := tgt) v₁ ⟶ vertex v₂))
    (h : (vertex (src := src) (tgt := tgt) v₂ ⟶ vertex v₃)) :
    (g ≫ h : ULift.{u} (PLift (v₁ = v₃))) =
      ULift.up (PLift.up (g.down.down.trans h.down.down)) := by
  rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl

@[simp] theorem comp_edge_edge_edge {e₁ e₂ e₃ : E}
    (g : (edge (src := src) (tgt := tgt) e₁ ⟶ edge e₂))
    (h : (edge (src := src) (tgt := tgt) e₂ ⟶ edge e₃)) :
    (g ≫ h : ULift.{u} (PLift (e₁ = e₃))) =
      ULift.up (PLift.up (g.down.down.trans h.down.down)) := by
  rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl

@[simp] theorem comp_vertex_vertex_edge {v₁ v₂ : V} {e : E}
    (g : (vertex (src := src) (tgt := tgt) v₁ ⟶ vertex v₂))
    (f : (vertex (src := src) (tgt := tgt) v₂ ⟶ edge e)) :
    ((g ≫ f : {f : F // src f = v₁ ∧ tgt f = e}).1) = f.1 := by
  rcases g with ⟨⟨_⟩⟩; rcases f with ⟨_, _, _⟩; rfl

@[simp] theorem comp_vertex_edge_edge {v : V} {e₁ e₂ : E}
    (f : (vertex (src := src) (tgt := tgt) v ⟶ edge e₁))
    (h : (edge (src := src) (tgt := tgt) e₁ ⟶ edge e₂)) :
    ((f ≫ h : {f : F // src f = v ∧ tgt f = e₂}).1) = f.1 := by
  rcases f with ⟨_, _, _⟩; rcases h with ⟨⟨_⟩⟩; rfl

/-- The morphism `vertex (src f) ⟶ edge (tgt f)` in `BipartiteFlagCat src tgt` represented by a
flag `f : F`. -/
def flagHom (f : F) : vertex (src := src) (tgt := tgt) (src f) ⟶ edge (tgt f) :=
  ⟨f, rfl, rfl⟩

@[simp] theorem flagHom_val (f : F) :
    ((flagHom (src := src) (tgt := tgt) f : {g : F // src g = src f ∧ tgt g = tgt f}).1) = f := rfl

theorem hom_edge_vertex_isEmpty (e : E) (v : V) :
    IsEmpty (edge (src := src) (tgt := tgt) e ⟶ vertex v) :=
  ⟨fun h ↦ PEmpty.elim h⟩

/-- Every morphism `vertex v ⟶ edge e` in `BipartiteFlagCat src tgt` is uniquely determined by its
underlying flag. -/
theorem hom_vertex_edge_ext {v : V} {e : E}
    {g₁ g₂ : (vertex (src := src) (tgt := tgt) v ⟶ edge e)}
    (h : (g₁ : {f : F // src f = v ∧ tgt f = e}).1 = (g₂ : {f : F // src f = v ∧ tgt f = e}).1) :
    g₁ = g₂ :=
  Subtype.ext h

end BipartiteFlagCat

/-! ### Incidence-subdivision category $I(G)$ -/

/-- The underlying object type of the incidence-subdivision category on vertex type `V` and flag
type `F`, having one object `vertex v` per vertex and one object `halfEdge f` per flag. -/
inductive IncidenceWalkObj (V : Type u) (F : Type u) : Type u where
  /-- The object corresponding to a vertex `v : V`. -/
  | vertex (v : V)
  /-- The object corresponding to a half-edge (flag) `f : F`. -/
  | halfEdge (f : F)
  deriving DecidableEq

/-- The incidence-subdivision category $I(G)$ associated to `src : F → V` and `tgt : F → E`.
Half-edges with the same edge image under `tgt` are canonically isomorphic, and morphisms from
`vertex v` to `halfEdge f'` are flags `f : F` with `src f = v` and `tgt f = tgt f'`. -/
@[ext]
structure IncidenceWalkCat {V E F : Type u} (src : F → V) (tgt : F → E) : Type u where
  /-- The underlying vertex or half-edge object. -/
  as : IncidenceWalkObj V F

namespace IncidenceWalkCat

variable {V E F : Type u} {src : F → V} {tgt : F → E}

/-- The vertex object of `IncidenceWalkCat src tgt` associated to `v : V`. -/
def vertex (v : V) : IncidenceWalkCat src tgt := ⟨.vertex v⟩

/-- The half-edge object of `IncidenceWalkCat src tgt` associated to `f : F`. -/
def halfEdge (f : F) : IncidenceWalkCat src tgt := ⟨.halfEdge f⟩

@[simp] theorem vertex_as (v : V) : (vertex (src := src) (tgt := tgt) v).as = .vertex v := rfl

@[simp] theorem halfEdge_as (f : F) : (halfEdge (src := src) (tgt := tgt) f).as = .halfEdge f := rfl

@[simp] theorem vertex_inj {v₁ v₂ : V} :
    (vertex (src := src) (tgt := tgt) v₁ = vertex v₂) ↔ v₁ = v₂ :=
  ⟨fun h ↦ by simpa using congrArg IncidenceWalkCat.as h, fun h ↦ h ▸ rfl⟩

@[simp] theorem halfEdge_inj {f₁ f₂ : F} :
    (halfEdge (src := src) (tgt := tgt) f₁ = halfEdge f₂) ↔ f₁ = f₂ :=
  ⟨fun h ↦ by simpa using congrArg IncidenceWalkCat.as h, fun h ↦ h ▸ rfl⟩

@[simp] theorem vertex_ne_halfEdge (v : V) (f : F) :
    vertex (src := src) (tgt := tgt) v ≠ halfEdge f := fun h ↦ by
  simpa using congrArg IncidenceWalkCat.as h

@[simp] theorem halfEdge_ne_vertex (f : F) (v : V) :
    halfEdge (src := src) (tgt := tgt) f ≠ vertex v :=
  (vertex_ne_halfEdge v f).symm

/-- Case analysis eliminator on objects of `IncidenceWalkCat src tgt`. -/
@[elab_as_elim]
def casesOn' {motive : IncidenceWalkCat src tgt → Sort*} (x : IncidenceWalkCat src tgt)
    (vertex : ∀ v, motive (vertex v)) (halfEdge : ∀ f, motive (halfEdge f)) : motive x :=
  match x with
  | ⟨.vertex v⟩ => vertex v
  | ⟨.halfEdge f⟩ => halfEdge f

/-- Morphism type between two objects of `IncidenceWalkCat src tgt`. -/
def Hom (X Y : IncidenceWalkCat src tgt) : Type u :=
  match X.as, Y.as with
  | .vertex v, .vertex v' => ULift.{u} (PLift (v = v'))
  | .halfEdge f, .halfEdge f' => ULift.{u} (PLift (tgt f = tgt f'))
  | .vertex v, .halfEdge f' => {f : F // src f = v ∧ tgt f = tgt f'}
  | .halfEdge _, .vertex _ => PEmpty

/-- Identity morphism in `IncidenceWalkCat src tgt`. -/
def id (X : IncidenceWalkCat src tgt) : Hom X X :=
  match X with
  | ⟨.vertex _⟩ => ULift.up (PLift.up rfl)
  | ⟨.halfEdge _⟩ => ULift.up (PLift.up rfl)

/-- Composition of morphisms in `IncidenceWalkCat src tgt`. -/
def comp {X Y Z : IncidenceWalkCat src tgt} (g : Hom X Y) (h : Hom Y Z) : Hom X Z :=
  match X, Y, Z, g, h with
  | ⟨.vertex _⟩, ⟨.vertex _⟩, ⟨.vertex _⟩, ⟨⟨h₁⟩⟩, ⟨⟨h₂⟩⟩ => ULift.up (PLift.up (h₁.trans h₂))
  | ⟨.vertex _⟩, ⟨.vertex _⟩, ⟨.halfEdge _⟩, ⟨⟨h₁⟩⟩, ⟨f, hf₁, hf₂⟩ => ⟨f, hf₁.trans h₁.symm, hf₂⟩
  | ⟨.vertex _⟩, ⟨.halfEdge _⟩, ⟨.halfEdge _⟩, ⟨f, hf₁, hf₂⟩, ⟨⟨h₂⟩⟩ => ⟨f, hf₁, hf₂.trans h₂⟩
  | ⟨.vertex _⟩, ⟨.halfEdge _⟩, ⟨.vertex _⟩, _, e => PEmpty.elim e
  | ⟨.halfEdge _⟩, ⟨.vertex _⟩, _, e, _ => PEmpty.elim e
  | ⟨.halfEdge _⟩, ⟨.halfEdge _⟩, ⟨.vertex _⟩, _, e => PEmpty.elim e
  | ⟨.halfEdge _⟩, ⟨.halfEdge _⟩, ⟨.halfEdge _⟩, ⟨⟨h₁⟩⟩, ⟨⟨h₂⟩⟩ =>
      ULift.up (PLift.up (h₁.trans h₂))

/-- Small category structure on `IncidenceWalkCat src tgt`. -/
instance instSmallCategory : SmallCategory (IncidenceWalkCat src tgt) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ f
    · rcases f with ⟨⟨_⟩⟩; rfl
    · rcases f with ⟨_, _, _⟩; rfl
    · exact PEmpty.elim f
    · rcases f with ⟨⟨_⟩⟩; rfl
  comp_id := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ f
    · rcases f with ⟨⟨_⟩⟩; rfl
    · rcases f with ⟨_, _, _⟩; rfl
    · exact PEmpty.elim f
    · rcases f with ⟨⟨_⟩⟩; rfl
  assoc := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ f g h
    all_goals
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | (rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl)
      | (rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rcases h with ⟨_, _, _⟩; rfl)
      | (rcases f with ⟨⟨_⟩⟩; rcases g with ⟨_, _, _⟩; rcases h with ⟨⟨_⟩⟩; rfl)
      | (rcases f with ⟨_, _, _⟩; rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl)

theorem hom_def (X Y : IncidenceWalkCat src tgt) : (X ⟶ Y) = Hom X Y := rfl

@[simp] theorem id_vertex (v : V) :
    (𝟙 (vertex (src := src) (tgt := tgt) v) : ULift.{u} (PLift (v = v))) =
      ULift.up (PLift.up rfl) := rfl

@[simp] theorem id_halfEdge (f : F) :
    (𝟙 (halfEdge (src := src) (tgt := tgt) f) : ULift.{u} (PLift (tgt f = tgt f))) =
      ULift.up (PLift.up rfl) := rfl

@[simp] theorem comp_vertex_vertex_vertex {v₁ v₂ v₃ : V}
    (g : (vertex (src := src) (tgt := tgt) v₁ ⟶ vertex v₂))
    (h : (vertex (src := src) (tgt := tgt) v₂ ⟶ vertex v₃)) :
    (g ≫ h : ULift.{u} (PLift (v₁ = v₃))) =
      ULift.up (PLift.up (g.down.down.trans h.down.down)) := by
  rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl

@[simp] theorem comp_halfEdge_halfEdge_halfEdge {f₁ f₂ f₃ : F}
    (g : (halfEdge (src := src) (tgt := tgt) f₁ ⟶ halfEdge f₂))
    (h : (halfEdge (src := src) (tgt := tgt) f₂ ⟶ halfEdge f₃)) :
    (g ≫ h : ULift.{u} (PLift (tgt f₁ = tgt f₃))) =
      ULift.up (PLift.up (g.down.down.trans h.down.down)) := by
  rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl

@[simp] theorem comp_vertex_vertex_halfEdge {v₁ v₂ : V} {f' : F}
    (g : (vertex (src := src) (tgt := tgt) v₁ ⟶ vertex v₂))
    (f : (vertex (src := src) (tgt := tgt) v₂ ⟶ halfEdge f')) :
    ((g ≫ f : {f : F // src f = v₁ ∧ tgt f = tgt f'}).1) = f.1 := by
  rcases g with ⟨⟨_⟩⟩; rcases f with ⟨_, _, _⟩; rfl

@[simp] theorem comp_vertex_halfEdge_halfEdge {v : V} {f₁ f₂ : F}
    (f : (vertex (src := src) (tgt := tgt) v ⟶ halfEdge f₁))
    (h : (halfEdge (src := src) (tgt := tgt) f₁ ⟶ halfEdge f₂)) :
    ((f ≫ h : {f : F // src f = v ∧ tgt f = tgt f₂}).1) = f.1 := by
  rcases f with ⟨_, _, _⟩; rcases h with ⟨⟨_⟩⟩; rfl

/-- The morphism `vertex (src f) ⟶ halfEdge f` in `IncidenceWalkCat src tgt` represented by a
flag `f : F`. -/
def flagHom (f : F) : vertex (src := src) (tgt := tgt) (src f) ⟶ halfEdge f :=
  ⟨f, rfl, rfl⟩

@[simp] theorem flagHom_val (f : F) :
    ((flagHom (src := src) (tgt := tgt) f : {g : F // src g = src f ∧ tgt g = tgt f}).1) = f := rfl

/-- Canonical isomorphism `halfEdge f₁ ≅ halfEdge f₂` in `IncidenceWalkCat src tgt` whenever `f₁`
and `f₂` have the same edge image `tgt f₁ = tgt f₂`. -/
def halfEdgeIso {f₁ f₂ : F} (h : tgt f₁ = tgt f₂) :
    halfEdge (src := src) (tgt := tgt) f₁ ≅ halfEdge f₂ where
  hom := ULift.up (PLift.up h)
  inv := ULift.up (PLift.up h.symm)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] theorem halfEdgeIso_hom {f₁ f₂ : F} (h : tgt f₁ = tgt f₂) :
    ((halfEdgeIso (src := src) (tgt := tgt) h).hom : ULift.{u} (PLift (tgt f₁ = tgt f₂))) =
      ULift.up (PLift.up h) := rfl

@[simp] theorem halfEdgeIso_inv {f₁ f₂ : F} (h : tgt f₁ = tgt f₂) :
    ((halfEdgeIso (src := src) (tgt := tgt) h).inv : ULift.{u} (PLift (tgt f₂ = tgt f₁))) =
      ULift.up (PLift.up h.symm) := rfl

theorem hom_halfEdge_vertex_isEmpty (f : F) (v : V) :
    IsEmpty (halfEdge (src := src) (tgt := tgt) f ⟶ vertex v) :=
  ⟨fun h ↦ PEmpty.elim h⟩

/-- Every morphism `vertex v ⟶ halfEdge f'` in `IncidenceWalkCat src tgt` is uniquely determined by
its underlying flag. -/
theorem hom_vertex_halfEdge_ext {v : V} {f' : F}
    {g₁ g₂ : (vertex (src := src) (tgt := tgt) v ⟶ halfEdge f')}
    (h : (g₁ : {f : F // src f = v ∧ tgt f = tgt f'}).1 =
      (g₂ : {f : F // src f = v ∧ tgt f = tgt f'}).1) :
    g₁ = g₂ :=
  Subtype.ext h

end IncidenceWalkCat

/-! ### Canonical projection functor and equivalence $I(G) \simeq J(G)$ -/

section Equivalence

variable {V E F : Type u} (src : F → V) (tgt : F → E)

/-- The canonical projection functor $I(G) \to J(G)$ sending `vertex v` to `vertex v` and
`halfEdge f` to `edge (tgt f)`. -/
def incidenceWalkToBipartiteFlag :
    IncidenceWalkCat src tgt ⥤ BipartiteFlagCat src tgt where
  obj X := match X with
    | ⟨.vertex v⟩ => BipartiteFlagCat.vertex v
    | ⟨.halfEdge f⟩ => BipartiteFlagCat.edge (tgt f)
  map {X Y} g := match X, Y, g with
    | ⟨.vertex _⟩, ⟨.vertex _⟩, g => g
    | ⟨.vertex _⟩, ⟨.halfEdge _⟩, g => g
    | ⟨.halfEdge _⟩, ⟨.vertex _⟩, g => PEmpty.elim g
    | ⟨.halfEdge _⟩, ⟨.halfEdge _⟩, g => g
  map_id := by rintro ⟨_ | _⟩ <;> rfl
  map_comp := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ g h
    all_goals
      first
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | (rcases g with ⟨⟨_⟩⟩; rcases h with ⟨⟨_⟩⟩; rfl)
      | (rcases g with ⟨⟨_⟩⟩; rcases h with ⟨_, _, _⟩; rfl)
      | (rcases g with ⟨_, _, _⟩; rcases h with ⟨⟨_⟩⟩; rfl)

@[simp] theorem incidenceWalkToBipartiteFlag_obj_vertex (v : V) :
    (incidenceWalkToBipartiteFlag src tgt).obj (IncidenceWalkCat.vertex v) =
      BipartiteFlagCat.vertex v := rfl

@[simp] theorem incidenceWalkToBipartiteFlag_obj_halfEdge (f : F) :
    (incidenceWalkToBipartiteFlag src tgt).obj (IncidenceWalkCat.halfEdge f) =
      BipartiteFlagCat.edge (tgt f) := rfl

@[simp] theorem incidenceWalkToBipartiteFlag_map_flagHom (f : F) :
    (incidenceWalkToBipartiteFlag src tgt).map (IncidenceWalkCat.flagHom f) =
      BipartiteFlagCat.flagHom f := rfl

/-- The projection functor `incidenceWalkToBipartiteFlag src tgt` is unconditionally full. -/
instance incidenceWalkToBipartiteFlag_full :
    (incidenceWalkToBipartiteFlag src tgt).Full where
  map_surjective := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ g
    · exact ⟨g, rfl⟩
    · exact ⟨g, rfl⟩
    · exact PEmpty.elim g
    · exact ⟨g, rfl⟩

/-- The projection functor `incidenceWalkToBipartiteFlag src tgt` is unconditionally faithful. -/
instance incidenceWalkToBipartiteFlag_faithful :
    (incidenceWalkToBipartiteFlag src tgt).Faithful where
  map_injective := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ g₁ g₂ h
    · exact h
    · exact h
    · exact PEmpty.elim g₁
    · exact h

/-- The projection functor `incidenceWalkToBipartiteFlag src tgt` is essentially surjective
whenever `tgt : F → E` is surjective. -/
theorem incidenceWalkToBipartiteFlag_essSurj (hsurj : Function.Surjective tgt) :
    (incidenceWalkToBipartiteFlag src tgt).EssSurj where
  mem_essImage Y := by
    cases Y using BipartiteFlagCat.casesOn' with
    | vertex v => exact ⟨IncidenceWalkCat.vertex v, ⟨Iso.refl _⟩⟩
    | edge e =>
      obtain ⟨f, hf⟩ := hsurj e
      exact ⟨IncidenceWalkCat.halfEdge f, ⟨eqToIso (by simp [hf])⟩⟩

/-- The projection functor `incidenceWalkToBipartiteFlag src tgt` is an equivalence of categories
whenever `tgt : F → E` is surjective. -/
theorem incidenceWalkToBipartiteFlag_isEquivalence (hsurj : Function.Surjective tgt) :
    (incidenceWalkToBipartiteFlag src tgt).IsEquivalence := by
  have := incidenceWalkToBipartiteFlag_essSurj src tgt hsurj
  exact { }

/-- The canonical equivalence of categories `IncidenceWalkCat src tgt ≌ BipartiteFlagCat src tgt`
whenever `tgt : F → E` is surjective. -/
noncomputable def incidenceWalkEquivBipartiteFlag (hsurj : Function.Surjective tgt) :
    IncidenceWalkCat src tgt ≌ BipartiteFlagCat src tgt :=
  have := incidenceWalkToBipartiteFlag_isEquivalence src tgt hsurj
  (incidenceWalkToBipartiteFlag src tgt).asEquivalence

@[simp] theorem incidenceWalkEquivBipartiteFlag_functor (hsurj : Function.Surjective tgt) :
    (incidenceWalkEquivBipartiteFlag src tgt hsurj).functor =
      incidenceWalkToBipartiteFlag src tgt := rfl

/-- Sharpness of surjectivity: if `tgt : F → E` is not surjective, then the projection functor
`incidenceWalkToBipartiteFlag src tgt` is not essentially surjective. -/
theorem not_essSurj_of_not_surjective (h : ¬ Function.Surjective tgt) :
    ¬ (incidenceWalkToBipartiteFlag src tgt).EssSurj := by
  intro hess
  apply h
  intro e
  obtain ⟨X, ⟨iso⟩⟩ := hess.mem_essImage (BipartiteFlagCat.edge e)
  cases X using IncidenceWalkCat.casesOn' with
  | vertex _ => exact PEmpty.elim iso.inv
  | halfEdge f => exact ⟨f, iso.hom.down.down⟩

/-- The projection functor `incidenceWalkToBipartiteFlag src tgt` is essentially surjective if and
only if `tgt : F → E` is surjective. -/
theorem essSurj_incidenceWalkToBipartiteFlag_iff :
    (incidenceWalkToBipartiteFlag src tgt).EssSurj ↔ Function.Surjective tgt :=
  ⟨fun hess ↦ by by_contra h; exact not_essSurj_of_not_surjective src tgt h hess,
    incidenceWalkToBipartiteFlag_essSurj src tgt⟩

end Equivalence

/-! ### Limit comparison along $I(G) \simeq J(G)$ and `Type`-valued limit sections -/

section LimitComparison

variable {V E F : Type u} (src : F → V) (tgt : F → E)

/-- For any diagram `D : BipartiteFlagCat src tgt ⥤ C`, the pulled-back diagram along
`incidenceWalkToBipartiteFlag src tgt` admits a limit if and only if `D` does, whenever `tgt` is
surjective. -/
theorem hasLimit_incidenceWalk_iff {C : Type v} [Category.{w} C]
    (D : BipartiteFlagCat src tgt ⥤ C) (hsurj : Function.Surjective tgt) :
    HasLimit (incidenceWalkToBipartiteFlag src tgt ⋙ D) ↔ HasLimit D :=
  Limits.hasLimit_equivalence_comp_iff (incidenceWalkEquivBipartiteFlag src tgt hsurj)

/-- Canonical isomorphism `limit (incidenceWalkToBipartiteFlag src tgt ⋙ D) ≅ limit D` induced by
the equivalence $I(G) \simeq J(G)$ when `tgt` is surjective. -/
noncomputable def limitIncidenceWalkIso {C : Type v} [Category.{w} C]
    (D : BipartiteFlagCat src tgt ⥤ C) (hsurj : Function.Surjective tgt)
    [HasLimit D] [HasLimit (incidenceWalkToBipartiteFlag src tgt ⋙ D)] :
    limit (incidenceWalkToBipartiteFlag src tgt ⋙ D) ≅ limit D :=
  HasLimit.isoOfEquivalence (incidenceWalkEquivBipartiteFlag src tgt hsurj) (Iso.refl _)

@[reassoc (attr := simp)]
theorem limitIncidenceWalkIso_inv_π {C : Type v} [Category.{w} C]
    (D : BipartiteFlagCat src tgt ⥤ C) (hsurj : Function.Surjective tgt)
    [HasLimit D] [HasLimit (incidenceWalkToBipartiteFlag src tgt ⋙ D)]
    (X : IncidenceWalkCat src tgt) :
    (limitIncidenceWalkIso src tgt D hsurj).inv ≫
        limit.π (incidenceWalkToBipartiteFlag src tgt ⋙ D) X =
      limit.π D ((incidenceWalkToBipartiteFlag src tgt).obj X) := by
  simpa [limitIncidenceWalkIso] using
    HasLimit.isoOfEquivalence_inv_π (incidenceWalkEquivBipartiteFlag src tgt hsurj)
      (Iso.refl (incidenceWalkToBipartiteFlag src tgt ⋙ D)) X

@[reassoc (attr := simp)]
theorem limitIncidenceWalkIso_hom_π {C : Type v} [Category.{w} C]
    (D : BipartiteFlagCat src tgt ⥤ C) (hsurj : Function.Surjective tgt)
    [HasLimit D] [HasLimit (incidenceWalkToBipartiteFlag src tgt ⋙ D)]
    (X : IncidenceWalkCat src tgt) :
    (limitIncidenceWalkIso src tgt D hsurj).hom ≫
        limit.π D ((incidenceWalkToBipartiteFlag src tgt).obj X) =
      limit.π (incidenceWalkToBipartiteFlag src tgt ⋙ D) X := by
  rw [← limitIncidenceWalkIso_inv_π src tgt D hsurj X, Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)]
theorem limitIncidenceWalkIso_hom_π_vertex {C : Type v} [Category.{w} C]
    (D : BipartiteFlagCat src tgt ⥤ C) (hsurj : Function.Surjective tgt)
    [HasLimit D] [HasLimit (incidenceWalkToBipartiteFlag src tgt ⋙ D)] (v : V) :
    (limitIncidenceWalkIso src tgt D hsurj).hom ≫ limit.π D (BipartiteFlagCat.vertex v) =
      limit.π (incidenceWalkToBipartiteFlag src tgt ⋙ D) (IncidenceWalkCat.vertex v) :=
  limitIncidenceWalkIso_hom_π src tgt D hsurj (IncidenceWalkCat.vertex v)

@[reassoc (attr := simp)]
theorem limitIncidenceWalkIso_hom_π_edge {C : Type v} [Category.{w} C]
    (D : BipartiteFlagCat src tgt ⥤ C) (hsurj : Function.Surjective tgt)
    [HasLimit D] [HasLimit (incidenceWalkToBipartiteFlag src tgt ⋙ D)] (f : F) :
    (limitIncidenceWalkIso src tgt D hsurj).hom ≫ limit.π D (BipartiteFlagCat.edge (tgt f)) =
      limit.π (incidenceWalkToBipartiteFlag src tgt ⋙ D) (IncidenceWalkCat.halfEdge f) :=
  limitIncidenceWalkIso_hom_π src tgt D hsurj (IncidenceWalkCat.halfEdge f)

/-- Explicit equivalence between `D.sections` and compatible pairs of vertex- and edge-indexed
sections for a `Type`-valued diagram `D : BipartiteFlagCat src tgt ⥤ Type w`. -/
def bipartiteFlagSectionsEquiv (D : BipartiteFlagCat src tgt ⥤ Type w) :
    D.sections ≃
      {x : (∀ v, D.obj (BipartiteFlagCat.vertex v)) × (∀ e, D.obj (BipartiteFlagCat.edge e)) //
        ∀ f, D.map (BipartiteFlagCat.flagHom f) (x.1 (src f)) = x.2 (tgt f)} where
  toFun s :=
    ⟨(fun v ↦ s.1 (BipartiteFlagCat.vertex v), fun e ↦ s.1 (BipartiteFlagCat.edge e)),
      fun f ↦ s.2 (BipartiteFlagCat.flagHom f)⟩
  invFun x :=
    ⟨fun X ↦ match X with
      | ⟨.vertex v⟩ => x.1.1 v
      | ⟨.edge e⟩ => x.1.2 e,
    by
      rintro ⟨v | e⟩ ⟨v' | e'⟩ g
      · rcases g with ⟨⟨rfl⟩⟩
        change D.map (𝟙 (BipartiteFlagCat.vertex v)) (x.1.1 v) = x.1.1 v
        rw [D.map_id]; rfl
      · rcases g with ⟨f, rfl, rfl⟩
        exact x.2 f
      · exact PEmpty.elim g
      · rcases g with ⟨⟨rfl⟩⟩
        change D.map (𝟙 (BipartiteFlagCat.edge e)) (x.1.2 e) = x.1.2 e
        rw [D.map_id]; rfl⟩
  left_inv s := by
    apply Subtype.ext; funext X
    cases X using BipartiteFlagCat.casesOn' with
    | vertex _ => rfl
    | edge _ => rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem bipartiteFlagSectionsEquiv_apply_fst (D : BipartiteFlagCat src tgt ⥤ Type w)
    (s : D.sections) (v : V) :
    (bipartiteFlagSectionsEquiv src tgt D s).1.1 v = s.1 (BipartiteFlagCat.vertex v) := rfl

@[simp] theorem bipartiteFlagSectionsEquiv_apply_snd (D : BipartiteFlagCat src tgt ⥤ Type w)
    (s : D.sections) (e : E) :
    (bipartiteFlagSectionsEquiv src tgt D s).1.2 e = s.1 (BipartiteFlagCat.edge e) := rfl

@[simp] theorem bipartiteFlagSectionsEquiv_symm_apply_vertex (D : BipartiteFlagCat src tgt ⥤ Type w)
    (x : {x : (∀ v, D.obj (BipartiteFlagCat.vertex v)) × (∀ e, D.obj (BipartiteFlagCat.edge e)) //
      ∀ f, D.map (BipartiteFlagCat.flagHom f) (x.1 (src f)) = x.2 (tgt f)}) (v : V) :
    ((bipartiteFlagSectionsEquiv src tgt D).symm x).1 (BipartiteFlagCat.vertex v) = x.1.1 v := rfl

@[simp] theorem bipartiteFlagSectionsEquiv_symm_apply_edge (D : BipartiteFlagCat src tgt ⥤ Type w)
    (x : {x : (∀ v, D.obj (BipartiteFlagCat.vertex v)) × (∀ e, D.obj (BipartiteFlagCat.edge e)) //
      ∀ f, D.map (BipartiteFlagCat.flagHom f) (x.1 (src f)) = x.2 (tgt f)}) (e : E) :
    ((bipartiteFlagSectionsEquiv src tgt D).symm x).1 (BipartiteFlagCat.edge e) = x.1.2 e := rfl

/-- Explicit equivalence identifying `limit D` for a `Type`-valued diagram
`D : BipartiteFlagCat src tgt ⥤ Type w` (with `[HasLimit D]`) with compatible vertex- and
edge-indexed sections. -/
noncomputable def bipartiteFlagLimitEquiv (D : BipartiteFlagCat src tgt ⥤ Type w) [HasLimit D] :
    limit D ≃
      {x : (∀ v, D.obj (BipartiteFlagCat.vertex v)) × (∀ e, D.obj (BipartiteFlagCat.edge e)) //
        ∀ f, D.map (BipartiteFlagCat.flagHom f) (x.1 (src f)) = x.2 (tgt f)} :=
  (Types.limitEquivSections D).trans (bipartiteFlagSectionsEquiv src tgt D)

@[simp] theorem bipartiteFlagLimitEquiv_apply_fst (D : BipartiteFlagCat src tgt ⥤ Type w)
    [HasLimit D] (x : limit D) (v : V) :
    (bipartiteFlagLimitEquiv src tgt D x).1.1 v = limit.π D (BipartiteFlagCat.vertex v) x := rfl

@[simp] theorem bipartiteFlagLimitEquiv_apply_snd (D : BipartiteFlagCat src tgt ⥤ Type w)
    [HasLimit D] (x : limit D) (e : E) :
    (bipartiteFlagLimitEquiv src tgt D x).1.2 e = limit.π D (BipartiteFlagCat.edge e) x := rfl

@[simp] theorem bipartiteFlagLimitEquiv_symm_π_vertex (D : BipartiteFlagCat src tgt ⥤ Type w)
    [HasLimit D]
    (x : {x : (∀ v, D.obj (BipartiteFlagCat.vertex v)) × (∀ e, D.obj (BipartiteFlagCat.edge e)) //
      ∀ f, D.map (BipartiteFlagCat.flagHom f) (x.1 (src f)) = x.2 (tgt f)}) (v : V) :
    limit.π D (BipartiteFlagCat.vertex v) ((bipartiteFlagLimitEquiv src tgt D).symm x) = x.1.1 v :=
  by simp [bipartiteFlagLimitEquiv]

@[simp] theorem bipartiteFlagLimitEquiv_symm_π_edge (D : BipartiteFlagCat src tgt ⥤ Type w)
    [HasLimit D]
    (x : {x : (∀ v, D.obj (BipartiteFlagCat.vertex v)) × (∀ e, D.obj (BipartiteFlagCat.edge e)) //
      ∀ f, D.map (BipartiteFlagCat.flagHom f) (x.1 (src f)) = x.2 (tgt f)}) (e : E) :
    limit.π D (BipartiteFlagCat.edge e) ((bipartiteFlagLimitEquiv src tgt D).symm x) = x.1.2 e :=
  by simp [bipartiteFlagLimitEquiv]

end LimitComparison

/-! ### Sharpness witnesses for non-surjective `tgt` -/

/-- Sharpness witness: on `V = PEmpty`, `E = PUnit`, `F = PEmpty`, the edge map `tgt` is not
surjective, so `incidenceWalkToBipartiteFlag` fails to be essentially surjective. -/
theorem not_essSurj_emptyFlags :
    ¬ (incidenceWalkToBipartiteFlag (V := PEmpty.{u + 1}) (E := PUnit.{u + 1}) (F := PEmpty.{u + 1})
        PEmpty.elim PEmpty.elim).EssSurj :=
  not_essSurj_of_not_surjective _ _ fun h ↦ by
    obtain ⟨f, _⟩ := h PUnit.unit
    exact PEmpty.elim f

/-- Nontrivial sharpness witness on `V = E = F = Fin 2` with constant edge map `fun _ ↦ 0`:
since edge `1` has no incident flag, `incidenceWalkToBipartiteFlag` is not essentially
surjective. -/
theorem not_essSurj_constEdge_finTwo :
    ¬ (incidenceWalkToBipartiteFlag (V := Fin 2) (E := Fin 2) (F := Fin 2)
        _root_.id (fun _ ↦ (0 : Fin 2))).EssSurj :=
  not_essSurj_of_not_surjective _ _ fun h ↦ by
    obtain ⟨_, hf⟩ := h 1
    exact absurd hf (Fin.zero_ne_one)

end CategoryTheory

/-! ### SimpleGraph specialization and positive witnesses -/

namespace SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V)

/-- The edge map `G.Dart → G.edgeSet` sending each dart of `G` to its underlying undirected edge. -/
def dartEdge (d : G.Dart) : G.edgeSet :=
  ⟨d.edge, d.edge_mem⟩

@[simp] theorem dartEdge_coe (d : G.Dart) : ((G.dartEdge d : G.edgeSet) : Sym2 V) = d.edge := rfl

@[simp] theorem dartEdge_symm (d : G.Dart) : G.dartEdge d.symm = G.dartEdge d :=
  Subtype.ext d.edge_symm

/-- Every edge of a simple graph `G` is the underlying edge of at least one dart. -/
theorem dartEdge_surjective : Function.Surjective G.dartEdge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨⟨(u, v), he⟩, Subtype.ext rfl⟩

/-- The bipartite flag category $J(G)$ of a simple graph `G`, with vertices `V`, edges `G.edgeSet`,
and flags `G.Dart`. -/
abbrev bipartiteFlagCat : Type u :=
  CategoryTheory.BipartiteFlagCat (fun d : G.Dart ↦ d.fst) G.dartEdge

/-- The incidence-subdivision category $I(G)$ of a simple graph `G`, with vertices `V` and
half-edges `G.Dart`. -/
abbrev incidenceWalkCat : Type u :=
  CategoryTheory.IncidenceWalkCat (fun d : G.Dart ↦ d.fst) G.dartEdge

/-- The unconditional equivalence of categories $I(G) \simeq J(G)$ for any simple graph `G`. -/
noncomputable def incidenceWalkEquivBipartiteFlag : G.incidenceWalkCat ≌ G.bipartiteFlagCat :=
  CategoryTheory.incidenceWalkEquivBipartiteFlag
    (fun d : G.Dart ↦ d.fst) G.dartEdge G.dartEdge_surjective

@[simp] theorem incidenceWalkEquivBipartiteFlag_functor :
    G.incidenceWalkEquivBipartiteFlag.functor =
      CategoryTheory.incidenceWalkToBipartiteFlag (fun d : G.Dart ↦ d.fst) G.dartEdge := rfl

/-- Positive witness on the nontrivial complete triangle graph `⊤ : SimpleGraph (Fin 3)`:
its incidence-subdivision category is equivalent to its bipartite flag category. -/
noncomputable def triangleBipartiteFlagEquiv :
    (⊤ : SimpleGraph (Fin 3)).incidenceWalkCat ≌ (⊤ : SimpleGraph (Fin 3)).bipartiteFlagCat :=
  (⊤ : SimpleGraph (Fin 3)).incidenceWalkEquivBipartiteFlag

/-- In the triangle graph `⊤ : SimpleGraph (Fin 3)`, the two opposite darts on the edge `{0, 1}`
are canonically isomorphic half-edge objects in `IncidenceWalkCat`. -/
def triangleOppositeDartsIso :
    let d : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
    CategoryTheory.IncidenceWalkCat.halfEdge (src := fun d : (⊤ : SimpleGraph (Fin 3)).Dart ↦ d.fst)
        (tgt := (⊤ : SimpleGraph (Fin 3)).dartEdge) d ≅
      CategoryTheory.IncidenceWalkCat.halfEdge d.symm :=
  let d : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
  CategoryTheory.IncidenceWalkCat.halfEdgeIso
    (src := fun d : (⊤ : SimpleGraph (Fin 3)).Dart ↦ d.fst)
    (tgt := (⊤ : SimpleGraph (Fin 3)).dartEdge)
    ((⊤ : SimpleGraph (Fin 3)).dartEdge_symm d).symm

end SimpleGraph
