module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Buekenhout Pregeometries, Incidence Systems, Flags, Chambers, and Incidence Geometries

This module develops the basic combinatorial-geometric framework of Buekenhout pregeometries,
incidence structures (incidence systems), flags, chambers, and incidence geometries modeled directly
on simple graphs equipped with proper type-colorings.

Given a set of elements `X` and a type set `I`, a `PaperLib.Buekenhout.Pregeometry X I` pairs a
symmetric, irreflexive incidence graph `graph : SimpleGraph X` with a proper type-coloring
`coloring : graph.Coloring I` ensuring that incident elements carry distinct types. A pregeometry is
an incidence structure (`Pregeometry.IsIncidenceStructure`) when `X` is nonempty and every type in
`I` is realized, and an incidence geometry (`Pregeometry.IsIncidenceGeometry`) when, in addition,
every flag (clique in `graph`) extends to a chamber (a flag of cardinality equal to `rank`).

## Main declarations

* `PaperLib.Buekenhout.Pregeometry`, `PaperLib.Buekenhout.Pregeometry.ext`,
  `PaperLib.Buekenhout.Pregeometry.ext_iff`, `PaperLib.Buekenhout.Pregeometry.ofRel`,
  `PaperLib.Buekenhout.Pregeometry.irrefl_and_ne_type_iff`:
  pregeometry carrier, extensionality, and construction from a symmetric relation with
  type-separation.
* `PaperLib.Buekenhout.Pregeometry.Inc`, `PaperLib.Buekenhout.Pregeometry.typeOf`,
  `PaperLib.Buekenhout.Pregeometry.typeFiber`, `PaperLib.Buekenhout.Pregeometry.rank`,
  `PaperLib.Buekenhout.Pregeometry.elemDegree`,
  `PaperLib.Buekenhout.Pregeometry.IsIncidenceStructure`:
  incidence relation, element type map, type fibers, rank, element degree, and incidence
  structures.
* `PaperLib.Buekenhout.Pregeometry.IsFlag`, `PaperLib.Buekenhout.Pregeometry.IsChamber`,
  `PaperLib.Buekenhout.Pregeometry.IsIncidenceGeometry`:
  flags (cliques), chambers (full-rank flags), finite-type chamber characterizations, finset
  clique bridge, and Buekenhout incidence geometries.
* `PaperLib.Buekenhout.Pregeometry.point`, `PaperLib.Buekenhout.Pregeometry.simplex`,
  `PaperLib.Buekenhout.Pregeometry.completeMultipartite`,
  `PaperLib.Buekenhout.Pregeometry.threePath`:
  canonical rank-1 point, simplex, complete multipartite section-chamber geometry, and the
  separating three-vertex path incidence structure that is not an incidence geometry.

## References

* F. Buekenhout, *Diagrams for geometries and groups*, J. Combin. Theory Ser. A **27** (1979),
  121–151, DOI `10.1016/0097-3165(79)90041-4`.
* F. Buekenhout and A. M. Cohen, *Diagram Geometry*, Springer-Verlag, Berlin, 2013,
  DOI `10.1007/978-3-642-34453-4`.
* A. Pasini, *Diagram Geometries*, Oxford University Press, 1994,
  DOI `10.1093/oso/9780198534976.001.0001`.
-/

public section

namespace PaperLib.Buekenhout

/-! ### 1. Pregeometries, constructors, and core accessors -/

/-- A Buekenhout pregeometry over element set `X` and type set `I`, consisting of a symmetric,
irreflexive incidence graph `graph` and a proper type-coloring `coloring` sending incident elements
to distinct types. -/
structure Pregeometry (X I : Type*) where
  /-- The symmetric, irreflexive incidence graph on elements `X`. -/
  graph : SimpleGraph X
  /-- The proper type map `t : X → I` sending incident elements to distinct types. -/
  coloring : graph.Coloring I

namespace Pregeometry

section Core

variable {X I : Type*}

/-- Two pregeometries over `(X, I)` are equal when they have the same incidence adjacency and the
same type assignment on every element. -/
@[ext]
theorem ext {Γ₁ Γ₂ : Pregeometry X I}
    (hInc : ∀ x y, Γ₁.graph.Adj x y ↔ Γ₂.graph.Adj x y)
    (ht : ∀ x, Γ₁.coloring x = Γ₂.coloring x) : Γ₁ = Γ₂ := by
  obtain ⟨G₁, c₁⟩ := Γ₁
  obtain ⟨G₂, c₂⟩ := Γ₂
  have hG : G₁ = G₂ := SimpleGraph.ext (funext fun x ↦ funext fun y ↦ propext (hInc x y))
  subst hG
  congr 1
  ext x
  exact ht x

/-- Irreflexivity together with type separation on distinct related pairs is equivalent to
unconditional type separation `rel x y → t x ≠ t y`. -/
theorem irrefl_and_ne_type_iff (rel : X → X → Prop) (t : X → I) :
    (Std.Irrefl rel ∧ ∀ ⦃x y : X⦄, x ≠ y → rel x y → t x ≠ t y) ↔
      (∀ ⦃x y : X⦄, rel x y → t x ≠ t y) := by
  refine ⟨fun ⟨hirr, hsep⟩ x y hrel ↦ ?_,
    fun h ↦ ⟨⟨fun x hrel ↦ h hrel rfl⟩, fun _ _ _ hrel ↦ h hrel⟩⟩
  rcases eq_or_ne x y with rfl | hne
  · exact False.elim (hirr.irrefl x hrel)
  · exact hsep hne hrel

/-- Constructs a `Pregeometry X I` from a symmetric relation `rel` and a type map `t` separating
related elements (`rel x y → t x ≠ t y`). -/
@[expose]
def ofRel (rel : X → X → Prop) (t : X → I) (hsymm : Std.Symm rel)
    (hne : ∀ ⦃x y : X⦄, rel x y → t x ≠ t y) : Pregeometry X I where
  graph :=
    { Adj := rel
      symm := hsymm
      loopless := ⟨fun _ h ↦ hne h rfl⟩ }
  coloring := SimpleGraph.Coloring.mk t fun {_ _} h ↦ hne h

@[simp, grind =]
theorem graph_adj_ofRel (rel : X → X → Prop) (t : X → I) (hsymm : Std.Symm rel)
    (hne : ∀ ⦃x y : X⦄, rel x y → t x ≠ t y) (x y : X) :
    (ofRel rel t hsymm hne).graph.Adj x y ↔ rel x y := Iff.rfl

@[simp, grind =]
theorem coloring_ofRel (rel : X → X → Prop) (t : X → I) (hsymm : Std.Symm rel)
    (hne : ∀ ⦃x y : X⦄, rel x y → t x ≠ t y) :
    (ofRel rel t hsymm hne).coloring = SimpleGraph.Coloring.mk t fun {_ _} h ↦ hne h := rfl

end Core

section Accessors

variable {X I : Type*} (Γ : Pregeometry X I)

/-- Two elements `x, y : X` are *incident* in `Γ` if they are adjacent in `Γ.graph`. -/
@[expose]
def Inc (x y : X) : Prop := Γ.graph.Adj x y

/-- Definitional unfolding of `Pregeometry.Inc`. -/
theorem inc_def (x y : X) : Γ.Inc x y = Γ.graph.Adj x y := rfl

@[simp, grind =]
theorem inc_iff_adj {x y : X} : Γ.Inc x y ↔ Γ.graph.Adj x y := Iff.rfl

/-- Incidence is symmetric. -/
theorem inc_comm {x y : X} : Γ.Inc x y ↔ Γ.Inc y x := Γ.graph.adj_comm x y

/-- Symmetry of incidence in implication form. -/
@[symm]
theorem inc_symm {x y : X} (h : Γ.Inc x y) : Γ.Inc y x := Γ.graph.adj_symm h

/-- No element is incident to itself. -/
theorem inc_irrefl (x : X) : ¬ Γ.Inc x x := Γ.graph.irrefl

/-- Incident elements are distinct. -/
theorem ne_of_inc {x y : X} (h : Γ.Inc x y) : x ≠ y := Γ.graph.ne_of_adj h

/-- The type `Γ.typeOf x : I` assigned to an element `x : X`. -/
@[expose]
def typeOf (x : X) : I := Γ.coloring x

/-- Definitional unfolding of `Pregeometry.typeOf`. -/
theorem typeOf_def (x : X) : Γ.typeOf x = Γ.coloring x := rfl

@[simp, grind =]
theorem coloring_apply_eq_typeOf (x : X) : Γ.coloring x = Γ.typeOf x := rfl

@[simp, grind =]
theorem typeOf_ofRel (rel : X → X → Prop) (t : X → I) (hsymm : Std.Symm rel)
    (hne : ∀ ⦃x y : X⦄, rel x y → t x ≠ t y) (x : X) :
    (ofRel rel t hsymm hne).typeOf x = t x := rfl

/-- Incident elements in a pregeometry have distinct types. -/
theorem typeOf_ne_of_inc {x y : X} (h : Γ.Inc x y) : Γ.typeOf x ≠ Γ.typeOf y :=
  Γ.coloring.valid h

/-- Elements of the same type cannot be incident. -/
theorem not_inc_of_typeOf_eq {x y : X} (h : Γ.typeOf x = Γ.typeOf y) : ¬ Γ.Inc x y :=
  fun hinc ↦ Γ.typeOf_ne_of_inc hinc h

/-- The fiber `{x : X | Γ.typeOf x = i}` of elements of type `i : I`. -/
@[expose]
def typeFiber (i : I) : Set X := Γ.typeOf ⁻¹' {i}

/-- Definitional unfolding of `Pregeometry.typeFiber`. -/
theorem typeFiber_def (i : I) : Γ.typeFiber i = Γ.typeOf ⁻¹' {i} := rfl

@[simp, grind =]
theorem mem_typeFiber_iff {i : I} {x : X} : x ∈ Γ.typeFiber i ↔ Γ.typeOf x = i := Iff.rfl

/-- The type fiber coincides with the color class of `Γ.coloring`. -/
theorem typeFiber_eq_colorClass (i : I) : Γ.typeFiber i = Γ.coloring.colorClass i := rfl

/-- The rank of `Γ` is the cardinality `Nat.card I` of its type set `I`. -/
noncomputable def rank {X I : Type*} (_Γ : Pregeometry X I) : ℕ := Nat.card I

/-- Definitional unfolding of `Pregeometry.rank`. -/
theorem rank_def : Γ.rank = Nat.card I := by rfl

@[simp]
theorem rank_eq_card [Fintype I] : Γ.rank = Fintype.card I := Nat.card_eq_fintype_card

/-- The element degree of `x : X` in `Γ` is the cardinality of `{y : X | Γ.Inc y x}`. -/
noncomputable def elemDegree (x : X) : ℕ := Nat.card {y : X | Γ.Inc y x}

/-- Definitional unfolding of `Pregeometry.elemDegree`. -/
theorem elemDegree_def (x : X) : Γ.elemDegree x = Nat.card {y : X | Γ.Inc y x} := by rfl

/-- `Γ.elemDegree x` equals `Nat.card (Γ.graph.neighborSet x)`. -/
theorem elemDegree_eq_natCard_neighborSet (x : X) :
    Γ.elemDegree x = Nat.card (Γ.graph.neighborSet x) := by
  have hset : {y : X | Γ.Inc y x} = Γ.graph.neighborSet x := Set.ext fun _ ↦ Γ.inc_comm
  rw [elemDegree_def, hset]

@[simp]
theorem elemDegree_eq_degree (x : X) [Fintype (Γ.graph.neighborSet x)] :
    Γ.elemDegree x = Γ.graph.degree x := by
  rw [elemDegree_eq_natCard_neighborSet, Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree]

/-- A pregeometry is an *incidence structure* (or *incidence system*) when its element set `X` is
nonempty and its type map `Γ.typeOf : X → I` is surjective. -/
def IsIncidenceStructure : Prop := Nonempty X ∧ Function.Surjective Γ.typeOf

/-- Definitional unfolding of `Pregeometry.IsIncidenceStructure`. -/
theorem isIncidenceStructure_def :
    Γ.IsIncidenceStructure = (Nonempty X ∧ Function.Surjective Γ.typeOf) := by rfl

@[grind =]
theorem isIncidenceStructure_iff :
    Γ.IsIncidenceStructure ↔ Nonempty X ∧ Function.Surjective Γ.typeOf := Iff.rfl

end Accessors

section IncidenceStructure

variable {X I : Type*} {Γ : Pregeometry X I}

/-- An incidence structure has a nonempty element type. -/
theorem IsIncidenceStructure.nonempty (h : Γ.IsIncidenceStructure) : Nonempty X := h.1

/-- An incidence structure has a surjective type map. -/
theorem IsIncidenceStructure.surjective_typeOf (h : Γ.IsIncidenceStructure) :
    Function.Surjective Γ.typeOf := h.2

/-- An incidence structure has a nonempty type set `I`. -/
theorem IsIncidenceStructure.nonempty_types (h : Γ.IsIncidenceStructure) : Nonempty I := by
  obtain ⟨x⟩ := h.nonempty
  exact ⟨Γ.typeOf x⟩

/-- Every type fiber of an incidence structure is nonempty. -/
theorem IsIncidenceStructure.typeFiber_nonempty (h : Γ.IsIncidenceStructure) (i : I) :
    (Γ.typeFiber i).Nonempty := h.surjective_typeOf i

/-- A finite-type incidence structure has strictly positive rank. -/
theorem IsIncidenceStructure.pos_rank [Finite I] (h : Γ.IsIncidenceStructure) : 0 < Γ.rank := by
  have hI : Nonempty I := h.nonempty_types
  rw [Γ.rank_def]
  exact Nat.card_pos

end IncidenceStructure

/-! ### 2. Flags, chambers, and incidence geometries -/

section FlagsAndChambers

variable {X I : Type*} (Γ : Pregeometry X I)

/-- A subset `F : Set X` is a *flag* of `Γ` if its elements are pairwise incident, equivalently a
clique in `Γ.graph`. -/
def IsFlag (F : Set X) : Prop := Γ.graph.IsClique F

/-- Definitional unfolding of `Pregeometry.IsFlag`. -/
theorem isFlag_def (F : Set X) : Γ.IsFlag F = Γ.graph.IsClique F := by rfl

@[grind =]
theorem isFlag_iff {F : Set X} :
    Γ.IsFlag F ↔ ∀ ⦃x⦄, x ∈ F → ∀ ⦃y⦄, y ∈ F → x ≠ y → Γ.Inc x y := Iff.rfl

/-- Flag membership is equivalent to being a clique in `Γ.graph`. -/
theorem isFlag_iff_isClique {F : Set X} : Γ.IsFlag F ↔ Γ.graph.IsClique F := Iff.rfl

@[simp high]
theorem isFlag_empty : Γ.IsFlag ∅ := SimpleGraph.isClique_empty

@[simp high]
theorem isFlag_singleton (x : X) : Γ.IsFlag {x} := SimpleGraph.isClique_singleton x

/-- A pair `{x, y}` is a flag iff `x ≠ y → Γ.Inc x y`. -/
theorem isFlag_pair_iff {x y : X} : Γ.IsFlag {x, y} ↔ (x ≠ y → Γ.Inc x y) := by
  rw [isFlag_iff_isClique, SimpleGraph.isClique_pair, inc_iff_adj]

end FlagsAndChambers

section FlagProps

variable {X I : Type*} {Γ : Pregeometry X I}

/-- Every subset of a flag is a flag. -/
theorem IsFlag.subset {F F' : Set X} (hF : Γ.IsFlag F) (hsub : F' ⊆ F) : Γ.IsFlag F' :=
  SimpleGraph.IsClique.subset hsub hF

/-- The type map `Γ.typeOf` is injective on any flag. -/
theorem IsFlag.injOn_typeOf {F : Set X} (hF : Γ.IsFlag F) : Set.InjOn Γ.typeOf F := by
  intro x hx y hy hxy
  by_contra hne
  exact Γ.typeOf_ne_of_inc (hF hx hy hne) hxy

/-- When the type set `I` is finite, every flag is finite. -/
theorem IsFlag.finite [Finite I] {F : Set X} (hF : Γ.IsFlag F) : F.Finite :=
  Set.Finite.of_finite_image (Set.toFinite _) hF.injOn_typeOf

/-- The image of a flag under `Γ.typeOf` has the same cardinality as the flag. -/
theorem IsFlag.ncard_image_typeOf [Finite I] {F : Set X} (hF : Γ.IsFlag F) :
    (Γ.typeOf '' F).ncard = F.ncard :=
  (Set.ncard_image_iff hF.finite).mpr hF.injOn_typeOf

/-- When the type set `I` is finite, every flag has cardinality at most `Γ.rank`. -/
theorem IsFlag.ncard_le_rank [Finite I] {F : Set X} (hF : Γ.IsFlag F) : F.ncard ≤ Γ.rank := by
  rw [← hF.ncard_image_typeOf, Γ.rank_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

end FlagProps

section Chambers

variable {X I : Type*} (Γ : Pregeometry X I)

/-- A subset `C : Set X` is a *chamber* of `Γ` if it is a flag whose type image is all of `I`. -/
def IsChamber (C : Set X) : Prop := Γ.IsFlag C ∧ Γ.typeOf '' C = Set.univ

/-- Definitional unfolding of `Pregeometry.IsChamber`. -/
theorem isChamber_def (C : Set X) :
    Γ.IsChamber C = (Γ.IsFlag C ∧ Γ.typeOf '' C = Set.univ) := by
  rfl

@[grind =]
theorem isChamber_iff {C : Set X} :
    Γ.IsChamber C ↔ Γ.IsFlag C ∧ Γ.typeOf '' C = Set.univ := Iff.rfl

/-- Every chamber is a flag. -/
theorem IsChamber.isFlag {Γ : Pregeometry X I} {C : Set X} (hC : Γ.IsChamber C) : Γ.IsFlag C :=
  hC.1

/-- Every chamber hits every type in `I`. -/
theorem IsChamber.image_typeOf_eq_univ {Γ : Pregeometry X I} {C : Set X} (hC : Γ.IsChamber C) :
    Γ.typeOf '' C = Set.univ := hC.2

/-- When `I` is finite, every chamber has cardinality equal to `Γ.rank`. -/
theorem IsChamber.ncard_eq {Γ : Pregeometry X I} [Finite I] {C : Set X} (hC : Γ.IsChamber C) :
    C.ncard = Γ.rank := by
  rw [← hC.isFlag.ncard_image_typeOf, hC.2, Set.ncard_univ, Γ.rank_def]

/-- When `I` is finite, every chamber is finite. -/
theorem IsChamber.finite {Γ : Pregeometry X I} [Finite I] {C : Set X} (hC : Γ.IsChamber C) :
    C.Finite := hC.isFlag.finite

/-- For finite `I`, `C` is a chamber iff `C` is a flag of cardinality `Γ.rank`. -/
theorem isChamber_iff_ncard_eq [Finite I] {C : Set X} :
    Γ.IsChamber C ↔ Γ.IsFlag C ∧ C.ncard = Γ.rank := by
  refine ⟨fun hC ↦ ⟨hC.isFlag, hC.ncard_eq⟩, fun ⟨hF, hcard⟩ ↦ ⟨hF, ?_⟩⟩
  refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
  rw [Set.ncard_univ, ← Γ.rank_def, ← hcard, hF.ncard_image_typeOf]

/-- `C` is a chamber iff `C` is a flag whose type image is all of `I`. -/
theorem isChamber_iff_image_typeOf_eq_univ {C : Set X} :
    Γ.IsChamber C ↔ Γ.IsFlag C ∧ Γ.typeOf '' C = Set.univ := Iff.rfl

/-- In a chamber, every type `i : I` is represented by a unique element of the chamber. -/
theorem IsChamber.existsUnique_mem_of_type {Γ : Pregeometry X I} {C : Set X}
    (hC : Γ.IsChamber C) (i : I) : ∃! x : X, x ∈ C ∧ Γ.typeOf x = i := by
  have hi : i ∈ Γ.typeOf '' C := hC.2 ▸ Set.mem_univ i
  obtain ⟨x, hxC, hxt⟩ := hi
  refine ⟨x, ⟨hxC, hxt⟩, fun y ⟨hyC, hyt⟩ ↦ ?_⟩
  exact hC.isFlag.injOn_typeOf hyC hxC (hyt.trans hxt.symm)

/-- Any flag hitting every type `i : I` is a chamber. -/
theorem isChamber_of_isFlag_of_forall_exists {C : Set X} (hF : Γ.IsFlag C)
    (hsurj : ∀ i : I, ∃ x ∈ C, Γ.typeOf x = i) : Γ.IsChamber C :=
  ⟨hF, Set.eq_univ_of_forall hsurj⟩

/-- A `Finset X` coerces to a chamber iff it is an `Fintype.card I`-clique in `Γ.graph`. -/
theorem isChamber_coe_finset_iff [Fintype I] {C : Finset X} :
    Γ.IsChamber (C : Set X) ↔ Γ.graph.IsNClique (Fintype.card I) C := by
  rw [isChamber_iff_ncard_eq, isFlag_iff_isClique, Set.ncard_coe_finset, Γ.rank_eq_card,
    SimpleGraph.isNClique_iff]

/-- A pregeometry `Γ` is an *incidence geometry* if it is an incidence structure and every flag
is contained in a chamber. -/
def IsIncidenceGeometry : Prop :=
  Γ.IsIncidenceStructure ∧ ∀ F : Set X, Γ.IsFlag F → ∃ C : Set X, F ⊆ C ∧ Γ.IsChamber C

/-- Definitional unfolding of `Pregeometry.IsIncidenceGeometry`. -/
theorem isIncidenceGeometry_def :
    Γ.IsIncidenceGeometry =
      (Γ.IsIncidenceStructure ∧ ∀ F : Set X, Γ.IsFlag F → ∃ C : Set X, F ⊆ C ∧ Γ.IsChamber C) := by
  rfl

@[grind =]
theorem isIncidenceGeometry_iff :
    Γ.IsIncidenceGeometry ↔
      Γ.IsIncidenceStructure ∧ ∀ F : Set X, Γ.IsFlag F → ∃ C : Set X, F ⊆ C ∧ Γ.IsChamber C :=
  Iff.rfl

/-- Every incidence geometry is an incidence structure. -/
theorem IsIncidenceGeometry.isIncidenceStructure {Γ : Pregeometry X I}
    (h : Γ.IsIncidenceGeometry) : Γ.IsIncidenceStructure := h.1

/-- In an incidence geometry, every flag extends to a chamber. -/
theorem IsIncidenceGeometry.exists_chamber_superset {Γ : Pregeometry X I}
    (h : Γ.IsIncidenceGeometry) {F : Set X} (hF : Γ.IsFlag F) :
    ∃ C : Set X, F ⊆ C ∧ Γ.IsChamber C := h.2 F hF

/-- In an incidence geometry, every element belongs to some chamber. -/
theorem IsIncidenceGeometry.exists_chamber_mem {Γ : Pregeometry X I}
    (h : Γ.IsIncidenceGeometry) (x : X) : ∃ C : Set X, x ∈ C ∧ Γ.IsChamber C := by
  obtain ⟨C, hxC, hC⟩ := h.exists_chamber_superset (Γ.isFlag_singleton x)
  exact ⟨C, hxC rfl, hC⟩

/-- On a nonempty element type `X`, flag-to-chamber extension alone implies surjectivity of
`Γ.typeOf`, yielding an incidence geometry. -/
theorem isIncidenceGeometry_of_forall_isFlag [Nonempty X]
    (h : ∀ F : Set X, Γ.IsFlag F → ∃ C : Set X, F ⊆ C ∧ Γ.IsChamber C) :
    Γ.IsIncidenceGeometry := by
  refine ⟨⟨inferInstance, fun i ↦ ?_⟩, h⟩
  obtain ⟨C, -, hC⟩ := h ∅ Γ.isFlag_empty
  obtain ⟨x, -, hxt⟩ := (hC.existsUnique_mem_of_type i).exists
  exact ⟨x, hxt⟩

end Chambers

/-! ### 3. Canonical models and separation witnesses -/

section Models

/-- The canonical one-element rank-1 pregeometry on `Unit` with `Unit` types. -/
def point : Pregeometry Unit Unit where
  graph := ⊥
  coloring := (⊥ : SimpleGraph Unit).selfColoring

@[simp, grind =]
theorem typeOf_point (x : Unit) : point.typeOf x = x := rfl

/-- `Pregeometry.point` has rank `1`. -/
theorem rank_point : point.rank = 1 := by
  simp

/-- `Set.univ` is the unique chamber of `Pregeometry.point`. -/
theorem isChamber_point_iff {C : Set Unit} : point.IsChamber C ↔ C = Set.univ := by
  rw [isChamber_iff_image_typeOf_eq_univ]
  have himg : point.typeOf '' C = C := Set.image_id' C
  refine ⟨fun ⟨_, h⟩ ↦ himg ▸ h, fun hC ↦ ⟨?_, hC ▸ himg⟩⟩
  intro x _ y _ hne
  exact absurd (Subsingleton.elim x y) hne

/-- `Pregeometry.point` is an incidence geometry. -/
theorem isIncidenceGeometry_point : point.IsIncidenceGeometry :=
  point.isIncidenceGeometry_of_forall_isFlag fun F _ ↦
    ⟨Set.univ, Set.subset_univ F, isChamber_point_iff.mpr rfl⟩

/-- The simplex pregeometry on type set `I`: complete adjacency `⊤` on `I` with identity
type-coloring. -/
def simplex (I : Type*) : Pregeometry I I where
  graph := ⊤
  coloring := (⊤ : SimpleGraph I).selfColoring

@[simp, grind =]
theorem graph_adj_simplex (I : Type*) (x y : I) :
    (simplex I).graph.Adj x y ↔ x ≠ y := Iff.rfl

@[simp, grind =]
theorem typeOf_simplex (I : Type*) (x : I) : (simplex I).typeOf x = x := by rfl

/-- Every subset of `Pregeometry.simplex I` is a flag. -/
theorem isFlag_simplex (I : Type*) (F : Set I) : (simplex I).IsFlag F :=
  SimpleGraph.IsClique.top F

/-- `Set.univ` is the unique chamber of `Pregeometry.simplex I`. -/
theorem isChamber_simplex_iff {I : Type*} {C : Set I} :
    (simplex I).IsChamber C ↔ C = Set.univ := by
  rw [isChamber_iff_image_typeOf_eq_univ]
  have himg : (simplex I).typeOf '' C = C := Set.image_id' C
  exact ⟨fun ⟨_, h⟩ ↦ himg ▸ h, fun hC ↦ ⟨isFlag_simplex I C, hC ▸ himg⟩⟩

/-- For nonempty `I`, `Pregeometry.simplex I` is an incidence geometry. -/
theorem isIncidenceGeometry_simplex (I : Type*) [Nonempty I] :
    (simplex I).IsIncidenceGeometry :=
  (simplex I).isIncidenceGeometry_of_forall_isFlag fun F _ ↦
    ⟨Set.univ, Set.subset_univ F, isChamber_simplex_iff.mpr rfl⟩

/-- The complete multipartite pregeometry on `I × A` with types `I`, type projection `Prod.fst`,
and two elements incident iff they have distinct types. -/
def completeMultipartite (I A : Type*) : Pregeometry (I × A) I :=
  ofRel (fun x y : I × A ↦ x.1 ≠ y.1) Prod.fst ⟨fun _ _ h ↦ h.symm⟩ fun _ _ h ↦ h

@[simp, grind =]
theorem graph_adj_completeMultipartite (I A : Type*) (x y : I × A) :
    (completeMultipartite I A).graph.Adj x y ↔ x.1 ≠ y.1 := Iff.rfl

@[simp, grind =]
theorem typeOf_completeMultipartite (I A : Type*) (x : I × A) :
    (completeMultipartite I A).typeOf x = x.1 := by rfl

/-- A subset `F : Set (I × A)` is a flag of `completeMultipartite I A` iff `Prod.fst` is injective
on `F`. -/
theorem isFlag_completeMultipartite_iff {I A : Type*} {F : Set (I × A)} :
    (completeMultipartite I A).IsFlag F ↔ Set.InjOn Prod.fst F := by
  refine ⟨fun hF _ hx _ hy hfst ↦ ?_, fun hinj _ hx _ hy hne hfst ↦ hne (hinj hx hy hfst)⟩
  by_contra hne
  exact hF hx hy hne hfst

/-- The graph `Set.range (fun i ↦ (i, s i))` of any section `s : I → A` is a chamber of
`completeMultipartite I A`. -/
theorem isChamber_range_completeMultipartite {I A : Type*} (s : I → A) :
    (completeMultipartite I A).IsChamber (Set.range fun i ↦ (i, s i)) := by
  refine (completeMultipartite I A).isChamber_of_isFlag_of_forall_exists ?_ fun i ↦ ?_
  · rw [isFlag_completeMultipartite_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    cases hij
    rfl
  · exact ⟨(i, s i), ⟨i, rfl⟩, rfl⟩

/-- The chambers of `completeMultipartite I A` are precisely the graphs of sections `s : I → A`. -/
theorem isChamber_completeMultipartite_iff {I A : Type*} {C : Set (I × A)} :
    (completeMultipartite I A).IsChamber C ↔ ∃ s : I → A, C = Set.range fun i ↦ (i, s i) := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · classical
    choose f hf using fun i ↦ (hC.existsUnique_mem_of_type i).exists
    refine ⟨fun i ↦ (f i).2, Set.ext fun p ↦ ⟨fun hp ↦ ?_, ?_⟩⟩
    · have huniq : p = f p.1 := (hC.existsUnique_mem_of_type p.1).unique ⟨hp, rfl⟩ (hf p.1)
      refine ⟨p.1, Prod.ext rfl ?_⟩
      simpa using congrArg Prod.snd huniq.symm
    · rintro ⟨i, rfl⟩
      have heq : (i, (f i).2) = f i := Prod.ext (hf i).2.symm rfl
      simpa [heq] using (hf i).1
  · rintro ⟨s, rfl⟩
    exact isChamber_range_completeMultipartite s

/-- For nonempty `I` and nonempty `A`, `completeMultipartite I A` is an incidence geometry. -/
theorem isIncidenceGeometry_completeMultipartite (I A : Type*) [Nonempty I] [Nonempty A] :
    (completeMultipartite I A).IsIncidenceGeometry := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine (completeMultipartite I A).isIncidenceGeometry_of_forall_isFlag fun F hF ↦ ?_
  let s : I → A := fun i ↦ if h : ∃ a : A, (i, a) ∈ F then h.choose else a₀
  refine ⟨Set.range fun i ↦ (i, s i), fun ⟨i, a⟩ haF ↦ ?_,
    isChamber_range_completeMultipartite s⟩
  have hex : ∃ a' : A, (i, a') ∈ F := ⟨a, haF⟩
  have ha' : (i, hex.choose) ∈ F := hex.choose_spec
  have heq : (i, a) = (i, hex.choose) :=
    (isFlag_completeMultipartite_iff.mp hF) haF ha' rfl
  refine ⟨i, Prod.ext rfl ?_⟩
  have hs : s i = hex.choose := by simp [s, hex]
  exact hs.trans (congrArg Prod.snd heq.symm)

/-- The 3-vertex path pregeometry `0 — 1 — 2` on `Fin 3` with identity type map. -/
def threePath : Pregeometry (Fin 3) (Fin 3) where
  graph := SimpleGraph.pathGraph 3
  coloring := (SimpleGraph.pathGraph 3).selfColoring

@[simp, grind =]
theorem graph_adj_threePath (x y : Fin 3) :
    threePath.graph.Adj x y ↔ (SimpleGraph.pathGraph 3).Adj x y := Iff.rfl

@[simp, grind =]
theorem typeOf_threePath (x : Fin 3) : threePath.typeOf x = x := by rfl

/-- `Pregeometry.threePath` has rank `3`. -/
theorem rank_threePath : threePath.rank = 3 := by
  simp

/-- `Pregeometry.threePath` is an incidence structure. -/
theorem isIncidenceStructure_threePath : threePath.IsIncidenceStructure :=
  ⟨⟨0⟩, fun i ↦ ⟨i, rfl⟩⟩

/-- Every flag in `Pregeometry.threePath` has cardinality at most `2`. -/
theorem ncard_le_two_of_isFlag_threePath {F : Set (Fin 3)} (hF : threePath.IsFlag F) :
    F.ncard ≤ 2 := by
  have hnot : ¬ threePath.Inc 0 2 := by
    rw [inc_iff_adj, graph_adj_threePath]
    decide
  have hmiss : (0 : Fin 3) ∉ F ∨ (2 : Fin 3) ∉ F := by
    by_contra! hboth
    exact hnot (hF hboth.1 hboth.2 (by decide))
  rcases hmiss with h0 | h2
  · have hsub : F ⊆ ({(0 : Fin 3)} : Set (Fin 3))ᶜ := by simpa [Set.subset_compl_singleton_iff]
    calc
      F.ncard ≤ ({(0 : Fin 3)} : Set (Fin 3))ᶜ.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 2 := by simp
  · have hsub : F ⊆ ({(2 : Fin 3)} : Set (Fin 3))ᶜ := by simpa [Set.subset_compl_singleton_iff]
    calc
      F.ncard ≤ ({(2 : Fin 3)} : Set (Fin 3))ᶜ.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 2 := by simp

/-- `Pregeometry.threePath` is not an incidence geometry: its rank is `3`, whereas no flag has
more than `2` elements. -/
theorem not_isIncidenceGeometry_threePath : ¬ threePath.IsIncidenceGeometry := by
  intro hgeom
  obtain ⟨C, -, hC⟩ := hgeom.exists_chamber_superset threePath.isFlag_empty
  have hle : C.ncard ≤ 2 := ncard_le_two_of_isFlag_threePath hC.isFlag
  have hcard : C.ncard = 3 := hC.ncard_eq.trans rank_threePath
  omega

end Models

end Pregeometry

end PaperLib.Buekenhout
