module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Dimensional Simplicial Complexes, Cut Orientations, and Triangular Prisms

This module provides reusable foundations for finite simplicial complexes in ordered vector
spaces, binary face-cut orientations on extruded quadrilateral faces, and vertex-preserving
tetrahedral decompositions of triangular prisms over standard Lean axioms:

1. **Euclidean 3-Space and Finite Simplicial Complexes**:
   - `Fintype.Euclid3 := EuclideanSpace ℝ (Fin 3)`, coordinate constructors `Fintype.mkEuclid3` and
     `Fintype.ofFnEuclid3`, and coordinate-wise extensionality/summation lemmas.
   - `Fintype.simplexDownClosure`, `Fintype.simplicialComplexOfTets`,
     `Fintype.simplicialComplexOfEmbeddedTets`, and affine transport
     `Fintype.simplicialComplexMapAffine` for `Geometry.SimplicialComplex`.
2. **Binary Face-Cut Orientations (`Fintype.CutOrientation`)**:
   - Rising (`Fintype.CutOrientation.rising`) and falling (`Fintype.CutOrientation.falling`)
     diagonal cut orientations across an extruded quadrilateral face together with the involution
     `Fintype.CutOrientation.flip`.
3. **Reference Triangular Prism Geometry and Tetrahedral Decompositions**:
   - Six-vertex combinatorial prism `Fintype.PrismVertex := Fin 3 × Bool`, reference embedding
     `Fintype.prismEmbed` into `Fintype.unitPrismSet ⊆ Fintype.Euclid3`, triangular bases,
     quadrilateral lateral faces, original prism edges, diagonal face cuts, cut configurations
     `Fintype.PrismCutConfig`, meeting-cut and degeneracy predicates, vertex-preserving
     tetrahedral decompositions `Fintype.PrismTetDecomposition`, three-tetrahedron decompositions
     `Fintype.PrismThreeTetDecomposition`, and affine simplicial-complex realizations.
-/

public section

namespace Fintype

open Finset Set

/-! ### 1. Euclidean 3-Space and Finite Simplicial Complexes -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$, instantiated via
`EuclideanSpace ℝ (Fin 3)`. -/
abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Explicit coordinate constructor $(x, y, z) \in \mathbb{R}^3$. -/
def mkEuclid3 (x y z : ℝ) : Euclid3 := WithLp.toLp 2 ![x, y, z]

/-- Construct a point of `Euclid3` from a coordinate function `Fin 3 → ℝ`. -/
def ofFnEuclid3 (f : Fin 3 → ℝ) : Euclid3 := WithLp.toLp 2 f

@[simp]
theorem ofFnEuclid3_apply (f : Fin 3 → ℝ) (i : Fin 3) :
    ofFnEuclid3 f i = f i := by
  simp [ofFnEuclid3]

@[simp]
theorem mkEuclid3_zero (x y z : ℝ) : mkEuclid3 x y z 0 = x := by
  simp [mkEuclid3]

@[simp]
theorem mkEuclid3_one (x y z : ℝ) : mkEuclid3 x y z 1 = y := by
  simp [mkEuclid3]

@[simp]
theorem mkEuclid3_two (x y z : ℝ) : mkEuclid3 x y z 2 = z := by
  simp [mkEuclid3]

/-- Coordinate extensionality in `Euclid3`. -/
theorem euclid3_ext {u v : Euclid3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Coordinate evaluation of a finite sum in `Euclid3`. -/
theorem euclid3_sum_apply {α : Type*} (s : Finset α) (f : α → Euclid3) (i : Fin 3) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PiLp.zero_apply]
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- The nonempty downward closure of a finite collection of simplices in `E`. -/
def simplexDownClosure {E : Type*} (tets : Finset (Finset E)) : Set (Finset E) :=
  {s | s.Nonempty ∧ ∃ T ∈ tets, s ⊆ T}

@[simp]
theorem mem_simplexDownClosure {E : Type*} {tets : Finset (Finset E)} {s : Finset E} :
    s ∈ simplexDownClosure tets ↔ s.Nonempty ∧ ∃ T ∈ tets, s ⊆ T :=
  Iff.rfl

theorem isRelLowerSet_simplexDownClosure {E : Type*} (tets : Finset (Finset E)) :
    IsRelLowerSet (simplexDownClosure tets) Finset.Nonempty := by
  intro s ⟨hsne, T, hT, hsT⟩
  refine ⟨hsne, ?_⟩
  intro t hts htne
  exact ⟨htne, T, hT, hts.trans hsT⟩

/-- Construct a `Geometry.SimplicialComplex 𝕜 E` from a finite set of simplices whose vertices
are affinely independent and whose subfaces intersect properly. -/
def simplicialComplexOfTets {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E] (tets : Finset (Finset E))
    (hindep : ∀ T ∈ tets, AffineIndependent 𝕜 ((↑) : ↥(T : Set E) → E))
    (hinter : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
        convexHull 𝕜 ((s ∩ t : Finset E) : Set E)) :
    Geometry.SimplicialComplex 𝕜 E where
  faces := simplexDownClosure tets
  isRelLowerSet_faces := isRelLowerSet_simplexDownClosure tets
  indep := by
    intro s ⟨_, T, hT, hsT⟩
    exact (hindep T hT).comp_embedding
      ⟨Set.inclusion (Finset.coe_subset.mpr hsT), Set.inclusion_injective _⟩
  inter_subset_convexHull := by
    intro s t ⟨_, T₁, hT₁, hsT₁⟩ ⟨_, T₂, hT₂, htT₂⟩
    simpa only [Finset.coe_inter] using hinter T₁ hT₁ T₂ hT₂ s hsT₁ t htT₂

@[simp]
theorem simplicialComplexOfTets_faces {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E] (tets : Finset (Finset E))
    (hindep : ∀ T ∈ tets, AffineIndependent 𝕜 ((↑) : ↥(T : Set E) → E))
    (hinter : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
        convexHull 𝕜 ((s ∩ t : Finset E) : Set E)) :
    (simplicialComplexOfTets tets hindep hinter).faces = simplexDownClosure tets := by
  simp [simplicialComplexOfTets]

/-- The underlying geometric space of `simplicialComplexOfTets` equals the union of the convex
hulls of its generating simplices. -/
theorem simplicialComplexOfTets_space {𝕜 E : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E] (tets : Finset (Finset E))
    (hindep : ∀ T ∈ tets, AffineIndependent 𝕜 ((↑) : ↥(T : Set E) → E))
    (hinter : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
        convexHull 𝕜 ((s ∩ t : Finset E) : Set E)) :
    (simplicialComplexOfTets tets hindep hinter).space =
      ⋃ T ∈ tets, convexHull 𝕜 (T : Set E) := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, simplicialComplexOfTets_faces,
    mem_simplexDownClosure, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨_, T, hT, hsT⟩, hxs⟩
    exact ⟨T, hT, convexHull_mono (Finset.coe_subset.mpr hsT) hxs⟩
  · rintro ⟨T, hT, hxT⟩
    have hne : T.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := 𝕜)]
      exact ⟨x, hxT⟩
    exact ⟨T, ⟨hne, T, hT, Finset.Subset.rfl⟩, hxT⟩

/-- Construct a `Geometry.SimplicialComplex 𝕜 E` from combinatorially indexed simplices via an
injective geometric embedding `f : V → E`. -/
noncomputable def simplicialComplexOfEmbeddedTets {𝕜 E V : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E] [DecidableEq V]
    (f : V → E) (hf : Function.Injective f) (tets : Finset (Finset V))
    (hindep : ∀ T ∈ tets, AffineIndependent 𝕜 ((↑) : ↥(T.image f : Set E) → E))
    (hinter : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull 𝕜 (f '' (s : Set V)) ∩ convexHull 𝕜 (f '' (t : Set V)) ⊆
        convexHull 𝕜 (f '' ((s ∩ t : Finset V) : Set V))) :
    Geometry.SimplicialComplex 𝕜 E :=
  simplicialComplexOfTets (tets.image (fun T ↦ T.image f))
    (by
      intro T' hT'
      rcases Finset.mem_image.mp hT' with ⟨T, hT, rfl⟩
      exact hindep T hT)
    (by
      intro T₁' hT₁' T₂' hT₂' s' hs' t' ht'
      rcases Finset.mem_image.mp hT₁' with ⟨T₁, hT₁, rfl⟩
      rcases Finset.mem_image.mp hT₂' with ⟨T₂, hT₂, rfl⟩
      let s := T₁.filter (fun v ↦ f v ∈ s')
      let t := T₂.filter (fun v ↦ f v ∈ t')
      have hs : s ⊆ T₁ := Finset.filter_subset _ _
      have ht : t ⊆ T₂ := Finset.filter_subset _ _
      have hs_img : s.image f = s' := by
        ext y
        simp only [s, Finset.mem_image, Finset.mem_filter]
        refine ⟨by rintro ⟨v, ⟨_, hfv⟩, rfl⟩; exact hfv, fun hy ↦ ?_⟩
        rcases Finset.mem_image.mp (hs' hy) with ⟨v, hv, rfl⟩
        exact ⟨v, ⟨hv, hy⟩, rfl⟩
      have ht_img : t.image f = t' := by
        ext y
        simp only [t, Finset.mem_image, Finset.mem_filter]
        refine ⟨by rintro ⟨v, ⟨_, hfv⟩, rfl⟩; exact hfv, fun hy ↦ ?_⟩
        rcases Finset.mem_image.mp (ht' hy) with ⟨v, hv, rfl⟩
        exact ⟨v, ⟨hv, hy⟩, rfl⟩
      have hst_img : (s ∩ t).image f = s' ∩ t' := by
        rw [Finset.image_inter _ _ hf, hs_img, ht_img]
      have hsub := hinter T₁ hT₁ T₂ hT₂ s hs t ht
      simpa only [← Finset.coe_image, hs_img, ht_img, hst_img] using hsub)

/-- The underlying space of `simplicialComplexOfEmbeddedTets` is the union of the convex hulls of
the embedded simplices. -/
theorem simplicialComplexOfEmbeddedTets_space {𝕜 E V : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E] [DecidableEq V]
    (f : V → E) (hf : Function.Injective f) (tets : Finset (Finset V))
    (hindep : ∀ T ∈ tets, AffineIndependent 𝕜 ((↑) : ↥(T.image f : Set E) → E))
    (hinter : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull 𝕜 (f '' (s : Set V)) ∩ convexHull 𝕜 (f '' (t : Set V)) ⊆
        convexHull 𝕜 (f '' ((s ∩ t : Finset V) : Set V))) :
    (simplicialComplexOfEmbeddedTets f hf tets hindep hinter).space =
      ⋃ T ∈ tets, convexHull 𝕜 (f '' (T : Set V)) := by
  rw [simplicialComplexOfEmbeddedTets, simplicialComplexOfTets_space]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and,
    Finset.coe_image]

/-- Transport any `Geometry.SimplicialComplex 𝕜 E` along an affine equivalence
`A : E ≃ᵃ[𝕜] E`. -/
noncomputable def simplicialComplexMapAffine {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (A : E ≃ᵃ[𝕜] E)
    (K : Geometry.SimplicialComplex 𝕜 E) : Geometry.SimplicialComplex 𝕜 E where
  faces := {s' | ∃ s ∈ K.faces, s.map A.toEquiv.toEmbedding = s'}
  isRelLowerSet_faces := by
    classical
    rintro s' ⟨s, hs, rfl⟩
    refine ⟨?_, fun t' hts' htne' ↦ ?_⟩
    · rcases (K.isRelLowerSet_faces hs).1 with ⟨x, hx⟩
      exact ⟨A x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    · refine ⟨s.filter (fun x ↦ A x ∈ t'), ?_, ?_⟩
      · have hne : (s.filter (fun x ↦ A x ∈ t')).Nonempty := by
          rcases htne' with ⟨y, hy⟩
          rcases Finset.mem_map.mp (hts' hy) with ⟨x, hx, rfl⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩⟩
        exact K.down_closed hs (Finset.filter_subset _ _) hne
      · ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv,
          Finset.mem_filter]
        refine ⟨by rintro ⟨x, ⟨_, hAx⟩, rfl⟩; exact hAx, fun hy ↦ ?_⟩
        rcases Finset.mem_map.mp (hts' hy) with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
  indep := by
    rintro s' ⟨s, hs, rfl⟩
    have hind : AffineIndependent 𝕜 ((↑) : ↥(A '' (s : Set E)) → E) :=
      (A.affineIndependent_set_of_eq_iff (s := (s : Set E))).mpr (K.indep hs)
    let emb : ↥((s.map A.toEquiv.toEmbedding : Finset E) : Set E) ↪
        ↥(A '' (s : Set E)) :=
      ⟨fun x ↦ ⟨x.1, by
          have hx := x.2
          simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
            AffineEquiv.coe_toEquiv] at hx
          exact hx⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    exact hind.comp_embedding emb
  inter_subset_convexHull := by
    classical
    rintro s' t' ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x ⟨hxs, hxt⟩
    have hs_hull : convexHull 𝕜 ((s.map A.toEquiv.toEmbedding : Finset E) : Set E) =
        A '' convexHull 𝕜 (s : Set E) := by
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
      simpa [AffineEquiv.coe_toAffineMap] using
        (A.toAffineMap.image_convexHull (s : Set E)).symm
    have ht_hull : convexHull 𝕜 ((t.map A.toEquiv.toEmbedding : Finset E) : Set E) =
        A '' convexHull 𝕜 (t : Set E) := by
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
      simpa [AffineEquiv.coe_toAffineMap] using
        (A.toAffineMap.image_convexHull (t : Set E)).symm
    rw [hs_hull] at hxs
    rw [ht_hull] at hxt
    rcases hxs with ⟨u₁, hu₁, rfl⟩
    rcases hxt with ⟨u₂, hu₂, hu_eq⟩
    have hu_same : u₂ = u₁ := A.injective hu_eq
    rw [hu_same] at hu₂
    have hinter : u₁ ∈ convexHull 𝕜 ((s ∩ t : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hu₁, hu₂⟩
    have hst_img :
        ((s.map A.toEquiv.toEmbedding ∩ t.map A.toEquiv.toEmbedding : Finset E) :
          Set E) = A '' ((s ∩ t : Finset E) : Set E) := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding,
        AffineEquiv.coe_toEquiv, Set.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        exact ⟨a, ⟨ha, (A.injective hba) ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    rw [← Finset.coe_inter, hst_img]
    have hmem :
        ⇑A.toAffineMap u₁ ∈
          convexHull 𝕜 (⇑A.toAffineMap '' ((s ∩ t : Finset E) : Set E)) := by
      rw [← A.toAffineMap.image_convexHull]
      exact ⟨u₁, hinter, rfl⟩
    simpa only [AffineEquiv.coe_toAffineMap] using hmem

@[simp]
theorem mem_simplicialComplexMapAffine_faces {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (A : E ≃ᵃ[𝕜] E)
    (K : Geometry.SimplicialComplex 𝕜 E) {s' : Finset E} :
    s' ∈ (simplicialComplexMapAffine A K).faces ↔
      ∃ s ∈ K.faces, s.map A.toEquiv.toEmbedding = s' :=
  Iff.rfl

/-- Transporting a `Geometry.SimplicialComplex 𝕜 E` along `A : E ≃ᵃ[𝕜] E` transforms its
underlying geometric space by `A '' K.space`. -/
@[simp]
theorem simplicialComplexMapAffine_space {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (A : E ≃ᵃ[𝕜] E)
    (K : Geometry.SimplicialComplex 𝕜 E) :
    (simplicialComplexMapAffine A K).space = A '' K.space := by
  ext y
  simp only [Geometry.SimplicialComplex.mem_space_iff, mem_simplicialComplexMapAffine_faces,
    Set.mem_image]
  constructor
  · rintro ⟨s', ⟨s, hs, rfl⟩, hys⟩
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv] at hys
    have hys' : y ∈ convexHull 𝕜 (⇑A.toAffineMap '' (s : Set E)) := by
      simpa only [AffineEquiv.coe_toAffineMap] using hys
    rw [← A.toAffineMap.image_convexHull] at hys'
    rcases hys' with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
    refine ⟨s.map A.toEquiv.toEmbedding, ⟨s, hs, rfl⟩, ?_⟩
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
    have hmem : ⇑A.toAffineMap x ∈ convexHull 𝕜 (⇑A.toAffineMap '' (s : Set E)) := by
      rw [← A.toAffineMap.image_convexHull]
      exact ⟨x, hx, rfl⟩
    simpa only [AffineEquiv.coe_toAffineMap] using hmem

/-! ### 2. Binary Face-Cut Orientations (`CutOrientation`) -/

/-- Orientation of a diagonal face cut across an extruded quadrilateral face: rising (`rising`) or
falling (`falling`) when traversing the face in counterclockwise order. -/
inductive CutOrientation : Type
  | rising : CutOrientation
  | falling : CutOrientation
  deriving DecidableEq, Repr

instance : Fintype CutOrientation where
  elems := {.rising, .falling}
  complete := by
    intro o
    cases o <;> decide

@[simp]
theorem card_cutOrientation : Fintype.card CutOrientation = 2 := rfl

/-- Opposite diagonal orientation swapping rising (`rising`) and falling (`falling`). -/
@[expose] def CutOrientation.flip : CutOrientation → CutOrientation
  | .rising => .falling
  | .falling => .rising

@[simp]
theorem CutOrientation.flip_rising : CutOrientation.rising.flip = .falling := rfl

@[simp]
theorem CutOrientation.flip_falling : CutOrientation.falling.flip = .rising := rfl

@[simp]
theorem CutOrientation.flip_flip (o : CutOrientation) : o.flip.flip = o := by
  cases o <;> rfl

@[simp]
theorem CutOrientation.flip_ne_self (o : CutOrientation) : o.flip ≠ o := by
  cases o <;> decide

@[simp]
theorem CutOrientation.self_ne_flip (o : CutOrientation) : o ≠ o.flip := by
  cases o <;> decide

theorem CutOrientation.eq_flip_iff {o₁ o₂ : CutOrientation} :
    o₁ = o₂.flip ↔ o₁ ≠ o₂ := by
  cases o₁ <;> cases o₂ <;> decide

/-! ### 3. Triangular Prism Geometry and Combinatorics -/

/-- A vertex of a triangular prism: `(i, false)` is bottom base vertex $a_i$ and `(i, true)` is
top base vertex $b_i$ in counterclockwise cyclic order $i \in \mathrm{Fin}\, 3$. -/
abbrev PrismVertex : Type := Fin 3 × Bool

theorem card_prismVertex : Fintype.card PrismVertex = 6 := by decide

/-- Two-dimensional base coordinates of the reference right-triangle prism base in
$\mathbb{R}^2$. -/
@[expose] def prismBase2D (i : Fin 3) : ℝ × ℝ :=
  match i with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)

@[simp]
theorem prismBase2D_zero : prismBase2D 0 = (0, 0) := rfl

@[simp]
theorem prismBase2D_one : prismBase2D 1 = (1, 0) := rfl

@[simp]
theorem prismBase2D_two : prismBase2D 2 = (1, 1) := rfl

/-- Geometric embedding of the 6 prism vertices into $\mathbb{R}^3$. -/
def prismEmbed (v : PrismVertex) : Euclid3 :=
  mkEuclid3 (prismBase2D v.1).1 (prismBase2D v.1).2 (if v.2 then 1 else 0)

@[simp]
theorem prismEmbed_zero (v : PrismVertex) :
    prismEmbed v 0 = (prismBase2D v.1).1 := by
  simp [prismEmbed]

@[simp]
theorem prismEmbed_one (v : PrismVertex) :
    prismEmbed v 1 = (prismBase2D v.1).2 := by
  simp [prismEmbed]

@[simp]
theorem prismEmbed_two (v : PrismVertex) :
    prismEmbed v 2 = if v.2 then 1 else 0 := by
  simp [prismEmbed]

theorem prismEmbed_injective : Function.Injective prismEmbed := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have h0 := congrArg (fun x : Euclid3 ↦ x 0) h
  have h1 := congrArg (fun x : Euclid3 ↦ x 1) h
  have h2 := congrArg (fun x : Euclid3 ↦ x 2) h
  simp only [prismEmbed_zero, prismEmbed_one, prismEmbed_two] at h0 h1 h2
  have hi : i₁ = i₂ := by
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [prismBase2D]
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;>
      first | rfl | norm_num at h2
  exact Prod.ext hi hb

/-- The reference solid triangular prism
$\{(x_0, x_1, x_2) \in \mathbb{R}^3 \mid 0 \le x_1 \le x_0 \le 1 \text{ and } 0 \le x_2 \le 1\}$. -/
def unitPrismSet : Set Euclid3 :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

@[simp]
theorem mem_unitPrismSet {x : Euclid3} :
    x ∈ unitPrismSet ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 :=
  Iff.rfl

theorem prismEmbed_mem_unitPrismSet (v : PrismVertex) : prismEmbed v ∈ unitPrismSet := by
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [unitPrismSet, prismBase2D]

theorem convex_unitPrismSet : Convex ℝ unitPrismSet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_unitPrismSet] at hx hy ⊢
  rcases hx with ⟨hx1, hx10, hx0, hx2, hx21⟩
  rcases hy with ⟨hy1, hy10, hy0, hy2, hy21⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith, ?_⟩
  · calc a * x 0 + b * y 0 ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith
  · calc a * x 2 + b * y 2 ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith

/-- The bottom (`b = false`) or top (`b = true`) triangular base of the prism. -/
@[expose] def prismTriBase (b : Bool) : Finset PrismVertex :=
  {(0, b), (1, b), (2, b)}

@[simp]
theorem card_prismTriBase (b : Bool) : (prismTriBase b).card = 3 := by
  cases b <;> decide

/-- The $i$-th extruded quadrilateral face of the prism ($i \in \mathrm{Fin}\, 3$). -/
@[expose] def prismQuadFace (i : Fin 3) : Finset PrismVertex :=
  {(i, false), (i + 1, false), (i + 1, true), (i, true)}

@[simp]
theorem card_prismQuadFace (i : Fin 3) : (prismQuadFace i).card = 4 := by
  fin_cases i <;> decide

/-- The 9 original (unsplit) edges of the triangular prism: 3 bottom base edges, 3 top base edges,
and 3 vertical edges. -/
@[expose] def prismOrigEdges : Finset (Finset PrismVertex) :=
  Finset.univ.biUnion fun i : Fin 3 ↦
    {{(i, false), (i + 1, false)}, {(i, true), (i + 1, true)}, {(i, false), (i, true)}}

@[simp]
theorem card_prismOrigEdges : prismOrigEdges.card = 9 := by decide

/-- The exterior diagonal face cut on quadrilateral face $i$ of the prism:
- `rising`: connects bottom-left vertex `(i, false)` to top-right vertex `(i + 1, true)`,
- `falling`: connects top-left vertex `(i, true)` to bottom-right vertex `(i + 1, false)`. -/
@[expose] def prismFaceCut (i : Fin 3) (o : CutOrientation) : Finset PrismVertex :=
  match o with
  | .rising => {(i, false), (i + 1, true)}
  | .falling => {(i, true), (i + 1, false)}

@[simp]
theorem card_prismFaceCut (i : Fin 3) (o : CutOrientation) :
    (prismFaceCut i o).card = 2 := by
  fin_cases i <;> cases o <;> decide

theorem prismFaceCut_subset_quadFace (i : Fin 3) (o : CutOrientation) :
    prismFaceCut i o ⊆ prismQuadFace i := by
  fin_cases i <;> cases o <;> decide

theorem prismFaceCut_notMem_origEdges (i : Fin 3) (o : CutOrientation) :
    prismFaceCut i o ∉ prismOrigEdges := by
  fin_cases i <;> cases o <;> decide

/-- An assignment of rising or falling cut orientations to each of the 3 quadrilateral faces of
a triangular prism. -/
abbrev PrismCutConfig : Type := Fin 3 → CutOrientation

theorem card_prismCutConfig : Fintype.card PrismCutConfig = 8 := by decide

/-- The 3 exterior diagonal face cuts specified by a prism cut configuration `c`. -/
@[expose] def prismConfigCuts (c : PrismCutConfig) : Finset (Finset PrismVertex) :=
  Finset.univ.image (fun i : Fin 3 ↦ prismFaceCut i (c i))

@[simp]
theorem card_prismConfigCuts (c : PrismCutConfig) : (prismConfigCuts c).card = 3 := by
  revert c
  decide

/-- The 12 allowed edges of a triangulated prism under configuration `c`: the 9 original prism
edges together with the 3 chosen exterior face cuts. -/
@[expose] def prismAllowedEdges (c : PrismCutConfig) : Finset (Finset PrismVertex) :=
  prismOrigEdges ∪ prismConfigCuts c

@[simp]
theorem card_prismAllowedEdges (c : PrismCutConfig) : (prismAllowedEdges c).card = 12 := by
  revert c
  decide

/-- The 2 boundary triangles formed on quadrilateral face $i$ when split by `prismFaceCut i o`. -/
@[expose] def prismQuadTriangles (i : Fin 3) (o : CutOrientation) : Finset (Finset PrismVertex) :=
  match o with
  | .rising =>
      {{(i, false), (i + 1, false), (i + 1, true)},
       {(i, false), (i + 1, true), (i, true)}}
  | .falling =>
      {{(i, false), (i + 1, false), (i, true)},
       {(i + 1, false), (i + 1, true), (i, true)}}

@[simp]
theorem card_prismQuadTriangles (i : Fin 3) (o : CutOrientation) :
    (prismQuadTriangles i o).card = 2 := by
  fin_cases i <;> cases o <;> decide

/-- The 8 boundary triangles of the triangular prism under configuration `c` (2 triangular bases +
6 triangles across the 3 split quadrilateral faces). -/
@[expose] def prismBoundaryTriangles (c : PrismCutConfig) : Finset (Finset PrismVertex) :=
  {prismTriBase false, prismTriBase true} ∪
    Finset.univ.biUnion (fun i : Fin 3 ↦ prismQuadTriangles i (c i))

@[simp]
theorem card_prismBoundaryTriangles (c : PrismCutConfig) :
    (prismBoundaryTriangles c).card = 8 := by
  revert c
  decide

/-- At least two exterior face cuts of the prism meet at a common prism vertex. -/
@[expose] def prismCutsMeetAtVertex (c : PrismCutConfig) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ (prismFaceCut i (c i) ∩ prismFaceCut j (c j)).Nonempty

instance (c : PrismCutConfig) : Decidable (prismCutsMeetAtVertex c) :=
  inferInstanceAs
    (Decidable (∃ i j : Fin 3, i ≠ j ∧ (prismFaceCut i (c i) ∩ prismFaceCut j (c j)).Nonempty))

/-- The all-rising prism face-cut configuration. -/
@[expose] def prismConfigRRR : PrismCutConfig := fun _ ↦ .rising

/-- The all-falling prism face-cut configuration. -/
@[expose] def prismConfigFFF : PrismCutConfig := fun _ ↦ .falling

/-- A prism face-cut configuration is degenerate if all three quadrilateral faces are cut with the
same orientation (all rising or all falling). -/
@[expose] def IsDegeneratePrismConfig (c : PrismCutConfig) : Prop :=
  c = prismConfigRRR ∨ c = prismConfigFFF

instance (c : PrismCutConfig) : Decidable (IsDegeneratePrismConfig c) :=
  inferInstanceAs (Decidable (_ ∨ _))

@[simp]
theorem isDegeneratePrismConfig_iff (c : PrismCutConfig) :
    IsDegeneratePrismConfig c ↔ c = prismConfigRRR ∨ c = prismConfigFFF :=
  Iff.rfl

/-- Any vertex-preserving tetrahedral decomposition of the reference triangular prism conforming to
the exterior face-cut configuration `c` (without Steiner vertices). -/
structure PrismTetDecomposition (c : PrismCutConfig) where
  /-- The finite collection of tetrahedra, each represented as a 4-element subset of
  `PrismVertex`. -/
  tets : Finset (Finset PrismVertex)
  /-- Every member of `tets` has 4 vertices. -/
  card_eq_four : ∀ T ∈ tets, T.card = 4
  /-- Every 2-element edge of every tetrahedron is an original prism edge or a chosen face cut. -/
  edges_allowed : ∀ T ∈ tets, ∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges c
  /-- Every boundary triangle of the split prism is a face of at least one tetrahedron. -/
  boundary_covered : ∀ B ∈ prismBoundaryTriangles c, ∃ T ∈ tets, B ⊆ T
  /-- The 4 embedded vertices of each tetrahedron are affinely independent in $\mathbb{R}^3$. -/
  affineIndependent :
    ∀ T ∈ tets, AffineIndependent ℝ ((↑) : ↥(T.image prismEmbed : Set Euclid3) → Euclid3)
  /-- Any two faces of the tetrahedra intersect in the convex hull of their common vertices. -/
  inter_convexHull :
    ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull ℝ (prismEmbed '' (s : Set PrismVertex)) ∩
        convexHull ℝ (prismEmbed '' (t : Set PrismVertex)) ⊆
        convexHull ℝ (prismEmbed '' ((s ∩ t : Finset PrismVertex) : Set PrismVertex))
  /-- The union of the convex hulls of the tetrahedra equals the solid prism `unitPrismSet`. -/
  union_convexHull :
    (⋃ T ∈ tets, convexHull ℝ (prismEmbed '' (T : Set PrismVertex))) = unitPrismSet

/-- A canonical 3-tetrahedron decomposition of the reference triangular prism conforming to
exterior face-cut configuration `c`. -/
structure PrismThreeTetDecomposition (c : PrismCutConfig) extends PrismTetDecomposition c where
  /-- The prism is partitioned into 3 tetrahedra. -/
  card_tets : tets.card = 3

/-- The geometric simplicial complex in $\mathbb{R}^3$ associated with a `PrismTetDecomposition`. -/
noncomputable def PrismTetDecomposition.toSimplicialComplex {c : PrismCutConfig}
    (D : PrismTetDecomposition c) : Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexOfEmbeddedTets prismEmbed prismEmbed_injective D.tets
    D.affineIndependent D.inter_convexHull

/-- The underlying space of the simplicial complex of a `PrismTetDecomposition` is
`unitPrismSet`. -/
@[simp]
theorem PrismTetDecomposition.toSimplicialComplex_space {c : PrismCutConfig}
    (D : PrismTetDecomposition c) :
    D.toSimplicialComplex.space = unitPrismSet := by
  rw [PrismTetDecomposition.toSimplicialComplex, simplicialComplexOfEmbeddedTets_space,
    D.union_convexHull]

/-- Lift a `PrismTetDecomposition c` along any affine equivalence `A : Euclid3 ≃ᵃ[ℝ] Euclid3`
to triangulate an arbitrary non-degenerate affine triangular prism `A '' unitPrismSet`. -/
noncomputable def PrismTetDecomposition.toAffineSimplicialComplex {c : PrismCutConfig}
    (D : PrismTetDecomposition c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexMapAffine A D.toSimplicialComplex

/-- The geometric space of `(D.toAffineSimplicialComplex A)` equals `A '' unitPrismSet`. -/
@[simp]
theorem PrismTetDecomposition.toAffineSimplicialComplex_space {c : PrismCutConfig}
    (D : PrismTetDecomposition c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    (D.toAffineSimplicialComplex A).space = A '' unitPrismSet := by
  rw [PrismTetDecomposition.toAffineSimplicialComplex, simplicialComplexMapAffine_space,
    D.toSimplicialComplex_space]

theorem PrismThreeTetDecomposition.toSimplicialComplex_space {c : PrismCutConfig}
    (D : PrismThreeTetDecomposition c) :
    D.toPrismTetDecomposition.toSimplicialComplex.space = unitPrismSet :=
  D.toPrismTetDecomposition.toSimplicialComplex_space

/-- Non-vacuity witness for cut orientations, prism configurations, and prism vertex embeddings. -/
theorem cutOrientation_prism_witness :
    CutOrientation.rising.flip = CutOrientation.falling ∧
    prismCutsMeetAtVertex ![.rising, .falling, .rising] ∧
    ¬ prismCutsMeetAtVertex prismConfigRRR ∧
    prismEmbed (0, false) ∈ unitPrismSet ∧
    prismEmbed (2, true) ∈ unitPrismSet ∧
    prismEmbed (0, false) ≠ prismEmbed (2, true) := by
  refine ⟨rfl, by decide, by decide,
    prismEmbed_mem_unitPrismSet (0, false),
    prismEmbed_mem_unitPrismSet (2, true), ?_⟩
  intro h
  exact absurd (prismEmbed_injective h) (by decide)

end Fintype
