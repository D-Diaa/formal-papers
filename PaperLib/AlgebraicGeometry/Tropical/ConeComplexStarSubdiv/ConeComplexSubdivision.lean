module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
import PaperLib.AlgebraicGeometry.Toric.SupportFunction.HyperplaneArrangement
import PaperLib.Geometry.Toric.WeilDivisor
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.FiniteGeneration
import TauCeti.Geometry.Toric.Algebraic.Examples.AffinePlane.Basic
import TauCeti.Geometry.Toric.Algebraic.Examples.AffineRay
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Geometry.Toric.Algebraic.RationalFunctional
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import TauCeti.Geometry.Toric.Algebraic.Regular

/-!
# Rational Cone Complexes, Star Subdivisions, and Common Refinements

This module develops polyhedral-combinatorial foundations for logarithmic Chow rings and tropical
moduli spaces in `AlgebraicGeometry.LogChowDoubleRamif`:
1. `RationalConeComplex`, `RationalConeComplexHom`, `realization`, `ofFan`, `ofSimplicialDiagram`.
2. `starSubdivision_strictRefinement_unimodularStep`: unimodular star subdivision strict refinement.
3. `barycentricSimplicialDiagram_noSelfGluing` and regular `barycentricCone`.
4. `isFaceOf_inf_exists_isFaceOf`, `isToricCone_inf`, `commonRefinementFan`, `ComplexSubdivision`,
   and `subdivisionPoset_filteredCommonRefinement`.
5. `tropicalCurveCellCone`, Hausdorff `tropicalCurveCellQuotient`, and concrete witnesses.
-/

public section

namespace AlgebraicGeometry.LogChowDoubleRamif

open CategoryTheory Set Topology
open scoped BigOperators NNReal
open TauCeti.Toric

universe u v w u' v' w'

/-! ### 1. Integral / Rational Cone Complexes, Realizations, and Canonical Embeddings -/

section RationalConeComplexCore
/-- An integral / rational strictly convex polyhedral cone complex indexed by a category `J`,
carrying integral lattices `lattice j →+ realSpace j`, strictly convex rational cones `cone j`,
and saturated injective face embeddings compatible with composition. -/
structure RationalConeComplex (J : Type u) [Category.{v} J] where
  /-- Integral lattice at cell `j`. -/
  lattice : J → Type w
  [instAddCommGroupLat : ∀ j, AddCommGroup (lattice j)]
  /-- Real ambient space at cell `j`. -/
  realSpace : J → Type w
  [instAddCommGroupReal : ∀ j, AddCommGroup (realSpace j)]
  [instModuleReal : ∀ j, Module ℝ (realSpace j)]
  /-- Integral inclusion into `realSpace j`. -/
  latMap : ∀ j, lattice j →+ realSpace j
  isIntegral : ∀ j, IsIntegralLattice (latMap j)
  /-- Strictly convex rational cone at cell `j`. -/
  cone : ∀ j, PointedCone ℝ (realSpace j)
  isToricCone : ∀ j, IsToricCone (latMap j) (cone j)
  /-- Lattice face embedding induced by a morphism. -/
  faceLatMap : ∀ {j k : J}, (j ⟶ k) → (lattice j →+ lattice k)
  /-- Real linear face embedding induced by a morphism. -/
  faceRealMap : ∀ {j k : J}, (j ⟶ k) → (realSpace j →ₗ[ℝ] realSpace k)
  face_comm : ∀ {j k : J} (f : j ⟶ k) (n : lattice j),
    faceRealMap f (latMap j n) = latMap k (faceLatMap f n)
  faceLatMap_id : ∀ j : J, faceLatMap (𝟙 j) = AddMonoidHom.id (lattice j)
  faceRealMap_id : ∀ j : J, faceRealMap (𝟙 j) = LinearMap.id
  faceLatMap_comp : ∀ {j k l : J} (f : j ⟶ k) (g : k ⟶ l),
    faceLatMap (f ≫ g) = (faceLatMap g).comp (faceLatMap f)
  faceRealMap_comp : ∀ {j k l : J} (f : j ⟶ k) (g : k ⟶ l),
    faceRealMap (f ≫ g) = (faceRealMap g).comp (faceRealMap f)
  faceRealMap_injective : ∀ {j k : J} (f : j ⟶ k), Function.Injective (faceRealMap f)
  faceLatMap_injective : ∀ {j k : J} (f : j ⟶ k), Function.Injective (faceLatMap f)
  face_isFaceOf : ∀ {j k : J} (f : j ⟶ k),
    (PointedCone.map (faceRealMap f) (cone j)).IsFaceOf (cone k)
  face_latPullback : ∀ {j k : J} (f : j ⟶ k) (n : lattice k),
    latMap k n ∈ PointedCone.map (faceRealMap f) (cone j) →
    ∃ m : lattice j, faceLatMap f m = n

attribute [instance] RationalConeComplex.instAddCommGroupLat
  RationalConeComplex.instAddCommGroupReal RationalConeComplex.instModuleReal

namespace RationalConeComplex

variable {J : Type u} [Category.{v} J] (K : RationalConeComplex.{u, v, w} J)

@[simp, grind =] theorem faceLatMap_id_apply (j : J) (n : K.lattice j) :
    K.faceLatMap (𝟙 j) n = n := by rw [K.faceLatMap_id]; rfl

@[simp, grind =] theorem faceRealMap_id_apply (j : J) (v : K.realSpace j) :
    K.faceRealMap (𝟙 j) v = v := by rw [K.faceRealMap_id]; rfl

@[simp, grind =] theorem faceLatMap_comp_apply {j k l : J} (f : j ⟶ k) (g : k ⟶ l)
    (n : K.lattice j) :
    K.faceLatMap (f ≫ g) n = K.faceLatMap g (K.faceLatMap f n) := by rw [K.faceLatMap_comp]; rfl

@[simp, grind =] theorem faceRealMap_comp_apply {j k l : J} (f : j ⟶ k) (g : k ⟶ l)
    (v : K.realSpace j) :
    K.faceRealMap (f ≫ g) v = K.faceRealMap g (K.faceRealMap f v) := by rw [K.faceRealMap_comp]; rfl

theorem faceRealMap_mem_cone {j k : J} (f : j ⟶ k) {v : K.realSpace j} (hv : v ∈ K.cone j) :
    K.faceRealMap f v ∈ K.cone k := (K.face_isFaceOf f).le ⟨v, hv, rfl⟩

/-- A `RationalConeComplex` is regular (unimodular) if every cell cone is regular. -/
def IsRegular : Prop := ∀ j : J, IsRegularCone (K.latMap j) (K.cone j)

theorem isRegular_iff : K.IsRegular ↔ ∀ j : J, IsRegularCone (K.latMap j) (K.cone j) := Iff.rfl

/-- A `RationalConeComplex` is simplicial if every cell cone is simplicial. -/
def IsSimplicial : Prop := ∀ j : J, (K.cone j).IsSimplicial

theorem isSimplicial_iff : K.IsSimplicial ↔ ∀ j : J, (K.cone j).IsSimplicial := Iff.rfl

theorem IsRegular.isSimplicial {K : RationalConeComplex.{u, v, w} J} (h : K.IsRegular) :
    K.IsSimplicial := fun j ↦ (h j).isSimplicial (K.isIntegral j)

/-- A cone complex has no self-gluing if parallel face morphisms coincide. -/
def HasNoSelfGluing : Prop := ∀ {j k : J} (f g : j ⟶ k), f = g ∧ K.faceRealMap f = K.faceRealMap g

theorem hasNoSelfGluing_iff : K.HasNoSelfGluing ↔ ∀ {j k : J} (f g : j ⟶ k), f = g :=
  ⟨fun h _ _ f g ↦ (h f g).1, fun h _ _ f g ↦ ⟨h f g, congrArg K.faceRealMap (h f g)⟩⟩

/-- Generating face-gluing relation on the disjoint union of cone cells. -/
@[expose] def gluingRel (p q : Σ j : J, (K.cone j : Set (K.realSpace j))) : Prop :=
  ∃ f : p.1 ⟶ q.1, K.faceRealMap f p.2.1 = q.2.1

/-- Equivalence relation generating the topological realization of `K`. -/
@[expose] def gluingSetoid : Setoid (Σ j : J, (K.cone j : Set (K.realSpace j))) :=
  Relation.EqvGen.setoid K.gluingRel

/-- Topological realization `|K|` of a `RationalConeComplex` glued along face embeddings. -/
abbrev realization : Type (max u w) := Quotient K.gluingSetoid

/-- Canonical chart inclusion `(K.cone j : Set (K.realSpace j)) → K.realization`. -/
@[expose] def realizationChart (j : J) (x : (K.cone j : Set (K.realSpace j))) : K.realization :=
  Quotient.mk K.gluingSetoid ⟨j, x⟩

theorem realizationChart_def (j : J) (x : (K.cone j : Set (K.realSpace j))) :
    K.realizationChart j x = Quotient.mk K.gluingSetoid ⟨j, x⟩ := rfl

theorem exists_realizationChart_eq (p : K.realization) :
    ∃ (j : J) (x : (K.cone j : Set (K.realSpace j))), K.realizationChart j x = p :=
  Quotient.inductionOn p fun ⟨j, x⟩ ↦ ⟨j, x, rfl⟩

@[simp] theorem realizationChart_face {j k : J} (f : j ⟶ k)
    (x : (K.cone j : Set (K.realSpace j))) :
    K.realizationChart k ⟨K.faceRealMap f x.1, K.faceRealMap_mem_cone f x.2⟩ =
      K.realizationChart j x :=
  (Quotient.sound (Relation.EqvGen.rel (r := K.gluingRel) ⟨j, x⟩ ⟨k, _⟩ ⟨f, rfl⟩)).symm

@[simp] theorem isEmpty_realization_iff : IsEmpty K.realization ↔ IsEmpty J :=
  ⟨fun h ↦ ⟨fun j ↦ h.false (K.realizationChart j ⟨0, (K.cone j).zero_mem⟩)⟩,
   fun h ↦ ⟨fun p ↦ let ⟨j, _, _⟩ := K.exists_realizationChart_eq p; h.false j⟩⟩

end RationalConeComplex

/-- A morphism of rational cone complexes `K₁ → K₂` via cell functor and lattice/real maps. -/
structure RationalConeComplexHom
    {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'} [Category.{v'} J₂]
    (K₁ : RationalConeComplex.{u, v, w} J₁) (K₂ : RationalConeComplex.{u', v', w'} J₂) where
  /-- Functor on indexing cell categories. -/
  toFunctor : J₁ ⥤ J₂
  /-- Induced lattice homomorphisms on cells. -/
  latMap : ∀ j : J₁, K₁.lattice j →+ K₂.lattice (toFunctor.obj j)
  /-- Induced real linear maps on cells. -/
  realMap : ∀ j : J₁, K₁.realSpace j →ₗ[ℝ] K₂.realSpace (toFunctor.obj j)
  map_lattice : ∀ (j : J₁) (n : K₁.lattice j),
    realMap j (K₁.latMap j n) = K₂.latMap (toFunctor.obj j) (latMap j n)
  map_cone : ∀ (j : J₁) {v : K₁.realSpace j},
    v ∈ K₁.cone j → realMap j v ∈ K₂.cone (toFunctor.obj j)
  comm_face_lat : ∀ {j k : J₁} (f : j ⟶ k) (n : K₁.lattice j),
    latMap k (K₁.faceLatMap f n) = K₂.faceLatMap (toFunctor.map f) (latMap j n)
  comm_face_real : ∀ {j k : J₁} (f : j ⟶ k) (v : K₁.realSpace j),
    realMap k (K₁.faceRealMap f v) = K₂.faceRealMap (toFunctor.map f) (realMap j v)

namespace RationalConeComplexHom

/-- Identity morphism on a `RationalConeComplex`. -/
def id {J : Type u} [Category.{v} J] (K : RationalConeComplex.{u, v, w} J) :
    RationalConeComplexHom K K where
  toFunctor := Functor.id J; latMap _ := AddMonoidHom.id _; realMap _ := LinearMap.id
  map_lattice _ _ := rfl; map_cone _ {_} hv := hv
  comm_face_lat _ _ := rfl; comm_face_real _ _ := rfl

/-- Composition of `RationalConeComplexHom`. -/
def comp {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'} [Category.{v'} J₂]
    {J₃ : Type*} [Category J₃]
    {K₁ : RationalConeComplex J₁} {K₂ : RationalConeComplex J₂} {K₃ : RationalConeComplex J₃}
    (Ψ : RationalConeComplexHom K₂ K₃) (Φ : RationalConeComplexHom K₁ K₂) :
    RationalConeComplexHom K₁ K₃ where
  toFunctor := Φ.toFunctor ⋙ Ψ.toFunctor
  latMap j := (Ψ.latMap (Φ.toFunctor.obj j)).comp (Φ.latMap j)
  realMap j := (Ψ.realMap (Φ.toFunctor.obj j)).comp (Φ.realMap j)
  map_lattice j n := by simp [Φ.map_lattice, Ψ.map_lattice]
  map_cone j {_} hv := Ψ.map_cone _ (Φ.map_cone j hv)
  comm_face_lat f n := by simp [Φ.comm_face_lat, Ψ.comm_face_lat]
  comm_face_real f v := by simp [Φ.comm_face_real, Ψ.comm_face_real]

/-- Map on topological realizations `|K₁| → |K₂|` induced by `RationalConeComplexHom`. -/
@[expose] def realizationMap {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'} [Category.{v'} J₂]
    {K₁ : RationalConeComplex J₁} {K₂ : RationalConeComplex J₂}
    (Φ : RationalConeComplexHom K₁ K₂) : K₁.realization → K₂.realization :=
  Quotient.map' (fun p ↦ ⟨Φ.toFunctor.obj p.1, ⟨Φ.realMap p.1 p.2.1, Φ.map_cone p.1 p.2.2⟩⟩)
    fun _ _ h ↦ by
      induction h with
      | rel _ _ hab =>
        obtain ⟨f, hf⟩ := hab
        exact .rel _ _ ⟨Φ.toFunctor.map f, by dsimp only; rw [← Φ.comm_face_real, hf]⟩
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

@[simp, grind =] theorem realizationMap_chart
    {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'} [Category.{v'} J₂]
    {K₁ : RationalConeComplex J₁} {K₂ : RationalConeComplex J₂}
    (Φ : RationalConeComplexHom K₁ K₂) (j : J₁) (x : (K₁.cone j : Set (K₁.realSpace j))) :
    Φ.realizationMap (K₁.realizationChart j x) =
      K₂.realizationChart (Φ.toFunctor.obj j) ⟨Φ.realMap j x.1, Φ.map_cone j x.2⟩ := rfl

@[simp, grind =] theorem realizationMap_id {J : Type u} [Category.{v} J]
    (K : RationalConeComplex J) : (RationalConeComplexHom.id K).realizationMap = _root_.id := by
  funext p; obtain ⟨j, x, rfl⟩ := K.exists_realizationChart_eq p; rfl

theorem realizationMap_comp {J₁ : Type u} [Category.{v} J₁] {J₂ : Type u'} [Category.{v'} J₂]
    {J₃ : Type*} [Category J₃]
    {K₁ : RationalConeComplex J₁} {K₂ : RationalConeComplex J₂} {K₃ : RationalConeComplex J₃}
    (Ψ : RationalConeComplexHom K₂ K₃) (Φ : RationalConeComplexHom K₁ K₂) :
    (Ψ.comp Φ).realizationMap = Ψ.realizationMap ∘ Φ.realizationMap := by
  funext p; obtain ⟨j, x, rfl⟩ := K₁.exists_realizationChart_eq p; rfl
end RationalConeComplexHom

section CanonicalEmbeddings
/-- Canonical embedding of a finite toric fan `Φ : Fan i` as a `RationalConeComplex Φ.cones`. -/
@[expose] def RationalConeComplex.ofFan {N V : Type w} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) : RationalConeComplex Φ.cones where
  lattice _ := N; realSpace _ := V; latMap _ := i; isIntegral _ := Φ.lattice
  cone σ := σ.1; isToricCone σ := Φ.isToricCone σ.2
  faceLatMap _ := AddMonoidHom.id N; faceRealMap _ := LinearMap.id
  face_comm _ _ := rfl; faceLatMap_id _ := rfl; faceRealMap_id _ := rfl
  faceLatMap_comp _ _ := rfl; faceRealMap_comp _ _ := rfl
  faceRealMap_injective _ := Function.injective_id; faceLatMap_injective _ := Function.injective_id
  face_isFaceOf {j k} f := by
    rw [PointedCone.map_id]; exact Φ.isFaceOf_of_le k.2 j.2 (CategoryTheory.leOfHom f)
  face_latPullback _ n _ := ⟨n, rfl⟩

theorem isRegular_ofFan_iff {N V : Type w} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : Fan i) : (RationalConeComplex.ofFan Φ).IsRegular ↔ Φ.IsRegular := by
  rw [RationalConeComplex.isRegular_iff, Fan.isRegular_iff]
  exact ⟨fun h σ hσ ↦ h ⟨σ, hσ⟩, fun h σ ↦ h σ.1 σ.2⟩

theorem hasNoSelfGluing_ofFan {N V : Type w} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : Fan i) : (RationalConeComplex.ofFan Φ).HasNoSelfGluing :=
  (RationalConeComplex.hasNoSelfGluing_iff _).2 fun _ _ ↦ Subsingleton.elim _ _

/-- Morphism of `RationalConeComplex` induced by a `FanHom Ψ Φ`. -/
@[expose] noncomputable def RationalConeComplexHom.ofFanHom {N' V' N V : Type w}
    [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V'] [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i' : N' →+ V'} {i : N →+ V} {Ψ : Fan i'} {Φ : Fan i} (f : FanHom Ψ Φ) :
    RationalConeComplexHom (RationalConeComplex.ofFan Ψ) (RationalConeComplex.ofFan Φ) where
  toFunctor := ⟨fun σ ↦ ⟨f.leastCone σ.2, f.leastCone_mem σ.2⟩,
    fun {σ τ} h ↦ CategoryTheory.homOfLE (f.leastCone_mono σ.2 τ.2 (CategoryTheory.leOfHom h)),
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  latMap _ := f.latticeMap; realMap _ := f.realMap; map_lattice _ := f.map_lattice
  map_cone σ {_} hv := f.map_le_leastCone σ.2 ⟨_, hv, rfl⟩
  comm_face_lat _ _ := rfl; comm_face_real _ _ := rfl

/-- Standard integral inclusion `(E → ℤ) →+ (E → ℝ)`. -/
noncomputable def orthantRealMap (E : Type w) : (E → ℤ) →+ (E → ℝ) := (Int.castAddHom ℝ).compLeft E

/-- Nonnegative real orthant cone `ℝ≥0^E ⊆ (E → ℝ)`. -/
def realOrthantCone (E : Type w) [DecidableEq E] : PointedCone ℝ (E → ℝ) :=
  PointedCone.hull ℝ (Set.range fun e : E ↦ Pi.single e (1 : ℝ))

private lemma isIntegralLattice_orthant (E : Type w) [Finite E] :
    IsIntegralLattice (orthantRealMap E) := by
  classical
  exact isIntegralLattice_of_basis (Pi.basisFun ℤ E) (Pi.basisFun ℝ E) fun e ↦ by
    ext j; by_cases h : j = e <;> simp [orthantRealMap, h]

private lemma mem_realOrthantCone_iff {E : Type w} [Finite E] [DecidableEq E] (x : E → ℝ) :
    x ∈ realOrthantCone E ↔ ∀ e, 0 ≤ x e := by
  let _ := Fintype.ofFinite E; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hsub : (Set.range fun e : E ↦ Pi.single e (1 : ℝ)) ⊆ {y : E → ℝ | ∀ e, 0 ≤ y e} := by
      rintro _ ⟨e₀, rfl⟩ e; by_cases h : e = e₀ <;> simp [h]
    exact (Submodule.span_le.2 hsub : realOrthantCone E ≤
      { carrier := {y : E → ℝ | ∀ e, 0 ≤ y e}, zero_mem' := fun _ ↦ le_rfl
        add_mem' := fun ha hb e ↦ add_nonneg (ha e) (hb e)
        smul_mem' := fun c _ ha e ↦ mul_nonneg c.2 (ha e) }) hx
  · rw [show x = ∑ e : E, x e • Pi.single e (1 : ℝ) by
      ext e'; simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun e _ ↦
      PointedCone.smul_mem _ (hx e) (PointedCone.subset_hull ⟨e, rfl⟩)

/-- Every standard orthant cone `realOrthantCone E` is regular (unimodular). -/
theorem isRegularCone_realOrthantCone (E : Type w) [Finite E] [DecidableEq E] :
    IsRegularCone (orthantRealMap E) (realOrthantCone E) := by
  have hImg : orthantRealMap E '' ((Pi.basisFun ℤ E) '' (Set.univ : Set E)) =
      Set.range fun e : E ↦ Pi.single e (1 : ℝ) := by
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range, exists_exists_eq_and]
    constructor <;> rintro ⟨e, rfl⟩ <;> refine ⟨e, funext fun e' ↦ ?_⟩ <;>
      by_cases h : e' = e <;> simp [orthantRealMap, h]
  rw [realOrthantCone, ← hImg]
  exact isRegularCone_hull_image_basis (isIntegralLattice_orthant E) (Pi.basisFun ℤ E) Set.univ

/-- Contravariant diagram of finite decidable coordinate sets and embeddings. -/
structure SimplicialCellDiagram (J : Type u) [Category.{v} J] where
  /-- Coordinate/edge index type at cell `j`. -/
  edge : J → Type w
  [fintypeEdge : ∀ j, Fintype (edge j)]
  [decEqEdge : ∀ j, DecidableEq (edge j)]
  /-- Contravariant coordinate embedding induced by `j ⟶ k`. -/
  edgeEmbed : ∀ {j k : J}, (j ⟶ k) → (edge k ↪ edge j)
  edgeEmbed_id : ∀ j, edgeEmbed (𝟙 j) = Function.Embedding.refl (edge j)
  edgeEmbed_comp : ∀ {j k l : J} (f : j ⟶ k) (g : k ⟶ l),
    edgeEmbed (f ≫ g) = (edgeEmbed g).trans (edgeEmbed f)

attribute [instance] SimplicialCellDiagram.fintypeEdge SimplicialCellDiagram.decEqEdge

namespace SimplicialCellDiagram
variable {J : Type u} [Category.{v} J] (D : SimplicialCellDiagram.{u, v, w} J)

/-- Identity morphisms induce the identity coordinate embedding. -/
@[simp] theorem edgeEmbed_id_apply (j : J) (e : D.edge j) : D.edgeEmbed (𝟙 j) e = e := by
  rw [D.edgeEmbed_id]; rfl

/-- Composition of morphisms acts contravariantly on coordinate embeddings. -/
@[simp] theorem edgeEmbed_comp_apply {j k l : J} (f : j ⟶ k) (g : k ⟶ l) (e : D.edge l) :
    D.edgeEmbed (f ≫ g) e = D.edgeEmbed f (D.edgeEmbed g e) := by rw [D.edgeEmbed_comp]; rfl

/-- Automorphism group representation `Aut j →* Equiv.Perm (D.edge j)`. -/
@[expose] def autToPerm (j : J) : CategoryTheory.Aut j →* Equiv.Perm (D.edge j) where
  toFun g :=
    { toFun := D.edgeEmbed g.asIso.inv, invFun := D.edgeEmbed g.asIso.hom
      left_inv := fun e ↦ by rw [← D.edgeEmbed_comp_apply, g.asIso.hom_inv_id, D.edgeEmbed_id_apply]
      right_inv := fun e ↦ by
        rw [← D.edgeEmbed_comp_apply, g.asIso.inv_hom_id, D.edgeEmbed_id_apply] }
  map_one' := Equiv.ext fun x ↦ D.edgeEmbed_id_apply j x
  map_mul' g h := Equiv.ext fun x ↦ by
    change D.edgeEmbed (g * h).asIso.inv x = D.edgeEmbed g.asIso.inv (D.edgeEmbed h.asIso.inv x)
    rw [← D.edgeEmbed_comp_apply]; congr 1

/-- Evaluation of `autToPerm` via `D.edgeEmbed g.asIso.inv`. -/
@[simp, grind =] theorem autToPerm_apply (j : J) (g : CategoryTheory.Aut j) (e : D.edge j) :
    D.autToPerm j g e = D.edgeEmbed g.asIso.inv e := rfl
end SimplicialCellDiagram

private lemma extend_zero_id {E : Type w} {M : Type*} [Zero M] (f : E → M) :
    Function.extend (Function.Embedding.refl E) f (0 : E → M) = f :=
  funext fun e ↦ (Function.Embedding.refl E).injective.extend_apply f 0 e

private lemma extend_zero_comp {E₁ E₂ E₃ : Type w} {M : Type*} [Zero M]
    (ι₁ : E₁ ↪ E₂) (ι₂ : E₂ ↪ E₃) (f : E₁ → M) :
    Function.extend (ι₁.trans ι₂) f (0 : E₃ → M) =
      Function.extend ι₂ (Function.extend ι₁ f (0 : E₂ → M)) (0 : E₃ → M) := by
  ext e; by_cases h : e ∈ Set.range (ι₁.trans ι₂)
  · obtain ⟨e₁, rfl⟩ := h; change Function.extend (ι₁.trans ι₂) f 0 ((ι₁.trans ι₂) e₁) =
      Function.extend ι₂ (Function.extend ι₁ f 0) 0 (ι₂ (ι₁ e₁))
    rw [(ι₁.trans ι₂).injective.extend_apply, ι₂.injective.extend_apply, ι₁.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]; by_cases h₂ : e ∈ Set.range ι₂
    · obtain ⟨e₂, rfl⟩ := h₂; rw [ι₂.injective.extend_apply]
      exact (Function.extend_apply' f (0 : E₂ → M) e₂
        fun ⟨e₁, he₁⟩ ↦ h ⟨e₁, show (ι₁.trans ι₂) e₁ = ι₂ e₂ from congrArg ι₂ he₁⟩).symm
    · exact (Function.extend_apply' _ _ _ h₂).symm

private lemma extend_zero_apply_zero {E' E M : Type*} [Zero M] (ι : E' ↪ E) (e : E) :
    Function.extend ι (0 : E' → M) (0 : E → M) e = 0 := by
  by_cases h : e ∈ Set.range ι
  · obtain ⟨_, rfl⟩ := h; exact ι.injective.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ h

private lemma extend_zero_add {E' E M : Type*} [AddCommMonoid M] (ι : E' ↪ E)
    (f g : E' → M) (e : E) : Function.extend ι (f + g) (0 : E → M) e =
      Function.extend ι f (0 : E → M) e + Function.extend ι g (0 : E → M) e := by
  by_cases h : e ∈ Set.range ι
  · obtain ⟨_, rfl⟩ := h; simp [ι.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ h]

private lemma extend_zero_smul {E' E : Type*} (ι : E' ↪ E) (c : ℝ) (f : E' → ℝ) (e : E) :
    Function.extend ι (c • f) (0 : E → ℝ) e = c * Function.extend ι f (0 : E → ℝ) e := by
  by_cases h : e ∈ Set.range ι
  · obtain ⟨_, rfl⟩ := h; simp [ι.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ h]

private noncomputable def extendInt {E' E : Type w} (ι : E' ↪ E) : (E' → ℤ) →+ (E → ℤ) where
  toFun f := Function.extend ι f 0
  map_zero' := funext (extend_zero_apply_zero ι)
  map_add' f g := funext (extend_zero_add ι f g)

private noncomputable def extendReal {E' E : Type w} (ι : E' ↪ E) : (E' → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f := Function.extend ι f 0
  map_add' f g := funext (extend_zero_add ι f g)
  map_smul' c f := funext (extend_zero_smul ι c f)

/-- Canonical embedding of a `SimplicialCellDiagram D` as a regular `RationalConeComplex Jᵒᵖ`. -/
noncomputable def RationalConeComplex.ofSimplicialDiagram
    {J : Type u} [Category.{v} J] (D : SimplicialCellDiagram.{u, v, w} J) :
    RationalConeComplex Jᵒᵖ where
  lattice j := D.edge j.unop → ℤ; realSpace j := D.edge j.unop → ℝ
  latMap j := orthantRealMap (D.edge j.unop); isIntegral _ := isIntegralLattice_orthant _
  cone j := realOrthantCone (D.edge j.unop); isToricCone _ :=
    (isRegularCone_realOrthantCone _).toIsToricCone
  faceLatMap f := extendInt (D.edgeEmbed f.unop); faceRealMap f := extendReal (D.edgeEmbed f.unop)
  face_comm f n := funext fun e ↦ by
    dsimp [extendReal, extendInt, orthantRealMap]; by_cases h : e ∈ Set.range (D.edgeEmbed f.unop)
    · obtain ⟨e', rfl⟩ := h; change Function.extend (D.edgeEmbed f.unop) (fun a ↦ (n a : ℝ)) 0
        (D.edgeEmbed f.unop e') = ((Function.extend (D.edgeEmbed f.unop) n 0
        (D.edgeEmbed f.unop e') : ℤ) : ℝ)
      rw [(D.edgeEmbed f.unop).injective.extend_apply, (D.edgeEmbed f.unop).injective.extend_apply]
    · change Function.extend (D.edgeEmbed f.unop) (fun a ↦ (n a : ℝ)) 0 e =
        ((Function.extend (D.edgeEmbed f.unop) n 0 e : ℤ) : ℝ)
      rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; simp
  faceLatMap_id j := AddMonoidHom.ext fun n ↦ funext fun e ↦ by
    change Function.extend (D.edgeEmbed (𝟙 j.unop)) n 0 e = n e; rw [D.edgeEmbed_id, extend_zero_id]
  faceRealMap_id j := LinearMap.ext fun v ↦ funext fun e ↦ by
    change Function.extend (D.edgeEmbed (𝟙 j.unop)) v 0 e = v e; rw [D.edgeEmbed_id, extend_zero_id]
  faceLatMap_comp f g := AddMonoidHom.ext fun n ↦ funext fun e ↦ by
    change Function.extend (D.edgeEmbed (g.unop ≫ f.unop)) n 0 e =
      Function.extend (D.edgeEmbed g.unop) (Function.extend (D.edgeEmbed f.unop) n 0) 0 e
    rw [D.edgeEmbed_comp, extend_zero_comp]
  faceRealMap_comp f g := LinearMap.ext fun v ↦ funext fun e ↦ by
    change Function.extend (D.edgeEmbed (g.unop ≫ f.unop)) v 0 e =
      Function.extend (D.edgeEmbed g.unop) (Function.extend (D.edgeEmbed f.unop) v 0) 0 e
    rw [D.edgeEmbed_comp, extend_zero_comp]
  faceRealMap_injective f v₁ v₂ h := funext fun e ↦ by
    have he : Function.extend (D.edgeEmbed f.unop) v₁ 0 (D.edgeEmbed f.unop e) =
        Function.extend (D.edgeEmbed f.unop) v₂ 0 (D.edgeEmbed f.unop e) :=
      congrFun h (D.edgeEmbed f.unop e)
    rwa [(D.edgeEmbed f.unop).injective.extend_apply, (D.edgeEmbed f.unop).injective.extend_apply]
      at he
  faceLatMap_injective f n₁ n₂ h := funext fun e ↦ by
    have he : Function.extend (D.edgeEmbed f.unop) n₁ 0 (D.edgeEmbed f.unop e) =
        Function.extend (D.edgeEmbed f.unop) n₂ 0 (D.edgeEmbed f.unop e) :=
      congrFun h (D.edgeEmbed f.unop e)
    rwa [(D.edgeEmbed f.unop).injective.extend_apply, (D.edgeEmbed f.unop).injective.extend_apply]
      at he
  face_isFaceOf {j k} f := by
    have hmem : ∀ y, y ∈ PointedCone.map (extendReal (D.edgeEmbed f.unop))
        (realOrthantCone (D.edge j.unop)) ↔ y ∈ realOrthantCone (D.edge k.unop) ∧
          ∀ e, e ∉ Set.range (D.edgeEmbed f.unop) → y e = 0 := fun y ↦ by
      simp only [PointedCone.mem_map, mem_realOrthantCone_iff]; refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩; refine ⟨fun e ↦ ?_, fun e he ↦ Function.extend_apply' _ _ _ he⟩
        by_cases h : e ∈ Set.range (D.edgeEmbed f.unop)
        · obtain ⟨e', rfl⟩ := h; change (0 : ℝ) ≤ Function.extend (D.edgeEmbed f.unop) x 0
            (D.edgeEmbed f.unop e')
          rw [(D.edgeEmbed f.unop).injective.extend_apply]; exact hx e'
        · change (0 : ℝ) ≤ Function.extend (D.edgeEmbed f.unop) x 0 e
          rw [Function.extend_apply' _ _ _ h]; rfl
      · rintro ⟨hy, hz⟩; refine ⟨fun e' ↦ y (D.edgeEmbed f.unop e'), fun e' ↦ hy _,
        funext fun e ↦ ?_⟩
        change Function.extend (D.edgeEmbed f.unop) (fun e' ↦ y (D.edgeEmbed f.unop e')) 0 e = y e
        by_cases h : e ∈ Set.range (D.edgeEmbed f.unop)
        · obtain ⟨e', rfl⟩ := h; exact (D.edgeEmbed f.unop).injective.extend_apply _
            (0 : D.edge k.unop → ℝ) e'
        · rw [Function.extend_apply' _ _ _ h]; exact (hz e h).symm
    refine PointedCone.IsFaceOf.of_mem_of_add_mem_left (fun y hy ↦ (hmem y).1 hy |>.1)
      fun {x y} hx hy hxy ↦ ?_
    rw [hmem] at hxy ⊢; refine ⟨hx, fun e he ↦ ?_⟩
    have hsum : x e + y e = 0 := hxy.2 e he
    have hx0 := (mem_realOrthantCone_iff x).1 hx e; have hy0 :=
      (mem_realOrthantCone_iff y).1 hy e; linarith
  face_latPullback {j k} f n hn := by
    rw [PointedCone.mem_map] at hn; obtain ⟨x, _, hx⟩ := hn
    refine ⟨fun e' ↦ n (D.edgeEmbed f.unop e'), funext fun e ↦ ?_⟩
    change Function.extend (D.edgeEmbed f.unop) (fun e' ↦ n (D.edgeEmbed f.unop e')) 0 e = n e
    by_cases h : e ∈ Set.range (D.edgeEmbed f.unop)
    · obtain ⟨e', rfl⟩ := h; exact (D.edgeEmbed f.unop).injective.extend_apply _
        (0 : D.edge k.unop → ℤ) e'
    · have h0 : (n e : ℝ) = 0 := by
        have hxe : Function.extend (D.edgeEmbed f.unop) x 0 e = (n e : ℝ) := congrFun hx e
        rw [Function.extend_apply' _ _ _ h] at hxe; exact hxe.symm
      rw [Function.extend_apply' _ _ _ h]
      exact (Int.cast_injective (α := ℝ) (by simpa using h0)).symm

/-- `RationalConeComplex.ofSimplicialDiagram D` is always regular. -/
theorem isRegular_ofSimplicialDiagram {J : Type u} [Category.{v} J]
    (D : SimplicialCellDiagram.{u, v, w} J) :
    (RationalConeComplex.ofSimplicialDiagram D).IsRegular := fun _ ↦ isRegularCone_realOrthantCone _
end CanonicalEmbeddings
end RationalConeComplexCore

/-! ### 2. Star Subdivisions as Strict Unimodular Refinements -/

section StarSubdivisionStep
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Any cone `σ` of a regular fan `Φ` with `finrank ≥ 2` contains at least two rays of `Φ`. -/
theorem two_le_card_rays_of_two_le_finrank (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hdim : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} := by
  have hfin := finrank_span_face_eq_card_rays_of_isSimplicial
    ((Fan.isRegular_iff.1 hΦ σ hσ).isSimplicial Φ.lattice) ⟨σ, PointedCone.IsFaceOf.refl σ⟩
  change Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Nat.card (ToricRay σ) at hfin
  rw [hfin, ← Nat.card_congr (Φ.rayEquiv ⟨σ, hσ⟩)] at hdim; exact hdim

/-- Any cone `σ` of span dimension `≥ 2` is nonzero (`σ ≠ ⊥`). -/
theorem ne_bot_of_two_le_finrank {σ : PointedCone ℝ V}
    (hdim : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V))) : σ ≠ ⊥ := by
  intro hbot; subst hbot
  have hspan : Submodule.span ℝ ((⊥ : PointedCone ℝ V) : Set V) = ⊥ :=
    Submodule.span_eq_bot.2 fun _ hx ↦ hx
  rw [hspan] at hdim; simp at hdim

/-- **Unimodular star-subdivision strict-refinement step**: star-subdividing a regular fan `Φ`
along any cone `σ` of span dimension `≥ 2` yields a regular strict refinement increasing the ray
count by `1` with a new primitive barycenter ray. -/
theorem starSubdivision_strictRefinement_unimodularStep (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hdim : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    let hσ0 := ne_bot_of_two_le_finrank hdim; let Ψ := Φ.starSubdivisionAlong hΦ hσ
    Ψ.IsRegular ∧ Ψ.IsSubdivision Φ ∧ Ψ ≠ Φ ∧
      (Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone.1 ∉ Φ.cones ∧
      Nat.card Ψ.Ray = Nat.card Φ.Ray + 1 := by
  have hcard := two_le_card_rays_of_two_le_finrank Φ hΦ hσ hdim; intro hσ0 Ψ
  have hnot : (Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone.1 ∉ Φ.cones := by
    intro hmem
    let ρstar : Φ.Ray := ⟨⟨(Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone.1, hmem⟩,
      (Φ.starSubdivisionAlongRay hΦ hσ hσ0).2⟩
    have hgen : Φ.rayGenerator ρstar = Φ.barycenterVector hσ :=
      (Fan.rayGenerator_eq_of_toCone_eq (Φ := Φ) (Ψ := Ψ) rfl).trans
        (Φ.rayGenerator_starSubdivisionAlongRay hΦ hσ hσ0)
    let _ := Fan.instFintypeRayLe Φ ⟨σ, hσ⟩
    have hle : ρstar.toCone ≤ ⟨σ, hσ⟩ := fun x hx ↦ by
      have hx' : x ∈ (Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone.1 := hx
      rw [Fan.coe_toCone_starSubdivisionAlongRay] at hx'
      exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 (by
        rw [← Φ.barycenterVector_def hσ]; exact Φ.barycenterVector_mem hσ))) hx'
    have hlin : LinearIndependent ℝ
        (fun ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} ↦ i (Φ.rayGenerator ρ.1)) := by
      have hli := (Fan.isRegular_iff.1 hΦ σ hσ).linearIndependent_primitiveGenerator Φ.lattice
      have heq : (fun ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} ↦ i (Φ.rayGenerator ρ.1)) =
          (fun r : ToricRay σ ↦ i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r)) ∘
            (Φ.rayEquiv ⟨σ, hσ⟩) := funext fun ρ ↦ by
        simp only [Function.comp_apply]; rw [Fan.rayEquiv_apply, Φ.primitiveGenerator_toToricRay]
      rw [heq]; exact hli.comp _ (Φ.rayEquiv ⟨σ, hσ⟩).injective
    have hsum_eq : ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, (1 : ℝ) • i (Φ.rayGenerator ρ.1) =
        i (Φ.barycenterVector hσ) := by
      simp only [one_smul, ← map_sum]
      exact congrArg i (Φ.barycenterVector_eq_sum_rayGenerator hσ).symm
    have hsingle : ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩},
        (if ρ = ⟨ρstar, hle⟩ then (1 : ℝ) else 0) • i (Φ.rayGenerator ρ.1) =
        i (Φ.barycenterVector hσ) := by rw [Finset.sum_eq_single ⟨ρstar, hle⟩] <;> simp [hgen]
    have hcoeff := Fintype.linearIndependent_iff.1 hlin
      (fun ρ ↦ (1 : ℝ) - if ρ = ⟨ρstar, hle⟩ then 1 else 0) <| by
        simp only [sub_smul, Finset.sum_sub_distrib, hsum_eq, hsingle, sub_self]
    have hne_exists : ∃ ρ' : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, ρ' ≠ ⟨ρstar, hle⟩ := by
      by_contra hnone; push Not at hnone
      have _ : Subsingleton {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} :=
        ⟨fun a b ↦ (hnone a).trans (hnone b).symm⟩
      have hle1 : Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} ≤ 1 := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.2 inferInstance
      omega
    obtain ⟨ρ', hρ'⟩ := hne_exists; have hbad := hcoeff ρ'; simp [hρ'] at hbad
  refine ⟨Φ.isRegular_starSubdivisionAlong hΦ hσ,
    Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0, fun heq ↦ hnot (by
      have h : _ ∈ Ψ.cones := (Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone.2
      rwa [heq] at h), hnot,
    Φ.card_ray_starSubdivisionAlong_of_two_le hΦ hσ hcard⟩
end StarSubdivisionStep

/-! ### 3. Barycentric Subdivisions Eliminating Self-Gluing -/

section BarycentricSubdivision
/-- Strict ascending chain of nonempty finite coordinate subsets in `E`. -/
@[ext]
structure BarycentricFlag (E : Type w) where
  /-- Length index `len` (chain has `len + 1` subsets). -/
  len : ℕ
  /-- Strictly ascending chain of subsets in `E`. -/
  sets : Fin (len + 1) → Finset E
  nonempty_zero : (sets 0).Nonempty
  strictMono : StrictMono sets

namespace BarycentricFlag
theorem card_strictMono {E : Type w} (f : BarycentricFlag E) :
    StrictMono (fun i : Fin (f.len + 1) ↦ (f.sets i).card) :=
  fun _ _ h ↦ Finset.card_lt_card (f.strictMono h)

theorem card_injective {E : Type w} (f : BarycentricFlag E) :
    Function.Injective (fun i : Fin (f.len + 1) ↦ (f.sets i).card) :=
  f.card_strictMono.injective
end BarycentricFlag

/-- Cell index `(j, f)` of the barycentric subdivision of `D : SimplicialCellDiagram J`. -/
structure BarycentricCell {J : Type u} [Category.{v} J]
    (D : SimplicialCellDiagram.{u, v, w} J) where
  /-- Base cell object in `J`. -/
  obj : J
  /-- Ascending flag of edge indices in `D.edge obj`. -/
  flag : BarycentricFlag (D.edge obj)

/-- Morphism `(j₁, f₁) ⟶ (j₂, f₂)` in the barycentric subdivision category. -/
@[ext]
structure BarycentricCellHom {J : Type u} [Category.{v} J] {D : SimplicialCellDiagram.{u, v, w} J}
    (c₁ c₂ : BarycentricCell D) where
  /-- Underlying morphism in `J`. -/
  hom : c₁.obj ⟶ c₂.obj
  /-- Order-preserving embedding of flag indices. -/
  chainEmbed : Fin (c₂.flag.len + 1) ↪o Fin (c₁.flag.len + 1)
  map_sets : ∀ a : Fin (c₂.flag.len + 1),
    (c₂.flag.sets a).map (D.edgeEmbed hom) = c₁.flag.sets (chainEmbed a)

/-- Category structure on `BarycentricCell D` with flag-preserving morphisms. -/
instance instCategoryBarycentricCell {J : Type u} [Category.{v} J]
    (D : SimplicialCellDiagram.{u, v, w} J) : Category (BarycentricCell D) where
  Hom := BarycentricCellHom
  id c := ⟨𝟙 c.obj, RelEmbedding.refl (· ≤ ·), fun a ↦ by ext e; simp [D.edgeEmbed_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, g.chainEmbed.trans f.chainEmbed, fun a ↦ by
    rw [D.edgeEmbed_comp, ← Finset.map_map, g.map_sets, f.map_sets]; rfl⟩
  id_comp _ := BarycentricCellHom.ext (Category.id_comp _) (RelEmbedding.ext fun _ ↦ rfl)
  comp_id _ := BarycentricCellHom.ext (Category.comp_id _) (RelEmbedding.ext fun _ ↦ rfl)
  assoc _ _ _ := BarycentricCellHom.ext (Category.assoc _ _ _) (RelEmbedding.ext fun _ ↦ rfl)

/-- Barycentric subdivision `SimplicialCellDiagram` attached to `D`. -/
def barycentricSimplicialDiagram {J : Type u} [Category.{v} J]
    (D : SimplicialCellDiagram.{u, v, w} J) :
    SimplicialCellDiagram.{max u w, v, 0} (BarycentricCell D) where
  edge c := Fin (c.flag.len + 1); edgeEmbed φ := φ.chainEmbed.toEmbedding
  edgeEmbed_id _ := rfl; edgeEmbed_comp _ _ := rfl

/-- **Barycentric elimination of self-gluing**: parallel morphisms and automorphisms act
identically on barycentric rays because strict subset cardinality forbids permutations. -/
theorem barycentricSimplicialDiagram_noSelfGluing {J : Type u} [Category.{v} J]
    (D : SimplicialCellDiagram.{u, v, w} J) :
    (∀ {c₁ c₂ : BarycentricCell D} (φ₁ φ₂ : c₁ ⟶ c₂),
      (barycentricSimplicialDiagram D).edgeEmbed φ₁ =
        (barycentricSimplicialDiagram D).edgeEmbed φ₂) ∧
    (∀ (c : BarycentricCell D) (γ : CategoryTheory.Aut c),
      (barycentricSimplicialDiagram D).autToPerm c γ = 1) := by
  have hEq : ∀ {c₁ c₂ : BarycentricCell D} (φ₁ φ₂ : c₁ ⟶ c₂),
      (barycentricSimplicialDiagram D).edgeEmbed φ₁ =
        (barycentricSimplicialDiagram D).edgeEmbed φ₂ := fun {c₁ c₂} φ₁ φ₂ ↦
    Function.Embedding.ext fun a ↦ c₁.flag.card_injective <| by
      change (c₁.flag.sets (φ₁.chainEmbed a)).card = (c₁.flag.sets (φ₂.chainEmbed a)).card
      rw [← φ₁.map_sets a, Finset.card_map, ← φ₂.map_sets a, Finset.card_map]
  refine ⟨hEq, fun c γ ↦ Equiv.ext fun e ↦ ?_⟩
  rw [SimplicialCellDiagram.autToPerm_apply, hEq γ.asIso.inv (𝟙 c)]
  exact (barycentricSimplicialDiagram D).edgeEmbed_id_apply c e

/-- Barycentric cone spanned by `∑ r ∈ S_a, i (Φ.rayGenerator r.1)` along a flag `f` in `σ`. -/
noncomputable def barycentricCone {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (f : BarycentricFlag {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) : PointedCone ℝ V :=
  PointedCone.hull ℝ
    (Set.range fun a : Fin (f.len + 1) ↦ i (∑ r ∈ f.sets a, Φ.rayGenerator r.1))

private lemma finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma barycentricBasisHelper {κ N : Type*} [Finite κ] [AddCommGroup N]
    (b : Module.Basis κ ℤ N) (f : BarycentricFlag κ) :
    ∃ (l : ℕ) (b' : Module.Basis (Fin (f.len + 1) ⊕ Fin l) ℤ N),
      ∀ a : Fin (f.len + 1), b' (Sum.inl a) = ∑ r ∈ f.sets a, b r := by
  classical
  let _ := Fintype.ofFinite κ
  have hprev : ∀ a : Fin (f.len + 1), a.1 - 1 < f.len + 1 :=
    fun a ↦ lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
  have hpick : ∀ a : Fin (f.len + 1),
      ∃ p : κ, p ∈ f.sets a ∧ (0 < a.1 → p ∉ f.sets ⟨a.1 - 1, hprev a⟩) := fun a ↦ by
    by_cases ha : a.1 = 0
    · obtain ⟨p, hp⟩ := (Fin.ext ha : a = 0) ▸ f.nonempty_zero
      exact ⟨p, (Fin.ext ha : a = 0) ▸ hp, fun h0 ↦ absurd ha h0.ne'⟩
    · obtain ⟨p, hpa, hpnot⟩ := Finset.exists_of_ssubset (f.strictMono (Fin.lt_def.mpr
        (Nat.sub_lt (Nat.pos_of_ne_zero ha) zero_lt_one) : (⟨a.1 - 1, hprev a⟩ : _) < a))
      exact ⟨p, hpa, fun _ ↦ hpnot⟩
  let p : Fin (f.len + 1) → κ := fun a ↦ (hpick a).choose
  have hp_mem_iff : ∀ a a' : Fin (f.len + 1), p a ∈ f.sets a' ↔ a ≤ a' := fun a a' ↦
    ⟨fun hmem ↦ by
      by_contra hlt; have hlt' : a' < a := not_le.1 hlt
      exact (hpick a).choose_spec.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt')
        (f.strictMono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt')) hmem),
     fun hle ↦ f.strictMono.monotone hle (hpick a).choose_spec.1⟩
  let compSet : Finset κ := Finset.univ \ Finset.univ.image p; let l := compSet.card
  let eComp : Fin l ≃ compSet := (Fintype.equivFinOfCardEq (Fintype.card_coe compSet)).symm
  have hp_ne_comp : ∀ a j, p a ≠ (eComp j).1 := fun a j h ↦
    (Finset.mem_sdiff.1 (eComp j).2).2 (Finset.mem_image.2 ⟨a, Finset.mem_univ _, h⟩)
  let u : Fin (f.len + 1) ⊕ Fin l → N :=
    Sum.elim (fun a ↦ ∑ r ∈ f.sets a, b r) (fun j ↦ b (eComp j).1)
  let toN : (Fin (f.len + 1) ⊕ Fin l →₀ ℤ) →ₗ[ℤ] N := Finsupp.linearCombination ℤ u
  let coeffL : N →ₗ[ℤ] (Fin (f.len + 1) → ℤ) :=
    { toFun := fun v a ↦ if h : a.1 < f.len then
        b.repr v (p a) - b.repr v (p ⟨a.1 + 1, by omega⟩) else b.repr v (p a)
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [map_add, Finsupp.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [map_smul, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let g (v : N) (j : Fin l) : ℤ :=
    b.repr v (eComp j).1 - ∑ a, if (eComp j).1 ∈ f.sets a then coeffL v a else 0
  let fromN : N →ₗ[ℤ] (Fin (f.len + 1) ⊕ Fin l →₀ ℤ) :=
    { toFun := fun v ↦ Finsupp.equivFunOnFinite.symm (Sum.elim (coeffL v) (g v))
      map_add' := fun v₁ v₂ ↦ Finsupp.ext fun x ↦ by
        rcases x with a | j
        · change coeffL (v₁ + v₂) a = coeffL v₁ a + coeffL v₂ a; simp
        · change g (v₁ + v₂) j = g v₁ j + g v₂ j
          simp only [g, map_add, Finsupp.add_apply, Pi.add_apply]
          have hs : (∑ a : Fin (f.len + 1), if (eComp j).1 ∈ f.sets a then
              coeffL v₁ a + coeffL v₂ a else 0) = (∑ a, if (eComp j).1 ∈ f.sets a then
              coeffL v₁ a else 0) + ∑ a, if (eComp j).1 ∈ f.sets a then coeffL v₂ a else 0 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
          rw [hs]; ring
      map_smul' := fun c v ↦ Finsupp.ext fun x ↦ by
        rcases x with a | j
        · change coeffL (c • v) a = c * coeffL v a; simp
        · change g (c • v) j = c * g v j
          simp only [g, map_smul, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul]
          have hs : (∑ a : Fin (f.len + 1), if (eComp j).1 ∈ f.sets a then c * coeffL v a else 0) =
              c * ∑ a : Fin (f.len + 1), if (eComp j).1 ∈ f.sets a then coeffL v a else 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
          rw [hs]; ring }
  have hsum_coeffL : ∀ (v : N) (a : Fin (f.len + 1)),
      (∑ a' : Fin (f.len + 1), if a ≤ a' then coeffL v a' else 0) = b.repr v (p a) := fun v a ↦ by
    have hind : ∀ d : ℕ, ∀ a : Fin (f.len + 1), f.len - a.1 = d →
        (∑ a' : Fin (f.len + 1), if a ≤ a' then coeffL v a' else 0) = b.repr v (p a) := by
      intro d; induction d with
      | zero =>
        intro a ha; have haf : a.1 = f.len := by omega
        rw [Finset.sum_eq_single a]
        · simp [coeffL, haf]
        · exact fun a' _ hne ↦ ite_eq_right (fun hle ↦ absurd (Fin.ext (by omega)) hne)
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      | succ d ih =>
        intro a ha; have hlt : a.1 < f.len := by omega
        let a1 : Fin (f.len + 1) := ⟨a.1 + 1, by omega⟩; have ha1 : a1.1 = a.1 + 1 := rfl
        have hsplit : (∑ a' : Fin (f.len + 1), if a ≤ a' then coeffL v a' else 0) =
            coeffL v a + ∑ a' : Fin (f.len + 1), if a1 ≤ a' then coeffL v a' else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ite_eq_left le_rfl]; congr 1
          rw [← Finset.add_sum_erase Finset.univ (fun a' ↦ if a1 ≤ a' then coeffL v a' else 0)
            (Finset.mem_univ a), ite_eq_right (by change ¬ a1.1 ≤ a.1; omega), zero_add]
          refine Finset.sum_congr rfl fun a' ha' ↦ ?_; have hne := (Finset.mem_erase.1 ha').1
          by_cases haa' : a ≤ a'
          · rw [ite_eq_left haa', ite_eq_left (Fin.le_def.mpr (by
              have hne' : a'.1 ≠ a.1 := fun h0 ↦ hne (Fin.ext h0); have hle' : a.1 ≤ a'.1 :=
                haa'; omega))]
          · rw [ite_eq_right haa', ite_eq_right (fun h ↦ haa' (Fin.le_def.mpr (by
              have hle' : a1.1 ≤ a'.1 := h; omega)))]
        rw [hsplit, ih a1 (by omega)]; simp [coeffL, hlt, a1]
    exact hind (f.len - a.1) a rfl
  have hrep_toN : ∀ (x : Fin (f.len + 1) ⊕ Fin l →₀ ℤ) (r : κ),
      b.repr (toN x) r = (∑ a' : Fin (f.len + 1), if r ∈ f.sets a' then x (.inl a') else 0) +
          ∑ j : Fin l, if (eComp j).1 = r then x (.inr j) else 0 := fun x r ↦ by
    have htoN : toN x = ∑ k, x k • u k := by
      simp only [toN, Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype x (fun k m ↦ m • u k) fun _ ↦ zero_smul _ _
    rw [htoN, map_sum, Fintype.sum_sum_type, Finsupp.add_apply]; congr 1
    · rw [finsupp_finset_sum_apply]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
      simp only [u, Sum.elim_inl, map_smul, map_sum, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.smul_apply, finsupp_finset_sum_apply, Finsupp.single_apply]
      by_cases hr : r ∈ f.sets a'
      · rw [ite_eq_left hr, Finset.sum_eq_single r]
        · simp
        · exact fun s _ hs ↦ ite_eq_right hs
        · exact fun h ↦ (h hr).elim
      · rw [ite_eq_right hr, Finset.sum_eq_zero, mul_zero]
        exact fun s hs ↦ ite_eq_right (fun (h : s = r) ↦ hr (h ▸ hs))
    · rw [finsupp_finset_sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [u, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hcoeffL_toN : ∀ (x : Fin (f.len + 1) ⊕ Fin l →₀ ℤ) (a : Fin (f.len + 1)),
      coeffL (toN x) a = x (.inl a) := fun x a ↦ by
    have hpa : ∀ c : Fin (f.len + 1),
        b.repr (toN x) (p c) = ∑ a' : Fin (f.len + 1), if c ≤ a' then x (.inl a') else 0 :=
      fun c ↦ by
        rw [hrep_toN, Finset.sum_eq_zero (fun j _ ↦ ite_eq_right (hp_ne_comp c j).symm), add_zero]
        exact Finset.sum_congr rfl fun a' _ ↦ by simp [hp_mem_iff c a']
    change (if h : a.1 < f.len then b.repr (toN x) (p a) - b.repr (toN x) (p ⟨a.1 + 1, by omega⟩)
      else b.repr (toN x) (p a)) = x (.inl a)
    split_ifs with hlt
    · let a1 : Fin (f.len + 1) := ⟨a.1 + 1, by omega⟩; have ha1 : a1.1 = a.1 + 1 := rfl
      rw [hpa a, hpa a1, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
      · simp [ite_eq_right (show ¬ a1 ≤ a from by change ¬ a1.1 ≤ a.1; omega)]
      · intro a' _ hne; by_cases haa' : a ≤ a'
        · rw [ite_eq_left haa', ite_eq_left (Fin.le_def.mpr (by
            have hne' : a'.1 ≠ a.1 := fun h0 ↦ hne (Fin.ext h0); have hle' : a.1 ≤ a'.1 :=
              haa'; omega)), sub_self]
        · rw [ite_eq_right haa', ite_eq_right (fun h ↦ haa' (Fin.le_def.mpr (by
            have hle' : a1.1 ≤ a'.1 := h; omega))), sub_self]
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    · rw [hpa a, Finset.sum_eq_single a]
      · simp
      · exact fun a' _ hne ↦ ite_eq_right (fun hle ↦ hne (Fin.ext (by omega)))
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
  have hleft : ∀ x, fromN (toN x) = x := fun x ↦ by
    ext k; rcases k with a | j
    · exact hcoeffL_toN x a
    · change b.repr (toN x) (eComp j).1 - (∑ a : Fin (f.len + 1),
        if (eComp j).1 ∈ f.sets a then coeffL (toN x) a else 0) = x (.inr j)
      rw [hrep_toN, Finset.sum_eq_single j (fun j' _ hne ↦ ite_eq_right
        (fun h ↦ absurd (eComp.injective (Subtype.ext h)) hne))
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, hcoeffL_toN]; ring
  have hright : ∀ v, toN (fromN v) = v := fun v ↦ b.ext_elem fun r ↦ by
    rw [hrep_toN]; by_cases hr : r ∈ Finset.univ.image p
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hr
      rw [Finset.sum_eq_zero (fun j _ ↦ ite_eq_right (hp_ne_comp a j).symm), add_zero]
      have hs : (∑ a' : Fin (f.len + 1), if p a ∈ f.sets a' then fromN v (.inl a') else 0) =
          ∑ a' : Fin (f.len + 1), if a ≤ a' then coeffL v a' else 0 :=
        Finset.sum_congr rfl fun a' _ ↦ by simp [hp_mem_iff a a']; rfl
      rw [hs, hsum_coeffL]
    · let j₀ : Fin l := eComp.symm ⟨r, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hr⟩⟩
      have hj₀ : (eComp j₀).1 = r := congrArg Subtype.val (eComp.apply_symm_apply _)
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ ite_eq_right (fun h ↦
          absurd (eComp.injective (Subtype.ext (h.trans hj₀.symm))) hne))
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp only [hj₀, ↓reduceIte]; change (∑ a' : Fin (f.len + 1), if r ∈ f.sets a' then
        coeffL v a' else 0) + (b.repr v (eComp j₀).1 - ∑ a : Fin (f.len + 1),
          if (eComp j₀).1 ∈ f.sets a then coeffL v a else 0) = b.repr v r
      rw [hj₀]; ring
  refine ⟨l, Module.Basis.ofRepr (LinearEquiv.ofLinearMap fromN toN (LinearMap.ext hleft)
    (LinearMap.ext hright)), fun a ↦ ?_⟩
  change toN (Finsupp.single (.inl a) 1) = ∑ r ∈ f.sets a, b r; simp [toN, u]

/-- Every `barycentricCone Φ hσ f` inside a regular cone `σ` of `Φ` is regular (unimodular). -/
theorem isRegularCone_barycentricCone {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (f : BarycentricFlag {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) :
    IsRegularCone i (barycentricCone Φ hσ f) := by
  classical
  obtain ⟨m, b₀, hb₀⟩ := (Fan.isRegular_iff.1 hΦ σ hσ).exists_basis_sum
  let _ := Fan.instFintypeRayLe Φ ⟨σ, hσ⟩
  let emb : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} ↪ {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} ⊕ Fin m :=
    ⟨Sum.inl, Sum.inl_injective⟩
  let f' : BarycentricFlag ({r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} ⊕ Fin m) :=
    ⟨f.len, fun a ↦ (f.sets a).map emb, f.nonempty_zero.map,
      fun _ _ h ↦ Finset.map_ssubset_map.mpr (f.strictMono h)⟩
  let bκ := b₀.reindex (Equiv.sumCongr (Φ.rayEquiv ⟨σ, hσ⟩).symm (Equiv.refl _))
  obtain ⟨l, b', hb'⟩ := barycentricBasisHelper bκ f'
  have hbκ : ∀ r : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, bκ (emb r) = Φ.rayGenerator r.1 := fun r ↦ by
    have hprim := (hb₀ (Φ.rayEquiv ⟨σ, hσ⟩ r)).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ)
    have hre : bκ (emb r) = b₀ (Sum.inl (Φ.rayEquiv ⟨σ, hσ⟩ r)) := by simp [bκ, emb]
    rw [hre, hprim, Fan.rayEquiv_apply]; exact Φ.primitiveGenerator_toToricRay ⟨σ, hσ⟩ r.1 r.2
  have hImg : i '' (b' '' Set.range Sum.inl) =
      Set.range (fun a : Fin (f.len + 1) ↦ i (∑ r ∈ f.sets a, Φ.rayGenerator r.1)) := by
    ext x; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor <;> rintro ⟨a, rfl⟩ <;> refine ⟨a, congrArg i ?_⟩
    · rw [hb' a]; dsimp [f']; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun r _ ↦ (hbκ r).symm
    · rw [hb' a]; dsimp [f']; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun r _ ↦ hbκ r
  rw [barycentricCone, ← hImg]
  exact isRegularCone_hull_image_basis Φ.lattice b' (Set.range Sum.inl)
end BarycentricSubdivision

/-! ### 4. Common Intersection Refinement and Filtered Subdivision Preorder -/

section CommonRefinement
section ConvexAndToricInf
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Convex face-intersection decomposition**: every finitely generated face `F` of `σ₁ ⊓ σ₂` is
an intersection `F₁ ⊓ F₂` of a face `F₁` of `σ₁` and a face `F₂` of `σ₂`. -/
theorem isFaceOf_inf_exists_isFaceOf {σ₁ σ₂ F : PointedCone ℝ V}
    (hF : F.IsFaceOf (σ₁ ⊓ σ₂)) (hFG : F.FG) :
    ∃ F₁ F₂ : PointedCone ℝ V, F₁.IsFaceOf σ₁ ∧ F₂.IsFaceOf σ₂ ∧ F = F₁ ⊓ F₂ := by
  classical
  obtain ⟨S, hS⟩ := hFG; let u : V := ∑ s ∈ S, s
  have huF : u ∈ F := hS ▸ Submodule.sum_mem _ fun s hs ↦ PointedCone.subset_hull hs
  have hF_bound : ∀ x ∈ F, ∃ M : ℝ, 0 < M ∧ M • u - x ∈ F := fun x hx ↦ by
    rw [← hS, Submodule.mem_span_finset] at hx; obtain ⟨f, -, hfx⟩ := hx
    let M : ℝ := 1 + ∑ s ∈ S, (f s : ℝ)
    refine ⟨M, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun s _ ↦ (f s).2), ?_⟩
    have hdiff : M • u - x = ∑ s ∈ S, (M - (f s : ℝ)) • s := by
      rw [show M • u = ∑ s ∈ S, M • s from Finset.smul_sum, ← hfx, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ (sub_smul M (f s : ℝ) s).symm
    rw [hdiff, ← hS]; refine Submodule.sum_mem _ fun s hs ↦ PointedCone.smul_mem _ ?_
      (PointedCone.subset_hull hs)
    have hle : (f s : ℝ) ≤ ∑ t ∈ S, (f t : ℝ) := Finset.single_le_sum (fun t _ ↦ (f t).2) hs
    dsimp [M]; linarith
  let mkFace (σ : PointedCone ℝ V) (huσ : u ∈ σ) : PointedCone ℝ V :=
    { carrier := {y ∈ σ | ∃ c : ℝ, 0 < c ∧ c • u - y ∈ σ}
      zero_mem' := ⟨σ.zero_mem, 1, one_pos, by simpa using huσ⟩
      add_mem' := fun {a b} ha hb ↦ by
        obtain ⟨ca, hca, hca_m⟩ := ha.2; obtain ⟨cb, hcb, hcb_m⟩ := hb.2
        refine ⟨σ.add_mem ha.1 hb.1, ca + cb, add_pos hca hcb, ?_⟩
        rw [add_smul, show ca • u + cb • u - (a + b) = (ca • u - a) + (cb • u - b) by abel]
        exact σ.add_mem hca_m hcb_m
      smul_mem' := fun r {y} hy ↦ by
        rcases eq_or_lt_of_le r.2 with hr0 | hrpos
        · have : r = 0 := Subtype.ext hr0.symm; subst this
          exact ⟨by simp, 1, one_pos, by simpa using huσ⟩
        · obtain ⟨cy, hcy, hcy_m⟩ := hy.2
          refine ⟨σ.smul_mem r.2 hy.1, (r : ℝ) * cy, mul_pos hrpos hcy, ?_⟩
          rw [mul_smul, ← Nonneg.coe_smul, ← smul_sub]; exact σ.smul_mem r.2 hcy_m }
  have hmk_face : ∀ (σ : PointedCone ℝ V) (huσ : u ∈ σ), (mkFace σ huσ).IsFaceOf σ :=
    fun σ huσ ↦ PointedCone.IsFaceOf.of_mem_of_add_mem_left (fun _ hy ↦ hy.1)
      fun {x y} hx hy hxy ↦ ⟨hx, let ⟨c, hc, hc_m⟩ := hxy.2; ⟨c, hc, by
        rw [show c • u - x = (c • u - (x + y)) + y by abel]; exact σ.add_mem hc_m hy⟩⟩
  have hu12 := hF.le huF
  refine ⟨mkFace σ₁ hu12.1, mkFace σ₂ hu12.2, hmk_face σ₁ hu12.1, hmk_face σ₂ hu12.2,
    le_antisymm (fun x hx ↦ ?_) fun x ⟨⟨hx₁, c₁, hc₁, hm₁⟩, ⟨hx₂, c₂, hc₂, hm₂⟩⟩ ↦ ?_⟩
  · obtain ⟨M, hM, hMx⟩ := hF_bound x hx
    exact ⟨⟨(hF.le hx).1, M, hM, (hF.le hMx).1⟩, ⟨(hF.le hx).2, M, hM, (hF.le hMx).2⟩⟩
  · let c := max c₁ c₂; have hc : 0 < c := lt_of_lt_of_le hc₁ (le_max_left _ _)
    have hsub₁ : c • u - x ∈ σ₁ := by
      rw [show c • u - x = (c₁ • u - x) + (c - c₁) • u by rw [sub_smul]; abel]
      exact σ₁.add_mem hm₁ (σ₁.smul_mem (sub_nonneg.2 (le_max_left _ _)) hu12.1)
    have hsub₂ : c • u - x ∈ σ₂ := by
      rw [show c • u - x = (c₂ • u - x) + (c - c₂) • u by rw [sub_smul]; abel]
      exact σ₂.add_mem hm₂ (σ₂.smul_mem (sub_nonneg.2 (le_max_right _ _)) hu12.2)
    exact hF.mem_of_add_mem_left ⟨hx₁, hx₂⟩ ⟨hsub₁, hsub₂⟩
      (by simpa [add_sub_cancel] using F.smul_mem hc.le huF)

private lemma exists_pos_smul_realChar {N : Type*} [AddCommGroup N] {i : N →+ V}
    {hi : IsIntegralLattice i} {φ : Module.Dual ℝ V} (hφ : IsRationalFunctional hi φ) :
    ∃ (c : ℝ) (m : N →+ ℤ), 0 < c ∧ c • φ = hi.realCharacter m := by
  obtain ⟨q, m, rfl⟩ := IsRationalFunctional.iff_exists_character.mp hφ
  refine ⟨(q.den : ℝ), q.num • m.toAddMonoidHom, by exact_mod_cast q.den_pos,
    LinearMap.ext fun v ↦ ?_⟩
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  change (q.den : ℝ) * ((q : ℝ) * hi.realCharacter m.toAddMonoidHom v) =
    hi.realCharacter (q.num • m.toAddMonoidHom) v
  rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Rat.cast_def q]; field_simp

private lemma isRatFunc_boundaryComb {N : Type*} [AddCommGroup N] {i : N →+ V}
    {hi : IsIntegralLattice i} (n : N) {u v : Module.Dual ℝ V}
    (hu : IsRationalFunctional hi u) (hv : IsRationalFunctional hi v) :
    IsRationalFunctional hi ((Module.Dual.eval ℝ V (i n)).boundaryCombination u v) := by
  rw [LinearMap.boundaryCombination_def]
  obtain ⟨qu, hqu⟩ := hu.exists_rat_apply n; obtain ⟨qv, hqv⟩ := hv.exists_rat_apply n
  change IsRationalFunctional hi ((-v (i n)) • u + u (i n) • v)
  rw [hqu, hqv, show -(qv : ℝ) = ((-qv : ℚ) : ℝ) by push_cast; rfl]
  exact (hu.rat_smul (-qv)).add (hv.rat_smul qu)

private lemma exists_ratGens_dual_image {N : Type*} [AddCommGroup N] {i : N →+ V}
    (hi : IsIntegralLattice i) (s : Finset N) :
    ∃ T : Finset (Module.Dual ℝ V), (∀ φ ∈ T, IsRationalFunctional hi φ) ∧
      PointedCone.hull ℝ (T : Set (Module.Dual ℝ V)) =
        PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V).flip
          (i '' (s : Set N)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let _ := hi.free; let _ := hi.finite
    let b := Module.Free.chooseBasis ℤ N; let br := hi.isBaseChange.basis b
    have : Fintype (Module.Free.ChooseBasisIndex ℤ N) := inferInstance
    let T := Finset.univ.image (fun j ↦ br.coord j) ∪ Finset.univ.image (fun j ↦ -br.coord j)
    refine ⟨T, fun φ hφ ↦ ?_, by
      simp only [Finset.coe_empty, Set.image_empty, PointedCone.dual_empty]
      refine eq_top_iff.mpr fun φ _ ↦ ?_
      rw [show φ = ∑ j, φ (br j) • br.coord j from br.ext fun k ↦ by simp]
      refine Submodule.sum_mem _ fun j _ ↦ ?_; by_cases h0 : 0 ≤ φ (br j)
      · exact PointedCone.smul_mem _ h0 (PointedCone.subset_hull (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      · rw [show φ (br j) • br.coord j = (-φ (br j)) • (-br.coord j) by simp]
        exact PointedCone.smul_mem _ (neg_nonneg.mpr (le_of_not_ge h0))
          (PointedCone.subset_hull (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))⟩
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hφ
    rcases hφ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← hi.realCharacter_coord b j]; exact IsRationalFunctional.realCharacter hi (b.coord j)
    · rw [← hi.realCharacter_coord b j]
      exact (IsRationalFunctional.realCharacter hi (b.coord j)).neg
  | @insert a s _ ih =>
    obtain ⟨T, hT, hThull⟩ := ih
    refine ⟨T.halfspaceGenerators (Module.Dual.eval ℝ V (i a)), fun φ hφ ↦ ?_, ?_⟩
    · rcases Finset.mem_halfspaceGenerators_iff.mp hφ with ⟨hφT, _⟩ | ⟨u, hu, w, hw, _, _, rfl⟩
      · exact hT φ hφT
      · exact isRatFunc_boundaryComb a (hT u hu) (hT w hw)
    · rw [Finset.hull_halfspaceGenerators, hThull, Finset.coe_insert, Set.image_insert_eq,
        PointedCone.dual_insert, inf_comm]; congr 1; ext ψ; simp

private lemma isLatticeRational_inf_list {N : Type*} [AddCommGroup N] {i : N →+ V}
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (L : List (N →+ ℤ)) :
    IsLatticeRational i (L.foldl (fun acc m ↦ acc ⊓ PointedCone.dual (LinearMap.id :
      Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V) {hi.realCharacter m}) σ) := by
  induction L generalizing σ with
  | nil => exact hσ
  | cons _ _ ih => exact ih (Fan.isLatticeRational_inf_dual_realCharacter hi hσ _)

/-- The intersection `σ₁ ⊓ σ₂` of two toric cones over an integral lattice is a toric cone. -/
theorem isToricCone_inf {N : Type*} [AddCommGroup N] {i : N →+ V} (hi : IsIntegralLattice i)
    {σ₁ σ₂ : PointedCone ℝ V} (hσ₁ : IsToricCone i σ₁) (hσ₂ : IsToricCone i σ₂) :
    IsToricCone i (σ₁ ⊓ σ₂) := by
  classical
  obtain ⟨s, hs⟩ := isLatticeRational_iff.1 hσ₂.rational
  obtain ⟨T, hT, hThull⟩ := exists_ratGens_dual_image hi s
  have hmem₂ : ∀ v : V, v ∈ σ₂ ↔ ∀ φ ∈ T, 0 ≤ φ v := fun v ↦ by
    rw [hs]; have hfg : (PointedCone.hull ℝ (i '' (s : Set N))).FG :=
      Submodule.fg_span ((s : Set N).toFinite.image i)
    refine ⟨fun hv φ hφ ↦ ?_, fun hv ↦ ?_⟩
    · have hmem : φ ∈ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ]
          Module.Dual ℝ V).flip (i '' (s : Set N)) := hThull ▸ PointedCone.subset_hull hφ
      rw [PointedCone.mem_hull_set] at hv; obtain ⟨c, hsupp, hc0, rfl⟩ := hv
      simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_nonneg fun x hx ↦ mul_nonneg (hc0 x) (PointedCone.mem_dual.1 hmem (hsupp hx))
    · rw [← hfg.cone_dual_dual_flip_id]; intro φ hφ
      have hφ' : φ ∈ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ]
          Module.Dual ℝ V).flip (i '' (s : Set N)) :=
        PointedCone.mem_dual.2 fun y hy ↦ PointedCone.mem_dual.1 hφ (PointedCone.subset_hull hy)
      rw [← hThull, PointedCone.mem_hull_set] at hφ'; obtain ⟨c, hsupp, hc0, rfl⟩ := hφ'
      simp only [Finsupp.sum, LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun φ' hφ' ↦ mul_nonneg (hc0 φ') (hv φ' (hsupp hφ'))
  have hchar : ∀ φ : T, ∃ m : N →+ ℤ, ∀ v : V, 0 ≤ φ.1 v ↔ 0 ≤ hi.realCharacter m v :=
    fun ⟨φ, hφ⟩ ↦ let ⟨c, m, hc, hcm⟩ := exists_pos_smul_realChar (hT φ hφ)
      ⟨m, fun v ↦ by
        rw [← hcm, LinearMap.smul_apply, smul_eq_mul]
        exact ⟨fun h ↦ mul_nonneg hc.le h, fun h ↦ nonneg_of_mul_nonneg_right h hc⟩⟩
  let M := T.attach.toList.map fun φ ↦ (hchar φ).choose
  let half : (N →+ ℤ) → PointedCone ℝ V := fun m ↦
    PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V) {hi.realCharacter m}
  have heq : σ₁ ⊓ σ₂ = M.foldl (fun acc m ↦ acc ⊓ half m) σ₁ := by
    have hfold : ∀ (L : List (N →+ ℤ)) (A : PointedCone ℝ V) (v : V),
        v ∈ L.foldl (fun acc m ↦ acc ⊓ half m) A ↔ v ∈ A ∧ ∀ m ∈ L, 0 ≤ hi.realCharacter m v := by
      intro L; induction L with | nil => simp | cons m ms ih =>
        intro A v; rw [List.foldl_cons, ih]
        simp only [Submodule.mem_inf, List.mem_cons, forall_eq_or_imp, half,
          PointedCone.mem_dual, Set.mem_singleton_iff, forall_eq, LinearMap.id_apply]; tauto
    ext v; rw [hfold, Submodule.mem_inf, and_congr_right_iff]; intro _; rw [hmem₂ v]
    refine ⟨fun h m hm ↦ ?_, fun h φ hφ ↦ ?_⟩
    · obtain ⟨φ, _, rfl⟩ := List.mem_map.1 hm; exact ((hchar φ).choose_spec v).1 (h φ.1 φ.2)
    · exact ((hchar ⟨φ, hφ⟩).choose_spec v).2 (h _ (List.mem_map.2
        ⟨⟨φ, hφ⟩, Finset.mem_toList.2 (Finset.mem_attach T _), rfl⟩))
  refine ⟨?_, hσ₁.salient.anti (fun _ hx ↦ hx.1)⟩
  rw [heq]; exact isLatticeRational_inf_list hi hσ₁.rational M
end ConvexAndToricInf

section FanAndComplexSubdivision
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Common intersection refinement `Ψ₁ ∧ Ψ₂` of two finite fans with equal support. -/
def commonRefinementFan (Ψ₁ Ψ₂ : Fan i) (_hsupp : Ψ₁.support = Ψ₂.support) : Fan i where
  lattice := Ψ₁.lattice
  cones := {σ | ∃ σ₁ ∈ Ψ₁.cones, ∃ σ₂ ∈ Ψ₂.cones, σ = σ₁ ⊓ σ₂}
  finite_cones := by
    have hsub : {σ | ∃ σ₁ ∈ Ψ₁.cones, ∃ σ₂ ∈ Ψ₂.cones, σ = σ₁ ⊓ σ₂} =
        (fun p : PointedCone ℝ V × PointedCone ℝ V ↦ p.1 ⊓ p.2) '' (Ψ₁.cones ×ˢ Ψ₂.cones) :=
      Set.ext fun _ ↦ ⟨fun ⟨σ₁, hσ₁, σ₂, hσ₂, h⟩ ↦ ⟨(σ₁, σ₂), ⟨hσ₁, hσ₂⟩, h.symm⟩,
        fun ⟨⟨σ₁, σ₂⟩, ⟨hσ₁, hσ₂⟩, h⟩ ↦ ⟨σ₁, hσ₁, σ₂, hσ₂, h.symm⟩⟩
    rw [hsub]; exact (Ψ₁.finite_cones.prod Ψ₂.finite_cones).image _
  isToricCone := by
    rintro _ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
    exact isToricCone_inf Ψ₁.lattice (Ψ₁.isToricCone hσ₁) (Ψ₂.isToricCone hσ₂)
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ hτ
    have hτFG : τ.FG :=
      ((isToricCone_inf Ψ₁.lattice (Ψ₁.isToricCone hσ₁) (Ψ₂.isToricCone hσ₂)).of_isFaceOf hτ).fg
    obtain ⟨F₁, F₂, hF₁, hF₂, rfl⟩ := isFaceOf_inf_exists_isFaceOf hτ hτFG
    exact ⟨F₁, Ψ₁.mem_of_isFaceOf hσ₁ hF₁, F₂, Ψ₂.mem_of_isFaceOf hσ₂ hF₂, rfl⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
    rw [show (σ₁ ⊓ σ₂) ⊓ (τ₁ ⊓ τ₂) = (σ₁ ⊓ τ₁) ⊓ (σ₂ ⊓ τ₂) by ac_rfl]
    exact (Ψ₁.inf_isFaceOf_left hσ₁ hτ₁).inf (Ψ₂.inf_isFaceOf_left hσ₂ hτ₂)

theorem commonRefinementFan_support (Ψ₁ Ψ₂ : Fan i) (hsupp : Ψ₁.support = Ψ₂.support) :
    (commonRefinementFan Ψ₁ Ψ₂ hsupp).support = Ψ₁.support := by
  ext x; simp only [Fan.mem_support, commonRefinementFan]
  refine ⟨fun ⟨_, ⟨σ₁, hσ₁, _, _, rfl⟩, hx⟩ ↦ ⟨σ₁, hσ₁, hx.1⟩, fun ⟨σ₁, hσ₁, hx₁⟩ ↦ ?_⟩
  obtain ⟨σ₂, hσ₂, hx₂⟩ := Ψ₂.mem_support.1 (hsupp ▸ Ψ₁.subset_support hσ₁ hx₁)
  exact ⟨σ₁ ⊓ σ₂, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩

theorem commonRefinementFan_isSubdivision_left (Ψ₁ Ψ₂ : Fan i) (hsupp : Ψ₁.support = Ψ₂.support) :
    (commonRefinementFan Ψ₁ Ψ₂ hsupp).IsSubdivision Ψ₁ :=
  ⟨by rintro _ ⟨σ₁, hσ₁, _, _, rfl⟩; exact ⟨σ₁, hσ₁, inf_le_left⟩,
   commonRefinementFan_support Ψ₁ Ψ₂ hsupp⟩

theorem commonRefinementFan_isSubdivision_right (Ψ₁ Ψ₂ : Fan i)
    (hsupp : Ψ₁.support = Ψ₂.support) :
    (commonRefinementFan Ψ₁ Ψ₂ hsupp).IsSubdivision Ψ₂ :=
  ⟨by rintro _ ⟨_, _, σ₂, hσ₂, rfl⟩; exact ⟨σ₂, hσ₂, inf_le_right⟩,
   (commonRefinementFan_support Ψ₁ Ψ₂ hsupp).trans hsupp⟩

/-- Subdivisions of a fixed base fan `Φ : Fan i`, preordered by refinement. -/
@[ext]
structure FanSubdivision (Φ : Fan i) where
  /-- Underlying subdividing toric fan. -/
  fan : Fan i
  isSubdivision : fan.IsSubdivision Φ

/-- Refinement preorder on `FanSubdivision Φ` (`Ψ₁ ≤ Ψ₂` iff `Ψ₂` subdivides `Ψ₁`). -/
instance instPreorderFanSubdivision (Φ : Fan i) : Preorder (FanSubdivision Φ) where
  le Ψ₁ Ψ₂ := Ψ₂.fan.IsSubdivision Ψ₁.fan
  le_refl Ψ := Fan.IsSubdivision.refl Ψ.fan; le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂

/-- Subdivision of a `RationalConeComplex K`. -/
@[ext]
structure ComplexSubdivision {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) where
  /-- Subdividing fan on each cell cone `K.cone j`. -/
  cellFan : ∀ j : J, Fan (K.latMap j)
  isSubdivision_cell : ∀ j : J,
    (cellFan j).IsSubdivision (Fan.ofCone (K.isIntegral j) (K.isToricCone j))
  map_mem : ∀ {j k : J} (f : j ⟶ k) {τ : PointedCone ℝ (K.realSpace j)},
    τ ∈ (cellFan j).cones → PointedCone.map (K.faceRealMap f) τ ∈ (cellFan k).cones
  pullback_face : ∀ {j k : J} (f : j ⟶ k) {σ : PointedCone ℝ (K.realSpace k)},
    σ ∈ (cellFan k).cones → σ ≤ PointedCone.map (K.faceRealMap f) (K.cone j) →
    ∃ τ ∈ (cellFan j).cones, PointedCone.map (K.faceRealMap f) τ = σ

/-- Cellwise refinement preorder on `ComplexSubdivision K`. -/
instance instPreorderComplexSubdivision {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) : Preorder (ComplexSubdivision K) where
  le S₁ S₂ := ∀ j : J, (S₂.cellFan j).IsSubdivision (S₁.cellFan j)
  le_refl S j := Fan.IsSubdivision.refl (S.cellFan j)
  le_trans _ _ _ h₁₂ h₂₃ j := (h₂₃ j).trans (h₁₂ j)

/-- Trivial (identity) subdivision of `K`. -/
def ComplexSubdivision.trivial {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) : ComplexSubdivision K where
  cellFan j := Fan.ofCone (K.isIntegral j) (K.isToricCone j)
  isSubdivision_cell _ := Fan.IsSubdivision.refl _
  map_mem f _ hτ := by
    rw [Fan.mem_ofCone_cones] at hτ ⊢
    exact (hτ.map (K.faceRealMap f) (K.faceRealMap_injective f)).trans (K.face_isFaceOf f)
  pullback_face {j k} f σ hσ hle := by
    rw [Fan.mem_ofCone_cones] at hσ
    have hmf : σ.IsFaceOf (PointedCone.map (K.faceRealMap f) (K.cone j)) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le hσ (K.face_isFaceOf f)).2 hle
    let τ := PointedCone.comap (K.faceRealMap f) σ
    have hτ_eq : PointedCone.map (K.faceRealMap f) τ = σ := by
      ext y; simp only [PointedCone.mem_map]; refine ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
      obtain ⟨x, hx⟩ := hle hy; exact ⟨x, show K.faceRealMap f x ∈ σ from hx.2.symm ▸ hy, hx.2⟩
    have hτ_face : τ.IsFaceOf (K.cone j) := PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (fun x hx ↦ by
        obtain ⟨x', hx', heq⟩ := hle (show K.faceRealMap f x ∈ σ from hx)
        rwa [← K.faceRealMap_injective f heq])
      fun {x y} hx hy hxy ↦ hmf.mem_of_add_mem_left ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        (by simpa [map_add] using show K.faceRealMap f (x + y) ∈ σ from hxy)
    exact ⟨τ, (Fan.mem_ofCone_cones _ _).2 hτ_face, hτ_eq⟩

/-- Every `RationalConeComplex K` admits a trivial subdivision. -/
instance instNonemptyComplexSubdivision {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) : Nonempty (ComplexSubdivision K) := ⟨.trivial K⟩

/-- Cell indexing type `(j, σ)` of a subdivided cone complex `S : ComplexSubdivision K`. -/
structure ComplexSubdivisionCell {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} (S : ComplexSubdivision K) where
  /-- Base cell index in `J`. -/
  obj : J
  /-- Subcone inside `(S.cellFan obj).cones`. -/
  subcone : (S.cellFan obj).cones

/-- Face morphism between subdivided cells `(j₁, τ₁)` and `(j₂, τ₂)`. -/
@[ext]
structure ComplexSubdivisionHom {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {S : ComplexSubdivision K}
    (c₁ c₂ : ComplexSubdivisionCell S) where
  /-- Underlying morphism in `J`. -/
  hom : c₁.obj ⟶ c₂.obj
  cone_le : PointedCone.map (K.faceRealMap hom) c₁.subcone.1 ≤ c₂.subcone.1

/-- Category structure on `ComplexSubdivisionCell S` with face morphisms. -/
instance instCategoryComplexSubdivisionCell {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} (S : ComplexSubdivision K) :
    Category (ComplexSubdivisionCell S) where
  Hom := ComplexSubdivisionHom
  id c := ⟨𝟙 c.obj, fun _ ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa [K.faceRealMap_id_apply] using hx⟩
  comp f g := ⟨f.hom ≫ g.hom, fun _ ⟨x, hx, hxy⟩ ↦ by
    rw [← hxy]; change K.faceRealMap (f.hom ≫ g.hom) x ∈ _
    rw [K.faceRealMap_comp_apply]; exact g.cone_le ⟨_, f.cone_le ⟨x, hx, rfl⟩, rfl⟩⟩
  id_comp _ := ComplexSubdivisionHom.ext (Category.id_comp _)
  comp_id _ := ComplexSubdivisionHom.ext (Category.comp_id _)
  assoc _ _ _ := ComplexSubdivisionHom.ext (Category.assoc _ _ _)

/-- The subdivided `RationalConeComplex` realized by `S : ComplexSubdivision K`. -/
@[expose] def ComplexSubdivision.toRationalConeComplex {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} (S : ComplexSubdivision K) :
    RationalConeComplex (ComplexSubdivisionCell S) where
  lattice c := K.lattice c.obj; realSpace c := K.realSpace c.obj
  latMap c := K.latMap c.obj; isIntegral c := K.isIntegral c.obj
  cone c := c.subcone.1; isToricCone c := (S.cellFan c.obj).isToricCone c.subcone.2
  faceLatMap φ := K.faceLatMap φ.hom; faceRealMap φ := K.faceRealMap φ.hom
  face_comm φ := K.face_comm φ.hom
  faceLatMap_id c := K.faceLatMap_id c.obj; faceRealMap_id c := K.faceRealMap_id c.obj
  faceLatMap_comp φ₁ φ₂ := K.faceLatMap_comp φ₁.hom φ₂.hom
  faceRealMap_comp φ₁ φ₂ := K.faceRealMap_comp φ₁.hom φ₂.hom
  faceRealMap_injective φ := K.faceRealMap_injective φ.hom
  faceLatMap_injective φ := K.faceLatMap_injective φ.hom
  face_isFaceOf {c₁ c₂} φ :=
    (S.cellFan c₂.obj).isFaceOf_of_le c₂.subcone.2 (S.map_mem φ.hom c₁.subcone.2) φ.cone_le
  face_latPullback {c₁ c₂} φ n hn := by
    refine K.face_latPullback φ.hom n ?_; obtain ⟨x, hx, hxn⟩ := hn
    obtain ⟨τ, hτ, hsub⟩ := (S.isSubdivision_cell c₁.obj).exists_cone_le c₁.subcone.2
    rw [Fan.mem_ofCone_cones] at hτ; exact ⟨x, hτ.le (hsub hx), hxn⟩

/-- Canonical refinement morphism `S.toRationalConeComplex → K`. -/
@[expose] def ComplexSubdivision.toComplexHom {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} (S : ComplexSubdivision K) :
    RationalConeComplexHom S.toRationalConeComplex K where
  toFunctor := ⟨fun c ↦ c.obj, fun φ ↦ φ.hom, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  latMap _ := AddMonoidHom.id _; realMap _ := LinearMap.id; map_lattice _ _ := rfl
  map_cone c {_} hv := by
    obtain ⟨τ, hτ, hsub⟩ := (S.isSubdivision_cell c.obj).exists_cone_le c.subcone.2
    rw [Fan.mem_ofCone_cones] at hτ; exact hτ.le (hsub hv)
  comm_face_lat _ _ := rfl; comm_face_real _ _ := rfl

private lemma map_inf_of_injective {V' W : Type*} [AddCommGroup V'] [AddCommGroup W]
    [Module ℝ V'] [Module ℝ W] (f : V' →ₗ[ℝ] W) (hf : Function.Injective f)
    (τ₁ τ₂ : PointedCone ℝ V') :
    PointedCone.map f (τ₁ ⊓ τ₂) = PointedCone.map f τ₁ ⊓ PointedCone.map f τ₂ := by
  ext y; simp only [Submodule.mem_inf, PointedCone.mem_map]
  exact ⟨fun ⟨x, ⟨hx₁, hx₂⟩, hxy⟩ ↦ ⟨⟨x, hx₁, hxy⟩, ⟨x, hx₂, hxy⟩⟩,
    fun ⟨⟨x₁, hx₁, hxy₁⟩, ⟨x₂, hx₂, hxy₂⟩⟩ ↦ ⟨x₁, ⟨hx₁, (hf (hxy₁.trans hxy₂.symm)) ▸ hx₂⟩, hxy₁⟩⟩

/-- Common intersection refinement `S₁ ∧ S₂` of two subdivisions of `K`. -/
def ComplexSubdivision.commonRefinement {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} (S₁ S₂ : ComplexSubdivision K) :
    ComplexSubdivision K where
  cellFan j := commonRefinementFan (S₁.cellFan j) (S₂.cellFan j)
    ((S₁.isSubdivision_cell j).support_eq.trans (S₂.isSubdivision_cell j).support_eq.symm)
  isSubdivision_cell j :=
    (commonRefinementFan_isSubdivision_left (S₁.cellFan j) (S₂.cellFan j) _).trans
      (S₁.isSubdivision_cell j)
  map_mem {j k} f := by
    rintro _ ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
    rw [map_inf_of_injective (K.faceRealMap f) (K.faceRealMap_injective f)]
    exact ⟨_, S₁.map_mem f hτ₁, _, S₂.map_mem f hτ₂, rfl⟩
  pullback_face {j k} f := by
    rintro _ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ hle
    let F := PointedCone.map (K.faceRealMap f) (K.cone j); have hF := K.face_isFaceOf f
    obtain ⟨υ₁, hυ₁, hσ₁_le⟩ := (S₁.isSubdivision_cell k).exists_cone_le hσ₁
    obtain ⟨υ₂, hυ₂, hσ₂_le⟩ := (S₂.isSubdivision_cell k).exists_cone_le hσ₂
    rw [Fan.mem_ofCone_cones] at hυ₁ hυ₂
    obtain ⟨τ₁, hτ₁, hτ₁_eq⟩ := S₁.pullback_face f
      ((S₁.cellFan k).mem_of_isFaceOf hσ₁ (hF.inf_of_le (hσ₁_le.trans hυ₁.le))) inf_le_right
    obtain ⟨τ₂, hτ₂, hτ₂_eq⟩ := S₂.pullback_face f
      ((S₂.cellFan k).mem_of_isFaceOf hσ₂ (hF.inf_of_le (hσ₂_le.trans hυ₂.le))) inf_le_right
    refine ⟨τ₁ ⊓ τ₂, ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩, ?_⟩
    rw [map_inf_of_injective (K.faceRealMap f) (K.faceRealMap_injective f), hτ₁_eq, hτ₂_eq]
    exact le_antisymm (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (le_inf (le_inf inf_le_left hle) (le_inf inf_le_right hle))

/-- **Filtered directedness of the subdivision preorder**: both `FanSubdivision Φ` and
`ComplexSubdivision K` are directed under refinement via `Ψ₁ ∧ Ψ₂` and `S₁ ∧ S₂`. -/
theorem subdivisionPoset_filteredCommonRefinement {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (Φ : Fan i) :
    IsDirected (ComplexSubdivision K) (· ≤ ·) ∧ IsDirected (FanSubdivision Φ) (· ≤ ·) := by
  refine ⟨⟨fun S₁ S₂ ↦ ⟨S₁.commonRefinement S₂, fun j ↦ ?_, fun j ↦ ?_⟩⟩, ⟨fun Ψ₁ Ψ₂ ↦ ?_⟩⟩
  · exact commonRefinementFan_isSubdivision_left (S₁.cellFan j) (S₂.cellFan j)
      ((S₁.isSubdivision_cell j).support_eq.trans (S₂.isSubdivision_cell j).support_eq.symm)
  · exact commonRefinementFan_isSubdivision_right (S₁.cellFan j) (S₂.cellFan j)
      ((S₁.isSubdivision_cell j).support_eq.trans (S₂.isSubdivision_cell j).support_eq.symm)
  · have hsupp := Ψ₁.isSubdivision.support_eq.trans Ψ₂.isSubdivision.support_eq.symm
    exact ⟨⟨commonRefinementFan Ψ₁.fan Ψ₂.fan hsupp,
      (commonRefinementFan_isSubdivision_left Ψ₁.fan Ψ₂.fan hsupp).trans Ψ₁.isSubdivision⟩,
      commonRefinementFan_isSubdivision_left Ψ₁.fan Ψ₂.fan hsupp,
      commonRefinementFan_isSubdivision_right Ψ₁.fan Ψ₂.fan hsupp⟩
end FanAndComplexSubdivision
end CommonRefinement

/-! ### 5. Tropical Curve Moduli Cone Cells `σ_Γ = ℝ≥0^{E(Γ)} / Aut(Γ)` and Witnesses -/

section TropicalCurveCells
/-- Top-dimensional orthant cone `σ_Γ = ℝ≥0^{E(Γ)}` associated to a dual graph `G`. -/
def tropicalCurveCellCone {ι : Type v} (G : TauCeti.DualGraph.{u, v} ι) :
    PointedCone ℝ (G.Edge → ℝ) := realOrthantCone G.Edge

theorem isRegularCone_tropicalCurveCellCone {ι : Type v} (G : TauCeti.DualGraph.{u, v} ι) :
    IsRegularCone (orthantRealMap G.Edge) (tropicalCurveCellCone G) :=
      isRegularCone_realOrthantCone G.Edge

/-- Left action of a dual-graph automorphism `φ : G.Iso G` on `G.Edge → ℝ≥0`. -/
@[expose] def tropicalCurveAutAction {ι : Type v} (G : TauCeti.DualGraph.{u, v} ι)
    (φ : G.Iso G) (x : G.Edge → ℝ≥0) : G.Edge → ℝ≥0 := fun e ↦ x (φ.edgeEquiv.symm e)

/-- Orbit equivalence relation on edge-length vectors induced by `G.Iso G`. -/
@[expose] def tropicalCurveOrbitRel {ι : Type v} (G : TauCeti.DualGraph.{u, v} ι) :
    Setoid (G.Edge → ℝ≥0) where
  r x y := ∃ φ : G.Iso G, tropicalCurveAutAction G φ x = y
  iseqv :=
    ⟨fun _ ↦ ⟨TauCeti.DualGraph.Iso.refl G,
       funext fun _ ↦ by simp [tropicalCurveAutAction, TauCeti.DualGraph.Iso.refl_edgeEquiv]⟩,
     fun ⟨φ, h⟩ ↦ ⟨φ.symm, funext fun e ↦ by
       rw [← h]; simp [tropicalCurveAutAction, TauCeti.DualGraph.Iso.symm_edgeEquiv]⟩,
     fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁.trans φ₂, funext fun e ↦ by
       rw [← h₂, ← h₁]; simp [tropicalCurveAutAction, TauCeti.DualGraph.Iso.trans_edgeEquiv]⟩⟩

theorem tropicalCurveOrbitRel_iff {ι : Type v} (G : TauCeti.DualGraph.{u, v} ι)
    (x y : G.Edge → ℝ≥0) :
    (tropicalCurveOrbitRel G).r x y ↔ ∃ φ : G.Iso G, tropicalCurveAutAction G φ x = y := Iff.rfl

/-- Tropical curve moduli cone cell `σ_Γ = ℝ≥0^{E(Γ)} / Aut(Γ)`. -/
abbrev tropicalCurveCellQuotient {ι : Type v} (G : TauCeti.DualGraph.{u, v} ι) : Type u :=
  Quotient (tropicalCurveOrbitRel G)

/-- Every tropical curve moduli cone cell `σ_Γ = ℝ≥0^{E(Γ)} / Aut(Γ)` is Hausdorff. -/
theorem t2Space_tropicalCurveCellQuotient {ι : Type v} (G : TauCeti.DualGraph.{u, v} ι) :
    T2Space (tropicalCurveCellQuotient G) := by
  let H : Subgroup (Equiv.Perm G.Edge) :=
    { carrier := {σ : Equiv.Perm G.Edge | ∃ φ : G.Iso G, φ.edgeEquiv = σ}
      mul_mem' := fun {σ₁ σ₂} ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦
        ⟨φ₂.trans φ₁, by ext e; simp [← h₁, ← h₂, TauCeti.DualGraph.Iso.trans_edgeEquiv]⟩
      one_mem' := ⟨TauCeti.DualGraph.Iso.refl G, TauCeti.DualGraph.Iso.refl_edgeEquiv G⟩
      inv_mem' := fun {σ} ⟨φ, h⟩ ↦
        ⟨φ.symm, by ext e; simp [← h, TauCeti.DualGraph.Iso.symm_edgeEquiv]⟩ }
  let _ : MulAction H (G.Edge → ℝ≥0) :=
    { smul := fun σ x e ↦ x (σ.1.symm e), one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : ContinuousConstSMul H (G.Edge → ℝ≥0) :=
    ⟨fun σ ↦ continuous_pi fun e ↦ continuous_apply (σ.1.symm e)⟩
  let _ : Setoid (G.Edge → ℝ≥0) := MulAction.orbitRel H (G.Edge → ℝ≥0)
  have hset : tropicalCurveOrbitRel G = MulAction.orbitRel H (G.Edge → ℝ≥0) := by
    ext x y; rw [tropicalCurveOrbitRel_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨fun ⟨φ, h⟩ ↦ ⟨⟨φ.symm.edgeEquiv, φ.symm, rfl⟩, funext fun e ↦ ?_⟩,
      fun ⟨⟨_, φ, rfl⟩, h⟩ ↦ ⟨φ.symm, funext fun e ↦ ?_⟩⟩
    · change y (φ.symm.edgeEquiv.symm e) = x e
      rw [← h]; simp [tropicalCurveAutAction, TauCeti.DualGraph.Iso.symm_edgeEquiv]
    · change x (φ.symm.edgeEquiv.symm e) = y e; rw [← h]
      change y (φ.edgeEquiv.symm (φ.symm.edgeEquiv.symm e)) = y e
      simp [TauCeti.DualGraph.Iso.symm_edgeEquiv]
  change T2Space (Quotient (tropicalCurveOrbitRel G)); rw [hset]
  refine ⟨fun {a b} hxy ↦ ?_⟩
  rcases Quotient.exists_rep a with ⟨x₀, rfl⟩; rcases Quotient.exists_rep b with ⟨y₀, rfl⟩
  let f : (G.Edge → ℝ≥0) → Quotient (MulAction.orbitRel H (G.Edge → ℝ≥0)) := Quotient.mk'
  choose u v hu hv hx hy huv using fun γ : H ↦ t2_separation
    (show γ • x₀ ≠ y₀ from fun h ↦ hxy.symm (Quotient.sound ⟨γ, h⟩))
  refine ⟨f '' (⋂ γ : H, (γ • ·) ⁻¹' u γ), f '' (⋂ γ : H, v γ),
    isOpenMap_quotient_mk'_mul _
      (isOpen_iInter_of_finite fun γ ↦ (hu γ).preimage (continuous_const_smul γ)),
    isOpenMap_quotient_mk'_mul _ (isOpen_iInter_of_finite hv),
    ⟨x₀, mem_iInter.mpr hx, rfl⟩, ⟨y₀, mem_iInter.mpr hy, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hux, rfl⟩ ⟨y, hvy, hxy'⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact hxy'; have hvy' := mem_iInter.mp hvy γ
  rw [← hγ] at hvy'; exact (huv γ).le_bot ⟨mem_iInter.mp hux γ, hvy'⟩

/-- Concrete witness: star subdivision of the 2D affine plane fan strictly refines it into a
regular fan with `3` rays (`affinePlaneFan` has `2` rays). -/
theorem affinePlaneStarSubdivision_witness :
    ∃ (Φ : Fan (((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap ((Int.castAddHom ℝ).compLeft
        (Fin 1))))
      (σ : PointedCone ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (hΦ : Φ.IsRegular) (hσ : σ ∈ Φ.cones),
      2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)))) ∧
      let Ψ := Φ.starSubdivisionAlong hΦ hσ
      Ψ.IsRegular ∧ Ψ.IsSubdivision Φ ∧ Ψ ≠ Φ ∧ Nat.card Ψ.Ray = Nat.card Φ.Ray + 1 := by
  let Φ := affinePlaneFan; let σ := affineRayCone.prod affineRayCone
  have hσ : σ ∈ Φ.cones := (mem_affinePlaneFan_cones).2 ⟨_, _, .refl _, .refl _, rfl⟩
  have hdim : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (σ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)))) := by
    have htop : Submodule.span ℝ (σ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, y⟩ _
      rw [show (x, y) = x 0 • (1, 0) + y 0 • (0, 1) by ext i <;> simp [Subsingleton.elim i 0]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨(mem_affineRayCone_iff _).2 zero_le_one, (mem_affineRayCone_iff _).2 le_rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨(mem_affineRayCone_iff _).2 le_rfl, (mem_affineRayCone_iff _).2 zero_le_one⟩))
    rw [htop, finrank_top]; norm_num [Module.finrank_prod]
  obtain ⟨h1, h2, h3, _, h5⟩ :=
    starSubdivision_strictRefinement_unimodularStep Φ isRegular_affinePlaneFan hσ hdim
  exact ⟨Φ, σ, isRegular_affinePlaneFan, hσ, hdim, h1, h2, h3, h5⟩

/-- Index object for the `S₂`-folded 2-edge cell diagram. -/
inductive FoldedTwoEdgeObj : Type | star

/-- Category on `FoldedTwoEdgeObj` with endomorphism group `Equiv.Perm (Fin 2)`. -/
instance instCategoryFoldedTwoEdgeObj : Category FoldedTwoEdgeObj where
  Hom _ _ := Equiv.Perm (Fin 2); id _ := 1; comp f g := f * g
  id_comp _ := one_mul _; comp_id _ := mul_one _; assoc _ _ _ := mul_assoc _ _ _

/-- Concrete `S₂`-folded 2-edge cell diagram whose 2-edge cell carries the `S₂` swap action. -/
@[expose] def foldedTwoEdgeDiagram : SimplicialCellDiagram FoldedTwoEdgeObj where
  edge _ := Fin 2; edgeEmbed σ := σ.toEmbedding; edgeEmbed_id _ := rfl; edgeEmbed_comp _ _ := rfl

/-- Non-vacuous witness on `foldedTwoEdgeDiagram`: `S₂` acts nontrivially (`autToPerm ≠ 1`), while
every automorphism on `BarycentricCell foldedTwoEdgeDiagram` acts trivially (`= 1`). -/
theorem barycentric_foldedTwoEdge_witness :
    (∃ (j : FoldedTwoEdgeObj) (γ : CategoryTheory.Aut j),
      foldedTwoEdgeDiagram.autToPerm j γ ≠ 1) ∧
    (∀ (c : BarycentricCell foldedTwoEdgeDiagram) (γ : CategoryTheory.Aut c),
      (barycentricSimplicialDiagram foldedTwoEdgeDiagram).autToPerm c γ = 1) ∧
    Nonempty (BarycentricCell foldedTwoEdgeDiagram) := by
  let sw : FoldedTwoEdgeObj.star ⟶ FoldedTwoEdgeObj.star := Equiv.swap (0 : Fin 2) 1
  let γ : CategoryTheory.Aut FoldedTwoEdgeObj.star :=
    { asIso := ⟨sw, sw, Equiv.swap_mul_self (0 : Fin 2) 1, Equiv.swap_mul_self (0 : Fin 2) 1⟩ }
  refine ⟨⟨FoldedTwoEdgeObj.star, γ, fun h1 ↦ ?_⟩,
    (barycentricSimplicialDiagram_noSelfGluing foldedTwoEdgeDiagram).2,
    ⟨⟨FoldedTwoEdgeObj.star, (⟨1, fun i ↦ if i = 0 then {(0 : Fin 2)} else Finset.univ,
      ⟨0, by simp⟩, fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> try exact absurd h (by decide)
        rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun _ _ ↦ Finset.mem_univ _, fun he ↦ ?_⟩
        have hc := congrArg Finset.card he; simp at hc⟩ : BarycentricFlag (Fin 2))⟩⟩⟩
  have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h1
  change (Equiv.swap (0 : Fin 2) 1) 0 = (1 : Equiv.Perm (Fin 2)) 0 at h0
  exact absurd h0 (by decide)

/-- Concrete witness: common intersection refinement of `affinePlaneBlowUpFan` and `affinePlaneFan`
is a nontrivial subdivision of both. -/
theorem commonRefinement_witness :
    ∃ (Ψ₁ Ψ₂ : Fan (((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap
        ((Int.castAddHom ℝ).compLeft (Fin 1)))) (hsupp : Ψ₁.support = Ψ₂.support),
      Ψ₁ ≠ Ψ₂ ∧ (commonRefinementFan Ψ₁ Ψ₂ hsupp).IsSubdivision Ψ₁ ∧
      (commonRefinementFan Ψ₁ Ψ₂ hsupp).IsSubdivision Ψ₂ := by
  refine ⟨affinePlaneBlowUpFan, affinePlaneFan, affinePlaneBlowUpFan_isSubdivision.support_eq, ?_,
    commonRefinementFan_isSubdivision_left _ _ _, commonRefinementFan_isSubdivision_right _ _ _⟩
  intro heq
  obtain ⟨σ, τ, _, _, heqσ⟩ := (mem_affinePlaneFan_cones).1
    (heq ▸ affinePlaneBlowUpDiagonalCone_mem_affinePlaneBlowUpFan_cones)
  have h11 : ((1, 1) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ σ.prod τ :=
    heqσ ▸ (mem_affinePlaneBlowUpDiagonalCone_iff (1, 1)).2 ⟨zero_le_one, rfl⟩
  have hbad := (mem_affinePlaneBlowUpDiagonalCone_iff (1, 0)).1 (heqσ ▸ ⟨h11.1, τ.zero_mem⟩)
  norm_num at hbad
end TropicalCurveCells
end AlgebraicGeometry.LogChowDoubleRamif
