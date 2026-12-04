module

public import PaperLib.Geometry.Manifold.LieGroupoid.Basic
public import PaperLib.Geometry.Manifold.LieGroupoid.Trivial
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

/-!
# Morphisms, Smooth Natural Transformations, and Special Classes of Lie Groupoids

This module develops the 2-categorical morphism theory and canonical structural classes of Lie
groupoids over real smooth manifolds, following Mackenzie (2005) and Moerdijk--Mrčun (2003):

1. `LieGroupoid.Morphism` and `LieGroupoid.Iso`: smooth functors and smooth diffeomorphic
   isomorphisms between Lie groupoids, together with identity, composition, derived inversion
   preservation (`map_inv`), and hom-set arrow transport (`mapArrow`).
2. `LieGroupoid.SmoothNatTrans`: smooth natural transformations `η : F₁ ⇒ F₂` between Lie groupoid
   morphisms, vertical composition (`vcomp`), natural inversion (`inv`), horizontal composition
   (`hcomp`), strict groupoid laws on hom-groupoids (`toHomGroupoid`), and the strict middle-four
   interchange law (`hcomp_vcomp`).
3. Canonical Lie groupoid constructions `invDiffeomorph`, `discrete` (`M ⇉ M`), and `prod`
   (`G₁ × G₂ ⇉ M₁ × M₂`), together with smooth projections `fstMorphism` and `sndMorphism`.
4. Structural classes `IsProper`, `IsEtale`, `IsProperEtale`, and `IsTransitive`, with canonical
   instances and non-degenerate separation witnesses on `ℝ`.

## Main declarations

* `LieGroupoid.Morphism`, `LieGroupoid.Morphism.id`, `LieGroupoid.Morphism.comp`,
  `LieGroupoid.Morphism.map_inv`, `LieGroupoid.Morphism.mapArrow`.
* `LieGroupoid.Iso`, `LieGroupoid.Iso.refl`, `LieGroupoid.Iso.symm`, `LieGroupoid.Iso.trans`.
* `LieGroupoid.SmoothNatTrans`, `LieGroupoid.SmoothNatTrans.id`,
  `LieGroupoid.SmoothNatTrans.vcomp`, `LieGroupoid.SmoothNatTrans.inv`,
  `LieGroupoid.SmoothNatTrans.hcomp`, `LieGroupoid.SmoothNatTrans.hcomp_vcomp`,
  `LieGroupoid.toHomGroupoid`.
* `LieGroupoid.invDiffeomorph`, `LieGroupoid.discrete`, `LieGroupoid.prod`,
  `LieGroupoid.fstMorphism`, `LieGroupoid.sndMorphism`.
* `LieGroupoid.IsProper`, `LieGroupoid.IsEtale`, `LieGroupoid.IsProperEtale`,
  `LieGroupoid.IsTransitive`.
-/

public section

open Function Manifold Set Topology
open scoped ContDiff Manifold

universe u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ u₃ v₃ w₃ z₃ u₄ v₄ w₄ z₄

namespace LieGroupoid

/-! ### 1. Smooth morphisms and isomorphisms of Lie groupoids -/

section Morphisms

variable {EM₁ HM₁ : Type u₁} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁]
  [TopologicalSpace HM₁] {IM₁ : ModelWithCorners ℝ EM₁ HM₁}
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  {M₁ : Type w₁} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁] [IsManifold IM₁ ∞ M₁]
  {G₁ : Type z₁} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [IsManifold IG₁ ∞ G₁]
  {EM₂ HM₂ : Type u₂} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂]
  [TopologicalSpace HM₂] {IM₂ : ModelWithCorners ℝ EM₂ HM₂}
  {EG₂ HG₂ : Type v₂} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
  [TopologicalSpace HG₂] {IG₂ : ModelWithCorners ℝ EG₂ HG₂}
  {M₂ : Type w₂} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂] [IsManifold IM₂ ∞ M₂]
  {G₂ : Type z₂} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [IsManifold IG₂ ∞ G₂]

/-- A smooth morphism (functor) from a Lie groupoid `LG₁` (`G₁ ⇉ M₁`) to a Lie groupoid `LG₂`
(`G₂ ⇉ M₂`), consisting of smooth object and arrow maps commuting with source, target, unit, and
partial multiplication on composable pairs. -/
@[ext]
structure Morphism (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂) where
  /-- Object-level map `F₀ : M₁ → M₂`. -/
  mapObj : M₁ → M₂
  /-- Arrow-level map `F₁ : G₁ → G₂`. -/
  mapHom : G₁ → G₂
  /-- Smoothness of the object map `F₀`. -/
  contMDiff_mapObj : ContMDiff IM₁ IM₂ ∞ mapObj
  /-- Smoothness of the arrow map `F₁`. -/
  contMDiff_mapHom : ContMDiff IG₁ IG₂ ∞ mapHom
  /-- Compatibility with source maps: `src (F₁ g) = F₀ (src g)`. -/
  map_src (g : G₁) : LG₂.src (mapHom g) = mapObj (LG₁.src g)
  /-- Compatibility with target maps: `tgt (F₁ g) = F₀ (tgt g)`. -/
  map_tgt (g : G₁) : LG₂.tgt (mapHom g) = mapObj (LG₁.tgt g)
  /-- Compatibility with unit sections: `F₁ (unit x) = unit (F₀ x)`. -/
  map_unit (x : M₁) : mapHom (LG₁.unit x) = LG₂.unit (mapObj x)
  /-- Compatibility with partial multiplication on composable arrows. -/
  map_mul {g h : G₁} (hgh : LG₁.src g = LG₁.tgt h) :
    mapHom (LG₁.mul g h) = LG₂.mul (mapHom g) (mapHom h)

attribute [simp] Morphism.map_src Morphism.map_tgt Morphism.map_unit

namespace Morphism

section Basic

variable {LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁} {LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂}

/-- Every Lie groupoid morphism automatically commutes with inversion:
`F₁ (inv g) = inv (F₁ g)`. -/
@[simp]
theorem map_inv (F : LG₁.Morphism LG₂) (g : G₁) :
    F.mapHom (LG₁.inv g) = LG₂.inv (F.mapHom g) := by
  have hc : LG₂.src (F.mapHom g) = LG₂.tgt (F.mapHom (LG₁.inv g)) := by
    rw [F.map_src, F.map_tgt, LG₁.tgt_inv]
  refine LG₂.mul_left_cancel hc (by simp) ?_
  rw [← F.map_mul (by simp), LG₁.mul_inv_right, F.map_unit, LG₂.mul_inv_right, F.map_tgt]

/-- The identity morphism on a Lie groupoid `LG₁`. -/
def id (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) : LG₁.Morphism LG₁ where
  mapObj := _root_.id
  mapHom := _root_.id
  contMDiff_mapObj := contMDiff_id
  contMDiff_mapHom := contMDiff_id
  map_src _ := rfl
  map_tgt _ := rfl
  map_unit _ := rfl
  map_mul _ := rfl

@[simp]
theorem id_mapObj (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (x : M₁) :
    (Morphism.id LG₁).mapObj x = x := by rfl

@[simp]
theorem id_mapHom (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (g : G₁) :
    (Morphism.id LG₁).mapHom g = g := by rfl

section Comp

variable {EM₃ HM₃ : Type u₃} [NormedAddCommGroup EM₃] [NormedSpace ℝ EM₃]
  [TopologicalSpace HM₃] {IM₃ : ModelWithCorners ℝ EM₃ HM₃}
  {EG₃ HG₃ : Type v₃} [NormedAddCommGroup EG₃] [NormedSpace ℝ EG₃]
  [TopologicalSpace HG₃] {IG₃ : ModelWithCorners ℝ EG₃ HG₃}
  {M₃ : Type w₃} [TopologicalSpace M₃] [ChartedSpace HM₃ M₃] [IsManifold IM₃ ∞ M₃]
  {G₃ : Type z₃} [TopologicalSpace G₃] [ChartedSpace HG₃ G₃] [IsManifold IG₃ ∞ G₃]
  {LG₃ : LieGroupoid IM₃ IG₃ M₃ G₃}

/-- Composition `G ∘ F` of Lie groupoid morphisms `F : LG₁ → LG₂` and `G : LG₂ → LG₃`. -/
def comp (G : LG₂.Morphism LG₃) (F : LG₁.Morphism LG₂) : LG₁.Morphism LG₃ where
  mapObj x := G.mapObj (F.mapObj x)
  mapHom g := G.mapHom (F.mapHom g)
  contMDiff_mapObj := G.contMDiff_mapObj.comp F.contMDiff_mapObj
  contMDiff_mapHom := G.contMDiff_mapHom.comp F.contMDiff_mapHom
  map_src g := by rw [G.map_src, F.map_src]
  map_tgt g := by rw [G.map_tgt, F.map_tgt]
  map_unit x := by rw [F.map_unit, G.map_unit]
  map_mul {g h} hgh := by
    rw [F.map_mul hgh, G.map_mul (by rw [F.map_src, F.map_tgt, hgh])]

@[simp]
theorem comp_mapObj (G : LG₂.Morphism LG₃) (F : LG₁.Morphism LG₂) (x : M₁) :
    (G.comp F).mapObj x = G.mapObj (F.mapObj x) := by rfl

@[simp]
theorem comp_mapHom (G : LG₂.Morphism LG₃) (F : LG₁.Morphism LG₂) (g : G₁) :
    (G.comp F).mapHom g = G.mapHom (F.mapHom g) := by rfl

/-- Right identity law for Lie groupoid morphism composition. -/
@[simp]
theorem comp_id (F : LG₁.Morphism LG₂) : F.comp (Morphism.id LG₁) = F := by
  ext <;> rfl

/-- Left identity law for Lie groupoid morphism composition. -/
@[simp]
theorem id_comp (F : LG₁.Morphism LG₂) : (Morphism.id LG₂).comp F = F := by
  ext <;> rfl

/-- Associativity of composition of Lie groupoid morphisms. -/
theorem comp_assoc
    {EM₄ HM₄ : Type u₄} [NormedAddCommGroup EM₄] [NormedSpace ℝ EM₄]
    [TopologicalSpace HM₄] {IM₄ : ModelWithCorners ℝ EM₄ HM₄}
    {EG₄ HG₄ : Type v₄} [NormedAddCommGroup EG₄] [NormedSpace ℝ EG₄]
    [TopologicalSpace HG₄] {IG₄ : ModelWithCorners ℝ EG₄ HG₄}
    {M₄ : Type w₄} [TopologicalSpace M₄] [ChartedSpace HM₄ M₄] [IsManifold IM₄ ∞ M₄]
    {G₄ : Type z₄} [TopologicalSpace G₄] [ChartedSpace HG₄ G₄] [IsManifold IG₄ ∞ G₄]
    {LG₄ : LieGroupoid IM₄ IG₄ M₄ G₄}
    (H : LG₃.Morphism LG₄) (G : LG₂.Morphism LG₃) (F : LG₁.Morphism LG₂) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  ext <;> rfl

end Comp

/-- Action of a Lie groupoid morphism `F : LG₁ → LG₂` on typed hom-arrows `x → y`. -/
def mapArrow (F : LG₁.Morphism LG₂) {x y : M₁}
    (f : {g : G₁ // LG₁.src g = x ∧ LG₁.tgt g = y}) :
    {g : G₂ // LG₂.src g = F.mapObj x ∧ LG₂.tgt g = F.mapObj y} :=
  ⟨F.mapHom f.1, by rw [F.map_src, f.2.1], by rw [F.map_tgt, f.2.2]⟩

@[simp]
theorem coe_mapArrow (F : LG₁.Morphism LG₂) {x y : M₁}
    (f : {g : G₁ // LG₁.src g = x ∧ LG₁.tgt g = y}) :
    (F.mapArrow f : G₂) = F.mapHom f.1 := by rfl

end Basic

end Morphism

/-- A smooth isomorphism between Lie groupoids `LG₁` and `LG₂`, given by diffeomorphisms on
objects and arrows whose forward maps form a Lie groupoid morphism. -/
@[ext]
structure Iso (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂) where
  /-- Smooth diffeomorphism on object manifolds `M₁ ≃ₘ^∞ M₂`. -/
  diffeomorphObj : M₁ ≃ₘ^∞⟮IM₁, IM₂⟯ M₂
  /-- Smooth diffeomorphism on arrow manifolds `G₁ ≃ₘ^∞ G₂`. -/
  diffeomorphHom : G₁ ≃ₘ^∞⟮IG₁, IG₂⟯ G₂
  /-- Compatibility with source maps. -/
  map_src (g : G₁) : LG₂.src (diffeomorphHom g) = diffeomorphObj (LG₁.src g)
  /-- Compatibility with target maps. -/
  map_tgt (g : G₁) : LG₂.tgt (diffeomorphHom g) = diffeomorphObj (LG₁.tgt g)
  /-- Compatibility with unit maps. -/
  map_unit (x : M₁) : diffeomorphHom (LG₁.unit x) = LG₂.unit (diffeomorphObj x)
  /-- Compatibility with partial multiplication on composable arrows. -/
  map_mul {g h : G₁} (hgh : LG₁.src g = LG₁.tgt h) :
    diffeomorphHom (LG₁.mul g h) = LG₂.mul (diffeomorphHom g) (diffeomorphHom h)

namespace Iso

variable {LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁} {LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂}

/-- Underlying forward `LieGroupoid.Morphism` of a Lie groupoid isomorphism. -/
def toMorphism (e : LG₁.Iso LG₂) : LG₁.Morphism LG₂ where
  mapObj := e.diffeomorphObj
  mapHom := e.diffeomorphHom
  contMDiff_mapObj := e.diffeomorphObj.contMDiff
  contMDiff_mapHom := e.diffeomorphHom.contMDiff
  map_src := e.map_src
  map_tgt := e.map_tgt
  map_unit := e.map_unit
  map_mul := e.map_mul

@[simp]
theorem toMorphism_mapObj (e : LG₁.Iso LG₂) (x : M₁) :
    e.toMorphism.mapObj x = e.diffeomorphObj x := by rfl

@[simp]
theorem toMorphism_mapHom (e : LG₁.Iso LG₂) (g : G₁) :
    e.toMorphism.mapHom g = e.diffeomorphHom g := by rfl

/-- Reflexive identity isomorphism of a Lie groupoid. -/
noncomputable def refl (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) : LG₁.Iso LG₁ where
  diffeomorphObj := Diffeomorph.refl IM₁ M₁ ∞
  diffeomorphHom := Diffeomorph.refl IG₁ G₁ ∞
  map_src _ := rfl
  map_tgt _ := rfl
  map_unit _ := rfl
  map_mul _ := rfl

/-- Symmetric inverse of a Lie groupoid isomorphism. -/
noncomputable def symm (e : LG₁.Iso LG₂) : LG₂.Iso LG₁ where
  diffeomorphObj := e.diffeomorphObj.symm
  diffeomorphHom := e.diffeomorphHom.symm
  map_src g := e.diffeomorphObj.injective (by
    change e.diffeomorphObj (LG₁.src (e.diffeomorphHom.symm g)) =
      e.diffeomorphObj (e.diffeomorphObj.symm (LG₂.src g))
    rw [Diffeomorph.apply_symm_apply, ← e.map_src, Diffeomorph.apply_symm_apply])
  map_tgt g := e.diffeomorphObj.injective (by
    change e.diffeomorphObj (LG₁.tgt (e.diffeomorphHom.symm g)) =
      e.diffeomorphObj (e.diffeomorphObj.symm (LG₂.tgt g))
    rw [Diffeomorph.apply_symm_apply, ← e.map_tgt, Diffeomorph.apply_symm_apply])
  map_unit x := e.diffeomorphHom.injective (by
    change e.diffeomorphHom (e.diffeomorphHom.symm (LG₂.unit x)) =
      e.diffeomorphHom (LG₁.unit (e.diffeomorphObj.symm x))
    rw [Diffeomorph.apply_symm_apply, e.map_unit, Diffeomorph.apply_symm_apply])
  map_mul {g h} hgh := e.diffeomorphHom.injective (by
    have hgh' : LG₁.src (e.diffeomorphHom.symm g) = LG₁.tgt (e.diffeomorphHom.symm h) :=
      e.diffeomorphObj.injective (by
        change e.diffeomorphObj (LG₁.src (e.diffeomorphHom.symm g)) =
          e.diffeomorphObj (LG₁.tgt (e.diffeomorphHom.symm h))
        rw [← e.map_src, ← e.map_tgt, Diffeomorph.apply_symm_apply,
          Diffeomorph.apply_symm_apply, hgh])
    change e.diffeomorphHom (e.diffeomorphHom.symm (LG₂.mul g h)) =
      e.diffeomorphHom (LG₁.mul (e.diffeomorphHom.symm g) (e.diffeomorphHom.symm h))
    rw [Diffeomorph.apply_symm_apply, e.map_mul hgh',
      Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply])

/-- Transitive composition of Lie groupoid isomorphisms. -/
noncomputable def trans
    {EM₃ HM₃ : Type u₃} [NormedAddCommGroup EM₃] [NormedSpace ℝ EM₃]
    [TopologicalSpace HM₃] {IM₃ : ModelWithCorners ℝ EM₃ HM₃}
    {EG₃ HG₃ : Type v₃} [NormedAddCommGroup EG₃] [NormedSpace ℝ EG₃]
    [TopologicalSpace HG₃] {IG₃ : ModelWithCorners ℝ EG₃ HG₃}
    {M₃ : Type w₃} [TopologicalSpace M₃] [ChartedSpace HM₃ M₃] [IsManifold IM₃ ∞ M₃]
    {G₃ : Type z₃} [TopologicalSpace G₃] [ChartedSpace HG₃ G₃] [IsManifold IG₃ ∞ G₃]
    {LG₃ : LieGroupoid IM₃ IG₃ M₃ G₃}
    (e₁ : LG₁.Iso LG₂) (e₂ : LG₂.Iso LG₃) : LG₁.Iso LG₃ where
  diffeomorphObj := e₁.diffeomorphObj.trans e₂.diffeomorphObj
  diffeomorphHom := e₁.diffeomorphHom.trans e₂.diffeomorphHom
  map_src g := by
    change LG₃.src (e₂.diffeomorphHom (e₁.diffeomorphHom g)) =
      e₂.diffeomorphObj (e₁.diffeomorphObj (LG₁.src g))
    rw [e₂.map_src, e₁.map_src]
  map_tgt g := by
    change LG₃.tgt (e₂.diffeomorphHom (e₁.diffeomorphHom g)) =
      e₂.diffeomorphObj (e₁.diffeomorphObj (LG₁.tgt g))
    rw [e₂.map_tgt, e₁.map_tgt]
  map_unit x := by
    change e₂.diffeomorphHom (e₁.diffeomorphHom (LG₁.unit x)) =
      LG₃.unit (e₂.diffeomorphObj (e₁.diffeomorphObj x))
    rw [e₁.map_unit, e₂.map_unit]
  map_mul {g h} hgh := by
    change e₂.diffeomorphHom (e₁.diffeomorphHom (LG₁.mul g h)) =
      LG₃.mul (e₂.diffeomorphHom (e₁.diffeomorphHom g))
        (e₂.diffeomorphHom (e₁.diffeomorphHom h))
    rw [e₁.map_mul hgh, e₂.map_mul (by rw [e₁.map_src, e₁.map_tgt, hgh])]

@[simp]
theorem symm_comp_toMorphism (e : LG₁.Iso LG₂) :
    e.symm.toMorphism.comp e.toMorphism = Morphism.id LG₁ := by
  ext x
  · exact e.diffeomorphObj.symm_apply_apply x
  · exact e.diffeomorphHom.symm_apply_apply x

@[simp]
theorem toMorphism_comp_symm (e : LG₁.Iso LG₂) :
    e.toMorphism.comp e.symm.toMorphism = Morphism.id LG₂ := by
  ext x
  · exact e.diffeomorphObj.apply_symm_apply x
  · exact e.diffeomorphHom.apply_symm_apply x

end Iso

/-- Inversion on any Lie groupoid `LG` is an involutive smooth diffeomorphism `G ≃ₘ^∞ G`. -/
def invDiffeomorph (LG : LieGroupoid IM₁ IG₁ M₁ G₁) : G₁ ≃ₘ^∞⟮IG₁, IG₁⟯ G₁ where
  toFun := LG.inv
  invFun := LG.inv
  left_inv := LG.inv_inv
  right_inv := LG.inv_inv
  contMDiff_toFun := LG.contMDiff_inv
  contMDiff_invFun := LG.contMDiff_inv

@[simp]
theorem invDiffeomorph_apply (LG : LieGroupoid IM₁ IG₁ M₁ G₁) (g : G₁) :
    LG.invDiffeomorph g = LG.inv g := by rfl

@[simp]
theorem invDiffeomorph_symm (LG : LieGroupoid IM₁ IG₁ M₁ G₁) :
    LG.invDiffeomorph.symm = LG.invDiffeomorph := by
  ext g
  rfl

end Morphisms

/-! ### 2. Smooth natural transformations and strict 2-groupoid structure -/

section SmoothNatTrans

variable {EM₁ HM₁ : Type u₁} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁]
  [TopologicalSpace HM₁] {IM₁ : ModelWithCorners ℝ EM₁ HM₁}
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  {M₁ : Type w₁} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁] [IsManifold IM₁ ∞ M₁]
  {G₁ : Type z₁} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [IsManifold IG₁ ∞ G₁]
  {EM₂ HM₂ : Type u₂} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂]
  [TopologicalSpace HM₂] {IM₂ : ModelWithCorners ℝ EM₂ HM₂}
  {EG₂ HG₂ : Type v₂} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
  [TopologicalSpace HG₂] {IG₂ : ModelWithCorners ℝ EG₂ HG₂}
  {M₂ : Type w₂} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂] [IsManifold IM₂ ∞ M₂]
  {G₂ : Type z₂} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [IsManifold IG₂ ∞ G₂]
  {LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁} {LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂}

/-- A smooth natural transformation `η : F₁ ⇒ F₂` between Lie groupoid morphisms
`F₁, F₂ : LG₁ → LG₂`, given by a smooth component map `app : M₁ → G₂` with `src (η x) = F₁ x`,
`tgt (η x) = F₂ x`, and `mul (F₂ g) (η (src g)) = mul (η (tgt g)) (F₁ g)` for every `g : G₁`. -/
@[ext]
structure SmoothNatTrans (F₁ F₂ : LG₁.Morphism LG₂) where
  /-- Smooth component map `η : M₁ → G₂`. -/
  app : M₁ → G₂
  /-- Smoothness of `app : M₁ → G₂`. -/
  contMDiff_app : ContMDiff IM₁ IG₂ ∞ app
  /-- Source condition: `src (η x) = F₁(x)`. -/
  src_app (x : M₁) : LG₂.src (app x) = F₁.mapObj x
  /-- Target condition: `tgt (η x) = F₂(x)`. -/
  tgt_app (x : M₁) : LG₂.tgt (app x) = F₂.mapObj x
  /-- Naturality square: `F₂(g) ∘ η(src g) = η(tgt g) ∘ F₁(g)`. -/
  naturality (g : G₁) :
    LG₂.mul (F₂.mapHom g) (app (LG₁.src g)) = LG₂.mul (app (LG₁.tgt g)) (F₁.mapHom g)

attribute [simp] SmoothNatTrans.src_app SmoothNatTrans.tgt_app

namespace SmoothNatTrans

/-- Identity smooth natural transformation `1_F : F ⇒ F`. -/
def id (F : LG₁.Morphism LG₂) : SmoothNatTrans F F where
  app x := LG₂.unit (F.mapObj x)
  contMDiff_app := LG₂.contMDiff_unit.comp F.contMDiff_mapObj
  src_app x := LG₂.src_unit (F.mapObj x)
  tgt_app x := LG₂.tgt_unit (F.mapObj x)
  naturality g := by
    rw [← F.map_src, LG₂.mul_unit_right, ← F.map_tgt, LG₂.mul_unit_left]

@[simp]
theorem id_app (F : LG₁.Morphism LG₂) (x : M₁) :
    (SmoothNatTrans.id F).app x = LG₂.unit (F.mapObj x) := by rfl

/-- Vertical composition `η₂ • η₁ : F₁ ⇒ F₃` of `η₁ : F₁ ⇒ F₂` and `η₂ : F₂ ⇒ F₃`. -/
def vcomp {F₁ F₂ F₃ : LG₁.Morphism LG₂}
    (η₂ : SmoothNatTrans F₂ F₃) (η₁ : SmoothNatTrans F₁ F₂) : SmoothNatTrans F₁ F₃ where
  app x := LG₂.mul (η₂.app x) (η₁.app x)
  contMDiff_app :=
    LG₂.contMDiffOn_mul.comp_contMDiff (η₂.contMDiff_app.prodMk η₁.contMDiff_app) fun x ↦ by
      change LG₂.src (η₂.app x) = LG₂.tgt (η₁.app x)
      rw [η₂.src_app, η₁.tgt_app]
  src_app x := by rw [LG₂.src_mul (by rw [η₂.src_app, η₁.tgt_app]), η₁.src_app]
  tgt_app x := by rw [LG₂.tgt_mul (by rw [η₂.src_app, η₁.tgt_app]), η₂.tgt_app]
  naturality g := by
    have hc21_s : LG₂.src (η₂.app (LG₁.src g)) = LG₂.tgt (η₁.app (LG₁.src g)) := by
      rw [η₂.src_app, η₁.tgt_app]
    have hc21_t : LG₂.src (η₂.app (LG₁.tgt g)) = LG₂.tgt (η₁.app (LG₁.tgt g)) := by
      rw [η₂.src_app, η₁.tgt_app]
    have hc32 : LG₂.src (F₃.mapHom g) = LG₂.tgt (η₂.app (LG₁.src g)) := by
      rw [F₃.map_src, η₂.tgt_app]
    have hc2_F2 : LG₂.src (η₂.app (LG₁.tgt g)) = LG₂.tgt (F₂.mapHom g) := by
      rw [η₂.src_app, F₂.map_tgt]
    have hcF2_1 : LG₂.src (F₂.mapHom g) = LG₂.tgt (η₁.app (LG₁.src g)) := by
      rw [F₂.map_src, η₁.tgt_app]
    have hc1_F1 : LG₂.src (η₁.app (LG₁.tgt g)) = LG₂.tgt (F₁.mapHom g) := by
      rw [η₁.src_app, F₁.map_tgt]
    rw [← LG₂.mul_assoc hc32 hc21_s, η₂.naturality, LG₂.mul_assoc hc2_F2 hcF2_1,
      η₁.naturality, ← LG₂.mul_assoc hc21_t hc1_F1]

@[simp]
theorem vcomp_app {F₁ F₂ F₃ : LG₁.Morphism LG₂}
    (η₂ : SmoothNatTrans F₂ F₃) (η₁ : SmoothNatTrans F₁ F₂) (x : M₁) :
    (η₂.vcomp η₁).app x = LG₂.mul (η₂.app x) (η₁.app x) := by rfl

/-- Pointwise groupoid inversion gives the inverse smooth natural transformation `η⁻¹ : F₂ ⇒ F₁`. -/
def inv {F₁ F₂ : LG₁.Morphism LG₂} (η : SmoothNatTrans F₁ F₂) : SmoothNatTrans F₂ F₁ where
  app x := LG₂.inv (η.app x)
  contMDiff_app := LG₂.contMDiff_inv.comp η.contMDiff_app
  src_app x := by rw [LG₂.src_inv, η.tgt_app]
  tgt_app x := by rw [LG₂.tgt_inv, η.src_app]
  naturality g := by
    have hc_left : LG₂.src (η.app (LG₁.tgt g)) =
        LG₂.tgt (LG₂.mul (F₁.mapHom g) (LG₂.inv (η.app (LG₁.src g)))) := by
      rw [LG₂.tgt_mul (by rw [F₁.map_src, LG₂.tgt_inv, η.src_app]), F₁.map_tgt, η.src_app]
    have hc_right : LG₂.src (η.app (LG₁.tgt g)) =
        LG₂.tgt (LG₂.mul (LG₂.inv (η.app (LG₁.tgt g))) (F₂.mapHom g)) := by
      rw [LG₂.tgt_mul (by rw [LG₂.src_inv, η.tgt_app, F₂.map_tgt]), LG₂.tgt_inv]
    refine LG₂.mul_left_cancel hc_left hc_right ?_
    rw [← LG₂.mul_assoc (by rw [η.src_app, F₁.map_tgt])
          (by rw [F₁.map_src, LG₂.tgt_inv, η.src_app]),
        ← η.naturality g,
        LG₂.mul_assoc (by rw [F₂.map_src, η.tgt_app]) (by simp),
        LG₂.mul_inv_right, η.tgt_app, ← F₂.map_src, LG₂.mul_unit_right,
        ← LG₂.mul_assoc (by simp) (by rw [LG₂.src_inv, η.tgt_app, F₂.map_tgt]),
        LG₂.mul_inv_right, η.tgt_app, ← F₂.map_tgt, LG₂.mul_unit_left]

@[simp]
theorem inv_app {F₁ F₂ : LG₁.Morphism LG₂} (η : SmoothNatTrans F₁ F₂) (x : M₁) :
    η.inv.app x = LG₂.inv (η.app x) := by rfl

/-- Associativity of vertical composition of smooth natural transformations. -/
theorem vcomp_assoc {F₁ F₂ F₃ F₄ : LG₁.Morphism LG₂}
    (η₃ : SmoothNatTrans F₃ F₄) (η₂ : SmoothNatTrans F₂ F₃) (η₁ : SmoothNatTrans F₁ F₂) :
    (η₃.vcomp η₂).vcomp η₁ = η₃.vcomp (η₂.vcomp η₁) := by
  ext x
  exact LG₂.mul_assoc (by rw [η₃.src_app, η₂.tgt_app]) (by rw [η₂.src_app, η₁.tgt_app])

/-- Left unit law for vertical composition. -/
@[simp]
theorem id_vcomp {F₁ F₂ : LG₁.Morphism LG₂} (η : SmoothNatTrans F₁ F₂) :
    (SmoothNatTrans.id F₂).vcomp η = η := by
  ext x
  simp only [vcomp_app, id_app, ← η.tgt_app, LG₂.mul_unit_left]

/-- Right unit law for vertical composition. -/
@[simp]
theorem vcomp_id {F₁ F₂ : LG₁.Morphism LG₂} (η : SmoothNatTrans F₁ F₂) :
    η.vcomp (SmoothNatTrans.id F₁) = η := by
  ext x
  simp only [vcomp_app, id_app, ← η.src_app, LG₂.mul_unit_right]

/-- Right inverse law `η • η⁻¹ = 1_{F₂}` for vertical composition. -/
@[simp]
theorem vcomp_inv {F₁ F₂ : LG₁.Morphism LG₂} (η : SmoothNatTrans F₁ F₂) :
    η.vcomp η.inv = SmoothNatTrans.id F₂ := by
  ext x
  simp only [vcomp_app, inv_app, id_app, LG₂.mul_inv_right, η.tgt_app]

/-- Left inverse law `η⁻¹ • η = 1_{F₁}` for vertical composition. -/
@[simp]
theorem inv_vcomp {F₁ F₂ : LG₁.Morphism LG₂} (η : SmoothNatTrans F₁ F₂) :
    η.inv.vcomp η = SmoothNatTrans.id F₁ := by
  ext x
  simp only [vcomp_app, inv_app, id_app, LG₂.mul_inv_left, η.src_app]

section Horizontal

variable {EM₃ HM₃ : Type u₃} [NormedAddCommGroup EM₃] [NormedSpace ℝ EM₃]
  [TopologicalSpace HM₃] {IM₃ : ModelWithCorners ℝ EM₃ HM₃}
  {EG₃ HG₃ : Type v₃} [NormedAddCommGroup EG₃] [NormedSpace ℝ EG₃]
  [TopologicalSpace HG₃] {IG₃ : ModelWithCorners ℝ EG₃ HG₃}
  {M₃ : Type w₃} [TopologicalSpace M₃] [ChartedSpace HM₃ M₃] [IsManifold IM₃ ∞ M₃]
  {G₃ : Type z₃} [TopologicalSpace G₃] [ChartedSpace HG₃ G₃] [IsManifold IG₃ ∞ G₃]
  {LG₃ : LieGroupoid IM₃ IG₃ M₃ G₃}

/-- Horizontal composition `θ * η : K₁ ∘ F₁ ⇒ K₂ ∘ F₂` of smooth natural transformations
`η : F₁ ⇒ F₂` (`LG₁ → LG₂`) and `θ : K₁ ⇒ K₂` (`LG₂ → LG₃`). -/
def hcomp {F₁ F₂ : LG₁.Morphism LG₂} {K₁ K₂ : LG₂.Morphism LG₃}
    (θ : SmoothNatTrans K₁ K₂) (η : SmoothNatTrans F₁ F₂) :
    SmoothNatTrans (K₁.comp F₁) (K₂.comp F₂) where
  app x := LG₃.mul (θ.app (F₂.mapObj x)) (K₁.mapHom (η.app x))
  contMDiff_app :=
    LG₃.contMDiffOn_mul.comp_contMDiff
      ((θ.contMDiff_app.comp F₂.contMDiff_mapObj).prodMk
        (K₁.contMDiff_mapHom.comp η.contMDiff_app))
      fun x ↦ by
        change LG₃.src (θ.app (F₂.mapObj x)) = LG₃.tgt (K₁.mapHom (η.app x))
        rw [θ.src_app, K₁.map_tgt, η.tgt_app]
  src_app x := by
    rw [LG₃.src_mul (by rw [θ.src_app, K₁.map_tgt, η.tgt_app]), K₁.map_src, η.src_app]
    rfl
  tgt_app x := by
    rw [LG₃.tgt_mul (by rw [θ.src_app, K₁.map_tgt, η.tgt_app]), θ.tgt_app]
    rfl
  naturality g := by
    have hθ_nat := θ.naturality (F₂.mapHom g)
    rw [F₂.map_src, F₂.map_tgt] at hθ_nat
    have hη_nat := congrArg K₁.mapHom (η.naturality g)
    rw [K₁.map_mul (by rw [F₂.map_src, η.tgt_app]),
      K₁.map_mul (by rw [η.src_app, F₁.map_tgt])] at hη_nat
    have hc1 : LG₃.src (K₂.mapHom (F₂.mapHom g)) = LG₃.tgt (θ.app (F₂.mapObj (LG₁.src g))) := by
      rw [K₂.map_src, F₂.map_src, θ.tgt_app]
    have hc2 : LG₃.src (θ.app (F₂.mapObj (LG₁.src g))) =
        LG₃.tgt (K₁.mapHom (η.app (LG₁.src g))) := by
      rw [θ.src_app, K₁.map_tgt, η.tgt_app]
    have hc3 : LG₃.src (θ.app (F₂.mapObj (LG₁.tgt g))) =
        LG₃.tgt (K₁.mapHom (F₂.mapHom g)) := by
      rw [θ.src_app, K₁.map_tgt, F₂.map_tgt]
    have hc4 : LG₃.src (K₁.mapHom (F₂.mapHom g)) =
        LG₃.tgt (K₁.mapHom (η.app (LG₁.src g))) := by
      rw [K₁.map_src, K₁.map_tgt, F₂.map_src, η.tgt_app]
    have hc5 : LG₃.src (θ.app (F₂.mapObj (LG₁.tgt g))) =
        LG₃.tgt (K₁.mapHom (η.app (LG₁.tgt g))) := by
      rw [θ.src_app, K₁.map_tgt, η.tgt_app]
    have hc6 : LG₃.src (K₁.mapHom (η.app (LG₁.tgt g))) =
        LG₃.tgt (K₁.mapHom (F₁.mapHom g)) := by
      rw [K₁.map_src, K₁.map_tgt, η.src_app, F₁.map_tgt]
    change LG₃.mul (K₂.mapHom (F₂.mapHom g))
        (LG₃.mul (θ.app (F₂.mapObj (LG₁.src g))) (K₁.mapHom (η.app (LG₁.src g)))) =
      LG₃.mul (LG₃.mul (θ.app (F₂.mapObj (LG₁.tgt g))) (K₁.mapHom (η.app (LG₁.tgt g))))
        (K₁.mapHom (F₁.mapHom g))
    rw [← LG₃.mul_assoc hc1 hc2, hθ_nat, LG₃.mul_assoc hc3 hc4, hη_nat, ← LG₃.mul_assoc hc5 hc6]

@[simp]
theorem hcomp_app {F₁ F₂ : LG₁.Morphism LG₂} {K₁ K₂ : LG₂.Morphism LG₃}
    (θ : SmoothNatTrans K₁ K₂) (η : SmoothNatTrans F₁ F₂) (x : M₁) :
    (θ.hcomp η).app x = LG₃.mul (θ.app (F₂.mapObj x)) (K₁.mapHom (η.app x)) := by rfl

/-- Alternative Godement expression `K₂(η_x) ∘ θ_{F₁(x)}` for horizontal composition. -/
theorem hcomp_app_eq_mul_mapHom {F₁ F₂ : LG₁.Morphism LG₂} {K₁ K₂ : LG₂.Morphism LG₃}
    (θ : SmoothNatTrans K₁ K₂) (η : SmoothNatTrans F₁ F₂) (x : M₁) :
    (θ.hcomp η).app x = LG₃.mul (K₂.mapHom (η.app x)) (θ.app (F₁.mapObj x)) := by
  have h := (θ.naturality (η.app x)).symm
  rw [η.src_app, η.tgt_app] at h
  exact h

/-- Horizontal composition of identity transformations is the identity transformation. -/
@[simp]
theorem hcomp_id (K : LG₂.Morphism LG₃) (F : LG₁.Morphism LG₂) :
    (SmoothNatTrans.id K).hcomp (SmoothNatTrans.id F) = SmoothNatTrans.id (K.comp F) := by
  ext x
  simp only [hcomp_app, id_app, K.map_unit, Morphism.comp_mapObj]
  simpa using LG₃.mul_unit_left (LG₃.unit (K.mapObj (F.mapObj x)))

/-- Strict middle-four interchange law `(θ₂ • θ₁) * (η₂ • η₁) = (θ₂ * η₂) • (θ₁ * η₁)` for vertical
and horizontal compositions of smooth natural transformations. -/
theorem hcomp_vcomp {F₁ F₂ F₃ : LG₁.Morphism LG₂} {K₁ K₂ K₃ : LG₂.Morphism LG₃}
    (θ₂ : SmoothNatTrans K₂ K₃) (θ₁ : SmoothNatTrans K₁ K₂)
    (η₂ : SmoothNatTrans F₂ F₃) (η₁ : SmoothNatTrans F₁ F₂) :
    (θ₂.vcomp θ₁).hcomp (η₂.vcomp η₁) = (θ₂.hcomp η₂).vcomp (θ₁.hcomp η₁) := by
  ext x
  simp only [hcomp_app, vcomp_app]
  rw [K₁.map_mul (by rw [η₂.src_app, η₁.tgt_app])]
  have hnat := θ₁.naturality (η₂.app x)
  rw [η₂.src_app, η₂.tgt_app] at hnat
  have hc1 : LG₃.src (θ₂.app (F₃.mapObj x)) = LG₃.tgt (θ₁.app (F₃.mapObj x)) := by
    rw [θ₂.src_app, θ₁.tgt_app]
  have hc2 : LG₃.src (θ₁.app (F₃.mapObj x)) =
      LG₃.tgt (LG₃.mul (K₁.mapHom (η₂.app x)) (K₁.mapHom (η₁.app x))) := by
    rw [LG₃.tgt_mul (by rw [K₁.map_src, K₁.map_tgt, η₂.src_app, η₁.tgt_app]),
      K₁.map_tgt, η₂.tgt_app, θ₁.src_app]
  have hc3 : LG₃.src (θ₁.app (F₃.mapObj x)) = LG₃.tgt (K₁.mapHom (η₂.app x)) := by
    rw [θ₁.src_app, K₁.map_tgt, η₂.tgt_app]
  have hc4 : LG₃.src (K₁.mapHom (η₂.app x)) = LG₃.tgt (K₁.mapHom (η₁.app x)) := by
    rw [K₁.map_src, K₁.map_tgt, η₂.src_app, η₁.tgt_app]
  have hc5 : LG₃.src (K₂.mapHom (η₂.app x)) = LG₃.tgt (θ₁.app (F₂.mapObj x)) := by
    rw [K₂.map_src, η₂.src_app, θ₁.tgt_app]
  have hc6 : LG₃.src (θ₁.app (F₂.mapObj x)) = LG₃.tgt (K₁.mapHom (η₁.app x)) := by
    rw [θ₁.src_app, K₁.map_tgt, η₁.tgt_app]
  have hc7 : LG₃.src (θ₂.app (F₃.mapObj x)) = LG₃.tgt (K₂.mapHom (η₂.app x)) := by
    rw [θ₂.src_app, K₂.map_tgt, η₂.tgt_app]
  rw [LG₃.mul_assoc hc1 hc2, ← LG₃.mul_assoc hc3 hc4, ← hnat,
    LG₃.mul_assoc hc5 hc6,
    ← LG₃.mul_assoc hc7 (by rw [LG₃.tgt_mul hc6, K₂.map_src, η₂.src_app, θ₁.tgt_app])]

end Horizontal

end SmoothNatTrans

/-- For any two Lie groupoids `LG₁` and `LG₂`, smooth morphisms `LG₁.Morphism LG₂` and smooth
natural transformations `SmoothNatTrans F₁ F₂` form a `CategoryTheory.Groupoid`. -/
@[instance_reducible]
def toHomGroupoid (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂) :
    CategoryTheory.Groupoid (LG₁.Morphism LG₂) where
  Hom F₁ F₂ := SmoothNatTrans F₁ F₂
  id F := SmoothNatTrans.id F
  comp η₁ η₂ := η₂.vcomp η₁
  id_comp η := η.vcomp_id
  comp_id η := η.id_vcomp
  assoc η₁ η₂ η₃ := (η₃.vcomp_assoc η₂ η₁).symm
  inv η := η.inv
  inv_comp η := η.vcomp_inv
  comp_inv η := η.inv_vcomp

end SmoothNatTrans

/-! ### 3. Discrete and product Lie groupoids, and structural classes -/

section ConstructionsAndClasses

/-- The discrete Lie groupoid `M ⇉ M` over any smooth real manifold `M`, whose only arrows are unit
identities `x ↦ x`. -/
def discrete
    {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    (M : Type w₁) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] :
    LieGroupoid IM IM M M where
  src x := x
  tgt x := x
  unit x := x
  inv x := x
  mul x _ := x
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul h := h
  tgt_mul _ := rfl
  mul_unit_right _ := rfl
  mul_unit_left _ := rfl
  mul_assoc _ _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right _ := rfl
  mul_inv_left _ := rfl
  contMDiff_src := contMDiff_id
  contMDiff_tgt := contMDiff_id
  contMDiff_unit := contMDiff_id
  contMDiff_inv := contMDiff_id
  contMDiffOn_mul := contMDiff_fst.contMDiffOn
  isSubmersion_src := Manifold.IsSubmersion.id
  isSubmersion_tgt := Manifold.IsSubmersion.id

@[simp]
theorem discrete_src
    {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    (M : Type w₁) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x : M) :
    (discrete IM M).src x = x := by rfl

@[simp]
theorem discrete_tgt
    {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    (M : Type w₁) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x : M) :
    (discrete IM M).tgt x = x := by rfl

@[simp]
theorem discrete_unit
    {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    (M : Type w₁) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x : M) :
    (discrete IM M).unit x = x := by rfl

@[simp]
theorem discrete_inv
    {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    (M : Type w₁) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x : M) :
    (discrete IM M).inv x = x := by rfl

@[simp]
theorem discrete_mul
    {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    (M : Type w₁) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x y : M) :
    (discrete IM M).mul x y = x := by rfl

section ProdGroupoid

variable {EM₁ HM₁ : Type u₁} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁]
  [TopologicalSpace HM₁] {IM₁ : ModelWithCorners ℝ EM₁ HM₁}
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  {M₁ : Type w₁} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁] [IsManifold IM₁ ∞ M₁]
  {G₁ : Type z₁} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [IsManifold IG₁ ∞ G₁]
  {EM₂ HM₂ : Type u₂} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂]
  [TopologicalSpace HM₂] {IM₂ : ModelWithCorners ℝ EM₂ HM₂}
  {EG₂ HG₂ : Type v₂} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
  [TopologicalSpace HG₂] {IG₂ : ModelWithCorners ℝ EG₂ HG₂}
  {M₂ : Type w₂} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂] [IsManifold IM₂ ∞ M₂]
  {G₂ : Type z₂} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [IsManifold IG₂ ∞ G₂]

/-- Direct product `G₁ × G₂ ⇉ M₁ × M₂` of two Lie groupoids `LG₁` and `LG₂`. -/
def prod (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂) :
    LieGroupoid (IM₁.prod IM₂) (IG₁.prod IG₂) (M₁ × M₂) (G₁ × G₂) where
  src p := (LG₁.src p.1, LG₂.src p.2)
  tgt p := (LG₁.tgt p.1, LG₂.tgt p.2)
  unit x := (LG₁.unit x.1, LG₂.unit x.2)
  inv p := (LG₁.inv p.1, LG₂.inv p.2)
  mul p q := (LG₁.mul p.1 q.1, LG₂.mul p.2 q.2)
  src_unit x := Prod.ext (LG₁.src_unit x.1) (LG₂.src_unit x.2)
  tgt_unit x := Prod.ext (LG₁.tgt_unit x.1) (LG₂.tgt_unit x.2)
  src_mul h := Prod.ext (LG₁.src_mul (congrArg Prod.fst h)) (LG₂.src_mul (congrArg Prod.snd h))
  tgt_mul h := Prod.ext (LG₁.tgt_mul (congrArg Prod.fst h)) (LG₂.tgt_mul (congrArg Prod.snd h))
  mul_unit_right p := Prod.ext (LG₁.mul_unit_right p.1) (LG₂.mul_unit_right p.2)
  mul_unit_left p := Prod.ext (LG₁.mul_unit_left p.1) (LG₂.mul_unit_left p.2)
  mul_assoc h₁ h₂ := Prod.ext
    (LG₁.mul_assoc (congrArg Prod.fst h₁) (congrArg Prod.fst h₂))
    (LG₂.mul_assoc (congrArg Prod.snd h₁) (congrArg Prod.snd h₂))
  src_inv p := Prod.ext (LG₁.src_inv p.1) (LG₂.src_inv p.2)
  tgt_inv p := Prod.ext (LG₁.tgt_inv p.1) (LG₂.tgt_inv p.2)
  mul_inv_right p := Prod.ext (LG₁.mul_inv_right p.1) (LG₂.mul_inv_right p.2)
  mul_inv_left p := Prod.ext (LG₁.mul_inv_left p.1) (LG₂.mul_inv_left p.2)
  contMDiff_src := LG₁.contMDiff_src.prodMap LG₂.contMDiff_src
  contMDiff_tgt := LG₁.contMDiff_tgt.prodMap LG₂.contMDiff_tgt
  contMDiff_unit := LG₁.contMDiff_unit.prodMap LG₂.contMDiff_unit
  contMDiff_inv := LG₁.contMDiff_inv.prodMap LG₂.contMDiff_inv
  contMDiffOn_mul := by
    have hfst : ContMDiffOn ((IG₁.prod IG₂).prod (IG₁.prod IG₂)) IG₁ ∞
        (fun pq : (G₁ × G₂) × (G₁ × G₂) ↦ LG₁.mul pq.1.1 pq.2.1)
        {pq : (G₁ × G₂) × (G₁ × G₂) | (LG₁.src pq.1.1, LG₂.src pq.1.2) =
          (LG₁.tgt pq.2.1, LG₂.tgt pq.2.2)} :=
      LG₁.contMDiffOn_mul.comp
        (((contMDiff_fst.comp contMDiff_fst).prodMk
          (contMDiff_fst.comp contMDiff_snd)).contMDiffOn)
        fun _ hpq ↦ congrArg Prod.fst hpq
    have hsnd : ContMDiffOn ((IG₁.prod IG₂).prod (IG₁.prod IG₂)) IG₂ ∞
        (fun pq : (G₁ × G₂) × (G₁ × G₂) ↦ LG₂.mul pq.1.2 pq.2.2)
        {pq : (G₁ × G₂) × (G₁ × G₂) | (LG₁.src pq.1.1, LG₂.src pq.1.2) =
          (LG₁.tgt pq.2.1, LG₂.tgt pq.2.2)} :=
      LG₂.contMDiffOn_mul.comp
        (((contMDiff_snd.comp contMDiff_fst).prodMk
          (contMDiff_snd.comp contMDiff_snd)).contMDiffOn)
        fun _ hpq ↦ congrArg Prod.snd hpq
    exact hfst.prodMk hsnd
  isSubmersion_src := LG₁.isSubmersion_src.prodMap LG₂.isSubmersion_src
  isSubmersion_tgt := LG₁.isSubmersion_tgt.prodMap LG₂.isSubmersion_tgt

@[simp]
theorem prod_src (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (p : G₁ × G₂) : (LG₁.prod LG₂).src p = (LG₁.src p.1, LG₂.src p.2) := by rfl

@[simp]
theorem prod_tgt (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (p : G₁ × G₂) : (LG₁.prod LG₂).tgt p = (LG₁.tgt p.1, LG₂.tgt p.2) := by rfl

@[simp]
theorem prod_unit (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (x : M₁ × M₂) : (LG₁.prod LG₂).unit x = (LG₁.unit x.1, LG₂.unit x.2) := by rfl

@[simp]
theorem prod_inv (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (p : G₁ × G₂) : (LG₁.prod LG₂).inv p = (LG₁.inv p.1, LG₂.inv p.2) := by rfl

@[simp]
theorem prod_mul (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (p q : G₁ × G₂) : (LG₁.prod LG₂).mul p q = (LG₁.mul p.1 q.1, LG₂.mul p.2 q.2) := by rfl

/-- First projection morphism `(LG₁.prod LG₂) → LG₁`. -/
def fstMorphism (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂) :
    (LG₁.prod LG₂).Morphism LG₁ where
  mapObj := Prod.fst
  mapHom := Prod.fst
  contMDiff_mapObj := contMDiff_fst
  contMDiff_mapHom := contMDiff_fst
  map_src _ := rfl
  map_tgt _ := rfl
  map_unit _ := rfl
  map_mul _ := rfl

@[simp]
theorem fstMorphism_mapObj (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (x : M₁ × M₂) : (LG₁.fstMorphism LG₂).mapObj x = x.1 := by rfl

@[simp]
theorem fstMorphism_mapHom (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (p : G₁ × G₂) : (LG₁.fstMorphism LG₂).mapHom p = p.1 := by rfl

/-- Second projection morphism `(LG₁.prod LG₂) → LG₂`. -/
def sndMorphism (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂) :
    (LG₁.prod LG₂).Morphism LG₂ where
  mapObj := Prod.snd
  mapHom := Prod.snd
  contMDiff_mapObj := contMDiff_snd
  contMDiff_mapHom := contMDiff_snd
  map_src _ := rfl
  map_tgt _ := rfl
  map_unit _ := rfl
  map_mul _ := rfl

@[simp]
theorem sndMorphism_mapObj (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (x : M₁ × M₂) : (LG₁.sndMorphism LG₂).mapObj x = x.2 := by rfl

@[simp]
theorem sndMorphism_mapHom (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁) (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂)
    (p : G₁ × G₂) : (LG₁.sndMorphism LG₂).mapHom p = p.2 := by rfl

end ProdGroupoid

section Classes

variable {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {M : Type w₁} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z₁} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]

/-- A Lie groupoid `G ⇉ M` is proper if its source-target anchor `(src, tgt) : G → M × M` is a
topologically proper map. -/
def IsProper (LG : LieGroupoid IM IG M G) : Prop :=
  IsProperMap (fun g : G ↦ (LG.src g, LG.tgt g))

@[simp]
theorem isProper_iff (LG : LieGroupoid IM IG M G) :
    LG.IsProper ↔ IsProperMap (fun g : G ↦ (LG.src g, LG.tgt g)) := by exact Iff.rfl

/-- A Lie groupoid `G ⇉ M` is étale if both its source and target maps are smooth local
diffeomorphisms. -/
def IsEtale (LG : LieGroupoid IM IG M G) : Prop :=
  IsLocalDiffeomorph IG IM ∞ LG.src ∧ IsLocalDiffeomorph IG IM ∞ LG.tgt

@[simp]
theorem isEtale_iff (LG : LieGroupoid IM IG M G) :
    LG.IsEtale ↔ IsLocalDiffeomorph IG IM ∞ LG.src ∧ IsLocalDiffeomorph IG IM ∞ LG.tgt := by
  exact Iff.rfl

/-- A Lie groupoid `G ⇉ M` is proper étale (an orbifold groupoid) if it is both proper and
étale. -/
def IsProperEtale (LG : LieGroupoid IM IG M G) : Prop :=
  LG.IsProper ∧ LG.IsEtale

@[simp]
theorem isProperEtale_iff (LG : LieGroupoid IM IG M G) :
    LG.IsProperEtale ↔ LG.IsProper ∧ LG.IsEtale := by exact Iff.rfl

/-- A Lie groupoid `G ⇉ M` is transitive if for every pair of objects `x, y : M` there exists an
arrow `g : G` with `src g = x` and `tgt g = y`. -/
def IsTransitive (LG : LieGroupoid IM IG M G) : Prop :=
  ∀ x y : M, ∃ g : G, LG.src g = x ∧ LG.tgt g = y

@[simp]
theorem isTransitive_iff (LG : LieGroupoid IM IG M G) :
    LG.IsTransitive ↔ ∀ x y : M, ∃ g : G, LG.src g = x ∧ LG.tgt g = y := by exact Iff.rfl

/-- Every discrete Lie groupoid `M ⇉ M` is étale. -/
theorem isEtale_discrete : (discrete IM M).IsEtale :=
  ⟨(Diffeomorph.refl IM M ∞).isLocalDiffeomorph, (Diffeomorph.refl IM M ∞).isLocalDiffeomorph⟩

/-- On any Hausdorff manifold `M`, the discrete Lie groupoid `M ⇉ M` is proper. -/
theorem isProper_discrete [T2Space M] : (discrete IM M).IsProper :=
  isProperMap_of_comp_of_t2 (continuous_id.prodMk continuous_id) continuous_fst
    (Homeomorph.refl M).isProperMap

/-- On any Hausdorff manifold `M`, the discrete Lie groupoid `M ⇉ M` is proper étale. -/
theorem isProperEtale_discrete [T2Space M] : (discrete IM M).IsProperEtale :=
  ⟨isProper_discrete, isEtale_discrete⟩

omit [IsManifold IG ∞ G] in
/-- Every trivial gauge Lie groupoid `M × 𝔊 × M ⇉ M` is transitive. -/
theorem isTransitive_trivialLieGroupoid [Group G] [LieGroup IG ∞ G] :
    (trivialLieGroupoid IM IG M G).IsTransitive :=
  fun x y ↦ ⟨(x, 1, y), rfl, rfl⟩

/-- A discrete Lie groupoid `M ⇉ M` over a nontrivial manifold `M` is not transitive. -/
theorem not_isTransitive_discrete_of_nontrivial [Nontrivial M] :
    ¬ (discrete IM M).IsTransitive := by
  intro htr
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  obtain ⟨g, rfl, hy⟩ := htr x y
  exact hxy hy

/-- Non-degenerate separation witness on `ℝ`: `discrete 𝓘(ℝ, ℝ) ℝ` is proper étale and
non-transitive, whereas `trivialLieGroupoid 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ (Multiplicative ℝ)` is transitive. -/
theorem exists_properEtale_and_not_transitive_real :
    (discrete 𝓘(ℝ, ℝ) ℝ).IsProperEtale ∧
      ¬ (discrete 𝓘(ℝ, ℝ) ℝ).IsTransitive ∧
      (trivialLieGroupoid 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ (Multiplicative ℝ)).IsTransitive := by
  let instGrp : LieGroup 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) := inferInstance
  exact ⟨isProperEtale_discrete, not_isTransitive_discrete_of_nontrivial,
    isTransitive_trivialLieGroupoid⟩

end Classes

end ConstructionsAndClasses

end LieGroupoid
