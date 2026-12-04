module

public import PaperLib.Topology.CategoryTheory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

import PaperLib.Topology.CategoryTheory.Nerve
import TauCeti.Topology.CategoryTheory.Latching

/-!
# Thin Geometric Realization, Discrete Comparison, and Degeneracy Loci of Simplicial Spaces

Foundations of simplicial topological spaces `X : SimplicialObject TopCat.{u}`: thin geometric
realization as a colimit coend cowedge, functoriality, orientation reversal, augmentations,
parameter-continuous homotopies, constant realizations, comparison of discrete simplicial spaces
with `SSet.toTop`, and point-set topology of degeneracy embeddings and degenerate latching loci.

## Main declarations

- `CategoryTheory.SimplicialObject.realizationBifunctor`,
  `CategoryTheory.SimplicialObject.geometricRealization`,
  `CategoryTheory.SimplicialObject.geometricRealizationFunctor`, `SSet.toSimplicialTop`,
  `SSet.geometricRealizationIso`, `SSet.toSimplicialTopCompGeometricRealizationIso`,
  `CategoryTheory.SimplicialObject.HasClosedDegeneracies`,
  `CategoryTheory.SimplicialObject.HasOpenDegeneracies`,
  `CategoryTheory.SimplicialObject.HasClopenDegeneracies`,
  `CategoryTheory.SimplicialObject.degenerateSet`,
  `CategoryTheory.SimplicialObject.nonDegenerateSet`.
-/

public noncomputable section

open CategoryTheory Convexity Limits MonoidalCategory Opposite Set Topology
open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

/-- The realization bifunctor `SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u}` sending `(m, n)`
to the Cartesian product space `X_m × Δ^n_top`. -/
@[expose] def realizationBifunctor (X : SimplicialObject TopCat.{u}) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} :=
  X ⋙ MonoidalCategory.curriedTensor TopCat.{u} ⋙
    (Functor.whiskeringLeft _ _ _).obj SimplexCategory.toTop.{u}

/-- Definitional unfolding of `CategoryTheory.SimplicialObject.realizationBifunctor`. -/
theorem realizationBifunctor_def (X : SimplicialObject TopCat.{u}) :
    X.realizationBifunctor = X ⋙ MonoidalCategory.curriedTensor TopCat.{u} ⋙
      (Functor.whiskeringLeft _ _ _).obj SimplexCategory.toTop.{u} := rfl

/-- Object evaluation of `X.realizationBifunctor` at `(m, n)` is `X.obj m ⊗ Δ^n_top`. -/
@[simp, grind =]
theorem realizationBifunctor_obj_obj (X : SimplicialObject TopCat.{u}) (m : SimplexCategoryᵒᵖ)
    (n : SimplexCategory) :
    (X.realizationBifunctor.obj m).obj n = (X.obj m ⊗ SimplexCategory.toTop.{u}.obj n) := rfl

/-- Covariant morphism action of `X.realizationBifunctor.obj m` on `g : n ⟶ n'`. -/
@[simp, grind =]
theorem realizationBifunctor_obj_map (X : SimplicialObject TopCat.{u}) (m : SimplexCategoryᵒᵖ)
    {n n' : SimplexCategory} (g : n ⟶ n') :
    ((X.realizationBifunctor).obj m).map g = (X.obj m ◁ SimplexCategory.toTop.{u}.map g) := rfl

/-- Contravariant morphism component of `X.realizationBifunctor` on `f : m ⟶ m'` at `n`. -/
@[simp, grind =]
theorem realizationBifunctor_map_app (X : SimplicialObject TopCat.{u}) {m m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') (n : SimplexCategory) :
    ((X.realizationBifunctor).map f).app n = (X.map f ▷ SimplexCategory.toTop.{u}.obj n) := rfl

private inductive GeometricRealizationRel (X : SimplicialObject TopCat.{u}) :
    (Σ k : SimplexCategory, X.obj (op k) × SimplexCategory.toTop.{u}.obj k) →
      (Σ k : SimplexCategory, X.obj (op k) × SimplexCategory.toTop.{u}.obj k) → Prop where
  | mk : ∀ {q r : SimplexCategory} (f : q ⟶ r) (x : X.obj (op r))
      (t : SimplexCategory.toTop.{u}.obj q),
      GeometricRealizationRel X ⟨q, X.map f.op x, t⟩ ⟨r, x, SimplexCategory.toTop.map f t⟩

/-- The thin geometric realization `|X|_Top` of `X : SimplicialObject TopCat`, quotienting
`Σ k, X_k × Δ^k_top` by `(X(f) x, t) ∼ (x, f_* t)` for all `f` in `SimplexCategory`. -/
def geometricRealization (X : SimplicialObject TopCat.{u}) : TopCat.{u} :=
  TopCat.of (Quot (GeometricRealizationRel X))

namespace geometricRealization

section QuotientAndCowedge

variable (X : SimplicialObject TopCat.{u})

/-- The continuous characteristic map `X_k × Δ^k_top → geometricRealization X` in degree `k`. -/
def ι (k : SimplexCategory) :
    C(X.obj (op k) × SimplexCategory.toTop.{u}.obj k, geometricRealization X) :=
  ⟨fun p ↦ Quot.mk (GeometricRealizationRel X) ⟨k, p⟩,
    continuous_quot_mk.comp continuous_sigmaMk⟩

/-- Coend identification along `f : q ⟶ r`: `ι X q (X.map f.op x, t) = ι X r (x, toTop.map f t)`. -/
@[simp, grind =] theorem ι_map {q r : SimplexCategory} (f : q ⟶ r) (x : X.obj (op r))
    (t : SimplexCategory.toTop.{u}.obj q) :
    ι X q (X.map f.op x, t) = ι X r (x, SimplexCategory.toTop.map f t) :=
  Quot.sound (GeometricRealizationRel.mk f x t)

/-- Every point of `geometricRealization X` lies in the image of a characteristic map `ι X k`. -/
theorem ι_jointly_surjective (p : geometricRealization X) : ∃ k x t, ι X k (x, t) = p := by
  induction p using Quot.ind with | mk p => exact ⟨p.1, p.2.1, p.2.2, rfl⟩

/-- `geometricRealization X` carries the quotient topology from `Σ k, X_k × Δ^k_top`. -/
theorem isQuotientMap_sigma :
    IsQuotientMap fun p : Σ k : SimplexCategory,
      X.obj (op k) × SimplexCategory.toTop.{u}.obj k ↦ ι X p.1 p.2 :=
  isQuotientMap_quot_mk

/-- A subset of `geometricRealization X` is open iff its preimage under every `ι X k` is open. -/
theorem isOpen_iff {X : SimplicialObject TopCat.{u}} {s : Set (geometricRealization X)} :
    IsOpen s ↔ ∀ k, IsOpen (ι X k ⁻¹' s) := by
  rw [← (isQuotientMap_sigma X).isOpen_preimage, isOpen_sigma_iff]; rfl

/-- A subset of `geometricRealization X` is closed iff its preimage under every `ι X k` is
closed. -/
theorem isClosed_iff {X : SimplicialObject TopCat.{u}} {s : Set (geometricRealization X)} :
    IsClosed s ↔ ∀ k, IsClosed (ι X k ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- A map out of `geometricRealization X` is continuous iff its composite with every `ι X k` is
continuous. -/
theorem continuous_iff {X : SimplicialObject TopCat.{u}} {Z : Type*} [TopologicalSpace Z]
    {g : geometricRealization X → Z} :
    Continuous g ↔ ∀ k, Continuous (g ∘ ι X k) := by
  rw [(isQuotientMap_sigma X).continuous_iff, continuous_sigma_iff]; rfl

/-- Morphisms out of `geometricRealization X` in `TopCat` are determined on `ι X k (x, t)`. -/
@[ext] theorem hom_ext {X : SimplicialObject TopCat.{u}} {Z : TopCat.{u}}
    {g h : geometricRealization X ⟶ Z}
    (H : ∀ k x t, g (ι X k (x, t)) = h (ι X k (x, t))) : g = h := by
  ext p; obtain ⟨k, x, t, rfl⟩ := ι_jointly_surjective X p; exact H k x t

/-- The vertex inclusion `X _⦋0⦌ ⟶ geometricRealization X` sending `x ↦ ι X ⦋0⦌ (x, default)`. -/
@[expose] def vertex : X _⦋0⦌ ⟶ geometricRealization X :=
  TopCat.ofHom <|
    (ι X ⦋0⦌).comp ((ContinuousMap.id (X _⦋0⦌)).prodMk (ContinuousMap.const _ default))

/-- Definitional formula for `geometricRealization.vertex`. -/
theorem vertex_def :
    vertex X = TopCat.ofHom
      ((ι X ⦋0⦌).comp ((ContinuousMap.id (X _⦋0⦌)).prodMk (ContinuousMap.const _ default))) := rfl

/-- Evaluation of `geometricRealization.vertex X` at `x` is `ι X ⦋0⦌ (x, default)`. -/
@[simp, grind =] theorem vertex_apply (x : X _⦋0⦌) : vertex X x = ι X ⦋0⦌ (x, default) := rfl

/-- Applying `vertex X` to `X.δ i e` equals `ι X ⦋1⦌` at the `i`-th vertex of `Δ^1_top`. -/
theorem vertex_δ_eq_ι (e : X _⦋1⦌) (i : Fin 2) :
    vertex X (X.δ i e) = ι X ⦋1⦌ (e, SimplexCategory.toTop.map (SimplexCategory.δ i) default) :=
  ι_map X (SimplexCategory.δ i) e default

/-- Universal descent out of `geometricRealization X` for continuous maps `X_k × Δ^k_top → Z`
compatible with all morphisms in `SimplexCategory`. -/
def desc {X : SimplicialObject TopCat.{u}} {Z : Type*} [TopologicalSpace Z]
    (g : ∀ k, C(X.obj (op k) × SimplexCategory.toTop.{u}.obj k, Z))
    (hg : ∀ ⦃q r : SimplexCategory⦄ (f : q ⟶ r) (x : X.obj (op r))
      (t : SimplexCategory.toTop.{u}.obj q),
      g q (X.map f.op x, t) = g r (x, SimplexCategory.toTop.map f t)) :
    C(geometricRealization X, Z) where
  toFun := Quot.lift (fun p ↦ g p.1 p.2) (by rintro _ _ ⟨f, x, t⟩; exact hg f x t)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun k ↦ (g k).continuous)

/-- Evaluation of `geometricRealization.desc g hg` on a characteristic image `ι X k p`. -/
@[simp, grind =] theorem desc_ι {X : SimplicialObject TopCat.{u}} {Z : Type*} [TopologicalSpace Z]
    (g : ∀ k, C(X.obj (op k) × SimplexCategory.toTop.{u}.obj k, Z))
    (hg : ∀ ⦃q r : SimplexCategory⦄ (f : q ⟶ r) (x : X.obj (op r))
      (t : SimplexCategory.toTop.{u}.obj q),
      g q (X.map f.op x, t) = g r (x, SimplexCategory.toTop.map f t))
    (k : SimplexCategory) (p : X.obj (op k) × SimplexCategory.toTop.{u}.obj k) :
    desc g hg (ι X k p) = g k p := (rfl)

/-- The canonical cowedge from `realizationBifunctor X` to `geometricRealization X`. -/
@[expose] def cowedge : Limits.Cowedge (realizationBifunctor X) :=
  Limits.Cowedge.mk (geometricRealization X) (fun k ↦ TopCat.ofHom (ι X k)) fun _ _ f ↦ by
    ext ⟨x, t⟩; exact ι_map X f x t

/-- The vertex object `(cowedge X).pt` of the realization cowedge is `geometricRealization X`. -/
@[simp, grind =] theorem cowedge_pt : (cowedge X).pt = geometricRealization X := rfl

/-- The `k`-th leg `(cowedge X).π k` of the realization cowedge is `TopCat.ofHom (ι X k)`. -/
@[simp, grind =]
theorem cowedge_π (k : SimplexCategory) : (cowedge X).π k = TopCat.ofHom (ι X k) := rfl

/-- `cowedge X` is a colimit cowedge exhibiting `geometricRealization X` as the coend of
`realizationBifunctor X` in `TopCat`. -/
def isColimitCowedge : Limits.IsColimit (cowedge X) :=
  Limits.Multicofork.IsColimit.mk _
    (fun s ↦ TopCat.ofHom <|
      desc (fun k ↦ (s.π k).hom) fun _ _ f x t ↦
        ConcreteCategory.congr_hom (Limits.Cowedge.condition s f) (x, t))
    (fun _ _ ↦ (rfl))
    (fun _ _ hm ↦ hom_ext fun k x t ↦ ConcreteCategory.congr_hom (hm k) (x, t))

end QuotientAndCowedge

section Functoriality

variable {X Y W : SimplicialObject TopCat.{u}}

/-- The morphism `geometricRealization X ⟶ geometricRealization Y` induced by `φ : X ⟶ Y`. -/
def map (φ : X ⟶ Y) : geometricRealization X ⟶ geometricRealization Y :=
  TopCat.ofHom <|
    desc (Z := geometricRealization Y)
      (fun k ↦ (ι Y k).comp ((φ.app (op k)).hom.prodMap (.id _))) fun _ _ _ _ _ ↦ by simp

/-- Action of `geometricRealization.map φ` on a characteristic image `ι X k (x, t)`. -/
@[simp, grind =] theorem map_ι (φ : X ⟶ Y) (k : SimplexCategory) (x : X.obj (op k))
    (t : SimplexCategory.toTop.{u}.obj k) :
    map φ (ι X k (x, t)) = ι Y k (φ.app (op k) x, t) := (rfl)

/-- Identity law for `geometricRealization.map`. -/
@[simp, grind =] theorem map_id (X : SimplicialObject TopCat.{u}) :
    map (𝟙 X) = 𝟙 (geometricRealization X) := by ext; simp

/-- Composition law for `geometricRealization.map`. -/
@[simp, grind =] theorem map_comp (φ : X ⟶ Y) (ψ : Y ⟶ W) :
    map (φ ≫ ψ) = map φ ≫ map ψ := by ext; simp

/-- Naturality of `geometricRealization.vertex` with respect to `map φ`. -/
@[reassoc (attr := simp)] theorem vertex_comp_map (φ : X ⟶ Y) :
    vertex X ≫ map φ = φ.app (op ⦋0⦌) ≫ vertex Y := by ext x; simp

end Functoriality

end geometricRealization

/-- Thin geometric realization as a functor `SimplicialObject TopCat.{u} ⥤ TopCat.{u}`. -/
@[expose] def geometricRealizationFunctor : SimplicialObject TopCat.{u} ⥤ TopCat.{u} where
  obj := geometricRealization
  map := geometricRealization.map

/-- Definitional construction of `geometricRealizationFunctor`. -/
theorem geometricRealizationFunctor_def :
    geometricRealizationFunctor.{u} =
      { obj := geometricRealization, map := geometricRealization.map } := rfl

/-- Object evaluation of `geometricRealizationFunctor` is `geometricRealization`. -/
@[simp, grind =] theorem geometricRealizationFunctor_obj (X : SimplicialObject TopCat.{u}) :
    geometricRealizationFunctor.{u}.obj X = geometricRealization X := rfl

/-- Morphism evaluation of `geometricRealizationFunctor` is `geometricRealization.map`. -/
@[simp, grind =]
theorem geometricRealizationFunctor_map {X Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y) :
    geometricRealizationFunctor.{u}.map φ = geometricRealization.map φ := rfl

namespace geometricRealization

private theorem map_revPerm_involutive {n : ℕ} (w : StdSimplex ℝ (Fin n)) :
    StdSimplex.map Fin.revPerm (StdSimplex.map Fin.revPerm w) = w := by
  rw [StdSimplex.map_map]
  exact (congrFun (congrArg StdSimplex.map (funext Fin.rev_rev)) w).trans (StdSimplex.map_id w)

/-- Order-reversing homeomorphism on `SimplexCategory.toTop.obj k` induced by `Fin.revPerm`. -/
@[expose] def toTopRevHomeomorph (k : SimplexCategory) :
    SimplexCategory.toTop.{u}.obj k ≃ₜ SimplexCategory.toTop.{u}.obj k where
  toFun t := ULift.up (StdSimplex.map Fin.revPerm t.down)
  invFun t := ULift.up (StdSimplex.map Fin.revPerm t.down)
  left_inv t := by cases t; exact ULift.ext (map_revPerm_involutive _)
  right_inv t := by cases t; exact ULift.ext (map_revPerm_involutive _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `toTopRevHomeomorph k` is self-inverse. -/
@[simp, grind =] theorem toTopRevHomeomorph_symm (k : SimplexCategory) :
    (toTopRevHomeomorph.{u} k).symm = toTopRevHomeomorph.{u} k := rfl

/-- Applying `toTopRevHomeomorph k` twice is the identity. -/
@[simp, grind =] theorem toTopRevHomeomorph_apply_toTopRevHomeomorph (k : SimplexCategory)
    (t : SimplexCategory.toTop.{u}.obj k) :
    toTopRevHomeomorph k (toTopRevHomeomorph k t) = t := (toTopRevHomeomorph k).left_inv t

/-- `toTopRevHomeomorph` intertwines `SimplexCategory.rev.map f` with `f` on `Δ^k_top`. -/
theorem toTopRevHomeomorph_rev_map {q r : SimplexCategory} (f : q ⟶ r)
    (t : SimplexCategory.toTop.{u}.obj q) :
    toTopRevHomeomorph r (SimplexCategory.toTop.{u}.map (SimplexCategory.rev.map f) t) =
      SimplexCategory.toTop.{u}.map f (toTopRevHomeomorph q t) := by
  cases t with | up w =>
  apply ULift.ext
  change StdSimplex.map Fin.revPerm (StdSimplex.map (SimplexCategory.rev.map f) w) =
    StdSimplex.map f (StdSimplex.map Fin.revPerm w)
  rw [StdSimplex.map_map, StdSimplex.map_map]
  exact congrFun (congrArg StdSimplex.map (funext fun _ ↦ Fin.rev_rev _)) w

private theorem toTop_rev_map_toTopRevHomeomorph {q r : SimplexCategory} (f : q ⟶ r)
    (t : SimplexCategory.toTop.{u}.obj q) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.rev.map f) (toTopRevHomeomorph q t) =
      toTopRevHomeomorph r (SimplexCategory.toTop.{u}.map f t) :=
  (toTopRevHomeomorph r).injective <| (toTopRevHomeomorph_rev_map f _).trans
    ((congrArg _ (toTopRevHomeomorph_apply_toTopRevHomeomorph q t)).trans
      (toTopRevHomeomorph_apply_toTopRevHomeomorph r _).symm)

private def opHom (X : SimplicialObject TopCat.{u}) :
    geometricRealization (_root_.SimplicialObject.opFunctor.obj X) ⟶ geometricRealization X :=
  TopCat.ofHom <| desc
    (fun k ↦ (ι X k).comp ((TopCat.Hom.hom
      (_root_.SimplicialObject.opObjIso (X := X) (n := op k)).hom).prodMap (toTopRevHomeomorph k)))
    fun q r f x t ↦ by
      change ι X q ((_root_.SimplicialObject.opObjIso (X := X) (n := op q)).hom
          ((_root_.SimplicialObject.opFunctor.obj X).map f.op x), toTopRevHomeomorph q t) =
        ι X r ((_root_.SimplicialObject.opObjIso (X := X) (n := op r)).hom x,
          toTopRevHomeomorph r (SimplexCategory.toTop.map f t))
      simp only [_root_.SimplicialObject.opFunctor_obj_map, ConcreteCategory.comp_apply,
        Iso.inv_hom_id_apply, Quiver.Hom.unop_op]
      exact (ι_map X (SimplexCategory.rev.map f) _ _).trans
        (congrArg (fun t' ↦ ι X r (_, t')) (toTop_rev_map_toTopRevHomeomorph f t))

/-- Reversing barycentric coordinates identifies `geometricRealization (opFunctor.obj X)`
isomorphically with `geometricRealization X`. -/
def opIso (X : SimplicialObject TopCat.{u}) :
    geometricRealization (_root_.SimplicialObject.opFunctor.obj X) ≅ geometricRealization X where
  hom := opHom X
  inv := map (_root_.SimplicialObject.opFunctorCompOpFunctorIso.inv.app X) ≫
    opHom (_root_.SimplicialObject.opFunctor.obj X)
  hom_inv_id := by
    ext k x t
    let Y := _root_.SimplicialObject.opFunctor.obj X
    change ι Y k ((_root_.SimplicialObject.opObjIso (X := Y) (n := op k)).hom
      (((_root_.SimplicialObject.opFunctorCompOpFunctorIso.inv.app X).app (op k))
        ((_root_.SimplicialObject.opObjIso (X := X) (n := op k)).hom x)),
      toTopRevHomeomorph k (toTopRevHomeomorph k t)) = ι Y k (x, t)
    simp [Y]
  inv_hom_id := by
    ext k x t
    let Y := _root_.SimplicialObject.opFunctor.obj X
    change ι X k ((_root_.SimplicialObject.opObjIso (X := X) (n := op k)).hom
      ((_root_.SimplicialObject.opObjIso (X := Y) (n := op k)).hom
        (((_root_.SimplicialObject.opFunctorCompOpFunctorIso.inv.app X).app (op k)) x)),
      toTopRevHomeomorph k (toTopRevHomeomorph k t)) = ι X k (x, t)
    simp [Y]

/-- Action of `(opIso X).hom` on a characteristic image `ι (opFunctor.obj X) k (x, t)`. -/
@[simp, grind =] theorem opIso_hom_ι (X : SimplicialObject TopCat.{u}) (k : SimplexCategory)
    (x : (_root_.SimplicialObject.opFunctor.obj X).obj (op k))
    (t : SimplexCategory.toTop.{u}.obj k) :
    (opIso X).hom (ι (_root_.SimplicialObject.opFunctor.obj X) k (x, t)) =
      ι X k ((_root_.SimplicialObject.opObjIso (X := X) (n := op k)).hom x,
        toTopRevHomeomorph k t) := (rfl)

/-- Action of `(opIso X).inv` on a characteristic image `ι X k (x, t)`. -/
@[simp, grind =] theorem opIso_inv_ι (X : SimplicialObject TopCat.{u}) (k : SimplexCategory)
    (x : X.obj (op k)) (t : SimplexCategory.toTop.{u}.obj k) :
    (opIso X).inv (ι X k (x, t)) =
      ι (_root_.SimplicialObject.opFunctor.obj X) k
        ((_root_.SimplicialObject.opObjIso (X := X) (n := op k)).inv x,
          toTopRevHomeomorph k t) := by
  let Y := _root_.SimplicialObject.opFunctor.obj X
  change ι Y k ((_root_.SimplicialObject.opObjIso (X := Y) (n := op k)).hom
    (((_root_.SimplicialObject.opFunctorCompOpFunctorIso.inv.app X).app (op k)) x),
    toTopRevHomeomorph k t) = _
  simp [Y]

end geometricRealization

/-- Natural isomorphism `_root_.SimplicialObject.opFunctor ⋙ geometricRealizationFunctor ≅
geometricRealizationFunctor`. -/
@[expose] def opFunctorCompGeometricRealizationIso :
    _root_.SimplicialObject.opFunctor ⋙ geometricRealizationFunctor.{u} ≅
      geometricRealizationFunctor.{u} :=
  NatIso.ofComponents geometricRealization.opIso fun φ ↦
    geometricRealization.hom_ext fun k x t ↦ by
      change (geometricRealization.opIso _).hom
          (geometricRealization.map (_root_.SimplicialObject.opFunctor.map φ)
            (geometricRealization.ι _ k (x, t))) =
        geometricRealization.map φ
          ((geometricRealization.opIso _).hom (geometricRealization.ι _ k (x, t)))
      simp

/-- Component `hom.app X` of `opFunctorCompGeometricRealizationIso` is `(opIso X).hom`. -/
@[simp, grind =]
theorem opFunctorCompGeometricRealizationIso_hom_app (X : SimplicialObject TopCat.{u}) :
    opFunctorCompGeometricRealizationIso.hom.app X = (geometricRealization.opIso X).hom := rfl

/-- Component `inv.app X` of `opFunctorCompGeometricRealizationIso` is `(opIso X).inv`. -/
@[simp, grind =]
theorem opFunctorCompGeometricRealizationIso_inv_app (X : SimplicialObject TopCat.{u}) :
    opFunctorCompGeometricRealizationIso.inv.app X = (geometricRealization.opIso X).inv := rfl

/-- Action of `opFunctorCompGeometricRealizationIso.hom.app X` on `ι (opFunctor.obj X) k`. -/
@[simp]
theorem opFunctorCompGeometricRealizationIso_hom_app_ι (X : SimplicialObject TopCat.{u})
    (k : SimplexCategory) (x : (_root_.SimplicialObject.opFunctor.obj X).obj (op k))
    (t : SimplexCategory.toTop.{u}.obj k) :
    dsimp% opFunctorCompGeometricRealizationIso.hom.app X
        (geometricRealization.ι (_root_.SimplicialObject.opFunctor.obj X) k (x, t)) =
      geometricRealization.ι X k
        ((_root_.SimplicialObject.opObjIso (X := X) (n := op k)).hom x,
          geometricRealization.toTopRevHomeomorph k t) :=
  geometricRealization.opIso_hom_ι X k x t

/-- Action of `opFunctorCompGeometricRealizationIso.inv.app X` on `ι X k`. -/
@[simp]
theorem opFunctorCompGeometricRealizationIso_inv_app_ι (X : SimplicialObject TopCat.{u})
    (k : SimplexCategory) (x : X.obj (op k)) (t : SimplexCategory.toTop.{u}.obj k) :
    dsimp% opFunctorCompGeometricRealizationIso.inv.app X (geometricRealization.ι X k (x, t)) =
      geometricRealization.ι (_root_.SimplicialObject.opFunctor.obj X) k
        ((_root_.SimplicialObject.opObjIso (X := X) (n := op k)).inv x,
          geometricRealization.toTopRevHomeomorph k t) :=
  geometricRealization.opIso_inv_ι X k x t

namespace geometricRealization

section AugmentationAndHomotopy

variable {X Y : SimplicialObject TopCat.{u}} {Z : TopCat.{u}}

/-- Realized augmentation `geometricRealization X ⟶ Z` induced by `ε : X ⟶ (Functor.const _).obj Z`,
sending `ι X k (x, t)` to `ε.app (op k) x`. -/
def augment (ε : X ⟶ (Functor.const _).obj Z) : geometricRealization X ⟶ Z :=
  TopCat.ofHom <|
    desc (Z := Z) (fun k ↦ (ε.app (op k)).hom.comp ContinuousMap.fst) fun _ _ _ _ _ ↦ by simp

/-- Evaluation of `geometricRealization.augment ε` on a characteristic image `ι X k (x, t)`. -/
@[simp, grind =]
theorem augment_ι (ε : X ⟶ (Functor.const _).obj Z) (k : SimplexCategory) (x : X.obj (op k))
    (t : SimplexCategory.toTop.{u}.obj k) :
    augment ε (ι X k (x, t)) = ε.app (op k) x := (rfl)

/-- Restricting `geometricRealization.augment ε` along `vertex X` recovers `ε.app (op ⦋0⦌)`. -/
@[reassoc (attr := simp)] theorem vertex_comp_augment (ε : X ⟶ (Functor.const _).obj Z) :
    vertex X ≫ augment ε = ε.app (op ⦋0⦌) := by ext x; simp

/-- If `ε.app (op k)` is a quotient map in at least one degree `k`, then `augment ε` is a quotient
map. -/
theorem isQuotientMap_augment (ε : X ⟶ (Functor.const _).obj Z) (k : SimplexCategory)
    (hε : IsQuotientMap (ε.app (op k))) : IsQuotientMap (augment ε) := by
  obtain ⟨t₀⟩ : Nonempty (SimplexCategory.toTop.{u}.obj k) := inferInstance
  let j : X.obj (op k) → geometricRealization X := fun x ↦ ι X k (x, t₀)
  have hj : Continuous j := (ι X k).continuous.comp (continuous_id.prodMk continuous_const)
  have heq : (augment ε) ∘ j = fun x ↦ ε.app (op k) x := funext fun x ↦ augment_ι ε k x t₀
  exact IsQuotientMap.of_comp hj (augment ε).hom.continuous (heq.symm ▸ hε)

/-- Precomposing `geometricRealization.augment ε` with `map φ` equals `augment (φ ≫ ε)`. -/
@[reassoc (attr := simp)] theorem map_comp_augment (φ : Y ⟶ X) (ε : X ⟶ (Functor.const _).obj Z) :
    map φ ≫ augment ε = augment (φ ≫ ε) := by ext; simp

/-- A family `φ : unitInterval → (X ⟶ Y)` jointly continuous in `(s, x) ∈ unitInterval × X_k` in
every degree `k` induces a continuous homotopy from `map (φ 0)` to `map (φ 1)`. -/
def homotopy (φ : unitInterval → (X ⟶ Y))
    (hφ : ∀ k : SimplexCategory,
      Continuous fun p : unitInterval × X.obj (op k) ↦ (φ p.1).app (op k) p.2) :
    ContinuousMap.Homotopy (map (φ 0)).hom (map (φ 1)).hom where
  toFun p := map (φ p.1) p.2
  continuous_toFun := (isQuotientMap_sigma X).continuous_lift_prod_right <| by
    have hcont : Continuous fun q : Σ k : SimplexCategory,
        (X.obj (op k) × SimplexCategory.toTop.{u}.obj k) × unitInterval ↦
          ι Y q.1 ((φ q.2.2).app (op q.1) q.2.1.1, q.2.1.2) :=
      continuous_sigma fun k ↦ (ι Y k).continuous.comp <|
        ((hφ k).comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
          (continuous_snd.comp continuous_fst)
    exact (hcont.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr
      fun ⟨_, k, x, t⟩ ↦ (map_ι _ k x t).symm
  map_zero_left _ := (rfl)
  map_one_left _ := (rfl)

/-- Evaluation of `geometricRealization.homotopy φ hφ` at `(s, ι X k (x, t))`. -/
@[simp, grind =] theorem homotopy_apply_ι (φ : unitInterval → (X ⟶ Y))
    (hφ : ∀ k : SimplexCategory,
      Continuous fun p : unitInterval × X.obj (op k) ↦ (φ p.1).app (op k) p.2)
    (s : unitInterval) (k : SimplexCategory) (x : X.obj (op k))
    (t : SimplexCategory.toTop.{u}.obj k) :
    homotopy φ hφ (s, ι X k (x, t)) = ι Y k ((φ s).app (op k) x, t) :=
  map_ι (φ s) k x t

end AugmentationAndHomotopy

/-- The thin geometric realization of `(Functor.const _).obj A` is canonically isomorphic to `A`,
with forward map `augment (𝟙 _)` and inverse `vertex _`. -/
def constIso (A : TopCat.{u}) :
    geometricRealization ((Functor.const _).obj A) ≅ A where
  hom := augment (𝟙 _)
  inv := vertex ((Functor.const SimplexCategoryᵒᵖ).obj A)
  hom_inv_id := by
    ext k a t
    have hconst : SimplexCategory.toTop.{u}.map (SimplexCategory.const k ⦋0⦌ 0) t = default :=
      Subsingleton.elim _ _
    simp only [ConcreteCategory.comp_apply, augment_ι, NatTrans.id_app, ConcreteCategory.id_apply]
    exact (vertex_apply ((Functor.const SimplexCategoryᵒᵖ).obj A) a).trans <|
      (congrArg (fun t' ↦ ι ((Functor.const SimplexCategoryᵒᵖ).obj A) ⦋0⦌ (a, t'))
        hconst.symm).trans
        (ι_map ((Functor.const SimplexCategoryᵒᵖ).obj A) (SimplexCategory.const k ⦋0⦌ 0) a t).symm
  inv_hom_id := vertex_comp_augment (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj A))

/-- Forward map `(constIso A).hom` projects `ι ((Functor.const _).obj A) k (a, t)` to `a`. -/
@[simp, grind =] theorem constIso_hom_ι (A : TopCat.{u}) (k : SimplexCategory) (a : A)
    (t : SimplexCategory.toTop.{u}.obj k) :
    dsimp% (constIso A).hom (ι ((Functor.const _).obj A) k (a, t)) = a := (rfl)

/-- Inverse map `(constIso A).inv` is `vertex ((Functor.const _).obj A)`. -/
@[simp, grind =] theorem constIso_inv_apply (A : TopCat.{u}) (a : A) :
    (constIso A).inv a = vertex ((Functor.const _).obj A) a := (rfl)

end geometricRealization

/-- Natural isomorphism `SimplicialObject.const TopCat ⋙ geometricRealizationFunctor ≅ 𝟭 TopCat`. -/
@[expose] def constCompGeometricRealizationIso :
    SimplicialObject.const TopCat.{u} ⋙ geometricRealizationFunctor.{u} ≅ 𝟭 TopCat.{u} :=
  NatIso.ofComponents geometricRealization.constIso fun {A B} f ↦
    geometricRealization.hom_ext fun k a t ↦ by
      change (geometricRealization.constIso B).hom
          (geometricRealization.map ((Functor.const SimplexCategoryᵒᵖ).map f)
            (geometricRealization.ι ((Functor.const SimplexCategoryᵒᵖ).obj A) k (a, t))) =
        f ((geometricRealization.constIso A).hom
          (geometricRealization.ι ((Functor.const SimplexCategoryᵒᵖ).obj A) k (a, t)))
      rw [geometricRealization.map_ι, geometricRealization.constIso_hom_ι,
        geometricRealization.constIso_hom_ι]
      rfl

/-- Component `hom.app A` of `constCompGeometricRealizationIso` is `(constIso A).hom`. -/
@[simp] theorem constCompGeometricRealizationIso_hom_app (A : TopCat.{u}) :
    constCompGeometricRealizationIso.hom.app A = (geometricRealization.constIso A).hom := rfl

/-- Component `inv.app A` of `constCompGeometricRealizationIso` is `(constIso A).inv`. -/
@[simp] theorem constCompGeometricRealizationIso_inv_app (A : TopCat.{u}) :
    constCompGeometricRealizationIso.inv.app A = (geometricRealization.constIso A).inv := rfl

end CategoryTheory.SimplicialObject

namespace SSet

/-- The functor `SSet.{u} ⥤ SimplicialObject TopCat.{u}` equipping each simplex set with the
discrete topology. -/
@[expose] def toSimplicialTop : SSet.{u} ⥤ SimplicialObject TopCat.{u} :=
  (SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete.{u}

/-- Definitional formula for `SSet.toSimplicialTop`. -/
theorem toSimplicialTop_def :
    toSimplicialTop.{u} =
      (SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete.{u} := rfl

/-- Object evaluation of `SSet.toSimplicialTop.obj K` at `n` is `TopCat.discrete.obj (K.obj n)`. -/
@[simp, grind =] theorem toSimplicialTop_obj (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (toSimplicialTop.obj K).obj n = TopCat.discrete.obj (K.obj n) := rfl

/-- Morphism action of `SSet.toSimplicialTop.obj K` is `TopCat.discrete.map (K.map θ)`. -/
@[simp, grind =]
theorem toSimplicialTop_obj_map (K : SSet.{u}) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    (toSimplicialTop.obj K).map θ = TopCat.discrete.map (K.map θ) := rfl

/-- Component of `SSet.toSimplicialTop.map f` at `n` is `TopCat.discrete.map (f.app n)`. -/
@[simp, grind =] theorem toSimplicialTop_map {K L : SSet.{u}} (f : K ⟶ L) (n : SimplexCategoryᵒᵖ) :
    (toSimplicialTop.map f).app n = TopCat.discrete.map (f.app n) := rfl

private def geometricRealizationHom (K : SSet.{u}) :
    SimplicialObject.geometricRealization (toSimplicialTop.obj K) ⟶ |K| :=
  TopCat.ofHom <| SimplicialObject.geometricRealization.desc
    (fun k ↦
      have : DiscreteTopology ((toSimplicialTop.obj K).obj (op k)) :=
        inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (K.obj (op k))))
      ⟨fun p ↦ by
        induction k using SimplexCategory.rec with
        | _ n => exact toTopObjMk (X := K) p.1 ((TopCat.uliftFunctorObjHomeo.{u} _).symm p.2),
      continuous_prod_of_discrete_left.mpr fun x ↦ by
        induction k using SimplexCategory.rec with
        | _ n =>
          exact (continuous_toTopObjMk x).comp
            (TopCat.uliftFunctorObjHomeo.{u} _).symm.continuous⟩)
    (fun q r f x t ↦ by
      induction q using SimplexCategory.rec with | _ m =>
      induction r using SimplexCategory.rec with | _ n =>
      exact toTopObjMk_map f x ((TopCat.uliftFunctorObjHomeo.{u} _).symm t))

private def geometricRealizationInv (K : SSet.{u}) :
    |K| ⟶ SimplicialObject.geometricRealization (toSimplicialTop.obj K) :=
  (sSetTopAdj.homEquiv K (SimplicialObject.geometricRealization (toSimplicialTop.obj K))).symm
    { app Δ := TypeCat.ofHom fun x ↦
        (TopCat.toSSetObjEquiv _ Δ).symm
          ⟨fun w ↦ SimplicialObject.geometricRealization.ι (toSimplicialTop.obj K) Δ.unop
            (x, TopCat.uliftFunctorObjHomeo.{u} _ w),
          (SimplicialObject.geometricRealization.ι (toSimplicialTop.obj K) Δ.unop).continuous.comp
            (continuous_const.prodMk (TopCat.uliftFunctorObjHomeo.{u} _).continuous)⟩
      naturality Δ Δ' θ := by
        ext x; apply (TopCat.toSSetObjEquiv _ Δ').injective; ext w
        exact SimplicialObject.geometricRealization.ι_map (toSimplicialTop.obj K) θ.unop x
          (TopCat.uliftFunctorObjHomeo.{u} _ w) }

private theorem geometricRealizationInv_toTopObjMk (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    geometricRealizationInv K (toTopObjMk x w) =
      SimplicialObject.geometricRealization.ι (toSimplicialTop.obj K) ⦋n⦌
        (x, TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌) w) := by
  rw [apply_toTopObjMk, geometricRealizationInv, Equiv.apply_symm_apply]
  change (TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm _)) w = _
  rw [Equiv.apply_symm_apply]; rfl

/-- Canonical isomorphism `geometricRealization (SSet.toSimplicialTop.obj K) ≅ |K|` in `TopCat`. -/
def geometricRealizationIso (K : SSet.{u}) :
    SimplicialObject.geometricRealization (toSimplicialTop.obj K) ≅ |K| where
  hom := geometricRealizationHom K
  inv := geometricRealizationInv K
  hom_inv_id := by
    ext k x t
    induction k using SimplexCategory.rec with | _ n =>
    exact (geometricRealizationInv_toTopObjMk K x
      ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌)).symm t)).trans
      (congrArg (fun t' ↦ SimplicialObject.geometricRealization.ι (toSimplicialTop.obj K) ⦋n⦌
        (x, t')) ((TopCat.uliftFunctorObjHomeo.{u} _).apply_symm_apply t))
  inv_hom_id := by
    apply toTop_hom_ext; intro n x w
    exact (congrArg (geometricRealizationHom K)
      (geometricRealizationInv_toTopObjMk K x w)).trans
      (congrArg (toTopObjMk x)
        ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌)).symm_apply_apply w))

/-- Forward map `(geometricRealizationIso K).hom` sends `ι (toSimplicialTop.obj K) ⦋n⦌ (x, t)`
to `toTopObjMk x (uliftFunctorObjHomeo.symm t)`. -/
@[simp] theorem geometricRealizationIso_hom_ι (K : SSet.{u}) (n : ℕ) (x : K _⦋n⦌)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    dsimp% (geometricRealizationIso K).hom
        (SimplicialObject.geometricRealization.ι (toSimplicialTop.obj K) ⦋n⦌ (x, t)) =
      toTopObjMk (X := K) x
        ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌)).symm t) := (rfl)

/-- Inverse map `(geometricRealizationIso K).inv` sends `toTopObjMk x w` to
`ι (toSimplicialTop.obj K) ⦋n⦌ (x, uliftFunctorObjHomeo w)`. -/
@[simp] theorem geometricRealizationIso_inv_toTopObjMk (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (geometricRealizationIso K).inv (toTopObjMk x w) =
      SimplicialObject.geometricRealization.ι (toSimplicialTop.obj K) ⦋n⦌
        (x, TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌) w) :=
  geometricRealizationInv_toTopObjMk K x w

/-- Forward map `(geometricRealizationIso K).hom` sends `vertex (toSimplicialTop.obj K) x` to
`toTopObjMk x default`. -/
@[simp] theorem geometricRealizationIso_hom_vertex (K : SSet.{u}) (x : K _⦋0⦌) :
    dsimp% (geometricRealizationIso K).hom
        (SimplicialObject.geometricRealization.vertex (toSimplicialTop.obj K) x) =
      toTopObjMk (X := K) x default :=
  (geometricRealizationIso_hom_ι K 0 x default).trans
    (congrArg (toTopObjMk (X := K) x) (Subsingleton.elim _ _))

/-- Natural isomorphism `SSet.toSimplicialTop ⋙ geometricRealizationFunctor ≅ SSet.toTop`. -/
@[expose] def toSimplicialTopCompGeometricRealizationIso :
    toSimplicialTop.{u} ⋙ SimplicialObject.geometricRealizationFunctor.{u} ≅ SSet.toTop.{u} :=
  NatIso.ofComponents geometricRealizationIso fun {K L} f ↦
    SimplicialObject.geometricRealization.hom_ext fun k x t ↦ by
      induction k using SimplexCategory.rec with | _ n =>
      exact (toTop_map_toTopObjMk f x
        ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌)).symm t)).symm

/-- Component `hom.app K` of `toSimplicialTopCompGeometricRealizationIso` is
`(geometricRealizationIso K).hom`. -/
@[simp] theorem toSimplicialTopCompGeometricRealizationIso_hom_app (K : SSet.{u}) :
    toSimplicialTopCompGeometricRealizationIso.hom.app K = (geometricRealizationIso K).hom := rfl

/-- Component `inv.app K` of `toSimplicialTopCompGeometricRealizationIso` is
`(geometricRealizationIso K).inv`. -/
@[simp] theorem toSimplicialTopCompGeometricRealizationIso_inv_app (K : SSet.{u}) :
    toSimplicialTopCompGeometricRealizationIso.inv.app K = (geometricRealizationIso K).inv := rfl

end SSet

namespace CategoryTheory.SimplicialObject

/-- The range of `X.σ i` equals the fixed-point set of `X.σ i ∘ X.δ i.castSucc`. -/
theorem range_σ_eq_setOf_σ_δ_castSucc (X : SimplicialObject TopCat.{u}) {n : ℕ}
    (i : Fin (n + 1)) :
    Set.range (X.σ i) = {y : X _⦋n + 1⦌ | X.σ i (X.δ i.castSucc y) = y} := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨X.δ i.castSucc y, hy⟩⟩
  subst hx; change X.σ i ((X.σ i ≫ X.δ i.castSucc) x) = X.σ i x
  rw [X.δ_comp_σ_self, ConcreteCategory.id_apply]

/-- The range of `X.σ i` also equals the fixed-point set of `X.σ i ∘ X.δ i.succ`. -/
theorem range_σ_eq_setOf_σ_δ_succ (X : SimplicialObject TopCat.{u}) {n : ℕ} (i : Fin (n + 1)) :
    Set.range (X.σ i) = {y : X _⦋n + 1⦌ | X.σ i (X.δ i.succ y) = y} := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨X.δ i.succ y, hy⟩⟩
  subst hx; change X.σ i ((X.σ i ≫ X.δ i.succ) x) = X.σ i x
  rw [X.δ_comp_σ_succ, ConcreteCategory.id_apply]

/-- Whenever `X _⦋n + 1⦌` is Hausdorff, `X.σ i : X _⦋n⦌ ⟶ X _⦋n + 1⦌` is a closed embedding. -/
theorem isClosedEmbedding_σ_of_t2Space (X : SimplicialObject TopCat.{u}) {n : ℕ}
    (i : Fin (n + 1)) [T2Space (X _⦋n + 1⦌)] : Topology.IsClosedEmbedding (X.σ i) :=
  ⟨X.isEmbedding_σ i, X.range_σ_eq_setOf_σ_δ_castSucc i ▸
    isClosed_eq ((X.σ i).hom.continuous.comp (X.δ i.castSucc).hom.continuous) continuous_id⟩

/-- A simplicial space `X` has closed degeneracies if every `X.σ i` is a closed embedding. -/
class HasClosedDegeneracies (X : SimplicialObject TopCat.{u}) : Prop where
  /-- Closedness of each degeneracy embedding `X.σ i`. -/
  isClosedEmbedding_σ : ∀ {n : ℕ} (i : Fin (n + 1)), Topology.IsClosedEmbedding (X.σ i)

/-- Characterization of `HasClosedDegeneracies X` as closed embedding of every `X.σ i`. -/
@[simp, grind =] theorem hasClosedDegeneracies_iff (X : SimplicialObject TopCat.{u}) :
    X.HasClosedDegeneracies ↔
      ∀ (n : ℕ) (i : Fin (n + 1)), Topology.IsClosedEmbedding (X.σ i) :=
  ⟨fun h _ i ↦ h.isClosedEmbedding_σ i, fun h ↦ ⟨fun i ↦ h _ i⟩⟩

/-- A simplicial space `X` has open degeneracies if every `X.σ i` is an open embedding. -/
class HasOpenDegeneracies (X : SimplicialObject TopCat.{u}) : Prop where
  /-- Openness of each degeneracy embedding `X.σ i`. -/
  isOpenEmbedding_σ : ∀ {n : ℕ} (i : Fin (n + 1)), Topology.IsOpenEmbedding (X.σ i)

/-- Characterization of `HasOpenDegeneracies X` as open embedding of every `X.σ i`. -/
@[simp, grind =] theorem hasOpenDegeneracies_iff (X : SimplicialObject TopCat.{u}) :
    X.HasOpenDegeneracies ↔
      ∀ (n : ℕ) (i : Fin (n + 1)), Topology.IsOpenEmbedding (X.σ i) :=
  ⟨fun h _ i ↦ h.isOpenEmbedding_σ i, fun h ↦ ⟨fun i ↦ h _ i⟩⟩

/-- A simplicial space `X` has clopen degeneracies if it has both closed and open degeneracies. -/
class HasClopenDegeneracies (X : SimplicialObject TopCat.{u}) : Prop
    extends X.HasClosedDegeneracies, X.HasOpenDegeneracies

/-- Characterization of `HasClopenDegeneracies X` as the conjunction of closed and open
degeneracies. -/
@[simp, grind =] theorem hasClopenDegeneracies_iff (X : SimplicialObject TopCat.{u}) :
    X.HasClopenDegeneracies ↔ X.HasClosedDegeneracies ∧ X.HasOpenDegeneracies :=
  ⟨fun h ↦ ⟨h.toHasClosedDegeneracies, h.toHasOpenDegeneracies⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- The degenerate locus `D_n(X) ⊆ X _⦋n⦌`: `∅` in degree `0` and `⋃ i, Set.range (X.σ i)` in
degree `n + 1`. -/
@[expose] def degenerateSet (X : SimplicialObject TopCat.{u}) (n : ℕ) : Set (X _⦋n⦌) :=
  match n with
  | 0 => ∅
  | m + 1 => ⋃ i : Fin (m + 1), Set.range (X.σ i)

/-- Definitional recursion formula for `CategoryTheory.SimplicialObject.degenerateSet`. -/
theorem degenerateSet_def (X : SimplicialObject TopCat.{u}) (n : ℕ) :
    X.degenerateSet n = match n with
      | 0 => ∅
      | m + 1 => ⋃ i : Fin (m + 1), Set.range (X.σ i) := rfl

/-- The degree-`0` degenerate locus `X.degenerateSet 0` is empty. -/
@[simp, grind =]
theorem degenerateSet_zero (X : SimplicialObject TopCat.{u}) : X.degenerateSet 0 = ∅ := rfl

/-- The degree-`(n + 1)` degenerate locus is the union of ranges `Set.range (X.σ i)`. -/
@[simp, grind =] theorem degenerateSet_succ (X : SimplicialObject TopCat.{u}) (n : ℕ) :
    X.degenerateSet (n + 1) = ⋃ i : Fin (n + 1), Set.range (X.σ i) := rfl

/-- Membership in `X.degenerateSet (n + 1)` iff `y = X.σ i x` for some `i` and `x`. -/
@[grind =]
theorem mem_degenerateSet_succ_iff (X : SimplicialObject TopCat.{u}) {n : ℕ} (y : X _⦋n + 1⦌) :
    y ∈ X.degenerateSet (n + 1) ↔ ∃ (i : Fin (n + 1)) (x : X _⦋n⦌), X.σ i x = y := by simp

/-- The nondegenerate locus `N_n(X) = (D_n(X))ᶜ ⊆ X _⦋n⦌` of a simplicial space `X`. -/
@[expose] def nonDegenerateSet (X : SimplicialObject TopCat.{u}) (n : ℕ) : Set (X _⦋n⦌) :=
  (X.degenerateSet n)ᶜ

/-- Definitional complement formula for `CategoryTheory.SimplicialObject.nonDegenerateSet`. -/
theorem nonDegenerateSet_def (X : SimplicialObject TopCat.{u}) (n : ℕ) :
    X.nonDegenerateSet n = (X.degenerateSet n)ᶜ := rfl

/-- The degree-`0` nondegenerate locus `X.nonDegenerateSet 0` is `Set.univ`. -/
@[simp, grind =] theorem nonDegenerateSet_zero (X : SimplicialObject TopCat.{u}) :
    X.nonDegenerateSet 0 = Set.univ := by simp [nonDegenerateSet_def]

/-- The degree-`(n + 1)` nondegenerate locus is the complement of `⋃ i, Set.range (X.σ i)`. -/
@[simp, grind =] theorem nonDegenerateSet_succ (X : SimplicialObject TopCat.{u}) (n : ℕ) :
    X.nonDegenerateSet (n + 1) = (⋃ i : Fin (n + 1), Set.range (X.σ i))ᶜ := rfl

/-- Membership in `X.nonDegenerateSet n` iff `x ∉ X.degenerateSet n`. -/
@[simp, grind =]
theorem mem_nonDegenerateSet_iff (X : SimplicialObject TopCat.{u}) {n : ℕ} (x : X _⦋n⦌) :
    x ∈ X.nonDegenerateSet n ↔ x ∉ X.degenerateSet n := Iff.rfl

/-- Under `HasClosedDegeneracies`, `X.degenerateSet n` is closed in every degree `n`. -/
theorem isClosed_degenerateSet (X : SimplicialObject TopCat.{u}) [X.HasClosedDegeneracies]
    (n : ℕ) : IsClosed (X.degenerateSet n) := by
  cases n with
  | zero => exact isClosed_empty
  | succ n =>
    rw [X.degenerateSet_succ]
    exact isClosed_iUnion_of_finite fun i ↦
      (HasClosedDegeneracies.isClosedEmbedding_σ (X := X) i).isClosed_range

/-- Under `HasClosedDegeneracies`, `X.nonDegenerateSet n` is open in every degree `n`. -/
theorem isOpen_nonDegenerateSet (X : SimplicialObject TopCat.{u}) [X.HasClosedDegeneracies]
    (n : ℕ) : IsOpen (X.nonDegenerateSet n) := (isClosed_degenerateSet X n).isOpen_compl

/-- Under `HasOpenDegeneracies`, `X.degenerateSet n` is open in every degree `n`. -/
theorem isOpen_degenerateSet (X : SimplicialObject TopCat.{u}) [X.HasOpenDegeneracies] (n : ℕ) :
    IsOpen (X.degenerateSet n) := by
  cases n with
  | zero => exact isOpen_empty
  | succ n =>
    rw [X.degenerateSet_succ]
    exact isOpen_iUnion fun i ↦
      (HasOpenDegeneracies.isOpenEmbedding_σ (X := X) i).isOpen_range

/-- Under `HasOpenDegeneracies`, `X.nonDegenerateSet n` is closed in every degree `n`. -/
theorem isClosed_nonDegenerateSet (X : SimplicialObject TopCat.{u}) [X.HasOpenDegeneracies]
    (n : ℕ) : IsClosed (X.nonDegenerateSet n) := isClosed_compl_iff.mpr (isOpen_degenerateSet X n)

/-- Under `HasClopenDegeneracies`, `X.degenerateSet n` is clopen in every degree `n`. -/
theorem isClopen_degenerateSet (X : SimplicialObject TopCat.{u}) [X.HasClopenDegeneracies]
    (n : ℕ) : IsClopen (X.degenerateSet n) :=
  ⟨isClosed_degenerateSet X n, isOpen_degenerateSet X n⟩

/-- Under `HasClopenDegeneracies`, `X.nonDegenerateSet n` is clopen in every degree `n`. -/
theorem isClopen_nonDegenerateSet (X : SimplicialObject TopCat.{u}) [X.HasClopenDegeneracies]
    (n : ℕ) : IsClopen (X.nonDegenerateSet n) := (isClopen_degenerateSet X n).compl

/-- Every simplicial space with Hausdorff positive-degree levels `X _⦋n + 1⦌` has closed
degeneracies. -/
instance instHasClosedDegeneraciesOfT2Space (X : SimplicialObject TopCat.{u})
    [∀ n : ℕ, T2Space (X _⦋n + 1⦌)] : X.HasClosedDegeneracies where
  isClosedEmbedding_σ i := X.isClosedEmbedding_σ_of_t2Space i

/-- For an étale topological category `C` with Hausdorff arrow space `Quiver.Total C`, the
topological nerve `TauCeti.topologicalNerve C` has clopen degeneracies. -/
instance instHasClopenDegeneraciesTopologicalNerve (C : Type u) [Category.{v} C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsTopologicalCategory C] [IsEtaleCategory C] [T2Space (Quiver.Total C)] :
    HasClopenDegeneracies (TauCeti.topologicalNerve C) where
  isClosedEmbedding_σ i := TauCeti.isClosedEmbedding_topologicalNerve_σ
    (IsTopologicalCategory.isClosedEmbedding_unit (C := C)).isClosed_range i
  isOpenEmbedding_σ i := TauCeti.isOpenEmbedding_topologicalNerve_σ
    (IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory (C := C)).isOpen_range i

private def pairSlice {A : Type u} [TopologicalSpace A] (a₀ : A) :
    C(A, (TauCeti.topologicalNerve (Codiscrete A)) _⦋1⦌) where
  toFun a := (TauCeti.PairGroupoid.nerveHomeomorph A 1).symm fun i ↦ if i = 0 then a₀ else a
  continuous_toFun :=
    (TauCeti.PairGroupoid.nerveHomeomorph A 1).symm.continuous.comp <|
      continuous_pi fun i ↦ by by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop

private theorem pairSlice_mem_range_σ_iff {A : Type u} [TopologicalSpace A] (a₀ a : A) :
    pairSlice a₀ a ∈
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) (0 : Fin 1)) ↔
      a = a₀ := by
  let e := TauCeti.PairGroupoid.nerveHomeomorph A 1
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ha ↦ ?_⟩
  · have hx' : e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x) =
        fun i ↦ if i = 0 then a₀ else a := (congrArg e hx).trans (e.apply_symm_apply _)
    have h01 : e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x) 0 =
        e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x) 1 := rfl
    rw [hx'] at h01; exact h01.symm
  · subst ha
    let x₀ : (TauCeti.topologicalNerve (Codiscrete A)) _⦋0⦌ :=
      ComposableArrows.mk₀ (Codiscrete.mk a)
    refine ⟨x₀, e.injective ?_⟩
    change e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x₀) =
      e (e.symm fun i ↦ if i = 0 then a else a)
    rw [e.apply_symm_apply]; ext i; fin_cases i <;> rfl

/-- `TauCeti.topologicalNerve (Codiscrete ℝ)` has closed degeneracies because each positive level
`ComposableArrows (Codiscrete ℝ) (n + 1) ≃ₜ (Fin (n + 2) → ℝ)` is Hausdorff. -/
theorem hasClosedDegeneracies_topologicalNerve_codiscrete_real :
    HasClosedDegeneracies (TauCeti.topologicalNerve (Codiscrete ℝ)) := by
  have : ∀ n : ℕ, T2Space ((TauCeti.topologicalNerve (Codiscrete ℝ)) _⦋n + 1⦌) := fun n ↦
    (TauCeti.PairGroupoid.nerveHomeomorph ℝ (n + 1)).isEmbedding.t2Space
  infer_instance

/-- `TauCeti.topologicalNerve (Codiscrete ℝ)` does not have open degeneracies, because the diagonal
`{(x, x) | x ∈ ℝ} ⊆ ℝ²` pulls back along `r ↦ (0, r)` to `{0}`, which is not open in `ℝ`. -/
theorem not_hasOpenDegeneracies_topologicalNerve_codiscrete_real :
    ¬ HasOpenDegeneracies (TauCeti.topologicalNerve (Codiscrete ℝ)) := by
  intro hOpen
  have hopen : IsOpen (pairSlice (0 : ℝ) ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete ℝ)) (0 : Fin 1))) :=
    (hOpen.isOpenEmbedding_σ 0).isOpen_range.preimage (pairSlice (0 : ℝ)).continuous
  have hpre : pairSlice (0 : ℝ) ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete ℝ)) (0 : Fin 1)) =
      {(0 : ℝ)} := Set.ext fun r ↦ pairSlice_mem_range_σ_iff 0 r
  rw [hpre] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- For the indiscrete two-point space `TopCat.trivial.obj Bool`, the pair-groupoid nerve
`TauCeti.topologicalNerve (Codiscrete (TopCat.trivial.obj Bool))` does not have closed
degeneracies, because `{false}` is not closed in the indiscrete topology on `Bool`. -/
theorem not_hasClosedDegeneracies_topologicalNerve_trivial_bool :
    ¬ HasClosedDegeneracies
      (TauCeti.topologicalNerve (Codiscrete (TopCat.trivial.obj Bool))) := by
  intro hClosed
  let B := TopCat.trivial.obj Bool
  let b₀ : B := false
  let b₁ : B := true
  have hcl : IsClosed (pairSlice b₀ ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete B)) (0 : Fin 1))) :=
    (hClosed.isClosedEmbedding_σ 0).isClosed_range.preimage (pairSlice b₀).continuous
  have hpre : pairSlice b₀ ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete B)) (0 : Fin 1)) =
      {b₀} := Set.ext fun b ↦ pairSlice_mem_range_σ_iff b₀ b
  rw [hpre] at hcl
  have : IndiscreteTopology B := ⟨rfl⟩
  rcases (IndiscreteTopology.isOpen_iff _).mp hcl.isOpen_compl with hEmpty | hUniv
  · exact Set.eq_empty_iff_forall_notMem.mp hEmpty b₁ Bool.false_ne_true.symm
  · have hb₀ : b₀ ∈ ({b₀}ᶜ : Set B) := hUniv ▸ Set.mem_univ b₀
    exact hb₀ rfl

/-- Existential non-vacuity and separation witness: a simplicial space with `Nontrivial`
`0`-simplices that has closed degeneracies yet does not have open degeneracies. -/
theorem exists_nontrivial_hasClosedDegeneracies_not_hasOpenDegeneracies :
    ∃ X : SimplicialObject TopCat.{0},
      Nontrivial (X _⦋0⦌) ∧ X.HasClosedDegeneracies ∧ ¬ X.HasOpenDegeneracies :=
  ⟨TauCeti.topologicalNerve (Codiscrete ℝ),
    ((ComposableArrows.zeroHomeomorphOfIsTopologicalCategory (Codiscrete ℝ)).trans
      (TauCeti.PairGroupoid.objectHomeomorph ℝ)).toEquiv.nontrivial,
    hasClosedDegeneracies_topologicalNerve_codiscrete_real,
    not_hasOpenDegeneracies_topologicalNerve_codiscrete_real⟩

/-- Existential negative witness: a simplicial space with `Nontrivial` `0`-simplices that fails
to have closed degeneracies. -/
theorem exists_nontrivial_not_hasClosedDegeneracies :
    ∃ X : SimplicialObject TopCat.{0},
      Nontrivial (X _⦋0⦌) ∧ ¬ X.HasClosedDegeneracies := by
  have : Nontrivial (TopCat.trivial.obj Bool) := inferInstanceAs (Nontrivial Bool)
  exact ⟨TauCeti.topologicalNerve (Codiscrete (TopCat.trivial.obj Bool)),
    ((ComposableArrows.zeroHomeomorphOfIsTopologicalCategory
      (Codiscrete (TopCat.trivial.obj Bool))).trans
      (TauCeti.PairGroupoid.objectHomeomorph (TopCat.trivial.obj Bool))).toEquiv.nontrivial,
    not_hasClosedDegeneracies_topologicalNerve_trivial_bool⟩

end CategoryTheory.SimplicialObject

namespace SSet

/-- The degenerate locus of `SSet.toSimplicialTop.obj K` coincides with `K.degenerate n`. -/
@[simp, grind =] theorem degenerateSet_toSimplicialTop (K : SSet.{u}) (n : ℕ) :
    dsimp% (toSimplicialTop.obj K).degenerateSet n = K.degenerate n := by
  cases n with
  | zero => exact K.degenerate_zero.symm
  | succ n => rw [SimplicialObject.degenerateSet_succ, K.degenerate_eq_iUnion_range_σ]; rfl

/-- The nondegenerate locus of `SSet.toSimplicialTop.obj K` coincides with `K.nonDegenerate n`. -/
@[simp, grind =] theorem nonDegenerateSet_toSimplicialTop (K : SSet.{u}) (n : ℕ) :
    dsimp% (toSimplicialTop.obj K).nonDegenerateSet n = K.nonDegenerate n :=
  congrArg compl (degenerateSet_toSimplicialTop K n)

/-- Every discrete simplicial space `SSet.toSimplicialTop.obj K` has clopen degeneracies. -/
instance instHasClopenDegeneraciesToSimplicialTop (K : SSet.{u}) :
    SimplicialObject.HasClopenDegeneracies (toSimplicialTop.obj K) where
  isClosedEmbedding_σ {n} i :=
    have : DiscreteTopology ((toSimplicialTop.obj K) _⦋n + 1⦌) :=
      inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (K _⦋n + 1⦌)))
    ⟨(toSimplicialTop.obj K).isEmbedding_σ i, isClosed_discrete _⟩
  isOpenEmbedding_σ {n} i :=
    have : DiscreteTopology ((toSimplicialTop.obj K) _⦋n + 1⦌) :=
      inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (K _⦋n + 1⦌)))
    ⟨(toSimplicialTop.obj K).isEmbedding_σ i, isOpen_discrete _⟩

end SSet
