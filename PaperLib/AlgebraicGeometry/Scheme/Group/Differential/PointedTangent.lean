module

public import PaperLib.AlgebraicGeometry.Scheme.Group.Differential.Invariant
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic

import Mathlib.Algebra.Module.SpanRankOperations

/-!
# Pointed Zariski Tangent Spaces, Stalk Maps, and Identity Differentials `Lie(G)`

Over an arbitrary base field `K`, for any pointed `K`-scheme `(X, x₀)`
(`x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X`), we extract the closed base point
`PaperLib.AlgebraicGeometry.pointedBasePoint x₀`, identify its residue field with `K` via
`PaperLib.AlgebraicGeometry.pointedResidueFieldRingEquiv x₀ : κ(x₀) ≃+* K`, and equip
`PaperLib.AlgebraicGeometry.PointedCotangentSpace x₀` and
`PaperLib.AlgebraicGeometry.PointedTangentSpace x₀` with `K`-vector space structures and canonical
`K`-linear duality `PaperLib.AlgebraicGeometry.pointedTangentEval`.

Using the pointed stalk algebra homomorphisms
`PaperLib.AlgebraicGeometry.pointedStalkBaseRingHom`,
`PaperLib.AlgebraicGeometry.pointedStalkEval`, and `PaperLib.AlgebraicGeometry.pointedStalkMap`, we
construct the contravariant cotangent differential `PaperLib.AlgebraicGeometry.pointedCotangentMap`
and covariant tangent differential `PaperLib.AlgebraicGeometry.pointedTangentMap`, together with
their specialization `PaperLib.AlgebraicGeometry.lieMap` on
`PaperLib.AlgebraicGeometry.LieCotangentSpace` and `PaperLib.AlgebraicGeometry.LieTangentSpace`.

## Main definitions

* `PaperLib.AlgebraicGeometry.pointedBasePoint`,
  `PaperLib.AlgebraicGeometry.pointedResidueFieldRingEquiv`,
  `PaperLib.AlgebraicGeometry.PointedCotangentSpace`,
  `PaperLib.AlgebraicGeometry.PointedTangentSpace`,
  `PaperLib.AlgebraicGeometry.pointedCotangentLinearEquiv`,
  `PaperLib.AlgebraicGeometry.pointedTangentLinearEquiv`,
  `PaperLib.AlgebraicGeometry.pointedTangentEval`,
  `PaperLib.AlgebraicGeometry.LieCotangentSpace`,
  `PaperLib.AlgebraicGeometry.LieTangentSpace`: pointed Zariski cotangent and tangent spaces,
  `K`-vector space duality, and identity tangent spaces `Lie(G)`.
* `PaperLib.AlgebraicGeometry.pointedStalkBaseRingHom`,
  `PaperLib.AlgebraicGeometry.pointedStalkEval`,
  `PaperLib.AlgebraicGeometry.pointedStalkMap`,
  `PaperLib.AlgebraicGeometry.pointedCotangentMap`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap`,
  `PaperLib.AlgebraicGeometry.pointedTangentCongr`,
  `PaperLib.AlgebraicGeometry.lieMap`: pointed stalk maps and functorial tangent differentials.

## Main results

* `PaperLib.AlgebraicGeometry.hom_pointedBasePoint`,
  `PaperLib.AlgebraicGeometry.isClosed_singleton_pointedBasePoint`,
  `PaperLib.AlgebraicGeometry.pointedResidueFieldRingEquiv_residue`: closed-point fiber and
  residue-field evaluation properties.
* `PaperLib.AlgebraicGeometry.rank_pointedCotangentSpace_eq`,
  `PaperLib.AlgebraicGeometry.rank_pointedTangentSpace_eq`,
  `PaperLib.AlgebraicGeometry.pointedTangentSpace_ext`: rank invariance and `K`-linear duality
  extensionality.
* `PaperLib.AlgebraicGeometry.stalkClosedPointTo_comp_pointedStalkBaseRingHom`,
  `PaperLib.AlgebraicGeometry.pointedStalkMap_id`,
  `PaperLib.AlgebraicGeometry.pointedStalkMap_comp`,
  `PaperLib.AlgebraicGeometry.pointedCotangentMap_id`,
  `PaperLib.AlgebraicGeometry.pointedCotangentMap_comp`,
  `PaperLib.AlgebraicGeometry.pointedTangentEval_pointedTangentMap`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap_id`,
  `PaperLib.AlgebraicGeometry.pointedTangentMap_comp`,
  `PaperLib.AlgebraicGeometry.lieMap_id`,
  `PaperLib.AlgebraicGeometry.lieMap_comp`: functoriality and adjointness of tangent maps.

## References

* A. Grothendieck, *Éléments de géométrie algébrique : IV. Étude locale des schémas et des
  morphismes de schémas, Quatrième partie*, Publ. Math. IHÉS 32 (1967), §17.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979.
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Vieweg+Teubner, 2010.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace PaperLib

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

universe u

/-! ### Part 1: Pointed `K`-schemes, `K`-cotangent/tangent spaces, and `Lie(G)` -/

section PointedTangent

variable {K : Type u} [Field K] {X Y Z : Over (Spec (.of K))}

/-- The underlying point `x₀(pt) ∈ X` of a `K`-rational section `x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X`.
-/
@[expose] noncomputable def pointedBasePoint (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : X.left :=
  x₀.left (IsLocalRing.closedPoint K)

/-- Explicit unfolding equation for `pointedBasePoint`. -/
theorem pointedBasePoint_def (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointedBasePoint x₀ = x₀.left (IsLocalRing.closedPoint K) := rfl

/-- The structure morphism sends `pointedBasePoint x₀` to the closed point of `Spec K`. -/
@[simp, grind =]
theorem hom_pointedBasePoint (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    X.hom (pointedBasePoint x₀) = IsLocalRing.closedPoint K :=
  TauCeti.AlgebraicGeometry.section_apply (Over.w x₀) (IsLocalRing.closedPoint K)

/-- The base point `pointedBasePoint x₀` of any `K`-rational point is closed in `X.left`. -/
theorem isClosed_singleton_pointedBasePoint (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsClosed ({pointedBasePoint x₀} : Set X.left) :=
  TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (Over.w x₀)

/-- The base point of the identity section of `Spec K` is `IsLocalRing.closedPoint K`. -/
@[simp, grind =]
theorem pointedBasePoint_id :
    pointedBasePoint (𝟙 (𝟙_ (Over (Spec (.of K))))) = IsLocalRing.closedPoint K := rfl

/-- Pushforward of `pointedBasePoint` along a morphism `f : X ⟶ Y` over `Spec K`. -/
@[simp, grind =]
theorem pointedBasePoint_comp (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (f : X ⟶ Y) :
    pointedBasePoint (x₀ ≫ f) = f.left (pointedBasePoint x₀) := rfl

/-- Canonical ring isomorphism `κ(x₀) ≃+* K` induced by evaluation along `x₀`. -/
noncomputable def pointedResidueFieldRingEquiv (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀)) ≃+* K :=
  TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection (Over.w x₀)

/-- Explicit unfolding equation for `pointedResidueFieldRingEquiv`. -/
theorem pointedResidueFieldRingEquiv_def (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointedResidueFieldRingEquiv x₀ =
      TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection (Over.w x₀) := by
  unfold pointedResidueFieldRingEquiv; rfl

/-- Applying `pointedResidueFieldRingEquiv x₀` to the residue class of a stalk element computes
`Scheme.stalkClosedPointTo x₀.left`. -/
@[simp, grind =]
theorem pointedResidueFieldRingEquiv_residue (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (a : X.left.presheaf.stalk (pointedBasePoint x₀)) :
    pointedResidueFieldRingEquiv x₀ (IsLocalRing.residue _ a) =
      Scheme.stalkClosedPointTo x₀.left a := by
  refine (congrArg (· (IsLocalRing.residue _ a)) (pointedResidueFieldRingEquiv_def x₀)).trans ?_
  refine (TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection_apply (Over.w x₀) _).trans ?_
  exact ConcreteCategory.congr_hom
    (Scheme.residue_descResidueField (Scheme.stalkClosedPointTo x₀.left)) a

/-- Ground-field Zariski cotangent space `𝔪_{x₀} / 𝔪_{x₀}²` of a pointed `K`-scheme `(X, x₀)`. -/
def PointedCotangentSpace (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Type u :=
  TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X.left (pointedBasePoint x₀)

/-- Additive commutative group structure on `PointedCotangentSpace x₀`. -/
noncomputable instance instAddCommGroupPointedCotangentSpace
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : AddCommGroup (PointedCotangentSpace x₀) :=
  inferInstanceAs
    (AddCommGroup (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X.left (pointedBasePoint x₀)))

/-- Residue-field `κ(x₀)`-module structure on `PointedCotangentSpace x₀`. -/
noncomputable instance instModuleResidueFieldPointedCotangentSpace
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    Module (IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀)))
      (PointedCotangentSpace x₀) :=
  inferInstanceAs (Module (IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀)))
    (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X.left (pointedBasePoint x₀)))

/-- Ground-field `K`-vector space structure on `PointedCotangentSpace x₀` via
`pointedResidueFieldRingEquiv x₀`. -/
noncomputable instance instModuleFieldPointedCotangentSpace
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Module K (PointedCotangentSpace x₀) :=
  Module.compHom (PointedCotangentSpace x₀) (pointedResidueFieldRingEquiv x₀).symm.toRingHom

/-- Ground-field Zariski tangent space `T_{x₀} X` of a pointed `K`-scheme `(X, x₀)`. -/
def PointedTangentSpace (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Type u :=
  TauCeti.AlgebraicGeometry.ZariskiTangentSpace X.left (pointedBasePoint x₀)

/-- Additive commutative group structure on `PointedTangentSpace x₀`. -/
noncomputable instance instAddCommGroupPointedTangentSpace
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : AddCommGroup (PointedTangentSpace x₀) :=
  inferInstanceAs
    (AddCommGroup (TauCeti.AlgebraicGeometry.ZariskiTangentSpace X.left (pointedBasePoint x₀)))

/-- Residue-field `κ(x₀)`-module structure on `PointedTangentSpace x₀`. -/
noncomputable instance instModuleResidueFieldPointedTangentSpace
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    Module (IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀)))
      (PointedTangentSpace x₀) :=
  inferInstanceAs (Module (IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀)))
    (TauCeti.AlgebraicGeometry.ZariskiTangentSpace X.left (pointedBasePoint x₀)))

/-- Ground-field `K`-vector space structure on `PointedTangentSpace x₀` via
`pointedResidueFieldRingEquiv x₀`. -/
noncomputable instance instModuleFieldPointedTangentSpace
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Module K (PointedTangentSpace x₀) :=
  Module.compHom (PointedTangentSpace x₀) (pointedResidueFieldRingEquiv x₀).symm.toRingHom

/-- Canonical `κ(x₀)`-linear equivalence of `PointedCotangentSpace x₀` with the underlying Zariski
cotangent space. -/
noncomputable def pointedCotangentLinearEquiv (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    PointedCotangentSpace x₀ ≃ₗ[
      IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀))]
      TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X.left (pointedBasePoint x₀) :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical `κ(x₀)`-linear equivalence of `PointedTangentSpace x₀` with the underlying Zariski
tangent space. -/
noncomputable def pointedTangentLinearEquiv (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    PointedTangentSpace x₀ ≃ₗ[
      IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀))]
      TauCeti.AlgebraicGeometry.ZariskiTangentSpace X.left (pointedBasePoint x₀) :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Scalar multiplication by `c : K` on `PointedCotangentSpace x₀` acts via
`(pointedResidueFieldRingEquiv x₀).symm c`. -/
theorem pointedCotangentSpace_smul_def (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (c : K) (ω : PointedCotangentSpace x₀) :
    c • ω = (pointedResidueFieldRingEquiv x₀).symm c • ω := rfl

/-- Scalar multiplication by `c : K` on `PointedTangentSpace x₀` acts via
`(pointedResidueFieldRingEquiv x₀).symm c`. -/
theorem pointedTangentSpace_smul_def (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (c : K) (v : PointedTangentSpace x₀) :
    c • v = (pointedResidueFieldRingEquiv x₀).symm c • v := rfl

/-- Semilinearity of `pointedCotangentLinearEquiv x₀` with respect to ground-field scaling. -/
@[simp, grind =]
theorem pointedCotangentLinearEquiv_smul_field (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (c : K) (ω : PointedCotangentSpace x₀) :
    pointedCotangentLinearEquiv x₀ (c • ω) =
      (pointedResidueFieldRingEquiv x₀).symm c • pointedCotangentLinearEquiv x₀ ω := by
  rw [pointedCotangentSpace_smul_def, map_smul]

/-- Semilinearity of `pointedTangentLinearEquiv x₀` with respect to ground-field scaling. -/
@[simp, grind =]
theorem pointedTangentLinearEquiv_smul_field (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (c : K) (v : PointedTangentSpace x₀) :
    pointedTangentLinearEquiv x₀ (c • v) =
      (pointedResidueFieldRingEquiv x₀).symm c • pointedTangentLinearEquiv x₀ v := by
  rw [pointedTangentSpace_smul_def, map_smul]

/-- The `K`-dimension (cardinal rank) of `PointedCotangentSpace x₀` equals the `κ(x₀)`-dimension of
the underlying Zariski cotangent space. -/
theorem rank_pointedCotangentSpace_eq (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    Module.rank K (PointedCotangentSpace x₀) =
      Module.rank (IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀)))
        (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X.left (pointedBasePoint x₀)) := by
  simpa only [Cardinal.lift_id] using lift_rank_eq_of_equiv_equiv
    (pointedResidueFieldRingEquiv x₀).symm (pointedCotangentLinearEquiv x₀).toAddEquiv
    (pointedResidueFieldRingEquiv x₀).symm.bijective
    (fun c ω ↦ pointedCotangentLinearEquiv_smul_field x₀ c ω)

/-- The `K`-dimension (cardinal rank) of `PointedTangentSpace x₀` equals the `κ(x₀)`-dimension of
the underlying Zariski tangent space. -/
theorem rank_pointedTangentSpace_eq (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    Module.rank K (PointedTangentSpace x₀) =
      Module.rank (IsLocalRing.ResidueField (X.left.presheaf.stalk (pointedBasePoint x₀)))
        (TauCeti.AlgebraicGeometry.ZariskiTangentSpace X.left (pointedBasePoint x₀)) := by
  simpa only [Cardinal.lift_id] using lift_rank_eq_of_equiv_equiv
    (pointedResidueFieldRingEquiv x₀).symm (pointedTangentLinearEquiv x₀).toAddEquiv
    (pointedResidueFieldRingEquiv x₀).symm.bijective
    (fun c v ↦ pointedTangentLinearEquiv_smul_field x₀ c v)

/-- Canonical `K`-linear duality isomorphism `PointedTangentSpace x₀ ≃ₗ[K]
Module.Dual K (PointedCotangentSpace x₀)`. -/
noncomputable def pointedTangentEval (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    PointedTangentSpace x₀ ≃ₗ[K] Module.Dual K (PointedCotangentSpace x₀) where
  toFun v :=
    { toFun ω := pointedResidueFieldRingEquiv x₀
        (pointedTangentLinearEquiv x₀ v (pointedCotangentLinearEquiv x₀ ω))
      map_add' _ _ := by simp
      map_smul' c ω := by simp [smul_eq_mul] }
  map_add' _ _ := by ext ω; simp
  map_smul' c v := by ext ω; simp [smul_eq_mul]
  invFun ℓ := (pointedTangentLinearEquiv x₀).symm
    { toFun ω := (pointedResidueFieldRingEquiv x₀).symm
        (ℓ ((pointedCotangentLinearEquiv x₀).symm ω))
      map_add' _ _ := by simp
      map_smul' r ω := by
        have hr : (pointedCotangentLinearEquiv x₀).symm (r • ω) =
            pointedResidueFieldRingEquiv x₀ r • (pointedCotangentLinearEquiv x₀).symm ω :=
          (pointedCotangentLinearEquiv x₀).injective (by simp)
        rw [hr, ℓ.map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, smul_eq_mul,
          RingHom.id_apply] }
  left_inv v := (pointedTangentLinearEquiv x₀).injective (by ext ω; simp)
  right_inv ℓ := by ext ω; simp

/-- Evaluation formula for the canonical `K`-linear pairing `pointedTangentEval x₀`. -/
theorem pointedTangentEval_apply (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (v : PointedTangentSpace x₀)
    (ω : PointedCotangentSpace x₀) :
    pointedTangentEval x₀ v ω =
      pointedResidueFieldRingEquiv x₀
        (pointedTangentLinearEquiv x₀ v (pointedCotangentLinearEquiv x₀ ω)) := by
  unfold pointedTangentEval; rfl

/-- Extensionality for `PointedTangentSpace x₀` via `K`-valued pairing against
`PointedCotangentSpace x₀`. -/
@[ext]
theorem pointedTangentSpace_ext {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {v₁ v₂ : PointedTangentSpace x₀}
    (h : ∀ ω : PointedCotangentSpace x₀,
      pointedTangentEval x₀ v₁ ω = pointedTangentEval x₀ v₂ ω) : v₁ = v₂ :=
  (pointedTangentEval x₀).injective (LinearMap.ext h)

/-- Cotangent space `𝔪_{e₀} / 𝔪_{e₀}²` at the identity of a monoid or group scheme `G` over `K`. -/
abbrev LieCotangentSpace (G : Over (Spec (.of K))) [MonObj G] : Type u :=
  PointedCotangentSpace η[G]

/-- Tangent space at the identity `Lie(G) := T_{e₀} G` of a monoid or group scheme `G` over `K`. -/
abbrev LieTangentSpace (G : Over (Spec (.of K))) [MonObj G] : Type u :=
  PointedTangentSpace η[G]

/-! ### Part 2: Pointed stalk algebra homomorphisms and cotangent/tangent differentials -/

/-- Structural `K`-algebra ring homomorphism `K →+* 𝒪_{X, x₀}` at the base point of `x₀`. -/
noncomputable def pointedStalkBaseRingHom (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    K →+* X.left.presheaf.stalk (pointedBasePoint x₀) :=
  let _ : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  Scheme.baseRingToStalk K X.left (pointedBasePoint x₀)

/-- Explicit evaluation of `pointedStalkBaseRingHom x₀` as a germ of `X.hom.appTop`. -/
theorem pointedStalkBaseRingHom_apply (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (c : K) :
    pointedStalkBaseRingHom x₀ c =
      X.left.presheaf.germ ⊤ (pointedBasePoint x₀) trivial
        (X.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv c)) := by
  let _ : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  unfold pointedStalkBaseRingHom
  rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  rfl

/-- Compatibility of `fromSpecStalk (pointedBasePoint x₀)` with `X.hom` and
`pointedStalkBaseRingHom x₀`. -/
theorem fromSpecStalk_pointedBasePoint_comp_hom (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    X.left.fromSpecStalk (pointedBasePoint x₀) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (pointedStalkBaseRingHom x₀)) := by
  let _ : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  exact Scheme.fromSpecStalk_comp_over K X.left (pointedBasePoint x₀)

/-- Stalk evaluation ring homomorphism `𝒪_{X, x₀} →+* K` induced by the `K`-point `x₀`. -/
noncomputable def pointedStalkEval (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    X.left.presheaf.stalk (pointedBasePoint x₀) →+* K :=
  (Scheme.stalkClosedPointTo x₀.left).hom

/-- Explicit unfolding equation for `pointedStalkEval`. -/
theorem pointedStalkEval_def (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointedStalkEval x₀ = (Scheme.stalkClosedPointTo x₀.left).hom := by
  unfold pointedStalkEval; rfl

/-- The evaluation ring homomorphism `pointedStalkEval x₀ : 𝒪_{X, x₀} →+* K` is local. -/
instance isLocalHom_pointedStalkEval (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsLocalHom (pointedStalkEval x₀) :=
  Scheme.isLocalHom_stalkClosedPointTo' x₀.left

/-- Elementwise evaluation formula for `pointedStalkEval x₀`. -/
theorem pointedStalkEval_apply (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (a : X.left.presheaf.stalk (pointedBasePoint x₀)) :
    pointedStalkEval x₀ a = Scheme.stalkClosedPointTo x₀.left a := by
  rw [pointedStalkEval_def]; rfl

/-- Evaluating the structural `K`-algebra map `pointedStalkBaseRingHom x₀` along
`pointedStalkEval x₀` is the identity on `K`. -/
@[simp, grind =]
theorem stalkClosedPointTo_comp_pointedStalkBaseRingHom
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (c : K) :
    pointedStalkEval x₀ (pointedStalkBaseRingHom x₀ c) = c := by
  rw [pointedStalkEval_apply, pointedStalkBaseRingHom_apply]
  change (X.left.presheaf.germ ⊤ (x₀.left (IsLocalRing.closedPoint (CommRingCat.of K))) trivial ≫
      Scheme.stalkClosedPointTo x₀.left) (X.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv c)) = c
  rw [Scheme.germ_stalkClosedPointTo x₀.left ⊤ trivial]
  have hsec : X.hom.appTop ≫ x₀.left.appTop = 𝟙 Γ(Spec (.of K), ⊤) :=
    (Scheme.Hom.comp_appTop x₀.left X.hom).symm.trans
      ((congrArg Scheme.Hom.appTop (Over.w x₀)).trans Scheme.Hom.id_appTop)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  change ((X.hom.appTop ≫ x₀.left.appTop) ≫ (Scheme.ΓSpecIso (.of K)).hom)
      ((Scheme.ΓSpecIso (.of K)).inv c) = c
  rw [hsec, Category.id_comp]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of K)) c

/-- The residue class of `pointedStalkBaseRingHom x₀ c` in `κ(x₀)` is
`(pointedResidueFieldRingEquiv x₀).symm c`. -/
theorem residue_pointedStalkBaseRingHom (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (c : K) :
    IsLocalRing.residue (X.left.presheaf.stalk (pointedBasePoint x₀))
      (pointedStalkBaseRingHom x₀ c) = (pointedResidueFieldRingEquiv x₀).symm c := by
  apply (pointedResidueFieldRingEquiv x₀).injective
  rw [RingEquiv.apply_symm_apply, pointedResidueFieldRingEquiv_residue]
  exact stalkClosedPointTo_comp_pointedStalkBaseRingHom x₀ c

section PointedMaps

variable {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
  {z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z}

/-- Stalk homomorphism `𝒪_{Y, y₀} ⟶ 𝒪_{X, x₀}` induced by a pointed `K`-morphism `f : X ⟶ Y` with
`x₀ ≫ f = y₀`. -/
noncomputable def pointedStalkMap (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) :
    Y.left.presheaf.stalk (pointedBasePoint y₀) ⟶ X.left.presheaf.stalk (pointedBasePoint x₀) :=
  (Y.left.presheaf.stalkCongr (Inseparable.of_eq (by rw [← hf]; rfl))).hom ≫
    f.left.stalkMap (pointedBasePoint x₀)

/-- Explicit unfolding equation for `pointedStalkMap`. -/
theorem pointedStalkMap_def (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) :
    pointedStalkMap f hf =
      (Y.left.presheaf.stalkCongr (Inseparable.of_eq (by rw [← hf]; rfl))).hom ≫
        f.left.stalkMap (pointedBasePoint x₀) := by
  unfold pointedStalkMap; rfl

/-- The induced pointed stalk map `pointedStalkMap f hf` is a local ring homomorphism. -/
instance isLocalHom_pointedStalkMap (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) :
    IsLocalHom (pointedStalkMap f hf).hom :=
  inferInstanceAs (IsLocalHom ((Y.left.presheaf.stalkCongr _).hom ≫ f.left.stalkMap _).hom)

/-- The pointed stalk map of the identity morphism is the identity on stalks. -/
@[simp, grind =]
theorem pointedStalkMap_id (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointedStalkMap (𝟙 X) (Category.comp_id x₀) = 𝟙 _ := by
  apply TopCat.Presheaf.stalk_hom_ext; intro U hxU
  dsimp only [pointedStalkMap, TopCat.Presheaf.stalkCongr_hom, Over.id_left]
  refine (TopCat.Presheaf.germ_stalkSpecializes_assoc X.left.presheaf hxU
    (specializes_of_eq rfl) (Scheme.Hom.stalkMap (𝟙 X.left) (pointedBasePoint x₀))).trans ?_
  refine (Scheme.Hom.germ_stalkMap (𝟙 X.left) U (pointedBasePoint x₀) hxU).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Contravariant functoriality of `pointedStalkMap` under composition. -/
theorem pointedStalkMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : x₀ ≫ f = y₀)
    (hg : y₀ ≫ g = z₀) :
    pointedStalkMap (f ≫ g) (by rw [← Category.assoc, hf, hg]) =
      pointedStalkMap g hg ≫ pointedStalkMap f hf := by
  apply TopCat.Presheaf.stalk_hom_ext; intro U hxU
  dsimp only [pointedStalkMap, TopCat.Presheaf.stalkCongr_hom, Over.comp_left]
  have hfg : (f.left ≫ g.left) (pointedBasePoint x₀) = pointedBasePoint z₀ := by
    rw [← hg, ← hf]; rfl
  have hg₀ : g.left (pointedBasePoint y₀) = pointedBasePoint z₀ := by rw [← hg]; rfl
  have hf₀ : f.left (pointedBasePoint x₀) = pointedBasePoint y₀ := by rw [← hf]; rfl
  have hL := (TopCat.Presheaf.germ_stalkSpecializes_assoc Z.left.presheaf hxU
    (specializes_of_eq hfg) ((f.left ≫ g.left).stalkMap (pointedBasePoint x₀))).trans
    (Scheme.Hom.germ_stalkMap (f.left ≫ g.left) U (pointedBasePoint x₀)
      (show (f.left ≫ g.left) (pointedBasePoint x₀) ∈ U from hfg.symm ▸ hxU))
  have hR1 := TopCat.Presheaf.germ_stalkSpecializes_assoc Z.left.presheaf hxU
    (specializes_of_eq hg₀) (g.left.stalkMap (pointedBasePoint y₀) ≫
      Y.left.presheaf.stalkSpecializes (specializes_of_eq hf₀) ≫
      f.left.stalkMap (pointedBasePoint x₀))
  have hR2 := Scheme.Hom.germ_stalkMap_assoc g.left U (pointedBasePoint y₀)
    (show g.left (pointedBasePoint y₀) ∈ U from hg₀.symm ▸ hxU)
    (Y.left.presheaf.stalkSpecializes (specializes_of_eq hf₀) ≫
      f.left.stalkMap (pointedBasePoint x₀))
  have hR3 := TopCat.Presheaf.germ_stalkSpecializes_assoc Y.left.presheaf (U := g.left ⁻¹ᵁ U)
    (show g.left (pointedBasePoint y₀) ∈ U from hg₀.symm ▸ hxU)
    (specializes_of_eq hf₀) (f.left.stalkMap (pointedBasePoint x₀))
  have hR4 := Scheme.Hom.germ_stalkMap f.left (g.left ⁻¹ᵁ U) (pointedBasePoint x₀)
    (show (f.left ≫ g.left) (pointedBasePoint x₀) ∈ U from hfg.symm ▸ hxU)
  refine hL.trans ?_; symm; simp only [Category.assoc]
  exact hR1.trans (hR2.trans ((congrArg (g.left.app U ≫ ·) (hR3.trans hR4)).trans
    (Category.assoc _ _ _).symm))

/-- Compatibility of `pointedStalkMap f hf` with the structural `K`-algebra homomorphisms. -/
@[simp, grind =]
theorem pointedStalkMap_comp_baseRingHom (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) (c : K) :
    pointedStalkMap f hf (pointedStalkBaseRingHom y₀ c) = pointedStalkBaseRingHom x₀ c := by
  rw [pointedStalkBaseRingHom_apply, pointedStalkBaseRingHom_apply]
  dsimp only [pointedStalkMap]
  let s := (Scheme.ΓSpecIso (.of K)).inv c
  let hsp : f.left (pointedBasePoint x₀) ⤳ pointedBasePoint y₀ :=
    specializes_of_eq (by rw [← hf]; rfl)
  have h1 := TopCat.Presheaf.germ_stalkSpecializes_apply Y.left.presheaf (U := ⊤) trivial hsp
    (Y.hom.appTop s)
  have h2 := Scheme.Hom.germ_stalkMap_apply f.left ⊤ (pointedBasePoint x₀) trivial (Y.hom.appTop s)
  change f.left.stalkMap (pointedBasePoint x₀)
      (Y.left.presheaf.stalkSpecializes hsp (Y.left.presheaf.germ ⊤ (pointedBasePoint y₀) trivial
        (Y.hom.appTop s))) =
    X.left.presheaf.germ ⊤ (pointedBasePoint x₀) trivial (X.hom.appTop s)
  rw [h1, h2]
  have happ : Y.hom.appTop ≫ f.left.app ⊤ = X.hom.appTop := by
    rw [← Over.w f, Scheme.Hom.comp_appTop]; rfl
  exact congrArg (X.left.presheaf.germ ⊤ (pointedBasePoint x₀) trivial)
    (ConcreteCategory.congr_hom happ s)

/-- Compatibility of `pointedStalkEval` with `pointedStalkMap f hf`. -/
@[simp, grind =]
theorem stalkClosedPointTo_pointedStalkMap (f : X ⟶ Y) (hf : x₀ ≫ f = y₀)
    (b : Y.left.presheaf.stalk (pointedBasePoint y₀)) :
    pointedStalkEval x₀ (pointedStalkMap f hf b) = pointedStalkEval y₀ b := by
  have key : ∀ (g : Spec (.of K) ⟶ Y.left) (hg : x₀.left ≫ f.left = g),
      (Y.left.presheaf.stalkCongr
        (Inseparable.of_eq (by rw [← hg]; rfl : g (IsLocalRing.closedPoint K) = _))).hom ≫
        f.left.stalkMap (pointedBasePoint x₀) ≫ Scheme.stalkClosedPointTo x₀.left =
      Scheme.stalkClosedPointTo g := by
    rintro _ rfl
    let p : Y.left := (x₀.left ≫ f.left) (IsLocalRing.closedPoint K)
    have hid : (Y.left.presheaf.stalkCongr (Inseparable.refl p)).hom =
        𝟙 (Y.left.presheaf.stalk p) :=
      TopCat.Presheaf.stalk_hom_ext _ fun U hxU ↦
        (TopCat.Presheaf.germ_stalkSpecializes Y.left.presheaf hxU (specializes_refl p)).trans
          (Category.comp_id _).symm
    exact (congrArg (· ≫ _) hid).trans
      ((Category.id_comp _).trans (Scheme.stalkClosedPointTo_comp x₀.left f.left).symm)
  exact ConcreteCategory.congr_hom (key y₀.left (congrArg Over.Hom.left hf)) b

/-- Naturality of `fromSpecStalk` with respect to `pointedStalkMap f hf`. -/
theorem SpecMap_pointedStalkMap_fromSpecStalk (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) :
    Spec.map (pointedStalkMap f hf) ≫ Y.left.fromSpecStalk (pointedBasePoint y₀) =
      X.left.fromSpecStalk (pointedBasePoint x₀) ≫ f.left := by
  dsimp only [pointedStalkMap, TopCat.Presheaf.stalkCongr_hom]
  refine (congrArg (· ≫ _) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (Spec.map (f.left.stalkMap (pointedBasePoint x₀)) ≫ ·)
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (specializes_of_eq (by
        rw [← hf]; rfl : f.left (pointedBasePoint x₀) = pointedBasePoint y₀)))).trans ?_
  exact Scheme.SpecMap_stalkMap_fromSpecStalk f.left

/-- Contravariant `K`-linear **cotangent differential**
`df^*_{x₀} : 𝔪_{y₀} / 𝔪_{y₀}² →ₗ[K] 𝔪_{x₀} / 𝔪_{x₀}²`. -/
noncomputable def pointedCotangentMap (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) :
    PointedCotangentSpace y₀ →ₗ[K] PointedCotangentSpace x₀ :=
  let _ : Algebra K (Y.left.presheaf.stalk (pointedBasePoint y₀)) :=
    (pointedStalkBaseRingHom y₀).toAlgebra
  let _ : Algebra K (X.left.presheaf.stalk (pointedBasePoint x₀)) :=
    (pointedStalkBaseRingHom x₀).toAlgebra
  let φAlg : Y.left.presheaf.stalk (pointedBasePoint y₀) →ₐ[K]
      X.left.presheaf.stalk (pointedBasePoint x₀) :=
    ⟨(pointedStalkMap f hf).hom, pointedStalkMap_comp_baseRingHom f hf⟩
  have hle : IsLocalRing.maximalIdeal (Y.left.presheaf.stalk (pointedBasePoint y₀)) ≤
      (IsLocalRing.maximalIdeal (X.left.presheaf.stalk (pointedBasePoint x₀))).comap φAlg :=
    fun _ hm ↦ IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ hm)
  let L := Ideal.mapCotangent _ _ φAlg hle
  { toFun ω := (pointedCotangentLinearEquiv x₀).symm (L (pointedCotangentLinearEquiv y₀ ω))
    map_add' _ _ := by simp [map_add]
    map_smul' c ω := by
      have hY (z : TauCeti.AlgebraicGeometry.ZariskiCotangentSpace Y.left (pointedBasePoint y₀)) :
          (pointedResidueFieldRingEquiv y₀).symm c • z = c • z := by
        rw [← residue_pointedStalkBaseRingHom y₀ c]; rfl
      have hX (z : TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X.left (pointedBasePoint x₀)) :
          (pointedResidueFieldRingEquiv x₀).symm c • z = c • z := by
        rw [← residue_pointedStalkBaseRingHom x₀ c]; rfl
      apply (pointedCotangentLinearEquiv x₀).injective
      simp only [RingHom.id_apply, pointedCotangentLinearEquiv_smul_field,
        LinearEquiv.apply_symm_apply, hY, hX, L.map_smul] }

/-- Action of `pointedCotangentMap f hf` on maximal-ideal cotangent classes `toCotangent m`. -/
theorem pointedCotangentMap_toCotangent (f : X ⟶ Y) (hf : x₀ ≫ f = y₀)
    (m : IsLocalRing.maximalIdeal (Y.left.presheaf.stalk (pointedBasePoint y₀))) :
    pointedCotangentLinearEquiv x₀
      (pointedCotangentMap f hf ((pointedCotangentLinearEquiv y₀).symm
        ((IsLocalRing.maximalIdeal _).toCotangent m))) =
      (IsLocalRing.maximalIdeal _).toCotangent
        ⟨pointedStalkMap f hf m.1,
          IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ m.2)⟩ := by
  unfold pointedCotangentMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]; rfl

/-- Congruence of `pointedCotangentMap` along equal morphisms. -/
theorem pointedCotangentMap_congr {f g : X ⟶ Y} (hf : x₀ ≫ f = y₀) (hg : x₀ ≫ g = y₀)
    (h : f = g) : pointedCotangentMap f hf = pointedCotangentMap g hg := by subst h; rfl

/-- `pointedCotangentMap` sends the identity morphism to `LinearMap.id`. -/
@[simp, grind =]
theorem pointedCotangentMap_id (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointedCotangentMap (𝟙 X) (Category.comp_id x₀) = LinearMap.id := by
  ext ω; apply (pointedCotangentLinearEquiv x₀).injective
  obtain ⟨m, hm⟩ := (IsLocalRing.maximalIdeal _).toCotangent_surjective
    (pointedCotangentLinearEquiv x₀ ω)
  have hω : ω = (pointedCotangentLinearEquiv x₀).symm
      ((IsLocalRing.maximalIdeal _).toCotangent m) := by rw [hm, LinearEquiv.symm_apply_apply]
  rw [hω, pointedCotangentMap_toCotangent, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  refine congrArg (IsLocalRing.maximalIdeal _).toCotangent (Subtype.ext ?_)
  exact ConcreteCategory.congr_hom (pointedStalkMap_id x₀) m.1

/-- Contravariant composition law for `pointedCotangentMap`. -/
theorem pointedCotangentMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : x₀ ≫ f = y₀) (hg : y₀ ≫ g = z₀) :
    pointedCotangentMap (f ≫ g) (by rw [← Category.assoc, hf, hg]) =
      (pointedCotangentMap f hf).comp (pointedCotangentMap g hg) := by
  ext ω; apply (pointedCotangentLinearEquiv x₀).injective
  obtain ⟨m, hm⟩ := (IsLocalRing.maximalIdeal _).toCotangent_surjective
    (pointedCotangentLinearEquiv z₀ ω)
  have hω : ω = (pointedCotangentLinearEquiv z₀).symm
      ((IsLocalRing.maximalIdeal _).toCotangent m) := by rw [hm, LinearEquiv.symm_apply_apply]
  rw [hω, LinearMap.comp_apply, pointedCotangentMap_toCotangent]
  have hmid' : pointedCotangentMap g hg
      ((pointedCotangentLinearEquiv z₀).symm ((IsLocalRing.maximalIdeal _).toCotangent m)) =
      (pointedCotangentLinearEquiv y₀).symm ((IsLocalRing.maximalIdeal _).toCotangent
        ⟨pointedStalkMap g hg m.1,
          IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ m.2)⟩) := by
    rw [← pointedCotangentMap_toCotangent g hg m, LinearEquiv.symm_apply_apply]
  rw [hmid', pointedCotangentMap_toCotangent]
  refine congrArg (IsLocalRing.maximalIdeal _).toCotangent (Subtype.ext ?_)
  exact ConcreteCategory.congr_hom (pointedStalkMap_comp f g hf hg) m.1

/-- Covariant `K`-linear **tangent differential** `df_{x₀} : T_{x₀} X →ₗ[K] T_{y₀} Y`. -/
noncomputable def pointedTangentMap (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) :
    PointedTangentSpace x₀ →ₗ[K] PointedTangentSpace y₀ :=
  (pointedTangentEval y₀).symm.toLinearMap.comp
    ((Module.Dual.transpose (R := K) (pointedCotangentMap f hf)).comp
      (pointedTangentEval x₀).toLinearMap)

/-- Explicit unfolding equation for `pointedTangentMap`. -/
theorem pointedTangentMap_def (f : X ⟶ Y) (hf : x₀ ≫ f = y₀) :
    pointedTangentMap f hf =
      (pointedTangentEval y₀).symm.toLinearMap.comp
        ((Module.Dual.transpose (R := K) (pointedCotangentMap f hf)).comp
          (pointedTangentEval x₀).toLinearMap) := by
  unfold pointedTangentMap; rfl

/-- Adjointness pairing between `pointedTangentMap` and `pointedCotangentMap`. -/
@[simp, grind =]
theorem pointedTangentEval_pointedTangentMap (f : X ⟶ Y) (hf : x₀ ≫ f = y₀)
    (v : PointedTangentSpace x₀) (ω : PointedCotangentSpace y₀) :
    pointedTangentEval y₀ (pointedTangentMap f hf v) ω =
      pointedTangentEval x₀ v (pointedCotangentMap f hf ω) := by
  rw [pointedTangentMap_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Module.Dual.transpose_apply]

/-- Congruence of `pointedTangentMap` along equal morphisms. -/
theorem pointedTangentMap_congr {f g : X ⟶ Y} (hf : x₀ ≫ f = y₀) (hg : x₀ ≫ g = y₀)
    (h : f = g) : pointedTangentMap f hf = pointedTangentMap g hg := by subst h; rfl

/-- `pointedTangentMap` preserves identity morphisms. -/
@[simp, grind =]
theorem pointedTangentMap_id (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    pointedTangentMap (𝟙 X) (Category.comp_id x₀) = LinearMap.id := by ext v ω; simp

/-- Covariant composition law for `pointedTangentMap`. -/
theorem pointedTangentMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : x₀ ≫ f = y₀) (hg : y₀ ≫ g = z₀) :
    pointedTangentMap (f ≫ g) (by rw [← Category.assoc, hf, hg]) =
      (pointedTangentMap g hg).comp (pointedTangentMap f hf) := by
  ext v ω; simp [pointedCotangentMap_comp f g hf hg]

/-- Pointwise covariant composition law for `pointedTangentMap`. -/
@[simp, grind =]
theorem pointedTangentMap_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (hf : x₀ ≫ f = y₀)
    (hg : y₀ ≫ g = z₀) (v : PointedTangentSpace x₀) :
    pointedTangentMap g hg (pointedTangentMap f hf v) =
      pointedTangentMap (f ≫ g) (by rw [← Category.assoc, hf, hg]) v :=
  (LinearMap.congr_fun (pointedTangentMap_comp f g hf hg) v).symm

end PointedMaps

/-- Canonical `K`-linear congruence isomorphism `PointedTangentSpace x₀ ≃ₗ[K]
PointedTangentSpace x₁` along an equality `x₀ = x₁`. -/
noncomputable def pointedTangentCongr {x₀ x₁ : 𝟙_ (Over (Spec (.of K))) ⟶ X} (h : x₀ = x₁) :
    PointedTangentSpace x₀ ≃ₗ[K] PointedTangentSpace x₁ :=
  LinearEquiv.ofLinearMap
    (pointedTangentMap (𝟙 X) (by rw [Category.comp_id, h]))
    (pointedTangentMap (𝟙 X) (by rw [Category.comp_id, h]))
    (by ext v; simp) (by ext v; simp)

/-- Evaluation formula for `pointedTangentCongr`. -/
@[simp, grind =]
theorem pointedTangentCongr_apply {x₀ x₁ : 𝟙_ (Over (Spec (.of K))) ⟶ X} (h : x₀ = x₁)
    (v : PointedTangentSpace x₀) :
    pointedTangentCongr h v = pointedTangentMap (𝟙 X) (by rw [Category.comp_id, h]) v := by
  unfold pointedTangentCongr; rfl

/-- Evaluation formula for `(pointedTangentCongr h).symm`. -/
@[simp, grind =]
theorem pointedTangentCongr_symm_apply {x₀ x₁ : 𝟙_ (Over (Spec (.of K))) ⟶ X} (h : x₀ = x₁)
    (v : PointedTangentSpace x₁) :
    (pointedTangentCongr h).symm v = pointedTangentMap (𝟙 X) (by rw [Category.comp_id, h]) v := by
  unfold pointedTangentCongr; rfl

/-- The `K`-linear tangent differential `Lie(f) := df_{e₀} : Lie(G) →ₗ[K] Lie(H)` at the identity
induced by a unit-preserving `K`-morphism `f : G ⟶ H`. -/
noncomputable def lieMap {G H : Over (Spec (.of K))} [MonObj G] [MonObj H] (f : G ⟶ H)
    [IsOneHom f] : LieTangentSpace G →ₗ[K] LieTangentSpace H :=
  pointedTangentMap f (IsOneHom.one_hom f)

/-- Explicit unfolding equation for `lieMap`. -/
theorem lieMap_def {G H : Over (Spec (.of K))} [MonObj G] [MonObj H] (f : G ⟶ H) [IsOneHom f] :
    lieMap f = pointedTangentMap f (IsOneHom.one_hom f) := by unfold lieMap; rfl

/-- Congruence of `lieMap` along equal unit-preserving morphisms. -/
theorem lieMap_congr {G H : Over (Spec (.of K))} [MonObj G] [MonObj H] {f g : G ⟶ H}
    [IsOneHom f] [IsOneHom g] (h : f = g) : lieMap f = lieMap g := by subst h; rfl

/-- `lieMap` sends the identity morphism to `LinearMap.id`. -/
@[simp, grind =]
theorem lieMap_id (G : Over (Spec (.of K))) [MonObj G] : lieMap (𝟙 G) = LinearMap.id := by
  rw [lieMap_def, pointedTangentMap_id]

/-- Covariant composition law for `lieMap`. -/
@[grind =]
theorem lieMap_comp {G H L : Over (Spec (.of K))} [MonObj G] [MonObj H] [MonObj L]
    (f : G ⟶ H) (g : H ⟶ L) [IsOneHom f] [IsOneHom g] :
    lieMap (f ≫ g) = (lieMap g).comp (lieMap f) := by
  rw [lieMap_def, lieMap_def, lieMap_def, pointedTangentMap_comp]

/-- Pointwise covariant composition law for `lieMap`. -/
@[simp, grind =]
theorem lieMap_comp_apply {G H L : Over (Spec (.of K))} [MonObj G] [MonObj H] [MonObj L]
    (f : G ⟶ H) (g : H ⟶ L) [IsOneHom f] [IsOneHom g] (v : LieTangentSpace G) :
    lieMap g (lieMap f v) = lieMap (f ≫ g) v :=
  (LinearMap.congr_fun (lieMap_comp f g) v).symm

end PointedTangent

end AlgebraicGeometry

end PaperLib
