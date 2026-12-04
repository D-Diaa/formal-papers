module

public import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion

/-!
# Rational Points of Abelian Varieties

This module defines the additive commutative group `A(K)` (`RationalPoints A`) of `K`-rational
points of an abelian variety `A` over a field `K`, establishes its functoriality, product
splitting, and identification with `W.toAffine.Point` for elliptic Weierstrass curves `W`, and
constructs the canonical injective base-change homomorphism
`RationalPoints.baseChangeMap : A(K) →+ (A.baseChange L)(L)` along any field extension `L / K`.

## Main declarations

In `namespace PaperLib.AlgebraicGeometry.AbelianVariety`:

* `RationalPoints`, `rationalPoints_def`, `RationalPoints.map`, `RationalPoints.map_def`,
  `RationalPoints.toPoint_map`, `RationalPoints.map_id`, `RationalPoints.map_comp`,
  `RationalPoints.map_mulBy`, `RationalPoints.ofIso`, `RationalPoints.ofIso_apply`,
  `RationalPoints.ofIso_symm_apply`:
  the additive group `A(K)` of `K`-rational points of an abelian variety `A` over `K` and its
  functoriality.
* `rationalPointsProdAddEquiv`, `rationalPointsProdAddEquiv_apply`,
  `rationalPointsProdAddEquiv_symm_apply`:
  the canonical product splitting `((A.prod B)(K)) ≃+ A(K) × B(K)`.
* `toAbelianVarietyRationalPointsAddEquiv`, `toAbelianVarietyRationalPointsAddEquiv_apply`,
  `toAbelianVarietyRationalPointsAddEquiv_symm_apply`:
  the canonical additive isomorphism `RationalPoints W.toAbelianVariety ≃+ W.toAffine.Point`
  for an elliptic Weierstrass curve `W`.
* `RationalPoints.baseChangeMap`,
  `RationalPoints.baseChangePointMulEquiv_toPoint_baseChangeMap`,
  `RationalPoints.baseChangeMap_naturality`, `RationalPoints.baseChangeMap_injective`:
  the canonical injective base-change homomorphism `A(K) →+ (A.baseChange L)(L)` and its
  naturality.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom

universe u

noncomputable section

/-! ### Rational points of abelian varieties -/

section RationalPoints

variable {K : Type u} [Field K]

/-- The additive commutative group `A(K)` of `K`-rational points of an abelian variety `A` over
`K`, defined as the point group `PointGroup A (𝟙_ (Over (Spec K)))`. -/
abbrev RationalPoints (A : AbelianVariety K) : Type u :=
  PointGroup A (𝟙_ (Over (Spec (.of K))))

/-- Unfolded formula for `RationalPoints A` as `PointGroup A (𝟙_ (Over (Spec K)))`. -/
theorem rationalPoints_def (A : AbelianVariety K) :
    RationalPoints A = PointGroup A (𝟙_ (Over (Spec (.of K)))) :=
  rfl

/-- Additive group homomorphism `A(K) →+ B(K)` induced by a homomorphism `f : A ⟶ B` of abelian
varieties over `K`. -/
def RationalPoints.map {A B : AbelianVariety K} (f : A ⟶ B) :
    RationalPoints A →+ RationalPoints B :=
  PointGroup.map f (𝟙_ (Over (Spec (.of K))))

/-- Unfolded formula for `RationalPoints.map f` via `PointGroup.map`. -/
theorem RationalPoints.map_def {A B : AbelianVariety K} (f : A ⟶ B) :
    RationalPoints.map f = PointGroup.map f (𝟙_ (Over (Spec (.of K)))) := by
  rw [RationalPoints.map]

@[simp, grind =]
theorem RationalPoints.toPoint_map {A B : AbelianVariety K} (f : A ⟶ B)
    (x : RationalPoints A) :
    PointGroup.toPoint (RationalPoints.map f x) = PointGroup.toPoint x ≫ Hom.toOverHom f := by
  rw [RationalPoints.map_def, PointGroup.toPoint_map]

@[simp]
theorem RationalPoints.map_id (A : AbelianVariety K) :
    RationalPoints.map (𝟙 A) = AddMonoidHom.id (RationalPoints A) :=
  PointGroup.map_id A _

@[simp]
theorem RationalPoints.map_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    RationalPoints.map (f ≫ g) = (RationalPoints.map g).comp (RationalPoints.map f) :=
  PointGroup.map_comp f g _

@[simp]
theorem RationalPoints.map_mulBy (A : AbelianVariety K) (n : ℤ) :
    RationalPoints.map (mulBy A n) = n • AddMonoidHom.id (RationalPoints A) :=
  PointGroup.map_mulBy A n _

/-- Additive group isomorphism `A(K) ≃+ B(K)` induced by an isomorphism `e : A ≅ B` of abelian
varieties over `K`. -/
def RationalPoints.ofIso {A B : AbelianVariety K} (e : A ≅ B) :
    RationalPoints A ≃+ RationalPoints B where
  toFun := RationalPoints.map e.hom
  invFun := RationalPoints.map e.inv
  left_inv x := by
    change (RationalPoints.map e.inv).comp (RationalPoints.map e.hom) x = x
    rw [← RationalPoints.map_comp, Iso.hom_inv_id, RationalPoints.map_id]
    rfl
  right_inv y := by
    change (RationalPoints.map e.hom).comp (RationalPoints.map e.inv) y = y
    rw [← RationalPoints.map_comp, Iso.inv_hom_id, RationalPoints.map_id]
    rfl
  map_add' := map_add (RationalPoints.map e.hom)

@[simp]
theorem RationalPoints.ofIso_apply {A B : AbelianVariety K} (e : A ≅ B)
    (x : RationalPoints A) :
    RationalPoints.ofIso e x = RationalPoints.map e.hom x := by
  rfl

@[simp]
theorem RationalPoints.ofIso_symm_apply {A B : AbelianVariety K} (e : A ≅ B)
    (y : RationalPoints B) :
    (RationalPoints.ofIso e).symm y = RationalPoints.map e.inv y := by
  rfl

/-- Canonical additive isomorphism `(A ×_K B)(K) ≃+ A(K) × B(K)` on `K`-rational points of a
product of abelian varieties. -/
def rationalPointsProdAddEquiv (A B : AbelianVariety K) :
    RationalPoints (A.prod B) ≃+ RationalPoints A × RationalPoints B where
  toFun x := (RationalPoints.map (prod.fst A B) x, RationalPoints.map (prod.snd A B) x)
  invFun p :=
    PointGroup.ofPoint
      (CartesianMonoidalCategory.lift (PointGroup.toPoint p.1) (PointGroup.toPoint p.2) ≫
        eqToHom (prod_toOver A B).symm)
  left_inv x := by
    apply PointGroup.ext
    rw [PointGroup.toPoint_ofPoint, RationalPoints.toPoint_map, RationalPoints.toPoint_map,
      prod.toOverHom_fst, prod.toOverHom_snd, ← Category.assoc, ← Category.assoc,
      ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  right_inv p := by
    apply Prod.ext <;> apply PointGroup.ext
    · rw [RationalPoints.toPoint_map, PointGroup.toPoint_ofPoint, prod.toOverHom_fst,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, lift_fst]
    · rw [RationalPoints.toPoint_map, PointGroup.toPoint_ofPoint, prod.toOverHom_snd,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, lift_snd]
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

@[simp]
theorem rationalPointsProdAddEquiv_apply (A B : AbelianVariety K)
    (x : RationalPoints (A.prod B)) :
    rationalPointsProdAddEquiv A B x =
      (RationalPoints.map (prod.fst A B) x, RationalPoints.map (prod.snd A B) x) := by
  rfl

@[simp]
theorem rationalPointsProdAddEquiv_symm_apply (A B : AbelianVariety K)
    (p : RationalPoints A × RationalPoints B) :
    (rationalPointsProdAddEquiv A B).symm p =
      PointGroup.ofPoint
        (CartesianMonoidalCategory.lift (PointGroup.toPoint p.1) (PointGroup.toPoint p.2) ≫
          eqToHom (prod_toOver A B).symm) := by
  rfl

/-- Canonical additive isomorphism identifying the `K`-rational points of the abelian variety
`W.toAbelianVariety` of an elliptic Weierstrass curve `W` with Mathlib's point group
`W.toAffine.Point`. -/
def toAbelianVarietyRationalPointsAddEquiv [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] :
    RationalPoints W.toAbelianVariety ≃+ W.toAffine.Point where
  toFun x :=
    (W.projModelPointsMulEquiv
      (PointGroup.toPoint x ≫ eqToHom W.toAbelianVariety_toOver)).toAdd
  invFun P :=
    PointGroup.ofPoint
      (W.projModelPointsMulEquiv.symm (Multiplicative.ofAdd P) ≫
        eqToHom W.toAbelianVariety_toOver.symm)
  left_inv x := by
    apply PointGroup.ext
    dsimp only
    rw [PointGroup.toPoint_ofPoint, ofAdd_toAdd, MulEquiv.symm_apply_apply,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  right_inv P := by
    dsimp only
    rw [PointGroup.toPoint_ofPoint, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  map_add' x y := by
    rw [PointGroup.toPoint_add, MonObj.mul_comp, map_mul, toAdd_mul]

@[simp]
theorem toAbelianVarietyRationalPointsAddEquiv_apply [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] (x : RationalPoints W.toAbelianVariety) :
    toAbelianVarietyRationalPointsAddEquiv W x =
      (W.projModelPointsMulEquiv
        (PointGroup.toPoint x ≫ eqToHom W.toAbelianVariety_toOver)).toAdd := by
  rfl

@[simp]
theorem toAbelianVarietyRationalPointsAddEquiv_symm_apply [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    (toAbelianVarietyRationalPointsAddEquiv W).symm P =
      PointGroup.ofPoint
        (W.projModelPointsMulEquiv.symm (Multiplicative.ofAdd P) ≫
          eqToHom W.toAbelianVariety_toOver.symm) := by
  rfl

end RationalPoints

/-! ### Base-change homomorphism on rational points -/

section BaseChangeRationalPoints

variable {K : Type u} [Field K]

private def baseChangeUnitHom (L : Type u) [Field L] [Algebra K L] :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
        (𝟙_ (Over (Spec (.of L)))) ⟶
      𝟙_ (Over (Spec (.of K))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K L))) (by simp)

private lemma epi_baseChangeUnitHom (L : Type u) [Field L] [Algebra K L] :
    Epi (baseChangeUnitHom (K := K) L) := by
  let s : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hflat : Flat s := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hsurj : Surjective s :=
    ⟨fun y ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ y⟩⟩
  have : Epi (baseChangeUnitHom (K := K) L).left := Flat.epi_of_flat_of_surjective s
  exact Over.epi_of_epi_left (baseChangeUnitHom (K := K) L)

/-- The canonical additive group homomorphism `A(K) →+ (A.baseChange L)(L)` induced by extending
scalars along a field extension `K → L`. -/
def RationalPoints.baseChangeMap (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    RationalPoints A →+ RationalPoints (A.baseChange L) where
  toFun x :=
    PointGroup.ofPoint
      ((baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))).symm
        (baseChangeUnitHom (K := K) L ≫ PointGroup.toPoint x))
  map_zero' := PointGroup.ext (by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_zero, PointGroup.toPoint_zero,
      MonObj.comp_one, map_one])
  map_add' x y := PointGroup.ext (by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_add, PointGroup.toPoint_add,
      PointGroup.toPoint_ofPoint, PointGroup.toPoint_ofPoint, MonObj.comp_mul, map_mul])

/-- Defining formula for `RationalPoints.baseChangeMap` under `baseChangePointMulEquiv`. -/
@[simp, grind =]
theorem RationalPoints.baseChangePointMulEquiv_toPoint_baseChangeMap (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (x : RationalPoints A) :
    baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))
        (PointGroup.toPoint (RationalPoints.baseChangeMap A L x)) =
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K L))) (by simp) ≫
        PointGroup.toPoint x := by
  rw [RationalPoints.baseChangeMap]
  change baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))
    (PointGroup.toPoint (PointGroup.ofPoint
      ((baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))).symm
        (baseChangeUnitHom (K := K) L ≫ PointGroup.toPoint x)))) = _
  rw [PointGroup.toPoint_ofPoint, MulEquiv.apply_symm_apply, baseChangeUnitHom]

/-- Naturality of `RationalPoints.baseChangeMap` with respect to homomorphisms of abelian
varieties. -/
theorem RationalPoints.baseChangeMap_naturality {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] (x : RationalPoints A) :
    RationalPoints.map (Hom.baseChange f L) (RationalPoints.baseChangeMap A L x) =
      RationalPoints.baseChangeMap B L (RationalPoints.map f x) := by
  apply PointGroup.ext
  apply (baseChangePointMulEquiv B L (𝟙_ (Over (Spec (.of L))))).injective
  rw [RationalPoints.toPoint_map, baseChangePointMulEquiv_postcomp,
    RationalPoints.baseChangePointMulEquiv_toPoint_baseChangeMap,
    RationalPoints.baseChangePointMulEquiv_toPoint_baseChangeMap,
    RationalPoints.toPoint_map, Category.assoc]

/-- For every abelian variety `A` over `K` and every field extension `L / K`, the base-change
rational-point homomorphism `A(K) →+ (A.baseChange L)(L)` is injective. -/
theorem RationalPoints.baseChangeMap_injective (A : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] :
    Function.Injective (RationalPoints.baseChangeMap A L) := by
  intro x y hxy
  have h1 := congrArg (fun z ↦ baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))
    (PointGroup.toPoint z)) hxy
  rw [RationalPoints.baseChangePointMulEquiv_toPoint_baseChangeMap,
    RationalPoints.baseChangePointMulEquiv_toPoint_baseChangeMap] at h1
  have : Epi (baseChangeUnitHom (K := K) L) := epi_baseChangeUnitHom (K := K) L
  exact PointGroup.ext ((cancel_epi (baseChangeUnitHom (K := K) L)).mp h1)

end BaseChangeRationalPoints

end

end PaperLib.AlgebraicGeometry.AbelianVariety
