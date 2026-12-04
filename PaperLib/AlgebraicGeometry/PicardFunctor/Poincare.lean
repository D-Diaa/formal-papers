module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Rigidified
public import TauCeti.AlgebraicGeometry.PicardFunctor.Point

import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity

/-!
# Universal Rigidified Poincaré Bundles and Group-Scheme Structure

When a contravariant commutative-group presheaf `F : Cᵒᵖ ⥤ CommGrpCat` on a braided cartesian
monoidal category `C` has underlying set presheaf represented by an object `P : C` via
`e : (F ⋙ forget CommGrpCat).RepresentableBy P`, Mathlib's `CommGrpObj.ofRepresentableBy` promotes
`P` to a commutative group object of `C` whose unit `η[P]`, multiplication `μ[P]`, and inversion
`ι[P]` correspond under `e.homEquiv` to `1`, the product of the two projection pullbacks of the
universal element `e.homEquiv (𝟙 P)`, and the inverse of `e.homEquiv (𝟙 P)`. Moreover, the Yoneda
comparison isomorphism `e.uniqueUpToIso e' : P ≅ P'` between any two representing objects is the
unique morphism pulling back the universal element of `e'` to that of `e`, and it is an isomorphism
of commutative group objects.

Specializing `C = Over S` for a scheme morphism `f : X ⟶ S` with a section `x₀ : S ⟶ X`
(`x₀ ≫ f = 𝟙 S`), a representation `e` of `rigidifiedPicardFunctor f x₀ hx₀` by `P : Over S` yields
the universal rigidified Poincaré class `universalPoincareClass f x₀ hx₀ e` in
`RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ P)` and a chosen universal rigidified
Poincaré bundle `universalPoincareBundle f x₀ hx₀ e` on `P ×_S X` along `x_{0, P}`, together with
the analogous degree-zero universal Poincaré data on a curve family represented by `J : Over S`.
We establish:

1. **Class-level universal property and Poincaré group-law pullback identities**: every rigidified
   class `a` over `T` is the pullback of `universalPoincareClass` along a unique `S`-morphism
   `φ : T ⟶ P`, and under the Yoneda commutative group-scheme structure on `P`, pullback along
   `η[P]`, `μ[P]`, and `ι[P]` recovers the trivial rigidified class, tensor product of the two
   projection pullbacks, and dual class respectively.
2. **Strict bundle-level universal property under cohomological rigidity**: whenever every
   rigidified line bundle over `T ×_S X` along `x_{0, T}` has trivial automorphism group—in
   particular for flat test schemes when `f` is quasi-compact and quasi-separated with
   `f_* 𝒪_X = 𝒪_S` on affine opens, and for arbitrary test schemes over `Spec K` when `X` is
   integral, universally closed, and quasi-separated over a field `K`—every rigidified line bundle
   `Q` over `T` determines a unique classifying morphism `φ : T ⟶ P` and a unique rigidified
   isomorphism `(φ ×_S id_X)^* 𝒫_e ≅ Q`.
3. **Uniqueness of group-scheme structure, base-change compatibility, and concrete witnesses**:
   `e.uniqueUpToIso e'` is the unique `S`-morphism pulling back `universalPoincareClass` and is a
   group-object isomorphism; `universalPoincareClass` commutes with base change along `g : S' ⟶ S`;
   `𝟙_ (Over S)` represents `rigidifiedPicardFunctor (𝟙 S) (𝟙 S) _`; and `𝔾_m` over `ℚ` provides a
   `[Nontrivial]` represented commutative group presheaf on `Over (Spec ℚ)`.

## Main declarations

* `CategoryTheory.homEquiv_unit_ofRepresentableBy`, `CategoryTheory.homEquiv_mul_ofRepresentableBy`,
  `CategoryTheory.homEquiv_inv_ofRepresentableBy`, `CategoryTheory.homMulEquivOfRepresentableBy`,
  `CategoryTheory.isMonHom_uniqueUpToIso_ofRepresentableBy`, `CategoryTheory.yonedaCommGrpObj`.
* `TauCeti.AlgebraicGeometry.universalPoincareClass`,
  `TauCeti.AlgebraicGeometry.universalPoincareBundle`,
  `TauCeti.AlgebraicGeometry.universalDegreeZeroPoincareSection`,
  `TauCeti.AlgebraicGeometry.universalDegreeZeroPoincareClass`,
  `TauCeti.AlgebraicGeometry.universalDegreeZeroPoincareBundle`.
* `TauCeti.AlgebraicGeometry.homEquiv_eq_pullback_universalPoincareClass`,
  `TauCeti.AlgebraicGeometry.existsUnique_pullback_universalPoincareClass`,
  `TauCeti.AlgebraicGeometry.pullback_unit_universalPoincareClass`,
  `TauCeti.AlgebraicGeometry.pullback_mul_universalPoincareClass`,
  `TauCeti.AlgebraicGeometry.pullback_inv_universalPoincareClass`.
* `TauCeti.AlgebraicGeometry.existsUnique_classifying_rigidifiedIso`,
  `TauCeti.AlgebraicGeometry.existsUnique_rigidifiedIso_universalPoincareBundle`,
  `TauCeti.AlgebraicGeometry.existsUnique_rigidifiedIso_universalPoincareBundle_of_flat`,
`TauCeti.AlgebraicGeometry.existsUnique_rigidifiedIso_universalPoincareBundle_of_universallyClosed`.
* `TauCeti.AlgebraicGeometry.existsUnique_pullback_universalPoincareClass_eq`,
  `TauCeti.AlgebraicGeometry.isMonHom_uniqueUpToIso_rigidifiedPicardFunctor`,
  `TauCeti.AlgebraicGeometry.pullback_universalPoincareClass_baseChange`,
  `TauCeti.AlgebraicGeometry.universalPoincareClass_baseChange`.
* `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorIdRepresentableByUnit`,
  `TauCeti.AlgebraicGeometry.multiplicativeCommGrpPresheaf`,
  `TauCeti.AlgebraicGeometry.instNontrivialMultiplicativeCommGrpPresheafRat`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

/-! ### Yoneda Commutative Group-Object Structure on Representable Presheaves -/

namespace CategoryTheory

universe w v u

section RepresentableUnique

variable {C : Type u} [Category.{v} C] {P P' : C}
  (F : Cᵒᵖ ⥤ CommGrpCat.{w})
  (e : (F ⋙ forget CommGrpCat).RepresentableBy P)

private lemma homEquiv'_eq {T : C} (φ : T ⟶ P) :
    e.homEquiv' φ = F.map φ.op (e.homEquiv' (𝟙 P)) := by
  conv_lhs => rw [← Category.comp_id φ, e.homEquiv'_comp]

-- Intentionally `@[grind =]` rather than `@[simp]`: `simpNF` rejects `@[simp]` because Mathlib's
-- `Functor.RepresentableBy.uniqueUpToIso_hom` already simplifies `(e.uniqueUpToIso e').hom`.
/-- Evaluating `e'.homEquiv` on `(e.uniqueUpToIso e').hom` yields the universal element
`e.homEquiv (𝟙 P)`. -/
@[grind =]
theorem homEquiv_uniqueUpToIso_hom (e' : (F ⋙ forget CommGrpCat).RepresentableBy P') :
    e'.homEquiv (e.uniqueUpToIso e').hom = e.homEquiv (𝟙 P) := by
  have h : (e.uniqueUpToIso e').hom = e'.homEquiv.symm (e.homEquiv (𝟙 P)) := rfl
  rw [h, Equiv.apply_symm_apply]

/-- The Yoneda comparison isomorphism `e.uniqueUpToIso e' : P ≅ P'` is the unique morphism
`u : P ⟶ P'` pulling back the universal element `e'.homEquiv (𝟙 P')` to `e.homEquiv (𝟙 P)`. -/
theorem existsUnique_map_universal_eq_of_representableBy
    (e' : (F ⋙ forget CommGrpCat).RepresentableBy P') :
    ∃! u : P ⟶ P', F.map u.op (e'.homEquiv (𝟙 P')) = e.homEquiv (𝟙 P) := by
  refine ⟨(e.uniqueUpToIso e').hom, ?_, fun u hu ↦ ?_⟩
  · exact (homEquiv'_eq F e' (e.uniqueUpToIso e').hom).symm.trans
      (homEquiv_uniqueUpToIso_hom F e e')
  · apply e'.homEquiv.injective
    exact (homEquiv'_eq F e' u).trans (hu.trans (homEquiv_uniqueUpToIso_hom F e e').symm)

end RepresentableUnique

section YonedaCommGrpObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section OfRepresentableBy

variable {P : C} (F : Cᵒᵖ ⥤ CommGrpCat.{w})
  (e : (F ⋙ forget CommGrpCat).RepresentableBy P)

/-- Under the Yoneda commutative group-object structure `CommGrpObj.ofRepresentableBy P F e`,
`e.homEquiv` sends the unit morphism `η[P] : 𝟙_ C ⟶ P` to `1`. -/
theorem homEquiv_unit_ofRepresentableBy :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    e.homEquiv η[P] = (1 : F.obj (op (𝟙_ C))) := by
  intro _
  exact e.homEquiv'.apply_symm_apply (1 : F.obj (op (𝟙_ C)))

/-- Under the Yoneda commutative group-object structure `CommGrpObj.ofRepresentableBy P F e`,
`e.homEquiv` sends the multiplication morphism `μ[P] : P ⊗ P ⟶ P` to the product of the pullbacks
of the universal element `e.homEquiv (𝟙 P)` along `fst P P` and `snd P P`. -/
theorem homEquiv_mul_ofRepresentableBy :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    e.homEquiv μ[P] =
      F.map (fst P P).op (e.homEquiv (𝟙 P)) * F.map (snd P P).op (e.homEquiv (𝟙 P)) := by
  intro _
  have hμ : e.homEquiv' μ[P] = e.homEquiv' (fst P P) * e.homEquiv' (snd P P) :=
    e.homEquiv'.apply_symm_apply (e.homEquiv' (fst P P) * e.homEquiv' (snd P P))
  exact hμ.trans (by rw [homEquiv'_eq F e (fst P P), homEquiv'_eq F e (snd P P)]; rfl)

/-- Under the Yoneda commutative group-object structure `CommGrpObj.ofRepresentableBy P F e`,
`e.homEquiv` sends the inversion morphism `ι[P] : P ⟶ P` to `(e.homEquiv (𝟙 P))⁻¹`. -/
theorem homEquiv_inv_ofRepresentableBy :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    e.homEquiv ι[P] = (e.homEquiv (𝟙 P))⁻¹ := by
  intro _
  exact e.homEquiv'.apply_symm_apply (e.homEquiv (𝟙 P))⁻¹

/-- Under `CommGrpObj.ofRepresentableBy P F e`, `e.homEquiv` sends the identity point
`1 : T ⟶ P` to `1 ∈ F(T)`. -/
theorem homEquiv_hom_one_ofRepresentableBy {T : C} :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    e.homEquiv (1 : T ⟶ P) = (1 : F.obj (op T)) := by
  intro _
  have h₁ : e.homEquiv' (toUnit T ≫ η[P]) = F.map (toUnit T).op (e.homEquiv' η[P]) :=
    e.homEquiv'_comp (toUnit T) η[P]
  have h₂ : e.homEquiv' η[P] = (1 : F.obj (op (𝟙_ C))) := homEquiv_unit_ofRepresentableBy F e
  exact h₁.trans (by rw [h₂, map_one])

/-- Under `CommGrpObj.ofRepresentableBy P F e`, `e.homEquiv` preserves pointwise products of
morphisms `φ, ψ : T ⟶ P`. -/
theorem homEquiv_hom_mul_ofRepresentableBy {T : C} (φ ψ : T ⟶ P) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    e.homEquiv (φ * ψ) = e.homEquiv φ * e.homEquiv ψ := by
  intro _
  have h₁ : e.homEquiv' (lift φ ψ ≫ μ[P]) = F.map (lift φ ψ).op (e.homEquiv' μ[P]) :=
    e.homEquiv'_comp (lift φ ψ) μ[P]
  have h₂ : e.homEquiv' μ[P] =
      F.map (fst P P).op (e.homEquiv' (𝟙 P)) * F.map (snd P P).op (e.homEquiv' (𝟙 P)) :=
    homEquiv_mul_ofRepresentableBy F e
  refine h₁.trans ?_
  rw [h₂, map_mul, ← CommGrpCat.comp_apply, ← CommGrpCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, lift_fst, lift_snd, ← homEquiv'_eq F e φ,
    ← homEquiv'_eq F e ψ]; rfl

/-- Under `CommGrpObj.ofRepresentableBy P F e`, `e.homEquiv` preserves pointwise inverses of
morphisms `φ : T ⟶ P`. -/
theorem homEquiv_hom_inv_ofRepresentableBy {T : C} (φ : T ⟶ P) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    e.homEquiv φ⁻¹ = (e.homEquiv φ)⁻¹ := by
  intro _
  have h₁ : e.homEquiv' (φ ≫ ι[P]) = F.map φ.op (e.homEquiv' ι[P]) := e.homEquiv'_comp φ ι[P]
  have h₂ : e.homEquiv' ι[P] = (e.homEquiv' (𝟙 P))⁻¹ := homEquiv_inv_ofRepresentableBy F e
  refine h₁.trans ?_
  rw [h₂, map_inv, ← homEquiv'_eq F e φ]; rfl

/-- Under `CommGrpObj.ofRepresentableBy P F e`, `e.homEquiv` upgrades to a multiplicative
isomorphism `(T ⟶ P) ≃* F.obj (op T)` on every test object `T : C`. -/
def homMulEquivOfRepresentableBy (T : C) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    (T ⟶ P) ≃* F.obj (op T) :=
  let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
  { toEquiv := e.homEquiv'
    map_mul' := homEquiv_hom_mul_ofRepresentableBy F e }

/-- Explicit formula for `homMulEquivOfRepresentableBy` on morphisms `φ : T ⟶ P`. -/
theorem homMulEquivOfRepresentableBy_apply (T : C) (φ : T ⟶ P) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    homMulEquivOfRepresentableBy F e T φ = e.homEquiv φ := by rfl

/-- Explicit formula for the inverse of `homMulEquivOfRepresentableBy`. -/
theorem homMulEquivOfRepresentableBy_symm_apply (T : C) (x : F.obj (op T)) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    (homMulEquivOfRepresentableBy F e T).symm x = e.homEquiv'.symm x := by rfl

/-- Given two representations `e` and `e'` of a commutative-group presheaf `F`, the canonical
Yoneda isomorphism `(e.uniqueUpToIso e').hom : P ⟶ P'` is a monoid-object (hence commutative
group-object) homomorphism with respect to the induced Yoneda `CommGrpObj` structures. -/
theorem isMonHom_uniqueUpToIso_ofRepresentableBy {P' : C}
    (e' : (F ⋙ forget CommGrpCat).RepresentableBy P') :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P F e
    let _ : CommGrpObj P' := CommGrpObj.ofRepresentableBy P' F e'
    IsMonHom (e.uniqueUpToIso e').hom := by
  intro _ _
  let u : P ⟶ P' := (e.uniqueUpToIso e').hom
  refine ⟨?_, ?_⟩
  · apply e'.homEquiv'.injective
    have h₁ : e'.homEquiv' (η[P] ≫ u) = F.map η[P].op (e'.homEquiv' u) :=
      e'.homEquiv'_comp η[P] u
    have h₂ : e'.homEquiv' u = e.homEquiv' (𝟙 P) := homEquiv_uniqueUpToIso_hom F e e'
    have h₃ : e.homEquiv' η[P] = (1 : F.obj (op (𝟙_ C))) := homEquiv_unit_ofRepresentableBy F e
    have h₄ : e'.homEquiv' η[P'] = (1 : F.obj (op (𝟙_ C))) := homEquiv_unit_ofRepresentableBy F e'
    exact h₁.trans ((congrArg (F.map η[P].op) h₂).trans
      ((homEquiv'_eq F e η[P]).symm.trans (h₃.trans h₄.symm)))
  · apply e'.homEquiv'.injective
    have h₁ : e'.homEquiv' (μ[P] ≫ u) = F.map μ[P].op (e'.homEquiv' u) :=
      e'.homEquiv'_comp μ[P] u
    have h₂ : e'.homEquiv' u = e.homEquiv' (𝟙 P) := homEquiv_uniqueUpToIso_hom F e e'
    have h₃ : e.homEquiv' μ[P] =
        F.map (fst P P).op (e.homEquiv' (𝟙 P)) * F.map (snd P P).op (e.homEquiv' (𝟙 P)) :=
      homEquiv_mul_ofRepresentableBy F e
    have hmul : (u ⊗ₘ u) ≫ μ[P'] = (fst P P ≫ u) * (snd P P ≫ u) := by
      change (u ⊗ₘ u) ≫ μ[P'] = lift (fst P P ≫ u) (snd P P ≫ u) ≫ μ[P']
      congr 1
      ext <;> simp
    have h₄ : e'.homEquiv' ((fst P P ≫ u) * (snd P P ≫ u)) =
        e'.homEquiv' (fst P P ≫ u) * e'.homEquiv' (snd P P ≫ u) :=
      homEquiv_hom_mul_ofRepresentableBy F e' (fst P P ≫ u) (snd P P ≫ u)
    calc
      e'.homEquiv' (μ[P] ≫ u) = F.map μ[P].op (e.homEquiv' (𝟙 P)) := by rw [h₁, h₂]
      _ = e.homEquiv' μ[P] := (homEquiv'_eq F e μ[P]).symm
      _ = F.map (fst P P).op (e.homEquiv' (𝟙 P)) * F.map (snd P P).op (e.homEquiv' (𝟙 P)) := h₃
      _ = e'.homEquiv' (fst P P ≫ u) * e'.homEquiv' (snd P P ≫ u) := by
            rw [← h₂, ← e'.homEquiv'_comp, ← e'.homEquiv'_comp]
      _ = e'.homEquiv' ((u ⊗ₘ u) ≫ μ[P']) := by rw [hmul, h₄]

end OfRepresentableBy

section YonedaPresheaf

variable (G : C) [CommGrpObj G]

/-- The contravariant presheaf of commutative groups `T ↦ Hom(T, G)` represented by a commutative
group object `G` in a braided cartesian monoidal category `C`. -/
@[expose]
def yonedaCommGrpObj : Cᵒᵖ ⥤ CommGrpCat.{v} where
  obj T := CommGrpCat.of (unop T ⟶ G)
  map φ := CommGrpCat.ofHom ((yonedaGrpObj G).map φ).hom
  map_id _ := CommGrpCat.ext fun f ↦ Category.id_comp f
  map_comp φ ψ := CommGrpCat.ext fun f ↦ Category.assoc ψ.unop φ.unop f

/-- Explicit formula for `yonedaCommGrpObj` on objects. -/
theorem yonedaCommGrpObj_obj (T : Cᵒᵖ) :
    (yonedaCommGrpObj G).obj T = CommGrpCat.of (unop T ⟶ G) := rfl

/-- Explicit formula for the pullback action of `yonedaCommGrpObj` on morphisms. -/
@[simp, grind =]
theorem yonedaCommGrpObj_map_apply {T T' : Cᵒᵖ} (φ : T ⟶ T') (g : unop T ⟶ G) :
    (yonedaCommGrpObj G).map φ g = φ.unop ≫ g := rfl

/-- A commutative group object `G` canonically represents the underlying set presheaf of
`yonedaCommGrpObj G`. -/
@[expose]
def yonedaCommGrpObjRepresentableBy :
    (yonedaCommGrpObj G ⋙ forget CommGrpCat).RepresentableBy G where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- The canonical representation `yonedaCommGrpObjRepresentableBy G` acts as the identity on
morphisms into `G`. -/
@[simp, grind =]
theorem yonedaCommGrpObjRepresentableBy_homEquiv'_apply {T : C} (φ : T ⟶ G) :
    (yonedaCommGrpObjRepresentableBy G).homEquiv' φ = φ := rfl

/-- The inverse of `yonedaCommGrpObjRepresentableBy G` acts as the identity on morphisms
into `G`. -/
@[simp, grind =]
theorem yonedaCommGrpObjRepresentableBy_homEquiv'_symm_apply {T : C} (φ : T ⟶ G) :
    (yonedaCommGrpObjRepresentableBy G).homEquiv'.symm φ = φ := rfl

end YonedaPresheaf

end YonedaCommGrpObj

end CategoryTheory

/-! ### Universal Rigidified Poincaré Bundles, Rigidity, and Base Change -/

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section UniversalPoincare

variable {S X : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- **Universal rigidified Poincaré class**: given a representation `e` of the underlying set
presheaf of `rigidifiedPicardFunctor f x₀ hx₀` by `P : Over S`, the universal rigidified class on
`P ×_S X` along `x_{0, P}` is `e.homEquiv (𝟙 P)`. -/
def universalPoincareClass {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ P) :=
  e.homEquiv (𝟙 P)

/-- Defining formula for `universalPoincareClass`. -/
theorem universalPoincareClass_def {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    universalPoincareClass f x₀ hx₀ e = e.homEquiv (𝟙 P) := by rfl

/-- **Universal rigidified Poincaré bundle**: a chosen rigidified line bundle on `P ×_S X` along
`x_{0, P}` representing `universalPoincareClass f x₀ hx₀ e`. -/
def universalPoincareBundle {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    RigidifiedLineBundle (baseChangeSection f x₀ hx₀ P) :=
  (RigidifiedLineBundleClass.mk_surjective (universalPoincareClass f x₀ hx₀ e)).choose

/-- Defining formula for `universalPoincareBundle`. -/
theorem universalPoincareBundle_def {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    universalPoincareBundle f x₀ hx₀ e =
      (RigidifiedLineBundleClass.mk_surjective (universalPoincareClass f x₀ hx₀ e)).choose := by rfl

/-- The isomorphism class of `universalPoincareBundle` is `universalPoincareClass`. -/
@[simp, grind =]
theorem mk_universalPoincareBundle {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    RigidifiedLineBundleClass.mk (universalPoincareBundle f x₀ hx₀ e) =
      universalPoincareClass f x₀ hx₀ e :=
  (RigidifiedLineBundleClass.mk_surjective (universalPoincareClass f x₀ hx₀ e)).choose_spec

/-- The Yoneda commutative group-scheme structure on `P : Over S` induced by a representation of
`rigidifiedPicardFunctor f x₀ hx₀`. -/
@[instance_reducible]
def commGrpObjOfRepresentableByRigidifiedPicard (P : Over S)
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    CommGrpObj P :=
  CommGrpObj.ofRepresentableBy P (rigidifiedPicardFunctor f x₀ hx₀) e

/-- Every morphism `φ : T ⟶ P` over `S` corresponds under `e.homEquiv` to the pullback of
`universalPoincareClass f x₀ hx₀ e` along `φ ×_S id_X`. -/
theorem homEquiv_eq_pullback_universalPoincareClass {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    {T : Over S} (φ : T ⟶ P) :
    e.homEquiv φ =
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (universalPoincareClass f x₀ hx₀ e) := by
  rw [universalPoincareClass_def]
  exact (e.homEquiv_eq φ).trans (rigidifiedPicardFunctor_map_apply f x₀ hx₀ φ.op _)

/-- **Class-level universal property of the Poincaré class**: for every `S`-scheme `T : Over S` and
every rigidified line-bundle class `a` on `T ×_S X` along `x_{0, T}`, there exists a unique
`S`-morphism `φ : T ⟶ P` pulling `universalPoincareClass` back to `a`. -/
theorem existsUnique_pullback_universalPoincareClass {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    (T : Over S) (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)) :
    ∃! φ : T ⟶ P,
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (universalPoincareClass f x₀ hx₀ e) = a := by
  refine ⟨e.homEquiv'.symm a, ?_, fun φ hφ ↦ ?_⟩
  · change RigidifiedLineBundleClass.pullback _ (universalPoincareClass f x₀ hx₀ e) = a
    rw [← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e]
    exact e.homEquiv'.apply_symm_apply a
  · apply e.homEquiv'.injective
    have h₁ : e.homEquiv' φ =
        RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareClass f x₀ hx₀ e) :=
      homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e φ
    exact h₁.trans (hφ.trans (e.homEquiv'.apply_symm_apply a).symm)

/-- Under the Yoneda commutative group-scheme structure on `P`, pulling `universalPoincareClass`
back along the identity section `η[P] : 𝟙_ (Over S) ⟶ P` yields the trivial rigidified class `1`. -/
theorem pullback_unit_universalPoincareClass {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P (rigidifiedPicardFunctor f x₀ hx₀) e
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ η[P])
      (universalPoincareClass f x₀ hx₀ e) = 1 := by
  intro _
  rw [← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e η[P]]
  exact homEquiv_unit_ofRepresentableBy (rigidifiedPicardFunctor f x₀ hx₀) e

/-- Under the Yoneda commutative group-scheme structure on `P`, pulling `universalPoincareClass`
back along `η[P] : 𝟙_ (Over S) ⟶ P` yields the distinguished point `rigidifiedPicardPoint`. -/
theorem pullback_unit_universalPoincareClass_eq_point {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P (rigidifiedPicardFunctor f x₀ hx₀) e
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ η[P])
      (universalPoincareClass f x₀ hx₀ e) =
      rigidifiedPicardPoint f x₀ hx₀ (op (𝟙_ (Over S))) := by
  intro _
  rw [pullback_unit_universalPoincareClass f x₀ hx₀ e, RigidifiedLineBundleClass.one_def,
    rigidifiedPicardPoint_eq]

/-- Under the Yoneda commutative group-scheme structure on `P`, pulling `universalPoincareClass`
back along multiplication `μ[P] : P ⊗ P ⟶ P` equals the tensor-product group product of its
pullbacks along `fst P P` and `snd P P`. -/
theorem pullback_mul_universalPoincareClass {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P (rigidifiedPicardFunctor f x₀ hx₀) e
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ μ[P])
      (universalPoincareClass f x₀ hx₀ e) =
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ (fst P P))
        (universalPoincareClass f x₀ hx₀ e) *
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ (snd P P))
        (universalPoincareClass f x₀ hx₀ e) := by
  intro _
  rw [← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e μ[P],
    ← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e (fst P P),
    ← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e (snd P P)]
  have hμ := homEquiv_mul_ofRepresentableBy (rigidifiedPicardFunctor f x₀ hx₀) e
  exact hμ.trans (by rw [e.homEquiv_eq (fst P P), e.homEquiv_eq (snd P P)]; rfl)

/-- Under the Yoneda commutative group-scheme structure on `P`, pulling `universalPoincareClass`
back along inversion `ι[P] : P ⟶ P` yields the dual rigidified class
`(universalPoincareClass f x₀ hx₀ e)⁻¹`. -/
theorem pullback_inv_universalPoincareClass {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P (rigidifiedPicardFunctor f x₀ hx₀) e
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ ι[P])
      (universalPoincareClass f x₀ hx₀ e) =
      (universalPoincareClass f x₀ hx₀ e)⁻¹ := by
  intro _
  rw [← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e ι[P], universalPoincareClass_def]
  exact homEquiv_inv_ofRepresentableBy (rigidifiedPicardFunctor f x₀ hx₀) e

/-- `(e.uniqueUpToIso e').hom : P ⟶ P'` pulls `universalPoincareClass f x₀ hx₀ e'` back to
`universalPoincareClass f x₀ hx₀ e`. -/
theorem pullback_uniqueUpToIso_universalPoincareClass {P P' : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    (e' : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P') :
    RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ (e.uniqueUpToIso e').hom)
      (universalPoincareClass f x₀ hx₀ e') = universalPoincareClass f x₀ hx₀ e := by
  rw [← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e', universalPoincareClass_def]
  exact homEquiv_uniqueUpToIso_hom (rigidifiedPicardFunctor f x₀ hx₀) e e'

/-- Given two representations `e` and `e'` of `rigidifiedPicardFunctor f x₀ hx₀` by `P` and `P'`,
there exists a unique `S`-morphism `u : P ⟶ P'` pulling `universalPoincareClass f x₀ hx₀ e'` back
to `universalPoincareClass f x₀ hx₀ e`. -/
theorem existsUnique_pullback_universalPoincareClass_eq {P P' : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    (e' : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P') :
    ∃! u : P ⟶ P',
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ u)
        (universalPoincareClass f x₀ hx₀ e') = universalPoincareClass f x₀ hx₀ e :=
  existsUnique_pullback_universalPoincareClass f x₀ hx₀ e' P (universalPoincareClass f x₀ hx₀ e)

/-- The Yoneda comparison isomorphism `(e.uniqueUpToIso e').hom : P ⟶ P'` is the unique
`S`-morphism pulling `universalPoincareClass f x₀ hx₀ e'` back to
`universalPoincareClass f x₀ hx₀ e`. -/
theorem pullback_universalPoincareClass_eq_iff_eq_uniqueUpToIso {P P' : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    (e' : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P')
    (u : P ⟶ P') :
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ u)
      (universalPoincareClass f x₀ hx₀ e') = universalPoincareClass f x₀ hx₀ e ↔
      u = (e.uniqueUpToIso e').hom := by
  have hu := pullback_uniqueUpToIso_universalPoincareClass f x₀ hx₀ e e'
  exact ⟨fun h ↦ (existsUnique_pullback_universalPoincareClass_eq f x₀ hx₀ e e').unique h hu,
    fun h ↦ h ▸ hu⟩

/-- For two representations `e` and `e'` of `rigidifiedPicardFunctor f x₀ hx₀`, the canonical
Yoneda isomorphism `(e.uniqueUpToIso e').hom : P ⟶ P'` is a monoid-scheme (hence commutative
group-scheme) homomorphism over `S`. -/
theorem isMonHom_uniqueUpToIso_rigidifiedPicardFunctor {P P' : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    (e' : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P') :
    let _ : CommGrpObj P := CommGrpObj.ofRepresentableBy P (rigidifiedPicardFunctor f x₀ hx₀) e
    let _ : CommGrpObj P' := CommGrpObj.ofRepresentableBy P' (rigidifiedPicardFunctor f x₀ hx₀) e'
    IsMonHom (e.uniqueUpToIso e').hom :=
  isMonHom_uniqueUpToIso_ofRepresentableBy (rigidifiedPicardFunctor f x₀ hx₀) e e'

end UniversalPoincare

/-! ### Universal Degree-Zero Rigidified Poincaré Bundles -/

section DegreeZero

variable {S X : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- **Universal degree-zero rigidified Poincaré section**: given a representation `e₀` of
`rigidifiedPicardDegreeZeroFunctor f x₀ hx₀` by `J : Over S`, the universal section in
`Pic⁰_{(X, x₀)/S}(J)` is `e₀.homEquiv (𝟙 J)`. -/
def universalDegreeZeroPoincareSection {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).obj (op J) :=
  e₀.homEquiv (𝟙 J)

/-- Defining formula for `universalDegreeZeroPoincareSection`. -/
theorem universalDegreeZeroPoincareSection_def {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    universalDegreeZeroPoincareSection f x₀ hx₀ e₀ = e₀.homEquiv (𝟙 J) := by rfl

/-- **Universal degree-zero rigidified Poincaré class**: the inclusion of
`universalDegreeZeroPoincareSection f x₀ hx₀ e₀` into the ambient rigidified Picard group
`RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ J)` via
`rigidifiedPicardDegreeZeroFunctorι`. -/
def universalDegreeZeroPoincareClass {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ J) :=
  (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op J)
    (universalDegreeZeroPoincareSection f x₀ hx₀ e₀)

/-- Defining formula for `universalDegreeZeroPoincareClass`. -/
theorem universalDegreeZeroPoincareClass_def {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    universalDegreeZeroPoincareClass f x₀ hx₀ e₀ =
      (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op J)
        (universalDegreeZeroPoincareSection f x₀ hx₀ e₀) := by rfl

/-- The universal degree-zero rigidified Poincaré class lies in the degree-zero subgroup
`rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op J)`. -/
theorem universalDegreeZeroPoincareClass_mem {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    universalDegreeZeroPoincareClass f x₀ hx₀ e₀ ∈
      rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op J) := by
  rw [universalDegreeZeroPoincareClass_def]
  exact rigidifiedPicardDegreeZeroFunctorι_app_mem f x₀ hx₀ _

/-- **Universal degree-zero rigidified Poincaré bundle**: a chosen rigidified line bundle on
`J ×_S X` along `x_{0, J}` representing `universalDegreeZeroPoincareClass f x₀ hx₀ e₀`. -/
def universalDegreeZeroPoincareBundle {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    RigidifiedLineBundle (baseChangeSection f x₀ hx₀ J) :=
  (RigidifiedLineBundleClass.mk_surjective
    (universalDegreeZeroPoincareClass f x₀ hx₀ e₀)).choose

/-- Defining formula for `universalDegreeZeroPoincareBundle`. -/
theorem universalDegreeZeroPoincareBundle_def {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    universalDegreeZeroPoincareBundle f x₀ hx₀ e₀ =
      (RigidifiedLineBundleClass.mk_surjective
        (universalDegreeZeroPoincareClass f x₀ hx₀ e₀)).choose := by rfl

/-- The isomorphism class of `universalDegreeZeroPoincareBundle` is
`universalDegreeZeroPoincareClass`. -/
@[simp, grind =]
theorem mk_universalDegreeZeroPoincareBundle {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    RigidifiedLineBundleClass.mk (universalDegreeZeroPoincareBundle f x₀ hx₀ e₀) =
      universalDegreeZeroPoincareClass f x₀ hx₀ e₀ :=
  (RigidifiedLineBundleClass.mk_surjective
    (universalDegreeZeroPoincareClass f x₀ hx₀ e₀)).choose_spec

/-- Every morphism `φ : T ⟶ J` over `S` pulls `universalDegreeZeroPoincareClass` back to the
ambient rigidified class of `e₀.homEquiv φ`. -/
theorem ι_homEquiv_eq_pullback_universalDegreeZeroPoincareClass {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J)
    {T : Over S} (φ : T ⟶ J) :
    (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) (e₀.homEquiv φ) =
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (universalDegreeZeroPoincareClass f x₀ hx₀ e₀) := by
  have h₁ : e₀.homEquiv' φ =
      (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀).map φ.op
        (universalDegreeZeroPoincareSection f x₀ hx₀ e₀) := by
    rw [universalDegreeZeroPoincareSection_def]
    exact e₀.homEquiv_eq φ
  change (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) (e₀.homEquiv' φ) = _
  rw [h₁, NatTrans.naturality_apply, universalDegreeZeroPoincareClass_def]
  exact rigidifiedPicardFunctor_map_apply f x₀ hx₀ φ.op _

/-- Universal classification of degree-zero rigidified classes by `J`: for every `T : Over S` and
every rigidified class `a` on `T ×_S X` of fibrewise degree zero, there exists a unique morphism
`φ : T ⟶ J` pulling `universalDegreeZeroPoincareClass` back to `a`. -/
theorem existsUnique_pullback_universalDegreeZeroPoincareClass {J : Over S}
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J)
    (T : Over S) (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T))
    (ha : a ∈ rigidifiedPicardDegreeZeroSubgroup f x₀ hx₀ (op T)) :
    ∃! φ : T ⟶ J,
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (universalDegreeZeroPoincareClass f x₀ hx₀ e₀) = a := by
  let a₀ := rigidifiedPicardDegreeZeroFunctor.mk f x₀ hx₀ a ha
  refine ⟨e₀.homEquiv'.symm a₀, ?_, fun φ hφ ↦ ?_⟩
  · change RigidifiedLineBundleClass.pullback _ _ = a
    rw [← ι_homEquiv_eq_pullback_universalDegreeZeroPoincareClass f x₀ hx₀ e₀]
    have hsymm : e₀.homEquiv (e₀.homEquiv'.symm a₀) = a₀ := e₀.homEquiv'.apply_symm_apply a₀
    rw [hsymm]
    exact rigidifiedPicardDegreeZeroFunctorι_app_mk f x₀ hx₀ a ha
  · apply e₀.homEquiv'.injective
    apply rigidifiedPicardDegreeZeroFunctorι_app_injective f x₀ hx₀ (op T)
    have h₁ := ι_homEquiv_eq_pullback_universalDegreeZeroPoincareClass f x₀ hx₀ e₀ φ
    have h₂ : e₀.homEquiv (e₀.homEquiv'.symm a₀) = a₀ := e₀.homEquiv'.apply_symm_apply a₀
    have h₃ : (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T) a₀ = a :=
      rigidifiedPicardDegreeZeroFunctorι_app_mk f x₀ hx₀ a ha
    exact h₁.trans (hφ.trans (h₃.symm.trans (congrArg _ h₂.symm)))

/-- The Yoneda commutative group-scheme structure on a Jacobian scheme `J : Over S` representing
`rigidifiedPicardDegreeZeroFunctor f x₀ hx₀`. -/
@[instance_reducible]
def commGrpObjOfRepresentableByRigidifiedPicardDegreeZero (J : Over S)
    (e₀ : (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy J) :
    CommGrpObj J :=
  CommGrpObj.ofRepresentableBy J (rigidifiedPicardDegreeZeroFunctor f x₀ hx₀) e₀

/-- The Yoneda commutative group-scheme structure on `J : Over S` representing the unpointed
`relativePicardDegreeZeroFunctor f`. -/
@[instance_reducible]
def commGrpObjOfRepresentableByRelativePicardDegreeZero (J : Over S)
    (e₀ : (relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat).RepresentableBy J) :
    CommGrpObj J :=
  CommGrpObj.ofRepresentableBy J (relativePicardDegreeZeroFunctor f) e₀

end DegreeZero

/-! ### Strict Bundle-Level Universal Property Under Cohomological Rigidity -/

section Rigidity

/-- When a rigidified line bundle `A` along `s : T₀ ⟶ Y₀` has trivial rigidified automorphism
group (`A.autSubgroup = ⊥`), there is at most one rigidified isomorphism from `A` to any rigidified
line bundle `B` along `s`. -/
theorem subsingleton_rigidifiedIso_of_autSubgroup_eq_bot {T₀ Y₀ : Scheme.{u}} {s : T₀ ⟶ Y₀}
    {A B : RigidifiedLineBundle s} (hA : A.autSubgroup = ⊥) :
    Subsingleton {ψ : A.lineBundle.obj ≅ B.lineBundle.obj //
      (Scheme.Modules.pullback s).map ψ.hom ≫ B.rigidification.hom = A.rigidification.hom} := by
  refine ⟨fun ⟨ψ₁, hψ₁⟩ ⟨ψ₂, hψ₂⟩ ↦ Subtype.ext ?_⟩
  have hmem : Aut.of (ψ₂ ≪≫ ψ₁.symm) ∈ A.autSubgroup := by
    rw [RigidifiedLineBundle.mem_autSubgroup_iff]
    change (Scheme.Modules.pullback s).map (ψ₂.hom ≫ ψ₁.inv) ≫ A.rigidification.hom =
      A.rigidification.hom
    have hinv : (Scheme.Modules.pullback s).map ψ₁.inv ≫ A.rigidification.hom =
        B.rigidification.hom := by
      rw [← hψ₁, ← Category.assoc, ← Functor.map_comp, ψ₁.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Functor.map_comp, Category.assoc, hinv, hψ₂]
  rw [hA, Subgroup.mem_bot] at hmem
  have hone : ψ₂.hom ≫ ψ₁.inv = 𝟙 A.lineBundle.obj := congrArg (fun g ↦ g.asIso.hom) hmem
  ext1
  have hmul := hone =≫ ψ₁.hom
  simpa using hmul.symm

variable {S X : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- For any rigidified line bundle `Q` on `T ×_S X` along `x_{0, T}`, there exists a unique
classifying `S`-morphism `φ : T ⟶ P` along which `universalPoincareBundle f x₀ hx₀ e` admits a
rigidified isomorphism to `Q`. -/
theorem existsUnique_classifying_rigidifiedIso {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    {T : Over S} (Q : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) :
    ∃! φ : T ⟶ P, Nonempty
      {ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj //
        (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
          Q.rigidification.hom =
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom} := by
  have hequiv (φ : T ⟶ P) :
      Nonempty {ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj //
        (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
          Q.rigidification.hom =
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom} ↔
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (universalPoincareClass f x₀ hx₀ e) = RigidifiedLineBundleClass.mk Q := by
    rw [← mk_universalPoincareBundle f x₀ hx₀ e, RigidifiedLineBundleClass.pullback_mk,
      RigidifiedLineBundleClass.mk_eq_mk_iff, nonempty_subtype]
  simp_rw [hequiv]
  exact existsUnique_pullback_universalPoincareClass f x₀ hx₀ e T (RigidifiedLineBundleClass.mk Q)

/-- **Strict bundle-level universal property under cohomological rigidity**: if every rigidified
line bundle on `T ×_S X` along `x_{0, T}` has trivial automorphism group, then for every rigidified
line bundle `Q` over `T`:
1. there exists a unique classifying `S`-morphism `φ : T ⟶ P` such that the pullback of
   `universalPoincareBundle f x₀ hx₀ e` along `φ` is rigidified-isomorphic to `Q`, and
2. for `φ := e.homEquiv.symm (RigidifiedLineBundleClass.mk Q)`, there exists a **unique**
   isomorphism `ψ` of invertible `𝒪_{X_T}`-modules compatible with the rigidifications. -/
theorem existsUnique_rigidifiedIso_universalPoincareBundle {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    {T : Over S}
    (hRig : ∀ R : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T), R.autSubgroup = ⊥)
    (Q : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) :
    (∃! φ : T ⟶ P, Nonempty
      {ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj //
        (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
          Q.rigidification.hom =
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom}) ∧
    (let φ : T ⟶ P := e.homEquiv.symm (RigidifiedLineBundleClass.mk Q)
     ∃! ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
         (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj,
       (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
         Q.rigidification.hom =
       (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
         (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom) := by
  refine ⟨existsUnique_classifying_rigidifiedIso f x₀ hx₀ e Q, ?_⟩
  let φ : T ⟶ P := e.homEquiv.symm (RigidifiedLineBundleClass.mk Q)
  let A := RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
    (universalPoincareBundle f x₀ hx₀ e)
  have hmk : RigidifiedLineBundleClass.mk A = RigidifiedLineBundleClass.mk Q := by
    rw [← RigidifiedLineBundleClass.pullback_mk, mk_universalPoincareBundle,
      ← homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e φ]
    exact e.homEquiv'.apply_symm_apply (RigidifiedLineBundleClass.mk Q)
  obtain ⟨ψ, hψ⟩ := RigidifiedLineBundleClass.mk_eq_mk_iff.mp hmk
  have hsub := subsingleton_rigidifiedIso_of_autSubgroup_eq_bot (B := Q) (hRig A)
  exact ⟨ψ, hψ, fun ψ' hψ' ↦ congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨ψ', hψ'⟩ ⟨ψ, hψ⟩)⟩

/-- **Strict bundle-level universal property over flat test schemes**: when `f : X ⟶ S` is
quasi-compact and quasi-separated with `f_* 𝒪_X = 𝒪_S` on affine opens of `S`, every rigidified line
bundle `Q` over a flat `S`-scheme `T` determines a unique classifying morphism `φ : T ⟶ P` and a
unique rigidified isomorphism from the pullback of `universalPoincareBundle f x₀ hx₀ e` to `Q`. -/
theorem existsUnique_rigidifiedIso_universalPoincareBundle_of_flat
    [QuasiCompact f] [QuasiSeparated f] (hf : ∀ V : S.affineOpens, IsIso (f.app V))
    {P : Over S} (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    (T : Over S) [Flat T.hom] (Q : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) :
    (∃! φ : T ⟶ P, Nonempty
      {ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj //
        (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
          Q.rigidification.hom =
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom}) ∧
    (let φ : T ⟶ P := e.homEquiv.symm (RigidifiedLineBundleClass.mk Q)
     ∃! ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
         (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj,
       (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
         Q.rigidification.hom =
       (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
         (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom) :=
  existsUnique_rigidifiedIso_universalPoincareBundle f x₀ hx₀ e
    (RigidifiedLineBundle.autSubgroup_eq_bot_of_flat f hf x₀ hx₀ T) Q

/-- **Strict bundle-level universal property over arbitrary `K`-schemes**: when `X` is integral,
universally closed, and quasi-separated over `Spec K` for a field `K` with rational point `x₀`,
every rigidified line bundle `Q` over any test scheme `T : Over (Spec K)` determines a unique
classifying `K`-morphism `φ : T ⟶ P` and a unique rigidified isomorphism from the pullback of
`universalPoincareBundle f x₀ hx₀ e` to `Q`. -/
theorem existsUnique_rigidifiedIso_universalPoincareBundle_of_universallyClosed
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsIntegral X] [UniversallyClosed f] [QuasiSeparated f]
    (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 (Spec (.of K)))
    {P : Over (Spec (.of K))}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P)
    (T : Over (Spec (.of K))) (Q : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) :
    (∃! φ : T ⟶ P, Nonempty
      {ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj //
        (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
          Q.rigidification.hom =
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
          (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom}) ∧
    (let φ : T ⟶ P := e.homEquiv.symm (RigidifiedLineBundleClass.mk Q)
     ∃! ψ : (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
         (universalPoincareBundle f x₀ hx₀ e)).lineBundle.obj ≅ Q.lineBundle.obj,
       (Scheme.Modules.pullback (baseChangeSection f x₀ hx₀ T)).map ψ.hom ≫
         Q.rigidification.hom =
       (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
         (universalPoincareBundle f x₀ hx₀ e)).rigidification.hom) :=
  existsUnique_rigidifiedIso_universalPoincareBundle f x₀ hx₀ e
    (RigidifiedLineBundle.autSubgroup_eq_bot_of_universallyClosed f x₀ hx₀ T) Q

end Rigidity

/-! ### Base-Change Compatibility of the Universal Poincaré Class -/

section BaseChange

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- Compatibility of base-changed sections with `(pullbackRightPullbackFstIso g f T.hom).hom`, dual
to `baseChangeSection_comp_pullbackRightPullbackFstIso_inv`. -/
theorem baseChangeSection_comp_pullbackRightPullbackFstIso_hom (T : Over S') :
    baseChangeSection (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
      (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) T ≫
        (pullbackRightPullbackFstIso g f T.hom).hom =
      𝟙 T.left ≫ baseChangeSection f x₀ hx₀ ((Over.map g).obj T) := by
  rw [← cancel_mono (pullbackRightPullbackFstIso g f T.hom).inv]
  simp [baseChangeSection_comp_pullbackRightPullbackFstIso_inv]

/-- **Base-change compatibility of the universal Poincaré class** (forward comparison): for
`g : S' ⟶ S`, pulling the universal Poincaré class of the canonical base-changed representation on
`(Over.pullback g).obj P` back along `(pullbackRightPullbackFstIso g f _).inv` agrees with pulling
`universalPoincareClass f x₀ hx₀ e` back along the canonical projection
`(Over.mapPullbackAdj g).counit.app P : P_{S'} ⟶ P`. -/
theorem pullback_universalPoincareClass_baseChange {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_pullbackRightPullbackFstIso_inv f x₀ hx₀ g ((Over.pullback g).obj P))
      (universalPoincareClass (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
        (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
        (((Over.mapPullbackAdj g).representableByComp e).ofIso
          ((Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).symm _))) =
    RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ ((Over.mapPullbackAdj g).counit.app P))
      (universalPoincareClass f x₀ hx₀ e) := by
  set e' := ((Over.mapPullbackAdj g).representableByComp e).ofIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).symm _)
  have h₁ := rigidifiedPicardFunctorBaseChangeIso_hom_app_apply f g x₀ hx₀
    (op ((Over.pullback g).obj P)) (universalPoincareClass _ _ _ e')
  have key :
      universalPoincareClass _ _ _ e' =
        ((rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).inv.app
          (op ((Over.pullback g).obj P)))
          (((Over.mapPullbackAdj g).representableByComp e).homEquiv
            (𝟙 ((Over.pullback g).obj P))) := by
    rw [universalPoincareClass_def]
    rfl
  have hcounit :
      ((Over.mapPullbackAdj g).representableByComp e).homEquiv
        (𝟙 ((Over.pullback g).obj P)) =
      e.homEquiv ((Over.mapPullbackAdj g).counit.app P) := by
    refine ((Over.mapPullbackAdj g).representableByComp_homEquiv_apply e (𝟙 _)).trans ?_
    refine congrArg e.homEquiv ?_
    rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ :
      ((rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).hom.app (op ((Over.pullback g).obj P)))
        (universalPoincareClass _ _ _ e') =
      e.homEquiv ((Over.mapPullbackAdj g).counit.app P) :=
    (congrArg _ (key.trans (congrArg _ hcounit))).trans (Iso.inv_hom_id_app_apply _ _ _)
  exact h₁.symm.trans (h₂.trans (homEquiv_eq_pullback_universalPoincareClass f x₀ hx₀ e _))

/-- **Explicit formula for the base-changed universal Poincaré class**: for `g : S' ⟶ S`, the
universal Poincaré class of the canonical base-changed representation on `(Over.pullback g).obj P`
is obtained from `universalPoincareClass f x₀ hx₀ e` by pulling back along the canonical projection
`(Over.mapPullbackAdj g).counit.app P : (Over.map g).obj P_{S'} ⟶ P` and the associativity
isomorphism `(pullbackRightPullbackFstIso g f _).hom`. -/
theorem universalPoincareClass_baseChange {P : Over S}
    (e : (rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat).RepresentableBy P) :
    universalPoincareClass (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
      (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
      (((Over.mapPullbackAdj g).representableByComp e).ofIso
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (rigidifiedPicardFunctorBaseChangeIso f g x₀ hx₀).symm _)) =
    RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_pullbackRightPullbackFstIso_hom f g x₀ hx₀ ((Over.pullback g).obj P))
      (RigidifiedLineBundleClass.pullback
        (baseChangeSection_comp_pullback_map f x₀ hx₀ ((Over.mapPullbackAdj g).counit.app P))
        (universalPoincareClass f x₀ hx₀ e)) := by
  rw [← pullback_universalPoincareClass_baseChange f g x₀ hx₀ e]
  exact ((RigidifiedLineBundleClass.pullback_comp (Iso.hom_inv_id _) (Category.id_comp _)
    (baseChangeSection_comp_pullbackRightPullbackFstIso_inv f x₀ hx₀ g ((Over.pullback g).obj P))
    (baseChangeSection_comp_pullbackRightPullbackFstIso_hom f g x₀ hx₀ ((Over.pullback g).obj P))
    (by simp) _).trans (RigidifiedLineBundleClass.pullback_id rfl rfl _ _)).symm

end BaseChange

/-! ### Concrete Witnesses: Terminal Representation and Nontrivial Multiplicative Group Presheaf -/

section Witnesses

/-- For the identity family `𝟙 S : S ⟶ S` with section `𝟙 S`, every rigidified line-bundle class
over any test `S`-scheme `T` is trivial (`Pic(T ×_S S) / Pic(T) = 1`). -/
instance instSubsingletonRigidifiedLineBundleClassId (S : Scheme.{u}) (T : Over S) :
    Subsingleton
      (RigidifiedLineBundleClass (baseChangeSection (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S)) T)) := by
  refine ⟨fun a b ↦ ?_⟩
  apply (RigidifiedLineBundleClass.mk_toLineBundleClass_bijective
    (baseChangeSection_fst (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S)) T)).1
  rw [QuotientGroup.eq]
  let c := (RigidifiedLineBundleClass.toLineBundleClass a)⁻¹ *
    RigidifiedLineBundleClass.toLineBundleClass b
  refine ⟨LineBundleClass.pullbackHom (inv (pullback.fst T.hom (𝟙 S))) c, ?_⟩
  rw [← MonoidHom.comp_apply, LineBundleClass.pullbackHom_comp, IsIso.hom_inv_id,
    LineBundleClass.pullbackHom_id, MonoidHom.id_apply]

/-- Explicit representation of `rigidifiedPicardFunctor (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S))` by
the terminal `S`-scheme `𝟙_ (Over S)`: both `Hom_S(T, 𝟙_ (Over S))` and `Pic_{(S, id_S)/S}(T)` are
singletons for every `T : Over S`. -/
def rigidifiedPicardFunctorIdRepresentableByUnit (S : Scheme.{u}) :
    (rigidifiedPicardFunctor (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S)) ⋙
      forget CommGrpCat).RepresentableBy (𝟙_ (Over S)) where
  homEquiv {T} :=
    { toFun := fun _ ↦ (1 : RigidifiedLineBundleClass
        (baseChangeSection (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S)) T))
      invFun := fun _ ↦ toUnit T
      left_inv := fun φ ↦ (toUnit_unique φ (toUnit T)).symm
      right_inv := fun a ↦ @Subsingleton.elim
        (RigidifiedLineBundleClass (baseChangeSection (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S)) T))
        inferInstance _ a }
  homEquiv_comp {T _} _ _ := @Subsingleton.elim
    (RigidifiedLineBundleClass (baseChangeSection (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S)) T))
    inferInstance _ _

/-- The universal Poincaré class of `rigidifiedPicardFunctorIdRepresentableByUnit S` is the
trivial rigidified class `1`. -/
@[simp, grind =]
theorem universalPoincareClass_id_unit (S : Scheme.{u}) :
    universalPoincareClass (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S))
      (rigidifiedPicardFunctorIdRepresentableByUnit S) = 1 := by
  rw [universalPoincareClass_def]
  exact Subsingleton.elim _ _

/-- Consequently, `rigidifiedPicardFunctor (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S))` is representable
for every base scheme `S`. -/
theorem isRepresentable_rigidifiedPicardFunctor_id (S : Scheme.{u}) :
    (rigidifiedPicardFunctor (𝟙 S) (𝟙 S) (Category.id_comp (𝟙 S)) ⋙
      forget CommGrpCat).IsRepresentable :=
  (rigidifiedPicardFunctorIdRepresentableByUnit S).isRepresentable

/-- The contravariant commutative-group presheaf on `Over (Spec R)` represented by the
multiplicative group scheme `𝔾_{m, R} = DiagonalizableGroup.multiplicativeGroupScheme R`. -/
def multiplicativeCommGrpPresheaf (R : Type u) [CommRing R] :
    (Over (Spec (.of R)))ᵒᵖ ⥤ CommGrpCat.{u} :=
  let _ : GrpObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X :=
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).grp
  yonedaCommGrpObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X

/-- Explicit representation of `multiplicativeCommGrpPresheaf R` by
`(DiagonalizableGroup.multiplicativeGroupScheme R).X` in `Over (Spec R)`. -/
def multiplicativeCommGrpPresheafRepresentableBy (R : Type u) [CommRing R] :
    (multiplicativeCommGrpPresheaf R ⋙ forget CommGrpCat).RepresentableBy
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X :=
  let _ : GrpObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X :=
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).grp
  yonedaCommGrpObjRepresentableBy (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X

/-- `[Nontrivial]` witness over `Spec ℚ`: the commutative group of `ℚ`-points of the represented
commutative-group presheaf `multiplicativeCommGrpPresheaf ℚ` is nontrivial (`1 ≠ 2` in `ℚˣ`). -/
scoped instance instNontrivialMultiplicativeCommGrpPresheafRat :
    Nontrivial ((multiplicativeCommGrpPresheaf ℚ).obj
      (op ((Spec (.of ℚ)).asOver (Spec (.of ℚ))))) := by
  let _ : GrpObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ).X :=
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ).grp
  let eqv := TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ℚ) (A := ℚ)
  have hne : (Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) ≠ 1 := by
    intro h
    have hv := congrArg Units.val h
    norm_num at hv
  exact ⟨eqv.symm 1, eqv.symm (Units.mk0 2 (by norm_num)),
    fun h ↦ hne (eqv.symm.injective h.symm)⟩

end Witnesses

end

end TauCeti.AlgebraicGeometry
