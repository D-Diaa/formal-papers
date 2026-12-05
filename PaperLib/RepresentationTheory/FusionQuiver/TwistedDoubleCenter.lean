module

public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Rigid
public import PaperLib.RepresentationTheory.FusionQuiver.TwistedDouble
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Center.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

import Mathlib.Tactic.Group
import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# Drinfeld Center Equivalence, Abelianness, and Rigidity for $D^\omega(G)$

Establishes the braided $k$-linear strong monoidal equivalence between the Dijkgraaf--Pasquier--
Roche twisted quantum double representation category `TwistedDoubleRep k G ω` and the Drinfeld
center `Center (PointedGradedVec k G ω)` of the pointed fusion category `Vec_G^ω`, and transfers
abelian and rigid monoidal structures across the equivalence (dropping `[DecidableEq G]`) under
standard Lean axioms.

## Main declarations

* `CategoryTheory.MonoidalCategory.TwistedDoubleRep.toCenter`,
  `CategoryTheory.MonoidalCategory.TwistedDoubleRep.fromCenter`,
  `CategoryTheory.MonoidalCategory.twistedDoubleEquivCenter`: the braided $k$-linear strong
  monoidal equivalence `TwistedDoubleRep k G ω ≌ Center (PointedGradedVec k G ω)` with
  `Functor.Additive`, `Functor.Linear k`, `Functor.Monoidal`, and `Functor.Braided`.
* `CategoryTheory.MonoidalCategory.TwistedDoubleRep.instHasFiniteLimits`,
  `CategoryTheory.MonoidalCategory.TwistedDoubleRep.instHasFiniteBiproducts`,
  `CategoryTheory.MonoidalCategory.TwistedDoubleRep.instAbelian`,
  `CategoryTheory.MonoidalCategory.TwistedDoubleRep.instRigidCategory`: abelian and rigid
  monoidal category structures on `TwistedDoubleRep k G ω` without `[DecidableEq G]`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory
open scoped TensorProduct BigOperators

universe u v

namespace CategoryTheory.MonoidalCategory

/-! ### Part 1: Braided $k$-Linear Monoidal Equivalence with `Center (PointedGradedVec k G ω)` -/

namespace TwistedDoubleRep

section CenterEquiv

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : NormalizedThreeCocycle G k}

private def ρGrade (X : TwistedDoubleRep k G ω) (x a b : G) (hab : x * a * x⁻¹ = b) :
    X.gradeSubmodule a →ₗ[k] X.gradeSubmodule b :=
  ((X.ρ x).comp (X.gradeSubmodule a).subtype).codRestrict (X.gradeSubmodule b) fun v ↦
    hab ▸ X.ρ_mem_gradeSubmodule x a v.2

private def ρInvGrade (X : TwistedDoubleRep k G ω) (x a b : G) (hab : x⁻¹ * a * x = b) :
    X.gradeSubmodule a →ₗ[k] X.gradeSubmodule b :=
  ((X.ρInv x).comp (X.gradeSubmodule a).subtype).codRestrict (X.gradeSubmodule b) fun v ↦
    hab ▸ X.ρInv_mem_gradeSubmodule x a v.2

private def projToGrade (X : TwistedDoubleRep k G ω) (g : G) : X →ₗ[k] X.gradeSubmodule g :=
  (X.proj g).codRestrict (X.gradeSubmodule g) fun v ↦ X.proj_mem_gradeSubmodule g v

/-- Underlying $G$-graded vector space of a `TwistedDoubleRep k G ω`. -/
abbrev toGraded (X : TwistedDoubleRep k G ω) : PointedGradedVec k G ω :=
  ⟨fun g ↦ FGModuleCat.of k (X.gradeSubmodule g)⟩

/-- Action of `toGraded` on morphisms. -/
def toGradedMap {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) : toGraded X ⟶ toGraded Y :=
  ⟨fun g ↦ PointedGradedVec.fgHom <|
    (φ.hom.hom.hom.comp (X.gradeSubmodule g).subtype).codRestrict (Y.gradeSubmodule g) fun v ↦
      φ.map_mem_gradeSubmodule g v.2⟩

omit [DecidableEq G] in
private lemma toGradedMap_apply {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) (g : G)
    (v : X.gradeSubmodule g) :
    ((toGradedMap φ).app g).hom.hom v = ⟨φ.hom.hom.hom v.1, φ.map_mem_gradeSubmodule g v.2⟩ :=
  rfl

omit [DecidableEq G] in
private lemma toGradedMap_coe {X Y : TwistedDoubleRep k G ω} (φ : X ⟶ Y) (g : G)
    (v : X.gradeSubmodule g) : (((toGradedMap φ).app g).hom.hom v).1 = φ.hom.hom.hom v.1 := rfl

omit [DecidableEq G] in
private lemma toGraded_degEquiv_coe {X : TwistedDoubleRep k G ω} {p q : G} (e : p = q)
    (z : (toGraded X).deg p) : (PointedGradedVec.degEquiv (V := toGraded X) e z).1 = z.1 := by
  cases e; rfl

omit [DecidableEq G] in
private lemma ρGrade_coe (X : TwistedDoubleRep k G ω) (x a b : G) (hab : x * a * x⁻¹ = b)
    (v : X.gradeSubmodule a) : (ρGrade X x a b hab v).1 = X.ρ x v.1 := rfl

private lemma pgv_whiskerLeft (U : PointedGradedVec k G ω) {V W : PointedGradedVec k G ω}
    (f : V ⟶ W) : U ◁ f = PointedGradedVec.whiskerLeft U f := rfl

private lemma pgv_whiskerRight {U V : PointedGradedVec k G ω} (f : U ⟶ V)
    (W : PointedGradedVec k G ω) : f ▷ W = PointedGradedVec.whiskerRight f W := rfl

private lemma pgv_associator (U V W : PointedGradedVec k G ω) :
    α_ U V W = PointedGradedVec.associator U V W := rfl

private lemma pgv_leftUnitor (U : PointedGradedVec k G ω) :
    λ_ U = PointedGradedVec.leftUnitor U := rfl

private lemma pgv_rightUnitor (U : PointedGradedVec k G ω) :
    ρ_ U = PointedGradedVec.rightUnitor U := rfl

omit [Fintype G] [DecidableEq G] in
private lemma degEquiv_self {V : PointedGradedVec k G ω} {g : G} (e : g = g) (v : V.deg g) :
    PointedGradedVec.degEquiv (V := V) e v = v :=
  PointedGradedVec.degEquiv_rfl (V := V) g ▸ rfl

private def toHalfBraidingHom (X : TwistedDoubleRep k G ω) (U : PointedGradedVec k G ω) (g : G) :
    ((toGraded X ⊗ U).deg g : Type (max u v)) →ₗ[k] ((U ⊗ toGraded X).deg g : Type (max u v)) :=
  LinearMap.pi fun x ↦
    (TensorProduct.comm k (X.gradeSubmodule (x⁻¹ * g)) (U.deg x)).toLinearMap ∘ₗ
      TensorProduct.map
        (ρInvGrade X x (g * x⁻¹) (x⁻¹ * g) (by group))
        (PointedGradedVec.degEquiv (V := U) (show (g * x⁻¹)⁻¹ * g = x by group)).toLinearMap ∘ₗ
      LinearMap.proj (R := k)
        (φ := fun a ↦ (X.gradeSubmodule a : Type (max u v)) ⊗[k] U.deg (a⁻¹ * g)) (g * x⁻¹)

private def toHalfBraidingInv (X : TwistedDoubleRep k G ω) (U : PointedGradedVec k G ω) (g : G) :
    ((U ⊗ toGraded X).deg g : Type (max u v)) →ₗ[k] ((toGraded X ⊗ U).deg g : Type (max u v)) :=
  LinearMap.pi fun a ↦
    (TensorProduct.comm k (U.deg (a⁻¹ * g)) (X.gradeSubmodule a)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id
        (ρGrade X (a⁻¹ * g) ((a⁻¹ * g)⁻¹ * g) a (by group)) ∘ₗ
      LinearMap.proj (R := k)
        (φ := fun x ↦ (U.deg x : Type (max u v)) ⊗[k] X.gradeSubmodule (x⁻¹ * g)) (a⁻¹ * g)

private lemma toHalfBraidingHom_single (X : TwistedDoubleRep k G ω) (U : PointedGradedVec k G ω)
    (g a : G) (v : X.gradeSubmodule a) (u : U.deg (a⁻¹ * g)) :
    toHalfBraidingHom X U g (Pi.single a (v ⊗ₜ[k] u)) =
      Pi.single (a⁻¹ * g) (u ⊗ₜ[k] ρInvGrade X (a⁻¹ * g) a ((a⁻¹ * g)⁻¹ * g) (by group) v) := by
  funext x
  rw [toHalfBraidingHom, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  by_cases hxa : x = a⁻¹ * g
  · subst hxa; rw [Pi.single_eq_same]
    refine (by rintro _ rfl e₁ e₂; simp [Pi.single_eq_same, PointedGradedVec.degEquiv_rfl] :
      ∀ (a' : G), a' = a → ∀ (e₁ : a'⁻¹ * g = a⁻¹ * g)
          (e₂ : (a⁻¹ * g)⁻¹ * a' * (a⁻¹ * g) = (a⁻¹ * g)⁻¹ * g),
        (TensorProduct.comm k (X.gradeSubmodule ((a⁻¹ * g)⁻¹ * g)) (U.deg (a⁻¹ * g)))
          (TensorProduct.map (ρInvGrade X (a⁻¹ * g) a' ((a⁻¹ * g)⁻¹ * g) e₂)
            (PointedGradedVec.degEquiv (V := U) e₁).toLinearMap
            ((Pi.single a (v ⊗ₜ[k] u) : ∀ c, X.gradeSubmodule c ⊗[k] U.deg (c⁻¹ * g)) a')) =
          u ⊗ₜ[k] ρInvGrade X (a⁻¹ * g) a ((a⁻¹ * g)⁻¹ * g) (by group) v)
      (g * (a⁻¹ * g)⁻¹) (by group) _ _
  · have hne : g * x⁻¹ ≠ a := fun heq ↦ hxa (by
      have := congrArg (fun t ↦ a⁻¹ * t * x) heq; simpa [mul_assoc] using this.symm)
    rw [Pi.single_eq_of_ne hne, map_zero, map_zero, Pi.single_eq_of_ne hxa]

private lemma toHalfBraidingInv_single (X : TwistedDoubleRep k G ω) (U : PointedGradedVec k G ω)
    (g x : G) (u : U.deg x) (v : X.gradeSubmodule (x⁻¹ * g)) :
    toHalfBraidingInv X U g (Pi.single x (u ⊗ₜ[k] v)) =
      Pi.single (g * x⁻¹) (ρGrade X x (x⁻¹ * g) (g * x⁻¹) (by group) v ⊗ₜ[k]
        PointedGradedVec.degEquiv (V := U) (show x = (g * x⁻¹)⁻¹ * g by group) u) := by
  funext a
  rw [toHalfBraidingInv, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  by_cases ha : a = g * x⁻¹
  · subst ha; rw [Pi.single_eq_same]
    refine (by rintro _ rfl e₁ e₂; simp [Pi.single_eq_same, PointedGradedVec.degEquiv_rfl] :
      ∀ (x' : G), x' = x → ∀ (e₁ : x' * (x'⁻¹ * g) * x'⁻¹ = g * x⁻¹) (e₂ : x = x'),
        (TensorProduct.comm k (U.deg x') (X.gradeSubmodule (g * x⁻¹)))
          (TensorProduct.map LinearMap.id (ρGrade X x' (x'⁻¹ * g) (g * x⁻¹) e₁)
            ((Pi.single x (u ⊗ₜ[k] v) : ∀ c, U.deg c ⊗[k] X.gradeSubmodule (c⁻¹ * g)) x')) =
          ρGrade X x (x⁻¹ * g) (g * x⁻¹) (by group) v ⊗ₜ[k]
            PointedGradedVec.degEquiv (V := U) e₂ u) ((g * x⁻¹)⁻¹ * g) (by group) _ _
  · have hne : a⁻¹ * g ≠ x := fun heq ↦ ha (by
      have := congrArg (fun t ↦ a * t * x⁻¹) heq; simpa [mul_assoc] using this.symm)
    rw [Pi.single_eq_of_ne hne, map_zero, map_zero, Pi.single_eq_of_ne ha]

private def toHalfBraidingIso (X : TwistedDoubleRep k G ω) (U : PointedGradedVec k G ω) :
    toGraded X ⊗ U ≅ U ⊗ toGraded X where
  hom := ⟨fun g ↦ PointedGradedVec.fgHom (toHalfBraidingHom X U g)⟩
  inv := ⟨fun g ↦ PointedGradedVec.fgHom (toHalfBraidingInv X U g)⟩
  hom_inv_id := PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
    PointedGradedVec.pi_tensor_hom_ext fun a v u ↦ by
      change toHalfBraidingInv X U g (toHalfBraidingHom X U g (Pi.single a (v ⊗ₜ[k] u))) = _
      rw [toHalfBraidingHom_single, toHalfBraidingInv_single]
      refine (by
          rintro _ rfl e₁ e₂; simp only [PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply]
          congr 1; congr 1; apply Subtype.ext; exact X.ρ_ρInv_apply _ v.1 :
        ∀ (a' : G), a' = a →
          ∀ (e₁ : (a⁻¹ * g) * ((a⁻¹ * g)⁻¹ * g) * (a⁻¹ * g)⁻¹ = a') (e₂ : a⁻¹ * g = a'⁻¹ * g),
          Pi.single (M := fun c ↦ (X.gradeSubmodule c : Type (max u v)) ⊗[k] U.deg (c⁻¹ * g)) a'
            (ρGrade X (a⁻¹ * g) ((a⁻¹ * g)⁻¹ * g) a' e₁
              (ρInvGrade X (a⁻¹ * g) a ((a⁻¹ * g)⁻¹ * g) (by group) v) ⊗ₜ[k]
              PointedGradedVec.degEquiv (V := U) e₂ u) = Pi.single a (v ⊗ₜ[k] u))
        _ (by group) _ _
  inv_hom_id := PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
    PointedGradedVec.pi_tensor_hom_ext fun x u v ↦ by
      change toHalfBraidingHom X U g (toHalfBraidingInv X U g (Pi.single x (u ⊗ₜ[k] v))) = _
      rw [toHalfBraidingInv_single, toHalfBraidingHom_single]
      refine (by
          rintro _ rfl e₁ e₂; simp only [PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply]
          congr 1; congr 1; apply Subtype.ext; exact X.ρInv_ρ_apply _ v.1 :
        ∀ (x' : G), x' = x → ∀ (e₁ : x = x') (e₂ : x'⁻¹ * (g * x⁻¹) * x' = x'⁻¹ * g),
          Pi.single (M := fun c ↦ (U.deg c : Type (max u v)) ⊗[k] X.gradeSubmodule (c⁻¹ * g)) x'
            (PointedGradedVec.degEquiv (V := U) e₁ u ⊗ₜ[k]
              ρInvGrade X x' (g * x⁻¹) (x'⁻¹ * g) e₂
                (ρGrade X x (x⁻¹ * g) (g * x⁻¹) (by group) v)) = Pi.single x (u ⊗ₜ[k] v))
        _ (by group) _ _

private lemma toHalfBraiding_monoidal (X : TwistedDoubleRep k G ω)
    (U U' : PointedGradedVec k G ω) :
    (toHalfBraidingIso X (U ⊗ U')).hom =
      (α_ (toGraded X) U U').inv ≫ (toHalfBraidingIso X U).hom ▷ U' ≫
        (α_ U (toGraded X) U').hom ≫ U ◁ (toHalfBraidingIso X U').hom ≫
        (α_ U U' (toGraded X)).inv := by
  let eL : toGraded X ⊗ (U ⊗ U') ≅ (U ⊗ U') ⊗ toGraded X := toHalfBraidingIso X (U ⊗ U')
  let eR : toGraded X ⊗ (U ⊗ U') ≅ (U ⊗ U') ⊗ toGraded X :=
    (α_ (toGraded X) U U').symm ≪≫ whiskerRightIso (toHalfBraidingIso X U) U' ≪≫
      α_ U (toGraded X) U' ≪≫ whiskerLeftIso U (toHalfBraidingIso X U') ≪≫
      (α_ U U' (toGraded X)).symm
  suffices hinv : eL.inv = eR.inv by
    have hs : eL.symm = eR.symm := Iso.ext hinv
    simpa only [eL, eR, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Category.assoc] using congrArg Iso.inv hs
  refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
    PointedGradedVec.triple_left_hom_ext (U := U) (V := U') (W := toGraded X)
      fun b c u u' v ↦ ?_
  simp only [eL, eR, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
    pgv_associator, pgv_whiskerLeft, pgv_whiskerRight, PointedGradedVec.associator_hom_app,
    PointedGradedVec.associator_inv_app]
  rw [show ((toHalfBraidingIso X (U ⊗ U')).inv.app g).hom.hom =
      toHalfBraidingInv X (U ⊗ U') g from rfl,
    toHalfBraidingInv_single, PointedGradedVec.assocHomLinear_single, map_smul, map_smul,
    map_smul, map_smul, PointedGradedVec.whiskerLeft_single,
    show ((toHalfBraidingIso X U').inv.app (c⁻¹ * g)).hom.hom =
      toHalfBraidingInv X U' (c⁻¹ * g) from rfl,
    toHalfBraidingInv_single, PointedGradedVec.assocInvLinear_single, map_smul, map_smul,
    PointedGradedVec.whiskerRight_single,
    show ((toHalfBraidingIso X U).inv.app (c * (c⁻¹ * g * (c⁻¹ * b)⁻¹))).hom.hom =
      toHalfBraidingInv X U (c * (c⁻¹ * g * (c⁻¹ * b)⁻¹)) from rfl,
    toHalfBraidingInv_single, PointedGradedVec.assocHomLinear_single, smul_smul, smul_smul]
  let d : G := c⁻¹ * b; let h : G := b⁻¹ * g; let a : G := g * b⁻¹
  have h1 : c * (c⁻¹ * g * d⁻¹) * c⁻¹ = a := by simp only [a, d]; group
  have h2 : c⁻¹ * (c * (c⁻¹ * g * d⁻¹)) = c⁻¹ * g * d⁻¹ := inv_mul_cancel_left _ _
  have h3 : (c * (c⁻¹ * g * d⁻¹))⁻¹ * g = d := by simp only [d]; group
  have h4 : (c * (c⁻¹ * g * d⁻¹) * c⁻¹)⁻¹ * (c * (c⁻¹ * g * d⁻¹)) = c := by group
  have h5 : (c⁻¹ * g * d⁻¹)⁻¹ * (c⁻¹ * g) = d := by group
  have hρmul : (ρGrade X c (c⁻¹ * g * d⁻¹) a (by simp only [a, d]; group)
      (ρGrade X d h (c⁻¹ * g * d⁻¹) (by simp only [d, h]; group) v)).1 =
      (ω.transgressedTwoCochain a c d : k) •
        (ρGrade X b h a (by simp only [a, h]; group) v).1 := by
    have hcd : c * d = b := by simp [d]
    have hconj : b * h * b⁻¹ = a := by simp only [a, h]; group
    simpa [ρGrade, hcd, hconj] using X.ρ_mul_apply_of_mem c d h v.2
  have hθ : (ω.ω c d h : k) * ((ω.ω c (c⁻¹ * g * d⁻¹) ((c⁻¹ * g * d⁻¹)⁻¹ * (c⁻¹ * g)))⁻¹ : k) *
      (ω.ω (c * (c⁻¹ * g * d⁻¹) * c⁻¹) ((c * (c⁻¹ * g * d⁻¹) * c⁻¹)⁻¹ * (c * (c⁻¹ * g * d⁻¹)))
        ((c * (c⁻¹ * g * d⁻¹))⁻¹ * g) : k) * (ω.transgressedTwoCochain a c d : k) = 1 := by
    rw [h4, h1, h3, h5, NormalizedThreeCocycle.transgressedTwoCochain_def]
    have hc1 : c⁻¹ * a * c = c⁻¹ * g * d⁻¹ := by simp only [a, d]; group
    have hc2 : (c * d)⁻¹ * a * (c * d) = h := by simp only [a, d, h]; group
    rw [hc1, hc2]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    calc _ = ((ω.ω c (c⁻¹ * g * d⁻¹) d : k)⁻¹ * (ω.ω c (c⁻¹ * g * d⁻¹) d : k)) *
            ((ω.ω a c d : k) * (ω.ω a c d : k)⁻¹) * ((ω.ω c d h : k) * (ω.ω c d h : k)⁻¹) := by
          ring
      _ = 1 := by
        rw [inv_mul_cancel₀ (ω.ω _ _ _).ne_zero, mul_inv_cancel₀ (ω.ω _ _ _).ne_zero,
          mul_inv_cancel₀ (ω.ω _ _ _).ne_zero]; ring
  have hcast : ∀ (a' c' : G) (ha' : a = a') (hc' : c = c') (e₂ : d = c'⁻¹ * (a'⁻¹ * g))
      (wX : X.gradeSubmodule a') (hwX : wX.1 = (ω.transgressedTwoCochain a c d : k) •
        (ρGrade X b h a (by simp only [a, h]; group) v).1),
      (ω.ω c d h : k) • (((ω.ω c (c⁻¹ * g * d⁻¹) ((c⁻¹ * g * d⁻¹)⁻¹ * (c⁻¹ * g)))⁻¹ : k) •
        ((ω.ω (c * (c⁻¹ * g * d⁻¹) * c⁻¹)
            ((c * (c⁻¹ * g * d⁻¹) * c⁻¹)⁻¹ * (c * (c⁻¹ * g * d⁻¹)))
            ((c * (c⁻¹ * g * d⁻¹))⁻¹ * g) : k) •
          Pi.single (M := fun x ↦ (X.gradeSubmodule x : Type (max u v)) ⊗[k]
              ((U ⊗ U').deg (x⁻¹ * g) : Type (max u v))) a'
            (wX ⊗ₜ[k] Pi.single c' (PointedGradedVec.degEquiv (V := U) hc' u ⊗ₜ[k]
              PointedGradedVec.degEquiv (V := U') e₂ u')))) =
      Pi.single a (ρGrade X b h a (by simp only [a, h]; group) v ⊗ₜ[k]
        PointedGradedVec.degEquiv (V := U ⊗ U') (show b = a⁻¹ * g by simp only [a]; group)
          (Pi.single c (u ⊗ₜ[k] u'))) := by
    rintro _ _ rfl rfl e₂ wX hwX
    have hwX' : wX = (ω.transgressedTwoCochain a c d : k) •
        ρGrade X b h a (by simp only [a, h]; group) v := Subtype.ext hwX
    rw [hwX', ← TensorProduct.smul_tmul', Pi.single_smul, smul_smul, smul_smul, smul_smul, hθ,
      one_smul, PointedGradedVec.degEquiv_tensorObj_single (k := k) (Y := U) (Z := U')]
    simp only [PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply]
  have hfin := hcast (c * (c⁻¹ * g * d⁻¹) * c⁻¹)
    ((c * (c⁻¹ * g * d⁻¹) * c⁻¹)⁻¹ * (c * (c⁻¹ * g * d⁻¹))) h1.symm h4.symm
    (by rw [h4, h1]; simp only [a, d]; group)
    (ρGrade X c _ _ (by group) (PointedGradedVec.degEquiv (V := toGraded X) h2.symm
      (ρGrade X d _ _ (by simp only [d]; group) (PointedGradedVec.degEquiv (V := toGraded X)
        (PointedGradedVec.inv_mul_cancel_step b c g).symm v))))
    (by rw [ρGrade_coe, toGraded_degEquiv_coe, ρGrade_coe, toGraded_degEquiv_coe]; exact hρmul)
  dsimp only [a, d, h] at hfin
  simp only [smul_smul, ← mul_assoc, PointedGradedVec.degEquiv_apply_degEquiv] at hfin ⊢
  exact hfin.symm

/-- Half-braiding on `toGraded X` induced by the twisted $G$-action of `X`. -/
def toHalfBraiding (X : TwistedDoubleRep k G ω) : HalfBraiding (toGraded X) where
  β := toHalfBraidingIso X
  monoidal := toHalfBraiding_monoidal X
  naturality {U U'} f := PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
    PointedGradedVec.pi_tensor_hom_ext fun a v u ↦ by
      simp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
        pgv_whiskerLeft, pgv_whiskerRight]
      change toHalfBraidingHom X U' g
          (((PointedGradedVec.whiskerLeft (toGraded X) f).app g).hom.hom
            (Pi.single a (v ⊗ₜ[k] u))) =
        ((PointedGradedVec.whiskerRight f (toGraded X)).app g).hom.hom
          (toHalfBraidingHom X U g (Pi.single a (v ⊗ₜ[k] u)))
      rw [PointedGradedVec.whiskerLeft_single, toHalfBraidingHom_single,
        toHalfBraidingHom_single, PointedGradedVec.whiskerRight_single]

variable (k G ω) in
/-- Functor `toCenter : TwistedDoubleRep k G ω ⥤ Center (PointedGradedVec k G ω)`. -/
def toCenter : TwistedDoubleRep k G ω ⥤ Center (PointedGradedVec k G ω) where
  obj X := ⟨toGraded X, toHalfBraiding X⟩
  map φ :=
    { f := toGradedMap φ
      comm := fun U ↦ PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
        PointedGradedVec.pi_tensor_hom_ext fun a v u ↦ by
          simp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
            pgv_whiskerLeft, pgv_whiskerRight]
          change toHalfBraidingHom _ U g (((PointedGradedVec.whiskerRight (toGradedMap φ) U).app
              g).hom.hom (Pi.single a (v ⊗ₜ[k] u))) =
            ((PointedGradedVec.whiskerLeft U (toGradedMap φ)).app g).hom.hom
              (toHalfBraidingHom _ U g (Pi.single a (v ⊗ₜ[k] u)))
          rw [PointedGradedVec.whiskerRight_single, toHalfBraidingHom_single,
            toHalfBraidingHom_single, PointedGradedVec.whiskerLeft_single]
          congr 1; congr 1; apply Subtype.ext; exact (φ.comm_ρInv_apply _ v.1).symm }
  map_id _ := Center.ext _ _ (PointedGradedVec.hom_ext fun _ ↦ FGModuleCat.hom_ext <| rfl)
  map_comp _ _ := Center.ext _ _ (PointedGradedVec.hom_ext fun _ ↦ FGModuleCat.hom_ext <| rfl)

instance instAdditiveToCenter : (toCenter k G ω).Additive where
  map_add := Center.ext _ _ (PointedGradedVec.hom_ext fun _ ↦ FGModuleCat.hom_ext <| rfl)

instance instLinearToCenter : (toCenter k G ω).Linear k where
  map_smul _ _ := Center.ext _ _ (PointedGradedVec.hom_ext fun _ ↦ FGModuleCat.hom_ext <| rfl)

/-! #### Strong Monoidal and Braided Structure on `toCenter` -/

private def εHomGraded :
    PointedGradedVec.simpleObj (k := k) (ω := ω) 1 ⟶ toGraded (𝟙_ (TwistedDoubleRep k G ω)) :=
  ⟨fun g ↦ PointedGradedVec.fgHom <|
    if hg : g = 1 then
      (((ULift.moduleEquiv (R := k) (M := k)).symm.toLinearMap.comp
        ((PointedGradedVec.simpleObjDegSelfEquiv (k := k) (ω := ω) 1).toLinearMap.comp
          (PointedGradedVec.degEquiv
            (V := PointedGradedVec.simpleObj 1) hg).toLinearMap)).codRestrict
          ((𝟙_ (TwistedDoubleRep k G ω)).gradeSubmodule g) fun _ ↦ by
            subst hg; exact mem_gradeSubmodule_tensorUnit_one _)
    else 0⟩

private def εInvGraded :
    toGraded (𝟙_ (TwistedDoubleRep k G ω)) ⟶ PointedGradedVec.simpleObj (k := k) (ω := ω) 1 :=
  ⟨fun g ↦ if hg : g = 1 then PointedGradedVec.fgHom <|
    (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj 1) hg.symm).toLinearMap ∘ₗ
      (PointedGradedVec.simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm.toLinearMap ∘ₗ
      ULift.moduleEquiv.toLinearMap ∘ₗ
      ((𝟙_ (TwistedDoubleRep k G ω)).gradeSubmodule g).subtype
  else 0⟩

private def εIsoCenterHom :
    𝟙_ (Center (PointedGradedVec k G ω)) ⟶
      (toCenter k G ω).obj (𝟙_ (TwistedDoubleRep k G ω)) where
  f := εHomGraded
  comm U := by
    rw [Center.tensorUnit_β]
    change εHomGraded ▷ U ≫ (toHalfBraidingIso (𝟙_ (TwistedDoubleRep k G ω)) U).hom =
      ((PointedGradedVec.leftUnitor U).hom ≫ (PointedGradedVec.rightUnitor U).inv) ≫
        U ◁ εHomGraded
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun a u v ↦ ?_
    by_cases ha : a = 1
    · subst ha
      simp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
        pgv_whiskerRight, pgv_whiskerLeft]
      rw [PointedGradedVec.whiskerRight_single, PointedGradedVec.leftUnitor_hom_single,
        map_smul, PointedGradedVec.rightUnitor_inv_apply, map_smul,
        PointedGradedVec.whiskerLeft_single]
      erw [toHalfBraidingHom_single]
      have h1 : (1 : G)⁻¹ * g = g := by simp
      have hcast : ∀ (g' : G) (hg' : g' = g) (v' : U.deg g')
          (c₁ : (𝟙_ (TwistedDoubleRep k G ω)).gradeSubmodule 1)
          (hc₁ : c₁.1.down = PointedGradedVec.simpleObjDegSelfEquiv 1 u)
          (c₂ : (𝟙_ (TwistedDoubleRep k G ω)).gradeSubmodule (g⁻¹ * g))
          (hc₂ : c₂.1.down = 1),
          Pi.single (M := fun x ↦ (U.deg x : Type (max u v)) ⊗[k]
              ((𝟙_ (TwistedDoubleRep k G ω)).gradeSubmodule (x⁻¹ * g) : Type (max u v))) g'
            (v' ⊗ₜ[k] ρInvGrade (tensorUnit (k := k) (G := G) (ω := ω)) g' 1 (g'⁻¹ * g)
              (by rw [hg']; group) c₁) =
          PointedGradedVec.simpleObjDegSelfEquiv 1 u •
            Pi.single g (PointedGradedVec.degEquiv (V := U) hg' v' ⊗ₜ[k] c₂) := by
        rintro _ rfl v' c₁ hc₁ c₂ hc₂
        rw [← Pi.single_smul, ← TensorProduct.tmul_smul]; congr 1; congr 1; apply Subtype.ext
        simp only [ρInvGrade, LinearMap.codRestrict_apply, LinearMap.comp_apply,
          LinearMap.id_apply, Submodule.coe_subtype,
          ρInv_apply_of_mem _ _ 1 (mem_gradeSubmodule_tensorUnit_one _),
          NormalizedThreeCocycle.transgressedTwoCochain_one_grade, inv_one, Units.val_one,
          one_smul]
        ext; rw [hc₁, SetLike.val_smul, ULift.smul_down, hc₂, smul_eq_mul, mul_one]
      simp only [εHomGraded, PointedGradedVec.fgHom_hom_hom, inv_mul_cancel, ↓reduceDIte]
      refine hcast _ h1 v _ rfl _ ?_
      change (PointedGradedVec.simpleObjDegSelfEquiv 1
        (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj 1) _
          (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj 1) _
            (PointedGradedVec.simpleObjUnit 1)))) = 1
      rw [PointedGradedVec.degEquiv_apply_degEquiv]; erw [degEquiv_self]
      exact PointedGradedVec.simpleObjDegSelfEquiv_unit 1
    · have hu : u = 0 := @Subsingleton.elim ((PointedGradedVec.simpleObj 1).deg a)
        (PointedGradedVec.subsingleton_simpleObj_deg_ne (k := k) (ω := ω) ha) u 0
      subst hu; simp

private def εIsoCenter :
    𝟙_ (Center (PointedGradedVec k G ω)) ≅
      (toCenter k G ω).obj (𝟙_ (TwistedDoubleRep k G ω)) := by
  have : IsIso (εIsoCenterHom (k := k) (G := G) (ω := ω)).f := by
    change IsIso (εHomGraded (k := k) (G := G) (ω := ω))
    refine ⟨εInvGraded, PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
        LinearMap.ext fun u ↦ ?_,
      PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_⟩
    · by_cases hg : g = 1
      · subst hg
        simp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
          εHomGraded, εInvGraded, ↓reduceDIte, PointedGradedVec.fgHom_hom_hom,
          LinearMap.codRestrict_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
          PointedGradedVec.id_app, FGModuleCat.hom_hom_id, LinearMap.id_apply]
        erw [degEquiv_self, LinearEquiv.symm_apply_apply, degEquiv_self]
      · exact (PointedGradedVec.subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hg).elim _ _
    · by_cases hg : g = 1
      · subst hg; apply Subtype.ext; apply ULift.ext
        simp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
          εHomGraded, εInvGraded, ↓reduceDIte, PointedGradedVec.fgHom_hom_hom,
          LinearMap.codRestrict_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
          PointedGradedVec.id_app, FGModuleCat.hom_hom_id, LinearMap.id_apply]
        erw [degEquiv_self, degEquiv_self]
        exact (PointedGradedVec.simpleObjDegSelfEquiv 1).apply_symm_apply v.1.down
      · exact Subtype.ext <| (eq_zero_of_mem_gradeSubmodule_tensorUnit_ne hg
            (((εInvGraded ≫ εHomGraded).app g).hom.hom v).2).trans
          (eq_zero_of_mem_gradeSubmodule_tensorUnit_ne hg v.2).symm
  exact Center.isoMk εIsoCenterHom

private def μTermLinear (X Y : TwistedDoubleRep k G ω) (g a : G) :
    ((X.gradeSubmodule a : Type (max u v)) ⊗[k] Y.gradeSubmodule (a⁻¹ * g)) →ₗ[k]
      ((X ⊗ Y : TwistedDoubleRep k G ω).gradeSubmodule g) :=
  (TensorProduct.map (X.gradeSubmodule a).subtype
    (Y.gradeSubmodule (a⁻¹ * g)).subtype).codRestrict
    ((X ⊗ Y : TwistedDoubleRep k G ω).gradeSubmodule g) fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul v w => have hm := tensorObj_tmul_mem v.2 w.2; rwa [mul_inv_cancel_left] at hm

private def μHomLinear (X Y : TwistedDoubleRep k G ω) (g : G) :
    ((toGraded X ⊗ toGraded Y).deg g : Type (max u v)) →ₗ[k] (X ⊗ Y).gradeSubmodule g :=
  ∑ a : G, μTermLinear X Y g a ∘ₗ LinearMap.proj (R := k)
    (φ := fun a ↦ (X.gradeSubmodule a : Type (max u v)) ⊗[k] Y.gradeSubmodule (a⁻¹ * g)) a

private def μInvLinear (X Y : TwistedDoubleRep k G ω) (g : G) :
    (X ⊗ Y).gradeSubmodule g →ₗ[k] ((toGraded X ⊗ toGraded Y).deg g : Type (max u v)) :=
  LinearMap.pi fun a ↦
    TensorProduct.map (projToGrade X a) (projToGrade Y (a⁻¹ * g)) ∘ₗ
      ((X ⊗ Y).gradeSubmodule g).subtype

private lemma μHomLinear_single (X Y : TwistedDoubleRep k G ω) (g a : G)
    (v : X.gradeSubmodule a) (w : Y.gradeSubmodule (a⁻¹ * g)) :
    (μHomLinear X Y g (Pi.single a (v ⊗ₜ[k] w))).1 = v.1 ⊗ₜ[k] w.1 := by
  rw [μHomLinear, LinearMap.sum_apply, Finset.sum_eq_single a]
  · rw [LinearMap.comp_apply]; erw [LinearMap.proj_apply, Pi.single_eq_same]; rfl
  · intro b _ hba; rw [LinearMap.comp_apply]; erw [LinearMap.proj_apply, Pi.single_eq_of_ne hba,
      map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ a) h

private def μGradedIso (X Y : TwistedDoubleRep k G ω) :
    toGraded X ⊗ toGraded Y ≅ toGraded (X ⊗ Y) where
  hom := ⟨fun g ↦ PointedGradedVec.fgHom (μHomLinear X Y g)⟩
  inv := ⟨fun g ↦ PointedGradedVec.fgHom (μInvLinear X Y g)⟩
  hom_inv_id := PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
    PointedGradedVec.pi_tensor_hom_ext fun a v w ↦ by
      funext b
      dsimp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
        PointedGradedVec.fgHom_hom_hom, μInvLinear, PointedGradedVec.id_app,
        FGModuleCat.hom_hom_id, LinearMap.id_apply]
      rw [LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype, μHomLinear_single,
        TensorProduct.map_tmul]
      by_cases hba : b = a
      · subst hba; rw [Pi.single_eq_same]; congr 1 <;> apply Subtype.ext
        · exact (X.mem_gradeSubmodule_iff b v.1).mp v.2
        · exact (Y.mem_gradeSubmodule_iff (b⁻¹ * g) w.1).mp w.2
      · rw [Pi.single_eq_of_ne hba, show projToGrade X b v.1 = 0 from
          Subtype.ext (X.proj_apply_eq_zero_of_mem_gradeSubmodule hba v.2),
          TensorProduct.zero_tmul]
  inv_hom_id := PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    apply Subtype.ext
    dsimp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      PointedGradedVec.fgHom_hom_hom, μHomLinear, μInvLinear, PointedGradedVec.id_app,
      FGModuleCat.hom_hom_id, LinearMap.id_apply]
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    have hterm (a : G) :
        (μTermLinear X Y g a (LinearMap.proj (R := k) a
          ((LinearMap.pi fun b ↦ TensorProduct.map (projToGrade X b) (projToGrade Y (b⁻¹ * g)) ∘ₗ
            ((X ⊗ Y : TwistedDoubleRep k G ω).gradeSubmodule g).subtype) z))).1 =
          TensorProduct.map (X.proj a) (Y.proj (a⁻¹ * g)) z.1 := by
      rw [LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      change (TensorProduct.map (X.gradeSubmodule a).subtype (Y.gradeSubmodule (a⁻¹ * g)).subtype)
          (TensorProduct.map (projToGrade X a) (projToGrade Y (a⁻¹ * g)) z.1) = _
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]; rfl
    simp_rw [LinearMap.comp_apply, hterm]
    rw [← LinearMap.sum_apply]
    exact (mem_gradeSubmodule_iff (X ⊗ Y) g z.1).mp z.2

private def μIsoCenterHom (X Y : TwistedDoubleRep k G ω) :
    (toCenter k G ω).obj X ⊗ (toCenter k G ω).obj Y ⟶ (toCenter k G ω).obj (X ⊗ Y) where
  f := (μGradedIso X Y).hom
  comm U := by
    rw [Center.tensor_β]
    let eL : (toGraded X ⊗ toGraded Y) ⊗ U ≅ U ⊗ toGraded (X ⊗ Y) :=
      whiskerRightIso (μGradedIso X Y) U ≪≫ toHalfBraidingIso (X ⊗ Y) U
    let eR : (toGraded X ⊗ toGraded Y) ⊗ U ≅ U ⊗ toGraded (X ⊗ Y) :=
      (α_ (toGraded X) (toGraded Y) U ≪≫
        whiskerLeftIso (toGraded X) (toHalfBraidingIso Y U) ≪≫
        (α_ (toGraded X) U (toGraded Y)).symm ≪≫
        whiskerRightIso (toHalfBraidingIso X U) (toGraded Y) ≪≫
        α_ U (toGraded X) (toGraded Y)) ≪≫ whiskerLeftIso U (μGradedIso X Y)
    change eL.hom = eR.hom
    suffices hinv : eL.inv = eR.inv by
      have hs : eL.symm = eR.symm := Iso.ext hinv; exact congrArg Iso.inv hs
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun x u z ↦ ?_
    have hz : z = (((μGradedIso X Y).hom.app (x⁻¹ * g)).hom.hom
        (((μGradedIso X Y).inv.app (x⁻¹ * g)).hom.hom z)) :=
      (congrArg (fun m : toGraded (X ⊗ Y) ⟶ toGraded (X ⊗ Y) ↦ (m.app (x⁻¹ * g)).hom.hom z)
        (μGradedIso X Y).inv_hom_id).symm
    let F : ((toGraded X ⊗ toGraded Y).deg (x⁻¹ * g) : Type (max u v)) →ₗ[k]
        (((toGraded X ⊗ toGraded Y) ⊗ U).deg g : Type (max u v)) :=
      (eL.inv.app g).hom.hom ∘ₗ LinearMap.single k _ x ∘ₗ
        (TensorProduct.mk k (U.deg x) _ u) ∘ₗ ((μGradedIso X Y).hom.app (x⁻¹ * g)).hom.hom
    let Gf : ((toGraded X ⊗ toGraded Y).deg (x⁻¹ * g) : Type (max u v)) →ₗ[k]
        (((toGraded X ⊗ toGraded Y) ⊗ U).deg g : Type (max u v)) :=
      (eR.inv.app g).hom.hom ∘ₗ LinearMap.single k _ x ∘ₗ
        (TensorProduct.mk k (U.deg x) _ u) ∘ₗ ((μGradedIso X Y).hom.app (x⁻¹ * g)).hom.hom
    suffices hFG : F = Gf by
      have h := LinearMap.congr_fun hFG (((μGradedIso X Y).inv.app (x⁻¹ * g)).hom.hom z)
      simp only [F, Gf, LinearMap.comp_apply, TensorProduct.mk_apply] at h
      rw [← hz] at h; exact h
    refine PointedGradedVec.pi_tensor_hom_ext fun a v w ↦ ?_
    dsimp only [F, Gf, eL, eR]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
      Category.assoc, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      TensorProduct.mk_apply, pgv_whiskerRight, pgv_whiskerLeft, pgv_associator,
      PointedGradedVec.associator_hom_app, PointedGradedVec.associator_inv_app]
    have hL1 : ((μGradedIso X Y).inv.app (g * x⁻¹)).hom.hom
        (ρGrade (X ⊗ Y) x (x⁻¹ * g) (g * x⁻¹) (by group)
          (μHomLinear X Y (x⁻¹ * g) (Pi.single a (v ⊗ₜ[k] w)))) =
        (ω.comulTwoCochain x a (a⁻¹ * (x⁻¹ * g)) : k) • Pi.single (x * a * x⁻¹)
          (ρGrade X x a (x * a * x⁻¹) rfl v ⊗ₜ[k]
            ρGrade Y x (a⁻¹ * (x⁻¹ * g)) ((x * a * x⁻¹)⁻¹ * (g * x⁻¹)) (by group) w) := by
      funext c
      change TensorProduct.map (projToGrade X c) (projToGrade Y (c⁻¹ * (g * x⁻¹)))
          ((X ⊗ Y : TwistedDoubleRep k G ω).ρ x
            (μHomLinear X Y (x⁻¹ * g) (Pi.single a (v ⊗ₜ[k] w))).1) = _
      rw [μHomLinear_single, tensor_ρ, tensorRho_tmul_of_mem X Y x a (a⁻¹ * (x⁻¹ * g)) v.2 w.2,
        map_smul, TensorProduct.map_tmul, Pi.smul_apply]
      congr 1
      by_cases hc : c = x * a * x⁻¹
      · subst hc; rw [Pi.single_eq_same]; congr 1 <;> apply Subtype.ext
        · exact (X.mem_gradeSubmodule_iff _ _).mp (X.ρ_mem_gradeSubmodule x a v.2)
        · have hdeg : (x * a * x⁻¹)⁻¹ * (g * x⁻¹) = x * (a⁻¹ * (x⁻¹ * g)) * x⁻¹ := by group
          exact (Y.mem_gradeSubmodule_iff _ _).mp (hdeg ▸ Y.ρ_mem_gradeSubmodule x _ w.2)
      · rw [Pi.single_eq_of_ne hc, show projToGrade X c (X.ρ x v.1) = 0 from Subtype.ext
          (X.proj_apply_eq_zero_of_mem_gradeSubmodule hc (X.ρ_mem_gradeSubmodule x a v.2)),
          TensorProduct.zero_tmul]
    have hmu_cancel : ((μGradedIso X Y).inv.app (x⁻¹ * g)).hom.hom
        (((μGradedIso X Y).hom.app (x⁻¹ * g)).hom.hom (Pi.single a (v ⊗ₜ[k] w))) =
        Pi.single a (v ⊗ₜ[k] w) :=
      congrArg (fun m : toGraded X ⊗ toGraded Y ⟶ toGraded X ⊗ toGraded Y ↦
        (m.app (x⁻¹ * g)).hom.hom (Pi.single a (v ⊗ₜ[k] w))) (μGradedIso X Y).hom_inv_id
    erw [LinearMap.coe_single]
    rw [show ((toHalfBraidingIso (X ⊗ Y) U).inv.app g).hom.hom =
        toHalfBraidingInv (X ⊗ Y) U g from rfl,
      toHalfBraidingInv_single, PointedGradedVec.whiskerRight_single,
      PointedGradedVec.whiskerLeft_single, hmu_cancel,
      show ((μGradedIso X Y).hom.app (x⁻¹ * g)).hom.hom = μHomLinear X Y (x⁻¹ * g) from rfl,
      hL1, ← TensorProduct.smul_tmul', Pi.single_smul,
      PointedGradedVec.assocInvLinear_single, map_smul, map_smul, map_smul, map_smul,
      PointedGradedVec.whiskerRight_single,
      show ((toHalfBraidingIso X U).inv.app (x * a)).hom.hom =
        toHalfBraidingInv X U (x * a) from rfl,
      toHalfBraidingInv_single, PointedGradedVec.assocHomLinear_single, map_smul, map_smul,
      PointedGradedVec.whiskerLeft_single,
      show ((toHalfBraidingIso Y U).inv.app ((x * a * x⁻¹)⁻¹ * g)).hom.hom =
        toHalfBraidingInv Y U ((x * a * x⁻¹)⁻¹ * g) from rfl,
      toHalfBraidingInv_single, PointedGradedVec.assocInvLinear_single, smul_smul, smul_smul]
    let b : G := a⁻¹ * (x⁻¹ * g)
    have hb2 : (x * a * x⁻¹)⁻¹ * (x * a) = x := by group
    have hb3 : (x * a)⁻¹ * g = b := by simp [b]; group
    have hb4 : ((x * a * x⁻¹)⁻¹ * g) * x⁻¹ = x * b * x⁻¹ := by simp [b]; group
    have hb5 : ((x * a * x⁻¹)⁻¹ * g * x⁻¹)⁻¹ * ((x * a * x⁻¹)⁻¹ * g) = x := by group
    have hb6 : (x * a * x⁻¹) * ((x * a * x⁻¹)⁻¹ * g * x⁻¹) = g * x⁻¹ := by group
    have hγ : ((ω.ω x a (a⁻¹ * (x⁻¹ * g)) : k)⁻¹ *
          (ω.ω (x * a * x⁻¹) ((x * a * x⁻¹)⁻¹ * (x * a)) ((x * a)⁻¹ * g) : k) *
        (ω.ω (x * a * x⁻¹) ((x * a * x⁻¹)⁻¹ * g * ((x * a * x⁻¹)⁻¹ * (x * a))⁻¹)
          (((x * a * x⁻¹)⁻¹ * g * ((x * a * x⁻¹)⁻¹ * (x * a))⁻¹)⁻¹ *
            ((x * a * x⁻¹)⁻¹ * g)) : k)⁻¹) = (ω.comulTwoCochain x a (a⁻¹ * (x⁻¹ * g)) : k) := by
      rw [hb2, hb3, hb5, hb4, NormalizedThreeCocycle.comulTwoCochain_def]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]; ring
    have hcast : ∀ (d₁ d₂ : G) (hd₁ : d₁ = g * x⁻¹) (hd₂ : d₂ = x * b * x⁻¹)
        (ew : d₂ = (x * a * x⁻¹)⁻¹ * d₁) (eu : x = d₁⁻¹ * g)
        (wX : X.gradeSubmodule (x * a * x⁻¹)) (hwX : wX.1 = X.ρ x v.1)
        (wY : Y.gradeSubmodule ((x * a * x⁻¹)⁻¹ * d₁)) (hwY : wY.1 = Y.ρ x w.1),
        Pi.single (M := fun c ↦ ((toGraded X ⊗ toGraded Y).deg c : Type (max u v)) ⊗[k]
            U.deg (c⁻¹ * g)) d₁
          (Pi.single (x * a * x⁻¹) (wX ⊗ₜ[k] wY) ⊗ₜ[k]
            PointedGradedVec.degEquiv (V := U) eu u) =
        Pi.single (g * x⁻¹) (Pi.single (x * a * x⁻¹)
            (ρGrade X x a (x * a * x⁻¹) rfl v ⊗ₜ[k]
              ρGrade Y x (a⁻¹ * (x⁻¹ * g)) ((x * a * x⁻¹)⁻¹ * (g * x⁻¹)) (by group) w) ⊗ₜ[k]
            PointedGradedVec.degEquiv (V := U) (show x = (g * x⁻¹)⁻¹ * g by group) u) := by
      rintro _ _ rfl rfl ew eu wX hwX wY hwY
      congr 1; congr 1; congr 1; congr 1
      · exact Subtype.ext hwX
      · exact Subtype.ext hwY
    rw [hγ]; congr 1
    rw [PointedGradedVec.degEquiv_apply_degEquiv, PointedGradedVec.degEquiv_apply_degEquiv,
      PointedGradedVec.degEquiv_apply_degEquiv]
    refine (hcast ((x * a * x⁻¹) * ((x * a * x⁻¹)⁻¹ * g * ((x * a * x⁻¹)⁻¹ * (x * a))⁻¹))
      ((x * a * x⁻¹)⁻¹ * g * ((x * a * x⁻¹)⁻¹ * (x * a))⁻¹)
      (by rw [hb2]; exact hb6) (by rw [hb2]; exact hb4)
      (inv_mul_cancel_left _ _).symm (by rw [hb2, hb6]; group) _ ?_ _ ?_).symm
    · rw [ρGrade_coe, toGraded_degEquiv_coe]
    · rw [toGraded_degEquiv_coe, ρGrade_coe, toGraded_degEquiv_coe, hb2]

private def μIsoCenter (X Y : TwistedDoubleRep k G ω) :
    (toCenter k G ω).obj X ⊗ (toCenter k G ω).obj Y ≅ (toCenter k G ω).obj (X ⊗ Y) :=
  have : IsIso (μIsoCenterHom X Y).f := (μGradedIso X Y).isIso_hom
  Center.isoMk (μIsoCenterHom X Y)

/-- Core monoidal data making `toCenter k G ω` strong monoidal. -/
def toCenterCoreMonoidal : (toCenter k G ω).CoreMonoidal where
  εIso := εIsoCenter
  μIso := μIsoCenter
  μIso_hom_natural_left {X₁ X₂} f Y := Center.ext _ _ <| by
    rw [Center.comp_f, Center.comp_f, Center.whiskerRight_f,
      show (μIsoCenter X₂ Y).hom.f = (μGradedIso X₂ Y).hom from rfl,
      show (μIsoCenter X₁ Y).hom.f = (μGradedIso X₁ Y).hom from rfl]
    change toGradedMap f ▷ toGraded Y ≫ (μGradedIso X₂ Y).hom =
      (μGradedIso X₁ Y).hom ≫ toGradedMap (f ▷ Y)
    rw [pgv_whiskerRight]
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun a v w ↦ Subtype.ext ?_
    rw [PointedGradedVec.comp_app, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp,
      FGModuleCat.hom_hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      PointedGradedVec.whiskerRight_single]
    change (μHomLinear X₂ Y g (Pi.single a (((toGradedMap f).app a).hom.hom v ⊗ₜ[k] w))).1 =
      (((toGradedMap (f ▷ Y)).app g).hom.hom
        (μHomLinear X₁ Y g (Pi.single a (v ⊗ₜ[k] w)))).1
    rw [μHomLinear_single, toGradedMap_coe, toGradedMap_coe, μHomLinear_single]
    exact (whiskerRight_hom_tmul f Y v.1 w.1).symm
  μIso_hom_natural_right {Y₁ Y₂} X f := Center.ext _ _ <| by
    rw [Center.comp_f, Center.comp_f, Center.whiskerLeft_f,
      show (μIsoCenter X Y₂).hom.f = (μGradedIso X Y₂).hom from rfl,
      show (μIsoCenter X Y₁).hom.f = (μGradedIso X Y₁).hom from rfl]
    change toGraded X ◁ toGradedMap f ≫ (μGradedIso X Y₂).hom =
      (μGradedIso X Y₁).hom ≫ toGradedMap (X ◁ f)
    rw [pgv_whiskerLeft]
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun a v w ↦ Subtype.ext ?_
    rw [PointedGradedVec.comp_app, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp,
      FGModuleCat.hom_hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      PointedGradedVec.whiskerLeft_single]
    change (μHomLinear X Y₂ g
        (Pi.single a (v ⊗ₜ[k] ((toGradedMap f).app (a⁻¹ * g)).hom.hom w))).1 =
      (((toGradedMap (X ◁ f)).app g).hom.hom
        (μHomLinear X Y₁ g (Pi.single a (v ⊗ₜ[k] w)))).1
    rw [μHomLinear_single, toGradedMap_coe, toGradedMap_coe, μHomLinear_single]
    exact (whiskerLeft_hom_tmul X f v.1 w.1).symm
  associativity U V W := Center.ext _ _ <| by
    have hμ : ∀ A B : TwistedDoubleRep k G ω, (μIsoCenter A B).hom.f = (μGradedIso A B).hom :=
      fun _ _ ↦ rfl
    simp only [Center.comp_f, Center.whiskerRight_f, Center.whiskerLeft_f,
      Center.associator_hom_f, Center.tensor_fst, hμ]
    change (μGradedIso U V).hom ▷ toGraded W ≫ (μGradedIso (U ⊗ V) W).hom ≫
        toGradedMap (α_ U V W).hom =
      (α_ (toGraded U) (toGraded V) (toGraded W)).hom ≫
        toGraded U ◁ (μGradedIso V W).hom ≫ (μGradedIso U (V ⊗ W)).hom
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.triple_left_hom_ext (U := toGraded U) (V := toGraded V)
        (W := toGraded W) fun a b u v w ↦ Subtype.ext ?_
    rw [PointedGradedVec.comp_app, PointedGradedVec.comp_app, PointedGradedVec.comp_app,
      PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp,
      FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, pgv_whiskerRight,
      PointedGradedVec.whiskerRight_single, pgv_associator, PointedGradedVec.associator_hom_app,
      PointedGradedVec.assocHomLinear_single, map_smul, map_smul, pgv_whiskerLeft,
      PointedGradedVec.whiskerLeft_single]
    change (((toGradedMap (α_ U V W).hom).app g).hom.hom (μHomLinear (U ⊗ V) W g
        (Pi.single a (μHomLinear U V a (Pi.single b (u ⊗ₜ[k] v)) ⊗ₜ[k] w)))).1 =
      (ω.ω b (b⁻¹ * a) (a⁻¹ * g) : k) • (μHomLinear U (V ⊗ W) g (Pi.single b (u ⊗ₜ[k]
        (μHomLinear V W (b⁻¹ * g) (Pi.single (b⁻¹ * a) (v ⊗ₜ[k] PointedGradedVec.degEquiv
          (V := toGraded W) (PointedGradedVec.inv_mul_cancel_step a b g).symm w)))))).1
    rw [toGradedMap_coe, μHomLinear_single, μHomLinear_single, μHomLinear_single,
      μHomLinear_single, associator_hom_tmul_of_mem U V W u.2 v.2 w.2, toGraded_degEquiv_coe]
  left_unitality X := Center.ext _ _ <| by
    rw [Center.comp_f, Center.comp_f, Center.whiskerRight_f, Center.leftUnitor_hom_f,
      show (εIsoCenter (k := k) (G := G) (ω := ω)).hom.f = εHomGraded from rfl,
      show (μIsoCenter (𝟙_ (TwistedDoubleRep k G ω)) X).hom.f =
        (μGradedIso (𝟙_ (TwistedDoubleRep k G ω)) X).hom from rfl]
    change (λ_ (toGraded X)).hom =
      εHomGraded ▷ toGraded X ≫ (μGradedIso (𝟙_ _) X).hom ≫ toGradedMap (λ_ X).hom
    rw [pgv_whiskerRight, pgv_leftUnitor]
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun a u v ↦ ?_
    by_cases ha : a = 1
    · subst ha; apply Subtype.ext
      rw [PointedGradedVec.comp_app, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp,
        FGModuleCat.hom_hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        PointedGradedVec.whiskerRight_single, PointedGradedVec.leftUnitor_hom_single]
      change _ = (((toGradedMap (λ_ X).hom).app g).hom.hom
        (μHomLinear _ X g (Pi.single 1 ((εHomGraded.app 1).hom.hom u ⊗ₜ[k] v)))).1
      rw [toGradedMap_coe, μHomLinear_single]
      simp only [FGModuleCat.of_carrier, SetLike.val_smul, FGModuleCat.obj_carrier, εHomGraded,
        LinearEquiv.comp_coe, ↓reduceDIte, PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_trans,
        PointedGradedVec.fgHom_hom_hom, LinearMap.codRestrict_apply, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, ULift.moduleEquiv_symm_apply, leftUnitor_hom_tmul]
      rw [toGraded_degEquiv_coe]
    · have hu : u = 0 := @Subsingleton.elim ((PointedGradedVec.simpleObj 1).deg a)
        (PointedGradedVec.subsingleton_simpleObj_deg_ne (k := k) (ω := ω) ha) u 0
      subst hu; simp
  right_unitality X := Center.ext _ _ <| by
    rw [Center.comp_f, Center.comp_f, Center.whiskerLeft_f, Center.rightUnitor_hom_f,
      show (εIsoCenter (k := k) (G := G) (ω := ω)).hom.f = εHomGraded from rfl,
      show (μIsoCenter X (𝟙_ (TwistedDoubleRep k G ω))).hom.f =
        (μGradedIso X (𝟙_ (TwistedDoubleRep k G ω))).hom from rfl]
    change (ρ_ (toGraded X)).hom =
      toGraded X ◁ εHomGraded ≫ (μGradedIso X (𝟙_ _)).hom ≫ toGradedMap (ρ_ X).hom
    rw [pgv_whiskerLeft, pgv_rightUnitor]
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun a v u ↦ ?_
    by_cases ha : a = g
    · subst ha; apply Subtype.ext
      rw [PointedGradedVec.comp_app, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp,
        FGModuleCat.hom_hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        PointedGradedVec.whiskerLeft_single, PointedGradedVec.rightUnitor_hom_single]
      change _ = (((toGradedMap (ρ_ X).hom).app a).hom.hom (μHomLinear X _ a
        (Pi.single a (v ⊗ₜ[k] (εHomGraded.app (a⁻¹ * a)).hom.hom u)))).1
      rw [toGradedMap_coe, μHomLinear_single]
      have h1 : a⁻¹ * a = 1 := inv_mul_cancel a
      simp [εHomGraded, PointedGradedVec.fgHom_hom_hom, h1]
    · have hu : u = 0 := @Subsingleton.elim ((PointedGradedVec.simpleObj 1).deg (a⁻¹ * g))
        (PointedGradedVec.subsingleton_simpleObj_deg_ne (k := k) (ω := ω)
          (show a⁻¹ * g ≠ 1 from fun heq ↦ ha (by rw [← inv_mul_eq_one.mp heq]))) u 0
      subst hu; simp

instance instMonoidalToCenter : (toCenter k G ω).Monoidal :=
  Functor.CoreMonoidal.toMonoidal toCenterCoreMonoidal

instance instBraidedToCenter : (toCenter k G ω).Braided where
  braided X Y := Center.ext _ _ <| by
    have hμ : ∀ A B, Functor.LaxMonoidal.μ (toCenter k G ω) A B = (μIsoCenter A B).hom :=
      fun _ _ ↦ rfl
    rw [hμ, hμ, Center.comp_f, Center.comp_f, Center.braiding_hom_f']
    change (μGradedIso X Y).hom ≫ toGradedMap (β_ X Y).hom =
      (toHalfBraidingIso X (toGraded Y)).hom ≫ (μGradedIso Y X).hom
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun a v w ↦ Subtype.ext ?_
    rw [PointedGradedVec.comp_app, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp,
      FGModuleCat.hom_hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    change (((toGradedMap (β_ X Y).hom).app g).hom.hom
        (μHomLinear X Y g (Pi.single a (v ⊗ₜ[k] w)))).1 =
      (μHomLinear Y X g (toHalfBraidingHom X (toGraded Y) g (Pi.single a (v ⊗ₜ[k] w)))).1
    rw [toGradedMap_coe, μHomLinear_single, toHalfBraidingHom_single, μHomLinear_single,
      braiding_hom_tmul_of_mem X Y v.1 w.2]; rfl

/-! #### Inverse Functor `fromCenter` and Categorical Equivalence -/

private def insertLeftSimple (V : PointedGradedVec k G ω) (x h : G) :
    (V.deg h : Type (max u v)) →ₗ[k]
      ((PointedGradedVec.simpleObj x ⊗ V).deg (x * h) : Type (max u v)) :=
  LinearMap.single k
      (fun a ↦ ((PointedGradedVec.simpleObj (k := k) (ω := ω) x).deg a : Type (max u v)) ⊗[k]
        V.deg (a⁻¹ * (x * h))) x ∘ₗ
    TensorProduct.mk k _ _ (PointedGradedVec.simpleObjUnit x) ∘ₗ
    (PointedGradedVec.degEquiv (V := V) (inv_mul_cancel_left x h).symm).toLinearMap

private def extractRightSimple (V : PointedGradedVec k G ω) (g x : G) :
    ((V ⊗ PointedGradedVec.simpleObj x).deg g : Type (max u v)) →ₗ[k]
      (V.deg (g * x⁻¹) : Type (max u v)) :=
  (TensorProduct.rid k (V.deg (g * x⁻¹))).toLinearMap ∘ₗ
    (TensorProduct.congr (LinearEquiv.refl k (V.deg (g * x⁻¹)))
      ((PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
        (show (g * x⁻¹)⁻¹ * g = x by group)).trans
        (PointedGradedVec.simpleObjDegSelfEquiv x))).toLinearMap ∘ₗ
    LinearMap.proj (R := k)
      (φ := fun a ↦ (V.deg a : Type (max u v)) ⊗[k]
        (PointedGradedVec.simpleObj (k := k) (ω := ω) x).deg (a⁻¹ * g)) (g * x⁻¹)

private lemma extractRightSimple_single (V : PointedGradedVec k G ω) (g x : G)
    (v : V.deg (g * x⁻¹)) :
    extractRightSimple V g x (Pi.single (g * x⁻¹) (v ⊗ₜ[k]
      PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
        (show x = (g * x⁻¹)⁻¹ * g by group) (PointedGradedVec.simpleObjUnit x))) = v := by
  rw [extractRightSimple, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Pi.single_eq_same, LinearEquiv.coe_coe, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.trans_apply, PointedGradedVec.degEquiv_apply_degEquiv,
    PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply,
    PointedGradedVec.simpleObjDegSelfEquiv_unit, TensorProduct.rid_tmul, one_smul]

private lemma eq_single_extractRightSimple (V : PointedGradedVec k G ω) (g x : G)
    (f : (V ⊗ PointedGradedVec.simpleObj x).deg g) :
    f = Pi.single (g * x⁻¹) (extractRightSimple V g x f ⊗ₜ[k]
      PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
        (show x = (g * x⁻¹)⁻¹ * g by group) (PointedGradedVec.simpleObjUnit x)) := by
  funext a
  by_cases ha : a = g * x⁻¹
  · subst ha; rw [Pi.single_eq_same]
    let e : (PointedGradedVec.simpleObj (k := k) (ω := ω) x).deg ((g * x⁻¹)⁻¹ * g) ≃ₗ[k] k :=
      (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x) (by group)).trans
        (PointedGradedVec.simpleObjDegSelfEquiv x)
    have hpt : ∀ t : (V.deg (g * x⁻¹) : Type (max u v)) ⊗[k]
        (PointedGradedVec.simpleObj (k := k) (ω := ω) x).deg ((g * x⁻¹)⁻¹ * g),
        t = ((TensorProduct.rid k (V.deg (g * x⁻¹)))
            (TensorProduct.congr (LinearEquiv.refl k _) e t)) ⊗ₜ[k] e.symm 1 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, TensorProduct.add_tmul, ← h₁, ← h₂]
      | tmul v u =>
        simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul]
        have hu : u = e u • e.symm 1 := e.injective (by simp)
        conv_lhs => rw [hu, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have he1 : e.symm 1 = PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
        (show x = (g * x⁻¹)⁻¹ * g by group) (PointedGradedVec.simpleObjUnit x) := by
      dsimp only [e]; rw [LinearEquiv.symm_trans_apply, PointedGradedVec.degEquiv_symm,
        PointedGradedVec.simpleObjUnit_def]
    rw [← he1]; exact hpt (f (g * x⁻¹))
  · have hne : a⁻¹ * g ≠ x := fun heq ↦ ha (by
      have := congrArg (fun t ↦ a * t * x⁻¹) heq; simpa [mul_assoc] using this.symm)
    have hz : ∀ u : (PointedGradedVec.simpleObj (k := k) (ω := ω) x).deg (a⁻¹ * g), u = 0 :=
      fun u ↦ (PointedGradedVec.subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hne).elim u 0
    have hf0 : f a = 0 := by
      induction f a using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
      | tmul v u => rw [hz u, TensorProduct.tmul_zero]
    rw [hf0, Pi.single_eq_of_ne ha]

private def centerRhoDeg (Z : Center (PointedGradedVec k G ω)) (x h : G) :
    (Z.1.deg h : Type (max u v)) →ₗ[k] (Z.1.deg (x * h * x⁻¹) : Type (max u v)) :=
  extractRightSimple Z.1 (x * h) x ∘ₗ
    ((Z.2.β (PointedGradedVec.simpleObj x)).inv.app (x * h)).hom.hom ∘ₗ
    insertLeftSimple Z.1 x h

private lemma center_β_inv_simpleObj (Z : Center (PointedGradedVec k G ω)) (x h : G)
    (v : Z.1.deg h) :
    ((Z.2.β (PointedGradedVec.simpleObj x)).inv.app (x * h)).hom.hom
        (insertLeftSimple Z.1 x h v) =
      Pi.single (x * h * x⁻¹) (centerRhoDeg Z x h v ⊗ₜ[k]
        PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
          (show x = (x * h * x⁻¹)⁻¹ * (x * h) by group) (PointedGradedVec.simpleObjUnit x)) :=
  eq_single_extractRightSimple Z.1 (x * h) x _

private def simpleObjHom {U : PointedGradedVec k G ω} (x : G) (u : U.deg x) :
    PointedGradedVec.simpleObj (k := k) (ω := ω) x ⟶ U where
  app d := if hd : d = x then
      PointedGradedVec.fgHom <|
        LinearMap.smulRight
          ((PointedGradedVec.simpleObjDegSelfEquiv (k := k) (ω := ω) x).toLinearMap ∘ₗ
            (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x) hd).toLinearMap)
          (PointedGradedVec.degEquiv (V := U) hd.symm u)
    else 0

omit [Fintype G] in
private lemma simpleObjHom_unit {U : PointedGradedVec k G ω} (x : G) (u : U.deg x) :
    ((simpleObjHom x u).app x).hom.hom (PointedGradedVec.simpleObjUnit x) = u := by
  dsimp only [simpleObjHom]; split_ifs with h
  · rw [show h = rfl from rfl, PointedGradedVec.fgHom_hom_hom, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply,
      PointedGradedVec.simpleObjDegSelfEquiv_unit, one_smul]
    erw [PointedGradedVec.degEquiv_rfl]; rfl
  · exact absurd rfl h

private lemma center_β_inv_single (Z : Center (PointedGradedVec k G ω))
    (U : PointedGradedVec k G ω) (g x : G) (u : U.deg x) (v : Z.1.deg (x⁻¹ * g)) :
    ((Z.2.β U).inv.app g).hom.hom (Pi.single x (u ⊗ₜ[k] v)) =
      Pi.single (g * x⁻¹)
        (PointedGradedVec.degEquiv (V := Z.1) (show x * (x⁻¹ * g) * x⁻¹ = g * x⁻¹ by group)
            (centerRhoDeg Z x (x⁻¹ * g) v) ⊗ₜ[k]
          PointedGradedVec.degEquiv (V := U) (show x = (g * x⁻¹)⁻¹ * g by group) u) := by
  have hnat := congrArg (fun m : PointedGradedVec.simpleObj x ⊗ Z.1 ⟶ Z.1 ⊗ U ↦
      (m.app (x * (x⁻¹ * g))).hom.hom (insertLeftSimple Z.1 x (x⁻¹ * g) v))
    (Z.2.naturality_inv (simpleObjHom x u))
  simp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
    pgv_whiskerRight, pgv_whiskerLeft] at hnat
  have hL : ((PointedGradedVec.whiskerRight (simpleObjHom x u) Z.1).app (x * (x⁻¹ * g))).hom.hom
      (insertLeftSimple Z.1 x (x⁻¹ * g) v) =
      Pi.single x (u ⊗ₜ[k] PointedGradedVec.degEquiv (V := Z.1)
        (inv_mul_cancel_left x (x⁻¹ * g)).symm v) := by
    rw [insertLeftSimple, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply,
      TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, PointedGradedVec.whiskerRight_single,
      simpleObjHom_unit]
  rw [hL, center_β_inv_simpleObj] at hnat
  erw [PointedGradedVec.whiskerLeft_single] at hnat
  have hsim : ((simpleObjHom x u).app ((x * (x⁻¹ * g) * x⁻¹)⁻¹ * (x * (x⁻¹ * g)))).hom.hom
      (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
        (show x = (x * (x⁻¹ * g) * x⁻¹)⁻¹ * (x * (x⁻¹ * g)) by group)
        (PointedGradedVec.simpleObjUnit x)) =
      PointedGradedVec.degEquiv (V := U)
        (show x = (x * (x⁻¹ * g) * x⁻¹)⁻¹ * (x * (x⁻¹ * g)) by group) u := by
    rw [PointedGradedVec.degEquiv_naturality, simpleObjHom_unit]
  rw [hsim] at hnat
  have hgx : x * (x⁻¹ * g) = g := mul_inv_cancel_left x g
  have hcast : ∀ (g' : G) (hg' : g' = g) (v' : Z.1.deg (x⁻¹ * g'))
      (hv' : v' = PointedGradedVec.degEquiv (V := Z.1) (by rw [hg']) v),
      ((Z.2.β U).inv.app g').hom.hom (Pi.single x (u ⊗ₜ[k] v')) =
        Pi.single (g' * x⁻¹)
          (PointedGradedVec.degEquiv (V := Z.1) (by rw [hg']; group)
              (centerRhoDeg Z x (x⁻¹ * g) v) ⊗ₜ[k]
            PointedGradedVec.degEquiv (V := U) (show x = (g' * x⁻¹)⁻¹ * g' by group) u) →
      ((Z.2.β U).inv.app g).hom.hom (Pi.single x (u ⊗ₜ[k] v)) =
        Pi.single (g * x⁻¹)
          (PointedGradedVec.degEquiv (V := Z.1) (show x * (x⁻¹ * g) * x⁻¹ = g * x⁻¹ by group)
              (centerRhoDeg Z x (x⁻¹ * g) v) ⊗ₜ[k]
            PointedGradedVec.degEquiv (V := U) (show x = (g * x⁻¹)⁻¹ * g by group) u) := by
    rintro _ rfl v' rfl h; simpa [PointedGradedVec.degEquiv_rfl] using h
  refine hcast (x * (x⁻¹ * g)) hgx
    (PointedGradedVec.degEquiv (V := Z.1) (inv_mul_cancel_left x (x⁻¹ * g)).symm v) rfl ?_
  simpa only [PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply] using hnat

private lemma centerRhoDeg_one (Z : Center (PointedGradedVec k G ω)) (h : G) (v : Z.1.deg h) :
    centerRhoDeg Z 1 h v = PointedGradedVec.degEquiv (V := Z.1) (by group) v := by
  have hunit : (Z.2.β (PointedGradedVec.simpleObj 1)).inv =
      (PointedGradedVec.leftUnitor Z.1).hom ≫ (PointedGradedVec.rightUnitor Z.1).inv := by
    have h' : Z.2.β (𝟙_ (PointedGradedVec k G ω)) = ρ_ Z.1 ≪≫ (λ_ Z.1).symm :=
      Iso.ext Z.2.β_tensorUnit_hom
    change (Z.2.β (𝟙_ (PointedGradedVec k G ω))).inv = (λ_ Z.1).hom ≫ (ρ_ Z.1).inv
    rw [congrArg Iso.inv h', Iso.trans_inv, Iso.symm_inv, pgv_leftUnitor, pgv_rightUnitor]
  rw [centerRhoDeg, LinearMap.comp_apply, LinearMap.comp_apply, hunit,
    PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, insertLeftSimple,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap]
  erw [PointedGradedVec.leftUnitor_hom_single]
  rw [PointedGradedVec.simpleObjDegSelfEquiv_unit, one_smul]
  erw [PointedGradedVec.rightUnitor_inv_apply, PointedGradedVec.degEquiv_apply_degEquiv]
  have hcast : ∀ (g' : G) (hg' : (1 * h) * 1⁻¹ = g') (e₁ : h = g') (e₂ : 1 = g'⁻¹ * (1 * h)),
      extractRightSimple Z.1 (1 * h) 1
        (Pi.single g' (PointedGradedVec.degEquiv (V := Z.1) e₁ v ⊗ₜ[k]
          PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj 1)
            e₂ (PointedGradedVec.simpleObjUnit 1))) =
      PointedGradedVec.degEquiv (V := Z.1) (by group) v := by
    rintro _ rfl e₁ e₂; rw [extractRightSimple_single]
  exact hcast (1 * h) (by group) _ _

private def simpleObjMulHom (x y : G) :
    PointedGradedVec.simpleObj (k := k) (ω := ω) x ⊗ PointedGradedVec.simpleObj y ⟶
      PointedGradedVec.simpleObj (x * y) where
  app d := if hd : d = x * y then
      PointedGradedVec.fgHom <|
        (PointedGradedVec.degEquiv
            (V := PointedGradedVec.simpleObj (x * y)) hd.symm).toLinearMap ∘ₗ
          (PointedGradedVec.simpleObjDegSelfEquiv (k := k) (ω := ω)
            (x * y)).symm.toLinearMap ∘ₗ
          (TensorProduct.lid k k).toLinearMap ∘ₗ
          (TensorProduct.congr (PointedGradedVec.simpleObjDegSelfEquiv x)
            ((PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
                (by rw [hd, inv_mul_cancel_left])).trans
              (PointedGradedVec.simpleObjDegSelfEquiv y))).toLinearMap ∘ₗ
          LinearMap.proj (R := k) (φ := fun a ↦
            ((PointedGradedVec.simpleObj (k := k) (ω := ω) x).deg a : Type (max u v)) ⊗[k]
              (PointedGradedVec.simpleObj y).deg (a⁻¹ * d)) x
    else 0

private lemma centerRhoDeg_mul (Z : Center (PointedGradedVec k G ω)) (x y h : G) (v : Z.1.deg h) :
    centerRhoDeg Z x (y * h * y⁻¹) (centerRhoDeg Z y h v) =
      (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) •
        PointedGradedVec.degEquiv (V := Z.1) (by group) (centerRhoDeg Z (x * y) h v) := by
  let txy : ((PointedGradedVec.simpleObj (k := k) (ω := ω) x ⊗
      PointedGradedVec.simpleObj y).deg (x * y) : Type (max u v)) :=
    Pi.single x (PointedGradedVec.simpleObjUnit x ⊗ₜ[k]
      PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
        (inv_mul_cancel_left x y).symm (PointedGradedVec.simpleObjUnit y))
  have hmul_iso : (((simpleObjMulHom (k := k) (ω := ω) x y).app (x * y)).hom.hom txy) =
      PointedGradedVec.simpleObjUnit (x * y) := by
    simp only [simpleObjMulHom, ↓reduceDIte, PointedGradedVec.fgHom_hom_hom, LinearMap.comp_apply,
      txy]
    rw [LinearMap.proj_apply, Pi.single_eq_same, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      LinearEquiv.trans_apply, PointedGradedVec.degEquiv_apply_degEquiv, degEquiv_self,
      degEquiv_self, PointedGradedVec.simpleObjDegSelfEquiv_unit,
      PointedGradedVec.simpleObjDegSelfEquiv_unit, TensorProduct.lid_tmul, one_smul,
      PointedGradedVec.simpleObjUnit_def]
  have hnat := congrArg (fun m : (PointedGradedVec.simpleObj x ⊗ PointedGradedVec.simpleObj y) ⊗
      Z.1 ⟶ Z.1 ⊗ PointedGradedVec.simpleObj (x * y) ↦
      extractRightSimple Z.1 ((x * y) * h) (x * y)
        ((m.app ((x * y) * h)).hom.hom (Pi.single (x * y) (txy ⊗ₜ[k]
          PointedGradedVec.degEquiv (V := Z.1) (inv_mul_cancel_left (x * y) h).symm v))))
    (Z.2.naturality_inv (simpleObjMulHom x y))
  rw [Z.2.monoidal_inv] at hnat
  simp only [Category.assoc, PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp,
    LinearMap.comp_apply, pgv_associator, pgv_whiskerLeft, pgv_whiskerRight,
    PointedGradedVec.associator_hom_app, PointedGradedVec.associator_inv_app] at hnat
  have hLHS : extractRightSimple Z.1 ((x * y) * h) (x * y)
      (((Z.2.β (PointedGradedVec.simpleObj (x * y))).inv.app ((x * y) * h)).hom.hom
        (((PointedGradedVec.whiskerRight (simpleObjMulHom x y) Z.1).app
          ((x * y) * h)).hom.hom (Pi.single (x * y) (txy ⊗ₜ[k] PointedGradedVec.degEquiv
            (V := Z.1) (inv_mul_cancel_left (x * y) h).symm v)))) =
      centerRhoDeg Z (x * y) h v := by
    rw [PointedGradedVec.whiskerRight_single, hmul_iso]; rfl
  rw [hLHS] at hnat
  rw [show txy = Pi.single x (PointedGradedVec.simpleObjUnit x ⊗ₜ[k]
      PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
        (inv_mul_cancel_left x y).symm (PointedGradedVec.simpleObjUnit y)) from rfl,
    PointedGradedVec.assocHomLinear_single, map_smul, map_smul, map_smul, map_smul, map_smul,
    map_smul, PointedGradedVec.whiskerLeft_single] at hnat
  have hyh : x⁻¹ * ((x * y) * h) = y * h := by group
  have hstep1 : ((Z.2.β (PointedGradedVec.simpleObj y)).inv.app (x⁻¹ * ((x * y) * h))).hom.hom
      (Pi.single (x⁻¹ * (x * y))
        (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
            (inv_mul_cancel_left x y).symm (PointedGradedVec.simpleObjUnit y) ⊗ₜ[k]
          PointedGradedVec.degEquiv (V := Z.1)
            (PointedGradedVec.inv_mul_cancel_step (x * y) x ((x * y) * h)).symm
            (PointedGradedVec.degEquiv (V := Z.1) (inv_mul_cancel_left (x * y) h).symm v))) =
      Pi.single (y * h * y⁻¹)
        (centerRhoDeg Z y h v ⊗ₜ[k]
          PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
            (show y = (y * h * y⁻¹)⁻¹ * (x⁻¹ * ((x * y) * h)) by group)
            (PointedGradedVec.simpleObjUnit y)) := by
    have haux := center_β_inv_simpleObj Z y h v
    have hcast : ∀ (d : G) (hd : d = y * h) (y' : G) (hy' : y' = y),
        ((Z.2.β (PointedGradedVec.simpleObj y)).inv.app d).hom.hom
          (Pi.single y'
            (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y) hy'.symm
                (PointedGradedVec.simpleObjUnit y) ⊗ₜ[k]
              PointedGradedVec.degEquiv (V := Z.1) (by rw [hd, hy']; group) v)) =
        Pi.single (y * h * y⁻¹) (centerRhoDeg Z y h v ⊗ₜ[k]
          PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
            (by rw [hd]; group) (PointedGradedVec.simpleObjUnit y)) := by
      rintro _ rfl _ rfl
      simp only [insertLeftSimple, LinearMap.comp_apply, TensorProduct.mk_apply,
        LinearEquiv.coe_toLinearMap] at haux
      erw [LinearMap.single_apply] at haux
      simp only [PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply]; exact haux
    simpa only [PointedGradedVec.degEquiv_apply_degEquiv] using
      hcast (x⁻¹ * ((x * y) * h)) hyh (x⁻¹ * (x * y)) (inv_mul_cancel_left x y)
  rw [hstep1, PointedGradedVec.assocInvLinear_single, map_smul, map_smul, map_smul, map_smul,
    PointedGradedVec.whiskerRight_single] at hnat
  have hstep2 : ((Z.2.β (PointedGradedVec.simpleObj x)).inv.app (x * (y * h * y⁻¹))).hom.hom
      (Pi.single x (PointedGradedVec.simpleObjUnit x ⊗ₜ[k]
        PointedGradedVec.degEquiv (V := Z.1) (inv_mul_cancel_left x (y * h * y⁻¹)).symm
          (centerRhoDeg Z y h v))) =
      Pi.single (x * (y * h * y⁻¹) * x⁻¹)
        (centerRhoDeg Z x (y * h * y⁻¹) (centerRhoDeg Z y h v) ⊗ₜ[k]
          PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
            (show x = (x * (y * h * y⁻¹) * x⁻¹)⁻¹ * (x * (y * h * y⁻¹)) by group)
            (PointedGradedVec.simpleObjUnit x)) :=
    center_β_inv_simpleObj Z x (y * h * y⁻¹) (centerRhoDeg Z y h v)
  rw [hstep2, PointedGradedVec.assocHomLinear_single, map_smul, map_smul,
    PointedGradedVec.whiskerLeft_single] at hnat
  have h1 : x * (y * h * y⁻¹) * x⁻¹ = (x * y) * h * (x * y)⁻¹ := by group
  have h2 : (x * (y * h * y⁻¹) * x⁻¹)⁻¹ * (x * (y * h * y⁻¹)) = x := by group
  have h3 : (x * (y * h * y⁻¹))⁻¹ * ((x * y) * h) = y := by group
  have h4 : (y * h * y⁻¹)⁻¹ * (x⁻¹ * ((x * y) * h)) = y := by group
  have hstep3 : extractRightSimple Z.1 ((x * y) * h) (x * y)
      (Pi.single (x * (y * h * y⁻¹) * x⁻¹)
        (centerRhoDeg Z x (y * h * y⁻¹) (centerRhoDeg Z y h v) ⊗ₜ[k]
          (((simpleObjMulHom x y).app
              ((x * (y * h * y⁻¹) * x⁻¹)⁻¹ * ((x * y) * h))).hom.hom
            (Pi.single ((x * (y * h * y⁻¹) * x⁻¹)⁻¹ * (x * (y * h * y⁻¹)))
              (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
                  (show x = (x * (y * h * y⁻¹) * x⁻¹)⁻¹ * (x * (y * h * y⁻¹)) by group)
                  (PointedGradedVec.simpleObjUnit x) ⊗ₜ[k]
                PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
                  (PointedGradedVec.inv_mul_cancel_step (x * (y * h * y⁻¹))
                    (x * (y * h * y⁻¹) * x⁻¹) ((x * y) * h)).symm
                  (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
                    (PointedGradedVec.mul_inv_step x (y * h * y⁻¹) ((x * y) * h)).symm
                    (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
                      (show y = (y * h * y⁻¹)⁻¹ * (x⁻¹ * ((x * y) * h)) by group)
                      (PointedGradedVec.simpleObjUnit y)))))))) =
      PointedGradedVec.degEquiv (V := Z.1) h1
        (centerRhoDeg Z x (y * h * y⁻¹) (centerRhoDeg Z y h v)) := by
    rw [PointedGradedVec.degEquiv_apply_degEquiv, PointedGradedVec.degEquiv_apply_degEquiv]
    have hcast : ∀ (g' : G) (hg' : (x * y) * h * (x * y)⁻¹ = g') (x' : G) (hx' : x = x')
        (e₂ : y = x'⁻¹ * (g'⁻¹ * (x * y * h))) (w : Z.1.deg g'),
        extractRightSimple Z.1 ((x * y) * h) (x * y)
          (Pi.single g' (w ⊗ₜ[k] (((simpleObjMulHom x y).app (g'⁻¹ * ((x * y) * h))).hom.hom
            (Pi.single x' (PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x) hx'
                (PointedGradedVec.simpleObjUnit x) ⊗ₜ[k]
              PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y)
                e₂ (PointedGradedVec.simpleObjUnit y)))))) =
        PointedGradedVec.degEquiv (V := Z.1) hg'.symm w := by
      rintro _ rfl _ rfl e₂ w
      have heq : (((x * y) * h * (x * y)⁻¹)⁻¹ * ((x * y) * h)) = x * y := by group
      have hdeg := PointedGradedVec.degEquiv_naturality
        (simpleObjMulHom (k := k) (ω := ω) x y) heq.symm txy
      rw [hmul_iso] at hdeg
      have htxy : PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x ⊗
          PointedGradedVec.simpleObj y) heq.symm txy =
          Pi.single x (PointedGradedVec.simpleObjUnit x ⊗ₜ[k]
            PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj y) (by group)
              (PointedGradedVec.simpleObjUnit y)) := by
        dsimp only [txy]; erw [PointedGradedVec.degEquiv_tensorObj_single]
        rw [PointedGradedVec.degEquiv_apply_degEquiv]
      rw [htxy] at hdeg
      simpa only [PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply, hdeg] using
        extractRightSimple_single Z.1 ((x * y) * h) (x * y) w
    exact hcast (x * (y * h * y⁻¹) * x⁻¹) h1.symm
      ((x * (y * h * y⁻¹) * x⁻¹)⁻¹ * (x * (y * h * y⁻¹))) h2.symm _
      (centerRhoDeg Z x (y * h * y⁻¹) (centerRhoDeg Z y h v))
  rw [hstep3, smul_smul, smul_smul] at hnat
  have hscalar : (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) *
      ((ω.ω x (x⁻¹ * (x * y)) ((x * y)⁻¹ * (x * y * h)) : k) *
        (((ω.ω x (y * h * y⁻¹) ((y * h * y⁻¹)⁻¹ * (x⁻¹ * (x * y * h))))⁻¹ : kˣ) : k) *
        (ω.ω (x * (y * h * y⁻¹) * x⁻¹)
          ((x * (y * h * y⁻¹) * x⁻¹)⁻¹ * (x * (y * h * y⁻¹)))
          ((x * (y * h * y⁻¹))⁻¹ * (x * y * h)) : k)) = 1 := by
    rw [h2, h3, h4, inv_mul_cancel_left, inv_mul_cancel_left, h1,
      NormalizedThreeCocycle.transgressedTwoCochain_def]
    have hc1 : x⁻¹ * (x * y * h * (x * y)⁻¹) * x = y * h * y⁻¹ := by group
    have hc2 : (x * y)⁻¹ * (x * y * h * (x * y)⁻¹) * (x * y) = h := by group
    rw [hc1, hc2]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    calc _ = ((ω.ω x (y * h * y⁻¹) y : k) * (ω.ω x (y * h * y⁻¹) y : k)⁻¹) *
            ((ω.ω (x * y * h * (x * y)⁻¹) x y : k)⁻¹ * (ω.ω (x * y * h * (x * y)⁻¹) x y : k)) *
            ((ω.ω x y h : k)⁻¹ * (ω.ω x y h : k)) := by ring
      _ = 1 := by
        rw [mul_inv_cancel₀ (ω.ω _ _ _).ne_zero, inv_mul_cancel₀ (ω.ω _ _ _).ne_zero,
          inv_mul_cancel₀ (ω.ω _ _ _).ne_zero]; ring
  have hscaled := congrArg (fun z ↦ (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) •
    PointedGradedVec.degEquiv (V := Z.1) h1.symm z) hnat
  simp only [map_smul, PointedGradedVec.degEquiv_apply_degEquiv, PointedGradedVec.degEquiv_rfl,
    LinearEquiv.refl_apply, smul_smul] at hscaled
  simp only [Units.val_inv_eq_inv_val] at hscalar hscaled
  rw [hscalar, one_smul] at hscaled
  exact hscaled.symm

private def fromProj (Z : Center (PointedGradedVec k G ω)) (g : G) :
    (∀ a : G, Z.1.deg a) →ₗ[k] (∀ a : G, Z.1.deg a) :=
  LinearMap.single k (fun h ↦ (Z.1.deg h : Type (max u v))) g ∘ₗ
    LinearMap.proj (R := k) (φ := fun h ↦ (Z.1.deg h : Type (max u v))) g

private lemma fromProj_apply (Z : Center (PointedGradedVec k G ω)) (g : G)
    (f : ∀ a : G, Z.1.deg a) : fromProj Z g f = Pi.single g (f g) := rfl

private def fromRho (Z : Center (PointedGradedVec k G ω)) (x : G) :
    (∀ a : G, Z.1.deg a) →ₗ[k] (∀ a : G, Z.1.deg a) :=
  LinearMap.pi fun g ↦
    PointedGradedVec.degEquiv (V := Z.1) (show x * (x⁻¹ * g * x) * x⁻¹ = g by group) ∘ₗ
      centerRhoDeg Z x (x⁻¹ * g * x) ∘ₗ
      LinearMap.proj (R := k) (φ := fun h ↦ (Z.1.deg h : Type (max u v))) (x⁻¹ * g * x)

private lemma fromRho_apply (Z : Center (PointedGradedVec k G ω)) (x : G)
    (f : ∀ a : G, Z.1.deg a) (g : G) :
    fromRho Z x f g =
      PointedGradedVec.degEquiv (V := Z.1) (show x * (x⁻¹ * g * x) * x⁻¹ = g by group)
        (centerRhoDeg Z x (x⁻¹ * g * x) (f (x⁻¹ * g * x))) := rfl

private def fromCenterObj (Z : Center (PointedGradedVec k G ω)) : TwistedDoubleRep k G ω where
  V := FGModuleCat.of k (∀ g : G, Z.1.deg g)
  proj := fromProj Z
  proj_comp_self g := LinearMap.ext fun (f : ∀ a, Z.1.deg a) ↦ funext fun h ↦ by
    rw [LinearMap.comp_apply, fromProj_apply, fromProj_apply, Pi.single_eq_same]
  proj_comp_of_ne g₁ g₂ hgh := LinearMap.ext fun (f : ∀ a, Z.1.deg a) ↦ funext fun a ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, fromProj_apply, fromProj_apply,
      Pi.single_eq_of_ne hgh, Pi.single_zero, Pi.zero_apply]
  sum_proj := LinearMap.ext fun (f : ∀ a, Z.1.deg a) ↦ funext fun h ↦ by simp [fromProj_apply]
  ρ := fromRho Z
  ρ_one := LinearMap.ext fun (f : ∀ a, Z.1.deg a) ↦ funext fun g ↦ by
    rw [fromRho_apply, LinearMap.id_apply, centerRhoDeg_one,
      PointedGradedVec.degEquiv_apply_degEquiv]
    exact (by rintro _ rfl e; exact degEquiv_self e (f g) :
      ∀ (g' : G), g = g' → ∀ (e : g' = g),
        PointedGradedVec.degEquiv (V := Z.1) e (f g') = f g) (1⁻¹ * g * 1) (by group) _
  proj_conj x h := LinearMap.ext fun (f : ∀ a, Z.1.deg a) ↦ funext fun g ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, fromProj_apply, fromProj_apply, fromRho_apply]
    by_cases hg : g = x * h * x⁻¹
    · subst hg; rw [Pi.single_eq_same, fromRho_apply]
      have h1 : x⁻¹ * (x * h * x⁻¹) * x = h := by group
      exact (by rintro _ rfl _; simp [Pi.single_eq_same] :
        ∀ (h' : G), h = h' → ∀ (e : x * h' * x⁻¹ = x * h * x⁻¹),
          PointedGradedVec.degEquiv (V := Z.1) e
            (centerRhoDeg Z x h' ((Pi.single h (f h) : ∀ a, Z.1.deg a) h')) =
          PointedGradedVec.degEquiv (V := Z.1) e (centerRhoDeg Z x h' (f h'))) _ h1.symm _
    · have hne : x⁻¹ * g * x ≠ h := fun heq ↦ hg (by
        have := congrArg (fun t ↦ x * t * x⁻¹) heq; simpa [mul_assoc] using this)
      rw [Pi.single_eq_of_ne hne, map_zero, map_zero, Pi.single_eq_of_ne hg]
  ρ_mul_proj x y h := LinearMap.ext fun (f : ∀ a, Z.1.deg a) ↦ funext fun g ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Pi.smul_apply, fromProj_apply, fromRho_apply, fromRho_apply, fromRho_apply]
    by_cases hg : g = x * y * h * (x * y)⁻¹
    · subst hg
      have h1 : x⁻¹ * (x * y * h * (x * y)⁻¹) * x = y * h * y⁻¹ := by group
      have h2 : y⁻¹ * (x⁻¹ * (x * y * h * (x * y)⁻¹) * x) * y = h := by group
      have h3 : (x * y)⁻¹ * (x * y * h * (x * y)⁻¹) * (x * y) = h := by group
      refine (by
          rintro _ _ _ rfl rfl rfl e₁ e₂ e₃
          simp only [Pi.single_eq_same, PointedGradedVec.degEquiv_rfl, LinearEquiv.refl_apply,
            centerRhoDeg_mul, map_smul, PointedGradedVec.degEquiv_apply_degEquiv] :
        ∀ (a b c : G), y * h * y⁻¹ = a → h = b → h = c →
          ∀ (e₁ : x * a * x⁻¹ = x * y * h * (x * y)⁻¹) (e₂ : y * b * y⁻¹ = a)
            (e₃ : (x * y) * c * (x * y)⁻¹ = x * y * h * (x * y)⁻¹),
            PointedGradedVec.degEquiv (V := Z.1) e₁ (centerRhoDeg Z x a
              (PointedGradedVec.degEquiv (V := Z.1) e₂
                (centerRhoDeg Z y b ((Pi.single h (f h) : ∀ d, Z.1.deg d) b)))) =
            (ω.transgressedTwoCochain (x * y * h * (x * y)⁻¹) x y : k) •
              PointedGradedVec.degEquiv (V := Z.1) e₃
                (centerRhoDeg Z (x * y) c ((Pi.single h (f h) : ∀ d, Z.1.deg d) c)))
        _ _ _ h1.symm h2.symm h3.symm _ _ _
    · have hne1 : y⁻¹ * (x⁻¹ * g * x) * y ≠ h := fun heq ↦ hg (by
        have := congrArg (fun t ↦ x * y * t * (x * y)⁻¹) heq; simpa [mul_assoc] using this)
      have hne2 : (x * y)⁻¹ * g * (x * y) ≠ h := fun heq ↦ hg (by
        have := congrArg (fun t ↦ x * y * t * (x * y)⁻¹) heq; simpa [mul_assoc] using this)
      rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]; simp

private lemma centerRhoDeg_naturality {Z₁ Z₂ : Center (PointedGradedVec k G ω)} (φ : Z₁ ⟶ Z₂)
    (x h : G) (v : Z₁.1.deg h) :
    (φ.f.app (x * h * x⁻¹)).hom.hom (centerRhoDeg Z₁ x h v) =
      centerRhoDeg Z₂ x h ((φ.f.app h).hom.hom v) := by
  have hcomm_inv : PointedGradedVec.simpleObj x ◁ φ.f ≫
      (Z₂.2.β (PointedGradedVec.simpleObj x)).inv =
      (Z₁.2.β (PointedGradedVec.simpleObj x)).inv ≫ φ.f ▷ PointedGradedVec.simpleObj x := by
    rw [← cancel_epi (Z₁.2.β (PointedGradedVec.simpleObj x)).hom,
      ← cancel_mono (Z₂.2.β (PointedGradedVec.simpleObj x)).hom]
    simp [Category.assoc, φ.comm (PointedGradedVec.simpleObj x)]
  have heval := congrArg (fun m : PointedGradedVec.simpleObj x ⊗ Z₁.1 ⟶
        Z₂.1 ⊗ PointedGradedVec.simpleObj x ↦
      extractRightSimple Z₂.1 (x * h) x ((m.app (x * h)).hom.hom (insertLeftSimple Z₁.1 x h v)))
    hcomm_inv
  simp only [PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
    pgv_whiskerLeft, pgv_whiskerRight] at heval
  rw [show ((PointedGradedVec.whiskerLeft (PointedGradedVec.simpleObj x) φ.f).app
        (x * h)).hom.hom (insertLeftSimple Z₁.1 x h v) =
      insertLeftSimple Z₂.1 x h ((φ.f.app h).hom.hom v) by
    rw [insertLeftSimple, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply,
      TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, PointedGradedVec.whiskerLeft_single,
      PointedGradedVec.degEquiv_naturality]; rfl] at heval
  rw [center_β_inv_simpleObj] at heval
  have hR : ((PointedGradedVec.whiskerRight φ.f
        (PointedGradedVec.simpleObj x)).app (x * h)).hom.hom
      (Pi.single (x * h * x⁻¹) (centerRhoDeg Z₁ x h v ⊗ₜ[k]
        PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
          (show x = (x * h * x⁻¹)⁻¹ * (x * h) by group) (PointedGradedVec.simpleObjUnit x))) =
      Pi.single (x * h * x⁻¹) ((φ.f.app (x * h * x⁻¹)).hom.hom (centerRhoDeg Z₁ x h v) ⊗ₜ[k]
        PointedGradedVec.degEquiv (V := PointedGradedVec.simpleObj x)
          (show x = (x * h * x⁻¹)⁻¹ * (x * h) by group) (PointedGradedVec.simpleObjUnit x)) :=
    PointedGradedVec.whiskerRight_single _ _ _ _ _ _
  rw [center_β_inv_simpleObj, hR, extractRightSimple_single, extractRightSimple_single] at heval
  exact heval.symm

variable (k G ω) in
/-- Inverse functor `fromCenter : Center (PointedGradedVec k G ω) ⥤ TwistedDoubleRep k G ω`. -/
def fromCenter : Center (PointedGradedVec k G ω) ⥤ TwistedDoubleRep k G ω where
  obj := fromCenterObj
  map {Z₁ Z₂} φ :=
    { hom := PointedGradedVec.fgHom (LinearMap.pi fun g ↦ (φ.f.app g).hom.hom ∘ₗ LinearMap.proj g)
      comm_proj g := LinearMap.ext fun (f : ∀ a, _) ↦ funext fun a ↦ by
        change (φ.f.app a).hom.hom (fromProj Z₁ g f a) =
          fromProj Z₂ g (fun b ↦ (φ.f.app b).hom.hom (f b)) a
        rw [fromProj_apply, fromProj_apply]
        by_cases ha : a = g
        · subst ha; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne ha]
      comm_ρ x := LinearMap.ext fun (f : ∀ a, _) ↦ funext fun g ↦ by
        change (φ.f.app g).hom.hom (fromRho Z₁ x f g) =
          fromRho Z₂ x (fun b ↦ (φ.f.app b).hom.hom (f b)) g
        rw [fromRho_apply, fromRho_apply, PointedGradedVec.degEquiv_naturality,
          centerRhoDeg_naturality] }
  map_id _ := hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  map_comp _ _ := hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

private def unitIsoCenter (X : TwistedDoubleRep k G ω) :
    X ≅ (fromCenter k G ω).obj ((toCenter k G ω).obj X) := by
  let e : X ≃ₗ[k] (∀ g : G, X.gradeSubmodule g) :=
    LinearEquiv.ofLinearMap (LinearMap.pi fun g ↦ projToGrade X g)
      (∑ g : G, (X.gradeSubmodule g).subtype ∘ₗ LinearMap.proj g)
      (LinearMap.ext fun f ↦ funext fun g ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply,
          LinearMap.sum_apply, projToGrade, map_sum, LinearMap.proj_apply, Submodule.coe_subtype]
        rw [Finset.sum_eq_single g]
        · exact (X.mem_gradeSubmodule_iff g (f g).1).mp (f g).2
        · intro h _ hhg
          exact Subtype.ext (X.proj_apply_eq_zero_of_mem_gradeSubmodule (Ne.symm hhg) (f h).2)
        · exact fun h ↦ absurd (Finset.mem_univ g) h)
      (LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
          LinearMap.proj_apply, LinearMap.pi_apply, projToGrade, LinearMap.codRestrict_apply,
          Submodule.coe_subtype, X.sum_proj_apply])
  refine isoMkOfLinearEquiv (e : X ≃ₗ[k] ((fromCenter k G ω).obj ((toCenter k G ω).obj X)))
    (fun g v ↦ funext fun h ↦ Subtype.ext <| by
      change X.proj h (X.proj g v) =
        ((Pi.single g (projToGrade X g v) : ∀ a, X.gradeSubmodule a) h).1
      by_cases hhg : h = g
      · subst hhg; simp [Pi.single_eq_same, projToGrade]
      · simp [Pi.single_eq_of_ne hhg, X.proj_proj_apply_of_ne hhg])
    (fun x v ↦ funext fun g ↦ Subtype.ext <| by
      change X.proj g (X.ρ x v) = (PointedGradedVec.degEquiv (V := toGraded X) _
        (extractRightSimple (toGraded X) (x * (x⁻¹ * g * x)) x
          (toHalfBraidingInv X (PointedGradedVec.simpleObj x) (x * (x⁻¹ * g * x))
            (Pi.single x (PointedGradedVec.simpleObjUnit x ⊗ₜ[k] PointedGradedVec.degEquiv
              (V := toGraded X) (inv_mul_cancel_left x (x⁻¹ * g * x)).symm
              (projToGrade X (x⁻¹ * g * x) v)))))).1
      rw [toGraded_degEquiv_coe, toHalfBraidingInv_single, extractRightSimple_single]
      have hconj := X.ρ_proj_apply x (x⁻¹ * g * x) v
      rw [show x * (x⁻¹ * g * x) * x⁻¹ = g by group] at hconj
      rw [ρGrade_coe, toGraded_degEquiv_coe]; exact hconj.symm)

private def counitIsoCenterEquiv (Z : Center (PointedGradedVec k G ω)) (g : G) :
    ((fromCenterObj Z).gradeSubmodule g : Type (max u v)) ≃ₗ[k] (Z.1.deg g : Type (max u v)) :=
  LinearEquiv.ofLinearMap
    (LinearMap.proj (R := k) (φ := fun h ↦ (Z.1.deg h : Type (max u v))) g ∘ₗ
      ((fromCenterObj Z).gradeSubmodule g).subtype)
    ((LinearMap.single k (fun h ↦ (Z.1.deg h : Type (max u v))) g).codRestrict
      ((fromCenterObj Z).gradeSubmodule g) fun v ↦ (mem_gradeSubmodule_iff _ g _).mpr <| by
        change (Pi.single g ((Pi.single g v : ∀ c, Z.1.deg c) g) : ∀ c, Z.1.deg c) =
          Pi.single g v
        rw [Pi.single_eq_same])
    (LinearMap.ext fun v ↦ by
      change (Pi.single g v : ∀ c, Z.1.deg c) g = v; rw [Pi.single_eq_same])
    (LinearMap.ext fun f ↦ Subtype.ext <| by
      change Pi.single g (f.1 g) = f.1
      exact (mem_gradeSubmodule_iff (fromCenterObj Z) g f.1).mp f.2)

private def counitGradedIso (Z : Center (PointedGradedVec k G ω)) :
    toGraded (fromCenterObj Z) ≅ Z.1 where
  hom := ⟨fun g ↦ PointedGradedVec.fgHom (counitIsoCenterEquiv Z g).toLinearMap⟩
  inv := ⟨fun g ↦ PointedGradedVec.fgHom (counitIsoCenterEquiv Z g).symm.toLinearMap⟩
  hom_inv_id := PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
    simp only [PointedGradedVec.comp_app, PointedGradedVec.id_app, FGModuleCat.hom_hom_id,
      LinearMap.id_apply]
    exact (counitIsoCenterEquiv Z g).symm_apply_apply v
  inv_hom_id := PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
    simp only [PointedGradedVec.comp_app, PointedGradedVec.id_app, FGModuleCat.hom_hom_id,
      LinearMap.id_apply]
    exact (counitIsoCenterEquiv Z g).apply_symm_apply v

private def counitIsoCenterHom (Z : Center (PointedGradedVec k G ω)) :
    (toCenter k G ω).obj ((fromCenter k G ω).obj Z) ⟶ Z where
  f := (counitGradedIso Z).hom
  comm U := by
    let eL : toGraded (fromCenterObj Z) ⊗ U ≅ U ⊗ Z.1 :=
      whiskerRightIso (counitGradedIso Z) U ≪≫ Z.2.β U
    let eR : toGraded (fromCenterObj Z) ⊗ U ≅ U ⊗ Z.1 :=
      toHalfBraidingIso (fromCenterObj Z) U ≪≫ whiskerLeftIso U (counitGradedIso Z)
    change eL.hom = eR.hom
    suffices hinv : eL.inv = eR.inv by
      have hs : eL.symm = eR.symm := Iso.ext hinv; exact congrArg Iso.inv hs
    refine PointedGradedVec.hom_ext fun g ↦ FGModuleCat.hom_ext <|
      PointedGradedVec.pi_tensor_hom_ext fun x u v ↦ ?_
    simp only [eL, eR, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
      PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      pgv_whiskerRight, pgv_whiskerLeft]
    rw [center_β_inv_single, PointedGradedVec.whiskerRight_single,
      PointedGradedVec.whiskerLeft_single,
      show ((toHalfBraidingIso (fromCenterObj Z) U).inv.app g).hom.hom =
        toHalfBraidingInv (fromCenterObj Z) U g from rfl,
      toHalfBraidingInv_single]
    congr 1; congr 1; apply Subtype.ext; funext a
    change (Pi.single (g * x⁻¹) (PointedGradedVec.degEquiv (V := Z.1)
        (show x * (x⁻¹ * g) * x⁻¹ = g * x⁻¹ by group) (centerRhoDeg Z x (x⁻¹ * g) v)) :
        ∀ c, Z.1.deg c) a =
      fromRho Z x (Pi.single (x⁻¹ * g) v) a
    rw [fromRho_apply]
    by_cases ha : a = g * x⁻¹
    · subst ha; rw [Pi.single_eq_same]
      have hcast : ∀ (d : G) (hd : d = x⁻¹ * g) (h1 : x * d * x⁻¹ = g * x⁻¹),
          PointedGradedVec.degEquiv (V := Z.1) h1
            (centerRhoDeg Z x d ((Pi.single (x⁻¹ * g) v : ∀ c, Z.1.deg c) d)) =
          PointedGradedVec.degEquiv (V := Z.1) (show x * (x⁻¹ * g) * x⁻¹ = g * x⁻¹ by group)
            (centerRhoDeg Z x (x⁻¹ * g) v) := by
        rintro _ rfl _; simp [Pi.single_eq_same]
      exact (hcast _ (by group) _).symm
    · have hne : x⁻¹ * a * x ≠ x⁻¹ * g := fun heq ↦ ha (by
        have := congrArg (fun t ↦ x * t * x⁻¹) heq; simpa [mul_assoc] using this)
      rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hne, map_zero, map_zero]

private def counitIsoCenter (Z : Center (PointedGradedVec k G ω)) :
    (toCenter k G ω).obj ((fromCenter k G ω).obj Z) ≅ Z :=
  have : IsIso (counitIsoCenterHom Z).f := (counitGradedIso Z).isIso_hom
  Center.isoMk (counitIsoCenterHom Z)

end CenterEquiv
end TwistedDoubleRep

variable (k : Type u) [Field k] (G : Type v) [Group G] [Fintype G] [DecidableEq G]
  (ω : NormalizedThreeCocycle G k) in
/-- Braided $k$-linear strong monoidal equivalence between `TwistedDoubleRep k G ω` and the
Drinfeld center `Center (PointedGradedVec k G ω)` of `Vec_G^ω`. -/
def twistedDoubleEquivCenter :
    TwistedDoubleRep k G ω ≌ Center (PointedGradedVec k G ω) where
  functor := TwistedDoubleRep.toCenter k G ω
  inverse := TwistedDoubleRep.fromCenter k G ω
  unitIso := NatIso.ofComponents TwistedDoubleRep.unitIsoCenter fun {X Y} φ ↦
    TwistedDoubleRep.hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ funext fun g ↦
      Subtype.ext <| by
        change Y.proj g (φ.hom.hom.hom v) = φ.hom.hom.hom (X.proj g v)
        exact (φ.comm_proj_apply g v).symm
  counitIso := NatIso.ofComponents TwistedDoubleRep.counitIsoCenter fun _ ↦
    Center.ext _ _ <| PointedGradedVec.hom_ext fun _ ↦ FGModuleCat.hom_ext <| rfl
  functor_unitIso_comp X := Center.ext _ _ <| PointedGradedVec.hom_ext fun g ↦
    FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
      dsimp only [NatIso.ofComponents_hom_app, Functor.id_obj, Center.comp_f,
        PointedGradedVec.comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
        TwistedDoubleRep.toCenter, TwistedDoubleRep.toGradedMap, TwistedDoubleRep.unitIsoCenter,
        TwistedDoubleRep.isoMkOfLinearEquiv_hom_apply, LinearEquiv.coe_mk, LinearMap.pi_apply,
        TwistedDoubleRep.projToGrade, LinearMap.codRestrict_apply,
        TwistedDoubleRep.counitIsoCenter, Center.isoMk_hom, TwistedDoubleRep.counitIsoCenterHom,
        TwistedDoubleRep.counitGradedIso, TwistedDoubleRep.counitIsoCenterEquiv,
        LinearEquiv.coe_ofLinearMap, Submodule.coe_subtype, Center.id_f, PointedGradedVec.id_app,
        FGModuleCat.hom_hom_id, LinearMap.id_apply, PointedGradedVec.fgHom_hom_hom]
      exact (X.mem_gradeSubmodule_iff g v.1).mp v.2

@[simp] theorem twistedDoubleEquivCenter_functor {k : Type u} [Field k] {G : Type v} [Group G]
    [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G k} :
    (twistedDoubleEquivCenter k G ω).functor = TwistedDoubleRep.toCenter k G ω := by rfl

/-! ### Part 2: Abelian and Rigid Category Structures on `TwistedDoubleRep k G ω` -/

namespace TwistedDoubleRep

section AbelianRigid

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G]
  {ω : NormalizedThreeCocycle G k}

instance instHasFiniteLimits : HasFiniteLimits (TwistedDoubleRep k G ω) := by
  classical
  exact ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (twistedDoubleEquivCenter k G ω).functor⟩

instance instHasFiniteBiproducts : HasFiniteBiproducts (TwistedDoubleRep k G ω) :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance instAbelian : Abelian (TwistedDoubleRep k G ω) := by
  classical
  exact abelianOfEquivalence (twistedDoubleEquivCenter k G ω).functor

instance instRigidCategory : RigidCategory (TwistedDoubleRep k G ω) := by
  classical
  have : (twistedDoubleEquivCenter k G ω).functor.Monoidal := by
    rw [twistedDoubleEquivCenter_functor]; exact instMonoidalToCenter
  exact rigidCategoryOfEquivalence (twistedDoubleEquivCenter k G ω).toAdjunction

end AbelianRigid

end TwistedDoubleRep

end CategoryTheory.MonoidalCategory
