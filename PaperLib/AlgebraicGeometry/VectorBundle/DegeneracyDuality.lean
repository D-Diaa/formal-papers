module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Dual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Fiber Duality for Vector-Bundle Morphisms

Given a morphism `σ : V.obj ⟶ W.obj` between finite locally free sheaves on a scheme `X`, this
module constructs the dual bundle morphism `dualHom σ`, the pointwise virtual rank difference
`virtualRankDiff V W x`, the residue-field fiber spaces `fiberSpace x E` and linear maps
`fiberHom x σ`, and the canonical fiber duality isomorphism
`fiberSpaceDualEquiv x E : fiberSpace x E.dual ≃ₗ[κ(x)] Module.Dual (κ(x)) (fiberSpace x E)`
intertwining `fiberHom x (dualHom σ)` with `(fiberHom x σ).dualMap`.

## Main declarations

* `LinearMap.finrank_coker_sub_finrank_coker_dualMap`: over any field, the difference between the
  cokernel dimensions of `f` and `f.dualMap` equals `dim B - dim A`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualHom`: the dual morphism
  `W.dual.obj ⟶ V.dual.obj` induced by precomposition on internal Hom into `𝒪_X`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.virtualRankDiff`: the pointwise virtual rank
  difference `rk_x(W) - rk_x(V) ∈ ℤ`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fiberSpace`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fiberHom`: the residue-field fiber
  `Γ(ι_x^* E, ⊤)` and the induced `κ(x)`-linear fiber map.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fiberSpaceDualEquiv`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fiberSpaceDualEquiv_fiberHom_dualHom`:
  canonical fiber duality equivalence and its naturality with respect to `dualHom`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual_apply`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.virtualRankDiff_dual`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finrank_coker_fiberHom_dualHom`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finrank_coker_fiberHom_sub_dualHom`:
  invariance of rank under dualization and the fiberwise cokernel dimension duality identity.
-/

@[expose] public section

namespace LinearMap

/-- Over any field `K`, for `f : A →ₗ[K] B` between finite-dimensional spaces,
`dim_K(coker f) - dim_K(coker f^*) = dim_K(B) - dim_K(A)`. -/
theorem finrank_coker_sub_finrank_coker_dualMap {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] (f : A →ₗ[K] B) :
    (Module.finrank K (B ⧸ LinearMap.range f) : ℤ) -
        (Module.finrank K (Module.Dual K A ⧸ LinearMap.range f.dualMap) : ℤ) =
      (Module.finrank K B : ℤ) - (Module.finrank K A : ℤ) := by
  have hdual : Module.finrank K (Module.Dual K A ⧸ LinearMap.range f.dualMap) =
      Module.finrank K (LinearMap.ker f) := f.finrank_quotient_range_dualMap
  have hcoker : Module.finrank K (B ⧸ LinearMap.range f) + Module.finrank K (LinearMap.range f) =
      Module.finrank K B := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have hrn : Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K A := f.finrank_range_add_finrank_ker
  omega

end LinearMap

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open CategoryTheory MonoidalCategory MonoidalClosed _root_.AlgebraicGeometry

universe u

noncomputable section

section DualAndFiber

variable {X : Scheme.{u}}

/-- The dual morphism `W^∨ ⟶ V^∨` induced by precomposition on internal Hom into `𝒪_X`. -/
def dualHom {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    W.dual.obj ⟶ V.dual.obj :=
  (MonoidalClosed.pre σ).app (𝟙_ X.Modules)

/-- Unfolded definition of `dualHom`. -/
theorem dualHom_def {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    dualHom σ = (MonoidalClosed.pre σ).app (𝟙_ X.Modules) :=
  rfl

/-- Dualizing the identity morphism yields the identity morphism on the dual sheaf. -/
@[simp]
theorem dualHom_id (V : FiniteLocallyFreeSheaf X) :
    dualHom (𝟙 V.obj) = 𝟙 V.dual.obj := by
  simp [dualHom_def, MonoidalClosed.pre_id]

/-- Dualizing reverses composition of morphisms of finite locally free sheaves. -/
@[simp]
theorem dualHom_comp {U V W : FiniteLocallyFreeSheaf X}
    (σ₁ : U.obj ⟶ V.obj) (σ₂ : V.obj ⟶ W.obj) :
    dualHom (σ₁ ≫ σ₂) = dualHom σ₂ ≫ dualHom σ₁ := by
  simp [dualHom_def, MonoidalClosed.pre_map]

/-- The pointwise virtual rank difference `rk_x(W) - rk_x(V) ∈ ℤ` of a pair of finite locally
free sheaves `(V, W)` at `x : X`. -/
def virtualRankDiff (V W : FiniteLocallyFreeSheaf X) (x : X) : ℤ :=
  (W.rank x : ℤ) - (V.rank x : ℤ)

/-- Unfolded definition of `virtualRankDiff`. -/
theorem virtualRankDiff_def (V W : FiniteLocallyFreeSheaf X) (x : X) :
    virtualRankDiff V W x = (W.rank x : ℤ) - (V.rank x : ℤ) :=
  rfl

/-- The residue-field fiber `E(x) = Γ(Spec κ(x), ι_x^* E)` of a finite locally free sheaf `E` at
a point `x : X`. -/
abbrev fiberSpace (x : X) (E : FiniteLocallyFreeSheaf X) : Type u :=
  Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj E.obj, ⊤)

/-- Unfolded definition of `fiberSpace`. -/
theorem fiberSpace_def (x : X) (E : FiniteLocallyFreeSheaf X) :
    fiberSpace x E = Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj E.obj, ⊤) :=
  rfl

instance finiteDimensional_fiberSpace (x : X) (E : FiniteLocallyFreeSheaf X) :
    FiniteDimensional (X.residueField x) (fiberSpace x E) := by
  have hfin := (finite_projective_moduleSpecΓ ((pullback (X.fromSpecResidueField x)).obj E)).1
  exact Module.Finite.equiv
    (moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj _ E))).toLinearEquiv

/-- The dimension of the fiber space `fiberSpace x E` over `κ(x)` equals `E.rank x`. -/
@[simp]
theorem finrank_fiberSpace (x : X) (E : FiniteLocallyFreeSheaf X) :
    Module.finrank (X.residueField x) (fiberSpace x E) = E.rank x := by
  let p : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
  have h := finrank_moduleSpecΓ ((pullback (X.fromSpecResidueField x)).obj E) p
  have heq : Module.finrank (X.residueField x)
      (moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj E).obj) =
      Module.finrank (X.residueField x) (fiberSpace x E) :=
    (moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj _ E))).toLinearEquiv.finrank_eq
  rw [heq] at h
  have hr : ((pullback (X.fromSpecResidueField x)).obj E).rank p = E.rank x := by
    rw [rank_pullback_apply, Scheme.fromSpecResidueField_apply]
  exact h.trans hr

/-- The `κ(x)`-linear fiber map `fiberSpace x V →ₗ[κ(x)] fiberSpace x W` induced by a morphism
`σ : V.obj ⟶ W.obj`. -/
def fiberHom (x : X) {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    fiberSpace x V →ₗ[X.residueField x] fiberSpace x W :=
  (moduleSpecΓFunctor.map ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map σ)).hom

/-- Unfolded definition of `fiberHom`. -/
theorem fiberHom_def (x : X) {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    fiberHom x σ =
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map σ)).hom :=
  rfl

/-- Evaluation of `fiberHom x σ` on a section of `fiberSpace x V`. -/
@[simp]
theorem fiberHom_apply (x : X) {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    (v : fiberSpace x V) :
    fiberHom x σ v = ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map σ).app ⊤ v :=
  rfl

/-- The fiber map of the identity morphism is the identity linear map. -/
@[simp]
theorem fiberHom_id (x : X) (V : FiniteLocallyFreeSheaf X) :
    fiberHom x (𝟙 V.obj) = LinearMap.id := by
  rw [fiberHom_def, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id]
  rfl

/-- Taking fiber maps preserves composition of morphisms. -/
@[simp]
theorem fiberHom_comp (x : X) {U V W : FiniteLocallyFreeSheaf X}
    (σ₁ : U.obj ⟶ V.obj) (σ₂ : V.obj ⟶ W.obj) :
    fiberHom x (σ₁ ≫ σ₂) = (fiberHom x σ₂).comp (fiberHom x σ₁) := by
  rw [fiberHom_def, fiberHom_def, fiberHom_def, Functor.map_comp, Functor.map_comp,
    ModuleCat.hom_comp]
  ext v
  rfl

private def pullbackDualAffineIso (x : X) (E : FiniteLocallyFreeSheaf X) :
    (pullback (X.fromSpecResidueField x)).obj (dual E) ≅
      (finiteProjectiveEquiv (X.residueField x)).functor.obj
        (FiniteProjectiveModules.dual (X.residueField x)
          ((finiteProjectiveEquiv (X.residueField x)).inverse.obj
            ((pullback (X.fromSpecResidueField x)).obj E))) :=
  let ι := X.fromSpecResidueField x
  let κ := X.residueField x
  let E' := (pullback ι).obj E
  let P := (finiteProjectiveEquiv κ).inverse.obj E'
  pullbackDualIso ι E ≪≫
    dualFunctor.mapIso ((finiteProjectiveEquiv κ).counitIso.app E').op ≪≫
    (finiteProjectiveEquivDualIso κ P).symm

private lemma pullbackDualAffineIso_naturality (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) :
    ((pullback (X.fromSpecResidueField x)).map
        (ObjectProperty.homMk (dualHom σ) : dual W ⟶ dual V)).hom ≫
        (pullbackDualAffineIso x V).hom.hom =
      (pullbackDualAffineIso x W).hom.hom ≫
        ((finiteProjectiveEquiv (X.residueField x)).functor.map
          (FiniteProjectiveModules.dualMap (X.residueField x)
            ((finiteProjectiveEquiv (X.residueField x)).inverse.map
              ((pullback (X.fromSpecResidueField x)).map (ObjectProperty.homMk σ))))).hom := by
  let ι := X.fromSpecResidueField x
  let κ := X.residueField x
  let g : V ⟶ W := ObjectProperty.homMk σ
  let f' := (pullback ι).map g
  let fP := (finiteProjectiveEquiv κ).inverse.map f'
  let P_V := (finiteProjectiveEquiv κ).inverse.obj ((pullback ι).obj V)
  let P_W := (finiteProjectiveEquiv κ).inverse.obj ((pullback ι).obj W)
  have h1 :
      ((pullback ι).map (ObjectProperty.homMk (dualHom σ) : dual W ⟶ dual V)).hom ≫
          (pullbackDualIso ι V).hom.hom =
        (pullbackDualIso ι W).hom.hom ≫ (pre f'.hom).app (𝟙_ (Spec κ).Modules) := by
    have hg : (ObjectProperty.homMk (dualHom σ) : dual W ⟶ dual V) = dualFunctor.map g.op :=
      ObjectProperty.hom_ext _ rfl
    rw [hg]
    exact congrArg (fun u ↦ u.hom) (pullbackDualIso_naturality ι g)
  have h2_obj :
      dualFunctor.map f'.op ≫
          dualFunctor.map ((finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj V)).op =
        dualFunctor.map ((finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj W)).op ≫
          dualFunctor.map ((finiteProjectiveEquiv κ).functor.map fP).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    have hnat_counit :
        (finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj V) ≫ f' =
          (finiteProjectiveEquiv κ).functor.map fP ≫
            (finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj W) :=
      ((finiteProjectiveEquiv κ).counitIso.hom.naturality f').symm
    rw [hnat_counit]
  have h2 :
      (pre f'.hom).app (𝟙_ (Spec κ).Modules) ≫
          (pre ((finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj V)).hom).app
            (𝟙_ (Spec κ).Modules) =
        (pre ((finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj W)).hom).app
            (𝟙_ (Spec κ).Modules) ≫
          (pre ((finiteProjectiveEquiv κ).functor.map fP).hom).app (𝟙_ (Spec κ).Modules) :=
    congrArg (fun u ↦ u.hom) h2_obj
  have h3_obj :
      (ObjectProperty.homMk
          ((pre ((finiteProjectiveEquiv κ).functor.map fP).hom).app (𝟙_ (Spec κ).Modules)) :
          dual ((finiteProjectiveEquiv κ).functor.obj P_W) ⟶
            dual ((finiteProjectiveEquiv κ).functor.obj P_V)) ≫
          (finiteProjectiveEquivDualIso κ P_V).inv =
        (finiteProjectiveEquivDualIso κ P_W).inv ≫
          (finiteProjectiveEquiv κ).functor.map (FiniteProjectiveModules.dualMap κ fP) := by
    rw [eq_comm, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    have hl :
        ((finiteProjectiveEquiv κ).functor.map (FiniteProjectiveModules.dualMap κ fP)).hom =
          (tilde.functor κ).map (ModuleCat.ofHom fP.hom.hom.dualMap) := by
      rw [finiteProjectiveEquiv_functor_map_hom, FiniteProjectiveModules.dualMap_hom]
      rfl
    have hr :
        (pre ((finiteProjectiveEquiv κ).functor.map fP).hom).app (𝟙_ (Spec κ).Modules) =
          (pre ((tilde.functor κ).map fP.hom)).app (𝟙_ (Spec κ).Modules) :=
      congrArg (fun u ↦ (pre u).app (𝟙_ (Spec κ).Modules))
        (finiteProjectiveEquiv_functor_map_hom κ fP)
    exact (congrArg (· ≫ (finiteProjectiveEquivDualIso κ P_V).hom.hom) hl).trans
      ((finiteProjectiveEquivDualIso_naturality κ fP).trans
        (congrArg ((finiteProjectiveEquivDualIso κ P_W).hom.hom ≫ ·) hr.symm))
  have h3 :
      (pre ((finiteProjectiveEquiv κ).functor.map fP).hom).app (𝟙_ (Spec κ).Modules) ≫
          (finiteProjectiveEquivDualIso κ P_V).inv.hom =
        (finiteProjectiveEquivDualIso κ P_W).inv.hom ≫
          ((finiteProjectiveEquiv κ).functor.map (FiniteProjectiveModules.dualMap κ fP)).hom :=
    congrArg (fun u ↦ u.hom) h3_obj
  change ((pullback ι).map (ObjectProperty.homMk (dualHom σ) : dual W ⟶ dual V)).hom ≫
      ((pullbackDualIso ι V).hom.hom ≫
        (pre ((finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj V)).hom).app
            (𝟙_ (Spec κ).Modules) ≫
          (finiteProjectiveEquivDualIso κ P_V).inv.hom) =
    ((pullbackDualIso ι W).hom.hom ≫
        (pre ((finiteProjectiveEquiv κ).counitIso.hom.app ((pullback ι).obj W)).hom).app
            (𝟙_ (Spec κ).Modules) ≫
          (finiteProjectiveEquivDualIso κ P_W).inv.hom) ≫
      ((finiteProjectiveEquiv κ).functor.map (FiniteProjectiveModules.dualMap κ fP)).hom
  rw [← Category.assoc, h1, Category.assoc,
    ← Category.assoc _ _ (finiteProjectiveEquivDualIso κ P_V).inv.hom,
    h2, Category.assoc, h3, Category.assoc, Category.assoc]

private def fiberDualStep0 (x : X) (E : FiniteLocallyFreeSheaf X) :
    fiberSpace x E.dual ≃ₗ[X.residueField x]
      moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj (dual E)).obj :=
  (moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj _ (dual E)).symm)).toLinearEquiv

private def fiberDualStep1 (x : X) (E : FiniteLocallyFreeSheaf X) :
    moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj (dual E)).obj ≃ₗ[
      X.residueField x]
      moduleSpecΓFunctor.obj
        ((finiteProjectiveEquiv (X.residueField x)).functor.obj
          (FiniteProjectiveModules.dual (X.residueField x)
            ((finiteProjectiveEquiv (X.residueField x)).inverse.obj
              ((pullback (X.fromSpecResidueField x)).obj E)))).obj :=
  (moduleSpecΓFunctor.mapIso
    ((Scheme.Modules.isFiniteLocallyFree (Spec (X.residueField x))).ι.mapIso
      (pullbackDualAffineIso x E))).toLinearEquiv

private def fiberDualStep2 (x : X) (E : FiniteLocallyFreeSheaf X) :
    moduleSpecΓFunctor.obj
        ((finiteProjectiveEquiv (X.residueField x)).functor.obj
          (FiniteProjectiveModules.dual (X.residueField x)
            ((finiteProjectiveEquiv (X.residueField x)).inverse.obj
              ((pullback (X.fromSpecResidueField x)).obj E)))).obj ≃ₗ[X.residueField x]
      Module.Dual (X.residueField x)
        (moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj E).obj) :=
  let κ := X.residueField x
  let M := FiniteProjectiveModules.dual κ
    ((finiteProjectiveEquiv κ).inverse.obj ((pullback (X.fromSpecResidueField x)).obj E))
  ((tilde.toTildeΓNatIso (R := κ)).symm.app M.obj).toLinearEquiv

private def fiberDualStep3 (x : X) (E : FiniteLocallyFreeSheaf X) :
    Module.Dual (X.residueField x)
        (moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj E).obj) ≃ₗ[
      X.residueField x]
      Module.Dual (X.residueField x) (fiberSpace x E) :=
  (moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj _ E).symm)).toLinearEquiv.dualMap

/-- The canonical `κ(x)`-linear equivalence
`fiberSpace x E.dual ≃ₗ[κ(x)] Dual κ(x) (fiberSpace x E)` identifying the fiber of the dual
sheaf with the linear dual of the fiber. -/
@[no_expose]
def fiberSpaceDualEquiv (x : X) (E : FiniteLocallyFreeSheaf X) :
    fiberSpace x E.dual ≃ₗ[X.residueField x]
      Module.Dual (X.residueField x) (fiberSpace x E) :=
  ((fiberDualStep0 x E).trans (fiberDualStep1 x E)).trans
    ((fiberDualStep2 x E).trans (fiberDualStep3 x E))

private lemma fiberDualStep0_naturality (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (φ : fiberSpace x W.dual) :
    fiberDualStep0 x V (fiberHom x (dualHom σ) φ) =
      (moduleSpecΓFunctor.map
        ((pullback (X.fromSpecResidueField x)).map
          (ObjectProperty.homMk (dualHom σ) : dual W ⟶ dual V)).hom).hom
        (fiberDualStep0 x W φ) := by
  let ι := X.fromSpecResidueField x
  have hpb :
      moduleSpecΓFunctor.map ((Scheme.Modules.pullback ι).map (dualHom σ)) ≫
        moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj ι (dual V)).symm) =
      moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj ι (dual W)).symm) ≫
        moduleSpecΓFunctor.map
          ((pullback ι).map (ObjectProperty.homMk (dualHom σ) : dual W ⟶ dual V)).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback_map_hom]
    simp
  exact ConcreteCategory.congr_hom hpb φ

private lemma fiberDualStep1_naturality (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj)
    (φ : moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj (dual W)).obj) :
    fiberDualStep1 x V
        ((moduleSpecΓFunctor.map
          ((pullback (X.fromSpecResidueField x)).map
            (ObjectProperty.homMk (dualHom σ) : dual W ⟶ dual V)).hom).hom φ) =
      (moduleSpecΓFunctor.map ((tilde.functor (X.residueField x)).map
        (FiniteProjectiveModules.dualMap (X.residueField x)
          ((finiteProjectiveEquiv (X.residueField x)).inverse.map
            ((pullback (X.fromSpecResidueField x)).map (ObjectProperty.homMk σ)))).hom)).hom
        (fiberDualStep1 x W φ) := by
  have h1 := congrArg moduleSpecΓFunctor.map (pullbackDualAffineIso_naturality x σ)
  simp only [Functor.map_comp, finiteProjectiveEquiv_functor_map_hom] at h1
  exact ConcreteCategory.congr_hom h1 φ

private lemma fiberDualStep2_naturality (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj)
    (φ : moduleSpecΓFunctor.obj
      ((finiteProjectiveEquiv (X.residueField x)).functor.obj
        (FiniteProjectiveModules.dual (X.residueField x)
          ((finiteProjectiveEquiv (X.residueField x)).inverse.obj
            ((pullback (X.fromSpecResidueField x)).obj W)))).obj) :
    fiberDualStep2 x V
        ((moduleSpecΓFunctor.map ((tilde.functor (X.residueField x)).map
          (FiniteProjectiveModules.dualMap (X.residueField x)
            ((finiteProjectiveEquiv (X.residueField x)).inverse.map
              ((pullback (X.fromSpecResidueField x)).map (ObjectProperty.homMk σ)))).hom)).hom
          φ) =
      ((finiteProjectiveEquiv (X.residueField x)).inverse.map
          ((pullback (X.fromSpecResidueField x)).map
            (ObjectProperty.homMk σ))).hom.hom.dualMap
        (fiberDualStep2 x W φ) := by
  let κ := X.residueField x
  let fP := (finiteProjectiveEquiv κ).inverse.map
    ((pullback (X.fromSpecResidueField x)).map (ObjectProperty.homMk σ))
  have hnat := (tilde.toTildeΓNatIso (R := κ)).inv.naturality
    (FiniteProjectiveModules.dualMap κ fP).hom
  have hrhs :
      (FiniteProjectiveModules.dualMap κ fP).hom.hom = fP.hom.hom.dualMap := by
    rw [FiniteProjectiveModules.dualMap_hom]
    rfl
  change ((tilde.toTildeΓNatIso (R := κ)).inv.app _).hom
      ((moduleSpecΓFunctor.map ((tilde.functor κ).map
        (FiniteProjectiveModules.dualMap κ fP).hom)).hom φ) =
    fP.hom.hom.dualMap (((tilde.toTildeΓNatIso (R := κ)).inv.app _).hom φ)
  rw [← hrhs]
  exact congrArg (fun u ↦ (ModuleCat.Hom.hom u) φ) hnat

private lemma fiberDualStep3_naturality (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj)
    (ψ : Module.Dual (X.residueField x)
      (moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj W).obj)) :
    fiberDualStep3 x V
        (((finiteProjectiveEquiv (X.residueField x)).inverse.map
            ((pullback (X.fromSpecResidueField x)).map
              (ObjectProperty.homMk σ))).hom.hom.dualMap ψ) =
      (fiberHom x σ).dualMap (fiberDualStep3 x W ψ) := by
  let ι := X.fromSpecResidueField x
  let κ := X.residueField x
  let g : V ⟶ W := ObjectProperty.homMk σ
  let fP := (finiteProjectiveEquiv κ).inverse.map ((pullback ι).map g)
  ext v
  have hmod :
      (Scheme.Modules.pullback ι).map σ ≫ eqToHom (pullback_obj_obj ι W).symm =
        eqToHom (pullback_obj_obj ι V).symm ≫ ((pullback ι).map g).hom := by
    rw [pullback_map_hom]
    simp [g]
  have hv :
      (moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj ι W).symm)).toLinearEquiv
          (fiberHom x σ v) =
        fP.hom.hom
          ((moduleSpecΓFunctor.mapIso
            (eqToIso (pullback_obj_obj ι V).symm)).toLinearEquiv v) :=
    LinearMap.congr_fun (congrArg (fun u ↦ (moduleSpecΓFunctor.map u).hom) hmod) v
  change ψ (fP.hom.hom _) = ψ _
  exact (congrArg ψ hv).symm

/-- Under `fiberSpaceDualEquiv`, the fiber map of `dualHom σ` agrees with the linear dual map
`(fiberHom x σ).dualMap`. -/
theorem fiberSpaceDualEquiv_fiberHom_dualHom (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (φ : fiberSpace x W.dual) :
    fiberSpaceDualEquiv x V (fiberHom x (dualHom σ) φ) =
      (fiberHom x σ).dualMap (fiberSpaceDualEquiv x W φ) := by
  simp only [fiberSpaceDualEquiv, LinearEquiv.trans_apply]
  rw [fiberDualStep0_naturality, fiberDualStep1_naturality, fiberDualStep2_naturality,
    fiberDualStep3_naturality]

/-- The dual sheaf `E.dual` has the same rank at every point `x : X` as `E`. -/
@[simp]
theorem rank_dual_apply (E : FiniteLocallyFreeSheaf X) (x : X) :
    E.dual.rank x = E.rank x := by
  rw [← finrank_fiberSpace x E.dual, (fiberSpaceDualEquiv x E).finrank_eq,
    Subspace.dual_finrank_eq, finrank_fiberSpace x E]

/-- Dualizing both bundles negates the virtual rank difference:
`virtualRankDiff W.dual V.dual x = - virtualRankDiff V W x`. -/
@[simp]
theorem virtualRankDiff_dual (V W : FiniteLocallyFreeSheaf X) (x : X) :
    virtualRankDiff W.dual V.dual x = - virtualRankDiff V W x := by
  simp only [virtualRankDiff_def, rank_dual_apply]
  ring

/-- The cokernel of `fiberHom x (dualHom σ)` is linearly equivalent to the cokernel of
`(fiberHom x σ).dualMap`, and hence has the same dimension over `κ(x)`. -/
theorem finrank_coker_fiberHom_dualHom (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) :
    Module.finrank (X.residueField x)
        (fiberSpace x V.dual ⧸ LinearMap.range (fiberHom x (dualHom σ))) =
      Module.finrank (X.residueField x)
        (Module.Dual (X.residueField x) (fiberSpace x V) ⧸
          LinearMap.range (fiberHom x σ).dualMap) := by
  refine (Submodule.Quotient.equiv _ _ (fiberSpaceDualEquiv x V) ?_).finrank_eq
  ext ψ
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨fiberSpaceDualEquiv x W φ, (fiberSpaceDualEquiv_fiberHom_dualHom x σ φ).symm⟩
  · rintro ⟨η, rfl⟩
    refine ⟨fiberHom x (dualHom σ) ((fiberSpaceDualEquiv x W).symm η), ⟨_, rfl⟩, ?_⟩
    exact (fiberSpaceDualEquiv_fiberHom_dualHom x σ ((fiberSpaceDualEquiv x W).symm η)).trans
      (by simp)

/-- Over any point `x : X`, the cokernel dimension difference between `fiberHom x σ` and
`fiberHom x (dualHom σ)` equals `virtualRankDiff V W x`. -/
theorem finrank_coker_fiberHom_sub_dualHom (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) :
    (Module.finrank (X.residueField x)
        (fiberSpace x W ⧸ LinearMap.range (fiberHom x σ)) : ℤ) -
      (Module.finrank (X.residueField x)
        (fiberSpace x V.dual ⧸ LinearMap.range (fiberHom x (dualHom σ))) : ℤ) =
      virtualRankDiff V W x := by
  rw [finrank_coker_fiberHom_dualHom x σ,
    LinearMap.finrank_coker_sub_finrank_coker_dualMap (fiberHom x σ),
    finrank_fiberSpace, finrank_fiberSpace, virtualRankDiff_def]

end DualAndFiber

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
