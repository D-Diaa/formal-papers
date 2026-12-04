module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cat
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Limits
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Subcoalgebra
import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import TauCeti.Algebra.Coalgebra.Comodule.Product
import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Rational Modules and Convolution Dual Bridge for Comodules

This module establishes the interoperation bridge between right comodules over a coalgebra `C`
and left modules over its convolution dual `TauCeti.ConvolutionDual R C` (rational modules),
worked out under standard Lean axioms.

## Main declarations

* `Algebra.ComoduleDualInterop.dualModuleAction_of_comodule`: the `R`-algebra homomorphism from
  `TauCeti.ConvolutionDual R C` into `Module.End R M` induced by contracting the right coaction.
* `Algebra.ComoduleDualInterop.IsDualModuleLinearMap` and
  `Algebra.ComoduleDualInterop.comoduleHom_iff_dualModuleLinearMap`: characterization of comodule
  morphisms as `R`-linear maps intertwining the convolution-dual actions when `C` is projective.
* `Algebra.ComoduleDualInterop.comoduleToDualSemimoduleFunctor`,
  `Algebra.ComoduleDualInterop.comoduleToDualModuleFunctor`, and
  `Algebra.ComoduleDualInterop.fgComoduleToDualModuleFunctor`: faithful (and, for projective `C`,
  full) functors from comodules and finitely generated comodules to modules over the convolution
  dual.
* `Algebra.ComoduleDualInterop.finiteCoalgebra_comoduleEquivDualModule`: category equivalence
  `TauCeti.ComoduleCat R C ≌ ModuleCat (TauCeti.ConvolutionDual R C)` for a finite projective
  coalgebra `C` over a commutative ring `R`, together with its finite-free specialization.
* `Algebra.ComoduleDualInterop.comoduleProdBinaryBicone`,
  `Algebra.ComoduleDualInterop.comoduleProdBinaryBiconeIsBilimit`, and
  `Algebra.ComoduleDualInterop.fgComoduleProd`: explicit binary biproduct structure on product
  comodules and preservation/reflection along the forgetful and dual-module functors.
* `Algebra.ComoduleDualInterop.cyclicSubcomodule` and
  `Algebra.ComoduleDualInterop.matrixCoefficient_subcoalgebra_fg`: fundamental finiteness results
  for cyclic subcomodules and matrix-coefficient subcoalgebras, including the quadratic dimension
  bound `Algebra.ComoduleDualInterop.finrank_matrixCoefficientSubcoalgebra_le` over a field.
* `Algebra.ComoduleDualInterop.convolutionDualEvalPairing` and
  `Algebra.ComoduleDualInterop.convolutionDual_evaluationPairing_multiplicative`: evaluation pairing
  identities for convolution products, group-like elements, finite projective bialgebras, and
  matrix coefficients, together with concrete positive and negative non-vacuity witnesses.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Algebra.ComoduleDualInterop

universe u v w x

/-! ## Section 1: Dual Convolution Action and Hom Equivalence -/

section DualActionSemiring

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]
variable [AddCommMonoid N] [Module R N] [TauCeti.Comodule R C N]

/-- The `R`-algebra action of `TauCeti.ConvolutionDual R C` on a right `C`-comodule `M`. -/
@[nolint defsWithUnderscore]
noncomputable def dualModuleAction_of_comodule :
    TauCeti.ConvolutionDual R C →ₐ[R] Module.End R M :=
  TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := M)

/-- Unapplied definitional characterization of `dualModuleAction_of_comodule`. -/
theorem dualModuleAction_of_comodule_def :
    dualModuleAction_of_comodule (R := R) (C := C) (M := M) =
      TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := M) := (rfl)

/-- Evaluating `dualModuleAction_of_comodule` contracts the right coaction against `φ.ofConv`. -/
@[simp]
theorem dualModuleAction_of_comodule_apply (φ : TauCeti.ConvolutionDual R C) (m : M) :
    dualModuleAction_of_comodule (R := R) (C := C) (M := M) φ m =
      LinearMap.tensorComponent φ.ofConv (TauCeti.Comodule.coact (R := R) (C := C) m) :=
  TauCeti.Comodule.convolutionAction_apply φ m

/-- The unit of the convolution dual acts as the identity endomorphism on `M`. -/
theorem dualModuleAction_of_comodule_one (m : M) :
    dualModuleAction_of_comodule (R := R) (C := C) (M := M) 1 m = m := by simp

/-- Multiplication in the convolution dual acts by composition of endomorphisms on `M`. -/
theorem dualModuleAction_of_comodule_mul (φ ψ : TauCeti.ConvolutionDual R C) (m : M) :
    dualModuleAction_of_comodule (R := R) (C := C) (M := M) (φ * ψ) m =
      dualModuleAction_of_comodule (R := R) (C := C) (M := M) φ
        (dualModuleAction_of_comodule (R := R) (C := C) (M := M) ψ m) := by simp

/-- The ground-ring algebra map into the convolution dual acts by the ground-ring action. -/
theorem dualModuleAction_of_comodule_algebraMap (r : R) (m : M) :
    dualModuleAction_of_comodule (R := R) (C := C) (M := M)
        (algebraMap R (TauCeti.ConvolutionDual R C) r) m = r • m := by simp

/-- Named left `TauCeti.ConvolutionDual R C`-module structure on `M` (not a global instance). -/
@[instance_reducible]
noncomputable def dualModuleOfComodule : Module (TauCeti.ConvolutionDual R C) M :=
  Module.compHom M (dualModuleAction_of_comodule (R := R) (C := C) (M := M)).toRingHom

/-- Scalar action under `dualModuleOfComodule` agrees with `dualModuleAction_of_comodule`. -/
@[simp]
theorem dualModule_of_comodule_smul (φ : TauCeti.ConvolutionDual R C) (m : M) :
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    φ • m = dualModuleAction_of_comodule (R := R) (C := C) (M := M) φ m := (rfl)

/-- Ground-ring scalars act compatibly through `algebraMap R (TauCeti.ConvolutionDual R C)`. -/
theorem dualModule_of_comodule_algebraMap_smul (r : R) (m : M) :
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    (algebraMap R (TauCeti.ConvolutionDual R C) r) • m = r • m :=
  dualModuleAction_of_comodule_algebraMap (R := R) (C := C) r m

/-- Scalar tower compatibility between `R`, `TauCeti.ConvolutionDual R C`, and `M`. -/
theorem dualModule_isScalarTower :
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    IsScalarTower R (TauCeti.ConvolutionDual R C) M :=
  let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
  IsScalarTower.of_algebraMap_smul fun r m ↦
    dualModule_of_comodule_algebraMap_smul (R := R) (C := C) (M := M) r m

/-- Predicate asserting that `f : M →ₗ[R] N` intertwines the convolution-dual actions. -/
def IsDualModuleLinearMap (f : M →ₗ[R] N) : Prop :=
  ∀ (φ : TauCeti.ConvolutionDual R C) (m : M),
    f (dualModuleAction_of_comodule (R := R) (C := C) (M := M) φ m) =
      dualModuleAction_of_comodule (R := R) (C := C) (M := N) φ (f m)

/-- Unapplied definitional characterization of `IsDualModuleLinearMap`. -/
theorem isDualModuleLinearMap_def (f : M →ₗ[R] N) :
    IsDualModuleLinearMap (R := R) (C := C) f ↔
      ∀ (φ : TauCeti.ConvolutionDual R C) (m : M),
        f (dualModuleAction_of_comodule (R := R) (C := C) (M := M) φ m) =
          dualModuleAction_of_comodule (R := R) (C := C) (M := N) φ (f m) := Iff.rfl

/-- Characterization of `IsDualModuleLinearMap` by equivariance under convolution-dual elements. -/
@[simp, grind =]
theorem isDualModuleLinearMap_iff (f : M →ₗ[R] N) :
    IsDualModuleLinearMap (R := R) (C := C) f ↔
      ∀ (φ : TauCeti.ConvolutionDual R C) (m : M),
        f (dualModuleAction_of_comodule (R := R) (C := C) (M := M) φ m) =
          dualModuleAction_of_comodule (R := R) (C := C) (M := N) φ (f m) := Iff.rfl

theorem isDualModuleLinearMap_id :
    IsDualModuleLinearMap (R := R) (C := C) (LinearMap.id : M →ₗ[R] M) := fun _ _ ↦ rfl

theorem isDualModuleLinearMap_comp {P : Type*}
    [AddCommMonoid P] [Module R P] [TauCeti.Comodule R C P]
    {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : IsDualModuleLinearMap (R := R) (C := C) g)
    (hf : IsDualModuleLinearMap (R := R) (C := C) f) :
    IsDualModuleLinearMap (R := R) (C := C) (g.comp f) := fun φ m ↦ by
  simp only [LinearMap.comp_apply, hf φ m, hg φ (f m)]

theorem isDualModuleLinearMap_zero :
    IsDualModuleLinearMap (R := R) (C := C) (0 : M →ₗ[R] N) := fun φ m ↦ by simp

theorem isDualModuleLinearMap_add {f g : M →ₗ[R] N}
    (hf : IsDualModuleLinearMap (R := R) (C := C) f)
    (hg : IsDualModuleLinearMap (R := R) (C := C) g) :
    IsDualModuleLinearMap (R := R) (C := C) (f + g) := fun φ m ↦ by
  simp only [LinearMap.add_apply, hf φ m, hg φ m, map_add]

theorem isDualModuleLinearMap_smul (r : R) {f : M →ₗ[R] N}
    (hf : IsDualModuleLinearMap (R := R) (C := C) f) :
    IsDualModuleLinearMap (R := R) (C := C) (r • f) := fun φ m ↦ by
  simp only [LinearMap.smul_apply, hf φ m, map_smul]

/-- Every comodule morphism intertwines the convolution-dual action without projectivity on `C`. -/
theorem comoduleHom_isDualModuleLinearMap (f : TauCeti.Comodule.Hom R C M N) :
    IsDualModuleLinearMap (R := R) (C := C) f.toLinearMap := fun φ m ↦ by
  simpa only [TauCeti.Comodule.Hom.coe_toLinearMap, dualModuleAction_of_comodule_def] using
    TauCeti.Comodule.Hom.map_convolutionAction f φ m

/-- Over a projective coalgebra `C`, `f : M →ₗ[R] N` commutes with coactions iff
`IsDualModuleLinearMap f`. -/
theorem comoduleHom_iff_dualModuleLinearMap [Module.Projective R C] (f : M →ₗ[R] N) :
    (_root_.TensorProduct.map f (LinearMap.id : C →ₗ[R] C) ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := C) (M := M) =
      TauCeti.Comodule.coact (R := R) (C := C) (M := N) ∘ₗ f) ↔
      IsDualModuleLinearMap (R := R) (C := C) f := by
  constructor
  · exact fun hcoact ↦ comoduleHom_isDualModuleLinearMap (R := R) (C := C) ⟨f, hcoact⟩
  · intro hf
    let := TauCeti.Comodule.convolutionModule (R := R) (C := C) (M := M)
    let := TauCeti.Comodule.convolutionModule (R := R) (C := C) (M := N)
    let g : M →ₗ[WithConv (C →ₗ[R] R)] N :=
      { toFun := f, map_add' := f.map_add, map_smul' := fun φ m ↦ hf φ m }
    have hg : (LinearMap.toComoduleHom g).toLinearMap = f := by
      ext m; exact LinearMap.toComoduleHom_apply g m
    simpa only [hg] using (LinearMap.toComoduleHom g).map_coact

/-- Over a projective coalgebra `C`, `f : M →ₗ[R] N` arises from a comodule morphism iff
`IsDualModuleLinearMap f`. -/
theorem comoduleHom_exists_iff_dualModuleLinearMap [Module.Projective R C] (f : M →ₗ[R] N) :
    (∃ g : TauCeti.Comodule.Hom R C M N, g.toLinearMap = f) ↔
      IsDualModuleLinearMap (R := R) (C := C) f := by
  rw [← comoduleHom_iff_dualModuleLinearMap (R := R) (C := C) f]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.map_coact, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

/-- Over a projective coalgebra `C`, comodule morphisms `M → N` are `R`-linearly equivalent to
`TauCeti.ConvolutionDual R C`-linear maps with respect to `dualModuleOfComodule`. -/
noncomputable def comoduleHomEquivDualModuleLinearMap [Module.Projective R C] :
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    let _ := dualModuleOfComodule (R := R) (C := C) (M := N)
    have := dualModule_isScalarTower (R := R) (C := C) (M := N)
    TauCeti.Comodule.Hom R C M N ≃ₗ[R] (M →ₗ[TauCeti.ConvolutionDual R C] N) :=
  let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
  let _ := dualModuleOfComodule (R := R) (C := C) (M := N)
  have := dualModule_isScalarTower (R := R) (C := C) (M := M)
  have := dualModule_isScalarTower (R := R) (C := C) (M := N)
  { toFun := fun f ↦
      { toFun := f, map_add' := f.map_add
        map_smul' := fun φ m ↦ comoduleHom_isDualModuleLinearMap (R := R) (C := C) f φ m }
    invFun := fun g ↦
      { toLinearMap :=
          { toFun := g, map_add' := g.map_add
            map_smul' := fun r m ↦ by
              have h1 : (algebraMap R (TauCeti.ConvolutionDual R C) r) • m = r • m :=
                dualModule_of_comodule_algebraMap_smul (R := R) (C := C) (M := M) r m
              have h2 : (algebraMap R (TauCeti.ConvolutionDual R C) r) • (g m) = r • g m :=
                dualModule_of_comodule_algebraMap_smul (R := R) (C := C) (M := N) r (g m)
              have hg := g.map_smul (algebraMap R (TauCeti.ConvolutionDual R C) r) m
              rw [h1, h2] at hg; exact hg }
        map_coact := (comoduleHom_iff_dualModuleLinearMap (R := R) (C := C) _).mpr
          fun φ m ↦ g.map_smul φ m }
    left_inv := fun _ ↦ by ext; rfl
    right_inv := fun _ ↦ by ext; rfl
    map_add' := fun _ _ ↦ by ext; rfl
    map_smul' := fun _ _ ↦ by ext; rfl }

@[simp]
theorem comoduleHom_equiv_dualModuleLinearMap_apply [Module.Projective R C]
    (f : TauCeti.Comodule.Hom R C M N) (m : M) :
    (comoduleHomEquivDualModuleLinearMap (R := R) (C := C) (M := M) (N := N) f) m = f m := (rfl)

@[simp]
theorem comoduleHom_equiv_dualModuleLinearMap_symm_apply [Module.Projective R C]
    (g : let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
         let _ := dualModuleOfComodule (R := R) (C := C) (M := N)
         M →ₗ[TauCeti.ConvolutionDual R C] N) (m : M) :
    ((comoduleHomEquivDualModuleLinearMap (R := R) (C := C) (M := M) (N := N)).symm g) m =
      g m := (rfl)

end DualActionSemiring

/-! ## Section 2: Faithful Functor and Finite-Projective Category Equivalence -/

section SemimoduleFunctor

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Functor from right `C`-comodules to left `TauCeti.ConvolutionDual R C`-semimodules. -/
@[expose] noncomputable def comoduleToDualSemimoduleFunctor :
    TauCeti.ComoduleCat.{u, v, w} R C ⥤ SemimoduleCat.{w} (TauCeti.ConvolutionDual R C) where
  obj M :=
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    SemimoduleCat.of (TauCeti.ConvolutionDual R C) M
  map {M N} f :=
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    let _ := dualModuleOfComodule (R := R) (C := C) (M := N)
    SemimoduleCat.ofHom
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun φ m ↦ by
          dsimp only [RingHom.id_apply]
          rw [dualModule_of_comodule_smul (R := R) (C := C) (M := M) φ m,
            dualModule_of_comodule_smul (R := R) (C := C) (M := N) φ (f m)]
          exact (isDualModuleLinearMap_iff (R := R) (C := C) f.toLinearMap).mp
            (comoduleHom_isDualModuleLinearMap (R := R) (C := C) f) φ m }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp]
theorem comoduleToDualSemimoduleFunctor_map_apply
    {M N : TauCeti.ComoduleCat.{u, v, w} R C} (f : M ⟶ N) (m : M) :
    ((comoduleToDualSemimoduleFunctor.{u, v, w} R C).map f) m = f m := rfl

/-- `comoduleToDualSemimoduleFunctor` is faithful over any commutative semiring. -/
instance comoduleToDualSemimoduleFunctor_faithful :
    (comoduleToDualSemimoduleFunctor.{u, v, w} R C).Faithful where
  map_injective {M N} f g h := by
    ext m
    exact congrArg (fun k : (comoduleToDualSemimoduleFunctor.{u, v, w} R C).obj M ⟶
      (comoduleToDualSemimoduleFunctor.{u, v, w} R C).obj N ↦ k m) h

/-- When `C` is projective over `R`, `comoduleToDualSemimoduleFunctor` is full. -/
noncomputable instance comoduleToDualSemimoduleFunctor_full [Module.Projective R C] :
    (comoduleToDualSemimoduleFunctor.{u, v, w} R C).Full where
  map_surjective {M N} f := by
    let := dualModuleOfComodule (R := R) (C := C) (M := M)
    let := dualModuleOfComodule (R := R) (C := C) (M := N)
    let g : TauCeti.Comodule.Hom R C M N :=
      (comoduleHomEquivDualModuleLinearMap (R := R) (C := C) (M := M) (N := N)).symm f.hom
    exact ⟨TauCeti.ComoduleCat.ofHom R C g, by ext; rfl⟩

end SemimoduleFunctor

section ModuleFunctor

variable (R : Type u) [CommRing R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Over a commutative ring `R`, the functor from `ComoduleCat R C` to
`ModuleCat (TauCeti.ConvolutionDual R C)`. -/
@[expose] noncomputable def comoduleToDualModuleFunctor :
    TauCeti.ComoduleCat.{u, v, w} R C ⥤ ModuleCat.{w} (TauCeti.ConvolutionDual R C) where
  obj M :=
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    ModuleCat.of (TauCeti.ConvolutionDual R C) M
  map {M N} f :=
    let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
    let _ := dualModuleOfComodule (R := R) (C := C) (M := N)
    ModuleCat.ofHom
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun φ m ↦ by
          dsimp only [RingHom.id_apply]
          rw [dualModule_of_comodule_smul (R := R) (C := C) (M := M) φ m,
            dualModule_of_comodule_smul (R := R) (C := C) (M := N) φ (f m)]
          exact (isDualModuleLinearMap_iff (R := R) (C := C) f.toLinearMap).mp
            (comoduleHom_isDualModuleLinearMap (R := R) (C := C) f) φ m }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp]
theorem comoduleToDualModuleFunctor_map_apply
    {M N : TauCeti.ComoduleCat.{u, v, w} R C} (f : M ⟶ N) (m : M) :
    ((comoduleToDualModuleFunctor.{u, v, w} R C).map f) m = f m := rfl

/-- `comoduleToDualModuleFunctor` is faithful. -/
instance comoduleToDualModuleFunctor_faithful :
    (comoduleToDualModuleFunctor.{u, v, w} R C).Faithful where
  map_injective {M N} f g h := by
    ext m
    exact congrArg (fun k : (comoduleToDualModuleFunctor.{u, v, w} R C).obj M ⟶
      (comoduleToDualModuleFunctor.{u, v, w} R C).obj N ↦ k m) h

/-- `comoduleToDualModuleFunctor` is an additive functor. -/
instance comoduleToDualModuleFunctor_additive :
    (comoduleToDualModuleFunctor.{u, v, w} R C).Additive where
  map_add {_ _} _ _ := by ext m; rfl

/-- When `C` is projective over `R`, `comoduleToDualModuleFunctor` is full. -/
noncomputable instance comoduleToDualModuleFunctor_full [Module.Projective R C] :
    (comoduleToDualModuleFunctor.{u, v, w} R C).Full where
  map_surjective {M N} f := by
    let := dualModuleOfComodule (R := R) (C := C) (M := M)
    let := dualModuleOfComodule (R := R) (C := C) (M := N)
    let g : TauCeti.Comodule.Hom R C M N :=
      (comoduleHomEquivDualModuleLinearMap (R := R) (C := C) (M := M) (N := N)).symm f.hom
    exact ⟨TauCeti.ComoduleCat.ofHom R C g, by ext; rfl⟩

/-- Restriction of `comoduleToDualModuleFunctor` to finitely generated comodules. -/
@[expose] noncomputable def fgComoduleToDualModuleFunctor :
    TauCeti.FGComoduleCat.{u, v, w} R C ⥤ ModuleCat.{w} (TauCeti.ConvolutionDual R C) :=
  TauCeti.FGComoduleCat.incl ⋙ comoduleToDualModuleFunctor.{u, v, w} R C

theorem fgComoduleToDualModuleFunctor_def :
    fgComoduleToDualModuleFunctor.{u, v, w} R C =
      TauCeti.FGComoduleCat.incl ⋙ comoduleToDualModuleFunctor.{u, v, w} R C := rfl

@[simp]
theorem fgComoduleToDualModuleFunctor_map_apply
    {M N : TauCeti.FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) (m : M) :
    ((fgComoduleToDualModuleFunctor.{u, v, w} R C).map f) m = f m := rfl

/-- Every finitely generated comodule maps to a finitely generated module over
`TauCeti.ConvolutionDual R C`. -/
theorem fgComoduleToDualModuleFunctor_obj_finite (M : TauCeti.FGComoduleCat.{u, v, w} R C) :
    Module.Finite (TauCeti.ConvolutionDual R C)
      ((fgComoduleToDualModuleFunctor.{u, v, w} R C).obj M) := by
  have : Module.Finite R M.obj := M.property
  let := dualModuleOfComodule (R := R) (C := C) (M := M.obj)
  have := dualModule_isScalarTower (R := R) (C := C) (M := M.obj)
  exact Module.Finite.of_restrictScalars_finite R (TauCeti.ConvolutionDual R C) M.obj

instance fgComoduleToDualModuleFunctor_faithful :
    (fgComoduleToDualModuleFunctor.{u, v, w} R C).Faithful :=
  inferInstanceAs
    (TauCeti.FGComoduleCat.incl ⋙ comoduleToDualModuleFunctor.{u, v, w} R C).Faithful

instance fgComoduleToDualModuleFunctor_additive :
    (fgComoduleToDualModuleFunctor.{u, v, w} R C).Additive :=
  inferInstanceAs
    (TauCeti.FGComoduleCat.incl ⋙ comoduleToDualModuleFunctor.{u, v, w} R C).Additive

noncomputable instance fgComoduleToDualModuleFunctor_full [Module.Projective R C] :
    (fgComoduleToDualModuleFunctor.{u, v, w} R C).Full :=
  inferInstanceAs
    (TauCeti.FGComoduleCat.incl ⋙ comoduleToDualModuleFunctor.{u, v, w} R C).Full

end ModuleFunctor

section FiniteEquivalence

variable (R : Type u) [CommRing R]
variable (C : Type v) [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [Module.Finite R C] [Module.Projective R C]

/-- The `R`-algebra homomorphism `TauCeti.ConvolutionDual R C →ₐ[R] Module.End R V` on a left
`TauCeti.ConvolutionDual R C`-module `V`. -/
@[expose] noncomputable def dualModuleToComoduleAlgHom (V : Type w) [AddCommGroup V]
    [Module (TauCeti.ConvolutionDual R C) V] :
    let _ : Module R V := Module.compHom V (algebraMap R (TauCeti.ConvolutionDual R C))
    TauCeti.ConvolutionDual R C →ₐ[R] Module.End R V :=
  let _ : Module R V := Module.compHom V (algebraMap R (TauCeti.ConvolutionDual R C))
  { toFun := fun φ ↦
      { toFun := fun v ↦ φ • v, map_add' := fun u v ↦ smul_add φ u v
        map_smul' := fun r v ↦ by
          change φ • ((algebraMap R (TauCeti.ConvolutionDual R C) r) • v) =
            (algebraMap R (TauCeti.ConvolutionDual R C) r) • (φ • v)
          rw [← mul_smul, ← mul_smul, Algebra.commutes] }
    map_one' := by ext v; exact one_smul _ v
    map_mul' := fun φ ψ ↦ by ext v; exact mul_smul φ ψ v
    map_zero' := by ext v; exact zero_smul _ v
    map_add' := fun φ ψ ↦ by ext v; exact add_smul φ ψ v
    commutes' := fun _ ↦ by ext; rfl }

/-- Object assignment of `dualModuleToComoduleFunctor`, equipping `V` with a right `C`-coaction
via `TauCeti.Comodule.ofConvolutionAction`. -/
@[expose] noncomputable def dualModuleToComoduleObj (V : Type w) [AddCommGroup V]
    [Module (TauCeti.ConvolutionDual R C) V] : TauCeti.ComoduleCat.{u, v, w} R C :=
  let _ : Module R V := Module.compHom V (algebraMap R (TauCeti.ConvolutionDual R C))
  let _ : TauCeti.Comodule R C V :=
    TauCeti.Comodule.ofConvolutionAction (dualModuleToComoduleAlgHom R C V)
  TauCeti.ComoduleCat.of R C V

private theorem dualModuleAction_of_comoduleObj (V : Type w) [AddCommGroup V]
    [Module (TauCeti.ConvolutionDual R C) V] (φ : TauCeti.ConvolutionDual R C) (v : V) :
    dualModuleAction_of_comodule (R := R) (C := C) (M := dualModuleToComoduleObj R C V) φ v =
      φ • v := by
  let : Module R V := Module.compHom V (algebraMap R (TauCeti.ConvolutionDual R C))
  let : TauCeti.Comodule R C V :=
    TauCeti.Comodule.ofConvolutionAction (dualModuleToComoduleAlgHom R C V)
  change dualModuleAction_of_comodule (R := R) (C := C) (M := V) φ v = φ • v
  rw [dualModuleAction_of_comodule_def,
    TauCeti.Comodule.convolutionAction_ofConvolutionAction (dualModuleToComoduleAlgHom R C V)]
  rfl

/-- Morphism assignment of `dualModuleToComoduleFunctor`. -/
noncomputable def dualModuleToComoduleMap
    {V W : ModuleCat.{w} (TauCeti.ConvolutionDual R C)} (f : V ⟶ W) :
    dualModuleToComoduleObj R C V ⟶ dualModuleToComoduleObj R C W :=
  let _ : Module R V := Module.compHom V (algebraMap R (TauCeti.ConvolutionDual R C))
  let _ : Module R W := Module.compHom W (algebraMap R (TauCeti.ConvolutionDual R C))
  let _ : TauCeti.Comodule R C V :=
    TauCeti.Comodule.ofConvolutionAction (dualModuleToComoduleAlgHom R C V)
  let _ : TauCeti.Comodule R C W :=
    TauCeti.Comodule.ofConvolutionAction (dualModuleToComoduleAlgHom R C W)
  let fR : V →ₗ[R] W :=
    { toFun := f, map_add' := f.hom.map_add
      map_smul' := fun r v ↦
        f.hom.map_smul (algebraMap R (TauCeti.ConvolutionDual R C) r) v }
  TauCeti.ComoduleCat.ofHom R C
    ⟨fR, (comoduleHom_iff_dualModuleLinearMap (R := R) (C := C) fR).mpr fun φ v ↦ by
      have hV := dualModuleAction_of_comoduleObj R C V φ v
      have hW := dualModuleAction_of_comoduleObj R C W φ (f v)
      change f (dualModuleAction_of_comodule (R := R) (C := C)
        (M := dualModuleToComoduleObj R C V) φ v) =
        dualModuleAction_of_comodule (R := R) (C := C)
          (M := dualModuleToComoduleObj R C W) φ (f v)
      rw [hV, hW]; exact f.hom.map_smul φ v⟩

/-- Quasi-inverse functor from `ModuleCat (TauCeti.ConvolutionDual R C)` to `ComoduleCat R C`
when `C` is a finite projective `R`-coalgebra, built via `TauCeti.Comodule.ofConvolutionAction`. -/
@[expose] noncomputable def dualModuleToComoduleFunctor :
    ModuleCat.{w} (TauCeti.ConvolutionDual R C) ⥤ TauCeti.ComoduleCat.{u, v, w} R C where
  obj V := dualModuleToComoduleObj R C V
  map f := dualModuleToComoduleMap R C f
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem dualModuleToComoduleFunctor_map_apply
    {V W : ModuleCat.{w} (TauCeti.ConvolutionDual R C)} (f : V ⟶ W) (v : V) :
    ((dualModuleToComoduleFunctor.{u, v, w} R C).map f) v = f v := (rfl)

/-- Component at `M` of the unit isomorphism
`𝟭 (ComoduleCat R C) ≅ comoduleToDualModuleFunctor ⋙ dualModuleToComoduleFunctor`. -/
noncomputable def dualModuleToComoduleUnitIsoApp
    (M : TauCeti.ComoduleCat.{u, v, w} R C) :
    M ≅ (comoduleToDualModuleFunctor.{u, v, w} R C ⋙
      dualModuleToComoduleFunctor.{u, v, w} R C).obj M :=
  let M' := (comoduleToDualModuleFunctor.{u, v, w} R C ⋙
    dualModuleToComoduleFunctor.{u, v, w} R C).obj M
  let e : M ≃ₗ[R] M' :=
    { toFun := fun m ↦ m, invFun := fun m ↦ m, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        change r • m =
          (let _ := dualModuleOfComodule (R := R) (C := C) (M := M)
           (algebraMap R (TauCeti.ConvolutionDual R C) r) • m)
        exact (dualModule_of_comodule_algebraMap_smul (R := R) (C := C) (M := M) r m).symm }
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := C) e
    ((comoduleHom_iff_dualModuleLinearMap (R := R) (C := C) e.toLinearMap).mpr fun φ m ↦ by
      have hM' := dualModuleAction_of_comoduleObj R C
        ((comoduleToDualModuleFunctor.{u, v, w} R C).obj M) φ m
      change dualModuleAction_of_comodule (R := R) (C := C) (M := M) φ m =
        dualModuleAction_of_comodule (R := R) (C := C) (M := M') φ m
      erw [hM']
      exact (dualModule_of_comodule_smul (R := R) (C := C) (M := M) φ m).symm)

private theorem dualModuleToComoduleUnitIsoApp_hom_apply
    (M : TauCeti.ComoduleCat.{u, v, w} R C) (m : M) :
    (dualModuleToComoduleUnitIsoApp R C M).hom m = m :=
  TauCeti.ComoduleCat.isoOfLinearEquiv_hom_apply R C _ _ m

private theorem dualModuleToComoduleUnitIsoApp_inv_apply
    (M : TauCeti.ComoduleCat.{u, v, w} R C)
    (m : (dualModuleToComoduleFunctor.{u, v, w} R C).obj
      ((comoduleToDualModuleFunctor.{u, v, w} R C).obj M)) :
    (dualModuleToComoduleUnitIsoApp R C M).inv m = m :=
  TauCeti.ComoduleCat.isoOfLinearEquiv_inv_apply R C _ _ m

/-- Component at `V` of the counit isomorphism
`dualModuleToComoduleFunctor ⋙ comoduleToDualModuleFunctor ≅ 𝟭 _`. -/
noncomputable def dualModuleToComoduleCounitIsoApp
    (V : ModuleCat.{w} (TauCeti.ConvolutionDual R C)) :
    (dualModuleToComoduleFunctor.{u, v, w} R C ⋙
      comoduleToDualModuleFunctor.{u, v, w} R C).obj V ≅ V :=
  let V' := (dualModuleToComoduleFunctor.{u, v, w} R C ⋙
    comoduleToDualModuleFunctor.{u, v, w} R C).obj V
  let e : V' ≃ₗ[TauCeti.ConvolutionDual R C] V :=
    { toFun := fun v ↦ v, invFun := fun v ↦ v, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun φ (v : V') ↦ by
        have hV' := dualModuleAction_of_comoduleObj R C V φ v
        erw [dualModule_of_comodule_smul (R := R) (C := C)
          (M := dualModuleToComoduleObj R C V) φ v]
        exact hV' }
  e.toModuleIso

private theorem dualModuleToComoduleCounitIsoApp_hom_apply
    (V : ModuleCat.{w} (TauCeti.ConvolutionDual R C))
    (v : (comoduleToDualModuleFunctor.{u, v, w} R C).obj
      ((dualModuleToComoduleFunctor.{u, v, w} R C).obj V)) :
    (dualModuleToComoduleCounitIsoApp R C V).hom v = v := (rfl)

private theorem dualModuleToComoduleCounitIsoApp_inv_apply
    (V : ModuleCat.{w} (TauCeti.ConvolutionDual R C)) (v : V) :
    (dualModuleToComoduleCounitIsoApp R C V).inv v = v := (rfl)

/-- For a finite projective coalgebra `C` over a commutative ring `R`, the category of right
`C`-comodules is equivalent to `ModuleCat (TauCeti.ConvolutionDual R C)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def finiteCoalgebra_comoduleEquivDualModule :
    TauCeti.ComoduleCat.{u, v, w} R C ≌ ModuleCat.{w} (TauCeti.ConvolutionDual R C) where
  functor := comoduleToDualModuleFunctor.{u, v, w} R C
  inverse := dualModuleToComoduleFunctor.{u, v, w} R C
  unitIso := NatIso.ofComponents (dualModuleToComoduleUnitIsoApp R C) fun _ ↦ by ext; rfl
  counitIso := NatIso.ofComponents (dualModuleToComoduleCounitIsoApp R C) fun _ ↦ by ext; rfl
  functor_unitIso_comp _ := by ext; rfl

@[simp]
theorem finiteCoalgebra_comoduleEquivDualModule_functor :
    (finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C).functor =
      comoduleToDualModuleFunctor.{u, v, w} R C := rfl

@[simp]
theorem finiteCoalgebra_comoduleEquivDualModule_inverse :
    (finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C).inverse =
      dualModuleToComoduleFunctor.{u, v, w} R C := rfl

theorem finiteCoalgebra_comoduleEquivDualModule_unitIso_hom_apply
    (M : TauCeti.ComoduleCat.{u, v, w} R C) (m : M) :
    ((finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C).unitIso.hom.app M) m = m :=
  dualModuleToComoduleUnitIsoApp_hom_apply R C M m

theorem finiteCoalgebra_comoduleEquivDualModule_unitIso_inv_apply
    (M : TauCeti.ComoduleCat.{u, v, w} R C)
    (m : (dualModuleToComoduleFunctor.{u, v, w} R C).obj
      ((comoduleToDualModuleFunctor.{u, v, w} R C).obj M)) :
    ((finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C).unitIso.inv.app M) m = m :=
  dualModuleToComoduleUnitIsoApp_inv_apply R C M m

theorem finiteCoalgebra_comoduleEquivDualModule_counitIso_hom_apply
    (V : ModuleCat.{w} (TauCeti.ConvolutionDual R C))
    (v : (comoduleToDualModuleFunctor.{u, v, w} R C).obj
      ((dualModuleToComoduleFunctor.{u, v, w} R C).obj V)) :
    ((finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C).counitIso.hom.app V) v = v :=
  dualModuleToComoduleCounitIsoApp_hom_apply R C V v

theorem finiteCoalgebra_comoduleEquivDualModule_counitIso_inv_apply
    (V : ModuleCat.{w} (TauCeti.ConvolutionDual R C)) (v : V) :
    ((finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C).counitIso.inv.app V) v = v :=
  dualModuleToComoduleCounitIsoApp_inv_apply R C V v

end FiniteEquivalence

section FiniteFreeEquivalence

variable (R : Type u) [CommRing R]
variable (C : Type v) [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [Module.Finite R C] [Module.Free R C]

/-- Specialization of `finiteCoalgebra_comoduleEquivDualModule` to a finite free coalgebra `C`. -/
noncomputable def finiteCoalgebraComoduleEquivDualModuleOfFree :
    TauCeti.ComoduleCat.{u, v, w} R C ≌ ModuleCat.{w} (TauCeti.ConvolutionDual R C) :=
  finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C

end FiniteFreeEquivalence

/-! ## Section 3: Biproduct and Forgetful Exactness Bridge -/

section Biproducts

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Explicit `CategoryTheory.Limits.BinaryBicone` structure on `TauCeti.ComoduleCat.prod M N`. -/
@[expose] def comoduleProdBinaryBicone (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    BinaryBicone M N where
  pt := TauCeti.ComoduleCat.prod R C M N
  fst := TauCeti.ComoduleCat.prodFst M N
  snd := TauCeti.ComoduleCat.prodSnd M N
  inl := TauCeti.ComoduleCat.prodInl M N
  inr := TauCeti.ComoduleCat.prodInr M N
  inl_fst := TauCeti.ComoduleCat.prodInl_fst M N
  inl_snd := TauCeti.ComoduleCat.prodInl_snd M N
  inr_fst := TauCeti.ComoduleCat.prodInr_fst M N
  inr_snd := TauCeti.ComoduleCat.prodInr_snd M N

@[simp] theorem comoduleProdBinaryBicone_pt (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdBinaryBicone M N).pt = TauCeti.ComoduleCat.prod R C M N := rfl

@[simp] theorem comoduleProdBinaryBicone_fst (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdBinaryBicone M N).fst = TauCeti.ComoduleCat.prodFst M N := rfl

@[simp] theorem comoduleProdBinaryBicone_snd (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdBinaryBicone M N).snd = TauCeti.ComoduleCat.prodSnd M N := rfl

@[simp] theorem comoduleProdBinaryBicone_inl (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdBinaryBicone M N).inl = TauCeti.ComoduleCat.prodInl M N := rfl

@[simp] theorem comoduleProdBinaryBicone_inr (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdBinaryBicone M N).inr = TauCeti.ComoduleCat.prodInr M N := rfl

/-- The binary bicone on `TauCeti.ComoduleCat.prod M N` is a bilimit. -/
def comoduleProdBinaryBiconeIsBilimit (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdBinaryBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (TauCeti.ComoduleCat.prod_fst_inl_add_snd_inr M N)

/-- The canonical split short complex `M ⟶ prod R C M N ⟶ N`. -/
def comoduleProdShortComplex (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    ShortComplex (TauCeti.ComoduleCat.{u, v, w} R C) :=
  ShortComplex.mk (TauCeti.ComoduleCat.prodInl M N) (TauCeti.ComoduleCat.prodSnd M N)
    (TauCeti.ComoduleCat.prodInl_snd M N)

/-- Explicit splitting of `comoduleProdShortComplex M N` via `prodFst` and `prodInr`. -/
def comoduleProdSplitting (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdShortComplex M N).Splitting where
  r := TauCeti.ComoduleCat.prodFst M N
  s := TauCeti.ComoduleCat.prodInr M N
  f_r := TauCeti.ComoduleCat.prodInl_fst M N
  s_g := TauCeti.ComoduleCat.prodInr_snd M N
  id := TauCeti.ComoduleCat.prod_fst_inl_add_snd_inr M N

/-- The short complex `0 → M → M × N → N → 0` is short exact in `ComoduleCat`. -/
theorem comoduleProd_shortExact (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (comoduleProdShortComplex M N).ShortExact :=
  (comoduleProdSplitting M N).shortExact

/-- The binary product of two finitely generated comodules is finitely generated. -/
theorem fgComodule_prod_mem_isFG (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    TauCeti.ComoduleCat.isFG R C (TauCeti.ComoduleCat.prod R C M.obj N.obj) := by
  change Module.Finite R (M × N); exact Module.Finite.prod

/-- The binary product of two objects in `TauCeti.FGComoduleCat`. -/
@[expose] def fgComoduleProd (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    TauCeti.FGComoduleCat.{u, v, w} R C :=
  ⟨TauCeti.ComoduleCat.prod R C M.obj N.obj, fgComodule_prod_mem_isFG M N⟩

@[simp] theorem fgComoduleProd_obj (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    (fgComoduleProd M N).obj = TauCeti.ComoduleCat.prod R C M.obj N.obj := rfl

theorem fgComoduleProd_incl (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    TauCeti.FGComoduleCat.incl.obj (fgComoduleProd M N) =
      TauCeti.ComoduleCat.prod R C
        (TauCeti.FGComoduleCat.incl.obj M) (TauCeti.FGComoduleCat.incl.obj N) := rfl

/-- First projection from `fgComoduleProd M N` in `TauCeti.FGComoduleCat`. -/
def fgComoduleProdFst (M N : TauCeti.FGComoduleCat.{u, v, w} R C) : fgComoduleProd M N ⟶ M :=
  ObjectProperty.homMk (TauCeti.ComoduleCat.prodFst M.obj N.obj)

/-- Second projection from `fgComoduleProd M N` in `TauCeti.FGComoduleCat`. -/
def fgComoduleProdSnd (M N : TauCeti.FGComoduleCat.{u, v, w} R C) : fgComoduleProd M N ⟶ N :=
  ObjectProperty.homMk (TauCeti.ComoduleCat.prodSnd M.obj N.obj)

/-- First inclusion into `fgComoduleProd M N` in `TauCeti.FGComoduleCat`. -/
def fgComoduleProdInl (M N : TauCeti.FGComoduleCat.{u, v, w} R C) : M ⟶ fgComoduleProd M N :=
  ObjectProperty.homMk (TauCeti.ComoduleCat.prodInl M.obj N.obj)

/-- Second inclusion into `fgComoduleProd M N` in `TauCeti.FGComoduleCat`. -/
def fgComoduleProdInr (M N : TauCeti.FGComoduleCat.{u, v, w} R C) : N ⟶ fgComoduleProd M N :=
  ObjectProperty.homMk (TauCeti.ComoduleCat.prodInr M.obj N.obj)

@[simp] theorem fgComoduleProdFst_hom (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    (fgComoduleProdFst M N).hom = TauCeti.ComoduleCat.prodFst M.obj N.obj := (rfl)

@[simp] theorem fgComoduleProdSnd_hom (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    (fgComoduleProdSnd M N).hom = TauCeti.ComoduleCat.prodSnd M.obj N.obj := (rfl)

@[simp] theorem fgComoduleProdInl_hom (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    (fgComoduleProdInl M N).hom = TauCeti.ComoduleCat.prodInl M.obj N.obj := (rfl)

@[simp] theorem fgComoduleProdInr_hom (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    (fgComoduleProdInr M N).hom = TauCeti.ComoduleCat.prodInr M.obj N.obj := (rfl)

theorem fgComoduleProd_incl_fst (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    TauCeti.FGComoduleCat.incl.map (fgComoduleProdFst M N) =
      TauCeti.ComoduleCat.prodFst M.obj N.obj := (rfl)

theorem fgComoduleProd_incl_snd (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    TauCeti.FGComoduleCat.incl.map (fgComoduleProdSnd M N) =
      TauCeti.ComoduleCat.prodSnd M.obj N.obj := (rfl)

theorem fgComoduleProd_incl_inl (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    TauCeti.FGComoduleCat.incl.map (fgComoduleProdInl M N) =
      TauCeti.ComoduleCat.prodInl M.obj N.obj := (rfl)

theorem fgComoduleProd_incl_inr (M N : TauCeti.FGComoduleCat.{u, v, w} R C) :
    TauCeti.FGComoduleCat.incl.map (fgComoduleProdInr M N) =
      TauCeti.ComoduleCat.prodInr M.obj N.obj := (rfl)

private theorem preservesBinaryBiproductsOfAdditive
    {C₁ : Type*} [Category C₁] [Preadditive C₁] {C₂ : Type*} [Category C₂] [Preadditive C₂]
    (F : C₁ ⥤ C₂) [F.Additive] : PreservesBinaryBiproducts F :=
  PreservesBinaryBiproducts.mk fun {X Y} ↦
    PreservesBinaryBiproduct.mk fun {b} hb ↦ by
      have htot : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
        apply hb.isLimit.hom_ext; rintro ⟨_ | _⟩
        · change (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ b.fst = 𝟙 b.pt ≫ b.fst
          simp [Preadditive.add_comp]
        · change (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ b.snd = 𝟙 b.pt ≫ b.snd
          simp [Preadditive.add_comp]
      refine ⟨isBinaryBilimitOfTotal _ ?_⟩
      change F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 (F.obj b.pt)
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, htot, F.map_id]

private noncomputable def mapProdBinaryBiconeIsBilimit
    {D : Type*} [Category D] [Preadditive D]
    (F : TauCeti.ComoduleCat.{u, v, w} R C ⥤ D) [F.Additive]
    (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    (F.mapBinaryBicone (comoduleProdBinaryBicone M N)).IsBilimit := by
  refine isBinaryBilimitOfTotal _ ?_
  change F.map (TauCeti.ComoduleCat.prodFst M N) ≫ F.map (TauCeti.ComoduleCat.prodInl M N) +
    F.map (TauCeti.ComoduleCat.prodSnd M N) ≫ F.map (TauCeti.ComoduleCat.prodInr M N) =
    𝟙 (F.obj (TauCeti.ComoduleCat.prod R C M N))
  rw [← F.map_comp, ← F.map_comp, ← F.map_add,
    TauCeti.ComoduleCat.prod_fst_inl_add_snd_inr, F.map_id]

/-- The forgetful functor `ComoduleCat R C ⥤ ModuleCat R` maps `comoduleProdBinaryBicone` to a
bilimit bicone in `ModuleCat R`. -/
noncomputable def forget₂ComoduleMapBinaryBiconeIsBilimit
    (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    ((forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).mapBinaryBicone
      (comoduleProdBinaryBicone M N)).IsBilimit :=
  mapProdBinaryBiconeIsBilimit _ M N

/-- The forgetful functor `ComoduleCat R C ⥤ ModuleCat R` preserves binary biproducts. -/
noncomputable scoped instance forget₂_comodule_preservesBinaryBiproducts :
    PreservesBinaryBiproducts (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)) :=
  preservesBinaryBiproductsOfAdditive _

theorem forget₂_comodule_prod_shortExact (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    ((comoduleProdShortComplex M N).map
      (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R))).ShortExact :=
  ((comoduleProdSplitting M N).map
    (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R))).shortExact

/-- `comoduleToDualModuleFunctor` maps `comoduleProdBinaryBicone` to a bilimit bicone. -/
noncomputable def comoduleToDualModuleMapBinaryBiconeIsBilimit
    (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    ((comoduleToDualModuleFunctor.{u, v, w} R C).mapBinaryBicone
      (comoduleProdBinaryBicone M N)).IsBilimit :=
  mapProdBinaryBiconeIsBilimit _ M N

noncomputable instance comoduleToDualModule_preservesBinaryBiproducts :
    PreservesBinaryBiproducts (comoduleToDualModuleFunctor.{u, v, w} R C) :=
  preservesBinaryBiproductsOfAdditive _

theorem comoduleToDualModule_prod_shortExact (M N : TauCeti.ComoduleCat.{u, v, w} R C) :
    ((comoduleProdShortComplex M N).map
      (comoduleToDualModuleFunctor.{u, v, w} R C)).ShortExact :=
  ((comoduleProdSplitting M N).map
    (comoduleToDualModuleFunctor.{u, v, w} R C)).shortExact

theorem forget₂_comodule_map_eq_zero_iff {M N : TauCeti.ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).map f = 0 ↔ f = 0 :=
  ⟨fun hf ↦ (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).map_injective
    (by simp [hf]), fun hf ↦ by simp [hf]⟩

/-- The forgetful functor `ComoduleCat R C ⥤ ModuleCat R` reflects monomorphisms. -/
scoped instance forget₂_comodule_reflectsMonomorphisms :
    (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).ReflectsMonomorphisms :=
  Functor.reflectsMonomorphisms_of_faithful _

/-- The forgetful functor `ComoduleCat R C ⥤ ModuleCat R` reflects epimorphisms. -/
scoped instance forget₂_comodule_reflectsEpimorphisms :
    (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).ReflectsEpimorphisms :=
  Functor.reflectsEpimorphisms_of_faithful _

/-- The forgetful functor `ComoduleCat R C ⥤ ModuleCat R` reflects isomorphisms. -/
scoped instance forget₂_comodule_reflectsIsomorphisms :
    (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    let F := forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)
    let eMod : M ≃ₗ[R] N := (asIso (F.map f)).toLinearEquiv
    have he : eMod.toLinearMap = f.toLinearMap := rfl
    let j : M ≅ N :=
      TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := C) eMod (by rw [he]; exact f.map_coact)
    exact ⟨⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩⟩

theorem comoduleToDualModule_map_eq_zero_iff {M N : TauCeti.ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    (comoduleToDualModuleFunctor.{u, v, w} R C).map f = 0 ↔ f = 0 :=
  ⟨fun hf ↦ (comoduleToDualModuleFunctor.{u, v, w} R C).map_injective (by simp [hf]),
    fun hf ↦ by simp [hf]⟩

instance comoduleToDualModule_reflectsMonomorphisms :
    (comoduleToDualModuleFunctor.{u, v, w} R C).ReflectsMonomorphisms :=
  Functor.reflectsMonomorphisms_of_faithful _

instance comoduleToDualModule_reflectsEpimorphisms :
    (comoduleToDualModuleFunctor.{u, v, w} R C).ReflectsEpimorphisms :=
  Functor.reflectsEpimorphisms_of_faithful _

instance comoduleToDualModule_reflectsIsomorphisms :
    (comoduleToDualModuleFunctor.{u, v, w} R C).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    let eDual := (asIso ((comoduleToDualModuleFunctor.{u, v, w} R C).map f)).toLinearEquiv
    let eR : M ≃ₗ[R] N :=
      { toFun := fun m ↦ eDual m, invFun := fun n ↦ eDual.symm n
        left_inv := eDual.left_inv, right_inv := eDual.right_inv
        map_add' := eDual.map_add, map_smul' := fun r m ↦ f.toLinearMap.map_smul r m }
    have heR : eR.toLinearMap = f.toLinearMap := rfl
    let j : M ≅ N :=
      TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := C) eR (by rw [heR]; exact f.map_coact)
    exact ⟨⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩⟩

/-- For a flat coalgebra `C`, `Subcomodule.ker` realizes the categorical kernel in `ModuleCat R`
compatibly with `forget₂`. -/
noncomputable def forget₂ComoduleKernelIso [Module.Flat R C]
    {M N : TauCeti.ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).obj
        (TauCeti.ComoduleCat.of R C f.ker) ≅
      kernel ((forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).map f) :=
  ((forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).mapIso
    (TauCeti.ComoduleCat.kernelIsoKer f).symm) ≪≫
    (PreservesKernel.iso
      (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)) f)

@[simp]
theorem forget₂_comodule_kernelIso_hom_ι [Module.Flat R C]
    {M N : TauCeti.ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    (forget₂ComoduleKernelIso f).hom ≫
        kernel.ι ((forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).map f) =
      (forget₂ (TauCeti.ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).map
        (TauCeti.ComoduleCat.ofHom R C (TauCeti.Subcomodule.subtype f.ker)) := by
  simp only [forget₂ComoduleKernelIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [PreservesKernel.iso_hom, kernelComparison_comp_ι, ← Functor.map_comp,
    TauCeti.ComoduleCat.kernelIsoKer_inv_kernel_ι]

end Biproducts

/-! ## Section 4: Fundamental Finiteness Lemma for Cyclic Subcomodules and Matrix Coefficients -/

section Finiteness

section CyclicSubcomodule

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C] [Module.Projective R C]
variable {M : Type w} [AddCommGroup M] [Module R M] [TauCeti.Comodule R C M]
variable {N : Type x} [AddCommGroup N] [Module R N] [TauCeti.Comodule R C N]

/-- The cyclic subcomodule generated by `m : M`, as the smallest subcomodule containing `m`. -/
noncomputable def cyclicSubcomodule (m : M) : TauCeti.Subcomodule R C M :=
  let _ := TauCeti.Comodule.convolutionModule (R := R) (C := C) (M := M)
  TauCeti.Subcomodule.convolutionSubmoduleOrderIso.symm
    (Submodule.span (WithConv (C →ₗ[R] R)) {m})

@[simp]
theorem cyclicSubcomodule_self_mem (m : M) : m ∈ cyclicSubcomodule (R := R) (C := C) m := by
  let := TauCeti.Comodule.convolutionModule (R := R) (C := C) (M := M)
  rw [cyclicSubcomodule, ← TauCeti.Subcomodule.mem_toConvolutionSubmodule,
    ← TauCeti.Subcomodule.convolutionSubmoduleOrderIso_apply, OrderIso.apply_symm_apply]
  exact Submodule.subset_span (Set.mem_singleton m)

@[simp]
theorem cyclicSubcomodule_le_iff {m : M} {S : TauCeti.Subcomodule R C M} :
    cyclicSubcomodule (R := R) (C := C) m ≤ S ↔ m ∈ S := by
  let := TauCeti.Comodule.convolutionModule (R := R) (C := C) (M := M)
  rw [cyclicSubcomodule, OrderIso.symm_apply_le,
    TauCeti.Subcomodule.convolutionSubmoduleOrderIso_apply,
    Submodule.span_singleton_le_iff_mem, TauCeti.Subcomodule.mem_toConvolutionSubmodule]

theorem cyclicSubcomodule_mono_of_mem {m n : M}
    (h : n ∈ cyclicSubcomodule (R := R) (C := C) m) :
    cyclicSubcomodule (R := R) (C := C) n ≤ cyclicSubcomodule (R := R) (C := C) m :=
  (cyclicSubcomodule_le_iff (R := R) (C := C)).2 h

@[simp]
theorem cyclicSubcomodule_map (f : TauCeti.Comodule.Hom R C M N) (m : M) :
    (cyclicSubcomodule (R := R) (C := C) m).map f = cyclicSubcomodule (R := R) (C := C) (f m) := by
  apply TauCeti.Subcomodule.ext; intro y
  let := TauCeti.Comodule.convolutionModule (R := R) (C := C) (M := M)
  let := TauCeti.Comodule.convolutionModule (R := R) (C := C) (M := N)
  rw [TauCeti.Subcomodule.mem_map, cyclicSubcomodule, cyclicSubcomodule]
  simp_rw [← TauCeti.Subcomodule.mem_toConvolutionSubmodule,
    ← TauCeti.Subcomodule.convolutionSubmoduleOrderIso_apply, OrderIso.apply_symm_apply,
    ← TauCeti.Comodule.Hom.toConvolutionLinearMap_apply]
  rw [← Set.image_singleton (f := f.toConvolutionLinearMap), ← Submodule.map_span,
    Submodule.mem_map]

/-- Over a Noetherian ring `R` with `C` projective, every cyclic subcomodule is
finitely generated. -/
theorem cyclicSubcomodule_toSubmodule_finite [IsNoetherianRing R] (m : M) :
    Module.Finite R (cyclicSubcomodule (R := R) (C := C) m).toSubmodule := by
  obtain ⟨S, hSfin, hmS⟩ :=
    TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := R) (C := C) (M := M) m
  have hle : (cyclicSubcomodule (R := R) (C := C) m).toSubmodule ≤ S.toSubmodule :=
    TauCeti.Subcomodule.toSubmodule_le_toSubmodule.mpr
      ((cyclicSubcomodule_le_iff (R := R) (C := C)).2 hmS)
  have : IsNoetherian R S.toSubmodule :=
    isNoetherian_of_fg_of_noetherian S.toSubmodule (Module.Finite.iff_fg.mp hSfin)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem cyclicSubcomodule_finite [IsNoetherianRing R] (m : M) :
    Module.Finite R (cyclicSubcomodule (R := R) (C := C) m) :=
  cyclicSubcomodule_toSubmodule_finite (R := R) (C := C) m

end CyclicSubcomodule

section CyclicSubcomoduleField

variable {k : Type u} [Field k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {M : Type w} [AddCommGroup M] [Module k M] [TauCeti.Comodule k C M]

/-- Over a field `k`, every cyclic subcomodule is finite-dimensional. -/
theorem cyclicSubcomodule_finiteDimensional (m : M) :
    FiniteDimensional k (cyclicSubcomodule (R := k) (C := C) m) :=
  cyclicSubcomodule_finite (R := k) (C := C) m

end CyclicSubcomoduleField

section MatrixCoefficientFiniteness

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]

/-- For a finite free right `C`-comodule `M`, the matrix-coefficient subcoalgebra has a finitely
generated underlying `R`-submodule. -/
theorem matrixCoefficient_subcoalgebra_fg [Module.Free R M] [Module.Finite R M] :
    (TauCeti.Comodule.matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M)).toSubmodule.FG :=
  Module.Finite.iff_fg.mp inferInstance

theorem matrixCoefficient_subcoalgebra_finite [Module.Free R M] [Module.Finite R M] :
    Module.Finite R
      (TauCeti.Comodule.matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M)).toSubmodule :=
  inferInstance

/-- Given a finite basis `b` of `M`, the matrix-coefficient subcoalgebra is spanned by the
`n^2` matrix coefficients `c(b.coord i, b j)`. -/
theorem matrixCoefficient_subcoalgebra_eq_span_basis {ι : Type*} [Finite ι]
    [Module.Free R M] [Module.Finite R M] (b : Module.Basis ι R M) :
    (TauCeti.Comodule.matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M)).toSubmodule =
      Submodule.span R (Set.range fun p : ι × ι ↦
        TauCeti.Comodule.matrixCoefficient (R := R) (C := C) (b.coord p.1) (b p.2)) := by
  have := Fintype.ofFinite ι; classical
  rw [TauCeti.Comodule.matrixCoefficientSubcoalgebra_toSubmodule]
  apply le_antisymm
  · apply TauCeti.Comodule.matrixCoefficientSubmodule_le; intro φ m
    have hφ : φ = ∑ i, φ (b i) • b.coord i := by
      ext x
      conv_lhs => rw [← b.sum_repr x]
      simp
    have hm : m = ∑ j, b.coord j m • b j := (b.sum_repr m).symm
    have hcoeff : TauCeti.Comodule.matrixCoefficient (R := R) (C := C) φ m =
        TauCeti.Comodule.matrixCoefficient (R := R) (C := C)
          (∑ i, φ (b i) • b.coord i) (∑ j, b.coord j m • b j) := by rw [← hφ, ← hm]
    rw [hcoeff, ← TauCeti.Comodule.matrixCoefficientBilinear_apply_apply, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      TauCeti.Comodule.matrixCoefficientBilinear_apply_apply, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(j, i), rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
    exact TauCeti.Comodule.matrixCoefficient_mem_submodule (R := R) (C := C) (b.coord i) (b j)

/-- Over a field `k`, the dimension of the matrix-coefficient subcoalgebra of a finite-dimensional
right `C`-comodule `M` is at most `(Module.finrank k M) ^ 2`. -/
theorem finrank_matrixCoefficientSubcoalgebra_le {k : Type u} {C : Type v} {M : Type w}
    [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup M] [Module k M] [TauCeti.Comodule k C M] [FiniteDimensional k M] :
    Module.finrank k
        (TauCeti.Comodule.matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toSubmodule ≤
      Module.finrank k M ^ 2 := by
  rw [TauCeti.Comodule.matrixCoefficientSubcoalgebra_toSubmodule,
    ← TauCeti.Comodule.range_matrixCoefficientTensor]
  calc
    Module.finrank k
        (LinearMap.range (TauCeti.Comodule.matrixCoefficientTensor (R := k) (C := C) (M := M)))
      ≤ Module.finrank k (Module.Dual k M ⊗[k] M) := LinearMap.finrank_range_le _
    _ = Module.finrank k (Module.Dual k M) * Module.finrank k M := Module.finrank_tensorProduct
    _ = Module.finrank k M * Module.finrank k M := by rw [Subspace.dual_finrank_eq]
    _ = Module.finrank k M ^ 2 := (sq (Module.finrank k M)).symm

end MatrixCoefficientFiniteness

end Finiteness

/-! ## Section 5: Convolution Dual Evaluation Pairing Identities and Witnesses -/

section EvaluationPairing

open scoped _root_.Coalgebra

/-- The canonical `k`-bilinear evaluation pairing between `TauCeti.ConvolutionDual k H` and `H`. -/
def convolutionDualEvalPairing (k : Type u) (H : Type v) [CommSemiring k]
    [AddCommMonoid H] [Module k H] : TauCeti.ConvolutionDual k H →ₗ[k] H →ₗ[k] k :=
  (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap

@[simp] theorem convolutionDualEvalPairing_apply {k : Type u} {H : Type v} [CommSemiring k]
    [AddCommMonoid H] [Module k H] (φ : TauCeti.ConvolutionDual k H) (h : H) :
    convolutionDualEvalPairing k H φ h = φ.ofConv h := (rfl)

@[simp] theorem convolutionDualEvalPairing_one {k : Type u} {H : Type v} [CommSemiring k]
    [AddCommMonoid H] [Module k H] [Coalgebra k H] :
    convolutionDualEvalPairing k H (1 : TauCeti.ConvolutionDual k H) =
      Coalgebra.counit (R := k) (A := H) := by ext h; simp

/-- Pairing a convolution product `φ * ψ` with `h : H` equals multiplying the tensor-product map
`(φ ⊗ ψ)(Δ h)` in `k`. -/
theorem convolutionDual_evaluationPairing_multiplicative
    {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    (φ ψ : TauCeti.ConvolutionDual k H) (h : H) :
    convolutionDualEvalPairing k H (φ * ψ) h =
      LinearMap.mul' k k (_root_.TensorProduct.map φ.ofConv ψ.ofConv (Coalgebra.comul h)) :=
  @LinearMap.convMul_apply k k H _ _ _ _ _ _ _ _ φ ψ h

/-- Sweedler representation formula for pairing a convolution product `φ * ψ` with `h : H`. -/
theorem convolutionDual_evaluationPairing_mul_eq_sum
    {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    (φ ψ : TauCeti.ConvolutionDual k H) (h : H) {ι : Type*} (r : Coalgebra.Repr k h ι) :
    convolutionDualEvalPairing k H (φ * ψ) h =
      ∑ i ∈ r.index, φ.ofConv (r.left i) * ψ.ofConv (r.right i) := by
  rw [convolutionDualEvalPairing_apply]
  simpa only [← r.eq] using (@Coalgebra.Repr.convMul_apply k k H ι _ _ _ _ _ _ _ _ h r φ ψ)

/-- On a group-like element `g : H`, the evaluation pairing is multiplicative. -/
theorem convolutionDual_evaluationPairing_mul_of_isGroupLikeElem
    {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    {g : H} (hg : IsGroupLikeElem k g) (φ ψ : TauCeti.ConvolutionDual k H) :
    convolutionDualEvalPairing k H (φ * ψ) g =
      convolutionDualEvalPairing k H φ g * convolutionDualEvalPairing k H ψ g := by
  rw [convolutionDual_evaluationPairing_multiplicative, hg.comul_eq_tmul_self,
    _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]; rfl

/-- Evaluation at a group-like element `g : H` defines a `k`-algebra homomorphism to `k`. -/
def convolutionDualEvalAlgHomOfIsGroupLikeElem
    {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    {g : H} (hg : IsGroupLikeElem k g) : TauCeti.ConvolutionDual k H →ₐ[k] k where
  toFun φ := convolutionDualEvalPairing k H φ g
  map_one' := by simp [hg.counit_eq_one]
  map_mul' φ ψ := convolutionDual_evaluationPairing_mul_of_isGroupLikeElem hg φ ψ
  map_zero' := by simp
  map_add' φ ψ := by simp
  commutes' r := by simp [hg.counit_eq_one]

@[simp] theorem convolutionDualEvalAlgHom_of_isGroupLikeElem_apply
    {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    {g : H} (hg : IsGroupLikeElem k g) (φ : TauCeti.ConvolutionDual k H) :
    convolutionDualEvalAlgHomOfIsGroupLikeElem hg φ = convolutionDualEvalPairing k H φ g := (rfl)

/-- Evaluation at a bundled `GroupLike k H` element as a `k`-algebra homomorphism. -/
def convolutionDualEvalAlgHom
    {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    (g : GroupLike k H) : TauCeti.ConvolutionDual k H →ₐ[k] k :=
  convolutionDualEvalAlgHomOfIsGroupLikeElem g.isGroupLikeElem_val

/-- For a finite projective bialgebra `H`, pairing `Coalgebra.comul φ` via `dualDistribEquiv`
evaluates `φ` on `x * y`. -/
theorem convolutionDual_dualDistribEquiv_comul_tmul
    {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Bialgebra k H]
    [Module.Finite k H] [Module.Projective k H] (φ : TauCeti.ConvolutionDual k H) (x y : H) :
    TauCeti.ConvolutionDual.dualDistribEquiv k H (Coalgebra.comul φ) (x ⊗ₜ[k] y) =
      convolutionDualEvalPairing k H φ (x * y) :=
  TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply k H φ x y

/-- For a finite projective bialgebra `H`, the counit on `TauCeti.ConvolutionDual k H` pairs with
the multiplicative unit `1 : H`. -/
theorem convolutionDual_counit_eq_evalPairing_one
    {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Bialgebra k H]
    [Module.Finite k H] [Module.Projective k H] (φ : TauCeti.ConvolutionDual k H) :
    Coalgebra.counit (R := k) φ = convolutionDualEvalPairing k H φ 1 :=
  TauCeti.ConvolutionDual.counit_apply k H φ

/-- Pairing `φ` with a comodule matrix coefficient `matrixCoefficient α m` evaluates `α` on
`dualModuleAction_of_comodule φ m`. -/
theorem convolutionDual_evaluationPairing_matrixCoefficient
    {k : Type u} {H : Type v} {M : Type w} [CommSemiring k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M] [TauCeti.Comodule k H M]
    (φ : TauCeti.ConvolutionDual k H) (α : Module.Dual k M) (m : M) :
    convolutionDualEvalPairing k H φ (TauCeti.Comodule.matrixCoefficient (R := k) (C := H) α m) =
      α (dualModuleAction_of_comodule (R := k) (C := H) (M := M) φ m) := by
  rw [convolutionDualEvalPairing_apply, LinearMap.apply_matrixCoefficient,
    dualModuleAction_of_comodule_apply, TauCeti.Comodule.coactComponent_apply]

/-- Pairing `φ * ψ` with `matrixCoefficient α m` computes the iterated convolution action
`α (dualModuleAction_of_comodule φ (dualModuleAction_of_comodule ψ m))`. -/
theorem convolutionDual_evaluationPairing_mul_matrixCoefficient
    {k : Type u} {H : Type v} {M : Type w} [CommSemiring k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M] [TauCeti.Comodule k H M]
    (φ ψ : TauCeti.ConvolutionDual k H) (α : Module.Dual k M) (m : M) :
    convolutionDualEvalPairing k H (φ * ψ)
        (TauCeti.Comodule.matrixCoefficient (R := k) (C := H) α m) =
      α (dualModuleAction_of_comodule (R := k) (C := H) (M := M) φ
        (dualModuleAction_of_comodule (R := k) (C := H) (M := M) ψ m)) := by
  rw [convolutionDual_evaluationPairing_matrixCoefficient, dualModuleAction_of_comodule_mul]

end EvaluationPairing

/-! ## Section 6: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: on `ℚ × ℚ` equipped with the direct-sum comodule structure over
the regular coalgebra `ℚ`, the first projection is a dual-module linear map. -/
theorem isDualModuleLinearMap_witness_pos :
    let _ : TauCeti.Comodule ℚ ℚ (ℚ × ℚ) :=
      TauCeti.Comodule.Prod (R := ℚ) (C := ℚ) (M := ℚ) (N := ℚ)
    IsDualModuleLinearMap (R := ℚ) (C := ℚ) (LinearMap.fst ℚ ℚ ℚ) :=
  let _ : TauCeti.Comodule ℚ ℚ (ℚ × ℚ) :=
    TauCeti.Comodule.Prod (R := ℚ) (C := ℚ) (M := ℚ) (N := ℚ)
  comoduleHom_isDualModuleLinearMap
    (TauCeti.Comodule.prodFst (R := ℚ) (C := ℚ) (M := ℚ) (N := ℚ))

/-- Negative non-vacuity witness: on the regular comodule `ℚ × ℚ` over the product coalgebra
`ℚ × ℚ`, the coordinate-swap `ℚ`-linear map is not dual-module linear. -/
theorem isDualModuleLinearMap_witness_neg :
    let _ : TauCeti.Comodule ℚ (ℚ × ℚ) (ℚ × ℚ) := TauCeti.Comodule.instSelf ℚ (ℚ × ℚ)
    ∃ f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ), ¬ IsDualModuleLinearMap (R := ℚ) (C := ℚ × ℚ) f := by
  let : TauCeti.Comodule ℚ (ℚ × ℚ) (ℚ × ℚ) := TauCeti.Comodule.instSelf ℚ (ℚ × ℚ)
  let swap : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p ↦ (p.2, p.1), map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun r p ↦ by ext <;> simp }
  refine ⟨swap, fun h ↦ ?_⟩
  let φ : TauCeti.ConvolutionDual ℚ (ℚ × ℚ) := WithConv.toConv (LinearMap.fst ℚ ℚ ℚ)
  have heq := congrArg Prod.snd (h φ (1, 0))
  have hc1 : Coalgebra.comul (R := ℚ) ((1 : ℚ), (0 : ℚ)) =
      ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) := by simp [Prod.comul_apply]
  have hc2 : Coalgebra.comul (R := ℚ) ((0 : ℚ), (1 : ℚ)) =
      ((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) := by simp [Prod.comul_apply]
  have hL : (swap (dualModuleAction_of_comodule (R := ℚ) (C := ℚ × ℚ) φ (1, 0))).2 = 1 := by
    rw [dualModuleAction_of_comodule_apply, TauCeti.Comodule.instSelf_coact, hc1]; simp [swap, φ]
  have hR : (dualModuleAction_of_comodule (R := ℚ) (C := ℚ × ℚ) φ (swap (1, 0))).2 = 0 := by
    have hswap : swap ((1 : ℚ), (0 : ℚ)) = ((0 : ℚ), (1 : ℚ)) := rfl
    rw [hswap, dualModuleAction_of_comodule_apply, TauCeti.Comodule.instSelf_coact, hc2]; simp [φ]
  rw [hL, hR] at heq; exact one_ne_zero heq

/-- Non-vacuity witness for `finiteCoalgebra_comoduleEquivDualModule` and finiteness over `ℚ`. -/
theorem finiteCoalgebra_witness_equivalence :
    Nonempty (TauCeti.ComoduleCat.{0, 0, 0} ℚ ℚ ≌ ModuleCat.{0} (TauCeti.ConvolutionDual ℚ ℚ)) ∧
      Module.finrank ℚ (cyclicSubcomodule (R := ℚ) (C := ℚ) (1 : ℚ)) = 1 ∧
      (let _ : TauCeti.Comodule ℚ ℚ (ℚ × ℚ) :=
         TauCeti.Comodule.Prod (R := ℚ) (C := ℚ) (M := ℚ) (N := ℚ)
       Module.finrank ℚ
         (TauCeti.Comodule.matrixCoefficientSubcoalgebra (R := ℚ) (C := ℚ) (M :=
           ℚ × ℚ)).toSubmodule ≤ 4) := by
  refine ⟨⟨finiteCoalgebra_comoduleEquivDualModule.{0, 0, 0} ℚ ℚ⟩, ?_, ?_⟩
  · have htop : cyclicSubcomodule (R := ℚ) (C := ℚ) (1 : ℚ) = ⊤ := by
      refine le_antisymm le_top fun q _ ↦ ?_
      have hmem : (1 : ℚ) ∈ cyclicSubcomodule (R := ℚ) (C := ℚ) (1 : ℚ) :=
        cyclicSubcomodule_self_mem (R := ℚ) (C := ℚ) (1 : ℚ)
      simpa using (cyclicSubcomodule (R := ℚ) (C := ℚ) (1 : ℚ)).toSubmodule.smul_mem q hmem
    rw [htop]
    exact (Submodule.topEquiv (R := ℚ) (M := ℚ)).finrank_eq.trans (Module.finrank_self ℚ)
  · let : TauCeti.Comodule ℚ ℚ (ℚ × ℚ) :=
      TauCeti.Comodule.Prod (R := ℚ) (C := ℚ) (M := ℚ) (N := ℚ)
    have hle : Module.finrank ℚ
        (TauCeti.Comodule.matrixCoefficientSubcoalgebra (R := ℚ) (C := ℚ) (M :=
          ℚ × ℚ)).toSubmodule ≤ Module.finrank ℚ (ℚ × ℚ) ^ 2 :=
      finrank_matrixCoefficientSubcoalgebra_le (k := ℚ) (C := ℚ) (M := ℚ × ℚ)
    have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by rw [Module.finrank_prod]; norm_num
    rw [hdim] at hle; norm_num at hle; exact hle

/-- Non-vacuity witness for the evaluation pairing on `TauCeti.ConvolutionDual ℚ ℚ`. -/
theorem convolutionDual_witness_groupLike :
    (convolutionDualEvalAlgHomOfIsGroupLikeElem (1 : GroupLike ℚ ℚ).isGroupLikeElem_val 1 = 1) ∧
      ¬ IsGroupLikeElem ℚ (0 : ℚ) := by
  refine ⟨map_one _, fun h0 ↦ ?_⟩
  have hc := h0.counit_eq_one; simp at hc

end Witnesses

end Algebra.ComoduleDualInterop
