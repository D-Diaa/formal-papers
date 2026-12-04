/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Extension.Adjunction
public import TauCeti.Algebra.Homology.DG.Module.Right.Yoneda
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic

import Mathlib.CategoryTheory.Adjunction.Unique
import TauCeti.Algebra.Homology.DG.Module.Right.DegreeZero

/-!
# Regular, Trivial, Constant, and Pushforward DG Local Systems

For a pointed space `(B, b)` and commutative ring `R`, `TauCeti.DGLocalSystem B b R` is the category
of internally `ℤ`-graded right differential graded modules over `C_*(Ω_b B; R)`. Building on the
loop-algebra, scalar-change, Yoneda, and classical degree-zero foundations in `TauCeti`, this module
develops three foundational constructions on `DGLocalSystem B b R`:

1. **Regular system and Yoneda**: the free rank-one system `regular B b R` on `C_*(Ω_b B; R)` and
   its `R`-linear Yoneda bijection `regularHomLinearEquiv` with degree-zero cycles `Z^0(𝓕)`.
2. **Trivial, coinvariant, and constant systems**: scalar restriction `trivialFunctor` and balanced
   tensor coinvariants `fiberCoinvariantsFunctor` along `ε_b : C_*(Ω_b B; R) → R`
   (`fiberCoinvariantsAdj`), the constant system functor `constantFunctor` via the fully faithful
   embedding `baseDegreeZeroFunctor`, compatibility `constantFunctorIsoClassical` with classical
   constant local systems, and pullback stability (`pullbackTrivialIso`, `pullbackConstantIso`).
3. **Based pushforward**: left-adjoint scalar extension `pushforward` along `C_*(Ω f)`
   (`pushforwardPullbackAdj`) with identity and composition coherences (`pushforwardId`,
   `pushforwardComp`).

## Main declarations

* `PaperLib.DGLocalSystem.regular`, `PaperLib.DGLocalSystem.regularHomLinearEquiv`
* `PaperLib.DGLocalSystem.trivialFunctor`, `PaperLib.DGLocalSystem.fiberCoinvariantsFunctor`,
  `PaperLib.DGLocalSystem.fiberCoinvariantsAdj`, `PaperLib.DGLocalSystem.baseDegreeZeroFunctor`,
  `PaperLib.DGLocalSystem.fullyFaithfulBaseDegreeZeroFunctor`,
  `PaperLib.DGLocalSystem.constantFunctor`, `PaperLib.DGLocalSystem.constantFunctorEquiv`,
  `PaperLib.DGLocalSystem.isConcentratedInDegreeZero_constantFunctor_obj`,
  `PaperLib.DGLocalSystem.constantFunctorObjIsoClassical`,
  `PaperLib.DGLocalSystem.constantFunctorIsoClassical`,
  `PaperLib.DGLocalSystem.pullbackTrivialIso`, `PaperLib.DGLocalSystem.pullbackConstantIso`
* `PaperLib.DGLocalSystem.pushforward`, `PaperLib.DGLocalSystem.pushforwardPullbackAdj`,
  `PaperLib.DGLocalSystem.pushforwardId`, `PaperLib.DGLocalSystem.pushforwardComp`

## References

* J. F. Adams, *On the cobar construction*, Proc. Natl. Acad. Sci. U.S.A. **42** (1956),
  doi:10.1073/pnas.42.7.409.
* N. E. Steenrod, *Homology with local coefficients*, Ann. of Math. (1943),
  doi:10.2307/1969099.
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer (1978),
  doi:10.1007/978-1-4612-6318-0.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Springer (2001),
  doi:10.1007/978-1-4613-0105-9.
* J. Block and A. M. Smith, *The higher Riemann–Hilbert correspondence*, Adv. Math. (2014),
  doi:10.1016/j.aim.2013.11.001.
* M. Rivera and M. Zeinalian, *Cubical rigidification, the cobar construction and the based loop
  space*, Algebr. Geom. Topol. (2018), doi:10.2140/agt.2018.18.3789.
-/

public section

noncomputable section

namespace PaperLib.DGLocalSystem

open CategoryTheory MulOpposite
open TauCeti TauCeti.DGLocalSystem
open scoped DirectSum Topology

/-! ### 1. Regular DG local system and Yoneda identification -/

section Regular
universe uB uR
variable (B : Type uB) [TopologicalSpace B] (b : B) (R : Type uR) [CommRing R]

/-- Local graded-action instance for the regular DG local system section. -/
private local instance instGradedSMulRegular (𝓕 : DGLocalSystem.{max uB uR} B b R) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition
      (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece 𝓕.grading := 𝓕.gradedSMul

/-- The **regular differential graded local system** `C_*(Ω_b B; R)` on `(B, b)`: the free rank-one
right differential graded module over the Moore loop chain algebra. -/
@[expose]
def regular : DGLocalSystem.{max uB uR} B b R :=
  DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule

/-- Unfolding equation for `regular`. -/
theorem regular_def :
    regular B b R = DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule := (rfl)

/-- The underlying carrier of `regular B b R` is `loopChainAlgebra B b R`. -/
@[simp, grind =] theorem regular_carrier : (regular B b R).carrier = loopChainAlgebra B b R := (rfl)

/-- The internal grading of `regular B b R` is `cubicalChainGrading (MooreLoopSpace B b) R`. -/
@[simp, grind =] theorem regular_grading :
    (regular B b R).grading = cubicalChainGrading (MooreLoopSpace B b) R := (rfl)

/-- The differential of `regular B b R` is `cubicalChainDifferential (MooreLoopSpace B b) R`. -/
@[simp, grind =] theorem regular_differential :
    (regular B b R).differential = cubicalChainDifferential (MooreLoopSpace B b) R := (rfl)

variable {B b R} in
/-- **Differential graded Yoneda isomorphism** for the regular DG local system: evaluation at `1`
identifies morphisms `regular B b R ⟶ 𝓕` `R`-linearly with the degree-zero cycles `Z^0(𝓕)`. -/
def regularHomLinearEquiv (𝓕 : DGLocalSystem.{max uB uR} B b R) :
    (regular B b R ⟶ 𝓕) ≃ₗ[R] 𝓕.isDGRightModule.cyclesDeg 0 :=
  dgYonedaHomEquiv 𝓕.isDGRightModule

variable {B b R} in
/-- Unfolding equation for `regularHomLinearEquiv`. -/
theorem regularHomLinearEquiv_def (𝓕 : DGLocalSystem.{max uB uR} B b R) :
    regularHomLinearEquiv 𝓕 = dgYonedaHomEquiv 𝓕.isDGRightModule := (rfl)

variable {B b R} in
/-- Evaluating `regularHomLinearEquiv 𝓕` on `φ` yields `φ 1` in `𝓕`. -/
@[simp, grind =] theorem regularHomLinearEquiv_apply (𝓕 : DGLocalSystem.{max uB uR} B b R)
    (φ : regular B b R ⟶ 𝓕) :
    ((regularHomLinearEquiv 𝓕 φ : 𝓕.isDGRightModule.cycles) : 𝓕) =
      φ (1 : loopChainAlgebra B b R) :=
  dgYonedaHomEquiv_apply 𝓕.isDGRightModule φ

variable {B b R} in
/-- The inverse of `regularHomLinearEquiv 𝓕` sends a degree-zero cycle `z` to right multiplication
`a ↦ op a • z`. -/
@[simp, grind =] theorem regularHomLinearEquiv_symm_apply (𝓕 : DGLocalSystem.{max uB uR} B b R)
    (z : 𝓕.isDGRightModule.cyclesDeg 0) (a : loopChainAlgebra B b R) :
    (regularHomLinearEquiv 𝓕).symm z a = op a • ((z : 𝓕.isDGRightModule.cycles) : 𝓕) :=
  dgYonedaHomEquiv_symm_apply 𝓕.isDGRightModule z a

end Regular

/-! ### 2. Trivial, fibre-coinvariant, and constant DG local systems -/

section TrivialAndConstant
universe uB uB' uR uM
variable (B : Type uB) [TopologicalSpace B] (b : B) (R : Type uR) [CommRing R]

/-- The **trivial differential graded local system functor** `ε_b^*`: restriction of scalars along
the loop-chain augmentation `ε_b : C_*(Ω_b B; R) → R`, equipping a differential graded `R`-module
with the augmentation loop action. -/
def trivialFunctor :
    DGRightModuleCat.{uR, uR, uM} (isDGAlgebra_trivialGrading R) ⥤ DGLocalSystem.{uM} B b R :=
  DGRightModuleCat.restrictScalars (loopChainAugmentation B b R)

/-- Unfolding equation for `trivialFunctor`. -/
theorem trivialFunctor_def :
    trivialFunctor.{uB, uR, uM} B b R =
      DGRightModuleCat.restrictScalars (loopChainAugmentation B b R) := (rfl)

/-- The **augmentation fibre-coinvariants functor** `(-) ⊗_{C_*(Ω_b B; R)} R`: balanced tensor
extension of scalars along the loop-chain augmentation `ε_b`. -/
def fiberCoinvariantsFunctor :
    DGLocalSystem.{max uR uM} B b R ⥤
      DGRightModuleCat.{uR, uR, max uR uM} (isDGAlgebra_trivialGrading R) :=
  DGRightModuleCat.extendScalars (loopChainAugmentation B b R)

/-- Unfolding equation for `fiberCoinvariantsFunctor`. -/
theorem fiberCoinvariantsFunctor_def :
    fiberCoinvariantsFunctor.{uB, uR, uM} B b R =
      DGRightModuleCat.extendScalars (loopChainAugmentation B b R) := (rfl)

/-- **Fibre-coinvariants adjunction**: balanced tensor coinvariants along `ε_b` are left adjoint to
`trivialFunctor`. -/
def fiberCoinvariantsAdj :
    fiberCoinvariantsFunctor.{uB, uR, uM} B b R ⊣ trivialFunctor.{uB, uR, max uR uM} B b R :=
  DGRightModuleCat.extendRestrictScalarsAdj (loopChainAugmentation B b R)

private def ringHomFromOp : Rᵐᵒᵖ →+* R :=
  (RingHom.id R).fromOpposite fun x y ↦ Commute.all x y

/-- Full embedding placing an ordinary `R`-module in cohomological degree `0` with zero
differential over the trivially graded base ring `R`. -/
def baseDegreeZeroFunctor :
    ModuleCat.{uM} R ⥤ DGRightModuleCat.{uR, uR, uM} (isDGAlgebra_trivialGrading R) :=
  ModuleCat.restrictScalars (ringHomFromOp R) ⋙ DGRightModuleCat.degreeZero R R

private def restrictFromOpLinearEquiv (M : ModuleCat.{uM} R) :
    (ModuleCat.restrictScalars (ringHomFromOp R)).obj M ≃ₗ[R] M :=
  { AddEquiv.refl M with
    map_smul' := fun r m ↦
      (RingHom.id_apply r).symm ▸ ModuleCat.restrictScalars.smul_def (ringHomFromOp R) (op r) m }

/-- `baseDegreeZeroFunctor` is fully faithful: every degree-zero DG `R`-module morphism between
ordinary `R`-modules placed in degree `0` comes from a unique `R`-linear map. -/
def fullyFaithfulBaseDegreeZeroFunctor : (baseDegreeZeroFunctor.{uR, uM} R).FullyFaithful where
  preimage {M N} f := ModuleCat.ofHom
    ((restrictFromOpLinearEquiv R N).toLinearMap.comp
      ((f.toLinearMap.restrictScalars R).comp (restrictFromOpLinearEquiv R M).symm.toLinearMap))
  map_preimage _ := DGRightModuleCat.hom_ext fun _ ↦ rfl
  preimage_map _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- `baseDegreeZeroFunctor` is a full functor. -/
instance instFullBaseDegreeZeroFunctor : (baseDegreeZeroFunctor.{uR, uM} R).Full :=
  (fullyFaithfulBaseDegreeZeroFunctor R).full

/-- `baseDegreeZeroFunctor` is a faithful functor. -/
instance instFaithfulBaseDegreeZeroFunctor : (baseDegreeZeroFunctor.{uR, uM} R).Faithful :=
  (fullyFaithfulBaseDegreeZeroFunctor R).faithful

/-- The **constant DG local system functor** `Mod_R ⥤ DGLocalSystem B b R`, placing an `R`-module
in cohomological degree `0` with zero differential and augmentation loop action. -/
def constantFunctor : ModuleCat.{uM} R ⥤ DGLocalSystem.{uM} B b R :=
  baseDegreeZeroFunctor R ⋙ trivialFunctor B b R

/-- Unfolding equation for `constantFunctor`. -/
theorem constantFunctor_def :
    constantFunctor.{uB, uR, uM} B b R = baseDegreeZeroFunctor R ⋙ trivialFunctor B b R := (rfl)

/-- Underlying `R`-linear carrier identification `(constantFunctor B b R).obj M ≃ₗ[R] M`. -/
def constantFunctorEquiv (M : ModuleCat.{uM} R) : (constantFunctor B b R).obj M ≃ₗ[R] M :=
  (DGRightModuleCat.restrictScalarsEquiv (loopChainAugmentation B b R)
    ((baseDegreeZeroFunctor R).obj M)).trans (restrictFromOpLinearEquiv R M)

/-- Under `constantFunctorEquiv`, a loop chain `a` acts by scalar multiplication by its
augmentation `loopChainAugmentation B b R a`. -/
@[simp, grind =] theorem constantFunctorEquiv_smul (M : ModuleCat.{uM} R)
    (a : loopChainAlgebra B b R) (x : (constantFunctor B b R).obj M) :
    constantFunctorEquiv B b R M (op a • x) =
      loopChainAugmentation B b R a • constantFunctorEquiv B b R M x :=
  congrArg (restrictFromOpLinearEquiv R M)
    (DGRightModuleCat.restrictScalarsEquiv_smul (loopChainAugmentation B b R)
      ((baseDegreeZeroFunctor R).obj M) (op a) x)

/-- Under `constantFunctorEquiv`, the functorial action of `constantFunctor` on a morphism `u`
coincides with `u.hom`. -/
@[simp, grind =] theorem constantFunctor_map_apply {M N : ModuleCat.{uM} R} (u : M ⟶ N)
    (x : (constantFunctor B b R).obj M) :
    constantFunctorEquiv B b R N ((constantFunctor B b R).map u x) =
      u.hom (constantFunctorEquiv B b R M x) :=
  congrArg (restrictFromOpLinearEquiv R N)
    (DGRightModuleCat.restrictScalars_map_apply (loopChainAugmentation B b R)
      ((baseDegreeZeroFunctor R).map u) x)

/-- Every constant DG local system `(constantFunctor B b R).obj M` is concentrated in cohomological
degree zero. -/
theorem isConcentratedInDegreeZero_constantFunctor_obj (M : ModuleCat.{uM} R) :
    ((constantFunctor B b R).obj M).IsConcentratedInDegreeZero :=
  DGRightModuleCat.isConcentratedInDegreeZero_iff.mpr fun _ hq ↦
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      have hx' := (DGRightModuleCat.mem_restrictScalars_obj_grading (loopChainAugmentation B b R)
        ((baseDegreeZeroFunctor R).obj M) _ x).mp hx
      rw [show ((baseDegreeZeroFunctor R).obj M).grading _ = ⊥ from trivialGrading_eq_bot _ _ hq,
        Submodule.mem_bot] at hx'
      exact (DGRightModuleCat.restrictScalarsEquiv (loopChainAugmentation B b R)
        ((baseDegreeZeroFunctor R).obj M)).injective (hx'.trans (map_zero _).symm)

/-- The constant DG local system attached to the zero `R`-module `PUnit` is a subsingleton. -/
instance instSubsingletonConstantFunctorPUnit :
    Subsingleton ((constantFunctor B b R).obj (ModuleCat.of R PUnit.{uM + 1})) :=
  (constantFunctorEquiv B b R (ModuleCat.of R PUnit.{uM + 1})).toEquiv.subsingleton

variable {B b} {B' : Type uB'} [TopologicalSpace B'] {b' : B'}

/-- Pulling back `trivialFunctor` along a based map `f : (B, b) → (B', b')` is canonically
naturally isomorphic to `trivialFunctor` on `(B, b)`. -/
def pullbackTrivialIso (f : C(B, B')) (hf : f b = b') :
    trivialFunctor.{uB', uR, uM} B' b' R ⋙ pullback R f hf ≅ trivialFunctor B b R :=
  (DGRightModuleCat.restrictScalarsComp (loopChainMap R f hf)
    (loopChainAugmentation B' b' R)).symm ≪≫
    eqToIso (by rw [trivialFunctor, loopChainAugmentation_comp_loopChainMap R f hf])

/-- Pulling back `constantFunctor` along a based map `f : (B, b) → (B', b')` is canonically
naturally isomorphic to `constantFunctor` on `(B, b)`. -/
def pullbackConstantIso (f : C(B, B')) (hf : f b = b') :
    constantFunctor.{uB', uR, uM} B' b' R ⋙ pullback R f hf ≅ constantFunctor B b R :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (baseDegreeZeroFunctor R) (pullbackTrivialIso R f hf)

end TrivialAndConstant

section ClassicalConstant
universe u uM
variable (X : TopCat.{u}) (x : X) (R : Type u) [CommRing R]

private theorem loopChainAugmentation_eq_augment_loopChainToGroupAlgebra
    (a : loopChainAlgebra X x R) :
    loopChainAugmentation X x R a =
      MonoidAlgebra.lift R R (FundamentalGroup X x) 1 (loopChainToGroupAlgebra X x R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a c ha hc => simp [ha, hc]
  | of n y =>
    cases n with
    | succ _ =>
      rw [← DirectSum.lof_eq_of R, loopChainAugmentation_lof_succ,
        loopChainToGroupAlgebra_lof_succ, map_zero]
    | zero =>
      rw [← DirectSum.lof_eq_of R, loopChainAugmentation_lof_zero, loopChainToGroupAlgebra_lof_zero]
      induction y using Submodule.Quotient.induction_on with | H f =>
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => simp only [← Submodule.mkQ_apply, map_add] at hu hv ⊢; rw [hu, hv]
        | single c r =>
          rw [show (Submodule.Quotient.mk (Finsupp.single c r) :
              NormalizedCubicalChain (MooreLoopSpace X x) R 0) =
              r • NormalizedCubicalChain.ofCube _ R c by
            rw [NormalizedCubicalChain.ofCube_def, ← Submodule.Quotient.mk_smul,
              Finsupp.smul_single_one],
            map_smul, map_smul, map_smul, NormalizedCubicalChain.augment_ofCube,
            loopZeroChainToGroupAlgebra_ofCube, MonoidAlgebra.lift_single, MonoidHom.one_apply]
          simp

private theorem classicalAction_constantFunctor_apply (M : ModuleCat.{uM} R)
    (a : loopChainAlgebra X x R)
    (m : ((LocalCoefficientSystem.constantFunctor X).obj M).obj (FundamentalGroupoid.mk x)) :
    classicalAction (x := x) ((LocalCoefficientSystem.constantFunctor X).obj M) (op a) m =
      loopChainAugmentation X x R a • m := by
  rw [classicalAction_op_apply, loopChainAugmentation_eq_augment_loopChainToGroupAlgebra]
  generalize loopChainToGroupAlgebra X x R a = z
  induction z using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, unop_zero, map_zero, zero_smul]; exact LinearMap.zero_apply m
  | add y w hy hw =>
    rw [map_add, MulOpposite.unop_add, map_add, add_smul]
    exact (LinearMap.add_apply _ _ m).trans (congrArg₂ (· + ·) hy hw)
  | single g r =>
    rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul,
      mul_one, unop_smul, LocalCoefficientSystem.fiberRightAction_apply, unop_op]
    refine (LinearMap.smul_apply r _ m).trans (congrArg (r • ·) ?_)
    rw [LocalCoefficientSystem.monodromyRepresentation_apply,
      LocalCoefficientSystem.constantFunctor_obj_map]; rfl

/-- Objectwise isomorphism identifying `(constantFunctor X x R).obj M` with the degree-zero DG
local system attached to the classical constant local system on `X` with fibre `M`. -/
def constantFunctorObjIsoClassical (M : ModuleCat.{uM} R) :
    (constantFunctor X x R).obj M ≅
      classicalDGLocalSystem x ((LocalCoefficientSystem.constantFunctor X).obj M) :=
  DGRightModuleCat.isoMk
    { toFun := constantFunctorEquiv X x R M
      invFun := (constantFunctorEquiv X x R M).symm
      left_inv := (constantFunctorEquiv X x R M).left_inv
      right_inv := (constantFunctorEquiv X x R M).right_inv
      map_add' := map_add _
      map_smul' := fun a v ↦ by
        rw [← op_unop a, constantFunctorEquiv_smul]
        exact (classicalAction_constantFunctor_apply X x R M a.unop _).symm }
    (fun q v ↦ (DGRightModuleCat.mem_restrictScalars_obj_grading (loopChainAugmentation X x R)
      ((baseDegreeZeroFunctor R).obj M) q v).trans <| by
        change _ ∈ trivialGrading R ((baseDegreeZeroFunctor R).obj M) q ↔
          constantFunctorEquiv X x R M v ∈ trivialGrading R M q
        rw [mem_trivialGrading_iff, mem_trivialGrading_iff]
        exact or_congr_right (restrictFromOpLinearEquiv R M).map_eq_zero_iff.symm)
    (fun v ↦ by
      change (0 : M →ₗ[R] M) (constantFunctorEquiv X x R M v) =
        constantFunctorEquiv X x R M (((constantFunctor X x R).obj M).differential v)
      rw [(isConcentratedInDegreeZero_constantFunctor_obj X x R M).differential_eq_zero,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero])

/-- Evaluating the forward map of `constantFunctorObjIsoClassical` gives `constantFunctorEquiv`. -/
@[simp, grind =] theorem constantFunctorObjIsoClassical_hom_apply (M : ModuleCat.{uM} R)
    (v : (constantFunctor X x R).obj M) :
    (constantFunctorObjIsoClassical X x R M).hom v = constantFunctorEquiv X x R M v :=
  DGRightModuleCat.isoMk_hom_apply _ _ _ v

/-- Evaluating the inverse map of `constantFunctorObjIsoClassical` gives
`(constantFunctorEquiv X x R M).symm`. -/
@[simp, grind =] theorem constantFunctorObjIsoClassical_inv_apply (M : ModuleCat.{uM} R)
    (m : classicalDGLocalSystem x ((LocalCoefficientSystem.constantFunctor X).obj M)) :
    (constantFunctorObjIsoClassical X x R M).inv m = (constantFunctorEquiv X x R M).symm m :=
  DGRightModuleCat.isoMk_inv_apply _ _ _ m

/-- **Classical compatibility of constant DG local systems**: `constantFunctor` is naturally
isomorphic to the classical constant local coefficient system functor followed by the degree-zero
embedding `classicalDGLocalSystemFunctor`. -/
def constantFunctorIsoClassical :
    constantFunctor.{u, u, uM} X x R ≅
      LocalCoefficientSystem.constantFunctor X ⋙ classicalDGLocalSystemFunctor R x :=
  NatIso.ofComponents (constantFunctorObjIsoClassical X x R) fun {M N} u ↦ by
    let F := constantFunctor.{u, u, uM} X x R
    let G0 : ModuleCat.{uM} R ⥤ LocalCoefficientSystem.{u, u, uM} R X :=
      LocalCoefficientSystem.constantFunctor X
    exact DGRightModuleCat.hom_ext (M := F.obj M) (N := classicalDGLocalSystem x (G0.obj N))
      fun v ↦ (DGRightModuleCat.comp_apply (M := F.obj M) (N := F.obj N)
        (P := classicalDGLocalSystem x (G0.obj N)) (F.map u)
        (constantFunctorObjIsoClassical X x R N).hom v).trans <| Eq.trans (by
          rw [constantFunctorObjIsoClassical_hom_apply, constantFunctorObjIsoClassical_hom_apply,
            constantFunctor_map_apply, classicalDGLocalSystemFunctor_map]
          exact (classicalDGLocalSystemMap_apply (x := x) (G0.map u) _).symm)
        (DGRightModuleCat.comp_apply (M := F.obj M) (N := classicalDGLocalSystem x (G0.obj M))
          (P := classicalDGLocalSystem x (G0.obj N)) (constantFunctorObjIsoClassical X x R M).hom
          ((classicalDGLocalSystemFunctor R x).map (G0.map u)) v).symm

/-- The component of `constantFunctorIsoClassical` at `M` is `constantFunctorObjIsoClassical`. -/
@[simp, grind =] theorem constantFunctorIsoClassical_app (M : ModuleCat.{uM} R) :
    (constantFunctorIsoClassical.{u, uM} X x R).app M = constantFunctorObjIsoClassical X x R M :=
  (rfl)

end ClassicalConstant

/-! ### 3. Based pushforward functor, pushforward–pullback adjunction, and coherences -/

section Pushforward
universe uB uB' uR uM
variable {B : Type uB} {B' : Type uB'} [TopologicalSpace B] [TopologicalSpace B']
  {b : B} {b' : B'} (R : Type uR) [CommRing R]

/-- The **based pushforward functor** `f_! = (-) ⊗_{C_*(Ω_b B; R)} C_*(Ω_{b'} B'; R)` on DG local
systems along a based continuous map `f : (B, b) → (B', b')`: balanced tensor extension of scalars
along `C_*(Ω f)`. -/
def pushforward (f : C(B, B')) (hf : f b = b') :
    DGLocalSystem.{max (max uR uB') uM} B b R ⥤ DGLocalSystem.{max (max uR uB') uM} B' b' R :=
  DGRightModuleCat.extendScalars.{uR, max uR uB, max uR uB', uM} (loopChainMap R f hf)

/-- Unfolding equation for `pushforward`. -/
theorem pushforward_def (f : C(B, B')) (hf : f b = b') :
    pushforward.{uB, uB', uR, uM} R f hf =
      DGRightModuleCat.extendScalars.{uR, max uR uB, max uR uB', uM} (loopChainMap R f hf) := (rfl)

/-- **Pushforward–pullback adjunction** `f_! ⊣ f^*` for DG local systems along a based continuous
map `f : (B, b) → (B', b')`. -/
def pushforwardPullbackAdj (f : C(B, B')) (hf : f b = b') :
    pushforward.{uB, uB', uR, uM} R f hf ⊣ pullback.{max (max uR uB') uM} R f hf :=
  DGRightModuleCat.extendRestrictScalarsAdj.{uR, max uR uB, max uR uB', uM} (loopChainMap R f hf)

/-- Pushforward along the identity based map is canonically naturally isomorphic to the identity
functor, conjugate under `pushforwardPullbackAdj` to `pullbackId`. -/
def pushforwardId :
    pushforward.{uB, uB, uR, uM} R (.id B) (ContinuousMap.id_apply b) ≅ 𝟭 _ :=
  (pushforwardPullbackAdj.{uB, uB, uR, uM} R (.id B) (ContinuousMap.id_apply b)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (pullbackId R).symm)

/-- Pushforward along a composite of based continuous maps is canonically naturally isomorphic to
the composite of pushforwards, conjugate under `pushforwardPullbackAdj` to `pullbackComp`. -/
def pushforwardComp {B₀ B₁ B₂ : Type uB}
    [TopologicalSpace B₀] [TopologicalSpace B₁] [TopologicalSpace B₂] {b₀ : B₀} {b₁ : B₁} {b₂ : B₂}
    (g : C(B₁, B₂)) (f : C(B₀, B₁)) (hg : g b₁ = b₂) (hf : f b₀ = b₁) :
    pushforward.{uB, uB, uR, max (max uR uB) uM} R (g.comp f)
        (by rw [ContinuousMap.comp_apply, hf, hg]) ≅
      pushforward.{uB, uB, uR, max (max uR uB) uM} R f hf ⋙
        pushforward.{uB, uB, uR, max (max uR uB) uM} R g hg :=
  (pushforwardPullbackAdj.{uB, uB, uR, max (max uR uB) uM} R (g.comp f) _).leftAdjointUniq
    (((pushforwardPullbackAdj.{uB, uB, uR, max (max uR uB) uM} R f hf).comp
      (pushforwardPullbackAdj.{uB, uB, uR, max (max uR uB) uM} R g hg)).ofNatIsoRight
      (pullbackComp R g f hg hf).symm)

end Pushforward

end PaperLib.DGLocalSystem

end
