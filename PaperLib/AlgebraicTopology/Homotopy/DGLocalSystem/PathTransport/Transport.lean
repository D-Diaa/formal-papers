/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.DGLocalSystem.PathTransport.HomotopyEquiv
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Adjunction
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Unit
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Concatenation

import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Homotopy
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation

/-!
# Path-Bimodule Basepoint Transport and Concatenation Quasi-Isomorphism

Normalized cubical chains on Moore paths from `a` to `b` in a topological space `B` over `R` form a
DG `(C_*(Ω_a B; R), C_*(Ω_b B; R))`-bimodule (`pathChainBimodule`). Prepending a Moore path gives a
universe-polymorphic right-module homotopy equivalence (`pathChainPrependHomotopyEquiv`). Balancing
over the loop algebra defines adjoint basepoint-transport functors (`pathTensorTransport` and
`pathHomTransport`) that are canonically unital on the diagonal (`pathChainDiagBimoduleIso`,
`pathTensorTransportSelfIso`, `pathHomTransportSelfIso`), while path-bimodule concatenation is a
right-module homotopy equivalence and quasi-isomorphism whenever `a` and `b` are joined by a Moore
path (`pathChainConcatHomotopyEquiv`, `isQuasiIso_pathChainConcat`) and fails on disconnected
spaces (`not_isQuasiIso_pathChainConcat_bool`).

## Main declarations

- `PaperLib.DGLocalSystem.pathChainPrependHomotopyEquiv`,
  `PaperLib.DGLocalSystem.isQuasiIso_pathChainPrepend_univ`.
- `PaperLib.DGLocalSystem.pathChainDiagBimoduleIso`,
  `PaperLib.DGLocalSystem.pathChainDiagTensorUnitIso`,
  `PaperLib.DGLocalSystem.pathTensorTransport`, `PaperLib.DGLocalSystem.pathHomTransport`,
  `PaperLib.DGLocalSystem.pathTensorHomAdjunction`,
  `PaperLib.DGLocalSystem.pathTensorTransportSelfIso`,
  `PaperLib.DGLocalSystem.pathHomTransportSelfIso`,
  `PaperLib.DGLocalSystem.pathTensorTransportConcatHom`.
- `PaperLib.DGLocalSystem.pathChainConcat_diag_eq`,
  `PaperLib.DGLocalSystem.instIsIsoPathChainConcatDiag`,
  `PaperLib.DGLocalSystem.isQuasiIso_pathChainConcat_diag`,
  `PaperLib.DGLocalSystem.tensorBimoduleMap_pathChainPrepend_comp_pathChainConcat`,
  `PaperLib.DGLocalSystem.pathChainConcatHomotopyEquiv`,
  `PaperLib.DGLocalSystem.nonempty_pathChainConcatHomotopyEquiv`,
  `PaperLib.DGLocalSystem.isQuasiIso_pathChainConcat_of_nonempty`,
  `PaperLib.DGLocalSystem.isQuasiIso_pathChainConcat`.
- `PaperLib.DGLocalSystem.instIsEmptyMoorePathBetweenBoolFalseTrue`,
  `PaperLib.DGLocalSystem.subsingleton_tensor_pathChainBimodule_bool`,
  `PaperLib.DGLocalSystem.not_isQuasiIso_pathChainConcat_bool`.

## References

- George W. Whitehead, *Elements of Homotopy Theory*, Springer, 1978,
  `doi:10.1007/978-1-4612-6318-0`.
- Bernhard Keller, *Deriving DG categories*, Annales Scientifiques de l'École Normale Supérieure,
  1994, `doi:10.24033/asens.1689`.
- Yves Félix, Stephen Halperin, and Jean-Claude Thomas, *Rational Homotopy Theory*, Springer, 2001,
  `doi:10.1007/978-1-4613-0105-9`.
- Jonathan Block and Aaron M. Smith, *The higher Riemann-Hilbert correspondence*, Advances in
  Mathematics, 2014, `doi:10.1016/j.aim.2013.11.001`.
- Manuel Rivera and Mahmoud Zeinalian, *Cubical rigidification, the cobar construction and the
  based loop space*, Algebraic & Geometric Topology, 2018, `doi:10.2140/agt.2018.18.3789`.
-/

public noncomputable section

open CategoryTheory MulOpposite TauCeti
open scoped NNReal

namespace PaperLib.DGLocalSystem

section PathPrepend
universe u v
variable {B : Type u} [TopologicalSpace B] (R : Type v) [CommRing R] {a b : B}

private def pathChainPrependHomotopyCochain (γ : MoorePathBetween B a b) (c : B) :
    dgRightModuleCochains (R := R) (A := loopChainAlgebra B c R)
      (ℳ := (pathChainLocalSystem R a c).grading)
      (ℳN := (pathChainLocalSystem R a c).grading) (-1) :=
  ⟨pathChainPrependHomotopy R γ c,
    dgRightModuleCochains.mem_iff.mpr (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [LinearMap.restrictScalars_apply, sub_eq_add_neg] using
        pathChainPrependHomotopy_mem (R := R) γ c hx)⟩

/-- Prepending `γ : MoorePathBetween B a b` and `γ.symm` gives a right DG module homotopy
equivalence across independent universes `B : Type u` and `R : Type v`. -/
def pathChainPrependHomotopyEquiv (γ : MoorePathBetween B a b) (c : B) :
    DGRightModule.HomotopyEquiv (pathChainLocalSystem R b c) (pathChainLocalSystem R a c) :=
  ⟨pathChainPrepend R γ c, pathChainPrepend R γ.symm c,
    pathChainPrependHomotopyCochain R γ.symm c, pathChainPrependHomotopyCochain R γ c,
    fun x ↦ by have h := pathChainPrependHomotopy_spec (R := R) γ.symm c x; rwa [γ.symm_symm] at h,
    pathChainPrependHomotopy_spec (R := R) γ c⟩

/-- The forward morphism of `pathChainPrependHomotopyEquiv R γ c` is `pathChainPrepend R γ c`. -/
@[simp, grind =] theorem pathChainPrependHomotopyEquiv_hom (γ : MoorePathBetween B a b) (c : B) :
    (pathChainPrependHomotopyEquiv R γ c).hom = pathChainPrepend R γ c := by rfl

/-- The inverse morphism of `pathChainPrependHomotopyEquiv R γ c` is
`pathChainPrepend R γ.symm c`. -/
@[simp, grind =] theorem pathChainPrependHomotopyEquiv_inv (γ : MoorePathBetween B a b) (c : B) :
    (pathChainPrependHomotopyEquiv R γ c).inv = pathChainPrepend R γ.symm c := by rfl

/-- Reversing `pathChainPrependHomotopyEquiv R γ c` yields
`pathChainPrependHomotopyEquiv R γ.symm c`. -/
@[simp] theorem pathChainPrependHomotopyEquiv_symm (γ : MoorePathBetween B a b) (c : B) :
    (pathChainPrependHomotopyEquiv R γ c).symm = pathChainPrependHomotopyEquiv R γ.symm c := by
  have h1 : (pathChainPrependHomotopyEquiv R γ c).symm.hom =
      (pathChainPrependHomotopyEquiv R γ.symm c).hom := by
    rw [DGRightModule.HomotopyEquiv.symm_hom, pathChainPrependHomotopyEquiv_inv,
      pathChainPrependHomotopyEquiv_hom]
  have h2 : (pathChainPrependHomotopyEquiv R γ c).symm.inv =
      (pathChainPrependHomotopyEquiv R γ.symm c).inv := by
    rw [DGRightModule.HomotopyEquiv.symm_inv, pathChainPrependHomotopyEquiv_hom,
      pathChainPrependHomotopyEquiv_inv, MoorePathBetween.symm_symm]
  have h3 : (pathChainPrependHomotopyEquiv R γ c).symm.homotopyHomInv =
      (pathChainPrependHomotopyEquiv R γ.symm c).homotopyHomInv := by
    rw [DGRightModule.HomotopyEquiv.symm_homotopyHomInv]
    change pathChainPrependHomotopyCochain R γ c = pathChainPrependHomotopyCochain R γ.symm.symm c
    rw [MoorePathBetween.symm_symm]
  have h4 : (pathChainPrependHomotopyEquiv R γ c).symm.homotopyInvHom =
      (pathChainPrependHomotopyEquiv R γ.symm c).homotopyInvHom := by
    rw [DGRightModule.HomotopyEquiv.symm_homotopyInvHom]; rfl
  rcases hL : (pathChainPrependHomotopyEquiv R γ c).symm with ⟨_, _, _, _, _, _⟩
  rcases hR : pathChainPrependHomotopyEquiv R γ.symm c with ⟨_, _, _, _, _, _⟩
  rw [hL, hR] at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4; rfl

/-- Prepending `γ : MoorePathBetween B a b` is a quasi-isomorphism across independent universes. -/
theorem isQuasiIso_pathChainPrepend_univ (γ : MoorePathBetween B a b) (c : B) :
    DGRightModuleCat.IsQuasiIso (pathChainPrepend R γ c) :=
  (pathChainPrependHomotopyEquiv R γ c).isQuasiIso_hom

end PathPrepend

section DiagonalAndTransport
open BalancedTensorProduct
universe u v uM
variable (B : Type u) [TopologicalSpace B] (a b c : B) (R : Type v) [CommRing R]

private def loopToPathMap : C(MooreLoopSpace B b, MoorePathBetween B b b) :=
  MoorePathBetween.loopHomeomorph b

private def pathToLoopMap : C(MoorePathBetween B b b, MooreLoopSpace B b) :=
  (MoorePathBetween.loopHomeomorph b).symm

private theorem map_crossProduct_id_right {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {p q : ℕ} (f : C(X, Y))
    (c : NormalizedCubicalChain X R p) (d : NormalizedCubicalChain Z R q) :
    NormalizedCubicalChain.crossProduct Y Z R p q (NormalizedCubicalChain.map R f p c) d =
      NormalizedCubicalChain.map R (f.prodMap (ContinuousMap.id Z)) (p + q)
        (NormalizedCubicalChain.crossProduct X Z R p q c d) := by
  conv_lhs => rw [show d = NormalizedCubicalChain.map R (ContinuousMap.id Z) q d by
    rw [NormalizedCubicalChain.map_id, LinearMap.id_apply]]
  exact (NormalizedCubicalChain.map_crossProduct R f (ContinuousMap.id Z) c d).symm

private theorem map_crossProduct_id_left {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {p q : ℕ} (g : C(Y, Z))
    (c : NormalizedCubicalChain X R p) (d : NormalizedCubicalChain Y R q) :
    NormalizedCubicalChain.crossProduct X Z R p q c (NormalizedCubicalChain.map R g q d) =
      NormalizedCubicalChain.map R ((ContinuousMap.id X).prodMap g) (p + q)
        (NormalizedCubicalChain.crossProduct X Y R p q c d) := by
  conv_lhs => rw [show c = NormalizedCubicalChain.map R (ContinuousMap.id X) p c by
    rw [NormalizedCubicalChain.map_id, LinearMap.id_apply]]
  exact (NormalizedCubicalChain.map_crossProduct R (ContinuousMap.id X) g c d).symm

private def pathChainDiagRightLinearEquiv :
    pathChainBimodule B b b R ≃ₗ[(loopChainAlgebra B b R)ᵐᵒᵖ] loopChainAlgebra B b R where
  toFun x := cubicalChainSumMap R (pathToLoopMap B b)
    (cubicalChainModuleEquiv (MoorePathBetween B b b) (MooreLoopSpace B b) R x)
  invFun y := (cubicalChainModuleEquiv (MoorePathBetween B b b) (MooreLoopSpace B b) R).symm
    (cubicalChainSumMap R (loopToPathMap B b) y)
  left_inv x := (cubicalChainModuleEquiv (MoorePathBetween B b b) (MooreLoopSpace B b) R).injective
    (by dsimp only; rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply,
      ← cubicalChainSumMap_comp,
      show (loopToPathMap B b).comp (pathToLoopMap B b) = ContinuousMap.id _ from
        ContinuousMap.ext (MoorePathBetween.loopHomeomorph b).apply_symm_apply,
      cubicalChainSumMap_id, LinearMap.id_apply])
  right_inv y := by
    dsimp only; rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← cubicalChainSumMap_comp,
      show (pathToLoopMap B b).comp (loopToPathMap B b) = ContinuousMap.id _ from
        ContinuousMap.ext (MoorePathBetween.loopHomeomorph b).symm_apply_apply,
      cubicalChainSumMap_id, LinearMap.id_apply]
  map_add' x y := by rw [map_add, map_add]
  map_smul' ω x := by
    rw [RingHom.id_apply, ← op_unop ω]; dsimp only
    induction x using cubicalChainModule.induction_on with
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]
    | lof p cm =>
      induction ω.unop using DirectSum.induction_on with
      | zero => rw [op_zero, zero_smul, map_zero, map_zero, zero_smul]
      | add u v hu hv => rw [MulOpposite.op_add, add_smul, map_add, map_add, hu, hv, add_smul]
      | of q d =>
        rw [← DirectSum.lof_eq_of R, op_lof_smul_cubicalChainModuleLof, cubicalChainModuleEquiv_lof,
          cubicalChainModuleEquiv_lof, cubicalChainSumMap_lof, cubicalChainSumMap_lof,
          op_smul_eq_mul, cubicalChainLof_mul]; congr 1
        rw [NormalizedCubicalChain.act_def, NormalizedCubicalChain.mul_def,
          map_crossProduct_id_right R (pathToLoopMap B b) cm d,
          ← LinearMap.comp_apply (NormalizedCubicalChain.map R _ _),
          ← LinearMap.comp_apply (NormalizedCubicalChain.map R (mulMap _) _),
          ← NormalizedCubicalChain.map_comp, ← NormalizedCubicalChain.map_comp]
        exact congrArg (fun k ↦ NormalizedCubicalChain.map R k (p + q) _)
          (ContinuousMap.ext fun ⟨γ, η⟩ ↦ MooreLoopSpace.ext (by simp [pathToLoopMap]))

/-- `MoorePathBetween.loopHomeomorph b` identifies `pathChainBimodule B b b R` with the regular DG
bimodule of `loopChainAlgebra B b R`. -/
def pathChainDiagBimoduleIso :
    pathChainBimodule B b b R ≅ DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule :=
  DGBimoduleCat.isoMk (M := pathChainBimodule B b b R)
    (N := DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule)
    (pathChainDiagRightLinearEquiv B b R)
    (fun p x ↦ by
      change x ∈ _ ↔ pathChainDiagRightLinearEquiv B b R x ∈ _
      refine ⟨fun hx ↦ cubicalChainSumMap_mem (pathToLoopMap B b)
        (mem_cubicalChainModuleGrading.mp hx), fun hx ↦ ?_⟩
      have hx' := cubicalChainSumMap_mem (loopToPathMap B b) hx
      have heq : cubicalChainSumMap R (loopToPathMap B b)
          (pathChainDiagRightLinearEquiv B b R x) =
          cubicalChainModuleEquiv (MoorePathBetween B b b) (MooreLoopSpace B b) R x :=
        (LinearEquiv.apply_symm_apply _ _).symm.trans
          (congrArg (cubicalChainModuleEquiv (MoorePathBetween B b b) (MooreLoopSpace B b) R)
            ((pathChainDiagRightLinearEquiv B b R).symm_apply_apply x))
      rw [heq] at hx'; exact mem_cubicalChainModuleGrading.mpr hx')
    (fun x ↦ by
      change cubicalChainDifferential (MooreLoopSpace B b) R
          (cubicalChainSumMap R (pathToLoopMap B b) (cubicalChainModuleEquiv _ _ R x)) =
        cubicalChainSumMap R (pathToLoopMap B b)
          (cubicalChainModuleEquiv _ _ R (cubicalChainModuleDifferential _ _ R x))
      rw [cubicalChainDifferential_cubicalChainSumMap, cubicalChainModuleEquiv_differential])
    (fun ω x ↦ by
      change cubicalChainSumMap R (pathToLoopMap B b) (cubicalChainModuleEquiv _ _ R (ω • x)) =
        ω • cubicalChainSumMap R (pathToLoopMap B b) (cubicalChainModuleEquiv _ _ R x)
      induction x using cubicalChainModule.induction_on with
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]
      | lof q cm =>
        induction ω using DirectSum.induction_on with
        | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
        | add u v hu hv => rw [add_smul, map_add, map_add, hu, hv, add_smul]
        | of p d =>
          rw [← DirectSum.lof_eq_of R, lof_smul_cubicalChainModuleLof, cubicalChainModuleEquiv_lof,
            cubicalChainModuleEquiv_lof, cubicalChainSumMap_lof, cubicalChainSumMap_lof,
            smul_eq_mul, cubicalChainLof_mul]; congr 1
          rw [NormalizedCubicalChain.leftAct_def, NormalizedCubicalChain.mul_def,
            map_crossProduct_id_left R (pathToLoopMap B b) d cm,
            ← LinearMap.comp_apply (NormalizedCubicalChain.map R _ _),
            ← LinearMap.comp_apply (NormalizedCubicalChain.map R (mulMap _) _),
            ← NormalizedCubicalChain.map_comp, ← NormalizedCubicalChain.map_comp]
          exact congrArg (fun k ↦ NormalizedCubicalChain.map R k (p + q) _)
            (ContinuousMap.ext fun ⟨η, γ⟩ ↦ MooreLoopSpace.ext (by simp [pathToLoopMap])))

/-- Action of `(pathChainDiagBimoduleIso B b R).hom` on a degree-`n` normalized cubical chain
generator. -/
@[simp, grind =] theorem pathChainDiagBimoduleIso_hom_lof {n : ℕ}
    (x : NormalizedCubicalChain (MoorePathBetween B b b) R n) :
    (pathChainDiagBimoduleIso B b R).hom
        (cubicalChainModuleLof (MoorePathBetween B b b) (MooreLoopSpace B b) R n x) =
      cubicalChainLof (MooreLoopSpace B b) R n
        (NormalizedCubicalChain.map R (MoorePathBetween.loopHomeomorph b).symm n x) := by
  rw [pathChainDiagBimoduleIso]; refine (DGBimoduleCat.isoMk_hom_apply
    (M := pathChainBimodule B b b R)
    (N := DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule)
    (pathChainDiagRightLinearEquiv B b R) _ _ _ _).trans ?_
  dsimp only [pathChainDiagRightLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [cubicalChainModuleEquiv_lof, cubicalChainSumMap_lof]; rfl

/-- Action of `(pathChainDiagBimoduleIso B b R).inv` on a degree-`n` normalized cubical loop-chain
generator. -/
@[simp, grind =] theorem pathChainDiagBimoduleIso_inv_lof {n : ℕ}
    (y : NormalizedCubicalChain (MooreLoopSpace B b) R n) :
    (pathChainDiagBimoduleIso B b R).inv (cubicalChainLof (MooreLoopSpace B b) R n y) =
      cubicalChainModuleLof (MoorePathBetween B b b) (MooreLoopSpace B b) R n
        (NormalizedCubicalChain.map R (MoorePathBetween.loopHomeomorph b) n y) := by
  rw [pathChainDiagBimoduleIso]; refine (DGBimoduleCat.isoMk_inv_apply
    (M := pathChainBimodule B b b R)
    (N := DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule)
    (pathChainDiagRightLinearEquiv B b R) _ _ _ _).trans ?_
  dsimp only [pathChainDiagRightLinearEquiv, LinearEquiv.coe_symm_mk]
  rw [cubicalChainSumMap_lof, cubicalChainModuleEquiv_symm_lof]; rfl

private def regularBimoduleLinearEquivTensorUnit :
    (DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule : Type _) ≃ₗ[
        (loopChainAlgebra B b R)ᵐᵒᵖ]
      (DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R) : Type _) :=
  { DGBimoduleCat.tensorUnitEquiv.{max u v} (loopChain_isDGAlgebra B b R) with
    map_smul' ω x := by
      let U := DGBimoduleCat.tensorUnitEquiv.{max u v} (loopChain_isDGAlgebra B b R)
      change U (op ω.unop • x) = op ω.unop • U x; apply U.symm.injective
      rw [DGBimoduleCat.tensorUnitEquiv_symm_op_smul, U.symm_apply_apply, U.symm_apply_apply] }

private def loopChainRegularIsoTensorUnit :
    DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule ≅
      DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R) :=
  let U := DGBimoduleCat.tensorUnitEquiv.{max u v} (loopChain_isDGAlgebra B b R)
  DGBimoduleCat.isoMk (M := DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule)
    (N := DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R))
    (regularBimoduleLinearEquivTensorUnit B b R)
    (fun _ x ↦ by
      change x ∈ _ ↔ U x ∈ _
      rw [DGBimoduleCat.mem_tensorUnit_grading_iff, DGBimoduleCat.tensorUnitEquiv_apply,
        ULift.down_up])
    (fun x ↦ by
      change (DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R)).differential
        (U x) = U (cubicalChainDifferential (MooreLoopSpace B b) R x)
      rw [DGBimoduleCat.tensorUnit_differential_apply, DGBimoduleCat.tensorUnitEquiv_apply,
        DGBimoduleCat.tensorUnitEquiv_apply, ULift.down_up])
    (fun ω x ↦ by
      change U (ω • x) = ω • U x; apply U.symm.injective
      rw [DGBimoduleCat.tensorUnitEquiv_symm_smul, U.symm_apply_apply, U.symm_apply_apply])

/-- `pathChainBimodule B b b R` is isomorphic in `DGBimoduleCat` to `DGBimoduleCat.tensorUnit`. -/
def pathChainDiagTensorUnitIso :
    pathChainBimodule B b b R ≅ DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R) :=
  pathChainDiagBimoduleIso B b R ≪≫ loopChainRegularIsoTensorUnit B b R

/-- Lowering `((pathChainDiagTensorUnitIso B b R).hom m).down` recovers
`(pathChainDiagBimoduleIso B b R).hom m`. -/
@[simp, grind =] theorem pathChainDiagTensorUnitIso_hom_down (m : pathChainBimodule B b b R) :
    ((pathChainDiagTensorUnitIso B b R).hom m).down = (pathChainDiagBimoduleIso B b R).hom m := by
  have hreg : ∀ x, (loopChainRegularIsoTensorUnit B b R).hom x =
      DGBimoduleCat.tensorUnitEquiv.{max u v} (loopChain_isDGAlgebra B b R) x := fun x ↦ by
    rw [loopChainRegularIsoTensorUnit]
    exact DGBimoduleCat.isoMk_hom_apply
      (M := DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule)
      (N := DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R))
      (regularBimoduleLinearEquivTensorUnit B b R) _ _ _ x
  rw [pathChainDiagTensorUnitIso, Iso.trans_hom, DGBimoduleCat.comp_apply, hreg,
    DGBimoduleCat.tensorUnitEquiv_apply]

/-- Evaluating `(pathChainDiagTensorUnitIso B b R).inv x` yields
`(pathChainDiagBimoduleIso B b R).inv x.down`. -/
@[simp, grind =] theorem pathChainDiagTensorUnitIso_inv_apply
    (x : DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R)) :
    (pathChainDiagTensorUnitIso B b R).inv x = (pathChainDiagBimoduleIso B b R).inv x.down := by
  have hreg : (loopChainRegularIsoTensorUnit B b R).inv x = x.down := by
    rw [loopChainRegularIsoTensorUnit]
    exact (DGBimoduleCat.isoMk_inv_apply
      (M := DGBimoduleCat.of (loopChain_isDGAlgebra B b R).isDGBimodule)
      (N := DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R))
      (regularBimoduleLinearEquivTensorUnit B b R) _ _ _ x).trans
      (DGBimoduleCat.tensorUnitEquiv_symm_apply (loopChain_isDGAlgebra B b R) x)
  rw [pathChainDiagTensorUnitIso, Iso.trans_inv, DGBimoduleCat.comp_apply, hreg]

/-- Covariant basepoint transport from `a` to `b` via balanced tensor with `pathChainBimodule`. -/
abbrev pathTensorTransport : DGLocalSystem.{uM} B a R ⥤ DGLocalSystem.{max uM (max u v)} B b R :=
  DGRightModuleCat.tensorBimoduleFunctor.flip.obj (pathChainBimodule B a b R)

/-- Defining equation for `pathTensorTransport`. -/
theorem pathTensorTransport_def : pathTensorTransport.{u, v, uM} B a b R =
    DGRightModuleCat.tensorBimoduleFunctor.flip.obj (pathChainBimodule B a b R) := rfl

/-- Object evaluation of `pathTensorTransport` as a balanced tensor product. -/
theorem pathTensorTransport_obj (M : DGLocalSystem.{uM} B a R) :
    (pathTensorTransport B a b R).obj M =
      DGRightModuleCat.tensorBimoduleObj M (pathChainBimodule B a b R) := rfl

/-- Morphism evaluation of `pathTensorTransport` as `tensorBimoduleMap` along `𝟙`. -/
theorem pathTensorTransport_map {M N : DGLocalSystem.{uM} B a R} (f : M ⟶ N) :
    (pathTensorTransport B a b R).map f =
      DGRightModuleCat.tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R)) := rfl

/-- Contravariant internal-Hom basepoint transport from `b` to `a` out of `pathChainBimodule`. -/
abbrev pathHomTransport : DGLocalSystem.{uM} B b R ⥤ DGLocalSystem.{max (max u v) uM} B a R :=
  (pathChainBimodule B a b R).internalHom

/-- Defining equation for `pathHomTransport`. -/
theorem pathHomTransport_def :
    pathHomTransport.{u, v, uM} B a b R = (pathChainBimodule B a b R).internalHom := rfl

/-- Object evaluation of `pathHomTransport` as `internalHomObj`. -/
theorem pathHomTransport_obj (N : DGLocalSystem.{uM} B b R) :
    (pathHomTransport B a b R).obj N = (pathChainBimodule B a b R).internalHomObj N := rfl

/-- Morphism evaluation of `pathHomTransport` as `InternalHom.map` along `𝟙`. -/
theorem pathHomTransport_map {N N' : DGLocalSystem.{uM} B b R} (g : N ⟶ N') :
    (pathHomTransport B a b R).map g =
      DGRightModule.InternalHom.map (𝟙 (pathChainBimodule B a b R)) g := rfl

/-- Tensor--Hom adjunction between `pathTensorTransport` and `pathHomTransport`. -/
def pathTensorHomAdjunction :
    pathTensorTransport.{u, v, max u v} B a b R ⊣ pathHomTransport.{u, v, max u v} B a b R :=
  DGBimoduleCat.tensorInternalHomAdjunction (M := pathChainBimodule B a b R)

/-- The Hom-set equivalence of `pathTensorHomAdjunction` is `DGBimoduleCat.tensorHomEquiv`. -/
@[simp] theorem pathTensorHomAdjunction_homEquiv
    (L : DGLocalSystem.{max u v} B a R) (N : DGLocalSystem.{max u v} B b R) :
    (pathTensorHomAdjunction B a b R).homEquiv L N =
      DGBimoduleCat.tensorHomEquiv (M := pathChainBimodule B a b R) L N := by
  rw [pathTensorHomAdjunction]; exact DGBimoduleCat.tensorInternalHomAdjunction_homEquiv L N

private def rightUnitorRightIso (M : DGLocalSystem.{max u v} B b R) :
    DGRightModuleCat.tensorBimoduleObj M
      (DGBimoduleCat.tensorUnit.{max u v} (loopChain_isDGAlgebra B b R)) ≅ M :=
  DGBimoduleCat.forgetToRightModuleCat.mapIso
    (DGBimoduleCat.tensorRightUnitor.{max u v} (isDGAlgebra_trivialGrading R)
      (loopChain_isDGAlgebra B b R) M.toScalarBimodule)

private def pathTensorTransportSelfIsoApp (M : DGLocalSystem.{max u v} B b R) :
    DGRightModuleCat.tensorBimoduleObj M (pathChainBimodule B b b R) ≅ M where
  hom := DGRightModuleCat.tensorBimoduleMap (𝟙 M) (pathChainDiagTensorUnitIso B b R).hom ≫
    (rightUnitorRightIso B b R M).hom
  inv := (rightUnitorRightIso B b R M).inv ≫
    DGRightModuleCat.tensorBimoduleMap (𝟙 M) (pathChainDiagTensorUnitIso B b R).inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (rightUnitorRightIso B b R M).hom,
      (rightUnitorRightIso B b R M).hom_inv_id, Category.id_comp,
      ← DGRightModuleCat.tensorBimoduleMap_comp, Category.id_comp,
      (pathChainDiagTensorUnitIso B b R).hom_inv_id, DGRightModuleCat.tensorBimoduleMap_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (DGRightModuleCat.tensorBimoduleMap (𝟙 M)
      (pathChainDiagTensorUnitIso B b R).inv), ← DGRightModuleCat.tensorBimoduleMap_comp,
      Category.id_comp, (pathChainDiagTensorUnitIso B b R).inv_hom_id,
      DGRightModuleCat.tensorBimoduleMap_id, Category.id_comp,
      (rightUnitorRightIso B b R M).inv_hom_id]

private theorem pathTensorTransportSelfIsoApp_hom_tmul (M : DGLocalSystem.{max u v} B b R)
    (m : M) (p : pathChainBimodule B b b R) :
    (pathTensorTransportSelfIsoApp B b R M).hom (tmul R (loopChainAlgebra B b R) m p) =
      op ((pathChainDiagBimoduleIso B b R).hom p) • m := by
  dsimp only [pathTensorTransportSelfIsoApp]; rw [DGRightModuleCat.comp_apply,
    DGRightModuleCat.tensorBimoduleMap_tmul, DGRightModuleCat.id_apply]
  refine (congrArg (fun k : DGBimoduleCat.tensorObj M.toScalarBimodule _ ⟶ _ ↦
      k (tmul R (loopChainAlgebra B b R) m ((pathChainDiagTensorUnitIso B b R).hom p)))
    (DGBimoduleCat.tensorRightUnitor_hom (isDGAlgebra_trivialGrading R)
      (loopChain_isDGAlgebra B b R) M.toScalarBimodule)).trans ?_
  rw [DGBimoduleCat.tensorRightUnitorHom_tmul, pathChainDiagTensorUnitIso_hom_down]

/-- Self-basepoint tensor transport along `pathChainBimodule B b b R` is naturally isomorphic to
`𝟭 (DGLocalSystem B b R)`. -/
def pathTensorTransportSelfIso :
    pathTensorTransport.{u, v, max u v} B b b R ≅ 𝟭 (DGLocalSystem.{max u v} B b R) :=
  NatIso.ofComponents (pathTensorTransportSelfIsoApp B b R) fun {M N} f ↦ by
    change DGRightModuleCat.tensorBimoduleMap f (𝟙 (pathChainBimodule B b b R)) ≫
        (pathTensorTransportSelfIsoApp B b R N).hom =
      (pathTensorTransportSelfIsoApp B b R M).hom ≫ f
    apply DGRightModuleCat.tensorBimoduleObj_hom_ext; intro m p
    rw [DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
      DGRightModuleCat.tensorBimoduleMap_tmul, DGBimoduleCat.id_apply,
      pathTensorTransportSelfIsoApp_hom_tmul, pathTensorTransportSelfIsoApp_hom_tmul, map_smul]

/-- Evaluating `(pathTensorTransportSelfIso B b R).hom.app M` on a pure tensor `m ⊗ p` acts by
`op ((pathChainDiagBimoduleIso B b R).hom p) • m`. -/
@[simp↓, grind =] theorem pathTensorTransportSelfIso_hom_app_tmul
    (M : DGLocalSystem.{max u v} B b R) (m : M) (p : pathChainBimodule B b b R) :
    (pathTensorTransportSelfIso B b R).hom.app M (tmul R (loopChainAlgebra B b R) m p) =
      op ((pathChainDiagBimoduleIso B b R).hom p) • m :=
  pathTensorTransportSelfIsoApp_hom_tmul B b R M m p

/-- Evaluating `(pathTensorTransportSelfIso B b R).inv.app M` on `m` tensors `m` with the image
of `1` under `(pathChainDiagBimoduleIso B b R).inv`. -/
@[simp↓, grind =] theorem pathTensorTransportSelfIso_inv_app_apply
    (M : DGLocalSystem.{max u v} B b R) (m : M) :
    (pathTensorTransportSelfIso B b R).inv.app M m =
      tmul R (loopChainAlgebra B b R) m ((pathChainDiagBimoduleIso B b R).inv 1) := by
  change ((rightUnitorRightIso B b R M).inv ≫ DGRightModuleCat.tensorBimoduleMap (𝟙 M)
    (pathChainDiagTensorUnitIso B b R).inv) m = _; rw [DGRightModuleCat.comp_apply]
  have hinv : (rightUnitorRightIso B b R M).inv m =
      tmul R (loopChainAlgebra B b R) m
        (DGBimoduleCat.tensorUnitEquiv.{max u v} (loopChain_isDGAlgebra B b R) 1) :=
    (congrArg (fun k : M.toScalarBimodule ⟶ _ ↦ k m)
      (DGBimoduleCat.tensorRightUnitor_inv (isDGAlgebra_trivialGrading R)
        (loopChain_isDGAlgebra B b R) M.toScalarBimodule)).trans
      (DGBimoduleCat.tensorRightUnitorInv_apply (isDGAlgebra_trivialGrading R)
        (loopChain_isDGAlgebra B b R) M.toScalarBimodule m)
  rw [hinv, DGRightModuleCat.tensorBimoduleMap_tmul, DGRightModuleCat.id_apply,
    pathChainDiagTensorUnitIso_inv_apply, DGBimoduleCat.tensorUnitEquiv_apply, ULift.down_up]

/-- Self-basepoint internal-Hom transport is naturally isomorphic to `𝟭 (DGLocalSystem B b R)`. -/
def pathHomTransportSelfIso :
    pathHomTransport.{u, v, max u v} B b b R ≅ 𝟭 (DGLocalSystem.{max u v} B b R) :=
  conjugateIsoEquiv (pathTensorHomAdjunction B b b R) Adjunction.id
    (pathTensorTransportSelfIso B b R).symm

/-- Evaluating `(pathHomTransportSelfIso B b R).hom.app M` on `f` evaluates `f` at the image of `1`
under `(pathChainDiagBimoduleIso B b R).inv`. -/
@[simp↓, grind =] theorem pathHomTransportSelfIso_hom_app_apply
    (M : DGLocalSystem.{max u v} B b R) (f : (pathChainBimodule B b b R).internalHomObj M) :
    (pathHomTransportSelfIso B b R).hom.app M f = f ((pathChainDiagBimoduleIso B b R).inv 1) := by
  rw [pathHomTransportSelfIso, pathTensorHomAdjunction, conjugateIsoEquiv_apply_hom,
    conjugateEquiv_adjunction_id, Iso.symm_hom, DGRightModuleCat.comp_apply,
    pathTensorTransportSelfIso_inv_app_apply,
    DGBimoduleCat.tensorInternalHomAdjunction_counit_app_tmul]

/-- Evaluating `((pathHomTransportSelfIso B b R).inv.app M m) p` yields
`op ((pathChainDiagBimoduleIso B b R).hom p) • m`. -/
@[simp↓, grind =] theorem pathHomTransportSelfIso_inv_app_apply
    (M : DGLocalSystem.{max u v} B b R) (m : M) (p : pathChainBimodule B b b R) :
    ((pathHomTransportSelfIso B b R).inv.app M m) p =
      op ((pathChainDiagBimoduleIso B b R).hom p) • m := by
  rw [pathHomTransportSelfIso, pathTensorHomAdjunction, conjugateIsoEquiv_apply_inv]
  have h1 : (conjugateEquiv Adjunction.id
      (DGBimoduleCat.tensorInternalHomAdjunction (M := pathChainBimodule B b b R))
      (pathTensorTransportSelfIso B b R).symm.inv).app M =
      (DGBimoduleCat.tensorInternalHomAdjunction (M := pathChainBimodule B b b R)).unit.app M ≫
        (pathChainBimodule B b b R).internalHom.map
          ((pathTensorTransportSelfIso B b R).hom.app M) := by
    simp [conjugateEquiv, mateEquiv, Adjunction.id]
  rw [h1, DGRightModuleCat.comp_apply, DGBimoduleCat.internalHom_map_apply]
  exact (congrArg ((pathTensorTransportSelfIso B b R).hom.app M)
    (DGBimoduleCat.tensorInternalHomAdjunction_unit_app_apply_apply
      (M := pathChainBimodule B b b R) M m p)).trans
    (pathTensorTransportSelfIso_hom_app_tmul B b R M m p)

private def pathTensorTransportConcatHomApp (M : DGLocalSystem.{uM} B a R) :
    DGRightModuleCat.tensorBimoduleObj
      (DGRightModuleCat.tensorBimoduleObj M (pathChainBimodule B a b R))
      (pathChainBimodule B b c R) ⟶
        DGRightModuleCat.tensorBimoduleObj M (pathChainBimodule B a c R) :=
  (DGBimoduleCat.tensorAssoc M.toScalarBimodule
    (pathChainBimodule B a b R) (pathChainBimodule B b c R)).hom.val ≫
    DGRightModuleCat.tensorBimoduleMap (𝟙 M) (pathChainConcat B a b c R)

attribute [local instance 50] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule in
private theorem pathTensorTransportConcatHomApp_tmul (M : DGLocalSystem.{uM} B a R)
    (m : M) (p : pathChainBimodule B a b R) (q : pathChainBimodule B b c R) :
    pathTensorTransportConcatHomApp B a b c R M
      (tmul R (loopChainAlgebra B b R) (tmul R (loopChainAlgebra B a R) m p) q) =
      tmul R (loopChainAlgebra B a R) m
        (pathChainConcat B a b c R (tmul R (loopChainAlgebra B b R) p q)) := by
  dsimp only [pathTensorTransportConcatHomApp]; rw [DGRightModuleCat.comp_apply]
  refine (congrArg (DGRightModuleCat.tensorBimoduleMap (𝟙 M) (pathChainConcat B a b c R))
    (DGBimoduleCat.tensorAssoc_hom_tmul M.toScalarBimodule
      (pathChainBimodule B a b R) (pathChainBimodule B b c R) m p q)).trans ?_
  rw [DGRightModuleCat.tensorBimoduleMap_tmul, DGRightModuleCat.id_apply]

/-- Lax composition natural transformation for `pathTensorTransport` induced by `tensorAssoc` and
`pathChainConcat B a b c R`. -/
def pathTensorTransportConcatHom :
    pathTensorTransport.{u, v, uM} B a b R ⋙
        pathTensorTransport.{u, v, max uM (max u v)} B b c R ⟶
      pathTensorTransport.{u, v, uM} B a c R where
  app := pathTensorTransportConcatHomApp B a b c R
  naturality {M N} f := by
    change DGRightModuleCat.tensorBimoduleMap
          (DGRightModuleCat.tensorBimoduleMap f (𝟙 (pathChainBimodule B a b R)))
          (𝟙 (pathChainBimodule B b c R)) ≫ pathTensorTransportConcatHomApp B a b c R N =
      pathTensorTransportConcatHomApp B a b c R M ≫
        DGRightModuleCat.tensorBimoduleMap f (𝟙 (pathChainBimodule B a c R))
    apply DGRightModuleCat.tensorBimoduleObj_hom_ext; intro z q
    induction z using BalancedTensorProduct.induction_on with
    | ha x y hx hy => rw [add_tmul, map_add, map_add, hx, hy]
    | ht m p =>
      rw [DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
        DGRightModuleCat.tensorBimoduleMap_tmul, DGBimoduleCat.id_apply,
        DGRightModuleCat.tensorBimoduleMap_tmul, DGBimoduleCat.id_apply,
        pathTensorTransportConcatHomApp_tmul, pathTensorTransportConcatHomApp_tmul,
        DGRightModuleCat.tensorBimoduleMap_tmul, DGBimoduleCat.id_apply]

attribute [local instance 50] BalancedTensorProduct.rightModule in
/-- Evaluating `(pathTensorTransportConcatHom B a b c R).app M` on `(m ⊗ p) ⊗ q` concatenates `p`
and `q` via `pathChainConcat B a b c R`. -/
@[simp↓, grind =] theorem pathTensorTransportConcatHom_app_tmul (M : DGLocalSystem.{uM} B a R)
    (m : M) (p : pathChainBimodule B a b R) (q : pathChainBimodule B b c R) :
    (pathTensorTransportConcatHom B a b c R).app M
        (tmul R (loopChainAlgebra B b R) (tmul R (loopChainAlgebra B a R) m p) q) =
      tmul R (loopChainAlgebra B a R) m
        (pathChainConcat B a b c R (tmul R (loopChainAlgebra B b R) p q)) :=
  pathTensorTransportConcatHomApp_tmul B a b c R M m p q

end DiagonalAndTransport

section ConcatenationQuasiIso
universe u v
section General
variable (B : Type u) [TopologicalSpace B] (a b c : B) (R : Type v) [CommRing R]

/-- `pathChainConcat B b b c R` factors through `pathChainDiagTensorUnitIso` and
`DGBimoduleCat.tensorLeftUnitor`. -/
theorem pathChainConcat_diag_eq :
    pathChainConcat B b b c R =
      DGBimoduleCat.tensorMap (pathChainDiagTensorUnitIso B b R).hom
          (𝟙 (pathChainBimodule B b c R)) ≫
        (DGBimoduleCat.tensorLeftUnitor.{max u v} (loopChain_isDGAlgebra B b R)
          (loopChain_isDGAlgebra B c R) (pathChainBimodule B b c R)).hom := by
  apply DGBimoduleCat.tensorObj_hom_ext; intro m n
  rw [DGBimoduleCat.comp_apply, DGBimoduleCat.tensorMap_tmul, DGBimoduleCat.id_apply,
    DGBimoduleCat.tensorLeftUnitor_hom, DGBimoduleCat.tensorLeftUnitorHom_tmul,
    pathChainConcat_tmul, pathChainDiagTensorUnitIso_hom_down]
  induction m using cubicalChainModule.induction_on with
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
  | lof p cm =>
    induction n using cubicalChainModule.induction_on with
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | lof q cn =>
      rw [cubicalChainPairing_lof_lof, pathChainDiagBimoduleIso_hom_lof,
        lof_smul_cubicalChainModuleLof]; congr 1
      rw [NormalizedCubicalChain.leftAct_def,
        map_crossProduct_id_right R
          ((MoorePathBetween.loopHomeomorph b).symm :
            C(MoorePathBetween B b b, MooreLoopSpace B b)) cm cn,
        ← LinearMap.comp_apply (NormalizedCubicalChain.map R (leftActMap _ _) (p + q)),
        ← NormalizedCubicalChain.map_comp]
      exact congrArg (fun k ↦ NormalizedCubicalChain.map R k (p + q) _)
        (ContinuousMap.ext fun ⟨γ, δ⟩ ↦ MoorePathBetween.ext (by simp))

/-- Diagonal concatenation `pathChainConcat B b b c R` is an isomorphism in `DGBimoduleCat`. -/
scoped instance instIsIsoPathChainConcatDiag : IsIso (pathChainConcat B b b c R) := by
  rw [pathChainConcat_diag_eq]
  have : IsIso (DGBimoduleCat.tensorMap (pathChainDiagTensorUnitIso B b R).hom
      (𝟙 (pathChainBimodule B b c R))) :=
    ((DGBimoduleCat.tensorFunctor.flip.obj (pathChainBimodule B b c R)).mapIso
      (pathChainDiagTensorUnitIso B b R)).isIso_hom
  infer_instance

/-- Diagonal path-bimodule concatenation is a quasi-isomorphism of right DG modules. -/
theorem isQuasiIso_pathChainConcat_diag : DGRightModuleCat.IsQuasiIso
    (DGBimoduleCat.forgetToRightModuleCat.map (pathChainConcat B b b c R)) := by
  simpa only [DGRightModule.HomotopyEquiv.ofIso_hom, Functor.mapIso_hom, asIso_hom] using
    (DGRightModule.HomotopyEquiv.ofIso (DGBimoduleCat.forgetToRightModuleCat.mapIso
      (asIso (pathChainConcat B b b c R)))).isQuasiIso_hom

variable {B a b c}

/-- Prepending `γ : MoorePathBetween B a b` in the first tensor factor intertwines
`pathChainConcat B a b c R` with `pathChainConcat B b b c R` and `pathChainPrepend R γ c`. -/
theorem tensorBimoduleMap_pathChainPrepend_comp_pathChainConcat
    (γ : MoorePathBetween B a b) (c : B) :
    DGRightModuleCat.tensorBimoduleMap (pathChainPrepend R γ b)
          (𝟙 (pathChainBimodule B b c R)) ≫ (pathChainConcat B a b c R).val =
      (pathChainConcat B b b c R).val ≫ pathChainPrepend R γ c := by
  apply DGRightModuleCat.tensorBimoduleObj_hom_ext; intro m n
  let cab : DGRightModuleCat.tensorBimoduleObj (pathChainLocalSystem R a b)
      (pathChainBimodule B b c R) ⟶ pathChainLocalSystem R a c := (pathChainConcat B a b c R).val
  let cbb : DGRightModuleCat.tensorBimoduleObj (pathChainLocalSystem R b b)
      (pathChainBimodule B b c R) ⟶ pathChainLocalSystem R b c := (pathChainConcat B b b c R).val
  change (DGRightModuleCat.tensorBimoduleMap (pathChainPrepend R γ b)
    (𝟙 (pathChainBimodule B b c R)) ≫ cab) _ = (cbb ≫ pathChainPrepend R γ c) _
  rw [DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
    DGRightModuleCat.tensorBimoduleMap_tmul, DGBimoduleCat.id_apply,
    show cab _ = _ from pathChainConcat_tmul (pathChainPrepend R γ b m) n,
    show cbb _ = _ from pathChainConcat_tmul m n, pathChainPrepend_apply, pathChainPrepend_apply]
  clear cab cbb
  induction m using cubicalChainModule.induction_on with
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply, map_add]
  | lof p cm =>
    induction n using cubicalChainModule.induction_on with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | lof q cn =>
      rw [cubicalChainModuleLinearMap_lof, cubicalChainPairing_lof_lof,
        cubicalChainPairing_lof_lof, cubicalChainModuleLinearMap_lof]; congr 1
      rw [map_crossProduct_id_right R (γ.prepend b) cm cn,
        ← LinearMap.comp_apply (NormalizedCubicalChain.map R _ (p + q)),
        ← LinearMap.comp_apply (NormalizedCubicalChain.map R (γ.prepend c) (p + q)),
        ← NormalizedCubicalChain.map_comp, ← NormalizedCubicalChain.map_comp]
      exact congrArg (fun k ↦ NormalizedCubicalChain.map R k (p + q) _)
        (ContinuousMap.ext fun ⟨δ, η⟩ ↦ MoorePathBetween.ext (by simp [MoorePath.trans_assoc]))

/-- Given a Moore path `γ : MoorePathBetween B a b`, path-bimodule concatenation
`pathChainConcat B a b c R` assembles into a right `C_*(Ω_c B; R)`-linear homotopy equivalence. -/
def pathChainConcatHomotopyEquiv (γ : MoorePathBetween B a b) (c : B) :
    DGRightModule.HomotopyEquiv
      (DGRightModuleCat.tensorBimoduleObj (pathChainLocalSystem R a b) (pathChainBimodule B b c R))
      (pathChainLocalSystem R a c) :=
  let e₁ := (pathChainPrependHomotopyEquiv R γ b).tensorBimodule (pathChainBimodule B b c R)
  let i₂ : DGRightModuleCat.tensorBimoduleObj (pathChainLocalSystem R b b)
      (pathChainBimodule B b c R) ≅ pathChainLocalSystem R b c :=
    DGBimoduleCat.forgetToRightModuleCat.mapIso (asIso (pathChainConcat B b b c R))
  let e₂ := DGRightModule.HomotopyEquiv.ofIso i₂
  let e₃ := pathChainPrependHomotopyEquiv R γ c
  let cab : DGRightModuleCat.tensorBimoduleObj (pathChainLocalSystem R a b)
      (pathChainBimodule B b c R) ⟶ pathChainLocalSystem R a c := (pathChainConcat B a b c R).val
  (e₁.symm.trans (e₂.trans e₃)).ofHomotopy (f := cab)
    ⟨(e₁.toHomotopyInvHom.compRight cab).cochain, fun z ↦ by
      have heq : (e₁.symm.trans (e₂.trans e₃)).hom = (e₁.inv ≫ e₁.hom) ≫ cab := by
        have he₂ : e₂.hom = (pathChainConcat B b b c R).val :=
          DGRightModule.HomotopyEquiv.ofIso_hom i₂
        rw [DGRightModule.HomotopyEquiv.trans_hom, DGRightModule.HomotopyEquiv.symm_hom,
          DGRightModule.HomotopyEquiv.trans_hom, he₂,
          DGRightModule.HomotopyEquiv.tensorBimodule_hom, pathChainPrependHomotopyEquiv_hom,
          pathChainPrependHomotopyEquiv_hom, Category.assoc,
          ← tensorBimoduleMap_pathChainPrepend_comp_pathChainConcat R γ c]
      exact ((e₁.toHomotopyInvHom.compRight cab).comm z).trans (by rw [← heq, Category.id_comp])⟩

/-- The forward morphism of `pathChainConcatHomotopyEquiv R γ c` is
`(pathChainConcat B a b c R).val`. -/
@[simp, grind =] theorem pathChainConcatHomotopyEquiv_hom (γ : MoorePathBetween B a b) (c : B) :
    (pathChainConcatHomotopyEquiv R γ c).hom = (pathChainConcat B a b c R).val :=
  DGRightModule.HomotopyEquiv.ofHomotopy_hom _ _

/-- On path-connected spaces, `pathChainConcat B a b c R` is a right-module homotopy equivalence. -/
theorem nonempty_pathChainConcatHomotopyEquiv [PathConnectedSpace B] :
    ∃ e : DGRightModule.HomotopyEquiv
      (DGRightModuleCat.tensorBimoduleObj (pathChainLocalSystem R a b) (pathChainBimodule B b c R))
      (pathChainLocalSystem R a c), e.hom = (pathChainConcat B a b c R).val :=
  let p := PathConnectedSpace.somePath a b
  ⟨pathChainConcatHomotopyEquiv R
    ⟨p.toMoorePath, p.source_toMoorePath, p.target_toMoorePath⟩ c,
    pathChainConcatHomotopyEquiv_hom R _ c⟩

/-- `pathChainConcat B a b c R` is a quasi-isomorphism if `Nonempty (MoorePathBetween B a b)`. -/
theorem isQuasiIso_pathChainConcat_of_nonempty (hab : Nonempty (MoorePathBetween B a b)) :
    DGRightModuleCat.IsQuasiIso (pathChainConcat B a b c R).val :=
  let ⟨γ⟩ := hab
  pathChainConcatHomotopyEquiv_hom R γ c ▸ (pathChainConcatHomotopyEquiv R γ c).isQuasiIso_hom

/-- `pathChainConcat B a b c R` is a quasi-isomorphism on path-connected spaces. -/
theorem isQuasiIso_pathChainConcat [PathConnectedSpace B] :
    DGRightModuleCat.IsQuasiIso (pathChainConcat B a b c R).val :=
  let p := PathConnectedSpace.somePath a b
  isQuasiIso_pathChainConcat_of_nonempty R
    ⟨⟨p.toMoorePath, p.source_toMoorePath, p.target_toMoorePath⟩⟩

end General

section DisconnectedSharpness
variable (R : Type v) [CommRing R]

/-- In the discrete space `Bool`, there are no Moore paths from `false` to `true`. -/
scoped instance instIsEmptyMoorePathBetweenBoolFalseTrue :
    IsEmpty (MoorePathBetween Bool false true) where
  false γ := by
    have hconn : _root_.IsPreconnected (Set.univ : Set ℝ≥0) := by
      rw [← Set.Ici_zero_eq_univ]; exact isPreconnected_Ici
    have h0 := hconn.constant (Y := Bool) γ.toMoorePath.continuous.continuousOn
      (Set.mem_univ (0 : ℝ≥0)) (Set.mem_univ γ.toMoorePath.length)
    rw [← MoorePath.source_def, ← MoorePath.target_def, γ.source, γ.target] at h0
    exact Bool.false_ne_true h0

private theorem subsingleton_cubicalChainModule_of_isEmpty {X G : Type*} [TopologicalSpace X]
    [IsEmpty X] : Subsingleton (cubicalChainModule X G R) where
  allEq _ _ := (cubicalChainModuleEquiv X G R).injective <| by
    have (n : ℕ) : Subsingleton (NormalizedCubicalChain X R n) := by
      have : IsEmpty (SingularCube X n) := ⟨fun c ↦ isEmptyElim (c 0)⟩
      infer_instance
    exact Subsingleton.elim _ _

/-- Because `MoorePathBetween Bool false true` is empty, the domain of
`pathChainConcat Bool false true false R` is subsingleton. -/
theorem subsingleton_tensor_pathChainBimodule_bool :
    Subsingleton (DGBimoduleCat.tensorObj (pathChainBimodule Bool false true R)
      (pathChainBimodule Bool true false R)) :=
  have := subsingleton_cubicalChainModule_of_isEmpty (X := MoorePathBetween Bool false true)
    (G := MooreLoopSpace Bool true) R
  inferInstance

private theorem not_isQuasiIso_of_subsingleton_left {R' A' : Type*} [CommRing R'] [Ring A']
    [Algebra R' A'] {𝒜' : ℤ → Submodule R' A'} [GradedAlgebra 𝒜'] {d' : A' →ₗ[R'] A'}
    {hA' : IsDGAlgebra 𝒜' d'} {M N : DGRightModuleCat hA'} (f : M ⟶ N) [Subsingleton M] (c₀ : N)
    (hc₀ : N.differential c₀ = 0) (hnb : ∀ v : N, N.differential v ≠ c₀) :
    ¬ DGRightModuleCat.IsQuasiIso f := fun hqi ↦ by
  obtain ⟨u, v, _, huv⟩ := (DGRightModuleHom.isQuasiIso_iff_forall_exists f).mp hqi 0 c₀
    (map_zero _) (by rw [map_zero, hc₀])
  rw [Subsingleton.elim u 0, map_zero, zero_add] at huv; exact hnb v huv

/-- Disconnected sharpness on `Bool`: over `[Nontrivial R]`,
`pathChainConcat Bool false true false R` is not a quasi-isomorphism. -/
theorem not_isQuasiIso_pathChainConcat_bool [Nontrivial R] :
    ¬ DGRightModuleCat.IsQuasiIso (pathChainConcat Bool false true false R).val := by
  have : Subsingleton ((DGBimoduleCat.tensorObj (pathChainBimodule Bool false true R)
      (pathChainBimodule Bool true false R)).toDGRightModuleCat) :=
    subsingleton_tensor_pathChainBimodule_bool R
  let c₀ : pathChainBimodule Bool false false R :=
    cubicalChainModuleLof (MoorePathBetween Bool false false) (MooreLoopSpace Bool false) R 0
      (NormalizedCubicalChain.ofCube _ R (SingularCube.point (MoorePathBetween.loopHomeomorph _ 1)))
  refine not_isQuasiIso_of_subsingleton_left
    (M := (DGBimoduleCat.tensorObj (pathChainBimodule Bool false true R)
      (pathChainBimodule Bool true false R)).toDGRightModuleCat)
    (N := (pathChainBimodule Bool false false R).toDGRightModuleCat)
    (pathChainConcat Bool false true false R).val c₀ (cubicalChainModuleDifferential_lof_zero _)
    fun v hv ↦ ?_
  have haug := congrArg (cubicalChainModuleAugmentation _ (MooreLoopSpace Bool false) R) hv
  rw [cubicalChainModuleAugmentation_differential, cubicalChainModuleAugmentation_lof_zero,
    NormalizedCubicalChain.augment_ofCube] at haug
  exact zero_ne_one haug

end DisconnectedSharpness
end ConcatenationQuasiIso
end PaperLib.DGLocalSystem
end
