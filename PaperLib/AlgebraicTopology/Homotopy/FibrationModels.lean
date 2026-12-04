/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.Topology.PathSpace.Moore.From

import TauCeti.AlgebraicTopology.DGLocalSystem.Transport

/-!
# Canonical Product and Based-Path Fibration DG Local System Models

Computes the lifting and fibration differential graded local systems of two canonical fibrations
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Product projection `ContinuousMap.fst : C(B × F, B)`**: under
  `TauCeti.MooreLiftingFunction.fst F`, loops act trivially
  (`PaperLib.MooreLiftingFunction.fst_fiberAct`), yielding
  `PaperLib.AlgebraicTopology.fstLiftingLocalSystemIso` onto
  `PaperLib.AlgebraicTopology.normalizedCubicalChainDGRightModule F R` restricted along
  `TauCeti.loopChainAugmentation B b R`, together with the transport quasi-isomorphism
  `PaperLib.AlgebraicTopology.isQuasiIso_fstFibrationLocalSystemHom`.
- **Based Moore path evaluation `TauCeti.MoorePathFrom.endpoint B b : C(P_b B, B)`**:
  `PaperLib.MoorePathFrom.endpointLiftingFunction` is transitive and induces
  `PaperLib.AlgebraicTopology.pathFromLiftingLocalSystemIso` onto the regular differential graded
  right module `C_*(Ω_b B; R)`, together with the transport quasi-isomorphism
  `PaperLib.AlgebraicTopology.isQuasiIso_pathFromFibrationLocalSystemHom`.

## Main definitions

* `PaperLib.AlgebraicTopology.cubicalChainModuleIso`: isomorphism of DG right modules of cubical
  chains induced by a `G`-equivariant homeomorphism.
* `PaperLib.AlgebraicTopology.cubicalChainModuleSelfIso`: canonical isomorphism between the self
  cubical chain module `C_*(G; R)` and the regular DG right module of `G`.
* `PaperLib.AlgebraicTopology.normalizedCubicalChainDGRightModule`,
  `PaperLib.AlgebraicTopology.normalizedCubicalChainDGRightModuleEquiv`: normalized cubical chains
  of a space `F` viewed as a DG right module over the trivially graded ground ring `R`.
* `PaperLib.AlgebraicTopology.fstFiberHomeomorph`,
  `PaperLib.AlgebraicTopology.fstLiftingLocalSystemIso`,
  `PaperLib.AlgebraicTopology.fstFibrationLocalSystemHom`: fibre identification, lifting local
  system isomorphism, and comparison morphism for the product projection `B × F → B`.
* `PaperLib.MoorePathFrom.liftPath`, `PaperLib.MoorePathFrom.endpointLiftingFunction`,
  `PaperLib.MoorePathFrom.endpointFiberHomeomorph`: canonical concatenation lifting function and
  loop-space fibre identification for the based Moore path fibration `P_b B → B`.
* `PaperLib.AlgebraicTopology.pathFromLiftingLocalSystemModuleIso`,
  `PaperLib.AlgebraicTopology.pathFromLiftingLocalSystemIso`,
  `PaperLib.AlgebraicTopology.pathFromFibrationLocalSystemHom`: lifting local system isomorphisms
  onto the regular local system `C_*(Ω_b B; R)` and comparison morphism for `P_b B → B`.

## Main results

* `PaperLib.NormalizedCubicalChain.map_fst_crossProduct_zero`,
  `PaperLib.NormalizedCubicalChain.map_fst_crossProduct_succ`: projection of cubical cross products
  onto the first factor in zero and positive degrees.
* `PaperLib.AlgebraicTopology.op_smul_cubicalChainModule_of_trivial`: trivial monoid actions on
  cubical chains act through the cubical chain augmentation.
* `PaperLib.AlgebraicTopology.cubicalChainModuleIso_hom`,
  `PaperLib.AlgebraicTopology.cubicalChainModuleIso_inv`,
  `PaperLib.AlgebraicTopology.cubicalChainModuleSelfIso_hom_apply`,
  `PaperLib.AlgebraicTopology.cubicalChainModuleSelfIso_inv_apply`,
  `PaperLib.AlgebraicTopology.normalizedCubicalChainDGRightModuleEquiv_op_smul`,
  `PaperLib.AlgebraicTopology.normalizedCubicalChainDGRightModuleEquiv_differential`,
  `PaperLib.AlgebraicTopology.mem_normalizedCubicalChainDGRightModule_grading`: algebraic and
  differential evaluation API for cubical chain module models.
* `PaperLib.MooreLiftingFunction.fst_fiberAct`,
  `PaperLib.AlgebraicTopology.fstFiberHomeomorph_apply`,
  `PaperLib.AlgebraicTopology.fstFiberHomeomorph_symm_apply`,
  `PaperLib.AlgebraicTopology.restrictScalarsEquiv_fstLiftingLocalSystemIso_hom_apply`,
  `PaperLib.AlgebraicTopology.fstFibrationLocalSystemHom_def`,
  `PaperLib.AlgebraicTopology.isQuasiIso_fstFibrationLocalSystemHom`: triviality of loop actions
  and the product fibration quasi-isomorphism.
* `PaperLib.MoorePathFrom.toMoorePath_liftPath_apply`, `PaperLib.MoorePathFrom.length_liftPath`,
  `PaperLib.MoorePathFrom.source_liftPath`, `PaperLib.MoorePathFrom.map_liftPath`,
  `PaperLib.MoorePathFrom.endpointLiftingFunction_lift`,
  `PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction`,
  `PaperLib.MoorePathFrom.endpointFiberHomeomorph_toMoorePath`,
  `PaperLib.MoorePathFrom.endpointFiberHomeomorph_symm_toMoorePath`,
  `PaperLib.MoorePathFrom.endpointFiberHomeomorph_fiberAct`,
  `PaperLib.AlgebraicTopology.pathFromLiftingLocalSystemIso_hom_lof`,
  `PaperLib.AlgebraicTopology.pathFromFibrationLocalSystemHom_def`,
  `PaperLib.AlgebraicTopology.isQuasiIso_pathFromFibrationLocalSystemHom`: transitivity,
  right-multiplication equivariance, and the based Moore path fibration quasi-isomorphism.

## References

* J. F. Adams, *On the cobar construction* (1956), Proc. Natl. Acad. Sci. U.S.A 42, 409-412,
  doi:10.1073/pnas.42.7.409, MR79266.
* G. W. Whitehead, *Elements of Homotopy Theory* (1978), Graduate Texts in Mathematics 61, Chapter
  I, doi:10.1007/978-1-4612-6318-0, ISBN 0-387-90336-4, MR516508.
* J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology* (2001), Graduate Studies in
  Mathematics 35, Chapter 6, doi:10.1090/gsm/035, ISBN 0-8218-2160-1, MR1841974.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory* (2001), Graduate Texts in
  Mathematics 205, Part I, §§3–6, doi:10.1007/978-1-4613-0105-9, ISBN 0-387-95068-0, MR1802847.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, §4.3,
  ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

DG local system, Moore lifting function, Moore path space, cubical chains, fibration,
quasi-isomorphism
-/

public section

noncomputable section

namespace PaperLib

/-! ### Projection of cubical cross products -/

namespace NormalizedCubicalChain

open ContinuousMap TauCeti TauCeti.NormalizedCubicalChain

/-- Projecting the cubical cross product with a `0`-chain onto the first factor scales by the
augmentation of the second factor. -/
theorem map_fst_crossProduct_zero {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CommRing R] {p : ℕ}
    (a : NormalizedCubicalChain X R p) (b : NormalizedCubicalChain Y R 0) :
    map R (ContinuousMap.fst : C(X × Y, X)) p (crossProduct X Y R p 0 a b) =
      augment Y R b • a := by
  have hfst : (ContinuousMap.fst : C(X × Y, X)) =
      (ContinuousMap.fst : C(X × Unit, X)).comp ((ContinuousMap.id X).prodMap (.const Y ())) :=
    ContinuousMap.ext fun _ ↦ rfl
  have hpunit :
      (ContinuousMap.fst : C(X × Unit, X)).comp (.prodMk (.id X) (.const X ())) = .id X :=
    ContinuousMap.ext fun _ ↦ rfl
  change map R (ContinuousMap.fst : C(X × Y, X)) (p + 0) (crossProduct X Y R p 0 a b) = _
  rw [hfst, map_comp, LinearMap.comp_apply, map_crossProduct R (.id X) (.const Y ()) a b, map_id,
    LinearMap.id_apply, map_const_zero, map_smul, map_smul]
  have hpt := crossProduct_point_right R a ()
  rw [cast_rfl] at hpt
  change _ • map R (ContinuousMap.fst : C(X × Unit, X)) p (crossProduct X Unit R p 0 a _) = _
  rw [hpt, ← LinearMap.comp_apply, ← map_comp, hpunit, map_id, LinearMap.id_apply]

/-- Projecting the cubical cross product with a positive-degree chain onto the first factor
vanishes in normalized cubical chains. -/
theorem map_fst_crossProduct_succ {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CommRing R] {p k : ℕ}
    (a : NormalizedCubicalChain X R p) (b : NormalizedCubicalChain Y R (k + 1)) :
    map R (ContinuousMap.fst : C(X × Y, X)) (p + (k + 1))
      (crossProduct X Y R p (k + 1) a b) = 0 := by
  have hfst : (ContinuousMap.fst : C(X × Y, X)) =
      (ContinuousMap.fst : C(X × Unit, X)).comp ((ContinuousMap.id X).prodMap (.const Y ())) :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hfst, map_comp, LinearMap.comp_apply, map_crossProduct, map_const_succ, LinearMap.zero_apply,
    map_zero, map_zero]

end NormalizedCubicalChain

/-! ### Cubical chain DG module models -/

namespace AlgebraicTopology

open CategoryTheory ContinuousMap MulOpposite TauCeti
open scoped NNReal

section CubicalModels

universe u

/-- When `G` acts trivially on `Y`, `C^□_*(G; R)` acts through `cubicalChainAugmentation G R`. -/
theorem op_smul_cubicalChainModule_of_trivial {Y G R : Type*} [TopologicalSpace Y] [Monoid G]
    [TopologicalSpace G] [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y] [CommRing R]
    (htriv : ∀ (g : G) (y : Y), op g • y = y) (a : normalizedCubicalChainAlgebra G R)
    (m : cubicalChainModule Y G R) : op a • m = cubicalChainAugmentation G R a • m := by
  have hact : actMap Y G = ContinuousMap.fst := ContinuousMap.ext fun x ↦ by simp [htriv]
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' => rw [smul_add, smul_add, hm, hm']
  | lof p c =>
    induction a using DirectSum.induction_on with
    | zero => rw [MulOpposite.op_zero, zero_smul, map_zero, zero_smul]
    | add a a' ha ha' => rw [MulOpposite.op_add, add_smul, map_add, add_smul, ha, ha']
    | of q z =>
      rw [← DirectSum.lof_eq_of R, op_lof_smul_cubicalChainModuleLof, cubicalChainAugmentation_lof]
      rcases q with _ | k
      · rw [cubicalChainAugmentLof_zero, TauCeti.NormalizedCubicalChain.act_def, hact]
        change cubicalChainModuleLof Y G R p (TauCeti.NormalizedCubicalChain.map R
          ContinuousMap.fst p (TauCeti.NormalizedCubicalChain.crossProduct Y G R p 0 c z)) = _
        rw [PaperLib.NormalizedCubicalChain.map_fst_crossProduct_zero, map_smul]
      · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero k), zero_smul,
          TauCeti.NormalizedCubicalChain.act_def, hact,
          PaperLib.NormalizedCubicalChain.map_fst_crossProduct_succ, map_zero]

/-- An equivariant homeomorphism induces an isomorphism of DG right modules of cubical chains. -/
def cubicalChainModuleIso {Y Y' : Type u} {G : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    [Monoid G] [TopologicalSpace G] [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y]
    [MulAction Gᵐᵒᵖ Y'] [ContinuousSMul Gᵐᵒᵖ Y'] (R : Type*) [CommRing R] (e : Y ≃ₜ Y')
    (he : ∀ (g : G) (y : Y), e (op g • y) = op g • e y) :
    cubicalChainModuleDG Y G R ≅ cubicalChainModuleDG Y' G R where
  hom := cubicalChainModuleMap R (e : C(Y, Y')) he
  inv := cubicalChainModuleMap R (e.symm : C(Y', Y)) fun g y' ↦ e.injective <| by
    change e (e.symm (op g • y')) = e (op g • e.symm y')
    rw [e.apply_symm_apply, he g (e.symm y'), e.apply_symm_apply]
  hom_inv_id := by
    rw [← cubicalChainModuleMap_comp, ← cubicalChainModuleMap_id]
    congr 1; ext x; exact e.symm_apply_apply x
  inv_hom_id := by
    rw [← cubicalChainModuleMap_comp, ← cubicalChainModuleMap_id]
    congr 1; ext y; exact e.apply_symm_apply y

/-- The forward morphism of `cubicalChainModuleIso R e he` is `cubicalChainModuleMap R e he`. -/
@[simp, grind =]
theorem cubicalChainModuleIso_hom {Y Y' : Type u} {G : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y'] [Monoid G] [TopologicalSpace G] [ContinuousMul G] [MulAction Gᵐᵒᵖ Y]
    [ContinuousSMul Gᵐᵒᵖ Y] [MulAction Gᵐᵒᵖ Y'] [ContinuousSMul Gᵐᵒᵖ Y'] (R : Type*) [CommRing R]
    (e : Y ≃ₜ Y') (he : ∀ (g : G) (y : Y), e (op g • y) = op g • e y) :
    (cubicalChainModuleIso R e he).hom = cubicalChainModuleMap R (e : C(Y, Y')) he := by
  rfl

/-- The inverse morphism of `cubicalChainModuleIso R e he` is induced by `e.symm`. -/
@[simp, grind =]
theorem cubicalChainModuleIso_inv {Y Y' : Type u} {G : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y'] [Monoid G] [TopologicalSpace G] [ContinuousMul G] [MulAction Gᵐᵒᵖ Y]
    [ContinuousSMul Gᵐᵒᵖ Y] [MulAction Gᵐᵒᵖ Y'] [ContinuousSMul Gᵐᵒᵖ Y'] (R : Type*) [CommRing R]
    (e : Y ≃ₜ Y') (he : ∀ (g : G) (y : Y), e (op g • y) = op g • e y) :
    (cubicalChainModuleIso R e he).inv = cubicalChainModuleMap R (e.symm : C(Y', Y))
      (fun g y' ↦ e.injective <| by
        change e (e.symm (op g • y')) = e (op g • e.symm y')
        rw [e.apply_symm_apply, he g (e.symm y'), e.apply_symm_apply]) := by
  rfl

/-- `cubicalChainModuleDG G G R` is isomorphic to the regular right DG module of `G`. -/
def cubicalChainModuleSelfIso (G R : Type*) [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    [CommRing R] : cubicalChainModuleDG G G R ≅
      DGRightModuleCat.of (cubicalChain_isDGAlgebra G R).isDGRightModule :=
  DGRightModuleCat.isoMk (M := cubicalChainModuleDG G G R)
    (N := DGRightModuleCat.of (cubicalChain_isDGAlgebra G R).isDGRightModule)
    { toFun := cubicalChainModuleEquiv G G R, invFun := (cubicalChainModuleEquiv G G R).symm,
      map_add' := map_add _, left_inv := (cubicalChainModuleEquiv G G R).left_inv,
      right_inv := (cubicalChainModuleEquiv G G R).right_inv,
      map_smul' := fun a m ↦ by
        have hact : actMap G G = mulMap G := ContinuousMap.ext fun x ↦ by simp
        rw [RingHom.id_apply, ← op_unop a]
        induction m using cubicalChainModule.induction_on with
        | add m m' hm hm' => rw [smul_add, map_add, hm, hm', map_add, smul_add]
        | lof p c =>
          induction a.unop using DirectSum.induction_on with
          | zero => rw [MulOpposite.op_zero, zero_smul, map_zero, zero_smul]
          | add b b' hb hb' => rw [MulOpposite.op_add, add_smul, map_add, hb, hb', add_smul]
          | of q z =>
            rw [← DirectSum.lof_eq_of R, op_lof_smul_cubicalChainModuleLof,
              cubicalChainModuleEquiv_lof, cubicalChainModuleEquiv_lof, op_smul_eq_mul,
              cubicalChainLof_mul, TauCeti.NormalizedCubicalChain.act_def,
              TauCeti.NormalizedCubicalChain.mul_def, hact] }
    (fun _ _ ↦ mem_cubicalChainModuleGrading)
    (fun x ↦ (cubicalChainModuleEquiv_differential x).symm)

/-- Evaluating the forward map of `cubicalChainModuleSelfIso G R` gives
`cubicalChainModuleEquiv`. -/
@[simp, grind =]
theorem cubicalChainModuleSelfIso_hom_apply (G R : Type*) [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] [CommRing R] (x : cubicalChainModuleDG G G R) :
    (cubicalChainModuleSelfIso G R).hom x = cubicalChainModuleEquiv G G R x := by
  rw [cubicalChainModuleSelfIso]
  exact DGRightModuleCat.isoMk_hom_apply (M := cubicalChainModuleDG G G R)
    (N := DGRightModuleCat.of (cubicalChain_isDGAlgebra G R).isDGRightModule) _ _ _ x

/-- Evaluating the inverse map of `cubicalChainModuleSelfIso G R` gives
`(cubicalChainModuleEquiv G G R).symm`. -/
@[simp, grind =]
theorem cubicalChainModuleSelfIso_inv_apply (G R : Type*) [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] [CommRing R]
    (x : DGRightModuleCat.of (cubicalChain_isDGAlgebra G R).isDGRightModule) :
    (cubicalChainModuleSelfIso G R).inv x = (cubicalChainModuleEquiv G G R).symm x := by
  rw [cubicalChainModuleSelfIso]
  exact DGRightModuleCat.isoMk_inv_apply (M := cubicalChainModuleDG G G R)
    (N := DGRightModuleCat.of (cubicalChain_isDGAlgebra G R).isDGRightModule) _ _ _ x

private theorem isQuasiIso_comp_of_isIso {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
    {M N P : DGRightModuleCat h} {f : M ⟶ N} (hf : DGRightModuleCat.IsQuasiIso f) (g : N ⟶ P)
    [IsIso g] : DGRightModuleCat.IsQuasiIso (f ≫ g) :=
  DGRightModuleHom.IsQuasiIso.comp (hM := M.isDGRightModule) (hN := N.isDGRightModule)
    (hP := P.isDGRightModule)
    ((DGRightModuleHom.isQuasiIso_iff g).2 <|
      (CategoryTheory.ConcreteCategory.isIso_iff_bijective
        (DGRightModuleCat.cohomologyFunctor.map g)).1
        (DGRightModuleCat.cohomologyFunctor.map_isIso g))
    hf

section TrivialPUnitModule

variable (F R : Type*) [TopologicalSpace F] [CommRing R]

private instance instModuleOpCubicalChainModulePUnit :
    Module Rᵐᵒᵖ (cubicalChainModule F PUnit.{1} R) :=
  Module.compHom (cubicalChainModule F PUnit.{1} R)
    { toFun := MulOpposite.unop, map_one' := rfl, map_mul' := fun a b ↦ mul_comm b.unop a.unop,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

variable {F R} in
@[simp]
private theorem op_smul_cubicalChainModule_punit (r : R)
    (x : cubicalChainModule F PUnit.{1} R) : op r • x = r • x :=
  rfl

private instance instIsScalarTowerOpCubicalChainModulePUnit :
    IsScalarTower R Rᵐᵒᵖ (cubicalChainModule F PUnit.{1} R) :=
  ⟨fun r a x ↦ mul_smul r a.unop x⟩

private instance instGradedSMulTrivialCubicalChainModulePUnit : SetLike.GradedSMul
    (InternalGrading.ofDecomposition (trivialGrading R R)).opposite.piece
    (cubicalChainModuleGrading F PUnit.{1} R) where
  smul_mem {_ j a _} ha hx := by
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece,
      mem_trivialGrading_iff, unop_eq_zero_iff] at ha
    rcases ha with rfl | rfl
    · rw [← op_unop a, op_smul_cubicalChainModule_punit, vadd_eq_add, zero_add]
      exact (cubicalChainModuleGrading F PUnit.{1} R j).smul_mem a.unop hx
    · rw [zero_smul]; exact zero_mem _

private theorem cubicalChainModule_punit_isDGRightModule :
    IsDGRightModule (isDGAlgebra_trivialGrading R) (cubicalChainModuleGrading F PUnit.{1} R)
      (cubicalChainModuleDifferential F PUnit.{1} R) :=
  { isHomogeneous := cubicalChainModuleDifferential_isHomogeneous F PUnit.{1} R
    sq_zero := cubicalChainModuleDifferential_cubicalChainModuleDifferential
    leibniz := fun {_ _} _ _ ↦ by simp }

/-- Normalized cubical chains of `F` in `DGRightModuleCat (isDGAlgebra_trivialGrading R)`. -/
def normalizedCubicalChainDGRightModule : DGRightModuleCat (isDGAlgebra_trivialGrading R) :=
  DGRightModuleCat.of (cubicalChainModule_punit_isDGRightModule F R)

/-- Underlying `R`-linear equivalence identifying `normalizedCubicalChainDGRightModule F R` with
`DirectSum ℕ (TauCeti.NormalizedCubicalChain F R)`. -/
def normalizedCubicalChainDGRightModuleEquiv :
    normalizedCubicalChainDGRightModule F R ≃ₗ[R]
      DirectSum ℕ (TauCeti.NormalizedCubicalChain F R) :=
  cubicalChainModuleEquiv F PUnit.{1} R

variable {F R}

/-- The right `Rᵐᵒᵖ`-action on `normalizedCubicalChainDGRightModule F R` agrees with left
`R`-scaling under `normalizedCubicalChainDGRightModuleEquiv`. -/
@[simp]
theorem normalizedCubicalChainDGRightModuleEquiv_op_smul (r : R)
    (x : normalizedCubicalChainDGRightModule F R) :
    normalizedCubicalChainDGRightModuleEquiv F R (op r • x) =
      r • normalizedCubicalChainDGRightModuleEquiv F R x := by
  let y : cubicalChainModule F PUnit.{1} R := x
  change cubicalChainModuleEquiv F PUnit.{1} R (op r • y) =
    r • cubicalChainModuleEquiv F PUnit.{1} R y
  rw [op_smul_cubicalChainModule_punit, map_smul]

/-- Under `normalizedCubicalChainDGRightModuleEquiv`, the differential of
`normalizedCubicalChainDGRightModule F R` is `cubicalChainDifferential F R`. -/
@[simp]
theorem normalizedCubicalChainDGRightModuleEquiv_differential
    (x : normalizedCubicalChainDGRightModule F R) :
    normalizedCubicalChainDGRightModuleEquiv F R
        ((normalizedCubicalChainDGRightModule F R).differential x) =
      cubicalChainDifferential F R (normalizedCubicalChainDGRightModuleEquiv F R x) :=
  cubicalChainModuleEquiv_differential x

/-- Membership in the `i`-th graded piece of `normalizedCubicalChainDGRightModule F R` corresponds
to membership in `cubicalChainGrading F R i` under `normalizedCubicalChainDGRightModuleEquiv`. -/
theorem mem_normalizedCubicalChainDGRightModule_grading (i : ℤ)
    (x : normalizedCubicalChainDGRightModule F R) :
    x ∈ (normalizedCubicalChainDGRightModule F R).grading i ↔
      normalizedCubicalChainDGRightModuleEquiv F R x ∈ cubicalChainGrading F R i :=
  mem_cubicalChainModuleGrading

end TrivialPUnitModule

end CubicalModels

end AlgebraicTopology

/-! ### Trivial product fibration DG local system model -/

namespace MooreLiftingFunction

open ContinuousMap TauCeti TauCeti.MooreLiftingFunction

/-- Under `TauCeti.MooreLiftingFunction.fst F`, every Moore loop acts trivially on the fibre
over `b`. -/
theorem fst_fiberAct {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] (b : B)
    (f : {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}) (ω : MooreLoopSpace B b) :
    (TauCeti.MooreLiftingFunction.fst F).fiberAct b f ω = f :=
  Subtype.ext <| by
    rw [coe_fiberAct, MoorePath.target_def, length_lift, fst_lift_apply, ← MoorePath.target_def,
      ω.target_eq]
    exact Prod.ext f.2.symm rfl

end MooreLiftingFunction

namespace AlgebraicTopology

open CategoryTheory ContinuousMap MulOpposite TauCeti
open scoped NNReal

section ProductProjection

/-- Homeomorphism identifying the fibre over `b` of `ContinuousMap.fst : C(B × F, B)` with `F`. -/
@[expose] def fstFiberHomeomorph (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] (b : B) :
    {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b} ≃ₜ F where
  toFun e := e.1.2
  invFun y := ⟨(b, y), rfl⟩
  left_inv e := Subtype.ext (Prod.ext e.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- Evaluating `fstFiberHomeomorph` projects onto the second coordinate. -/
@[simp]
theorem fstFiberHomeomorph_apply {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] (b : B)
    (e : {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}) :
    fstFiberHomeomorph B F b e = e.1.2 :=
  rfl

/-- Evaluating `(fstFiberHomeomorph B F b).symm` embeds `y : F` as `(b, y)` in the fibre. -/
@[simp]
theorem fstFiberHomeomorph_symm_apply {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    (b : B) (y : F) :
    (fstFiberHomeomorph B F b).symm y = ⟨(b, y), rfl⟩ :=
  rfl

section FstLocalSystem

universe u

variable (B : Type u) [TopologicalSpace B] (b : B) (F : Type u) [TopologicalSpace F]
  (R : Type*) [CommRing R]

private def fstFiberLinearEquiv :
    cubicalChainModule {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}
      (MooreLoopSpace B b) R ≃ₗ[R] cubicalChainModule F PUnit.{1} R :=
  let fwd : C({e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}, F) :=
    fstFiberHomeomorph B F b
  let bwd : C(F, {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}) :=
    (fstFiberHomeomorph B F b).symm
  have hFG : fwd.comp bwd = .id F := ContinuousMap.ext (fstFiberHomeomorph B F b).apply_symm_apply
  have hGF : bwd.comp fwd = .id _ := ContinuousMap.ext (fstFiberHomeomorph B F b).symm_apply_apply
  let eSum : DirectSum ℕ
      (TauCeti.NormalizedCubicalChain
        {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b} R) ≃ₗ[R]
      DirectSum ℕ (TauCeti.NormalizedCubicalChain F R) :=
    LinearEquiv.ofLinearMap (cubicalChainSumMap R fwd) (cubicalChainSumMap R bwd)
      (by rw [← cubicalChainSumMap_comp, hFG, cubicalChainSumMap_id])
      (by rw [← cubicalChainSumMap_comp, hGF, cubicalChainSumMap_id])
  (cubicalChainModuleEquiv _ (MooreLoopSpace B b) R).trans
    (eSum.trans (cubicalChainModuleEquiv F PUnit.{1} R).symm)

@[simp]
private theorem cubicalChainModuleEquiv_fstFiberLinearEquiv
    (x : cubicalChainModule {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}
      (MooreLoopSpace B b) R) :
    cubicalChainModuleEquiv F PUnit.{1} R (fstFiberLinearEquiv B b F R x) =
      cubicalChainSumMap R (fstFiberHomeomorph B F b : C(_, F))
        (cubicalChainModuleEquiv _ (MooreLoopSpace B b) R x) := by
  simp [fstFiberLinearEquiv]

private def fstLiftingRestrictIso :
    liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)) b ≅
      DGRightModuleCat.of ((DGRightModuleCat.of
        (cubicalChainModule_punit_isDGRightModule F R)).isDGRightModule.restrictScalars
        (loopChainAugmentation B b R)) :=
  let _ := (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)).mulAction b
  let _ := (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)).continuousSMul b
  let ε := loopChainAugmentation B b R
  let M₀ := DGRightModuleCat.of (cubicalChainModule_punit_isDGRightModule F R)
  let _ : SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece
      (IsDGRightModule.restrictScalarsGrading (ℳ := M₀.grading) ε) :=
    gradedSMul_restrictScalarsGrading ε
  let fwd : C({e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}, F) :=
    fstFiberHomeomorph B F b
  let bwd : C(F, {e : B × F // (ContinuousMap.fst : C(B × F, B)) e = b}) :=
    (fstFiberHomeomorph B F b).symm
  have hGF : bwd.comp fwd = .id _ := ContinuousMap.ext (fstFiberHomeomorph B F b).symm_apply_apply
  let eMod := fstFiberLinearEquiv B b F R
  DGRightModuleCat.isoMk
    (M := liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)) b)
    (N := DGRightModuleCat.of (M₀.isDGRightModule.restrictScalars ε))
    { toFun := fun m ↦ DGRightModule.RestrictScalars.mk (eMod m)
      invFun := fun y ↦ eMod.symm y.val
      left_inv := eMod.left_inv
      map_add' := fun x y ↦ DGRightModule.RestrictScalars.ext (map_add eMod x y)
      right_inv := fun y ↦ DGRightModule.RestrictScalars.ext (eMod.right_inv y.val)
      map_smul' := fun a m ↦ DGRightModule.RestrictScalars.ext <| by
        rw [RingHom.id_apply, ← op_unop a, DGRightModule.RestrictScalars.val_op_smul,
          op_smul_cubicalChainModule_punit, op_smul_cubicalChainModule_of_trivial
            (fun ω f ↦ PaperLib.MooreLiftingFunction.fst_fiberAct b f ω),
          ← loopChainAugmentation_def, map_smul] }
    (fun q x ↦ by
      change x ∈ cubicalChainModuleGrading _ _ R q ↔ DGRightModule.RestrictScalars.mk (eMod x) ∈
        IsDGRightModule.restrictScalarsGrading (ℳ := M₀.grading) ε q
      rw [IsDGRightModule.mem_restrictScalarsGrading_iff,
        DGRightModule.RestrictScalars.linearEquiv_apply, mem_cubicalChainModuleGrading,
        mem_cubicalChainModuleGrading, show cubicalChainModuleEquiv F PUnit.{1} R (eMod x) =
          cubicalChainSumMap R fwd (cubicalChainModuleEquiv _ (MooreLoopSpace B b) R x) from
            cubicalChainModuleEquiv_fstFiberLinearEquiv B b F R x]
      refine ⟨cubicalChainSumMap_mem _, fun hx ↦ ?_⟩
      have hmem := cubicalChainSumMap_mem bwd hx
      rwa [← LinearMap.comp_apply, ← cubicalChainSumMap_comp, hGF, cubicalChainSumMap_id,
        LinearMap.id_apply] at hmem)
    (fun x ↦ DGRightModule.RestrictScalars.ext <|
      (IsDGRightModule.val_restrictScalarsDifferential (dM := M₀.differential) ε _).trans <|
      (cubicalChainModuleEquiv F PUnit.{1} R).injective <| by
        change cubicalChainModuleEquiv F PUnit.{1} R
            (cubicalChainModuleDifferential F PUnit.{1} R (eMod x)) =
          cubicalChainModuleEquiv F PUnit.{1} R
            (eMod (cubicalChainModuleDifferential _ (MooreLoopSpace B b) R x))
        rw [cubicalChainModuleEquiv_differential, cubicalChainModuleEquiv_fstFiberLinearEquiv,
          cubicalChainModuleEquiv_fstFiberLinearEquiv, cubicalChainDifferential_cubicalChainSumMap,
          cubicalChainModuleEquiv_differential])

/-- The lifting DG local system of `B × F → B` under `isTransitive_fst` is isomorphic to
`normalizedCubicalChainDGRightModule F R` restricted along `loopChainAugmentation B b R`. -/
def fstLiftingLocalSystemIso :
    liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)) b ≅
      (DGRightModuleCat.restrictScalars (loopChainAugmentation B b R)).obj
        (normalizedCubicalChainDGRightModule F R) :=
  fstLiftingRestrictIso B b F R ≪≫
    (DGRightModuleCat.restrictScalarsObjIso (loopChainAugmentation B b R)
      (DGRightModuleCat.of (cubicalChainModule_punit_isDGRightModule F R))).symm

/-- Under `restrictScalarsEquiv` and `normalizedCubicalChainDGRightModuleEquiv`,
`fstLiftingLocalSystemIso.hom` acts by `cubicalChainSumMap R (fstFiberHomeomorph B F b)`. -/
@[simp, grind =]
theorem restrictScalarsEquiv_fstLiftingLocalSystemIso_hom_apply
    (x : liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)) b) :
    normalizedCubicalChainDGRightModuleEquiv F R (DGRightModuleCat.restrictScalarsEquiv
      (loopChainAugmentation B b R) (normalizedCubicalChainDGRightModule F R)
        ((fstLiftingLocalSystemIso B b F R).hom x)) =
      cubicalChainSumMap R (fstFiberHomeomorph B F b : C(_, F))
        (cubicalChainModuleEquiv _ (MooreLoopSpace B b) R x) := by
  let _ := (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)).mulAction b
  let _ := (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)).continuousSMul b
  let M₀ := DGRightModuleCat.of (cubicalChainModule_punit_isDGRightModule F R)
  let ε := loopChainAugmentation B b R
  let _ : SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece
      (IsDGRightModule.restrictScalarsGrading (ℳ := M₀.grading) ε) :=
    gradedSMul_restrictScalarsGrading ε
  change cubicalChainModuleEquiv F PUnit.{1} R (DGRightModuleCat.restrictScalarsEquiv ε M₀
    ((fstLiftingRestrictIso B b F R ≪≫
      (DGRightModuleCat.restrictScalarsObjIso ε M₀).symm).hom x)) = _
  rw [Iso.trans_hom, Iso.symm_hom, DGRightModuleCat.comp_apply,
    DGRightModuleCat.restrictScalarsObjIso_inv_apply, LinearEquiv.apply_symm_apply]
  change cubicalChainModuleEquiv F PUnit.{1} R
      ((fstLiftingRestrictIso B b F R).hom x).val = _
  rw [fstLiftingRestrictIso, DGRightModuleCat.isoMk_hom_apply]
  exact cubicalChainModuleEquiv_fstFiberLinearEquiv B b F R x

/-- Comparison morphism from `fibrationLocalSystem R ContinuousMap.fst b` to `C_*(F; R)`. -/
def fstFibrationLocalSystemHom :
    fibrationLocalSystem R (ContinuousMap.fst : C(B × F, B)) b ⟶
      (DGRightModuleCat.restrictScalars (loopChainAugmentation B b R)).obj
        (normalizedCubicalChainDGRightModule F R) :=
  transportLocalSystemHom (R := R) (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)) b ≫
    (fstLiftingLocalSystemIso B b F R).hom

/-- Unfolding equation for `fstFibrationLocalSystemHom`. -/
theorem fstFibrationLocalSystemHom_def :
    fstFibrationLocalSystemHom B b F R =
      transportLocalSystemHom (R := R) (MooreLiftingFunction.isTransitive_fst (B := B) (F := F)) b
        ≫ (fstLiftingLocalSystemIso B b F R).hom := by
  rfl

/-- When `B, F, R` share a universe, `fstFibrationLocalSystemHom` is a quasi-isomorphism. -/
theorem isQuasiIso_fstFibrationLocalSystemHom {B' F' R' : Type u} [TopologicalSpace B']
    [TopologicalSpace F'] [CommRing R'] (b' : B') :
    DGRightModuleCat.IsQuasiIso (fstFibrationLocalSystemHom B' b' F' R') :=
  let _ := (MooreLiftingFunction.isTransitive_fst (B := B') (F := F')).mulAction b'
  let _ := (MooreLiftingFunction.isTransitive_fst (B := B') (F := F')).continuousSMul b'
  isQuasiIso_comp_of_isIso
    (isQuasiIso_transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (B := B') (F := F'))
      b') (fstLiftingLocalSystemIso B' b' F' R').hom

end FstLocalSystem

end ProductProjection

end AlgebraicTopology

/-! ### Based Moore path fibration DG local system model -/

namespace MoorePathFrom

open ContinuousMap TauCeti TauCeti.MoorePathFrom
open scoped NNReal

/-- Lift of `δ` starting at `endpoint B b γ` to `MoorePath (MoorePathFrom B b)`. -/
def liftPath {B : Type*} [TopologicalSpace B] {b : B} (γ : MoorePathFrom B b) (δ : MoorePath B)
    (h : δ.source = endpoint B b γ) : MoorePath (MoorePathFrom B b) where
  toFun s := ⟨γ.toMoorePath.trans (δ.truncate s)
      (by rw [MoorePath.source_truncate, h, endpoint_apply]),
    by rw [MoorePath.source_trans, source]⟩
  continuous_toFun := (continuous_const.moorePath_trans
    (continuous_const.moorePath_truncate continuous_id) _).subtype_mk _
  length := δ.length
  apply_of_length_le' s hs := by
    have h' : δ.truncate s = δ.truncate δ.length := by
      rw [δ.truncate_of_length_le hs, MoorePath.truncate_length]
    refine ext ?_; simp only [toMoorePath_mk]; congr 1

section EndpointLifting

variable {B : Type*} [TopologicalSpace B] {b : B}

/-- At time `s`, the lifted path `liftPath γ δ h` equals `γ` concatenated with `δ` truncated at
`s`. -/
@[simp, grind =]
theorem toMoorePath_liftPath_apply (γ : MoorePathFrom B b) (δ : MoorePath B)
    (h : δ.source = endpoint B b γ) (s : ℝ≥0) : (liftPath γ δ h s).toMoorePath =
      γ.toMoorePath.trans (δ.truncate s) (by rw [MoorePath.source_truncate, h, endpoint_apply]) :=
  by simp [liftPath]

/-- The length of `liftPath γ δ h` equals `δ.length`. -/
@[simp]
theorem length_liftPath (γ : MoorePathFrom B b) (δ : MoorePath B)
    (h : δ.source = endpoint B b γ) : (liftPath γ δ h).length = δ.length := by
  simp [liftPath]

/-- The starting point of `liftPath γ δ h` is `γ`. -/
@[simp]
theorem source_liftPath (γ : MoorePathFrom B b) (δ : MoorePath B)
    (h : δ.source = endpoint B b γ) : (liftPath γ δ h).source = γ := by
  rw [MoorePath.source_def]; exact ext (by simp)

/-- Projecting `liftPath γ δ h` along `endpoint B b` recovers `δ`. -/
@[simp]
theorem map_liftPath (γ : MoorePathFrom B b) (δ : MoorePath B)
    (h : δ.source = endpoint B b γ) : (liftPath γ δ h).map (endpoint B b) = δ :=
  MoorePath.ext (by simp) fun s ↦ by rw [MoorePath.map_apply, endpoint_apply]; simp

variable (B b) in
/-- Canonical lifting function for `endpoint B b : P_b B → B` via `γ · δ|[0, s]`. -/
def endpointLiftingFunction : MooreLiftingFunction (endpoint B b) where
  toContinuousMap :=
    { toFun := fun y ↦ liftPath y.point y.path y.source_path
      continuous_toFun := MoorePath.continuous_iff.2
        ⟨by simp only [length_liftPath]
            exact MoorePath.continuous_length.comp MooreReplacement.continuous_path,
         ((continuous_toMoorePath.comp
             (MooreReplacement.continuous_point.comp continuous_fst)).moorePath_trans
           ((MooreReplacement.continuous_path.comp continuous_fst).moorePath_truncate
             continuous_snd) _).subtype_mk _⟩ }
  source_apply' y := source_liftPath y.point y.path y.source_path
  map_apply' y := map_liftPath y.point y.path y.source_path

/-- Lifting a Moore path `δ` along `endpointLiftingFunction B b` yields `liftPath γ δ h`. -/
@[simp, grind =]
theorem endpointLiftingFunction_lift (γ : MoorePathFrom B b) (δ : MoorePath B)
    (h : δ.source = endpoint B b γ) :
    (endpointLiftingFunction B b).lift γ δ h = liftPath γ δ h := by
  simp [MooreLiftingFunction.lift_def, endpointLiftingFunction]

variable (B b) in
/-- `endpointLiftingFunction B b` is a transitive lifting function of `P_b B → B`. -/
theorem isTransitive_endpointLiftingFunction : (endpointLiftingFunction B b).IsTransitive where
  lift_trans γ η δ hη h := by
    refine MoorePath.ext (by simp) fun s ↦ ?_
    simp only [endpointLiftingFunction_lift]
    rcases le_total s η.length with hs | hs
    · rw [MoorePath.trans_apply_of_le _ _ _ (by rw [length_liftPath]; exact hs)]
      refine ext ?_; simp only [toMoorePath_liftPath_apply]; congr 1
      exact MoorePath.truncate_trans_of_le _ _ _ hs
    · obtain ⟨u, rfl⟩ := exists_add_of_le hs
      have ht : ((liftPath γ η hη).target).toMoorePath =
          γ.toMoorePath.trans η (by rw [hη, endpoint_apply]) := by
        rw [MoorePath.target_def, length_liftPath, toMoorePath_liftPath_apply]; congr 1
        exact MoorePath.truncate_length η
      rw [show η.length + u = (liftPath γ η hη).length + u by rw [length_liftPath],
        MoorePath.trans_apply_length_add]
      refine ext ?_; simp only [toMoorePath_liftPath_apply, ht, length_liftPath,
        MoorePath.truncate_trans_length_add]
      exact (MoorePath.trans_assoc γ.toMoorePath η (δ.truncate u) _ _).symm

variable (B b) in
/-- Homeomorphism identifying `{γ : MoorePathFrom B b // endpoint B b γ = b}` with `Ω_b B`. -/
@[expose] def endpointFiberHomeomorph :
    {γ : MoorePathFrom B b // endpoint B b γ = b} ≃ₜ MooreLoopSpace B b where
  toFun γ := ⟨γ.1.toMoorePath, γ.1.source, (endpoint_apply γ.1).symm.trans γ.2⟩
  invFun ω := ⟨⟨ω.toMoorePath, ω.source_eq⟩, (endpoint_apply _).trans (by simp)⟩
  left_inv _ := Subtype.ext (ext (toMoorePath_mk _ _))
  right_inv _ := MooreLoopSpace.ext (toMoorePath_mk _ _)
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2
    (continuous_toMoorePath.comp continuous_subtype_val)
  continuous_invFun := (MooreLoopSpace.continuous_toMoorePath.subtype_mk _).subtype_mk _

/-- Under `endpointFiberHomeomorph B b`, the underlying Moore path is preserved. -/
@[simp]
theorem endpointFiberHomeomorph_toMoorePath
    (γ : {γ : MoorePathFrom B b // endpoint B b γ = b}) :
    (endpointFiberHomeomorph B b γ).toMoorePath = γ.1.toMoorePath :=
  rfl

/-- Under `(endpointFiberHomeomorph B b).symm`, the underlying Moore path is preserved. -/
@[simp]
theorem endpointFiberHomeomorph_symm_toMoorePath (ω : MooreLoopSpace B b) :
    ((endpointFiberHomeomorph B b).symm ω).1.toMoorePath = ω.toMoorePath :=
  toMoorePath_mk _ _

/-- Under `endpointFiberHomeomorph B b`, the fibre action of `endpointLiftingFunction B b`
corresponds to right multiplication in `MooreLoopSpace B b`. -/
@[simp]
theorem endpointFiberHomeomorph_fiberAct
    (γ : {γ : MoorePathFrom B b // endpoint B b γ = b}) (ω : MooreLoopSpace B b) :
    endpointFiberHomeomorph B b ((endpointLiftingFunction B b).fiberAct b γ ω) =
      endpointFiberHomeomorph B b γ * ω := by
  apply MooreLoopSpace.ext; rw [MooreLoopSpace.toMoorePath_mul]
  change ((((endpointLiftingFunction B b).fiberAct b γ ω) : MoorePathFrom B b)).toMoorePath =
    γ.1.toMoorePath.trans ω.toMoorePath _
  rw [MooreLiftingFunction.coe_fiberAct, endpointLiftingFunction_lift, MoorePath.target_def,
    length_liftPath, toMoorePath_liftPath_apply]; congr 1
  exact MoorePath.truncate_length ω.toMoorePath

end EndpointLifting

end MoorePathFrom

namespace AlgebraicTopology

open CategoryTheory ContinuousMap MulOpposite TauCeti
open scoped NNReal

section PathFromLocalSystem

universe u

variable (B : Type u) [TopologicalSpace B] (b : B) (R : Type*) [CommRing R]

/-- Lifting DG local system of `TauCeti.MoorePathFrom.endpoint B b` as `cubicalChainModuleDG`. -/
def pathFromLiftingLocalSystemModuleIso :
    liftingLocalSystem (R := R)
        (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b) b ≅
      cubicalChainModuleDG (MooreLoopSpace B b) (MooreLoopSpace B b) R :=
  let _ := (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b).mulAction b
  let _ := (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b).continuousSMul b
  cubicalChainModuleIso (G := MooreLoopSpace B b) R
    (PaperLib.MoorePathFrom.endpointFiberHomeomorph B b)
    fun ω γ ↦ PaperLib.MoorePathFrom.endpointFiberHomeomorph_fiberAct γ ω

/-- Lifting DG local system of `TauCeti.MoorePathFrom.endpoint B b` as `C_*(Ω_b B; R)`. -/
def pathFromLiftingLocalSystemIso :
    liftingLocalSystem (R := R)
        (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b) b ≅
      DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule :=
  pathFromLiftingLocalSystemModuleIso B b R ≪≫ cubicalChainModuleSelfIso (MooreLoopSpace B b) R

/-- Action of `pathFromLiftingLocalSystemIso.hom` on a degree-`n` normalized cubical chain
generator. -/
@[simp, grind =]
theorem pathFromLiftingLocalSystemIso_hom_lof {n : ℕ}
    (c : TauCeti.NormalizedCubicalChain
      {γ : TauCeti.MoorePathFrom B b // TauCeti.MoorePathFrom.endpoint B b γ = b} R n) :
    (pathFromLiftingLocalSystemIso B b R).hom
        (cubicalChainModuleLof _ (MooreLoopSpace B b) R n c) =
      cubicalChainLof (MooreLoopSpace B b) R n
        (TauCeti.NormalizedCubicalChain.map R
          (PaperLib.MoorePathFrom.endpointFiberHomeomorph B b : C(_, _)) n c) := by
  let _ := (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b).mulAction b
  let _ := (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b).continuousSMul b
  rw [pathFromLiftingLocalSystemIso, Iso.trans_hom, DGRightModuleCat.comp_apply,
    pathFromLiftingLocalSystemModuleIso, cubicalChainModuleIso_hom,
    cubicalChainModuleMap_lof, cubicalChainModuleSelfIso_hom_apply, cubicalChainModuleEquiv_lof]

/-- Comparison morphism from `fibrationLocalSystem R (endpoint B b) b` to `C_*(Ω_b B; R)`. -/
def pathFromFibrationLocalSystemHom :
    fibrationLocalSystem R (TauCeti.MoorePathFrom.endpoint B b) b ⟶
      DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule :=
  transportLocalSystemHom (R := R)
      (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b) b ≫
    (pathFromLiftingLocalSystemIso B b R).hom

/-- Unfolding equation for `pathFromFibrationLocalSystemHom`. -/
theorem pathFromFibrationLocalSystemHom_def :
    pathFromFibrationLocalSystemHom B b R =
      transportLocalSystemHom (R := R)
          (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B b) b ≫
        (pathFromLiftingLocalSystemIso B b R).hom := by
  rfl

/-- When `B` and `R` share a universe, `pathFromFibrationLocalSystemHom` is a quasi-isomorphism. -/
theorem isQuasiIso_pathFromFibrationLocalSystemHom {B' R' : Type u} [TopologicalSpace B']
    [CommRing R'] (b' : B') :
    DGRightModuleCat.IsQuasiIso (pathFromFibrationLocalSystemHom B' b' R') :=
  let _ := (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B' b').mulAction b'
  let _ := (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B' b').continuousSMul b'
  isQuasiIso_comp_of_isIso
    (isQuasiIso_transportLocalSystemHom
      (PaperLib.MoorePathFrom.isTransitive_endpointLiftingFunction B' b') b')
    (pathFromLiftingLocalSystemIso B' b' R').hom

end PathFromLocalSystem

/-! ### Sanity checks on real base and fibre spaces -/

example :
    TauCeti.DGRightModuleCat.IsQuasiIso
      (fstFibrationLocalSystemHom ℝ (0 : ℝ) ℝ ℤ) :=
  isQuasiIso_fstFibrationLocalSystemHom (0 : ℝ)

example :
    TauCeti.DGRightModuleCat.IsQuasiIso
      (pathFromFibrationLocalSystemHom ℝ (0 : ℝ) ℤ) :=
  isQuasiIso_pathFromFibrationLocalSystemHom (0 : ℝ)

end AlgebraicTopology

end PaperLib

end
