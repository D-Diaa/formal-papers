/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.DGLocalSystem.ConstantSystem.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso

import TauCeti.Algebra.Module.GradedModule.Prod
import TauCeti.Algebra.Module.GradedModule.Shift
import TauCeti.AlgebraicTopology.DGLocalSystem.Aspherical
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Acyclic Disk Witness and Simply Connected Aspherical Loop Augmentation

This module collects two complementary concrete results accompanying `ConstantSystem.Basic`:

1. **Acyclic disk DG local system witness**: the two-term acyclic DG `R`-module `diskBaseDGModule R`
   on `R × R` in degrees `-1` and `0` with differential `(x, y) ↦ (0, x)` induces the trivial DG
   local system `diskDGLocalSystem B b R`. Over any nontrivial commutative ring `R`, it is not
   concentrated in degree zero (`not_isConcentratedInDegreeZero_diskDGLocalSystem`), and the zero
   morphism from the zero constant system `(constantFunctor B b R).obj (ModuleCat.of R PUnit)` to
   `diskDGLocalSystem B b R` is a quasi-isomorphism that is not an isomorphism
   (`isQuasiIso_zero_constantFunctor_punit_to_diskDGLocalSystem`,
   `not_isIso_zero_constantFunctor_punit_to_diskDGLocalSystem`).
2. **Simply connected aspherical augmentation**: when `π₁(B, b)` and all `π_{n+2}(B, b)` are
   subsingletons (including every contractible space), the loop-chain augmentation
   `ε_b : C_*(Ω_b B; R) → R` induces a bijection on cohomology
   (`bijective_cohomologyMap_loopChainAugmentation`) and an `R`-algebra isomorphism
   `H^*(C_*(Ω_b B; R)) ≃ₐ[R] R` (`loopChainCohomologyAlgEquivBase`).

## Main declarations

* `PaperLib.DGLocalSystem.diskBaseDGModule`, `PaperLib.DGLocalSystem.diskDGLocalSystem`,
  `PaperLib.DGLocalSystem.diskDGLocalSystemEquiv`,
  `PaperLib.DGLocalSystem.not_isConcentratedInDegreeZero_diskDGLocalSystem`,
  `PaperLib.DGLocalSystem.subsingleton_cohomology_diskDGLocalSystem`,
  `PaperLib.DGLocalSystem.isQuasiIso_zero_to_diskDGLocalSystem`,
  `PaperLib.DGLocalSystem.not_isIso_zero_to_diskDGLocalSystem`,
  `PaperLib.DGLocalSystem.isQuasiIso_zero_constantFunctor_punit_to_diskDGLocalSystem`,
  `PaperLib.DGLocalSystem.not_isIso_zero_constantFunctor_punit_to_diskDGLocalSystem`
* `PaperLib.AlgebraicTopology.subsingleton_fundamentalGroup_of_contractibleSpace`,
  `PaperLib.AlgebraicTopology.subsingleton_higherHomotopyGroup_of_contractibleSpace`
* `PaperLib.DGLocalSystem.bijective_cohomologyMap_loopChainAugmentation`,
  `PaperLib.DGLocalSystem.loopChainCohomologyAlgEquivBase`

## References

* J. F. Adams, *On the cobar construction*, Proc. Natl. Acad. Sci. U.S.A. **42** (1956),
  doi:10.1073/pnas.42.7.409.
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer (1978),
  doi:10.1007/978-1-4612-6318-0.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  doi:10.1017/cbo9781139644136.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Springer (2001),
  doi:10.1007/978-1-4613-0105-9.
-/

public section

noncomputable section

namespace PaperLib

open CategoryTheory MulOpposite
open TauCeti TauCeti.DGLocalSystem
open scoped DirectSum Topology

namespace DGLocalSystem

/-! ### 1. Acyclic disk DG local system witness separating quasi-isomorphisms from isomorphisms -/

section DiskWitness
universe uB uR
variable (B : Type uB) [TopologicalSpace B] (b : B) (R : Type uR) [CommRing R]

/-- Local graded-action instance for DG local systems in the acyclic disk witness section. -/
private local instance instGradedSMulDisk (𝓕 : DGLocalSystem B b R) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition
      (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece 𝓕.grading := 𝓕.gradedSMul

private def diskInternalGrading : InternalGrading R (R × R) ℤ :=
  ((InternalGrading.ofDecomposition (trivialGrading R R)).shift 1).prod
    (InternalGrading.ofDecomposition (trivialGrading R R))

/-- Graded scalar multiplication of the trivially graded base ring `Rᵐᵒᵖ` on
`diskInternalGrading`. -/
private local instance instGradedSMulDiskInternal : SetLike.GradedSMul
    (InternalGrading.ofDecomposition (trivialGrading R R)).opposite.piece
    (diskInternalGrading R).piece where
  smul_mem {_ j a x} ha hx := by
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece,
      mem_trivialGrading_iff] at ha
    rcases ha with rfl | ha0
    · rw [vadd_eq_add, zero_add,
        show a • x = a.unop • x from Prod.ext (mul_comm x.1 a.unop) (mul_comm x.2 a.unop)]
      exact ((diskInternalGrading R).piece j).smul_mem a.unop hx
    · rw [show a = 0 from MulOpposite.unop_injective ha0, zero_smul]; exact zero_mem _

private def diskDifferential : (R × R) →ₗ[R] R × R :=
  (LinearMap.inr R R R).comp (LinearMap.fst R R R)

private theorem disk_isDGRightModule :
    IsDGRightModule (isDGAlgebra_trivialGrading R) (diskInternalGrading R).piece
      (diskDifferential R) where
  isHomogeneous := LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [diskInternalGrading, InternalGrading.prod_piece, Submodule.mem_prod,
      InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece,
      mem_trivialGrading_iff, mem_trivialGrading_iff] at hx ⊢
    exact ⟨Or.inr rfl, hx.1⟩
  sq_zero _ := rfl
  leibniz {_ x} _ a := by
    rw [show ((0 : R →ₗ[R] R) a) = 0 from rfl, op_zero, zero_smul, smul_zero, add_zero,
      show op a • x = a • x from Prod.ext (mul_comm x.1 a) (mul_comm x.2 a),
      show op a • diskDifferential R x = a • diskDifferential R x from
        Prod.ext (mul_comm _ a) (mul_comm _ a),
      (diskDifferential R).map_smul]

/-- Two-term acyclic differential graded `R`-module `R × R` in degrees `-1` and `0` with
differential `d(x, y) = (0, x)`. -/
def diskBaseDGModule : DGRightModuleCat (isDGAlgebra_trivialGrading R) :=
  DGRightModuleCat.of (disk_isDGRightModule R)

/-- **Two-term acyclic disk DG local system** `𝓓_R = Triv_b(D_R)` on `R × R` in degrees `-1` and
`0` with differential `(x, y) ↦ (0, x)` and augmentation loop action. -/
def diskDGLocalSystem : DGLocalSystem B b R :=
  (trivialFunctor B b R).obj (diskBaseDGModule R)

/-- Unfolding equation for `diskDGLocalSystem`. -/
theorem diskDGLocalSystem_def :
    diskDGLocalSystem B b R = (trivialFunctor B b R).obj (diskBaseDGModule R) := (rfl)

private def diskDGLocalSystemIsoRestrict :
    diskDGLocalSystem B b R ≅
      (DGRightModuleCat.restrictScalars (loopChainAugmentation B b R)).obj (diskBaseDGModule R) :=
  eqToIso (congrArg (fun F ↦ F.obj (diskBaseDGModule R)) (trivialFunctor_def B b R))

private def diskDGLocalSystemEquivRestrict :
    diskDGLocalSystem B b R ≃ₗ[R]
      (DGRightModuleCat.restrictScalars (loopChainAugmentation B b R)).obj (diskBaseDGModule R) :=
  { toFun := (diskDGLocalSystemIsoRestrict B b R).hom
    invFun := (diskDGLocalSystemIsoRestrict B b R).inv
    left_inv := fun x ↦ (DGRightModuleCat.comp_apply (diskDGLocalSystemIsoRestrict B b R).hom
      (diskDGLocalSystemIsoRestrict B b R).inv x).symm.trans
      (by rw [Iso.hom_inv_id, DGRightModuleCat.id_apply])
    right_inv := fun x ↦ (DGRightModuleCat.comp_apply (diskDGLocalSystemIsoRestrict B b R).inv
      (diskDGLocalSystemIsoRestrict B b R).hom x).symm.trans
      (by rw [Iso.inv_hom_id, DGRightModuleCat.id_apply])
    map_add' := map_add _
    map_smul' := fun r x ↦
      (diskDGLocalSystemIsoRestrict B b R).hom.toLinearMap.map_smul_of_tower r x }

/-- Underlying `R`-linear equivalence `diskDGLocalSystem B b R ≃ₗ[R] R × R`. -/
def diskDGLocalSystemEquiv : diskDGLocalSystem B b R ≃ₗ[R] R × R :=
  (diskDGLocalSystemEquivRestrict B b R).trans
    (DGRightModuleCat.restrictScalarsEquiv (loopChainAugmentation B b R) (diskBaseDGModule R))

private theorem diskDGLocalSystemEquiv_apply (v : diskDGLocalSystem B b R) :
    diskDGLocalSystemEquiv B b R v =
      DGRightModuleCat.restrictScalarsEquiv (loopChainAugmentation B b R) (diskBaseDGModule R)
        ((diskDGLocalSystemIsoRestrict B b R).hom v) := rfl

private theorem diskDGLocalSystemEquiv_symm_apply (p : R × R) :
    (diskDGLocalSystemEquiv B b R).symm p =
      (diskDGLocalSystemIsoRestrict B b R).inv
        ((DGRightModuleCat.restrictScalarsEquiv (loopChainAugmentation B b R)
          (diskBaseDGModule R)).symm p) := rfl

/-- Under `diskDGLocalSystemEquiv`, the differential of `diskDGLocalSystem` acts by
`(x, y) ↦ (0, x)`. -/
@[simp, grind =] theorem diskDGLocalSystemEquiv_differential (v : diskDGLocalSystem B b R) :
    diskDGLocalSystemEquiv B b R ((diskDGLocalSystem B b R).differential v) =
      (0, (diskDGLocalSystemEquiv B b R v).1) := by
  rw [diskDGLocalSystemEquiv_apply, diskDGLocalSystemEquiv_apply,
    ← (diskDGLocalSystemIsoRestrict B b R).hom.map_d v]
  exact DGRightModuleCat.restrictScalarsEquiv_differential
    (loopChainAugmentation B b R) (diskBaseDGModule R)
    ((diskDGLocalSystemIsoRestrict B b R).hom v)

/-- Under `diskDGLocalSystemEquiv`, a loop chain `a` acts on `diskDGLocalSystem` by scalar
multiplication by its augmentation `loopChainAugmentation B b R a`. -/
@[simp, grind =] theorem diskDGLocalSystemEquiv_smul (a : loopChainAlgebra B b R)
    (v : diskDGLocalSystem B b R) :
    diskDGLocalSystemEquiv B b R (op a • v) =
      loopChainAugmentation B b R a • diskDGLocalSystemEquiv B b R v := by
  rw [diskDGLocalSystemEquiv_apply, diskDGLocalSystemEquiv_apply, map_smul]
  let p : R × R := DGRightModuleCat.restrictScalarsEquiv (loopChainAugmentation B b R)
    (diskBaseDGModule R) ((diskDGLocalSystemIsoRestrict B b R).hom v)
  exact (DGRightModuleCat.restrictScalarsEquiv_smul (loopChainAugmentation B b R)
    (diskBaseDGModule R) (op a) ((diskDGLocalSystemIsoRestrict B b R).hom v)).trans
    (Prod.ext (mul_comm p.1 (loopChainAugmentation B b R a))
      (mul_comm p.2 (loopChainAugmentation B b R a)))

/-- Over any nontrivial commutative ring `R`, `diskDGLocalSystem B b R` has a nonzero degree-`-1`
piece and is therefore not concentrated in degree zero. -/
theorem not_isConcentratedInDegreeZero_diskDGLocalSystem [Nontrivial R] :
    ¬ (diskDGLocalSystem B b R).IsConcentratedInDegreeZero := by
  intro hconc
  have hbot : (diskDGLocalSystem B b R).grading (-1) = ⊥ :=
    DGRightModuleCat.isConcentratedInDegreeZero_iff.mp hconc (by omega)
  let e := diskDGLocalSystemEquiv B b R
  let eR := DGRightModuleCat.restrictScalarsEquiv (loopChainAugmentation B b R) (diskBaseDGModule R)
  let x₀ : diskBaseDGModule R := ((1 : R), (0 : R))
  have hmemR : eR.symm x₀ ∈
      ((DGRightModuleCat.restrictScalars (loopChainAugmentation B b R)).obj
        (diskBaseDGModule R)).grading (-1) := by
    refine (DGRightModuleCat.mem_restrictScalars_obj_grading (loopChainAugmentation B b R)
      (diskBaseDGModule R) (-1) (eR.symm x₀)).mpr ?_
    change eR (eR.symm x₀) ∈ (diskBaseDGModule R).grading (-1)
    rw [eR.apply_symm_apply]
    change ((1, 0) : R × R) ∈ (diskInternalGrading R).piece (-1)
    simp [diskInternalGrading]
  have hmem : e.symm (1, 0) ∈ (diskDGLocalSystem B b R).grading (-1) := by
    rw [show e.symm (1, 0) = (diskDGLocalSystemIsoRestrict B b R).inv (eR.symm x₀)
      from diskDGLocalSystemEquiv_symm_apply B b R (1, 0)]
    exact Graded.map_mem (diskDGLocalSystemIsoRestrict B b R).inv hmemR
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst (show ((1 : R), (0 : R)) = (0, 0) by
    simpa using congrArg e hmem))

/-- The disk DG local system `diskDGLocalSystem B b R` is acyclic: its total cohomology is a
subsingleton. -/
theorem subsingleton_cohomology_diskDGLocalSystem :
    Subsingleton (diskDGLocalSystem B b R).isDGRightModule.Cohomology :=
  ⟨fun x y ↦ by
    have hzero : ∀ c : (diskDGLocalSystem B b R).isDGRightModule.Cohomology, c = 0 := fun c ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [(diskDGLocalSystem B b R).isDGRightModule.quotientMk_eq_zero_iff,
        IsDGRightModule.mem_boundaries]
      let e := diskDGLocalSystemEquiv B b R
      have hd := diskDGLocalSystemEquiv_differential B b R (z : diskDGLocalSystem B b R)
      rw [(diskDGLocalSystem B b R).isDGRightModule.mem_cycles.mp z.2, map_zero] at hd
      refine ⟨e.symm ((e (z : diskDGLocalSystem B b R)).2, 0), e.injective ?_⟩
      rw [diskDGLocalSystemEquiv_differential, LinearEquiv.apply_symm_apply]
      exact Prod.ext (congrArg Prod.snd hd) rfl
    rw [hzero x, hzero y]⟩

/-- For any DG local system `𝓕` with subsingleton cohomology, the zero morphism
`0 : 𝓕 ⟶ diskDGLocalSystem B b R` is a quasi-isomorphism. -/
theorem isQuasiIso_zero_to_diskDGLocalSystem {𝓕 : DGLocalSystem B b R}
    [Subsingleton 𝓕.isDGRightModule.Cohomology] :
    DGRightModuleCat.IsQuasiIso (0 : 𝓕 ⟶ diskDGLocalSystem B b R) := by
  have := subsingleton_cohomology_diskDGLocalSystem B b R
  exact (DGRightModuleHom.isQuasiIso_iff _).mpr
    ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Over a nontrivial commutative ring `R`, the zero morphism `0 : 𝓕 ⟶ diskDGLocalSystem B b R` out
of any subsingleton DG local system `𝓕` is not an isomorphism in `DGLocalSystem B b R`. -/
theorem not_isIso_zero_to_diskDGLocalSystem [Nontrivial R] {𝓕 : DGLocalSystem B b R}
    [Subsingleton 𝓕] : ¬ IsIso (0 : 𝓕 ⟶ diskDGLocalSystem B b R) := by
  intro hiso
  let iso : 𝓕 ≅ diskDGLocalSystem B b R := asIso (0 : 𝓕 ⟶ diskDGLocalSystem B b R)
  let v : diskDGLocalSystem B b R := (diskDGLocalSystemEquiv B b R).symm (1, 0)
  have hv : v = 0 := calc
    v = (iso.inv ≫ iso.hom) v := by rw [iso.inv_hom_id, DGRightModuleCat.id_apply]
    _ = iso.hom (iso.inv v) := DGRightModuleCat.comp_apply _ _ _
    _ = 0 := by rw [Subsingleton.elim (iso.inv v) 0, map_zero]
  exact one_ne_zero (congrArg Prod.fst (show ((1 : R), (0 : R)) = (0, 0) by
    simpa [v] using congrArg (diskDGLocalSystemEquiv B b R) hv))

/-- The zero morphism from the zero constant DG local system
`(constantFunctor B b R).obj (ModuleCat.of R PUnit)` to `diskDGLocalSystem B b R` is a
quasi-isomorphism. -/
theorem isQuasiIso_zero_constantFunctor_punit_to_diskDGLocalSystem :
    DGRightModuleCat.IsQuasiIso
      (0 : (constantFunctor B b R).obj (ModuleCat.of R PUnit.{uR + 1}) ⟶
        diskDGLocalSystem B b R) := by
  have : Subsingleton
      ((constantFunctor B b R).obj (ModuleCat.of R PUnit.{uR + 1})).isDGRightModule.Cohomology :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact isQuasiIso_zero_to_diskDGLocalSystem B b R

/-- Over a nontrivial commutative ring `R`, the quasi-isomorphism
`0 : (constantFunctor B b R).obj (ModuleCat.of R PUnit) ⟶ diskDGLocalSystem B b R` is not an
isomorphism in `DGLocalSystem B b R`. -/
theorem not_isIso_zero_constantFunctor_punit_to_diskDGLocalSystem [Nontrivial R] :
    ¬ IsIso
      (0 : (constantFunctor B b R).obj (ModuleCat.of R PUnit.{uR + 1}) ⟶
        diskDGLocalSystem B b R) :=
  not_isIso_zero_to_diskDGLocalSystem B b R

end DiskWitness

end DGLocalSystem

/-! ### 2. Loop augmentation over simply connected aspherical and contractible spaces -/

section AsphericalContractible
universe u
variable {B : Type u} [TopologicalSpace B] {b : B} (R : Type u) [CommRing R]

namespace AlgebraicTopology

variable (B b) in
/-- Every contractible space has subsingleton fundamental group at any basepoint. -/
theorem subsingleton_fundamentalGroup_of_contractibleSpace [ContractibleSpace B] :
    Subsingleton (FundamentalGroup B b) := by
  have : SimplyConnectedSpace B := inferInstance
  exact inferInstance

variable (B b) in
/-- Every contractible space has subsingleton higher homotopy groups `π_{n+1}(B, b)` for all
`n : ℕ`. -/
theorem subsingleton_higherHomotopyGroup_of_contractibleSpace [ContractibleSpace B] (n : ℕ) :
    Subsingleton (π_ (n + 1) B b) :=
  inferInstance

end AlgebraicTopology

namespace DGLocalSystem

private def trivialGroupAlgebraEquiv [Subsingleton (FundamentalGroup B b)] :
    MonoidAlgebra R (FundamentalGroup B b) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (MonoidAlgebra.lift R R (FundamentalGroup B b) 1) (Algebra.ofId R _)
    (AlgHom.ext fun r ↦ (AlgHom.commutes _ r).trans (Algebra.algebraMap_self_apply r))
    (MonoidAlgebra.algHom_ext (fun g ↦ by
      rw [Subsingleton.elim g 1]
      change (Algebra.ofId R _) ((MonoidAlgebra.lift R R (FundamentalGroup B b) 1) 1) = 1
      rw [map_one, map_one]) (Subsingleton.elim _ _))

/-- **Simply connected aspherical loop augmentation**: when `π₁(B, b)` is a subsingleton and
`π_{n+2}(B, b)` is a subsingleton for all `n : ℕ`, the loop-chain augmentation
`ε_b : C_*(Ω_b B; R) → R` induces a bijection on cohomology. -/
theorem bijective_cohomologyMap_loopChainAugmentation
    [Subsingleton (FundamentalGroup B b)] (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) :
    Function.Bijective (loopChainAugmentation B b R).cohomologyMap := by
  let ε := loopChainAugmentation B b R
  let ι := groupAlgebraLoopChainCohomologyAlgEquiv R hB
  let α := trivialGroupAlgebraEquiv (B := B) (b := b) R
  let e0 := algEquivCohomologyOfZero (trivialGrading R R)
  have hfn : ⇑ε.cohomologyMap ∘ ⇑ι = ⇑e0 ∘ ⇑α := funext fun x ↦ by
    change ε.cohomologyMap (ι.toAlgHom x) = e0 (α x)
    conv_lhs => rw [← α.symm_apply_apply x, show α.symm (α x) = algebraMap R _ (α x) from rfl,
      AlgHom.commutes]
    exact (ε.cohomologyMap.toAlgHom.commutes (α x)).trans (e0.commutes (α x)).symm
  rw [← Function.Bijective.of_comp_iff _ ι.bijective, hfn]
  exact e0.bijective.comp α.bijective

/-- **Cohomology of the loop chain algebra of a simply connected aspherical space**: the
augmentation induces an `R`-algebra isomorphism `H^*(C_*(Ω_b B; R)) ≃ₐ[R] R`. -/
def loopChainCohomologyAlgEquivBase
    [Subsingleton (FundamentalGroup B b)] (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) :
    (loopChain_isDGAlgebra B b R).Cohomology ≃ₐ[R] R :=
  (AlgEquiv.ofBijective (loopChainAugmentation B b R).cohomologyMap.toAlgHom
    (bijective_cohomologyMap_loopChainAugmentation R hB)).trans
    (algEquivCohomologyOfZero (trivialGrading R R)).symm

/-- Evaluating `loopChainCohomologyAlgEquivBase` applies the augmentation on cohomology followed by
the inverse of `algEquivCohomologyOfZero`. -/
@[simp, grind =] theorem loopChainCohomologyAlgEquivBase_apply
    [Subsingleton (FundamentalGroup B b)] (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b))
    (x : (loopChain_isDGAlgebra B b R).Cohomology) :
    loopChainCohomologyAlgEquivBase R hB x =
      (algEquivCohomologyOfZero (trivialGrading R R)).symm
        ((loopChainAugmentation B b R).cohomologyMap x) := (rfl)

/-- The inverse of `loopChainCohomologyAlgEquivBase` sends a scalar `r : R` to `algebraMap R _ r`
in loop-chain cohomology. -/
@[simp, grind =] theorem loopChainCohomologyAlgEquivBase_symm_apply
    [Subsingleton (FundamentalGroup B b)] (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) (r : R) :
    (loopChainCohomologyAlgEquivBase R hB).symm r =
      algebraMap R (loopChain_isDGAlgebra B b R).Cohomology r := by
  apply (loopChainCohomologyAlgEquivBase R hB).injective
  rw [AlgEquiv.apply_symm_apply, loopChainCohomologyAlgEquivBase_apply,
    show (loopChainAugmentation B b R).cohomologyMap
      (algebraMap R (loopChain_isDGAlgebra B b R).Cohomology r) =
      algebraMap R (isDGAlgebra_trivialGrading R).Cohomology r from
      (loopChainAugmentation B b R).cohomologyMap.toAlgHom.commutes r, AlgEquiv.commutes]
  exact (Algebra.algebraMap_self_apply r).symm

end DGLocalSystem

end AsphericalContractible

end PaperLib

end
