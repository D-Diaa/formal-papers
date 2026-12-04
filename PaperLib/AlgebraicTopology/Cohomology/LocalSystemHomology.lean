/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Cohomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation

/-!
# Homology Representation and Classical Local System Functors on DG Local Systems

For a pointed space `(B, b)` and commutative ring `R`, the cohomology of a differential graded
local system `𝓕 : TauCeti.DGLocalSystem B b R` inherits a canonical action of `π₁(B, b)` via the
degree-zero map `R[π₁(B, b)] → H^*(C_*(Ω_b B; R))`. This module constructs the resulting additive
homology functors and establishes their quasi-isomorphism, pullback, and classical-comparison
properties under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Total and degree-`p` cohomology representation functors**: additive functors
   `cohomologyRepFunctor` and `cohomologyGradingRepFunctor` into `Rep R (FundamentalGroup B b)`,
   with explicit object/morphism evaluation lemmas, the quasi-isomorphism characterizations
   `isQuasiIso_iff_isIso_cohomologyRepFunctor_map` and
   `isQuasiIso_iff_forall_isIso_cohomologyGradingRepFunctor_map`, and based pullback compatibilities
   `cohomologyRepPullbackIso` and `cohomologyGradingRepPullbackIso`.
2. **Path-connected classical local system functors**: the additive extension functor
   `repToLocalCoefficientSystem` (valid over any ring `R` and independent universes) and the
   degree-`p` classical homology local system functor `homologyLocalSystemFunctor`, characterizing
   quasi-isomorphisms via `isQuasiIso_iff_forall_isIso_homologyLocalSystemFunctor_map`.
3. **Classical monodromy comparison**: for classical degree-zero local systems, degree-zero
   cohomology recovers the classical monodromy functor (`classicalCohomologyGradingZeroIso`), while
   all nonzero degrees vanish (`isZero_cohomologyGradingRepFunctor_classicalDGLocalSystem`).

## Main definitions

* `PaperLib.DGLocalSystem.cohomologyRepFunctor`: total cohomology representation functor
  `H^* : DGLocalSystem B b R ⥤ Rep R (FundamentalGroup B b)`.
* `PaperLib.DGLocalSystem.cohomologyGradingRepFunctor`: degree-`p` cohomology representation
  functor `H^p : DGLocalSystem B b R ⥤ Rep R (FundamentalGroup B b)`.
* `PaperLib.DGLocalSystem.repToLocalCoefficientSystem`: additive functor extending representations
  of `π₁(X, x)` over any ring `R` on a path-connected space `X` to classical local coefficient
  systems on `Π₁(X)`.
* `PaperLib.DGLocalSystem.homologyLocalSystemFunctor`: degree-`p` homology classical local system
  functor `𝓗^p : DGLocalSystem X x R ⥤ LocalCoefficientSystem R X`.
* `PaperLib.DGLocalSystem.cohomologyRepPullbackIso`,
  `PaperLib.DGLocalSystem.cohomologyGradingRepPullbackIso`: natural isomorphisms identifying
  cohomology of a pulled-back DG local system with representation restriction along `π₁(f)`.
* `PaperLib.DGLocalSystem.classicalCohomologyGradingZeroIso`: natural isomorphism identifying
  degree-zero cohomology of classical DG local systems with classical monodromy.

## Main results

* `PaperLib.DGRightModule.cohomologyMap_smul`,
  `PaperLib.DGRightModule.cohomologyMap_cohomologyAction`,
  `PaperLib.DGRightModule.cohomologyMap_mem_cohomologyGrading`: `R`-linearity, `H^*(A)`-action
  equivariance, and degree preservation of induced cohomology maps on right DG modules.
* `PaperLib.DGLocalSystem.cohomologyRepFunctor_obj`,
  `PaperLib.DGLocalSystem.cohomologyRepFunctor_map_apply`,
  `PaperLib.DGLocalSystem.cohomologyGradingRepFunctor_obj`,
  `PaperLib.DGLocalSystem.coe_cohomologyGradingRepFunctor_map_apply`: object and morphism
  evaluation API for `cohomologyRepFunctor` and `cohomologyGradingRepFunctor`.
* `PaperLib.DGLocalSystem.instAdditiveCohomologyRepFunctor`,
  `PaperLib.DGLocalSystem.instAdditiveCohomologyGradingRepFunctor`,
  `PaperLib.DGLocalSystem.instAdditiveRepToLocalCoefficientSystem`,
  `PaperLib.DGLocalSystem.instAdditiveHomologyLocalSystemFunctor`: additivity of all four homology
  and extension functors.
* `PaperLib.DGLocalSystem.isQuasiIso_iff_isIso_cohomologyRepFunctor_map`,
  `PaperLib.DGLocalSystem.isQuasiIso_iff_forall_isIso_cohomologyGradingRepFunctor_map`,
  `PaperLib.DGLocalSystem.isQuasiIso_iff_forall_isIso_homologyLocalSystemFunctor_map`:
  quasi-isomorphism characterizations via total cohomology, degreewise cohomology, and classical
  homology local systems.
* `PaperLib.DGLocalSystem.cohomologyRepPullbackIso_hom_app_apply`,
  `PaperLib.DGLocalSystem.coe_cohomologyGradingRepPullbackIso_hom_app_apply`: component evaluation
  API for the pullback natural isomorphisms.
* `PaperLib.DGLocalSystem.repToLocalCoefficientSystem_obj`,
  `PaperLib.DGLocalSystem.repToLocalCoefficientSystem_map_app`,
  `PaperLib.DGLocalSystem.homologyLocalSystemFunctor_obj`,
  `PaperLib.DGLocalSystem.homologyLocalSystemFunctor_map`: evaluation API for the classical local
  system functors.
* `PaperLib.DGLocalSystem.coe_classicalCohomologyGradingZeroIso_inv_app_apply`,
  `PaperLib.DGLocalSystem.classicalCohomologyGradingZeroIso_hom_app_mk`,
  `PaperLib.DGLocalSystem.isZero_cohomologyGradingRepFunctor_classicalDGLocalSystem`: explicit
  component formulas for degree-zero monodromy recovery and vanishing in nonzero degrees.

## References

* J. F. Adams, *On the cobar construction* (1956), Proc. Natl. Acad. Sci. U.S.A. 42, 409–412,
  doi:10.1073/pnas.42.7.409, MR79266.
* G. W. Whitehead, *Elements of Homotopy Theory* (1978), Graduate Texts in Mathematics 61, Chapter
  VI, §1, doi:10.1007/978-1-4612-6318-0, ISBN 0-387-90336-4, MR516508.
* J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology* (2001), Graduate Studies in
  Mathematics 35, Chapter 5, doi:10.1090/gsm/035, ISBN 0-8218-2160-1, MR1841974.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory* (2001), Graduate Texts in
  Mathematics 205, Part I, §§3–6, doi:10.1007/978-1-4613-0105-9, ISBN 0-387-95068-0, MR1802847.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, §3.H,
  ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

DG local system, local coefficient system, monodromy representation, quasi-isomorphism,
Moore loop space
-/

public section

noncomputable section

namespace PaperLib

open CategoryTheory MulOpposite TauCeti
open scoped DirectSum Topology

/-! ### Internal DGA cohomology and equivariance adapters -/

section GeneralDGA
universe uR uA uB uM uN uP
variable {R : Type uR} {A : Type uA} {B : Type uB} [CommRing R] [Ring A] [Ring B]
  [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}

section Unbundled
variable {M : Type uM} {N : Type uN} {P : Type uP}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup P] [Module R P] [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P]
  {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N} {ℳP : ℤ → Submodule R P}
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [DirectSum.Decomposition ℳP]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳP]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dP : P →ₗ[R] P}
  {hM : IsDGRightModule hA ℳ dM} {hN : IsDGRightModule hA 𝒩 dN} {hP : IsDGRightModule hA ℳP dP}

/-- The induced cohomology map `φ.cohomologyMap` of a right DG module morphism is `R`-linear
with respect to scalar multiplication. -/
theorem DGRightModule.cohomologyMap_smul (φ : DGRightModuleHom hM hN) (r : R)
    (x : hM.Cohomology) :
    φ.cohomologyMap (r • x) = r • φ.cohomologyMap x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, φ.cohomologyMap_mk, φ.cohomologyMap_mk,
    ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [φ.cyclesMap_apply_coe, SetLike.val_smul_of_tower, SetLike.val_smul_of_tower,
    φ.cyclesMap_apply_coe]
  exact φ.toLinearMap.map_smul_of_tower r (z : M)

/-- The induced cohomology map `φ.cohomologyMap` of a right DG module morphism intertwines the
cohomology action of `H^*(A)`. -/
theorem DGRightModule.cohomologyMap_cohomologyAction (φ : DGRightModuleHom hM hN)
    (c : hA.Cohomology) (x : hM.Cohomology) :
    φ.cohomologyMap ((hM.cohomologyAction c).unop x) =
      (hN.cohomologyAction c).unop (φ.cohomologyMap x) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [IsDGRightModule.cohomologyAction_mk, IsDGRightModule.cohomologyAction_mk]
  have hm := hM.op_quotientMk_smul (op w) x
  have hn := hN.op_quotientMk_smul (op w) (φ.cohomologyMap x)
  simp only [unop_op] at hm hn; rw [← hm, ← hn]
  exact φ.cohomologyMap.map_smul (op (Ideal.Quotient.mk _ w)) x

/-- The induced cohomology map `φ.cohomologyMap` of a right DG module morphism preserves each
homogeneous cohomology grading piece `H^p`. -/
theorem DGRightModule.cohomologyMap_mem_cohomologyGrading (φ : DGRightModuleHom hM hN)
    {p : ℤ} {x : hM.Cohomology} (hx : x ∈ hM.cohomologyGrading p) :
    φ.cohomologyMap x ∈ hN.cohomologyGrading p := by
  obtain ⟨z, hz, rfl⟩ := hM.mem_cohomologyGrading.mp hx
  rw [φ.cohomologyMap_mk]
  exact hN.quotientMk_mem_cohomologyGrading (φ.cyclesMap_apply_coe z ▸ Graded.map_mem φ hz)

private def cohomologyBaseLinearMap (φ : DGRightModuleHom hM hN) :
    hM.Cohomology →ₗ[R] hN.Cohomology where
  toFun := φ.cohomologyMap
  map_add' := map_add φ.cohomologyMap
  map_smul' r x := DGRightModule.cohomologyMap_smul φ r x

@[simp] private theorem cohomologyBaseLinearMap_apply (φ : DGRightModuleHom hM hN)
    (x : hM.Cohomology) : cohomologyBaseLinearMap φ x = φ.cohomologyMap x := (rfl)

@[simp] private theorem cohomologyBaseLinearMap_id :
    cohomologyBaseLinearMap (DGRightModuleHom.id hM) = LinearMap.id :=
  LinearMap.ext fun x ↦ LinearMap.congr_fun DGRightModuleHom.cohomologyMap_id x

@[simp] private theorem cohomologyBaseLinearMap_comp (ψ : DGRightModuleHom hN hP)
    (φ : DGRightModuleHom hM hN) :
    cohomologyBaseLinearMap (ψ.comp φ) =
      (cohomologyBaseLinearMap ψ).comp (cohomologyBaseLinearMap φ) :=
  LinearMap.ext fun x ↦ LinearMap.congr_fun (DGRightModuleHom.cohomologyMap_comp ψ φ) x

private theorem cohomologyBaseLinearMap_cohomologyAction (φ : DGRightModuleHom hM hN)
    (c : hA.Cohomology) (x : hM.Cohomology) :
    cohomologyBaseLinearMap φ ((hM.cohomologyAction c).unop x) =
      (hN.cohomologyAction c).unop (cohomologyBaseLinearMap φ x) :=
  DGRightModule.cohomologyMap_cohomologyAction φ c x

private theorem cohomologyBaseLinearMap_mem_cohomologyGrading (φ : DGRightModuleHom hM hN)
    {p : ℤ} {x : hM.Cohomology} (hx : x ∈ hM.cohomologyGrading p) :
    cohomologyBaseLinearMap φ x ∈ hN.cohomologyGrading p :=
  DGRightModule.cohomologyMap_mem_cohomologyGrading φ hx

private def cohomologyGradingLinearMap (p : ℤ) (φ : DGRightModuleHom hM hN) :
    hM.cohomologyGrading p →ₗ[R] hN.cohomologyGrading p :=
  ((cohomologyBaseLinearMap φ).comp (hM.cohomologyGrading p).subtype).codRestrict
    (hN.cohomologyGrading p) fun x ↦ cohomologyBaseLinearMap_mem_cohomologyGrading φ x.2

@[simp] private theorem coe_cohomologyGradingLinearMap_apply (p : ℤ) (φ : DGRightModuleHom hM hN)
    (x : hM.cohomologyGrading p) :
    (cohomologyGradingLinearMap p φ x : hN.Cohomology) = cohomologyBaseLinearMap φ x := (rfl)

@[simp] private theorem cohomologyGradingLinearMap_id (p : ℤ) :
    cohomologyGradingLinearMap p (DGRightModuleHom.id hM) = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext (by simp)

@[simp] private theorem cohomologyGradingLinearMap_comp (p : ℤ) (ψ : DGRightModuleHom hN hP)
    (φ : DGRightModuleHom hM hN) :
    cohomologyGradingLinearMap p (ψ.comp φ) =
      (cohomologyGradingLinearMap p ψ).comp (cohomologyGradingLinearMap p φ) :=
  LinearMap.ext fun _ ↦ Subtype.ext (by simp)

private theorem isQuasiIso_iff_forall_bijective_cohomologyGradingLinearMap
    (φ : DGRightModuleHom hM hN) :
    φ.IsQuasiIso ↔ ∀ p : ℤ, Function.Bijective (cohomologyGradingLinearMap p φ) := by
  rw [DGRightModuleHom.isQuasiIso_iff]
  change Function.Bijective (cohomologyBaseLinearMap φ) ↔ _
  let eM := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hM.isInternal_cohomologyGrading
  let eN := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hN.isInternal_cohomologyGrading
  have hcomm : (cohomologyBaseLinearMap φ).comp eM.toLinearMap =
      eN.toLinearMap.comp (DirectSum.lmap fun p ↦ cohomologyGradingLinearMap p φ) :=
    DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ by
      change cohomologyBaseLinearMap φ (DirectSum.coeLinearMap _ (DirectSum.lof R ℤ _ p x)) =
        DirectSum.coeLinearMap _
          (DirectSum.lmap (fun q ↦ cohomologyGradingLinearMap q φ) (DirectSum.lof R ℤ _ p x))
      rw [DirectSum.lmap_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        DirectSum.coeLinearMap_of, coe_cohomologyGradingLinearMap_apply]
  rw [← Function.Bijective.of_comp_iff _ eM.bijective,
    show ⇑(cohomologyBaseLinearMap φ) ∘ ⇑eM =
      ⇑eN ∘ ⇑(DirectSum.lmap fun p ↦ cohomologyGradingLinearMap p φ) from
      funext (LinearMap.congr_fun hcomm),
    Function.Bijective.of_comp_iff' eN.bijective]
  refine ⟨fun hbij p ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩, fun hall ↦ ?_⟩
  · have h : DirectSum.lof R ℤ _ p x = DirectSum.lof R ℤ _ p y :=
      hbij.1 (by rw [DirectSum.lmap_lof, DirectSum.lmap_lof, hxy])
    simpa using congrArg (· p) h
  · obtain ⟨w, hw⟩ := hbij.2 (DirectSum.lof R ℤ _ p y)
    exact ⟨w p, by simpa using congrArg (· p) hw⟩
  · let eqv : ∀ p : ℤ, hM.cohomologyGrading p ≃ₗ[R] hN.cohomologyGrading p :=
      fun p ↦ LinearEquiv.ofBijective (cohomologyGradingLinearMap p φ) (hall p)
    rw [show DirectSum.lmap (fun p ↦ cohomologyGradingLinearMap p φ) =
      (DirectSum.congrLinearEquiv eqv).toLinearMap from
      (DirectSum.congrLinearEquiv_toLinearMap eqv).symm]
    exact (DirectSum.congrLinearEquiv eqv).bijective

end Unbundled

section TrivialGrading
variable {M : Type uM} {N : Type uN}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece (trivialGrading R M)]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece (trivialGrading R N)]

private def cycleOfZeroLinearMap
    (hM : IsDGRightModule hA (trivialGrading R M) (0 : M →ₗ[R] M)) : M →ₗ[R] hM.cycles :=
  (LinearMap.id : M →ₗ[R] M).codRestrict (hM.cycles.restrictScalars R) fun _ ↦
    hM.mem_cycles.mpr rfl

@[simp] private theorem coe_cycleOfZeroLinearMap_apply
    (hM : IsDGRightModule hA (trivialGrading R M) (0 : M →ₗ[R] M)) (m : M) :
    (cycleOfZeroLinearMap hM m : M) = m := (rfl)

private def trivialGradingCohomologyZeroEquiv
    (hM : IsDGRightModule hA (trivialGrading R M) (0 : M →ₗ[R] M)) :
    M ≃ₗ[R] hM.cohomologyGrading 0 :=
  LinearEquiv.ofBijective
    (((hM.boundaries.mkQ.restrictScalars R).comp (cycleOfZeroLinearMap hM)).codRestrict
      (hM.cohomologyGrading 0) fun _ ↦
        hM.quotientMk_mem_cohomologyGrading (by rw [trivialGrading_zero]; exact Submodule.mem_top))
    ⟨fun _ _ hmn ↦ by
      obtain ⟨_, hw⟩ := hM.mem_boundaries.mp
        ((Submodule.Quotient.eq _).mp (congrArg Subtype.val hmn))
      exact sub_eq_zero.mp (by simpa using hw.symm),
     fun y ↦ by
      obtain ⟨z, -, hzy⟩ := hM.mem_cohomologyGrading.mp y.2
      exact ⟨(z : M), Subtype.ext <| by
        change Submodule.Quotient.mk (cycleOfZeroLinearMap hM (z : M)) = (y : hM.Cohomology)
        rw [show cycleOfZeroLinearMap hM (z : M) = z from Subtype.ext rfl, hzy]⟩⟩

@[simp] private theorem coe_trivialGradingCohomologyZeroEquiv_apply
    (hM : IsDGRightModule hA (trivialGrading R M) (0 : M →ₗ[R] M)) (m : M) :
    (trivialGradingCohomologyZeroEquiv hM m : hM.Cohomology) =
      Submodule.Quotient.mk (cycleOfZeroLinearMap hM m) := (rfl)

private theorem trivialGradingCohomologyZeroEquiv_action
    (hM : IsDGRightModule hA (trivialGrading R M) (0 : M →ₗ[R] M)) (w : hA.cycles) (m : M) :
    (trivialGradingCohomologyZeroEquiv hM (op (w : A) • m) : hM.Cohomology) =
      (hM.cohomologyAction (Ideal.Quotient.mk hA.boundaries.asIdeal w)).unop
        (trivialGradingCohomologyZeroEquiv hM m) := by
  rw [coe_trivialGradingCohomologyZeroEquiv_apply, coe_trivialGradingCohomologyZeroEquiv_apply,
    hM.cohomologyAction_mk, ← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)

private theorem trivialGradingCohomologyZeroEquiv_naturality
    (hM : IsDGRightModule hA (trivialGrading R M) (0 : M →ₗ[R] M))
    (hN : IsDGRightModule hA (trivialGrading R N) (0 : N →ₗ[R] N))
    (φ : DGRightModuleHom hM hN) (m : M) :
    cohomologyGradingLinearMap 0 φ (trivialGradingCohomologyZeroEquiv hM m) =
      trivialGradingCohomologyZeroEquiv hN (φ m) :=
  Subtype.ext <| by
    rw [coe_cohomologyGradingLinearMap_apply, cohomologyBaseLinearMap_apply,
      coe_trivialGradingCohomologyZeroEquiv_apply, coe_trivialGradingCohomologyZeroEquiv_apply,
      φ.cohomologyMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (φ.cyclesMap_apply_coe _))

private theorem subsingleton_cohomologyGrading_of_trivialGrading
    (hM : IsDGRightModule hA (trivialGrading R M) (0 : M →ₗ[R] M)) {p : ℤ} (hp : p ≠ 0) :
    Subsingleton (hM.cohomologyGrading p) :=
  ⟨fun u v ↦ Subtype.ext <| by
    have hzero : ∀ w : hM.cohomologyGrading p, (w : hM.Cohomology) = 0 := fun w ↦ by
      obtain ⟨z, hz, hzw⟩ := hM.mem_cohomologyGrading.mp w.2
      rw [trivialGrading_eq_bot _ _ hp, Submodule.mem_bot] at hz
      rw [← hzw, show z = 0 from Subtype.ext hz, Submodule.Quotient.mk_zero]
    exact (hzero u).trans (hzero v).symm⟩

end TrivialGrading

private def restrictScalarsObjCohomologyEquiv (f : DGAlgHom hA hB)
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.Cohomology ≃ₗ[R]
      M.isDGRightModule.Cohomology :=
  LinearEquiv.ofLinearMap
    (cohomologyBaseLinearMap (DGRightModuleCat.restrictScalarsObjIso f M).hom)
    (cohomologyBaseLinearMap (DGRightModuleCat.restrictScalarsObjIso f M).inv)
    (by rw [← cohomologyBaseLinearMap_comp, ← DGRightModuleCat.comp_eq_comp,
          (DGRightModuleCat.restrictScalarsObjIso f M).inv_hom_id]
        exact cohomologyBaseLinearMap_id)
    (by rw [← cohomologyBaseLinearMap_comp, ← DGRightModuleCat.comp_eq_comp,
          (DGRightModuleCat.restrictScalarsObjIso f M).hom_inv_id]
        exact cohomologyBaseLinearMap_id) ≪≫ₗ
    M.isDGRightModule.restrictScalarsCohomologyEquiv f

private theorem restrictScalarsObjCohomologyEquiv_apply (f : DGAlgHom hA hB)
    (M : DGRightModuleCat.{uR, uB, uM} hB)
    (x : ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.Cohomology) :
    restrictScalarsObjCohomologyEquiv f M x =
      M.isDGRightModule.restrictScalarsCohomologyEquiv f
        (cohomologyBaseLinearMap (DGRightModuleCat.restrictScalarsObjIso f M).hom x) := (rfl)

private theorem restrictScalarsObjCohomologyEquiv_naturality (f : DGAlgHom hA hB)
    {M N : DGRightModuleCat.{uR, uB, uM} hB} (g : M ⟶ N)
    (x : ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.Cohomology) :
    restrictScalarsObjCohomologyEquiv f N
        (cohomologyBaseLinearMap ((DGRightModuleCat.restrictScalars f).map g) x) =
      cohomologyBaseLinearMap g (restrictScalarsObjCohomologyEquiv f M x) := by
  have hnat := DFunLike.congr_fun
    (congrArg cohomologyBaseLinearMap (DGRightModuleCat.restrictScalarsObjIso_hom_naturality f g)) x
  rw [DGRightModuleCat.comp_eq_comp, DGRightModuleCat.comp_eq_comp, cohomologyBaseLinearMap_comp,
    cohomologyBaseLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at hnat
  rw [restrictScalarsObjCohomologyEquiv_apply, restrictScalarsObjCohomologyEquiv_apply, hnat]
  generalize cohomologyBaseLinearMap (DGRightModuleCat.restrictScalarsObjIso f M).hom x = y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [cohomologyBaseLinearMap_apply, DGRightModuleHom.cohomologyMap_mk,
    N.isDGRightModule.restrictScalarsCohomologyEquiv_mk,
    M.isDGRightModule.restrictScalarsCohomologyEquiv_mk,
    cohomologyBaseLinearMap_apply, DGRightModuleHom.cohomologyMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change ((g.restrictScalars f).cyclesMap z : DGRightModule.RestrictScalars f N).val =
    (g.cyclesMap ⟨z.1.val, _⟩ : N)
  rw [DGRightModuleHom.cyclesMap_apply_coe, DGRightModuleHom.cyclesMap_apply_coe]
  exact DGRightModuleHom.val_restrictScalars f g z.1

private theorem restrictScalarsObjCohomologyEquiv_cohomologyAction (f : DGAlgHom hA hB)
    (M : DGRightModuleCat.{uR, uB, uM} hB) (c : hA.Cohomology)
    (x : ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.Cohomology) :
    restrictScalarsObjCohomologyEquiv f M
        ((((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.cohomologyAction c).unop
          x) =
      (M.isDGRightModule.cohomologyAction (f.cohomologyMap c)).unop
        (restrictScalarsObjCohomologyEquiv f M x) := by
  rw [restrictScalarsObjCohomologyEquiv_apply, restrictScalarsObjCohomologyEquiv_apply,
    cohomologyBaseLinearMap_cohomologyAction]
  exact M.isDGRightModule.restrictScalarsCohomologyEquiv_cohomologyAction f c _

private def restrictScalarsObjCohomologyGradingEquiv (f : DGAlgHom hA hB)
    (M : DGRightModuleCat.{uR, uB, uM} hB) (p : ℤ) :
    ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.cohomologyGrading p ≃ₗ[R]
      M.isDGRightModule.cohomologyGrading p :=
  LinearEquiv.ofLinearMap
    (cohomologyGradingLinearMap p (DGRightModuleCat.restrictScalarsObjIso f M).hom)
    (cohomologyGradingLinearMap p (DGRightModuleCat.restrictScalarsObjIso f M).inv)
    (by rw [← cohomologyGradingLinearMap_comp, ← DGRightModuleCat.comp_eq_comp,
          (DGRightModuleCat.restrictScalarsObjIso f M).inv_hom_id]
        exact cohomologyGradingLinearMap_id p)
    (by rw [← cohomologyGradingLinearMap_comp, ← DGRightModuleCat.comp_eq_comp,
          (DGRightModuleCat.restrictScalarsObjIso f M).hom_inv_id]
        exact cohomologyGradingLinearMap_id p) ≪≫ₗ
    M.isDGRightModule.restrictScalarsCohomologyGradingEquiv f p

@[simp] private theorem coe_restrictScalarsObjCohomologyGradingEquiv_apply (f : DGAlgHom hA hB)
    (M : DGRightModuleCat.{uR, uB, uM} hB) (p : ℤ)
    (x : ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.cohomologyGrading p) :
    (restrictScalarsObjCohomologyGradingEquiv f M p x : M.isDGRightModule.Cohomology) =
      restrictScalarsObjCohomologyEquiv f M x :=
  M.isDGRightModule.coe_restrictScalarsCohomologyGradingEquiv_apply f p _

private structure ActionSpec (G : Type*) [Monoid G] (hA : IsDGAlgebra 𝒜 dA) where
  rep : ∀ M : DGRightModuleCat.{uR, uA, uM} hA, Representation R G M.isDGRightModule.Cohomology
  cls : G → hA.Cohomology
  eq : ∀ M g, rep M g = (M.isDGRightModule.cohomologyAction (cls g)).unop

private structure GradingActionSpec (p : ℤ) (G : Type*) [Monoid G] (hA : IsDGAlgebra 𝒜 dA) where
  rep : ∀ M : DGRightModuleCat.{uR, uA, uM} hA,
    Representation R G (M.isDGRightModule.cohomologyGrading p)
  cls : G → hA.Cohomology
  eq : ∀ M g (x : M.isDGRightModule.cohomologyGrading p),
    (rep M g x : M.isDGRightModule.Cohomology) =
      (M.isDGRightModule.cohomologyAction (cls g)).unop (x : M.isDGRightModule.Cohomology)

section AbstractFunctor
variable {G G' : Type*} [Monoid G] [Monoid G']

private def mkRepFunctor (S : ActionSpec.{uR, uA, uM} G hA) :
    DGRightModuleCat.{uR, uA, uM} hA ⥤ Rep.{uM} R G where
  obj M := Rep.of (S.rep M)
  map {M N} φ := Rep.ofHom ⟨cohomologyBaseLinearMap φ, fun g ↦ LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, S.eq M g, S.eq N g]
    exact cohomologyBaseLinearMap_cohomologyAction φ (S.cls g) x⟩
  map_id _ := Rep.hom_ext <| Representation.IntertwiningMap.ext cohomologyBaseLinearMap_id
  map_comp φ ψ := Rep.hom_ext <| Representation.IntertwiningMap.ext <| by
    change cohomologyBaseLinearMap (φ ≫ ψ) =
      (cohomologyBaseLinearMap ψ).comp (cohomologyBaseLinearMap φ)
    rw [DGRightModuleCat.comp_eq_comp, cohomologyBaseLinearMap_comp]

private def mkGradingRepFunctor {p : ℤ} (S : GradingActionSpec.{uR, uA, uM} p G hA) :
    DGRightModuleCat.{uR, uA, uM} hA ⥤ Rep.{uM} R G where
  obj M := Rep.of (S.rep M)
  map {M N} φ := Rep.ofHom ⟨cohomologyGradingLinearMap p φ, fun g ↦
    LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_cohomologyGradingLinearMap_apply,
        S.eq M g x, S.eq N g _, coe_cohomologyGradingLinearMap_apply]
      exact cohomologyBaseLinearMap_cohomologyAction φ (S.cls g) x⟩
  map_id _ := Rep.hom_ext <| Representation.IntertwiningMap.ext (cohomologyGradingLinearMap_id p)
  map_comp φ ψ := Rep.hom_ext <| Representation.IntertwiningMap.ext <| by
    change cohomologyGradingLinearMap p (φ ≫ ψ) =
      (cohomologyGradingLinearMap p ψ).comp (cohomologyGradingLinearMap p φ)
    rw [DGRightModuleCat.comp_eq_comp, cohomologyGradingLinearMap_comp]

private theorem isQuasiIso_iff_isIso_mkRepFunctor_map (S : ActionSpec.{uR, uA, uM} G hA)
    {M N : DGRightModuleCat.{uR, uA, uM} hA} (φ : M ⟶ N) :
    DGRightModuleCat.IsQuasiIso φ ↔ IsIso ((mkRepFunctor S).map φ) := by
  change DGRightModuleHom.IsQuasiIso φ ↔ _
  rw [DGRightModuleHom.isQuasiIso_iff, CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  exact Iff.rfl

private theorem isQuasiIso_iff_forall_isIso_mkGradingRepFunctor_map
    (S : ∀ p : ℤ, GradingActionSpec.{uR, uA, uM} p G hA)
    {M N : DGRightModuleCat.{uR, uA, uM} hA} (φ : M ⟶ N) :
    DGRightModuleCat.IsQuasiIso φ ↔ ∀ p : ℤ, IsIso ((mkGradingRepFunctor (S p)).map φ) := by
  change DGRightModuleHom.IsQuasiIso φ ↔ _
  rw [isQuasiIso_iff_forall_bijective_cohomologyGradingLinearMap]
  refine forall_congr' fun p ↦ ?_
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]; exact Iff.rfl

private def mkRestrictRepNatIso (f : DGAlgHom hA hB) (α : G →* G')
    (SA : ActionSpec.{uR, uA, uM} G hA) (SB : ActionSpec.{uR, uB, uM} G' hB)
    (hc : ∀ g : G, f.cohomologyMap (SA.cls g) = SB.cls (α g)) :
    DGRightModuleCat.restrictScalars f ⋙ mkRepFunctor SA ≅
      mkRepFunctor SB ⋙ Rep.resFunctor α :=
  NatIso.ofComponents
    (fun M ↦ Rep.mkIso <| Representation.Equiv.mk (restrictScalarsObjCohomologyEquiv f M) fun g ↦
      LinearMap.ext fun x ↦ by
        change restrictScalarsObjCohomologyEquiv f M
            (SA.rep ((DGRightModuleCat.restrictScalars f).obj M) g x) =
          SB.rep M (α g) (restrictScalarsObjCohomologyEquiv f M x)
        rw [SA.eq, SB.eq, ← hc g]
        exact restrictScalarsObjCohomologyEquiv_cohomologyAction f M (SA.cls g) x)
    (fun g ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
      restrictScalarsObjCohomologyEquiv_naturality f g x)

private def mkRestrictGradingRepNatIso {p : ℤ} (f : DGAlgHom hA hB) (α : G →* G')
    (SA : GradingActionSpec.{uR, uA, uM} p G hA) (SB : GradingActionSpec.{uR, uB, uM} p G' hB)
    (hc : ∀ g : G, f.cohomologyMap (SA.cls g) = SB.cls (α g)) :
    DGRightModuleCat.restrictScalars f ⋙ mkGradingRepFunctor SA ≅
      mkGradingRepFunctor SB ⋙ Rep.resFunctor α :=
  NatIso.ofComponents
    (fun M ↦ Rep.mkIso <| Representation.Equiv.mk
      (restrictScalarsObjCohomologyGradingEquiv f M p) fun g ↦
        LinearMap.ext fun x ↦ Subtype.ext <| by
          let x' := SA.rep ((DGRightModuleCat.restrictScalars f).obj M) g x
          change (restrictScalarsObjCohomologyGradingEquiv f M p x' :
              M.isDGRightModule.Cohomology) =
            (SB.rep M (α g) (restrictScalarsObjCohomologyGradingEquiv f M p x) :
              M.isDGRightModule.Cohomology)
          rw [coe_restrictScalarsObjCohomologyGradingEquiv_apply, SA.eq, SB.eq,
            coe_restrictScalarsObjCohomologyGradingEquiv_apply, ← hc g]
          exact restrictScalarsObjCohomologyEquiv_cohomologyAction f M (SA.cls g) x)
    (fun {M N} g ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
      Subtype.ext <| by
        let x₀ : ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule.cohomologyGrading p :=
          x
        change (restrictScalarsObjCohomologyGradingEquiv f N p
            (cohomologyGradingLinearMap p ((DGRightModuleCat.restrictScalars f).map g) x₀) :
            N.isDGRightModule.Cohomology) =
          (cohomologyGradingLinearMap p g (restrictScalarsObjCohomologyGradingEquiv f M p x₀) :
            N.isDGRightModule.Cohomology)
        rw [coe_restrictScalarsObjCohomologyGradingEquiv_apply,
          coe_cohomologyGradingLinearMap_apply, coe_cohomologyGradingLinearMap_apply,
          coe_restrictScalarsObjCohomologyGradingEquiv_apply]
        exact restrictScalarsObjCohomologyEquiv_naturality f g x₀.1)

private def mkClassicalZeroNatIso {C : Type*} [Category C] (M₀ : C → Type uM)
    [∀ X, AddCommGroup (M₀ X)] [∀ X, Module R (M₀ X)] [∀ X, Module Aᵐᵒᵖ (M₀ X)]
    [∀ X, IsScalarTower R Aᵐᵒᵖ (M₀ X)] [∀ X, SetLike.GradedSMul
      (InternalGrading.ofDecomposition 𝒜).opposite.piece (trivialGrading R (M₀ X))]
    (hM₀ : ∀ X, IsDGRightModule hA (trivialGrading R (M₀ X)) (0 : M₀ X →ₗ[R] M₀ X))
    (ρ₀ : ∀ X, Representation R G (M₀ X))
    (φ₀ : ∀ {X Y}, (X ⟶ Y) → (DGRightModuleCat.of (hM₀ X) ⟶ DGRightModuleCat.of (hM₀ Y)))
    (ψ₀ : ∀ {X Y}, (X ⟶ Y) → (ρ₀ X).IntertwiningMap (ρ₀ Y))
    (hidφ : ∀ X, φ₀ (𝟙 X) = 𝟙 _) (hcompφ : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      φ₀ (f ≫ g) = φ₀ f ≫ φ₀ g) (hidψ : ∀ X, Rep.ofHom (ψ₀ (𝟙 X)) = 𝟙 _)
    (hcompψ : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      Rep.ofHom (ψ₀ (f ≫ g)) = Rep.ofHom (ψ₀ f) ≫ Rep.ofHom (ψ₀ g))
    (S : GradingActionSpec.{uR, uA, uM} 0 G hA)
    (hequiv : ∀ X g (m : M₀ X),
      (trivialGradingCohomologyZeroEquiv (hM₀ X) (ρ₀ X g m) : (hM₀ X).Cohomology) =
        ((hM₀ X).cohomologyAction (S.cls g)).unop (trivialGradingCohomologyZeroEquiv (hM₀ X) m))
    (hnat : ∀ {X Y : C} (u : X ⟶ Y) (m : M₀ X), ψ₀ u m = φ₀ u m) :
    ({ obj := fun X ↦ DGRightModuleCat.of (hM₀ X), map := φ₀,
       map_id := hidφ, map_comp := hcompφ } : C ⥤ DGRightModuleCat.{uR, uA, uM} hA) ⋙
      mkGradingRepFunctor S ≅
        ({ obj := fun X ↦ Rep.of (ρ₀ X), map := fun u ↦ Rep.ofHom (ψ₀ u),
           map_id := hidψ, map_comp := hcompψ } : C ⥤ Rep.{uM} R G) := by
  let G0 := mkGradingRepFunctor S
  let eRep : ∀ X : C, Rep.of (ρ₀ X) ≅ G0.obj (DGRightModuleCat.of (hM₀ X)) := fun X ↦
    Rep.mkIso <| Representation.Equiv.mk (trivialGradingCohomologyZeroEquiv (hM₀ X)) fun g ↦
      LinearMap.ext fun m ↦ Subtype.ext <| by
        change (trivialGradingCohomologyZeroEquiv (hM₀ X) (ρ₀ X g m) : (hM₀ X).Cohomology) =
          (S.rep (DGRightModuleCat.of (hM₀ X)) g (trivialGradingCohomologyZeroEquiv (hM₀ X) m) :
            (hM₀ X).Cohomology)
        rw [S.eq]; exact hequiv X g m
  refine NatIso.ofComponents (fun X ↦ (eRep X).symm) fun {X Y} u ↦ ?_
  change G0.map (φ₀ u) ≫ (eRep Y).inv = (eRep X).inv ≫ Rep.ofHom (ψ₀ u)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun m ↦ by
    change cohomologyGradingLinearMap 0 (φ₀ u) (trivialGradingCohomologyZeroEquiv (hM₀ X) m) =
      trivialGradingCohomologyZeroEquiv (hM₀ Y) (ψ₀ u m)
    rw [hnat u m]; exact trivialGradingCohomologyZeroEquiv_naturality (hM₀ X) (hM₀ Y) (φ₀ u) m

end AbstractFunctor
end GeneralDGA

namespace DGLocalSystem

/-! ### Path-connected representation extension to classical local coefficient systems -/

section RepToLocalSystem
universe uR uX uM
variable (R : Type uR) [Ring R] (X : TopCat.{uX}) [PathConnectedSpace X] (x : X)

/-- Additive functor extending representations of `π₁(X, x)` over any ring `R` on a path-connected
space `X` to classical local coefficient systems on `Π₁(X)`. -/
@[expose] def repToLocalCoefficientSystem :
    Rep.{uM} R (FundamentalGroup X x) ⥤ LocalCoefficientSystem.{uR, uX, uM} R X where
  obj V := LocalCoefficientSystem.ofRepresentation x V.ρ
  map {V W} u :=
    { app := fun _ ↦ ModuleCat.ofHom u.hom.toLinearMap
      naturality := fun {_ _} p ↦ ModuleCat.hom_ext <| LinearMap.ext fun (v : V.V) ↦ by
        change u.hom ((LocalCoefficientSystem.ofRepresentation x V.ρ).map p v) =
          (LocalCoefficientSystem.ofRepresentation x W.ρ).map p (u.hom v)
        rw [LocalCoefficientSystem.ofRepresentation_map_apply,
          LocalCoefficientSystem.ofRepresentation_map_apply]
        exact Rep.hom_comm_apply u _ v }
  map_id V := by
    ext y : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun (_ : V.V) ↦ rfl)
  map_comp {V _ _} _ _ := by
    ext y : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun (_ : V.V) ↦ rfl)

/-- On objects, `repToLocalCoefficientSystem` sends a representation `V` to the classical local
coefficient system `LocalCoefficientSystem.ofRepresentation x V.ρ`. -/
@[simp, grind =] theorem repToLocalCoefficientSystem_obj (V : Rep.{uM} R (FundamentalGroup X x)) :
    (repToLocalCoefficientSystem R X x).obj V = LocalCoefficientSystem.ofRepresentation x V.ρ :=
  rfl

/-- On morphisms, every fiber component of `(repToLocalCoefficientSystem R X x).map u` is
`ModuleCat.ofHom u.hom.toLinearMap`. -/
@[simp, grind =] theorem repToLocalCoefficientSystem_map_app
    {V W : Rep.{uM} R (FundamentalGroup X x)} (u : V ⟶ W) (y : FundamentalGroupoid X) :
    ((repToLocalCoefficientSystem R X x).map u).app y = ModuleCat.ofHom u.hom.toLinearMap :=
  rfl

variable {R X x} in
/-- Extending `π₁(X, x)`-representations to classical local systems is additive. -/
instance instAdditiveRepToLocalCoefficientSystem :
    (repToLocalCoefficientSystem.{uR, uX, uM} R X x).Additive where
  map_add {V _} _ _ := by
    ext y : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun (_ : V.V) ↦ rfl)

end RepToLocalSystem

/-! ### Homology representation functors, quasi-isomorphism criteria, and classical bridge -/

section HomologyFunctors
universe u uM
variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B']
  {b : B} {b' : B'} (R : Type u) [CommRing R]

/-- Local graded-action instance for DG local systems on `(B, b)` in the homology section. -/
local instance instGradedSMulHomology (𝓕 : DGLocalSystem.{uM} B b R) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition
      (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece 𝓕.grading := 𝓕.gradedSMul

/-- Local graded-action instance for DG local systems on `(B', b')` in the homology section. -/
local instance instGradedSMulHomology' (𝓕 : DGLocalSystem.{uM} B' b' R) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition
      (cubicalChainGrading (MooreLoopSpace B' b') R)).opposite.piece 𝓕.grading := 𝓕.gradedSMul

variable (B b) in
private def loopActionSpec :
    ActionSpec.{u, u, uM} (FundamentalGroup B b) (loopChain_isDGAlgebra B b R) where
  rep 𝓕 := 𝓕.isDGRightModule.cohomologyRepresentation
  cls g := groupAlgebraToLoopChainCohomology B b R (MonoidAlgebra.of R _ g⁻¹)
  eq 𝓕 g := 𝓕.isDGRightModule.cohomologyRepresentation_apply g

variable (B b) in
private def loopGradingActionSpec (p : ℤ) :
    GradingActionSpec.{u, u, uM} p (FundamentalGroup B b) (loopChain_isDGAlgebra B b R) where
  rep 𝓕 := 𝓕.isDGRightModule.cohomologyGradingRepresentation p
  cls g := groupAlgebraToLoopChainCohomology B b R (MonoidAlgebra.of R _ g⁻¹)
  eq 𝓕 g y := (𝓕.isDGRightModule.coe_cohomologyGradingRepresentation_apply p g y).trans
    (LinearMap.congr_fun (𝓕.isDGRightModule.cohomologyRepresentation_apply g) y)

variable (B b) in
/-- **Total homology representation functor** `H^* : DGLocalSystem B b R ⥤ Rep R π₁(B, b)`, sending
`𝓕` to its total cohomology equipped with the right action of `g⁻¹ ∈ R[π₁(B, b)]`. -/
@[expose] def cohomologyRepFunctor :
    DGLocalSystem.{uM} B b R ⥤ Rep.{uM} R (FundamentalGroup B b) where
  obj 𝓕 := Rep.of 𝓕.isDGRightModule.cohomologyRepresentation
  map {𝓕 𝓖} φ := Rep.ofHom ⟨
    ({ toFun := φ.cohomologyMap
       map_add' := map_add φ.cohomologyMap
       map_smul' := fun r x ↦ DGRightModule.cohomologyMap_smul φ r x } :
      𝓕.isDGRightModule.Cohomology →ₗ[R] 𝓖.isDGRightModule.Cohomology),
    fun g ↦ LinearMap.ext fun x ↦
      (congrArg φ.cohomologyMap
        (LinearMap.congr_fun (𝓕.isDGRightModule.cohomologyRepresentation_apply g) x)).trans <|
        (DGRightModule.cohomologyMap_cohomologyAction φ _ x).trans
          (LinearMap.congr_fun (𝓖.isDGRightModule.cohomologyRepresentation_apply g)
            (φ.cohomologyMap x)).symm⟩
  map_id _ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ LinearMap.congr_fun DGRightModuleHom.cohomologyMap_id x
  map_comp φ ψ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦
      (LinearMap.congr_fun
        (congrArg DGRightModuleHom.cohomologyMap (DGRightModuleCat.comp_eq_comp φ ψ)) x).trans
        (LinearMap.congr_fun (DGRightModuleHom.cohomologyMap_comp ψ φ) x)

variable (B b) in
/-- On objects, `cohomologyRepFunctor` sends `𝓕` to
`Rep.of 𝓕.isDGRightModule.cohomologyRepresentation`. -/
@[grind =] theorem cohomologyRepFunctor_obj (𝓕 : DGLocalSystem.{uM} B b R) :
    (cohomologyRepFunctor B b R).obj 𝓕 = Rep.of 𝓕.isDGRightModule.cohomologyRepresentation :=
  rfl

variable (B b) in
/-- On morphisms, `cohomologyRepFunctor` acts on total cohomology elements by `φ.cohomologyMap`. -/
@[simp, grind =] theorem cohomologyRepFunctor_map_apply {𝓕 𝓖 : DGLocalSystem.{uM} B b R}
    (φ : 𝓕 ⟶ 𝓖) (x : 𝓕.isDGRightModule.Cohomology) :
    ((cohomologyRepFunctor B b R).map φ).hom x = φ.cohomologyMap x :=
  rfl

variable {R} in
/-- Total cohomology `cohomologyRepFunctor` is an additive functor. -/
instance instAdditiveCohomologyRepFunctor : (cohomologyRepFunctor.{u, uM} B b R).Additive where
  map_add {_ _} φ ψ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ LinearMap.congr_fun (DGRightModuleHom.cohomologyMap_add φ ψ) x

variable (B b) in
/-- **Degree-`p` homology representation functor** `H^p : DGLocalSystem B b R ⥤ Rep R π₁(B, b)`,
sending `𝓕` to the `p`-th homogeneous cohomology piece `H^p(𝓕)` (`H_{-p}(𝓕)` in homological
grading) as a representation of `π₁(B, b)`. -/
@[expose] def cohomologyGradingRepFunctor (p : ℤ) :
    DGLocalSystem.{uM} B b R ⥤ Rep.{uM} R (FundamentalGroup B b) where
  obj 𝓕 := Rep.of (𝓕.isDGRightModule.cohomologyGradingRepresentation p)
  map {𝓕 𝓖} φ := Rep.ofHom ⟨
    ({ toFun := fun x ↦ ⟨φ.cohomologyMap x,
         DGRightModule.cohomologyMap_mem_cohomologyGrading φ x.2⟩
       map_add' := fun x y ↦ Subtype.ext (map_add φ.cohomologyMap x.1 y.1)
       map_smul' := fun r x ↦ Subtype.ext (DGRightModule.cohomologyMap_smul φ r x.1) } :
      𝓕.isDGRightModule.cohomologyGrading p →ₗ[R] 𝓖.isDGRightModule.cohomologyGrading p),
    fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <|
      (congrArg φ.cohomologyMap
        ((𝓕.isDGRightModule.coe_cohomologyGradingRepresentation_apply p g x).trans
          (LinearMap.congr_fun (𝓕.isDGRightModule.cohomologyRepresentation_apply g) x.1))).trans <|
        (DGRightModule.cohomologyMap_cohomologyAction φ _ x.1).trans
          ((𝓖.isDGRightModule.coe_cohomologyGradingRepresentation_apply p g _).trans
            (LinearMap.congr_fun (𝓖.isDGRightModule.cohomologyRepresentation_apply g)
              (φ.cohomologyMap x.1))).symm⟩
  map_id _ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ Subtype.ext <|
      LinearMap.congr_fun DGRightModuleHom.cohomologyMap_id x.1
  map_comp φ ψ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ Subtype.ext <|
      (LinearMap.congr_fun
        (congrArg DGRightModuleHom.cohomologyMap (DGRightModuleCat.comp_eq_comp φ ψ)) x.1).trans
        (LinearMap.congr_fun (DGRightModuleHom.cohomologyMap_comp ψ φ) x.1)

variable (B b) in
/-- On objects, `cohomologyGradingRepFunctor B b R p` sends `𝓕` to
`Rep.of (𝓕.isDGRightModule.cohomologyGradingRepresentation p)`. -/
@[grind =] theorem cohomologyGradingRepFunctor_obj (p : ℤ) (𝓕 : DGLocalSystem.{uM} B b R) :
    (cohomologyGradingRepFunctor B b R p).obj 𝓕 =
      Rep.of (𝓕.isDGRightModule.cohomologyGradingRepresentation p) :=
  rfl

variable (B b) in
/-- On morphisms, `cohomologyGradingRepFunctor B b R p` acts on homogeneous degree-`p` cohomology
elements as the restriction of `φ.cohomologyMap`. -/
@[simp, grind =] theorem coe_cohomologyGradingRepFunctor_map_apply (p : ℤ)
    {𝓕 𝓖 : DGLocalSystem.{uM} B b R} (φ : 𝓕 ⟶ 𝓖) (x : 𝓕.isDGRightModule.cohomologyGrading p) :
    Subtype.val (((cohomologyGradingRepFunctor B b R p).map φ).hom x :
        𝓖.isDGRightModule.cohomologyGrading p) =
      φ.cohomologyMap x :=
  rfl

variable {R} in
/-- Each degree-`p` cohomology functor `cohomologyGradingRepFunctor` is additive. -/
instance instAdditiveCohomologyGradingRepFunctor {p : ℤ} :
    (cohomologyGradingRepFunctor.{u, uM} B b R p).Additive where
  map_add {_ _} φ ψ := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ Subtype.ext <|
      LinearMap.congr_fun (DGRightModuleHom.cohomologyMap_add φ ψ) x.1

variable {R} in
/-- A morphism of DG local systems is a quasi-isomorphism if and only if its induced map on total
cohomology representations `H^*(φ)` is an isomorphism in `Rep R (FundamentalGroup B b)`. -/
theorem isQuasiIso_iff_isIso_cohomologyRepFunctor_map
    {𝓕 𝓖 : DGLocalSystem.{uM} B b R} (φ : 𝓕 ⟶ 𝓖) :
    DGRightModuleCat.IsQuasiIso φ ↔ IsIso ((cohomologyRepFunctor B b R).map φ) :=
  isQuasiIso_iff_isIso_mkRepFunctor_map (loopActionSpec B b R) φ

variable {R} in
/-- A morphism of DG local systems is a quasi-isomorphism if and only if for every degree `p : ℤ`,
its induced map `H^p(φ)` is an isomorphism in `Rep R (FundamentalGroup B b)`. -/
theorem isQuasiIso_iff_forall_isIso_cohomologyGradingRepFunctor_map
    {𝓕 𝓖 : DGLocalSystem.{uM} B b R} (φ : 𝓕 ⟶ 𝓖) :
    DGRightModuleCat.IsQuasiIso φ ↔
      ∀ p : ℤ, IsIso ((cohomologyGradingRepFunctor B b R p).map φ) :=
  isQuasiIso_iff_forall_isIso_mkGradingRepFunctor_map (loopGradingActionSpec B b R) φ

private theorem cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology_of
    (f : C(B, B')) (hf : f b = b') (g : FundamentalGroup B b) :
    (loopChainMap R f hf).cohomologyMap
        (groupAlgebraToLoopChainCohomology B b R (MonoidAlgebra.of R _ g⁻¹)) =
      groupAlgebraToLoopChainCohomology B' b' R
        (MonoidAlgebra.of R _ (FundamentalGroup.mapOfEq f hf g)⁻¹) := by
  obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective b g⁻¹
  have hinv : (FundamentalGroup.mapOfEq f hf g)⁻¹ =
      MooreLoopSpace.fundamentalGroupHom b' (MooreLoopSpace.map f hf γ) := by
    rw [← map_inv, ← hγ]; exact (MooreLoopSpace.fundamentalGroupHom_map f hf γ).symm
  rw [← hγ, hinv, groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom,
    groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom, DGAlgHom.cohomologyMap_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [DGAlgHom.cyclesMap_apply_coe]
  change loopChainMap R f hf (cubicalChainLof _ R 0
      (NormalizedCubicalChain.ofCube _ R (SingularCube.point γ))) =
    cubicalChainLof _ R 0
      (NormalizedCubicalChain.ofCube _ R (SingularCube.point (MooreLoopSpace.map f hf γ)))
  rw [loopChainMap_lof, NormalizedCubicalChain.map_ofCube,
    show (MooreLoopSpace.map f hf).toContinuousMap.comp (SingularCube.point γ) =
      SingularCube.point (MooreLoopSpace.map f hf γ) from ContinuousMap.ext fun t ↦ by
      rw [ContinuousMap.comp_apply, SingularCube.point_apply, SingularCube.point_apply]; rfl]

/-- **Pullback compatibility of total homology representations**: total cohomology of a pulled-back
DG local system along `f : (B, b) → (B', b')` is canonically naturally isomorphic to restriction of
the representation along `π₁(f) : π₁(B, b) →* π₁(B', b')`. -/
def cohomologyRepPullbackIso (f : C(B, B')) (hf : f b = b') :
    TauCeti.DGLocalSystem.pullback.{uM} R f hf ⋙ cohomologyRepFunctor B b R ≅
      cohomologyRepFunctor B' b' R ⋙ Rep.resFunctor (FundamentalGroup.mapOfEq f hf) :=
  mkRestrictRepNatIso (loopChainMap R f hf) (FundamentalGroup.mapOfEq f hf)
    (loopActionSpec B b R) (loopActionSpec B' b' R)
    (cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology_of R f hf)

/-- On an element `x` of `H^*(f^* 𝓕)`, `(cohomologyRepPullbackIso R f hf).hom.app 𝓕` acts by
identifying `f^* 𝓕` with scalar restriction along `C_*(Ω f)` and applying
`restrictScalarsCohomologyEquiv`. -/
theorem cohomologyRepPullbackIso_hom_app_apply (f : C(B, B')) (hf : f b = b')
    (𝓕 : DGLocalSystem.{uM} B' b' R)
    (x : ((TauCeti.DGLocalSystem.pullback.{uM} R f hf).obj 𝓕).isDGRightModule.Cohomology) :
    ((cohomologyRepPullbackIso R f hf).hom.app 𝓕).hom x =
      𝓕.isDGRightModule.restrictScalarsCohomologyEquiv (loopChainMap R f hf)
        ((DGRightModuleCat.restrictScalarsObjIso
          (loopChainMap R f hf) 𝓕).hom.cohomologyMap x) :=
  (rfl)

/-- **Pullback compatibility of degree-`p` homology representations**: degree-`p` cohomology of a
pulled-back DG local system along `f : (B, b) → (B', b')` is canonically naturally isomorphic to
restriction along `π₁(f)`. -/
def cohomologyGradingRepPullbackIso (p : ℤ) (f : C(B, B')) (hf : f b = b') :
    TauCeti.DGLocalSystem.pullback.{uM} R f hf ⋙ cohomologyGradingRepFunctor B b R p ≅
      cohomologyGradingRepFunctor B' b' R p ⋙ Rep.resFunctor (FundamentalGroup.mapOfEq f hf) :=
  mkRestrictGradingRepNatIso (loopChainMap R f hf) (FundamentalGroup.mapOfEq f hf)
    (loopGradingActionSpec B b R p) (loopGradingActionSpec B' b' R p)
    (cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology_of R f hf)

/-- On degree-`p` cohomology, `(cohomologyGradingRepPullbackIso R p f hf).hom.app 𝓕` agrees with
the restriction of `(cohomologyRepPullbackIso R f hf).hom.app 𝓕`. -/
theorem coe_cohomologyGradingRepPullbackIso_hom_app_apply (p : ℤ) (f : C(B, B'))
    (hf : f b = b') (𝓕 : DGLocalSystem.{uM} B' b' R)
    (x : ((TauCeti.DGLocalSystem.pullback.{uM} R f hf).obj
      𝓕).isDGRightModule.cohomologyGrading p) :
    Subtype.val (((cohomologyGradingRepPullbackIso R p f hf).hom.app 𝓕).hom x :
        𝓕.isDGRightModule.cohomologyGrading p) =
      ((cohomologyRepPullbackIso R f hf).hom.app 𝓕).hom x.1 :=
  coe_restrictScalarsObjCohomologyGradingEquiv_apply (loopChainMap R f hf) 𝓕 p x

section PathConnected
variable (X : TopCat.{u}) [PathConnectedSpace X] (x : X)

/-- **Degree-`p` homology classical local system functor**
`𝓗^p : DGLocalSystem X x R ⥤ LocalCoefficientSystem R X` on a path-connected space `X`, associating
to `𝓕` the classical local coefficient system of its `p`-th cohomology representation. -/
@[expose] def homologyLocalSystemFunctor (p : ℤ) :
    DGLocalSystem.{uM} X x R ⥤ LocalCoefficientSystem.{u, u, uM} R X :=
  cohomologyGradingRepFunctor X x R p ⋙ repToLocalCoefficientSystem R X x

/-- On objects, `homologyLocalSystemFunctor R X x p` sends `𝓕` to the classical local coefficient
system associated to its degree-`p` cohomology representation. -/
@[simp, grind =] theorem homologyLocalSystemFunctor_obj (p : ℤ) (𝓕 : DGLocalSystem.{uM} X x R) :
    (homologyLocalSystemFunctor R X x p).obj 𝓕 =
      LocalCoefficientSystem.ofRepresentation x
        (𝓕.isDGRightModule.cohomologyGradingRepresentation p) :=
  rfl

/-- On morphisms, `homologyLocalSystemFunctor R X x p` sends `φ` to the classical local system
morphism extending `(cohomologyGradingRepFunctor X x R p).map φ`. -/
@[simp, grind =] theorem homologyLocalSystemFunctor_map (p : ℤ)
    {𝓕 𝓖 : DGLocalSystem.{uM} X x R} (φ : 𝓕 ⟶ 𝓖) :
    (homologyLocalSystemFunctor R X x p).map φ =
      (repToLocalCoefficientSystem R X x).map ((cohomologyGradingRepFunctor X x R p).map φ) :=
  rfl

variable {R X x} in
/-- Each `homologyLocalSystemFunctor` is additive. -/
instance instAdditiveHomologyLocalSystemFunctor {p : ℤ} :
    (homologyLocalSystemFunctor.{u, uM} R X x p).Additive :=
  inferInstanceAs ((cohomologyGradingRepFunctor X x R p ⋙
    repToLocalCoefficientSystem R X x).Additive)

variable {R X x} in
/-- On a path-connected space `X`, a morphism `φ : 𝓕 ⟶ 𝓖` of DG local systems is a
quasi-isomorphism if and only if for every degree `p : ℤ`, `𝓗^p(φ)` is an isomorphism of classical
local coefficient systems. -/
theorem isQuasiIso_iff_forall_isIso_homologyLocalSystemFunctor_map
    {𝓕 𝓖 : DGLocalSystem.{uM} X x R} (φ : 𝓕 ⟶ 𝓖) :
    DGRightModuleCat.IsQuasiIso φ ↔
      ∀ p : ℤ, IsIso ((homologyLocalSystemFunctor R X x p).map φ) := by
  rw [isQuasiIso_iff_forall_isIso_cohomologyGradingRepFunctor_map]
  refine forall_congr' fun p ↦ ⟨fun _ ↦
    (repToLocalCoefficientSystem R X x).map_isIso ((cohomologyGradingRepFunctor X x R p).map φ),
    fun _ ↦ ?_⟩
  let u := (cohomologyGradingRepFunctor X x R p).map φ
  have happ : IsIso (((repToLocalCoefficientSystem R X x).map u).app (FundamentalGroupoid.mk x)) :=
    inferInstanceAs (IsIso (((homologyLocalSystemFunctor R X x p).map φ).app
      (FundamentalGroupoid.mk x)))
  rw [repToLocalCoefficientSystem_map_app R X x u (FundamentalGroupoid.mk x)] at happ
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom u.hom.toLinearMap)).mp
    happ

end PathConnected

section ClassicalComparison
variable {X : TopCat.{u}} (x : X)

private theorem classical_hequiv (L : LocalCoefficientSystem.{u, u, uM} R X)
    (g : FundamentalGroup X x) (m : L.obj (FundamentalGroupoid.mk x)) :
    (trivialGradingCohomologyZeroEquiv (isDGRightModule_fiber (x := x) L)
        (LocalCoefficientSystem.monodromyRepresentation L x g m) :
        (isDGRightModule_fiber (x := x) L).Cohomology) =
      ((isDGRightModule_fiber (x := x) L).cohomologyAction
          (groupAlgebraToLoopChainCohomology X x R (MonoidAlgebra.of R _ g⁻¹))).unop
        (trivialGradingCohomologyZeroEquiv (isDGRightModule_fiber (x := x) L) m) := by
  obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective x g⁻¹
  have hg : g = (MooreLoopSpace.fundamentalGroupHom x γ)⁻¹ := by rw [hγ, inv_inv]
  have hact : LocalCoefficientSystem.monodromyRepresentation L x g m =
      op (cubicalChainLof (MooreLoopSpace X x) R 0
        (NormalizedCubicalChain.ofCube (MooreLoopSpace X x) R (SingularCube.point γ))) • m := by
    rw [hg, op_smul_eq_classicalAction, classicalAction_lof_ofCube, SingularCube.point_apply]
  let c0 : (loopChain_isDGAlgebra X x R).cycles :=
    ⟨cubicalChainLof (MooreLoopSpace X x) R 0
      (NormalizedCubicalChain.ofCube (MooreLoopSpace X x) R (SingularCube.point γ)),
      (loopChain_isDGAlgebra X x R).mem_cycles.mpr (cubicalChainDifferential_lof_zero _ _ _)⟩
  have hc : groupAlgebraToLoopChainCohomology X x R (MonoidAlgebra.of R _ g⁻¹) =
      Ideal.Quotient.mk _ c0 := hγ ▸ groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom γ
  exact (congrArg Subtype.val
    (congrArg (trivialGradingCohomologyZeroEquiv (isDGRightModule_fiber (x := x) L)) hact)).trans
    ((trivialGradingCohomologyZeroEquiv_action (isDGRightModule_fiber (x := x) L) c0 m).trans
      (by rw [← hc]))

/-- **Degree-zero homology recovers classical monodromy**: for classical local coefficient systems,
composing `classicalDGLocalSystemFunctor` with `cohomologyGradingRepFunctor` in degree `0` is
naturally isomorphic to `LocalCoefficientSystem.monodromyFunctor`. -/
def classicalCohomologyGradingZeroIso :
    classicalDGLocalSystemFunctor.{u, uM} R x ⋙ cohomologyGradingRepFunctor X x R 0 ≅
      LocalCoefficientSystem.monodromyFunctor R X x :=
  mkClassicalZeroNatIso
    (fun L ↦ L.obj (FundamentalGroupoid.mk x)) (fun L ↦ isDGRightModule_fiber (x := x) L)
    (fun L ↦ LocalCoefficientSystem.monodromyRepresentation L x)
    (fun η ↦ (classicalDGLocalSystemFunctor R x).map η)
    (fun η ↦ LocalCoefficientSystem.monodromyMap η x)
    (classicalDGLocalSystemFunctor R x).map_id (classicalDGLocalSystemFunctor R x).map_comp
    (LocalCoefficientSystem.monodromyFunctor R X x).map_id
    (LocalCoefficientSystem.monodromyFunctor R X x).map_comp
    (loopGradingActionSpec X x R 0) (classical_hequiv R x)
    (fun η m ↦ by
      rw [LocalCoefficientSystem.monodromyMap_apply, classicalDGLocalSystemFunctor_map]
      exact (classicalDGLocalSystemMap_apply (x := x) η m).symm)

/-- The inverse of `classicalCohomologyGradingZeroIso R x` at a classical local system `L` sends
each fiber element `m ∈ L(x)` to its degree-zero cohomology class `[m] ∈ H^0(L_x)`. -/
theorem coe_classicalCohomologyGradingZeroIso_inv_app_apply
    (L : LocalCoefficientSystem.{u, u, uM} R X) (m : L.obj (FundamentalGroupoid.mk x)) :
    Subtype.val (((classicalCohomologyGradingZeroIso R x).inv.app L).hom m :
        (isDGRightModule_fiber (x := x) L).cohomologyGrading 0) =
      Submodule.Quotient.mk (⟨m, (isDGRightModule_fiber (x := x) L).mem_cycles.mpr rfl⟩ :
        (isDGRightModule_fiber (x := x) L).cycles) :=
  (rfl)

/-- The forward map of `classicalCohomologyGradingZeroIso R x` at a classical local system `L` sends
the degree-zero cohomology class `[m] ∈ H^0(L_x)` back to `m ∈ L(x)`. -/
theorem classicalCohomologyGradingZeroIso_hom_app_mk
    (L : LocalCoefficientSystem.{u, u, uM} R X) (m : L.obj (FundamentalGroupoid.mk x)) :
    ((classicalCohomologyGradingZeroIso R x).hom.app L).hom
        ⟨Submodule.Quotient.mk (⟨m, (isDGRightModule_fiber (x := x) L).mem_cycles.mpr rfl⟩ :
            (isDGRightModule_fiber (x := x) L).cycles),
          (isDGRightModule_fiber (x := x) L).quotientMk_mem_cohomologyGrading
            (by rw [trivialGrading_zero]; exact Submodule.mem_top)⟩ = m := by
  have hinv := DFunLike.congr_fun
    (congrArg Rep.Hom.hom ((classicalCohomologyGradingZeroIso R x).inv_hom_id_app L)) m
  change ((classicalCohomologyGradingZeroIso R x).hom.app L).hom
      (((classicalCohomologyGradingZeroIso R x).inv.app L).hom m) = m at hinv
  have hmem :
      (((classicalCohomologyGradingZeroIso R x).inv.app L).hom m :
          (isDGRightModule_fiber (x := x) L).cohomologyGrading 0) =
        ⟨Submodule.Quotient.mk (⟨m, (isDGRightModule_fiber (x := x) L).mem_cycles.mpr rfl⟩ :
            (isDGRightModule_fiber (x := x) L).cycles),
          (isDGRightModule_fiber (x := x) L).quotientMk_mem_cohomologyGrading
            (by rw [trivialGrading_zero]; exact Submodule.mem_top)⟩ :=
    Subtype.ext (coe_classicalCohomologyGradingZeroIso_inv_app_apply R x L m)
  rw [hmem] at hinv
  exact hinv

/-- For any classical local coefficient system `L` and any nonzero degree `p ≠ 0`, the degree-`p`
cohomology representation `H^p(L_x)` is a zero object in `Rep R (FundamentalGroup X x)`. -/
theorem isZero_cohomologyGradingRepFunctor_classicalDGLocalSystem
    (L : LocalCoefficientSystem.{u, u, uM} R X) {p : ℤ} (hp : p ≠ 0) :
    Limits.IsZero ((cohomologyGradingRepFunctor X x R p).obj (classicalDGLocalSystem x L)) :=
  (Rep.isZero_iff _).mpr <| by
    change Subsingleton ((isDGRightModule_fiber (x := x) L).cohomologyGrading p)
    exact subsingleton_cohomologyGrading_of_trivialGrading (isDGRightModule_fiber (x := x) L) hp

end ClassicalComparison
end HomologyFunctors

end DGLocalSystem

end PaperLib

end
