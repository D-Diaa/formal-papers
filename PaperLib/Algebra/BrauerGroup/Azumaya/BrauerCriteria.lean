/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.BrauerGroup.AzumayaBrauer
public import Mathlib.RingTheory.Morita.Basic

import PaperLib.Algebra.BrauerGroup.Azumaya.Centralizer
import PaperLib.Algebra.BrauerGroup.Morita
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.Morita.ModuleEnd

/-!
# Morita Characterization of Azumaya Brauer Equivalence and Field Vanishing

Following Auslander--Goldman (1960), Bass (1968), and Grothendieck (1968), this module establishes
over any commutative ring `R` the sharp endomorphism triviality criterion, Morita stabilization
`C ~_M C ⊗[R] Module.End R P`, the three-way Morita/endomorphism characterization of Azumaya
Brauer equivalence, and field Brauer group vanishing contrasted with `AzumayaBrauerGroup ℝ`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MoritaEquivalence.tensorProductModuleEnd`: explicit `R`-linear Morita equivalence
  between an `R`-algebra `C` and `C ⊗[R] Module.End R P` for a finitely generated, projective,
  faithful `R`-module `P`.
* `PaperLib.MoritaEquivalence.tensorProductModuleEndFunctorObjEquiv`: canonical `R`-linear
  identification of the forward functor on objects with `P ⊗[R] N`.
* `PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval`: canonical `R`-linear evaluation
  embedding of the inverse functor on objects into `P →ₗ[R] W`.

## Main results

* `PaperLib.AzumayaBrauerGroup.mk_eq_one_iff_exists_algEquiv_moduleEnd`,
  `PaperLib.isAzumayaBrauerEquivalent_base_iff_exists_algEquiv_moduleEnd`: `[A]_Az = 1` iff
  `A ≃ₐ[R] Module.End R M` for a finitely generated, projective, faithful `R`-module `M`.
* `PaperLib.IsMoritaEquivalent.tensorProductModuleEnd`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEndFunctorObjEquiv_map_apply`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEndFunctorObjEquiv_tmul_smul`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval_injective`,
  `PaperLib.MoritaEquivalence.mem_range_tensorProductModuleEndInverseEval_iff`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval_end_apply`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval_smul_apply`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval_map_apply`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval_unitIso_hom_app`,
  `PaperLib.MoritaEquivalence.tensorProductModuleEnd_counitIso_hom_app_symm_tmul`: Morita
  stabilization and evaluation API.
* `PaperLib.isAzumayaBrauerEquivalent_iff_exists_algEquiv_moduleEnd`,
  `PaperLib.isAzumayaBrauerEquivalent_iff_isMoritaEquivalent`,
  `PaperLib.IsAzumayaBrauerEquivalent.tfae`,
  `PaperLib.AzumayaBrauerGroup.mk_eq_mk_iff_isMoritaEquivalent`,
  `PaperLib.AzumayaBrauerGroup.mk_eq_one_iff_isMoritaEquivalent`,
  `PaperLib.AzumayaBrauerGroup.mk_eq_mk_tfae`: three-way equivalence of
  `IsAzumayaBrauerEquivalent A B`, `A ⊗[R] B.op ≃ₐ[R] Module.End R M`, and
  `IsMoritaEquivalent R A B`.
* `PaperLib.AzumayaBrauerGroup.subsingleton_of_isSepClosed`,
  `PaperLib.AzumayaBrauerGroup.subsingleton_of_isAlgClosed`,
  `PaperLib.AzumayaBrauerGroup.subsingleton_of_finite`,
  `PaperLib.AzumayaAlg.exists_algEquiv_moduleEnd_of_isSepClosed`,
  `PaperLib.AzumayaAlg.exists_algEquiv_moduleEnd_of_finite`: field Brauer group vanishing and
  endomorphism splitting over separably closed and finite fields.
* `PaperLib.AzumayaBrauerGroup.subsingleton_zmod_two`,
  `PaperLib.AzumayaBrauerGroup.nontrivial_real`: triviality over `ZMod 2` versus nontriviality
  over `ℝ`.

## References

* M. Auslander and O. Goldman, *The Brauer group of a commutative ring* (1960), Transactions of the
  American Mathematical Society 97(3), 367-409, doi:10.1090/s0002-9947-1960-0121392-6, MR121392.
* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings* (1971), Lecture Notes in
  Mathematics 181, doi:10.1007/bfb0061226.
* [B. Farb and R. K. Dennis, *Noncommutative Algebra*][bensonfarb1993] (1993), Graduate Texts in
  Mathematics 144, Chapter 4, doi:10.1007/978-1-4612-0889-1.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics,
  Chapter 7, Section 18, doi:10.1007/978-1-4612-0525-8.

## Tags

Azumaya algebra, Brauer group, Morita equivalence, endomorphism ring, Wedderburn theorem
-/

public section

open scoped TensorProduct
open CategoryTheory MulOpposite

namespace PaperLib

universe u

section SharpTriviality

variable {R : Type u} [CommRing R]

private def EndMod (P Q : Type u) [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (_φ : Module.End R P →ₐ[R] Module.End R Q) : Type u := Q

section EndModInstances

variable {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (φ : Module.End R P →ₐ[R] Module.End R Q)

private instance instAddCommGroupEndMod : AddCommGroup (EndMod P Q φ) :=
  inferInstanceAs (AddCommGroup Q)

private instance instModuleBaseEndMod : Module R (EndMod P Q φ) := inferInstanceAs (Module R Q)

private def endModLinearEquiv : EndMod P Q φ ≃ₗ[R] Q := LinearEquiv.refl R Q

private instance instModuleEndEndMod : Module (Module.End R P) (EndMod P Q φ) :=
  Module.compHom Q φ.toRingHom

private instance instIsScalarTowerEndMod : IsScalarTower R (Module.End R P) (EndMod P Q φ) :=
  IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change φ (algebraMap R (Module.End R P) r) x = r • x
    rw [AlgHom.commutes]
    rfl

end EndModInstances

private lemma lsmul_moduleEnd_bijective (P : Type*) [AddCommGroup P] [Module R P] :
    Function.Bijective (Algebra.lsmul R R P : Module.End R P →ₐ[R] Module.End R P) :=
  ⟨fun _ _ h ↦ LinearMap.ext fun p ↦ LinearMap.congr_fun h p,
    fun g ↦ ⟨g, LinearMap.ext fun _ ↦ rfl⟩⟩

private lemma moduleProjective_pi_fin (k : ℕ) (Q : Type*) [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] : Module.Projective R (Fin k → Q) :=
  .of_equiv (DirectSum.linearEquivFunOnFintype R (Fin k) fun _ ↦ Q)

/-- **Sharp triviality criterion for `AzumayaBrauerGroup`**: the class of a bundled Azumaya
`R`-algebra `A : AzumayaAlg.{u, u} R` is `1` in `AzumayaBrauerGroup R` if and only if `A` is
isomorphic as an `R`-algebra to `Module.End R M` for some finitely generated, projective, faithful
`R`-module `M : Type u`. -/
theorem AzumayaBrauerGroup.mk_eq_one_iff_exists_algEquiv_moduleEnd {A : AzumayaAlg.{u, u} R} :
    _root_.AzumayaBrauerGroup.mk A = 1 ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M)
        (_ : Module.Projective R M) (_ : FaithfulSMul R M),
        Nonempty (A ≃ₐ[R] Module.End R M) := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · -- Step 1: Build the isotypic decomposition `P ⊗[R] M ≃ₗ[R] Q` for `M = Hom_E(P, Q)`.
    obtain ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨ψ⟩⟩ :=
      _root_.AzumayaBrauerGroup.mk_eq_one_iff.mp h1
    let E := Module.End R P
    let _ : IsAzumaya R E := IsAzumaya.moduleEnd R P
    let φ : E →ₐ[R] Module.End R Q :=
      ψ.toAlgHom.comp (Algebra.TensorProduct.includeRight : E →ₐ[R] A ⊗[R] E)
    let M : Type u := P →ₗ[E] EndMod P Q φ
    have hlsmul : Function.Bijective (Algebra.lsmul R R P : E →ₐ[R] E) :=
      lsmul_moduleEnd_bijective (R := R) P
    let εE : P ⊗[R] M ≃ₗ[E] EndMod P Q φ :=
      TauCeti.isotypicTensorEquivOfBijective (M := EndMod P Q φ) hlsmul
    let ε : P ⊗[R] M ≃ₗ[R] Q := (εE.restrictScalars R).trans (endModLinearEquiv φ)
    -- Step 2: Exhibit `M` as an `R`-retract of `Fin k → Q` to prove finite, projective, faithful.
    obtain ⟨k, α, p, hp1⟩ := Module.Projective.exists_finset_sum_dual_apply_eq_one R P
    let ιM : M →ₗ[R] (Fin k → Q) :=
      LinearMap.pi fun i ↦ ε.toLinearMap.comp (TensorProduct.mk R P M (p i))
    let πM : (Fin k → Q) →ₗ[R] M := ∑ i : Fin k,
      ((TensorProduct.lid R M).toLinearMap.comp ((α i).rTensor M)).comp
        (ε.symm.toLinearMap.comp (LinearMap.proj i))
    have hπ_ι : πM.comp ιM = LinearMap.id := by
      ext m
      simp only [πM, ιM, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
        LinearMap.proj_apply, LinearEquiv.coe_coe, ε.symm_apply_apply,
        TensorProduct.mk_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        ← Finset.sum_smul, hp1, one_smul, LinearMap.id_apply]
    let _ : Module.Finite R M := Module.Finite.of_surjective πM fun m ↦
      ⟨ιM m, LinearMap.congr_fun hπ_ι m⟩
    let _ : Module.Projective R (Fin k → Q) := moduleProjective_pi_fin k Q
    let _ : Module.Projective R M := Module.Projective.of_split ιM πM hπ_ι
    let _ : FaithfulSMul R M := ⟨fun {r₁ r₂} hr ↦ eq_of_smul_eq_smul (α := Q) fun q ↦ by
      obtain ⟨z, rfl⟩ := ε.surjective q
      rw [← map_smul, ← map_smul]
      refine congrArg ε ?_
      induction z using TensorProduct.inductionOn with
      | tmul x m => rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, hr m]
      | add x y hx hy => rw [smul_add, smul_add, hx, hy]⟩
    -- Step 3: Conjugate `End_R(Q) ≃ₐ[R] E ⊗[R] End_R(M)` and transport commutants of `E`.
    let _ : IsAzumaya R (Module.End R M) := IsAzumaya.moduleEnd R M
    let θ : A ⊗[R] E ≃ₐ[R] E ⊗[R] Module.End R M :=
      ψ.trans ((ε.symm.conjAlgEquiv R).trans (LinearMap.tensorProductEndAlgEquiv R P M).symm)
    have hθ_inc : ∀ g : E,
        θ ((Algebra.TensorProduct.includeRight : E →ₐ[R] A ⊗[R] E) g) =
          (Algebra.TensorProduct.includeLeft : E →ₐ[R] E ⊗[R] Module.End R M) g := fun g ↦ by
      apply (LinearMap.tensorProductEndAlgEquiv R P M).injective
      change (LinearMap.tensorProductEndAlgEquiv R P M)
        ((LinearMap.tensorProductEndAlgEquiv R P M).symm
          (ε.symm.conjAlgEquiv R (ψ (1 ⊗ₜ[R] g)))) =
        (LinearMap.tensorProductEndAlgEquiv R P M) (g ⊗ₜ[R] 1)
      rw [AlgEquiv.apply_symm_apply]
      refine TensorProduct.ext' fun x m ↦ ?_
      rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
        LinearMap.tensorProductEndAlgEquiv_tmul_apply, one_apply_eq_self]
      apply ε.injective
      rw [ε.apply_symm_apply]
      have hε : ∀ z : P ⊗[R] M, ψ (1 ⊗ₜ[R] g) (ε z) = ε (g • z) := fun z ↦
        congrArg (endModLinearEquiv φ) (εE.map_smul g z).symm
      rw [hε (x ⊗ₜ[R] m)]
      rfl
    have hcent_map : (Subalgebra.centralizer R
        (Set.range (Algebra.TensorProduct.includeRight : E →ₐ[R] A ⊗[R] E))).map θ.toAlgHom =
        Subalgebra.centralizer R
          (Set.range (Algebra.TensorProduct.includeLeft : E →ₐ[R] E ⊗[R] Module.End R M)) := by
      ext w
      simp only [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff, AlgEquiv.coe_toAlgHom]
      refine ⟨fun ⟨z, hz, hw⟩ _ ⟨g, hg⟩ ↦ ?_, fun hw ↦ ⟨θ.symm w, fun _ ⟨g, hg⟩ ↦ ?_,
        θ.apply_symm_apply w⟩⟩
      · subst hw hg
        rw [← hθ_inc g, ← map_mul, ← map_mul]
        exact congrArg θ (hz _ ⟨g, rfl⟩)
      · subst hg
        apply θ.injective
        rw [map_mul, map_mul, θ.apply_symm_apply, hθ_inc g]
        exact hw _ ⟨g, rfl⟩
    -- Step 4: Identify both commutants with `A` and `Module.End R M` by commutant duality.
    rw [IsAzumaya.centralizer_range_includeRight,
      IsAzumaya.centralizer_range_includeLeft] at hcent_map
    let eRange : (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E).range ≃ₐ[R]
        (Algebra.TensorProduct.includeRight :
          Module.End R M →ₐ[R] E ⊗[R] Module.End R M).range :=
      (θ.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ hcent_map)
    let eA : A ≃ₐ[R] (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E).range :=
      AlgEquiv.ofInjective (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E)
        (IsAzumaya.algHom_injective _)
    let eEndM : Module.End R M ≃ₐ[R]
        (Algebra.TensorProduct.includeRight :
          Module.End R M →ₐ[R] E ⊗[R] Module.End R M).range := AlgEquiv.ofInjective
        (Algebra.TensorProduct.includeRight : Module.End R M →ₐ[R] E ⊗[R] Module.End R M)
        (IsAzumaya.algHom_injective _)
    exact ⟨M, inferInstance, inferInstance, ‹_›, ‹_›, ‹_›,
      ⟨eA.trans (eRange.trans eEndM.symm)⟩⟩
  · rintro ⟨M, _, _, _, _, _, ⟨e⟩⟩
    rw [_root_.AzumayaBrauerGroup.mk_eq_mk_of_algEquiv (A := A)
        (B := _root_.AzumayaAlg.moduleEnd R M) e,
      _root_.AzumayaBrauerGroup.mk_moduleEnd]

/-- A bundled Azumaya `R`-algebra `A : AzumayaAlg.{u, u} R` is Azumaya Brauer equivalent to the base
ring `AzumayaAlg.base R` if and only if `A ≃ₐ[R] Module.End R M` for some finitely generated,
projective, faithful `R`-module `M : Type u`. -/
theorem isAzumayaBrauerEquivalent_base_iff_exists_algEquiv_moduleEnd {A : AzumayaAlg.{u, u} R} :
    IsAzumayaBrauerEquivalent A (_root_.AzumayaAlg.base R) ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M)
        (_ : Module.Projective R M) (_ : FaithfulSMul R M),
        Nonempty (A ≃ₐ[R] Module.End R M) := by
  rw [← _root_.AzumayaBrauerGroup.mk_eq_mk_iff, _root_.AzumayaBrauerGroup.mk_base,
    AzumayaBrauerGroup.mk_eq_one_iff_exists_algEquiv_moduleEnd]

end SharpTriviality

section TensorModuleEndMorita

open scoped ModuleCat.Algebra

private structure TensorEndMod (R C P W : Type u) [CommRing R] [Ring C] [Algebra R C]
    [AddCommGroup P] [Module R P] [AddCommGroup W] [Module (C ⊗[R] Module.End R P) W] where
  val : W

section TensorEndModInstances

variable {R C P W : Type u} [CommRing R] [Ring C] [Algebra R C] [AddCommGroup P] [Module R P]
  [AddCommGroup W] [Module (C ⊗[R] Module.End R P) W]

private def tensorEndModEquiv : TensorEndMod R C P W ≃ W :=
  ⟨TensorEndMod.val, TensorEndMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instAddCommGroupTensorEndMod : AddCommGroup (TensorEndMod R C P W) :=
  tensorEndModEquiv.addCommGroup

private instance instModuleFullTensorEndMod :
    Module (C ⊗[R] Module.End R P) (TensorEndMod R C P W) where
  smul z x := ⟨z • x.val⟩
  one_smul x := congrArg TensorEndMod.mk (one_smul _ x.val)
  mul_smul z₁ z₂ x := congrArg TensorEndMod.mk (mul_smul z₁ z₂ x.val)
  smul_zero z := congrArg TensorEndMod.mk (smul_zero z)
  smul_add z x y := congrArg TensorEndMod.mk (smul_add z x.val y.val)
  add_smul z₁ z₂ x := congrArg TensorEndMod.mk (add_smul z₁ z₂ x.val)
  zero_smul x := congrArg TensorEndMod.mk (zero_smul (C ⊗[R] Module.End R P) x.val)

private instance instModuleBaseTensorEndMod : Module R (TensorEndMod R C P W) :=
  Module.compHom (TensorEndMod R C P W) (algebraMap R (C ⊗[R] Module.End R P))

private instance instModuleEndTensorEndMod : Module (Module.End R P) (TensorEndMod R C P W) :=
  Module.compHom (TensorEndMod R C P W)
    (Algebra.TensorProduct.includeRight : Module.End R P →ₐ[R] C ⊗[R] Module.End R P).toRingHom

private instance instModuleLeftTensorEndMod : Module C (TensorEndMod R C P W) :=
  Module.compHom (TensorEndMod R C P W)
    (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] Module.End R P).toRingHom

private lemma tensorEndMod_end_smul_val (g : Module.End R P) (x : TensorEndMod R C P W) :
    (g • x).val = ((1 : C) ⊗ₜ[R] g) • x.val := rfl

private instance instIsScalarTowerBaseEndTensorEndMod :
    IsScalarTower R (Module.End R P) (TensorEndMod R C P W) where
  smul_assoc r g x := congrArg TensorEndMod.mk <| by
    change ((1 : C) ⊗ₜ[R] (r • g)) • x.val =
      algebraMap R (C ⊗[R] Module.End R P) r • (((1 : C) ⊗ₜ[R] g) • x.val)
    rw [← mul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      TensorProduct.tmul_smul]

private instance instIsScalarTowerBaseLeftTensorEndMod :
    IsScalarTower R C (TensorEndMod R C P W) where
  smul_assoc r c x := congrArg TensorEndMod.mk <| by
    change ((r • c) ⊗ₜ[R] (1 : Module.End R P)) • x.val =
      algebraMap R (C ⊗[R] Module.End R P) r • ((c ⊗ₜ[R] (1 : Module.End R P)) • x.val)
    rw [← mul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      TensorProduct.smul_tmul']

private instance instSMulCommClassLeftEndTensorEndMod :
    SMulCommClass (Module.End R P) C (TensorEndMod R C P W) where
  smul_comm g c x := congrArg TensorEndMod.mk <| by
    change ((1 : C) ⊗ₜ[R] g) • ((c ⊗ₜ[R] (1 : Module.End R P)) • x.val) =
      (c ⊗ₜ[R] (1 : Module.End R P)) • (((1 : C) ⊗ₜ[R] g) • x.val)
    rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]

private instance instSMulCommClassEndBaseTensorEndMod :
    SMulCommClass (Module.End R P) R (TensorEndMod R C P W) where
  smul_comm g r x := congrArg TensorEndMod.mk <| by
    change ((1 : C) ⊗ₜ[R] g) • (algebraMap R (C ⊗[R] Module.End R P) r • x.val) =
      algebraMap R (C ⊗[R] Module.End R P) r • (((1 : C) ⊗ₜ[R] g) • x.val)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

end TensorEndModInstances

private structure TensorOutMod (R C P N : Type u) [CommRing R] [Ring C] [Algebra R C]
    [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N] [Module C N]
    [IsScalarTower R C N] where
  val : P ⊗[R] N

section TensorOutModInstances

variable {R C P N : Type u} [CommRing R] [Ring C] [Algebra R C] [AddCommGroup P] [Module R P]
  [AddCommGroup N] [Module R N] [Module C N] [IsScalarTower R C N]

private instance instAddCommGroupTensorOutMod : AddCommGroup (TensorOutMod R C P N) :=
  (⟨TensorOutMod.val, TensorOutMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    TensorOutMod R C P N ≃ P ⊗[R] N).addCommGroup

variable (R C P N) in
private noncomputable def tensorOutActionAlgHom :
    C ⊗[R] Module.End R P →ₐ[R] Module.End R (P ⊗[R] N) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (TensorProduct.lift
      { toFun := fun c ↦
          { toFun := fun g ↦ TensorProduct.map g (DistribSMul.toLinearMap R N c)
            map_add' := fun _ _ ↦ by ext p n; simp [TensorProduct.add_tmul]
            map_smul' := fun _ _ ↦ by ext p n; simp [TensorProduct.smul_tmul'] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          ext p n; simp [add_smul, TensorProduct.tmul_add]
        map_smul' := fun r c ↦ LinearMap.ext fun g ↦ by
          ext p n
          change g p ⊗ₜ[R] ((r • c) • n) = r • (g p ⊗ₜ[R] (c • n))
          rw [smul_assoc, TensorProduct.tmul_smul] })
    (fun c₁ c₂ g₁ g₂ ↦ by
      ext p n
      change (g₁ * g₂) p ⊗ₜ[R] ((c₁ * c₂) • n) = g₁ (g₂ p) ⊗ₜ[R] (c₁ • c₂ • n)
      rw [mul_apply_eq_comp, mul_smul])
    (by ext p n; change (1 : Module.End R P) p ⊗ₜ[R] ((1 : C) • n) = p ⊗ₜ[R] n; simp)

private lemma tensorOutActionAlgHom_tmul_apply (c : C) (g : Module.End R P) (p : P) (n : N) :
    tensorOutActionAlgHom R C P N (c ⊗ₜ[R] g) (p ⊗ₜ[R] n) = g p ⊗ₜ[R] (c • n) := rfl

private noncomputable instance instModuleFullTensorOutMod :
    Module (C ⊗[R] Module.End R P) (TensorOutMod R C P N) where
  smul z x := ⟨tensorOutActionAlgHom R C P N z x.val⟩
  one_smul _ := congrArg TensorOutMod.mk <| by rw [map_one]; rfl
  mul_smul _ _ _ := congrArg TensorOutMod.mk <| by rw [map_mul]; rfl
  smul_zero _ := congrArg TensorOutMod.mk (map_zero _)
  smul_add _ x y := congrArg TensorOutMod.mk (map_add _ x.val y.val)
  add_smul _ _ _ := congrArg TensorOutMod.mk <| by rw [map_add]; rfl
  zero_smul _ := congrArg TensorOutMod.mk <| by rw [map_zero]; rfl

end TensorOutModInstances

section TensorModuleEndFunctors

variable (R C P : Type u) [CommRing R] [Ring C] [Algebra R C] [AddCommGroup P] [Module R P]

private noncomputable def toTensorModuleEndFunctor :
    ModuleCat C ⥤ ModuleCat (C ⊗[R] Module.End R P) where
  obj N := ModuleCat.of (C ⊗[R] Module.End R P) (TensorOutMod R C P N)
  map {N₁ N₂} f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨TensorProduct.map LinearMap.id (f.hom.restrictScalars R) x.val⟩
      map_add' := fun x y ↦ congrArg TensorOutMod.mk (map_add _ x.val y.val)
      map_smul' := fun z x ↦ congrArg TensorOutMod.mk <| by
        change TensorProduct.map LinearMap.id (f.hom.restrictScalars R)
            (tensorOutActionAlgHom R C P N₁ z x.val) =
          tensorOutActionAlgHom R C P N₂ z
            (TensorProduct.map LinearMap.id (f.hom.restrictScalars R) x.val)
        induction z using TensorProduct.inductionOn with
        | tmul c g =>
          obtain ⟨xv⟩ := x
          induction xv using TensorProduct.inductionOn with
          | tmul p n =>
            change g p ⊗ₜ[R] f.hom (c • n) = g p ⊗ₜ[R] (c • f.hom n)
            rw [f.hom.map_smul]
          | add u v hu hv => simp only [map_add, hu, hv]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [map_add (tensorOutActionAlgHom R C P N₁), map_add (tensorOutActionAlgHom R C P N₂),
            LinearMap.add_apply, LinearMap.add_apply, map_add, hz₁, hz₂] }
  map_id _ := by
    apply ModuleCat.hom_ext
    ext x
    apply congrArg TensorOutMod.mk
    change TensorProduct.map LinearMap.id LinearMap.id x.val = x.val
    simp
  map_comp {N₁ N₂ N₃} f g := by
    apply ModuleCat.hom_ext
    ext x
    apply congrArg TensorOutMod.mk
    obtain ⟨xv⟩ := x
    induction xv using TensorProduct.inductionOn with
    | tmul p n => rfl
    | add u v hu hv =>
      change TensorProduct.map LinearMap.id ((f ≫ g).hom.restrictScalars R) (u + v) =
        TensorProduct.map LinearMap.id (g.hom.restrictScalars R)
          (TensorProduct.map LinearMap.id (f.hom.restrictScalars R) (u + v))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hu hv

private noncomputable def fromTensorModuleEndFunctor :
    ModuleCat (C ⊗[R] Module.End R P) ⥤ ModuleCat C where
  obj W := ModuleCat.of C (P →ₗ[Module.End R P] TensorEndMod R C P W)
  map {W₁ W₂} h := ModuleCat.ofHom
    { toFun := fun η ↦
        { toFun := fun p ↦ ⟨h.hom (η p).val⟩
          map_add' := fun p₁ p₂ ↦ congrArg TensorEndMod.mk <| by
            change h.hom (η (p₁ + p₂)).val = h.hom (η p₁).val + h.hom (η p₂).val
            rw [map_add]
            exact map_add h.hom _ _
          map_smul' := fun g p ↦ congrArg TensorEndMod.mk <| by
            change h.hom (η (g • p)).val = ((1 : C) ⊗ₜ[R] g) • h.hom (η p).val
            rw [η.map_smul g p, tensorEndMod_end_smul_val, h.hom.map_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ congrArg TensorEndMod.mk (map_add h.hom _ _)
      map_smul' := fun c η ↦ LinearMap.ext fun p ↦ congrArg TensorEndMod.mk <| by
        change h.hom ((c • η) p).val = (c ⊗ₜ[R] (1 : Module.End R P)) • h.hom (η p).val
        have hc : ((c • η) p).val = (c ⊗ₜ[R] (1 : Module.End R P)) • (η p).val := rfl
        rw [hc, h.hom.map_smul] }
  map_id _ := by apply ModuleCat.hom_ext; ext _ _; rfl
  map_comp _ _ := by apply ModuleCat.hom_ext; ext _ _; rfl

private noncomputable def tensorModuleEndUnitFwd (N : ModuleCat C) :
    N →ₗ[C] (P →ₗ[Module.End R P] TensorEndMod R C P (TensorOutMod R C P N)) where
  toFun n :=
    { toFun := fun p ↦ ⟨⟨p ⊗ₜ[R] n⟩⟩
      map_add' := fun p₁ p₂ ↦ congrArg TensorEndMod.mk <| congrArg TensorOutMod.mk
        (TensorProduct.add_tmul p₁ p₂ n)
      map_smul' := fun g p ↦ congrArg TensorEndMod.mk <| congrArg TensorOutMod.mk <| by
        change g p ⊗ₜ[R] n = g p ⊗ₜ[R] ((1 : C) • n)
        rw [one_smul] }
  map_add' n₁ n₂ := LinearMap.ext fun p ↦ congrArg TensorEndMod.mk <|
    congrArg TensorOutMod.mk (TensorProduct.tmul_add p n₁ n₂)
  map_smul' _ _ := LinearMap.ext fun _ ↦ congrArg TensorEndMod.mk (congrArg TensorOutMod.mk rfl)

private theorem tensorModuleEndUnitFwd_bijective [Module.Finite R P] [Module.Projective R P]
    [FaithfulSMul R P] (N : ModuleCat C) :
    Function.Bijective (tensorModuleEndUnitFwd R C P N) := by
  -- Step 1: Choose dual evaluation data `∑ φ_i(m_i) = 1` for `P` to define the candidate inverse.
  obtain ⟨k, φ, m, h1⟩ := Module.Projective.exists_finset_sum_dual_apply_eq_one R P
  let inv : (P →ₗ[Module.End R P] TensorEndMod R C P (TensorOutMod R C P N)) → N :=
    fun T ↦ ∑ i : Fin k, TensorProduct.lid R N ((φ i).rTensor N (T (m i)).val.val)
  have hleft : Function.LeftInverse inv (tensorModuleEndUnitFwd R C P N) := fun n ↦ by
    change ∑ i : Fin k, TensorProduct.lid R N ((φ i).rTensor N (m i ⊗ₜ[R] n)) = n
    simp [← Finset.sum_smul, h1]
  -- Step 2: Verify `tensorModuleEndUnitFwd ∘ inv = id` via `Module.End R P`-linearity of `T`.
  have hright : Function.RightInverse inv (tensorModuleEndUnitFwd R C P N) := fun T ↦ by
    ext p
    apply congrArg TensorEndMod.mk
    apply congrArg TensorOutMod.mk
    change p ⊗ₜ[R] ∑ i : Fin k, TensorProduct.lid R N ((φ i).rTensor N (T (m i)).val.val) =
      (T p).val.val
    rw [TensorProduct.tmul_sum]
    have key : ∀ (i : Fin k) (z : P ⊗[R] N),
        p ⊗ₜ[R] TensorProduct.lid R N ((φ i).rTensor N z) =
          TensorProduct.map ((φ i).smulRight p) LinearMap.id z := fun i z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul q x => simp [TensorProduct.smul_tmul]
      | add z₁ z₂ ih₁ ih₂ => simp [map_add, TensorProduct.tmul_add, ih₁, ih₂]
    have hT : ∀ i : Fin k,
        TensorProduct.map ((φ i).smulRight p) LinearMap.id (T (m i)).val.val =
          (T (((φ i).smulRight p : Module.End R P) • m i)).val.val := fun i ↦ by
      have hmap := congrArg (fun u ↦ u.val.val)
        (T.map_smul ((φ i).smulRight p : Module.End R P) (m i))
      change (T (((φ i).smulRight p : Module.End R P) • m i)).val.val =
        tensorOutActionAlgHom R C P N (1 ⊗ₜ[R] (φ i).smulRight p) (T (m i)).val.val at hmap
      rw [hmap]
      have hgen : ∀ z : P ⊗[R] N,
          TensorProduct.map ((φ i).smulRight p) LinearMap.id z =
            tensorOutActionAlgHom R C P N (1 ⊗ₜ[R] (φ i).smulRight p) z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul q x =>
          rw [TensorProduct.map_tmul, LinearMap.id_apply, tensorOutActionAlgHom_tmul_apply,
            one_smul]
        | add u v hu hv => simp only [map_add, hu, hv]
      exact hgen (T (m i)).val.val
    simp_rw [key, hT]
    have hsum_val : ∀ (s : Finset (Fin k))
        (F : Fin k → TensorEndMod R C P (TensorOutMod R C P N)),
        (∑ i ∈ s, F i).val.val = ∑ i ∈ s, (F i).val.val := fun s F ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    have hm : ∑ i : Fin k, ((φ i).smulRight p : Module.End R P) • m i = p := by
      simp [Module.End.smul_def, ← Finset.sum_smul, h1]
    rw [← hsum_val, ← map_sum, hm]
  exact ⟨hleft.injective, hright.surjective⟩

private noncomputable def tensorModuleEndCounitFwd (W : Type u) [AddCommGroup W]
    [Module (C ⊗[R] Module.End R P) W] :
    TensorOutMod R C P (P →ₗ[Module.End R P] TensorEndMod R C P W) →ₗ[C ⊗[R] Module.End R P] W where
  toFun x := (TauCeti.isotypicEval R x.val).val
  map_add' x y := congrArg TensorEndMod.val (map_add (TauCeti.isotypicEval R) x.val y.val)
  map_smul' z x := by
    let H := P →ₗ[Module.End R P] TensorEndMod R C P W
    obtain ⟨xv⟩ := x
    change (TauCeti.isotypicEval R (tensorOutActionAlgHom R C P H z xv)).val =
      z • (TauCeti.isotypicEval R xv).val
    induction z using TensorProduct.inductionOn with
    | tmul c g =>
      induction xv using TensorProduct.inductionOn with
      | tmul p η =>
        rw [tensorOutActionAlgHom_tmul_apply, TauCeti.isotypicEval_tmul,
          TauCeti.isotypicEval_tmul]
        have hc : ((c • η) (g p)).val = (c ⊗ₜ[R] (1 : Module.End R P)) • (η (g p)).val := rfl
        have hg : (η (g p)).val = ((1 : C) ⊗ₜ[R] g) • (η p).val := by
          change (η (g • p)).val = ((1 : C) ⊗ₜ[R] g) • (η p).val
          rw [η.map_smul g p]
          rfl
        rw [hc, hg, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add u v hu hv =>
        rw [map_add, map_add (TauCeti.isotypicEval R), map_add (TauCeti.isotypicEval R)]
        exact (congrArg₂ (· + ·) hu hv).trans (smul_add _ _ _).symm
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add (tensorOutActionAlgHom R C P H), LinearMap.add_apply,
        map_add (TauCeti.isotypicEval R)]
      exact (congrArg₂ (· + ·) hz₁ hz₂).trans (add_smul _ _ _).symm

private theorem tensorModuleEndCounitFwd_bijective [Module.Finite R P] [Module.Projective R P]
    (W : Type u) [AddCommGroup W] [Module (C ⊗[R] Module.End R P) W] :
    Function.Bijective (tensorModuleEndCounitFwd R C P W) := by
  have hlsmul : Function.Bijective
      (Algebra.lsmul R R P : Module.End R P →ₐ[R] Module.End R P) :=
    lsmul_moduleEnd_bijective (R := R) P
  let eE := TauCeti.isotypicTensorEquivOfBijective (M := TensorEndMod R C P W) hlsmul
  refine ⟨fun ⟨xv⟩ ⟨yv⟩ h ↦ ?_, fun w ↦ ⟨⟨eE.symm ⟨w⟩⟩, ?_⟩⟩
  · congr 1
    change (TauCeti.isotypicEval R xv).val = (TauCeti.isotypicEval R yv).val at h
    rw [← TauCeti.isotypicTensorEquivOfBijective_apply hlsmul,
      ← TauCeti.isotypicTensorEquivOfBijective_apply hlsmul] at h
    exact eE.injective (tensorEndModEquiv.injective h)
  · change (TauCeti.isotypicEval R (eE.symm ⟨w⟩)).val = w
    rw [← TauCeti.isotypicTensorEquivOfBijective_apply hlsmul]
    exact congrArg TensorEndMod.val (eE.apply_symm_apply ⟨w⟩)

private noncomputable def tensorModuleEndCounitLinearEquiv [Module.Finite R P]
    [Module.Projective R P] (W : Type u) [AddCommGroup W] [Module (C ⊗[R] Module.End R P) W] :
    TensorOutMod R C P (P →ₗ[Module.End R P] TensorEndMod R C P W) ≃ₗ[C ⊗[R] Module.End R P] W :=
  LinearEquiv.ofBijective (tensorModuleEndCounitFwd R C P W)
    (tensorModuleEndCounitFwd_bijective R C P W)

private lemma tensorModuleEndCounitLinearEquiv_tmul [Module.Finite R P] [Module.Projective R P]
    (W : Type u) [AddCommGroup W] [Module (C ⊗[R] Module.End R P) W]
    (p : P) (η : P →ₗ[Module.End R P] TensorEndMod R C P W) :
    tensorModuleEndCounitLinearEquiv R C P W ⟨p ⊗ₜ[R] η⟩ = (η p).val := by
  change (TauCeti.isotypicEval R (p ⊗ₜ[R] η)).val = (η p).val
  rw [TauCeti.isotypicEval_tmul]

private noncomputable def tensorModuleEndUnitIso [Module.Finite R P] [Module.Projective R P]
    [FaithfulSMul R P] :
    𝟭 (ModuleCat C) ≅ toTensorModuleEndFunctor R C P ⋙ fromTensorModuleEndFunctor R C P :=
  NatIso.ofComponents
    (fun N ↦ LinearEquiv.toModuleIso (X₁ := N)
      (X₂ := (toTensorModuleEndFunctor R C P ⋙ fromTensorModuleEndFunctor R C P).obj N)
      (LinearEquiv.ofBijective (tensorModuleEndUnitFwd R C P N)
        (tensorModuleEndUnitFwd_bijective R C P N)))
    (fun _ ↦ by apply ModuleCat.hom_ext; ext _; rfl)

private noncomputable def tensorModuleEndCounitIso [Module.Finite R P] [Module.Projective R P] :
    fromTensorModuleEndFunctor R C P ⋙ toTensorModuleEndFunctor R C P ≅
      𝟭 (ModuleCat (C ⊗[R] Module.End R P)) :=
  NatIso.ofComponents
    (fun W ↦ LinearEquiv.toModuleIso
      (X₁ := (fromTensorModuleEndFunctor R C P ⋙ toTensorModuleEndFunctor R C P).obj W)
      (X₂ := W) (tensorModuleEndCounitLinearEquiv R C P W))
    (fun {W₁ W₂} h ↦ by
      apply ModuleCat.hom_ext
      ext ⟨xv⟩
      let hR : (P →ₗ[Module.End R P] TensorEndMod R C P W₁) →ₗ[R]
          (P →ₗ[Module.End R P] TensorEndMod R C P W₂) :=
        ((fromTensorModuleEndFunctor R C P).map h).hom.restrictScalars R
      have hgen : ∀ z : P ⊗[R] (P →ₗ[Module.End R P] TensorEndMod R C P W₁),
          tensorModuleEndCounitLinearEquiv R C P W₂ ⟨TensorProduct.map LinearMap.id hR z⟩ =
            h.hom (tensorModuleEndCounitLinearEquiv R C P W₁ ⟨z⟩) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul p η =>
          rw [TensorProduct.map_tmul, LinearMap.id_apply, tensorModuleEndCounitLinearEquiv_tmul,
            tensorModuleEndCounitLinearEquiv_tmul]
          rfl
        | add u v hu hv =>
          have ha1 : (⟨TensorProduct.map LinearMap.id hR (u + v)⟩ :
              TensorOutMod R C P (P →ₗ[Module.End R P] TensorEndMod R C P W₂)) =
            ⟨TensorProduct.map LinearMap.id hR u⟩ + ⟨TensorProduct.map LinearMap.id hR v⟩ :=
            congrArg TensorOutMod.mk (map_add _ u v)
          rw [ha1, show (⟨u + v⟩ : TensorOutMod R C P _) = ⟨u⟩ + ⟨v⟩ from rfl,
            map_add, map_add, map_add, hu, hv]
      exact hgen xv)

/-- Explicit `R`-linear Morita equivalence between an associative unital `R`-algebra `C` and
`C ⊗[R] Module.End R P` for any finitely generated, projective, faithful `R`-module `P` in the same
universe `u`, sending `N` to `P ⊗[R] N` and `W` to `P →ₗ[Module.End R P] W`. -/
noncomputable def MoritaEquivalence.tensorProductModuleEnd [Module.Finite R P]
    [Module.Projective R P] [FaithfulSMul R P] :
    _root_.MoritaEquivalence R C (C ⊗[R] Module.End R P) where
  eqv :=
    { functor := toTensorModuleEndFunctor R C P
      inverse := fromTensorModuleEndFunctor R C P
      unitIso := tensorModuleEndUnitIso R C P
      counitIso := tensorModuleEndCounitIso R C P
      functor_unitIso_comp := fun N ↦ by
        apply ModuleCat.hom_ext
        ext ⟨xv⟩
        let uR : N →ₗ[R] (P →ₗ[Module.End R P] TensorEndMod R C P (TensorOutMod R C P N)) :=
          (tensorModuleEndUnitFwd R C P N).restrictScalars R
        have hgen : ∀ z : P ⊗[R] N,
            tensorModuleEndCounitLinearEquiv R C P (TensorOutMod R C P N)
              ⟨TensorProduct.map LinearMap.id uR z⟩ = (⟨z⟩ : TensorOutMod R C P N) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul p n =>
            rw [TensorProduct.map_tmul, LinearMap.id_apply,
              tensorModuleEndCounitLinearEquiv_tmul]
            rfl
          | add u v hu hv =>
            have ha1 : (⟨TensorProduct.map LinearMap.id uR (u + v)⟩ :
                TensorOutMod R C P _) =
              ⟨TensorProduct.map LinearMap.id uR u⟩ + ⟨TensorProduct.map LinearMap.id uR v⟩ :=
              congrArg TensorOutMod.mk (map_add _ u v)
            rw [ha1, show (⟨u + v⟩ : TensorOutMod R C P N) = ⟨u⟩ + ⟨v⟩ from rfl,
              map_add, hu, hv]
        exact hgen xv }
  linear :=
    { map_smul := fun {N₁ N₂} f r ↦ by
        apply ModuleCat.hom_ext
        ext ⟨xv⟩
        apply congrArg TensorOutMod.mk
        change TensorProduct.map LinearMap.id ((r • f).hom.restrictScalars R) xv =
          tensorOutActionAlgHom R C P N₂ (algebraMap R (C ⊗[R] Module.End R P) r)
            (TensorProduct.map LinearMap.id (f.hom.restrictScalars R) xv)
        induction xv using TensorProduct.inductionOn with
        | tmul p n =>
          change p ⊗ₜ[R] (algebraMap R C r • f.hom n) =
            (1 : Module.End R P) p ⊗ₜ[R] (algebraMap R C r • f.hom n)
          rw [one_apply_eq_self]
        | add u v hu hv => rw [map_add, map_add, map_add, hu, hv] }

namespace MoritaEquivalence

section TensorProductModuleEndAPI

variable [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P]

/-- `R`-linear equivalence `((tensorProductModuleEnd R C P).eqv.functor.obj N) ≃ₗ[R] P ⊗[R] N`. -/
noncomputable def tensorProductModuleEndFunctorObjEquiv (N : ModuleCat C) :
    ((tensorProductModuleEnd R C P).eqv.functor.obj N : Type u) ≃ₗ[R] P ⊗[R] N where
  toFun x := x.val
  invFun z := ⟨z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change tensorOutActionAlgHom R C P N (algebraMap R (C ⊗[R] Module.End R P) r) x.val = r • x.val
    rw [AlgHom.commutes]
    rfl

/-- Evaluation of `(tensorProductModuleEnd R C P).eqv.functor.map f` on `P ⊗[R] N`. -/
@[simp, grind =] theorem tensorProductModuleEndFunctorObjEquiv_map_apply {N₁ N₂ : ModuleCat C}
    (f : N₁ ⟶ N₂) (x : (tensorProductModuleEnd R C P).eqv.functor.obj N₁) :
    tensorProductModuleEndFunctorObjEquiv R C P N₂
        (((tensorProductModuleEnd R C P).eqv.functor.map f) x) =
      TensorProduct.map LinearMap.id (f.hom.restrictScalars R)
        (tensorProductModuleEndFunctorObjEquiv R C P N₁ x) := by
  rfl

/-- Evaluation of `(c ⊗ₜ[R] g) • x` via `tensorProductModuleEndFunctorObjEquiv`. -/
@[simp, grind =] theorem tensorProductModuleEndFunctorObjEquiv_tmul_smul (N : ModuleCat C) (c : C)
    (g : Module.End R P) (x : (tensorProductModuleEnd R C P).eqv.functor.obj N) :
    tensorProductModuleEndFunctorObjEquiv R C P N
        ((c ⊗ₜ[R] g : C ⊗[R] Module.End R P) • x) =
      TensorProduct.map g (DistribSMul.toLinearMap R N c)
        (tensorProductModuleEndFunctorObjEquiv R C P N x) := by
  rfl

/-- Canonical `R`-linear evaluation of `(tensorProductModuleEnd R C P).eqv.inverse.obj W`. -/
noncomputable def tensorProductModuleEndInverseEval (W : ModuleCat (C ⊗[R] Module.End R P)) :
    ((tensorProductModuleEnd R C P).eqv.inverse.obj W : Type u) →ₗ[R] (P →ₗ[R] W) where
  toFun η :=
    let η' : P →ₗ[Module.End R P] TensorEndMod R C P W := η
    { toFun := fun p ↦ (η' p).val
      map_add' := fun p₁ p₂ ↦ congrArg TensorEndMod.val (η'.map_add p₁ p₂)
      map_smul' := fun r p ↦ by
        have hp : r • p = (algebraMap R (Module.End R P) r) • p := by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        change (η' (r • p)).val = algebraMap R (C ⊗[R] Module.End R P) r • (η' p).val
        rw [hp, η'.map_smul, tensorEndMod_end_smul_val,
          ← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval R C P W` is injective. -/
theorem tensorProductModuleEndInverseEval_injective (W : ModuleCat (C ⊗[R] Module.End R P)) :
    Function.Injective (tensorProductModuleEndInverseEval R C P W) := fun η₁ η₂ h ↦ by
  let f₁ : P →ₗ[Module.End R P] TensorEndMod R C P W := η₁
  let f₂ : P →ₗ[Module.End R P] TensorEndMod R C P W := η₂
  change f₁ = f₂
  exact LinearMap.ext fun p ↦ congrArg TensorEndMod.mk (LinearMap.congr_fun h p)

/-- Elements of `(tensorProductModuleEnd R C P).eqv.inverse.obj W` intertwine `Module.End R P`. -/
@[simp, grind =] theorem tensorProductModuleEndInverseEval_end_apply
    (W : ModuleCat (C ⊗[R] Module.End R P))
    (η : (tensorProductModuleEnd R C P).eqv.inverse.obj W) (g : Module.End R P) (p : P) :
    tensorProductModuleEndInverseEval R C P W η (g p) =
      ((1 : C) ⊗ₜ[R] g : C ⊗[R] Module.End R P) •
        tensorProductModuleEndInverseEval R C P W η p := by
  let η' : P →ₗ[Module.End R P] TensorEndMod R C P W := η
  exact congrArg TensorEndMod.val (η'.map_smul g p)

/-- Range characterization of
`PaperLib.MoritaEquivalence.tensorProductModuleEndInverseEval R C P W`. -/
theorem mem_range_tensorProductModuleEndInverseEval_iff
    (W : ModuleCat (C ⊗[R] Module.End R P)) (f : P →ₗ[R] W) :
    f ∈ LinearMap.range (tensorProductModuleEndInverseEval R C P W) ↔
      ∀ (g : Module.End R P) (p : P),
        f (g p) = ((1 : C) ⊗ₜ[R] g : C ⊗[R] Module.End R P) • f p := by
  refine ⟨by rintro ⟨η, rfl⟩ g p; exact tensorProductModuleEndInverseEval_end_apply R C P W η g p,
    fun hf ↦ ?_⟩
  let η : P →ₗ[Module.End R P] TensorEndMod R C P W :=
    { toFun := fun p ↦ ⟨f p⟩
      map_add' := fun p₁ p₂ ↦ congrArg TensorEndMod.mk (f.map_add p₁ p₂)
      map_smul' := fun g p ↦ congrArg TensorEndMod.mk (hf g p) }
  exact ⟨η, LinearMap.ext fun _ ↦ rfl⟩

/-- Compatibility of `tensorProductModuleEndInverseEval` with the `C`-action. -/
@[simp, grind =] theorem tensorProductModuleEndInverseEval_smul_apply
    (W : ModuleCat (C ⊗[R] Module.End R P)) (c : C)
    (η : (tensorProductModuleEnd R C P).eqv.inverse.obj W) (p : P) :
    tensorProductModuleEndInverseEval R C P W (c • η) p =
      (c ⊗ₜ[R] (1 : Module.End R P) : C ⊗[R] Module.End R P) •
        tensorProductModuleEndInverseEval R C P W η p := by
  rfl

/-- Evaluation of `(tensorProductModuleEnd R C P).eqv.inverse.map h` via `InverseEval`. -/
@[simp, grind =] theorem tensorProductModuleEndInverseEval_map_apply
    {W₁ W₂ : ModuleCat (C ⊗[R] Module.End R P)} (h : W₁ ⟶ W₂)
    (η : (tensorProductModuleEnd R C P).eqv.inverse.obj W₁) (p : P) :
    tensorProductModuleEndInverseEval R C P W₂
        (((tensorProductModuleEnd R C P).eqv.inverse.map h) η) p =
      h (tensorProductModuleEndInverseEval R C P W₁ η p) := by
  rfl

/-- Evaluation of the unit natural isomorphism of
`PaperLib.MoritaEquivalence.tensorProductModuleEnd`. -/
@[simp, grind =] theorem tensorProductModuleEndInverseEval_unitIso_hom_app (N : ModuleCat C)
    (n : N) (p : P) :
    dsimp% tensorProductModuleEndInverseEval R C P
        ((tensorProductModuleEnd R C P).eqv.functor.obj N)
        (((tensorProductModuleEnd R C P).eqv.unitIso.hom.app N) n) p =
      (tensorProductModuleEndFunctorObjEquiv R C P N).symm (p ⊗ₜ[R] n) := by
  rfl

/-- Evaluation of the counit natural isomorphism of
`PaperLib.MoritaEquivalence.tensorProductModuleEnd`. -/
@[simp, grind =] theorem tensorProductModuleEnd_counitIso_hom_app_symm_tmul
    (W : ModuleCat (C ⊗[R] Module.End R P)) (p : P)
    (η : (tensorProductModuleEnd R C P).eqv.inverse.obj W) :
    dsimp% ((tensorProductModuleEnd R C P).eqv.counitIso.hom.app W)
        ((tensorProductModuleEndFunctorObjEquiv R C P
          ((tensorProductModuleEnd R C P).eqv.inverse.obj W)).symm (p ⊗ₜ[R] η)) =
      tensorProductModuleEndInverseEval R C P W η p :=
  tensorModuleEndCounitLinearEquiv_tmul R C P W p η

end TensorProductModuleEndAPI

end MoritaEquivalence

/-- For any associative unital `R`-algebra `C` and any finitely generated, projective, faithful
`R`-module `P` in the same universe `u`, `C` and `C ⊗[R] Module.End R P` are `R`-linearly Morita
equivalent. -/
theorem IsMoritaEquivalent.tensorProductModuleEnd [Module.Finite R P] [Module.Projective R P]
    [FaithfulSMul R P] : _root_.IsMoritaEquivalent R C (C ⊗[R] Module.End R P) :=
  ⟨⟨MoritaEquivalence.tensorProductModuleEnd R C P⟩⟩

end TensorModuleEndFunctors

end TensorModuleEndMorita

section MoritaToEndAndTFAE

open scoped ModuleCat.Algebra

private lemma sum_proj_comp_single_eq_id {D M : Type u} [Ring D] [AddCommGroup M] [Module D M]
    (n : ℕ) :
    ∑ i : Fin n,
        ModuleCat.ofHom (LinearMap.proj i : (Fin n → M) →ₗ[D] M) ≫
          ModuleCat.ofHom (LinearMap.single D (fun _ : Fin n ↦ M) i) =
      𝟙 (ModuleCat.of D (Fin n → M)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  ext j
  simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply, LinearMap.id_apply]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
    (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same]

private lemma single_comp_proj_eq_ite {D M : Type u} [Ring D] [AddCommGroup M] [Module D M]
    (n : ℕ) (i j : Fin n) :
    ModuleCat.ofHom (LinearMap.single D (fun _ : Fin n ↦ M) i) ≫
        ModuleCat.ofHom (LinearMap.proj j : (Fin n → M) →ₗ[D] M) =
      if i = j then 𝟙 (ModuleCat.of D M) else 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : M)
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; simp [Pi.single_eq_of_ne' hij]

private lemma exists_fin_retraction_of_equivalence {D E : Type u} [Ring D] [Ring E]
    (eqv : ModuleCat.{u} D ≌ ModuleCat.{u} E) :
    ∃ (n : ℕ) (ι : eqv.functor.obj (ModuleCat.of D D) ⟶ ModuleCat.of E (Fin n → E))
      (π : ModuleCat.of E (Fin n → E) ⟶ eqv.functor.obj (ModuleCat.of D D)),
      ι ≫ π = 𝟙 (eqv.functor.obj (ModuleCat.of D D)) := by
  -- Step 1: Show `G = eqv.inverse(E)` is projective over `D` with trace ideal `I = ⊤`.
  let _ : eqv.functor.Additive := eqv.functor.additive_of_preserves_binary_products
  let _ : eqv.inverse.Additive := eqv.inverse.additive_of_preserves_binary_products
  let G : ModuleCat.{u} D := eqv.inverse.obj (ModuleCat.of E E)
  have hprojE : CategoryTheory.Projective (ModuleCat.of E E) :=
    (IsProjective.iff_projective (R := E) E).mp inferInstance
  have _ : Module.Projective D G :=
    (IsProjective.iff_projective (R := D) G).mpr (eqv.symm.toAdjunction.map_projective _ hprojE)
  let I : Submodule D D := ⨆ φ : G →ₗ[D] D, LinearMap.range φ
  have hq0 : ∀ h : G ⟶ ModuleCat.of D (D ⧸ I), h = 0 := fun h ↦ by
    obtain ⟨f, hf⟩ := Module.projective_lifting_property I.mkQ h.hom (Submodule.mkQ_surjective I)
    apply ModuleCat.hom_ext
    rw [← hf]
    ext x
    change I.mkQ (f x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_iSup_of_mem f ⟨x, rfl⟩
  let Q_cat : ModuleCat.{u} E := eqv.functor.obj (ModuleCat.of D (D ⧸ I))
  have hEq0 : ∀ k : ModuleCat.of E E ⟶ Q_cat, k = 0 := fun k ↦ by
    let isoEG : eqv.functor.obj G ≅ ModuleCat.of E E := eqv.counitIso.app (ModuleCat.of E E)
    have hpre := hq0 (eqv.fullyFaithfulFunctor.preimage (isoEG.hom ≫ k))
    have hmap : isoEG.hom ≫ k = 0 := by
      rw [← eqv.fullyFaithfulFunctor.map_preimage (isoEG.hom ≫ k), hpre, Functor.map_zero]
    simpa using isoEG.inv ≫= hmap
  have hidQ : 𝟙 Q_cat = 0 := by
    apply ModuleCat.hom_ext
    ext x
    have h := hEq0 (ModuleCat.ofHom (LinearMap.toSpanSingleton E Q_cat x))
    simpa using congrArg (fun m : ModuleCat.of E E ⟶ Q_cat ↦ m.hom 1) h
  have hidQuot : 𝟙 (ModuleCat.of D (D ⧸ I)) = 0 := by
    let isoInv : eqv.inverse.obj Q_cat ≅ ModuleCat.of D (D ⧸ I) :=
      (eqv.unitIso.app (ModuleCat.of D (D ⧸ I))).symm
    have hmap : eqv.inverse.map (𝟙 Q_cat) = 0 := by rw [hidQ, Functor.map_zero]
    rw [CategoryTheory.Functor.map_id] at hmap
    have hconj : isoInv.inv ≫ 𝟙 (eqv.inverse.obj Q_cat) ≫ isoInv.hom = 0 := by
      rw [hmap, Limits.zero_comp, Limits.comp_zero]
    simpa using hconj
  have hItop : I = ⊤ := eq_top_iff.mpr fun d _ ↦ by
    have h0 : (I.mkQ d : D ⧸ I) = 0 :=
      congrArg (fun m : ModuleCat.of D (D ⧸ I) ⟶ ModuleCat.of D (D ⧸ I) ↦ m.hom (I.mkQ d)) hidQuot
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  -- Step 2: Exhibit `D` as a split direct summand of `Fin s.card → G` in `ModuleCat D`.
  have h1mem : (1 : D) ∈ I := by rw [hItop]; exact Submodule.mem_top
  change (1 : D) ∈ ⨆ φ : G →ₗ[D] D, LinearMap.range φ at h1mem
  rw [Submodule.mem_iSup_iff_exists_finset] at h1mem
  obtain ⟨s, hs⟩ := h1mem
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at hs
  obtain ⟨μ, hμ⟩ := hs
  classical
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let gVec : Fin s.card → G := fun i ↦ Classical.choose (μ (eFin i)).property
  have hgVec : ∀ i : Fin s.card, (eFin i).val (gVec i) = (μ (eFin i)).val := fun i ↦
    Classical.choose_spec (μ (eFin i)).property
  have hsum1 : ∑ i : Fin s.card, (eFin i).val (gVec i) = 1 := by
    simp_rw [hgVec]
    have hbij : ∑ i : Fin s.card, (μ (eFin i)).val = ∑ x ∈ s.attach, (μ x).val :=
      eFin.sum_comp (fun x : s ↦ (μ x).val)
    rw [hbij, Finset.sum_attach s (fun φ ↦ (μ φ).val)]
    exact hμ
  let ιD : ModuleCat.of D D ⟶ ModuleCat.of D (Fin s.card → G) :=
    ModuleCat.ofHom (LinearMap.pi fun i ↦ LinearMap.toSpanSingleton D G (gVec i))
  let πD : ModuleCat.of D (Fin s.card → G) ⟶ ModuleCat.of D D :=
    ModuleCat.ofHom (∑ i : Fin s.card, (eFin i).val.comp (LinearMap.proj i))
  have hD_id : ιD ≫ πD = 𝟙 (ModuleCat.of D D) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro d
    simp only [ιD, πD, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.id_apply, map_smul, smul_eq_mul,
      ← Finset.mul_sum, hsum1, mul_one]
  -- Step 3: Transport the finite biproduct retraction along `eqv.functor` to `Fin s.card → E`.
  let projD (i : Fin s.card) : ModuleCat.of D (Fin s.card → G) ⟶ G :=
    ModuleCat.ofHom (LinearMap.proj i)
  let singleD (i : Fin s.card) : G ⟶ ModuleCat.of D (Fin s.card → G) :=
    ModuleCat.ofHom (LinearMap.single D (fun _ : Fin s.card ↦ G) i)
  let isoFG : eqv.functor.obj G ≅ ModuleCat.of E E := eqv.counitIso.app (ModuleCat.of E E)
  let singleE (i : Fin s.card) : ModuleCat.of E E ⟶ ModuleCat.of E (Fin s.card → E) :=
    ModuleCat.ofHom (LinearMap.single E (fun _ : Fin s.card ↦ E) i)
  let projE (i : Fin s.card) : ModuleCat.of E (Fin s.card → E) ⟶ ModuleCat.of E E :=
    ModuleCat.ofHom (LinearMap.proj i)
  let ιE : eqv.functor.obj (ModuleCat.of D D) ⟶ ModuleCat.of E (Fin s.card → E) :=
    ∑ i : Fin s.card, (eqv.functor.map (ιD ≫ projD i) ≫ isoFG.hom) ≫ singleE i
  let πE : ModuleCat.of E (Fin s.card → E) ⟶ eqv.functor.obj (ModuleCat.of D D) :=
    ∑ j : Fin s.card, projE j ≫ (isoFG.inv ≫ eqv.functor.map (singleD j ≫ πD))
  refine ⟨s.card, ιE, πE, ?_⟩
  simp only [ιE, πE, Preadditive.sum_comp, Preadditive.comp_sum]
  have hinner : ∀ i : Fin s.card,
      ∑ j : Fin s.card,
        ((eqv.functor.map (ιD ≫ projD i) ≫ isoFG.hom) ≫ singleE i) ≫
          projE j ≫ isoFG.inv ≫ eqv.functor.map (singleD j ≫ πD) =
        eqv.functor.map (ιD ≫ (projD i ≫ singleD i) ≫ πD) := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · have hii : singleE i ≫ projE i = 𝟙 (ModuleCat.of E E) := by
        simpa using single_comp_proj_eq_ite (D := E) (M := E) s.card i i
      simp only [Category.assoc, reassoc_of% hii, Iso.hom_inv_id_assoc, ← eqv.functor.map_comp]
    · intro j _ hji
      have h0 : singleE i ≫ projE j = 0 := by
        rw [single_comp_proj_eq_ite s.card i j, ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm]
      simp only [Category.assoc, reassoc_of% h0, Limits.zero_comp, Limits.comp_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_mid : (∑ i : Fin s.card, ιD ≫ (projD i ≫ singleD i) ≫ πD) =
      ιD ≫ (∑ i : Fin s.card, projD i ≫ singleD i) ≫ πD := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hinner i,
    ← Functor.map_sum eqv.functor _ Finset.univ, hsum_mid,
    sum_proj_comp_single_eq_id s.card, Category.id_comp, hD_id, CategoryTheory.Functor.map_id]

private theorem exists_algEquiv_moduleEnd_of_moritaEquivalence {R : Type u} [CommRing R]
    {A B : Type u} [Ring A] [Algebra R A] [IsAzumaya R A] [Ring B] [Algebra R B] [IsAzumaya R B]
    (e : _root_.MoritaEquivalence R B A) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
      (_ : Module.Projective R Q) (_ : FaithfulSMul R Q),
      Nonempty (A ⊗[R] Bᵐᵒᵖ ≃ₐ[R] Module.End R Q) := by
  -- Step 1: Set `Q = e(B)` and show `Q` is finitely generated, projective, and faithful over `R`.
  let Q_cat : ModuleCat.{u} A := e.eqv.functor.obj (ModuleCat.of B B)
  let Q : Type u := Q_cat
  let _ : Module R Q := Module.compHom Q (algebraMap R A)
  let _ : IsScalarTower R A Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨m, ιQ, πQ, hQ_id⟩ := exists_fin_retraction_of_equivalence e.eqv
  let ιQ_R : Q →ₗ[R] (Fin m → A) := ιQ.hom.restrictScalars R
  let πQ_R : (Fin m → A) →ₗ[R] Q := πQ.hom.restrictScalars R
  have hQ_R : πQ_R.comp ιQ_R = LinearMap.id :=
    LinearMap.ext fun q ↦ congrArg (fun k : Q_cat ⟶ Q_cat ↦ k.hom q) hQ_id
  let _ : Module.Finite R Q := Module.Finite.of_surjective πQ_R fun q ↦
    ⟨ιQ_R q, LinearMap.congr_fun hQ_R q⟩
  let _ : Module.Projective R (Fin m → A) := moduleProjective_pi_fin m A
  let _ : Module.Projective R Q := Module.Projective.of_split ιQ_R πQ_R hQ_R
  let ρB : Bᵐᵒᵖ ≃ₐ[R] Module.End A Q := (ModuleCat.regularEndAlgEquiv R B).trans
      ((e.endAlgEquiv (ModuleCat.of B B)).trans (ModuleCat.endModuleEndAlgEquiv R Q_cat))
  let _ : FaithfulSMul R Q := ⟨fun {r₁ r₂} hr ↦
    IsAzumaya.algebraMap_injective R Bᵐᵒᵖ <| ρB.injective <| LinearMap.ext fun q ↦ by
      change ρB (algebraMap R Bᵐᵒᵖ r₁) q = ρB (algebraMap R Bᵐᵒᵖ r₂) q
      rw [ρB.commutes, ρB.commutes]
      exact hr q⟩
  -- Step 2: Build the commuting action homomorphism `α : A ⊗[R] Bᵐᵒᵖ →ₐ[R] Module.End R Q`.
  let _ : IsAzumaya R (Module.End R Q) := IsAzumaya.moduleEnd R Q
  let actA : A →ₐ[R] Module.End R Q := Algebra.lsmul R R Q
  let actB : Bᵐᵒᵖ →ₐ[R] Module.End R Q :=
    { toFun := fun b ↦ (ρB b).restrictScalars R
      map_one' := by ext; simp
      map_mul' := by intro _ _; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro _ _; ext; simp
      commutes' := fun r ↦ LinearMap.ext fun q ↦ by
        change ρB (algebraMap R Bᵐᵒᵖ r) q = r • q
        rw [ρB.commutes]
        rfl }
  have hact_comm : ∀ (a : A) (b : Bᵐᵒᵖ), Commute (actA a) (actB b) := fun a b ↦
    LinearMap.ext fun q ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      exact ((ρB b).map_smul a q).symm
  let α : A ⊗[R] Bᵐᵒᵖ →ₐ[R] Module.End R Q := Algebra.TensorProduct.lift actA actB hact_comm
  -- Step 3: Show `C_{End_R(Q)}(im α) = ⊥` and apply Azumaya commutant duality.
  have hcent_bot : Subalgebra.centralizer R (Set.range α) = ⊥ := by
    refine le_antisymm (fun g hg ↦ ?_) bot_le
    have hgA : ∀ (a : A) (q : Q), g (a • q) = a • g q := fun a q ↦ by
      have hαa : α (a ⊗ₜ[R] 1) = actA a := by
        change Algebra.TensorProduct.lift actA actB hact_comm (a ⊗ₜ[R] 1) = actA a
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact (LinearMap.congr_fun
        ((Subalgebra.mem_centralizer_iff R).mp hg (actA a) ⟨a ⊗ₜ[R] 1, hαa⟩) q).symm
    let gA : Module.End A Q := { toFun := g, map_add' := g.map_add', map_smul' := hgA }
    have hgZ : gA ∈ Subalgebra.center R (Module.End A Q) := by
      rw [Subalgebra.mem_center_iff]
      intro h
      obtain ⟨b, rfl⟩ := ρB.surjective h
      have hαb : α (1 ⊗ₜ[R] b) = actB b := by
        change Algebra.TensorProduct.lift actA actB hact_comm (1 ⊗ₜ[R] b) = actB b
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact LinearMap.ext fun q ↦
        LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff R).mp hg (actB b) ⟨1 ⊗ₜ[R] b, hαb⟩) q
    have hZEnd : Algebra.IsCentral R (Module.End A Q) :=
      let _ : Algebra.IsCentral R Bᵐᵒᵖ := IsAzumaya.isCentral R Bᵐᵒᵖ
      Algebra.IsCentral.of_algEquiv R Bᵐᵒᵖ (Module.End A Q) ρB
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (hZEnd.out hgZ)
    exact Algebra.mem_bot.mpr ⟨r, LinearMap.ext fun q ↦ LinearMap.congr_fun hr q⟩
  let eCent : Subalgebra.centralizer R (Set.range α) ≃ₐ[R] R :=
    (Subalgebra.equivOfEq _ _ hcent_bot).trans
      (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective R (Module.End R Q)))
  let eFull : A ⊗[R] Bᵐᵒᵖ ≃ₐ[R] Module.End R Q :=
    (Algebra.TensorProduct.rid R R (A ⊗[R] Bᵐᵒᵖ)).symm.trans ((Algebra.TensorProduct.congr
      (AlgEquiv.refl : A ⊗[R] Bᵐᵒᵖ ≃ₐ[R] A ⊗[R] Bᵐᵒᵖ) eCent.symm).trans
      (IsAzumaya.tensorCentralizerAlgEquiv α))
  exact ⟨Q, inferInstance, ‹_›, ‹_›, ‹_›, ‹_›, ⟨eFull⟩⟩

section Criteria

variable {R : Type u} [CommRing R]

/-- **Opposite-endomorphism criterion for Azumaya Brauer equivalence**: two bundled Azumaya
`R`-algebras `A, B : AzumayaAlg.{u, u} R` are Azumaya Brauer equivalent if and only if
`A ⊗[R] B.op` is isomorphic as an `R`-algebra to `Module.End R M` for some finitely generated,
projective, faithful `R`-module `M : Type u`. -/
theorem isAzumayaBrauerEquivalent_iff_exists_algEquiv_moduleEnd {A B : AzumayaAlg.{u, u} R} :
    IsAzumayaBrauerEquivalent A B ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M)
        (_ : Module.Projective R M) (_ : FaithfulSMul R M),
        Nonempty (A ⊗[R] B.op ≃ₐ[R] Module.End R M) := by
  rw [← _root_.AzumayaBrauerGroup.mk_eq_mk_iff, ← mul_inv_eq_one,
    ← _root_.AzumayaBrauerGroup.mk_op, ← _root_.AzumayaBrauerGroup.mk_tensorProduct,
    AzumayaBrauerGroup.mk_eq_one_iff_exists_algEquiv_moduleEnd]

/-- **Morita criterion for Azumaya Brauer equivalence**: two bundled Azumaya `R`-algebras
`A, B : AzumayaAlg.{u, u} R` are Azumaya Brauer equivalent if and only if `A` and `B` are
`R`-linearly Morita equivalent. -/
theorem isAzumayaBrauerEquivalent_iff_isMoritaEquivalent {A B : AzumayaAlg.{u, u} R} :
    IsAzumayaBrauerEquivalent A B ↔ _root_.IsMoritaEquivalent R A B := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨ψ⟩⟩ := isAzumayaBrauerEquivalent_iff.mp h
    exact ((IsMoritaEquivalent.tensorProductModuleEnd R A P).trans R
      (_root_.IsMoritaEquivalent.of_algEquiv R ψ)).trans R
      ((IsMoritaEquivalent.tensorProductModuleEnd R B Q).symm R)
  · exact isAzumayaBrauerEquivalent_iff_exists_algEquiv_moduleEnd.mpr
      (exists_algEquiv_moduleEnd_of_moritaEquivalence (e.symm R))

/-- **Three-way characterization of Azumaya Brauer equivalence**: for `A, B : AzumayaAlg.{u, u} R`,
the following are equivalent:
1. `IsAzumayaBrauerEquivalent A B`;
2. `A ⊗[R] B.op ≃ₐ[R] Module.End R M` for some finitely generated, projective, faithful `R`-module
   `M : Type u`;
3. `IsMoritaEquivalent R A B`. -/
theorem IsAzumayaBrauerEquivalent.tfae (A B : AzumayaAlg.{u, u} R) :
    List.TFAE [_root_.IsAzumayaBrauerEquivalent A B,
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M)
        (_ : Module.Projective R M) (_ : FaithfulSMul R M),
        Nonempty (A ⊗[R] B.op ≃ₐ[R] Module.End R M),
      _root_.IsMoritaEquivalent R A B] := by
  tfae_have 1 ↔ 2 := isAzumayaBrauerEquivalent_iff_exists_algEquiv_moduleEnd
  tfae_have 1 ↔ 3 := isAzumayaBrauerEquivalent_iff_isMoritaEquivalent
  tfae_finish

namespace AzumayaBrauerGroup

/-- Two bundled Azumaya `R`-algebras `A, B : AzumayaAlg.{u, u} R` represent the same class in
`AzumayaBrauerGroup R` if and only if they are `R`-linearly Morita equivalent. -/
theorem mk_eq_mk_iff_isMoritaEquivalent {A B : AzumayaAlg.{u, u} R} :
    _root_.AzumayaBrauerGroup.mk A = _root_.AzumayaBrauerGroup.mk B ↔
      _root_.IsMoritaEquivalent R A B :=
  _root_.AzumayaBrauerGroup.mk_eq_mk_iff.trans isAzumayaBrauerEquivalent_iff_isMoritaEquivalent

/-- A bundled Azumaya `R`-algebra `A : AzumayaAlg.{u, u} R` represents `1` in
`AzumayaBrauerGroup R` if and only if `A` is `R`-linearly Morita equivalent to `R`. -/
theorem mk_eq_one_iff_isMoritaEquivalent {A : AzumayaAlg.{u, u} R} :
    _root_.AzumayaBrauerGroup.mk A = 1 ↔ _root_.IsMoritaEquivalent R A R := by
  rw [← _root_.AzumayaBrauerGroup.mk_base, mk_eq_mk_iff_isMoritaEquivalent]

/-- Three-way characterization of class equality `mk A = mk B` in `AzumayaBrauerGroup R`. -/
theorem mk_eq_mk_tfae (A B : AzumayaAlg.{u, u} R) :
    List.TFAE [_root_.AzumayaBrauerGroup.mk A = _root_.AzumayaBrauerGroup.mk B,
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M)
        (_ : Module.Projective R M) (_ : FaithfulSMul R M),
        Nonempty (A ⊗[R] B.op ≃ₐ[R] Module.End R M),
      _root_.IsMoritaEquivalent R A B] := by
  tfae_have 1 ↔ 2 :=
    _root_.AzumayaBrauerGroup.mk_eq_mk_iff.trans
      isAzumayaBrauerEquivalent_iff_exists_algEquiv_moduleEnd
  tfae_have 1 ↔ 3 := mk_eq_mk_iff_isMoritaEquivalent
  tfae_finish

end AzumayaBrauerGroup

end Criteria

end MoritaToEndAndTFAE

section FieldVanishing

/-- Over any separably closed field `K`, the Azumaya Brauer group `AzumayaBrauerGroup K` is trivial
(`Subsingleton`). -/
theorem AzumayaBrauerGroup.subsingleton_of_isSepClosed (K : Type u) [Field K] [IsSepClosed K] :
    Subsingleton (_root_.AzumayaBrauerGroup K) :=
  (_root_.AzumayaBrauerGroup.equivBrauerGroup K).toEquiv.subsingleton_congr.mpr
    (TauCeti.subsingleton_brauerGroup_of_forall_isSplittingField K fun A ↦
      TauCeti.Algebra.isSplittingField_of_isSepClosed K A K)

/-- Over any algebraically closed field `K`, the Azumaya Brauer group `AzumayaBrauerGroup K` is
trivial (`Subsingleton`). -/
theorem AzumayaBrauerGroup.subsingleton_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] :
    Subsingleton (_root_.AzumayaBrauerGroup K) :=
  AzumayaBrauerGroup.subsingleton_of_isSepClosed K

/-- Over any finite field `K`, the Azumaya Brauer group `AzumayaBrauerGroup K` is trivial
(`Subsingleton`) by Wedderburn's little theorem. -/
theorem AzumayaBrauerGroup.subsingleton_of_finite (K : Type u) [Field K] [Finite K] :
    Subsingleton (_root_.AzumayaBrauerGroup K) :=
  (_root_.AzumayaBrauerGroup.equivBrauerGroup K).toEquiv.subsingleton_congr.mpr
    (TauCeti.subsingleton_brauerGroup_of_finite K)

private lemma nontrivial_of_faithfulSMul_field {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FaithfulSMul K V] : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact one_ne_zero (α := K) (eq_of_smul_eq_smul (α := V) fun _ ↦ Subsingleton.elim _ _)

/-- Over a separably closed field `K`, every bundled Azumaya `K`-algebra `A : AzumayaAlg.{u, u} K`
is `K`-algebra isomorphic to `Module.End K V` for some nonzero finite-dimensional `K`-vector space
`V : Type u`. -/
theorem AzumayaAlg.exists_algEquiv_moduleEnd_of_isSepClosed {K : Type u} [Field K] [IsSepClosed K]
    (A : _root_.AzumayaAlg.{u, u} K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : Nontrivial V), Nonempty (A ≃ₐ[K] Module.End K V) := by
  have h1 : _root_.AzumayaBrauerGroup.mk A = 1 :=
    (AzumayaBrauerGroup.subsingleton_of_isSepClosed K).elim _ _
  obtain ⟨V, _, _, _, _, _, ⟨e⟩⟩ :=
    AzumayaBrauerGroup.mk_eq_one_iff_exists_algEquiv_moduleEnd.mp h1
  exact ⟨V, inferInstance, inferInstance, inferInstance,
    nontrivial_of_faithfulSMul_field (K := K) (V := V), ⟨e⟩⟩

/-- Over a finite field `K`, every bundled Azumaya `K`-algebra `A : AzumayaAlg.{u, u} K` is
`K`-algebra isomorphic to `Module.End K V` for some nonzero finite-dimensional `K`-vector space
`V : Type u`. -/
theorem AzumayaAlg.exists_algEquiv_moduleEnd_of_finite {K : Type u} [Field K] [Finite K]
    (A : _root_.AzumayaAlg.{u, u} K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : Nontrivial V), Nonempty (A ≃ₐ[K] Module.End K V) := by
  have h1 : _root_.AzumayaBrauerGroup.mk A = 1 :=
    (AzumayaBrauerGroup.subsingleton_of_finite K).elim _ _
  obtain ⟨V, _, _, _, _, _, ⟨e⟩⟩ :=
    AzumayaBrauerGroup.mk_eq_one_iff_exists_algEquiv_moduleEnd.mp h1
  exact ⟨V, inferInstance, inferInstance, inferInstance,
    nontrivial_of_faithfulSMul_field (K := K) (V := V), ⟨e⟩⟩

/-- Over the finite field `ZMod 2`, the Azumaya Brauer group `AzumayaBrauerGroup (ZMod 2)` is
trivial (`Subsingleton`). -/
theorem AzumayaBrauerGroup.subsingleton_zmod_two :
    Subsingleton (_root_.AzumayaBrauerGroup (ZMod 2)) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  AzumayaBrauerGroup.subsingleton_of_finite (ZMod 2)

/-- Over `ℝ`, the Azumaya Brauer group `AzumayaBrauerGroup ℝ` is `Nontrivial`, since Hamilton's
real quaternions `AzumayaAlg.realQuaternion` represent a non-identity class. -/
theorem AzumayaBrauerGroup.nontrivial_real : Nontrivial (_root_.AzumayaBrauerGroup ℝ) :=
  ⟨⟨_root_.AzumayaBrauerGroup.mk _root_.AzumayaAlg.realQuaternion, 1,
    _root_.AzumayaBrauerGroup.mk_realQuaternion_ne_one⟩⟩

end FieldVanishing

end PaperLib
