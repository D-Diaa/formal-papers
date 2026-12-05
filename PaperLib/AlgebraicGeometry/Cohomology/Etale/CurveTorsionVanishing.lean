/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveFiniteAcyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveGmVanishing
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import TauCeti.RingTheory.Henselian.Etale

/-! # Generic-Stalk Acyclicity and Curve Cohomological Dimension `cd ≤ 2`
Generic-stalk acyclicity of `R^{q+1} j_* G` for `j : Spec K(U) ⟶ U`, generic-stalk counit
comparison `F_η̄ ≅ (j_* j^* F)_η̄`, and `H^q_ét(U, F) = 0` (`q ≥ 3`) for torsion étale sheaves on
smooth curves over an algebraically closed field `Ω` (SGA 4 IX). -/
public section
noncomputable section
open scoped TensorProduct Polynomial PaperLib.AlgebraicGeometry.Cohomology
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open Category (assoc id_comp comp_id)
open IsLocalRing (closedPoint maximalIdeal residue ResidueField)
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
private local instance (priority := high) instHasSheafifySmallEtaleAbTV (X : Scheme.{u}) :
  HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance

private local instance (priority := high) instHasExtSmallEtaleAbTV (X : Scheme.{u}) : @HasExt.{u}
  (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology Ab.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev cAp := @ConcreteCategory.comp_apply

private abbrev etMk := @Scheme.Etale.mk

private abbrev hMk := @MorphismProperty.Over.homMk

private abbrev oExt := @MorphismProperty.Over.Hom.ext

private abbrev omExt := @Over.OverMorphism.ext

private abbrev crH := @CommRingCat.ofHom

private lemma overW {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ X} {V : X.Etale} (φ : (Scheme.pointSmallEtale s).fiber.obj V) :
    φ.left ≫ V.hom = s := Over.w (φ : Over.mk s ⟶ (Scheme.Etale.forget X).obj V)

private def isLimitKernelForkOfPreserves {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (H : C ⥤ D) [H.PreservesZeroMorphisms]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (w : f ≫ g = 0)
    (cL : IsLimit (H.mapCone (KernelFork.ofι f w)))
    (h0 : H.map f ≫ H.map g = 0) : IsLimit (KernelFork.ofι (H.map f) h0) :=
  let toC {W : D} (i : W ⟶ H.obj Y) (hw : i ≫ H.map g = 0) : Cone (parallelPair g 0 ⋙ H) :=
    { pt := W
      π :=
        { app := fun j ↦ match j with | .zero => i | .one => (0 : W ⟶ H.obj Z)
          naturality := fun _ _ u ↦ by cases u <;> simp [hw, H.map_zero] } }
  KernelFork.IsLimit.ofι (H.map f) h0 (fun i hw ↦ cL.lift (toC i hw))
    (fun i hw ↦ cL.fac (toC i hw) WalkingParallelPair.zero)
    (fun i hw m hm ↦ cL.uniq (toC i hw) m fun j ↦ match j with
      | .zero => hm
      | .one => by
        change m ≫ H.map (f ≫ g) = 0; rw [w, H.map_zero, Limits.comp_zero])

private lemma mono_cokernelDesc_of_isLimit_kernel {D : Type*} [Category* D] [Abelian D]
    {A B C : D} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hker : IsLimit (KernelFork.ofι f w)) : Mono (cokernel.desc f g w) := by
  refine (Preadditive.mono_iff_cancel_zero _).mpr fun {Z} h1 hh1 ↦ ?_
  let p₁ := pullback.fst h1 (cokernel.π f); let p₂ := pullback.snd h1 (cokernel.π f)
  have hp₂0 : p₂ ≫ g = 0 := by
    rw [← cokernel.π_desc f g w, ← assoc, ← pullback.condition, assoc, hh1, Limits.comp_zero]
  have hp₁h1 : p₁ ≫ h1 = 0 := by
    have hu : hker.lift (KernelFork.ofι p₂ hp₂0) ≫ f = p₂ := hker.fac _ WalkingParallelPair.zero
    rw [pullback.condition]; change p₂ ≫ cokernel.π f = 0
    rw [← hu, assoc, cokernel.condition, Limits.comp_zero]
  exact (cancel_epi p₁).mp (hp₁h1.trans Limits.comp_zero.symm)

private lemma tensorMap_comp_apply_tv {R A B C S : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing S] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R S]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) (x : A ⊗[R] S) :
    Algebra.TensorProduct.map g (AlgHom.id R S) (Algebra.TensorProduct.map f (AlgHom.id R S) x) =
      Algebra.TensorProduct.map (g.comp f) (AlgHom.id R S) x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma strictHenselization_tensor_functionField_equiv (U : Scheme.{u}) [IsIntegral U]
    (U₀ : U.Opens) (hU₀ : IsAffineOpen U₀) (hηU₀ : genericPoint U ∈ U₀) :
    let j := genericPointHom U; let gPt := Scheme.GeometricPoint.ofPoint (genericPoint U)
    have hjpre : j ⁻¹ᵁ U₀ = ⊤ := TopologicalSpace.Opens.ext <| Set.eq_univ_iff_forall.mpr fun x ↦ by
      change j x ∈ U₀; rw [Subsingleton.elim x (closedPoint U.functionField)]
      exact (@Scheme.fromSpecStalk_closedPoint U (genericPoint U)).symm ▸ hηU₀
    have hXU₀ : IsAffineOpen (j ⁻¹ᵁ U₀) := hjpre.symm ▸ isAffineOpen_top (Spec U.functionField)
    let _ : Algebra Γ(U, U₀) Γ(Spec U.functionField, j ⁻¹ᵁ U₀) := (j.app U₀).hom.toAlgebra
    let y₀ : Spec (.of gPt.Ω) ⟶ (U₀ : Scheme.{u}) := IsOpenImmersion.lift U₀.ι gPt.hom (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
      exact Subsingleton.elim z (closedPoint gPt.Ω) ▸
        (Scheme.GeometricPoint.ofPoint_hom_apply (genericPoint U) _).symm ▸ hηU₀)
    let _ : Algebra Γ(U, U₀) gPt.Ω :=
      ((Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)).unop).hom.toAlgebra
    let A_sh := StrictHenselization.algebra Γ(U, U₀) gPt.Ω
    ∃ e : A_sh ⊗[Γ(U, U₀)] Γ(Spec U.functionField, j ⁻¹ᵁ U₀) ≃+* A_sh,
      (∀ a : A_sh, e (a ⊗ₜ[Γ(U, U₀)] 1) = a) ∧
      Spec.map (crH (((StrictHenselization.toTarget Γ(U, U₀) gPt.Ω).toRingHom.comp e.toRingHom).comp
        Algebra.TensorProduct.includeRight.toRingHom)) ≫ hXU₀.isoSpec.inv ≫ (j ⁻¹ᵁ U₀).ι =
      Spec.map (U.residue (genericPoint U) ≫
        crH (algebraMap (U.residueField (genericPoint U) : Type u) gPt.Ω)) := by
  let j := genericPointHom U; let gPt := Scheme.GeometricPoint.ofPoint (genericPoint U)
  have hjpre : j ⁻¹ᵁ U₀ = ⊤ := TopologicalSpace.Opens.ext <| Set.eq_univ_iff_forall.mpr fun x ↦ by
    change j x ∈ U₀; rw [Subsingleton.elim x (closedPoint U.functionField)]
    exact (@Scheme.fromSpecStalk_closedPoint U (genericPoint U)).symm ▸ hηU₀
  have hXU₀ : IsAffineOpen (j ⁻¹ᵁ U₀) := hjpre.symm ▸ isAffineOpen_top (Spec U.functionField)
  let R := Γ(U, U₀); let S := Γ(Spec U.functionField, j ⁻¹ᵁ U₀)
  let _ : Nonempty U₀ := ⟨⟨genericPoint U, hηU₀⟩⟩
  have _ : IsDomain R := IsIntegral.component_integral U₀
  let eSK : S ≃+* U.functionField := ((Spec U.functionField).presheaf.mapIso (eqToIso hjpre.symm).op
    ≪≫ Scheme.ΓSpecIso U.functionField).commRingCatIsoToRingEquiv
  let _ : Algebra R S := (j.app U₀).hom.toAlgebra
  let _ : Algebra R U.functionField := (U.germToFunctionField U₀).hom.toAlgebra
  have _ : IsFractionRing R U.functionField := functionField_isFractionRing_of_isAffineOpen U U₀ hU₀
  have htop : ∀ (V : (Spec U.functionField).Opens) (hV : IsAffineOpen V) (heq : V = ⊤),
      Spec.map ((Spec U.functionField).presheaf.map (eqToIso heq.symm).op.hom ≫
        (Scheme.ΓSpecIso U.functionField).hom) ≫ hV.fromSpec = 𝟙 (Spec U.functionField) := by
    rintro _ hV rfl
    have h1 : (Spec U.functionField).presheaf.map (eqToIso (rfl : (⊤ : (Spec U.functionField).Opens)
        = ⊤).symm).op.hom ≫ (Scheme.ΓSpecIso U.functionField).hom =
        (Scheme.ΓSpecIso U.functionField).hom := by
      change (Spec U.functionField).presheaf.map (𝟙 (op ⊤)) ≫ _ = _
      rw [CategoryTheory.Functor.map_id, id_comp]
    rw [h1, IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id]
  have heSK_alg (r : R) : eSK (algebraMap R S r) = algebraMap R U.functionField r := by
    have h2 : (j.app U₀) ≫ (Spec U.functionField).presheaf.map (eqToIso hjpre.symm).op.hom ≫
        (Scheme.ΓSpecIso U.functionField).hom = U.germToFunctionField U₀ := by
      have h5 := IsAffineOpen.SpecMap_appLE_fromSpec j hU₀ hXU₀ le_rfl
      have happ : j.appLE U₀ (j ⁻¹ᵁ U₀) le_rfl = j.app U₀ := by
        change j.app U₀ ≫ (Spec U.functionField).presheaf.map (𝟙 (op (j ⁻¹ᵁ U₀))) = j.app U₀
        rw [CategoryTheory.Functor.map_id, comp_id]
      rw [happ] at h5; apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
      rw [← cancel_mono hU₀.fromSpec, op_comp, Functor.map_comp, assoc]
      change Spec.map ((Spec U.functionField).presheaf.map (eqToIso hjpre.symm).op.hom ≫
        (Scheme.ΓSpecIso U.functionField).hom) ≫ Spec.map (j.app U₀) ≫ hU₀.fromSpec =
        Spec.map (U.germToFunctionField U₀) ≫ hU₀.fromSpec
      rw [h5, ← assoc, htop (j ⁻¹ᵁ U₀) hXU₀ hjpre, id_comp]
      rw [← U₀.fromSpecStalkOfMem_toSpecΓ (genericPoint U) hηU₀, assoc,
        hU₀.toSpecΓ_fromSpec, U₀.fromSpecStalkOfMem_ι]; rfl
    exact cH h2 r
  let eSK_alg : S ≃ₐ[R] U.functionField := { eSK with commutes' := heSK_alg }
  let y₀ : Spec (.of gPt.Ω) ⟶ (U₀ : Scheme.{u}) := IsOpenImmersion.lift U₀.ι gPt.hom (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact Subsingleton.elim z (closedPoint gPt.Ω) ▸
      (Scheme.GeometricPoint.ofPoint_hom_apply (genericPoint U) _).symm ▸ hηU₀)
  let _ : Algebra R gPt.Ω := ((Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)).unop).hom.toAlgebra
  let A_sh := StrictHenselization.algebra R gPt.Ω
  let resK : U.functionField ⟶ U.residueField (genericPoint U) := U.residue (genericPoint U)
  let resΩ : U.residueField (genericPoint U) ⟶ CommRingCat.of gPt.Ω :=
    crH (algebraMap (U.residueField (genericPoint U) : Type u) gPt.Ω)
  have hgK : algebraMap R gPt.Ω = (resΩ.hom.comp resK.hom).comp (U.germToFunctionField U₀).hom := by
    have hfac : Spec.map (U.germToFunctionField U₀ ≫ resK ≫ resΩ) = y₀ ≫ hU₀.isoSpec.hom := by
      rw [← cancel_mono hU₀.fromSpec, assoc, hU₀.isoSpec_hom, hU₀.toSpecΓ_fromSpec,
        IsOpenImmersion.lift_fac, Spec.map_comp, Spec.map_comp, assoc]
      have h1 : Spec.map (U.germToFunctionField U₀) ≫ hU₀.fromSpec = j := by
        rw [← U₀.fromSpecStalkOfMem_toSpecΓ (genericPoint U) hηU₀, assoc,
          hU₀.toSpecΓ_fromSpec, U₀.fromSpecStalkOfMem_ι]; rfl
      rw [assoc, h1]; rfl
    have hpre := Quiver.Hom.op_inj (Scheme.Spec.map_injective
      ((Scheme.Spec.map_preimage (y₀ ≫ hU₀.isoSpec.hom)).trans hfac.symm))
    exact RingHom.ext fun a ↦ cH hpre a
  have hunit_R (r : nonZeroDivisors R) : IsUnit (algebraMap R A_sh r.1) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← StrictHenselization.ker_toTarget_eq_maximalIdeal,
      RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    have hinj : Function.Injective (algebraMap R gPt.Ω) := by
      rw [hgK]; have hresK_inj : Function.Injective resK.hom :=
        RingHom.injective (R := (U.functionField : Type u)) resK.hom
      exact (RingHom.injective (R := (U.residueField (genericPoint U) : Type u)) resΩ.hom).comp
        (hresK_inj.comp (IsFractionRing.injective R (U.functionField : Type u)))
    exact (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero r.2)
  let liftK : U.functionField →ₐ[R] A_sh :=
    { IsLocalization.lift (M := nonZeroDivisors R) (S := U.functionField) hunit_R with
      commutes' := fun r ↦ IsLocalization.lift_eq (M := nonZeroDivisors R) hunit_R r }
  let liftM : A_sh ⊗[R] U.functionField →ₐ[R] A_sh :=
    Algebra.TensorProduct.lift (AlgHom.id R A_sh) liftK (fun _ _ ↦ mul_comm _ _)
  let e_fin : A_sh ⊗[R] S ≃+* A_sh :=
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : A_sh ≃ₐ[R] A_sh)
    eSK_alg).trans <| AlgEquiv.ofBijective liftM ⟨fun x y hxy ↦ by
      obtain ⟨⟨a₁, r₁⟩, h₁⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
        (TensorProduct.mk R U.functionField A_sh 1) (TensorProduct.comm R A_sh U.functionField x)
      obtain ⟨⟨a₂, r₂⟩, h₂⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
        (TensorProduct.mk R U.functionField A_sh 1) (TensorProduct.comm R A_sh U.functionField y)
      have hsm (r : R) (w : A_sh ⊗[R] U.functionField) :
          (TensorProduct.comm R A_sh U.functionField).symm
            (r • TensorProduct.comm R A_sh U.functionField w) =
          w * (algebraMap R A_sh r ⊗ₜ[R] 1) := by
        rw [map_smul, LinearEquiv.symm_apply_apply]
        induction w using TensorProduct.inductionOn with
        | tmul a k =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm a, ← Algebra.smul_def,
            TensorProduct.smul_tmul']
        | add _ _ ha hb => rw [smul_add, add_mul, ha, hb]
      have hx1 : x * (algebraMap R A_sh r₁.1 ⊗ₜ[R] 1) = a₁ ⊗ₜ[R] 1 := (hsm ..).symm.trans (cA _ h₁)
      have hy1 : y * (algebraMap R A_sh r₂.1 ⊗ₜ[R] 1) = a₂ ⊗ₜ[R] 1 := (hsm ..).symm.trans (cA _ h₂)
      have htmul1 (a : A_sh) : liftM (a ⊗ₜ[R] 1) = a :=
        (Algebra.TensorProduct.lift_tmul (AlgHom.id R A_sh) liftK (fun _ _ ↦
          mul_comm _ _) a 1).trans
          (by rw [AlgHom.id_apply, map_one, mul_one])
      have heq : a₁ * algebraMap R A_sh r₂.1 = a₂ * algebraMap R A_sh r₁.1 := by
        have hL := cA liftM (cA (· * (algebraMap R A_sh r₂.1 ⊗ₜ[R] 1)) hx1)
        have hR := cA liftM (cA (· * (algebraMap R A_sh r₁.1 ⊗ₜ[R] 1)) hy1)
        simp only [map_mul, htmul1] at hL hR; rw [← hL, ← hR, hxy]; ring
      have hu12 : IsUnit (algebraMap R A_sh (r₁.1 * r₂.1) ⊗ₜ[R] (1 : U.functionField)) := by
        have hu := (hunit_R r₁).mul (hunit_R r₂); rw [← map_mul] at hu
        exact hu.map (Algebra.TensorProduct.includeLeftRingHom : A_sh →+* A_sh ⊗[R] U.functionField)
      apply hu12.mul_right_cancel; have hmulT (a b : A_sh) : (a * b) ⊗ₜ[R] (1 : U.functionField) =
          (a ⊗ₜ[R] 1) * (b ⊗ₜ[R] 1) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [map_mul, hmulT, ← mul_assoc, hx1, ← hmulT, heq, hmulT,
        mul_comm (algebraMap R A_sh r₁.1 ⊗ₜ[R] 1), ← mul_assoc, hy1],
      fun a ↦ ⟨a ⊗ₜ[R] 1,
        (Algebra.TensorProduct.lift_tmul (AlgHom.id R A_sh) liftK (fun _ _ ↦
          mul_comm _ _) a 1).trans
          (by rw [AlgHom.id_apply, map_one, mul_one])⟩⟩).toRingEquiv
  refine ⟨e_fin, fun a ↦ by
    change liftM (a ⊗ₜ[R] eSK 1) = a; rw [map_one]
    exact (Algebra.TensorProduct.lift_tmul (AlgHom.id R A_sh) liftK (fun _ _ ↦ mul_comm _ _) a 1
      ).trans (by rw [AlgHom.id_apply, map_one, mul_one]), ?_⟩
  have htoT_liftK : (StrictHenselization.toTarget R gPt.Ω).toRingHom.comp liftK.toRingHom =
      resΩ.hom.comp resK.hom :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes]
      exact ((StrictHenselization.toTarget R gPt.Ω).commutes r).trans (cA (fun f : R →+* gPt.Ω ↦
        f r)
        hgK))
  have hcomp_S : (((StrictHenselization.toTarget R gPt.Ω).toRingHom.comp e_fin.toRingHom).comp
      Algebra.TensorProduct.includeRight.toRingHom) = (resΩ.hom.comp resK.hom).comp eSK.toRingHom :=
    RingHom.ext fun s ↦ by
      have he1 : e_fin (1 ⊗ₜ[R] s) = liftK (eSK s) :=
        (Algebra.TensorProduct.lift_tmul (AlgHom.id R A_sh) liftK (fun _ _ ↦ mul_comm _ _)
          (1 : A_sh) (eSK s)).trans (by rw [AlgHom.id_apply, one_mul])
      change StrictHenselization.toTarget R gPt.Ω (e_fin (1 ⊗ₜ[R] s)) = _
      rw [he1]; exact cA (fun f : U.functionField →+* gPt.Ω ↦ f (eSK s)) htoT_liftK
  dsimp only; rw [hcomp_S]; have h1 : crH ((resΩ.hom.comp resK.hom).comp eSK.toRingHom) =
      ((Spec U.functionField).presheaf.map (eqToIso hjpre.symm).op.hom ≫
        (Scheme.ΓSpecIso U.functionField).hom) ≫ (resK ≫ resΩ) :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  rw [h1, Spec.map_comp, assoc]; change Spec.map (resK ≫ resΩ) ≫ Spec.map _ ≫ hXU₀.fromSpec = _
  rw [htop (j ⁻¹ᵁ U₀) hXU₀ hjpre, comp_id]

/-- Pushforward along the generic point inclusion `j : Spec K(U) ⟶ U` preserves epimorphisms on
the geometric generic stalk. -/
theorem epi_genStalk_pushforward_genericPoint (U : Scheme.{u}) [IsIntegral U]
    {A B : Sheaf (Spec U.functionField).smallEtaleTopology AddCommGrpCat.{u}} (p : A ⟶ B) [Epi p] :
    Epi (((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom).sheafFiber
      (A := AddCommGrpCat.{u})).map
      (((genericPointHom U).smallEtalePushforward AddCommGrpCat.{u}).map p)) := by
  let j := genericPointHom U; let gPt := Scheme.GeometricPoint.ofPoint (genericPoint U)
  obtain ⟨U₀, hU₀, hηU₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (genericPoint U))
  have hjpre : j ⁻¹ᵁ U₀ = ⊤ := TopologicalSpace.Opens.ext <| Set.eq_univ_iff_forall.mpr fun x ↦ by
    change j x ∈ U₀; rw [Subsingleton.elim x (closedPoint U.functionField)]
    exact (@Scheme.fromSpecStalk_closedPoint U (genericPoint U)).symm ▸ hηU₀
  have hXU₀ : IsAffineOpen (j ⁻¹ᵁ U₀) := hjpre.symm ▸ isAffineOpen_top (Spec U.functionField)
  let y₀ : Spec (.of gPt.Ω) ⟶ (U₀ : Scheme.{u}) := IsOpenImmersion.lift U₀.ι gPt.hom (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact Subsingleton.elim z (closedPoint gPt.Ω) ▸
      (Scheme.GeometricPoint.ofPoint_hom_apply (genericPoint U) _).symm ▸ hηU₀)
  let _ : Algebra Γ(U, U₀) gPt.Ω :=
    ((Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)).unop).hom.toAlgebra
  have hy_alg : Spec.map (crH (algebraMap Γ(U, U₀) gPt.Ω)) ≫ hU₀.isoSpec.inv ≫ U₀.ι = gPt.hom := by
    change Scheme.Spec.map (Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)) ≫ hU₀.isoSpec.inv ≫
      U₀.ι = gPt.hom
    rw [Scheme.Spec.map_preimage, assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  rw [AddCommGrpCat.epi_iff_surjective]
  refine surjective_stalk_pushforward_of_strictHenselization_split j U₀ hU₀ hXU₀ gPt.hom
    ((Scheme.GeometricPoint.ofPoint_hom_apply (genericPoint U) _).symm ▸ hηU₀) hy_alg ?_ p
  obtain ⟨eAsh, -, -⟩ := strictHenselization_tensor_functionField_equiv U U₀ hU₀ hηU₀
  let A_sh := StrictHenselization.algebra Γ(U, U₀) gPt.Ω
  have _ : IsSepClosed (ResidueField A_sh) :=
    isSepClosed_residueField_strictHenselization Γ(U, U₀) gPt.Ω
  exact ⟨1, fun _ ↦ A_sh, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    ⟨eAsh.trans (RingEquiv.piUnique fun _ : Fin 1 ↦ A_sh).symm⟩⟩

/-- The generic stalk of `R^{q+1} j_* G` vanishes for every abelian étale sheaf `G` on `Spec K(U)`.
-/
theorem subsingleton_genStalk_higherDirectImage_genericPoint (U : Scheme.{u}) [IsIntegral U]
    (G : Sheaf (Spec U.functionField).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton (((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint
      (genericPoint U)).hom).sheafFiber (A := AddCommGrpCat.{u})).obj
      (((genericPointHom U).smallEtaleHigherDirectImage (q + 1)).obj G)) := by
  let j := genericPointHom U; let P := j.smallEtalePushforward Ab.{u}
  let Φ := Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom
  let H : EtSh (Spec U.functionField) ⥤ Ab.{u} := P ⋙ Φ.sheafFiber (A := Ab.{u})
  have _ : P.Additive := Functor.additive_of_preserves_binary_products P
  have _ : (Φ.sheafFiber (A := Ab.{u})).Additive := Functor.additive_of_preserves_binary_products _
  have _ : H.Additive := Functor.additive_of_preserves_binary_products H
  let I := injectiveResolution G; have hZ := isZero_homology_of_exact_postcomp H (fun p _ ↦
    epi_genStalk_pushforward_genericPoint U p) I.cocomplex q (I.cocomplex_exactAt_succ q)
  have hZ' : IsZero ((Φ.sheafFiber (A := Ab.{u})).obj ((j.smallEtaleHigherDirectImage (q + 1)).obj
      G)) := by
    rw [j.smallEtaleHigherDirectImage_def (q + 1)]
    exact hZ.of_iso <| (Φ.sheafFiber (A := Ab.{u})).mapIso (I.isoRightDerivedObj P (q + 1)) ≪≫
      ((Φ.sheafFiber (A := Ab.{u})).mapHomologicalComplexCompHomologyFunctorIso _ (q + 1)).symm.app
        ((P.mapHomologicalComplex _).obj I.cocomplex) ≪≫
      (HomologicalComplex.homologyFunctor Ab.{u} _ (q + 1)).mapIso
        ((Functor.mapHomologicalComplexCompIso (Iso.refl H) _).symm.app I.cocomplex)
  exact ⟨fun a b ↦ (cH (hZ'.eq_of_src (𝟙 _) 0) a).trans (cH (hZ'.eq_of_src (𝟙 _) 0) b).symm⟩

private lemma exists_algHom_of_etale_of_strictlyHenselian {R A : Type u} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] (hnt : Nontrivial (ResidueField R ⊗[R] A)) : Nonempty (A →ₐ[R] R) := by
  have _ : Algebra.Etale (ResidueField R) (ResidueField R ⊗[R] A) := inferInstance
  obtain ⟨I, _, Li, _, _, eProd, hLi⟩ := (Algebra.Etale.iff_exists_algEquiv_prod
    (ResidueField R) (ResidueField R ⊗[R] A)).mp inferInstance
  obtain ⟨i⟩ : Nonempty I := by
    by_contra hI; rw [not_nonempty_iff] at hI
    exact not_subsingleton (ResidueField R ⊗[R] A) eProd.injective.subsingleton
  have _ : Algebra.IsSeparable (ResidueField R) (Li i) := (hLi i).2
  let eLi : Li i ≃ₐ[ResidueField R] ResidueField R :=
    (AlgEquiv.ofBijective (Algebra.ofId (ResidueField R) (Li i))
      ⟨(algebraMap (ResidueField R) (Li i)).injective, fun z ↦
        Algebra.mem_bot.mp (IsSeparable.mem_bot_of_isSepClosed
          (Algebra.IsSeparable.isSeparable (ResidueField R) z))⟩).symm
  let ψ : A →ₐ[R] ResidueField R :=
    ((eLi.toAlgHom.comp ((Pi.evalAlgHom (ResidueField R) Li i).comp eProd.toAlgHom)).restrictScalars
      R).comp Algebra.TensorProduct.includeRight
  obtain ⟨sA, _⟩ := (TauCeti.HenselianLocalRing.comp_bijective (R := R) (S := A)).2 ψ; exact ⟨sA⟩

private lemma exists_nbhd_section_of_etale_tensor {R Ω S : Type u} [CommRing R] [Field Ω]
    [IsSepClosed Ω] [Algebra R Ω] [CommRing S] [Algebra R S]
    (B₀ : StrictHenselization.Neighbourhood R Ω)
    (eAsh : StrictHenselization.algebra R Ω ⊗[R] S ≃+* StrictHenselization.algebra R Ω)
    (D : Type u) [CommRing D] [Algebra (B₀.obj.left ⊗[R] S) D] [Algebra.Etale (B₀.obj.left ⊗[R] S)
      D]
    (pD : D →+* Ω)
    (hpD_comm :
      let A_sh := StrictHenselization.algebra R Ω
      let stage0 : B₀.obj.left ⊗[R] S →+* A_sh ⊗[R] S :=
        (Algebra.TensorProduct.map (StrictHenselization.stage R Ω B₀) (AlgHom.id R S)).toRingHom
      (StrictHenselization.toTarget R Ω).toRingHom.comp (eAsh.toRingHom.comp stage0) =
        pD.comp (algebraMap (B₀.obj.left ⊗[R] S) D)) :
    ∃ (B₁ : StrictHenselization.Neighbourhood R Ω) (φB : B₀ ⟶ B₁) (ψ₁ : D →+* B₁.obj.left ⊗[R] S),
      ψ₁.comp (algebraMap (B₀.obj.left ⊗[R] S) D) =
        (Algebra.TensorProduct.map φB.hom.left.hom (AlgHom.id R S)).toRingHom := by
  let A_sh := StrictHenselization.algebra R Ω
  have _ : IsSepClosed (ResidueField A_sh) := isSepClosed_residueField_strictHenselization R Ω
  let stage0 : B₀.obj.left ⊗[R] S →+* A_sh ⊗[R] S :=
    (Algebra.TensorProduct.map (StrictHenselization.stage R Ω B₀) (AlgHom.id R S)).toRingHom
  let _ : Algebra (B₀.obj.left ⊗[R] S) (A_sh ⊗[R] S) := stage0.toAlgebra
  let ρ : B₀.obj.left ⊗[R] S →+* A_sh := eAsh.toRingHom.comp stage0
  let _ : Algebra (B₀.obj.left ⊗[R] S) A_sh := ρ.toAlgebra; let D' := A_sh ⊗[B₀.obj.left ⊗[R] S] D
  have _ : Algebra.Etale A_sh D' := inferInstance; let _ : Algebra (B₀.obj.left ⊗[R] S) Ω :=
    ((StrictHenselization.toTarget R Ω).toRingHom.comp ρ).toAlgebra
  let toT_alg : A_sh →ₐ[B₀.obj.left ⊗[R] S] Ω :=
    { (StrictHenselization.toTarget R Ω).toRingHom with commutes' := fun _ ↦ rfl }
  let pD_alg : D →ₐ[B₀.obj.left ⊗[R] S] Ω :=
    { pD with commutes' := fun x ↦ (RingHom.congr_fun hpD_comm x).symm }
  let liftΩ : D' →ₐ[B₀.obj.left ⊗[R] S] Ω :=
    Algebra.TensorProduct.lift toT_alg pD_alg (fun _ _ ↦ mul_comm _ _)
  have hker_toT : ∀ a ∈ maximalIdeal A_sh, (StrictHenselization.toTarget R Ω).toRingHom a = 0 :=
    fun _ hx ↦ RingHom.mem_ker.mp ((StrictHenselization.ker_toTarget_eq_maximalIdeal R Ω).symm ▸ hx)
  let ιRes : ResidueField A_sh →+* Ω := Ideal.Quotient.lift (maximalIdeal A_sh)
    (StrictHenselization.toTarget R Ω).toRingHom hker_toT
  let _ : Algebra A_sh Ω := (StrictHenselization.toTarget R Ω).toRingHom.toAlgebra
  let liftΩ_A : D' →ₐ[A_sh] Ω := { liftΩ.toRingHom with
      commutes' := fun a ↦
        (Algebra.TensorProduct.lift_tmul toT_alg pD_alg (fun _ _ ↦ mul_comm _ _) a (1 : D)).trans
          (by rw [map_one, mul_one]; rfl) }
  let ιRes_A : ResidueField A_sh →ₐ[A_sh] Ω :=
    { ιRes with commutes' := fun a ↦ Ideal.Quotient.lift_mk (maximalIdeal A_sh) _ hker_toT }
  let liftRes : ResidueField A_sh ⊗[A_sh] D' →ₐ[A_sh] Ω :=
    Algebra.TensorProduct.lift ιRes_A liftΩ_A (fun _ _ ↦ mul_comm _ _)
  have _ : Nontrivial (ResidueField A_sh ⊗[A_sh] D') := liftRes.toRingHom.domain_nontrivial
  obtain ⟨sD'⟩ := exists_algHom_of_etale_of_strictlyHenselian (R := A_sh) (A := D') inferInstance
  let ψ_sh : D →ₐ[B₀.obj.left ⊗[R] S] A_sh ⊗[R] S :=
    { eAsh.symm.toRingHom.comp (sD'.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
      with
      commutes' := fun x ↦ by
        change eAsh.symm (sD' (1 ⊗ₜ[B₀.obj.left ⊗[R] S] algebraMap (B₀.obj.left ⊗[R] S) D x)) =
          stage0 x
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
        change eAsh.symm (sD' (algebraMap A_sh D' (ρ x))) = stage0 x
        rw [sD'.commutes]; exact eAsh.symm_apply_apply (stage0 x) }
  obtain ⟨d, fD, hfD_surj, hfD_fg⟩ := Algebra.FinitePresentation.out (R :=
    B₀.obj.left ⊗[R] S) (A := D)
  obtain ⟨K_fin, hK_fin⟩ := hfD_fg
  obtain ⟨B', φB', u', hu'⟩ := strictHenselization_exists_stage_tensor_family B₀
    (fun k : Fin d ↦ ψ_sh (fD (MvPolynomial.X k)))
  let st' : B'.obj.left ⊗[R] S →+* A_sh ⊗[R] S :=
    (Algebra.TensorProduct.map (StrictHenselization.stage R Ω B') (AlgHom.id R S)).toRingHom
  let b0' : B₀.obj.left ⊗[R] S →+* B'.obj.left ⊗[R] S :=
    (Algebra.TensorProduct.map φB'.hom.left.hom (AlgHom.id R S)).toRingHom
  have hst'_b0' (z : B₀.obj.left ⊗[R] S) : st' (b0' z) = stage0 z :=
    (tensorMap_comp_apply_tv ..).trans <| by
      change Algebra.TensorProduct.map ((StrictHenselization.stage R Ω B').comp
        φB'.hom.left.hom) (AlgHom.id R S) z = _
      rw [StrictHenselization.stage_naturality R Ω φB']; rfl
  have hK0 (p : MvPolynomial (Fin d) (B₀.obj.left ⊗[R] S)) (hp : p ∈ K_fin) :
      st' (MvPolynomial.eval₂ b0' u' p) = 0 := by
    rw [MvPolynomial.hom_eval₂]
    have h1 : st'.comp b0' = ψ_sh.toRingHom.comp (algebraMap (B₀.obj.left ⊗[R] S) D) :=
      RingHom.ext fun z ↦ (hst'_b0' z).trans (ψ_sh.commutes z).symm
    have hu'_eq : (fun k ↦ st' (u' k)) = fun k ↦ ψ_sh (fD (MvPolynomial.X k)) := funext hu'
    rw [h1, hu'_eq]
    have h2 : MvPolynomial.eval₂ (ψ_sh.toRingHom.comp (algebraMap (B₀.obj.left ⊗[R] S) D))
        (fun k ↦ ψ_sh (fD (MvPolynomial.X k))) p = ψ_sh (fD p) :=
      MvPolynomial.induction_on (motive := fun q ↦
          MvPolynomial.eval₂ (ψ_sh.toRingHom.comp (algebraMap (B₀.obj.left ⊗[R] S) D))
            (fun k ↦ ψ_sh (fD (MvPolynomial.X k))) q = ψ_sh (fD q)) p
        (fun a ↦ by
          rw [MvPolynomial.eval₂_C, RingHom.comp_apply]
          exact cA ψ_sh (fD.commutes a).symm)
        (fun _ _ h₁ h₂ ↦ by simp only [MvPolynomial.eval₂_add, map_add, h₁, h₂])
        (fun _ _ hq ↦ by simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hq])
    have hfp0 : fD p = 0 := RingHom.mem_ker.mp (hK_fin ▸ Ideal.subset_span (Finset.mem_coe.mpr hp))
    rw [h2, hfp0, map_zero]
  obtain ⟨B₁, φ', hφ'⟩ := strictHenselization_exists_stage_tensor_finset_eq_zero K_fin B'
    (fun p ↦ MvPolynomial.eval₂ b0' u' p) hK0
  let φB : B₀ ⟶ B₁ := φB' ≫ φ'; let tr : B'.obj.left ⊗[R] S →+* B₁.obj.left ⊗[R] S :=
    (Algebra.TensorProduct.map φ'.hom.left.hom (AlgHom.id R S)).toRingHom
  let b01 : B₀.obj.left ⊗[R] S →+* B₁.obj.left ⊗[R] S :=
    (Algebra.TensorProduct.map φB.hom.left.hom (AlgHom.id R S)).toRingHom
  let evM : MvPolynomial (Fin d) (B₀.obj.left ⊗[R] S) →+* B₁.obj.left ⊗[R] S :=
    MvPolynomial.eval₂Hom b01 (fun k ↦ tr (u' k))
  have hker : RingHom.ker fD.toRingHom ≤ RingHom.ker evM := by
    rw [← hK_fin, Ideal.span_le]; intro p hp; rw [SetLike.mem_coe, RingHom.mem_ker]
    have h0 : tr (MvPolynomial.eval₂ b0' u' p) = 0 := hφ' p (Finset.mem_coe.mp hp)
    have htr_ev : tr (MvPolynomial.eval₂ b0' u' p) = MvPolynomial.eval₂ b01 (fun k ↦ tr (u' k)) p :=
      MvPolynomial.induction_on (motive := fun q ↦ tr (MvPolynomial.eval₂ b0' u' q) =
          MvPolynomial.eval₂ b01 (fun k ↦ tr (u' k)) q) p
        (fun a ↦ by simp only [MvPolynomial.eval₂_C]; exact tensorMap_comp_apply_tv ..)
        (fun _ _ h₁ h₂ ↦ by simp only [MvPolynomial.eval₂_add, map_add, h₁, h₂])
        (fun _ _ hq ↦ by simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hq])
    exact htr_ev.symm.trans h0
  let eD := RingHom.quotientKerEquivOfSurjective hfD_surj
  let liftQ : (MvPolynomial (Fin d) (B₀.obj.left ⊗[R] S) ⧸ RingHom.ker fD.toRingHom) →+*
      B₁.obj.left ⊗[R] S := Ideal.Quotient.lift _ evM fun _ hp ↦ RingHom.mem_ker.mp (hker hp)
  let ψ₁ : D →+* B₁.obj.left ⊗[R] S := liftQ.comp eD.symm.toRingHom
  refine ⟨B₁, φB, ψ₁, RingHom.ext fun z ↦ ?_⟩
  have hC : eD.symm (algebraMap (B₀.obj.left ⊗[R] S) D z) = Ideal.Quotient.mk _ (MvPolynomial.C z)
    :=
    eD.injective ((RingEquiv.apply_symm_apply eD _).trans (fD.commutes z).symm)
  change liftQ (eD.symm (algebraMap (B₀.obj.left ⊗[R] S) D z)) = b01 z
  rw [hC]; exact MvPolynomial.eval₂_C ..

private lemma comap_counit_stalk_apply {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s_X : Spec (.of Ω) ⟶ X)
    [InitiallySmall.{u} (f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale s_X).fiber).Elements]
    (G : EtSh X) (W : Y.Etale)
    (φ : ((Scheme.pointSmallEtale s_X).comap f.smallEtaleBaseChange
      f.coverPreserving_smallEtaleBaseChange_etale).fiber.obj W)
    (s : G.obj.obj (op (f.smallEtaleBaseChange.obj W))) :
    let Ψ := Scheme.pointSmallEtale s_X
    let Ψc := Ψ.comap f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange_etale
    have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u} Y.smallEtaleTopology
        X.smallEtaleTopology).IsRightAdjoint := f.instIsRightAdjointSmallEtalePushforward Ab.{u}
    let eC : Ψc.sheafFiber (A := Ab.{u}) ≅ f.smallEtalePullback Ab.{u} ⋙ Ψ.sheafFiber :=
      Ψ.sheafFiberComapIso f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange_etale
        Ab.{u}
    let ε := (f.smallEtaleAdjunction Ab.{u}).counit.app G
    let ev := eC.hom.app ((f.smallEtalePushforward Ab.{u}).obj G) ≫ Ψ.sheafFiber.map ε
    ev (Ψc.toPresheafFiber W φ ((f.smallEtalePushforward Ab.{u}).obj G).obj s) =
      Ψ.toPresheafFiber (f.smallEtaleBaseChange.obj W) φ G.obj s := by
  let Ψ := Scheme.pointSmallEtale s_X
  let Ψc := Ψ.comap f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange_etale
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u} Y.smallEtaleTopology
      X.smallEtaleTopology).IsRightAdjoint := f.instIsRightAdjointSmallEtalePushforward Ab.{u}
  let eC : Ψc.sheafFiber (A := Ab.{u}) ≅ f.smallEtalePullback Ab.{u} ⋙ Ψ.sheafFiber :=
    Ψ.sheafFiberComapIso f.smallEtaleBaseChange f.coverPreserving_smallEtaleBaseChange_etale Ab.{u}
  let ε := (f.smallEtaleAdjunction Ab.{u}).counit.app G
  let ev := eC.hom.app ((f.smallEtalePushforward Ab.{u}).obj G) ≫ Ψ.sheafFiber.map ε
  have hconj : Ψc.skyscraperSheafAdjunction.homEquiv ((f.smallEtalePushforward Ab.{u}).obj G)
      (Ψ.sheafFiber.obj G) ev =
      (f.smallEtalePushforward Ab.{u}).map (Ψ.skyscraperSheafAdjunction.unit.app G) := by
    let adj_f := f.smallEtaleBaseChange.sheafAdjunctionContinuous Ab.{u} Y.smallEtaleTopology
      X.smallEtaleTopology
    let adj1 := adj_f.comp Ψ.skyscraperSheafAdjunction
    let adj2 := Ψc.skyscraperSheafAdjunction (A := Ab.{u})
    rw [Adjunction.homEquiv_unit]; dsimp only [ev]; rw [Functor.map_comp, ← assoc]
    have hu := unit_conjugateEquiv_symm adj1 adj2
      (Ψ.skyscraperSheafFunctorCompSheafPushforwardContinuous f.smallEtaleBaseChange
        f.coverPreserving_smallEtaleBaseChange_etale Ab.{u}).hom
      ((f.smallEtalePushforward Ab.{u}).obj G)
    have heC_eq : eC.hom = (conjugateEquiv adj1 adj2).symm
        (Ψ.skyscraperSheafFunctorCompSheafPushforwardContinuous f.smallEtaleBaseChange
          f.coverPreserving_smallEtaleBaseChange_etale Ab.{u}).hom := rfl
    rw [heC_eq]
    refine (cA (· ≫ Ψc.skyscraperSheafFunctor.map (Ψ.sheafFiber.map ε)) hu.symm).trans ?_
    have hunit : adj1.unit.app ((f.smallEtalePushforward Ab.{u}).obj G) =
        adj_f.unit.app ((f.smallEtalePushforward Ab.{u}).obj G) ≫
          (f.smallEtalePushforward Ab.{u}).map (Ψ.skyscraperSheafAdjunction.unit.app
              ((f.smallEtalePullback Ab.{u}).obj ((f.smallEtalePushforward Ab.{u}).obj G))) := by
      dsimp only [adj1]; rw [Adjunction.comp_unit]; rfl
    have hid : adj1.unit.app ((f.smallEtalePushforward Ab.{u}).obj G) ≫
        (Ψ.skyscraperSheafFunctorCompSheafPushforwardContinuous f.smallEtaleBaseChange
          f.coverPreserving_smallEtaleBaseChange_etale Ab.{u}).hom.app
            (Ψ.sheafFiber.obj ((f.smallEtalePullback Ab.{u}).obj
              ((f.smallEtalePushforward Ab.{u}).obj G))) =
        adj1.unit.app ((f.smallEtalePushforward Ab.{u}).obj G) := comp_id _
    have hε : ε = adj_f.counit.app G := by dsimp only [ε]; rw [f.smallEtaleAdjunction_def Ab.{u}]
    have htri : adj_f.unit.app ((f.smallEtalePushforward Ab.{u}).obj G) ≫
        (f.smallEtalePushforward Ab.{u}).map ε = 𝟙 _ := by
      rw [hε]; exact adj_f.right_triangle_components G
    exact (cA (· ≫ _) (hid.trans hunit)).trans <| (assoc ..).trans <|
      (cA (adj_f.unit.app _ ≫ ·) <| ((f.smallEtalePushforward Ab.{u}).map_comp _ _).symm.trans <|
        (cA (f.smallEtalePushforward Ab.{u}).map (Ψ.skyscraperSheafAdjunction.unit.naturality
          ε).symm
          ).trans ((f.smallEtalePushforward Ab.{u}).map_comp _ _)).trans <|
      (assoc ..).symm.trans <| (cA (· ≫ (f.smallEtalePushforward Ab.{u}).map
        (Ψ.skyscraperSheafAdjunction.unit.app G)) htri).trans (id_comp _)
  have h1 := cH (cA (fun ψ : (f.smallEtalePushforward Ab.{u}).obj G ⟶ _ ↦
      ψ.hom.app (op W) ≫ Pi.π (fun (_ : Ψc.fiber.obj W) ↦ Ψ.sheafFiber.obj G) φ) hconj) s
  have hL : (Ψc.skyscraperSheafAdjunction.homEquiv _ _ ev).hom.app (op W) ≫
      Pi.π (fun (_ : Ψc.fiber.obj W) ↦ Ψ.sheafFiber.obj G) φ =
      Ψc.toPresheafFiber W φ ((f.smallEtalePushforward Ab.{u}).obj G).obj ≫ ev := by
    have hh := Ψc.skyscraperSheafAdjunction_homEquiv_apply_hom ev
    change (Ψc.skyscraperSheafAdjunction.homEquiv _ _ ev).hom = _ at hh
    rw [hh]; exact Ψc.skyscraperPresheafHomEquiv_app_π ev W φ
  have hR : ((f.smallEtalePushforward Ab.{u}).map (Ψ.skyscraperSheafAdjunction.unit.app G)).hom.app
      (op W) ≫ Pi.π (fun (_ : Ψc.fiber.obj W) ↦ Ψ.sheafFiber.obj G) φ =
      Ψ.toPresheafFiber (f.smallEtaleBaseChange.obj W) φ G.obj := by
    change (Ψ.skyscraperSheafAdjunction.unit.app G).hom.app (op (f.smallEtaleBaseChange.obj W)) ≫
      Pi.π (fun (_ : Ψ.fiber.obj (f.smallEtaleBaseChange.obj W)) ↦ Ψ.sheafFiber.obj G) φ = _
    have hu : Ψ.skyscraperSheafAdjunction.unit.app G =
        Ψ.skyscraperSheafAdjunction.homEquiv G (Ψ.sheafFiber.obj G) (𝟙 _) := by
      simp [Adjunction.homEquiv_unit]
    have hh := Ψ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 (Ψ.sheafFiber.obj G))
    change (Ψ.skyscraperSheafAdjunction.homEquiv _ _ _).hom = _ at hh; rw [hu, hh]
    exact (Ψ.skyscraperPresheafHomEquiv_app_π (𝟙 (Ψ.sheafFiber.obj G))
      (f.smallEtaleBaseChange.obj W) φ).trans (comp_id _)
  exact (cH hL s).symm.trans (h1.trans (cH hR s))

private lemma genericPoint_etale_comm_aux (U : Scheme.{u}) [IsIntegral U]
    (U₀ : U.Opens) (hU₀ : IsAffineOpen U₀) (hXU₀ : IsAffineOpen (genericPointHom U ⁻¹ᵁ U₀))
    [Algebra Γ(U, U₀) (Scheme.GeometricPoint.ofPoint (genericPoint U)).Ω]
    (hy_alg : Spec.map (crH (algebraMap Γ(U, U₀) (Scheme.GeometricPoint.ofPoint
        (genericPoint U)).Ω)) ≫ hU₀.isoSpec.inv ≫ U₀.ι =
      (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom)
    (hsK_j : Spec.map (U.residue (genericPoint U) ≫ crH (algebraMap (U.residueField
        (genericPoint U) : Type u) (Scheme.GeometricPoint.ofPoint (genericPoint U)).Ω)) ≫
      genericPointHom U = (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom)
    (B₀ : StrictHenselization.Neighbourhood Γ(U, U₀)
      (Scheme.GeometricPoint.ofPoint (genericPoint U)).Ω)
    (eAsh :
      let j := genericPointHom U; let _ : Algebra Γ(U, U₀) Γ(Spec U.functionField, j ⁻¹ᵁ U₀) :=
        (j.app U₀).hom.toAlgebra
      StrictHenselization.algebra Γ(U, U₀) (Scheme.GeometricPoint.ofPoint (genericPoint U)).Ω ⊗[
        Γ(U, U₀)] Γ(Spec U.functionField, j ⁻¹ᵁ U₀) ≃+*
      StrictHenselization.algebra Γ(U, U₀) (Scheme.GeometricPoint.ofPoint (genericPoint U)).Ω)
    (heAshL :
      let j := genericPointHom U; let _ : Algebra Γ(U, U₀) Γ(Spec U.functionField, j ⁻¹ᵁ U₀) :=
        (j.app U₀).hom.toAlgebra
      ∀ a, eAsh (a ⊗ₜ[Γ(U, U₀)] 1) = a)
    (heAshR :
      let j := genericPointHom U; let gPt := Scheme.GeometricPoint.ofPoint (genericPoint U)
      let _ : Algebra Γ(U, U₀) Γ(Spec U.functionField, j ⁻¹ᵁ U₀) := (j.app U₀).hom.toAlgebra
      Spec.map (crH (((StrictHenselization.toTarget Γ(U, U₀) gPt.Ω).toRingHom.comp
        eAsh.toRingHom).comp Algebra.TensorProduct.includeRight.toRingHom)) ≫
        hXU₀.isoSpec.inv ≫ (j ⁻¹ᵁ U₀).ι =
      Spec.map (U.residue (genericPoint U) ≫
        crH (algebraMap (U.residueField (genericPoint U) : Type u) gPt.Ω)))
    (ptZ_B₀ : Spec (.of (Scheme.GeometricPoint.ofPoint (genericPoint U)).Ω) ⟶
      ((genericPointHom U).smallEtaleBaseChange.obj (strictHenselizationNbhdEtale U₀ hU₀ B₀)).left)
    (hptZ_pb : ptZ_B₀ ≫ (Comma.leftIso ((genericPointHom U).smallEtaleBaseChangeCompForgetIso.app
        (strictHenselizationNbhdEtale U₀ hU₀ B₀))).hom =
      pullback.lift (Spec.map (crH B₀.point.toRingHom))
        (Spec.map (U.residue (genericPoint U) ≫ crH (algebraMap (U.residueField
          (genericPoint U) : Type u) (Scheme.GeometricPoint.ofPoint (genericPoint U)).Ω))) (by
          change Spec.map (crH B₀.point.toRingHom) ≫ Spec.map (crH (algebraMap _ _)) ≫
            hU₀.isoSpec.inv ≫ U₀.ι = _
          rw [← Spec.map_comp_assoc, show crH (algebraMap _ _) ≫ crH B₀.point.toRingHom =
            crH (algebraMap _ _) from CommRingCat.hom_ext (RingHom.ext fun r ↦ B₀.point.commutes r),
            hy_alg]; exact hsK_j.symm)) :
    let j := genericPointHom U; let gPt := Scheme.GeometricPoint.ofPoint (genericPoint U)
    let _ : Algebra Γ(U, U₀) Γ(Spec U.functionField, j ⁻¹ᵁ U₀) := (j.app U₀).hom.toAlgebra
    let stage0 : B₀.obj.left ⊗[Γ(U, U₀)] Γ(Spec U.functionField, j ⁻¹ᵁ U₀) →+*
      StrictHenselization.algebra Γ(U, U₀) gPt.Ω ⊗[Γ(U, U₀)] Γ(Spec U.functionField, j ⁻¹ᵁ U₀) :=
      (Algebra.TensorProduct.map (StrictHenselization.stage Γ(U, U₀) gPt.Ω B₀)
        (AlgHom.id Γ(U, U₀) Γ(Spec U.functionField, j ⁻¹ᵁ U₀))).toRingHom
    Spec.map (crH ((StrictHenselization.toTarget Γ(U, U₀) gPt.Ω).toRingHom.comp
      (eAsh.toRingHom.comp stage0))) = ptZ_B₀ ≫
        (affineEtalePullbackSpecIso j U₀ hU₀ hXU₀ B₀).1.inv := by
  let j := genericPointHom U; let gPt := Scheme.GeometricPoint.ofPoint (genericPoint U)
  let R := Γ(U, U₀); let S := Γ(Spec U.functionField, j ⁻¹ᵁ U₀)
  let _ : Algebra R S := (j.app U₀).hom.toAlgebra
  let eZ₀ := (affineEtalePullbackSpecIso j U₀ hU₀ hXU₀ B₀).1
  let s_K := Spec.map (U.residue (genericPoint U) ≫
    crH (algebraMap (U.residueField (genericPoint U) : Type u) gPt.Ω))
  let stage0 : B₀.obj.left ⊗[R] S →+* StrictHenselization.algebra R gPt.Ω ⊗[R] S :=
    (Algebra.TensorProduct.map (StrictHenselization.stage R gPt.Ω B₀) (AlgHom.id R S)).toRingHom
  let ρ : B₀.obj.left ⊗[R] S →+* StrictHenselization.algebra R gPt.Ω := eAsh.toRingHom.comp stage0
  apply (cancel_mono eZ₀.hom).mp
  apply (cancel_mono (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app
    (strictHenselizationNbhdEtale U₀ hU₀ B₀))).hom).mp
  have hR : (ptZ_B₀ ≫ eZ₀.inv) ≫ eZ₀.hom ≫
      (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (strictHenselizationNbhdEtale U₀ hU₀
        B₀))).hom =
      pullback.lift (Spec.map (crH B₀.point.toRingHom)) s_K _ :=
    (assoc ..).trans <| (cA (ptZ_B₀ ≫ ·) <| (assoc ..).symm.trans <|
      (cA (· ≫ _) (Iso.inv_hom_id _)).trans (id_comp _)).trans hptZ_pb
  refine ((assoc ..).trans <| (pullback.hom_ext ?_ ?_).trans hR.symm).trans (assoc ..).symm
  · refine (assoc ..).trans <| (cA (_ ≫
    ·) (affineEtalePullbackSpecIso j U₀ hU₀ hXU₀ B₀).2.1).trans <|
      (Spec.map_comp ..).symm.trans <| (cA Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦
        ?_))).trans
      (pullback.lift_fst ..).symm
    change StrictHenselization.toTarget R gPt.Ω (eAsh (StrictHenselization.stage R gPt.Ω B₀ a
      ⊗ₜ[R] (1 : S))) = B₀.point a
    rw [heAshL, StrictHenselization.toTarget_stage_apply]
  · have hR_eq : Spec.map (crH (((StrictHenselization.toTarget R gPt.Ω).toRingHom.comp ρ).comp
        Algebra.TensorProduct.includeRight.toRingHom)) =
        Spec.map (crH (((StrictHenselization.toTarget R gPt.Ω).toRingHom.comp eAsh.toRingHom).comp
          Algebra.TensorProduct.includeRight.toRingHom)) :=
      cA Spec.map (CommRingCat.hom_ext (RingHom.ext fun s ↦ by
        change StrictHenselization.toTarget R gPt.Ω
          (eAsh ((StrictHenselization.stage R gPt.Ω B₀ 1) ⊗ₜ[R] s)) =
          StrictHenselization.toTarget R gPt.Ω
            (eAsh ((1 : StrictHenselization.algebra R gPt.Ω) ⊗ₜ[R] s))
        rw [map_one]))
    refine (assoc ..).trans <| (cA (_ ≫
      ·) (affineEtalePullbackSpecIso j U₀ hU₀ hXU₀ B₀).2.2).trans <|
      (assoc ..).symm.trans <| (cA (· ≫ hXU₀.isoSpec.inv ≫ (j ⁻¹ᵁ U₀).ι) <|
      (Spec.map_comp ..).symm.trans hR_eq).trans <| heAshR.trans (pullback.lift_snd ..).symm

/-- The adjunction unit `F ⟶ j_* j^* F` induces an isomorphism on the geometric generic stalk. -/
theorem isIso_genStalk_unit_genericPoint (U : Scheme.{u}) [IsIntegral U]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom).sheafFiber
      (A := AddCommGrpCat.{u})).map
      (((genericPointHom U).smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F)) := by
  classical
  let j := genericPointHom U; let gPt := Scheme.GeometricPoint.ofPoint (genericPoint U)
  let resK : U.functionField ⟶ U.residueField (genericPoint U) := U.residue (genericPoint U)
  let resΩ : U.residueField (genericPoint U) ⟶ CommRingCat.of gPt.Ω :=
    crH (algebraMap (U.residueField (genericPoint U) : Type u) gPt.Ω)
  let s_K : Spec (.of gPt.Ω) ⟶ Spec U.functionField := Spec.map (resK ≫ resΩ)
  have hsK_j : s_K ≫ j = gPt.hom := by
    change Spec.map (resK ≫ resΩ) ≫ U.fromSpecStalk (genericPoint U) = _
    rw [Spec.map_comp, assoc]; rfl
  let Φ := Scheme.pointSmallEtale (s_K ≫ j); let Ψ := Scheme.pointSmallEtale s_K
  let pIso : j.smallEtaleBaseChange ⋙ Ψ.fiber ≅ Φ.fiber :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j.smallEtaleBaseChangeCompForgetIso _
      ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Scheme.Etale.forget U)
        (Functor.corepresentableByEquiv ((Over.mapPullbackAdj j).corepresentableBy
          (Over.mk s_K))).symm
  have _ : InitiallySmall.{u} (j.smallEtaleBaseChange ⋙ Ψ.fiber).Elements :=
    let eqv : Φ.fiber.Elements ≌ (j.smallEtaleBaseChange ⋙ Ψ.fiber).Elements :=
      { functor := NatTrans.mapElements pIso.inv, inverse := NatTrans.mapElements pIso.hom
        unitIso := NatIso.ofComponents (fun a ↦ Functor.Elements.isoMk (.refl a.1) (by simp))
        counitIso := NatIso.ofComponents (fun b ↦ Functor.Elements.isoMk (.refl b.1) (by simp)) }
    have _ : eqv.functor.IsLeftAdjoint := eqv.toAdjunction.isLeftAdjoint
    initiallySmall_of_initial_of_initiallySmall eqv.functor
  let Ψc := Ψ.comap j.smallEtaleBaseChange j.coverPreserving_smallEtaleBaseChange_etale
  let G := (j.smallEtalePullback Ab.{u}).obj F
  let η : F ⟶ (j.smallEtalePushforward Ab.{u}).obj G := (j.smallEtaleAdjunction Ab.{u}).unit.app F
  let ε : (j.smallEtalePullback Ab.{u}).obj ((j.smallEtalePushforward Ab.{u}).obj G) ⟶ G :=
    (j.smallEtaleAdjunction Ab.{u}).counit.app G
  let eSt := j.smallEtalePullbackStalkIso s_K Ab.{u}
  have _ : (j.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u} U.smallEtaleTopology
      (Spec U.functionField).smallEtaleTopology).IsRightAdjoint :=
    j.instIsRightAdjointSmallEtalePushforward Ab.{u}
  let eC : Ψc.sheafFiber (A := Ab.{u}) ≅ j.smallEtalePullback Ab.{u} ⋙ Ψ.sheafFiber :=
    Ψ.sheafFiberComapIso j.smallEtaleBaseChange j.coverPreserving_smallEtaleBaseChange_etale Ab.{u}
  let eΦc : Ψc.sheafFiber (A := Ab.{u}) ≅ Φ.sheafFiber (A := Ab.{u}) := eC ≪≫ eSt
  let ev : Ψc.sheafFiber.obj ((j.smallEtalePushforward Ab.{u}).obj G) ⟶ Ψ.sheafFiber.obj G :=
    eC.hom.app ((j.smallEtalePushforward Ab.{u}).obj G) ≫ Ψ.sheafFiber.map ε
  have hev_comp : Ψc.sheafFiber.map η ≫ ev = eC.hom.app F := by
    dsimp only [ev]; rw [← assoc, eC.hom.naturality η, assoc]
    change eC.hom.app F ≫ Ψ.sheafFiber.map ((j.smallEtalePullback Ab.{u}).map η) ≫
      Ψ.sheafFiber.map ε = eC.hom.app F
    rw [← Ψ.sheafFiber.map_comp, (j.smallEtaleAdjunction Ab.{u}).left_triangle_components F,
      Ψ.sheafFiber.map_id]; exact comp_id _
  have hev_app (W : U.Etale) (φ : Ψc.fiber.obj W) (s : G.obj.obj (op (j.smallEtaleBaseChange.obj
    W))) :
      ev (Ψc.toPresheafFiber W φ ((j.smallEtalePushforward Ab.{u}).obj G).obj s) =
        Ψ.toPresheafFiber (j.smallEtaleBaseChange.obj W) φ G.obj s :=
    comap_counit_stalk_apply j s_K G W φ s
  have hev_inj : Function.Injective ev.hom := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨W, φ, s, rfl⟩ := Ψc.toPresheafFiber_jointly_surjective (P := _) x
    have hxs : Ψ.toPresheafFiber (j.smallEtaleBaseChange.obj W) φ G.obj s =
        Ψ.toPresheafFiber (j.smallEtaleBaseChange.obj W) φ G.obj 0 := by
      rw [← hev_app W φ s, map_zero]; exact hx
    obtain ⟨T, a, ψ, ha_φ, ha0⟩ := (Ψ.toPresheafFiber_eq_iff' _ φ s 0).mp hxs
    rw [map_zero] at ha0; obtain ⟨U₀, hU₀, hηU₀, -⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (genericPoint U))
    have hjpre : j ⁻¹ᵁ U₀ = ⊤ := TopologicalSpace.Opens.ext <| Set.eq_univ_iff_forall.mpr fun z ↦ by
      change j z ∈ U₀; rw [Subsingleton.elim z (closedPoint U.functionField)]
      exact (@Scheme.fromSpecStalk_closedPoint U (genericPoint U)).symm ▸ hηU₀
    have hXU₀ : IsAffineOpen (j ⁻¹ᵁ U₀) := hjpre.symm ▸ isAffineOpen_top (Spec U.functionField)
    let R := Γ(U, U₀); let S := Γ(Spec U.functionField, j ⁻¹ᵁ U₀)
    let _ : Algebra R S := (j.app U₀).hom.toAlgebra
    let y₀ : Spec (.of gPt.Ω) ⟶ (U₀ : Scheme.{u}) := IsOpenImmersion.lift U₀.ι gPt.hom (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
      exact Subsingleton.elim z (closedPoint gPt.Ω) ▸
        (Scheme.GeometricPoint.ofPoint_hom_apply (genericPoint U) _).symm ▸ hηU₀)
    let _ : Algebra R gPt.Ω := ((Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)).unop).hom.toAlgebra
    have hy_alg : Spec.map (crH (algebraMap R gPt.Ω)) ≫ hU₀.isoSpec.inv ≫ U₀.ι = gPt.hom := by
      change Scheme.Spec.map (Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)) ≫ hU₀.isoSpec.inv ≫
        U₀.ι = gPt.hom
      rw [Scheme.Spec.map_preimage, assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
    let pW : (j.smallEtaleBaseChange.obj W).left ⟶ W.left :=
      (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫ pullback.fst W.hom j
    let φW : Spec (.of gPt.Ω) ⟶ W.left := φ.left ≫ pW; have hφW_w : φW ≫ W.hom = gPt.hom := by
      have hpr : (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫
          pullback.snd W.hom j = (j.smallEtaleBaseChange.obj W).hom :=
        Over.w (j.smallEtaleBaseChangeCompForgetIso.app W).hom
      exact (assoc ..).trans <| (cA (φ.left ≫ ·) <| (assoc ..).trans <|
        (cA (_ ≫ ·) pullback.condition).trans <| (assoc ..).symm.trans <|
        cA (· ≫ j) hpr).trans <| (assoc ..).symm.trans <|
        (cA (· ≫ j) (overW (s := s_K) φ)).trans hsK_j
    let w : W.left := φW (closedPoint gPt.Ω); have hwU₀ : W.hom w ∈ U₀ := by
      have h1 : W.hom w = gPt.hom (closedPoint gPt.Ω) :=
        (Scheme.Hom.comp_apply φW W.hom _).symm.trans
          (cA (fun k : Spec (.of gPt.Ω) ⟶ U ↦ k (closedPoint gPt.Ω)) hφW_w)
      rw [h1]; exact (Scheme.GeometricPoint.ofPoint_hom_apply (genericPoint U) _).symm ▸ hηU₀
    obtain ⟨W₀, hW₀, hwW₀, hW₀U₀⟩ :=
      exists_isAffineOpen_mem_and_subset (show w ∈ W.hom ⁻¹ᵁ U₀ from hwU₀)
    let A₀ := Γ(W.left, W₀)
    let φ₀ : CommRingCat.of R ⟶ CommRingCat.of A₀ := W.hom.appLE U₀ W₀ hW₀U₀
    let _ : Algebra R A₀ := φ₀.hom.toAlgebra; let f₀ := W.hom.resLE U₀ W₀ hW₀U₀
    have hW₀_spec : hW₀.isoSpec.inv ≫ f₀ ≫ hU₀.isoSpec.hom = Spec.map φ₀ := by
      rw [← cancel_mono hU₀.fromSpec, assoc, assoc, hU₀.isoSpec_hom, hU₀.toSpecΓ_fromSpec,
        IsAffineOpen.SpecMap_appLE_fromSpec W.hom hU₀ hW₀ hW₀U₀, IsAffineOpen.fromSpec, assoc]
      exact cA (hW₀.isoSpec.inv ≫ ·) (W.hom.resLE_comp_ι hW₀U₀)
    have _ : Etale f₀ := by
      have _ : Etale W.hom := W.prop; have hEtW : Etale (W₀.ι ≫ W.hom) := inferInstance
      rw [← W.hom.resLE_comp_ι hW₀U₀] at hEtW; exact Etale.of_comp _ U₀.ι
    have _ : Etale (Spec.map φ₀) := by rw [← hW₀_spec]; infer_instance
    have _ : Algebra.Etale R A₀ :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance)
    let φ_W₀ : Spec (.of gPt.Ω) ⟶ (W₀ : Scheme.{u}) := IsOpenImmersion.lift W₀.ι φW (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
      exact Subsingleton.elim z (closedPoint gPt.Ω) ▸ hwW₀)
    let ptR : CommRingCat.of A₀ ⟶ CommRingCat.of gPt.Ω :=
      (Scheme.Spec.preimage (φ_W₀ ≫ hW₀.isoSpec.hom)).unop
    have hptR : Spec.map ptR = φ_W₀ ≫ hW₀.isoSpec.hom := Scheme.Spec.map_preimage _
    have hpt_comm : φ₀ ≫ ptR = crH (algebraMap R gPt.Ω) := by
      apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective; rw [op_comp, Functor.map_comp]
      change Spec.map ptR ≫ Spec.map φ₀ = Spec.map (crH (algebraMap R gPt.Ω))
      rw [hptR, ← hW₀_spec, assoc, Iso.hom_inv_id_assoc]
      apply (cancel_mono (hU₀.isoSpec.inv ≫ U₀.ι)).mp
      rw [assoc, assoc, Iso.hom_inv_id_assoc, W.hom.resLE_comp_ι hW₀U₀, ← assoc,
        IsOpenImmersion.lift_fac, hφW_w, hy_alg]
    let B₀ : StrictHenselization.Neighbourhood R gPt.Ω :=
      StrictHenselization.Neighbourhood.mk' A₀ { ptR.hom with commutes' := fun r ↦ cH hpt_comm r }
    let W_of (B : StrictHenselization.Neighbourhood R gPt.Ω) : U.Etale :=
      strictHenselizationNbhdEtale U₀ hU₀ B
    let mapW {B₁ B₂ : StrictHenselization.Neighbourhood R gPt.Ω} (φB : B₁ ⟶ B₂) :
        W_of B₂ ⟶ W_of B₁ := hMk (Spec.map (crH φB.hom.left.hom.toRingHom)) <| by
      change Spec.map (crH φB.hom.left.hom.toRingHom) ≫ Spec.map (crH (algebraMap R B₁.obj.left)) ≫
        hU₀.isoSpec.inv ≫ U₀.ι = Spec.map (crH (algebraMap R B₂.obj.left)) ≫ hU₀.isoSpec.inv ≫ U₀.ι
      rw [← Spec.map_comp_assoc]; congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun r ↦ φB.hom.left.hom.commutes r)
    let ιB₀ : W_of B₀ ⟶ W := hMk (hW₀.isoSpec.inv ≫ W₀.ι) <| by
      change (hW₀.isoSpec.inv ≫ W₀.ι) ≫ W.hom = Spec.map φ₀ ≫ hU₀.isoSpec.inv ≫ U₀.ι
      rw [assoc, ← W.hom.resLE_comp_ι hW₀U₀, ← assoc, ← hW₀_spec, assoc, assoc, assoc,
        Iso.hom_inv_id_assoc]
    let Z_of (B : StrictHenselization.Neighbourhood R gPt.Ω) := j.smallEtaleBaseChange.obj (W_of B)
    let eZ_of (B : StrictHenselization.Neighbourhood R gPt.Ω) :=
      (affineEtalePullbackSpecIso j U₀ hU₀ hXU₀ B).1
    have heZ_nat {B₁ B₂ : StrictHenselization.Neighbourhood R gPt.Ω} (φB : B₁ ⟶ B₂) :
        (eZ_of B₂).hom ≫ (j.smallEtaleBaseChange.map (mapW φB)).left =
        Spec.map (crH (Algebra.TensorProduct.map φB.hom.left.hom (AlgHom.id R S)).toRingHom) ≫
          (eZ_of B₁).hom := affineEtalePullbackSpecIso_naturality j U₀ hU₀ hXU₀ φB
    let ptZ (B : StrictHenselization.Neighbourhood R gPt.Ω) : Ψc.fiber.obj (W_of B) :=
      Over.homMk (pullback.lift (Spec.map (crH B.point.toRingHom)) s_K (by
        change Spec.map (crH B.point.toRingHom) ≫ Spec.map (crH (algebraMap R B.obj.left)) ≫
          hU₀.isoSpec.inv ≫ U₀.ι = s_K ≫ j
        rw [← Spec.map_comp_assoc, show crH (algebraMap R B.obj.left) ≫ crH B.point.toRingHom =
          crH (algebraMap R gPt.Ω) from CommRingCat.hom_ext (RingHom.ext fun r ↦
            B.point.commutes r),
          hy_alg, hsK_j]) ≫ (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (W_of B))).inv)
        (by
          have hpr : (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (W_of B))).inv ≫
              (Z_of B).hom = pullback.snd (W_of B).hom j :=
            (cancel_epi (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (W_of B))).hom).mp
              <|
              (assoc ..).symm.trans <| (cA (· ≫ (Z_of B).hom) (Iso.hom_inv_id _)).trans <|
              (id_comp _).trans (Over.w (j.smallEtaleBaseChangeCompForgetIso.app (W_of B)).hom).symm
          exact (assoc ..).trans <| (cA (_ ≫ ·) hpr).trans (pullback.lift_snd ..))
    have hptZ_nat {B₁ B₂ : StrictHenselization.Neighbourhood R gPt.Ω} (φB : B₁ ⟶ B₂) :
        Ψc.fiber.map (mapW φB) (ptZ B₂) = ptZ B₁ := omExt <| by
      apply (cancel_mono (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (W_of B₁))).hom).mp
      have hL : (ptZ B₂).left ≫ (j.smallEtaleBaseChange.map (mapW φB)).left ≫
            (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (W_of B₁))).hom =
          pullback.lift (Spec.map (crH B₂.point.toRingHom)) s_K _ ≫
            ((Over.pullback j).map ((Scheme.Etale.forget U).map (mapW φB))).left :=
        (assoc ..).trans <| cA (_ ≫ ·) <|
          (cA (_ ≫ ·) (cA (·.left) (j.smallEtaleBaseChangeCompForgetIso.hom.naturality (mapW φB)))
            ).trans <| (assoc ..).symm.trans <| (cA (· ≫ _) (Iso.inv_hom_id _)).trans (id_comp _)
      have hR : (ptZ B₁).left ≫ (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app
          (W_of B₁))).hom = pullback.lift (Spec.map (crH B₁.point.toRingHom)) s_K _ :=
        (assoc ..).trans <| (cA (_ ≫ ·) (Iso.inv_hom_id _)).trans (comp_id _)
      refine (assoc ..).trans (hL.trans <| (pullback.hom_ext ?_ ?_).trans hR.symm)
      · exact (assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst ..)).trans <|
          (assoc ..).symm.trans <| (cA (· ≫ (mapW φB).left) (pullback.lift_fst ..)).trans <|
          ((Spec.map_comp ..).symm.trans <| cA Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦
            StrictHenselization.Neighbourhood.point_hom_apply φB a))).trans (pullback.lift_fst
              ..).symm
      · exact (assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans <|
          (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm
    have hptZ₀_ι : Ψc.fiber.map ιB₀ (ptZ B₀) = φ := omExt <| by
      apply (cancel_mono (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W)).hom).mp
      have hL : (ptZ B₀).left ≫ (j.smallEtaleBaseChange.map ιB₀).left ≫
            (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W)).hom =
          pullback.lift (Spec.map (crH B₀.point.toRingHom)) s_K _ ≫
            ((Over.pullback j).map ((Scheme.Etale.forget U).map ιB₀)).left :=
        (assoc ..).trans <| cA (_ ≫ ·) <|
          (cA (_ ≫ ·) (cA (·.left) (j.smallEtaleBaseChangeCompForgetIso.hom.naturality ιB₀))
            ).trans <| (assoc ..).symm.trans <| (cA (· ≫ _) (Iso.inv_hom_id _)).trans (id_comp _)
      refine (assoc ..).trans (hL.trans (pullback.hom_ext ?_ ?_))
      · have hB₀_pt : crH B₀.point.toRingHom = ptR := CommRingCat.hom_ext (RingHom.ext fun a ↦ by
          change B₀.point a = ptR.hom a; simp only [B₀, StrictHenselization.Neighbourhood.point_mk']
          rfl)
        have hW₀_eq : Spec.map (crH B₀.point.toRingHom) ≫ ιB₀.left =
            φ.left ≫ (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫
              pullback.fst W.hom j := by
          rw [hB₀_pt]; change Spec.map ptR ≫ hW₀.isoSpec.inv ≫ W₀.ι = φ.left ≫ pW
          rw [hptR, assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
        exact (assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst ..)).trans <|
          (assoc ..).symm.trans <| (cA (· ≫ ιB₀.left) (pullback.lift_fst ..)).trans <|
          hW₀_eq.trans (assoc ..).symm
      · have hpr : (Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫
            pullback.snd W.hom j = (j.smallEtaleBaseChange.obj W).hom :=
          Over.w (j.smallEtaleBaseChangeCompForgetIso.app W).hom
        exact (assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans <|
          (pullback.lift_snd ..).trans <|
          (overW (s := s_K) φ).symm.trans <| (cA (φ.left ≫ ·) hpr.symm).trans (assoc ..).symm
    let Z₀ := Z_of B₀; let eZ₀ := eZ_of B₀
    have _ : Etale (j.smallEtaleBaseChange.map ιB₀).left :=
      have _ : Etale ((j.smallEtaleBaseChange.map ιB₀).left ≫ (j.smallEtaleBaseChange.obj W).hom) :=
        (Over.w (j.smallEtaleBaseChange.map ιB₀).hom).symm ▸ Z₀.prop
      Etale.of_comp (j.smallEtaleBaseChange.map ιB₀).left (j.smallEtaleBaseChange.obj W).hom
    have _ : Etale a.left :=
      have _ : Etale (a.left ≫ (j.smallEtaleBaseChange.obj W).hom) := (Over.w a.hom).symm ▸ T.prop
      Etale.of_comp a.left (j.smallEtaleBaseChange.obj W).hom
    have _ : Etale T.hom := T.prop; have _ : Etale Z₀.hom := Z₀.prop
    let T' : (Spec U.functionField).Etale :=
      etMk (pullback.fst a.left (j.smallEtaleBaseChange.map ιB₀).left ≫ T.hom)
    let pT : T' ⟶ T := hMk (pullback.fst a.left (j.smallEtaleBaseChange.map ιB₀).left) rfl
    let pZ : T' ⟶ Z₀ := hMk (pullback.snd a.left (j.smallEtaleBaseChange.map ιB₀).left) <|
      (cA (pullback.snd _ _ ≫ ·) (Over.w (j.smallEtaleBaseChange.map ιB₀).hom).symm).trans <|
        (assoc ..).symm.trans <| (cA (· ≫ (j.smallEtaleBaseChange.obj W).hom)
          pullback.condition.symm).trans <| (assoc ..).trans <|
            cA (pullback.fst _ _ ≫ ·) (Over.w a.hom)
    have hψ_ptZ₀ : ψ.left ≫ a.left = (ptZ B₀).left ≫ (j.smallEtaleBaseChange.map ιB₀).left :=
      (cA (·.left) ha_φ).trans (cA (·.left) hptZ₀_ι).symm
    let ψ' : Spec (.of gPt.Ω) ⟶ T'.left := pullback.lift ψ.left (ptZ B₀).left hψ_ptZ₀
    obtain ⟨U', hU', hψ'U', -⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (ψ' (closedPoint gPt.Ω)))
    let D := Γ(T'.left, U'); let hD : (U' : Scheme.{u}) ⟶ Z₀.left := U'.ι ≫ pZ.left
    let φD : CommRingCat.of (A₀ ⊗[R] S) ⟶ CommRingCat.of D :=
      (Scheme.Spec.preimage (hU'.isoSpec.inv ≫ hD ≫ eZ₀.inv)).unop
    have hSpecD : Spec.map φD = hU'.isoSpec.inv ≫ hD ≫ eZ₀.inv := Scheme.Spec.map_preimage _
    let _ : Algebra (A₀ ⊗[R] S) D := φD.hom.toAlgebra; have _ : Etale pZ.left :=
      have _ : Etale (pZ.left ≫ Z₀.hom) := (Over.w pZ.hom).symm ▸ T'.prop
      Etale.of_comp pZ.left Z₀.hom
    have hEt_hD : Etale hD := inferInstance; have hEt_e : Etale eZ₀.inv := inferInstance
    have hEt_i : Etale hU'.isoSpec.inv := inferInstance; have _ : Etale (Spec.map φD) := by
      rw [hSpecD]
      exact MorphismProperty.comp_mem _ _ _ hEt_i (MorphismProperty.comp_mem _ _ _ hEt_hD hEt_e)
    have _ : Algebra.Etale (A₀ ⊗[R] S) D :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance)
    let ψ_U' : Spec (.of gPt.Ω) ⟶ (U' : Scheme.{u}) := IsOpenImmersion.lift U'.ι ψ' (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
      exact Subsingleton.elim z (closedPoint gPt.Ω) ▸ hψ'U')
    let pD_hom : CommRingCat.of D ⟶ CommRingCat.of gPt.Ω :=
      (Scheme.Spec.preimage (ψ_U' ≫ hU'.isoSpec.hom)).unop
    have hpD_spec : Spec.map pD_hom = ψ_U' ≫ hU'.isoSpec.hom := Scheme.Spec.map_preimage _
    obtain ⟨eAsh, heAshL, heAshR⟩ := strictHenselization_tensor_functionField_equiv U U₀ hU₀ hηU₀
    let A_sh := StrictHenselization.algebra R gPt.Ω; let stage0 : A₀ ⊗[R] S →+* A_sh ⊗[R] S :=
      (Algebra.TensorProduct.map (StrictHenselization.stage R gPt.Ω B₀) (AlgHom.id R S)).toRingHom
    let ρ : A₀ ⊗[R] S →+* A_sh := eAsh.toRingHom.comp stage0
    have hpD_comm : (StrictHenselization.toTarget R gPt.Ω).toRingHom.comp ρ =
        pD_hom.hom.comp φD.hom := by
      have hSpec_eq : Spec.map (φD ≫ pD_hom) = (ptZ B₀).left ≫ eZ₀.inv :=
        (Spec.map_comp ..).trans <| (cA (· ≫ Spec.map φD) hpD_spec).trans <|
          (cA (_ ≫ ·) hSpecD).trans <| (assoc ..).trans <|
            (cA (ψ_U' ≫ ·) ((Iso.hom_inv_id_assoc ..).trans (assoc U'.ι pZ.left eZ₀.inv))).trans <|
              (assoc ..).symm.trans <|
                (cA (· ≫ pZ.left ≫ eZ₀.inv) (IsOpenImmersion.lift_fac ..)).trans <|
                  (assoc ..).symm.trans <| cA (· ≫ eZ₀.inv) (pullback.lift_snd ..)
      have hSpec_L : Spec.map (crH ((StrictHenselization.toTarget R gPt.Ω).toRingHom.comp ρ)) =
          (ptZ B₀).left ≫ eZ₀.inv :=
        genericPoint_etale_comm_aux U U₀ hU₀ hXU₀ hy_alg hsK_j B₀ eAsh heAshL
          heAshR (ptZ B₀).left <| (assoc ..).trans <| (cA (_ ≫
            ·) (Iso.inv_hom_id _)).trans (comp_id _)
      exact cA CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective
        (hSpec_L.trans hSpec_eq.symm)))
    let _ : Algebra (B₀.obj.left ⊗[R] S) D := φD.hom.toAlgebra
    have _ : Algebra.Etale (B₀.obj.left ⊗[R] S) D := by
      change Algebra.Etale (A₀ ⊗[R] S) D; infer_instance
    obtain ⟨B₁, φB, ψ₁, hψ₁⟩ := exists_nbhd_section_of_etale_tensor B₀ eAsh D pD_hom.hom hpD_comm
    let b01 : A₀ ⊗[R] S →+* B₁.obj.left ⊗[R] S :=
      (Algebra.TensorProduct.map φB.hom.left.hom (AlgHom.id R S)).toRingHom
    let Z₁ := Z_of B₁; let eZ₁ := eZ_of B₁; let g₁ : W_of B₁ ⟶ W_of B₀ := mapW φB
    have hsq : ((eZ₁.inv ≫ Spec.map (crH ψ₁) ≫ hU'.isoSpec.inv ≫ U'.ι) ≫ pZ.left) =
        (j.smallEtaleBaseChange.map g₁).left := by
      have h1 : Spec.map (crH ψ₁) ≫ Spec.map φD = Spec.map (crH b01) :=
        (Spec.map_comp ..).symm.trans (cA Spec.map (CommRingCat.hom_ext hψ₁))
      have h2 : (Spec.map (crH ψ₁) ≫ hU'.isoSpec.inv ≫ U'.ι) ≫ pZ.left ≫ eZ₀.inv =
          Spec.map (crH b01) :=
        (assoc ..).trans <| (cA (Spec.map (crH ψ₁) ≫ ·) <| (assoc ..).trans <|
          (cA (hU'.isoSpec.inv ≫ ·) (assoc ..).symm).trans hSpecD.symm).trans h1
      have h3 : (eZ₁.inv ≫ Spec.map (crH ψ₁) ≫ hU'.isoSpec.inv ≫ U'.ι) ≫ pZ.left ≫ eZ₀.inv =
          (j.smallEtaleBaseChange.map g₁).left ≫ eZ₀.inv := by
        apply (cancel_epi eZ₁.hom).mp
        have hL : eZ₁.hom ≫ (eZ₁.inv ≫ Spec.map (crH ψ₁) ≫ hU'.isoSpec.inv ≫ U'.ι) ≫
            pZ.left ≫ eZ₀.inv = Spec.map (crH b01) :=
          (assoc ..).symm.trans <| (cA (· ≫ pZ.left ≫ eZ₀.inv) <| (assoc ..).symm.trans <|
            (cA (· ≫ _) eZ₁.hom_inv_id).trans (id_comp _)).trans h2
        have hR : eZ₁.hom ≫ (j.smallEtaleBaseChange.map g₁).left ≫ eZ₀.inv = Spec.map (crH b01) :=
          (assoc ..).symm.trans <| (cA (· ≫ eZ₀.inv) (heZ_nat φB)).trans <|
            (assoc ..).trans <| (cA (_ ≫ ·) eZ₀.hom_inv_id).trans (comp_id _)
        exact hL.trans hR.symm
      exact (cancel_mono eZ₀.inv).mp ((assoc ..).trans h3)
    let u_T' : Z₁ ⟶ T' := hMk (eZ₁.inv ≫ Spec.map (crH ψ₁) ≫ hU'.isoSpec.inv ≫ U'.ι) <|
      (assoc ..).symm.trans <| (cA (· ≫ Z₀.hom) hsq).trans
        (Over.w (j.smallEtaleBaseChange.map g₁).hom) |> fun h ↦
        (cA (_ ≫ ·) (Over.w pZ.hom).symm).trans h
    have hfac_a : (u_T' ≫ pT) ≫ a = j.smallEtaleBaseChange.map (g₁ ≫ ιB₀) :=
      oExt <| (assoc ..).trans <| (cA (u_T'.left ≫ ·) pullback.condition).trans <|
        (assoc ..).symm.trans <| (cA (· ≫ (j.smallEtaleBaseChange.map ιB₀).left) hsq).trans
        (cA (·.left) (j.smallEtaleBaseChange.map_comp g₁ ιB₀)).symm
    have hkill : G.obj.map (j.smallEtaleBaseChange.map (g₁ ≫ ιB₀)).op s = 0 :=
      (cH (cA (fun m : Z₁ ⟶ j.smallEtaleBaseChange.obj W ↦ G.obj.map m.op) hfac_a.symm) s).trans <|
        (cH (G.obj.map_comp a.op (u_T' ≫ pT).op) s).trans <| (cAp ..).trans <|
          (cA (G.obj.map (u_T' ≫ pT).op) ha0).trans (map_zero _)
    have hw := cH (Ψc.toPresheafFiber_w (P := ((j.smallEtalePushforward Ab.{u}).obj G).obj)
      (g₁ ≫ ιB₀) (ptZ B₁)) s
    rw [show Ψc.fiber.map (g₁ ≫ ιB₀) (ptZ B₁) = φ from by
      rw [Ψc.fiber.map_comp]; change Ψc.fiber.map ιB₀ (Ψc.fiber.map g₁ (ptZ B₁)) = φ
      rw [hptZ_nat φB, hptZ₀_ι], cAp] at hw
    exact hw.symm.trans <| (cA (Ψc.toPresheafFiber (W_of B₁) (ptZ B₁)
      ((j.smallEtalePushforward Ab.{u}).obj G).obj) hkill).trans (map_zero _)
  have _ : IsIso ev := (ConcreteCategory.isIso_iff_bijective ev).mpr ⟨hev_inj, fun y ↦
    ⟨Ψc.sheafFiber.map η (eC.inv.app F y), by
      rw [← cAp, hev_comp]; exact cH (eC.inv_hom_id_app F) y⟩⟩
  have hfac : Ψc.sheafFiber.map η = eC.hom.app F ≫ inv ev := by
    rw [IsIso.eq_comp_inv]; exact hev_comp
  have _ : IsIso (Ψc.sheafFiber.map η) := by rw [hfac]; infer_instance
  have hnat : Φ.sheafFiber.map η = eΦc.inv.app F ≫ Ψc.sheafFiber.map η ≫
      eΦc.hom.app ((j.smallEtalePushforward Ab.{u}).obj G) := by
    rw [eΦc.hom.naturality η, ← assoc, eΦc.inv_hom_id_app F, id_comp]
  have _ : IsIso (Φ.sheafFiber.map η) := by rw [hnat]; infer_instance
  rw [← hsK_j]; exact inferInstance

private lemma subsingleton_sliceH_of_torsion_genericStalk (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {U : Scheme.{u}} [U.Over (Spec (.of Ω))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))]
    [IsIntegral U]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (htors : ∀ s : ((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint
      (genericPoint U)).hom).sheafFiber (A := AddCommGrpCat.{u})).obj F,
      ∃ n : ℕ, 0 < n ∧ n • s = 0)
    (L : Type u) [Field L] [Algebra U.functionField L] [FiniteDimensional U.functionField L]
    (f : Spec (.of L) ⟶ Spec U.functionField) [Etale f] (k : ℕ) :
    Subsingleton (((smallEtaleSliceRestrict (Spec U.functionField) (etMk f) Ab.{u}).obj
      (((genericPointHom U).smallEtalePullback Ab.{u}).obj F)).H (k + 2)) := by
  let j := genericPointHom U; let K := U.functionField
  let G : EtSh (Spec K) := (j.smallEtalePullback Ab.{u}).obj F
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have _ : Field.IsC1 K := isC1_of_isFunctionField ((isFunctionField_functionField_iff Ω).2
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (U ↘ Spec (.of Ω))))
  have _ : Field.IsC1 L := (Field.isCr_one_iff_isC1 L).mp
    (Field.IsCr.of_finiteDimensional (K := K) (L := L))
  let G_L : EtSh (Spec (.of L)) := (smallEtaleSliceRestrict (Spec K) (etMk f) Ab.{u}).obj G
  have hM_tors : IsAddTorsion (galoisStalk L (SeparableClosure L) G_L) := by
    intro x; let ΨL := Scheme.pointSmallEtale (specGeomPoint L (SeparableClosure L))
    let ΨK := Scheme.pointSmallEtale (specGeomPoint L (SeparableClosure L) ≫ f)
    let eF_G := (j.smallEtalePullbackStalkIso (specGeomPoint L (SeparableClosure L) ≫ f)
      Ab.{u}).app F
    obtain ⟨V, φV, sV, hx⟩ := ΨL.toPresheafFiber_jointly_surjective (P := _) x
    let V' : (Spec K).Etale := have _ : Etale V.hom := V.prop; etMk (V.hom ≫ f)
    let φV' : ΨK.fiber.obj V' := Over.homMk φV.left <|
      (assoc φV.left V.hom f).symm.trans (cA (· ≫ f) (overW φV))
    let sV' : G.obj.obj (op V') := eqToHom (smallEtaleSliceRestrict_obj_obj (Spec K) (etMk f) G
      (op V)) sV
    let Ω₃ := AlgebraicClosure (SeparableClosure L)
    let g1 : Scheme.GeometricPoint U := Scheme.GeometricPoint.ofPoint (genericPoint U)
    let g2 : Scheme.GeometricPoint U := ⟨SeparableClosure L, specGeomPoint L (SeparableClosure L)
      ≫ f ≫ j⟩
    let g3 : Scheme.GeometricPoint U := ⟨Ω₃, Spec.map (crH (algebraMap (SeparableClosure L) Ω₃)) ≫
      g2.hom⟩
    have hg3_pt : (Scheme.SpecToEquivOfField Ω₃ U g3.hom).1 = genericPoint U := by
      change g3.hom (closedPoint Ω₃) = genericPoint U
      change j (f (specGeomPoint L (SeparableClosure L)
        (Spec.map (crH (algebraMap (SeparableClosure L) Ω₃)) (closedPoint Ω₃)))) = _
      rw [Subsingleton.elim (f _) (closedPoint K)]
      exact @Scheme.fromSpecStalk_closedPoint U (genericPoint U)
    let ρ₃ : CommRingCat.of (U.residueField (genericPoint U)) ⟶ CommRingCat.of Ω₃ :=
      (U.residueFieldCongr hg3_pt).inv ≫ (Scheme.SpecToEquivOfField Ω₃ U g3.hom).2
    let _ : Algebra (U.residueField (genericPoint U)) Ω₃ := ρ₃.hom.toAlgebra
    let liftΩ : SeparableClosure (U.residueField (genericPoint U)) →ₐ[U.residueField
        (genericPoint U)] Ω₃ := IsAlgClosed.lift
    have hcong_all : ∀ {x y : U} (h : x = y), Spec.map (U.residueFieldCongr h).inv ≫
        U.fromSpecResidueField y = U.fromSpecResidueField x := by rintro _ _ rfl; simp
    let m1 : g3 ⟶ g1 := ⟨Spec.map (crH liftΩ.toRingHom), by
      have hcomp : Spec.map (crH liftΩ.toRingHom) ≫ g1.hom =
          Spec.map ρ₃ ≫ U.fromSpecResidueField (genericPoint U) := by
        rw [Scheme.GeometricPoint.ofPoint_hom, ← Spec.map_comp_assoc]; congr 2
        exact CommRingCat.hom_ext (RingHom.ext fun a ↦ liftΩ.commutes a)
      rw [hcomp]; dsimp only [ρ₃]; rw [Spec.map_comp, assoc, hcong_all hg3_pt]
      exact (Scheme.SpecToEquivOfField Ω₃ U).symm_apply_apply g3.hom⟩
    let m2 : g3 ⟶ g2 := ⟨Spec.map (crH (algebraMap (SeparableClosure L) Ω₃)), rfl⟩
    have _ := Scheme.GeometricPoint.isIso_toPointFunctor_map m1
    have _ := Scheme.GeometricPoint.isIso_toPointFunctor_map m2
    let f1 := ((Scheme.GeometricPoint.toPointFunctor U).map m1).sheafFiber.app F
    let f2 := ((Scheme.GeometricPoint.toPointFunctor U).map m2).sheafFiber.app F
    have _ : IsIso f1 := ⟨⟨(inv ((Scheme.GeometricPoint.toPointFunctor U).map m1)).sheafFiber.app F,
      by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
        IsIso.inv_hom_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
        IsIso.hom_inv_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app]⟩⟩
    have _ : IsIso f2 := ⟨⟨(inv ((Scheme.GeometricPoint.toPointFunctor U).map m2)).sheafFiber.app F,
      by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
        IsIso.inv_hom_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
        IsIso.hom_inv_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app]⟩⟩
    let e12 : ((Scheme.GeometricPoint.toPointFunctor U).obj g2).sheafFiber.obj F ≅
        ((Scheme.GeometricPoint.toPointFunctor U).obj g1).sheafFiber.obj F :=
      (asIso f2) ≪≫ (asIso f1).symm
    obtain ⟨n, hn, hny⟩ := htors (e12.hom (eF_G.hom (ΨK.toPresheafFiber V' φV' G.obj sV')))
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
    have hns : n • ΨK.toPresheafFiber V' φV' G.obj sV' = 0 := by
      apply (ConcreteCategory.bijective_of_isIso eF_G.hom).1
      apply (ConcreteCategory.bijective_of_isIso e12.hom).1
      have hm1 := map_nsmul eF_G.hom.hom n (ΨK.toPresheafFiber V' φV' G.obj sV')
      have hm2 := map_nsmul e12.hom.hom n (eF_G.hom (ΨK.toPresheafFiber V' φV' G.obj sV'))
      have hz1 : e12.hom (eF_G.hom 0) = 0 := (cA e12.hom (map_zero eF_G.hom.hom)).trans
        (map_zero e12.hom.hom)
      exact ((cA e12.hom hm1).trans (hm2.trans hny)).trans hz1.symm
    have h1 : ΨK.toPresheafFiber V' φV' G.obj (n • sV') = ΨK.toPresheafFiber V' φV' G.obj 0 := by
      rw [map_nsmul, map_zero]; exact hns
    obtain ⟨W, a, φW, ha, hab⟩ := (ΨK.toPresheafFiber_eq_iff' V' φV' (n • sV') 0).mp h1
    rw [map_zero] at hab; have _ : Etale (a.left ≫ V'.hom) := (Over.w a.hom).symm ▸ W.prop
    have hEt_a : Etale a.left := Etale.of_comp a.left V'.hom
    let aL_left : W.left ⟶ V.left := a.left; have _ : Etale aL_left := hEt_a
    have _ : Etale V.hom := V.prop
    let W_L : (Spec (.of L)).Etale := etMk (aL_left ≫ V.hom); let a_L : W_L ⟶ V := hMk aL_left rfl
    let φW_L : ΨL.fiber.obj W_L := Over.homMk φW.left <|
      (assoc φW.left aL_left V.hom).symm.trans <|
        (cA (· ≫ V.hom) (cA (·.left) ha)).trans (overW φV)
    let eW : (((Spec K).etaleLocalizationFunctor (etMk f)).obj W_L).left ⟶ W := hMk (𝟙 W.left) <|
      (id_comp W.hom).trans <| (Over.w a.hom).symm.trans (assoc a.left V.hom f).symm
    have ha_eq : (((Spec K).etaleLocalizationFunctor (etMk f)).map a_L).left = eW ≫ a :=
      oExt (id_comp a.left).symm
    have hkill : G_L.obj.map a_L.op (n • sV) = 0 := by
      have hmap : G.obj.map (((Spec K).etaleLocalizationFunctor (etMk f)).map a_L).left.op =
          G.obj.map a.op ≫ G.obj.map eW.op :=
        (cA (fun m : (((Spec K).etaleLocalizationFunctor (etMk f)).obj W_L).left ⟶ V' ↦
          G.obj.map m.op) ha_eq).trans (G.obj.map_comp a.op eW.op)
      let eV := eqToHom (smallEtaleSliceRestrict_obj_obj (Spec K) (etMk f) G (op V))
      let eWL := eqToHom (smallEtaleSliceRestrict_obj_obj (Spec K) (etMk f) G (op W_L)).symm
      have h1' : G_L.obj.map a_L.op (n • sV) =
          eWL ((G.obj.map (((Spec K).etaleLocalizationFunctor (etMk f)).map a_L).left.op)
            (eV (n • sV))) :=
        (cH (smallEtaleSliceRestrict_obj_map (Spec K) (etMk f) G a_L.op) (n • sV)).trans
          ((cAp ..).trans (cAp ..))
      have h2' : G.obj.map (((Spec K).etaleLocalizationFunctor (etMk f)).map a_L).left.op
          (eV (n • sV)) = 0 :=
        (cH hmap _).trans <| (cAp ..).trans <|
          (cA (G.obj.map eW.op) <| (cA (G.obj.map a.op) (map_nsmul _ n sV)).trans hab).trans
            (map_zero _)
      exact h1'.trans <| (cA eWL h2').trans (map_zero _)
    rw [← hx]; change n • (ΨL.toPresheafFiber V φV G_L.obj).hom sV = 0
    rw [← (ΨL.toPresheafFiber V φV G_L.obj).hom.map_nsmul]
    have hw := cH (ΨL.toPresheafFiber_w (P := _) a_L φW_L) (n • sV)
    rw [show ΨL.fiber.map a_L φW_L = φV from omExt (cA (·.left) ha), cAp] at hw
    change (ΨL.toPresheafFiber W_L φW_L G_L.obj) (G_L.obj.map a_L.op (n • sV)) =
      (ΨL.toPresheafFiber V φV G_L.obj) (n • sV) at hw
    rw [hkill, map_zero] at hw; exact hw.symm
  have hsub_cont : Subsingleton (continuousCohomology (k + 2)
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup L) (galoisStalk L (SeparableClosure L) G_L))) := by
    have hkill : ∀ m, 0 < m → ∀ x : continuousCohomology (k + 2)
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup L) (galoisStalk L (SeparableClosure L) G_L)),
        m • x = 0 → x = 0 := fun m ↦ Nat.strong_induction_on m fun m ih hm x hx ↦
      if hm1 : m = 1 then by simpa [hm1] using hx else
        let ⟨p, hp, m', hm'eq⟩ := Nat.exists_prime_and_dvd hm1; have _ : Fact p.Prime := ⟨hp⟩
        have hm' : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by simp [hm'eq, h0] at hm
        have hbot := (cohomologicalDimensionLE_iff_torsion hp).mp
          ((cohomologicalDimensionAt_le_iff p _ 1).mp
            (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isC1 L p))
          (galoisStalk L (SeparableClosure L) G_L) hM_tors (k + 2) (by omega)
        ih m' (hm'eq ▸ lt_mul_of_one_lt_left hm' hp.one_lt) hm' x
          ((AddSubgroup.eq_bot_iff_forall _).mp hbot (m' • x)
            ⟨1, by rw [pow_one, smul_smul, ← hm'eq]; exact hx⟩)
    refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
    obtain ⟨V, hV⟩ := ContinuousCohomology.exists_openSubgroup_index_nsmul_eq_zero (k + 1) (x - y)
    have _ : Finite (AbsoluteGaloisGroup L ⧸ (V : Subgroup _)) :=
      Subgroup.quotient_finite_of_isOpen _ V.isOpen
    have _ : Subgroup.FiniteIndex (V : Subgroup (AbsoluteGaloisGroup L)) := ⟨Nat.card_pos.ne'⟩
    exact hkill _ Subgroup.index_pos _ hV
  let eCC := (ContinuousCohomology.continuousCohomologyFunctor ℤ
    (AbsoluteGaloisGroup L) (k + 2)).mapIso
    (galoisTopRepIsoOfDiscreteModule L (SeparableClosure L) G_L)
  have _ : Subsingleton (continuousCohomology (k + 2)
      (galoisTopRep L (SeparableClosure L) G_L)) := ⟨fun x y ↦ by
    have h1 : eCC.hom.hom x = eCC.hom.hom y := hsub_cont.elim _ _
    have hx : eCC.inv.hom (eCC.hom.hom x) = x :=
      cA (fun (φ : (ContinuousCohomology.continuousCohomologyFunctor ℤ
        (AbsoluteGaloisGroup L) (k + 2)).obj (galoisTopRep L (SeparableClosure L) G_L) ⟶ _) ↦
        φ.hom x) eCC.hom_inv_id
    have hy : eCC.inv.hom (eCC.hom.hom y) = y :=
      cA (fun (φ : (ContinuousCohomology.continuousCohomologyFunctor ℤ
        (AbsoluteGaloisGroup L) (k + 2)).obj (galoisTopRep L (SeparableClosure L) G_L) ⟶ _) ↦
        φ.hom y) eCC.hom_inv_id
    exact hx.symm.trans ((cA eCC.inv.hom h1).trans hy)⟩
  exact (etaleCohomologyEquivContCohomology L (SeparableClosure L) G_L (k +
    2)).injective.subsingleton

/-- **Generic-point cohomology comparison in degrees `≥ 2`**: for any smooth QCQS integral curve
`U / Ω` over an algebraically closed field `Ω` and any abelian étale sheaf `F` on `U`,
`H^q_ét(U, F) = 0` if and only if `H^q_ét(U, j_* j^* F) = 0` for every `q ≥ 2`. -/
theorem curve_smallEtaleH_subsingleton_iff_pushforward_genericPoint (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] {U : Scheme.{u}} [U.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))] [IsIntegral U] [CompactSpace U]
    [QuasiSeparatedSpace U] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) {q : ℕ}
    (hq : 2 ≤ q) :
    Subsingleton (F.H q) ↔
      Subsingleton ((((genericPointHom U).smallEtalePushforward AddCommGrpCat.{u}).obj
        (((genericPointHom U).smallEtalePullback AddCommGrpCat.{u}).obj F)).H q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  let j := genericPointHom U; let jP := j.smallEtalePushforward Ab.{u}
  let G := (j.smallEtalePullback Ab.{u}).obj F
  let Φ := Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom
  let η : F ⟶ jP.obj G := (j.smallEtaleAdjunction Ab.{u}).unit.app F
  have _ : IsIso ((Φ.sheafFiber (A := Ab.{u})).map η) := isIso_genStalk_unit_genericPoint U F
  let SE_ker : ShortComplex (EtSh U) := ShortComplex.mk (kernel.ι η) (factorThruImage η)
    (by rw [← cancel_mono (image.ι η), assoc, image.fac, kernel.condition, Limits.zero_comp])
  have hSE_ker : SE_ker.ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel SE_ker <|
      KernelFork.IsLimit.ofι (kernel.ι η) SE_ker.zero
        (fun i hw ↦ kernel.lift η i (by rw [← image.fac η, ← assoc, hw, Limits.zero_comp]))
        (fun _ _ ↦ kernel.lift_ι ..)
        (fun _ _ m hm ↦ equalizer.hom_ext (hm.trans (kernel.lift_ι ..).symm)))
  have hker_gen : Subsingleton ((Φ.sheafFiber (A := Ab.{u})).obj (kernel η)) := by
    have h0 : (Φ.sheafFiber (A := Ab.{u})).map (kernel.ι η) = 0 := (cancel_mono _).mp (by
      rw [← Functor.map_comp, kernel.condition, Functor.map_zero, Limits.zero_comp])
    have _ : Mono ((Φ.sheafFiber (A := Ab.{u})).map (kernel.ι η)) := inferInstance
    have hid : 𝟙 ((Φ.sheafFiber (A := Ab.{u})).obj (kernel η)) = 0 :=
      (cancel_mono ((Φ.sheafFiber (A := Ab.{u})).map (kernel.ι η))).mp (by
        rw [id_comp, Limits.zero_comp, h0])
    exact ⟨fun a b ↦ (cH hid a).trans (cH hid b).symm⟩
  have hcoker_gen : Subsingleton ((Φ.sheafFiber (A := Ab.{u})).obj (cokernel (image.ι η))) := by
    have _ : Epi ((Φ.sheafFiber (A := Ab.{u})).map (image.ι η)) :=
      epi_of_epi_fac ((Functor.map_comp _ _ _).symm.trans (cA _ (image.fac η)))
    have h0 : (Φ.sheafFiber (A := Ab.{u})).map (cokernel.π (image.ι η)) = 0 := (cancel_epi _).mp (by
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero])
    have hid : 𝟙 ((Φ.sheafFiber (A := Ab.{u})).obj (cokernel (image.ι η))) = 0 := (cancel_epi
      ((Φ.sheafFiber (A := Ab.{u})).map (cokernel.π (image.ι η)))).mp (by simp [h0])
    exact ⟨fun a b ↦ (cH hid a).trans (cH hid b).symm⟩
  have hIm_eq (h : Subsingleton (F.H (r + 2))) : Subsingleton ((image η).H (r + 2)) :=
    Sheaf.H.subsingleton_X₃ hSE_ker (r + 2) (r + 3) rfl h
      (subsingleton_H_succ_of_isZero_genericStalk Ω _ hker_gen (r + 2))
  refine ⟨fun hF ↦ Sheaf.H.subsingleton_X₂ (cokernelSequence_shortExact (image.ι η)) (r + 2)
      (hIm_eq hF) (subsingleton_H_succ_of_isZero_genericStalk Ω _ hcoker_gen (r + 1)), fun hjG ↦ ?_⟩
  have hIm : Subsingleton ((image η).H (r + 2)) :=
    Sheaf.H.subsingleton_X₁ (cokernelSequence_shortExact (image.ι η)) (r + 1) (r + 2) rfl
      (subsingleton_H_succ_of_isZero_genericStalk Ω _ hcoker_gen r) hjG
  exact Sheaf.H.subsingleton_X₂ hSE_ker (r + 2)
    (subsingleton_H_succ_of_isZero_genericStalk Ω _ hker_gen (r + 1)) hIm

/-- **Grothendieck–Artin `cd ≤ 2` bound for torsion sheaves on smooth curves** (SGA 4 IX):
`H^q_ét(U, F) = 0` for every `q ≥ 3`, every smooth QCQS integral curve `U / Ω` over an
algebraically closed field `Ω`,
  and every abelian étale sheaf `F` on `U` with torsion generic stalk. -/
theorem curve_smallEtaleH_torsion_subsingleton_of_ge_three (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {U : Scheme.{u}} [U.Over (Spec (.of Ω))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))]
    [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (htors : ∀ s : ((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint
      (genericPoint U)).hom).sheafFiber (A := AddCommGrpCat.{u})).obj F,
      ∃ n : ℕ, 0 < n ∧ n • s = 0)
    {q : ℕ} (hq : 3 ≤ q) : Subsingleton (F.H q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  let j := genericPointHom U; let K := U.functionField
  let G : EtSh (Spec K) := (j.smallEtalePullback Ab.{u}).obj F
  have hGtors (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
      (f : Spec (.of L) ⟶ Spec K) [Etale f] (k : ℕ) :
      Subsingleton (((smallEtaleSliceRestrict (Spec K) (etMk f) Ab.{u}).obj G).H (k + 2)) :=
    subsingleton_sliceH_of_torsion_genericStalk Ω F htors L f k
  have _ : EnoughInjectives (EtSh (Spec K)) := by
    have _ : EssentiallySmall.{u} (Spec K).AffineEtale := inferInstance
    have _ := Sheaf.isGrothendieckAbelian_of_essentiallySmall (Scheme.AffineEtale.topology (Spec K))
      Ab.{u}
    have _ := IsGrothendieckAbelian.of_equivalence (Scheme.AffineEtale.sheafEquiv (Spec K) Ab.{u})
    infer_instance
  obtain ⟨P⟩ := EnoughInjectives.presentation G
  let SE := cokernelSequence_shortExact P.f; let Q := cokernel P.f
  have hRjQ (m : ℕ) : IsZero ((j.smallEtaleHigherDirectImage (m + 1)).obj Q) := by
    refine isZero_higherDirectImage_genericPoint_of_spec U Q (m + 1) fun L _ _ _ _ f _ ↦ ?_
    have hInj : Subsingleton (P.J.H' (m + 1) (etMk f)) :=
      Abelian.Ext.subsingleton_of_injective _ P.J m
    have hG2 : Subsingleton (G.H' (m + 2) (etMk f)) :=
      have _ := hGtors L f m
      (smallEtaleH'AddEquivSliceH (Spec K) (etMk f) G (m + 2)).injective.subsingleton
    have _ : Subsingleton (Q.H' (m + 1) (etMk f)) :=
      Sheaf.H'.subsingleton_X₃ SE (etMk f) (m + 1) hInj hG2
    exact (smallEtaleH'AddEquivSliceH (Spec K) (etMk f) Q (m + 1)).symm.injective.subsingleton
  have hHQ : Subsingleton (Q.H (r + 2)) := by
    have hInj : Subsingleton (P.J.H (r + 2)) := Abelian.Ext.subsingleton_of_injective _ P.J (r + 1)
    have _ := hGtors K (𝟙 (Spec K)) (r + 1); have hG3 : Subsingleton (G.H (r + 3)) :=
      have _ := (smallEtaleH'AddEquivSliceH (Spec K) (etMk (𝟙 (Spec K))) G
        (r + 3)).injective.subsingleton
      (Sheaf.cohomologyPresheafObjIsoH G (r + 3)
        (Scheme.Etale.mkIdTerminal (Spec K))).addCommGroupIsoToAddEquiv.symm.injective.subsingleton
    exact Sheaf.H.subsingleton_X₃ SE (r + 2) (r + 3) rfl hInj hG3
  have hjQ : Subsingleton (((j.smallEtalePushforward Ab.{u}).obj Q).H (r + 2)) :=
    (smallEtaleLerayEdge_bijective_of_isZero_higherDirectImage j Q (n := r + 2) fun m _ ↦
      hRjQ m).1.subsingleton
  let jP := j.smallEtalePushforward Ab.{u}; have _ : Injective (jP.obj P.J) := by
    let hAdj := j.smallEtaleAdjunction Ab.{u}
    exact ⟨fun {X Y} g i _ ↦ ⟨hAdj.homEquiv _ _ (Injective.factorThru
      ((hAdj.homEquiv _ _).symm g) ((j.smallEtalePullback Ab.{u}).map i)), by
        rw [← hAdj.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]⟩⟩
  let K₁ := cokernel (jP.map P.f); let SE1 := cokernelSequence_shortExact (jP.map P.f)
  let ψ1 := cokernel.desc (jP.map P.f) (jP.map (cokernel.π P.f))
    (by rw [← jP.map_comp, cokernel.condition, jP.map_zero])
  have _ : Mono ψ1 := mono_cokernelDesc_of_isLimit_kernel (jP.map P.f) (jP.map (cokernel.π P.f)) _
    (isLimitKernelForkOfPreserves jP (cokernel.condition P.f) (isLimitOfPreserves jP SE.fIsKernel)
      _)
  let C₁ := cokernel ψ1
  let Φ := Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom
  have hC₁_gen : Subsingleton ((Φ.sheafFiber (A := Ab.{u})).obj C₁) := by
    have _ := epi_genStalk_pushforward_genericPoint U (cokernel.π P.f)
    have _ : Epi ((Φ.sheafFiber (A := Ab.{u})).map ψ1) := by
      have hfac := cA ((Φ.sheafFiber (A := Ab.{u})).map) (cokernel.π_desc (jP.map P.f)
        (jP.map (cokernel.π P.f)) (by rw [← jP.map_comp, cokernel.condition, jP.map_zero]))
      rw [Functor.map_comp] at hfac; exact epi_of_epi_fac hfac
    have h0 : (Φ.sheafFiber (A := Ab.{u})).map (cokernel.π ψ1) = 0 := (cancel_epi _).mp (by
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero])
    have hid : 𝟙 ((Φ.sheafFiber (A := Ab.{u})).obj C₁) = 0 := (cancel_epi
      ((Φ.sheafFiber (A := Ab.{u})).map (cokernel.π ψ1))).mp (by simp [h0])
    exact ⟨fun a b ↦ (cH hid a).trans (cH hid b).symm⟩
  have hK₁ : Subsingleton (K₁.H (r + 2)) :=
    Sheaf.H.subsingleton_X₁ (cokernelSequence_shortExact ψ1) (r + 1) (r + 2) rfl
      (subsingleton_H_succ_of_isZero_genericStalk Ω C₁ hC₁_gen r) hjQ
  have hjG : Subsingleton ((jP.obj G).H (r + 3)) :=
    Sheaf.H.subsingleton_X₁ SE1 (r + 2) (r + 3) rfl hK₁
      (Abelian.Ext.subsingleton_of_injective _ (jP.obj P.J) (r + 2))
  exact (curve_smallEtaleH_subsingleton_iff_pushforward_genericPoint Ω F (by omega)).mpr hjG

end PaperLib.AlgebraicGeometry.Cohomology.Etale
