/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurvePicardDivisible
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveTorsionVanishing
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleTwistLine

import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.KrullDimension.Equidimensional

/-! # Artin–Grothendieck Affine Curve Vanishing

Proves the Artin–Grothendieck affine curve vanishing theorem (SGA 4 IX, XIV; Milne,
*Étale Cohomology*, Ch. V): for any smooth affine integral curve `U` over an algebraically closed
field `Ω`,
1. `H^q_ét(U, μ_n) = 0` and `H^q_ét(U, (ℤ/nℤ)_U) = 0` for all `q ≥ 2` and `IsUnit (n : Ω)`,
2. `H^q_ét(U, F) = 0` for all `q ≥ 2`, `IsUnit (ℓ : Ω)`, and every abelian étale sheaf `F` on `U`
   whose geometric generic stalk is finite and `ℓ`-power torsion.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped TensorProduct Polynomial nonZeroDivisors ZeroObject
open scoped PaperLib.AlgebraicGeometry.Cohomology
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open Category (assoc id_comp comp_id)
open IsLocalRing (closedPoint ResidueField)

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private local instance (priority := high) instHasSheafifySmallEtaleAbAV (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance

private local instance (priority := high) instHasExtSmallEtaleAbAV (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))

private abbrev AbAV := AddCommGrpCat.{u}

private abbrev EtShAV (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AbAV.{u}

private abbrev cA_AV := @congrArg

private abbrev cH_AV := @ConcreteCategory.congr_hom

private abbrev cAp_AV := @ConcreteCategory.comp_apply

private abbrev etMkAV := @Scheme.Etale.mk

private abbrev crHAV := @CommRingCat.ofHom

private lemma overWAV {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ X} {V : X.Etale} (φ : (Scheme.pointSmallEtale s).fiber.obj V) :
    φ.left ≫ V.hom = s := Over.w (φ : Over.mk s ⟶ (Scheme.Etale.forget X).obj V)

private lemma isUnit_nat_globalSections_av {Ω : Type u} [Field Ω] {X : Scheme.{u}}
    [X.Over (Spec (.of Ω))] {n : ℕ} (hn : IsUnit (n : Ω)) : IsUnit (n : Γ(X, ⊤)) := by
  have h := hn.map ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (X ↘ Spec (.of Ω)).appTop).hom
  simpa only [map_natCast] using h

private def sheafHAddEquivOfIso {X : Scheme.{u}} {F G : EtShAV X} (e : F ≅ G) (q : ℕ) :
    F.H q ≃+ G.H q where
  toFun := Sheaf.H.map e.hom q
  invFun := Sheaf.H.map e.inv q
  left_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := map_add _

private lemma smallEtalePowHom_eq_nsmul_av (X : Scheme.{u}) (n : ℕ) :
    X.smallEtalePowHom n = n • 𝟙 X.smallEtaleGm := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro u
  erw [X.smallEtalePowHom_app_apply n U.unop u]
  have hns : ((n • 𝟙 X.smallEtaleGm).hom.app U).hom u = n • u := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,
        show (k • 𝟙 X.smallEtaleGm + 𝟙 X.smallEtaleGm).hom =
          (k • 𝟙 X.smallEtaleGm).hom +
            (𝟙 X.smallEtaleGm : X.smallEtaleGm ⟶ X.smallEtaleGm).hom from
          (sheafToPresheaf _ _).map_add,
        NatTrans.app_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih, succ_nsmul]; rfl
  rw [hns]; apply Additive.toMul.injective
  rw [toMul_ofMul]; exact (toMul_nsmul (α := Γ(U.unop.left, ⊤)ˣ) n u).symm

private lemma sheafH_map_nsmul_av {X : Scheme.{u}} {F G : EtShAV X}
    (f : F ⟶ G) (m q : ℕ) (x : F.H q) :
    Sheaf.H.map (m • f) q x = m • Sheaf.H.map f q x := by
  induction m with
  | zero =>
    rw [zero_smul, zero_smul]
    change (Abelian.Ext.mk₀ (0 : F ⟶ G)).postcomp _ (add_zero q) x = 0
    simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ← ih]
    change x.comp (Abelian.Ext.mk₀ (k • f + f)) (add_zero q) =
      x.comp (Abelian.Ext.mk₀ (k • f)) (add_zero q) + x.comp (Abelian.Ext.mk₀ f) (add_zero q)
    rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]

private lemma map_smallEtalePowHom_eq_nsmul_av (X : Scheme.{u}) (n q : ℕ) (x : X.smallEtaleGm.H q) :
    Sheaf.H.map (X.smallEtalePowHom n) q x = n • x := by
  rw [smallEtalePowHom_eq_nsmul_av, sheafH_map_nsmul_av, Sheaf.H.map_id_apply]

/-- **Artin–Grothendieck vanishing for `μ_n` on smooth affine curves** (SGA 4 IX):
`H^q_ét(U, μ_n) = 0` for every smooth affine integral curve `U / Ω`, every `IsUnit (n : Ω)`,
and every `q ≥ 2`. -/
theorem affineCurve_smallEtaleH_mu_subsingleton_of_ge_two (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (U : Scheme.{u}) [IsIntegral U] [IsAffine U] [U.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω))
    {q : ℕ} (hq : 2 ≤ q) : Subsingleton ((U.smallEtaleMu n).H q) := by
  have hSE := Scheme.shortExact_smallEtaleKummerShortComplex U n (isUnit_nat_globalSections_av hn)
  have _ : CompactSpace U := inferInstance
  have _ : QuasiSeparatedSpace U := inferInstance
  rcases eq_or_lt_of_le hq with rfl | hgt
  · have hH2 : Subsingleton (U.smallEtaleGm.H 2) :=
      curve_smallEtaleH_Gm_subsingleton_of_ge_two Ω (U := U) (le_refl 2)
    have hsurj : Function.Surjective (Sheaf.H.map (U.smallEtaleKummerShortComplex n).g 1) := by
      intro y
      obtain ⟨x, hx⟩ := affineCurve_H1_gm_nsmul_surjective U n hn y
      exact ⟨x, (map_smallEtalePowHom_eq_nsmul_av U n 1 x).trans hx⟩
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have h0 : Sheaf.H.map (U.smallEtaleKummerShortComplex n).f 2 x = 0 := hH2.elim _ _
    obtain ⟨y, rfl⟩ := (Sheaf.H.exact_δ_map hSE 1 2 rfl x).mp h0
    obtain ⟨z, rfl⟩ := hsurj y
    exact (Sheaf.H.exact_map_δ hSE 1 2 rfl).apply_apply_eq_zero z
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ q by omega)
    exact Sheaf.H.subsingleton_X₁ hSE (r + 2) (r + 3) rfl
      (curve_smallEtaleH_Gm_subsingleton_of_ge_two Ω (U := U) (by omega))
      (curve_smallEtaleH_Gm_subsingleton_of_ge_two Ω (U := U) (by omega))

/-- **Artin–Grothendieck vanishing for constant `ℤ/nℤ` sheaves on smooth affine curves**:
`H^q_ét(U, (ℤ/nℤ)_U) = 0` for every smooth affine integral curve `U / Ω`, every `IsUnit (n : Ω)`,
and every `q ≥ 2`. -/
theorem affineCurve_smallEtaleH_const_subsingleton_of_ge_two (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (U : Scheme.{u}) [IsIntegral U] [IsAffine U] [U.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω))
    {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (((constantSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj
      (.of (ULift.{u} (ZMod n)))).H q) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have _ : NeZero n := ⟨hn0⟩; have _ : NeZero (n : Ω) := ⟨hn.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  let ζu : rootsOfUnity n Ω :=
    ⟨Units.mk0 ζ (hζ.ne_zero hn0), (mem_rootsOfUnity' n _).mpr hζ.pow_eq_one⟩
  have hmod (r : ℕ) : (r % n) • Additive.ofMul ζu = r • Additive.ofMul ζu := by
    have hnζ : n • Additive.ofMul ζu = 0 := by
      apply Additive.toMul.injective; rw [toMul_nsmul, toMul_ofMul, toMul_zero]
      exact Subtype.ext (Units.ext hζ.pow_eq_one)
    conv_rhs => rw [← Nat.div_add_mod r n]
    rw [add_nsmul, mul_nsmul, hnζ, smul_zero, zero_add]
  let f0 : ULift.{u} (ZMod n) →+ Additive (rootsOfUnity n Ω) :=
    { toFun k := k.down.val • Additive.ofMul ζu
      map_zero' := by change (0 : ZMod n).val • Additive.ofMul ζu = 0; rw [ZMod.val_zero, zero_smul]
      map_add' a b := by
        change (a.down + b.down).val • Additive.ofMul ζu = _
        rw [ZMod.val_add, hmod, add_nsmul] }
  let e0 : ULift.{u} (ZMod n) ≃+ Additive (rootsOfUnity n Ω) := AddEquiv.ofBijective f0
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨k⟩ hk ↦ by
      have hpow : ζ ^ k.val = 1 := by
        have h3 := congrArg (fun a : Additive (rootsOfUnity n Ω) ↦ ((a.toMul : Ωˣ) : Ω)) hk
        simpa only [f0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_nsmul, toMul_ofMul, toMul_zero,
          Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val, Units.val_one, ζu,
          Units.val_mk0] using h3
      exact congrArg ULift.up ((ZMod.natCast_zmod_val k).symm.trans
        ((ZMod.natCast_eq_zero_iff k.val n).mpr (hζ.dvd_of_pow_eq_one k.val hpow))),
      fun u ↦ by
        obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp u.toMul.2)
        refine ⟨⟨(m : ZMod n)⟩, Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
        change ((((m : ZMod n).val • Additive.ofMul ζu).toMul : Ωˣ) : Ω) = _
        rw [ZMod.val_natCast, hmod, toMul_nsmul, toMul_ofMul, Subgroup.coe_pow,
          Units.val_pow_eq_pow_val]; exact hm⟩
  have _ : IsSepClosed (ResidueField Ω) :=
    curve_isSepClosed_of_isAlgebraic (k := Ω) (K := ResidueField Ω)
  have _ : IsIso (smallEtaleMuTensorConstHom (U ↘ Spec (.of Ω)) n 1) :=
    isIso_smallEtaleMuTensorConstHom (U ↘ Spec (.of Ω)) hn 1
  let eSh : (constantSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod n))) ≅
      U.smallEtaleMu n :=
    (constantSheaf U.smallEtaleTopology AddCommGrpCat.{u}).mapIso (AddEquiv.toAddCommGrpIso e0) ≪≫
      asIso (smallEtaleMuTensorConstHom (U ↘ Spec (.of Ω)) n 1) ≪≫ smallEtaleMuTensorOneIso U n
  have _ : Subsingleton ((U.smallEtaleMu n).H q) :=
    affineCurve_smallEtaleH_mu_subsingleton_of_ge_two Ω U n hn hq
  exact (sheafHAddEquivOfIso eSh q).injective.subsingleton

private lemma exists_separable_tensor_idempotent {K L Ksep : Type u} [Field K] [Field L]
    [Field Ksep] [Algebra K L] [Algebra K Ksep] [Algebra L Ksep] [IsScalarTower K L Ksep]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ e : L ⊗[K] L, e * e = e ∧
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K L Ksep)
        (IsScalarTower.toAlgHom K L Ksep) (fun _ _ ↦ Commute.all _ _) e = 1 ∧
      ∀ χ : L →ₐ[K] Ksep, χ ≠ IsScalarTower.toAlgHom K L Ksep →
        Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K L Ksep) χ
          (fun _ _ ↦ Commute.all _ _) e = 0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  let P := minpoly K α; let ι₀ := IsScalarTower.toAlgHom K L Ksep
  have hPsep : (P.map (algebraMap K L)).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K α)
  have hPL : (P.map (algebraMap K L)).IsRoot α := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact minpoly.aeval K α
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hPL
  have hQα : Q.eval α ≠ 0 := fun h0 ↦ by
    obtain ⟨a, b, hab⟩ := hPsep
    have hder : (Polynomial.derivative (P.map (algebraMap K L))).eval α = 0 := by
      rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero, h0]
    have h1 := congrArg (Polynomial.eval α) hab
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hPL, hder,
      mul_zero, mul_zero, add_zero, Polynomial.eval_one] at h1
    exact zero_ne_one h1
  have hcop : IsCoprime (Polynomial.X - Polynomial.C α) Q :=
    (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr fun hd ↦
      hQα (Polynomial.dvd_iff_isRoot.mp hd)
  obtain ⟨u, v, huv⟩ := hcop
  let e : L ⊗[K] L := Polynomial.aeval (1 ⊗ₜ[K] α : L ⊗[K] L) (v * Q)
  have hP0 : Polynomial.aeval (1 ⊗ₜ[K] α : L ⊗[K] L) (P.map (algebraMap K L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    let incR : L →ₐ[K] L ⊗[K] L := Algebra.TensorProduct.includeRight
    have h1 : Polynomial.aeval (1 ⊗ₜ[K] α : L ⊗[K] L) P = incR (Polynomial.aeval α P) :=
      Polynomial.aeval_algHom_apply incR α P
    rw [h1, minpoly.aeval K α, map_zero]
  have he1 : e * (1 - e) = 0 := by
    have h1e : 1 - e = Polynomial.aeval (1 ⊗ₜ[K] α : L ⊗[K] L)
        (u * (Polynomial.X - Polynomial.C α)) := by
      have h := congrArg (Polynomial.aeval (1 ⊗ₜ[K] α : L ⊗[K] L)) huv
      rw [map_add, map_one] at h; exact (eq_sub_of_add_eq h).symm
    rw [h1e, ← map_mul, show v * Q * (u * (Polynomial.X - Polynomial.C α)) =
      u * v * ((Polynomial.X - Polynomial.C α) * Q) by ring, ← hQ, map_mul, hP0, mul_zero]
  have hlift (χ : L →ₐ[K] Ksep) (f : Polynomial L) :
      Algebra.TensorProduct.lift ι₀ χ (fun _ _ ↦ Commute.all _ _)
        (Polynomial.aeval (1 ⊗ₜ[K] α : L ⊗[K] L) f) = (f.map ι₀.toRingHom).eval (χ α) := by
    let φ := Algebra.TensorProduct.lift ι₀ χ (fun _ _ ↦ Commute.all _ _)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum,
      Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow]; congr 1
    · change φ ((f.coeff i) ⊗ₜ[K] 1) = ι₀ (f.coeff i); simp [φ]
    · congr 1; change φ (1 ⊗ₜ[K] α) = χ α; simp [φ]
  refine ⟨e, by linear_combination -he1, ?_, fun χ hχ ↦ ?_⟩
  · rw [hlift, show ι₀ α = ι₀.toRingHom α from rfl, Polynomial.eval_map_apply,
      show (v * Q).eval α = 1 from by
        have h := congrArg (Polynomial.eval α) huv
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_add,
          Polynomial.eval_one] at h
        rw [Polynomial.eval_mul]; exact h, map_one]
  · have hα_ne : χ α ≠ ι₀ α := fun h ↦ hχ <| AlgHom.ext fun x ↦ by
      let Eeq : IntermediateField K L :=
        { toSubalgebra := AlgHom.equalizer χ ι₀
          inv_mem' := fun {y} hy ↦ by
            change χ y⁻¹ = ι₀ y⁻¹; rw [map_inv₀, map_inv₀]; exact congrArg Inv.inv hy }
      have hx : x ∈ IntermediateField.adjoin K ({α} : Set L) :=
        hα.symm ▸ IntermediateField.mem_top
      exact (IntermediateField.adjoin_simple_le_iff.mpr h :
        IntermediateField.adjoin K ({α} : Set L) ≤ Eeq) hx
    have h0 : (χ α - ι₀ α) * (Q.map ι₀.toRingHom).eval (χ α) = 0 := by
      have h1 : ((P.map (algebraMap K L)).map ι₀.toRingHom).eval (χ α) = 0 := by
        rw [Polynomial.map_map, show ι₀.toRingHom.comp (algebraMap K L) = algebraMap K Ksep from
          RingHom.ext ι₀.commutes, Polynomial.eval_map, ← Polynomial.aeval_def,
          Polynomial.aeval_algHom_apply χ α P, minpoly.aeval K α, map_zero]
      rw [hQ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
      exact h1
    have hQ0 : (Q.map ι₀.toRingHom).eval (χ α) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hα_ne)
    rw [hlift, Polynomial.map_mul, Polynomial.eval_mul, hQ0, mul_zero]

private def pushforwardCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).smallEtalePushforward AbAV.{u} ≅
      f.smallEtalePushforward AbAV.{u} ⋙ g.smallEtalePushforward AbAV.{u} :=
  NatIso.ofComponents (fun F ↦
    let e : (((f ≫ g).smallEtalePushforward AbAV.{u}).obj F).obj ≅
        ((f.smallEtalePushforward AbAV.{u} ⋙ g.smallEtalePushforward AbAV.{u}).obj F).obj :=
      NatIso.ofComponents (fun U : Z.Etaleᵒᵖ ↦ F.obj.mapIso
        ((Scheme.Hom.smallEtaleBaseChangeComp f g).symm.app U.unop).op) fun {U V} φ ↦ by
        change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1; apply Quiver.Hom.unop_inj
        exact ((Scheme.Hom.smallEtaleBaseChangeComp f g).inv.naturality φ.unop).symm
    { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩
      hom_inv_id := Sheaf.hom_ext e.hom_inv_id
      inv_hom_id := Sheaf.hom_ext e.inv_hom_id })
    fun {F G} η ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (η.hom.naturality ((Scheme.Hom.smallEtaleBaseChangeComp f g).inv.app U.unop).op).symm

private def pushforwardIdIso (X : Scheme.{u}) :
    (𝟙 X : X ⟶ X).smallEtalePushforward AbAV.{u} ≅ 𝟭 (EtShAV X) :=
  NatIso.ofComponents (fun F ↦
    let e : (((𝟙 X : X ⟶ X).smallEtalePushforward AbAV.{u}).obj F).obj ≅
        ((𝟭 (EtShAV X)).obj F).obj :=
      NatIso.ofComponents (fun U : X.Etaleᵒᵖ ↦ F.obj.mapIso
        ((Scheme.Hom.smallEtaleBaseChangeId X).symm.app U.unop).op) fun {U V} φ ↦ by
        change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1; apply Quiver.Hom.unop_inj
        exact ((Scheme.Hom.smallEtaleBaseChangeId X).inv.naturality φ.unop).symm
    { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩
      hom_inv_id := Sheaf.hom_ext e.hom_inv_id
      inv_hom_id := Sheaf.hom_ext e.inv_hom_id })
    fun {F G} η ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (η.hom.naturality ((Scheme.Hom.smallEtaleBaseChangeId X).inv.app U.unop).op).symm

private def pullbackMuIsoOfOverAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (π : Y ⟶ Spec (.of Ω)) (n : ℕ) (hn : IsUnit (n : Ω)) :
    (f.smallEtalePullback AbAV.{u}).obj (Y.smallEtaleMu n) ≅ X.smallEtaleMu n :=
  have _ : IsSepClosed (ResidueField Ω) :=
    curve_isSepClosed_of_isAlgebraic (k := Ω) (K := ResidueField Ω)
  have _ : IsIso (smallEtaleMuTensorConstHom π n 1) := isIso_smallEtaleMuTensorConstHom π hn 1
  have _ : IsIso (smallEtaleMuTensorConstHom (f ≫ π) n 1) :=
    isIso_smallEtaleMuTensorConstHom (f ≫ π) hn 1
  have _ : f.smallEtaleBaseChange.Final := CategoryTheory.final_of_representablyFlat _
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AbAV.{u} Y.smallEtaleTopology
      X.smallEtaleTopology).IsRightAdjoint :=
    (f.smallEtaleAdjunction AbAV.{u}).isRightAdjoint
  (f.smallEtalePullback AbAV.{u}).mapIso
      ((smallEtaleMuTensorOneIso Y n).symm ≪≫ (asIso (smallEtaleMuTensorConstHom π n 1)).symm) ≪≫
    f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AbAV.{u} Y.smallEtaleTopology
      X.smallEtaleTopology (.of (muTensorGroup Ω n 1)) ≪≫
    asIso (smallEtaleMuTensorConstHom (f ≫ π) n 1) ≪≫ smallEtaleMuTensorOneIso X n

private def isoPushforwardPullbackOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) (F : EtShAV Y) :
    (e.hom.smallEtalePushforward AbAV.{u}).obj ((e.hom.smallEtalePullback AbAV.{u}).obj F) ≅ F := by
  let L := e.inv.smallEtalePushforward AbAV.{u}; let R := e.hom.smallEtalePushforward AbAV.{u}
  let eRL : L ⋙ R ≅ 𝟭 (EtShAV Y) :=
    (pushforwardCompIso e.inv e.hom).symm ≪≫
      eqToIso (congrArg (fun g : Y ⟶ Y ↦ g.smallEtalePushforward AbAV.{u}) e.inv_hom_id) ≪≫
      pushforwardIdIso Y
  let eLR : R ⋙ L ≅ 𝟭 (EtShAV X) :=
    (pushforwardCompIso e.hom e.inv).symm ≪≫
      eqToIso (congrArg (fun g : X ⟶ X ↦ g.smallEtalePushforward AbAV.{u}) e.hom_inv_id) ≪≫
      pushforwardIdIso X
  let eqv : EtShAV Y ≌ EtShAV X := CategoryTheory.Equivalence.mk L R eRL.symm eLR
  let ePb : e.hom.smallEtalePullback AbAV.{u} ≅ L :=
    (e.hom.smallEtaleAdjunction AbAV.{u}).leftAdjointUniq eqv.toAdjunction
  exact R.mapIso (ePb.app F) ≪≫ eRL.app F

private def rootsOfUnityLog {F : Type u} [Field F] {n : ℕ} (hn0 : n ≠ 0) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) : Additive (rootsOfUnity n F) →+ ZMod n := by
  classical
  have _ : NeZero n := ⟨hn0⟩
  have hpow_ex (u : rootsOfUnity n F) : ∃ r : ℕ, ζ ^ r = ((u : Fˣ) : F) := by
    obtain ⟨r, -, hr⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp u.2)
    exact ⟨r, hr⟩
  have hpow_mod (k : ℕ) : ζ ^ (k % n) = ζ ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hpow_modEq {i j : ℕ} (hij : ζ ^ i = ζ ^ j) : i ≡ j [MOD n] :=
    hζ.pow_inj (Nat.mod_lt i (Nat.pos_of_ne_zero hn0)) (Nat.mod_lt j (Nat.pos_of_ne_zero hn0))
      ((hpow_mod i).trans (hij.trans (hpow_mod j).symm))
  exact
    { toFun u := ((hpow_ex u.toMul).choose : ZMod n)
      map_zero' := (ZMod.natCast_eq_zero_iff _ n).mpr
        (hζ.dvd_of_pow_eq_one _ ((hpow_ex 1).choose_spec))
      map_add' a b := by
        have h := ((hpow_ex (a.toMul * b.toMul)).choose_spec).trans
          (by rw [Subgroup.coe_mul, Units.val_mul, ← (hpow_ex a.toMul).choose_spec,
            ← (hpow_ex b.toMul).choose_spec, ← pow_add])
        exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ n).mpr (hpow_modEq h) }

private lemma rootsOfUnityLog_prim {F : Type u} [Field F] {n : ℕ} (hn0 : n ≠ 0) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) :
    rootsOfUnityLog hn0 hζ (Additive.ofMul ⟨Units.mk0 ζ (hζ.ne_zero hn0),
      (mem_rootsOfUnity' n _).mpr hζ.pow_eq_one⟩) = 1 := by
  classical
  have hpow_mod (k : ℕ) : ζ ^ (k % n) = ζ ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hpow_modEq {i j : ℕ} (hij : ζ ^ i = ζ ^ j) : i ≡ j [MOD n] :=
    hζ.pow_inj (Nat.mod_lt i (Nat.pos_of_ne_zero hn0)) (Nat.mod_lt j (Nat.pos_of_ne_zero hn0))
      ((hpow_mod i).trans (hij.trans (hpow_mod j).symm))
  dsimp only [rootsOfUnityLog, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from Nat.cast_one.symm]
  exact (ZMod.natCast_eq_natCast_iff _ 1 n).mpr
    (hpow_modEq (by simpa using (Classical.choose_spec
      (show ∃ r : ℕ, ζ ^ r = ((⟨Units.mk0 ζ (hζ.ne_zero hn0),
        (mem_rootsOfUnity' n _).mpr hζ.pow_eq_one⟩ : rootsOfUnity n F) : Fˣ) by
        exact ⟨1, by simp⟩))))

private def pushforwardMuPt {K : Type u} [Field K]
    (L : IntermediateField K (SeparableClosure K))
    (W : (Spec (.of K)).Etale)
    (u : (Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.obj W)
    (χ : L →ₐ[K] SeparableClosure K) :
    Spec (.of (SeparableClosure K)) ⟶
      ((Spec.map (crHAV (algebraMap K L))).smallEtaleBaseChange.obj W).left :=
  pullback.lift u.left (Spec.map (crHAV χ.toRingHom)) (by
    change u.left ≫ W.hom = Spec.map (crHAV χ.toRingHom) ≫ Spec.map (crHAV (algebraMap K L))
    rw [overWAV u, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ (χ.commutes c).symm))) ≫
    (Comma.leftIso
      ((Spec.map (crHAV (algebraMap K L))).smallEtaleBaseChangeCompForgetIso.app W)).inv

private def pushforwardMuEvalPt {K : Type u} [Field K]
    (L : IntermediateField K (SeparableClosure K)) (n : ℕ)
    (W : (Spec (.of K)).Etale)
    (u : (Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.obj W)
    (χ : L →ₐ[K] SeparableClosure K) :
    (((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
        ((Spec (.of L)).smallEtaleMu n)).obj.obj (op W) →+
      Additive (rootsOfUnity n (SeparableClosure K)) :=
  (restrictRootsOfUnity ((pushforwardMuPt L W u χ).appTop ≫
    (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom).hom n).toAdditive

private lemma restrictRootsOfUnity_comp_val {R S T : CommRingCat.{u}}
    (f : R ⟶ S) (g : S ⟶ T) (h : R ⟶ T) (hfg : f ≫ g = h) (n : ℕ) (u : rootsOfUnity n R) :
    (((restrictRootsOfUnity g.hom n (restrictRootsOfUnity f.hom n u) :
      rootsOfUnity n T) : Tˣ) : T) = h.hom ((u : Rˣ) : R) := by
  have h1 : g.hom (f.hom ((u : Rˣ) : R)) = (f ≫ g).hom ((u : Rˣ) : R) := rfl
  exact h1.trans (ConcreteCategory.congr_hom hfg _)

private lemma pushforwardMuEvalPt_naturality {K : Type u} [Field K]
    (L : IntermediateField K (SeparableClosure K)) (n : ℕ)
    {W₁ W₂ : (Spec (.of K)).Etale} (f : W₁ ⟶ W₂)
    (u : (Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.obj W₁)
    (χ : L →ₐ[K] SeparableClosure K)
    (s : (((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
      ((Spec (.of L)).smallEtaleMu n)).obj.obj (op W₂)) :
    pushforwardMuEvalPt L n W₁ u χ
      ((((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
        ((Spec (.of L)).smallEtaleMu n)).obj.map f.op s) =
      pushforwardMuEvalPt L n W₂
        ((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.map f u) χ s := by
  let pL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (crHAV (algebraMap K L))
  let e₁ := Comma.leftIso (pL.smallEtaleBaseChangeCompForgetIso.app W₁)
  let e₂ := Comma.leftIso (pL.smallEtaleBaseChangeCompForgetIso.app W₂)
  apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
  have hpt : pushforwardMuPt L W₁ u χ ≫ (pL.smallEtaleBaseChange.map f).left =
      pushforwardMuPt L W₂
        ((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.map f u) χ := by
    apply (cancel_mono e₂.hom).mp
    have hnat : (pL.smallEtaleBaseChange.map f).left ≫ e₂.hom =
        e₁.hom ≫ ((Over.pullback pL).map ((Scheme.Etale.forget _).map f)).left :=
      congrArg CommaMorphism.left (pL.smallEtaleBaseChangeCompForgetIso.hom.naturality f)
    have hL : (pushforwardMuPt L W₁ u χ ≫ (pL.smallEtaleBaseChange.map f).left) ≫ e₂.hom =
        pullback.lift u.left (Spec.map (crHAV χ.toRingHom)) (by
          change u.left ≫ W₁.hom = Spec.map (crHAV χ.toRingHom) ≫ pL
          rw [overWAV u, show pL = Spec.map (crHAV (algebraMap K L)) from rfl, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
            (χ.commutes c).symm))) ≫
          ((Over.pullback pL).map ((Scheme.Etale.forget _).map f)).left :=
      (Category.assoc _ _ _).trans <| (congrArg (pushforwardMuPt L W₁ u χ ≫ ·) hnat).trans <|
        (Category.assoc _ _ _).trans <|
          congrArg (· ≫ ((Over.pullback pL).map ((Scheme.Etale.forget _).map f)).left)
            ((Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) e₁.inv_hom_id).trans (Category.comp_id _))
    have hR : pushforwardMuPt L W₂
          ((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.map f u) χ ≫
          e₂.hom =
        pullback.lift (u.left ≫ f.left) (Spec.map (crHAV χ.toRingHom)) (by
          change (u.left ≫ f.left) ≫ W₂.hom = Spec.map (crHAV χ.toRingHom) ≫ pL
          refine (Category.assoc _ _ _).trans <|
            (congrArg (u.left ≫ ·) (MorphismProperty.Over.w f)).trans <|
              (overWAV u).trans ?_
          rw [specGeomPoint_def, show pL = Spec.map (crHAV (algebraMap K L)) from rfl,
            ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
            (χ.commutes c).symm))) :=
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) e₂.inv_hom_id).trans (Category.comp_id _)
    refine hL.trans ((pullback.hom_ext ?_ ?_).trans hR.symm)
    · refine (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ f.left) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _).symm
    · exact (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans <|
          (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  let gMap := ((pL.smallEtaleBaseChange.map f).left.appTop ≫ (pushforwardMuPt L W₁ u χ).appTop ≫
    (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom)
  have hMapEq : gMap = (pushforwardMuPt L W₂
      ((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.map f u) χ).appTop ≫
      (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom :=
    (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom)
        ((Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop hpt))
  exact ConcreteCategory.congr_hom hMapEq _

private lemma pushforwardMuEvalPt_galois {Ω K : Type u} [Field Ω] [Field K]
    [Algebra Ω K] (L : IntermediateField K (SeparableClosure K)) (n : ℕ) (hn0 : n ≠ 0)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) (σ : Gal(SeparableClosure K/K))
    (W : (Spec (.of K)).Etale)
    (u v : (Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.obj W)
    (hv : v.left = Spec.map (crHAV σ.toRingHom) ≫ u.left)
    (χ : L →ₐ[K] SeparableClosure K)
    (s : (((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
      ((Spec (.of L)).smallEtaleMu n)).obj.obj (op W)) :
    pushforwardMuEvalPt L n W v (σ.toAlgHom.comp χ) s =
      pushforwardMuEvalPt L n W u χ s := by
  let Ksep := SeparableClosure K
  have _ : NeZero n := ⟨hn0⟩
  have hζK : IsPrimitiveRoot (algebraMap Ω Ksep ζ) n :=
    hζ.map_of_injective (algebraMap Ω Ksep).injective
  have hgal_fix_mu (z : rootsOfUnity n Ksep) :
      σ ((z : Ksepˣ) : Ksep) = ((z : Ksepˣ) : Ksep) := by
    obtain ⟨r, -, hr⟩ := hζK.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp z.2)
    rw [← hr, map_pow]
    congr 1; change σ (algebraMap K Ksep (algebraMap Ω K ζ)) = _; exact σ.commutes _
  apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
  have hpt : pushforwardMuPt L W v (σ.toAlgHom.comp χ) =
      Spec.map (crHAV σ.toRingHom) ≫ pushforwardMuPt L W u χ :=
    (congrArg (· ≫ _) (pullback.hom_ext
      (by rw [pullback.lift_fst, assoc, pullback.lift_fst, hv])
      (by rw [pullback.lift_snd, assoc, pullback.lift_snd, ← Spec.map_comp]; rfl))).trans
      (Category.assoc _ _ _)
  have hMapEq : (pushforwardMuPt L W v (σ.toAlgHom.comp χ)).appTop ≫
        (Scheme.ΓSpecIso (.of Ksep)).hom =
      (pushforwardMuPt L W u χ).appTop ≫ (Scheme.ΓSpecIso (.of Ksep)).hom ≫ crHAV σ.toRingHom :=
    (congrArg (· ≫ (Scheme.ΓSpecIso (.of Ksep)).hom)
      ((congrArg Scheme.Hom.appTop hpt).trans (Scheme.Hom.comp_appTop _ _))).trans <|
      (Category.assoc _ _ _).trans <|
        congrArg ((pushforwardMuPt L W u χ).appTop ≫ ·)
          (Scheme.ΓSpecIso_naturality (crHAV σ.toRingHom))
  exact (ConcreteCategory.congr_hom hMapEq _).trans
    (hgal_fix_mu (Additive.toMul (pushforwardMuEvalPt L n W u χ s)))

private lemma exists_hom_pushforward_mu_eval {Ω K : Type u} [Field Ω] [Field K]
    [Algebra Ω K] (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    (G : EtShAV (Spec (.of K))) (n : ℕ) (hn : IsUnit (n : Ω)) (hn0 : n ≠ 0)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ n)
    (m : galoisStalk K (SeparableClosure K) G) (hm_kill : n • m = 0)
    (hm_fix : ∀ σ ∈ L.fixingSubgroup, σ • m = m) :
    ∃ ψ : ((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
        ((Spec (.of L)).smallEtaleMu n) ⟶ G,
      ∀ (W : (Spec (.of K)).Etale)
        (u : (Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.obj W)
        (s : (((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
          ((Spec (.of L)).smallEtaleMu n)).obj.obj (op W)),
      (((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).sheafFiber
          (A := AbAV.{u})).map ψ).hom
        (((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).toPresheafFiber W u
          (((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
            ((Spec (.of L)).smallEtaleMu n)).obj).hom s) =
        ∑ χ : L →ₐ[K] SeparableClosure K,
          (rootsOfUnityLog hn0 (hζ.map_of_injective (algebraMap Ω (SeparableClosure K)).injective)
            (pushforwardMuEvalPt L n W u χ s)).val •
          (AlgEquiv.ofBijective (χ.liftNormal (SeparableClosure K))
            (AlgHom.normal_bijective K (SeparableClosure K) (SeparableClosure K) _) • m) := by
  classical
  let Ksep := SeparableClosure K; let Φ := Scheme.pointSmallEtale (specGeomPoint K Ksep)
  let pL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (crHAV (algebraMap K L))
  let E₁ := (pL.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n)
  have _ : NeZero n := ⟨hn0⟩; have _ : NeZero (n : Ω) := ⟨hn.ne_zero⟩
  have hζK : IsPrimitiveRoot (algebraMap Ω Ksep ζ) n :=
    hζ.map_of_injective (algebraMap Ω Ksep).injective
  let logMu : Additive (rootsOfUnity n Ksep) →+ ZMod n := rootsOfUnityLog hn0 hζK
  have hscale_add (r s : ZMod n) (x : galoisStalk K Ksep G) (hx : n • x = 0) :
      (r + s).val • x = r.val • x + s.val • x := by
    rw [ZMod.val_add, ← add_nsmul]
    conv_rhs => rw [← Nat.div_add_mod (r.val + s.val) n, add_nsmul, mul_nsmul, hx, smul_zero,
      zero_add]
  let extOf (χ : L →ₐ[K] Ksep) : Gal(Ksep/K) :=
    AlgEquiv.ofBijective (χ.liftNormal Ksep) (AlgHom.normal_bijective K Ksep Ksep _)
  have hext_eq (χ : L →ₐ[K] Ksep) (x : L) : extOf χ x = χ x := χ.liftNormal_commutes Ksep x
  have hfix_ext (σ : Gal(Ksep/K)) (χ : L →ₐ[K] Ksep) :
      extOf (σ.toAlgHom.comp χ) • m = σ • (extOf χ • m) := by
    rw [← mul_smul]
    have hmem : (σ * extOf χ)⁻¹ * extOf (σ.toAlgHom.comp χ) ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
      change ((σ * extOf χ)⁻¹) (extOf (σ.toAlgHom.comp χ) (⟨x, hx⟩ : L)) = x
      rw [hext_eq (σ.toAlgHom.comp χ) ⟨x, hx⟩, AlgHom.comp_apply, ← hext_eq χ ⟨x, hx⟩]
      exact (σ * extOf χ).symm_apply_apply _
    rw [show extOf (σ.toAlgHom.comp χ) • m = (σ * extOf χ) •
      (((σ * extOf χ)⁻¹ * extOf (σ.toAlgHom.comp χ)) • m) by
        rw [← mul_smul, mul_inv_cancel_left], hm_fix _ hmem]
  let compHom (W : (Spec (.of K)).Etale) (u : Φ.fiber.obj W) :
      E₁.obj.obj (op W) ⟶ (Φ.sheafFiber (A := AbAV.{u})).obj G :=
    AddCommGrpCat.ofHom
      { toFun s := ∑ χ : L →ₐ[K] Ksep, (logMu (pushforwardMuEvalPt L n W u χ s)).val •
          (extOf χ • m)
        map_zero' := Finset.sum_eq_zero fun χ _ ↦
          (congrArg (fun z ↦ (logMu z).val • (extOf χ • m))
            (pushforwardMuEvalPt L n W u χ).map_zero).trans <|
            (congrArg (fun z : ZMod n ↦ z.val • (extOf χ • m)) logMu.map_zero).trans <|
              (congrArg (· • (extOf χ • m)) ZMod.val_zero).trans (zero_smul ℕ _)
        map_add' s₁ s₂ :=
          (Finset.sum_congr rfl fun χ _ ↦
            (congrArg (fun z ↦ (logMu z).val • (extOf χ • m))
              ((pushforwardMuEvalPt L n W u χ).map_add s₁ s₂)).trans <|
              (congrArg (fun z : ZMod n ↦ z.val • (extOf χ • m)) (logMu.map_add _ _)).trans <|
                hscale_add _ _ _ (by rw [← smul_comm, hm_kill, smul_zero])).trans
            (Finset.sum_add_distrib) }
  have hcomp_w {W₁ W₂ : (Spec (.of K)).Etale} (f : W₁ ⟶ W₂) (u : Φ.fiber.obj W₁) :
      E₁.obj.map f.op ≫ compHom W₁ u = compHom W₂ (Φ.fiber.map f u) := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
    exact Finset.sum_congr rfl fun χ _ ↦ congrArg (fun z ↦ (logMu z).val • (extOf χ • m))
      (pushforwardMuEvalPt_naturality L n f u χ s)
  let αAb : (Φ.sheafFiber (A := AbAV.{u})).obj E₁ ⟶ (Φ.sheafFiber (A := AbAV.{u})).obj G :=
    Φ.presheafFiberDesc compHom fun {_ _} f u ↦ hcomp_w f u
  let αFun : galoisStalk K Ksep E₁ →+ galoisStalk K Ksep G := αAb.hom
  have hα_smul (σ : Gal(Ksep/K)) (x : galoisStalk K Ksep E₁) :
      αFun (σ • x) = σ • αFun x := by
    obtain ⟨W, u, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := E₁.obj) x
    let v : Φ.fiber.obj W := Over.homMk (Spec.map (crHAV σ.toRingHom) ≫ u.left) <|
      (Category.assoc _ _ _).trans <|
        (congrArg (Spec.map (crHAV σ.toRingHom) ≫ ·) (overWAV u)).trans <| by
          rw [specGeomPoint_def, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ σ.commutes c))
    rw [smul_toPresheafFiber_galoisStalk K Ksep E₁ σ W u v rfl s _ rfl]
    have hv_eq : αFun ((Φ.toPresheafFiber W v E₁.obj).hom s) = (compHom W v).hom s :=
      cH_AV (Φ.toPresheafFiber_presheafFiberDesc compHom (fun {_ _} f w ↦ hcomp_w f w) W v) s
    have hu_eq : αFun ((Φ.toPresheafFiber W u E₁.obj).hom s) = (compHom W u).hom s :=
      cH_AV (Φ.toPresheafFiber_presheafFiberDesc compHom (fun {_ _} f w ↦ hcomp_w f w) W u) s
    rw [hv_eq, hu_eq]
    change (∑ χ : L →ₐ[K] Ksep, _) = σ • (∑ χ : L →ₐ[K] Ksep, _)
    rw [Finset.smul_sum]
    let eχ : (L →ₐ[K] Ksep) ≃ (L →ₐ[K] Ksep) :=
      { toFun χ := σ.toAlgHom.comp χ, invFun χ := σ.symm.toAlgHom.comp χ
        left_inv χ := AlgHom.ext fun a ↦ σ.symm_apply_apply (χ a)
        right_inv χ := AlgHom.ext fun a ↦ σ.apply_symm_apply (χ a) }
    rw [← Equiv.sum_comp eχ]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    dsimp only [eχ, Equiv.coe_fn_mk]
    rw [pushforwardMuEvalPt_galois L n hn0 hζ σ W u v rfl χ s, hfix_ext σ χ, smul_comm]
  let αTop : TauCeti.ofDiscreteModule ℤ Gal(Ksep/K) (galoisStalk K Ksep E₁) ⟶
      TauCeti.ofDiscreteModule ℤ Gal(Ksep/K) (galoisStalk K Ksep G) :=
    TopRep.ofHom
      { toContinuousLinearMap := ⟨αFun.toIntLinearMap, continuous_of_discreteTopology⟩
        isIntertwining' := fun σ ↦ ContinuousLinearMap.ext fun x ↦ hα_smul σ x }
  let e1 := galoisTopRepIsoOfDiscreteModule K Ksep E₁
  let eG := galoisTopRepIsoOfDiscreteModule K Ksep G
  let ff : (galoisStalkFunctor K Ksep ⋙ TauCeti.toSmoothDiscrete ℤ Gal(Ksep/K)).FullyFaithful :=
    smallEtaleSheafEquivSmoothTopRep_functor K Ksep ▸
      (smallEtaleSheafEquivSmoothTopRep K Ksep).fullyFaithfulFunctor
  let αSmooth : (galoisStalkFunctor K Ksep ⋙ TauCeti.toSmoothDiscrete ℤ Gal(Ksep/K)).obj E₁ ⟶
      (galoisStalkFunctor K Ksep ⋙ TauCeti.toSmoothDiscrete ℤ Gal(Ksep/K)).obj G :=
    ObjectProperty.homMk (e1.hom ≫ αTop ≫ eG.inv)
  let ψ : E₁ ⟶ G := ff.preimage αSmooth
  have hψ_top : galoisTopRepMap K Ksep ψ = e1.hom ≫ αTop ≫ eG.inv :=
    congrArg (fun f ↦ f.hom) (ff.map_preimage αSmooth)
  have hψ_map (x : galoisStalk K Ksep E₁) :
      ((Φ.sheafFiber (A := AbAV.{u})).map ψ).hom x = αAb.hom x := by
    rw [← galoisTopRepMap_comp_iso_apply K Ksep ψ x, hψ_top, assoc, Iso.inv_hom_id_assoc,
      assoc, Iso.inv_hom_id, comp_id]
    rfl
  refine ⟨ψ, fun W u s ↦ (hψ_map _).trans
    (cH_AV (Φ.toPresheafFiber_presheafFiberDesc compHom (fun {_ _} f v ↦ hcomp_w f v) W u) s)⟩

private lemma idempotent_mul_add_pow {A : Type u} [CommRing A] {e : A} (he : e * e = e) (x : A) :
    ∀ k : ℕ, (e * x + (1 - e)) ^ k = e * x ^ k + (1 - e)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, idempotent_mul_add_pow he x k, pow_succ]
    linear_combination (x ^ k * x - x ^ k - x + 1) * he

private lemma idempotent_mul_one_add_sub {R : Type u} [CommRing R] (e : R) :
    e * 1 + (1 - e) = 1 := by rw [mul_one, add_sub_cancel]

private lemma idempotent_eval_eq {R S : Type u} [Ring R] [Ring S] (φ : R → S)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hone : φ 1 = 1) {e x : R} {a : S} (h1 : φ e = 1) (h2 : φ x = a) :
    φ (e * x + (1 - e)) = a := by
  have hsub : φ (1 - e) = 0 := by
    have h := hadd (1 - e) e; rw [sub_add_cancel, hone, h1] at h
    exact add_right_cancel (h.symm.trans (zero_add 1).symm)
  rw [hadd, hmul, h1, h2, one_mul, hsub, add_zero]

private lemma idempotent_eval_zero {R S : Type u} [Ring R] [Ring S] (φ : R → S)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hone : φ 1 = 1) {e x : R} (h0 : φ e = 0) : φ (e * x + (1 - e)) = 1 := by
  have hsub : φ (1 - e) = 1 := by
    have h := hadd (1 - e) e; rw [sub_add_cancel, hone, h0, add_zero] at h; exact h.symm
  rw [hadd, hmul, h0, zero_mul, hsub, zero_add]

private lemma exists_pushforward_mu_section_at_idempotent {K : Type u} [Field K]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    (n : ℕ) (hn0 : n ≠ 0) (ζL : L) (hζL : ζL ^ n = 1) (e : L ⊗[K] L) (he2 : e * e = e) :
    ∃ (W : (Spec (.of K)).Etale)
      (u₀ : (Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.obj W)
      (s₀ : (((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
        ((Spec (.of L)).smallEtaleMu n)).obj.obj (op W)),
      ∀ χ : L →ₐ[K] SeparableClosure K,
        (((Additive.toMul (pushforwardMuEvalPt L n W u₀ χ s₀) :
          rootsOfUnity n (SeparableClosure K)) : (SeparableClosure K)ˣ) : SeparableClosure K) =
          Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K L (SeparableClosure K)) χ
            (fun _ _ ↦ Commute.all _ _) (e * (ζL ⊗ₜ[K] (1 : L)) + (1 - e)) := by
  let Ksep := SeparableClosure K; let Φ := Scheme.pointSmallEtale (specGeomPoint K Ksep)
  let pL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (crHAV (algebraMap K L))
  let E₁ := (pL.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n)
  have _ : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L Ksep
  have _ : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have _ : Algebra.FinitePresentation K L :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have _ : Algebra.Etale K L := ⟨inferInstance, inferInstance⟩
  have _ : Etale pL :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let e_pb : Spec (.of (L ⊗[K] L)) ≅ (pL.smallEtaleBaseChange.obj (etMkAV pL)).left :=
    (pullbackSpecIso K L L).symm ≪≫
      (Comma.leftIso (pL.smallEtaleBaseChangeCompForgetIso.app (etMkAV pL))).symm
  let s_ten : L ⊗[K] L := e * (ζL ⊗ₜ[K] (1 : L)) + (1 - e)
  have hs_n : s_ten ^ n = 1 := by
    rw [idempotent_mul_add_pow he2 (ζL ⊗ₜ[K] (1 : L)) n]
    have hpow : (ζL ⊗ₜ[K] (1 : L) : L ⊗[K] L) ^ n = 1 := by
      have h1 : ∀ k : ℕ, (ζL ⊗ₜ[K] (1 : L) : L ⊗[K] L) ^ k = (ζL ^ k) ⊗ₜ[K] (1 : L) := by
        intro k; induction k with
        | zero => simp [Algebra.TensorProduct.one_def]
        | succ r ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
      rw [h1 n, hζL]; simp [Algebra.TensorProduct.one_def]
    exact hpow.symm ▸ idempotent_mul_one_add_sub e
  let u_ten : rootsOfUnity n (L ⊗[K] L) :=
    ⟨{ val := s_ten, inv := s_ten ^ (n - 1)
       val_inv := by rw [← pow_succ', Nat.sub_one_add_one hn0, hs_n]
       inv_val := by rw [← pow_succ, Nat.sub_one_add_one hn0, hs_n] },
     (mem_rootsOfUnity' n _).mpr hs_n⟩
  let ringIso : CommRingCat.of (L ⊗[K] L) ⟶ Γ((pL.smallEtaleBaseChange.obj (etMkAV pL)).left, ⊤) :=
    (Scheme.ΓSpecIso (.of (L ⊗[K] L))).inv ≫ e_pb.inv.appTop
  let s₀ : E₁.obj.obj (op (etMkAV pL)) := Additive.ofMul (restrictRootsOfUnity ringIso.hom n u_ten)
  let u₀ : Φ.fiber.obj (etMkAV pL) := Over.homMk (Spec.map (crHAV (algebraMap L Ksep))) (by
    change Spec.map (crHAV (algebraMap L Ksep)) ≫ Spec.map (crHAV (algebraMap K L)) =
      specGeomPoint K Ksep
    rw [← Spec.map_comp, specGeomPoint_def]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
      (IsScalarTower.algebraMap_apply K L Ksep c).symm)))
  refine ⟨etMkAV pL, u₀, s₀, fun χ ↦ ?_⟩
  let ι₀ := IsScalarTower.toAlgHom K L Ksep
  let φAlg : CommRingCat.of (L ⊗[K] L) ⟶ CommRingCat.of Ksep :=
    crHAV (Algebra.TensorProduct.lift ι₀ χ (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hSpec : Spec.map φAlg = pushforwardMuPt L (etMkAV pL) u₀ χ ≫ e_pb.inv := by
    let eC := Comma.leftIso (pL.smallEtaleBaseChangeCompForgetIso.app (etMkAV pL))
    apply (cancel_mono e_pb.hom).mp
    refine ((cancel_mono eC.hom).mp ?_).trans
      (((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e_pb.inv_hom_id).trans (Category.comp_id _))).symm)
    have hL : (Spec.map φAlg ≫ e_pb.hom) ≫ eC.hom =
        Spec.map φAlg ≫ (pullbackSpecIso K L L).inv :=
      (Category.assoc _ _ _).trans <| congrArg (Spec.map φAlg ≫ ·) <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) eC.inv_hom_id).trans (Category.comp_id _)
    have hR : pushforwardMuPt L (etMkAV pL) u₀ χ ≫ eC.hom =
        pullback.lift u₀.left (Spec.map (crHAV χ.toRingHom)) (by
          have hu := overWAV u₀
          change u₀.left ≫ Spec.map (crHAV (algebraMap K L)) =
            Spec.map (crHAV χ.toRingHom) ≫ Spec.map (crHAV (algebraMap K L))
          rw [← Spec.map_comp]
          exact hu.trans (by
            rw [specGeomPoint_def]
            exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
              (χ.commutes c).symm)))) :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) eC.inv_hom_id).trans (Category.comp_id _)
    refine hL.trans ((pullback.hom_ext ?_ ?_).trans hR.symm)
    · refine (Category.assoc _ _ _).trans <|
        (congrArg (Spec.map φAlg ≫ ·) (pullbackSpecIso_inv_fst K L L)).trans <|
          ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext
            (RingHom.ext fun a ↦ by
              change Algebra.TensorProduct.lift ι₀ χ (fun _ _ ↦ Commute.all _ _)
                (a ⊗ₜ[K] (1 : L)) = algebraMap L Ksep a
              rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl)))).trans
            (pullback.lift_fst _ _ _).symm
    · exact (Category.assoc _ _ _).trans <|
        (congrArg (Spec.map φAlg ≫ ·) (pullbackSpecIso_inv_snd K L L)).trans <|
          ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext
            (RingHom.ext fun a ↦ by
              change Algebra.TensorProduct.lift ι₀ χ (fun _ _ ↦ Commute.all _ _)
                ((1 : L) ⊗ₜ[K] a) = χ a
              rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul])))).trans
            (pullback.lift_snd _ _ _).symm
  have hcomp_s : ringIso ≫ (pushforwardMuPt L (etMkAV pL) u₀ χ).appTop ≫
      (Scheme.ΓSpecIso (.of Ksep)).hom = φAlg := by
    have h2 : (Scheme.ΓSpecIso (.of (L ⊗[K] L))).inv ≫
          (Spec.map φAlg).appTop ≫ (Scheme.ΓSpecIso (.of Ksep)).hom = φAlg := by
      rw [Scheme.ΓSpecIso_naturality φAlg, ← assoc, Iso.inv_hom_id, id_comp]
    exact ((Category.assoc _ _ _).trans <|
      congrArg ((Scheme.ΓSpecIso (.of (L ⊗[K] L))).inv ≫ ·) <|
        ((Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ (Scheme.ΓSpecIso (.of Ksep)).hom)
            ((Scheme.Hom.comp_appTop (pushforwardMuPt L (etMkAV pL) u₀ χ) e_pb.inv).symm.trans
              (congrArg Scheme.Hom.appTop hSpec.symm)))).trans h2
  exact restrictRootsOfUnity_comp_val ringIso
    ((pushforwardMuPt L (etMkAV pL) u₀ χ).appTop ≫ (Scheme.ΓSpecIso (.of Ksep)).hom)
    φAlg hcomp_s n u_ten

private lemma exists_hom_pushforward_mu_hits {Ω K : Type u} [Field Ω] [IsAlgClosed Ω] [Field K]
    [Algebra Ω K] (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    (G : EtShAV (Spec (.of K))) (n : ℕ) (hn : IsUnit (n : Ω))
    (m : galoisStalk K (SeparableClosure K) G) (hm_kill : n • m = 0)
    (hm_fix : ∀ σ ∈ L.fixingSubgroup, σ • m = m) :
    ∃ ψ : ((Spec.map (crHAV (algebraMap K L))).smallEtalePushforward AbAV.{u}).obj
        ((Spec (.of L)).smallEtaleMu n) ⟶ G,
      ∃ ξ, ((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).sheafFiber.map ψ).hom
        ξ = m := by
  classical
  let Ksep := SeparableClosure K; let Φ := Scheme.pointSmallEtale (specGeomPoint K Ksep)
  let pL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (crHAV (algebraMap K L))
  let E₁ := (pL.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have _ : NeZero n := ⟨hn0⟩; have _ : NeZero (n : Ω) := ⟨hn.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  let ζK : Ksep := algebraMap Ω Ksep ζ
  have hζK : IsPrimitiveRoot ζK n := hζ.map_of_injective (algebraMap Ω Ksep).injective
  let logMu : Additive (rootsOfUnity n Ksep) →+ ZMod n := rootsOfUnityLog hn0 hζK
  have hlog_ζ : logMu (Additive.ofMul ⟨Units.mk0 ζK (hζK.ne_zero hn0),
      (mem_rootsOfUnity' n _).mpr hζK.pow_eq_one⟩) = 1 := rootsOfUnityLog_prim hn0 hζK
  let extOf (χ : L →ₐ[K] Ksep) : Gal(Ksep/K) :=
    AlgEquiv.ofBijective (χ.liftNormal Ksep) (AlgHom.normal_bijective K Ksep Ksep _)
  have hext_eq (χ : L →ₐ[K] Ksep) (x : L) : extOf χ x = χ x := χ.liftNormal_commutes Ksep x
  obtain ⟨ψ, hψ_eval⟩ := exists_hom_pushforward_mu_eval L G n hn hn0 hζ m hm_kill hm_fix
  obtain ⟨e, he2, he1, he0⟩ := exists_separable_tensor_idempotent (K := K) (L := L) (Ksep := Ksep)
  let ζL : L := algebraMap K L (algebraMap Ω K ζ)
  have hζL : ζL ^ n = 1 := by rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one]
  obtain ⟨W, u₀, s₀, hev_s0⟩ := exists_pushforward_mu_section_at_idempotent L n hn0 ζL hζL e he2
  refine ⟨ψ, (Φ.toPresheafFiber W u₀ E₁.obj).hom s₀, ?_⟩
  rw [hψ_eval W u₀ s₀]
  let ι₀ := IsScalarTower.toAlgHom K L Ksep
  have hEvalHom (φ : L ⊗[K] L →+* Ksep) (a : Ksep) (h1 : φ e = 1) (h2 : φ (ζL ⊗ₜ[K] (1 : L)) = a) :
      φ (e * (ζL ⊗ₜ[K] (1 : L)) + (1 - e)) = a :=
    idempotent_eval_eq φ φ.map_add φ.map_mul φ.map_one h1 h2
  have hEvalZero (φ : L ⊗[K] L →+* Ksep) (h0 : φ e = 0) :
      φ (e * (ζL ⊗ₜ[K] (1 : L)) + (1 - e)) = 1 :=
    idempotent_eval_zero φ φ.map_add φ.map_mul φ.map_one h0
  rw [Finset.sum_eq_single ι₀]
  · have h1 : pushforwardMuEvalPt L n W u₀ ι₀ s₀ =
        Additive.ofMul ⟨Units.mk0 ζK (hζK.ne_zero hn0),
        (mem_rootsOfUnity' n _).mpr hζK.pow_eq_one⟩ := by
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      refine (hev_s0 ι₀).trans (hEvalHom
        (Algebra.TensorProduct.lift ι₀ ι₀ (fun _ _ ↦ Commute.all _ _)).toRingHom ζK he1 ?_)
      change ι₀ ζL * ι₀ (1 : L) = ζK
      rw [map_one, mul_one]
      exact (IsScalarTower.algebraMap_apply K L Ksep (algebraMap Ω K ζ)).symm.trans
        (IsScalarTower.algebraMap_apply Ω K Ksep ζ).symm
    have hfix1 : extOf ι₀ • m = m := hm_fix _ <| by
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx; exact hext_eq ι₀ ⟨x, hx⟩
    rw [h1, hlog_ζ, hfix1]
    by_cases hn1 : n = 1
    · subst hn1
      rw [show (1 : ZMod 1) = 0 from Subsingleton.elim _ _, ZMod.val_zero, zero_smul]
      exact ((one_smul ℕ m).symm.trans hm_kill).symm
    · have _ : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hn0) (Ne.symm hn1)⟩
      rw [ZMod.val_one, one_smul]
  · intro χ _ hχ
    have h0 : pushforwardMuEvalPt L n W u₀ χ s₀ = 0 := by
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      exact (hev_s0 χ).trans (hEvalZero
        (Algebra.TensorProduct.lift ι₀ χ (fun _ _ ↦ Commute.all _ _)).toRingHom (he0 χ hχ))
    rw [h0, map_zero, ZMod.val_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ ι₀) h

private lemma genericPointHom_comp_isoSpec_hom (U : Scheme.{u}) [IsIntegral U] [IsAffine U] :
    genericPointHom U ≫ U.isoSpec.hom = Spec.map (U.germToFunctionField ⊤) := by
  change U.fromSpecStalk (genericPoint U) ≫ U.toSpecΓ = Spec.map (U.germToFunctionField ⊤)
  exact U.fromSpecStalk_toSpecΓ (genericPoint U)

private lemma isDedekindDomain_globalSections_of_smooth_affine_curve (Ω : Type u) [Field Ω]
    {U : Scheme.{u}} [U.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))] [IsIntegral U] [IsAffine U] :
    IsDedekindDomain Γ(U, ⊤) := by
  let R := Γ(U, ⊤)
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of Ω))
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U⟩
  rw [isDedekindDomain_iff_isDiscreteValuationRing_atPrime]
  refine ⟨inferInstance, fun P hP0 hP ↦ ?_⟩
  let xP : Spec Γ(U, ⊤) := ⟨P, hP⟩; let x : U := U.isoSpec.inv xP
  have hx_ne : x ≠ genericPoint U := fun h ↦ hP0 <| by
    have hgen : IsGenericPoint xP Set.univ := by
      let hHomeo := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso U.isoSpec)
      have hxP : hHomeo (genericPoint U) = xP := by
        rw [← h]; exact (Scheme.Hom.comp_apply U.isoSpec.inv U.isoSpec.hom xP).symm.trans
          (by rw [Iso.inv_hom_id]; rfl)
      change closure {xP} = Set.univ
      rw [← hxP, ← Set.image_singleton, ← hHomeo.image_closure, genericPoint_spec U,
        Set.image_univ, Homeomorph.range_coe]
    have hle : P ≤ ⊥ :=
      (PrimeSpectrum.le_iff_specializes xP ⟨⊥, Ideal.isPrime_bot⟩).mpr
        (hgen.specializes (Set.mem_univ _))
    exact le_bot_iff.mp hle
  have hdim : topologicalKrullDim U = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (U ↘ Spec (.of Ω))
  have hco : Order.coheight x = 1 :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim.le).mpr hx_ne
  have _ : IsDiscreteValuationRing (U.presheaf.stalk x) :=
    isDiscreteValuationRing_stalk_of_smooth Ω ⟨x, hco⟩
  let eR : Localization.AtPrime P ≃+* U.presheaf.stalk x :=
    (StructureSheaf.stalkIso R xP).toRingEquiv.trans
      (asIso (U.isoSpec.inv.stalkMap xP)).symm.commRingCatIsoToRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eR.symm

private lemma isRegularLocalRing_stalk_spec_dedekind (A : Type u) [CommRing A] [IsDedekindDomain A]
    (v : Spec (.of A)) : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk v) := by
  let p : PrimeSpectrum A := v
  have hregAt (P : Ideal A) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
    by_cases hP : P = ⊥
    · subst hP
      have hpc : (⊥ : Ideal A).primeCompl = A⁰ := by
        ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
      have _ : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
        change IsLocalization A⁰ _; rw [← hpc]; infer_instance
      have hf : IsField (Localization.AtPrime (⊥ : Ideal A)) :=
        IsFractionRing.isDomain_iff_isField (R := A) (K := Localization.AtPrime (⊥ : Ideal A)).mp
          inferInstance
      let _ : Field (Localization.AtPrime (⊥ : Ideal A)) := hf.toField
      infer_instance
    · have _ : IsDiscreteValuationRing (Localization.AtPrime P) :=
        (isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mp inferInstance).2 P hP inferInstance
      infer_instance
  have _ : p.asIdeal.IsPrime := p.isPrime
  have _ : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hregAt p.asIdeal
  exact IsRegularLocalRing.of_ringEquiv (StructureSheaf.stalkIso A p).toRingEquiv

private lemma smooth_integralClosure_curve (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {U : Scheme.{u}} [U.Over (Spec (.of Ω))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))]
    [IsIntegral U] [IsAffine U] (L : IntermediateField U.functionField
      (SeparableClosure U.functionField)) [FiniteDimensional U.functionField L] :
    let S := integralClosure Γ(U, ⊤) L
    let π : Spec (.of S) ⟶ U := Spec.map (crHAV (algebraMap Γ(U, ⊤) S)) ≫ U.isoSpec.inv
    IsFinite π ∧ SmoothOfRelativeDimension 1 (π ≫ (U ↘ Spec (.of Ω))) := by
  let K := U.functionField; let R := Γ(U, ⊤); let S := integralClosure R L
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of Ω))
  have _ : Algebra.IsSeparable K L :=
    Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
  have _ : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen U ⊤ (isAffineOpen_top U)
  have _ : IsDedekindDomain R := isDedekindDomain_globalSections_of_smooth_affine_curve Ω
  have _ : Module.Finite R S := IsIntegralClosure.finite R K L S
  have _ : IsDedekindDomain S := integralClosure.isDedekindDomain R K L
  have _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr fun a b hab ↦
    IsFractionRing.injective R K ((algebraMap K L).injective <| by
      rw [← IsScalarTower.algebraMap_apply R K L a, ← IsScalarTower.algebraMap_apply R K L b,
        IsScalarTower.algebraMap_apply R S L a, IsScalarTower.algebraMap_apply R S L b, hab])
  let V : Scheme.{u} := Spec (.of S)
  let π : V ⟶ U := Spec.map (crHAV (algebraMap R S)) ≫ U.isoSpec.inv
  have hfin : IsFinite π := by
    have _ : IsFinite (Spec.map (crHAV (algebraMap R S))) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    infer_instance
  let _ : V.Over (Spec (.of Ω)) := ⟨π ≫ (U ↘ Spec (.of Ω))⟩
  have _ : LocallyOfFiniteType (V ↘ Spec (.of Ω)) := by
    change LocallyOfFiniteType (π ≫ (U ↘ Spec (.of Ω))); infer_instance
  have _ : ∀ v : V, IsRegularLocalRing (V.presheaf.stalk v) :=
    isRegularLocalRing_stalk_spec_dedekind S
  have _ : Smooth (V ↘ Spec (.of Ω)) := (V ↘ Spec (.of Ω)).smooth_of_isRegularLocalRing_stalk
  have hsm : SmoothOfRelativeDimension 1 (V ↘ Spec (.of Ω)) := by
    refine smoothOfRelativeDimension_of_topologicalKrullDim_eq (V ↘ Spec (.of Ω)) ?_
    have hRdim : ringKrullDim R = 1 :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := R)).symm.trans <|
        ((TopCat.homeoOfIso
          (Scheme.forgetToTop.mapIso U.isoSpec)).isHomeomorph.topologicalKrullDim_eq.symm.trans
            (topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := 1) (U ↘ Spec (.of Ω))))
    have hSdim : ringKrullDim S = 1 :=
      (ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R) (S := S)).trans hRdim
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := S)).trans hSdim
  exact ⟨hfin, hsm⟩

private lemma spec_fractionRing_genericPoint_iso (A F : Type u) [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] :
    ∃ e : Spec (Spec (.of A)).functionField ≅ Spec (.of F),
      e.hom ≫ Spec.map (crHAV (algebraMap A F)) = genericPointHom (Spec (.of A)) := by
  let V : Scheme.{u} := Spec (.of A)
  let _ : Algebra A V.functionField :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ V.germToFunctionField ⊤).hom.toAlgebra
  have _ : IsFractionRing A V.functionField := by
    have _ : IsFractionRing Γ(V, ⊤) V.functionField :=
      functionField_isFractionRing_of_isAffineOpen V ⊤ (isAffineOpen_top V)
    exact IsFractionRing.of_ringEquiv_left (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
      fun _ ↦ rfl
  let eF_ring : F ≃+* V.functionField :=
    (IsLocalization.algEquiv A⁰ F V.functionField).toRingEquiv
  let eF_iso : CommRingCat.of F ≅ V.functionField :=
    { hom := CommRingCat.ofHom eF_ring.toRingHom
      inv := CommRingCat.ofHom eF_ring.symm.toRingHom
      hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun x ↦ eF_ring.symm_apply_apply x)
      inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x ↦ eF_ring.apply_symm_apply x) }
  let eF : Spec V.functionField ≅ Spec (.of F) := Scheme.Spec.mapIso eF_iso.op
  refine ⟨eF, ?_⟩
  apply (cancel_mono V.isoSpec.hom).mp
  rw [genericPointHom_comp_isoSpec_hom V, assoc]
  have hAlg : (Scheme.ΓSpecIso (.of A)).hom ≫ crHAV (algebraMap A F) ≫ eF_iso.hom =
      V.germToFunctionField ⊤ := by
    refine CommRingCat.hom_ext (RingHom.ext fun g ↦ ?_)
    have hcomm : eF_ring (algebraMap A F ((Scheme.ΓSpecIso (.of A)).hom g)) =
        algebraMap A V.functionField ((Scheme.ΓSpecIso (.of A)).hom g) :=
      (IsLocalization.algEquiv A⁰ F V.functionField).commutes _
    refine hcomm.trans ?_
    change ((Scheme.ΓSpecIso (.of A)).inv ≫ V.germToFunctionField ⊤).hom
      ((Scheme.ΓSpecIso (.of A)).hom.hom g) = (V.germToFunctionField ⊤).hom g
    rw [CommRingCat.hom_comp, RingHom.comp_apply,
      show (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom g) = g from
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).hom_inv_id g]
  have hSpec := congrArg Spec.map hAlg
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_hom (.of A)] at hSpec
  exact hSpec

private lemma finiteCover_pushforward_mu_H2_subsingleton (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {U : Scheme.{u}} [U.Over (Spec (.of Ω))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))]
    [IsIntegral U] [IsAffine U] (L : IntermediateField U.functionField
      (SeparableClosure U.functionField))
    [FiniteDimensional U.functionField L] (n : ℕ) (hn : IsUnit (n : Ω)) :
    Subsingleton ((((genericPointHom U).smallEtalePushforward AbAV.{u}).obj
      (((Spec.map (crHAV (algebraMap U.functionField L))).smallEtalePushforward AbAV.{u}).obj
        ((Spec (.of L)).smallEtaleMu n))).H 2) := by
  let j := genericPointHom U; let K := U.functionField; let R := Γ(U, ⊤)
  let jP := j.smallEtalePushforward AbAV.{u}
  let S := integralClosure R L; let V : Scheme.{u} := Spec (.of S)
  let π : V ⟶ U := Spec.map (crHAV (algebraMap R S)) ≫ U.isoSpec.inv
  let _ : V.Over (Spec (.of Ω)) := ⟨π ≫ (U ↘ Spec (.of Ω))⟩
  have ⟨hfin, hsm⟩ := smooth_integralClosure_curve Ω (U := U) L
  have _ : IsFinite π := hfin; have _ : SmoothOfRelativeDimension 1 (V ↘ Spec (.of Ω)) := hsm
  have _ : Algebra.IsSeparable K L :=
    Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
  have _ : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen U ⊤ (isAffineOpen_top U)
  have _ : IsDedekindDomain R := isDedekindDomain_globalSections_of_smooth_affine_curve Ω
  have _ : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  let pL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (crHAV (algebraMap K L))
  let jV : Spec (.of L) ⟶ V := Spec.map (crHAV (algebraMap S L))
  have hsq : jV ≫ π = pL ≫ j := by
    apply (cancel_mono U.isoSpec.hom).mp
    dsimp only [jV, π, pL, j]
    rw [assoc, assoc, Iso.inv_hom_id, comp_id, assoc, genericPointHom_comp_isoSpec_hom U,
      ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    change algebraMap S L (algebraMap R S r) = algebraMap K L (algebraMap R K r)
    rw [← IsScalarTower.algebraMap_apply R S L r, ← IsScalarTower.algebraMap_apply R K L r]
  have hVmu : Subsingleton ((V.smallEtaleMu n).H 2) :=
    affineCurve_smallEtaleH_mu_subsingleton_of_ge_two Ω V n hn (le_refl 2)
  have hVjV : Subsingleton ((((genericPointHom V).smallEtalePushforward AbAV.{u}).obj
      (((genericPointHom V).smallEtalePullback AbAV.{u}).obj (V.smallEtaleMu n))).H 2) :=
    (curve_smallEtaleH_subsingleton_iff_pushforward_genericPoint Ω (V.smallEtaleMu n)
      (le_refl 2)).mp hVmu
  obtain ⟨eL, hje⟩ := spec_fractionRing_genericPoint_iso S L
  let eMuL : (Spec V.functionField).smallEtaleMu n ≅
      (eL.hom.smallEtalePullback AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n) :=
    (pullbackMuIsoOfOverAlgClosed eL.hom (jV ≫ (V ↘ Spec (.of Ω))) n hn).symm
  let eMuV : ((genericPointHom V).smallEtalePullback AbAV.{u}).obj (V.smallEtaleMu n) ≅
      (Spec V.functionField).smallEtaleMu n :=
    pullbackMuIsoOfOverAlgClosed (genericPointHom V) (V ↘ Spec (.of Ω)) n hn
  let eMu : (jV.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n) ≅
      ((genericPointHom V).smallEtalePushforward AbAV.{u}).obj
        (((genericPointHom V).smallEtalePullback AbAV.{u}).obj (V.smallEtaleMu n)) :=
    (jV.smallEtalePushforward AbAV.{u}).mapIso
        (isoPushforwardPullbackOfSchemeIso eL ((Spec (.of L)).smallEtaleMu n)).symm ≪≫
      ((pushforwardCompIso eL.hom jV).symm ≪≫
        eqToIso (congrArg (fun f : Spec V.functionField ⟶ V ↦ f.smallEtalePushforward AbAV.{u})
          hje)).app _ ≪≫
      ((genericPointHom V).smallEtalePushforward AbAV.{u}).mapIso (eMuL.symm ≪≫ eMuV.symm)
  have hJV_H2 : Subsingleton (((jV.smallEtalePushforward AbAV.{u}).obj
      ((Spec (.of L)).smallEtaleMu n)).H 2) :=
    (sheafHAddEquivOfIso eMu 2).injective.subsingleton
  have hπ_H2 : Subsingleton (((π.smallEtalePushforward AbAV.{u}).obj
      ((jV.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n))).H 2) :=
    (smallEtaleLerayEdge_bijective_of_isZero_higherDirectImage π _ (n := 2) fun m _ ↦
      isZero_higherDirectImage_of_isFinite π _ m).1.subsingleton
  let eComp : jP.obj ((pL.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n)) ≅
      (π.smallEtalePushforward AbAV.{u}).obj
        ((jV.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n)) :=
    ((pushforwardCompIso pL j).symm ≪≫
      eqToIso (congrArg (fun f : Spec (.of L) ⟶ U ↦ f.smallEtalePushforward AbAV.{u})
        hsq.symm) ≪≫
      pushforwardCompIso jV π).app ((Spec (.of L)).smallEtaleMu n)
  exact (sheafHAddEquivOfIso eComp 2).injective.subsingleton

private lemma nsmul_additive_rootsOfUnity_eq_zero {A : Type u} [CommRing A] (n : ℕ)
    (y : Additive (rootsOfUnity n A)) : n • y = 0 := by
  apply Additive.toMul.injective; rw [toMul_nsmul, toMul_zero]
  exact Subtype.ext (Units.ext ((mem_rootsOfUnity' n _).mp y.toMul.2))

private lemma pushforward_biprod_H_subsingleton {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F₁ F₂ : EtShAV X) (n : ℕ)
    (h₁ : Subsingleton (((f.smallEtalePushforward AbAV.{u}).obj F₁).H n))
    (h₂ : Subsingleton (((f.smallEtalePushforward AbAV.{u}).obj F₂).H n)) :
    Subsingleton (((f.smallEtalePushforward AbAV.{u}).obj (F₁ ⊞ F₂)).H n) := by
  let S : ShortComplex (EtShAV X) :=
    ShortComplex.mk (biprod.inl : F₁ ⟶ F₁ ⊞ F₂) (biprod.snd : F₁ ⊞ F₂ ⟶ F₂) biprod.inl_snd
  let sp : ShortComplex.Splitting S :=
    { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd
      id := biprod.total }
  have _ : (f.smallEtalePushforward AbAV.{u}).Additive := ⟨rfl⟩
  exact Sheaf.H.subsingleton_X₂ (sp.map (f.smallEtalePushforward AbAV.{u})).shortExact n h₁ h₂

private lemma pushforward_H2_subsingleton_of_epi_torsion (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {U : Scheme.{u}} [U.Over (Spec (.of Ω))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))]
    [IsIntegral U] [IsAffine U] {E G : EtShAV (Spec U.functionField)} (ψ : E ⟶ G) [Epi ψ]
    {n : ℕ} (hn : n ≠ 0)
    (hE2 : Subsingleton ((((genericPointHom U).smallEtalePushforward AbAV.{u}).obj E).H 2))
    (hEk : ∀ W (x : E.obj.obj W), n • x = 0) :
    Subsingleton ((((genericPointHom U).smallEtalePushforward AbAV.{u}).obj G).H 2) := by
  let j := genericPointHom U; let jP := j.smallEtalePushforward AbAV.{u}
  let ΦU := Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom
  let SE_ψ : ShortComplex (EtShAV (Spec U.functionField)) :=
    ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)
  have hSE_ψ : SE_ψ.ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel SE_ψ (kernelIsKernel ψ))
  have hcomp0 : jP.map (kernel.ι ψ) ≫ jP.map ψ = 0 := by
    rw [← jP.map_comp, kernel.condition, jP.map_zero]
  let Kψ := cokernel (jP.map (kernel.ι ψ))
  let ψ1 := cokernel.desc (jP.map (kernel.ι ψ)) (jP.map ψ) hcomp0
  have _ : Mono ψ1 := by
    refine (Preadditive.mono_iff_cancel_zero _).mpr fun {Z} h1 hh1 ↦ ?_
    let p₁ := pullback.fst h1 (cokernel.π (jP.map (kernel.ι ψ)))
    let p₂ := pullback.snd h1 (cokernel.π (jP.map (kernel.ι ψ)))
    have hp₂0 : p₂ ≫ jP.map ψ = 0 := by
      rw [← cokernel.π_desc (jP.map (kernel.ι ψ)) (jP.map ψ) hcomp0, ← assoc,
        ← pullback.condition, assoc, hh1, Limits.comp_zero]
    have hker : IsLimit (KernelFork.ofι (jP.map (kernel.ι ψ)) hcomp0) := by
      let cL := isLimitOfPreserves jP hSE_ψ.fIsKernel
      let toC {W : EtShAV U} (i : W ⟶ jP.obj E) (hw : i ≫ jP.map ψ = 0) :
          Cone (parallelPair ψ 0 ⋙ jP) :=
        { pt := W
          π :=
            { app := fun k ↦ match k with | .zero => i | .one => (0 : W ⟶ jP.obj G)
              naturality := fun _ _ u ↦ by cases u <;> simp [hw, jP.map_zero] } }
      exact KernelFork.IsLimit.ofι (jP.map (kernel.ι ψ)) hcomp0 (fun i hw ↦ cL.lift (toC i hw))
        (fun i hw ↦ cL.fac (toC i hw) WalkingParallelPair.zero)
        (fun i hw m hm ↦ cL.uniq (toC i hw) m fun k ↦ match k with
          | .zero => hm
          | .one => by
            change m ≫ jP.map (kernel.ι ψ ≫ ψ) = 0
            rw [kernel.condition, jP.map_zero, Limits.comp_zero])
    have hp₁h1 : p₁ ≫ h1 = 0 := by
      have hu : hker.lift (KernelFork.ofι p₂ hp₂0) ≫ jP.map (kernel.ι ψ) = p₂ :=
        hker.fac _ WalkingParallelPair.zero
      rw [pullback.condition]; change p₂ ≫ cokernel.π (jP.map (kernel.ι ψ)) = 0
      rw [← hu, assoc, cokernel.condition, Limits.comp_zero]
    have _ : Epi p₁ := inferInstance
    exact (cancel_epi p₁).mp (hp₁h1.trans (Limits.comp_zero.symm))
  have hC_gen : Subsingleton ((ΦU.sheafFiber (A := AbAV.{u})).obj (cokernel ψ1)) := by
    have _ := epi_genStalk_pushforward_genericPoint U ψ
    have _ : Epi ((ΦU.sheafFiber (A := AbAV.{u})).map ψ1) := by
      have hfac := cA_AV ((ΦU.sheafFiber (A := AbAV.{u})).map)
        (cokernel.π_desc (jP.map (kernel.ι ψ)) (jP.map ψ) hcomp0)
      rw [Functor.map_comp] at hfac; exact epi_of_epi_fac hfac
    have h0 : (ΦU.sheafFiber (A := AbAV.{u})).map (cokernel.π ψ1) = 0 := (cancel_epi _).mp (by
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero])
    have hid : 𝟙 ((ΦU.sheafFiber (A := AbAV.{u})).obj (cokernel ψ1)) = 0 := (cancel_epi
      ((ΦU.sheafFiber (A := AbAV.{u})).map (cokernel.π ψ1))).mp (by simp [h0])
    exact ⟨fun a b ↦ (cH_AV hid a).trans (cH_AV hid b).symm⟩
  have hKψ_tors : ∀ s : (ΦU.sheafFiber (A := AbAV.{u})).obj (jP.obj (kernel ψ)),
      ∃ k : ℕ, 0 < k ∧ k • s = 0 := fun s ↦ by
    obtain ⟨W, φ, t, rfl⟩ := ΦU.toPresheafFiber_jointly_surjective (P := (jP.obj (kernel ψ)).obj) s
    refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    have ht0 : n • t = 0 := by
      let W' := j.smallEtaleBaseChange.op.obj (op W)
      let t' : (kernel ψ).obj.obj W' := t
      have hmono := (AddCommGrpCat.mono_iff_injective ((kernel.ι ψ).hom.app W')).mp inferInstance
      apply hmono; change ((kernel.ι ψ).hom.app W').hom (n • t') = ((kernel.ι ψ).hom.app W').hom 0
      rw [map_nsmul, map_zero]; exact hEk _ _
    change n • (ΦU.toPresheafFiber W φ (jP.obj (kernel ψ)).obj).hom t = 0
    rw [← map_nsmul, ht0, map_zero]
  have hKer3 : Subsingleton ((jP.obj (kernel ψ)).H 3) :=
    curve_smallEtaleH_torsion_subsingleton_of_ge_three Ω (jP.obj (kernel ψ)) hKψ_tors (le_refl 3)
  have hKψ2 : Subsingleton (Kψ.H 2) :=
    Sheaf.H.subsingleton_X₃ (cokernelSequence_shortExact (jP.map (kernel.ι ψ))) 2 3 rfl hE2 hKer3
  exact Sheaf.H.subsingleton_X₂ (cokernelSequence_shortExact ψ1) 2 hKψ2
    (subsingleton_H_succ_of_isZero_genericStalk Ω (cokernel ψ1) hC_gen 1)

/-- **Artin–Grothendieck affine curve vanishing theorem** (SGA 4 IX, XIV): for every smooth affine
integral curve `U` over an algebraically closed field `Ω`, every `IsUnit (ℓ : Ω)`, every abelian
étale sheaf `F` on `U` whose geometric generic stalk is finite and `ℓ`-power torsion, and every
`q ≥ 2`, `H^q_ét(U, F) = 0`. -/
theorem affineCurve_smallEtaleH_subsingleton_of_ge_two (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {U : Scheme.{u}} [U.Over (Spec (.of Ω))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))]
    [IsIntegral U] [IsAffine U] (ℓ : ℕ) (hℓ : IsUnit (ℓ : Ω))
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (hfin : Finite (((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint
      (genericPoint U)).hom).sheafFiber (A := AddCommGrpCat.{u})).obj F))
    (htors : ∀ s : ((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint
      (genericPoint U)).hom).sheafFiber (A := AddCommGrpCat.{u})).obj F,
      ∃ k : ℕ, ℓ ^ k • s = 0)
    {q : ℕ} (hq : 2 ≤ q) : Subsingleton (F.H q) := by
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; simp at hℓ
  rcases lt_or_eq_of_le hq with hgt | rfl
  · exact curve_smallEtaleH_torsion_subsingleton_of_ge_three Ω F
      (fun s ↦ let ⟨k, hk⟩ := htors s; ⟨ℓ ^ k, pow_pos (Nat.pos_of_ne_zero hℓ0) k, hk⟩)
      (by omega)
  classical
  let j := genericPointHom U; let K := U.functionField; let Ksep := SeparableClosure K
  let G : EtShAV (Spec K) := (j.smallEtalePullback AbAV.{u}).obj F
  let jP := j.smallEtalePushforward AbAV.{u}
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of Ω))
  let ΦU := Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint (genericPoint U)).hom
  let ΦK := Scheme.pointSmallEtale (specGeomPoint K Ksep)
  let Ω₃ := AlgebraicClosure Ksep
  let g1 : Scheme.GeometricPoint U := Scheme.GeometricPoint.ofPoint (genericPoint U)
  let g2 : Scheme.GeometricPoint U := ⟨Ksep, specGeomPoint K Ksep ≫ j⟩
  let g3 : Scheme.GeometricPoint U := ⟨Ω₃, Spec.map (crHAV (algebraMap Ksep Ω₃)) ≫ g2.hom⟩
  have hg3_pt : (Scheme.SpecToEquivOfField Ω₃ U g3.hom).1 = genericPoint U := by
    change g3.hom (closedPoint Ω₃) = genericPoint U
    change j (specGeomPoint K Ksep (Spec.map (crHAV (algebraMap Ksep Ω₃)) (closedPoint Ω₃))) = _
    rw [Subsingleton.elim (specGeomPoint K Ksep _) (closedPoint K)]
    exact @Scheme.fromSpecStalk_closedPoint U (genericPoint U)
  let ρ₃ : CommRingCat.of (U.residueField (genericPoint U)) ⟶ CommRingCat.of Ω₃ :=
    (U.residueFieldCongr hg3_pt).inv ≫ (Scheme.SpecToEquivOfField Ω₃ U g3.hom).2
  let _ : Algebra (U.residueField (genericPoint U)) Ω₃ := ρ₃.hom.toAlgebra
  let liftΩ : SeparableClosure (U.residueField (genericPoint U)) →ₐ[U.residueField
      (genericPoint U)] Ω₃ := IsAlgClosed.lift
  have hcong_all : ∀ {x y : U} (h : x = y), Spec.map (U.residueFieldCongr h).inv ≫
      U.fromSpecResidueField y = U.fromSpecResidueField x := by rintro _ _ rfl; simp
  let m1 : g3 ⟶ g1 := ⟨Spec.map (crHAV liftΩ.toRingHom), by
    have hcomp : Spec.map (crHAV liftΩ.toRingHom) ≫ g1.hom =
        Spec.map ρ₃ ≫ U.fromSpecResidueField (genericPoint U) := by
      rw [Scheme.GeometricPoint.ofPoint_hom, ← Spec.map_comp_assoc]; congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun a ↦ liftΩ.commutes a)
    rw [hcomp]; dsimp only [ρ₃]; rw [Spec.map_comp, assoc, hcong_all hg3_pt]
    exact (Scheme.SpecToEquivOfField Ω₃ U).symm_apply_apply g3.hom⟩
  let m2 : g3 ⟶ g2 := ⟨Spec.map (crHAV (algebraMap Ksep Ω₃)), rfl⟩
  have _ := Scheme.GeometricPoint.isIso_toPointFunctor_map m1
  have _ := Scheme.GeometricPoint.isIso_toPointFunctor_map m2
  let f1 := ((Scheme.GeometricPoint.toPointFunctor U).map m1).sheafFiber.app F
  let f2 := ((Scheme.GeometricPoint.toPointFunctor U).map m2).sheafFiber.app F
  have hf1 : IsIso f1 := ⟨⟨(inv ((Scheme.GeometricPoint.toPointFunctor U).map m1)).sheafFiber.app F,
    by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      IsIso.inv_hom_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app],
    by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      IsIso.hom_inv_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app]⟩⟩
  have hf2 : IsIso f2 := ⟨⟨(inv ((Scheme.GeometricPoint.toPointFunctor U).map m2)).sheafFiber.app F,
    by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      IsIso.inv_hom_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app],
    by rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      IsIso.hom_inv_id, GrothendieckTopology.Point.Hom.sheafFiber_id, NatTrans.id_app]⟩⟩
  let eF_G := (j.smallEtalePullbackStalkIso (specGeomPoint K Ksep) AbAV.{u}).app F
  let eSt : ((ΦU.sheafFiber (A := AbAV.{u})).obj F) ≅ ((ΦK.sheafFiber (A := AbAV.{u})).obj G) :=
    (@asIso _ _ _ _ f1 hf1) ≪≫ (@asIso _ _ _ _ f2 hf2).symm ≪≫ eF_G.symm
  have _ : Finite (galoisStalk K Ksep G) := Finite.of_equiv _ eSt.addCommGroupIsoToAddEquiv.toEquiv
  have hM_tors : ∀ m : galoisStalk K Ksep G, ∃ k : ℕ, ℓ ^ k • m = 0 := fun m ↦ by
    obtain ⟨k, hk⟩ := htors (eSt.inv.hom m)
    refine ⟨k, ?_⟩
    have h := congrArg eSt.hom.hom hk
    rw [map_nsmul, map_zero] at h
    exact (congrArg (ℓ ^ k • ·) (cH_AV eSt.inv_hom_id m).symm).trans h
  let _ : Fintype (galoisStalk K Ksep G) := Fintype.ofFinite _
  let N : ℕ := Finset.univ.sup fun m : galoisStalk K Ksep G ↦ (hM_tors m).choose
  have hN_kill (m : galoisStalk K Ksep G) : ℓ ^ N • m = 0 := by
    have hle : (hM_tors m).choose ≤ N :=
      Finset.le_sup (f := fun x : galoisStalk K Ksep G ↦ (hM_tors x).choose) (Finset.mem_univ m)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, mul_nsmul, (hM_tors m).choose_spec, smul_zero]
  have hE_ex (m : galoisStalk K Ksep G) :
      ∃ E : IntermediateField K Ksep, FiniteDimensional K E ∧
        ∀ σ ∈ E.fixingSubgroup, σ • m = m := by
    have hnhds := (continuousSMul_iff_stabilizer_isOpen.mp
      (instContinuousSMulGaloisStalk K Ksep G) m).mem_nhds
      (MulAction.stabilizer Gal(Ksep/K) m).one_mem
    rw [krullTopology_mem_nhds_one_iff] at hnhds
    obtain ⟨E, hEfin, hEsub⟩ := hnhds
    exact ⟨E, hEfin, fun σ hσ ↦ hEsub hσ⟩
  let L : IntermediateField K Ksep := ⨆ m : galoisStalk K Ksep G, (hE_ex m).choose
  have _ : FiniteDimensional K L := by
    have hsup : L = Finset.univ.sup fun m : galoisStalk K Ksep G ↦ (hE_ex m).choose := by
      simp [L, Finset.sup_eq_iSup]
    rw [hsup]
    refine Finset.induction_on (s := (Finset.univ : Finset (galoisStalk K Ksep G))) ?_ ?_
    · rw [Finset.sup_empty]; infer_instance
    · intro a s _ ih
      rw [Finset.sup_insert]
      have _ := (hE_ex a).choose_spec.1; have _ := ih; infer_instance
  have hL_fix (m : galoisStalk K Ksep G) : ∀ σ ∈ L.fixingSubgroup, σ • m = m := fun σ hσ ↦
    (hE_ex m).choose_spec.2 σ (IntermediateField.fixingSubgroup_antitone (le_iSup _ m) hσ)
  let pL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (crHAV (algebraMap K L))
  let n := ℓ ^ N; have hn : IsUnit (n : Ω) := by exact_mod_cast hℓ.pow N
  let E₁ := (pL.smallEtalePushforward AbAV.{u}).obj ((Spec (.of L)).smallEtaleMu n)
  have hE1_H2 : Subsingleton ((jP.obj E₁).H 2) :=
    finiteCover_pushforward_mu_H2_subsingleton Ω L n hn
  have hE1_kill (W : (Spec (.of K)).Etaleᵒᵖ) (x : E₁.obj.obj W) : n • x = 0 :=
    nsmul_additive_rootsOfUnity_eq_zero n x
  have hInd (l : List (galoisStalk K Ksep G)) :
      ∃ (E : EtShAV (Spec K)) (ψ : E ⟶ G),
        Subsingleton ((jP.obj E).H 2) ∧ (∀ W (x : E.obj.obj W), n • x = 0) ∧
        ∀ m ∈ l, ∃ ξ, ((ΦK.sheafFiber (A := AbAV.{u})).map ψ).hom ξ = m := by
    induction l with
    | nil =>
      refine ⟨0, 0, ?_, fun W x ↦ ?_, fun _ h ↦ absurd h List.not_mem_nil⟩
      · exact TauCeti.subsingleton_ext_of_isZero_right _ (jP.map_isZero (Limits.isZero_zero _)) 2
      · have h0 : IsZero ((0 : EtShAV (Spec K)).obj.obj W) :=
          (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj W).map_isZero (Limits.isZero_zero _)
        have hid : 𝟙 ((0 : EtShAV (Spec K)).obj.obj W) = 0 := h0.eq_of_src _ _
        exact (cH_AV hid (n • x)).trans (cH_AV hid 0).symm
    | cons m tl ih =>
      obtain ⟨E', ψ', hE'2, hE'k, hE'h⟩ := ih
      obtain ⟨ψ₁, ξ₁, hξ₁⟩ := exists_hom_pushforward_mu_hits L G n hn m (hN_kill m) (hL_fix m)
      refine ⟨E₁ ⊞ E', biprod.desc ψ₁ ψ',
        pushforward_biprod_H_subsingleton j E₁ E' 2 hE1_H2 hE'2, fun W x ↦ ?_, fun a ha ↦ ?_⟩
      · have h1 : ((biprod.fst : E₁ ⊞ E' ⟶ E₁).hom.app W).hom (n • x) = 0 := by
          rw [map_nsmul]; exact hE1_kill W _
        have h2 : ((biprod.snd : E₁ ⊞ E' ⟶ E').hom.app W).hom (n • x) = 0 := by
          rw [map_nsmul]; exact hE'k W _
        let f₁ : E₁ ⊞ E' ⟶ E₁ ⊞ E' := (biprod.fst : E₁ ⊞ E' ⟶ E₁) ≫ biprod.inl
        let f₂ : E₁ ⊞ E' ⟶ E₁ ⊞ E' := (biprod.snd : E₁ ⊞ E' ⟶ E') ≫ biprod.inr
        have hid : ((f₁ + f₂).hom.app W).hom (n • x) = n • x := by
          have ht : f₁ + f₂ = 𝟙 (E₁ ⊞ E') := biprod.total
          rw [ht]; rfl
        rw [← hid, show (f₁ + f₂).hom = f₁.hom + f₂.hom from (sheafToPresheaf _ _).map_add,
          NatTrans.app_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply]
        change ((biprod.inl : E₁ ⟶ E₁ ⊞ E').hom.app W).hom
          (((biprod.fst : E₁ ⊞ E' ⟶ E₁).hom.app W).hom (n • x)) +
          ((biprod.inr : E' ⟶ E₁ ⊞ E').hom.app W).hom
            (((biprod.snd : E₁ ⊞ E' ⟶ E').hom.app W).hom (n • x)) = 0
        rw [h1, h2, map_zero, map_zero, add_zero]
      · rcases List.mem_cons.mp ha with rfl | htl
        · refine ⟨((ΦK.sheafFiber (A := AbAV.{u})).map biprod.inl).hom ξ₁, ?_⟩
          rw [← cAp_AV, ← Functor.map_comp, biprod.inl_desc]; exact hξ₁
        · obtain ⟨ξ', hξ'⟩ := hE'h a htl
          refine ⟨((ΦK.sheafFiber (A := AbAV.{u})).map biprod.inr).hom ξ', ?_⟩
          rw [← cAp_AV, ← Functor.map_comp, biprod.inr_desc]; exact hξ'
  obtain ⟨E, ψ, hE2, hEk, hEh⟩ := hInd Finset.univ.toList
  have _ : Epi ψ := by
    have hsurj : Function.Surjective ((ΦK.sheafFiber (A := AbAV.{u})).map ψ).hom :=
      fun m : galoisStalk K Ksep G ↦ hEh m (Finset.mem_toList.mpr (Finset.mem_univ m))
    have hcons : ∀ p : (ObjectProperty.ofObj fun _ : Unit ↦ ΦK).FullSubcategory,
        Epi ((p.obj.sheafFiber (A := AbAV.{u})).map ψ) := by
      rintro ⟨_, ⟨⟩⟩; exact (AddCommGrpCat.epi_iff_surjective _).mpr hsurj
    exact ((isConservative_specGeomPoint K Ksep).jointlyReflectEpimorphisms AbAV.{u}).epi ψ
  have hjG2 : Subsingleton ((jP.obj G).H 2) :=
    pushforward_H2_subsingleton_of_epi_torsion Ω ψ (pow_ne_zero N hℓ0) hE2 hEk
  exact (curve_smallEtaleH_subsingleton_iff_pushforward_genericPoint Ω F (le_refl 2)).mpr hjG2

end PaperLib.AlgebraicGeometry.Cohomology.Etale
