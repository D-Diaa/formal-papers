/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveAffineVanishing
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveEtaleModel
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveFiniteAcyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveGmVanishing
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveHilbertPullback
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveJetCalculus
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurvePicardDivisible
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurvePointPurity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveTorsionVanishing
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.RingTheory.RegularLocalRing.Basic

/-! # Étale Cohomology of Algebraic Curves: Vanishing, Trace, Frobenius, and Purity

Establishes the small-étale cohomology theorems for smooth algebraic curves over an algebraically
closed field `Ω` (SGA 4 IX, XIV; Milne, *Étale Cohomology*, Ch. V):

1. For smooth proper integral curves `C / Ω` and `IsUnit (n : Ω)`: vanishing `H^q_ét(C, μ_n) = 0`
   for `q ≥ 3`, `H¹_ét(C, μ_n) ≃+ Pic(C)[n]`, the canonical trace isomorphism
   `projCurveTraceEquiv : H²_ét(C, μ_n) ≃+ ℤ/nℤ`, its degree-`f` pullback formula for finite
   dominant morphisms, semilinear automorphism invariance on `H²_ét(C, μ_n)`, and explicit
   cyclotomic-twist equivariance on `H²_ét(C, (ℤ/nℤ)_C)` matching the arithmetic (`s⁻¹`, weight
   `-2`) and geometric (`s`, weight `+2`) Frobenius sign convention.
2. Artin–Grothendieck affine curve vanishing `H^q_ét(U, F) = 0` (`q ≥ 2`) for smooth affine
   integral curves `U / Ω` and étale sheaves `F` with finite `ℓ`-power torsion generic stalk
   (re-exported from `CurveAffineVanishing`).
3. Closed-point cohomological purity `H^q_x(C, μ_n) = 0` (`q ≠ 2`), `H²_x(C, μ_n) ≃+ ℤ/nℤ`, and
   the punctured-curve Gysin exact sequence (re-exported from `CurvePointPurity`).
4. Closed ground witnesses (`ℙ¹_Ω`, `𝔸¹_Ω`, `𝔾_{m,Ω}`) and drop-one-hypothesis sharpness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory TauCeti.Topology
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Proper Curve Vanishing, Trace Isomorphism, Degree Pullback, and Frobenius -/

section ProperCurveVanishingAndTrace

/-- Pushforward morphism `A_{Y_ét} ⟶ f_{*,ét} A_{X_ét}` for constant small-étale sheaves. -/
@[expose] def smallEtaleConstPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) :
    (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶
      (f.smallEtalePushforward AddCommGrpCat.{u}).obj
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) :=
  ((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _).symm
    (Functor.whiskerLeft f.smallEtaleBaseChange.op
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)))

/-- Contravariant étale cohomology pullback `f^* : H^q_ét(Y, A) →+ H^q_ét(X, A)` for constant
sheaves. -/
@[expose] def smallEtaleConstCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : AddCommGrpCat.{u}) (q : ℕ) :
    ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A).H q →+
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A).H q :=
  smallEtaleSheafCohomologyPullback f (smallEtaleConstPushHom f A) q

/-- If `n` is invertible in `Ω`, then `n` is invertible in the global sections of any `Ω`-scheme. -/
theorem isUnit_nat_globalSections {Ω : Type u} [Field Ω] {X : Scheme.{u}}
    [X.Over (Spec (.of Ω))] {n : ℕ} (hn : IsUnit (n : Ω)) : IsUnit (n : Γ(X, ⊤)) := by
  have h := hn.map ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (X ↘ Spec (.of Ω)).appTop).hom
  simpa only [map_natCast] using h

private lemma smallEtalePowHom_eq_nsmul (X : Scheme.{u}) (n : ℕ) :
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
          (k • 𝟙 X.smallEtaleGm).hom + (𝟙 X.smallEtaleGm : X.smallEtaleGm ⟶ X.smallEtaleGm).hom from
          (sheafToPresheaf _ _).map_add,
        NatTrans.app_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih, succ_nsmul]; rfl
  rw [hns]; apply Additive.toMul.injective
  rw [toMul_ofMul]; exact (toMul_nsmul (α := Γ(U.unop.left, ⊤)ˣ) n u).symm

private lemma sheafH_map_nsmul {X : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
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

private lemma map_smallEtalePowHom_eq_nsmul (X : Scheme.{u}) (n q : ℕ) (x : X.smallEtaleGm.H q) :
    Sheaf.H.map (X.smallEtalePowHom n) q x = n • x := by
  rw [smallEtalePowHom_eq_nsmul, sheafH_map_nsmul, Sheaf.H.map_id_apply]

/-- **Vanishing above degree `2` for `μ_n` on smooth proper curves**: `H^q_ét(C, μ_n) = 0` for
every `q ≥ 3`, smooth proper integral curve `C / Ω`, and `IsUnit (n : Ω)`. -/
theorem projCurve_smallEtaleH_mu_subsingleton_of_ge_three (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] {n : ℕ} (hn : IsUnit (n : Ω))
    {q : ℕ} (hq : 3 ≤ q) : Subsingleton ((C.smallEtaleMu n).H q) := by
  have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
  have _ : QuasiSeparatedSpace C :=
    (quasiSeparated_iff_quasiSeparatedSpace (C ↘ Spec (.of Ω))).mp inferInstance
  have hSE := Scheme.shortExact_smallEtaleKummerShortComplex C n (isUnit_nat_globalSections hn)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact Sheaf.H.subsingleton_X₁ hSE (r + 2) (r + 3) rfl
    (curve_smallEtaleH_Gm_subsingleton_of_ge_two Ω (U := C) (by omega))
    (curve_smallEtaleH_Gm_subsingleton_of_ge_two Ω (U := C) (by omega))

private lemma globalSections_surjective_of_proper_curve {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] :
    Function.Surjective ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (C ↘ Spec (.of Ω)).appTop).hom := by
  have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
  have _ : IsNoetherian C := {}
  have _ : C.IsSeparated := ⟨by rw [← Limits.terminal.comp_from (C ↘ Spec (.of Ω))]; infer_instance⟩
  have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have hF : IsFunctionField Ω C.functionField := Scheme.IsCurveOver.isFunctionField
  have hco : ∀ y : C, Order.coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := Ω)
  have hex : ValuativeCriterion.Existence (C ↘ Spec (.of Ω)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (C ↘ Spec (.of Ω)))).1
  intro r
  by_cases hr : r = 0
  · exact ⟨0, by rw [map_zero, hr]⟩
  have hgerminj : Function.Injective (C.germToFunctionField ⊤) := fun a b hab ↦
    C.germToFunctionField_injective ⊤ hab
  set z := C.germToFunctionField ⊤ r
  have hz : z ≠ 0 := fun h0 ↦ hr (hgerminj (h0.trans (map_zero _).symm))
  have hnonneg : (0 : Divisor Ω C.functionField) ≤ Divisor.principal hF (Units.mk0 z hz) := by
    intro P
    obtain ⟨x, hx⟩ := (CodimensionOnePoint.equivPlace hex hco).surjective P
    change 0 ≤ (Divisor.principal hF (Units.mk0 z hz)).coeff P
    rw [Divisor.coeff_principal, ← hx, CodimensionOnePoint.equivPlace_apply,
      CodimensionOnePoint.toPlace_ord]
    exact Scheme.ord_germToFunctionField_nonneg r (TopologicalSpace.Opens.mem_top (x : C))
  have hprinc0 : Divisor.principal hF (Units.mk0 z hz) = 0 :=
    divisor_eq_zero_of_nonneg_of_degree_eq_zero hF hnonneg (Divisor.degree_principal hF _)
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hF isIntegrallyClosedIn_of_isAlgClosed _).mp
    hprinc0
  refine ⟨c, hgerminj ?_⟩
  have hcomp : C.germToFunctionField ⊤
      (((Scheme.ΓSpecIso (.of Ω)).inv ≫ (C ↘ Spec (.of Ω)).appTop).hom c) =
      algebraMap Ω C.functionField c := by
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_apply]; rfl
  exact hcomp.trans hc

/-- The Kummer map `H¹_ét(C, μ_n) →+ Pic(C)` lands in `n`-torsion `Pic(C)[n]`. -/
theorem projCurveH1MuMap_mem_torsionBy {Ω : Type u} [Field Ω] {C : Scheme.{u}}
    [C.Over (Spec (.of Ω))] {n : ℕ} (hn : IsUnit (n : Ω)) (α : (C.smallEtaleMu n).H 1) :
    etaleH1GmEquivPic C (Sheaf.H.map (C.smallEtaleMuToGm n) 1 α) ∈
      AddSubgroup.torsionBy (Additive (LineBundleClass C)) (n : ℤ) := by
  have hSE := Scheme.shortExact_smallEtaleKummerShortComplex C n (isUnit_nat_globalSections hn)
  change (n : ℤ) • etaleH1GmEquivPic C (Sheaf.H.map (C.smallEtaleMuToGm n) 1 α) = 0
  rw [natCast_zsmul, ← map_nsmul, ← map_smallEtalePowHom_eq_nsmul]
  have h0 : Sheaf.H.map (C.smallEtalePowHom n) 1 (Sheaf.H.map (C.smallEtaleMuToGm n) 1 α) = 0 :=
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₂' hSE 1) _).mpr ⟨α, rfl⟩
  rw [h0, map_zero]

/-- Kummer homomorphism `H¹_ét(C, μ_n) →+ Pic(C)[n]`. -/
@[expose] def projCurveH1MuMapHom {Ω : Type u} [Field Ω] (C : Scheme.{u})
    [C.Over (Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    (C.smallEtaleMu n).H 1 →+ AddSubgroup.torsionBy (Additive (LineBundleClass C)) (n : ℤ) :=
  AddMonoidHom.codRestrict ((etaleH1GmEquivPic C).toAddMonoidHom.comp
    (Sheaf.H.map (C.smallEtaleMuToGm n) 1)) _ (projCurveH1MuMap_mem_torsionBy hn)

/-- Bijectivity of `projCurveH1MuMapHom` on a smooth proper integral curve over `Ω`. -/
theorem bijective_projCurveH1MuMapHom (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    Function.Bijective (projCurveH1MuMapHom C n hn) := by
  have hSE := Scheme.shortExact_smallEtaleKummerShortComplex C n (isUnit_nat_globalSections hn)
  have hpow_surj : Function.Surjective (Sheaf.H.map (C.smallEtalePowHom n) 0) := fun x ↦ by
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    let u := (C.smallEtaleGmH0AddEquiv x).toMul
    obtain ⟨c, hc⟩ := globalSections_surjective_of_proper_curve (Ω := Ω) C u.val
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn0)
    let r := ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (C ↘ Spec (.of Ω)).appTop).hom d
    have hrn : r ^ n = u.val := by
      change (((Scheme.ΓSpecIso (.of Ω)).inv ≫ (C ↘ Spec (.of Ω)).appTop).hom d) ^ n = u.val
      rw [← map_pow, hd, hc]
    have hru : IsUnit r := (isUnit_pow_iff hn0).mp (hrn.symm ▸ u.isUnit)
    exact ⟨C.smallEtaleGmH0AddEquiv.symm (Additive.ofMul hru.unit), by
      rw [map_smallEtalePowHom_eq_nsmul]
      apply C.smallEtaleGmH0AddEquiv.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply]
      apply Additive.toMul.injective; rw [toMul_nsmul, toMul_ofMul]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hrn])⟩
  refine ⟨fun α₁ α₂ h ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · have h1 : Sheaf.H.map (C.smallEtaleMuToGm n) 1 (α₁ - α₂) = 0 :=
      (etaleH1GmEquivPic C).injective (by
        rw [map_sub, map_sub, map_zero, sub_eq_zero]; exact congrArg Subtype.val h)
    obtain ⟨w, hw⟩ := ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₁' hSE 0 1 rfl) (α₁ - α₂)).mp h1
    obtain ⟨y, rfl⟩ := hpow_surj w
    have hδ0 : Sheaf.H.δ hSE 0 1 rfl (Sheaf.H.map (C.smallEtalePowHom n) 0 y) = 0 :=
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Sheaf.H.longSequence_exact₃' hSE 0 1 rfl) _).mpr ⟨y, rfl⟩
    exact sub_eq_zero.mp (hw.symm.trans hδ0)
  · have ha0 : Sheaf.H.map (C.smallEtalePowHom n) 1 ((etaleH1GmEquivPic C).symm a) = 0 := by
      rw [map_smallEtalePowHom_eq_nsmul]; apply (etaleH1GmEquivPic C).injective
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, ← natCast_zsmul]
      exact ha
    obtain ⟨α, hα⟩ := ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₂' hSE 1) _).mp ha0
    change Sheaf.H.map (C.smallEtaleMuToGm n) 1 α = (etaleH1GmEquivPic C).symm a at hα
    exact ⟨α, Subtype.ext (by
      change etaleH1GmEquivPic C (Sheaf.H.map (C.smallEtaleMuToGm n) 1 α) = a
      rw [hα, AddEquiv.apply_symm_apply])⟩

/-- **Degree-`1` Kummer isomorphism on smooth proper curves**:
`H¹_ét(C, μ_n) ≃+ Pic(C)[n]` for any smooth proper integral curve `C / Ω` and `IsUnit (n : Ω)`. -/
@[expose] def projCurveH1MuEquivPicTorsion (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    (C.smallEtaleMu n).H 1 ≃+ AddSubgroup.torsionBy (Additive (LineBundleClass C)) (n : ℤ) :=
  AddEquiv.ofBijective (projCurveH1MuMapHom C n hn)
    (bijective_projCurveH1MuMapHom Ω C n hn)

private lemma exists_codimOne_residueDegree_one {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] :
    ∃ x₀ : CodimensionOnePoint C, (C ↘ Spec (.of Ω)).residueDegree x₀ = 1 := by
  have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
  have _ : IsNoetherian C := {}
  have _ : C.IsSeparated := ⟨by rw [← Limits.terminal.comp_from (C ↘ Spec (.of Ω))]; infer_instance⟩
  have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have hF : IsFunctionField Ω C.functionField := Scheme.IsCurveOver.isFunctionField
  have hco : ∀ y : C, Order.coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := Ω)
  have hex : ValuativeCriterion.Existence (C ↘ Spec (.of Ω)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (C ↘ Spec (.of Ω)))).1
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ isAlgebraic_zero)
  have hdiv : Divisor.principal hF (Units.mk0 t ht0) ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hF isIntegrallyClosedIn_of_isAlgClosed _).mp h0
    exact ht (by
      rw [← show algebraMap Ω C.functionField c = t from hc]; exact isAlgebraic_algebraMap c)
  obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.mpr hdiv
  let x₀ := (CodimensionOnePoint.equivPlace hex hco).symm P
  refine ⟨x₀, ?_⟩
  rw [← C.toPlace_degree_eq_residueDegree (k := Ω) x₀,
    ← CodimensionOnePoint.equivPlace_apply hex hco x₀,
    (CodimensionOnePoint.equivPlace hex hco).apply_symm_apply P]
  exact P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF

/-- The degree-`1` Kummer connecting homomorphism `δ : H¹_ét(X, 𝔾_m) →+ H²_ét(X, μ_n)`. -/
@[expose] def smallEtaleKummerDeltaOne {X : Scheme.{u}} (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    X.smallEtaleGm.H 1 →+ (X.smallEtaleMu n).H 2 :=
  Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex X n hn) 1 2 rfl

/-- Surjectivity of the Kummer connecting homomorphism `δ : H¹_ét(C, 𝔾_m) →+ H²_ét(C, μ_n)`. -/
theorem kummerDelta_one_surjective {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    Function.Surjective (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn)) :=
  fun α ↦ by
    have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
    have _ : QuasiSeparatedSpace C :=
      (quasiSeparated_iff_quasiSeparatedSpace (C ↘ Spec (.of Ω))).mp inferInstance
    have _ : Subsingleton ((C.smallEtaleKummerShortComplex n).X₂.H 2) :=
      curve_smallEtaleH_Gm_subsingleton_of_ge_two Ω (U := C) le_rfl
    exact ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₁'
        (Scheme.shortExact_smallEtaleKummerShortComplex C n (isUnit_nat_globalSections hn))
        1 2 rfl) α).mp (Subsingleton.elim _ _)

/-- Surjectivity of divisor degree modulo `n` on `H¹_ét(C, 𝔾_m) ≃+ Pic(C)`. -/
theorem eulerDegreeMod_surjective {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) :
    have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
    have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
      isDiscreteValuationRing_stalk_of_smooth Ω
    have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
    have _ : Fact (∀ y : C, Order.coheight y ≤ 1) :=
      ⟨Scheme.IsCurveOver.coheight_le_one (k := Ω)⟩
    have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
      finiteDimensional_cohomology_one_trivial_of_isProper Ω
        (topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of Ω)))
    Function.Surjective (((Int.castAddHom (ZMod n)).comp
      (LineBundleClass.eulerDegreeHom Ω C)).comp (etaleH1GmEquivPic C).toAddMonoidHom) := by
  intro _ _ _ _ _ z
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
  have _ : IsNoetherian C := {}
  obtain ⟨x₀, hx₀⟩ := exists_codimOne_residueDegree_one (Ω := Ω) C
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨a, ha⟩ := SchemeWeilDivisor.eulerDegreeHom_surjective Ω hx₀ k
  exact ⟨(etaleH1GmEquivPic C).symm a, by simp [ha]⟩

/-- Equality of kernels of the Kummer connecting homomorphism and degree modulo `n` on
`H¹_ét(C, 𝔾_m)` (both equal `n · H¹_ét(C, 𝔾_m)` by `n`-divisibility of `Pic⁰(C)`). -/
theorem ker_kummerDelta_eq_ker_eulerDegreeMod {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
    have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
      isDiscreteValuationRing_stalk_of_smooth Ω
    have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
    have _ : Fact (∀ y : C, Order.coheight y ≤ 1) :=
      ⟨Scheme.IsCurveOver.coheight_le_one (k := Ω)⟩
    have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
      finiteDimensional_cohomology_one_trivial_of_isProper Ω
        (topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of Ω)))
    (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn)).ker =
      (((Int.castAddHom (ZMod n)).comp
        (LineBundleClass.eulerDegreeHom Ω C)).comp (etaleH1GmEquivPic C).toAddMonoidHom).ker := by
  intro _ _ _ _ _
  have hkerδ : (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn)).ker =
      (nsmulAddMonoidHom (α := C.smallEtaleGm.H 1) n).range := by
    ext x
    have hex := (ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₃'
        (Scheme.shortExact_smallEtaleKummerShortComplex C n (isUnit_nat_globalSections hn))
        1 2 rfl) x
    refine hex.trans (exists_congr fun y ↦ ?_)
    exact ⟨fun h ↦ (map_smallEtalePowHom_eq_nsmul C n 1 y).symm.trans h,
      fun h ↦ (map_smallEtalePowHom_eq_nsmul C n 1 y).trans h⟩
  have hkerdeg : (((Int.castAddHom (ZMod n)).comp
        (LineBundleClass.eulerDegreeHom Ω C)).comp (etaleH1GmEquivPic C).toAddMonoidHom).ker =
      (nsmulAddMonoidHom (α := C.smallEtaleGm.H 1) n).range := by
    have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
    have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
    have _ : IsNoetherian C := {}
    obtain ⟨x₀, hx₀⟩ := exists_codimOne_residueDegree_one (Ω := Ω) C
    ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, Int.coe_castAddHom, nsmulAddMonoidHom_apply]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hx
      obtain ⟨b, hb⟩ := SchemeWeilDivisor.eulerDegreeHom_surjective Ω hx₀ k
      let d : Additive (LineBundleClass C) := etaleH1GmEquivPic C x - n • b
      have hd0 : d ∈ LineBundleClass.picZero Ω C := by
        rw [LineBundleClass.mem_picZero_iff, ← LineBundleClass.eulerDegreeHom_apply]
        simp only [d, map_sub, map_nsmul, nsmul_eq_mul, hb, hk, sub_self]
      obtain ⟨⟨c, hc⟩, hnc⟩ := picZero_nsmul_surjective C n hn ⟨d, hd0⟩
      refine ⟨(etaleH1GmEquivPic C).symm (b + c), (etaleH1GmEquivPic C).injective ?_⟩
      rw [map_nsmul, AddEquiv.apply_symm_apply, smul_add,
        show n • c = d from congrArg Subtype.val hnc]
      dsimp only [d]; abel
    · rw [← hy, map_nsmul, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul]
  exact hkerδ.trans hkerdeg.symm

/-- **Canonical trace isomorphism `H²_ét(C, μ_n) ≃+ ℤ/nℤ`** on a smooth proper integral curve
`C / Ω` for `IsUnit (n : Ω)`, induced by the Kummer connecting homomorphism and divisor degree. -/
@[expose] def projCurveTraceEquiv (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    (C.smallEtaleMu n).H 2 ≃+ ZMod n :=
  have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
  have _ : Fact (∀ y : C, Order.coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := Ω)⟩
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_isProper Ω
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of Ω)))
  ((QuotientAddGroup.quotientKerEquivOfSurjective
      (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn))
      (kummerDelta_one_surjective C n hn)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq
      (ker_kummerDelta_eq_ker_eulerDegreeMod C n hn))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (((Int.castAddHom (ZMod n)).comp
        (LineBundleClass.eulerDegreeHom Ω C)).comp (etaleH1GmEquivPic C).toAddMonoidHom)
      (eulerDegreeMod_surjective C n))

/-- Characterization of `projCurveTraceEquiv` on the Kummer connecting homomorphism
`δ : H¹_ét(C, 𝔾_m) →+ H²_ét(C, μ_n)`. -/
@[simp] theorem projCurveTraceEquiv_kummerDelta (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω))
    (x : C.smallEtaleGm.H 1) :
    projCurveTraceEquiv Ω C n hn
        (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn) x) =
      (LineBundleClass.eulerDegree Ω (etaleH1GmEquivPic C x).toMul : ZMod n) := by
  dsimp only [projCurveTraceEquiv, AddEquiv.trans_apply]
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective
      (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn))
      (kummerDelta_one_surjective C n hn)).symm
      (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn) x) =
      QuotientAddGroup.mk x :=
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (kummerDelta_one_surjective C n hn)).injective (by rw [AddEquiv.apply_symm_apply]; rfl)
  rw [h1, QuotientAddGroup.quotientAddEquivOfEq_mk,
    QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk]
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Int.coe_castAddHom,
    LineBundleClass.eulerDegreeHom_apply]

private lemma valuationRing_stalk_of_smooth_curve {Ω : Type u} [Field Ω] (C : Scheme.{u})
    [IsIntegral C] [C.Over (Spec (.of Ω))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
    (y : C) : ValuationRing (C.presheaf.stalk y) := by
  have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have hdim : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of Ω))
  by_cases hy : y = genericPoint C
  · subst hy; exact ValuationRing.of_field _
  · have hco : Order.coheight y = 1 :=
      (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim.le).mpr hy
    have _ : IsDiscreteValuationRing (C.presheaf.stalk (⟨y, hco⟩ : CodimensionOnePoint C)) :=
      isDiscreteValuationRing_stalk_of_smooth Ω ⟨y, hco⟩
    exact inferInstance

/-- **Degree pullback formula for the curve trace isomorphism**: for any finite dominant
`Ω`-morphism `f : C' ⟶ C` of smooth proper integral curves over `Ω`,
`tr(f^* α) = [K(C') : K(C)] · tr(α)` in `ℤ/nℤ`. -/
theorem projCurveTraceEquiv_pullback_of_isDominant (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {C₁ C₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral C₂] [Scheme.Over C₁ (Spec (.of Ω))]
    [Scheme.Over C₂ (Spec (.of Ω))] [IsProper (C₁ ↘ Spec (.of Ω))] [IsProper (C₂ ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C₁ ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C₂ ↘ Spec (.of Ω))]
    (f : C₂ ⟶ C₁) [f.IsOver (Spec (.of Ω))] [IsFinite f] [IsDominant f]
    (n : ℕ) (hn : IsUnit (n : Ω)) (α : (C₁.smallEtaleMu n).H 2) :
    projCurveTraceEquiv Ω C₂ n hn (smallEtaleMuCohomologyPullback f n 2 α) =
      (Module.finrank f.functionFieldMap.hom.fieldRange C₂.functionField : ZMod n) *
        projCurveTraceEquiv Ω C₁ n hn α := by
  obtain ⟨x, rfl⟩ := kummerDelta_one_surjective C₁ n hn α
  rw [show smallEtaleMuCohomologyPullback f n 2
      (smallEtaleKummerDeltaOne (X := C₁) n (isUnit_nat_globalSections hn) x) =
      smallEtaleKummerDeltaOne (X := C₂) n (isUnit_nat_globalSections hn)
        (smallEtaleGmCohomologyPullback f 1 x) from
      kummerBrauerDelta_pullback f n (isUnit_nat_globalSections hn)
        (isUnit_nat_globalSections hn) x,
    projCurveTraceEquiv_kummerDelta, projCurveTraceEquiv_kummerDelta, etaleH1GmEquivPic_pullback,
    toMul_ofMul]
  have _ : Smooth (C₁ ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C₁ ↘ Spec (.of Ω))
  have _ : Smooth (C₂ ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C₂ ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian (C₁ ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian (C₂ ↘ Spec (.of Ω))
  have _ : C₁.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C₁
  have _ : C₂.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C₂
  have _ : ∀ y : CodimensionOnePoint C₁, IsDiscreteValuationRing (C₁.presheaf.stalk (y : C₁)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have _ : ∀ y : CodimensionOnePoint C₂, IsDiscreteValuationRing (C₂.presheaf.stalk (y : C₂)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have _ : ∀ y : C₁, ValuationRing (C₁.presheaf.stalk y) :=
    valuationRing_stalk_of_smooth_curve (Ω := Ω) C₁
  have _ : (InvertibleSheaf.trivial C₁).obj.IsFiniteType :=
    let F : SheafOfModules C₁.ringCatSheaf := (InvertibleSheaf.trivial C₁).obj
    inferInstanceAs F.IsFiniteType
  have _ : (InvertibleSheaf.trivial C₂).obj.IsFiniteType :=
    let F : SheafOfModules C₂.ringCatSheaf := (InvertibleSheaf.trivial C₂).obj
    inferInstanceAs F.IsFiniteType
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₁).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 0
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₁).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 1
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₂).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 0
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₂).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 1
  rw [LineBundleClass.eulerDegree_pullback_of_isDominant Ω f, Int.cast_mul, Int.cast_natCast]

private def twistCurve (C : Scheme.{u}) : Scheme.{u} := C

/-- **Semilinear automorphism invariance of the curve trace isomorphism**: any scheme automorphism
`φ : C ≅ C` lying over `Spec.map σ` for a field automorphism `σ : Ω ≃+* Ω` preserves
`projCurveTraceEquiv` on `H²_ét(C, μ_n)`. -/
theorem projCurveTraceEquiv_semilinearAut (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
    (σ : Ω ≃+* Ω) (φ : C ≅ C)
    (hφ : φ.hom ≫ (C ↘ Spec (.of Ω)) =
      (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    (n : ℕ) (hn : IsUnit (n : Ω)) (α : (C.smallEtaleMu n).H 2) :
    projCurveTraceEquiv Ω C n hn (smallEtaleMuCohomologyPullback φ.hom n 2 α) =
      projCurveTraceEquiv Ω C n hn α := by
  obtain ⟨x, rfl⟩ := kummerDelta_one_surjective C n hn α
  rw [show smallEtaleMuCohomologyPullback φ.hom n 2
      (smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn) x) =
      smallEtaleKummerDeltaOne (X := C) n (isUnit_nat_globalSections hn)
        (smallEtaleGmCohomologyPullback φ.hom 1 x) from
      kummerBrauerDelta_pullback φ.hom n (isUnit_nat_globalSections hn)
        (isUnit_nat_globalSections hn) x,
    projCurveTraceEquiv_kummerDelta, projCurveTraceEquiv_kummerDelta, etaleH1GmEquivPic_pullback,
    toMul_ofMul]
  let Cσ : Scheme.{u} := twistCurve C
  let sIso : Spec (.of Ω) ≅ Spec (.of Ω) :=
    { hom := Spec.map (CommRingCat.ofHom σ.toRingHom)
      inv := Spec.map (CommRingCat.ofHom σ.symm.toRingHom)
      hom_inv_id := by rw [← Spec.map_comp]; exact (Spec.map_id _).symm ▸ congrArg Spec.map (by
        ext a; exact σ.apply_symm_apply a)
      inv_hom_id := by rw [← Spec.map_comp]; exact (Spec.map_id _).symm ▸ congrArg Spec.map (by
        ext a; exact σ.symm_apply_apply a) }
  let _ : Cσ.Over (Spec (.of Ω)) := ⟨(C ↘ Spec (.of Ω)) ≫ sIso.hom⟩
  have _ : IsIso sIso.hom := sIso.isIso_hom
  have _ : IsIntegral Cσ := ‹IsIntegral C›
  have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian Cσ := ‹IsLocallyNoetherian C›
  have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
  have _ : IsNoetherian C := {}
  have _ : IsNoetherian Cσ := ‹IsNoetherian C›
  have _ : IsProper (Cσ ↘ Spec (.of Ω)) := by
    change IsProper ((C ↘ Spec (.of Ω)) ≫ sIso.hom); infer_instance
  have _ : Smooth (Cσ ↘ Spec (.of Ω)) := by
    change Smooth ((C ↘ Spec (.of Ω)) ≫ sIso.hom)
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have _ : SmoothOfRelativeDimension 1 (Cσ ↘ Spec (.of Ω)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq (Cσ ↘ Spec (.of Ω))
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of Ω)))
  have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
  have _ : Cσ.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω Cσ
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have _ : ∀ y : CodimensionOnePoint Cσ, IsDiscreteValuationRing (Cσ.presheaf.stalk (y : Cσ)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have _ : ∀ y : C, ValuationRing (C.presheaf.stalk y) :=
    valuationRing_stalk_of_smooth_curve (Ω := Ω) C
  have _ : (InvertibleSheaf.trivial C).obj.IsFiniteType :=
    let F : SheafOfModules C.ringCatSheaf := (InvertibleSheaf.trivial C).obj
    inferInstanceAs F.IsFiniteType
  have _ : (InvertibleSheaf.trivial Cσ).obj.IsFiniteType :=
    let F : SheafOfModules Cσ.ringCatSheaf := (InvertibleSheaf.trivial Cσ).obj
    inferInstanceAs F.IsFiniteType
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 0
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 1
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Cσ).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 0
  have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Cσ).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver Ω _ 1
  let g : Cσ ⟶ C := φ.hom
  have _ : g.IsOver (Spec (.of Ω)) := ⟨hφ⟩
  have _ : IsIso g := inferInstanceAs (IsIso φ.hom)
  have _ : IsFinite g := inferInstance
  have _ : IsDominant g := inferInstance
  have hfin1 : Module.finrank g.functionFieldMap.hom.fieldRange Cσ.functionField = 1 := by
    have hbij : Function.Bijective g.functionFieldMap.hom :=
      (ConcreteCategory.isIso_iff_bijective g.functionFieldMap).mp inferInstance
    rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
    exact ⟨Subtype.val_injective, fun z ↦
      let ⟨w, hw⟩ := hbij.2 z; ⟨⟨z, w, hw⟩, rfl⟩⟩
  have hdeg_pb : LineBundleClass.eulerDegree Ω (X := Cσ) (LineBundleClass.pullback g
      (etaleH1GmEquivPic C x).toMul) =
      LineBundleClass.eulerDegree Ω (etaleH1GmEquivPic C x).toMul := by
    rw [LineBundleClass.eulerDegree_pullback_of_isDominant Ω g, hfin1, Nat.cast_one, one_mul]
  have hdeg_eq (b : LineBundleClass C) :
      LineBundleClass.eulerDegree Ω (X := Cσ) b = LineBundleClass.eulerDegree Ω (X := C) b := by
    have hco : ∀ y : C, Order.coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := Ω)
    have hcoσ : ∀ y : Cσ, Order.coheight y ≤ 1 := hco
    obtain ⟨D, rfl⟩ := SchemeWeilDivisor.toLineBundleClass_surjective hco b
    rw [LineBundleClass.eulerDegree_toLineBundleClass Ω hco D]
    change LineBundleClass.eulerDegree Ω (X := Cσ)
      (SchemeWeilDivisor.toLineBundleClass (X := Cσ) hcoσ D) = _
    rw [LineBundleClass.eulerDegree_toLineBundleClass Ω (X := Cσ) hcoσ D]
    change SchemeWeilDivisor.relativeDegree ((C ↘ Spec (.of Ω)) ≫ sIso.hom) D =
      SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of Ω)) D
    rw [SchemeWeilDivisor.relativeDegree_comp, SchemeWeilDivisor.relativeDegree_apply,
      WeilDivisor.weightedDegree_apply]
    simp only [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, Nat.cast_one, one_mul]
  exact congrArg (Int.cast : ℤ → ZMod n)
    ((hdeg_eq (LineBundleClass.pullback g (etaleH1GmEquivPic C x).toMul)).symm.trans hdeg_pb)

private lemma mod_nsmul_rootsOfUnity {Ω : Type u} [Field Ω] {n : ℕ}
    (ζ : rootsOfUnity n Ω) (r : ℕ) :
    (r % n) • Additive.ofMul ζ = r • Additive.ofMul ζ := by
  have hnζ : n • Additive.ofMul ζ = 0 := by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul, toMul_zero]
    exact Subtype.ext (Units.ext ((mem_rootsOfUnity' n _).mp ζ.2))
  conv_rhs => rw [← Nat.div_add_mod r n]
  rw [add_nsmul, mul_nsmul, hnζ, smul_zero, zero_add]

/-- Underlying additive homomorphism `ULift (ZMod n) →+ Additive (rootsOfUnity n Ω)` sending `k` to
`k.val • ζ`. -/
@[expose] def zmodToRootsOfUnityHom {Ω : Type u} [Field Ω] {n : ℕ} (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) : ULift.{u} (ZMod n) →+ Additive (rootsOfUnity n Ω) where
  toFun k := k.down.val • Additive.ofMul ζ
  map_zero' := by
    have _ : NeZero n := ⟨by rintro rfl; simp at hn⟩
    change (0 : ZMod n).val • Additive.ofMul ζ = 0
    rw [ZMod.val_zero, zero_smul]
  map_add' a b := by
    have _ : NeZero n := ⟨by rintro rfl; simp at hn⟩
    change (a.down + b.down).val • Additive.ofMul ζ = _
    rw [ZMod.val_add, mod_nsmul_rootsOfUnity, add_nsmul]

/-- Isomorphism `ULift (ZMod n) ≃+ Additive (rootsOfUnity n Ω)` induced by a primitive `n`-th root
`ζ`. -/
@[expose] def zmodEquivRootsOfUnity {Ω : Type u} [Field Ω] {n : ℕ} (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n) :
    ULift.{u} (ZMod n) ≃+ Additive (rootsOfUnity n Ω) :=
  AddEquiv.ofBijective (zmodToRootsOfUnityHom hn ζ)
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨k⟩ hk ↦ by
      have _ : NeZero n := ⟨by rintro rfl; simp at hn⟩
      have hpow : ((ζ : Ωˣ) : Ω) ^ k.val = 1 := by
        have h3 := congrArg (fun a : Additive (rootsOfUnity n Ω) ↦ ((a.toMul : Ωˣ) : Ω)) hk
        simpa only [zmodToRootsOfUnityHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_nsmul,
          toMul_ofMul, toMul_zero, Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val,
          Units.val_one] using h3
      have hdvd : n ∣ k.val := hζ.dvd_of_pow_eq_one k.val hpow
      exact congrArg ULift.up
        ((ZMod.natCast_zmod_val k).symm.trans ((ZMod.natCast_eq_zero_iff k.val n).mpr hdvd)),
      fun u ↦ by
        have _ : NeZero n := ⟨by rintro rfl; simp at hn⟩
        obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp u.toMul.2)
        refine ⟨⟨(m : ZMod n)⟩, Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
        change ((((m : ZMod n).val • Additive.ofMul ζ).toMul : Ωˣ) : Ω) = _
        rw [ZMod.val_natCast, mod_nsmul_rootsOfUnity, toMul_nsmul, toMul_ofMul,
          Subgroup.coe_pow, Units.val_pow_eq_pow_val, hm]⟩

/-- Evaluation of `zmodEquivRootsOfUnity` on natural-number classes. -/
theorem zmodEquivRootsOfUnity_natCast {Ω : Type u} [Field Ω] {n : ℕ} (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n) (r : ℕ) :
    zmodEquivRootsOfUnity hn ζ hζ ⟨(r : ZMod n)⟩ = r • Additive.ofMul ζ := by
  have _ : NeZero n := ⟨by rintro rfl; simp at hn⟩
  change (r : ZMod n).val • Additive.ofMul ζ = r • Additive.ofMul ζ
  rw [ZMod.val_natCast, mod_nsmul_rootsOfUnity]

/-- Constant-sheaf trivialization `(ℤ/nℤ)_{C_ét} ≅ μ_{n,C_ét}` determined by a primitive `n`-th
root of unity `ζ : rootsOfUnity n Ω` over an algebraically closed field `Ω`. -/
@[expose] def constantZModIsoSmallEtaleMu {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C : Scheme.{u}} (π : C ⟶ Spec (.of Ω)) {n : ℕ} (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n) :
    (constantSheaf C.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod n))) ≅
      C.smallEtaleMu n :=
  have _ : IsSepClosed (IsLocalRing.ResidueField Ω) :=
    curve_isSepClosed_of_isAlgebraic (k := Ω) (K := IsLocalRing.ResidueField Ω)
  have _ : IsIso (smallEtaleMuTensorConstHom π n 1) := isIso_smallEtaleMuTensorConstHom π hn 1
  (constantSheaf C.smallEtaleTopology AddCommGrpCat.{u}).mapIso
      (AddEquiv.toAddCommGrpIso (zmodEquivRootsOfUnity hn ζ hζ)) ≪≫
    asIso (smallEtaleMuTensorConstHom π n 1) ≪≫ smallEtaleMuTensorOneIso C n

/-- **Constant-coefficient curve trace isomorphism `H²_ét(C, (ℤ/nℤ)_C) ≃+ ℤ/nℤ`** attached to a
primitive `n`-th root of unity `ζ ∈ μ_n(Ω)`. -/
@[expose] def projCurveConstantTraceEquiv (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n) :
    ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod n)))).H 2 ≃+
      ZMod n :=
  let e := constantZModIsoSmallEtaleMu (C ↘ Spec (.of Ω)) hn ζ hζ
  let eH : ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{u}).obj
      (.of (ULift.{u} (ZMod n)))).H 2 ≃+ (C.smallEtaleMu n).H 2 :=
    { toFun := Sheaf.H.map e.hom 2, invFun := Sheaf.H.map e.inv 2
      left_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := map_add _ }
  eH.trans (projCurveTraceEquiv Ω C n hn)

private lemma constantZModIsoSmallEtaleMu_toSheafify {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C : Scheme.{u}} (π : C ⟶ Spec (.of Ω)) {n : ℕ} (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n)
    (V : C.Etaleᵒᵖ) (r : ℕ) :
    ((constantZModIsoSmallEtaleMu π hn ζ hζ).hom.hom.app V).hom
        (((toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{u} (ZMod n))))).app V).hom (ULift.up (r : ZMod n))) =
      r • Additive.ofMul (restrictRootsOfUnity
        ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (V.unop.hom ≫ π).appTop).hom n ζ) := by
  let J := C.smallEtaleTopology; let A := AddCommGrpCat.{u}
  let P : C.Etaleᵒᵖ ⥤ A := (Functor.const C.Etaleᵒᵖ).obj (.of (ULift.{u} (ZMod n)))
  let e0 : AddCommGrpCat.of (ULift.{u} (ZMod n)) ≅
      AddCommGrpCat.of (Additive (rootsOfUnity n Ω)) :=
    AddEquiv.toAddCommGrpIso (zmodEquivRootsOfUnity hn ζ hζ)
  have hnat1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality J ((Functor.const C.Etaleᵒᵖ).map e0.hom)) V)
    (ULift.up (r : ZMod n) : P.obj V)
  have hnat2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality J (show (Functor.const C.Etaleᵒᵖ).obj
      (.of (muTensorGroup Ω n 1)) ⟶ muTensorPresheaf C n 1 from
      { app W := AddCommGrpCat.ofHom (muTensorGroupMap
          ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (W.unop.hom ≫ π).appTop).hom n 1)
        naturality {_ _} ψ := AddCommGrpCat.hom_ext <| (AddMonoidHom.comp_id _).trans <|
          (congrArg (fun g : CommRingCat.of Ω ⟶ _ ↦ muTensorGroupMap g.hom n 1) (by
            rw [← MorphismProperty.Over.w ψ.unop, Category.assoc, Scheme.Hom.comp_appTop,
              ← Category.assoc]; rfl)).trans (muTensorGroupMap_comp _ _ n 1) })) V)
    (zmodEquivRootsOfUnity hn ζ hζ (ULift.up (r : ZMod n)))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat1 hnat2
  have hcomp : ((smallEtaleMuTensorOneIso C n).hom.hom.app V).hom
      (((toSheafify J (muTensorPresheaf C n 1)).app V).hom
        (muTensorGroupMap ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (V.unop.hom ≫ π).appTop).hom n 1
          (zmodEquivRootsOfUnity hn ζ hζ (ULift.up (r : ZMod n))))) =
      muTensorGroupMap ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (V.unop.hom ≫ π).appTop).hom n 1
        (zmodEquivRootsOfUnity hn ζ hζ (ULift.up (r : ZMod n))) :=
    ConcreteCategory.congr_hom (toSheafify_comp_smallEtaleMuTensorOneIso C n V) _
  have hstep : ((constantZModIsoSmallEtaleMu π hn ζ hζ).hom.hom.app V).hom
      (((toSheafify J P).app V).hom (ULift.up (r : ZMod n))) =
      ((smallEtaleMuTensorOneIso C n).hom.hom.app V).hom
        (((smallEtaleMuTensorConstHom π n 1).hom.app V).hom
          ((((constantSheaf J A).map e0.hom).hom.app V).hom
            (((toSheafify J P).app V).hom (ULift.up (r : ZMod n))))) := rfl
  have hstep1 : (((constantSheaf J A).map e0.hom).hom.app V).hom
      (((toSheafify J P).app V).hom (ULift.up (r : ZMod n))) =
      ((toSheafify J ((Functor.const C.Etaleᵒᵖ).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity n Ω))))).app V).hom
        (zmodEquivRootsOfUnity hn ζ hζ (ULift.up (r : ZMod n))) := hnat1.symm
  have hstep2 : ((smallEtaleMuTensorConstHom π n 1).hom.app V).hom
      (((toSheafify J ((Functor.const C.Etaleᵒᵖ).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity n Ω))))).app V).hom
        (zmodEquivRootsOfUnity hn ζ hζ (ULift.up (r : ZMod n)))) =
      ((toSheafify J (muTensorPresheaf C n 1)).app V).hom
        (muTensorGroupMap ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (V.unop.hom ≫ π).appTop).hom n 1
          (zmodEquivRootsOfUnity hn ζ hζ (ULift.up (r : ZMod n)))) := hnat2.symm
  rw [hstep, hstep1, hstep2]
  refine hcomp.trans ?_
  rw [zmodEquivRootsOfUnity_natCast, map_nsmul]; rfl

private lemma smallEtaleStructPushHom_semilinear_ring {Ω : Type u} [Field Ω]
    {C : Scheme.{u}} (π : C ⟶ Spec (.of Ω)) (σ : Ω ≃+* Ω) (φ : C ≅ C)
    (hφ : φ.hom ≫ π = π ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) (U : C.Etaleᵒᵖ) :
    ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (U.unop.hom ≫ π).appTop ≫
      (smallEtaleStructPushHom φ.hom).hom.app U) =
      CommRingCat.ofHom σ.toRingHom ≫ (Scheme.ΓSpecIso (.of Ω)).inv ≫
        ((φ.hom.smallEtaleBaseChange.obj U.unop).hom ≫ π).appTop := by
  let q := (Comma.leftIso (φ.hom.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom
  let p : (φ.hom.smallEtaleBaseChange.obj U.unop).left ⟶ U.unop.left :=
    q ≫ pullback.fst U.unop.hom φ.hom
  have hpb : (φ.hom.smallEtaleBaseChange.obj U.unop).hom ≫ φ.hom = p ≫ U.unop.hom :=
    ((congrArg (· ≫ φ.hom)
      (CategoryTheory.Over.w (φ.hom.smallEtaleBaseChangeCompForgetIso.hom.app U.unop))).symm.trans
      (Category.assoc q _ φ.hom)).trans <|
      (congrArg (q ≫ ·) (pullback.condition (f := U.unop.hom) (g := φ.hom)).symm).trans
        (Category.assoc q _ U.unop.hom).symm
  have hcomp : p ≫ U.unop.hom ≫ π =
      (φ.hom.smallEtaleBaseChange.obj U.unop).hom ≫ π ≫
        Spec.map (CommRingCat.ofHom σ.toRingHom) :=
    (Category.assoc p U.unop.hom π).symm.trans <|
      (congrArg (· ≫ π) hpb.symm).trans <|
        (Category.assoc _ φ.hom π).trans (congrArg _ hφ)
  have happ : (U.unop.hom ≫ π).appTop ≫ p.appTop =
      (Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop ≫
        ((φ.hom.smallEtaleBaseChange.obj U.unop).hom ≫ π).appTop := by
    have h1 := congrArg Scheme.Hom.appTop hcomp
    exact (Scheme.Hom.comp_appTop p (U.unop.hom ≫ π)).symm.trans <|
      h1.trans <| (Scheme.Hom.comp_appTop _ (π ≫ Spec.map _)).trans <|
        (congrArg (· ≫ _) (Scheme.Hom.comp_appTop π (Spec.map _))).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg (_ ≫ ·) (Scheme.Hom.comp_appTop _ π).symm
  exact (congrArg ((Scheme.ΓSpecIso (.of Ω)).inv ≫ ·) happ).trans <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.toRingHom)).symm).trans
        (Category.assoc _ _ _)

private lemma constantZModIsoSmallEtaleMu_pushHom_comm {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C : Scheme.{u}} (π : C ⟶ Spec (.of Ω)) {n : ℕ} (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n)
    (σ : Ω ≃+* Ω) (φ : C ≅ C) (hφ : φ.hom ≫ π = π ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    {c d : ℕ} (hσ : σ (((ζ : Ωˣ) : Ω) ^ d) = ((ζ : Ωˣ) : Ω) ^ c) :
    (d • (constantZModIsoSmallEtaleMu π hn ζ hζ).hom) ≫ smallEtaleMuPushHom φ.hom n =
      smallEtaleConstPushHom φ.hom (.of (ULift.{u} (ZMod n))) ≫
        (φ.hom.smallEtalePushforward AddCommGrpCat.{u}).map
          (c • (constantZModIsoSmallEtaleMu π hn ζ hζ).hom) := by
  let J := C.smallEtaleTopology; let A := AddCommGrpCat.{u}
  let adj := sheafificationAdjunction J A
  let P : C.Etaleᵒᵖ ⥤ A := (Functor.const C.Etaleᵒᵖ).obj (.of (ULift.{u} (ZMod n)))
  let e := constantZModIsoSmallEtaleMu π hn ζ hζ
  apply (adj.homEquiv P _).injective
  have hscale (m : ℕ) (S₁ S₂ : Sheaf J A) (g : S₁ ⟶ S₂) (U : C.Etaleᵒᵖ) (k : S₁.obj.obj U) :
      ((m • g).hom.app U).hom k = m • (g.hom.app U).hom k := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [succ_nsmul,
        show (r • g + g).hom = (r • g).hom + g.hom from (sheafToPresheaf _ _).map_add,
        NatTrans.app_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih, succ_nsmul]
  have _ : NeZero n := ⟨by rintro rfl; simp at hn⟩
  apply NatTrans.ext; funext U; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro ⟨k⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ZMod n) = k := ⟨k.val, ZMod.natCast_zmod_val k⟩
  have hLHS : ((adj.homEquiv P _ ((d • e.hom) ≫ smallEtaleMuPushHom φ.hom n)).app U).hom
      (ULift.up (m : ZMod n)) =
      ((smallEtaleMuPushHom φ.hom n).hom.app U).hom (d • (e.hom.hom.app U).hom
        (((toSheafify J P).app U).hom (ULift.up (m : ZMod n)))) := by
    rw [Adjunction.homEquiv_unit]
    change ((smallEtaleMuPushHom φ.hom n).hom.app U).hom
      (((d • e.hom).hom.app U).hom (((toSheafify J P).app U).hom (ULift.up (m : ZMod n)))) = _
    rw [hscale]
  have hRHS : ((adj.homEquiv P _ (smallEtaleConstPushHom φ.hom _ ≫
      (φ.hom.smallEtalePushforward A).map (c • e.hom))).app U).hom (ULift.up (m : ZMod n)) =
      c • (e.hom.hom.app (φ.hom.smallEtaleBaseChange.op.obj U)).hom
        (((toSheafify J P).app (φ.hom.smallEtaleBaseChange.op.obj U)).hom
          (ULift.up (m : ZMod n))) := by
    have hcan : adj.homEquiv P _ (smallEtaleConstPushHom φ.hom (.of (ULift.{u} (ZMod n)))) =
        Functor.whiskerLeft φ.hom.smallEtaleBaseChange.op (toSheafify J P) :=
      (adj.homEquiv P _).apply_symm_apply _
    rw [adj.homEquiv_naturality_right, hcan]
    change (((c • e.hom).hom.app (φ.hom.smallEtaleBaseChange.op.obj U)).hom
      (((toSheafify J P).app (φ.hom.smallEtaleBaseChange.op.obj U)).hom
        (ULift.up (m : ZMod n)))) = _
    rw [hscale]
  rw [hLHS, hRHS, constantZModIsoSmallEtaleMu_toSheafify, constantZModIsoSmallEtaleMu_toSheafify]
  refine (map_nsmul ((smallEtaleMuPushHom φ.hom n).hom.app U).hom d _).trans <|
    (congrArg (d • ·) (map_nsmul ((smallEtaleMuPushHom φ.hom n).hom.app U).hom m _)).trans ?_
  let z : Additive (rootsOfUnity n Γ((φ.hom.smallEtaleBaseChange.obj U.unop).left, ⊤)) :=
    ((smallEtaleMuPushHom φ.hom n).hom.app U).hom (Additive.ofMul (restrictRootsOfUnity
      ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (U.unop.hom ≫ π).appTop).hom n ζ))
  let w : Additive (rootsOfUnity n Γ((φ.hom.smallEtaleBaseChange.obj U.unop).left, ⊤)) :=
    Additive.ofMul (restrictRootsOfUnity ((Scheme.ΓSpecIso (.of Ω)).inv ≫
      ((φ.hom.smallEtaleBaseChange.obj U.unop).hom ≫ π).appTop).hom n ζ)
  change d • m • z = c • m • w
  rw [smul_smul, smul_smul]
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_nsmul]
  apply Subtype.ext; apply Units.ext
  let fU : CommRingCat.of Ω ⟶ Γ(U.unop.left, ⊤) :=
    (Scheme.ΓSpecIso (.of Ω)).inv ≫ (U.unop.hom ≫ π).appTop
  let fV : CommRingCat.of Ω ⟶ Γ((φ.hom.smallEtaleBaseChange.obj U.unop).left, ⊤) :=
    (Scheme.ΓSpecIso (.of Ω)).inv ≫ ((φ.hom.smallEtaleBaseChange.obj U.unop).hom ≫ π).appTop
  let gU : Γ(U.unop.left, ⊤) ⟶ Γ((φ.hom.smallEtaleBaseChange.obj U.unop).left, ⊤) :=
    (smallEtaleStructPushHom φ.hom).hom.app U
  have happ' : gU.hom (fU.hom (((ζ : Ωˣ) : Ω) ^ d)) = fV.hom (σ (((ζ : Ωˣ) : Ω) ^ d)) :=
    ConcreteCategory.congr_hom (smallEtaleStructPushHom_semilinear_ring π σ φ hφ U)
      (((ζ : Ωˣ) : Ω) ^ d)
  change (gU.hom (fU.hom ((ζ : Ωˣ) : Ω))) ^ (d * m) = (fV.hom ((ζ : Ωˣ) : Ω)) ^ (c * m)
  rw [pow_mul, pow_mul, ← map_pow gU.hom, ← map_pow fU.hom, happ', hσ, map_pow]

/-- **Cyclotomic-twist equivariance of `projCurveConstantTraceEquiv`**: if `φ : C ≅ C` lies over
`Spec.map σ` with `σ (ζ ^ d) = ζ ^ c`, then `(c : ZMod n) * tr_ζ(φ^* β) = (d : ZMod n) * tr_ζ(β)`.
-/
theorem projCurveConstantTraceEquiv_semilinearAut (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n)
    (σ : Ω ≃+* Ω) (φ : C ≅ C)
    (hφ : φ.hom ≫ (C ↘ Spec (.of Ω)) =
      (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    {c d : ℕ} (hσ : σ (((ζ : Ωˣ) : Ω) ^ d) = ((ζ : Ωˣ) : Ω) ^ c)
    (β : ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{u}).obj
      (.of (ULift.{u} (ZMod n)))).H 2) :
    (c : ZMod n) * projCurveConstantTraceEquiv Ω C n hn ζ hζ
        (smallEtaleConstCohomologyPullback φ.hom (.of (ULift.{u} (ZMod n))) 2 β) =
      (d : ZMod n) * projCurveConstantTraceEquiv Ω C n hn ζ hζ β := by
  let e := constantZModIsoSmallEtaleMu (C ↘ Spec (.of Ω)) hn ζ hζ
  have hnat := smallEtaleSheafCohomologyPullback_naturality φ.hom (d • e.hom) (c • e.hom)
    (constantZModIsoSmallEtaleMu_pushHom_comm (C ↘ Spec (.of Ω)) hn ζ hζ σ φ hφ hσ) 2 β
  rw [sheafH_map_nsmul, sheafH_map_nsmul, map_nsmul] at hnat
  have htr := congrArg (projCurveTraceEquiv Ω C n hn) hnat.symm
  rw [map_nsmul, map_nsmul] at htr
  change c • projCurveConstantTraceEquiv Ω C n hn ζ hζ
      (smallEtaleConstCohomologyPullback φ.hom (.of (ULift.{u} (ZMod n))) 2 β) =
    d • projCurveTraceEquiv Ω C n hn
      (smallEtaleMuCohomologyPullback φ.hom n 2 (Sheaf.H.map e.hom 2 β)) at htr
  rw [projCurveTraceEquiv_semilinearAut Ω C σ φ hφ n hn, nsmul_eq_mul, nsmul_eq_mul] at htr
  exact htr

/-- **Arithmetic Frobenius (`s⁻¹`, Deligne weight `-2`) action on `H²_ét(C, (ℤ/nℤ)_C)`**: when
`σ ζ = ζ ^ q` (arithmetic Frobenius) and `IsUnit (q : ZMod n)`,
`tr_ζ(φ^* β) = (q : ZMod n)⁻¹ * tr_ζ(β)`. -/
theorem projCurveConstantTraceEquiv_arithFrob (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n)
    (σ : Ω ≃+* Ω) (φ : C ≅ C)
    (hφ : φ.hom ≫ (C ↘ Spec (.of Ω)) =
      (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    {q : ℕ} (hq : IsUnit (q : ZMod n)) (hσ : σ ((ζ : Ωˣ) : Ω) = ((ζ : Ωˣ) : Ω) ^ q)
    (β : ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{u}).obj
      (.of (ULift.{u} (ZMod n)))).H 2) :
    projCurveConstantTraceEquiv Ω C n hn ζ hζ
        (smallEtaleConstCohomologyPullback φ.hom (.of (ULift.{u} (ZMod n))) 2 β) =
      (hq.unit⁻¹ : (ZMod n)ˣ) * projCurveConstantTraceEquiv Ω C n hn ζ hζ β := by
  have h := projCurveConstantTraceEquiv_semilinearAut Ω C n hn ζ hζ σ φ hφ (c := q) (d := 1)
    (by simpa only [pow_one] using hσ) β
  rw [Nat.cast_one, one_mul] at h
  have hq_inv : ((hq.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * (q : ZMod n) = 1 := by
    simpa only [IsUnit.unit_spec] using Units.inv_mul hq.unit
  calc projCurveConstantTraceEquiv Ω C n hn ζ hζ
        (smallEtaleConstCohomologyPullback φ.hom (.of (ULift.{u} (ZMod n))) 2 β)
      = ((hq.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * ((q : ZMod n) *
          projCurveConstantTraceEquiv Ω C n hn ζ hζ
            (smallEtaleConstCohomologyPullback φ.hom (.of (ULift.{u} (ZMod n))) 2 β)) := by
        rw [← mul_assoc, hq_inv, one_mul]
    _ = (hq.unit⁻¹ : (ZMod n)ˣ) * projCurveConstantTraceEquiv Ω C n hn ζ hζ β := by rw [h]

/-- **Geometric Frobenius (`s`, Deligne weight `+2`) action on `H²_ét(C, (ℤ/nℤ)_C)`**: when
`σ (ζ ^ q) = ζ` (equivalently `σ⁻¹ ζ = ζ ^ q`, matching geometric Frobenius `s` with `s⁻¹`
arithmetic), `tr_ζ(φ^* β) = (q : ZMod n) * tr_ζ(β)`. -/
theorem projCurveConstantTraceEquiv_geomFrob (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω))
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot ((ζ : Ωˣ) : Ω) n)
    (σ : Ω ≃+* Ω) (φ : C ≅ C)
    (hφ : φ.hom ≫ (C ↘ Spec (.of Ω)) =
      (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    {q : ℕ} (hσ : σ (((ζ : Ωˣ) : Ω) ^ q) = ((ζ : Ωˣ) : Ω))
    (β : ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{u}).obj
      (.of (ULift.{u} (ZMod n)))).H 2) :
    projCurveConstantTraceEquiv Ω C n hn ζ hζ
        (smallEtaleConstCohomologyPullback φ.hom (.of (ULift.{u} (ZMod n))) 2 β) =
      (q : ZMod n) * projCurveConstantTraceEquiv Ω C n hn ζ hζ β := by
  have h := projCurveConstantTraceEquiv_semilinearAut Ω C n hn ζ hζ σ φ hφ (c := 1) (d := q)
    (by simpa only [pow_one] using hσ) β
  simpa only [Nat.cast_one, one_mul] using h

/-- **Étale cohomology of smooth proper curves**: vanishing `H^q_ét(C, μ_n) = 0` (`q ≥ 3`),
`H¹_ét(C, μ_n) ≃+ Pic(C)[n]`, and existence of an additive trace isomorphism
`H²_ét(C, μ_n) ≃+ ℤ/nℤ` (degree pullback and Frobenius equivariance of the canonical trace
isomorphism `projCurveTraceEquiv` are established in the preceding theorems). -/
theorem projCurve_smallEtaleH_vanish_and_trace (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    (∀ q ≥ 3, Subsingleton ((C.smallEtaleMu n).H q)) ∧
      Nonempty ((C.smallEtaleMu n).H 1 ≃+
        AddSubgroup.torsionBy (Additive (LineBundleClass C)) (n : ℤ)) ∧
      Nonempty ((C.smallEtaleMu n).H 2 ≃+ ZMod n) :=
  ⟨fun _ hq ↦ projCurve_smallEtaleH_mu_subsingleton_of_ge_three Ω C hn hq,
    ⟨projCurveH1MuEquivPicTorsion Ω C n hn⟩, ⟨projCurveTraceEquiv Ω C n hn⟩⟩

end ProperCurveVanishingAndTrace

/-! ### Section 2: Closed Ground Witnesses and Drop-One-Hypothesis Sharpness -/

section GroundWitnessesAndSharpness

/-- **Projective line witness**: for any algebraically closed field `Ω` and `IsUnit (n : Ω)`,
`H^q_ét(ℙ¹_Ω, μ_n) = 0` (`q ≥ 3`), `H¹_ét(ℙ¹_Ω, μ_n) ≃+ Pic(ℙ¹_Ω)[n]`, and
`H²_ét(ℙ¹_Ω, μ_n) ≃+ ℤ/nℤ`. -/
theorem projLine_smallEtaleH_vanish_and_trace (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (n : ℕ) (hn : IsUnit (n : Ω)) :
    (∀ q ≥ 3, Subsingleton (((projectiveLine Ω).smallEtaleMu n).H q)) ∧
      Nonempty (((projectiveLine Ω).smallEtaleMu n).H 1 ≃+
        AddSubgroup.torsionBy (Additive (LineBundleClass (projectiveLine Ω))) (n : ℤ)) ∧
      Nonempty (((projectiveLine Ω).smallEtaleMu n).H 2 ≃+ ZMod n) :=
  projCurve_smallEtaleH_vanish_and_trace Ω (projectiveLine Ω) n hn

/-- **Affine line witness**: `H^q_ét(𝔸¹_Ω, μ_n) = 0` for all `q ≥ 2` and `IsUnit (n : Ω)`. -/
theorem affineLine_smallEtaleH_mu_subsingleton (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (n : ℕ) (hn : IsUnit (n : Ω)) {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (((Spec (.of (Polynomial Ω))).smallEtaleMu n).H q) := by
  let _ : (Spec (.of (Polynomial Ω))).Over (Spec (.of Ω)) :=
    ⟨projectiveLine.polynomialChartι Ω 0 ≫ (projectiveLine Ω ↘ Spec (.of Ω))⟩
  have _ : SmoothOfRelativeDimension 1 ((Spec (.of (Polynomial Ω))) ↘ Spec (.of Ω)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      (projectiveLine.polynomialChartι Ω 0 ≫ (projectiveLine Ω ↘ Spec (.of Ω))))
  exact affineCurve_smallEtaleH_mu_subsingleton_of_ge_two Ω (Spec (.of (Polynomial Ω))) n hn hq

/-- **Punctured affine line (`𝔾_{m,Ω}`) witness**: `H^q_ét(𝔾_{m,Ω}, μ_n) = 0` for all `q ≥ 2` and
`IsUnit (n : Ω)`. -/
theorem puncturedAffineLine_smallEtaleH_mu_subsingleton (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (n : ℕ) (hn : IsUnit (n : Ω)) {q : ℕ} (hq : 2 ≤ q) :
    let xSec : Γ(Spec (.of (Polynomial Ω)), ⊤) :=
      (Scheme.ΓSpecIso (.of (Polynomial Ω))).inv (Polynomial.X : Polynomial Ω)
    let Gm : Scheme.{u} := ((Spec (.of (Polynomial Ω))).basicOpen xSec : Scheme.{u})
    Subsingleton ((Gm.smallEtaleMu n).H q) := by
  intro xSec Gm
  let U := (Spec (.of (Polynomial Ω))).basicOpen xSec
  have hU_aff : IsAffineOpen U := (isAffineOpen_top _).basicOpen xSec
  have _ : IsAffine Gm := hU_aff
  have _ : Nonempty U := ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, by
    rw [show U = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial Ω) from
      basicOpen_eq_of_affine (R := .of (Polynomial Ω)) (Polynomial.X : Polynomial Ω)]
    change (Polynomial.X : Polynomial Ω) ∉ (⊥ : Ideal (Polynomial Ω))
    simpa only [Ideal.mem_bot] using Polynomial.X_ne_zero⟩⟩
  let _ : Gm.Over (Spec (.of Ω)) :=
    ⟨U.ι ≫ projectiveLine.polynomialChartι Ω 0 ≫ (projectiveLine Ω ↘ Spec (.of Ω))⟩
  have _ : SmoothOfRelativeDimension 1 (Gm ↘ Spec (.of Ω)) := by
    have _ : SmoothOfRelativeDimension 1
        (projectiveLine.polynomialChartι Ω 0 ≫ (projectiveLine Ω ↘ Spec (.of Ω))) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
        (projectiveLine.polynomialChartι Ω 0 ≫ (projectiveLine Ω ↘ Spec (.of Ω))))
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      (U.ι ≫ projectiveLine.polynomialChartι Ω 0 ≫ (projectiveLine Ω ↘ Spec (.of Ω))))
  exact affineCurve_smallEtaleH_mu_subsingleton_of_ge_two Ω Gm n hn hq

/-- **Drop-one sharpness (affineness)**: `H²_ét(ℙ¹_{ℚ̄}, μ_2) ≃+ ℤ/2ℤ` is nontrivial, showing
affineness cannot be dropped from `affineCurve_smallEtaleH_mu_subsingleton_of_ge_two`. -/
theorem projLine_algClosureRat_H2_mu_two_nontrivial :
    Nontrivial (((projectiveLine (AlgebraicClosure ℚ)).smallEtaleMu 2).H 2) := by
  have hn : IsUnit ((2 : ℕ) : AlgebraicClosure ℚ) := by
    norm_num
  exact (projCurveTraceEquiv (AlgebraicClosure ℚ) (projectiveLine (AlgebraicClosure ℚ)) 2 hn)
    |>.toEquiv.nontrivial_congr.mpr inferInstance

/-- **Drop-one sharpness (`IsUnit (n : Ω)`)**: over `𝔽̄_2`, the étale sheaf `μ_2` on `ℙ¹_{𝔽̄_2}` is
zero, so `H^q_ét(ℙ¹_{𝔽̄_2}, μ_2) = 0` for every `q : ℕ` (in particular `H² ≠ ℤ/2ℤ`). -/
theorem projLine_charTwo_H_mu_two_subsingleton (q : ℕ) :
    Subsingleton (((projectiveLine (AlgebraicClosure (ZMod 2))).smallEtaleMu 2).H q) := by
  have hZ : IsZero ((projectiveLine (AlgebraicClosure (ZMod 2))).smallEtaleMu 2) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext W
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro u
    apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    have _ : SmoothOfRelativeDimension 1 (W.unop.hom ≫
        (projectiveLine (AlgebraicClosure (ZMod 2)) ↘ Spec (.of (AlgebraicClosure (ZMod 2))))) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (W.unop.hom ≫
        (projectiveLine (AlgebraicClosure (ZMod 2)) ↘ Spec (.of (AlgebraicClosure (ZMod 2))))))
    have _ : Smooth (W.unop.hom ≫ (projectiveLine (AlgebraicClosure (ZMod 2)) ↘
        Spec (.of (AlgebraicClosure (ZMod 2))))) := SmoothOfRelativeDimension.smooth 1 _
    have _ (y : W.unop.left) : IsRegularLocalRing (W.unop.left.presheaf.stalk y) :=
      isRegularLocalRing_stalk_of_smooth (W.unop.hom ≫
        (projectiveLine (AlgebraicClosure (ZMod 2)) ↘ Spec (.of (AlgebraicClosure (ZMod 2))))) y
    have _ : IsReduced W.unop.left := isReduced_of_isReduced_stalk W.unop.left
    have _ : _root_.IsReduced Γ(W.unop.left, ⊤) := inferInstance
    have h2 : (2 : Γ(W.unop.left, ⊤)) = 0 := by
      have h0 : ((2 : ℕ) : AlgebraicClosure (ZMod 2)) = 0 := by
        rw [← map_natCast (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))]
        change algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) 0 = 0; exact map_zero _
      have h1 := congrArg ((Scheme.ΓSpecIso (.of (AlgebraicClosure (ZMod 2)))).inv ≫
        (W.unop.hom ≫ (projectiveLine (AlgebraicClosure (ZMod 2)) ↘
          Spec (.of (AlgebraicClosure (ZMod 2))))).appTop).hom h0
      rw [map_natCast, map_zero] at h1
      simpa only [Nat.cast_ofNat] using h1
    let u' : rootsOfUnity 2 Γ(W.unop.left, ⊤) := Additive.toMul u
    let r : Γ(W.unop.left, ⊤) := (u'.1 : Γ(W.unop.left, ⊤))
    have hsq : r ^ 2 = 1 := congrArg Units.val ((mem_rootsOfUnity 2 _).mp u'.2)
    have hnil : (r - 1) ^ 2 = 0 := by
      calc (r - 1) ^ 2 = r ^ 2 - 2 * r + 1 := by ring
        _ = 1 - 0 * r + 1 := by rw [hsq, h2]
        _ = 2 := by ring
        _ = 0 := h2
    exact sub_eq_zero.mp (IsReduced.eq_zero (r - 1) ⟨2, hnil⟩)
  exact TauCeti.subsingleton_ext_of_isZero_right _ hZ q

end GroundWitnessesAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
