/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import PaperLib.CategoryTheory.FusionCategory.CenterAdjunction
import PaperLib.CategoryTheory.FusionCategory.ModularFactorization
import PaperLib.CategoryTheory.Monoidal.FusionCategory.CenterModularity
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic

/-!
# Drinfeld-Center Divisibility for Braided Fusion Categories

Establishes universe-`0` essential smallness, weak integrality of fusion subcategories, and
arithmetic divisibility of subcategory and simple-object Frobenius–Perron dimensions in weakly
integral complex braided fusion categories via modularity of the Drinfeld center `Center C`.

## Main declarations

* `PaperLib.CategoryTheory.essentiallySmall_zero_of_fusion`: every complex finite semisimple
  abelian category with finite-dimensional Hom spaces and finitely many simple isomorphism classes
  is essentially `0`-small.
* `PaperLib.CategoryTheory.isWeaklyIntegral_fullSubcategory`: every fusion subcategory of a weakly
  integral complex fusion category is weakly integral.
* `PaperLib.CategoryTheory.frobeniusPerronGlobalDim_subcat_dvd_sq`: in a weakly integral complex
  braided fusion category with canonical positive pivotal structure and `FPdim(C) = n`, every
  fusion subcategory `P` of integer dimension `d` satisfies `d ∣ n ^ 2`.
* `PaperLib.CategoryTheory.sq_frobeniusPerronDim_dvd_sq`: in the same setting, every simple class
  `S` with `FPdim(S)^2 = m` satisfies `m ∣ n ^ 2`.
* `PaperLib.CategoryTheory.coprime_inter_nonempty_iso_unit`: two fusion subcategories of coprime
  integer Frobenius–Perron dimensions intersect trivially (`A ∩ B = Vec`).

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
* [P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. (2) 162 (2005),
  581–642][ENO05] (DOI `10.4007/annals.2005.162.581`).
* [M. Müger, *On the structure of modular categories*, Proc. London Math. Soc. (3) 87 (2003),
  291–308][Mug03] (DOI `10.1112/S0024611503014187`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory TauCeti
open scoped ComplexConjugate

universe w' v u

namespace PaperLib.CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### 1. Essential Smallness and Weak Integrality of Subcategories -/

section SmallAndWeaklyIntegral

/-- Every complex finite semisimple abelian category with finite-dimensional Hom spaces and
finitely many simple isomorphism classes is essentially `0`-small. -/
theorem essentiallySmall_zero_of_fusion
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Finite (SimpleClasses C)] :
    EssentiallySmall.{0} C := by
  have _ : LocallySmall.{0} C := ⟨fun X Y ↦ by
    let e := (Module.finBasis ℂ (X ⟶ Y)).equivFun
    exact small_of_injective e.injective⟩
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have hinj : Function.Injective (fun X : Skeleton C ↦ TauCeti.simpleMultiplicities X.out) := by
    intro X Y hXY
    rw [← Quotient.out_eq X, ← Quotient.out_eq Y]
    exact Quotient.sound ((TauCeti.nonempty_iso_iff_simpleMultiplicities_eq X.out Y.out).2 hXY)
  classical
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  obtain ⟨e⟩ := Fintype.truncEquivFin (SimpleClasses C)
  have _ : Small.{0} (SimpleClasses C →₀ ℕ) :=
    small_of_injective (f := fun m : SimpleClasses C →₀ ℕ ↦
      fun i : Fin (Fintype.card (SimpleClasses C)) ↦ m (e.symm i)) fun m₁ m₂ h ↦ by
        ext S; simpa using congrFun h (e S)
  exact small_of_injective hinj

/-- Every fusion subcategory of a weakly integral complex fusion category is weakly integral. -/
theorem isWeaklyIntegral_fullSubcategory
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (P : ObjectProperty C) [IsFusionSubcategory P] :
    let _ := fullSubcategoryRigidCategory P
    IsWeaklyIntegral.{w'} ℂ P.FullSubcategory := by
  classical
  let _ := fullSubcategoryRigidCategory P
  dsimp only
  have hsq (S : SimpleClasses C) :
      ∃ m : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 = (m : ℝ) :=
    (exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral hWI S).imp fun _ h ↦ h.2
  choose m hm using hsq
  refine ⟨∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr), m S, ?_⟩
  rw [frobeniusPerronGlobalDim_fullSubcategory P ℂ, Nat.cast_sum]
  exact Finset.sum_congr rfl fun S _ ↦ hm S

end SmallAndWeaklyIntegral

/-! ### 2. Drinfeld-Center Divisibility -/

section Divisibility

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]

omit [BraidedCategory C] in
private lemma center_globalDim_ne_zero
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    TauCeti.globalDim C ≠ 0 := by
  have _ : IsPseudoUnitary.{w'} C :=
    IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  exact Center.globalDim_ne_zero_of_isPseudoUnitary.{w'}

omit [BraidedCategory C] [Fintype (SimpleClasses C)] in
private lemma leftDim_center_of_hpos
    [Finite (SimpleClasses C)]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [EssentiallySmall.{w'} (Center C)] (Z : Center C) :
    TauCeti.leftDim Z = (TauCeti.frobeniusPerronDim.{w'} ℂ Z : ℂ) • 𝟙 (𝟙_ (Center C)) := by
  apply Center.ext
  rw [Center.leftDim_f, hpos Z.1, ← Center.frobeniusPerronDim_center_eq_forget ℂ Z]
  rfl

private def centerEmbedSubcat (P : ObjectProperty C) : ObjectProperty (Center C) :=
  (P.ι ⋙ centerEmbedPos C).essImage

private lemma finsupp_sum_apply {α ι : Type*} [Fintype ι] (f : ι → α →₀ ℕ) (a : α) :
    (∑ i : ι, f i) a = ∑ i : ι, f i a := by
  classical
  have h : ∀ s : Finset ι, (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := fun s ↦
    Finset.induction_on s (by simp) fun i s hi _ ↦ by simp [Finset.sum_insert hi]
  exact h Finset.univ

omit [Linear ℂ C] [MonoidalLinear ℂ C] [PivotalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
private lemma centerEmbedSubcat_eq_simpleSetObjProp
    [IsFiniteSemisimpleCategory (Center C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    centerEmbedSubcat P = simpleSetObjProp
      { Z : SimpleClasses (Center C) | ∃ S : SimpleClasses C, P S.repr ∧
          Z = (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S).1 } := by
  ext Z
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    rw [simpleSetObjProp_iff]
    intro U hU
    obtain ⟨ι, hι, f, hf, _, ⟨eX⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X.obj
    let _ := hι; let _ := hf
    have hfP (i : ι) : P (f i) := by
      have _ : Mono (biproduct.ι f i ≫ eX.inv) :=
        mono_of_ne_zero_from_simple (biproduct_ι_comp_inv_ne_zero eX i)
      exact P.prop_of_mono (biproduct.ι f i ≫ eX.inv) X.property
    let eZ : Z ≅ ⨁ fun i : ι ↦ (centerEmbedPos C).obj (f i) :=
      e.symm ≪≫ (centerEmbedPos C).mapIso eX ≪≫ (centerEmbedPos C).mapBiproduct f
    have hsimple_i (i : ι) : Simple ((centerEmbedPos C).obj (f i)) :=
      PaperLib.CategoryTheory.Center.simple_centerEmbedPos_obj (f i)
    let _ := hsimple_i
    have hne : simpleMultiplicities (⨁ fun i : ι ↦ (centerEmbedPos C).obj (f i)) U ≠ 0 := by
      rw [← TauCeti.simpleMultiplicities_eq_of_iso eZ]; exact hU
    rw [TauCeti.simpleMultiplicities_biproduct, finsupp_sum_apply] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hEq : U = SimpleClasses.classOf ((centerEmbedPos C).obj (f i)) := by
      classical
      rw [TauCeti.simpleMultiplicities_simple, Finsupp.single_apply] at hi
      by_contra hne'
      simp [Ne.symm hne'] at hi
    refine ⟨SimpleClasses.classOf (f i), ?_, ?_⟩
    · exact P.prop_of_iso (SimpleClasses.classOfReprIso (f i)).symm (hfP i)
    · rw [PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val, hEq,
        SimpleClasses.classOf_eq_iff_nonempty_iso]
      exact ⟨(centerEmbedPos C).mapIso (SimpleClasses.classOfReprIso (f i)).symm⟩
  · intro hZ
    rw [simpleSetObjProp_iff] at hZ
    obtain ⟨ι, hι, g, hg, _, ⟨eZ⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Z
    let _ := hι; let _ := hg
    have hex (i : ι) : ∃ S : SimpleClasses C, P S.repr ∧
        Nonempty ((centerEmbedPos C).obj S.repr ≅ g i) := by
      have hgi : simpleMultiplicities Z (SimpleClasses.classOf (g i)) ≠ 0 := by
        rw [TauCeti.simpleMultiplicities_eq_of_iso eZ, TauCeti.simpleMultiplicities_biproduct,
          finsupp_sum_apply]
        refine ne_of_gt (lt_of_lt_of_le (b := simpleMultiplicities (g i)
          (SimpleClasses.classOf (g i))) (by
            rw [TauCeti.simpleMultiplicities_simple, Finsupp.single_eq_same]; omega)
          (Finset.single_le_sum (f := fun j ↦ simpleMultiplicities (g j)
            (SimpleClasses.classOf (g i))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))
      obtain ⟨S, hPS, hEq⟩ := hZ (SimpleClasses.classOf (g i)) hgi
      rw [PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val,
        SimpleClasses.classOf_eq_iff_nonempty_iso] at hEq
      exact ⟨S, hPS, hEq.elim fun iso ↦ ⟨iso.symm⟩⟩
    choose S hPS hIso using hex
    let X : P.FullSubcategory := ⨁ fun i : ι ↦ (⟨(S i).repr, hPS i⟩ : P.FullSubcategory)
    refine ⟨X, ⟨?_⟩⟩
    have hX : P.ι.obj X ≅ ⨁ fun i : ι ↦ (S i).repr :=
      P.ι.mapBiproduct (fun i : ι ↦ (⟨(S i).repr, hPS i⟩ : P.FullSubcategory))
    exact (centerEmbedPos C).mapIso hX ≪≫
      (centerEmbedPos C).mapBiproduct (fun i : ι ↦ (S i).repr) ≪≫
      biproduct.mapIso (fun i ↦ (hIso i).some) ≪≫ eZ.symm

omit [Linear ℂ C] [MonoidalLinear ℂ C] [PivotalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)] in
private lemma isFusionSubcategory_centerEmbedSubcat
    [IsFiniteSemisimpleCategory (Center C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    IsFusionSubcategory (centerEmbedSubcat P) := by
  rw [centerEmbedSubcat_eq_simpleSetObjProp P, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleClasses.classOf (𝟙_ C),
      P.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm (P.prop_unit), ?_⟩
    rw [PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val,
      SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨Functor.Monoidal.εIso (centerEmbedPos C) ≪≫
      (centerEmbedPos C).mapIso (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
  · rintro _ ⟨S₁, hP₁, rfl⟩ _ ⟨S₂, hP₂, rfl⟩ U hU
    let _ : Simple ((centerEmbedPos C).obj S₁.repr) :=
      PaperLib.CategoryTheory.Center.simple_centerEmbedPos_obj S₁.repr
    let _ : Simple ((centerEmbedPos C).obj S₂.repr) :=
      PaperLib.CategoryTheory.Center.simple_centerEmbedPos_obj S₂.repr
    have h1 : (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S₁).1 =
        SimpleClasses.classOf ((centerEmbedPos C).obj S₁.repr) :=
      PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val S₁
    have h2 : (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S₂).1 =
        SimpleClasses.classOf ((centerEmbedPos C).obj S₂.repr) :=
      PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val S₂
    rw [h1, h2] at hU
    have he : ((SimpleClasses.classOf ((centerEmbedPos C).obj S₁.repr)).repr ⊗
        (SimpleClasses.classOf ((centerEmbedPos C).obj S₂.repr)).repr) ≅
        (centerEmbedPos C).obj (S₁.repr ⊗ S₂.repr) :=
      tensorIso (SimpleClasses.classOfReprIso _) (SimpleClasses.classOfReprIso _) ≪≫
        Functor.Monoidal.μIso (centerEmbedPos C) S₁.repr S₂.repr
    have hmem : centerEmbedSubcat P
        ((SimpleClasses.classOf ((centerEmbedPos C).obj S₁.repr)).repr ⊗
          (SimpleClasses.classOf ((centerEmbedPos C).obj S₂.repr)).repr) :=
      ⟨⟨S₁.repr ⊗ S₂.repr, P.prop_tensor hP₁ hP₂⟩, ⟨he.symm⟩⟩
    rw [centerEmbedSubcat_eq_simpleSetObjProp P] at hmem
    exact hmem U hU
  · rintro _ ⟨S, hPS, rfl⟩
    refine ⟨S.dual, P.prop_of_iso (SimpleClasses.dualReprIso S).symm
      (IsFusionSubcategory.rightDual hPS), ?_⟩
    rw [PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val,
      PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val,
      SimpleClasses.dual_classOf, SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨((centerEmbedPos C).mapRightDualIso S.repr).symm ≪≫
      (centerEmbedPos C).mapIso (SimpleClasses.dualReprIso S).symm⟩

omit [PivotalCategory C] [Fintype (SimpleClasses C)] in
private lemma frobeniusPerronDim_centerEmbedPosEquiv
    [Finite (SimpleClasses C)]
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [EssentiallySmall.{w'} (Center C)] (S : SimpleClasses C) :
    TauCeti.frobeniusPerronDim.{w'} ℂ
        (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S).1.repr =
      TauCeti.frobeniusPerronDim.{w'} ℂ S.repr := by
  let _ : Simple ((centerEmbedPos C).obj S.repr) :=
    PaperLib.CategoryTheory.Center.simple_centerEmbedPos_obj S.repr
  have hcls : (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S).1 =
      SimpleClasses.classOf ((centerEmbedPos C).obj S.repr) :=
    PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val S
  rw [hcls, TauCeti.frobeniusPerronDim_eq_of_iso ℂ
      (SimpleClasses.classOfReprIso ((centerEmbedPos C).obj S.repr)),
    Center.frobeniusPerronDim_center_eq_forget ℂ ((centerEmbedPos C).obj S.repr)]
  rfl

omit [PivotalCategory C] in
private lemma frobeniusPerronGlobalDim_centerEmbedSubcat
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [EssentiallySmall.{w'} (Center C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    let _ : IsFusionSubcategory (centerEmbedSubcat P) :=
      isFusionSubcategory_centerEmbedSubcat P
    let _ := fullSubcategoryRigidCategory (centerEmbedSubcat P)
    let _ := fullSubcategoryRigidCategory P
    let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (centerEmbedSubcat P).FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory := by
  classical
  let _ : IsFusionSubcategory (centerEmbedSubcat P) := isFusionSubcategory_centerEmbedSubcat P
  let _ := fullSubcategoryRigidCategory (centerEmbedSubcat P)
  let _ := fullSubcategoryRigidCategory P
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  dsimp only
  rw [frobeniusPerronGlobalDim_fullSubcategory (centerEmbedSubcat P) ℂ,
    frobeniusPerronGlobalDim_fullSubcategory P ℂ]
  let e : { S : SimpleClasses C // P S.repr } ≃
      { Z : SimpleClasses (Center C) // centerEmbedSubcat P Z.repr } :=
    Equiv.ofBijective
      (fun S ↦ ⟨(PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S.1).1, by
        let _ : Simple ((centerEmbedPos C).obj S.1.repr) :=
          PaperLib.CategoryTheory.Center.simple_centerEmbedPos_obj S.1.repr
        have hcls : (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S.1).1 =
            SimpleClasses.classOf ((centerEmbedPos C).obj S.1.repr) :=
          PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv_apply_val S.1
        rw [hcls]
        exact ⟨⟨S.1.repr, S.2⟩,
          ⟨(SimpleClasses.classOfReprIso ((centerEmbedPos C).obj S.1.repr)).symm⟩⟩⟩)
      ⟨fun S₁ S₂ h ↦ by
          have hv : (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S₁.1).1 =
              (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S₂.1).1 :=
            Subtype.mk.inj h
          exact Subtype.ext <|
            (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C).injective
              (Subtype.ext hv),
       fun ⟨Z, hZ⟩ ↦ by
        rw [centerEmbedSubcat_eq_simpleSetObjProp P, simpleSetObjProp_repr_iff] at hZ
        obtain ⟨S, hPS, hEq⟩ := hZ
        exact ⟨⟨S, hPS⟩, Subtype.ext hEq.symm⟩⟩
  rw [Finset.sum_subtype (Finset.univ.filter fun Z : SimpleClasses (Center C) ↦
        centerEmbedSubcat P Z.repr) (p := fun Z ↦ centerEmbedSubcat P Z.repr)
        (fun _ ↦ by simp) (fun Z ↦ TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2),
      Finset.sum_subtype (Finset.univ.filter fun S : SimpleClasses C ↦ P S.repr)
        (p := fun S ↦ P S.repr) (fun _ ↦ by simp)
        (fun S ↦ TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2)]
  · symm
    refine Fintype.sum_equiv e _ _ fun S ↦ ?_
    change TauCeti.frobeniusPerronDim.{w'} ℂ S.1.repr ^ 2 =
      TauCeti.frobeniusPerronDim.{w'} ℂ
        (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S.1).1.repr ^ 2
    rw [frobeniusPerronDim_centerEmbedPosEquiv S.1]

/-- **Subcategory dimension divisibility**: in a weakly integral complex braided fusion category
with canonical positive pivotal structure and `FPdim(C) = n`, every fusion subcategory `P` with
`FPdim(P) = d` satisfies `d ∣ n ^ 2`. -/
theorem frobeniusPerronGlobalDim_subcat_dvd_sq
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {n d : ℕ} (hn : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C = (n : ℝ))
    (P : ObjectProperty C) [IsFusionSubcategory P]
    (hd : let _ := fullSubcategoryRigidCategory P
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory = (d : ℝ)) :
    d ∣ n ^ 2 := by
  have hgd : TauCeti.globalDim C ≠ 0 := center_globalDim_ne_zero hpos
  let _ : IsFiniteSemisimpleCategory (Center C) :=
    Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero ℂ hgd
  let _ : Finite (SimpleClasses (Center C)) :=
    Center.finite_simpleClasses_of_globalDim_ne_zero ℂ hgd
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  let _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hgd
  let _ := TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  let _ := Center.sphericalCategory (C := C)
  let _ := balancedOfBraidedPivotal (Center C)
  let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
  obtain ⟨k, M, ⟨e, hR⟩, -⟩ :=
    PaperLib.CategoryTheory.Center.exists_modularFusionRing_center hpos
  have _ : IsModularCategory ℂ (Center C) := isModularCategory_of_isModularRealization hR
  have _ : IsPseudoUnitary.{w'} (Center C) :=
    IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim (fun Z _ ↦ leftDim_center_of_hpos hpos Z)
  let Q := centerEmbedSubcat P
  let _ : IsFusionSubcategory Q := isFusionSubcategory_centerEmbedSubcat P
  let _ : (mugerCentralizerProp Q).IsClosedUnderKernels := inferInstance
  let _ : (mugerCentralizerProp Q).IsClosedUnderCokernels := inferInstance
  let _ := fullSubcategoryRigidCategory Q
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp Q)
  have hmul :
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ Q.FullSubcategory *
          TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (mugerCentralizerProp Q).FullSubcategory =
        TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (Center C) :=
    frobeniusPerronGlobalDim_mul_mugerCentralizer_eq.{w'} Q
  have hQ : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ Q.FullSubcategory = (d : ℝ) := by
    rw [frobeniusPerronGlobalDim_centerEmbedSubcat P]; exact hd
  have hZ : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (Center C) = ((n ^ 2 : ℕ) : ℝ) := by
    rw [PaperLib.CategoryTheory.Center.frobeniusPerronGlobalDim_center, hn]; push_cast; rfl
  have hWI_Z : IsWeaklyIntegral.{w'} ℂ (Center C) :=
    PaperLib.CategoryTheory.Center.isWeaklyIntegral_center ⟨n, hn⟩
  obtain ⟨m, hm⟩ := isWeaklyIntegral_fullSubcategory hWI_Z (mugerCentralizerProp Q)
  rw [hQ, hm, hZ] at hmul
  refine ⟨m, ?_⟩
  exact_mod_cast hmul.symm

/-- **Simple-object dimension divisibility**: in a weakly integral complex braided fusion category
with canonical positive pivotal structure and `FPdim(C) = n`, every simple class `S` with
`FPdim(S)^2 = m` satisfies `m ∣ n ^ 2`. -/
theorem sq_frobeniusPerronDim_dvd_sq
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {n m : ℕ} (hn : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C = (n : ℝ))
    (S : SimpleClasses C)
    (hm : TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 = (m : ℝ)) :
    m ∣ n ^ 2 := by
  classical
  have hgd : TauCeti.globalDim C ≠ 0 := center_globalDim_ne_zero hpos
  let _ : IsFiniteSemisimpleCategory (Center C) :=
    Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero ℂ hgd
  let _ : Finite (SimpleClasses (Center C)) :=
    Center.finite_simpleClasses_of_globalDim_ne_zero ℂ hgd
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  let _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hgd
  let _ := TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  let _ := Center.sphericalCategory (C := C)
  let _ := balancedOfBraidedPivotal (Center C)
  let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
  obtain ⟨k, M, ⟨e, hR⟩, -⟩ :=
    PaperLib.CategoryTheory.Center.exists_modularFusionRing_center hpos
  have _ : IsModularCategory ℂ (Center C) := isModularCategory_of_isModularRealization hR
  have _ : IsPseudoUnitary.{w'} (Center C) :=
    IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim (fun Z _ ↦ leftDim_center_of_hpos hpos Z)
  let Z : SimpleClasses (Center C) :=
    (PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv C S).1
  have hfpZ : TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr =
      TauCeti.frobeniusPerronDim.{w'} ℂ S.repr :=
    frobeniusPerronDim_centerEmbedPosEquiv S
  have hdZ_eq : SplitK0.leftDimChar.{w'} ℂ (Center C) (SplitK0.of Z.repr) =
      (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
    rw [← hfpZ, SplitK0.leftDimChar_of,
      (endAlgEquivOfSimple_apply_eq_iff (k := ℂ) _ _).mpr (leftDim_center_of_hpos hpos Z.repr)]
  have hm_pos : 0 < m := by
    have hpos_r : (0 : ℝ) < (m : ℝ) := by
      rw [← hm]; exact sq_pos_of_pos (TauCeti.frobeniusPerronDim_pos_of_simple ℂ S.repr)
    exact_mod_cast hpos_r
  have horth := sum_categoricalSMatrix_mul_conj_col.{w'} (C := Center C) Z Z
  simp only [↓reduceIte, PaperLib.CategoryTheory.Center.frobeniusPerronGlobalDim_center, hn,
    Complex.ofReal_pow, Complex.ofReal_natCast] at horth
  have hdiv : ((((n ^ 2 : ℕ) : ℚ) / (m : ℚ) : ℚ) : ℂ) =
      ∑ X : SimpleClasses (Center C),
        sMatrixChar.{w'} Z (SplitK0.simpleBasis (Center C) X) *
          sMatrixChar.{w'} Z (SplitK0.simpleBasis (Center C) X.dual) := by
    have hsum :
        ∑ X : SimpleClasses (Center C),
          sMatrixChar.{w'} Z (SplitK0.simpleBasis (Center C) X) *
            sMatrixChar.{w'} Z (SplitK0.simpleBasis (Center C) X.dual) =
        (∑ X : SimpleClasses (Center C),
          categoricalSMatrix ℂ (Center C) X Z * conj (categoricalSMatrix ℂ (Center C) X Z)) /
          ((TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [sMatrixChar_simpleBasis, sMatrixChar_simpleBasis, hdZ_eq,
        categoricalSMatrix_dual_left.{w'}]
      ring
    rw [hsum, horth, ← Complex.ofReal_pow, hm, Complex.ofReal_natCast]
    push_cast; rfl
  have hint_sum : _root_.IsIntegral ℤ ((((n ^ 2 : ℕ) : ℚ) / (m : ℚ) : ℚ) : ℂ) := by
    rw [hdiv]
    exact Finset.sum_induction _ (fun x : ℂ ↦ _root_.IsIntegral ℤ x) (fun _ _ a b ↦ a.add b)
      isIntegral_zero fun X _ ↦
        (SplitK0.isIntegral_ringHom_apply (sMatrixChar.{w'} Z) _).mul
          (SplitK0.isIntegral_ringHom_apply (sMatrixChar.{w'} Z) _)
  let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_ratCast_iff (R := ℤ) (K := ℂ)).mp hint_sum)
  have hzq : (z : ℚ) = ((n ^ 2 : ℕ) : ℚ) / (m : ℚ) := by simpa using hz
  have hzm : (z : ℤ) * (m : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by
    have hq := congrArg (· * (m : ℚ)) hzq
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')] at hq
    exact_mod_cast hq
  have hz0 : (0 : ℤ) ≤ z := by
    have hq0 : (0 : ℚ) ≤ (z : ℚ) := by rw [hzq]; positivity
    exact_mod_cast hq0
  refine ⟨z.toNat, ?_⟩
  have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  zify; rw [hz', mul_comm, hzm]; push_cast; rfl

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] [PivotalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
  in
private lemma isFusionSubcategory_inf
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B] :
    IsFusionSubcategory (A ⊓ B) := by
  have hEq : A ⊓ B = simpleSetObjProp { S : SimpleClasses C | A S.repr ∧ B S.repr } := by
    ext Y
    constructor
    · intro ⟨hYA, hYB⟩
      rw [simpleSetObjProp_iff]
      intro U hU
      rw [IsFusionSubcategory.eq_simpleSetObjProp A, simpleSetObjProp_iff] at hYA
      rw [IsFusionSubcategory.eq_simpleSetObjProp B, simpleSetObjProp_iff] at hYB
      exact ⟨hYA U hU, hYB U hU⟩
    · intro hY
      rw [simpleSetObjProp_iff] at hY
      constructor
      · rw [IsFusionSubcategory.eq_simpleSetObjProp A, simpleSetObjProp_iff]
        exact fun U hU ↦ (hY U hU).1
      · rw [IsFusionSubcategory.eq_simpleSetObjProp B, simpleSetObjProp_iff]
        exact fun U hU ↦ (hY U hU).2
  rw [hEq, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨⟨A.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm A.prop_unit,
           B.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm B.prop_unit⟩, ?_, ?_⟩
  · intro S ⟨hSA, hSB⟩ T ⟨hTA, hTB⟩ U hU
    have h1 : A (S.repr ⊗ T.repr) := A.prop_tensor hSA hTA
    have h2 : B (S.repr ⊗ T.repr) := B.prop_tensor hSB hTB
    rw [IsFusionSubcategory.eq_simpleSetObjProp A, simpleSetObjProp_iff] at h1
    rw [IsFusionSubcategory.eq_simpleSetObjProp B, simpleSetObjProp_iff] at h2
    exact ⟨h1 U hU, h2 U hU⟩
  · intro S ⟨hSA, hSB⟩
    exact ⟨A.prop_of_iso (SimpleClasses.dualReprIso S).symm (IsFusionSubcategory.rightDual hSA),
      B.prop_of_iso (SimpleClasses.dualReprIso S).symm (IsFusionSubcategory.rightDual hSB)⟩

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] [PivotalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
  in
private lemma isFusionSubcategory_restrictSubcat
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B] :
    let _ := fullSubcategoryRigidCategory A
    IsFusionSubcategory (fun Y : A.FullSubcategory ↦ B Y.obj) := by
  let _ := fullSubcategoryRigidCategory A
  let PA : ObjectProperty A.FullSubcategory := fun Y ↦ B Y.obj
  have hEq : PA = simpleSetObjProp { S : SimpleClasses A.FullSubcategory | B S.repr.obj } := by
    ext Y
    constructor
    · intro hBY
      rw [simpleSetObjProp_iff]
      intro U hU
      obtain ⟨f, hf⟩ := (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff Y U.repr).mp
        (by rwa [SimpleClasses.classOf_repr])
      have _ : Simple (A.ι.obj U.repr) := (simple_iff_simple_obj U.repr).1 inferInstance
      have _ : Mono (A.ι.map f) := mono_of_ne_zero_from_simple (fun h0 ↦ hf (A.ι.map_injective
        (by simpa using h0)))
      exact B.prop_of_mono (A.ι.map f) hBY
    · intro hY
      rw [simpleSetObjProp_iff] at hY
      obtain ⟨ι, hι, g, hg, _, ⟨eY⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
      let _ := hι; let _ := hg
      have hgB (i : ι) : B (g i).obj := by
        have hgi : simpleMultiplicities Y (SimpleClasses.classOf (g i)) ≠ 0 := by
          rw [TauCeti.simpleMultiplicities_eq_of_iso eY, TauCeti.simpleMultiplicities_biproduct,
            finsupp_sum_apply]
          refine ne_of_gt (lt_of_lt_of_le (b := simpleMultiplicities (g i)
            (SimpleClasses.classOf (g i))) (by
              rw [TauCeti.simpleMultiplicities_simple, Finsupp.single_eq_same]; omega)
            (Finset.single_le_sum (f := fun j ↦ simpleMultiplicities (g j)
              (SimpleClasses.classOf (g i))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))
        exact B.prop_of_iso (A.ι.mapIso (SimpleClasses.classOfReprIso (g i))) (hY _ hgi)
      have hsum : B (⨁ fun i : ι ↦ (g i).obj) :=
        B.prop_of_iso (biproduct.isoProduct (fun i : ι ↦ (g i).obj)).symm (B.prop_product hgB)
      exact B.prop_of_iso ((A.ι.mapIso eY ≪≫ A.ι.mapBiproduct g).symm) hsum
  rw [show (fun Y : A.FullSubcategory ↦ B Y.obj) = PA from rfl, hEq,
    isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨B.prop_of_iso (A.ι.mapIso (SimpleClasses.classOfReprIso _)).symm B.prop_unit,
    fun S hS T hT U hU ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨f, hf⟩ := (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff
      (S.repr ⊗ T.repr) U.repr).mp (by rwa [SimpleClasses.classOf_repr])
    have _ : Simple (A.ι.obj U.repr) := (simple_iff_simple_obj U.repr).1 inferInstance
    have _ : Mono (A.ι.map f) := mono_of_ne_zero_from_simple (fun h0 ↦ hf (A.ι.map_injective
      (by simpa using h0)))
    exact B.prop_of_mono (A.ι.map f) (B.prop_tensor hS hT)
  · exact B.prop_of_iso (A.ι.mapIso (SimpleClasses.dualReprIso S)).symm
      (IsFusionSubcategory.rightDual hS)

omit [BraidedCategory C] [PivotalCategory C] in
private lemma frobeniusPerronGlobalDim_restrictSubcat
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B] :
    let _ := fullSubcategoryRigidCategory A
    let _ : IsFusionSubcategory (fun Y : A.FullSubcategory ↦ B Y.obj) :=
      isFusionSubcategory_restrictSubcat A B
    let _ := fullSubcategoryRigidCategory (fun Y : A.FullSubcategory ↦ B Y.obj)
    let _ : IsFusionSubcategory (A ⊓ B) := isFusionSubcategory_inf A B
    let _ := fullSubcategoryRigidCategory (A ⊓ B)
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ
        (ObjectProperty.FullSubcategory (fun Y : A.FullSubcategory ↦ B Y.obj)) =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (A ⊓ B).FullSubcategory := by
  classical
  let _ := fullSubcategoryRigidCategory A
  let PA : ObjectProperty A.FullSubcategory := fun Y ↦ B Y.obj
  let _ : IsFusionSubcategory PA := isFusionSubcategory_restrictSubcat A B
  let _ := fullSubcategoryRigidCategory PA
  let _ : IsFusionSubcategory (A ⊓ B) := isFusionSubcategory_inf A B
  let _ := fullSubcategoryRigidCategory (A ⊓ B)
  dsimp only
  rw [frobeniusPerronGlobalDim_fullSubcategory PA ℂ,
    frobeniusPerronGlobalDim_fullSubcategory (A ⊓ B) ℂ]
  rw [Finset.sum_subtype (Finset.univ.filter fun S : SimpleClasses A.FullSubcategory ↦ PA S.repr)
        (p := fun S ↦ PA S.repr) (fun _ ↦ by simp)
        (fun S ↦ TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2),
      Finset.sum_subtype (Finset.univ.filter fun S : SimpleClasses C ↦ (A ⊓ B) S.repr)
        (p := fun S ↦ (A ⊓ B) S.repr) (fun _ ↦ by simp)
        (fun S ↦ TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2)]
  · let ePA : { S : SimpleClasses A.FullSubcategory // PA S.repr } ≃
        { S : SimpleClasses C // (A ⊓ B) S.repr } :=
      Equiv.ofBijective
        (fun S ↦ ⟨(simpleClassesFullSubcategoryEquiv A S.1).1, by
          have _ : Simple S.1.repr.obj := (simple_iff_simple_obj S.1.repr).1 inferInstance
          exact ⟨(simpleClassesFullSubcategoryEquiv A S.1).2,
            B.prop_of_iso (SimpleClasses.classOfReprIso S.1.repr.obj).symm S.2⟩⟩)
        ⟨fun S₁ S₂ h ↦ by
            have hv : (simpleClassesFullSubcategoryEquiv A S₁.1).1 =
                (simpleClassesFullSubcategoryEquiv A S₂.1).1 := Subtype.mk.inj h
            exact Subtype.ext <|
              (simpleClassesFullSubcategoryEquiv A).injective (Subtype.ext hv),
         fun ⟨S, hSA, hSB⟩ ↦ by
          let T := (simpleClassesFullSubcategoryEquiv A).symm ⟨S, hSA⟩
          have _ : Simple T.repr.obj := (simple_iff_simple_obj T.repr).1 inferInstance
          have hTS : (simpleClassesFullSubcategoryEquiv A T).1 = S :=
            congrArg Subtype.val ((simpleClassesFullSubcategoryEquiv A).apply_symm_apply ⟨S, hSA⟩)
          have hBT : B T.repr.obj := by
            have heq : SimpleClasses.classOf T.repr.obj = S := hTS
            obtain ⟨iso⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp
              (heq.trans (SimpleClasses.classOf_repr S).symm)
            exact B.prop_of_iso iso.symm hSB
          exact ⟨⟨T, hBT⟩, Subtype.ext hTS⟩⟩
    refine Fintype.sum_equiv ePA _ _ fun S ↦ ?_
    have _ : Simple S.1.repr.obj := (simple_iff_simple_obj S.1.repr).1 inferInstance
    change TauCeti.frobeniusPerronDim.{w'} ℂ S.1.repr ^ 2 =
      TauCeti.frobeniusPerronDim.{w'} ℂ (simpleClassesFullSubcategoryEquiv A S.1).1.repr ^ 2
    rw [frobeniusPerronDim_fullSubcategory_eq A ℂ S.1.repr]
    have hcl : (simpleClassesFullSubcategoryEquiv A S.1).1 = SimpleClasses.classOf S.1.repr.obj :=
      rfl
    rw [hcl, TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso S.1.repr.obj)]

/-- If `A` and `B` are fusion subcategories of `C` with coprime integer Frobenius–Perron
dimensions, then every simple object lying in both `A` and `B` is isomorphic to `𝟙_ C`. -/
theorem coprime_inter_nonempty_iso_unit
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂)
    (hd₁ : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ A.FullSubcategory = (d₁ : ℝ))
    (hd₂ : let _ := fullSubcategoryRigidCategory B
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ B.FullSubcategory = (d₂ : ℝ))
    {X : C} [Simple X] (hXA : A X) (hXB : B X) :
    Nonempty (X ≅ 𝟙_ C) := by
  classical
  let P : ObjectProperty C := A ⊓ B
  let _ : IsFusionSubcategory P := isFusionSubcategory_inf A B
  let _ : IsFusionSubcategory (B ⊓ A) := isFusionSubcategory_inf B A
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryPivotalCategory A
  let _ := fullSubcategoryRigidCategory B
  let _ := fullSubcategoryPivotalCategory B
  let _ := fullSubcategoryRigidCategory P
  let _ := fullSubcategoryRigidCategory (B ⊓ A)
  have hposA : ∀ Y : A.FullSubcategory,
      TauCeti.leftDim Y = (TauCeti.frobeniusPerronDim.{w'} ℂ Y : ℂ) • 𝟙 (𝟙_ A.FullSubcategory) :=
    fun Y ↦ by
      apply ObjectProperty.hom_ext
      rw [leftDim_fullSubcategory A Y, hpos Y.obj, frobeniusPerronDim_fullSubcategory_eq A ℂ Y]; rfl
  have hposB : ∀ Y : B.FullSubcategory,
      TauCeti.leftDim Y = (TauCeti.frobeniusPerronDim.{w'} ℂ Y : ℂ) • 𝟙 (𝟙_ B.FullSubcategory) :=
    fun Y ↦ by
      apply ObjectProperty.hom_ext
      rw [leftDim_fullSubcategory B Y, hpos Y.obj, frobeniusPerronDim_fullSubcategory_eq B ℂ Y]; rfl
  let PA : ObjectProperty A.FullSubcategory := fun Y ↦ B Y.obj
  let PB : ObjectProperty B.FullSubcategory := fun Y ↦ A Y.obj
  let _ : IsFusionSubcategory PA := isFusionSubcategory_restrictSubcat A B
  let _ : IsFusionSubcategory PB := isFusionSubcategory_restrictSubcat B A
  let _ := fullSubcategoryRigidCategory PA
  let _ := fullSubcategoryRigidCategory PB
  obtain ⟨k, hk⟩ := isWeaklyIntegral_fullSubcategory (C := A.FullSubcategory) ⟨d₁, hd₁⟩ PA
  have hPA_eq_P : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ PA.FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory :=
    frobeniusPerronGlobalDim_restrictSubcat A B
  have hPB_eq_P : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ PB.FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory := by
    rw [frobeniusPerronGlobalDim_restrictSubcat B A,
      frobeniusPerronGlobalDim_fullSubcategory (B ⊓ A) ℂ,
      frobeniusPerronGlobalDim_fullSubcategory P ℂ]
    refine Finset.sum_congr (by ext S; simp [P, and_comm]) fun _ _ ↦ rfl
  have hPB_k : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ PB.FullSubcategory = (k : ℝ) := by
    rw [hPB_eq_P, ← hPA_eq_P, hk]
  have hdvd1 : k ∣ d₁ ^ 2 := frobeniusPerronGlobalDim_subcat_dvd_sq hposA hd₁ PA hk
  have hdvd2 : k ∣ d₂ ^ 2 := frobeniusPerronGlobalDim_subcat_dvd_sq hposB hd₂ PB hPB_k
  have hk1 : k = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow 2 2) hdvd1 hdvd2
  have hP1 : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory = 1 := by
    rw [← hPA_eq_P, hk, hk1, Nat.cast_one]
  by_contra hne
  have hne_cls : SimpleClasses.classOf X ≠ SimpleClasses.classOf (𝟙_ C) := fun h ↦
    hne ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp h)
  have hP_X : P (SimpleClasses.classOf X).repr :=
    ⟨A.prop_of_iso (SimpleClasses.classOfReprIso X).symm hXA,
     B.prop_of_iso (SimpleClasses.classOfReprIso X).symm hXB⟩
  have hP_1 : P (SimpleClasses.classOf (𝟙_ C)).repr :=
    ⟨A.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm A.prop_unit,
     B.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm B.prop_unit⟩
  have hpair : ({SimpleClasses.classOf X, SimpleClasses.classOf (𝟙_ C)} : Finset (SimpleClasses C))
      ⊆ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr) := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hS with rfl | rfl <;> assumption
  have hle :
      TauCeti.frobeniusPerronDim.{w'} ℂ (SimpleClasses.classOf X).repr ^ 2 +
        TauCeti.frobeniusPerronDim.{w'} ℂ (SimpleClasses.classOf (𝟙_ C)).repr ^ 2 ≤
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory := by
    rw [frobeniusPerronGlobalDim_fullSubcategory P ℂ]
    calc _ = ∑ S ∈ ({SimpleClasses.classOf X, SimpleClasses.classOf (𝟙_ C)} :
                Finset (SimpleClasses C)),
              TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 := by
            rw [Finset.sum_pair hne_cls]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ ↦ sq_nonneg _
  have hge1 : 1 ≤ TauCeti.frobeniusPerronDim.{w'} ℂ (SimpleClasses.classOf X).repr :=
    TauCeti.one_le_frobeniusPerronDim ℂ (Simple.not_isZero _)
  have hge2 : 1 ≤ TauCeti.frobeniusPerronDim.{w'} ℂ (SimpleClasses.classOf (𝟙_ C)).repr :=
    TauCeti.one_le_frobeniusPerronDim ℂ (Simple.not_isZero _)
  nlinarith

end Divisibility

end PaperLib.CategoryTheory
