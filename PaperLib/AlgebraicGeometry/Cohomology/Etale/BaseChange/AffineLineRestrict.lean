/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AffineComplement
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleFiniteLocalization

/-!
# Open-Immersion Restriction Invariance of Relative Étale Cohomology

For any open immersion `j : W ↪ X`, any open immersion `u : U' ↪ W`, any abelian étale sheaf `F`
on `X`, and any degree `q : ℕ`, establishes via injective dimension shifting on
`Scheme.smallEtaleTopology` the existence of an additive isomorphism
`H^q_{(W, U')}(X, F) ≃+ H^q_{(W, U')}(W, F|_W)` (Milne, *Étale Cohomology*, Ch. III Prop. 1.27;
SGA 4 Exposé VIII).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
  TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale
open Ext (mk₀)

universe u

namespace PaperLib

section

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtAb (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private theorem ext_dimShift_one_abstract {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D] (R_X : C) (R_W : D)
    {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    {T : ShortComplex D} (hT : T.ShortExact) [Injective T.X₂]
    (eI : Ext.{u} R_X S.X₂ 0 ≃+ Ext.{u} R_W T.X₂ 0)
    (eQ : Ext.{u} R_X S.X₃ 0 ≃+ Ext.{u} R_W T.X₃ 0)
    (hcomm : ∀ x : Ext.{u} R_X S.X₂ 0,
      eQ (x.comp (mk₀ S.g) (add_zero 0)) = (eI x).comp (mk₀ T.g) (add_zero 0)) :
    Nonempty (Ext.{u} R_X S.X₁ 1 ≃+ Ext.{u} R_W T.X₁ 1) := by
  have _ : Subsingleton (Ext.{u} R_X S.X₂ 1) := Ext.subsingleton_of_injective R_X S.X₂ 0
  have _ : Subsingleton (Ext.{u} R_W T.X₂ 1) := Ext.subsingleton_of_injective R_W T.X₂ 0
  let f₁ := (mk₀ S.g).postcomp R_X (add_zero 0)
  let g₁ := hS.extClass.postcomp R_X (a := 0) (b := 1) rfl
  let f₂ := (mk₀ T.g).postcomp R_W (add_zero 0)
  let g₂ := hT.extClass.postcomp R_W (a := 0) (b := 1) rfl
  have hmkQ : ∀ {A B G : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]
      (f : A →+ B) (g : B →+ G), Function.Exact f g → Function.Surjective g →
      (B ⧸ f.range) ≃+ G := fun f g hex hsurj ↦
    (QuotientAddGroup.quotientAddEquivOfEq (by
      ext x; exact (AddMonoidHom.mem_range.trans (hex x).symm).trans
        AddMonoidHom.mem_ker.symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hsurj)
  let q₁ := hmkQ f₁ g₁
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' R_X hS 0 1 rfl))
    (fun y ↦ Ext.covariant_sequence_exact₁ R_X hS y (Subsingleton.elim _ _) rfl)
  let q₂ := hmkQ f₂ g₂
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' R_W hT 0 1 rfl))
    (fun y ↦ Ext.covariant_sequence_exact₁ R_W hT y (Subsingleton.elim _ _) rfl)
  let eQuot := QuotientAddGroup.congr f₁.range f₂.range eQ (by
    ext y; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eI x, (hcomm x).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨f₁ (eI.symm z), ⟨eI.symm z, rfl⟩,
        (hcomm (eI.symm z)).trans (by rw [eI.apply_symm_apply]; exact hz)⟩)
  exact ⟨q₁.symm.trans (eQuot.trans q₂)⟩

private theorem ext_dimShift_succ_abstract {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D] (R_X : C) (R_W : D) (q : ℕ)
    {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    {T : ShortComplex D} (hT : T.ShortExact) [Injective T.X₂]
    (ih : Ext.{u} R_X S.X₃ (q + 1) ≃+ Ext.{u} R_W T.X₃ (q + 1)) :
    Nonempty (Ext.{u} R_X S.X₁ (q + 2) ≃+ Ext.{u} R_W T.X₁ (q + 2)) := by
  have _ : Subsingleton (Ext.{u} R_X S.X₂ (q + 1)) := Ext.subsingleton_of_injective R_X S.X₂ q
  have _ : Subsingleton (Ext.{u} R_X S.X₂ (q + 2)) := Ext.subsingleton_of_injective R_X S.X₂ (q + 1)
  have _ : Subsingleton (Ext.{u} R_W T.X₂ (q + 1)) := Ext.subsingleton_of_injective R_W T.X₂ q
  have _ : Subsingleton (Ext.{u} R_W T.X₂ (q + 2)) := Ext.subsingleton_of_injective R_W T.X₂ (q + 1)
  let δ₁ := hS.extClass.postcomp R_X (a := q + 1) (b := q + 2) rfl
  let δ₂ := hT.extClass.postcomp R_W (a := q + 1) (b := q + 2) rfl
  have hbij₁ : Function.Bijective δ₁ :=
    ⟨fun a b hab ↦ sub_eq_zero.mp (by
      change a.comp hS.extClass rfl = b.comp hS.extClass rfl at hab
      obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ R_X hS (a - b) rfl
        (by rw [Ext.sub_comp, hab, sub_self])
      rw [← hw, Subsingleton.elim w 0, Ext.zero_comp]),
     fun y ↦ Ext.covariant_sequence_exact₁ R_X hS y (Subsingleton.elim _ _) rfl⟩
  have hbij₂ : Function.Bijective δ₂ :=
    ⟨fun a b hab ↦ sub_eq_zero.mp (by
      change a.comp hT.extClass rfl = b.comp hT.extClass rfl at hab
      obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ R_W hT (a - b) rfl
        (by rw [Ext.sub_comp, hab, sub_self])
      rw [← hw, Subsingleton.elim w 0, Ext.zero_comp]),
     fun y ↦ Ext.covariant_sequence_exact₁ R_W hT y (Subsingleton.elim _ _) rfl⟩
  exact ⟨(AddEquiv.ofBijective δ₁ hbij₁).symm.trans (ih.trans (AddEquiv.ofBijective δ₂ hbij₂))⟩

private def sheafRestrictRelH'ZeroIso {X W U' : Scheme.{u}} (j : W ⟶ X) (u : U' ⟶ W)
    [IsOpenImmersion j] [IsOpenImmersion u] (F : EtAb X) :
    let R : EtAb X ⥤ EtAb W := Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
    let uW := (Scheme.Etale.mkIdTerminal W).from (Scheme.Etale.mk u)
    let ov : W.Etale ⥤ X.Etale :=
      (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
        Over.forget (Scheme.Etale.mk j)
    let uX := ov.map uW
    F.relativeH' uX 0 ≃+ (R.obj F).relativeH' uW 0 :=
  let R : EtAb X ⥤ EtAb W := Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
  let uW := (Scheme.Etale.mkIdTerminal W).from (Scheme.Etale.mk u)
  let ov : W.Etale ⥤ X.Etale :=
    (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
      Over.forget (Scheme.Etale.mk j)
  let uX := ov.map uW
  (Sheaf.relativeH'.zeroEquiv F uX).trans (Sheaf.relativeH'.zeroEquiv (R.obj F) uW).symm

private theorem sheafRestrictRelH'ZeroIso_naturality {X W U' : Scheme.{u}} (j : W ⟶ X) (u : U' ⟶ W)
    [IsOpenImmersion j] [IsOpenImmersion u] {F G : EtAb X} (φ : F ⟶ G) :
    let R : EtAb X ⥤ EtAb W := Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
    let uW := (Scheme.Etale.mkIdTerminal W).from (Scheme.Etale.mk u)
    let ov : W.Etale ⥤ X.Etale :=
      (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
        Over.forget (Scheme.Etale.mk j)
    let uX := ov.map uW
    ∀ x : F.relativeH' uX 0,
      sheafRestrictRelH'ZeroIso j u G (x.comp (mk₀ φ) (add_zero 0)) =
        (sheafRestrictRelH'ZeroIso j u F x).comp (mk₀ (R.map φ)) (add_zero 0) := by
  intro R uW ov uX x
  have hcancel : ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (e₁ : A ≃+ B) (e₂ : C ≃+ B) (a : A), e₂ ((e₁.trans e₂.symm) a) = e₁ a :=
    fun e₁ e₂ a ↦ e₂.apply_symm_apply (e₁ a)
  apply (Sheaf.relativeH'.zeroEquiv (R.obj G) uW).injective; apply Subtype.ext
  have hR := Sheaf.relativeH'.coe_zeroEquiv_naturality_right
    (i := uW) (R.map φ) (sheafRestrictRelH'ZeroIso j u F x)
  have hL := Sheaf.relativeH'.coe_zeroEquiv_naturality_right (i := uX) φ x
  have hG : (Sheaf.relativeH'.zeroEquiv (R.obj G) uW)
      (sheafRestrictRelH'ZeroIso j u G (x.comp (mk₀ φ) (add_zero 0))) =
      (Sheaf.relativeH'.zeroEquiv G uX) (x.comp (mk₀ φ) (add_zero 0)) :=
    hcancel (Sheaf.relativeH'.zeroEquiv G uX) (Sheaf.relativeH'.zeroEquiv (R.obj G) uW) _
  have hF : (Sheaf.relativeH'.zeroEquiv (R.obj F) uW) (sheafRestrictRelH'ZeroIso j u F x) =
      (Sheaf.relativeH'.zeroEquiv F uX) x :=
    hcancel (Sheaf.relativeH'.zeroEquiv F uX) (Sheaf.relativeH'.zeroEquiv (R.obj F) uW) x
  exact (congrArg Subtype.val hG).trans (hL.trans ((congrArg
    (((R.map φ).hom.app (op (Scheme.Etale.mk (𝟙 W)))) ·)
    (congrArg Subtype.val hF.symm)).trans hR.symm))

private theorem sheafRestrict_preservesFiniteLimits {X W : Scheme.{u}} (j : W ⟶ X)
    [IsOpenImmersion j] :
    PreservesFiniteLimits
      (Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u} : EtAb X ⥤ EtAb W) :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _
    (etaleSheafRestrictIsoPullback j Ab.{u}).symm
    (j.instPreservesFiniteLimitsSmallEtalePullback Ab.{u})

private theorem sheafRestrict_preservesFiniteColimits {X W : Scheme.{u}} (j : W ⟶ X)
    [IsOpenImmersion j] :
    PreservesFiniteColimits
      (Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u} : EtAb X ⥤ EtAb W) := by
  have _ : PreservesColimitsOfSize.{0, 0}
      (Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u} : EtAb X ⥤ EtAb W) :=
    (etaleSheafRestrictAdj j Ab.{u}).leftAdjoint_preservesColimits.{0, 0}
  exact inferInstance

private theorem sheafRestrict_preservesZeroMorphisms {X W : Scheme.{u}} (j : W ⟶ X)
    [IsOpenImmersion j] :
    (Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u} :
      EtAb X ⥤ EtAb W).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ rfl⟩

/-- **Open-immersion restriction invariance of relative étale cohomology**: for any open immersions
`j : W ↪ X` and `u : U' ↪ W`, any degree `q : ℕ`, and any abelian étale sheaf `F` on `X`,
restricting `F` along `j` preserves relative étale cohomology of the pair `(W, U')`. -/
theorem nonempty_sheafRestrict_relativeH'_addEquiv {X W U' : Scheme.{u}} (j : W ⟶ X) (u : U' ⟶ W)
    [IsOpenImmersion j] [IsOpenImmersion u] : ∀ (q : ℕ)
      (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}),
    let R : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf W.smallEtaleTopology AddCommGrpCat.{u} :=
      Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) AddCommGrpCat.{u}
    let uW := (Scheme.Etale.mkIdTerminal W).from (Scheme.Etale.mk u)
    let ov : W.Etale ⥤ X.Etale :=
      (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
        Over.forget (Scheme.Etale.mk j)
    let uX := ov.map uW
    Nonempty (F.relativeH' uX q ≃+ (R.obj F).relativeH' uW q)
  | 0, F => ⟨sheafRestrictRelH'ZeroIso j u F⟩
  | 1, F => by
      let R : EtAb X ⥤ EtAb W := Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
      let uW := (Scheme.Etale.mkIdTerminal W).from (Scheme.Etale.mk u)
      let ov : W.Etale ⥤ X.Etale :=
        (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
          Over.forget (Scheme.Etale.mk j)
      let uX := ov.map uW
      let S := TauCeti.injectiveCokernelSequence F
      have hS := TauCeti.injectiveCokernelSequence_shortExact F
      have _ : PreservesFiniteLimits R := sheafRestrict_preservesFiniteLimits j
      have _ : PreservesFiniteColimits R := sheafRestrict_preservesFiniteColimits j
      have _ : R.PreservesZeroMorphisms := sheafRestrict_preservesZeroMorphisms j
      have hSR := hS.map_of_exact R
      have _ : Injective (S.map R).X₂ :=
        Injective.of_iso ((etaleSheafRestrictIsoPullback j Ab.{u}).symm.app S.X₂)
          (injective_smallEtalePullback_of_etale j S.X₂)
      exact ext_dimShift_one_abstract
        (relativeFreeYonedaSheaf X.smallEtaleTopology uX)
        (relativeFreeYonedaSheaf W.smallEtaleTopology uW)
        hS hSR (sheafRestrictRelH'ZeroIso j u S.X₂) (sheafRestrictRelH'ZeroIso j u S.X₃)
        (sheafRestrictRelH'ZeroIso_naturality j u S.g)
  | q + 2, F => by
      let R : EtAb X ⥤ EtAb W := Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
      let uW := (Scheme.Etale.mkIdTerminal W).from (Scheme.Etale.mk u)
      let ov : W.Etale ⥤ X.Etale :=
        (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
          Over.forget (Scheme.Etale.mk j)
      let uX := ov.map uW
      let S := TauCeti.injectiveCokernelSequence F
      have hS := TauCeti.injectiveCokernelSequence_shortExact F
      have _ : PreservesFiniteLimits R := sheafRestrict_preservesFiniteLimits j
      have _ : PreservesFiniteColimits R := sheafRestrict_preservesFiniteColimits j
      have _ : R.PreservesZeroMorphisms := sheafRestrict_preservesZeroMorphisms j
      have hSR := hS.map_of_exact R
      have _ : Injective (S.map R).X₂ :=
        Injective.of_iso ((etaleSheafRestrictIsoPullback j Ab.{u}).symm.app S.X₂)
          (injective_smallEtalePullback_of_etale j S.X₂)
      obtain ⟨ih⟩ := nonempty_sheafRestrict_relativeH'_addEquiv j u (q + 1) S.X₃
      exact ext_dimShift_succ_abstract
        (relativeFreeYonedaSheaf X.smallEtaleTopology uX)
        (relativeFreeYonedaSheaf W.smallEtaleTopology uW) q hS hSR ih

end

end PaperLib
