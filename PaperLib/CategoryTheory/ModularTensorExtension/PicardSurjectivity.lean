module

public import PaperLib.CategoryTheory.ModularTensorExtension.TwistedCenterComponent
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Simple.Endomorphism
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Picard Surjectivity via Indecomposable Components of the Twisted Drinfeld Center

Proves the existence half of the Etingof--Nikshych--Ostrik Picard braided autoequivalence
classification (ENO 2010, *Quantum Topol.* 1, 209--273, Theorem 5.2): for every modular tensor
category `B` over `ℂ` realizing a modular Verlinde fusion ring `M` and every additive `ℂ`-linear
braided autoequivalence `σ` on `B`, an indecomposable `B`-module component `Mod` of
`TwistedCenter B σ` is `α`-invertible and represents `σ`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction ExactPairing
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti HasRightDual

universe v₁ v₂ u₁ u₂

/-! ### Full Faithfulness of `alphaPlus` on an Indecomposable Component -/

section AlphaPlusFullyFaithful

variable
  {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B] [PivotalCategory B]
  [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]
  {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₁]

private lemma tensorRight_unit_aux {D : Type*} [Category* D] [MonoidalCategory D]
    {A C : D} (k : 𝟙_ D ⟶ A ⊗ C) :
    (ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ k ≫ (α_ (𝟙_ D) A C).inv ≫ (λ_ A).hom ▷ C = k := by
  monoidal

omit [BraidedCategory B] [SphericalCategory B] [BalancedCategory B] [RibbonCategory B] in
/-- On a nonzero indecomposable finite semisimple left `B`-module category `M₁`, the identity
endofunctor `LeftLinearFunctor.id B M₁` is simple. -/
private lemma simple_id_of_indecomposable {I : Type*} [Finite I] (hb : IsBilinearLeftAction ℂ B M₁)
    {e : I ≃ SimpleClasses B}
    (hne : Nonempty (SimpleClasses M₁))
    (hindec : ∀ a b : SimpleClasses M₁,
      ∃ k : I, simpleMultiplicities ((e k).repr ⊙ₗ a.repr) b ≠ 0) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
    Simple (LeftLinearFunctor.id B M₁) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  let _ := LeftLinearFunctor.isFiniteSemisimpleCategory (B := B) (M₁ := M₁) (M₂ := M₁) hb hb
  obtain ⟨a₀⟩ := hne
  have hscalar : ∀ τ : LeftLinearFunctor.id B M₁ ⟶ LeftLinearFunctor.id B M₁,
      ∃ c : ℂ, τ = c • 𝟙 (LeftLinearFunctor.id B M₁) := by
    intro τ
    let app (a : SimpleClasses M₁) : a.repr ⟶ a.repr := τ.hom.app a.repr
    let c (a : SimpleClasses M₁) : ℂ := endAlgEquivOfSimple ℂ a.repr (End.of (app a))
    have hc (a : SimpleClasses M₁) : app a = c a • 𝟙 a.repr :=
      (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (app a))).symm
    have hconst (a : SimpleClasses M₁) : c a = c a₀ := by
      obtain ⟨k, hk⟩ := hindec a₀ a
      have hk' : simpleMultiplicities ((e k).repr ⊙ₗ a₀.repr)
          (SimpleClasses.classOf a.repr) ≠ 0 := by
        simpa [SimpleClasses.classOf_repr] using hk
      obtain ⟨f, hf⟩ := (simpleMultiplicities_apply_classOf_ne_zero_iff _ _).mp hk'
      let appK : (e k).repr ⊙ₗ a₀.repr ⟶ (e k).repr ⊙ₗ a₀.repr :=
        τ.hom.app ((e k).repr ⊙ₗ a₀.repr)
      have hnat : f ≫ appK = app a ≫ f := τ.hom.naturality f
      have hll : appK = (e k).repr ⊴ₗ app a₀ := by
        have h1 := NatTrans.IsLeftLinear.μₗ_comp_app τ.hom (e k).repr a₀.repr
        change 𝟙 ((e k).repr ⊙ₗ a₀.repr) ≫ appK =
          (e k).repr ⊴ₗ app a₀ ≫ 𝟙 ((e k).repr ⊙ₗ a₀.repr) at h1
        simpa only [id_comp, comp_id] using h1
      rw [hll, hc a, hc a₀, actionHomRight_smul hb, actionHomRight_id, Linear.smul_comp,
        Linear.comp_smul, id_comp, comp_id] at hnat
      by_contra hne_c
      have hsub : (c a - c a₀) • f = 0 := by rw [sub_smul, sub_eq_zero]; exact hnat.symm
      exact hf ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_c))
    refine ⟨c a₀, ?_⟩
    ext X
    rw [LeftLinearFunctor.smul_hom_app hb, LeftLinearFunctor.id_hom, NatTrans.id_app]
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι; let _ := hf; let _ := hbf
    let appX : X ⟶ X := τ.hom.app X
    change appX = c a₀ • 𝟙 X
    rw [← cancel_epi d.inv, ← cancel_mono d.hom]
    refine biproduct.hom_ext' _ _ fun r ↦ ?_
    let a : SimpleClasses M₁ := SimpleClasses.classOf (f r)
    let iso : f r ≅ a.repr := (SimpleClasses.classOfReprIso (f r)).symm
    let appR : f r ⟶ f r := τ.hom.app (f r)
    have hfr : appR = c a₀ • 𝟙 (f r) := by
      have hnat : iso.hom ≫ app a = appR ≫ iso.hom := τ.hom.naturality iso.hom
      rw [hc a, hconst a, Linear.comp_smul, comp_id] at hnat
      have := congrArg (· ≫ iso.inv) hnat.symm
      simpa only [assoc, iso.hom_inv_id, comp_id, Linear.smul_comp] using this
    have hnat1 : (biproduct.ι f r ≫ d.inv) ≫ appX = appR ≫ biproduct.ι f r ≫ d.inv :=
      τ.hom.naturality (biproduct.ι f r ≫ d.inv)
    calc
      biproduct.ι f r ≫ (d.inv ≫ appX) ≫ d.hom
          = ((biproduct.ι f r ≫ d.inv) ≫ appX) ≫ d.hom := by simp only [assoc]
      _ = (appR ≫ biproduct.ι f r ≫ d.inv) ≫ d.hom := by rw [hnat1]
      _ = c a₀ • biproduct.ι f r := by
        rw [hfr]; simp only [Linear.smul_comp, id_comp, assoc, d.inv_hom_id, comp_id]
      _ = biproduct.ι f r ≫ (d.inv ≫ (c a₀ • 𝟙 X)) ≫ d.hom := by
        simp only [Linear.comp_smul, Linear.smul_comp, comp_id, d.inv_hom_id]
  have hid_ne : (𝟙 (LeftLinearFunctor.id B M₁) :
      LeftLinearFunctor.id B M₁ ⟶ LeftLinearFunctor.id B M₁) ≠ 0 := by
    intro h0
    have ha : (𝟙 a₀.repr : a₀.repr ⟶ a₀.repr) = 0 := by
      have h1 := congrArg (fun k : LeftLinearFunctor.id B M₁ ⟶ LeftLinearFunctor.id B M₁ ↦
        (k.hom.app a₀.repr : a₀.repr ⟶ a₀.repr)) h0
      exact h1.trans (LeftLinearFunctor.zero_hom_app hb (LeftLinearFunctor.id B M₁)
        (LeftLinearFunctor.id B M₁) a₀.repr)
    exact CategoryTheory.id_ne_zero a₀.repr ha
  let eqv : ℂ ≃ₗ[ℂ] (LeftLinearFunctor.id B M₁ ⟶ LeftLinearFunctor.id B M₁) :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ c • 𝟙 (LeftLinearFunctor.id B M₁)
        map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ _
        map_smul' := fun r c ↦ by simp [smul_smul] }
      ⟨fun c₁ c₂ hEq ↦ by
          by_contra hne_c
          have hsub : (c₁ - c₂) • (𝟙 (LeftLinearFunctor.id B M₁) :
              LeftLinearFunctor.id B M₁ ⟶ LeftLinearFunctor.id B M₁) = 0 := by
            rw [sub_smul, sub_eq_zero]; exact hEq
          exact hid_ne ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_c)),
        fun τ ↦ by obtain ⟨c, hc⟩ := hscalar τ; exact ⟨c, hc.symm⟩⟩
  have hrank : finrank ℂ (LeftLinearFunctor.id B M₁ ⟶ LeftLinearFunctor.id B M₁) = 1 := by
    rw [← eqv.finrank_eq, Module.finrank_self]
  exact simple_of_finrank_end_eq_one ℂ (LeftLinearFunctor.id B M₁) hrank

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}

omit [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] in
/-- When `M₁` represents `σ` via `e₁`, `Hom(id, α⁺(S_j)) = 0` for `j ≠ M.unit`. -/
private lemma subsingleton_hom_id_alphaPlusObj_of_ne_unit (hb : IsBilinearLeftAction ℂ B M₁)
    {σ : BraidedAutoequiv B} {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    {j : I} (hj : j ≠ M.unit) :
    Subsingleton (LeftLinearFunctor.id B M₁ ⟶ alphaPlusObj B M₁ (e j).repr) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb
  have hid : ∀ k : I,
      monodromyTrace e₁ e₁ (e k).repr (LeftLinearFunctor.id B M₁) =
        (M.sMatrix k M.unit / (M.qdim M.unit : ℂ)) • 𝟙 (LeftLinearFunctor.id B M₁) := fun k ↦ by
    rw [monodromyTrace_id hb h e₁ k, M.sMatrix_unit_right k, M.qdim_unit,
      Complex.ofReal_one, div_one]
  have hp_id : verlindeProj hb h e₁ e₁ M.unit (LeftLinearFunctor.id B M₁) =
      𝟙 (LeftLinearFunctor.id B M₁) := by
    rw [verlindeProj_of_simple hb h e₁ e₁ hid M.unit]; simp
  have hp_j : verlindeProj hb h e₁ e₁ M.unit (alphaPlusObj B M₁ (e j).repr) = 0 := by
    rw [verlindeProj_of_simple hb h e₁ e₁ (fun k ↦ monodromyTrace_alphaPlusObj hb h e₁ k j) M.unit]
    simp [hj]
  refine ⟨fun τ₁ τ₂ ↦ ?_⟩
  have hzero (τ : LeftLinearFunctor.id B M₁ ⟶ alphaPlusObj B M₁ (e j).repr) : τ = 0 := by
    calc
      τ = 𝟙 (LeftLinearFunctor.id B M₁) ≫ τ := (id_comp τ).symm
      _ = verlindeProj hb h e₁ e₁ M.unit (LeftLinearFunctor.id B M₁) ≫ τ := by rw [hp_id]
      _ = τ ≫ verlindeProj hb h e₁ e₁ M.unit (alphaPlusObj B M₁ (e j).repr) :=
        (verlindeProj_naturality hb h e₁ e₁ M.unit τ).symm
      _ = 0 := by rw [hp_j, comp_zero]
  rw [hzero τ₁, hzero τ₂]

/-- Under `Simple (id B M₁)` and `e₁`, `f ↦ εIso.hom ≫ α⁺(f)` is a bijection
`(𝟙_ B ⟶ X) → (id B M₁ ⟶ α⁺(X))` for every `X : B`. -/
private lemma bijective_unit_alphaPlus_map (hb : IsBilinearLeftAction ℂ B M₁)
    {σ : BraidedAutoequiv B} {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (hSimple_id : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
      Simple (LeftLinearFunctor.id B M₁)) (X : B) :
    Function.Bijective (fun f : 𝟙_ B ⟶ X ↦
      (Functor.Monoidal.εIso (alphaPlus B M₁)).hom ≫ (alphaPlus B M₁).map f) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb
  let _ : Simple (LeftLinearFunctor.id B M₁) := hSimple_id
  let _ : (alphaPlus B M₁).Additive := alphaPlus_additive hb
  let _ : Functor.Linear ℂ (alphaPlus B M₁) := alphaPlus_linear hb
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  have _ : ∀ U V : LeftLinearEnd B M₁, FiniteDimensional ℂ (U ⟶ V) := fun U V ↦
    LeftLinearFunctor.finiteDimensional_hom hb hb U V
  have hsimple (S : B) [Simple S] :
      Function.Bijective (fun f : 𝟙_ B ⟶ S ↦
        (Functor.Monoidal.εIso (alphaPlus B M₁)).hom ≫ (alphaPlus B M₁).map f) := by
    by_cases hIso : Nonempty (𝟙_ B ≅ S)
    · obtain ⟨u⟩ := hIso
      let w : LeftLinearFunctor.id B M₁ ≅ (alphaPlus B M₁).obj S :=
        Functor.Monoidal.εIso (alphaPlus B M₁) ≪≫ (alphaPlus B M₁).mapIso u
      have hw : w.hom = (Functor.Monoidal.εIso (alphaPlus B M₁)).hom ≫
          (alphaPlus B M₁).map u.hom := rfl
      constructor
      · intro f₁ f₂ hEq
        obtain ⟨c₁, hc₁⟩ := endomorphism_simple_eq_smul_id ℂ (f₁ ≫ u.inv)
        obtain ⟨c₂, hc₂⟩ := endomorphism_simple_eq_smul_id ℂ (f₂ ≫ u.inv)
        have hf₁ : f₁ = c₁ • u.hom := by
          have := congrArg (· ≫ u.hom) hc₁
          simpa only [assoc, u.inv_hom_id, comp_id, Linear.smul_comp, id_comp] using this.symm
        have hf₂ : f₂ = c₂ • u.hom := by
          have := congrArg (· ≫ u.hom) hc₂
          simpa only [assoc, u.inv_hom_id, comp_id, Linear.smul_comp, id_comp] using this.symm
        rw [hf₁, hf₂] at hEq ⊢
        simp only [(alphaPlus B M₁).map_smul, Linear.comp_smul, ← hw] at hEq
        have hc : c₁ • 𝟙 (LeftLinearFunctor.id B M₁) = c₂ • 𝟙 (LeftLinearFunctor.id B M₁) := by
          have := congrArg (· ≫ w.inv) hEq
          simpa only [Linear.smul_comp, w.hom_inv_id] using this
        rw [eq_of_smul_id_eq_smul_id hc]
      · intro τ
        obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (τ ≫ w.inv)
        refine ⟨c • u.hom, ?_⟩
        dsimp only
        rw [(alphaPlus B M₁).map_smul, Linear.comp_smul, ← hw]
        have := congrArg (· ≫ w.hom) hc
        simpa only [assoc, w.inv_hom_id, comp_id, Linear.smul_comp, id_comp] using this
    · let j : I := e.symm (SimpleClasses.classOf S)
      have hj : j ≠ M.unit := by
        intro hEq
        apply hIso
        have hcls : SimpleClasses.classOf S = SimpleClasses.classOf (𝟙_ B) := by
          rw [← h.map_unit, ← hEq, e.apply_symm_apply]
        exact (SimpleClasses.classOf_eq_iff_nonempty_iso (𝟙_ B) S).mp hcls.symm
      have hS : S ≅ (e j).repr := by simpa [j] using (SimpleClasses.classOfReprIso S).symm
      have _ : Subsingleton (𝟙_ B ⟶ S) := by
        refine ⟨fun f₁ f₂ ↦ ?_⟩
        have hz (f : 𝟙_ B ⟶ S) : f = 0 := by
          by_contra hf
          have _ : IsIso f := isIso_of_hom_simple hf
          exact hIso ⟨asIso f⟩
        rw [hz f₁, hz f₂]
      have _ : Subsingleton (LeftLinearFunctor.id B M₁ ⟶ (alphaPlus B M₁).obj S) := by
        have hsub := subsingleton_hom_id_alphaPlusObj_of_ne_unit hb h e₁ hj
        refine ⟨fun τ₁ τ₂ ↦ ?_⟩
        have hEq : τ₁ ≫ (alphaPlus B M₁).map hS.hom = τ₂ ≫ (alphaPlus B M₁).map hS.hom :=
          hsub.elim _ _
        have := congrArg (· ≫ (alphaPlus B M₁).map hS.inv) hEq
        simpa only [assoc, ← (alphaPlus B M₁).map_comp, hS.hom_inv_id,
          (alphaPlus B M₁).map_id, comp_id] using this
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun τ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf; let _ := hbf
  constructor
  · intro g₁ g₂ hEq
    rw [← cancel_mono d.hom]
    refine biproduct.hom_ext _ _ fun r ↦ ?_
    refine (hsimple (f r)).1 ?_
    have := congrArg (· ≫ (alphaPlus B M₁).map (d.hom ≫ biproduct.π f r)) hEq
    simpa only [assoc, ← (alphaPlus B M₁).map_comp] using this
  · intro τ
    choose g hg using fun r : ι ↦
      (hsimple (f r)).2 (τ ≫ (alphaPlus B M₁).map (d.hom ≫ biproduct.π f r))
    refine ⟨(∑ r : ι, g r ≫ biproduct.ι f r) ≫ d.inv, ?_⟩
    simp only [(alphaPlus B M₁).map_comp, (alphaPlus B M₁).map_sum,
      Preadditive.comp_sum, Preadditive.sum_comp, assoc]
    have hterm (r : ι) :
        (Functor.Monoidal.εIso (alphaPlus B M₁)).hom ≫
          (alphaPlus B M₁).map (g r) ≫ (alphaPlus B M₁).map (biproduct.ι f r) ≫
          (alphaPlus B M₁).map d.inv =
        τ ≫ (alphaPlus B M₁).map (d.hom ≫ biproduct.π f r ≫ biproduct.ι f r ≫ d.inv) := by
      have hgr := hg r
      dsimp only at hgr
      calc
        (Functor.Monoidal.εIso (alphaPlus B M₁)).hom ≫
            (alphaPlus B M₁).map (g r) ≫ (alphaPlus B M₁).map (biproduct.ι f r) ≫
            (alphaPlus B M₁).map d.inv
            = ((Functor.Monoidal.εIso (alphaPlus B M₁)).hom ≫ (alphaPlus B M₁).map (g r)) ≫
              (alphaPlus B M₁).map (biproduct.ι f r) ≫ (alphaPlus B M₁).map d.inv := by
              simp only [assoc]
        _ = (τ ≫ (alphaPlus B M₁).map (d.hom ≫ biproduct.π f r)) ≫
              (alphaPlus B M₁).map (biproduct.ι f r) ≫ (alphaPlus B M₁).map d.inv := by
              rw [hgr]
        _ = τ ≫ (alphaPlus B M₁).map (d.hom ≫ biproduct.π f r ≫ biproduct.ι f r ≫ d.inv) := by
              simp only [assoc, ← (alphaPlus B M₁).map_comp]
    simp_rw [hterm]
    rw [← Preadditive.comp_sum, ← (alphaPlus B M₁).map_sum]
    have hsum : ∑ r : ι, d.hom ≫ biproduct.π f r ≫ biproduct.ι f r ≫ d.inv = 𝟙 X := by
      simp_rw [← assoc (biproduct.π f _)]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, id_comp, d.hom_inv_id]
    rw [hsum, (alphaPlus B M₁).map_id, comp_id]

/-- Full faithfulness of `alphaPlus B M₁` via `bijective_unit_alphaPlus_map` and right rigidity. -/
private lemma alphaPlus_map_bijective (hb : IsBilinearLeftAction ℂ B M₁)
    {σ : BraidedAutoequiv B} {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (hSimple_id : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
      Simple (LeftLinearFunctor.id B M₁)) (X Y : B) :
    Function.Bijective (fun f : X ⟶ Y ↦ (alphaPlus B M₁).map f) := by
  let F := alphaPlus B M₁
  let _ : ExactPairing (F.obj X) (F.obj Xᘁ) := F.mapExactPairing X Xᘁ
  let φB : (X ⟶ Y) ≃ (𝟙_ B ⟶ Y ⊗ Xᘁ) :=
    (Equiv.ofBijective (fun f : X ⟶ Y ↦ (λ_ X).hom ≫ f)
      ⟨fun _ _ hEq ↦ (cancel_epi (λ_ X).hom).mp hEq,
       fun g ↦ ⟨(λ_ X).inv ≫ g, by simp⟩⟩).trans
      (tensorRightHomEquiv (𝟙_ B) X Xᘁ Y)
  let φD : (F.obj X ⟶ F.obj Y) ≃ (𝟙_ (LeftLinearEnd B M₁) ⟶ F.obj (Y ⊗ Xᘁ)) :=
    ((Equiv.ofBijective (fun g : F.obj X ⟶ F.obj Y ↦ (λ_ (F.obj X)).hom ≫ g)
      ⟨fun _ _ hEq ↦ (cancel_epi (λ_ (F.obj X)).hom).mp hEq,
       fun g ↦ ⟨(λ_ (F.obj X)).inv ≫ g, by simp⟩⟩).trans
      (tensorRightHomEquiv (𝟙_ (LeftLinearEnd B M₁)) (F.obj X) (F.obj Xᘁ) (F.obj Y))).trans
      (Equiv.ofBijective (fun k : 𝟙_ (LeftLinearEnd B M₁) ⟶ F.obj Y ⊗ F.obj Xᘁ ↦
          k ≫ μ F Y Xᘁ)
        ⟨fun _ _ hEq ↦ (cancel_mono (μ F Y Xᘁ)).mp hEq,
         fun k ↦ ⟨k ≫ δ F Y Xᘁ, by simp [Functor.Monoidal.δ_μ]⟩⟩)
  let ψ : (𝟙_ B ⟶ Y ⊗ Xᘁ) → (𝟙_ (LeftLinearEnd B M₁) ⟶ F.obj (Y ⊗ Xᘁ)) :=
    fun k ↦ (Functor.Monoidal.εIso F).hom ≫ F.map k
  have hψ : Function.Bijective ψ :=
    bijective_unit_alphaPlus_map hb h e₁ hSimple_id (Y ⊗ Xᘁ)
  have hcomm (f : X ⟶ Y) : φD (F.map f) = ψ (φB f) := by
    have hB : φB f = η_ X Xᘁ ≫ f ▷ Xᘁ := by
      change (ρ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ η_ X Xᘁ ≫ (α_ (𝟙_ B) X Xᘁ).inv ≫
          ((λ_ X).hom ≫ f) ▷ Xᘁ = η_ X Xᘁ ≫ f ▷ Xᘁ
      simp only [comp_whiskerRight]
      rw [reassoc_of% (tensorRight_unit_aux (η_ X Xᘁ))]
    have hD : φD (F.map f) =
        η_ (F.obj X) (F.obj Xᘁ) ≫ F.map f ▷ F.obj Xᘁ ≫ μ F Y Xᘁ := by
      change ((ρ_ (𝟙_ (LeftLinearEnd B M₁))).inv ≫
          𝟙_ (LeftLinearEnd B M₁) ◁ η_ (F.obj X) (F.obj Xᘁ) ≫
          (α_ (𝟙_ (LeftLinearEnd B M₁)) (F.obj X) (F.obj Xᘁ)).inv ≫
          ((λ_ (F.obj X)).hom ≫ F.map f) ▷ F.obj Xᘁ) ≫ μ F Y Xᘁ = _
      simp only [comp_whiskerRight, assoc]
      rw [reassoc_of% (tensorRight_unit_aux (η_ (F.obj X) (F.obj Xᘁ)))]
    rw [hD, hB]
    have hcoev : η_ (F.obj X) (F.obj Xᘁ) = ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ :=
      F.mapExactPairing_coevaluation X Xᘁ
    rw [hcoev, assoc, assoc, Functor.LaxMonoidal.μ_natural_left F f Xᘁ,
      Functor.Monoidal.δ_μ_assoc, ← F.map_comp]
    rfl
  have hcomp : Function.Bijective (φD ∘ fun f : X ⟶ Y ↦ F.map f) := by
    have : (φD ∘ fun f : X ⟶ Y ↦ F.map f) = ψ ∘ φB := funext hcomm
    rw [this]
    exact hψ.comp φB.bijective
  exact (φD.bijective.of_comp_iff' _).mp hcomp

end AlphaPlusFullyFaithful

/-! ### Elementary Functors and Frobenius--Perron Essential Surjectivity -/

section ElemFunctor

variable {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)]

/-- Elementary `ℂ`-linear endofunctor `E_{a, b} : M₁ ⥤ M₁` sending `m ↦ Hom(a.repr, m) ⊗ b.repr`. -/
private abbrev elemFunctor (a b : SimpleClasses M₁) : M₁ ⥤ M₁ :=
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let bas (m : M₁) := finBasis ℂ (a.repr ⟶ m)
  { obj := fun m ↦ ⨁ fun _ : Fin (finrank ℂ (a.repr ⟶ m)) ↦ b.repr
    map := fun {m₁ m₂} f ↦
      biproduct.desc fun i ↦ biproduct.lift fun j ↦
        ((bas m₂).repr (bas m₁ i ≫ f) j) • 𝟙 b.repr
    map_id := fun m ↦ biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ by
      simp only [assoc]
      rw [biproduct.ι_desc_assoc, biproduct.lift_π, comp_id, id_comp,
        Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [biproduct.ι_π_ne _ hij]; simp [hij]
    map_comp := fun {m₁ m₂ m₃} f g ↦ biproduct.hom_ext' _ _ fun i ↦
      biproduct.hom_ext _ _ fun l ↦ by
        have hd :
            (biproduct.desc fun k ↦ biproduct.lift fun l' ↦
              ((bas m₃).repr (bas m₂ k ≫ g) l') • 𝟙 b.repr) ≫
              biproduct.π (fun _ : Fin (finrank ℂ (a.repr ⟶ m₃)) ↦ b.repr) l =
            biproduct.desc fun k ↦ ((bas m₃).repr (bas m₂ k ≫ g) l) • 𝟙 b.repr :=
          biproduct.hom_ext' _ _ fun k ↦ by
            rw [biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_desc]
        simp only [assoc]
        rw [biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_desc_assoc, hd,
          biproduct.lift_desc]
        simp only [Linear.smul_comp, Linear.comp_smul, id_comp, smul_smul, ← Finset.sum_smul]
        congr 1
        have hexp := ((bas m₂).sum_repr (bas m₁ i ≫ f)).symm
        calc
          (bas m₃).repr (bas m₁ i ≫ f ≫ g) l
              = (bas m₃).repr ((bas m₁ i ≫ f) ≫ g) l := by rw [assoc]
          _ = (bas m₃).repr ((∑ k, (bas m₂).repr (bas m₁ i ≫ f) k • bas m₂ k) ≫ g) l := by
            rw [← hexp]
          _ = ∑ k, (bas m₂).repr (bas m₁ i ≫ f) k * (bas m₃).repr (bas m₂ k ≫ g) l := by
            simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul,
              Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
          _ = ∑ k, (bas m₃).repr (bas m₂ k ≫ g) l * (bas m₂).repr (bas m₁ i ≫ f) k :=
            Finset.sum_congr rfl fun k _ ↦ mul_comm _ _ }

private lemma elemFunctor_additive (a b : SimpleClasses M₁) : (elemFunctor a b).Additive :=
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  ⟨fun {m₁ m₂} f g ↦ biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ by
    simp only [assoc, Preadditive.comp_add, Preadditive.add_comp, biproduct.ι_desc_assoc,
      biproduct.lift_π, map_add, Finsupp.add_apply, add_smul]⟩

private lemma elemFunctor_linear (a b : SimpleClasses M₁) :
    Functor.Linear ℂ (elemFunctor a b) :=
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  ⟨fun {m₁ m₂} f r ↦ biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ by
    simp only [assoc, Linear.comp_smul, Linear.smul_comp, biproduct.ι_desc_assoc,
      biproduct.lift_π, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul]⟩

/-- Yoneda-style `ℂ`-linear equivalence `(G ⟶ elemFunctor a b) ≃ₗ[ℂ] (G.obj a.repr ⟶ b.repr)`
for any additive `ℂ`-linear endofunctor `G : M₁ ⥤ M₁`. -/
private def elemFunctorHomEquiv [IsFiniteSemisimpleCategory M₁]
    (a b : SimpleClasses M₁) (G : M₁ ⥤ M₁) [G.Additive] [Functor.Linear ℂ G] :
    (G ⟶ elemFunctor a b) ≃ₗ[ℂ] (G.obj a.repr ⟶ b.repr) :=
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let bas (m : M₁) := finBasis ℂ (a.repr ⟶ m)
  let evalA : (elemFunctor a b).obj a.repr ⟶ b.repr :=
    ∑ r : Fin (finrank ℂ (a.repr ⟶ a.repr)),
      (endAlgEquivOfSimple ℂ a.repr (End.of (bas a.repr r))) •
        biproduct.π (fun _ : Fin (finrank ℂ (a.repr ⟶ a.repr)) ↦ b.repr) r
  { toFun := fun α ↦ α.app a.repr ≫ evalA
    map_add' := fun α₁ α₂ ↦ by simp [Preadditive.add_comp]
    map_smul' := fun c α ↦ by simp [Linear.smul_comp]
    invFun := fun ψ ↦
      { app := fun m ↦ biproduct.lift fun i ↦ G.map ((bas m).homDual i) ≫ ψ
        naturality := fun {m₁ m₂} f ↦ biproduct.hom_ext _ _ fun j ↦ by
          have hd :
              (elemFunctor a b).map f ≫
                biproduct.π (fun _ : Fin (finrank ℂ (a.repr ⟶ m₂)) ↦ b.repr) j =
              biproduct.desc fun i ↦ ((bas m₂).repr (bas m₁ i ≫ f) j) • 𝟙 b.repr :=
            biproduct.hom_ext' _ _ fun i ↦ by
              rw [biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_desc]
          simp only [assoc]
          rw [biproduct.lift_π, hd, biproduct.lift_desc]
          have hdual : ∑ i, ((bas m₂).repr (bas m₁ i ≫ f) j) • (bas m₁).homDual i =
              f ≫ (bas m₂).homDual j := by
            conv_rhs => rw [← (bas m₁).homDual.sum_repr (f ≫ (bas m₂).homDual j)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Module.Basis.homDual_repr, ← homPairing_comp, Module.Basis.homPairing_homDual]
          simp only [Linear.comp_smul, comp_id, ← Linear.smul_comp, ← G.map_smul,
            ← Preadditive.sum_comp, ← G.map_sum, hdual, G.map_comp, assoc] }
    left_inv := fun α ↦ by
      ext m j
      dsimp only
      rw [biproduct.lift_π]
      change G.map ((bas m).homDual j) ≫ α.app a.repr ≫ evalA =
        α.app m ≫ biproduct.π (fun _ : Fin (finrank ℂ (a.repr ⟶ m)) ↦ b.repr) j
      rw [← assoc, α.naturality ((bas m).homDual j), assoc]
      congr 1
      refine biproduct.hom_ext' _ _ fun i ↦ ?_
      dsimp only [evalA]
      simp only [Preadditive.comp_sum, Linear.comp_smul]
      have hterm (r : Fin (finrank ℂ (a.repr ⟶ a.repr))) :
          biproduct.ι (fun _ : Fin (finrank ℂ (a.repr ⟶ m)) ↦ b.repr) i ≫
            (elemFunctor a b).map ((bas m).homDual j) ≫
            biproduct.π (fun _ : Fin (finrank ℂ (a.repr ⟶ a.repr)) ↦ b.repr) r =
          ((bas a.repr).repr (bas m i ≫ (bas m).homDual j) r) • 𝟙 b.repr := by
        rw [biproduct.ι_desc_assoc, biproduct.lift_π]
      simp_rw [hterm, smul_smul, ← Finset.sum_smul]
      have hsc : ∑ r, endAlgEquivOfSimple ℂ a.repr (End.of (bas a.repr r)) *
            (bas a.repr).repr (bas m i ≫ (bas m).homDual j) r =
          if i = j then (1 : ℂ) else 0 := by
        have hsum : ∑ r, (bas a.repr).repr (bas m i ≫ (bas m).homDual j) r •
            bas a.repr r = bas m i ≫ (bas m).homDual j :=
          (bas a.repr).sum_repr (bas m i ≫ (bas m).homDual j)
        have happ := congrArg (homPairing ℂ a.repr a.repr (𝟙 a.repr)) hsum
        simp only [map_sum, map_smul, smul_eq_mul, homPairing_apply, id_comp] at happ
        calc
          ∑ r, endAlgEquivOfSimple ℂ a.repr (End.of (bas a.repr r)) *
                (bas a.repr).repr (bas m i ≫ (bas m).homDual j) r
              = ∑ r, (bas a.repr).repr (bas m i ≫ (bas m).homDual j) r *
                  endAlgEquivOfSimple ℂ a.repr (End.of (bas a.repr r)) :=
                Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          _ = endAlgEquivOfSimple ℂ a.repr (End.of (bas m i ≫ (bas m).homDual j)) := happ
          _ = endAlgEquivOfSimple ℂ a.repr (End.of (if i = j then 𝟙 a.repr else 0)) := by
                rw [Module.Basis.apply_comp_homDual]
          _ = if i = j then (1 : ℂ) else 0 := by
                split_ifs
                · exact map_one (endAlgEquivOfSimple ℂ a.repr)
                · exact map_zero (endAlgEquivOfSimple ℂ a.repr)
      rw [hsc]
      split_ifs with hij
      · subst hij; rw [one_smul, biproduct.ι_π_self]
      · rw [zero_smul, biproduct.ι_π_ne _ hij]
    right_inv := fun ψ ↦ by
      dsimp only [evalA]
      simp only [Preadditive.comp_sum, Linear.comp_smul, biproduct.lift_π, ← Linear.smul_comp,
        ← G.map_smul, ← Preadditive.sum_comp, ← G.map_sum]
      have hid : ∑ r, (endAlgEquivOfSimple ℂ a.repr (End.of (bas a.repr r))) •
          (bas a.repr).homDual r = 𝟙 a.repr := by
        conv_rhs => rw [← (bas a.repr).homDual.sum_repr (𝟙 a.repr)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Module.Basis.homDual_repr, homPairing_apply, comp_id]
      rw [hid, G.map_id, id_comp] }

end ElemFunctor

section AlphaPlusEssSurj

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B] [PivotalCategory B]
  [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]
  {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₁]

/-- Algebraic reindexing helper for the Frobenius--Perron double sum. -/
private lemma fp_sum_factor {α β : Type*} [Fintype α] [Fintype β]
    (f g : β → α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ i : β, f i c a * g i b d) =
      ∑ i : β, (∑ c : α, ∑ a : α, f i c a) * (∑ b : α, ∑ d : α, g i b d) := by
  have hterm (a b c d : α) :
      ∑ i : β, f i c a * g i b d = ∑ i : β, f i c a * g i b d := rfl
  calc
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ i : β, f i c a * g i b d)
        = ∑ i : β, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f i c a * g i b d := by
          conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
          conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
          conv_lhs => enter [2, a]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = ∑ i : β, (∑ c : α, ∑ a : α, f i c a) * (∑ b : α, ∑ d : α, g i b d) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc
            (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f i c a * g i b d)
                = ∑ a : α, ∑ c : α, ∑ b : α, ∑ d : α, f i c a * g i b d := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [Finset.sum_comm]
            _ = ∑ c : α, ∑ a : α, (f i c a * ∑ b : α, ∑ d : α, g i b d) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
                  simp_rw [← Finset.mul_sum]
            _ = (∑ c : α, ∑ a : α, f i c a) * (∑ b : α, ∑ d : α, g i b d) := by
                  simp_rw [← Finset.sum_mul]

/-- Frobenius--Perron weight vector `v` on `SimpleClasses M₁` built from a base simple `a₀`. -/
private def fpWeight (M : ModularFusionRing I) (e : I ≃ SimpleClasses B)
    (a₀ a : SimpleClasses M₁) : ℝ :=
  ∑ j : I, M.qdim j * (simpleMultiplicities ((e j).repr ⊙ₗ a₀.repr) a : ℝ)

/-- Weighted trace functional `μF` on `LeftLinearEnd B M₁`. -/
private def fpTrace (v : SimpleClasses M₁ → ℝ) (F : LeftLinearEnd B M₁) : ℝ :=
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁,
    v a * v b * (simpleMultiplicities (F.toFunctor.obj a.repr) b : ℝ)

/-- Essential surjectivity of `alphaPlus B M₁` when `M₁` is nonzero, indecomposable, and
`alphaPlus B M₁` is fully faithful. -/
private lemma alphaPlus_essSurj_of_fullyFaithful (hb : IsBilinearLeftAction ℂ B M₁)
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (hne : Nonempty (SimpleClasses M₁))
    (hindec : ∀ a b : SimpleClasses M₁, ∃ k : I, simpleMultiplicities ((e k).repr ⊙ₗ a.repr) b ≠ 0)
    (hbij : ∀ X Y : B, Function.Bijective (fun f : X ⟶ Y ↦ (alphaPlus B M₁).map f)) :
    (alphaPlus B M₁).EssSurj := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  have _ : ∀ U V : LeftLinearEnd B M₁, FiniteDimensional ℂ (U ⟶ V) := fun U V ↦
    LeftLinearFunctor.finiteDimensional_hom hb hb U V
  let _ := LeftLinearFunctor.isFiniteSemisimpleCategory (B := B) (M₁ := M₁) (M₂ := M₁) hb hb
  let _ := LeftLinearFunctor.finite_simpleClasses (B := B) (M₁ := M₁) (M₂ := M₁) hb hb
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Fintype.ofFinite (SimpleClasses (LeftLinearEnd B M₁))
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts (LeftLinearEnd B M₁) := Abelian.hasFiniteBiproducts
  let _ : (alphaPlus B M₁).Additive := alphaPlus_additive hb
  let _ : Functor.Linear ℂ (alphaPlus B M₁) := alphaPlus_linear hb
  obtain ⟨a₀⟩ := hne
  let v : SimpleClasses M₁ → ℝ := fpWeight M e a₀
  let μF : LeftLinearEnd B M₁ → ℝ := fpTrace v
  -- Step 1: Positivity and eigenvalue equations for `v`.
  have hv_pos (a : SimpleClasses M₁) : 0 < v a := by
    obtain ⟨j, hj⟩ := hindec a₀ a
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (M.qdim_pos k).le (Nat.cast_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (M.qdim_pos j) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))⟩
  have hv_eig_left (i : I) (b : SimpleClasses M₁) :
      ∑ a : SimpleClasses M₁, v a * (simpleMultiplicities ((e i).repr ⊙ₗ a.repr) b : ℝ) =
        M.qdim i * v b := by
    calc
      ∑ a : SimpleClasses M₁, v a * (simpleMultiplicities ((e i).repr ⊙ₗ a.repr) b : ℝ)
          = ∑ j : I, M.qdim j * ∑ a : SimpleClasses M₁,
              (simpleMultiplicities ((e j).repr ⊙ₗ a₀.repr) a : ℝ) *
                (simpleMultiplicities ((e i).repr ⊙ₗ a.repr) b : ℝ) := by
            simp_rw [v, fpWeight, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
      _ = ∑ j : I, M.qdim j *
            (simpleMultiplicities (((e i).repr ⊗ (e j).repr) ⊙ₗ a₀.repr) b : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            rw [simpleMultiplicities_eq_of_iso (αₗ (e i).repr (e j).repr a₀.repr),
              simpleMultiplicities_action_decomp hb (e i).repr ((e j).repr ⊙ₗ a₀.repr) b]
            push_cast; rfl
      _ = ∑ k : I, (∑ j : I, M.qdim j * (M.fusion i j k : ℝ)) *
            (simpleMultiplicities ((e k).repr ⊙ₗ a₀.repr) b : ℝ) := by
            simp_rw [simpleMultiplicities_tensor_action hb h i _ a₀.repr b]
            push_cast
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k : I, (M.qdim i * M.qdim k) *
            (simpleMultiplicities ((e k).repr ⊙ₗ a₀.repr) b : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            have hsum : ∑ j : I, M.qdim j * (M.fusion i j k : ℝ) =
                ∑ j : I, (M.fusion (M.dual i) k j : ℝ) * M.qdim j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [fusion_dual_shift h i j k, mul_comm]
            rw [hsum, ← M.qdim_mul (M.dual i) k, M.qdim_dual i]
      _ = M.qdim i * v b := by
            dsimp only [v, fpWeight]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  have hv_eig_right (i : I) (a : SimpleClasses M₁) :
      ∑ b : SimpleClasses M₁, (simpleMultiplicities ((e i).repr ⊙ₗ a.repr) b : ℝ) * v b =
        M.qdim i * v a := by
    calc
      ∑ b : SimpleClasses M₁, (simpleMultiplicities ((e i).repr ⊙ₗ a.repr) b : ℝ) * v b
          = ∑ b : SimpleClasses M₁,
              v b * (simpleMultiplicities ((e (M.dual i)).repr ⊙ₗ b.repr) a : ℝ) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [simpleMultiplicities_action_comm hb h i a b, mul_comm]
      _ = M.qdim (M.dual i) * v a := hv_eig_left (M.dual i) a
      _ = M.qdim i * v a := by rw [M.qdim_dual i]
  -- Step 2: Positivity, value on `α⁺(S_i)`, and biproduct additivity of `μF`.
  have hμ_pos (F : LeftLinearEnd B M₁) [Simple F] : 0 < μF F := by
    have hid_ne : (𝟙 F : F ⟶ F) ≠ 0 := CategoryTheory.id_ne_zero F
    have hex_m : ∃ m : M₁, ¬IsZero (F.toFunctor.obj m) := by
      by_contra h0; push Not at h0
      apply hid_ne; ext m
      rw [LeftLinearFunctor.zero_hom_app hb]
      exact (h0 m).eq_of_src _ _
    obtain ⟨m, hm⟩ := hex_m
    obtain ⟨ι, hι, f, hf, hbf, ⟨dm⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples m
    let _ := hι; let _ := hf; let _ := hbf
    let _ := leftLinearFunctor_additive hb hb F
    have hiso : F.toFunctor.obj m ≅ ⨁ fun r : ι ↦ F.toFunctor.obj (f r) :=
      F.toFunctor.mapIso dm ≪≫ F.toFunctor.mapBiproduct f
    have hsm : simpleMultiplicities (F.toFunctor.obj m) ≠ 0 :=
      fun hz ↦ hm ((simpleMultiplicities_eq_zero_iff _).mp hz)
    rw [simpleMultiplicities_eq_of_iso hiso, simpleMultiplicities_biproduct] at hsm
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsm
    let a : SimpleClasses M₁ := SimpleClasses.classOf (f r)
    have ha_iso : F.toFunctor.obj (f r) ≅ F.toFunctor.obj a.repr :=
      F.toFunctor.mapIso (SimpleClasses.classOfReprIso (f r)).symm
    rw [simpleMultiplicities_eq_of_iso ha_iso] at hr
    obtain ⟨b, hb_ne⟩ : ∃ b : SimpleClasses M₁,
        simpleMultiplicities (F.toFunctor.obj a.repr) b ≠ 0 := by
      by_contra hall; push Not at hall
      exact hr (Finsupp.ext hall)
    refine Finset.sum_pos'
      (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦
        mul_nonneg (mul_nonneg (hv_pos a').le (hv_pos b').le) (Nat.cast_nonneg _))
      ⟨a, Finset.mem_univ a, Finset.sum_pos'
        (fun b' _ ↦ mul_nonneg (mul_nonneg (hv_pos a).le (hv_pos b').le) (Nat.cast_nonneg _))
        ⟨b, Finset.mem_univ b, mul_pos (mul_pos (hv_pos a) (hv_pos b))
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb_ne))⟩⟩
  have hμ_alphaPlus (i : I) :
      μF ((alphaPlus B M₁).obj (e i).repr) = M.qdim i * ∑ a : SimpleClasses M₁, v a ^ 2 := by
    calc
      μF ((alphaPlus B M₁).obj (e i).repr)
          = ∑ a : SimpleClasses M₁, v a * ∑ b : SimpleClasses M₁,
              (simpleMultiplicities ((e i).repr ⊙ₗ a.repr) b : ℝ) * v b := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by
              change v a * v b * (simpleMultiplicities ((e i).repr ⊙ₗ a.repr) b : ℝ) = _
              ring
      _ = ∑ a : SimpleClasses M₁, v a * (M.qdim i * v a) := by
            refine Finset.sum_congr rfl fun a _ ↦ by rw [hv_eig_right i a]
      _ = M.qdim i * ∑ a : SimpleClasses M₁, v a ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hμ_decomp (H : LeftLinearEnd B M₁) :
      μF H = ∑ F : SimpleClasses (LeftLinearEnd B M₁),
        (simpleMultiplicities H F : ℝ) * μF F.repr := by
    obtain ⟨ι, hι, f, hf, hbf, ⟨dH⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples H
    let _ := hι; let _ := hf; let _ := hbf
    have hpt (a b : SimpleClasses M₁) :
        simpleMultiplicities (H.toFunctor.obj a.repr) b =
          ∑ F : SimpleClasses (LeftLinearEnd B M₁),
            simpleMultiplicities H F * simpleMultiplicities (F.repr.toFunctor.obj a.repr) b := by
      let evA : LeftLinearEnd B M₁ ⥤ M₁ :=
        { obj := fun G ↦ G.toFunctor.obj a.repr
          map := fun τ ↦ τ.hom.app a.repr
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      have _ : evA.Additive := ⟨fun {G₁ G₂} τ₁ τ₂ ↦ LeftLinearFunctor.add_hom_app hb τ₁ τ₂ a.repr⟩
      have hiso : H.toFunctor.obj a.repr ≅ ⨁ fun r : ι ↦ (f r).toFunctor.obj a.repr :=
        evA.mapIso dH ≪≫ evA.mapBiproduct f
      rw [simpleMultiplicities_eq_of_iso hiso, simpleMultiplicities_biproduct, Finset.sum_apply']
      have hterm (r : ι) :
          simpleMultiplicities ((f r).toFunctor.obj a.repr) b =
            simpleMultiplicities ((SimpleClasses.classOf (f r)).repr.toFunctor.obj a.repr) b :=
        congrArg (fun u ↦ u b)
          (simpleMultiplicities_eq_of_iso
            (evA.mapIso (SimpleClasses.classOfReprIso (f r)).symm))
      simp_rw [hterm]
      classical
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (SimpleClasses (LeftLinearEnd B M₁))))
        (g := fun r ↦ SimpleClasses.classOf (f r)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [Finset.sum_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]), Finset.sum_const,
        smul_eq_mul]
      congr 1
      rw [simpleMultiplicities_apply_eq_card f dH F, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    calc
      μF H = ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁,
            ∑ F : SimpleClasses (LeftLinearEnd B M₁),
              (simpleMultiplicities H F : ℝ) *
                (v a * v b * (simpleMultiplicities (F.repr.toFunctor.obj a.repr) b : ℝ)) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hpt a b]; push_cast; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun F _ ↦ by ring
      _ = ∑ F : SimpleClasses (LeftLinearEnd B M₁),
            (simpleMultiplicities H F : ℝ) * μF F.repr := by
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun F _ ↦ ?_
            rw [Finset.sum_comm]
            change ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁, _ =
              (simpleMultiplicities H F : ℝ) * ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁, _
            simp_rw [Finset.mul_sum]
  -- Step 3: Double-count `∑ a b, v a * v b * μF (avgFunctor hb hb (elemFunctor a b))`.
  let avgE (a b : SimpleClasses M₁) : LeftLinearEnd B M₁ :=
    let _ := elemFunctor_additive a b
    let _ := elemFunctor_linear a b
    LeftLinearFunctor.avgFunctor hb hb (elemFunctor a b)
  have hdouble_left :
      ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁, v a * v b * μF (avgE a b) =
        ∑ F : SimpleClasses (LeftLinearEnd B M₁), μF F.repr ^ 2 := by
    have hmult (a b : SimpleClasses M₁) (F : SimpleClasses (LeftLinearEnd B M₁)) :
        simpleMultiplicities (avgE a b) F =
          simpleMultiplicities (F.repr.toFunctor.obj a.repr) b := by
      let _ := elemFunctor_additive a b
      let _ := elemFunctor_linear a b
      let _ := leftLinearFunctor_additive hb hb F.repr
      let _ := leftLinearFunctor_linear hb hb F.repr
      have h1 : simpleMultiplicities (avgE a b) F = finrank ℂ (F.repr ⟶ avgE a b) := by
        rw [finrank_hom_simple_eq_simpleMultiplicities, SimpleClasses.classOf_repr]
      have h2 : simpleMultiplicities (F.repr.toFunctor.obj a.repr) b =
          finrank ℂ (F.repr.toFunctor.obj a.repr ⟶ b.repr) := by
        rw [finrank_homTo_simple_eq_simpleMultiplicities, SimpleClasses.classOf_repr]
      rw [h1, h2]
      exact ((LeftLinearFunctor.avgFunctorHomEquiv hb hb F.repr (elemFunctor a b)).trans
        (elemFunctorHomEquiv a b F.repr.toFunctor)).finrank_eq
    have hrewrite (a b : SimpleClasses M₁) :
        v a * v b * μF (avgE a b) =
          ∑ F : SimpleClasses (LeftLinearEnd B M₁),
            (v a * v b * (simpleMultiplicities (F.repr.toFunctor.obj a.repr) b : ℝ)) *
              μF F.repr := by
      rw [hμ_decomp (avgE a b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [hmult a b F]; ring
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, b]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [Finset.sum_comm, sq]
    change ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁, _ =
      (∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁, _) * μF F.repr
    simp_rw [Finset.sum_mul]
  have hdouble_right :
      ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁, v a * v b * μF (avgE a b) =
        ∑ i : I, μF ((alphaPlus B M₁).obj (e i).repr) ^ 2 := by
    have hpt (a b c d : SimpleClasses M₁) :
        simpleMultiplicities ((avgE a b).toFunctor.obj c.repr) d =
          ∑ i : I, simpleMultiplicities ((e i).repr ⊙ₗ c.repr) a *
            simpleMultiplicities ((e (M.dual i)).repr ⊙ₗ b.repr) d := by
      let _ := elemFunctor_additive a b
      let _ := elemFunctor_linear a b
      let _ := Fintype.ofFinite (SimpleClasses B)
      rw [simpleMultiplicities_eq_of_iso
        (LeftLinearFunctor.avgFunctorObjIso hb hb (elemFunctor a b) c.repr),
        simpleMultiplicities_biproduct, Finset.sum_apply', ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let _ := (hb.1 (rightDual (e i).repr)).1
      let n := finrank ℂ (a.repr ⟶ (e i).repr ⊙ₗ c.repr)
      have hiso1 : rightDual (e i).repr ⊙ₗ (elemFunctor a b).obj ((e i).repr ⊙ₗ c.repr) ≅
          ⨁ fun _ : Fin n ↦ rightDual (e i).repr ⊙ₗ b.repr :=
        (actionLeft M₁ (rightDual (e i).repr)).mapBiproduct (fun _ : Fin n ↦ b.repr)
      obtain ⟨di⟩ := nonempty_rightDual_iso h i
      rw [simpleMultiplicities_eq_of_iso hiso1, simpleMultiplicities_biproduct,
        Finset.sum_apply', Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hn : n = simpleMultiplicities ((e i).repr ⊙ₗ c.repr) a := by
        dsimp only [n]
        rw [finrank_hom_simple_eq_simpleMultiplicities, SimpleClasses.classOf_repr]
      have hdi : rightDual (e i).repr ⊙ₗ b.repr ≅ (e (M.dual i)).repr ⊙ₗ b.repr :=
        (actionRight B b.repr).mapIso di
      rw [hn, simpleMultiplicities_eq_of_iso hdi]
    let f1 (i : I) (c a : SimpleClasses M₁) : ℝ :=
      v c * ((simpleMultiplicities ((e i).repr ⊙ₗ c.repr) a : ℝ) * v a)
    let g1 (i : I) (b d : SimpleClasses M₁) : ℝ :=
      v b * ((simpleMultiplicities ((e (M.dual i)).repr ⊙ₗ b.repr) d : ℝ) * v d)
    calc
      ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁, v a * v b * μF (avgE a b)
          = ∑ a : SimpleClasses M₁, ∑ b : SimpleClasses M₁,
              ∑ c : SimpleClasses M₁, ∑ d : SimpleClasses M₁, ∑ i : I,
                f1 i c a * g1 i b d := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            change v a * v b * ∑ c : SimpleClasses M₁, ∑ d : SimpleClasses M₁,
              v c * v d * (simpleMultiplicities ((avgE a b).toFunctor.obj c.repr) d : ℝ) = _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [hpt a b c d]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [f1, g1]; ring
      _ = ∑ i : I, (∑ c : SimpleClasses M₁, ∑ a : SimpleClasses M₁, f1 i c a) *
            (∑ b : SimpleClasses M₁, ∑ d : SimpleClasses M₁, g1 i b d) :=
            fp_sum_factor f1 g1
      _ = ∑ i : I, μF ((alphaPlus B M₁).obj (e i).repr) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hL : ∑ c : SimpleClasses M₁, ∑ a : SimpleClasses M₁, f1 i c a =
                M.qdim i * ∑ c : SimpleClasses M₁, v c ^ 2 := by
              calc
                ∑ c : SimpleClasses M₁, ∑ a : SimpleClasses M₁, f1 i c a
                    = ∑ c : SimpleClasses M₁, v c * (M.qdim i * v c) := by
                      refine Finset.sum_congr rfl fun c _ ↦ ?_
                      rw [← Finset.mul_sum, hv_eig_right i c]
                _ = M.qdim i * ∑ c : SimpleClasses M₁, v c ^ 2 := by
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun c _ ↦ by ring
            have hR : ∑ b : SimpleClasses M₁, ∑ d : SimpleClasses M₁, g1 i b d =
                M.qdim i * ∑ b : SimpleClasses M₁, v b ^ 2 := by
              calc
                ∑ b : SimpleClasses M₁, ∑ d : SimpleClasses M₁, g1 i b d
                    = ∑ b : SimpleClasses M₁, v b * (M.qdim (M.dual i) * v b) := by
                      refine Finset.sum_congr rfl fun b _ ↦ ?_
                      rw [← Finset.mul_sum, hv_eig_right (M.dual i) b]
                _ = M.qdim i * ∑ b : SimpleClasses M₁, v b ^ 2 := by
                      rw [M.qdim_dual i, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun b _ ↦ by ring
            rw [hL, hR, hμ_alphaPlus i, sq]
  -- Step 4: Every simple object of `LeftLinearEnd B M₁` is isomorphic to `α⁺(S_i)`.
  have hsimple_alpha (i : I) : Simple ((alphaPlus B M₁).obj (e i).repr) := by
    let lm : ((e i).repr ⟶ (e i).repr) →ₗ[ℂ]
        ((alphaPlus B M₁).obj (e i).repr ⟶ (alphaPlus B M₁).obj (e i).repr) :=
      { toFun := fun f ↦ (alphaPlus B M₁).map f
        map_add' := fun _ _ ↦ (alphaPlus B M₁).map_add
        map_smul' := fun c f ↦ (alphaPlus B M₁).map_smul c f }
    let eqv : ((e i).repr ⟶ (e i).repr) ≃ₗ[ℂ]
        ((alphaPlus B M₁).obj (e i).repr ⟶ (alphaPlus B M₁).obj (e i).repr) :=
      LinearEquiv.ofBijective lm (hbij (e i).repr (e i).repr)
    have hrank : finrank ℂ ((alphaPlus B M₁).obj (e i).repr ⟶
        (alphaPlus B M₁).obj (e i).repr) = 1 := by
      rw [← eqv.finrank_eq, finrank_hom_simple_simple]; simp
    exact simple_of_finrank_end_eq_one ℂ ((alphaPlus B M₁).obj (e i).repr) hrank
  let emb : I → SimpleClasses (LeftLinearEnd B M₁) := fun i ↦
    let _ := hsimple_alpha i
    SimpleClasses.classOf ((alphaPlus B M₁).obj (e i).repr)
  have hemb_inj : Function.Injective emb := by
    intro i j hEq
    let _ := hsimple_alpha i
    let _ := hsimple_alpha j
    obtain ⟨u⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hEq
    obtain ⟨f, hf⟩ := (hbij (e i).repr (e j).repr).2 u.hom
    obtain ⟨g, hg⟩ := (hbij (e j).repr (e i).repr).2 u.inv
    dsimp only at hf hg
    have hfg : f ≫ g = 𝟙 (e i).repr := (hbij _ _).1 (by
      dsimp only
      rw [(alphaPlus B M₁).map_comp, (alphaPlus B M₁).map_id, hf, hg, u.hom_inv_id])
    have hgf : g ≫ f = 𝟙 (e j).repr := (hbij _ _).1 (by
      dsimp only
      rw [(alphaPlus B M₁).map_comp, (alphaPlus B M₁).map_id, hg, hf, u.inv_hom_id])
    have hiso : (e i).repr ≅ (e j).repr := ⟨f, g, hfg, hgf⟩
    exact e.injective (by
      rw [← SimpleClasses.classOf_repr (e i), ← SimpleClasses.classOf_repr (e j)]
      exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨hiso⟩)
  have hμ_emb (i : I) : μF (emb i).repr = μF ((alphaPlus B M₁).obj (e i).repr) := by
    let _ := hsimple_alpha i
    have hiso : (emb i).repr ≅ (alphaPlus B M₁).obj (e i).repr :=
      SimpleClasses.classOfReprIso ((alphaPlus B M₁).obj (e i).repr)
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) (congrArg (fun u ↦ u b)
      (simpleMultiplicities_eq_of_iso
        { hom := hiso.hom.hom.app a.repr
          inv := hiso.inv.hom.app a.repr
          hom_inv_id := congrArg (fun k ↦ k.hom.app a.repr) hiso.hom_inv_id
          inv_hom_id := congrArg (fun k ↦ k.hom.app a.repr) hiso.inv_hom_id }))
  classical
  let T : Finset (SimpleClasses (LeftLinearEnd B M₁)) := Finset.univ.image emb
  have hsumT :
      ∑ F ∈ T, μF F.repr ^ 2 = ∑ F : SimpleClasses (LeftLinearEnd B M₁), μF F.repr ^ 2 := by
    rw [Finset.sum_image (fun i _ j _ hEq ↦ hemb_inj hEq)]
    simp_rw [hμ_emb]
    exact hdouble_right.symm.trans hdouble_left
  have hsumCompl : ∑ F ∈ Finset.univ \ T, μF F.repr ^ 2 = 0 := by
    have hadd := Finset.sum_sdiff (Finset.subset_univ T) (f := fun F :
      SimpleClasses (LeftLinearEnd B M₁) ↦ μF F.repr ^ 2)
    linarith
  have hall_mem (F : SimpleClasses (LeftLinearEnd B M₁)) : F ∈ T := by
    by_contra hnot
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ ↦ sq_nonneg (μF G.repr))).mp
      hsumCompl F (Finset.mem_sdiff.mpr ⟨Finset.mem_univ F, hnot⟩)
    exact (sq_pos_of_pos (hμ_pos F.repr)).ne' h0
  -- Step 5: Deduce essential surjectivity on all objects via finite semisimplicity.
  refine ⟨fun H ↦ ?_⟩
  obtain ⟨ι, hι, f, hf, hbf, ⟨dH⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples H
  let _ := hι; let _ := hf; let _ := hbf
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  choose idx hidx using fun r : ι ↦
    Finset.mem_image.mp (hall_mem (SimpleClasses.classOf (f r)))
  have hcomp (r : ι) : Nonempty ((alphaPlus B M₁).obj (e (idx r)).repr ≅ f r) := by
    let _ := hsimple_alpha (idx r)
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp (hidx r).2
  let u (r : ι) : (alphaPlus B M₁).obj (e (idx r)).repr ≅ f r := (hcomp r).some
  refine ⟨⨁ fun r : ι ↦ (e (idx r)).repr, ⟨?_⟩⟩
  exact (alphaPlus B M₁).mapBiproduct (fun r : ι ↦ (e (idx r)).repr) ≪≫
    biproduct.mapIso u ≪≫ dH.symm

end AlphaPlusEssSurj

/-! ### Main Theorem: Picard Surjectivity -/

section Main

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B] [PivotalCategory B]
  [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]

/-- **Picard Surjectivity (ENO 2010, Theorem 5.2, existence half)**: every additive `ℂ`-linear
braided autoequivalence `σ` on a modular tensor category `B` realizing a modular Verlinde fusion
ring `M` is represented via `α±`-induction by an `α`-invertible `ℂ`-linear finite semisimple left
`B`-module category with finitely many simple classes, finite-dimensional Hom spaces, and bilinear
action. -/
theorem picard_surjectivity (hB : HasModularRealization M B)
    (σ : BraidedAutoequiv B) [σ.functor.Additive] [Functor.Linear ℂ σ.functor] :
    ∃ (Mod : Type (max u₁ v₁)) (_ : Category.{v₁} Mod) (_ : Abelian Mod) (_ : Linear ℂ Mod)
      (_ : IsFiniteSemisimpleCategory Mod) (_ : Finite (SimpleClasses Mod))
      (_ : ∀ X Y : Mod, FiniteDimensional ℂ (X ⟶ Y)) (_ : MonoidalLeftAction B Mod),
      IsBilinearLeftAction ℂ B Mod ∧ IsAlphaInvertibleModule B Mod ∧
      RepresentsBraidedAutoequiv B Mod σ := by
  obtain ⟨e, h⟩ := hB
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  obtain ⟨X₀, hX₀⟩ := TwistedCenter.exists_simple (B := B) (σ := σ)
  let _ : Simple X₀ := hX₀
  let P := indecProp σ e X₀
  let _ := indecProp_containsZero σ e X₀
  let _ := indecProp_closedUnderSubobjects σ e X₀
  let _ := indecProp_closedUnderQuotients σ e X₀
  let _ := indecProp_closedUnderFiniteProducts σ e X₀
  let _ := indecProp_stableUnderLeftAction σ h X₀
  let _ := indecMod_isFiniteSemisimple σ e X₀
  let _ := indecMod_finite_simpleClasses σ e X₀
  let _ := indecMod_finiteDimensional σ e X₀
  have hbMod : IsBilinearLeftAction ℂ B P.FullSubcategory := indecMod_bilinear σ h X₀
  let X₀' : P.FullSubcategory := ⟨X₀, indecProp_base σ h X₀⟩
  have _ : Simple X₀' := (indecMod_simple_iff σ e X₀ X₀').mpr hX₀
  have hne : Nonempty (SimpleClasses P.FullSubcategory) := ⟨SimpleClasses.classOf X₀'⟩
  have hindec := indecMod_indecomposable σ h X₀
  let eMod := indecAlphaIso σ h X₀
  have heMod_mon : NatTrans.IsMonoidal eMod.hom := isMonoidal_indecAlphaIso σ h X₀
  have hSimple_id := simple_id_of_indecomposable (B := B) (M₁ := P.FullSubcategory) hbMod hne hindec
  have hbij := alphaPlus_map_bijective (B := B) (M₁ := P.FullSubcategory) hbMod h eMod hSimple_id
  have _ : (alphaPlus B P.FullSubcategory).Full :=
    ⟨fun {X Y} g ↦ ⟨(hbij X Y).2 g |>.choose, (hbij X Y).2 g |>.choose_spec⟩⟩
  have _ : (alphaPlus B P.FullSubcategory).Faithful :=
    ⟨fun {X Y} {f₁ f₂} hEq ↦ (hbij X Y).1 hEq⟩
  have _ : (alphaPlus B P.FullSubcategory).EssSurj :=
    alphaPlus_essSurj_of_fullyFaithful (B := B) (M₁ := P.FullSubcategory) hbMod h hne hindec hbij
  have hEqPlus : (alphaPlus B P.FullSubcategory).IsEquivalence :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have _ : (alphaPlus B P.FullSubcategory).IsEquivalence := hEqPlus
  have _ : (σ.functor ⋙ alphaMinus B P.FullSubcategory).IsEquivalence :=
    Functor.isEquivalence_of_iso eMod
  have hEqMinus : (alphaMinus B P.FullSubcategory).IsEquivalence :=
    Functor.isEquivalence_of_comp_left σ.functor (alphaMinus B P.FullSubcategory)
  refine ⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hbMod, ⟨⟨hEqPlus⟩, ⟨hEqMinus⟩⟩,
    ⟨eMod, heMod_mon⟩⟩

end Main

end CategoryTheory
