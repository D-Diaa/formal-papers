module

public import PaperLib.CategoryTheory.ModularTensorExtension.VerlindeProjectors

/-!
# Picard Injectivity for Modular Tensor Categories

Proves the uniqueness (injectivity) half of the Etingof--Nikshych--Ostrik Picard classification
(ENO 2010, Theorem 5.2): any two $\alpha$-invertible $\mathbb{C}$-linear abelian finite semisimple
left $\mathcal{B}$-module categories representing the same additive $\mathbb{C}$-linear braided
autoequivalence $\sigma$ are $\mathbb{C}$-linearly left $\mathcal{B}$-module equivalent.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti

end CategoryTheory

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti

section Helpers

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

/-- Left unitor isomorphism `(LeftLinearFunctor.id B M₁).comp F ≅ F`. -/
def LeftLinearFunctor.leftUnitorComp {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction B M₁]
    {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
    (F : LeftLinearFunctor B M₁ M₂) : (LeftLinearFunctor.id B M₁).comp F ≅ F :=
  let _ : NatTrans.IsLeftLinear
      (F₁ := ((LeftLinearFunctor.id B M₁).comp F).toFunctor) (F₂ := F.toFunctor)
      F.toFunctor.leftUnitor.hom B :=
    ⟨fun X m ↦ by
      change (μₗ F.toFunctor X m ≫ F.toFunctor.map (𝟙 (X ⊙ₗ m))) ≫ 𝟙 (F.toFunctor.obj (X ⊙ₗ m)) =
        X ⊴ₗ 𝟙 (F.toFunctor.obj m) ≫ μₗ F.toFunctor X m
      simp only [F.toFunctor.map_id, actionHomRight_id, id_comp, comp_id]⟩
  LeftLinearFunctor.isoMk (F := (LeftLinearFunctor.id B M₁).comp F) (G := F)
    F.toFunctor.leftUnitor

omit [BraidedCategory B] in
@[simp] lemma LeftLinearFunctor.leftUnitorComp_hom_app {M₁ : Type u₂} [Category.{v₂} M₁]
    [MonoidalLeftAction B M₁] {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (LeftLinearFunctor.leftUnitorComp F).hom.hom.app m = 𝟙 (F.toFunctor.obj m) := rfl

omit [BraidedCategory B] in
@[simp] lemma LeftLinearFunctor.leftUnitorComp_inv_app {M₁ : Type u₂} [Category.{v₂} M₁]
    [MonoidalLeftAction B M₁] {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (LeftLinearFunctor.leftUnitorComp F).inv.hom.app m = 𝟙 (F.toFunctor.obj m) := rfl

/-- Whiskering an isomorphism of module functors on the left by a module functor. -/
def LeftLinearFunctor.isoWhiskerLeftComp {M₁ : Type u₂} [Category.{v₂} M₁]
    [MonoidalLeftAction B M₁] {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
    {M₃ : Type*} [Category* M₃] [MonoidalLeftAction B M₃]
    (F : LeftLinearFunctor B M₁ M₂) {G₁ G₂ : LeftLinearFunctor B M₂ M₃} (iso : G₁ ≅ G₂) :
    F.comp G₁ ≅ F.comp G₂ where
  hom := LeftLinearFunctor.whiskerLeftComp F iso.hom
  inv := LeftLinearFunctor.whiskerLeftComp F iso.inv
  hom_inv_id := by
    ext m
    change iso.hom.hom.app (F.toFunctor.obj m) ≫ iso.inv.hom.app (F.toFunctor.obj m) = 𝟙 _
    rw [← LeftLinearFunctor.comp_hom_app, iso.hom_inv_id]; rfl
  inv_hom_id := by
    ext m
    change iso.inv.hom.app (F.toFunctor.obj m) ≫ iso.hom.hom.app (F.toFunctor.obj m) = 𝟙 _
    rw [← LeftLinearFunctor.comp_hom_app, iso.inv_hom_id]; rfl

/-- Whiskering an isomorphism of module functors on the right by a module functor. -/
def LeftLinearFunctor.isoWhiskerRightComp {M₁ : Type u₂} [Category.{v₂} M₁]
    [MonoidalLeftAction B M₁] {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
    {M₃ : Type*} [Category* M₃] [MonoidalLeftAction B M₃]
    {F₁ F₂ : LeftLinearFunctor B M₁ M₂} (iso : F₁ ≅ F₂) (G : LeftLinearFunctor B M₂ M₃) :
    F₁.comp G ≅ F₂.comp G where
  hom := LeftLinearFunctor.whiskerRightComp iso.hom G
  inv := LeftLinearFunctor.whiskerRightComp iso.inv G
  hom_inv_id := by
    ext m
    change G.toFunctor.map (iso.hom.hom.app m) ≫ G.toFunctor.map (iso.inv.hom.app m) = 𝟙 _
    rw [← G.toFunctor.map_comp, ← LeftLinearFunctor.comp_hom_app, iso.hom_inv_id,
      LeftLinearFunctor.id_hom, NatTrans.id_app, G.toFunctor.map_id]
  inv_hom_id := by
    ext m
    change G.toFunctor.map (iso.inv.hom.app m) ≫ G.toFunctor.map (iso.hom.hom.app m) = 𝟙 _
    rw [← G.toFunctor.map_comp, ← LeftLinearFunctor.comp_hom_app, iso.inv_hom_id,
      LeftLinearFunctor.id_hom, NatTrans.id_app, G.toFunctor.map_id]

end Helpers

end PaperLib.CategoryTheory

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti

section Helpers

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

/-- An $\alpha$-invertible left `B`-module category over a category with simple unit is nonzero. -/
theorem exists_not_isZero_of_alphaInvertible [Preadditive B] [Simple (𝟙_ B)]
    {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction B M₁]
    [IsAlphaInvertibleModule B M₁] : ∃ m : M₁, ¬IsZero m := by
  by_contra h
  push Not at h
  have hmap : (alphaPlus B M₁).map (𝟙 (𝟙_ B)) = (alphaPlus B M₁).map (0 : 𝟙_ B ⟶ 𝟙_ B) := by
    ext m
    have hz : IsZero (𝟙_ B ⊙ₗ m) := IsZero.of_iso (h m) (λₗ[B] m)
    exact hz.eq_of_src _ _
  exact CategoryTheory.id_ne_zero (𝟙_ B) ((alphaPlus B M₁).map_injective hmap)

/-- `alphaPlus B M` is additive when the left action is bilinear. -/
theorem alphaPlus_additive [Preadditive B] [Linear ℂ B]
    {M₁ : Type u₂} [Category.{v₂} M₁] [Preadditive M₁] [Linear ℂ M₁] [MonoidalLeftAction B M₁]
    (hb : IsBilinearLeftAction ℂ B M₁) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
    (alphaPlus B M₁).Additive := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
  refine ⟨fun {X Y} f g ↦ ?_⟩
  ext m
  let _ := (hb.2 m).1
  rw [LeftLinearFunctor.add_hom_app hb]
  exact (actionRight B m).map_add

/-- `alphaPlus B M` is `ℂ`-linear when the left action is bilinear. -/
theorem alphaPlus_linear [Preadditive B] [Linear ℂ B]
    {M₁ : Type u₂} [Category.{v₂} M₁] [Preadditive M₁] [Linear ℂ M₁] [MonoidalLeftAction B M₁]
    (hb : IsBilinearLeftAction ℂ B M₁) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb
    Functor.Linear ℂ (alphaPlus B M₁) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb
  let _ := alphaPlus_additive hb
  refine ⟨fun {X Y} f c ↦ ?_⟩
  ext m
  let _ := (hb.2 m).1
  let _ := (hb.2 m).2
  rw [LeftLinearFunctor.smul_hom_app hb]
  exact (actionRight B m).map_smul c f

/-- A fully faithful `ℂ`-linear functor induces a `ℂ`-linear equivalence on Hom spaces. -/
private def homLinearEquivOfFullyFaithful {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] [Functor.Linear ℂ F] (X Y : C) :
    (X ⟶ Y) ≃ₗ[ℂ] (F.obj X ⟶ F.obj Y) :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ F.map f
      map_add' := fun _ _ ↦ F.map_add
      map_smul' := fun c f ↦ F.map_smul c f }
    ⟨fun _ _ h ↦ F.map_injective h, fun g ↦ ⟨F.preimage g, F.map_preimage g⟩⟩

end Helpers

section PicardInjectivityCore

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B] [PivotalCategory B]
  [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]
  {σ : BraidedAutoequiv B}
  {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₁]
  {M₂ : Type u₃} [Category.{v₃} M₂] [Abelian M₂] [Linear ℂ M₂]
  [IsFiniteSemisimpleCategory M₂] [Finite (SimpleClasses M₂)]
  [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₂]

omit [Finite (SimpleClasses M₂)] in
/-- Shift a simple module functor to obtain a simple module functor of Verlinde index `M.unit`. -/
theorem exists_simple_verlindeIndex_unit
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    [IsAlphaInvertibleModule B M₁] [IsAlphaInvertibleModule B M₂]
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom] :
    ∃ F₀ : LeftLinearFunctor B M₁ M₂,
      (let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂; Simple F₀) ∧
      (let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
       let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
       ∀ k : I, monodromyTrace e₁ e₂ (e k).repr F₀ =
         (M.sMatrix k M.unit / (M.qdim M.unit : ℂ)) • 𝟙 F₀) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  let _ := LeftLinearFunctor.isFiniteSemisimpleCategory (B := B) (M₁ := M₁) (M₂ := M₂) hb₁ hb₂
  have hM₁ : ∃ m₁ : M₁, ¬IsZero m₁ := exists_not_isZero_of_alphaInvertible (B := B)
  have hM₂ : ∃ m₂ : M₂, ¬IsZero m₂ := exists_not_isZero_of_alphaInvertible (B := B)
  obtain ⟨F, hF⟩ := LeftLinearFunctor.exists_simple (B := B) hb₁ hb₂ hM₁ hM₂
  let _ : Simple F := hF
  obtain ⟨y, hy, -⟩ := exists_unique_verlindeIndex_of_simple hb₁ hb₂ h e₁ e₂ F hF
  let j₀ : I := M.dual y
  let G : LeftLinearFunctor B M₁ M₂ := F.comp (alphaPlusObj B M₂ (e j₀).repr)
  have hPG_ne : verlindeProj hb₂ h e₁ e₂ M.unit G ≠ 0 := by
    intro h0
    have htr := modPartialTrace_verlindeProj_comp_alphaPlusObj hb₂ h e₁ e₂ hy j₀ M.unit
    change modPartialTrace (e j₀).repr (verlindeProj hb₂ h e₁ e₂ M.unit G) = _ at htr
    rw [h0, modPartialTrace_zero hb₂] at htr
    have hfus : M.fusion j₀ y M.unit = 1 := by
      rw [M.fusion_comm, M.fusion_dual]; simp [j₀]
    rw [hfus, M.qdim_unit, Nat.cast_one, mul_one] at htr
    have hcoef : ((1 : ℝ) : ℂ) / (M.qdim y : ℂ) ≠ 0 := by
      simp [Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero y)]
    exact hcoef (eq_zero_of_smul_id_eq_zero htr.symm)
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples G
  let _ := hι; let _ := hf; let _ := hbf
  have hex : ∃ a : ι, verlindeProj hb₂ h e₁ e₂ M.unit (f a) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPG_ne
    rw [← cancel_mono d.hom, ← cancel_epi d.inv, zero_comp, comp_zero]
    refine biproduct.hom_ext' _ _ fun a ↦ biproduct.hom_ext _ _ fun b ↦ ?_
    have h1 := verlindeProj_naturality hb₂ h e₁ e₂ M.unit d.inv
    have h2 := verlindeProj_naturality hb₂ h e₁ e₂ M.unit (biproduct.ι f a)
    simp only [assoc]
    rw [reassoc_of% h1, d.inv_hom_id_assoc, reassoc_of% h2, hall a]
    simp
  obtain ⟨a, ha⟩ := hex
  let _ : Simple (f a) := hf a
  obtain ⟨y₀, hy₀, -⟩ := exists_unique_verlindeIndex_of_simple hb₁ hb₂ h e₁ e₂ (f a) (hf a)
  have hp := verlindeProj_of_simple hb₂ h e₁ e₂ hy₀ M.unit
  have hy₀_eq : y₀ = M.unit := by
    by_contra hne
    simp only [hne, ↓reduceIte, zero_smul] at hp
    exact ha hp
  subst hy₀_eq
  exact ⟨f a, hf a, hy₀⟩

omit [Finite (SimpleClasses M₂)] in
/-- For a simple functor `F₀` of Verlinde index `M.unit` and any `j ≠ M.unit`, the unit Verlinde
projector vanishes on `F₀.comp (alphaPlusObj B M₂ (e j).repr)`. -/
theorem verlindeProj_comp_alphaPlusObj_eq_zero_of_ne_unit
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    [IsAlphaInvertibleModule B M₂]
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (F₀ : LeftLinearFunctor B M₁ M₂)
    (hy₀ : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
      let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
      ∀ k : I, monodromyTrace e₁ e₂ (e k).repr F₀ =
        (M.sMatrix k M.unit / (M.qdim M.unit : ℂ)) • 𝟙 F₀)
    {j : I} (hj : j ≠ M.unit) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    verlindeProj hb₂ h e₁ e₂ M.unit (F₀.comp (alphaPlusObj B M₂ (e j).repr)) = 0 := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₂) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₂) hb₂
  let _ := alphaPlus_additive hb₂
  let _ := alphaPlus_linear hb₂
  let Z : B := (e j).repr
  let p : F₀.comp (alphaPlusObj B M₂ Z) ⟶ F₀.comp (alphaPlusObj B M₂ Z) :=
    verlindeProj hb₂ h e₁ e₂ M.unit (F₀.comp (alphaPlusObj B M₂ Z))
  have hp_idem : p ≫ p = p := verlindeProj_idem hb₁ hb₂ h e₁ e₂ M.unit _
  have hp_tr : modPartialTrace Z p = 0 := by
    have htr := modPartialTrace_verlindeProj_comp_alphaPlusObj hb₂ h e₁ e₂ hy₀ j M.unit
    have hfus : M.fusion j M.unit M.unit = 0 := by
      rw [M.fusion_comm, M.fusion_unit_left]; simp [hj]
    rw [hfus] at htr
    simpa [p, Z] using htr
  let R : LeftLinearFunctor B M₂ M₁ := leftLinearRightAdjoint hb₁ hb₂ F₀
  let adj : F₀.toFunctor ⊣ R.toFunctor := leftLinearRightAdjointAdj hb₁ hb₂ F₀
  let p' : (R.comp F₀).comp (alphaPlusObj B M₂ Z) ⟶ (R.comp F₀).comp (alphaPlusObj B M₂ Z) :=
    (LeftLinearFunctor.assocComp R F₀ (alphaPlusObj B M₂ Z)).hom ≫
      LeftLinearFunctor.whiskerLeftComp R p ≫
      (LeftLinearFunctor.assocComp R F₀ (alphaPlusObj B M₂ Z)).inv
  have hp'_app (m₂ : M₂) : p'.hom.app m₂ = p.hom.app (R.toFunctor.obj m₂) := by
    change 𝟙 _ ≫ p.hom.app (R.toFunctor.obj m₂) ≫ 𝟙 _ = _
    simp only [id_comp, comp_id]
  have hp'_idem : p' ≫ p' = p' := by
    ext m₂
    rw [LeftLinearFunctor.comp_hom_app, hp'_app]
    exact congrArg (fun k ↦ k.hom.app (R.toFunctor.obj m₂)) hp_idem
  have hp'_tr : modPartialTrace Z p' = 0 := by
    ext m₂
    rw [modPartialTrace_precomp Z R p p' hp'_app m₂, hp_tr,
      LeftLinearFunctor.zero_hom_app hb₂, LeftLinearFunctor.zero_hom_app hb₂]
    rfl
  let A' : B := (alphaPlus B M₂).objPreimage (R.comp F₀)
  let iso' : (alphaPlus B M₂).obj A' ≅ R.comp F₀ := (alphaPlus B M₂).objObjPreimageIso (R.comp F₀)
  let wIso := LeftLinearFunctor.isoWhiskerRightComp iso' (alphaPlusObj B M₂ Z)
  let eZA : (alphaPlus B M₂).obj (Z ⊗ A') ≅ (R.comp F₀).comp (alphaPlusObj B M₂ Z) :=
    (Functor.Monoidal.μIso (alphaPlus B M₂) Z A').symm ≪≫ wIso
  let qEnd : (alphaPlus B M₂).obj (Z ⊗ A') ⟶ (alphaPlus B M₂).obj (Z ⊗ A') :=
    eZA.hom ≫ p' ≫ eZA.inv
  let q : Z ⊗ A' ⟶ Z ⊗ A' := (alphaPlus B M₂).preimage qEnd
  have hq_map : (alphaPlus B M₂).map q = qEnd := (alphaPlus B M₂).map_preimage qEnd
  have hq_idem : q ≫ q = q := by
    apply (alphaPlus B M₂).map_injective
    rw [Functor.map_comp, hq_map]
    simp only [qEnd, assoc, Iso.inv_hom_id_assoc, reassoc_of% hp'_idem]
  have hq_ptr : leftPartialTrace Z q = 0 := by
    apply (alphaPlus B M₂).map_injective
    rw [Functor.map_zero, ← modPartialTrace_alphaPlus Z A' q, hq_map]
    let pA' : ((alphaPlus B M₂).obj A').comp (alphaPlusObj B M₂ Z) ⟶
        ((alphaPlus B M₂).obj A').comp (alphaPlusObj B M₂ Z) :=
      wIso.hom ≫ p' ≫ wIso.inv
    have hconj : μ (alphaPlus B M₂) Z A' ≫ qEnd ≫ δ (alphaPlus B M₂) Z A' = pA' := by
      let mHom : ((alphaPlus B M₂).obj A').comp (alphaPlusObj B M₂ Z) ⟶
          (alphaPlus B M₂).obj (Z ⊗ A') := μ (alphaPlus B M₂) Z A'
      let mInv : (alphaPlus B M₂).obj (Z ⊗ A') ⟶
          ((alphaPlus B M₂).obj A').comp (alphaPlusObj B M₂ Z) := δ (alphaPlus B M₂) Z A'
      have hμδ : mHom ≫ mInv = 𝟙 (((alphaPlus B M₂).obj A').comp (alphaPlusObj B M₂ Z)) :=
        Functor.Monoidal.μ_δ (alphaPlus B M₂) Z A'
      change mHom ≫ ((mInv ≫ wIso.hom) ≫ p' ≫ (wIso.inv ≫ mHom)) ≫ mInv = wIso.hom ≫ p' ≫ wIso.inv
      simp only [assoc, reassoc_of% hμδ, hμδ, comp_id]
    have hnat : LeftLinearFunctor.whiskerRightComp iso'.hom (alphaPlusObj B M₂ Z) ≫ p' =
        pA' ≫ LeftLinearFunctor.whiskerRightComp iso'.hom (alphaPlusObj B M₂ Z) := by
      change wIso.hom ≫ p' = (wIso.hom ≫ p' ≫ wIso.inv) ≫ wIso.hom
      simp only [assoc, wIso.inv_hom_id, comp_id]
    have htr_eq := modPartialTrace_naturality Z iso'.hom pA' p' hnat
    rw [hp'_tr, comp_zero] at htr_eq
    have htr_conj : modPartialTrace Z (μ (alphaPlus B M₂) Z A' ≫ qEnd ≫ δ (alphaPlus B M₂) Z A') =
        modPartialTrace Z pA' := congrArg (modPartialTrace Z) hconj
    rw [htr_conj, ← cancel_mono iso'.hom, zero_comp]
    exact htr_eq.symm
  have hq_tr : TauCeti.trace q = 0 := by
    rw [← trace_leftPartialTrace Z q, hq_ptr, TauCeti.trace_zero]
  have hq_zero : q = 0 := idempotent_eq_zero_of_trace_eq_zero h q hq_idem hq_tr
  have hp'_zero : p' = 0 := by
    have hqEnd_zero : qEnd = 0 := by rw [← hq_map, hq_zero, Functor.map_zero]
    rw [← cancel_epi eZA.hom, ← cancel_mono eZA.inv, comp_zero, zero_comp, assoc]
    exact hqEnd_zero
  have hp_R (m₂ : M₂) : p.hom.app (R.toFunctor.obj m₂) = 0 := by
    rw [← hp'_app m₂, hp'_zero, LeftLinearFunctor.zero_hom_app hb₂]
    rfl
  ext m₁
  rw [LeftLinearFunctor.zero_hom_app hb₂]
  let pm : Z ⊙ₗ F₀.toFunctor.obj m₁ ⟶ Z ⊙ₗ F₀.toFunctor.obj m₁ := p.hom.app m₁
  let pmR : Z ⊙ₗ F₀.toFunctor.obj (R.toFunctor.obj (F₀.toFunctor.obj m₁)) ⟶
      Z ⊙ₗ F₀.toFunctor.obj (R.toFunctor.obj (F₀.toFunctor.obj m₁)) :=
    p.hom.app (R.toFunctor.obj (F₀.toFunctor.obj m₁))
  let um : m₁ ⟶ R.toFunctor.obj (F₀.toFunctor.obj m₁) := adj.unit.app m₁
  let cm : F₀.toFunctor.obj (R.toFunctor.obj (F₀.toFunctor.obj m₁)) ⟶ F₀.toFunctor.obj m₁ :=
    adj.counit.app (F₀.toFunctor.obj m₁)
  have hnat : pm ≫ Z ⊴ₗ F₀.toFunctor.map um = 0 := by
    have hn : Z ⊴ₗ F₀.toFunctor.map um ≫ pmR = pm ≫ Z ⊴ₗ F₀.toFunctor.map um :=
      p.hom.naturality (adj.unit.app m₁)
    have hR0 : pmR = 0 := hp_R (F₀.toFunctor.obj m₁)
    rw [← hn, hR0, comp_zero]
  have htri : F₀.toFunctor.map um ≫ cm = 𝟙 (F₀.toFunctor.obj m₁) :=
    adj.left_triangle_components m₁
  change pm = 0
  calc
    pm = pm ≫ Z ⊴ₗ 𝟙 (F₀.toFunctor.obj m₁) := by rw [actionHomRight_id, comp_id]
    _ = pm ≫ Z ⊴ₗ (F₀.toFunctor.map um ≫ cm) := by rw [htri]
    _ = (pm ≫ Z ⊴ₗ F₀.toFunctor.map um) ≫ Z ⊴ₗ cm := by rw [actionHomRight_comp, assoc]
    _ = 0 := by rw [hnat, zero_comp]

/-- Underlying function of the adjunction mate map from `alphaPlusObj B M₁ Z ⟶ F₀.comp R` to
`F₀.comp (alphaPlusObj B M₂ Z) ⟶ F₀`. -/
private def adjMateFun (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (F₀ : LeftLinearFunctor B M₁ M₂) (Z : B)
    (g : alphaPlusObj B M₁ Z ⟶ F₀.comp (leftLinearRightAdjoint hb₁ hb₂ F₀)) :
    F₀.comp (alphaPlusObj B M₂ Z) ⟶ F₀ :=
  (alphaPlusCommutorGen Z F₀).hom ≫
    LeftLinearFunctor.whiskerRightComp g F₀ ≫
    (LeftLinearFunctor.assocComp F₀ (leftLinearRightAdjoint hb₁ hb₂ F₀) F₀).hom ≫
    LeftLinearFunctor.whiskerLeftComp F₀ (leftLinearRightAdjointCounit hb₁ hb₂ F₀) ≫
    (LeftLinearFunctor.rightUnitorComp F₀).hom

omit [IsFiniteSemisimpleCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  [PivotalCategory B] [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)] [IsFiniteSemisimpleCategory M₂]
  [Finite (SimpleClasses M₂)] in
private lemma adjMateFun_hom_app (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F₀ : LeftLinearFunctor B M₁ M₂) (Z : B)
    (g : alphaPlusObj B M₁ Z ⟶ F₀.comp (leftLinearRightAdjoint hb₁ hb₂ F₀)) (m₁ : M₁) :
    let gm : Z ⊙ₗ m₁ ⟶ (leftLinearRightAdjoint hb₁ hb₂ F₀).toFunctor.obj (F₀.toFunctor.obj m₁) :=
      g.hom.app m₁
    let cu : F₀.toFunctor.obj
        ((leftLinearRightAdjoint hb₁ hb₂ F₀).toFunctor.obj (F₀.toFunctor.obj m₁)) ⟶
        F₀.toFunctor.obj m₁ :=
      (leftLinearRightAdjointAdj hb₁ hb₂ F₀).counit.app (F₀.toFunctor.obj m₁)
    (adjMateFun hb₁ hb₂ F₀ Z g).hom.app m₁ =
      μₗ F₀.toFunctor Z m₁ ≫ F₀.toFunctor.map gm ≫ cu := by
  intro gm cu
  let cu' : F₀.toFunctor.obj
      ((leftLinearRightAdjoint hb₁ hb₂ F₀).toFunctor.obj (F₀.toFunctor.obj m₁)) ⟶
      F₀.toFunctor.obj m₁ :=
    (leftLinearRightAdjointCounit hb₁ hb₂ F₀).hom.app (F₀.toFunctor.obj m₁)
  have hcu : cu' = cu :=
    congrArg (fun k ↦ k.app (F₀.toFunctor.obj m₁)) (leftLinearRightAdjointCounit_hom hb₁ hb₂ F₀)
  change μₗ F₀.toFunctor Z m₁ ≫ F₀.toFunctor.map gm ≫ 𝟙 _ ≫ cu' ≫ 𝟙 (F₀.toFunctor.obj m₁) = _
  rw [id_comp, comp_id, hcu]

/-- The injective `ℂ`-linear adjunction mate map from `alphaPlusObj B M₁ Z ⟶ F₀.comp R` to
`F₀.comp (alphaPlusObj B M₂ Z) ⟶ F₀`. -/
private def adjMate (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (F₀ : LeftLinearFunctor B M₁ M₂) (Z : B) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    (alphaPlusObj B M₁ Z ⟶ F₀.comp (leftLinearRightAdjoint hb₁ hb₂ F₀)) →ₗ[ℂ]
      (F₀.comp (alphaPlusObj B M₂ Z) ⟶ F₀) :=
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := leftLinearFunctor_additive hb₁ hb₂ F₀
  let _ := leftLinearFunctor_linear hb₁ hb₂ F₀
  { toFun := adjMateFun hb₁ hb₂ F₀ Z
    map_add' := fun g₁ g₂ ↦ by
      ext m₁
      rw [LeftLinearFunctor.add_hom_app hb₂, adjMateFun_hom_app, adjMateFun_hom_app,
        adjMateFun_hom_app]
      let g1m : Z ⊙ₗ m₁ ⟶
          (leftLinearRightAdjoint hb₁ hb₂ F₀).toFunctor.obj (F₀.toFunctor.obj m₁) := g₁.hom.app m₁
      let g2m : Z ⊙ₗ m₁ ⟶
          (leftLinearRightAdjoint hb₁ hb₂ F₀).toFunctor.obj (F₀.toFunctor.obj m₁) := g₂.hom.app m₁
      have hadd : ((g₁ + g₂).hom.app m₁ : Z ⊙ₗ m₁ ⟶ _) = g1m + g2m :=
        LeftLinearFunctor.add_hom_app hb₁ g₁ g₂ m₁
      rw [hadd, F₀.toFunctor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      rfl
    map_smul' := fun c g ↦ by
      ext m₁
      rw [RingHom.id_apply, LeftLinearFunctor.smul_hom_app hb₂, adjMateFun_hom_app,
        adjMateFun_hom_app]
      let gm : Z ⊙ₗ m₁ ⟶
          (leftLinearRightAdjoint hb₁ hb₂ F₀).toFunctor.obj (F₀.toFunctor.obj m₁) := g.hom.app m₁
      have hsmul : ((c • g).hom.app m₁ : Z ⊙ₗ m₁ ⟶ _) = c • gm :=
        LeftLinearFunctor.smul_hom_app hb₁ c g m₁
      rw [hsmul, F₀.toFunctor.map_smul, Linear.smul_comp, Linear.comp_smul]
      rfl }

omit [IsFiniteSemisimpleCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  [PivotalCategory B] [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)] [IsFiniteSemisimpleCategory M₂]
  [Finite (SimpleClasses M₂)] in
private lemma adjMate_injective (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F₀ : LeftLinearFunctor B M₁ M₂) (Z : B) :
    Function.Injective (adjMate hb₁ hb₂ F₀ Z) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let adj := leftLinearRightAdjointAdj hb₁ hb₂ F₀
  intro g₁ g₂ hEq
  ext m₁
  have hm : (adjMateFun hb₁ hb₂ F₀ Z g₁).hom.app m₁ = (adjMateFun hb₁ hb₂ F₀ Z g₂).hom.app m₁ :=
    congrArg (fun k ↦ k.hom.app m₁) hEq
  rw [adjMateFun_hom_app, adjMateFun_hom_app] at hm
  have hepi : IsIso (μₗ F₀.toFunctor Z m₁) :=
    inferInstanceAs (IsIso (Functor.LeftLinear.μₗIso F₀.toFunctor Z m₁).hom)
  have h1 : F₀.toFunctor.map (g₁.hom.app m₁) ≫ adj.counit.app (F₀.toFunctor.obj m₁) =
      F₀.toFunctor.map (g₂.hom.app m₁) ≫ adj.counit.app (F₀.toFunctor.obj m₁) :=
    (cancel_epi (μₗ F₀.toFunctor Z m₁)).mp hm
  have h2 : (adj.homEquiv (Z ⊙ₗ m₁) (F₀.toFunctor.obj m₁)).symm (g₁.hom.app m₁) =
      (adj.homEquiv (Z ⊙ₗ m₁) (F₀.toFunctor.obj m₁)).symm (g₂.hom.app m₁) := by
    change F₀.toFunctor.map (g₁.hom.app m₁) ≫ adj.counit.app (F₀.toFunctor.obj m₁) =
      F₀.toFunctor.map (g₂.hom.app m₁) ≫ adj.counit.app (F₀.toFunctor.obj m₁)
    exact h1
  exact (adj.homEquiv (Z ⊙ₗ m₁) (F₀.toFunctor.obj m₁)).symm.injective h2

omit [Finite (SimpleClasses M₂)] in
/-- Any simple module functor `F₀ : LeftLinearFunctor B M₁ M₂` of Verlinde index `M.unit` between
$\alpha$-invertible module categories is an equivalence. -/
theorem isEquivalence_of_simple_verlindeIndex_unit
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    [IsAlphaInvertibleModule B M₁] [IsAlphaInvertibleModule B M₂]
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e)
    (e₁ : alphaPlus B M₁ ≅ σ.functor ⋙ alphaMinus B M₁)
    (e₂ : alphaPlus B M₂ ≅ σ.functor ⋙ alphaMinus B M₂)
    [NatTrans.IsMonoidal e₁.hom] [NatTrans.IsMonoidal e₂.hom]
    (F₀ : LeftLinearFunctor B M₁ M₂)
    (hF₀ : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂; Simple F₀)
    (hy₀ : let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
      let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
      ∀ k : I, monodromyTrace e₁ e₂ (e k).repr F₀ =
        (M.sMatrix k M.unit / (M.qdim M.unit : ℂ)) • 𝟙 F₀) :
    F₀.toFunctor.IsEquivalence := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₁
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₂) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₂) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₂) hb₂
  let _ := alphaPlus_additive hb₁
  let _ := alphaPlus_linear hb₁
  let _ := alphaPlus_additive hb₂
  let _ := alphaPlus_linear hb₂
  let _ := leftLinearFunctor_additive hb₁ hb₂ F₀
  let _ := leftLinearFunctor_linear hb₁ hb₂ F₀
  have _ : Finite (SimpleClasses B) := Finite.of_equiv I e
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  have _ : ∀ U V : LeftLinearFunctor B M₁ M₂, FiniteDimensional ℂ (U ⟶ V) := fun U V ↦
    LeftLinearFunctor.finiteDimensional_hom hb₁ hb₂ U V
  have _ : ∀ U V : LeftLinearEnd B M₁, FiniteDimensional ℂ (U ⟶ V) := fun U V ↦
    LeftLinearFunctor.finiteDimensional_hom hb₁ hb₁ U V
  let _ : Simple F₀ := hF₀
  let R : LeftLinearFunctor B M₂ M₁ := leftLinearRightAdjoint hb₁ hb₂ F₀
  let adj : F₀.toFunctor ⊣ R.toFunctor := leftLinearRightAdjointAdj hb₁ hb₂ F₀
  let ηAdj : LeftLinearFunctor.id B M₁ ⟶ F₀.comp R := leftLinearRightAdjointUnit hb₁ hb₂ F₀
  let εAdj : R.comp F₀ ⟶ LeftLinearFunctor.id B M₂ := leftLinearRightAdjointCounit hb₁ hb₂ F₀
  -- Step 1: `ηAdj ≠ 0` and `εAdj ≠ 0` since `F₀` is simple (hence nonzero).
  have hF₀_ne_zero : ∃ m₁ : M₁, ¬IsZero (F₀.toFunctor.obj m₁) := by
    by_contra hall
    push Not at hall
    apply CategoryTheory.id_ne_zero F₀
    ext m₁
    rw [LeftLinearFunctor.zero_hom_app hb₂]
    exact (hall m₁).eq_of_src _ _
  have hη_ne : ηAdj ≠ 0 := by
    intro h0
    obtain ⟨m₁, hm₁⟩ := hF₀_ne_zero
    have hu : adj.unit.app m₁ = 0 :=
      (congrArg (fun k ↦ k.app m₁) (leftLinearRightAdjointUnit_hom hb₁ hb₂ F₀)).symm.trans
        ((congrArg (fun k ↦ k.hom.app m₁) h0).trans
          (LeftLinearFunctor.zero_hom_app hb₁ (LeftLinearFunctor.id B M₁) (F₀.comp R) m₁))
    have hid : 𝟙 (F₀.toFunctor.obj m₁) = 0 := by
      rw [← adj.left_triangle_components m₁, hu, F₀.toFunctor.map_zero, zero_comp]
    exact hm₁ ((IsZero.iff_id_eq_zero _).mpr hid)
  have hε_ne : εAdj ≠ 0 := by
    intro h0
    obtain ⟨m₁, hm₁⟩ := hF₀_ne_zero
    have hc : adj.counit.app (F₀.toFunctor.obj m₁) = 0 :=
      (congrArg (fun k ↦ k.app (F₀.toFunctor.obj m₁))
          (leftLinearRightAdjointCounit_hom hb₁ hb₂ F₀)).symm.trans
        ((congrArg (fun k ↦ k.hom.app (F₀.toFunctor.obj m₁)) h0).trans
          (LeftLinearFunctor.zero_hom_app hb₂ (R.comp F₀) (LeftLinearFunctor.id B M₂)
            (F₀.toFunctor.obj m₁)))
    have hid : 𝟙 (F₀.toFunctor.obj m₁) = 0 := by
      rw [← adj.left_triangle_components m₁, hc, comp_zero]
    exact hm₁ ((IsZero.iff_id_eq_zero _).mpr hid)
  -- Step 2: `Hom(α⁺₁(S_j), F₀.comp R) = 0` for `j ≠ M.unit` and `finrank = 1` for `j = M.unit`.
  have hHom_ne {j : I} (hj : j ≠ M.unit)
      (g : alphaPlusObj B M₁ (e j).repr ⟶ F₀.comp R) : g = 0 := by
    apply adjMate_injective hb₁ hb₂ F₀ (e j).repr
    rw [map_zero]
    have hP_F₀ : verlindeProj hb₂ h e₁ e₂ M.unit F₀ = 𝟙 F₀ := by
      simpa using verlindeProj_of_simple hb₂ h e₁ e₂ hy₀ M.unit
    have hP_Z :
        verlindeProj hb₂ h e₁ e₂ M.unit (F₀.comp (alphaPlusObj B M₂ (e j).repr)) = 0 :=
      verlindeProj_comp_alphaPlusObj_eq_zero_of_ne_unit hb₁ hb₂ h e₁ e₂ F₀ hy₀ hj
    calc
      adjMate hb₁ hb₂ F₀ (e j).repr g = adjMate hb₁ hb₂ F₀ (e j).repr g ≫ 𝟙 F₀ := (comp_id _).symm
      _ = adjMate hb₁ hb₂ F₀ (e j).repr g ≫ verlindeProj hb₂ h e₁ e₂ M.unit F₀ := by rw [hP_F₀]
      _ = verlindeProj hb₂ h e₁ e₂ M.unit (F₀.comp (alphaPlusObj B M₂ (e j).repr)) ≫
            adjMate hb₁ hb₂ F₀ (e j).repr g := verlindeProj_naturality hb₂ h e₁ e₂ M.unit _
      _ = 0 := by rw [hP_Z, zero_comp]
  have hfin_unit : finrank ℂ (LeftLinearFunctor.id B M₁ ⟶ F₀.comp R) = 1 := by
    let isoU₁ : LeftLinearFunctor.id B M₁ ≅ alphaPlusObj B M₁ (𝟙_ B) :=
      Functor.Monoidal.εIso (alphaPlus B M₁)
    let isoU₂ : F₀.comp (alphaPlusObj B M₂ (𝟙_ B)) ≅ F₀ :=
      LeftLinearFunctor.isoWhiskerLeftComp F₀ (Functor.Monoidal.εIso (alphaPlus B M₂)).symm ≪≫
        LeftLinearFunctor.rightUnitorComp F₀
    let eDom : (LeftLinearFunctor.id B M₁ ⟶ F₀.comp R) ≃ₗ[ℂ]
        (alphaPlusObj B M₁ (𝟙_ B) ⟶ F₀.comp R) :=
      Linear.homCongr ℂ isoU₁ (Iso.refl (F₀.comp R))
    let eCod : (F₀.comp (alphaPlusObj B M₂ (𝟙_ B)) ⟶ F₀) ≃ₗ[ℂ] (F₀ ⟶ F₀) :=
      Linear.homCongr ℂ isoU₂ (Iso.refl F₀)
    have hle : finrank ℂ (LeftLinearFunctor.id B M₁ ⟶ F₀.comp R) ≤ finrank ℂ (F₀ ⟶ F₀) := by
      rw [eDom.finrank_eq, ← eCod.finrank_eq]
      exact LinearMap.finrank_le_finrank_of_injective (adjMate_injective hb₁ hb₂ F₀ (𝟙_ B))
    have hF₀_one : finrank ℂ (F₀ ⟶ F₀) = 1 := by
      rw [CategoryTheory.finrank_hom_simple_simple (𝕜 := ℂ) F₀ F₀]
      simp [Nonempty.intro (Iso.refl F₀)]
    have hpos : 0 < finrank ℂ (LeftLinearFunctor.id B M₁ ⟶ F₀.comp R) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨ηAdj, hη_ne⟩
    omega
  -- Step 3: Transport `F₀.comp R` across `alphaPlus B M₁` to prove `IsIso ηAdj`.
  let A : B := (alphaPlus B M₁).objPreimage (F₀.comp R)
  let isoA : (alphaPlus B M₁).obj A ≅ F₀.comp R := (alphaPlus B M₁).objObjPreimageIso (F₀.comp R)
  have hmultA : simpleMultiplicities A = simpleMultiplicities (𝟙_ B) := by
    classical
    ext S
    let k : I := e.symm S
    have hSk : S = e k := (e.apply_symm_apply S).symm
    rw [hSk]
    have hS_unit : simpleMultiplicities (𝟙_ B) (e k) = if k = M.unit then 1 else 0 := by
      rw [simpleMultiplicities_simple (𝟙_ B), Finsupp.single_apply]
      by_cases hku : k = M.unit
      · rw [hku, h.map_unit]; simp
      · have hne : SimpleClasses.classOf (𝟙_ B) ≠ e k := by
          rw [← h.map_unit]; exact fun heq ↦ hku (e.injective heq).symm
        simp [hku, hne]
    rw [hS_unit]
    have hmA : simpleMultiplicities A (e k) = finrank ℂ ((e k).repr ⟶ A) := by
      have hfr := finrank_hom_simple_eq_simpleMultiplicities ℂ (e k).repr A
      simpa only [SimpleClasses.classOf_repr] using hfr.symm
    rw [hmA, (homLinearEquivOfFullyFaithful (alphaPlus B M₁) (e k).repr A).finrank_eq,
      (Linear.homCongr ℂ (Iso.refl _) isoA).finrank_eq]
    by_cases hku : k = M.unit
    · rw [hku]
      simp only [↓reduceIte]
      have hu : (e M.unit).repr ≅ 𝟙_ B := by
        rw [h.map_unit]; exact SimpleClasses.classOfReprIso (𝟙_ B)
      let isoU : (alphaPlus B M₁).obj (e M.unit).repr ≅ LeftLinearFunctor.id B M₁ :=
        (alphaPlus B M₁).mapIso hu ≪≫ (Functor.Monoidal.εIso (alphaPlus B M₁)).symm
      rw [(Linear.homCongr ℂ isoU (Iso.refl (F₀.comp R))).finrank_eq, hfin_unit]
    · simp only [hku, ↓reduceIte]
      let _ : Subsingleton ((alphaPlus B M₁).obj (e k).repr ⟶ F₀.comp R) :=
        ⟨fun g₁ g₂ ↦ by rw [hHom_ne hku g₁, hHom_ne hku g₂]⟩
      exact Module.finrank_eq_zero_of_subsingleton ℂ
        ((alphaPlus B M₁).obj (e k).repr ⟶ F₀.comp R)
  obtain ⟨eA⟩ := (nonempty_iso_iff_simpleMultiplicities_eq A (𝟙_ B)).mpr hmultA
  have hSimple_id₁ : Simple (LeftLinearFunctor.id B M₁) := by
    have _ : Simple ((alphaPlus B M₁).obj (𝟙_ B)) :=
      CategoryTheory.simple_obj (alphaPlus B M₁) (𝟙_ B)
    exact Simple.of_iso (Functor.Monoidal.εIso (alphaPlus B M₁))
  let _ : Simple (LeftLinearFunctor.id B M₁) := hSimple_id₁
  have hSimple_FR : Simple (F₀.comp R) :=
    Simple.of_iso (isoA.symm ≪≫ (alphaPlus B M₁).mapIso eA ≪≫
      (Functor.Monoidal.εIso (alphaPlus B M₁)).symm)
  let _ : Simple (F₀.comp R) := hSimple_FR
  have hη_iso : IsIso ηAdj := isIso_of_hom_simple hη_ne
  -- Step 4: Transport `R.comp F₀` across `alphaPlus B M₂` to prove `IsIso εAdj`.
  let A' : B := (alphaPlus B M₂).objPreimage (R.comp F₀)
  let isoA' : (alphaPlus B M₂).obj A' ≅ R.comp F₀ := (alphaPlus B M₂).objObjPreimageIso (R.comp F₀)
  let isoRF_sq : (R.comp F₀).comp (R.comp F₀) ≅ R.comp F₀ :=
    LeftLinearFunctor.assocComp R F₀ (R.comp F₀) ≪≫
      LeftLinearFunctor.isoWhiskerLeftComp R (LeftLinearFunctor.assocComp F₀ R F₀).symm ≪≫
      LeftLinearFunctor.isoWhiskerLeftComp R
        (LeftLinearFunctor.isoWhiskerRightComp (asIso ηAdj).symm F₀) ≪≫
      LeftLinearFunctor.isoWhiskerLeftComp R (LeftLinearFunctor.leftUnitorComp F₀)
  let isoAA' : (alphaPlus B M₂).obj (A' ⊗ A') ≅ (alphaPlus B M₂).obj A' :=
    (Functor.Monoidal.μIso (alphaPlus B M₂) A' A').symm ≪≫
      LeftLinearFunctor.isoWhiskerRightComp isoA' ((alphaPlus B M₂).obj A') ≪≫
      LeftLinearFunctor.isoWhiskerLeftComp (R.comp F₀) isoA' ≪≫
      isoRF_sq ≪≫ isoA'.symm
  let eAA' : A' ⊗ A' ≅ A' := (alphaPlus B M₂).preimageIso isoAA'
  have hdim_sq : realQuantumDim h A' * realQuantumDim h A' = realQuantumDim h A' := by
    rw [← realQuantumDim_tensor h A' A', realQuantumDim_congr h eAA']
  have hHom_A'_unit : ∃ f : A' ⟶ 𝟙_ B, f ≠ 0 := by
    let g : (alphaPlus B M₂).obj A' ⟶ (alphaPlus B M₂).obj (𝟙_ B) :=
      isoA'.hom ≫ εAdj ≫ (Functor.Monoidal.εIso (alphaPlus B M₂)).hom
    refine ⟨(alphaPlus B M₂).preimage g, fun h0 ↦ hε_ne ?_⟩
    have hg0 : g = 0 := by
      rw [← (alphaPlus B M₂).map_preimage g, h0, Functor.map_zero]
    rw [← cancel_epi isoA'.hom, ← cancel_mono (Functor.Monoidal.εIso (alphaPlus B M₂)).hom,
      comp_zero, zero_comp, assoc]
    exact hg0
  have hmult_unit_pos : 1 ≤ simpleMultiplicities A' (e M.unit) := by
    obtain ⟨f, hf⟩ := hHom_A'_unit
    have hpos : 0 < finrank ℂ (A' ⟶ 𝟙_ B) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩
    rw [finrank_homTo_simple_eq_simpleMultiplicities ℂ A' (𝟙_ B), ← h.map_unit] at hpos
    exact hpos
  have hdim_ge_one : 1 ≤ realQuantumDim h A' := by
    change 1 ≤ ∑ i : I, (simpleMultiplicities A' (e i) : ℝ) * M.qdim i
    have hterm : (1 : ℝ) ≤ (simpleMultiplicities A' (e M.unit) : ℝ) * M.qdim M.unit := by
      rw [M.qdim_unit, mul_one]; exact_mod_cast hmult_unit_pos
    exact hterm.trans (Finset.single_le_sum
      (f := fun i ↦ (simpleMultiplicities A' (e i) : ℝ) * M.qdim i)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos i).le) (Finset.mem_univ M.unit))
  have hdim_eq_one : realQuantumDim h A' = 1 := by nlinarith
  have hmultA' : simpleMultiplicities A' = simpleMultiplicities (𝟙_ B) := by
    classical
    have hsplit : (simpleMultiplicities A' (e M.unit) : ℝ) +
        ∑ i ∈ Finset.univ.erase M.unit, (simpleMultiplicities A' (e i) : ℝ) * M.qdim i = 1 := by
      have hs := Finset.add_sum_erase (s := (Finset.univ : Finset I))
        (f := fun i ↦ (simpleMultiplicities A' (e i) : ℝ) * M.qdim i) (Finset.mem_univ M.unit)
      rw [M.qdim_unit, mul_one] at hs
      exact hs.trans hdim_eq_one
    have hrest_nonneg : 0 ≤
        ∑ i ∈ Finset.univ.erase M.unit, (simpleMultiplicities A' (e i) : ℝ) * M.qdim i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos i).le
    have hunit_le : (simpleMultiplicities A' (e M.unit) : ℝ) ≤ 1 := by linarith
    have hunit_eq : simpleMultiplicities A' (e M.unit) = 1 :=
      le_antisymm (by exact_mod_cast hunit_le) hmult_unit_pos
    have hrest_zero :
        ∑ i ∈ Finset.univ.erase M.unit, (simpleMultiplicities A' (e i) : ℝ) * M.qdim i = 0 := by
      rw [hunit_eq, Nat.cast_one] at hsplit; linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos i).le)] at hrest_zero
    ext S
    let k : I := e.symm S
    have hSk : S = e k := (e.apply_symm_apply S).symm
    rw [hSk, simpleMultiplicities_simple (𝟙_ B), Finsupp.single_apply]
    by_cases hku : k = M.unit
    · rw [hku, hunit_eq, h.map_unit]; simp
    · have hne : SimpleClasses.classOf (𝟙_ B) ≠ e k := by
        rw [← h.map_unit]; exact fun heq ↦ hku (e.injective heq).symm
      simp only [hne, ↓reduceIte]
      have hk0 := hrest_zero k (Finset.mem_erase.mpr ⟨hku, Finset.mem_univ k⟩)
      exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right (M.qdim_ne_zero k))
  obtain ⟨eA'⟩ := (nonempty_iso_iff_simpleMultiplicities_eq A' (𝟙_ B)).mpr hmultA'
  have hSimple_id₂ : Simple (LeftLinearFunctor.id B M₂) := by
    have _ : Simple ((alphaPlus B M₂).obj (𝟙_ B)) :=
      CategoryTheory.simple_obj (alphaPlus B M₂) (𝟙_ B)
    exact Simple.of_iso (Functor.Monoidal.εIso (alphaPlus B M₂))
  let _ : Simple (LeftLinearFunctor.id B M₂) := hSimple_id₂
  have hSimple_RF : Simple (R.comp F₀) :=
    Simple.of_iso (isoA'.symm ≪≫ (alphaPlus B M₂).mapIso eA' ≪≫
      (Functor.Monoidal.εIso (alphaPlus B M₂)).symm)
  let _ : Simple (R.comp F₀) := hSimple_RF
  have hε_iso : IsIso εAdj := isIso_of_hom_simple hε_ne
  -- Step 5: Promote `IsIso ηAdj` and `IsIso εAdj` to `F₀.toFunctor.IsEquivalence`.
  have hunit_iso : IsIso adj.unit := by
    have happ (m₁ : M₁) : IsIso (adj.unit.app m₁) := by
      rw [← leftLinearRightAdjointUnit_hom hb₁ hb₂ F₀]
      exact ⟨⟨(inv ηAdj).hom.app m₁,
        congrArg (fun k ↦ k.hom.app m₁) (IsIso.hom_inv_id ηAdj),
        congrArg (fun k ↦ k.hom.app m₁) (IsIso.inv_hom_id ηAdj)⟩⟩
    exact NatIso.isIso_of_isIso_app adj.unit
  have hcounit_iso : IsIso adj.counit := by
    have happ (m₂ : M₂) : IsIso (adj.counit.app m₂) := by
      rw [← leftLinearRightAdjointCounit_hom hb₁ hb₂ F₀]
      exact ⟨⟨(inv εAdj).hom.app m₂,
        congrArg (fun k ↦ k.hom.app m₂) (IsIso.hom_inv_id εAdj),
        congrArg (fun k ↦ k.hom.app m₂) (IsIso.inv_hom_id εAdj)⟩⟩
    exact NatIso.isIso_of_isIso_app adj.counit
  exact adj.toEquivalence.isEquivalence_functor

omit [Finite (SimpleClasses M₂)] in
/-- **Picard Injectivity (ENO 2010, Theorem 5.2, uniqueness half)**: any two $\alpha$-invertible
$\mathbb{C}$-linear finite semisimple left `B`-module categories representing the same additive
$\mathbb{C}$-linear braided autoequivalence `σ` are $\mathbb{C}$-linearly left `B`-module
equivalent. -/
theorem picard_injectivity (hB : HasModularRealization M B)
    (σ : BraidedAutoequiv B)
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (h₁ : IsAlphaInvertibleModule B M₁) (h₂ : IsAlphaInvertibleModule B M₂)
    (hr₁ : RepresentsBraidedAutoequiv B M₁ σ) (hr₂ : RepresentsBraidedAutoequiv B M₂ σ) :
    IsLinearLeftModuleEquiv ℂ B M₁ M₂ := by
  let _ := h₁
  let _ := h₂
  obtain ⟨e, h⟩ := hB
  obtain ⟨e₁, he₁⟩ := hr₁
  obtain ⟨e₂, he₂⟩ := hr₂
  let _ := he₁
  let _ := he₂
  obtain ⟨F₀, hF₀, hy₀⟩ := exists_simple_verlindeIndex_unit hb₁ hb₂ h e₁ e₂
  exact ⟨F₀, leftLinearFunctor_additive hb₁ hb₂ F₀, leftLinearFunctor_linear hb₁ hb₂ F₀,
    isEquivalence_of_simple_verlindeIndex_unit hb₁ hb₂ h e₁ e₂ F₀ hF₀ hy₀⟩

end PicardInjectivityCore

end CategoryTheory
