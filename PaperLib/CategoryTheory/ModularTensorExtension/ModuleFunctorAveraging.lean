module

public import PaperLib.CategoryTheory.ModularTensorExtension.PivotalMates
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Pivotal Averaging for Module Functors

Constructs the Maschke-type averaging functor `LeftLinearFunctor.avgFunctor` on additive
`ℂ`-linear functors `H : M₁ ⥤ M₂` between left `B`-module categories over a `ℂ`-linear pivotal
fusion category `B`:

* `LeftLinearFunctor.avgFunctor`, `LeftLinearFunctor.avgFunctorObjIso`, and
  `LeftLinearFunctor.avgMap`: sends `H` to the strong left `B`-module functor
  `m ↦ ⨁ S, rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m)`.
* `LeftLinearFunctor.avgUnit` and `LeftLinearFunctor.avgRetract`: canonical Maschke splitting
  `avgUnit ≫ avgRetract = 𝟙 F` weighted by `(globalDim B)⁻¹ * rightDim S`.
* `LeftLinearFunctor.avgCounit` and `LeftLinearFunctor.avgFunctorHomEquiv`: proves that
  `avgFunctor` is right adjoint to the forgetful functor `LeftLinearFunctor B M₁ M₂ ⥤ (M₁ ⥤ M₂)`,
  yielding a `ℂ`-linear equivalence `(F ⟶ avgFunctor H) ≃ₗ[ℂ] (F.toFunctor ⟶ H)`.
-/

public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory MonoidalLeftAction Module TauCeti HasRightDual
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Averaging

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RigidCategory B] [PivotalCategory B]
variable {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁] [MonoidalLeftAction B M₁]
variable {M₂ : Type u₃} [Category.{v₃} M₂] [Abelian M₂] [Linear ℂ M₂] [MonoidalLeftAction B M₂]

/-- Bilinear building block for the left `B`-lineator on the averaged functor `avgFunctor H`. -/
private def avgTerm (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] (m : M₁) {S T W W' : B} :
    (T ⊗ W ⟶ S) →ₗ[ℂ] (S ⟶ T ⊗ W') →ₗ[ℂ]
      (W ⊙ₗ (rightDual S ⊙ₗ H.obj (S ⊙ₗ m)) ⟶ rightDual T ⊙ₗ H.obj (T ⊙ₗ (W' ⊙ₗ m))) :=
  LinearMap.mk₂ ℂ
    (fun g f ↦ (αₗ W (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫
      (pivAvgMate W g ⊵ₗ H.obj (S ⊙ₗ m)) ≫
      (rightDual T ⊴ₗ H.map (f ⊵ₗ m ≫ (αₗ T W' m).hom)))
    (fun g₁ g₂ f ↦ by
      simp only [map_add, actionHomLeft_add hb₂, Preadditive.add_comp, Preadditive.comp_add])
    (fun c g f ↦ by
      simp only [map_smul, actionHomLeft_smul hb₂, Linear.smul_comp, Linear.comp_smul])
    (fun g f₁ f₂ ↦ by
      simp only [actionHomLeft_add hb₁, Preadditive.add_comp, H.map_add,
        actionHomRight_add hb₂, Preadditive.comp_add])
    (fun c g f ↦ by
      simp only [actionHomLeft_smul hb₁, Linear.smul_comp, H.map_smul,
        actionHomRight_smul hb₂, Linear.comp_smul])

private lemma avgTerm_apply (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] (m : M₁) {S T W W' : B}
    (g : T ⊗ W ⟶ S) (f : S ⟶ T ⊗ W') :
    avgTerm hb₁ hb₂ H m g f =
      (αₗ W (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫ (pivAvgMate W g ⊵ₗ H.obj (S ⊙ₗ m)) ≫
        (rightDual T ⊴ₗ H.map (f ⊵ₗ m ≫ (αₗ T W' m).hom)) := rfl

private lemma avgTerm_naturality_left (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (m : M₁) {S T W W₁ W' : B} (u : W ⟶ W₁) (g : T ⊗ W₁ ⟶ S) (f : S ⟶ T ⊗ W') :
    u ⊵ₗ (rightDual S ⊙ₗ H.obj (S ⊙ₗ m)) ≫ avgTerm hb₁ hb₂ H m g f =
      avgTerm hb₁ hb₂ H m (T ◁ u ≫ g) f := by
  rw [avgTerm_apply, avgTerm_apply, actionHomLeft_action, assoc, assoc, Iso.hom_inv_id_assoc,
    ← comp_actionHomLeft_assoc, whiskerRight_comp_pivAvgMate]

private lemma avgTerm_naturality_left' (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (m : M₁) {S T W W' W'' : B} (g : T ⊗ W ⟶ S) (f : S ⟶ T ⊗ W') (u : W' ⟶ W'') :
    avgTerm hb₁ hb₂ H m g f ≫ (rightDual T ⊴ₗ H.map (T ⊴ₗ (u ⊵ₗ m))) =
      avgTerm hb₁ hb₂ H m g (f ≫ T ◁ u) := by
  rw [avgTerm_apply, avgTerm_apply, assoc, assoc, ← actionHomRight_comp, ← H.map_comp, assoc]
  congr 3
  rw [comp_actionHomLeft_assoc, whiskerLeft_actionHomLeft, assoc, assoc, Iso.inv_hom_id, comp_id]

private lemma avgTerm_naturality_right (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    {m₁ m₂ : M₁} (h : m₁ ⟶ m₂) {S T W W' : B} (g : T ⊗ W ⟶ S) (f : S ⟶ T ⊗ W') :
    (W ⊴ₗ (rightDual S ⊴ₗ H.map (S ⊴ₗ h))) ≫ avgTerm hb₁ hb₂ H m₂ g f =
      avgTerm hb₁ hb₂ H m₁ g f ≫ (rightDual T ⊴ₗ H.map (T ⊴ₗ (W' ⊴ₗ h))) := by
  rw [avgTerm_apply, avgTerm_apply]
  have h1 : (W ⊴ₗ (rightDual S ⊴ₗ H.map (S ⊴ₗ h))) ≫ (αₗ W (rightDual S) (H.obj (S ⊙ₗ m₂))).inv =
      (αₗ W (rightDual S) (H.obj (S ⊙ₗ m₁))).inv ≫ ((W ⊗ rightDual S) ⊴ₗ H.map (S ⊴ₗ h)) := by
    rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
  rw [← assoc, h1, assoc, action_exchange_assoc, assoc, assoc, ← actionHomRight_comp,
    ← actionHomRight_comp, ← H.map_comp, ← H.map_comp]
  congr 3
  rw [action_exchange_assoc, tensor_actionHomRight, assoc, assoc, Iso.inv_hom_id, comp_id, assoc]

private lemma avgTerm_naturality_functor (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) {H H' : M₁ ⥤ M₂} [H.Additive] [Functor.Linear ℂ H]
    [H'.Additive] [Functor.Linear ℂ H'] (α : H ⟶ H') (m : M₁)
    {S T W W' : B} (g : T ⊗ W ⟶ S) (f : S ⟶ T ⊗ W') :
    (W ⊴ₗ (rightDual S ⊴ₗ α.app (S ⊙ₗ m))) ≫ avgTerm hb₁ hb₂ H' m g f =
      avgTerm hb₁ hb₂ H m g f ≫ (rightDual T ⊴ₗ α.app (T ⊙ₗ (W' ⊙ₗ m))) := by
  rw [avgTerm_apply, avgTerm_apply]
  have h1 : (W ⊴ₗ (rightDual S ⊴ₗ α.app (S ⊙ₗ m))) ≫ (αₗ W (rightDual S) (H'.obj (S ⊙ₗ m))).inv =
      (αₗ W (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫ ((W ⊗ rightDual S) ⊴ₗ α.app (S ⊙ₗ m)) := by
    rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
  rw [← assoc, h1, assoc, action_exchange_assoc, assoc, assoc, ← actionHomRight_comp,
    ← actionHomRight_comp, α.naturality]

private lemma avgTerm_tensor (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (m : M₁) {W₁ W₂ S T R : B} (g₁ : R ⊗ W₁ ⟶ T) (f₁ : T ⟶ R ⊗ W₁)
    (g₂ : T ⊗ W₂ ⟶ S) (f₂ : S ⟶ T ⊗ W₂) :
    avgTerm hb₁ hb₂ H m ((α_ R W₁ W₂).inv ≫ g₁ ▷ W₂ ≫ g₂)
      (f₂ ≫ f₁ ▷ W₂ ≫ (α_ R W₁ W₂).hom) ≫ (rightDual R ⊴ₗ H.map (R ⊴ₗ (αₗ W₁ W₂ m).hom)) =
    (αₗ W₁ W₂ (rightDual S ⊙ₗ H.obj (S ⊙ₗ m))).hom ≫
      (W₁ ⊴ₗ avgTerm hb₁ hb₂ H m g₂ f₂) ≫ avgTerm hb₁ hb₂ H (W₂ ⊙ₗ m) g₁ f₁ := by
  rw [avgTerm_apply, avgTerm_apply, avgTerm_apply, pivAvgMate_tensor]
  have hH : (f₂ ≫ f₁ ▷ W₂ ≫ (α_ R W₁ W₂).hom) ⊵ₗ m ≫ (αₗ R (W₁ ⊗ W₂) m).hom ≫
      (R ⊴ₗ (αₗ W₁ W₂ m).hom) =
      (f₂ ⊵ₗ m ≫ (αₗ T W₂ m).hom) ≫ (f₁ ⊵ₗ (W₂ ⊙ₗ m) ≫ (αₗ R W₁ (W₂ ⊙ₗ m)).hom) := by
    simp only [comp_actionHomLeft, assoc, associator_actionHom]
    rw [whiskerRight_actionHomLeft, assoc, assoc, Iso.inv_hom_id_assoc]
  have hB : (αₗ (W₁ ⊗ W₂) (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫
      (((α_ W₁ W₂ (rightDual S)).hom ≫ W₁ ◁ pivAvgMate W₂ g₂ ≫ pivAvgMate W₁ g₁) ⊵ₗ
        H.obj (S ⊙ₗ m)) =
      (αₗ W₁ W₂ (rightDual S ⊙ₗ H.obj (S ⊙ₗ m))).hom ≫
      (W₁ ⊴ₗ ((αₗ W₂ (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫
        (pivAvgMate W₂ g₂ ⊵ₗ H.obj (S ⊙ₗ m)))) ≫
      (αₗ W₁ (rightDual T) (H.obj (S ⊙ₗ m))).inv ≫ (pivAvgMate W₁ g₁ ⊵ₗ H.obj (S ⊙ₗ m)) := by
    have hpent : (αₗ (W₁ ⊗ W₂) (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫
        ((α_ W₁ W₂ (rightDual S)).hom ⊵ₗ H.obj (S ⊙ₗ m)) =
        (αₗ W₁ W₂ (rightDual S ⊙ₗ H.obj (S ⊙ₗ m))).hom ≫
        (W₁ ⊴ₗ (αₗ W₂ (rightDual S) (H.obj (S ⊙ₗ m))).inv) ≫
        (αₗ W₁ (W₂ ⊗ rightDual S) (H.obj (S ⊙ₗ m))).inv := by
      rw [← cancel_epi (αₗ (W₁ ⊗ W₂) (rightDual S) (H.obj (S ⊙ₗ m))).hom, Iso.hom_inv_id_assoc,
        ← cancel_mono (αₗ W₁ (W₂ ⊗ rightDual S) (H.obj (S ⊙ₗ m))).hom, assoc, assoc, assoc,
        Iso.inv_hom_id, comp_id,
        ← cancel_mono (W₁ ⊴ₗ (αₗ W₂ (rightDual S) (H.obj (S ⊙ₗ m))).hom)]
      simp only [assoc, associator_actionHom, ← actionHomRight_comp, Iso.inv_hom_id,
        actionHomRight_id, comp_id]
    simp only [comp_actionHomLeft, ← assoc]
    rw [hpent]
    simp only [assoc, whiskerLeft_actionHomLeft, actionHomRight_comp, Iso.inv_hom_id_assoc]
  have hslide : (W₁ ⊴ₗ (rightDual T ⊴ₗ H.map (f₂ ⊵ₗ m ≫ (αₗ T W₂ m).hom))) ≫
      (αₗ W₁ (rightDual T) (H.obj (T ⊙ₗ (W₂ ⊙ₗ m)))).inv ≫
      (pivAvgMate W₁ g₁ ⊵ₗ H.obj (T ⊙ₗ (W₂ ⊙ₗ m))) =
      (αₗ W₁ (rightDual T) (H.obj (S ⊙ₗ m))).inv ≫ (pivAvgMate W₁ g₁ ⊵ₗ H.obj (S ⊙ₗ m)) ≫
      (rightDual R ⊴ₗ H.map (f₂ ⊵ₗ m ≫ (αₗ T W₂ m).hom)) := by
    have h1 : (W₁ ⊴ₗ (rightDual T ⊴ₗ H.map (f₂ ⊵ₗ m ≫ (αₗ T W₂ m).hom))) ≫
        (αₗ W₁ (rightDual T) (H.obj (T ⊙ₗ (W₂ ⊙ₗ m)))).inv =
        (αₗ W₁ (rightDual T) (H.obj (S ⊙ₗ m))).inv ≫
        ((W₁ ⊗ rightDual T) ⊴ₗ H.map (f₂ ⊵ₗ m ≫ (αₗ T W₂ m).hom)) := by
      rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
    rw [← assoc, h1, assoc, action_exchange]
  calc
    _ = ((αₗ (W₁ ⊗ W₂) (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫
          (((α_ W₁ W₂ (rightDual S)).hom ≫ W₁ ◁ pivAvgMate W₂ g₂ ≫ pivAvgMate W₁ g₁) ⊵ₗ
            H.obj (S ⊙ₗ m))) ≫
          (rightDual R ⊴ₗ H.map ((f₂ ≫ f₁ ▷ W₂ ≫ (α_ R W₁ W₂).hom) ⊵ₗ m ≫
            (αₗ R (W₁ ⊗ W₂) m).hom ≫ (R ⊴ₗ (αₗ W₁ W₂ m).hom))) := by
      simp only [assoc, ← actionHomRight_comp, ← H.map_comp]
    _ = (αₗ W₁ W₂ (rightDual S ⊙ₗ H.obj (S ⊙ₗ m))).hom ≫
          (W₁ ⊴ₗ ((αₗ W₂ (rightDual S) (H.obj (S ⊙ₗ m))).inv ≫
            (pivAvgMate W₂ g₂ ⊵ₗ H.obj (S ⊙ₗ m)))) ≫
          ((αₗ W₁ (rightDual T) (H.obj (S ⊙ₗ m))).inv ≫ (pivAvgMate W₁ g₁ ⊵ₗ H.obj (S ⊙ₗ m)) ≫
            (rightDual R ⊴ₗ H.map (f₂ ⊵ₗ m ≫ (αₗ T W₂ m).hom))) ≫
          (rightDual R ⊴ₗ H.map (f₁ ⊵ₗ (W₂ ⊙ₗ m) ≫ (αₗ R W₁ (W₂ ⊙ₗ m)).hom)) := by
      simp only [hB, hH, H.map_comp, actionHomRight_comp, assoc]
    _ = _ := by rw [← hslide]; simp only [actionHomRight_comp, assoc]

private lemma avgTerm_tensorUnit (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (m : M₁) (S : B) :
    avgTerm hb₁ hb₂ H m (ρ_ S).hom (ρ_ S).inv ≫ (rightDual S ⊴ₗ H.map (S ⊴ₗ (λₗ m).hom)) =
      (λₗ (rightDual S ⊙ₗ H.obj (S ⊙ₗ m))).hom := by
  rw [avgTerm_apply, pivAvgMate_tensorUnit, assoc, assoc, ← actionHomRight_comp, ← H.map_comp,
    assoc, ← rightUnitor_actionHom, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft,
    H.map_id, actionHomRight_id, comp_id, leftUnitor_actionHom, Iso.inv_hom_id_assoc]

variable [IsFiniteSemisimpleCategory B]
  [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]

/-- The `(S, T)` component of the left `B`-lineator of the averaged functor `avgFunctor H`. -/
private def avgμComponent (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] (W : B) (m : M₁) (S T : SimpleClasses B) :
    W ⊙ₗ (rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m)) ⟶
      rightDual T.repr ⊙ₗ H.obj (T.repr ⊙ₗ (W ⊙ₗ m)) :=
  ∑ i, avgTerm hb₁ hb₂ H m ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i)
    (finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i)

private lemma avgμComponent_eq (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (W : B) (m : M₁) (S T : SimpleClasses B) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (S.repr ⟶ T.repr ⊗ W)) :
    avgμComponent hb₁ hb₂ H W m S T = ∑ i, avgTerm hb₁ hb₂ H m (b.homDual i) (b i) :=
  Basis.sum_homDual_eq _ _ _

private lemma avgμComponent_naturality_left (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    {W W' : B} (u : W ⟶ W') (m : M₁) (S T : SimpleClasses B) :
    u ⊵ₗ (rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m)) ≫ avgμComponent hb₁ hb₂ H W' m S T =
      avgμComponent hb₁ hb₂ H W m S T ≫ (rightDual T.repr ⊴ₗ H.map (T.repr ⊴ₗ (u ⊵ₗ m))) := by
  simp only [avgμComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    avgTerm_naturality_left, avgTerm_naturality_left']
  exact (Basis.sum_homDual_comp _ _ (T.repr ◁ u) (avgTerm hb₁ hb₂ H m)).symm

private lemma avgμComponent_naturality_right (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (W : B) {m₁ m₂ : M₁} (h : m₁ ⟶ m₂) (S T : SimpleClasses B) :
    (W ⊴ₗ (rightDual S.repr ⊴ₗ H.map (S.repr ⊴ₗ h))) ≫ avgμComponent hb₁ hb₂ H W m₂ S T =
      avgμComponent hb₁ hb₂ H W m₁ S T ≫ (rightDual T.repr ⊴ₗ H.map (T.repr ⊴ₗ (W ⊴ₗ h))) := by
  simp only [avgμComponent, Preadditive.comp_sum, Preadditive.sum_comp, avgTerm_naturality_right]

private lemma avgμComponent_naturality_functor (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) {H H' : M₁ ⥤ M₂} [H.Additive] [Functor.Linear ℂ H]
    [H'.Additive] [Functor.Linear ℂ H'] (α : H ⟶ H') (W : B) (m : M₁)
    (S T : SimpleClasses B) :
    (W ⊴ₗ (rightDual S.repr ⊴ₗ α.app (S.repr ⊙ₗ m))) ≫ avgμComponent hb₁ hb₂ H' W m S T =
      avgμComponent hb₁ hb₂ H W m S T ≫ (rightDual T.repr ⊴ₗ α.app (T.repr ⊙ₗ (W ⊙ₗ m))) := by
  simp only [avgμComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    avgTerm_naturality_functor]

private lemma avgμComponent_tensorUnit_self (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (m : M₁) (S : SimpleClasses B) :
    avgμComponent hb₁ hb₂ H (𝟙_ B) m S S ≫ (rightDual S.repr ⊴ₗ H.map (S.repr ⊴ₗ (λₗ m).hom)) =
      (λₗ (rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m))).hom := by
  have hv : (ρ_ S.repr).inv ≠ 0 := fun h ↦
    CategoryTheory.id_ne_zero S.repr (by simpa [h] using (ρ_ S.repr).inv_hom_id.symm)
  let b : Basis (Fin 1) ℂ (S.repr ⟶ S.repr ⊗ 𝟙_ B) :=
    Basis.mk (v := fun _ ↦ (ρ_ S.repr).inv) (linearIndependent_unique_iff.2 hv) <| by
      rintro f -
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ (ρ_ S.repr).hom)
      rw [Set.range_const, Submodule.mem_span_singleton]
      exact ⟨c, by simpa using hc =≫ (ρ_ S.repr).inv⟩
  have hd : b.homDual 0 = (ρ_ S.repr).hom :=
    ((b.eq_homDual_iff _ 0).2 fun i ↦ by simp [b, Fin.fin_one_eq_zero i]).symm
  rw [avgμComponent_eq hb₁ hb₂ H _ m S S b, Fin.sum_univ_one, hd, Basis.mk_apply,
    avgTerm_tensorUnit]

private lemma avgμComponent_tensorUnit_of_ne (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H]
    (m : M₁) {S T : SimpleClasses B} (h : S ≠ T) :
    avgμComponent hb₁ hb₂ H (𝟙_ B) m S T = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := B) h
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Category.comp_id (finBasis ℂ _ i), ← (ρ_ T.repr).hom_inv_id, ← assoc,
    Subsingleton.elim (_ ≫ (ρ_ T.repr).hom) 0, zero_comp, map_zero]

variable [Finite (SimpleClasses B)]

private lemma avgμComponent_tensor
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] (W₁ W₂ : B) (m : M₁)
    (S R : SimpleClasses B) :
    let _ := Fintype.ofFinite (SimpleClasses B)
    avgμComponent hb₁ hb₂ H (W₁ ⊗ W₂) m S R ≫
        (rightDual R.repr ⊴ₗ H.map (R.repr ⊴ₗ (αₗ W₁ W₂ m).hom)) =
      ∑ T : SimpleClasses B, (αₗ W₁ W₂ (rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m))).hom ≫
        (W₁ ⊴ₗ avgμComponent hb₁ hb₂ H W₂ m S T) ≫
        avgμComponent hb₁ hb₂ H W₁ (W₂ ⊙ₗ m) T R := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  set c' := finBasis ℂ (S.repr ⟶ (R.repr ⊗ W₁) ⊗ W₂)
  let post : (rightDual R.repr ⊙ₗ H.obj (R.repr ⊙ₗ ((W₁ ⊗ W₂) ⊙ₗ m)) ⟶
      rightDual R.repr ⊙ₗ H.obj (R.repr ⊙ₗ (W₁ ⊙ₗ (W₂ ⊙ₗ m)))) :=
    rightDual R.repr ⊴ₗ H.map (R.repr ⊴ₗ (αₗ W₁ W₂ m).hom)
  let β : (R.repr ⊗ (W₁ ⊗ W₂) ⟶ S.repr) →ₗ[ℂ] (S.repr ⟶ R.repr ⊗ (W₁ ⊗ W₂)) →ₗ[ℂ]
      ((W₁ ⊗ W₂) ⊙ₗ (rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m)) ⟶
        rightDual R.repr ⊙ₗ H.obj (R.repr ⊙ₗ (W₁ ⊙ₗ (W₂ ⊙ₗ m)))) :=
    LinearMap.mk₂ ℂ (fun g f ↦ avgTerm hb₁ hb₂ H m g f ≫ post)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have h1 : avgμComponent hb₁ hb₂ H (W₁ ⊗ W₂) m S R ≫ post =
      ∑ j, β ((α_ R.repr W₁ W₂).inv ≫ c'.homDual j) (c' j ≫ (α_ R.repr W₁ W₂).hom) := by
    have hcomp := Basis.sum_homDual_comp (finBasis ℂ (S.repr ⟶ R.repr ⊗ (W₁ ⊗ W₂))) c'
      (α_ R.repr W₁ W₂).inv (β.compl₂ (Linear.rightComp ℂ S.repr (α_ R.repr W₁ W₂).hom))
    simpa [avgμComponent, Preadditive.sum_comp, β] using hcomp
  have h2 := sum_homDual_eq_sum_map_homDual (tensorRight W₂) (R.repr ⊗ W₁) S.repr c'
    (fun T ↦ finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁))
    (fun T ↦ finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂))
    ((β.comp (Linear.leftComp ℂ S.repr (α_ R.repr W₁ W₂).inv)).compl₂
      (Linear.rightComp ℂ S.repr (α_ R.repr W₁ W₂).hom))
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Linear.leftComp_apply,
    Linear.rightComp_apply] at h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hterm (x) (j) :
      β ((α_ R.repr W₁ W₂).inv ≫
          ((tensorRight W₂).map ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)).homDual x) ≫
            (finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)).homDual j))
        (((finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)) j ≫
          (tensorRight W₂).map ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)) x)) ≫
          (α_ R.repr W₁ W₂).hom) =
      (αₗ W₁ W₂ (rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m))).hom ≫
        (W₁ ⊴ₗ avgTerm hb₁ hb₂ H m ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)).homDual j)
          ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)) j)) ≫
        avgTerm hb₁ hb₂ H (W₂ ⊙ₗ m) ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)).homDual x)
          ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)) x) := by
    change avgTerm hb₁ hb₂ H m
      ((α_ R.repr W₁ W₂).inv ≫
        ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)).homDual x) ▷ W₂ ≫
        (finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)).homDual j)
      (((finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)) j ≫
        ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)) x) ▷ W₂) ≫ (α_ R.repr W₁ W₂).hom) ≫ post = _
    simpa only [assoc, post] using avgTerm_tensor hb₁ hb₂ H m
      ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)).homDual x) ((finBasis ℂ (T.repr ⟶ R.repr ⊗ W₁)) x)
      ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)).homDual j) ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W₂)) j)
  simp_rw [hterm]
  simp only [avgμComponent, actionHomRight_sum hb₂, Preadditive.comp_sum, Preadditive.sum_comp]

private abbrev avgSummand (H : M₁ ⥤ M₂) (m : M₁) (S : SimpleClasses B) : M₂ :=
  rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m)

private abbrev avgObj (H : M₁ ⥤ M₂) (m : M₁) : M₂ :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ⨁ fun S : SimpleClasses B ↦ avgSummand (B := B) H m S

private def avgμHom (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] (W : B) (m : M₁) :
    W ⊙ₗ avgObj (B := B) H m ⟶ avgObj (B := B) H (W ⊙ₗ m) :=
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ∑ S : SimpleClasses B, ∑ T : SimpleClasses B,
    (W ⊴ₗ biproduct.π (avgSummand (B := B) H m) S) ≫ avgμComponent hb₁ hb₂ H W m S T ≫
      biproduct.ι (avgSummand (B := B) H (W ⊙ₗ m)) T

@[reassoc]
private lemma ι_avgμHom_π (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] (W : B) (m : M₁) (S T : SimpleClasses B) :
    let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
    (W ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫ avgμHom hb₁ hb₂ H W m ≫
      biproduct.π (avgSummand (B := B) H (W ⊙ₗ m)) T = avgμComponent hb₁ hb₂ H W m S T := by
  classical
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  simp only [avgμHom, Preadditive.comp_sum, Preadditive.sum_comp, assoc]
  rw [Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single T]
    · rw [← actionHomRight_comp_assoc, biproduct.ι_π_self, actionHomRight_id, id_comp,
        biproduct.ι_π_self, comp_id]
    · intro T' _ hT'; simp [biproduct.ι_π_ne _ hT']
    · simp
  · intro S' _ hS'
    refine Finset.sum_eq_zero fun T' _ ↦ ?_
    rw [← actionHomRight_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hS'), actionHomRight_zero hb₂,
      zero_comp]
  · simp

omit [IsFiniteSemisimpleCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  [PivotalCategory B] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]
  [Abelian M₁] [Linear ℂ M₁] in
private lemma avgObj_hom_ext (hb₂ : IsBilinearLeftAction ℂ B M₂) {H H' : M₁ ⥤ M₂}
    {W : B} {m m' : M₁} {f g : W ⊙ₗ avgObj (B := B) H m ⟶ avgObj (B := B) H' m'}
    (h : ∀ S T : SimpleClasses B,
      let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
      (W ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫ f ≫
        biproduct.π (avgSummand (B := B) H' m') T =
      (W ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫ g ≫
        biproduct.π (avgSummand (B := B) H' m') T) :
    f = g := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  refine biproduct.hom_ext _ _ fun T ↦ ?_
  have key (φ : W ⊙ₗ avgObj (B := B) H m ⟶ avgSummand (B := B) H' m' T) :
      φ = ∑ S : SimpleClasses B,
        (W ⊴ₗ biproduct.π (avgSummand (B := B) H m) S) ≫
          ((W ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫ φ) := by
    calc
      φ = (W ⊴ₗ (∑ S : SimpleClasses B,
            biproduct.π (avgSummand (B := B) H m) S ≫
              biproduct.ι (avgSummand (B := B) H m) S)) ≫ φ := by
        rw [biproduct.total, actionHomRight_id, id_comp]
      _ = _ := by
        simp only [actionHomRight_sum hb₂, Preadditive.sum_comp, actionHomRight_comp, assoc]
  rw [key (f ≫ biproduct.π _ T), key (g ≫ biproduct.π _ T)]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [h S T]

/-- The averaged functor `M₁ ⥤ M₂` underlying `LeftLinearFunctor.avgFunctor H`. -/
private def avgRawFunctor (H : M₁ ⥤ M₂) : M₁ ⥤ M₂ :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  { obj := avgObj (B := B) H
    map := fun h ↦ biproduct.map fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ H.map (S.repr ⊴ₗ h)
    map_id := fun m ↦ biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ by simp
    map_comp := fun f g ↦ biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ by simp }

private abbrev avgLaxLeftLinear (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] :
    (avgRawFunctor (B := B) H).LaxLeftLinear B where
  μₗ W m := avgμHom hb₁ hb₂ H W m
  μₗ_naturality_left {W W'} u m := by
    let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
    refine avgObj_hom_ext (B := B) hb₂ fun S T ↦ ?_
    dsimp [avgRawFunctor]
    simp only [assoc]
    rw [action_exchange_assoc, ι_avgμHom_π, biproduct.map_π, ι_avgμHom_π_assoc,
      avgμComponent_naturality_left]
  μₗ_naturality_right W {m₁ m₂} h := by
    let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
    refine avgObj_hom_ext (B := B) hb₂ fun S T ↦ ?_
    dsimp [avgRawFunctor]
    simp only [assoc]
    rw [← actionHomRight_comp_assoc, biproduct.ι_map, actionHomRight_comp_assoc, ι_avgμHom_π,
      biproduct.map_π, ι_avgμHom_π_assoc, avgμComponent_naturality_right]
  μₗ_associativity W₁ W₂ m := by
    let _ := Fintype.ofFinite (SimpleClasses B)
    let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
    refine avgObj_hom_ext (B := B) hb₂ fun S R ↦ ?_
    dsimp [avgRawFunctor]
    rw [assoc, assoc, biproduct.map_π, ι_avgμHom_π_assoc, avgμComponent_tensor]
    calc
      _ = ∑ T : SimpleClasses B, (αₗ W₁ W₂ (avgSummand (B := B) H m S)).hom ≫
            (W₁ ⊴ₗ ((W₂ ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫
              avgμHom hb₁ hb₂ H W₂ m ≫
              biproduct.π (avgSummand (B := B) H (W₂ ⊙ₗ m)) T)) ≫
            ((W₁ ⊴ₗ biproduct.ι (avgSummand (B := B) H (W₂ ⊙ₗ m)) T) ≫
              avgμHom hb₁ hb₂ H W₁ (W₂ ⊙ₗ m) ≫
              biproduct.π (avgSummand (B := B) H (W₁ ⊙ₗ (W₂ ⊙ₗ m))) R) := by
        simp only [ι_avgμHom_π]
      _ = (αₗ W₁ W₂ (avgSummand (B := B) H m S)).hom ≫
            (W₁ ⊴ₗ ((W₂ ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫
              avgμHom hb₁ hb₂ H W₂ m ≫
              ∑ T : SimpleClasses B, biproduct.π (avgSummand (B := B) H (W₂ ⊙ₗ m)) T ≫
                biproduct.ι (avgSummand (B := B) H (W₂ ⊙ₗ m)) T)) ≫
            avgμHom hb₁ hb₂ H W₁ (W₂ ⊙ₗ m) ≫
            biproduct.π (avgSummand (B := B) H (W₁ ⊙ₗ (W₂ ⊙ₗ m))) R := by
        simp only [Preadditive.comp_sum, actionHomRight_sum hb₂, Preadditive.sum_comp,
          actionHomRight_comp, assoc]
      _ = _ := by
        rw [biproduct.total, comp_id, actionHomRight_comp, assoc, assoc, tensor_actionHomRight,
          assoc, assoc, Iso.inv_hom_id_assoc]
  μₗ_unitality m := by
    classical
    let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
    refine avgObj_hom_ext (B := B) hb₂ fun S T ↦ ?_
    dsimp [avgRawFunctor]
    rw [assoc, biproduct.map_π, ι_avgμHom_π_assoc]
    have hlhs : ((𝟙_ B) ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫
        (λₗ (avgObj (B := B) H m)).hom ≫ biproduct.π (avgSummand (B := B) H m) T =
        (λₗ (avgSummand (B := B) H m S)).hom ≫ biproduct.ι (avgSummand (B := B) H m) S ≫
          biproduct.π (avgSummand (B := B) H m) T := by
      rw [← actionUnitIso_hom_naturality_assoc]
    rw [hlhs]
    by_cases h : S = T
    · subst h; rw [biproduct.ι_π_self, comp_id, avgμComponent_tensorUnit_self]
    · rw [biproduct.ι_π_ne _ h, comp_zero, avgμComponent_tensorUnit_of_ne hb₁ hb₂ H m h, zero_comp]

end Averaging

end CategoryTheory

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits MonoidalCategory MonoidalLeftAction Module TauCeti HasRightDual
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Averaging

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RigidCategory B] [PivotalCategory B]
variable {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁] [MonoidalLeftAction B M₁]
variable {M₂ : Type u₃} [Category.{v₃} M₂] [Abelian M₂] [Linear ℂ M₂] [MonoidalLeftAction B M₂]
variable [IsFiniteSemisimpleCategory B] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]
variable [Finite (SimpleClasses B)]

/-- The averaged strong left `B`-module functor `m ↦ ⨁ S, rightDual S.repr ⊙ₗ H (S.repr ⊙ₗ m)`. -/
def LeftLinearFunctor.avgFunctor (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] :
    LeftLinearFunctor B M₁ M₂ where
  toFunctor := avgRawFunctor (B := B) H
  leftLinear :=
    let _ := avgLaxLeftLinear hb₁ hb₂ H
    leftLinearOfLaxLeftLinear (avgRawFunctor (B := B) H)

/-- Canonical isomorphism identifying `(avgFunctor H).toFunctor.obj m` with the biproduct over
simple classes of `B`. -/
def LeftLinearFunctor.avgFunctorObjIso (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] (m : M₁) :
    let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
    (LeftLinearFunctor.avgFunctor hb₁ hb₂ H).toFunctor.obj m ≅
      ⨁ fun S : SimpleClasses B ↦ rightDual S.repr ⊙ₗ H.obj (S.repr ⊙ₗ m) :=
  Iso.refl _

/-- Functorial action of `LeftLinearFunctor.avgFunctor` on natural transformations. -/
def LeftLinearFunctor.avgMap (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) {H H' : M₁ ⥤ M₂} [H.Additive] [Functor.Linear ℂ H]
    [H'.Additive] [Functor.Linear ℂ H'] (α : H ⟶ H') :
    LeftLinearFunctor.avgFunctor hb₁ hb₂ H ⟶ LeftLinearFunctor.avgFunctor hb₁ hb₂ H' :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  { hom :=
      { app := fun m ↦ biproduct.map fun S : SimpleClasses B ↦
          rightDual S.repr ⊴ₗ α.app (S.repr ⊙ₗ m)
        naturality := fun {m₁ m₂} h ↦ biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ by
          dsimp only [LeftLinearFunctor.avgFunctor, avgRawFunctor]
          simp only [assoc, biproduct.map_π, biproduct.map_π_assoc, ← actionHomRight_comp,
            α.naturality] }
    isLeftLinear := ⟨fun W m ↦ by
      refine avgObj_hom_ext (B := B) hb₂ fun S T ↦ ?_
      change (W ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫
        (avgμHom hb₁ hb₂ H W m ≫
        (biproduct.map fun U : SimpleClasses B ↦
          rightDual U.repr ⊴ₗ α.app (U.repr ⊙ₗ (W ⊙ₗ m)))) ≫
        biproduct.π (avgSummand (B := B) H' (W ⊙ₗ m)) T =
        (W ⊴ₗ biproduct.ι (avgSummand (B := B) H m) S) ≫
        ((W ⊴ₗ biproduct.map fun U : SimpleClasses B ↦ rightDual U.repr ⊴ₗ α.app (U.repr ⊙ₗ m)) ≫
        avgμHom hb₁ hb₂ H' W m) ≫ biproduct.π (avgSummand (B := B) H' (W ⊙ₗ m)) T
      simp only [assoc]
      symm
      rw [← actionHomRight_comp_assoc, biproduct.ι_map, actionHomRight_comp_assoc,
        ι_avgμHom_π, biproduct.map_π, ι_avgμHom_π_assoc, avgμComponent_naturality_functor]⟩ }

@[simp]
theorem LeftLinearFunctor.avgMap_comp (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) {H₁ H₂ H₃ : M₁ ⥤ M₂} [H₁.Additive] [Functor.Linear ℂ H₁]
    [H₂.Additive] [Functor.Linear ℂ H₂] [H₃.Additive] [Functor.Linear ℂ H₃]
    (α : H₁ ⟶ H₂) (β : H₂ ⟶ H₃) :
    LeftLinearFunctor.avgMap hb₁ hb₂ (α ≫ β) =
      LeftLinearFunctor.avgMap hb₁ hb₂ α ≫ LeftLinearFunctor.avgMap hb₁ hb₂ β := by
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ext m
  change (biproduct.map fun S : SimpleClasses B ↦
      rightDual S.repr ⊴ₗ (α.app (S.repr ⊙ₗ m) ≫ β.app (S.repr ⊙ₗ m))) =
    (biproduct.map fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ α.app (S.repr ⊙ₗ m)) ≫
    (biproduct.map fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ β.app (S.repr ⊙ₗ m))
  refine biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ ?_
  simp only [assoc, biproduct.map_π, biproduct.map_π_assoc, ← actionHomRight_comp]

@[simp]
theorem LeftLinearFunctor.avgMap_id (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] :
    LeftLinearFunctor.avgMap hb₁ hb₂ (𝟙 H) = 𝟙 (LeftLinearFunctor.avgFunctor hb₁ hb₂ H) := by
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ext m
  change (biproduct.map fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ 𝟙 (H.obj (S.repr ⊙ₗ m))) =
    𝟙 (avgObj (B := B) H m)
  refine biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ ?_
  simp

@[simp]
theorem LeftLinearFunctor.avgMap_add (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) {H H' : M₁ ⥤ M₂} [H.Additive] [Functor.Linear ℂ H]
    [H'.Additive] [Functor.Linear ℂ H'] (α β : H ⟶ H') :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    LeftLinearFunctor.avgMap hb₁ hb₂ (α + β) =
      LeftLinearFunctor.avgMap hb₁ hb₂ α + LeftLinearFunctor.avgMap hb₁ hb₂ β := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ext m
  rw [LeftLinearFunctor.add_hom_app]
  change (biproduct.map fun S : SimpleClasses B ↦
      rightDual S.repr ⊴ₗ (α.app (S.repr ⊙ₗ m) + β.app (S.repr ⊙ₗ m))) =
    (biproduct.map fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ α.app (S.repr ⊙ₗ m)) +
    (biproduct.map fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ β.app (S.repr ⊙ₗ m))
  refine biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ ?_
  simp only [Preadditive.add_comp, biproduct.map_π, actionHomRight_add hb₂, Preadditive.comp_add]

@[simp]
theorem LeftLinearFunctor.avgMap_smul (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) {H H' : M₁ ⥤ M₂} [H.Additive] [Functor.Linear ℂ H]
    [H'.Additive] [Functor.Linear ℂ H'] (c : ℂ) (α : H ⟶ H') :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    LeftLinearFunctor.avgMap hb₁ hb₂ (c • α) = c • LeftLinearFunctor.avgMap hb₁ hb₂ α := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ext m
  rw [LeftLinearFunctor.smul_hom_app]
  change (biproduct.map fun S : SimpleClasses B ↦
      rightDual S.repr ⊴ₗ (c • α.app (S.repr ⊙ₗ m))) =
    c • (biproduct.map fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ α.app (S.repr ⊙ₗ m))
  refine biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ ?_
  simp only [Linear.smul_comp, biproduct.map_π, actionHomRight_smul hb₂, Linear.comp_smul]

/-- Canonical unit `F ⟶ avgFunctor F.toFunctor` for any `F : LeftLinearFunctor B M₁ M₂`. -/
def LeftLinearFunctor.avgUnit (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    let _ := leftLinearFunctor_additive hb₁ hb₂ F
    let _ := leftLinearFunctor_linear hb₁ hb₂ F
    F ⟶ LeftLinearFunctor.avgFunctor hb₁ hb₂ F.toFunctor :=
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  { hom :=
      { app := fun m ↦ biproduct.lift fun S : SimpleClasses B ↦
          (λₗ (F.toFunctor.obj m)).inv ≫ (pivCoev S.repr ⊵ₗ F.toFunctor.obj m) ≫
            (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m)).hom ≫
            (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)
        naturality := fun {m₁ m₂} h ↦ biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ by
          dsimp only [LeftLinearFunctor.avgFunctor, avgRawFunctor]
          simp only [assoc, biproduct.lift_π, biproduct.lift_π_assoc, biproduct.map_π]
          rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
            tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp,
            ← actionHomRight_comp, μₗ_naturality_right] }
    isLeftLinear := ⟨fun W m ↦ biproduct.hom_ext _ _ fun T : SimpleClasses B ↦ by
      let _ := Fintype.ofFinite (SimpleClasses B)
      let x := F.toFunctor.obj m
      have hterm (S : SimpleClasses B) (g : T.repr ⊗ W ⟶ S.repr) (f : S.repr ⟶ T.repr ⊗ W) :
          (W ⊴ₗ ((λₗ x).inv ≫ (pivCoev S.repr ⊵ₗ x) ≫ (αₗ (rightDual S.repr) S.repr x).hom ≫
            (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m))) ≫ avgTerm hb₁ hb₂ F.toFunctor m g f =
          (λₗ (W ⊙ₗ x)).inv ≫ (pivCoev T.repr ⊵ₗ (W ⊙ₗ x)) ≫
            (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).hom ≫
            (rightDual T.repr ⊴ₗ (αₗ T.repr W x).inv) ≫ (rightDual T.repr ⊴ₗ ((g ≫ f) ⊵ₗ x)) ≫
            (rightDual T.repr ⊴ₗ (αₗ T.repr W x).hom) ≫
            (rightDual T.repr ⊴ₗ ((T.repr ⊴ₗ μₗ F.toFunctor W m) ≫
              μₗ F.toFunctor T.repr (W ⊙ₗ m))) := by
        rw [avgTerm_apply]
        have hF : μₗ F.toFunctor S.repr m ≫ F.toFunctor.map (f ⊵ₗ m ≫ (αₗ T.repr W m).hom) =
            (f ⊵ₗ x) ≫ (αₗ T.repr W x).hom ≫
              (T.repr ⊴ₗ μₗ F.toFunctor W m) ≫ μₗ F.toFunctor T.repr (W ⊙ₗ m) := by
          rw [F.toFunctor.map_comp, ← assoc, ← μₗ_naturality_left, assoc, μₗ_associativity]
        have h1 : (W ⊴ₗ (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
            (αₗ W (rightDual S.repr) (F.toFunctor.obj (S.repr ⊙ₗ m))).inv ≫
            (pivAvgMate W g ⊵ₗ F.toFunctor.obj (S.repr ⊙ₗ m)) =
            (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫ (pivAvgMate W g ⊵ₗ (S.repr ⊙ₗ x)) ≫
            (rightDual T.repr ⊴ₗ μₗ F.toFunctor S.repr m) := by
          have ha : (W ⊴ₗ (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
              (αₗ W (rightDual S.repr) (F.toFunctor.obj (S.repr ⊙ₗ m))).inv =
              (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫
              ((W ⊗ rightDual S.repr) ⊴ₗ μₗ F.toFunctor S.repr m) := by
            rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
          rw [← assoc, ha, assoc, action_exchange]
        calc
          _ = (W ⊴ₗ ((λₗ x).inv ≫ (pivCoev S.repr ⊵ₗ x) ≫
                (αₗ (rightDual S.repr) S.repr x).hom)) ≫
                ((W ⊴ₗ (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
                  (αₗ W (rightDual S.repr) (F.toFunctor.obj (S.repr ⊙ₗ m))).inv ≫
                  (pivAvgMate W g ⊵ₗ F.toFunctor.obj (S.repr ⊙ₗ m))) ≫
                (rightDual T.repr ⊴ₗ F.toFunctor.map (f ⊵ₗ m ≫ (αₗ T.repr W m).hom)) := by
            simp only [actionHomRight_comp, assoc]
          _ = ((W ⊴ₗ ((λₗ x).inv ≫ (pivCoev S.repr ⊵ₗ x) ≫
                (αₗ (rightDual S.repr) S.repr x).hom)) ≫
                (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫
                (pivAvgMate W g ⊵ₗ (S.repr ⊙ₗ x))) ≫
                (rightDual T.repr ⊴ₗ (μₗ F.toFunctor S.repr m ≫
                  F.toFunctor.map (f ⊵ₗ m ≫ (αₗ T.repr W m).hom))) := by
            rw [h1]; simp only [actionHomRight_comp, assoc]
          _ = _ := by
            rw [action_pivCoev_pivAvgMate, hF]
            simp only [comp_actionHomLeft, actionHomRight_comp, assoc]
      change (μₗ F.toFunctor W m ≫ biproduct.lift fun S : SimpleClasses B ↦
          (λₗ (F.toFunctor.obj (W ⊙ₗ m))).inv ≫
          (pivCoev S.repr ⊵ₗ F.toFunctor.obj (W ⊙ₗ m)) ≫
          (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj (W ⊙ₗ m))).hom ≫
          (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr (W ⊙ₗ m))) ≫
          biproduct.π (avgSummand (B := B) F.toFunctor (W ⊙ₗ m)) T =
        ((W ⊴ₗ biproduct.lift fun S : SimpleClasses B ↦ (λₗ x).inv ≫ (pivCoev S.repr ⊵ₗ x) ≫
            (αₗ (rightDual S.repr) S.repr x).hom ≫
            (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
          avgμHom hb₁ hb₂ F.toFunctor W m) ≫
          biproduct.π (avgSummand (B := B) F.toFunctor (W ⊙ₗ m)) T
      simp only [assoc]
      symm
      rw [biproduct.lift_π]
      have hlhs : (W ⊴ₗ biproduct.lift fun S : SimpleClasses B ↦ (λₗ x).inv ≫
            (pivCoev S.repr ⊵ₗ x) ≫ (αₗ (rightDual S.repr) S.repr x).hom ≫
            (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
          avgμHom hb₁ hb₂ F.toFunctor W m ≫
          biproduct.π (avgSummand (B := B) F.toFunctor (W ⊙ₗ m)) T =
          ∑ S : SimpleClasses B, ∑ i,
            (W ⊴ₗ ((λₗ x).inv ≫ (pivCoev S.repr ⊵ₗ x) ≫ (αₗ (rightDual S.repr) S.repr x).hom ≫
              (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m))) ≫
            avgTerm hb₁ hb₂ F.toFunctor m
              ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i)
              (finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i) := by
        rw [← comp_id (biproduct.lift _),
          ← biproduct.total (f := avgSummand (B := B) F.toFunctor m)]
        simp only [Preadditive.comp_sum, actionHomRight_sum hb₂, Preadditive.sum_comp,
          actionHomRight_comp, assoc, biproduct.lift_π_assoc, ι_avgμHom_π, avgμComponent]
      rw [hlhs]
      simp_rw [hterm]
      have htot : ∑ S : SimpleClasses B, ∑ i,
          (finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i ≫ finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i =
          𝟙 (T.repr ⊗ W) :=
        sum_sum_homDual_comp_eq_id (k := ℂ) (T.repr ⊗ W)
          (fun S ↦ finBasis ℂ (S.repr ⟶ T.repr ⊗ W))
      have hsum :
          ∑ S : SimpleClasses B, ∑ i,
            (λₗ (W ⊙ₗ x)).inv ≫ (pivCoev T.repr ⊵ₗ (W ⊙ₗ x)) ≫
              (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).hom ≫
              (rightDual T.repr ⊴ₗ (αₗ T.repr W x).inv) ≫
              (rightDual T.repr ⊴ₗ (((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i ≫
                finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i) ⊵ₗ x)) ≫
              (rightDual T.repr ⊴ₗ (αₗ T.repr W x).hom) ≫
              (rightDual T.repr ⊴ₗ ((T.repr ⊴ₗ μₗ F.toFunctor W m) ≫
                μₗ F.toFunctor T.repr (W ⊙ₗ m))) =
          (λₗ (W ⊙ₗ x)).inv ≫ (pivCoev T.repr ⊵ₗ (W ⊙ₗ x)) ≫
            (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).hom ≫
            (rightDual T.repr ⊴ₗ (αₗ T.repr W x).inv) ≫
            (rightDual T.repr ⊴ₗ ((∑ S : SimpleClasses B, ∑ i,
              (finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i ≫
                finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i) ⊵ₗ x)) ≫
            (rightDual T.repr ⊴ₗ (αₗ T.repr W x).hom) ≫
            (rightDual T.repr ⊴ₗ ((T.repr ⊴ₗ μₗ F.toFunctor W m) ≫
              μₗ F.toFunctor T.repr (W ⊙ₗ m))) := by
        simp only [actionHomLeft_sum hb₂, actionHomRight_sum hb₂, Preadditive.comp_sum,
          Preadditive.sum_comp]
      have hα : (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).hom ≫
          (rightDual T.repr ⊴ₗ (T.repr ⊴ₗ μₗ F.toFunctor W m)) =
          ((rightDual T.repr ⊗ T.repr) ⊴ₗ μₗ F.toFunctor W m) ≫
          (αₗ (rightDual T.repr) T.repr (F.toFunctor.obj (W ⊙ₗ m))).hom := by
        simp only [tensor_actionHomRight, assoc, Iso.inv_hom_id, comp_id]; rfl
      rw [hsum, htot, id_actionHomLeft, actionHomRight_id, id_comp,
        ← actionHomRight_comp_assoc, Iso.inv_hom_id, actionHomRight_id, id_comp,
        actionHomRight_comp, ← assoc (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).hom, hα, assoc,
        ← action_exchange_assoc, actionUnitIso_inv_naturality_assoc]⟩ }

theorem LeftLinearFunctor.avgUnit_naturality (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) {F G : LeftLinearFunctor B M₁ M₂} (τ : F ⟶ G) :
    let _ := leftLinearFunctor_additive hb₁ hb₂ F
    let _ := leftLinearFunctor_linear hb₁ hb₂ F
    let _ := leftLinearFunctor_additive hb₁ hb₂ G
    let _ := leftLinearFunctor_linear hb₁ hb₂ G
    τ ≫ LeftLinearFunctor.avgUnit hb₁ hb₂ G =
      LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫ LeftLinearFunctor.avgMap hb₁ hb₂ τ.hom := by
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let _ := leftLinearFunctor_additive hb₁ hb₂ G
  let _ := leftLinearFunctor_linear hb₁ hb₂ G
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ext m
  change τ.hom.app m ≫ biproduct.lift (fun S : SimpleClasses B ↦
      (λₗ (G.toFunctor.obj m)).inv ≫ (pivCoev S.repr ⊵ₗ G.toFunctor.obj m) ≫
        (αₗ (rightDual S.repr) S.repr (G.toFunctor.obj m)).hom ≫
        (rightDual S.repr ⊴ₗ μₗ G.toFunctor S.repr m)) =
    biproduct.lift (fun S : SimpleClasses B ↦
      (λₗ (F.toFunctor.obj m)).inv ≫ (pivCoev S.repr ⊵ₗ F.toFunctor.obj m) ≫
        (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m)).hom ≫
        (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
    biproduct.map (fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ τ.hom.app (S.repr ⊙ₗ m))
  refine biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ ?_
  simp only [assoc, biproduct.lift_π, biproduct.lift_π_assoc, biproduct.map_π]
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
    tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp,
    ← actionHomRight_comp, NatTrans.IsLeftLinear.μₗ_comp_app]

variable [Simple (𝟙_ B)]

/-- Canonical Maschke retraction `avgFunctor F.toFunctor ⟶ F` for left-linear `F`. -/
def LeftLinearFunctor.avgRetract (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    let _ := leftLinearFunctor_additive hb₁ hb₂ F
    let _ := leftLinearFunctor_linear hb₁ hb₂ F
    LeftLinearFunctor.avgFunctor hb₁ hb₂ F.toFunctor ⟶ F :=
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let c (S : SimpleClasses B) : ℂ := (scalarGlobalDim (B := B))⁻¹ * scalarRightDim S.repr
  { hom :=
      { app := fun m ↦ biproduct.desc fun S : SimpleClasses B ↦
          c S • ((rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m) ≫
            (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m)).inv ≫
            (ε_ S.repr (rightDual S.repr) ⊵ₗ F.toFunctor.obj m) ≫
            (λₗ (F.toFunctor.obj m)).hom)
        naturality := fun {m₁ m₂} h ↦ biproduct.hom_ext' _ _ fun S : SimpleClasses B ↦ by
          dsimp only [LeftLinearFunctor.avgFunctor, avgRawFunctor]
          simp only [biproduct.ι_map_assoc, biproduct.ι_desc_assoc, biproduct.ι_desc,
            Linear.comp_smul, Linear.smul_comp]
          congr 1
          have hα : (rightDual S.repr ⊴ₗ (S.repr ⊴ₗ F.toFunctor.map h)) ≫
              (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m₂)).inv =
              (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m₁)).inv ≫
              ((rightDual S.repr ⊗ S.repr) ⊴ₗ F.toFunctor.map h) := by
            rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
          rw [← actionHomRight_comp_assoc, δₗ_naturality_right, actionHomRight_comp_assoc,
            ← assoc (rightDual S.repr ⊴ₗ (S.repr ⊴ₗ _)), hα, assoc, action_exchange_assoc,
            ← actionUnitIso_hom_naturality]
          simp only [assoc] }
    isLeftLinear := ⟨fun W m ↦ by
      let _ := Fintype.ofFinite (SimpleClasses B)
      let x := F.toFunctor.obj m
      have hcomp_ext (f g : W ⊙ₗ avgObj (B := B) F.toFunctor m ⟶ F.toFunctor.obj (W ⊙ₗ m))
          (h : ∀ S : SimpleClasses B,
            (W ⊴ₗ biproduct.ι (avgSummand (B := B) F.toFunctor m) S) ≫ f =
            (W ⊴ₗ biproduct.ι (avgSummand (B := B) F.toFunctor m) S) ≫ g) : f = g := by
        have key (φ : W ⊙ₗ avgObj (B := B) F.toFunctor m ⟶ F.toFunctor.obj (W ⊙ₗ m)) :
            φ = ∑ S : SimpleClasses B, (W ⊴ₗ biproduct.π (avgSummand (B := B) F.toFunctor m) S) ≫
              ((W ⊴ₗ biproduct.ι (avgSummand (B := B) F.toFunctor m) S) ≫ φ) := by
          calc
            φ = (W ⊴ₗ (∑ S : SimpleClasses B,
                  biproduct.π (avgSummand (B := B) F.toFunctor m) S ≫
                  biproduct.ι (avgSummand (B := B) F.toFunctor m) S)) ≫ φ := by
              rw [biproduct.total, actionHomRight_id, id_comp]
            _ = _ := by
              simp only [actionHomRight_sum hb₂, Preadditive.sum_comp, actionHomRight_comp, assoc]
        rw [key f, key g]
        exact Finset.sum_congr rfl fun S _ ↦ by rw [h S]
      refine hcomp_ext _ _ fun S ↦ ?_
      have hterm (T : SimpleClasses B) (g : T.repr ⊗ W ⟶ S.repr) (f : S.repr ⟶ T.repr ⊗ W) :
          avgTerm hb₁ hb₂ F.toFunctor m g f ≫
            ((rightDual T.repr ⊴ₗ δₗ F.toFunctor T.repr (W ⊙ₗ m)) ≫
              (αₗ (rightDual T.repr) T.repr (F.toFunctor.obj (W ⊙ₗ m))).inv ≫
              (ε_ T.repr (rightDual T.repr) ⊵ₗ F.toFunctor.obj (W ⊙ₗ m)) ≫
              (λₗ (F.toFunctor.obj (W ⊙ₗ m))).hom) =
          (W ⊴ₗ (rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m)) ≫
            (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫
            ((pivAvgMate W g ≫ rigidAvgMate W f) ⊵ₗ (S.repr ⊙ₗ x)) ≫
            (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).hom ≫
            (W ⊴ₗ ((αₗ (rightDual S.repr) S.repr x).inv ≫
              (ε_ S.repr (rightDual S.repr) ⊵ₗ x) ≫ (λₗ x).hom)) ≫
            μₗ F.toFunctor W m := by
        rw [avgTerm_apply]
        have hF : F.toFunctor.map (f ⊵ₗ m ≫ (αₗ T.repr W m).hom) ≫
            δₗ F.toFunctor T.repr (W ⊙ₗ m) =
            δₗ F.toFunctor S.repr m ≫ (f ⊵ₗ x) ≫ (αₗ T.repr W x).hom ≫
              (T.repr ⊴ₗ μₗ F.toFunctor W m) := by
          have ha : F.toFunctor.map (αₗ T.repr W m).hom ≫ δₗ F.toFunctor T.repr (W ⊙ₗ m) =
              δₗ F.toFunctor (T.repr ⊗ W) m ≫ (αₗ T.repr W x).hom ≫
                (T.repr ⊴ₗ μₗ F.toFunctor W m) := by
            rw [← cancel_mono (T.repr ⊴ₗ δₗ F.toFunctor W m), assoc, assoc, assoc,
              ← actionHomRight_comp, Functor.LeftLinear.μₗ_comp_δₗ, actionHomRight_id, comp_id,
              ← δₗ_associativity]
          rw [F.toFunctor.map_comp, assoc, ha, ← assoc, δₗ_naturality_left, assoc]
        have h1 : (W ⊴ₗ (rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m)) ≫
            (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫ (pivAvgMate W g ⊵ₗ (S.repr ⊙ₗ x)) =
            (αₗ W (rightDual S.repr) (F.toFunctor.obj (S.repr ⊙ₗ m))).inv ≫
            (pivAvgMate W g ⊵ₗ F.toFunctor.obj (S.repr ⊙ₗ m)) ≫
            (rightDual T.repr ⊴ₗ δₗ F.toFunctor S.repr m) := by
          have ha : (W ⊴ₗ (rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m)) ≫
              (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv =
              (αₗ W (rightDual S.repr) (F.toFunctor.obj (S.repr ⊙ₗ m))).inv ≫
              ((W ⊗ rightDual S.repr) ⊴ₗ δₗ F.toFunctor S.repr m) := by
            rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
          rw [← assoc, ha, assoc, action_exchange]
        have h2 : (rightDual T.repr ⊴ₗ (T.repr ⊴ₗ μₗ F.toFunctor W m)) ≫
            (αₗ (rightDual T.repr) T.repr (F.toFunctor.obj (W ⊙ₗ m))).inv ≫
            (ε_ T.repr (rightDual T.repr) ⊵ₗ F.toFunctor.obj (W ⊙ₗ m)) ≫
            (λₗ (F.toFunctor.obj (W ⊙ₗ m))).hom =
            (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).inv ≫
            (ε_ T.repr (rightDual T.repr) ⊵ₗ (W ⊙ₗ x)) ≫
            (λₗ (W ⊙ₗ x)).hom ≫ μₗ F.toFunctor W m := by
          have ha : (rightDual T.repr ⊴ₗ (T.repr ⊴ₗ μₗ F.toFunctor W m)) ≫
              (αₗ (rightDual T.repr) T.repr (F.toFunctor.obj (W ⊙ₗ m))).inv =
              (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).inv ≫
              ((rightDual T.repr ⊗ T.repr) ⊴ₗ μₗ F.toFunctor W m) := by
            rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
          rw [← assoc, ha, assoc, action_exchange_assoc, actionUnitIso_hom_naturality]
        calc
          _ = (αₗ W (rightDual S.repr) (F.toFunctor.obj (S.repr ⊙ₗ m))).inv ≫
                (pivAvgMate W g ⊵ₗ F.toFunctor.obj (S.repr ⊙ₗ m)) ≫
                (rightDual T.repr ⊴ₗ (F.toFunctor.map (f ⊵ₗ m ≫ (αₗ T.repr W m).hom) ≫
                  δₗ F.toFunctor T.repr (W ⊙ₗ m))) ≫
                (αₗ (rightDual T.repr) T.repr (F.toFunctor.obj (W ⊙ₗ m))).inv ≫
                (ε_ T.repr (rightDual T.repr) ⊵ₗ F.toFunctor.obj (W ⊙ₗ m)) ≫
                (λₗ (F.toFunctor.obj (W ⊙ₗ m))).hom := by
            simp only [actionHomRight_comp, assoc]
          _ = ((αₗ W (rightDual S.repr) (F.toFunctor.obj (S.repr ⊙ₗ m))).inv ≫
                (pivAvgMate W g ⊵ₗ F.toFunctor.obj (S.repr ⊙ₗ m)) ≫
                (rightDual T.repr ⊴ₗ δₗ F.toFunctor S.repr m)) ≫
                (rightDual T.repr ⊴ₗ (f ⊵ₗ x)) ≫ (rightDual T.repr ⊴ₗ (αₗ T.repr W x).hom) ≫
                ((rightDual T.repr ⊴ₗ (T.repr ⊴ₗ μₗ F.toFunctor W m)) ≫
                  (αₗ (rightDual T.repr) T.repr (F.toFunctor.obj (W ⊙ₗ m))).inv ≫
                  (ε_ T.repr (rightDual T.repr) ⊵ₗ F.toFunctor.obj (W ⊙ₗ m)) ≫
                  (λₗ (F.toFunctor.obj (W ⊙ₗ m))).hom) := by
            rw [hF]; simp only [actionHomRight_comp, assoc]
          _ = (W ⊴ₗ (rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m)) ≫
                ((αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫
                  (pivAvgMate W g ⊵ₗ (S.repr ⊙ₗ x)) ≫
                  (rightDual T.repr ⊴ₗ (f ⊵ₗ x)) ≫ (rightDual T.repr ⊴ₗ (αₗ T.repr W x).hom) ≫
                  (αₗ (rightDual T.repr) T.repr (W ⊙ₗ x)).inv ≫
                  (ε_ T.repr (rightDual T.repr) ⊵ₗ (W ⊙ₗ x)) ≫
                  (λₗ (W ⊙ₗ x)).hom) ≫ μₗ F.toFunctor W m := by
            rw [← h1, h2]; simp only [assoc]
          _ = _ := by rw [action_rigidAvgMate_snake]; simp only [assoc]
      change (W ⊴ₗ biproduct.ι (avgSummand (B := B) F.toFunctor m) S) ≫
          avgμHom hb₁ hb₂ F.toFunctor W m ≫
          biproduct.desc (fun T : SimpleClasses B ↦
            c T • ((rightDual T.repr ⊴ₗ δₗ F.toFunctor T.repr (W ⊙ₗ m)) ≫
            (αₗ (rightDual T.repr) T.repr (F.toFunctor.obj (W ⊙ₗ m))).inv ≫
            (ε_ T.repr (rightDual T.repr) ⊵ₗ F.toFunctor.obj (W ⊙ₗ m)) ≫
            (λₗ (F.toFunctor.obj (W ⊙ₗ m))).hom)) =
        (W ⊴ₗ biproduct.ι (avgSummand (B := B) F.toFunctor m) S) ≫
          (W ⊴ₗ biproduct.desc fun U : SimpleClasses B ↦
            c U • ((rightDual U.repr ⊴ₗ δₗ F.toFunctor U.repr m) ≫
            (αₗ (rightDual U.repr) U.repr x).inv ≫
            (ε_ U.repr (rightDual U.repr) ⊵ₗ x) ≫ (λₗ x).hom)) ≫
          μₗ F.toFunctor W m
      rw [← actionHomRight_comp_assoc, biproduct.ι_desc]
      rw [← comp_id (avgμHom hb₁ hb₂ F.toFunctor W m),
        ← biproduct.total (f := avgSummand (B := B) F.toFunctor (W ⊙ₗ m))]
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, assoc, biproduct.ι_desc,
        Linear.comp_smul, ι_avgμHom_π_assoc, avgμComponent]
      simp_rw [hterm]
      have hfactor :
          ∑ T : SimpleClasses B, c T •
            ∑ i, (W ⊴ₗ (rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m)) ≫
              (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫
              ((pivAvgMate W ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i) ≫
                rigidAvgMate W (finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i)) ⊵ₗ (S.repr ⊙ₗ x)) ≫
              (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).hom ≫
              (W ⊴ₗ ((αₗ (rightDual S.repr) S.repr x).inv ≫
                (ε_ S.repr (rightDual S.repr) ⊵ₗ x) ≫ (λₗ x).hom)) ≫
              μₗ F.toFunctor W m =
          (W ⊴ₗ (rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m)) ≫
            (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).inv ≫
            (((scalarGlobalDim (B := B))⁻¹ • ∑ T : SimpleClasses B, scalarRightDim T.repr •
              ∑ i, pivAvgMate W ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i) ≫
                rigidAvgMate W (finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i)) ⊵ₗ (S.repr ⊙ₗ x)) ≫
            (αₗ W (rightDual S.repr) (S.repr ⊙ₗ x)).hom ≫
            (W ⊴ₗ ((αₗ (rightDual S.repr) S.repr x).inv ≫
              (ε_ S.repr (rightDual S.repr) ⊵ₗ x) ≫ (λₗ x).hom)) ≫
            μₗ F.toFunctor W m := by
        simp only [actionHomLeft_smul hb₂, actionHomLeft_sum hb₂,
          Preadditive.comp_sum, Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul,
          Finset.smul_sum, smul_smul, c]
      rw [hfactor, sum_scalarRightDim_pivAvgMate_comp_rigidAvgMate W S, smul_smul,
        actionHomLeft_smul hb₂, id_actionHomLeft, Linear.smul_comp, Linear.comp_smul, id_comp,
        Iso.inv_hom_id_assoc, actionHomRight_smul hb₂, Linear.smul_comp, Linear.comp_smul,
        ← actionHomRight_comp_assoc]⟩ }

@[simp]
theorem LeftLinearFunctor.avgUnit_comp_avgRetract (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) :
    let _ := leftLinearFunctor_additive hb₁ hb₂ F
    let _ := leftLinearFunctor_linear hb₁ hb₂ F
    LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫ LeftLinearFunctor.avgRetract hb₁ hb₂ F = 𝟙 F := by
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  ext m
  let x := F.toFunctor.obj m
  change (biproduct.lift fun S : SimpleClasses B ↦ (λₗ x).inv ≫ (pivCoev S.repr ⊵ₗ x) ≫
      (αₗ (rightDual S.repr) S.repr x).hom ≫ (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
    biproduct.desc (fun S : SimpleClasses B ↦
      ((scalarGlobalDim (B := B))⁻¹ * scalarRightDim S.repr) •
        ((rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m) ≫
        (αₗ (rightDual S.repr) S.repr x).inv ≫
        (ε_ S.repr (rightDual S.repr) ⊵ₗ x) ≫ (λₗ x).hom)) = 𝟙 x
  rw [biproduct.lift_desc]
  have hterm (S : SimpleClasses B) :
      ((λₗ x).inv ≫ (pivCoev S.repr ⊵ₗ x) ≫ (αₗ (rightDual S.repr) S.repr x).hom ≫
        (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
      (((scalarGlobalDim (B := B))⁻¹ * scalarRightDim S.repr) •
        ((rightDual S.repr ⊴ₗ δₗ F.toFunctor S.repr m) ≫
        (αₗ (rightDual S.repr) S.repr x).inv ≫
        (ε_ S.repr (rightDual S.repr) ⊵ₗ x) ≫ (λₗ x).hom)) =
      ((scalarGlobalDim (B := B))⁻¹ * (scalarRightDim S.repr * scalarLeftDim S.repr)) • 𝟙 x := by
    rw [Linear.comp_smul, assoc, assoc, assoc, ← actionHomRight_comp_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ, actionHomRight_id, id_comp, Iso.hom_inv_id_assoc,
      ← comp_actionHomLeft_assoc, pivCoev_comp_eval, ← scalarLeftDim_smul_id,
      actionHomLeft_smul hb₂, id_actionHomLeft, Linear.smul_comp, Linear.comp_smul, id_comp,
      Iso.inv_hom_id, smul_smul, mul_assoc]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← scalarGlobalDim_eq_sum,
    inv_mul_cancel₀ scalarGlobalDim_ne_zero, one_smul]

/-- Canonical counit `(avgFunctor H).toFunctor ⟶ H` projecting onto the unit simple class. -/
def LeftLinearFunctor.avgCounit (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (H : M₁ ⥤ M₂) [H.Additive] [Functor.Linear ℂ H] :
    (LeftLinearFunctor.avgFunctor hb₁ hb₂ H).toFunctor ⟶ H :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
  let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
  { app := fun m ↦ biproduct.π (avgSummand (B := B) H m) S₀ ≫
      (unitDualCounit (B := B) ⊵ₗ H.obj (S₀.repr ⊙ₗ m)) ≫ (λₗ (H.obj (S₀.repr ⊙ₗ m))).hom ≫
      H.map ((e₀.hom ⊵ₗ m) ≫ (λₗ m).hom)
    naturality := fun {m₁ m₂} h ↦ by
      dsimp only [LeftLinearFunctor.avgFunctor, avgRawFunctor]
      rw [biproduct.map_π_assoc, action_exchange_assoc, ← actionUnitIso_hom_naturality_assoc,
        assoc, assoc, assoc, ← H.map_comp, action_exchange_assoc,
        ← actionUnitIso_hom_naturality, ← assoc (e₀.hom ⊵ₗ m₁), H.map_comp] }

/-- Right-adjointness of `LeftLinearFunctor.avgFunctor`: a `ℂ`-linear equivalence
`(F ⟶ avgFunctor H) ≃ₗ[ℂ] (F.toFunctor ⟶ H)`. -/
def LeftLinearFunctor.avgFunctorHomEquiv (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) (H : M₁ ⥤ M₂)
    [H.Additive] [Functor.Linear ℂ H] :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    (F ⟶ LeftLinearFunctor.avgFunctor hb₁ hb₂ H) ≃ₗ[ℂ] (F.toFunctor ⟶ H) :=
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  LinearEquiv.ofLinearMap
    { toFun := fun φ ↦ φ.hom ≫ LeftLinearFunctor.avgCounit hb₁ hb₂ H
      map_add' := fun φ₁ φ₂ ↦ by
        ext m; simp [LeftLinearFunctor.add_hom_app, Preadditive.add_comp]
      map_smul' := fun c φ ↦ by
        ext m; simp [LeftLinearFunctor.smul_hom_app, Linear.smul_comp] }
    { toFun := fun ψ ↦ LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫ LeftLinearFunctor.avgMap hb₁ hb₂ ψ
      map_add' := fun ψ₁ ψ₂ ↦ by rw [LeftLinearFunctor.avgMap_add, Preadditive.comp_add]
      map_smul' := fun c ψ ↦ by
        rw [LeftLinearFunctor.avgMap_smul, Linear.comp_smul]; rfl }
    (by
      ext ψ m
      let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
      let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
      change ((biproduct.lift fun S : SimpleClasses B ↦
          (λₗ (F.toFunctor.obj m)).inv ≫ (pivCoev S.repr ⊵ₗ F.toFunctor.obj m) ≫
            (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m)).hom ≫
            (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
        biproduct.map (fun S : SimpleClasses B ↦ rightDual S.repr ⊴ₗ ψ.app (S.repr ⊙ₗ m))) ≫
        biproduct.π (avgSummand (B := B) H m) S₀ ≫
        (unitDualCounit (B := B) ⊵ₗ H.obj (S₀.repr ⊙ₗ m)) ≫
        (λₗ (H.obj (S₀.repr ⊙ₗ m))).hom ≫
        H.map ((e₀.hom ⊵ₗ m) ≫ (λₗ m).hom) = ψ.app m
      rw [assoc, biproduct.map_π_assoc, biproduct.lift_π_assoc, assoc, action_exchange_assoc,
        ← actionUnitIso_hom_naturality_assoc, assoc, assoc, ← ψ.naturality, F.toFunctor.map_comp,
        action_exchange_assoc, ← actionUnitIso_hom_naturality_assoc, assoc,
        ← assoc (μₗ F.toFunctor S₀.repr m), ← μₗ_naturality_left, assoc, ← μₗ_unitality_assoc]
      have hact : (λₗ (F.toFunctor.obj m)).inv ≫ (pivCoev S₀.repr ⊵ₗ F.toFunctor.obj m) ≫
          (αₗ (rightDual S₀.repr) S₀.repr (F.toFunctor.obj m)).hom ≫
          (unitDualCounit (B := B) ⊵ₗ (S₀.repr ⊙ₗ F.toFunctor.obj m)) ≫
          (λₗ (S₀.repr ⊙ₗ F.toFunctor.obj m)).hom ≫ (e₀.hom ⊵ₗ F.toFunctor.obj m) ≫
          (λₗ (F.toFunctor.obj m)).hom = 𝟙 (F.toFunctor.obj m) := by
        have h1 := congrArg (fun u ↦ (λₗ (F.toFunctor.obj m)).inv ≫ (u ⊵ₗ F.toFunctor.obj m) ≫
          (λₗ (F.toFunctor.obj m)).hom) (pivCoev_unitDualCounit (B := B))
        simp only [comp_actionHomLeft, assoc, id_actionHomLeft, id_comp, Iso.inv_hom_id,
          whiskerRight_actionHomLeft, leftUnitor_actionHom, Iso.inv_hom_id_assoc] at h1
        exact h1
      simpa only [assoc, id_comp] using congrArg (· ≫ ψ.app m) hact)
    (by
      ext φ m
      let _ := Fintype.ofFinite (SimpleClasses B)
      let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
      let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
      let φm : F.toFunctor.obj m ⟶ ⨁ (avgSummand (B := B) H m) := φ.hom.app m
      change (biproduct.lift fun S : SimpleClasses B ↦
          (λₗ (F.toFunctor.obj m)).inv ≫ (pivCoev S.repr ⊵ₗ F.toFunctor.obj m) ≫
            (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m)).hom ≫
            (rightDual S.repr ⊴ₗ μₗ F.toFunctor S.repr m)) ≫
        biproduct.map (fun S : SimpleClasses B ↦
          rightDual S.repr ⊴ₗ
            ((φ.hom ≫ LeftLinearFunctor.avgCounit hb₁ hb₂ H).app (S.repr ⊙ₗ m))) =
        φm
      refine biproduct.hom_ext _ _ fun S : SimpleClasses B ↦ ?_
      rw [assoc, biproduct.map_π, biproduct.lift_π_assoc, NatTrans.comp_app,
        assoc, assoc, assoc, ← actionHomRight_comp, ← assoc (μₗ F.toFunctor S.repr m),
        NatTrans.IsLeftLinear.μₗ_comp_app]
      have hμ : (S.repr ⊴ₗ φm) ≫ avgμHom hb₁ hb₂ H S.repr m ≫
          biproduct.π (avgSummand (B := B) H (S.repr ⊙ₗ m)) S₀ =
          (S.repr ⊴ₗ (φm ≫ biproduct.π (avgSummand (B := B) H m) S)) ≫
            avgμComponent hb₁ hb₂ H S.repr m S S₀ := by
        calc
          _ = (S.repr ⊴ₗ (φm ≫ ∑ U : SimpleClasses B,
                biproduct.π (avgSummand (B := B) H m) U ≫
                  biproduct.ι (avgSummand (B := B) H m) U)) ≫
                avgμHom hb₁ hb₂ H S.repr m ≫
                biproduct.π (avgSummand (B := B) H (S.repr ⊙ₗ m)) S₀ := by
            rw [biproduct.total, comp_id]
          _ = ∑ U : SimpleClasses B,
                (S.repr ⊴ₗ (φm ≫ biproduct.π (avgSummand (B := B) H m) U)) ≫
                  avgμComponent hb₁ hb₂ H S.repr m U S₀ := by
            simp only [Preadditive.comp_sum, actionHomRight_sum hb₂, Preadditive.sum_comp,
              actionHomRight_comp, assoc, ι_avgμHom_π]
          _ = _ := by
            refine Finset.sum_eq_single S (fun U _ hU ↦ ?_) (by simp)
            have := SimpleClasses.homOrthogonal_repr (D := B) hU
            have h0 : avgμComponent hb₁ hb₂ H S.repr m U S₀ = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              let isoS : S₀.repr ⊗ S.repr ≅ S.repr := (whiskerRightIso e₀ S.repr) ≪≫ λ_ S.repr
              rw [← comp_id (finBasis ℂ _ i), ← isoS.hom_inv_id, ← assoc,
                Subsingleton.elim (_ ≫ isoS.hom) 0, zero_comp, map_zero]
            rw [h0, comp_zero]
      have htail : avgμComponent hb₁ hb₂ H S.repr m S S₀ ≫
          (unitDualCounit (B := B) ⊵ₗ H.obj (S₀.repr ⊙ₗ (S.repr ⊙ₗ m))) ≫
          (λₗ (H.obj (S₀.repr ⊙ₗ (S.repr ⊙ₗ m)))).hom ≫
          H.map ((e₀.hom ⊵ₗ (S.repr ⊙ₗ m)) ≫ (λₗ (S.repr ⊙ₗ m)).hom) =
          (αₗ S.repr (rightDual S.repr) (H.obj (S.repr ⊙ₗ m))).inv ≫
          (pivEval S.repr ⊵ₗ H.obj (S.repr ⊙ₗ m)) ≫ (λₗ (H.obj (S.repr ⊙ₗ m))).hom := by
        let isoS : S₀.repr ⊗ S.repr ≅ S.repr := (whiskerRightIso e₀ S.repr) ≪≫ λ_ S.repr
        have hv : isoS.inv ≠ 0 := fun h ↦
          CategoryTheory.id_ne_zero S.repr (by simpa [h] using isoS.inv_hom_id.symm)
        let b : Basis (Fin 1) ℂ (S.repr ⟶ S₀.repr ⊗ S.repr) :=
          Basis.mk (v := fun _ ↦ isoS.inv) (linearIndependent_unique_iff.2 hv) <| by
            rintro f -
            obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ isoS.hom)
            rw [Set.range_const, Submodule.mem_span_singleton]
            exact ⟨c, by simpa using hc =≫ isoS.inv⟩
        have hd : b.homDual 0 = isoS.hom :=
          ((b.eq_homDual_iff _ 0).2 fun i ↦ by simp [b, Fin.fin_one_eq_zero i]).symm
        rw [avgμComponent_eq hb₁ hb₂ H _ m S S₀ b, Fin.sum_univ_one, hd, Basis.mk_apply,
          avgTerm_apply]
        have hiso : isoS.hom = e₀.hom ▷ S.repr ≫ (λ_ S.repr).hom := rfl
        rw [assoc, assoc, action_exchange_assoc, ← actionUnitIso_hom_naturality_assoc,
          ← H.map_comp, ← comp_actionHomLeft_assoc, hiso, pivAvgMate_unitDualCounit]
        have hfid : isoS.inv ⊵ₗ m ≫ (αₗ S₀.repr S.repr m).hom ≫
            (e₀.hom ⊵ₗ (S.repr ⊙ₗ m)) ≫ (λₗ (S.repr ⊙ₗ m)).hom = 𝟙 (S.repr ⊙ₗ m) := by
          have hg : (αₗ S₀.repr S.repr m).hom ≫ (e₀.hom ⊵ₗ (S.repr ⊙ₗ m)) ≫
              (λₗ (S.repr ⊙ₗ m)).hom = isoS.hom ⊵ₗ m := by
            simp only [hiso, comp_actionHomLeft, whiskerRight_actionHomLeft, leftUnitor_actionHom,
              assoc, Iso.inv_hom_id_assoc]
          rw [hg, ← comp_actionHomLeft, isoS.inv_hom_id, id_actionHomLeft]
        rw [assoc, hfid, H.map_id, comp_id]
      have hbody : (S.repr ⊴ₗ φ.hom.app m) ≫
          μₗ (LeftLinearFunctor.avgFunctor hb₁ hb₂ H).toFunctor S.repr m ≫
          (LeftLinearFunctor.avgCounit hb₁ hb₂ H).app (S.repr ⊙ₗ m) =
          (S.repr ⊴ₗ (φm ≫ biproduct.π (avgSummand (B := B) H m) S)) ≫
          (αₗ S.repr (rightDual S.repr) (H.obj (S.repr ⊙ₗ m))).inv ≫
          (pivEval S.repr ⊵ₗ H.obj (S.repr ⊙ₗ m)) ≫ (λₗ (H.obj (S.repr ⊙ₗ m))).hom := by
        change (S.repr ⊴ₗ φm) ≫ avgμHom hb₁ hb₂ H S.repr m ≫
          biproduct.π (avgSummand (B := B) H (S.repr ⊙ₗ m)) S₀ ≫
          (unitDualCounit (B := B) ⊵ₗ H.obj (S₀.repr ⊙ₗ (S.repr ⊙ₗ m))) ≫
          (λₗ (H.obj (S₀.repr ⊙ₗ (S.repr ⊙ₗ m)))).hom ≫
          H.map ((e₀.hom ⊵ₗ (S.repr ⊙ₗ m)) ≫ (λₗ (S.repr ⊙ₗ m)).hom) = _
        rw [← assoc (S.repr ⊴ₗ φm), ← assoc ((S.repr ⊴ₗ φm) ≫ _), assoc (S.repr ⊴ₗ φm),
          hμ, assoc, htail]
      rw [assoc (S.repr ⊴ₗ φ.hom.app m), hbody]
      let u := φm ≫ biproduct.π (avgSummand (B := B) H m) S
      have hα : (αₗ (rightDual S.repr) S.repr (F.toFunctor.obj m)).hom ≫
          (rightDual S.repr ⊴ₗ (S.repr ⊴ₗ u)) =
          ((rightDual S.repr ⊗ S.repr) ⊴ₗ u) ≫
          (αₗ (rightDual S.repr) S.repr (avgSummand (B := B) H m S)).hom := by
        simp only [tensor_actionHomRight, assoc, Iso.inv_hom_id, comp_id]
      rw [actionHomRight_comp, ← assoc (αₗ (rightDual S.repr) S.repr _).hom, hα, assoc,
        ← action_exchange_assoc, actionUnitIso_inv_naturality_assoc]
      simpa only [assoc, comp_id] using
        congrArg (u ≫ ·) (action_pivEval_pivCoev S.repr (H.obj (S.repr ⊙ₗ m))))

@[simp]
theorem LeftLinearFunctor.avgFunctorHomEquiv_apply (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) (H : M₁ ⥤ M₂)
    [H.Additive] [Functor.Linear ℂ H] (φ : F ⟶ LeftLinearFunctor.avgFunctor hb₁ hb₂ H) :
    LeftLinearFunctor.avgFunctorHomEquiv hb₁ hb₂ F H φ =
      φ.hom ≫ LeftLinearFunctor.avgCounit hb₁ hb₂ H := by rfl

@[simp]
theorem LeftLinearFunctor.avgFunctorHomEquiv_symm_apply (hb₁ : IsBilinearLeftAction ℂ B M₁)
    (hb₂ : IsBilinearLeftAction ℂ B M₂) (F : LeftLinearFunctor B M₁ M₂) (H : M₁ ⥤ M₂)
    [H.Additive] [Functor.Linear ℂ H] (ψ : F.toFunctor ⟶ H) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    let _ := leftLinearFunctor_additive hb₁ hb₂ F
    let _ := leftLinearFunctor_linear hb₁ hb₂ F
    (LeftLinearFunctor.avgFunctorHomEquiv hb₁ hb₂ F H).symm ψ =
      LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫ LeftLinearFunctor.avgMap hb₁ hb₂ ψ := by rfl

end Averaging

end PaperLib.CategoryTheory
