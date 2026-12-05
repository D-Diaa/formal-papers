module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import PaperLib.CategoryTheory.Monoidal.ModuleFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
/-!
# Alpha-Induction and Picard Braided Autoequivalences

Constructs $\alpha^\pm$-induction and the Picard representation in `BraidedAutoequiv B` over
the strong left $\mathcal{B}$-module endomorphism category `LeftLinearEnd B M` imported from
`PaperLib.CategoryTheory.Monoidal.ModuleFunctor`.

## Main declarations
- `alphaPlusObj`, `alphaPlus`, `alphaMinusObj`, `alphaMinus`, `alphaPlusCommutor`,
  `alphaMinusCommutor`: strong monoidal $\alpha^\pm$-induction and commutors.
- `BraidedAutoequiv`, `IsBraidedMonoidalEquiv`, `IsAlphaInvertibleModule`, `picardBraidedAutoequiv`,
  `RepresentsBraidedAutoequiv`, `picardBraidedAutoequivIso`, `isAlphaInvertibleModule_self`,
  `representsBraidedAutoequiv_of_symmetric`: Picard braided autoequivalence representation.
-/
@[expose] public section
namespace CategoryTheory
open PaperLib.CategoryTheory
open Category MonoidalCategory BraidedCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
/-! ### Ostrik–Böckenhauer–Evans Alpha-Induction and Half-Braiding Commutors -/
section AlphaInduction
open LeftLinearFunctor
private lemma hom_assoc_act {B M : Type*} [Category* B] [MonoidalCategory B] [Category* M]
    [MonoidalLeftAction B M] (X Y Z : B) (m : M) : (α_ X Y Z).hom ⊵ₗ m ≫ (αₗ X (Y ⊗ Z) m).hom =
      (αₗ (X ⊗ Y) Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ Y Z m).inv := by
  rw [← cancel_mono (X ⊴ₗ (αₗ Y Z m).hom), assoc, assoc, assoc, ← actionHomRight_comp,
    Iso.inv_hom_id, actionHomRight_id, comp_id, associator_actionHom]

private lemma inv_assoc_act {B M : Type*} [Category* B] [MonoidalCategory B] [Category* M]
    [MonoidalLeftAction B M] (X Y Z : B) (m : M) : (α_ X Y Z).inv ⊵ₗ m ≫ (αₗ (X ⊗ Y) Z m).hom =
      (αₗ X (Y ⊗ Z) m).hom ≫ X ⊴ₗ (αₗ Y Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).inv := by
  rw [← cancel_epi ((α_ X Y Z).hom ⊵ₗ m), hom_inv_actionHomLeft_assoc,
    associator_actionHom_assoc]; simp

/-- Positive $\alpha$-induction object $\alpha^+_M(X) \in \mathrm{End}_B(M)$. -/
def alphaPlusObj (B M : Type*) [Category* B] [MonoidalCategory B] [BraidedCategory B]
    [Category* M] [MonoidalLeftAction B M] (X : B) : LeftLinearEnd B M where
  toFunctor := actionLeft M X
  leftLinear :=
    let lμ (Y : B) (m : M) : Y ⊙ₗ (X ⊙ₗ m) ⟶ X ⊙ₗ (Y ⊙ₗ m) :=
      (αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m ≫ (αₗ X Y m).hom
    let lδ (Y : B) (m : M) : X ⊙ₗ (Y ⊙ₗ m) ⟶ Y ⊙ₗ (X ⊙ₗ m) :=
      (αₗ X Y m).inv ≫ (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom
    have hmd (Y : B) (m : M) : lμ Y m ≫ lδ Y m = 𝟙 _ := by dsimp [lμ, lδ]; simp
    have hdm (Y : B) (m : M) : lδ Y m ≫ lμ Y m = 𝟙 _ := by dsimp [lμ, lδ]; simp
    let _ (Z : B) (d : M) : IsIso (lμ Z d) := ⟨lδ Z d, hmd Z d, hdm Z d⟩
    have hinv (Z : B) (d : M) : lδ Z d = inv (lμ Z d) := IsIso.eq_inv_of_hom_inv_id (hmd Z d)
    have hnatL {Y Y' : B} (f : Y ⟶ Y') (m : M) :
        f ⊵ₗ (X ⊙ₗ m) ≫ lμ Y' m = lμ Y m ≫ X ⊴ₗ (f ⊵ₗ m) := by
      dsimp [lμ]; rw [actionHomLeft_action, assoc, assoc, Iso.hom_inv_id_assoc,
        ← comp_actionHomLeft_assoc, braiding_naturality_left, comp_actionHomLeft_assoc,
        whiskerLeft_actionHomLeft]; simp
    have hnatR (Y : B) {m m' : M} (g : m ⟶ m') :
        Y ⊴ₗ (X ⊴ₗ g) ≫ lμ Y m' = lμ Y m ≫ X ⊴ₗ (Y ⊴ₗ g) := by
      dsimp [lμ]; have ht : Y ⊴ₗ X ⊴ₗ g ≫ (αₗ Y X m').inv = (αₗ Y X m).inv ≫ (Y ⊗ X) ⊴ₗ g := by
        rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
      rw [← assoc, ht, assoc, action_exchange_assoc, tensor_actionHomRight]; simp
    have hassoc (Y₁ Y₂ : B) (m : M) : lμ (Y₁ ⊗ Y₂) m ≫ X ⊴ₗ (αₗ Y₁ Y₂ m).hom =
        (αₗ Y₁ Y₂ (X ⊙ₗ m)).hom ≫ Y₁ ⊴ₗ lμ Y₂ m ≫ lμ Y₁ (Y₂ ⊙ₗ m) := by
      dsimp [lμ]; rw [braiding_tensor_left_hom]; simp only [comp_actionHomLeft,
        whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft, assoc]
      rw [← cancel_epi (αₗ (Y₁ ⊗ Y₂) X m).hom, Iso.hom_inv_id_assoc,
        reassoc_of% (hom_assoc_act Y₁ Y₂ X m), reassoc_of% (inv_assoc_act Y₁ X Y₂ m),
        associator_actionHom X Y₁ Y₂ m, actionHomRight_comp, actionHomRight_comp]; simp
    have hunit (m : M) : (λₗ[B] (X ⊙ₗ m)).hom = lμ (𝟙_ B) m ≫ X ⊴ₗ (λₗ m).hom := by
      dsimp [lμ]; rw [braiding_tensorUnit_left, comp_actionHomLeft, leftUnitor_actionHom]
      simp only [assoc, Iso.inv_hom_id_assoc, ← rightUnitor_actionHom, inv_hom_actionHomLeft,
        comp_id]
    { μₗ := lμ, δₗ := lδ, μₗ_naturality_left := fun f m ↦ hnatL f m,
      μₗ_naturality_right := fun Y {_ _} g ↦ hnatR Y g, μₗ_associativity := hassoc,
      μₗ_unitality := hunit, μₗ_comp_δₗ := hmd, δₗ_comp_μₗ := hdm,
      δₗ_naturality_left := fun {Y Y'} f m ↦ by
        dsimp only [actionLeft, curriedAction]; rw [hinv Y m, hinv Y' m, IsIso.comp_inv_eq, assoc,
          IsIso.eq_inv_comp, hnatL f m],
      δₗ_naturality_right := fun Y {m m'} g ↦ by
        dsimp only [actionLeft, curriedAction]; rw [hinv Y m, hinv Y m', IsIso.comp_inv_eq, assoc,
          IsIso.eq_inv_comp, hnatR Y g],
      δₗ_associativity := fun Y₁ Y₂ m ↦ by
        dsimp only [actionLeft, curriedAction]; rw [← cancel_epi (lμ (Y₁ ⊗ Y₂) m),
          reassoc_of% (hmd (Y₁ ⊗ Y₂) m), ← assoc, hassoc Y₁ Y₂ m]
        simp only [assoc, reassoc_of% (hmd Y₁ (Y₂ ⊙ₗ m)), ← actionHomRight_comp, hmd Y₂ m,
          actionHomRight_id, comp_id],
      δₗ_unitality_inv := fun m ↦ by
        dsimp only [actionLeft, curriedAction]; rw [← cancel_epi (λₗ[B] (X ⊙ₗ m)).hom,
          Iso.hom_inv_id, hunit m, assoc, ← actionHomRight_comp_assoc, Iso.hom_inv_id,
          actionHomRight_id, id_comp, hmd (𝟙_ B) m] }

/-- Positive $\alpha$-induction functor $\alpha^+_M : B \to \mathrm{End}_B(M)$. -/
def alphaPlus (B M : Type*) [Category* B] [MonoidalCategory B] [BraidedCategory B]
    [Category* M] [MonoidalLeftAction B M] : B ⥤ LeftLinearEnd B M where
  obj X := alphaPlusObj B M X
  map f := { hom := (curriedAction B M).map f, isLeftLinear := ⟨fun Y m ↦ by
    dsimp +instances [alphaPlusObj, actionLeft, curriedAction]
    rw [actionHomLeft_action, assoc, assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
      ← braiding_naturality_right, comp_actionHomLeft_assoc, whiskerLeft_actionHomLeft]; simp⟩ }
  map_id _ := by ext m; exact id_actionHomLeft _ m
  map_comp _ _ := by ext m; exact comp_actionHomLeft _ _ m

/-- Negative $\alpha$-induction object $\alpha^-_M(X)$ via `reverseBraiding B`. -/
def alphaMinusObj (B M : Type*) [Category* B] [MonoidalCategory B] [BraidedCategory B] [Category* M]
    [MonoidalLeftAction B M] (X : B) : LeftLinearEnd B M :=
  @alphaPlusObj B M _ _ (reverseBraiding B) _ _ X

/-- Negative $\alpha$-induction functor $\alpha^-_M : B \to \mathrm{End}_B(M)$. -/
def alphaMinus (B M : Type*) [Category* B] [MonoidalCategory B] [BraidedCategory B] [Category* M]
    [MonoidalLeftAction B M] : B ⥤ LeftLinearEnd B M := @alphaPlus B M _ _ (reverseBraiding B) _ _

private lemma end_tensorUnit_μₗ {B M : Type*} [Category* B] [MonoidalCategory B] [Category* M]
    [MonoidalLeftAction B M] (Y : B) (m : M) :
    μₗ (𝟙_ (LeftLinearEnd B M)).toFunctor Y m = 𝟙 (Y ⊙ₗ m) := rfl

private lemma end_tensorObj_μₗ {B M : Type*} [Category* B] [MonoidalCategory B] [Category* M]
    [MonoidalLeftAction B M] (F G : LeftLinearEnd B M) (Y : B) (m : M) :
    μₗ (F ⊗ G).toFunctor Y m =
      μₗ F.toFunctor Y (G.toFunctor.obj m) ≫ F.toFunctor.map (μₗ G.toFunctor Y m) := rfl
section AlphaAPI
variable {B M : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  [Category* M] [MonoidalLeftAction B M] (X Y : B) (m : M)
/-- The underlying functor of `alphaPlusObj B M X` is `actionLeft M X`. -/
lemma alphaPlusObj_toFunctor : (alphaPlusObj B M X).toFunctor = actionLeft M X := rfl

/-- Definitional unfolding of `alphaMinusObj` via `reverseBraiding B`. -/
lemma alphaMinusObj_def :
    alphaMinusObj B M X = @alphaPlusObj B M _ _ (reverseBraiding B) _ _ X := rfl

/-- Definitional unfolding of `alphaMinus` via `reverseBraiding B`. -/
lemma alphaMinus_def : alphaMinus B M = @alphaPlus B M _ _ (reverseBraiding B) _ _ := rfl

/-- Object action of `alphaPlusObj B M X`. -/
@[simp, grind =] lemma alphaPlusObj_obj : (alphaPlusObj B M X).toFunctor.obj m = X ⊙ₗ m := rfl

/-- Morphism action of `alphaPlusObj B M X`. -/
@[simp, grind =] lemma alphaPlusObj_map {n : M} (g : m ⟶ n) :
    (alphaPlusObj B M X).toFunctor.map g = X ⊴ₗ g := rfl

/-- Lax lineator $\mu_\ell$ of `alphaPlusObj B M X`. -/
@[simp, grind =] lemma alphaPlusObj_μₗ : μₗ (alphaPlusObj B M X).toFunctor Y m =
    (αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m ≫ (αₗ X Y m).hom := rfl

/-- Oplax lineator $\delta_\ell$ of `alphaPlusObj B M X`. -/
@[simp, grind =] lemma alphaPlusObj_δₗ : δₗ (alphaPlusObj B M X).toFunctor Y m =
    (αₗ X Y m).inv ≫ (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom := rfl

/-- Object evaluation of the positive $\alpha$-induction functor `alphaPlus B M`. -/
@[simp, grind =] lemma alphaPlus_obj : (alphaPlus B M).obj X = alphaPlusObj B M X := rfl

/-- Componentwise morphism evaluation of `alphaPlus B M`. -/
@[simp, grind =] lemma alphaPlus_map_app (f : X ⟶ Y) :
    ((alphaPlus B M).map f).hom.app m = f ⊵ₗ m := rfl

/-- Object action of `alphaMinusObj B M X`. -/
@[simp, grind =] lemma alphaMinusObj_obj : (alphaMinusObj B M X).toFunctor.obj m = X ⊙ₗ m := rfl

/-- Morphism action of `alphaMinusObj B M X`. -/
@[simp, grind =] lemma alphaMinusObj_map {m' : M} (g : m ⟶ m') :
    (alphaMinusObj B M X).toFunctor.map g = X ⊴ₗ g := rfl

/-- Lax lineator $\mu_\ell$ of `alphaMinusObj B M X`. -/
@[simp, grind =] lemma alphaMinusObj_μₗ : μₗ (alphaMinusObj B M X).toFunctor Y m =
    (αₗ Y X m).inv ≫ (β_ X Y).inv ⊵ₗ m ≫ (αₗ X Y m).hom := rfl

/-- Oplax lineator $\delta_\ell$ of `alphaMinusObj B M X`. -/
@[simp, grind =] lemma alphaMinusObj_δₗ : δₗ (alphaMinusObj B M X).toFunctor Y m =
    (αₗ X Y m).inv ≫ (β_ X Y).hom ⊵ₗ m ≫ (αₗ Y X m).hom := rfl

/-- Object evaluation of the negative $\alpha$-induction functor `alphaMinus B M`. -/
@[simp, grind =] lemma alphaMinus_obj : (alphaMinus B M).obj X = alphaMinusObj B M X := rfl

/-- Componentwise morphism evaluation of `alphaMinus B M`. -/
@[simp, grind =] lemma alphaMinus_map_app {X X' : B} (f : X ⟶ X') :
    ((alphaMinus B M).map f).hom.app m = f ⊵ₗ m := rfl

/-- Strong monoidal structure on positive $\alpha$-induction $\alpha^+_M$. -/
instance instMonoidalAlphaPlus : (alphaPlus B M).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso :=
      let e : (𝟙_ (LeftLinearEnd B M)).toFunctor ≅ ((alphaPlus B M).obj (𝟙_ B)).toFunctor :=
        { hom := { app := fun m ↦ (λₗ m).inv, naturality := fun {_ _} g ↦ by
                     dsimp [instMonoidalCategoryEnd, alphaPlus, alphaPlusObj,
                       actionLeft, curriedAction]
                     exact (actionUnitIso_inv_naturality g).symm },
          inv := { app := fun m ↦ (λₗ m).hom, naturality := fun {_ _} g ↦ by
                     dsimp [instMonoidalCategoryEnd, alphaPlus, alphaPlusObj,
                       actionLeft, curriedAction]
                     exact (actionUnitIso_hom_naturality g).symm },
          hom_inv_id := by ext m; simp, inv_hom_id := by ext m; simp }
      let _ : NatTrans.IsLeftLinear e.hom B := ⟨fun Y m ↦ by
        rw [end_tensorUnit_μₗ]
        dsimp +instances [e, alphaPlus, alphaPlusObj, actionLeft, curriedAction]
        simp only [id_comp, braiding_tensorUnit_right, comp_actionHomLeft]
        have hl' : (λ_ Y).inv ⊵ₗ m ≫ (αₗ (𝟙_ B) Y m).hom = (λₗ (Y ⊙ₗ m)).inv := by
          rw [← cancel_epi ((λ_ Y).hom ⊵ₗ m), hom_inv_actionHomLeft_assoc, leftUnitor_actionHom,
            assoc, Iso.hom_inv_id, comp_id]
        rw [assoc, rightUnitor_actionHom_assoc, hl']; simp [← actionHomRight_comp_assoc]⟩
      isoMk (F := 𝟙_ (LeftLinearEnd B M)) (G := (alphaPlus B M).obj (𝟙_ B)) e,
    μIso := fun X₁ X₂ ↦
      let e : ((alphaPlus B M).obj X₁ ⊗ (alphaPlus B M).obj X₂).toFunctor ≅
          ((alphaPlus B M).obj (X₁ ⊗ X₂)).toFunctor :=
        { hom := { app := fun m ↦ (αₗ X₁ X₂ m).inv, naturality := fun {_ _} g ↦ by
                     dsimp [instMonoidalCategoryEnd, alphaPlus, alphaPlusObj, actionLeft,
                       curriedAction]
                     rw [tensor_actionHomRight, Iso.inv_hom_id_assoc] },
          inv := { app := fun m ↦ (αₗ X₁ X₂ m).hom, naturality := fun {_ _} g ↦ by
                     dsimp [instMonoidalCategoryEnd, alphaPlus, alphaPlusObj, actionLeft,
                       curriedAction]
                     rw [tensor_actionHomRight]; simp },
          hom_inv_id := by ext m; simp, inv_hom_id := by ext m; simp }
      let _ : NatTrans.IsLeftLinear e.hom B := ⟨fun Y m ↦ by
        rw [end_tensorObj_μₗ]
        dsimp +instances [e, alphaPlus, alphaPlusObj, actionLeft, curriedAction]
        simp only [braiding_tensor_right_hom, comp_actionHomLeft, whiskerLeft_actionHomLeft,
          whiskerRight_actionHomLeft, actionHomRight_comp, assoc]
        rw [reassoc_of% (inv_assoc_act Y X₁ X₂ m), Iso.inv_hom_id_assoc,
          actionHomRight_inv_hom_assoc, reassoc_of% (hom_assoc_act X₁ Y X₂ m),
          Iso.inv_hom_id_assoc, inv_assoc_act X₁ X₂ Y m, Iso.inv_hom_id_assoc]⟩
      isoMk (F := (alphaPlus B M).obj X₁ ⊗ (alphaPlus B M).obj X₂)
        (G := (alphaPlus B M).obj (X₁ ⊗ X₂)) e,
    μIso_hom_natural_left := fun _ _ ↦ by
      ext m; dsimp [instMonoidalCategoryEnd, isoMk, homMk, alphaPlus, alphaPlusObj, actionLeft,
        curriedAction]; rw [whiskerRight_actionHomLeft]; simp,
    μIso_hom_natural_right := fun _ _ ↦ by
      ext m; dsimp [instMonoidalCategoryEnd, isoMk, homMk, alphaPlus, alphaPlusObj, actionLeft,
        curriedAction]; simp,
    associativity := fun X₁ X₂ X₃ ↦ by
      ext m; dsimp [instMonoidalCategoryEnd, isoMk, homMk, alphaPlus, alphaPlusObj, actionLeft,
        curriedAction]
      rw [id_comp, ← cancel_mono (αₗ X₁ (X₂ ⊗ X₃) m).hom,
        ← cancel_mono (X₁ ⊴ₗ (αₗ X₂ X₃ m).hom)]; simp,
    left_unitality := fun _ ↦ by
      ext m; dsimp [instMonoidalCategoryEnd, isoMk, homMk, alphaPlus, alphaPlusObj, actionLeft,
        curriedAction]; rw [leftUnitor_actionHom]; simp,
    right_unitality := fun _ ↦ by
      ext m; dsimp [instMonoidalCategoryEnd, isoMk, homMk, alphaPlus, alphaPlusObj, actionLeft,
        curriedAction]
      rw [rightUnitor_actionHom]; simp }

/-- Strong monoidal structure on negative $\alpha$-induction $\alpha^-_M$. -/
instance instMonoidalAlphaMinus : (alphaMinus B M).Monoidal := @instMonoidalAlphaPlus B M _ _
  (reverseBraiding B) _ _

/-- Componentwise evaluation of the lax unit morphism $\varepsilon$ of `alphaPlus B M`. -/
@[simp, grind =] lemma alphaPlus_ε_app : (ε (alphaPlus B M)).hom.app m = (λₗ[B] m).inv := rfl

/-- Componentwise evaluation of the oplax unit morphism $\eta$ of `alphaPlus B M`. -/
@[simp, grind =] lemma alphaPlus_η_app : (η (alphaPlus B M)).hom.app m = (λₗ[B] m).hom := rfl

/-- Componentwise evaluation of the lax tensor morphism $\mu$ of `alphaPlus B M`. -/
@[simp, grind =] lemma alphaPlus_μ_app : (μ (alphaPlus B M) X Y).hom.app m = (αₗ X Y m).inv := rfl

/-- Componentwise evaluation of the oplax tensor morphism $\delta$ of `alphaPlus B M`. -/
@[simp, grind =] lemma alphaPlus_δ_app : (δ (alphaPlus B M) X Y).hom.app m = (αₗ X Y m).hom := rfl

/-- Componentwise evaluation of the lax unit morphism $\varepsilon$ of `alphaMinus B M`. -/
@[simp, grind =] lemma alphaMinus_ε_app : (ε (alphaMinus B M)).hom.app m = (λₗ[B] m).inv := rfl

/-- Componentwise evaluation of the oplax unit morphism $\eta$ of `alphaMinus B M`. -/
@[simp, grind =] lemma alphaMinus_η_app : (η (alphaMinus B M)).hom.app m = (λₗ[B] m).hom := rfl

/-- Componentwise evaluation of the lax tensor morphism $\mu$ of `alphaMinus B M`. -/
@[simp, grind =] lemma alphaMinus_μ_app : (μ (alphaMinus B M) X Y).hom.app m = (αₗ X Y m).inv := rfl

/-- Componentwise evaluation of the oplax tensor morphism $\delta$ of `alphaMinus B M`. -/
@[simp, grind =] lemma alphaMinus_δ_app : (δ (alphaMinus B M) X Y).hom.app m = (αₗ X Y m).hom := rfl
end AlphaAPI
/-- Positive half-braiding commutor $\alpha^+_M(X) \otimes F \cong F \otimes \alpha^+_M(X)$. -/
def alphaPlusCommutor {B M : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    [Category* M] [MonoidalLeftAction B M] (X : B) (F : LeftLinearEnd B M) :
    (alphaPlus B M).obj X ⊗ F ≅ F ⊗ (alphaPlus B M).obj X :=
  let e : ((alphaPlus B M).obj X ⊗ F).toFunctor ≅ (F ⊗ (alphaPlus B M).obj X).toFunctor :=
    { hom := { app := fun m ↦ μₗ F.toFunctor X m,
               naturality := fun {_ _} g ↦ μₗ_naturality_right F.toFunctor X g },
      inv := { app := fun m ↦ δₗ F.toFunctor X m,
               naturality := fun {_ _} g ↦ δₗ_naturality_right F.toFunctor X g },
      hom_inv_id := by ext m; simp, inv_hom_id := by ext m; simp }
  let _ : NatTrans.IsLeftLinear e.hom B := ⟨fun Y m ↦ by
    rw [end_tensorObj_μₗ, end_tensorObj_μₗ]
    dsimp +instances [e, alphaPlus, alphaPlusObj, actionLeft, curriedAction]
    simp only [assoc]
    have ha₁' : X ⊴ₗ μₗ F.toFunctor Y m ≫ μₗ F.toFunctor X (Y ⊙ₗ m) =
        (αₗ X Y (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (X ⊗ Y) m ≫
          F.toFunctor.map (αₗ X Y m).hom := by
      rw [← cancel_epi (αₗ X Y (F.toFunctor.obj m)).hom, Iso.hom_inv_id_assoc,
        ← μₗ_associativity F.toFunctor X Y m]
    have ha₂' : Y ⊴ₗ μₗ F.toFunctor X m ≫ μₗ F.toFunctor Y (X ⊙ₗ m) =
        (αₗ Y X (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (Y ⊗ X) m ≫
          F.toFunctor.map (αₗ Y X m).hom := by
      rw [← cancel_epi (αₗ Y X (F.toFunctor.obj m)).hom, Iso.hom_inv_id_assoc,
        ← μₗ_associativity F.toFunctor Y X m]
    rw [ha₁', reassoc_of% ha₂']
    simp only [Iso.hom_inv_id_assoc, μₗ_naturality_left_assoc, ← F.toFunctor.map_comp]⟩
  isoMk (F := (alphaPlus B M).obj X ⊗ F) (G := F ⊗ (alphaPlus B M).obj X) e

/-- Negative half-braiding commutor $\alpha^-_M(X) \otimes F \cong F \otimes \alpha^-_M(X)$. -/
def alphaMinusCommutor {B M : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    [Category* M] [MonoidalLeftAction B M] (X : B) (F : LeftLinearEnd B M) :
    (alphaMinus B M).obj X ⊗ F ≅ F ⊗ (alphaMinus B M).obj X :=
  @alphaPlusCommutor B M _ _ (reverseBraiding B) _ _ X F
section AlphaCommutorAPI
variable {B M : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  [Category* M] [MonoidalLeftAction B M] (X Y : B) (F : LeftLinearEnd B M) (m : M)
/-- Definitional unfolding of `alphaMinusCommutor` via `reverseBraiding B`. -/
lemma alphaMinusCommutor_def :
    alphaMinusCommutor X F = @alphaPlusCommutor B M _ _ (reverseBraiding B) _ _ X F := rfl

/-- Componentwise evaluation of the forward morphism of `alphaPlusCommutor X F`. -/
@[simp, grind =] lemma alphaPlusCommutor_hom_app :
    (alphaPlusCommutor X F).hom.hom.app m = μₗ F.toFunctor X m := rfl

/-- Componentwise evaluation of the inverse morphism of `alphaPlusCommutor X F`. -/
@[simp, grind =] lemma alphaPlusCommutor_inv_app :
    (alphaPlusCommutor X F).inv.hom.app m = δₗ F.toFunctor X m := rfl

/-- Componentwise evaluation of the forward morphism of `alphaMinusCommutor X F`. -/
@[simp, grind =] lemma alphaMinusCommutor_hom_app :
    (alphaMinusCommutor X F).hom.hom.app m = μₗ F.toFunctor X m := rfl

/-- Componentwise evaluation of the inverse morphism of `alphaMinusCommutor X F`. -/
@[simp, grind =] lemma alphaMinusCommutor_inv_app :
    (alphaMinusCommutor X F).inv.hom.app m = δₗ F.toFunctor X m := rfl

/-- Naturality of `alphaPlusCommutor` in the module endofunctor variable `F`. -/
@[reassoc] theorem alphaPlusCommutor_naturality {F G : LeftLinearEnd B M} (τ : F ⟶ G) :
    ((alphaPlus B M).obj X ◁ τ) ≫ (alphaPlusCommutor X G).hom =
      (alphaPlusCommutor X F).hom ≫ (τ ▷ (alphaPlus B M).obj X) := by
  ext m; exact (NatTrans.IsLeftLinear.μₗ_comp_app τ.hom X m).symm

/-- Naturality of `alphaPlusCommutor` in the acting braided object `X : B`. -/
@[reassoc] theorem alphaPlusCommutor_naturality_left {X Y : B} (f : X ⟶ Y) :
    ((alphaPlus B M).map f ▷ F) ≫ (alphaPlusCommutor Y F).hom =
      (alphaPlusCommutor X F).hom ≫ (F ◁ (alphaPlus B M).map f) := by
  ext m; exact μₗ_naturality_left F.toFunctor f m

/-- Naturality of `(alphaMinusCommutor X _).inv` in the module endofunctor variable `F`. -/
@[reassoc] theorem alphaMinusCommutor_naturality_inv {F G : LeftLinearEnd B M} (τ : F ⟶ G) :
    (τ ▷ (alphaMinus B M).obj X) ≫ (alphaMinusCommutor X G).inv =
      (alphaMinusCommutor X F).inv ≫ ((alphaMinus B M).obj X ◁ τ) := by
  ext m; exact NatTrans.IsLeftLinear.app_comp_δₗ τ.hom X m

/-- Naturality of `alphaMinusCommutor` in the acting braided object `X : B`. -/
@[reassoc] theorem alphaMinusCommutor_naturality_left {X Y : B} (f : X ⟶ Y) :
    ((alphaMinus B M).map f ▷ F) ≫ (alphaMinusCommutor Y F).hom =
      (alphaMinusCommutor X F).hom ≫ (F ◁ (alphaMinus B M).map f) := by
  ext m; exact μₗ_naturality_left F.toFunctor f m

/-- Self-evaluation of `alphaPlusCommutor` on $\alpha^+_M(Y)$. -/
theorem alphaPlusCommutor_alphaPlus_hom : (alphaPlusCommutor X ((alphaPlus B M).obj Y)).hom =
    μ (alphaPlus B M) X Y ≫ (alphaPlus B M).map (β_ X Y).hom ≫ δ (alphaPlus B M) Y X := by
  ext m; rw [comp_hom_app, comp_hom_app]; simp

/-- Self-evaluation of `(alphaMinusCommutor Y _).inv` on $\alpha^-_M(X)$. -/
theorem alphaMinusCommutor_alphaMinus_inv : (alphaMinusCommutor Y ((alphaMinus B M).obj X)).inv =
    μ (alphaMinus B M) X Y ≫ (alphaMinus B M).map (β_ X Y).hom ≫ δ (alphaMinus B M) Y X := by
  ext m; rw [comp_hom_app, comp_hom_app]; simp

/-- Mutual inversion between positive and negative $\alpha$-induction commutors. -/
theorem alphaPlusCommutor_alphaMinus_eq_inv : (alphaPlusCommutor X ((alphaMinus B M).obj Y)).hom =
    (alphaMinusCommutor Y ((alphaPlus B M).obj X)).inv := by ext m; simp
end AlphaCommutorAPI
end AlphaInduction
/-! ### Braided Autoequivalences, Picard Representation, and Regular Module Invertibility -/
/-- Bundled braided strong monoidal autoequivalence of a braided monoidal category `B`. -/
structure BraidedAutoequiv (B : Type*) [Category* B] [MonoidalCategory B] [BraidedCategory B] where
  /-- Underlying endofunctor of `B`. -/
  functor : B ⥤ B
  /-- Categorical equivalence witness on `functor`. -/
  [isEquivalence : functor.IsEquivalence]
  /-- Braided strong monoidal structure on `functor`. -/
  [braided : functor.Braided]
attribute [instance] BraidedAutoequiv.isEquivalence BraidedAutoequiv.braided
namespace BraidedAutoequiv
variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
/-- Morphisms in `BraidedAutoequiv B`: monoidal natural transformations between autoequivalences. -/
structure Hom (σ₁ σ₂ : BraidedAutoequiv B) where
  /-- Underlying natural transformation. -/
  hom : σ₁.functor ⟶ σ₂.functor
  /-- Monoidality of `hom`. -/
  [isMonoidal : NatTrans.IsMonoidal hom]
attribute [instance] Hom.isMonoidal
/-- Extensionality for morphisms in `BraidedAutoequiv.Hom`. -/
@[ext] lemma Hom.ext {σ₁ σ₂ : BraidedAutoequiv B} {α β : Hom σ₁ σ₂}
    (h : ∀ X : B, α.hom.app X = β.hom.app X) : α = β := by cases α; cases β; congr 1; ext X; apply h

/-- Category structure on `BraidedAutoequiv B`. -/
instance instCategory : Category (BraidedAutoequiv B) where
  Hom := Hom; id σ := { hom := 𝟙 σ.functor }; comp α β := { hom := α.hom ≫ β.hom }
variable {σ₁ σ₂ σ₃ : BraidedAutoequiv B}
/-- Componentwise extensionality for morphisms in `BraidedAutoequiv B`. -/
@[ext] lemma hom_ext {α β : σ₁ ⟶ σ₂} (h : ∀ X : B, α.hom.app X = β.hom.app X) : α = β := Hom.ext h

/-- The underlying natural transformation of an identity morphism in `BraidedAutoequiv B`. -/
@[simp] lemma id_hom (σ : BraidedAutoequiv B) : Hom.hom (𝟙 σ) = 𝟙 σ.functor := rfl

/-- The underlying natural transformation of a composition in `BraidedAutoequiv B`. -/
@[reassoc, simp] lemma comp_hom (α : σ₁ ⟶ σ₂) (β : σ₂ ⟶ σ₃) :
    Hom.hom (α ≫ β) = α.hom ≫ β.hom := rfl

variable (B) in /-- Identity braided strong monoidal autoequivalence of `B`. -/
def refl : BraidedAutoequiv B := { functor := 𝟭 B }

/-- Definitional unfolding of `BraidedAutoequiv.refl`. -/
lemma refl_def : refl B = { functor := 𝟭 B } := rfl

/-- The underlying functor of `BraidedAutoequiv.refl B` is `𝟭 B`. -/
@[simp, grind =] lemma refl_functor : (refl B).functor = 𝟭 B := rfl
section MkIso
variable (e : σ₁.functor ≅ σ₂.functor) [NatTrans.IsMonoidal e.hom]
/-- Construct an isomorphism in `BraidedAutoequiv B` from a monoidal natural isomorphism. -/
def mkIso : σ₁ ≅ σ₂ := ⟨{ hom := e.hom }, { hom := e.inv }, by ext X; simp, by ext X; simp⟩

/-- Definitional unfolding of `BraidedAutoequiv.mkIso`. -/
lemma mkIso_def :
    mkIso e = ⟨{ hom := e.hom }, { hom := e.inv }, by ext X; simp, by ext X; simp⟩ := rfl

/-- Underlying forward natural transformation of `BraidedAutoequiv.mkIso e`. -/
@[simp, grind =] lemma mkIso_hom_hom : (mkIso e).hom.hom = e.hom := rfl

/-- Underlying inverse natural transformation of `BraidedAutoequiv.mkIso e`. -/
@[simp, grind =] lemma mkIso_inv_hom : (mkIso e).inv.hom = e.inv := rfl
end MkIso
variable (σ₁ σ₂)
/-- Composition of braided strong monoidal autoequivalences (`σ₁` followed by `σ₂`). -/
def comp : BraidedAutoequiv B := { functor := σ₁.functor ⋙ σ₂.functor }

/-- Definitional unfolding of `BraidedAutoequiv.comp`. -/
lemma comp_def : σ₁.comp σ₂ = { functor := σ₁.functor ⋙ σ₂.functor } := rfl

/-- The underlying functor of `σ₁.comp σ₂` is `σ₁.functor ⋙ σ₂.functor`. -/
@[simp, grind =] lemma comp_functor : (σ₁.comp σ₂).functor = σ₁.functor ⋙ σ₂.functor := rfl
end BraidedAutoequiv
section BraidedEquivalence
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} E] [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D]
  [BraidedCategory D] [MonoidalCategory E] [BraidedCategory E]
variable (C D) in /-- Braided strong monoidal equivalence relation between `C` and `D`. -/
def IsBraidedMonoidalEquiv : Prop := ∃ (F : C ⥤ D) (_ : F.Braided), F.IsEquivalence

variable (C D) in
/-- Definitional characterization of `IsBraidedMonoidalEquiv`. -/
@[simp, grind =] lemma isBraidedMonoidalEquiv_iff :
    IsBraidedMonoidalEquiv C D ↔ ∃ (F : C ⥤ D) (_ : F.Braided), F.IsEquivalence := Iff.rfl

variable (C) in /-- Reflexivity of `IsBraidedMonoidalEquiv`. -/
theorem IsBraidedMonoidalEquiv.refl : IsBraidedMonoidalEquiv C C :=
  ⟨𝟭 C, inferInstance, inferInstance⟩

/-- Symmetry of `IsBraidedMonoidalEquiv` via `Adjunction.μ_comp_map_braiding_hom`. -/
theorem IsBraidedMonoidalEquiv.symm (hCD : IsBraidedMonoidalEquiv C D) :
    IsBraidedMonoidalEquiv D C := by
  rcases hCD with ⟨F, hBr, hEqv⟩; let _ := hBr; let _ := hEqv; let e := F.asEquivalence
  let _ : e.functor.Braided := hBr; let _ : e.inverse.Monoidal := e.inverseMonoidal
  have _ : e.toAdjunction.IsMonoidal := { leftAdjoint_ε := rfl, leftAdjoint_μ := fun _ _ ↦ rfl }
  exact ⟨e.inverse, ⟨e.toAdjunction.μ_comp_map_braiding_hom fun _ _ ↦ by simp⟩,
    e.isEquivalence_inverse⟩

/-- Transitivity of `IsBraidedMonoidalEquiv`. -/
theorem IsBraidedMonoidalEquiv.trans (hCD : IsBraidedMonoidalEquiv C D)
    (hDE : IsBraidedMonoidalEquiv D E) : IsBraidedMonoidalEquiv C E :=
  let ⟨F, hFB, hFE⟩ := hCD; let ⟨G, hGB, hGE⟩ := hDE
  let _ := hFB; let _ := hFE; let _ := hGB; let _ := hGE; ⟨F ⋙ G, inferInstance, inferInstance⟩

/-- Every object of `BraidedAutoequiv C` witnesses `IsBraidedMonoidalEquiv C C`. -/
theorem BraidedAutoequiv.isBraidedMonoidalEquiv (σ : BraidedAutoequiv C) :
    IsBraidedMonoidalEquiv C C := ⟨σ.functor, σ.braided, σ.isEquivalence⟩
end BraidedEquivalence
section CompInvMonoidal
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
/-- Natural isomorphism `F ⋙ H.inv ≅ G` induced by `i : F ≅ G ⋙ H` for an equivalence `H`. -/
noncomputable def compInvIso {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} [H.IsEquivalence]
    (i : F ≅ G ⋙ H) : F ⋙ H.inv ≅ G := Functor.isoWhiskerRight i H.inv ≪≫
  Functor.associator G H H.inv ≪≫
    Functor.isoWhiskerLeft G (H.asEquivalence.unitIso.symm : H ⋙ H.inv ≅ 𝟭 D) ≪≫ G.rightUnitor

/-- Definitional unfolding of `compInvIso`. -/
lemma compInvIso_def {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} [H.IsEquivalence] (i : F ≅ G ⋙ H) :
    compInvIso i = Functor.isoWhiskerRight i H.inv ≪≫ Functor.associator G H H.inv ≪≫
      Functor.isoWhiskerLeft G H.asEquivalence.unitIso.symm ≪≫ G.rightUnitor := rfl

/-- Componentwise evaluation of the forward morphism of `compInvIso i`. -/
@[simp, grind =] lemma compInvIso_hom_app {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} [H.IsEquivalence]
    (i : F ≅ G ⋙ H) (X : C) : (compInvIso i).hom.app X = H.inv.map (i.hom.app X) ≫
      H.asEquivalence.unitIso.symm.hom.app (G.obj X) := by
  rw [compInvIso_def]; simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, id_comp]
  exact congrArg (H.inv.map (i.hom.app X) ≫ ·) (comp_id _)

/-- Monoidality of `compInvIso i` when `F`, `G`, `H`, and `i` are monoidal. -/
theorem isMonoidal_compInvIso [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} [F.Monoidal] [G.Monoidal] [H.Monoidal] [H.IsEquivalence]
    (i : F ≅ G ⋙ H) [NatTrans.IsMonoidal i.hom] :
    let _ : H.asEquivalence.functor.Monoidal := inferInstanceAs H.Monoidal
    let _ : H.inv.Monoidal := H.asEquivalence.inverseMonoidal
    NatTrans.IsMonoidal (compInvIso i).hom := by
  let _ : H.asEquivalence.functor.Monoidal := inferInstanceAs H.Monoidal
  let _ : H.inv.Monoidal := H.asEquivalence.inverseMonoidal
  let _ : H.asEquivalence.inverse.Monoidal := H.asEquivalence.inverseMonoidal
  have _ : H.asEquivalence.IsMonoidal := inferInstance
  let uIso : 𝟭 D ≅ H ⋙ H.inv := H.asEquivalence.unitIso
  have _ : NatTrans.IsMonoidal uIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal H.asEquivalence.unit)
  have _ : NatTrans.IsMonoidal (Functor.isoWhiskerLeft G uIso.symm).hom := by
    rw [Functor.isoWhiskerLeft_hom, Iso.symm_hom]; infer_instance
  have _ : NatTrans.IsMonoidal (Functor.isoWhiskerRight i H.inv).hom := by
    rw [Functor.isoWhiskerRight_hom]; infer_instance
  rw [compInvIso_def, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]; infer_instance

private noncomputable def isoCompFromInv {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} [H.IsEquivalence]
    (i : F ⋙ H.inv ≅ G) : F ≅ G ⋙ H := F.rightUnitor.symm ≪≫
  Functor.isoWhiskerLeft F (H.asEquivalence.counitIso.symm : 𝟭 E ≅ H.inv ⋙ H) ≪≫
    (Functor.associator F H.inv H).symm ≪≫ Functor.isoWhiskerRight i H

private lemma isMonoidal_isoCompFromInv [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalCategory E] {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} [F.Monoidal] [G.Monoidal] [H.Monoidal]
    [H.IsEquivalence] (i : F ⋙ H.inv ≅ G)
    (hi :
      let _ : H.asEquivalence.functor.Monoidal := inferInstanceAs H.Monoidal
      let _ : H.inv.Monoidal := H.asEquivalence.inverseMonoidal
      NatTrans.IsMonoidal i.hom) :
    NatTrans.IsMonoidal (isoCompFromInv i).hom := by
  let _ : H.asEquivalence.functor.Monoidal := inferInstanceAs H.Monoidal
  let _ : H.inv.Monoidal := H.asEquivalence.inverseMonoidal
  let _ : H.asEquivalence.inverse.Monoidal := H.asEquivalence.inverseMonoidal
  have _ : H.asEquivalence.IsMonoidal := inferInstance
  have _ : NatTrans.IsMonoidal i.hom := hi
  let cIso : H.inv ⋙ H ≅ 𝟭 E := H.asEquivalence.counitIso
  have _ : NatTrans.IsMonoidal cIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal H.asEquivalence.counit)
  have _ : NatTrans.IsMonoidal F.rightUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal F.rightUnitor.inv)
  have _ : NatTrans.IsMonoidal (Functor.associator F H.inv H).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.associator F H.inv H).inv)
  have _ : NatTrans.IsMonoidal (Functor.isoWhiskerLeft F cIso.symm).hom := by
    rw [Functor.isoWhiskerLeft_hom, Iso.symm_hom]; infer_instance
  have _ : NatTrans.IsMonoidal (Functor.isoWhiskerRight i H).hom := by
    rw [Functor.isoWhiskerRight_hom]; infer_instance
  change NatTrans.IsMonoidal (F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F cIso.symm ≪≫
    (Functor.associator F H.inv H).symm ≪≫ Functor.isoWhiskerRight i H).hom
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]; infer_instance
end CompInvMonoidal
section PicardRepresentation
/-- Mixin predicate that both $\alpha^+_M$ and $\alpha^-_M$ are categorical equivalences. -/
class IsAlphaInvertibleModule (B M : Type*) [Category* B] [MonoidalCategory B]
    [BraidedCategory B] [Category* M] [MonoidalLeftAction B M] : Prop where
  /-- Positive $\alpha$-induction is a categorical equivalence. -/
  isEquivalence_alphaPlus : Nonempty (alphaPlus B M).IsEquivalence
  /-- Negative $\alpha$-induction is a categorical equivalence. -/
  isEquivalence_alphaMinus : Nonempty (alphaMinus B M).IsEquivalence
variable {B M : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  [Category* M] [MonoidalLeftAction B M]
variable (B M) in
/-- Definitional characterization of `IsAlphaInvertibleModule`. -/
@[simp, grind =] lemma isAlphaInvertibleModule_iff : IsAlphaInvertibleModule B M ↔
    (alphaPlus B M).IsEquivalence ∧ (alphaMinus B M).IsEquivalence :=
  ⟨fun h ↦ ⟨h.1.some, h.2.some⟩, fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁⟩, ⟨h₂⟩⟩⟩

/-- Positive $\alpha$-induction equivalence instance extracted from `IsAlphaInvertibleModule`. -/
instance instIsEquivalenceAlphaPlusOfIsAlphaInvertible [h : IsAlphaInvertibleModule B M] :
    (alphaPlus B M).IsEquivalence := h.isEquivalence_alphaPlus.some

/-- Negative $\alpha$-induction equivalence instance extracted from `IsAlphaInvertibleModule`. -/
instance instIsEquivalenceAlphaMinusOfIsAlphaInvertible [h : IsAlphaInvertibleModule B M] :
    (alphaMinus B M).IsEquivalence := h.isEquivalence_alphaMinus.some
variable (B M)
/-- Braided strong monoidal structure on $\alpha^+_M \ggg (\alpha^-_M)^{-1}$. -/
@[instance_reducible] noncomputable def alphaPlusCompInvBraided [(alphaMinus B M).IsEquivalence] :
    (alphaPlus B M ⋙ (alphaMinus B M).inv).Braided :=
  let _ : (alphaMinus B M).asEquivalence.functor.Monoidal :=
    inferInstanceAs (alphaMinus B M).Monoidal
  let _ : (alphaMinus B M).inv.Monoidal := (alphaMinus B M).asEquivalence.inverseMonoidal
  { braided := fun X Y ↦ by
      let ap := alphaPlus B M; let am := alphaMinus B M; let P := ap ⋙ am.inv
      let e := am.asEquivalence
      let _ : e.inverse.Monoidal := e.inverseMonoidal
      have _ : e.IsMonoidal := inferInstance
      let cIso (Z : B) : am.obj (P.obj Z) ≅ ap.obj Z := e.counitIso.app (ap.obj Z)
      apply am.map_injective; rw [← cancel_mono (cIso (Y ⊗ X)).hom]
      have hcomp_μ (A D : B) : am.map (μ P A D) ≫ (cIso (A ⊗ D)).hom =
          δ am (P.obj A) (P.obj D) ≫ ((cIso A).hom ⊗ₘ (cIso D).hom) ≫ μ ap A D := by
        have hnat : am.map (am.inv.map (μ ap A D)) ≫ (cIso (A ⊗ D)).hom =
            e.counitIso.hom.app (ap.obj A ⊗ ap.obj D) ≫ μ ap A D :=
          e.counitIso.hom.naturality (μ ap A D)
        have hμ : am.map (μ am.inv (ap.obj A) (ap.obj D)) ≫
            e.counitIso.hom.app (ap.obj A ⊗ ap.obj D) =
            δ am (P.obj A) (P.obj D) ≫ ((cIso A).hom ⊗ₘ (cIso D).hom) :=
          Equivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor e (ap.obj A) (ap.obj D)
        rw [comp_μ, am.map_comp, assoc, hnat, ← assoc, hμ, assoc]
      have hL : am.map (μ P X Y ≫ P.map (β_ X Y).hom) ≫ (cIso (Y ⊗ X)).hom =
          δ am (P.obj X) (P.obj Y) ≫ ((cIso X).hom ⊗ₘ (cIso Y).hom) ≫
            (alphaPlusCommutor X (ap.obj Y)).hom ≫ μ ap Y X := by
        have hnat : am.map (P.map (β_ X Y).hom) ≫ (cIso (Y ⊗ X)).hom =
            (cIso (X ⊗ Y)).hom ≫ ap.map (β_ X Y).hom :=
          e.counitIso.hom.naturality (ap.map (β_ X Y).hom)
        rw [am.map_comp, assoc, hnat, ← assoc, hcomp_μ X Y, assoc, assoc]; congr 2
        rw [alphaPlusCommutor_alphaPlus_hom X Y, assoc, assoc, Functor.Monoidal.δ_μ, comp_id]
      have hR : am.map ((β_ (P.obj X) (P.obj Y)).hom ≫ μ P Y X) ≫ (cIso (Y ⊗ X)).hom =
          δ am (P.obj X) (P.obj Y) ≫ (alphaMinusCommutor (P.obj Y) (am.obj (P.obj X))).inv ≫
            ((cIso Y).hom ⊗ₘ (cIso X).hom) ≫ μ ap Y X := by
        rw [am.map_comp, assoc, hcomp_μ Y X, ← assoc,
          show am.map (β_ (P.obj X) (P.obj Y)).hom ≫ δ am (P.obj Y) (P.obj X) =
            δ am (P.obj X) (P.obj Y) ≫ (alphaMinusCommutor (P.obj Y) (am.obj (P.obj X))).inv by
            rw [alphaMinusCommutor_alphaMinus_inv (P.obj X) (P.obj Y), Functor.Monoidal.δ_μ_assoc],
          assoc]
      have hconj : (alphaMinusCommutor (P.obj Y) (am.obj (P.obj X))).inv ≫
            ((cIso Y).hom ⊗ₘ (cIso X).hom) =
          ((cIso X).hom ⊗ₘ (cIso Y).hom) ≫ (alphaPlusCommutor X (ap.obj Y)).hom := by
        rw [tensorHom_def', ← assoc, ← alphaMinusCommutor_naturality_inv (P.obj Y) (cIso X).hom,
          assoc, ← alphaPlusCommutor_alphaMinus_eq_inv X (P.obj Y),
          ← alphaPlusCommutor_naturality X (cIso Y).hom, ← assoc, ← tensorHom_def]
      rw [hL, hR]; congr 1; rw [← assoc, ← hconj, assoc] }

/-- Canonical Picard braided autoequivalence $(\alpha^-_M)^{-1} \circ \alpha^+_M$ of `B`. -/
noncomputable def picardBraidedAutoequiv [IsAlphaInvertibleModule B M] : BraidedAutoequiv B :=
  let _ := alphaPlusCompInvBraided B M; { functor := alphaPlus B M ⋙ (alphaMinus B M).inv }

/-- Definitional unfolding of `picardBraidedAutoequiv`. -/
lemma picardBraidedAutoequiv_def [IsAlphaInvertibleModule B M] :
    picardBraidedAutoequiv B M = @BraidedAutoequiv.mk B _ _ _ (alphaPlus B M ⋙ (alphaMinus B M).inv)
      inferInstance (alphaPlusCompInvBraided B M) := rfl

/-- The underlying functor of `picardBraidedAutoequiv B M`. -/
@[simp, grind =] lemma picardBraidedAutoequiv_functor [IsAlphaInvertibleModule B M] :
    (picardBraidedAutoequiv B M).functor = alphaPlus B M ⋙ (alphaMinus B M).inv := rfl

/-- Predicate that `M` represents `σ` via $\alpha^+_M \cong \sigma \ggg \alpha^-_M$. -/
def RepresentsBraidedAutoequiv (σ : BraidedAutoequiv B) : Prop :=
  ∃ e : alphaPlus B M ≅ σ.functor ⋙ alphaMinus B M, NatTrans.IsMonoidal e.hom

/-- Definitional characterization of `RepresentsBraidedAutoequiv`. -/
@[simp, grind =] lemma representsBraidedAutoequiv_iff (σ : BraidedAutoequiv B) :
    RepresentsBraidedAutoequiv B M σ ↔
      ∃ e : alphaPlus B M ≅ σ.functor ⋙ alphaMinus B M, NatTrans.IsMonoidal e.hom := Iff.rfl

/-- Every $\alpha$-invertible `M` represents `picardBraidedAutoequiv B M`. -/
theorem representsBraidedAutoequiv_picardBraidedAutoequiv [IsAlphaInvertibleModule B M] :
    RepresentsBraidedAutoequiv B M (picardBraidedAutoequiv B M) := by
  let _ : (alphaMinus B M).asEquivalence.functor.Monoidal :=
    inferInstanceAs (alphaMinus B M).Monoidal
  let _ : (alphaMinus B M).inv.Monoidal := (alphaMinus B M).asEquivalence.inverseMonoidal
  let i : alphaPlus B M ⋙ (alphaMinus B M).inv ≅ (picardBraidedAutoequiv B M).functor := Iso.refl _
  have hi : NatTrans.IsMonoidal i.hom :=
    { unit := comp_id _, tensor := fun X Y ↦ by
        have ht : (i.hom.app X ⊗ₘ i.hom.app Y) = 𝟙 _ := id_tensorHom_id _ _
        dsimp +instances only [i, picardBraidedAutoequiv] at ht ⊢
        change _ ≫ 𝟙 _ = _ ≫ _; rw [comp_id, ht, id_comp]; rfl }
  exact ⟨isoCompFromInv i, isMonoidal_isoCompFromInv i hi⟩
section IsoAPI
variable {B M} [IsAlphaInvertibleModule B M] (σ : BraidedAutoequiv B)
  (e : alphaPlus B M ≅ σ.functor ⋙ alphaMinus B M) [NatTrans.IsMonoidal e.hom]
/-- Induced isomorphism `picardBraidedAutoequiv B M ≅ σ` in `BraidedAutoequiv B`. -/
noncomputable def picardBraidedAutoequivIso : picardBraidedAutoequiv B M ≅ σ :=
  @BraidedAutoequiv.mkIso B _ _ _ (picardBraidedAutoequiv B M) σ (compInvIso e)
    (by have hm := isMonoidal_compInvIso e; exact { unit := hm.unit, tensor := hm.tensor })

/-- Definitional unfolding of `picardBraidedAutoequivIso`. -/
lemma picardBraidedAutoequivIso_def :
    picardBraidedAutoequivIso σ e = @BraidedAutoequiv.mkIso B _ _ _ (picardBraidedAutoequiv B M) σ
      (compInvIso e) (by have hm := isMonoidal_compInvIso e; exact ⟨hm.unit, hm.tensor⟩) := rfl

/-- Underlying forward natural transformation of `picardBraidedAutoequivIso σ e`. -/
@[simp, grind =] lemma picardBraidedAutoequivIso_hom_hom :
    (picardBraidedAutoequivIso σ e).hom.hom = (compInvIso e).hom := rfl

/-- Underlying inverse natural transformation of `picardBraidedAutoequivIso σ e`. -/
@[simp, grind =] lemma picardBraidedAutoequivIso_inv_hom :
    (picardBraidedAutoequivIso σ e).inv.hom = (compInvIso e).inv := rfl
end IsoAPI
/-- `M` represents `σ` iff `picardBraidedAutoequiv B M ≅ σ` is nonempty in `BraidedAutoequiv B`. -/
theorem representsBraidedAutoequiv_iff_nonempty_iso [IsAlphaInvertibleModule B M]
    (σ : BraidedAutoequiv B) : RepresentsBraidedAutoequiv B M σ ↔
      Nonempty (picardBraidedAutoequiv B M ≅ σ) := by
  refine ⟨fun ⟨e, _⟩ ↦ ⟨picardBraidedAutoequivIso σ e⟩, fun ⟨iso⟩ ↦ ?_⟩
  let _ : (alphaMinus B M).asEquivalence.functor.Monoidal :=
    inferInstanceAs (alphaMinus B M).Monoidal
  let _ : (alphaMinus B M).inv.Monoidal := (alphaMinus B M).asEquivalence.inverseMonoidal
  let eFun : alphaPlus B M ⋙ (alphaMinus B M).inv ≅ σ.functor :=
    ⟨iso.hom.hom, iso.inv.hom, congrArg BraidedAutoequiv.Hom.hom iso.hom_inv_id,
      congrArg BraidedAutoequiv.Hom.hom iso.inv_hom_id⟩
  have he : NatTrans.IsMonoidal eFun.hom := ⟨iso.hom.isMonoidal.unit, iso.hom.isMonoidal.tensor⟩
  exact ⟨isoCompFromInv eFun, isMonoidal_isoCompFromInv eFun he⟩
end PicardRepresentation
section RegularModule
private theorem isEquivalence_alphaPlus_self (B : Type*) [Category* B] [MonoidalCategory B]
    [BraidedCategory B] : (alphaPlus B B).IsEquivalence := by
  let evalU : LeftLinearEnd B B ⥤ B := { obj := fun F ↦ F.1.obj (𝟙_ B), map := fun τ ↦ τ.1.app _ }
  let cComp (F : LeftLinearEnd B B) (m : B) : F.toFunctor.obj (𝟙_ B) ⊗ m ≅ F.toFunctor.obj m :=
    (β_ m (F.toFunctor.obj (𝟙_ B))).symm ≪≫ Functor.LeftLinear.μₗIso F.toFunctor m (𝟙_ B) ≪≫
      F.toFunctor.mapIso (ρ_ m)
  have hcNat (F : LeftLinearEnd B B) {m m' : B} (g : m ⟶ m') :
      (F.toFunctor.obj (𝟙_ B) ◁ g) ≫ (cComp F m').hom = (cComp F m).hom ≫ F.toFunctor.map g := by
    dsimp only [cComp, Iso.trans_hom, Iso.symm_hom, Functor.LeftLinear.μₗIso, Functor.mapIso_hom]
    have hμ := μₗ_naturality_left F.toFunctor g (𝟙_ B)
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft] at hμ
    rw [assoc, assoc, braiding_inv_naturality_right_assoc, reassoc_of% hμ, ← F.toFunctor.map_comp,
      rightUnitor_naturality, F.toFunctor.map_comp]
  let cNat (F : LeftLinearEnd B B) :
      ((alphaPlus B B).obj (F.toFunctor.obj (𝟙_ B))).toFunctor ≅ F.toFunctor :=
    { hom := { app := fun m ↦ (cComp F m).hom, naturality := fun {_ _} g ↦ by
                 dsimp +instances [alphaPlus, alphaPlusObj, actionLeft, curriedAction,
                   selfLeftAction]; exact hcNat F g },
      inv := { app := fun m ↦ (cComp F m).inv, naturality := fun {_ _} g ↦ by
                 dsimp +instances [alphaPlus, alphaPlusObj, actionLeft, curriedAction,
                   selfLeftAction]; rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, hcNat F g] },
      hom_inv_id := by ext m; exact (cComp F m).hom_inv_id,
      inv_hom_id := by ext m; exact (cComp F m).inv_hom_id }
  have hcLin (F : LeftLinearEnd B B) : NatTrans.IsLeftLinear (cNat F).hom B := ⟨fun Y m ↦ by
    let G := F.toFunctor
    dsimp +instances [cNat, cComp, G, alphaPlus, alphaPlusObj, actionLeft, curriedAction,
      selfLeftAction, Iso.trans_hom, Iso.symm_hom, Functor.LeftLinear.μₗIso, Functor.mapIso_hom]
    simp only [braiding_tensor_left_inv, assoc]; rw [Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, id_comp, Iso.inv_hom_id_assoc]
    have hassoc := μₗ_associativity G Y m (𝟙_ B)
    simp only [selfLeftAction_actionObj, selfLeftAction_actionAssocIso,
      selfLeftAction_actionHomRight] at hassoc
    have hassoc' : (α_ Y m (G.obj (𝟙_ B))).inv ≫ μₗ G (Y ⊗ m) (𝟙_ B) =
        Y ◁ μₗ G m (𝟙_ B) ≫ μₗ G Y (m ⊗ 𝟙_ B) ≫ G.map (α_ Y m (𝟙_ B)).inv := by
      rw [← cancel_mono (G.map (α_ Y m (𝟙_ B)).hom), assoc, hassoc, assoc, assoc, ← G.map_comp,
        Iso.inv_hom_id, G.map_id, comp_id, Iso.inv_hom_id_assoc]
    have hnat := μₗ_naturality_right G Y (ρ_ m).hom
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight] at hnat
    rw [reassoc_of% hassoc', ← G.map_comp,
      show (α_ Y m (𝟙_ B)).inv ≫ (ρ_ (Y ⊗ m)).hom = Y ◁ (ρ_ m).hom by monoidal, ← hnat,
      whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]⟩
  exact (Equivalence.mk (alphaPlus B B) evalU
    (NatIso.ofComponents (fun X ↦ (ρ_ X).symm) fun f ↦ rightUnitor_inv_naturality f)
    (NatIso.ofComponents (fun F ↦ let _ := hcLin F
        LeftLinearFunctor.isoMk (F := (evalU ⋙ alphaPlus B B).obj F) (G := F) (cNat F))
      fun τ ↦ by
        ext m; change τ.hom.app (𝟙_ B) ▷ m ≫ (cComp _ m).hom = (cComp _ m).hom ≫ τ.hom.app m
        dsimp only [cComp, Iso.trans_hom, Iso.symm_hom, Functor.LeftLinear.μₗIso,
          Functor.mapIso_hom]
        have hlin := NatTrans.IsLeftLinear.μₗ_comp_app τ.hom m (𝟙_ B)
        simp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight] at hlin
        rw [assoc, assoc, braiding_inv_naturality_left_assoc, ← reassoc_of% hlin,
          ← τ.hom.naturality])).isEquivalence_functor

/-- Regular left `B`-module category `B` is unconditionally $\alpha$-invertible. -/
instance isAlphaInvertibleModule_self (B : Type*) [Category* B] [MonoidalCategory B]
    [BraidedCategory B] : IsAlphaInvertibleModule B B :=
  ⟨⟨isEquivalence_alphaPlus_self B⟩, ⟨@isEquivalence_alphaPlus_self B _ _ (reverseBraiding B)⟩⟩

/-- Over any symmetric monoidal category `S`, every `M` represents `BraidedAutoequiv.refl S`. -/
theorem representsBraidedAutoequiv_of_symmetric (S M : Type*) [Category* S] [MonoidalCategory S]
    [SymmetricCategory S] [Category* M] [MonoidalLeftAction S M] :
    RepresentsBraidedAutoequiv S M (BraidedAutoequiv.refl S) := by
  dsimp +instances only [RepresentsBraidedAutoequiv, BraidedAutoequiv.refl, alphaMinus,
    instMonoidalAlphaMinus]; rw [SymmetricCategory.reverseBraiding_eq S]
  exact ⟨(alphaPlus S M).leftUnitor.symm,
    inferInstanceAs (NatTrans.IsMonoidal (alphaPlus S M).leftUnitor.inv)⟩
end RegularModule
/-! ### Domain-Authentic Nontrivial Witnesses -/
section NontrivialWitnesses
@[instance_reducible] private def trivialLeftAction (B M : Type*) [Category* B]
    [MonoidalCategory B] [Category* M] : MonoidalLeftAction B M where
  actionObj _ m := m; actionHomLeft _ m := 𝟙 m; actionHomRight _ {_ _} g := g
  actionAssocIso _ _ m := Iso.refl m; actionUnitIso m := Iso.refl m

private lemma nontrivial_discrete_mul_int : Nontrivial (Discrete (Multiplicative ℤ)) :=
  ⟨⟨Multiplicative.ofAdd 0⟩, ⟨Multiplicative.ofAdd 1⟩, by decide⟩

private lemma nontrivial_moduleCat_rat : Nontrivial (ModuleCat.{0} ℚ) :=
  ⟨ModuleCat.of ℚ ℚ, ModuleCat.of ℚ PUnit, fun h ↦ by
    let e : ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ PUnit := eqToIso h
    have hid := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp e.hom_inv_id) (1 : ℚ)
    change e.inv.hom (e.hom.hom 1) = (1 : ℚ) at hid
    rw [Subsingleton.elim (e.hom.hom 1) 0, map_zero] at hid; exact one_ne_zero hid.symm⟩

private instance instSymmetricDiscreteCommMonoid (A : Type*) [CommMonoid A] :
    SymmetricCategory (Discrete A) where symmetry _ _ := Subsingleton.elim _ _

private def negDiscreteMulIntBraidedAutoequiv : BraidedAutoequiv (Discrete (Multiplicative ℤ)) :=
  let φ := (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom
  let eqv := Equivalence.mk (Discrete.monoidalFunctor φ) (Discrete.monoidalFunctor φ)
    (NatIso.ofComponents (fun X ↦ Discrete.eqToIso (inv_inv X.as).symm) fun _ ↦
      Subsingleton.elim _ _)
    (NatIso.ofComponents (fun X ↦ Discrete.eqToIso (inv_inv X.as)) fun _ ↦ Subsingleton.elim _ _)
  let _ : (Discrete.monoidalFunctor φ).IsEquivalence := eqv.isEquivalence_functor
  { functor := Discrete.monoidalFunctor φ }

private def TrivRatMod : Type 1 := ModuleCat.{0} ℚ

private instance : Category.{0} TrivRatMod := inferInstanceAs (Category (ModuleCat.{0} ℚ))

private instance : MonoidalLeftAction (ModuleCat.{0} ℚ) TrivRatMod := trivialLeftAction _ _

private lemma not_isLeftModuleEquiv_moduleCat_rat_trivial :
    ¬ IsLeftModuleEquiv (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) TrivRatMod := by
  rintro ⟨F, hEqv⟩; let B := ModuleCat.{0} ℚ; let _ := hEqv
  let V : B := ModuleCat.of ℚ ℚ; let Z : B := ModuleCat.of ℚ PUnit
  let isoZV : Z ⊗ V ≅ V := F.toFunctor.asEquivalence.fullyFaithfulFunctor.preimageIso
    ((Functor.LeftLinear.μₗIso F.1 Z V).symm ≪≫ Functor.LeftLinear.μₗIso F.1 (𝟙_ B) V) ≪≫ λ_ V
  have hZ : (0 : Z ⟶ Z) = 𝟙 Z := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  have hZV : 𝟙 (Z ⊗ V) = (0 : Z ⊗ V ⟶ Z ⊗ V) := by
    rw [← id_whiskerRight Z V, ← hZ, MonoidalPreadditive.zero_whiskerRight]
  have hV : 𝟙 V = (0 : V ⟶ V) := by
    calc 𝟙 V = isoZV.inv ≫ 𝟙 (Z ⊗ V) ≫ isoZV.hom := by rw [id_comp, isoZV.inv_hom_id]
      _ = 0 := by rw [hZV]; simp
  exact one_ne_zero (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hV) (1 : ℚ))

/-- Positive `[Nontrivial]` witness for `IsAlphaInvertibleModule`. -/
theorem exists_nontrivial_isAlphaInvertibleModule : ∃ (B M : Type) (_ : Nontrivial B)
    (_ : Nontrivial M) (_ : Category.{0} B) (_ : MonoidalCategory B) (_ : BraidedCategory B)
    (_ : Category.{0} M) (_ : MonoidalLeftAction B M), IsAlphaInvertibleModule B M :=
  ⟨_, _, nontrivial_discrete_mul_int, nontrivial_discrete_mul_int, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` witness for `IsAlphaInvertibleModule`. -/
theorem exists_nontrivial_not_isAlphaInvertibleModule : ∃ (B M : Type 1) (_ : Nontrivial B)
    (_ : Nontrivial M) (_ : Category.{0} B) (_ : MonoidalCategory B) (_ : BraidedCategory B)
    (_ : Category.{0} M) (_ : MonoidalLeftAction B M), ¬ IsAlphaInvertibleModule B M := by
  refine ⟨ModuleCat.{0} ℚ, TrivRatMod, nontrivial_moduleCat_rat, nontrivial_moduleCat_rat,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun hInv ↦ ?_⟩
  let B := ModuleCat.{0} ℚ
  let _ := hInv; have hF : (alphaPlus B TrivRatMod).Faithful := inferInstance
  have hm : (alphaPlus B TrivRatMod).map (0 : ModuleCat.of ℚ ℚ ⟶ _) =
    (alphaPlus B TrivRatMod).map (𝟙 _) := by ext m; rfl
  exact zero_ne_one (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (hF.map_injective hm)) 1)

/-- Positive `[Nontrivial]` witness for `RepresentsBraidedAutoequiv`. -/
theorem exists_nontrivial_representsBraidedAutoequiv : ∃ (B M : Type) (_ : Nontrivial B)
    (_ : Nontrivial M) (_ : Category.{0} B) (_ : MonoidalCategory B) (_ : BraidedCategory B)
    (_ : Category.{0} M) (_ : MonoidalLeftAction B M) (σ : BraidedAutoequiv B),
    RepresentsBraidedAutoequiv B M σ :=
  let B := Discrete (Multiplicative ℤ); ⟨B, B, nontrivial_discrete_mul_int,
    nontrivial_discrete_mul_int, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, BraidedAutoequiv.refl B, representsBraidedAutoequiv_of_symmetric B B⟩

/-- Negative `[Nontrivial]` witness for `RepresentsBraidedAutoequiv` via negation on `ℤ`. -/
theorem exists_nontrivial_not_representsBraidedAutoequiv : ∃ (B M : Type) (_ : Nontrivial B)
    (_ : Nontrivial M) (_ : Category.{0} B) (_ : MonoidalCategory B) (_ : BraidedCategory B)
    (_ : Category.{0} M) (_ : MonoidalLeftAction B M) (σ : BraidedAutoequiv B),
    ¬ RepresentsBraidedAutoequiv B M σ := by
  let B := Discrete (Multiplicative ℤ); refine ⟨B, B, nontrivial_discrete_mul_int,
    nontrivial_discrete_mul_int, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, negDiscreteMulIntBraidedAutoequiv, fun ⟨e, _⟩ ↦ ?_⟩
  let x₁ : B := Discrete.mk (Multiplicative.ofAdd 1); let x₀ : B := Discrete.mk 1
  have heq : (x₁ ⊗ x₀).as = (negDiscreteMulIntBraidedAutoequiv.functor.obj x₁ ⊗ x₀).as :=
    Discrete.eq_of_hom ((e.hom.app x₁).hom.app x₀)
  change Multiplicative.ofAdd (1 : ℤ) * 1 = (Multiplicative.ofAdd (1 : ℤ))⁻¹ * 1 at heq
  have h1 : (1 : ℤ) = -1 := by simpa [← ofAdd_add] using Multiplicative.ofAdd.injective heq
  omega

/-- Positive `[Nontrivial]` witness for `IsBraidedMonoidalEquiv`. -/
theorem exists_nontrivial_isBraidedMonoidalEquiv : ∃ (C D : Type) (_ : Nontrivial C)
    (_ : Nontrivial D) (_ : Category.{0} C) (_ : Category.{0} D) (_ : MonoidalCategory C)
    (_ : BraidedCategory C) (_ : MonoidalCategory D) (_ : BraidedCategory D),
    IsBraidedMonoidalEquiv C D :=
  ⟨_, _, nontrivial_discrete_mul_int, nontrivial_discrete_mul_int, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    negDiscreteMulIntBraidedAutoequiv.isBraidedMonoidalEquiv⟩

/-- Negative `[Nontrivial]` witness for `IsBraidedMonoidalEquiv` (`ℤ` vs `ℤˣ`). -/
theorem exists_nontrivial_not_isBraidedMonoidalEquiv : ∃ (C D : Type) (_ : Nontrivial C)
    (_ : Nontrivial D) (_ : Category.{0} C) (_ : Category.{0} D) (_ : MonoidalCategory C)
    (_ : BraidedCategory C) (_ : MonoidalCategory D) (_ : BraidedCategory D),
    ¬ IsBraidedMonoidalEquiv C D := by
  have hD : Nontrivial (Discrete ℤˣ) := ⟨⟨1⟩, ⟨-1⟩, by decide⟩
  refine ⟨_, _, nontrivial_discrete_mul_int, hD, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun ⟨F, _, hEqv⟩ ↦ ?_⟩
  let _ := hEqv; let e := F.asEquivalence
  let f (i : Fin 3) : ℤˣ := (e.functor.obj ⟨Multiplicative.ofAdd (i : ℤ)⟩).as
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext (Int.ofNat.inj
    (Multiplicative.ofAdd.injective (Discrete.eq_of_hom
      (e.fullyFaithfulFunctor.preimageIso (Discrete.eqToIso hij)).hom)))
  have hval (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
    have hm : (u : ℤ) * ↑u⁻¹ = 1 := by exact_mod_cast u.mul_inv
    exact Int.natAbs_eq_iff.mp (Nat.eq_one_of_mul_eq_one_right (by rw [← Int.natAbs_mul, hm]; rfl))
  rcases hval (f 0) with h0 | h0 <;> rcases hval (f 1) with h1 | h1 <;>
    rcases hval (f 2) with h2 | h2 <;> first
      | exact absurd (hinj (Units.ext (h0.trans h1.symm))) (by decide)
      | exact absurd (hinj (Units.ext (h0.trans h2.symm))) (by decide)
      | exact absurd (hinj (Units.ext (h1.trans h2.symm))) (by decide)

/-- Positive `[Nontrivial]` witness for `IsLeftModuleEquiv`. -/
theorem exists_nontrivial_isLeftModuleEquiv : ∃ (B M₁ M₂ : Type 1) (_ : Nontrivial B)
    (_ : Nontrivial M₁) (_ : Nontrivial M₂) (_ : Category.{0} B) (_ : MonoidalCategory B)
    (_ : Category.{0} M₁) (_ : Category.{0} M₂) (_ : MonoidalLeftAction B M₁)
    (_ : MonoidalLeftAction B M₂), IsLeftModuleEquiv B M₁ M₂ :=
  ⟨_, _, _, nontrivial_moduleCat_rat, nontrivial_moduleCat_rat, nontrivial_moduleCat_rat,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsLeftModuleEquiv.refl (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)⟩

/-- Negative `[Nontrivial]` witness for `IsLeftModuleEquiv`. -/
theorem exists_nontrivial_not_isLeftModuleEquiv : ∃ (B M₁ M₂ : Type 1) (_ : Nontrivial B)
    (_ : Nontrivial M₁) (_ : Nontrivial M₂) (_ : Category.{0} B) (_ : MonoidalCategory B)
    (_ : Category.{0} M₁) (_ : Category.{0} M₂) (_ : MonoidalLeftAction B M₁)
    (_ : MonoidalLeftAction B M₂), ¬ IsLeftModuleEquiv B M₁ M₂ :=
  ⟨_, _, TrivRatMod, nontrivial_moduleCat_rat, nontrivial_moduleCat_rat, nontrivial_moduleCat_rat,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isLeftModuleEquiv_moduleCat_rat_trivial⟩
end NontrivialWitnesses
end CategoryTheory
