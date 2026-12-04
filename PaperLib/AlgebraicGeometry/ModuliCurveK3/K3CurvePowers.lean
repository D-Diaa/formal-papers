module

public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Trivialization
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Invertible
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Monoidal Projection Formula and Curve Symmetric-Power Identifications

This module provides two foundational ingredients for lifting Max Noether's theorem on a smooth
curve `C ∈ |M|` to the section ring of a line bundle `M` on a complex projective K3 surface `S`:

* **Monoidal projection formula** (`projFormulaUnitIso`,
  `pullbackSections_surjective_and_finrank_ker`): explicit categorical isomorphism
  `M ⊗ ι_* 𝒪_Y ≅ ι_* (ι^* M)` compatible with the pullback--pushforward adjunction unit,
  yielding
  surjectivity and kernel dimension of `ι.pullbackSections` from `H¹(S, M ⊗ I_C) = 0`.
* **Multiplicative curve identification** (`symPowDivisorIso`, `symPowRiemannRochEquiv`,
  `coe_symPowRiemannRochEquiv_gMul`): on a smooth projective curve `C / ℂ` and Weil divisor `W_C`,
  `Γ(Sym^n L_W, ⊤) ≃ₗ[ℂ] L(n W)` intertwining graded multiplication with multiplication in
  `C.functionField`.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.K3Projective

noncomputable section

section ProjectionFormula

variable {X Y : Scheme.{0}}

/-- Monoidal action map `M ⊗ ι_* P ⟶ ι_* (ι^* M ⊗ P)` induced by the pullback--pushforward
adjunction unit and the lax monoidal structure of `pushforward ι`. -/
private def projFormulaAction (ι : Y ⟶ X) (M : X.Modules) (P : Y.Modules) :
    M ⊗ (Scheme.Modules.pushforward ι).obj P ⟶
      (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj M ⊗ P) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M ▷
      (Scheme.Modules.pushforward ι).obj P) ≫
    Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι) ((Scheme.Modules.pullback ι).obj M) P

private lemma projFormulaAction_natural_left (ι : Y ⟶ X) {M N : X.Modules} (f : M ⟶ N)
    (P : Y.Modules) :
    (f ▷ (Scheme.Modules.pushforward ι).obj P) ≫ projFormulaAction ι N P =
      projFormulaAction ι M P ≫
        (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map f ▷ P) := by
  dsimp only [projFormulaAction]
  have hunit := (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.naturality f
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hunit
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hunit,
    MonoidalCategory.comp_whiskerRight_assoc]
  have hnat := Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.pushforward ι)
    ((Scheme.Modules.pullback ι).map f) P
  dsimp only [Functor.comp_obj] at hnat ⊢
  rw [Category.assoc, hnat]

private lemma isIso_projFormulaAction_unit (ι : Y ⟶ X) (P : Y.Modules) :
    IsIso (projFormulaAction ι (𝟙_ X.Modules) P) := by
  let eR : (Scheme.Modules.pushforward ι).obj
      ((Scheme.Modules.pullback ι).obj (𝟙_ X.Modules) ⊗ P) ≅
      (Scheme.Modules.pushforward ι).obj P :=
    (Scheme.Modules.pushforward ι).mapIso
      (MonoidalCategory.whiskerRightIso (Scheme.Modules.pullbackObjUnitIso ι) P ≪≫ λ_ P)
  have hcomp : projFormulaAction ι (𝟙_ X.Modules) P ≫ eR.hom =
      (λ_ ((Scheme.Modules.pushforward ι).obj P)).hom := by
    dsimp only [projFormulaAction, eR]
    rw [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp,
      MonoidalCategory.whiskerRightIso_hom, Category.assoc]
    have hnat := Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.pushforward ι)
      (Scheme.Modules.pullbackObjUnitIso ι).hom P
    rw [← Category.assoc _ _ ((Scheme.Modules.pushforward ι).map (λ_ P).hom), ← hnat,
      Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
    have hη := (Scheme.Modules.pullbackPushforwardAdjunction ι).unit_app_unit_comp_map_η
    rw [Scheme.Modules.pullback_η] at hη
    rw [hη]
    exact (Functor.LaxMonoidal.left_unitality (Scheme.Modules.pushforward ι) P).symm
  have hIsoComp : IsIso (projFormulaAction ι (𝟙_ X.Modules) P ≫ eR.hom) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right (projFormulaAction ι (𝟙_ X.Modules) P) eR.hom

private lemma projFormulaAction_tensor (ι : Y ⟶ X) (M N : X.Modules) (P : Y.Modules) :
    (α_ M N ((Scheme.Modules.pushforward ι).obj P)).hom ≫
        (M ◁ projFormulaAction ι N P) ≫
        projFormulaAction ι M ((Scheme.Modules.pullback ι).obj N ⊗ P) ≫
        (Scheme.Modules.pushforward ι).map
          (α_ ((Scheme.Modules.pullback ι).obj M) ((Scheme.Modules.pullback ι).obj N) P).inv =
      projFormulaAction ι (M ⊗ N) P ≫
        (Scheme.Modules.pushforward ι).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) M N ▷ P) := by
  dsimp only [projFormulaAction]
  have hδ := (Scheme.Modules.pullbackPushforwardAdjunction ι).unit_app_tensor_comp_map_δ M N
  have hnatR := Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.pushforward ι)
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) M N) P
  have hrhs :
      (((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app (M ⊗ N) ▷
          (Scheme.Modules.pushforward ι).obj P) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
          ((Scheme.Modules.pullback ι).obj (M ⊗ N)) P) ≫
        (Scheme.Modules.pushforward ι).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) M N ▷ P) =
      ((((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M ⊗ₘ
          (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
          ((Scheme.Modules.pullback ι).obj M) ((Scheme.Modules.pullback ι).obj N)) ▷
          (Scheme.Modules.pushforward ι).obj P) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
          ((Scheme.Modules.pullback ι).obj M ⊗ (Scheme.Modules.pullback ι).obj N) P := by
    rw [Category.assoc, ← hnatR, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hδ]
  rw [hrhs]
  have hassoc' :
      (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
          ((Scheme.Modules.pullback ι).obj M) ((Scheme.Modules.pullback ι).obj N) ▷
          (Scheme.Modules.pushforward ι).obj P) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
          ((Scheme.Modules.pullback ι).obj M ⊗ (Scheme.Modules.pullback ι).obj N) P =
      (α_ _ _ _).hom ≫
        ((Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj M) ◁
          Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
            ((Scheme.Modules.pullback ι).obj N) P) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
          ((Scheme.Modules.pullback ι).obj M) ((Scheme.Modules.pullback ι).obj N ⊗ P) ≫
        (Scheme.Modules.pushforward ι).map (α_ _ _ _).inv := by
    rw [← Category.assoc, ← Category.assoc, ← Functor.mapIso_inv, Iso.eq_comp_inv]
    simp [Category.assoc]
  have hnatα := MonoidalCategory.associator_naturality
    ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M)
    ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N)
    (𝟙 ((Scheme.Modules.pushforward ι).obj P))
  simp only [MonoidalCategory.tensorHom_id] at hnatα
  rw [MonoidalCategory.comp_whiskerRight_assoc, hassoc', reassoc_of% hnatα,
    MonoidalCategory.tensorHom_def]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange_assoc]
  rfl

private def dualTensorSelfIso {X : Scheme.{0}} (M : InvertibleSheaf X) :
    (InvertibleSheaf.dual M).obj ⊗ M.obj ≅ 𝟙_ X.Modules :=
  (β_ (InvertibleSheaf.dual M).obj M.obj).trans
    ((InvertibleSheaf.tensorProductObjIso M (InvertibleSheaf.dual M)).symm ≪≫
      (SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.tensorDualIso M) ≪≫
      InvertibleSheaf.trivialObjIsoUnit X)

private lemma mono_of_whiskerLeft_invertible {X : Scheme.{0}} (M : InvertibleSheaf X)
    {A B : X.Modules} (f : A ⟶ B) (h : Mono (M.obj ◁ f)) : Mono f := by
  let dM : InvertibleSheaf X := InvertibleSheaf.dual M
  let e : dM.obj ⊗ M.obj ≅ 𝟙_ X.Modules := dualTensorSelfIso M
  have hcong : ∀ {Z : X.Modules} (g : Z ⟶ A),
      g = (λ_ Z).inv ≫ (e.inv ▷ Z) ≫ (α_ dM.obj M.obj Z).hom ≫
        (dM.obj ◁ (M.obj ◁ g)) ≫ (α_ dM.obj M.obj A).inv ≫ (e.hom ▷ A) ≫ (λ_ A).hom := by
    intro Z g
    have h1 : (dM.obj ⊗ M.obj) ◁ g =
        (α_ dM.obj M.obj Z).hom ≫ (dM.obj ◁ (M.obj ◁ g)) ≫ (α_ dM.obj M.obj A).inv := by
      simp
    have h2 : 𝟙_ X.Modules ◁ g =
        (e.inv ▷ Z) ≫ ((dM.obj ⊗ M.obj) ◁ g) ≫ (e.hom ▷ A) := by
      rw [MonoidalCategory.whisker_exchange, ← MonoidalCategory.comp_whiskerRight_assoc,
        Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    have h3 : g = (λ_ Z).inv ≫ (𝟙_ X.Modules ◁ g) ≫ (λ_ A).hom := by
      rw [MonoidalCategory.leftUnitor_naturality, Iso.inv_hom_id_assoc]
    conv_lhs => rw [h3, h2, h1]
    simp only [Category.assoc]
  constructor
  intro Z g₁ g₂ hg
  have hM : M.obj ◁ g₁ = M.obj ◁ g₂ := by
    rw [← cancel_mono (M.obj ◁ f), ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, hg]
  rw [hcong g₁, hcong g₂, hM]

private lemma isIso_of_whiskerLeft_invertible {X : Scheme.{0}} (M : InvertibleSheaf X)
    {A B : X.Modules} (f : A ⟶ B) (h : IsIso (M.obj ◁ f)) : IsIso f := by
  let dM : InvertibleSheaf X := InvertibleSheaf.dual M
  let e : dM.obj ⊗ M.obj ≅ 𝟙_ X.Modules := dualTensorSelfIso M
  have h1 : IsIso ((dM.obj ⊗ M.obj) ◁ f) := by
    have : (dM.obj ⊗ M.obj) ◁ f =
        (α_ dM.obj M.obj A).hom ≫ (dM.obj ◁ (M.obj ◁ f)) ≫ (α_ dM.obj M.obj B).inv := by
      simp
    rw [this]
    infer_instance
  have h2 : IsIso (𝟙_ X.Modules ◁ f) := by
    have : 𝟙_ X.Modules ◁ f =
        (e.inv ▷ A) ≫ ((dM.obj ⊗ M.obj) ◁ f) ≫ (e.hom ▷ B) := by
      rw [MonoidalCategory.whisker_exchange, ← MonoidalCategory.comp_whiskerRight_assoc,
        Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    rw [this]
    infer_instance
  have hf : f = (λ_ A).inv ≫ (𝟙_ X.Modules ◁ f) ≫ (λ_ B).hom := by
    rw [MonoidalCategory.leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [hf]
  infer_instance

private lemma isIso_comp_projFormulaAction_dual (ι : Y ⟶ X) (M : InvertibleSheaf X)
    (P : Y.Modules) :
    IsIso ((InvertibleSheaf.dual M).obj ◁ projFormulaAction ι M.obj P ≫
      projFormulaAction ι (InvertibleSheaf.dual M).obj
        ((Scheme.Modules.pullback ι).obj M.obj ⊗ P)) :=
  by
  let dM : InvertibleSheaf X := InvertibleSheaf.dual M
  have _ : dM.obj.IsQuasicoherent := inferInstance
  have _ : M.obj.IsQuasicoherent := inferInstance
  have _ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) dM.obj M.obj) :=
    @isIso_pullback_δ_of_isQuasicoherent _ _ ι dM.obj M.obj inferInstance
  let e : dM.obj ⊗ M.obj ≅ 𝟙_ X.Modules := dualTensorSelfIso M
  have hten := projFormulaAction_tensor ι dM.obj M.obj P
  have hRHS_iso : IsIso (projFormulaAction ι (dM.obj ⊗ M.obj) P ≫
      (Scheme.Modules.pushforward ι).map
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) dM.obj M.obj ▷ P)) := by
    have hnat : projFormulaAction ι (dM.obj ⊗ M.obj) P =
        (e.hom ▷ (Scheme.Modules.pushforward ι).obj P) ≫
          projFormulaAction ι (𝟙_ X.Modules) P ≫
          (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map e.inv ▷ P) := by
      have h := projFormulaAction_natural_left ι e.hom P
      have hid : (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map e.hom ▷ P) ≫
          (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map e.inv ▷ P) =
          𝟙 _ := by
        rw [← Functor.map_comp, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp,
          e.hom_inv_id, CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight,
          CategoryTheory.Functor.map_id]
      calc projFormulaAction ι (dM.obj ⊗ M.obj) P
          = projFormulaAction ι (dM.obj ⊗ M.obj) P ≫
              ((Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map e.hom ▷ P) ≫
                (Scheme.Modules.pushforward ι).map
                  ((Scheme.Modules.pullback ι).map e.inv ▷ P)) := by
            rw [hid, Category.comp_id]
        _ = (projFormulaAction ι (dM.obj ⊗ M.obj) P ≫
              (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map e.hom ▷ P)) ≫
              (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map e.inv ▷ P) := by
            rw [Category.assoc]
        _ = ((e.hom ▷ (Scheme.Modules.pushforward ι).obj P) ≫
              projFormulaAction ι (𝟙_ X.Modules) P) ≫
              (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pullback ι).map e.inv ▷ P) := by
            rw [← h]
        _ = _ := by rw [Category.assoc]
    have _ : IsIso (projFormulaAction ι (𝟙_ X.Modules) P) := isIso_projFormulaAction_unit ι P
    have _ : IsIso (projFormulaAction ι (dM.obj ⊗ M.obj) P) := by rw [hnat]; infer_instance
    infer_instance
  rw [← hten] at hRHS_iso
  have h1 : IsIso (((dM.obj ◁ projFormulaAction ι M.obj P) ≫
      projFormulaAction ι dM.obj ((Scheme.Modules.pullback ι).obj M.obj ⊗ P)) ≫
      (Scheme.Modules.pushforward ι).map
        (α_ ((Scheme.Modules.pullback ι).obj dM.obj)
          ((Scheme.Modules.pullback ι).obj M.obj) P).inv) := by
    have h2 : IsIso ((α_ dM.obj M.obj ((Scheme.Modules.pushforward ι).obj P)).inv ≫
        ((α_ dM.obj M.obj ((Scheme.Modules.pushforward ι).obj P)).hom ≫
          (dM.obj ◁ projFormulaAction ι M.obj P) ≫
          projFormulaAction ι dM.obj ((Scheme.Modules.pullback ι).obj M.obj ⊗ P) ≫
          (Scheme.Modules.pushforward ι).map
            (α_ ((Scheme.Modules.pullback ι).obj dM.obj)
              ((Scheme.Modules.pullback ι).obj M.obj) P).inv)) := inferInstance
    simpa [Category.assoc] using h2
  exact IsIso.of_isIso_comp_right
    (dM.obj ◁ projFormulaAction ι M.obj P ≫
      projFormulaAction ι dM.obj ((Scheme.Modules.pullback ι).obj M.obj ⊗ P))
    ((Scheme.Modules.pushforward ι).map
      (α_ ((Scheme.Modules.pullback ι).obj dM.obj)
        ((Scheme.Modules.pullback ι).obj M.obj) P).inv)

private lemma isIso_projFormulaAction (ι : Y ⟶ X) (M : InvertibleSheaf X) (P : Y.Modules) :
    IsIso (projFormulaAction ι M.obj P) := by
  have hmono : ∀ (L : InvertibleSheaf X) (Q : Y.Modules),
      Mono (projFormulaAction ι L.obj Q) := by
    intro L Q
    have _ : IsIso ((InvertibleSheaf.dual L).obj ◁ projFormulaAction ι L.obj Q ≫
        projFormulaAction ι (InvertibleSheaf.dual L).obj
          ((Scheme.Modules.pullback ι).obj L.obj ⊗ Q)) :=
      isIso_comp_projFormulaAction_dual ι L Q
    have hwm : Mono ((InvertibleSheaf.dual L).obj ◁ projFormulaAction ι L.obj Q) :=
      mono_of_mono ((InvertibleSheaf.dual L).obj ◁ projFormulaAction ι L.obj Q)
        (projFormulaAction ι (InvertibleSheaf.dual L).obj
          ((Scheme.Modules.pullback ι).obj L.obj ⊗ Q))
    exact mono_of_whiskerLeft_invertible (InvertibleSheaf.dual L) _ hwm
  have hcomp : IsIso ((InvertibleSheaf.dual M).obj ◁ projFormulaAction ι M.obj P ≫
      projFormulaAction ι (InvertibleSheaf.dual M).obj
        ((Scheme.Modules.pullback ι).obj M.obj ⊗ P)) :=
    isIso_comp_projFormulaAction_dual ι M P
  have _ : Mono (projFormulaAction ι (InvertibleSheaf.dual M).obj
      ((Scheme.Modules.pullback ι).obj M.obj ⊗ P)) :=
    hmono (InvertibleSheaf.dual M) ((Scheme.Modules.pullback ι).obj M.obj ⊗ P)
  have _ : Epi (projFormulaAction ι (InvertibleSheaf.dual M).obj
      ((Scheme.Modules.pullback ι).obj M.obj ⊗ P)) :=
    epi_of_epi ((InvertibleSheaf.dual M).obj ◁ projFormulaAction ι M.obj P)
      (projFormulaAction ι (InvertibleSheaf.dual M).obj
        ((Scheme.Modules.pullback ι).obj M.obj ⊗ P))
  have _ : IsIso (projFormulaAction ι (InvertibleSheaf.dual M).obj
      ((Scheme.Modules.pullback ι).obj M.obj ⊗ P)) :=
    isIso_of_mono_of_epi _
  have hwIso : IsIso ((InvertibleSheaf.dual M).obj ◁ projFormulaAction ι M.obj P) :=
    IsIso.of_isIso_comp_right ((InvertibleSheaf.dual M).obj ◁ projFormulaAction ι M.obj P)
      (projFormulaAction ι (InvertibleSheaf.dual M).obj
        ((Scheme.Modules.pullback ι).obj M.obj ⊗ P))
  exact isIso_of_whiskerLeft_invertible (InvertibleSheaf.dual M) _ hwIso

/-- Explicit monoidal projection-formula isomorphism `M ⊗ ι_* 𝒪_Y ≅ ι_* (ι^* M)` for an
invertible sheaf `M` on `X`, satisfying `projFormulaUnitIso_comp`. -/
def projFormulaUnitIso (ι : Y ⟶ X) (M : InvertibleSheaf X) :
    M.obj ⊗ (Scheme.Modules.pushforward ι).obj (𝟙_ Y.Modules) ≅
      (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj M.obj) :=
  @asIso _ _ _ _ (projFormulaAction ι M.obj (𝟙_ Y.Modules))
    (isIso_projFormulaAction ι M (𝟙_ Y.Modules)) ≪≫
    (Scheme.Modules.pushforward ι).mapIso (ρ_ ((Scheme.Modules.pullback ι).obj M.obj))

/-- Composing the tensor-restriction map `M ⟶ M ⊗ ι_* 𝒪_Y` with `projFormulaUnitIso` recovers
the pullback--pushforward adjunction unit `M ⟶ ι_* (ι^* M)`. -/
lemma projFormulaUnitIso_comp (ι : Y ⟶ X) (M : InvertibleSheaf X) :
    (ρ_ M.obj).inv ≫
        (M.obj ◁ SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom) ≫
        (projFormulaUnitIso ι M).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M.obj := by
  have hε : (SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom :
      𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward ι).obj (𝟙_ Y.Modules)) =
      Functor.LaxMonoidal.ε (Scheme.Modules.pushforward ι) :=
    (Scheme.Modules.pushforward_ε ι).symm
  have h0 : (ρ_ M.obj).inv ≫
      (M.obj ◁ Functor.LaxMonoidal.ε (Scheme.Modules.pushforward ι)) ≫
      (projFormulaUnitIso ι M).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M.obj := by
    have hhom : (projFormulaUnitIso ι M).hom =
        projFormulaAction ι M.obj (𝟙_ Y.Modules) ≫
          (Scheme.Modules.pushforward ι).map (ρ_ ((Scheme.Modules.pullback ι).obj M.obj)).hom := rfl
    rw [hhom]
    dsimp only [projFormulaAction]
    have hru : ((Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj M.obj) ◁
          Functor.LaxMonoidal.ε (Scheme.Modules.pushforward ι)) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward ι)
          ((Scheme.Modules.pullback ι).obj M.obj) (𝟙_ Y.Modules) ≫
        (Scheme.Modules.pushforward ι).map (ρ_ ((Scheme.Modules.pullback ι).obj M.obj)).hom =
      (ρ_ ((Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj M.obj))).hom :=
      (Functor.LaxMonoidal.right_unitality (Scheme.Modules.pushforward ι)
        ((Scheme.Modules.pullback ι).obj M.obj)).symm
    rw [Category.assoc, MonoidalCategory.whisker_exchange_assoc]
    dsimp only [Functor.comp_obj]
    rw [hru, MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hw : (M.obj ◁ (SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom :
      𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward ι).obj (𝟙_ Y.Modules))) =
      M.obj ◁ Functor.LaxMonoidal.ε (Scheme.Modules.pushforward ι) :=
    congrArg (M.obj ◁ ·) hε
  exact (congrArg (fun f ↦ (ρ_ M.obj).inv ≫ f ≫ (projFormulaUnitIso ι M).hom) hw).trans h0

/-- Global-section evaluation of an `𝒪_X`-module morphism as a `ℂ`-linear map. -/
@[expose]
def globalSectionsLinear {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} (f : M ⟶ N) : Γ(M, ⊤) →ₗ[ℂ] Γ(N, ⊤) where
  toFun s := f.app ⊤ s
  map_add' := map_add _
  map_smul' c s := by
    rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
      Scheme.Modules.base_smul_globalSections, Scheme.Modules.Hom.app_smul]

@[simp]
lemma globalSectionsLinear_apply {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} (f : M ⟶ N) (s : Γ(M, ⊤)) :
    globalSectionsLinear f s = f.app ⊤ s := rfl

/-- Global-section evaluation of an `𝒪_X`-module isomorphism as a `ℂ`-linear equivalence. -/
@[expose]
def globalSectionsLinearEquiv {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} (e : M ≅ N) : Γ(M, ⊤) ≃ₗ[ℂ] Γ(N, ⊤) :=
  LinearEquiv.ofLinearMap (globalSectionsLinear e.hom) (globalSectionsLinear e.inv)
    (by
      ext s
      have h := congrArg (fun φ : N ⟶ N ↦ φ.app ⊤ s) e.inv_hom_id
      change e.hom.app ⊤ (e.inv.app ⊤ s) = s
      simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
        ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h)
    (by
      ext s
      have h := congrArg (fun φ : M ⟶ M ↦ φ.app ⊤ s) e.hom_inv_id
      change e.inv.app ⊤ (e.hom.app ⊤ s) = s
      simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
        ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h)

@[simp]
lemma globalSectionsLinearEquiv_apply {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} (e : M ≅ N) (s : Γ(M, ⊤)) :
    globalSectionsLinearEquiv e s = e.hom.app ⊤ s := rfl

/-- Pullback of global sections along a `ℂ`-morphism `ι : Y ⟶ X` as a `ℂ`-linear map
`Γ(N, ⊤) →ₗ[ℂ] Γ(ι^* N, ⊤)`. -/
@[expose]
def pullbackGlobalSectionsLinear {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (ι : Y ⟶ X) [ι.IsOver (Spec (.of ℂ))] (N : X.Modules) :
    Γ(N, ⊤) →ₗ[ℂ] Γ((Scheme.Modules.pullback ι).obj N, ⊤) where
  toFun s := ι.pullbackSectionsLE N ⊤ ⊤ ι.preimage_top.ge s
  map_add' := map_add _
  map_smul' c s := by
    rw [RingHom.id_apply,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      map_smulₛₗ]
    congr 1
    change Y.presheaf.map (homOfLE ι.preimage_top.ge).op
      (ι.app ⊤ ((X.baseRingToStructurePresheaf ℂ).app (op ⊤) c)) = _
    rw [Scheme.Modules.app_baseRingToStructurePresheaf]
    have hnat := ConcreteCategory.congr_hom
      ((Y.baseRingToStructurePresheaf ℂ).naturality (homOfLE ι.preimage_top.ge).op) c
    have hidC : (𝟙 (CommRingCat.of ℂ) : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ) c = c := rfl
    simpa only [ConcreteCategory.comp_apply, Functor.const_obj_map, hidC] using hnat.symm

@[simp]
lemma pullbackGlobalSectionsLinear_apply {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (ι : Y ⟶ X) [ι.IsOver (Spec (.of ℂ))] (N : X.Modules)
    (s : Γ(N, ⊤)) :
    pullbackGlobalSectionsLinear ι N s = ι.pullbackSectionsLE N ⊤ ⊤ ι.preimage_top.ge s := rfl

/-- Exactness of restriction to a closed subscheme `ι = D.subschemeι` for an invertible sheaf `N`
with `H¹(S, N ⊗ D.sheaf) = 0`: `pullbackGlobalSectionsLinear ι N.obj` is surjective and its
kernel has complex dimension `h⁰(S, N ⊗ D.sheaf)`. -/
lemma pullbackSections_surjective_and_finrank_ker {S : Scheme.{0}} [S.Over (Spec (.of ℂ))]
    (D : S.IdealSheafData) (N : InvertibleSheaf S)
    [FiniteDimensional ℂ (Cohomology (N.obj ⊗ D.sheaf) 0)]
    [FiniteDimensional ℂ (Cohomology (N.obj ⊗ D.sheaf) 1)]
    (hH1 : Module.finrank ℂ (Cohomology (N.obj ⊗ D.sheaf) 1) = 0) :
    let _ : D.subscheme.Over (Spec (.of ℂ)) := ⟨D.subschemeι ≫ (S ↘ Spec (.of ℂ))⟩
    have _ : D.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    Function.Surjective (pullbackGlobalSectionsLinear D.subschemeι N.obj) ∧
      Module.finrank ℂ (LinearMap.ker (pullbackGlobalSectionsLinear D.subschemeι N.obj)) =
        Module.finrank ℂ (Cohomology (N.obj ⊗ D.sheaf) 0) := by
  let _ : D.subscheme.Over (Spec (.of ℂ)) := ⟨D.subschemeι ≫ (S ↘ Spec (.of ℂ))⟩
  have _ : D.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have _ : N.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree S).obj N).property.1
  have _ : N.obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree S).obj N).property.2
  have _ : N.obj.IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation N.obj
  have hEX := D.shortExact_tensor_toPushforwardSubscheme N.obj
  have hsub1 : Subsingleton (Cohomology (N.obj ⊗ D.sheaf) 1) :=
    (Module.finrank_zero_iff (R := ℂ)).mp hH1
  let f : N.obj ⊗ D.sheaf ⟶ N.obj ⊗ 𝟙_ S.Modules := N.obj ◁ D.sheafι
  let g : N.obj ⊗ 𝟙_ S.Modules ⟶
      N.obj ⊗ (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules) :=
    N.obj ◁ SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom
  have _ : Mono f := hEX.mono_f
  have hf_inj : Function.Injective (globalSectionsLinear f) :=
    Scheme.Modules.sections_injective f
  have hfg_ex : Function.Exact (globalSectionsLinear f) (globalSectionsLinear g) :=
    Scheme.Modules.exact_sections hEX
  have hg_surj : Function.Surjective (globalSectionsLinear g) :=
    Scheme.Modules.sections_surjective hEX hsub1
  let eL : Γ(N.obj, ⊤) ≃ₗ[ℂ] Γ(N.obj ⊗ 𝟙_ S.Modules, ⊤) :=
    globalSectionsLinearEquiv (ρ_ N.obj).symm
  let P : D.subscheme.Modules := (Scheme.Modules.pullback D.subschemeι).obj N.obj
  let P' : SheafOfModules D.subscheme.ringCatSheaf := P
  let eTop :
      Γ((Scheme.Modules.pushforward D.subschemeι).obj P, ⊤) ≃ₗ[ℂ] Γ(P, ⊤) :=
    LinearEquiv.ofLinearMap
      { toFun := fun s ↦ P.presheaf.map (homOfLE D.subschemeι.preimage_top.ge).op s
        map_add' := map_add _
        map_smul' := fun c s ↦ by
          rw [RingHom.id_apply,
            Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
            Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
          let s' : P'.val.obj (op (D.subschemeι ⁻¹ᵁ ⊤)) := s
          let r0 : D.subscheme.ringCatSheaf.obj.obj (op (D.subschemeι ⁻¹ᵁ ⊤)) :=
            D.subschemeι.app ⊤ ((S.baseRingToStructurePresheaf ℂ).app (op ⊤) c)
          have hms : P'.val.map (homOfLE D.subschemeι.preimage_top.ge).op (r0 • s') =
              (D.subscheme.ringCatSheaf.obj.map (homOfLE D.subschemeι.preimage_top.ge).op r0) •
                P'.val.map (homOfLE D.subschemeι.preimage_top.ge).op s' :=
            P'.val.map_smul (homOfLE D.subschemeι.preimage_top.ge).op r0 s'
          refine hms.trans ?_
          congr 1
          change D.subscheme.presheaf.map (homOfLE D.subschemeι.preimage_top.ge).op
            (D.subschemeι.app ⊤ ((S.baseRingToStructurePresheaf ℂ).app (op ⊤) c)) = _
          rw [Scheme.Modules.app_baseRingToStructurePresheaf]
          have hnat := ConcreteCategory.congr_hom
            ((D.subscheme.baseRingToStructurePresheaf ℂ).naturality
              (homOfLE D.subschemeι.preimage_top.ge).op) c
          have hidC : (𝟙 (CommRingCat.of ℂ) : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ) c = c := rfl
          simpa only [ConcreteCategory.comp_apply, Functor.const_obj_map, hidC] using hnat.symm }
      { toFun := fun s ↦ P.presheaf.map (homOfLE D.subschemeι.preimage_top.le).op s
        map_add' := map_add _
        map_smul' := fun c s ↦ by
          let t_push : Γ((Scheme.Modules.pushforward D.subschemeι).obj P, ⊤) :=
            P.presheaf.map (homOfLE D.subschemeι.preimage_top.le).op s
          change P.presheaf.map (homOfLE D.subschemeι.preimage_top.le).op (c • s) = c • t_push
          rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
            Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
          let s' : P'.val.obj (op ⊤) := s
          let r0 : D.subscheme.ringCatSheaf.obj.obj (op ⊤) :=
            (D.subscheme.baseRingToStructurePresheaf ℂ).app (op ⊤) c
          have hms : P'.val.map (homOfLE D.subschemeι.preimage_top.le).op (r0 • s') =
              (D.subscheme.ringCatSheaf.obj.map (homOfLE D.subschemeι.preimage_top.le).op r0) •
                P'.val.map (homOfLE D.subschemeι.preimage_top.le).op s' :=
            P'.val.map_smul (homOfLE D.subschemeι.preimage_top.le).op r0 s'
          refine hms.trans ?_
          congr 1
          change D.subscheme.presheaf.map (homOfLE D.subschemeι.preimage_top.le).op
            ((D.subscheme.baseRingToStructurePresheaf ℂ).app (op ⊤) c) =
            D.subschemeι.app ⊤ ((S.baseRingToStructurePresheaf ℂ).app (op ⊤) c)
          rw [Scheme.Modules.app_baseRingToStructurePresheaf]
          have hnat := ConcreteCategory.congr_hom
            ((D.subscheme.baseRingToStructurePresheaf ℂ).naturality
              (homOfLE D.subschemeι.preimage_top.le).op) c
          have hidC : (𝟙 (CommRingCat.of ℂ) : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ) c = c := rfl
          simpa only [ConcreteCategory.comp_apply, Functor.const_obj_map, hidC] using hnat.symm }
      (by
        ext s
        change (P.presheaf.map (homOfLE D.subschemeι.preimage_top.le).op ≫
          P.presheaf.map (homOfLE D.subschemeι.preimage_top.ge).op) s = s
        rw [← CategoryTheory.Functor.map_comp]
        have hid : (homOfLE D.subschemeι.preimage_top.le).op ≫
            (homOfLE D.subschemeι.preimage_top.ge).op = 𝟙 (op ⊤) := Subsingleton.elim _ _
        rw [hid, CategoryTheory.Functor.map_id]; rfl)
      (by
        ext s
        let s' : Γ(P, D.subschemeι ⁻¹ᵁ ⊤) := s
        change (P.presheaf.map (homOfLE D.subschemeι.preimage_top.ge).op ≫
          P.presheaf.map (homOfLE D.subschemeι.preimage_top.le).op) s' = s'
        rw [← CategoryTheory.Functor.map_comp]
        have hid : (homOfLE D.subschemeι.preimage_top.ge).op ≫
            (homOfLE D.subschemeι.preimage_top.le).op =
            𝟙 (op (D.subschemeι ⁻¹ᵁ ⊤)) := Subsingleton.elim _ _
        rw [hid, CategoryTheory.Functor.map_id]; rfl)
  let eR :
      Γ(N.obj ⊗ (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules),
        ⊤) ≃ₗ[ℂ] Γ(P, ⊤) :=
    (globalSectionsLinearEquiv (projFormulaUnitIso D.subschemeι N)).trans eTop
  have hfac : ∀ s : Γ(N.obj, ⊤),
      pullbackGlobalSectionsLinear D.subschemeι N.obj s =
        eR (globalSectionsLinear g (eL s)) := fun s ↦ by
    have hcomp := congrArg (fun φ ↦ P.presheaf.map (homOfLE D.subschemeι.preimage_top.ge).op
      (φ.app ⊤ s)) (projFormulaUnitIso_comp D.subschemeι N)
    simp only [pullbackGlobalSectionsLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply,
      eL, eR, eTop, LinearEquiv.trans_apply, globalSectionsLinearEquiv,
      LinearEquiv.coe_ofLinearMap, globalSectionsLinear, Iso.symm_hom]
    change P.presheaf.map (homOfLE D.subschemeι.preimage_top.ge).op
        (((Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app N.obj).app ⊤ s) =
      P.presheaf.map (homOfLE D.subschemeι.preimage_top.ge).op
        ((projFormulaUnitIso D.subschemeι N).hom.app ⊤ (g.app ⊤ ((ρ_ N.obj).inv.app ⊤ s)))
    rw [← hcomp]
    congr 1
  have hsurj : Function.Surjective (pullbackGlobalSectionsLinear D.subschemeι N.obj) := by
    intro y
    obtain ⟨x, hx⟩ := hg_surj (eR.symm y)
    refine ⟨eL.symm x, ?_⟩
    rw [hfac, eL.apply_symm_apply, hx, eR.apply_symm_apply]
  have hker_eq : LinearMap.ker (pullbackGlobalSectionsLinear D.subschemeι N.obj) =
      LinearMap.range (eL.symm.toLinearMap.comp (globalSectionsLinear f)) := by
    ext s
    rw [LinearMap.mem_ker, hfac, LinearMap.mem_range]
    constructor
    · intro h0
      have hg0 : globalSectionsLinear g (eL s) = 0 :=
        eR.injective (h0.trans (map_zero eR).symm)
      obtain ⟨t, ht⟩ := (hfg_ex (eL s)).mp hg0
      exact ⟨t, by simp [ht]⟩
    · rintro ⟨t, rfl⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eL.apply_symm_apply]
      rw [hfg_ex.apply_apply_eq_zero t, map_zero]
  have _ : FiniteDimensional ℂ Γ(N.obj ⊗ D.sheaf, ⊤) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ S (N.obj ⊗ D.sheaf))
  have hinj_comp : Function.Injective (eL.symm.toLinearMap.comp (globalSectionsLinear f)) :=
    eL.symm.injective.comp hf_inj
  have hfin_ker :
      Module.finrank ℂ (LinearMap.ker (pullbackGlobalSectionsLinear D.subschemeι N.obj)) =
        Module.finrank ℂ (Cohomology (N.obj ⊗ D.sheaf) 0) := by
    rw [hker_eq, LinearMap.finrank_range_of_inj hinj_comp]
    exact (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ S (N.obj ⊗ D.sheaf)).symm.finrank_eq
  exact ⟨hsurj, hfin_ker⟩

end ProjectionFormula

/-! ### Abstract Monoidal Helpers for Sheaves of Modules -/

section AbstractSheafOfModules

variable {JCat : Type 0} [SmallCategory JCat] {J : GrothendieckTopology JCat}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  (R : Sheaf J CommRingCat.{0})

private lemma abstract_forget_right_unitality
    (M : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
        M (𝟙_ _) ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map (ρ_ M).hom =
    (ρ_ ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj M)).hom := by
  have h := (Functor.LaxMonoidal.right_unitality
    (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M).symm
  rw [TauCeti.SheafOfModules.forget_ε R] at h
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

private lemma abstract_forget_μ_right_unit_lhs
    {M N P Q : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (u : N ⟶ P) (m : M ⊗ P ⟶ Q) (e : Q ⟶ M)
    {fm : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj M ⊗
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj P ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj Q}
    (hm : Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M P ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map m = fm) :
    Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
        ((M ◁ u) ≫ m ≫ e) =
    ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj M ◁
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map u) ≫
      fm ≫ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map e := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← Category.assoc, ← Functor.LaxMonoidal.μ_natural_right, Category.assoc,
    ← Category.assoc _ _ ((SheafOfModules.forget _).map e), hm]

private lemma abstract_forget_μ_assoc_lhs
    {A B D AB ABD : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (mAB : A ⊗ B ⟶ AB) (mABD : AB ⊗ D ⟶ ABD)
    {fAB : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj A ⊗
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj B ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj AB}
    {fABD : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj AB ⊗
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj D ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj ABD}
    (hAB : Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A B ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map mAB = fAB)
    (hABD : Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) AB D ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map mABD = fABD) :
    (Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A B ▷
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj D) ≫
      Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) (A ⊗ B) D ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
        ((mAB ▷ D) ≫ mABD) =
    (fAB ▷ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj D) ≫ fABD := by
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ _ _ _),
    ← Functor.LaxMonoidal.μ_natural_left, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, hAB, Category.assoc, hABD]

private lemma abstract_forget_μ_assoc_rhs
    {A B D BD ABD1 ABD2 : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (mBD : B ⊗ D ⟶ BD) (mABD : A ⊗ BD ⟶ ABD1) (e : ABD1 ⟶ ABD2)
    {fBD : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj B ⊗
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj D ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj BD}
    {fABD : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj A ⊗
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj BD ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj ABD1}
    (hBD : Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) B D ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map mBD = fBD)
    (hABD : Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A BD ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map mABD = fABD) :
    (Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) A B ▷
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj D) ≫
      Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) (A ⊗ B) D ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
        ((α_ A B D).hom ≫ (A ◁ mBD) ≫ mABD ≫ e) =
    (α_ ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj A)
        ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj B)
        ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj D)).hom ≫
      ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj A ◁ fBD) ≫
      fABD ≫ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map e := by
  simp only [CategoryTheory.Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_assoc,
    ← Category.assoc (Functor.LaxMonoidal.μ _ A (B ⊗ D)),
    ← Functor.LaxMonoidal.μ_natural_right, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hBD,
    ← Category.assoc (Functor.LaxMonoidal.μ _ A BD), hABD]

private lemma abstract_tensor_tensor_hom_ext
    {M N P Q : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)}
    {p q : (M ⊗ N) ⊗ P ⟶ Q}
    (h : (Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N ▷
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj P) ≫
          Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) (M ⊗ N) P ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map p =
        (Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N ▷
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj P) ≫
          Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) (M ⊗ N) P ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map q) :
    p = q := by
  let S := PresheafOfModules.sheafification.{0} (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
  let F := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)
  let μMN : M.val ⊗ N.val ⟶ (M ⊗ N).val := Functor.LaxMonoidal.μ F M N
  have h' :
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv _ Q
        (S.map (μMN ▷ P.val) ≫ ((M ⊗ N).tensorUnderlyingIso P).inv ≫ p) =
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv _ Q
        (S.map (μMN ▷ P.val) ≫ ((M ⊗ N).tensorUnderlyingIso P).inv ≫ q) := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left,
      ← TauCeti.SheafOfModules.forget_μ_comp_map p,
      ← TauCeti.SheafOfModules.forget_μ_comp_map q]
    exact h
  have hsym : S.map (μMN ▷ P.val) ≫ ((M ⊗ N).tensorUnderlyingIso P).inv ≫ p =
      S.map (μMN ▷ P.val) ≫ ((M ⊗ N).tensorUnderlyingIso P).inv ≫ q :=
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv _ Q).injective h'
  have hIsoμ : IsIso (S.map μMN) := by
    let u : M.val ⊗ N.val ⟶ F.obj (S.obj (M.val ⊗ N.val)) :=
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ N.val)
    let v : F.obj (S.obj (M.val ⊗ N.val)) ⟶ (M ⊗ N).val :=
      F.map (M.tensorUnderlyingIso N).inv
    have hμ_fac : μMN = u ≫ v := TauCeti.SheafOfModules.forget_μ R M N
    rw [hμ_fac, CategoryTheory.Functor.map_comp]
    have hcou : IsIso ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app
        (S.obj (M.val ⊗ N.val))) := by
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
      exact Iso.isIso_hom _
    have htri : S.map u ≫ (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app
        (S.obj (M.val ⊗ N.val)) = 𝟙 _ :=
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).left_triangle_components
        (M.val ⊗ N.val)
    have hcomp : IsIso (S.map u ≫
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app
          (S.obj (M.val ⊗ N.val))) := by
      rw [htri]; infer_instance
    have _ : IsIso (S.map u) :=
      IsIso.of_isIso_comp_right (S.map u)
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app
          (S.obj (M.val ⊗ N.val)))
    have _ : IsIso v := Functor.map_isIso F (M.tensorUnderlyingIso N).inv
    have _ : IsIso (S.map v) := Functor.map_isIso S v
    exact IsIso.comp_isIso
  have hIsoW : IsIso (S.map (μMN ▷ P.val)) := by
    let e₁ := Functor.Monoidal.μIso S (M.val ⊗ N.val) P.val
    let e₂ := Functor.Monoidal.μIso S ((M ⊗ N).val) P.val
    have hnat : (S.map μMN ▷ S.obj P.val) ≫ e₂.hom = e₁.hom ≫ S.map (μMN ▷ P.val) :=
      Functor.LaxMonoidal.μ_natural_left S μMN P.val
    have heq : S.map (μMN ▷ P.val) = e₁.inv ≫ (S.map μMN ▷ S.obj P.val) ≫ e₂.hom := by
      rw [Iso.eq_inv_comp]
      exact hnat.symm
    have _ : IsIso (S.map μMN ▷ S.obj P.val) :=
      MonoidalCategory.whiskerRight_isIso (S.map μMN) (S.obj P.val)
    rw [heq]
    exact IsIso.comp_isIso
  have hsym' : ((M ⊗ N).tensorUnderlyingIso P).inv ≫ p =
      ((M ⊗ N).tensorUnderlyingIso P).inv ≫ q :=
    (cancel_epi (S.map (μMN ▷ P.val))).mp hsym
  exact (cancel_epi ((M ⊗ N).tensorUnderlyingIso P).inv).mp hsym'

private lemma abstract_forget_μ_comp_of_eq
    {M N P : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (f : M ⊗ N ⟶ P) (g : M.val ⊗ N.val ⟶ P.val)
    (h : (M.tensorUnderlyingIso N).inv ≫ f =
      (PresheafOfModules.sheafification.{0}
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map g ≫
      (TauCeti.SheafOfModules.sheafificationIso
        (TauCeti.SheafOfModules.ringCatSheaf R) P).hom) :
    Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map f = g := by
  let g' : M.val ⊗ N.val ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj P := g
  rw [TauCeti.SheafOfModules.forget_μ_comp_map, h]
  have hc : ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv _ P).symm g' =
      (PresheafOfModules.sheafification.{0}
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map g ≫
      (TauCeti.SheafOfModules.sheafificationIso
        (TauCeti.SheafOfModules.ringCatSheaf R) P).hom := by
    rw [Adjunction.homEquiv_counit,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
    rfl
  rw [← hc]
  exact ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv _ P).apply_symm_apply g'

omit [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}] in
private lemma abstract_presheaf_tensor_hom_ext
    {F G H : PresheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R).obj}
    {p q : F ⊗ G ⟶ H}
    (h : ∀ (U : JCatᵒᵖ) (x : F.obj U) (y : G.obj U),
      p.app U (x ⊗ₜ y) = q.app U (x ⊗ₜ y)) :
    p = q :=
  PresheafOfModules.hom_ext fun U ↦ ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ h U x y

private lemma abstract_module_tensor_tensor_ext {A : CommRingCat.{0}}
    {M N P Q : ModuleCat.{0} A} {p q : (M ⊗ N) ⊗ P ⟶ Q}
    (h : ∀ (x : M) (y : N) (z : P), p ((x ⊗ₜ y) ⊗ₜ z) = q ((x ⊗ₜ y) ⊗ₜ z)) :
    p = q := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun xy z ↦ ?_
  induction xy using TensorProduct.inductionOn with
  | tmul x y => exact h x y z
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]

omit [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}] in
private lemma abstract_presheaf_tensor_tensor_hom_ext
    {F G H K : PresheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R).obj}
    {p q : (F ⊗ G) ⊗ H ⟶ K}
    (h : ∀ (U : JCatᵒᵖ) (x : F.obj U) (y : G.obj U) (z : H.obj U),
      p.app U ((x ⊗ₜ y) ⊗ₜ z) = q.app U ((x ⊗ₜ y) ⊗ₜ z)) :
    p = q :=
  PresheafOfModules.hom_ext fun U ↦
    abstract_module_tensor_tensor_ext (A := R.obj.obj U) (h U)

end AbstractSheafOfModules

/-! ### Multiplicative Identification of Symmetric Powers of a Divisor Sheaf on a Curve -/

section CurveSymPow

variable {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk x)]

private def wSheaf (A : SchemeWeilDivisor C) :
    SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf C.sheaf) :=
  SchemeWeilDivisor.sheaf A

private def wTensorPresheafHom (A B : SchemeWeilDivisor C) :
    (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj (wSheaf A) ⊗
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj (wSheaf B) ⟶
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
        (wSheaf (A + B)) :=
  SchemeWeilDivisor.tensorPresheafHom A B

private def wTensorProductIso (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A B : SchemeWeilDivisor C) :
    TauCeti.SheafOfModules.tensorProduct C.sheaf (wSheaf A) (wSheaf B) ≅ wSheaf (A + B) :=
  SchemeWeilDivisor.tensorProductSheafIso hdimC A B

private def wUnitIsoZero (hdimC : ∀ x : C, Order.coheight x ≤ 1) :
    𝟙_ (SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) ≅ wSheaf 0 :=
  SchemeWeilDivisor.unitIsoSheafZero hdimC

/-- Monoidal tensor-product isomorphism `𝒪_C(A) ⊗ 𝒪_C(B) ≅ 𝒪_C(A + B)` on a smooth integral
curve `C`, routing through `tensorUnderlyingIso` so that precomposition with `forget_μ` equals
`tensorPresheafHom A B`. -/
private def monoidalTensorSheafIso (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A B : SchemeWeilDivisor C) :
    wSheaf A ⊗ wSheaf B ≅ wSheaf (A + B) :=
  ((wSheaf A).tensorUnderlyingIso (wSheaf B)) ≪≫
    (TauCeti.SheafOfModules.tensorProductIso C.sheaf (wSheaf A) (wSheaf B)).symm ≪≫
    wTensorProductIso hdimC A B

private lemma forget_μ_comp_monoidalTensorSheafIso (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A B : SchemeWeilDivisor C) :
    Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf))
        (wSheaf A) (wSheaf B) ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).map
        (monoidalTensorSheafIso hdimC A B).hom =
    wTensorPresheafHom A B := by
  refine abstract_forget_μ_comp_of_eq C.sheaf (monoidalTensorSheafIso hdimC A B).hom
    (wTensorPresheafHom A B) ?_
  have hhom :
      (wTensorProductIso hdimC A B).hom =
        (TauCeti.SheafOfModules.tensorProductIso C.sheaf (wSheaf A) (wSheaf B)).hom ≫
          (PresheafOfModules.sheafification.{0}
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf C.sheaf).obj)).map
              (wTensorPresheafHom A B) ≫
          (TauCeti.SheafOfModules.sheafificationIso
            (TauCeti.SheafOfModules.ringCatSheaf C.sheaf) (wSheaf (A + B))).hom :=
    SchemeWeilDivisor.tensorProductSheafIso_hom hdimC A B
  dsimp only [monoidalTensorSheafIso]
  rw [Iso.trans_hom, Iso.trans_hom, hhom, Iso.symm_hom, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc]
  rfl

private lemma monoidalTensorSheafIso_right_unit (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A : SchemeWeilDivisor C) :
    (wSheaf A ◁ (wUnitIsoZero hdimC).hom) ≫
        (monoidalTensorSheafIso hdimC A 0).hom ≫
        eqToHom (congrArg wSheaf (add_zero A)) =
      (ρ_ (wSheaf A)).hom := by
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := C.sheaf) ?_
  rw [abstract_forget_μ_right_unit_lhs C.sheaf (wUnitIsoZero hdimC).hom
      (monoidalTensorSheafIso hdimC A 0).hom (eqToHom (congrArg wSheaf (add_zero A)))
      (forget_μ_comp_monoidalTensorSheafIso hdimC A 0),
    abstract_forget_right_unitality C.sheaf (wSheaf A)]
  refine abstract_presheaf_tensor_hom_ext C.sheaf fun U s r ↦ ?_
  let s' : Γ(SchemeWeilDivisor.sheaf A, U.unop) := s
  let r' : Γ(C, U.unop) := r
  apply SchemeWeilDivisor.sheafι_app_injective A U.unop
  have hcast : ∀ {D₁ D₂ : SchemeWeilDivisor C} (h : D₁ = D₂)
      (x : Γ(SchemeWeilDivisor.sheaf D₁, U.unop)),
      (SchemeWeilDivisor.sheafι D₂).app U.unop
        ((eqToHom (congrArg SchemeWeilDivisor.sheaf h)).app U.unop x) =
        (SchemeWeilDivisor.sheafι D₁).app U.unop x := by
    rintro D₁ _ rfl x; simp
  have hlhs :
      (SchemeWeilDivisor.sheafι A).app U.unop
        ((((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj (wSheaf A) ◁
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).map
              (wUnitIsoZero hdimC).hom) ≫
          wTensorPresheafHom A 0 ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).map
            (eqToHom (congrArg wSheaf (add_zero A)))).app U (s ⊗ₜ r)) =
        Scheme.rationalFunctionsMulBilin C U.unop
          ((SchemeWeilDivisor.sheafι A).app U.unop s')
          ((Scheme.toRationalFunctions C).app U.unop r') := by
    have hstep1 :
        (((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj (wSheaf A) ◁
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).map
              (wUnitIsoZero hdimC).hom) ≫
          wTensorPresheafHom A 0 ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).map
            (eqToHom (congrArg wSheaf (add_zero A)))).app U (s ⊗ₜ r) =
        (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_zero A))).app U.unop
          (SchemeWeilDivisor.sectionsMulLift A 0 U.unop
            (s' ⊗ₜ[Γ(C, U.unop)]
              (SchemeWeilDivisor.unitIsoSheafZero hdimC).hom.app U.unop r')) := by
      change (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_zero A))).app U.unop
        (ModuleCat.Hom.hom (R := C.sheaf.obj.obj U)
          ((SchemeWeilDivisor.tensorPresheafHom A 0).app U)
          (s ⊗ₜ (SchemeWeilDivisor.unitIsoSheafZero hdimC).hom.app U.unop r)) = _
      rw [SchemeWeilDivisor.tensorPresheafHom_app]
      rfl
    rw [hstep1, hcast (add_zero A), SchemeWeilDivisor.sectionsMulLift_tmul,
      SchemeWeilDivisor.sheafι_app_sectionsMul]
    have h0 : (SchemeWeilDivisor.sheafι 0).app U.unop
        ((SchemeWeilDivisor.unitIsoSheafZero hdimC).hom.app U.unop r') =
        (Scheme.toRationalFunctions C).app U.unop r' := by
      have h := congrArg (fun φ ↦ φ.app U.unop r')
        (SchemeWeilDivisor.unitToSheaf_ι (X := C) (D := (0 : SchemeWeilDivisor C)) le_rfl)
      rw [SchemeWeilDivisor.unitIsoSheafZero_hom]
      exact h
    rw [h0]
  have hrhs :
      (SchemeWeilDivisor.sheafι A).app U.unop
        ((ρ_ ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
          (wSheaf A))).hom.app U (s ⊗ₜ r)) =
      r' • (SchemeWeilDivisor.sheafι A).app U.unop s' := by
    change (SchemeWeilDivisor.sheafι A).app U.unop (r' • s') = _
    exact Scheme.Modules.Hom.app_smul _ _ _
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  apply (Scheme.rationalFunctionsSectionsEquiv C U.unop).injective
  rw [Scheme.rationalFunctionsSectionsEquiv_mulBilin, mul_comm,
    ← Scheme.rationalFunctionsSectionsEquiv_mulBilin,
    Scheme.rationalFunctionsMulBilin_toRationalFunctions_app]

private lemma monoidalTensorSheafIso_assoc (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A B D : SchemeWeilDivisor C) :
    ((monoidalTensorSheafIso hdimC A B).hom ▷ wSheaf D) ≫
        (monoidalTensorSheafIso hdimC (A + B) D).hom =
      (α_ (wSheaf A) (wSheaf B) (wSheaf D)).hom ≫
        (wSheaf A ◁ (monoidalTensorSheafIso hdimC B D).hom) ≫
        (monoidalTensorSheafIso hdimC A (B + D)).hom ≫
        eqToHom (congrArg wSheaf (add_assoc A B D).symm) := by
  refine abstract_tensor_tensor_hom_ext C.sheaf ?_
  rw [abstract_forget_μ_assoc_lhs C.sheaf
      (monoidalTensorSheafIso hdimC A B).hom (monoidalTensorSheafIso hdimC (A + B) D).hom
      (forget_μ_comp_monoidalTensorSheafIso hdimC A B)
      (forget_μ_comp_monoidalTensorSheafIso hdimC (A + B) D),
    abstract_forget_μ_assoc_rhs C.sheaf
      (monoidalTensorSheafIso hdimC B D).hom (monoidalTensorSheafIso hdimC A (B + D)).hom
      (eqToHom (congrArg wSheaf (add_assoc A B D).symm))
      (forget_μ_comp_monoidalTensorSheafIso hdimC B D)
      (forget_μ_comp_monoidalTensorSheafIso hdimC A (B + D))]
  refine abstract_presheaf_tensor_tensor_hom_ext C.sheaf fun U a b d ↦ ?_
  let a' : Γ(SchemeWeilDivisor.sheaf A, U.unop) := a
  let b' : Γ(SchemeWeilDivisor.sheaf B, U.unop) := b
  let d' : Γ(SchemeWeilDivisor.sheaf D, U.unop) := d
  apply SchemeWeilDivisor.sheafι_app_injective (A + B + D) U.unop
  have hcast : ∀ {D₁ D₂ : SchemeWeilDivisor C} (h : D₁ = D₂)
      (x : Γ(SchemeWeilDivisor.sheaf D₁, U.unop)),
      (SchemeWeilDivisor.sheafι D₂).app U.unop
        ((eqToHom (congrArg SchemeWeilDivisor.sheaf h)).app U.unop x) =
      (SchemeWeilDivisor.sheafι D₁).app U.unop x := by
    rintro D₁ _ rfl x; simp
  have hL :
      (SchemeWeilDivisor.sheafι (A + B + D)).app U.unop
        (((wTensorPresheafHom A B ▷
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf D)) ≫
          wTensorPresheafHom (A + B) D).app U ((a ⊗ₜ b) ⊗ₜ d)) =
        Scheme.rationalFunctionsMulBilin C U.unop
          (Scheme.rationalFunctionsMulBilin C U.unop
            ((SchemeWeilDivisor.sheafι A).app U.unop a')
            ((SchemeWeilDivisor.sheafι B).app U.unop b'))
          ((SchemeWeilDivisor.sheafι D).app U.unop d') := by
    have hstep :
        ((wTensorPresheafHom A B ▷
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf D)) ≫
          wTensorPresheafHom (A + B) D).app U ((a ⊗ₜ b) ⊗ₜ d) =
        SchemeWeilDivisor.sectionsMulLift (A + B) D U.unop
          (SchemeWeilDivisor.sectionsMulLift A B U.unop (a' ⊗ₜ[Γ(C, U.unop)] b') ⊗ₜ[Γ(C, U.unop)]
            d') := by
      change ModuleCat.Hom.hom (R := C.sheaf.obj.obj U)
          ((SchemeWeilDivisor.tensorPresheafHom (A + B) D).app U)
          (ModuleCat.Hom.hom (R := C.sheaf.obj.obj U)
            ((SchemeWeilDivisor.tensorPresheafHom A B).app U) (a ⊗ₜ b) ⊗ₜ d) = _
      rw [SchemeWeilDivisor.tensorPresheafHom_app, SchemeWeilDivisor.tensorPresheafHom_app]
      rfl
    rw [hstep, SchemeWeilDivisor.sectionsMulLift_tmul, SchemeWeilDivisor.sectionsMulLift_tmul,
      SchemeWeilDivisor.sheafι_app_sectionsMul, SchemeWeilDivisor.sheafι_app_sectionsMul]
  have hR :
      (SchemeWeilDivisor.sheafι (A + B + D)).app U.unop
        (((α_ ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf A))
            ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf B))
            ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf D))).hom ≫
          ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj (wSheaf A) ◁
            wTensorPresheafHom B D) ≫
          wTensorPresheafHom A (B + D) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).map
            (eqToHom (congrArg wSheaf (add_assoc A B D).symm))).app U
            ((a ⊗ₜ b) ⊗ₜ d)) =
        Scheme.rationalFunctionsMulBilin C U.unop
          ((SchemeWeilDivisor.sheafι A).app U.unop a')
          (Scheme.rationalFunctionsMulBilin C U.unop
            ((SchemeWeilDivisor.sheafι B).app U.unop b')
            ((SchemeWeilDivisor.sheafι D).app U.unop d')) := by
    have hstep :
        ((α_ ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf A))
            ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf B))
            ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj
              (wSheaf D))).hom ≫
          ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).obj (wSheaf A) ◁
            wTensorPresheafHom B D) ≫
          wTensorPresheafHom A (B + D) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)).map
            (eqToHom (congrArg wSheaf (add_assoc A B D).symm))).app U
            ((a ⊗ₜ b) ⊗ₜ d) =
        (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_assoc A B D).symm)).app U.unop
          (SchemeWeilDivisor.sectionsMulLift A (B + D) U.unop
            (a' ⊗ₜ[Γ(C, U.unop)]
              SchemeWeilDivisor.sectionsMulLift B D U.unop (b' ⊗ₜ[Γ(C, U.unop)] d'))) := by
      change (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_assoc A B D).symm)).app U.unop
        (ModuleCat.Hom.hom (R := C.sheaf.obj.obj U)
          ((SchemeWeilDivisor.tensorPresheafHom A (B + D)).app U)
          (a ⊗ₜ ModuleCat.Hom.hom (R := C.sheaf.obj.obj U)
            ((SchemeWeilDivisor.tensorPresheafHom B D).app U) (b ⊗ₜ d))) = _
      rw [SchemeWeilDivisor.tensorPresheafHom_app, SchemeWeilDivisor.tensorPresheafHom_app]
      rfl
    rw [hstep, hcast (add_assoc A B D).symm, SchemeWeilDivisor.sectionsMulLift_tmul,
      SchemeWeilDivisor.sectionsMulLift_tmul, SchemeWeilDivisor.sheafι_app_sectionsMul,
      SchemeWeilDivisor.sheafι_app_sectionsMul]
  rw [hL, hR]
  apply (Scheme.rationalFunctionsSectionsEquiv C U.unop).injective
  simp only [Scheme.rationalFunctionsSectionsEquiv_mulBilin, mul_assoc]

private def cUnitIsoZero (hdimC : ∀ x : C, Order.coheight x ≤ 1) :
    (𝟙_ C.Modules) ≅ SchemeWeilDivisor.sheaf 0 :=
  SchemeWeilDivisor.unitIsoSheafZero hdimC

private def cMonoidalTensorSheafIso (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A B : SchemeWeilDivisor C) :
    (SchemeWeilDivisor.sheaf A ⊗ SchemeWeilDivisor.sheaf B : C.Modules) ≅
      SchemeWeilDivisor.sheaf (A + B) :=
  monoidalTensorSheafIso hdimC A B

private lemma cMonoidalTensorSheafIso_right_unit (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A : SchemeWeilDivisor C) :
    (SchemeWeilDivisor.sheaf A ◁ (cUnitIsoZero hdimC).hom) ≫
        (cMonoidalTensorSheafIso hdimC A 0).hom ≫
        eqToHom (congrArg SchemeWeilDivisor.sheaf (add_zero A)) =
      (ρ_ (SchemeWeilDivisor.sheaf A)).hom :=
  monoidalTensorSheafIso_right_unit hdimC A

private lemma cMonoidalTensorSheafIso_assoc (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (A B D : SchemeWeilDivisor C) :
    ((cMonoidalTensorSheafIso hdimC A B).hom ▷ SchemeWeilDivisor.sheaf D) ≫
        (cMonoidalTensorSheafIso hdimC (A + B) D).hom =
      (α_ (SchemeWeilDivisor.sheaf A) (SchemeWeilDivisor.sheaf B)
        (SchemeWeilDivisor.sheaf D)).hom ≫
        (SchemeWeilDivisor.sheaf A ◁ (cMonoidalTensorSheafIso hdimC B D).hom) ≫
        (cMonoidalTensorSheafIso hdimC A (B + D)).hom ≫
        eqToHom (congrArg SchemeWeilDivisor.sheaf (add_assoc A B D).symm) :=
  monoidalTensorSheafIso_assoc hdimC A B D

private def cDegOneIso (hdimC : ∀ x : C, Order.coheight x ≤ 1) (W_C : SchemeWeilDivisor C) :
    (SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.toMon.X 1 ≅
      SchemeWeilDivisor.sheaf W_C :=
  (SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).degreeOneComponentIso.symm ≪≫
    eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdimC W_C)

private def symPowDivisorIsoAux (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (W_C : SchemeWeilDivisor C) :
    ∀ n : ℕ,
      (SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.toMon.X n ≅
        SchemeWeilDivisor.sheaf (n • W_C)
  | 0 =>
    let L := SchemeWeilDivisor.toInvertibleSheaf hdimC W_C
    (@asIso _ _ _ _ L.gradedSymmetricAlgebra.obj.toMon.one L.isIso_one_gradedSymmetricAlgebra).symm
      ≪≫ cUnitIsoZero hdimC ≪≫
      eqToIso (congrArg SchemeWeilDivisor.sheaf (zero_nsmul W_C).symm)
  | n + 1 =>
    let L := SchemeWeilDivisor.toInvertibleSheaf hdimC W_C
    (@asIso _ _ _ _ (L.gradedSymmetricAlgebra.obj.toMon.mul n 1)
        (L.isIso_mul_gradedSymmetricAlgebra n 1)).symm ≪≫
      tensorIso (symPowDivisorIsoAux hdimC W_C n) (cDegOneIso hdimC W_C) ≪≫
      cMonoidalTensorSheafIso hdimC (n • W_C) W_C ≪≫
      eqToIso (congrArg SchemeWeilDivisor.sheaf (succ_nsmul W_C n).symm)

/-- Recursive isomorphism `Sym^n (𝒪_C(W_C)) ≅ 𝒪_C(n • W_C)` on a smooth integral curve
`C`. -/
def symPowDivisorIso (hdimC : ∀ x : C, Order.coheight x ≤ 1) (W_C : SchemeWeilDivisor C)
    (n : ℕ) :
    (SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.X n ≅
      SchemeWeilDivisor.sheaf (n • W_C) :=
  symPowDivisorIsoAux hdimC W_C n

/-- Multiplicativity of `symPowDivisorIso`: graded multiplication on `Sym^* (𝒪_C(W_C))`
corresponds to `cMonoidalTensorSheafIso` on `𝒪_C(i W_C) ⊗ 𝒪_C(j W_C) ≅ 𝒪_C((i + j) W_C)`. -/
private lemma symPowDivisorIso_mul (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (W_C : SchemeWeilDivisor C) (i j : ℕ) :
    ((SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.toMon.mul i j) ≫
        (symPowDivisorIsoAux hdimC W_C (i + j)).hom =
      ((symPowDivisorIsoAux hdimC W_C i).hom ⊗ₘ (symPowDivisorIsoAux hdimC W_C j).hom) ≫
        (cMonoidalTensorSheafIso hdimC (i • W_C) (j • W_C)).hom ≫
        eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm) := by
  let L := SchemeWeilDivisor.toInvertibleSheaf hdimC W_C
  let X : ℕ → C.Modules := L.gradedSymmetricAlgebra.obj.toMon.X
  let s : ∀ n, X n ≅ SchemeWeilDivisor.sheaf (n • W_C) := symPowDivisorIsoAux hdimC W_C
  let d1 : X 1 ≅ SchemeWeilDivisor.sheaf W_C := cDegOneIso hdimC W_C
  change L.gradedSymmetricAlgebra.obj.toMon.mul i j ≫ (s (i + j)).hom =
    ((s i).hom ⊗ₘ (s j).hom) ≫
      (cMonoidalTensorSheafIso hdimC (i • W_C) (j • W_C)).hom ≫
      eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm)
  induction j with
  | zero =>
    have h0 : (0 • W_C : SchemeWeilDivisor C) = 0 := zero_nsmul W_C
    have h_eq :
        (SchemeWeilDivisor.sheaf (i • W_C) ◁
            eqToHom (congrArg SchemeWeilDivisor.sheaf h0.symm)) ≫
          (cMonoidalTensorSheafIso hdimC (i • W_C) (0 • W_C)).hom ≫
          eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i 0).symm) =
        (cMonoidalTensorSheafIso hdimC (i • W_C) 0).hom ≫
          eqToHom (congrArg SchemeWeilDivisor.sheaf (add_zero (i • W_C))) := by
      have hp : ∀ {B₁ B₂ : SchemeWeilDivisor C} (hB : B₁ = B₂),
          (SchemeWeilDivisor.sheaf (i • W_C) ◁
            eqToHom (congrArg SchemeWeilDivisor.sheaf hB)) ≫
            (cMonoidalTensorSheafIso hdimC (i • W_C) B₂).hom =
          (cMonoidalTensorSheafIso hdimC (i • W_C) B₁).hom ≫
            eqToHom (congrArg SchemeWeilDivisor.sheaf (congrArg (i • W_C + ·) hB)) := by
        rintro B₁ _ rfl; simp
      rw [reassoc_of% hp h0.symm, eqToHom_trans]
    have hmo := L.gradedSymmetricAlgebra.obj.toMon.mul_one i
    have hm_eq : L.gradedSymmetricAlgebra.obj.toMon.mul i 0 =
        (X i ◁ inv L.gradedSymmetricAlgebra.obj.toMon.one) ≫
          (ρ_ (X i)).hom ≫
          eqToHom (congrArg X (add_zero i).symm) := by
      rw [← cancel_epi (X i ◁ L.gradedSymmetricAlgebra.obj.toMon.one),
        ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact hmo
    rw [hm_eq]
    have hsym0 : (s 0).hom =
        inv L.gradedSymmetricAlgebra.obj.toMon.one ≫
          (cUnitIsoZero hdimC).hom ≫
          eqToHom (congrArg SchemeWeilDivisor.sheaf h0.symm) := by
      dsimp only [s, symPowDivisorIsoAux, Iso.trans_hom, Iso.symm_hom, asIso_inv, L]
      rfl
    rw [hsym0]
    have hten :
        ((s i).hom ⊗ₘ
          (inv L.gradedSymmetricAlgebra.obj.toMon.one ≫
            (cUnitIsoZero hdimC).hom ≫
            eqToHom (congrArg SchemeWeilDivisor.sheaf h0.symm))) =
        (X i ◁ inv L.gradedSymmetricAlgebra.obj.toMon.one) ≫
          ((s i).hom ▷ 𝟙_ C.Modules) ≫
          (SchemeWeilDivisor.sheaf (i • W_C) ◁ (cUnitIsoZero hdimC).hom) ≫
          (SchemeWeilDivisor.sheaf (i • W_C) ◁
            eqToHom (congrArg SchemeWeilDivisor.sheaf h0.symm)) := by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp, ← Category.assoc ((s i).hom ▷ _),
        ← MonoidalCategory.whisker_exchange]
      simp only [Category.assoc]
    rw [hten]
    simp only [Category.assoc]
    rw [h_eq, cMonoidalTensorSheafIso_right_unit hdimC (i • W_C),
      ← MonoidalCategory.rightUnitor_naturality]
    have heq : eqToHom (congrArg X (add_zero i).symm) = 𝟙 _ := rfl
    rw [heq, Category.id_comp]
    rfl
  | succ j ih =>
    have hstep : ∀ k : ℕ,
        (L.gradedSymmetricAlgebra.obj.toMon.mul k 1) ≫ (s (k + 1)).hom =
        ((s k).hom ⊗ₘ d1.hom) ≫
          (cMonoidalTensorSheafIso hdimC (k • W_C) W_C).hom ≫
          eqToHom (congrArg SchemeWeilDivisor.sheaf (succ_nsmul W_C k).symm) := fun k ↦ by
      dsimp only [s, symPowDivisorIsoAux, Iso.trans_hom, Iso.symm_hom, asIso_inv, tensorIso_hom,
        d1, L]
      rw [IsIso.hom_inv_id_assoc]
      rfl
    have hcancel :
        (X i ◁ L.gradedSymmetricAlgebra.obj.toMon.mul j 1) ≫
          L.gradedSymmetricAlgebra.obj.toMon.mul i (j + 1) ≫ (s (i + (j + 1))).hom =
        (X i ◁ L.gradedSymmetricAlgebra.obj.toMon.mul j 1) ≫
          ((s i).hom ⊗ₘ (s (j + 1)).hom) ≫
          (cMonoidalTensorSheafIso hdimC (i • W_C) ((j + 1) • W_C)).hom ≫
          eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i (j + 1)).symm) := by
      have hass := L.gradedSymmetricAlgebra.obj.toMon.mul_assoc i j 1
      have hL1 :
          (X i ◁ L.gradedSymmetricAlgebra.obj.toMon.mul j 1) ≫
            L.gradedSymmetricAlgebra.obj.toMon.mul i (j + 1) =
          (α_ (X i) (X j) (X 1)).inv ≫
            (L.gradedSymmetricAlgebra.obj.toMon.mul i j ▷ X 1) ≫
            L.gradedSymmetricAlgebra.obj.toMon.mul (i + j) 1 := by
        rw [Iso.eq_inv_comp]
        have heq : eqToHom (congrArg X (add_assoc i j 1).symm) = 𝟙 _ := rfl
        rw [heq, Category.comp_id] at hass
        exact hass.symm
      rw [reassoc_of% hL1]
      change (α_ (X i) (X j) (X 1)).inv ≫
          (L.gradedSymmetricAlgebra.obj.toMon.mul i j ▷ X 1) ≫
          L.gradedSymmetricAlgebra.obj.toMon.mul (i + j) 1 ≫ (s ((i + j) + 1)).hom = _
      rw [hstep (i + j)]
      have hpushL :
          (L.gradedSymmetricAlgebra.obj.toMon.mul i j ▷ X 1) ≫ ((s (i + j)).hom ⊗ₘ d1.hom) =
          (((s i).hom ⊗ₘ (s j).hom) ⊗ₘ d1.hom) ≫
            ((cMonoidalTensorSheafIso hdimC (i • W_C) (j • W_C)).hom ▷
              SchemeWeilDivisor.sheaf W_C) ≫
            (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm) ▷
              SchemeWeilDivisor.sheaf W_C) := by
        calc (L.gradedSymmetricAlgebra.obj.toMon.mul i j ▷ X 1) ≫ ((s (i + j)).hom ⊗ₘ d1.hom)
            = (L.gradedSymmetricAlgebra.obj.toMon.mul i j ≫ (s (i + j)).hom) ⊗ₘ
                (𝟙 (X 1) ≫ d1.hom) := by
              rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_comp_tensorHom]
          _ = (((s i).hom ⊗ₘ (s j).hom) ≫
                ((cMonoidalTensorSheafIso hdimC (i • W_C) (j • W_C)).hom ≫
                  eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm))) ⊗ₘ
                (d1.hom ≫ 𝟙 (SchemeWeilDivisor.sheaf W_C)) := by
              rw [Category.id_comp, Category.comp_id, ih]
          _ = (((s i).hom ⊗ₘ (s j).hom) ⊗ₘ d1.hom) ≫
                (((cMonoidalTensorSheafIso hdimC (i • W_C) (j • W_C)).hom ≫
                  eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm)) ⊗ₘ
                  𝟙 (SchemeWeilDivisor.sheaf W_C)) :=
              (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
          _ = _ := by
              rw [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight]
      rw [reassoc_of% hpushL]
      have hpL : ∀ {A₁ A₂ : SchemeWeilDivisor C} (hA : A₁ = A₂),
          (eqToHom (congrArg SchemeWeilDivisor.sheaf hA) ▷ SchemeWeilDivisor.sheaf W_C) ≫
            (cMonoidalTensorSheafIso hdimC A₂ W_C).hom =
          (cMonoidalTensorSheafIso hdimC A₁ W_C).hom ≫
            eqToHom (congrArg SchemeWeilDivisor.sheaf (congrArg (· + W_C) hA)) := by
        rintro A₁ _ rfl; simp
      have hpR : ∀ {B₁ B₂ : SchemeWeilDivisor C} (hB : B₁ = B₂),
          (SchemeWeilDivisor.sheaf (i • W_C) ◁
            eqToHom (congrArg SchemeWeilDivisor.sheaf hB)) ≫
            (cMonoidalTensorSheafIso hdimC (i • W_C) B₂).hom =
          (cMonoidalTensorSheafIso hdimC (i • W_C) B₁).hom ≫
            eqToHom (congrArg SchemeWeilDivisor.sheaf (congrArg (i • W_C + ·) hB)) := by
        rintro B₁ _ rfl; simp
      rw [reassoc_of% hpL (add_nsmul W_C i j).symm, eqToHom_trans,
        reassoc_of% cMonoidalTensorSheafIso_assoc hdimC (i • W_C) (j • W_C) W_C, eqToHom_trans]
      have hpushR :
          (X i ◁ L.gradedSymmetricAlgebra.obj.toMon.mul j 1) ≫
            ((s i).hom ⊗ₘ (s (j + 1)).hom) =
          ((s i).hom ⊗ₘ ((s j).hom ⊗ₘ d1.hom)) ≫
            (SchemeWeilDivisor.sheaf (i • W_C) ◁
              (cMonoidalTensorSheafIso hdimC (j • W_C) W_C).hom) ≫
            (SchemeWeilDivisor.sheaf (i • W_C) ◁
              eqToHom (congrArg SchemeWeilDivisor.sheaf (succ_nsmul W_C j).symm)) := by
        calc (X i ◁ L.gradedSymmetricAlgebra.obj.toMon.mul j 1) ≫ ((s i).hom ⊗ₘ (s (j + 1)).hom)
            = (𝟙 (X i) ≫ (s i).hom) ⊗ₘ
                (L.gradedSymmetricAlgebra.obj.toMon.mul j 1 ≫ (s (j + 1)).hom) := by
              rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_comp_tensorHom]
          _ = ((s i).hom ≫ 𝟙 (SchemeWeilDivisor.sheaf (i • W_C))) ⊗ₘ
                (((s j).hom ⊗ₘ d1.hom) ≫
                  ((cMonoidalTensorSheafIso hdimC (j • W_C) W_C).hom ≫
                    eqToHom (congrArg SchemeWeilDivisor.sheaf (succ_nsmul W_C j).symm))) := by
              rw [Category.id_comp, Category.comp_id, hstep j]
          _ = ((s i).hom ⊗ₘ ((s j).hom ⊗ₘ d1.hom)) ≫
                (𝟙 (SchemeWeilDivisor.sheaf (i • W_C)) ⊗ₘ
                  ((cMonoidalTensorSheafIso hdimC (j • W_C) W_C).hom ≫
                    eqToHom (congrArg SchemeWeilDivisor.sheaf (succ_nsmul W_C j).symm))) :=
              (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
          _ = _ := by
              rw [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp]
      rw [reassoc_of% hpushR, reassoc_of% hpR (succ_nsmul W_C j).symm, eqToHom_trans]
      have hα := MonoidalCategory.associator_inv_naturality (s i).hom (s j).hom d1.hom
      rw [← reassoc_of% hα, Iso.inv_hom_id_assoc]
    have _ : IsIso (L.gradedSymmetricAlgebra.obj.toMon.mul j 1) :=
      L.isIso_mul_gradedSymmetricAlgebra j 1
    exact (cancel_epi (X i ◁ L.gradedSymmetricAlgebra.obj.toMon.mul j 1)).mp hcancel

/-- On a smooth projective integral curve `C / ℂ` with Weil divisor `W_C`, global sections of
`Sym^n (𝒪_C(W_C))` are canonically `ℂ`-linearly equivalent to the Riemann–Roch space
`L(n W)`. -/
def symPowRiemannRochEquiv [C.Over (Spec (.of ℂ))] [C.IsSeparated]
    (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (hex : ValuativeCriterion.Existence (C ↘ Spec (.of ℂ)))
    (W_C : SchemeWeilDivisor C) (n : ℕ) :
    Γ((SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.X n,
      ⊤) ≃ₗ[ℂ]
      riemannRochSpace
        (n • SchemeWeilDivisor.equivFunctionFieldDivisor (k := ℂ) hex hdimC W_C) :=
  (globalSectionsLinearEquiv (symPowDivisorIso hdimC W_C n)).trans <|
    (SchemeWeilDivisor.globalSectionsEquivRiemannRochSpace hex hdimC (n • W_C)).trans <|
      LinearEquiv.ofEq _ _ (by
        rw [map_nsmul])

/-- `symPowRiemannRochEquiv` intertwines homogeneous graded multiplication `GMul.mul` with
multiplication in the function field `C.functionField`. -/
lemma coe_symPowRiemannRochEquiv_gMul [C.Over (Spec (.of ℂ))] [C.IsSeparated]
    (hdimC : ∀ x : C, Order.coheight x ≤ 1)
    (hex : ValuativeCriterion.Existence (C ↘ Spec (.of ℂ)))
    (W_C : SchemeWeilDivisor C) {i j : ℕ}
    (x : Γ((SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.X i, ⊤))
    (y : Γ((SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.X j, ⊤)) :
    (symPowRiemannRochEquiv hdimC hex W_C (i + j)
        (GradedMonoid.GMul.mul (A := fun n ↦
          Γ((SchemeWeilDivisor.toInvertibleSheaf hdimC W_C).gradedSymmetricAlgebra.obj.X n, ⊤))
          x y) : C.functionField) =
      (symPowRiemannRochEquiv hdimC hex W_C i x : C.functionField) *
        (symPowRiemannRochEquiv hdimC hex W_C j y : C.functionField) := by
  let L := SchemeWeilDivisor.toInvertibleSheaf hdimC W_C
  let X : ℕ → C.Modules := L.gradedSymmetricAlgebra.obj.toMon.X
  have hcast : ∀ {D₁ D₂ : SchemeWeilDivisor C} (h : D₁ = D₂)
      (z : Γ(SchemeWeilDivisor.sheaf D₁, ⊤)),
      (SchemeWeilDivisor.sheafι D₂).app ⊤
        ((eqToHom (congrArg SchemeWeilDivisor.sheaf h)).app ⊤ z) =
      (SchemeWeilDivisor.sheafι D₁).app ⊤ z := by
    rintro D₁ _ rfl z; simp
  have hμ_app : ∀ (A B : SchemeWeilDivisor C) (a : Γ(SchemeWeilDivisor.sheaf A, ⊤))
      (b : Γ(SchemeWeilDivisor.sheaf B, ⊤)),
      (cMonoidalTensorSheafIso hdimC A B).hom.app ⊤
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤)
          (SchemeWeilDivisor.sheaf A) (SchemeWeilDivisor.sheaf B) (a ⊗ₜ b)) =
        SchemeWeilDivisor.sectionsMul A B ⊤ a b := fun A B a b ↦ by
    have hf := congrArg (fun φ ↦ (φ.app (op ⊤)) (a ⊗ₜ b))
      (forget_μ_comp_monoidalTensorSheafIso hdimC A B)
    have hrhs : (wTensorPresheafHom A B).app (op ⊤) (a ⊗ₜ b) =
        SchemeWeilDivisor.sectionsMul A B ⊤ a b := by
      change ModuleCat.Hom.hom (R := C.sheaf.obj.obj (op ⊤))
          ((SchemeWeilDivisor.tensorPresheafHom A B).app (op ⊤)) (a ⊗ₜ b) = _
      rw [SchemeWeilDivisor.tensorPresheafHom_app]
      exact SchemeWeilDivisor.sectionsMulLift_tmul A B ⊤ a b
    exact hf.trans hrhs
  have hmul_eq :
      (symPowDivisorIso hdimC W_C (i + j)).hom.app ⊤
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) x y) =
      (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm)).app ⊤
        (SchemeWeilDivisor.sectionsMul (i • W_C) (j • W_C) ⊤
          ((symPowDivisorIso hdimC W_C i).hom.app ⊤ x)
          ((symPowDivisorIso hdimC W_C j).hom.app ⊤ y)) := by
    change (symPowDivisorIsoAux hdimC W_C (i + j)).hom.app ⊤
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) x y) =
      (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm)).app ⊤
        (SchemeWeilDivisor.sectionsMul (i • W_C) (j • W_C) ⊤
          ((symPowDivisorIsoAux hdimC W_C i).hom.app ⊤ x)
          ((symPowDivisorIsoAux hdimC W_C j).hom.app ⊤ y))
    rw [CommMon.sections_gMul_def]
    have h1 :
        (symPowDivisorIsoAux hdimC W_C (i + j)).hom.app ⊤
          ((L.gradedSymmetricAlgebra.obj.toMon.mul i j).app ⊤
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) (X i) (X j) (x ⊗ₜ y))) =
        (eqToHom (congrArg SchemeWeilDivisor.sheaf (add_nsmul W_C i j).symm)).app ⊤
          ((cMonoidalTensorSheafIso hdimC (i • W_C) (j • W_C)).hom.app ⊤
            (((symPowDivisorIsoAux hdimC W_C i).hom ⊗ₘ
              (symPowDivisorIsoAux hdimC W_C j).hom).app ⊤
              (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) (X i) (X j)
                (x ⊗ₜ y)))) :=
      congrArg (fun φ ↦ φ.app ⊤
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) (X i) (X j) (x ⊗ₜ y)))
        (symPowDivisorIso_mul hdimC W_C i j)
    have hnat :
        (((symPowDivisorIsoAux hdimC W_C i).hom ⊗ₘ (symPowDivisorIsoAux hdimC W_C j).hom).app ⊤
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) (X i) (X j) (x ⊗ₜ y))) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _
          (((symPowDivisorIsoAux hdimC W_C i).hom.app ⊤ x) ⊗ₜ
            ((symPowDivisorIsoAux hdimC W_C j).hom.app ⊤ y)) :=
      (congrArg (fun φ ↦ φ (x ⊗ₜ y))
        (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor ⊤)
          (symPowDivisorIsoAux hdimC W_C i).hom (symPowDivisorIsoAux hdimC W_C j).hom)).symm
    exact h1.trans (by rw [hnat, hμ_app])
  simp only [symPowRiemannRochEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, globalSectionsLinearEquiv, LinearEquiv.coe_ofLinearMap,
    globalSectionsLinear, LinearMap.coe_mk, AddHom.coe_mk,
    SchemeWeilDivisor.coe_globalSectionsEquivRiemannRochSpace_apply]
  rw [hmul_eq, hcast (add_nsmul W_C i j).symm, SchemeWeilDivisor.sheafι_app_sectionsMul,
    Scheme.rationalFunctionsEquiv_mulBilin]

end CurveSymPow

end

end AlgebraicGeometry.K3Projective
