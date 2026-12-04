module

public import PaperLib.CategoryTheory.Presentable.AdamekOmegaChain
import Mathlib.CategoryTheory.Limits.Fubini

/-!
# Pointwise Filtered-Colimit Evaluation and Adámek Chain Stability

We establish pointwise filtered-colimit evaluation for diagrams of $\omega$-cocontinuous functors
and prove filtered-colimit stability of Adámek's initial $\omega$-chains and initial algebra
carriers.

## Main declarations

- `CategoryTheory.OmegaCocontFunctor.evalFunctorComp`: pointwise evaluation functor `P ⥤ D`
  sending `p ↦ (H.obj p).obj (X.obj p)` for `H : P ⥤ OmegaCocontFunctor.{w', w} C D` and
  `X : P ⥤ C`.
- `CategoryTheory.OmegaCocontFunctor.preservesColimitsOfShape_evalFunctorComp`,
  `CategoryTheory.OmegaCocontFunctor.preservesFilteredColimitsOfSize_evalFunctorComp`:
  filtered-colimit preservation of `evalFunctorComp H X` via diagonal finality and Fubini
  interchange.
- `CategoryTheory.OmegaCocontFunctor.adamekChainObjMap`,
  `CategoryTheory.OmegaCocontFunctor.adamekChainObjFunctor`,
  `CategoryTheory.OmegaCocontFunctor.preservesColimitsOfShape_adamekChainObjFunctor`,
  `CategoryTheory.OmegaCocontFunctor.preservesFilteredColimitsOfSize_adamekChainObjFunctor`:
  functoriality and inductive filtered-colimit preservation of stage `n : ℕ` of Adámek's initial
  $\omega$-chain.
- `CategoryTheory.OmegaCocontFunctor.adamekChainFunctor`,
  `CategoryTheory.OmegaCocontFunctor.adamekAlgebraCarrierFunctor`,
  `CategoryTheory.OmegaCocontFunctor.preservesColimitsOfShape_adamekAlgebraCarrierFunctor`,
  `CategoryTheory.OmegaCocontFunctor.preservesFilteredColimitsOfSize_adamekAlgebraCarrierFunctor`:
  functoriality and filtered-colimit preservation of Adámek initial algebra carriers via Fubini
  interchange for sequential and filtered colimits.
- `CategoryTheory.OmegaCocontFunctor.preservesColimitsOfShape_constFunctor`,
  `CategoryTheory.OmegaCocontFunctor.preservesFilteredColimitsOfSize_constFunctor`:
  colimit preservation of the constant-functor embedding `constFunctor`.
- `CategoryTheory.OmegaCocontFunctor.constEvalTypeFunctor`,
  `CategoryTheory.OmegaCocontFunctor.preservesFilteredColimitsOfSize_constEvalTypeFunctor`,
  `CategoryTheory.OmegaCocontFunctor.constNatStepChainObjFunctor`,
  `CategoryTheory.OmegaCocontFunctor.constNatStepAlgebraCarrierFunctor`,
  `CategoryTheory.OmegaCocontFunctor.preservesFilteredColimitsOfSize_constNatStepAlgebraCarrier`,
  `CategoryTheory.OmegaCocontFunctor.constNatStepAlgebraCarrierIsoULiftNat`:
  concrete `Type u` instantiations.
-/

public section

namespace CategoryTheory

open Limits

universe w₂' w₂ w' w v₁ v₂ v₃ u₁ u₂ u₃ u

namespace OmegaCocontFunctor

section EvalFunctorComp

variable {P : Type u₁} [Category.{v₁} P]
  {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]

/-- Pointwise evaluation functor `P ⥤ D` of a diagram `H : P ⥤ OmegaCocontFunctor.{w', w} C D`
at a diagram `X : P ⥤ C`, sending `p ↦ (H.obj p).obj (X.obj p)` and
`f : p ⟶ p'` to `(H.map f).app (X.obj p) ≫ (H.obj p').map (X.map f)`. -/
@[expose] def evalFunctorComp (H : P ⥤ OmegaCocontFunctor.{w', w} C D) (X : P ⥤ C) : P ⥤ D where
  obj p := (H.obj p).toFunctor.obj (X.obj p)
  map {p p'} f := (H.map f).app (X.obj p) ≫ (H.obj p').toFunctor.map (X.map f)
  map_id p := by simp
  map_comp {p₁ p₂ p₃} f g := by
    let φ : (H.obj p₁).toFunctor ⟶ (H.obj p₂).toFunctor := H.map f
    let ψ : (H.obj p₂).toFunctor ⟶ (H.obj p₃).toFunctor := H.map g
    let u : X.obj p₁ ⟶ X.obj p₂ := X.map f
    let v : X.obj p₂ ⟶ X.obj p₃ := X.map g
    have h1 : (H.map (f ≫ g)).app (X.obj p₁) = φ.app (X.obj p₁) ≫ ψ.app (X.obj p₁) :=
      NatTrans.congr_app (H.map_comp f g) (X.obj p₁)
    have h2 : (H.obj p₃).toFunctor.map (X.map (f ≫ g)) =
        (H.obj p₃).toFunctor.map u ≫ (H.obj p₃).toFunctor.map v :=
      (congrArg (H.obj p₃).toFunctor.map (X.map_comp f g)).trans
        ((H.obj p₃).toFunctor.map_comp u v)
    have hnat : ψ.app (X.obj p₁) ≫ (H.obj p₃).toFunctor.map u =
        (H.obj p₂).toFunctor.map u ≫ ψ.app (X.obj p₂) :=
      (ψ.naturality u).symm
    calc
      (H.map (f ≫ g)).app (X.obj p₁) ≫ (H.obj p₃).toFunctor.map (X.map (f ≫ g))
          = (φ.app (X.obj p₁) ≫ ψ.app (X.obj p₁)) ≫
              ((H.obj p₃).toFunctor.map u ≫ (H.obj p₃).toFunctor.map v) :=
            congrArg₂ (· ≫ ·) h1 h2
      _ = φ.app (X.obj p₁) ≫
            (ψ.app (X.obj p₁) ≫ (H.obj p₃).toFunctor.map u) ≫ (H.obj p₃).toFunctor.map v := by
            simp only [Category.assoc]
      _ = φ.app (X.obj p₁) ≫
            ((H.obj p₂).toFunctor.map u ≫ ψ.app (X.obj p₂)) ≫ (H.obj p₃).toFunctor.map v := by
            rw [hnat]
      _ = (φ.app (X.obj p₁) ≫ (H.obj p₂).toFunctor.map u) ≫
            (ψ.app (X.obj p₂) ≫ (H.obj p₃).toFunctor.map v) := by
            simp only [Category.assoc]

/-- Definitional unfolding of `OmegaCocontFunctor.evalFunctorComp`. -/
theorem evalFunctorComp_def (H : P ⥤ OmegaCocontFunctor.{w', w} C D) (X : P ⥤ C) :
    evalFunctorComp H X =
      { obj := fun p ↦ (H.obj p).obj (X.obj p)
        map := fun {p p'} f ↦ (H.map f).app (X.obj p) ≫ (H.obj p').map (X.map f)
        map_id := (evalFunctorComp H X).map_id
        map_comp := (evalFunctorComp H X).map_comp } := rfl

@[simp] theorem evalFunctorComp_obj (H : P ⥤ OmegaCocontFunctor.{w', w} C D) (X : P ⥤ C)
    (p : P) : (evalFunctorComp H X).obj p = (H.obj p).obj (X.obj p) := rfl

@[simp] theorem evalFunctorComp_map (H : P ⥤ OmegaCocontFunctor.{w', w} C D) (X : P ⥤ C)
    {p p' : P} (f : p ⟶ p') :
    (evalFunctorComp H X).map f = (H.map f).app (X.obj p) ≫ (H.obj p').map (X.map f) := rfl

/-- Naturality-commuted formula for `(evalFunctorComp H X).map f`. -/
theorem evalFunctorComp_map_eq (H : P ⥤ OmegaCocontFunctor.{w', w} C D) (X : P ⥤ C)
    {p p' : P} (f : p ⟶ p') :
    (evalFunctorComp H X).map f = (H.obj p).map (X.map f) ≫ (H.map f).app (X.obj p') := by
  rw [evalFunctorComp_map]
  exact ((H.map f).naturality (X.map f)).symm

private lemma ι_colimitFlipIsoCompColim_inv_app {J₁ : Type u₂} [Category.{v₂} J₁]
    {J₂ : Type w} [Category.{w'} J₂] {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfShape J₂ E] (F : J₁ ⥤ J₂ ⥤ E) (j₁ : J₁) (j₂ : J₂) :
    colimit.ι (F.obj j₁) j₂ ≫ (colimitFlipIsoCompColim F).inv.app j₁ =
      (colimit.ι F.flip j₂).app j₁ := by
  have hhom : (colimit.ι F.flip j₂).app j₁ ≫ (colimitFlipIsoCompColim F).hom.app j₁ =
      colimit.ι (F.obj j₁) j₂ := by
    dsimp [colimitFlipIsoCompColim]
    rw [← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom,
      HasColimit.ι_isoOfNatIso_hom]
    simp
  have hinv : (colimitFlipIsoCompColim F).hom.app j₁ ≫
      (colimitFlipIsoCompColim F).inv.app j₁ = 𝟙 _ :=
    NatTrans.congr_app (colimitFlipIsoCompColim F).hom_inv_id j₁
  rw [← hhom, Category.assoc, hinv, Category.comp_id]

/-- Pointwise evaluation `evalFunctorComp H X` preserves colimits of any filtered shape `J`
preserved by both `H` and `X` whenever `D` has `J`-shaped colimits. -/
theorem preservesColimitsOfShape_evalFunctorComp
    (H : P ⥤ OmegaCocontFunctor.{w', w} C D) (X : P ⥤ C)
    (J : Type w) [Category.{w'} J] [IsFiltered J] [HasColimitsOfShape J D]
    [PreservesColimitsOfShape J H] [PreservesColimitsOfShape J X] :
    PreservesColimitsOfShape J (evalFunctorComp H X) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨by
    let HK : J ⥤ C ⥤ D := K ⋙ H ⋙ inclusion.{w', w} C D
    let XK : J ⥤ C := K ⋙ X
    let B : J ⥤ J ⥤ D := XK ⋙ HK.flip
    let eDiag : K ⋙ evalFunctorComp H X ≅ Functor.diag J ⋙ Functor.uncurry.obj B :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {j j'} f ↦ by
        dsimp [B, XK, HK]
        rw [Category.comp_id, Category.id_comp]
        exact evalFunctorComp_map_eq H X (K.map f)
    have hcHK : IsColimit ((H ⋙ inclusion.{w', w} C D).mapCocone c) :=
      isColimitOfPreserves (H ⋙ inclusion.{w', w} C D) hc
    let eHK : colimit HK ≅ (H.obj c.pt).toFunctor :=
      (colimit.isColimit HK).coconePointUniqueUpToIso hcHK
    let eNat : B ⋙ colim ≅ XK ⋙ (H.obj c.pt).toFunctor :=
      Functor.isoWhiskerLeft XK ((colimitFlipIsoCompColim HK.flip).symm ≪≫ eHK)
    have hcX : IsColimit (X.mapCocone c) := isColimitOfPreserves X hc
    have hcHX : IsColimit ((H.obj c.pt).toFunctor.mapCocone (X.mapCocone c)) :=
      isColimitOfPreserves (H.obj c.pt).toFunctor hcX
    let e₁ : colimit (K ⋙ evalFunctorComp H X) ≅
        colimit (Functor.diag J ⋙ Functor.uncurry.obj B) :=
      HasColimit.isoOfNatIso eDiag
    let e₂ : colimit (Functor.diag J ⋙ Functor.uncurry.obj B) ≅ colimit (Functor.uncurry.obj B) :=
      Functor.Final.colimitIso (Functor.diag J) (Functor.uncurry.obj B)
    let e₃ : colimit (Functor.uncurry.obj B) ≅ colimit (B ⋙ colim) :=
      colimitUncurryIsoColimitCompColim B
    let e₄ : colimit (B ⋙ colim) ≅ colimit (XK ⋙ (H.obj c.pt).toFunctor) :=
      HasColimit.isoOfNatIso eNat
    let e₅ : colimit (XK ⋙ (H.obj c.pt).toFunctor) ≅ (evalFunctorComp H X).obj c.pt :=
      (colimit.isColimit (XK ⋙ (H.obj c.pt).toFunctor)).coconePointUniqueUpToIso hcHX
    let e : colimit (K ⋙ evalFunctorComp H X) ≅ (evalFunctorComp H X).obj c.pt :=
      e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅
    have hleg : ∀ j : J,
        colimit.ι (K ⋙ evalFunctorComp H X) j ≫ e.hom = (evalFunctorComp H X).map (c.ι.app j) := by
      intro j
      have h1 : colimit.ι (K ⋙ evalFunctorComp H X) j ≫ e₁.hom =
          colimit.ι (Functor.diag J ⋙ Functor.uncurry.obj B) j :=
        (HasColimit.ι_isoOfNatIso_hom eDiag j).trans (Category.id_comp _)
      have h2 : colimit.ι (Functor.diag J ⋙ Functor.uncurry.obj B) j ≫ e₂.hom =
          colimit.ι (Functor.uncurry.obj B) (j, j) :=
        Functor.Final.ι_colimitIso_hom (Functor.diag J) (Functor.uncurry.obj B) j
      have h3 : colimit.ι (Functor.uncurry.obj B) (j, j) ≫ e₃.hom =
          colimit.ι (B.obj j) j ≫ colimit.ι (B ⋙ colim) j :=
        colimitUncurryIsoColimitCompColim_ι_hom B
      have h4 : colimit.ι (B ⋙ colim) j ≫ e₄.hom =
          eNat.hom.app j ≫ colimit.ι (XK ⋙ (H.obj c.pt).toFunctor) j :=
        HasColimit.ι_isoOfNatIso_hom eNat j
      have hflip : colimit.ι (B.obj j) j ≫ (colimitFlipIsoCompColim HK.flip).inv.app (XK.obj j) =
          (colimit.ι HK j).app (XK.obj j) :=
        ι_colimitFlipIsoCompColim_inv_app HK.flip (XK.obj j) j
      have hHKj : (colimit.ι HK j).app (XK.obj j) ≫ eHK.hom.app (XK.obj j) =
          (H.map (c.ι.app j)).app (X.obj (K.obj j)) := by
        have hcomp : colimit.ι HK j ≫ eHK.hom =
            ((H ⋙ inclusion.{w', w} C D).mapCocone c).ι.app j :=
          IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit HK) hcHK j
        exact NatTrans.congr_app hcomp (XK.obj j)
      have h5 : colimit.ι (XK ⋙ (H.obj c.pt).toFunctor) j ≫ e₅.hom =
          (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)) :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (colimit.isColimit (XK ⋙ (H.obj c.pt).toFunctor)) hcHX j
      have step12 :
          (colimit.ι (K ⋙ evalFunctorComp H X) j ≫ e₁.hom) ≫ e₂.hom =
            colimit.ι (Functor.uncurry.obj B) (j, j) :=
        (congrArg (· ≫ e₂.hom) h1).trans h2
      have step123 :
          ((colimit.ι (K ⋙ evalFunctorComp H X) j ≫ e₁.hom) ≫ e₂.hom) ≫ e₃.hom =
            colimit.ι (B.obj j) j ≫ colimit.ι (B ⋙ colim) j :=
        (congrArg (· ≫ e₃.hom) step12).trans h3
      have step45 :
          colimit.ι (B ⋙ colim) j ≫ e₄.hom ≫ e₅.hom =
            ((colimitFlipIsoCompColim HK.flip).inv.app (XK.obj j) ≫ eHK.hom.app (XK.obj j)) ≫
              (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)) := by
        rw [← Category.assoc, h4, Category.assoc, h5]
        rfl
      have h_e : colimit.ι (K ⋙ evalFunctorComp H X) j ≫ e.hom =
          (((colimit.ι (K ⋙ evalFunctorComp H X) j ≫ e₁.hom) ≫ e₂.hom) ≫ e₃.hom) ≫
            e₄.hom ≫ e₅.hom := by
        simp only [e, Iso.trans_hom, Category.assoc]
      have h_mid :
          (colimit.ι (B.obj j) j ≫ colimit.ι (B ⋙ colim) j) ≫ e₄.hom ≫ e₅.hom =
            colimit.ι (B.obj j) j ≫
              ((colimitFlipIsoCompColim HK.flip).inv.app (XK.obj j) ≫ eHK.hom.app (XK.obj j)) ≫
              (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)) :=
        (Category.assoc _ _ _).trans (congrArg (colimit.ι (B.obj j) j ≫ ·) step45)
      have h_end :
          colimit.ι (B.obj j) j ≫
              ((colimitFlipIsoCompColim HK.flip).inv.app (XK.obj j) ≫ eHK.hom.app (XK.obj j)) ≫
              (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)) =
            (H.map (c.ι.app j)).app (X.obj (K.obj j)) ≫
              (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)) := by
        have h_assoc :
            colimit.ι (B.obj j) j ≫
                ((colimitFlipIsoCompColim HK.flip).inv.app (XK.obj j) ≫ eHK.hom.app (XK.obj j)) ≫
                (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)) =
              ((colimit.ι (B.obj j) j ≫
                  (colimitFlipIsoCompColim HK.flip).inv.app (XK.obj j)) ≫
                  eHK.hom.app (XK.obj j)) ≫
                (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)) := by
          simp only [Category.assoc]
        exact h_assoc.trans
          (congrArg (· ≫ (H.obj c.pt).toFunctor.map (X.map (c.ι.app j)))
            ((congrArg (· ≫ eHK.hom.app (XK.obj j)) hflip).trans hHKj))
      exact h_e.trans ((congrArg (· ≫ e₄.hom ≫ e₅.hom) step123).trans (h_mid.trans h_end))
    exact IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ evalFunctorComp H X))
      (Cocone.ext e hleg)⟩⟩

/-- Pointwise evaluation `evalFunctorComp H X` preserves `{w', w}`-filtered colimits whenever
`H` and `X` preserve `{w', w}`-filtered colimits and `D` has `{w', w}`-small colimits. -/
theorem preservesFilteredColimitsOfSize_evalFunctorComp
    (H : P ⥤ OmegaCocontFunctor.{w', w} C D) (X : P ⥤ C)
    [HasColimitsOfSize.{w', w} D]
    [PreservesFilteredColimitsOfSize.{w', w} H]
    [PreservesFilteredColimitsOfSize.{w', w} X] :
    PreservesFilteredColimitsOfSize.{w', w} (evalFunctorComp H X) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_evalFunctorComp H X J

end EvalFunctorComp

section AdamekChainStability

variable {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]

/-- Morphism at stage `n : ℕ` between initial $\omega$-chains induced by a morphism
`f : p ⟶ p'` in `P`. -/
@[expose] noncomputable def adamekChainObjMap (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] {p p' : P} (f : p ⟶ p') :
    (n : ℕ) → adamekOmegaChainObj (T.obj p).toFunctor n ⟶
      adamekOmegaChainObj (T.obj p').toFunctor n
  | 0 => 𝟙 (⊥_ C)
  | n + 1 =>
      (T.map f).app (adamekOmegaChainObj (T.obj p).toFunctor n) ≫
        (T.obj p').toFunctor.map (adamekChainObjMap T f n)

/-- Definitional unfolding of `OmegaCocontFunctor.adamekChainObjMap`. -/
theorem adamekChainObjMap_def (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    {p p' : P} (f : p ⟶ p') :
    adamekChainObjMap T f = fun n ↦ match n with
      | 0 => 𝟙 (⊥_ C)
      | n + 1 =>
          (T.map f).app (adamekOmegaChainObj (T.obj p).toFunctor n) ≫
            (T.obj p').toFunctor.map (adamekChainObjMap T f n) := by
  funext n; cases n <;> rfl

@[simp] theorem adamekChainObjMap_zero (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    {p p' : P} (f : p ⟶ p') :
    adamekChainObjMap T f 0 = 𝟙 (⊥_ C) := rfl

@[simp] theorem adamekChainObjMap_succ (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    {p p' : P} (f : p ⟶ p') (n : ℕ) :
    adamekChainObjMap T f (n + 1) =
      (T.map f).app (adamekOmegaChainObj (T.obj p).toFunctor n) ≫
        (T.obj p').toFunctor.map (adamekChainObjMap T f n) := rfl

/-- Identity law for `adamekChainObjMap`. -/
theorem adamekChainObjMap_id (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    (p : P) (n : ℕ) :
    adamekChainObjMap T (𝟙 p) n = 𝟙 (adamekOmegaChainObj (T.obj p).toFunctor n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [adamekChainObjMap, ih]

/-- Composition law for `adamekChainObjMap`. -/
theorem adamekChainObjMap_comp (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    {p₁ p₂ p₃ : P} (f : p₁ ⟶ p₂) (g : p₂ ⟶ p₃) (n : ℕ) :
    adamekChainObjMap T (f ≫ g) n = adamekChainObjMap T f n ≫ adamekChainObjMap T g n := by
  induction n with
  | zero =>
    exact (Category.id_comp _).symm
  | succ n ih =>
    let x₁ : C := adamekOmegaChainObj (T.obj p₁).toFunctor n
    let x₂ : C := adamekOmegaChainObj (T.obj p₂).toFunctor n
    let φ : (T.obj p₁).toFunctor ⟶ (T.obj p₂).toFunctor := T.map f
    let ψ : (T.obj p₂).toFunctor ⟶ (T.obj p₃).toFunctor := T.map g
    let u : x₁ ⟶ x₂ := adamekChainObjMap T f n
    let v : x₂ ⟶ adamekOmegaChainObj (T.obj p₃).toFunctor n := adamekChainObjMap T g n
    have h1 : (T.map (f ≫ g)).app x₁ = φ.app x₁ ≫ ψ.app x₁ :=
      NatTrans.congr_app (T.map_comp f g) x₁
    have h2 : (T.obj p₃).toFunctor.map (adamekChainObjMap T (f ≫ g) n) =
        (T.obj p₃).toFunctor.map u ≫ (T.obj p₃).toFunctor.map v :=
      (congrArg (T.obj p₃).toFunctor.map ih).trans ((T.obj p₃).toFunctor.map_comp u v)
    have hnat : ψ.app x₁ ≫ (T.obj p₃).toFunctor.map u =
        (T.obj p₂).toFunctor.map u ≫ ψ.app x₂ :=
      (ψ.naturality u).symm
    have hstep1 :
        (T.map (f ≫ g)).app x₁ ≫ (T.obj p₃).toFunctor.map (adamekChainObjMap T (f ≫ g) n) =
          (φ.app x₁ ≫ ψ.app x₁) ≫
            ((T.obj p₃).toFunctor.map u ≫ (T.obj p₃).toFunctor.map v) :=
      congrArg₂ (· ≫ ·) h1 h2
    have hstep2 :
        (φ.app x₁ ≫ ψ.app x₁) ≫ ((T.obj p₃).toFunctor.map u ≫ (T.obj p₃).toFunctor.map v) =
          φ.app x₁ ≫ (ψ.app x₁ ≫ (T.obj p₃).toFunctor.map u) ≫ (T.obj p₃).toFunctor.map v := by
      simp only [Category.assoc]
    have hstep3 :
        φ.app x₁ ≫ (ψ.app x₁ ≫ (T.obj p₃).toFunctor.map u) ≫ (T.obj p₃).toFunctor.map v =
          φ.app x₁ ≫ ((T.obj p₂).toFunctor.map u ≫ ψ.app x₂) ≫ (T.obj p₃).toFunctor.map v :=
      congrArg (fun k ↦ φ.app x₁ ≫ k ≫ (T.obj p₃).toFunctor.map v) hnat
    have hstep4 :
        φ.app x₁ ≫ ((T.obj p₂).toFunctor.map u ≫ ψ.app x₂) ≫ (T.obj p₃).toFunctor.map v =
          adamekChainObjMap T f (n + 1) ≫ adamekChainObjMap T g (n + 1) := by
      dsimp only [φ, ψ, x₁, x₂, u, v]
      rw [adamekChainObjMap_succ, adamekChainObjMap_succ]
      exact (congrArg ((T.map f).app (adamekOmegaChainObj (T.obj p₁).toFunctor n) ≫ ·)
        (Category.assoc
          ((T.obj p₂).toFunctor.map (adamekChainObjMap T f n))
          ((T.map g).app (adamekOmegaChainObj (T.obj p₂).toFunctor n))
          ((T.obj p₃).toFunctor.map (adamekChainObjMap T g n)))).trans
        (Category.assoc
          ((T.map f).app (adamekOmegaChainObj (T.obj p₁).toFunctor n))
          ((T.obj p₂).toFunctor.map (adamekChainObjMap T f n))
          ((T.map g).app (adamekOmegaChainObj (T.obj p₂).toFunctor n) ≫
            (T.obj p₃).toFunctor.map (adamekChainObjMap T g n))).symm
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

private lemma adamekOmegaChainStep_naturality (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] {p p' : P} (f : p ⟶ p') (k : ℕ) :
    adamekOmegaChainStep (T.obj p).toFunctor k ≫ adamekChainObjMap T f (k + 1) =
      adamekChainObjMap T f k ≫ adamekOmegaChainStep (T.obj p').toFunctor k := by
  induction k with
  | zero =>
    exact initial.hom_ext _ _
  | succ k ih =>
    let x : C := adamekOmegaChainObj (T.obj p).toFunctor k
    let y : C := adamekOmegaChainObj (T.obj p).toFunctor (k + 1)
    let s : x ⟶ y := adamekOmegaChainStep (T.obj p).toFunctor k
    let s' : adamekOmegaChainObj (T.obj p').toFunctor k ⟶
        adamekOmegaChainObj (T.obj p').toFunctor (k + 1) :=
      adamekOmegaChainStep (T.obj p').toFunctor k
    let φ : (T.obj p).toFunctor ⟶ (T.obj p').toFunctor := T.map f
    let m : x ⟶ adamekOmegaChainObj (T.obj p').toFunctor k := adamekChainObjMap T f k
    have hnat : (T.obj p).toFunctor.map s ≫ φ.app y = φ.app x ≫ (T.obj p').toFunctor.map s :=
      φ.naturality s
    have h1 :
        adamekOmegaChainStep (T.obj p).toFunctor (k + 1) ≫ adamekChainObjMap T f (k + 1 + 1) =
          ((T.obj p).toFunctor.map s ≫ φ.app y) ≫
            (T.obj p').toFunctor.map (adamekChainObjMap T f (k + 1)) :=
      (Category.assoc _ _ _).symm
    have h2 :
        ((T.obj p).toFunctor.map s ≫ φ.app y) ≫
            (T.obj p').toFunctor.map (adamekChainObjMap T f (k + 1)) =
          (φ.app x ≫ (T.obj p').toFunctor.map s) ≫
            (T.obj p').toFunctor.map (adamekChainObjMap T f (k + 1)) :=
      congrArg (· ≫ (T.obj p').toFunctor.map (adamekChainObjMap T f (k + 1))) hnat
    have h3 :
        (φ.app x ≫ (T.obj p').toFunctor.map s) ≫
            (T.obj p').toFunctor.map (adamekChainObjMap T f (k + 1)) =
          φ.app x ≫ (T.obj p').toFunctor.map (s ≫ adamekChainObjMap T f (k + 1)) :=
      (Category.assoc _ _ _).trans
        (congrArg (φ.app x ≫ ·) ((T.obj p').toFunctor.map_comp _ _).symm)
    have h4 :
        φ.app x ≫ (T.obj p').toFunctor.map (s ≫ adamekChainObjMap T f (k + 1)) =
          φ.app x ≫ (T.obj p').toFunctor.map (m ≫ s') :=
      congrArg (fun g ↦ φ.app x ≫ (T.obj p').toFunctor.map g) ih
    have h5 :
        φ.app x ≫ (T.obj p').toFunctor.map (m ≫ s') =
          adamekChainObjMap T f (k + 1) ≫ adamekOmegaChainStep (T.obj p').toFunctor (k + 1) :=
      (congrArg (φ.app x ≫ ·) ((T.obj p').toFunctor.map_comp m s')).trans
        (Category.assoc _ _ _).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Naturality of `adamekChainObjMap` along transition morphisms of `adamekOmegaChain`. -/
theorem adamekOmegaChainMap_naturality (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] {p p' : P} (f : p ⟶ p') {m n : ℕ} (h : m ≤ n) :
    adamekOmegaChainMap (T.obj p).toFunctor h ≫ adamekChainObjMap T f n =
      adamekChainObjMap T f m ≫ adamekOmegaChainMap (T.obj p').toFunctor h :=
  Nat.leRec (motive := fun l h' ↦
      adamekOmegaChainMap (T.obj p).toFunctor h' ≫ adamekChainObjMap T f l =
        adamekChainObjMap T f m ≫ adamekOmegaChainMap (T.obj p').toFunctor h')
    (by rw [adamekOmegaChainMap_refl, adamekOmegaChainMap_refl, Category.id_comp, Category.comp_id])
    (fun {l} h' ih ↦ by
      rw [adamekOmegaChainMap_le_succ (T.obj p).toFunctor h',
        adamekOmegaChainMap_le_succ (T.obj p').toFunctor h', Category.assoc,
        adamekOmegaChainStep_naturality, ← Category.assoc, ih, Category.assoc])
    h

/-- Stage-`n` functor `P ⥤ C` sending `p ↦ adamekOmegaChainObj (T.obj p).toFunctor n`. -/
@[expose] noncomputable def adamekChainObjFunctor (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] (n : ℕ) : P ⥤ C where
  obj p := adamekOmegaChainObj (T.obj p).toFunctor n
  map f := adamekChainObjMap T f n
  map_id p := adamekChainObjMap_id T p n
  map_comp f g := adamekChainObjMap_comp T f g n

/-- Definitional unfolding of `OmegaCocontFunctor.adamekChainObjFunctor`. -/
theorem adamekChainObjFunctor_def (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    (n : ℕ) :
    adamekChainObjFunctor T n =
      { obj := fun p ↦ adamekOmegaChainObj (T.obj p).toFunctor n
        map := fun f ↦ adamekChainObjMap T f n
        map_id := fun p ↦ adamekChainObjMap_id T p n
        map_comp := fun f g ↦ adamekChainObjMap_comp T f g n } := rfl

@[simp] theorem adamekChainObjFunctor_obj (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] (n : ℕ) (p : P) :
    (adamekChainObjFunctor T n).obj p = adamekOmegaChainObj (T.obj p).toFunctor n := rfl

@[simp] theorem adamekChainObjFunctor_map (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] (n : ℕ) {p p' : P} (f : p ⟶ p') :
    (adamekChainObjFunctor T n).map f = adamekChainObjMap T f n := rfl

/-- At stage `0`, `adamekChainObjFunctor T 0` is the constant functor at `⊥_ C`. -/
theorem adamekChainObjFunctor_zero_eq (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C] :
    adamekChainObjFunctor T 0 = (Functor.const P).obj (⊥_ C) := rfl

/-- At stage `n + 1`, `adamekChainObjFunctor T (n + 1)` equals
`evalFunctorComp T (adamekChainObjFunctor T n)`. -/
theorem adamekChainObjFunctor_succ_eq (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    (n : ℕ) :
    adamekChainObjFunctor T (n + 1) = evalFunctorComp T (adamekChainObjFunctor T n) := rfl

/-- For every `n : ℕ`, `adamekChainObjFunctor T n` preserves filtered colimits of shape `J`
preserved by `T` whenever `C` has `J`-shaped colimits. -/
theorem preservesColimitsOfShape_adamekChainObjFunctor
    (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    (J : Type w) [Category.{w'} J] [IsFiltered J] [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J T] (n : ℕ) :
    PreservesColimitsOfShape J (adamekChainObjFunctor T n) := by
  induction n with
  | zero =>
    rw [adamekChainObjFunctor_zero_eq]
    exact (preservesFilteredColimitsOfSize_const.{w', w} P (⊥_ C)).preserves_filtered_colimits J
  | succ n _ =>
    rw [adamekChainObjFunctor_succ_eq]
    exact preservesColimitsOfShape_evalFunctorComp T (adamekChainObjFunctor T n) J

/-- For every `n : ℕ`, `adamekChainObjFunctor T n` preserves `{w', w}`-filtered colimits
whenever `T` preserves `{w', w}`-filtered colimits and `C` has `{w', w}`-small colimits. -/
theorem preservesFilteredColimitsOfSize_adamekChainObjFunctor
    (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfSize.{w', w} C]
    [PreservesFilteredColimitsOfSize.{w', w} T] (n : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w} (adamekChainObjFunctor T n) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_adamekChainObjFunctor T J n

/-- Functor `P ⥤ (ℕ ⥤ C)` sending `p ↦ adamekOmegaChain (T.obj p).toFunctor`. -/
@[expose] noncomputable def adamekChainFunctor (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] : P ⥤ (ℕ ⥤ C) where
  obj p := adamekOmegaChain (T.obj p).toFunctor
  map f :=
    { app := adamekChainObjMap T f
      naturality := fun m n u ↦ by
        dsimp only [adamekOmegaChain_obj, adamekOmegaChain_map]
        exact adamekOmegaChainMap_naturality T f u.le }
  map_id p := by
    ext n
    exact adamekChainObjMap_id T p n
  map_comp f g := by
    ext n
    exact adamekChainObjMap_comp T f g n

/-- Definitional unfolding of `OmegaCocontFunctor.adamekChainFunctor`. -/
theorem adamekChainFunctor_def (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C] :
    adamekChainFunctor T =
      { obj := fun p ↦ adamekOmegaChain (T.obj p).toFunctor
        map := fun f ↦
          { app := adamekChainObjMap T f
            naturality := ((adamekChainFunctor T).map f).naturality }
        map_id := (adamekChainFunctor T).map_id
        map_comp := (adamekChainFunctor T).map_comp } := rfl

@[simp] theorem adamekChainFunctor_obj (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    (p : P) :
    (adamekChainFunctor T).obj p = adamekOmegaChain (T.obj p).toFunctor := rfl

@[simp] theorem adamekChainFunctor_map_app (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    {p p' : P} (f : p ⟶ p') (n : ℕ) :
    ((adamekChainFunctor T).map f).app n = adamekChainObjMap T f n := rfl

/-- Functor `P ⥤ C` sending `p : P` to the carrier `(T.obj p).adamekAlgebra.a` of Adámek's
initial algebra for `T.obj p`, with morphisms induced by the cocone map on initial
$\omega$-chains. -/
@[expose] noncomputable def adamekAlgebraCarrierFunctor
    (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C] [HasColimitsOfShape ℕ C] :
    P ⥤ C where
  obj p := (T.obj p).adamekAlgebra.a
  map f := colimMap ((adamekChainFunctor T).map f)
  map_id p := by
    rw [(adamekChainFunctor T).map_id p]
    exact (colim : (ℕ ⥤ C) ⥤ C).map_id ((adamekChainFunctor T).obj p)
  map_comp f g := by
    rw [(adamekChainFunctor T).map_comp f g]
    exact (colim : (ℕ ⥤ C) ⥤ C).map_comp
      ((adamekChainFunctor T).map f) ((adamekChainFunctor T).map g)

/-- Definitional unfolding of `OmegaCocontFunctor.adamekAlgebraCarrierFunctor`. -/
theorem adamekAlgebraCarrierFunctor_def (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] [HasColimitsOfShape ℕ C] :
    adamekAlgebraCarrierFunctor T =
      { obj := fun p ↦ (T.obj p).adamekAlgebra.a
        map := fun f ↦ colimMap ((adamekChainFunctor T).map f)
        map_id := (adamekAlgebraCarrierFunctor T).map_id
        map_comp := (adamekAlgebraCarrierFunctor T).map_comp } := rfl

@[simp] theorem adamekAlgebraCarrierFunctor_obj (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] [HasColimitsOfShape ℕ C] (p : P) :
    (adamekAlgebraCarrierFunctor T).obj p = (T.obj p).adamekAlgebra.a := rfl

@[simp] theorem adamekAlgebraCarrierFunctor_map (T : P ⥤ OmegaCocontFunctor.{w', w} C C)
    [HasInitial C] [HasColimitsOfShape ℕ C] {p p' : P} (f : p ⟶ p') :
    (adamekAlgebraCarrierFunctor T).map f = colimMap ((adamekChainFunctor T).map f) := rfl

@[reassoc] theorem ι_adamekAlgebraCarrierFunctor_map
    (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C] [HasColimitsOfShape ℕ C]
    {p p' : P} (f : p ⟶ p') (n : ℕ) :
    colimit.ι (adamekOmegaChain (T.obj p).toFunctor) n ≫
        (adamekAlgebraCarrierFunctor T).map f =
      adamekChainObjMap T f n ≫ colimit.ι (adamekOmegaChain (T.obj p').toFunctor) n :=
  ι_colimMap ((adamekChainFunctor T).map f) n

/-- The Adámek initial algebra carrier functor `adamekAlgebraCarrierFunctor T` preserves colimits
of any filtered shape `J` preserved by `T` whenever `C` has an initial object, `ℕ`-colimits, and
`J`-colimits. -/
theorem preservesColimitsOfShape_adamekAlgebraCarrierFunctor
    (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C] [HasColimitsOfShape ℕ C]
    (J : Type w) [Category.{w'} J] [IsFiltered J] [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J T] :
    PreservesColimitsOfShape J (adamekAlgebraCarrierFunctor T) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨by
    let G : J ⥤ ℕ ⥤ C := K ⋙ adamekChainFunctor T
    have hc_n : ∀ n : ℕ, IsColimit ((adamekChainObjFunctor T n).mapCocone c) :=
      fun n ↦
        have := preservesColimitsOfShape_adamekChainObjFunctor T J n
        isColimitOfPreserves (adamekChainObjFunctor T n) hc
    let iso_n (n : ℕ) :
        colimit (G.flip.obj n) ≅ (adamekOmegaChain (T.obj c.pt).toFunctor).obj n :=
      (colimit.isColimit (G.flip.obj n)).coconePointUniqueUpToIso (hc_n n)
    let eNat : G.flip ⋙ colim ≅ adamekOmegaChain (T.obj c.pt).toFunctor :=
      NatIso.ofComponents iso_n fun {m n} u ↦ by
        apply colimit.hom_ext
        intro j
        have hlhs : colimit.ι (G.flip.obj m) j ≫ colim.map (G.flip.map u) ≫ (iso_n n).hom =
            adamekOmegaChainMap (T.obj (K.obj j)).toFunctor u.le ≫
              adamekChainObjMap T (c.ι.app j) n := by
          change colimit.ι (G.flip.obj m) j ≫ colimMap (G.flip.map u) ≫ (iso_n n).hom = _
          rw [ι_colimMap_assoc]
          exact congrArg ((G.flip.map u).app j ≫ ·)
            (IsColimit.comp_coconePointUniqueUpToIso_hom
              (colimit.isColimit (G.flip.obj n)) (hc_n n) j)
        have hrhs : colimit.ι (G.flip.obj m) j ≫ (iso_n m).hom ≫
            (adamekOmegaChain (T.obj c.pt).toFunctor).map u =
            adamekChainObjMap T (c.ι.app j) m ≫
              adamekOmegaChainMap (T.obj c.pt).toFunctor u.le := by
          rw [← Category.assoc]
          exact congrArg (· ≫ adamekOmegaChainMap (T.obj c.pt).toFunctor u.le)
            (IsColimit.comp_coconePointUniqueUpToIso_hom
              (colimit.isColimit (G.flip.obj m)) (hc_n m) j)
        exact hlhs.trans ((adamekOmegaChainMap_naturality T (c.ι.app j) u.le).trans hrhs.symm)
    let e₁ : colimit (G ⋙ colim) ≅ colimit (G.flip ⋙ colim) :=
      (colimitFlipCompColimIsoColimitCompColim G).symm
    let e₂ : colimit (G.flip ⋙ colim) ≅ (adamekAlgebraCarrierFunctor T).obj c.pt :=
      HasColimit.isoOfNatIso eNat
    let e : colimit (K ⋙ adamekAlgebraCarrierFunctor T) ≅
        (adamekAlgebraCarrierFunctor T).obj c.pt :=
      e₁ ≪≫ e₂
    have hleg : ∀ j : J,
        colimit.ι (G ⋙ colim) j ≫ e.hom =
          (adamekAlgebraCarrierFunctor T).map (c.ι.app j) := by
      intro j
      apply colimit.hom_ext
      intro n
      have hflip : colimit.ι (G.obj j) n ≫ colimit.ι (G ⋙ colim) j ≫ e₁.hom =
          colimit.ι (G.flip.obj n) j ≫ colimit.ι (G.flip ⋙ colim) n :=
        colimitFlipCompColimIsoColimitCompColim_ι_ι_inv G n j
      have hnat : colimit.ι (G.flip ⋙ colim) n ≫ e₂.hom =
          (iso_n n).hom ≫ colimit.ι (adamekOmegaChain (T.obj c.pt).toFunctor) n :=
        HasColimit.ι_isoOfNatIso_hom eNat n
      have hiso : colimit.ι (G.flip.obj n) j ≫ (iso_n n).hom =
          adamekChainObjMap T (c.ι.app j) n :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (colimit.isColimit (G.flip.obj n)) (hc_n n) j
      have hcomm :
          colimit.ι (G.obj j) n ≫ colimit.ι (G ⋙ colim) j ≫ e.hom =
            (colimit.ι (G.obj j) n ≫ colimit.ι (G ⋙ colim) j ≫ e₁.hom) ≫ e₂.hom := by
        change colimit.ι (G.obj j) n ≫ colimit.ι (G ⋙ colim) j ≫ (e₁.hom ≫ e₂.hom) = _
        exact (congrArg (colimit.ι (G.obj j) n ≫ ·)
          (Category.assoc (colimit.ι (G ⋙ colim) j) e₁.hom e₂.hom).symm).trans
          (Category.assoc (colimit.ι (G.obj j) n) (colimit.ι (G ⋙ colim) j ≫ e₁.hom) e₂.hom).symm
      have hstep1 :
          (colimit.ι (G.obj j) n ≫ colimit.ι (G ⋙ colim) j ≫ e₁.hom) ≫ e₂.hom =
            (colimit.ι (G.flip.obj n) j ≫ (iso_n n).hom) ≫
              colimit.ι (adamekOmegaChain (T.obj c.pt).toFunctor) n :=
        (congrArg (· ≫ e₂.hom) hflip).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (colimit.ι (G.flip.obj n) j ≫ ·) hnat).trans
              (Category.assoc _ _ _).symm))
      have hstep2 :
          (colimit.ι (G.flip.obj n) j ≫ (iso_n n).hom) ≫
              colimit.ι (adamekOmegaChain (T.obj c.pt).toFunctor) n =
            colimit.ι (G.obj j) n ≫ (adamekAlgebraCarrierFunctor T).map (c.ι.app j) :=
        (congrArg (· ≫ colimit.ι (adamekOmegaChain (T.obj c.pt).toFunctor) n) hiso).trans
          (ι_adamekAlgebraCarrierFunctor_map T (c.ι.app j) n).symm
      exact hcomm.trans (hstep1.trans hstep2)
    exact IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ adamekAlgebraCarrierFunctor T))
      (Cocone.ext e fun j ↦ hleg j)⟩⟩

/-- The Adámek initial algebra carrier functor `adamekAlgebraCarrierFunctor T` preserves
`{w', w}`-filtered colimits whenever `T` preserves `{w', w}`-filtered colimits and `C` has an
initial object, `ℕ`-colimits, and `{w', w}`-small colimits. -/
theorem preservesFilteredColimitsOfSize_adamekAlgebraCarrierFunctor
    (T : P ⥤ OmegaCocontFunctor.{w', w} C C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [HasColimitsOfSize.{w', w} C]
    [PreservesFilteredColimitsOfSize.{w', w} T] :
    PreservesFilteredColimitsOfSize.{w', w} (adamekAlgebraCarrierFunctor T) where
  preserves_filtered_colimits J _ _ :=
    preservesColimitsOfShape_adamekAlgebraCarrierFunctor T J

end AdamekChainStability

section ConstFunctor

/-- The constant-functor embedding `constFunctor.{w', w} C D : D ⥤ OmegaCocontFunctor.{w', w} C D`
preserves colimits of any shape `J`. -/
theorem preservesColimitsOfShape_constFunctor
    (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (J : Type w₂) [Category.{w₂'} J] :
    PreservesColimitsOfShape J (constFunctor.{w', w} C D) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨
    { desc := fun s ↦
        { app := fun x ↦ hc.desc
            { pt := s.pt.obj x
              ι :=
                { app := fun j ↦ (s.ι.app j).app x
                  naturality := fun j₁ j₂ f ↦ by
                    have hw := NatTrans.congr_app (s.w f) x
                    dsimp at hw ⊢
                    exact hw.trans (Category.comp_id _).symm } }
          naturality := fun x y g ↦ by
            apply hc.hom_ext
            intro j
            let v : c.pt ⟶ s.pt.obj x := hc.desc
              { pt := s.pt.obj x
                ι := { app := fun j' ↦ (s.ι.app j').app x
                       naturality := fun j₁ j₂ f ↦ by
                         have hw := NatTrans.congr_app (s.w f) x
                         dsimp at hw ⊢
                         exact hw.trans (Category.comp_id _).symm } }
            let w : c.pt ⟶ s.pt.obj y := hc.desc
              { pt := s.pt.obj y
                ι := { app := fun j' ↦ (s.ι.app j').app y
                       naturality := fun j₁ j₂ f ↦ by
                         have hw := NatTrans.congr_app (s.w f) y
                         dsimp at hw ⊢
                         exact hw.trans (Category.comp_id _).symm } }
            have hfac_y : c.ι.app j ≫ w = (s.ι.app j).app y := hc.fac _ j
            have hfac_x : c.ι.app j ≫ v = (s.ι.app j).app x := hc.fac _ j
            have hnat : (s.ι.app j).app x ≫ s.pt.toFunctor.map g = (s.ι.app j).app y := by
              have hn := (s.ι.app j).naturality g
              dsimp at hn
              exact hn.symm.trans (Category.id_comp _)
            have hid :
                c.ι.app j ≫ ((constFunctor.{w', w} C D).mapCocone c).pt.toFunctor.map g ≫ w =
                  c.ι.app j ≫ w :=
              congrArg (c.ι.app j ≫ ·) (Category.id_comp w)
            exact hid.trans
              (hfac_y.trans (hnat.symm.trans
                ((congrArg (· ≫ s.pt.toFunctor.map g) hfac_x.symm).trans
                  (Category.assoc _ _ _)))) }
      fac := fun s j ↦ by
        ext x
        exact hc.fac _ j
      uniq := fun s m hm ↦ by
        ext x
        apply hc.hom_ext
        intro j
        have hfac :
            c.ι.app j ≫
              hc.desc
                { pt := s.pt.obj x
                  ι :=
                    { app := fun j' ↦ (s.ι.app j').app x
                      naturality := fun j₁ j₂ f ↦ by
                        have hw := NatTrans.congr_app (s.w f) x
                        dsimp at hw ⊢
                        exact hw.trans (Category.comp_id _).symm } } =
              (s.ι.app j).app x := hc.fac _ j
        exact (NatTrans.congr_app (hm j) x).trans hfac.symm }⟩⟩

/-- The constant-functor embedding `constFunctor.{w', w} C D` preserves filtered colimits of
every size. -/
theorem preservesFilteredColimitsOfSize_constFunctor
    (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    PreservesFilteredColimitsOfSize.{w', w} (constFunctor.{w', w} C D) where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_constFunctor C D J

end ConstFunctor

section TypeExamples

/-- Pointwise evaluation of `constFunctor (Type u) (Type u)` along the identity functor
`𝟭 (Type u)`. -/
@[expose] def constEvalTypeFunctor : Type u ⥤ Type u :=
  evalFunctorComp (constFunctor.{u, u} (Type u) (Type u)) (𝟭 (Type u))

/-- Definitional unfolding of `OmegaCocontFunctor.constEvalTypeFunctor`. -/
theorem constEvalTypeFunctor_def :
    constEvalTypeFunctor.{u} =
      evalFunctorComp (constFunctor.{u, u} (Type u) (Type u)) (𝟭 (Type u)) := rfl

@[simp] theorem constEvalTypeFunctor_obj (A : Type u) :
    constEvalTypeFunctor.{u}.obj A = A := rfl

@[simp] theorem constEvalTypeFunctor_map {A B : Type u} (f : A ⟶ B) :
    constEvalTypeFunctor.{u}.map f = 𝟙 A ≫ f := rfl

/-- `constEvalTypeFunctor.{u}` preserves `{u, u}`-filtered colimits. -/
theorem preservesFilteredColimitsOfSize_constEvalTypeFunctor :
    PreservesFilteredColimitsOfSize.{u, u} constEvalTypeFunctor.{u} := by
  have := preservesFilteredColimitsOfSize_constFunctor.{u, u, u, u} (Type u) (Type u)
  exact preservesFilteredColimitsOfSize_evalFunctorComp
    (constFunctor.{u, u} (Type u) (Type u)) (𝟭 (Type u))

/-- Stage-`n` Adámek initial chain functor in `Type u` for the constant `natStepFunctor`
diagram indexed by `Discrete (ULift.{u} PUnit.{1})`. -/
@[expose] noncomputable def constNatStepChainObjFunctor (n : ℕ) :
    Discrete (ULift.{u} PUnit.{1}) ⥤ Type u :=
  adamekChainObjFunctor
    ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj natStepFunctor.{u}) n

/-- Definitional unfolding of `OmegaCocontFunctor.constNatStepChainObjFunctor`. -/
theorem constNatStepChainObjFunctor_def (n : ℕ) :
    constNatStepChainObjFunctor.{u} n =
      adamekChainObjFunctor
        ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj natStepFunctor.{u}) n := rfl

@[simp] theorem constNatStepChainObjFunctor_obj (n : ℕ)
    (p : Discrete (ULift.{u} PUnit.{1})) :
    (constNatStepChainObjFunctor.{u} n).obj p =
      adamekOmegaChainObj natStepFunctor.{u}.toFunctor n := rfl

/-- `constNatStepChainObjFunctor.{u} n` preserves `{u, u}`-filtered colimits for every
`n : ℕ`. -/
theorem preservesFilteredColimitsOfSize_constNatStepChainObjFunctor (n : ℕ) :
    PreservesFilteredColimitsOfSize.{u, u} (constNatStepChainObjFunctor.{u} n) := by
  have := preservesFilteredColimitsOfSize_const.{u, u}
    (Discrete (ULift.{u} PUnit.{1})) natStepFunctor.{u}
  exact preservesFilteredColimitsOfSize_adamekChainObjFunctor
    ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj natStepFunctor.{u}) n

/-- Adámek initial algebra carrier functor in `Type u` for the constant `natStepFunctor`
diagram indexed by `Discrete (ULift.{u} PUnit.{1})`. -/
@[expose] noncomputable def constNatStepAlgebraCarrierFunctor :
    Discrete (ULift.{u} PUnit.{1}) ⥤ Type u :=
  adamekAlgebraCarrierFunctor
    ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj natStepFunctor.{u})

/-- Definitional unfolding of `OmegaCocontFunctor.constNatStepAlgebraCarrierFunctor`. -/
theorem constNatStepAlgebraCarrierFunctor_def :
    constNatStepAlgebraCarrierFunctor.{u} =
      adamekAlgebraCarrierFunctor
        ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj natStepFunctor.{u}) := rfl

@[simp] theorem constNatStepAlgebraCarrierFunctor_obj
    (p : Discrete (ULift.{u} PUnit.{1})) :
    constNatStepAlgebraCarrierFunctor.{u}.obj p = natStepAdamekAlgebra.{u}.a := rfl

/-- `constNatStepAlgebraCarrierFunctor.{u}` preserves `{u, u}`-filtered colimits. -/
theorem preservesFilteredColimitsOfSize_constNatStepAlgebraCarrier :
    PreservesFilteredColimitsOfSize.{u, u} constNatStepAlgebraCarrierFunctor.{u} := by
  have := preservesFilteredColimitsOfSize_const.{u, u}
    (Discrete (ULift.{u} PUnit.{1})) natStepFunctor.{u}
  exact preservesFilteredColimitsOfSize_adamekAlgebraCarrierFunctor
    ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj natStepFunctor.{u})

/-- Canonical isomorphism in `Type u` identifying every value of
`constNatStepAlgebraCarrierFunctor.{u}` with `ULift.{u} ℕ`. -/
@[expose] noncomputable def constNatStepAlgebraCarrierIsoULiftNat
    (p : Discrete (ULift.{u} PUnit.{1})) :
    constNatStepAlgebraCarrierFunctor.{u}.obj p ≅ ULift.{u} ℕ :=
  (Endofunctor.Algebra.forget _).mapIso natStepAdamekAlgebraIsoULiftNat.{u}

/-- Definitional unfolding of `OmegaCocontFunctor.constNatStepAlgebraCarrierIsoULiftNat`. -/
theorem constNatStepAlgebraCarrierIsoULiftNat_def
    (p : Discrete (ULift.{u} PUnit.{1})) :
    constNatStepAlgebraCarrierIsoULiftNat.{u} p =
      (Endofunctor.Algebra.forget _).mapIso natStepAdamekAlgebraIsoULiftNat.{u} := rfl

end TypeExamples

end OmegaCocontFunctor

end CategoryTheory
