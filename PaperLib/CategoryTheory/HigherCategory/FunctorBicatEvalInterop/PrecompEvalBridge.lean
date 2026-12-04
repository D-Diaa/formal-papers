module

public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Biequivalence
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

import PaperLib.CategoryTheory.Bicategory.Homotopy
import PaperLib.CategoryTheory.HigherDimensional.Biequivalence
import PaperLib.CategoryTheory.HigherDimensional.InternalEquivalence
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.FinCases

/-!
# Interoperability of Precomposition, Evaluation, and Biequivalence on Functor Bicategories

This module establishes the formal bridge between pseudofunctor precomposition
(`CategoryTheory.Pseudofunctor.precomp`, `precompNatTrans`, `precompNatTransId`,
`precompNatTransComp`, `precompNatIso` from
`TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp`), precomposition unitors and
biequivalences (`precompIdHom`, `precompIdInv`, `precompIdEquiv`, `precompCompHom`,
`precompCompInv`, `precompCompEquiv`, `precompBiequivalence` from
`TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Biequivalence`), and pointwise evaluation
(`TauCeti.CategoryTheory.Pseudofunctor.eval`, `evaluationMap`, `evaluationMap₂`,
`evaluationMapId`, `evaluationMapComp`, `evaluation` from
`TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation`).

## Main declarations

* `CategoryTheory.FunctorBicatColaxInterop.eval_comp_precomp_pseudofunctor_simp`:
  exact pseudofunctor identity `(precomp C P).comp (eval C x) = eval C (P.obj x)` for any
  pseudofunctor `P : B ⥤ᵖ B'` and object `x : B`.
* `CategoryTheory.FunctorBicatColaxInterop.evalCompPrecompHom`,
  `CategoryTheory.FunctorBicatColaxInterop.evalCompPrecompInv`,
  `CategoryTheory.FunctorBicatColaxInterop.evalCompPrecompEquiv`,
  `CategoryTheory.FunctorBicatColaxInterop.evalCompPrecompEquiv_counit_inv_as_app`,
  `CategoryTheory.FunctorBicatColaxInterop.evalCompPrecompEvaluationMapNatIso`,
  `CategoryTheory.FunctorBicatColaxInterop.evalCompPrecomp_evaluationMap_coh`:
  explicit internal adjoint equivalence `(precomp C P).comp (eval C x) ≌ eval C (P.obj x)`
  and natural coherence intertwining `(precomp C P).whiskerLeft (evaluationMap f)` with
  `evaluationMap (P.map f)`, together with componentwise modification preservation.
* `CategoryTheory.FunctorBicatColaxInterop.precompIdHom_evaluationMap_coh_simp`,
  `CategoryTheory.FunctorBicatColaxInterop.precompIdInv_evaluationMap_coh_simp`,
  `CategoryTheory.FunctorBicatColaxInterop.precompCompHom_evaluationMap_coh`,
  `CategoryTheory.FunctorBicatColaxInterop.precompCompHom_eval_app`,
  `CategoryTheory.FunctorBicatColaxInterop.precompCompInv_eval_app`:
  evaluation-naturality coherence and componentwise evaluation for the identity and composite
  pullback unitors `precompIdHom`, `precompIdInv`, `precompCompHom`, and `precompCompInv`.
* `CategoryTheory.FunctorBicatColaxInterop.precompNatTrans_eval_componentwise_simp`,
  `CategoryTheory.FunctorBicatColaxInterop.precompNatTransId_eval_app`,
  `CategoryTheory.FunctorBicatColaxInterop.precompNatTransComp_eval_app`,
  `CategoryTheory.FunctorBicatColaxInterop.precompBiequivalenceEvalUnitEquiv`,
  `CategoryTheory.FunctorBicatColaxInterop.precompBiequivalence_eval_unit_app`:
  componentwise evaluation of `precompNatTrans`, `precompNatTransId`, `precompNatTransComp`,
  `precompNatIso`, and `precompBiequivalence`.
* `CategoryTheory.FunctorBicatColaxInterop.exists_nontrivial_precomp_eval_bridge`,
  `CategoryTheory.FunctorBicatColaxInterop.exists_cat_precomp_eval_biequiv_witness`:
  non-vacuity witnesses on nontrivial indexing categories, `SingleObj`, and `Cat`.
-/

public section

namespace CategoryTheory.FunctorBicatColaxInterop

open CategoryTheory Bicategory CategoryTheory.Pseudofunctor
open TauCeti.CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### 1. Intertwining Evaluation and Pseudofunctor Precomposition -/

section EvalPrecomp

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  (C : Type u₃) [Bicategory.{w₃, v₃} C]
  (P : B ⥤ᵖ B')

/-- On objects, evaluating after precomposing by `P` equals evaluating at `P.obj x`. -/
theorem eval_comp_precomp_obj (x : B) (F : B' ⥤ᵖ C) :
    ((precomp C P).comp (eval C x)).obj F = (eval C (P.obj x)).obj F :=
  rfl

/-- On strong transformations, evaluating after precomposing by `P` equals evaluating at
`P.obj x`. -/
theorem eval_comp_precomp_map (x : B) {F G : B' ⥤ᵖ C} (η : F ⟶ G) :
    ((precomp C P).comp (eval C x)).map η = (eval C (P.obj x)).map η :=
  rfl

/-- On modifications, evaluating after precomposing by `P` equals evaluating at `P.obj x`. -/
theorem eval_comp_precomp_map₂ (x : B) {F G : B' ⥤ᵖ C} {η θ : F ⟶ G} (m : η ⟶ θ) :
    ((precomp C P).comp (eval C x)).map₂ m = (eval C (P.obj x)).map₂ m :=
  rfl

/-- The unit comparison `mapId` of `(precomp C P).comp (eval C x)` agrees with `eval C (P.obj x)`.
-/
theorem eval_comp_precomp_mapId (x : B) (F : B' ⥤ᵖ C) :
    ((precomp C P).comp (eval C x)).mapId F = (eval C (P.obj x)).mapId F := by
  ext
  change (eval C x).map₂ (P.whiskerLeftId F).hom ≫ 𝟙 _ = 𝟙 _
  rw [eval_map₂, whiskerLeftId_hom_as_app]
  exact Category.comp_id _

/-- The composition comparison `mapComp` of `(precomp C P).comp (eval C x)` agrees with
`eval C (P.obj x)`. -/
theorem eval_comp_precomp_mapComp (x : B) {F G H : B' ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) :
    ((precomp C P).comp (eval C x)).mapComp η θ = (eval C (P.obj x)).mapComp η θ := by
  ext
  change (eval C x).map₂ (P.whiskerLeftComp η θ).hom ≫ 𝟙 _ = 𝟙 _
  rw [eval_map₂, whiskerLeftComp_hom_as_app]
  exact Category.comp_id _

private lemma pseudofunctor_eq_of_components {D : Type u₁} [Bicategory.{w₁, v₁} D]
    {E : Type u₂} [Bicategory.{w₂, v₂} E]
    {P₀ : PrelaxFunctor D E}
    {id₁ id₂ : ∀ a, P₀.map (𝟙 a) ≅ 𝟙 (P₀.obj a)}
    {comp₁ comp₂ : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c),
      P₀.map (f ≫ g) ≅ P₀.map f ≫ P₀.map g}
    {wl₁ wl₂ wr₁ wr₂ ass₁ ass₂ lu₁ lu₂ ru₁ ru₂}
    (hid : id₁ = id₂)
    (hcomp : @comp₁ = @comp₂) :
    ({ toPrelaxFunctor := P₀, mapId := id₁, mapComp := comp₁,
       map₂_whisker_left := wl₁, map₂_whisker_right := wr₁,
       map₂_associator := ass₁, map₂_left_unitor := lu₁,
       map₂_right_unitor := ru₁ } : D ⥤ᵖ E) =
      { toPrelaxFunctor := P₀, mapId := id₂, mapComp := comp₂,
        map₂_whisker_left := wl₂, map₂_whisker_right := wr₂,
        map₂_associator := ass₂, map₂_left_unitor := lu₂,
        map₂_right_unitor := ru₂ } := by
  subst hid hcomp
  rfl

/-- Exact pseudofunctor identity intertwining evaluation and precomposition:
`(precomp C P).comp (eval C x) = eval C (P.obj x)`. -/
theorem eval_comp_precomp_pseudofunctor_simp (x : B) :
    (precomp C P).comp (eval C x) = eval C (P.obj x) := by
  have hid : (fun F : B' ⥤ᵖ C ↦ ((precomp C P).comp (eval C x)).mapId F) =
      (fun F : B' ⥤ᵖ C ↦ (eval C (P.obj x)).mapId F) :=
    funext (eval_comp_precomp_mapId C P x)
  have hcomp : (fun {F G H : B' ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) ↦
        ((precomp C P).comp (eval C x)).mapComp η θ) =
      (fun {F G H : B' ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) ↦
        (eval C (P.obj x)).mapComp η θ) := by
    funext F G H η θ
    exact eval_comp_precomp_mapComp C P x η θ
  exact pseudofunctor_eq_of_components hid hcomp

/-- Strong transformation `(precomp C P).comp (eval C x) ⟶ eval C (P.obj x)` with identity
components and unitor naturality isomorphisms. -/
@[expose] def evalCompPrecompHom (x : B) :
    (precomp C P).comp (eval C x) ⟶ eval C (P.obj x) where
  app F := 𝟙 (F.obj (P.obj x))
  naturality η := ρ_ (η.app (P.obj x)) ≪≫ (λ_ (η.app (P.obj x))).symm
  naturality_naturality Θ :=
    rightUnitor_trans_leftUnitor_symm_naturality (Θ.as.app (P.obj x))
  naturality_id F :=
    rightUnitor_trans_leftUnitor_symm_naturality_id _ _ rfl
      (by rw [eval_comp_precomp_mapId, eval_mapId, Iso.refl_hom]; rfl)
  naturality_comp η θ :=
    rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _ rfl
      (by rw [eval_comp_precomp_mapComp, eval_mapComp, Iso.refl_hom]; rfl)

/-- Definitional component of `evalCompPrecompHom`. -/
@[simp]
theorem evalCompPrecompHom_app (x : B) (F : B' ⥤ᵖ C) :
    (evalCompPrecompHom C P x).app F = 𝟙 (F.obj (P.obj x)) :=
  rfl

/-- Naturality isomorphism of `evalCompPrecompHom` at a strong transformation `η`. -/
@[simp]
theorem evalCompPrecompHom_naturality (x : B) {F G : B' ⥤ᵖ C} (η : F ⟶ G) :
    (evalCompPrecompHom C P x).naturality η =
      ρ_ (η.app (P.obj x)) ≪≫ (λ_ (η.app (P.obj x))).symm :=
  rfl

/-- Inverse strong transformation `eval C (P.obj x) ⟶ (precomp C P).comp (eval C x)` with
identity components and unitor naturality isomorphisms. -/
@[expose] def evalCompPrecompInv (x : B) :
    eval C (P.obj x) ⟶ (precomp C P).comp (eval C x) where
  app F := 𝟙 (F.obj (P.obj x))
  naturality η := ρ_ (η.app (P.obj x)) ≪≫ (λ_ (η.app (P.obj x))).symm
  naturality_naturality Θ :=
    rightUnitor_trans_leftUnitor_symm_naturality (Θ.as.app (P.obj x))
  naturality_id F :=
    rightUnitor_trans_leftUnitor_symm_naturality_id _ _
      (by rw [eval_comp_precomp_mapId, eval_mapId, Iso.refl_hom]; rfl) rfl
  naturality_comp η θ :=
    rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _
      (by rw [eval_comp_precomp_mapComp, eval_mapComp, Iso.refl_hom]; rfl) rfl

/-- Definitional component of `evalCompPrecompInv`. -/
@[simp]
theorem evalCompPrecompInv_app (x : B) (F : B' ⥤ᵖ C) :
    (evalCompPrecompInv C P x).app F = 𝟙 (F.obj (P.obj x)) :=
  rfl

/-- Naturality isomorphism of `evalCompPrecompInv` at a strong transformation `η`. -/
@[simp]
theorem evalCompPrecompInv_naturality (x : B) {F G : B' ⥤ᵖ C} (η : F ⟶ G) :
    (evalCompPrecompInv C P x).naturality η =
      ρ_ (η.app (P.obj x)) ≪≫ (λ_ (η.app (P.obj x))).symm :=
  rfl

/-- Internal adjoint equivalence `(precomp C P).comp (eval C x) ≌ eval C (P.obj x)` in the
functor bicategory `((B' ⥤ᵖ C) ⥤ᵖ C)`. -/
@[expose] def evalCompPrecompEquiv (x : B) :
    (precomp C P).comp (eval C x) ≌ eval C (P.obj x) :=
  Equivalence.mkOfAdjointifyCounit (f := evalCompPrecompHom C P x) (g := evalCompPrecompInv C P x)
    (StrongTrans.isoMk
      (fun F ↦ (λ_ (𝟙 (F.obj (P.obj x)))).symm)
      (fun η ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv (η.app (P.obj x))))
    (StrongTrans.isoMk
      (fun F ↦ λ_ (𝟙 (F.obj (P.obj x))))
      (fun η ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor (η.app (P.obj x))))

/-- The forward strong transformation of `evalCompPrecompEquiv` is `evalCompPrecompHom`. -/
@[simp]
theorem evalCompPrecompEquiv_hom (x : B) :
    (evalCompPrecompEquiv C P x).hom = evalCompPrecompHom C P x :=
  rfl

/-- The inverse strong transformation of `evalCompPrecompEquiv` is `evalCompPrecompInv`. -/
@[simp]
theorem evalCompPrecompEquiv_inv (x : B) :
    (evalCompPrecompEquiv C P x).inv = evalCompPrecompInv C P x :=
  rfl

/-- Componentwise unit isomorphism of `evalCompPrecompEquiv`. -/
@[simp]
theorem evalCompPrecompEquiv_unit_hom_as_app (x : B) (F : B' ⥤ᵖ C) :
    ((evalCompPrecompEquiv C P x).unit.hom.as.app F) = (λ_ (𝟙 (F.obj (P.obj x)))).inv :=
  rfl

/-- Componentwise inverse unit isomorphism of `evalCompPrecompEquiv`. -/
@[simp]
theorem evalCompPrecompEquiv_unit_inv_as_app (x : B) (F : B' ⥤ᵖ C) :
    ((evalCompPrecompEquiv C P x).unit.inv.as.app F) = (λ_ (𝟙 (F.obj (P.obj x)))).hom :=
  rfl

/-- Adjointified counit component of `evalCompPrecompEquiv` remains the left unitor. -/
@[simp]
theorem evalCompPrecompEquiv_counit_hom_as_app (x : B) (F : B' ⥤ᵖ C) :
    ((evalCompPrecompEquiv C P x).counit.hom.as.app F) = (λ_ (𝟙 (F.obj (P.obj x)))).hom := by
  simp only [evalCompPrecompEquiv, Equivalence.mkOfAdjointifyCounit, adjointifyCounit,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, rightZigzagIso_hom, rightZigzag,
    bicategoricalComp, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, whiskerRightIso_hom, Iso.refl_hom,
    Bicategory.id_whiskerRight, Category.id_comp]
  have h (X : C) :
      𝟙 X ◁ ((ρ_ (𝟙 X)).inv ≫ (𝟙 X ◁ (λ_ (𝟙 X)).inv ≫ (α_ (𝟙 X) (𝟙 X) (𝟙 X)).inv ≫
        (λ_ (𝟙 X)).hom ▷ 𝟙 X) ≫ (λ_ (𝟙 X)).hom) ≫ (λ_ (𝟙 X)).hom = (λ_ (𝟙 X)).hom := by
    bicategory
  exact h _

/-- Adjointified inverse counit component of `evalCompPrecompEquiv` remains the inverse left
unitor. -/
@[simp]
theorem evalCompPrecompEquiv_counit_inv_as_app (x : B) (F : B' ⥤ᵖ C) :
    ((evalCompPrecompEquiv C P x).counit.inv.as.app F) =
      (λ_ (𝟙 (F.obj (P.obj x)))).inv := by
  have h1 := congrArg (fun m ↦ m.as.app F) (evalCompPrecompEquiv C P x).counit.hom_inv_id
  simp only [StrongTrans.homCategory_comp_as_app, StrongTrans.homCategory_id_as_app,
    evalCompPrecompEquiv_counit_hom_as_app] at h1
  have h2 : (λ_ (𝟙 (F.obj (P.obj x)))).hom ≫ (evalCompPrecompEquiv C P x).counit.inv.as.app F =
      (λ_ (𝟙 (F.obj (P.obj x)))).hom ≫ (λ_ (𝟙 (F.obj (P.obj x)))).inv :=
    h1.trans (λ_ (𝟙 (F.obj (P.obj x)))).hom_inv_id.symm
  exact (cancel_epi (λ_ (𝟙 (F.obj (P.obj x)))).hom).mp h2

/-- Natural coherence isomorphism intertwining `(precomp C P).whiskerLeft (evaluationMap f)` with
`evaluationMap (P.map f)` via `evalCompPrecompHom`. -/
@[expose] def evalCompPrecompEvaluationMapNatIso {x y : B} (f : x ⟶ y) :
    (precomp C P).whiskerLeft (evaluationMap (C := C) f) ≫ evalCompPrecompHom C P y ≅
      evalCompPrecompHom C P x ≫ evaluationMap (C := C) (P.map f) :=
  StrongTrans.isoMk
    (fun F ↦ ρ_ (F.map (P.map f)) ≪≫ (λ_ (F.map (P.map f))).symm)
    (fun {F G} η ↦ by
      simp only [StrongTrans.comp_app,
        StrongTrans.categoryStruct_comp_naturality_hom, whiskerLeft_naturality,
        evaluationMap_naturality, Iso.symm_hom]
      exact rightUnitor_trans_leftUnitor_symm_naturality_whisker
        (η.app (P.obj x)) (η.app (P.obj y)) (F.map (P.map f)) (G.map (P.map f))
        (η.naturality (P.map f)).inv)

/-- Component of the natural coherence isomorphism `evalCompPrecompEvaluationMapNatIso`. -/
@[simp]
theorem evalCompPrecompEvaluationMapNatIso_hom_as_app {x y : B} (f : x ⟶ y) (F : B' ⥤ᵖ C) :
    (evalCompPrecompEvaluationMapNatIso C P f).hom.as.app F =
      (ρ_ (F.map (P.map f))).hom ≫ (λ_ (F.map (P.map f))).inv :=
  rfl

/-- Inverse component of the natural coherence isomorphism
`evalCompPrecompEvaluationMapNatIso`. -/
@[simp]
theorem evalCompPrecompEvaluationMapNatIso_inv_as_app {x y : B} (f : x ⟶ y) (F : B' ⥤ᵖ C) :
    (evalCompPrecompEvaluationMapNatIso C P f).inv.as.app F =
      (λ_ (F.map (P.map f))).hom ≫ (ρ_ (F.map (P.map f))).inv :=
  rfl

/-- Naturality coherence between `(precomp C P).whiskerLeft (evaluationMap f)` and
`evaluationMap (P.map f)` on every strong transformation `η : F ⟶ G`. -/
theorem evalCompPrecomp_evaluationMap_coh {x y : B} (f : x ⟶ y)
    {F G : B' ⥤ᵖ C} (η : F ⟶ G) :
    ((precomp C P).whiskerLeft (evaluationMap (C := C) f)).naturality η =
      (evaluationMap (C := C) (P.map f)).naturality η :=
  rfl

/-- Componentwise preservation of modifications under `(precomp C P)` and `evaluationMap₂`:
evaluating `evaluationMap₂ α` at `(precomp C P).obj F` equals `(evaluationMap₂ (P.map₂ α)).as.app
F`. -/
theorem eval_comp_precomp_map₂_eq {x y : B} {f g : x ⟶ y} (α : f ⟶ g) (F : B' ⥤ᵖ C) :
    (evaluationMap₂ (C := C) α).as.app ((precomp C P).obj F) =
      (evaluationMap₂ (C := C) (P.map₂ α)).as.app F := by
  rw [evaluationMap₂_as_app, evaluationMap₂_as_app]
  rfl

/-- Componentwise modification preservation across `evalCompPrecompEvaluationMapNatIso`: vertical
whiskering with `evaluationMap₂` commutes with the intertwining modification. -/
theorem evalCompPrecomp_evaluationMap₂_natural {x y : B} {f g : x ⟶ y} (α : f ⟶ g)
    (F : B' ⥤ᵖ C) :
    (evaluationMap₂ (C := C) α).as.app ((precomp C P).obj F) ▷ 𝟙 (F.obj (P.obj y)) ≫
        (evalCompPrecompEvaluationMapNatIso C P g).hom.as.app F =
      (evalCompPrecompEvaluationMapNatIso C P f).hom.as.app F ≫
        𝟙 (F.obj (P.obj x)) ◁ (evaluationMap₂ (C := C) (P.map₂ α)).as.app F := by
  have h1 : (evaluationMap₂ (C := C) α).as.app ((precomp C P).obj F) = F.map₂ (P.map₂ α) := by
    rw [evaluationMap₂_as_app]
    rfl
  have h2 : (evaluationMap₂ (C := C) (P.map₂ α)).as.app F = F.map₂ (P.map₂ α) :=
    evaluationMap₂_as_app (C := C) (P.map₂ α) F
  rw [evalCompPrecompEvaluationMapNatIso_hom_as_app,
    evalCompPrecompEvaluationMapNatIso_hom_as_app]
  exact (congrArg (fun z ↦ z ▷ 𝟙 (F.obj (P.obj y)) ≫ _) h1).trans
    ((rightUnitor_trans_leftUnitor_symm_naturality (F.map₂ (P.map₂ α))).trans
      (congrArg (fun z ↦ _ ≫ 𝟙 (F.obj (P.obj x)) ◁ z) h2.symm))

/-- Evaluating an internal equivalence `e : F ≌ G` after precomposing by `P` yields an internal
equivalence between `F.obj (P.obj x)` and `G.obj (P.obj x)` matching `eval C (P.obj x)`. -/
theorem eval_comp_precomp_equiv_nonempty (x : B) {F G : B' ⥤ᵖ C} (e : F ≌ G) :
    Nonempty ((eval C x).obj ((precomp C P).obj F) ≌ (eval C x).obj ((precomp C P).obj G)) := by
  have h2 := (eval C x).mapEquivalence ((precomp C P).mapEquivalence e)
  exact ⟨h2⟩

/-- Precomposition equivalence `(precomp C P).comp (eval C x) ≌ eval C (P.obj x)` transfers
object equivalences faithfully along `eval`. -/
theorem evalCompPrecomp_preserves_homEquiv (x : B) {F G : B' ⥤ᵖ C}
    (h : Nonempty (F ≌ G)) :
    Nonempty ((eval C (P.obj x)).obj F ≌ (eval C (P.obj x)).obj G) := by
  obtain ⟨e⟩ := h
  exact ⟨(eval C (P.obj x)).mapEquivalence e⟩

end EvalPrecomp

/-! ### 2. Coherence of Identity and Composite Pullback Unitors with Evaluation -/

section PullbackUnitorsEval

variable {Γ : Type u₁} [Category.{v₁} Γ]
  {Λ : Type u₂} [Category.{v₂} Λ]
  {Λ' : Type u₄} [Category.{v₄} Λ']
  (B : Type u₃) [Bicategory.{w₃, v₃} B]

/-- Evaluation naturality coherence for `precompIdHom`: evaluating `evaluationMap φ` along the
identity pullback strong transformation `(precompIdHom B Γ).app F` yields the canonical unitor
isomorphism `λ_ (F.map φ) ≪≫ (ρ_ (F.map φ)).symm`. -/
theorem precompIdHom_evaluationMap_coh_simp
    {x y : LocallyDiscrete Γ} (φ : x ⟶ y) (F : LocallyDiscrete Γ ⥤ᵖ B) :
    (evaluationMap (C := B) φ).naturality ((precompIdHom B Γ).app F) =
      λ_ (F.map φ) ≪≫ (ρ_ (F.map φ)).symm := by
  ext
  simp only [evaluationMap_naturality, Iso.symm_hom]
  rfl

/-- Evaluation naturality coherence for `precompIdInv`: evaluating `evaluationMap φ` along
`(precompIdInv B Γ).app F` yields `λ_ (F.map φ) ≪≫ (ρ_ (F.map φ)).symm`. -/
theorem precompIdInv_evaluationMap_coh_simp
    {x y : LocallyDiscrete Γ} (φ : x ⟶ y) (F : LocallyDiscrete Γ ⥤ᵖ B) :
    (evaluationMap (C := B) φ).naturality ((precompIdInv B Γ).app F) =
      λ_ (F.map φ) ≪≫ (ρ_ (F.map φ)).symm := by
  ext
  simp only [evaluationMap_naturality, Iso.symm_hom]
  rfl

/-- Evaluating `precompIdHom B Γ` at a morphism `F` via `eval B x` yields `𝟙 (F.obj x)`. -/
theorem precompIdHom_eval_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map ((precompIdHom B Γ).app F) = 𝟙 (F.obj x) :=
  rfl

/-- Evaluating `precompIdInv B Γ` at a morphism `F` via `eval B x` yields `𝟙 (F.obj x)`. -/
theorem precompIdInv_eval_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map ((precompIdInv B Γ).app F) = 𝟙 (F.obj x) :=
  rfl

/-- Evaluating the naturality modification of `precompIdHom B Γ` at `η : F ⟶ G` via `eval B x`
gives the right-then-left unitor isomorphism `(ρ_ (η.app x)).hom ≫ (λ_ (η.app x)).inv`. -/
theorem precompIdHom_eval_naturality_app {F G : LocallyDiscrete Γ ⥤ᵖ B}
    (η : F ⟶ G) (x : LocallyDiscrete Γ) :
    (eval B x).map₂ (((precompIdHom B Γ).naturality η).hom) =
      (ρ_ (η.app x)).hom ≫ (λ_ (η.app x)).inv :=
  rfl

/-- Componentwise unit coherence of `precompIdEquiv` under `eval B x`. -/
theorem precompIdEquiv_eval_unit_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map₂ ((precompIdEquiv B Γ).unit.hom.as.app F) = (λ_ (𝟙 (F.obj x))).inv :=
  rfl

/-- Componentwise counit coherence of `precompIdEquiv` under `eval B x`. -/
theorem precompIdEquiv_eval_counit_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map₂ ((precompIdEquiv B Γ).counit.hom.as.app F) = (λ_ (𝟙 (F.obj x))).hom :=
  precompIdEquiv_counit_hom_as_app_as_app F x

/-- Evaluation naturality coherence for `precompCompHom` along a morphism `φ : x ⟶ y` in
`LocallyDiscrete Γ`. -/
theorem precompCompHom_evaluationMap_coh (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    {x y : LocallyDiscrete Γ} (φ : x ⟶ y) (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (evaluationMap (C := B) φ).naturality ((precompCompHom B f g).app F) =
      λ_ (F.map (g.map (f.map φ.as)).toLoc) ≪≫
        (ρ_ (F.map (g.map (f.map φ.as)).toLoc)).symm := by
  ext
  simp only [evaluationMap_naturality, Iso.symm_hom]
  rfl

/-- Evaluation naturality coherence for `precompCompInv` along a morphism `φ : x ⟶ y` in
`LocallyDiscrete Γ`. -/
theorem precompCompInv_evaluationMap_coh (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    {x y : LocallyDiscrete Γ} (φ : x ⟶ y) (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (evaluationMap (C := B) φ).naturality ((precompCompInv B f g).app F) =
      λ_ (F.map (g.map (f.map φ.as)).toLoc) ≪≫
        (ρ_ (F.map (g.map (f.map φ.as)).toLoc)).symm := by
  ext
  simp only [evaluationMap_naturality, Iso.symm_hom]
  rfl

/-- Componentwise counit coherence of `precompCompEquiv` under `eval B x`. -/
theorem precompCompEquiv_eval_counit_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map₂ ((precompCompEquiv B f g).counit.hom.as.app F) =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom :=
  precompCompEquiv_counit_hom_as_app_as_app f g F x

/-- Evaluating `precompCompHom B f g` at a morphism `F` via `eval B x` yields
`𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)`. -/
theorem precompCompHom_eval_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map ((precompCompHom B f g).app F) = 𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩) :=
  rfl

/-- Evaluating `precompCompInv B f g` at a morphism `F` via `eval B x` yields
`𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)`. -/
theorem precompCompInv_eval_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ')
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map ((precompCompInv B f g).app F) = 𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩) :=
  rfl

end PullbackUnitorsEval

/-! ### 3. Componentwise Evaluation of `precompNatTrans` and `precompBiequivalence` -/

section PrecompNatTransEval

variable {Γ : Type u₁} [Category.{v₁} Γ]
  {Λ : Type u₂} [Category.{v₂} Λ]
  (B : Type u₃) [Bicategory.{w₃, v₃} B]

/-- Componentwise evaluation identity for `precompNatTrans`: evaluating
`(precompNatTrans B α).app F` at `x : LocallyDiscrete Γ` agrees with
`evaluationMap (α.app x.as).toLoc` applied to `F`. -/
theorem precompNatTrans_eval_componentwise_simp {f g : Γ ⥤ Λ} (α : f ⟶ g)
    (F : LocallyDiscrete Λ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map ((precompNatTrans B α).app F) =
      (evaluationMap (C := B) (α.app x.as).toLoc).app F :=
  rfl

/-- Componentwise naturality isomorphism agreement between `(precompNatTrans B α).naturality η`
evaluated at `x` and `(evaluationMap (α.app x.as).toLoc).naturality η`. -/
theorem precompNatTrans_eval_naturality_iso {f g : Γ ⥤ Λ} (α : f ⟶ g)
    {F G : LocallyDiscrete Λ ⥤ᵖ B} (η : F ⟶ G) (x : LocallyDiscrete Γ) :
    (eval B x).map₂Iso ((precompNatTrans B α).naturality η) =
      (evaluationMap (C := B) (α.app x.as).toLoc).naturality η := by
  ext
  rfl

/-- Componentwise modification naturality of `precompNatTrans B α` evaluated at `x` under a
modification `Θ : η ⟶ θ`. -/
theorem precompNatTrans_eval_modification_nat {f g : Γ ⥤ Λ} (α : f ⟶ g)
    {F G : LocallyDiscrete Λ ⥤ᵖ B} {η θ : F ⟶ G} (Θ : η ⟶ θ) (x : LocallyDiscrete Γ) :
    Θ.as.app ⟨f.obj x.as⟩ ▷ G.map (α.app x.as).toLoc ≫
        ((evaluationMap (C := B) (α.app x.as).toLoc).naturality θ).hom =
      ((evaluationMap (C := B) (α.app x.as).toLoc).naturality η).hom ≫
        F.map (α.app x.as).toLoc ◁ Θ.as.app ⟨g.obj x.as⟩ := by
  have h := congrArg (fun m ↦ m.as.app x) ((precompNatTrans B α).naturality_naturality Θ)
  simp only [StrongTrans.homCategory_comp_as_app, StrongTrans.whiskerLeft_as_app,
    StrongTrans.whiskerRight_as_app, precompNatTrans_naturality_hom_as_app] at h
  exact h

/-- Componentwise evaluation of `precompNatTransId` at `F` and `x`. -/
theorem precompNatTransId_eval_app (f : Γ ⥤ Λ)
    (F : LocallyDiscrete Λ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map₂ ((precompNatTransId B f).hom.as.app F) =
      (F.mapId' ((𝟙 f : f ⟶ f).app x.as).toLoc (by simp)).hom := by
  rw [eval_map₂, precompNatTransId_hom_as_app, mapNatTransId_hom_as_app]

/-- Componentwise evaluation of `precompNatTransComp` at `F` and `x`. -/
theorem precompNatTransComp_eval_app {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h)
    (F : LocallyDiscrete Λ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (eval B x).map₂ ((precompNatTransComp B α β).hom.as.app F) =
      (F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc ((α ≫ β).app x.as).toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).hom := by
  rw [eval_map₂, precompNatTransComp_hom_as_app, mapNatTransComp_hom_as_app]

/-- Componentwise evaluation of the unit equivalence of `precompBiequivalence B e` at `F` and `x`
produces an internal adjoint equivalence `F.obj x ≌ F.obj ⟨e.inverse.obj (e.functor.obj x.as)⟩`
whose forward 1-morphism is `𝟙 _ ≫ F.map (e.unit.app x.as).toLoc ≫ 𝟙 _`. -/
noncomputable def precompBiequivalenceEvalUnitEquiv (e : Γ ≌ Λ)
    (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    F.obj x ≌ F.obj ⟨e.inverse.obj (e.functor.obj x.as)⟩ :=
  (eval B x).mapEquivalence
    ((eval (LocallyDiscrete Γ ⥤ᵖ B) F).mapEquivalence (precompBiequivalence B e).unitEquiv)

/-- Forward `1`-morphism of `precompBiequivalenceEvalUnitEquiv`. -/
@[simp]
theorem precompBiequivalence_eval_unit_app (e : Γ ≌ Λ)
    (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (precompBiequivalenceEvalUnitEquiv B e F x).hom =
      𝟙 (F.obj x) ≫ F.map (e.unit.app x.as).toLoc ≫ 𝟙 _ := by
  change ((precompBiequivalence B e).unitEquiv.hom.app F).app x = _
  simp [StrongTrans.comp_app]
  rfl

/-- Componentwise evaluation of the counit equivalence of `precompBiequivalence B e` at `G` and `y`
produces an internal adjoint equivalence `G.obj ⟨e.functor.obj (e.inverse.obj y.as)⟩ ≌ G.obj y`.
-/
noncomputable def precompBiequivalenceEvalCounitEquiv (e : Γ ≌ Λ)
    (G : LocallyDiscrete Λ ⥤ᵖ B) (y : LocallyDiscrete Λ) :
    G.obj ⟨e.functor.obj (e.inverse.obj y.as)⟩ ≌ G.obj y :=
  (eval B y).mapEquivalence
    ((eval (LocallyDiscrete Λ ⥤ᵖ B) G).mapEquivalence (precompBiequivalence B e).counitEquiv)

/-- Forward `1`-morphism of `precompBiequivalenceEvalCounitEquiv`. -/
@[simp]
theorem precompBiequivalence_eval_counit_app (e : Γ ≌ Λ)
    (G : LocallyDiscrete Λ ⥤ᵖ B) (y : LocallyDiscrete Λ) :
    (precompBiequivalenceEvalCounitEquiv B e G y).hom =
      𝟙 _ ≫ G.map (e.counit.app y.as).toLoc ≫ 𝟙 (G.obj y) := by
  change ((precompBiequivalence B e).counitEquiv.hom.app G).app y = _
  simp [StrongTrans.comp_app]
  rfl

/-- Componentwise evaluation of `precompNatIso B α` at `F` and `x` yields an internal adjoint
equivalence `F.obj ⟨f.obj x.as⟩ ≌ F.obj ⟨g.obj x.as⟩`. -/
noncomputable def precompNatIsoEvalEquiv {f g : Γ ⥤ Λ} (α : f ≅ g)
    (F : LocallyDiscrete Λ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    F.obj ⟨f.obj x.as⟩ ≌ F.obj ⟨g.obj x.as⟩ :=
  (eval B x).mapEquivalence
    ((eval (LocallyDiscrete Γ ⥤ᵖ B) F).mapEquivalence (precompNatIso B α))

/-- Forward `1`-morphism of `precompNatIsoEvalEquiv` is `F.map (α.hom.app x.as).toLoc`. -/
@[simp]
theorem precompNatIso_eval_hom {f g : Γ ⥤ Λ} (α : f ≅ g)
    (F : LocallyDiscrete Λ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (precompNatIsoEvalEquiv B α F x).hom = F.map (α.hom.app x.as).toLoc := by
  change ((precompNatIso B α).hom.app F).app x = _
  simp [precompNatIso_hom, mapNatTrans_app]
  rfl

/-- Every equivalence `e : Γ ≌ Λ` induces local hom-category equivalences for `precomp B
e.inverse.toPseudofunctor`. -/
theorem precomp_mapFunctor_isEquivalence_of_equiv (e : Γ ≌ Λ)
    (F G : LocallyDiscrete Γ ⥤ᵖ B) :
    ((precomp B e.inverse.toPseudofunctor).mapFunctor F G).IsEquivalence := by
  have hloc : (precomp B e.inverse.toPseudofunctor).IsLocalEquivalence :=
    TauCeti.Biequivalence.isLocalEquivalence_functor (precompBiequivalence B e)
  exact hloc.isEquivalence_mapFunctor F G

end PrecompNatTransEval

/-! ### 4. Concrete Non-Vacuity Witness on Nontrivial Bicategories -/

section Witness

private def fin2SwapEquiv : Discrete (Fin 2) ≌ Discrete (Fin 2) where
  functor := Discrete.functor (fun i ↦ Discrete.mk (1 - i))
  inverse := Discrete.functor (fun i ↦ Discrete.mk (1 - i))
  unitIso := NatIso.ofComponents (fun i ↦ eqToIso (by
    rcases i with ⟨i⟩
    fin_cases i <;> rfl))
  counitIso := NatIso.ofComponents (fun i ↦ eqToIso (by
    rcases i with ⟨i⟩
    fin_cases i <;> rfl))

private def singleObjZMod2IdFunctor :
    SingleObj (Multiplicative (ZMod 2)) ⥤ SingleObj (Multiplicative (ZMod 2)) :=
  Functor.id _

private def singleObjNatConstCat :
    LocallyDiscrete (SingleObj (Multiplicative ℕ)) ⥤ᵖ Cat.{0, 0} :=
  Functor.toPseudofunctor'
    { obj := fun _ ↦ Cat.of (Discrete (Fin 2))
      map := fun _ ↦ 𝟙 (Cat.of (Discrete (Fin 2))) }

private lemma singleObj_zmod2_bieq :
    (TauCeti.Biequivalence.refl (LocallyDiscrete (SingleObj (Multiplicative (ZMod 2))))).functor =
      Pseudofunctor.id _ :=
  rfl

private lemma cat_const_eval_obj :
    (eval Cat.{0, 0} (LocallyDiscrete.mk (SingleObj.star (Multiplicative ℕ)))).obj
        singleObjNatConstCat = Cat.of (Discrete (Fin 2)) :=
  rfl

/-- Concrete non-vacuity witness showing that the precomposition–evaluation bridge holds on
nontrivial bicategories with non-identity `1`-morphisms, nontrivial object-swapping equivalences
on `Discrete (Fin 2)`, and nontrivial `Biequivalence` transfers. -/
theorem exists_nontrivial_precomp_eval_bridge :
    ∃ (Γ : Type) (_ : Category.{0, 0} Γ) (B : Type) (_ : Bicategory.{0, 0} B) (_ : Nontrivial B)
      (e : Γ ≌ Γ) (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ),
      (precomp B e.functor.toPseudofunctor).comp (eval B x) =
        eval B (e.functor.toPseudofunctor.obj x) ∧
      ((evaluationMap (C := B) (𝟙 x)).naturality ((precompIdHom B Γ).app F) =
        λ_ (F.map (𝟙 x)) ≪≫ (ρ_ (F.map (𝟙 x))).symm) ∧
      (eval B x).map ((precompNatTrans B (𝟙 e.functor)).app F) =
        (evaluationMap (C := B) ((𝟙 e.functor : e.functor ⟶ e.functor).app x.as).toLoc).app F ∧
      (e.functor.obj x.as ≠ x.as) := by
  let Γ := Discrete (Fin 2)
  let B := LocallyDiscrete (SingleObj (Multiplicative ℕ) × Discrete (Fin 2))
  have hNB : Nontrivial B := inferInstance
  let F : LocallyDiscrete Γ ⥤ᵖ B :=
    (Discrete.functor (fun i : Fin 2 ↦
      (SingleObj.star (Multiplicative ℕ), Discrete.mk i))).toPseudofunctor
  let x : LocallyDiscrete Γ := LocallyDiscrete.mk (Discrete.mk (0 : Fin 2))
  refine ⟨Γ, inferInstance, B, inferInstance, hNB, fin2SwapEquiv, F, x,
    eval_comp_precomp_pseudofunctor_simp B fin2SwapEquiv.functor.toPseudofunctor x,
    precompIdHom_evaluationMap_coh_simp B (𝟙 x) F,
    precompNatTrans_eval_componentwise_simp B (𝟙 fin2SwapEquiv.functor) F x, ?_⟩
  intro h
  have h10 : (1 : Fin 2) = 0 := congrArg Discrete.as h
  omega

/-- Concrete non-vacuity witness instantiating `B = Cat.{0, 0}`,
`Γ₁ = SingleObj (Multiplicative ℕ)`, `Γ₂ = SingleObj (Multiplicative (ZMod 2))`, and
`obj₀ = Cat.of (Discrete (Fin 2))` to exercise `eval`, `precomp`, and `precompBiequivalence`. -/
theorem exists_cat_precomp_eval_biequiv_witness :
    ∃ (Γ₁ Γ₂ : Type) (_ : Category.{0, 0} Γ₁) (_ : Category.{0, 0} Γ₂)
      (B : Type 1) (_ : Bicategory.{0, 0} B) (_ : Nontrivial B) (obj₀ : B)
      (x₁ : LocallyDiscrete Γ₁) (x₂ : LocallyDiscrete Γ₂)
      (E : TauCeti.Biequivalence (LocallyDiscrete Γ₂) (LocallyDiscrete Γ₂))
      (e : Γ₂ ≌ Γ₂) (G : LocallyDiscrete Γ₁ ⥤ᵖ B) (H : LocallyDiscrete Γ₂ ⥤ᵖ B),
      Nontrivial (x₁ ⟶ x₁) ∧
      Nontrivial (x₂ ⟶ x₂) ∧
      (eval B x₁).obj G = obj₀ ∧
      (precomp B E.functor).comp (eval B x₂) = eval B x₂ ∧
      (precompBiequivalence B e).functor = precomp B e.inverse.toPseudofunctor ∧
      ((precomp B e.inverse.toPseudofunctor).mapFunctor H H).IsEquivalence ∧
      Nonempty (H.obj x₂ ≌ H.obj ⟨e.inverse.obj (e.functor.obj x₂.as)⟩) := by
  let Γ₁ := SingleObj (Multiplicative ℕ)
  let Γ₂ := SingleObj (Multiplicative (ZMod 2))
  let x₁ : LocallyDiscrete Γ₁ := LocallyDiscrete.mk (SingleObj.star (Multiplicative ℕ))
  let x₂ : LocallyDiscrete Γ₂ := LocallyDiscrete.mk (SingleObj.star (Multiplicative (ZMod 2)))
  let E := TauCeti.Biequivalence.refl (LocallyDiscrete Γ₂)
  let e : Γ₂ ≌ Γ₂ :=
    { functor := singleObjZMod2IdFunctor
      inverse := singleObjZMod2IdFunctor
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }
  let H : LocallyDiscrete Γ₂ ⥤ᵖ Cat.{0, 0} :=
    Functor.toPseudofunctor'
      { obj := fun _ ↦ Cat.of (Discrete (Fin 2))
        map := fun _ ↦ 𝟙 (Cat.of (Discrete (Fin 2))) }
  have hN₁ : Nontrivial (x₁ ⟶ x₁) :=
    ⟨⟨Quiver.Hom.toLoc (Multiplicative.ofAdd (0 : ℕ)),
      Quiver.Hom.toLoc (Multiplicative.ofAdd (1 : ℕ)), by
      intro h
      have h01 : (0 : ℕ) = 1 := congrArg (fun f ↦ Multiplicative.toAdd f.as) h
      omega⟩⟩
  have hN₂ : Nontrivial (x₂ ⟶ x₂) :=
    ⟨⟨Quiver.Hom.toLoc (Multiplicative.ofAdd (0 : ZMod 2)),
      Quiver.Hom.toLoc (Multiplicative.ofAdd (1 : ZMod 2)), by
      intro h
      have h01 : (0 : ZMod 2) = 1 := congrArg (fun f ↦ Multiplicative.toAdd f.as) h
      exact absurd h01 (by decide)⟩⟩
  refine ⟨Γ₁, Γ₂, inferInstance, inferInstance, Cat.{0, 0}, inferInstance, inferInstance,
    Cat.of (Discrete (Fin 2)), x₁, x₂, E, e, singleObjNatConstCat, H, hN₁, hN₂,
    cat_const_eval_obj, ?_, precompBiequivalence_functor e,
    precomp_mapFunctor_isEquivalence_of_equiv Cat.{0, 0} e H H,
    ⟨precompBiequivalenceEvalUnitEquiv Cat.{0, 0} e H x₂⟩⟩
  rw [singleObj_zmod2_bieq]
  exact eval_comp_precomp_pseudofunctor_simp Cat.{0, 0} (Pseudofunctor.id _) x₂

end Witness

end CategoryTheory.FunctorBicatColaxInterop
