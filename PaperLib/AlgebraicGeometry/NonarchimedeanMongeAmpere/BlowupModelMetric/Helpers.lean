module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDomination.Domination
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDomination.GenericFiber
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# Scalar Automorphisms and Dual-Evaluation Ideal Helpers for Blowup Models

Establishes uniformizer pullback norm formulas, the base-scalar automorphism `scalarAut` on an
invertible sheaf, and the monoidal and dual-evaluation ideal helpers (`dualEvaluationMap`,
`dualEvaluationMap_imageIdeal`, `dualEvaluationMap_imageIdealSheaf_fg`, `liftAlongInjective`)
used to construct blowup models in `BlowupModelMetric.Construction`.

## Main declarations

- `AlgebraicGeometry.j_appTop_modelUniformizer`, `evalNorm_baseScalar`,
  `evalNorm_pullback_modelUniformizer`: generic-fiber evaluation seminorms of base scalars and
  model uniformizers.
- `AlgebraicGeometry.scalarAut`, `scalarAut_hom_app`, `scalarAut_inv_app`: scalar multiplication
  automorphism of an invertible sheaf by a unit `a : Kˣ` and its sectionwise evaluation formulas.
- `AlgebraicGeometry.BlowupModelMetric`: internal dual-evaluation ideal and lifting helpers for
  the blowup construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section ScalarAndUniformizerNorm

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Pulling back `gmUniformizer K 𝒳 ϖ` to the generic fiber gives the constant scalar `ϖ : K`. -/
theorem j_appTop_modelUniformizer {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K) :
    j.appTop (gmUniformizer K 𝒳 ϖ) =
      (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (ϖ : K)) := by
  have hw : (j ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))).appTop =
      ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K).appTop :=
    congrArg Scheme.Hom.appTop h𝒳.isPullback.w
  simp only [Scheme.Hom.comp_appTop] at hw
  have happ := ConcreteCategory.congr_hom hw
    ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ)
  change j.appTop ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop
      ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ)) = _
  rw [← ConcreteCategory.comp_apply, happ]
  change (X ↘ Spec (.of K)).appTop
      ((NormedField.specValuationSubringMap K).appTop
        ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ)) = _
  congr 1
  rw [NormedField.specValuationSubringMap_def]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (NormedField.valuationSubring K) K))) ϖ).symm

omit [IsUltrametricDist K] in
/-- Evaluation seminorm of the pullback of a base scalar `r : K` on any open containing
`p.point`. -/
theorem evalNorm_baseScalar {X : Scheme.{u}} [X.Over (Spec (.of K))] (r : K) (U : X.Opens)
    {p : X.BerkovichAnalytification K} (hp : p.point ∈ U) :
    X.evalNorm K U (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r))) p = ‖r‖ := by
  rw [X.evalNorm_res le_top _ hp, X.evalNorm_of_mem _ trivial]
  have hev : X.evaluation ⊤ p.point trivial
      ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r)) =
      X.residueFieldFromBase K p.point r := by
    rw [Scheme.residueFieldFromBase_eq_Γevaluation K X p.point]; rfl
  rw [hev, p.extends_norm]

/-- Evaluation seminorm of the pullback of `gmUniformizer K 𝒳 ϖ` restricted to `𝒰` is `‖ϖ‖`. -/
theorem evalNorm_pullback_modelUniformizer {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K)
    {𝒰 : 𝒳.Opens} {p : X.BerkovichAnalytification K} (hp : p.point ∈ j ⁻¹ᵁ 𝒰) :
    X.evalNorm K (j ⁻¹ᵁ 𝒰)
      (j.app 𝒰 (𝒳.presheaf.map (homOfLE (le_top : 𝒰 ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ))) p =
      ‖(ϖ : K)‖ := by
  have hnat := ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : 𝒰 ≤ ⊤)).op)
    (gmUniformizer K 𝒳 ϖ)
  change j.app 𝒰 (𝒳.presheaf.map (homOfLE (le_top : 𝒰 ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ)) =
    X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰 ≤ ⊤)).op (j.appTop (gmUniformizer K 𝒳 ϖ)) at hnat
  rw [hnat, j_appTop_modelUniformizer h𝒳 ϖ]
  exact evalNorm_baseScalar (ϖ : K) (j ⁻¹ᵁ 𝒰) hp

/-- Multiplication by a unit `a : Kˣ` as an automorphism of an invertible sheaf `L` on a
`K`-scheme `X`. -/
noncomputable def scalarAut {X : Scheme.{u}} [X.Over (Spec (.of K))] (a : Kˣ)
    (L : InvertibleSheaf X) : L ≅ L :=
  let c : K → Γ(X, ⊤) := fun r ↦ (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r)
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
    { hom := scalarEndo (c (a : K)) L.obj
      inv := scalarEndo (c ((a⁻¹ : Kˣ) : K)) L.obj
      hom_inv_id := by
        rw [scalarEndo_mul]
        ext U s
        simp only [scalarEndo_app, Scheme.Modules.Hom.id_app, c, ← map_mul, Units.inv_mul,
          map_one, one_smul]
        rfl
      inv_hom_id := by
        rw [scalarEndo_mul]
        ext U s
        simp only [scalarEndo_app, Scheme.Modules.Hom.id_app, c, ← map_mul, Units.mul_inv,
          map_one, one_smul]
        rfl }

omit [IsUltrametricDist K] in
/-- On sections over an open `U ⊆ X`, `(scalarAut a L).hom` acts by scalar multiplication by the
restriction of the base scalar `a : K` to `U`. -/
@[simp]
theorem scalarAut_hom_app {X : Scheme.{u}} [X.Over (Spec (.of K))] (a : Kˣ)
    (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    (scalarAut a L).hom.hom.app U s =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (a : K))) • s :=
  rfl

omit [IsUltrametricDist K] in
/-- On sections over an open `U ⊆ X`, `(scalarAut a L).inv` acts by scalar multiplication by the
restriction of the base scalar `a⁻¹ : K` to `U`. -/
@[simp]
theorem scalarAut_inv_app {X : Scheme.{u}} [X.Over (Spec (.of K))] (a : Kˣ)
    (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    (scalarAut a L).inv.hom.app U s =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (a : K)⁻¹)) • s := by
  rw [← Units.val_inv_eq_inv_val]
  rfl

end ScalarAndUniformizerNorm

namespace BlowupModelMetric

section MonoidalAndIdealHelpers

/-- Any endomorphism `g : 𝟙_ C ⟶ 𝟙_ C` of the monoidal unit commutes past any morphism
`f : 𝟙_ C ⊗ N ⟶ 𝟙_ C`. -/
private lemma monoidal_whiskerRight_unitEndo {C : Type*} [Category C] [MonoidalCategory C]
    {N : C} (g : 𝟙_ C ⟶ 𝟙_ C) (f : 𝟙_ C ⊗ N ⟶ 𝟙_ C) :
    (g ▷ N) ≫ f = f ≫ g := by
  let f' : N ⟶ 𝟙_ C := (λ_ N).inv ≫ f
  have hf : f = (𝟙_ C ◁ f') ≫ (λ_ (𝟙_ C)).hom := by
    rw [leftUnitor_naturality, Iso.hom_inv_id_assoc]
  calc
    (g ▷ N) ≫ f
      = (g ▷ N ≫ 𝟙_ C ◁ f') ≫ (λ_ (𝟙_ C)).hom := by
        rw [hf, Category.assoc]
    _ = (𝟙_ C ◁ f' ≫ g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙_ C ◁ f' ≫ (g ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom) := by
        rw [Category.assoc, unitors_equal]
    _ = 𝟙_ C ◁ f' ≫ ((ρ_ (𝟙_ C)).hom ≫ g) := by
        rw [rightUnitor_naturality]
    _ = (𝟙_ C ◁ f' ≫ (λ_ (𝟙_ C)).hom) ≫ g := by
        rw [← unitors_equal, Category.assoc]
    _ = f ≫ g := by rw [← hf]

/-- Any nonzero morphism `α : M.obj ⟶ N.obj` between invertible sheaves yields a nonzero global
section of `N ⊗ M^∨`. -/
lemma nonzero_section_of_nonzero_hom {X : Scheme.{u}} {M N : InvertibleSheaf X}
    (α : M.obj ⟶ N.obj) (hα : α ≠ 0) :
    ∃ s : Γ((N.tensorProduct M.dual).obj, ⊤), s ≠ 0 := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let dM : X.Modules := M.obj.dual
  let dIso : M.dual.obj ≅ dM := eqToIso (InvertibleSheaf.dual_obj M)
  let evM : M.obj ⊗ dM ≅ 𝟙_ X.Modules := InvertibleSheaf.evaluationDualIsoSheaf M
  let β : 𝟙_ X.Modules ⟶ (N.tensorProduct M.dual).obj :=
    evM.inv ≫ (α ▷ dM) ≫ (N.obj ◁ dIso.inv) ≫ (ContinuousMetric.tensorObjIso N M.dual).inv
  refine ⟨β.app ⊤ (1 : Γ(X, ⊤)), fun hzero ↦ hα ?_⟩
  have hβ0 : β = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    ext (r : Γ(X, U))
    have h1 : β.app U (1 : Γ(X, U)) = 0 := by
      have hnat := hom_app_naturality β (homOfLE (le_top : U ≤ ⊤)) (1 : Γ(X, ⊤))
      have hres1 : (𝟙_ X.Modules).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(X, ⊤)) =
          (1 : Γ(X, U)) :=
        map_one (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
      rw [← hres1, ← hnat, hzero, map_zero]
    let one : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
    have hr : (r : Γ(𝟙_ X.Modules, U)) = r • one := by
      change r = r * 1
      rw [mul_one]
    change β.app U r = 0
    conv_lhs => rw [hr]
    rw [Scheme.Modules.Hom.app_smul β r one, h1, smul_zero]
  have hαdual0 : α ▷ dM = 0 := by
    have h2 : evM.inv ≫ (α ▷ dM) ≫ (N.obj ◁ dIso.inv) = 0 := by
      rw [← cancel_mono (ContinuousMetric.tensorObjIso N M.dual).inv, Category.assoc,
        Category.assoc, Limits.zero_comp]
      exact hβ0
    have h1 : evM.inv ≫ (α ▷ dM) = 0 := by
      rw [← cancel_mono (N.obj ◁ dIso.inv), Category.assoc, Limits.zero_comp]
      exact h2
    rw [← cancel_epi evM.inv, Limits.comp_zero]
    exact h1
  let eM : dM ⊗ M.obj ≅ 𝟙_ X.Modules := β_ dM M.obj ≪≫ evM
  let isoM : (M.obj ⊗ dM) ⊗ M.obj ≅ M.obj :=
    α_ M.obj dM M.obj ≪≫ MonoidalCategory.whiskerLeftIso M.obj eM ≪≫ ρ_ M.obj
  have hcomm :
      ((α ▷ dM) ▷ M.obj) ≫ (α_ N.obj dM M.obj).hom ≫
        (N.obj ◁ eM.hom) ≫ (ρ_ N.obj).hom =
      isoM.hom ≫ α := by
    simp only [isoM, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [associator_naturality_left_assoc,
      ← MonoidalCategory.whisker_exchange_assoc,
      rightUnitor_naturality]
  have h0 : isoM.hom ≫ α = 0 := by
    rw [← hcomm, hαdual0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  rw [← cancel_epi isoM.hom, Limits.comp_zero]
  exact h0

/-- The morphism `(ℒ₂ ⊗ ℒ₁^∨).obj ⟶ 𝒪_𝒳` induced by `φ : ℒ₂.obj ⟶ ℒ₁.obj` via evaluation
against `ℒ₁^∨`. -/
noncomputable def dualEvaluationMap {𝒳 : Scheme.{u}} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) :
    (ℒ₂.tensorProduct ℒ₁.dual).obj ⟶ (𝟙_ 𝒳.Modules) :=
  let dL₁ : 𝒳.Modules := ℒ₁.obj.dual
  let dIso : ℒ₁.dual.obj ≅ dL₁ := eqToIso (InvertibleSheaf.dual_obj ℒ₁)
  (ContinuousMetric.tensorObjIso ℒ₂ ℒ₁.dual).hom ≫
    (ℒ₂.obj ◁ dIso.hom) ≫
    (φ ▷ dL₁) ≫
    (InvertibleSheaf.evaluationDualIsoSheaf ℒ₁).hom

/-- Evaluation of the slice morphism `unitHomEquiv.symm (overSectionsEquiv.symm s)` at the top
object `Over.mk (𝟙 U)`. -/
private lemma unitHomEquiv_symm_overSectionsEquiv_top {𝒳 : Scheme.{u}} (M : 𝒳.Modules)
    (U : 𝒳.Opens) (s : Γ(M, U)) (r : Γ(𝒳, U)) :
    (((M.over U).unitHomEquiv.symm ((M.overSectionsEquiv U).symm s)).val.app
      (op (Over.mk (𝟙 U)))) r = r • s := by
  erw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app,
    SheafOfModules.overSectionsEquiv_symm_apply_eval]
  have hid : M.presheaf.map (𝟙 (op U)) s = s := by
    rw [CategoryTheory.Functor.map_id]; rfl
  change r • M.presheaf.map (𝟙 (op U)) s = r • s
  rw [hid]

/-- A nonvanishing section `s : Γ(L.obj, U)` trivializes `L.obj.over U` on the slice site over
`U`. -/
private noncomputable def overUnitIsoOfNonvanishing {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {U : 𝒳.Opens} {s : Γ(L.obj, U)} (hs : U ≤ L.obj.nonvanishingLocus s) :
    SheafOfModules.unit (𝒳.ringCatSheaf.over U) ≅ L.obj.over U := by
  have _ : IsIso ((L.obj.over U).unitHomEquiv.symm ((L.obj.overSectionsEquiv U).symm s)) :=
    TauCeti.SheafOfModules.isIso_unitHomEquiv_symm _ fun W ↦ by
      induction W using Opposite.rec with | op W => ?_
      erw [SheafOfModules.overSectionsEquiv_symm_apply_eval]
      have hnv : W.left ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map W.hom.op s) := fun x hx ↦ by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact ⟨hx, hs (W.hom.le hx)⟩
      exact ⟨Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv,
        Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hnv⟩
  exact asIso ((L.obj.over U).unitHomEquiv.symm ((L.obj.overSectionsEquiv U).symm s))

/-- On an open `U` trivializing `ℒ₁` and `ℒ₂` via `s₁, s₂` with `φ(s₂) = g • s₁`, the image ideal
of `dualEvaluationMap φ` over `U` is generated by `g`. -/
lemma dualEvaluationMap_imageIdeal {𝒳 : Scheme.{u}} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) {U : 𝒳.Opens} {s₁ : Γ(ℒ₁.obj, U)} {s₂ : Γ(ℒ₂.obj, U)}
    (hs₁ : U ≤ ℒ₁.obj.nonvanishingLocus s₁) (hs₂ : U ≤ ℒ₂.obj.nonvanishingLocus s₂)
    {g : Γ(𝒳, U)} (hg : φ.app U s₂ = g • s₁) :
    (dualEvaluationMap φ).imageIdeal U = Ideal.span {g} := by
  let _ : MonoidalCategory (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (𝒳.sheaf.over U)
  let F : 𝒳.Modules ⥤ SheafOfModules.{u} (𝒳.ringCatSheaf.over U) :=
    SheafOfModules.overFunctor 𝒳.ringCatSheaf U
  let _ : F.Monoidal := SheafOfModules.overFunctorMonoidal (R := 𝒳.sheaf) (X := U)
  let uIso : F.obj (𝟙_ 𝒳.Modules) ≅ 𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) :=
    SheafOfModules.overUnitIso (R := 𝒳.sheaf) U
  let μIso (M N : 𝒳.Modules) : F.obj M ⊗ F.obj N ≅ F.obj (M ⊗ N) :=
    (SheafOfModules.overTensorIso (R := 𝒳.sheaf) M N U).symm
  let e₁ : 𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) ≅ F.obj ℒ₁.obj :=
    overUnitIsoOfNonvanishing ℒ₁ hs₁
  let e₂ : 𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) ≅ F.obj ℒ₂.obj :=
    overUnitIsoOfNonvanishing ℒ₂ hs₂
  let gEndo : 𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) ⟶
      𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) :=
    (SheafOfModules.unit (𝒳.ringCatSheaf.over U)).unitHomEquiv.symm
      (((SheafOfModules.unit 𝒳.ringCatSheaf).overSectionsEquiv U).symm g)
  let Xtop : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  have hg_act : ∀ r : Γ(𝒳, U), (gEndo.val.app Xtop) r = g * r := fun r ↦ by
    have h := unitHomEquiv_symm_overSectionsEquiv_top (SheafOfModules.unit 𝒳.ringCatSheaf) U g r
    exact h.trans (mul_comm r g)
  have hφ_over : F.map φ = e₂.inv ≫ gEndo ≫ e₁.hom := by
    rw [Iso.eq_inv_comp]
    apply ((F.obj ℒ₁.obj).unitHomEquiv).injective
    apply (ℒ₁.obj.overSectionsEquiv U).injective
    have he1_top : ∀ r : Γ(𝒳, U), (e₁.hom.val.app Xtop) r = r • s₁ := fun r ↦ by
      dsimp only [e₁, F, Xtop, overUnitIsoOfNonvanishing, asIso_hom]
      exact unitHomEquiv_symm_overSectionsEquiv_top ℒ₁.obj U s₁ r
    have he2_top : (e₂.hom.val.app Xtop) (1 : Γ(𝒳, U)) = s₂ := by
      dsimp only [e₂, F, Xtop, overUnitIsoOfNonvanishing, asIso_hom]
      exact (unitHomEquiv_symm_overSectionsEquiv_top ℒ₂.obj U s₂ (1 : Γ(𝒳, U))).trans
        (one_smul _ s₂)
    let M₁ : SheafOfModules 𝒳.ringCatSheaf := ℒ₁.obj
    change (M₁.overSectionsEquiv U) _ = (M₁.overSectionsEquiv U) _
    rw [SheafOfModules.overSectionsEquiv_apply, SheafOfModules.overSectionsEquiv_apply]
    change φ.app U ((e₂.hom.val.app Xtop) (1 : Γ(𝒳, U))) =
      (e₁.hom.val.app Xtop) ((gEndo.val.app Xtop) (1 : Γ(𝒳, U)))
    rw [he2_top, hg_act, mul_one, he1_top, hg]
  let dL₁ : 𝒳.Modules := ℒ₁.obj.dual
  let dIso : ℒ₁.dual.obj ≅ dL₁ := eqToIso (InvertibleSheaf.dual_obj ℒ₁)
  let ψ : ℒ₂.obj ⊗ dL₁ ⟶ 𝟙_ 𝒳.Modules :=
    (φ ▷ dL₁) ≫ (InvertibleSheaf.evaluationDualIsoSheaf ℒ₁).hom
  let N := F.obj dL₁
  let fIso : 𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) ⊗ N ≅
      𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) :=
    MonoidalCategory.whiskerRightIso e₁ N ≪≫
      μIso ℒ₁.obj dL₁ ≪≫
      F.mapIso (InvertibleSheaf.evaluationDualIsoSheaf ℒ₁) ≪≫
      uIso
  let tIso : (ℒ₂.tensorProduct ℒ₁.dual).obj ≅ ℒ₂.obj ⊗ dL₁ :=
    ContinuousMetric.tensorObjIso ℒ₂ ℒ₁.dual ≪≫ MonoidalCategory.whiskerLeftIso ℒ₂.obj dIso
  let iso : F.obj (ℒ₂.tensorProduct ℒ₁.dual).obj ≅
      𝟙_ (SheafOfModules.{u} (𝒳.ringCatSheaf.over U)) :=
    F.mapIso tIso ≪≫
      (μIso ℒ₂.obj dL₁).symm ≪≫
      MonoidalCategory.whiskerRightIso e₂.symm N ≪≫
      fIso
  have hfac : F.map (dualEvaluationMap φ) ≫ uIso.hom = iso.hom ≫ gEndo := by
    have hμ_eq (A B : 𝒳.Modules) : (μIso A B).hom = Functor.LaxMonoidal.μ F A B :=
      SheafOfModules.overTensorIso_inv (R := 𝒳.sheaf) (X := U) A B
    have hμ_nat : (F.map φ ▷ N) ≫ (μIso ℒ₁.obj dL₁).hom =
        (μIso ℒ₂.obj dL₁).hom ≫ F.map (φ ▷ dL₁) := by
      have h := Functor.LaxMonoidal.μ_natural F φ (𝟙 dL₁)
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_id] at h
      rw [hμ_eq, hμ_eq]
      exact h
    have hψ_fac : (μIso ℒ₂.obj dL₁).hom ≫ F.map ψ ≫ uIso.hom =
        (e₂.inv ▷ N) ≫ fIso.hom ≫ gEndo := by
      dsimp only [ψ]
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← hμ_nat, Category.assoc,
        Category.assoc, hφ_over, MonoidalCategory.comp_whiskerRight_assoc,
        MonoidalCategory.comp_whiskerRight_assoc]
      congr 1
      exact monoidal_whiskerRight_unitEndo gEndo fIso.hom
    have hdual_eq : dualEvaluationMap φ = tIso.hom ≫ ψ := by
      simp only [dualEvaluationMap, tIso, ψ, dIso, dL₁, Iso.trans_hom, Category.assoc]
      rfl
    rw [hdual_eq, CategoryTheory.Functor.map_comp, Category.assoc,
      ← Iso.inv_hom_id_assoc (μIso ℒ₂.obj dL₁) (F.map ψ ≫ uIso.hom), hψ_fac]
    simp only [iso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
  -- Evaluate `F.map (dualEvaluationMap φ) = iso.hom ≫ gEndo ≫ uIso.inv` at `Over.mk (𝟙 U)`.
  let L_iso : Γ((ℒ₂.tensorProduct ℒ₁.dual).obj, U) →ₗ[Γ(𝒳, U)] Γ(𝒳, U) :=
    (iso.hom.val.app Xtop).hom
  let L_uinv : Γ(𝒳, U) →ₗ[Γ(𝒳, U)] Γ(𝒳, U) := (uIso.inv.val.app Xtop).hom
  have hL_iso_surj : Function.Surjective L_iso := fun b ↦
    ⟨(iso.inv.val.app Xtop) b, by
      have h := congrArg (fun m ↦ (m.val.app Xtop) b) iso.inv_hom_id
      exact h⟩
  have hL_uinv_surj : Function.Surjective L_uinv := fun b ↦
    ⟨(uIso.hom.val.app Xtop) b, by
      have h := congrArg (fun m ↦ (m.val.app Xtop) b) uIso.hom_inv_id
      exact h⟩
  have hcomp_app : ∀ t : Γ((ℒ₂.tensorProduct ℒ₁.dual).obj, U),
      (dualEvaluationMap φ).app U t = g * L_uinv (L_iso t) := by
    intro t
    have heq := congrArg (fun m ↦ (m.val.app Xtop) t)
      (show F.map (dualEvaluationMap φ) = iso.hom ≫ gEndo ≫ uIso.inv by
        rw [← Category.assoc, ← hfac, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    change (dualEvaluationMap φ).app U t = L_uinv ((gEndo.val.app Xtop) (L_iso t)) at heq
    rw [heq, hg_act]
    exact L_uinv.map_smul g (L_iso t)
  ext r
  rw [Scheme.Modules.Hom.mem_imageIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨L_uinv (L_iso t), hcomp_app t⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨b, hb⟩ := hL_uinv_surj c
    obtain ⟨t, ht⟩ := hL_iso_surj b
    exact ⟨t, by rw [hcomp_app t, ht, hb]⟩

/-- The image ideal sheaf of `dualEvaluationMap φ` is of finite type on every affine open. -/
lemma dualEvaluationMap_imageIdealSheaf_fg {𝒳 : Scheme.{u}} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (U : 𝒳.affineOpens) :
    ((dualEvaluationMap φ).imageIdealSheaf.ideal U).FG := by
  let M : InvertibleSheaf 𝒳 := ℒ₂.tensorProduct ℒ₁.dual
  have _ : TauCeti.SheafOfModules.IsInvertible (R := 𝒳.ringCatSheaf) M.obj := M.property
  let F : _root_.SheafOfModules 𝒳.ringCatSheaf := M.obj
  have _ : M.obj.IsLocallyFree := inferInstanceAs F.IsLocallyFree
  have _ : M.obj.IsFiniteType := inferInstanceAs F.IsFiniteType
  have _ : Module.Finite Γ(𝒳, U) Γ(M.obj, U) :=
    M.obj.finite_sections_of_isAffineOpen U.1 U.2
  have htop : (⊤ : Submodule Γ(𝒳, U) Γ(M.obj, U)).FG := Module.Finite.fg_top
  let f : Γ(M.obj, U) →ₗ[Γ(𝒳, U)] Γ(𝒳, U) := ((dualEvaluationMap φ).val.app (op U.1)).hom
  have heq : (dualEvaluationMap φ).imageIdealSheaf.ideal U = Submodule.map f ⊤ := by
    ext r
    simp only [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal,
      Submodule.map_top, LinearMap.mem_range]
    rfl
  rw [heq]
  exact htop.map f

/-- Right-unitor evaluation on a pure tensor section `μ (s ⊗ₜ r)` in `Scheme.Modules`. -/
lemma rightUnitor_hom_app_μ {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) (r : Γ(X, U)) :
    (ρ_ M).hom.app U
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M
        (SheafOfModules.unit X.ringCatSheaf) (s ⊗ₜ[Γ(X, U)] r)) = r • s := by
  have h := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.right_unitality (Scheme.Modules.sectionsFunctor U) M)
    (s ⊗ₜ[Γ(X, U)] r)
  simp only [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_map] at h
  exact h.symm.trans (TensorProduct.rid_tmul s r)

/-- Given an injection `ι : M' ⟶ N` (sectionwise injective) and a morphism `β : M ⟶ N` whose
image on every open lands in the image of `ι`, `β` lifts uniquely to `α : M ⟶ M'` with
`α ≫ ι = β`. -/
noncomputable def liftAlongInjective {Y : Scheme.{u}} {M M' N : Y.Modules}
    (ι : M' ⟶ N) (hι : ∀ W : Y.Opens, Function.Injective (ι.app W))
    (β : M ⟶ N) (hmem : ∀ (W : Y.Opens) (t : Γ(M, W)), ∃ s : Γ(M', W), ι.app W s = β.app W t) :
    {α : M ⟶ M' // α ≫ ι = β} := by
  choose f hf using hmem
  have hf_add : ∀ (W : Y.Opens) (t₁ t₂ : Γ(M, W)), f W (t₁ + t₂) = f W t₁ + f W t₂ :=
    fun W t₁ t₂ ↦ hι W (by rw [hf W (t₁ + t₂), map_add, map_add, hf W t₁, hf W t₂])
  have hf_smul : ∀ (W : Y.Opens) (r : Γ(Y, W)) (t : Γ(M, W)), f W (r • t) = r • f W t :=
    fun W r t ↦ hι W (by
      rw [hf W (r • t), Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, hf W t])
  have hf_nat : ∀ {U V : Y.Opens} (i : V ⟶ U) (t : Γ(M, U)),
      M'.presheaf.map i.op (f U t) = f V (M.presheaf.map i.op t) :=
    fun {U V} i t ↦ hι V (by
      rw [hf V _, ← hom_app_naturality ι i (f U t), hf U t, hom_app_naturality β i t])
  let α : M ⟶ M' :=
    ⟨{ app := fun U ↦
         ModuleCat.ofHom (R := Y.ringCatSheaf.obj.obj U)
           { toFun := f (unop U)
             map_add' := fun t₁ t₂ ↦ hf_add (unop U) t₁ t₂
             map_smul' := fun r t ↦ by
               simp only [RingHom.id_apply]
               exact hf_smul (unop U) r t }
       naturality := fun {U V} i ↦ by
         ext t
         exact (hf_nat i.unop t).symm }⟩
  refine ⟨α, ?_⟩
  apply Scheme.Modules.hom_ext
  intro W
  ext t
  exact hf W t

/-- The morphism lifted by `liftAlongInjective` composes with `ι` to recover `β`. -/
@[simp]
lemma liftAlongInjective_comp {Y : Scheme.{u}} {M M' N : Y.Modules}
    (ι : M' ⟶ N) (hι : ∀ W : Y.Opens, Function.Injective (ι.app W))
    (β : M ⟶ N) (hmem : ∀ (W : Y.Opens) (t : Γ(M, W)), ∃ s : Γ(M', W), ι.app W s = β.app W t) :
    (liftAlongInjective ι hι β hmem).1 ≫ ι = β :=
  (liftAlongInjective ι hι β hmem).2

end MonoidalAndIdealHelpers

end BlowupModelMetric

end AlgebraicGeometry
