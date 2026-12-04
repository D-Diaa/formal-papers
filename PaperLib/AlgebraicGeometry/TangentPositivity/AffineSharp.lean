/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.ClosedAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import PaperLib.AlgebraicGeometry.TangentPositivity.SplitInjectiveComplex
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Flat.Localization
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution

/-!
# Affine Sections of `upperSharp` and Flat Base-Change Compatibility

This file provides the affine-chart computation of `upperSharp i` for a closed immersion
`i : X ⟶ P` and the comparison between local `Ext` groups and cohomology of sections of `i^♭ J`.

## Main declarations

- `AlgebraicGeometry.KoszulAdjunction.evalAb`, `evalAbRes`, `evalAbSmul`: sections over an open
  subset as an additive functor to `AddCommGrpCat`, with restriction and scalar action.
- `AlgebraicGeometry.KoszulAdjunction.sectionsHomologyIso`: canonical natural identification
  `Γ(K.homology r, U) ≅ H^r(Γ(K, U))` for an injective complex `K` exact outside degree `r`.
- `AlgebraicGeometry.KoszulAdjunction.extAffEquiv`, `extAffEquiv_smul`,
  `extAffEquiv_res_basicOpen`: identification
  `Ext^q_{Γ(P, W)}(Γ(X, i ⁻¹ᵁ W), Γ(F, W)) ≃+ H^q(Γ(i^♭ J, i ⁻¹ᵁ W))` with its scalar-linearity
  and flat base-change compatibility along basic opens `P.basicOpen g ≤ W`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace Abelian
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonoidalCategory TensorProduct ChangeOfRings

namespace AlgebraicGeometry.KoszulAdjunction

universe u

/-! ### Section 1: Affine sections of `upperSharp` and affine injective resolutions -/

section AffineSharp

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i]

/-- Evaluation at the top open `W` of a local morphism `(i_* 𝒪_X)|_W ⟶ G|_W`. -/
private def evalAtTop (G : P.Modules) (W : P.Opens) :
    (((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)).over W ⟶ G.over W) →+
      (let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra;
        ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W) ⟶ (Scheme.Modules.sectionsFunctor W).obj G) :=
  let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
  { toFun := fun φ ↦
      { hom' :=
          { toFun := fun b ↦ (φ.val.app (op (Over.mk (𝟙 W)))) b
            map_add' := fun b₁ b₂ ↦ map_add (φ.val.app (op (Over.mk (𝟙 W)))).hom b₁ b₂
            map_smul' := fun a b ↦ (φ.val.app (op (Over.mk (𝟙 W)))).hom.map_smul a b } }
    map_zero' := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
    map_add' := fun _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }

private def overToRestrictEquiv (W : P.Opens) (M G : P.Modules) :
    (M.over W ⟶ G.over W) ≃ (M.restrict W.ι ⟶ G.restrict W.ι) :=
  ((Scheme.Modules.overEquiv W).fullyFaithfulFunctor.homEquiv).trans
    (Iso.homCongr ((Scheme.Modules.overFunctorEquiv W).app M)
      ((Scheme.Modules.overFunctorEquiv W).app G))

private lemma overToRestrictEquiv_app (W : P.Opens) {M G : P.Modules}
    (φ : M.over W ⟶ G.over W) (U : W.toScheme.Opens) (x : Γ(M, W.ι ''ᵁ U)) :
    (G.restrictAppIso W.ι U).hom
        (((overToRestrictEquiv W M G φ).app U) ((M.restrictAppIso W.ι U).inv x)) =
      φ.val.app (op (W.overEquivalence.symm.functor.obj U)) x := rfl

private def restrictIsoSpecEquiv {W : P.Opens} (hW : IsAffineOpen W) (M G : P.Modules) :
    (M.restrict W.ι ⟶ G.restrict W.ι) ≃ (M.restrict hW.fromSpec ⟶ G.restrict hW.fromSpec) :=
  let E₂ : W.toScheme.Modules ≌ (Spec Γ(P, W)).Modules :=
    CategoryTheory.Equivalence.mk
      (Scheme.Modules.restrictFunctor hW.isoSpec.inv)
      (Scheme.Modules.restrictFunctor hW.isoSpec.hom)
      (Scheme.Modules.restrictFunctorInvCompHomIso hW.isoSpec).symm
      (Scheme.Modules.restrictFunctorInvCompHomIso hW.isoSpec.symm)
  let iso (F : P.Modules) :
      (F.restrict W.ι).restrict hW.isoSpec.inv ≅ F.restrict hW.fromSpec :=
    ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hW.isoSpec_inv_ι).app F
  E₂.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (iso M) (iso G))

private lemma fromSpec_top_eq_image {W : P.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec ''ᵁ ⊤ = W.ι ''ᵁ (hW.isoSpec.inv ''ᵁ ⊤) := by
  refine Opens.ext ?_
  change hW.fromSpec.base '' Set.univ = W.ι.base '' (hW.isoSpec.inv.base '' Set.univ)
  rw [← Set.image_comp]
  change hW.fromSpec.base '' Set.univ = (hW.isoSpec.inv ≫ W.ι).base '' Set.univ
  rw [hW.isoSpec_inv_ι]

private lemma restrictIsoSpecEquiv_app_top {W : P.Opens} (hW : IsAffineOpen W)
    {M G : P.Modules} (ψ : M.restrict W.ι ⟶ G.restrict W.ι)
    (x : Γ(M, hW.fromSpec ''ᵁ ⊤)) :
    (G.restrictAppIso hW.fromSpec ⊤).hom
        (((restrictIsoSpecEquiv hW M G ψ).app ⊤) ((M.restrictAppIso hW.fromSpec ⊤).inv x)) =
      G.presheaf.map (eqToHom (fromSpec_top_eq_image hW)).op
        ((G.restrictAppIso W.ι (hW.isoSpec.inv ''ᵁ ⊤)).hom
          ((ψ.app (hW.isoSpec.inv ''ᵁ ⊤))
            ((M.restrictAppIso W.ι (hW.isoSpec.inv ''ᵁ ⊤)).inv
              (M.presheaf.map (eqToHom (fromSpec_top_eq_image hW).symm).op x)))) := by
  change (G.restrictAppIso hW.fromSpec ⊤).hom
      ((((((Scheme.Modules.restrictFunctorCongr hW.isoSpec_inv_ι).inv.app M ≫
          (Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).hom.app M) ≫
        (Scheme.Modules.restrictFunctor hW.isoSpec.inv).map ψ ≫
        ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).inv.app G ≫
          (Scheme.Modules.restrictFunctorCongr hW.isoSpec_inv_ι).hom.app G)).app ⊤))
        ((M.restrictAppIso hW.fromSpec ⊤).inv x)) = _
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

private lemma overToFromSpec_apply {W : P.Opens} (hW : IsAffineOpen W)
    {M G : P.Modules} (φ : M.over W ⟶ G.over W) (b : Γ(M, W)) :
    ((restrictIsoSpecEquiv hW M G (overToRestrictEquiv W M G φ)).app ⊤)
        ((M.fromSpecSectionsEquiv hW) b) =
      (G.fromSpecSectionsEquiv hW) (φ.val.app (op (Over.mk (𝟙 W))) b) := by
  let U₀ : Opens ↥W := hW.isoSpec.inv ''ᵁ ⊤
  have htop : hW.fromSpec ''ᵁ ⊤ = W := by
    rw [Scheme.Hom.image_top_eq_opensRange, hW.opensRange_fromSpec]
  have hU₀W : (W.overEquivalence.symm.functor.obj U₀).left = W :=
    (fromSpec_top_eq_image hW).symm.trans htop
  rw [Scheme.Modules.fromSpecSectionsEquiv_apply M hW b]
  rw [Scheme.Modules.fromSpecSectionsEquiv_apply G hW (φ.val.app (op (Over.mk (𝟙 W))) b)]
  apply (ConcreteCategory.bijective_of_isIso (G.restrictAppIso hW.fromSpec ⊤).hom).1
  rw [restrictIsoSpecEquiv_app_top, Iso.inv_hom_id_apply, overToRestrictEquiv_app]
  have hM : M.presheaf.map (eqToHom (fromSpec_top_eq_image hW).symm).op
      (M.presheaf.map (homOfLE htop.le).op b) =
      M.presheaf.map (eqToHom hU₀W).op b := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [hM]
  let f : W.overEquivalence.symm.functor.obj U₀ ⟶ Over.mk (𝟙 W) :=
    Over.homMk (eqToHom hU₀W) (Subsingleton.elim _ _)
  have hnat : φ.val.app (op (W.overEquivalence.symm.functor.obj U₀))
      (M.presheaf.map (eqToHom hU₀W).op b) =
      G.presheaf.map (eqToHom hU₀W).op (φ.val.app (op (Over.mk (𝟙 W))) b) :=
    PresheafOfModules.naturality_apply φ.val f.op b
  rw [hnat]
  have hG : ∀ y : Γ(G, W),
      G.presheaf.map (eqToHom (fromSpec_top_eq_image hW)).op
        (G.presheaf.map (eqToHom hU₀W).op y) =
      G.presheaf.map (homOfLE htop.le).op y := fun y ↦ by
    erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  exact hG (φ.val.app (op (Over.mk (𝟙 W))) b)

/-- Over an affine open `W`, `evalAtTop` is bijective because `(i_* 𝒪_X)|_W` is quasi-coherent. -/
private theorem bijective_evalAtTop (G : P.Modules) {W : P.Opens} (hW : IsAffineOpen W) :
    Function.Bijective (evalAtTop i G W) := by
  let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
  let M : P.Modules := (Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)
  have _ : M.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward (𝟙_ X.Modules) i
  have _ : (M.restrict hW.fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hW.fromSpec M
  have _ : IsIso ((tilde.adjunction (R := Γ(P, W))).counit.app (M.restrict hW.fromSpec)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (M.restrict hW.fromSpec)
  let eSecM : ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W) ≅ (Scheme.Modules.sectionsFunctor W).obj M :=
    { hom :=
        { hom' :=
            { toFun := fun b ↦ b
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl } }
      inv :=
        { hom' :=
            { toFun := fun b ↦ b
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl } }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let e1 : (M.over W ⟶ G.over W) ≃ (M.restrict W.ι ⟶ G.restrict W.ι) :=
    overToRestrictEquiv W M G
  let e2 : (M.restrict W.ι ⟶ G.restrict W.ι) ≃
      (M.restrict hW.fromSpec ⟶ G.restrict hW.fromSpec) :=
    restrictIsoSpecEquiv hW M G
  let ε := asIso ((tilde.adjunction (R := Γ(P, W))).counit.app (M.restrict hW.fromSpec))
  let e3 : (M.restrict hW.fromSpec ⟶ G.restrict hW.fromSpec) ≃
      (tilde (moduleSpecΓFunctor.obj (M.restrict hW.fromSpec)) ⟶ G.restrict hW.fromSpec) :=
    Iso.homCongr ε.symm (Iso.refl _)
  let e4 : (tilde (moduleSpecΓFunctor.obj (M.restrict hW.fromSpec)) ⟶ G.restrict hW.fromSpec) ≃
      (moduleSpecΓFunctor.obj (M.restrict hW.fromSpec) ⟶
        moduleSpecΓFunctor.obj (G.restrict hW.fromSpec)) :=
    (tilde.adjunction (R := Γ(P, W))).homEquiv _ _
  let e5 : (moduleSpecΓFunctor.obj (M.restrict hW.fromSpec) ⟶
        moduleSpecΓFunctor.obj (G.restrict hW.fromSpec)) ≃
      ((Scheme.Modules.sectionsFunctor W).obj M ⟶ (Scheme.Modules.sectionsFunctor W).obj G) :=
    Iso.homCongr (hW.restrictFromSpecCompModuleSpecΓFunctorIso.app M)
      (hW.restrictFromSpecCompModuleSpecΓFunctorIso.app G)
  let e6 : ((Scheme.Modules.sectionsFunctor W).obj M ⟶ (Scheme.Modules.sectionsFunctor W).obj G) ≃
      (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W) ⟶ (Scheme.Modules.sectionsFunctor W).obj G) :=
    Iso.homCongr eSecM.symm (Iso.refl _)
  let eAll := ((((e1.trans e2).trans e3).trans e4).trans e5).trans e6
  suffices hEq : (evalAtTop i G W : _ → _) = eAll by
    rw [hEq]
    exact eAll.bijective
  funext φ
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun b ↦ ?_
  have htri : e4 (e3 (e2 (e1 φ))) = moduleSpecΓFunctor.map (e2 (e1 φ)) := by
    change (tilde.adjunction (R := Γ(P, W))).homEquiv _ _
        ((tilde.adjunction (R := Γ(P, W))).counit.app (M.restrict hW.fromSpec) ≫ e2 (e1 φ)) =
      moduleSpecΓFunctor.map (e2 (e1 φ))
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      (tilde.adjunction (R := Γ(P, W))).right_triangle_components, Category.id_comp]
  have h56 : (eAll φ).hom b =
      (G.fromSpecSectionsEquiv hW).symm
        (((e2 (e1 φ)).app ⊤) ((M.fromSpecSectionsEquiv hW) b)) := by
    change (eSecM.hom ≫
      (hW.restrictFromSpecCompModuleSpecΓFunctorIso.inv.app M ≫
        e4 (e3 (e2 (e1 φ))) ≫
        hW.restrictFromSpecCompModuleSpecΓFunctorIso.hom.app G)).hom b = _
    rw [htri, IsAffineOpen.restrictFromSpecCompModuleSpecΓFunctorIso_inv_app,
      IsAffineOpen.restrictFromSpecCompModuleSpecΓFunctorIso_hom_app]
    rfl
  rw [h56]
  symm
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  exact overToFromSpec_apply hW φ b

/-- Over an affine open `W` of `P`, sections of `(upperSharp i).obj G` over `i ⁻¹ᵁ W` are
canonically identified with `Γ(P, W)`-linear maps `Γ(X, i ⁻¹ᵁ W) ⟶ Γ(G, W)`. -/
private def sharpAffEquiv (G : P.Modules) {W : P.Opens} (hW : IsAffineOpen W) :
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    Γ((upperSharp i).obj G, i ⁻¹ᵁ W) ≃+
      (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W) ⟶ (Scheme.Modules.sectionsFunctor W).obj G) :=
  let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
  (upperSharpSectionsEquiv i G W).trans
    (AddEquiv.ofBijective (evalAtTop i G W) (bijective_evalAtTop i G hW))

private lemma sharpAffEquiv_apply (G : P.Modules) {W : P.Opens} (hW : IsAffineOpen W)
    (s : Γ((upperSharp i).obj G, i ⁻¹ᵁ W)) (b : Γ(X, i ⁻¹ᵁ W)) :
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    (sharpAffEquiv i G hW s).hom b =
      ((upperSharpSectionsEquiv i G W s).val.app (op (Over.mk (𝟙 W)))) b :=
  rfl

private lemma sharpAffEquiv_naturality {G₁ G₂ : P.Modules} (φ : G₁ ⟶ G₂) {W : P.Opens}
    (hW : IsAffineOpen W) (s : Γ((upperSharp i).obj G₁, i ⁻¹ᵁ W)) :
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    sharpAffEquiv i G₂ hW (((upperSharp i).map φ).app (i ⁻¹ᵁ W) s) =
      sharpAffEquiv i G₁ hW s ≫ (Scheme.Modules.sectionsFunctor W).map φ := by
  let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun b ↦ ?_
  rw [sharpAffEquiv_apply, upperSharpSectionsEquiv_naturality]
  rfl

private lemma sharpAffEquiv_smul (G : P.Modules) {W : P.Opens} (hW : IsAffineOpen W)
    (b c : Γ(X, i ⁻¹ᵁ W)) (s : Γ((upperSharp i).obj G, i ⁻¹ᵁ W)) :
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    (sharpAffEquiv i G hW (b • s)).hom c = (sharpAffEquiv i G hW s).hom (b * c) :=
  upperSharpSectionsEquiv_smul_app i G W b c s

private lemma sharpAffEquiv_res (G : P.Modules) {W' W : P.Opens} (hW' : IsAffineOpen W')
    (hW : IsAffineOpen W) (h : W' ≤ W) (s : Γ((upperSharp i).obj G, i ⁻¹ᵁ W))
    (b : Γ(X, i ⁻¹ᵁ W)) :
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    let _ : Algebra Γ(P, W') Γ(X, i ⁻¹ᵁ W') := (i.app W').hom.toAlgebra
    (sharpAffEquiv i G hW'
      (((upperSharp i).obj G).presheaf.map ((Opens.map i.base).map (homOfLE h)).op s)).hom
        (X.presheaf.map ((Opens.map i.base).map (homOfLE h)).op b) =
      G.presheaf.map (homOfLE h).op ((sharpAffEquiv i G hW s).hom b) := by
  let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
  let _ : Algebra Γ(P, W') Γ(X, i ⁻¹ᵁ W') := (i.app W').hom.toAlgebra
  rw [sharpAffEquiv_apply, sharpAffEquiv_apply]
  have hres := upperSharpSectionsEquiv_res_app i G h s (le_refl W')
    (X.presheaf.map ((Opens.map i.base).map (homOfLE h)).op b)
  refine hres.trans ?_
  let f : Over.mk (homOfLE h) ⟶ Over.mk (𝟙 W) := Over.homMk (homOfLE h) (by simp)
  exact PresheafOfModules.naturality_apply (upperSharpSectionsEquiv i G W s).val f.op b

/-- Sections over an affine open `W` preserve injective sheaves of modules. -/
private lemma injective_sectionsFunctor_of_isAffineOpen {W : P.Opens} (hW : IsAffineOpen W)
    (I : P.Modules) [Injective I] :
    Injective ((Scheme.Modules.sectionsFunctor W).obj I) := by
  have _ : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  have _ : Injective ((Scheme.Modules.restrictFunctor hW.fromSpec).obj I) :=
    (Scheme.Modules.restrictFunctor hW.fromSpec).injective_obj_of_injective inferInstance
  have _ : (tilde.functor Γ(P, W)).PreservesMonomorphisms := inferInstance
  have _ : (moduleSpecΓFunctor (R := Γ(P, W))).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tilde.adjunction (R := Γ(P, W)))
  have _ : Injective
      (moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor hW.fromSpec).obj I)) :=
    (moduleSpecΓFunctor (R := Γ(P, W))).injective_obj_of_injective inferInstance
  exact Injective.of_iso (hW.restrictFromSpecCompModuleSpecΓFunctorIso.app I) inferInstance

/-- `Scheme.Modules.sectionsFunctor W` preserves finite limits. -/
private instance preservesFiniteLimits_sectionsFunctor (W : P.Opens) :
    PreservesFiniteLimits (Scheme.Modules.sectionsFunctor W) := by
  change PreservesFiniteLimits
    ((SheafOfModules.forget P.ringCatSheaf : P.Modules ⥤ _) ⋙
      PresheafOfModules.evaluation _ (op W))
  infer_instance

/-- `Scheme.Modules.sectionsFunctor W` is an additive functor. -/
private instance additive_sectionsFunctor (W : P.Opens) :
    (Scheme.Modules.sectionsFunctor W).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Taking sections over an affine open `W` sends an injective resolution of a quasi-coherent
sheaf `F` on `P` to an injective resolution of `Γ(F, W)` in `ModuleCat Γ(P, W)`. -/
private lemma sectionsFunctor_resolution_of_isAffineOpen {F : P.Modules} [F.IsQuasicoherent]
    (J : CochainComplex P.Modules ℕ) (ι : F ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j)) {W : P.Opens} (hW : IsAffineOpen W) :
    let JW : CochainComplex (ModuleCat.{u} Γ(P, W)) ℕ :=
      ((Scheme.Modules.sectionsFunctor W).mapHomologicalComplex _).obj J
    let ιW := (Scheme.Modules.sectionsFunctor W).map ι
    Mono ιW ∧
      (ShortComplex.mk ιW (JW.d 0 1) (by
        change (Scheme.Modules.sectionsFunctor W).map ι ≫
          (Scheme.Modules.sectionsFunctor W).map (J.d 0 1) = 0
        rw [← Functor.map_comp, hι, Functor.map_zero])).Exact ∧
      (∀ j, JW.ExactAt (j + 1)) ∧
      (∀ j, Injective (JW.X j)) := by
  let JW : CochainComplex (ModuleCat.{u} Γ(P, W)) ℕ :=
    ((Scheme.Modules.sectionsFunctor W).mapHomologicalComplex _).obj J
  let ιW := (Scheme.Modules.sectionsFunctor W).map ι
  have h0 : (ShortComplex.mk ιW (JW.d 0 1) (by
        change (Scheme.Modules.sectionsFunctor W).map ι ≫
          (Scheme.Modules.sectionsFunctor W).map (J.d 0 1) = 0
        rw [← Functor.map_comp, hι, Functor.map_zero])).Exact ∧ Mono ιW := by
    let S := ShortComplex.mk ι (J.d 0 1) hι
    have _ : Mono S.f := inferInstanceAs (Mono ι)
    exact ((S.map (Scheme.Modules.sectionsFunctor W)).exact_and_mono_f_iff_f_is_kernel).2
      ⟨KernelFork.mapIsLimit _ hι'.fIsKernel (Scheme.Modules.sectionsFunctor W)⟩
  refine ⟨h0.2, h0.1, ?_, fun j ↦ injective_sectionsFunctor_of_isAffineOpen hW (J.X j)⟩
  intro j
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 2) (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro s
  constructor
  · intro hs
    have _ : Mono ((Scheme.Modules.toSheaf P).map ι) := Functor.map_mono _ _
    have hιSh : (Scheme.Modules.toSheaf P).map ι ≫
        (((Scheme.Modules.toSheaf P).mapHomologicalComplex _).obj J).d 0 1 = 0 := by
      change (Scheme.Modules.toSheaf P).map ι ≫ (Scheme.Modules.toSheaf P).map (J.d 0 1) = 0
      rw [← Functor.map_comp, hι, Functor.map_zero]
    have hι'Sh : (ShortComplex.mk ((Scheme.Modules.toSheaf P).map ι)
        ((((Scheme.Modules.toSheaf P).mapHomologicalComplex _).obj J).d 0 1) hιSh).Exact :=
      ShortComplex.Exact.map hι' (Scheme.Modules.toSheaf P)
    have hJSh : ∀ m, (((Scheme.Modules.toSheaf P).mapHomologicalComplex _).obj J).ExactAt (m + 1) :=
      fun m ↦ by
        rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp)]
        have hm := (HomologicalComplex.exactAt_iff' J m (m + 1) (m + 2)
          (by simp) (by simp)).mp (hJ m)
        exact ShortComplex.Exact.map hm (Scheme.Modules.toSheaf P)
    have hFl : ∀ m k, Subsingleton
        (((((Scheme.Modules.toSheaf P).mapHomologicalComplex _).obj J).X m).H' (k + 1) W) :=
      fun m k ↦ by
        have _ : Injective (J.X m) := hJInj m
        exact Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque (J.X m) k W
    have hVan : Subsingleton (((Scheme.Modules.toSheaf P).obj F).H' (j + 1) W) :=
      Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen F hW j
    exact Sheaf.H'.exists_d_hom_app_eq_of_resolution
      (K := ((Scheme.Modules.toSheaf P).mapHomologicalComplex _).obj J)
      ((Scheme.Modules.toSheaf P).map ι) hιSh hι'Sh hJSh W hFl j hVan s hs
  · rintro ⟨t, rfl⟩
    change (JW.d j (j + 1) ≫ JW.d (j + 1) (j + 2)).hom t = 0
    rw [JW.d_comp_d]
    rfl

end AffineSharp

/-! ### Section 2: `extMk` under exact functors and sections of `K.homology r` -/

section ExtResolutionMap

/-- `CochainComplex.resolutionExtClass` commutes with any exact functor `R : D ⥤ C`. -/
private lemma resolutionExtClass_mapExactFunctor
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{u} C] [HasExt.{u} D]
    (R : D ⥤ C) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {F : D} {K : CochainComplex D ℕ} (ι : F ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1)) :
    let RK : CochainComplex C ℕ := (R.mapHomologicalComplex _).obj K
    have _ : Mono (R.map ι) := Functor.map_mono R ι
    have hRι : R.map ι ≫ RK.d 0 1 = 0 := by
      change R.map ι ≫ R.map (K.d 0 1) = 0
      rw [← R.map_comp, hι, R.map_zero]
    have hRι' : (ShortComplex.mk (R.map ι) (RK.d 0 1) hRι).Exact := hι'.map R
    have hRK : ∀ j, RK.ExactAt (j + 1) := fun j ↦ by
      rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 2) (by simp) (by simp)]
      exact ((HomologicalComplex.exactAt_iff' K j (j + 1) (j + 2)
        (by simp) (by simp)).mp (hK j)).map R
    ∀ n : ℕ,
      (K.resolutionExtClass ι hι hι' hK n).mapExactFunctor R =
        (Ext.mk₀ (RK.liftCycles (R.map (K.iCycles (n + 1))) (n + 2) (by simp) (by
          change R.map (K.iCycles (n + 1)) ≫ R.map (K.d (n + 1) (n + 2)) = 0
          rw [← R.map_comp, K.iCycles_d, R.map_zero]))).comp
          (RK.resolutionExtClass (R.map ι) hRι hRι' hRK n)
          (zero_add (n + 1)) := by
  intro RK _ hRι hRι' hRK n
  let cMap (m : ℕ) : R.obj (K.cycles m) ⟶ RK.cycles m :=
    RK.liftCycles (R.map (K.iCycles m)) (m + 1) (by simp) (by
      change R.map (K.iCycles m) ≫ R.map (K.d m (m + 1)) = 0
      rw [← R.map_comp, K.iCycles_d, R.map_zero])
  have hcMap (m : ℕ) : cMap m ≫ RK.iCycles m = R.map (K.iCycles m) :=
    RK.liftCycles_i _ _ _ _
  induction n with
  | zero =>
    rw [CochainComplex.resolutionExtClass_zero, CochainComplex.resolutionExtClass_zero,
      Ext.mapExactFunctor_extClass]
    let S₁ := (ShortComplex.mk ι (K.toCycles 0 1) (by
      rw [← cancel_mono (K.iCycles 1), Category.assoc, K.toCycles_i, hι, zero_comp])).map R
    let S₂ := ShortComplex.mk (R.map ι) (RK.toCycles 0 1) (by
      rw [← cancel_mono (RK.iCycles 1), Category.assoc, RK.toCycles_i, hRι, zero_comp])
    have hS₁ : S₁.ShortExact := (K.shortExact_resolution_zero ι hι hι' hK).map_of_exact R
    have hS₂ : S₂.ShortExact := RK.shortExact_resolution_zero (R.map ι) hRι hRι' hRK
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := 𝟙 (R.obj F)
        τ₂ := 𝟙 (R.obj (K.X 0))
        τ₃ := cMap 1
        comm₁₂ := by simp [S₁, S₂]
        comm₂₃ := by
          change 𝟙 (R.obj (K.X 0)) ≫ RK.toCycles 0 1 = R.map (K.toCycles 0 1) ≫ cMap 1
          rw [Category.id_comp, ← cancel_mono (RK.iCycles 1), Category.assoc, hcMap 1,
            ← R.map_comp, K.toCycles_i, RK.toCycles_i]
          rfl }
    have hcomp := ShortComplex.ShortExact.extClass_naturality hS₁ hS₂ φ
    dsimp only [φ] at hcomp
    exact (Ext.comp_mk₀_id hS₁.extClass).symm.trans hcomp
  | succ n ih =>
    rw [CochainComplex.resolutionExtClass_succ, CochainComplex.resolutionExtClass_succ,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    let S₁ := (ShortComplex.mk (K.iCycles (n + 1)) (K.toCycles (n + 1) (n + 2))
      (K.iCycles_toCycles _ _)).map R
    let S₂ := ShortComplex.mk (RK.iCycles (n + 1)) (RK.toCycles (n + 1) (n + 2))
      (RK.iCycles_toCycles _ _)
    have hS₁ : S₁.ShortExact := (K.shortExact_resolution_succ hK n).map_of_exact R
    have hS₂ : S₂.ShortExact := RK.shortExact_resolution_succ hRK n
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := cMap (n + 1)
        τ₂ := 𝟙 (R.obj (K.X (n + 1)))
        τ₃ := cMap (n + 2)
        comm₁₂ := by
          change cMap (n + 1) ≫ RK.iCycles (n + 1) = R.map (K.iCycles (n + 1)) ≫ 𝟙 _
          rw [Category.comp_id, hcMap (n + 1)]
        comm₂₃ := by
          change 𝟙 (R.obj (K.X (n + 1))) ≫ RK.toCycles (n + 1) (n + 2) =
            R.map (K.toCycles (n + 1) (n + 2)) ≫ cMap (n + 2)
          rw [Category.id_comp, ← cancel_mono (RK.iCycles (n + 2)), Category.assoc,
            hcMap (n + 2), ← R.map_comp, K.toCycles_i, RK.toCycles_i]
          rfl }
    have hcomp := ShortComplex.ShortExact.extClass_naturality hS₁ hS₂ φ
    dsimp only [φ] at hcomp
    change hS₁.extClass.comp
        ((Ext.mk₀ (cMap (n + 1))).comp (RK.resolutionExtClass (R.map ι) hRι hRι' hRK n)
          (zero_add (n + 1))) (by omega) =
      (Ext.mk₀ (cMap (n + 2))).comp
        (hS₂.extClass.comp (RK.resolutionExtClass (R.map ι) hRι hRι' hRK n) (by omega))
        (zero_add (n + 2))
    rw [← Ext.comp_assoc_of_second_deg_zero, hcomp,
      Ext.comp_assoc (Ext.mk₀ (cMap (n + 2))) hS₂.extClass
        (RK.resolutionExtClass (R.map ι) hRι hRι' hRK n)
        (zero_add 1) (show 1 + (n + 1) = n + 2 by omega) (show 0 + 1 + (n + 1) = n + 2 by omega)]

/-- `CochainComplex.extMk` commutes with any exact functor `R : D ⥤ C`. -/
private lemma extMk_mapExactFunctor
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{u} C] [HasExt.{u} D]
    (R : D ⥤ C) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {F P : D} {K : CochainComplex D ℕ} (ι : F ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1))
    {n : ℕ} (f : P ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    let RK : CochainComplex C ℕ := (R.mapHomologicalComplex _).obj K
    have _ : Mono (R.map ι) := Functor.map_mono R ι
    have hRι : R.map ι ≫ RK.d 0 1 = 0 := by
      change R.map ι ≫ R.map (K.d 0 1) = 0
      rw [← R.map_comp, hι, R.map_zero]
    have hRι' : (ShortComplex.mk (R.map ι) (RK.d 0 1) hRι).Exact := hι'.map R
    have hRK : ∀ j, RK.ExactAt (j + 1) := fun j ↦ by
      rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 2) (by simp) (by simp)]
      exact ((HomologicalComplex.exactAt_iff' K j (j + 1) (j + 2)
        (by simp) (by simp)).mp (hK j)).map R
    (CochainComplex.extMk ι hι hι' hK f hf).mapExactFunctor R =
      CochainComplex.extMk (K := RK) (R.map ι) hRι hRι' hRK (R.map f) (by
        change R.map f ≫ R.map (K.d n (n + 1)) = 0
        rw [← R.map_comp, hf, R.map_zero]) := by
  intro RK _ hRι hRι' hRK
  cases n with
  | zero =>
    rw [CochainComplex.extMk_of_deg_zero, CochainComplex.extMk_of_deg_zero, Ext.mapExactFunctor_mk₀]
    congr 1
    rw [← cancel_mono (R.map ι), ← R.map_comp, hι'.lift_f, hRι'.lift_f]
  | succ n =>
    rw [CochainComplex.extMk_of_deg_succ, CochainComplex.extMk_of_deg_succ,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      resolutionExtClass_mapExactFunctor R ι hι hι' hK n,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    congr 2
    rw [← cancel_mono (RK.iCycles (n + 1)), Category.assoc, HomologicalComplex.liftCycles_i,
      ← R.map_comp, HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]

/-- Sections of an `𝒪_X`-module over `U` as an additive functor to `AddCommGrpCat`. -/
@[expose]
def evalAb (X : Scheme.{u}) (U : X.Opens) : X.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.sectionsFunctor U ⋙ forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}

private instance preservesFiniteLimits_evalAb (X : Scheme.{u}) (U : X.Opens) :
    PreservesFiniteLimits (evalAb X U) := by
  dsimp [evalAb]
  infer_instance

instance instAdditiveEvalAb (X : Scheme.{u}) (U : X.Opens) : (evalAb X U).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Restriction of sections `V ≤ U` as a natural transformation `evalAb X U ⟶ evalAb X V`. -/
@[expose]
def evalAbRes (X : Scheme.{u}) {V U : X.Opens} (h : V ≤ U) :
    evalAb X U ⟶ evalAb X V where
  app M := M.presheaf.map (homOfLE h).op
  naturality _ _ φ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    (PresheafOfModules.naturality_apply φ.val (homOfLE h).op x).symm

@[simp]
lemma evalAbRes_app_apply (X : Scheme.{u}) {V U : X.Opens} (h : V ≤ U)
    (M : X.Modules) (x : Γ(M, U)) :
    (evalAbRes X h).app M x = M.presheaf.map (homOfLE h).op x := rfl

/-- Scalar multiplication by `b : Γ(X, U)` as a natural transformation `evalAb X U ⟶ evalAb X U`. -/
@[expose]
def evalAbSmul (X : Scheme.{u}) (U : X.Opens) (b : Γ(X, U)) :
    evalAb X U ⟶ evalAb X U where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun x ↦ b • x
      map_zero' := smul_zero b
      map_add' := fun x y ↦ smul_add b x y }
  naturality _ _ φ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    (φ.app_smul b x).symm

@[simp]
lemma evalAbSmul_app_apply (X : Scheme.{u}) (U : X.Opens) (b : Γ(X, U))
    (M : X.Modules) (x : Γ(M, U)) :
    (evalAbSmul X U b).app M x = b • x := rfl

private lemma shiftTruncι_mono {X : Scheme.{u}} (K : CochainComplex X.Modules ℕ) (r : ℕ) :
    Mono (shiftTruncι K r) :=
  inferInstanceAs (Mono (K.homologyι r))

private lemma shiftTruncι_comp_d {X : Scheme.{u}} (K : CochainComplex X.Modules ℕ) (r : ℕ) :
    shiftTruncι K r ≫ (shiftTrunc K r).d 0 1 = 0 := by
  rw [shiftTrunc_d_zero_one]
  exact K.homologyι_comp_fromOpcycles r (r + 1)

private lemma shiftTruncι_exact {X : Scheme.{u}} (K : CochainComplex X.Modules ℕ) (r : ℕ) :
    (ShortComplex.mk (shiftTruncι K r) ((shiftTrunc K r).d 0 1)
      (shiftTruncι_comp_d K r)).Exact := by
  have h : ShortComplex.mk (shiftTruncι K r) ((shiftTrunc K r).d 0 1) (shiftTruncι_comp_d K r) =
      ShortComplex.mk (K.homologyι r) (K.fromOpcycles r (r + 1))
        (K.homologyι_comp_fromOpcycles r (r + 1)) := by
    congr 1
  rw [h]
  exact ShortComplex.exact_of_f_is_kernel _ (K.homologyIsKernel r (r + 1) (by simp))

private lemma isIso_liftCycles_evalAb {X : Scheme.{u}} (K : CochainComplex X.Modules ℕ) (r : ℕ)
    (U : X.Opens) :
    let S := shiftTrunc K r
    let ιS := shiftTruncι K r
    let cU := ((evalAb X U).mapHomologicalComplex _).obj S
    have h0 : (evalAb X U).map ιS ≫ cU.d 0 1 = 0 := by
      change (evalAb X U).map ιS ≫ (evalAb X U).map (S.d 0 1) = 0
      rw [← Functor.map_comp, shiftTruncι_comp_d, Functor.map_zero]
    IsIso (cU.liftCycles ((evalAb X U).map ιS) 1 (by simp) h0) := by
  intro S ιS cU h0
  let S0 : ShortComplex X.Modules := ShortComplex.mk ιS (S.d 0 1) (shiftTruncι_comp_d K r)
  have _ : Mono S0.f := shiftTruncι_mono K r
  have hMap : (S0.map (evalAb X U)).Exact ∧ Mono ((evalAb X U).map ιS) :=
    ((S0.map (evalAb X U)).exact_and_mono_f_iff_f_is_kernel).2
      ⟨KernelFork.mapIsLimit _ (shiftTruncι_exact K r).fIsKernel (evalAb X U)⟩
  have _ : Mono (S0.map (evalAb X U)).f := hMap.2
  let hIso := IsLimit.conePointUniqueUpToIso hMap.1.fIsKernel (cU.cyclesIsKernel 0 1 (by simp))
  have hEq : cU.liftCycles ((evalAb X U).map ιS) 1 (by simp) h0 = hIso.hom := by
    rw [← cancel_mono (cU.iCycles 0), HomologicalComplex.liftCycles_i]
    change (evalAb X U).map S0.f = hIso.hom ≫ cU.iCycles 0
    simpa using (IsLimit.conePointUniqueUpToIso_hom_comp hMap.1.fIsKernel
      (cU.cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero).symm
  rw [hEq]
  infer_instance

/-- For an injective complex `K` on `X` exact outside degree `r`, sections of `K.homology r` over
any open `U` are naturally isomorphic to `H^r(Γ(K, U))`. -/
def sectionsHomologyIso {X : Scheme.{u}} (K : CochainComplex X.Modules ℕ) (r : ℕ)
    (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q) (U : X.Opens) :
    (evalAb X U).obj (K.homology r) ≅
      (((evalAb X U).mapHomologicalComplex _).obj K).homology r :=
  let S := shiftTrunc K r
  let ιS := shiftTruncι K r
  let cU : CochainComplex AddCommGrpCat.{u} ℕ :=
    ((evalAb X U).mapHomologicalComplex _).obj S
  have h0 : (evalAb X U).map ιS ≫ cU.d 0 1 = 0 := by
    change (evalAb X U).map ιS ≫ (evalAb X U).map (S.d 0 1) = 0
    rw [← Functor.map_comp, shiftTruncι_comp_d, Functor.map_zero]
  let fLift := cU.liftCycles ((evalAb X U).map ιS) 1 (by simp) h0
  have _ : IsIso fLift := isIso_liftCycles_evalAb K r U
  have _ : IsIso (cU.homologyπ 0) := CochainComplex.isIso_homologyπ₀ (K := cU)
  asIso fLift ≪≫ asIso (cU.homologyπ 0) ≪≫
    (homologyShiftTruncIso K r hInj hEx (evalAb X U) 0).symm

/-- `sectionsHomologyIso` is natural in ANY natural transformation `τ : evalAb X U ⟶ evalAb X V`
(covering both restriction `evalAbRes` and scalar multiplication `evalAbSmul`). -/
lemma sectionsHomologyIso_naturality {X : Scheme.{u}} (K : CochainComplex X.Modules ℕ)
    (r : ℕ) (hInj : ∀ q, Injective (K.X q)) (hEx : ∀ q, q ≠ r → K.ExactAt q)
    {U V : X.Opens} (τ : evalAb X U ⟶ evalAb X V) :
    (sectionsHomologyIso K r hInj hEx U).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app K) r =
      τ.app (K.homology r) ≫ (sectionsHomologyIso K r hInj hEx V).hom := by
  let S := shiftTrunc K r
  let ιS := shiftTruncι K r
  let cU := ((evalAb X U).mapHomologicalComplex _).obj S
  let cV := ((evalAb X V).mapHomologicalComplex _).obj S
  let fS : cU ⟶ cV := (NatTrans.mapHomologicalComplex τ _).app S
  let fK : ((evalAb X U).mapHomologicalComplex _).obj K ⟶
      ((evalAb X V).mapHomologicalComplex _).obj K :=
    (NatTrans.mapHomologicalComplex τ _).app K
  have h0U : (evalAb X U).map ιS ≫ cU.d 0 1 = 0 := by
    change (evalAb X U).map ιS ≫ (evalAb X U).map (S.d 0 1) = 0
    rw [← Functor.map_comp, shiftTruncι_comp_d, Functor.map_zero]
  have h0V : (evalAb X V).map ιS ≫ cV.d 0 1 = 0 := by
    change (evalAb X V).map ιS ≫ (evalAb X V).map (S.d 0 1) = 0
    rw [← Functor.map_comp, shiftTruncι_comp_d, Functor.map_zero]
  have hstep1 : cU.liftCycles ((evalAb X U).map ιS) 1 (by simp) h0U ≫
        HomologicalComplex.cyclesMap fS 0 =
      τ.app (K.homology r) ≫ cV.liftCycles ((evalAb X V).map ιS) 1 (by simp) h0V := by
    rw [← cancel_mono (cV.iCycles 0), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
      HomologicalComplex.liftCycles_i]
    exact τ.naturality ιS
  have hstep2 : (cU.liftCycles ((evalAb X U).map ιS) 1 (by simp) h0U ≫ cU.homologyπ 0) ≫
        HomologicalComplex.homologyMap fS 0 =
      τ.app (K.homology r) ≫
        (cV.liftCycles ((evalAb X V).map ιS) 1 (by simp) h0V ≫ cV.homologyπ 0) := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality fS 0, ← Category.assoc,
      hstep1, Category.assoc]
  have hnat := homologyShiftTruncIso_naturality K r hInj hEx τ 0
  have hstep3 : (homologyShiftTruncIso K r hInj hEx (evalAb X U) 0).inv ≫
        HomologicalComplex.homologyMap fK r =
      HomologicalComplex.homologyMap fS 0 ≫
        (homologyShiftTruncIso K r hInj hEx (evalAb X V) 0).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr hnat.symm
  dsimp only [sectionsHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  rw [Category.assoc, Category.assoc, hstep3, ← Category.assoc, ← Category.assoc, hstep2,
    Category.assoc, Category.assoc]

end ExtResolutionMap

/-! ### Section 3: Affine `Ext` comparison and flat base-change compatibility -/

section AffineExt

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i]

/-- On an affine open `W` of `P`, an injective resolution `(J, ι)` of a quasi-coherent `F`
computes `Ext^q_{Γ(P, W)}(Γ(X, i ⁻¹ᵁ W), Γ(F, W))` as `H^q(Γ(i^♭ J, i ⁻¹ᵁ W))`. -/
def extAffEquiv {F : P.Modules} [F.IsQuasicoherent]
    (J : CochainComplex P.Modules ℕ) (ι : F ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j)) {W : P.Opens} (hW : IsAffineOpen W) (q : ℕ) :
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    Abelian.Ext.{u} (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W))
      ((Scheme.Modules.sectionsFunctor W).obj F) q ≃+
      (((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj
        (((upperSharp i).mapHomologicalComplex _).obj J)).homology q :=
  let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
  let JW := ((Scheme.Modules.sectionsFunctor W).mapHomologicalComplex _).obj J
  let ιW := (Scheme.Modules.sectionsFunctor W).map ι
  have hres := sectionsFunctor_resolution_of_isAffineOpen J ι hι hι' hJ hJInj hW
  have _ : Mono ιW := hres.1
  let G_A : ModuleCat.{u} Γ(P, W) ⥤ AddCommGrpCat.{u} :=
    preadditiveCoyoneda.obj (op (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W)))
  let R_A : (G_A ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy
      (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W)) :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }
  have hP : ∀ j m, Subsingleton
      (Abelian.Ext.{u} (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W)) (JW.X j) (m + 1)) := fun j m ↦ by
    have _ : Injective (JW.X j) := hres.2.2.2 j
    exact Abelian.Ext.subsingleton_of_injective _ _ m
  let e1 : Abelian.Ext.{u} (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W))
      ((Scheme.Modules.sectionsFunctor W).obj F) q ≃+
      ((G_A.mapHomologicalComplex _).obj JW).homology q :=
    CochainComplex.extAddEquivHomologyOfResolution ιW (by
      change (Scheme.Modules.sectionsFunctor W).map ι ≫
        (Scheme.Modules.sectionsFunctor W).map (J.d 0 1) = 0
      rw [← Functor.map_comp, hι, Functor.map_zero]) hres.2.1 hres.2.2.1 hP G_A R_A q
  let eG : Scheme.Modules.sectionsFunctor W ⋙ G_A ≅ upperSharp i ⋙ evalAb X (i ⁻¹ᵁ W) :=
    NatIso.ofComponents (fun G ↦ (sharpAffEquiv i G hW).symm.toAddCommGrpIso)
      (fun {G₁ G₂} φ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
        (f : ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W) ⟶ (Scheme.Modules.sectionsFunctor W).obj G₁) ↦
        (sharpAffEquiv i G₂ hW).injective <| by
          change sharpAffEquiv i G₂ hW
              ((sharpAffEquiv i G₂ hW).symm (f ≫ (Scheme.Modules.sectionsFunctor W).map φ)) =
            sharpAffEquiv i G₂ hW (((upperSharp i).map φ).app (i ⁻¹ᵁ W)
              ((sharpAffEquiv i G₁ hW).symm f))
          rw [AddEquiv.apply_symm_apply, sharpAffEquiv_naturality, AddEquiv.apply_symm_apply])
  let eC : (G_A.mapHomologicalComplex _).obj JW ≅
      ((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj
        (((upperSharp i).mapHomologicalComplex _).obj J) :=
    (NatIso.mapHomologicalComplex eG _).app J
  e1.trans (HomologicalComplex.homologyMapIso eC q).addCommGroupIsoToAddEquiv

/-- `extAffEquiv` is `Γ(P, W)`-linear (where `a : Γ(P, W)` acts on `H^q(Γ(K, i ⁻¹ᵁ W))` via
`evalAbSmul X (i ⁻¹ᵁ W) (i.app W a)`). -/
lemma extAffEquiv_smul {F : P.Modules} [F.IsQuasicoherent]
    (J : CochainComplex P.Modules ℕ) (ι : F ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j)) {W : P.Opens} (hW : IsAffineOpen W) (q : ℕ)
    (a : Γ(P, W))
    (x : let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
      Abelian.Ext.{u} (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W))
        ((Scheme.Modules.sectionsFunctor W).obj F) q) :
    let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
    extAffEquiv i J ι hι hι' hJ hJInj hW q (a • x) =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (evalAbSmul X (i ⁻¹ᵁ W) (i.app W a)) _).app
          (((upperSharp i).mapHomologicalComplex _).obj J)) q
        (extAffEquiv i J ι hι hι' hJ hJInj hW q x) := by
  let _ : Algebra Γ(P, W) Γ(X, i ⁻¹ᵁ W) := (i.app W).hom.toAlgebra
  let JW := ((Scheme.Modules.sectionsFunctor W).mapHomologicalComplex _).obj J
  let ιW := (Scheme.Modules.sectionsFunctor W).map ι
  have hres := sectionsFunctor_resolution_of_isAffineOpen J ι hι hι' hJ hJInj hW
  have _ : Mono ιW := hres.1
  let G_A : ModuleCat.{u} Γ(P, W) ⥤ AddCommGrpCat.{u} :=
    preadditiveCoyoneda.obj (op (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W)))
  let R_A : (G_A ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy
      (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W)) :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }
  have hP : ∀ j m, Subsingleton
      (Abelian.Ext.{u} (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W)) (JW.X j) (m + 1)) := fun j m ↦ by
    have _ : Injective (JW.X j) := hres.2.2.2 j
    exact Abelian.Ext.subsingleton_of_injective _ _ m
  let τA : G_A ⟶ G_A :=
    preadditiveCoyoneda.map (op (a • 𝟙 (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W))))
  have hsmul : a • x =
      (Ext.mk₀ (a • 𝟙 (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W)))).comp x (zero_add q) := by
    rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
  have he1 := CochainComplex.extAddEquivHomologyOfResolution_naturality ιW (by
      change (Scheme.Modules.sectionsFunctor W).map ι ≫
        (Scheme.Modules.sectionsFunctor W).map (J.d 0 1) = 0
      rw [← Functor.map_comp, hι, Functor.map_zero])
    hres.2.1 hres.2.2.1 hP G_A R_A hP (a • 𝟙 (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W))) R_A τA
    (fun _ ↦ rfl) q x
  let eG : Scheme.Modules.sectionsFunctor W ⋙ G_A ≅ upperSharp i ⋙ evalAb X (i ⁻¹ᵁ W) :=
    NatIso.ofComponents (fun G ↦ (sharpAffEquiv i G hW).symm.toAddCommGrpIso)
      (fun {G₁ G₂} φ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
        (f : ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W) ⟶ (Scheme.Modules.sectionsFunctor W).obj G₁) ↦
        (sharpAffEquiv i G₂ hW).injective <| by
          change sharpAffEquiv i G₂ hW
              ((sharpAffEquiv i G₂ hW).symm (f ≫ (Scheme.Modules.sectionsFunctor W).map φ)) =
            sharpAffEquiv i G₂ hW (((upperSharp i).map φ).app (i ⁻¹ᵁ W)
              ((sharpAffEquiv i G₁ hW).symm f))
          rw [AddEquiv.apply_symm_apply, sharpAffEquiv_naturality, AddEquiv.apply_symm_apply])
  have hsq : Functor.whiskerLeft (Scheme.Modules.sectionsFunctor W) τA ≫ eG.hom =
      eG.hom ≫ Functor.whiskerLeft (upperSharp i) (evalAbSmul X (i ⁻¹ᵁ W) (i.app W a)) := by
    refine NatTrans.ext (funext fun G ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
        (f : ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W) ⟶ (Scheme.Modules.sectionsFunctor W).obj G) ↦ ?_)
    apply (sharpAffEquiv i G hW).injective
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun c ↦ ?_
    change ((sharpAffEquiv i G hW) ((sharpAffEquiv i G hW).symm
        ((a • 𝟙 (ModuleCat.of Γ(P, W) Γ(X, i ⁻¹ᵁ W))) ≫ f))).hom c =
      ((sharpAffEquiv i G hW) (i.app W a • (sharpAffEquiv i G hW).symm f)).hom c
    rw [AddEquiv.apply_symm_apply, sharpAffEquiv_smul, AddEquiv.apply_symm_apply]
    change f.hom (a • c) = f.hom (i.app W a * c)
    rfl
  let eC : (G_A.mapHomologicalComplex _).obj JW ≅
      ((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj
        (((upperSharp i).mapHomologicalComplex _).obj J) :=
    (NatIso.mapHomologicalComplex eG _).app J
  have hch : (NatTrans.mapHomologicalComplex τA _).app JW ≫ eC.hom =
      eC.hom ≫ (NatTrans.mapHomologicalComplex (evalAbSmul X (i ⁻¹ᵁ W) (i.app W a)) _).app
        (((upperSharp i).mapHomologicalComplex _).obj J) := by
    apply HomologicalComplex.Hom.ext
    funext m
    exact congrArg (fun η : Scheme.Modules.sectionsFunctor W ⋙ G_A ⟶
        upperSharp i ⋙ evalAb X (i ⁻¹ᵁ W) ↦ η.app (J.X m)) hsq
  have hh := congrArg (fun f ↦ HomologicalComplex.homologyMap f q) hch
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hh
  change (HomologicalComplex.homologyMapIso eC q).hom
      (CochainComplex.extAddEquivHomologyOfResolution _ _ _ _ _ _ _ q (a • x)) = _
  rw [hsmul, he1]
  exact ConcreteCategory.congr_hom hh _


/-- For an affine open `W` of `P` and `g : Γ(P, W)`, the base-change map
`Γ(P, P.basicOpen g) ⊗_{Γ(P, W)} Γ(X, i ⁻¹ᵁ W) ⟶ Γ(X, i ⁻¹ᵁ P.basicOpen g)` is an isomorphism. -/
private lemma isIso_extendScalars_basicOpen {W : P.Opens} (hW : IsAffineOpen W) (g : Γ(P, W)) :
    let A := Γ(P, W)
    let B := Γ(X, i ⁻¹ᵁ W)
    let A' := Γ(P, P.basicOpen g)
    let B' := Γ(X, i ⁻¹ᵁ P.basicOpen g)
    let ρ : A →+* A' := (P.presheaf.map (homOfLE (P.basicOpen_le g)).op).hom
    let σ : B →+* B' :=
      (X.presheaf.map ((Opens.map i.base).map (homOfLE (P.basicOpen_le g))).op).hom
    let _ : Algebra A B := (i.app W).hom.toAlgebra
    let _ : Algebra A' B' := (i.app (P.basicOpen g)).hom.toAlgebra
    let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ
    let σA : ModuleCat.of A B ⟶ (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of A' B') :=
      ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of A' B'))
        { toFun := fun b ↦ σ b
          map_add' := fun b₁ b₂ ↦ map_add σ b₁ b₂
          map_smul' := fun a b ↦ by
            simp only [RingHom.id_apply]
            have hcomm : σ ((i.app W).hom a) = (i.app (P.basicOpen g)).hom (ρ a) :=
              (ConcreteCategory.congr_hom (i.naturality (homOfLE (P.basicOpen_le g)).op) a).symm
            change σ ((i.app W).hom a * b) = (i.app (P.basicOpen g)).hom (ρ a) * σ b
            rw [map_mul, hcomm] }
    IsIso ((adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B')).symm σA) := by
  intro A B A' B' ρ σ _ _ adj σA
  let _ : Algebra A A' := ρ.toAlgebra
  let _ : Algebra B B' := σ.toAlgebra
  have _ : IsLocalization.Away g A' := hW.isLocalization_basicOpen g
  have hpreEq : i ⁻¹ᵁ P.basicOpen g = X.basicOpen (i.app W g) := i.preimage_basicOpen g
  have _ : IsLocalization.Away (i.app W g) B' :=
    (hW.preimage i).isLocalization_of_eq_basicOpen (i.app W g)
      ((Opens.map i.base).map (homOfLE (P.basicOpen_le g))) hpreEq
  have hcomm (a : A) : σ ((i.app W).hom a) = (i.app (P.basicOpen g)).hom (ρ a) :=
    (ConcreteCategory.congr_hom (i.naturality (homOfLE (P.basicOpen_le g)).op) a).symm
  let M : ModuleCat.{u} A' := (ModuleCat.extendScalars.{u, u, u} ρ).obj (ModuleCat.of A B)
  let eB : M ⟶ ModuleCat.of A' B' := (adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B')).symm σA
  have heB_one (b : B) : eB.hom ((1 : A') ⊗ₜ[A,ρ] b) = σ b := by
    have h2 := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply eB b
    have h3 : adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B') eB = σA :=
      (adj.homEquiv _ _).apply_symm_apply σA
    exact h2.symm.trans (congrArg (fun f ↦ f.hom b) h3)
  have _ : IsLocalizedModule (Submonoid.powers g) σA.hom :=
    { map_units := fun x ↦ by
        obtain ⟨u, hu⟩ := IsLocalization.map_units A' x
        have hu' : (u : A') = ρ x := hu
        let uInv : A' := (↑u⁻¹ : A')
        refine ⟨⟨algebraMap A _ x,
          { toFun := fun (b' : B') ↦ (i.app (P.basicOpen g)).hom uInv * b'
            map_add' := fun (b₁ b₂ : B') ↦ mul_add _ b₁ b₂
            map_smul' := fun a (b' : B') ↦ by
              change (i.app (P.basicOpen g)).hom uInv *
                  ((i.app (P.basicOpen g)).hom (ρ a) * b') =
                (i.app (P.basicOpen g)).hom (ρ a) *
                  ((i.app (P.basicOpen g)).hom uInv * b')
              rw [mul_left_comm] },
          LinearMap.ext fun (b' : B') ↦ by
            change (i.app (P.basicOpen g)).hom (ρ x) *
                ((i.app (P.basicOpen g)).hom uInv * b') = b'
            rw [← mul_assoc, ← map_mul, ← hu']
            change (i.app (P.basicOpen g)).hom ((u : A') * (↑u⁻¹ : A')) * b' = b'
            rw [Units.mul_inv, map_one, one_mul],
          LinearMap.ext fun (b' : B') ↦ by
            change (i.app (P.basicOpen g)).hom uInv *
                ((i.app (P.basicOpen g)).hom (ρ x) * b') = b'
            rw [← mul_assoc, ← map_mul, ← hu']
            change (i.app (P.basicOpen g)).hom ((↑u⁻¹ : A') * (u : A')) * b' = b'
            rw [Units.inv_mul, map_one, one_mul]⟩, rfl⟩
      surj := fun (b' : B') ↦ by
        obtain ⟨⟨b, ⟨_, ⟨k, rfl⟩⟩⟩, hk⟩ := IsLocalization.surj (Submonoid.powers (i.app W g)) b'
        refine ⟨⟨b, ⟨g ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩⟩, ?_⟩
        change (i.app (P.basicOpen g)).hom (ρ (g ^ k)) * b' = σ b
        rw [← hcomm (g ^ k), map_pow, mul_comm]
        exact hk
      exists_of_eq := fun {b₁ b₂} h ↦ by
        obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ :=
          (IsLocalization.eq_iff_exists (Submonoid.powers (i.app W g)) B').mp h
        refine ⟨⟨g ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩, ?_⟩
        change (i.app W).hom (g ^ k) * b₁ = (i.app W).hom (g ^ k) * b₂
        simpa only [map_pow] using hk }
  let ηB : ModuleCat.of A B ⟶ (ModuleCat.restrictScalars.{u, u, u} ρ).obj M :=
    adj.unit.app (ModuleCat.of A B)
  have hUnitM (x : Submonoid.powers g) :
      IsUnit (algebraMap A (Module.End A ((ModuleCat.restrictScalars.{u, u, u} ρ).obj M)) x) := by
    obtain ⟨u, hu⟩ := IsLocalization.map_units A' x
    have hu' : (u : A') = ρ x := hu
    let uInv : A' := (↑u⁻¹ : A')
    refine ⟨⟨algebraMap A _ x,
      { toFun := fun (m : M) ↦ uInv • m
        map_add' := fun (m₁ m₂ : M) ↦ smul_add uInv m₁ m₂
        map_smul' := fun a (m : M) ↦ by
          change uInv • (ρ a • m) = ρ a • (uInv • m)
          rw [smul_comm] },
      LinearMap.ext fun (m : M) ↦ by
        change ρ x • (uInv • m) = m
        rw [← hu', ← mul_smul]
        change ((u : A') * (↑u⁻¹ : A')) • m = m
        rw [Units.mul_inv, one_smul],
      LinearMap.ext fun (m : M) ↦ by
        change uInv • (ρ x • m) = m
        rw [← hu', ← mul_smul]
        change ((↑u⁻¹ : A') * (u : A')) • m = m
        rw [Units.inv_mul, one_smul]⟩, rfl⟩
  let invA : (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of A' B') →ₗ[A]
      (ModuleCat.restrictScalars.{u, u, u} ρ).obj M :=
    IsLocalizedModule.lift (Submonoid.powers g) σA.hom ηB.hom hUnitM
  have hinv_σ (b : B) : invA (σ b) = (1 : A') ⊗ₜ[A,ρ] b :=
    IsLocalizedModule.lift_apply (Submonoid.powers g) σA.hom ηB.hom hUnitM b
  let eB_inv : ModuleCat.of A' B' ⟶ M :=
    { hom' :=
        { toFun := fun b' ↦ invA b'
          map_add' := fun b₁ b₂ ↦ invA.map_add b₁ b₂
          map_smul' := fun a' b' ↦ by
            simp only [RingHom.id_apply]
            obtain ⟨⟨a, s⟩, ha'⟩ := IsLocalization.surj (Submonoid.powers g) a'
            obtain ⟨u, hu⟩ := IsLocalization.map_units A' s
            let uInv : A' := (↑u⁻¹ : A')
            have hu' : (u : A') = ρ (s : A) := hu
            have ha'' : a' * ρ (s : A) = ρ a := ha'
            let b'_res : (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of A' B') := b'
            let ab'_res : (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of A' B') :=
              a' • b'
            have hscale : (u : A') • invA (a' • b') = (u : A') • (a' • invA b') := by
              have h1 : (u : A') • invA ab'_res = invA ((s : A) • ab'_res) := by
                rw [invA.map_smul (s : A) ab'_res]
                change (u : A') • invA ab'_res = ρ (s : A) • invA ab'_res
                rw [hu']
              have h2 : (s : A) • ab'_res = a • b'_res := by
                change ρ (s : A) • (a' • b') = ρ a • b'
                rw [← mul_smul, mul_comm (ρ (s : A)) a', ha'']
              have h3 : invA (a • b'_res) = (u : A') • (a' • invA b'_res) := by
                rw [invA.map_smul a b'_res]
                change ρ a • invA b'_res = (u : A') • (a' • invA b'_res)
                rw [← mul_smul, hu', mul_comm (ρ (s : A)) a', ha'']
              exact h1.trans ((congrArg invA h2).trans h3)
            calc invA (a' • b') = ((↑u⁻¹ : A') * (u : A')) • invA (a' • b') := by
                  rw [Units.inv_mul, one_smul]
              _ = uInv • ((u : A') • invA (a' • b')) := mul_smul uInv (u : A') _
              _ = uInv • ((u : A') • (a' • invA b')) := congrArg (uInv • ·) hscale
              _ = ((↑u⁻¹ : A') * (u : A')) • (a' • invA b') := (mul_smul uInv (u : A') _).symm
              _ = a' • invA b' := by rw [Units.inv_mul, one_smul] } }
  refine ⟨⟨eB_inv, ?_, ?_⟩⟩
  · apply ModuleCat.ExtendScalars.hom_ext
    intro b
    change invA (eB.hom ((1 : A') ⊗ₜ[A,ρ] b)) = (1 : A') ⊗ₜ[A,ρ] b
    rw [heB_one b]
    exact hinv_σ b
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun b' ↦ ?_
    obtain ⟨⟨b, ⟨_, ⟨k, rfl⟩⟩⟩, hk⟩ := IsLocalization.surj (Submonoid.powers (i.app W g)) b'
    obtain ⟨u, hu⟩ := IsLocalization.map_units A'
      (⟨g ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩ : Submonoid.powers g)
    let uInv : A' := (↑u⁻¹ : A')
    have hmul : (u : A') • b' = σ b := by
      change (i.app (P.basicOpen g)).hom (u : A') * b' = σ b
      rw [hu]
      change (i.app (P.basicOpen g)).hom (ρ (g ^ k)) * b' = σ b
      rw [← hcomm (g ^ k), map_pow, mul_comm]
      exact hk
    have hscale : (u : A') • eB.hom (eB_inv.hom b') = (u : A') • b' := by
      rw [← map_smul eB.hom, ← map_smul eB_inv.hom, hmul]
      change eB.hom (invA (σ b)) = σ b
      exact (congrArg eB.hom (hinv_σ b)).trans (heB_one b)
    calc eB.hom (eB_inv.hom b') = ((↑u⁻¹ : A') * (u : A')) • eB.hom (eB_inv.hom b') := by
          rw [Units.inv_mul, one_smul]
      _ = uInv • ((u : A') • eB.hom (eB_inv.hom b')) := mul_smul uInv (u : A') _
      _ = uInv • ((u : A') • b') := congrArg (uInv • ·) hscale
      _ = ((↑u⁻¹ : A') * (u : A')) • b' := (mul_smul uInv (u : A') _).symm
      _ = b' := by rw [Units.inv_mul, one_smul]

/-- Evaluating `extAffEquiv` on `CochainComplex.extMk ψ` yields the homology class of the cycle
corresponding to `ψ` under `sharpAffEquiv`. -/
private lemma extAffEquiv_extMk {F : P.Modules} [F.IsQuasicoherent]
    (J : CochainComplex P.Modules ℕ) (ι : F ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j)) {U : P.Opens} (hU : IsAffineOpen U) (q : ℕ) :
    let _ : Algebra Γ(P, U) Γ(X, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
    let JU : CochainComplex (ModuleCat.{u} Γ(P, U)) ℕ :=
      ((Scheme.Modules.sectionsFunctor U).mapHomologicalComplex _).obj J
    let ιU := (Scheme.Modules.sectionsFunctor U).map ι
    have hresU := sectionsFunctor_resolution_of_isAffineOpen J ι hι hι' hJ hJInj hU
    have _ : Mono ιU := hresU.1
    let KU := ((evalAb X (i ⁻¹ᵁ U)).mapHomologicalComplex _).obj
      (((upperSharp i).mapHomologicalComplex _).obj J)
    ∀ (ψ : ModuleCat.of Γ(P, U) Γ(X, i ⁻¹ᵁ U) ⟶ JU.X q)
      (hψ : ψ ≫ JU.d q (q + 1) = 0) (c : KU.cycles q),
      KU.iCycles q c = (sharpAffEquiv i (J.X q) hU).symm ψ →
      extAffEquiv i J ι hι hι' hJ hJInj hU q
        (CochainComplex.extMk (K := JU) ιU (by
          change (Scheme.Modules.sectionsFunctor U).map ι ≫
            (Scheme.Modules.sectionsFunctor U).map (J.d 0 1) = 0
          rw [← Functor.map_comp, hι, Functor.map_zero]) hresU.2.1 hresU.2.2.1 ψ hψ) =
        KU.homologyπ q c := by
  intro _ JU ιU hresU _ KU ψ hψ c hc
  let GU : ModuleCat.{u} Γ(P, U) ⥤ AddCommGrpCat.{u} :=
    preadditiveCoyoneda.obj (op (ModuleCat.of Γ(P, U) Γ(X, i ⁻¹ᵁ U)))
  let RU : (GU ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy
      (ModuleCat.of Γ(P, U) Γ(X, i ⁻¹ᵁ U)) :=
    { homEquiv := Equiv.refl _, homEquiv_comp := fun _ _ ↦ rfl }
  have hPU : ∀ j m, Subsingleton
      (Abelian.Ext.{u} (ModuleCat.of Γ(P, U) Γ(X, i ⁻¹ᵁ U)) (JU.X j) (m + 1)) := fun j m ↦ by
    have _ : Injective (JU.X j) := hresU.2.2.2 j
    exact Abelian.Ext.subsingleton_of_injective _ _ m
  let eG : Scheme.Modules.sectionsFunctor U ⋙ GU ≅ upperSharp i ⋙ evalAb X (i ⁻¹ᵁ U) :=
    NatIso.ofComponents (fun G ↦ (sharpAffEquiv i G hU).symm.toAddCommGrpIso)
      (fun {G₁ G₂} φ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
        (f : ModuleCat.of Γ(P, U) Γ(X, i ⁻¹ᵁ U) ⟶ (Scheme.Modules.sectionsFunctor U).obj G₁) ↦
        (sharpAffEquiv i G₂ hU).injective <| by
          change sharpAffEquiv i G₂ hU
              ((sharpAffEquiv i G₂ hU).symm (f ≫ (Scheme.Modules.sectionsFunctor U).map φ)) =
            sharpAffEquiv i G₂ hU (((upperSharp i).map φ).app (i ⁻¹ᵁ U)
              ((sharpAffEquiv i G₁ hU).symm f))
          rw [AddEquiv.apply_symm_apply, sharpAffEquiv_naturality, AddEquiv.apply_symm_apply])
  let eC : (GU.mapHomologicalComplex _).obj JU ≅ KU :=
    (NatIso.mapHomologicalComplex eG _).app J
  let c₀ : ((GU.mapHomologicalComplex _).obj JU).cycles q :=
    HomologicalComplex.cyclesMap eC.inv q c
  have hc₀ : ((GU.mapHomologicalComplex _).obj JU).iCycles q c₀ = RU.homEquiv ψ := by
    have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i eC.inv q) c
    refine h1.trans ?_
    rw [ConcreteCategory.comp_apply, hc]
    exact (sharpAffEquiv i (J.X q) hU).apply_symm_apply ψ
  have hmap_c₀ : HomologicalComplex.cyclesMap eC.hom q c₀ = c := by
    dsimp only [c₀]
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.cyclesMap_comp, Iso.inv_hom_id,
      HomologicalComplex.cyclesMap_id]
    rfl
  change (HomologicalComplex.homologyMap eC.hom q)
    (CochainComplex.extAddEquivHomologyOfResolution _ _ _ _ hPU GU RU q
      (CochainComplex.extMk (K := JU) _ _ _ _ ψ hψ)) = _
  rw [CochainComplex.extAddEquivHomologyOfResolution_extMk _ _ _ _ hPU GU RU ψ hψ c₀ hc₀]
  have hnatπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality eC.hom q) c₀
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatπ
  exact hnatπ.trans (congrArg (KU.homologyπ q) hmap_c₀)

/-- **Flat base-change compatibility of `extAffEquiv`**: for a basic open `W' = P.basicOpen g`
of an affine open `W`, if `α ∈ Ext^q_A(B, Γ(F, W))` and `α' ∈ Ext^q_{A'}(B', Γ(F, W'))` satisfy
the adjunction base-change equation `α ∘ res_F = adj.extEquiv (eB ∘ α')`, then `extAffEquiv`
maps `α` and `α'` to homology classes compatible under restriction of `i^♭ J`. -/
lemma extAffEquiv_res_basicOpen {F : P.Modules} [F.IsQuasicoherent]
    (J : CochainComplex P.Modules ℕ) (ι : F ⟶ J.X 0) [Mono ι] (hι : ι ≫ J.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (J.d 0 1) hι).Exact) (hJ : ∀ j, J.ExactAt (j + 1))
    (hJInj : ∀ j, Injective (J.X j)) {W : P.Opens} (hW : IsAffineOpen W) (g : Γ(P, W)) (q : ℕ) :
    let W' := P.basicOpen g
    let hW' : IsAffineOpen W' := hW.basicOpen g
    let A := Γ(P, W)
    let B := Γ(X, i ⁻¹ᵁ W)
    let A' := Γ(P, W')
    let B' := Γ(X, i ⁻¹ᵁ W')
    let ρ : A →+* A' := (P.presheaf.map (homOfLE (P.basicOpen_le g)).op).hom
    let σ : B →+* B' :=
      (X.presheaf.map ((Opens.map i.base).map (homOfLE (P.basicOpen_le g))).op).hom
    let _ : Algebra A A' := ρ.toAlgebra
    let _ : Algebra A B := (i.app W).hom.toAlgebra
    let _ : Algebra A' B' := (i.app W').hom.toAlgebra
    have _ : IsLocalization.Away g A' := hW.isLocalization_basicOpen g
    have hflat : ρ.Flat := by
      rw [RingHom.Flat]
      exact IsLocalization.flat A' (Submonoid.powers g)
    have _ : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ρ) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
    have _ : (ModuleCat.extendScalars.{u, u, u} ρ).Additive :=
      Functor.additive_of_preserves_binary_products _
    let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ
    let σA : ModuleCat.of A B ⟶
        (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of A' B') :=
      ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of A' B'))
        { toFun := fun b ↦ σ b
          map_add' := fun b₁ b₂ ↦ map_add σ b₁ b₂
          map_smul' := fun a b ↦ by
            simp only [RingHom.id_apply]
            have hcomm : σ ((i.app W).hom a) = (i.app W').hom (ρ a) :=
              (ConcreteCategory.congr_hom (i.naturality (homOfLE (P.basicOpen_le g)).op) a).symm
            change σ ((i.app W).hom a * b) = (i.app W').hom (ρ a) * σ b
            rw [map_mul, hcomm] }
    let eB : (ModuleCat.extendScalars.{u, u, u} ρ).obj (ModuleCat.of A B) ⟶
        ModuleCat.of A' B' :=
      (adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B')).symm σA
    let resF : (Scheme.Modules.sectionsFunctor W).obj F ⟶
        (ModuleCat.restrictScalars.{u, u, u} ρ).obj ((Scheme.Modules.sectionsFunctor W').obj F) :=
      F.val.map (homOfLE (P.basicOpen_le g)).op
    ∀ (α : Abelian.Ext.{u} (ModuleCat.of A B) ((Scheme.Modules.sectionsFunctor W).obj F) q)
      (α' : Abelian.Ext.{u} (ModuleCat.of A' B') ((Scheme.Modules.sectionsFunctor W').obj F) q),
      α.comp (Ext.mk₀ resF) (add_zero q) = adj.extEquiv ((Ext.mk₀ eB).comp α' (zero_add q)) →
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (evalAbRes X ((Opens.map i.base).monotone (P.basicOpen_le g))) _).app
          (((upperSharp i).mapHomologicalComplex _).obj J)) q
        (extAffEquiv i J ι hι hι' hJ hJInj hW q α) =
        extAffEquiv i J ι hι hι' hJ hJInj hW' q α' := by
  intro W' hW' A B A' B' ρ σ _ _ _ _ hflat _ _ adj σA eB resF α α' hEq
  let R := ModuleCat.restrictScalars.{u, u, u} ρ
  let JW : CochainComplex (ModuleCat.{u} A) ℕ :=
    ((Scheme.Modules.sectionsFunctor W).mapHomologicalComplex _).obj J
  let JW' : CochainComplex (ModuleCat.{u} A') ℕ :=
    ((Scheme.Modules.sectionsFunctor W').mapHomologicalComplex _).obj J
  let ιW := (Scheme.Modules.sectionsFunctor W).map ι
  let ιW' := (Scheme.Modules.sectionsFunctor W').map ι
  have hresW := sectionsFunctor_resolution_of_isAffineOpen J ι hι hι' hJ hJInj hW
  have hresW' := sectionsFunctor_resolution_of_isAffineOpen J ι hι hι' hJ hJInj hW'
  have _ : Mono ιW := hresW.1
  have _ : Mono ιW' := hresW'.1
  have hιW0 : ιW ≫ JW.d 0 1 = 0 := by
    change (Scheme.Modules.sectionsFunctor W).map ι ≫
      (Scheme.Modules.sectionsFunctor W).map (J.d 0 1) = 0
    rw [← Functor.map_comp, hι, Functor.map_zero]
  have hιW'0 : ιW' ≫ JW'.d 0 1 = 0 := by
    change (Scheme.Modules.sectionsFunctor W').map ι ≫
      (Scheme.Modules.sectionsFunctor W').map (J.d 0 1) = 0
    rw [← Functor.map_comp, hι, Functor.map_zero]
  have hPW : ∀ j m, Subsingleton
      (Abelian.Ext.{u} (ModuleCat.of A B) (JW.X j) (m + 1)) := fun j m ↦ by
    have _ : Injective (JW.X j) := hresW.2.2.2 j
    exact Abelian.Ext.subsingleton_of_injective _ _ m
  obtain ⟨φ, hφ, rfl⟩ := CochainComplex.extMk_surjective ιW hιW0 hresW.2.1 hresW.2.2.1 hPW α
  let K := ((upperSharp i).mapHomologicalComplex _).obj J
  let s : Γ(K.X q, i ⁻¹ᵁ W) := (sharpAffEquiv i (J.X q) hW).symm φ
  have hφ_eq : sharpAffEquiv i (J.X q) hW s = φ := AddEquiv.apply_symm_apply _ φ
  let s' : Γ(K.X q, i ⁻¹ᵁ W') :=
    (K.X q).presheaf.map ((Opens.map i.base).map (homOfLE (P.basicOpen_le g))).op s
  let φ' : ModuleCat.of A' B' ⟶ JW'.X q := sharpAffEquiv i (J.X q) hW' s'
  have hs_cyc : (K.d q (q + 1)).app (i ⁻¹ᵁ W) s = 0 := by
    apply (sharpAffEquiv i (J.X (q + 1)) hW).injective
    rw [map_zero]
    change sharpAffEquiv i (J.X (q + 1)) hW
      (((upperSharp i).map (J.d q (q + 1))).app (i ⁻¹ᵁ W) s) = 0
    rw [sharpAffEquiv_naturality, hφ_eq]
    exact hφ
  have hs'_cyc : (K.d q (q + 1)).app (i ⁻¹ᵁ W') s' = 0 := by
    have hnat := PresheafOfModules.naturality_apply (K.d q (q + 1)).val
      ((Opens.map i.base).map (homOfLE (P.basicOpen_le g))).op s
    refine hnat.trans ?_
    change (K.X (q + 1)).presheaf.map _ ((K.d q (q + 1)).app (i ⁻¹ᵁ W) s) = 0
    rw [hs_cyc, map_zero]
  have hφ' : φ' ≫ JW'.d q (q + 1) = 0 := by
    have hnat := sharpAffEquiv_naturality i (J.d q (q + 1)) hW' s'
    change sharpAffEquiv i (J.X (q + 1)) hW' ((K.d q (q + 1)).app (i ⁻¹ᵁ W') s') =
      φ' ≫ JW'.d q (q + 1) at hnat
    rw [← hnat, hs'_cyc, map_zero]
  let resJ : JW ⟶ (R.mapHomologicalComplex _).obj JW' :=
    { f := fun j ↦ (J.X j).val.map (homOfLE (P.basicOpen_le g)).op
      comm' := fun j₁ j₂ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
        PresheafOfModules.naturality_apply (J.d j₁ j₂).val (homOfLE (P.basicOpen_le g)).op x }
  have hresι : ιW ≫ resJ.f 0 = resF ≫ R.map ιW' :=
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (PresheafOfModules.naturality_apply ι.val (homOfLE (P.basicOpen_le g)).op x).symm
  have hα'_eq : α' = CochainComplex.extMk (K := JW') ιW' hιW'0 hresW'.2.1 hresW'.2.2.1 φ' hφ' := by
    have _ : IsIso eB := isIso_extendScalars_basicOpen i hW g
    have hcomp_eq : σA ≫ R.map φ' = φ ≫ resJ.f q := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun b ↦ ?_
      change φ'.hom (σ b) = (J.X q).presheaf.map (homOfLE (P.basicOpen_le g)).op (φ.hom b)
      rw [← hφ_eq]
      exact sharpAffEquiv_res i (J.X q) hW' hW (P.basicOpen_le g) s b
    have hunit : adj.unit.app (ModuleCat.of A B) ≫ R.map eB = σA := by
      have h1 : adj.unit.app (ModuleCat.of A B) ≫ (ModuleCat.restrictScalars.{u, u, u} ρ).map eB =
          adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B') eB :=
        (adj.homEquiv_unit (ModuleCat.of A B) (ModuleCat.of A' B') eB).symm
      exact h1.trans ((adj.homEquiv _ _).apply_symm_apply σA)
    have _ : Mono (R.map ιW') := Functor.map_mono R ιW'
    have hRιW'0 : R.map ιW' ≫ ((R.mapHomologicalComplex _).obj JW').d 0 1 = 0 := by
      change R.map ιW' ≫ R.map (JW'.d 0 1) = 0
      rw [← R.map_comp, hιW'0, R.map_zero]
    have hRιW' : (ShortComplex.mk (R.map ιW') (((R.mapHomologicalComplex _).obj JW').d 0 1)
        hRιW'0).Exact := hresW'.2.1.map R
    have hRJW' : ∀ j, ((R.mapHomologicalComplex _).obj JW').ExactAt (j + 1) := fun j ↦ by
      rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 2) (by simp) (by simp)]
      exact ((HomologicalComplex.exactAt_iff' JW' j (j + 1) (j + 2)
        (by simp) (by simp)).mp (hresW'.2.2.1 j)).map R
    have hRHS : adj.extEquiv ((Ext.mk₀ eB).comp
          (CochainComplex.extMk (K := JW') ιW' hιW'0 hresW'.2.1 hresW'.2.2.1 φ' hφ') (zero_add q)) =
        (CochainComplex.extMk (K := JW) ιW hιW0 hresW.2.1 hresW.2.2.1 φ hφ).comp
          (Ext.mk₀ resF) (add_zero q) := by
      rw [Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
        ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), Ext.mk₀_comp_mk₀,
        hunit, extMk_mapExactFunctor R ιW' hιW'0 hresW'.2.1 hresW'.2.2.1 φ' hφ',
        CochainComplex.mk₀_comp_extMk,
        CochainComplex.extMk_comp_mk₀ (φ := resF) (ψ := resJ) ιW hιW0 hresW.2.1 hresW.2.2.1
          (R.map ιW') hRιW'0 hRιW' hRJW' hresι φ hφ]
      simp only [hcomp_eq]
    have h1 : adj.extEquiv ((Ext.mk₀ eB).comp α' (zero_add q)) =
        adj.extEquiv ((Ext.mk₀ eB).comp
          (CochainComplex.extMk (K := JW') ιW' hιW'0 hresW'.2.1 hresW'.2.2.1 φ' hφ')
            (zero_add q)) :=
      hEq.symm.trans hRHS.symm
    have h2 : (Ext.mk₀ eB).comp α' (zero_add q) =
        (Ext.mk₀ eB).comp
          (CochainComplex.extMk (K := JW') ιW' hιW'0 hresW'.2.1 hresW'.2.2.1 φ' hφ')
            (zero_add q) :=
      adj.extEquiv.injective h1
    have h3 := congrArg (fun z ↦ (Ext.mk₀ (inv eB)).comp z (zero_add q)) h2
    simp only [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q),
      Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.mk₀_id_comp] at h3
    exact h3
  rw [hα'_eq]
  let KW := ((evalAb X (i ⁻¹ᵁ W)).mapHomologicalComplex _).obj K
  let KW' := ((evalAb X (i ⁻¹ᵁ W')).mapHomologicalComplex _).obj K
  let resK : KW ⟶ KW' :=
    (NatTrans.mapHomologicalComplex
      (evalAbRes X ((Opens.map i.base).monotone (P.basicOpen_le g))) _).app K
  let zToKW : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ KW.X q :=
    AddCommGrpCat.ofHom ((zmultiplesHom (KW.X q) s).comp (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)
  have hzToKW : zToKW ≫ KW.d q (q + 1) = 0 := by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun x ↦ ?_
    change (K.d q (q + 1)).app (i ⁻¹ᵁ W) (x.down • s) = 0
    rw [map_zsmul, hs_cyc, smul_zero]
  let cW : KW.cycles q := (KW.liftCycles zToKW (q + 1) (by simp) hzToKW) ⟨(1 : ℤ)⟩
  have hcW : KW.iCycles q cW = s := by
    have h1 := ConcreteCategory.congr_hom
      (KW.liftCycles_i zToKW (q + 1) (by simp) hzToKW) ⟨(1 : ℤ)⟩
    rw [ConcreteCategory.comp_apply] at h1
    refine h1.trans ?_
    change (1 : ℤ) • s = s
    exact one_zsmul s
  let cW' : KW'.cycles q := HomologicalComplex.cyclesMap resK q cW
  have hcW' : KW'.iCycles q cW' = (sharpAffEquiv i (J.X q) hW').symm φ' := by
    have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i resK q) cW
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hcW] at h1
    exact h1.trans (AddEquiv.symm_apply_apply _ s').symm
  rw [extAffEquiv_extMk i J ι hι hι' hJ hJInj hW q φ hφ cW hcW,
    extAffEquiv_extMk i J ι hι hι' hJ hJInj hW' q φ' hφ' cW' hcW']
  have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality resK q) cW
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  exact hnat

end AffineExt

end AlgebraicGeometry.KoszulAdjunction

end
