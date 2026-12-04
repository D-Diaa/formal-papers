module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction

import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.RingTheory.LocalRing.Spectrum

/-!
# Failure of Subobject Closure: `QCoh(X)` is Not a Serre Class

Counterexample showing that quasi-coherent sheaves form a weak Serre class that fails to be a
Serre class: on `X = Spec R` for any local integral domain `R` with nonzero non-unit `ϖ ∈ R` and
`U = D(ϖ)`, the extension-by-zero counit `j_!(j^* 𝒪_X) ⟶ 𝒪_X` is a monomorphism in `X.Modules`
into the quasi-coherent unit module `𝒪_X` whose source is not quasi-coherent, specialized
unconditionally to the discrete valuation ring `R = ℤ_{(2)}`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.mono_restrictFunctor_leftAdjoint_counit`,
  `AlgebraicGeometry.Scheme.Modules.not_isQuasicoherent_extensionByZero_unit`,
  `AlgebraicGeometry.Scheme.Modules.not_isClosedUnderSubobjects_isQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.not_isSerreClass_isQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.ZLocTwo`,
  `AlgebraicGeometry.Scheme.Modules.not_isSerreClass_isQuasicoherent_zLocTwo`,
  `AlgebraicGeometry.Scheme.Modules.quasicoherent_weakSerre_not_serre_witness`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### Extension by zero on lower intervals and monomorphicity of the counit -/

section LowerIntervalExtensionHelpers

section PresheafLowerExt
variable {P : Type u} [Preorder P] (R : Pᵒᵖ ⥤ RingCat.{u}) (U : P)

private noncomputable def lowerExtObj
    (F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)) (V : Pᵒᵖ) :
    ModuleCat.{u} (R.obj V) := by
  classical exact if h : V.unop ≤ U then F.obj (op (Over.mk (homOfLE h))) else 0

private noncomputable def lowerExtObjIso
    (F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)) {V : Pᵒᵖ} (h : V.unop ≤ U) :
    lowerExtObj R U F V ≅ F.obj (op (Over.mk (homOfLE h))) := by
  classical exact eqToIso (by simp [lowerExtObj, h])

private lemma isZero_lowerExtObj_of_not_le
    (F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)) {V : P} (h : ¬ V ≤ U) :
    IsZero (lowerExtObj R U F (op V)) := by
  classical rw [lowerExtObj, dite_eq_right h]; exact isZero_zero _

private noncomputable def lowerExtMap
    (F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)) {V W : Pᵒᵖ} (f : V ⟶ W) :
    lowerExtObj R U F V ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj (lowerExtObj R U F W) := by
  classical
  exact if hV : V.unop ≤ U then
    (lowerExtObjIso R U F hV).hom ≫
      F.map (Over.homMk (U := Over.mk (homOfLE (le_trans (leOfHom f.unop) hV)))
        (V := Over.mk (homOfLE hV)) f.unop).op ≫
      (ModuleCat.restrictScalars (R.map f).hom).map
        (lowerExtObjIso R U F (le_trans (leOfHom f.unop) hV)).inv
  else 0

private lemma lowerExtMap_apply (F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R))
    {V W : Pᵒᵖ} (f : V ⟶ W) (hV : V.unop ≤ U) (x : lowerExtObj R U F V) :
    lowerExtMap R U F f x = (lowerExtObjIso R U F (le_trans (leOfHom f.unop) hV)).inv
      (F.map (Over.homMk (U := Over.mk (homOfLE (le_trans (leOfHom f.unop) hV)))
        (V := Over.mk (homOfLE hV)) f.unop).op ((lowerExtObjIso R U F hV).hom x)) := by
  classical rw [lowerExtMap, dite_eq_left hV]; rfl

private noncomputable def lowerExtPresheaf
    (F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)) :
    _root_.PresheafOfModules.{u} R where
  obj := lowerExtObj R U F
  map := lowerExtMap R U F
  map_id V := by
    classical
    by_cases h : V.unop ≤ U
    · ext x; change lowerExtMap R U F (𝟙 V) x = x; erw [lowerExtMap_apply R U F _ h]
      have hi : (Over.homMk (U := Over.mk (homOfLE h))
          (V := Over.mk (homOfLE h)) (𝟙 V).unop).op = 𝟙 _ := Quiver.Hom.op_inj (by ext; rfl)
      rw [hi, F.map_id]; exact (lowerExtObjIso R U F h).toLinearEquiv.symm_apply_apply x
    · exact (isZero_lowerExtObj_of_not_le R U F h).eq_of_src _ _
  map_comp {V W Z} f g := by
    classical
    by_cases h : V.unop ≤ U
    · ext x; change lowerExtMap R U F (f ≫ g) x = lowerExtMap R U F g (lowerExtMap R U F f x)
      have hW := le_trans (leOfHom f.unop) h; have hZ := le_trans (leOfHom g.unop) hW
      erw [lowerExtMap_apply R U F _ h, lowerExtMap_apply R U F _ hW, lowerExtMap_apply R U F _ h]
      have hc : (Over.homMk (U := Over.mk (homOfLE hZ))
          (V := Over.mk (homOfLE h)) (f ≫ g).unop).op =
          (Over.homMk (U := Over.mk (homOfLE hW)) (V := Over.mk (homOfLE h)) f.unop).op ≫
          (Over.homMk (U := Over.mk (homOfLE hZ)) (V := Over.mk (homOfLE hW)) g.unop).op :=
        Quiver.Hom.op_inj (by ext; rfl)
      erw [hc, F.map_comp_apply]; congr 2
      exact ((lowerExtObjIso R U F hW).toLinearEquiv.apply_symm_apply _).symm
    · simp only [lowerExtMap, dite_eq_right h]; exact zero_comp.symm

private noncomputable def lowerExtMapApp
    {F G : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)} (α : F ⟶ G) (V : Pᵒᵖ) :
    lowerExtObj R U F V ⟶ lowerExtObj R U G V := by
  classical
  exact if h : V.unop ≤ U then
    (lowerExtObjIso R U F h).hom ≫ α.app (op (Over.mk (homOfLE h))) ≫ (lowerExtObjIso R U G h).inv
  else 0

private lemma lowerExtMapApp_apply {F G : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)}
    (α : F ⟶ G) (V : Pᵒᵖ) (h : V.unop ≤ U) (x : lowerExtObj R U F V) :
    lowerExtMapApp R U α V x = (lowerExtObjIso R U G h).inv
      (α.app (op (Over.mk (homOfLE h))) ((lowerExtObjIso R U F h).hom x)) := by
  classical rw [lowerExtMapApp, dite_eq_left h]; rfl

private noncomputable def lowerExtFunctor :
    _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R) ⥤ _root_.PresheafOfModules.{u} R where
  obj := lowerExtPresheaf R U
  map {F G} α :=
    { app := lowerExtMapApp R U α
      naturality := by
        intro V W f; classical
        by_cases hV : V.unop ≤ U
        · have hW := le_trans (leOfHom f.unop) hV; ext x
          change lowerExtMapApp R U α W (lowerExtMap R U _ f x) =
            lowerExtMap R U _ f (lowerExtMapApp R U α V x)
          erw [lowerExtMapApp_apply R U α _ hW, lowerExtMap_apply R U _ _ hV,
            lowerExtMap_apply R U _ _ hV, lowerExtMapApp_apply R U α _ hV]
          change (lowerExtObjIso R U _ hW).inv _ = (lowerExtObjIso R U _ hW).inv _; congr 1
          change α.app _ ((lowerExtObjIso R U _ hW).toLinearEquiv
            ((lowerExtObjIso R U _ hW).toLinearEquiv.symm _)) =
            G.map _ ((lowerExtObjIso R U _ hV).toLinearEquiv
              ((lowerExtObjIso R U _ hV).toLinearEquiv.symm _))
          erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          exact _root_.PresheafOfModules.naturality_apply α _ _
        · simp [lowerExtPresheaf, lowerExtMap, lowerExtMapApp, hV] }
  map_id F := by
    apply _root_.PresheafOfModules.hom_ext; intro V; classical
    change lowerExtMapApp R U (𝟙 F) V = 𝟙 (lowerExtObj R U F V)
    by_cases h : V.unop ≤ U
    · simp [lowerExtMapApp, h]
    · exact (isZero_lowerExtObj_of_not_le R U F h).eq_of_src _ _
  map_comp {F G H} α β := by
    apply _root_.PresheafOfModules.hom_ext; intro V; classical
    change lowerExtMapApp R U (α ≫ β) V = lowerExtMapApp R U α V ≫ lowerExtMapApp R U β V
    by_cases h : V.unop ≤ U <;> simp [lowerExtMapApp, h, Category.assoc]

private noncomputable def lowerExtRestrictObjIso
    (F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)) (V : (Over U)ᵒᵖ) :
    lowerExtObj R U F (op V.unop.left) ≅ F.obj V :=
  lowerExtObjIso R U F (leOfHom V.unop.hom)

private noncomputable def lowerExtRestrictHom
    {F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)}
    {G : _root_.PresheafOfModules.{u} R} (α : lowerExtPresheaf R U F ⟶ G) :
    F ⟶ (_root_.PresheafOfModules.pushforward (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ R))).obj G where
  app V := (lowerExtRestrictObjIso R U F V).inv ≫ α.app (op V.unop.left)
  naturality {V W} f := by
    classical ext x
    change α.app (op W.unop.left) ((lowerExtRestrictObjIso R U F W).inv (F.map f x)) =
      G.map ((Over.forget U).op.map f)
        (α.app (op V.unop.left) ((lowerExtRestrictObjIso R U F V).inv x))
    have h := _root_.PresheafOfModules.naturality_apply α ((Over.forget U).op.map f)
      ((lowerExtRestrictObjIso R U F V).inv x)
    change α.app (op W.unop.left)
      (lowerExtMap R U F ((Over.forget U).op.map f) ((lowerExtRestrictObjIso R U F V).inv x)) = _
        at h
    erw [lowerExtMap_apply R U F _ (leOfHom V.unop.hom)] at h
    have hf : (Over.homMk (U := W.unop) (V := V.unop) f.unop.left).op = f := by
      rw [Over.homMk_eta]; rfl
    change α.app _ ((lowerExtRestrictObjIso R U F W).inv
      (F.map (Over.homMk (U := W.unop) (V := V.unop) f.unop.left).op
        ((lowerExtRestrictObjIso R U F V).toLinearEquiv
          ((lowerExtRestrictObjIso R U F V).toLinearEquiv.symm x)))) = _ at h
    erw [LinearEquiv.apply_symm_apply, hf] at h; exact h

private noncomputable def lowerExtExtendApp
    {F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)}
    {G : _root_.PresheafOfModules.{u} R}
    (α : F ⟶ (_root_.PresheafOfModules.pushforward (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ R))).obj G) (V : Pᵒᵖ) :
    lowerExtObj R U F V ⟶ G.obj V := by
  classical
  exact if h : V.unop ≤ U then
    (lowerExtObjIso R U F h).hom ≫ α.app (op (Over.mk (homOfLE h)))
  else 0

private noncomputable def lowerExtExtendHom
    {F : _root_.PresheafOfModules.{u} ((Over.forget U).op ⋙ R)}
    {G : _root_.PresheafOfModules.{u} R}
    (α : F ⟶ (_root_.PresheafOfModules.pushforward (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ R))).obj G) : lowerExtPresheaf R U F ⟶ G where
  app := lowerExtExtendApp R U α
  naturality {V W} f := by
    classical ext x
    change lowerExtExtendApp R U α W (lowerExtMap R U F f x) = G.map f (lowerExtExtendApp R U α V x)
    by_cases hV : V.unop ≤ U
    · have hW := le_trans (leOfHom f.unop) hV
      erw [lowerExtExtendApp, dite_eq_left hW, lowerExtExtendApp, dite_eq_left hV,
        lowerExtMap_apply R U F _ hV]
      change α.app _ ((lowerExtObjIso R U F hW).toLinearEquiv
        ((lowerExtObjIso R U F hW).toLinearEquiv.symm _)) = _
      erw [LinearEquiv.apply_symm_apply]; exact _root_.PresheafOfModules.naturality_apply α _ _
    · have he : lowerExtExtendApp R U α V = 0 := by rw [lowerExtExtendApp, dite_eq_right hV]
      erw [lowerExtMap, dite_eq_right hV, he]; change lowerExtExtendApp R U α W 0 = G.map f 0
      exact (lowerExtExtendApp R U α W).hom.map_zero.trans (G.map f).hom.map_zero.symm

private noncomputable def lowerExtAdjunction :
    lowerExtFunctor R U ⊣
      _root_.PresheafOfModules.pushforward (F := Over.forget U) (𝟙 ((Over.forget U).op ⋙ R)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv F G :=
        { toFun := lowerExtRestrictHom R U
          invFun := lowerExtExtendHom R U
          left_inv α := by
            apply _root_.PresheafOfModules.hom_ext; intro V; classical
            by_cases h : V.unop ≤ U
            · dsimp only [lowerExtExtendHom, lowerExtRestrictHom]
              simp only [lowerExtExtendApp, dite_eq_left h, lowerExtRestrictObjIso]
              exact (lowerExtObjIso R U F h).hom_inv_id_assoc (α.app V)
            · exact (isZero_lowerExtObj_of_not_le R U F h).eq_of_src _ _
          right_inv α := by
            apply _root_.PresheafOfModules.hom_ext; intro V; classical
            dsimp only [lowerExtRestrictHom, lowerExtExtendHom]
            simp only [lowerExtExtendApp, dite_eq_left (leOfHom V.unop.hom), lowerExtRestrictObjIso]
            exact (lowerExtObjIso R U F (V := op V.unop.left) (leOfHom V.unop.hom)).inv_hom_id_assoc
              (α.app V) }
      homEquiv_naturality_left_symm := by
        intro F F' G α β
        change lowerExtExtendHom R U (α ≫ β) = (lowerExtFunctor R U).map α ≫ lowerExtExtendHom R U β
        apply _root_.PresheafOfModules.hom_ext; intro V; classical
        by_cases h : V.unop ≤ U
        · ext x
          change lowerExtExtendApp R U (α ≫ β) V x =
            lowerExtExtendApp R U β V (lowerExtMapApp R U α V x)
          erw [lowerExtExtendApp, dite_eq_left h, lowerExtExtendApp, dite_eq_left h,
            lowerExtMapApp_apply R U α V h]
          change β.app _ (α.app _ ((lowerExtObjIso R U F h).hom x)) =
            β.app _ ((lowerExtObjIso R U F' h).toLinearEquiv
              ((lowerExtObjIso R U F' h).toLinearEquiv.symm _))
          exact (congrArg (β.app _)
            ((lowerExtObjIso R U F' h).toLinearEquiv.apply_symm_apply _)).symm
        · exact (isZero_lowerExtObj_of_not_le R U F h).eq_of_src _ _
      homEquiv_naturality_right := by
        intro F G G' α β
        apply _root_.PresheafOfModules.hom_ext; intro V; exact (Category.assoc _ _ _).symm }

private lemma mono_lowerExtAdjunction_counit (G : _root_.PresheafOfModules.{u} R) :
    Mono ((lowerExtAdjunction R U).counit.app G) := by
  have hc : (lowerExtAdjunction R U).counit.app G = lowerExtExtendHom R U (𝟙 _) :=
    Adjunction.mkOfHomEquiv_counit_app _ G
  rw [hc]
  refine _root_.PresheafOfModules.mono_of_injective fun V ↦ ?_
  classical
  change Function.Injective (lowerExtExtendApp R U (𝟙 _) V)
  by_cases h : V.unop ≤ U
  · rw [lowerExtExtendApp, dite_eq_left h]
    change Function.Injective ((lowerExtObjIso R U _ h).hom ≫ 𝟙 _)
    rw [Category.comp_id]; exact (lowerExtObjIso R U _ h).toLinearEquiv.injective
  · have hz := isZero_lowerExtObj_of_not_le R U
      ((_root_.PresheafOfModules.pushforward (F := Over.forget U)
        (𝟙 ((Over.forget U).op ⋙ R))).obj G) h
    intro x y _
    simpa using (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x).trans
      (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) y).symm

end PresheafLowerExt

private noncomputable def sheafOverLowerExt {X : Scheme.{u}} (U : X.Opens) :
    SheafOfModules.{u} (X.ringCatSheaf.over U) ⥤ SheafOfModules.{u} X.ringCatSheaf :=
  SheafOfModules.forget (X.ringCatSheaf.over U) ⋙ lowerExtFunctor X.ringCatSheaf.obj U ⋙
    _root_.PresheafOfModules.sheafification.{u}
      (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)

private noncomputable def sheafOverLowerExtComm2 {X : Scheme.{u}} (U : X.Opens) :
    𝟭 (SheafOfModules.{u} X.ringCatSheaf) ⋙
      ((SheafOfModules.forget X.ringCatSheaf ⋙
          _root_.PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)) ⋙
        _root_.PresheafOfModules.pushforward.{u} (F := Over.forget U)
          (𝟙 ((Over.forget U).op ⋙ X.ringCatSheaf.obj))) ≅
      SheafOfModules.overFunctor.{u} X.ringCatSheaf U ⋙
        SheafOfModules.forget (X.ringCatSheaf.over U) :=
  NatIso.ofComponents
    (fun _ ↦ _root_.PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ rfl)) (fun _ ↦ rfl)

private noncomputable def sheafOverLowerExtComm1 {X : Scheme.{u}} (U : X.Opens) :
    SheafOfModules.forget (X.ringCatSheaf.over U) ⋙
      (lowerExtFunctor X.ringCatSheaf.obj U ⋙
        _root_.PresheafOfModules.sheafification.{u}
          (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)) ≅
      sheafOverLowerExt U ⋙ 𝟭 (SheafOfModules.{u} X.ringCatSheaf) :=
  Iso.refl _

private noncomputable def sheafOverLowerExtAdj {X : Scheme.{u}} (U : X.Opens) :
    sheafOverLowerExt U ⊣ SheafOfModules.overFunctor.{u} X.ringCatSheaf U :=
  ((lowerExtAdjunction X.ringCatSheaf.obj U).comp
    (_root_.PresheafOfModules.sheafificationAdjunction.{u}
      (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj))).restrictFullyFaithful
    (SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U))
    (Functor.FullyFaithful.id _) (sheafOverLowerExtComm1 U) (sheafOverLowerExtComm2 U)

private lemma mono_sheafOverLowerExtAdj_counit {X : Scheme.{u}} (U : X.Opens)
    (M : SheafOfModules.{u} X.ringCatSheaf) :
    Mono ((sheafOverLowerExtAdj U).counit.app M) := by
  let shF := _root_.PresheafOfModules.sheafification.{u}
    (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let shAdj := _root_.PresheafOfModules.sheafificationAdjunction.{u}
    (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let pAdj₀ := lowerExtAdjunction X.ringCatSheaf.obj U
  have hc := Adjunction.map_restrictFullyFaithful_counit_app
    (pAdj₀.comp shAdj) (SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U))
    (Functor.FullyFaithful.id _) (sheafOverLowerExtComm1 U) (sheafOverLowerExtComm2 U) M
  change (sheafOverLowerExtAdj U).counit.app M = _ at hc
  rw [Adjunction.comp_counit_app] at hc
  have hf₂ : Mono (shF.map (pAdj₀.counit.app ((SheafOfModules.forget X.ringCatSheaf ⋙
      _root_.PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj M))) := by
    have := mono_lowerExtAdjunction_counit X.ringCatSheaf.obj U
      ((SheafOfModules.forget X.ringCatSheaf ⋙
        _root_.PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj M)
    exact shF.map_mono _
  have hf₃ : Mono (shAdj.counit.app M) := by
    have : IsIso shAdj.counit := inferInstance
    have : IsIso (shAdj.counit.app M) := NatIso.isIso_app_of_isIso shAdj.counit M
    exact IsIso.mono_of_iso _
  rw [hc]
  exact mono_comp' (IsIso.mono_of_iso _)
    (mono_comp' (IsIso.mono_of_iso _) (mono_comp' hf₂ hf₃))

private noncomputable def restrictLowerExtAdj {X : Scheme.{u}} (U : X.Opens) :
    (show U.toScheme.Modules ⥤ X.Modules from (overEquiv U).inverse ⋙ sheafOverLowerExt U) ⊣
      restrictFunctor U.ι :=
  (show (show U.toScheme.Modules ⥤ X.Modules from (overEquiv U).inverse ⋙ sheafOverLowerExt U) ⊣
      (show X.Modules ⥤ U.toScheme.Modules from
        SheafOfModules.overFunctor.{u} X.ringCatSheaf U ⋙ (overEquiv U).functor) from
    (overEquiv U).symm.toAdjunction.comp (sheafOverLowerExtAdj U)).ofNatIsoRight
    (overFunctorEquiv U)

/-- For any open subset `U : X.Opens` of a scheme `X` and any `M : X.Modules`, the counit
`j_!(j^* M) ⟶ M` of the extension-by-zero adjunction `(restrictFunctor U.ι).leftAdjoint ⊣
restrictFunctor U.ι` is a monomorphism in `X.Modules`. -/
theorem mono_restrictFunctor_leftAdjoint_counit {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
    Mono ((Adjunction.ofIsRightAdjoint (restrictFunctor U.ι)).counit.app M) := by
  let P_ext := sheafOverLowerExt U
  let E := overEquiv U
  let iM_mod : M.restrict U.ι ≅ E.functor.obj (M.over U) := ((overFunctorEquiv U).app M).symm
  have : IsIso (E.inverse.map iM_mod.hom) := inferInstanceAs (IsIso (E.inverse.mapIso iM_mod).hom)
  let g₁_sh := P_ext.map (E.inverse.map iM_mod.hom)
  let g₂_sh := P_ext.map (E.symm.toAdjunction.counit.app (M.over U))
  let g₃_sh := (sheafOverLowerExtAdj U).counit.app M
  have hg₁ : IsIso g₁_sh := Functor.map_isIso P_ext _
  have hg₂ : IsIso g₂_sh := Functor.map_isIso P_ext _
  have hm_sh : Mono (C := SheafOfModules X.ringCatSheaf) (g₁_sh ≫ g₂_sh ≫ g₃_sh) :=
    mono_comp' (IsIso.mono_of_iso _)
      (mono_comp' (IsIso.mono_of_iso _) (mono_sheafOverLowerExtAdj_counit U M))
  let adj₁ := restrictLowerExtAdj U
  let adj₂ := Adjunction.ofIsRightAdjoint (restrictFunctor U.ι)
  have hm_adj₁ : Mono (adj₁.counit.app M) := hm_sh
  let e_mod := adj₁.leftAdjointUniq adj₂
  have hfac : (e_mod.app (M.restrict U.ι)).hom ≫ adj₂.counit.app M = adj₁.counit.app M :=
    Adjunction.leftAdjointUniq_hom_app_counit adj₁ adj₂ M
  have hm_comp : Mono ((e_mod.app _).hom ≫ adj₂.counit.app M) := hfac.symm ▸ hm_adj₁
  exact (mono_comp_iff_of_isIso (e_mod.app _).hom (adj₂.counit.app M)).1 hm_comp

end LowerIntervalExtensionHelpers

/-! ### Failure of subobject closure and `Spec ℤ_{(2)}` witness -/

section NotSerreClassWitness

private lemma eq_zero_of_isZero_addCommGrpCat {A : AddCommGrpCat.{u}} (hA : IsZero A) (x : A) :
    x = 0 := by
  simpa using ConcreteCategory.congr_hom (hA.eq_of_src (𝟙 A) 0) x

private lemma isZero_sheafify_top_of_isLocalRing {R : Type u} [CommRing R] [IsLocalRing R]
    (P : ((Spec (.of R)).Opens)ᵒᵖ ⥤ AddCommGrpCat.{u}) (hP0 : IsZero (P.obj (op ⊤))) :
    IsZero (((presheafToSheaf (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u}).obj
      P).obj.obj (op ⊤)) := by
  let J := Opens.grothendieckTopology (Spec (.of R))
  let η := CategoryTheory.toSheafify J P
  have : CategoryTheory.Presheaf.IsLocallySurjective J η := inferInstance
  have : Subsingleton (((presheafToSheaf J AddCommGrpCat.{u}).obj P).obj.obj (op ⊤)) := by
    refine ⟨fun s₁ s₂ ↦ ?_⟩
    suffices h0 : ∀ s : ((presheafToSheaf J AddCommGrpCat.{u}).obj P).obj.obj (op ⊤), s = 0 by
      rw [h0 s₁, h0 s₂]
    intro s
    obtain ⟨V, i, ⟨t, ht⟩, hmV⟩ :=
      CategoryTheory.Presheaf.imageSieve_mem J η (U := op ⊤) s (IsLocalRing.closedPoint R) trivial
    have hVtop : V = ⊤ := by
      ext p; simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      exact (IsLocalRing.specializes_closedPoint p).mem_open V.isOpen hmV
    subst hVtop
    have hi : i = 𝟙 ⊤ := Subsingleton.elim _ _
    rw [hi, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at ht
    rw [← ht, eq_zero_of_isZero_addCommGrpCat hP0 t, map_zero]
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- **Failure of quasi-coherence for extension by zero on `Spec R`**: let `R` be a local integral
domain with a nonzero non-unit element `ϖ ∈ R`, and let `X = Spec R` and `U = D(ϖ) ⊆ X` with open
inclusion `j = U.ι`. Then the extension-by-zero counit `j_!(j^* 𝒪_X) ⟶ 𝒪_X` is a monomorphism in
`X.Modules` into the quasi-coherent unit module `𝒪_X`, yet `j_!(j^* 𝒪_X)` is not quasi-coherent. -/
theorem not_isQuasicoherent_extensionByZero_unit {R : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] {ϖ : R} (hϖ₀ : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) :
    let X := Spec (CommRingCat.of R)
    let U : X.Opens := PrimeSpectrum.basicOpen ϖ
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    Mono ((Adjunction.ofIsRightAdjoint (restrictFunctor U.ι)).counit.app OX) ∧
      OX.IsQuasicoherent ∧
      ¬ ((restrictFunctor U.ι).leftAdjoint.obj (OX.restrict U.ι)).IsQuasicoherent := by
  intro X U OX
  let E : X.Modules := (restrictFunctor U.ι).leftAdjoint.obj (OX.restrict U.ι)
  refine ⟨mono_restrictFunctor_leftAdjoint_counit U OX,
    inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent, fun hE ↦ ?_⟩
  have hmU : IsLocalRing.closedPoint R ∉ U := by
    change ¬ ϖ ∉ IsLocalRing.maximalIdeal R
    rw [not_not, IsLocalRing.mem_maximalIdeal]; exact hϖu
  have hnotTop : ¬ (⊤ : X.Opens) ≤ U := fun h ↦ hmU (h trivial)
  let adj₁ := restrictLowerExtAdj U
  let adj₂ := Adjunction.ofIsRightAdjoint (restrictFunctor U.ι)
  let shF := _root_.PresheafOfModules.sheafification.{u}
    (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let N₀ := (overEquiv U).inverse.obj (OX.restrict U.ι)
  let eTot : (show X.Modules from
      shF.obj ((lowerExtFunctor X.ringCatSheaf.obj U).obj N₀.val)) ≅ E :=
    (adj₁.leftAdjointUniq adj₂).app (OX.restrict U.ι)
  have hP0 : IsZero (((lowerExtFunctor X.ringCatSheaf.obj U).obj N₀.val).presheaf.obj (op ⊤)) := by
    have hz := isZero_lowerExtObj_of_not_le X.ringCatSheaf.obj U N₀.val hnotTop
    exact (forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op ⊤))) AddCommGrpCat.{u}).map_isZero hz
  have hSh0 : IsZero ((shF.obj ((lowerExtFunctor X.ringCatSheaf.obj U).obj
      N₀.val)).val.presheaf.obj (op ⊤)) := isZero_sheafify_top_of_isLocalRing _ hP0
  have hE0_ab : IsZero (E.presheaf.obj (op ⊤)) :=
    hSh0.of_iso
      ((toPresheaf X ⋙ (CategoryTheory.evaluation _ _).obj (op ⊤)).mapIso eTot).symm
  have hΓsub : Subsingleton ((moduleSpecΓFunctor (R := CommRingCat.of R)).obj E) :=
    ⟨fun x y ↦
      (eq_zero_of_isZero_addCommGrpCat hE0_ab x).trans
        (eq_zero_of_isZero_addCommGrpCat hE0_ab y).symm⟩
  have hΓ0 : IsZero ((moduleSpecΓFunctor (R := CommRingCat.of R)).obj E) :=
    ModuleCat.isZero_of_subsingleton _
  have : PreservesFiniteLimits (tilde.functor (CommRingCat.of R)) :=
    TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeFunctor
  have : (tilde.functor (CommRingCat.of R)).Additive :=
    (tilde.functor (CommRingCat.of R)).additive_of_preserves_binary_products
  have : IsIso E.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent E
  have hEz : IsZero E :=
    ((tilde.functor (CommRingCat.of R)).map_isZero hΓ0).of_iso (asIso E.fromTildeΓ).symm
  let OU : U.toScheme.Modules := OX.restrict U.ι
  have hOUz : IsZero OU := by
    rw [IsZero.iff_id_eq_zero]
    exact (adj₂.homEquiv OU OX).symm.injective (hEz.eq_of_src _ _)
  let O_unit : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  have hOunitz : IsZero O_unit := hOUz.of_iso (restrictUnitIso U.ι).symm
  let x₀ : U.toScheme := ⟨⟨⊥, Ideal.isPrime_bot⟩, show ϖ ∉ (⊥ : Ideal R) by simpa using hϖ₀⟩
  have : Nontrivial Γ(U.toScheme, ⊤) :=
    RingHom.domain_nontrivial (U.toScheme.presheaf.germ ⊤ x₀ trivial).hom
  have hid_unit : (𝟙 O_unit : O_unit ⟶ O_unit) = 0 := hOunitz.eq_of_src _ _
  have h10 : (1 : Γ(U.toScheme, ⊤)) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun f : O_unit ⟶ O_unit ↦ f.app ⊤) hid_unit)
      (1 : Γ(U.toScheme, ⊤))
  exact one_ne_zero h10

/-- For any local integral domain `R` with a nonzero non-unit `ϖ ∈ R`, quasi-coherent sheaves on
`Spec R` are *not* closed under subobjects in `SheafOfModules (Spec R).ringCatSheaf`. -/
theorem not_isClosedUnderSubobjects_isQuasicoherent {R : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] {ϖ : R} (hϖ₀ : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) :
    ¬ (SheafOfModules.isQuasicoherent
        (Spec (CommRingCat.of R)).ringCatSheaf).IsClosedUnderSubobjects := by
  intro hsub
  obtain ⟨hm, hOX, hnotE⟩ := not_isQuasicoherent_extensionByZero_unit hϖ₀ hϖu
  let X := Spec (CommRingCat.of R)
  let U : X.Opens := PrimeSpectrum.basicOpen ϖ
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let E : X.Modules := (restrictFunctor U.ι).leftAdjoint.obj (OX.restrict U.ι)
  let ε_mod : E ⟶ OX := (Adjunction.ofIsRightAdjoint (restrictFunctor U.ι)).counit.app OX
  have hm_sh : Mono (C := SheafOfModules X.ringCatSheaf) ε_mod := hm
  exact hnotE (@ObjectProperty.prop_of_mono _ _
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) hsub E OX ε_mod hm_sh hOX)

/-- **Failure of the Serre class property for `QCoh(Spec R)`**: for any local integral domain `R`
with a nonzero non-unit `ϖ ∈ R`, `SheafOfModules.isQuasicoherent` on `Spec R` is a weak Serre
class that is *not* a Serre class. -/
theorem not_isSerreClass_isQuasicoherent {R : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] {ϖ : R} (hϖ₀ : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) :
    ¬ (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of R)).ringCatSheaf).IsSerreClass :=
  fun h ↦ not_isClosedUnderSubobjects_isQuasicoherent hϖ₀ hϖu h.toIsClosedUnderSubobjects

/-- Primality of the ideal `(2) ⊂ ℤ`, used to form the discrete valuation ring `ℤ_{(2)}`. -/
scoped instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Int.prime_two

/-- The localization `ℤ_{(2)}` of `ℤ` at the prime ideal `(2)`, serving as an unconditional
domain-authentic local integral domain of Krull dimension `1`. -/
abbrev ZLocTwo : Type := Localization.AtPrime (Ideal.span {(2 : ℤ)})

/-- The uniformizer `2` is nonzero in `ℤ_{(2)}`. -/
theorem zLocTwo_two_ne_zero : algebraMap ℤ ZLocTwo 2 ≠ 0 := by
  have hinj : Function.Injective (algebraMap ℤ ZLocTwo) :=
    IsLocalization.injective ZLocTwo
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(2 : ℤ)}))
  exact fun h ↦ absurd (hinj (h.trans (map_zero _).symm)) (by decide)

/-- The uniformizer `2` is not a unit in `ℤ_{(2)}`. -/
theorem zLocTwo_two_not_isUnit : ¬ IsUnit (algebraMap ℤ ZLocTwo 2) := by
  intro hu
  have hmem : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span (Set.mem_singleton _)
  have hmax : algebraMap ℤ ZLocTwo 2 ∈ IsLocalRing.maximalIdeal ZLocTwo :=
    Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {(2 : ℤ)}) ▸
      Ideal.mem_map_of_mem _ hmem
  exact (IsLocalRing.notMem_maximalIdeal.2 hu) hmax

/-- Unconditional specialization to `Spec ℤ_{(2)}`: `SheafOfModules.isQuasicoherent` on
`Spec ℤ_{(2)}` is not a Serre class. -/
theorem not_isSerreClass_isQuasicoherent_zLocTwo :
    ¬ (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of ZLocTwo)).ringCatSheaf).IsSerreClass :=
  not_isSerreClass_isQuasicoherent zLocTwo_two_ne_zero zLocTwo_two_not_isUnit

/-- **Unconditional weak-Serre-versus-Serre separation witness for `QCoh`**: on `X = Spec ℤ_{(2)}`,
`SheafOfModules.isQuasicoherent X.ringCatSheaf` is a weak Serre class, is not a Serre class, and
exhibits both a nonzero quasi-coherent sheaf (`𝒪_X`) and a nonzero non-quasi-coherent subsheaf
(`j_!(j^* 𝒪_X) ↪ 𝒪_X` for `U = D(2)`). -/
theorem quasicoherent_weakSerre_not_serre_witness :
    let X := Spec (CommRingCat.of ZLocTwo)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsWeakSerreClass ∧
      ¬ (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsSerreClass ∧
      (∃ M : X.Modules, M.IsQuasicoherent ∧ ¬ IsZero M) ∧
      (∃ E : X.Modules, ¬ E.IsQuasicoherent ∧
        ∃ f : E ⟶ SheafOfModules.unit X.ringCatSheaf, Mono f) := by
  intro X
  obtain ⟨hm, hOX, hnotE⟩ :=
    not_isQuasicoherent_extensionByZero_unit zLocTwo_two_ne_zero zLocTwo_two_not_isUnit
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hOX_nz : ¬ IsZero OX := by
    intro hz
    let x₀ : X := IsLocalRing.closedPoint ZLocTwo
    have : Nontrivial Γ(X, ⊤) := RingHom.domain_nontrivial (X.presheaf.germ ⊤ x₀ trivial).hom
    have hid : (𝟙 OX : OX ⟶ OX) = 0 := hz.eq_of_src _ _
    have h10 : (1 : Γ(X, ⊤)) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun f : OX ⟶ OX ↦ f.app ⊤) hid) (1 : Γ(X, ⊤))
    exact one_ne_zero h10
  exact ⟨inferInstance, not_isSerreClass_isQuasicoherent_zLocTwo, ⟨OX, hOX, hOX_nz⟩,
    ⟨_, hnotE, _, hm⟩⟩

end NotSerreClassWitness

end AlgebraicGeometry.Scheme.Modules
