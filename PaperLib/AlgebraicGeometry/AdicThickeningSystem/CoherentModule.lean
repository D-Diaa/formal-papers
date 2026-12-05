module

public import PaperLib.AlgebraicGeometry.AdicThickeningSystem.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Basic

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Preadditive.LeftExact
import TauCeti.AlgebraicGeometry.Modules.Biprod

/-!
# Coherent Formal Modules: Multi-Step Reductions, Finite Colimits, and Pullback

Without any Noetherian hypothesis on an adic thickening system `𝔛 = (X n, ι n)`, the category
`CoherentFormalModule 𝔛` inherits multi-step reduction isomorphisms, additive and finite-colimit
structure, and contravariant pullback from `(𝔛.X n).Modules`, together with the constant-system
equivalence and formal-completion base change.

## Main declarations
- `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf`: `pullback`, `instAdditivePullback`,
  `instHasFiniteColimits`.
- `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule`: `evalFunctor`,
  `evalModulesFunctor`, `transitionIsoOfLE`, `levelMapIso`, `isFinitePresentation_zero`, `zeroObj`,
  `biprodTransitionIso`, `biprodObj`, `biprodBicone`, `biprodIsBilimit`, `instHasZeroObject`,
  `instHasBinaryBiproducts`, `instHasFiniteBiproducts`, `instHasFiniteColimits`,
  `instPreservesFiniteColimitsEvalModulesFunctor`,
  `instPreservesBinaryBiproductsEvalModulesFunctor`, `pullbackTransitionIso`, `pullback`,
  `instAdditivePullback`, `instPreservesFiniteColimitsPullback`,
  `instPreservesBinaryBiproductsPullback`, `pullbackId`, `pullbackComp`, `pullbackCongr`,
  `equivOfIso`, `ofSchemeFunctor`, `not_isZero_ofSchemeFunctor_trivial`, `ofSchemeEquiv`,
  `ofSchemeFunctorPullbackIso`.
- `AlgebraicGeometry.Scheme.formalCompletion`: `pullbackCongr_right_id`,
  `completionFunctorIsoOfSchemePullback`, `instPreservesFiniteColimitsCompletionFunctor`,
  `completionFunctorMapIso`.
-/

public section

open CategoryTheory Limits ZeroObject AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

/-- Contravariant pullback of finitely presented module sheaves along any scheme morphism. -/
@[expose] noncomputable def pullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    FinitelyPresentedSheaf Y ⥤ FinitelyPresentedSheaf X where
  obj M := ⟨(Scheme.Modules.pullback f).obj M.obj,
    have : (M.obj : Y.Modules).IsFinitePresentation := M.property
    Scheme.Modules.isFinitePresentation_pullback f M.obj⟩
  map φ := ObjectProperty.homMk ((Scheme.Modules.pullback f).map φ.hom)
  map_id M := ObjectProperty.hom_ext _ ((Scheme.Modules.pullback f).map_id M.obj)
  map_comp φ ψ := ObjectProperty.hom_ext _ ((Scheme.Modules.pullback f).map_comp φ.hom ψ.hom)

/-- Explicit structural unfolding of `FinitelyPresentedSheaf.pullback`. -/
theorem pullback_def {X Y : Scheme.{u}} (f : X ⟶ Y) : pullback f =
    ⟨fun M ↦ ⟨(Scheme.Modules.pullback f).obj M.obj,
        have : (M.obj : Y.Modules).IsFinitePresentation := M.property
        Scheme.Modules.isFinitePresentation_pullback f M.obj⟩,
      fun φ ↦ ObjectProperty.homMk ((Scheme.Modules.pullback f).map φ.hom),
      fun M ↦ ObjectProperty.hom_ext _ ((Scheme.Modules.pullback f).map_id M.obj),
      fun φ ψ ↦ ObjectProperty.hom_ext _ ((Scheme.Modules.pullback f).map_comp φ.hom ψ.hom)⟩ := rfl

@[simp, grind =] theorem pullback_obj_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : FinitelyPresentedSheaf Y) :
    ((pullback f).obj M).obj = (Scheme.Modules.pullback f).obj M.obj := rfl

@[simp, grind =] theorem pullback_map_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : FinitelyPresentedSheaf Y} (φ : M ⟶ N) :
    ((pullback f).map φ).hom = (Scheme.Modules.pullback f).map φ.hom := rfl

@[simp, grind =] theorem pullback_comp_inclusion {X Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback f ⋙ ObjectProperty.ι (SheafOfModules.isFinitePresentation X.ringCatSheaf) =
      ObjectProperty.ι (SheafOfModules.isFinitePresentation Y.ringCatSheaf) ⋙
        Scheme.Modules.pullback f := rfl

/-- Pullback of finitely presented module sheaves is additive. -/
instance instAdditivePullback {X Y : Scheme.{u}} (f : X ⟶ Y) : (pullback f).Additive :=
  ⟨fun {_ _ φ ψ} ↦
    ObjectProperty.hom_ext _ ((Scheme.Modules.pullback f).map_add (f := φ.hom) (g := ψ.hom))⟩

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

local notation:max f "^*" => Scheme.Modules.pullback f
local notation "pbId" => Scheme.Modules.pullbackId
local notation "pbComp" => Scheme.Modules.pullbackComp
local notation "pbCongr" => Scheme.Modules.pullbackCongr

private noncomputable def natIsoMk {C : Type*} [Category C] {𝔛 : AdicThickeningSystem.{u}}
    {F G : C ⥤ CoherentFormalModule 𝔛} (e : ∀ X n, (F.obj X).obj n ≅ (G.obj X).obj n)
    (htrans : ∀ X n, (𝔛.ι n)^*.map (e X (n + 1)).hom ≫ ((G.obj X).transitionIso n).hom =
      ((F.obj X).transitionIso n).hom ≫ (e X n).hom)
    (hnat : ∀ {X Y : C} (φ : X ⟶ Y) (n : ℕ),
      (F.map φ).app n ≫ (e Y n).hom = (e X n).hom ≫ (G.map φ).app n) : F ≅ G :=
  NatIso.ofComponents (fun X ↦ isoMk (e X) (htrans X)) fun {X Y} φ ↦ hom_ext fun n ↦ by
    rw [comp_app, comp_app]
    exact (congrArg _ (isoMk_hom_app _ _ n)).trans
      ((hnat φ n).trans (congrArg (· ≫ _) (isoMk_hom_app _ _ n).symm))

private lemma natIsoMk_hom_app_app {C : Type*} [Category C] {𝔛 : AdicThickeningSystem.{u}}
    {F G : C ⥤ CoherentFormalModule 𝔛} (e : ∀ X n, (F.obj X).obj n ≅ (G.obj X).obj n)
    (htrans hnat) (X : C) (n : ℕ) : ((natIsoMk e htrans hnat).hom.app X).app n = (e X n).hom := by
  rw [natIsoMk]; exact isoMk_hom_app (e X) (htrans X) n

private lemma natIsoMk_inv_app_app {C : Type*} [Category C] {𝔛 : AdicThickeningSystem.{u}}
    {F G : C ⥤ CoherentFormalModule 𝔛} (e : ∀ X n, (F.obj X).obj n ≅ (G.obj X).obj n)
    (htrans hnat) (X : C) (n : ℕ) : ((natIsoMk e htrans hnat).inv.app X).app n = (e X n).inv := by
  rw [natIsoMk]; exact isoMk_inv_app (e X) (htrans X) n

/-! ### Part 1: Level evaluation functors and multi-step reduction isomorphisms -/

section EvalAndReduction
variable {𝔛 : AdicThickeningSystem.{u}}

/-- Evaluation at level `n` from coherent formal modules to finitely presented `𝒪_{X n}`-modules. -/
@[expose] noncomputable def evalFunctor (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    CoherentFormalModule 𝔛 ⥤ FinitelyPresentedSheaf (𝔛.X n) where
  obj M := ⟨M.obj n, M.isFinitePresentation n⟩
  map f := ObjectProperty.homMk (f.app n)

/-- Explicit formula for `evalFunctor`. -/
theorem evalFunctor_def (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) : evalFunctor 𝔛 n =
    { obj := fun M ↦ ⟨M.obj n, M.isFinitePresentation n⟩
      map := fun f ↦ ObjectProperty.homMk (f.app n) } := rfl

@[simp, grind =] theorem evalFunctor_obj_obj (M : CoherentFormalModule 𝔛) (n : ℕ) :
    ((evalFunctor 𝔛 n).obj M).obj = M.obj n := rfl

@[simp, grind =] theorem evalFunctor_map_hom {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) (n : ℕ) :
    ((evalFunctor 𝔛 n).map f).hom = f.app n := rfl

/-- Evaluation at level `n` into finitely presented modules is additive. -/
instance instAdditiveEvalFunctor (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (evalFunctor 𝔛 n).Additive := ⟨rfl⟩

/-- Evaluation at level `n` from coherent formal modules on `𝔛` to all `𝒪_{X n}`-modules. -/
@[expose] noncomputable def evalModulesFunctor (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    CoherentFormalModule 𝔛 ⥤ (𝔛.X n).Modules where
  obj M := M.obj n
  map f := f.app n

/-- Explicit formula for `evalModulesFunctor`. -/
theorem evalModulesFunctor_def (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    evalModulesFunctor 𝔛 n = { obj := fun M ↦ M.obj n, map := fun f ↦ f.app n } := rfl

@[simp, grind =] theorem evalModulesFunctor_obj (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (evalModulesFunctor 𝔛 n).obj M = M.obj n := rfl

@[simp, grind =] theorem evalModulesFunctor_map {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) (n : ℕ) :
    (evalModulesFunctor 𝔛 n).map f = f.app n := rfl

@[simp, grind =] theorem evalFunctor_comp_inclusion (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    evalFunctor 𝔛 n ⋙
        ObjectProperty.ι (SheafOfModules.isFinitePresentation (𝔛.X n).ringCatSheaf) =
      evalModulesFunctor 𝔛 n := rfl

/-- Evaluation at level `n` into module sheaves is additive. -/
instance instAdditiveEvalModulesFunctor (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (evalModulesFunctor 𝔛 n).Additive := ⟨rfl⟩

private lemma pullbackCongr_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (E : Y.Modules) :
    (pbCongr h).hom.app E = eqToHom (by rw [h]) := by cases h; rfl

private lemma self_succ_aux {X Y : Scheme.{u}} {t1 : X ⟶ X} {ι t2 : X ⟶ Y}
    (h1 : t1 = 𝟙 X) (h2 : t2 = t1 ≫ ι) (h3 : t2 = ι) {E : Y.Modules} {F : X.Modules}
    (τ : ι^*.obj E ≅ F) :
    (pbCongr h2).app E ≪≫ ((pbComp t1 ι).app E).symm ≪≫ t1^*.mapIso τ ≪≫
        (pbCongr h1).app F ≪≫ (pbId X).app F = (pbCongr h3).app E ≪≫ τ := by
  cases h1; cases h3; apply Iso.ext
  have hnat := (pbId X).hom.naturality τ.hom; dsimp only [Functor.id_map] at hnat
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  rw [pullbackCongr_hom_app, pullbackCongr_hom_app, pullbackCongr_hom_app, eqToHom_refl,
    eqToHom_refl, Category.id_comp ((pbId X).hom.app F), Category.id_comp τ.hom, hnat,
    Scheme.Modules.pseudofunctor_right_unitality_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

private lemma nat_refl_aux {X : Scheme.{u}} {t : X ⟶ X} (ht : t = 𝟙 X) {E F : X.Modules}
    (g : E ⟶ F) :
    t^*.map g ≫ ((pbCongr ht).app F ≪≫ (pbId X).app F).hom =
      ((pbCongr ht).app E ≪≫ (pbId X).app E).hom ≫ g := by
  cases ht
  simp only [Iso.trans_hom, Iso.app_hom, pullbackCongr_hom_app, eqToHom_refl, Category.id_comp]
  exact (pbId X).hom.naturality g

private lemma nat_step_aux {X Y Z : Scheme.{u}} {t : X ⟶ Y} {ι : Y ⟶ Z} {ts : X ⟶ Z}
    (hts : ts = t ≫ ι) {E1 F1 : Z.Modules} {E2 F2 : Y.Modules} {E0 F0 : X.Modules}
    {g1 : E1 ⟶ F1} {g2 : E2 ⟶ F2} {g0 : E0 ⟶ F0}
    {τE : ι^*.obj E1 ≅ E2} {τF : ι^*.obj F1 ≅ F2} {σE : t^*.obj E2 ≅ E0} {σF : t^*.obj F2 ≅ F0}
    (hτ : ι^*.map g1 ≫ τF.hom = τE.hom ≫ g2) (hσ : t^*.map g2 ≫ σF.hom = σE.hom ≫ g0) :
    ts^*.map g1 ≫ ((pbCongr hts).app F1 ≪≫ ((pbComp t ι).app F1).symm ≪≫
        t^*.mapIso τF ≪≫ σF).hom = ((pbCongr hts).app E1 ≪≫
      ((pbComp t ι).app E1).symm ≪≫ t^*.mapIso τE ≪≫ σE).hom ≫ g0 := by
  cases hts
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    pullbackCongr_hom_app, eqToHom_refl, Category.id_comp, Category.assoc]
  rw [NatTrans.naturality_assoc]; dsimp only [Functor.comp_map]
  rw [← Functor.map_comp_assoc, hτ, Functor.map_comp_assoc, hσ]

private lemma comp_base_aux {X Y : Scheme.{u}} {t1 : X ⟶ Y} {tm : Y ⟶ Y} (hr : tm = 𝟙 Y)
    (hc : t1 ≫ tm = t1) {E : Y.Modules} {F : X.Modules} (σ : t1^*.obj E ≅ F) :
    (pbComp t1 tm).inv.app E ≫ t1^*.map ((pbCongr hr).app E ≪≫
      (pbId Y).app E).hom ≫ σ.hom = (pbCongr hc).hom.app E ≫ σ.hom := by
  cases hr
  simp only [Iso.trans_hom, Iso.app_hom, pullbackCongr_hom_app, eqToHom_refl, Category.id_comp,
    Scheme.Modules.pseudofunctor_left_unitality_app_assoc]

private lemma comp_step_aux {W X Y Z : Scheme.{u}} {t1 : W ⟶ X} {t2 : X ⟶ Y} {ι : Y ⟶ Z}
    {t2s : X ⟶ Z} {t12 : W ⟶ Y} {t12s : W ⟶ Z} (hs2 : t2s = t2 ≫ ι) (hc_s : t1 ≫ t2s = t12s)
    (hs12 : t12s = t12 ≫ ι) (hc12 : t1 ≫ t2 = t12)
    {EZ : Z.Modules} {EY : Y.Modules} {EX : X.Modules} {EW : W.Modules}
    (τ : ι^*.obj EZ ≅ EY) (σ2 : t2^*.obj EY ≅ EX) (σ1 : t1^*.obj EX ≅ EW) (σ12 : t12^*.obj EY ≅ EW)
    (ih : (pbComp t1 t2).inv.app EY ≫ t1^*.map σ2.hom ≫ σ1.hom =
      (pbCongr hc12).hom.app EY ≫ σ12.hom) :
    (pbComp t1 t2s).inv.app EZ ≫ t1^*.map ((pbCongr hs2).app EZ ≪≫
        ((pbComp t2 ι).app EZ).symm ≪≫ t2^*.mapIso τ ≪≫ σ2).hom ≫ σ1.hom =
      (pbCongr hc_s).hom.app EZ ≫ ((pbCongr hs12).app EZ ≪≫
        ((pbComp t12 ι).app EZ).symm ≪≫ t12^*.mapIso τ ≪≫ σ12).hom := by
  cases hs2; cases hs12; cases hc12
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    pullbackCongr_hom_app, eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc] at ih ⊢
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]; congr 2
  have hnat := ((pbComp t1 t2).inv.naturality τ.hom).symm
  dsimp only [Functor.comp_map] at hnat; rw [reassoc_of% hnat, ih]

/-- Multi-step reduction isomorphism `(𝔛.transition h)^* (M.obj n) ≅ M.obj m` for `h : m ≤ n`,
defined inductively along the tower of transitions. -/
noncomputable def transitionIsoOfLE (M : CoherentFormalModule 𝔛) :
    ∀ {m n : ℕ} (h : m ≤ n), (𝔛.transition h)^*.obj (M.obj n) ≅ M.obj m
  | m, 0, h => by
    obtain rfl : m = 0 := by omega
    exact (pbCongr (𝔛.transition_refl 0)).app (M.obj 0) ≪≫ (pbId (𝔛.X 0)).app (M.obj 0)
  | m, n + 1, h =>
    if h' : m ≤ n then
      (pbCongr (𝔛.transition_succ_of_le h')).app (M.obj (n + 1)) ≪≫
        ((pbComp (𝔛.transition h') (𝔛.ι n)).app (M.obj (n + 1))).symm ≪≫
        (𝔛.transition h')^*.mapIso (M.transitionIso n) ≪≫ transitionIsoOfLE M h'
    else by
      obtain rfl : m = n + 1 := by omega
      exact (pbCongr (𝔛.transition_refl (n + 1))).app (M.obj (n + 1)) ≪≫
        (pbId (𝔛.X (n + 1))).app (M.obj (n + 1))

/-- At `m = n`, `transitionIsoOfLE` is the canonical identity-pullback isomorphism along
`𝔛.transition (le_refl m) = 𝟙 (𝔛.X m)`. -/
@[simp, grind =] theorem transitionIsoOfLE_refl (M : CoherentFormalModule 𝔛) (m : ℕ) :
    M.transitionIsoOfLE (le_refl m) =
      (pbCongr (𝔛.transition_refl m)).app (M.obj m) ≪≫ (pbId (𝔛.X m)).app (M.obj m) := by
  cases m with
  | zero => rfl
  | succ m =>
    have hm : ¬ m + 1 ≤ m := by omega
    rw [transitionIsoOfLE, dite_eq_right_iff.mpr fun h ↦ (hm h).elim]

/-- Stepwise recursion formula for `transitionIsoOfLE` along `Nat.le_succ_of_le h`. -/
theorem transitionIsoOfLE_succ_of_le (M : CoherentFormalModule 𝔛) {m n : ℕ} (h : m ≤ n) :
    M.transitionIsoOfLE (Nat.le_succ_of_le h) =
      (pbCongr (𝔛.transition_succ_of_le h)).app (M.obj (n + 1)) ≪≫
        ((pbComp (𝔛.transition h) (𝔛.ι n)).app (M.obj (n + 1))).symm ≪≫
        (𝔛.transition h)^*.mapIso (M.transitionIso n) ≪≫ M.transitionIsoOfLE h := by
  rw [transitionIsoOfLE, dite_eq_left_of_eq_true (eq_true h)]

/-- Single-step specialization of `transitionIsoOfLE` for `n ≤ n + 1`, recovering
`M.transitionIso n` along `𝔛.transition (Nat.le_succ n) = 𝔛.ι n`. -/
@[simp, grind =] theorem transitionIsoOfLE_self_succ (M : CoherentFormalModule 𝔛) (n : ℕ) :
    M.transitionIsoOfLE (Nat.le_succ n) =
      (pbCongr (𝔛.transition_self_succ n)).app (M.obj (n + 1)) ≪≫ M.transitionIso n := by
  rw [transitionIsoOfLE_succ_of_le M (le_refl n), transitionIsoOfLE_refl]
  exact self_succ_aux (𝔛.transition_refl n) (𝔛.transition_succ_of_le (le_refl n))
    (𝔛.transition_self_succ n) (M.transitionIso n)

/-- Morphisms of coherent formal modules commute with all multi-step reduction isomorphisms. -/
@[reassoc (attr := simp)]
theorem Hom.transitionIsoOfLE_naturality {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) :
    ∀ {m n : ℕ} (h : m ≤ n),
      (𝔛.transition h)^*.map (f.app n) ≫ (N.transitionIsoOfLE h).hom =
        (M.transitionIsoOfLE h).hom ≫ f.app m
  | 0, 0, _ => nat_refl_aux (𝔛.transition_refl 0) (f.app 0)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m, n + 1, h => by
    by_cases h' : m ≤ n
    · rw [congrArg Iso.hom (transitionIsoOfLE_succ_of_le M h'),
          congrArg Iso.hom (transitionIsoOfLE_succ_of_le N h')]
      exact nat_step_aux (𝔛.transition_succ_of_le h') (f.naturality n)
        (Hom.transitionIsoOfLE_naturality f h')
    · obtain rfl : m = n + 1 := by omega
      rw [congrArg Iso.hom (transitionIsoOfLE_refl M (n + 1)),
          congrArg Iso.hom (transitionIsoOfLE_refl N (n + 1))]
      exact nat_refl_aux (𝔛.transition_refl (n + 1)) (f.app (n + 1))

/-- Cocycle identity for multi-step reduction isomorphisms across `k ≤ m ≤ n`. -/
@[reassoc]
theorem transitionIsoOfLE_comp (M : CoherentFormalModule 𝔛) :
    ∀ {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n),
      (pbComp (𝔛.transition h₁) (𝔛.transition h₂)).inv.app (M.obj n) ≫
          (𝔛.transition h₁)^*.map (M.transitionIsoOfLE h₂).hom ≫ (M.transitionIsoOfLE h₁).hom =
        (pbCongr (𝔛.transition_comp h₁ h₂)).hom.app (M.obj n) ≫
          (M.transitionIsoOfLE (h₁.trans h₂)).hom
  | k, 0, 0, h₁, _ =>
    comp_base_aux (𝔛.transition_refl 0) (𝔛.transition_comp h₁ (le_refl 0)) (M.transitionIsoOfLE h₁)
  | _, _ + 1, 0, _, h₂ => absurd h₂ (Nat.not_succ_le_zero _)
  | k, m, n + 1, h₁, h₂ => by
    by_cases h₂' : m ≤ n
    · rw [congrArg Iso.hom (transitionIsoOfLE_succ_of_le M h₂'),
          congrArg Iso.hom (transitionIsoOfLE_succ_of_le M (h₁.trans h₂'))]
      exact comp_step_aux (𝔛.transition_succ_of_le h₂')
        (𝔛.transition_comp h₁ (Nat.le_succ_of_le h₂')) (𝔛.transition_succ_of_le (h₁.trans h₂'))
        (𝔛.transition_comp h₁ h₂') (M.transitionIso n) (M.transitionIsoOfLE h₂')
        (M.transitionIsoOfLE h₁) (M.transitionIsoOfLE (h₁.trans h₂'))
        (transitionIsoOfLE_comp M h₁ h₂')
    · obtain rfl : m = n + 1 := by omega
      rw [congrArg Iso.hom (transitionIsoOfLE_refl M (n + 1))]
      exact comp_base_aux (𝔛.transition_refl (n + 1)) (𝔛.transition_comp h₁ (le_refl (n + 1)))
        (M.transitionIsoOfLE h₁)

/-- The canonical reduction isomorphism `(𝔛.levelMap n)^* (M.obj n) ≅ M.obj 0` to level `0`. -/
noncomputable def levelMapIso (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.levelMap n)^*.obj (M.obj n) ≅ M.obj 0 :=
  (pbCongr (𝔛.levelMap_eq_transition n)).app (M.obj n) ≪≫ M.transitionIsoOfLE (Nat.zero_le n)

/-- Explicit formula for `levelMapIso`. -/
theorem levelMapIso_def (M : CoherentFormalModule 𝔛) (n : ℕ) : M.levelMapIso n =
    (pbCongr (𝔛.levelMap_eq_transition n)).app (M.obj n) ≪≫
      M.transitionIsoOfLE (Nat.zero_le n) := by rw [levelMapIso]

/-- Morphisms of coherent formal modules commute with `levelMapIso` at every level `n`. -/
@[reassoc (attr := simp)]
theorem Hom.levelMapIso_naturality {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) (n : ℕ) :
    (𝔛.levelMap n)^*.map (f.app n) ≫ (N.levelMapIso n).hom = (M.levelMapIso n).hom ≫ f.app 0 := by
  rw [levelMapIso_def, levelMapIso_def]; simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [NatTrans.naturality_assoc, f.transitionIsoOfLE_naturality]

end EvalAndReduction

/-! ### Part 2: Zero object, binary biproducts, additive structure, and finite colimits -/

section FiniteColimits
variable {𝔛 : AdicThickeningSystem.{u}}

/-- On any scheme `X`, the zero `𝒪_X`-module is finitely presented. -/
theorem isFinitePresentation_zero (X : Scheme.{u}) : (0 : X.Modules).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    (IsZero.iso (isZero_zero X.Modules)
      (TauCeti.SheafOfModules.isZero_free (ULift.{u} Empty))).symm inferInstance

/-- The zero coherent formal module on `𝔛`, whose `n`-th level is `0 : (𝔛.X n).Modules`. -/
@[expose] noncomputable def zeroObj (𝔛 : AdicThickeningSystem.{u}) : CoherentFormalModule 𝔛 where
  obj _ := 0
  isFinitePresentation n := isFinitePresentation_zero (𝔛.X n)
  transitionIso n := (𝔛.ι n)^*.mapZeroObject

/-- Explicit structural unfolding of `zeroObj`. -/
theorem zeroObj_def (𝔛 : AdicThickeningSystem.{u}) : zeroObj 𝔛 =
    ⟨fun _ ↦ 0, fun n ↦ isFinitePresentation_zero (𝔛.X n),
      fun n ↦ (𝔛.ι n)^*.mapZeroObject⟩ := rfl

@[simp, grind =] theorem zeroObj_obj (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (zeroObj 𝔛).obj n = 0 := rfl

@[simp, grind =] theorem zeroObj_transitionIso (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (zeroObj 𝔛).transitionIso n = (𝔛.ι n)^*.mapZeroObject := rfl

/-- `zeroObj 𝔛` is a zero object in `CoherentFormalModule 𝔛`. -/
theorem isZero_zeroObj (𝔛 : AdicThickeningSystem.{u}) : IsZero (zeroObj 𝔛) :=
  (isZero_iff_forall_isZero_obj (zeroObj 𝔛)).mpr fun n ↦ isZero_zero (𝔛.X n).Modules

/-- `CoherentFormalModule 𝔛` possesses a zero object computed levelwise. -/
noncomputable instance instHasZeroObject (𝔛 : AdicThickeningSystem.{u}) :
    HasZeroObject (CoherentFormalModule 𝔛) := ⟨zeroObj 𝔛, isZero_zeroObj 𝔛⟩

/-- The reduction isomorphism for the levelwise direct sum `M.obj n ⊞ N.obj n`. -/
noncomputable def biprodTransitionIso (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.obj (M.obj (n + 1) ⊞ N.obj (n + 1)) ≅ M.obj n ⊞ N.obj n :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (𝔛.ι n)^*
  (𝔛.ι n)^*.mapBiprod (M.obj (n + 1)) (N.obj (n + 1)) ≪≫
    biprod.mapIso (M.transitionIso n) (N.transitionIso n)

/-- Explicit formula for `biprodTransitionIso`. -/
theorem biprodTransitionIso_def (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    biprodTransitionIso M N n =
      (let _ := preservesBinaryBiproducts_of_preservesBiproducts (𝔛.ι n)^*
      (𝔛.ι n)^*.mapBiprod (M.obj (n + 1)) (N.obj (n + 1)) ≪≫
        biprod.mapIso (M.transitionIso n) (N.transitionIso n)) := by rw [biprodTransitionIso]

@[reassoc (attr := simp)]
theorem biprodTransitionIso_hom_fst (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodTransitionIso M N n).hom ≫ biprod.fst =
      (𝔛.ι n)^*.map biprod.fst ≫ (M.transitionIso n).hom := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (𝔛.ι n)^*
  rw [biprodTransitionIso, Iso.trans_hom, Functor.mapBiprod_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_fst, biprod.lift_fst_assoc]

@[reassoc (attr := simp)]
theorem biprodTransitionIso_hom_snd (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodTransitionIso M N n).hom ≫ biprod.snd =
      (𝔛.ι n)^*.map biprod.snd ≫ (N.transitionIso n).hom := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (𝔛.ι n)^*
  rw [biprodTransitionIso, Iso.trans_hom, Functor.mapBiprod_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_snd, biprod.lift_snd_assoc]

@[reassoc (attr := simp)]
theorem map_inl_biprodTransitionIso_hom (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map biprod.inl ≫ (biprodTransitionIso M N n).hom =
      (M.transitionIso n).hom ≫ biprod.inl := by
  apply biprod.hom_ext <;>
    simp [← Functor.map_comp_assoc, biprodTransitionIso_hom_fst, biprodTransitionIso_hom_snd]

@[reassoc (attr := simp)]
theorem map_inr_biprodTransitionIso_hom (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map biprod.inr ≫ (biprodTransitionIso M N n).hom =
      (N.transitionIso n).hom ≫ biprod.inr := by
  apply biprod.hom_ext <;>
    simp [← Functor.map_comp_assoc, biprodTransitionIso_hom_fst, biprodTransitionIso_hom_snd]

/-- The levelwise binary direct sum of two coherent formal modules on `𝔛`. -/
@[expose] noncomputable def biprodObj (M N : CoherentFormalModule 𝔛) : CoherentFormalModule 𝔛 where
  obj n := M.obj n ⊞ N.obj n
  isFinitePresentation n := Scheme.Modules.isFinitePresentation_biprod (M.obj n) (N.obj n)
  transitionIso := biprodTransitionIso M N

/-- Explicit structural unfolding of `biprodObj`. -/
theorem biprodObj_def (M N : CoherentFormalModule 𝔛) : biprodObj M N =
    ⟨fun n ↦ M.obj n ⊞ N.obj n,
      fun n ↦ Scheme.Modules.isFinitePresentation_biprod (M.obj n) (N.obj n),
      biprodTransitionIso M N⟩ := rfl

@[simp, grind =] theorem biprodObj_obj (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodObj M N).obj n = (M.obj n ⊞ N.obj n) := rfl

@[simp, grind =] theorem biprodObj_transitionIso (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodObj M N).transitionIso n = biprodTransitionIso M N n := rfl

/-- The levelwise binary bicone exhibiting `biprodObj M N` as a binary biproduct of `M` and `N`. -/
@[expose] noncomputable def biprodBicone (M N : CoherentFormalModule 𝔛) : BinaryBicone M N where
  pt := biprodObj M N
  fst := ⟨fun _ ↦ biprod.fst, fun n ↦ (biprodTransitionIso_hom_fst M N n).symm⟩
  snd := ⟨fun _ ↦ biprod.snd, fun n ↦ (biprodTransitionIso_hom_snd M N n).symm⟩
  inl := ⟨fun _ ↦ biprod.inl, fun n ↦ map_inl_biprodTransitionIso_hom M N n⟩
  inr := ⟨fun _ ↦ biprod.inr, fun n ↦ map_inr_biprodTransitionIso_hom M N n⟩
  inl_fst := hom_ext fun _ ↦ biprod.inl_fst
  inl_snd := hom_ext fun _ ↦ biprod.inl_snd
  inr_fst := hom_ext fun _ ↦ biprod.inr_fst
  inr_snd := hom_ext fun _ ↦ biprod.inr_snd

/-- Explicit structural unfolding of `biprodBicone`. -/
theorem biprodBicone_def (M N : CoherentFormalModule 𝔛) : biprodBicone M N =
    ⟨biprodObj M N, ⟨fun _ ↦ biprod.fst, fun n ↦ (biprodTransitionIso_hom_fst M N n).symm⟩,
      ⟨fun _ ↦ biprod.snd, fun n ↦ (biprodTransitionIso_hom_snd M N n).symm⟩,
      ⟨fun _ ↦ biprod.inl, fun n ↦ map_inl_biprodTransitionIso_hom M N n⟩,
      ⟨fun _ ↦ biprod.inr, fun n ↦ map_inr_biprodTransitionIso_hom M N n⟩,
      hom_ext fun _ ↦ biprod.inl_fst, hom_ext fun _ ↦ biprod.inl_snd,
      hom_ext fun _ ↦ biprod.inr_fst, hom_ext fun _ ↦ biprod.inr_snd⟩ := rfl

@[simp, grind =] theorem biprodBicone_pt (M N : CoherentFormalModule 𝔛) :
    (biprodBicone M N).pt = biprodObj M N := rfl

@[simp, grind =] theorem biprodBicone_fst_app (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodBicone M N).fst.app n = biprod.fst := rfl

@[simp, grind =] theorem biprodBicone_snd_app (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodBicone M N).snd.app n = biprod.snd := rfl

@[simp, grind =] theorem biprodBicone_inl_app (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodBicone M N).inl.app n = biprod.inl := rfl

@[simp, grind =] theorem biprodBicone_inr_app (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (biprodBicone M N).inr.app n = biprod.inr := rfl

/-- `biprodBicone M N` is a bilimit bicone in `CoherentFormalModule 𝔛`. -/
noncomputable def biprodIsBilimit (M N : CoherentFormalModule 𝔛) : (biprodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal (biprodBicone M N) (hom_ext fun _ ↦ biprod.total)

/-- Explicit formula for `biprodIsBilimit`. -/
theorem biprodIsBilimit_def (M N : CoherentFormalModule 𝔛) : biprodIsBilimit M N =
    isBinaryBilimitOfTotal (biprodBicone M N) (hom_ext fun _ ↦ biprod.total) := by
  rw [biprodIsBilimit]

/-- `CoherentFormalModule 𝔛` has binary biproducts computed levelwise. -/
instance instHasBinaryBiproducts (𝔛 : AdicThickeningSystem.{u}) :
    HasBinaryBiproducts (CoherentFormalModule 𝔛) :=
  HasBinaryBiproducts.mk fun {M N} ↦ ⟨⟨biprodBicone M N, biprodIsBilimit M N⟩⟩

/-- `CoherentFormalModule 𝔛` has all finite biproducts and is therefore an additive category. -/
instance instHasFiniteBiproducts (𝔛 : AdicThickeningSystem.{u}) :
    HasFiniteBiproducts (CoherentFormalModule 𝔛) :=
  have : HasFiniteCoproducts (CoherentFormalModule 𝔛) :=
    hasFiniteCoproducts_of_has_binary_and_initial
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-- `CoherentFormalModule 𝔛` has all finite colimits, constructed from finite biproducts and
levelwise cokernels. -/
instance instHasFiniteColimits (𝔛 : AdicThickeningSystem.{u}) :
    HasFiniteColimits (CoherentFormalModule 𝔛) :=
  have : HasCoequalizers (CoherentFormalModule 𝔛) := Preadditive.hasCoequalizers_of_hasCokernels
  hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-- Evaluating coherent formal modules at level `n` preserves all finite colimits. -/
instance instPreservesFiniteColimitsEvalModulesFunctor (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    PreservesFiniteColimits (evalModulesFunctor 𝔛 n) := by
  have {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) :
      PreservesColimit (parallelPair f 0) (evalModulesFunctor 𝔛 n) :=
    preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit f)
      (((cokernelCocone f).isColimitMapCoconeEquiv (evalModulesFunctor 𝔛 n)).symm
        (IsColimit.ofIsoColimit (cokernelIsCokernel (f.app n))
          (Cofork.ext (Iso.refl _) (Category.comp_id _))))
  have : HasCoequalizers (CoherentFormalModule 𝔛) := Preadditive.hasCoequalizers_of_hasCokernels
  exact Functor.preservesFiniteColimits_of_preservesCokernels (evalModulesFunctor 𝔛 n)

/-- Evaluating coherent formal modules at level `n` preserves binary biproducts. -/
instance instPreservesBinaryBiproductsEvalModulesFunctor (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    PreservesBinaryBiproducts (evalModulesFunctor 𝔛 n) :=
  preservesBinaryBiproducts_of_preservesBinaryCoproducts (evalModulesFunctor 𝔛 n)

end FiniteColimits

/-! ### Part 3: Contravariant pullback pseudofunctor and constant-system equivalence -/

section Pullback
variable {𝔛 𝔜 𝔚 : AdicThickeningSystem.{u}}

/-- The reduction isomorphism for the pulled-back coherent formal module along `f : 𝔛 ⟶ 𝔜`. -/
@[expose] noncomputable def pullbackTransitionIso (f : 𝔛 ⟶ 𝔜) (M : CoherentFormalModule 𝔜) (n : ℕ) :
    (𝔛.ι n)^*.obj ((f.app (n + 1))^*.obj (M.obj (n + 1))) ≅ (f.app n)^*.obj (M.obj n) :=
  (pbComp (𝔛.ι n) (f.app (n + 1))).app (M.obj (n + 1)) ≪≫
    (pbCongr (f.naturality n)).app (M.obj (n + 1)) ≪≫
    ((pbComp (f.app n) (𝔜.ι n)).app (M.obj (n + 1))).symm ≪≫
    (f.app n)^*.mapIso (M.transitionIso n)

/-- Explicit formula for `pullbackTransitionIso`. -/
theorem pullbackTransitionIso_def (f : 𝔛 ⟶ 𝔜) (M : CoherentFormalModule 𝔜) (n : ℕ) :
    pullbackTransitionIso f M n =
      ((pbComp (𝔛.ι n) (f.app (n + 1))).app (M.obj (n + 1)) ≪≫
        (pbCongr (f.naturality n)).app (M.obj (n + 1)) ≪≫
        ((pbComp (f.app n) (𝔜.ι n)).app (M.obj (n + 1))).symm ≪≫
        (f.app n)^*.mapIso (M.transitionIso n)) := rfl

/-- Naturality of `pullbackTransitionIso` for morphisms of coherent formal modules. -/
theorem pullback_map_naturality (f : 𝔛 ⟶ 𝔜) {M N : CoherentFormalModule 𝔜} (φ : M ⟶ N) (n : ℕ) :
    (𝔛.ι n)^*.map ((f.app (n + 1))^*.map (φ.app (n + 1))) ≫ (pullbackTransitionIso f N n).hom =
      (pullbackTransitionIso f M n).hom ≫ (f.app n)^*.map (φ.app n) := by
  simp only [pullbackTransitionIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc]
  rw [← Functor.comp_map (f.app (n + 1))^* (𝔛.ι n)^* (φ.app (n + 1)), NatTrans.naturality_assoc,
    NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  dsimp only [Functor.comp_map]; rw [← Functor.map_comp, φ.naturality, Functor.map_comp]

private lemma obj_eq_of_transitionIso_eq
    (o : ∀ n, (𝔛.X n).Modules) (p₁ p₂ : ∀ n, (o n).IsFinitePresentation)
    (t₁ t₂ : ∀ n, (𝔛.ι n)^*.obj (o (n + 1)) ≅ o n) (ht : t₁ = t₂) :
    (⟨o, p₁, t₁⟩ : CoherentFormalModule 𝔛) = ⟨o, p₂, t₂⟩ := by
  subst ht; rfl

private lemma eqToHom_comp_hom_comp_eqToHom_app
    {M₁ M₂ N₁ N₂ : CoherentFormalModule 𝔛} (h₁ : M₁ = M₂) (h₂ : N₂ = N₁) (f : M₂ ⟶ N₂)
    (n : ℕ) (hobj₁ : M₁.obj n = M₂.obj n) (hobj₂ : N₂.obj n = N₁.obj n) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂).app n =
      eqToHom hobj₁ ≫ f.app n ≫ eqToHom hobj₂ := by
  subst h₁; subst h₂; rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

/-- Comparison of `((pullback f).obj M).transitionIso n` with `pullbackTransitionIso f M n`. -/
theorem pullback_obj_transitionIso (f : 𝔛 ⟶ 𝔜) (M : CoherentFormalModule 𝔜) (n : ℕ) :
    ((pullback f).obj M).transitionIso n = pullbackTransitionIso f M n := by
  apply Iso.ext
  rw [pullback_obj_transitionIso_hom]
  simp only [pullbackTransitionIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom]
  rfl

/-- Explicit structural unfolding of `CoherentFormalModule.pullback`. -/
theorem pullback_def (f : 𝔛 ⟶ 𝔜) : pullback f =
    ⟨fun M ↦ ⟨fun n ↦ (f.app n)^*.obj (M.obj n),
        fun n ↦ Scheme.Modules.isFinitePresentation_pullback (f.app n) (M.obj n),
        pullbackTransitionIso f M⟩,
      fun φ ↦ ⟨fun n ↦ (f.app n)^*.map (φ.app n), pullback_map_naturality f φ⟩,
      fun M ↦ hom_ext fun n ↦ (f.app n)^*.map_id (M.obj n),
      fun _ _ ↦ hom_ext fun n ↦ (f.app n)^*.map_comp _ _⟩ := by
  have hobj (M : CoherentFormalModule 𝔜) : (pullback f).obj M =
      ⟨fun n ↦ (f.app n)^*.obj (M.obj n),
        fun n ↦ Scheme.Modules.isFinitePresentation_pullback (f.app n) (M.obj n),
        pullbackTransitionIso f M⟩ :=
    obj_eq_of_transitionIso_eq (fun n ↦ (f.app n)^*.obj (M.obj n)) _ _
      ((pullback f).obj M).transitionIso (pullbackTransitionIso f M)
      (funext (pullback_obj_transitionIso f M))
  refine CategoryTheory.Functor.ext hobj (fun {M N} φ ↦ hom_ext fun n ↦ ?_)
  refine Eq.trans ?_
    (eqToHom_comp_hom_comp_eqToHom_app (hobj M) (hobj N).symm _ n rfl rfl).symm
  change ((pullback f).map φ).app n =
    𝟙 ((f.app n)^*.obj (M.obj n)) ≫ (f.app n)^*.map (φ.app n) ≫ 𝟙 ((f.app n)^*.obj (N.obj n))
  rw [pullback_map_app, Category.id_comp, Category.comp_id]

/-- Pullback of coherent formal modules along any morphism `f : 𝔛 ⟶ 𝔜` is additive. -/
theorem instAdditivePullback (f : 𝔛 ⟶ 𝔜) : (pullback f).Additive :=
  pullback_additive f

private lemma pullback_preservesCokernel_transition (f : 𝔛 ⟶ 𝔜) {M N : CoherentFormalModule 𝔜}
    (φ : M ⟶ N) (n : ℕ) :
    (𝔛.ι n)^*.map (PreservesCokernel.iso (f.app (n + 1))^* (φ.app (n + 1))).hom ≫
      (((cokernelCocone ((pullback f).map φ)).pt).transitionIso n).hom =
      (((pullback f).obj (cokernelCocone φ).pt).transitionIso n).hom ≫
        (PreservesCokernel.iso (f.app n)^* (φ.app n)).hom := by
  refine (cancel_epi ((𝔛.ι n)^*.map ((f.app (n + 1))^*.map (cokernel.π (φ.app (n + 1)))))).mp ?_
  have hπ := ((𝔛.ι n)^*.map_comp _ _).symm.trans (congrArg (𝔛.ι n)^*.map
    (PreservesCokernel.π_iso_hom (f.app (n + 1))^* (φ.app (n + 1))))
  have h2 := ((pullback f).map (Cofork.π (cokernelCocone φ))).naturality_assoc n
    (PreservesCokernel.iso (f.app n)^* (φ.app n)).hom
  simp only [pullback_map_app, cokernelCocone_π_app] at h2
  have h2' := h2.trans (congrArg ((pullbackTransitionIso f N n).hom ≫ ·)
    (PreservesCokernel.π_iso_hom (f.app n)^* (φ.app n)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hπ).trans
    ((map_π_cokernelTransitionIso_hom ((pullback f).map φ) n).trans h2'.symm))

/-- Pullback of coherent formal modules preserves all finite colimits. -/
instance instPreservesFiniteColimitsPullback (f : 𝔛 ⟶ 𝔜) :
    PreservesFiniteColimits (pullback f) := by
  have {M N : CoherentFormalModule 𝔜} (φ : M ⟶ N) :
      PreservesColimit (parallelPair φ 0) (pullback f) := by
    apply preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit φ)
    refine ((cokernelCocone φ).isColimitMapCoconeEquiv (pullback f)).symm ?_
    refine IsColimit.ofIsoColimit (cokernelIsColimit ((pullback f).map φ)) ?_
    let e : ((cokernelCocone φ).map (pullback f)).pt ≅ (cokernelCocone ((pullback f).map φ)).pt :=
      isoMk (fun n ↦ PreservesCokernel.iso (f.app n)^* (φ.app n))
        (pullback_preservesCokernel_transition f φ)
    refine (Cofork.ext e (hom_ext fun n ↦ ?_)).symm
    rw [comp_app]; exact (congrArg _ (isoMk_hom_app _ _ n)).trans
      (PreservesCokernel.π_iso_hom (f.app n)^* (φ.app n))
  have : HasCoequalizers (CoherentFormalModule 𝔜) := Preadditive.hasCoequalizers_of_hasCokernels
  exact Functor.preservesFiniteColimits_of_preservesCokernels (pullback f)

/-- Pullback of coherent formal modules preserves binary biproducts. -/
instance instPreservesBinaryBiproductsPullback (f : 𝔛 ⟶ 𝔜) :
    PreservesBinaryBiproducts (pullback f) :=
  preservesBinaryBiproducts_of_preservesBinaryCoproducts (pullback f)

private lemma pullbackId_transition (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map ((pbId (𝔛.X (n + 1))).hom.app (M.obj (n + 1))) ≫
      (((𝟭 (CoherentFormalModule 𝔛)).obj M).transitionIso n).hom =
      (((pullback (𝟙 𝔛)).obj M).transitionIso n).hom ≫ (pbId (𝔛.X n)).hom.app (M.obj n) := by
  have hid : 𝔛.ι n ≫ 𝟙 (𝔛.X (n + 1)) = 𝟙 (𝔛.X n) ≫ 𝔛.ι n :=
    AdicThickeningSystem.Hom.naturality (𝟙 𝔛) n
  change (𝔛.ι n)^*.map ((pbId (𝔛.X (n + 1))).hom.app (M.obj (n + 1))) ≫
      (M.transitionIso n).hom = ((pbComp (𝔛.ι n) (𝟙 (𝔛.X (n + 1)))).hom.app (M.obj (n + 1)) ≫
      (pbCongr hid).hom.app (M.obj (n + 1)) ≫
      (pbComp (𝟙 (𝔛.X n)) (𝔛.ι n)).inv.app (M.obj (n + 1)) ≫
      (𝟙 (𝔛.X n))^*.map (M.transitionIso n).hom) ≫ (pbId (𝔛.X n)).hom.app (M.obj n)
  simp only [Category.assoc]; rw [(pbId (𝔛.X n)).hom.naturality]; dsimp only [Functor.id_map]
  rw [Scheme.Modules.pseudofunctor_right_unitality_app_assoc,
    ← cancel_epi ((pbComp (𝔛.ι n) (𝟙 (𝔛.X (n + 1)))).inv.app (M.obj (n + 1))),
    Scheme.Modules.pseudofunctor_left_unitality_app_assoc, Iso.inv_hom_id_app_assoc,
    pullbackCongr_hom_app, eqToHom_trans_assoc]

/-- Pseudofunctorial unitality isomorphism `pullback (𝟙 𝔛) ≅ 𝟭 (CoherentFormalModule 𝔛)`. -/
noncomputable def pullbackId (𝔛 : AdicThickeningSystem.{u}) :
    pullback (𝟙 𝔛) ≅ 𝟭 (CoherentFormalModule 𝔛) :=
  natIsoMk (fun M n ↦ (pbId (𝔛.X n)).app (M.obj n))
    pullbackId_transition fun φ n ↦ (pbId (𝔛.X n)).hom.naturality (φ.app n)

/-- Explicit characterization of `pullbackId` via levelwise `Scheme.Modules.pullbackId`. -/
theorem pullbackId_def (𝔛 : AdicThickeningSystem.{u}) (M : CoherentFormalModule 𝔛) (n : ℕ) :
    ((pullbackId 𝔛).hom.app M).app n = (pbId (𝔛.X n)).hom.app (M.obj n) :=
  natIsoMk_hom_app_app _ _ _ M n

@[simp, grind =] theorem pullbackId_hom_app_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    ((pullbackId 𝔛).hom.app M).app n = (pbId (𝔛.X n)).hom.app (M.obj n) := pullbackId_def 𝔛 M n

@[simp, grind =] theorem pullbackId_inv_app_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    ((pullbackId 𝔛).inv.app M).app n = (pbId (𝔛.X n)).inv.app (M.obj n) :=
  natIsoMk_inv_app_app _ _ _ M n

private lemma pullbackComp_square {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : Scheme.{u}}
    (ιX : X₀ ⟶ X₁) (ιY : Y₀ ⟶ Y₁) (ιZ : Z₀ ⟶ Z₁) (f₀ : X₀ ⟶ Y₀) (f₁ : X₁ ⟶ Y₁)
    (g₀ : Y₀ ⟶ Z₀) (g₁ : Y₁ ⟶ Z₁) (hf : ιX ≫ f₁ = f₀ ≫ ιY) (hg : ιY ≫ g₁ = g₀ ≫ ιZ)
    (hfg : ιX ≫ (f₁ ≫ g₁) = (f₀ ≫ g₀) ≫ ιZ) {E : Z₁.Modules} {E₀ : Z₀.Modules}
    (τ : ιZ^*.obj E ≅ E₀) :
    ιX^*.map ((pbComp f₁ g₁).hom.app E) ≫
        ((pbComp ιX (f₁ ≫ g₁)).app E ≪≫ (pbCongr hfg).app E ≪≫
          ((pbComp (f₀ ≫ g₀) ιZ).app E).symm ≪≫ (f₀ ≫ g₀)^*.mapIso τ).hom =
      ((pbComp ιX f₁).app (g₁^*.obj E) ≪≫ (pbCongr hf).app (g₁^*.obj E) ≪≫
          ((pbComp f₀ ιY).app (g₁^*.obj E)).symm ≪≫
          f₀^*.mapIso ((pbComp ιY g₁).app E ≪≫ (pbCongr hg).app E ≪≫
            ((pbComp g₀ ιZ).app E).symm ≪≫ g₀^*.mapIso τ)).hom ≫
        (pbComp f₀ g₀).hom.app E₀ := by
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← Functor.comp_map g₀^* f₀^* τ.hom, (pbComp f₀ g₀).hom.naturality]
  simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]; congr 1
  rw [← cancel_epi ((pbCongr hf.symm).hom.app (g₁^*.obj E))]
  have hsymm : (pbCongr hf.symm).hom.app (g₁^*.obj E) ≫ (pbCongr hf).hom.app _ = 𝟙 _ := by
    rw [pullbackCongr_hom_app, pullbackCongr_hom_app, eqToHom_trans, eqToHom_refl]
  rw [reassoc_of% hsymm,
    Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hf.symm g₁ E,
    ← cancel_mono ((pbComp (f₀ ≫ g₀) ιZ).hom.app E)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    pullbackCongr_hom_app, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  simp only [eqToHom_trans]

/-- Pseudofunctorial composition isomorphism `pullback g ⋙ pullback f ≅ pullback (f ≫ g)`. -/
noncomputable def pullbackComp (f : 𝔛 ⟶ 𝔜) (g : 𝔜 ⟶ 𝔚) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  natIsoMk (fun M n ↦ (pbComp (f.app n) (g.app n)).app (M.obj n))
    (fun M n ↦ pullbackComp_square (𝔛.ι n) (𝔜.ι n) (𝔚.ι n) (f.app n) (f.app (n + 1))
      (g.app n) (g.app (n + 1)) (f.naturality n) (g.naturality n) ((f ≫ g).naturality n)
      (M.transitionIso n))
    fun φ n ↦ (pbComp (f.app n) (g.app n)).hom.naturality (φ.app n)

/-- Explicit characterization of `pullbackComp` via levelwise `Scheme.Modules.pullbackComp`. -/
@[simp, grind =] theorem pullbackComp_hom_app_app (f : 𝔛 ⟶ 𝔜) (g : 𝔜 ⟶ 𝔚)
    (M : CoherentFormalModule 𝔚) (n : ℕ) :
    ((pullbackComp f g).hom.app M).app n = (pbComp (f.app n) (g.app n)).hom.app (M.obj n) :=
  natIsoMk_hom_app_app _ _ _ M n

@[simp, grind =] theorem pullbackComp_inv_app_app (f : 𝔛 ⟶ 𝔜) (g : 𝔜 ⟶ 𝔚)
    (M : CoherentFormalModule 𝔚) (n : ℕ) :
    ((pullbackComp f g).inv.app M).app n = (pbComp (f.app n) (g.app n)).inv.app (M.obj n) :=
  natIsoMk_inv_app_app _ _ _ M n

/-- Congruence isomorphism `pullback f ≅ pullback f'` for equal morphisms `f = f'`. -/
noncomputable def pullbackCongr {f f' : 𝔛 ⟶ 𝔜} (h : f = f') : pullback f ≅ pullback f' :=
  eqToIso (by subst h; rfl)

/-- Explicit formula for `pullbackCongr`. -/
theorem pullbackCongr_def {f f' : 𝔛 ⟶ 𝔜} (h : f = f') :
    pullbackCongr h = eqToIso (by subst h; rfl) := by rw [pullbackCongr]

/-- Categorical equivalence `CoherentFormalModule 𝔜 ≌ CoherentFormalModule 𝔛` induced by an
isomorphism `e : 𝔛 ≅ 𝔜` of adic thickening systems. -/
noncomputable def equivOfIso (e : 𝔛 ≅ 𝔜) : CoherentFormalModule 𝔜 ≌ CoherentFormalModule 𝔛 :=
  CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
    ((pullbackId 𝔜).symm ≪≫ pullbackCongr e.inv_hom_id.symm ≪≫ (pullbackComp e.inv e.hom).symm)
    (pullbackComp e.hom e.inv ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId 𝔛)

/-- Explicit formula for `equivOfIso`. -/
theorem equivOfIso_def (e : 𝔛 ≅ 𝔜) : equivOfIso e =
    CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
      ((pullbackId 𝔜).symm ≪≫ pullbackCongr e.inv_hom_id.symm ≪≫ (pullbackComp e.inv e.hom).symm)
      (pullbackComp e.hom e.inv ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId 𝔛) := by rw [equivOfIso]

@[simp, grind =] theorem equivOfIso_functor (e : 𝔛 ≅ 𝔜) :
    (equivOfIso e).functor = pullback e.hom := by rw [equivOfIso]; rfl

@[simp, grind =] theorem equivOfIso_inverse (e : 𝔛 ≅ 𝔜) :
    (equivOfIso e).inverse = pullback e.inv := by rw [equivOfIso]; rfl

end Pullback

/-! ### Constant systems and equivalence with finitely presented sheaves -/

section ConstantSystem

/-- Embedding of finitely presented `𝒪_S`-modules as constant coherent formal modules on the
constant adic thickening system `AdicThickeningSystem.ofScheme.obj S`. -/
@[expose] noncomputable def ofSchemeFunctor (S : Scheme.{u}) :
    FinitelyPresentedSheaf S ⥤ CoherentFormalModule (AdicThickeningSystem.ofScheme.obj S) where
  obj F := ⟨fun _ ↦ F.obj, fun _ ↦ F.property, fun _ ↦ (pbId S).app F.obj⟩
  map φ := ⟨fun _ ↦ φ.hom, fun _ ↦ (pbId S).hom.naturality φ.hom⟩
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

/-- Explicit structural unfolding of `ofSchemeFunctor`. -/
theorem ofSchemeFunctor_def (S : Scheme.{u}) : ofSchemeFunctor S =
    ⟨fun F ↦ ⟨fun _ ↦ F.obj, fun _ ↦ F.property, fun _ ↦ (pbId S).app F.obj⟩,
      fun φ ↦ ⟨fun _ ↦ φ.hom, fun _ ↦ (pbId S).hom.naturality φ.hom⟩,
      fun _ ↦ hom_ext fun _ ↦ rfl, fun _ _ ↦ hom_ext fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem ofSchemeFunctor_obj_obj {S : Scheme.{u}} (F : FinitelyPresentedSheaf S)
    (n : ℕ) : ((ofSchemeFunctor S).obj F).obj n = F.obj := rfl

@[simp, grind =] theorem ofSchemeFunctor_obj_transitionIso {S : Scheme.{u}}
    (F : FinitelyPresentedSheaf S) (n : ℕ) :
    ((ofSchemeFunctor S).obj F).transitionIso n = (pbId S).app F.obj := rfl

@[simp, grind =] theorem ofSchemeFunctor_map_app {S : Scheme.{u}} {F G : FinitelyPresentedSheaf S}
    (φ : F ⟶ G) (n : ℕ) : ((ofSchemeFunctor S).map φ).app n = φ.hom := rfl

/-- `ofSchemeFunctor S` is additive. -/
instance instAdditiveOfSchemeFunctor (S : Scheme.{u}) : (ofSchemeFunctor S).Additive :=
  ⟨hom_ext fun _ ↦ rfl⟩

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, the constant coherent formal
module on `Spec R` associated to the trivial rank-one invertible sheaf is nonzero. -/
theorem not_isZero_ofSchemeFunctor_trivial (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero ((ofSchemeFunctor (Spec (CommRingCat.of R))).obj
      ((InvertibleSheaf.toFinitelyPresented (Spec (CommRingCat.of R))).obj
        (InvertibleSheaf.trivial (Spec (CommRingCat.of R))))) := by
  intro h; let S := Spec (CommRingCat.of R); let U : S.Modules := _root_.SheafOfModules.unit _
  have h0 : IsZero ((InvertibleSheaf.trivial S).obj : S.Modules) :=
    (isZero_iff_forall_isZero_obj _).mp h 0
  have hunit : IsZero U := by
    rw [InvertibleSheaf.trivial_obj] at h0
    exact h0.of_iso (TauCeti.SheafOfModules.freePUnitIsoUnit S.ringCatSheaf).symm
  have hsmul : Scheme.Modules.globalSectionsSmul U (1 : Γ(S, ⊤)) =
      Scheme.Modules.globalSectionsSmul U (0 : Γ(S, ⊤)) := by
    rw [Scheme.Modules.globalSectionsSmul_one, Scheme.Modules.globalSectionsSmul_zero]
    exact hunit.eq_of_src _ _
  have happ := congrArg (fun f : U ⟶ U ↦
    (Scheme.Modules.Hom.app f (⊤ : S.Opens)) (1 : Γ(S, ⊤))) hsmul
  simp only [Scheme.Modules.globalSectionsSmul_app, map_one, map_zero] at happ
  have h10 : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (1 : R)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (0 : R) := by rw [map_one, map_zero]; exact happ
  exact one_ne_zero ((ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).1 h10)

private noncomputable def ofSchemeLevelZeroIso {S : Scheme.{u}}
    (M : CoherentFormalModule (AdicThickeningSystem.ofScheme.obj S)) :
    ∀ n, (M.obj n : S.Modules) ≅ (M.obj 0 : S.Modules)
  | 0 => Iso.refl (M.obj 0 : S.Modules)
  | n + 1 => ((pbId S).app (M.obj (n + 1) : S.Modules)).symm ≪≫
      (M.transitionIso n : (𝟙 S)^*.obj (M.obj (n + 1) : S.Modules) ≅ M.obj n) ≪≫
      ofSchemeLevelZeroIso M n

private lemma ofSchemeLevelZeroIso_step {S : Scheme.{u}}
    (M : CoherentFormalModule (AdicThickeningSystem.ofScheme.obj S)) (n : ℕ) :
    (𝟙 S)^*.map (ofSchemeLevelZeroIso M (n + 1)).hom ≫
        (pbId S).hom.app (M.obj 0 : S.Modules) =
      (M.transitionIso n : (𝟙 S)^*.obj (M.obj (n + 1) : S.Modules) ≅ (M.obj n : S.Modules)).hom ≫
        (ofSchemeLevelZeroIso M n).hom :=
  ((pbId S).hom.naturality (ofSchemeLevelZeroIso M (n + 1)).hom).trans
    (Iso.hom_inv_id_app_assoc (pbId S) (M.obj (n + 1) : S.Modules) _)

private lemma ofSchemeLevelZeroIso_nat_step {S : Scheme.{u}}
    {E₁ E₂ F₁ F₂ E₀ F₀ : S.Modules} (g : E₁ ⟶ F₁) (g' : E₂ ⟶ F₂) (g0 : E₀ ⟶ F₀)
    (tM : (𝟙 S)^*.obj E₁ ⟶ E₂) (tN : (𝟙 S)^*.obj F₁ ⟶ F₂) (uM : E₂ ⟶ E₀) (uN : F₂ ⟶ F₀)
    (h2 : (𝟙 S)^*.map g ≫ tN = tM ≫ g') (h3 : g' ≫ uN = uM ≫ g0) :
    g ≫ ((pbId S).inv.app F₁ ≫ tN ≫ uN) = ((pbId S).inv.app E₁ ≫ tM ≫ uM) ≫ g0 := by
  have h1 : g ≫ (pbId S).inv.app F₁ = (pbId S).inv.app E₁ ≫ (𝟙 S)^*.map g :=
    (pbId S).inv.naturality g
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((𝟙 S)^*.map g), h2, Category.assoc,
    h3, Category.assoc, Category.assoc]

private lemma Hom.ofSchemeLevelZeroIso_naturality {S : Scheme.{u}}
    {M N : CoherentFormalModule (AdicThickeningSystem.ofScheme.obj S)} (φ : M ⟶ N) :
    ∀ n, (φ.app n : (M.obj n : S.Modules) ⟶ (N.obj n : S.Modules)) ≫
        (ofSchemeLevelZeroIso N n).hom =
      (ofSchemeLevelZeroIso M n).hom ≫ (φ.app 0 : (M.obj 0 : S.Modules) ⟶ (N.obj 0 : S.Modules))
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1 => ofSchemeLevelZeroIso_nat_step (φ.app (n + 1)) (φ.app n) (φ.app 0)
      (M.transitionIso n).hom (N.transitionIso n).hom
      (ofSchemeLevelZeroIso M n).hom (ofSchemeLevelZeroIso N n).hom
      (φ.naturality n) (Hom.ofSchemeLevelZeroIso_naturality φ n)

/-- Equivalence of categories between finitely presented `𝒪_S`-modules and coherent formal modules
on the constant adic thickening system `AdicThickeningSystem.ofScheme.obj S`, with quasi-inverse
given by evaluation at level `0`. -/
noncomputable def ofSchemeEquiv (S : Scheme.{u}) :
    FinitelyPresentedSheaf S ≌ CoherentFormalModule (AdicThickeningSystem.ofScheme.obj S) :=
  CategoryTheory.Equivalence.mk (ofSchemeFunctor S)
    (evalFunctor (AdicThickeningSystem.ofScheme.obj S) 0) (Iso.refl _)
    (natIsoMk (F := 𝟭 _) (G := evalFunctor (AdicThickeningSystem.ofScheme.obj S) 0 ⋙
        ofSchemeFunctor S)
      ofSchemeLevelZeroIso ofSchemeLevelZeroIso_step Hom.ofSchemeLevelZeroIso_naturality).symm

/-- Explicit characterization of the functor and inverse of `ofSchemeEquiv`. -/
theorem ofSchemeEquiv_def (S : Scheme.{u}) :
    (ofSchemeEquiv S).functor = ofSchemeFunctor S ∧
      (ofSchemeEquiv S).inverse = evalFunctor (AdicThickeningSystem.ofScheme.obj S) 0 := by
  rw [ofSchemeEquiv]; exact ⟨rfl, rfl⟩

@[simp, grind =] theorem ofSchemeEquiv_functor (S : Scheme.{u}) :
    (ofSchemeEquiv S).functor = ofSchemeFunctor S := (ofSchemeEquiv_def S).1

@[simp, grind =] theorem ofSchemeEquiv_inverse (S : Scheme.{u}) :
    (ofSchemeEquiv S).inverse = evalFunctor (AdicThickeningSystem.ofScheme.obj S) 0 :=
  (ofSchemeEquiv_def S).2

private lemma ofSchemeFunctorPullbackIso_transition {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : FinitelyPresentedSheaf Y) (n : ℕ) :
    ((AdicThickeningSystem.ofScheme.obj X).ι n)^*.map (𝟙 (f^*.obj (F.obj : Y.Modules))) ≫
      (((FinitelyPresentedSheaf.pullback f ⋙ ofSchemeFunctor X).obj F).transitionIso n).hom =
      (((ofSchemeFunctor Y ⋙ pullback (AdicThickeningSystem.ofScheme.map f)).obj F).transitionIso
        n).hom ≫ 𝟙 (f^*.obj (F.obj : Y.Modules)) := by
  let E : Y.Modules := F.obj
  have hnat : 𝟙 X ≫ f = f ≫ 𝟙 Y := (Category.id_comp f).trans (Category.comp_id f).symm
  have hcore : (pbId X).hom.app (f^*.obj E) =
      (pbComp (𝟙 X) f).hom.app E ≫ (pbCongr hnat).hom.app E ≫
        (pbComp f (𝟙 Y)).inv.app E ≫ f^*.map ((pbId Y).hom.app E) := by
    rw [← cancel_epi ((pbComp (𝟙 X) f).inv.app E), Iso.inv_hom_id_app_assoc,
      Scheme.Modules.pseudofunctor_right_unitality_app,
      Scheme.Modules.pseudofunctor_left_unitality_app, pullbackCongr_hom_app, eqToHom_trans]
  change (𝟙 X)^*.map (𝟙 (f^*.obj E)) ≫ (pbId X).hom.app (f^*.obj E) =
    ((pbComp (𝟙 X) f).hom.app E ≫ (pbCongr hnat).hom.app E ≫
      (pbComp f (𝟙 Y)).inv.app E ≫ f^*.map ((pbId Y).hom.app E)) ≫ 𝟙 (f^*.obj E)
  rw [(𝟙 X)^*.map_id, Category.id_comp, ← hcore]
  exact (Category.comp_id _).symm

/-- Natural isomorphism identifying `ofSchemeFunctor Y` followed by pullback along
`ofScheme.map f` with `FinitelyPresentedSheaf.pullback f` followed by `ofSchemeFunctor X`. -/
noncomputable def ofSchemeFunctorPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ofSchemeFunctor Y ⋙ pullback (AdicThickeningSystem.ofScheme.map f) ≅
      FinitelyPresentedSheaf.pullback f ⋙ ofSchemeFunctor X :=
  natIsoMk (fun F _ ↦ Iso.refl (f^*.obj (F.obj : Y.Modules)))
    (ofSchemeFunctorPullbackIso_transition f)
    fun {F G} φ _ ↦ by
      let f0 : f^*.obj (F.obj : Y.Modules) ⟶ f^*.obj (G.obj : Y.Modules) :=
        f^*.map (φ.hom : (F.obj : Y.Modules) ⟶ (G.obj : Y.Modules))
      exact (Category.comp_id f0).trans (Category.id_comp f0).symm

/-- Explicit characterization of `ofSchemeFunctorPullbackIso` at level `n`. -/
@[simp, grind =] theorem ofSchemeFunctorPullbackIso_hom_app_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : FinitelyPresentedSheaf Y) (n : ℕ) :
    ((ofSchemeFunctorPullbackIso f).hom.app F).app n = 𝟙 (f^*.obj (F.obj : Y.Modules)) :=
  natIsoMk_hom_app_app _ _ _ F n

@[simp, grind =] theorem ofSchemeFunctorPullbackIso_inv_app_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : FinitelyPresentedSheaf Y) (n : ℕ) :
    ((ofSchemeFunctorPullbackIso f).inv.app F).app n = 𝟙 (f^*.obj (F.obj : Y.Modules)) :=
  natIsoMk_inv_app_app _ _ _ F n

end ConstantSystem

end TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

/-! ### Factorization, colimit preservation, and base change of the formal completion functor -/

namespace AlgebraicGeometry.Scheme.formalCompletion

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem
open TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule
local notation:max f "^*" => Modules.pullback f

/-- Congruence coherence for pullback along a triangle `u ≫ v = w` compared with `u ≫ v = w ≫ 𝟙 Z`:
cancelling the right identity via `Modules.pullbackComp` and `Modules.pullbackId` recovers
`Modules.pullbackCongr h2`. -/
theorem pullbackCongr_right_id {X Y Z : Scheme.{u}} (u : X ⟶ Y) (v : Y ⟶ Z) (w : X ⟶ Z)
    (h1 : u ≫ v = w ≫ 𝟙 Z) (h2 : u ≫ v = w) (E : Z.Modules) :
    (Modules.pullbackCongr h1).hom.app E ≫ (Modules.pullbackComp w (𝟙 Z)).inv.app E ≫
      w^*.map ((Modules.pullbackId Z).hom.app E) = (Modules.pullbackCongr h2).hom.app E := by
  subst h2
  have hc {P Q : Scheme.{u}} {a b : P ⟶ Q} (p : a = b) (F : Q.Modules) :
      (Modules.pullbackCongr p).hom.app F = eqToHom (by rw [p]) := by cases p; rfl
  rw [hc, hc, Modules.pseudofunctor_left_unitality_app, eqToHom_trans]

private lemma completionFunctorIso_transition_aux {X : Scheme.{u}} {I : X.IdealSheafData}
    (n : ℕ) (E : X.Modules) (g₀ : (X.formalCompletion I).X n ⟶ X)
    (g₁ : (X.formalCompletion I).X (n + 1) ⟶ X)
    (hg₀ : g₀ = toScheme X I n) (hg₁ : g₁ = toScheme X I (n + 1))
    (hnat : (X.formalCompletion I).ι n ≫ g₁ = g₀ ≫ 𝟙 X) :
    ((X.formalCompletion I).ι n)^*.map ((Modules.pullbackCongr hg₁.symm).hom.app E) ≫
      (Modules.pullbackComp ((X.formalCompletion I).ι n) g₁).hom.app E ≫
      (Modules.pullbackCongr hnat).hom.app E ≫
      (Modules.pullbackComp g₀ (𝟙 X)).inv.app E ≫
      g₀^*.map ((Modules.pullbackId X).hom.app E) =
      ((Modules.pullbackComp ((X.formalCompletion I).ι n) (toScheme X I (n + 1))).hom.app E ≫
        (Modules.pullbackCongr (ι_toScheme X I n)).hom.app E) ≫
        (Modules.pullbackCongr hg₀.symm).hom.app E := by
  subst hg₀; subst hg₁
  have hc {P Q : Scheme.{u}} {a b : P ⟶ Q} (p : a = b) (F : Q.Modules) :
      (Modules.pullbackCongr p).hom.app F = eqToHom (by rw [p]) := by cases p; rfl
  have hrefl {P Q : Scheme.{u}} {a : P ⟶ Q} (p : a = a) (F : Q.Modules) :
      (Modules.pullbackCongr p).hom.app F = 𝟙 _ := by rw [hc p, eqToHom_refl]
  rw [hrefl, CategoryTheory.Functor.map_id, Category.id_comp,
    pullbackCongr_right_id _ _ _ hnat (ι_toScheme X I n) E, hrefl, Category.comp_id]

private lemma completionFunctorIso_transition (X : Scheme.{u}) (I : X.IdealSheafData)
    (F : FinitelyPresentedSheaf X) (n : ℕ) :
    ((X.formalCompletion I).ι n)^*.map
        ((Modules.pullbackCongr (toOfScheme_app X I (n + 1)).symm).hom.app (F.obj : X.Modules)) ≫
      (((ofSchemeFunctor X ⋙ CoherentFormalModule.pullback (toOfScheme X I)).obj F).transitionIso
        n).hom = (((completionFunctor X I).obj F).transitionIso n).hom ≫
        (Modules.pullbackCongr (toOfScheme_app X I n).symm).hom.app (F.obj : X.Modules) :=
  completionFunctorIso_transition_aux n (F.obj : X.Modules) ((toOfScheme X I).app n)
    ((toOfScheme X I).app (n + 1)) (toOfScheme_app X I n) (toOfScheme_app X I (n + 1))
    (((toOfScheme X I).naturality n).trans (Category.comp_id _).symm)

/-- Natural isomorphism identifying `completionFunctor X I` with `ofSchemeFunctor X` followed by
`CoherentFormalModule.pullback` along `toOfScheme X I`. -/
noncomputable def completionFunctorIsoOfSchemePullback (X : Scheme.{u}) (I : X.IdealSheafData) :
    completionFunctor X I ≅ ofSchemeFunctor X ⋙ CoherentFormalModule.pullback (toOfScheme X I) :=
  let e : ∀ (F : FinitelyPresentedSheaf X) (n : ℕ),
      ((completionFunctor X I).obj F).obj n ≅
        ((ofSchemeFunctor X ⋙ CoherentFormalModule.pullback (toOfScheme X I)).obj F).obj n :=
    fun F n ↦ (Modules.pullbackCongr (toOfScheme_app X I n).symm).app (F.obj : X.Modules)
  NatIso.ofComponents
    (fun F ↦ CoherentFormalModule.isoMk (e F) (completionFunctorIso_transition X I F))
    fun {F G} φ ↦ CoherentFormalModule.hom_ext fun n ↦ by
      rw [CoherentFormalModule.comp_app, CoherentFormalModule.comp_app]
      have h1 := CoherentFormalModule.isoMk_hom_app (e G) (completionFunctorIso_transition X I G) n
      have h2 := CoherentFormalModule.isoMk_hom_app (e F) (completionFunctorIso_transition X I F) n
      have hnat := (Modules.pullbackCongr (toOfScheme_app X I n).symm).hom.naturality
        (φ.hom : (F.obj : X.Modules) ⟶ G.obj)
      exact (congrArg (_ ≫ ·) h1).trans (hnat.trans (congrArg (· ≫ _) h2.symm))

/-- Explicit characterization of `completionFunctorIsoOfSchemePullback` at level `n`. -/
@[simp, grind =] theorem completionFunctorIsoOfSchemePullback_hom_app_app (X : Scheme.{u})
    (I : X.IdealSheafData) (F : FinitelyPresentedSheaf X) (n : ℕ) :
    ((completionFunctorIsoOfSchemePullback X I).hom.app F).app n =
      (Modules.pullbackCongr (toOfScheme_app X I n).symm).hom.app (F.obj : X.Modules) := by
  rw [completionFunctorIsoOfSchemePullback]; exact CoherentFormalModule.isoMk_hom_app _ _ n

@[simp, grind =] theorem completionFunctorIsoOfSchemePullback_inv_app_app (X : Scheme.{u})
    (I : X.IdealSheafData) (F : FinitelyPresentedSheaf X) (n : ℕ) :
    ((completionFunctorIsoOfSchemePullback X I).inv.app F).app n =
      (Modules.pullbackCongr (toOfScheme_app X I n).symm).inv.app (F.obj : X.Modules) := by
  rw [completionFunctorIsoOfSchemePullback]; exact CoherentFormalModule.isoMk_inv_app _ _ n

end AlgebraicGeometry.Scheme.formalCompletion

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

/-- `FinitelyPresentedSheaf X` has finite colimits, transported across `ofSchemeEquiv X`. -/
noncomputable instance instHasFiniteColimits (X : Scheme.{u}) :
    HasFiniteColimits (FinitelyPresentedSheaf X) :=
  ⟨fun _ _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (ofSchemeEquiv X).functor⟩

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

namespace AlgebraicGeometry.Scheme.formalCompletion

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem
open TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

/-- The formal completion functor `completionFunctor X I` preserves all finite colimits. -/
noncomputable instance instPreservesFiniteColimitsCompletionFunctor
    (X : Scheme.{u}) (I : X.IdealSheafData) : PreservesFiniteColimits (completionFunctor X I) := by
  have : PreservesColimitsOfSize.{0, 0} (ofSchemeFunctor X) :=
    (ofSchemeEquiv X).toAdjunction.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (ofSchemeFunctor X) := inferInstance
  have : PreservesFiniteColimits
      (ofSchemeFunctor X ⋙ CoherentFormalModule.pullback (toOfScheme X I)) :=
    comp_preservesFiniteColimits _ _
  exact preservesFiniteColimits_of_natIso (completionFunctorIsoOfSchemePullback X I).symm

/-- Base-change natural isomorphism commuting `completionFunctor` with `formalCompletion.map f hf`
and `FinitelyPresentedSheaf.pullback f`. -/
noncomputable def completionFunctorMapIso {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    {J : X.IdealSheafData} (f : X ⟶ Y) (hf : I.comap f ≤ J) :
    completionFunctor Y I ⋙ CoherentFormalModule.pullback (map f hf) ≅
      FinitelyPresentedSheaf.pullback f ⋙ completionFunctor X J :=
  Functor.isoWhiskerRight (completionFunctorIsoOfSchemePullback Y I)
      (CoherentFormalModule.pullback (map f hf)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ofSchemeFunctor Y)
      (CoherentFormalModule.pullbackComp (map f hf) (toOfScheme Y I) ≪≫
        CoherentFormalModule.pullbackCongr (map_comp_toOfScheme f hf) ≪≫
        (CoherentFormalModule.pullbackComp (toOfScheme X J)
          (AdicThickeningSystem.ofScheme.map f)).symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ofSchemeFunctorPullbackIso f)
      (CoherentFormalModule.pullback (toOfScheme X J)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (FinitelyPresentedSheaf.pullback f)
      (completionFunctorIsoOfSchemePullback X J).symm

/-- Explicit formula for `completionFunctorMapIso`. -/
theorem completionFunctorMapIso_def {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    {J : X.IdealSheafData} (f : X ⟶ Y) (hf : I.comap f ≤ J) :
    completionFunctorMapIso f hf =
      (Functor.isoWhiskerRight (completionFunctorIsoOfSchemePullback Y I)
          (CoherentFormalModule.pullback (map f hf)) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (ofSchemeFunctor Y)
          (CoherentFormalModule.pullbackComp (map f hf) (toOfScheme Y I) ≪≫
            CoherentFormalModule.pullbackCongr (map_comp_toOfScheme f hf) ≪≫
            (CoherentFormalModule.pullbackComp (toOfScheme X J)
              (AdicThickeningSystem.ofScheme.map f)).symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (ofSchemeFunctorPullbackIso f)
          (CoherentFormalModule.pullback (toOfScheme X J)) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (FinitelyPresentedSheaf.pullback f)
          (completionFunctorIsoOfSchemePullback X J).symm) := by rw [completionFunctorMapIso]

end AlgebraicGeometry.Scheme.formalCompletion

end
