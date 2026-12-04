/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SymmetricPowerExact
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ExteriorPowerExact
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.KoszulPushforward

import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-!
# Line-Bundle Filtrations, Tensor Powers, and Koszul Binomial Sums

This module develops finite locally free sheaf extensions, iterated tensor powers `bnTensPow` /
`tensorProdPow`, line-bundle filtrations `HasLineBundleFiltration`, and Euler-characteristic
formulas for symmetric powers (`hasFiniteCohom_and_eulerChar_symmetricPower_of_filtration`) and
alternating exterior-power sums of direct sums `B^{⊕ v}`
(`hasFiniteCohom_and_eulerChar_exteriorPower_altSum_bundlePow`).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped MonoidalCategory

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry
open Scheme.Modules (sectionsFunctor)
open BrillNoetherFormula.EvenCohom

universe u

/-! ### Section 1: Bundle Extensions, Tensor Powers, and Line-Bundle Filtrations -/

section BundleFiltration

variable {X : Scheme.{u}}

/-- A quasi-coherent extension of two finite locally free sheaves is finite locally free. -/
theorem isFiniteLocallyFree_of_shortExact_mid {A C : FiniteLocallyFreeSheaf X}
    {M : X.Modules} [M.IsQuasicoherent] {i : A.obj ⟶ M} {p : M ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback X.affineCover]
  intro idx
  let f := X.affineCover.f idx
  have : IsOpenImmersion f := inferInstance
  let R := Γ(X.affineCover.X idx, ⊤)
  let eSpec : X.affineCover.X idx ≅ Spec R := (X.affineCover.X idx).isoSpec
  let f' : Spec R ⟶ X := eSpec.inv ≫ f
  have : IsOpenImmersion f' := inferInstance
  have : Mono i := hS.mono_f
  have : Epi p := hS.epi_g
  let A' : FiniteLocallyFreeSheaf (Spec R) := (FiniteLocallyFreeSheaf.pullback f').obj A
  let C' : FiniteLocallyFreeSheaf (Spec R) := (FiniteLocallyFreeSheaf.pullback f').obj C
  let M' : (Spec R).Modules := (Scheme.Modules.pullback f').obj M
  have : M'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f' M
  have hS' : ((ShortComplex.mk i p hip).map (Scheme.Modules.pullback f')).ShortExact :=
    hS.map (Scheme.Modules.pullback f')
  let eA : A'.obj ≅ (Scheme.Modules.pullback f').obj A.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f' A)
  let eC : C'.obj ≅ (Scheme.Modules.pullback f').obj C.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f' C)
  let i' : A'.obj ⟶ M' := eA.hom ≫ (Scheme.Modules.pullback f').map i
  let p' : M' ⟶ C'.obj := (Scheme.Modules.pullback f').map p ≫ eC.inv
  have hip' : i' ≫ p' = 0 := by
    dsimp only [i', p']
    rw [Category.assoc, ← Functor.map_comp_assoc, hip, Functor.map_zero, zero_comp, comp_zero]
  let S' : ShortComplex (Spec R).Modules := ShortComplex.mk i' p' hip'
  have hS'' : S'.ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ hS'
    exact ShortComplex.isoMk eA.symm (Iso.refl M') eC.symm
      (by dsimp [S', i']; rw [Iso.inv_hom_id_assoc, Category.comp_id])
      (by dsimp [S', p']; rw [Category.id_comp])
  have : (moduleSpecΓFunctor (R := R)).Additive :=
    (moduleSpecΓFunctor (R := R)).additive_of_preserves_binary_products
  have hΓ : (S'.map (moduleSpecΓFunctor (R := R))).ShortExact :=
    shortExact_iff_map_moduleSpecΓFunctor.mp hS''
  obtain ⟨hfinA, hprojA⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ A'
  obtain ⟨hfinC, hprojC⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ C'
  have hsurj : Function.Surjective ((moduleSpecΓFunctor.map p').hom) :=
    (ModuleCat.epi_iff_surjective _).mp hΓ.epi_g
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (moduleSpecΓFunctor.map p').hom
    LinearMap.id hsurj
  let eSplit := splitLinearEquivOfSection hΓ s (fun c ↦ LinearMap.congr_fun hs c)
  have hfinM : Module.Finite R (moduleSpecΓFunctor.obj M') :=
    Module.Finite.equiv eSplit.symm
  have hprojM : Module.Projective R (moduleSpecΓFunctor.obj M') :=
    Module.Projective.of_equiv eSplit.symm
  have hflfSpec : Scheme.Modules.isFiniteLocallyFree (Spec R) M' :=
    (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ M')
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'))
      ((isFiniteLocallyFree_tilde_iff _).mpr ⟨hfinM, hprojM⟩)
  have : M'.IsLocallyFree := hflfSpec.1
  have : M'.IsFinitePresentation := hflfSpec.2
  have hflfBack : Scheme.Modules.isFiniteLocallyFree (X.affineCover.X idx)
      ((Scheme.Modules.pullback eSpec.hom).obj M') :=
    ⟨Scheme.Modules.isLocallyFree_pullback eSpec.hom _,
      Scheme.Modules.isFinitePresentation_pullback eSpec.hom _⟩
  let eBack : (Scheme.Modules.pullback eSpec.hom).obj M' ≅
      (Scheme.Modules.pullback f).obj M :=
    (Scheme.Modules.pullbackComp eSpec.hom f').app M ≪≫
      (Scheme.Modules.pullbackCongr (show eSpec.hom ≫ f' = f by simp [f'])).app M
  exact (Scheme.Modules.isFiniteLocallyFree (X.affineCover.X idx)).prop_of_iso eBack hflfBack

/-- The `m`-fold tensor power `L^{⊗ m}` of a finite locally free sheaf `L`. -/
@[expose] def bnTensPow (L : FiniteLocallyFreeSheaf X) : ℕ → FiniteLocallyFreeSheaf X
  | 0 => 𝟙_ (FiniteLocallyFreeSheaf X)
  | m + 1 => bnTensPow L m ⊗ L

/-- `bnTensPow L 0` is the monoidal unit `𝒪_X`. -/
@[simp]
lemma bnTensPow_zero (L : FiniteLocallyFreeSheaf X) :
    bnTensPow L 0 = 𝟙_ (FiniteLocallyFreeSheaf X) :=
  rfl

/-- `bnTensPow L (m + 1)` is `bnTensPow L m ⊗ L`. -/
@[simp]
lemma bnTensPow_succ (L : FiniteLocallyFreeSheaf X) (m : ℕ) :
    bnTensPow L (m + 1) = bnTensPow L m ⊗ L :=
  rfl

/-- `L^{⊗ 1} ≅ L`. -/
def tensorPowOneIso (L : FiniteLocallyFreeSheaf X) : (bnTensPow L 1).obj ≅ L.obj :=
  λ_ L.obj

/-- `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}`. -/
def tensorPowAddIso (L : FiniteLocallyFreeSheaf X) (a : ℕ) :
    ∀ b : ℕ, (bnTensPow L a).obj ⊗ (bnTensPow L b).obj ≅ (bnTensPow L (a + b)).obj
  | 0 => ρ_ (bnTensPow L a).obj
  | b + 1 => (α_ (bnTensPow L a).obj (bnTensPow L b).obj L.obj).symm ≪≫
      (tensorPowAddIso L a b ⊗ᵢ Iso.refl L.obj)

/-- Congruence for tensor powers under an isomorphism `L₁.obj ≅ L₂.obj`. -/
def tensorPowCongr {L₁ L₂ : FiniteLocallyFreeSheaf X} (e : L₁.obj ≅ L₂.obj) :
    ∀ m : ℕ, (bnTensPow L₁ m).obj ≅ (bnTensPow L₂ m).obj
  | 0 => Iso.refl _
  | m + 1 => tensorPowCongr e m ⊗ᵢ e

/-- Pullback commutes with tensor powers. -/
def tensorPowPullbackIso {Y : Scheme.{u}} (f : Y ⟶ X) (L : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, ((FiniteLocallyFreeSheaf.pullback f).obj (bnTensPow L m)).obj ≅
      (bnTensPow ((FiniteLocallyFreeSheaf.pullback f).obj L) m).obj
  | 0 => eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _) ≪≫
      Scheme.Modules.pullbackObjUnitIso f
  | m + 1 =>
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _) ≪≫
        (Scheme.Modules.pullbackTensorLeftIso f (bnTensPow L m).obj).app L.obj ≪≫
        ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (bnTensPow L m)).symm ≪≫
            tensorPowPullbackIso f L m) ⊗ᵢ
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f L).symm)

/-- For a rank-`1` finite locally free sheaf `L`, `Sym^m L ≅ L^{⊗ m}`. -/
def symmetricPowerIsoTensorPow (L : FiniteLocallyFreeSheaf X) (hL : ∀ x : X, L.rank x = 1) :
    ∀ m : ℕ, (_root_.SheafOfModules.symmetricPower X.sheaf m).obj L.obj ≅ (bnTensPow L m).obj
  | 0 => (_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app L.obj
  | m + 1 => (symmetricPowerSuccIsoOfRankOne L hL m).symm ≪≫
      (symmetricPowerIsoTensorPow L hL m ⊗ᵢ Iso.refl L.obj)

/-- For a rank-`1` sheaf `L`, `L^∨ ⊗ L ≅ 𝒪_X`. -/
def dualTensorSelfIsoUnit (L : FiniteLocallyFreeSheaf X) (hL : ∀ x : X, L.rank x = 1) :
    (FiniteLocallyFreeSheaf.dual L).obj ⊗ L.obj ≅ 𝟙_ X.Modules :=
  let L' : InvertibleSheaf X :=
    ⟨L.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one L).mpr hL⟩
  β_ (FiniteLocallyFreeSheaf.dual L).obj L.obj ≪≫ InvertibleSheaf.evaluationDualIsoSheaf L'

/-- For a rank-`1` sheaf `L`, `L^∨` also has rank `1` everywhere. -/
theorem rank_dual_eq_one (L : FiniteLocallyFreeSheaf X) (hL : ∀ x : X, L.rank x = 1) (x : X) :
    (FiniteLocallyFreeSheaf.dual L).rank x = 1 := by
  have h1 := FiniteLocallyFreeSheaf.rank_eq_of_iso
    (E := FiniteLocallyFreeSheaf.dual L ⊗ L) (F := 𝟙_ (FiniteLocallyFreeSheaf X))
    (dualTensorSelfIsoUnit L hL)
  have h2 := congrArg (fun f ↦ f x) h1
  rw [FiniteLocallyFreeSheaf.rank_tensor_apply, rank_unit_apply, hL x, mul_one] at h2
  exact h2

/-- For a rank-`1` sheaf `L` and `a ≤ v`, `(L^∨)^{⊗ a} ⊗ L^{⊗ v} ≅ L^{⊗ (v - a)}`. -/
def dualTensorPowCancelIso (L : FiniteLocallyFreeSheaf X) (hL : ∀ x : X, L.rank x = 1) :
    ∀ {a v : ℕ}, a ≤ v →
      ((bnTensPow (FiniteLocallyFreeSheaf.dual L) a).obj ⊗ (bnTensPow L v).obj ≅
        (bnTensPow L (v - a)).obj)
  | 0, v, _ => λ_ (bnTensPow L v).obj
  | a + 1, 0, hav => absurd hav (Nat.not_succ_le_zero a)
  | a + 1, v + 1, hav =>
      let hle : a ≤ v := Nat.le_of_succ_le_succ hav
      have hsub : v + 1 - (a + 1) = v - a := Nat.succ_sub_succ v a
      ((α_ _ _ _ :
          ((bnTensPow (FiniteLocallyFreeSheaf.dual L) a).obj ⊗
              (FiniteLocallyFreeSheaf.dual L).obj) ⊗
            ((bnTensPow L v).obj ⊗ L.obj) ≅ _) ≪≫
        (Iso.refl _ ⊗ᵢ ((α_ _ _ _).symm ≪≫
          (β_ _ _ ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _)) ≪≫
        (α_ _ _ _).symm ≪≫
        (dualTensorPowCancelIso L hL hle ⊗ᵢ dualTensorSelfIsoUnit L hL) ≪≫
        ρ_ _ ≪≫ eqToIso (congrArg (fun m ↦ (bnTensPow L m).obj) hsub.symm))

/-- Iterated tensor product `∏_{i : Fin m} (L i)^{⊗ e i}` of finite locally free sheaves. -/
@[expose] def tensorProdPow :
    {m : ℕ} → (Fin m → FiniteLocallyFreeSheaf X) → (Fin m → ℕ) → FiniteLocallyFreeSheaf X
  | 0, _, _ => 𝟙_ (FiniteLocallyFreeSheaf X)
  | _ + 1, L, e =>
      tensorProdPow (fun i ↦ L i.castSucc) (fun i ↦ e i.castSucc) ⊗
        bnTensPow (L (Fin.last _)) (e (Fin.last _))

/-- `tensorProdPow` on `Fin 0` is the monoidal unit `𝒪_X`. -/
@[simp]
lemma tensorProdPow_zero (L : Fin 0 → FiniteLocallyFreeSheaf X) (e : Fin 0 → ℕ) :
    tensorProdPow L e = 𝟙_ (FiniteLocallyFreeSheaf X) :=
  rfl

/-- `tensorProdPow` splits off the last factor. -/
@[simp]
lemma tensorProdPow_succ {m : ℕ} (L : Fin (m + 1) → FiniteLocallyFreeSheaf X)
    (e : Fin (m + 1) → ℕ) :
    tensorProdPow L e =
      tensorProdPow (fun i ↦ L i.castSucc) (fun i ↦ e i.castSucc) ⊗
        bnTensPow (L (Fin.last m)) (e (Fin.last m)) :=
  rfl

/-- `tensorProdPow L 0 ≅ 𝒪_X`. -/
def tensorProdPowZeroIso :
    ∀ {m : ℕ} (L : Fin m → FiniteLocallyFreeSheaf X),
      (tensorProdPow L (fun _ ↦ 0)).obj ≅ 𝟙_ X.Modules
  | 0, _ => Iso.refl _
  | _ + 1, L => (tensorProdPowZeroIso (fun i ↦ L i.castSucc) ⊗ᵢ Iso.refl _) ≪≫ ρ_ _

/-- Congruence for `tensorProdPow` under family isomorphisms and equal exponents. -/
def tensorProdPowCongr :
    ∀ {m : ℕ} {L₁ L₂ : Fin m → FiniteLocallyFreeSheaf X}
      (_ : ∀ i, (L₁ i).obj ≅ (L₂ i).obj) {e₁ e₂ : Fin m → ℕ} (_ : ∀ i, e₁ i = e₂ i),
      (tensorProdPow L₁ e₁).obj ≅ (tensorProdPow L₂ e₂).obj
  | 0, _, _, _, _, _, _ => Iso.refl _
  | _ + 1, _, _, hL, _, _, he =>
      tensorProdPowCongr (fun i ↦ hL i.castSucc) (fun i ↦ he i.castSucc) ⊗ᵢ
        (tensorPowCongr (hL (Fin.last _)) _ ≪≫ eqToIso (by rw [he (Fin.last _)]))

/-- `tensorProdPow L e₁ ⊗ tensorProdPow L e₂ ≅ tensorProdPow L (e₁ + e₂)`. -/
def tensorProdPowAddIso :
    ∀ {m : ℕ} (L : Fin m → FiniteLocallyFreeSheaf X) (e₁ e₂ : Fin m → ℕ),
      (tensorProdPow L e₁).obj ⊗ (tensorProdPow L e₂).obj ≅
        (tensorProdPow L (fun i ↦ e₁ i + e₂ i)).obj
  | 0, _, _, _ => λ_ _
  | _ + 1, L, e₁, e₂ =>
      (α_ _ _ _) ≪≫
        (Iso.refl _ ⊗ᵢ ((α_ _ _ _).symm ≪≫ (β_ _ _ ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _)) ≪≫
        (α_ _ _ _).symm ≪≫
        (tensorProdPowAddIso (fun i ↦ L i.castSucc) (fun i ↦ e₁ i.castSucc)
            (fun i ↦ e₂ i.castSucc) ⊗ᵢ
          tensorPowAddIso (L (Fin.last _)) (e₁ (Fin.last _)) (e₂ (Fin.last _)))

/-- Pullback commutes with `tensorProdPow`. -/
def tensorProdPowPullbackIso {Y : Scheme.{u}} (f : Y ⟶ X) :
    ∀ {m : ℕ} (L : Fin m → FiniteLocallyFreeSheaf X) (e : Fin m → ℕ),
      ((FiniteLocallyFreeSheaf.pullback f).obj (tensorProdPow L e)).obj ≅
        (tensorProdPow (fun i ↦ (FiniteLocallyFreeSheaf.pullback f).obj (L i)) e).obj
  | 0, _, _ => eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _) ≪≫
      Scheme.Modules.pullbackObjUnitIso f
  | _ + 1, L, e =>
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _) ≪≫
        (Scheme.Modules.pullbackTensorLeftIso f _).app _ ≪≫
        ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _).symm ≪≫
            tensorProdPowPullbackIso f (fun i ↦ L i.castSucc) (fun i ↦ e i.castSucc)) ⊗ᵢ
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _).symm ≪≫
            tensorPowPullbackIso f (L (Fin.last _)) (e (Fin.last _))))

/-- Multiplying `tensorProdPow L e` by `(L i₀)^{⊗ a}` adds `a` to exponent `i₀`. -/
def tensorProdPowMulSingleIso :
    ∀ {m : ℕ} (L : Fin m → FiniteLocallyFreeSheaf X) (e : Fin m → ℕ) (i₀ : Fin m) (a : ℕ),
      (tensorProdPow L e).obj ⊗ (bnTensPow (L i₀) a).obj ≅
        (tensorProdPow L (fun i ↦ e i + if i = i₀ then a else 0)).obj
  | 0, _, _, i₀, _ => Fin.elim0 i₀
  | m + 1, L, e, i₀, a => by
      refine Fin.lastCases ?_ ?_ i₀
      · refine (α_ _ _ _) ≪≫
          (Iso.refl _ ⊗ᵢ tensorPowAddIso (L (Fin.last m)) (e (Fin.last m)) a) ≪≫
          (tensorProdPowCongr (fun _ ↦ Iso.refl _) (fun j ↦ ?_) ⊗ᵢ
            eqToIso (by simp))
        have hne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
        simp [hne]
      · intro j₀
        have hlast_ne : Fin.last m ≠ j₀.castSucc := (Fin.castSucc_ne_last j₀).symm
        refine (α_ _ _ _) ≪≫ (Iso.refl _ ⊗ᵢ β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          (tensorProdPowMulSingleIso (fun i ↦ L i.castSucc) (fun i ↦ e i.castSucc) j₀ a ⊗ᵢ
            Iso.refl _) ≪≫
          (tensorProdPowCongr (fun _ ↦ Iso.refl _) (fun j ↦ ?_) ⊗ᵢ
            eqToIso (by simp [hlast_ne]))
        by_cases hj : j = j₀
        · subst hj; simp
        · have hne : j.castSucc ≠ j₀.castSucc := fun h ↦ hj (Fin.castSucc_inj.mp h)
          simp [hj, hne]

/-- Cancelling `tensorProdPow (dual ∘ L) a` against `tensorProdPow L (fun _ ↦ v)` when
`∀ i, a i ≤ v`. -/
def tensorProdPowDualCancelIso :
    ∀ {m : ℕ} (L : Fin m → FiniteLocallyFreeSheaf X) (_ : ∀ i x, (L i).rank x = 1)
      {a : Fin m → ℕ} {v : ℕ} (_ : ∀ i, a i ≤ v),
      (tensorProdPow (fun i ↦ FiniteLocallyFreeSheaf.dual (L i)) a).obj ⊗
        (tensorProdPow L (fun _ ↦ v)).obj ≅
        (tensorProdPow L (fun i ↦ v - a i)).obj
  | 0, _, _, _, _, _ => λ_ _
  | _ + 1, L, hL, _, _, hav =>
      (α_ _ _ _) ≪≫
        (Iso.refl _ ⊗ᵢ ((α_ _ _ _).symm ≪≫ (β_ _ _ ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _)) ≪≫
        (α_ _ _ _).symm ≪≫
        (tensorProdPowDualCancelIso (fun i ↦ L i.castSucc) (fun i ↦ hL i.castSucc)
            (fun i ↦ hav i.castSucc) ⊗ᵢ
          dualTensorPowCancelIso (L (Fin.last _)) (hL (Fin.last _)) (hav (Fin.last _)))

/-- If `E` has rank `0` everywhere, then `Sym^{b+1} E` is zero. -/
theorem isZero_symmetricPower_of_rank_zero (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x : X, E.rank x = 0) (b : ℕ) :
    IsZero ((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj E.obj) := by
  have : ((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj E.obj).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E (b + 1)
  have hE0 : IsZero E.obj := isZero_of_forall_rank_eq_zero E hE
  refine isZero_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨U, hxU, hU, _⟩ := exists_affineOpen_basis E x
  refine ⟨U, hxU, hU, ?_⟩
  have hEU : IsZero ((sectionsFunctor U).obj E.obj) := (sectionsFunctor U).map_isZero hE0
  have hsubE : Subsingleton ((sectionsFunctor U).obj E.obj) :=
    ModuleCat.isZero_iff_subsingleton.mp hEU
  have hbot : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
      ((sectionsFunctor U).obj E.obj) (b + 1) = ⊥ := by
    rw [eq_bot_iff, TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨v, hlen, rfl⟩
    cases v with
    | nil => simp at hlen
    | cons x₀ xs =>
      have hx₀ : x₀ = 0 := Subsingleton.elim _ _
      rw [hx₀, List.map_cons, map_zero, List.prod_cons, zero_mul]
      exact Submodule.zero_mem ⊥
  have hsubHom : Subsingleton (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
      ((sectionsFunctor U).obj E.obj) (b + 1)) := by
    rw [hbot]
    exact inferInstance
  have hsubSec : Subsingleton ((sectionsFunctor U).obj
      ((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj E.obj)) :=
    (E.obj.symmetricPowerSectionsIso hU (b + 1)).toLinearEquiv.toEquiv.subsingleton_congr.mp hsubHom
  exact ModuleCat.isZero_iff_subsingleton.mpr hsubSec

/-- A finite locally free sheaf `E` admits a line-bundle filtration of length `m` with successive
rank-`1` quotients `L 0, …, L (m - 1)`. -/
inductive HasLineBundleFiltration :
    (m : ℕ) → FiniteLocallyFreeSheaf X → (Fin m → FiniteLocallyFreeSheaf X) → Prop
  | zero (E : FiniteLocallyFreeSheaf X) (L : Fin 0 → FiniteLocallyFreeSheaf X)
      (hE : ∀ x : X, E.rank x = 0) :
      HasLineBundleFiltration 0 E L
  | succ {m : ℕ} {K E : FiniteLocallyFreeSheaf X} {L : Fin (m + 1) → FiniteLocallyFreeSheaf X}
      (hLast : ∀ x : X, (L (Fin.last m)).rank x = 1)
      (i : K.obj ⟶ E.obj) (p : E.obj ⟶ (L (Fin.last m)).obj) (hip : i ≫ p = 0)
      (hS : (ShortComplex.mk i p hip).ShortExact)
      (hK : HasLineBundleFiltration m K (fun j ↦ L j.castSucc)) :
      HasLineBundleFiltration (m + 1) E L

/-- A sheaf with a line-bundle filtration of length `m` has rank `m` everywhere. -/
theorem HasLineBundleFiltration.rank_eq {m : ℕ} {E : FiniteLocallyFreeSheaf X}
    {L : Fin m → FiniteLocallyFreeSheaf X} (h : HasLineBundleFiltration m E L) (x : X) :
    E.rank x = m := by
  induction h with
  | zero _ _ hE => exact hE x
  | succ hLast _ _ _ hS _ ih =>
    have hadd := rank_shortExact hS x
    rw [ih, hLast x] at hadd
    exact hadd

/-- Every piece of a line-bundle filtration has rank `1` everywhere. -/
theorem HasLineBundleFiltration.rank_piece {m : ℕ} {E : FiniteLocallyFreeSheaf X}
    {L : Fin m → FiniteLocallyFreeSheaf X} (h : HasLineBundleFiltration m E L)
    (a : Fin m) (x : X) : (L a).rank x = 1 := by
  induction h with
  | zero _ _ _ => exact Fin.elim0 a
  | succ hLast _ _ _ _ _ ih =>
    refine Fin.lastCases (hLast x) (fun j ↦ ih j) a

/-- Transport a line-bundle filtration along isomorphisms of the bundle and its graded pieces. -/
theorem HasLineBundleFiltration.of_iso {m : ℕ} {E E' : FiniteLocallyFreeSheaf X}
    {L L' : Fin m → FiniteLocallyFreeSheaf X} (h : HasLineBundleFiltration m E L)
    (eE : E.obj ≅ E'.obj) (eL : ∀ a : Fin m, (L a).obj ≅ (L' a).obj) :
    HasLineBundleFiltration m E' L' := by
  induction h generalizing E' with
  | zero E L hE =>
    refine .zero E' L' fun x ↦ ?_
    rw [← congrArg (fun f ↦ f x) (FiniteLocallyFreeSheaf.rank_eq_of_iso eE), hE x]
  | succ hLast i p hip hS hK ih =>
    have hLast' : ∀ x : X, (L' (Fin.last _)).rank x = 1 := fun x ↦ by
      rw [← congrArg (fun f ↦ f x) (FiniteLocallyFreeSheaf.rank_eq_of_iso (eL (Fin.last _))),
        hLast x]
    let i' := i ≫ eE.hom
    let p' := eE.inv ≫ p ≫ (eL (Fin.last _)).hom
    have hip' : i' ≫ p' = 0 := by
      dsimp only [i', p']
      rw [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hip, zero_comp]
    have hS' : (ShortComplex.mk i' p' hip').ShortExact := by
      refine ShortComplex.shortExact_of_iso ?_ hS
      exact ShortComplex.isoMk (Iso.refl _) eE (eL (Fin.last _))
        (by simp [i']) (by simp [p'])
    exact .succ hLast' i' p' hip' hS' (ih (Iso.refl _) fun j ↦ eL j.castSucc)

/-- Pullback preserves line-bundle filtrations. -/
theorem HasLineBundleFiltration.pullback {Y : Scheme.{u}} (f : Y ⟶ X)
    {m : ℕ} {E : FiniteLocallyFreeSheaf X} {L : Fin m → FiniteLocallyFreeSheaf X}
    (h : HasLineBundleFiltration m E L) :
    HasLineBundleFiltration m ((FiniteLocallyFreeSheaf.pullback f).obj E)
      (fun a ↦ (FiniteLocallyFreeSheaf.pullback f).obj (L a)) := by
  induction h with
  | zero E L hE =>
    refine .zero _ _ fun y ↦ ?_
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hE]
  | @succ m K E L hLast i p hip hS hK ih =>
    have hLast' : ∀ y : Y, ((FiniteLocallyFreeSheaf.pullback f).obj (L (Fin.last m))).rank y = 1 :=
      fun y ↦ by rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hLast]
    let eK := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f K)
    let eE := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E)
    let eL := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (L (Fin.last m)))
    let i' := eK.hom ≫ (Scheme.Modules.pullback f).map i ≫ eE.inv
    let p' := eE.hom ≫ (Scheme.Modules.pullback f).map p ≫ eL.inv
    have hip' : i' ≫ p' = 0 := by
      dsimp only [i', p']
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
        hip, Functor.map_zero, zero_comp, comp_zero]
    have hSp : ((ShortComplex.mk i p hip).map (Scheme.Modules.pullback f)).ShortExact :=
      shortExact_pullback_of_finiteLocallyFree f (L (Fin.last m)) hS
    have hS' : (ShortComplex.mk i' p' hip').ShortExact := by
      refine ShortComplex.shortExact_of_iso ?_ hSp
      exact ShortComplex.isoMk eK.symm eE.symm eL.symm
        (by simp [i']) (by simp [p'])
    exact .succ hLast' i' p' hip' hS' ih

/-- Expand `completeSym u b` by peeling off the last variable `u (Fin.last m)`. -/
private lemma completeSym_succ_last {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (u : Fin (m + 1) → R) (b : ℕ),
      completeSym u b =
        ∑ j ∈ Finset.range (b + 1),
          completeSym (fun a : Fin m ↦ u a.castSucc) j * u (Fin.last m) ^ (b - j)
  | 0, u, b => by
    rw [completeSym_succ_var]
    have hlhs : ∑ j ∈ Finset.range (b + 1), u 0 ^ j * completeSym (u ∘ Fin.succ) (b - j) =
        u 0 ^ b := by
      rw [Finset.sum_eq_single b]
      · simp [completeSym_zero_var]
      · intro j hj hjb
        have hlt : j < b := by have := Finset.mem_range.mp hj; omega
        rw [completeSym_zero_var, ite_eq_right_iff.mpr (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self b))).elim
    have hrhs : ∑ j ∈ Finset.range (b + 1),
        completeSym (fun a : Fin 0 ↦ u a.castSucc) j * u (Fin.last 0) ^ (b - j) =
        u 0 ^ b := by
      rw [Finset.sum_eq_single 0]
      · simp [completeSym_zero_var]
      · intro j _ hj0
        rw [completeSym_zero_var, ite_eq_right_iff.mpr (fun h ↦ (hj0 h).elim), zero_mul]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos b))).elim
    exact hlhs.trans hrhs.symm
  | m + 1, u, b => by
    rw [completeSym_succ_var]
    have hrec : ∀ j ∈ Finset.range (b + 1),
        u 0 ^ j * completeSym (u ∘ Fin.succ) (b - j) =
          ∑ l ∈ Finset.range (b - j + 1),
            u 0 ^ j * completeSym (fun a : Fin m ↦ u a.succ.castSucc) l *
              u (Fin.last (m + 1)) ^ (b - j - l) := by
      intro j _
      rw [completeSym_succ_last (u ∘ Fin.succ) (b - j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlast : (u ∘ Fin.succ) (Fin.last m) = u (Fin.last (m + 1)) := rfl
      have hcast : (fun a : Fin m ↦ (u ∘ Fin.succ) a.castSucc) =
          (fun a : Fin m ↦ u a.succ.castSucc) := rfl
      rw [hlast, hcast, mul_assoc]
    rw [Finset.sum_congr rfl hrec, Finset.sum_sigma']
    have hrhs :
        (∑ k ∈ Finset.range (b + 1),
          completeSym (fun a : Fin (m + 1) ↦ u a.castSucc) k * u (Fin.last (m + 1)) ^ (b - k)) =
        ∑ p ∈ (Finset.range (b + 1)).sigma (fun k ↦ Finset.range (k + 1)),
          u 0 ^ p.2 * completeSym (fun a : Fin m ↦ u a.succ.castSucc) (p.1 - p.2) *
            u (Fin.last (m + 1)) ^ (b - p.1) := by
      have hexp : ∀ k ∈ Finset.range (b + 1),
          completeSym (fun a : Fin (m + 1) ↦ u a.castSucc) k * u (Fin.last (m + 1)) ^ (b - k) =
          ∑ j ∈ Finset.range (k + 1),
            u 0 ^ j * completeSym (fun a : Fin m ↦ u a.succ.castSucc) (k - j) *
              u (Fin.last (m + 1)) ^ (b - k) := by
        intro k _
        rw [completeSym_succ_var, Finset.sum_mul]
        rfl
      rw [Finset.sum_congr rfl hexp, Finset.sum_sigma']
    rw [hrhs]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
      have h2 : p₁.1 = p₂.1 := congrArg Sigma.snd h
      exact Sigma.ext h2 (heq_of_eq (by omega))
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro p _
      have hsub1 : p.1 + p.2 - p.1 = p.2 := Nat.add_sub_cancel_left p.1 p.2
      have hsub2 : b - p.1 - p.2 = b - (p.1 + p.2) := Nat.sub_sub b p.1 p.2
      rw [hsub1, hsub2]

/-- **Symmetric-power Euler characteristic of a filtered bundle.**
For a bundle `E` with a line-bundle filtration `HasLineBundleFiltration m E L`, if every monomial
product `(∏_{a : Fin m} L_a^{⊗ e a}) ⊗ T` (for all `e` with `∑ e = b`) has finite cohomology and
Euler characteristic `I ((∏ a, u a ^ e a) * m₀)`, then `Sym^b E ⊗ T` has finite cohomology and
Euler characteristic `I (completeSym u b * m₀)`. -/
theorem hasFiniteCohom_and_eulerChar_symmetricPower_of_filtration
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))]
    {R : Type*} [CommRing R] [Algebra ℚ R] (I : R →ₗ[ℚ] ℚ)
    {m : ℕ} {E : FiniteLocallyFreeSheaf X} {L : Fin m → FiniteLocallyFreeSheaf X}
    (hfil : HasLineBundleFiltration m E L) (u : Fin m → R) :
    ∀ (T : FiniteLocallyFreeSheaf X) (m₀ : R) (b : ℕ),
      (∀ e : Fin m → ℕ, (∑ a : Fin m, e a) = b →
        HasFiniteCohom k X ((tensorProdPow L e).obj ⊗ T.obj) ∧
          (eulerChar k ((tensorProdPow L e).obj ⊗ T.obj) : ℚ) =
            I ((∏ a : Fin m, u a ^ e a) * m₀)) →
      HasFiniteCohom k X (((_root_.SheafOfModules.symmetricPower X.sheaf b).obj E.obj) ⊗ T.obj) ∧
        (eulerChar k (((_root_.SheafOfModules.symmetricPower X.sheaf b).obj E.obj) ⊗ T.obj) : ℚ) =
          I (completeSym u b * m₀) := by
  induction hfil with
  | zero E L hE =>
    intro T m₀ b hEval
    cases b with
    | zero =>
      have h0 := hEval Fin.elim0 (by simp)
      let e0 : (tensorProdPow L Fin.elim0).obj ⊗ T.obj ≅
          ((_root_.SheafOfModules.symmetricPower X.sheaf 0).obj E.obj) ⊗ T.obj :=
        ((_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj).symm ⊗ᵢ Iso.refl T.obj
      refine ⟨HasFiniteCohom.of_iso k e0 h0.1, ?_⟩
      exact (congrArg (Int.cast : ℤ → ℚ) (eulerChar_congr k e0).symm).trans
        (h0.2.trans (by simp [completeSym_zero_var]))
    | succ b =>
      have hZ : IsZero (((_root_.SheafOfModules.symmetricPower X.sheaf (b + 1)).obj E.obj) ⊗
          T.obj) :=
        (MonoidalCategory.tensorRight T.obj).map_isZero
          (isZero_symmetricPower_of_rank_zero E hE b)
      refine ⟨HasFiniteCohom.of_isZero k hZ, ?_⟩
      exact (congrArg (Int.cast : ℤ → ℚ) (eulerChar_of_isZero k hZ)).trans
        (by simp [completeSym_zero_var])
  | @succ m K E L hLast i p hip hS hK ih =>
    intro T m₀ b hEval
    have hstep : ∀ j ≤ b,
        HasFiniteCohom k X
          (((_root_.SheafOfModules.symmetricPower X.sheaf j).obj K.obj ⊗
            (_root_.SheafOfModules.symmetricPower X.sheaf (b - j)).obj (L (Fin.last m)).obj) ⊗
            T.obj) ∧
        (eulerChar k
          (((_root_.SheafOfModules.symmetricPower X.sheaf j).obj K.obj ⊗
            (_root_.SheafOfModules.symmetricPower X.sheaf (b - j)).obj (L (Fin.last m)).obj) ⊗
            T.obj) : ℚ) =
          I (completeSym (fun a ↦ u a.castSucc) j * (u (Fin.last m) ^ (b - j) * m₀)) := by
      intro j hj
      let Tj : FiniteLocallyFreeSheaf X := bnTensPow (L (Fin.last m)) (b - j) ⊗ T
      have hEval_j : ∀ e : Fin m → ℕ, (∑ a : Fin m, e a) = j →
          HasFiniteCohom k X ((tensorProdPow (fun a ↦ L a.castSucc) e).obj ⊗ Tj.obj) ∧
            (eulerChar k ((tensorProdPow (fun a ↦ L a.castSucc) e).obj ⊗ Tj.obj) : ℚ) =
              I ((∏ a : Fin m, u a.castSucc ^ e a) * (u (Fin.last m) ^ (b - j) * m₀)) := by
        intro e he
        let e' : Fin (m + 1) → ℕ := Fin.snoc e (b - j)
        have hsum : (∑ a : Fin (m + 1), e' a) = b := by
          rw [Fin.sum_univ_castSucc]
          simp only [e', Fin.snoc_castSucc, Fin.snoc_last, he]
          omega
        have hbase := hEval e' hsum
        let eHead : (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ e' a.castSucc)).obj ≅
            (tensorProdPow (fun a ↦ L a.castSucc) e).obj :=
          tensorProdPowCongr (fun _ ↦ Iso.refl _) (fun a ↦ by simp [e'])
        let eTail : (bnTensPow (L (Fin.last m)) (e' (Fin.last m))).obj ≅
            (bnTensPow (L (Fin.last m)) (b - j)).obj :=
          eqToIso (by simp [e'])
        let eIso : (tensorProdPow L e').obj ⊗ T.obj ≅
            (tensorProdPow (fun a ↦ L a.castSucc) e).obj ⊗ Tj.obj :=
          ((eHead ⊗ᵢ eTail) ⊗ᵢ Iso.refl T.obj) ≪≫ α_ _ _ _
        refine ⟨HasFiniteCohom.of_iso k eIso hbase.1, ?_⟩
        refine (congrArg (Int.cast : ℤ → ℚ) (eulerChar_congr k eIso).symm).trans (hbase.2.trans ?_)
        congr 1
        rw [Fin.prod_univ_castSucc]
        simp only [e', Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
      obtain ⟨hfinK, hchiK⟩ :=
        ih (fun a ↦ u a.castSucc) Tj (u (Fin.last m) ^ (b - j) * m₀) j hEval_j
      let eSym : ((_root_.SheafOfModules.symmetricPower X.sheaf j).obj K.obj) ⊗ Tj.obj ≅
          ((_root_.SheafOfModules.symmetricPower X.sheaf j).obj K.obj ⊗
            (_root_.SheafOfModules.symmetricPower X.sheaf (b - j)).obj (L (Fin.last m)).obj) ⊗
            T.obj :=
        (α_ _ _ _).symm ≪≫
          ((Iso.refl _ ⊗ᵢ (symmetricPowerIsoTensorPow (L (Fin.last m)) hLast (b - j)).symm) ⊗ᵢ
            Iso.refl T.obj)
      refine ⟨HasFiniteCohom.of_iso k eSym hfinK, ?_⟩
      exact (congrArg (Int.cast : ℤ → ℚ) (eulerChar_congr k eSym).symm).trans hchiK
    obtain ⟨hfinE, hchiE⟩ :=
      hasFiniteCohom_and_eulerChar_symmetricPower_of_invertible_quot k X hLast hS T.obj b
        (fun j hj ↦ (hstep j hj).1)
    refine ⟨hfinE, ?_⟩
    rw [hchiE, Int.cast_sum, completeSym_succ_last, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [(hstep j hj').2, mul_assoc]

/-- Repeated direct sum `B^{⊕ v}` defined recursively on `v : ℕ`. -/
@[expose] def bundlePow (B : FiniteLocallyFreeSheaf X) : ℕ → FiniteLocallyFreeSheaf X
  | 0 => FiniteLocallyFreeSheaf.free X PEmpty
  | v + 1 => bundlePow B v ⊞ B

/-- `bundlePow B 0` is the zero vector bundle. -/
@[simp]
lemma bundlePow_zero (B : FiniteLocallyFreeSheaf X) :
    bundlePow B 0 = FiniteLocallyFreeSheaf.free X PEmpty :=
  rfl

/-- `bundlePow B (v + 1)` is `bundlePow B v ⊞ B`. -/
@[simp]
lemma bundlePow_succ (B : FiniteLocallyFreeSheaf X) (v : ℕ) :
    bundlePow B (v + 1) = (bundlePow B v ⊞ B) :=
  rfl

/-- `bundlePow B v` has rank `v * B.rank x` at every point `x`. -/
theorem rank_bundlePow (B : FiniteLocallyFreeSheaf X) (v : ℕ) (x : X) :
    (bundlePow B v).rank x = v * B.rank x := by
  induction v with
  | zero =>
    simp [FiniteLocallyFreeSheaf.rank_free_apply]
  | succ v ih =>
    rw [bundlePow_succ, FiniteLocallyFreeSheaf.rank_biprod_apply, ih, add_mul, one_mul]

/-- The `v`-fold biproduct `⨁_{Fin v} B.obj` is isomorphic to `(bundlePow B v).obj`. -/
def bundlePowIsoBiproduct (B : FiniteLocallyFreeSheaf X) :
    ∀ v : ℕ,
      have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
      (⨁ fun _ : Fin v ↦ B.obj) ≅ (bundlePow B v).obj
  | 0 =>
    have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
    have h1 : IsZero (⨁ fun _ : Fin 0 ↦ B.obj) :=
      (Limits.IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun i ↦ Fin.elim0 i)
    have h2 : IsZero (bundlePow B 0).obj :=
      isZero_of_forall_rank_eq_zero _ fun x ↦ by simp [FiniteLocallyFreeSheaf.rank_free_apply]
    h1.iso h2
  | v + 1 =>
    have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
    let L : (⨁ fun _ : Fin (v + 1) ↦ B.obj) ⟶ (⨁ fun _ : Fin v ↦ B.obj) :=
      biproduct.lift fun i : Fin v ↦ biproduct.π (fun _ : Fin (v + 1) ↦ B.obj) i.castSucc
    let R : (⨁ fun _ : Fin (v + 1) ↦ B.obj) ⟶ B.obj :=
      biproduct.π (fun _ : Fin (v + 1) ↦ B.obj) (Fin.last v)
    let D₁ : (⨁ fun _ : Fin v ↦ B.obj) ⟶ (⨁ fun _ : Fin (v + 1) ↦ B.obj) :=
      biproduct.desc fun i : Fin v ↦ biproduct.ι (fun _ : Fin (v + 1) ↦ B.obj) i.castSucc
    let D₂ : B.obj ⟶ (⨁ fun _ : Fin (v + 1) ↦ B.obj) :=
      biproduct.ι (fun _ : Fin (v + 1) ↦ B.obj) (Fin.last v)
    let f : (⨁ fun _ : Fin (v + 1) ↦ B.obj) ⟶ (⨁ fun _ : Fin v ↦ B.obj) ⊞ B.obj :=
      biprod.lift L R
    let g : (⨁ fun _ : Fin v ↦ B.obj) ⊞ B.obj ⟶ (⨁ fun _ : Fin (v + 1) ↦ B.obj) :=
      biprod.desc D₁ D₂
    have hD₁_last : D₁ ≫ biproduct.π (fun _ : Fin (v + 1) ↦ B.obj) (Fin.last v) = 0 := by
      refine biproduct.hom_ext' _ _ fun k ↦ ?_
      simp [D₁, Fin.castSucc_ne_last]
    have hD₁_cast : ∀ l : Fin v,
        D₁ ≫ biproduct.π (fun _ : Fin (v + 1) ↦ B.obj) l.castSucc =
          biproduct.π (fun _ : Fin v ↦ B.obj) l := by
      intro l
      refine biproduct.hom_ext' _ _ fun k ↦ ?_
      by_cases hkl : k = l
      · subst hkl; simp [D₁]
      · have hne : k.castSucc ≠ l.castSucc := fun h ↦ hkl (Fin.castSucc_inj.mp h)
        simp [D₁, hkl, hne]
    have hfg : f ≫ g = 𝟙 _ := by
      refine biproduct.hom_ext _ _ fun j ↦ ?_
      rw [show f ≫ g = L ≫ D₁ + R ≫ D₂ from by simp [f, g, biprod.lift_desc]]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.id_comp]
      refine Fin.lastCases ?_ ?_ j
      · rw [hD₁_last, comp_zero, zero_add]
        simp [R, D₂]
      · intro l
        rw [hD₁_cast l]
        have hne : Fin.last v ≠ l.castSucc := (Fin.castSucc_ne_last l).symm
        simp [L, R, D₂, hne]
    have hgf : g ≫ f = 𝟙 _ := by
      refine biprod.hom_ext' _ _ ?_ ?_
      · refine biproduct.hom_ext' _ _ fun j ↦ ?_
        refine biprod.hom_ext _ _ ?_ ?_
        · refine biproduct.hom_ext _ _ fun l ↦ ?_
          by_cases hjl : j = l
          · subst hjl; simp [f, g, L, D₁]
          · have hne : j.castSucc ≠ l.castSucc := fun h ↦ hjl (Fin.castSucc_inj.mp h)
            simp [f, g, L, D₁, hjl, hne]
        · simp [f, g, R, D₁, Fin.castSucc_ne_last]
      · refine biprod.hom_ext _ _ ?_ ?_
        · refine biproduct.hom_ext _ _ fun l ↦ ?_
          have hne : Fin.last v ≠ l.castSucc := (Fin.castSucc_ne_last l).symm
          simp [f, g, L, D₂, hne]
        · simp [f, g, R, D₂]
    let eSplit : (⨁ fun _ : Fin (v + 1) ↦ B.obj) ≅ (⨁ fun _ : Fin v ↦ B.obj) ⊞ B.obj :=
      ⟨f, g, hfg, hgf⟩
    have : PreservesBinaryBiproducts
        (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)) :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    let eObj : (bundlePow B v).obj ⊞ B.obj ≅ (bundlePow B v ⊞ B).obj :=
      ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod (bundlePow B v) B).symm
    eSplit ≪≫ biprod.mapIso (bundlePowIsoBiproduct B v) (Iso.refl B.obj) ≪≫ eObj

/-- Line-bundle filtration on a binary extension `0 → A → B → C → 0` when `C` is filtered. -/
private theorem hasLineBundleFiltration_of_shortExact_right_succ
    {A B C : FiniteLocallyFreeSheaf X}
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    {K L : FiniteLocallyFreeSheaf X} (_hL : ∀ x : X, L.rank x = 1)
    {j : K.obj ⟶ C.obj} {q : C.obj ⟶ L.obj} {hjq : j ≫ q = 0}
    (hSC : (ShortComplex.mk j q hjq).ShortExact) :
    ∃ (M : FiniteLocallyFreeSheaf X) (i₁ : A.obj ⟶ M.obj) (p₁ : M.obj ⟶ K.obj)
      (hi₁p₁ : i₁ ≫ p₁ = 0) (i₂ : M.obj ⟶ B.obj) (hi₂pq : i₂ ≫ (p ≫ q) = 0),
      (ShortComplex.mk i₁ p₁ hi₁p₁).ShortExact ∧
      (ShortComplex.mk i₂ (p ≫ q) hi₂pq).ShortExact := by
  have : Epi p := hS.epi_g
  have : Epi q := hSC.epi_g
  have : Epi (p ≫ q) := epi_comp p q
  let M : FiniteLocallyFreeSheaf X :=
    ⟨kernel (p ≫ q), isFiniteLocallyFree_kernel_of_epi (E := B) (F := L) (p ≫ q)⟩
  have hSM : (ShortComplex.mk (kernel.ι (p ≫ q)) (p ≫ q) (kernel.condition (p ≫ q))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (p ≫ q))
      (inferInstanceAs (Mono (kernel.ι (p ≫ q)))) inferInstance
  have hi_comp : i ≫ (p ≫ q) = 0 := by rw [reassoc_of% hip, zero_comp]
  let i₁ : A.obj ⟶ M.obj := kernel.lift (p ≫ q) i hi_comp
  have hpM_zero : (kernel.ι (p ≫ q) ≫ p) ≫ q = 0 := by
    rw [Category.assoc, kernel.condition]
  let p₁ : M.obj ⟶ K.obj := hSC.fIsKernel.lift (KernelFork.ofι (kernel.ι (p ≫ q) ≫ p) hpM_zero)
  have hp₁_fac : p₁ ≫ j = kernel.ι (p ≫ q) ≫ p :=
    hSC.fIsKernel.fac (KernelFork.ofι (kernel.ι (p ≫ q) ≫ p) hpM_zero) WalkingParallelPair.zero
  have hi₁p₁ : i₁ ≫ p₁ = 0 := by
    have : Mono j := hSC.mono_f
    rw [← cancel_mono j, Category.assoc, hp₁_fac, kernel.lift_ι_assoc, hip, zero_comp]
  refine ⟨M, i₁, p₁, hi₁p₁, kernel.ι (p ≫ q), kernel.condition (p ≫ q), ?_, hSM⟩
  refine shortExact_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨U, hxU, hU, _⟩ := exists_affineOpen_basis B x
  refine ⟨U, hxU, hU, ?_⟩
  have hSU := shortExact_sectionsFunctor_of_shortExact hU hS
  have hSCU := shortExact_sectionsFunctor_of_shortExact hU hSC
  have hSMU := shortExact_sectionsFunctor_of_shortExact hU hSM
  have hmono_iU : Function.Injective ((sectionsFunctor U).map i).hom :=
    (ModuleCat.mono_iff_injective _).mp hSU.mono_f
  have hmono_jU : Function.Injective ((sectionsFunctor U).map j).hom :=
    (ModuleCat.mono_iff_injective _).mp hSCU.mono_f
  have hmono_kU : Function.Injective ((sectionsFunctor U).map (kernel.ι (p ≫ q))).hom :=
    (ModuleCat.mono_iff_injective _).mp hSMU.mono_f
  have hepi_pU : Function.Surjective ((sectionsFunctor U).map p).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSU.epi_g
  have hi₁_fac : (sectionsFunctor U).map i₁ ≫ (sectionsFunctor U).map (kernel.ι (p ≫ q)) =
      (sectionsFunctor U).map i := by
    rw [← Functor.map_comp, kernel.lift_ι]
  have hp₁_facU : (sectionsFunctor U).map p₁ ≫ (sectionsFunctor U).map j =
      (sectionsFunctor U).map (kernel.ι (p ≫ q)) ≫ (sectionsFunctor U).map p := by
    rw [← Functor.map_comp, hp₁_fac, Functor.map_comp]
  have hmono_i₁ : Mono ((sectionsFunctor U).map i₁) := by
    rw [ModuleCat.mono_iff_injective]
    intro a₁ a₂ ha
    apply hmono_iU
    have h1 := ConcreteCategory.congr_hom hi₁_fac a₁
    have h2 := ConcreteCategory.congr_hom hi₁_fac a₂
    change ((sectionsFunctor U).map (kernel.ι (p ≫ q))) (((sectionsFunctor U).map i₁) a₁) =
      ((sectionsFunctor U).map i) a₁ at h1
    change ((sectionsFunctor U).map (kernel.ι (p ≫ q))) (((sectionsFunctor U).map i₁) a₂) =
      ((sectionsFunctor U).map i) a₂ at h2
    rw [← h1, ← h2, ha]
  have hepi_p₁ : Epi ((sectionsFunctor U).map p₁) := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨b, hb⟩ := hepi_pU (((sectionsFunctor U).map j) y)
    have hbpq : ((sectionsFunctor U).map (p ≫ q)) b = 0 := by
      have hcomp := ConcreteCategory.congr_hom ((sectionsFunctor U).map_comp p q) b
      have hcomp2 := ConcreteCategory.congr_hom
        ((sectionsFunctor U).map_comp j q ▸ congrArg (sectionsFunctor U).map hjq) y
      change ((sectionsFunctor U).map (p ≫ q)) b =
        ((sectionsFunctor U).map q) (((sectionsFunctor U).map p) b) at hcomp
      change ((sectionsFunctor U).map q) (((sectionsFunctor U).map j) y) = 0 at hcomp2
      rw [hcomp, hb, hcomp2]
    obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSMU.exact b hbpq
    change ((sectionsFunctor U).map (kernel.ι (p ≫ q))) m = b at hm
    refine ⟨m, hmono_jU ?_⟩
    have hpm := ConcreteCategory.congr_hom hp₁_facU m
    change ((sectionsFunctor U).map j) (((sectionsFunctor U).map p₁) m) =
      ((sectionsFunctor U).map p) (((sectionsFunctor U).map (kernel.ι (p ≫ q))) m) at hpm
    rw [hpm, hm, hb]
  have hex : ((ShortComplex.mk i₁ p₁ hi₁p₁).map (sectionsFunctor U)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro m hm
    change ((sectionsFunctor U).map p₁) m = 0 at hm
    have hpm : ((sectionsFunctor U).map p)
        (((sectionsFunctor U).map (kernel.ι (p ≫ q))) m) = 0 := by
      have h1 := ConcreteCategory.congr_hom hp₁_facU m
      change ((sectionsFunctor U).map j) (((sectionsFunctor U).map p₁) m) =
        ((sectionsFunctor U).map p) (((sectionsFunctor U).map (kernel.ι (p ≫ q))) m) at h1
      rw [← h1, hm, map_zero]
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSU.exact _ hpm
    change ((sectionsFunctor U).map i) a = ((sectionsFunctor U).map (kernel.ι (p ≫ q))) m at ha
    refine ⟨a, hmono_kU ?_⟩
    have h1 := ConcreteCategory.congr_hom hi₁_fac a
    change ((sectionsFunctor U).map (kernel.ι (p ≫ q))) (((sectionsFunctor U).map i₁) a) =
      ((sectionsFunctor U).map i) a at h1
    change ((sectionsFunctor U).map (kernel.ι (p ≫ q))) (((sectionsFunctor U).map i₁) a) = _
    rw [h1, ha]
  exact ShortComplex.ShortExact.mk' hex hmono_i₁ hepi_p₁

/-- Extending a bundle `A` by a filtered bundle `C` shifts the exterior-power alternating sum by
`∑_{S ⊆ Fin r} (-1)^|S| AltSum(A, (∏_{a ∈ S} L_a) ⊗ T)`. -/
private theorem hasFiniteCohom_and_eulerChar_exteriorPower_altSum_of_extension
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))]
    {r : ℕ} {C : FiniteLocallyFreeSheaf X} {L : Fin r → FiniteLocallyFreeSheaf X}
    (hfilC : HasLineBundleFiltration r C L) :
    ∀ {N : ℕ} {A B : FiniteLocallyFreeSheaf X}
      (_ : ∀ x : X, A.rank x = N)
      {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj} {hip : i ≫ p = 0}
      (_ : (ShortComplex.mk i p hip).ShortExact)
      (T : FiniteLocallyFreeSheaf X),
      (∀ (S : Finset (Fin r)) (j : ℕ),
        HasFiniteCohom k X
          (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj A.obj) ⊗
            (tensorProdPow L (fun a ↦ if a ∈ S then 1 else 0) ⊗ T).obj)) →
      (∀ j : ℕ,
        HasFiniteCohom k X (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj B.obj) ⊗ T.obj)) ∧
      (∑ j ∈ Finset.range (N + r + 1),
        (-1 : ℤ) ^ j *
          eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj B.obj) ⊗ T.obj)) =
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℤ) ^ S.card *
            ∑ j ∈ Finset.range (N + 1),
              (-1 : ℤ) ^ j *
                eulerChar k
                  (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj A.obj) ⊗
                    (tensorProdPow L (fun a ↦ if a ∈ S then 1 else 0) ⊗ T).obj) := by
  induction hfilC with
  | zero C L hC =>
    intro N A B _ i p hip hS T hfin
    have hC0 : IsZero C.obj := isZero_of_forall_rank_eq_zero C hC
    have hiso : IsIso i := by
      have hp0 : p = 0 := hC0.eq_of_tgt p 0
      have hmono : Mono i := hS.mono_f
      have hepi : Epi i := by
        have hker : IsLimit (KernelFork.ofι i hip) := hS.fIsKernel
        have htop : p = 0 := hp0
        refine ⟨fun {Z} α β h ↦ ?_⟩
        have hfac : ∀ g : B.obj ⟶ Z, ∃ u : B.obj ⟶ A.obj, u ≫ i = 𝟙 B.obj := fun _ ↦
          ⟨hker.lift (KernelFork.ofι (𝟙 B.obj) (by rw [Category.id_comp, htop])),
            hker.fac (KernelFork.ofι (𝟙 B.obj) (by rw [Category.id_comp, htop]))
              WalkingParallelPair.zero⟩
        obtain ⟨u, hu⟩ := hfac α
        calc
          α = (u ≫ i) ≫ α := by rw [hu, Category.id_comp]
          _ = u ≫ (i ≫ β) := by rw [Category.assoc, h]
          _ = β := by rw [← Category.assoc, hu, Category.id_comp]
      exact isIso_of_mono_of_epi i
    let eAB : A.obj ≅ B.obj := asIso i
    have hfinA : ∀ j : ℕ,
        HasFiniteCohom k X (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj A.obj) ⊗ T.obj) :=
      fun j ↦ HasFiniteCohom.of_iso k (Iso.refl _ ⊗ᵢ λ_ T.obj) (hfin ∅ j)
    refine ⟨fun j ↦ HasFiniteCohom.of_iso k
        (((_root_.SheafOfModules.exteriorPower X.sheaf j).mapIso eAB) ⊗ᵢ Iso.refl T.obj)
        (hfinA j), ?_⟩
    simp only [Nat.add_zero, Finset.univ_eq_empty, Finset.powerset_empty, Finset.sum_singleton,
      Finset.card_empty, pow_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    exact eulerChar_congr k
      (((_root_.SheafOfModules.exteriorPower X.sheaf j).mapIso eAB.symm) ⊗ᵢ (λ_ T.obj).symm)
  | @succ r K C L hLast j q hjq hSC hK ih =>
    intro N A B hA i p hip hS T hfin
    obtain ⟨M, i₁, p₁, hi₁p₁, i₂, hi₂pq, hSM, hSB⟩ :=
      hasLineBundleFiltration_of_shortExact_right_succ hS hLast hSC
    have hfinNo : ∀ (S : Finset (Fin r)) (n : ℕ),
        HasFiniteCohom k X
          (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj A.obj) ⊗
            (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0) ⊗ T).obj) := by
      intro S n
      let S' : Finset (Fin (r + 1)) := S.map Fin.castSuccEmb
      have hnot : Fin.last r ∉ S' := by simp [S', Fin.castSucc_ne_last]
      let eHead : (tensorProdPow (fun a ↦ L a.castSucc)
            (fun a ↦ if a.castSucc ∈ S' then 1 else 0)).obj ≅
          (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0)).obj :=
        tensorProdPowCongr (fun _ ↦ Iso.refl _) (fun l ↦ by simp [S'])
      let eTail : (bnTensPow (L (Fin.last r)) (if Fin.last r ∈ S' then 1 else 0)).obj ≅
          𝟙_ X.Modules :=
        eqToIso (by simp [hnot])
      let eIso : (tensorProdPow L (fun a ↦ if a ∈ S' then 1 else 0) ⊗ T).obj ≅
          (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0) ⊗ T).obj :=
        ((eHead ⊗ᵢ eTail) ≪≫ ρ_ _) ⊗ᵢ Iso.refl T.obj
      exact HasFiniteCohom.of_iso k (Iso.refl _ ⊗ᵢ eIso) (hfin S' n)
    have hfinYes : ∀ (S : Finset (Fin r)) (n : ℕ),
        HasFiniteCohom k X
          (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj A.obj) ⊗
            (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0) ⊗
              (L (Fin.last r) ⊗ T)).obj) := by
      intro S n
      let S' : Finset (Fin (r + 1)) := insert (Fin.last r) (S.map Fin.castSuccEmb)
      let eHead : (tensorProdPow (fun a ↦ L a.castSucc)
            (fun a ↦ if a.castSucc ∈ S' then 1 else 0)).obj ≅
          (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0)).obj :=
        tensorProdPowCongr (fun _ ↦ Iso.refl _) (fun l ↦ by
          have hne : l.castSucc ≠ Fin.last r := Fin.castSucc_ne_last l
          simp [S', hne])
      let eTail : (bnTensPow (L (Fin.last r)) (if Fin.last r ∈ S' then 1 else 0)).obj ≅
          (L (Fin.last r)).obj :=
        eqToIso (by simp [S']) ≪≫ tensorPowOneIso (L (Fin.last r))
      let eIso : (tensorProdPow L (fun a ↦ if a ∈ S' then 1 else 0) ⊗ T).obj ≅
          (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0) ⊗
            (L (Fin.last r) ⊗ T)).obj :=
        ((eHead ⊗ᵢ eTail) ⊗ᵢ Iso.refl T.obj) ≪≫ α_ _ _ _
      exact HasFiniteCohom.of_iso k (Iso.refl _ ⊗ᵢ eIso) (hfin S' n)
    obtain ⟨hMfinNo, hMsumNo⟩ := ih hA hSM T hfinNo
    obtain ⟨hMfinYes, hMsumYes⟩ := ih hA hSM (L (Fin.last r) ⊗ T) hfinYes
    have hMrank : ∀ x : X, M.rank x = N + r := fun x ↦ by
      have h := rank_shortExact hSM x
      rw [hA x, hK.rank_eq x] at h
      exact h
    have hstep : ∀ n : ℕ,
        HasFiniteCohom k X
          (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj B.obj) ⊗ T.obj) ∧
        eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj B.obj) ⊗ T.obj) =
          eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj M.obj) ⊗ T.obj) +
          eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗
            (L (Fin.last r) ⊗ T).obj) := by
      intro n
      obtain ⟨q', hiq', hSq'⟩ := shortExact_exteriorPower_of_invertible_quot hLast hSB n
      have hqc : ∀ (F : FiniteLocallyFreeSheaf X) (d : ℕ),
          ((_root_.SheafOfModules.exteriorPower X.sheaf d).obj F.obj).IsQuasicoherent := fun F d ↦
        FiniteLocallyFreeSheaf.exteriorPower_obj_obj d F ▸
          ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj
            ((FiniteLocallyFreeSheaf.exteriorPower X d).obj F)).property
      have : ((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj M.obj).IsQuasicoherent :=
        hqc M (n + 1)
      have : ((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj B.obj).IsQuasicoherent :=
        hqc B (n + 1)
      let Cn : FiniteLocallyFreeSheaf X :=
        ⟨(_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj ⊗ (L (Fin.last r)).obj, by
          rw [← FiniteLocallyFreeSheaf.exteriorPower_obj_obj n M]
          exact (((FiniteLocallyFreeSheaf.exteriorPower X n).obj M) ⊗ L (Fin.last r)).property⟩
      have hST := shortExact_tensorRight_of_finiteLocallyFree (T := T.obj) Cn hSq'
      let eR : ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj ⊗
            (L (Fin.last r)).obj) ⊗ T.obj ≅
          ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗
            (L (Fin.last r) ⊗ T).obj :=
        α_ _ _ _
      have hfin1 := hMfinNo (n + 1)
      have hfin3 := HasFiniteCohom.of_iso k eR.symm (hMfinYes n)
      have hfin2 := HasFiniteCohom.of_shortExact_mid k hST hfin1 hfin3
      refine ⟨hfin2, ?_⟩
      have he : eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj B.obj) ⊗
            T.obj) =
          eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj M.obj) ⊗ T.obj) +
          eulerChar k ((((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗
            (L (Fin.last r)).obj) ⊗ T.obj) :=
        eulerChar_shortExact k hST hfin1 hfin2 hfin3
      exact he.trans (congrArg (eulerChar k _ + ·) (eulerChar_congr k eR))
    have hfinB0 : HasFiniteCohom k X
        (((_root_.SheafOfModules.exteriorPower X.sheaf 0).obj B.obj) ⊗ T.obj) :=
      HasFiniteCohom.of_iso k
        (((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app M.obj ≪≫
          ((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app B.obj).symm) ⊗ᵢ Iso.refl T.obj)
        (hMfinNo 0)
    have hchiB0 : eulerChar k
        (((_root_.SheafOfModules.exteriorPower X.sheaf 0).obj B.obj) ⊗ T.obj) =
        eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf 0).obj M.obj) ⊗ T.obj) :=
      eulerChar_congr k
        (((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app B.obj ≪≫
          ((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app M.obj).symm) ⊗ᵢ Iso.refl T.obj)
    refine ⟨fun n ↦ by cases n with | zero => exact hfinB0 | succ n => exact (hstep n).1, ?_⟩
    have hMtop : eulerChar k
        (((_root_.SheafOfModules.exteriorPower X.sheaf (N + r + 1)).obj M.obj) ⊗ T.obj) = 0 :=
      eulerChar_of_isZero k
        ((MonoidalCategory.tensorRight T.obj).map_isZero
          (isZero_exteriorPower_of_rank_lt M (N + r + 1) (fun x ↦ by rw [hMrank x]; omega)))
    have hlhs :
        ∑ n ∈ Finset.range (N + (r + 1) + 1),
          (-1 : ℤ) ^ n *
            eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj B.obj) ⊗ T.obj) =
        (∑ n ∈ Finset.range (N + r + 1),
          (-1 : ℤ) ^ n *
            eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗ T.obj)) -
        (∑ n ∈ Finset.range (N + r + 1),
          (-1 : ℤ) ^ n *
            eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗
              (L (Fin.last r) ⊗ T).obj)) := by
      have hr1 : N + (r + 1) + 1 = N + r + 1 + 1 := by omega
      rw [hr1, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, hchiB0]
      have hterm : ∀ n ∈ Finset.range (N + r + 1),
          (-1 : ℤ) ^ (n + 1) *
            eulerChar k
              (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj B.obj) ⊗ T.obj) =
          (-1 : ℤ) ^ (n + 1) *
            eulerChar k
              (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj M.obj) ⊗ T.obj) -
          (-1 : ℤ) ^ n *
            eulerChar k
              (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗
                (L (Fin.last r) ⊗ T).obj) := fun n _ ↦ by
        rw [(hstep n).2, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hsplit :
          (∑ n ∈ Finset.range (N + r + 1),
            (-1 : ℤ) ^ (n + 1) *
              eulerChar k
                (((_root_.SheafOfModules.exteriorPower X.sheaf (n + 1)).obj M.obj) ⊗ T.obj)) +
          eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf 0).obj M.obj) ⊗ T.obj) =
          ∑ n ∈ Finset.range (N + r + 1),
            (-1 : ℤ) ^ n *
              eulerChar k
                (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗ T.obj) := by
        have h1 := Finset.sum_range_succ'
          (fun n ↦ (-1 : ℤ) ^ n *
            eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗ T.obj))
          (N + r + 1)
        have h2 := Finset.sum_range_succ
          (fun n ↦ (-1 : ℤ) ^ n *
            eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M.obj) ⊗ T.obj))
          (N + r + 1)
        simp only [pow_zero, one_mul, hMtop, mul_zero, add_zero] at h1 h2
        omega
      omega
    rw [hlhs, hMsumNo, hMsumYes]
    let fS : Finset (Fin (r + 1)) → ℤ := fun S ↦
      (-1 : ℤ) ^ S.card *
        ∑ n ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ n *
            eulerChar k
              (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj A.obj) ⊗
                (tensorProdPow L (fun a ↦ if a ∈ S then 1 else 0) ⊗ T).obj)
    have hrhs_split :
        ∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powerset, fS S =
        (∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powerset.filter (fun S ↦ Fin.last r ∉ S),
          fS S) +
        (∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powerset.filter
            (fun S ↦ Fin.last r ∈ S), fS S) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun S ↦ Fin.last r ∈ S) fS).symm.trans
        (add_comm _ _)
    rw [hrhs_split, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_bij (fun S _ ↦ S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
      · intro S _; simp [Fin.castSucc_ne_last]
      · intro S₁ _ S₂ _ h; exact Finset.map_injective Fin.castSuccEmb h
      · intro S hS
        have hnot : Fin.last r ∉ S := (Finset.mem_filter.mp hS).2
        refine ⟨S.preimage Fin.castSucc (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
          Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [hnot]
        · intro l
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
          exact Finset.mem_preimage
      · intro S _
        dsimp only [fS]
        rw [Finset.card_map]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        congr 1
        let S' : Finset (Fin (r + 1)) := S.map Fin.castSuccEmb
        have hnot : Fin.last r ∉ S' := by simp [S', Fin.castSucc_ne_last]
        let eHead : (tensorProdPow (fun a ↦ L a.castSucc)
              (fun a ↦ if a.castSucc ∈ S' then 1 else 0)).obj ≅
            (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0)).obj :=
          tensorProdPowCongr (fun _ ↦ Iso.refl _) (fun l ↦ by simp [S'])
        let eTail : (bnTensPow (L (Fin.last r)) (if Fin.last r ∈ S' then 1 else 0)).obj ≅
            𝟙_ X.Modules :=
          eqToIso (by simp [hnot])
        let eIso : (tensorProdPow L (fun a ↦ if a ∈ S' then 1 else 0) ⊗ T).obj ≅
            (tensorProdPow (fun a ↦ L a.castSucc)
              (fun a ↦ if a ∈ S then 1 else 0) ⊗ T).obj :=
          ((eHead ⊗ᵢ eTail) ≪≫ ρ_ _) ⊗ᵢ Iso.refl T.obj
        exact eulerChar_congr k (Iso.refl _ ⊗ᵢ eIso.symm)
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ ↦ insert (Fin.last r) (S.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
      · intro S _; simp
      · intro S₁ _ S₂ _ h
        have h1 : Fin.last r ∉ S₁.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        have h2 : Fin.last r ∉ S₂.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        have heq : S₁.map Fin.castSuccEmb = S₂.map Fin.castSuccEmb := by
          have := congrArg (fun U ↦ U.erase (Fin.last r)) h
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        exact Finset.map_injective Fin.castSuccEmb heq
      · intro S hS
        have hmem : Fin.last r ∈ S := (Finset.mem_filter.mp hS).2
        refine ⟨(S.erase (Fin.last r)).preimage Fin.castSucc
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
          Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [hmem]
        · intro l
          have hne : l.castSucc ≠ Fin.last r := Fin.castSucc_ne_last l
          simp only [Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
            Fin.castSucc_inj, exists_eq_right]
          exact Finset.mem_preimage.trans (Finset.mem_erase.trans (and_iff_right hne))
      · intro S _
        dsimp only [fS]
        have hnot : Fin.last r ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, pow_succ]
        have hsum :
            (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
              eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj A.obj) ⊗
                (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0) ⊗
                  (L (Fin.last r) ⊗ T)).obj)) =
            ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
              eulerChar k (((_root_.SheafOfModules.exteriorPower X.sheaf n).obj A.obj) ⊗
                (tensorProdPow L (fun a ↦ if a ∈ insert (Fin.last r) (S.map Fin.castSuccEmb)
                  then 1 else 0) ⊗ T).obj) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          congr 1
          let S' : Finset (Fin (r + 1)) := insert (Fin.last r) (S.map Fin.castSuccEmb)
          let eHead : (tensorProdPow (fun a ↦ L a.castSucc)
                (fun a ↦ if a.castSucc ∈ S' then 1 else 0)).obj ≅
              (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0)).obj :=
            tensorProdPowCongr (fun _ ↦ Iso.refl _) (fun l ↦ by
              have hne : l.castSucc ≠ Fin.last r := Fin.castSucc_ne_last l
              simp [S', hne])
          let eTail : (bnTensPow (L (Fin.last r)) (if Fin.last r ∈ S' then 1 else 0)).obj ≅
              (L (Fin.last r)).obj :=
            eqToIso (by simp [S']) ≪≫ tensorPowOneIso (L (Fin.last r))
          let eIso : (tensorProdPow L (fun a ↦ if a ∈ S' then 1 else 0) ⊗ T).obj ≅
              (tensorProdPow (fun a ↦ L a.castSucc) (fun a ↦ if a ∈ S then 1 else 0) ⊗
                (L (Fin.last r) ⊗ T)).obj :=
            ((eHead ⊗ᵢ eTail) ⊗ᵢ Iso.refl T.obj) ≪≫ α_ _ _ _
          exact eulerChar_congr k (Iso.refl _ ⊗ᵢ eIso.symm)
        rw [hsum]
        ring

/-- **Binomial expansion of the exterior-power alternating sum of `B^{⊕ v}`.**
If `B` has a line-bundle filtration of length `r` by `L`, then the alternating sum
`∑_{j=0}^{v r} (-1)^j χ(⋀^j (B^{⊕ v}) ⊗ T)` equals
`∑_{b : Fin r → Fin (v+1)} (∏ i, (-1)^{b i} C(v, b i)) χ((∏ i, L_i^{⊗ b i}) ⊗ T)`. -/
theorem hasFiniteCohom_and_eulerChar_exteriorPower_altSum_bundlePow
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))]
    {r : ℕ} {B : FiniteLocallyFreeSheaf X} {L : Fin r → FiniteLocallyFreeSheaf X}
    (hfil : HasLineBundleFiltration r B L) :
    ∀ (v : ℕ) (T : FiniteLocallyFreeSheaf X),
      (∀ b : Fin r → Fin (v + 1),
        HasFiniteCohom k X ((tensorProdPow L (fun i ↦ (b i).1)).obj ⊗ T.obj)) →
      (∀ j : ℕ,
        HasFiniteCohom k X
          (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj (bundlePow B v).obj) ⊗ T.obj)) ∧
      (∑ j ∈ Finset.range (v * r + 1),
        (-1 : ℤ) ^ j *
          eulerChar k
            (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj (bundlePow B v).obj) ⊗ T.obj)) =
        ∑ b : Fin r → Fin (v + 1),
          (∏ i : Fin r, (-1 : ℤ) ^ (b i).1 * (v.choose (b i).1 : ℤ)) *
            eulerChar k ((tensorProdPow L (fun i ↦ (b i).1)).obj ⊗ T.obj) := by
  intro v
  induction v with
  | zero =>
    intro T hfin
    have h0 : HasFiniteCohom k X (𝟙_ X.Modules ⊗ T.obj) :=
      HasFiniteCohom.of_iso k (tensorProdPowZeroIso L ⊗ᵢ Iso.refl T.obj) (hfin fun _ ↦ 0)
    have hB0 : ∀ x : X, (bundlePow B 0).rank x = 0 := fun x ↦ by
      simp [FiniteLocallyFreeSheaf.rank_free_apply]
    refine ⟨fun j ↦ ?_, ?_⟩
    · cases j with
      | zero =>
        exact HasFiniteCohom.of_iso k
          (((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app _).symm ⊗ᵢ
            Iso.refl T.obj) h0
      | succ j =>
        exact HasFiniteCohom.of_isZero k
          ((MonoidalCategory.tensorRight T.obj).map_isZero
            (isZero_exteriorPower_of_rank_lt (bundlePow B 0) (j + 1)
              (fun x ↦ by rw [hB0 x]; omega)))
    · simp only [zero_mul, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      have huniq : (Finset.univ : Finset (Fin r → Fin 1)) = {fun _ ↦ 0} := by
        ext b; simp [funext_iff, Fin.eq_zero]
      rw [huniq, Finset.sum_singleton]
      simp only [Fin.val_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Finset.prod_const_one, one_mul]
      exact eulerChar_congr k
        (((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app _ ≪≫
          (tensorProdPowZeroIso L).symm) ⊗ᵢ Iso.refl T.obj)
  | succ v ih =>
    intro T hfin
    let ιFLF := ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)
    have hS_biprod : (ShortComplex.mk
        (ιFLF.map (biprod.inl : bundlePow B v ⟶ bundlePow B v ⊞ B))
        (ιFLF.map (biprod.snd : bundlePow B v ⊞ B ⟶ B))
        (by rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero])).ShortExact := by
      let eBip : (bundlePow B v).obj ⊞ B.obj ≅ (bundlePow B v ⊞ B).obj :=
        { hom := biprod.desc (ιFLF.map biprod.inl) (ιFLF.map biprod.inr)
          inv := biprod.lift (ιFLF.map biprod.fst) (ιFLF.map biprod.snd)
          hom_inv_id := by
            refine biprod.hom_ext' _ _ ?_ ?_
            · refine biprod.hom_ext _ _ ?_ ?_
              · simp [← CategoryTheory.Functor.map_comp]; rfl
              · simp [← CategoryTheory.Functor.map_comp]
            · refine biprod.hom_ext _ _ ?_ ?_
              · simp [← CategoryTheory.Functor.map_comp]
              · simp [← CategoryTheory.Functor.map_comp]; rfl
          inv_hom_id := by
            rw [biprod.lift_desc, ← CategoryTheory.Functor.map_comp,
              ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_add,
              biprod.total, CategoryTheory.Functor.map_id]
            rfl }
      have hstd : (ShortComplex.mk
          (biprod.inl : (bundlePow B v).obj ⟶ (bundlePow B v).obj ⊞ B.obj)
          (biprod.snd : (bundlePow B v).obj ⊞ B.obj ⟶ B.obj)
          biprod.inl_snd).ShortExact :=
        ShortComplex.Splitting.shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)
      refine ShortComplex.shortExact_of_iso ?_ hstd
      refine ShortComplex.isoMk (Iso.refl _) eBip (Iso.refl _) ?_ ?_
      · dsimp only [Iso.refl_hom]
        rw [Category.id_comp]
        exact (biprod.inl_desc _ _).symm
      · dsimp only [Iso.refl_hom]
        rw [Category.comp_id]
        refine biprod.hom_ext' _ _ ?_ ?_
        · simp [eBip, ← CategoryTheory.Functor.map_comp]
        · simp [eBip, ← CategoryTheory.Functor.map_comp]; rfl
    have hfinS : ∀ S : Finset (Fin r),
        ∀ b : Fin r → Fin (v + 1),
          HasFiniteCohom k X ((tensorProdPow L (fun i ↦ (b i).1)).obj ⊗
            (tensorProdPow L (fun i ↦ if i ∈ S then 1 else 0) ⊗ T).obj) := by
      intro S b
      let b' : Fin r → Fin (v + 2) := fun i ↦
        ⟨(b i).1 + if i ∈ S then 1 else 0, by split_ifs <;> omega⟩
      let eIso : (tensorProdPow L (fun i ↦ (b' i).1)).obj ⊗ T.obj ≅
          (tensorProdPow L (fun i ↦ (b i).1)).obj ⊗
            (tensorProdPow L (fun i ↦ if i ∈ S then 1 else 0) ⊗ T).obj :=
        ((tensorProdPowAddIso L (fun i ↦ (b i).1)
            (fun i ↦ if i ∈ S then 1 else 0)).symm ⊗ᵢ Iso.refl T.obj) ≪≫ α_ _ _ _
      exact HasFiniteCohom.of_iso k eIso (hfin b')
    have hihS : ∀ S : Finset (Fin r),
        (∀ j : ℕ, HasFiniteCohom k X
          (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj (bundlePow B v).obj) ⊗
            (tensorProdPow L (fun i ↦ if i ∈ S then 1 else 0) ⊗ T).obj)) ∧
        (∑ j ∈ Finset.range (v * r + 1), (-1 : ℤ) ^ j *
          eulerChar k
            (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj (bundlePow B v).obj) ⊗
              (tensorProdPow L (fun i ↦ if i ∈ S then 1 else 0) ⊗ T).obj)) =
          ∑ b : Fin r → Fin (v + 1),
            (∏ i : Fin r, (-1 : ℤ) ^ (b i).1 * (v.choose (b i).1 : ℤ)) *
              eulerChar k ((tensorProdPow L (fun i ↦ (b i).1 + if i ∈ S then 1 else 0)).obj ⊗
                T.obj) := by
      intro S
      obtain ⟨h1, h2⟩ :=
        ih (tensorProdPow L (fun i ↦ if i ∈ S then 1 else 0) ⊗ T) (hfinS S)
      refine ⟨h1, h2.trans (Finset.sum_congr rfl fun b _ ↦ ?_)⟩
      congr 1
      let eIso : (tensorProdPow L (fun i ↦ (b i).1)).obj ⊗
            (tensorProdPow L (fun i ↦ if i ∈ S then 1 else 0) ⊗ T).obj ≅
          (tensorProdPow L (fun i ↦ (b i).1 + if i ∈ S then 1 else 0)).obj ⊗ T.obj :=
        (α_ _ _ _).symm ≪≫
          (tensorProdPowAddIso L (fun i ↦ (b i).1) (fun i ↦ if i ∈ S then 1 else 0) ⊗ᵢ
            Iso.refl T.obj)
      exact eulerChar_congr k eIso
    have hrankBv : ∀ x : X, (bundlePow B v).rank x = v * r := fun x ↦ by
      rw [rank_bundlePow, hfil.rank_eq x]
    obtain ⟨hfinNext, hsumNext⟩ :=
      hasFiniteCohom_and_eulerChar_exteriorPower_altSum_of_extension k hfil hrankBv hS_biprod T
        (fun S j ↦ (hihS S).1 j)
    refine ⟨hfinNext, ?_⟩
    have hmul_eq : (v + 1) * r + 1 = v * r + r + 1 := by ring
    rw [hmul_eq]
    refine hsumNext.trans ?_
    have hrewrite :
        (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℤ) ^ S.card *
            ∑ j ∈ Finset.range (v * r + 1), (-1 : ℤ) ^ j *
              eulerChar k
                (((_root_.SheafOfModules.exteriorPower X.sheaf j).obj (bundlePow B v).obj) ⊗
                  (tensorProdPow L (fun i ↦ if i ∈ S then 1 else 0) ⊗ T).obj)) =
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          ∑ b : Fin r → Fin (v + 1),
            (∏ i : Fin r, (-1 : ℤ) ^ ((b i).1 + if i ∈ S then 1 else 0) *
                (v.choose (b i).1 : ℤ)) *
              eulerChar k ((tensorProdPow L (fun i ↦ (b i).1 + if i ∈ S then 1 else 0)).obj ⊗
                T.obj) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [(hihS S).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc]
      congr 1
      have hcard : (-1 : ℤ) ^ S.card =
          ∏ i : Fin r, (-1 : ℤ) ^ (if i ∈ S then 1 else 0) := by
        rw [Finset.prod_pow_eq_pow_sum]
        simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [pow_add]
      ring
    rw [hrewrite]
    have h1d : ∀ (h : ℕ → ℤ),
        (∑ c : Fin (v + 1), (-1 : ℤ) ^ c.1 * (v.choose c.1 : ℤ) * h c.1) +
        (∑ c : Fin (v + 1), (-1 : ℤ) ^ (c.1 + 1) * (v.choose c.1 : ℤ) * h (c.1 + 1)) =
        ∑ c' : Fin (v + 2), (-1 : ℤ) ^ c'.1 * ((v + 1).choose c'.1 : ℤ) * h c'.1 := by
      intro h
      rw [Fin.sum_univ_succ (n := v + 1)
        (f := fun c' : Fin (v + 2) ↦ (-1 : ℤ) ^ c'.1 * ((v + 1).choose c'.1 : ℤ) * h c'.1)]
      rw [Fin.sum_univ_succ (n := v)
        (f := fun c : Fin (v + 1) ↦ (-1 : ℤ) ^ c.1 * (v.choose c.1 : ℤ) * h c.1)]
      rw [Fin.sum_univ_castSucc (n := v)
        (f := fun c : Fin (v + 1) ↦ (-1 : ℤ) ^ (c.1 + 1) * (v.choose c.1 : ℤ) * h (c.1 + 1))]
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      rw [Fin.sum_univ_castSucc (n := v)
        (f := fun c : Fin (v + 1) ↦
          (-1 : ℤ) ^ (c.1 + 1) * ((v + 1).choose (c.1 + 1) : ℤ) * h (c.1 + 1))]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.choose_zero_right, Nat.choose_self]
      have hmid :
          (∑ j : Fin v, (-1 : ℤ) ^ (j.1 + 1) * (v.choose (j.1 + 1) : ℤ) * h (j.1 + 1)) +
          (∑ j : Fin v, (-1 : ℤ) ^ (j.1 + 1) * (v.choose j.1 : ℤ) * h (j.1 + 1)) =
          ∑ j : Fin v,
            (-1 : ℤ) ^ (j.1 + 1) * ((v + 1).choose (j.1 + 1) : ℤ) * h (j.1 + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ v j.1, Nat.cast_add]
        ring
      linarith
    have hregroup : ∀ (m : ℕ) (g : (Fin m → ℕ) → ℤ),
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          ∑ b : Fin m → Fin (v + 1),
            (∏ i : Fin m, (-1 : ℤ) ^ ((b i).1 + if i ∈ S then 1 else 0) *
                (v.choose (b i).1 : ℤ)) *
              g (fun i ↦ (b i).1 + if i ∈ S then 1 else 0)) =
        ∑ b' : Fin m → Fin (v + 2),
          (∏ i : Fin m, (-1 : ℤ) ^ (b' i).1 * ((v + 1).choose (b' i).1 : ℤ)) *
            g (fun i ↦ (b' i).1) := by
      intro m
      induction m with
      | zero =>
        intro g
        have h1 : (Finset.univ : Finset (Fin 0 → Fin (v + 1))) = {Fin.elim0} := by
          ext x; simp [funext_iff]
        have h2 : (Finset.univ : Finset (Fin 0 → Fin (v + 2))) = {Fin.elim0} := by
          ext x; simp [funext_iff]
        simp only [Finset.univ_eq_empty, Finset.powerset_empty, Finset.sum_singleton, h1, h2,
          Finset.prod_empty, one_mul]
        congr 1; funext i; exact Fin.elim0 i
      | succ m ihm =>
        intro g
        let F : Finset (Fin (m + 1)) → ℤ := fun S ↦
          ∑ b : Fin (m + 1) → Fin (v + 1),
            (∏ i : Fin (m + 1), (-1 : ℤ) ^ ((b i).1 + if i ∈ S then 1 else 0) *
                (v.choose (b i).1 : ℤ)) *
              g (fun i ↦ (b i).1 + if i ∈ S then 1 else 0)
        have hsplit :
            (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset, F S) =
            (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter
                (fun S ↦ Fin.last m ∉ S), F S) +
            (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter
                (fun S ↦ Fin.last m ∈ S), F S) :=
          (Finset.sum_filter_add_sum_filter_not _ (fun S ↦ Fin.last m ∈ S) F).symm.trans
            (add_comm _ _)
        let snocE₁ : (Fin m → Fin (v + 1)) × Fin (v + 1) ≃ (Fin (m + 1) → Fin (v + 1)) :=
          ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last m)),
           fun ⟨a, c⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp),
           fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i⟩
        let snocE₂ : (Fin m → Fin (v + 2)) × Fin (v + 2) ≃ (Fin (m + 1) → Fin (v + 2)) :=
          ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last m)),
           fun ⟨a, c⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp),
           fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i⟩
        have hno :
            (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter
                (fun S ↦ Fin.last m ∉ S), F S) =
            ∑ c : Fin (v + 1), (-1 : ℤ) ^ c.1 * (v.choose c.1 : ℤ) *
              ∑ b' : Fin m → Fin (v + 2),
                (∏ i : Fin m, (-1 : ℤ) ^ (b' i).1 * ((v + 1).choose (b' i).1 : ℤ)) *
                  g (Fin.snoc (fun i ↦ (b' i).1) c.1) := by
          have hbij :
              (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter
                  (fun S ↦ Fin.last m ∉ S), F S) =
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, F (S.map Fin.castSuccEmb) := by
            symm
            refine Finset.sum_bij (fun S _ ↦ S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
            · intro S _; simp [Fin.castSucc_ne_last]
            · intro S₁ _ S₂ _ h; exact Finset.map_injective Fin.castSuccEmb h
            · intro S hS
              have hnot := (Finset.mem_filter.mp hS).2
              refine ⟨S.preimage Fin.castSucc (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
                Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
              ext a; refine Fin.lastCases ?_ ?_ a
              · simp [hnot]
              · intro j
                simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
                  exists_eq_right]
                exact Finset.mem_preimage
            · intro _ _; rfl
          rw [hbij]
          have hterm : ∀ S ∈ (Finset.univ : Finset (Fin m)).powerset,
              F (S.map Fin.castSuccEmb) =
              ∑ c : Fin (v + 1), (-1 : ℤ) ^ c.1 * (v.choose c.1 : ℤ) *
                ∑ b : Fin m → Fin (v + 1),
                  (∏ i : Fin m, (-1 : ℤ) ^ ((b i).1 + if i ∈ S then 1 else 0) *
                      (v.choose (b i).1 : ℤ)) *
                    g (Fin.snoc (fun i ↦ (b i).1 + if i ∈ S then 1 else 0) c.1) := by
            intro S _
            dsimp only [F]
            rw [← Equiv.sum_comp snocE₁, Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
            rw [Fin.prod_univ_castSucc]
            have hfun : (fun i : Fin (m + 1) ↦
                (snocE₁ (b, c) i).1 + if i ∈ S.map Fin.castSuccEmb then 1 else 0) =
                Fin.snoc (fun i : Fin m ↦ (b i).1 + if i ∈ S then 1 else 0) c.1 := by
              funext i
              refine Fin.lastCases ?_ ?_ i
              · simp [snocE₁, hnot]
              · intro j; simp [snocE₁]
            rw [hfun]
            simp only [snocE₁, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
              Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, hnot,
              ite_false, add_zero]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.mul_sum, ihm (fun e ↦ g (Fin.snoc e c.1))]
        have hyes :
            (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter
                (fun S ↦ Fin.last m ∈ S), F S) =
            ∑ c : Fin (v + 1), (-1 : ℤ) ^ (c.1 + 1) * (v.choose c.1 : ℤ) *
              ∑ b' : Fin m → Fin (v + 2),
                (∏ i : Fin m, (-1 : ℤ) ^ (b' i).1 * ((v + 1).choose (b' i).1 : ℤ)) *
                  g (Fin.snoc (fun i ↦ (b' i).1) (c.1 + 1)) := by
          have hbij :
              (∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter
                  (fun S ↦ Fin.last m ∈ S), F S) =
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
                F (insert (Fin.last m) (S.map Fin.castSuccEmb)) := by
            symm
            refine Finset.sum_bij (fun S _ ↦ insert (Fin.last m) (S.map Fin.castSuccEmb))
              ?_ ?_ ?_ ?_
            · intro S _; simp
            · intro S₁ _ S₂ _ h
              have h1 : Fin.last m ∉ S₁.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
              have h2 : Fin.last m ∉ S₂.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
              have heq := congrArg (fun U ↦ U.erase (Fin.last m)) h
              simp only [Finset.erase_insert h1, Finset.erase_insert h2] at heq
              exact Finset.map_injective Fin.castSuccEmb heq
            · intro S hS
              have hmem := (Finset.mem_filter.mp hS).2
              refine ⟨(S.erase (Fin.last m)).preimage Fin.castSucc
                  (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
                Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
              ext a; refine Fin.lastCases ?_ ?_ a
              · simp [hmem]
              · intro j
                simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
                  Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
                exact Finset.mem_preimage.trans
                  (Finset.mem_erase.trans (and_iff_right (Fin.castSucc_ne_last j)))
            · intro _ _; rfl
          rw [hbij]
          have hterm : ∀ S ∈ (Finset.univ : Finset (Fin m)).powerset,
              F (insert (Fin.last m) (S.map Fin.castSuccEmb)) =
              ∑ c : Fin (v + 1), (-1 : ℤ) ^ (c.1 + 1) * (v.choose c.1 : ℤ) *
                ∑ b : Fin m → Fin (v + 1),
                  (∏ i : Fin m, (-1 : ℤ) ^ ((b i).1 + if i ∈ S then 1 else 0) *
                      (v.choose (b i).1 : ℤ)) *
                    g (Fin.snoc (fun i ↦ (b i).1 + if i ∈ S then 1 else 0) (c.1 + 1)) := by
            intro S _
            dsimp only [F]
            rw [← Equiv.sum_comp snocE₁, Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Fin.prod_univ_castSucc]
            have hfun : (fun i : Fin (m + 1) ↦ (snocE₁ (b, c) i).1 +
                  if i ∈ insert (Fin.last m) (S.map Fin.castSuccEmb) then 1 else 0) =
                Fin.snoc (fun i : Fin m ↦ (b i).1 + if i ∈ S then 1 else 0) (c.1 + 1) := by
              funext i; refine Fin.lastCases ?_ ?_ i
              · simp [snocE₁]
              · intro j; simp [snocE₁, Fin.castSucc_ne_last]
            rw [hfun]
            simp only [snocE₁, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
              Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
              Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, true_or, ite_true]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.mul_sum, ihm (fun e ↦ g (Fin.snoc e (c.1 + 1)))]
        rw [hsplit, hno, hyes, h1d (fun k ↦ ∑ b' : Fin m → Fin (v + 2),
          (∏ i : Fin m, (-1 : ℤ) ^ (b' i).1 * ((v + 1).choose (b' i).1 : ℤ)) *
            g (Fin.snoc (fun i ↦ (b' i).1) k)),
          ← Equiv.sum_comp snocE₂, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Fin.prod_univ_castSucc]
        have hfun : (fun i : Fin (m + 1) ↦ (snocE₂ (b', c') i).1) =
            Fin.snoc (fun i : Fin m ↦ (b' i).1) c'.1 := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp [snocE₂]
        rw [hfun]; simp only [snocE₂, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]; ring
    exact hregroup r (fun e ↦ eulerChar k ((tensorProdPow L e).obj ⊗ T.obj))

end BundleFiltration
end AlgebraicGeometry
