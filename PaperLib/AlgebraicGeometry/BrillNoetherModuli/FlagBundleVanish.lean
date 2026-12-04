/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DeterminantalLocus
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagBundleQuot
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Flag Bundle Locally Split Section and Pushforward Vanishing

Given a morphism `φ : E₀.dual ⟶ F₀` between finite locally free sheaves on a scheme `X`, where `E₀`
and `F₀` admit line-bundle filtrations `M : Fin e → InvertibleSheaf X` and
`N : Fin f → InvertibleSheaf X`, this module proves that if the determinantal kernel-dimension
ideal of `φ` at rank `p` is the unit ideal everywhere on `X` (`HasKerDimIdealTop φ p`), then the
pushed-forward Koszul polynomial vanishes in `K`-theoretic Euler characteristic:
`evalPolyEuler k X (baseFlagVal M N) (flagPushIter e f p (koszulFlagPoly e f p)) = 0`.

## Main declarations

* `HasKerDimIdealTop`: local unit-ideal condition on the rank-`p` determinantal kernel-dimension
  ideal of a morphism between finite locally free sheaves.
* `isLocallySplitSection_of_hasKerDimIdealTop`: local splitting of the pairing section
  `𝒪_Y ⟶ Q ⊗ π^* F₀` induced by a rank-`p` quotient `π^* E₀ ↠ Q` under `HasKerDimIdealTop φ p`.
* `evalFlagPush_koszul_eq_zero`: vanishing of the pushed-forward Koszul flag polynomial in
  `K`-theoretic Euler characteristic.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
open AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish

universe u

/-! ### Section 1: Exact-pairing local retraction and `HasKerDimIdealTop` -/

section LocalRetraction

/-- The determinantal kernel-dimension ideal of `φ : E ⟶ F` at rank `p` is locally the unit ideal
on trivializing affine opens covering `X`. -/
@[expose]
def HasKerDimIdealTop {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    (φ : E ⟶ F) (p : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U)
    (_ : Module.Free Γ(X, U) Γ(E.obj, U)) (_ : Module.Finite Γ(X, U) Γ(E.obj, U))
    (_ : Module.Free Γ(X, U) Γ(F.obj, U)) (_ : Module.Finite Γ(X, U) Γ(F.obj, U)),
    (show Γ(E.obj, U) →ₗ[Γ(X, U)] Γ(F.obj, U) from
      ((Scheme.Modules.sectionsFunctor U).map φ.hom).hom).kerDimIdeal p = ⊤

/-- Definitional characterization of `HasKerDimIdealTop`. -/
lemma hasKerDimIdealTop_def {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    (φ : E ⟶ F) (p : ℕ) :
    HasKerDimIdealTop φ p =
      (∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U)
        (_ : Module.Free Γ(X, U) Γ(E.obj, U)) (_ : Module.Finite Γ(X, U) Γ(E.obj, U))
        (_ : Module.Free Γ(X, U) Γ(F.obj, U)) (_ : Module.Finite Γ(X, U) Γ(F.obj, U)),
        (show Γ(E.obj, U) →ₗ[Γ(X, U)] Γ(F.obj, U) from
          ((Scheme.Modules.sectionsFunctor U).map φ.hom).hom).kerDimIdeal p = ⊤) := rfl

/-- Equivalence characterization of `HasKerDimIdealTop`. -/
lemma hasKerDimIdealTop_iff {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    {φ : E ⟶ F} {p : ℕ} :
    HasKerDimIdealTop φ p ↔
      ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U)
        (_ : Module.Free Γ(X, U) Γ(E.obj, U)) (_ : Module.Finite Γ(X, U) Γ(E.obj, U))
        (_ : Module.Free Γ(X, U) Γ(F.obj, U)) (_ : Module.Finite Γ(X, U) Γ(F.obj, U)),
        (show Γ(E.obj, U) →ₗ[Γ(X, U)] Γ(F.obj, U) from
          ((Scheme.Modules.sectionsFunctor U).map φ.hom).hom).kerDimIdeal p = ⊤ := Iff.rfl

/-- Negative witness: `HasKerDimIdealTop φ 0` fails on any nonempty scheme. -/
lemma not_hasKerDimIdealTop_zero {X : Scheme.{u}} [Nonempty X] {E F : FiniteLocallyFreeSheaf X}
    (φ : E ⟶ F) : ¬ HasKerDimIdealTop φ 0 := fun h ↦ by
  obtain ⟨U, _, hxU, _, _, _, _, htop⟩ := h (Classical.arbitrary X)
  rw [LinearMap.kerDimIdeal_zero] at htop; have : Nonempty U := ⟨⟨Classical.arbitrary X, hxU⟩⟩
  exact bot_ne_top htop

private def restrictUnitIsoMod {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g] :
    (restrictFunctor g).obj (𝟙_ B.Modules) ≅ 𝟙_ A.Modules := restrictUnitIso g

private lemma restrictUnitIsoMod_inv_app {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (V : A.Opensᵒᵖ) (a : Γ(A, V.unop)) :
    ((restrictUnitIsoMod g).inv.val.app V).hom a = (g.appIso V.unop).inv a :=
  (ConcreteCategory.bijective_of_isIso (g.appIso V.unop).hom).injective <|
    (congrArg (fun α ↦ (α.val.app V).hom a) (restrictUnitIsoMod g).inv_hom_id).trans
      ((g.appIso V.unop).inv_hom_id_apply a).symm

private lemma restrictFunctor_ε_eq_restrictUnitIsoMod_inv {Y W : Scheme.{u}} (j : W ⟶ Y)
    [IsOpenImmersion j] :
    Functor.LaxMonoidal.ε (restrictFunctor j) = (restrictUnitIsoMod j).inv := by
  apply (SheafOfModules.forget W.ringCatSheaf).map_injective
  apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; refine LinearMap.ext fun r ↦ ?_
  let r' : Γ(W, U.unop) := r
  change ((Functor.LaxMonoidal.ε (restrictFunctor j)).val.app U).hom r' =
    ((restrictUnitIsoMod j).inv.val.app U).hom r'
  exact ((congrArg (fun α ↦ (α.val.app U).hom r')
    (_root_.SheafOfModules.pushforward_ε (restrictRingCatSheafHom j))).trans rfl).trans
    (restrictUnitIsoMod_inv_app j U r').symm

private lemma isIso_restrictFunctor_ε {Y W : Scheme.{u}} (j : W ⟶ Y) [IsOpenImmersion j] :
    IsIso (Functor.LaxMonoidal.ε (restrictFunctor j)) := by
  rw [restrictFunctor_ε_eq_restrictUnitIsoMod_inv]; infer_instance

private lemma restrictFunctor_coevaluation_evaluation {Y W : Scheme.{u}} (j : W ⟶ Y)
    [IsOpenImmersion j] (Q : FiniteLocallyFreeSheaf Y)
    [IsIso (Functor.LaxMonoidal.ε (restrictFunctor j))] :
    let := FiniteLocallyFreeSheaf.exactPairingObjDual Q
    let R := restrictFunctor j
    let η' : 𝟙_ W.Modules ⟶ R.obj Q.obj ⊗ R.obj Q.dual.obj :=
      Functor.LaxMonoidal.ε R ≫ R.map (η_ Q.obj Q.dual.obj) ≫
        inv (Functor.LaxMonoidal.μ R Q.obj Q.dual.obj)
    let ε' : R.obj Q.dual.obj ⊗ R.obj Q.obj ⟶ 𝟙_ W.Modules :=
      Functor.LaxMonoidal.μ R Q.dual.obj Q.obj ≫ R.map (ε_ Q.obj Q.dual.obj) ≫
        inv (Functor.LaxMonoidal.ε R)
    (R.obj Q.dual.obj ◁ η') ≫
      (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
      (ε' ▷ R.obj Q.dual.obj) =
    (ρ_ (R.obj Q.dual.obj)).hom ≫ (λ_ (R.obj Q.dual.obj)).inv := by
  let := FiniteLocallyFreeSheaf.exactPairingObjDual Q
  let R := restrictFunctor j
  let η' : 𝟙_ W.Modules ⟶ R.obj Q.obj ⊗ R.obj Q.dual.obj :=
    Functor.LaxMonoidal.ε R ≫ R.map (η_ Q.obj Q.dual.obj) ≫
      inv (Functor.LaxMonoidal.μ R Q.obj Q.dual.obj)
  let ε' : R.obj Q.dual.obj ⊗ R.obj Q.obj ⟶ 𝟙_ W.Modules :=
    Functor.LaxMonoidal.μ R Q.dual.obj Q.obj ≫ R.map (ε_ Q.obj Q.dual.obj) ≫
      inv (Functor.LaxMonoidal.ε R)
  have hassoc :
      (R.obj Q.dual.obj ◁ inv (Functor.LaxMonoidal.μ R Q.obj Q.dual.obj)) ≫
        (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
        (Functor.LaxMonoidal.μ R Q.dual.obj Q.obj ▷ R.obj Q.dual.obj) =
      Functor.LaxMonoidal.μ R Q.dual.obj (Q.obj ⊗ Q.dual.obj) ≫
        R.map (α_ Q.dual.obj Q.obj Q.dual.obj).inv ≫
        inv (Functor.LaxMonoidal.μ R (Q.dual.obj ⊗ Q.obj) Q.dual.obj) := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ R (Q.dual.obj ⊗ Q.obj) Q.dual.obj)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi (R.obj Q.dual.obj ◁ Functor.LaxMonoidal.μ R Q.obj Q.dual.obj)]
    simp only [← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    have h := Functor.LaxMonoidal.associativity R Q.dual.obj Q.obj Q.dual.obj
    have h' := congrArg (fun f ↦ (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
      f ≫ R.map (α_ Q.dual.obj Q.obj Q.dual.obj).inv) h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      Iso.hom_inv_id] at h'
    simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using h'
  have hL : (R.obj Q.dual.obj ◁ Functor.LaxMonoidal.ε R) ≫
      (R.obj Q.dual.obj ◁ R.map (η_ Q.obj Q.dual.obj)) ≫
      Functor.LaxMonoidal.μ R Q.dual.obj (Q.obj ⊗ Q.dual.obj) =
      (ρ_ (R.obj Q.dual.obj)).hom ≫ R.map (ρ_ Q.dual.obj).inv ≫
        R.map (Q.dual.obj ◁ η_ Q.obj Q.dual.obj) := by
    have hnat := Functor.LaxMonoidal.μ_natural_right R Q.dual.obj (η_ Q.obj Q.dual.obj)
    have hru' : (R.obj Q.dual.obj ◁ Functor.LaxMonoidal.ε R) ≫
        Functor.LaxMonoidal.μ R Q.dual.obj (𝟙_ Y.Modules) =
        (ρ_ (R.obj Q.dual.obj)).hom ≫ R.map (ρ_ Q.dual.obj).inv := by
      rw [← cancel_mono (R.map (ρ_ Q.dual.obj).hom)]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
      simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
        (Functor.LaxMonoidal.right_unitality R Q.dual.obj).symm
    rw [hnat, ← Category.assoc, hru', Category.assoc]
  have hR : inv (Functor.LaxMonoidal.μ R (Q.dual.obj ⊗ Q.obj) Q.dual.obj) ≫
      (R.map (ε_ Q.obj Q.dual.obj) ▷ R.obj Q.dual.obj) ≫
      (inv (Functor.LaxMonoidal.ε R) ▷ R.obj Q.dual.obj) =
      R.map (ε_ Q.obj Q.dual.obj ▷ Q.dual.obj) ≫ R.map (λ_ Q.dual.obj).hom ≫
        (λ_ (R.obj Q.dual.obj)).inv := by
    have hnat : inv (Functor.LaxMonoidal.μ R (Q.dual.obj ⊗ Q.obj) Q.dual.obj) ≫
        (R.map (ε_ Q.obj Q.dual.obj) ▷ R.obj Q.dual.obj) =
        R.map (ε_ Q.obj Q.dual.obj ▷ Q.dual.obj) ≫
          inv (Functor.LaxMonoidal.μ R (𝟙_ Y.Modules) Q.dual.obj) := by
      rw [← cancel_epi (Functor.LaxMonoidal.μ R (Q.dual.obj ⊗ Q.obj) Q.dual.obj),
        IsIso.hom_inv_id_assoc, ← cancel_mono (Functor.LaxMonoidal.μ R (𝟙_ Y.Modules) Q.dual.obj)]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact Functor.LaxMonoidal.μ_natural_left R (ε_ Q.obj Q.dual.obj) Q.dual.obj
    have hlu' : inv (Functor.LaxMonoidal.μ R (𝟙_ Y.Modules) Q.dual.obj) ≫
        (inv (Functor.LaxMonoidal.ε R) ▷ R.obj Q.dual.obj) =
        R.map (λ_ Q.dual.obj).hom ≫ (λ_ (R.obj Q.dual.obj)).inv := by
      rw [← cancel_epi (Functor.LaxMonoidal.μ R (𝟙_ Y.Modules) Q.dual.obj),
        IsIso.hom_inv_id_assoc, ← cancel_epi (Functor.LaxMonoidal.ε R ▷ R.obj Q.dual.obj),
        ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight,
        ← cancel_mono (λ_ (R.obj Q.dual.obj)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      exact Functor.LaxMonoidal.left_unitality R Q.dual.obj
    rw [← Category.assoc, hnat, Category.assoc, hlu']
  calc (R.obj Q.dual.obj ◁ η') ≫
        (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫ (ε' ▷ R.obj Q.dual.obj)
      = ((R.obj Q.dual.obj ◁ Functor.LaxMonoidal.ε R) ≫
          (R.obj Q.dual.obj ◁ R.map (η_ Q.obj Q.dual.obj)) ≫
          Functor.LaxMonoidal.μ R Q.dual.obj (Q.obj ⊗ Q.dual.obj)) ≫
        R.map (α_ Q.dual.obj Q.obj Q.dual.obj).inv ≫
        (inv (Functor.LaxMonoidal.μ R (Q.dual.obj ⊗ Q.obj) Q.dual.obj) ≫
          (R.map (ε_ Q.obj Q.dual.obj) ▷ R.obj Q.dual.obj) ≫
          (inv (Functor.LaxMonoidal.ε R) ▷ R.obj Q.dual.obj)) := by
        simp only [η', ε', whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        slice_lhs 3 5 => rw [hassoc]
        simp only [Category.assoc]
    _ = (ρ_ (R.obj Q.dual.obj)).hom ≫
        R.map ((ρ_ Q.dual.obj).inv ≫ ((Q.dual.obj ◁ η_ Q.obj Q.dual.obj) ≫
          (α_ Q.dual.obj Q.obj Q.dual.obj).inv ≫ (ε_ Q.obj Q.dual.obj ▷ Q.dual.obj)) ≫
          (λ_ Q.dual.obj).hom) ≫ (λ_ (R.obj Q.dual.obj)).inv := by
        rw [hL, hR]; simp only [Functor.map_comp, Category.assoc]
    _ = (ρ_ (R.obj Q.dual.obj)).hom ≫ (λ_ (R.obj Q.dual.obj)).inv := by
        simp only [ExactPairing.coevaluation_evaluation, Category.assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma exists_retraction_of_pairing_isIso {Y W : Scheme.{u}} (j : W ⟶ Y)
    [IsOpenImmersion j] (Q F : FiniteLocallyFreeSheaf Y) (ψ : Q.dual ⟶ F)
    (a : 𝟙_ W.Modules ⟶ (restrictFunctor j).obj Q.dual.obj)
    (b : (restrictFunctor j).obj F.obj ⟶ 𝟙_ W.Modules)
    (hu : IsIso (a ≫ (restrictFunctor j).map ψ.hom ≫ b)) :
    let := FiniteLocallyFreeSheaf.exactPairingObjDual Q
    ∃ r : (restrictFunctor j).obj (Q.obj ⊗ F.obj) ⟶ 𝟙_ W.Modules,
      (restrictUnitIsoMod j).inv ≫
        (restrictFunctor j).map (η_ Q.obj Q.dual.obj ≫ (Q.obj ◁ ψ.hom)) ≫ r =
      𝟙 (𝟙_ W.Modules) := by
  let := FiniteLocallyFreeSheaf.exactPairingObjDual Q
  let R := restrictFunctor j
  have hεIso : IsIso (Functor.LaxMonoidal.ε R) := isIso_restrictFunctor_ε j
  let u : 𝟙_ W.Modules ⟶ 𝟙_ W.Modules := a ≫ R.map ψ.hom ≫ b
  let η' : 𝟙_ W.Modules ⟶ R.obj Q.obj ⊗ R.obj Q.dual.obj :=
    Functor.LaxMonoidal.ε R ≫ R.map (η_ Q.obj Q.dual.obj) ≫
      inv (Functor.LaxMonoidal.μ R Q.obj Q.dual.obj)
  let ε' : R.obj Q.dual.obj ⊗ R.obj Q.obj ⟶ 𝟙_ W.Modules :=
    Functor.LaxMonoidal.μ R Q.dual.obj Q.obj ≫ R.map (ε_ Q.obj Q.dual.obj) ≫
      inv (Functor.LaxMonoidal.ε R)
  have hzig : (R.obj Q.dual.obj ◁ η') ≫
      (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
      (ε' ▷ R.obj Q.dual.obj) = (ρ_ (R.obj Q.dual.obj)).hom ≫ (λ_ (R.obj Q.dual.obj)).inv :=
    restrictFunctor_coevaluation_evaluation j Q
  let v_a : R.obj Q.obj ⟶ 𝟙_ W.Modules := (λ_ (R.obj Q.obj)).inv ≫ (a ▷ R.obj Q.obj) ≫ ε'
  let r : R.obj (Q.obj ⊗ F.obj) ⟶ 𝟙_ W.Modules :=
    inv (Functor.LaxMonoidal.μ R Q.obj F.obj) ≫ (v_a ⊗ₘ b) ≫ (λ_ (𝟙_ W.Modules)).hom ≫ inv u
  refine ⟨r, ?_⟩
  have hnatμ : R.map (Q.obj ◁ ψ.hom) ≫ inv (Functor.LaxMonoidal.μ R Q.obj F.obj) =
      inv (Functor.LaxMonoidal.μ R Q.obj Q.dual.obj) ≫ (R.obj Q.obj ◁ R.map ψ.hom) := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ R Q.obj Q.dual.obj), IsIso.hom_inv_id_assoc,
      ← cancel_mono (Functor.LaxMonoidal.μ R Q.obj F.obj), Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    exact (Functor.LaxMonoidal.μ_natural_right R Q.obj ψ.hom).symm
  have hpair : η' ≫ (v_a ▷ R.obj Q.dual.obj) ≫ (λ_ (R.obj Q.dual.obj)).hom = a := by
    have h1 : η' ≫ (v_a ▷ R.obj Q.dual.obj) =
        (λ_ (𝟙_ W.Modules)).inv ≫ (a ▷ 𝟙_ W.Modules) ≫ (R.obj Q.dual.obj ◁ η') ≫
          (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
          (ε' ▷ R.obj Q.dual.obj) := by
      have hcomm1 : (a ▷ 𝟙_ W.Modules) ≫ (R.obj Q.dual.obj ◁ η') =
          (𝟙_ W.Modules ◁ η') ≫ (a ▷ (R.obj Q.obj ⊗ R.obj Q.dual.obj)) := by
        rw [← tensorHom_def, ← tensorHom_def']
      have hcomm2 := associator_inv_naturality_left a (R.obj Q.obj) (R.obj Q.dual.obj)
      have hcomm3 : (λ_ (𝟙_ W.Modules)).inv ≫ (𝟙_ W.Modules ◁ η') ≫
          (α_ (𝟙_ W.Modules) (R.obj Q.obj) (R.obj Q.dual.obj)).inv =
          η' ≫ ((λ_ (R.obj Q.obj)).inv ▷ R.obj Q.dual.obj) := by
        rw [← Category.assoc, ← leftUnitor_inv_naturality η', Category.assoc, leftUnitor_tensor_inv]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      symm
      calc (λ_ (𝟙_ W.Modules)).inv ≫ (a ▷ 𝟙_ W.Modules) ≫ (R.obj Q.dual.obj ◁ η') ≫
            (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
            (ε' ▷ R.obj Q.dual.obj)
          = (λ_ (𝟙_ W.Modules)).inv ≫ ((a ▷ 𝟙_ W.Modules) ≫ (R.obj Q.dual.obj ◁ η')) ≫
            (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
            (ε' ▷ R.obj Q.dual.obj) := by simp only [Category.assoc]
        _ = (λ_ (𝟙_ W.Modules)).inv ≫ (𝟙_ W.Modules ◁ η') ≫
            ((a ▷ (R.obj Q.obj ⊗ R.obj Q.dual.obj)) ≫
              (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv) ≫
            (ε' ▷ R.obj Q.dual.obj) := by rw [hcomm1]; simp only [Category.assoc]
        _ = ((λ_ (𝟙_ W.Modules)).inv ≫ (𝟙_ W.Modules ◁ η') ≫
              (α_ (𝟙_ W.Modules) (R.obj Q.obj) (R.obj Q.dual.obj)).inv) ≫
            ((a ▷ R.obj Q.obj) ▷ R.obj Q.dual.obj) ≫ (ε' ▷ R.obj Q.dual.obj) := by
            rw [hcomm2]; simp only [Category.assoc]
        _ = η' ≫ ((λ_ (R.obj Q.obj)).inv ▷ R.obj Q.dual.obj) ≫
            ((a ▷ R.obj Q.obj) ▷ R.obj Q.dual.obj) ≫ (ε' ▷ R.obj Q.dual.obj) := by
            rw [hcomm3]; simp only [Category.assoc]
        _ = η' ≫ (v_a ▷ R.obj Q.dual.obj) := by
            simp only [v_a, comp_whiskerRight]
    calc η' ≫ (v_a ▷ R.obj Q.dual.obj) ≫ (λ_ (R.obj Q.dual.obj)).hom
        = (η' ≫ (v_a ▷ R.obj Q.dual.obj)) ≫ (λ_ (R.obj Q.dual.obj)).hom :=
          (Category.assoc _ _ _).symm
      _ = (λ_ (𝟙_ W.Modules)).inv ≫ (a ▷ 𝟙_ W.Modules) ≫
          ((R.obj Q.dual.obj ◁ η') ≫
            (α_ (R.obj Q.dual.obj) (R.obj Q.obj) (R.obj Q.dual.obj)).inv ≫
            (ε' ▷ R.obj Q.dual.obj)) ≫ (λ_ (R.obj Q.dual.obj)).hom := by
          rw [h1]; simp only [Category.assoc]
      _ = (λ_ (𝟙_ W.Modules)).inv ≫ (a ▷ 𝟙_ W.Modules) ≫ (ρ_ (R.obj Q.dual.obj)).hom := by
          rw [hzig]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (λ_ (𝟙_ W.Modules)).inv ≫ (ρ_ (𝟙_ W.Modules)).hom ≫ a := by
          rw [rightUnitor_naturality a]
      _ = a := by
          rw [← Category.assoc, ← unitors_equal, Iso.inv_hom_id, Category.id_comp]
  have hswap : (v_a ⊗ₘ (R.map ψ.hom ≫ b)) ≫ (λ_ (𝟙_ W.Modules)).hom =
      (v_a ▷ R.obj Q.dual.obj) ≫ (λ_ (R.obj Q.dual.obj)).hom ≫ R.map ψ.hom ≫ b := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality]
  have hstep2 : (R.obj Q.obj ◁ R.map ψ.hom) ≫ (v_a ⊗ₘ b) = v_a ⊗ₘ (R.map ψ.hom ≫ b) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hstep1 : (restrictUnitIsoMod j).inv ≫ R.map (η_ Q.obj Q.dual.obj ≫ (Q.obj ◁ ψ.hom)) ≫ r =
      η' ≫ ((R.obj Q.obj ◁ R.map ψ.hom) ≫ (v_a ⊗ₘ b)) ≫ (λ_ (𝟙_ W.Modules)).hom ≫ inv u := by
    rw [← restrictFunctor_ε_eq_restrictUnitIsoMod_inv j, Functor.map_comp]
    calc Functor.LaxMonoidal.ε R ≫ (R.map (η_ Q.obj Q.dual.obj) ≫ R.map (Q.obj ◁ ψ.hom)) ≫ r
        = Functor.LaxMonoidal.ε R ≫ R.map (η_ Q.obj Q.dual.obj) ≫
            (R.map (Q.obj ◁ ψ.hom) ≫ inv (Functor.LaxMonoidal.μ R Q.obj F.obj)) ≫
            (v_a ⊗ₘ b) ≫ (λ_ (𝟙_ W.Modules)).hom ≫ inv u := by
            simp only [r, Category.assoc]
      _ = η' ≫ ((R.obj Q.obj ◁ R.map ψ.hom) ≫ (v_a ⊗ₘ b)) ≫
            (λ_ (𝟙_ W.Modules)).hom ≫ inv u := by
            rw [hnatμ]; simp only [η', Category.assoc]
  calc (restrictUnitIsoMod j).inv ≫ R.map (η_ Q.obj Q.dual.obj ≫ (Q.obj ◁ ψ.hom)) ≫ r
      = η' ≫ ((R.obj Q.obj ◁ R.map ψ.hom) ≫ (v_a ⊗ₘ b)) ≫
          (λ_ (𝟙_ W.Modules)).hom ≫ inv u := hstep1
    _ = η' ≫ ((v_a ⊗ₘ (R.map ψ.hom ≫ b)) ≫ (λ_ (𝟙_ W.Modules)).hom) ≫ inv u := by
        rw [hstep2]; simp only [Category.assoc]
    _ = (η' ≫ (v_a ▷ R.obj Q.dual.obj) ≫ (λ_ (R.obj Q.dual.obj)).hom) ≫
          (R.map ψ.hom ≫ b) ≫ inv u := by
        rw [hswap]; simp only [Category.assoc]
    _ = u ≫ inv u := by rw [hpair]; simp only [u, Category.assoc]
    _ = 𝟙 (𝟙_ W.Modules) := IsIso.hom_inv_id u

private lemma restrictUnitIsoMod_comp_compat {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (restrictUnitIsoMod (f ≫ g)).inv ≫ (restrictFunctorComp f g).hom.app (𝟙_ C.Modules) =
      (restrictUnitIsoMod f).inv ≫ (restrictFunctor f).map (restrictUnitIsoMod g).inv := by
  apply (SheafOfModules.forget A.ringCatSheaf).map_injective
  apply PresheafOfModules.hom_ext; intro U
  apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
  let x' : Γ(A, U.unop) := x
  change (((restrictFunctorComp f g).hom.app (𝟙_ C.Modules)).val.app U).hom
      (((restrictUnitIsoMod (f ≫ g)).inv.val.app U).hom x') =
    (((restrictFunctor f).map (restrictUnitIsoMod g).inv).val.app U).hom
      (((restrictUnitIsoMod f).inv.val.app U).hom x')
  rw [restrictUnitIsoMod_inv_app (f ≫ g) U x', restrictUnitIsoMod_inv_app f U x']
  have hR : (((restrictFunctor f).map (restrictUnitIsoMod g).inv).val.app U).hom
      ((f.appIso U.unop).inv x') = (g.appIso (f ''ᵁ U.unop)).inv ((f.appIso U.unop).inv x') :=
    restrictUnitIsoMod_inv_app g (op (f ''ᵁ U.unop)) ((f.appIso U.unop).inv x')
  rw [hR]
  have hL : (((restrictFunctorComp f g).hom.app (𝟙_ C.Modules)).val.app U).hom
      (((f ≫ g).appIso U.unop).inv x') =
      C.presheaf.map (eqToHom (show g ''ᵁ (f ''ᵁ U.unop) = (f ≫ g) ''ᵁ U.unop by
        rw [Scheme.Hom.comp_image])).op (((f ≫ g).appIso U.unop).inv x') :=
    rfl
  rw [hL]
  have hinj : Function.Injective (fun y : Γ(C, g ''ᵁ (f ''ᵁ U.unop)) ↦
      (f.appIso U.unop).hom ((g.appIso (f ''ᵁ U.unop)).hom y)) :=
    (ConcreteCategory.bijective_of_isIso (f.appIso U.unop).hom).injective.comp
      (ConcreteCategory.bijective_of_isIso (g.appIso (f ''ᵁ U.unop)).hom).injective
  apply hinj
  dsimp only
  have hRh : (f.appIso U.unop).hom ((g.appIso (f ''ᵁ U.unop)).hom
      ((g.appIso (f ''ᵁ U.unop)).inv ((f.appIso U.unop).inv x'))) = x' := by
    rw [(g.appIso (f ''ᵁ U.unop)).inv_hom_id_apply, (f.appIso U.unop).inv_hom_id_apply]
  rw [hRh]
  have hcomm : ∀ z : Γ(C, (f ≫ g) ''ᵁ U.unop),
      (f.appIso U.unop).hom ((g.appIso (f ''ᵁ U.unop)).hom
        (C.presheaf.map (eqToHom (show g ''ᵁ (f ''ᵁ U.unop) = (f ≫ g) ''ᵁ U.unop by
          rw [Scheme.Hom.comp_image])).op z)) =
      ((f ≫ g).appIso U.unop).hom z := fun z ↦
    (ConcreteCategory.congr_hom (congrArg Iso.hom (Scheme.Hom.comp_appIso f g U.unop)) z).symm
  rw [hcomm, ((f ≫ g).appIso U.unop).inv_hom_id_apply]

private lemma restrictUnitIsoMod_congr_compat {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (restrictUnitIsoMod f).inv ≫ (restrictFunctorCongr h).hom.app (𝟙_ B.Modules) =
      (restrictUnitIsoMod g).inv := by
  subst h
  apply (SheafOfModules.forget A.ringCatSheaf).map_injective
  apply PresheafOfModules.hom_ext; intro U
  apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
  let y : Γ(B, f ''ᵁ U.unop) := ((restrictUnitIsoMod f).inv.val.app U).hom x
  change B.presheaf.map (eqToHom rfl).op y = y
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]

private lemma exists_retraction_opensRange {Y W : Scheme.{u}} (j : W ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} (s : 𝟙_ Y.Modules ⟶ M)
    (r : (restrictFunctor j).obj M ⟶ 𝟙_ W.Modules)
    (hr : (restrictUnitIsoMod j).inv ≫ (restrictFunctor j).map s ≫ r = 𝟙 (𝟙_ W.Modules)) :
    ∃ r' : M.restrict j.opensRange.ι ⟶ 𝟙_ (j.opensRange : Scheme).Modules,
      (restrictUnitIsoMod j.opensRange.ι).inv ≫ (restrictFunctor j.opensRange.ι).map s ≫ r' =
        𝟙 (𝟙_ (j.opensRange : Scheme).Modules) := by
  let e : W ≅ (j.opensRange : Scheme) := j.isoOpensRange
  have hfac : e.inv ≫ j = j.opensRange.ι := by
    change j.isoOpensRange.inv ≫ j = j.opensRange.ι
    rw [← cancel_epi j.isoOpensRange.hom, Iso.hom_inv_id_assoc]
    exact (Scheme.Hom.isoOpensRange_hom_ι j).symm
  let eC : restrictFunctor j.opensRange.ι ≅ restrictFunctor j ⋙ restrictFunctor e.inv :=
    restrictFunctorCongr hfac.symm ≪≫ restrictFunctorComp e.inv j
  let r' : (restrictFunctor j.opensRange.ι).obj M ⟶ 𝟙_ (j.opensRange : Scheme).Modules :=
    eC.hom.app M ≫ (restrictFunctor e.inv).map r ≫ (restrictUnitIsoMod e.inv).hom
  have hunit : (restrictUnitIsoMod j.opensRange.ι).inv ≫ eC.hom.app (𝟙_ Y.Modules) =
      (restrictUnitIsoMod e.inv).inv ≫ (restrictFunctor e.inv).map (restrictUnitIsoMod j).inv := by
    dsimp only [eC]
    rw [Iso.trans_hom, NatTrans.comp_app, ← Category.assoc,
      restrictUnitIsoMod_congr_compat hfac.symm, restrictUnitIsoMod_comp_compat e.inv j]
  refine ⟨r', ?_⟩
  calc (restrictUnitIsoMod j.opensRange.ι).inv ≫
        (restrictFunctor j.opensRange.ι).map s ≫ r'
      = ((restrictUnitIsoMod j.opensRange.ι).inv ≫ eC.hom.app (𝟙_ Y.Modules)) ≫
          (restrictFunctor e.inv).map ((restrictFunctor j).map s) ≫
          (restrictFunctor e.inv).map r ≫ (restrictUnitIsoMod e.inv).hom := by
          simp only [r', ← Category.assoc]
          rw [Category.assoc (restrictUnitIsoMod j.opensRange.ι).inv, eC.hom.naturality s]
          simp only [Functor.comp_map, Category.assoc]
    _ = (restrictUnitIsoMod e.inv).inv ≫
          (restrictFunctor e.inv).map ((restrictUnitIsoMod j).inv ≫
            (restrictFunctor j).map s ≫ r) ≫ (restrictUnitIsoMod e.inv).hom := by
          rw [hunit]; simp only [Functor.map_comp, Category.assoc]
    _ = 𝟙 (𝟙_ (j.opensRange : Scheme).Modules) := by
          rw [hr, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- Any endomorphism `u : 𝒪_Z ⟶ 𝒪_Z` restricts to an isomorphism on `Z.basicOpen (u.app T 1)`. -/
private lemma isIso_restrict_basicOpen_of_unitEnd {Z : Scheme.{u}} (T : Z.Opens)
    (u : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules) :
    let g : Γ(Z, T) := u.app T (1 : Γ(Z, T))
    let W : Z.Opens := Z.basicOpen g
    IsIso ((restrictUnitIsoMod W.ι).inv ≫ (restrictFunctor W.ι).map u ≫
      (restrictUnitIsoMod W.ι).hom) := by
  intro g W
  let v : 𝟙_ W.toScheme.Modules ⟶ 𝟙_ W.toScheme.Modules :=
    (restrictUnitIsoMod W.ι).inv ≫ (restrictFunctor W.ι).map u ≫ (restrictUnitIsoMod W.ι).hom
  let v1 : Γ(W.toScheme, ⊤) := v.app ⊤ (1 : Γ(W.toScheme, ⊤))
  have hv_eq : v = globalSectionsSmul (𝟙_ W.toScheme.Modules) v1 := by
    apply (𝟙_ W.toScheme.Modules).unitHomEquivTop.injective
    refine (unitHomEquivTop_apply (𝟙_ W.toScheme.Modules) v).trans ?_
    refine Eq.trans ?_
      (unitHomEquivTop_apply (𝟙_ W.toScheme.Modules)
        (globalSectionsSmul (𝟙_ W.toScheme.Modules) v1)).symm
    change v.app ⊤ (1 : Γ(W.toScheme, ⊤)) =
      (globalSectionsSmul (𝟙_ W.toScheme.Modules) v1).app ⊤ (1 : Γ(W.toScheme, ⊤))
    rw [globalSectionsSmul_app]
    change v1 = W.toScheme.presheaf.map (homOfLE le_rfl).op v1 * (1 : Γ(W.toScheme, ⊤))
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply, mul_one]
  have hWle : W.ι ''ᵁ (⊤ : W.toScheme.Opens) ≤ T := by
    rw [Scheme.Opens.ι_image_top]; exact Z.basicOpen_le g
  have h1 : ((restrictUnitIsoMod W.ι).inv.val.app (op ⊤)).hom (1 : Γ(W.toScheme, ⊤)) =
      (1 : Γ(Z, W.ι ''ᵁ ⊤)) := by
    rw [restrictUnitIsoMod_inv_app W.ι (op ⊤) (1 : Γ(W.toScheme, ⊤)), map_one]
  have h2 : (((restrictFunctor W.ι).map u).val.app (op ⊤)).hom (1 : Γ(Z, W.ι ''ᵁ ⊤)) =
      Z.presheaf.map (homOfLE hWle).op g := by
    have hnat : u.app (W.ι ''ᵁ ⊤) (Z.presheaf.map (homOfLE hWle).op (1 : Γ(Z, T))) =
        Z.presheaf.map (homOfLE hWle).op (u.app T (1 : Γ(Z, T))) :=
      ConcreteCategory.congr_hom (u.mapPresheaf.naturality (homOfLE hWle).op) (1 : Γ(Z, T))
    change u.app (W.ι ''ᵁ ⊤) (1 : Γ(Z, W.ι ''ᵁ ⊤)) = _
    have hmap1 : Z.presheaf.map (homOfLE hWle).op (1 : Γ(Z, T)) = (1 : Γ(Z, W.ι ''ᵁ ⊤)) :=
      map_one _
    rw [← hmap1]; exact hnat
  have h3 : v1 = (W.ι.appIso ⊤).hom (Z.presheaf.map (homOfLE hWle).op g) := by
    change ((restrictUnitIsoMod W.ι).hom.val.app (op ⊤)).hom
      ((((restrictFunctor W.ι).map u).val.app (op ⊤)).hom
        (((restrictUnitIsoMod W.ι).inv.val.app (op ⊤)).hom (1 : Γ(W.toScheme, ⊤)))) = _
    rw [h1, h2]; rfl
  have hunitW : IsUnit (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op g) :=
    Z.toRingedSpace.isUnit_res_basicOpen g
  have hunitIm : IsUnit (Z.presheaf.map (homOfLE hWle).op g) := by
    have heq : Z.presheaf.map (homOfLE hWle).op g =
        Z.presheaf.map (eqToHom (Scheme.Opens.ι_image_top W)).op
          (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op g) := by
      rw [← Functor.map_comp_apply]; congr 2
    rw [heq]; exact hunitW.map (Z.presheaf.map (eqToHom (Scheme.Opens.ι_image_top W)).op).hom
  have hunitV : IsUnit v1 := by rw [h3]; exact hunitIm.map (W.ι.appIso ⊤).hom.hom
  obtain ⟨uW, huW⟩ := hunitV
  change IsIso v; rw [hv_eq, ← huW]
  exact isIso_globalSectionsSmul_units (𝟙_ W.toScheme.Modules) uW

/-! #### Free-module sheaf basis, splitting, and dual retraction helpers -/

private def freeIncl {Z : Scheme.{u}} {M : Z.Modules} {I : Type u}
    (eM : M ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I)) (i : I) :
    𝟙_ Z.Modules ⟶ M :=
  _root_.SheafOfModules.ιFree i ≫ eM.inv

private def freeCoord {Z : Scheme.{u}} {M : Z.Modules} {I : Type u}
    (eM : M ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I)) (j : I) :
    M ⟶ 𝟙_ Z.Modules := by
  classical
  exact eM.hom ≫ Cofan.IsColimit.desc (_root_.SheafOfModules.isColimitFreeCofan I)
    (fun i ↦ if i = j then 𝟙 (𝟙_ Z.Modules) else 0)

private lemma freeIncl_comp_freeCoord {Z : Scheme.{u}} {M : Z.Modules} {I : Type u}
    (eM : M ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I)) (i j : I) :
    freeIncl eM i ≫ freeCoord eM j = by classical exact if i = j then 𝟙 (𝟙_ Z.Modules) else 0 := by
  classical
  let ιi : 𝟙_ Z.Modules ⟶
      (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I) :=
    _root_.SheafOfModules.ιFree i
  let desc : (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I) ⟶
      𝟙_ Z.Modules :=
    Cofan.IsColimit.desc (_root_.SheafOfModules.isColimitFreeCofan I)
      (fun k ↦ if k = j then 𝟙 (𝟙_ Z.Modules) else 0)
  change (ιi ≫ eM.inv) ≫ (eM.hom ≫ desc) = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact Cofan.IsColimit.fac (_root_.SheafOfModules.isColimitFreeCofan I) _ i

private lemma sum_freeCoord_comp_freeIncl {Z : Scheme.{u}} {M : Z.Modules} {I : Type u} [Fintype I]
    (eM : M ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I)) :
    (∑ i : I, freeCoord eM i ≫ freeIncl eM i) = 𝟙 M := by
  classical
  rw [← cancel_epi eM.inv, Category.comp_id]
  refine Cofan.IsColimit.hom_ext (_root_.SheafOfModules.isColimitFreeCofan I) _ _ fun k ↦ ?_
  let ιk : 𝟙_ Z.Modules ⟶
      (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I) :=
    _root_.SheafOfModules.ιFree k
  change ιk ≫ eM.inv ≫ (∑ i : I, freeCoord eM i ≫ freeIncl eM i) = ιk ≫ eM.inv
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  calc ∑ i : I, ιk ≫ eM.inv ≫ freeCoord eM i ≫ freeIncl eM i
      = ∑ i : I, (freeIncl eM k ≫ freeCoord eM i) ≫ freeIncl eM i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [freeIncl, ιk]
        exact (Category.assoc _ _ _).symm
    _ = ∑ i : I, (if k = i then 𝟙 (𝟙_ Z.Modules) else 0) ≫ freeIncl eM i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [freeIncl_comp_freeCoord]
    _ = freeIncl eM k := by
        simp only [ite_comp, Category.id_comp, zero_comp, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
    _ = ιk ≫ eM.inv := rfl

private def freeBasisOfIso {Z : Scheme.{u}} {M : Z.Modules} {I : Type u} [Fintype I]
    (eM : M ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I))
    (T : Z.Opens) :
    Module.Basis I Γ(Z, T) Γ(M, T) := by
  classical
  let b : I → Γ(M, T) := fun i ↦ ((freeIncl eM i).app T) (1 : Γ(Z, T))
  let coord : I → Γ(M, T) → Γ(Z, T) := fun j x ↦ ((freeCoord eM j).app T) x
  let c : Γ(M, T) →ₗ[Γ(Z, T)] (I →₀ Γ(Z, T)) :=
    { toFun := fun x ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ coord j x)
      map_add' := fun x y ↦ by ext j; exact map_add ((freeCoord eM j).app T).hom x y
      map_smul' := fun r x ↦ by ext j; exact (freeCoord eM j).app_smul r x }
  let d : (I →₀ Γ(Z, T)) →ₗ[Γ(Z, T)] Γ(M, T) :=
    { toFun := fun v ↦ ∑ i : I, v i • b i
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [smul_smul, Finset.smul_sum] }
  have hdc : ∀ x : Γ(M, T), d (c x) = x := by
    intro x
    have hsum : (∑ i : I, freeCoord eM i ≫ freeIncl eM i).app T x = (𝟙 M : M ⟶ M).app T x :=
      congrArg (fun f : M ⟶ M ↦ f.app T x) (sum_freeCoord_comp_freeIncl eM)
    have hEvalSum : ∀ S : Finset I,
        (∑ i ∈ S, freeCoord eM i ≫ freeIncl eM i).app T x =
          ∑ i ∈ S, ((freeIncl eM i).app T) (coord i x) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S' hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (show ((freeCoord eM i ≫ freeIncl eM i) +
              ∑ j ∈ S', freeCoord eM j ≫ freeIncl eM j).app T x =
            (freeCoord eM i ≫ freeIncl eM i).app T x +
              (∑ j ∈ S', freeCoord eM j ≫ freeIncl eM j).app T x from rfl).trans
          (congrArg (((freeIncl eM i).app T) (coord i x) + ·) ih)
    have hTerm : ∀ i : I, ((freeIncl eM i).app T) (coord i x) = coord i x • b i := by
      intro i
      calc ((freeIncl eM i).app T) (coord i x)
          = ((freeIncl eM i).app T) (coord i x • (1 : Γ(Z, T))) := by
            rw [smul_eq_mul, mul_one]
        _ = coord i x • b i := (freeIncl eM i).app_smul (coord i x) (1 : Γ(Z, T))
    calc d (c x) = ∑ i : I, coord i x • b i := rfl
      _ = ∑ i : I, ((freeIncl eM i).app T) (coord i x) :=
        Finset.sum_congr rfl fun i _ ↦ (hTerm i).symm
      _ = (∑ i : I, freeCoord eM i ≫ freeIncl eM i).app T x := (hEvalSum Finset.univ).symm
      _ = x := hsum
  have hcd : ∀ v : I →₀ Γ(Z, T), c (d v) = v := by
    intro v; ext j
    change coord j (∑ i : I, v i • b i) = v j
    dsimp only [coord]; rw [map_sum]
    have hTerm : ∀ i : I, ((freeCoord eM j).app T) (v i • b i) =
        if i = j then v i else 0 := by
      intro i
      rw [(freeCoord eM j).app_smul]
      change v i • ((freeIncl eM i ≫ freeCoord eM j).app T) (1 : Γ(Z, T)) = _
      rw [freeIncl_comp_freeCoord]
      split_ifs with hij
      · change v i • (1 : Γ(Z, T)) = v i; exact mul_one (v i)
      · change v i • ((0 : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules).app T) (1 : Γ(Z, T)) = 0
        change v i • (0 : Γ(Z, T)) = 0; exact smul_zero (v i)
    simp_rw [hTerm]
    change (∑ i : I, if i = j then v i else 0) = v j; simp
  exact Module.Basis.ofRepr (LinearEquiv.ofLinearMap c d (LinearMap.ext hcd) (LinearMap.ext hdc))

private lemma freeBasisOfIso_apply {Z : Scheme.{u}} {M : Z.Modules} {I : Type u} [Fintype I]
    (eM : M ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I))
    (T : Z.Opens) (i : I) :
    freeBasisOfIso eM T i = ((freeIncl eM i).app T) (1 : Γ(Z, T)) := by
  classical
  change (∑ k : I, (Finsupp.single i (1 : Γ(Z, T))) k • ((freeIncl eM k).app T) (1 : Γ(Z, T))) = _
  simp [Finsupp.single_apply]

private lemma freeBasisOfIso_repr_apply {Z : Scheme.{u}} {M : Z.Modules} {I : Type u} [Fintype I]
    (eM : M ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I))
    (T : Z.Opens) (x : Γ(M, T)) (j : I) :
    (freeBasisOfIso eM T).repr x j = ((freeCoord eM j).app T) x := rfl

/-- Positive witness: `𝟙` on `free X PUnit` satisfies `HasKerDimIdealTop` at `p = 2`. -/
lemma hasKerDimIdealTop_free_punit_two {X : Scheme.{u}} :
    HasKerDimIdealTop (𝟙 (FiniteLocallyFreeSheaf.free X PUnit.{u + 1})) 2 := fun x ↦ by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let b := freeBasisOfIso (eqToIso (FiniteLocallyFreeSheaf.free_obj X PUnit.{u + 1})) U
  have : Module.Free Γ(X, U) Γ((FiniteLocallyFreeSheaf.free X PUnit.{u + 1}).obj, U) :=
    Module.Free.of_basis b
  have : Module.Finite Γ(X, U) Γ((FiniteLocallyFreeSheaf.free X PUnit.{u + 1}).obj, U) :=
    Module.Finite.of_basis b
  refine ⟨U, hU, hxU, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearMap.kerDimIdeal_of_lt _ ?_⟩
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_punit]; exact Nat.one_lt_two

private lemma exists_trivializing_open {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y) (y : Y) :
    ∃ (W : Y.Opens) (_ : y ∈ W) (I : Type u) (_ : Finite I),
      Nonempty (E.obj.restrict W.ι ≅
        _root_.SheafOfModules.free (R := W.toScheme.ringCatSheaf) I) := by
  obtain ⟨𝒰, h𝒰⟩ := (isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  obtain ⟨i, u, hu⟩ := 𝒰.exists_eq y
  obtain ⟨I, hI, ⟨e⟩⟩ := h𝒰 i
  let W : Y.Opens := (𝒰.f i).opensRange
  have hyW : y ∈ W := ⟨u, hu⟩
  let isoW : (𝒰.f i).opensRange.toScheme ≅ 𝒰.X i := (𝒰.f i).isoOpensRange.symm
  have hfac : isoW.hom ≫ 𝒰.f i = W.ι := by
    change (𝒰.f i).isoOpensRange.inv ≫ 𝒰.f i = W.ι
    rw [← cancel_epi (𝒰.f i).isoOpensRange.hom, Iso.hom_inv_id_assoc]
    exact (Scheme.Hom.isoOpensRange_hom_ι (𝒰.f i)).symm
  let eW : E.obj.restrict W.ι ≅ _root_.SheafOfModules.free (R := W.toScheme.ringCatSheaf) I :=
    (restrictFunctorIsoPullback W.ι).app E.obj ≪≫
      (Scheme.Modules.pullbackCongr hfac.symm).app E.obj ≪≫
      ((Scheme.Modules.pullbackComp isoW.hom (𝒰.f i)).app E.obj).symm ≪≫
      (Scheme.Modules.pullback isoW.hom).mapIso e ≪≫
      ((restrictFunctorIsoPullback isoW.hom).app _).symm ≪≫
      restrictFreeIso isoW.hom I
  exact ⟨W, hyW, I, hI, ⟨eW⟩⟩

private lemma restrict_trivialization {Y : Scheme.{u}} {E : Y.Modules} {V W : Y.Opens}
    (hVW : V ≤ W) {I : Type u}
    (eW : E.restrict W.ι ≅ _root_.SheafOfModules.free (R := W.toScheme.ringCatSheaf) I) :
    Nonempty (E.restrict V.ι ≅ _root_.SheafOfModules.free (R := V.toScheme.ringCatSheaf) I) := by
  let j : V.toScheme ⟶ W.toScheme := Y.homOfLE hVW
  exact ⟨(restrictFunctorCongr (Y.homOfLE_ι hVW).symm).app E ≪≫
    (restrictFunctorComp j W.ι).app E ≪≫
    (restrictFunctor j).mapIso eW ≪≫ restrictFreeIso j I⟩

private lemma card_eq_rank_of_restrict_iso_free {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y)
    {V : Y.Opens} {y : Y} (hy : y ∈ V) {I : Type u} [Finite I]
    (eV : E.obj.restrict V.ι ≅ _root_.SheafOfModules.free (R := V.toScheme.ringCatSheaf) I) :
    Nat.card I = E.rank y := by
  let EV := (FiniteLocallyFreeSheaf.pullback V.ι).obj E
  let eObj : EV.obj ≅ (FiniteLocallyFreeSheaf.free V.toScheme I).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj V.ι E) ≪≫
      ((restrictFunctorIsoPullback V.ι).app E.obj).symm ≪≫
      eV ≪≫ (eqToIso (FiniteLocallyFreeSheaf.free_obj V.toScheme I)).symm
  have hrank := congrArg (fun f ↦ f ⟨y, hy⟩) (FiniteLocallyFreeSheaf.rank_eq_of_iso eObj)
  rw [FiniteLocallyFreeSheaf.rank_free_apply (X := V.toScheme) I ⟨y, hy⟩] at hrank
  have hpb : EV.rank ⟨y, hy⟩ = E.rank y := by
    simpa only [EV, Scheme.Opens.ι_apply] using
      FiniteLocallyFreeSheaf.rank_pullback_apply V.ι E ⟨y, hy⟩
  exact hrank.symm.trans hpb

private lemma exists_section_of_epi_to_free {Z : Scheme.{u}} [IsAffine Z] {A B : Z.Modules}
    [A.IsQuasicoherent] [B.IsQuasicoherent] (q : A ⟶ B) [Epi q] {I : Type u}
    (eB : B ≅ (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I)) :
    ∃ s : B ⟶ A, s ≫ q = 𝟙 B := by
  have hsurj : Function.Surjective (q.app ⊤) :=
    Hom.app_surjective_of_epi_of_isAffineOpen q ⊤ (isAffineOpen_top Z)
  choose u hu using fun i : I ↦ hsurj (B.unitHomEquivTop (_root_.SheafOfModules.ιFree i ≫ eB.inv))
  let desc : (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I) ⟶ A :=
    Cofan.IsColimit.desc (_root_.SheafOfModules.isColimitFreeCofan I)
      (fun i ↦ A.unitHomEquivTop.symm (u i))
  let s : B ⟶ A := eB.hom ≫ desc
  refine ⟨s, ?_⟩
  rw [← cancel_epi eB.inv, Category.comp_id]
  refine Cofan.IsColimit.hom_ext (_root_.SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ ?_
  let ιi : 𝟙_ Z.Modules ⟶
      (show Z.Modules from _root_.SheafOfModules.free (R := Z.ringCatSheaf) I) :=
    _root_.SheafOfModules.ιFree i
  let ui : 𝟙_ Z.Modules ⟶ A := A.unitHomEquivTop.symm (u i)
  have hfac : ιi ≫ desc = ui :=
    Cofan.IsColimit.fac (_root_.SheafOfModules.isColimitFreeCofan I) _ i
  change ιi ≫ eB.inv ≫ s ≫ q = ιi ≫ eB.inv
  have hs_cancel : eB.inv ≫ s = desc :=
    (Category.assoc eB.inv eB.hom desc).symm.trans
      ((congrArg (· ≫ desc) eB.inv_hom_id).trans (Category.id_comp desc))
  calc ιi ≫ eB.inv ≫ s ≫ q
      = ιi ≫ (eB.inv ≫ s) ≫ q := congrArg (ιi ≫ ·) (Category.assoc eB.inv s q).symm
    _ = ιi ≫ desc ≫ q := congrArg (fun α ↦ ιi ≫ α ≫ q) hs_cancel
    _ = (ιi ≫ desc) ≫ q := (Category.assoc ιi desc q).symm
    _ = ui ≫ q := by rw [hfac]
    _ = ιi ≫ eB.inv := by
        apply B.unitHomEquivTop.injective
        exact (unitHomEquivTop_comp A (A.unitHomEquivTop.symm (u i)) q).trans
          ((congrArg (q.app ⊤) (A.unitHomEquivTop.apply_symm_apply (u i))).trans (hu i))

private lemma exists_dual_retraction_of_restrict_section {Y : Scheme.{u}}
    (A B : FiniteLocallyFreeSheaf Y) (q : A ⟶ B) (V : Y.Opens)
    (s : B.obj.restrict V.ι ⟶ A.obj.restrict V.ι)
    (hs : s ≫ (restrictFunctor V.ι).map q.hom = 𝟙 (B.obj.restrict V.ι)) :
    ∃ ρ : A.dual.obj.restrict V.ι ⟶ B.dual.obj.restrict V.ι,
      (restrictFunctor V.ι).map (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫ ρ =
        𝟙 (B.dual.obj.restrict V.ι) := by
  let j := V.ι
  let rp := restrictFunctorIsoPullback j
  let qd : B.dual ⟶ A.dual := FiniteLocallyFreeSheaf.dualFunctor.map q.op
  let t (F : FiniteLocallyFreeSheaf Y) :
      F.obj.restrict j ≅ ((FiniteLocallyFreeSheaf.pullback j).obj F).obj :=
    rp.app F.obj ≪≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j F)).symm
  let eD (F : FiniteLocallyFreeSheaf Y) :
      ((ihom (F.obj.restrict j)).obj (𝟙_ V.toScheme.Modules)) ≅ F.dual.obj.restrict j :=
    let e1 : (ihom (F.obj.restrict j)).obj (𝟙_ V.toScheme.Modules) ≅
        (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback j).obj F)).obj :=
      { hom := (MonoidalClosed.pre (t F).inv).app (𝟙_ V.toScheme.Modules)
        inv := (MonoidalClosed.pre (t F).hom).app (𝟙_ V.toScheme.Modules)
        hom_inv_id := by
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
            MonoidalClosed.pre_id, NatTrans.id_app]
        inv_hom_id := by
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
            MonoidalClosed.pre_id, NatTrans.id_app] }
    let e2 : (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback j).obj F)).obj ≅
        ((FiniteLocallyFreeSheaf.pullback j).obj F.dual).obj :=
      ((Scheme.Modules.isFiniteLocallyFree V.toScheme).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso j F)).symm
    e1 ≪≫ e2 ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j _) ≪≫
      (rp.app F.dual.obj).symm
  have hnat : (eD B).hom ≫ (restrictFunctor j).map qd.hom =
      (MonoidalClosed.pre ((restrictFunctor j).map q.hom)).app (𝟙_ V.toScheme.Modules) ≫
        (eD A).hom := by
    let eA := FiniteLocallyFreeSheaf.pullbackDualIso j A
    let eB := FiniteLocallyFreeSheaf.pullbackDualIso j B
    let qd_j : ((FiniteLocallyFreeSheaf.pullback j).obj B).dual ⟶
        ((FiniteLocallyFreeSheaf.pullback j).obj A).dual :=
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback j).map q).op
    have hpd_raw : (FiniteLocallyFreeSheaf.pullback j).map qd ≫ eA.hom = eB.hom ≫ qd_j :=
      FiniteLocallyFreeSheaf.pullbackDualIso_naturality j q
    have hpd_inv : eB.inv ≫ (FiniteLocallyFreeSheaf.pullback j).map qd = qd_j ≫ eA.inv := by
      refine (cancel_epi eB.hom).mp ((cancel_mono eA.hom).mp ?_)
      have hL : eB.hom ≫ (eB.inv ≫ (FiniteLocallyFreeSheaf.pullback j).map qd) ≫ eA.hom =
          (FiniteLocallyFreeSheaf.pullback j).map qd ≫ eA.hom := by
        rw [← Category.assoc, ← Category.assoc, eB.hom_inv_id, Category.id_comp]
      have hR : eB.hom ≫ (qd_j ≫ eA.inv) ≫ eA.hom = eB.hom ≫ qd_j :=
        congrArg (eB.hom ≫ ·) ((Category.assoc qd_j eA.inv eA.hom).trans
          ((congrArg (qd_j ≫ ·) eA.inv_hom_id).trans (Category.comp_id qd_j)))
      exact hL.trans (hpd_raw.trans hR.symm)
    have hpd : eB.inv.hom ≫ ((FiniteLocallyFreeSheaf.pullback j).map qd).hom =
        (MonoidalClosed.pre ((FiniteLocallyFreeSheaf.pullback j).map q).hom).app
          (𝟙_ V.toScheme.Modules) ≫ eA.inv.hom :=
      congrArg (fun β ↦ β.hom) hpd_inv
    have hnat_t : (restrictFunctor j).map q.hom ≫ (t B).hom =
        (t A).hom ≫ ((FiniteLocallyFreeSheaf.pullback j).map q).hom := by
      dsimp only [t]
      simp only [Iso.trans_hom, Iso.symm_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
        Category.assoc, eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have h1 := congrArg (· ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j B).symm)
        (rp.hom.naturality q.hom)
      simpa only [Iso.app_hom, Category.assoc] using h1
    have hnat_t_inv : (t A).inv ≫ (restrictFunctor j).map q.hom =
        ((FiniteLocallyFreeSheaf.pullback j).map q).hom ≫ (t B).inv := by
      rw [← cancel_epi (t A).hom, Iso.hom_inv_id_assoc, ← cancel_mono (t B).hom, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hnat_t
    have hpre : (MonoidalClosed.pre (t B).inv).app (𝟙_ V.toScheme.Modules) ≫
        (MonoidalClosed.pre ((FiniteLocallyFreeSheaf.pullback j).map q).hom).app
          (𝟙_ V.toScheme.Modules) =
        (MonoidalClosed.pre ((restrictFunctor j).map q.hom)).app (𝟙_ V.toScheme.Modules) ≫
          (MonoidalClosed.pre (t A).inv).app (𝟙_ V.toScheme.Modules) := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← hnat_t_inv, MonoidalClosed.pre_map,
        NatTrans.comp_app]
    have hnat_rp : (rp.app B.dual.obj).inv ≫ (restrictFunctor j).map qd.hom =
        (Scheme.Modules.pullback j).map qd.hom ≫ (rp.app A.dual.obj).inv :=
      (rp.inv.naturality qd.hom).symm
    dsimp only [eD]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    rw [hnat_rp]
    have hpull : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j B.dual) ≫
        (Scheme.Modules.pullback j).map qd.hom =
        ((FiniteLocallyFreeSheaf.pullback j).map qd).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j A.dual) := by
      simp only [FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    rw [← Category.assoc (eqToHom _), hpull, Category.assoc]
    have hιB : ((Scheme.Modules.isFiniteLocallyFree V.toScheme).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso j B)).inv = eB.inv.hom := rfl
    have hιA : ((Scheme.Modules.isFiniteLocallyFree V.toScheme).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso j A)).inv = eA.inv.hom := rfl
    rw [hιB, hιA, ← Category.assoc eB.inv.hom, hpd, Category.assoc]
    rw [← Category.assoc ((MonoidalClosed.pre (t B).inv).app _), hpre, Category.assoc]
  let ρ : A.dual.obj.restrict j ⟶ B.dual.obj.restrict j :=
    (eD A).inv ≫ (MonoidalClosed.pre s).app (𝟙_ V.toScheme.Modules) ≫ (eD B).hom
  refine ⟨ρ, ?_⟩
  change (restrictFunctor j).map qd.hom ≫ ρ = 𝟙 (B.dual.obj.restrict j)
  rw [← cancel_epi (eD B).hom, Category.comp_id, ← Category.assoc, hnat]
  calc ((MonoidalClosed.pre ((restrictFunctor j).map q.hom)).app (𝟙_ V.toScheme.Modules) ≫
          (eD A).hom) ≫ ρ
      = ((MonoidalClosed.pre ((restrictFunctor j).map q.hom)).app (𝟙_ V.toScheme.Modules) ≫
          (MonoidalClosed.pre s).app (𝟙_ V.toScheme.Modules)) ≫ (eD B).hom := by
        simp only [ρ, Category.assoc, Iso.hom_inv_id_assoc]
    _ = (MonoidalClosed.pre (s ≫ (restrictFunctor j).map q.hom)).app (𝟙_ V.toScheme.Modules) ≫
          (eD B).hom := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    _ = (eD B).hom := by
        rw [hs, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]

private lemma pullback_sections_baseChange_comm {X Z : Scheme.{u}} (f : Z ⟶ X)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (α : M ⟶ N)
    (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    let := (f.app U).hom.toAlgebra
    ∀ z : Γ(Z, f ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U),
      (((Scheme.Modules.pullback f).map α).app (f ⁻¹ᵁ U))
        (f.pullbackSectionsEquiv M hU hV z) =
      f.pullbackSectionsEquiv N hU hV (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange
        Γ(Z, f ⁻¹ᵁ U) z) := by
  intro _ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    have hM := (f.pullbackSectionsEquiv M hU hV).map_add x y
    have hN := (f.pullbackSectionsEquiv N hU hV).map_add
      (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange Γ(Z, f ⁻¹ᵁ U) x)
      (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange Γ(Z, f ⁻¹ᵁ U) y)
    have hB := (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange
      Γ(Z, f ⁻¹ᵁ U)).map_add x y
    exact (congrArg _ hM).trans ((_root_.map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (hN.symm.trans (congrArg _ hB.symm))))
  | tmul r m =>
    have hsm : r ⊗ₜ[Γ(X, U)] m = r • ((1 : Γ(Z, f ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hM := (f.pullbackSectionsEquiv M hU hV).map_smul r ((1 : Γ(Z, f ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m)
    have hB := (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange
      Γ(Z, f ⁻¹ᵁ U)).map_smul r ((1 : Γ(Z, f ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m)
    have hN := (f.pullbackSectionsEquiv N hU hV).map_smul r
      (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange Γ(Z, f ⁻¹ᵁ U)
        ((1 : Γ(Z, f ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m))
    have h1 : (((Scheme.Modules.pullback f).map α).app (f ⁻¹ᵁ U))
          (f.pullbackSectionsEquiv M hU hV ((1 : Γ(Z, f ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m)) =
        f.pullbackSectionsEquiv N hU hV
          (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange Γ(Z, f ⁻¹ᵁ U)
            ((1 : Γ(Z, f ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m)) :=
      (congrArg _ (f.pullbackSectionsEquiv_one_tmul M hU hV m)).trans <|
      (Scheme.Hom.pullbackSections_naturality f M U α m).trans <|
      (f.pullbackSectionsEquiv_one_tmul N hU hV (α.app U m)).symm.trans <|
      congrArg (f.pullbackSectionsEquiv N hU hV)
        (LinearMap.baseChange_tmul (A := Γ(Z, f ⁻¹ᵁ U))
          (f := ((Scheme.Modules.sectionsFunctor U).map α).hom) (1 : Γ(Z, f ⁻¹ᵁ U)) m).symm
    exact (congrArg (fun t ↦ (((Scheme.Modules.pullback f).map α).app (f ⁻¹ᵁ U))
      (f.pullbackSectionsEquiv M hU hV t)) hsm).trans <|
      (congrArg _ hM).trans <|
      (((Scheme.Modules.pullback f).map α).app_smul r _).trans <|
      (congrArg (r • ·) h1).trans <|
      hN.symm.trans <|
      (congrArg _ hB.symm).trans <|
      congrArg (fun t ↦ f.pullbackSectionsEquiv N hU hV
        (((Scheme.Modules.sectionsFunctor U).map α).hom.baseChange Γ(Z, f ⁻¹ᵁ U) t)) hsm.symm

private lemma baseChange_comp_ne_zero_of_kerDimIdeal_top {R S K : Type u}
    [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra S K] [Algebra R K]
    [IsScalarTower R S K]
    {EU FU EV FV QV : Type u}
    [AddCommGroup EU] [Module R EU] [Module.Free R EU] [Module.Finite R EU]
    [AddCommGroup FU] [Module R FU] [Module.Free R FU]
    [AddCommGroup EV] [Module S EV] [AddCommGroup FV] [Module S FV]
    [AddCommGroup QV] [Module S QV]
    {φU : EU →ₗ[R] FU} {p : ℕ} (htop : φU.kerDimIdeal p = ⊤)
    (eSecE : S ⊗[R] EU ≃ₗ[S] EV) (eSecF : S ⊗[R] FU ≃ₗ[S] FV)
    {φV : EV →ₗ[S] FV}
    (hφV_eq : φV.comp eSecE.toLinearMap = eSecF.toLinearMap.comp (φU.baseChange S))
    {ιQT : QV →ₗ[S] EV} {ρT : EV →ₗ[S] QV} (hρι : ρT.comp ιQT = LinearMap.id)
    {IQd : Type u} [Fintype IQd] (bQ : Module.Basis IQd S QV) (hcardQd : Fintype.card IQd = p) :
    (φV.comp ιQT).baseChange K ≠ 0 := by
  intro hzero
  have hιK_inj : Function.Injective (ιQT.baseChange K) := by
    have hcomp : (ρT.baseChange K).comp (ιQT.baseChange K) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hρι, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (LinearMap.congr_fun hcomp)
  have hfinQ : Module.finrank K (K ⊗[S] QV) = p := by
    rw [Module.finrank_eq_card_basis (bQ.baseChange K), hcardQd]
  have hfinRange : Module.finrank K (LinearMap.range (ιQT.baseChange K)) = p := by
    rw [LinearMap.finrank_range_of_inj hιK_inj, hfinQ]
  have hleKer : LinearMap.range (ιQT.baseChange K) ≤ LinearMap.ker (φV.baseChange K) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hzero,
      LinearMap.zero_apply]
  let eEK : K ⊗[R] EU ≃ₗ[K] K ⊗[S] EV :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K EU).symm.trans
      (eSecE.baseChange S K (S ⊗[R] EU) EV)
  let eFK : K ⊗[R] FU ≃ₗ[K] K ⊗[S] FV :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K FU).symm.trans
      (eSecF.baseChange S K (S ⊗[R] FU) FV)
  have hfinKerV : p ≤ Module.finrank K (LinearMap.ker (φV.baseChange K)) := by
    have : FiniteDimensional K (K ⊗[S] EV) := LinearEquiv.finiteDimensional eEK
    rw [← hfinRange]
    exact Submodule.finrank_mono hleKer
  have hconj : (φV.baseChange K).comp eEK.toLinearMap =
      eFK.toLinearMap.comp (φU.baseChange K) := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro a m
    change (φV.baseChange K) (a ⊗ₜ[S] eSecE ((1 : S) ⊗ₜ[R] m)) =
      a ⊗ₜ[S] eSecF ((1 : S) ⊗ₜ[R] φU m)
    rw [LinearMap.baseChange_tmul]
    have hstep := LinearMap.congr_fun hφV_eq ((1 : S) ⊗ₜ[R] m)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul]
      at hstep
    rw [hstep]
  have hkerEquiv : LinearMap.ker (φU.baseChange K) ≃ₗ[K] LinearMap.ker (φV.baseChange K) :=
    { toFun := fun x ↦ ⟨eEK x.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.congr_fun hconj x.1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
        rw [h, LinearMap.mem_ker.mp x.2, map_zero]⟩
      invFun := fun y ↦ ⟨eEK.symm y.1, by
        rw [LinearMap.mem_ker]
        apply eFK.injective
        have h := LinearMap.congr_fun hconj (eEK.symm y.1)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply] at h
        rw [← h, LinearMap.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eEK.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eEK.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eEK x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul eEK c x.1) }
  have hfinKerU : p ≤ Module.finrank K (LinearMap.ker (φU.baseChange K)) := by
    rw [LinearEquiv.finrank_eq hkerEquiv]
    exact hfinKerV
  have hbot : (φU.baseChange K).kerDimIdeal p = ⊥ :=
    (LinearMap.kerDimIdeal_eq_bot_iff (φU.baseChange K)).mpr hfinKerU
  have htopK : (φU.baseChange K).kerDimIdeal p = ⊤ := by
    rw [LinearMap.kerDimIdeal_baseChange, htop, Ideal.map_top]
  exact top_ne_bot (htopK.symm.trans hbot)

/-- Given trivializations of `Q.dual` and `Fp` over an open `V ∋ y` and nonvanishing of
`ψ` in the residue field `κ(y)`, construct a local retraction of the pairing section
`η ≫ (Q ◁ ψ)` around `y`. -/
private lemma exists_local_retraction_of_baseChange_ne_zero {Y : Scheme.{u}}
    (Q Fp : FiniteLocallyFreeSheaf Y) (ψ : Q.dual ⟶ Fp)
    (y : Y) (V : Y.Opens) (z : V.toScheme) (hz : V.ι.base z = y) (T : V.toScheme.Opens)
    (hzT : z ∈ T)
    {IQd IF : Type u} [Finite IQd] [Finite IF]
    (eQd : Q.dual.obj.restrict V.ι ≅ SheafOfModules.free IQd)
    (eF : Fp.obj.restrict V.ι ≅ SheafOfModules.free IF)
    (hψK_ne :
      let : Algebra Γ(V.toScheme, T) (V.toScheme.residueField z) :=
        (V.toScheme.evaluation T z hzT).hom.toAlgebra
      (ModuleCat.Hom.hom ((sectionsFunctor T).map ((restrictFunctor V.ι).map ψ.hom))).baseChange
          (V.toScheme.residueField z) ≠ 0) :
    let := FiniteLocallyFreeSheaf.exactPairingObjDual Q
    let s : 𝟙_ Y.Modules ⟶ Q.obj ⊗ Fp.obj := η_ Q.obj Q.dual.obj ≫ (Q.obj ◁ ψ.hom)
    ∃ (U : Y.Opens) (_ : y ∈ U)
      (r : (Q.obj ⊗ Fp.obj).restrict U.ι ⟶ 𝟙_ U.toScheme.Modules),
      (restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map s ≫ r =
        𝟙 (𝟙_ U.toScheme.Modules) := by
  intro _ s
  have : Fintype IQd := Fintype.ofFinite IQd
  have : Fintype IF := Fintype.ofFinite IF
  let K := V.toScheme.residueField z
  let : Algebra Γ(V.toScheme, T) K := (V.toScheme.evaluation T z hzT).hom.toAlgebra
  let ψT : Γ(Q.dual.obj.restrict V.ι, T) →ₗ[Γ(V.toScheme, T)] Γ(Fp.obj.restrict V.ι, T) :=
    ModuleCat.Hom.hom ((sectionsFunctor T).map ((restrictFunctor V.ι).map ψ.hom))
  let bQ : Module.Basis IQd Γ(V.toScheme, T) Γ(Q.dual.obj.restrict V.ι, T) :=
    freeBasisOfIso eQd T
  let bF : Module.Basis IF Γ(V.toScheme, T) Γ(Fp.obj.restrict V.ι, T) :=
    freeBasisOfIso eF T
  have hexEntry : ∃ (i : IQd) (j : IF),
      V.toScheme.evaluation T z hzT (bF.repr (ψT (bQ i)) j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hψK_ne' : ψT.baseChange K ≠ 0 := hψK_ne
    apply hψK_ne'
    apply (bQ.baseChange K).ext
    intro i
    rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, LinearMap.zero_apply]
    have hexp : ψT (bQ i) = ∑ j : IF, bF.repr (ψT (bQ i)) j • bF j := (bF.sum_repr _).symm
    rw [hexp, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsm1 : (1 : K) ⊗ₜ[Γ(V.toScheme, T)] (bF.repr (ψT (bQ i)) j • bF j) =
        (bF.repr (ψT (bQ i)) j • (1 : K)) ⊗ₜ[Γ(V.toScheme, T)] bF j :=
      (TensorProduct.tmul_smul _ _ _).trans (TensorProduct.smul_tmul' _ _ _)
    rw [hsm1, Algebra.smul_def, mul_one]
    change (V.toScheme.evaluation T z hzT (bF.repr (ψT (bQ i)) j)) ⊗ₜ[Γ(V.toScheme, T)] bF j = 0
    rw [hall i j, TensorProduct.zero_tmul]
  obtain ⟨i, j, hij⟩ := hexEntry
  let aV : 𝟙_ V.toScheme.Modules ⟶ Q.dual.obj.restrict V.ι := freeIncl eQd i
  let bV : Fp.obj.restrict V.ι ⟶ 𝟙_ V.toScheme.Modules := freeCoord eF j
  let uV : 𝟙_ V.toScheme.Modules ⟶ 𝟙_ V.toScheme.Modules :=
    aV ≫ (restrictFunctor V.ι).map ψ.hom ≫ bV
  let gVal : Γ(V.toScheme, T) := uV.app T (1 : Γ(V.toScheme, T))
  have hg_eq : gVal = bF.repr (ψT (bQ i)) j := by
    dsimp only [gVal]
    rw [freeBasisOfIso_repr_apply, freeBasisOfIso_apply]
    rfl
  let Wv : V.toScheme.Opens := V.toScheme.basicOpen gVal
  have hzWv : z ∈ Wv := by
    dsimp only [Wv]
    rw [← V.toScheme.evaluation_ne_zero_iff_mem_basicOpen z hzT, hg_eq]
    exact hij
  have huW : IsIso ((restrictUnitIsoMod Wv.ι).inv ≫ (restrictFunctor Wv.ι).map uV ≫
      (restrictUnitIsoMod Wv.ι).hom) :=
    isIso_restrict_basicOpen_of_unitEnd T uV
  let kMap : Wv.toScheme ⟶ Y := Wv.ι ≫ V.ι
  let eComp := restrictFunctorComp Wv.ι V.ι
  let aW : 𝟙_ Wv.toScheme.Modules ⟶ (restrictFunctor kMap).obj Q.dual.obj :=
    (restrictUnitIsoMod Wv.ι).inv ≫ (restrictFunctor Wv.ι).map aV ≫ (eComp.inv.app Q.dual.obj)
  let bW : (restrictFunctor kMap).obj Fp.obj ⟶ 𝟙_ Wv.toScheme.Modules :=
    eComp.hom.app Fp.obj ≫ (restrictFunctor Wv.ι).map bV ≫ (restrictUnitIsoMod Wv.ι).hom
  have haWbW : aW ≫ (restrictFunctor kMap).map ψ.hom ≫ bW =
      (restrictUnitIsoMod Wv.ι).inv ≫ (restrictFunctor Wv.ι).map uV ≫
        (restrictUnitIsoMod Wv.ι).hom := by
    have hnatComp : (eComp.inv.app Q.dual.obj) ≫ (restrictFunctor kMap).map ψ.hom ≫
        eComp.hom.app Fp.obj =
        (restrictFunctor Wv.ι).map ((restrictFunctor V.ι).map ψ.hom) :=
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ eComp.hom.app Fp.obj) (eComp.inv.naturality ψ.hom).symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((restrictFunctor Wv.ι).map ((restrictFunctor V.ι).map ψ.hom) ≫ ·)
        (eComp.inv_hom_id_app Fp.obj)).trans <|
      Category.comp_id ((restrictFunctor Wv.ι).map ((restrictFunctor V.ι).map ψ.hom))
    have hu_map : (restrictFunctor Wv.ι).map aV ≫
          (restrictFunctor Wv.ι).map ((restrictFunctor V.ι).map ψ.hom) ≫
          (restrictFunctor Wv.ι).map bV =
        (restrictFunctor Wv.ι).map uV :=
      (congrArg ((restrictFunctor Wv.ι).map aV ≫ ·)
        ((restrictFunctor Wv.ι).map_comp _ _).symm).trans
        ((restrictFunctor Wv.ι).map_comp aV _).symm
    let eMid := (eComp.inv.app Q.dual.obj) ≫ (restrictFunctor kMap).map ψ.hom ≫ eComp.hom.app Fp.obj
    have hstep1 : aW ≫ (restrictFunctor kMap).map ψ.hom ≫ bW =
        (restrictUnitIsoMod Wv.ι).inv ≫ (restrictFunctor Wv.ι).map aV ≫ eMid ≫
          (restrictFunctor Wv.ι).map bV ≫ (restrictUnitIsoMod Wv.ι).hom := by
      dsimp only [aW, bW, eMid]
      exact (Category.assoc _ _ _).trans <|
        congrArg ((restrictUnitIsoMod Wv.ι).inv ≫ ·) <|
        (Category.assoc _ _ _).trans <|
        congrArg ((restrictFunctor Wv.ι).map aV ≫ ·) <|
        (congrArg (eComp.inv.app Q.dual.obj ≫ ·) (Category.assoc _ _ _).symm).trans
          (Category.assoc _ _ _).symm
    have hstep2 : (restrictUnitIsoMod Wv.ι).inv ≫ (restrictFunctor Wv.ι).map aV ≫ eMid ≫
          (restrictFunctor Wv.ι).map bV ≫ (restrictUnitIsoMod Wv.ι).hom =
        (restrictUnitIsoMod Wv.ι).inv ≫
          ((restrictFunctor Wv.ι).map aV ≫
            (restrictFunctor Wv.ι).map ((restrictFunctor V.ι).map ψ.hom) ≫
            (restrictFunctor Wv.ι).map bV) ≫ (restrictUnitIsoMod Wv.ι).hom := by
      dsimp only [eMid]
      rw [hnatComp]
      exact congrArg ((restrictUnitIsoMod Wv.ι).inv ≫ ·) <|
        (congrArg ((restrictFunctor Wv.ι).map aV ≫ ·)
          (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    exact hstep1.trans (hstep2.trans (congrArg (fun α ↦ (restrictUnitIsoMod Wv.ι).inv ≫ α ≫
      (restrictUnitIsoMod Wv.ι).hom) hu_map))
  have huW' : IsIso (aW ≫ (restrictFunctor kMap).map ψ.hom ≫ bW) := by
    rw [haWbW]
    exact huW
  obtain ⟨rW, hrW⟩ := exists_retraction_of_pairing_isIso kMap Q Fp ψ aW bW huW'
  obtain ⟨rOpen, hrOpen⟩ := exists_retraction_opensRange kMap s rW hrW
  exact ⟨kMap.opensRange, ⟨⟨z, hzWv⟩, by change V.ι.base (Wv.ι.base ⟨z, hzWv⟩) = y; exact hz⟩,
    rOpen, hrOpen⟩

private lemma rank_dual_eq_of_restrict_iso_free {Y : Scheme.{u}}
    (Q : FiniteLocallyFreeSheaf Y) {V : Y.Opens} {y : Y} (hyV : y ∈ V)
    {IQ : Type u} [Finite IQ]
    (eQ : Q.obj.restrict V.ι ≅ _root_.SheafOfModules.free (R := V.toScheme.ringCatSheaf) IQ) :
    Q.dual.rank y = Q.rank y := by
  have : Fintype IQ := Fintype.ofFinite IQ
  have hfreeDual : Q.dual.obj.restrict V.ι ≅
      _root_.SheafOfModules.free (R := V.toScheme.ringCatSheaf) IQ := by
    let rp := restrictFunctorIsoPullback V.ι
    let iso1 : ((FiniteLocallyFreeSheaf.pullback V.ι).obj Q).obj ≅
        (FiniteLocallyFreeSheaf.free V.toScheme IQ).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj V.ι Q) ≪≫
        (rp.app Q.obj).symm ≪≫ eQ ≪≫
        (eqToIso (FiniteLocallyFreeSheaf.free_obj V.toScheme IQ)).symm
    let isoFLF : (FiniteLocallyFreeSheaf.pullback V.ι).obj Q ≅
        FiniteLocallyFreeSheaf.free V.toScheme IQ :=
      ObjectProperty.isoMk _ iso1
    let isoDual : ((FiniteLocallyFreeSheaf.pullback V.ι).obj Q.dual).obj ≅
        (FiniteLocallyFreeSheaf.free V.toScheme IQ).obj :=
      ((Scheme.Modules.isFiniteLocallyFree V.toScheme).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso V.ι Q ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso isoFLF.op).symm ≪≫
          (FiniteLocallyFreeSheaf.freeIsoDual V.toScheme IQ).symm))
    exact rp.app Q.dual.obj ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj V.ι Q.dual)).symm ≪≫
      isoDual ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj V.toScheme IQ)
  exact (card_eq_rank_of_restrict_iso_free Q.dual hyV hfreeDual).symm.trans
    (card_eq_rank_of_restrict_iso_free Q hyV eQ)

private lemma pullback_phi_baseChange_eq {X Y : Scheme.{u}} (π : Y ⟶ X)
    (E F : FiniteLocallyFreeSheaf X) (φ : E ⟶ F)
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens)
    (hVT : IsAffineOpen ((V.ι ≫ π) ⁻¹ᵁ U)) :
    let f : V.toScheme ⟶ X := V.ι ≫ π
    let T : V.toScheme.Opens := f ⁻¹ᵁ U
    let : Algebra Γ(X, U) Γ(V.toScheme, T) := (f.app U).hom.toAlgebra
    ∃ (eSecE : Γ(V.toScheme, T) ⊗[Γ(X, U)] Γ(E.obj, U) ≃ₗ[Γ(V.toScheme, T)]
          Γ(((FiniteLocallyFreeSheaf.pullback π).obj E).obj.restrict V.ι, T))
      (eSecF : Γ(V.toScheme, T) ⊗[Γ(X, U)] Γ(F.obj, U) ≃ₗ[Γ(V.toScheme, T)]
          Γ(((FiniteLocallyFreeSheaf.pullback π).obj F).obj.restrict V.ι, T)),
      ((Scheme.Modules.sectionsFunctor T).map
          ((restrictFunctor V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom)).hom.comp
        eSecE.toLinearMap =
      eSecF.toLinearMap.comp
        (((Scheme.Modules.sectionsFunctor U).map φ.hom).hom.baseChange Γ(V.toScheme, T)) := by
  intro f T _
  let Ep := (FiniteLocallyFreeSheaf.pullback π).obj E
  let Fp := (FiniteLocallyFreeSheaf.pullback π).obj F
  let R := Γ(X, U)
  let S := Γ(V.toScheme, T)
  have : E.obj.IsQuasicoherent :=
    (fun M : FiniteLocallyFreeSheaf X ↦ (inferInstance : M.obj.IsQuasicoherent)) E
  have : F.obj.IsQuasicoherent :=
    (fun M : FiniteLocallyFreeSheaf X ↦ (inferInstance : M.obj.IsQuasicoherent)) F
  let ePull (M : FiniteLocallyFreeSheaf X) :
      ((FiniteLocallyFreeSheaf.pullback π).obj M).obj.restrict V.ι ≅
        (Scheme.Modules.pullback f).obj M.obj :=
    (restrictFunctorIsoPullback V.ι).app _ ≪≫
      (Scheme.Modules.pullback V.ι).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π M)) ≪≫
      (Scheme.Modules.pullbackComp V.ι π).app M.obj
  have hnatPull : (ePull E).hom ≫ (Scheme.Modules.pullback f).map φ.hom =
      (restrictFunctor V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom ≫
        (ePull F).hom := by
    have h1 : (Scheme.Modules.pullbackComp V.ι π).hom.app E.obj ≫
          (Scheme.Modules.pullback f).map φ.hom =
        (Scheme.Modules.pullback V.ι).map ((Scheme.Modules.pullback π).map φ.hom) ≫
          (Scheme.Modules.pullbackComp V.ι π).hom.app F.obj :=
      ((Scheme.Modules.pullbackComp V.ι π).hom.naturality φ.hom).symm
    have hpbφ : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) ≫
        (Scheme.Modules.pullback π).map φ.hom =
        ((FiniteLocallyFreeSheaf.pullback π).map φ).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π F) := by
      simp only [FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    have h2 : (Scheme.Modules.pullback V.ι).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≫
        (Scheme.Modules.pullback V.ι).map ((Scheme.Modules.pullback π).map φ.hom) =
        (Scheme.Modules.pullback V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom ≫
        (Scheme.Modules.pullback V.ι).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π F)) :=
      ((Scheme.Modules.pullback V.ι).map_comp _ _).symm.trans <|
      (congrArg (Scheme.Modules.pullback V.ι).map hpbφ).trans
        ((Scheme.Modules.pullback V.ι).map_comp _ _)
    have h3 : ((restrictFunctorIsoPullback V.ι).app Ep.obj).hom ≫
        (Scheme.Modules.pullback V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom =
        (restrictFunctor V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom ≫
        ((restrictFunctorIsoPullback V.ι).app Fp.obj).hom :=
      ((restrictFunctorIsoPullback V.ι).hom.naturality
        ((FiniteLocallyFreeSheaf.pullback π).map φ).hom).symm
    let a1 := ((restrictFunctorIsoPullback V.ι).app Ep.obj).hom
    let a2 := (Scheme.Modules.pullback V.ι).map
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E))
    let a3 := (Scheme.Modules.pullbackComp V.ι π).hom.app E.obj
    let b1 := ((restrictFunctorIsoPullback V.ι).app Fp.obj).hom
    let b2 := (Scheme.Modules.pullback V.ι).map
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π F))
    let b3 := (Scheme.Modules.pullbackComp V.ι π).hom.app F.obj
    calc (ePull E).hom ≫ (Scheme.Modules.pullback f).map φ.hom
        = a1 ≫ a2 ≫ (a3 ≫ (Scheme.Modules.pullback f).map φ.hom) := by
          dsimp only [ePull, a1, a2, a3, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
          exact (Category.assoc _ _ _).trans (congrArg (a1 ≫ ·) (Category.assoc _ _ _))
      _ = a1 ≫ (a2 ≫ (Scheme.Modules.pullback V.ι).map ((Scheme.Modules.pullback π).map φ.hom)) ≫
            b3 :=
          (congrArg (fun α ↦ a1 ≫ a2 ≫ α) h1).trans
            (congrArg (a1 ≫ ·) (Category.assoc _ _ _).symm)
      _ = (a1 ≫ (Scheme.Modules.pullback V.ι).map
            ((FiniteLocallyFreeSheaf.pullback π).map φ).hom) ≫ b2 ≫ b3 :=
          (congrArg (fun α ↦ a1 ≫ α ≫ b3) h2).trans <|
          (congrArg (a1 ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = (restrictFunctor V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom ≫
            (ePull F).hom :=
          (congrArg (· ≫ b2 ≫ b3) h3).trans (Category.assoc _ _ _)
  let eSecE : S ⊗[R] Γ(E.obj, U) ≃ₗ[S] Γ(Ep.obj.restrict V.ι, T) :=
    (f.pullbackSectionsEquiv E.obj hU hVT).trans
      (((Scheme.Modules.sectionsFunctor T).mapIso (ePull E).symm).toLinearEquiv)
  let eSecF : S ⊗[R] Γ(F.obj, U) ≃ₗ[S] Γ(Fp.obj.restrict V.ι, T) :=
    (f.pullbackSectionsEquiv F.obj hU hVT).trans
      (((Scheme.Modules.sectionsFunctor T).mapIso (ePull F).symm).toLinearEquiv)
  let φU : Γ(E.obj, U) →ₗ[R] Γ(F.obj, U) :=
    ((Scheme.Modules.sectionsFunctor U).map φ.hom).hom
  let φV : Γ(Ep.obj.restrict V.ι, T) →ₗ[S] Γ(Fp.obj.restrict V.ι, T) :=
    ((Scheme.Modules.sectionsFunctor T).map
      ((restrictFunctor V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom)).hom
  refine ⟨eSecE, eSecF, ?_⟩
  ext x
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eSecE, eSecF,
    LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom, Iso.symm_hom]
  have hnatSec : φV (((ePull E).inv.app T) (f.pullbackSectionsEquiv E.obj hU hVT x)) =
      ((ePull F).inv.app T) (((Scheme.Modules.pullback f).map φ.hom).app T
        (f.pullbackSectionsEquiv E.obj hU hVT x)) := by
    have hinv : (ePull E).inv ≫
        (restrictFunctor V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom =
        (Scheme.Modules.pullback f).map φ.hom ≫ (ePull F).inv := by
      rw [← cancel_epi (ePull E).hom, Iso.hom_inv_id_assoc, ← cancel_mono (ePull F).hom,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hnatPull.symm
    exact congrArg (fun α : (Scheme.Modules.pullback f).obj E.obj ⟶ Fp.obj.restrict V.ι ↦
      α.app T (f.pullbackSectionsEquiv E.obj hU hVT x)) hinv
  exact hnatSec.trans
    (congrArg ((ePull F).inv.app T) (pullback_sections_baseChange_comm f φ.hom U hU hVT x))

/-- **Main local splitting theorem**: if `φ : E₀.dual ⟶ F₀` has `HasKerDimIdealTop φ p`, then
for any rank-`p` quotient bundle `q : π^* E₀ ↠ Q` on a scheme `Y` over `X`, the induced global
section `s : 𝒪_Y ⟶ Q ⊗ π^* F₀` is locally split (`IsLocallySplitSection s`). -/
theorem isLocallySplitSection_of_hasKerDimIdealTop {X Y : Scheme.{u}} (π : Y ⟶ X)
    (E₀ F₀ : FiniteLocallyFreeSheaf X) (φ : E₀.dual ⟶ F₀) {p : ℕ}
    (hφ : HasKerDimIdealTop φ p)
    (Q : FiniteLocallyFreeSheaf Y) (q : (FiniteLocallyFreeSheaf.pullback π).obj E₀ ⟶ Q)
    (hq : Epi q.hom) (hrankQ : ∀ y : Y, Q.rank y = p) :
    let := FiniteLocallyFreeSheaf.exactPairingObjDual Q
    let ψ : Q.dual ⟶ (FiniteLocallyFreeSheaf.pullback π).obj F₀ :=
      FiniteLocallyFreeSheaf.dualFunctor.map q.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π E₀).inv ≫
        (FiniteLocallyFreeSheaf.pullback π).map φ
    IsLocallySplitSection (η_ Q.obj Q.dual.obj ≫ (Q.obj ◁ ψ.hom)) := by
  intro _ ψ y
  let Fp := (FiniteLocallyFreeSheaf.pullback π).obj F₀
  let Ep := (FiniteLocallyFreeSheaf.pullback π).obj E₀
  let Edp := (FiniteLocallyFreeSheaf.pullback π).obj E₀.dual
  let ιQ : Q.dual ⟶ Edp :=
    FiniteLocallyFreeSheaf.dualFunctor.map q.op ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso π E₀).inv
  let s : 𝟙_ Y.Modules ⟶ Q.obj ⊗ Fp.obj := η_ Q.obj Q.dual.obj ≫ (Q.obj ◁ ψ.hom)
  obtain ⟨U, hU, hxU, hEfree, hEfin, hFfree, hFfin, htop⟩ := hφ (π y)
  obtain ⟨W1, hyW1, IQ, hIQfin, ⟨eQ1⟩⟩ := exists_trivializing_open Q y
  obtain ⟨W2, hyW2, IQd, hIQdfin, ⟨eQd1⟩⟩ := exists_trivializing_open Q.dual y
  obtain ⟨W3, hyW3, IF, hIFfin, ⟨eF1⟩⟩ := exists_trivializing_open Fp y
  let Wopen : Y.Opens := (π ⁻¹ᵁ U) ⊓ W1 ⊓ W2 ⊓ W3
  have hyWopen : y ∈ Wopen := ⟨⟨⟨hxU, hyW1⟩, hyW2⟩, hyW3⟩
  obtain ⟨_, ⟨V0, hV, rfl⟩, hyV, hVWopen⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyWopen Wopen.2
  let V : Y.Opens := V0
  have hVU : V ≤ π ⁻¹ᵁ U := fun z hz ↦ (hVWopen hz).1.1.1
  have hVW1 : V ≤ W1 := fun z hz ↦ (hVWopen hz).1.1.2
  have hVW2 : V ≤ W2 := fun z hz ↦ (hVWopen hz).1.2
  have hVW3 : V ≤ W3 := fun z hz ↦ (hVWopen hz).2
  have : IsAffine V.toScheme := hV
  have : Fintype IQd := Fintype.ofFinite IQd
  have : Fintype IF := Fintype.ofFinite IF
  obtain ⟨eQ⟩ := restrict_trivialization hVW1 eQ1
  obtain ⟨eQd⟩ := restrict_trivialization hVW2 eQd1
  obtain ⟨eF⟩ := restrict_trivialization hVW3 eF1
  have hcardQd : Fintype.card IQd = p := by
    rw [← Nat.card_eq_fintype_card, card_eq_rank_of_restrict_iso_free Q.dual hyV eQd]
    exact (rank_dual_eq_of_restrict_iso_free Q hyV eQ).trans (hrankQ y)
  -- Split `q|_V` and dualize to obtain a retraction of `ιQ|_V`.
  have : Epi ((restrictFunctor V.ι).map q.hom) := inferInstance
  obtain ⟨sQ, hsQ⟩ := exists_section_of_epi_to_free ((restrictFunctor V.ι).map q.hom) eQ
  obtain ⟨ρ0, hρ0⟩ := exists_dual_retraction_of_restrict_section Ep Q q V sQ hsQ
  let ρV : Edp.obj.restrict V.ι ⟶ Q.dual.obj.restrict V.ι :=
    (restrictFunctor V.ι).map (FiniteLocallyFreeSheaf.pullbackDualIso π E₀).hom.hom ≫ ρ0
  let dq : Q.dual ⟶ Ep.dual := FiniteLocallyFreeSheaf.dualFunctor.map q.op
  let pdi := FiniteLocallyFreeSheaf.pullbackDualIso π E₀
  have hρV : (restrictFunctor V.ι).map ιQ.hom ≫ ρV = 𝟙 (Q.dual.obj.restrict V.ι) := by
    have hcomp : (restrictFunctor V.ι).map ιQ.hom =
        (restrictFunctor V.ι).map dq.hom ≫ (restrictFunctor V.ι).map pdi.inv.hom :=
      (restrictFunctor V.ι).map_comp dq.hom pdi.inv.hom
    have hcancel : (restrictFunctor V.ι).map pdi.inv.hom ≫ (restrictFunctor V.ι).map pdi.hom.hom =
        𝟙 (Ep.dual.obj.restrict V.ι) :=
      ((restrictFunctor V.ι).map_comp pdi.inv.hom pdi.hom.hom).symm.trans <|
      (congrArg (restrictFunctor V.ι).map (congrArg (fun α ↦ α.hom) pdi.inv_hom_id)).trans
        ((restrictFunctor V.ι).map_id _)
    calc (restrictFunctor V.ι).map ιQ.hom ≫ ρV
        = (restrictFunctor V.ι).map dq.hom ≫
            ((restrictFunctor V.ι).map pdi.inv.hom ≫ (restrictFunctor V.ι).map pdi.hom.hom) ≫
            ρ0 := by
          rw [hcomp]
          exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
      _ = (restrictFunctor V.ι).map dq.hom ≫ ρ0 := by rw [hcancel, Category.id_comp]
      _ = 𝟙 (Q.dual.obj.restrict V.ι) := hρ0
  -- Base-change setup along `f = V.ι ≫ π : V ⟶ X` at `T = f ⁻¹ᵁ U = ⊤`.
  let f : V.toScheme ⟶ X := V.ι ≫ π
  let T : V.toScheme.Opens := f ⁻¹ᵁ U
  have hT : T = ⊤ := eq_top_iff.mpr fun v _ ↦ hVU v.2
  have hVT : IsAffineOpen T := hT ▸ isAffineOpen_top V.toScheme
  let R := Γ(X, U)
  let S := Γ(V.toScheme, T)
  let z : V.toScheme := ⟨y, hyV⟩
  have hzT : z ∈ T := hT.symm ▸ trivial
  let K := V.toScheme.residueField z
  let : Algebra R S := (f.app U).hom.toAlgebra
  let : Algebra S K := (V.toScheme.evaluation T z hzT).hom.toAlgebra
  let : Algebra R K := ((V.toScheme.evaluation T z hzT).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Free R Γ(E₀.dual.obj, U) := hEfree
  let : Module.Finite R Γ(E₀.dual.obj, U) := hEfin
  let : Module.Free R Γ(F₀.obj, U) := hFfree
  let : Module.Finite R Γ(F₀.obj, U) := hFfin
  obtain ⟨eSecE, eSecF, hφV_eq⟩ := pullback_phi_baseChange_eq π E₀.dual F₀ φ U hU V hVT
  let φV : Γ(Edp.obj.restrict V.ι, T) →ₗ[S] Γ(Fp.obj.restrict V.ι, T) :=
    ((Scheme.Modules.sectionsFunctor T).map
      ((restrictFunctor V.ι).map ((FiniteLocallyFreeSheaf.pullback π).map φ).hom)).hom
  -- Base-change to `K`: `ψ_T.baseChange K ≠ 0`.
  let ιQT : Γ(Q.dual.obj.restrict V.ι, T) →ₗ[S] Γ(Edp.obj.restrict V.ι, T) :=
    ((Scheme.Modules.sectionsFunctor T).map ((restrictFunctor V.ι).map ιQ.hom)).hom
  let ρT : Γ(Edp.obj.restrict V.ι, T) →ₗ[S] Γ(Q.dual.obj.restrict V.ι, T) :=
    ((Scheme.Modules.sectionsFunctor T).map ρV).hom
  have hρι : ρT.comp ιQT = LinearMap.id := by
    ext x
    have h := congrArg (fun α ↦ α.app T x) hρV
    exact h
  let ψT : Γ(Q.dual.obj.restrict V.ι, T) →ₗ[S] Γ(Fp.obj.restrict V.ι, T) :=
    ((Scheme.Modules.sectionsFunctor T).map ((restrictFunctor V.ι).map ψ.hom)).hom
  have hψT : ψT = φV.comp ιQT := by
    ext x
    have hψ_assoc : ψ.hom = ιQ.hom ≫ ((FiniteLocallyFreeSheaf.pullback π).map φ).hom :=
      (Category.assoc _ _ _).symm
    change (((restrictFunctor V.ι).map ψ.hom).app T) x = _
    rw [hψ_assoc, Functor.map_comp]
    rfl
  let bQ : Module.Basis IQd S Γ(Q.dual.obj.restrict V.ι, T) := freeBasisOfIso eQd T
  have hψK_ne : ψT.baseChange K ≠ 0 := by
    rw [hψT]
    exact baseChange_comp_ne_zero_of_kerDimIdeal_top htop eSecE eSecF hφV_eq hρι bQ hcardQd
  exact exists_local_retraction_of_baseChange_ne_zero Q Fp ψ y V z rfl T hzT eQd eF hψK_ne

end LocalRetraction

/-! ### Section 2: Main pushforward vanishing theorem -/

section VanishingTheorem

private lemma prod_one_sub_eq_sum_powerset {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (a : ι → A) :
    ∏ idx : ι, (1 - a idx) = ∑ I : Finset ι, (-1 : ℤ) ^ I.card • ∏ idx ∈ I, a idx := by
  classical
  have h1 : ∏ idx : ι, (1 - a idx) = ∏ idx : ι, (-a idx + 1) :=
    Finset.prod_congr rfl fun idx _ ↦ by ring
  rw [h1, Finset.prod_add_one]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.prod_neg, zsmul_eq_mul]
  have hcast : (((-1 : ℤ) ^ I.card : ℤ) : A) = (-1 : A) ^ I.card := by push_cast; rfl
  rw [hcast]

private lemma evalPolyEulerTwist_prod_one_sub_eq {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {σ : Type*} (val : σ → LineBundleClass Y)
    {n : ℕ} (L : Fin n → InvertibleSheaf Y) (u v : Fin n → σ)
    (hL : ∀ i : Fin n, LineBundleClass.mk (L i) = val (u i) * val (v i))
    (G : InvertibleSheaf Y) :
    evalPolyEulerTwist k Y val (LineBundleClass.mk G)
        (∏ i : Fin n, (1 - MvPolynomial.X (u i) * MvPolynomial.X (v i))) =
      ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card * eulerChar k Y (G.obj ⊗ tensorFinset L I) := by
  rw [prod_one_sub_eq_sum_powerset, map_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  clear hI
  rw [map_zsmul, zsmul_eq_mul]
  congr 1
  have hprod : (∏ i ∈ I, (MvPolynomial.X (u i) * MvPolynomial.X (v i) : MvPolynomial σ ℤ)) =
      MvPolynomial.monomial (∑ i ∈ I, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) 1 := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
      have hX : (MvPolynomial.X (u i) * MvPolynomial.X (v i) : MvPolynomial σ ℤ) =
          MvPolynomial.monomial (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one]
  have hmon : monomialClass val (∑ i ∈ I, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) =
      LineBundleClass.mk ⟨tensorFinset L I, isInvertible_tensorFinset L I⟩ := by
    clear hprod
    rw [mk_tensorFinset]
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, monomialClass_add, monomialClass_add,
        monomialClass_single, monomialClass_single, pow_one, pow_one, ← hL i, ih]
  rw [hprod, evalPolyEulerTwist_monomial, one_mul, hmon, ← eulerChar_tensor_eq_class]

/-- **Flag-bundle Koszul pushforward vanishing theorem**: if `E₀` and `F₀` admit line-bundle
filtrations `M : Fin e → InvertibleSheaf X` and `N : Fin f → InvertibleSheaf X`, all base
monomials have finite cohomology, `∀ j < p, j + 2 ≤ e`, and `φ : E₀.dual ⟶ F₀` satisfies
`HasKerDimIdealTop φ p`, then
`evalPolyEuler k X (baseFlagVal M N) (flagPushIter e f p (koszulFlagPoly e f p)) = 0`. -/
theorem evalFlagPush_koszul_eq_zero
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [CompactSpace X] [X.IsSeparated]
    {e f p : ℕ} (hp : ∀ j < p, j + 2 ≤ e)
    (E₀ F₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X)
    (hE₀ : HasLineBundleFiltration X e E₀.obj M)
    (hF₀ : HasLineBundleFiltration X f F₀.obj N)
    (hfin0 : ∀ d : FlagVar e f 0 →₀ ℕ, HasFiniteCohomClass k X (monomialClass (baseFlagVal M N) d))
    (φ : E₀.dual ⟶ F₀) (hφ : HasKerDimIdealTop φ p) :
    evalPolyEuler k X (baseFlagVal M N) (flagPushIter e f p (koszulFlagPoly e f p)) = 0 := by
  rw [← evalFlagEuler_iter k E₀ M N hE₀ hfin0 p hp (koszulFlagPoly e f p)]
  let Y := (flagStage E₀ p).scheme
  let π := (flagStage E₀ p).proj
  let val := flagStageVal E₀ M N p
  obtain ⟨Qp, qp, hqp, hFiltQ, hrankQ⟩ := exists_flagQuot E₀ p
  let Fp := (FiniteLocallyFreeSheaf.pullback π).obj F₀
  have hFiltF : HasLineBundleFiltration Y f Fp.obj
      (fun r ↦ (InvertibleSheaf.pullback π).obj (N r)) :=
    (hF₀.pullback π).of_iso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π F₀)).symm
  obtain ⟨L, hFiltQF, ePF, hL⟩ := hFiltQ.tensor hFiltF
  let := FiniteLocallyFreeSheaf.exactPairingObjDual Qp
  let ψ : Qp.dual ⟶ Fp :=
    FiniteLocallyFreeSheaf.dualFunctor.map qp.op ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso π E₀).inv ≫
      (FiniteLocallyFreeSheaf.pullback π).map φ
  let s : 𝟙_ Y.Modules ⟶ Qp.obj ⊗ Fp.obj := η_ Qp.obj Qp.dual.obj ≫ (Qp.obj ◁ ψ.hom)
  have hs : IsLocallySplitSection s :=
    isLocallySplitSection_of_hasKerDimIdealTop π E₀ F₀ φ hφ Qp qp hqp hrankQ
  let e' : Fin (p * f) ≃ Fin p × Fin f :=
    ePF.trans (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin f)))
  have hLval : ∀ idx : Fin (p * f),
      LineBundleClass.mk (L idx) = val (.tVar (e' idx).1) * val (.fVar (e' idx).2) := by
    intro idx
    rw [hL idx, LineBundleClass.mk_tensorProduct]
    dsimp only [val, e']
    rw [flagStageVal_tVar, flagStageVal_fVar]
    exact mul_comm _ _
  let Kpoly : MvPolynomial (FlagVar e f p) ℤ :=
    ∏ i : Fin p, ∏ r : Fin f, (1 - varT e f p i * varF e f p r)
  have hKpoly : Kpoly =
      ∏ idx : Fin (p * f),
        (1 - MvPolynomial.X (.tVar (e' idx).1 : FlagVar e f p) *
          MvPolynomial.X (.fVar (e' idx).2 : FlagVar e f p)) := by
    dsimp only [Kpoly]
    simp only [varT_def, varF_def]
    let gF : Fin p × Fin f → MvPolynomial (FlagVar e f p) ℤ := fun x ↦
      (1 - MvPolynomial.X (.tVar x.1 : FlagVar e f p) *
        MvPolynomial.X (.fVar x.2 : FlagVar e f p))
    change (∏ i : Fin p, ∏ r : Fin f, gF (i, r)) = ∏ idx : Fin (p * f), gF (e' idx)
    rw [← Fintype.prod_prod_type gF]
    exact (Fintype.prod_equiv e' (fun idx ↦ gF (e' idx)) gF fun _ ↦ rfl).symm
  have hfinY : ∀ d : FlagVar e f p →₀ ℕ, HasFiniteCohomClass k Y (monomialClass val d) :=
    hasFiniteCohom_flagStage k E₀ M N hE₀ hfin0 p hp
  have hTwistZero : ∀ d : FlagVar e f p →₀ ℕ,
      evalPolyEulerTwist k Y val (monomialClass val d) Kpoly = 0 := by
    intro d
    obtain ⟨G, hG⟩ := LineBundleClass.mk_surjective (monomialClass val d)
    rw [← hG, hKpoly,
      evalPolyEulerTwist_prod_one_sub_eq val L (fun idx ↦ .tVar (e' idx).1)
        (fun idx ↦ .fVar (e' idx).2) hLval G]
    have hfinI : ∀ I : Finset (Fin (p * f)), HasFiniteCohom k Y (G.obj ⊗ tensorFinset L I) := by
      intro I
      let L_I : InvertibleSheaf Y := ⟨tensorFinset L I, isInvertible_tensorFinset L I⟩
      change HasFiniteCohom k Y (G.obj ⊗ L_I.obj)
      rw [hasFiniteCohom_tensor_iff_class, hG]
      have hmkI : LineBundleClass.mk L_I =
          monomialClass val (∑ idx ∈ I,
            (Finsupp.single (.tVar (e' idx).1) 1 + Finsupp.single (.fVar (e' idx).2) 1)) := by
        rw [mk_tensorFinset]
        classical
        induction I using Finset.induction_on with
        | empty => simp
        | insert idx s hidx ih =>
          rw [Finset.prod_insert hidx, Finset.sum_insert hidx, monomialClass_add,
            monomialClass_add, monomialClass_single, monomialClass_single, pow_one, pow_one,
            hLval idx, ih]
      rw [hmkI, ← monomialClass_add]
      exact hfinY _
    exact eulerChar_filtration_eq_zero_of_locallySplitSection k Y hFiltQF s hs G.obj hfinI
  have hMulZero : ∀ H : MvPolynomial (FlagVar e f p) ℤ,
      evalPolyEuler k Y val (Kpoly * H) = 0 := by
    intro H
    induction H using MvPolynomial.induction_on' with
    | add H₁ H₂ h1 h2 =>
      rw [mul_add, map_add, h1, h2, add_zero]
    | monomial d a =>
      have hEq : Kpoly * MvPolynomial.monomial d a = a • (MvPolynomial.monomial d 1 * Kpoly) := by
        rw [mul_comm, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hEq, _root_.map_smul, smul_eq_mul, ← evalPolyEulerTwist_one_eq,
        ← evalPolyEulerTwist_mul_monomial, one_mul, hTwistZero d, mul_zero]
  rw [koszulFlagPoly_def]
  exact hMulZero _

end VanishingTheorem

end AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish
