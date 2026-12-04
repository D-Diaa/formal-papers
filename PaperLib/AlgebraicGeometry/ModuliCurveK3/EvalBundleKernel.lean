/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.EvalBundleFiltration
public import TauCeti.AlgebraicGeometry.RationalPoint.Image

import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-!
# Evaluation Koszul Morphism and Fiber-Kernel Bound

For a smooth proper curve `C / k`, an invertible sheaf `M` on `C`, and a `v`-tuple of global
sections `s : Fin v → (𝒪_C ⟶ M)`, this module constructs evaluation sections on `C^n` and on
the `r`-step flag bundle `X_r = (flagData (evalBundle k C n M) r).space`, dualizes them into
the Koszul map `evalFlagKoszulMap : (Q_r^∨)^{⊕ v} ⟶ 𝒪_{X_r}`, and proves the main
fiber-kernel bound `exists_point_high_kernel_of_not_epi`: if `evalFlagKoszulMap` fails to be an
epimorphism over an algebraically closed field `k`, then there exist `n` `k`-rational points
`P : Fin n → (Spec k ⟶ C)` with
`v - (n - r) ≤ Module.finrank k Γ(M ⊗ (∏ a, (P a).ker).sheaf, ⊤)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct BigOperators

namespace AlgebraicGeometry

universe u

section FiberKernel

variable (k : Type u) [Field k]

/-- If a morphism `φ : M ⟶ 𝒪_X` from a quasi-coherent sheaf on a locally finite-type scheme
over an algebraically closed field `k` is not an epimorphism, then there exists a `k`-rational
point `y : Spec k ⟶ X` at which `y^* φ = 0`. -/
theorem exists_rationalPoint_pullback_eq_zero_of_not_epi [IsAlgClosed k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {M : X.Modules} [M.IsQuasicoherent] (φ : M ⟶ 𝟙_ X.Modules) (hnot : ¬ Epi φ) :
    ∃ y : Spec (.of k) ⟶ X, y ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) ∧
      (Scheme.Modules.pullback y).map φ = 0 := by
  have hnsurj : ∃ U : X.Opens, IsAffineOpen U ∧ ¬ Function.Surjective (φ.app U) := by
    by_contra hall
    push Not at hall
    exact hnot (Scheme.Modules.Hom.epi_of_surjective_on_affineOpens φ hall)
  obtain ⟨U, hU, hU_nsurj⟩ := hnsurj
  let φU : Γ(M, U) →ₗ[Γ(X, U)] Γ(X, U) :=
    { toFun := fun t ↦ (φ.app U).hom t
      map_add' := fun t₁ t₂ ↦ (φ.app U).hom.map_add t₁ t₂
      map_smul' := fun r t ↦ Scheme.Modules.Hom.app_smul φ r t }
  let I : Ideal Γ(X, U) := LinearMap.range φU
  have hI_ne : I ≠ ⊤ := by
    intro htop
    apply hU_nsurj
    intro r
    let r' : Γ(X, U) := r
    have hr : r' ∈ I := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨t, ht⟩ := hr
    exact ⟨t, ht⟩
  obtain ⟨𝔪, hmax, hI_le⟩ := Ideal.exists_le_maximal I hI_ne
  let p₀ : PrimeSpectrum Γ(X, U) := ⟨𝔪, hmax.isPrime⟩
  have hp₀_closed : IsClosed ({p₀} : Set (PrimeSpectrum Γ(X, U))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p₀).mpr hmax
  let u₀ : U.toScheme := hU.isoSpec.inv.base p₀
  have hu₀_closed : IsClosed ({u₀} : Set U.toScheme) := by
    have heq : ({u₀} : Set U.toScheme) = hU.isoSpec.hom.base ⁻¹' {p₀} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_preimage, u₀]
      constructor
      · rintro rfl
        exact congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) ↦ f.base p₀)
          hU.isoSpec.inv_hom_id
      · intro h
        have := congrArg hU.isoSpec.inv.base h
        exact (congrArg (fun f : U.toScheme ⟶ U.toScheme ↦ f.base u)
          hU.isoSpec.hom_inv_id).symm.trans this
    rw [heq]
    exact hp₀_closed.preimage hU.isoSpec.hom.continuous
  let y₀ : X := U.ι.base u₀
  have hy₀_lc : IsLocallyClosed ({y₀} : Set X) := by
    have himg : ({y₀} : Set X) = U.ι.base '' {u₀} := by simp [y₀]
    rw [himg]
    exact hu₀_closed.isLocallyClosed.image U.ι.isOpenEmbedding.isInducing
      U.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
  obtain ⟨y, hy_comp, hy_mem⟩ :=
    hy₀_lc.exists_rationalPoint_mem (X ↘ Spec (.of k)) (Set.singleton_nonempty y₀)
  have hy_pt : y.base (IsLocalRing.closedPoint k) = y₀ := Set.mem_singleton_iff.mp hy_mem
  have hy_range : Set.range y.base ⊆ U := by
    rintro _ ⟨pt, rfl⟩
    have hpt : pt = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [hpt, hy_pt]
    exact u₀.2
  have hy_pre : (⊤ : (Spec (.of k)).Opens) ≤ y ⁻¹ᵁ U := fun pt _ ↦ hy_range ⟨pt, rfl⟩
  have hy_top : y ⁻¹ᵁ U = ⊤ := top_le_iff.mp hy_pre
  let yU : Spec (.of k) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι y (by
      rintro _ ⟨pt, rfl⟩
      exact ⟨⟨y.base pt, hy_range ⟨pt, rfl⟩⟩, rfl⟩)
  have hyU_comp : yU ≫ U.ι = y := IsOpenImmersion.lift_fac U.ι y _
  have hyU_pt : yU.base (IsLocalRing.closedPoint k) = u₀ :=
    U.ι.isOpenEmbedding.injective (by
      have := congrArg (fun f : Spec (.of k) ⟶ X ↦ f.base (IsLocalRing.closedPoint k)) hyU_comp
      exact this.trans hy_pt)
  let ρ : Γ(X, U) ⟶ CommRingCat.of k := y.appLE U ⊤ hy_pre ≫ (Scheme.ΓSpecIso (.of k)).hom
  have hSpec_eq : Spec.map ρ = yU ≫ hU.isoSpec.hom := by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec.map ρ).appTop =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (yU ≫ hU.isoSpec.hom).appTop
    rw [← Scheme.ΓSpecIso_inv_naturality ρ]
    dsimp only [ρ]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Scheme.Hom.comp_appTop,
      hU.isoSpec_hom_appTop, Category.assoc, Iso.inv_hom_id_assoc]
    have hcomp : U.ι.appLE U ⊤ (by rw [Scheme.Opens.ι_preimage_self]) ≫
        yU.appLE ⊤ ⊤ le_rfl = y.appLE U ⊤ hy_pre := by
      have h1 := Scheme.Hom.appLE_comp_appLE yU U.ι U (⊤ : U.toScheme.Opens) ⊤
        (by rw [Scheme.Opens.ι_preimage_self]) le_rfl
      refine h1.trans ?_
      generalize_proofs h_le
      have hcongr : ∀ {f g : Spec (.of k) ⟶ X} (_ : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ U)
          (hg : ⊤ ≤ g ⁻¹ᵁ U), f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
        rintro f _ rfl _ _
        rfl
      exact hcongr hyU_comp h_le hy_pre
    have hUι : U.ι.appLE U ⊤ (by rw [Scheme.Opens.ι_preimage_self]) = U.topIso.inv := by
      rw [U.ι_appLE, U.topIso_inv]
      rfl
    have hyU_top : yU.appLE ⊤ ⊤ le_rfl = yU.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [← hcomp, hUι, hyU_top]
  have hker_ρ : RingHom.ker ρ.hom = 𝔪 := by
    have hbase := congrArg (fun f : Spec (.of k) ⟶ Spec Γ(X, U) ↦
      (f.base (IsLocalRing.closedPoint k)).asIdeal) hSpec_eq
    have hR : ((yU ≫ hU.isoSpec.hom).base (IsLocalRing.closedPoint k)).asIdeal = 𝔪 := by
      change (hU.isoSpec.hom.base (yU.base (IsLocalRing.closedPoint k))).asIdeal = 𝔪
      rw [hyU_pt]
      exact congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) ↦ (f.base p₀).asIdeal)
        hU.isoSpec.inv_hom_id
    have hL' : ((Spec.map ρ).base (IsLocalRing.closedPoint k)).asIdeal = RingHom.ker ρ.hom := by
      change Ideal.comap ρ.hom (IsLocalRing.closedPoint k).asIdeal = RingHom.ker ρ.hom
      have hbot : (IsLocalRing.closedPoint k).asIdeal = ⊥ :=
        Ideal.eq_bot_of_prime (IsLocalRing.closedPoint k).asIdeal
      rw [hbot]
      exact (RingHom.ker_eq_comap_bot ρ.hom).symm
    exact hL'.symm.trans (hbase.trans hR)
  have hy_ann : ∀ t : Γ(M, U), y.app U (φU t) = 0 := by
    intro t
    have hmem : φU t ∈ 𝔪 := hI_le ⟨t, rfl⟩
    rw [← hker_ρ, RingHom.mem_ker] at hmem
    have h1 : (Scheme.ΓSpecIso (.of k)).hom (y.appLE U ⊤ hy_pre (φU t)) = 0 := hmem
    have h2 : y.appLE U ⊤ hy_pre (φU t) = 0 :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom).1
        (h1.trans (map_zero _).symm)
    have h3 : (Spec (.of k)).presheaf.map (homOfLE hy_top.le).op
        ((Spec (.of k)).presheaf.map (homOfLE hy_pre).op (y.app U (φU t))) = 0 := by
      change (Spec (.of k)).presheaf.map (homOfLE hy_top.le).op
        (y.appLE U ⊤ hy_pre (φU t)) = 0
      rw [h2, map_zero]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h3
    have hid : (homOfLE hy_pre).op ≫ (homOfLE hy_top.le).op = 𝟙 (op (y ⁻¹ᵁ U)) := rfl
    rw [hid, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h3
    exact h3
  refine ⟨y, hy_comp, ?_⟩
  rw [← cancel_mono (pullbackObjUnitIso y).hom, zero_comp]
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  by_cases hV : Nonempty V
  · have hV_top : V = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
      obtain ⟨q, hq⟩ := hV
      exact (Subsingleton.elim pt q) ▸ hq
    subst hV_top
    rw [← hy_top]
    have hV_aff : IsAffineOpen (y ⁻¹ᵁ U) := hy_top ▸ isAffineOpen_top (Spec (.of k))
    let ψ : Γ((Scheme.Modules.pullback y).obj M, y ⁻¹ᵁ U) →ₗ[Γ(Spec (.of k), y ⁻¹ᵁ U)]
        Γ(Spec (.of k), y ⁻¹ᵁ U) :=
      { toFun := fun s ↦ (((Scheme.Modules.pullback y).map φ ≫
          (pullbackObjUnitIso y).hom).app (y ⁻¹ᵁ U)).hom s
        map_add' := fun s₁ s₂ ↦ (((Scheme.Modules.pullback y).map φ ≫
          (pullbackObjUnitIso y).hom).app (y ⁻¹ᵁ U)).hom.map_add s₁ s₂
        map_smul' := fun r s ↦ Scheme.Modules.Hom.app_smul _ r s }
    have hψ_pb : ∀ t : Γ(M, U), ψ (y.pullbackSections M U t) = 0 := fun t ↦ by
      change (pullbackObjUnitIso y).hom.app (y ⁻¹ᵁ U)
        (((Scheme.Modules.pullback y).map φ).app (y ⁻¹ᵁ U) (y.pullbackSections M U t)) = 0
      rw [Scheme.Hom.pullbackSections_naturality y M U φ t]
      have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε y U (φU t)
      rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at hε
      exact hε.trans (hy_ann t)
    have hcomp_zero : ModuleCat.ofHom (ψ.comp (y.pullbackSectionsEquiv M hU hV_aff).toLinearMap) =
        (0 : (ModuleCat.extendScalars (y.app U).hom).obj (.of Γ(X, U) Γ(M, U)) ⟶
          .of Γ(Spec (.of k), y ⁻¹ᵁ U) Γ(Spec (.of k), y ⁻¹ᵁ U)) := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro t
      exact (congrArg ψ (y.pullbackSectionsEquiv_one_tmul M hU hV_aff t)).trans (hψ_pb t)
    ext s
    obtain ⟨w, rfl⟩ := (y.pullbackSectionsEquiv M hU hV_aff).surjective s
    exact congrArg (fun f ↦ f w) hcomp_zero
  · have hV_bot : V = ⊥ := by
      ext pt
      exact ⟨fun h ↦ (hV ⟨⟨pt, h⟩⟩).elim, False.elim⟩
    subst hV_bot
    ext s
    have _ : Subsingleton Γ(Spec (.of k), ⊥) := inferInstance
    have _ : Subsingleton Γ(𝟙_ (Spec (.of k)).Modules, ⊥) :=
      Module.subsingleton Γ(Spec (.of k), ⊥) _
    exact Subsingleton.elim _ _

/-- Dualizing a section `ψ : 𝒪_Y ⟶ Q` of a finite locally free sheaf `Q` into a map
`Q^∨ ⟶ 𝒪_Y` via the canonical evaluation pairing `Q ⊗ Q^∨ ⟶ 𝒪_Y`. -/
def dualEvalSection {Y : Scheme.{u}} (Q : FiniteLocallyFreeSheaf Y)
    (ψ : 𝟙_ Y.Modules ⟶ Q.obj) : (FiniteLocallyFreeSheaf.dual Q).obj ⟶ 𝟙_ Y.Modules :=
  let _ := FiniteLocallyFreeSheaf.exactPairingDualObj Q
  (λ_ (FiniteLocallyFreeSheaf.dual Q).obj).inv ≫
    (ψ ▷ (FiniteLocallyFreeSheaf.dual Q).obj) ≫
    ε_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj

/-- Recover `ψ : 𝒪_Y ⟶ Q` from its dualized map `dualEvalSection Q ψ : Q^∨ ⟶ 𝒪_Y` via
coevaluation `η : 𝒪_Y ⟶ Q^∨ ⊗ Q`. -/
theorem dualEvalSection_recover {Y : Scheme.{u}} (Q : FiniteLocallyFreeSheaf Y)
    (ψ : 𝟙_ Y.Modules ⟶ Q.obj) :
    let _ := FiniteLocallyFreeSheaf.exactPairingDualObj Q
    η_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj ≫
      (dualEvalSection Q ψ ▷ Q.obj) ≫ (λ_ Q.obj).hom = ψ := by
  let _ := FiniteLocallyFreeSheaf.exactPairingDualObj Q
  dsimp only [dualEvalSection]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have h1 : (λ_ (FiniteLocallyFreeSheaf.dual Q).obj).inv ▷ Q.obj ≫
      ((ψ ▷ (FiniteLocallyFreeSheaf.dual Q).obj) ▷ Q.obj) =
      (λ_ ((FiniteLocallyFreeSheaf.dual Q).obj ⊗ Q.obj)).inv ≫
        (ψ ▷ ((FiniteLocallyFreeSheaf.dual Q).obj ⊗ Q.obj)) ≫
        (α_ Q.obj (FiniteLocallyFreeSheaf.dual Q).obj Q.obj).inv := by
    rw [MonoidalCategory.leftUnitor_tensor_inv, Category.assoc,
      ← MonoidalCategory.associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h1]
  have h2 : η_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj ≫
      (λ_ ((FiniteLocallyFreeSheaf.dual Q).obj ⊗ Q.obj)).inv =
      (λ_ (𝟙_ Y.Modules)).inv ≫
        (𝟙_ Y.Modules ◁ η_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj) := by
    rw [MonoidalCategory.leftUnitor_inv_naturality]
  rw [← Category.assoc, h2, Category.assoc]
  have h3 : (𝟙_ Y.Modules ◁ η_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj) ≫
      (ψ ▷ ((FiniteLocallyFreeSheaf.dual Q).obj ⊗ Q.obj)) =
      (ψ ▷ 𝟙_ Y.Modules) ≫ (Q.obj ◁ η_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj) := by
    rw [MonoidalCategory.whisker_exchange]
  rw [reassoc_of% h3]
  have h4 : (Q.obj ◁ η_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj) ≫
      (α_ Q.obj (FiniteLocallyFreeSheaf.dual Q).obj Q.obj).inv ≫
      (ε_ (FiniteLocallyFreeSheaf.dual Q).obj Q.obj ▷ Q.obj) =
      (ρ_ Q.obj).hom ≫ (λ_ Q.obj).inv :=
    ExactPairing.coevaluation_evaluation (X := (FiniteLocallyFreeSheaf.dual Q).obj) (Y := Q.obj)
  rw [reassoc_of% h4, Iso.inv_hom_id, Category.comp_id]
  rw [MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.unitors_equal,
    Iso.inv_hom_id_assoc]

/-- If the pullback of `dualEvalSection Q ψ` along `y : T ⟶ Y` vanishes, then
`(Scheme.Modules.pullback y).map ψ` vanishes. -/
theorem pullback_map_eq_zero_of_dualEvalSection_eq_zero {T Y : Scheme.{u}} (y : T ⟶ Y)
    (Q : FiniteLocallyFreeSheaf Y) (ψ : 𝟙_ Y.Modules ⟶ Q.obj)
    (h0 : (Scheme.Modules.pullback y).map (dualEvalSection Q ψ) = 0) :
    (Scheme.Modules.pullback y).map ψ = 0 := by
  let _ := FiniteLocallyFreeSheaf.exactPairingDualObj Q
  have hrec := congrArg (Scheme.Modules.pullback y).map (dualEvalSection_recover Q ψ)
  rw [Functor.map_comp, Functor.map_comp] at hrec
  have hwh : (Scheme.Modules.pullback y).map (dualEvalSection Q ψ ▷ Q.obj) = 0 := by
    have hnat2 :=
      Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback y)
        (dualEvalSection Q ψ) (𝟙 Q.obj)
    have hQ : (Scheme.Modules.pullback y).map (dualEvalSection Q ψ ▷ Q.obj) =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback y) _ _ ≫
          ((Scheme.Modules.pullback y).map (dualEvalSection Q ψ) ⊗ₘ
            (Scheme.Modules.pullback y).map (𝟙 Q.obj)) ≫
          inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback y) _ _) := by
      have _ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback y)
          (𝟙_ Y.Modules) Q.obj) := inferInstance
      rw [← Category.assoc, IsIso.eq_comp_inv]
      rw [← MonoidalCategory.tensorHom_id]
      exact hnat2.symm
    let _ : MonoidalPreadditive T.Modules := TauCeti.SheafOfModules.monoidalPreadditive T.sheaf
    rw [hQ, h0, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
  rw [hwh, zero_comp, comp_zero] at hrec
  exact hrec.symm

section CurveEvaluation

variable (C : Scheme.{u}) [Scheme.Over C (Spec (.of k))]
variable [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]

/-- The evaluation map `𝒪_{C^n} ⟶ E_n = (π_univ)_* (q_univ^* M)` induced by a global section
`s : 𝒪_C ⟶ M`. -/
def evalSection (n : ℕ) (M : InvertibleSheaf C) (s : 𝟙_ C.Modules ⟶ M.obj) :
    𝟙_ (curvePow k C n).Modules ⟶ (evalBundle k C n M).obj :=
  (pullbackPushforwardAdjunction (univDivProj k C n)).unit.app (𝟙_ (curvePow k C n).Modules) ≫
    (pushforward (univDivProj k C n)).map
      ((pullbackObjUnitIso (univDivProj k C n)).hom ≫
        (pullbackObjUnitIso (univDivEval k C n)).inv ≫
        (Scheme.Modules.pullback (univDivEval k C n)).map s) ≫
    (eqToIso (evalBundle_obj k C n M)).inv

/-- Induced section `𝒪_{X_r} ⟶ Q_r` on the `r`-step flag bundle
`X_r = (flagData E_n r).space`. -/
def evalFlagSection (n r : ℕ) (M : InvertibleSheaf C) (s : 𝟙_ C.Modules ⟶ M.obj) :
    𝟙_ (flagData (evalBundle k C n M) r).space.Modules ⟶
      (flagData (evalBundle k C n M) r).quot.obj :=
  (pullbackObjUnitIso (flagData (evalBundle k C n M) r).proj).inv ≫
    (Scheme.Modules.pullback (flagData (evalBundle k C n M) r).proj).map (evalSection k C n M s) ≫
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).inv ≫
    (flagData (evalBundle k C n M) r).quotMap

/-- The dualized Koszul map `(Q_r^∨)^{⊕ v} ⟶ 𝒪_{X_r}` on `X_r = (flagData E_n r).space`
associated to a `v`-tuple of global sections `s : Fin v → (𝒪_C ⟶ M)`. -/
def evalFlagKoszulMap (n r v : ℕ) (M : InvertibleSheaf C)
    (s : Fin v → (𝟙_ C.Modules ⟶ M.obj)) :
    have : HasFiniteBiproducts (flagData (evalBundle k C n M) r).space.Modules :=
      Abelian.hasFiniteBiproducts
    (⨁ fun _ : Fin v ↦
      (FiniteLocallyFreeSheaf.dual (flagData (evalBundle k C n M) r).quot).obj) ⟶
      𝟙_ (flagData (evalBundle k C n M) r).space.Modules :=
  let _ : HasFiniteBiproducts (flagData (evalBundle k C n M) r).space.Modules :=
    Abelian.hasFiniteBiproducts
  biproduct.desc fun j ↦
    dualEvalSection (flagData (evalBundle k C n M) r).quot (evalFlagSection k C n r M (s j))

/-- The `j`-th summand of `evalFlagKoszulMap` is `dualEvalSection` of `evalFlagSection`. -/
@[simp]
lemma ι_evalFlagKoszulMap (n r v : ℕ) (M : InvertibleSheaf C)
    (s : Fin v → (𝟙_ C.Modules ⟶ M.obj)) (j : Fin v) :
    let _ : HasFiniteBiproducts (flagData (evalBundle k C n M) r).space.Modules :=
      Abelian.hasFiniteBiproducts
    biproduct.ι (fun _ : Fin v ↦
        (FiniteLocallyFreeSheaf.dual (flagData (evalBundle k C n M) r).quot).obj) j ≫
      evalFlagKoszulMap k C n r v M s =
      dualEvalSection (flagData (evalBundle k C n M) r).quot
        (evalFlagSection k C n r M (s j)) := by
  have _ : HasFiniteBiproducts (flagData (evalBundle k C n M) r).space.Modules :=
    Abelian.hasFiniteBiproducts
  unfold evalFlagKoszulMap
  exact biproduct.ι_desc _ j

/-- For any ideal sheaf `D` and invertible sheaf `M` on `C`, the sequence
`0 ⟶ M ⊗ D ⟶ M ⟶ ι_* (ι^* M) ⟶ 0` (whose right map is the pullback–pushforward
adjunction unit) is short exact. -/
theorem shortExact_unit_pullback_closedImmersion (D : C.IdealSheafData) (M : InvertibleSheaf C) :
    ∃ h0 : ((M.obj ◁ D.sheafι) ≫ (ρ_ M.obj).hom) ≫
        (pullbackPushforwardAdjunction D.subschemeι).unit.app M.obj = 0,
      (ShortComplex.mk ((M.obj ◁ D.sheafι) ≫ (ρ_ M.obj).hom)
        ((pullbackPushforwardAdjunction D.subschemeι).unit.app M.obj) h0).ShortExact := by
  let ι := D.subschemeι
  let fD : D.sheaf ⟶ 𝟙_ C.Modules := D.sheafι
  let gD : 𝟙_ C.Modules ⟶ (pushforward ι).obj (𝟙_ D.subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom
  have hfgD : fD ≫ gD = 0 := D.sheafι_toPushforwardSubscheme
  let f : M.obj ⊗ D.sheaf ⟶ M.obj := (M.obj ◁ fD) ≫ (ρ_ M.obj).hom
  let p : M.obj ⟶ M.obj ⊗ (pushforward ι).obj (𝟙_ D.subscheme.Modules) :=
    (ρ_ M.obj).inv ≫ (M.obj ◁ gD)
  let g : M.obj ⟶ (pushforward ι).obj ((Scheme.Modules.pullback ι).obj M.obj) :=
    (pullbackPushforwardAdjunction ι).unit.app M.obj
  have hfp : f ≫ p = 0 := by
    dsimp only [f, p]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact ((ShortComplex.mk fD gD hfgD).map (tensorLeft M.obj)).zero
  have _ : M.obj.IsLocallyFree := TauCeti.SheafOfModules.IsInvertible.isLocallyFree M.obj
  have _ : M.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
  have _ : M.obj.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M.obj
  have hSp : (ShortComplex.mk f p hfp).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ (D.shortExact_tensor_toPushforwardSubscheme M.obj)
    refine ShortComplex.isoMk (Iso.refl _) (ρ_ M.obj) (Iso.refl _) ?_ ?_
    · change (M.obj ◁ fD) ≫ (ρ_ M.obj).hom = 𝟙 _ ≫ f
      simp [f]
    · change (ρ_ M.obj).hom ≫ p = (M.obj ◁ gD) ≫ 𝟙 _
      dsimp only [p]
      rw [Iso.hom_inv_id_assoc, Category.comp_id]
  have hpullι : (Scheme.Modules.pullback ι).map fD = 0 := by
    rw [← cancel_mono (pullbackObjUnitIso ι).hom, zero_comp]
    apply ((pullbackPushforwardAdjunction ι).homEquiv _ _).injective
    have hzero : ((pullbackPushforwardAdjunction ι).homEquiv D.sheaf (𝟙_ D.subscheme.Modules))
        (0 : (Scheme.Modules.pullback ι).obj D.sheaf ⟶ 𝟙_ D.subscheme.Modules) = 0 := by
      rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    rw [hzero, Adjunction.homEquiv_unit, Functor.map_comp]
    have hnat := (pullbackPushforwardAdjunction ι).unit.naturality fD
    change (pullbackPushforwardAdjunction ι).unit.app D.sheaf ≫
      (Scheme.Modules.pullback ι ⋙ pushforward ι).map fD ≫
        (pushforward ι).map (pullbackObjUnitIso ι).hom = 0
    rw [← Category.assoc, ← hnat, Category.assoc]
    have hunit : (pullbackPushforwardAdjunction ι).unit.app (𝟙_ C.Modules) ≫
        (pushforward ι).map (pullbackObjUnitIso ι).hom = gD := by
      change ((pullbackPushforwardAdjunction ι).homEquiv
          (𝟙_ C.Modules) (𝟙_ D.subscheme.Modules)) (pullbackObjUnitIso ι).hom = gD
      exact pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom ι
    rw [hunit]
    exact hfgD
  have hfg : f ≫ g = 0 := by
    apply ((pullbackPushforwardAdjunction ι).homEquiv _ _).symm.injective
    have hzero : ((pullbackPushforwardAdjunction ι).homEquiv (M.obj ⊗ D.sheaf)
        ((Scheme.Modules.pullback ι).obj M.obj)).symm 0 = 0 := by
      rw [Adjunction.homEquiv_symm_apply, Functor.map_zero, zero_comp]
    rw [hzero, Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc,
      Adjunction.left_triangle_components, Category.comp_id]
    dsimp only [f]
    rw [Functor.map_comp]
    have hnat := ((pullbackTensorLeftIso ι M.obj).hom.naturality fD)
    have h0 : (Scheme.Modules.pullback ι).map (M.obj ◁ fD) = 0 := by
      rw [← cancel_mono ((pullbackTensorLeftIso ι M.obj).hom.app (𝟙_ C.Modules)), zero_comp]
      change (tensorLeft M.obj ⋙ Scheme.Modules.pullback ι).map fD ≫
        (pullbackTensorLeftIso ι M.obj).hom.app (𝟙_ C.Modules) = 0
      rw [hnat]
      change (pullbackTensorLeftIso ι M.obj).hom.app D.sheaf ≫
        ((Scheme.Modules.pullback ι).obj M.obj ◁ (Scheme.Modules.pullback ι).map fD) = 0
      let _ : MonoidalPreadditive D.subscheme.Modules :=
        TauCeti.SheafOfModules.monoidalPreadditive D.subscheme.sheaf
      rw [hpullι, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    rw [h0, zero_comp]
  refine ⟨hfg, ?_⟩
  let α : M.obj ⊗ (pushforward ι).obj (𝟙_ D.subscheme.Modules) ⟶
      (pushforward ι).obj ((Scheme.Modules.pullback ι).obj M.obj) :=
    hSp.gIsCokernel.desc (CokernelCofork.ofπ g hfg)
  have hpα : p ≫ α = g :=
    hSp.gIsCokernel.fac (CokernelCofork.ofπ g hfg) WalkingParallelPair.one
  have _ : (M.obj ⊗ D.sheaf).IsQuasicoherent := inferInstance
  have _ : ((pushforward ι).obj ((Scheme.Modules.pullback ι).obj M.obj)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ ι
  have _ : ((Scheme.Modules.pullback D.subschemeι ⋙ pushforward D.subschemeι).obj
      M.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ ι
  refine shortExact_of_forall_sectionsFunctor fun c ↦ ?_
  obtain ⟨U, hcU, hU, ⟨eU⟩⟩ :=
    exists_affineOpen_basis ((InvertibleSheaf.toFiniteLocallyFree C).obj M) c
  have hSU_p := shortExact_sectionsFunctor_of_shortExact hU hSp
  have hrank : ((InvertibleSheaf.toFiniteLocallyFree C).obj M).rank c = 1 :=
    InvertibleSheaf.rank_toFiniteLocallyFree_apply M c
  let e1 : Γ(C, U) ≃ₗ[Γ(C, U)] Γ(M.obj, U) :=
    (LinearEquiv.funUnique (Fin 1) Γ(C, U) Γ(C, U)).symm.trans
      ((LinearEquiv.piCongrLeft' Γ(C, U) (fun _ ↦ Γ(C, U)) (finCongr hrank.symm)).trans
        eU.equivFun.symm)
  let b : Γ(M.obj, U) := e1 1
  have hb_eq : ∀ a : Γ(M.obj, U), a = (e1.symm a) • b := fun a ↦ by
    calc a = e1 (e1.symm a) := (e1.apply_symm_apply a).symm
      _ = e1 (e1.symm a • (1 : Γ(C, U))) := by rw [smul_eq_mul, mul_one]
      _ = e1.symm a • b := _root_.map_smul e1 _ 1
  let V : D.subscheme.Opens := ι ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage ι
  have hspan_b : Submodule.span Γ(C, U) {b} = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [hb_eq a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hspan_pb : Submodule.span Γ(D.subscheme, V) {ι.pullbackSections M.obj U b} = ⊤ :=
    Scheme.Hom.span_singleton_pullbackSections_eq_top ι M.obj hU hV hspan_b
  have hg_smul : ∀ r : Γ(C, U),
      g.app U (r • b) = (ι.app U r) • ι.pullbackSections M.obj U b := fun r ↦
    (Scheme.Hom.pullbackSections_apply ι M.obj U (r • b)).symm.trans
      ((ι.pullbackSections M.obj U).map_smulₛₗ r b)
  have hg_surj : Function.Surjective (g.app U) := by
    intro w
    let w' : Γ((Scheme.Modules.pullback ι).obj M.obj, V) := w
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hspan_pb.ge (Submodule.mem_top (x := w')))
    obtain ⟨r, hr⟩ := D.subschemeι_app_surjective ⟨U, hU⟩ s
    refine ⟨r • b, ?_⟩
    exact (hg_smul r).trans (by rw [hr, hs])
  have hα_bij : Function.Bijective (α.app U) := by
    have hpαU : ∀ a, α.app U (p.app U a) = g.app U a := fun a ↦
      ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hpα) a
    have hp_surj : Function.Surjective (p.app U) :=
      (ModuleCat.epi_iff_surjective _).mp hSU_p.epi_g
    refine ⟨?_, fun w ↦ ?_⟩
    · intro y₁ y₂ hy
      obtain ⟨a₁, rfl⟩ := hp_surj y₁
      obtain ⟨a₂, rfl⟩ := hp_surj y₂
      have hga : g.app U (a₁ - a₂) = 0 := by
        rw [map_sub, ← hpαU, ← hpαU, hy, sub_self]
      set r := e1.symm (a₁ - a₂)
      have ha_eq : a₁ - a₂ = r • b := hb_eq (a₁ - a₂)
      have hga' : (ι.app U r) • ι.pullbackSections M.obj U b =
          (0 : Γ((Scheme.Modules.pullback ι).obj M.obj, V)) := by
        rw [ha_eq, hg_smul r] at hga
        exact hga
      have hr0 : (ι.app U) r = 0 := by
        let e1_hom : ModuleCat.of Γ(C, U) Γ(M.obj, U) ⟶
            ModuleCat.of Γ(C, U) Γ(𝟙_ C.Modules, U) :=
          ModuleCat.ofHom e1.symm.toLinearMap ≫ Functor.LaxMonoidal.ε (sectionsFunctor U)
        have h1 : (ι.app U r) • ((ι.pullbackSectionsEquiv M.obj hU hV).symm
            (ι.pullbackSections M.obj U b)) = 0 := by
          rw [← _root_.map_smul, hga', map_zero]
        have h2 : (ι.app U r) • (((ModuleCat.extendScalars (ι.app U).hom).map e1_hom)
            ((ι.pullbackSectionsEquiv M.obj hU hV).symm (ι.pullbackSections M.obj U b))) = 0 := by
          have := congrArg ((ModuleCat.extendScalars (ι.app U).hom).map e1_hom).hom h1
          simpa only [_root_.map_smul, map_zero] using this
        have hb1 : e1_hom b = Functor.LaxMonoidal.ε (sectionsFunctor U) (1 : Γ(C, U)) := by
          dsimp only [e1_hom, b]
          change Functor.LaxMonoidal.ε (sectionsFunctor U) (e1.symm (e1 1)) = _
          rw [e1.symm_apply_apply]
        have h2' : ((ModuleCat.extendScalars (ι.app U).hom).map e1_hom)
            ((ι.pullbackSectionsEquiv M.obj hU hV).symm (ι.pullbackSections M.obj U b)) =
            (ι.pullbackSectionsEquiv (𝟙_ C.Modules) hU hV).symm
              (ι.pullbackSections (𝟙_ C.Modules) U
                (Functor.LaxMonoidal.ε (sectionsFunctor U) (1 : Γ(C, U)))) := by
          rw [← hb1]
          exact (congrArg ((ModuleCat.extendScalars (ι.app U).hom).map e1_hom)
            (ι.pullbackSectionsEquiv_symm_pullbackSections M.obj hU hV b)).trans
            ((ModuleCat.ExtendScalars.map_tmul (ι.app U).hom e1_hom 1 b).trans
              (ι.pullbackSectionsEquiv_symm_pullbackSections
                (𝟙_ C.Modules) hU hV (e1_hom b)).symm)
        rw [h2'] at h2
        have h3 := congrArg (ι.pullbackSectionsEquiv (𝟙_ C.Modules) hU hV) h2
        rw [_root_.map_smul, map_zero, LinearEquiv.apply_symm_apply] at h3
        have h4 := congrArg ((pullbackObjUnitIso ι).hom.app V) h3
        rw [Scheme.Modules.Hom.app_smul, map_zero,
          Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε ι U (1 : Γ(C, U)),
          Scheme.Modules.sectionsFunctor_ε] at h4
        change (ι.app U r) • (ι.app U (1 : Γ(C, U))) = (0 : Γ(D.subscheme, V)) at h4
        rwa [map_one, smul_eq_mul, mul_one] at h4
      have hrmem : r ∈ D.sections U := D.mem_sections_iff.mpr hr0
      let r' : Γ(D.sheaf, U) := D.sectionMk r hrmem
      have hr'_eq : D.sheafι.app U r' = r := D.sheafι_app_sectionMk r hrmem
      let z : Γ(M.obj ⊗ D.sheaf, U) :=
        Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj D.sheaf (b ⊗ₜ[Γ(C, U)] r')
      have hfz : f.app U z = a₁ - a₂ := by
        dsimp only [f, z]
        have hnat := ConcreteCategory.congr_hom
          (Functor.LaxMonoidal.μ_natural_right (sectionsFunctor U) M.obj D.sheafι)
          (b ⊗ₜ[Γ(C, U)] r')
        have hρ := ConcreteCategory.congr_hom
          (Functor.LaxMonoidal.right_unitality (sectionsFunctor U) M.obj)
          (b ⊗ₜ[Γ(C, U)] (1 : Γ(C, U)))
        change ((sectionsFunctor U).map (ρ_ M.obj).hom)
          (((sectionsFunctor U).map (M.obj ◁ D.sheafι))
            (Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj D.sheaf (b ⊗ₜ[Γ(C, U)] r'))) = _
        have h1 : ((sectionsFunctor U).map (M.obj ◁ D.sheafι))
            (Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj D.sheaf (b ⊗ₜ[Γ(C, U)] r')) =
            Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj (𝟙_ C.Modules)
              (b ⊗ₜ[Γ(C, U)] (D.sheafι.app U r')) := hnat.symm
        have hr'_unit : D.sheafι.app U r' =
            r • (Functor.LaxMonoidal.ε (sectionsFunctor U) (1 : Γ(C, U))) := by
          rw [Scheme.Modules.sectionsFunctor_ε]
          exact hr'_eq.trans (mul_one r).symm
        let b' : ↑((sectionsFunctor U).obj M.obj) := b
        let u1 : ↑((sectionsFunctor U).obj (𝟙_ C.Modules)) :=
          Functor.LaxMonoidal.ε (sectionsFunctor U) (1 : Γ(C, U))
        have h2 : (b' ⊗ₜ[Γ(C, U)] (r • u1) :
            ↑((sectionsFunctor U).obj M.obj ⊗ (sectionsFunctor U).obj (𝟙_ C.Modules))) =
            r • (b' ⊗ₜ[Γ(C, U)] u1) :=
          TensorProduct.tmul_smul r b' u1
        have hμ_smul :=
          (Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj (𝟙_ C.Modules)).hom.map_smul r
            (b' ⊗ₜ[Γ(C, U)] u1)
        have hρ_smul := ((sectionsFunctor U).map (ρ_ M.obj).hom).hom.map_smul r
          (Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj (𝟙_ C.Modules) (b' ⊗ₜ[Γ(C, U)] u1))
        have hρ_val : (ρ_ ((sectionsFunctor U).obj M.obj)).hom (b' ⊗ₜ[Γ(C, U)] (1 : Γ(C, U))) =
            b :=
          (ModuleCat.MonoidalCategory.rightUnitor_hom_apply b' (1 : Γ(C, U))).trans
            (one_smul _ b')
        exact (congrArg _ h1).trans
          ((congrArg (fun t ↦ ((sectionsFunctor U).map (ρ_ M.obj).hom)
            (Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj (𝟙_ C.Modules)
              (b' ⊗ₜ[Γ(C, U)] t))) hr'_unit).trans
            ((congrArg (fun x ↦ ((sectionsFunctor U).map (ρ_ M.obj).hom)
              (Functor.LaxMonoidal.μ (sectionsFunctor U) M.obj (𝟙_ C.Modules) x)) h2).trans
              ((congrArg _ hμ_smul).trans (hρ_smul.trans
                ((congrArg (r • ·) (hρ.symm.trans hρ_val)).trans ha_eq.symm)))))
      have hp0 : p.app U (a₁ - a₂) = 0 := by
        rw [← hfz]
        exact ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hfp) z
      rw [map_sub, sub_eq_zero] at hp0
      exact hp0
    · obtain ⟨a, ha⟩ := hg_surj w
      exact ⟨p.app U a, (hpαU a).trans ha⟩
  have hαU_iso : IsIso ((sectionsFunctor U).map α) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hα_bij
  refine ⟨U, hcU, hU, ShortComplex.shortExact_of_iso ?_ hSU_p⟩
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso ((sectionsFunctor U).map α))
    (by
      change 𝟙 _ ≫ (sectionsFunctor U).map f = (sectionsFunctor U).map f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
    (by
      change 𝟙 _ ≫ (sectionsFunctor U).map g =
        (sectionsFunctor U).map p ≫ (sectionsFunctor U).map α
      rw [Category.id_comp, ← Functor.map_comp, hpα])

/-- Helper: composition formula for `unitHomEquivTop` with source written as `𝟙_ X.Modules`. -/
private lemma unitHomEquivTop_comp' {X : Scheme.{u}} {M N : X.Modules}
    (f : 𝟙_ X.Modules ⟶ M) (p : M ⟶ N) :
    N.unitHomEquivTop (f ≫ p) = p.app ⊤ (M.unitHomEquivTop f) :=
  Scheme.Modules.unitHomEquivTop_comp M f p

/-- Helper: `(pullbackObjUnitIso f).inv` corresponds to `f.pullbackSectionsLE _ ⊤ ⊤ le_rfl 1`. -/
private lemma pullbackObjUnitIso_inv_app_top_one {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ((Scheme.Modules.pullback f).obj (𝟙_ Y.Modules)).unitHomEquivTop
        (pullbackObjUnitIso f).inv =
      f.pullbackSectionsLE (𝟙_ Y.Modules) ⊤ ⊤ le_rfl (1 : Γ(Y, ⊤)) :=
  (Scheme.Modules.unitHomEquivTop_apply _ (pullbackObjUnitIso f).inv).trans
    ((Scheme.Hom.pullbackObjUnitIso_inv_app_one f).trans
      (Scheme.Hom.pullbackSectionsLE_self f (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤))).symm)

/-- Pulling back a global section `s : 𝒪_Y ⟶ M` along `f : X ⟶ Y` corresponds to
`f.pullbackSectionsLE M ⊤ ⊤ le_rfl (M.unitHomEquivTop s)`. -/
private lemma unitHomEquivTop_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
    (s : 𝟙_ Y.Modules ⟶ M) :
    ((Scheme.Modules.pullback f).obj M).unitHomEquivTop
      ((pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map s) =
      f.pullbackSectionsLE M ⊤ ⊤ le_rfl (M.unitHomEquivTop s) :=
  (unitHomEquivTop_comp' (pullbackObjUnitIso f).inv ((Scheme.Modules.pullback f).map s)).trans
    ((congrArg (((Scheme.Modules.pullback f).map s).app ⊤)
      (pullbackObjUnitIso_inv_app_top_one f)).trans
      ((Scheme.Hom.pullbackSectionsLE_naturality f (𝟙_ Y.Modules) ⊤ ⊤ le_rfl s
        (1 : Γ(Y, ⊤))).trans
        (congrArg (f.pullbackSectionsLE M ⊤ ⊤ le_rfl)
          (Scheme.Modules.unitHomEquivTop_apply M s).symm)))

/-- Helper: applying `pushforward π` to a composition of module isomorphisms on global sections
splits into the sequential application of the two component maps. -/
private lemma pushforward_map_iso_trans_app_top {X Y : Scheme.{u}} (π : X ⟶ Y)
    {M₁ M₂ M₃ : X.Modules} (e₁ : M₁ ≅ M₂) (e₂ : M₂ ≅ M₃) (z : Γ(M₁, ⊤)) :
    ((pushforward π).map (e₁ ≪≫ e₂).hom).app ⊤ z = e₂.hom.app ⊤ (e₁.hom.app ⊤ z) := by
  change (e₁.hom ≫ e₂.hom).app ⊤ z = _
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

omit [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] in
/-- Geometric pullback square identifying the fiber of the universal degree-`n` divisor over
`x : Spec k ⟶ C^n` with the effective divisor subscheme `Dx = ∏ a, (x ≫ proj_a).ker ↪ C`. -/
private lemma exists_univDiv_fiber_pullback {n : ℕ}
    (x : Spec (.of k) ⟶ curvePow k C n)
    (hx_over : x ≫ (curvePow k C n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    let P : Fin n → (Spec (.of k) ⟶ C) := fun a ↦ x ≫ curvePowProj k C a
    let Dx : C.IdealSheafData := ∏ a : Fin n, (P a).ker
    let πx : Dx.subscheme ⟶ Spec (.of k) := Dx.subschemeι ≫ (C ↘ Spec (.of k))
    ∃ gZ : Dx.subscheme ⟶ (univDivIdeal k C n).subscheme,
      IsPullback gZ πx (univDivProj k C n) x ∧
      gZ ≫ univDivEval k C n = Dx.subschemeι := by
  let P : Fin n → (Spec (.of k) ⟶ C) := fun a ↦ x ≫ curvePowProj k C a
  have hP_over : ∀ a : Fin n, P a ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := fun a ↦ by
    dsimp only [P]
    rw [Category.assoc, HomIsOver.comp_over, hx_over]
  let Dx : C.IdealSheafData := ∏ a : Fin n, (P a).ker
  let gx : C ⟶ curvePow k C (n + 1) :=
    pullback.lift ((C ↘ Spec (.of k)) ≫ x) (𝟙 C) (by
      change ((C ↘ Spec (.of k)) ≫ x) ≫ (curvePow k C n ↘ Spec (.of k)) =
        𝟙 C ≫ (C ↘ Spec (.of k))
      rw [Category.assoc, hx_over, Category.comp_id, Category.id_comp])
  have hgx_fst : gx ≫ curvePowFst k C n = (C ↘ Spec (.of k)) ≫ x := pullback.lift_fst _ _ _
  have hgx_snd : gx ≫ curvePowSnd k C n = 𝟙 C := pullback.lift_snd _ _ _
  have hsq_C : IsPullback gx (C ↘ Spec (.of k)) (curvePowFst k C n) x := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk gx (C ↘ Spec (.of k)) hgx_fst) fun c ↦ ?_)
    refine ⟨c.fst ≫ curvePowSnd k C n, ?_, ?_, fun {m} hm1 _ ↦ ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · change (c.fst ≫ curvePowSnd k C n) ≫ gx ≫ curvePowFst k C n =
          c.fst ≫ curvePowFst k C n
        calc (c.fst ≫ curvePowSnd k C n) ≫ gx ≫ curvePowFst k C n
            = c.fst ≫ (curvePowSnd k C n ≫ (C ↘ Spec (.of k))) ≫ x := by
              rw [hgx_fst, Category.assoc, Category.assoc]
          _ = c.fst ≫ (curvePowFst k C n ≫ (curvePow k C n ↘ Spec (.of k))) ≫ x := by
              rw [show curvePowSnd k C n ≫ (C ↘ Spec (.of k)) =
                curvePowFst k C n ≫ (curvePow k C n ↘ Spec (.of k)) from
                  pullback.condition.symm]
          _ = ((c.fst ≫ curvePowFst k C n) ≫ (curvePow k C n ↘ Spec (.of k))) ≫ x := by
              simp only [Category.assoc]
          _ = (c.snd ≫ (x ≫ (curvePow k C n ↘ Spec (.of k)))) ≫ x := by
              rw [c.condition]
              simp only [Category.assoc]
          _ = c.snd ≫ x := by rw [hx_over, Category.comp_id]
          _ = c.fst ≫ curvePowFst k C n := c.condition.symm
      · change (c.fst ≫ curvePowSnd k C n) ≫ gx ≫ curvePowSnd k C n =
          c.fst ≫ curvePowSnd k C n
        rw [hgx_snd, Category.comp_id]
    · change c.fst ≫ curvePowSnd k C n ≫ (C ↘ Spec (.of k)) = c.snd
      rw [show curvePowSnd k C n ≫ (C ↘ Spec (.of k)) =
          curvePowFst k C n ≫ (curvePow k C n ↘ Spec (.of k)) from pullback.condition.symm,
        ← Category.assoc, c.condition, Category.assoc, hx_over, Category.comp_id]
    · change m ≫ gx = c.fst at hm1
      calc m = m ≫ 𝟙 C := (Category.comp_id m).symm
        _ = m ≫ gx ≫ curvePowSnd k C n := by rw [hgx_snd]
        _ = (m ≫ gx) ≫ curvePowSnd k C n := (Category.assoc _ _ _).symm
        _ = c.fst ≫ curvePowSnd k C n := by rw [hm1]
  have hcomap_Dx : (univDivIdeal k C n).comap gx = Dx := by
    rw [univDivIdeal_def, Scheme.IdealSheafData.comap_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [diagSecIdeal_def, ← ker_diagSec k C a]
    have hsq_a : IsPullback (P a) x gx (diagSec k C a) := by
      have hcomm : P a ≫ gx = x ≫ diagSec k C a := by
        refine pullback.hom_ext ?_ ?_
        · change P a ≫ gx ≫ curvePowFst k C n = x ≫ diagSec k C a ≫ curvePowFst k C n
          rw [hgx_fst, diagSec_comp_fst, Category.comp_id, ← Category.assoc, hP_over a,
            Category.id_comp]
        · change P a ≫ gx ≫ curvePowSnd k C n = x ≫ diagSec k C a ≫ curvePowSnd k C n
          rw [hgx_snd, diagSec_comp_snd, Category.comp_id]
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk (P a) x hcomm) fun c ↦ ?_)
      refine ⟨c.fst ≫ (C ↘ Spec (.of k)), ?_, ?_, fun {m} hm1 _ ↦ ?_⟩
      · have h2 := congrArg (· ≫ curvePowSnd k C n) c.condition
        have h1 := congrArg (· ≫ curvePowFst k C n) c.condition
        simp only [Category.assoc, hgx_fst, hgx_snd, diagSec_comp_fst, diagSec_comp_snd,
          Category.comp_id] at h1 h2
        change (c.fst ≫ (C ↘ Spec (.of k))) ≫ P a = c.fst
        dsimp only [P]
        calc (c.fst ≫ (C ↘ Spec (.of k))) ≫ x ≫ curvePowProj k C a
            = (c.fst ≫ (C ↘ Spec (.of k)) ≫ x) ≫ curvePowProj k C a := by
              simp only [Category.assoc]
          _ = c.snd ≫ curvePowProj k C a := by rw [h1]
          _ = c.fst := h2.symm
      · have h1 := congrArg (· ≫ curvePowFst k C n) c.condition
        simpa [Category.assoc, hgx_fst, diagSec_comp_fst, Category.comp_id] using h1
      · change m ≫ P a = c.fst at hm1
        calc m = m ≫ 𝟙 (Spec (.of k)) := (Category.comp_id m).symm
          _ = m ≫ P a ≫ (C ↘ Spec (.of k)) := by rw [hP_over a]
          _ = (m ≫ P a) ≫ (C ↘ Spec (.of k)) := (Category.assoc _ _ _).symm
          _ = c.fst ≫ (C ↘ Spec (.of k)) := by rw [hm1]
    have _ : IsProper (curvePowFst k C n) := isProper_curvePowFst k C n
    have _ : IsClosedImmersion (diagSec k C a) :=
      (diagSec k C a).isClosedImmersion_of_comp_eq_id (diagSec_comp_fst k C a)
    exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (diagSec k C a) hsq_a).symm
  let eDx : Dx.subscheme ≅ ((univDivIdeal k C n).comap gx).subscheme :=
    eqToIso (congrArg Scheme.IdealSheafData.subscheme hcomap_Dx.symm)
  have heDx_ι : eDx.hom ≫ ((univDivIdeal k C n).comap gx).subschemeι = Dx.subschemeι := by
    dsimp only [eDx]
    generalize (univDivIdeal k C n).comap gx = K at hcomap_Dx ⊢
    subst hcomap_Dx
    simp
  let gZ : Dx.subscheme ⟶ (univDivIdeal k C n).subscheme :=
    eDx.hom ≫ Scheme.IdealSheafData.subschemeMap ((univDivIdeal k C n).comap gx)
      (univDivIdeal k C n) gx ((univDivIdeal k C n).le_map_comap gx)
  let πx : Dx.subscheme ⟶ Spec (.of k) := Dx.subschemeι ≫ (C ↘ Spec (.of k))
  have hsq_Z : IsPullback gZ πx (univDivProj k C n) x := by
    have h0 := (univDivIdeal k C n).isPullback_subschemeMap_comap (curvePowFst k C n) hsq_C
    refine h0.of_iso eDx.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [gZ]
    · change ((univDivIdeal k C n).comap gx).subschemeι ≫ (C ↘ Spec (.of k)) =
        eDx.inv ≫ πx
      dsimp only [πx]
      rw [← heDx_ι, Category.assoc, Iso.inv_hom_id_assoc]
    · simp [univDivProj_def]
    · simp
  have hgZ_eval : gZ ≫ univDivEval k C n = Dx.subschemeι := by
    rw [univDivEval_def]
    dsimp only [gZ]
    rw [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι_assoc,
      reassoc_of% heDx_ι, hgx_snd, Category.comp_id]
  exact ⟨gZ, hsq_Z, hgZ_eval⟩

/-- Base-change identification of the fiber of `evalBundle k C n M` at a `k`-rational point
`x : Spec k ⟶ C^n` with the restriction of `M` to the effective degree-`n` divisor
`Dx = ∏ a, (x ≫ proj_a).ker`, matching `evalSection` with section pullback. -/
private lemma exists_evalBundle_fiber_baseChange {n : ℕ} (M : InvertibleSheaf C)
    (x : Spec (.of k) ⟶ curvePow k C n)
    (hx_over : x ≫ (curvePow k C n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    let P : Fin n → (Spec (.of k) ⟶ C) := fun a ↦ x ≫ curvePowProj k C a
    let Dx : C.IdealSheafData := ∏ a : Fin n, (P a).ker
    let πx : Dx.subscheme ⟶ Spec (.of k) := Dx.subschemeι ≫ (C ↘ Spec (.of k))
    ∃ bc : (Scheme.Modules.pullback x).obj (evalBundle k C n M).obj ≅
        (pushforward πx).obj ((Scheme.Modules.pullback Dx.subschemeι).obj M.obj),
      ∀ s : 𝟙_ C.Modules ⟶ M.obj,
        bc.hom.app ⊤
          (((Scheme.Modules.pullback x).obj (evalBundle k C n M).obj).unitHomEquivTop
            ((pullbackObjUnitIso x).inv ≫
              (Scheme.Modules.pullback x).map (evalSection k C n M s))) =
          Dx.subschemeι.pullbackSections M.obj ⊤ (M.obj.unitHomEquivTop s) := by
  let P : Fin n → (Spec (.of k) ⟶ C) := fun a ↦ x ≫ curvePowProj k C a
  let Dx : C.IdealSheafData := ∏ a : Fin n, (P a).ker
  let πx : Dx.subscheme ⟶ Spec (.of k) := Dx.subschemeι ≫ (C ↘ Spec (.of k))
  obtain ⟨gZ, hsq_Z, hgZ_eval⟩ := exists_univDiv_fiber_pullback k C x hx_over
  have _ : IsFinite (univDivProj k C n) := by
    rw [univDivProj_def]
    exact isFinite_univDivIdeal_comp_fst k C n
  have _ : IsIso ((pushforwardBaseChange hsq_Z.toCommSq).app
      ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)) :=
    isIso_pushforwardBaseChange_app_of_isAffineHom hsq_Z
      ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)
  let bc : (Scheme.Modules.pullback x).obj (evalBundle k C n M).obj ≅
      (pushforward πx).obj ((Scheme.Modules.pullback Dx.subschemeι).obj M.obj) :=
    (Scheme.Modules.pullback x).mapIso (eqToIso (evalBundle_obj k C n M)) ≪≫
      asIso ((pushforwardBaseChange hsq_Z.toCommSq).app
          ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)) ≪≫
      (pushforward πx).mapIso
        ((pullbackComp gZ (univDivEval k C n)).app M.obj ≪≫
          (pullbackCongr hgZ_eval).app M.obj)
  refine ⟨bc, fun s ↦ ?_⟩
  let evVec := ((Scheme.Modules.pullback x).obj (evalBundle k C n M).obj).unitHomEquivTop
    ((pullbackObjUnitIso x).inv ≫ (Scheme.Modules.pullback x).map (evalSection k C n M s))
  let ev0 : 𝟙_ (curvePow k C n).Modules ⟶
      (pushforward (univDivProj k C n)).obj
        ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj) :=
    (pullbackPushforwardAdjunction (univDivProj k C n)).unit.app
        (𝟙_ (curvePow k C n).Modules) ≫
      (pushforward (univDivProj k C n)).map
        ((pullbackObjUnitIso (univDivProj k C n)).hom ≫
          (pullbackObjUnitIso (univDivEval k C n)).inv ≫
          (Scheme.Modules.pullback (univDivEval k C n)).map s)
  have hev_comp : evalSection k C n M s ≫ (eqToIso (evalBundle_obj k C n M)).hom = ev0 := by
    dsimp only [evalSection, ev0]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hstep0 : ((Scheme.Modules.pullback x).map (eqToIso (evalBundle_obj k C n M)).hom).app ⊤
      evVec =
      x.pullbackSectionsLE ((pushforward (univDivProj k C n)).obj
        ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)) ⊤ ⊤ le_rfl
        (((pushforward (univDivProj k C n)).obj
          ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)).unitHomEquivTop ev0) := by
    have hmor : ((pullbackObjUnitIso x).inv ≫
        (Scheme.Modules.pullback x).map (evalSection k C n M s)) ≫
        (Scheme.Modules.pullback x).map (eqToIso (evalBundle_obj k C n M)).hom =
        (pullbackObjUnitIso x).inv ≫ (Scheme.Modules.pullback x).map ev0 := by
      rw [Category.assoc, ← Functor.map_comp, hev_comp]
    exact (unitHomEquivTop_comp'
        ((pullbackObjUnitIso x).inv ≫
          (Scheme.Modules.pullback x).map (evalSection k C n M s))
        ((Scheme.Modules.pullback x).map (eqToIso (evalBundle_obj k C n M)).hom)).symm.trans
      ((congrArg _ hmor).trans (unitHomEquivTop_pullback x ev0))
  have hev1 : ((pushforward (univDivProj k C n)).obj
      ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)).unitHomEquivTop ev0 =
      (univDivEval k C n).pullbackSectionsLE M.obj ⊤ ⊤ le_rfl (M.obj.unitHomEquivTop s) := by
    let u : (Scheme.Modules.pullback (univDivProj k C n)).obj (𝟙_ (curvePow k C n).Modules) ⟶
        (Scheme.Modules.pullback (univDivEval k C n)).obj M.obj :=
      (pullbackObjUnitIso (univDivProj k C n)).hom ≫
        (pullbackObjUnitIso (univDivEval k C n)).inv ≫
        (Scheme.Modules.pullback (univDivEval k C n)).map s
    have hunit_top : ((pushforward (univDivProj k C n)).obj
        ((Scheme.Modules.pullback (univDivProj k C n)).obj
          (𝟙_ (curvePow k C n).Modules))).unitHomEquivTop
        ((pullbackPushforwardAdjunction (univDivProj k C n)).unit.app
          (𝟙_ (curvePow k C n).Modules)) =
        ((Scheme.Modules.pullback (univDivProj k C n)).obj
          (𝟙_ (curvePow k C n).Modules)).unitHomEquivTop
          (pullbackObjUnitIso (univDivProj k C n)).inv :=
      (Scheme.Modules.unitHomEquivTop_apply _ _).trans
        ((Scheme.Hom.pullbackSections_apply (univDivProj k C n)
          (𝟙_ (curvePow k C n).Modules) ⊤ (1 : Γ(curvePow k C n, ⊤))).symm.trans
          ((Scheme.Hom.pullbackSectionsLE_self (univDivProj k C n)
            (𝟙_ (curvePow k C n).Modules) ⊤ (1 : Γ(curvePow k C n, ⊤))).symm.trans
            (pullbackObjUnitIso_inv_app_top_one (univDivProj k C n)).symm))
    have h1 : ((pushforward (univDivProj k C n)).obj
        ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)).unitHomEquivTop ev0 =
        u.app ⊤ (((Scheme.Modules.pullback (univDivProj k C n)).obj
          (𝟙_ (curvePow k C n).Modules)).unitHomEquivTop
            (pullbackObjUnitIso (univDivProj k C n)).inv) :=
      (unitHomEquivTop_comp'
        ((pullbackPushforwardAdjunction (univDivProj k C n)).unit.app
          (𝟙_ (curvePow k C n).Modules))
        ((pushforward (univDivProj k C n)).map u)).trans
        (congrArg (u.app ⊤) hunit_top)
    have hcomp_u : (pullbackObjUnitIso (univDivProj k C n)).inv ≫ u =
        (pullbackObjUnitIso (univDivEval k C n)).inv ≫
          (Scheme.Modules.pullback (univDivEval k C n)).map s := by
      dsimp only [u]
      have hinv : (pullbackObjUnitIso (univDivProj k C n)).inv ≫
          (pullbackObjUnitIso (univDivProj k C n)).hom = 𝟙 _ :=
        (pullbackObjUnitIso (univDivProj k C n)).inv_hom_id
      simp only [← Category.assoc, hinv, Category.id_comp]
    exact h1.trans
      ((unitHomEquivTop_comp' (pullbackObjUnitIso (univDivProj k C n)).inv u).symm.trans
        ((congrArg _ hcomp_u).trans (unitHomEquivTop_pullback (univDivEval k C n) s)))
  have hbc_apply : bc.hom.app ⊤ evVec =
      (((pushforward πx).map ((pullbackComp gZ (univDivEval k C n)).app M.obj ≪≫
          (pullbackCongr hgZ_eval).app M.obj).hom).app ⊤)
        (((pushforwardBaseChange hsq_Z.toCommSq).app
          ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)).app ⊤
          (((Scheme.Modules.pullback x).map (eqToIso (evalBundle_obj k C n M)).hom).app ⊤
            evVec)) := by
    dsimp only [bc]
    rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.mapIso_hom,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hstep1 : (((pushforwardBaseChange hsq_Z.toCommSq).app
      ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)).app ⊤)
      (((Scheme.Modules.pullback x).map (eqToIso (evalBundle_obj k C n M)).hom).app ⊤ evVec) =
      gZ.pullbackSectionsLE ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj)
        ⊤ ⊤ le_rfl
        ((univDivEval k C n).pullbackSectionsLE M.obj ⊤ ⊤ le_rfl (M.obj.unitHomEquivTop s)) :=
    (congrArg _ (hstep0.trans (congrArg _ hev1))).trans
      (pushforwardBaseChange_app_app_pullbackSectionsLE hsq_Z.toCommSq
        ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj) ⊤ ⊤ le_rfl
        ((univDivEval k C n).pullbackSectionsLE M.obj ⊤ ⊤ le_rfl (M.obj.unitHomEquivTop s)))
  have hcomp' := Scheme.Hom.pullbackSectionsLE_comp_hom (univDivEval k C n) M.obj ⊤ gZ ⊤
    (fun _ _ ↦ trivial) (W := ⊤) (fun _ _ ↦ trivial) (M.obj.unitHomEquivTop s)
  have hcongr := Scheme.Hom.pullbackSectionsLE_congr (gZ ≫ univDivEval k C n) M.obj ⊤ ⊤
    (fun _ _ ↦ trivial) hgZ_eval (M.obj.unitHomEquivTop s)
  exact hbc_apply.trans ((congrArg _ hstep1).trans
    ((pushforward_map_iso_trans_app_top πx ((pullbackComp gZ (univDivEval k C n)).app M.obj)
      ((pullbackCongr hgZ_eval).app M.obj) _).trans
      ((congrArg _ hcomp').trans (hcongr.trans (Scheme.Hom.pullbackSectionsLE_self _ _ _ _)))))

/-- **Main fiber-kernel bound.** Over an algebraically closed field `k`, if
`s : Fin v → (𝒪_C ⟶ M)` gives `v` `k`-linearly independent global sections of an invertible
sheaf `M` on a smooth proper curve `C / k` (with `FiniteDimensional k Γ(M, ⊤)`) and the dualized
Koszul map `evalFlagKoszulMap k C n r v M s` on `X_r = (flagData (evalBundle k C n M) r).space`
is NOT an epimorphism, then there exist `n` `k`-rational points `P : Fin n → (Spec k ⟶ C)` with
`v - (n - r) ≤ Module.finrank k Γ(M ⊗ (∏ a, (P a).ker).sheaf, ⊤)`. -/
theorem exists_point_high_kernel_of_not_epi [IsAlgClosed k] {n r v : ℕ}
    (M : InvertibleSheaf C) [FiniteDimensional k Γ(M.obj, ⊤)]
    (s : Fin v → (𝟙_ C.Modules ⟶ M.obj))
    (hs_ind : LinearIndependent k (fun j : Fin v ↦ M.obj.unitHomEquivTop (s j)))
    (hnot : ¬ Epi (evalFlagKoszulMap k C n r v M s)) :
    ∃ P : Fin n → (Spec (.of k) ⟶ C),
      (∀ a : Fin n, P a ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) ∧
      v - (n - r) ≤
        Module.finrank k Γ(M.obj ⊗ (∏ a : Fin n, (P a).ker).sheaf, ⊤) := by
  let E := evalBundle k C n M
  let D_flag := flagData E r
  let Xr := D_flag.space
  have _ : IsProper (curvePow k C n ↘ Spec (.of k)) := instIsProperCurvePow k C n
  have _ : IsProper (Xr ↘ Spec (.of k)) := isProper_flagData E r
  have _ : HasFiniteBiproducts Xr.Modules := Abelian.hasFiniteBiproducts
  have _ : (⨁ fun _ : Fin v ↦ (FiniteLocallyFreeSheaf.dual D_flag.quot).obj).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Xr.ringCatSheaf).prop_of_iso
      (bundlePowIsoBiproduct (FiniteLocallyFreeSheaf.dual D_flag.quot) v).symm
      inferInstance
  obtain ⟨y, hy_over, hy_zero⟩ := exists_rationalPoint_pullback_eq_zero_of_not_epi k
    (evalFlagKoszulMap k C n r v M s) hnot
  have hy_psi : ∀ j : Fin v,
      (Scheme.Modules.pullback y).map (evalFlagSection k C n r M (s j)) = 0 := by
    intro j
    refine pullback_map_eq_zero_of_dualEvalSection_eq_zero y D_flag.quot _ ?_
    rw [← ι_evalFlagKoszulMap k C n r v M s j, Functor.map_comp, hy_zero, comp_zero]
  let x : Spec (.of k) ⟶ curvePow k C n := y ≫ D_flag.proj
  have hx_over : x ≫ (curvePow k C n ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    dsimp only [x]
    rw [Category.assoc, ← flagData_over_hom E r, hy_over]
  let P : Fin n → (Spec (.of k) ⟶ C) := fun a ↦ x ≫ curvePowProj k C a
  have hP_over : ∀ a : Fin n, P a ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := fun a ↦ by
    dsimp only [P]
    rw [Category.assoc, HomIsOver.comp_over, hx_over]
  let Dx : C.IdealSheafData := ∏ a : Fin n, (P a).ker
  refine ⟨P, hP_over, ?_⟩
  obtain ⟨bc, hbc_top⟩ := exists_evalBundle_fiber_baseChange k C M x hx_over
  let evVec : Fin v → Γ((Scheme.Modules.pullback x).obj E.obj, ⊤) := fun j ↦
    ((Scheme.Modules.pullback x).obj E.obj).unitHomEquivTop
      ((pullbackObjUnitIso x).inv ≫ (Scheme.Modules.pullback x).map (evalSection k C n M (s j)))
  let _ : Scheme.Over (Spec (.of k)) (Spec (.of k)) := ⟨𝟙 (Spec (.of k))⟩
  let eKx : (Scheme.Modules.pullback x).obj E.obj ≅
      (Scheme.Modules.pullback y).obj ((FiniteLocallyFreeSheaf.pullback D_flag.proj).obj E).obj :=
    (pullbackComp y D_flag.proj).symm.app E.obj ≪≫
      (Scheme.Modules.pullback y).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj D_flag.proj E)).symm
  let evLin : (Fin v → k) →ₗ[k] Γ((Scheme.Modules.pullback x).obj E.obj, ⊤) :=
    Fintype.linearCombination k evVec
  let qy : Γ((Scheme.Modules.pullback x).obj E.obj, ⊤) →ₗ[k]
      Γ((Scheme.Modules.pullback y).obj D_flag.quot.obj, ⊤) :=
    { toFun := (eKx.hom ≫ (Scheme.Modules.pullback y).map D_flag.quotMap).app ⊤
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
        exact Scheme.Modules.Hom.app_smul _ _ _ }
  have hcomp_zero : qy.comp evLin = 0 := by
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.single_apply, evLin,
      Fintype.linearCombination_apply_single, one_smul]
    change (eKx.hom ≫ (Scheme.Modules.pullback y).map D_flag.quotMap).app ⊤ (evVec j) = 0
    have hstep : (eKx.hom ≫ (Scheme.Modules.pullback y).map D_flag.quotMap).app ⊤ (evVec j) =
        ((Scheme.Modules.pullback y).obj D_flag.quot.obj).unitHomEquivTop
          (((pullbackObjUnitIso x).inv ≫
            (Scheme.Modules.pullback x).map (evalSection k C n M (s j))) ≫
            (eKx.hom ≫ (Scheme.Modules.pullback y).map D_flag.quotMap)) :=
      (unitHomEquivTop_comp'
        ((pullbackObjUnitIso x).inv ≫
          (Scheme.Modules.pullback x).map (evalSection k C n M (s j)))
        (eKx.hom ≫ (Scheme.Modules.pullback y).map D_flag.quotMap)).symm
    have hunit : (pullbackObjUnitIso x).inv ≫
        (pullbackComp y D_flag.proj).inv.app (𝟙_ (curvePow k C n).Modules) =
        (pullbackObjUnitIso y).inv ≫
          (Scheme.Modules.pullback y).map (pullbackObjUnitIso D_flag.proj).inv := by
      apply ((Scheme.Modules.pullback y).obj ((Scheme.Modules.pullback D_flag.proj).obj
        (𝟙_ (curvePow k C n).Modules))).unitHomEquivTop.injective
      have hL := (unitHomEquivTop_comp' (pullbackObjUnitIso x).inv
        ((pullbackComp y D_flag.proj).inv.app (𝟙_ (curvePow k C n).Modules))).trans
        (congrArg (((pullbackComp y D_flag.proj).inv.app (𝟙_ (curvePow k C n).Modules)).app ⊤)
          (pullbackObjUnitIso_inv_app_top_one x))
      have hR := (unitHomEquivTop_pullback y (pullbackObjUnitIso D_flag.proj).inv).trans
        (congrArg (y.pullbackSectionsLE _ ⊤ ⊤ le_rfl)
          (pullbackObjUnitIso_inv_app_top_one D_flag.proj))
      exact hL.trans ((Scheme.Hom.pullbackSectionsLE_comp D_flag.proj
        (𝟙_ (curvePow k C n).Modules) ⊤ y ⊤ le_rfl (W := ⊤) le_rfl
        (1 : Γ(curvePow k C n, ⊤))).trans hR.symm)
    have hmor : ((pullbackObjUnitIso x).inv ≫
        (Scheme.Modules.pullback x).map (evalSection k C n M (s j))) ≫
        (eKx.hom ≫ (Scheme.Modules.pullback y).map D_flag.quotMap) =
        (pullbackObjUnitIso y).inv ≫
          (Scheme.Modules.pullback y).map (evalFlagSection k C n r M (s j)) := by
      have hsymm : ((pullbackComp y (flagData (evalBundle k C n M) r).proj).symm.app
          (evalBundle k C n M).obj).hom =
          (pullbackComp y (flagData (evalBundle k C n M) r).proj).inv.app
            (evalBundle k C n M).obj := rfl
      dsimp only [evalFlagSection, eKx, E, D_flag, x]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
      rw [hsymm]
      have hnat := (pullbackComp y (flagData (evalBundle k C n M) r).proj).inv.naturality
        (evalSection k C n M (s j))
      rw [reassoc_of% hnat, reassoc_of% hunit]
    have hmor_zero : (pullbackObjUnitIso y).inv ≫
        (Scheme.Modules.pullback y).map (evalFlagSection k C n r M (s j)) = 0 := by
      rw [hy_psi j, comp_zero]
    exact hstep.trans ((congrArg _ (hmor.trans hmor_zero)).trans
      (Scheme.Modules.unitHomEquivTop_zero _))
  have hSy : ((ShortComplex.mk D_flag.kerIncl D_flag.quotMap D_flag.kerQuotCompZero).map
      (Scheme.Modules.pullback y)).ShortExact :=
    shortExact_pullback_of_finiteLocallyFree y D_flag.quot D_flag.kerQuotShortExact
  have _ : ((ShortComplex.mk D_flag.kerIncl D_flag.quotMap D_flag.kerQuotCompZero).map
      (Scheme.Modules.pullback y)).X₁.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback y _
  have _ : ((ShortComplex.mk D_flag.kerIncl D_flag.quotMap D_flag.kerQuotCompZero).map
      (Scheme.Modules.pullback y)).X₂.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback y _
  have _ : ((ShortComplex.mk D_flag.kerIncl D_flag.quotMap D_flag.kerQuotCompZero).map
      (Scheme.Modules.pullback y)).X₃.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback y _
  have hSy_top := shortExact_sectionsFunctor_of_shortExact (isAffineOpen_top (Spec (.of k))) hSy
  let ky : FiniteLocallyFreeSheaf (Spec (.of k)) :=
    (FiniteLocallyFreeSheaf.pullback y).obj D_flag.ker
  have hky_obj : ky.obj = (Scheme.Modules.pullback y).obj D_flag.ker.obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj y D_flag.ker
  let pt₀ : Spec (.of k) := IsLocalRing.closedPoint k
  have hky_rank : ky.rank pt₀ = n - r := by
    rw [FiniteLocallyFreeSheaf.rank_pullback]
    change D_flag.ker.rank (y.base pt₀) = n - r
    rw [rank_flagData_ker E r, (hasLineBundleFiltration_evalBundle k C n M).rank_eq]
  obtain ⟨U, hptU, _, ⟨eU⟩⟩ := exists_affineOpen_basis ky pt₀
  have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ (Subsingleton.elim pt pt₀) ▸ hptU
  subst hU_top
  let eR : k ≃+* Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have heR : ∀ c : k, Scheme.Modules.baseRingToGlobalSections k (Spec (.of k)) c = eR c := by
    intro c
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change (Scheme.Hom.appTop (𝟙 (Spec (.of k)))) (eR c) = eR c
    simp
  let eU' : Module.Basis (Fin (ky.rank pt₀)) Γ(Spec (.of k), ⊤) Γ(ky.obj, ⊤) := eU
  let eK : (Fin (n - r) → k) ≃ₗ[k] Γ((Scheme.Modules.pullback y).obj D_flag.ker.obj, ⊤) :=
    { toFun := fun w ↦
        (eqToIso hky_obj).hom.app ⊤ (eU'.equivFun.symm (fun i ↦ eR (w (finCongr hky_rank i))))
      invFun := fun w i ↦
        eR.symm (eU'.equivFun ((eqToIso hky_obj).inv.app ⊤ w) (finCongr hky_rank.symm i))
      left_inv := fun w ↦ by
        funext i
        dsimp only
        have hih : (eqToIso hky_obj).inv.app ⊤ ((eqToIso hky_obj).hom.app ⊤
            (eU'.equivFun.symm (fun j ↦ eR (w (finCongr hky_rank j))))) =
            eU'.equivFun.symm (fun j ↦ eR (w (finCongr hky_rank j))) :=
          ConcreteCategory.congr_hom
            (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) (eqToIso hky_obj).hom_inv_id) _
        rw [hih, LinearEquiv.apply_symm_apply]
        simp
      right_inv := fun w ↦ by
        dsimp only
        have hfn : (fun i ↦ eR (eR.symm (eU'.equivFun ((eqToIso hky_obj).inv.app ⊤ w)
            (finCongr hky_rank.symm (finCongr hky_rank i))))) =
            eU'.equivFun ((eqToIso hky_obj).inv.app ⊤ w) := by
          funext i
          simp
        rw [hfn, LinearEquiv.symm_apply_apply]
        exact ConcreteCategory.congr_hom
          (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) (eqToIso hky_obj).inv_hom_id) w
      map_add' := fun w₁ w₂ ↦ by
        have hfn : (fun i ↦ eR ((w₁ + w₂) (finCongr hky_rank i))) =
            (fun i ↦ eR (w₁ (finCongr hky_rank i))) +
              (fun i ↦ eR (w₂ (finCongr hky_rank i))) := by
          funext i
          exact map_add eR _ _
        rw [hfn, map_add]
        exact map_add ((eqToIso hky_obj).hom.app ⊤).hom _ _
      map_smul' := fun c w ↦ by
        have hfn : (fun i ↦ eR ((c • w) (finCongr hky_rank i))) =
            eR c • (fun i ↦ eR (w (finCongr hky_rank i))) := by
          funext i
          exact map_mul eR c _
        rw [hfn, _root_.map_smul, Scheme.Modules.Hom.app_smul, RingHom.id_apply,
          Scheme.Modules.base_smul_globalSections, heR c] }
  have hrank_ker :
      Module.finrank k Γ((Scheme.Modules.pullback y).obj D_flag.ker.obj, ⊤) = n - r := by
    rw [← eK.finrank_eq, Module.finrank_fin_fun]
  have _ : FiniteDimensional k Γ((Scheme.Modules.pullback y).obj D_flag.ker.obj, ⊤) :=
    Module.Finite.equiv eK
  let incY : Γ((Scheme.Modules.pullback y).obj D_flag.ker.obj, ⊤) →ₗ[k]
      Γ((Scheme.Modules.pullback x).obj E.obj, ⊤) :=
    { toFun := ((Scheme.Modules.pullback y).map D_flag.kerIncl ≫ eKx.inv).app ⊤
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
        exact Scheme.Modules.Hom.app_smul _ _ _ }
  have hincY_inj : Function.Injective incY := by
    have h1 : Function.Injective (((Scheme.Modules.pullback y).map D_flag.kerIncl).app ⊤) :=
      (ModuleCat.mono_iff_injective _).mp hSy_top.mono_f
    have h2 : Function.Injective (eKx.inv.app ⊤) :=
      (ConcreteCategory.bijective_of_isIso (eKx.inv.app ⊤)).1
    exact h2.comp h1
  have hrange_eq_ker : LinearMap.range incY = LinearMap.ker qy := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    have hex :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSy_top.exact
        (eKx.hom.app ⊤ z)
    dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      ShortComplex.map_f, ShortComplex.map_g] at hex
    constructor
    · rintro ⟨w, rfl⟩
      have hcancel : eKx.hom.app ⊤ (incY w) =
          ((Scheme.Modules.pullback y).map D_flag.kerIncl).app ⊤ w := by
        change eKx.hom.app ⊤
          (((Scheme.Modules.pullback y).map D_flag.kerIncl ≫ eKx.inv).app ⊤ w) = _
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        exact ConcreteCategory.congr_hom
          (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) eKx.inv_hom_id) _
      change (eKx.hom ≫ (Scheme.Modules.pullback y).map D_flag.quotMap).app ⊤ (incY w) = 0
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      exact hex.mpr ⟨w, hcancel.symm⟩
    · intro hqz
      obtain ⟨w, hw⟩ := hex.mp hqz
      let w' : Γ((Scheme.Modules.pullback y).obj D_flag.ker.obj, ⊤) := w
      refine ⟨w', ?_⟩
      change ((Scheme.Modules.pullback y).map D_flag.kerIncl ≫ eKx.inv).app ⊤ w' = z
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      have hw' : (((Scheme.Modules.pullback y).map D_flag.kerIncl).app ⊤) w' =
          eKx.hom.app ⊤ z := hw
      rw [hw']
      exact ConcreteCategory.congr_hom
        (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) eKx.hom_inv_id) z
  have hfin_ker_qy : Module.finrank k (LinearMap.ker qy) = n - r := by
    rw [← hrange_eq_ker, LinearMap.finrank_range_of_inj hincY_inj, hrank_ker]
  have _ : FiniteDimensional k (LinearMap.ker qy) := by
    rw [← hrange_eq_ker]
    exact Module.Finite.range incY
  have hrange_le : LinearMap.range evLin ≤ LinearMap.ker qy := by
    rintro _ ⟨c, rfl⟩
    exact LinearMap.congr_fun hcomp_zero c
  have hfin_range : Module.finrank k (LinearMap.range evLin) ≤ n - r := by
    rw [← hfin_ker_qy]
    exact Submodule.finrank_mono hrange_le
  have hfin_ker_ev : v - (n - r) ≤ Module.finrank k (LinearMap.ker evLin) := by
    have hrn_eq := LinearMap.finrank_range_add_finrank_ker evLin
    rw [Module.finrank_fin_fun] at hrn_eq
    omega
  obtain ⟨h0_res, hS_res⟩ := shortExact_unit_pullback_closedImmersion C Dx M
  let ιM : Γ(M.obj ⊗ Dx.sheaf, ⊤) →ₗ[k] Γ(M.obj, ⊤) :=
    { toFun := ((M.obj ◁ Dx.sheafι) ≫ (ρ_ M.obj).hom).app ⊤
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
        exact Scheme.Modules.Hom.app_smul _ _ _ }
  have hιM_inj : Function.Injective ιM := by
    have _ : Mono ((M.obj ◁ Dx.sheafι) ≫ (ρ_ M.obj).hom) := hS_res.mono_f
    exact TauCeti.AlgebraicGeometry.Scheme.Modules.sections_injective
      ((M.obj ◁ Dx.sheafι) ≫ (ρ_ M.obj).hom)
  have _ : FiniteDimensional k Γ(M.obj ⊗ Dx.sheaf, ⊤) :=
    Module.Finite.of_injective ιM hιM_inj
  let comb : (Fin v → k) →ₗ[k] Γ(M.obj, ⊤) :=
    Fintype.linearCombination k (fun j ↦ M.obj.unitHomEquivTop (s j))
  have hcomb_inj : Function.Injective comb :=
    Fintype.linearIndependent_iff.mp hs_ind |> fun h ↦ by
      rw [injective_iff_map_eq_zero]
      intro c hc
      funext j
      exact h c hc j
  let πx : Dx.subscheme ⟶ Spec (.of k) := Dx.subschemeι ≫ (C ↘ Spec (.of k))
  let resVec : Fin v → Γ((Scheme.Modules.pullback Dx.subschemeι).obj M.obj, ⊤) := fun j ↦
    Dx.subschemeι.pullbackSections M.obj ⊤ (M.obj.unitHomEquivTop (s j))
  have hscale : ∀ a : k,
      Dx.subschemeι.appTop (Scheme.Modules.baseRingToGlobalSections k C a) =
        πx.appTop (eR a) := fun a ↦ by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change Dx.subschemeι.appTop ((C ↘ Spec (.of k)).appTop (eR a)) = πx.appTop (eR a)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
  have hcomb_mem : ∀ c ∈ LinearMap.ker evLin, comb c ∈ LinearMap.range ιM := by
    intro c hc
    have hunit0 :
        ((pullbackPushforwardAdjunction Dx.subschemeι).unit.app M.obj).app ⊤ (comb c) = 0 := by
      have hbc0 : bc.hom.app ⊤ (evLin c) = 0 := by
        rw [LinearMap.mem_ker.mp hc, map_zero]
      have hsum_bc : (bc.hom.app ⊤ (evLin c) :
          Γ((Scheme.Modules.pullback Dx.subschemeι).obj M.obj, ⊤)) =
          ∑ j : Fin v, πx.appTop (eR (c j)) • resVec j := by
        dsimp only [evLin]
        rw [Fintype.linearCombination_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : bc.hom.app ⊤ (c j • evVec j) =
            (Scheme.Modules.baseRingToGlobalSections k (Spec (.of k)) (c j)) •
              bc.hom.app ⊤ (evVec j) := by
          rw [Scheme.Modules.base_smul_globalSections]
          exact Scheme.Modules.Hom.app_smul bc.hom _ _
        rw [h1, heR (c j), hbc_top (s j)]
        rfl
      have hsum_unit :
          (((pullbackPushforwardAdjunction Dx.subschemeι).unit.app M.obj).app ⊤ (comb c) :
            Γ((Scheme.Modules.pullback Dx.subschemeι).obj M.obj, ⊤)) =
          ∑ j : Fin v, πx.appTop (eR (c j)) • resVec j := by
        dsimp only [comb]
        rw [Fintype.linearCombination_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Scheme.Modules.base_smul_globalSections, ← Scheme.Hom.pullbackSections_apply,
          map_smulₛₗ]
        change (Dx.subschemeι.appTop (Scheme.Modules.baseRingToGlobalSections k C (c j))) •
          resVec j = πx.appTop (eR (c j)) • resVec j
        rw [hscale (c j)]
      exact hsum_unit.trans (hsum_bc.symm.trans hbc0)
    have hex := TauCeti.AlgebraicGeometry.Scheme.Modules.exact_sections hS_res (comb c)
    exact hex.mp hunit0
  have hle_range :
      LinearMap.range (comb.comp (LinearMap.ker evLin).subtype) ≤ LinearMap.range ιM := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    exact hcomb_mem c hc
  have hfin1 : Module.finrank k (LinearMap.ker evLin) =
      Module.finrank k (LinearMap.range (comb.comp (LinearMap.ker evLin).subtype)) :=
    (LinearMap.finrank_range_of_inj fun x y h ↦ Subtype.ext (hcomb_inj h)).symm
  have hfin2 : Module.finrank k (LinearMap.range (comb.comp (LinearMap.ker evLin).subtype)) ≤
      Module.finrank k (LinearMap.range ιM) :=
    Submodule.finrank_mono hle_range
  have hfin3 : Module.finrank k (LinearMap.range ιM) =
      Module.finrank k Γ(M.obj ⊗ Dx.sheaf, ⊤) :=
    LinearMap.finrank_range_of_inj hιM_inj
  change v - (n - r) ≤ Module.finrank k Γ(M.obj ⊗ Dx.sheaf, ⊤)
  omega

end CurveEvaluation

end FiberKernel

end AlgebraicGeometry
