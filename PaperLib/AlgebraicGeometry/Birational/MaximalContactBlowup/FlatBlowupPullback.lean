module

public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.FlatTransform

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-!
# Permissible Marked Blowup Towers, Principalization Realization, and Automorphism Equivariance

Building on `PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.FlatTransform`, this
module constructs blowup automorphism lifts (`blowupAut`), lifted group actions
(`liftBlowupAction`), permissible modification blowup steps (`MarkedBlowupStep`), and iterated
permissible marked blowup towers (`MarkedBlowupTower`) on `Scheme.{u}`, proving birational pullback
of effective Cartier divisors onto reduced schemes, modification blowup-tower realization,
multiplicity-`1` principalization and strong-resolution bridges, step-by-step étale and flat
universally open base change of marked blowup towers, `Aut(X, M)`-equivariance, and concrete
arithmetic and `𝔸²_ℚ` witnesses (Bierstone–Milman 1997, §§1, 4, Włodarczyk 2005, §§3.4, 4, and
Kollár 2007, Ch. 3).

## Main declarations

* `AlgebraicGeometry.MaximalContactBlowup.FlatBlowupPullback`:
  `blowupAut`, `blowupAut_hom_blowupToBase`, `blowupAut_inv_blowupToBase`, `eq_blowupAut_hom`,
  `blowupAut_one`, `blowupAut_mul`, `liftBlowupAction`, `liftBlowupAction_apply`,
  `MarkedBlowupStep`, `markedBlowupStep_iff`, `MarkedBlowupTower`, `markedBlowupTower_zero_iff`,
  `markedBlowupTower_succ_iff`, `comap_isEffectiveCartier_of_isBirational`,
  `MarkedBlowupTower.isBlowupTower`, `MarkedBlowupTower.isModification`,
  `MarkedBlowupTower.isIso_morphismRestrict_of_disjoint`,
  `MarkedBlowupTower.isEffectiveCartier_comap`, `MarkedBlowupTower.isPrincipalization`,
  `MarkedBlowupTower.isStrongResolution_of_top`,
  `isModification_of_isPullback_of_universallyOpen`, `MarkedBlowupStep.comap_of_flat`,
  `MarkedBlowupTower.pullback_of_etale`, `MarkedBlowupTower.pullback_one_of_flat`,
  `eq_blowupMapIso_hom`, `comap_markedTransform_blowupMapIso`,
  `blowupAut_hom_eq_blowupCongr_comp_blowupMap`, `comap_markedTransform_blowupAut`,
  `comap_markedTransform_liftBlowupAction`, `markedBlowupStep_specInt_four_two`,
  `markedBlowupTower_specInt_four_two`, `not_markedBlowupStep_specInt_two_two`,
  `markedBlowupStep_affinePlaneOrigin`, `markedBlowupTower_affinePlaneOrigin`,
  `not_markedBlowupTower_zero_affinePlaneOrigin`, `affinePlanePermAction`, `affinePlaneSwapAut`,
  `comap_affinePlaneOriginIdealSheaf_perm`, `affinePlanePermAction_swap_mul_self`,
  `affinePlaneBlowupPermAction`, `blowupAut_witness_specInt`, `blowupAut_affinePlaneSwap_ne_one`,
  `blowupAut_affinePlaneSwap_mul_self`, `liftBlowupAction_witness_specInt`,
  `liftBlowupAction_witness_affinePlane`, `comap_markedTransform_affinePlaneBlowupPermAction`.
-/

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits IsLocalRing MorphismProperty TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.MaximalContactBlowup.FlatTransform

namespace AlgebraicGeometry.MaximalContactBlowup.FlatBlowupPullback

attribute [local instance] isIso_blowupMap flat_blowupMap universallyOpen_blowupMap
  smooth_blowupMap etale_blowupMap

/-! ### 1. Automorphism Blowup Lifts, Group Actions, and Permissible Marked Blowup Towers -/
section Definitions
variable {Z X : Scheme.{u}}

private lemma comap_asIso_inv_eq_of_comap_hom_eq {C : X.IdealSheafData} {α : Aut X}
    (hα : C.comap α.asIso.hom = C) : C.comap α.asIso.inv = C := by
  calc
    C.comap α.asIso.inv = (C.comap α.asIso.hom).comap α.asIso.inv := by rw [hα]
    _ = C.comap (α.asIso.inv ≫ α.asIso.hom) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
    _ = C := by rw [Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

/-- Canonical blowup automorphism `Aut C.blowup` lifting `α : Aut X` fixing `C`
(`\label{def:mcb_fpb_aut_and_towers}`). -/
noncomputable def blowupAut (C : X.IdealSheafData) (α : Aut X)
    (hα : C.comap α.asIso.hom = C) : Aut C.blowup :=
  have hCartHom : (C.comap (C.blowupToBase ≫ α.asIso.hom)).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.comap_comp, hα]
    exact C.isEffectiveCartier_comap_blowupToBase
  have hCartInv : (C.comap (C.blowupToBase ≫ α.asIso.inv)).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.comap_comp, comap_asIso_inv_eq_of_comap_hom_eq hα]
    exact C.isEffectiveCartier_comap_blowupToBase
  Aut.of
    { hom := C.blowupLift (C.blowupToBase ≫ α.asIso.hom) hCartHom
      inv := C.blowupLift (C.blowupToBase ≫ α.asIso.inv) hCartInv
      hom_inv_id := C.blowup_hom_ext (by simp)
        (by simpa using C.isEffectiveCartier_comap_blowupToBase)
      inv_hom_id := C.blowup_hom_ext (by simp)
        (by simpa using C.isEffectiveCartier_comap_blowupToBase) }

/-- `(blowupAut C α hα).asIso.hom` intertwines `C.blowupToBase` with `α.asIso.hom`
(`\label{def:mcb_fpb_aut_and_towers}`). -/
@[reassoc (attr := simp)] theorem blowupAut_hom_blowupToBase (C : X.IdealSheafData) (α : Aut X)
    (hα : C.comap α.asIso.hom = C) :
    (blowupAut C α hα).asIso.hom ≫ C.blowupToBase = C.blowupToBase ≫ α.asIso.hom :=
  C.blowupLift_blowupToBase _ _

/-- `(blowupAut C α hα).asIso.inv` intertwines `C.blowupToBase` with `α.asIso.inv`
(`\label{def:mcb_fpb_aut_and_towers}`). -/
@[reassoc (attr := simp)] theorem blowupAut_inv_blowupToBase (C : X.IdealSheafData) (α : Aut X)
    (hα : C.comap α.asIso.hom = C) :
    (blowupAut C α hα).asIso.inv ≫ C.blowupToBase = C.blowupToBase ≫ α.asIso.inv :=
  C.blowupLift_blowupToBase _ _

/-- Uniqueness of `(blowupAut C α hα).asIso.hom` over `α.asIso.hom`
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem eq_blowupAut_hom {C : X.IdealSheafData} {α : Aut X} (hα : C.comap α.asIso.hom = C)
    {φ : C.blowup ⟶ C.blowup} (hφ : φ ≫ C.blowupToBase = C.blowupToBase ≫ α.asIso.hom) :
    φ = (blowupAut C α hα).asIso.hom :=
  C.blowup_hom_ext (hφ.trans (blowupAut_hom_blowupToBase C α hα).symm) <| by
    rw [hφ, Scheme.IdealSheafData.comap_comp, hα]
    exact C.isEffectiveCartier_comap_blowupToBase

/-- `blowupAut` sends `1 : Aut X` to `1 : Aut C.blowup`
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
@[simp] theorem blowupAut_one (C : X.IdealSheafData)
    (h1 : C.comap (1 : Aut X).asIso.hom = C := Scheme.IdealSheafData.comap_id C) :
    blowupAut C 1 h1 = 1 := by
  ext1
  ext1
  exact (eq_blowupAut_hom h1 (by simp)).symm

/-- `blowupAut` preserves multiplication in `Aut`
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem blowupAut_mul (C : X.IdealSheafData) {α β : Aut X}
    (hα : C.comap α.asIso.hom = C) (hβ : C.comap β.asIso.hom = C)
    (hαβ : C.comap (α * β).asIso.hom = C := by
      rw [Aut.mul_asIso, Iso.trans_hom, Scheme.IdealSheafData.comap_comp, hα, hβ]) :
    blowupAut C (α * β) hαβ = blowupAut C α hα * blowupAut C β hβ := by
  ext1
  ext1
  symm
  exact eq_blowupAut_hom hαβ (by simp [Aut.mul_asIso])

/-- Lifted group action `G →* Aut C.blowup` from `σ : G →* Aut X` preserving `C`
(`\label{def:mcb_fpb_aut_and_towers}`). -/
noncomputable def liftBlowupAction {G : Type*} [Group G] (C : X.IdealSheafData)
    (σ : G →* Aut X) (hσ : ∀ γ : G, C.comap (σ γ).asIso.hom = C) : G →* Aut C.blowup where
  toFun γ := blowupAut C (σ γ) (hσ γ)
  map_one' := by simp [map_one]
  map_mul' γ₁ γ₂ := by
    have h12 : C.comap (σ (γ₁ * γ₂)).asIso.hom = C := hσ (γ₁ * γ₂)
    simpa [map_mul] using blowupAut_mul C (hσ γ₁) (hσ γ₂) (by simpa [map_mul] using h12)

/-- Evaluation of `liftBlowupAction` (`\label{def:mcb_fpb_aut_and_towers}`). -/
@[simp] theorem liftBlowupAction_apply {G : Type*} [Group G] (C : X.IdealSheafData)
    (σ : G →* Aut X) (hσ : ∀ γ : G, C.comap (σ γ).asIso.hom = C) (γ : G) :
    liftBlowupAction C σ hσ γ = blowupAut C (σ γ) (hσ γ) := rfl

/-- Permissible modification blowup step for `M : MarkedIdeal X` along `C : X.IdealSheafData`
(`\label{def:mcb_fpb_aut_and_towers}`). -/
structure MarkedBlowupStep (M : MarkedIdeal X) (C : X.IdealSheafData) : Prop where
  /-- Algebraic permissibility `M.ideal ≤ C ^ M.mult`. -/
  isPermissibleCenter : M.IsPermissibleCenter C
  /-- Modification property of `C.blowupToBase`. -/
  isModification_blowupToBase : IsModification C.blowupToBase

/-- Unfolding equivalence for `MarkedBlowupStep M C` (`\label{def:mcb_fpb_aut_and_towers}`). -/
@[simp, grind =] theorem markedBlowupStep_iff {M : MarkedIdeal X} {C : X.IdealSheafData} :
    MarkedBlowupStep M C ↔ M.IsPermissibleCenter C ∧ IsModification C.blowupToBase :=
  ⟨fun h ↦ ⟨h.isPermissibleCenter, h.isModification_blowupToBase⟩, fun ⟨hp, hm⟩ ↦ ⟨hp, hm⟩⟩

/-- Inductive `k`-step permissible marked blowup tower resolving `M : MarkedIdeal X`
(`\label{def:mcb_fpb_aut_and_towers}`). -/
inductive MarkedBlowupTower : ℕ → ∀ {Z X : Scheme.{u}}, MarkedIdeal X → (Z ⟶ X) → Prop
  | zero {Z X : Scheme.{u}} (M : MarkedIdeal X) (f : Z ⟶ X) [IsIso f]
      (hres : (M.comap f).IsResolved) : MarkedBlowupTower 0 M f
  | succ {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X} (C : X.IdealSheafData)
      (hstep : MarkedBlowupStep M C) (h : Z ⟶ C.blowup)
      (hh : MarkedBlowupTower k (M.markedTransform C) h) :
      MarkedBlowupTower (k + 1) M (h ≫ C.blowupToBase)

/-- Characterization of `MarkedBlowupTower 0 M f` (`\label{def:mcb_fpb_aut_and_towers}`). -/
@[simp, grind =] theorem markedBlowupTower_zero_iff {M : MarkedIdeal X} {f : Z ⟶ X} :
    MarkedBlowupTower 0 M f ↔ IsIso f ∧ (M.comap f).IsResolved :=
  ⟨fun h ↦ by
      cases h with
      | zero _ _ hres => exact ⟨inferInstance, hres⟩,
    fun ⟨hiso, hres⟩ ↦ @MarkedBlowupTower.zero _ _ M f hiso hres⟩

/-- Characterization of `MarkedBlowupTower (k + 1) M f` (`\label{def:mcb_fpb_aut_and_towers}`). -/
@[grind =] theorem markedBlowupTower_succ_iff {k : ℕ} {M : MarkedIdeal X} {f : Z ⟶ X} :
    MarkedBlowupTower (k + 1) M f ↔
      ∃ (C : X.IdealSheafData) (h : Z ⟶ C.blowup),
        MarkedBlowupStep M C ∧ MarkedBlowupTower k (M.markedTransform C) h ∧
          f = h ≫ C.blowupToBase :=
  ⟨fun ht ↦ by
      cases ht with
      | succ C hstep h hh => exact ⟨C, h, hstep, hh, rfl⟩,
    fun ⟨C, h, hstep, hh, hfeq⟩ ↦ hfeq ▸ MarkedBlowupTower.succ C hstep h hh⟩
end Definitions

/-! ### 2. Birational Cartier Pullback and Principalization Realization of Towers -/
section PrincipalizationBridge

/-- **Birational pullback of effective Cartier divisors** onto reduced schemes
(`\label{thm:mcb_fpb_principalization_bridge}`). -/
theorem comap_isEffectiveCartier_of_isBirational {Z Y : Scheme.{u}} [IsReduced Z] (f : Z ⟶ Y)
    [IsBirational f] {D : Y.IdealSheafData} (hD : D.IsEffectiveCartier) :
    (D.comap f).IsEffectiveCartier := by
  obtain ⟨W, _, hdZ, hisoW⟩ := IsBirational.exists_isIso_morphismRestrict (f := f)
  have hflatW : ∀ z : Z, f z ∈ W → (f.stalkMap z).hom.Flat :=
    (f.flat_restrict_iff W).mp inferInstance
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro z
  obtain ⟨U, hfzU, a, ha, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff D).mp hD (f z)
  obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := f ⁻¹ᵁ U.1) hfzU
  let b : Γ(Z, V) := f.appLE U.1 V hVU a
  have hDV : (D.comap f).ideal ⟨V, hV⟩ = Ideal.span {b} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_le D f U ⟨V, hV⟩ hVU, hUa, Ideal.map_span,
      Set.image_singleton]
  refine ⟨⟨V, hV⟩, hzV, b, fun c₁ c₂ hcb ↦ ?_, hDV⟩
  let c : Γ(Z, V) := c₁ - c₂
  have hcb0 : c * b = 0 := by
    have hcb' : b * c₁ = b * c₂ := hcb
    dsimp [c]
    rw [sub_mul, mul_comm c₁ b, mul_comm c₂ b, hcb', sub_self]
  suffices hc0 : c = 0 from sub_eq_zero.mp hc0
  by_contra hc_ne
  have hbc_ne : (Z.basicOpen c : Set Z).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hc_ne ?_
    have hbot : Z.basicOpen c = ⊥ := Opens.ext hemp
    have hpbot : PrimeSpectrum.basicOpen c = ⊥ := by
      have hpre := hV.fromSpec_preimage_basicOpen c
      rw [hbot, Scheme.Hom.preimage_bot] at hpre
      exact hpre.symm
    exact (PrimeSpectrum.basicOpen_eq_bot_iff c |>.mp hpbot).eq_zero
  obtain ⟨z₁, hz₁c, hz₁W⟩ := hdZ.inter_open_nonempty (Z.basicOpen c) (Z.basicOpen c).isOpen hbc_ne
  have hz₁V : z₁ ∈ V := Z.basicOpen_le c hz₁c
  have hfz₁U : f z₁ ∈ U.1 := hVU hz₁V
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk (f z₁)) :=
    (Y.presheaf.germ U.1 (f z₁) hfz₁U).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨f z₁, hfz₁U⟩
  have : Module.Flat Γ(Y, U.1) (Y.presheaf.stalk (f z₁)) :=
    IsLocalization.flat (Y.presheaf.stalk (f z₁))
      (U.2.primeIdealOf ⟨f z₁, hfz₁U⟩).asIdeal.primeCompl
  have ha_stalk : IsSMulRegular (Y.presheaf.stalk (f z₁)) (Y.presheaf.germ U.1 (f z₁) hfz₁U a) :=
    ha.of_flat
  let _ : Algebra (Y.presheaf.stalk (f z₁)) (Z.presheaf.stalk z₁) := (f.stalkMap z₁).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f z₁)) (Z.presheaf.stalk z₁) := hflatW z₁ hz₁W
  have hb_stalk : IsSMulRegular (Z.presheaf.stalk z₁) (Z.presheaf.germ V z₁ hz₁V b) := by
    have hcomp : f.appLE U.1 V hVU ≫ Z.presheaf.germ V z₁ hz₁V =
        Y.presheaf.germ U.1 (f z₁) hfz₁U ≫ f.stalkMap z₁ := by
      simp [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE]
    have hgb : Z.presheaf.germ V z₁ hz₁V b =
        (f.stalkMap z₁) (Y.presheaf.germ U.1 (f z₁) hfz₁U a) :=
      ConcreteCategory.congr_hom hcomp a
    rw [hgb]
    exact ha_stalk.of_flat
  have hunit_c : IsUnit (Z.presheaf.germ V z₁ hz₁V c) :=
    (Z.mem_basicOpen c z₁ hz₁V).mp hz₁c
  have hmul_stalk : Z.presheaf.germ V z₁ hz₁V c * Z.presheaf.germ V z₁ hz₁V b = 0 := by
    rw [← map_mul, hcb0, map_zero]
  have hgc0 : Z.presheaf.germ V z₁ hz₁V c = 0 := by
    apply hb_stalk
    dsimp only
    rw [smul_eq_mul, mul_comm, hmul_stalk, smul_zero]
  exact not_isUnit_zero (hgc0 ▸ hunit_c)

/-- Every `MarkedBlowupTower k M f` induces `IsBlowupTower k f`
(`\label{thm:mcb_fpb_principalization_bridge}`). -/
theorem MarkedBlowupTower.isBlowupTower {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X}
    {f : Z ⟶ X} (ht : MarkedBlowupTower k M f) : IsBlowupTower k f := by
  induction ht with
  | zero _ f _ => exact .zero f
  | succ C hstep h _ ih =>
    have := hstep.isModification_blowupToBase
    exact .succ C h ih

/-- Every `MarkedBlowupTower k M f` is a proper birational modification
(`\label{thm:mcb_fpb_principalization_bridge}`). -/
theorem MarkedBlowupTower.isModification {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X}
    {f : Z ⟶ X} (ht : MarkedBlowupTower k M f) : IsModification f :=
  ht.isBlowupTower.isModification

private lemma support_subset_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) :
    (J.support : Set X) ⊆ (I.support : Set X) := fun x hx ↦
  (I.one_le_orderAt_iff x).mp (((J.one_le_orderAt_iff x).mpr hx).trans
    (Scheme.IdealSheafData.orderAt_anti h x))

private lemma isIso_restrict_aux {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X} {f : Z ⟶ X}
    (ht : MarkedBlowupTower k M f) {I : X.IdealSheafData} (hM : M = ⟨I, 1⟩) {U : X.Opens}
    (hdisj : Disjoint (U : Set X) (I.support : Set X)) : IsIso (f ∣_ U) := by
  induction ht with
  | zero _ _ _ => infer_instance
  | @succ m Z₀ X₀ M₀ C hstep h hh ih =>
    subst hM
    have hIC : I ≤ C := by
      simpa using MarkedIdeal.isPermissibleCenter_iff.mp hstep.isPermissibleCenter
    have hisoC : IsIso (C.blowupToBase ∣_ U) :=
      C.isIso_blowupToBase_restrict_of_disjoint_support
        (Set.disjoint_of_subset_right (support_subset_of_le hIC) hdisj)
    have hdisj' : Disjoint ((C.blowupToBase ⁻¹ᵁ U : C.blowup.Opens) : Set C.blowup)
        ((C.controlledTransform I 1).support : Set C.blowup) := by
      refine Set.disjoint_of_subset_right
        (support_subset_of_le (C.totalTransform_le_controlledTransform I 1)) ?_
      rw [Scheme.IdealSheafData.totalTransform_def, Scheme.IdealSheafData.support_comap]
      exact Set.disjoint_left.mpr fun _ hyU hyI ↦ Set.disjoint_left.mp hdisj hyU hyI
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (ih rfl hdisj') hisoC

/-- At multiplicity `1`, `MarkedBlowupTower k ⟨I, 1⟩ f` is an isomorphism away from `I.support`
(`\label{thm:mcb_fpb_principalization_bridge}`). -/
theorem MarkedBlowupTower.isIso_morphismRestrict_of_disjoint {k : ℕ} {Z X : Scheme.{u}}
    {I : X.IdealSheafData} {f : Z ⟶ X} (ht : MarkedBlowupTower k ⟨I, 1⟩ f) {U : X.Opens}
    (hdisj : Disjoint (U : Set X) (I.support : Set X)) : IsIso (f ∣_ U) :=
  isIso_restrict_aux ht rfl hdisj

private lemma isEffectiveCartier_comap_aux {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X}
    {f : Z ⟶ X} (ht : MarkedBlowupTower k M f) (hred : IsReduced Z) {I : X.IdealSheafData}
    (hM : M = ⟨I, 1⟩) : (I.comap f).IsEffectiveCartier := by
  induction ht with
  | @zero Z₀ X₀ M₀ f _ hres =>
    subst hM
    have hsup_empty : ((I.comap f).support : Set Z₀) = ∅ := by
      simpa [MarkedIdeal.isResolved_iff, MarkedIdeal.comap_def] using hres
    have htop : I.comap f = ⊤ :=
      (Scheme.IdealSheafData.support_eq_bot_iff _).mp
        (SetLike.coe_injective (by simpa using hsup_empty))
    rw [htop]
    exact Scheme.IdealSheafData.isEffectiveCartier_top Z₀
  | @succ m Z₀ X₀ M₀ C hstep h hh ih =>
    subst hM
    have hIC : I ≤ C := by
      simpa using MarkedIdeal.isPermissibleCenter_iff.mp hstep.isPermissibleCenter
    have hfac : I.comap C.blowupToBase =
        C.exceptionalIdealSheaf * C.controlledTransform I 1 := by
      simpa [Scheme.IdealSheafData.totalTransform_def] using
        C.totalTransform_eq_mul_controlledTransform_of_le_pow (b := 1) (by simpa using hIC)
    have : IsModification h := hh.isModification
    have : IsBirational h := IsModification.toIsBirational (f := h)
    rw [Scheme.IdealSheafData.comap_comp, hfac, Scheme.IdealSheafData.comap_mul]
    exact TauCeti.isEffectiveCartier_mul
      (comap_isEffectiveCartier_of_isBirational h C.isEffectiveCartier_exceptionalIdealSheaf)
      (ih hred rfl)

/-- At multiplicity `1` with reduced top `Z`, `MarkedBlowupTower k ⟨I, 1⟩ f` makes `I.comap f`
effective Cartier (`\label{thm:mcb_fpb_principalization_bridge}`). -/
theorem MarkedBlowupTower.isEffectiveCartier_comap {k : ℕ} {Z X : Scheme.{u}} [hred : IsReduced Z]
    {I : X.IdealSheafData} {f : Z ⟶ X} (ht : MarkedBlowupTower k ⟨I, 1⟩ f) :
    (I.comap f).IsEffectiveCartier :=
  isEffectiveCartier_comap_aux ht hred rfl

/-- **Principalization bridge**: with regular `Z`, `MarkedBlowupTower k ⟨I, 1⟩ f` yields
`IsPrincipalization I f` (`\label{thm:mcb_fpb_principalization_bridge}`). -/
theorem MarkedBlowupTower.isPrincipalization {k : ℕ} {Z X : Scheme.{u}} [IsRegular Z]
    {I : X.IdealSheafData} {f : Z ⟶ X} (ht : MarkedBlowupTower k ⟨I, 1⟩ f) :
    IsPrincipalization I f := by
  have : IsReduced Z := Scheme.isReduced_of_regularLocus_eq_univ Z.regularLocus_eq_univ
  exact
    { toIsDesingularization := { toIsModification := ht.isModification, isRegular_source := ‹_› }
      isEffectiveCartier_comap := ht.isEffectiveCartier_comap
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun U hU ↦
        ht.isIso_morphismRestrict_of_disjoint
          (Set.disjoint_left.mpr fun _ hxU hxI ↦ (hU hxU).2 hxI) }

/-- With regular `Z`, `MarkedBlowupTower k ⟨⊤, 1⟩ f` yields `IsStrongResolution f`
(`\label{thm:mcb_fpb_principalization_bridge}`). -/
theorem MarkedBlowupTower.isStrongResolution_of_top {k : ℕ} {Z X : Scheme.{u}} [IsRegular Z]
    {f : Z ⟶ X} (ht : MarkedBlowupTower k ⟨⊤, 1⟩ f) : IsStrongResolution f :=
  have : IsPrincipalization ⊤ f := ht.isPrincipalization
  (isPrincipalization_top_iff f).mp inferInstance
end PrincipalizationBridge

/-! ### 3. Step-by-Step Base Change and Automorphism Equivariance of Towers -/
section BaseChangeAndEquivariance

/-- **Base-change stability of modifications along universally open morphisms**
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem isModification_of_isPullback_of_universallyOpen {Z' Z Y X : Scheme.{u}} {f' : Z' ⟶ Y}
    {g' : Z' ⟶ Z} {g : Y ⟶ X} {f : Z ⟶ X} (hpb : IsPullback f' g' g f) [IsModification f]
    [UniversallyOpen g] : IsModification f' := by
  have : IsProper f' := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : UniversallyOpen g' := MorphismProperty.of_isPullback hpb inferInstance
  have : IsBirational f := IsModification.toIsBirational (f := f)
  let W : X.Opens := f.maxIsoOpen
  have hdW : Dense (W : Set X) := IsBirational.dense_maxIsoOpen f
  have hdfW : Dense (f ⁻¹ᵁ W : Set Z) := IsBirational.dense_preimage_maxIsoOpen f
  have : IsIso (f ∣_ W) := f.isIso_morphismRestrict_maxIsoOpen
  let W' : Y.Opens := g ⁻¹ᵁ W
  have hdW' : Dense (W' : Set Y) := hdW.preimage g.isOpenMap
  have hdf'W' : Dense (f' ⁻¹ᵁ W' : Set Z') := by
    have hpre_eq : f' ⁻¹ᵁ W' = g' ⁻¹ᵁ (f ⁻¹ᵁ W) := by
      dsimp [W']
      rw [← Scheme.Hom.comp_preimage, hpb.w, Scheme.Hom.comp_preimage]
    rw [hpre_eq]
    exact hdfW.preimage g'.isOpenMap
  have hpb₁ : IsPullback (f' ∣_ W') ((f' ⁻¹ᵁ W').ι ≫ g') ((g ∣_ W) ≫ W.ι) f := by
    have hp := (isPullback_morphismRestrict f' W').paste_vert hpb
    dsimp only [W'] at hp
    rwa [← morphismRestrict_ι g W] at hp
  have hpb₂ : IsPullback (pullback.fst (g ∣_ W) (f ∣_ W))
      (pullback.snd (g ∣_ W) (f ∣_ W) ≫ (f ⁻¹ᵁ W).ι) ((g ∣_ W) ≫ W.ι) f :=
    (IsPullback.of_hasPullback (g ∣_ W) (f ∣_ W)).paste_vert (isPullback_morphismRestrict f W)
  have hisoW' : IsIso (f' ∣_ W') := by
    have hfac : (hpb₁.isoPullback ≪≫ hpb₂.isoPullback.symm).hom ≫
        pullback.fst (g ∣_ W) (f ∣_ W) = f' ∣_ W' := by simp
    rw [← hfac]
    infer_instance
  have : IsBirational f' := ⟨⟨W', hdW', hdf'W', hisoW'⟩⟩
  exact IsBirational.isModification f'

/-- Permissible modification blowup steps pull back along flat universally open morphisms
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem MarkedBlowupStep.comap_of_flat {Y X : Scheme.{u}} {M : MarkedIdeal X}
    {C : X.IdealSheafData} (hstep : MarkedBlowupStep M C) (g : Y ⟶ X) [Flat g]
    [UniversallyOpen g] : MarkedBlowupStep (M.comap g) (C.comap g) := by
  have := hstep.isModification_blowupToBase
  exact
    { isPermissibleCenter := isPermissibleCenter_comap hstep.isPermissibleCenter g
      isModification_blowupToBase :=
        isModification_of_isPullback_of_universallyOpen (C.isPullback_blowupMap_of_flat g) }

/-- **Étale base change of permissible marked blowup towers**
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem MarkedBlowupTower.pullback_of_etale {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X}
    {f : Z ⟶ X} (ht : MarkedBlowupTower k M f) {Y : Scheme.{u}} (g : Y ⟶ X) [Etale g] :
    ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ Y) (g' : Z' ⟶ Z),
      Etale g' ∧ IsPullback f' g' g f ∧ MarkedBlowupTower k (M.comap g) f' := by
  induction ht generalizing Y with
  | @zero Z₀ X₀ M₀ f₀ _ hres =>
    have hpb : IsPullback (pullback.fst g f₀) (pullback.snd g f₀) g f₀ :=
      IsPullback.of_hasPullback g f₀
    have hres' : ((M₀.comap g).comap (pullback.fst g f₀)).IsResolved := by
      rw [← MarkedIdeal.comap_comp, hpb.w, MarkedIdeal.comap_comp]
      exact isResolved_comap_of_etale hres (pullback.snd g f₀)
    exact ⟨pullback g f₀, pullback.fst g f₀, pullback.snd g f₀, inferInstance, hpb,
      .zero (M₀.comap g) _ hres'⟩
  | succ C hstep h hh ih =>
    have : Smooth g := inferInstance
    have : Flat g := inferInstance
    have : UniversallyOpen g := inferInstance
    have hstep' : MarkedBlowupStep (_) (C.comap g) := hstep.comap_of_flat g
    have hpbC : IsPullback (C.comap g).blowupToBase (C.blowupMap g) g C.blowupToBase :=
      C.isPullback_blowupMap_of_flat g
    obtain ⟨Z', h', g', het', hpbH, hh'⟩ := ih (C.blowupMap g)
    rw [comap_markedTransform_blowupMap_of_flat] at hh'
    exact ⟨Z', h' ≫ (C.comap g).blowupToBase, g', het', hpbH.paste_horiz hpbC,
      .succ (C.comap g) hstep' h' hh'⟩

private lemma pullback_one_of_flat_aux {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X}
    {f : Z ⟶ X} (ht : MarkedBlowupTower k M f) {I : X.IdealSheafData} (hM : M = ⟨I, 1⟩)
    {Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [UniversallyOpen g] :
    ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ Y) (g' : Z' ⟶ Z),
      Flat g' ∧ UniversallyOpen g' ∧ IsPullback f' g' g f ∧
        MarkedBlowupTower k ⟨I.comap g, 1⟩ f' := by
  induction ht generalizing Y with
  | @zero Z₀ X₀ M₀ f₀ _ hres =>
    subst hM
    have hpb : IsPullback (pullback.fst g f₀) (pullback.snd g f₀) g f₀ :=
      IsPullback.of_hasPullback g f₀
    have hsup_empty : ((I.comap f₀).support : Set Z₀) = ∅ := by
      simpa [MarkedIdeal.isResolved_iff, MarkedIdeal.comap_def] using hres
    have htop : I.comap f₀ = ⊤ :=
      (Scheme.IdealSheafData.support_eq_bot_iff _).mp
        (SetLike.coe_injective (by simpa using hsup_empty))
    have hres' : ((⟨I.comap g, 1⟩ : MarkedIdeal Y).comap (pullback.fst g f₀)).IsResolved := by
      have heq : (I.comap g).comap (pullback.fst g f₀) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, hpb.w, Scheme.IdealSheafData.comap_comp, htop,
          Scheme.IdealSheafData.comap_top]
      simp [MarkedIdeal.comap_def, heq]
    exact ⟨pullback g f₀, pullback.fst g f₀, pullback.snd g f₀, inferInstance, inferInstance, hpb,
      .zero ⟨I.comap g, 1⟩ _ hres'⟩
  | succ C hstep h hh ih =>
    subst hM
    have hstep' : MarkedBlowupStep ⟨I.comap g, 1⟩ (C.comap g) := hstep.comap_of_flat g
    have hpbC : IsPullback (C.comap g).blowupToBase (C.blowupMap g) g C.blowupToBase :=
      C.isPullback_blowupMap_of_flat g
    obtain ⟨Z', h', g', hfl', huo', hpbH, hh'⟩ := ih rfl (C.blowupMap g)
    rw [comap_controlledTransform_blowupMap_of_flat] at hh'
    exact ⟨Z', h' ≫ (C.comap g).blowupToBase, g', hfl', huo', hpbH.paste_horiz hpbC,
      .succ (C.comap g) hstep' h' hh'⟩

/-- **Flat universally open base change of multiplicity-`1` marked blowup towers**
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem MarkedBlowupTower.pullback_one_of_flat {k : ℕ} {Z Y X : Scheme.{u}}
    {I : X.IdealSheafData} {f : Z ⟶ X} (ht : MarkedBlowupTower k ⟨I, 1⟩ f) (g : Y ⟶ X)
    [Flat g] [UniversallyOpen g] :
    ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ Y) (g' : Z' ⟶ Z),
      Flat g' ∧ UniversallyOpen g' ∧ IsPullback f' g' g f ∧
        MarkedBlowupTower k ⟨I.comap g, 1⟩ f' :=
  pullback_one_of_flat_aux ht rfl g

/-- Uniqueness of `(blowupMapIso C α).hom` over `α.hom`
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem eq_blowupMapIso_hom {Y X : Scheme.{u}} (C : X.IdealSheafData) (α : Y ≅ X)
    {φ : (C.comap α.hom).blowup ⟶ C.blowup}
    (hφ : φ ≫ C.blowupToBase = (C.comap α.hom).blowupToBase ≫ α.hom) :
    φ = (blowupMapIso C α).hom :=
  C.eq_blowupMap α.hom hφ

/-- `blowupMapIso C α` intertwines `M.markedTransform C` with
`(M.comap α.hom).markedTransform (C.comap α.hom)`
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem comap_markedTransform_blowupMapIso {Y X : Scheme.{u}} (M : MarkedIdeal X)
    (C : X.IdealSheafData) (α : Y ≅ X) :
    (M.markedTransform C).comap (blowupMapIso C α).hom =
      (M.comap α.hom).markedTransform (C.comap α.hom) :=
  comap_markedTransform_blowupMap_of_flat M C α.hom

/-- Comparison between `blowupAut C α hα` and `C.blowupMap α.asIso.hom`
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem blowupAut_hom_eq_blowupCongr_comp_blowupMap {X : Scheme.{u}} (C : X.IdealSheafData)
    (α : Aut X) (hα : C.comap α.asIso.hom = C) :
    (blowupAut C α hα).asIso.hom = (blowupCongr hα.symm).hom ≫ C.blowupMap α.asIso.hom := by
  symm
  refine eq_blowupAut_hom hα ?_
  rw [Category.assoc, C.blowupMap_blowupToBase, blowupCongr_hom_blowupToBase_assoc]

/-- **Automorphism equivariance of marked transforms**
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem comap_markedTransform_blowupAut {X : Scheme.{u}} {M : MarkedIdeal X}
    {C : X.IdealSheafData} {α : Aut X} (hα : C.comap α.asIso.hom = C)
    (hM : M.comap α.asIso.hom = M) :
    (M.markedTransform C).comap (blowupAut C α hα).asIso.hom = M.markedTransform C := by
  have hcongr {C₁ C₂ : X.IdealSheafData} (hC : C₁ = C₂) (N : MarkedIdeal X) :
      (N.markedTransform C₂).comap (blowupCongr hC).hom = N.markedTransform C₁ := by
    subst hC
    rw [blowupCongr_refl, Iso.refl_hom, MarkedIdeal.comap_id]
  rw [blowupAut_hom_eq_blowupCongr_comp_blowupMap C α hα, MarkedIdeal.comap_comp,
    comap_markedTransform_blowupMap_of_flat, hM, hcongr hα.symm M]

/-- Group-action equivariance of `M.markedTransform C` under `liftBlowupAction C σ hσ`
(`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem comap_markedTransform_liftBlowupAction {G : Type*} [Group G] {X : Scheme.{u}}
    {M : MarkedIdeal X} {C : X.IdealSheafData} (σ : G →* Aut X)
    (hσ : ∀ γ : G, C.comap (σ γ).asIso.hom = C) (hM : ∀ γ : G, M.comap (σ γ).asIso.hom = M)
    (γ : G) :
    (M.markedTransform C).comap (liftBlowupAction C σ hσ γ).asIso.hom = M.markedTransform C :=
  comap_markedTransform_blowupAut (hσ γ) (hM γ)
end BaseChangeAndEquivariance

/-! ### 4. Concrete Arithmetic and Equivariant `𝔸²_ℚ` Tower Witnesses -/
section Witnesses

private lemma specIntPrincipal_pow_two_two :
    Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2 ^ 2 =
      Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4 := by
  have hmap (n : ℤ) : Scheme.IdealSheafData.specIntPrincipalIdealSheaf n =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(n : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
    have hn : (Scheme.ΓSpecIso (.of ℤ)).inv.hom (n : CommRingCat.of ℤ) =
        (n : Γ(Spec (.of ℤ), ⊤)) := map_intCast (Scheme.ΓSpecIso (.of ℤ)).inv.hom n
    rw [Scheme.IdealSheafData.specIntPrincipalIdealSheaf_def, Ideal.map_span,
      Set.image_singleton, hn]
  rw [hmap 2, hmap 4, ← Scheme.IdealSheafData.ofIdealTop_pow, ← Ideal.map_pow,
    Ideal.span_singleton_pow]
  norm_num

/-- Arithmetic witness 1 for `MarkedBlowupStep` on `Spec (.of ℤ)`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem markedBlowupStep_specInt_four_two :
    MarkedBlowupStep ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4, 2⟩
      (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2) := by
  let C := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
  have hC : C.IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_specIntPrincipalIdealSheaf (by decide)
  have : IsIso C.blowupToBase := C.isIso_blowupToBase_iff.mpr hC
  exact
    { isPermissibleCenter := by
        rw [MarkedIdeal.isPermissibleCenter_iff, specIntPrincipal_pow_two_two]
      isModification_blowupToBase := inferInstance }

/-- Arithmetic witness 1 for `MarkedBlowupTower` on `Spec (.of ℤ)`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem markedBlowupTower_specInt_four_two :
    let M : MarkedIdeal (Spec (.of ℤ)) := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4, 2⟩
    let C := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
    ¬ M.IsResolved ∧ MarkedBlowupTower 1 M C.blowupToBase := by
  intro M C
  refine ⟨fun hres ↦ Set.eq_empty_iff_forall_notMem.mp (MarkedIdeal.isResolved_iff.mp hres)
    specIntPrimeTwo MarkedIdeal.mem_singularLocus_specInt_four_two, ?_⟩
  have htr : M.markedTransform C = ⟨⊤, 2⟩ := by
    refine MarkedIdeal.ext ?_ rfl
    change C.controlledTransform (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4) 2 = ⊤
    rw [← specIntPrincipal_pow_two_two, C.controlledTransform_pow_self 2]
  have h0 : MarkedBlowupTower 0 (M.markedTransform C) (𝟙 C.blowup) :=
    .zero _ (𝟙 C.blowup) (by
      rw [MarkedIdeal.comap_id, htr]
      exact MarkedIdeal.isResolved_top_of_one_le (by decide))
  simpa only [Category.id_comp] using
    MarkedBlowupTower.succ C markedBlowupStep_specInt_four_two (𝟙 C.blowup) h0

/-- Negative witness for `MarkedBlowupStep`: `C = (2)` is not permissible for `((2), 2)` on
`Spec (.of ℤ)` (`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem not_markedBlowupStep_specInt_two_two :
    ¬ MarkedBlowupStep ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2, 2⟩
        (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2) := by
  intro hstep
  have hle : Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2 ≤
      Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4 := by
    simpa [MarkedIdeal.isPermissibleCenter_iff, specIntPrincipal_pow_two_two] using
      hstep.isPermissibleCenter
  have hord := Scheme.IdealSheafData.orderAt_anti hle specIntPrimeTwo
  have h2 : ((2 : ℕ) : ℕ∞) ≤
      (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2).orderAt specIntPrimeTwo :=
    (MarkedIdeal.mem_singularLocus_iff.mp MarkedIdeal.mem_singularLocus_specInt_four_two).trans hord
  let p : PrimeSpectrum ℤ := specIntPrimeTwo
  have hmap2 : Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2 =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
    have hn : (Scheme.ΓSpecIso (.of ℤ)).inv.hom (2 : CommRingCat.of ℤ) =
        (2 : Γ(Spec (.of ℤ), ⊤)) := map_intCast (Scheme.ΓSpecIso (.of ℤ)).inv.hom 2
    rw [Scheme.IdealSheafData.specIntPrincipalIdealSheaf_def, Ideal.map_span,
      Set.image_singleton, hn, Int.cast_ofNat]
  have hord1 :
      (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2).orderAt specIntPrimeTwo ≤ 1 := by
    rw [hmap2, Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv (R := .of ℤ)
      (Ideal.span {(2 : ℤ)}) p]
    by_contra hgt
    have hge2 : ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {(2 : ℤ)}).orderAt p :=
      ENat.natCast_add_one_le_iff.mpr (not_le.mp hgt)
    rw [Ideal.natCast_le_orderAt_iff, Ideal.map_le_iff_le_comap] at hge2
    have hmem := hge2 (Ideal.mem_span_singleton_self (2 : ℤ))
    rw [Ideal.mem_comap, Localization.AtPrime.map_eq_maximalIdeal.symm, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl] at hmem
    obtain ⟨m, hm, hm2⟩ := hmem
    have hm2' : m * 2 ∈ Ideal.span {(2 : ℤ)} ^ 2 := hm2
    rw [Ideal.span_singleton_pow] at hm2'
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm2'
    exact hm (Ideal.mem_span_singleton.mpr ⟨k, by omega⟩)
  exact absurd (h2.trans hord1) (by decide)

/-- Geometric witness 2 for `MarkedBlowupStep` on `𝔸²_ℚ`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem markedBlowupStep_affinePlaneOrigin :
    MarkedBlowupStep ⟨affinePlaneOriginIdealSheaf, 1⟩ affinePlaneOriginIdealSheaf :=
  { isPermissibleCenter := by simp [MarkedIdeal.isPermissibleCenter_iff]
    isModification_blowupToBase := isModification_blowupToBase_affinePlaneOriginIdealSheaf }

/-- Geometric witness 2 for `MarkedBlowupTower` on `𝔸²_ℚ`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem markedBlowupTower_affinePlaneOrigin :
    MarkedBlowupTower 1 ⟨affinePlaneOriginIdealSheaf, 1⟩
      affinePlaneOriginIdealSheaf.blowupToBase ∧
      ¬ IsIso affinePlaneOriginIdealSheaf.blowupToBase := by
  refine ⟨?_, not_isIso_blowupToBase_affinePlaneOriginIdealSheaf⟩
  have h0 : MarkedBlowupTower 0
      ((⟨affinePlaneOriginIdealSheaf, 1⟩ : MarkedIdeal _).markedTransform
        affinePlaneOriginIdealSheaf)
      (𝟙 affinePlaneOriginIdealSheaf.blowup) :=
    .zero _ (𝟙 _) (by
      rw [MarkedIdeal.comap_id]
      exact MarkedIdeal.isResolved_markedTransform_one_self affinePlaneOriginIdealSheaf)
  simpa only [Category.id_comp] using
    MarkedBlowupTower.succ affinePlaneOriginIdealSheaf markedBlowupStep_affinePlaneOrigin (𝟙 _) h0

/-- Negative `0`-step witness for `MarkedBlowupTower` on `𝔸²_ℚ`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem not_markedBlowupTower_zero_affinePlaneOrigin :
    ¬ MarkedBlowupTower 0 ⟨affinePlaneOriginIdealSheaf, 1⟩
        (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ)))) := by
  intro ht
  have hcart : (affinePlaneOriginIdealSheaf.comap (𝟙 _)).IsEffectiveCartier :=
    ht.isEffectiveCartier_comap
  rw [Scheme.IdealSheafData.comap_id] at hcart
  exact not_isIso_blowupToBase_affinePlaneOriginIdealSheaf
    (affinePlaneOriginIdealSheaf.isIso_blowupToBase_iff.mpr hcart)

/-- Coordinate-permutation group action `S_2 →* Aut(𝔸²_ℚ)`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
noncomputable def affinePlanePermAction :
    Equiv.Perm (Fin 2) →* Aut (Spec (.of (MvPolynomial (Fin 2) ℚ))) where
  toFun σ := Aut.of
    { hom := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℚ) (⇑σ⁻¹)).toRingHom)
      inv := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℚ) (⇑σ)).toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        apply CommRingCat.hom_ext
        exact RingHom.ext fun p ↦ by simp [MvPolynomial.rename_rename]
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        apply CommRingCat.hom_ext
        exact RingHom.ext fun p ↦ by simp [MvPolynomial.rename_rename] }
  map_one' := by
    ext1
    ext1
    change Spec.map _ = 𝟙 _
    rw [← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun p ↦ by simp
  map_mul' σ τ := by
    ext1
    ext1
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun p ↦ by simp [MvPolynomial.rename_rename, mul_inv_rev, Equiv.Perm.coe_mul]

/-- The coordinate-swap involution `τ ∈ Aut(𝔸²_ℚ)` (`X_0 ↔ X_1`,
`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
noncomputable def affinePlaneSwapAut : Aut (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
  affinePlanePermAction (Equiv.swap 0 1)

/-- `affinePlanePermAction` maps `Equiv.swap 0 1` to an involution
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem affinePlanePermAction_swap_mul_self :
    affinePlaneSwapAut * affinePlaneSwapAut = 1 := by
  dsimp [affinePlaneSwapAut]
  rw [← map_mul, Equiv.swap_mul_self, map_one]

/-- Every `σ ∈ S_2` preserves `affinePlaneOriginIdealSheaf`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem comap_affinePlaneOriginIdealSheaf_perm (σ : Equiv.Perm (Fin 2)) :
    affinePlaneOriginIdealSheaf.comap (affinePlanePermAction σ).asIso.hom =
      affinePlaneOriginIdealSheaf := by
  rw [affinePlaneOriginIdealSheaf_def]
  change (Scheme.IdealSheafData.ofIdealTop _).comap
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℚ) (⇑σ⁻¹)).toRingHom)) = _
  rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  congr 2
  rw [Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨p, hp, rfl⟩
    have hmem (j : Fin 2) : MvPolynomial.X (R := ℚ) j ∈
        (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
      fin_cases j
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases Set.mem_insert_iff.mp hp with rfl | hp1
    · simpa using hmem (σ⁻¹ 0)
    · rw [Set.mem_singleton_iff.mp hp1]
      simpa using hmem (σ⁻¹ 1)
  · intro p hp
    have hmem (i : Fin 2) : MvPolynomial.X (R := ℚ) i ∈
        (MvPolynomial.rename (R := ℚ) (⇑σ⁻¹)).toRingHom ''
          ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
      refine ⟨MvPolynomial.X (σ i), ?_, by simp⟩
      generalize σ i = j
      fin_cases j
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases Set.mem_insert_iff.mp hp with rfl | hp1
    · exact Ideal.subset_span (hmem 0)
    · rw [Set.mem_singleton_iff.mp hp1]
      exact Ideal.subset_span (hmem 1)

/-- Lifted `S_2` action on `affinePlaneOriginIdealSheaf.blowup`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
noncomputable def affinePlaneBlowupPermAction :
    Equiv.Perm (Fin 2) →* Aut affinePlaneOriginIdealSheaf.blowup :=
  liftBlowupAction affinePlaneOriginIdealSheaf affinePlanePermAction
    comap_affinePlaneOriginIdealSheaf_perm

/-- Witness 1 for `blowupAut` on `Spec (.of ℤ)`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem blowupAut_witness_specInt :
    let C := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
    Nontrivial C.blowup ∧ blowupAut C 1 (Scheme.IdealSheafData.comap_id C) = 1 :=
  ⟨Scheme.IdealSheafData.strict_chain_transforms_specInt_twelve_two.1, blowupAut_one _ _⟩

/-- Witness 2 for `blowupAut`: the lifted swap automorphism on `Bl_{(X_0, X_1)}(𝔸²_ℚ)` is `≠ 1`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem blowupAut_affinePlaneSwap_ne_one :
    blowupAut affinePlaneOriginIdealSheaf affinePlaneSwapAut
      (comap_affinePlaneOriginIdealSheaf_perm (Equiv.swap 0 1)) ≠ 1 := by
  intro heq
  let φ12 : MvPolynomial (Fin 2) ℚ →+* ℚ := (MvPolynomial.aeval ![(1 : ℚ), 2]).toRingHom
  let pt12 : Spec (.of ℚ) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    Spec.map (CommRingCat.ofHom φ12)
  have htop : affinePlaneOriginIdealSheaf.comap pt12 = ⊤ := by
    rw [affinePlaneOriginIdealSheaf_def]
    dsimp only [pt12]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom]
    have hspan_top :
        (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)).map
          φ12 = ⊤ := by
      rw [eq_top_iff]
      intro q _
      have h1 : φ12 (MvPolynomial.X 0) ∈
          (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal _).map φ12 :=
        Ideal.mem_map_of_mem φ12 (Ideal.subset_span (Set.mem_insert (MvPolynomial.X 0) _))
      have h1' : (1 : ℚ) ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal _).map φ12 := by
        simpa [φ12] using h1
      simpa using Ideal.mul_mem_left _ q h1'
    rw [hspan_top, Ideal.map_top, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_top]
  have hCart : (affinePlaneOriginIdealSheaf.comap pt12).IsEffectiveCartier := by
    rw [htop]
    exact Scheme.IdealSheafData.isEffectiveCartier_top _
  let z12 := affinePlaneOriginIdealSheaf.blowupLift pt12 hCart
  let hswap := comap_affinePlaneOriginIdealSheaf_perm (Equiv.swap 0 1)
  have hhom : (blowupAut affinePlaneOriginIdealSheaf
      (affinePlanePermAction (Equiv.swap 0 1)) hswap).asIso.hom =
      𝟙 affinePlaneOriginIdealSheaf.blowup :=
    congrArg (fun a : Aut affinePlaneOriginIdealSheaf.blowup ↦ a.asIso.hom) heq
  have hbase : pt12 ≫ (affinePlanePermAction (Equiv.swap 0 1)).asIso.hom = pt12 := by
    calc
      pt12 ≫ (affinePlanePermAction (Equiv.swap 0 1)).asIso.hom
          = z12 ≫ affinePlaneOriginIdealSheaf.blowupToBase ≫
              (affinePlanePermAction (Equiv.swap 0 1)).asIso.hom := by
            rw [Scheme.IdealSheafData.blowupLift_blowupToBase_assoc]
      _ = z12 ≫ (blowupAut affinePlaneOriginIdealSheaf
            (affinePlanePermAction (Equiv.swap 0 1)) hswap).asIso.hom ≫
            affinePlaneOriginIdealSheaf.blowupToBase := by
            rw [blowupAut_hom_blowupToBase]
      _ = pt12 := by
            rw [hhom, Category.id_comp, Scheme.IdealSheafData.blowupLift_blowupToBase]
  have hspec : Spec.map (CommRingCat.ofHom
      (φ12.comp (MvPolynomial.rename (R := ℚ) (⇑(Equiv.swap (0 : Fin 2) 1)⁻¹)).toRingHom)) =
      Spec.map (CommRingCat.ofHom φ12) := by
    simpa [pt12, affinePlanePermAction, ← Spec.map_comp] using hbase
  have hring := congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hval := congrArg (fun φ : MvPolynomial (Fin 2) ℚ →+* ℚ ↦ φ (MvPolynomial.X 0)) hring
  simp [φ12, Equiv.swap_inv] at hval

/-- Witness 2b for `blowupAut`: order-`2` relation and marked-transform invariance on `𝔸²_ℚ`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem blowupAut_affinePlaneSwap_mul_self :
    let τ := blowupAut affinePlaneOriginIdealSheaf affinePlaneSwapAut
      (comap_affinePlaneOriginIdealSheaf_perm (Equiv.swap 0 1))
    let M : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) := ⟨affinePlaneOriginIdealSheaf, 1⟩
    τ * τ = 1 ∧
      (M.markedTransform affinePlaneOriginIdealSheaf).comap τ.asIso.hom =
        M.markedTransform affinePlaneOriginIdealSheaf := by
  intro τ M
  refine ⟨?_, comap_markedTransform_blowupAut _ ?_⟩
  · dsimp only [τ, affinePlaneSwapAut]
    rw [← liftBlowupAction_apply affinePlaneOriginIdealSheaf affinePlanePermAction
      comap_affinePlaneOriginIdealSheaf_perm (Equiv.swap 0 1),
      ← map_mul, Equiv.swap_mul_self, map_one]
  · exact MarkedIdeal.ext (comap_affinePlaneOriginIdealSheaf_perm (Equiv.swap 0 1)) rfl

/-- Witness 1 for `liftBlowupAction` on `Spec (.of ℤ)`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem liftBlowupAction_witness_specInt :
    let C := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
    liftBlowupAction C (1 : Multiplicative (ZMod 2) →* Aut (Spec (.of ℤ)))
      (fun _ ↦ Scheme.IdealSheafData.comap_id C) 1 = 1 :=
  map_one _

/-- Witness 2 for `liftBlowupAction`: nontrivial `S_2` action on `Bl_{(X_0, X_1)}(𝔸²_ℚ)`
(`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem liftBlowupAction_witness_affinePlane :
    affinePlaneBlowupPermAction (Equiv.swap 0 1) ≠ 1 ∧
      affinePlaneBlowupPermAction (Equiv.swap 0 1) *
        affinePlaneBlowupPermAction (Equiv.swap 0 1) = 1 := by
  refine ⟨?_, by rw [← map_mul, Equiv.swap_mul_self, map_one]⟩
  have hne := blowupAut_affinePlaneSwap_ne_one
  dsimp only [affinePlaneSwapAut] at hne
  rw [affinePlaneBlowupPermAction, liftBlowupAction_apply]
  exact hne

/-- Every `σ ∈ S_2` fixes the marked transform of `(affinePlaneOriginIdealSheaf, 1)` under
`affinePlaneBlowupPermAction` (`\label{rem:mcb_fpb_tower_and_equivariance_witnesses}`). -/
theorem comap_markedTransform_affinePlaneBlowupPermAction (σ : Equiv.Perm (Fin 2)) :
    let M : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) := ⟨affinePlaneOriginIdealSheaf, 1⟩
    (M.markedTransform affinePlaneOriginIdealSheaf).comap
      (affinePlaneBlowupPermAction σ).asIso.hom =
      M.markedTransform affinePlaneOriginIdealSheaf := by
  intro M
  rw [affinePlaneBlowupPermAction]
  exact comap_markedTransform_liftBlowupAction (M := M) (C := affinePlaneOriginIdealSheaf)
    affinePlanePermAction comap_affinePlaneOriginIdealSheaf_perm
    (fun γ ↦ MarkedIdeal.ext (comap_affinePlaneOriginIdealSheaf_perm γ) rfl) σ
end Witnesses

end AlgebraicGeometry.MaximalContactBlowup.FlatBlowupPullback
