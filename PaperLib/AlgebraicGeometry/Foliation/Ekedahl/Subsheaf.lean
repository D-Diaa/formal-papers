module

public import PaperLib.AlgebraicGeometry.Foliation.Ekedahl.TangentSheaf
public import PaperLib.AlgebraicGeometry.Morphisms.FrobeniusCover
public import PaperLib.AlgebraicGeometry.Morphisms.Separable

import PaperLib.AlgebraicGeometry.Differential.JacobiZariski
import Mathlib.RingTheory.Etale.Field

/-!
# Tangent Subsheaves, Foliations, Morphism Annihilators, and Height-One Pure Inseparability

For a morphism of schemes `f : X ⟶ S`, this module develops the subsheaf theory of the relative
tangent sheaf `𝒯_{X/S}` (`Scheme.Hom.TangentDerivation`) needed for Ekedahl's correspondence:

1. **Tangent subsheaves and complete lattice (`Scheme.Hom.TangentSubsheaf`)**:
   - Subsheaves of `Γ(X, U)`-submodules of `(U.ι ≫ f).TangentDerivation` closed under open
     restriction `Derivation.restrictLE` and the Zariski sheaf gluing axiom (`mem_of_sSup_eq`),
     equipped with a full `CompleteLattice` (`≤`, `⊥`, `⊤`, `⊓`, `sInf`, `sSup`, `⊔`).
2. **Quasi-coherence, saturation, Lie involutivity, `p`-closedness, and foliations**:
   - `IsQuasicoherent`, `IsSaturated`, `IsInvolutive`, `IsPClosed`, and `IsFoliation`, together
     with lattice closure lemmas and domain characterizations on integral schemes.
3. **Generic fiber correspondence and rank**:
   - `genericFiber`, `ofGenericSubspace`, `saturatedOrderIsoGenericFiber`, and `rank` for integral
     schemes locally of finite type over `Spec (.of k)`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.instCompleteLattice`: tangent subsheaves and their
  complete lattice structure.
* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.IsQuasicoherent`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.IsSaturated`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.IsInvolutive`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.IsPClosed`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.IsFoliation`: structural predicates on tangent
  subsheaves.
* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.genericFiber`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.ofGenericSubspace`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.saturatedOrderIsoGenericFiber`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.rank`: generic fiber correspondence and rank.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

namespace Derivation

section Auxiliary

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- The `p`-fold iterate of the zero tangent derivation is `0`. -/
@[simp, grind =]
theorem zero_powChar (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    (0 : f.TangentDerivation).powChar p hX = 0 := by
  refine ext (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) fun {W} a ↦ ?_
  rw [← unitD_def, ← unitD_def, powChar_unitD, ← Nat.sub_add_cancel hp.1.pos,
    Function.iterate_succ_apply, zero_unitD]
  have h0 : (0 : f.TangentDerivation).unitD (W := W) 0 = 0 := zero_unitD 0
  exact Function.iterate_fixed h0 (p - 1)

/-- On an integral scheme `X`, local tangent derivations `(U.ι ≫ f).TangentDerivation` form a
torsion-free `Γ(X, U)`-module. -/
instance instModuleIsTorsionFreeOfIsIntegral [IsIntegral X] (U : X.Opens) :
    Module.IsTorsionFree Γ(X, U) (U.ι ≫ f).TangentDerivation := by
  by_cases hU : Nonempty U
  · refine ⟨fun {r} hr ν₁ ν₂ h ↦ ext_evalOpen fun {W} hW a ↦ ?_⟩
    by_cases hW_ne : Nonempty W
    · have hr0 : r ≠ 0 :=
        mem_nonZeroDivisors_iff_ne_zero.mp (isRegular_iff_mem_nonZeroDivisors.mp hr)
      have hrW : X.presheaf.map (homOfLE hW).op r ≠ 0 := by
        intro h0
        have hg := congrArg (X.germToFunctionField W) h0
        rw [map_zero] at hg
        have hres : X.germToFunctionField W (X.presheaf.map (homOfLE hW).op r) =
            X.germToFunctionField U r :=
          X.presheaf.germ_res_apply (homOfLE hW) (genericPoint X) _ r
        rw [hres] at hg
        exact hr0 (X.germToFunctionField_injective U (hg.trans (map_zero _).symm))
      have hmul : X.presheaf.map (homOfLE hW).op r * ν₁.evalOpen hW a =
          X.presheaf.map (homOfLE hW).op r * ν₂.evalOpen hW a := by
        have h' := congrArg (fun ξ : (U.ι ≫ f).TangentDerivation ↦ ξ.evalOpen hW a) h
        rw [smul_evalOpen, smul_evalOpen] at h'
        exact h'
      exact mul_left_cancel₀ hrW hmul
    · obtain rfl : W = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hW_ne ⟨⟨x, hx⟩⟩)
      exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx
  · obtain rfl : U = ⊥ :=
      Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hU ⟨⟨x, hx⟩⟩)
    have _ : Subsingleton ((⊥ : X.Opens).ι ≫ f).TangentDerivation := subsingleton_of_eq_bot rfl
    exact ⟨fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩

end Auxiliary

end Derivation

/-! ### 1. Tangent subsheaves and their complete lattice -/

/-- A subsheaf of `𝒪_X`-submodules of the relative tangent sheaf `𝒯_{X/S}` along `f : X ⟶ S`,
specified on each open `U : X.Opens` by a `Γ(X, U)`-submodule of `(U.ι ≫ f).TangentDerivation`
compatible with open restriction `Derivation.restrictLE` and the Zariski sheaf gluing axiom. -/
@[ext]
structure TangentSubsheaf {X S : Scheme.{u}} (f : X ⟶ S) where
  /-- Local `Γ(X, U)`-submodule of tangent derivations on each open `U : X.Opens`. -/
  sections : ∀ U : X.Opens, Submodule Γ(X, U) (U.ι ≫ f).TangentDerivation
  /-- Compatibility with open restriction `Derivation.restrictLE`. -/
  restrictLE_mem' : ∀ {U V : X.Opens} (hVU : V ≤ U) {ν : (U.ι ≫ f).TangentDerivation},
    ν ∈ sections U → Derivation.restrictLE hVU ν ∈ sections V
  /-- Zariski sheaf locality for membership in `sections U`. -/
  mem_of_sSup_eq' : ∀ {U : X.Opens} {T : Set X.Opens} (_hTU : ∀ V ∈ T, V ≤ U),
    sSup T = U → ∀ {ν : (U.ι ≫ f).TangentDerivation},
      (∀ (V : X.Opens) (_ : V ∈ T) (hVU : V ≤ U), Derivation.restrictLE hVU ν ∈ sections V) →
      ν ∈ sections U

namespace TangentSubsheaf

section Lattice

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Open restriction `Derivation.restrictLE` preserves membership in a tangent subsheaf. -/
theorem restrictLE_mem (ℱ : f.TangentSubsheaf) {U V : X.Opens} (hVU : V ≤ U)
    {ν : (U.ι ≫ f).TangentDerivation} (hν : ν ∈ ℱ.sections U) :
    Derivation.restrictLE hVU ν ∈ ℱ.sections V :=
  ℱ.restrictLE_mem' hVU hν

/-- Zariski sheaf gluing for membership in `ℱ.sections U` over a set of opens covering `U`. -/
theorem mem_of_sSup_eq (ℱ : f.TangentSubsheaf) {U : X.Opens} {T : Set X.Opens}
    (hTU : ∀ V ∈ T, V ≤ U) (hcov : sSup T = U) {ν : (U.ι ≫ f).TangentDerivation}
    (h : ∀ (V : X.Opens) (_ : V ∈ T) (hVU : V ≤ U),
      Derivation.restrictLE hVU ν ∈ ℱ.sections V) :
    ν ∈ ℱ.sections U :=
  ℱ.mem_of_sSup_eq' hTU hcov h

/-- Zariski sheaf gluing for membership in `ℱ.sections U` over an indexed open cover of `U`. -/
theorem mem_of_iSup_eq (ℱ : f.TangentSubsheaf) {U : X.Opens} {ι : Type*} {V : ι → X.Opens}
    (hVU : ∀ i, V i ≤ U) (hcov : (⨆ i, V i) = U) {ν : (U.ι ≫ f).TangentDerivation}
    (h : ∀ i, Derivation.restrictLE (hVU i) ν ∈ ℱ.sections (V i)) :
    ν ∈ ℱ.sections U := by
  refine ℱ.mem_of_sSup_eq ?_ (by rwa [sSup_range]) fun W hW hWU ↦ ?_
  · rintro _ ⟨i, rfl⟩; exact hVU i
  · obtain ⟨i, rfl⟩ := hW; exact h i

/-- A local tangent derivation on `U` belongs to `ℱ.sections U` iff its restrictions to an open
cover `V i ≤ U` belong to `ℱ.sections (V i)`. -/
theorem mem_sections_iff_forall_mem (ℱ : f.TangentSubsheaf) {U : X.Opens} {ι : Type*}
    {V : ι → X.Opens} (hVU : ∀ i, V i ≤ U) (hcov : (⨆ i, V i) = U)
    {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ ℱ.sections U ↔ ∀ i, Derivation.restrictLE (hVU i) ν ∈ ℱ.sections (V i) :=
  ⟨fun h i ↦ ℱ.restrictLE_mem (hVU i) h, ℱ.mem_of_iSup_eq hVU hcov⟩

/-- A local tangent derivation on `U` belongs to `ℱ.sections U` iff its restrictions to all affine
opens `V ≤ U` belong to `ℱ.sections V`. -/
theorem mem_sections_iff_forall_isAffineOpen (ℱ : f.TangentSubsheaf) {U : X.Opens}
    {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ ℱ.sections U ↔
      ∀ (V : X.Opens), IsAffineOpen V → ∀ (hVU : V ≤ U),
        Derivation.restrictLE hVU ν ∈ ℱ.sections V := by
  refine ⟨fun h V _ hVU ↦ ℱ.restrictLE_mem hVU h, fun h ↦ ?_⟩
  let T : Set X.Opens := {V : X.Opens | IsAffineOpen V ∧ V ≤ U}
  have hcov : sSup T = U := by
    refine le_antisymm (sSup_le fun V hV ↦ hV.2) fun x hxU ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    exact Opens.mem_sSup.mpr ⟨V, ⟨hV, hVU⟩, hxV⟩
  exact ℱ.mem_of_sSup_eq (U := U) (T := T) (fun _ hV ↦ hV.2) hcov
    fun V hV hVU ↦ h V hV.1 hVU

private lemma restrictLE_mem_iSup_of_mem (S : Set f.TangentSubsheaf) {U W : X.Opens}
    (hWU : W ≤ U) {ν : (U.ι ≫ f).TangentDerivation}
    (hν : ν ∈ ⨆ ℱ ∈ S, ℱ.sections U) :
    Derivation.restrictLE hWU ν ∈ ⨆ ℱ ∈ S, ℱ.sections W := by
  let φ : (U.ι ≫ f).TangentDerivation →ₛₗ[(X.presheaf.map (homOfLE hWU).op).hom]
      (W.ι ≫ f).TangentDerivation :=
    { toFun := Derivation.restrictLE hWU
      map_add' := Derivation.restrictLE_add hWU
      map_smul' := Derivation.restrictLE_smul hWU }
  have hle : (⨆ ℱ ∈ S, ℱ.sections U) ≤ (⨆ ℱ ∈ S, ℱ.sections W).comap φ :=
    iSup₂_le fun ℱ hℱ _ hη ↦ (le_iSup₂ (f := fun ℱ _ ↦ ℱ.sections W) ℱ hℱ) (ℱ.restrictLE_mem hWU hη)
  exact hle hν

/-- Auxiliary presheaf-sheafified sections of the supremum of a set of tangent subsheaves. -/
@[expose] noncomputable def sSupSections (S : Set f.TangentSubsheaf) (U : X.Opens) :
    Submodule Γ(X, U) (U.ι ≫ f).TangentDerivation where
  carrier := {ν : (U.ι ≫ f).TangentDerivation |
    ∀ x ∈ U, ∃ (W : X.Opens) (_ : x ∈ W) (hWU : W ≤ U),
      Derivation.restrictLE hWU ν ∈ ⨆ ℱ ∈ S, ℱ.sections W}
  zero_mem' x hx := ⟨U, hx, le_rfl, by simp⟩
  add_mem' {ν₁ ν₂} h₁ h₂ x hx := by
    obtain ⟨W₁, hx₁, hW₁, hmem₁⟩ := h₁ x hx
    obtain ⟨W₂, hx₂, hW₂, hmem₂⟩ := h₂ x hx
    refine ⟨W₁ ⊓ W₂, ⟨hx₁, hx₂⟩, inf_le_left.trans hW₁, ?_⟩
    have hm₁ := restrictLE_mem_iSup_of_mem S (inf_le_left : W₁ ⊓ W₂ ≤ W₁) hmem₁
    have hm₂ := restrictLE_mem_iSup_of_mem S (inf_le_right : W₁ ⊓ W₂ ≤ W₂) hmem₂
    rw [Derivation.restrictLE_add,
      show Derivation.restrictLE (inf_le_left.trans hW₁) ν₁ =
          Derivation.restrictLE inf_le_left (Derivation.restrictLE hW₁ ν₁) by simp,
      show Derivation.restrictLE (inf_le_left.trans hW₁) ν₂ =
          Derivation.restrictLE inf_le_right (Derivation.restrictLE hW₂ ν₂) by simp]
    exact Submodule.add_mem _ hm₁ hm₂
  smul_mem' r {ν} h x hx := by
    obtain ⟨W, hxW, hWU, hmem⟩ := h x hx
    refine ⟨W, hxW, hWU, ?_⟩
    rw [Derivation.restrictLE_smul]
    exact Submodule.smul_mem _ _ hmem

/-- Sheafified supremum of a set of tangent subsheaves of `f`. -/
@[expose] noncomputable def tangentSSup (S : Set f.TangentSubsheaf) : f.TangentSubsheaf where
  sections := sSupSections S
  restrictLE_mem' {U V} hVU {ν} hν x hxV := by
    obtain ⟨W, hxW, hWU, hmem⟩ := hν x (hVU hxV)
    refine ⟨W ⊓ V, ⟨hxW, hxV⟩, inf_le_right, ?_⟩
    have hm := restrictLE_mem_iSup_of_mem S (inf_le_left : W ⊓ V ≤ W) hmem
    simpa [Derivation.restrictLE_restrictLE] using hm
  mem_of_sSup_eq' {U T} hTU hcov {ν} h x hxU := by
    obtain ⟨V, hVT, hxV⟩ := Opens.mem_sSup.mp (hcov.symm ▸ hxU)
    obtain ⟨W, hxW, hWV, hmem⟩ := h V hVT (hTU V hVT) x hxV
    refine ⟨W, hxW, hWV.trans (hTU V hVT), ?_⟩
    simpa [Derivation.restrictLE_restrictLE] using hmem

/-- Pointwise infimum of a set of tangent subsheaves of `f`. -/
@[expose] noncomputable def tangentSInf (S : Set f.TangentSubsheaf) : f.TangentSubsheaf where
  sections U := ⨅ ℱ ∈ S, ℱ.sections U
  restrictLE_mem' hVU _ hν :=
    (Submodule.mem_iInf _).mpr fun ℱ ↦ (Submodule.mem_iInf _).mpr fun hℱ ↦
      ℱ.restrictLE_mem hVU ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hν ℱ) hℱ)
  mem_of_sSup_eq' hTU hcov _ h :=
    (Submodule.mem_iInf _).mpr fun ℱ ↦ (Submodule.mem_iInf _).mpr fun hℱ ↦
      ℱ.mem_of_sSup_eq hTU hcov fun V hV hVU ↦
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (h V hV hVU) ℱ) hℱ

/-- Complete lattice structure on `f.TangentSubsheaf` (`≤`, `⊥`, `⊤`, `⊓`, `sInf`, `sSup`, `⊔`). -/
noncomputable instance instCompleteLattice : CompleteLattice f.TangentSubsheaf where
  le ℱ₁ ℱ₂ := ∀ U, ℱ₁.sections U ≤ ℱ₂.sections U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ U := (h₁₂ U).trans (h₂₃ U)
  le_antisymm _ _ h₁₂ h₂₁ := TangentSubsheaf.ext (funext fun U ↦ le_antisymm (h₁₂ U) (h₂₁ U))
  top :=
    { sections := fun _ ↦ ⊤
      restrictLE_mem' := fun _ _ _ ↦ trivial
      mem_of_sSup_eq' := fun _ _ _ _ ↦ trivial }
  le_top _ _ _ _ := trivial
  bot :=
    { sections := fun _ ↦ ⊥
      restrictLE_mem' := fun hVU _ hν ↦ by
        rw [Submodule.mem_bot] at hν ⊢; rw [hν, Derivation.restrictLE_zero]
      mem_of_sSup_eq' := fun {U T} hTU hcov _ h ↦ by
        rw [Submodule.mem_bot]
        refine Derivation.eq_of_restrictLE_eq_of_iSup_eq
          (V := fun p : {V : X.Opens // V ∈ T} ↦ p.1) (fun p ↦ hTU p.1 p.2) ?_ fun p ↦ ?_
        · rw [← hcov]; exact le_antisymm (iSup_le fun p ↦ le_sSup p.2)
            (sSup_le fun V hV ↦ le_iSup (fun p : {V : X.Opens // V ∈ T} ↦ p.1) ⟨V, hV⟩)
        · rw [Derivation.restrictLE_zero]
          exact (Submodule.mem_bot _).mp (h p.1 p.2 (hTU p.1 p.2)) }
  bot_le ℱ U _ hν := by rw [Submodule.mem_bot] at hν; rw [hν]; exact (ℱ.sections U).zero_mem
  inf ℱ₁ ℱ₂ :=
    { sections := fun U ↦ ℱ₁.sections U ⊓ ℱ₂.sections U
      restrictLE_mem' := fun hVU _ hν ↦ ⟨ℱ₁.restrictLE_mem hVU hν.1, ℱ₂.restrictLE_mem hVU hν.2⟩
      mem_of_sSup_eq' := fun hTU hcov _ h ↦
        ⟨ℱ₁.mem_of_sSup_eq hTU hcov fun V hV hVU ↦ (h V hV hVU).1,
         ℱ₂.mem_of_sSup_eq hTU hcov fun V hV hVU ↦ (h V hV hVU).2⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ U _ hν := ⟨h₁ U hν, h₂ U hν⟩
  sup ℱ₁ ℱ₂ := tangentSSup {ℱ₁, ℱ₂}
  le_sup_left ℱ₁ ℱ₂ U ν hν x hx :=
    ⟨U, hx, le_rfl, by
      rw [Derivation.restrictLE_rfl]
      exact (le_iSup₂ (f := fun ℱ _ ↦ ℱ.sections U) ℱ₁ (by simp)) hν⟩
  le_sup_right ℱ₁ ℱ₂ U ν hν x hx :=
    ⟨U, hx, le_rfl, by
      rw [Derivation.restrictLE_rfl]
      exact (le_iSup₂ (f := fun ℱ _ ↦ ℱ.sections U) ℱ₂ (by simp)) hν⟩
  sup_le ℱ₁ ℱ₂ 𝒢 h₁ h₂ U ν hν := by
    refine 𝒢.mem_sections_iff_forall_isAffineOpen.mpr ?_
    have hcov : (⨆ p : {W : X.Opens // ∃ hWU : W ≤ U,
        Derivation.restrictLE hWU ν ∈ ⨆ ℱ ∈ ({ℱ₁, ℱ₂} : Set f.TangentSubsheaf), ℱ.sections W},
        p.1) = U := by
      refine le_antisymm (iSup_le fun p ↦ p.2.1) fun x hxU ↦ ?_
      obtain ⟨W, hxW, hWU, hmem⟩ := hν x hxU
      exact Opens.mem_iSup.mpr ⟨⟨W, hWU, hmem⟩, hxW⟩
    intro V _ hVU
    refine 𝒢.mem_of_iSup_eq (V := fun p : {W : X.Opens // ∃ hWU : W ≤ U,
        Derivation.restrictLE hWU ν ∈ ⨆ ℱ ∈ ({ℱ₁, ℱ₂} : Set f.TangentSubsheaf), ℱ.sections W} ↦
        p.1 ⊓ V) (fun _ ↦ inf_le_right) ?_ fun p ↦ ?_
    · rw [← iSup_inf_eq, hcov, inf_eq_right.mpr hVU]
    · obtain ⟨hWU, hmem⟩ := p.2
      have hm := restrictLE_mem_iSup_of_mem {ℱ₁, ℱ₂} (inf_le_left : p.1 ⊓ V ≤ p.1) hmem
      have hle : (⨆ ℱ ∈ ({ℱ₁, ℱ₂} : Set f.TangentSubsheaf), ℱ.sections (p.1 ⊓ V)) ≤
          𝒢.sections (p.1 ⊓ V) := by
        refine iSup₂_le fun ℱ hℱ ↦ ?_
        rcases Set.mem_insert_iff.mp hℱ with rfl | hℱ'
        · exact h₁ (p.1 ⊓ V)
        · rw [Set.mem_singleton_iff.mp hℱ']; exact h₂ (p.1 ⊓ V)
      simpa [Derivation.restrictLE_restrictLE] using hle hm
  sSup := tangentSSup
  isLUB_sSup S := ⟨fun ℱ hℱ U ν hν x hx ↦
      ⟨U, hx, le_rfl, by
        rw [Derivation.restrictLE_rfl]
        exact (le_iSup₂ (f := fun ℱ _ ↦ ℱ.sections U) ℱ hℱ) hν⟩,
    fun 𝒢 hS U ν hν ↦ by
      have hcov : (⨆ p : {W : X.Opens // ∃ hWU : W ≤ U,
          Derivation.restrictLE hWU ν ∈ ⨆ ℱ ∈ S, ℱ.sections W}, p.1) = U := by
        refine le_antisymm (iSup_le fun p ↦ p.2.1) fun x hxU ↦ ?_
        obtain ⟨W, hxW, hWU, hmem⟩ := hν x hxU
        exact Opens.mem_iSup.mpr ⟨⟨W, hWU, hmem⟩, hxW⟩
      refine 𝒢.mem_of_iSup_eq (fun p ↦ p.2.1) hcov fun p ↦ ?_
      have hle : (⨆ ℱ ∈ S, ℱ.sections p.1) ≤ 𝒢.sections p.1 :=
        iSup₂_le fun ℱ hℱ ↦ hS hℱ p.1
      exact hle p.2.2⟩
  sInf := tangentSInf
  isGLB_sInf S := ⟨fun ℱ hℱ U _ hν ↦ (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hν ℱ) hℱ,
    fun 𝒢 hS U _ hν ↦
      (Submodule.mem_iInf _).mpr fun ℱ ↦ (Submodule.mem_iInf _).mpr fun hℱ ↦ hS hℱ U hν⟩

/-- Inclusion `ℱ₁ ≤ ℱ₂` holds iff `ℱ₁.sections U ≤ ℱ₂.sections U` for every open `U`. -/
theorem le_def {ℱ₁ ℱ₂ : f.TangentSubsheaf} :
    ℱ₁ ≤ ℱ₂ ↔ ∀ U : X.Opens, ℱ₁.sections U ≤ ℱ₂.sections U :=
  Iff.rfl

@[simp] theorem sections_top (U : X.Opens) : (⊤ : f.TangentSubsheaf).sections U = ⊤ := rfl

@[simp] theorem sections_bot (U : X.Opens) : (⊥ : f.TangentSubsheaf).sections U = ⊥ := rfl

@[simp] theorem sections_inf (ℱ₁ ℱ₂ : f.TangentSubsheaf) (U : X.Opens) :
    (ℱ₁ ⊓ ℱ₂).sections U = ℱ₁.sections U ⊓ ℱ₂.sections U := rfl

@[simp] theorem sections_sInf (S : Set f.TangentSubsheaf) (U : X.Opens) :
    (sInf S).sections U = ⨅ ℱ ∈ S, ℱ.sections U := rfl

/-- Membership in `(⊥ : f.TangentSubsheaf).sections U` holds iff `ν = 0`. -/
@[grind =]
theorem mem_bot_iff {U : X.Opens} {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ (⊥ : f.TangentSubsheaf).sections U ↔ ν = 0 :=
  Submodule.mem_bot Γ(X, U)

/-- Every local tangent derivation belongs to `(⊤ : f.TangentSubsheaf).sections U`. -/
theorem mem_top {U : X.Opens} (ν : (U.ι ≫ f).TangentDerivation) :
    ν ∈ (⊤ : f.TangentSubsheaf).sections U :=
  trivial

/-- Membership in `(ℱ₁ ⊓ ℱ₂).sections U` is equivalent to membership in both `ℱ₁` and `ℱ₂`. -/
@[grind =]
theorem mem_inf_iff {ℱ₁ ℱ₂ : f.TangentSubsheaf} {U : X.Opens}
    {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ (ℱ₁ ⊓ ℱ₂).sections U ↔ ν ∈ ℱ₁.sections U ∧ ν ∈ ℱ₂.sections U :=
  Iff.rfl

/-- Membership in `(sInf S).sections U` is equivalent to membership in `ℱ.sections U` for all
`ℱ ∈ S`. -/
@[grind =]
theorem mem_sInf_iff {S : Set f.TangentSubsheaf} {U : X.Opens}
    {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ (sInf S).sections U ↔ ∀ ℱ ∈ S, ν ∈ ℱ.sections U :=
  ⟨fun h ℱ hℱ ↦ (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h ℱ) hℱ,
   fun h ↦ (Submodule.mem_iInf _).mpr fun ℱ ↦ (Submodule.mem_iInf _).mpr (h ℱ)⟩

/-- Membership in `(⨅ i, ℱ i).sections U` is equivalent to membership in `(ℱ i).sections U` for
all `i`. -/
@[simp, grind =]
theorem mem_iInf_iff {ι : Sort*} {ℱ : ι → f.TangentSubsheaf} {U : X.Opens}
    {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ (⨅ i, ℱ i).sections U ↔ ∀ i, ν ∈ (ℱ i).sections U := by
  rw [iInf, mem_sInf_iff]
  exact ⟨fun h i ↦ h (ℱ i) ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

/-- Membership in `(sSup S).sections U` holds iff locally at every `x ∈ U`, `ν` restricts into
`⨆ ℱ ∈ S, ℱ.sections W`. -/
theorem mem_sSup_iff {S : Set f.TangentSubsheaf} {U : X.Opens}
    {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ (sSup S).sections U ↔
      ∀ x ∈ U, ∃ (W : X.Opens) (_ : x ∈ W) (hWU : W ≤ U),
        Derivation.restrictLE hWU ν ∈ ⨆ ℱ ∈ S, ℱ.sections W :=
  Iff.rfl

/-- Membership in `(⨆ i, ℱ i).sections U` holds iff locally at every `x ∈ U`, `ν` restricts into
`⨆ i, (ℱ i).sections W`. -/
theorem mem_iSup_iff {ι : Sort*} {ℱ : ι → f.TangentSubsheaf} {U : X.Opens}
    {ν : (U.ι ≫ f).TangentDerivation} :
    ν ∈ (⨆ i, ℱ i).sections U ↔
      ∀ x ∈ U, ∃ (W : X.Opens) (_ : x ∈ W) (hWU : W ≤ U),
        Derivation.restrictLE hWU ν ∈ ⨆ i, (ℱ i).sections W := by
  rw [iSup, mem_sSup_iff]
  simp only [iSup_range]

end Lattice

/-! ### 2. Quasi-coherence, saturation, Lie involutivity, `p`-closedness, and foliations -/

section Predicates

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- A tangent subsheaf `ℱ : f.TangentSubsheaf` is **quasi-coherent** (in the denominator-clearing
sense on basic opens of affine opens) if every section of `ℱ` over `X.basicOpen r` (`U` affine,
`r : Γ(X, U)`) extends to `ℱ.sections U` after multiplying by some power `r ^ n`. -/
@[expose] def IsQuasicoherent (ℱ : f.TangentSubsheaf) : Prop :=
  ∀ {U : X.Opens} (_ : IsAffineOpen U) (r : Γ(X, U))
    {μ : ((X.basicOpen r).ι ≫ f).TangentDerivation},
    μ ∈ ℱ.sections (X.basicOpen r) →
      ∃ (n : ℕ) (ν : (U.ι ≫ f).TangentDerivation),
        ν ∈ ℱ.sections U ∧
          Derivation.restrictLE (X.basicOpen_le r) ν =
            X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ

/-- Definitional unfolding of `TangentSubsheaf.IsQuasicoherent`. -/
theorem isQuasicoherent_def (ℱ : f.TangentSubsheaf) :
    ℱ.IsQuasicoherent =
      (∀ {U : X.Opens} (_ : IsAffineOpen U) (r : Γ(X, U))
        {μ : ((X.basicOpen r).ι ≫ f).TangentDerivation},
        μ ∈ ℱ.sections (X.basicOpen r) →
          ∃ (n : ℕ) (ν : (U.ι ≫ f).TangentDerivation),
            ν ∈ ℱ.sections U ∧
              Derivation.restrictLE (X.basicOpen_le r) ν =
                X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ) :=
  rfl

/-- Characterization of `TangentSubsheaf.IsQuasicoherent`. -/
@[grind =]
theorem isQuasicoherent_iff {ℱ : f.TangentSubsheaf} :
    ℱ.IsQuasicoherent ↔
      ∀ {U : X.Opens} (_ : IsAffineOpen U) (r : Γ(X, U))
        {μ : ((X.basicOpen r).ι ≫ f).TangentDerivation},
        μ ∈ ℱ.sections (X.basicOpen r) →
          ∃ (n : ℕ) (ν : (U.ι ≫ f).TangentDerivation),
            ν ∈ ℱ.sections U ∧
              Derivation.restrictLE (X.basicOpen_le r) ν =
                X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ :=
  Iff.rfl

/-- The zero tangent subsheaf `⊥` is quasi-coherent. -/
theorem isQuasicoherent_bot : (⊥ : f.TangentSubsheaf).IsQuasicoherent := by
  intro U _ r μ hμ
  rw [mem_bot_iff] at hμ
  refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
  rw [hμ, smul_zero, Derivation.restrictLE_zero]

/-- On an integral scheme `X`, binary intersections of quasi-coherent tangent subsheaves are
quasi-coherent. -/
theorem IsQuasicoherent.inf [IsIntegral X] {ℱ₁ ℱ₂ : f.TangentSubsheaf}
    (h₁ : ℱ₁.IsQuasicoherent) (h₂ : ℱ₂.IsQuasicoherent) : (ℱ₁ ⊓ ℱ₂).IsQuasicoherent := by
  intro U hU r μ hμ
  by_cases hr : r = 0
  · subst hr
    have hbot : X.basicOpen (0 : Γ(X, U)) = ⊥ := (basicOpen_eq_bot_iff (0 : Γ(X, U))).mpr rfl
    have _ : Subsingleton ((X.basicOpen (0 : Γ(X, U))).ι ≫ f).TangentDerivation :=
      Derivation.subsingleton_of_eq_bot hbot
    exact ⟨0, 0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
  · have hne : Nonempty (X.basicOpen r) :=
      ((Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff r).not.mpr hr)).to_subtype
    obtain ⟨hμ₁, hμ₂⟩ := mem_inf_iff.mp hμ
    obtain ⟨n₁, ν₁, hν₁, he₁⟩ := h₁ hU r hμ₁
    obtain ⟨n₂, ν₂, hν₂, he₂⟩ := h₂ hU r hμ₂
    have hrel : r ^ n₂ • ν₁ = r ^ n₁ • ν₂ := by
      refine Derivation.ext_evalOpen fun {W} hW a ↦ ?_
      by_cases hW_ne : Nonempty W
      · have hηW : genericPoint X ∈ W :=
          ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
            ⟨hW_ne.some.1, trivial, hW_ne.some.2⟩
        have hηr : genericPoint X ∈ X.basicOpen r :=
          ((genericPoint_spec X).mem_open_set_iff (X.basicOpen r).isOpen).mpr
            ⟨hne.some.1, trivial, hne.some.2⟩
        have hW' : Nonempty (W ⊓ X.basicOpen r : X.Opens) := ⟨⟨genericPoint X, hηW, hηr⟩⟩
        let _ := hW'
        let iL : W ⊓ X.basicOpen r ≤ W := inf_le_left
        let iR : W ⊓ X.basicOpen r ≤ X.basicOpen r := inf_le_right
        let a' := X.presheaf.map (homOfLE iL).op a
        have he₁' := congrArg (fun ξ : ((X.basicOpen r).ι ≫ f).TangentDerivation ↦
          ξ.evalOpen iR a') he₁
        have he₂' := congrArg (fun ξ : ((X.basicOpen r).ι ≫ f).TangentDerivation ↦
          ξ.evalOpen iR a') he₂
        rw [Derivation.evalOpen_restrictLE, Derivation.smul_evalOpen] at he₁' he₂'
        have hres (m : ℕ) : X.presheaf.map (homOfLE (iL.trans hW : W ⊓ X.basicOpen r ≤ U)).op
              (r ^ m) =
            X.presheaf.map (homOfLE iR).op
              (X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ m)) := by
          rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl
        have hinc : X.presheaf.map (homOfLE iL).op ((r ^ n₂ • ν₁).evalOpen hW a) =
            X.presheaf.map (homOfLE iL).op ((r ^ n₁ • ν₂).evalOpen hW a) := by
          rw [(r ^ n₂ • ν₁).evalOpen_map iL hW a, (r ^ n₁ • ν₂).evalOpen_map iL hW a,
            Derivation.smul_evalOpen, Derivation.smul_evalOpen, hres n₂, hres n₁]
          change X.presheaf.map (homOfLE iR).op _ * ν₁.evalOpen (iR.trans (X.basicOpen_le r)) a' =
            X.presheaf.map (homOfLE iR).op _ * ν₂.evalOpen (iR.trans (X.basicOpen_le r)) a'
          rw [he₁', he₂']; ring
        have hg := congrArg (X.germToFunctionField (W ⊓ X.basicOpen r)) hinc
        rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at hg
        exact X.germToFunctionField_injective W hg
      · obtain rfl : W = ⊥ :=
          Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hW_ne ⟨⟨x, hx⟩⟩)
        exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx
    refine ⟨n₁ + n₂, r ^ n₂ • ν₁, mem_inf_iff.mpr ⟨Submodule.smul_mem _ _ hν₁, ?_⟩, ?_⟩
    · rw [hrel]; exact Submodule.smul_mem _ _ hν₂
    · rw [Derivation.restrictLE_smul, he₁, smul_smul, ← map_mul, ← pow_add, add_comm]

/-- A tangent subsheaf `ℱ : f.TangentSubsheaf` is **saturated** if every local section submodule
`ℱ.sections U` is saturated in `(U.ι ≫ f).TangentDerivation` with respect to regular elements
of `Γ(X, U)`. -/
@[expose] def IsSaturated (ℱ : f.TangentSubsheaf) : Prop :=
  ∀ U : X.Opens, (ℱ.sections U).IsSaturated

/-- Definitional unfolding of `TangentSubsheaf.IsSaturated`. -/
theorem isSaturated_def (ℱ : f.TangentSubsheaf) :
    ℱ.IsSaturated = ∀ U : X.Opens, (ℱ.sections U).IsSaturated :=
  rfl

/-- Characterization of `TangentSubsheaf.IsSaturated`. -/
@[grind =]
theorem isSaturated_iff {ℱ : f.TangentSubsheaf} :
    ℱ.IsSaturated ↔ ∀ U : X.Opens, (ℱ.sections U).IsSaturated :=
  Iff.rfl

/-- On an integral scheme `X`, `ℱ.IsSaturated` is equivalent to closure under cancelling nonzero
local scalars `r : Γ(X, U)`. -/
theorem isSaturated_iff_of_isIntegral [IsIntegral X] {ℱ : f.TangentSubsheaf} :
    ℱ.IsSaturated ↔
      ∀ (U : X.Opens) (r : Γ(X, U)), r ≠ 0 → ∀ ν : (U.ι ≫ f).TangentDerivation,
        r • ν ∈ ℱ.sections U → ν ∈ ℱ.sections U := by
  refine ⟨fun h U r hr ν hν ↦ ?_, fun h U ↦ ?_⟩
  · by_cases hU : Nonempty U
    · exact (Submodule.isSaturatedBy_def _ _).mp ((Submodule.isSaturated_def _).mp (h U))
        (mem_nonZeroDivisors_iff_ne_zero.mpr hr) hν
    · obtain rfl : U = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hU ⟨⟨x, hx⟩⟩)
      have _ : Subsingleton ((⊥ : X.Opens).ι ≫ f).TangentDerivation :=
        Derivation.subsingleton_of_eq_bot rfl
      rw [Subsingleton.elim ν 0]
      exact (ℱ.sections ⊥).zero_mem
  · rw [Submodule.isSaturated_def, Submodule.isSaturatedBy_def]
    intro r hr ν hν
    by_cases hU : Nonempty U
    · exact h U r (mem_nonZeroDivisors_iff_ne_zero.mp hr) ν hν
    · obtain rfl : U = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hU ⟨⟨x, hx⟩⟩)
      have _ : Subsingleton ((⊥ : X.Opens).ι ≫ f).TangentDerivation :=
        Derivation.subsingleton_of_eq_bot rfl
      rw [Subsingleton.elim ν 0]
      exact (ℱ.sections ⊥).zero_mem

/-- On an integral scheme `X`, the zero tangent subsheaf `⊥` is saturated. -/
theorem isSaturated_bot [IsIntegral X] : (⊥ : f.TangentSubsheaf).IsSaturated := fun U ↦ by
  rw [sections_bot]; exact Submodule.isSaturated_bot_iff_isTorsionFree.mpr inferInstance

/-- The full tangent sheaf `⊤` is saturated. -/
theorem isSaturated_top : (⊤ : f.TangentSubsheaf).IsSaturated := fun U ↦ by
  rw [sections_top]; exact Submodule.isSaturated_top

/-- Binary intersections of saturated tangent subsheaves are saturated. -/
theorem IsSaturated.inf {ℱ₁ ℱ₂ : f.TangentSubsheaf} (h₁ : ℱ₁.IsSaturated) (h₂ : ℱ₂.IsSaturated) :
    (ℱ₁ ⊓ ℱ₂).IsSaturated := fun U ↦ by
  rw [sections_inf]; exact (h₁ U).inf (h₂ U)

/-- Arbitrary `sInf` intersections of saturated tangent subsheaves are saturated. -/
theorem isSaturated_sInf {S : Set f.TangentSubsheaf} (hS : ∀ ℱ ∈ S, ℱ.IsSaturated) :
    (sInf S).IsSaturated := fun U ↦ by
  rw [sections_sInf]
  exact Submodule.isSaturated_iInf fun ℱ ↦ Submodule.isSaturated_iInf fun hℱ ↦ hS ℱ hℱ U

/-- Arbitrary indexed `iInf` intersections of saturated tangent subsheaves are saturated. -/
theorem isSaturated_iInf {ι : Sort*} {ℱ : ι → f.TangentSubsheaf} (hℱ : ∀ i, (ℱ i).IsSaturated) :
    (⨅ i, ℱ i).IsSaturated :=
  isSaturated_sInf (by rintro _ ⟨i, rfl⟩; exact hℱ i)

/-- A tangent subsheaf `ℱ : f.TangentSubsheaf` is **involutive** if each section submodule
`ℱ.sections U` is closed under the commutator Lie bracket `⁅ν₁, ν₂⁆`. -/
@[expose] def IsInvolutive (ℱ : f.TangentSubsheaf) : Prop :=
  ∀ ⦃U : X.Opens⦄ ⦃ν₁ ν₂ : (U.ι ≫ f).TangentDerivation⦄,
    ν₁ ∈ ℱ.sections U → ν₂ ∈ ℱ.sections U → ⁅ν₁, ν₂⁆ ∈ ℱ.sections U

/-- Definitional unfolding of `TangentSubsheaf.IsInvolutive`. -/
theorem isInvolutive_def (ℱ : f.TangentSubsheaf) :
    ℱ.IsInvolutive =
      (∀ ⦃U : X.Opens⦄ ⦃ν₁ ν₂ : (U.ι ≫ f).TangentDerivation⦄,
        ν₁ ∈ ℱ.sections U → ν₂ ∈ ℱ.sections U → ⁅ν₁, ν₂⁆ ∈ ℱ.sections U) :=
  rfl

/-- Characterization of `TangentSubsheaf.IsInvolutive`. -/
@[grind =]
theorem isInvolutive_iff {ℱ : f.TangentSubsheaf} :
    ℱ.IsInvolutive ↔
      ∀ ⦃U : X.Opens⦄ ⦃ν₁ ν₂ : (U.ι ≫ f).TangentDerivation⦄,
        ν₁ ∈ ℱ.sections U → ν₂ ∈ ℱ.sections U → ⁅ν₁, ν₂⁆ ∈ ℱ.sections U :=
  Iff.rfl

/-- The zero tangent subsheaf `⊥` is involutive. -/
theorem isInvolutive_bot : (⊥ : f.TangentSubsheaf).IsInvolutive := by
  intro U ν₁ ν₂ h₁ _
  rw [mem_bot_iff] at h₁ ⊢
  rw [h₁, zero_lie]

/-- The full tangent sheaf `⊤` is involutive. -/
theorem isInvolutive_top : (⊤ : f.TangentSubsheaf).IsInvolutive :=
  fun _ _ _ _ _ ↦ mem_top _

/-- Binary intersections of involutive tangent subsheaves are involutive. -/
theorem IsInvolutive.inf {ℱ₁ ℱ₂ : f.TangentSubsheaf}
    (h₁ : ℱ₁.IsInvolutive) (h₂ : ℱ₂.IsInvolutive) : (ℱ₁ ⊓ ℱ₂).IsInvolutive :=
  fun _ _ _ hν₁ hν₂ ↦
    mem_inf_iff.mpr ⟨h₁ (mem_inf_iff.mp hν₁).1 (mem_inf_iff.mp hν₂).1,
      h₂ (mem_inf_iff.mp hν₁).2 (mem_inf_iff.mp hν₂).2⟩

/-- Arbitrary `sInf` intersections of involutive tangent subsheaves are involutive. -/
theorem isInvolutive_sInf {S : Set f.TangentSubsheaf} (hS : ∀ ℱ ∈ S, ℱ.IsInvolutive) :
    (sInf S).IsInvolutive := fun _ _ _ h₁ h₂ ↦
  mem_sInf_iff.mpr fun ℱ hℱ ↦ hS ℱ hℱ (mem_sInf_iff.mp h₁ ℱ hℱ) (mem_sInf_iff.mp h₂ ℱ hℱ)

/-- Arbitrary indexed `iInf` intersections of involutive tangent subsheaves are involutive. -/
theorem isInvolutive_iInf {ι : Sort*} {ℱ : ι → f.TangentSubsheaf} (hℱ : ∀ i, (ℱ i).IsInvolutive) :
    (⨅ i, ℱ i).IsInvolutive :=
  isInvolutive_sInf (by rintro _ ⟨i, rfl⟩; exact hℱ i)

/-- A tangent subsheaf `ℱ : f.TangentSubsheaf` on a scheme `X` of prime characteristic `p`
(`hX : (p : Γ(X, ⊤)) = 0`) is **`p`-closed** if every local section `ν ∈ ℱ.sections U` satisfies
`ν.powChar p (Scheme.natCast_eq_zero_of_hom U.ι hX) ∈ ℱ.sections U`. -/
@[expose] def IsPClosed (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ℱ : f.TangentSubsheaf) : Prop :=
  ∀ ⦃U : X.Opens⦄ ⦃ν : (U.ι ≫ f).TangentDerivation⦄,
    ν ∈ ℱ.sections U → ν.powChar p (Scheme.natCast_eq_zero_of_hom U.ι hX) ∈ ℱ.sections U

/-- Definitional unfolding of `TangentSubsheaf.IsPClosed`. -/
theorem isPClosed_def (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (ℱ : f.TangentSubsheaf) :
    ℱ.IsPClosed p hX =
      (∀ ⦃U : X.Opens⦄ ⦃ν : (U.ι ≫ f).TangentDerivation⦄,
        ν ∈ ℱ.sections U → ν.powChar p (Scheme.natCast_eq_zero_of_hom U.ι hX) ∈ ℱ.sections U) :=
  rfl

/-- Characterization of `TangentSubsheaf.IsPClosed`. -/
@[grind =]
theorem isPClosed_iff (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {ℱ : f.TangentSubsheaf} :
    ℱ.IsPClosed p hX ↔
      ∀ ⦃U : X.Opens⦄ ⦃ν : (U.ι ≫ f).TangentDerivation⦄,
        ν ∈ ℱ.sections U → ν.powChar p (Scheme.natCast_eq_zero_of_hom U.ι hX) ∈ ℱ.sections U :=
  Iff.rfl

/-- The zero tangent subsheaf `⊥` is `p`-closed. -/
theorem isPClosed_bot (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    (⊥ : f.TangentSubsheaf).IsPClosed p hX := by
  intro U ν hν
  rw [mem_bot_iff] at hν ⊢
  rw [hν, Derivation.zero_powChar]

/-- The full tangent sheaf `⊤` is `p`-closed. -/
theorem isPClosed_top (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    (⊤ : f.TangentSubsheaf).IsPClosed p hX :=
  fun _ _ _ ↦ mem_top _

/-- Binary intersections of `p`-closed tangent subsheaves are `p`-closed. -/
theorem IsPClosed.inf {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    {ℱ₁ ℱ₂ : f.TangentSubsheaf} (h₁ : ℱ₁.IsPClosed p hX) (h₂ : ℱ₂.IsPClosed p hX) :
    (ℱ₁ ⊓ ℱ₂).IsPClosed p hX :=
  fun _ _ hν ↦
    mem_inf_iff.mpr ⟨h₁ (mem_inf_iff.mp hν).1, h₂ (mem_inf_iff.mp hν).2⟩

/-- Arbitrary `sInf` intersections of `p`-closed tangent subsheaves are `p`-closed. -/
theorem isPClosed_sInf {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    {S : Set f.TangentSubsheaf} (hS : ∀ ℱ ∈ S, ℱ.IsPClosed p hX) :
    (sInf S).IsPClosed p hX := fun _ _ hν ↦
  mem_sInf_iff.mpr fun ℱ hℱ ↦ hS ℱ hℱ (mem_sInf_iff.mp hν ℱ hℱ)

/-- Arbitrary indexed `iInf` intersections of `p`-closed tangent subsheaves are `p`-closed. -/
theorem isPClosed_iInf {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0} {ι : Sort*}
    {ℱ : ι → f.TangentSubsheaf} (hℱ : ∀ i, (ℱ i).IsPClosed p hX) :
    (⨅ i, ℱ i).IsPClosed p hX :=
  isPClosed_sInf (by rintro _ ⟨i, rfl⟩; exact hℱ i)

/-- A **foliation** on `f : X ⟶ S` is a quasi-coherent, saturated, Lie-involutive tangent subsheaf
`ℱ : f.TangentSubsheaf`. -/
@[expose] def IsFoliation (ℱ : f.TangentSubsheaf) : Prop :=
  ℱ.IsQuasicoherent ∧ ℱ.IsSaturated ∧ ℱ.IsInvolutive

/-- Definitional unfolding of `TangentSubsheaf.IsFoliation`. -/
theorem isFoliation_def (ℱ : f.TangentSubsheaf) :
    ℱ.IsFoliation = (ℱ.IsQuasicoherent ∧ ℱ.IsSaturated ∧ ℱ.IsInvolutive) :=
  rfl

/-- A tangent subsheaf is a foliation iff it is quasi-coherent, saturated, and involutive. -/
@[simp, grind =]
theorem isFoliation_iff {ℱ : f.TangentSubsheaf} :
    ℱ.IsFoliation ↔ ℱ.IsQuasicoherent ∧ ℱ.IsSaturated ∧ ℱ.IsInvolutive :=
  Iff.rfl

/-- Every foliation is quasi-coherent. -/
theorem IsFoliation.isQuasicoherent {ℱ : f.TangentSubsheaf} (hℱ : ℱ.IsFoliation) :
    ℱ.IsQuasicoherent :=
  hℱ.1

/-- Every foliation is saturated. -/
theorem IsFoliation.isSaturated {ℱ : f.TangentSubsheaf} (hℱ : ℱ.IsFoliation) :
    ℱ.IsSaturated :=
  hℱ.2.1

/-- Every foliation is Lie-involutive. -/
theorem IsFoliation.isInvolutive {ℱ : f.TangentSubsheaf} (hℱ : ℱ.IsFoliation) :
    ℱ.IsInvolutive :=
  hℱ.2.2

/-- On an integral scheme `X`, the zero tangent subsheaf `⊥` is a foliation. -/
theorem isFoliation_bot [IsIntegral X] : (⊥ : f.TangentSubsheaf).IsFoliation :=
  ⟨isQuasicoherent_bot, isSaturated_bot, isInvolutive_bot⟩

/-- On an integral scheme `X`, binary intersections of foliations are foliations. -/
theorem IsFoliation.inf [IsIntegral X] {ℱ₁ ℱ₂ : f.TangentSubsheaf}
    (h₁ : ℱ₁.IsFoliation) (h₂ : ℱ₂.IsFoliation) : (ℱ₁ ⊓ ℱ₂).IsFoliation :=
  ⟨IsQuasicoherent.inf h₁.1 h₂.1, IsSaturated.inf h₁.2.1 h₂.2.1, IsInvolutive.inf h₁.2.2 h₂.2.2⟩

end Predicates

/-! ### 3. Generic fiber correspondence and rank -/

section GenericFiber

private lemma finiteType_sections_of_isAffineOpen (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    Algebra.FiniteType k Γ(X, U) := by
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  have hft : ((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE (X ↘ Spec (.of k)) (isAffineOpen_top _) hU le_top
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (.of k)).inv.hom :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective
  have hiso : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ hsurj
  change ((X.baseRingToStructurePresheaf k).app (op U)).hom.FiniteType
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  exact hft.comp hiso

private lemma exists_derivation_of_isLocalization (k : Type u) [CommRing k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] (M : Submonoid A) [IsLocalization M B]
    (hinj : Function.Injective (algebraMap A B)) (D : _root_.Derivation k B B) :
    ∃ (r : M) (D₀ : _root_.Derivation k A A),
      ∀ a : A, algebraMap A B (D₀ a) = algebraMap A B r * D (algebraMap A B a) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples M S (fun s ↦ D (algebraMap A B s))
  let R : Subalgebra k A :=
    { carrier := {a : A | ∃ b : A, algebraMap A B b = algebraMap A B r * D (algebraMap A B a)}
      add_mem' := fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ ⟨b₁ + b₂, by simp [hb₁, hb₂, mul_add]⟩
      mul_mem' := fun {a₁ a₂} ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦
        ⟨a₁ * b₂ + a₂ * b₁, by
          simp only [map_add, map_mul, D.leibniz, smul_eq_mul, hb₁, hb₂]; ring⟩
      algebraMap_mem' := fun c ↦
        ⟨0, by simp [← IsScalarTower.algebraMap_apply k A B]⟩ }
  have hR : R = ⊤ := eq_top_iff.mpr <| hS.symm ▸ Algebra.adjoin_le fun s hs ↦ by
    obtain ⟨b, hb⟩ := hr s hs
    exact ⟨b, by simpa [Algebra.smul_def] using hb⟩
  have hex (a : A) : ∃ b : A, algebraMap A B b = algebraMap A B r * D (algebraMap A B a) := by
    have ha : a ∈ R := hR ▸ Algebra.mem_top
    exact ha
  let d₀ (a : A) : A := (hex a).choose
  have hd₀ (a : A) : algebraMap A B (d₀ a) = algebraMap A B r * D (algebraMap A B a) :=
    (hex a).choose_spec
  refine ⟨r,
    { toFun := d₀
      map_add' := fun a₁ a₂ ↦ hinj <| by
        rw [map_add, hd₀, hd₀, hd₀, map_add, map_add, mul_add]
      map_smul' := fun c a ↦ hinj <| by
        have hca : (algebraMap A B) (c • a) = c • (algebraMap A B) a := by
          simp [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k A B]
        have hcd : (algebraMap A B) ((RingHom.id k) c • d₀ a) =
            algebraMap k B c * (algebraMap A B) (d₀ a) := by
          simp [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k A B]
        rw [hd₀ (c • a), hca, D.map_smul, Algebra.smul_def, hcd, hd₀ a]
        ring
      map_one_eq_zero' := hinj <| by simp [hd₀ 1]
      leibniz' := fun a₁ a₂ ↦ hinj <| by
        simp only [map_add, map_mul, smul_eq_mul]
        change algebraMap A B (d₀ (a₁ * a₂)) =
          algebraMap A B a₁ * algebraMap A B (d₀ a₂) +
            algebraMap A B a₂ * algebraMap A B (d₀ a₁)
        rw [hd₀, hd₀, hd₀, map_mul, D.leibniz]
        simp only [smul_eq_mul]
        ring },
    hd₀⟩

private lemma essFiniteType_functionField (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    Algebra.EssFiniteType k X.functionField := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have _ : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra Γ(X, U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  have _ : IsScalarTower k Γ(X, U) X.functionField := .of_algebraMap_eq fun c ↦ by
    change _ = X.germToFunctionField U (((X.baseRingToStructurePresheaf k).app (op U)) c)
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_eq_comp_appLE k X U, RingHom.comp_apply,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
  have _ : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_isAffineOpen k hU
  have _ : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have _ : Algebra.EssFiniteType Γ(X, U) X.functionField :=
    Algebra.EssFiniteType.of_isLocalization X.functionField Γ(X, U)⁰
  exact Algebra.EssFiniteType.comp k Γ(X, U) X.functionField

private lemma exists_ne_zero_smul_eq_toFunctionField (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (D : _root_.Derivation k X.functionField X.functionField) :
    ∃ (r : Γ(X, U)) (_ : r ≠ 0)
      (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation),
      ν.toFunctionField k = X.germToFunctionField U r • D := by
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra Γ(X, U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  have _ : IsScalarTower k Γ(X, U) X.functionField := .of_algebraMap_eq fun c ↦ by
    change _ = X.germToFunctionField U (((X.baseRingToStructurePresheaf k).app (op U)) c)
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_eq_comp_appLE k X U, RingHom.comp_apply,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
  have _ : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_isAffineOpen k hU
  have _ : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨r, D₀, hD₀⟩ := exists_derivation_of_isLocalization k Γ(X, U)⁰
    (X.germToFunctionField_injective U) D
  refine ⟨r.1, mem_nonZeroDivisors_iff_ne_zero.mp r.2,
    (Derivation.affineEquiv k hU).symm D₀, ?_⟩
  have hleib1 : ∀ x y : X.functionField,
      ((Derivation.affineEquiv k hU).symm D₀).toFunctionField k (x * y) =
        x • ((Derivation.affineEquiv k hU).symm D₀).toFunctionField k y +
          y • ((Derivation.affineEquiv k hU).symm D₀).toFunctionField k x :=
    fun x y ↦ by rw [Derivation.leibniz, add_comm]
  have hleib2 : ∀ x y : X.functionField,
      (X.germToFunctionField U r.1 • D) (x * y) =
        x • (X.germToFunctionField U r.1 • D) y +
          y • (X.germToFunctionField U r.1 • D) x :=
    fun x y ↦ by rw [Derivation.leibniz, add_comm]
  ext z
  refine congrFun (IsLocalization.eq_of_leibniz Γ(X, U)⁰ hleib1 hleib2 fun a ↦ ?_) z
  change ((Derivation.affineEquiv k hU).symm D₀).toFunctionField k
      (X.germToFunctionField U a) =
    X.germToFunctionField U r.1 * D (X.germToFunctionField U a)
  rw [Derivation.toFunctionField_germToFunctionField k _ le_rfl,
    Derivation.evalOpen_affineEquiv_symm]
  exact hD₀ a

/-- The generic fiber of a tangent subsheaf `ℱ` on an integral `k`-scheme `X`, as the
`X.functionField`-subspace of `Derivation k X.functionField X.functionField` formed by extensions
`ν.toFunctionField k` of local sections `ν ∈ ℱ.sections U` over nonempty opens `U`. -/
@[expose] noncomputable def genericFiber (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) :
    Submodule X.functionField (_root_.Derivation k X.functionField X.functionField) where
  carrier := {D | ∃ (U : X.Opens) (_ : Nonempty U)
    (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation),
      ν ∈ ℱ.sections U ∧ ν.toFunctionField k = D}
  zero_mem' := ⟨⊤, inferInstance, 0, Submodule.zero_mem _, Derivation.toFunctionField_zero k⟩
  add_mem' := by
    rintro _ _ ⟨U₁, hU₁, ν₁, hν₁, rfl⟩ ⟨U₂, hU₂, ν₂, hν₂, rfl⟩
    have hη₁ : genericPoint X ∈ U₁ :=
      ((genericPoint_spec X).mem_open_set_iff U₁.isOpen).mpr ⟨hU₁.some.1, trivial, hU₁.some.2⟩
    have hη₂ : genericPoint X ∈ U₂ :=
      ((genericPoint_spec X).mem_open_set_iff U₂.isOpen).mpr ⟨hU₂.some.1, trivial, hU₂.some.2⟩
    have hne : Nonempty (U₁ ⊓ U₂ : X.Opens) := ⟨⟨genericPoint X, hη₁, hη₂⟩⟩
    let _ := hne
    refine ⟨U₁ ⊓ U₂, hne,
      Derivation.restrictLE inf_le_left ν₁ + Derivation.restrictLE inf_le_right ν₂,
      Submodule.add_mem _ (ℱ.restrictLE_mem inf_le_left hν₁) (ℱ.restrictLE_mem inf_le_right hν₂),
      ?_⟩
    rw [Derivation.toFunctionField_add, Derivation.toFunctionField_restrictLE,
      Derivation.toFunctionField_restrictLE]
  smul_mem' := by
    rintro c _ ⟨U, hU, ν, hν, rfl⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
    have _ : Nonempty V := ⟨⟨genericPoint X, hxV⟩⟩
    have _ : IsFractionRing Γ(X, V) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X V hV
    obtain ⟨a, b, hb_mem, hdiv⟩ := IsFractionRing.div_surjective (A := Γ(X, V)) c
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
    have hVb_ne : Nonempty (X.basicOpen b) :=
      ((Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff b).not.mpr hb0)).to_subtype
    have hηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨hU.some.1, trivial, hU.some.2⟩
    have hηVb : genericPoint X ∈ X.basicOpen b :=
      ((genericPoint_spec X).mem_open_set_iff (X.basicOpen b).isOpen).mpr
        ⟨hVb_ne.some.1, trivial, hVb_ne.some.2⟩
    let W : X.Opens := U ⊓ X.basicOpen b
    have hηW : genericPoint X ∈ W := ⟨hηU, hηVb⟩
    have hW : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
    let _ := hW
    have _ : IsLocalization.Away b Γ(X, X.basicOpen b) := hV.isLocalization_basicOpen b
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit b (S := Γ(X, X.basicOpen b))
    let aW : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_right.trans (X.basicOpen_le b))).op a
    let uW : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_right : W ≤ _)).op (u⁻¹ : _)
    refine ⟨W, hW, (aW * uW) • Derivation.restrictLE inf_le_left ν,
      Submodule.smul_mem _ _ (ℱ.restrictLE_mem inf_le_left hν), ?_⟩
    rw [Derivation.toFunctionField_smul, Derivation.toFunctionField_restrictLE]
    congr 1
    have hb_germ : X.germToFunctionField W
        (X.presheaf.map (homOfLE (inf_le_right : W ≤ _)).op (u : _)) =
        X.germToFunctionField V b := by
      have hu' : (u : Γ(X, X.basicOpen b)) =
          X.presheaf.map (homOfLE (X.basicOpen_le b)).op b := hu
      rw [hu', Scheme.germToFunctionField]
      exact (X.presheaf.germ_res_apply (homOfLE (inf_le_right : W ≤ X.basicOpen b))
        (genericPoint X) hηW _).trans
        (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le b)) (genericPoint X) hηVb b)
    have ha_germ : X.germToFunctionField W aW = X.germToFunctionField V a :=
      X.presheaf.germ_res_apply (homOfLE (inf_le_right.trans (X.basicOpen_le b)))
        (genericPoint X) hηW a
    have hu_inv : X.germToFunctionField W uW * X.germToFunctionField V b = 1 := by
      rw [← hb_germ, ← map_mul, ← map_mul]
      change X.germToFunctionField W (X.presheaf.map (homOfLE (inf_le_right : W ≤ _)).op
        ((u⁻¹ : Γ(X, X.basicOpen b)ˣ) * (u : _))) = 1
      simp
    have hbg0 : X.germToFunctionField V b ≠ 0 := by
      intro h0; exact hb0 (X.germToFunctionField_injective V (h0.trans (map_zero _).symm))
    rw [← hdiv, map_mul, ha_germ]
    change X.germToFunctionField V a * X.germToFunctionField W uW =
      X.germToFunctionField V a / X.germToFunctionField V b
    rw [eq_div_iff hbg0, mul_assoc, hu_inv, mul_one]

/-- Membership in `genericFiber k ℱ` holds iff `D = ν.toFunctionField k` for some nonempty
open `U` and `ν ∈ ℱ.sections U`. -/
@[simp, grind =]
theorem mem_genericFiber_iff (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf}
    {D : _root_.Derivation k X.functionField X.functionField} :
    D ∈ genericFiber k ℱ ↔
      ∃ (U : X.Opens) (_ : Nonempty U)
        (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation),
        ν ∈ ℱ.sections U ∧ ν.toFunctionField k = D :=
  Iff.rfl

/-- `genericFiber k` is monotone. -/
theorem genericFiber_mono (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {ℱ₁ ℱ₂ : (X ↘ Spec (.of k)).TangentSubsheaf}
    (h : ℱ₁ ≤ ℱ₂) : genericFiber k ℱ₁ ≤ genericFiber k ℱ₂ := by
  rintro _ ⟨U, hU, ν, hν, rfl⟩
  exact ⟨U, hU, ν, h U hν, rfl⟩

/-- The generic fiber of `⊥` is `⊥`. -/
@[simp] theorem genericFiber_bot (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] :
    genericFiber k (⊥ : (X ↘ Spec (.of k)).TangentSubsheaf) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨U, hU, ν, hν, rfl⟩
  rw [mem_bot_iff] at hν
  rw [hν, Derivation.toFunctionField_zero]
  rfl

/-- On an integral `k`-scheme locally of finite type over `k`, the generic fiber of `⊤` is `⊤`. -/
@[simp] theorem genericFiber_top (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    genericFiber k (⊤ : (X ↘ Spec (.of k)).TangentSubsheaf) = ⊤ := by
  rw [eq_top_iff]
  intro D _
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have _ : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
  obtain ⟨r, hr0, ν, hν⟩ := exists_ne_zero_smul_eq_toFunctionField k hU D
  have hmem : X.germToFunctionField U r • D ∈
      genericFiber k (⊤ : (X ↘ Spec (.of k)).TangentSubsheaf) :=
    ⟨U, inferInstance, ν, mem_top ν, hν⟩
  have hr_ne : X.germToFunctionField U r ≠ 0 := fun h0 ↦
    hr0 (X.germToFunctionField_injective U (h0.trans (map_zero _).symm))
  simpa [hr_ne] using (genericFiber k (⊤ : (X ↘ Spec (.of k)).TangentSubsheaf)).smul_mem
    (X.germToFunctionField U r)⁻¹ hmem

/-- If `ℱ` is involutive, then `genericFiber k ℱ` is Lie-involutive. -/
theorem isInvolutive_genericFiber (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf}
    (hℱ : ℱ.IsInvolutive) : _root_.Derivation.IsInvolutive (genericFiber k ℱ) := by
  rw [_root_.Derivation.isInvolutive_iff]
  rintro _ h₁ _ h₂
  obtain ⟨U₁, hU₁, ν₁, hν₁, rfl⟩ := h₁
  obtain ⟨U₂, hU₂, ν₂, hν₂, rfl⟩ := h₂
  have hη₁ : genericPoint X ∈ U₁ :=
    ((genericPoint_spec X).mem_open_set_iff U₁.isOpen).mpr ⟨hU₁.some.1, trivial, hU₁.some.2⟩
  have hη₂ : genericPoint X ∈ U₂ :=
    ((genericPoint_spec X).mem_open_set_iff U₂.isOpen).mpr ⟨hU₂.some.1, trivial, hU₂.some.2⟩
  have hne : Nonempty (U₁ ⊓ U₂ : X.Opens) := ⟨⟨genericPoint X, hη₁, hη₂⟩⟩
  let _ := hne
  refine ⟨U₁ ⊓ U₂, hne,
    ⁅Derivation.restrictLE inf_le_left ν₁, Derivation.restrictLE inf_le_right ν₂⁆,
    hℱ (ℱ.restrictLE_mem inf_le_left hν₁) (ℱ.restrictLE_mem inf_le_right hν₂), ?_⟩
  rw [Derivation.toFunctionField_lie, Derivation.toFunctionField_restrictLE,
    Derivation.toFunctionField_restrictLE]

/-- If `ℱ` is `p`-closed, then `genericFiber k ℱ` is `p`-closed. -/
theorem isPClosed_genericFiber (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] (p : ℕ) [Fact p.Prime] [ExpChar X.functionField p]
    (hX : (p : Γ(X, ⊤)) = 0) {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf}
    (hℱ : ℱ.IsPClosed p hX) : _root_.Derivation.IsPClosed p (genericFiber k ℱ) := by
  rw [_root_.Derivation.isPClosed_iff]
  rintro _ ⟨U, hU, ν, hν, rfl⟩
  let _ := hU
  refine ⟨U, hU, ν.powChar p (Scheme.natCast_eq_zero_of_hom U.ι hX), hℱ hν, ?_⟩
  exact Derivation.toFunctionField_powChar k p (Scheme.natCast_eq_zero_of_hom U.ι hX) ν

/-- The saturated tangent subsheaf attached to a `X.functionField`-subspace
`F ≤ Derivation k X.functionField X.functionField` on an integral `k`-scheme `X`. -/
@[expose] noncomputable def ofGenericSubspace (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X]
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField)) :
    (X ↘ Spec (.of k)).TangentSubsheaf where
  sections U :=
    { carrier := {ν | ∀ _ : Nonempty U, ν.toFunctionField k ∈ F}
      zero_mem' := fun hU ↦ by
        let _ := hU; rw [Derivation.toFunctionField_zero]; exact F.zero_mem
      add_mem' := fun {ν₁ ν₂} h₁ h₂ hU ↦ by
        let _ := hU; rw [Derivation.toFunctionField_add]; exact F.add_mem (h₁ hU) (h₂ hU)
      smul_mem' := fun r {ν} hν hU ↦ by
        let _ := hU; rw [Derivation.toFunctionField_smul]; exact F.smul_mem _ (hν hU) }
  restrictLE_mem' {U V} hVU {ν} hν hV := by
    let _ := hV
    have hU : Nonempty U := ⟨⟨hV.some.1, hVU hV.some.2⟩⟩
    let _ := hU
    rw [Derivation.toFunctionField_restrictLE]
    exact hν hU
  mem_of_sSup_eq' {U T} hTU hcov {ν} h hU := by
    let _ := hU
    have hxU : hU.some.1 ∈ sSup T := hcov.symm ▸ hU.some.2
    obtain ⟨V, hVT, hxV⟩ := Opens.mem_sSup.mp hxU
    have hV : Nonempty V := ⟨⟨hU.some.1, hxV⟩⟩
    let _ := hV
    have hmem := h V hVT (hTU V hVT) hV
    rwa [Derivation.toFunctionField_restrictLE] at hmem

/-- Membership in `(ofGenericSubspace k F).sections U` holds iff `ν.toFunctionField k ∈ F`
whenever `U` is nonempty. -/
@[simp, grind =]
theorem mem_ofGenericSubspace_iff (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X]
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField))
    {U : X.Opens} {ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation} :
    ν ∈ (ofGenericSubspace k F).sections U ↔ ∀ _ : Nonempty U, ν.toFunctionField k ∈ F :=
  Iff.rfl

/-- Every `ofGenericSubspace k F` is saturated. -/
theorem isSaturated_ofGenericSubspace (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X]
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField)) :
    (ofGenericSubspace k F).IsSaturated := by
  rw [isSaturated_iff_of_isIntegral]
  intro U r hr ν hν hU
  let _ := hU
  have hmem := (mem_ofGenericSubspace_iff k F).mp hν hU
  rw [Derivation.toFunctionField_smul] at hmem
  have hr0 : X.germToFunctionField U r ≠ 0 := fun h0 ↦
    hr (X.germToFunctionField_injective U (h0.trans (map_zero _).symm))
  simpa [hr0] using F.smul_mem (X.germToFunctionField U r)⁻¹ hmem

/-- Over an integral `k`-scheme locally of finite type over `k`, every `ofGenericSubspace k F`
is quasi-coherent. -/
theorem isQuasicoherent_ofGenericSubspace (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField)) :
    (ofGenericSubspace k F).IsQuasicoherent := by
  intro U hU r μ hμ
  by_cases hr : r = 0
  · subst hr
    have hbot : X.basicOpen (0 : Γ(X, U)) = ⊥ := (basicOpen_eq_bot_iff (0 : Γ(X, U))).mpr rfl
    have _ : Subsingleton ((X.basicOpen (0 : Γ(X, U))).ι ≫ (X ↘ Spec (.of k))).TangentDerivation :=
      Derivation.subsingleton_of_eq_bot hbot
    exact ⟨0, 0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
  · have hne : Nonempty (X.basicOpen r) :=
      ((Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff r).not.mpr hr)).to_subtype
    have hUne : Nonempty U := ⟨⟨hne.some.1, X.basicOpen_le r hne.some.2⟩⟩
    let _ := hne; let _ := hUne
    let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    let _ : Algebra k Γ(X, X.basicOpen r) :=
      ((X.baseRingToStructurePresheaf k).app (op (X.basicOpen r))).hom.toAlgebra
    let _ : Algebra Γ(X, U) Γ(X, X.basicOpen r) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    have _ : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen r) := .of_algebraMap_eq fun c ↦ by
      change ((X.baseRingToStructurePresheaf k).app (op (X.basicOpen r))) c =
        X.presheaf.map (homOfLE (X.basicOpen_le r)).op
          (((X.baseRingToStructurePresheaf k).app (op U)) c)
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE, ← CommRingCat.comp_apply,
        Category.assoc]
      erw [Scheme.Hom.appLE_map]
    have _ : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_isAffineOpen k hU
    have _ : IsLocalization.Away r Γ(X, X.basicOpen r) := hU.isLocalization_basicOpen r
    have hinj : Function.Injective (algebraMap Γ(X, U) Γ(X, X.basicOpen r)) := by
      refine Function.Injective.of_comp (f := X.germToFunctionField (X.basicOpen r)) ?_
      intro a b hab
      apply X.germToFunctionField_injective U
      rwa [← X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le r)) (genericPoint X) _ a,
        ← X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le r)) (genericPoint X) _ b]
    let Dr := Derivation.affineEquiv k (hU.basicOpen r) μ
    obtain ⟨⟨rn, n, rfl⟩, D₀, hD₀⟩ :=
      exists_derivation_of_isLocalization k (.powers r) hinj Dr
    let ν := (Derivation.affineEquiv k hU).symm D₀
    have hrest : Derivation.restrictLE (X.basicOpen_le r) ν =
        X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ := by
      refine Derivation.ext_evalOpen_self_of_isAffineOpen (hU.basicOpen r) fun a ↦ ?_
      have hloc := hU.isLocalization_basicOpen r
      have h1 : ∀ x y : Γ(X, X.basicOpen r),
          (Derivation.restrictLE (X.basicOpen_le r) ν).evalOpen le_rfl (x * y) =
            x • (Derivation.restrictLE (X.basicOpen_le r) ν).evalOpen le_rfl y +
              y • (Derivation.restrictLE (X.basicOpen_le r) ν).evalOpen le_rfl x :=
        fun x y ↦ by rw [Derivation.evalOpen_mul, add_comm, smul_eq_mul, smul_eq_mul]; ring
      have h2 : ∀ x y : Γ(X, X.basicOpen r),
          (X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ).evalOpen le_rfl (x * y) =
            x • (X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ).evalOpen le_rfl y +
              y • (X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ).evalOpen le_rfl x :=
        fun x y ↦ by rw [Derivation.evalOpen_mul, add_comm, smul_eq_mul, smul_eq_mul]; ring
      refine congrFun (IsLocalization.eq_of_leibniz (.powers r) h1 h2 fun c ↦ ?_) a
      change (Derivation.restrictLE (X.basicOpen_le r) ν).evalOpen le_rfl
          (X.presheaf.map (homOfLE (X.basicOpen_le r)).op c) =
        (X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n) • μ).evalOpen le_rfl
          (X.presheaf.map (homOfLE (X.basicOpen_le r)).op c)
      rw [Derivation.evalOpen_restrictLE, ← ν.evalOpen_map (X.basicOpen_le r) le_rfl c,
        Derivation.evalOpen_affineEquiv_symm, Derivation.smul_evalOpen,
        Subsingleton.elim (homOfLE (le_rfl : X.basicOpen r ≤ X.basicOpen r)) (𝟙 _), op_id,
        X.presheaf.map_id, CommRingCat.id_apply]
      exact (hD₀ c).trans (congrArg _ (Derivation.affineEquiv_apply k (hU.basicOpen r) μ _))
    refine ⟨n, ν, (mem_ofGenericSubspace_iff k F).mpr fun _ ↦ ?_, hrest⟩
    have hμF := (mem_ofGenericSubspace_iff k F).mp hμ hne
    have htf : ν.toFunctionField k =
        X.germToFunctionField U (r ^ n) • μ.toFunctionField k := by
      have hres_tf := congrArg (Derivation.toFunctionField k) hrest
      rw [Derivation.toFunctionField_restrictLE, Derivation.toFunctionField_smul] at hres_tf
      have hg : X.germToFunctionField (X.basicOpen r)
          (X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n)) =
          X.germToFunctionField U (r ^ n) :=
        X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le r)) (genericPoint X) _ (r ^ n)
      rwa [hg] at hres_tf
    rw [htf]
    exact F.smul_mem _ hμF

/-- Recovering `F` from `ofGenericSubspace k F` via `genericFiber k`. -/
@[simp] theorem genericFiber_ofGenericSubspace (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField)) :
    genericFiber k (ofGenericSubspace k F) = F := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨U, hU, ν, hν, rfl⟩
    exact (mem_ofGenericSubspace_iff k F).mp hν hU
  · intro D hD
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
    have _ : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
    obtain ⟨r, hr0, ν, hν⟩ := exists_ne_zero_smul_eq_toFunctionField k hU D
    have hr_ne : X.germToFunctionField U r ≠ 0 := fun h0 ↦
      hr0 (X.germToFunctionField_injective U (h0.trans (map_zero _).symm))
    have hνmem : ν ∈ (ofGenericSubspace k F).sections U :=
      (mem_ofGenericSubspace_iff k F).mpr fun _ ↦ hν ▸ F.smul_mem _ hD
    have hmem : X.germToFunctionField U r • D ∈ genericFiber k (ofGenericSubspace k F) :=
      ⟨U, inferInstance, ν, hνmem, hν⟩
    simpa [hr_ne] using (genericFiber k (ofGenericSubspace k F)).smul_mem
      (X.germToFunctionField U r)⁻¹ hmem

/-- Recovering a quasi-coherent saturated tangent subsheaf `ℱ` from its generic fiber. -/
theorem ofGenericSubspace_genericFiber (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf}
    (hq : ℱ.IsQuasicoherent) (hs : ℱ.IsSaturated) :
    ofGenericSubspace k (genericFiber k ℱ) = ℱ := by
  refine le_antisymm ?_ (fun U ν hν ↦ (mem_ofGenericSubspace_iff k (genericFiber k ℱ)).mpr
    fun hU ↦ ⟨U, hU, ν, hν, rfl⟩)
  intro U' ν' hν'
  rw [mem_sections_iff_forall_isAffineOpen]
  intro U hU hUU'
  by_cases hUne : Nonempty U
  · let _ := hUne
    have _ : Nonempty U' := ⟨⟨hUne.some.1, hUU' hUne.some.2⟩⟩
    obtain ⟨W, hWne, η, hη, hη_eq⟩ :=
      (mem_genericFiber_iff k).mp ((mem_ofGenericSubspace_iff k _).mp
        ((ofGenericSubspace k (genericFiber k ℱ)).restrictLE_mem hUU' hν') hUne)
    let ν := Derivation.restrictLE hUU' ν'
    have hηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨hUne.some.1, trivial, hUne.some.2⟩
    have hηW : genericPoint X ∈ W :=
      ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨hWne.some.1, trivial, hWne.some.2⟩
    obtain ⟨r, hrW, hxr⟩ := hU.exists_basicOpen_le ⟨genericPoint X, hηW⟩ hηU
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; rw [basicOpen_zero] at hxr; exact hxr
    have hne_r : Nonempty (X.basicOpen r) := ⟨⟨genericPoint X, hxr⟩⟩
    let _ := hne_r
    have h_eq_r : Derivation.restrictLE (X.basicOpen_le r) ν =
        Derivation.restrictLE hrW η := by
      apply Derivation.toFunctionField_injective k
      calc
        (Derivation.restrictLE (X.basicOpen_le r) ν).toFunctionField k
          = ν.toFunctionField k := Derivation.toFunctionField_restrictLE k (X.basicOpen_le r) ν
        _ = η.toFunctionField k := hη_eq.symm
        _ = (Derivation.restrictLE hrW η).toFunctionField k :=
          (Derivation.toFunctionField_restrictLE k hrW η).symm
    have hmem_r : Derivation.restrictLE (X.basicOpen_le r) ν ∈ ℱ.sections (X.basicOpen r) := by
      rw [h_eq_r]; exact ℱ.restrictLE_mem _ hη
    obtain ⟨n, ν₁, hν₁, hν₁_eq⟩ := hq hU r hmem_r
    have h_eq_U : r ^ n • ν = ν₁ := by
      apply Derivation.toFunctionField_injective k
      have hres_tf := congrArg (Derivation.toFunctionField k) hν₁_eq
      rw [Derivation.toFunctionField_restrictLE, Derivation.toFunctionField_smul,
        Derivation.toFunctionField_restrictLE] at hres_tf
      have hg : X.germToFunctionField (X.basicOpen r)
          (X.presheaf.map (homOfLE (X.basicOpen_le r)).op (r ^ n)) =
          X.germToFunctionField U (r ^ n) :=
        X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le r)) (genericPoint X) hxr (r ^ n)
      rw [hg, ← Derivation.toFunctionField_smul] at hres_tf
      exact hres_tf.symm
    exact (isSaturated_iff_of_isIntegral.mp hs) U (r ^ n) (pow_ne_zero n hr0) ν (h_eq_U ▸ hν₁)
  · obtain rfl : U = ⊥ :=
      Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hUne ⟨⟨x, hx⟩⟩)
    have _ : Subsingleton ((⊥ : X.Opens).ι ≫ (X ↘ Spec (.of k))).TangentDerivation :=
      Derivation.subsingleton_of_eq_bot rfl
    rw [Subsingleton.elim (Derivation.restrictLE hUU' ν') 0]
    exact (ℱ.sections ⊥).zero_mem

/-- Order isomorphism between quasi-coherent saturated tangent subsheaves on an integral `k`-scheme
locally of finite type over `k` and `X.functionField`-subspaces of
`Derivation k X.functionField X.functionField`. -/
noncomputable def saturatedOrderIsoGenericFiber (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf // ℱ.IsQuasicoherent ∧ ℱ.IsSaturated} ≃o
      Submodule X.functionField (_root_.Derivation k X.functionField X.functionField) where
  toFun ℱ := genericFiber k ℱ.1
  invFun F := ⟨ofGenericSubspace k F, isQuasicoherent_ofGenericSubspace k F,
    isSaturated_ofGenericSubspace k F⟩
  left_inv ℱ := Subtype.ext (ofGenericSubspace_genericFiber k ℱ.2.1 ℱ.2.2)
  right_inv F := genericFiber_ofGenericSubspace k F
  map_rel_iff' {ℱ₁ ℱ₂} := by
    refine ⟨fun h U ν hν ↦ ?_, fun h ↦ genericFiber_mono k h⟩
    have hle : ofGenericSubspace k (genericFiber k ℱ₁.1) ≤
        ofGenericSubspace k (genericFiber k ℱ₂.1) := by
      intro V μ hμ hV
      exact h ((mem_ofGenericSubspace_iff k _).mp hμ hV)
    rw [ofGenericSubspace_genericFiber k (ℱ := ℱ₁.1) ℱ₁.2.1 ℱ₁.2.2,
      ofGenericSubspace_genericFiber k (ℱ := ℱ₂.1) ℱ₂.2.1 ℱ₂.2.2] at hle
    exact hle U hν

/-- Equivalence between involutivity of `ofGenericSubspace k F` and involutivity of `F`. -/
theorem isInvolutive_ofGenericSubspace_iff (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField)) :
    (ofGenericSubspace k F).IsInvolutive ↔ _root_.Derivation.IsInvolutive F := by
  refine ⟨fun h ↦ ?_, fun h U ν₁ ν₂ h₁ h₂ hU ↦ ?_⟩
  · simpa [genericFiber_ofGenericSubspace] using isInvolutive_genericFiber k h
  · let _ := hU
    rw [Derivation.toFunctionField_lie]
    exact (_root_.Derivation.isInvolutive_iff.mp h) (h₁ hU) (h₂ hU)

/-- Equivalence between `p`-closedness of `ofGenericSubspace k F` and `p`-closedness of `F`. -/
theorem isPClosed_ofGenericSubspace_iff (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (p : ℕ) [Fact p.Prime] [ExpChar X.functionField p] (hX : (p : Γ(X, ⊤)) = 0)
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField)) :
    (ofGenericSubspace k F).IsPClosed p hX ↔ _root_.Derivation.IsPClosed p F := by
  refine ⟨fun h ↦ ?_, fun h U ν hν hU ↦ ?_⟩
  · simpa [genericFiber_ofGenericSubspace] using isPClosed_genericFiber k p hX h
  · let _ := hU
    rw [Derivation.toFunctionField_powChar]
    exact (_root_.Derivation.isPClosed_iff p |>.mp h) (hν hU)

/-- `ofGenericSubspace k F` is a foliation iff `F` is Lie-involutive. -/
theorem isFoliation_ofGenericSubspace_iff (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (F : Submodule X.functionField (_root_.Derivation k X.functionField X.functionField)) :
    (ofGenericSubspace k F).IsFoliation ↔ _root_.Derivation.IsInvolutive F := by
  rw [isFoliation_iff, isInvolutive_ofGenericSubspace_iff]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨isQuasicoherent_ofGenericSubspace k F, isSaturated_ofGenericSubspace k F, h⟩⟩

/-- On an integral `k`-scheme locally of finite type over `k`, the generic tangent space
`Derivation k X.functionField X.functionField` is finite-dimensional over `X.functionField`. -/
instance instFiniteDimensionalDerivationFunctionField (k : Type u) [CommRing k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    FiniteDimensional X.functionField (_root_.Derivation k X.functionField X.functionField) :=
  have _ : Algebra.EssFiniteType k X.functionField := essFiniteType_functionField k
  Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation k X.functionField)

/-- The **rank** of a tangent subsheaf `ℱ` on an integral `k`-scheme `X`, defined as
`Module.finrank X.functionField (genericFiber k ℱ)`. -/
@[expose] noncomputable def rank (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) : ℕ :=
  Module.finrank X.functionField (genericFiber k ℱ)

/-- Definitional unfolding of `TangentSubsheaf.rank`. -/
theorem rank_def (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) :
    ℱ.rank k = Module.finrank X.functionField (genericFiber k ℱ) := rfl

/-- The rank of `⊥` is `0`. -/
@[simp] theorem rank_bot (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] :
    (⊥ : (X ↘ Spec (.of k)).TangentSubsheaf).rank k = 0 := by
  rw [rank_def, genericFiber_bot, finrank_bot]

/-- Rank is monotone with respect to inclusion of tangent subsheaves when `X` is locally of
finite type over `k`. -/
theorem rank_mono (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {ℱ₁ ℱ₂ : (X ↘ Spec (.of k)).TangentSubsheaf} (h : ℱ₁ ≤ ℱ₂) :
    ℱ₁.rank k ≤ ℱ₂.rank k :=
  Submodule.finrank_mono (genericFiber_mono k h)

/-- A quasi-coherent saturated tangent subsheaf `ℱ` has rank `0` iff `ℱ = ⊥`. -/
theorem rank_eq_zero_iff (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf} (hq : ℱ.IsQuasicoherent) (hs : ℱ.IsSaturated) :
    ℱ.rank k = 0 ↔ ℱ = ⊥ := by
  rw [rank_def, Submodule.finrank_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ genericFiber_bot k⟩
  rw [← ofGenericSubspace_genericFiber k hq hs, h, ← genericFiber_bot k]
  exact ofGenericSubspace_genericFiber k isQuasicoherent_bot isSaturated_bot

end GenericFiber

end TangentSubsheaf

end Scheme.Hom

end AlgebraicGeometry
