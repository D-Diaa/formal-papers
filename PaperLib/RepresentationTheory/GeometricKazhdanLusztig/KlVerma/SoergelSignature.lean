/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Sylvester Signature and Continuity of Real Bilinear Forms

This file develops Sylvester signature and continuous-family invariance for real bilinear
forms:

* `SoergelKV.signature`: Sylvester signature `sigPos - sigNeg` of a real bilinear form.
* Invariance under positive scaling (`signature_smul_pos`) and isometries (`signature_congr`),
  characterization of definite forms (`signature_eq_finrank_iff_posDef`,
  `signature_eq_neg_finrank_iff_negDef`), vanishing on forms with half-dimensional totally isotropic
  subspaces (`signature_eq_zero_of_totally_isotropic`), additivity over orthogonal splittings
  (`signature_add_of_isCompl_ortho`, `signature_prodBilinForm`), and hyperbolic forms
  (`signature_hyperbolicBilinForm`).
* Openness of positive definiteness and nondegeneracy along continuous families
  (`eventually_posDef_of_posDef`, `eventually_nondegenerate_and_signature_eq`), and constancy of
  signature along continuous nondegenerate paths on `[0, 1]`
  (`signature_const_of_continuous_nondegenerate`).
-/

public section

namespace SoergelKV

open Module
open LinearMap (BilinForm)
open scoped Topology

universe u v

section Signature

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {E' : Type v} [AddCommGroup E'] [Module ℝ E']

/-- The Sylvester signature `sigPos - sigNeg` of a real bilinear form. -/
@[expose]
noncomputable def signature (B : BilinForm ℝ E) : ℤ :=
  (sigPos B.toQuadraticMap : ℤ) - (sigNeg B.toQuadraticMap : ℤ)

/-- A symmetric bilinear form with trivial kernel is nondegenerate. -/
theorem nondegenerate_of_ker_eq_bot {B : BilinForm ℝ E} (hB : ∀ x y, B x y = B y x)
    (hker : LinearMap.ker B = ⊥) : B.Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have : x ∈ LinearMap.ker B := by rw [LinearMap.mem_ker]; ext y; exact hx y
    rwa [hker, Submodule.mem_bot] at this
  · have : x ∈ LinearMap.ker B := by rw [LinearMap.mem_ker]; ext y; rw [hB]; exact hx y
    rwa [hker, Submodule.mem_bot] at this

/-- Nonzero scalar multiples preserve nondegeneracy. -/
theorem nondegenerate_smul {B : BilinForm ℝ E} (hnd : B.Nondegenerate) {c : ℝ} (hc : c ≠ 0) :
    (c • B).Nondegenerate :=
  ⟨fun x hx ↦ hnd.1 x fun y ↦ (mul_eq_zero.mp (hx y)).resolve_left hc,
   fun x hx ↦ hnd.2 x fun y ↦ (mul_eq_zero.mp (hx y)).resolve_left hc⟩

/-- For symmetric `B`, the radical of `B.toQuadraticMap` is `LinearMap.ker B`. -/
theorem radical_toQuadraticMap_eq_ker {B : BilinForm ℝ E} (hB : ∀ x y, B x y = B y x) :
    B.toQuadraticMap.radical = LinearMap.ker B := by
  have _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.BilinMap.polarBilin_toQuadraticMap]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.ext_iff,
    LinearMap.zero_apply]
  refine ⟨fun hx y ↦ ?_, fun hx y ↦ by rw [hx y, hB y x, hx y, add_zero]⟩
  have hxy := hx y; rw [hB y x] at hxy; linarith

theorem sigPos_add_sigNeg_eq_finrank [FiniteDimensional ℝ E] {B : BilinForm ℝ E}
    (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) :
    sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ E := by
  have hrad := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  rwa [radical_toQuadraticMap_eq_ker hB, hnd.ker_eq_bot, finrank_bot, add_zero] at hrad

@[simp]
theorem signature_neg (B : BilinForm ℝ E) : signature (-B) = -signature B := by
  simp only [signature, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg, sigNeg_neg]; omega

theorem signature_eq_zero_of_finrank_zero (B : BilinForm ℝ E)
    (h0 : Module.finrank ℝ E = 0) : signature B = 0 := by
  have hp := sigPos_le_finrank B.toQuadraticMap
  have hq : sigNeg B.toQuadraticMap ≤ Module.finrank ℝ E := by
    rw [← sigPos_neg]; exact sigPos_le_finrank (-B.toQuadraticMap)
  simp only [signature]; omega

private theorem posDef_smul_pos_iff {Q : QuadraticForm ℝ E} {c : ℝ} (hc : 0 < c)
    {U : Submodule ℝ E} : ((c • Q).restrict U).PosDef ↔ (Q.restrict U).PosDef := by
  constructor <;> intro h x hx
  · exact (mul_pos_iff_of_pos_left hc).mp (by simpa [QuadraticMap.restrict_apply] using h x hx)
  · simpa [QuadraticMap.restrict_apply] using mul_pos hc (h x hx)

theorem sigPos_smul_pos [FiniteDimensional ℝ E] (B : BilinForm ℝ E) {c : ℝ} (hc : 0 < c) :
    sigPos (c • B).toQuadraticMap = sigPos B.toQuadraticMap := by
  rw [LinearMap.BilinMap.toQuadraticMap_smul]
  apply le_antisymm
  · obtain ⟨U, hU, hP⟩ := exists_finrank_eq_sigPos_and_posDef (c • B.toQuadraticMap)
    exact hU ▸ le_sigPos_of_posDef B.toQuadraticMap ((posDef_smul_pos_iff hc).mp hP)
  · obtain ⟨U, hU, hP⟩ := exists_finrank_eq_sigPos_and_posDef B.toQuadraticMap
    exact hU ▸ le_sigPos_of_posDef (c • B.toQuadraticMap) ((posDef_smul_pos_iff hc).mpr hP)

theorem signature_smul_pos [FiniteDimensional ℝ E] (B : BilinForm ℝ E) {c : ℝ} (hc : 0 < c) :
    signature (c • B) = signature B := by
  have hneg' : sigNeg (c • B).toQuadraticMap = sigNeg B.toQuadraticMap := by
    rw [← sigPos_neg, ← sigPos_neg, ← LinearMap.BilinMap.toQuadraticMap_neg,
      ← LinearMap.BilinMap.toQuadraticMap_neg, show -(c • B) = c • (-B) by simp]
    exact sigPos_smul_pos (-B) hc
  simp only [signature, sigPos_smul_pos B hc, hneg']

theorem signature_congr {B : BilinForm ℝ E} {B' : BilinForm ℝ E'} (e : E ≃ₗ[ℝ] E')
    (he : ∀ x y, B' (e x) (e y) = B x y) : signature B = signature B' := by
  have heq : QuadraticMap.Equivalent B.toQuadraticMap B'.toQuadraticMap :=
    ⟨{ toLinearEquiv := e
       map_app' := fun x ↦ by simpa [LinearMap.BilinMap.toQuadraticMap_apply] using he x x }⟩
  simp only [signature, heq.sigPos_eq, heq.sigNeg_eq]

theorem nondegenerate_congr {B : BilinForm ℝ E} {B' : BilinForm ℝ E'} (e : E ≃ₗ[ℝ] E')
    (he : ∀ x y, B' (e x) (e y) = B x y) : B.Nondegenerate ↔ B'.Nondegenerate := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun h ↦ ⟨fun x hx ↦ e.injective ?_, fun x hx ↦ e.injective ?_⟩⟩
  · obtain ⟨u, rfl⟩ := e.surjective x
    simp [h.1 u fun v ↦ by rw [← he u v]; exact hx (e v)]
  · obtain ⟨u, rfl⟩ := e.surjective x
    simp [h.2 u fun v ↦ by rw [← he v u]; exact hx (e v)]
  · rw [map_zero]; refine h.1 (e x) fun y ↦ ?_
    obtain ⟨v, rfl⟩ := e.surjective y; rw [he x v]; exact hx v
  · rw [map_zero]; refine h.2 (e x) fun y ↦ ?_
    obtain ⟨v, rfl⟩ := e.surjective y; rw [he v x]; exact hx v

theorem signature_eq_finrank_iff_posDef [FiniteDimensional ℝ E] {B : BilinForm ℝ E}
    (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) :
    signature B = (Module.finrank ℝ E : ℤ) ↔ ∀ x : E, x ≠ 0 → 0 < B x x := by
  have hsum := sigPos_add_sigNeg_eq_finrank hB hnd
  constructor
  · intro hsig x hx
    have hpos : sigPos B.toQuadraticMap = Module.finrank ℝ E := by
      simp only [signature] at hsig; omega
    obtain ⟨U, hUdim, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef B.toQuadraticMap
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (hpos ▸ hUdim)
    have hgt := hUpos ⟨x, hUtop ▸ Submodule.mem_top⟩ (by simpa using hx)
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using hgt
  · intro hpos
    have htop : (B.toQuadraticMap.restrict (⊤ : Submodule ℝ E)).PosDef := fun x hx ↦ by
      simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
        hpos x (by simpa using hx)
    have hle : Module.finrank ℝ E ≤ sigPos B.toQuadraticMap := by
      simpa [finrank_top] using le_sigPos_of_posDef B.toQuadraticMap htop
    have hle' := sigPos_le_finrank B.toQuadraticMap
    simp only [signature]; omega

theorem signature_eq_neg_finrank_iff_negDef [FiniteDimensional ℝ E] {B : BilinForm ℝ E}
    (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) :
    signature B = -(Module.finrank ℝ E : ℤ) ↔ ∀ x : E, x ≠ 0 → B x x < 0 := by
  have hnd' : (-B).Nondegenerate := by
    rw [show -B = (-1 : ℝ) • B by simp]; exact nondegenerate_smul hnd (by norm_num)
  have hiff := signature_eq_finrank_iff_posDef (fun x y ↦ by simp [hB x y]) hnd'
  rw [signature_neg] at hiff
  refine ⟨fun h x hx ↦ ?_, fun hneg ↦ ?_⟩
  · have hp := hiff.mp (by omega) x hx; simp only [LinearMap.neg_apply, neg_pos] at hp; exact hp
  · have h := hiff.mpr fun x hx ↦ by simp only [LinearMap.neg_apply, neg_pos]; exact hneg x hx
    omega

theorem signature_eq_zero_of_totally_isotropic [FiniteDimensional ℝ E] {B : BilinForm ℝ E}
    (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) {W : Submodule ℝ E}
    (hiso : ∀ x ∈ W, B x x = 0) (hdim : 2 * Module.finrank ℝ W = Module.finrank ℝ E) :
    signature B = 0 := by
  have hsum := sigPos_add_sigNeg_eq_finrank hB hnd
  have hle1 : sigPos B.toQuadraticMap + Module.finrank ℝ W ≤ Module.finrank ℝ E :=
    QuadraticForm.sigPos_add_finrank_le_of_nonpos fun x hx ↦ by
      simp [LinearMap.BilinMap.toQuadraticMap_apply, hiso x hx]
  have hle2 : sigNeg B.toQuadraticMap + Module.finrank ℝ W ≤ Module.finrank ℝ E := by
    rw [← sigPos_neg]
    exact QuadraticForm.sigPos_add_finrank_le_of_nonpos fun x hx ↦ by
      simp [LinearMap.BilinMap.toQuadraticMap_apply, hiso x hx]
  simp only [signature]; omega

private theorem posDef_sup_of_ortho {B : BilinForm ℝ E} (hB : ∀ x y, B x y = B y x)
    {U W : Submodule ℝ E} (hortho : ∀ u ∈ U, ∀ w ∈ W, B u w = 0)
    {Up : Submodule ℝ U} {Wp : Submodule ℝ W}
    (hUp : ((B.restrict U).toQuadraticMap.restrict Up).PosDef)
    (hWp : ((B.restrict W).toQuadraticMap.restrict Wp).PosDef) :
    (B.toQuadraticMap.restrict (Up.map U.subtype ⊔ Wp.map W.subtype)).PosDef := by
  intro ⟨z, hz⟩ hz0
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
  obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
  have hval : B ((u' : E) + (w' : E)) ((u' : E) + (w' : E)) = B u' u' + B w' w' := by
    simp only [map_add, LinearMap.add_apply, hortho u' u'.2 w' w'.2, hB w' u', add_zero, zero_add]
  change 0 < B ((u' : E) + (w' : E)) ((u' : E) + (w' : E))
  rw [hval]
  have hne : (u' : E) + (w' : E) ≠ 0 := by simpa using hz0
  by_cases hu0 : u' = 0
  · subst hu0
    have hw0 : w' ≠ 0 := fun h ↦ hne (by simp [h])
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
      hWp ⟨w', hw'⟩ (by simpa using hw0)
  · have hgtu : 0 < B u' u' := by
      simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
        hUp ⟨u', hu'⟩ (by simpa using hu0)
    by_cases hw0 : w' = 0
    · subst hw0; simpa using hgtu
    · have hgtw : 0 < B w' w' := by
        simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
          hWp ⟨w', hw'⟩ (by simpa using hw0)
      linarith

theorem nondegenerate_restrict_of_isCompl_ortho {B : BilinForm ℝ E} (hB : ∀ x y, B x y = B y x)
    (hnd : B.Nondegenerate) {U W : Submodule ℝ E} (hcompl : IsCompl U W)
    (hortho : ∀ u ∈ U, ∀ w ∈ W, B u w = 0) : (B.restrict U).Nondegenerate := by
  refine B.nondegenerate_restrict_of_disjoint_orthogonal (fun x y h ↦ by rwa [hB])
    (Submodule.disjoint_def.mpr fun u huU huO ↦ hnd.1 u fun z ↦ ?_)
  obtain ⟨u', hu', w', hw', rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : z ∈ U ⊔ W)
  rw [map_add, hB u u', huO u' hu', hortho u huU w' hw', add_zero]

theorem signature_add_of_isCompl_ortho [FiniteDimensional ℝ E] {B : BilinForm ℝ E}
    (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) {U W : Submodule ℝ E}
    (hcompl : IsCompl U W) (hortho : ∀ u ∈ U, ∀ w ∈ W, B u w = 0) :
    signature B = signature (B.restrict U) + signature (B.restrict W) := by
  have hortho' : ∀ w ∈ W, ∀ u ∈ U, B w u = 0 := fun w hw u hu ↦ by rw [hB, hortho u hu w hw]
  have hndU := nondegenerate_restrict_of_isCompl_ortho hB hnd hcompl hortho
  have hndW := nondegenerate_restrict_of_isCompl_ortho hB hnd hcompl.symm hortho'
  have hsig_le : ∀ (B' : BilinForm ℝ E), (∀ x y, B' x y = B' y x) →
      (∀ u ∈ U, ∀ w ∈ W, B' u w = 0) →
      sigPos (B'.restrict U).toQuadraticMap + sigPos (B'.restrict W).toQuadraticMap ≤
        sigPos B'.toQuadraticMap := by
    intro B' hB' hO'
    obtain ⟨Up, hUpd, hUpp⟩ := exists_finrank_eq_sigPos_and_posDef (B'.restrict U).toQuadraticMap
    obtain ⟨Wp, hWpd, hWpp⟩ := exists_finrank_eq_sigPos_and_posDef (B'.restrict W).toQuadraticMap
    have hdisj : Disjoint (Up.map U.subtype) (Wp.map W.subtype) :=
      hcompl.disjoint.mono (Submodule.map_subtype_le U Up) (Submodule.map_subtype_le W Wp)
    have hle := le_sigPos_of_posDef B'.toQuadraticMap (posDef_sup_of_ortho hB' hO' hUpp hWpp)
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq (Up.map U.subtype) (Wp.map W.subtype)
    rw [hdisj.eq_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
      Submodule.finrank_map_subtype_eq, hUpd, hWpd] at hfin
    omega
  have hpos_le := hsig_le B hB hortho
  have hneg_le : sigNeg (B.restrict U).toQuadraticMap + sigNeg (B.restrict W).toQuadraticMap ≤
      sigNeg B.toQuadraticMap := by
    have h1 := hsig_le (-B) (fun x y ↦ by simp [hB x y])
      (fun u hu w hw ↦ by simp [hortho u hu w hw])
    rw [show (-B).restrict U = -(B.restrict U) from rfl,
      show (-B).restrict W = -(B.restrict W) from rfl] at h1
    simpa [LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg] using h1
  have hsumE := sigPos_add_sigNeg_eq_finrank hB hnd
  have hsumU := sigPos_add_sigNeg_eq_finrank (fun x y : U ↦ hB x y) hndU
  have hsumW := sigPos_add_sigNeg_eq_finrank (fun x y : W ↦ hB x y) hndW
  have hdim := Submodule.finrank_add_eq_of_isCompl hcompl
  simp only [signature]; omega

/-- Orthogonal direct sum of two bilinear forms on `E × E'`. -/
@[expose]
def prodBilinForm (B₁ : BilinForm ℝ E) (B₂ : BilinForm ℝ E') : BilinForm ℝ (E × E') :=
  LinearMap.mk₂ ℝ (fun x y ↦ B₁ x.1 y.1 + B₂ x.2 y.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

@[simp] theorem prodBilinForm_apply (B₁ : BilinForm ℝ E) (B₂ : BilinForm ℝ E') (x y : E × E') :
    prodBilinForm B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 := rfl

theorem prodBilinForm_nondegenerate {B₁ : BilinForm ℝ E} {B₂ : BilinForm ℝ E'}
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) : (prodBilinForm B₁ B₂).Nondegenerate :=
  ⟨fun x hx ↦ Prod.ext (h₁.1 x.1 fun y ↦ by simpa using hx (y, 0))
      (h₂.1 x.2 fun y ↦ by simpa using hx (0, y)),
   fun x hx ↦ Prod.ext (h₁.2 x.1 fun y ↦ by simpa using hx (y, 0))
      (h₂.2 x.2 fun y ↦ by simpa using hx (0, y))⟩

theorem signature_prodBilinForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {B₁ : BilinForm ℝ E} {B₂ : BilinForm ℝ E'}
    (hB₁ : ∀ x y, B₁ x y = B₁ y x) (hB₂ : ∀ x y, B₂ x y = B₂ y x)
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) :
    signature (prodBilinForm B₁ B₂) = signature B₁ + signature B₂ := by
  let U := LinearMap.range (LinearMap.inl ℝ E E')
  let W := LinearMap.range (LinearMap.inr ℝ E E')
  have hcompl : IsCompl U W :=
    ⟨Submodule.disjoint_def.mpr fun ⟨_, _⟩ ⟨_, hx'⟩ ⟨_, hy'⟩ ↦
      Prod.ext (congrArg Prod.fst hy').symm (congrArg Prod.snd hx').symm,
     codisjoint_iff.mpr <| eq_top_iff.mpr fun ⟨x, y⟩ _ ↦
      Submodule.mem_sup.mpr ⟨(x, 0), ⟨x, rfl⟩, (0, y), ⟨y, rfl⟩, by simp⟩⟩
  rw [signature_add_of_isCompl_ortho (fun x y ↦ by simp [hB₁ x.1 y.1, hB₂ x.2 y.2])
    (prodBilinForm_nondegenerate h₁ h₂) hcompl (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; simp)]
  let e₁ : E ≃ₗ[ℝ] U := LinearEquiv.ofInjective (LinearMap.inl ℝ E E') LinearMap.inl_injective
  let e₂ : E' ≃ₗ[ℝ] W := LinearEquiv.ofInjective (LinearMap.inr ℝ E E') LinearMap.inr_injective
  rw [← signature_congr e₁ (fun x y ↦ by change B₁ x y + B₂ 0 0 = B₁ x y; simp),
      ← signature_congr e₂ (fun x y ↦ by change B₁ 0 0 + B₂ x y = B₂ x y; simp)]

/-- Hyperbolic bilinear form `((u₁, v₁), (u₂, v₂)) ↦ B u₁ v₂ + B v₁ u₂` on `E × E`. -/
@[expose]
def hyperbolicBilinForm (B : BilinForm ℝ E) : BilinForm ℝ (E × E) :=
  LinearMap.mk₂ ℝ (fun x y ↦ B x.1 y.2 + B x.2 y.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

@[simp] theorem hyperbolicBilinForm_apply (B : BilinForm ℝ E) (x y : E × E) :
    hyperbolicBilinForm B x y = B x.1 y.2 + B x.2 y.1 := rfl

theorem hyperbolicBilinForm_nondegenerate {B : BilinForm ℝ E} (hnd : B.Nondegenerate) :
    (hyperbolicBilinForm B).Nondegenerate :=
  ⟨fun x hx ↦ Prod.ext (hnd.1 x.1 fun y ↦ by simpa using hx (0, y))
      (hnd.1 x.2 fun y ↦ by simpa using hx (y, 0)),
   fun x hx ↦ Prod.ext (hnd.2 x.1 fun y ↦ by simpa using hx (0, y))
      (hnd.2 x.2 fun y ↦ by simpa using hx (y, 0))⟩

theorem signature_hyperbolicBilinForm [FiniteDimensional ℝ E] {B : BilinForm ℝ E}
    (hB : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate) :
    signature (hyperbolicBilinForm B) = 0 := by
  let W : Submodule ℝ (E × E) := LinearMap.range (LinearMap.inl ℝ E E)
  have hW : Module.finrank ℝ W = Module.finrank ℝ E :=
    (LinearEquiv.ofInjective (LinearMap.inl ℝ E E) LinearMap.inl_injective).finrank_eq.symm
  exact signature_eq_zero_of_totally_isotropic
    (fun x y ↦ by simp only [hyperbolicBilinForm_apply, hB x.1 y.2, hB x.2 y.1, add_comm])
    (hyperbolicBilinForm_nondegenerate hnd) (W := W)
    (fun x hx ↦ by rcases LinearMap.mem_range.mp hx with ⟨u, rfl⟩; simp)
    (by rw [hW, Module.finrank_prod]; omega)

/-- Openness of positive definiteness on a subspace along a continuous family of bilinear forms. -/
theorem eventually_posDef_of_posDef [FiniteDimensional ℝ E] {S : Set ℝ} {t₀ : ℝ}
    {B : ℝ → BilinForm ℝ E} (hcont : ∀ x y, ContinuousWithinAt (fun t ↦ B t x y) S t₀)
    {U : Submodule ℝ E} (hpos : ((B t₀).toQuadraticMap.restrict U).PosDef) :
    ∀ᶠ t in 𝓝[S] t₀, ((B t).toQuadraticMap.restrict U).PosDef := by
  let n := Module.finrank ℝ U
  let b : Module.Basis (Fin n) ℝ U := Module.finBasis ℝ U
  by_cases hn : n = 0
  · refine Filter.Eventually.of_forall fun t x hx ↦ False.elim (hx ?_)
    have _ : Subsingleton U := Module.finrank_zero_iff.mp hn
    exact Subsingleton.elim x 0
  · have _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let q : ℝ → (Fin n → ℝ) → ℝ := fun t v ↦
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * B t (b i) (b j)
    have hq_eq : ∀ t (v : Fin n → ℝ),
        q t v = B t (b.equivFun.symm v : E) (b.equivFun.symm v : E) := by
      intro t v
      have hcoe : ((b.equivFun.symm v : U) : E) = ∑ i : Fin n, v i • (b i : E) := by
        rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; simp
      simp only [hcoe, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, q]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hq_cont : Continuous (q t₀) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
    let sph : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
    have hsph_ne : sph.Nonempty := ⟨fun _ ↦ 1, by
      simp only [sph, Metric.mem_sphere, dist_zero_right, Pi.norm_def, nnNorm_one]
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      simp [Finset.sup_const hne]⟩
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      hsph_ne hq_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀
    have hm_pos : 0 < q t₀ v₀ := by
      rw [hq_eq]
      have hne : b.equivFun.symm v₀ ≠ 0 :=
        fun h ↦ hv₀_ne (b.equivFun.symm.injective (h.trans (map_zero _).symm))
      simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
        hpos (b.equivFun.symm v₀) hne
    let err : ℝ → ℝ := fun t ↦ ∑ i : Fin n, ∑ j : Fin n, |B t (b i) (b j) - B t₀ (b i) (b j)|
    have herr_cont : ContinuousWithinAt err S t₀ :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        ((hcont (b i) (b j)).sub continuousWithinAt_const).abs
    have hev : ∀ᶠ t in 𝓝[S] t₀, err t < q t₀ v₀ :=
      herr_cont.eventually (Iio_mem_nhds (by simpa [err] using hm_pos))
    refine hev.mono fun t ht x hx ↦ ?_
    let v : Fin n → ℝ := b.equivFun x
    have hv_ne : v ≠ 0 := fun h ↦ hx (b.equivFun.injective (h.trans (map_zero _).symm))
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : Fin n → ℝ := ‖v‖⁻¹ • v
    have hu_sph : u ∈ sph := by simp [sph, u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hu_le : ∀ i, |u i| ≤ 1 := fun i ↦ by
      have h2 : ‖u‖ = 1 := by simpa [sph] using hu_sph
      simpa [Real.norm_eq_abs, h2] using norm_le_pi_norm u i
    have hdiff : |q t u - q t₀ u| ≤ err t := by
      have hsub : q t u - q t₀ u =
          ∑ i : Fin n, ∑ j : Fin n, u i * u j * (B t (b i) (b j) - B t₀ (b i) (b j)) := by
        simp only [q, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [abs_mul, abs_mul]
      have h1 : |u i| * |u j| ≤ 1 := by
        nlinarith [hu_le i, hu_le j, abs_nonneg (u i), abs_nonneg (u j)]
      nlinarith [abs_nonneg (B t (b i) (b j) - B t₀ (b i) (b j))]
    have hqu_pos : 0 < q t u := by
      have hmin' : q t₀ v₀ ≤ q t₀ u := hmin hu_sph
      have hle' := neg_le_of_abs_le hdiff
      linarith
    have hvu : v = ‖v‖ • u := by
      change v = ‖v‖ • (‖v‖⁻¹ • v); rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have hqv : q t v = ‖v‖ ^ 2 * q t u := by
      have hsub : ∀ i, v i = ‖v‖ * u i := fun i ↦ congrFun hvu i
      simp only [q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hsub i, hsub j]; ring
    change 0 < B t (x : E) (x : E)
    have hxv : (x : E) = (b.equivFun.symm v : E) := by simp [v]
    rw [hxv, ← hq_eq, hqv]
    exact mul_pos (sq_pos_of_pos hnv) hqu_pos

theorem eventually_nondegenerate_and_signature_eq [FiniteDimensional ℝ E] {S : Set ℝ} {t₀ : ℝ}
    {B : ℝ → BilinForm ℝ E} (hsym : ∀ t ∈ S, ∀ x y, B t x y = B t y x)
    (hcont : ∀ x y, ContinuousWithinAt (fun t ↦ B t x y) S t₀)
    (ht₀ : t₀ ∈ S) (hnd : (B t₀).Nondegenerate) :
    ∀ᶠ t in 𝓝[S] t₀, (B t).Nondegenerate ∧ signature (B t) = signature (B t₀) := by
  obtain ⟨Up, hUpdim, hUppos⟩ := exists_finrank_eq_sigPos_and_posDef (B t₀).toQuadraticMap
  obtain ⟨Un, hUndim, hUnpos⟩ := exists_finrank_eq_sigNeg_and_negDef (B t₀).toQuadraticMap
  have hevPos := eventually_posDef_of_posDef hcont hUppos
  have hevNeg := eventually_posDef_of_posDef (B := fun t ↦ -B t)
    (fun x y ↦ (hcont x y).neg) (by simpa [LinearMap.BilinMap.toQuadraticMap_neg] using hUnpos)
  have hsum0 := sigPos_add_sigNeg_eq_finrank (hsym t₀ ht₀) hnd
  filter_upwards [hevPos, hevNeg, self_mem_nhdsWithin] with t htp htn htS
  have hp_le : sigPos (B t₀).toQuadraticMap ≤ sigPos (B t).toQuadraticMap :=
    hUpdim ▸ le_sigPos_of_posDef (B t).toQuadraticMap htp
  have hn_le : sigNeg (B t₀).toQuadraticMap ≤ sigNeg (B t).toQuadraticMap := by
    rw [← hUndim, ← sigPos_neg, ← LinearMap.BilinMap.toQuadraticMap_neg]
    exact le_sigPos_of_posDef (-B t).toQuadraticMap htn
  have hsumt := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B t).toQuadraticMap)
  have hrad0 : Module.finrank ℝ (B t).toQuadraticMap.radical = 0 := by omega
  have hker_bot : LinearMap.ker (B t) = ⊥ := by
    rw [← radical_toQuadraticMap_eq_ker (hsym t htS)]; exact Submodule.finrank_eq_zero.mp hrad0
  exact ⟨nondegenerate_of_ker_eq_bot (hsym t htS) hker_bot, by simp only [signature]; omega⟩

theorem signature_const_of_continuous_nondegenerate [FiniteDimensional ℝ E]
    {B : ℝ → BilinForm ℝ E}
    (hcont : ∀ x y, ContinuousOn (fun t ↦ B t x y) (Set.Icc (0 : ℝ) 1))
    (hsym : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y, B t x y = B t y x)
    (hnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B t).Nondegenerate) :
    signature (B 0) = signature (B 1) := by
  let f : Set.Icc (0 : ℝ) 1 → ℤ := fun t ↦ signature (B t.1)
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨t₀, ht₀⟩
    have hev := eventually_nondegenerate_and_signature_eq hsym
      (fun x y ↦ hcont x y t₀ ht₀) ht₀ (hnd t₀ ht₀)
    rw [← map_nhds_subtype_val ⟨t₀, ht₀⟩, Filter.eventually_map] at hev
    exact hev.mono fun t ht ↦ ht.2
  have _ : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  exact hlc.apply_eq_of_preconnectedSpace ⟨0, by norm_num⟩ ⟨1, by norm_num⟩

end Signature

end SoergelKV
