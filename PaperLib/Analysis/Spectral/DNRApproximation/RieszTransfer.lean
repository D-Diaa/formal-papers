/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import PaperLib.Analysis.Spectral.DNRApproximation.Basic
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Complexification and Factored-Operator Riesz Spectral Transfer

This module develops spectral transfer lemmas on `WithLp 2 (Complexification _)` and for
factored operators `T̂ = J ∘ T_h ∘ P` (`P ∘ J = id`) used in Descloux–Nassif–Rappaz (DNR)
spectral approximation theory:

* `withLpComplexificationCLE`, `complexifyL2Conj`: continuous complex-linear equivalence between
  `WithLp 2 (Complexification X)` and `Complexification X`, and conjugation of `L²`
  complexifications along real continuous linear equivalences.
* `isCompactOperator_complexifyL2_iff`, `spectrum_complexifyL2_eq_spectrum_complexify`,
  `finrank_eigenspace_complexifyL2_ofReal`, `spectrum_conj_eq`, `rieszProjection_conj`,
  `finrank_range_conj`: invariance of compactness, spectra, real eigenspace dimensions, and
  Dunford–Riesz projections across `L²` complexification and conjugation.
* `isReal_of_mem_spectrum_isSelfAdjoint_complexifyL2`, `spectrum_factored_sdiff_zero`,
  `finrank_range_rieszProjection_factored_eq`,
  `finrank_range_rieszProjection_selfAdjoint_compact_real`,
  `exists_closedBall_iso_of_isCompact_of_ne_zero`: exact identification of nonzero spectra and
  Riesz projection ranks for factored operators `J ∘ T_h ∘ P` (`P ∘ J = id`) and for compact
  `a`-symmetric real operators.

## Main declarations

* `ContinuousLinearMap.withLpComplexificationCLE`, `ContinuousLinearMap.complexifyL2Conj`,
  `ContinuousLinearMap.isCompactOperator_complexifyL2_iff`,
  `ContinuousLinearMap.spectrum_complexifyL2_eq_spectrum_complexify`,
  `ContinuousLinearMap.finrank_eigenspace_complexifyL2_ofReal`,
  `ContinuousLinearMap.spectrum_factored_sdiff_zero`,
  `ContinuousLinearMap.finrank_range_rieszProjection_factored_eq`,
  `ContinuousLinearMap.finrank_range_rieszProjection_selfAdjoint_compact_real`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti TauCeti.Contour
open scoped BigOperators InnerProductSpace Real

namespace ContinuousLinearMap

section ComplexificationTransfer

/-- Conjugation of `WithLp 2 (Complexification _)` along a real continuous linear equivalence. -/
def complexifyL2Conj {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (e : X ≃L[ℝ] Y) :
    WithLp 2 (Complexification X) ≃L[ℂ] WithLp 2 (Complexification Y) :=
  let toLin : WithLp 2 (Complexification X) ≃ₗ[ℂ] WithLp 2 (Complexification Y) :=
    { toFun := fun z ↦ e.toContinuousLinearMap.complexifyL2 z
      invFun := fun w ↦ e.symm.toContinuousLinearMap.complexifyL2 w
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      left_inv := fun z ↦ by
        dsimp only
        rw [← comp_apply, ← complexifyL2_comp]
        have he : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ X := by ext x; simp
        rw [he, complexifyL2_id, id_apply]
      right_inv := fun w ↦ by
        dsimp only
        rw [← comp_apply, ← complexifyL2_comp]
        have he : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ Y := by ext y; simp
        rw [he, complexifyL2_id, id_apply] }
  { toLin with
    continuous_toFun := e.toContinuousLinearMap.complexifyL2.continuous
    continuous_invFun := e.symm.toContinuousLinearMap.complexifyL2.continuous }

@[simp]
theorem complexifyL2Conj_apply {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (z : WithLp 2 (Complexification X)) :
    complexifyL2Conj e z = e.toContinuousLinearMap.complexifyL2 z := rfl

@[simp]
theorem complexifyL2Conj_symm_apply {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (w : WithLp 2 (Complexification Y)) :
    (complexifyL2Conj e).symm w = e.symm.toContinuousLinearMap.complexifyL2 w := rfl

/-- Canonical continuous complex-linear equivalence between the `L²`-norm complexification
`WithLp 2 (Complexification X)` and the projective/Taylor-norm `Complexification X`. -/
def withLpComplexificationCLE (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    WithLp 2 (Complexification X) ≃L[ℂ] Complexification X :=
  let toF : WithLp 2 (Complexification X) ≃ₗ[ℂ] Complexification X :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  { toF with
    continuous_toFun := by
      refine AddMonoidHomClass.continuous_of_bound toF 2 fun z ↦ ?_
      have hre : ‖z.ofLp.re‖ ≤ ‖z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq]
        linarith [sq_nonneg ‖z.ofLp.im‖]
      have him : ‖z.ofLp.im‖ ≤ ‖z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq]
        linarith [sq_nonneg ‖z.ofLp.re‖]
      have htri : (z.ofLp : Complexification X) =
          Complexification.ofReal z.ofLp.re + Complex.I • Complexification.ofReal z.ofLp.im :=
        (Complexification.re_add_I_smul_im z.ofLp).symm
      calc ‖toF z‖ = ‖Complexification.ofReal z.ofLp.re +
              Complex.I • Complexification.ofReal z.ofLp.im‖ := congrArg norm htri
        _ ≤ ‖Complexification.ofReal z.ofLp.re‖ +
              ‖Complex.I • Complexification.ofReal z.ofLp.im‖ :=
            norm_add_le _ _
        _ ≤ ‖z.ofLp.re‖ + ‖Complex.I‖ * ‖z.ofLp.im‖ :=
            add_le_add (Complexification.norm_ofReal _).le
              ((norm_smul_le _ _).trans_eq (by rw [Complexification.norm_ofReal]))
        _ ≤ ‖z‖ + ‖z‖ := by simpa only [Complex.norm_I, one_mul] using add_le_add hre him
        _ = 2 * ‖z‖ := by ring
    continuous_invFun := by
      refine AddMonoidHomClass.continuous_of_bound toF.symm 2 fun w ↦ ?_
      have hre : ‖w.re‖ ≤ ‖w‖ := Complexification.norm_re_le w
      have him : ‖w.im‖ ≤ ‖w‖ := Complexification.norm_im_le w
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        WithLp.complexification_norm_sq_eq]
      have hsq : ‖(toF.symm w).ofLp.re‖ ^ 2 + ‖(toF.symm w).ofLp.im‖ ^ 2 =
          ‖w.re‖ ^ 2 + ‖w.im‖ ^ 2 := rfl
      rw [hsq]
      nlinarith [norm_nonneg w.re, norm_nonneg w.im, norm_nonneg w] }

@[simp]
theorem withLpComplexificationCLE_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z : WithLp 2 (Complexification X)) :
    withLpComplexificationCLE X z = z.ofLp := rfl

@[simp]
theorem withLpComplexificationCLE_symm_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : Complexification X) :
    (withLpComplexificationCLE X).symm w = WithLp.toLp 2 w := rfl

theorem isCompactOperator_complexifyL2_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S : X →L[ℝ] X) :
    IsCompactOperator S.complexifyL2 ↔ IsCompactOperator S := by
  let ψ := withLpComplexificationCLE X
  have hconj : S.complexifyL2 = ψ.symm.toContinuousLinearMap.comp
      (S.complexify.comp ψ.toContinuousLinearMap) := by
    ext1 z; apply WithLp.ofLp_injective 2; simp [ψ]
  rw [← isCompactOperator_complexify_iff (T := S)]
  constructor
  · intro h
    have hcomp : S.complexify = ψ.toContinuousLinearMap.comp
        (S.complexifyL2.comp ψ.symm.toContinuousLinearMap) := by
      ext1 w; simp [ψ]
    rw [hcomp]
    exact (h.comp_clm ψ.symm.toContinuousLinearMap).clm_comp ψ.toContinuousLinearMap
  · intro h
    rw [hconj]
    exact (h.comp_clm ψ.toContinuousLinearMap).clm_comp ψ.symm.toContinuousLinearMap

theorem spectrum_complexifyL2_eq_spectrum_complexify {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S : X →L[ℝ] X) :
    spectrum ℂ S.complexifyL2 = spectrum ℂ S.complexify := by
  let ψ := withLpComplexificationCLE X
  let Φ : (WithLp 2 (Complexification X) →L[ℂ] WithLp 2 (Complexification X)) ≃ₐ[ℂ]
      (Complexification X →L[ℂ] Complexification X) :=
    { toFun := fun A ↦ ψ.toContinuousLinearMap.comp (A.comp ψ.symm.toContinuousLinearMap)
      invFun := fun B ↦ ψ.symm.toContinuousLinearMap.comp (B.comp ψ.toContinuousLinearMap)
      left_inv := fun A ↦ by ext1 z; simp
      right_inv := fun B ↦ by ext1 w; simp
      map_mul' := fun A B ↦ by ext1 w; simp
      map_add' := fun A B ↦ by ext1 w; simp
      commutes' := fun c ↦ by ext1 w; simp [Algebra.algebraMap_eq_smul_one] }
  have hΦ : Φ S.complexifyL2 = S.complexify := by ext1 w; simp [Φ, ψ]
  rw [← hΦ]
  exact (AlgEquiv.spectrum_eq Φ S.complexifyL2).symm

theorem finrank_eigenspace_complexifyL2_ofReal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (S : X →L[ℝ] X) (r : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace S.complexifyL2.toLinearMap (r : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace S.toLinearMap r) := by
  let ψ := withLpComplexificationCLE X
  let e : Module.End.eigenspace S.complexifyL2.toLinearMap (r : ℂ) ≃ₗ[ℂ]
      Module.End.eigenspace S.complexify.toLinearMap (r : ℂ) :=
    { toFun := fun z ↦ ⟨ψ z.1, by
        have hz := Module.End.mem_eigenspace_iff.mp z.2
        rw [Module.End.mem_eigenspace_iff]
        change S.complexify (ψ z.1) = (r : ℂ) • ψ z.1
        rw [← ψ.map_smul, ← hz]; simp [ψ]⟩
      invFun := fun w ↦ ⟨ψ.symm w.1, by
        have hw := Module.End.mem_eigenspace_iff.mp w.2
        rw [Module.End.mem_eigenspace_iff]
        change S.complexifyL2 (ψ.symm w.1) = (r : ℂ) • ψ.symm w.1
        rw [← ψ.symm.map_smul, ← hw]
        apply WithLp.ofLp_injective 2
        simp [ψ]⟩
      map_add' := fun _ _ ↦ Subtype.ext (ψ.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (ψ.map_smul _ _)
      left_inv := fun z ↦ Subtype.ext (ψ.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (ψ.apply_symm_apply w.1) }
  rw [e.finrank_eq, finrank_eigenspace_complexify_ofReal]

theorem spectrum_conj_eq {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] (Ψ : X₁ ≃L[ℂ] X₂) (A : X₁ →L[ℂ] X₁) :
    spectrum ℂ (Ψ.toContinuousLinearMap.comp (A.comp Ψ.symm.toContinuousLinearMap)) =
      spectrum ℂ A := by
  let B := Ψ.toContinuousLinearMap.comp (A.comp Ψ.symm.toContinuousLinearMap)
  have hres : ∀ z : ℂ, z ∈ resolventSet ℂ B ↔ z ∈ resolventSet ℂ A := fun z ↦ by
    constructor
    · intro hz
      let R := resolvent B z
      let Q : X₁ →L[ℂ] X₁ := Ψ.symm.toContinuousLinearMap.comp (R.comp Ψ.toContinuousLinearMap)
      have hB1 : (algebraMap ℂ (X₂ →L[ℂ] X₂) z - B) * R = 1 := by
        simp only [R, spectrum.resolvent_eq hz]; exact hz.mul_val_inv
      have hB2 : R * (algebraMap ℂ (X₂ →L[ℂ] X₂) z - B) = 1 := by
        simp only [R, spectrum.resolvent_eq hz]; exact hz.val_inv_mul
      have h1 : (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A) * Q = 1 := by
        ext x
        have heq := DFunLike.congr_fun hB1 (Ψ x)
        simp only [mul_apply_eq_comp, comp_apply, sub_apply, Algebra.algebraMap_eq_smul_one,
          smul_apply, ContinuousLinearEquiv.coe_coe, B] at heq ⊢
        have h2 := congrArg Ψ.symm heq
        simpa [map_sub, map_smul, Q] using h2
      have h2 : Q * (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A) = 1 := by
        ext x
        have heq : R (Ψ ((algebraMap ℂ (X₁ →L[ℂ] X₁) z - A) x)) = Ψ x := by
          have he := DFunLike.congr_fun hB2 (Ψ x)
          simp only [mul_apply_eq_comp, comp_apply, sub_apply, Algebra.algebraMap_eq_smul_one,
            smul_apply, ContinuousLinearEquiv.coe_coe, B, map_sub, map_smul] at he ⊢
          simpa using he
        have h2' := congrArg Ψ.symm heq
        simpa [mul_apply_eq_comp, comp_apply, Q] using h2'
      exact ⟨⟨algebraMap ℂ _ z - A, Q, h1, h2⟩, rfl⟩
    · intro hz
      let R := resolvent A z
      let Q : X₂ →L[ℂ] X₂ := Ψ.toContinuousLinearMap.comp (R.comp Ψ.symm.toContinuousLinearMap)
      have hA1 : (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A) * R = 1 := by
        simp only [R, spectrum.resolvent_eq hz]; exact hz.mul_val_inv
      have hA2 : R * (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A) = 1 := by
        simp only [R, spectrum.resolvent_eq hz]; exact hz.val_inv_mul
      have h1 : (algebraMap ℂ (X₂ →L[ℂ] X₂) z - B) * Q = 1 := by
        ext y
        have heq := DFunLike.congr_fun hA1 (Ψ.symm y)
        simp only [mul_apply_eq_comp, comp_apply, sub_apply, Algebra.algebraMap_eq_smul_one,
          smul_apply, ContinuousLinearEquiv.coe_coe, B] at heq ⊢
        have h2 := congrArg Ψ heq
        simpa [map_sub, map_smul, Q] using h2
      have h2 : Q * (algebraMap ℂ (X₂ →L[ℂ] X₂) z - B) = 1 := by
        ext y
        have heq : R (Ψ.symm ((algebraMap ℂ (X₂ →L[ℂ] X₂) z - B) y)) = Ψ.symm y := by
          have he := DFunLike.congr_fun hA2 (Ψ.symm y)
          simp only [mul_apply_eq_comp, comp_apply, sub_apply, Algebra.algebraMap_eq_smul_one,
            smul_apply, ContinuousLinearEquiv.coe_coe, B, map_sub, map_smul] at he ⊢
          simpa using he
        have h2' := congrArg Ψ heq
        simpa [mul_apply_eq_comp, comp_apply, Q] using h2'
      exact ⟨⟨algebraMap ℂ _ z - B, Q, h1, h2⟩, rfl⟩
  ext z
  exact not_congr (hres z)

theorem rieszProjection_conj {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (Ψ : X₁ ≃L[ℂ] X₂) {A : X₁ →L[ℂ] X₁} {C : Cycle} (hC : C.IsIn (resolventSet ℂ A)) :
    let B := Ψ.toContinuousLinearMap.comp (A.comp Ψ.symm.toContinuousLinearMap)
    (B.toLinearMap.toPMap ⊤).rieszProjection C =
      Ψ.toContinuousLinearMap.comp
        (((A.toLinearMap.toPMap ⊤).rieszProjection C).comp Ψ.symm.toContinuousLinearMap) := by
  intro B
  have hCB : C.IsIn (resolventSet ℂ B) := by
    rw [Cycle.isIn_iff]
    intro z hz
    rw [spectrum.mem_resolventSet_iff]
    by_contra hnu
    have hsp : z ∈ spectrum ℂ B := spectrum.mem_iff.mpr hnu
    rw [show spectrum ℂ B = spectrum ℂ A from spectrum_conj_eq Ψ A, spectrum.mem_iff] at hsp
    exact hsp (spectrum.mem_resolventSet_iff.mp (Cycle.isIn_iff.mp hC hz))
  have hres : ∀ z ∈ Cycle.trace C,
      resolvent B z =
        Ψ.toContinuousLinearMap.comp ((resolvent A z).comp Ψ.symm.toContinuousLinearMap) := by
    intro z hz
    have hzA := Cycle.isIn_iff.mp hC hz
    have hzB := Cycle.isIn_iff.mp hCB hz
    have hinvA : (algebraMap ℂ (X₁ →L[ℂ] X₁) z - A) * resolvent A z = 1 := by
      simp only [spectrum.resolvent_eq hzA]; exact hzA.mul_val_inv
    have hmul : (algebraMap ℂ (X₂ →L[ℂ] X₂) z - B) *
        (Ψ.toContinuousLinearMap.comp ((resolvent A z).comp Ψ.symm.toContinuousLinearMap)) = 1 := by
      ext y
      have h1 := DFunLike.congr_fun hinvA (Ψ.symm y)
      simp only [mul_apply_eq_comp, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
        comp_apply, ContinuousLinearEquiv.coe_coe, B] at h1 ⊢
      have h2 := congrArg Ψ h1
      simpa [map_sub, map_smul] using h2
    have hinvB : (algebraMap ℂ (X₂ →L[ℂ] X₂) z - B) * resolvent B z = 1 := by
      simp only [spectrum.resolvent_eq hzB]; exact hzB.mul_val_inv
    exact (hzB.mul_right_inj).mp (hinvB.trans hmul.symm)
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def,
    LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
  have hcontA :
      ContinuousOn (fun z ↦ (1 : ℂ) • (A.toLinearMap.toPMap ⊤).resolvent z) (Cycle.trace C) :=
    (continuousOn_const (c := (1 : ℂ))).smul
      ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono fun z hz ↦
        (mem_resolventSet_toPMap_top_iff A z).mpr (Cycle.isIn_iff.mp hC hz))
  let compΨ : (X₁ →L[ℂ] X₁) →L[ℂ] (X₂ →L[ℂ] X₂) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ Ψ.toContinuousLinearMap.comp (M.comp Ψ.symm.toContinuousLinearMap)
        map_add' := fun M₁ M₂ ↦ by ext y; simp
        map_smul' := fun c M ↦ by ext y; simp }
      (‖Ψ.toContinuousLinearMap‖ * ‖Ψ.symm.toContinuousLinearMap‖)
      fun M ↦ by
        calc ‖Ψ.toContinuousLinearMap.comp (M.comp Ψ.symm.toContinuousLinearMap)‖
            ≤ ‖Ψ.toContinuousLinearMap‖ * ‖M.comp Ψ.symm.toContinuousLinearMap‖ :=
              opNorm_comp_le _ _
          _ ≤ ‖Ψ.toContinuousLinearMap‖ * (‖M‖ * ‖Ψ.symm.toContinuousLinearMap‖) :=
              mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
          _ = ‖Ψ.toContinuousLinearMap‖ * ‖Ψ.symm.toContinuousLinearMap‖ * ‖M‖ := by ring
  have hcomm :
      Cycle.integral (fun z ↦ compΨ ((1 : ℂ) • (A.toLinearMap.toPMap ⊤).resolvent z)) C =
        compΨ (Cycle.integral (fun z ↦ (1 : ℂ) • (A.toLinearMap.toPMap ⊤).resolvent z) C) :=
    Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontA hγ) compΨ
  have heq_int : Cycle.integral (fun z ↦ (1 : ℂ) • (B.toLinearMap.toPMap ⊤).resolvent z) C =
      Cycle.integral (fun z ↦ compΨ ((1 : ℂ) • (A.toLinearMap.toPMap ⊤).resolvent z)) C := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    rw [one_smul, one_smul, resolvent_toPMap_top B (Cycle.isIn_iff.mp hCB hz),
      resolvent_toPMap_top A (Cycle.isIn_iff.mp hC hz)]
    exact hres z hz
  rw [heq_int, hcomm, ← compΨ.map_smul]
  ext y; rfl

theorem finrank_range_conj {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] (Ψ : X₁ ≃L[ℂ] X₂) (P : X₁ →L[ℂ] X₁) :
    Module.finrank ℂ
        (LinearMap.range
          (Ψ.toContinuousLinearMap.comp (P.comp Ψ.symm.toContinuousLinearMap)).toLinearMap) =
      Module.finrank ℂ (LinearMap.range P.toLinearMap) := by
  let Q := Ψ.toContinuousLinearMap.comp (P.comp Ψ.symm.toContinuousLinearMap)
  let e : LinearMap.range P.toLinearMap ≃ₗ[ℂ] LinearMap.range Q.toLinearMap :=
    { toFun := fun x ↦ ⟨Ψ x.1, by
        obtain ⟨u, hu⟩ := x.2
        refine ⟨Ψ u, ?_⟩
        change Q (Ψ u) = Ψ x.1
        simp only [Q, comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply]
        exact congrArg Ψ hu⟩
      invFun := fun y ↦ ⟨Ψ.symm y.1, by
        obtain ⟨v, hv⟩ := y.2
        refine ⟨Ψ.symm v, ?_⟩
        change P (Ψ.symm v) = Ψ.symm y.1
        rw [← hv]
        simp [Q]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Ψ.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Ψ.map_smul _ _)
      left_inv := fun x ↦ Subtype.ext (Ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Ψ.apply_symm_apply y.1) }
  exact e.finrank_eq.symm

theorem isReal_of_mem_spectrum_isSelfAdjoint_complexifyL2 {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {S : X →L[ℝ] X}
    (hSc : IsCompactOperator S) (hSs : IsSelfAdjoint S) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ∈ spectrum ℂ S.complexifyL2) :
    z.im = 0 := by
  have hSc_c : IsCompactOperator S.complexifyL2 := (isCompactOperator_complexifyL2_iff S).mpr hSc
  have hSs_c : IsSelfAdjoint S.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hSs
  have heig : Module.End.HasEigenvalue S.complexifyL2.toLinearMap z :=
    (hSc_c.hasEigenvalue_iff_mem_spectrum hz0).mpr hz
  obtain ⟨v, hv_mem, hv0⟩ := heig.exists_hasEigenvector
  have hSv : S.complexifyL2 v = z • v := by simpa [Module.End.mem_eigenspace_iff] using hv_mem
  have hreal : starRingEnd ℂ z * (‖v‖ ^ 2 : ℂ) = z * (‖v‖ ^ 2 : ℂ) := by
    have h1 : ⟪v, S.complexifyL2 v⟫_ℂ = ⟪S.complexifyL2 v, v⟫_ℂ :=
      (isSelfAdjoint_iff_isSymmetric.mp hSs_c v v).symm
    rw [hSv, inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K] at h1
    simpa [mul_comm] using h1.symm
  have hvn : (‖v‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hv0)).ne'
  have hstar : starRingEnd ℂ z = z := mul_right_cancel₀ hvn hreal
  exact Complex.conj_eq_iff_im.mp hstar

/-- Spectral equivalence and Riesz projection equality on `spectrum \ {0}` for factored operators
`That = J ∘ Th ∘ P` with `P ∘ J = id`. -/
theorem spectrum_factored_sdiff_zero {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (J : Y →L[ℂ] X) (Th : Y →L[ℂ] Y) (P : X →L[ℂ] Y)
    (hPJ : P.comp J = ContinuousLinearMap.id ℂ Y) :
    let That := J.comp (Th.comp P)
    (∀ z ≠ (0 : ℂ), z ∈ resolventSet ℂ That ↔ z ∈ resolventSet ℂ Th) ∧
    (∀ z ∈ resolventSet ℂ That, z ≠ 0 →
      resolvent That z = z⁻¹ • (1 - J.comp P) + J.comp ((resolvent Th z).comp P)) ∧
    (∀ C : Cycle, C.IsIn (resolventSet ℂ That) → (0 : ℂ) ∉ Cycle.trace C →
      Cycle.windingNumber 0 C = 0 →
      (That.toLinearMap.toPMap ⊤).rieszProjection C =
        J.comp (((Th.toLinearMap.toPMap ⊤).rieszProjection C).comp P)) := by
  intro That
  have hPJ_apply : ∀ y : Y, P (J y) = y := fun y ↦ DFunLike.congr_fun hPJ y
  have hcomm1 : ∀ z : ℂ, (algebraMap ℂ (Y →L[ℂ] Y) z - Th).comp P =
      P.comp (algebraMap ℂ (X →L[ℂ] X) z - That) := fun z ↦ by
    ext x; simp [Algebra.algebraMap_eq_smul_one, That, hPJ_apply]
  have hcomm2 : ∀ z : ℂ, (algebraMap ℂ (X →L[ℂ] X) z - That).comp J =
      J.comp (algebraMap ℂ (Y →L[ℂ] Y) z - Th) := fun z ↦ by
    ext y; simp [Algebra.algebraMap_eq_smul_one, That, hPJ_apply]
  have hres_iff : ∀ z ≠ (0 : ℂ), z ∈ resolventSet ℂ That ↔ z ∈ resolventSet ℂ Th := by
    intro z hz0
    constructor
    · intro hz
      let Q := resolvent That z
      let R_cand : Y →L[ℂ] Y := P.comp (Q.comp J)
      have hQ1 : (algebraMap ℂ (X →L[ℂ] X) z - That) * Q = 1 := by
        simp only [Q, spectrum.resolvent_eq hz]; exact hz.mul_val_inv
      have hQ2 : Q * (algebraMap ℂ (X →L[ℂ] X) z - That) = 1 := by
        simp only [Q, spectrum.resolvent_eq hz]; exact hz.val_inv_mul
      have hmul : (algebraMap ℂ (Y →L[ℂ] Y) z - Th) * R_cand = 1 := by
        ext y
        have hstep1 : ((algebraMap ℂ (Y →L[ℂ] Y) z - Th) * R_cand) y =
            P (((algebraMap ℂ (X →L[ℂ] X) z - That) * Q) (J y)) := by
          change (algebraMap ℂ _ z - Th) (P (Q (J y))) =
            P ((algebraMap ℂ _ z - That) (Q (J y)))
          exact DFunLike.congr_fun (hcomm1 z) (Q (J y))
        rw [hstep1, hQ1, one_apply_eq_self, hPJ_apply, one_apply_eq_self]
      have hmul' : R_cand * (algebraMap ℂ (Y →L[ℂ] Y) z - Th) = 1 := by
        ext y
        have hstep1 : J ((algebraMap ℂ (Y →L[ℂ] Y) z - Th) y) =
            (algebraMap ℂ (X →L[ℂ] X) z - That) (J y) :=
          (DFunLike.congr_fun (hcomm2 z) y).symm
        change P (Q (J ((algebraMap ℂ _ z - Th) y))) = (1 : Y →L[ℂ] Y) y
        rw [hstep1, show Q ((algebraMap ℂ _ z - That) (J y)) =
            (Q * (algebraMap ℂ _ z - That)) (J y) from rfl, hQ2,
          one_apply_eq_self, hPJ_apply, one_apply_eq_self]
      exact ⟨⟨algebraMap ℂ _ z - Th, R_cand, hmul, hmul'⟩, rfl⟩
    · intro hz
      let R := resolvent Th z
      let Q_cand : X →L[ℂ] X := z⁻¹ • (1 - J.comp P) + J.comp (R.comp P)
      have hR1 : (algebraMap ℂ (Y →L[ℂ] Y) z - Th) * R = 1 := by
        simp only [R, spectrum.resolvent_eq hz]; exact hz.mul_val_inv
      have hR2 : R * (algebraMap ℂ (Y →L[ℂ] Y) z - Th) = 1 := by
        simp only [R, spectrum.resolvent_eq hz]; exact hz.val_inv_mul
      have hThat_id : ∀ x : X, That ((1 - J.comp P) x) = 0 := fun x ↦ by
        simp [That, hPJ_apply]
      have hId_That : ∀ x : X, (1 - J.comp P) (That x) = 0 := fun x ↦ by
        simp [That, hPJ_apply]
      have hmul1 : (algebraMap ℂ (X →L[ℂ] X) z - That) * Q_cand = 1 := by
        ext x
        have hp1 : (algebraMap ℂ (X →L[ℂ] X) z - That) (z⁻¹ • (1 - J.comp P) x) =
            (1 - J.comp P) x := by
          rw [map_smul, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
            one_apply_eq_self, hThat_id, sub_zero, smul_smul, inv_mul_cancel₀ hz0, one_smul]
        have hp2 : (algebraMap ℂ (X →L[ℂ] X) z - That) (J (R (P x))) = J (P x) := by
          rw [show (algebraMap ℂ _ z - That) (J (R (P x))) =
              ((algebraMap ℂ _ z - That).comp J) (R (P x)) from rfl, hcomm2 z, comp_apply,
            show (algebraMap ℂ _ z - Th) (R (P x)) = ((algebraMap ℂ _ z - Th) * R) (P x)
              from rfl,
            hR1, one_apply_eq_self]
        change (algebraMap ℂ _ z - That) (z⁻¹ • (1 - J.comp P) x + J (R (P x))) =
          (1 : X →L[ℂ] X) x
        rw [map_add, hp1, hp2, sub_apply, one_apply_eq_self, comp_apply,
          sub_add_cancel]
      have hmul2 : Q_cand * (algebraMap ℂ (X →L[ℂ] X) z - That) = 1 := by
        ext x
        have hp1 : z⁻¹ • (1 - J.comp P) ((algebraMap ℂ (X →L[ℂ] X) z - That) x) =
            (1 - J.comp P) x := by
          rw [show (algebraMap ℂ (X →L[ℂ] X) z - That) x = z • x - That x by
              simp [Algebra.algebraMap_eq_smul_one],
            map_sub, map_smul, hId_That, sub_zero, smul_smul, inv_mul_cancel₀ hz0, one_smul]
        have hp2 : J (R (P ((algebraMap ℂ (X →L[ℂ] X) z - That) x))) = J (P x) := by
          rw [show P ((algebraMap ℂ _ z - That) x) =
              (P.comp (algebraMap ℂ _ z - That)) x from rfl, ← hcomm1 z, comp_apply,
            show R ((algebraMap ℂ _ z - Th) (P x)) = (R * (algebraMap ℂ _ z - Th)) (P x)
              from rfl,
            hR2, one_apply_eq_self]
        change z⁻¹ • (1 - J.comp P) ((algebraMap ℂ _ z - That) x) +
            J (R (P ((algebraMap ℂ _ z - That) x))) = (1 : X →L[ℂ] X) x
        rw [hp1, hp2, sub_apply, one_apply_eq_self, comp_apply, sub_add_cancel]
      exact ⟨⟨algebraMap ℂ _ z - That, Q_cand, hmul1, hmul2⟩, rfl⟩
  have hres_eq : ∀ z ∈ resolventSet ℂ That, z ≠ 0 →
      resolvent That z = z⁻¹ • (1 - J.comp P) + J.comp ((resolvent Th z).comp P) := by
    intro z hz hz0
    have hzTh : z ∈ resolventSet ℂ Th := (hres_iff z hz0).mp hz
    let R := resolvent Th z
    let Q_cand : X →L[ℂ] X := z⁻¹ • (1 - J.comp P) + J.comp (R.comp P)
    have hR1 : (algebraMap ℂ (Y →L[ℂ] Y) z - Th) * R = 1 := by
      simp only [R, spectrum.resolvent_eq hzTh]; exact hzTh.mul_val_inv
    have hThat_id : ∀ x : X, That ((1 - J.comp P) x) = 0 := fun x ↦ by
      simp [That, hPJ_apply]
    have hmul1 : (algebraMap ℂ (X →L[ℂ] X) z - That) * Q_cand = 1 := by
      ext x
      have hp1 : (algebraMap ℂ (X →L[ℂ] X) z - That) (z⁻¹ • (1 - J.comp P) x) =
          (1 - J.comp P) x := by
        rw [map_smul, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, hThat_id, sub_zero, smul_smul, inv_mul_cancel₀ hz0,
          one_smul]
      have hp2 : (algebraMap ℂ (X →L[ℂ] X) z - That) (J (R (P x))) = J (P x) := by
        rw [show (algebraMap ℂ _ z - That) (J (R (P x))) =
            ((algebraMap ℂ _ z - That).comp J) (R (P x)) from rfl, hcomm2 z, comp_apply,
          show (algebraMap ℂ _ z - Th) (R (P x)) = ((algebraMap ℂ _ z - Th) * R) (P x) from rfl,
          hR1, one_apply_eq_self]
      change (algebraMap ℂ _ z - That) (z⁻¹ • (1 - J.comp P) x + J (R (P x))) =
        (1 : X →L[ℂ] X) x
      rw [map_add, hp1, hp2, sub_apply, one_apply_eq_self, comp_apply, sub_add_cancel]
    have hinv : (algebraMap ℂ (X →L[ℂ] X) z - That) * resolvent That z = 1 := by
      simp only [spectrum.resolvent_eq hz]; exact hz.mul_val_inv
    exact (hz.mul_right_inj).mp (hinv.trans hmul1.symm)
  refine ⟨hres_iff, hres_eq, fun C hCThat h0tr h0w ↦ ?_⟩
  have hCTh : C.IsIn (resolventSet ℂ Th) := Cycle.isIn_iff.mpr fun z hz ↦
    (hres_iff z (fun h0 ↦ h0tr (h0 ▸ hz))).mp (Cycle.isIn_iff.mp hCThat hz)
  have hcont_inv : ContinuousOn (fun z : ℂ ↦ z⁻¹ • (1 - J.comp P)) (Cycle.trace C) :=
    (continuousOn_inv₀.mono fun z hz h0 ↦ h0tr (h0 ▸ hz)).smul continuousOn_const
  let wrap : (Y →L[ℂ] Y) →L[ℂ] (X →L[ℂ] X) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ J.comp (M.comp P)
        map_add' := fun M₁ M₂ ↦ by ext x; simp
        map_smul' := fun c M ↦ by ext x; simp }
      (‖J‖ * ‖P‖) fun M ↦ by
        calc ‖J.comp (M.comp P)‖ ≤ ‖J‖ * ‖M.comp P‖ := opNorm_comp_le _ _
          _ ≤ ‖J‖ * (‖M‖ * ‖P‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
          _ = ‖J‖ * ‖P‖ * ‖M‖ := by ring
  have hcont_R :
      ContinuousOn (fun z ↦ (1 : ℂ) • (Th.toLinearMap.toPMap ⊤).resolvent z) (Cycle.trace C) :=
    (continuousOn_const (c := (1 : ℂ))).smul
      ((Th.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono fun z hz ↦
        (mem_resolventSet_toPMap_top_iff Th z).mpr (Cycle.isIn_iff.mp hCTh hz))
  have hcont_wrap : ContinuousOn (fun z ↦ wrap ((1 : ℂ) • (Th.toLinearMap.toPMap ⊤).resolvent z))
      (Cycle.trace C) :=
    wrap.continuous.comp_continuousOn hcont_R
  have hint_zero : Cycle.integral (fun z : ℂ ↦ z⁻¹ • (1 - J.comp P)) C = 0 := by
    have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace C h0tr
    rw [h0w] at hwn
    have h0' : Cycle.integral (fun z : ℂ ↦ z⁻¹) C = 0 := by
      simpa only [sub_zero] using (mul_eq_zero.mp hwn.symm).resolve_left
        (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
    rw [show (fun z : ℂ ↦ z⁻¹ • (1 - J.comp P)) = fun z : ℂ ↦ (z⁻¹ : ℂ) • (1 - J.comp P) from rfl,
      Cycle.integral_smul_const, h0', zero_smul]
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def,
    LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
  have heq_int : Cycle.integral (fun z ↦ (1 : ℂ) • (That.toLinearMap.toPMap ⊤).resolvent z) C =
      Cycle.integral (fun z ↦ z⁻¹ • (1 - J.comp P) +
        wrap ((1 : ℂ) • (Th.toLinearMap.toPMap ⊤).resolvent z)) C := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    have hzThat := Cycle.isIn_iff.mp hCThat hz
    have hz0 : z ≠ 0 := fun h0 ↦ h0tr (h0 ▸ hz)
    rw [one_smul, one_smul, resolvent_toPMap_top That hzThat,
      resolvent_toPMap_top Th (Cycle.isIn_iff.mp hCTh hz), hres_eq z hzThat hz0]
    rfl
  rw [heq_int, Cycle.integral_add hcont_inv hcont_wrap, hint_zero, zero_add,
    Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_R hγ) wrap,
    ← wrap.map_smul]
  ext x; rfl

theorem finrank_range_rieszProjection_factored_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (J : Y →L[ℂ] X) (Th : Y →L[ℂ] Y) (P : X →L[ℂ] Y)
    (hPJ : P.comp J = ContinuousLinearMap.id ℂ Y)
    {C : Cycle} (hC : C.IsIn (resolventSet ℂ (J.comp (Th.comp P))))
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    Module.finrank ℂ (LinearMap.range
        (((J.comp (Th.comp P)).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
      Module.finrank ℂ (LinearMap.range
        ((Th.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
  let That := J.comp (Th.comp P)
  have hPJ_apply : ∀ y : Y, P (J y) = y := fun y ↦ DFunLike.congr_fun hPJ y
  have hfac := (spectrum_factored_sdiff_zero J Th P hPJ).2.2 C hC h0tr h0w
  let R_That := (That.toLinearMap.toPMap ⊤).rieszProjection C
  let R_Th := (Th.toLinearMap.toPMap ⊤).rieszProjection C
  have hR_eq : R_That = J.comp (R_Th.comp P) := hfac
  let f : LinearMap.range R_Th.toLinearMap →ₗ[ℂ] LinearMap.range R_That.toLinearMap :=
    { toFun := fun y ↦ ⟨J y.1, by
        obtain ⟨w, hw⟩ := y.2
        refine ⟨J w, ?_⟩
        change R_That (J w) = J y.1
        rw [hR_eq, comp_apply, comp_apply, hPJ_apply]
        exact congrArg J hw⟩
      map_add' := fun _ _ ↦ Subtype.ext (J.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (J.map_smul _ _) }
  let g : LinearMap.range R_That.toLinearMap →ₗ[ℂ] LinearMap.range R_Th.toLinearMap :=
    { toFun := fun x ↦ ⟨P x.1, by
        obtain ⟨u, hu⟩ := x.2
        refine ⟨P u, ?_⟩
        change R_Th (P u) = P x.1
        rw [← hu]
        change R_Th (P u) = P (R_That u)
        rw [hR_eq, comp_apply, comp_apply, hPJ_apply]⟩
      map_add' := fun _ _ ↦ Subtype.ext (P.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (P.map_smul _ _) }
  let e : LinearMap.range R_Th.toLinearMap ≃ₗ[ℂ] LinearMap.range R_That.toLinearMap :=
    { toLinearMap := f
      invFun := g
      left_inv := fun y ↦ Subtype.ext (hPJ_apply y.1)
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨u, hu⟩ := x.2
        change J (P x.1) = x.1
        rw [← hu]
        change J (P (R_That u)) = R_That u
        rw [hR_eq, comp_apply, comp_apply, hPJ_apply] }
  exact e.finrank_eq.symm

theorem finrank_range_rieszProjection_selfAdjoint_compact_real {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {a : X →L[ℝ] X →L[ℝ] ℝ} (ha : IsCoercive a) (hsymm : ∀ u v : X, a u v = a v u)
    {S : X →L[ℝ] X} (hSc : IsCompactOperator S) (hSs : ∀ u v : X, a (S u) v = a u (S v))
    {W_dom : Finset ℝ} {C : Cycle} (h0W : (0 : ℝ) ∉ W_dom)
    (hC_spec : (S.complexifyL2.toLinearMap.toPMap ⊤).IsSpectralCycle
      (Complex.ofReal '' (W_dom : Set ℝ)) C) :
    Module.finrank ℂ (LinearMap.range
        ((S.complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
      ∑ ν ∈ W_dom, Module.finrank ℝ (Module.End.eigenspace S.toLinearMap ν) := by
  classical
  let e := CoerciveEnergySpace.energyEquiv a ha hsymm
  let SE : CoerciveEnergySpace a ha hsymm →L[ℝ] CoerciveEnergySpace a ha hsymm :=
    e.toContinuousLinearMap.comp (S.comp e.symm.toContinuousLinearMap)
  have hSE_comp : IsCompactOperator SE := by
    dsimp only [SE]
    exact (hSc.comp_clm e.symm.toContinuousLinearMap).clm_comp e.toContinuousLinearMap
  have hSE_self : IsSelfAdjoint SE := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change a (S x.toVal) y.toVal = a x.toVal (S y.toVal)
    exact hSs x.toVal y.toVal
  have hSE_c_comp : IsCompactOperator SE.complexifyL2 :=
    (isCompactOperator_complexifyL2_iff SE).mpr hSE_comp
  have hSE_c_self : IsSelfAdjoint SE.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hSE_self
  let Ψ := complexifyL2Conj e
  have hSE_eq : SE.complexifyL2 =
      Ψ.toContinuousLinearMap.comp (S.complexifyL2.comp Ψ.symm.toContinuousLinearMap) := by
    symm
    rw [eq_complexifyL2_iff]
    intro x
    simp [Ψ, SE]
  have hS_spec : spectrum ℂ SE.complexifyL2 = spectrum ℂ S.complexifyL2 := by
    rw [hSE_eq]; exact spectrum_conj_eq Ψ S.complexifyL2
  have hC_in_S : C.IsIn (resolventSet ℂ S.complexifyL2) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff S.complexifyL2 z).mp
      (Cycle.isIn_iff.mp hC_spec.isIn_resolventSet hz)
  let W_fin : Finset ℂ := W_dom.image Complex.ofReal
  have hW_coe : (W_fin : Set ℂ) = Complex.ofReal '' (W_dom : Set ℝ) := by simp [W_fin]
  have hSC_SE : (SE.complexifyL2.toLinearMap.toPMap ⊤).IsSpectralCycle (W_fin : Set ℂ) C :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_resolventSet_toPMap_top_iff _ _).mpr <| spectrum.mem_resolventSet_iff.mpr <| by
          by_contra hnu
          have hsp : z ∈ spectrum ℂ SE.complexifyL2 := spectrum.mem_iff.mpr hnu
          rw [hS_spec, spectrum.mem_iff] at hsp
          exact hsp (spectrum.mem_resolventSet_iff.mp (Cycle.isIn_iff.mp hC_in_S hz))
      subset_spectrum := by
        rw [spectrum_toPMap_top, hS_spec, hW_coe, ← spectrum_toPMap_top]
        exact hC_spec.subset_spectrum
      isCompact := W_fin.finite_toSet.isCompact
      isClosed_sdiff := by
        rw [spectrum_toPMap_top, hS_spec, hW_coe, ← spectrum_toPMap_top S.complexifyL2]
        exact hC_spec.isClosed_sdiff
      windingNumber_eq_one := fun z hz ↦ by
        rw [hW_coe] at hz; exact hC_spec.windingNumber_eq_one z hz
      windingNumber_eq_zero := fun z hz ↦ by
        rw [spectrum_toPMap_top, hS_spec, hW_coe, ← spectrum_toPMap_top S.complexifyL2] at hz
        exact hC_spec.windingNumber_eq_zero z hz }
  have h0W_fin : (0 : ℂ) ∉ W_fin := by
    simp only [W_fin, Finset.mem_image, not_exists, not_and]
    intro ν hν h0; exact h0W (Complex.ofReal_eq_zero.mp h0 ▸ hν)
  have hα : ∀ z ∈ W_fin, HasAscent SE.complexifyL2 z 1 := fun z hz ↦ by
    have hz_spec : z ∈ spectrum ℂ SE.complexifyL2 :=
      (spectrum_toPMap_top SE.complexifyL2).symm ▸ hSC_SE.subset_spectrum hz
    have hz0 : z ≠ 0 := fun h0 ↦ h0W_fin (h0 ▸ hz)
    have heig : Module.End.HasEigenvalue SE.complexifyL2.toLinearMap z :=
      (hSE_c_comp.hasEigenvalue_iff_mem_spectrum hz0).mpr hz_spec
    have hker_ne : LinearMap.ker (shiftedCLM SE.complexifyL2 z).toLinearMap ≠ ⊥ := by
      have heq : LinearMap.ker (shiftedCLM SE.complexifyL2 z).toLinearMap =
          Module.End.eigenspace SE.complexifyL2.toLinearMap z := by
        rw [← iteratedKernel_one, ← generalizedEigenspace_def,
          generalizedEigenspace_one_eq_eigenspace]
      rw [heq]
      exact heig.exists_hasEigenvector.elim fun v ⟨hv, hv0⟩ hbot ↦
        hv0 (by simpa [hbot] using hv)
    refine hasAscent_one_of_isSelfAdjoint hSE_c_self ?_
    rwa [iteratedKernel_one]
  have hrank_SE : Module.finrank ℂ (LinearMap.range
      ((SE.complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
      ∑ z ∈ W_fin, algebraicMultiplicity SE.complexifyL2 z 1 :=
    finrank_range_rieszProjection_eq_sum_algebraicMultiplicity hSE_c_comp h0W_fin hSC_SE hα
  have hrp_conj : (SE.complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C =
      Ψ.toContinuousLinearMap.comp
        (((S.complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C).comp
          Ψ.symm.toContinuousLinearMap) := by
    simpa only [← hSE_eq] using rieszProjection_conj Ψ hC_in_S
  rw [hrp_conj, finrank_range_conj Ψ _] at hrank_SE
  rw [hrank_SE]
  have hsum_img : ∑ z ∈ W_fin, algebraicMultiplicity SE.complexifyL2 z 1 =
      ∑ ν ∈ W_dom, algebraicMultiplicity SE.complexifyL2 (ν : ℂ) 1 := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact Complex.ofReal_injective hxy
  rw [hsum_img]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [algebraicMultiplicity_def, ← generalizedEigenspace_def,
    generalizedEigenspace_one_eq_eigenspace, finrank_eigenspace_complexifyL2_ofReal]
  let e_eig : Module.End.eigenspace SE.toLinearMap ν ≃ₗ[ℝ]
      Module.End.eigenspace S.toLinearMap ν :=
    { toFun := fun x ↦ ⟨e.symm x.1, by
        have hx := Module.End.mem_eigenspace_iff.mp x.2
        rw [Module.End.mem_eigenspace_iff, coe_coe]
        change S (e.symm x.1) = ν • e.symm x.1
        have h1 := congrArg e.symm hx
        simpa [SE, map_smul] using h1⟩
      invFun := fun y ↦ ⟨e y.1, by
        have hy := Module.End.mem_eigenspace_iff.mp y.2
        rw [Module.End.mem_eigenspace_iff, coe_coe]
        change SE (e y.1) = ν • e y.1
        have h1 := congrArg e hy
        simpa [SE, map_smul] using h1⟩
      map_add' := fun _ _ ↦ Subtype.ext (e.symm.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (e.symm.map_smul _ _)
      left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }
  exact e_eig.finrank_eq

theorem exists_closedBall_iso_of_isCompact_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {S : X →L[ℝ] X} (hSc : IsCompactOperator S)
    {μ : ℝ} (hμ0 : μ ≠ 0) (heig : Module.End.HasEigenvalue S.toLinearMap μ) :
    ∃ r₀ > 0, r₀ ≤ ‖μ‖ / 2 ∧
      Metric.closedBall (μ : ℂ) r₀ ∩ spectrum ℂ S.complexifyL2 = {(μ : ℂ)} := by
  have hSc_c : IsCompactOperator S.complexifyL2 := (isCompactOperator_complexifyL2_iff S).mpr hSc
  have hμ_mem : (μ : ℂ) ∈ spectrum ℂ S.complexifyL2 := by
    rw [spectrum_complexifyL2_eq_spectrum_complexify, ofReal_mem_spectrum_complexify_iff]
    exact (hSc.hasEigenvalue_iff_mem_spectrum hμ0).mp heig
  have hμc0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
  have hnot : ¬ AccPt (μ : ℂ) (𝓟 (spectrum ℂ S.complexifyL2)) :=
    fun hacc ↦ hμc0 (hSc_c.eq_zero_of_accPt_spectrum hacc)
  rw [accPt_iff_frequently_nhdsNE, not_frequently] at hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnot)
  refine ⟨min (r / 2) (‖μ‖ / 2), lt_min (half_pos hr) (half_pos (norm_pos_iff.mpr hμ0)),
    min_le_right _ _, ?_⟩
  ext z
  simp only [mem_inter_iff, Metric.mem_closedBall, mem_singleton_iff]
  refine ⟨fun ⟨hzb, hzs⟩ ↦ by_contra fun hne ↦ ?_,
    fun h ↦ by subst h; exact ⟨by simpa using (lt_min (half_pos hr)
      (half_pos (norm_pos_iff.mpr hμ0))).le, hμ_mem⟩⟩
  have hzb' : z ∈ Metric.ball (μ : ℂ) r :=
    hzb.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  exact hball (mem_ball.mpr hzb') hne hzs

end ComplexificationTransfer

end ContinuousLinearMap

end
