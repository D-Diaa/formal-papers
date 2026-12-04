/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Balls and Space-Time Cylinders for Fractional Sobolev Spaces

This module establishes Lipschitz boundary regularity for Euclidean open balls and finite-horizon
space-time cylinders `K × (a, b)` over Lipschitz domains and deduces continuous and compact
fractional Sobolev embeddings on bounded cylinders:

  1. **Balls and space-time cylinders as Lipschitz domains**
     (`MeasureTheory.isLipschitzDomain_ball`, `MeasureTheory.isLipschitzDomain_prod_Ioo`, and
     `MeasureTheory.isLipschitzDomain_prod_Ioo_of_isBounded`): proves that open balls in
     finite-dimensional real inner product spaces of dimension `≥ 1` and finite-horizon cylinders
     `K × (a, b)` over Lipschitz domains are Lipschitz domains.
  2. **Continuous and compact embeddings on space-time cylinders**
     (`MeasureTheory.exists_eLpNorm_le_wspNorm_cylinder`,
     `MeasureTheory.exists_eLpNorm_le_wspNorm_cylinder_of_ge`, and
     `MeasureTheory.exists_subseq_tendsto_lp_of_memWsp_cylinder`): deduces critical, subcritical,
     and supercritical continuous `L^r` embeddings and subcritical Rellich–Kondrachov compactness
     on bounded cylinders `K × (a, b)`.

All results rely solely on standard Lean axioms.

## Main declarations

* `MeasureTheory.isLipschitzDomain_ball`
* `MeasureTheory.isLipschitzDomain_prod_Ioo`
* `MeasureTheory.isLipschitzDomain_prod_Ioo_of_isBounded`
* `MeasureTheory.exists_eLpNorm_le_wspNorm_cylinder`
* `MeasureTheory.exists_eLpNorm_le_wspNorm_cylinder_of_ge`
* `MeasureTheory.exists_subseq_tendsto_lp_of_memWsp_cylinder`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Balls and space-time cylinders as Lipschitz domains -/

section Geometry

private lemma finrank_withLp_prod (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] :
    Module.finrank ℝ (WithLp 2 (A × B)) = Module.finrank ℝ A + Module.finrank ℝ B := by
  rw [(WithLp.linearEquiv 2 ℝ (A × B)).finrank_eq, Module.finrank_prod]

private lemma norm_fst_le_of_L2 {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (z : WithLp 2 (A × B)) : ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖z.snd‖]
  nlinarith [norm_nonneg z.fst, norm_nonneg z]

private lemma norm_snd_le_of_L2 {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (z : WithLp 2 (A × B)) : ‖z.snd‖ ≤ ‖z‖ := by
  have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖z.fst‖]
  nlinarith [norm_nonneg z.snd, norm_nonneg z]

private lemma withLp_prod_ext {A B : Type*} {z₁ z₂ : WithLp 2 (A × B)}
    (h1 : z₁.fst = z₂.fst) (h2 : z₁.snd = z₂.snd) : z₁ = z₂ :=
  (WithLp.equiv 2 (A × B)).injective (Prod.ext h1 h2)

private def prodCongrL2 {X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (L₁ : X₁ ≃ₗᵢ[ℝ] Y₁) (L₂ : X₂ ≃ₗᵢ[ℝ] Y₂) :
    WithLp 2 (X₁ × X₂) ≃ₗᵢ[ℝ] WithLp 2 (Y₁ × Y₂) where
  toFun z := WithLp.toLp 2 (L₁ z.fst, L₂ z.snd)
  invFun w := WithLp.toLp 2 (L₁.symm w.fst, L₂.symm w.snd)
  left_inv z := withLp_prod_ext (by simp) (by simp)
  right_inv w := withLp_prod_ext (by simp) (by simp)
  map_add' z₁ z₂ := withLp_prod_ext (by simp) (by simp)
  map_smul' c z := withLp_prod_ext (by simp) (by simp)
  norm_map' z := by
    change ‖WithLp.toLp 2 (L₁ z.fst, L₂ z.snd)‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [L₁.norm_map, L₂.norm_map]

private def prodSwapL2 (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    WithLp 2 (A × B) ≃ₗᵢ[ℝ] WithLp 2 (B × A) where
  toFun z := WithLp.toLp 2 (z.snd, z.fst)
  invFun w := WithLp.toLp 2 (w.snd, w.fst)
  left_inv z := withLp_prod_ext rfl rfl
  right_inv w := withLp_prod_ext rfl rfl
  map_add' z₁ z₂ := withLp_prod_ext rfl rfl
  map_smul' c z := withLp_prod_ext rfl rfl
  norm_map' z := by
    change ‖WithLp.toLp 2 (z.snd, z.fst)‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

private def prodAssocL2 (A B C : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] :
    WithLp 2 (WithLp 2 (A × B) × C) ≃ₗᵢ[ℝ] WithLp 2 (A × WithLp 2 (B × C)) where
  toFun z := WithLp.toLp 2 (z.fst.fst, WithLp.toLp 2 (z.fst.snd, z.snd))
  invFun w := WithLp.toLp 2 (WithLp.toLp 2 (w.fst, w.snd.fst), w.snd.snd)
  left_inv z := withLp_prod_ext (withLp_prod_ext rfl rfl) rfl
  right_inv w := withLp_prod_ext rfl (withLp_prod_ext rfl rfl)
  map_add' z₁ z₂ := withLp_prod_ext rfl (withLp_prod_ext rfl rfl)
  map_smul' c z := withLp_prod_ext rfl (withLp_prod_ext rfl rfl)
  norm_map' z := by
    change ‖WithLp.toLp 2 (z.fst.fst, WithLp.toLp 2 (z.fst.snd, z.snd))‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    ring

private def rot45L2 (E₀ : Type*) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] :
    WithLp 2 (ℝ × WithLp 2 (E₀ × ℝ)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × WithLp 2 (E₀ × ℝ)) :=
  have invol : Function.Involutive (fun w : WithLp 2 (ℝ × WithLp 2 (E₀ × ℝ)) ↦
      WithLp.toLp 2 ((w.fst + w.snd.snd) / Real.sqrt 2,
        WithLp.toLp 2 (w.snd.fst, (w.fst - w.snd.snd) / Real.sqrt 2))) := fun w ↦ by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    refine withLp_prod_ext ?_ (withLp_prod_ext rfl ?_)
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      calc ((w.fst + w.snd.snd) / Real.sqrt 2 + (w.fst - w.snd.snd) / Real.sqrt 2) / Real.sqrt 2
          = (2 * w.fst) / (Real.sqrt 2 * Real.sqrt 2) := by field_simp [hs0]; ring
        _ = w.fst := by rw [hsq]; ring
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      calc ((w.fst + w.snd.snd) / Real.sqrt 2 - (w.fst - w.snd.snd) / Real.sqrt 2) / Real.sqrt 2
          = (2 * w.snd.snd) / (Real.sqrt 2 * Real.sqrt 2) := by field_simp [hs0]; ring
        _ = w.snd.snd := by rw [hsq]; ring
  { toFun := fun w ↦ WithLp.toLp 2
      ((w.fst + w.snd.snd) / Real.sqrt 2,
        WithLp.toLp 2 (w.snd.fst, (w.fst - w.snd.snd) / Real.sqrt 2))
    invFun := fun w ↦ WithLp.toLp 2
      ((w.fst + w.snd.snd) / Real.sqrt 2,
        WithLp.toLp 2 (w.snd.fst, (w.fst - w.snd.snd) / Real.sqrt 2))
    left_inv := invol
    right_inv := invol
    map_add' := fun w₁ w₂ ↦
      withLp_prod_ext (by simp; ring) (withLp_prod_ext rfl (by simp; ring))
    map_smul' := fun c w ↦
      withLp_prod_ext (by simp; ring) (withLp_prod_ext rfl (by simp; ring))
    norm_map' := fun w ↦ by
      change ‖WithLp.toLp 2 ((w.fst + w.snd.snd) / Real.sqrt 2,
        WithLp.toLp 2 (w.snd.fst, (w.fst - w.snd.snd) / Real.sqrt 2))‖ = ‖w‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
        sq_abs, div_pow, Real.sq_sqrt zero_le_two]
      ring }

@[simp]
private lemma prodCongrL2_apply {X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (L₁ : X₁ ≃ₗᵢ[ℝ] Y₁) (L₂ : X₂ ≃ₗᵢ[ℝ] Y₂) (z : WithLp 2 (X₁ × X₂)) :
    prodCongrL2 L₁ L₂ z = WithLp.toLp 2 (L₁ z.fst, L₂ z.snd) := rfl

@[simp]
private lemma prodCongrL2_symm_apply {X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup X₂]
    [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (L₁ : X₁ ≃ₗᵢ[ℝ] Y₁) (L₂ : X₂ ≃ₗᵢ[ℝ] Y₂) (w : WithLp 2 (Y₁ × Y₂)) :
    (prodCongrL2 L₁ L₂).symm w = WithLp.toLp 2 (L₁.symm w.fst, L₂.symm w.snd) := rfl

@[simp]
private lemma prodSwapL2_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (z : WithLp 2 (A × B)) :
    prodSwapL2 A B z = WithLp.toLp 2 (z.snd, z.fst) := rfl

@[simp]
private lemma prodAssocL2_apply {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (z : WithLp 2 (WithLp 2 (A × B) × C)) :
    prodAssocL2 A B C z = WithLp.toLp 2 (z.fst.fst, WithLp.toLp 2 (z.fst.snd, z.snd)) := rfl

@[simp]
private lemma rot45L2_apply {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (w : WithLp 2 (ℝ × WithLp 2 (E₀ × ℝ))) :
    rot45L2 E₀ w = WithLp.toLp 2 ((w.fst + w.snd.snd) / Real.sqrt 2,
      WithLp.toLp 2 (w.snd.fst, (w.fst - w.snd.snd) / Real.sqrt 2)) := rfl

/-- Transport the tangential model space of `Set.IsLipschitzDomain` along a linear isometry. -/
private lemma isLipschitzDomain_congr_model {F E₁ E₂ : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {Ω : Set F} (hΩ : Ω.IsLipschitzDomain E₁) (iso : E₁ ≃ₗᵢ[ℝ] E₂) :
    Ω.IsLipschitzDomain E₂ := by
  rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith] at hΩ ⊢
  intro x hx
  obtain ⟨L, hL⟩ := hΩ x hx
  obtain ⟨e, φ, a, b, hex, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hL
  obtain ⟨ha, hb, hφ0, hLip, hmem⟩ := (Set.isLipschitzChartWith_iff ..).mp hc
  let J : WithLp 2 (ℝ × E₁) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E₂) := prodCongrL2 (.refl ℝ ℝ) iso
  let e' : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₂) := e.trans J.toAffineIsometryEquiv
  let φ' : E₂ → ℝ := φ ∘ iso.symm
  have hLip' : LipschitzWith L φ' := by
    simpa [one_mul] using hLip.comp iso.symm.isometry.lipschitzWith
  refine ⟨L, (Set.isLipschitzDomainAtWith_iff ..).mpr
    ⟨e', φ', a, b, ?_, (Set.isLipschitzChartWith_iff ..).mpr ⟨ha, hb, ?_, hLip', ?_⟩⟩⟩
  · simp [e', hex, J]
  · simp [φ', hφ0]
  · intro z hz
    have hJ_to : J.toAffineIsometryEquiv.symm z = J.symm z :=
      J.toAffineIsometryEquiv.injective (by simp)
    have hJ_symm : e'.symm z = e.symm (J.symm z) := by
      change e.symm (J.toAffineIsometryEquiv.symm z) = _
      rw [hJ_to]
    have hJ_fst : (J.symm z).fst = z.fst := rfl
    have hJ_snd : (J.symm z).snd = iso.symm z.snd := rfl
    have hz' : J.symm z ∈ normalCylinder a b := by
      rw [mem_normalCylinder] at hz ⊢
      rwa [hJ_fst, hJ_snd, iso.symm.norm_map]
    rw [hJ_symm, hmem (J.symm z) hz', hJ_fst, hJ_snd]
    rfl

/-- **Euclidean open balls are Lipschitz domains.**
In any finite-dimensional real inner product space `F` of dimension `n = Module.finrank ℝ F ≥ 1`,
every open ball `Metric.ball c r` of radius `r > 0` is a Lipschitz domain modelled on
`ℝ × EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem isLipschitzDomain_ball
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : 1 ≤ Module.finrank ℝ F) (c : F) {r : ℝ} (hr : 0 < r) :
    (Metric.ball c r).IsLipschitzDomain (EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) := by
  let E' := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))
  have hfin : Module.finrank ℝ F = Module.finrank ℝ (WithLp 2 (ℝ × E')) := by
    rw [finrank_withLp_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  let iso : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E') :=
    (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E'))) (finCongr hfin)
  let g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E') := iso.toAffineIsometryEquiv
  have himg : g '' Metric.ball c r = Metric.ball (g c) r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [mem_ball, g.dist_map] using hx
    · intro hy
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      rw [mem_ball, ← g.dist_map, g.apply_symm_apply]
      exact hy
  have hball : (Metric.ball (g c) r).IsLipschitzDomain E' :=
    (TauCeti.isLipschitzDomainWith_ball (g c) hr (zero_lt_one : (0 : ℝ≥0) < 1)).isLipschitzDomain
  rw [← himg, Set.isLipschitzDomain_image_iff] at hball
  exact hball

/-- Lateral, bottom-cap, and bottom-corner charts for `K × (a, b)` at frontier points with
`z₀.snd < b`. -/
private lemma isLipschitzDomainAtWith_cylinder_of_lt_top
    {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E₀ + 1)
    {K : Set F} (hK : K.IsLipschitzDomain E₀) {a b : ℝ} (hab : a < b)
    {z₀ : WithLp 2 (F × ℝ)}
    (hz₀ : z₀ ∈ frontier (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)))
    (hlt_b : z₀.snd < b) :
    ∃ L : ℝ≥0,
      (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)).IsLipschitzDomainAtWith
        (E := WithLp 2 (E₀ × ℝ)) L z₀ := by
  set Q : Set (WithLp 2 (F × ℝ)) := WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)
  have hQ_open : IsOpen Q :=
    (hK.isOpen.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).fst).inter
      (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).snd)
  have hz₀_cl : z₀ ∈ closure Q := hz₀.1
  have hz₀_notMem : z₀ ∉ Q := by
    rw [frontier, hQ_open.interior_eq] at hz₀; exact hz₀.2
  have hcl_sub : closure Q ⊆ {z : WithLp 2 (F × ℝ) | z.fst ∈ closure K ∧ z.snd ∈ Set.Icc a b} :=
    closure_minimal (fun z hz ↦ ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
      ((isClosed_closure.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).fst).inter
        (isClosed_Icc.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).snd))
  obtain ⟨hx₀_cl, ht₀_le, _⟩ := hcl_sub hz₀_cl
  have hx₀_cases : z₀.fst ∈ K ∨ z₀.fst ∈ frontier K := by
    rw [closure_eq_self_union_frontier] at hx₀_cl; exact hx₀_cl
  rcases lt_or_eq_of_le ht₀_le with ht₀_gt | ht₀_eq
  · -- Case (i): Lateral boundary `z₀.fst ∈ frontier K` and `a < z₀.snd < b`.
    have hx₀_notK : z₀.fst ∉ K := fun hxK ↦ hz₀_notMem ⟨hxK, ht₀_gt, hlt_b⟩
    have hx₀_fr : z₀.fst ∈ frontier K := hx₀_cases.resolve_left hx₀_notK
    obtain ⟨L, hL⟩ :=
      (Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hK) z₀.fst hx₀_fr
    obtain ⟨e, φ, c, d, hex₀, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hL
    obtain ⟨hc_pos, hd_pos, hφ0, hLip, hmem⟩ := (Set.isLipschitzChartWith_iff ..).mp hc
    have he_eq : ∀ x : F, e x = e.linearIsometryEquiv (x - z₀.fst) := fun x ↦ by
      have hv := e.map_vadd z₀.fst (x - z₀.fst)
      simpa [hex₀] using hv
    let E_lat : WithLp 2 (F × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × WithLp 2 (E₀ × ℝ)) :=
      ((AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (F × ℝ)) (-z₀)).trans
        (prodCongrL2 e.linearIsometryEquiv (.refl ℝ ℝ)).toAffineIsometryEquiv).trans
        (prodAssocL2 ℝ E₀ ℝ).toAffineIsometryEquiv
    let r' : ℝ := min d (min (z₀.snd - a) (b - z₀.snd))
    have hr'_pos : 0 < r' := lt_min hd_pos (lt_min (sub_pos.mpr ht₀_gt) (sub_pos.mpr hlt_b))
    let ψ_lat : WithLp 2 (E₀ × ℝ) → ℝ := fun p ↦ φ p.fst
    have hLip_lat : LipschitzWith L ψ_lat := by
      refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
      refine (hLip.dist_le_mul p₁.fst p₂.fst).trans ?_
      gcongr
      simpa [dist_eq_norm] using norm_fst_le_of_L2 (p₁ - p₂)
    refine ⟨L, (Set.isLipschitzDomainAtWith_iff ..).mpr ⟨E_lat, ψ_lat, c, r', ?_,
      (Set.isLipschitzChartWith_iff ..).mpr ⟨hc_pos, hr'_pos, ?_, hLip_lat, ?_⟩⟩⟩
    · simp [E_lat]
    · simp [ψ_lat, hφ0]
    · intro w hw
      rw [mem_normalCylinder] at hw
      obtain ⟨hw1, hw2, hw3⟩ := hw
      have hw_fst_norm : ‖w.snd.fst‖ < d :=
        (norm_fst_le_of_L2 w.snd).trans_lt (hw3.trans_le (min_le_left _ _))
      have hw_snd_abs : |w.snd.snd| < min (z₀.snd - a) (b - z₀.snd) := by
        have hle := (norm_snd_le_of_L2 w.snd).trans_lt (hw3.trans_le (min_le_right _ _))
        rwa [Real.norm_eq_abs] at hle
      have hsymm : E_lat.symm w =
          WithLp.toLp 2 (e.symm (WithLp.toLp 2 (w.fst, w.snd.fst)), w.snd.snd + z₀.snd) := by
        refine E_lat.injective ?_
        rw [AffineIsometryEquiv.apply_symm_apply]
        set u₀ : WithLp 2 (ℝ × E₀) := WithLp.toLp 2 (w.fst, w.snd.fst)
        have he_sub : -(e.linearIsometryEquiv z₀.fst) + e.linearIsometryEquiv (e.symm u₀) = u₀ := by
          rw [add_comm, ← sub_eq_add_neg, ← map_sub, ← he_eq, AffineIsometryEquiv.apply_symm_apply]
        have he1 : -(e.linearIsometryEquiv z₀.fst).fst + (e.linearIsometryEquiv (e.symm u₀)).fst =
            w.fst := congrArg WithLp.fst he_sub
        have he2 : -(e.linearIsometryEquiv z₀.fst).snd + (e.linearIsometryEquiv (e.symm u₀)).snd =
            w.snd.fst := congrArg WithLp.snd he_sub
        refine withLp_prod_ext ?_ (withLp_prod_ext ?_ ?_)
        · simp [E_lat, he1]
        · simp [E_lat, he2]
        · simp [E_lat]
      have ht_mem : (E_lat.symm w).snd ∈ Set.Ioo a b := by
        rw [hsymm, WithLp.toLp_snd, mem_Ioo]
        have h1 : |w.snd.snd| < z₀.snd - a := hw_snd_abs.trans_le (min_le_left _ _)
        have h2 : |w.snd.snd| < b - z₀.snd := hw_snd_abs.trans_le (min_le_right _ _)
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
      have hwcyl : WithLp.toLp 2 (w.fst, w.snd.fst) ∈ normalCylinder c d := by
        rw [mem_normalCylinder]; exact ⟨hw1, hw2, hw_fst_norm⟩
      change (E_lat.symm w).fst ∈ K ∧ (E_lat.symm w).snd ∈ Set.Ioo a b ↔ _
      rw [and_iff_left ht_mem, hsymm, WithLp.toLp_fst, hmem _ hwcyl]
      rfl
  · -- Bottom boundary `z₀.snd = a`: either horizontal cap (`z₀.fst ∈ K`) or corner edge.
    have ht₀ : z₀.snd = a := ht₀_eq.symm
    rcases hx₀_cases with hx₀_K | hx₀_fr
    · -- Case (ii): Horizontal cap `z₀.fst ∈ K` and `z₀.snd = a`.
      obtain ⟨r_ball, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hK.isOpen z₀.fst hx₀_K
      have hfin_iso : Module.finrank ℝ F = Module.finrank ℝ (WithLp 2 (E₀ × ℝ)) := by
        rw [finrank_withLp_prod, Module.finrank_self, hdim]
      let iso : F ≃ₗᵢ[ℝ] WithLp 2 (E₀ × ℝ) :=
        (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ (WithLp 2 (E₀ × ℝ)))
          (finCongr hfin_iso)
      let E_cap : WithLp 2 (F × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × WithLp 2 (E₀ × ℝ)) :=
        ((AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (F × ℝ)) (-z₀)).trans
          (prodSwapL2 F ℝ).toAffineIsometryEquiv).trans
          (prodCongrL2 (.refl ℝ ℝ) iso).toAffineIsometryEquiv
      refine ⟨0, (Set.isLipschitzDomainAtWith_iff ..).mpr ⟨E_cap, fun _ ↦ 0, b - a, r_ball, ?_,
        (Set.isLipschitzChartWith_iff ..).mpr
          ⟨sub_pos.mpr hab, hr_pos, rfl, LipschitzWith.const 0, ?_⟩⟩⟩
      · simp [E_cap]
      · intro w hw
        rw [mem_normalCylinder] at hw
        obtain ⟨_, hw2, hw3⟩ := hw
        have hsymm : E_cap.symm w = WithLp.toLp 2 (iso.symm w.snd + z₀.fst, w.fst + a) := by
          refine E_cap.injective ?_
          rw [AffineIsometryEquiv.apply_symm_apply]
          exact withLp_prod_ext (by simp [E_cap, ht₀]) (by simp [E_cap])
        have hx_in_K : (E_cap.symm w).fst ∈ K := by
          refine hball_sub ?_
          rw [mem_ball, dist_eq_norm, hsymm, WithLp.toLp_fst, add_sub_cancel_right,
            iso.symm.norm_map]
          exact hw3
        change (E_cap.symm w).fst ∈ K ∧ (E_cap.symm w).snd ∈ Set.Ioo a b ↔ 0 < w.fst
        rw [and_iff_right hx_in_K, hsymm, WithLp.toLp_snd, mem_Ioo]
        exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩
    · -- Case (iii): Corner edge `z₀.fst ∈ frontier K` and `z₀.snd = a`.
      obtain ⟨L, hL⟩ :=
        (Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hK) z₀.fst hx₀_fr
      obtain ⟨e, φ, c, d, hex₀, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hL
      obtain ⟨hc_pos, hd_pos, hφ0, hLip, hmem⟩ := (Set.isLipschitzChartWith_iff ..).mp hc
      have he_eq : ∀ x : F, e x = e.linearIsometryEquiv (x - z₀.fst) := fun x ↦ by
        have hv := e.map_vadd z₀.fst (x - z₀.fst)
        simpa [hex₀] using hv
      let E_cor : WithLp 2 (F × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × WithLp 2 (E₀ × ℝ)) :=
        (((AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (F × ℝ)) (-z₀)).trans
          (prodCongrL2 e.linearIsometryEquiv (.refl ℝ ℝ)).toAffineIsometryEquiv).trans
          (prodAssocL2 ℝ E₀ ℝ).toAffineIsometryEquiv).trans
          (rot45L2 E₀).toAffineIsometryEquiv
      let K_lip : ℝ≥0 := ⟨Real.sqrt 2 * (L : ℝ) + 1, by positivity⟩
      let ψ_cor : WithLp 2 (E₀ × ℝ) → ℝ :=
        fun p ↦ max (Real.sqrt 2 * φ p.fst - p.snd) p.snd
      have hLip_cor : LipschitzWith K_lip ψ_cor := by
        refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
        have hd_fst : dist p₁.fst p₂.fst ≤ ‖p₁ - p₂‖ := by
          simpa [dist_eq_norm] using norm_fst_le_of_L2 (p₁ - p₂)
        have hd_φ : |φ p₁.fst - φ p₂.fst| ≤ (L : ℝ) * ‖p₁ - p₂‖ := by
          rw [← Real.dist_eq]
          exact (hLip.dist_le_mul p₁.fst p₂.fst).trans
            (mul_le_mul_of_nonneg_left hd_fst L.coe_nonneg)
        have hd_snd : |p₁.snd - p₂.snd| ≤ ‖p₁ - p₂‖ := by
          simpa [Real.norm_eq_abs] using norm_snd_le_of_L2 (p₁ - p₂)
        rw [Real.dist_eq, dist_eq_norm]
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
        · have hsub : (Real.sqrt 2 * φ p₁.fst - p₁.snd) - (Real.sqrt 2 * φ p₂.fst - p₂.snd) =
              Real.sqrt 2 * (φ p₁.fst - φ p₂.fst) - (p₁.snd - p₂.snd) := by ring
          rw [hsub]
          calc |Real.sqrt 2 * (φ p₁.fst - φ p₂.fst) - (p₁.snd - p₂.snd)|
              ≤ |Real.sqrt 2 * (φ p₁.fst - φ p₂.fst)| + |p₁.snd - p₂.snd| := abs_sub _ _
            _ = Real.sqrt 2 * |φ p₁.fst - φ p₂.fst| + |p₁.snd - p₂.snd| := by
                  rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
            _ ≤ Real.sqrt 2 * ((L : ℝ) * ‖p₁ - p₂‖) + ‖p₁ - p₂‖ := by gcongr
            _ = (K_lip : ℝ) * ‖p₁ - p₂‖ := by
                  change _ = (Real.sqrt 2 * (L : ℝ) + 1) * ‖p₁ - p₂‖; ring
        · refine hd_snd.trans ?_
          change ‖p₁ - p₂‖ ≤ (Real.sqrt 2 * (L : ℝ) + 1) * ‖p₁ - p₂‖
          nlinarith [norm_nonneg (p₁ - p₂),
            mul_nonneg (Real.sqrt_nonneg 2) L.coe_nonneg]
      let δ : ℝ := min d (min c (b - a)) / 3
      have hδ_pos : 0 < δ := div_pos (lt_min hd_pos (lt_min hc_pos (sub_pos.mpr hab))) (by norm_num)
      have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      have hsqrt2_pos : 0 < Real.sqrt 2 := zero_lt_one.trans hsqrt2_gt_one
      refine ⟨K_lip, (Set.isLipschitzDomainAtWith_iff ..).mpr ⟨E_cor, ψ_cor, δ, δ, ?_,
        (Set.isLipschitzChartWith_iff ..).mpr ⟨hδ_pos, hδ_pos, ?_, hLip_cor, ?_⟩⟩⟩
      · simp [E_cor]
      · simp [ψ_cor, hφ0]
      · intro w hw
        rw [mem_normalCylinder] at hw
        obtain ⟨hw1, hw2, hw3⟩ := hw
        set u : ℝ := w.fst
        set y : E₀ := w.snd.fst
        set v : ℝ := w.snd.snd
        set s : ℝ := (u + v) / Real.sqrt 2
        set τ : ℝ := (u - v) / Real.sqrt 2
        have hy_norm : ‖y‖ < d :=
          (norm_fst_le_of_L2 w.snd).trans_lt
            (hw3.trans_le ((div_le_self (by positivity) (by norm_num)).trans (min_le_left _ _)))
        have hv_abs : |v| < δ := by
          simpa [v, Real.norm_eq_abs] using (norm_snd_le_of_L2 w.snd).trans_lt hw3
        have hu_abs : |u| < δ := abs_lt.mpr ⟨hw1, hw2⟩
        have hs_abs : |s| < c := by
          have h1 : |s| ≤ |u + v| := by
            dsimp only [s]
            rw [abs_div, abs_of_pos hsqrt2_pos]
            exact div_le_self (abs_nonneg _) hsqrt2_gt_one.le
          have h2 : |u + v| < 2 * δ := (abs_add_le u v).trans_lt (by linarith)
          have h3 : 2 * δ < c := by
            have hle : min d (min c (b - a)) ≤ c := (min_le_right _ _).trans (min_le_left _ _)
            dsimp only [δ]; linarith
          exact h1.trans_lt (h2.trans h3)
        have hτ_lt : τ < b - a := by
          have h1 : τ ≤ |u - v| := by
            refine (le_abs_self τ).trans ?_
            dsimp only [τ]
            rw [abs_div, abs_of_pos hsqrt2_pos]
            exact div_le_self (abs_nonneg _) hsqrt2_gt_one.le
          have h2 : |u - v| < 2 * δ := (abs_sub u v).trans_lt (by linarith)
          have h3 : 2 * δ < b - a := by
            have hle : min d (min c (b - a)) ≤ b - a :=
              (min_le_right _ _).trans (min_le_right _ _)
            dsimp only [δ]; linarith
          exact h1.trans_lt (h2.trans h3)
        have hsymm : E_cor.symm w =
            WithLp.toLp 2 (e.symm (WithLp.toLp 2 (s, y)), τ + a) := by
          refine E_cor.injective ?_
          rw [AffineIsometryEquiv.apply_symm_apply]
          set u₀ : WithLp 2 (ℝ × E₀) := WithLp.toLp 2 (s, y)
          have he_sub : -(e.linearIsometryEquiv z₀.fst) +
              e.linearIsometryEquiv (e.symm u₀) = u₀ := by
            rw [add_comm, ← sub_eq_add_neg, ← map_sub, ← he_eq,
              AffineIsometryEquiv.apply_symm_apply]
          have he1 : -(e.linearIsometryEquiv z₀.fst).fst +
              (e.linearIsometryEquiv (e.symm u₀)).fst = s := congrArg WithLp.fst he_sub
          have he2 : -(e.linearIsometryEquiv z₀.fst).snd +
              (e.linearIsometryEquiv (e.symm u₀)).snd = y := congrArg WithLp.snd he_sub
          have hrot : rot45L2 E₀ (rot45L2 E₀ w) = w := (rot45L2 E₀).left_inv w
          have hrot_eq : rot45L2 E₀ w = WithLp.toLp 2 (s, WithLp.toLp 2 (y, τ)) := rfl
          have hE1 : E_cor (WithLp.toLp 2 (e.symm u₀, τ + a)) =
              rot45L2 E₀ (WithLp.toLp 2 (s, WithLp.toLp 2 (y, τ))) := by
            change rot45L2 E₀ (prodAssocL2 ℝ E₀ ℝ
              (prodCongrL2 e.linearIsometryEquiv (.refl ℝ ℝ)
                (-z₀ + WithLp.toLp 2 (e.symm u₀, τ + a)))) = _
            congr 1
            refine withLp_prod_ext ?_ (withLp_prod_ext ?_ ?_)
            · simp [he1]
            · simp [he2]
            · simp [ht₀]
          rw [hE1, ← hrot_eq, hrot]
        have hsymm_fst : (E_cor.symm w).fst = e.symm (WithLp.toLp 2 (s, y)) := by
          rw [hsymm, WithLp.toLp_fst]
        have hsymm_snd : (E_cor.symm w).snd = τ + a := by
          rw [hsymm, WithLp.toLp_snd]
        have hscyl : WithLp.toLp 2 (s, y) ∈ normalCylinder c d := by
          rw [mem_normalCylinder]
          exact ⟨(abs_lt.mp hs_abs).1, (abs_lt.mp hs_abs).2, hy_norm⟩
        change (E_cor.symm w).fst ∈ K ∧ (E_cor.symm w).snd ∈ Set.Ioo a b ↔ ψ_cor w.snd < w.fst
        rw [hsymm_fst, hsymm_snd, hmem _ hscyl, mem_Ioo]
        have hτ_b : τ + a < b := by linarith
        have h_s_iff : φ y < s ↔ Real.sqrt 2 * φ y - v < u := by
          dsimp only [s]
          rw [lt_div_iff₀ hsqrt2_pos]
          constructor <;> intro h <;> linarith
        have h_τ_iff : a < τ + a ↔ v < u := by
          dsimp only [τ]
          constructor
          · intro h
            have h0 : 0 < (u - v) / Real.sqrt 2 := by linarith
            linarith [(div_pos_iff_of_pos_right hsqrt2_pos).mp h0]
          · intro h
            have h0 : 0 < (u - v) / Real.sqrt 2 := div_pos (by linarith) hsqrt2_pos
            linarith
        dsimp only [ψ_cor]
        rw [max_lt_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h_s_iff.mp h1, h_τ_iff.mp h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h_s_iff.mpr h1, h_τ_iff.mpr h2, hτ_b⟩⟩

/-- **Space-time cylinders over Lipschitz domains are Lipschitz domains.**
If `F` and `E₀` are finite-dimensional real inner product spaces with
`Module.finrank ℝ F = Module.finrank ℝ E₀ + 1`, `K : Set F` is a Lipschitz domain modelled on
`ℝ × E₀`, and `a < b`, then the space-time cylinder
`WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)` is a Lipschitz domain modelled on
`ℝ × WithLp 2 (E₀ × ℝ)`. -/
theorem isLipschitzDomain_prod_Ioo
    {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E₀ + 1)
    {K : Set F} (hK : K.IsLipschitzDomain E₀) {a b : ℝ} (hab : a < b) :
    (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)).IsLipschitzDomain (WithLp 2 (E₀ × ℝ)) := by
  set Q : Set (WithLp 2 (F × ℝ)) := WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)
  rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith]
  intro z₀ hz₀
  have hQ_open : IsOpen Q :=
    (hK.isOpen.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).fst).inter
      (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).snd)
  have hcl_sub : closure Q ⊆ {z : WithLp 2 (F × ℝ) | z.fst ∈ closure K ∧ z.snd ∈ Set.Icc a b} :=
    closure_minimal (fun z hz ↦ ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
      ((isClosed_closure.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).fst).inter
        (isClosed_Icc.preimage (WithLp.prod_continuous_ofLp 2 F ℝ).snd))
  have ht₀_le_b : z₀.snd ≤ b := (hcl_sub hz₀.1).2.2
  rcases lt_or_eq_of_le ht₀_le_b with hlt_b | heq_b
  · exact isLipschitzDomainAtWith_cylinder_of_lt_top hdim hK hab hz₀ hlt_b
  · -- Reduce top cap/corner `z₀.snd = b` to `z₀'.snd = a < b` via time reflection.
    let R_t : WithLp 2 (F × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (F × ℝ) :=
      (prodCongrL2 (.refl ℝ F) (LinearIsometryEquiv.neg ℝ)).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (F × ℝ)) (WithLp.toLp 2 (0, a + b)))
    have hR_fst : ∀ z : WithLp 2 (F × ℝ), (R_t z).fst = z.fst := fun z ↦ by
      simp [R_t, prodCongrL2]
    have hR_snd : ∀ z : WithLp 2 (F × ℝ), (R_t z).snd = a + b - z.snd := fun z ↦ by
      simp [R_t, prodCongrL2]; ring
    have hR_inv : ∀ z : WithLp 2 (F × ℝ), R_t (R_t z) = z := fun z ↦
      withLp_prod_ext (by simp [hR_fst]) (by simp [hR_snd])
    have hmem_Q : ∀ z : WithLp 2 (F × ℝ), z ∈ Q ↔ z.fst ∈ K ∧ a < z.snd ∧ z.snd < b :=
      fun _ ↦ Iff.rfl
    have hR_Q : R_t '' Q = Q := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hmem_Q] at hw ⊢
        exact ⟨by rw [hR_fst]; exact hw.1, by rw [hR_snd]; linarith [hw.2.2],
          by rw [hR_snd]; linarith [hw.2.1]⟩
      · intro hz
        refine ⟨R_t z, ?_, hR_inv z⟩
        rw [hmem_Q] at hz ⊢
        exact ⟨by rw [hR_fst]; exact hz.1, by rw [hR_snd]; linarith [hz.2.2],
          by rw [hR_snd]; linarith [hz.2.1]⟩
    have hz₀' : R_t z₀ ∈ frontier Q := by
      rw [← hR_Q, ← R_t.coe_toHomeomorph, ← R_t.toHomeomorph.image_frontier, R_t.coe_toHomeomorph]
      exact mem_image_of_mem R_t hz₀
    have hlt_b' : (R_t z₀).snd < b := by rw [hR_snd, heq_b]; linarith
    obtain ⟨L, hL⟩ := isLipschitzDomainAtWith_cylinder_of_lt_top hdim hK hab hz₀' hlt_b'
    obtain ⟨e', ψ', c', d', hex', hc'⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hL
    obtain ⟨hc_pos, hd_pos, hψ0, hLip', hmem'⟩ := (Set.isLipschitzChartWith_iff ..).mp hc'
    refine ⟨L, (Set.isLipschitzDomainAtWith_iff ..).mpr ⟨R_t.trans e', ψ', c', d', ?_,
      (Set.isLipschitzChartWith_iff ..).mpr ⟨hc_pos, hd_pos, hψ0, hLip', ?_⟩⟩⟩
    · simpa using hex'
    · intro w hw
      have hsymm : (R_t.trans e').symm w = R_t.symm (e'.symm w) := rfl
      have hR_symm : ∀ u, R_t.symm u = R_t u := fun u ↦
        R_t.injective (by rw [AffineIsometryEquiv.apply_symm_apply, hR_inv])
      rw [hsymm, hR_symm, ← hmem' w hw, hmem_Q, hmem_Q, hR_fst, hR_snd]
      exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩,
        fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩

private lemma nonempty_frontier_of_nonempty_isBounded {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] {K : Set F} (hne : K.Nonempty)
    (hb : Bornology.IsBounded K) : (frontier K).Nonempty := by
  by_contra hfr_empty
  rw [not_nonempty_iff_eq_empty] at hfr_empty
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr_empty) with rfl | rfl
  · exact not_nonempty_empty hne
  · obtain ⟨v, hv⟩ := exists_ne (0 : F)
    obtain ⟨M_b, hMb⟩ := hb.subset_ball (0 : F)
    have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : ((max M_b 1 + 1) / ‖v‖) • v ∈ Metric.ball (0 : F) M_b := hMb (mem_univ _)
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith [le_max_right M_b 1]) hpos_v),
      div_mul_cancel₀ _ hpos_v.ne'] at hmem
    linarith [le_max_left M_b 1]

/-- **Space-time cylinders over nonempty bounded Lipschitz domains.**
When `1 ≤ Module.finrank ℝ F` and `K : Set F` is a nonempty bounded Lipschitz domain modelled on
`ℝ × E₀`, the dimension relation `Module.finrank ℝ F = Module.finrank ℝ E₀ + 1` holds
automatically, so `K × (a, b)` is a Lipschitz domain modelled on `ℝ × WithLp 2 (E₀ × ℝ)` for
every `a < b`. -/
theorem isLipschitzDomain_prod_Ioo_of_isBounded
    {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (hdim : 1 ≤ Module.finrank ℝ F) {K : Set F} (hK : K.IsLipschitzDomain E₀)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) {a b : ℝ} (hab : a < b) :
    (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)).IsLipschitzDomain (WithLp 2 (E₀ × ℝ)) := by
  have hNontriv : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim))
  obtain ⟨z₀, hz₀⟩ := nonempty_frontier_of_nonempty_isBounded hne hb
  obtain ⟨g₀, -, -, -, -, -, -⟩ :=
    Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hK z₀ hz₀
  have hdim_eq : Module.finrank ℝ F = Module.finrank ℝ E₀ + 1 := by
    rw [g₀.linearIsometryEquiv.toLinearEquiv.finrank_eq, finrank_withLp_prod, Module.finrank_self,
      add_comm]
  exact isLipschitzDomain_prod_Ioo hdim_eq hK hab

end Geometry

/-! ### Section 2: Continuous and compact embeddings on space-time cylinders -/

section CylinderEmbeddings

private lemma isBounded_cylinder {F : Type*} [NormedAddCommGroup F] {K : Set F}
    (hb : Bornology.IsBounded K) (a b : ℝ) :
    Bornology.IsBounded (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) := by
  obtain ⟨R₁, hR₁⟩ := hb.subset_ball (0 : F)
  set R₂ : ℝ := |a| + |b| + 1
  set R : ℝ := |R₁| + R₂ + 1
  refine (Metric.isBounded_ball (x := (0 : WithLp 2 (F × ℝ))) (r := R)).subset
    fun z ⟨hz1, hz2⟩ ↦ ?_
  have h1 : ‖z.fst‖ < R₁ := by simpa [mem_ball, dist_zero_right] using hR₁ hz1
  obtain ⟨ha_lt, hb_lt⟩ := mem_Ioo.mp hz2
  change a < z.snd at ha_lt
  change z.snd < b at hb_lt
  have h2 : ‖z.snd‖ < R₂ := by
    change |z.snd| < R₂
    rw [abs_lt]
    exact ⟨by dsimp only [R₂]; linarith [neg_abs_le a, abs_nonneg b],
      by dsimp only [R₂]; linarith [le_abs_self b, abs_nonneg a]⟩
  have hR1 : R₁ ≤ |R₁| := le_abs_self R₁
  have hR2_nn : 0 ≤ R₂ := by dsimp only [R₂]; positivity
  rw [mem_ball, dist_zero_right]
  have hsq : ‖z‖ ^ 2 < R ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hsq1 : ‖z.fst‖ ^ 2 < |R₁| ^ 2 + 1 / 2 := by
      have hlt : ‖z.fst‖ ≤ |R₁| := h1.le.trans hR1
      nlinarith [norm_nonneg z.fst, abs_nonneg R₁]
    have hsq2 : ‖z.snd‖ ^ 2 < R₂ ^ 2 + 1 / 2 := by
      nlinarith [norm_nonneg z.snd]
    dsimp only [R]
    nlinarith [abs_nonneg R₁]
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  nlinarith [norm_nonneg z]

private lemma isLipschitzDomain_cylinder_euclidean {F E₀ : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] {K : Set F}
    (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K) {a b : ℝ} (hab : a < b) :
    (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := by
  set Q : Set (WithLp 2 (F × ℝ)) := WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have hQ_empty : Q = ∅ := by ext z; simp [Q]
    rw [hQ_empty, Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith]
    intro z hz
    rw [frontier_empty] at hz
    exact False.elim hz
  rcases subsingleton_or_nontrivial F with hsub | hNontriv
  · have hK_univ : K = Set.univ := by
      obtain ⟨x₀, hx₀⟩ := hne; ext x; simp [Subsingleton.elim x x₀, hx₀]
    let c₀ : WithLp 2 (F × ℝ) := WithLp.toLp 2 (0, (a + b) / 2)
    have hQ_ball : Q = Metric.ball c₀ ((b - a) / 2) := by
      ext z
      have hfst0 : z.fst = 0 := Subsingleton.elim _ _
      have hdist : dist z c₀ = |z.snd - (a + b) / 2| := by
        rw [dist_eq_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [c₀, hfst0, Real.norm_eq_abs, sq_abs]
      change z.fst ∈ K ∧ z.snd ∈ Set.Ioo a b ↔ dist z c₀ < (b - a) / 2
      rw [hK_univ, hdist, mem_Ioo, abs_lt]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨mem_univ _, by linarith, by linarith⟩⟩
    have hdim_Z : 1 ≤ Module.finrank ℝ (WithLp 2 (F × ℝ)) := by
      rw [finrank_withLp_prod, Module.finrank_self]; omega
    have hball := isLipschitzDomain_ball hdim_Z c₀ (half_pos (sub_pos.mpr hab))
    rw [← hQ_ball] at hball
    have hfin0 : Module.finrank ℝ (WithLp 2 (F × ℝ)) - 1 = Module.finrank ℝ F := by
      rw [finrank_withLp_prod, Module.finrank_self]; omega
    exact isLipschitzDomain_congr_model hball
      ((stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _)
        (finCongr (by simp [hfin0])))
  · have hdim_F : 1 ≤ Module.finrank ℝ F := Nat.succ_le_of_lt Module.finrank_pos
    have hcyl := isLipschitzDomain_prod_Ioo_of_isBounded hdim_F hK hne hb hab
    obtain ⟨z₀, hz₀⟩ := nonempty_frontier_of_nonempty_isBounded hne hb
    obtain ⟨g₀, -, -, -, -, -, -⟩ :=
      Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hK z₀ hz₀
    have hfin_eq : Module.finrank ℝ (WithLp 2 (E₀ × ℝ)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := by
      rw [finrank_withLp_prod, Module.finrank_self, finrank_euclideanSpace_fin,
        g₀.linearIsometryEquiv.toLinearEquiv.finrank_eq, finrank_withLp_prod, Module.finrank_self,
        add_comm]
    exact isLipschitzDomain_congr_model hcyl
      ((stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _) (finCongr hfin_eq))

/-- **Continuous fractional Sobolev embedding on bounded space-time cylinders (subcritical and
critical regime).**
For bounded `K : Set F` with `K.IsLipschitzDomain E₀`, `a < b`, `1 ≤ p`, `0 < s < 1`,
`s * p < Module.finrank ℝ F + 1`, and `1 ≤ r ≤ fracSobolevConj (Module.finrank ℝ F + 1) s p`,
`W^{s,p}(K × (a, b))` embeds continuously into `L^r(K × (a, b))`. -/
theorem exists_eLpNorm_le_wspNorm_cylinder
    {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀]
    {K : Set F} (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K)
    {a b p s r : ℝ} (hab : a < b) (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < (Module.finrank ℝ F + 1 : ℕ)) (hr1 : 1 ≤ r)
    (hrp : r ≤ fracSobolevConj (Module.finrank ℝ F + 1) s p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : WithLp 2 (F × ℝ) → ℝ},
      MemWsp p s (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) u →
        MemLp u (ENNReal.ofReal r)
            (volume.restrict (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b))) ∧
          (eLpNorm u (ENNReal.ofReal r)
              (volume.restrict (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)))).toReal ≤
            C * wspNorm p s (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) u := by
  have hdim_Z : Module.finrank ℝ (WithLp 2 (F × ℝ)) = Module.finrank ℝ F + 1 := by
    rw [finrank_withLp_prod, Module.finrank_self]
  exact exists_eLpNorm_le_wspNorm_of_isLipschitzDomain
    (isLipschitzDomain_cylinder_euclidean hK hb hab) (isBounded_cylinder hb a b)
    hp hs0 hs1 (hdim_Z.symm ▸ hsp) hr1 (hdim_Z.symm ▸ hrp)

/-- **Continuous fractional Sobolev embedding on bounded space-time cylinders (critical and
supercritical regime).**
When `(Module.finrank ℝ F + 1 : ℕ) ≤ s * p`, `W^{s,p}(K × (a, b))` embeds continuously into
`L^r(K × (a, b))` for every finite `1 ≤ r`. -/
theorem exists_eLpNorm_le_wspNorm_cylinder_of_ge
    {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀]
    {K : Set F} (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K)
    {a b p s r : ℝ} (hab : a < b) (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : ((Module.finrank ℝ F + 1 : ℕ) : ℝ) ≤ s * p) (hr1 : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : WithLp 2 (F × ℝ) → ℝ},
      MemWsp p s (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) u →
        MemLp u (ENNReal.ofReal r)
            (volume.restrict (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b))) ∧
          (eLpNorm u (ENNReal.ofReal r)
              (volume.restrict (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)))).toReal ≤
            C * wspNorm p s (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) u := by
  have hdim_Z : Module.finrank ℝ (WithLp 2 (F × ℝ)) = Module.finrank ℝ F + 1 := by
    rw [finrank_withLp_prod, Module.finrank_self]
  exact exists_eLpNorm_le_wspNorm_of_isLipschitzDomain_of_ge
    (isLipschitzDomain_cylinder_euclidean hK hb hab) (isBounded_cylinder hb a b)
    (by omega) hp hs0 hs1 (hdim_Z.symm ▸ hsp) hr1

/-- **Compact fractional Sobolev embedding on bounded space-time cylinders.**
When `s * p < Module.finrank ℝ F + 1` and `1 ≤ r < fracSobolevConj (Module.finrank ℝ F + 1) s p`,
every sequence bounded in `W^{s,p}(K × (a, b))` admits a strictly increasing subsequence converging
almost everywhere and strongly in `L^r(K × (a, b))` to a limit in `W^{s,p}(K × (a, b))`. -/
theorem exists_subseq_tendsto_lp_of_memWsp_cylinder
    {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀]
    {K : Set F} (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K)
    {a b p s r M : ℝ} (hab : a < b) (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < (Module.finrank ℝ F + 1 : ℕ)) (hr1 : 1 ≤ r)
    (hrp : r < fracSobolevConj (Module.finrank ℝ F + 1) s p)
    {u : ℕ → WithLp 2 (F × ℝ) → ℝ}
    (hu : ∀ k, MemWsp p s (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) (u k))
    (hM : ∀ k, wspNorm p s (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) (u k) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : WithLp 2 (F × ℝ) → ℝ),
      StrictMono φ ∧
      MemWsp p s (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)) v ∧
      (∀ᵐ z ∂volume.restrict (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)),
        Tendsto (fun k ↦ u (φ k) z) atTop (𝓝 (v z))) ∧
      Tendsto (fun k ↦ eLpNorm (u (φ k) - v) (ENNReal.ofReal r)
        (volume.restrict (WithLp.equiv 2 (F × ℝ) ⁻¹' (K ×ˢ Set.Ioo a b)))) atTop (𝓝 0) := by
  have hdim_Z : Module.finrank ℝ (WithLp 2 (F × ℝ)) = Module.finrank ℝ F + 1 := by
    rw [finrank_withLp_prod, Module.finrank_self]
  exact exists_subseq_tendsto_lp_of_memWsp_isLipschitzDomain
    (isLipschitzDomain_cylinder_euclidean hK hb hab) (isBounded_cylinder hb a b)
    hp hs0 hs1 (hdim_Z.symm ▸ hsp) hr1 (hdim_Z.symm ▸ hrp) hu hM

end CylinderEmbeddings

end MeasureTheory
