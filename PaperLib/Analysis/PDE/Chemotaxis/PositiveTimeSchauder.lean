/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.ClampedContinuation

import PaperLib.Analysis.ParabolicCauchyRegularity.TemporalCutoff
import PaperLib.Analysis.PDE.Chemotaxis.NeumannGreenPairing
import PaperLib.Analysis.PDE.ParabolicHolderCommutator

/-!
# Positive-Time Interior Parabolic Schauder Smoothing for Clamped Chemotaxis

This module proves interior-in-time (`[r, T]`, `0 < r < T`) `ParabolicC2HolderSpace (1 / 2)`
smoothing for smoothly clamped chemotaxis systems on smooth bounded domains `Ω ⊆ ℝⁿ` (`n ≥ 2`),
completely independent of the `C^{2, 1/2}` regularity of the initial data `(U(·, 0), V(·, 0))`,
together with global `C⁰` Lipschitz dependence of the canonicalized slab restrictions on
`closure Ω × [r, T]`.

## Main results

* `PaperLib.Analysis.PDE.hasSliceNeu_restrictL`: preservation of homogeneous Neumann boundary
  conditions on spatial slices under parabolic slab restriction `restrictL`.
* `PaperLib.Analysis.PDE.exists_clamped_chemotaxis_positiveTime_schauder`: positive-time `[r₀, T]`
  canonical Schauder smoothing bound `C_pos * (1 + r₀ ^ (-64))` depending only on `B_dom` and the
  clamped coefficients, plus `C⁰` difference control on `closure Ω × [r, T]`.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations of
  Parabolic Type*, Amer. Math. Soc., 1968.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Metric Set Topology InnerProductSpace TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BoundedContinuousFunction ContDiff Gradient Laplacian NNReal

section PositiveTimeSmoothing

private lemma cutoff_scale_rpow_le {σ : ℝ} (hσ : 0 < σ) :
    1 + σ⁻¹ + σ ^ (-(5 / 4 : ℝ)) ≤ 3 * (1 + σ ^ (-2 : ℝ)) := by
  by_cases h1 : 1 ≤ σ
  · have hi : σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hr : σ ^ (-(5 / 4 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hσ.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num))
    linarith only [hi, hr, Real.rpow_nonneg hσ.le (-2 : ℝ)]
  · have hlt := le_of_not_ge h1
    have hi : σ⁻¹ ≤ σ ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hσ hlt (by norm_num)
    have hr : σ ^ (-(5 / 4 : ℝ)) ≤ σ ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hσ hlt (by norm_num)
    linarith only [hi, hr, Real.rpow_nonneg hσ.le (-2 : ℝ)]

private lemma rpow_pow32_half_step_le {δ : ℝ} (hδ : 0 < δ) :
    (1 + (δ / 2) ^ (-2 : ℝ)) ^ 32 ≤ (2 : ℝ) ^ 96 * (1 + δ ^ (-64 : ℝ)) := by
  set σ : ℝ := δ / 2
  have hσ : 0 < σ := half_pos hδ
  by_cases h1 : 1 ≤ σ
  · have hr : σ ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hσ.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num))
    have hp : (1 + σ ^ (-2 : ℝ)) ^ 32 ≤ (2 : ℝ) ^ 32 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 32
    have h2 : (2 : ℝ) ^ 32 ≤ (2 : ℝ) ^ 96 * (1 + δ ^ (-64 : ℝ)) := by
      have hd_nn : 0 ≤ δ ^ (-64 : ℝ) := Real.rpow_nonneg hδ.le _
      have hc : (2 : ℝ) ^ 32 ≤ (2 : ℝ) ^ 96 := by norm_num
      nlinarith only [hd_nn, hc]
    exact hp.trans h2
  · have hlt := le_of_not_ge h1
    have h1_le : (1 : ℝ) ≤ σ ^ (-2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ hlt (by norm_num)
    have hp : (1 + σ ^ (-2 : ℝ)) ^ 32 ≤ (2 * σ ^ (-2 : ℝ)) ^ 32 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h1_le]) 32
    have hrew : (2 * σ ^ (-2 : ℝ)) ^ 32 = (2 : ℝ) ^ 96 * δ ^ (-64 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (σ ^ (-2 : ℝ)), ← Real.rpow_mul hσ.le,
        show (-2 : ℝ) * (32 : ℕ) = -64 by norm_num]
      dsimp only [σ]
      rw [div_eq_mul_inv, Real.mul_rpow hδ.le (by norm_num),
        show ((2 : ℝ)⁻¹) ^ (-64 : ℝ) = (2 : ℝ) ^ 64 by
          rw [← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two]; norm_num]
      ring
    rw [hrew] at hp
    linarith only [hp]

private lemma norm_restrictHolderL_apply_le {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (f : HolderSpace α (slab (E := E) a b) F) :
    ‖TauCeti.PDE.restrictHolderL ha hb f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_of_opNorm_le (TauCeti.PDE.restrictHolderL ha hb)
    (TauCeti.PDE.norm_restrictHolderL_le_one ha hb) f).trans_eq (one_mul _)

private lemma norm_valueL_restrictL_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {a b a' b' : ℝ}
    {hab : a < b} (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (w : ParabolicC2HolderSpace α E F hab) :
    ‖valueL (restrictL ha hb hab' w)‖ ≤ ‖valueL w‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦
    (congrArg Norm.norm ((valueL_apply _ p).trans
      ((restrictL_apply (ha := ha) (hb := hb) (hab' := hab') w p).trans
        (valueL_apply w _).symm))).trans_le
      ((valueL w).norm_coe_le_norm _)

private lemma norm_valueHolderL_restrictL_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    {a b a' b' : ℝ} {hab : a < b} (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (w : ParabolicC2HolderSpace α E F hab) :
    ‖valueHolderL hα (restrictL ha hb hab' w)‖ ≤ ‖valueHolderL hα w‖ := by
  have heq : valueHolderL hα (restrictL ha hb hab' w) =
      TauCeti.PDE.restrictHolderL ha hb (valueHolderL hα w) := by
    ext p
    rw [valueHolderL_apply, restrictL_apply, TauCeti.PDE.restrictHolderL_apply, valueHolderL_apply]
  rw [heq]; exact norm_restrictHolderL_apply_le ha hb (valueHolderL hα w)

private lemma can_eq_of_eq_on_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {can : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
      (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab}
    (hSub : ∀ {a b : ℝ} (hab : a < b)
      (v₁ v₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hv₁) (hv₂) (hv₁₂),
      can hab (v₁ - v₂) hv₁₂ = can hab v₁ hv₁ - can hab v₂ hv₂)
    (hZero : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hv_bc) (t : Icc a b),
      (∀ y ∈ closure Ω, v (slabMk y t) = 0) → ∀ x, can hab v hv_bc (slabMk x t) = 0)
    {a b : ℝ} (hab : a < b)
    (v₁ v₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hv₁ : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ v₁ (slabMk z t)) y) ν = 0)
    (hv₂ : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ v₂ (slabMk z t)) y) ν = 0)
    (heq : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → v₁ p = v₂ p) :
    can hab v₁ hv₁ = can hab v₂ hv₂ := by
  have hv₁₂ : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ (v₁ - v₂) (slabMk z t)) y) ν = 0 := fun t y hy ν hν ↦ by
    have hfd := (v₁.hasSpatialFDerivAt t y).sub (v₂.hasSpatialFDerivAt t y)
    have hgr : gradient (fun z ↦ (v₁ - v₂) (slabMk z t)) y =
        gradient (fun z ↦ v₁ (slabMk z t)) y - gradient (fun z ↦ v₂ (slabMk z t)) y := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ y) = _
      have hfun : (fun z ↦ (v₁ - v₂) (slabMk z t)) =
          (fun z ↦ v₁ (slabMk z t)) - fun z ↦ v₂ (slabMk z t) :=
        funext fun z ↦ ParabolicC2HolderSpace.sub_apply _ _ _
      rw [hfun, hfd.fderiv, map_sub, ← v₁.fderiv_eq t y, ← v₂.fderiv_eq t y]; rfl
    rw [hgr, inner_sub_left, hv₁ t y hy ν hν, hv₂ t y hy ν hν, sub_self]
  ext p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have hz := hZero hab (v₁ - v₂) hv₁₂ t (fun y hy ↦ by
    rw [ParabolicC2HolderSpace.sub_apply, heq _ (by simpa [space_slabMk] using hy), sub_self]) x
  rw [hSub hab v₁ v₂ hv₁ hv₂ hv₁₂, ParabolicC2HolderSpace.sub_apply] at hz
  exact sub_eq_zero.mp hz

private lemma linear_pde_restrictL {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d Λ a b a' b' : ℝ} {hab : a < b} (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
    (hpde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL w p - d * Δ (fun z ↦ w (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + Λ * w p = F p) :
    ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a' b',
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL (restrictL ha hb hab' w) p -
        d * Δ (fun z ↦ restrictL ha hb hab' w (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + Λ * restrictL ha hb hab' w p =
        TauCeti.PDE.restrictHolderL ha hb F p := fun p hp ↦ by
  obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
  let t' : Icc a b := ⟨(t : ℝ), ha.trans t.2.1, t.2.2.trans hb⟩
  have hincl : ∀ x : EuclideanSpace ℝ (Fin n),
      inclusion (slab_subset_slab ha hb) (slabMk x t) = slabMk x t' := fun x ↦
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [t']))
  have h1 := hpde (slabMk y t') (by simpa [space_slabMk] using hp)
  simp only [space_slabMk, slabTime_slabMk] at h1 ⊢
  have hf : (fun z ↦ restrictL ha hb hab' w (slabMk z t)) = fun z ↦ w (slabMk z t') :=
    funext fun z ↦ (restrictL_apply (ha := ha) (hb := hb) (hab' := hab') w (slabMk z t)).trans
      (congrArg w (hincl z))
  have hdt : timeDerivL (restrictL ha hb hab' w) (slabMk y t) = timeDerivL w (slabMk y t') :=
    (timeDerivL_restrictL (ha := ha) (hb := hb) (hab' := hab') w (slabMk y t)).trans
      (congrArg (timeDerivL w) (hincl y))
  have hv : restrictL ha hb hab' w (slabMk y t) = w (slabMk y t') :=
    (restrictL_apply (ha := ha) (hb := hb) (hab' := hab') w (slabMk y t)).trans
      (congrArg w (hincl y))
  have hF : TauCeti.PDE.restrictHolderL ha hb F (slabMk y t) = F (slabMk y t') :=
    (TauCeti.PDE.restrictHolderL_apply ha hb F (slabMk y t)).trans (congrArg F (hincl y))
  have hlap : Δ (fun z ↦ restrictL ha hb hab' w (slabMk z t)) y = Δ (fun z ↦ w (slabMk z t')) y :=
    by rw [hf]
  rw [hdt, hlap, hv, hF]
  exact h1

private lemma linear_pde_on_closure_of_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d Λ a b : ℝ} {hab : a < b}
    (w₁ w₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
    (heq : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → w₁ p = w₂ p)
    (hpde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL w₁ p - d * Δ (fun z ↦ w₁ (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + Λ * w₁ p = F p) :
    ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL w₂ p - d * Δ (fun z ↦ w₂ (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + Λ * w₂ p = F p := fun p hp ↦ by
  have hα_half : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp only [space_slabMk, slabTime_slabMk] at hp ⊢
  have hp₁ := hpde (slabMk y t) (by simpa [space_slabMk] using hp)
  simp only [space_slabMk, slabTime_slabMk] at hp₁
  have heq_Ω : EqOn (fun x ↦ timeDerivL w₂ (slabMk x t) -
      d * Δ (fun z ↦ w₂ (slabMk z t)) x + Λ * w₂ (slabMk x t))
      (fun x ↦ timeDerivL w₁ (slabMk x t) -
        d * Δ (fun z ↦ w₁ (slabMk z t)) x + Λ * w₁ (slabMk x t)) Ω := fun x hx ↦ by
    have hx_cl : x ∈ closure Ω := subset_closure hx
    have hlap_x : Δ (fun z ↦ w₂ (slabMk z t)) x = Δ (fun z ↦ w₁ (slabMk z t)) x := by
      rw [← TauCeti.PDE.divVec_gradient_eq_laplacian (w₂.contDiff_spatialSlice t).contDiffAt,
        ← TauCeti.PDE.divVec_gradient_eq_laplacian (w₁.contDiff_spatialSlice t).contDiffAt]
      refine divVec_congr_nhds ?_
      filter_upwards [hΩ.isOpen.mem_nhds hx] with z hz
      have hev_z : (fun q ↦ w₂ (slabMk q t)) =ᶠ[𝓝 z] fun q ↦ w₁ (slabMk q t) := by
        filter_upwards [hΩ.isOpen.mem_nhds hz] with q hq
        exact (heq (slabMk q t) (by simpa [space_slabMk] using subset_closure hq)).symm
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ z) = _
      rw [hev_z.fderiv_eq]; rfl
    have hdt_x : timeDerivL w₂ (slabMk x t) = timeDerivL w₁ (slabMk x t) := by
      have heq_Ioo : EqOn (fun τ : ℝ ↦ timeDerivL w₂ (slabMk x (projIcc a b hab.le τ)))
          (fun τ : ℝ ↦ timeDerivL w₁ (slabMk x (projIcc a b hab.le τ))) (Ioo a b) :=
        fun τ hτ ↦ by
          have hτ_cc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
          have hmem : Icc a b ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
          have hd2 := (w₂.hasTimeDerivWithinAt x ⟨τ, hτ_cc⟩).hasDerivAt hmem
          have hd1 := (w₁.hasTimeDerivWithinAt x ⟨τ, hτ_cc⟩).hasDerivAt hmem
          have hev_t : timeExtension hab.le w₂ x =ᶠ[𝓝 τ] timeExtension hab.le w₁ x := by
            filter_upwards [hmem] with s hs
            rw [timeExtension_def, timeExtension_def]
            dsimp only
            rw [projIcc_of_mem hab.le hs]
            exact (heq (slabMk x ⟨s, hs⟩) (by simpa [space_slabMk] using hx_cl)).symm
          have huniq := hd2.unique (hd1.congr_of_eventuallyEq hev_t)
          simpa only [projIcc_of_mem hab.le hτ_cc] using huniq
      have hcont_t : ∀ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
          Continuous fun τ : ℝ ↦ timeDerivL w (slabMk x (projIcc a b hab.le τ)) := fun w ↦
        (timeDerivL w).continuous.comp
          (continuous_slabMk.comp (continuous_const.prodMk (continuous_projIcc (h := hab.le))))
      have hcl := heq_Ioo.closure (hcont_t w₂) (hcont_t w₁)
      rw [closure_Ioo hab.ne] at hcl
      simpa only [projIcc_of_mem hab.le t.2] using hcl t.2
    dsimp only
    rw [hdt_x, hlap_x, (heq (slabMk x t) (by simpa [space_slabMk] using hx_cl)).symm]
  have hcont : ∀ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
      Continuous fun x ↦ timeDerivL w (slabMk x t) -
        d * Δ (fun z ↦ w (slabMk z t)) x + Λ * w (slabMk x t) := fun w ↦ by
    simp_rw [fun x ↦ laplacian_spatialSlice_eq_laplacianHolderL w t x]
    exact (((timeDerivL w).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).sub
      (continuous_const.mul ((laplacianHolderL hα_half w).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))))).add
      (continuous_const.mul ((valueL w).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))))
  exact (heq_Ω.closure (hcont w₂) (hcont w₁) hp).trans hp₁

/-- Parabolic slab restriction `restrictL` preserves homogeneous Neumann boundary conditions on
spatial slices. -/
theorem hasSliceNeu_restrictL {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a b a' b' : ℝ} {hab : a < b} (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hw : ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ w (slabMk z t)) y) ν = 0) :
    ∀ t : Icc a' b', ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (fun z ↦ restrictL ha hb hab' w (slabMk z t)) y) ν = 0 :=
  fun t y hy ν hν ↦ by
    let t' : Icc a b := ⟨(t : ℝ), ha.trans t.2.1, t.2.2.trans hb⟩
    have hfun : (fun z ↦ restrictL ha hb hab' w (slabMk z t)) = fun z ↦ w (slabMk z t') :=
      funext fun z ↦ by
        rw [restrictL_apply]; congr 1
        exact Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [t']))
    rw [hfun]; exact hw t' y hy ν hν

private abbrev SliceNeuPt {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) {a b : ℝ} {hab : a < b}
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) : Prop :=
  ∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
    inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0

private lemma positiveTime_v_twoStep_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v K B_dom C_schU C_schV C_sch C_cutU C_cutV C_cut B₀ C_Gs C_Vcut C_V1
      C_V2 : ℝ}
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi2 : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF_cd : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)))
    (hK_pos : 0 < K) (hB_dom : 0 ≤ B_dom)
    (hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    (hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K)
    (hCsch_pos : 0 < C_sch) (hCsch_V : C_schV ≤ C_sch)
    (hCcut_pos : 0 < C_cut) (hCcut_V : C_cutV ≤ C_cut)
    (hB₀_V : C_schV * B_dom ≤ B₀) (hB₀_nn : 0 ≤ B₀)
    (hCGs_def : C_Gs = K * (1 + 2 * (2 + 7 * B₀))) (hCGs_nn : 0 ≤ C_Gs)
    (hCVcut_def : C_Vcut = 3 * C_cut * (C_Gs + (2 + 7 * B₀) + B_dom))
    (hCV1_def : C_V1 = 1 + C_sch * (C_Gs + C_Vcut + B_dom))
    (hCV2_def : C_V2 = C_sch * (C_Gs + C_V1 + B_dom)) (hCV2_pos : 0 < C_V2)
    (canV : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
      SliceNeuPt Ω v → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hCanV : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hv_bc : SliceNeuPt Ω v),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → canV hab v hv_bc p = v p) ∧
      SliceNeuPt Ω (canV hab v hv_bc) ∧
      (∀ F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + α * v p = F p) →
        ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL (canV hab v hv_bc) p -
            d₂ * Δ (fun z ↦ canV hab v hv_bc (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime _).space + α * canV hab v hv_bc p = F p) ∧
      (∀ (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
        (v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + α * v p = F p) →
        (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (⇑v₀) y) ν = 0) →
        (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y) →
        ∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖canV hab v hv_bc‖ ≤ C_schV * (‖F‖ + ‖v₀‖ + B_sup)) ∧
      (∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖valueL (canV hab v hv_bc)‖ ≤ C_schV * B_sup))
    (hSubV : ∀ {a b : ℝ} (hab : a < b) (v₁ v₂) (hv₁) (hv₂) (hv₁₂),
      canV hab (v₁ - v₂) hv₁₂ = canV hab v₁ hv₁ - canV hab v₂ hv₂)
    (hZeroV : ∀ {a b : ℝ} (hab : a < b) (v) (hv_bc) (t : Icc a b),
      (∀ y ∈ closure Ω, v (slabMk y t) = 0) → ∀ x, canV hab v hv_bc (slabMk x t) = 0)
    (hCutV : ∀ {a r b : ℝ} (har : a < r) (hrb : r < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (har.trans hrb))
      (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
      {B_sup : ℝ}, 0 ≤ B_sup → SliceNeuPt Ω v →
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup ∧
          timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + α * v p = F p) →
      ∃ v_cut : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hrb,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          v_cut p = restrictL har.le le_rfl hrb v p) ∧
        SliceNeuPt Ω v_cut ∧
        ‖v_cut‖ ≤ C_cutV * (1 + (r - a)⁻¹ + (r - a) ^ (-(5 / 4 : ℝ))) *
          (‖F‖ + ‖valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) v‖ + B_sup))
    {T s m r σ₁ X S : ℝ} (hT : 0 < T)
    (hs : s ∈ Ioo 0 T) (hm : m ∈ Ioo 0 T) (hr : r ∈ Ioo 0 T)
    (hsm : s < m) (hmr : m < r) (hσ₁ : 0 < σ₁)
    (hms_eq : m - s = σ₁) (hX_def : X = 1 + σ₁ ^ (-2 : ℝ))
    (hS_ge1 : 1 ≤ S)
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hUV_dom : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |U p| ≤ B_dom ∧ |V p| ≤ B_dom)
    (u_s v_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hs.2)
    (hv_bc_s : SliceNeuPt Ω (restrictL hs.1.le le_rfl hs.2 V))
    (hv_bc_m : SliceNeuPt Ω (restrictL hm.1.le le_rfl hm.2 V))
    (hv_bc_r : SliceNeuPt Ω (restrictL hr.1.le le_rfl hr.2 V))
    (hus_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → u_s p = restrictL hs.1.le le_rfl hs.2 U p)
    (hus_v : ‖valueL u_s‖ ≤ B₀)
    (hvs_def : v_s = canV hs.2 (restrictL hs.1.le le_rfl hs.2 V) hv_bc_s)
    (hu_s_S : 1 + ‖u_s‖ ≤ S) (hv_s_S : 1 + ‖v_s‖ ≤ S) :
    let v_m := canV hm.2 (restrictL hm.1.le le_rfl hm.2 V) hv_bc_m
    let v_r := canV hr.2 (restrictL hr.1.le le_rfl hr.2 V) hv_bc_r
    (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → v_m p = restrictL hm.1.le le_rfl hm.2 V p) ∧
    ‖valueL v_m‖ ≤ B₀ ∧
    ‖v_m‖ ≤ C_V1 * X * S ^ (1 / 4 : ℝ) ∧
    ‖v_r‖ ≤ C_V2 * X ^ 4 * S ^ (7 / 8 : ℝ) := by
  have _ := C_schU; have _ := C_cutU; have _ := hB₀_nn
  have hα_half : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hX_ge1 : 1 ≤ X := by rw [hX_def]; linarith only [Real.rpow_nonneg hσ₁.le (-2 : ℝ)]
  have hS4_le_78 : S ^ (1 / 4 : ℝ) ≤ S ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS_ge1 (by norm_num)
  have h1_S4 : (1 : ℝ) ≤ S ^ (1 / 4 : ℝ) := Real.one_le_rpow hS_ge1 (by norm_num)
  have hdom_sub : ∀ {a : ℝ} (ha : a ∈ Ioo 0 T) (p : slab (E := EuclideanSpace ℝ (Fin n)) a T),
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      |restrictL ha.1.le le_rfl ha.2 U p| ≤ B_dom ∧
      |restrictL ha.1.le le_rfl ha.2 V p| ≤ B_dom := fun ha p hp ↦ by
    rw [restrictL_apply, restrictL_apply]; exact hUV_dom _ (by simpa using hp)
  obtain ⟨hvs_eq, hvs_bc, -, -, hvs_val_bd⟩ :=
    hCanV hs.2 (restrictL hs.1.le le_rfl hs.2 V) hv_bc_s
  have hvs_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      v_s p = restrictL hs.1.le le_rfl hs.2 V p := fun p hp ↦ by
    rw [hvs_def]; exact hvs_eq p hp
  have hvs_v : ‖valueL v_s‖ ≤ B₀ := by
    rw [hvs_def]
    exact (hvs_val_bd B_dom hB_dom fun p hp ↦ (hdom_sub hs p hp).2).trans hB₀_V
  have hsol_s := isClampedChemotaxisSlabSol_restrict hs.1.le le_rfl hs.2 U V hsol
  obtain ⟨hv_s_pde_raw, -⟩ := clamped_pde_on_closure_of_eq hΩ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd
    hK_pos hK_Phi2 hK_DPhi2 hK_F hK_G _ _ u_s v_s hsol_s hus_on hvs_on
  obtain ⟨G_s, hGs_def⟩ : ∃ gH, gH = compC2Holder hG_cd hK_pos.le hK_G
      (prodHolder (valueHolderL hα_half u_s) (valueHolderL hα_half v_s)) := ⟨_, rfl⟩
  have hvs_pde_only : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL v_s p - d₂ * Δ (fun z ↦ v_s (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + α * v_s p = G_s p := fun p hp ↦ by
    have h1 := (hCanV hs.2 _ hv_bc_s).2.2.1 G_s (by rw [hGs_def]; exact hv_s_pde_raw) p hp
    simpa only [← hvs_def] using h1
  have hvs_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |v_s p| ≤ B_dom ∧
        timeDerivL v_s p - d₂ * Δ (fun z ↦ v_s (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + α * v_s p = G_s p := fun p hp ↦
    ⟨by rw [hvs_on p hp]; exact (hdom_sub hs p hp).2, hvs_pde_only p hp⟩
  have hu_s_q : ‖valueHolderL hα_half u_s‖ ≤ (2 + 7 * B₀) * S ^ (1 / 4 : ℝ) :=
    (norm_valueHolderL_le_rpow_quarter u_s hus_v).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hu_s_S (by norm_num)) (by positivity))
  have hv_s_q : ‖valueHolderL hα_half v_s‖ ≤ (2 + 7 * B₀) * S ^ (1 / 4 : ℝ) :=
    (norm_valueHolderL_le_rpow_quarter v_s hvs_v).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hv_s_S (by norm_num)) (by positivity))
  have hGs_n : ‖G_s‖ ≤ C_Gs * S ^ (1 / 4 : ℝ) := by
    rw [hGs_def]
    have hp := (norm_prodHolder_le (valueHolderL hα_half u_s) (valueHolderL hα_half v_s)).trans
      (add_le_add hu_s_q hv_s_q)
    have hp1 : 1 + ‖prodHolder (valueHolderL hα_half u_s) (valueHolderL hα_half v_s)‖ ≤
        (1 + 2 * (2 + 7 * B₀)) * S ^ (1 / 4 : ℝ) := by linarith only [hp, h1_S4]
    exact (norm_compC2Holder_le hG_cd hK_pos.le hK_G _).trans
      ((mul_le_mul_of_nonneg_left hp1 hK_pos.le).trans_eq (by rw [hCGs_def]; ring))
  obtain ⟨v_m_cut, hvmcut_on, hvmcut_bc, hvmcut_n⟩ := hCutV hsm hm.2 v_s G_s hB_dom
    (by rw [hvs_def]; exact hvs_bc) hvs_pde
  rw [hms_eq] at hvmcut_n
  have hvmcut_le : ‖v_m_cut‖ ≤ C_Vcut * X * S ^ (1 / 4 : ℝ) := by
    have hsc := cutoff_scale_rpow_le hσ₁
    have hB4 : B_dom ≤ B_dom * S ^ (1 / 4 : ℝ) := le_mul_of_one_le_right hB_dom h1_S4
    have hrhs : ‖G_s‖ + ‖valueHolderL hα_half v_s‖ + B_dom ≤
        (C_Gs + (2 + 7 * B₀) + B_dom) * S ^ (1 / 4 : ℝ) := by
      linarith only [hGs_n, hv_s_q, hB4]
    exact hvmcut_n.trans ((mul_le_mul
      (mul_le_mul hCcut_V hsc (by positivity) hCcut_pos.le) hrhs
      (by positivity) (by positivity)).trans_eq (by rw [hCVcut_def, hX_def]; ring))
  have hvm_eq_cut : canV hm.2 (restrictL hm.1.le le_rfl hm.2 V) hv_bc_m =
      canV hm.2 v_m_cut hvmcut_bc :=
    can_eq_of_eq_on_closure hSubV hZeroV hm.2 _ v_m_cut hv_bc_m hvmcut_bc fun p hp ↦ by
      rw [hvmcut_on p hp, restrictL_apply, restrictL_apply, hvs_on _ (by simpa using hp),
        restrictL_apply]
  obtain ⟨v_m, hvm_def⟩ : ∃ x, x = canV hm.2 (restrictL hm.1.le le_rfl hm.2 V) hv_bc_m :=
    ⟨_, rfl⟩
  have hvm_pde_cut := linear_pde_on_closure_of_eq hΩ (restrictL hsm.le le_rfl hm.2 v_s) v_m_cut
    (TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s) (fun p hp ↦ (hvmcut_on p hp).symm)
    (linear_pde_restrictL hsm.le le_rfl hm.2 v_s G_s hvs_pde_only)
  have hvmcut_dom : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |v_m_cut p| ≤ B_dom := fun p hp ↦ by
    rw [hvmcut_on p hp, restrictL_apply, hvs_on _ (by simpa using hp)]
    exact (hdom_sub hs _ (by simpa using hp)).2
  let tmL : Icc m T := ⟨m, left_mem_Icc.mpr hm.2.le⟩
  have hvmcut_tr_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (⇑(v_m_cut.spatialTrace tmL)) y) ν = 0 := fun y hy ν hν ↦ by
    rw [coe_spatialTrace]; exact hvmcut_bc tmL y hy ν hν
  have hvm_n : ‖v_m‖ ≤ C_V1 * X * S ^ (1 / 4 : ℝ) := by
    have hraw := (hCanV hm.2 v_m_cut hvmcut_bc).2.2.2.1
      (TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s) (v_m_cut.spatialTrace tmL)
      hvm_pde_cut hvmcut_tr_bc (fun y _ ↦ (spatialTrace_apply v_m_cut tmL y).symm)
      B_dom hB_dom hvmcut_dom
    rw [hvm_def, hvm_eq_cut]
    have hG_m : ‖TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s‖ ≤
        C_Gs * X * S ^ (1 / 4 : ℝ) :=
      ((norm_restrictHolderL_apply_le hsm.le le_rfl G_s).trans hGs_n).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCGs_nn hX_ge1) (by positivity))
    have htr_m : ‖v_m_cut.spatialTrace tmL‖ ≤ C_Vcut * X * S ^ (1 / 4 : ℝ) :=
      (v_m_cut.norm_spatialTrace_le tmL).trans hvmcut_le
    have hB_m : B_dom ≤ B_dom * X * S ^ (1 / 4 : ℝ) :=
      (le_mul_of_one_le_right hB_dom (one_le_mul_of_one_le_of_one_le hX_ge1 h1_S4)).trans_eq
        (mul_assoc _ _ _).symm
    have hsum_m : ‖TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s‖ +
        ‖v_m_cut.spatialTrace tmL‖ + B_dom ≤
        (C_Gs + C_Vcut + B_dom) * X * S ^ (1 / 4 : ℝ) := by
      linarith only [hG_m, htr_m, hB_m]
    have h1 := hraw.trans (mul_le_mul hCsch_V hsum_m (by positivity) hCsch_pos.le)
    have h1_XS : 0 ≤ X * S ^ (1 / 4 : ℝ) := by positivity
    have hexp : C_V1 * X * S ^ (1 / 4 : ℝ) =
        X * S ^ (1 / 4 : ℝ) + C_sch * ((C_Gs + C_Vcut + B_dom) * X * S ^ (1 / 4 : ℝ)) := by
      rw [hCV1_def]; ring
    linarith only [h1, h1_XS, hexp]
  obtain ⟨v_r, hvr_def⟩ : ∃ x, x = canV hr.2 (restrictL hr.1.le le_rfl hr.2 V) hv_bc_r :=
    ⟨_, rfl⟩
  obtain ⟨hvm_eq, hvm_bc, -, -, hvm_val_bd⟩ :=
    hCanV hm.2 (restrictL hm.1.le le_rfl hm.2 V) hv_bc_m
  have hvm_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      v_m p = restrictL hm.1.le le_rfl hm.2 V p := fun p hp ↦ by
    rw [hvm_def]; exact hvm_eq p hp
  have hvm_v : ‖valueL v_m‖ ≤ B₀ := by
    rw [hvm_def]
    exact (hvm_val_bd B_dom hB_dom fun p hp ↦ (hdom_sub hm p hp).2).trans hB₀_V
  have hvm_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL v_m p - d₂ * Δ (fun z ↦ v_m (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + α * v_m p =
        TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s p := fun p hp ↦ by
    have h1 := (hCanV hm.2 v_m_cut hvmcut_bc).2.2.1
      (TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s) hvm_pde_cut p hp
    simpa only [← hvm_eq_cut, ← hvm_def] using h1
  obtain ⟨v_m_r, hvmr_def⟩ : ∃ x, x = restrictL hmr.le le_rfl hr.2 v_m := ⟨_, rfl⟩
  have hvmr_bc : SliceNeuPt Ω v_m_r := by
    rw [hvmr_def]
    exact hasSliceNeu_restrictL hmr.le le_rfl hr.2 v_m (by rw [hvm_def]; exact hvm_bc)
  have hvr_eq_vmr : canV hr.2 (restrictL hr.1.le le_rfl hr.2 V) hv_bc_r =
      canV hr.2 v_m_r hvmr_bc :=
    can_eq_of_eq_on_closure hSubV hZeroV hr.2 _ v_m_r hv_bc_r hvmr_bc fun p hp ↦ by
      rw [hvmr_def, restrictL_apply, restrictL_apply, hvm_on _ (by simpa using hp), restrictL_apply]
  let trL : Icc r T := ⟨r, left_mem_Icc.mpr hr.2.le⟩
  have hvr_n : ‖v_r‖ ≤ C_V2 * X ^ 4 * S ^ (7 / 8 : ℝ) := by
    have hvmr_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r T,
        (p : ParabolicSpaceTime _).space ∈ closure Ω →
        timeDerivL v_m_r p - d₂ * Δ (fun z ↦ v_m_r (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + α * v_m_r p =
          TauCeti.PDE.restrictHolderL hmr.le le_rfl
            (TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s) p := by
      rw [hvmr_def]; exact linear_pde_restrictL hmr.le le_rfl hr.2 v_m _ hvm_pde
    have hvmr_tr_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
        inner ℝ (gradient (⇑(v_m_r.spatialTrace trL)) y) ν = 0 := fun y hy ν hν ↦ by
      rw [coe_spatialTrace]; exact hvmr_bc trL y hy ν hν
    have hvmr_dom : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r T,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → |v_m_r p| ≤ B_dom := fun p hp ↦ by
      rw [hvmr_def, restrictL_apply, hvm_on _ (by simpa using hp)]
      exact (hdom_sub hm _ (by simpa using hp)).2
    have hraw := (hCanV hr.2 v_m_r hvmr_bc).2.2.2.1 _ (v_m_r.spatialTrace trL) hvmr_pde
      hvmr_tr_bc (fun y _ ↦ (spatialTrace_apply v_m_r trL y).symm) B_dom hB_dom hvmr_dom
    rw [hvr_def, hvr_eq_vmr]
    have hG_r : ‖TauCeti.PDE.restrictHolderL hmr.le le_rfl
        (TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s)‖ ≤ C_Gs * X * S ^ (1 / 4 : ℝ) :=
      (((norm_restrictHolderL_apply_le hmr.le le_rfl _).trans
        (norm_restrictHolderL_apply_le hsm.le le_rfl G_s)).trans hGs_n).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCGs_nn hX_ge1) (by positivity))
    have htr_r : ‖v_m_r.spatialTrace trL‖ ≤ C_V1 * X * S ^ (1 / 4 : ℝ) :=
      ((v_m_r.norm_spatialTrace_le trL).trans
        (by rw [hvmr_def]; exact norm_restrictL_apply_le v_m)).trans hvm_n
    have hB_r : B_dom ≤ B_dom * X * S ^ (1 / 4 : ℝ) :=
      (le_mul_of_one_le_right hB_dom (one_le_mul_of_one_le_of_one_le hX_ge1 h1_S4)).trans_eq
        (mul_assoc _ _ _).symm
    have hsum_vr : ‖TauCeti.PDE.restrictHolderL hmr.le le_rfl
        (TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s)‖ + ‖v_m_r.spatialTrace trL‖ + B_dom ≤
        (C_Gs + C_V1 + B_dom) * X * S ^ (1 / 4 : ℝ) := by
      linarith only [hG_r, htr_r, hB_r]
    have h1 : C_schV * (‖TauCeti.PDE.restrictHolderL hmr.le le_rfl
        (TauCeti.PDE.restrictHolderL hsm.le le_rfl G_s)‖ + ‖v_m_r.spatialTrace trL‖ + B_dom) ≤
        C_V2 * X * S ^ (1 / 4 : ℝ) :=
      (mul_le_mul hCsch_V hsum_vr (by positivity) hCsch_pos.le).trans_eq (by rw [hCV2_def]; ring)
    have hX4 : X ≤ X ^ 4 := by simpa using pow_le_pow_right₀ hX_ge1 (by omega : 1 ≤ 4)
    exact (hraw.trans h1).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hX4 hCV2_pos.le) hS4_le_78 (by positivity) (by positivity)))
  dsimp only
  rw [← hvm_def, ← hvr_def]
  exact ⟨hvm_on, hvm_v, hvm_n, hvr_n⟩

private lemma positiveTime_u_step_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v K B_dom C_schU C_sch C_cutU C_cut B₀ C_V1 C_sub C_Ucut C_U1 : ℝ}
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi2 : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF_cd : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)))
    (hK_pos : 0 < K) (hB_dom : 0 ≤ B_dom)
    (hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    (hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K)
    (hCsch_pos : 0 < C_sch) (hCsch_U : C_schU ≤ C_sch)
    (hCcut_pos : 0 < C_cut) (hCcut_U : C_cutU ≤ C_cut)
    (hB₀_nn : 0 ≤ B₀) (hCV1_ge1 : 1 ≤ C_V1)
    (hCsub_def : C_sub = 30000 * K * (1 + K) * ((n : ℝ) + 1) * (1 + B₀) ^ 2)
    (hCUcut_def : C_Ucut = 3 * C_cut * (C_sub * C_V1 ^ 3 + (2 + 7 * B₀) + B_dom))
    (hCU1_def : C_U1 = C_sch * (C_sub * C_V1 ^ 3 + C_Ucut + B_dom))
    (canU : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
      SliceNeuPt Ω v → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hCanU : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hv_bc : SliceNeuPt Ω v),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → canU hab v hv_bc p = v p) ∧
      SliceNeuPt Ω (canU hab v hv_bc) ∧
      (∀ F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₁ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + 0 * v p = F p) →
        ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL (canU hab v hv_bc) p -
            d₁ * Δ (fun z ↦ canU hab v hv_bc (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime _).space + 0 * canU hab v hv_bc p = F p) ∧
      (∀ (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
        (v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₁ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + 0 * v p = F p) →
        (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (⇑v₀) y) ν = 0) →
        (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y) →
        ∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖canU hab v hv_bc‖ ≤ C_schU * (‖F‖ + ‖v₀‖ + B_sup)) ∧
      (∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖valueL (canU hab v hv_bc)‖ ≤ C_schU * B_sup))
    (hSubU : ∀ {a b : ℝ} (hab : a < b) (v₁ v₂) (hv₁) (hv₂) (hv₁₂),
      canU hab (v₁ - v₂) hv₁₂ = canU hab v₁ hv₁ - canU hab v₂ hv₂)
    (hZeroU : ∀ {a b : ℝ} (hab : a < b) (v) (hv_bc) (t : Icc a b),
      (∀ y ∈ closure Ω, v (slabMk y t) = 0) → ∀ x, canU hab v hv_bc (slabMk x t) = 0)
    (hCutU : ∀ {a r b : ℝ} (har : a < r) (hrb : r < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (har.trans hrb))
      (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
      {B_sup : ℝ}, 0 ≤ B_sup → SliceNeuPt Ω v →
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup ∧
          timeDerivL v p - d₁ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + 0 * v p = F p) →
      ∃ v_cut : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hrb,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          v_cut p = restrictL har.le le_rfl hrb v p) ∧
        SliceNeuPt Ω v_cut ∧
        ‖v_cut‖ ≤ C_cutU * (1 + (r - a)⁻¹ + (r - a) ^ (-(5 / 4 : ℝ))) *
          (‖F‖ + ‖valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) v‖ + B_sup))
    {T s m r σ₁ X S : ℝ} (hT : 0 < T)
    (hs : s ∈ Ioo 0 T) (hm : m ∈ Ioo 0 T) (hr : r ∈ Ioo 0 T)
    (hsm : s < m) (hmr : m < r) (hσ₁ : 0 < σ₁)
    (hrm_eq : r - m = σ₁) (hX_def : X = 1 + σ₁ ^ (-2 : ℝ))
    (hS_ge1 : 1 ≤ S)
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hUV_dom : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |U p| ≤ B_dom ∧ |V p| ≤ B_dom)
    (u_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hs.2)
    (v_m : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hm.2)
    (hu_bc_r : SliceNeuPt Ω (restrictL hr.1.le le_rfl hr.2 U))
    (hus_bc : SliceNeuPt Ω u_s)
    (hus_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → u_s p = restrictL hs.1.le le_rfl hs.2 U p)
    (hus_v : ‖valueL u_s‖ ≤ B₀) (hu_s_S : 1 + ‖u_s‖ ≤ S)
    (hvm_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → v_m p = restrictL hm.1.le le_rfl hm.2 V p)
    (hvm_v : ‖valueL v_m‖ ≤ B₀) (hvm_n : ‖v_m‖ ≤ C_V1 * X * S ^ (1 / 4 : ℝ)) :
    ‖canU hr.2 (restrictL hr.1.le le_rfl hr.2 U) hu_bc_r‖ ≤
      C_U1 * X ^ 4 * S ^ (7 / 8 : ℝ) := by
  have hα_half : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hCsub_nn : 0 ≤ C_sub := by rw [hCsub_def]; positivity
  have hCV1_pos : 0 < C_V1 := zero_lt_one.trans_le hCV1_ge1
  have hX_ge1 : 1 ≤ X := by rw [hX_def]; linarith only [Real.rpow_nonneg hσ₁.le (-2 : ℝ)]
  have hS4_le_78 : S ^ (1 / 4 : ℝ) ≤ S ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS_ge1 (by norm_num)
  have h1_S78 : (1 : ℝ) ≤ S ^ (7 / 8 : ℝ) :=
    (Real.one_le_rpow hS_ge1 (by norm_num)).trans hS4_le_78
  have hu_s_q : ‖valueHolderL hα_half u_s‖ ≤ (2 + 7 * B₀) * S ^ (1 / 4 : ℝ) :=
    (norm_valueHolderL_le_rpow_quarter u_s hus_v).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hu_s_S (by norm_num)) (by positivity))
  obtain ⟨u_s_m, husm_def⟩ : ∃ x, x = restrictL hsm.le le_rfl hm.2 u_s := ⟨_, rfl⟩
  have husm_S : 1 + ‖u_s_m‖ ≤ S := by
    have hn1 : ‖u_s_m‖ ≤ ‖u_s‖ := by rw [husm_def]; exact norm_restrictL_apply_le u_s
    linarith only [hn1, hu_s_S]
  have husm_v : ‖valueL u_s_m‖ ≤ B₀ := by
    rw [husm_def]; exact (norm_valueL_restrictL_le hsm.le le_rfl hm.2 u_s).trans hus_v
  set A_σ : ℝ := C_V1 * X
  have hAσ_ge1 : 1 ≤ A_σ := one_le_mul_of_one_le_of_one_le hCV1_ge1 hX_ge1
  obtain ⟨F_m, hFm_def⟩ : ∃ fH, fH = clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le
      hK_Phi2 hK_DPhi2 hK_F u_s_m v_m := ⟨_, rfl⟩
  have hFm_n : ‖F_m‖ ≤ C_sub * C_V1 ^ 3 * X ^ 3 * S ^ (7 / 8 : ℝ) := by
    rw [hFm_def]
    exact (norm_clampedUForcing_sublinear_le hPhi3 hPhi2 hDPhi2 hF_cd hK_pos hK_Phi2
      hK_DPhi2 hK_F u_s_m v_m hB₀_nn hAσ_ge1 husm_S husm_v hvm_v
      (by simpa only [A_σ] using hvm_n)).trans_eq (by rw [hCsub_def]; dsimp [A_σ]; ring)
  have husm_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      u_s_m p = restrictL hm.1.le le_rfl hm.2 U p := fun p hp ↦ by
    rw [husm_def, restrictL_apply, hus_on _ (by simpa using hp), restrictL_apply, restrictL_apply]
  have hsol_m := isClampedChemotaxisSlabSol_restrict hm.1.le le_rfl hm.2 U V hsol
  obtain ⟨-, hUm_Fm_raw⟩ := clamped_pde_on_closure_of_eq hΩ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd
    hK_pos hK_Phi2 hK_DPhi2 hK_F hK_G _ _ u_s_m v_m hsol_m husm_on hvm_on
  have husm_pde_only : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL u_s_m p - d₁ * Δ (fun z ↦ u_s_m (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + 0 * u_s_m p = F_m p :=
    linear_pde_on_closure_of_eq hΩ (restrictL hm.1.le le_rfl hm.2 U) u_s_m F_m
      (fun p hp ↦ (husm_on p hp).symm) (by rw [hFm_def]; exact hUm_Fm_raw)
  have husm_pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) m T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |u_s_m p| ≤ B_dom ∧
        timeDerivL u_s_m p - d₁ * Δ (fun z ↦ u_s_m (slabMk z (slabTime p)))
          (p : ParabolicSpaceTime _).space + 0 * u_s_m p = F_m p := fun p hp ↦
    ⟨by rw [husm_on p hp, restrictL_apply]; exact (hUV_dom _ (by simpa using hp)).1,
      husm_pde_only p hp⟩
  have husm_bc : SliceNeuPt Ω u_s_m := by
    rw [husm_def]; exact hasSliceNeu_restrictL hsm.le le_rfl hm.2 u_s hus_bc
  obtain ⟨u_r_cut, hurcut_on, hurcut_bc, hurcut_n⟩ :=
    hCutU hmr hr.2 u_s_m F_m hB_dom husm_bc husm_pde
  rw [hrm_eq] at hurcut_n
  have hX3_ge1 : 1 ≤ X ^ 3 := one_le_pow₀ hX_ge1
  have hX4_ge1 : 1 ≤ X ^ 4 := one_le_pow₀ hX_ge1
  have hX3_le_4 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX_ge1 (by omega)
  have hurcut_le : ‖u_r_cut‖ ≤ C_Ucut * X ^ 4 * S ^ (7 / 8 : ℝ) := by
    have hsc := cutoff_scale_rpow_le hσ₁
    have husm_q : ‖valueHolderL hα_half u_s_m‖ ≤ (2 + 7 * B₀) * X ^ 3 * S ^ (7 / 8 : ℝ) := by
      have h0 : ‖valueHolderL hα_half u_s_m‖ ≤ ‖valueHolderL hα_half u_s‖ := by
        rw [husm_def]; exact norm_valueHolderL_restrictL_le hα_half hsm.le le_rfl hm.2 u_s
      have h1 : ‖valueHolderL hα_half u_s_m‖ ≤ (2 + 7 * B₀) * S ^ (7 / 8 : ℝ) :=
        (h0.trans hu_s_q).trans (mul_le_mul_of_nonneg_left hS4_le_78 (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hX3_ge1) (by positivity))
    have hB78 : B_dom ≤ B_dom * X ^ 3 * S ^ (7 / 8 : ℝ) :=
      (le_mul_of_one_le_right hB_dom (one_le_mul_of_one_le_of_one_le hX3_ge1 h1_S78)).trans_eq
        (mul_assoc _ _ _).symm
    have hrhs : ‖F_m‖ + ‖valueHolderL hα_half u_s_m‖ + B_dom ≤
        (C_sub * C_V1 ^ 3 + (2 + 7 * B₀) + B_dom) * X ^ 3 * S ^ (7 / 8 : ℝ) := by
      linarith only [hFm_n, husm_q, hB78]
    exact hurcut_n.trans ((mul_le_mul
      (mul_le_mul hCcut_U hsc (by positivity) hCcut_pos.le) hrhs
      (by positivity) (by positivity)).trans_eq (by rw [hCUcut_def, hX_def]; ring))
  have hur_eq_cut : canU hr.2 (restrictL hr.1.le le_rfl hr.2 U) hu_bc_r =
      canU hr.2 u_r_cut hurcut_bc :=
    can_eq_of_eq_on_closure hSubU hZeroU hr.2 _ u_r_cut hu_bc_r hurcut_bc fun p hp ↦ by
      rw [hurcut_on p hp, restrictL_apply, restrictL_apply, husm_on _ (by simpa using hp),
        restrictL_apply]
  have hur_pde_cut :=
    linear_pde_on_closure_of_eq hΩ (restrictL hmr.le le_rfl hr.2 u_s_m) u_r_cut
      (TauCeti.PDE.restrictHolderL hmr.le le_rfl F_m) (fun p hp ↦ (hurcut_on p hp).symm)
      (linear_pde_restrictL hmr.le le_rfl hr.2 u_s_m F_m husm_pde_only)
  have hurcut_dom : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |u_r_cut p| ≤ B_dom := fun p hp ↦ by
    rw [hurcut_on p hp, restrictL_apply, husm_on _ (by simpa using hp), restrictL_apply]
    exact (hUV_dom _ (by simpa using hp)).1
  let trL : Icc r T := ⟨r, left_mem_Icc.mpr hr.2.le⟩
  have hurcut_tr_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (⇑(u_r_cut.spatialTrace trL)) y) ν = 0 := fun y hy ν hν ↦ by
    rw [coe_spatialTrace]; exact hurcut_bc trL y hy ν hν
  have hraw := (hCanU hr.2 u_r_cut hurcut_bc).2.2.2.1
    (TauCeti.PDE.restrictHolderL hmr.le le_rfl F_m) (u_r_cut.spatialTrace trL)
    hur_pde_cut hurcut_tr_bc (fun y _ ↦ (spatialTrace_apply u_r_cut trL y).symm)
    B_dom hB_dom hurcut_dom
  rw [hur_eq_cut]
  have hF_r : ‖TauCeti.PDE.restrictHolderL hmr.le le_rfl F_m‖ ≤
      C_sub * C_V1 ^ 3 * X ^ 4 * S ^ (7 / 8 : ℝ) :=
    ((norm_restrictHolderL_apply_le hmr.le le_rfl F_m).trans hFm_n).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX3_le_4 (by positivity)) (by positivity))
  have htr_r : ‖u_r_cut.spatialTrace trL‖ ≤ C_Ucut * X ^ 4 * S ^ (7 / 8 : ℝ) :=
    (u_r_cut.norm_spatialTrace_le trL).trans hurcut_le
  have hB_r : B_dom ≤ B_dom * X ^ 4 * S ^ (7 / 8 : ℝ) :=
    (le_mul_of_one_le_right hB_dom (one_le_mul_of_one_le_of_one_le hX4_ge1 h1_S78)).trans_eq
      (mul_assoc _ _ _).symm
  have hsum_ur : ‖TauCeti.PDE.restrictHolderL hmr.le le_rfl F_m‖ +
      ‖u_r_cut.spatialTrace trL‖ + B_dom ≤
      (C_sub * C_V1 ^ 3 + C_Ucut + B_dom) * X ^ 4 * S ^ (7 / 8 : ℝ) := by
    linarith only [hF_r, htr_r, hB_r]
  exact (hraw.trans (mul_le_mul hCsch_U hsum_ur (by positivity) hCsch_pos.le)).trans_eq
    (by rw [hCU1_def]; ring)

private lemma positiveTime_qual_slab_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v K B_dom C_schU C_schV C_sch : ℝ}
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi2 : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF_cd : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)))
    (hK_pos : 0 < K) (hB_dom : 0 ≤ B_dom)
    (hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    (hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K)
    (hCsch_pos : 0 < C_sch) (hCsch_U : C_schU ≤ C_sch) (hCsch_V : C_schV ≤ C_sch)
    (canU canV : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
      SliceNeuPt Ω v → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hCanU : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hv_bc : SliceNeuPt Ω v),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → canU hab v hv_bc p = v p) ∧
      SliceNeuPt Ω (canU hab v hv_bc) ∧
      (∀ F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₁ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + 0 * v p = F p) →
        ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL (canU hab v hv_bc) p -
            d₁ * Δ (fun z ↦ canU hab v hv_bc (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime _).space + 0 * canU hab v hv_bc p = F p) ∧
      (∀ (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
        (v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₁ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + 0 * v p = F p) →
        (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (⇑v₀) y) ν = 0) →
        (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y) →
        ∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖canU hab v hv_bc‖ ≤ C_schU * (‖F‖ + ‖v₀‖ + B_sup)) ∧
      (∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖valueL (canU hab v hv_bc)‖ ≤ C_schU * B_sup))
    (hCanV : ∀ {a b : ℝ} (hab : a < b)
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hv_bc : SliceNeuPt Ω v),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → canV hab v hv_bc p = v p) ∧
      SliceNeuPt Ω (canV hab v hv_bc) ∧
      (∀ F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + α * v p = F p) →
        ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL (canV hab v hv_bc) p -
            d₂ * Δ (fun z ↦ canV hab v hv_bc (slabMk z (slabTime p)))
              (p : ParabolicSpaceTime _).space + α * canV hab v hv_bc p = F p) ∧
      (∀ (F : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
        (v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
            (p : ParabolicSpaceTime _).space + α * v p = F p) →
        (∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (⇑v₀) y) ν = 0) →
        (∀ y ∈ closure Ω, v (slabMk y ⟨a, left_mem_Icc.mpr hab.le⟩) = v₀ y) →
        ∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖canV hab v hv_bc‖ ≤ C_schV * (‖F‖ + ‖v₀‖ + B_sup)) ∧
      (∀ B_sup : ℝ, 0 ≤ B_sup →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |v p| ≤ B_sup) →
        ‖valueL (canV hab v hv_bc)‖ ≤ C_schV * B_sup))
    {T : ℝ} (hT : 0 < T)
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hUV_dom : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |U p| ≤ B_dom ∧ |V p| ≤ B_dom)
    {s : ℝ} (hs : s ∈ Ioo 0 T)
    (hu_bc_s : SliceNeuPt Ω (restrictL hs.1.le le_rfl hs.2 U))
    (hv_bc_s : SliceNeuPt Ω (restrictL hs.1.le le_rfl hs.2 V)) :
    1 + ‖canU hs.2 (restrictL hs.1.le le_rfl hs.2 U) hu_bc_s‖ +
      ‖canV hs.2 (restrictL hs.1.le le_rfl hs.2 V) hv_bc_s‖ ≤
      1 + C_sch * (K * (3 * (n : ℝ) + 1) * (2 + 24 * (‖U‖ + ‖V‖)) * (1 + 24 * ‖V‖) ^ 3 +
        ‖U‖ + B_dom) +
        C_sch * (K * (1 + 2 * (1 + 24 * (‖U‖ + ‖V‖))) + ‖V‖ + B_dom) := by
  have hα_half : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨M_UV, hMUV_def⟩ : ∃ x : ℝ, x = 1 + 24 * (‖U‖ + ‖V‖) := ⟨_, rfl⟩
  obtain ⟨M_FU, hMFU_def⟩ : ∃ x : ℝ,
      x = K * (3 * (n : ℝ) + 1) * (1 + M_UV) * (1 + 24 * ‖V‖) ^ 3 := ⟨_, rfl⟩
  obtain ⟨M_GV, hMGV_def⟩ : ∃ x : ℝ, x = K * (1 + 2 * M_UV) := ⟨_, rfl⟩
  obtain ⟨U_s, hUs_def⟩ : ∃ x, x = restrictL hs.1.le le_rfl hs.2 U := ⟨_, rfl⟩
  obtain ⟨V_s, hVs_def⟩ : ∃ x, x = restrictL hs.1.le le_rfl hs.2 V := ⟨_, rfl⟩
  have hsol_s : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U_s V_s := by
    rw [hUs_def, hVs_def]
    exact isClampedChemotaxisSlabSol_restrict hs.1.le le_rfl hs.2 U V hsol
  obtain ⟨hVs_G, hUs_F⟩ := clamped_pde_on_closure_of_eq hΩ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd
    hK_pos hK_Phi2 hK_DPhi2 hK_F hK_G U_s V_s U_s V_s hsol_s (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hUs_n : ‖U_s‖ ≤ ‖U‖ := by rw [hUs_def]; exact norm_restrictL_apply_le U
  have hVs_n : ‖V_s‖ ≤ ‖V‖ := by rw [hVs_def]; exact norm_restrictL_apply_le V
  have hdom_s : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → |U_s p| ≤ B_dom ∧ |V_s p| ≤ B_dom :=
    fun p hp ↦ by
      rw [hUs_def, hVs_def, restrictL_apply, restrictL_apply]
      exact hUV_dom _ (by simpa using hp)
  let tsL : Icc s T := ⟨s, left_mem_Icc.mpr hs.2.le⟩
  have hu_tr_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (⇑(U_s.spatialTrace tsL)) y) ν = 0 := fun y hy ν hν ↦ by
    rw [coe_spatialTrace]; exact (hsol_s.2.1 tsL y hy ν hν).1
  have hv_tr_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient (⇑(V_s.spatialTrace tsL)) y) ν = 0 := fun y hy ν hν ↦ by
    rw [coe_spatialTrace]; exact (hsol_s.2.1 tsL y hy ν hν).2
  have hbu_raw := (hCanU hs.2 (restrictL hs.1.le le_rfl hs.2 U) hu_bc_s).2.2.2.1
    (clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U_s V_s)
    (U_s.spatialTrace tsL) (by rw [← hUs_def]; exact hUs_F) hu_tr_bc
    (fun y _ ↦ by rw [← hUs_def]; exact (spatialTrace_apply U_s tsL y).symm) B_dom hB_dom
    (fun p hp ↦ by rw [← hUs_def]; exact (hdom_s p hp).1)
  have hbv_raw := (hCanV hs.2 (restrictL hs.1.le le_rfl hs.2 V) hv_bc_s).2.2.2.1
    (compC2Holder hG_cd hK_pos.le hK_G (prodHolder (valueHolderL hα_half U_s)
      (valueHolderL hα_half V_s)))
    (V_s.spatialTrace tsL) (by rw [← hVs_def]; exact hVs_G) hv_tr_bc
    (fun y _ ↦ by rw [← hVs_def]; exact (spatialTrace_apply V_s tsL y).symm) B_dom hB_dom
    (fun p hp ↦ by rw [← hVs_def]; exact (hdom_s p hp).2)
  have hMUV_nn : 0 ≤ M_UV := by rw [hMUV_def]; positivity
  have hu_low : ‖valueHolderL hα_half U_s‖ + ‖spatialFDerivHolderL hα_half U_s‖ ≤ M_UV :=
    (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα_half U_s).trans
      (by rw [hMUV_def]; linarith only [hUs_n, norm_nonneg V])
  have hv_low : ‖valueHolderL hα_half V_s‖ ≤ M_UV :=
    (norm_valueHolderL_le_mul hα_half V_s).trans
      (by rw [hMUV_def]; linarith only [hVs_n, norm_nonneg U])
  have hFu_le : ‖clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F
      U_s V_s‖ ≤ M_FU := by
    have hv3 : 1 + 24 * ‖V_s‖ ≤ 1 + 24 * ‖V‖ := by linarith only [hVs_n]
    exact ((norm_clampedUForcing_le hPhi2 hDPhi2 hF_cd hK_pos hK_Phi2 hK_DPhi2 hK_F U_s V_s
      hMUV_nn hu_low).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv3 3)
        (by positivity))).trans_eq hMFU_def.symm
  have hGv_le : ‖compC2Holder hG_cd hK_pos.le hK_G (prodHolder (valueHolderL hα_half U_s)
      (valueHolderL hα_half V_s))‖ ≤ M_GV := by
    have hsum : ‖valueHolderL hα_half U_s‖ + ‖valueHolderL hα_half V_s‖ ≤ 2 * M_UV := by
      linarith only [hu_low, hv_low, norm_nonneg (spatialFDerivHolderL hα_half U_s)]
    have hp := (norm_prodHolder_le (valueHolderL hα_half U_s) (valueHolderL hα_half V_s)).trans hsum
    have hp1 : 1 + ‖prodHolder (valueHolderL hα_half U_s) (valueHolderL hα_half V_s)‖ ≤
        1 + 2 * M_UV := by linarith only [hp]
    exact ((norm_compC2Holder_le hG_cd hK_pos.le hK_G _).trans
      (mul_le_mul_of_nonneg_left hp1 hK_pos.le)).trans_eq hMGV_def.symm
  have htr_u := (U_s.norm_spatialTrace_le tsL).trans hUs_n
  have htr_v := (V_s.norm_spatialTrace_le tsL).trans hVs_n
  have hsum_u : ‖clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U_s V_s‖ +
      ‖U_s.spatialTrace tsL‖ + B_dom ≤ M_FU + ‖U‖ + B_dom := by linarith only [hFu_le, htr_u]
  have hsum_v : ‖compC2Holder hG_cd hK_pos.le hK_G (prodHolder (valueHolderL hα_half U_s)
      (valueHolderL hα_half V_s))‖ + ‖V_s.spatialTrace tsL‖ + B_dom ≤ M_GV + ‖V‖ + B_dom := by
    linarith only [hGv_le, htr_v]
  have hbu := hbu_raw.trans (mul_le_mul hCsch_U hsum_u (by positivity) hCsch_pos.le)
  have hbv := hbv_raw.trans (mul_le_mul hCsch_V hsum_v (by positivity) hCsch_pos.le)
  have hrhs_eq : 1 + C_sch * (M_FU + ‖U‖ + B_dom) + C_sch * (M_GV + ‖V‖ + B_dom) =
      1 + C_sch * (K * (3 * (n : ℝ) + 1) * (2 + 24 * (‖U‖ + ‖V‖)) * (1 + 24 * ‖V‖) ^ 3 +
        ‖U‖ + B_dom) +
        C_sch * (K * (1 + 2 * (1 + 24 * (‖U‖ + ‖V‖))) + ‖V‖ + B_dom) := by
    rw [hMFU_def, hMGV_def, hMUV_def]; ring
  linarith only [hbu, hbv, hrhs_eq]

/-- **Positive-time interior parabolic Schauder smoothing for smoothly clamped chemotaxis**:
canonicalized slab restrictions `(canU (restrictL U), canV (restrictL V))` on `[r, T]` (`0 < r < T`)
satisfy uniform `ParabolicC2HolderSpace (1 / 2)` bounds `C_pos * (1 + r ^ (-64))` depending ONLY on
`(n, Ω, d₁, d₂, α, B_u, η, B_v, Φ, f, g, B_dom)` (completely independent of `U(·, 0)` and
`V(·, 0)`), together with global `C⁰` Lipschitz dependence on `closure Ω × [r, T]`. -/
theorem exists_clamped_chemotaxis_positiveTime_schauder {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v)
    {B_dom : ℝ} (hB_dom : 0 ≤ B_dom) :
    ∃ (C_pos : ℝ) (canU canV : ∀ {a b : ℝ} (hab : a < b)
        (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
        (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) →
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
      0 < C_pos ∧
      (∀ {r T : ℝ} (hrT : r < T)
        (w₁ w₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hrT)
        (hw₁) (hw₂) {B_diff : ℝ}, 0 ≤ B_diff →
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r T,
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
            |w₁ p - w₂ p| ≤ B_diff) →
        ‖valueL (canU hrT w₁ hw₁ - canU hrT w₂ hw₂)‖ ≤ C_pos * B_diff ∧
        ‖valueL (canV hrT w₁ hw₁ - canV hrT w₂ hw₂)‖ ≤ C_pos * B_diff) ∧
      (∀ {T r₀ : ℝ} (hT : 0 < T) (hr₀_pos : 0 < r₀) (hr₀T : r₀ < T)
        (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
        (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V),
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
            |U p| ≤ B_dom ∧ |V p| ≤ B_dom) →
        let hu_bc := hasSliceNeu_restrictL hr₀_pos.le le_rfl hr₀T U
          (fun t y hy ν hν ↦ (hsol.2.1 t y hy ν hν).1)
        let hv_bc := hasSliceNeu_restrictL hr₀_pos.le le_rfl hr₀T V
          (fun t y hy ν hν ↦ (hsol.2.1 t y hy ν hν).2)
        (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T,
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
            canU hr₀T (restrictL hr₀_pos.le le_rfl hr₀T U) hu_bc p =
              restrictL hr₀_pos.le le_rfl hr₀T U p ∧
            canV hr₀T (restrictL hr₀_pos.le le_rfl hr₀T V) hv_bc p =
              restrictL hr₀_pos.le le_rfl hr₀T V p) ∧
        ‖canU hr₀T (restrictL hr₀_pos.le le_rfl hr₀T U) hu_bc‖ ≤
          C_pos * (1 + r₀ ^ (-64 : ℝ)) ∧
        ‖canV hr₀T (restrictL hr₀_pos.le le_rfl hr₀T V) hv_bc‖ ≤
          C_pos * (1 + r₀ ^ (-64 : ℝ))) := by
  obtain ⟨C_schU, canU, hCU_pos, -, hCanU, hSubU, hZeroU, -⟩ :=
    exists_domainNeumann_canonical_schauder hn hΩ hd₁ 0
  obtain ⟨C_schV, canV, hCV_pos, -, hCanV, hSubV, hZeroV, -⟩ :=
    exists_domainNeumann_canonical_schauder hn hΩ hd₂ α
  obtain ⟨C_cutU, hCcutU_pos, hCutU⟩ := exists_domainNeumann_cutoff_schauder hn hΩ hd₁ 0
  obtain ⟨C_cutV, hCcutV_pos, hCutV⟩ := exists_domainNeumann_cutoff_schauder hn hΩ hd₂ α
  obtain ⟨C_iter, hCiter_pos, hIter⟩ :=
    TauCeti.exists_apply_add_le_mul_add_mul_rpow_neg (δ := 1 / 2) (γ := 64)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K, hK_pos, hPhi3, hF_cd, hG_cd, -, -, -, -, hK_Phi3, hK_FG⟩ :=
    exists_clamped_chemotaxis_bounds hΦ hf hg hf_nn hg_nn hBu hη hBv
  have hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v) := hPhi3.of_le (by norm_num)
  have hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K :=
    fun k hk s ↦ hK_Phi3 k (by omega) s
  obtain ⟨hDPhi2, hK_DPhi2⟩ := deriv_contDiff2_and_bound hPhi3 hK_Phi3
  have hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K :=
    fun k hk p ↦ (hK_FG k hk p).1
  have hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K :=
    fun k hk p ↦ (hK_FG k hk p).2
  obtain ⟨C_sch, hCsch_def⟩ : ∃ x : ℝ, x = max C_schU C_schV := ⟨_, rfl⟩
  have hCsch_U : C_schU ≤ C_sch := by rw [hCsch_def]; exact le_max_left _ _
  have hCsch_V : C_schV ≤ C_sch := by rw [hCsch_def]; exact le_max_right _ _
  have hCsch_pos : 0 < C_sch := hCU_pos.trans_le hCsch_U
  obtain ⟨C_cut, hCcut_def⟩ : ∃ x : ℝ, x = max C_cutU C_cutV := ⟨_, rfl⟩
  have hCcut_U : C_cutU ≤ C_cut := by rw [hCcut_def]; exact le_max_left _ _
  have hCcut_V : C_cutV ≤ C_cut := by rw [hCcut_def]; exact le_max_right _ _
  have hCcut_pos : 0 < C_cut := hCcutU_pos.trans_le hCcut_U
  obtain ⟨B₀, hB₀_def⟩ : ∃ x : ℝ, x = C_sch * B_dom := ⟨_, rfl⟩
  have hB₀_nn : 0 ≤ B₀ := by rw [hB₀_def]; exact mul_nonneg hCsch_pos.le hB_dom
  have hB₀_U : C_schU * B_dom ≤ B₀ := by
    rw [hB₀_def]; exact mul_le_mul_of_nonneg_right hCsch_U hB_dom
  have hB₀_V : C_schV * B_dom ≤ B₀ := by
    rw [hB₀_def]; exact mul_le_mul_of_nonneg_right hCsch_V hB_dom
  obtain ⟨C_Gs, hCGs_def⟩ : ∃ x : ℝ, x = K * (1 + 2 * (2 + 7 * B₀)) := ⟨_, rfl⟩
  have hCGs_nn : 0 ≤ C_Gs := by rw [hCGs_def]; positivity
  obtain ⟨C_Vcut, hCVcut_def⟩ : ∃ x : ℝ, x = 3 * C_cut * (C_Gs + (2 + 7 * B₀) + B_dom) := ⟨_, rfl⟩
  obtain ⟨C_V1, hCV1_def⟩ : ∃ x : ℝ, x = 1 + C_sch * (C_Gs + C_Vcut + B_dom) := ⟨_, rfl⟩
  have hCV1_ge1 : 1 ≤ C_V1 := by
    have hCVcut_nn : 0 ≤ C_Vcut := by rw [hCVcut_def]; positivity
    have h : 0 ≤ C_sch * (C_Gs + C_Vcut + B_dom) := by positivity
    rw [hCV1_def]; linarith only [h]
  obtain ⟨C_V2, hCV2_def⟩ : ∃ x : ℝ, x = C_sch * (C_Gs + C_V1 + B_dom) := ⟨_, rfl⟩
  have hCV2_pos : 0 < C_V2 := by
    have hCV1_pos : 0 < C_V1 := zero_lt_one.trans_le hCV1_ge1
    rw [hCV2_def]; positivity
  obtain ⟨C_sub, hCsub_def⟩ : ∃ x : ℝ,
      x = 30000 * K * (1 + K) * ((n : ℝ) + 1) * (1 + B₀) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C_Ucut, hCUcut_def⟩ : ∃ x : ℝ,
      x = 3 * C_cut * (C_sub * C_V1 ^ 3 + (2 + 7 * B₀) + B_dom) := ⟨_, rfl⟩
  obtain ⟨C_U1, hCU1_def⟩ : ∃ x : ℝ, x = C_sch * (C_sub * C_V1 ^ 3 + C_Ucut + B_dom) := ⟨_, rfl⟩
  have hCU1_nn : 0 ≤ C_U1 := by
    have hCsub_nn : 0 ≤ C_sub := by rw [hCsub_def]; positivity
    have hCUcut_nn : 0 ≤ C_Ucut := by rw [hCUcut_def]; positivity
    rw [hCU1_def]; positivity
  obtain ⟨C_tot, hCtot_def⟩ : ∃ x : ℝ, x = C_U1 + C_V2 := ⟨_, rfl⟩
  have hCtot_pos : 0 < C_tot := by rw [hCtot_def]; linarith only [hCU1_nn, hCV2_pos]
  obtain ⟨C_Bstep, hCBstep_def⟩ : ∃ x : ℝ, x = (2 * C_tot) ^ 8 * (2 : ℝ) ^ 96 := ⟨_, rfl⟩
  have hCBstep_pos : 0 < C_Bstep := by rw [hCBstep_def]; positivity
  obtain ⟨C_Astep, hCAstep_def⟩ : ∃ x : ℝ, x = 1 + C_Bstep := ⟨_, rfl⟩
  have hCAstep_pos : 0 < C_Astep := by rw [hCAstep_def]; linarith only [hCBstep_pos]
  obtain ⟨C_pos, hCpos_def⟩ : ∃ x : ℝ,
      x = max C_sch (C_iter * (C_Astep + C_Bstep * (2 : ℝ) ^ 64)) := ⟨_, rfl⟩
  have hCpos_sch : C_sch ≤ C_pos := by rw [hCpos_def]; exact le_max_left _ _
  have hCpos_iter : C_iter * (C_Astep + C_Bstep * (2 : ℝ) ^ 64) ≤ C_pos := by
    rw [hCpos_def]; exact le_max_right _ _
  have hCpos_pos : 0 < C_pos := hCsch_pos.trans_le hCpos_sch
  refine ⟨C_pos, @canU, @canV, hCpos_pos, ?_, ?_⟩
  · intro r T hrT w₁ w₂ hw₁ hw₂ B_diff hBdiff hw_diff
    have hw₁₂ : SliceNeuPt Ω (w₁ - w₂) := fun t y hy ν hν ↦ by
      have hfd := (w₁.hasSpatialFDerivAt t y).sub (w₂.hasSpatialFDerivAt t y)
      have hgr : gradient (fun z ↦ (w₁ - w₂) (slabMk z t)) y =
          gradient (fun z ↦ w₁ (slabMk z t)) y - gradient (fun z ↦ w₂ (slabMk z t)) y := by
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ y) = _
        have hfun : (fun z ↦ (w₁ - w₂) (slabMk z t)) =
            (fun z ↦ w₁ (slabMk z t)) - fun z ↦ w₂ (slabMk z t) :=
          funext fun z ↦ ParabolicC2HolderSpace.sub_apply _ _ _
        rw [hfun, hfd.fderiv, map_sub, ← w₁.fderiv_eq t y, ← w₂.fderiv_eq t y]; rfl
      rw [hgr, inner_sub_left, hw₁ t y hy ν hν, hw₂ t y hy ν hν, sub_self]
    have hdom_sub : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r T,
        (p : ParabolicSpaceTime _).space ∈ closure Ω → |(w₁ - w₂) p| ≤ B_diff := fun p hp ↦ by
      rw [ParabolicC2HolderSpace.sub_apply]; exact hw_diff p hp
    have hU_le : ‖valueL (canU hrT (w₁ - w₂) hw₁₂)‖ ≤ C_pos * B_diff :=
      ((hCanU hrT (w₁ - w₂) hw₁₂).2.2.2.2 B_diff hBdiff hdom_sub).trans
        (mul_le_mul_of_nonneg_right (hCsch_U.trans hCpos_sch) hBdiff)
    have hV_le : ‖valueL (canV hrT (w₁ - w₂) hw₁₂)‖ ≤ C_pos * B_diff :=
      ((hCanV hrT (w₁ - w₂) hw₁₂).2.2.2.2 B_diff hBdiff hdom_sub).trans
        (mul_le_mul_of_nonneg_right (hCsch_V.trans hCpos_sch) hBdiff)
    rw [← hSubU hrT w₁ w₂ hw₁ hw₂ hw₁₂, ← hSubV hrT w₁ w₂ hw₁ hw₂ hw₁₂]
    exact ⟨hU_le, hV_le⟩
  · intro T r₀ hT hr₀_pos hr₀T U V hsol hUV_dom hu_bc₀ hv_bc₀
    refine ⟨fun p hp ↦ ⟨(hCanU hr₀T _ hu_bc₀).1 p hp, (hCanV hr₀T _ hv_bc₀).1 p hp⟩, ?_⟩
    let hu_bc_of : ∀ {s : ℝ} (hs : s ∈ Ioo 0 T),
        SliceNeuPt Ω (restrictL hs.1.le le_rfl hs.2 U) :=
      fun hs ↦ hasSliceNeu_restrictL hs.1.le le_rfl hs.2 U fun t y hy ν hν ↦
        (hsol.2.1 t y hy ν hν).1
    let hv_bc_of : ∀ {s : ℝ} (hs : s ∈ Ioo 0 T),
        SliceNeuPt Ω (restrictL hs.1.le le_rfl hs.2 V) :=
      fun hs ↦ hasSliceNeu_restrictL hs.1.le le_rfl hs.2 V fun t y hy ν hν ↦
        (hsol.2.1 t y hy ν hν).2
    let Φ_s : ℝ → ℝ := fun s ↦
      if hs : s ∈ Ioo 0 T then
        1 + ‖canU hs.2 (restrictL hs.1.le le_rfl hs.2 U) (hu_bc_of hs)‖ +
          ‖canV hs.2 (restrictL hs.1.le le_rfl hs.2 V) (hv_bc_of hs)‖
      else 0
    have hΦ_eq : ∀ {s : ℝ} (hs : s ∈ Ioo 0 T),
        Φ_s s = 1 + ‖canU hs.2 (restrictL hs.1.le le_rfl hs.2 U) (hu_bc_of hs)‖ +
          ‖canV hs.2 (restrictL hs.1.le le_rfl hs.2 V) (hv_bc_of hs)‖ :=
      fun hs ↦ dite_eq_left hs
    let t₀ : ℝ := r₀ / 2
    let τ : ℝ := r₀ / 2
    have ht₀_pos : 0 < t₀ := half_pos hr₀_pos
    have hτ_pos : 0 < τ := half_pos hr₀_pos
    have ht₀_add : t₀ + τ = r₀ := add_halves r₀
    have hIcc_sub : ∀ s ∈ Icc t₀ (t₀ + τ), s ∈ Ioo 0 T := fun s hs ↦
      ⟨ht₀_pos.trans_le hs.1, (hs.2.trans_eq ht₀_add).trans_lt hr₀T⟩
    have hqual_bdd : ∃ M : ℝ, ∀ s ∈ Icc t₀ (t₀ + τ), Φ_s s ≤ M :=
      ⟨_, fun s hs_mem ↦ by
        have hs := hIcc_sub s hs_mem
        rw [hΦ_eq hs]
        exact positiveTime_qual_slab_bound hΩ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd hK_pos hB_dom
          hK_Phi2 hK_DPhi2 hK_F hK_G hCsch_pos hCsch_U hCsch_V @canU @canV @hCanU @hCanV hT U V
          hsol hUV_dom hs (hu_bc_of hs) (hv_bc_of hs)⟩
    have hstep_ineq : ∀ s r, t₀ ≤ s → s < r → r ≤ t₀ + τ →
        Φ_s r ≤ (1 / 2) * Φ_s s + C_Astep + C_Bstep * (r - s) ^ (-64 : ℝ) := by
      intro s r hs_lo hsr hr_hi
      have hs : s ∈ Ioo 0 T := hIcc_sub s ⟨hs_lo, hsr.le.trans hr_hi⟩
      have hr : r ∈ Ioo 0 T := hIcc_sub r ⟨hs_lo.trans hsr.le, hr_hi⟩
      let m : ℝ := (s + r) / 2
      have hsm : s < m := by dsimp [m]; linarith only [hsr]
      have hmr : m < r := by dsimp [m]; linarith only [hsr]
      have hm : m ∈ Ioo 0 T := ⟨hs.1.trans hsm, hmr.trans hr.2⟩
      obtain ⟨σ₁, hσ₁_def⟩ : ∃ x : ℝ, x = (r - s) / 2 := ⟨_, rfl⟩
      have hσ₁ : 0 < σ₁ := by rw [hσ₁_def]; exact half_pos (sub_pos.mpr hsr)
      have hms_eq : m - s = σ₁ := by dsimp [m]; rw [hσ₁_def]; ring
      have hrm_eq : r - m = σ₁ := by dsimp [m]; rw [hσ₁_def]; ring
      obtain ⟨X, hX_def⟩ : ∃ x : ℝ, x = 1 + σ₁ ^ (-2 : ℝ) := ⟨_, rfl⟩
      have hX_pos : 0 < X := by
        rw [hX_def]; linarith only [Real.rpow_nonneg hσ₁.le (-2 : ℝ)]
      set S : ℝ := Φ_s s
      have hS_def : S = 1 + ‖canU hs.2 (restrictL hs.1.le le_rfl hs.2 U) (hu_bc_of hs)‖ +
          ‖canV hs.2 (restrictL hs.1.le le_rfl hs.2 V) (hv_bc_of hs)‖ := hΦ_eq hs
      obtain ⟨u_s, hus_def⟩ : ∃ x, x = canU hs.2 (restrictL hs.1.le le_rfl hs.2 U) (hu_bc_of hs) :=
        ⟨_, rfl⟩
      obtain ⟨v_s, hvs_def⟩ : ∃ x, x = canV hs.2 (restrictL hs.1.le le_rfl hs.2 V) (hv_bc_of hs) :=
        ⟨_, rfl⟩
      rw [← hus_def, ← hvs_def] at hS_def
      have hS_ge1 : 1 ≤ S := by rw [hS_def]; linarith only [norm_nonneg u_s, norm_nonneg v_s]
      have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
      have hu_s_S : 1 + ‖u_s‖ ≤ S := by rw [hS_def]; linarith only [norm_nonneg v_s]
      have hv_s_S : 1 + ‖v_s‖ ≤ S := by rw [hS_def]; linarith only [norm_nonneg u_s]
      obtain ⟨hus_eq, hus_bc, -, -, hus_val_bd⟩ :=
        hCanU hs.2 (restrictL hs.1.le le_rfl hs.2 U) (hu_bc_of hs)
      have hus_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) s T,
          (p : ParabolicSpaceTime _).space ∈ closure Ω →
          u_s p = restrictL hs.1.le le_rfl hs.2 U p := fun p hp ↦ by
        rw [hus_def]; exact hus_eq p hp
      have hus_v : ‖valueL u_s‖ ≤ B₀ := by
        rw [hus_def]
        exact (hus_val_bd B_dom hB_dom fun p hp ↦ by
          rw [restrictL_apply]; exact (hUV_dom _ (by simpa using hp)).1).trans hB₀_U
      obtain ⟨hvm_on, hvm_v, hvm_n, hvr_n⟩ := positiveTime_v_twoStep_bound
        (C_schU := C_schU) (C_cutU := C_cutU) hΩ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd hK_pos hB_dom
        hK_Phi2 hK_DPhi2 hK_F hK_G hCsch_pos hCsch_V hCcut_pos hCcut_V hB₀_V hB₀_nn
        hCGs_def hCGs_nn hCVcut_def hCV1_def hCV2_def hCV2_pos @canV @hCanV @hSubV @hZeroV @hCutV
        hT hs hm hr hsm hmr hσ₁ hms_eq hX_def hS_ge1 U V hsol hUV_dom u_s v_s
        (hv_bc_of hs) (hv_bc_of hm) (hv_bc_of hr) hus_on hus_v hvs_def hu_s_S hv_s_S
      have hur_n := positiveTime_u_step_bound hΩ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd hK_pos hB_dom
        hK_Phi2 hK_DPhi2 hK_F hK_G hCsch_pos hCsch_U hCcut_pos hCcut_U hB₀_nn hCV1_ge1
        hCsub_def hCUcut_def hCU1_def @canU @hCanU @hSubU @hZeroU @hCutU
        hT hs hm hr hsm hmr hσ₁ hrm_eq hX_def hS_ge1 U V hsol hUV_dom u_s
        (canV hm.2 (restrictL hm.1.le le_rfl hm.2 V) (hv_bc_of hm))
        (hu_bc_of hr) (by rw [hus_def]; exact hus_bc) hus_on hus_v hu_s_S hvm_on hvm_v hvm_n
      have hΦr_le : Φ_s r ≤ 1 + (C_tot * X ^ 4) * S ^ (7 / 8 : ℝ) := by
        rw [hΦ_eq hr]
        have hsum : C_U1 * X ^ 4 * S ^ (7 / 8 : ℝ) + C_V2 * X ^ 4 * S ^ (7 / 8 : ℝ) =
            (C_tot * X ^ 4) * S ^ (7 / 8 : ℝ) := by rw [hCtot_def]; ring
        linarith only [hur_n, hvr_n, hsum]
      have hyoung := rpow_seven_eighths_young (Q := C_tot * X ^ 4) (by positivity) hS_pos
      have hQ8 : (2 * (C_tot * X ^ 4)) ^ 8 = (2 * C_tot) ^ 8 * X ^ 32 := by ring
      have hpow32 : X ^ 32 ≤ (2 : ℝ) ^ 96 * (1 + (r - s) ^ (-64 : ℝ)) := by
        rw [hX_def, hσ₁_def]; exact rpow_pow32_half_step_le (sub_pos.mpr hsr)
      have hQ8_le : (2 * (C_tot * X ^ 4)) ^ 8 ≤ C_Bstep + C_Bstep * (r - s) ^ (-64 : ℝ) := by
        rw [hQ8]
        exact (mul_le_mul_of_nonneg_left hpow32 (by positivity)).trans_eq
          (by rw [hCBstep_def]; ring)
      rw [hCAstep_def]
      linarith only [hΦr_le, hyoung, hQ8_le]
    have hiter_res := hIter hτ_pos hCAstep_pos.le hCBstep_pos.le hqual_bdd hstep_ineq
    have hr₀_mem : r₀ ∈ Ioo 0 T := ⟨hr₀_pos, hr₀T⟩
    rw [ht₀_add, hΦ_eq hr₀_mem] at hiter_res
    have hτ_pow : τ ^ (-64 : ℝ) = (2 : ℝ) ^ 64 * r₀ ^ (-64 : ℝ) := by
      dsimp only [τ]
      rw [div_eq_mul_inv, Real.mul_rpow hr₀_pos.le (by norm_num),
        show ((2 : ℝ)⁻¹) ^ (-64 : ℝ) = (2 : ℝ) ^ 64 by
          rw [← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two]; norm_num, mul_comm]
    rw [hτ_pow] at hiter_res
    have hrhs_le : C_iter * (C_Astep + C_Bstep * ((2 : ℝ) ^ 64 * r₀ ^ (-64 : ℝ))) ≤
        C_pos * (1 + r₀ ^ (-64 : ℝ)) := by
      have h1 : C_Astep + C_Bstep * ((2 : ℝ) ^ 64 * r₀ ^ (-64 : ℝ)) ≤
          (C_Astep + C_Bstep * (2 : ℝ) ^ 64) * (1 + r₀ ^ (-64 : ℝ)) := by
        have hnn : 0 ≤ C_Astep * r₀ ^ (-64 : ℝ) + C_Bstep * (2 : ℝ) ^ 64 :=
          add_nonneg (mul_nonneg hCAstep_pos.le (Real.rpow_nonneg hr₀_pos.le _))
            (mul_nonneg hCBstep_pos.le (by positivity))
        have heq_r : (C_Astep + C_Bstep * (2 : ℝ) ^ 64) * (1 + r₀ ^ (-64 : ℝ)) =
            C_Astep + C_Bstep * ((2 : ℝ) ^ 64 * r₀ ^ (-64 : ℝ)) +
              (C_Astep * r₀ ^ (-64 : ℝ) + C_Bstep * (2 : ℝ) ^ 64) := by ring
        linarith only [hnn, heq_r]
      exact (mul_le_mul_of_nonneg_left h1 hCiter_pos.le).trans
        ((mul_assoc _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right hCpos_iter
            (add_nonneg zero_le_one (Real.rpow_nonneg hr₀_pos.le _))))
    have htot := hiter_res.trans hrhs_le
    have hnnV := norm_nonneg (canV hr₀T (restrictL hr₀_pos.le le_rfl hr₀T V) hv_bc₀)
    have hnnU := norm_nonneg (canU hr₀T (restrictL hr₀_pos.le le_rfl hr₀T U) hu_bc₀)
    exact ⟨by linarith only [htot, hnnV], by linarith only [htot, hnnU]⟩

end PositiveTimeSmoothing

end PaperLib.Analysis.PDE

end
