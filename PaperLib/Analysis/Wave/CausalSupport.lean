/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.CausalEnergy
public import PaperLib.Analysis.Wave.LinearForwardMap

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Linear Wave Uniqueness, Forward-Cone Propagation, and Support Enclosure

This module applies the moving backward-cone energy differential inequalities from
`PaperLib.Analysis.Wave.CausalEnergy` together with Grönwall's inequality to establish
uniqueness, finite propagation speed, and observation-cylinder support enclosure for strong
solutions of linear variable-coefficient wave equations `□u + V u = F` with continuous potential
`V : Spacetime3 → ℝ`:

1. **Localized Moving-Cone Vanishing (`isLinearWaveSolution_vanish_movingBall`)**:
   if `(□ + V) u = F` and `F(t)` vanishes a.e. inside `closedBall x₀ (r₁ + t₁ - t)` for
   `t ∈ (0, t₁)`, then `u` vanishes throughout the closed cone `‖x - x₀‖ ≤ r₁ / 2 + t₁ - t`.
2. **Global Homogeneous Uniqueness (`eq_zero_of_isLinearWaveSolution_continuous`)**:
   every solution `w` of `(□ + V) w = 0` for continuous `V` vanishes identically (`w = 0`).
3. **Finite Propagation Speed & Active-Source Enclosure
   (`isLinearWaveSolution_vanish_forwardCone`, `mem_obsSourceSubmodule_of_isLinearWaveSolution`)**:
   if `F : obsSourceSubmodule R s T` vanishes on `(-∞, t₀]`, then `u` vanishes for `t ≤ t₀` and
   for `R + (t - t₀) < ‖x‖`, and every active linear wave solution lies in
   `obsSourceSubmodule (R + T) s T`.

## Main declarations

* `HyperbolicWave.isLinearWaveSolution_vanish_movingBall`
* `HyperbolicWave.eq_zero_of_isLinearWaveSolution_continuous`
* `HyperbolicWave.isLinearWaveSolution_vanish_forwardCone`
* `HyperbolicWave.mem_obsSourceSubmodule_of_isLinearWaveSolution`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4.3 & §7.2.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Gradient RealInnerProductSpace

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section UniquenessAndCausalSupport

private lemma lp_top_zero_ae' :
    ((0 : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
      =ᵐ[volume] 0 := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))

private lemma ae_of_ae_top' {P : E3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3), P x) :
    ∀ᵐ x ∂(volume : Measure E3), P x := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma kineticGradConeEnergy_deriv_null_at_zero {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    {u : TauCeti.SpacetimeSobolev ⊤ s T} (hu_dt1 : u.dt1 (Nat.le_of_succ_le hs) 0 = 0)
    (g : E3 → ℝ) :
    ∫ x : E3, g x * (u.boxSlice hs 0 : E3 → ℝ) x *
      (TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) 0) : E3 → ℝ) x ∂volume = 0 := by
  have h0 : TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) 0) = 0 := by
    rw [hu_dt1, ← TauCeti.Wkp.valueL_apply, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_of_ae_top' (Lp.coeFn_zero ℝ 2
    ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)))] with x hx
  rw [h0, hx, Pi.zero_apply, mul_zero]

private lemma eq_of_continuousRep_eq_on_Icc' {T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s)
    {u v : TauCeti.SpacetimeSobolev ⊤ s T}
    (h : ∀ p : TauCeti.Spacetime3,
      p.snd ∈ Set.Icc 0 T → u.continuousRep hs p = v.continuousRep hs p) :
    u = v := by
  refine TauCeti.SpacetimeSobolev.ext_evalTime hT fun t ht ↦ TauCeti.Wkp.ext s (Lp.ext ?_)
  have hae : (TauCeti.Wkp.value s (u.evalTime t) : E3 → ℝ) =ᵐ[volume]
      (TauCeti.Wkp.value s (v.evalTime t) : E3 → ℝ) := by
    filter_upwards [u.evalTime_ae_eq_continuousRep hs t, v.evalTime_ae_eq_continuousRep hs t]
      with x hux hvx
    rw [hux, hvx]
    exact h (TauCeti.mkSpacetime t x) (by simpa only [TauCeti.mkSpacetime_snd] using ht)
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

private lemma movingConeEnergy_eq_zero_of_zero_data {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    {u : TauCeti.SpacetimeSobolev ⊤ s T} (hu0 : u.evalTime 0 = 0)
    (hu_dt0 : u.dt1 (Nat.le_of_succ_le hs) 0 = 0) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) :
    movingConeEnergy hs u x₀ R₀ δ hδ 0 = 0 := by
  have hdt0 : TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) 0) = 0 := by
    rw [hu_dt0, ← TauCeti.Wkp.valueL_apply, map_zero]
  have hval0 : TauCeti.Wkp.value s (u.evalTime 0) = 0 := by
    rw [hu0, ← TauCeti.Wkp.valueL_apply, map_zero]
  have hgrad0 : TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime 0))) = 0 := by
    have hlow : TauCeti.Wkp.lowerOrderIter hs (u.evalTime 0) = 0 := by
      rw [hu0, TauCeti.Wkp.lowerOrderIter_zero]
    rw [hlow, ← TauCeti.Wkp.firstOrderL_apply, map_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
  have hi1 : ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ 0 hδ)
      (TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) 0)),
      TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) 0)⟫_ℝ = 0 := by
    rw [hdt0, map_zero, inner_zero_left]
  have hi2 : ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ 0 hδ)
      (TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime 0)))),
      TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime 0)))⟫_ℝ = 0 := by
    rw [hgrad0, map_zero, inner_zero_left]
  have hi3 : ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ 0 hδ)
      (TauCeti.Wkp.value s (u.evalTime 0)),
      TauCeti.Wkp.value s (u.evalTime 0)⟫_ℝ = 0 := by
    rw [hval0, map_zero, inner_zero_left]
  have h1 := movingConeEnergy_def hs u x₀ R₀ δ hδ 0
  have h2 := kineticGradConeEnergy_def hs u x₀ R₀ δ hδ 0
  linarith [h1, h2, hi1, hi2, hi3]

private lemma movingCone_half_le_energy {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    ∫ x : E3, movingConeCutoffBcf x₀ R₀ δ t hδ x * ((1 / 2 : ℝ) *
        ((TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t) : E3 → ℝ) x ^ 2 +
          (TauCeti.Wkp.value s (u.evalTime t) : E3 → ℝ) x ^ 2)) ∂volume ≤
      movingConeEnergy hs u x₀ R₀ δ hδ t := by
  let χ := movingConeCutoffBcf x₀ R₀ δ t hδ
  let dt1V := TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t)
  let valV := TauCeti.Wkp.value s (u.evalTime t)
  let gradV := TauCeti.W1p.gradient
    (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime t)))
  have heq1 : ∫ x : E3, χ x * ((1 / 2 : ℝ) * ((dt1V : E3 → ℝ) x ^ 2 + (valV : E3 → ℝ) x ^ 2))
        ∂volume =
      (1 / 2 : ℝ) * (⟪bcfSmulL2 volume χ dt1V, dt1V⟫_ℝ + ⟪bcfSmulL2 volume χ valV, valV⟫_ℝ) := by
    rw [inner_bcfSmulL2_eq_integral volume χ dt1V dt1V,
      inner_bcfSmulL2_eq_integral volume χ valV valV,
      ← integral_add
        (integrable_bcf_mul_inner volume χ dt1V dt1V)
        (integrable_bcf_mul_inner volume χ valV valV),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
    ring
  have hgrad_nonneg : 0 ≤ ⟪bcfSmulL2 volume χ gradV, gradV⟫_ℝ := by
    rw [inner_bcfSmulL2_eq_integral volume χ gradV gradV]
    refine integral_nonneg fun x ↦ ?_
    have hχx : 0 ≤ χ x := by
      dsimp only [χ]; rw [movingConeCutoffBcf_apply]
      exact movingConeCutoff_nonneg x₀ R₀ δ t x
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg hχx (sq_nonneg _)
  have h1 := movingConeEnergy_def hs u x₀ R₀ δ hδ t
  have h2 := kineticGradConeEnergy_def hs u x₀ R₀ δ hδ t
  have heq_E : movingConeEnergy hs u x₀ R₀ δ hδ t =
      (1 / 2 : ℝ) * (⟪bcfSmulL2 volume χ dt1V, dt1V⟫_ℝ + ⟪bcfSmulL2 volume χ valV, valV⟫_ℝ) +
        (1 / 2 : ℝ) * ⟪bcfSmulL2 volume χ gradV, gradV⟫_ℝ := by
    dsimp only [χ, dt1V, valV, gradV]
    linarith [h1, h2]
  rw [heq1, heq_E]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hgrad_nonneg)

private lemma movingConeEnergy_deriv_bound {V : TauCeti.Spacetime3 → ℝ}
    {s : ℕ} (hs : 2 ≤ s) {T : ℝ} (hT : 0 < T) {t₁ r₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) T) (hr₁ : 0 < r₁) (x₀ : E3)
    {F u : TauCeti.SpacetimeSobolev ⊤ s T}
    (hu_dt0 : u.dt1 (Nat.le_of_succ_le hs) 0 = 0)
    (hu_pde : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : E3 ∂volume,
      (u.boxSlice hs t : E3 → ℝ) x +
        V (TauCeti.mkSpacetime t x) * u.continuousRep hs (TauCeti.mkSpacetime t x) =
          (TauCeti.Wkp.value s (F.evalTime t) : E3 → ℝ) x)
    (hF : ∀ t ∈ Set.Ioo (0 : ℝ) t₁, ∀ᵐ x : E3 ∂volume,
      ‖x - x₀‖ ≤ r₁ + (t₁ - t) → (TauCeti.Wkp.value s (F.evalTime t) : E3 → ℝ) x = 0)
    {M_V : ℝ} (hMV0 : 0 ≤ M_V)
    (hV_bnd : ∀ p ∈ TauCeti.spacetimeCylinderCompact T (‖x₀‖ + (r₁ + t₁) + 1), |V p| ≤ M_V)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) t₁) :
    ∃ d : ℝ, HasDerivWithinAt (movingConeEnergy hs u x₀ (r₁ + t₁) (r₁ / 2) (half_pos hr₁)) d
      (Set.Ici t) t ∧
      d ≤ (1 + M_V) * movingConeEnergy hs u x₀ (r₁ + t₁) (r₁ / 2) (half_pos hr₁) t := by
  let R₀ : ℝ := r₁ + t₁
  let δ : ℝ := r₁ / 2
  have hδ_pos : 0 < δ := half_pos hr₁
  have ht_icc : t ∈ Set.Icc (0 : ℝ) (max 0 T) := by
    rw [max_eq_right hT.le]; exact ⟨ht.1, ht.2.le.trans ht₁.2⟩
  have hcone : δ < R₀ - t := by dsimp only [δ, R₀]; linarith [ht.2]
  obtain ⟨d_kg, hd_kg, hd_kg_le⟩ :=
    hasDerivWithinAt_kineticGradConeEnergy_le hs u x₀ R₀ δ hδ_pos ht_icc hcone
  obtain ⟨d_v, hd_v, hd_v_le'⟩ :=
    hasDerivWithinAt_movingConeL2_le hs u x₀ R₀ δ hδ_pos ht_icc
  have hd_E_Icc : HasDerivWithinAt (movingConeEnergy hs u x₀ R₀ δ hδ_pos)
      (d_kg + d_v) (Set.Icc 0 (max 0 T)) t :=
    (hd_kg.add hd_v).congr
      (fun τ _ ↦ by rw [Pi.add_apply, movingConeEnergy_def]; ring)
      (by rw [Pi.add_apply, movingConeEnergy_def]; ring)
  have hmem_nhds : Set.Icc (0 : ℝ) (max 0 T) ∈ 𝓝[Set.Ici t] t := by
    have htT : t < max 0 T := by rw [max_eq_right hT.le]; exact lt_of_lt_of_le ht.2 ht₁.2
    have hsub : Set.Ici t ∩ Set.Iio (max 0 T) ⊆ Set.Icc (0 : ℝ) (max 0 T) :=
      fun τ ⟨h1, h2⟩ ↦ ⟨ht.1.trans h1, h2.le⟩
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htT)) hsub
  refine ⟨d_kg + d_v, hd_E_Icc.mono_of_mem_nhdsWithin hmem_nhds, ?_⟩
  let χ := movingConeCutoffBcf x₀ R₀ δ t hδ_pos
  let dt1T := TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t)
  let valT := TauCeti.Wkp.value s (u.evalTime t)
  have hd_v_le : d_v ≤ ∫ x : E3, χ x * ((1 / 2 : ℝ) *
      ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) ∂volume := by
    have hint_p : Integrable (fun x : E3 ↦ χ x * (dt1T : E3 → ℝ) x *
        (valT : E3 → ℝ) x) volume := by
      refine (integrable_bcf_mul_inner volume χ dt1T valT).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring
    have hint_am : Integrable (fun x : E3 ↦ χ x * ((1 / 2 : ℝ) *
        ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2))) volume := by
      have h1 := integrable_bcf_mul_inner volume χ dt1T dt1T
      have h2 := integrable_bcf_mul_inner volume χ valT valT
      refine ((h1.add h2).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
      ring
    have hin_am : ∫ x : E3, movingConeCutoff x₀ R₀ δ t x *
          (dt1T : E3 → ℝ) x * (valT : E3 → ℝ) x ∂volume ≤
        ∫ x : E3, χ x * ((1 / 2 : ℝ) *
          ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) ∂volume := by
      rw [show ∫ x : E3, movingConeCutoff x₀ R₀ δ t x * (dt1T : E3 → ℝ) x *
          (valT : E3 → ℝ) x ∂volume =
        ∫ x : E3, χ x * (dt1T : E3 → ℝ) x *
          (valT : E3 → ℝ) x ∂volume from integral_congr_ae (Eventually.of_forall
            fun x ↦ by dsimp only [χ]; rw [movingConeCutoffBcf_apply])]
      refine integral_mono hint_p hint_am fun x ↦ ?_
      have hχx : 0 ≤ χ x := by
        dsimp only [χ]; rw [movingConeCutoffBcf_apply]
        exact movingConeCutoff_nonneg x₀ R₀ δ t x
      nlinarith [sq_nonneg ((dt1T : E3 → ℝ) x - (valT : E3 → ℝ) x)]
    exact hd_v_le'.trans hin_am
  have hkg_bound : d_kg ≤ M_V * ∫ x : E3, χ x * ((1 / 2 : ℝ) *
      ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) ∂volume := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hzero := kineticGradConeEnergy_deriv_null_at_zero hs hu_dt0
        (movingConeCutoff x₀ R₀ δ 0)
      have hnonneg : 0 ≤ M_V * ∫ x : E3, χ x * ((1 / 2 : ℝ) *
          ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) ∂volume :=
        mul_nonneg hMV0 (integral_nonneg fun x ↦ by
          have hχx : 0 ≤ χ x := by
            dsimp only [χ]; rw [movingConeCutoffBcf_apply]
            exact movingConeCutoff_nonneg x₀ R₀ δ 0 x
          exact mul_nonneg hχx (by positivity))
      exact hd_kg_le.trans (le_trans (le_of_eq hzero) hnonneg)
    · have ht_ioo : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht_pos, lt_of_lt_of_le ht.2 ht₁.2⟩
      have ht_t1 : t ∈ Set.Ioo (0 : ℝ) t₁ := ⟨ht_pos, ht.2⟩
      have hint_box : Integrable (fun x : E3 ↦ χ x * (u.boxSlice hs t : E3 → ℝ) x *
          (dt1T : E3 → ℝ) x) volume := by
        refine (integrable_bcf_mul_inner volume χ (u.boxSlice hs t) dt1T).congr
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring
      have hint_am : Integrable (fun x : E3 ↦ M_V * (χ x * ((1 / 2 : ℝ) *
          ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)))) volume := by
        have h1 := integrable_bcf_mul_inner volume χ dt1T dt1T
        have h2 := integrable_bcf_mul_inner volume χ valT valT
        refine (((h1.add h2).const_mul (1 / 2 : ℝ)).const_mul M_V).congr
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
        ring
      have hF_ae : ∀ᵐ x : E3 ∂volume,
          ‖x - x₀‖ ≤ R₀ - t → (TauCeti.Wkp.value s (F.evalTime t) : E3 → ℝ) x = 0 := by
        simpa only [R₀, add_sub_assoc] using hF t ht_t1
      have hae_le : (fun x : E3 ↦ χ x * (u.boxSlice hs t : E3 → ℝ) x *
            (dt1T : E3 → ℝ) x) ≤ᵐ[volume]
          fun x : E3 ↦ M_V * (χ x * ((1 / 2 : ℝ) * ((dt1T : E3 → ℝ) x ^ 2 +
            (valT : E3 → ℝ) x ^ 2))) := by
        filter_upwards [hu_pde t ht_ioo, u.evalTime_ae_eq_continuousRep hs t, hF_ae]
          with x hpde hrep hFx
        by_cases hball : ‖x - x₀‖ < R₀ - t
        · have hFx0 : (TauCeti.Wkp.value s (F.evalTime t) : E3 → ℝ) x = 0 := hFx hball.le
          have hpde' : (u.boxSlice hs t : E3 → ℝ) x =
              -V (TauCeti.mkSpacetime t x) * (valT : E3 → ℝ) x := by
            have hrep' : (valT : E3 → ℝ) x = u.continuousRep hs (TauCeti.mkSpacetime t x) := hrep
            rw [hFx0, ← hrep'] at hpde
            linarith
          have hcyl : TauCeti.mkSpacetime t x ∈
              TauCeti.spacetimeCylinderCompact T (‖x₀‖ + R₀ + 1) := by
            rw [TauCeti.mem_spacetimeCylinderCompact_iff, TauCeti.mkSpacetime_snd,
              TauCeti.mkSpacetime_fst]
            refine ⟨⟨ht.1, ht.2.le.trans ht₁.2⟩, ?_⟩
            have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
              simpa only [add_sub_cancel] using norm_add_le x₀ (x - x₀)
            linarith
          have hVx : |V (TauCeti.mkSpacetime t x)| ≤ M_V := hV_bnd _ hcyl
          have hχx : 0 ≤ χ x := by
            dsimp only [χ]; rw [movingConeCutoffBcf_apply]
            exact movingConeCutoff_nonneg x₀ R₀ δ t x
          have hprod : (-V (TauCeti.mkSpacetime t x) * (valT : E3 → ℝ) x) *
              (dt1T : E3 → ℝ) x ≤
              M_V * ((1 / 2 : ℝ) * ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) := by
            have h_ab : -(V (TauCeti.mkSpacetime t x) * (valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x) ≤
                |V (TauCeti.mkSpacetime t x)| * |(valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x| := by
              calc -(V (TauCeti.mkSpacetime t x) * (valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x)
                  ≤ |V (TauCeti.mkSpacetime t x) * ((valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x)| := by
                    rw [← mul_assoc]; exact neg_le_abs _
                _ = |V (TauCeti.mkSpacetime t x)| * |(valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x| :=
                    abs_mul _ _
            have h_half : |(valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x| ≤
                (1 / 2 : ℝ) * ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2) := by
              rw [abs_mul]
              nlinarith [sq_nonneg (|(dt1T : E3 → ℝ) x| - |(valT : E3 → ℝ) x|),
                sq_abs ((dt1T : E3 → ℝ) x), sq_abs ((valT : E3 → ℝ) x)]
            calc (-V (TauCeti.mkSpacetime t x) * (valT : E3 → ℝ) x) * (dt1T : E3 → ℝ) x
                = -(V (TauCeti.mkSpacetime t x) * (valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x) := by
                  ring
              _ ≤ |V (TauCeti.mkSpacetime t x)| * |(valT : E3 → ℝ) x * (dt1T : E3 → ℝ) x| := h_ab
              _ ≤ M_V * ((1 / 2 : ℝ) * ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) :=
                  mul_le_mul hVx h_half (abs_nonneg _) hMV0
          have hmul_eq : χ x * (u.boxSlice hs t : E3 → ℝ) x * (dt1T : E3 → ℝ) x =
              χ x * ((-V (TauCeti.mkSpacetime t x) * (valT : E3 → ℝ) x) *
                (dt1T : E3 → ℝ) x) := by
            rw [hpde']; ring
          rw [hmul_eq]
          exact (mul_le_mul_of_nonneg_left hprod hχx).trans_eq (by ring)
        · push Not at hball
          have hχ0 : χ x = 0 := by
            dsimp only [χ]; rw [movingConeCutoffBcf_apply]
            exact movingConeCutoff_eq_zero_of_le x₀ R₀ hδ_pos hball
          change χ x * (u.boxSlice hs t : E3 → ℝ) x * (dt1T : E3 → ℝ) x ≤
            M_V * (χ x * ((1 / 2 : ℝ) * ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)))
          rw [hχ0]
          simp
      have him := integral_mono_ae hint_box hint_am hae_le
      rw [integral_const_mul] at him
      have heq_box : ∫ x : E3, movingConeCutoff x₀ R₀ δ t x * (u.boxSlice hs t : E3 → ℝ) x *
            (dt1T : E3 → ℝ) x ∂volume =
          ∫ x : E3, χ x * (u.boxSlice hs t : E3 → ℝ) x * (dt1T : E3 → ℝ) x ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [χ]; rw [movingConeCutoffBcf_apply])
      exact hd_kg_le.trans (heq_box ▸ him)
  have h_half_le_E : ∫ x : E3, χ x * ((1 / 2 : ℝ) *
        ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) ∂volume ≤
      movingConeEnergy hs u x₀ R₀ δ hδ_pos t :=
    movingCone_half_le_energy hs u x₀ R₀ δ hδ_pos t
  calc d_kg + d_v
      ≤ (M_V + 1) * ∫ x : E3, χ x * ((1 / 2 : ℝ) *
          ((dt1T : E3 → ℝ) x ^ 2 + (valT : E3 → ℝ) x ^ 2)) ∂volume := by
        linarith
    _ ≤ (M_V + 1) * movingConeEnergy hs u x₀ R₀ δ hδ_pos t :=
        mul_le_mul_of_nonneg_left h_half_le_E (by positivity)
    _ = (1 + M_V) * movingConeEnergy hs u x₀ R₀ δ hδ_pos t := by ring

/-- **Localized moving-cone uniqueness / finite speed of propagation**: if `(□ + V) u = F` with
continuous `V : Spacetime3 → ℝ`, `0 < T`, `t₁ ∈ [0, T]`, `0 < r₁`, and `F(t)` vanishes a.e. inside
`closedBall x₀ (r₁ + (t₁ - t))` for all `t ∈ (0, t₁)`, then `u.continuousRep hs (mkSpacetime t x)`
vanishes for all `t ∈ [0, t₁]` and `x ∈ closedBall x₀ (r₁ / 2 + (t₁ - t))`. -/
theorem isLinearWaveSolution_vanish_movingBall {V : TauCeti.Spacetime3 → ℝ} (hV : Continuous V)
    {s : ℕ} (hs : 2 ≤ s) {T : ℝ} (hT : 0 < T) {t₁ r₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) T) (hr₁ : 0 < r₁) (x₀ : E3)
    {F u : TauCeti.SpacetimeSobolev ⊤ s T} (hu : TauCeti.IsLinearWaveSolution V hs F u)
    (hF : ∀ t ∈ Set.Ioo (0 : ℝ) t₁, ∀ᵐ x : E3 ∂volume,
      ‖x - x₀‖ ≤ r₁ + (t₁ - t) → (TauCeti.Wkp.value s (F.evalTime t) : E3 → ℝ) x = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) t₁, ∀ x : E3, ‖x - x₀‖ ≤ r₁ / 2 + (t₁ - t) →
      u.continuousRep hs (TauCeti.mkSpacetime t x) = 0 := by
  obtain ⟨hu0, hu_dt0, hu_pde⟩ := (TauCeti.isLinearWaveSolution_iff V hs F u).mp hu
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
  · intro t ht x _
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    have hval0 : TauCeti.Wkp.value s (u.evalTime 0) = 0 := by
      rw [hu0, ← TauCeti.Wkp.valueL_apply, map_zero]
    have hae0 : (fun y : E3 ↦ u.continuousRep hs (TauCeti.mkSpacetime 0 y)) =ᵐ[volume] 0 := by
      filter_upwards [(u.evalTime_ae_eq_continuousRep hs 0).symm, lp_top_zero_ae'] with y hy1 hy2
      rw [hy1, hval0, hy2]
    have hcont_mk : Continuous (fun y : E3 ↦ TauCeti.mkSpacetime 0 y) := by
      have hmk : (fun y : E3 ↦ TauCeti.mkSpacetime 0 y) =
          fun y : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (y, 0) :=
        funext fun y ↦ TauCeti.mkSpacetime_def 0 y
      rw [hmk]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcont_u := (u.continuous_continuousRep hs).comp hcont_mk
    exact congrFun ((hcont_u.ae_eq_iff_eq volume continuous_const).mp hae0) x
  · let R₀ : ℝ := r₁ + t₁
    let δ : ℝ := r₁ / 2
    have hδ_pos : 0 < δ := half_pos hr₁
    let K_cyl := TauCeti.spacetimeCylinderCompact T (‖x₀‖ + R₀ + 1)
    have hK_ne : K_cyl.Nonempty := ⟨TauCeti.mkSpacetime 0 0, by
      rw [TauCeti.mem_spacetimeCylinderCompact_iff, TauCeti.mkSpacetime_snd,
        TauCeti.mkSpacetime_fst, norm_zero]
      exact ⟨⟨le_rfl, hT.le⟩, by dsimp only [R₀]; linarith [norm_nonneg x₀]⟩⟩
    obtain ⟨p₀, _, hp₀_max⟩ := (TauCeti.isCompact_spacetimeCylinderCompact T
      (‖x₀‖ + R₀ + 1)).exists_isMaxOn hK_ne hV.abs.continuousOn
    let M_V : ℝ := |V p₀|
    have hMV0 : 0 ≤ M_V := abs_nonneg _
    have hV_bnd : ∀ p ∈ K_cyl, |V p| ≤ M_V := fun p hp ↦ isMaxOn_iff.mp hp₀_max p hp
    let E := movingConeEnergy hs u x₀ R₀ δ hδ_pos
    have hE_cont : ContinuousOn E (Set.Icc 0 t₁) :=
      (continuous_movingConeEnergy hs u x₀ R₀ δ hδ_pos).continuousOn
    have hE0 : E 0 = 0 :=
      movingConeEnergy_eq_zero_of_zero_data hs hu0 hu_dt0 x₀ R₀ δ hδ_pos
    let valFn := fun τ ↦ TauCeti.Wkp.value s (u.evalTime τ)
    have hE_liminf : ∀ t ∈ Set.Ico (0 : ℝ) t₁,
        ∃ d : ℝ, HasDerivWithinAt E d (Set.Ici t) t ∧ d ≤ (1 + M_V) * E t := fun t ht ↦
      movingConeEnergy_deriv_bound hs hT ht₁ hr₁ x₀ hu_dt0 hu_pde hF hMV0 hV_bnd ht
    let dFun : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ico (0 : ℝ) t₁
      then (hE_liminf t ht).choose else 0
    have hdFun_eq : ∀ (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) t₁),
        dFun t = (hE_liminf t ht).choose := fun t ht ↦ by simp only [dFun, ht, ↓reduceDIte]
    have hE_gron : ∀ t ∈ Set.Icc (0 : ℝ) t₁,
        E t ≤ gronwallBound 0 (1 + M_V) 0 (t - 0) :=
      le_gronwallBound_of_liminf_deriv_right_le (f' := dFun) hE_cont
        (fun t ht r hr ↦ by
          have hd_t := (hE_liminf t ht).choose_spec.1
          rw [hdFun_eq t ht] at hr
          simpa only [slope_def_field, div_eq_inv_mul, mul_comm] using
            hd_t.liminf_right_slope_le hr)
        hE0.le (fun t ht ↦ by
          rw [hdFun_eq t ht, add_zero]
          exact (hE_liminf t ht).choose_spec.2)
    intro t ht x hx
    have hEt0 : E t = 0 := le_antisymm
      ((hE_gron t ht).trans_eq (gronwallBound_ε0_δ0 (1 + M_V) (t - 0)))
      (movingConeEnergy_nonneg hs u x₀ R₀ δ hδ_pos t)
    have hval_int0 : ∫ y : E3, movingConeCutoff x₀ R₀ δ t y *
        (valFn t : E3 → ℝ) y ^ 2 ∂volume = 0 := by
      have hnonneg_kg := kineticGradConeEnergy_nonneg hs u x₀ R₀ δ hδ_pos t
      have hnonneg_v : 0 ≤ ∫ y : E3, movingConeCutoff x₀ R₀ δ t y *
          (valFn t : E3 → ℝ) y ^ 2 ∂volume :=
        integral_nonneg fun y ↦ mul_nonneg (movingConeCutoff_nonneg x₀ R₀ δ t y) (sq_nonneg _)
      have heq_inner : ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ_pos)
            (valFn t), valFn t⟫_ℝ =
          ∫ y : E3, movingConeCutoff x₀ R₀ δ t y * (valFn t : E3 → ℝ) y ^ 2 ∂volume := by
        rw [inner_bcfSmulL2_eq_integral volume _ (valFn t) (valFn t)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial]; ring
      have hE_def := movingConeEnergy_def hs u x₀ R₀ δ hδ_pos t
      dsimp only [E] at hEt0
      dsimp only [valFn] at heq_inner hnonneg_v
      linarith [hEt0, hE_def, heq_inner, hnonneg_kg, hnonneg_v]
    have hint_v : Integrable (fun y : E3 ↦ movingConeCutoff x₀ R₀ δ t y *
        (valFn t : E3 → ℝ) y ^ 2) volume := by
      refine (integrable_bcf_mul_inner volume (movingConeCutoffBcf x₀ R₀ δ t hδ_pos)
        (valFn t) (valFn t)).congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial]; ring
    have hae_v0 := (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg
      (movingConeCutoff_nonneg x₀ R₀ δ t y) (sq_nonneg _)) hint_v).mp hval_int0
    have hae_rep0 : ∀ᵐ y : E3 ∂volume,
        movingConeCutoff x₀ R₀ δ t y *
          (u.continuousRep hs (TauCeti.mkSpacetime t y)) ^ 2 = 0 := by
      filter_upwards [hae_v0, u.evalTime_ae_eq_continuousRep hs t] with y hy1 hy2
      change movingConeCutoff x₀ R₀ δ t y * (valFn t : E3 → ℝ) y ^ 2 = 0 at hy1
      dsimp only [valFn] at hy1
      rwa [hy2] at hy1
    have hcont_mk : Continuous (fun y : E3 ↦ TauCeti.mkSpacetime t y) := by
      have hmk : (fun y : E3 ↦ TauCeti.mkSpacetime t y) =
          fun y : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (y, t) :=
        funext fun y ↦ TauCeti.mkSpacetime_def t y
      rw [hmk]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcont_prod : Continuous (fun y : E3 ↦ movingConeCutoff x₀ R₀ δ t y *
        (u.continuousRep hs (TauCeti.mkSpacetime t y)) ^ 2) :=
      (continuous_movingConeCutoff x₀ R₀ δ t).mul
        (((u.continuous_continuousRep hs).comp hcont_mk).pow 2)
    have hpt0 := congrFun ((hcont_prod.ae_eq_iff_eq volume continuous_const).mp hae_rep0) x
    have hcut1 : movingConeCutoff x₀ R₀ δ t x = 1 :=
      movingConeCutoff_eq_one_of_le x₀ R₀ hδ_pos (by dsimp only [R₀, δ]; linarith)
    rw [hcut1, one_mul, sq_eq_zero_iff] at hpt0
    exact hpt0

/-- **Global homogeneous wave uniqueness for arbitrary continuous potentials**: if `0 < T`,
`V : Spacetime3 → ℝ` is continuous, `2 ≤ s`, and `IsLinearWaveSolution V hs 0 w`, then `w = 0`. -/
theorem eq_zero_of_isLinearWaveSolution_continuous {V : TauCeti.Spacetime3 → ℝ} (hV : Continuous V)
    {s : ℕ} (hs : 2 ≤ s) {T : ℝ} (hT : 0 < T) {w : TauCeti.SpacetimeSobolev ⊤ s T}
    (hw : TauCeti.IsLinearWaveSolution V hs 0 w) : w = 0 := by
  refine eq_of_continuousRep_eq_on_Icc' hT hs fun p hp ↦ ?_
  rw [TauCeti.SpacetimeSobolev.zero_continuousRep, Pi.zero_apply]
  have h0 : ∀ t ∈ Set.Ioo (0 : ℝ) p.snd, ∀ᵐ x : E3 ∂volume,
      ‖x - p.fst‖ ≤ 1 + (p.snd - t) →
        (TauCeti.Wkp.value s ((0 : TauCeti.SpacetimeSobolev ⊤ s T).evalTime t) : E3 → ℝ) x = 0 :=
    fun t _ ↦ by
      filter_upwards [lp_top_zero_ae'] with x hx _
      rw [TauCeti.SpacetimeSobolev.zero_evalTime, ← TauCeti.Wkp.valueL_apply, map_zero]
      exact hx
  have hvan := isLinearWaveSolution_vanish_movingBall hV hs hT hp zero_lt_one p.fst hw h0
    p.snd ⟨hp.1, le_rfl⟩ p.fst (by simp)
  simpa only [TauCeti.mkSpacetime_snd_fst] using hvan

/-- **Finite propagation speed in future causal cones**: if `0 < T`, `V` is continuous,
`F : obsSourceSubmodule R s T` vanishes on `(-∞, t₀]`, and `(□ + V) u = F`, then
`u.continuousRep hs q = 0` at every `q` with `q.snd ≤ t₀` or `R + (q.snd - t₀) < ‖q.fst‖`. -/
theorem isLinearWaveSolution_vanish_forwardCone {V : TauCeti.Spacetime3 → ℝ} (hV : Continuous V)
    {R T t₀ : ℝ} (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s)
    (F : TauCeti.obsSourceSubmodule R s T) {u : TauCeti.SpacetimeSobolev ⊤ s T}
    (hu : TauCeti.IsLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) u)
    (hF : ∀ t : ℝ, t ≤ t₀ → F.1.evalTime t = 0) {q : TauCeti.Spacetime3}
    (hq : q.snd ≤ t₀ ∨ R + (q.snd - t₀) < ‖q.fst‖) :
    u.continuousRep hs q = 0 := by
  have heval_clamp : ∀ t₁ : ℝ, T ≤ t₁ →
      u.continuousRep hs (TauCeti.mkSpacetime t₁ q.fst) =
        u.continuousRep hs (TauCeti.mkSpacetime T q.fst) := fun t₁ ht₁ ↦ by
    have hslice : u.evalTime t₁ = u.evalTime T := by
      rcases eq_or_lt_of_le ht₁ with rfl | hlt
      · rfl
      · have hgt_max : max 0 T < t₁ := by rwa [max_eq_right hT.le]
        have hslice_top := u.slice_of_gt_top 0 (Nat.zero_le s) t₁ hgt_max
        rw [max_eq_right hT.le] at hslice_top
        simpa only [TauCeti.SpacetimeSobolev.evalTime_def] using hslice_top
    simp only [TauCeti.SpacetimeSobolev.continuousRep_def, TauCeti.mkSpacetime_snd,
      TauCeti.mkSpacetime_fst, hslice]
  let t' : ℝ := min q.snd T
  by_cases hq0 : q.snd ≤ 0
  · exact hu.continuousRep_eq_zero_of_timeCoord_nonpos hq0
  · push Not at hq0
    have ht' : t' ∈ Set.Icc (0 : ℝ) T := ⟨le_min hq0.le hT.le, min_le_right q.snd T⟩
    have h_eq : u.continuousRep hs q = u.continuousRep hs (TauCeti.mkSpacetime t' q.fst) := by
      rcases le_or_gt q.snd T with hle | hgt
      · simp [t', min_eq_left hle, TauCeti.mkSpacetime_snd_fst]
      · simp only [t', min_eq_right hgt.le]
        have h := heval_clamp q.snd hgt.le
        simpa only [TauCeti.mkSpacetime_snd_fst] using h
    rw [h_eq]
    rcases hq with hle_t₀ | hfar
    · have hF0 : ∀ t ∈ Set.Ioo (0 : ℝ) t', ∀ᵐ x : E3 ∂volume,
          ‖x - q.fst‖ ≤ 1 + (t' - t) →
            (TauCeti.Wkp.value s (F.1.evalTime t) : E3 → ℝ) x = 0 := fun t ht ↦ by
        have htt₀ : t ≤ t₀ := ht.2.le.trans ((min_le_left q.snd T).trans hle_t₀)
        filter_upwards [lp_top_zero_ae'] with x hx _
        rw [hF t htt₀, ← TauCeti.Wkp.valueL_apply, map_zero]
        exact hx
      exact isLinearWaveSolution_vanish_movingBall hV hs hT ht' zero_lt_one q.fst hu hF0
        t' ⟨ht'.1, le_rfl⟩ q.fst (by simp)
    · have ht't₀ : t' ≤ t₀ ∨ R + (t' - t₀) < ‖q.fst‖ := by
        rcases le_or_gt t' t₀ with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_left q.snd T]) hfar)
      rcases ht't₀ with hle_t₀ | hfar'
      · have hF0 : ∀ t ∈ Set.Ioo (0 : ℝ) t', ∀ᵐ x : E3 ∂volume,
            ‖x - q.fst‖ ≤ 1 + (t' - t) →
              (TauCeti.Wkp.value s (F.1.evalTime t) : E3 → ℝ) x = 0 := fun t ht ↦ by
          have htt₀ : t ≤ t₀ := ht.2.le.trans hle_t₀
          filter_upwards [lp_top_zero_ae'] with x hx _
          rw [hF t htt₀, ← TauCeti.Wkp.valueL_apply, map_zero]
          exact hx
        exact isLinearWaveSolution_vanish_movingBall hV hs hT ht' zero_lt_one q.fst hu hF0
          t' ⟨ht'.1, le_rfl⟩ q.fst (by simp)
      · let r₁ : ℝ := (‖q.fst‖ - R - (t' - t₀)) / 2
        have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
        have hF0 : ∀ t ∈ Set.Ioo (0 : ℝ) t', ∀ᵐ x : E3 ∂volume,
            ‖x - q.fst‖ ≤ r₁ + (t' - t) →
              (TauCeti.Wkp.value s (F.1.evalTime t) : E3 → ℝ) x = 0 := fun t ht ↦ by
          by_cases htt₀ : t ≤ t₀
          · filter_upwards [lp_top_zero_ae'] with x hx _
            rw [hF t htt₀, ← TauCeti.Wkp.valueL_apply, map_zero]
            exact hx
          · push Not at htt₀
            filter_upwards [F.1.evalTime_ae_eq_continuousRep hs t] with x hrep hx_ball
            have htri : ‖q.fst‖ ≤ ‖x‖ + ‖x - q.fst‖ := by
              simpa only [sub_add_cancel] using norm_add_le (q.fst - x) x |>.trans_eq (by
                rw [add_comm, norm_sub_rev])
            have hR_lt : R < ‖x‖ := by dsimp only [r₁] at hx_ball; linarith
            rw [hrep]
            exact TauCeti.obsSourceSubmodule_continuousRep_eq_zero hs F
              (by simpa only [TauCeti.mkSpacetime_fst] using hR_lt)
        exact isLinearWaveSolution_vanish_movingBall hV hs hT ht' hr₁ q.fst hu hF0
          t' ⟨ht'.1, le_rfl⟩ q.fst (by simp only [sub_self, norm_zero, add_zero]; positivity)

/-- **Support enclosure for active linear waves**: whenever `0 < T`, `V` is continuous, `2 ≤ s`,
`F : obsSourceSubmodule R s T`, and `(□ + V) u = F`, `u` lies in `obsSourceSubmodule (R + T) s T`.
-/
theorem mem_obsSourceSubmodule_of_isLinearWaveSolution {V : TauCeti.Spacetime3 → ℝ}
    (hV : Continuous V) {R T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s)
    (F : TauCeti.obsSourceSubmodule R s T) {u : TauCeti.SpacetimeSobolev ⊤ s T}
    (hu : TauCeti.IsLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) u) :
    u ∈ TauCeti.obsSourceSubmodule (R + T) s T := by
  obtain ⟨hu0, -, -⟩ :=
    (TauCeti.isLinearWaveSolution_iff V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) u).mp hu
  rw [TauCeti.mem_obsSourceSubmodule_iff]
  refine TauCeti.SpacetimeSobolev.eq_zero_of_evalTime_eq_zero hT _ fun t ht ↦ ?_
  rw [TauCeti.SpacetimeSobolev.restrictSpatial_evalTime]
  apply TauCeti.Wkp.ext s
  rw [← TauCeti.Wkp.valueL_apply s 0, map_zero]
  apply Lp.ext
  let W := TauCeti.extComplOpens (⊤ : Opens E3) (Metric.isClosed_closedBall (x := 0) (ε := R + T))
  let hle := TauCeti.extComplOpens_le (⊤ : Opens E3)
    (Metric.isClosed_closedBall (x := 0) (ε := R + T))
  have hae_zero : ∀ᵐ x : E3 ∂(volume : Measure E3).restrict (W : Set E3),
      u.continuousRep hs (TauCeti.mkSpacetime t x) = 0 := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hxW
    have hx_gt : R + T < ‖x‖ := by
      have hx_not := ((TauCeti.coe_extComplOpens (⊤ : Opens E3)
        (Metric.isClosed_closedBall (x := (0 : E3)) (ε := R + T))).subset hxW).1
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
      exact hx_not
    by_cases ht0 : t = 0
    · subst ht0
      have hval0 : TauCeti.Wkp.value s (u.evalTime 0) = 0 := by
        rw [hu0, ← TauCeti.Wkp.valueL_apply, map_zero]
      have hae0 : (fun y : E3 ↦ u.continuousRep hs (TauCeti.mkSpacetime 0 y)) =ᵐ[volume] 0 := by
        filter_upwards [(u.evalTime_ae_eq_continuousRep hs 0).symm, lp_top_zero_ae']
          with y hy1 hy2
        rw [hy1, hval0, hy2]
      have hcont_mk : Continuous (fun y : E3 ↦ TauCeti.mkSpacetime 0 y) := by
        have hmk : (fun y : E3 ↦ TauCeti.mkSpacetime 0 y) =
            fun y : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (y, 0) :=
          funext fun y ↦ TauCeti.mkSpacetime_def 0 y
        rw [hmk]
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact congrFun (((u.continuous_continuousRep hs).comp
        hcont_mk).ae_eq_iff_eq volume continuous_const |>.mp hae0) x
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let r₁ : ℝ := (‖x‖ - (R + T)) / 2
      have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
      have hF0 : ∀ τ ∈ Set.Ioo (0 : ℝ) t, ∀ᵐ y : E3 ∂volume,
          ‖y - x‖ ≤ r₁ + (t - τ) →
            (TauCeti.Wkp.value s (F.1.evalTime τ) : E3 → ℝ) y = 0 := fun τ hτ ↦ by
        filter_upwards [F.1.evalTime_ae_eq_continuousRep hs τ] with y hy hy_ball
        have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - y) y |>.trans_eq (by
            rw [add_comm, norm_sub_rev])
        have hR_lt : R < ‖y‖ := by dsimp only [r₁] at hy_ball; linarith [hτ.1, ht.2]
        rw [hy]
        exact TauCeti.obsSourceSubmodule_continuousRep_eq_zero hs F
          (by simpa only [TauCeti.mkSpacetime_fst] using hR_lt)
      exact isLinearWaveSolution_vanish_movingBall hV hs hT ht hr₁ x hu hF0
        t ⟨ht.1, le_rfl⟩ x (by simp only [sub_self, norm_zero, add_zero]; positivity)
  filter_upwards [TauCeti.Wkp.value_restrictL_ae hle s (u.evalTime t),
    ae_restrict_of_ae (u.evalTime_ae_eq_continuousRep hs t), hae_zero,
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3))] with x h1 h2 h3 h0
  rw [h1, h2, h3, h0, Pi.zero_apply]

end UniquenessAndCausalSupport

end HyperbolicWave

end
