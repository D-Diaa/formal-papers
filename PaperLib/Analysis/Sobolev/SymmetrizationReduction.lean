/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.NestedBallDrift
public import PaperLib.Analysis.SobolevSymmetrization.CoareaDistribution
public import PaperLib.Analysis.Sobolev.NormalizedPolyaSzego

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Radial Tail Bounds and Layer-Cake Symmetric-Difference Identity

This module establishes the radial superlevel characterization, radial upper-tail `L¹` bound,
unconditional `d₁(u)` bound, and symmetric-difference layer-cake representation in dimension
`n ≥ 2` for `u ∈ W^{1,2}_0(Ω)` on a bounded open set `Ω ⊆ ℝⁿ` (`\label{lem:sr-global-l1}`):

* Radial superlevel identification `{u* > t} =ᵐ B(0, ρ(t))` and perimeter formula
  `P_*(t) = n ω_n^(1/n) μ_u(t)^((n - 1)/n)`.
* Radial profile package `exists_radialProfile_schwarzSymmetrization_p2` with positivity on
  `(0, R₀)`, vanishing on `[R₀, ∞)`, and radius inversion `ρ(v(r)) = r` wherever `v'(r) < 0`.
* Upper-tail bound `∫_{Ω*} (u* - t₀)⁺ ≤ (ω_n^(-1/n) / n) μ_u(t₀)^(1/n + 1/2) ‖∇u*‖₂` and
  unconditional `d₁(u)` bound `schwarzL1Distance_le_mul`.
* Layer-cake symmetric-difference identity
  `∫ ||ũ(x)| - ũ*(x - c₀)| dx = ∫_0^∞ |U(t) ∆ B(c₀, ρ(t))| dt`.

## Main results

* `PaperLib.Analysis.Sobolev.superlevel_schwarzSymmetrization_ae_eq_ball`
* `PaperLib.Analysis.Sobolev.exists_radialProfile_schwarzSymmetrization_p2`
* `PaperLib.Analysis.Sobolev.setIntegral_posPartAbove_schwarzSymmetrization_le`
* `PaperLib.Analysis.Sobolev.schwarzL1Distance_le_mul`
* `PaperLib.Analysis.Sobolev.integral_abs_indicator_sub_schwarzSymmetrization_eq`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization Set
  TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise symmDiff

/-! ### 1. Radial Superlevel Identification and Unconditional `L¹` Bounds -/

private lemma schwarzSymm_eq_canonical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₂ : (1 : ℝ≥0∞) < 2} {q₂ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u) :
    ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  intro hΩ₁ f₁ p₁ q₁
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

private lemma distributionFun_zero_eq_support {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 volume Ω p) :
    distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p)) 0 =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0} := by
  rw [distributionFun_restrict_eq]
  congr 1; ext x
  simp only [mem_sep_iff, abs_pos]

private lemma ae_imp_of_ae_restrict {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → β} (h : f =ᵐ[μ.restrict s] g) (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → f x = g x :=
  (ae_restrict_iff' hs).1 h

private lemma superlevel_radial_sSup_ae_eq_ball {n : ℕ} (_hn : 2 ≤ n)
    {S_Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → ℝ} {t R_Ω μ_val : ℝ}
    (ht : 0 ≤ t) (_hRΩ_pos : 0 < R_Ω) (hμ_pos : 0 < μ_val)
    (hS_ball : S_Ω = ball 0 R_Ω)
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0))
    (hv_zero : ∀ r, R_Ω ≤ r → v r = 0)
    (hf_v : f =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_Ω)] fun x ↦ v ‖x‖)
    (hvol_eq_μ : volume.real {x ∈ S_Ω | t < f x} = μ_val) :
    let E := EuclideanSpace ℝ (Fin n)
    let ωₙ := volume.real (ball (0 : E) 1)
    {x ∈ S_Ω | t < f x} =ᵐ[volume] ball (0 : E) ((μ_val / ωₙ) ^ (n : ℝ)⁻¹) := by
  intro E ωₙ
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hn1 : 1 ≤ n := by omega
  let S := {r : ℝ | 0 < r ∧ t < v r}
  have hS_sub : S ⊆ Ioo 0 R_Ω := fun r ⟨hr0, htv⟩ ↦
    ⟨hr0, lt_of_not_ge fun hge ↦ (ht.trans_lt htv).ne' (hv_zero r hge)⟩
  have hS_bdd : BddAbove S := ⟨R_Ω, fun _ hr ↦ (hS_sub hr).2.le⟩
  have hS_ne : S.Nonempty := by
    by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
    have hsub0 : {x ∈ S_Ω | t < f x} ≤ᵐ[volume] (∅ : Set E) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
        ae_imp_of_ae_restrict hf_v measurableSet_ball] with x hx0 hxv ⟨hxΩ, htx⟩
      have hxB : x ∈ ball (0 : E) R_Ω := hS_ball.subset hxΩ
      rw [hxv hxB] at htx
      have hm : ‖x‖ ∈ S := ⟨norm_pos_iff.2 hx0, htx⟩
      rw [hem] at hm; exact hm
    have h0 : volume {x ∈ S_Ω | t < f x} = 0 :=
      le_antisymm ((measure_mono_ae hsub0).trans_eq measure_empty) zero_le
    exact hμ_pos.ne' (by rw [← hvol_eq_μ, measureReal_def, h0, ENNReal.toReal_zero])
  let rStar := sSup S
  have hrS_pos : 0 < rStar :=
    (hS_sub hS_ne.some_mem).1.trans_le (le_csSup hS_bdd hS_ne.some_mem)
  have hrS_le : rStar ≤ R_Ω := csSup_le hS_ne fun _ hr ↦ (hS_sub hr).2.le
  have hvrS_le : v rStar ≤ t := by
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hv_cont rStar hrS_pos)
      (v rStar - t) (sub_pos.2 hgt)
    have hmem : rStar + δ / 2 ∈ S := by
      refine ⟨by linarith, ?_⟩
      have hd : dist (rStar + δ / 2) rStar < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
      have hv_d := hδ (by change 0 < rStar + δ / 2; linarith) hd
      rw [Real.dist_eq] at hv_d; linarith [(abs_lt.1 hv_d).1]
    linarith [le_csSup hS_bdd hmem]
  have hS_eq : S = Ioo 0 rStar := by
    ext r; constructor
    · intro hr; refine ⟨hr.1, lt_of_le_of_ne (le_csSup hS_bdd hr) fun heq ↦ ?_⟩
      rw [heq] at hr; exact hr.2.not_ge hvrS_le
    · rintro ⟨hr0, hrr⟩
      obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne hrr
      exact ⟨hr0, hsS.2.trans_le (hv_anti hr0 hsS.1 hrs.le)⟩
  have hset_rS : {x ∈ S_Ω | t < f x} =ᵐ[volume] ball (0 : E) rStar := by
    have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : E) := compl_mem_ae_iff.2 (measure_singleton 0)
    have huv := ae_imp_of_ae_restrict hf_v measurableSet_ball
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hae0, huv] with x hx0 hxv hm
    · rw [Set.mem_sdiff, mem_sep_iff] at hm
      have hxB : x ∈ ball (0 : E) R_Ω := hS_ball.subset hm.1.1
      rw [hxv hxB] at hm
      have hmemS : ‖x‖ ∈ S := ⟨norm_pos_iff.2 hx0, hm.1.2⟩
      rw [hS_eq] at hmemS; exact hm.2 (mem_ball_zero_iff.2 hmemS.2)
    · rw [Set.mem_sdiff, mem_sep_iff] at hm
      have hxr : ‖x‖ < rStar := mem_ball_zero_iff.1 hm.1
      have hxB : x ∈ ball (0 : E) R_Ω := mem_ball_zero_iff.2 (hxr.trans_le hrS_le)
      have hmemS : ‖x‖ ∈ S := by rw [hS_eq]; exact ⟨norm_pos_iff.2 hx0, hxr⟩
      exact hm.2 ⟨hS_ball.symm.subset hxB, by rw [hxv hxB]; exact hmemS.2⟩
  have hvol_eq : rStar ^ n * ωₙ = μ_val := by
    rw [← measureReal_ball_eq_pow_mul hn1 (0 : E) hrS_pos.le, ← measureReal_congr hset_rS,
      hvol_eq_μ]
  have hrS_eq_ρ : rStar = (μ_val / ωₙ) ^ (n : ℝ)⁻¹ := by
    rw [← hvol_eq, mul_div_cancel_right₀ _ hω_pos.ne', ← Real.rpow_natCast rStar n,
      ← Real.rpow_mul hrS_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  rwa [← hrS_eq_ρ]

/-- Superlevel-ball and perimeter characterization for `u*` at every threshold `t ≥ 0`. -/
theorem superlevel_schwarzSymmetrization_ae_eq_ball {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) {t : ℝ} (ht : 0 ≤ t) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let ωₙ := volume.real (ball (0 : E) 1)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let ρ := (μu t / ωₙ) ^ (n : ℝ)⁻¹
    ({x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x} =ᵐ[volume] ball 0 ρ) ∧
      (perimeter volume ⊤
        {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal =
        (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  intro E Ωs uStar ωₙ μu ρ
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hnn : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
  have hμs_eq : distributionFun (volume.restrict (Ωs : Set E))
      (W1p.value (uStar : W1p volume Ωs 2)) t = μu t := by
    have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u ht
    rwa [huStar_eq] at h
  have hvol_eq_μ : volume.real {x ∈ (Ωs : Set E) |
      t < W1p.value (uStar : W1p volume Ωs 2) x} = μu t := by
    rw [← distributionFun_restrict_eq_of_nonneg hnn t, hμs_eq]
  rcases eq_or_lt_of_le (show 0 ≤ μu t from distributionFun_nonneg _ _ t) with hμ0 | hμ_pos
  · have hρ0 : ρ = 0 := by
      dsimp only [ρ]; rw [← hμ0, zero_div, Real.zero_rpow (inv_ne_zero hn_pos.ne')]
    have hfin : volume {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x} ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne
    have hae0 : {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x} =ᵐ[volume]
        (∅ : Set E) :=
      ae_eq_empty.2 ((ENNReal.toReal_eq_zero_iff _).1 (hvol_eq_μ.trans hμ0.symm)
        |>.resolve_right hfin)
    have hexp_pos : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
      exact div_pos (by linarith) hn_pos
    rw [hρ0, ball_zero]
    refine ⟨hae0, ?_⟩
    rw [perimeter_congr_ae (ae_restrict_of_ae hae0), perimeter_empty, ENNReal.toReal_zero,
      ← hμ0, Real.zero_rpow hexp_pos.ne', mul_zero]
  · have hΩ_pos : 0 < volume (Ω : Set E) := by
      have hle : μu t ≤ volume.real (Ω : Set E) := by
        dsimp only [μu]; rw [distributionFun_restrict_eq]
        exact measureReal_mono (sep_subset _ _) hΩ.measure_lt_top.ne
      have hv_pos : 0 < volume.real (Ω : Set E) := hμ_pos.trans_le hle
      exact pos_iff_ne_zero.2 fun hz ↦ hv_pos.ne' (by rw [measureReal_def, hz, ENNReal.toReal_zero])
    let R_Ω := symmetrizedRadius volume (Ω : Set E)
    have hRΩ_pos : 0 < R_Ω := symmetrizedRadius_pos volume hΩ_pos hΩ.measure_lt_top.ne
    have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
      rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
        hΩ.measure_lt_top.ne]
    obtain ⟨v, _, _, _, hv_cont, hv_anti, _, hv_zero, huStar_v, _, _, _⟩ :=
      radialProfile_continuous_and_gradient_ae hn0 hp1 hp_top hΩ u hRΩ_pos
    rw [huStar_eq] at huStar_v
    have hae_ball : {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x} =ᵐ[volume]
        ball 0 ρ :=
      superlevel_radial_sSup_ae_eq_ball hn ht hRΩ_pos hμ_pos hΩs_ball hv_cont hv_anti
        hv_zero huStar_v hvol_eq_μ
    refine ⟨hae_ball, ?_⟩
    rw [perimeter_congr_ae (ae_restrict_of_ae hae_ball)]
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos hμ_pos hω_pos) _
    rw [perimeter_ball hρ_pos, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le _), ← measureReal_def]
    dsimp only [ρ]
    rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) (n - 1),
      ← Real.rpow_mul (div_pos hμ_pos hω_pos).le, Nat.cast_sub hn1, Nat.cast_one,
      show (n : ℝ)⁻¹ * ((n : ℝ) - 1) = ((n : ℝ) - 1) / (n : ℝ) by ring,
      Real.div_rpow hμ_pos.le hω_pos.le]
    have hω_pow : ωₙ / ωₙ ^ (((n : ℝ) - 1) / (n : ℝ)) = ωₙ ^ (n : ℝ)⁻¹ := by
      conv_lhs => lhs; rw [← Real.rpow_one ωₙ]
      rw [← Real.rpow_sub hω_pos, show (1 : ℝ) - ((n : ℝ) - 1) / (n : ℝ) = (n : ℝ)⁻¹ by
        field_simp [hn_pos.ne']; ring]
    calc (n : ℝ) * ((μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) /
          ωₙ ^ (((n : ℝ) - 1) / (n : ℝ))) * ωₙ
        = (n : ℝ) * (ωₙ / ωₙ ^ (((n : ℝ) - 1) / (n : ℝ))) *
            (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) := by ring
      _ = (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) := by rw [hω_pow]

private lemma radialProfile_support_and_radius {n : ℕ} (hn1 : 1 ≤ n)
    {S_Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v g' μu : ℝ → ℝ} {R₀ R_Ω : ℝ}
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ R_Ω)
    (hS_fin : volume S_Ω ≠ ∞) (hS_ball : S_Ω = ball 0 R_Ω)
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0))
    (hv_nn : ∀ r, 0 ≤ v r) (hv_zero : ∀ r, R_Ω ≤ r → v r = 0)
    (hf_v : f =ᵐ[volume.restrict (ball 0 R_Ω)] fun x ↦ v ‖x‖)
    (hball_0 : {x ∈ S_Ω | 0 < f x} =ᵐ[volume] ball 0 R₀)
    (hball_t : ∀ t, 0 ≤ t → {x ∈ S_Ω | t < f x} =ᵐ[volume]
      ball 0 ((μu t / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹))
    (hμu_nn : ∀ t, 0 ≤ t → 0 ≤ μu t) :
    let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (∀ r, 0 < r → r < R₀ → 0 < v r) ∧
      (∀ r, R₀ ≤ r → v r = 0) ∧
      (∀ r, 0 < r → r < R₀ → HasDerivAt v (g' r) r → g' r < 0 →
        (μu (v r) / ωₙ) ^ (n : ℝ)⁻¹ = r) := by
  intro ωₙ
  let E := EuclideanSpace ℝ (Fin n)
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hae0 : ∀ᵐ x : E ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : E))
  have huv := ae_imp_of_ae_restrict hf_v measurableSet_ball
  have hv_pos_on : ∀ r, 0 < r → r < R₀ → 0 < v r := fun r hr0 hrR ↦ by
    by_contra hle
    have hvr0 : v r = 0 := le_antisymm (not_lt.1 hle) (hv_nn r)
    have hsub : {x ∈ S_Ω | 0 < f x} ≤ᵐ[volume] ball (0 : E) r := by
      filter_upwards [hae0, huv] with x hx0 hxv ⟨hxΩ, hpos⟩
      rw [hxv (hS_ball.subset hxΩ)] at hpos
      exact mem_ball_zero_iff.2 (lt_of_not_ge fun hge ↦
        hpos.not_ge ((hv_anti hr0 (norm_pos_iff.2 hx0) hge).trans_eq hvr0))
    have hmr_le : volume.real {x ∈ S_Ω | 0 < f x} ≤ volume.real (ball (0 : E) r) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono_ae hsub)
    have hvol_le : R₀ ^ n * ωₙ ≤ r ^ n * ωₙ :=
      (measureReal_ball_eq_pow_mul hn1 (0 : E) hR₀_pos.le).symm.trans_le
        ((measureReal_congr hball_0).symm.trans_le
          (hmr_le.trans_eq (measureReal_ball_eq_pow_mul hn1 (0 : E) hr0.le)))
    exact (pow_lt_pow_left₀ hrR hr0.le (by omega : n ≠ 0)).not_ge
      (le_of_mul_le_mul_right hvol_le hω_pos)
  have hv_zero_R0 : ∀ r, R₀ ≤ r → v r = 0 := fun r hr ↦ by
    have hgt_zero : ∀ s, R₀ < s → v s = 0 := fun s hs ↦ by
      rcases le_or_gt R_Ω s with hRΩs | hsRΩ
      · exact hv_zero s hRΩs
      · by_contra hne
        have hvs_pos : 0 < v s := lt_of_le_of_ne (hv_nn s) (Ne.symm hne)
        have hsub : ball (0 : E) s ≤ᵐ[volume] {x ∈ S_Ω | 0 < f x} := by
          filter_upwards [hae0, huv] with x hx0 hxv hxs
          have hxB : x ∈ ball (0 : E) R_Ω :=
            mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hxs).trans hsRΩ)
          refine ⟨hS_ball.symm.subset hxB, ?_⟩
          rw [hxv hxB]
          exact hvs_pos.trans_le
            (hv_anti (norm_pos_iff.2 hx0) (hR₀_pos.trans hs) (mem_ball_zero_iff.1 hxs).le)
        have hfin : volume {x ∈ S_Ω | 0 < f x} ≠ ∞ :=
          measure_ne_top_of_subset (sep_subset _ _) hS_fin
        have hmr_ge : volume.real (ball (0 : E) s) ≤ volume.real {x ∈ S_Ω | 0 < f x} :=
          ENNReal.toReal_mono hfin (measure_mono_ae hsub)
        have hvol_ge : s ^ n * ωₙ ≤ R₀ ^ n * ωₙ :=
          (measureReal_ball_eq_pow_mul hn1 (0 : E) (hR₀_pos.trans hs).le).symm.trans_le
            (hmr_ge.trans_eq ((measureReal_congr hball_0).trans
              (measureReal_ball_eq_pow_mul hn1 (0 : E) hR₀_pos.le)))
        exact (pow_lt_pow_left₀ hs hR₀_pos.le (by omega : n ≠ 0)).not_ge
          (le_of_mul_le_mul_right hvol_ge hω_pos)
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have hlim_r : Tendsto (fun k : ℕ ↦ R₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 R₀) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := R₀)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htend : Tendsto (fun k : ℕ ↦ v (R₀ + 1 / ((k : ℝ) + 1))) atTop (𝓝 (v R₀)) :=
        (hv_cont.continuousAt (isOpen_Ioi.mem_nhds hR₀_pos)).tendsto.comp hlim_r
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦
        (hgt_zero _ (lt_add_of_pos_right R₀ (by positivity))).symm)
    · exact hgt_zero r hlt
  refine ⟨hv_pos_on, hv_zero_R0, fun r hr0 hrR hdv hg_neg ↦ ?_⟩
  have hv_lt : ∀ y ∈ Ioo 0 r, v r < v y := fun y hy ↦ by
    refine lt_of_le_of_ne (hv_anti hy.1 hr0 hy.2.le) fun heq ↦ ?_
    have hslope : ∀ᶠ z in 𝓝[<] r, slope v r z = 0 := by
      filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
      have hvz : v z = v r := le_antisymm
        ((hv_anti hy.1 (hy.1.trans hz.1) hz.1.le).trans_eq heq.symm)
        (hv_anti (hy.1.trans hz.1) hr0 hz.2.le)
      rw [slope_def_field, hvz, sub_self, zero_div]
    have hg0 : g' r = 0 := tendsto_nhds_unique (hdv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE r))
      (tendsto_const_nhds.congr' (hslope.mono fun _ h ↦ h.symm))
    linarith
  have hset_vr : {x ∈ S_Ω | v r < f x} =ᵐ[volume] ball (0 : E) r := by
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hae0, huv] with x hx0 hxv hm
    · rw [Set.mem_sdiff, mem_sep_iff] at hm
      rw [hxv (hS_ball.subset hm.1.1)] at hm
      exact hm.2 (mem_ball_zero_iff.2 (lt_of_not_ge fun hge ↦
        hm.1.2.not_ge (hv_anti hr0 (norm_pos_iff.2 hx0) hge)))
    · rw [Set.mem_sdiff, mem_sep_iff] at hm
      have hm1 := mem_ball_zero_iff.1 hm.1
      have hxR : x ∈ ball (0 : E) R_Ω := mem_ball_zero_iff.2 (hm1.trans (hrR.trans_le hR₀_le))
      exact hm.2 ⟨hS_ball.symm.subset hxR, by
        rw [hxv hxR]; exact hv_lt ‖x‖ ⟨norm_pos_iff.2 hx0, hm1⟩⟩
  have hvol_eq : volume.real (ball (0 : E) ((μu (v r) / ωₙ) ^ (n : ℝ)⁻¹)) =
      volume.real (ball (0 : E) r) :=
    (measureReal_congr (hball_t (v r) (hv_nn r))).symm.trans (measureReal_congr hset_vr)
  have hnn_ρ : 0 ≤ (μu (v r) / ωₙ) ^ (n : ℝ)⁻¹ :=
    Real.rpow_nonneg (div_nonneg (hμu_nn (v r) (hv_nn r)) hω_pos.le) _
  rw [measureReal_ball_eq_pow_mul hn1 (0 : E) hnn_ρ,
    measureReal_ball_eq_pow_mul hn1 (0 : E) hr0.le] at hvol_eq
  have hpow_eq : ((μu (v r) / ωₙ) ^ (n : ℝ)⁻¹) ^ n = r ^ n :=
    mul_right_cancel₀ hω_pos.ne' hvol_eq
  calc (μu (v r) / ωₙ) ^ (n : ℝ)⁻¹
      = (((μu (v r) / ωₙ) ^ (n : ℝ)⁻¹) ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul hnn_ρ,
          mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    _ = (r ^ n) ^ (n : ℝ)⁻¹ := by rw [hpow_eq]
    _ = r := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le, mul_inv_cancel₀ hn_pos.ne',
          Real.rpow_one]

/-- Complete radial profile package for `u* ∈ W^{1,2}_0(Ω*)` (`n ≥ 2`, `m₀ > 0`). -/
theorem exists_radialProfile_schwarzSymmetrization_p2 {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0}) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    let R_Ω := symmetrizedRadius volume (Ω : Set E)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    0 < R₀ ∧ R₀ ≤ R_Ω ∧
      ∃ v g' : ℝ → ℝ, Measurable v ∧ Measurable g' ∧
        ContinuousOn v (Ioi 0) ∧ AntitoneOn v (Ioi 0) ∧
        (∀ r, 0 ≤ v r) ∧ (∀ r, 0 < r → r < R₀ → 0 < v r) ∧ (∀ r, R₀ ≤ r → v r = 0) ∧
        ⇑(W1p.value (uStar : W1p volume Ωs 2)) =ᵐ[volume.restrict (ball (0 : E) R_Ω)]
          (fun x ↦ v ‖x‖) ∧
        ⇑(W1p.gradient (uStar : W1p volume Ωs 2)) =ᵐ[volume.restrict (ball (0 : E) R_Ω)]
          (fun x ↦ (g' ‖x‖ / ‖x‖) • x) ∧
        (∀ r, 0 < r → r < R₀ → HasDerivAt v (g' r) r → g' r < 0 →
          (μu (v r) / ωₙ) ^ (n : ℝ)⁻¹ = r) ∧
        (∀ a : ℝ, 0 < a → a < R_Ω →
          IntegrableOn g' (Ioo a (R_Ω + 1)) volume ∧
          (∀ s ∈ Icc a R_Ω, ∀ t ∈ Icc a R_Ω, ∫ r in s..t, g' r = v t - v s) ∧
          ∀ᵐ r ∂volume.restrict (Ioo a R_Ω), HasDerivAt v (g' r) r ∧ g' r ≤ 0) := by
  intro E m₀ ωₙ R₀ R_Ω Ωs uStar μu
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hm₀_le : m₀ ≤ volume.real (Ω : Set E) :=
    measureReal_mono (sep_subset _ _) hΩ.measure_lt_top.ne
  have hΩ_pos : 0 < volume (Ω : Set E) :=
    pos_iff_ne_zero.2 fun hz ↦ (hsupp.trans_le hm₀_le).ne'
      (by rw [measureReal_def, hz, ENNReal.toReal_zero])
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos (div_pos hsupp hω_pos) _
  have hRΩ_pos : 0 < R_Ω := symmetrizedRadius_pos volume hΩ_pos hΩ.measure_lt_top.ne
  have hR₀_le : R₀ ≤ R_Ω := by
    dsimp only [R₀, R_Ω]
    rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (by omega)]
    exact Real.rpow_le_rpow (div_nonneg hsupp.le hω_pos.le)
      (div_le_div_of_nonneg_right hm₀_le hω_pos.le) (inv_nonneg.2 hn_pos.le)
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  obtain ⟨v, g', hv_m, hg'_m, hv_cont, hv_anti, hv_nn, hv_zero, huStar_v, hgrad_v, _, hg'_prop⟩ :=
    radialProfile_continuous_and_gradient_ae hn0 hp1 hp_top hΩ u hRΩ_pos
  rw [huStar_eq] at huStar_v hgrad_v
  have hball_t : ∀ t, 0 ≤ t → {x ∈ (Ωs : Set E) |
      t < W1p.value (uStar : W1p volume Ωs 2) x} =ᵐ[volume] ball 0 ((μu t / ωₙ) ^ (n : ℝ)⁻¹) :=
    fun t ht ↦ by
      obtain ⟨hb, _⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht
      rwa [huStar_eq] at hb
  have hball_0 : {x ∈ (Ωs : Set E) |
      0 < W1p.value (uStar : W1p volume Ωs 2) x} =ᵐ[volume] ball 0 R₀ := by
    have hb := hball_t 0 le_rfl
    rwa [show μu 0 = m₀ from distributionFun_zero_eq_support u] at hb
  obtain ⟨hv_pos_on, hv_zero_R0, hρ_vr⟩ := radialProfile_support_and_radius (g' := g') hn1
    hR₀_pos hR₀_le hΩs_bdd.measure_lt_top.ne hΩs_ball hv_cont hv_anti hv_nn hv_zero
    huStar_v hball_0 hball_t (fun t _ ↦ distributionFun_nonneg _ _ t)
  exact ⟨hR₀_pos, hR₀_le, v, g', hv_m, hg'_m, hv_cont, hv_anti, hv_nn, hv_pos_on, hv_zero_R0,
    huStar_v, hgrad_v, hρ_vr, hg'_prop⟩

private lemma tonelli_radial_posPartAbove {n : ℕ} (hn1 : 1 ≤ n)
    {v g' : ℝ → ℝ} {Rt R_Ω : ℝ}
    (hRt_pos : 0 < Rt) (hRt_le_RΩ : Rt ≤ R_Ω) (hg'_m : Measurable g')
    (hg'_prop : ∀ a : ℝ, 0 < a → a < R_Ω →
      IntegrableOn g' (Ioo a (R_Ω + 1)) volume ∧
      (∀ s ∈ Icc a R_Ω, ∀ t ∈ Icc a R_Ω, ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a R_Ω), HasDerivAt v (g' r) r ∧ g' r ≤ 0) :
    ∫⁻ r in Ioo 0 Rt, ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (v r - v Rt) ≤
      ENNReal.ofReal (Rt / (n : ℝ)) *
        ∫⁻ s in Ioo 0 Rt, ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal |g' s| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let φ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (-g' s) 0)
  have hφ_m : Measurable φ :=
    ((continuous_neg.measurable.comp hg'_m).max measurable_const).ennreal_ofReal
  have hftc_pt : ∀ r ∈ Ioo 0 Rt,
      ENNReal.ofReal (v r - v Rt) =
        ∫⁻ s in Ioo 0 Rt, (Ioi r).indicator φ s := fun r hr ↦ by
    have ha_pos : 0 < r / 2 := by linarith [hr.1]
    have ha_lt : r / 2 < R_Ω := (by linarith [hr.1] : r / 2 < r).trans (hr.2.trans_le hRt_le_RΩ)
    obtain ⟨hg'_int, hftc, hderiv_ae⟩ := hg'_prop (r / 2) ha_pos ha_lt
    have hg'_Ioo : IntegrableOn g' (Ioo r Rt) volume :=
      hg'_int.mono_set fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hRt_le_RΩ]⟩
    have hg'_max_int : IntegrableOn (fun s ↦ max (-g' s) 0) (Ioo r Rt) volume :=
      hg'_Ioo.norm.mono' (hg'_m.neg.max measurable_const).aestronglyMeasurable
        (.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le (neg_le_abs _) (abs_nonneg _))
    have hneg_ae : (fun s ↦ max (-g' s) 0) =ᵐ[volume.restrict (Ioo r Rt)] fun s ↦ -g' s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioo r Rt ⊆ Ioo (r / 2) R_Ω from fun s hs ↦
          ⟨by linarith [hs.1], hs.2.trans_le hRt_le_RΩ⟩) hderiv_ae] with s hs
      exact max_eq_left (neg_nonneg.2 hs.2)
    have hint_eq : ∫ s in Ioo r Rt, max (-g' s) 0 = v r - v Rt := by
      rw [integral_congr_ae hneg_ae, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hr.2.le, intervalIntegral.integral_neg,
        hftc r ⟨by linarith [hr.1], hr.2.le.trans hRt_le_RΩ⟩
          Rt ⟨by linarith [hr.1, hr.2], hRt_le_RΩ⟩, neg_sub]
    have hinter : Ioi r ∩ Ioo 0 Rt = Ioo r Rt := by
      ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans h1, h2⟩⟩
    rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hg'_max_int
      (.of_forall fun _ ↦ le_max_right _ _), ← hinter]
    exact (setLIntegral_indicator measurableSet_Ioi φ).symm
  have htonelli : ∫⁻ r in Ioo 0 Rt, ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (v r - v Rt) =
      ∫⁻ s in Ioo 0 Rt, ENNReal.ofReal (s ^ n / (n : ℝ)) * φ s := by
    have hcongr1 : ∫⁻ r in Ioo 0 Rt, ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (v r - v Rt) =
        ∫⁻ r in Ioo 0 Rt, ∫⁻ s in Ioo 0 Rt,
          {p : ℝ × ℝ | p.1 < p.2}.indicator
            (fun p ↦ ENNReal.ofReal (p.1 ^ (n - 1)) * φ p.2) (r, s) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [hftc_pt r hr, ← lintegral_const_mul _ (hφ_m.indicator measurableSet_Ioi)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      by_cases hrs : r < s
      · have hrI : s ∈ Ioi r := hrs
        have hm : (r, s) ∈ {p : ℝ × ℝ | p.1 < p.2} := hrs
        rw [indicator_of_mem hrI, indicator_of_mem hm]
      · have hrI : s ∉ Ioi r := hrs
        have hm : (r, s) ∉ {p : ℝ × ℝ | p.1 < p.2} := hrs
        rw [indicator_of_notMem hrI, indicator_of_notMem hm, mul_zero]
    have hm_ker : Measurable fun p : ℝ × ℝ ↦
        {p : ℝ × ℝ | p.1 < p.2}.indicator
          (fun p ↦ ENNReal.ofReal (p.1 ^ (n - 1)) * φ p.2) p :=
      ((measurable_fst.pow_const _).ennreal_ofReal.mul
        (hφ_m.comp measurable_snd)).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    rw [hcongr1, lintegral_lintegral_swap hm_ker.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hinner : ∫⁻ r in Ioo 0 Rt,
          {p : ℝ × ℝ | p.1 < p.2}.indicator
            (fun p ↦ ENNReal.ofReal (p.1 ^ (n - 1)) * φ p.2) (r, s) =
        (∫⁻ r in Ioo 0 s, ENNReal.ofReal (r ^ (n - 1))) * φ s := by
      have hinter : Ioo 0 s ∩ Ioo 0 Rt = Ioo 0 s :=
        inter_eq_left.2 (Ioo_subset_Ioo_right hs.2.le)
      rw [← lintegral_mul_const _ (measurable_id'.pow_const (n - 1)).ennreal_ofReal, ← hinter,
        ← setLIntegral_indicator (measurableSet_Ioo (a := 0) (b := s))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      by_cases hrs : r < s
      · have hm : (r, s) ∈ {p : ℝ × ℝ | p.1 < p.2} := hrs
        have hrI : r ∈ Ioo 0 s := ⟨hr.1, hrs⟩
        rw [indicator_of_mem hm, indicator_of_mem hrI]
      · have hm : (r, s) ∉ {p : ℝ × ℝ | p.1 < p.2} := hrs
        have hrI : r ∉ Ioo 0 s := fun h ↦ hrs h.2
        rw [indicator_of_notMem hm, indicator_of_notMem hrI]
    rw [hinner]; congr 1
    have hint_pow : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1)) (Ioo 0 s) volume :=
      ((continuous_pow (n - 1)).intervalIntegrable 0 s).1.mono_set Ioo_subset_Ioc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ pow_nonneg hr.1.le _),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.1.le]
    have hderiv_pow : ∀ r ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ ↦ x ^ n / (n : ℝ)) (r ^ (n - 1)) r := fun r _ ↦ by
      refine ((hasDerivAt_pow n r).div_const (n : ℝ)).congr_deriv ?_
      field_simp [hn_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pow
      ((continuous_pow (n - 1)).intervalIntegrable 0 s), zero_pow (by omega), zero_div, sub_zero]
  have hpt_le : ∀ s ∈ Ioo (0 : ℝ) Rt,
      ENNReal.ofReal (s ^ n / (n : ℝ)) * φ s ≤
        ENNReal.ofReal (Rt / (n : ℝ)) *
          (ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal |g' s|) := fun s hs ↦ by
    dsimp only [φ]
    rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hs.1.le _) hn_pos.le),
      ← ENNReal.ofReal_mul (pow_nonneg hs.1.le _),
      ← ENNReal.ofReal_mul (div_nonneg hRt_pos.le hn_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : s ^ n = s ^ (n - 1) * s := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have hm_le : max (-g' s) 0 ≤ |g' s| := max_le (neg_le_abs _) (abs_nonneg _)
    calc s ^ n / (n : ℝ) * max (-g' s) 0
        = (s / (n : ℝ)) * (s ^ (n - 1) * max (-g' s) 0) := by rw [hp]; ring
      _ ≤ (Rt / (n : ℝ)) * (s ^ (n - 1) * |g' s|) :=
          mul_le_mul (div_le_div_of_nonneg_right hs.2.le hn_pos.le)
            (mul_le_mul_of_nonneg_left hm_le (pow_nonneg hs.1.le _))
            (mul_nonneg (pow_nonneg hs.1.le _) (le_max_right _ _))
            (div_nonneg hRt_pos.le hn_pos.le)
  have hψ_m : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal |g' s| :=
    ((measurable_id'.pow_const (n - 1)).ennreal_ofReal).mul
      ((continuous_abs.measurable.comp hg'_m).ennreal_ofReal)
  rw [htonelli, ← lintegral_const_mul _ hψ_m]
  exact setLIntegral_mono' measurableSet_Ioo hpt_le

private lemma radialProfile_le_of_ball_ae {n : ℕ} (hn1 : 1 ≤ n)
    {S_Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → ℝ} {t₀ Rt R₀ R_Ω : ℝ}
    (ht₀ : 0 ≤ t₀) (hRt_pos : 0 < Rt) (hRt_le_RΩ : Rt ≤ R_Ω) (hR₀_le : R₀ ≤ R_Ω)
    (hS_fin : volume S_Ω ≠ ∞) (hS_ball : S_Ω = ball 0 R_Ω)
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0))
    (hv_zero_R0 : ∀ r, R₀ ≤ r → v r = 0)
    (hf_v : f =ᵐ[volume.restrict (ball 0 R_Ω)] fun x ↦ v ‖x‖)
    (hball_t0 : {x ∈ S_Ω | t₀ < f x} =ᵐ[volume] ball 0 Rt) :
    v Rt ≤ t₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ωₙ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  by_contra hgt; rw [not_le] at hgt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hv_cont Rt hRt_pos)
    (v Rt - t₀) (sub_pos.2 hgt)
  let r1 := min (Rt + δ / 2) R_Ω
  have hr1_gt : Rt < r1 := lt_min (by linarith)
    (lt_of_le_of_ne hRt_le_RΩ fun heq ↦ (ht₀.trans_lt hgt).ne'
      (hv_zero_R0 Rt (heq ▸ hR₀_le)))
  have hvr1_gt : t₀ < v r1 := by
    have hd : dist r1 Rt < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr1_gt)]
      linarith [min_le_left (Rt + δ / 2) R_Ω]
    have hv_d := hδ (hRt_pos.trans hr1_gt) hd
    rw [Real.dist_eq] at hv_d; linarith [(abs_lt.1 hv_d).1]
  have hsub : ball (0 : E) r1 ≤ᵐ[volume] {x ∈ S_Ω | t₀ < f x} := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict hf_v measurableSet_ball] with x hx0 hxv hxr1
    have hxB : x ∈ ball (0 : E) R_Ω :=
      mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hxr1).trans_le (min_le_right _ _))
    refine ⟨hS_ball.symm.subset hxB, ?_⟩
    rw [hxv hxB]
    exact hvr1_gt.trans_le
      (hv_anti (norm_pos_iff.2 hx0) (hRt_pos.trans hr1_gt) (mem_ball_zero_iff.1 hxr1).le)
  have hfin : volume {x ∈ S_Ω | t₀ < f x} ≠ ∞ :=
    measure_ne_top_of_subset (sep_subset _ _) hS_fin
  have hmr_ge : volume.real (ball (0 : E) r1) ≤ volume.real {x ∈ S_Ω | t₀ < f x} :=
    ENNReal.toReal_mono hfin (measure_mono_ae hsub)
  have hvol_ge : r1 ^ n * ωₙ ≤ Rt ^ n * ωₙ :=
    (measureReal_ball_eq_pow_mul hn1 (0 : E) (hRt_pos.trans hr1_gt).le).symm.trans_le
      (hmr_ge.trans_eq ((measureReal_congr hball_t0).trans
        (measureReal_ball_eq_pow_mul hn1 (0 : E) hRt_pos.le)))
  exact (pow_lt_pow_left₀ hr1_gt hRt_pos.le (by omega : n ≠ 0)).not_ge
    (le_of_mul_le_mul_right hvol_ge hω_pos)

private lemma setIntegral_norm_grad_ball_le {n : ℕ} (hn1 : 1 ≤ n)
    {Ωs : Opens (EuclideanSpace ℝ (Fin n))} (uStar : W1p0 volume Ωs 2)
    {Rt μ_val : ℝ} (hRt_pos : 0 < Rt) (hμ_pos : 0 < μ_val)
    (hvol_Rt : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) Rt) = μ_val)
    (hsub_Rt : ball (0 : EuclideanSpace ℝ (Fin n)) Rt ⊆ (Ωs : Set (EuclideanSpace ℝ (Fin n)))) :
    let E := EuclideanSpace ℝ (Fin n)
    ∫ x in ball (0 : E) Rt, ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ≤
      μ_val ^ (2 : ℝ)⁻¹ *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) := by
  intro E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : E) Rt)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hf1 : MemLp (fun _ : E ↦ (1 : ℝ)) 2 (volume.restrict (ball (0 : E) Rt)) := memLp_const 1
  have hf2 : MemLp (fun x : E ↦ ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖) 2
      (volume.restrict (ball (0 : E) Rt)) :=
    ((Lp.memLp (W1p.gradient (uStar : W1p volume Ωs 2))).norm).mono_measure
      (Measure.restrict_mono hsub_Rt le_rfl)
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hf1 hf2
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hcs
  have hgrad_mono : ∫ x in ball (0 : E) Rt, ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 ≤
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
    have h0 := (Lp.memLp (W1p.gradient (uStar : W1p volume Ωs 2))).integrable_norm_rpow
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h0
    exact setIntegral_mono_set h0 (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_Rt)
  have hLHS_nn : 0 ≤ ∫ x in ball (0 : E) Rt, ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
  have _ := hRt_pos
  rw [← Real.sqrt_sq hLHS_nn, ← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hμ_pos.le]
  exact Real.sqrt_le_sqrt
    ((hcs.trans_eq (by rw [hvol_Rt])).trans (mul_le_mul_of_nonneg_left hgrad_mono hμ_pos.le))

private lemma radial_posPartAbove_le_mul_grad_ball {n : ℕ} (hn1 : 1 ≤ n)
    {S_Ω : Set (EuclideanSpace ℝ (Fin n))} (hS_m : MeasurableSet S_Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v g' : ℝ → ℝ} {t₀ Rt R_Ω : ℝ}
    (hRt_pos : 0 < Rt) (hRt_le_RΩ : Rt ≤ R_Ω) (hvRt_le : v Rt ≤ t₀)
    (hS_ball : S_Ω = ball 0 R_Ω)
    (hv_m : Measurable v) (hg'_m : Measurable g') (hv_anti : AntitoneOn v (Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ max (f x - t₀) 0) S_Ω volume)
    (hG_int : IntegrableOn (fun x ↦ ‖G x‖) (ball 0 Rt) volume)
    (hf_v : f =ᵐ[volume.restrict (ball 0 R_Ω)] fun x ↦ v ‖x‖)
    (hG_v : G =ᵐ[volume.restrict (ball 0 R_Ω)] fun x ↦ (g' ‖x‖ / ‖x‖) • x)
    (hg'_prop : ∀ a : ℝ, 0 < a → a < R_Ω →
      IntegrableOn g' (Ioo a (R_Ω + 1)) volume ∧
      (∀ s ∈ Icc a R_Ω, ∀ t ∈ Icc a R_Ω, ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a R_Ω), HasDerivAt v (g' r) r ∧ g' r ≤ 0) :
    ∫ x in S_Ω, max (f x - t₀) 0 ≤ Rt / (n : ℝ) * ∫ x in ball 0 Rt, ‖G x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hLHS_lint : ENNReal.ofReal (∫ x in S_Ω, max (f x - t₀) 0) ≤
      (n : ℝ≥0∞) * volume (ball (0 : E) 1) *
        ∫⁻ r in Ioo 0 Rt, ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (v r - v Rt) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ le_max_right _ _)]
    have hae_v : ∀ᵐ x ∂volume.restrict S_Ω,
        ENNReal.ofReal (max (f x - t₀) 0) ≤
          (ball (0 : E) Rt).indicator (fun y ↦ ENNReal.ofReal (v ‖y‖ - v Rt)) x := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : E))),
        ae_restrict_of_ae (ae_imp_of_ae_restrict hf_v measurableSet_ball),
        ae_restrict_mem hS_m] with x hx0 hxv hxΩ
      rw [hxv (hS_ball.subset hxΩ)]
      by_cases hxRt : x ∈ ball (0 : E) Rt
      · rw [indicator_of_mem hxRt]
        exact ENNReal.ofReal_le_ofReal (max_le (sub_le_sub_left hvRt_le _)
          (sub_nonneg.2 (hv_anti (norm_pos_iff.2 hx0) hRt_pos (mem_ball_zero_iff.1 hxRt).le)))
      · rw [indicator_of_notMem hxRt]
        have hge : Rt ≤ ‖x‖ := not_lt.1 (mt mem_ball_zero_iff.2 hxRt)
        have hvle : v ‖x‖ ≤ t₀ := (hv_anti hRt_pos (norm_pos_iff.2 hx0) hge).trans hvRt_le
        rw [max_eq_right (sub_nonpos.2 hvle), ENNReal.ofReal_zero]
    have h1 : ∫⁻ x in S_Ω, ENNReal.ofReal (max (f x - t₀) 0) ≤
        ∫⁻ x in ball (0 : E) Rt, ENNReal.ofReal (v ‖x‖ - v Rt) :=
      (lintegral_mono_ae hae_v).trans ((setLIntegral_le_lintegral _ _).trans_eq
        (lintegral_indicator measurableSet_ball _))
    refine h1.trans_eq ?_
    have hm_sub : Measurable fun r : ℝ ↦ ENNReal.ofReal (v r - v Rt) :=
      (hv_m.sub measurable_const).ennreal_ofReal
    rw [setLIntegral_fun_norm_ball hn0 Rt hm_sub, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have hgrad_ball : ∫⁻ x in ball (0 : E) Rt, ENNReal.ofReal ‖G x‖ =
      (n : ℝ≥0∞) * volume (ball (0 : E) 1) *
        ∫⁻ s in Ioo 0 Rt, ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal |g' s| := by
    have hae_g : ∀ᵐ x ∂volume.restrict (ball (0 : E) Rt),
        ENNReal.ofReal ‖G x‖ = ENNReal.ofReal |g' ‖x‖| := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : E))),
        ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hRt_le_RΩ) hG_v] with x hx0 hxg
      rw [hxg, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx0)]
    have hm_abs : Measurable fun s : ℝ ↦ ENNReal.ofReal |g' s| :=
      (continuous_abs.measurable.comp hg'_m).ennreal_ofReal
    rw [lintegral_congr_ae hae_g, setLIntegral_fun_norm_ball hn0 Rt hm_abs,
      setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have hton := tonelli_radial_posPartAbove hn1 hRt_pos hRt_le_RΩ hg'_m hg'_prop
  have hbound_grad : ENNReal.ofReal (∫ x in S_Ω, max (f x - t₀) 0) ≤
      ENNReal.ofReal (Rt / (n : ℝ) * ∫ x in ball (0 : E) Rt, ‖G x‖) := by
    calc ENNReal.ofReal (∫ x in S_Ω, max (f x - t₀) 0)
        ≤ (n : ℝ≥0∞) * volume (ball (0 : E) 1) *
            (ENNReal.ofReal (Rt / (n : ℝ)) *
              ∫⁻ s in Ioo 0 Rt, ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal |g' s|) :=
          hLHS_lint.trans (by gcongr)
      _ = ENNReal.ofReal (Rt / (n : ℝ)) *
            ((n : ℝ≥0∞) * volume (ball (0 : E) 1) *
              ∫⁻ s in Ioo 0 Rt, ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal |g' s|) := by ring
      _ = ENNReal.ofReal (Rt / (n : ℝ)) * ∫⁻ x in ball (0 : E) Rt, ENNReal.ofReal ‖G x‖ := by
          rw [hgrad_ball]
      _ = ENNReal.ofReal (Rt / (n : ℝ) * ∫ x in ball (0 : E) Rt, ‖G x‖) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hG_int
            (.of_forall fun _ ↦ norm_nonneg _),
            ENNReal.ofReal_mul (div_nonneg hRt_pos.le hn_pos.le)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hRt_pos.le hn_pos.le)
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _))).1 hbound_grad

/-- **Radial upper-tail `L¹` bound** (`\label{lem:sr-global-l1}`): for `n ≥ 2`, bounded open
`Ω ⊆ ℝⁿ`, `u ∈ W^{1,2}_0(Ω)`, and `t₀ ≥ 0`,
`∫_{Ω*} max(u*(x) - t₀, 0) dx ≤ (ω_n^(-1/n) / n) * μ_u(t₀)^(1/n + 1/2) * √(∫_{Ω*} ‖∇u*‖²)`. -/
theorem setIntegral_posPartAbove_schwarzSymmetrization_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let ωₙ := volume.real (ball (0 : E) 1)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    ∫ x in (Ωs : Set E), max (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0 ≤
      ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * (μu t₀) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) := by
  intro E Ωs uStar ωₙ μu
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  clear_value uStar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 hΩs_bdd.measure_lt_top.ne
  let Rt := (μu t₀ / ωₙ) ^ (n : ℝ)⁻¹
  obtain ⟨hball_t0, _⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht₀
  rw [huStar_eq] at hball_t0
  have hball_Rt : {x ∈ (Ωs : Set E) |
      t₀ < W1p.value (uStar : W1p volume Ωs 2) x} =ᵐ[volume] ball 0 Rt := hball_t0
  rcases eq_or_lt_of_le (show 0 ≤ μu t₀ from distributionFun_nonneg _ _ t₀) with hμ0 | hμ_pos
  · have hRt0 : Rt = 0 := by
      dsimp only [Rt]; rw [← hμ0, zero_div, Real.zero_rpow (inv_ne_zero hn_pos.ne')]
    have hae_zero : ∀ᵐ x ∂volume.restrict (Ωs : Set E),
        max (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0 = 0 := by
      rw [hRt0, ball_zero] at hball_Rt
      have h0 : volume {x ∈ (Ωs : Set E) |
          t₀ < W1p.value (uStar : W1p volume Ωs 2) x} = 0 := ae_eq_empty.1 hball_Rt
      rw [ae_restrict_iff' Ωs.isOpen.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxΩ
      exact max_eq_right (sub_nonpos.2 (not_lt.1 fun hlt ↦ hx ⟨hxΩ, hlt⟩))
    exact (integral_eq_zero_of_ae hae_zero).trans_le
      (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hω_pos.le _) hn_pos.le)
        (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _))
  have hsupp_pos : 0 < volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0} := by
    rw [← distributionFun_zero_eq_support u]
    exact hμ_pos.trans_le (antitone_distributionFun _ _ ht₀)
  obtain ⟨_, hR₀_le, v, g', hv_m, hg'_m, hv_cont, hv_anti, _, _, hv_zero_R0,
    huStar_v, hgrad_v, _, hg'_prop⟩ :=
    exists_radialProfile_schwarzSymmetrization_p2 hn hΩ u hsupp_pos
  rw [huStar_eq] at huStar_v hgrad_v
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  have hRt_pos : 0 < Rt := Real.rpow_pos_of_pos (div_pos hμ_pos hω_pos) _
  have hRt_le_RΩ : Rt ≤ R_Ω := by
    have hμ_le : μu t₀ ≤ volume.real (Ω : Set E) := by
      dsimp only [μu]; rw [distributionFun_restrict_eq]
      exact measureReal_mono (sep_subset _ _) hΩ.measure_lt_top.ne
    dsimp only [Rt, R_Ω]
    rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (by omega)]
    exact Real.rpow_le_rpow (div_nonneg hμ_pos.le hω_pos.le)
      (div_le_div_of_nonneg_right hμ_le hω_pos.le) (inv_nonneg.2 hn_pos.le)
  have hvRt_le := radialProfile_le_of_ball_ae hn1 ht₀ hRt_pos hRt_le_RΩ hR₀_le
    hΩs_bdd.measure_lt_top.ne hΩs_ball hv_cont hv_anti hv_zero_R0 huStar_v hball_Rt
  have hint_uS : IntegrableOn
      (fun x : E ↦ max (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0) (Ωs : Set E) volume :=
    (((Lp.memLp (W1p.value (uStar : W1p volume Ωs 2))).integrable one_le_two).sub
      (integrable_const t₀)).sup (integrable_const 0)
  have hsub_Rt : ball (0 : E) Rt ⊆ (Ωs : Set E) :=
    fun _ hx ↦ hΩs_ball.symm.subset (ball_subset_ball hRt_le_RΩ hx)
  have hgrad_int_Rt : IntegrableOn
      (fun x : E ↦ ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖) (ball 0 Rt) volume := by
    have h0 : IntegrableOn
        (fun x : E ↦ ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖) (Ωs : Set E) volume :=
      ((Lp.memLp (W1p.gradient (uStar : W1p volume Ωs 2))).norm).integrable one_le_two
    exact h0.mono_set hsub_Rt
  have hreal_le := radial_posPartAbove_le_mul_grad_ball hn1 Ωs.isOpen.measurableSet hRt_pos
    hRt_le_RΩ hvRt_le hΩs_ball hv_m hg'_m hv_anti hint_uS hgrad_int_Rt huStar_v hgrad_v hg'_prop
  have hvol_Rt : volume.real (ball (0 : E) Rt) = μu t₀ := by
    rw [measureReal_ball_eq_pow_mul hn1 (0 : E) hRt_pos.le]; dsimp only [Rt]
    rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (div_pos hμ_pos hω_pos).le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω_pos.ne']
  have hgrad_l1_le := setIntegral_norm_grad_ball_le hn1 uStar hRt_pos hμ_pos hvol_Rt hsub_Rt
  have hrt_eq : Rt / (n : ℝ) * (μu t₀) ^ (2 : ℝ)⁻¹ =
      ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * (μu t₀) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) := by
    dsimp only [Rt]
    rw [Real.div_rpow hμ_pos.le hω_pos.le, div_eq_mul_inv (μu t₀ ^ _),
      ← Real.rpow_neg hω_pos.le, Real.rpow_add hμ_pos]
    ring
  calc ∫ x in (Ωs : Set E), max (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0
      ≤ Rt / (n : ℝ) *
          ((μu t₀) ^ (2 : ℝ)⁻¹ *
            Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)) :=
        hreal_le.trans (mul_le_mul_of_nonneg_left hgrad_l1_le (by positivity))
    _ = (Rt / (n : ℝ) * (μu t₀) ^ (2 : ℝ)⁻¹) *
          Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) := by
        ring
    _ = _ := by rw [hrt_eq]

private lemma integral_abs_indicator_sub_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s₁ s₂ : Set α} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    {f₁ f₂ : α → ℝ} (hf₁ : IntegrableOn f₁ s₁ μ) (hf₂ : IntegrableOn f₂ s₂ μ) :
    ∫ x, |s₁.indicator f₁ x - s₂.indicator f₂ x| ∂μ ≤
      (∫ x in s₁, |f₁ x| ∂μ) + ∫ x in s₂, |f₂ x| ∂μ := by
  have hi₁ : Integrable (s₁.indicator f₁) μ := (integrable_indicator_iff hs₁).2 hf₁
  have hi₂ : Integrable (s₂.indicator f₂) μ := (integrable_indicator_iff hs₂).2 hf₂
  have heq : ∀ {s : Set α} (_hs : MeasurableSet s) (f : α → ℝ),
      ∫ x in s, |f x| ∂μ = ∫ x, |s.indicator f x| ∂μ := fun {s} hs f ↦ by
    rw [← integral_indicator hs]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, abs_zero]
  exact (integral_mono (hi₁.sub hi₂).abs (hi₁.abs.add hi₂.abs) fun _ ↦ abs_sub _ _).trans_eq
    ((integral_add hi₁.abs hi₂.abs).trans (congrArg₂ (· + ·) (heq hs₁ f₁).symm (heq hs₂ f₂).symm))

private lemma schwarzL1Distance_le_indicator_sub_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    schwarzL1Distance hΩ u ≤
      ∫ x, |(Ω : Set E).indicator (W1p.value (u : W1p volume Ω 2)) x -
        (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs 2)) x| := by
  intro E Ωs
  refine (schwarzL1Distance_le_schwarzL1DistanceNonneg hΩ u).trans ?_
  have h0 := schwarzL1DistanceNonneg_le hΩ u 0
  rw [huStar_eq] at h0
  exact h0.trans_eq (integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [add_zero]))

private lemma setIntegral_abs_eq_schwarzSymmetrization {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    (∫ x in (Ω : Set E), |W1p.value (u : W1p volume Ω 2) x| =
        ∫ x in (Ωs : Set E), W1p.value (uStar : W1p volume Ωs 2) x) ∧
      (0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2)) := by
  intro E Ωs
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ⟨?_, ?_⟩
  · have h := W1p0.setIntegral_comp_abs_schwarzSymmetrization hΩ hp1 hp_top u
      (F := id) measurable_id
    rw [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
    exact h.symm
  · have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h

/-- **Unconditional `schwarzL1Distance` bound** (`\label{lem:sr-global-l1}`):
`d₁(u) ≤ (2 ω_n^(-1/n) / n) * m₀^(1/n + 1/2) * ‖∇u*‖₂`. -/
theorem schwarzL1Distance_le_mul {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    schwarzL1Distance hΩ u ≤
      2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) := by
  intro E m₀ ωₙ Ωs uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl; clear_value uStar
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 hΩs_bdd.measure_lt_top.ne
  have hle0 := schwarzL1Distance_le_indicator_sub_zero hΩ u uStar huStar_eq
  have htri := integral_abs_indicator_sub_le_add Ω.isOpen.measurableSet Ωs.isOpen.measurableSet
    ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable one_le_two)
    ((Lp.memLp (W1p.value (uStar : W1p volume Ωs 2))).integrable one_le_two)
  obtain ⟨heq_l1, hnn⟩ := setIntegral_abs_eq_schwarzSymmetrization hΩ u uStar huStar_eq
  have habs_uS : ∫ x in (Ωs : Set E), |W1p.value (uStar : W1p volume Ωs 2) x| =
      ∫ x in (Ωs : Set E), W1p.value (uStar : W1p volume Ωs 2) x :=
    integral_congr_ae (hnn.mono fun _ (hx : 0 ≤ _) ↦ abs_of_nonneg hx)
  have hmax0 : ∫ x in (Ωs : Set E), W1p.value (uStar : W1p volume Ωs 2) x =
      ∫ x in (Ωs : Set E), max (W1p.value (uStar : W1p volume Ωs 2) x - 0) 0 :=
    integral_congr_ae (hnn.mono fun _ (hx : 0 ≤ _) ↦ by dsimp only; rw [sub_zero, max_eq_left hx])
  have htail := setIntegral_posPartAbove_schwarzSymmetrization_le hn hΩ u le_rfl
  dsimp only at htail
  rw [huStar_eq, distributionFun_zero_eq_support u] at htail
  calc schwarzL1Distance hΩ u
      ≤ 2 * ∫ x in (Ωs : Set E), max (W1p.value (uStar : W1p volume Ωs 2) x - 0) 0 := by
          linarith [hle0, htri, heq_l1, habs_uS, hmax0]
    _ ≤ 2 * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htail zero_le_two
    _ = _ := by ring

/-- **Layer-cake symmetric-difference representation** (`\label{lem:sr-global-l1}`): for every
`c₀ ∈ ℝⁿ`, `∫ ||ũ(x)| - ũ*(x - c₀)| dx = ∫_0^∞ |U(t) ∆ B(c₀, ρ(t))| dt`. -/
theorem integral_abs_indicator_sub_schwarzSymmetrization_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (c₀ : EuclideanSpace ℝ (Fin n)) :
    let E := EuclideanSpace ℝ (Fin n)
    let ωₙ := volume.real (ball (0 : E) 1)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    IntegrableOn (fun t : ℝ ↦ volume.real
        ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))) (Ioi 0) volume ∧
      (∫ x : E, |(Ω : Set E).indicator (fun y ↦ |W1p.value (u : W1p volume Ω 2) y|) x -
          (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs 2)) (x - c₀)| =
        ∫ t in Ioi (0 : ℝ), volume.real
          ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
            ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))) := by
  intro E ωₙ μu Ωs uStar
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 hΩs_bdd.measure_lt_top.ne
  let f : E → ℝ := (Ω : Set E).indicator fun y ↦ |W1p.value (u : W1p volume Ω 2) y|
  let g0 : E → ℝ := (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs 2))
  let g : E → ℝ := fun x ↦ g0 (x - c₀)
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2
      ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable one_le_two).abs
  have hg0_int : Integrable g0 volume :=
    (integrable_indicator_iff Ωs.isOpen.measurableSet).2
      ((Lp.memLp (W1p.value (uStar : W1p volume Ωs 2))).integrable one_le_two)
  have hg_int : Integrable g volume := hg0_int.comp_sub_right c₀
  have hdiff_int : Integrable (fun x ↦ |f x - g x|) volume := (hf_int.sub hg_int).abs
  have hf_nn : ∀ x : E, 0 ≤ f x := fun x ↦ by
    by_cases hx : x ∈ (Ω : Set E)
    · simp [f, indicator_of_mem hx]
    · simp [f, indicator_of_notMem hx]
  have hnn_uS : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ (by norm_num) (by norm_num) u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
  have hg0_nn : ∀ᵐ x : E, 0 ≤ g0 x := by
    filter_upwards [(ae_restrict_iff' Ωs.isOpen.measurableSet).1 hnn_uS] with x (hx : _ → 0 ≤ _)
    by_cases hm : x ∈ (Ωs : Set E)
    · rw [show g0 x = W1p.value (uStar : W1p volume Ωs 2) x from indicator_of_mem hm _]
      exact hx hm
    · simp [g0, indicator_of_notMem hm]
  have hg_nn : ∀ᵐ x : E, 0 ≤ g x :=
    (measurePreserving_sub_right volume c₀).quasiMeasurePreserving.ae hg0_nn
  have hlay := Measure.lintegral_enorm_sub_eq_lintegral_measure_symmDiff_setOf_lt volume
    hf_int.aestronglyMeasurable.aemeasurable hg_int.aestronglyMeasurable.aemeasurable
  have hm_sd := Measure.measurable_measure_symmDiff_setOf_lt volume
    hf_int.aestronglyMeasurable.aemeasurable hg_int.aestronglyMeasurable.aemeasurable
  have hIio_zero : ∀ s < (0 : ℝ), volume ({a | s < f a} ∆ {a | s < g a}) = 0 := fun s hs ↦ by
    have hf_univ : {a : E | s < f a} = univ := eq_univ_of_forall fun a ↦ hs.trans_le (hf_nn a)
    have hg_univ : {a : E | s < g a} =ᵐ[volume] (univ : Set E) := by
      refine ae_eq_univ.2 ?_
      filter_upwards [hg_nn] with a ha
      exact hs.trans_le ha
    have hsd_empty : ({a : E | s < f a} ∆ {a : E | s < g a} : Set E) =ᵐ[volume] (∅ : Set E) := by
      rw [hf_univ]
      have h := ae_eq_set.1 hg_univ
      exact ae_eq_empty.2 (by rw [symmDiff_def, sdiff_univ, union_empty]; exact h.2)
    exact ae_eq_empty.1 hsd_empty
  have hsplit_s : ∫⁻ s : ℝ, volume ({a | s < f a} ∆ {a | s < g a}) =
      ∫⁻ s in Ioi (0 : ℝ), volume ({a | s < f a} ∆ {a | s < g a}) := by
    have hcompl0 : ∫⁻ s in (Ioi (0 : ℝ))ᶜ, volume ({a | s < f a} ∆ {a | s < g a}) = 0 := by
      rw [compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm]
      exact setLIntegral_eq_zero measurableSet_Iio hIio_zero
    rw [← lintegral_add_compl (fun s : ℝ ↦ volume ({a | s < f a} ∆ {a | s < g a}))
      measurableSet_Ioi, hcompl0, add_zero]
  have hset_Ioi : ∀ t > (0 : ℝ),
      volume ({a | t < f a} ∆ {a | t < g a}) =
        volume ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) := fun t ht ↦ by
    have hf_set : {a : E | t < f a} =
        {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} := by
      ext x; by_cases hx : x ∈ Ω <;> simp [f, hx, ht.not_gt]
    obtain ⟨hball_t, _⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht.le
    rw [huStar_eq] at hball_t
    have hg0_set : {y : E | t < g0 y} =
        {y ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) y} := by
      ext y; by_cases hy : y ∈ Ωs <;> simp [g0, hy, ht.not_gt]
    have hg_ae : {a : E | t < g a} =ᵐ[volume] ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹) := by
      have hpre1 : {a : E | t < g a} = (· - c₀) ⁻¹' {y : E | t < g0 y} := rfl
      have hpre2 : ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹) =
          (· - c₀) ⁻¹' ball (0 : E) ((μu t / ωₙ) ^ (n : ℝ)⁻¹) := by
        ext x; simp [mem_ball, dist_eq_norm]
      rw [hpre1, hg0_set, hpre2]
      exact (measurePreserving_sub_right volume c₀).quasiMeasurePreserving.preimage_ae_eq hball_t
    rw [hf_set]
    exact measure_congr (EventuallyEqSet.symmDiff .rfl hg_ae)
  have hlint_eq : ∫⁻ x : E, ‖f x - g x‖ₑ =
      ∫⁻ t in Ioi (0 : ℝ), volume
        ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) :=
    hlay.trans (hsplit_s.trans (setLIntegral_congr_fun measurableSet_Ioi hset_Ioi))
  have hfin_lint : (∫⁻ t in Ioi (0 : ℝ), volume
      ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
        ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))) ≠ ∞ := by
    rw [← hlint_eq]
    exact (hf_int.sub hg_int).hasFiniteIntegral.ne
  have hm_rhs_enn : AEMeasurable (fun t : ℝ ↦ volume
      ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
        ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))) (volume.restrict (Ioi 0)) :=
    (hm_sd.aemeasurable.restrict).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hset_Ioi))
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ volume.real
      ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
        ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))) (Ioi 0) volume :=
    integrable_toReal_of_lintegral_ne_top hm_rhs_enn hfin_lint
  refine ⟨hint_rhs, ?_⟩
  have hLHS_real : ∫ x : E, |f x - g x| = (∫⁻ x : E, ‖f x - g x‖ₑ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
      hdiff_int.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm
  have hRHS_real : ∫ t in Ioi (0 : ℝ), volume.real
        ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) =
      (∫⁻ t in Ioi (0 : ℝ), volume
        ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ measureReal_nonneg)
      hint_rhs.aestronglyMeasurable]
    congr 1
    refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 (ae_lt_top' hm_rhs_enn hfin_lint)]
      with t ht hmem
    exact ENNReal.ofReal_toReal (ht hmem).ne
  rw [hLHS_real, hRHS_real, hlint_eq]

end PaperLib.Analysis.Sobolev

end
