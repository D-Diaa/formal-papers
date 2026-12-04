/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Fractional Sobolev Embeddings in Whole Space and Bounded Domains

This module develops the whole-space fractional Sobolev critical exponent `fracSobolevConj`, the
geometric level-set lower bound for the Gagliardo tail kernel, the whole-space fractional Sobolev
inequality `W^{s,p}(E) ↪ L^{p_s^*}(E)` for `1 ≤ p`, `0 < s < 1`, and `s * p < n`, the bounded-set
subcritical `L^r` corollary on `W_0^{s,p}(K)` for `1 ≤ r ≤ p_s^*`, and positive non-vacuity and
negative sharpness witnesses.

## Main declarations

* `MeasureTheory.fracSobolevConj`: the fractional Sobolev critical conjugate `n * p / (n - s * p)`
  with unfolding, positivity, strict increase over `p`, and reciprocal identity API lemmas.
* `MeasureTheory.exists_pos_setLIntegral_compl_enorm_sub_rpow_ge`: geometric level-set lower bound
  for `∫⁻ y in Fᶜ, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + β)) ∂volume`.
* `MeasureTheory.exists_eLpNorm_fracSobolevConj_le_gagliardoEnergy`,
  `MeasureTheory.exists_eLpNorm_fracSobolevConj_le_gagliardoSeminorm`,
  `MeasureTheory.memLp_fracSobolevConj_of_memWsp`: whole-space fractional Sobolev inequality for
  `W^{s,p}(E)` (`1 ≤ p`, `0 < s < 1`, `s * p < Module.finrank ℝ E`).
* `MeasureTheory.exists_eLpNorm_le_gagliardoSeminorm_of_memWspZero`: bounded-set subcritical `L^r`
  embedding on `W_0^{s,p}(K)` for `1 ≤ r ≤ fracSobolevConj (Module.finrank ℝ E) s p`.
* `MeasureTheory.exists_ne_zero_memWsp_univ_and_eLpNorm_fracSobolevConj_le`: positive non-vacuity
  witness on a smooth compactly supported function in `W^{s,p}(E)`.
* `MeasureTheory.gagliardoEnergy_const_univ_eq_zero_and_not_memLp_fracSobolevConj`: negative
  sharpness witness showing that a nonzero constant has vanishing Gagliardo energy yet fails
  `L^{p_s^*}(E)`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Finset Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Fractional Sobolev critical conjugate `fracSobolevConj` -/

section FracSobolevConj

/-- The fractional Sobolev critical conjugate exponent `n * p / (n - s * p)`. -/
@[expose] def fracSobolevConj (n : ℕ) (s p : ℝ) : ℝ :=
  (n : ℝ) * p / ((n : ℝ) - s * p)

/-- Unfolding lemma for `MeasureTheory.fracSobolevConj`. -/
theorem fracSobolevConj_def (n : ℕ) (s p : ℝ) :
    fracSobolevConj n s p = (n : ℝ) * p / ((n : ℝ) - s * p) :=
  rfl

/-- Positivity of `MeasureTheory.fracSobolevConj` in the subcritical regime `0 < p` and
`s * p < n`. -/
theorem fracSobolevConj_pos {n : ℕ} {s p : ℝ} (hn : 0 < n) (hp : 0 < p) (hsp : s * p < n) :
    0 < fracSobolevConj n s p := by
  rw [fracSobolevConj_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_pos (mul_pos hn_pos hp) (sub_pos.mpr hsp)

/-- Strict comparison `p < MeasureTheory.fracSobolevConj n s p` when `0 < s`, `0 < p`, and
`s * p < n`. -/
theorem lt_fracSobolevConj {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (hsp : s * p < n) :
    p < fracSobolevConj n s p := by
  rw [fracSobolevConj_def]
  have hden : 0 < (n : ℝ) - s * p := sub_pos.mpr hsp
  have hmul : p * ((n : ℝ) - s * p) < (n : ℝ) * p := by
    have hsp_pos : 0 < s * p := mul_pos hs hp
    nlinarith
  exact (lt_div_iff₀ hden).mpr hmul

/-- Reciprocal relation `1 / p_s^* = 1 / p - s / n` for `n > 0`, `p ≠ 0`, and `s * p ≠ n`. -/
theorem one_div_fracSobolevConj {n : ℕ} {s p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0)
    (hsp : s * p ≠ n) :
    1 / fracSobolevConj n s p = 1 / p - s / n := by
  rw [fracSobolevConj_def]
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsub : (n : ℝ) - s * p ≠ 0 := sub_ne_zero.mpr hsp.symm
  field_simp [hn_real, hp, hsub]

end FracSobolevConj

/-! ### Geometric level-set lower bound (Lemma 6.1) -/

section GeometricLevelSetBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
/-- Radial scaling identity for the far-field Gagliardo kernel outside `ball x ρ` (`ρ > 0`):
`∫⁻ y in (ball x ρ)ᶜ, ‖x - y‖ₑ ^ (-(n + β)) ∂volume =
  ENNReal.ofReal (ρ ^ (-β)) * ∫⁻ z in (ball 0 1)ᶜ, ‖z‖ₑ ^ (-(n + β)) ∂volume`. -/
private theorem setLIntegral_compl_ball_enorm_sub_rpow {ρ β : ℝ} (hρ : 0 < ρ) (x : E) :
    ∫⁻ y in (ball x ρ)ᶜ, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + β)) ∂volume =
      ENNReal.ofReal (ρ ^ (-β)) *
        ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + β)) ∂volume := by
  set n : ℕ := Module.finrank ℝ E
  set e : ℝ := -((n : ℝ) + β)
  have htrans : ∫⁻ y in (ball x ρ)ᶜ, ‖x - y‖ₑ ^ e ∂volume =
      ∫⁻ w in (ball (0 : E) ρ)ᶜ, ‖w‖ₑ ^ e ∂volume := by
    have hpre : (fun w : E ↦ w + x) ⁻¹' (ball x ρ)ᶜ = (ball (0 : E) ρ)ᶜ := by
      ext w
      simp [mem_ball]
    have hpres := (measurePreserving_add_right (volume : Measure E) x).restrict_preimage_emb
      (MeasurableEquiv.addRight x).measurableEmbedding (ball x ρ)ᶜ
    rw [hpre] at hpres
    rw [← hpres.lintegral_comp_emb (MeasurableEquiv.addRight x).measurableEmbedding]
    refine lintegral_congr fun w ↦ ?_
    simp [sub_add_cancel_right]
  have hind : ∫⁻ w in (ball (0 : E) ρ)ᶜ, ‖w‖ₑ ^ e ∂volume =
      ∫⁻ w : E, (ball (0 : E) ρ)ᶜ.indicator (fun z : E ↦ ‖z‖ₑ ^ e) w ∂volume :=
    (lintegral_indicator measurableSet_ball.compl _).symm
  have hind1 : ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ e ∂volume =
      ∫⁻ z : E, (ball (0 : E) 1)ᶜ.indicator (fun w : E ↦ ‖w‖ₑ ^ e) z ∂volume :=
    (lintegral_indicator measurableSet_ball.compl _).symm
  rw [htrans, hind, hind1]
  have hdil := Measure.lintegral_comp_inv_smul (volume : Measure E)
    (fun z : E ↦ (ball (0 : E) 1)ᶜ.indicator (fun w : E ↦ ‖w‖ₑ ^ e) z) hρ.ne'
  have hfun : (fun w : E ↦ (ball (0 : E) 1)ᶜ.indicator (fun z : E ↦ ‖z‖ₑ ^ e) (ρ⁻¹ • w)) =
      fun w : E ↦ ENNReal.ofReal (ρ ^ (-e)) *
        (ball (0 : E) ρ)ᶜ.indicator (fun z : E ↦ ‖z‖ₑ ^ e) w := by
    ext w
    have hmem : ρ⁻¹ • w ∈ (ball (0 : E) 1)ᶜ ↔ w ∈ (ball (0 : E) ρ)ᶜ := by
      simp only [mem_compl_iff, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hρ)]
      rw [inv_mul_lt_one₀ hρ]
    by_cases hw : w ∈ (ball (0 : E) ρ)ᶜ
    · have hw' : ρ⁻¹ • w ∈ (ball (0 : E) 1)ᶜ := hmem.mpr hw
      rw [Set.indicator_of_mem hw', Set.indicator_of_mem hw]
      have hw0 : w ≠ 0 := by
        intro h0
        apply hw
        rw [h0, mem_ball, dist_self]
        exact hρ
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have henorm : ‖ρ⁻¹ • w‖ₑ = ENNReal.ofReal (ρ⁻¹ * ‖w‖) := by
        rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      rw [henorm, ENNReal.ofReal_rpow_of_pos (mul_pos (inv_pos.mpr hρ) hnw),
        Real.mul_rpow (inv_pos.mpr hρ).le hnw.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.mpr hρ).le _),
        Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_pos hnw]
    · have hw' : ρ⁻¹ • w ∉ (ball (0 : E) 1)ᶜ := by rwa [hmem]
      rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw, mul_zero]
  rw [hfun, lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_ball.compl)]
    at hdil
  have hhdil : ENNReal.ofReal (ρ ^ (-e)) *
      ∫⁻ w : E, (ball (0 : E) ρ)ᶜ.indicator (fun z : E ↦ ‖z‖ₑ ^ e) w ∂volume =
      ENNReal.ofReal (ρ ^ (n : ℝ)) *
        ∫⁻ z : E, (ball (0 : E) 1)ᶜ.indicator (fun w : E ↦ ‖w‖ₑ ^ e) z ∂volume := by
    simpa only [n, abs_of_pos (pow_pos hρ _), Real.rpow_natCast] using hdil
  have hmul := congrArg (ENNReal.ofReal (ρ ^ (-((n : ℝ) + β))) * ·) hhdil
  have hmul_eq : ENNReal.ofReal (ρ ^ (-((n : ℝ) + β))) * (ENNReal.ofReal (ρ ^ (-e)) *
      ∫⁻ w : E, (ball (0 : E) ρ)ᶜ.indicator (fun z : E ↦ ‖z‖ₑ ^ e) w ∂volume) =
      ∫⁻ w : E, (ball (0 : E) ρ)ᶜ.indicator (fun z : E ↦ ‖z‖ₑ ^ e) w ∂volume := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hρ]
    have hexp : -((n : ℝ) + β) + -e = 0 := by simp [e]
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hrhs_eq : ENNReal.ofReal (ρ ^ (-((n : ℝ) + β))) * (ENNReal.ofReal (ρ ^ (n : ℝ)) *
      ∫⁻ z : E, (ball (0 : E) 1)ᶜ.indicator (fun w : E ↦ ‖w‖ₑ ^ e) z ∂volume) =
      ENNReal.ofReal (ρ ^ (-β)) *
        ∫⁻ z : E, (ball (0 : E) 1)ᶜ.indicator (fun w : E ↦ ‖w‖ₑ ^ e) z ∂volume := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hρ]
    have hexp : -((n : ℝ) + β) + (n : ℝ) = -β := by ring
    rw [hexp]
  rw [hmul_eq, hrhs_eq] at hmul
  exact hmul

/-- Positivity and finiteness of `∫⁻ z in (ball 0 1)ᶜ, ‖z‖ₑ ^ (-(n + β)) ∂volume` for `β > 0`. -/
private theorem pos_and_lt_top_setLIntegral_compl_unitBall_enorm_rpow {β : ℝ} (hβ : 0 < β) :
    0 < ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + β)) ∂volume ∧
      ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + β)) ∂volume < ⊤ := by
  set n : ℕ := Module.finrank ℝ E
  set e : ℝ := -((n : ℝ) + β)
  have he_neg : e < 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
    linarith
  have hsub : ball (0 : E) 2 \ closedBall (0 : E) 1 ⊆ (ball (0 : E) 1)ᶜ := by
    intro z hz
    simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le,
      mem_compl_iff] at hz ⊢
    linarith [hz.2]
  have hpos_meas : 0 < (volume : Measure E) (ball (0 : E) 2 \ closedBall (0 : E) 1) := by
    have h12 : closedBall (0 : E) 1 ⊆ ball (0 : E) 2 := closedBall_subset_ball (by norm_num)
    rw [measure_sdiff h12 isClosed_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne]
    rw [Measure.addHaar_ball_of_pos volume (0 : E) (by norm_num : (0 : ℝ) < 2),
      Measure.addHaar_closedBall volume (0 : E) zero_le_one, one_pow, ENNReal.ofReal_one, one_mul]
    have h2n : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
    have hlt : (volume : Measure E) (ball (0 : E) 1) <
        ENNReal.ofReal ((2 : ℝ) ^ n) * (volume : Measure E) (ball (0 : E) 1) := by
      conv_lhs => rw [← one_mul ((volume : Measure E) (ball (0 : E) 1))]
      refine ENNReal.mul_lt_mul_left (measure_ball_pos (volume : Measure E) 0 one_pos).ne'
        (measure_ball_lt_top (μ := (volume : Measure E))).ne ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2n
    exact tsub_pos_of_lt hlt
  have hpos_int : 0 < ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ e ∂volume := by
    have hc : 0 < ENNReal.ofReal ((2 : ℝ) ^ e) := ENNReal.ofReal_pos.mpr (by positivity)
    have hconst : ENNReal.ofReal ((2 : ℝ) ^ e) *
        (volume : Measure E) (ball (0 : E) 2 \ closedBall (0 : E) 1) ≤
        ∫⁻ z in ball (0 : E) 2 \ closedBall (0 : E) 1, ‖z‖ₑ ^ e ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun z hz ↦ ?_)
      have hz2 : ‖z‖ < 2 := by
        simpa [mem_ball, dist_zero_right] using hz.1
      have hz1 : 1 < ‖z‖ := by
        simpa [mem_closedBall, dist_zero_right] using hz.2
      have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz1
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hz0 hz2.le he_neg.le)
    exact (ENNReal.mul_pos hc.ne' hpos_meas.ne').trans_le
      (hconst.trans (lintegral_mono_set hsub))
  have hlt_top : ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ e ∂volume < ⊤ := by
    have hcomp : (ball (0 : E) 1)ᶜ =ᵐ[volume] (closedBall (0 : E) 1)ᶜ :=
      (Measure.addHaar_closedBall_ae_eq_ball (volume : Measure E) 0 1).symm.compl
    rw [Measure.restrict_congr_set hcomp]
    have hint : IntegrableOn (fun z : E ↦ ‖z‖ ^ e) (closedBall (0 : E) 1)ᶜ (volume : Measure E) :=
      (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) zero_lt_one).mpr
        (by simp [e, n, hβ])
    have hfin : ∫⁻ z in (closedBall (0 : E) 1)ᶜ, ENNReal.ofReal (‖z‖ ^ e) ∂volume < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
      exact ENNReal.ofReal_lt_top
    refine (lintegral_congr_ae ?_).trans_lt hfin
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
    have hz0 : 0 < ‖z‖ := by
      have : 1 < ‖z‖ := by simpa [mem_closedBall_zero_iff] using hz
      linarith
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0]
  exact ⟨hpos_int, hlt_top⟩

/-- **Geometric level-set lower bound for the far-field Gagliardo kernel.**
For any measurable set `F : Set E` with `0 < volume F` and `volume F < ⊤`, any `x : E`, and any
`β > 0`,
`ENNReal.ofReal c * (volume F) ^ (-β / (Module.finrank ℝ E : ℝ)) ≤
  ∫⁻ y in Fᶜ, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + β)) ∂volume`
for a positive constant `c` depending only on `E` and `β`. -/
theorem exists_pos_setLIntegral_compl_enorm_sub_rpow_ge {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Set E), MeasurableSet F →
      0 < (volume : Measure E) F → (volume : Measure E) F < ⊤ → ∀ x : E,
        ENNReal.ofReal c * (volume : Measure E) F ^ (-β / (Module.finrank ℝ E : ℝ)) ≤
          ∫⁻ y in Fᶜ, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + β)) ∂volume := by
  set n : ℕ := Module.finrank ℝ E
  set e : ℝ := -((n : ℝ) + β)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have he_neg : e < 0 := by linarith
  set I₀ : ℝ≥0∞ := ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ e ∂volume
  obtain ⟨hI₀_pos, hI₀_top⟩ := pos_and_lt_top_setLIntegral_compl_unitBall_enorm_rpow (E := E) hβ
  set ω : ℝ≥0∞ := (volume : Measure E) (ball (0 : E) 1)
  have hω_pos : 0 < ω := measure_ball_pos (volume : Measure E) 0 one_pos
  have hω_top : ω < ⊤ := measure_ball_lt_top
  set C₀ : ℝ≥0∞ := I₀ * ω ^ (β / (n : ℝ))
  have hC₀_pos : 0 < C₀ :=
    ENNReal.mul_pos hI₀_pos.ne' (ENNReal.rpow_pos hω_pos hω_top.ne).ne'
  have hC₀_top : C₀ < ⊤ :=
    ENNReal.mul_lt_top hI₀_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hω_top.ne)
  refine ⟨C₀.toReal, ENNReal.toReal_pos hC₀_pos.ne' hC₀_top.ne, fun F hF hF_pos hF_top x ↦ ?_⟩
  obtain ⟨ρ, hρ_nonneg, hρ_eq0⟩ :=
    (volume : Measure E).exists_nonneg_addHaar_ball_eq hF_top.ne
  have hρ_eq : (volume : Measure E) (ball x ρ) = (volume : Measure E) F := by
    rwa [Measure.addHaar_ball_center]
  have hρ_pos : 0 < ρ := by
    rcases hρ_nonneg.eq_or_lt with h0 | h0
    · rw [← h0, ball_zero, measure_empty] at hρ_eq
      exact False.elim (hF_pos.ne' hρ_eq.symm)
    · exact h0
  have hcompl_eq : (volume : Measure E) (Fᶜ ∩ ball x ρ) = (volume : Measure E) (F \ ball x ρ) := by
    have hB : (volume : Measure E) (F ∩ ball x ρ) + (volume : Measure E) (Fᶜ ∩ ball x ρ) =
        (volume : Measure E) (ball x ρ) := by
      have hinter1 : F ∩ ball x ρ = ball x ρ ∩ F := Set.inter_comm _ _
      have hinter2 : Fᶜ ∩ ball x ρ = ball x ρ \ F := by
        ext y; simp [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff, and_comm]
      rw [hinter1, hinter2]
      exact measure_inter_add_sdiff (ball x ρ) hF
    have hF_split : (volume : Measure E) (F ∩ ball x ρ) + (volume : Measure E) (F \ ball x ρ) =
        (volume : Measure E) F :=
      measure_inter_add_sdiff F measurableSet_ball
    have hfin : (volume : Measure E) (F ∩ ball x ρ) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hF_top).ne
    rw [← hρ_eq, ← hB] at hF_split
    exact (WithTop.add_left_cancel hfin hF_split).symm
  have hsplit_Fc : Fᶜ = (Fᶜ ∩ ball x ρ) ∪ (Fᶜ \ ball x ρ) := by
    ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto
  have hdisj_Fc : Disjoint (Fᶜ ∩ ball x ρ) (Fᶜ \ ball x ρ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hsplit_Bc : (ball x ρ)ᶜ = (F \ ball x ρ) ∪ (Fᶜ \ ball x ρ) := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]; tauto
  have hdisj_Bc : Disjoint (F \ ball x ρ) (Fᶜ \ ball x ρ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have h1 : ENNReal.ofReal (ρ ^ e) * (volume : Measure E) (Fᶜ ∩ ball x ρ) ≤
      ∫⁻ y in Fᶜ ∩ ball x ρ, ‖x - y‖ₑ ^ e ∂volume := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_)
    have hy_le : ‖x - y‖ ≤ ρ := by
      have : dist y x < ρ := by simpa [mem_ball] using hy.2
      simpa [dist_eq_norm_sub'] using this.le
    rcases eq_or_ne (x - y) 0 with h0 | h0
    · rw [h0, eNorm_zero, ENNReal.zero_rpow_of_neg he_neg]
      exact le_top
    · have hy0 : 0 < ‖x - y‖ := norm_pos_iff.mpr h0
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy0]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hy0 hy_le he_neg.le)
  have h2 : ∫⁻ y in F \ ball x ρ, ‖x - y‖ₑ ^ e ∂volume ≤
      ENNReal.ofReal (ρ ^ e) * (volume : Measure E) (F \ ball x ρ) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_)
    have hy_ge : ρ ≤ ‖x - y‖ := by
      have : ¬ dist y x < ρ := by simpa [mem_ball] using hy.2
      rw [dist_eq_norm_sub'] at this
      exact le_of_not_gt this
    have hy0 : 0 < ‖x - y‖ := hρ_pos.trans_le hy_ge
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hρ_pos hy_ge he_neg.le)
  have hcomb : ∫⁻ y in (ball x ρ)ᶜ, ‖x - y‖ₑ ^ e ∂volume ≤
      ∫⁻ y in Fᶜ, ‖x - y‖ₑ ^ e ∂volume := by
    rw [hsplit_Fc, lintegral_union (hF.compl.diff measurableSet_ball) hdisj_Fc]
    rw [hsplit_Bc, lintegral_union (hF.compl.diff measurableSet_ball) hdisj_Bc]
    refine add_le_add ?_ le_rfl
    calc ∫⁻ y in F \ ball x ρ, ‖x - y‖ₑ ^ e ∂volume
        ≤ ENNReal.ofReal (ρ ^ e) * (volume : Measure E) (F \ ball x ρ) := h2
      _ = ENNReal.ofReal (ρ ^ e) * (volume : Measure E) (Fᶜ ∩ ball x ρ) := by rw [hcompl_eq]
      _ ≤ ∫⁻ y in Fᶜ ∩ ball x ρ, ‖x - y‖ₑ ^ e ∂volume := h1
  have hscale := setLIntegral_compl_ball_enorm_sub_rpow (β := β) hρ_pos x
  have hρ_vol : (volume : Measure E) F = ENNReal.ofReal (ρ ^ n) * ω := by
    rw [← hρ_eq, Measure.addHaar_ball_of_pos volume x hρ_pos]
  have hrhs_eq : ENNReal.ofReal (ρ ^ (-β)) * I₀ =
      C₀ * (volume : Measure E) F ^ (-β / (n : ℝ)) := by
    rw [hρ_vol, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hω_top.ne]
    have hpow1 : ENNReal.ofReal (ρ ^ n) ^ (-β / (n : ℝ)) = ENNReal.ofReal (ρ ^ (-β)) := by
      rw [← Real.rpow_natCast ρ n, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ_pos _),
        ← Real.rpow_mul hρ_pos.le]
      have hexp : (n : ℝ) * (-β / (n : ℝ)) = -β := by field_simp [hn_pos.ne']
      rw [hexp]
    have hpow2 : ω ^ (-β / (n : ℝ)) * ω ^ (β / (n : ℝ)) = 1 := by
      rw [← ENNReal.rpow_add _ _ hω_pos.ne' hω_top.ne]
      have : -β / (n : ℝ) + β / (n : ℝ) = 0 := by ring
      rw [this, ENNReal.rpow_zero]
    rw [hpow1]
    calc ENNReal.ofReal (ρ ^ (-β)) * I₀
        = ENNReal.ofReal (ρ ^ (-β)) * I₀ * 1 := (mul_one _).symm
      _ = ENNReal.ofReal (ρ ^ (-β)) * I₀ * (ω ^ (β / (n : ℝ)) * ω ^ (-β / (n : ℝ))) := by
          rw [mul_comm (ω ^ (β / (n : ℝ))), hpow2]
      _ = (I₀ * ω ^ (β / (n : ℝ))) * (ENNReal.ofReal (ρ ^ (-β)) * ω ^ (-β / (n : ℝ))) := by ring
      _ = C₀ * (ENNReal.ofReal (ρ ^ (-β)) * ω ^ (-β / (n : ℝ))) := rfl
  rw [ENNReal.ofReal_toReal hC₀_top.ne, ← hrhs_eq, ← hscale]
  exact hcomb

end GeometricLevelSetBound

/-! ### Whole-space critical fractional Sobolev embedding -/

section WholeSpaceCriticalEmbedding

private theorem tsum_rpow_le_tsum_of_alpha_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x : ℤ → ℝ} (hx_nn : ∀ k : ℤ, 0 ≤ x k) (hx_sum : Summable x)
    (hx_alpha : Summable (fun k : ℤ ↦ x k ^ α)) :
    (∑' k : ℤ, x k) ^ α ≤ ∑' k : ℤ, x k ^ α := by
  set S : ℝ := ∑' k : ℤ, x k ^ α
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ Real.rpow_nonneg (hx_nn k) _
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hzero : ∀ k : ℤ, x k = 0 := fun k ↦ by
      have hk_le : x k ^ α ≤ S := hx_alpha.le_tsum k fun j _ ↦ Real.rpow_nonneg (hx_nn j) _
      have hk_eq : x k ^ α = 0 :=
        le_antisymm (hk_le.trans_eq hS0.symm) (Real.rpow_nonneg (hx_nn k) _)
      by_contra hne
      have hk_pos : 0 < x k := lt_of_le_of_ne (hx_nn k) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hk_pos α).ne' hk_eq
    simp [hzero, Real.zero_rpow hα0.ne', ← hS0]
  · have hinv_ge : 1 ≤ 1 / α := one_le_one_div hα0 hα1
    have hpt : ∀ k : ℤ, x k / S ^ (1 / α) ≤ x k ^ α / S := fun k ↦ by
      have hk_le : x k ^ α / S ≤ 1 :=
        (div_le_one hS_pos).mpr (hx_alpha.le_tsum k fun j _ ↦ Real.rpow_nonneg (hx_nn j) _)
      have hk_nn : 0 ≤ x k ^ α / S := div_nonneg (Real.rpow_nonneg (hx_nn k) _) hS_pos.le
      have hpow := Real.rpow_le_rpow_of_exponent_ge' hk_nn hk_le zero_le_one hinv_ge
      rw [Real.rpow_one, Real.div_rpow (Real.rpow_nonneg (hx_nn k) _) hS_pos.le,
        ← Real.rpow_mul (hx_nn k), mul_one_div_cancel hα0.ne', Real.rpow_one] at hpow
      exact hpow
    have hsum_div : ∑' k : ℤ, x k / S ^ (1 / α) ≤ 1 := by
      calc ∑' k : ℤ, x k / S ^ (1 / α)
          ≤ ∑' k : ℤ, x k ^ α / S :=
            (hx_sum.div_const _).tsum_le_tsum hpt (hx_alpha.div_const _)
        _ = (∑' k : ℤ, x k ^ α) / S := tsum_div_const
        _ = 1 := div_self hS_pos.ne'
    have hSp_pos : 0 < S ^ (1 / α) := Real.rpow_pos_of_pos hS_pos _
    have hsum_le : ∑' k : ℤ, x k ≤ S ^ (1 / α) := by
      rw [tsum_div_const] at hsum_div
      exact (div_le_one hSp_pos).mp hsum_div
    have hpow := Real.rpow_le_rpow (tsum_nonneg hx_nn) hsum_le hα0.le
    rwa [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hpow

private theorem summable_two_rpow_mul_of_bdd_of_ev_zero {r B : ℝ} (hr : 0 < r)
    {f : ℤ → ℝ} (hf_nn : ∀ k : ℤ, 0 ≤ f k) (hf_bdd : ∀ k : ℤ, f k ≤ B)
    {K₀ : ℤ} (hf_zero : ∀ k : ℤ, K₀ ≤ k → f k = 0) :
    Summable (fun k : ℤ ↦ (2 : ℝ) ^ (r * (k : ℝ)) * f k) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range (Int.toNat K₀)) fun m hm ↦ ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hKm : K₀ ≤ (m : ℤ) := (Int.self_le_toNat K₀).trans (Int.ofNat_le.mpr hm)
    simp [hf_zero (m : ℤ) hKm]
  · set q : ℝ := (2 : ℝ) ^ (-r)
    have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr)
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (hf_nn _)) (fun m ↦ ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_right B)
    have hpow_eq : (2 : ℝ) ^ (r * ((-(m : ℤ) : ℤ) : ℝ)) = q ^ m := by
      simp only [Int.cast_neg, Int.cast_natCast, mul_neg, ← neg_mul, Real.rpow_mul zero_le_two,
        Real.rpow_natCast, q]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left (hf_bdd _) (pow_nonneg hq0 m)

private def dyadicSuperlevel {E : Type*} (u : E → ℝ) (k : ℤ) : Set E :=
  {x : E | (2 : ℝ) ^ k < u x}

private def dyadicSlice {E : Type*} (u : E → ℝ) (k : ℤ) : Set E :=
  dyadicSuperlevel u k \ dyadicSuperlevel u (k + 1)

private theorem measurableSet_dyadicSuperlevel {E : Type*} [MeasurableSpace E] {u : E → ℝ}
    (hu : Measurable u) (k : ℤ) :
    MeasurableSet (dyadicSuperlevel u k) :=
  measurableSet_lt measurable_const hu

private theorem measurableSet_dyadicSlice {E : Type*} [MeasurableSpace E] {u : E → ℝ}
    (hu : Measurable u) (k : ℤ) :
    MeasurableSet (dyadicSlice u k) :=
  (measurableSet_dyadicSuperlevel hu k).diff (measurableSet_dyadicSuperlevel hu (k + 1))

private theorem dyadicSuperlevel_anti {E : Type*} {u : E → ℝ} {j k : ℤ} (hjk : j ≤ k) :
    dyadicSuperlevel u k ⊆ dyadicSuperlevel u j := fun _ (hx : (2 : ℝ) ^ k < u _) ↦
  lt_of_le_of_lt (zpow_le_zpow_right₀ one_le_two hjk) hx

private theorem dyadicSlice_pairwise_disjoint {E : Type*} (u : E → ℝ) :
    Pairwise (fun j k : ℤ ↦ Disjoint (dyadicSlice u j) (dyadicSlice u k)) := by
  intro j k hne
  wlog hjk : j < k generalizing j k
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hjk) hne.symm)).symm
  refine Set.disjoint_left.mpr fun x hxj hxk ↦ ?_
  have hle : u x ≤ (2 : ℝ) ^ (j + 1) := not_lt.mp hxj.2
  have hgt : (2 : ℝ) ^ k < u x := hxk.1
  have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hjk
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem dyadicSlice_eLpNorm_rpow_le_tsum {p s : ℝ} (hp : 0 < p) (hs0 : 0 < s)
    (hsp : s * p < Module.finrank ℝ E) {u : E → ℝ} (hu : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    {M : ℝ} (hu_bdd : ∀ x, u x ≤ M) (hsupp : (volume : Measure E) {x : E | u x ≠ 0} < ⊤) :
    let n : ℕ := Module.finrank ℝ E
    let pstar : ℝ := fracSobolevConj n s p
    let α : ℝ := ((n : ℝ) - s * p) / n
    let a : ℤ → ℝ := fun k ↦ ((volume : Measure E) (dyadicSuperlevel u k)).toReal
    Summable (fun k : ℤ ↦ (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α) ∧
      eLpNorm u (ENNReal.ofReal pstar) volume ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * ∑' k : ℤ, (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α) := by
  intro n pstar α a
  have hn_pos : (0 : ℝ) < n := by linarith [mul_pos hs0 hp]
  have hpstar_pos : 0 < pstar :=
    fracSobolevConj_pos (Nat.cast_pos.mp hn_pos) hp hsp
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hsp) hn_pos
  have hα_le : α ≤ 1 := by
    rw [div_le_one hn_pos]
    linarith [mul_pos hs0 hp]
  have hpstar_mul_α : pstar * α = p := by
    simp only [pstar, α, fracSobolevConj_def]
    have hden : (n : ℝ) - p * s ≠ 0 := by linarith
    field_simp [hn_pos.ne', hden]
  set M₀ : ℝ := ((volume : Measure E) {x : E | u x ≠ 0}).toReal
  have hA_sub : ∀ k : ℤ, dyadicSuperlevel u k ⊆ {x : E | u x ≠ 0} := fun k x hx ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
    exact (h2.trans hx).ne'
  have hA_lt_top : ∀ k : ℤ, (volume : Measure E) (dyadicSuperlevel u k) < ⊤ := fun k ↦
    (measure_mono (hA_sub k)).trans_lt hsupp
  have ha_nn : ∀ k : ℤ, 0 ≤ a k := fun _ ↦ ENNReal.toReal_nonneg
  have ha_bdd : ∀ k : ℤ, a k ≤ M₀ := fun k ↦
    ENNReal.toReal_mono hsupp.ne (measure_mono (hA_sub k))
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℤ, M ≤ (2 : ℝ) ^ K₀ := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M one_lt_two
    exact ⟨(m : ℤ), hm.le.trans (by norm_cast)⟩
  have hA_empty : ∀ k : ℤ, K₀ ≤ k → dyadicSuperlevel u k = ∅ := fun k hk ↦ by
    ext x
    simp only [dyadicSuperlevel, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hu_bdd x).trans (hK₀.trans (zpow_le_zpow_right₀ one_le_two hk))
  have ha_zero : ∀ k : ℤ, K₀ ≤ k → a k = 0 := fun k hk ↦ by
    simp [a, hA_empty k hk]
  have hsum_alpha : Summable (fun k : ℤ ↦ (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α) :=
    summable_two_rpow_mul_of_bdd_of_ev_zero hp (fun k ↦ Real.rpow_nonneg (ha_nn k) _)
      (fun k ↦ Real.rpow_le_rpow (ha_nn k) (ha_bdd k) hα_pos.le)
      (fun k hk ↦ by rw [ha_zero k hk, Real.zero_rpow hα_pos.ne'])
  have hsum_a : Summable (fun k : ℤ ↦ (2 : ℝ) ^ (pstar * (k : ℝ)) * a k) :=
    summable_two_rpow_mul_of_bdd_of_ev_zero hpstar_pos ha_nn ha_bdd ha_zero
  let d : ℤ → ℝ := fun k ↦ ((volume : Measure E) (dyadicSlice u k)).toReal
  have hd_le_a : ∀ k : ℤ, d k ≤ a k := fun k ↦
    ENNReal.toReal_mono (hA_lt_top k).ne (measure_mono Set.sdiff_subset)
  have hd_nn : ∀ k : ℤ, 0 ≤ d k := fun _ ↦ ENNReal.toReal_nonneg
  have hsum_d : Summable (fun k : ℤ ↦ (2 : ℝ) ^ (pstar * (k : ℝ)) * d k) :=
    summable_two_rpow_mul_of_bdd_of_ev_zero hpstar_pos hd_nn (fun k ↦ (hd_le_a k).trans (ha_bdd k))
      (fun k hk ↦ le_antisymm ((hd_le_a k).trans_eq (ha_zero k hk)) (hd_nn k))
  have hsupp_eq : {x : E | u x ≠ 0} = ⋃ k : ℤ, dyadicSlice u k := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, dyadicSlice, Set.mem_sdiff, dyadicSuperlevel]
    constructor
    · intro hne
      have hpos : 0 < u x := lt_of_le_of_ne (hu_nn x) hne.symm
      refine ⟨Int.clog 2 (u x) - 1, ?_, ?_⟩
      · exact_mod_cast Int.zpow_pred_clog_lt_self (R := ℝ) one_lt_two hpos
      · rw [sub_add_cancel, not_lt]
        exact_mod_cast Int.self_le_zpow_clog (R := ℝ) one_lt_two (u x)
    · rintro ⟨k, hk1, _⟩
      exact ((zpow_pos zero_lt_two k).trans hk1).ne'
  have hslice_lt_top : ∀ k : ℤ, (volume : Measure E) (dyadicSlice u k) < ⊤ := fun k ↦
    (measure_mono Set.sdiff_subset).trans_lt (hA_lt_top k)
  have hlint_le : ∫⁻ x : E, ‖u x‖ₑ ^ pstar ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ pstar * ∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * d k) := by
    have hsupp_m : MeasurableSet {x : E | u x ≠ 0} :=
      (hu (measurableSet_singleton (0 : ℝ))).compl
    have hzero : ∫⁻ x : E, ‖u x‖ₑ ^ pstar ∂volume =
        ∫⁻ x in {x : E | u x ≠ 0}, ‖u x‖ₑ ^ pstar ∂volume := by
      rw [← lintegral_indicator hsupp_m]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : u x = 0
      · simp [hx, ENNReal.zero_rpow_of_pos hpstar_pos]
      · simp [hx]
    rw [hzero, hsupp_eq,
      lintegral_iUnion (measurableSet_dyadicSlice hu) (dyadicSlice_pairwise_disjoint u)]
    have hk_le : ∀ k : ℤ, ∫⁻ x in dyadicSlice u k, ‖u x‖ₑ ^ pstar ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ pstar * ((2 : ℝ) ^ (pstar * (k : ℝ)) * d k)) := fun k ↦ by
      have hpt : ∀ x ∈ dyadicSlice u k,
          ‖u x‖ₑ ^ pstar ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ pstar) := fun x hx ↦ by
        have hux_le : u x ≤ (2 : ℝ) ^ (k + 1) := not_lt.mp hx.2
        have hux_abs : ‖u x‖ ≤ (2 : ℝ) ^ (k + 1) := by
          rw [Real.norm_of_nonneg (hu_nn x)]; exact hux_le
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpstar_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hux_abs hpstar_pos.le)
      calc ∫⁻ x in dyadicSlice u k, ‖u x‖ₑ ^ pstar ∂volume
          ≤ ∫⁻ _ in dyadicSlice u k, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ pstar) ∂volume :=
            setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ hpt)
        _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ pstar) * volume (dyadicSlice u k) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal ((2 : ℝ) ^ pstar * ((2 : ℝ) ^ (pstar * (k : ℝ)) * d k)) := by
            rw [← ENNReal.ofReal_toReal (hslice_lt_top k).ne,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _)]
            congr 1
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm ((2 : ℝ) ^ k) 2,
              Real.mul_rpow zero_le_two (zpow_nonneg zero_le_two _),
              ← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
              mul_comm (k : ℝ) pstar]
            ring
    calc ∑' k : ℤ, ∫⁻ x in dyadicSlice u k, ‖u x‖ₑ ^ pstar ∂volume
        ≤ ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ pstar * ((2 : ℝ) ^ (pstar * (k : ℝ)) * d k)) :=
          tsum_le_tsum hk_le
      _ = ENNReal.ofReal (∑' k : ℤ, (2 : ℝ) ^ pstar * ((2 : ℝ) ^ (pstar * (k : ℝ)) * d k)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (Summable.mul_left _ hsum_d)).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ pstar * ∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * d k) := by
          rw [tsum_mul_left]
  have hsum_d_le_a : ∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * d k ≤
      ∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * a k :=
    hsum_d.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (hd_le_a k) (Real.rpow_nonneg zero_le_two _)) hsum_a
  have htsum_alpha : (∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * a k) ^ α ≤
      ∑' k : ℤ, (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α := by
    have hpow_term : ∀ k : ℤ, ((2 : ℝ) ^ (pstar * (k : ℝ)) * a k) ^ α =
        (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α := fun k ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (ha_nn k),
        ← Real.rpow_mul zero_le_two, mul_comm pstar (k : ℝ), mul_assoc (k : ℝ) pstar α,
        hpstar_mul_α, mul_comm (k : ℝ) p]
    have hsum_alpha' : Summable (fun k : ℤ ↦ ((2 : ℝ) ^ (pstar * (k : ℝ)) * a k) ^ α) := by
      simpa only [hpow_term] using hsum_alpha
    simpa only [hpow_term] using tsum_rpow_le_tsum_of_alpha_le_one hα_pos hα_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (ha_nn k)) hsum_a hsum_alpha'
  have hpstar_enn0 : ENNReal.ofReal pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  refine ⟨hsum_alpha, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar_enn0 ENNReal.ofReal_ne_top
      hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpstar_pos.le, ← ENNReal.rpow_mul,
    show (1 / pstar) * p = α by rw [← hpstar_mul_α]; field_simp [hpstar_pos.ne']]
  calc (∫⁻ x : E, ‖u x‖ₑ ^ pstar ∂volume) ^ α
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ pstar * ∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * d k)) ^ α :=
        ENNReal.rpow_le_rpow hlint_le hα_pos.le
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ pstar * ∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * a k)) ^ α :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hsum_d_le_a (Real.rpow_nonneg zero_le_two _))) hα_pos.le
    _ = ENNReal.ofReal (((2 : ℝ) ^ pstar * ∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * a k) ^ α) :=
        ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg zero_le_two _) (tsum_nonneg fun k ↦ by positivity))
          hα_pos.le
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (∑' k : ℤ, (2 : ℝ) ^ (pstar * (k : ℝ)) * a k) ^ α) := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (tsum_nonneg fun k ↦ by positivity),
          ← Real.rpow_mul zero_le_two, hpstar_mul_α]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p * ∑' k : ℤ, (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left htsum_alpha (Real.rpow_nonneg zero_le_two _))

private theorem dyadicSuperlevel_g2_bound {p α δ : ℝ} (hp : 1 ≤ p) (hα_pos : 0 < α)
    (hα_lt : α < 1) (hδ_pos : 0 < δ) {a d : ℤ → ℝ} (ha_nn : ∀ k : ℤ, 0 ≤ a k)
    (ha_anti : ∀ {j k : ℤ}, j ≤ k → a k ≤ a j) (hd_nn : ∀ k : ℤ, 0 ≤ d k)
    (hd_eq : ∀ k : ℤ, d k = a k - a (k + 1)) (k : ℤ) :
    let f : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ (p * (j : ℝ)) * a j ^ α
    let h : ℤ → ℝ := fun j ↦
      if a (j - 1) = 0 then 0 else (2 : ℝ) ^ (p * (j : ℝ)) * d j * a (j - 1) ^ (α - 1)
    (if δ * a (k - 1) < a k then f k else 0) ≤
      δ ^ (α - 1) * h k + (1 / 2 : ℝ) * f (k + 1) := by
  intro f h
  have hf_nn : ∀ j : ℤ, 0 ≤ f j := fun j ↦
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (ha_nn j) _)
  split_ifs with hgt
  · have hak_pos : 0 < a k := (mul_nonneg hδ_pos.le (ha_nn _)).trans_lt hgt
    have haprev_pos : 0 < a (k - 1) :=
      hak_pos.trans_le (ha_anti (Int.sub_le_self k zero_le_one))
    have hαm1_nonpos : α - 1 ≤ 0 := sub_nonpos.mpr hα_lt.le
    have hterm1 : (2 : ℝ) ^ (p * (k : ℝ)) * d k * a k ^ (α - 1) ≤ δ ^ (α - 1) * h k := by
      have hp_rpow : a k ^ (α - 1) ≤ (δ * a (k - 1)) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hδ_pos haprev_pos) hgt.le hαm1_nonpos
      rw [Real.mul_rpow hδ_pos.le haprev_pos.le] at hp_rpow
      have hh_eq : h k = (2 : ℝ) ^ (p * (k : ℝ)) * d k * a (k - 1) ^ (α - 1) := by
        simp [h, haprev_pos.ne']
      rw [hh_eq]
      calc (2 : ℝ) ^ (p * (k : ℝ)) * d k * a k ^ (α - 1)
          ≤ (2 : ℝ) ^ (p * (k : ℝ)) * d k * (δ ^ (α - 1) * a (k - 1) ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left hp_rpow
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hd_nn k))
        _ = δ ^ (α - 1) * ((2 : ℝ) ^ (p * (k : ℝ)) * d k * a (k - 1) ^ (α - 1)) := by ring
    have hterm2 : (2 : ℝ) ^ (p * (k : ℝ)) * a (k + 1) * a k ^ (α - 1) ≤
        (1 / 2 : ℝ) * f (k + 1) := by
      have h2pow : (2 : ℝ) ^ (p * (k : ℝ)) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ (p * ((k + 1 : ℤ) : ℝ)) := by
        have h2p : (2 : ℝ) ^ (-p) ≤ 1 / 2 := by
          have : (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          simpa [Real.rpow_neg_one] using this
        have hsplit : (2 : ℝ) ^ (p * (k : ℝ)) =
            (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * ((k + 1 : ℤ) : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]
          congr 1; push_cast; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg zero_le_two _)
      have hnext_pow : a (k + 1) * a k ^ (α - 1) ≤ a (k + 1) ^ α := by
        rcases (ha_nn (k + 1)).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, Real.zero_rpow hα_pos.ne']
        · have hle_k : a (k + 1) ≤ a k := ha_anti (by omega)
          have hpow_le : a k ^ (α - 1) ≤ a (k + 1) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hpos hle_k hαm1_nonpos
          calc a (k + 1) * a k ^ (α - 1)
              ≤ a (k + 1) * a (k + 1) ^ (α - 1) :=
                mul_le_mul_of_nonneg_left hpow_le hpos.le
            _ = a (k + 1) ^ α := by
                nth_rw 1 [← Real.rpow_one (a (k + 1))]
                rw [← Real.rpow_add hpos, add_sub_cancel]
      calc (2 : ℝ) ^ (p * (k : ℝ)) * a (k + 1) * a k ^ (α - 1)
          = (2 : ℝ) ^ (p * (k : ℝ)) * (a (k + 1) * a k ^ (α - 1)) := by ring
        _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (p * ((k + 1 : ℤ) : ℝ))) * a (k + 1) ^ α :=
            mul_le_mul h2pow hnext_pow (mul_nonneg (ha_nn _) (Real.rpow_nonneg hak_pos.le _))
              (by positivity)
        _ = (1 / 2 : ℝ) * f (k + 1) := by dsimp only [f]; ring
    have hf_eq : f k = (2 : ℝ) ^ (p * (k : ℝ)) * d k * a k ^ (α - 1) +
        (2 : ℝ) ^ (p * (k : ℝ)) * a (k + 1) * a k ^ (α - 1) := by
      dsimp only [f]
      calc (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α
          = (2 : ℝ) ^ (p * (k : ℝ)) * (a k * a k ^ (α - 1)) := by
            nth_rw 2 [← Real.rpow_one (a k)]
            rw [← Real.rpow_add hak_pos, add_sub_cancel]
        _ = (2 : ℝ) ^ (p * (k : ℝ)) * ((d k + a (k + 1)) * a k ^ (α - 1)) := by
            rw [hd_eq k, sub_add_cancel]
        _ = _ := by ring
    linarith
  · refine add_nonneg (mul_nonneg (Real.rpow_nonneg hδ_pos.le _) ?_)
      (mul_nonneg (by norm_num) (hf_nn _))
    dsimp only [h]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hd_nn k))
        (Real.rpow_nonneg (ha_nn _) _)

private theorem dyadicSuperlevel_tsum_le_sum_h {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hsp : s * p < Module.finrank ℝ E) {u : E → ℝ} (hu : Measurable u) {M : ℝ}
    (hu_bdd : ∀ x, u x ≤ M) (hsupp : (volume : Measure E) {x : E | u x ≠ 0} < ⊤) :
    let n : ℕ := Module.finrank ℝ E
    let α : ℝ := ((n : ℝ) - s * p) / n
    let δ : ℝ := (2 : ℝ) ^ (-(p + 2) / α)
    let a : ℤ → ℝ := fun k ↦ ((volume : Measure E) (dyadicSuperlevel u k)).toReal
    let d : ℤ → ℝ := fun k ↦ ((volume : Measure E) (dyadicSlice u k)).toReal
    let h : ℤ → ℝ := fun k ↦
      if a (k - 1) = 0 then 0 else (2 : ℝ) ^ (p * (k : ℝ)) * d k * a (k - 1) ^ (α - 1)
    Summable h ∧
      ∑' k : ℤ, (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α ≤ 4 * δ ^ (α - 1) * ∑' k : ℤ, h k := by
  intro n α δ a d h
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < n := by linarith [mul_pos hs0 hp_pos]
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hsp) hn_pos
  have hα_lt : α < 1 := by
    rw [div_lt_one hn_pos]
    linarith [mul_pos hs0 hp_pos]
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos zero_lt_two _
  have hδ_pow : (2 : ℝ) ^ p * δ ^ α = 1 / 4 := by
    rw [show δ ^ α = (2 : ℝ) ^ (-(p + 2)) by
      dsimp only [δ]; rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hα_pos.ne']]
    rw [← Real.rpow_add zero_lt_two, show p + -(p + 2) = (-2 : ℝ) by ring,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  set M₀ : ℝ := ((volume : Measure E) {x : E | u x ≠ 0}).toReal
  have hA_sub : ∀ k : ℤ, dyadicSuperlevel u k ⊆ {x : E | u x ≠ 0} := fun k x hx ↦
    ((zpow_pos zero_lt_two k).trans hx).ne'
  have hA_lt_top : ∀ k : ℤ, (volume : Measure E) (dyadicSuperlevel u k) < ⊤ := fun k ↦
    (measure_mono (hA_sub k)).trans_lt hsupp
  have ha_nn : ∀ k : ℤ, 0 ≤ a k := fun _ ↦ ENNReal.toReal_nonneg
  have ha_bdd : ∀ k : ℤ, a k ≤ M₀ := fun k ↦
    ENNReal.toReal_mono hsupp.ne (measure_mono (hA_sub k))
  have ha_anti : ∀ {j k : ℤ}, j ≤ k → a k ≤ a j := fun hjk ↦
    ENNReal.toReal_mono (hA_lt_top _).ne (measure_mono (dyadicSuperlevel_anti hjk))
  have hd_eq : ∀ k : ℤ, d k = a k - a (k + 1) := fun k ↦ by
    dsimp only [d, a, dyadicSlice]
    rw [measure_sdiff (dyadicSuperlevel_anti (by omega))
        (measurableSet_dyadicSuperlevel hu (k + 1)).nullMeasurableSet (hA_lt_top (k + 1)).ne,
      ENNReal.toReal_sub_of_le (measure_mono (dyadicSuperlevel_anti (by omega)))
        (hA_lt_top k).ne]
  have hd_nn : ∀ k : ℤ, 0 ≤ d k := fun _ ↦ ENNReal.toReal_nonneg
  have hd_le_a : ∀ k : ℤ, d k ≤ a k := fun k ↦
    ENNReal.toReal_mono (hA_lt_top k).ne (measure_mono Set.sdiff_subset)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℤ, M ≤ (2 : ℝ) ^ K₀ := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M one_lt_two
    exact ⟨(m : ℤ), hm.le.trans (by norm_cast)⟩
  have hA_empty : ∀ k : ℤ, K₀ ≤ k → dyadicSuperlevel u k = ∅ := fun k hk ↦ by
    ext x
    simp only [dyadicSuperlevel, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hu_bdd x).trans (hK₀.trans (zpow_le_zpow_right₀ one_le_two hk))
  have ha_zero : ∀ k : ℤ, K₀ ≤ k → a k = 0 := fun k hk ↦ by simp [a, hA_empty k hk]
  have hd_zero : ∀ k : ℤ, K₀ ≤ k → d k = 0 := fun k hk ↦
    le_antisymm ((hd_le_a k).trans_eq (ha_zero k hk)) (hd_nn k)
  set f : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ (p * (k : ℝ)) * a k ^ α
  have hf_nn : ∀ k : ℤ, 0 ≤ f k := fun k ↦
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (ha_nn k) _)
  have hsum_f : Summable f :=
    summable_two_rpow_mul_of_bdd_of_ev_zero hp_pos (fun k ↦ Real.rpow_nonneg (ha_nn k) _)
      (fun k ↦ Real.rpow_le_rpow (ha_nn k) (ha_bdd k) hα_pos.le)
      (fun k hk ↦ by rw [ha_zero k hk, Real.zero_rpow hα_pos.ne'])
  let h_coeff : ℤ → ℝ := fun k ↦ if a (k - 1) = 0 then 0 else d k * a (k - 1) ^ (α - 1)
  have hh_coeff_nn : ∀ k : ℤ, 0 ≤ h_coeff k := fun k ↦ by
    dsimp only [h_coeff]
    split_ifs with h0
    · exact le_rfl
    · exact mul_nonneg (hd_nn k) (Real.rpow_nonneg (ha_nn _) _)
  have hh_coeff_bdd : ∀ k : ℤ, h_coeff k ≤ M₀ ^ α := fun k ↦ by
    dsimp only [h_coeff]
    split_ifs with h0
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    · have ha_pos : 0 < a (k - 1) := lt_of_le_of_ne (ha_nn _) (Ne.symm h0)
      have hd_prev : d k ≤ a (k - 1) := (hd_le_a k).trans (ha_anti (Int.sub_le_self k zero_le_one))
      calc d k * a (k - 1) ^ (α - 1)
          ≤ a (k - 1) * a (k - 1) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right hd_prev (Real.rpow_nonneg ha_pos.le _)
        _ = a (k - 1) ^ α := by
            nth_rw 1 [← Real.rpow_one (a (k - 1))]
            rw [← Real.rpow_add ha_pos, add_sub_cancel]
        _ ≤ M₀ ^ α := Real.rpow_le_rpow ha_pos.le (ha_bdd _) hα_pos.le
  have hh_coeff_zero : ∀ k : ℤ, K₀ ≤ k → h_coeff k = 0 := fun k hk ↦ by
    dsimp only [h_coeff]
    split_ifs <;> simp [hd_zero k hk]
  have h_eq : h = fun k : ℤ ↦ (2 : ℝ) ^ (p * (k : ℝ)) * h_coeff k := by
    ext k
    dsimp only [h, h_coeff]
    split_ifs <;> ring
  have hsum_h : Summable h := by
    rw [h_eq]
    exact summable_two_rpow_mul_of_bdd_of_ev_zero hp_pos hh_coeff_nn hh_coeff_bdd hh_coeff_zero
  set g₁ : ℤ → ℝ := fun k ↦ if a k ≤ δ * a (k - 1) then f k else 0
  set g₂ : ℤ → ℝ := fun k ↦ if δ * a (k - 1) < a k then f k else 0
  have hg₁_nn : ∀ k : ℤ, 0 ≤ g₁ k := fun k ↦ by
    dsimp only [g₁]; split_ifs <;> [exact hf_nn k; exact le_rfl]
  have hg₂_nn : ∀ k : ℤ, 0 ≤ g₂ k := fun k ↦ by
    dsimp only [g₂]; split_ifs <;> [exact hf_nn k; exact le_rfl]
  have hg₁_le_f : ∀ k : ℤ, g₁ k ≤ f k := fun k ↦ by
    dsimp only [g₁]; split_ifs <;> [exact le_rfl; exact hf_nn k]
  have hg₂_le_f : ∀ k : ℤ, g₂ k ≤ f k := fun k ↦ by
    dsimp only [g₂]; split_ifs <;> [exact le_rfl; exact hf_nn k]
  have hsum_g₁ : Summable g₁ := Summable.of_nonneg_of_le hg₁_nn hg₁_le_f hsum_f
  have hsum_g₂ : Summable g₂ := Summable.of_nonneg_of_le hg₂_nn hg₂_le_f hsum_f
  have hf_split : ∀ k : ℤ, f k = g₁ k + g₂ k := fun k ↦ by
    dsimp only [g₁, g₂]
    split_ifs with h1 h2 <;> linarith
  have hsum_f_prev : Summable (fun k : ℤ ↦ (1 / 4 : ℝ) * f (k - 1)) :=
    Summable.mul_left _ ((Equiv.summable_iff (Equiv.subRight (1 : ℤ))).mpr hsum_f)
  have hg₁_bound : ∀ k : ℤ, g₁ k ≤ (1 / 4 : ℝ) * f (k - 1) := fun k ↦ by
    dsimp only [g₁]
    split_ifs with hle
    · have hpow_k : (2 : ℝ) ^ (p * (k : ℝ)) = (2 : ℝ) ^ p * (2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two]
        congr 1; push_cast; ring
      have ha_rpow : a k ^ α ≤ δ ^ α * a (k - 1) ^ α := by
        calc a k ^ α
            ≤ (δ * a (k - 1)) ^ α := Real.rpow_le_rpow (ha_nn k) hle hα_pos.le
          _ = δ ^ α * a (k - 1) ^ α := Real.mul_rpow hδ_pos.le (ha_nn _)
      calc f k = (2 : ℝ) ^ p * (2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ)) * a k ^ α := by
            dsimp only [f]; rw [hpow_k]
        _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ)) * (δ ^ α * a (k - 1) ^ α) :=
            mul_le_mul_of_nonneg_left ha_rpow (by positivity)
        _ = ((2 : ℝ) ^ p * δ ^ α) *
              ((2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ)) * a (k - 1) ^ α) := by ring
        _ = (1 / 4 : ℝ) * f (k - 1) := by rw [hδ_pow]
    · exact mul_nonneg (by norm_num) (hf_nn _)
  have hS₁ : ∑' k : ℤ, g₁ k ≤ (1 / 4 : ℝ) * ∑' k : ℤ, f k := by
    have hshift : ∑' k : ℤ, f (k - 1) = ∑' k : ℤ, f k :=
      Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) f
    calc ∑' k : ℤ, g₁ k
        ≤ ∑' k : ℤ, (1 / 4 : ℝ) * f (k - 1) := hsum_g₁.tsum_le_tsum hg₁_bound hsum_f_prev
      _ = (1 / 4 : ℝ) * ∑' k : ℤ, f (k - 1) := tsum_mul_left
      _ = (1 / 4 : ℝ) * ∑' k : ℤ, f k := by rw [hshift]
  have hsum_f_next : Summable (fun k : ℤ ↦ (1 / 2 : ℝ) * f (k + 1)) :=
    Summable.mul_left _ ((Equiv.summable_iff (Equiv.addRight (1 : ℤ))).mpr hsum_f)
  have hg₂_bound : ∀ k : ℤ, g₂ k ≤ δ ^ (α - 1) * h k + (1 / 2 : ℝ) * f (k + 1) := fun k ↦
    dyadicSuperlevel_g2_bound hp hα_pos hα_lt hδ_pos ha_nn ha_anti hd_nn hd_eq k
  have hS₂ : ∑' k : ℤ, g₂ k ≤ δ ^ (α - 1) * ∑' k : ℤ, h k + (1 / 2 : ℝ) * ∑' k : ℤ, f k := by
    have hshift : ∑' k : ℤ, f (k + 1) = ∑' k : ℤ, f k :=
      Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) f
    calc ∑' k : ℤ, g₂ k
        ≤ ∑' k : ℤ, (δ ^ (α - 1) * h k + (1 / 2 : ℝ) * f (k + 1)) :=
          hsum_g₂.tsum_le_tsum hg₂_bound ((Summable.mul_left _ hsum_h).add hsum_f_next)
      _ = ∑' k : ℤ, δ ^ (α - 1) * h k + ∑' k : ℤ, (1 / 2 : ℝ) * f (k + 1) :=
          (Summable.mul_left _ hsum_h).tsum_add hsum_f_next
      _ = δ ^ (α - 1) * ∑' k : ℤ, h k + (1 / 2 : ℝ) * ∑' k : ℤ, f (k + 1) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = δ ^ (α - 1) * ∑' k : ℤ, h k + (1 / 2 : ℝ) * ∑' k : ℤ, f k := by rw [hshift]
  have hS_eq : ∑' k : ℤ, f k = ∑' k : ℤ, g₁ k + ∑' k : ℤ, g₂ k := by
    rw [← hsum_g₁.tsum_add hsum_g₂]
    exact tsum_congr hf_split
  refine ⟨hsum_h, ?_⟩
  linarith

private theorem dyadicSlice_sum_h_le_gagliardoEnergy {p s c₀ : ℝ} (hp : 0 < p) (hs0 : 0 < s)
    (hsp : s * p < Module.finrank ℝ E) (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ (F : Set E), MeasurableSet F →
      0 < (volume : Measure E) F → (volume : Measure E) F < ⊤ → ∀ x : E,
        ENNReal.ofReal c₀ * (volume : Measure E) F ^ (-(s * p) / (Module.finrank ℝ E : ℝ)) ≤
          ∫⁻ y in Fᶜ, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + s * p)) ∂volume)
    {u : E → ℝ} (hu : Measurable u) (hsupp : (volume : Measure E) {x : E | u x ≠ 0} < ⊤) :
    let n : ℕ := Module.finrank ℝ E
    let α : ℝ := ((n : ℝ) - s * p) / n
    let a : ℤ → ℝ := fun k ↦ ((volume : Measure E) (dyadicSuperlevel u k)).toReal
    let d : ℤ → ℝ := fun k ↦ ((volume : Measure E) (dyadicSlice u k)).toReal
    let h : ℤ → ℝ := fun k ↦
      if a (k - 1) = 0 then 0 else (2 : ℝ) ^ (p * (k : ℝ)) * d k * a (k - 1) ^ (α - 1)
    Summable h →
      ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * ∑' k : ℤ, h k) ≤ gagliardoEnergy p s Set.univ u := by
  intro n α a d h hsum_h
  have hn_pos : (0 : ℝ) < n := by linarith [mul_pos hs0 hp]
  have hA_sub : ∀ k : ℤ, dyadicSuperlevel u k ⊆ {x : E | u x ≠ 0} := fun k x hx ↦
    ((zpow_pos zero_lt_two k).trans hx).ne'
  have hA_lt_top : ∀ k : ℤ, (volume : Measure E) (dyadicSuperlevel u k) < ⊤ := fun k ↦
    (measure_mono (hA_sub k)).trans_lt hsupp
  have hslice_lt_top : ∀ k : ℤ, (volume : Measure E) (dyadicSlice u k) < ⊤ := fun k ↦
    (measure_mono Set.sdiff_subset).trans_lt (hA_lt_top k)
  have hh_nn : ∀ k : ℤ, 0 ≤ h k := fun k ↦ by
    dsimp only [h]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      ENNReal.toReal_nonneg) (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  have hF_joint : Measurable (fun z : E × E ↦
      ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + p * s)) :=
    ((((hu.comp measurable_fst).sub (hu.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hterm : ∀ k : ℤ, ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * h k) ≤
      ∫⁻ x in dyadicSlice u k, ∫⁻ y : E,
        ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume := fun k ↦ by
    dsimp only [h]
    split_ifs with h0
    · simp only [mul_zero, ENNReal.ofReal_zero, zero_le]
    · have ha_pos : 0 < a (k - 1) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hF_meas : MeasurableSet (dyadicSuperlevel u (k - 1)) :=
        measurableSet_dyadicSuperlevel hu (k - 1)
      have hF_top : (volume : Measure E) (dyadicSuperlevel u (k - 1)) < ⊤ := hA_lt_top (k - 1)
      have hF_pos : 0 < (volume : Measure E) (dyadicSuperlevel u (k - 1)) := by
        by_contra hle
        have hzero : (volume : Measure E) (dyadicSuperlevel u (k - 1)) = 0 :=
          le_antisymm (not_lt.mp hle) bot_le
        exact h0 (by simp [a, hzero])
      have hpt_x : ∀ x ∈ dyadicSlice u k,
          ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ)) * a (k - 1) ^ (α - 1)) ≤
            ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := fun x hx ↦ by
        have hdiff_ge : ∀ y ∈ (dyadicSuperlevel u (k - 1))ᶜ,
            ENNReal.ofReal ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ))) ≤ ‖u x - u y‖ₑ ^ p := by
          intro y hy
          have hux : (2 : ℝ) ^ k < u x := hx.1
          have huy : u y ≤ (2 : ℝ) ^ (k - 1) := not_lt.mp hy
          have h2k : (2 : ℝ) ^ (k - 1) ≤ u x - u y := by
            have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_one,
                mul_comm]
            linarith
          have h2k_pos : 0 < (2 : ℝ) ^ (k - 1) := zpow_pos zero_lt_two _
          have hnorm_ge : (2 : ℝ) ^ (k - 1) ≤ ‖u x - u y‖ :=
            h2k.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
          have hval : (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ)) = ((2 : ℝ) ^ (k - 1)) ^ p := by
            rw [← Real.rpow_intCast (2 : ℝ) (k - 1), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_add zero_lt_two]
            congr 1; push_cast; ring
          rw [hval, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (h2k_pos.trans_le hnorm_ge)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h2k_pos.le hnorm_ge hp.le)
        have hinner : ENNReal.ofReal ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ))) *
            ∫⁻ y in (dyadicSuperlevel u (k - 1))ᶜ,
              ‖x - y‖ₑ ^ (-((n : ℝ) + s * p)) ∂volume ≤
            ∫⁻ y in (dyadicSuperlevel u (k - 1))ᶜ,
              ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_)
          rw [div_eq_mul_inv, ← ENNReal.rpow_neg, mul_comm p s]
          exact mul_le_mul_left (hdiff_ge y hy) _
        have hker := hc₀ (dyadicSuperlevel u (k - 1)) hF_meas hF_pos hF_top x
        have hexp_eq : -(s * p) / (n : ℝ) = α - 1 := by
          simp only [α]; field_simp [hn_pos.ne']; ring
        have hF_pow : (volume : Measure E) (dyadicSuperlevel u (k - 1)) ^
            (-(s * p) / (n : ℝ)) = ENNReal.ofReal (a (k - 1) ^ (α - 1)) := by
          rw [hexp_eq, ← ENNReal.ofReal_toReal hF_top.ne, ENNReal.ofReal_rpow_of_pos ha_pos]
        calc ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ)) * a (k - 1) ^ (α - 1))
            = ENNReal.ofReal ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ))) *
                (ENNReal.ofReal c₀ *
                  (volume : Measure E) (dyadicSuperlevel u (k - 1)) ^ (-(s * p) / (n : ℝ))) := by
              rw [hF_pow, ← ENNReal.ofReal_mul hc₀_pos.le,
                ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                  (Real.rpow_nonneg zero_le_two _))]
              congr 1; ring
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ))) *
                ∫⁻ y in (dyadicSuperlevel u (k - 1))ᶜ,
                  ‖x - y‖ₑ ^ (-((n : ℝ) + s * p)) ∂volume := mul_le_mul_right hker _
          _ ≤ ∫⁻ y in (dyadicSuperlevel u (k - 1))ᶜ,
                ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := hinner
          _ ≤ ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume :=
                setLIntegral_le_lintegral _ _
      calc ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) *
              ((2 : ℝ) ^ (p * (k : ℝ)) * d k * a (k - 1) ^ (α - 1)))
          = ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ)) * a (k - 1) ^ (α - 1)) *
              volume (dyadicSlice u k) := by
            rw [← ENNReal.ofReal_toReal (hslice_lt_top k).ne,
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hc₀_pos.le
                (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg zero_le_two _))
                (Real.rpow_nonneg ha_pos.le _))]
            congr 1; ring
        _ = ∫⁻ _ in dyadicSlice u k,
              ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p * (k : ℝ)) * a (k - 1) ^ (α - 1))
                ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in dyadicSlice u k, ∫⁻ y : E,
              ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume :=
            setLIntegral_mono_ae hF_joint.lintegral_prod_right'.aemeasurable
              (ae_of_all _ hpt_x)
  calc ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * ∑' k : ℤ, h k)
      = ENNReal.ofReal (∑' k : ℤ, c₀ * (2 : ℝ) ^ (-p) * h k) := by rw [tsum_mul_left]
    _ = ∑' k : ℤ, ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * h k) :=
        ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (mul_nonneg hc₀_pos.le (Real.rpow_nonneg zero_le_two _)) (hh_nn k))
          (Summable.mul_left _ hsum_h)
    _ ≤ ∑' k : ℤ, ∫⁻ x in dyadicSlice u k, ∫⁻ y : E,
          ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume :=
        tsum_le_tsum hterm
    _ = ∫⁻ x in ⋃ k : ℤ, dyadicSlice u k, ∫⁻ y : E,
          ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume :=
        (lintegral_iUnion (measurableSet_dyadicSlice hu) (dyadicSlice_pairwise_disjoint u) _).symm
    _ ≤ ∫⁻ x : E, ∫⁻ y : E,
          ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = gagliardoEnergy p s Set.univ u := by
        rw [gagliardoEnergy_def, Measure.restrict_univ]

private theorem exists_eLpNorm_fracSobolevConj_le_gagliardoEnergy_of_bounded
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hsp : s * p < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, Measurable u → (∀ x, 0 ≤ u x) →
      (∃ M : ℝ, ∀ x, u x ≤ M) → (volume : Measure E) {x : E | u x ≠ 0} < ⊤ →
        eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume ^ p ≤
          ENNReal.ofReal C * gagliardoEnergy p s Set.univ u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith [mul_pos hs0 hp_pos] : (0 : ℝ) < Module.finrank ℝ E)
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    exists_pos_setLIntegral_compl_enorm_sub_rpow_ge (E := E) (mul_pos hs0 hp_pos)
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := ((n : ℝ) - s * p) / n
  set δ : ℝ := (2 : ℝ) ^ (-(p + 2) / α)
  set C : ℝ := (2 : ℝ) ^ (2 * p + 2) * δ ^ (α - 1) / c₀
  have hC_pos : 0 < C := by
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos zero_lt_two _
    positivity
  refine ⟨C, hC_pos, fun {u} hu hu_nn ⟨M, hu_bdd⟩ hsupp ↦ ?_⟩
  obtain ⟨_, h1⟩ := dyadicSlice_eLpNorm_rpow_le_tsum hp_pos hs0 hsp hu hu_nn hu_bdd hsupp
  obtain ⟨hsum_h, h2⟩ := dyadicSuperlevel_tsum_le_sum_h hp hs0 hsp hu hu_bdd hsupp
  have h3 := dyadicSlice_sum_h_le_gagliardoEnergy hp_pos hs0 hsp hc₀_pos hc₀ hu hsupp hsum_h
  have hC_eq : (2 : ℝ) ^ p * (4 * δ ^ (α - 1)) = C * (c₀ * (2 : ℝ) ^ (-p)) := by
    have h2p : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by
      rw [← Real.rpow_add zero_lt_two, two_mul]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
    dsimp only [C]
    rw [Real.rpow_add zero_lt_two, ← h2p, ← h4, Real.rpow_neg zero_le_two]
    field_simp [hc₀_pos.ne', h2p_ne]
  have hconst_le : ENNReal.ofReal ((2 : ℝ) ^ p * ∑' k : ℤ, (2 : ℝ) ^ (p * (k : ℝ)) *
        ((volume : Measure E) (dyadicSuperlevel u k)).toReal ^ α) ≤
      ENNReal.ofReal C *
        ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-p) * ∑' k : ℤ,
          if ((volume : Measure E) (dyadicSuperlevel u (k - 1))).toReal = 0 then 0
          else (2 : ℝ) ^ (p * (k : ℝ)) * ((volume : Measure E) (dyadicSlice u k)).toReal *
            ((volume : Measure E) (dyadicSuperlevel u (k - 1))).toReal ^ (α - 1)) := by
    rw [← ENNReal.ofReal_mul hC_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ p * ∑' k : ℤ, (2 : ℝ) ^ (p * (k : ℝ)) *
            ((volume : Measure E) (dyadicSuperlevel u k)).toReal ^ α
        ≤ (2 : ℝ) ^ p * (4 * δ ^ (α - 1) * ∑' k : ℤ, _) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two _)
      _ = C * (c₀ * (2 : ℝ) ^ (-p) * ∑' k : ℤ, _) := by rw [← mul_assoc, hC_eq, mul_assoc]
  exact h1.trans (hconst_le.trans (mul_le_mul_right h3 _))

private theorem abs_min_max_sub_le (a b t₁ t₂ : ℝ) :
    |min (max (t₁ - a) 0) b - min (max (t₂ - a) 0) b| ≤ |t₁ - t₂| := by
  have h1 : |max (t₁ - a) 0 - max (t₂ - a) 0| ≤ |t₁ - t₂| := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (t₁ - a) (t₂ - a) 0
  have h2 : |min (max (t₁ - a) 0) b - min (max (t₂ - a) 0) b| ≤
      |max (t₁ - a) 0 - max (t₂ - a) 0| := by
    rcases le_total (max (t₁ - a) 0) b with h₁ | h₁ <;>
        rcases le_total (max (t₂ - a) 0) b with h₂ | h₂
    · simp [min_eq_left h₁, min_eq_left h₂]
    · simp only [min_eq_left h₁, min_eq_right h₂]
      rw [abs_le]
      exact ⟨by linarith [le_abs_self (max (t₁ - a) 0 - max (t₂ - a) 0),
        neg_le_abs (max (t₁ - a) 0 - max (t₂ - a) 0)],
        by linarith [le_abs_self (max (t₁ - a) 0 - max (t₂ - a) 0),
        neg_le_abs (max (t₁ - a) 0 - max (t₂ - a) 0)]⟩
    · simp only [min_eq_right h₁, min_eq_left h₂]
      rw [abs_le]
      exact ⟨by linarith [le_abs_self (max (t₁ - a) 0 - max (t₂ - a) 0),
        neg_le_abs (max (t₁ - a) 0 - max (t₂ - a) 0)],
        by linarith [le_abs_self (max (t₁ - a) 0 - max (t₂ - a) 0),
        neg_le_abs (max (t₁ - a) 0 - max (t₂ - a) 0)]⟩
    · simp [min_eq_right h₁, min_eq_right h₂]
  exact h2.trans h1

/-- **Whole-space critical fractional Sobolev inequality (energy form).**
For `1 ≤ p`, `0 < s < 1`, and `s * p < Module.finrank ℝ E`, there exists `C > 0` depending only
on `E`, `s`, and `p` such that every `u ∈ L^p(E)` satisfies
`eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume ^ p ≤
  ENNReal.ofReal C * gagliardoEnergy p s Set.univ u`. -/
theorem exists_eLpNorm_fracSobolevConj_le_gagliardoEnergy
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, MemLp u (ENNReal.ofReal p) volume →
      eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume ^ p ≤
        ENNReal.ofReal C * gagliardoEnergy p s Set.univ u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  set n : ℕ := Module.finrank ℝ E
  set pstar : ℝ := fracSobolevConj n s p
  set α : ℝ := ((n : ℝ) - s * p) / n
  have hn_pos : (0 : ℝ) < n := by linarith [mul_pos hs0 hp_pos]
  have hpstar_pos : 0 < pstar := fracSobolevConj_pos (Nat.cast_pos.mp hn_pos) hp_pos hsp
  have hpstar_enn0 : ENNReal.ofReal pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hsp) hn_pos
  have hpstar_mul_α : pstar * α = p := by
    simp only [pstar, α, fracSobolevConj_def]
    have hden : (n : ℝ) - p * s ≠ 0 := by linarith
    field_simp [hn_pos.ne', hden]
  have hexp_α : (1 / pstar) * p = α := by
    rw [← hpstar_mul_α]; field_simp [hpstar_pos.ne']
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_fracSobolevConj_le_gagliardoEnergy_of_bounded
    (E := E) hp hs0 hsp
  refine ⟨C, hC_pos, fun {u} hu ↦ ?_⟩
  set u' : E → ℝ := hu.aestronglyMeasurable.mk u
  have hu_ae : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_meas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu'_lp : MemLp u' (ENNReal.ofReal p) volume := hu.ae_eq hu_ae
  set v : E → ℝ := fun x ↦ |u' x|
  have hv_meas : Measurable v := continuous_abs.measurable.comp hu'_meas
  have hv_lp : MemLp v (ENNReal.ofReal p) volume := by
    simpa only [v, Real.norm_eq_abs] using hu'_lp.norm
  let v_seq : ℕ → E → ℝ := fun m x ↦ min (max (v x - 1 / ((m : ℝ) + 1)) 0) ((m : ℝ) + 1)
  have hv_seq_meas : ∀ m : ℕ, Measurable (v_seq m) := fun m ↦
    ((hv_meas.sub measurable_const).max measurable_const).min measurable_const
  have hv_seq_nn : ∀ m : ℕ, ∀ x : E, 0 ≤ v_seq m x := fun m x ↦
    le_min (le_max_right _ _) (by positivity)
  have hv_seq_bdd : ∀ m : ℕ, ∀ x : E, v_seq m x ≤ (m : ℝ) + 1 := fun m x ↦ min_le_right _ _
  have hv_seq_supp : ∀ m : ℕ, (volume : Measure E) {x : E | v_seq m x ≠ 0} < ⊤ := fun m ↦ by
    set ε : ℝ≥0 := ⟨1 / ((m : ℝ) + 1), by positivity⟩
    have hε : ε ≠ 0 := NNReal.coe_ne_zero.mp (by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact (one_div_pos.mpr hm).ne')
    have hsub : {x : E | v_seq m x ≠ 0} ⊆ {x : E | ε ≤ ‖v x‖₊} := fun x hx ↦ by
      change (1 / ((m : ℝ) + 1)) ≤ ‖v x‖
      by_contra hlt
      have hv_le : v x - 1 / ((m : ℝ) + 1) ≤ 0 := by
        have hv_abs : v x = ‖v x‖ := (Real.norm_of_nonneg (abs_nonneg _)).symm
        linarith [not_le.mp hlt]
      apply hx
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      change min (max (v x - 1 / ((m : ℝ) + 1)) 0) ((m : ℝ) + 1) = 0
      rw [max_eq_right hv_le, min_eq_left hm_nn]
    exact (measure_mono hsub).trans_lt (hv_lp.meas_ge_lt_top hp_enn0 ENNReal.ofReal_ne_top hε)
  have hv_seq_energy : ∀ m : ℕ,
      gagliardoEnergy p s Set.univ (v_seq m) ≤ gagliardoEnergy p s Set.univ u := fun m ↦ by
    have h1 := gagliardoEnergy_comp_le_of_lipschitz hp_pos.le s Set.univ zero_le_one
      (f := fun t ↦ min (max (t - 1 / ((m : ℝ) + 1)) 0) ((m : ℝ) + 1))
      (fun a b ↦ by rw [one_mul]; exact abs_min_max_sub_le (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) a b)
      v
    simp only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at h1
    calc gagliardoEnergy p s Set.univ (v_seq m)
        ≤ gagliardoEnergy p s Set.univ v := h1
      _ ≤ gagliardoEnergy p s Set.univ u' := gagliardoEnergy_abs_le hp_pos.le s Set.univ u'
      _ = gagliardoEnergy p s Set.univ u := gagliardoEnergy_congr_ae (by simpa using hu_ae.symm)
  set R : ℝ≥0∞ := ENNReal.ofReal C * gagliardoEnergy p s Set.univ u
  have hv_seq_lint : ∀ m : ℕ, ∫⁻ x : E, ‖v_seq m x‖ₑ ^ pstar ∂volume ≤ R ^ (1 / α) := fun m ↦ by
    have hbd := (hC (hv_seq_meas m) (hv_seq_nn m) ⟨(m : ℝ) + 1, hv_seq_bdd m⟩
      (hv_seq_supp m)).trans (mul_le_mul_right (hv_seq_energy m) _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar_enn0 ENNReal.ofReal_ne_top
        (hv_seq_meas m).aestronglyMeasurable,
      ENNReal.toReal_ofReal hpstar_pos.le, ← ENNReal.rpow_mul, hexp_α] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd (one_div_pos.mpr hα_pos).le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hα_pos.ne', ENNReal.rpow_one] at hpow
  have hv_tendsto : ∀ x : E, Filter.Tendsto (fun m : ℕ ↦ ‖v_seq m x‖ₑ ^ pstar) Filter.atTop
      (𝓝 (‖v x‖ₑ ^ pstar)) := fun x ↦ by
    have ht_real : Filter.Tendsto (fun m : ℕ ↦ v_seq m x) Filter.atTop (𝓝 (v x)) := by
      rcases (abs_nonneg (u' x)).eq_or_lt with h0 | hpos
      · have hv0 : v x = 0 := h0.symm
        simp [v_seq, hv0, show ∀ m : ℕ, (0 : ℝ) ≤ (m : ℝ) + 1 by intro m; positivity]
      · have hev : ∀ᶠ m : ℕ in Filter.atTop, v_seq m x = v x - 1 / ((m : ℝ) + 1) := by
          have h1 : ∀ᶠ m : ℕ in Filter.atTop, 1 / ((m : ℝ) + 1) ≤ v x :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hpos))
          have h2 : ∀ᶠ m : ℕ in Filter.atTop, v x ≤ (m : ℝ) + 1 := by
            filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
              (Filter.eventually_ge_atTop (v x))] with m hm
            linarith
          filter_upwards [h1, h2] with m hm1 hm2
          dsimp only [v_seq]
          rw [max_eq_left (sub_nonneg.mpr hm1), min_eq_left]
          have hpos_m : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
          linarith
        have hlim : Filter.Tendsto (fun m : ℕ ↦ v x - 1 / ((m : ℝ) + 1)) Filter.atTop
            (𝓝 (v x)) := by
          simpa only [one_div, sub_zero] using
            (tendsto_const_nhds (x := v x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      ((continuous_eNorm.tendsto _).comp ht_real)
  have hv_lint : ∫⁻ x : E, ‖v x‖ₑ ^ pstar ∂volume ≤ R ^ (1 / α) := by
    calc ∫⁻ x : E, ‖v x‖ₑ ^ pstar ∂volume
        = ∫⁻ x : E, Filter.atTop.liminf (fun m : ℕ ↦ ‖v_seq m x‖ₑ ^ pstar) ∂volume :=
          lintegral_congr fun x ↦ (hv_tendsto x).liminf_eq.symm
      _ ≤ Filter.atTop.liminf (fun m : ℕ ↦ ∫⁻ x : E, ‖v_seq m x‖ₑ ^ pstar ∂volume) :=
          lintegral_liminf_le fun m ↦ ((hv_seq_meas m).eNorm.pow_const pstar)
      _ ≤ R ^ (1 / α) :=
          Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hv_seq_lint).frequently
  have hv_norm_eq : eLpNorm u (ENNReal.ofReal pstar) volume =
      eLpNorm v (ENNReal.ofReal pstar) volume := by
    rw [eLpNorm_congr_ae hu_ae, ← eLpNorm_norm u' hu'_meas.aestronglyMeasurable]
    simp [v]
  rw [hv_norm_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar_enn0 ENNReal.ofReal_ne_top
      hv_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpstar_pos.le, ← ENNReal.rpow_mul, hexp_α]
  have hpow := ENNReal.rpow_le_rpow hv_lint hα_pos.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hα_pos.ne', ENNReal.rpow_one] at hpow

/-- **Whole-space critical fractional Sobolev inequality (seminorm form).**
For `1 ≤ p`, `0 < s < 1`, and `s * p < Module.finrank ℝ E`, there exists `C > 0` depending only
on `E`, `s`, and `p` such that every `u ∈ W^{s,p}(E)` satisfies
`(eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume).toReal ≤
  C * gagliardoSeminorm p s Set.univ u`. -/
theorem exists_eLpNorm_fracSobolevConj_le_gagliardoSeminorm
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, MemWsp p s Set.univ u →
      (eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume).toReal ≤
        C * gagliardoSeminorm p s Set.univ u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_eLpNorm_fracSobolevConj_le_gagliardoEnergy (E := E) hp hs0 hs1 hsp
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, fun {u} hu ↦ ?_⟩
  have hu_lp : MemLp u (ENNReal.ofReal p) volume := by simpa using hu.memLp
  have hfin : gagliardoEnergy p s Set.univ u ≠ ⊤ := hu.gagliardoEnergy_ne_top
  have hpow := ENNReal.rpow_le_rpow (hC₀ hu_lp) (one_div_pos.mpr hp_pos).le
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le,
    ENNReal.ofReal_rpow_of_pos hC₀_pos] at hpow
  have hrhs_ne_top : ENNReal.ofReal (C₀ ^ (1 / p)) * gagliardoEnergy p s Set.univ u ^ (1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp_pos).le hfin)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hpow
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hC₀_pos.le _),
    ← ENNReal.toReal_rpow, ← gagliardoSeminorm_def] at hreal

/-- Every function in `W^{s,p}(E)` (`1 ≤ p`, `0 < s < 1`, `s * p < Module.finrank ℝ E`) belongs
to `L^{p_s^*}(E)`. -/
theorem memLp_fracSobolevConj_of_memWsp {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < Module.finrank ℝ E) {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    MemLp u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hu_lp : MemLp u (ENNReal.ofReal p) volume := by simpa using hu.memLp
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_fracSobolevConj_le_gagliardoEnergy (E := E) hp hs0 hs1 hsp
  have hbd : eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume ^ p < ⊤ :=
    (hC hu_lp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.gagliardoEnergy_ne_top.lt_top)
  rw [memLp_iff, lt_top_iff_ne_top]
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hbd
  exact lt_irrefl ⊤ hbd

end WholeSpaceCriticalEmbedding

/-! ### Bounded-set subcritical `L^r` embedding on `W_0^{s,p}(K)` -/

section BoundedSubcriticalEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bounded-set subcritical fractional Sobolev embedding on `W_0^{s,p}(K)`.**
For `1 ≤ p`, `0 < s < 1`, `s * p < Module.finrank ℝ E`, and `1 ≤ r ≤ p_s^*`, there exists `C > 0`
depending only on `E`, `s`, and `p` such that every bounded set `K : Set E` and every
`u ∈ W_0^{s,p}(K)` satisfy
`(eLpNorm u (ENNReal.ofReal r) (volume.restrict K)).toReal ≤
  C * volume.real K ^ (1 / r - 1 / p_s^*) * gagliardoSeminorm p s Set.univ u`. -/
theorem exists_eLpNorm_le_gagliardoSeminorm_of_memWspZero
    {p s r : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < Module.finrank ℝ E) (hr1 : 1 ≤ r)
    (hrp : r ≤ fracSobolevConj (Module.finrank ℝ E) s p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E}, Bornology.IsBounded K →
      ∀ {u : E → ℝ}, MemWspZero p s K u →
        (eLpNorm u (ENNReal.ofReal r) (volume.restrict K)).toReal ≤
          C * (volume : Measure E).real K ^
              (1 / r - 1 / fracSobolevConj (Module.finrank ℝ E) s p) *
            gagliardoSeminorm p s Set.univ u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith [mul_pos hs0 hp_pos] : (0 : ℝ) < Module.finrank ℝ E)
  set pstar : ℝ := fracSobolevConj (Module.finrank ℝ E) s p
  have hpstar_pos : 0 < pstar := fracSobolevConj_pos hn_pos hp_pos hsp
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_enn_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr_pos
  have hr_le_pstar : ENNReal.ofReal r ≤ ENNReal.ofReal pstar := ENNReal.ofReal_le_ofReal hrp
  have hexp_nn : 0 ≤ 1 / r - 1 / pstar :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hr_pos hrp)
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_fracSobolevConj_le_gagliardoSeminorm (E := E) hp hs0 hs1 hsp
  refine ⟨C, hC_pos, fun {K} hK_bdd {u} hu ↦ ?_⟩
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := u) (μ := (volume : Measure E).restrict K) hr_le_pstar hr_enn_pos
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hr_pos.le,
    ENNReal.toReal_ofReal hpstar_pos.le] at hholder
  have hmono : eLpNorm u (ENNReal.ofReal pstar) ((volume : Measure E).restrict K) ≤
      eLpNorm u (ENNReal.ofReal pstar) volume :=
    eLpNorm_mono_measure u Measure.restrict_le_self
  have hmem_pstar : MemLp u (ENNReal.ofReal pstar) volume :=
    memLp_fracSobolevConj_of_memWsp hp hs0 hs1 hsp hu.memWsp_univ
  have hfin_rhs : eLpNorm u (ENNReal.ofReal pstar) volume *
      (volume : Measure E) K ^ (1 / r - 1 / pstar) ≠ ⊤ :=
    ENNReal.mul_ne_top hmem_pstar.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn hK_bdd.measure_lt_top.ne)
  have hreal := ENNReal.toReal_mono hfin_rhs (hholder.trans (mul_le_mul_left hmono _))
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def] at hreal
  have hbd := hC hu.memWsp_univ
  calc (eLpNorm u (ENNReal.ofReal r) (volume.restrict K)).toReal
      ≤ (eLpNorm u (ENNReal.ofReal pstar) volume).toReal *
          (volume : Measure E).real K ^ (1 / r - 1 / pstar) := hreal
    _ ≤ (C * gagliardoSeminorm p s Set.univ u) *
          (volume : Measure E).real K ^ (1 / r - 1 / pstar) :=
        mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    _ = C * (volume : Measure E).real K ^ (1 / r - 1 / pstar) *
          gagliardoSeminorm p s Set.univ u := by ring

end BoundedSubcriticalEmbedding

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive non-vacuity witness for the whole-space fractional Sobolev embedding: for `1 ≤ p`,
`0 < s < 1`, and `s * p < Module.finrank ℝ E`, there exist a universal constant `C > 0` and a
smooth compactly supported nonzero function `u ∈ W^{s,p}(E)` with strictly positive `L^{p_s^*}`
norm satisfying the embedding inequality. -/
theorem exists_ne_zero_memWsp_univ_and_eLpNorm_fracSobolevConj_le
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∃ u : E → ℝ, (∃ x : E, u x ≠ 0) ∧
      MemWsp p s Set.univ u ∧
      0 < (eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume).toReal ∧
      (eLpNorm u (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume).toReal ≤
        C * gagliardoSeminorm p s Set.univ u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith [mul_pos hs0 hp_pos] : (0 : ℝ) < Module.finrank ℝ E)
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  obtain ⟨g, _, hgc, hg, _, hg0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : E)) one_pos))
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨g, hg, hgc, Set.subset_univ _⟩
  let w : W1p (volume : Measure E) ⊤ (ENNReal.ofReal p) :=
    W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ
  have hw_mem : MemWsp p s Set.univ (W1p.value w) := by
    simpa only [htoReal] using W1p.memWsp_top hpt hs0 hs1 w
  have hae : (W1p.value w : E → ℝ) =ᵐ[volume] g := by
    have h0 := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := (⊤ : Opens E))
      (p := ENNReal.ofReal p) φ
    exact h0.filter_mono (ae_mono (by simp : (volume : Measure E) ≤
      (volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
  have hg_mem : MemWsp p s Set.univ g := hw_mem.congr_ae (by simpa using hae)
  set pstar : ℝ := fracSobolevConj (Module.finrank ℝ E) s p
  have hpstar_pos : 0 < pstar := fracSobolevConj_pos hn_pos hp_pos hsp
  have hpstar_enn0 : ENNReal.ofReal pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have hg0_ne : g 0 ≠ 0 := by linarith
  have hg_cont : Continuous g := hg.continuous
  have hopen : IsOpen {x : E | |g 0| / 2 < |g x|} :=
    isOpen_lt continuous_const hg_cont.abs
  have hmem0 : (0 : E) ∈ {x : E | |g 0| / 2 < |g x|} := by
    have : 0 < |g 0| := abs_pos.mpr hg0_ne
    simpa using half_lt_self this
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  have heLp_pos : 0 < eLpNorm g (ENNReal.ofReal pstar) volume := by
    have hconst_pos : 0 < ENNReal.ofReal ((|g 0| / 2) ^ pstar) * volume (ball (0 : E) r) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
        (half_pos (abs_pos.mpr hg0_ne)) _)).ne'
        (measure_ball_pos (volume : Measure E) 0 hr_pos).ne'
    have hlint_pos : 0 < ∫⁻ x : E, ‖g x‖ₑ ^ pstar ∂volume := by
      refine hconst_pos.trans_le ?_
      rw [← setLIntegral_const]
      refine (setLIntegral_mono_ae (hg_cont.measurable.eNorm.pow_const pstar).aemeasurable
        (ae_of_all _ fun x hx ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
      have hgx_ge : |g 0| / 2 ≤ ‖g x‖ := by
        rw [Real.norm_eq_abs]; exact (hr_sub hx).le
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpstar_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (half_pos (abs_pos.mpr hg0_ne)).le hgx_ge hpstar_pos.le)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar_enn0 ENNReal.ofReal_ne_top
        hg_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpstar_pos.le]
    exact ENNReal.rpow_pos hlint_pos
      (by
        have hmem_pstar := memLp_fracSobolevConj_of_memWsp hp hs0 hs1 hsp hg_mem
        have hv := hmem_pstar.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar_enn0 ENNReal.ofReal_ne_top
            hg_cont.aestronglyMeasurable,
          ENNReal.toReal_ofReal hpstar_pos.le] at hv
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpstar_pos)] at hv
        exact lt_irrefl ⊤ hv)
  have heLp_toReal_pos : 0 < (eLpNorm g (ENNReal.ofReal pstar) volume).toReal :=
    ENNReal.toReal_pos heLp_pos.ne'
      (memLp_fracSobolevConj_of_memWsp hp hs0 hs1 hsp hg_mem).eLpNorm_lt_top.ne
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_fracSobolevConj_le_gagliardoSeminorm (E := E) hp hs0 hs1 hsp
  exact ⟨C, hC_pos, g, ⟨0, hg0_ne⟩, hg_mem, heLp_toReal_pos, hC hg_mem⟩

/-- Negative sharpness witness for the whole-space fractional Sobolev embedding: for `1 ≤ p`,
`0 < s`, and `s * p < Module.finrank ℝ E`, any nonzero constant function `x ↦ c` has zero
Gagliardo energy on `E`, yet has infinite `L^{p_s^*}(E)` norm and fails `MemLp` at exponent
`fracSobolevConj (Module.finrank ℝ E) s p`. -/
theorem gagliardoEnergy_const_univ_eq_zero_and_not_memLp_fracSobolevConj
    {p s c : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hsp : s * p < Module.finrank ℝ E) (hc : c ≠ 0) :
    gagliardoEnergy p s Set.univ (fun _ : E ↦ c) = 0 ∧
      ¬ MemLp (fun _ : E ↦ c)
          (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume ∧
      eLpNorm (fun _ : E ↦ c)
          (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ E) s p)) volume = ⊤ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith [mul_pos hs0 hp_pos] : (0 : ℝ) < Module.finrank ℝ E)
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  set pstar : ℝ := fracSobolevConj (Module.finrank ℝ E) s p
  have hpstar_pos : 0 < pstar := fracSobolevConj_pos hn_pos hp_pos hsp
  have hpstar_enn0 : ENNReal.ofReal pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have hμne : (volume : Measure E) ≠ 0 := NeZero.ne (volume : Measure E)
  have huniv : (volume : Measure E) Set.univ = ⊤ := by
    by_contra hne
    set M : ℝ := ((volume : Measure E) Set.univ).toReal
    have hω : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
      Metric.measureReal_ball_pos volume 0 one_pos
    set R : ℝ := max 1 ((M + 1) / (volume : Measure E).real (ball (0 : E) 1))
    have hball : (volume : Measure E).real (ball (0 : E) R) ≤ M :=
      ENNReal.toReal_mono hne (measure_mono (Set.subset_univ _))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hpow_ge : R ≤ R ^ Module.finrank ℝ E := by
      have h := pow_le_pow_right₀ hR1 hn_pos
      simpa only [pow_one] using h
    have hcalc : M + 1 ≤ (volume : Measure E).real (ball (0 : E) R) := by
      rw [measureReal_def, Measure.addHaar_ball volume (0 : E) (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
      calc M + 1 = ((M + 1) / (volume : Measure E).real (ball (0 : E) 1)) *
            (volume : Measure E).real (ball (0 : E) 1) := by field_simp [hω.ne']
        _ ≤ R * (volume : Measure E).real (ball (0 : E) 1) := by
            gcongr; exact le_max_right _ _
        _ ≤ R ^ Module.finrank ℝ E * (volume : Measure E).real (ball (0 : E) 1) := by gcongr
    linarith
  have heLp_top : eLpNorm (fun _ : E ↦ c) (ENNReal.ofReal pstar) volume = ⊤ := by
    rw [eLpNorm_const c hpstar_enn0 hμne, huniv,
      ENNReal.top_rpow_of_pos (by rw [ENNReal.toReal_ofReal hpstar_pos.le]; positivity),
      ENNReal.mul_top (by simp [hc])]
  refine ⟨gagliardoEnergy_const hp_pos s Set.univ c, fun hmem ↦ ?_, heLp_top⟩
  have hlt := hmem.eLpNorm_lt_top
  rw [heLp_top] at hlt
  exact lt_irrefl ⊤ hlt

end Witnesses

end MeasureTheory
