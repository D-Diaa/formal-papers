/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalExtensionExt
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Fractional Sobolev Compact Embeddings on Bounded Lipschitz Domains

Under standard Lean axioms, this module proves continuous and compact Rellich--Kondrachov and Morrey
embeddings `W^{s,p}(Ω) →L[ℝ] L^q(Ω)` on bounded Lipschitz domains in `WithLp 2 (ℝ × E₀)` and
`EuclideanSpace ℝ (Fin d)` across the full subcritical-gain regime
`1 / p < 1 / q + s / dim E` for `1 ≤ p < ∞`, `0 < s < 1`, and `1 ≤ q ≤ ∞` (including `q = ∞`
when `s p > dim E`), together with a concrete `B(0, 1) ⊆ ℝ³` witness and a whole-space
non-compactness sharpness witness.

## Main declarations

* `MeasureTheory.exists_wspCompactEmbeddingCLM_of_isLipschitzDomainWith`,
  `MeasureTheory.exists_wspCompactEmbeddingCLM_of_isBoundedLipschitzDomain`: subcritical-gain
  continuous and compact embeddings `W^{s,p}(Ω) →L[ℝ] L^q(Ω)` for `1 ≤ q ≤ ∞`.
* `MeasureTheory.exists_wspCompactEmbeddingCLM_ball3`,
  `MeasureTheory.exists_bounded_not_totallyBounded_wspSpace_univ_real`: concrete unit-ball compact
  embedding witness in `ℝ³` and whole-line translation non-compactness sharpness witness.
-/

@[expose] public noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Subcritical-Gain Continuous & Compact Embeddings `W^{s,p}(Ω) →L[ℝ] L^q(Ω)` -/

section CompactEmbedding

local instance instFactOneLeOfRealFle {p : ℝ} [Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out⟩

section WholeSpaceEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem addHaar_ball_pos_and_ne_top {r : ℝ} (hr : 0 < r) :
    (volume : Measure E) (ball (0 : E) r) ≠ 0 ∧ (volume : Measure E) (ball (0 : E) r) ≠ ⊤ :=
  ⟨(measure_ball_pos volume 0 hr).ne', measure_ball_lt_top.ne⟩

private theorem wsp_enorm_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  refine (ENNReal.rpow_le_rpow ((eNorm_add_le a b).trans ((add_le_add (le_max_left _ _)
    (le_max_right _ _)).trans_eq (two_mul _).symm)) hp).trans
    ((ENNReal.mul_rpow_of_nonneg _ _ hp).trans_le ?_)
  rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
    exact mul_le_mul_right (by first | exact le_add_self | exact le_self_add) _

/-- Whole-space `L^p` translation modulus bound controlled by the Gagliardo seminorm. -/
private theorem eLpNorm_add_sub_le_gagliardoSeminorm {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s)
    (v : WspSpace p s (Set.univ : Set E)) (h : E) :
    eLpNorm (fun x ↦ v (x + h) - v x) (ENNReal.ofReal p) volume ≤
      ((2 : ℝ≥0∞) ^ (p + 1) * ((volume : Measure E) (ball (0 : E) 1))⁻¹ *
        (2 : ℝ≥0∞) ^ ((Module.finrank ℝ E : ℝ) + p * s)) ^ (1 / p) *
        ENNReal.ofReal (‖h‖ ^ s) *
          ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ v) := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  by_cases hh : h = 0
  · subst hh; simp
  set r : ℝ := ‖h‖; have hr : 0 < r := norm_pos_iff.mpr hh
  let N : ℝ := (Module.finrank ℝ E : ℝ); have hNps : 0 < N + p * s := by positivity
  obtain ⟨w, hwm, hweq⟩ : ∃ w : E → ℝ, Measurable w ∧ (v : E → ℝ) =ᵐ[volume] w :=
    ⟨_, (Lp.aestronglyMeasurable v.toLp).stronglyMeasurable_mk.measurable,
      by simpa [Measure.restrict_univ] using (Lp.aestronglyMeasurable v.toLp).ae_eq_mk⟩
  have hsub_ae : (fun x ↦ v (x + h) - v x) =ᵐ[volume] fun x ↦ w (x + h) - w x :=
    ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hweq).sub hweq
  rw [eLpNorm_congr_ae hsub_ae,
    TauCeti.gagliardoSeminorm_congr_ae (by simpa [Measure.restrict_univ] using hweq),
    TauCeti.gagliardoSeminorm_def, TauCeti.gagliardoEnergy_def, Measure.restrict_univ]
  have hdiff_m : Measurable fun x ↦ w (x + h) - w x :=
    (hwm.comp (measurable_id.add_const h)).sub hwm
  have hK_m : Measurable fun z : E × E ↦ ‖w z.1 - w z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (N + p * s) :=
    ((((hwm.comp measurable_fst).sub (hwm.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hvol_r : (volume : Measure E) (ball (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) :=
    Measure.addHaar_ball_of_pos volume (0 : E) hr
  have ⟨hVr0, hVrt⟩ := addHaar_ball_pos_and_ne_top (E := E) hr
  have ⟨hV10, hV1t⟩ := addHaar_ball_pos_and_ne_top (E := E) one_pos
  have h2r_pow : ENNReal.ofReal (2 * r) ^ (N + p * s) =
      (2 : ℝ≥0∞) ^ (N + p * s) * ENNReal.ofReal r ^ (N + p * s) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hNps.le,
      ENNReal.ofReal_ofNat]
  have hpt (x : E) : ‖w (x + h) - w x‖ₑ ^ p ≤
      (volume (ball (0 : E) r))⁻¹ * ((2 : ℝ≥0∞) ^ p * ENNReal.ofReal (2 * r) ^ (N + p * s)) *
        ((∫⁻ z, ‖w (x + h) - w z‖ₑ ^ p / ‖(x + h) - z‖ₑ ^ (N + p * s) ∂volume) +
          ∫⁻ z, ‖w z - w x‖ₑ ^ p / ‖z - x‖ₑ ^ (N + p * s) ∂volume) := by
    have havg : ‖w (x + h) - w x‖ₑ ^ p =
        (volume (ball (0 : E) r))⁻¹ * ∫⁻ _z in ball x r, ‖w (x + h) - w x‖ₑ ^ p ∂volume := by
      rw [setLIntegral_const, Measure.addHaar_ball_center volume x r,
        mul_comm _ (volume (ball (0 : E) r)), ← mul_assoc, ENNReal.inv_mul_cancel hVr0 hVrt,
        one_mul]
    rw [havg, mul_assoc]; gcongr
    have hball_le : ∫⁻ _z in ball x r, ‖w (x + h) - w x‖ₑ ^ p ∂volume ≤
        ∫⁻ z in ball x r, ((2 : ℝ≥0∞) ^ p * ENNReal.ofReal (2 * r) ^ (N + p * s)) *
          (‖w (x + h) - w z‖ₑ ^ p / ‖(x + h) - z‖ₑ ^ (N + p * s) +
            ‖w z - w x‖ₑ ^ p / ‖z - x‖ₑ ^ (N + p * s)) ∂volume := by
      refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
      have hzx : ‖z - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
      have hxhz : ‖(x + h) - z‖ < 2 * r := by
        calc ‖(x + h) - z‖ = ‖h - (z - x)‖ := by congr 1; abel
          _ ≤ ‖h‖ + ‖z - x‖ := norm_sub_le _ _
          _ < 2 * r := by linarith
      have hterm {a b : E} (hab : ‖a - b‖ < 2 * r) :
          ‖w a - w b‖ₑ ^ p ≤
            ENNReal.ofReal (2 * r) ^ (N + p * s) *
              (‖w a - w b‖ₑ ^ p / ‖a - b‖ₑ ^ (N + p * s)) := by
        by_cases h0 : a = b
        · subst h0; simp [ENNReal.zero_rpow_of_pos hp0]
        · have hne0 : ‖a - b‖ₑ ^ (N + p * s) ≠ 0 :=
            (ENNReal.rpow_pos (by simp [sub_eq_zero, h0]) eNorm_lt_top.ne).ne'
          have htop := ENNReal.rpow_ne_top_of_nonneg hNps.le (eNorm_lt_top (x := a - b)).ne
          have hle : ‖a - b‖ₑ ^ (N + p * s) ≤ ENNReal.ofReal (2 * r) ^ (N + p * s) :=
            ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hab.le)
              hNps.le
          calc ‖w a - w b‖ₑ ^ p = ‖a - b‖ₑ ^ (N + p * s) *
                (‖w a - w b‖ₑ ^ p / ‖a - b‖ₑ ^ (N + p * s)) := by
                rw [mul_div_assoc', mul_comm, ENNReal.mul_div_cancel_right hne0 htop]
            _ ≤ _ := by gcongr
      rw [show w (x + h) - w x = (w (x + h) - w z) + (w z - w x) by ring]
      refine (wsp_enorm_add_rpow_le hp0.le _ _).trans ?_
      rw [mul_assoc]; gcongr; rw [mul_add]
      exact add_le_add (hterm hxhz) (hterm (by linarith))
    have hc_top : (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (2 * r) ^ (N + p * s) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hNps.le ENNReal.ofReal_ne_top)
    refine hball_le.trans ((lintegral_const_mul' _ _ hc_top).trans_le ?_)
    gcongr
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    exact lintegral_add_left (hK_m.comp (measurable_const.prodMk measurable_id)) _
  set C_f : ℝ≥0∞ := (volume (ball (0 : E) r))⁻¹ *
    ((2 : ℝ≥0∞) ^ p * ENNReal.ofReal (2 * r) ^ (N + p * s))
  have hCf_top : C_f ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hVr0)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hNps.le ENNReal.ofReal_ne_top))
  have hint_main : ∫⁻ x, ‖w (x + h) - w x‖ₑ ^ p ∂volume ≤
      2 * C_f * ∫⁻ x, ∫⁻ y, ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume := by
    have hm1 : Measurable fun x ↦
        ∫⁻ z, ‖w (x + h) - w z‖ₑ ^ p / ‖(x + h) - z‖ₑ ^ (N + p * s) ∂volume :=
      (hK_m.lintegral_prod_right' (ν := volume)).comp (measurable_id.add_const h)
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_const_mul' _ _ hCf_top, lintegral_add_left hm1]
    have hshift :
        ∫⁻ x, ∫⁻ z, ‖w (x + h) - w z‖ₑ ^ p / ‖(x + h) - z‖ₑ ^ (N + p * s) ∂volume ∂volume =
          ∫⁻ x, ∫⁻ z, ‖w x - w z‖ₑ ^ p / ‖x - z‖ₑ ^ (N + p * s) ∂volume ∂volume :=
      lintegral_add_right_eq_self
        (fun x ↦ ∫⁻ z, ‖w x - w z‖ₑ ^ p / ‖x - z‖ₑ ^ (N + p * s) ∂volume) h
    have hsymm : ∫⁻ x, ∫⁻ z, ‖w z - w x‖ₑ ^ p / ‖z - x‖ₑ ^ (N + p * s) ∂volume ∂volume =
        ∫⁻ x, ∫⁻ z, ‖w x - w z‖ₑ ^ p / ‖x - z‖ₑ ^ (N + p * s) ∂volume ∂volume :=
      lintegral_lintegral_swap (f := fun x z ↦ ‖w z - w x‖ₑ ^ p / ‖z - x‖ₑ ^ (N + p * s))
        (hK_m.comp measurable_swap).aemeasurable
    rw [hshift, hsymm, ← two_mul, ← mul_assoc, mul_comm C_f 2]
  have h2Cf : 2 * C_f = (2 : ℝ≥0∞) ^ (p + 1) * (volume (ball (0 : E) 1))⁻¹ *
      (2 : ℝ≥0∞) ^ (N + p * s) * ENNReal.ofReal (r ^ s) ^ p := by
    dsimp only [C_f]
    rw [hvol_r, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne')
        (Or.inl ENNReal.ofReal_ne_top), h2r_pow, ENNReal.ofReal_pow hr.le,
      ← ENNReal.rpow_natCast, show ((Module.finrank ℝ E : ℝ)) = N from rfl,
      ENNReal.rpow_add N (p * s) (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.rpow_mul, mul_comm s p]
    have hrinv : (ENNReal.ofReal r ^ N)⁻¹ * ENNReal.ofReal r ^ N = 1 :=
      ENNReal.inv_mul_cancel
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.ofReal_ne_top)
    have h2add : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ p = (2 : ℝ≥0∞) ^ (p + 1) := by
      nth_rw 1 [← ENNReal.rpow_one (2 : ℝ≥0∞)]
      rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, add_comm]
    calc (2 : ℝ≥0∞) * ((ENNReal.ofReal r ^ N)⁻¹ * (volume (ball (0 : E) 1))⁻¹ *
          ((2 : ℝ≥0∞) ^ p * ((2 : ℝ≥0∞) ^ (N + p * s) *
            (ENNReal.ofReal r ^ N * ENNReal.ofReal r ^ (p * s)))))
        = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ p) * (volume (ball (0 : E) 1))⁻¹ *
            (2 : ℝ≥0∞) ^ (N + p * s) *
            (((ENNReal.ofReal r ^ N)⁻¹ * ENNReal.ofReal r ^ N) * ENNReal.ofReal r ^ (p * s)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by rw [h2add, hrinv, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    hdiff_m.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow (hint_main.trans_eq (by rw [h2Cf]))
    (one_div_nonneg.mpr hp0.le)).trans_eq ?_
  have hv_ne : ∫⁻ x, ∫⁻ y, ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume ≠ ⊤ := by
    have h := v.gagliardoEnergy_ne_top
    rwa [TauCeti.gagliardoEnergy_congr_ae (by simpa [Measure.restrict_univ] using hweq),
      TauCeti.gagliardoEnergy_def, Measure.restrict_univ] at h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hp0.le),
    ENNReal.ofReal_toReal hv_ne]

/-- Campanato pointwise `L^∞` bound on dyadic ball-average increments `A_{b/2} v - A_b v`. -/
private theorem enorm_ballAverage_half_sub_le {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s)
    (v : WspSpace p s (Set.univ : Set E)) {b : ℝ} (hb : 0 < b) (x : E) :
    ‖TauCeti.ballAverage volume (b / 2) (v : E → ℝ) x -
        TauCeti.ballAverage volume b (v : E → ℝ) x‖ₑ ≤
      ((2 : ℝ≥0∞) ^ (Module.finrank ℝ E) *
        (((volume : Measure E) (ball (0 : E) 1))⁻¹ ^ (2 : ℝ) *
          (2 : ℝ≥0∞) ^ ((Module.finrank ℝ E : ℝ) + p * s)) ^ (1 / p)) *
        ENNReal.ofReal (b ^ (s - (Module.finrank ℝ E : ℝ) / p)) *
          ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ v) := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  let N : ℝ := (Module.finrank ℝ E : ℝ); have hNps : 0 < N + p * s := by positivity
  have hsub : ball x (b / 2) ⊆ ball x b := ball_subset_ball (by linarith)
  have ⟨hVb0, hVbt⟩ := addHaar_ball_pos_and_ne_top (E := E) hb
  have ⟨hV10, hV1t⟩ := addHaar_ball_pos_and_ne_top (E := E) one_pos
  have hVb2_0 : (volume : Measure E) (ball x (b / 2)) ≠ 0 :=
    (measure_ball_pos volume x (half_pos hb)).ne'
  have hVbx_t : (volume : Measure E) (ball x b) ≠ ⊤ := measure_ball_lt_top.ne
  have hv_asm : AEStronglyMeasurable (v : E → ℝ) volume := by
    simpa [Measure.restrict_univ] using Lp.aestronglyMeasurable v.toLp
  have hratio : (volume : Measure E) (ball x b) / volume (ball x (b / 2)) =
      (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) := by
    rw [Measure.addHaar_ball_center volume x b, Measure.addHaar_ball_center volume x (b / 2),
      Measure.addHaar_ball_of_pos volume (0 : E) hb,
      Measure.addHaar_ball_of_pos volume (0 : E) (half_pos hb),
      ENNReal.mul_div_mul_right _ _ hV10 hV1t, div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos zero_lt_two _), ENNReal.div_eq_inv_mul,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos zero_lt_two _)).ne'),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hb _)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  have hstep1 : ‖TauCeti.ballAverage volume (b / 2) (v : E → ℝ) x -
        TauCeti.ballAverage volume b (v : E → ℝ) x‖ₑ ≤
      (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) *
        ⨍⁻ y in ball x b, ⨍⁻ z in ball x b, ‖v y - v z‖ₑ ∂volume ∂volume := by
    rw [TauCeti.ballAverage_apply, TauCeti.ballAverage_apply, ← hratio]
    refine (TauCeti.enorm_setAverage_sub_le_of_subset hsub hVb2_0 hVbx_t
      (hv_asm.mono_measure Measure.restrict_le_self) _).trans ?_
    exact mul_le_mul_right (TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage
      (hv_asm.mono_measure Measure.restrict_le_self)) _
  have hstep2 : (⨍⁻ y in ball x b, ⨍⁻ z in ball x b, ‖v y - v z‖ₑ ∂volume ∂volume) ^ p ≤
      ((volume (ball (0 : E) b))⁻¹ ^ (2 : ℝ) * ENNReal.ofReal (2 * b) ^ (N + p * s)) *
        TauCeti.gagliardoEnergy p s Set.univ v := by
    refine (TauCeti.rpow_laverage_le_laverage_rpow hp1).trans ?_
    refine (setLAverage_mono_ae _ (ae_of_all _ fun y ↦
      TauCeti.rpow_laverage_le_laverage_rpow hp1)).trans ?_
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, Measure.addHaar_ball_center volume x b]
    simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul, Measure.addHaar_ball_center volume x b]
    have hge_univ : TauCeti.gagliardoEnergy p s Set.univ v =
        ∫⁻ y, ∫⁻ z, ‖v y - v z‖ₑ ^ p / ‖y - z‖ₑ ^ (N + p * s) ∂volume ∂volume := by
      simp [TauCeti.gagliardoEnergy_def, Measure.restrict_univ, N]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hVb0), ← mul_assoc,
      ← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hge_univ, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (setLIntegral_mono' measurableSet_ball fun y hy ↦
      setLIntegral_mono' measurableSet_ball
        (g := fun z ↦ ENNReal.ofReal (2 * b) ^ (N + p * s) *
          (‖v y - v z‖ₑ ^ p / ‖y - z‖ₑ ^ (N + p * s))) fun z hz ↦ ?_).trans ?_
    · by_cases hyz : y = z
      · subst hyz; simp [ENNReal.zero_rpow_of_pos hp0]
      · have hdist : ‖y - z‖ ≤ 2 * b := by
          have h1 : ‖y - x‖ < b := by simpa [mem_ball, dist_eq_norm] using hy
          have h2 : ‖z - x‖ < b := by simpa [mem_ball, dist_eq_norm] using hz
          calc ‖y - z‖ = ‖(y - x) - (z - x)‖ := by congr 1; abel
            _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
            _ ≤ 2 * b := by linarith
        have hne0 : ‖y - z‖ₑ ^ (N + p * s) ≠ 0 :=
          (ENNReal.rpow_pos (by simp [sub_eq_zero, hyz]) eNorm_lt_top.ne).ne'
        have htop := ENNReal.rpow_ne_top_of_nonneg hNps.le (eNorm_lt_top (x := y - z)).ne
        calc ‖v y - v z‖ₑ ^ p = ‖y - z‖ₑ ^ (N + p * s) *
              (‖v y - v z‖ₑ ^ p / ‖y - z‖ₑ ^ (N + p * s)) := by
              rw [mul_div_assoc', mul_comm, ENNReal.mul_div_cancel_right hne0 htop]
          _ ≤ _ := by
              gcongr
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hdist
    · have h2bt : ENNReal.ofReal (2 * b) ^ (N + p * s) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hNps.le ENNReal.ofReal_ne_top
      simp_rw [lintegral_const_mul' _ _ h2bt]
      exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
        (lintegral_mono fun y ↦ setLIntegral_le_lintegral _ _)) _
  have hroot : ⨍⁻ y in ball x b, ⨍⁻ z in ball x b, ‖v y - v z‖ₑ ∂volume ∂volume ≤
      (((volume (ball (0 : E) 1))⁻¹ ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (N + p * s)) ^ (1 / p)) *
        ENNReal.ofReal (b ^ (s - N / p)) *
          ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ v) := by
    have hpow := ENNReal.rpow_le_rpow hstep2 (one_div_nonneg.mpr hp0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)] at hpow
    refine hpow.trans_eq ?_
    have hfac : (volume (ball (0 : E) b))⁻¹ ^ (2 : ℝ) * ENNReal.ofReal (2 * b) ^ (N + p * s) =
        ((volume (ball (0 : E) 1))⁻¹ ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (N + p * s)) *
          ENNReal.ofReal (b ^ (p * s - N)) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : E) hb,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hb _)).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hNps.le,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hb.le, ← ENNReal.rpow_natCast,
        show ((Module.finrank ℝ E : ℝ)) = N from rfl,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul,
        ← ENNReal.ofReal_rpow_of_pos hb, show N * -2 = -(N * 2) by ring]
      have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
      have hcomb : ENNReal.ofReal b ^ (-(N * 2)) * ENNReal.ofReal b ^ (N + p * s) =
          ENNReal.ofReal b ^ (p * s - N) := by
        rw [← ENNReal.rpow_add _ _ hb0 ENNReal.ofReal_ne_top]; congr 1; ring
      calc ENNReal.ofReal b ^ (-(N * 2)) * (volume (ball (0 : E) 1))⁻¹ ^ (2 : ℝ) *
            ((2 : ℝ≥0∞) ^ (N + p * s) * ENNReal.ofReal b ^ (N + p * s))
          = ((volume (ball (0 : E) 1))⁻¹ ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (N + p * s)) *
              (ENNReal.ofReal b ^ (-(N * 2)) * ENNReal.ofReal b ^ (N + p * s)) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = _ := by rw [hcomb]
    rw [hfac, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hb _),
      ← Real.rpow_mul hb.le, show (p * s - N) * (1 / p) = s - N / p by field_simp,
      TauCeti.gagliardoSeminorm_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hp0.le),
      ENNReal.ofReal_toReal v.gagliardoEnergy_ne_top]
  exact hstep1.trans ((mul_le_mul_right hroot _).trans_eq
    (by dsimp only [N]; rw [← mul_assoc, ← mul_assoc]))

end WholeSpaceEstimates

section CompactnessCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
private theorem memLp_ballAverage_restrict {Ω : Set E} (hΩ_lt : (volume : Measure E) Ω < ⊤)
    {p s : ℝ} [Fact (1 ≤ p)] {q : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (v : WspSpace p s (Set.univ : Set E)) :
    MemLp (TauCeti.ballAverage volume r (v : E → ℝ)) q (volume.restrict Ω) := by
  have hofp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hv_lp : MemLp (v : E → ℝ) (ENNReal.ofReal p) volume := by
    simpa [Measure.restrict_univ] using Lp.memLp v.toLp
  have hcont := TauCeti.continuous_ballAverage (r := r) hofp_ge1 ENNReal.ofReal_ne_top hv_lp
  have ⟨hVr0, hVrt⟩ := addHaar_ball_pos_and_ne_top (E := E) hr
  set B_v : ℝ≥0∞ := volume (ball (0 : E) r) ^ (-(ENNReal.ofReal p).toReal⁻¹) *
    eLpNorm (v : E → ℝ) (ENNReal.ofReal p) volume
  have hBv_ne : B_v ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero hVr0 hVrt) hv_lp.eLpNorm_lt_top.ne
  have hle : eLpNorm (TauCeti.ballAverage volume r (v : E → ℝ)) q (volume.restrict Ω) ≤
      (volume.restrict Ω Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal B_v.toReal :=
    eLpNorm_le_of_ae_bound hcont.aestronglyMeasurable <| ae_of_all _ fun x ↦ by
      simpa [toReal_eNorm] using ENNReal.toReal_mono hBv_ne
        (TauCeti.enorm_ballAverage_le (mu := volume) (r := r) hofp_ge1 ENNReal.ofReal_ne_top x)
  refine memLp_iff.mpr (hle.trans_lt (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top))
  rw [Measure.restrict_apply_univ]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hΩ_lt.ne

omit [Nontrivial E] in
private def ballAverageRestrictCLM {Ω : Set E} (hΩ_lt : (volume : Measure E) Ω < ⊤)
    {p s : ℝ} [Fact (1 ≤ p)] (Ext : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set E))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (r : ℝ) (hr : 0 < r) :
    WspSpace p s Ω →L[ℝ] Lp ℝ q (volume.restrict Ω) :=
  let hofp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  let Lr : WspSpace p s Ω →ₗ[ℝ] Lp ℝ q (volume.restrict Ω) :=
    { toFun := fun u ↦ (memLp_ballAverage_restrict hΩ_lt hr (Ext u)).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        have hu_lp : MemLp (Ext u : E → ℝ) (ENNReal.ofReal p) volume := by
          simpa [Measure.restrict_univ] using Lp.memLp (Ext u).toLp
        have hv_lp : MemLp (Ext v : E → ℝ) (ENNReal.ofReal p) volume := by
          simpa [Measure.restrict_univ] using Lp.memLp (Ext v).toLp
        have hadd : (Ext (u + v) : E → ℝ) =ᵐ[volume] (Ext u : E → ℝ) + (Ext v : E → ℝ) := by
          rw [map_add]; simpa [Measure.restrict_univ] using WspSpace.coeFn_add (Ext u) (Ext v)
        filter_upwards [MemLp.coeFn_toLp (memLp_ballAverage_restrict hΩ_lt hr (Ext (u + v))),
          Lp.coeFn_add ((memLp_ballAverage_restrict hΩ_lt hr (Ext u)).toLp _)
            ((memLp_ballAverage_restrict hΩ_lt hr (Ext v)).toLp _),
          MemLp.coeFn_toLp (memLp_ballAverage_restrict hΩ_lt hr (Ext u)),
          MemLp.coeFn_toLp (memLp_ballAverage_restrict hΩ_lt hr (Ext v))] with x h1 h2 hu hv
        rw [h1, h2, Pi.add_apply, hu, hv, TauCeti.ballAverage_congr_ae hadd]
        have : IsFiniteMeasure (volume.restrict (ball x r)) :=
          isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
        exact TauCeti.ballAverage_add ((hu_lp.restrict _).integrable hofp_ge1)
          ((hv_lp.restrict _).integrable hofp_ge1)
      map_smul' := fun c u ↦ Lp.ext <| by
        have hsm : (Ext (c • u) : E → ℝ) =ᵐ[volume] c • (Ext u : E → ℝ) := by
          rw [map_smul]; simpa [Measure.restrict_univ] using WspSpace.coeFn_smul c (Ext u)
        filter_upwards [MemLp.coeFn_toLp (memLp_ballAverage_restrict hΩ_lt hr (Ext (c • u))),
          Lp.coeFn_smul c ((memLp_ballAverage_restrict hΩ_lt hr (Ext u)).toLp _),
          MemLp.coeFn_toLp (memLp_ballAverage_restrict hΩ_lt hr (Ext u))] with x h1 h2 hu
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, hu, TauCeti.ballAverage_congr_ae hsm]
        exact TauCeti.ballAverage_smul c x }
  let C_r : ℝ := (((volume : Measure E) Ω ^ q.toReal⁻¹) *
    (volume (ball (0 : E) r) ^ (-(ENNReal.ofReal p).toReal⁻¹))).toReal * ‖Ext‖
  Lr.mkContinuous C_r fun u ↦ by
    have ⟨hVr0, hVrt⟩ := addHaar_ball_pos_and_ne_top (E := E) hr
    have hv_lp : MemLp (Ext u : E → ℝ) (ENNReal.ofReal p) volume := by
      simpa [Measure.restrict_univ] using Lp.memLp (Ext u).toLp
    have hcont := TauCeti.continuous_ballAverage (r := r) hofp_ge1 ENNReal.ofReal_ne_top hv_lp
    have hfac_ne : volume (ball (0 : E) r) ^ (-(ENNReal.ofReal p).toReal⁻¹) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero hVr0 hVrt
    have hvol_ne : (volume : Measure E) Ω ^ q.toReal⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hΩ_lt.ne
    have hle := eLpNorm_le_of_ae_bound (p := q) (μ := volume.restrict Ω)
      hcont.aestronglyMeasurable (C := (volume (ball (0 : E) r) ^ (-(ENNReal.ofReal p).toReal⁻¹) *
        eLpNorm (Ext u : E → ℝ) (ENNReal.ofReal p) volume).toReal) <| ae_of_all _ fun x ↦ by
        simpa [toReal_eNorm] using ENNReal.toReal_mono
          (ENNReal.mul_ne_top hfac_ne hv_lp.eLpNorm_lt_top.ne)
          (TauCeti.enorm_ballAverage_le (mu := volume) (r := r) hofp_ge1 ENNReal.ofReal_ne_top x)
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top hfac_ne hv_lp.eLpNorm_lt_top.ne), ← mul_assoc] at hle
    have hto : ‖Lr u‖ ≤ (((volume : Measure E) Ω ^ q.toReal⁻¹) *
        volume (ball (0 : E) r) ^ (-(ENNReal.ofReal p).toReal⁻¹)).toReal *
        ‖(Ext u).toLp‖ := by
      rw [show Lr u = (memLp_ballAverage_restrict hΩ_lt hr (Ext u)).toLp _ from rfl, Lp.norm_toLp]
      have heq_lp :
          (eLpNorm (Ext u : E → ℝ) (ENNReal.ofReal p) volume).toReal = ‖(Ext u).toLp‖ := by
        simp [Lp.norm_def, Measure.restrict_univ]
      rw [← heq_lp, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hvol_ne hfac_ne)
        hv_lp.eLpNorm_lt_top.ne) hle
    exact hto.trans <| (mul_le_mul_of_nonneg_left
      ((WspSpace.norm_toLp_le (Ext u)).trans (Ext.le_opNorm u)) ENNReal.toReal_nonneg).trans_eq
      (by dsimp only [C_r]; ring)

omit [Nontrivial E] in
private theorem ballAverageRestrictCLM_coeFn {Ω : Set E} (hΩ_lt : (volume : Measure E) Ω < ⊤)
    {p s : ℝ} [Fact (1 ≤ p)] (Ext : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set E))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (r : ℝ) (hr : 0 < r) (u : WspSpace p s Ω) :
    (ballAverageRestrictCLM (q := q) hΩ_lt Ext r hr u : E → ℝ) =ᵐ[volume.restrict Ω]
      TauCeti.ballAverage volume r (Ext u : E → ℝ) :=
  MemLp.coeFn_toLp (memLp_ballAverage_restrict hΩ_lt hr (Ext u))

omit [Nontrivial E] in
private theorem isCompactOperator_ballAverageRestrictCLM {Ω : Set E} (hb : Bornology.IsBounded Ω)
    (hΩ_lt : (volume : Measure E) Ω < ⊤) {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s)
    (Ext : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set E))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (r : ℝ) (hr : 0 < r) :
    IsCompactOperator (ballAverageRestrictCLM (q := q) hΩ_lt Ext r hr) := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hofp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  let N : ℝ := (Module.finrank ℝ E : ℝ)
  have ⟨hV10, _⟩ := addHaar_ball_pos_and_ne_top (E := E) one_pos
  have ⟨hVr0, hVrt⟩ := addHaar_ball_pos_and_ne_top (E := E) hr
  set C_tr : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (p + 1) * ((volume : Measure E) (ball (0 : E) 1))⁻¹ *
    (2 : ℝ≥0∞) ^ (N + p * s)) ^ (1 / p)
  have hCtr_ne : C_tr ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) <|
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr hV10))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
  let A_r := ballAverageRestrictCLM (q := q) hΩ_lt Ext r hr
  change IsCompactOperator (A_r : WspSpace p s Ω →ₗ[ℝ] Lp ℝ q (volume.restrict Ω))
  rw [isCompactOperator_iff_totallyBounded_image_closedBall
    (A_r : WspSpace p s Ω →ₗ[ℝ] Lp ℝ q (volume.restrict Ω)) zero_lt_one, Metric.totallyBounded_iff]
  intro ε hε
  have hvol_ne : (volume : Measure E) Ω ^ q.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hΩ_lt.ne
  obtain ⟨η, hη, hη_le⟩ : ∃ η : ℝ, 0 < η ∧
      (volume : Measure E) Ω ^ q.toReal⁻¹ * ENNReal.ofReal η ≤ ENNReal.ofReal (ε / 2) := by
    obtain ⟨η, hη, hmul⟩ := ENNReal.exists_nnreal_pos_mul_lt hvol_ne
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    exact ⟨η, NNReal.coe_pos.mpr hη, by rw [mul_comm, ENNReal.ofReal_coe_nnreal]; exact hmul.le⟩
  let S_ball := Metric.closedBall (0 : WspSpace p s Ω) 1
  have htrans : ∀ c : ℝ≥0∞, 0 < c → ∃ δ₀ > 0, ∀ u : S_ball, ∀ h : E, ‖h‖ < δ₀ →
      eLpNorm (fun x ↦ (Ext u.1 : E → ℝ) (x + h) - (Ext u.1 : E → ℝ) x)
        (ENNReal.ofReal p) volume ≤ c := by
    intro c hc
    obtain ⟨α, hα, hα_mul⟩ := ENNReal.exists_nnreal_pos_mul_lt
      (ENNReal.mul_ne_top hCtr_ne ENNReal.ofReal_ne_top) hc.ne'
    refine ⟨((α : ℝ)) ^ s⁻¹, Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hα) _, fun u h hh ↦ ?_⟩
    have hu1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    have hsemi : TauCeti.gagliardoSeminorm p s Set.univ (Ext u.1) ≤ ‖Ext‖ :=
      (WspSpace.gagliardoSeminorm_le_norm (Ext u.1)).trans
        ((Ext.le_opNorm u.1).trans (mul_le_of_le_one_right (norm_nonneg Ext) hu1))
    have hhs : ‖h‖ ^ s ≤ (α : ℝ) :=
      (Real.rpow_le_rpow (norm_nonneg h) hh.le hs0.le).trans_eq
        (by rw [← Real.rpow_mul (NNReal.coe_nonneg α), inv_mul_cancel₀ hs0.ne', Real.rpow_one])
    refine (eLpNorm_add_sub_le_gagliardoSeminorm hs0 (Ext u.1) h).trans ?_
    calc C_tr * ENNReal.ofReal (‖h‖ ^ s) *
          ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u.1))
        ≤ C_tr * ENNReal.ofReal (α : ℝ) * ENNReal.ofReal ‖Ext‖ :=
          mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hhs) _)
            (ENNReal.ofReal_le_ofReal hsemi)
      _ = (α : ℝ≥0∞) * (C_tr * ENNReal.ofReal ‖Ext‖) := by
          rw [ENNReal.ofReal_coe_nnreal]; simp only [mul_left_comm, mul_comm]
      _ ≤ c := hα_mul.le
  have hequi := TauCeti.uniformEquicontinuous_ballAverage (mu := volume) (r := r)
    (u := fun u : S_ball ↦ (Ext u.1 : E → ℝ)) hofp_ge1 ENNReal.ofReal_ne_top
    (fun u ↦ by simpa [Measure.restrict_univ] using Lp.memLp (Ext u.1).toLp) htrans
  set B_r : ℝ≥0∞ :=
    volume (ball (0 : E) r) ^ (-(ENNReal.ofReal p).toReal⁻¹) * ENNReal.ofReal ‖Ext‖
  have hBr_ne : B_r ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero hVr0 hVrt) ENNReal.ofReal_ne_top
  have hpt_bdd (u : S_ball) (x : E) :
      TauCeti.ballAverage volume r (Ext u.1 : E → ℝ) x ∈ closedBall (0 : ℝ) B_r.toReal := by
    rw [mem_closedBall, dist_zero_right]
    have hu1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    have hlp_le : eLpNorm (Ext u.1 : E → ℝ) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ‖Ext‖ := by
      have hnorm : ‖(Ext u.1).toLp‖ ≤ ‖Ext‖ :=
        (WspSpace.norm_toLp_le (Ext u.1)).trans
          ((Ext.le_opNorm u.1).trans (mul_le_of_le_one_right (norm_nonneg Ext) hu1))
      have heq : eLpNorm (Ext u.1 : E → ℝ) (ENNReal.ofReal p) volume = ‖(Ext u.1).toLp‖ₑ := by
        simp [Lp.eNorm_def, Measure.restrict_univ]
      rw [heq, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
    have h1 := (TauCeti.enorm_ballAverage_le (mu := volume) (r := r) hofp_ge1
      ENNReal.ofReal_ne_top x).trans (mul_le_mul_right hlp_le _)
    simpa [toReal_eNorm] using ENNReal.toReal_mono hBr_ne h1
  obtain ⟨t, htfin, ht⟩ :=
    (hequi.equicontinuous.equicontinuousOn (closure Ω)).exists_finite_approx_of_isCompact
      (isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
      (fun x _ ↦ (isCompact_closedBall (0 : ℝ) B_r.toReal).totallyBounded.subset
        (range_subset_iff.mpr fun u ↦ hpt_bdd u x))
      (dist_mem_uniformity hη)
  refine ⟨(fun u : S_ball ↦ A_r u.1) '' t, htfin.image _, ?_⟩
  rintro _ ⟨u, huS, rfl⟩
  obtain ⟨j, hjt, hj⟩ := ht ⟨u, huS⟩
  refine mem_iUnion₂.mpr ⟨A_r j.1, ⟨j, hjt, rfl⟩, ?_⟩
  change dist (A_r u) (A_r j.1) < ε
  rw [Lp.dist_def]
  have hsub_ae : ((A_r u : E → ℝ) - (A_r j.1 : E → ℝ)) =ᵐ[volume.restrict Ω]
      fun x ↦ TauCeti.ballAverage volume r (Ext u : E → ℝ) x -
        TauCeti.ballAverage volume r (Ext j.1 : E → ℝ) x :=
    (ballAverageRestrictCLM_coeFn (q := q) hΩ_lt Ext r hr u).sub
      (ballAverageRestrictCLM_coeFn (q := q) hΩ_lt Ext r hr j.1)
  have hcont_diff : Continuous fun x ↦ TauCeti.ballAverage volume r (Ext u : E → ℝ) x -
      TauCeti.ballAverage volume r (Ext j.1 : E → ℝ) x :=
    (TauCeti.continuous_ballAverage hofp_ge1 ENNReal.ofReal_ne_top
      (by simpa [Measure.restrict_univ] using Lp.memLp (Ext u).toLp)).sub
      (TauCeti.continuous_ballAverage hofp_ge1 ENNReal.ofReal_ne_top
        (by simpa [Measure.restrict_univ] using Lp.memLp (Ext j.1).toLp))
  have hle : eLpNorm ((A_r u : E → ℝ) - (A_r j.1 : E → ℝ)) q (volume.restrict Ω) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_congr_ae hsub_ae]
    refine (eLpNorm_le_of_ae_bound hcont_diff.aestronglyMeasurable ?_).trans
      (by simpa [Measure.restrict_apply_univ] using hη_le)
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx ↦ by
        rw [← dist_eq_norm]; exact (hj x hx).le)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at htr; linarith

private theorem exists_wspCompactEmbeddingCLM_of_extension {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s)
    (Ext : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set E))
    (hExt_Ω : ∀ u : WspSpace p s Ω, (Ext u : E → ℝ) =ᵐ[volume.restrict Ω] (u : E → ℝ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : (ENNReal.ofReal p)⁻¹ < q⁻¹ + ENNReal.ofReal (s / (Module.finrank ℝ E : ℝ))) :
    ∃ Emb : WspSpace p s Ω →L[ℝ] Lp ℝ q (volume.restrict Ω),
      (∀ u : WspSpace p s Ω, (Emb u : E → ℝ) =ᵐ[volume.restrict Ω] (u : E → ℝ)) ∧
      IsCompactOperator Emb := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hΩ_lt : (volume : Measure E) Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt
      (isCompact_of_isClosed_isBounded isClosed_closure hb.closure).measure_lt_top
  have hofp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hofp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Module.finrank_pos
  have hcase_ge (q' : ℝ≥0∞) [Fact (1 ≤ q')] (hpq' : ENNReal.ofReal p ≤ q')
      (hq' : (ENNReal.ofReal p)⁻¹ < q'⁻¹ + ENNReal.ofReal (s / N)) :
      ∃ Emb : WspSpace p s Ω →L[ℝ] Lp ℝ q' (volume.restrict Ω),
        (∀ u : WspSpace p s Ω, (Emb u : E → ℝ) =ᵐ[volume.restrict Ω] (u : E → ℝ)) ∧
        IsCompactOperator Emb := by
    have hq'1 : (1 : ℝ≥0∞) ≤ q' := Fact.out
    have hq'_inv_toReal : q'⁻¹ = ENNReal.ofReal (q'.toReal⁻¹) := by
      rcases eq_or_ne q' ⊤ with rfl | htop
      · simp
      · have hpos : 0 < q'.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq'1).ne' htop
        conv_lhs => rw [← ENNReal.ofReal_toReal htop]
        rw [ENNReal.ofReal_inv_of_pos hpos]
    have hδ_pos : 0 < s - N * (p⁻¹ - q'.toReal⁻¹) := by
      rw [← ENNReal.ofReal_inv_of_pos hp0, hq'_inv_toReal,
        ← ENNReal.ofReal_add (inv_nonneg.mpr ENNReal.toReal_nonneg) (div_pos hs0 hN_pos).le,
        ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos
          (inv_nonneg.mpr ENNReal.toReal_nonneg) (div_pos hs0 hN_pos))] at hq'
      have h1 : p⁻¹ - q'.toReal⁻¹ < s / N := by linarith
      have h2 := (lt_div_iff₀ hN_pos).mp h1; nlinarith
    set δ : ℝ := s - N * (p⁻¹ - q'.toReal⁻¹)
    set θ : ℝ := 1 - p * q'.toReal⁻¹
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr ?_,
        sub_le_self 1 (mul_nonneg hp0.le (inv_nonneg.mpr ENNReal.toReal_nonneg))⟩
      rcases eq_or_ne q' ⊤ with rfl | htop
      · simp
      · have hle : p ≤ q'.toReal := by
          simpa [ENNReal.toReal_ofReal hp0.le] using ENNReal.toReal_mono htop hpq'
        exact (div_le_one (hp0.trans_le hle)).mpr hle
    have hθ_inv : q'⁻¹ = ENNReal.ofReal (1 - θ) * (ENNReal.ofReal p)⁻¹ +
        ENNReal.ofReal θ * (⊤ : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, add_zero, show 1 - θ = q'.toReal⁻¹ * p by ring,
        ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg), mul_assoc,
        ENNReal.mul_inv_cancel hofp_ne0 ENNReal.ofReal_ne_top, mul_one, ← hq'_inv_toReal]
    have hδ_eq : (1 - θ) * s + θ * (s - N / p) = δ := by dsimp only [θ, δ]; field_simp; ring
    set C_tr : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (p + 1) * ((volume : Measure E) (ball (0 : E) 1))⁻¹ *
      (2 : ℝ≥0∞) ^ (N + p * s)) ^ (1 / p)
    have ⟨hV10, _⟩ := addHaar_ball_pos_and_ne_top (E := E) one_pos
    have hCtr_ne : C_tr ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) <|
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_top.mpr hV10))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
    set C_inf : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) *
      (((volume : Measure E) (ball (0 : E) 1))⁻¹ ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (N + p * s)) ^ (1 / p)
    have hCinf_ne : C_inf ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) <|
      ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) <|
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two (ENNReal.inv_ne_top.mpr hV10))
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
    let T_seq (k : ℕ) : WspSpace p s Ω →L[ℝ] Lp ℝ q' (volume.restrict Ω) :=
      ballAverageRestrictCLM hΩ_lt Ext ((1 / 2 : ℝ) ^ k) (pow_pos (by norm_num) k)
    set C_step_e : ℝ≥0∞ := (2 * C_tr) ^ (1 - θ) * C_inf ^ θ
    have hCstep_ne : C_step_e ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ_mem.2)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hCtr_ne))
      (ENNReal.rpow_ne_top_of_nonneg hθ_mem.1 hCinf_ne)
    have hstep_norm (k : ℕ) : ‖T_seq (k + 1) - T_seq k‖ ≤
        (C_step_e.toReal * ‖Ext‖) * ((1 / 2 : ℝ) ^ δ) ^ k := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      set b : ℝ := (1 / 2 : ℝ) ^ k; have hb_pos : 0 < b := pow_pos (by norm_num) k
      have hb_half : (1 / 2 : ℝ) ^ (k + 1) = b / 2 := by rw [pow_succ]; ring
      let d_fn (x : E) : ℝ := TauCeti.ballAverage volume (b / 2) (Ext u : E → ℝ) x -
        TauCeti.ballAverage volume b (Ext u : E → ℝ) x
      have hv_lp : MemLp (Ext u : E → ℝ) (ENNReal.ofReal p) volume := by
        simpa [Measure.restrict_univ] using Lp.memLp (Ext u).toLp
      have hd_cont : Continuous d_fn :=
        (TauCeti.continuous_ballAverage hofp_ge1 ENNReal.ofReal_ne_top hv_lp).sub
          (TauCeti.continuous_ballAverage hofp_ge1 ENNReal.ofReal_ne_top hv_lp)
      have hlp_d : eLpNorm d_fn (ENNReal.ofReal p) (volume.restrict Ω) ≤
          (2 * C_tr) * ENNReal.ofReal (b ^ s) *
            ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) := by
        refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
        have h1 : eLpNorm (fun x ↦ TauCeti.ballAverage volume (b / 2) (Ext u : E → ℝ) x -
              (Ext u : E → ℝ) x) (ENNReal.ofReal p) volume ≤
            C_tr * ENNReal.ofReal (b ^ s) *
              ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) :=
          TauCeti.eLpNorm_ballAverage_sub_le hofp_ge1 ENNReal.ofReal_ne_top hv_lp (half_pos hb_pos)
            fun e he ↦ (eLpNorm_add_sub_le_gagliardoSeminorm hs0 (Ext u) e).trans <| by
              have heb : ‖e‖ ≤ b := by
                have : ‖e‖ < b / 2 := by simpa [mem_ball, dist_eq_norm] using he
                linarith
              exact mul_le_mul_left (mul_le_mul_right
                (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg e) heb hs0.le)) _) _
        have h2 : eLpNorm (fun x ↦ TauCeti.ballAverage volume b (Ext u : E → ℝ) x -
              (Ext u : E → ℝ) x) (ENNReal.ofReal p) volume ≤
            C_tr * ENNReal.ofReal (b ^ s) *
              ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) :=
          TauCeti.eLpNorm_ballAverage_sub_le hofp_ge1 ENNReal.ofReal_ne_top hv_lp hb_pos
            fun e he ↦ (eLpNorm_add_sub_le_gagliardoSeminorm hs0 (Ext u) e).trans <| by
              have heb : ‖e‖ ≤ b := (by simpa [mem_ball, dist_eq_norm] using he : ‖e‖ < b).le
              exact mul_le_mul_left (mul_le_mul_right
                (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg e) heb hs0.le)) _) _
        have hsub_eq : d_fn = (fun x ↦ TauCeti.ballAverage volume (b / 2) (Ext u : E → ℝ) x -
            (Ext u : E → ℝ) x) - (fun x ↦ TauCeti.ballAverage volume b (Ext u : E → ℝ) x -
            (Ext u : E → ℝ) x) := by ext x; dsimp only [d_fn, Pi.sub_apply]; ring
        rw [hsub_eq]
        exact (eLpNorm_sub_le hofp_ge1).trans
          ((add_le_add h1 h2).trans_eq (by rw [← two_mul, ← mul_assoc, ← mul_assoc]))
      have hinf_d : eLpNorm d_fn ⊤ (volume.restrict Ω) ≤
          C_inf * ENNReal.ofReal (b ^ (s - N / p)) *
            ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) := by
        rw [eLpNorm_exponent_top hd_cont.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_eNorm_bound <| ae_of_all _ fun x ↦
          enorm_ballAverage_half_sub_le hs0 (Ext u) hb_pos x
      have hinterp := (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := volume.restrict Ω) (f := d_fn)
        hθ_mem hθ_inv).trans (mul_le_mul' (ENNReal.rpow_le_rpow hlp_d (sub_nonneg.mpr hθ_mem.2))
          (ENNReal.rpow_le_rpow hinf_d hθ_mem.1))
      have hsemi_u := TauCeti.gagliardoSeminorm_nonneg p s Set.univ (Ext u)
      have hpow_comb : ((2 * C_tr) * ENNReal.ofReal (b ^ s) *
            ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u))) ^ (1 - θ) *
          (C_inf * ENNReal.ofReal (b ^ (s - N / p)) *
            ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u))) ^ θ =
          C_step_e * ENNReal.ofReal (((1 / 2 : ℝ) ^ δ) ^ k) *
            ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) := by
        have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_mem.2
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ h1θ,
          ENNReal.mul_rpow_of_nonneg _ _ hθ_mem.1, ENNReal.mul_rpow_of_nonneg _ _ hθ_mem.1]
        have hb_comb : ENNReal.ofReal (b ^ s) ^ (1 - θ) * ENNReal.ofReal (b ^ (s - N / p)) ^ θ =
            ENNReal.ofReal (((1 / 2 : ℝ) ^ δ) ^ k) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hb_pos _),
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hb_pos _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hb_pos.le _) _),
            ← Real.rpow_mul hb_pos.le, ← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos,
            show s * (1 - θ) + (s - N / p) * θ = δ by linarith [hδ_eq]]
          congr 1; dsimp only [b]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
        have hg_comb : ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) ^ (1 - θ) *
            ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) ^ θ =
            ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ_mem.1, sub_add_cancel, ENNReal.rpow_one]
        have hrearr (X Y Z U V W : ℝ≥0∞) :
            (X * Y * Z) * (U * V * W) = (X * U) * (Y * V) * (Z * W) := by
          simp only [mul_assoc, mul_left_comm]
        rw [hrearr, hb_comb, hg_comb]
      rw [hpow_comb] at hinterp
      have hae_diff : (((T_seq (k + 1) - T_seq k) u : Lp ℝ q' (volume.restrict Ω)) : E → ℝ) =ᵐ[
            volume.restrict Ω] d_fn := by
        filter_upwards [Lp.coeFn_sub (T_seq (k + 1) u) (T_seq k u),
          ballAverageRestrictCLM_coeFn (q := q') hΩ_lt Ext ((1 / 2 : ℝ) ^ (k + 1))
            (pow_pos (by norm_num) _) u,
          ballAverageRestrictCLM_coeFn (q := q') hΩ_lt Ext ((1 / 2 : ℝ) ^ k)
            (pow_pos (by norm_num) _) u] with x h1 h2 h3
        change (((T_seq (k + 1) u - T_seq k u : Lp ℝ q' (volume.restrict Ω)) : E → ℝ) x) = d_fn x
        rw [h1, Pi.sub_apply, h2, h3, hb_half]
      rw [Lp.norm_def, eLpNorm_congr_ae hae_diff]
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCstep_ne ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top) hinterp
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal hsemi_u] at htr
      have hsemi_le : TauCeti.gagliardoSeminorm p s Set.univ (Ext u) ≤ ‖Ext‖ * ‖u‖ :=
        (WspSpace.gagliardoSeminorm_le_norm (Ext u)).trans (Ext.le_opNorm u)
      calc (eLpNorm d_fn q' (volume.restrict Ω)).toReal
          ≤ C_step_e.toReal * ((1 / 2 : ℝ) ^ δ) ^ k * (‖Ext‖ * ‖u‖) :=
            htr.trans (mul_le_mul_of_nonneg_left hsemi_le (by positivity))
        _ = C_step_e.toReal * ‖Ext‖ * ((1 / 2 : ℝ) ^ δ) ^ k * ‖u‖ := by ring
    have hr_lt : (1 / 2 : ℝ) ^ δ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ_pos
    have hcauchy : CauchySeq T_seq := cauchySeq_of_le_geometric ((1 / 2 : ℝ) ^ δ)
      (C_step_e.toReal * ‖Ext‖) hr_lt fun k ↦ by
        rw [dist_eq_norm, ← norm_neg, neg_sub]; exact hstep_norm k
    obtain ⟨Emb, hEmb_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨Emb, fun u ↦ ?_, isCompactOperator_of_tendsto hEmb_tend
      (Eventually.of_forall fun k ↦ isCompactOperator_ballAverageRestrictCLM hb hΩ_lt hs0 Ext _ _)⟩
    obtain ⟨φ, hφ, hae_q⟩ := WspSpace.exists_subseq_ae_tendsto_of_tendsto_Lp
      ((ContinuousLinearMap.apply ℝ (Lp ℝ q' (volume.restrict Ω)) u).continuous.tendsto Emb |>.comp
        hEmb_tend)
    have hLp_tend : Tendsto (fun k ↦ eLpNorm
        (TauCeti.ballAverage volume ((1 / 2 : ℝ) ^ (φ k)) (Ext u : E → ℝ) - (Ext u : E → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      have hv_lp : MemLp (Ext u : E → ℝ) (ENNReal.ofReal p) volume := by
        simpa [Measure.restrict_univ] using Lp.memLp (Ext u).toLp
      have hpow_zero : Tendsto (fun k ↦ C_tr * ENNReal.ofReal ((((1 / 2 : ℝ) ^ s) ^ (φ k))) *
          ENNReal.ofReal (TauCeti.gagliardoSeminorm p s Set.univ (Ext u))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ (((1 / 2 : ℝ) ^ s) ^ (φ k))) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (Real.rpow_lt_one (by norm_num) (by norm_num) hs0)).comp hφ.tendsto_atTop
        have h1 : Tendsto (fun k ↦ ENNReal.ofReal ((((1 / 2 : ℝ) ^ s) ^ (φ k)))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h0
        have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hCtr_ne)
        simpa [mul_zero] using ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero
        (fun _ ↦ zero_le) fun k ↦ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      refine TauCeti.eLpNorm_ballAverage_sub_le hofp_ge1 ENNReal.ofReal_ne_top hv_lp
        (pow_pos (by norm_num) (φ k)) fun e he ↦
          (eLpNorm_add_sub_le_gagliardoSeminorm hs0 (Ext u) e).trans ?_
      have heb : ‖e‖ ≤ (1 / 2 : ℝ) ^ (φ k) :=
        (by simpa [mem_ball, dist_eq_norm] using he : ‖e‖ < (1 / 2 : ℝ) ^ (φ k)).le
      have hpow_le : ‖e‖ ^ s ≤ (((1 / 2 : ℝ) ^ s) ^ (φ k)) :=
        (Real.rpow_le_rpow (norm_nonneg e) heb hs0.le).trans_eq <| by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), mul_comm]
      exact mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow_le) _) _
    obtain ⟨ψ, hψ, hae_p⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm hofp_ne0 hLp_tend).exists_seq_tendsto_ae
    filter_upwards [hae_q, hae_p, hExt_Ω u,
      ae_all_iff.mpr fun k ↦ ballAverageRestrictCLM_coeFn (q := q') hΩ_lt Ext
        ((1 / 2 : ℝ) ^ (φ (ψ k))) (pow_pos (by norm_num) _) u] with x hxq hxp hext hmk
    have hxq' : Tendsto (fun k ↦ (T_seq (φ (ψ k)) u : E → ℝ) x) atTop (𝓝 ((Emb u : E → ℝ) x)) :=
      hxq.comp hψ.tendsto_atTop
    have hxp' : Tendsto (fun k ↦ (T_seq (φ (ψ k)) u : E → ℝ) x) atTop (𝓝 ((u : E → ℝ) x)) := by
      rw [← hext]; exact hxp.congr fun k ↦ Eq.symm (hmk k)
    exact tendsto_nhds_unique hxq' hxp'
  rcases le_total (ENNReal.ofReal p) q with hpq | hqp
  · exact hcase_ge q hpq hq
  · have hp_sub : (ENNReal.ofReal p)⁻¹ < (ENNReal.ofReal p)⁻¹ + ENNReal.ofReal (s / N) := by
      nth_rw 1 [← add_zero (ENNReal.ofReal p)⁻¹]
      exact ENNReal.add_lt_add_left (ENNReal.inv_ne_top.mpr hofp_ne0)
        (ENNReal.ofReal_pos.mpr (div_pos hs0 hN_pos))
    obtain ⟨Emb₀, hEmb₀_ae, hEmb₀_cpt⟩ := hcase_ge (ENNReal.ofReal p) le_rfl hp_sub
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ_lt.ne
    let incL : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) →ₗ[ℝ] Lp ℝ q (volume.restrict Ω) :=
      { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hqp).toLp f
        map_add' := fun f g ↦ Lp.ext <| by
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent hqp),
            Lp.coeFn_add f g,
            Lp.coeFn_add (((Lp.memLp f).mono_exponent hqp).toLp f)
              (((Lp.memLp g).mono_exponent hqp).toLp g),
            MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp),
            MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hqp)] with x h1 h2 h3 hf hg
          rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, hf, hg]
        map_smul' := fun c f ↦ Lp.ext <| by
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent hqp),
            Lp.coeFn_smul c f,
            Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hqp).toLp f),
            MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp)] with x h1 h2 h3 hf
          rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, hf] }
    have hCinc_ne :
        (volume : Measure E) Ω ^ (1 / q.toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
      have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqp
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_ne_top
      have hle : q.toReal ≤ (ENNReal.ofReal p).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hqp
      exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hle))
        hΩ_lt.ne
    let inc : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) →L[ℝ] Lp ℝ q (volume.restrict Ω) :=
      incL.mkContinuous
        ((volume : Measure E) Ω ^ (1 / q.toReal - 1 / (ENNReal.ofReal p).toReal)).toReal fun f ↦ by
          change ‖((Lp.memLp f).mono_exponent hqp).toLp f‖ ≤ _
          rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul, mul_comm]
          have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.aestronglyMeasurable f)
          rw [Measure.restrict_apply_univ] at hle
          exact ENNReal.toReal_mono
            (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_lt_top.ne hCinc_ne) hle
    refine ⟨inc.comp Emb₀, fun u ↦ ?_, hEmb₀_cpt.clm_comp inc⟩
    exact (MemLp.coeFn_toLp ((Lp.memLp (Emb₀ u)).mono_exponent hqp)).trans (hEmb₀_ae u)

end CompactnessCore

/-- **Subcritical-gain Rellich--Kondrachov / Morrey compact embedding on Lipschitz domains.**
On any bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E₀)` with `1 ≤ p < ∞`, `0 < s < 1`, and
`1 ≤ q ≤ ∞` satisfying `(ENNReal.ofReal p)⁻¹ < q⁻¹ + ENNReal.ofReal (s / dim E)`, there exists a
compact continuous linear embedding `WspSpace p s Ω →L[ℝ] Lp ℝ q (volume.restrict Ω)` agreeing
almost everywhere with the identity. -/
theorem exists_wspCompactEmbeddingCLM_of_isLipschitzDomainWith
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded Ω) {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s) (hs1 : s < 1)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : (ENNReal.ofReal p)⁻¹ <
      q⁻¹ + ENNReal.ofReal (s / (Module.finrank ℝ (WithLp 2 (ℝ × E₀)) : ℝ))) :
    ∃ Emb : WspSpace p s Ω →L[ℝ] Lp ℝ q (volume.restrict Ω),
      (∀ u : WspSpace p s Ω,
        (Emb u : WithLp 2 (ℝ × E₀) → ℝ) =ᵐ[volume.restrict Ω] (u : WithLp 2 (ℝ × E₀) → ℝ)) ∧
      IsCompactOperator Emb := by
  have : Nontrivial (WithLp 2 (ℝ × E₀)) := ⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0),
    fun h ↦ by have := congrArg WithLp.fst h; norm_num at this⟩
  obtain ⟨_, _, Ext, hExt_Ω, _⟩ :=
    exists_wspExtensionCLM_of_isLipschitzDomainWith hΩ hb (p := p) hs0 hs1
  exact exists_wspCompactEmbeddingCLM_of_extension hb hs0 Ext hExt_Ω hq

/-- **Euclidean subcritical-gain Rellich--Kondrachov / Morrey compact embedding.** On any bounded
Lipschitz domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`), for `1 ≤ p < ∞`, `0 < s < 1`, and
`1 ≤ q ≤ ∞` with `(ENNReal.ofReal p)⁻¹ < q⁻¹ + ENNReal.ofReal (s / d)`, there exists a compact
continuous linear embedding `WspSpace p s Ω →L[ℝ] Lp ℝ q (volume.restrict Ω)`. -/
theorem exists_wspCompactEmbeddingCLM_of_isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s) (hs1 : s < 1) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : (ENNReal.ofReal p)⁻¹ <
      q⁻¹ + ENNReal.ofReal (s / (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ))) :
    ∃ Emb : WspSpace p s Ω →L[ℝ] Lp ℝ q (volume.restrict Ω),
      (∀ u : WspSpace p s Ω,
        (Emb u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
          (u : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      IsCompactOperator Emb := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; infer_instance
  obtain ⟨_, _, Ext, hExt_Ω, _⟩ :=
    exists_wspExtensionCLM_of_isBoundedLipschitzDomain hd hΩ (p := p) hs0 hs1
  exact exists_wspCompactEmbeddingCLM_of_extension
    (isBoundedLipschitzDomain_iff.mp hΩ).1 hs0 Ext hExt_Ω hq

end CompactEmbedding

/-! ### 2. Positive Domain Witness and Whole-Space Sharpness Witness -/

section Witnesses

local instance instFactOneLeTwoRealFle : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩

local instance instFactOneLeTwoENNRealFle : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two⟩

local instance instFactOneLeFiveHalvesENNRealFle : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (5 / 2)) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

/-- Concrete instantiation of `exists_wspCompactEmbeddingCLM_of_isBoundedLipschitzDomain` on the
unit ball in `ℝ³` with `p = 2`, `s = 1 / 2`, and `q = 5 / 2 < 3 = 2^*`. -/
theorem exists_wspCompactEmbeddingCLM_ball3 :
    ∃ Emb : WspSpace 2 (1 / 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) →L[ℝ]
        Lp ℝ (ENNReal.ofReal (5 / 2))
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ u, (Emb u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
        (u : EuclideanSpace ℝ (Fin 3) → ℝ)) ∧
      IsCompactOperator Emb :=
  exists_wspCompactEmbeddingCLM_of_isBoundedLipschitzDomain (by norm_num : 0 < 3)
    (isBoundedLipschitzDomain_ball3 0 one_pos) (p := 2) (s := 1 / 2) (by norm_num) (by norm_num)
    (q := ENNReal.ofReal (5 / 2)) (by
      rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))

/-- Sharpness witness for domain boundedness: on `Set.univ : Set ℝ`, integer translates of a
smooth compactly supported bump form a bounded sequence in `W^{1/2, 2}(ℝ)` whose image in `L^2(ℝ)`
is not totally bounded. -/
theorem exists_bounded_not_totallyBounded_wspSpace_univ_real :
    ∃ u : ℕ → WspSpace 2 (1 / 2) (Set.univ : Set ℝ),
      Bornology.IsBounded (Set.range u) ∧
      ¬ TotallyBounded (WspSpace.toLpCLM '' Set.range u) := by
  obtain ⟨φ, hsupp, hcpt, hdiff, _, hφ0⟩ :=
    exists_contDiff_tsupport_subset (s := ball (0 : ℝ) (1 / 4)) (x := (0 : ℝ)) (n := (⊤ : ℕ∞))
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  obtain ⟨K_φ, hlip_φ⟩ := lipschitzWith_of_contDiff_hasCompactSupport hdiff hcpt
  obtain ⟨Cut, hCut⟩ := exists_wspCutoffMulCLM (E := ℝ) (p := 2) (s := 1 / 2) (by norm_num)
    measurableSet_ball isBounded_ball hlip_φ hcpt
  obtain ⟨δ, hδ, hthick⟩ := hcpt.exists_thickening_subset_open isOpen_ball hsupp
  obtain ⟨Ext0, hExt0, _⟩ := exists_wspZeroExtendCLM (E := ℝ) (p := 2) (s := 1 / 2) (by norm_num)
    measurableSet_ball MeasurableSet.univ (isClosed_tsupport φ).measurableSet (subset_univ _) hδ
    (fun z hz y hy ↦ by
      by_contra hlt_d; exact hy.2 (hthick (mem_thickening_iff.mpr
        ⟨z, hz, by rw [dist_eq_norm, norm_sub_rev]; exact not_le.mp hlt_d⟩)))
    Cut (fun w ↦ (hCut w).mono fun y hy hnot ↦ by
      dsimp only at hy; rw [hy, image_eq_zero_of_notMem_tsupport hnot, zero_mul])
  have hmem1 : TauCeti.MemWsp 2 (1 / 2) (ball (0 : ℝ) (1 / 4)) (fun _ ↦ (1 : ℝ)) :=
    TauCeti.memWsp_const_of_measure_lt_top (by norm_num : (0 : ℝ) < 2) (1 / 2)
      measure_ball_lt_top 1
  let u1 : WspSpace 2 (1 / 2) (ball (0 : ℝ) (1 / 4)) := MemWsp.toWspSpace hmem1
  let w₀ : WspSpace 2 (1 / 2) (Set.univ : Set ℝ) := Ext0 u1
  have hw₀_ae : (w₀ : ℝ → ℝ) =ᵐ[volume] φ := by
    have h1 : (w₀ : ℝ → ℝ) =ᵐ[volume] (ball (0 : ℝ) (1 / 4)).indicator (Cut u1 : ℝ → ℝ) := by
      simpa [w₀, Measure.restrict_univ] using hExt0 u1
    have h2 : (Cut u1 : ℝ → ℝ) =ᵐ[volume.restrict (ball (0 : ℝ) (1 / 4))] φ := by
      filter_upwards [hCut u1, WspSpace.coeFn_toWspSpace hmem1] with x hx1 hx2
      rw [hx1, hx2, mul_one]
    filter_upwards [h1,
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_ball).mp h2] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hx : x ∈ ball (0 : ℝ) (1 / 4)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hsupp hxt)]
  have hw₀_pos : 0 < ‖w₀.toLp‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hae0 : φ =ᵐ[volume] (0 : ℝ → ℝ) :=
      hw₀_ae.symm.trans <| by
        simpa [Measure.restrict_univ, h0] using
          (Lp.coeFn_zero ℝ (ENNReal.ofReal 2) (volume.restrict (Set.univ : Set ℝ)))
    have hEq := (hdiff.continuous.ae_eq_iff_eq volume continuous_const).mp hae0
    have := congrFun hEq 0; rw [hφ0] at this; exact one_ne_zero this
  let tr (n : ℕ) : ℝ ≃ᵃⁱ[ℝ] ℝ := AffineIsometryEquiv.constVAdd ℝ ℝ (-(n : ℝ))
  have htr_mp (n : ℕ) :
      MeasurePreserving (tr n) (volume.restrict Set.univ) (volume.restrict Set.univ) := by
    simpa [Measure.restrict_univ] using (tr n).measurePreserving
  have hmem_tr (n : ℕ) : TauCeti.MemWsp 2 (1 / 2) (Set.univ : Set ℝ) (fun x ↦ w₀ (tr n x)) := by
    refine (TauCeti.memWsp_iff ..).mpr
      ⟨(Lp.memLp w₀.toLp).comp_measurePreserving (htr_mp n), ?_⟩
    have hge := gagliardoEnergy_comp_affineIsometryEquiv (tr n) (p := 2) (s := 1 / 2) Set.univ
      (Lp.aestronglyMeasurable w₀.toLp).aemeasurable
    rw [preimage_univ] at hge; change TauCeti.gagliardoEnergy 2 (1 / 2) Set.univ (w₀ ∘ tr n) ≠ ⊤
    rw [hge]; exact w₀.gagliardoEnergy_ne_top
  let u (n : ℕ) : WspSpace 2 (1 / 2) (Set.univ : Set ℝ) := MemWsp.toWspSpace (hmem_tr n)
  have hu_ae (n : ℕ) : (u n : ℝ → ℝ) =ᵐ[volume] fun x ↦ φ (x - (n : ℝ)) := by
    have h1 : (u n : ℝ → ℝ) =ᵐ[volume] fun x ↦ w₀ (tr n x) := by
      simpa [u, Measure.restrict_univ] using WspSpace.coeFn_toWspSpace (hmem_tr n)
    exact h1.trans <| ((tr n).measurePreserving.quasiMeasurePreserving.ae_eq_comp hw₀_ae).mono
      fun x hx ↦ by simpa [tr, vadd_eq_add, sub_eq_neg_add] using hx
  have hu_norm (n : ℕ) : ‖u n‖ = ‖w₀‖ := by
    rw [WspSpace.norm_def, WspSpace.norm_def]
    have hlp : ‖(u n).toLp‖ = ‖w₀.toLp‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (WspSpace.coeFn_toWspSpace (hmem_tr n)),
        show (fun x ↦ (w₀ : ℝ → ℝ) (tr n x)) = w₀ ∘ tr n from rfl,
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable w₀.toLp) (htr_mp n)]
    have hsemi : TauCeti.gagliardoSeminorm 2 (1 / 2) Set.univ (u n) =
        TauCeti.gagliardoSeminorm 2 (1 / 2) Set.univ w₀ := by
      rw [TauCeti.gagliardoSeminorm_congr_ae (WspSpace.coeFn_toWspSpace (hmem_tr n)),
        TauCeti.gagliardoSeminorm_def, TauCeti.gagliardoSeminorm_def]
      have hge := gagliardoEnergy_comp_affineIsometryEquiv (tr n) (p := 2) (s := 1 / 2) Set.univ
        (Lp.aestronglyMeasurable w₀.toLp).aemeasurable
      rw [preimage_univ] at hge
      rw [show (fun x ↦ (w₀ : ℝ → ℝ) (tr n x)) = w₀ ∘ tr n from rfl, hge]
    rw [hlp, hsemi]
  refine ⟨u, Metric.isBounded_iff_subset_closedBall (0 : WspSpace 2 (1 / 2) Set.univ) |>.mpr
    ⟨‖w₀‖, by rintro _ ⟨n, rfl⟩; simp [hu_norm n]⟩, fun htb ↦ ?_⟩
  rw [Metric.totallyBounded_iff] at htb
  obtain ⟨t, htfin, ht⟩ := htb (‖w₀.toLp‖ / 2) (half_pos hw₀_pos)
  have hmem_t (n : ℕ) : ∃ y : t, dist (WspSpace.toLpCLM (u n)) y.1 < ‖w₀.toLp‖ / 2 := by
    obtain ⟨y, hyt, hyd⟩ := mem_iUnion₂.mp (ht ⟨u n, ⟨n, rfl⟩, rfl⟩)
    exact ⟨⟨y, hyt⟩, mem_ball.mp hyd⟩
  choose f hfd using hmem_t
  have : Finite t := htfin
  obtain ⟨m, n, hmn, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (β := t) f
  have hdist_lt : dist (u m).toLp (u n).toLp < ‖w₀.toLp‖ := by
    calc dist (u m).toLp (u n).toLp ≤ dist (u m).toLp (f m).1 + dist (f m).1 (u n).toLp :=
          dist_triangle _ _ _
      _ = dist (WspSpace.toLpCLM (u m)) (f m).1 + dist (WspSpace.toLpCLM (u n)) (f n).1 := by
          rw [hfeq, dist_comm (f n).1 (u n).toLp]; rfl
      _ < ‖w₀.toLp‖ / 2 + ‖w₀.toLp‖ / 2 := add_lt_add (hfd m) (hfd n)
      _ = ‖w₀.toLp‖ := add_halves _
  have hdist_ge : ‖w₀.toLp‖ ≤ dist (u m).toLp (u n).toLp := by
    have hnorm_w0 : ‖w₀.toLp‖ = (eLpNorm φ (ENNReal.ofReal 2) volume).toReal := by
      have h1 : ‖w₀.toLp‖ = (eLpNorm (w₀ : ℝ → ℝ) (ENNReal.ofReal 2) volume).toReal := by
        simp [Lp.norm_def, Measure.restrict_univ]
      rw [h1, eLpNorm_congr_ae hw₀_ae]
    have hsub_ae : (((u m).toLp - (u n).toLp : Lp ℝ _ _) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ φ (x - (m : ℝ)) - φ (x - (n : ℝ)) := by
      have h1 : (((u m).toLp - (u n).toLp : Lp ℝ _ _) : ℝ → ℝ) =ᵐ[volume]
          (u m : ℝ → ℝ) - (u n : ℝ → ℝ) := by
        simpa [Measure.restrict_univ] using Lp.coeFn_sub (u m).toLp (u n).toLp
      exact h1.trans ((hu_ae m).sub (hu_ae n))
    have hdist_umun : dist (u m).toLp (u n).toLp =
        (eLpNorm (fun x ↦ φ (x - (m : ℝ)) - φ (x - (n : ℝ))) (ENNReal.ofReal 2) volume).toReal := by
      rw [Lp.dist_def]
      refine congrArg ENNReal.toReal ?_
      rw [eLpNorm_congr_ae (((hu_ae m).sub (hu_ae n)).restrict (s := Set.univ)),
        Measure.restrict_univ]; rfl
    rw [hnorm_w0, hdist_umun]
    have hdisj (x : ℝ) : |φ (x - (m : ℝ))| ≤ |φ (x - (m : ℝ)) - φ (x - (n : ℝ))| := by
      by_cases hxm : x - (m : ℝ) ∈ ball (0 : ℝ) (1 / 4)
      · have hxn : x - (n : ℝ) ∉ ball (0 : ℝ) (1 / 4) := by
          simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hxm ⊢
          intro hlt
          have hne : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hmn))
          have htri : |(m : ℝ) - (n : ℝ)| ≤ |x - (n : ℝ)| + |x - (m : ℝ)| := by
            rw [show (m : ℝ) - (n : ℝ) = (x - (n : ℝ)) - (x - (m : ℝ)) by ring]
            exact abs_sub _ _
          linarith
        rw [image_eq_zero_of_notMem_tsupport (fun hxt ↦ hxn (hsupp hxt)), sub_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun hxt ↦ hxm (hsupp hxt)), abs_zero]
        exact abs_nonneg _
    have hgm : AEStronglyMeasurable (fun x ↦ φ (x - (m : ℝ))) volume :=
      (hdiff.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    have hle : eLpNorm φ (ENNReal.ofReal 2) volume ≤
        eLpNorm (fun x ↦ φ (x - (m : ℝ)) - φ (x - (n : ℝ))) (ENNReal.ofReal 2) volume := by
      rw [← eLpNorm_comp_measurePreserving hdiff.continuous.aestronglyMeasurable
        (tr m).measurePreserving, eLpNorm_congr_ae (g := fun x ↦ φ (x - (m : ℝ)))
          (Eventually.of_forall fun x ↦ by dsimp [tr]; congr 1; ring)]
      exact eLpNorm_mono hgm fun x ↦ by simpa [Real.norm_eq_abs] using hdisj x
    have hfin : eLpNorm (fun x ↦ φ (x - (m : ℝ)) - φ (x - (n : ℝ)))
        (ENNReal.ofReal 2) volume ≠ ⊤ := by
      rw [← eLpNorm_congr_ae hsub_ae]
      have hlp := (Lp.memLp ((u m).toLp - (u n).toLp)).eLpNorm_lt_top.ne
      simpa [Measure.restrict_univ] using hlp
    exact ENNReal.toReal_mono hfin hle
  exact not_lt_of_ge hdist_ge hdist_lt

end Witnesses

end MeasureTheory

end
