/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import TauCeti.MeasureTheory.Function.Campanato

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average

/-!
# 1D Fractional Morrey Embedding and Endpoint Traces

One-dimensional supercritical Gagliardo–Morrey–Campanato regularity on bounded open intervals
`(a, b) ⊆ ℝ` (`1 ≤ p`, `1 < s * p`), canonical endpoint trace operators `intervalTraceLeft` and
`intervalTraceRight`, continuous Hölder extension `intervalContinuousRep`, and the endpoint
oscillation bound `abs_intervalTraceRight_sub_left_rpow_le`.

## Main declarations

* `Sobolev.memLp_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top`: `L^p(a, b)` integrability
  from local integrability on `(a, b)` and finite Gagliardo energy.
* `Sobolev.campanatoSeminormPow_Ioo_le_gagliardoEnergy`: scale-invariant Campanato seminorm
  bound on `(a, b)` by `2 ^ (1 + p * s)` times the Gagliardo energy.
* `Sobolev.exists_holderOnWith_preciseRepresentative_Ioo`,
  `Sobolev.ae_eq_preciseRepresentative_Ioo`: uniform Hölder continuity of the precise
  representative on `(a, b)` with constant depending only on `p` and `s`.
* `Sobolev.intervalTraceLeft`, `Sobolev.intervalTraceRight`, `Sobolev.intervalContinuousRep`:
  canonical endpoint trace values and continuous Hölder extension to `[a, b]`.
* `Sobolev.abs_intervalTraceRight_sub_left_rpow_le`: endpoint oscillation bound
  `|u(b) - u(a)|^p ≤ C (b - a)^{s p - 1} [u]_{W^{s,p}(a,b)}^p`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Sobolev

section Helpers

lemma gagliardoEnergy_real_def (p s : ℝ) (Ω : Set ℝ) (u : ℝ → ℝ) :
    gagliardoEnergy p s Ω u =
      ∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s) ∂volume ∂volume := by
  rw [gagliardoEnergy_def]; simp

private lemma ennreal_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
  have htri : a + b ≤ 2 * max a b :=
    (add_le_add (le_max_left a b) (le_max_right a b)).trans_eq (two_mul _).symm
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow htri hp
    _ = (2 : ℝ≥0∞) ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_right ?_ _; rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private lemma enorm_sub_rpow_le_mul_div {x y q M u v p : ℝ} (hq : 0 < q) (hM : 0 < M)
    (hxy : |x - y| ≤ M) (hp : 0 < p) :
    ‖u - v‖ₑ ^ p ≤ ENNReal.ofReal M ^ q * (‖u - v‖ₑ ^ p / ‖x - y‖ₑ ^ q) := by
  rcases eq_or_ne u v with rfl | huv; · simp [hp]
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hq,
      ENNReal.div_zero (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr huv)) eNorm_ne_top).ne',
      ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hM) ENNReal.ofReal_ne_top).ne']
    exact le_top
  have hq0 : ‖x - y‖ₑ ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr
    (eNorm_ne_zero.mpr (sub_ne_zero.mpr hne))) eNorm_ne_top).ne'
  calc ‖u - v‖ₑ ^ p = ‖x - y‖ₑ ^ q * (‖u - v‖ₑ ^ p / ‖x - y‖ₑ ^ q) :=
        (ENNReal.mul_div_cancel hq0 (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top)).symm
    _ ≤ ENNReal.ofReal M ^ q * (‖u - v‖ₑ ^ p / ‖x - y‖ₑ ^ q) := by
        gcongr; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hxy

private lemma measure_Ioo_ne_top (a b : ℝ) : volume (Set.Ioo a b) ≠ ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

private lemma enorm_sub_setAverage_rpow_le {μ : Measure ℝ} {s : Set ℝ} (hs0 : μ s ≠ 0)
    (hst : μ s ≠ ⊤) {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : IntegrableOn f s μ) (c : ℝ) :
    ‖c - ⨍ z in s, f z ∂μ‖ₑ ^ p ≤ (μ s)⁻¹ * ∫⁻ z in s, ‖c - f z‖ₑ ^ p ∂μ := by
  rw [show c - ⨍ z in s, f z ∂μ = ⨍ z in s, (c - f z) ∂μ by
    rw [setAverage_fun_sub (integrableOn_const hst) hf, setAverage_const hs0 hst]]
  exact enorm_setAverage_rpow_le hp

private lemma ofReal_rpow_inv_mul_one_add {r s p : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r ^ (p * s)))⁻¹ * ((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r ^ (1 + p * s)) =
      1 := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _), ← ENNReal.ofReal_inv_of_pos hr,
    ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))]
  have halg : (r ^ (p * s))⁻¹ * (r⁻¹ * r ^ (1 + p * s)) = 1 := by
    rw [Real.rpow_add hr, Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hr _).ne']
  rw [halg, ENNReal.ofReal_one]

end Helpers

/-! ### 1D Supercritical Gagliardo `L^p`, Campanato, and Morrey–Hölder Embeddings -/

section OneDimMorrey

/-- A function locally integrable on `(a, b)` with finite `W^{s,p}(a, b)` Gagliardo energy
(`1 ≤ p`, `0 ≤ s`) automatically belongs to `L^p(a, b)`. -/
theorem memLp_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hba : 0 < b - a := sub_pos.mpr hab
  have hqs : 0 < 1 + p * s := by positivity
  set c : ℝ := a + (b - a) / 4; set d : ℝ := b - (b - a) / 4
  have hsub : Set.Icc c d ⊆ Set.Ioo a b := fun y hy ↦
    ⟨by dsimp [c] at hy; linarith [hy.1], by dsimp [d] at hy; linarith [hy.2]⟩
  have hint_cd : IntegrableOn f (Set.Icc c d) volume :=
    hf_loc.integrableOn_compact_subset hsub isCompact_Icc
  have hvol_cd0 : volume (Set.Icc c d) ≠ 0 := by
    rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by dsimp [c, d]; linarith)).ne'
  have hvol_cd_top : volume (Set.Icc c d) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  set A₁ : ℝ≥0∞ := ⨍⁻ y in Set.Icc c d, ‖f y‖ₑ ∂volume
  have hpt : ∀ x ∈ Set.Ioo a b, ‖f x‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p *
      ((volume (Set.Icc c d))⁻¹ * ENNReal.ofReal (b - a) ^ (1 + p * s) *
        (∫⁻ y in Set.Ioo a b, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s) ∂volume) +
        A₁ ^ p) := by
    intro x hx
    have hm1 : AEMeasurable (fun y ↦ ‖f x - f y‖ₑ) (volume.restrict (Set.Icc c d)) :=
      (aestronglyMeasurable_const.sub hint_cd.aestronglyMeasurable).eNorm
    have havg_le : ‖f x‖ₑ ≤ (⨍⁻ y in Set.Icc c d, ‖f x - f y‖ₑ ∂volume) + A₁ := by
      have h1 := (setLAverage_const hvol_cd0 hvol_cd_top ‖f x‖ₑ).symm
      have h2 : ⨍⁻ _ in Set.Icc c d, ‖f x‖ₑ ∂volume ≤
          ⨍⁻ y in Set.Icc c d, (‖f x - f y‖ₑ + ‖f y‖ₑ) ∂volume := setLAverage_mono_ae (Set.Icc c d)
        (.of_forall fun y ↦ by simpa [sub_add_cancel] using eNorm_add_le (f x - f y) (f y))
      have h3 : ⨍⁻ y in Set.Icc c d, (‖f x - f y‖ₑ + ‖f y‖ₑ) ∂volume =
          (⨍⁻ y in Set.Icc c d, ‖f x - f y‖ₑ ∂volume) + A₁ := by
        dsimp only [A₁]
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq,
          lintegral_add_left' hm1, ENNReal.add_div]
      exact h1.trans_le (h2.trans_eq h3)
    refine ((ENNReal.rpow_le_rpow havg_le hp0.le).trans (ennreal_add_rpow_le hp0.le _ _)).trans ?_
    gcongr
    refine (rpow_laverage_le_laverage_rpow (μ := volume.restrict (Set.Icc c d)) hp).trans ?_
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, mul_assoc]; gcongr
    calc _ ≤ ∫⁻ y in Set.Icc c d, ENNReal.ofReal (b - a) ^ (1 + p * s) *
            (‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s)) ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun y hy ↦ enorm_sub_rpow_le_mul_div hqs hba
            (abs_le.mpr ⟨by linarith [hx.1, (hsub hy).2], by linarith [hx.2, (hsub hy).1]⟩) hp0
      _ = ENNReal.ofReal (b - a) ^ (1 + p * s) * ∫⁻ y in Set.Icc c d,
            ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s) ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hqs.le ENNReal.ofReal_ne_top)
      _ ≤ _ := by gcongr
  set K : ℝ≥0∞ := (volume (Set.Icc c d))⁻¹ * ENNReal.ofReal (b - a) ^ (1 + p * s)
  have hK_top : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hvol_cd0)
    (ENNReal.rpow_ne_top_of_nonneg hqs.le ENNReal.ofReal_ne_top)
  have h2p_top : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  have hlin : ∫⁻ x in Set.Ioo a b, ‖f x‖ₑ ^ p ∂volume ≤
      (2 : ℝ≥0∞) ^ p * (K * gagliardoEnergy p s (Set.Ioo a b) f +
        volume (Set.Ioo a b) * A₁ ^ p) := by
    calc _ ≤ ∫⁻ x in Set.Ioo a b, (2 : ℝ≥0∞) ^ p * (K * (∫⁻ y in Set.Ioo a b,
            ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s) ∂volume) + A₁ ^ p) ∂volume :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = (2 : ℝ≥0∞) ^ p * ((∫⁻ x in Set.Ioo a b, K * (∫⁻ y in Set.Ioo a b,
              ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s) ∂volume) ∂volume) +
            volume (Set.Ioo a b) * A₁ ^ p) := by
          rw [lintegral_const_mul' _ _ h2p_top, lintegral_add_right _ measurable_const,
            setLIntegral_const, mul_comm (A₁ ^ p)]
      _ = _ := by rw [lintegral_const_mul' _ _ hK_top, gagliardoEnergy_real_def]
  have hlt : ∫⁻ x in Set.Ioo a b, ‖f x‖ₑ ^ p ∂volume < ⊤ := hlin.trans_lt (ENNReal.mul_lt_top
    h2p_top.lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hK_top.lt_top hf_fin.lt_top,
      ENNReal.mul_lt_top (measure_Ioo_ne_top a b).lt_top
        (ENNReal.rpow_ne_top_of_nonneg hp0.le (setLAverage_lt_top hint_cd.2.ne).ne).lt_top⟩))
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf_loc.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le hlt.ne

/-- If `f` is locally integrable on `(a, b)` with `a < b` and has finite `W^{s,p}(a, b)` Gagliardo
energy (`1 ≤ p`, `0 ≤ s`), then `f` is integrable on `(a, b)`. -/
theorem integrableOn_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    IntegrableOn f (Set.Ioo a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact (memLp_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top hab hp hs hf_loc
    hf_fin).integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)

private lemma measure_closedBall_inter_Ioo_ge {a b x r : ℝ} (hx : x ∈ Set.Ioo a b) (hr : 0 < r) :
    ENNReal.ofReal (min (b - a) r) ≤ volume (closedBall x r ∩ Set.Ioo a b) := by
  have hsub : Set.Ioo (max a (x - r)) (min b (x + r)) ⊆ closedBall x r ∩ Set.Ioo a b := fun y hy ↦
    ⟨mem_closedBall.mpr (by rw [Real.dist_eq, abs_le]; exact
      ⟨by linarith [le_max_right a (x - r), hy.1], by linarith [min_le_right b (x + r), hy.2]⟩),
     lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
  have hlen : min (b - a) r ≤ min b (x + r) - max a (x - r) := by
    rcases le_total b (x + r) with hb | hb <;> rcases le_total a (x - r) with ha | ha
    · rw [min_eq_left hb, max_eq_right ha]; exact (min_le_right _ _).trans (by linarith [hx.2])
    · rw [min_eq_left hb, max_eq_left ha]; exact min_le_left _ _
    · rw [min_eq_right hb, max_eq_right ha]; exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right hb, max_eq_left ha]; exact (min_le_right _ _).trans (by linarith [hx.1])
  calc ENNReal.ofReal (min (b - a) r)
      ≤ ENNReal.ofReal (min b (x + r) - max a (x - r)) := ENNReal.ofReal_le_ofReal hlen
    _ = volume (Set.Ioo (max a (x - r)) (min b (x + r))) := by rw [Real.volume_Ioo]
    _ ≤ volume (closedBall x r ∩ Set.Ioo a b) := measure_mono hsub

private lemma Ioo_measure_density {a b x r : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b)
    (hr : 0 < r) (hrd : ENNReal.ofReal r ≤ 2 * ediam (Set.Ioo a b)) :
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) * volume (closedBall x r) ≤ volume (closedBall x r ∩ Set.Ioo a b) := by
  have hdiam : ediam (Set.Ioo a b) ≤ ENNReal.ofReal (b - a) := by
    refine ediam_le_of_forall_dist_le fun y hy z hz ↦ ?_
    rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
  have hrba : r ≤ 2 * (b - a) := (ENNReal.ofReal_le_ofReal_iff (by linarith [sub_pos.mpr hab])).mp
    (hrd.trans ((mul_le_mul_right hdiam 2).trans_eq
      (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])))
  have hmul : ((1 / 4 : ℝ≥0) : ℝ≥0∞) * volume (closedBall x r) = ENNReal.ofReal (r / 2) := by
    rw [Real.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ≥0))]
    congr 1; norm_num; ring
  rw [hmul]
  exact (ENNReal.ofReal_le_ofReal (le_min (by linarith) (by linarith))).trans
    (measure_closedBall_inter_Ioo_ge hx hr)

/-- **Scale-invariant 1D Campanato bound**: on `(a, b)` (`a < b`), for `1 ≤ p`, `0 < s * p`, and
`f` integrable on `(a, b)`, the Campanato seminorm power of order `(p, p * s)` is at most
`2 ^ (1 + p * s)` times `gagliardoEnergy p s (Set.Ioo a b) f`. -/
theorem campanatoSeminormPow_Ioo_le_gagliardoEnergy
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 0 < s * p) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo a b) volume) :
    TauCeti.MeasureTheory.campanatoSeminormPow volume (Set.Ioo a b) p (p * s) f ≤
      ENNReal.ofReal (2 ^ (1 + p * s)) * gagliardoEnergy p s (Set.Ioo a b) f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hba : 0 < b - a := sub_pos.mpr hab
  have hps : 0 < p * s := by linarith
  have hq : 0 < 1 + p * s := by linarith
  refine TauCeti.MeasureTheory.campanatoSeminormPow_le_iff.mpr fun x hx r hr ↦ ?_
  set μ := volume.restrict (Set.Ioo a b); set I : Set ℝ := closedBall x r ∩ Set.Ioo a b
  have hμI : μ (closedBall x r) = volume I := Measure.restrict_apply measurableSet_closedBall
  have hI_pos : 0 < volume I :=
    (ENNReal.ofReal_pos.mpr (lt_min hba hr)).trans_le (measure_closedBall_inter_Ioo_ge hx hr)
  have hI_top : volume I ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt (measure_Ioo_ne_top a b).lt_top).ne
  have hfi : IntegrableOn f (closedBall x r) μ := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall]
    exact hf.mono_set Set.inter_subset_right
  have houter : ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ^ p ∂μ ≤
      (volume I)⁻¹ * ∫⁻ y in I, ∫⁻ z in I, ‖f y - f z‖ₑ ^ p ∂volume ∂volume := by
    calc _ ≤ ∫⁻ y in closedBall x r, (volume I)⁻¹ * ∫⁻ z in I, ‖f y - f z‖ₑ ^ p ∂volume ∂μ :=
          lintegral_mono fun y ↦ (enorm_sub_setAverage_rpow_le (hμI ▸ hI_pos.ne')
            (hμI ▸ hI_top) hp hfi (f y)).trans_eq
            (by rw [hμI, Measure.restrict_restrict measurableSet_closedBall])
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI_pos.ne'),
            Measure.restrict_restrict measurableSet_closedBall]
  have hdouble : ∀ {M : ℝ}, 0 < M → (∀ y ∈ I, ∀ z ∈ I, |y - z| ≤ M) →
      ∫⁻ y in I, ∫⁻ z in I, ‖f y - f z‖ₑ ^ p ∂volume ∂volume ≤
        ENNReal.ofReal M ^ (1 + p * s) * gagliardoEnergy p s (Set.Ioo a b) f := fun {M} hM hd ↦ by
    have hmI : MeasurableSet I := measurableSet_closedBall.inter measurableSet_Ioo
    have hM_top : ENNReal.ofReal M ^ (1 + p * s) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
    calc _ ≤ ∫⁻ y in I, ∫⁻ z in I, ENNReal.ofReal M ^ (1 + p * s) *
            (‖f y - f z‖ₑ ^ p / ‖y - z‖ₑ ^ (1 + p * s)) ∂volume ∂volume :=
          setLIntegral_mono' hmI fun y hy ↦ setLIntegral_mono' hmI fun z hz ↦
            enorm_sub_rpow_le_mul_div hq hM (hd y hy z hz) hp0
      _ = ENNReal.ofReal M ^ (1 + p * s) * ∫⁻ y in I, ∫⁻ z in I,
            ‖f y - f z‖ₑ ^ p / ‖y - z‖ₑ ^ (1 + p * s) ∂volume ∂volume := by
          simp_rw [lintegral_const_mul' _ _ hM_top]
      _ ≤ _ := by rw [gagliardoEnergy_real_def]; gcongr <;> exact Set.inter_subset_right
  rcases le_or_gt r (b - a) with hrb | hbr
  · have hinv_le : (volume I)⁻¹ ≤ (ENNReal.ofReal r)⁻¹ :=
      ENNReal.inv_le_inv.mpr
        (by simpa [min_eq_right hrb] using measure_closedBall_inter_Ioo_ge hx hr)
    have hdbl := hdouble (by positivity : 0 < 2 * r) fun y hy z hz ↦ by
      have hyx : |y - x| ≤ r := by simpa [Real.dist_eq] using mem_closedBall.mp hy.1
      have hzx : |z - x| ≤ r := by simpa [Real.dist_eq] using mem_closedBall.mp hz.1
      linarith [abs_sub_le y x z, abs_sub_comm z x]
    have hcoeff : ENNReal.ofReal (r ^ (-(p * s))) *
        ((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal (2 * r) ^ (1 + p * s)) =
        ENNReal.ofReal (2 ^ (1 + p * s)) := by
      rw [← ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1; rw [Real.mul_rpow zero_le_two hr.le, Real.rpow_add hr, Real.rpow_one,
        Real.rpow_neg hr.le]; field_simp
    calc _ ≤ ENNReal.ofReal (r ^ (-(p * s))) * ((ENNReal.ofReal r)⁻¹ *
            (ENNReal.ofReal (2 * r) ^ (1 + p * s) * gagliardoEnergy p s (Set.Ioo a b) f)) := by
          gcongr; exact houter.trans (mul_le_mul' hinv_le hdbl)
      _ = (ENNReal.ofReal (r ^ (-(p * s))) *
            ((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal (2 * r) ^ (1 + p * s))) *
            gagliardoEnergy p s (Set.Ioo a b) f := by ring
      _ = _ := by rw [hcoeff]
  · have hinv_le : (volume I)⁻¹ ≤ (ENNReal.ofReal (b - a))⁻¹ := ENNReal.inv_le_inv.mpr
      (by simpa [min_eq_left hbr.le] using measure_closedBall_inter_Ioo_ge hx hr)
    have hr_le : ENNReal.ofReal (r ^ (-(p * s))) ≤ ENNReal.ofReal ((b - a) ^ (-(p * s))) := by
      refine ENNReal.ofReal_le_ofReal ?_; rw [Real.rpow_neg hr.le, Real.rpow_neg hba.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hba _) (Real.rpow_le_rpow hba.le hbr.le hps.le)
    have hdbl := hdouble hba fun y hy z hz ↦
      abs_le.mpr ⟨by linarith [hy.2.1, hz.2.2], by linarith [hy.2.2, hz.2.1]⟩
    have hcoeff : ENNReal.ofReal ((b - a) ^ (-(p * s))) *
        ((ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - a) ^ (1 + p * s)) = 1 := by
      rw [Real.rpow_neg hba.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hba _)]
      exact ofReal_rpow_inv_mul_one_add hba
    calc _ ≤ ENNReal.ofReal ((b - a) ^ (-(p * s))) * ((ENNReal.ofReal (b - a))⁻¹ *
            (ENNReal.ofReal (b - a) ^ (1 + p * s) * gagliardoEnergy p s (Set.Ioo a b) f)) :=
          mul_le_mul' hr_le (houter.trans (mul_le_mul' hinv_le hdbl))
      _ = (ENNReal.ofReal ((b - a) ^ (-(p * s))) * ((ENNReal.ofReal (b - a))⁻¹ *
            ENNReal.ofReal (b - a) ^ (1 + p * s))) * gagliardoEnergy p s (Set.Ioo a b) f := by ring
      _ = gagliardoEnergy p s (Set.Ioo a b) f := by rw [hcoeff, one_mul]
      _ ≤ _ := le_mul_of_one_le_left' (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two hq.le))

private def morreyHolderPrefactor (p s : ℝ) : ℝ :=
  2 * 2 ^ (s - 1 / p) * (2 ^ (1 : ℕ) / ((1 / 4 : ℝ) * (1 - 2 ^ (-(s - 1 / p))))) *
    (2 ^ (2 + p * s)) ^ (1 / p)

private lemma morreyHolderPrefactor_pos {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    0 < morreyHolderPrefactor p s := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα : 0 < s - 1 / p := by rw [sub_pos, div_lt_iff₀ hp0]; linarith
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(s - 1 / p)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
  unfold morreyHolderPrefactor; positivity

/-- The precise representative of `f` on `(a, b)` agrees a.e. on `(a, b)` with `f`. -/
theorem ae_eq_preciseRepresentative_Ioo
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    f =ᵐ[volume.restrict (Set.Ioo a b)]
      TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact TauCeti.MeasureTheory.ae_eq_preciseRepresentative_of_hasBesicovitchCovering
    (integrableOn_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top hab hp hs
      hf_loc hf_fin).locallyIntegrable

private lemma preciseRepresentative_Ioo_properties
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    HolderOnWith
        (Real.toNNReal (morreyHolderPrefactor p s * gagliardoSeminorm p s (Set.Ioo a b) f))
        (Real.toNNReal (s - 1 / p))
        (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f)
        (Set.Ioo a b) ∧
      ∀ x ∈ Set.Ioo a b,
        Tendsto (fun ε ↦ ⨍ y in closedBall x ε, f y ∂volume.restrict (Set.Ioo a b)) (𝓝[>] 0)
          (𝓝 (TauCeti.MeasureTheory.preciseRepresentative
            (volume.restrict (Set.Ioo a b)) f x)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs0 : 0 < s := pos_of_mul_pos_left (zero_lt_one.trans hsp) hp0.le
  have hint := integrableOn_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top hab hp hs0.le
    hf_loc hf_fin
  set α : ℝ≥0 := Real.toNNReal (s - 1 / p)
  have hα_pos_real : 0 < s - 1 / p := by rw [sub_pos, div_lt_iff₀ hp0]; linarith
  have hα_coe : (α : ℝ) = s - 1 / p := Real.coe_toNNReal _ hα_pos_real.le
  have hα_pos : 0 < α := by rw [← NNReal.coe_pos, hα_coe]; exact hα_pos_real
  have hlam : (finrank ℝ ℝ : ℝ) + p * (α : ℝ) = p * s := by
    rw [show (finrank ℝ ℝ : ℝ) = 1 by simp, hα_coe]; field_simp; ring
  set M_cam : ℝ≥0 := Real.toNNReal (2 ^ (1 + p * s) * (gagliardoEnergy p s (Set.Ioo a b) f).toReal)
  have hcam_le :
      TauCeti.MeasureTheory.campanatoSeminormPow volume (Set.Ioo a b) p (finrank ℝ ℝ + p * α) f ≤
        M_cam := by
    rw [hlam]
    refine (campanatoSeminormPow_Ioo_le_gagliardoEnergy hab hp
      (zero_lt_one.trans hsp) hint).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf_fin]
  set c : ℝ≥0 := 1 / 4; have hc : 0 < c := by norm_num [c]
  have hvol1 : (volume : Measure ℝ).real (closedBall (0 : ℝ) 1) = 2 := by
    rw [Real.volume_real_closedBall zero_le_one, mul_one]
  set M_osc : ℝ≥0 :=
    Real.toNNReal ((2 ^ (2 + p * s)) ^ (1 / p) * gagliardoSeminorm p s (Set.Ioo a b) f)
  have hM_osc_coe :
      (M_osc : ℝ) = (2 ^ (2 + p * s)) ^ (1 / p) * gagliardoSeminorm p s (Set.Ioo a b) f :=
    Real.coe_toNNReal _ (mul_nonneg (by positivity) (gagliardoSeminorm_nonneg _ _ _ _))
  have hM_eq : ((M_cam : ℝ) / (c * (volume : Measure ℝ).real (closedBall (0 : ℝ) 1))) ^ p⁻¹ =
      (M_osc : ℝ) := by
    rw [hM_osc_coe, hvol1, gagliardoSeminorm_def, ← one_div,
      show (c : ℝ) * 2 = 1 / 2 by norm_num [c], div_div_eq_mul_div, div_one,
      Real.coe_toNNReal _ (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
      mul_right_comm (2 ^ (1 + p * s)) _ 2, mul_comm (2 ^ (1 + p * s)) 2,
      show (2 : ℝ) * 2 ^ (1 + p * s) = 2 ^ (2 + p * s) by
        conv_lhs => arg 1; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add two_pos]; ring_nf,
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
  have hdens : ∀ x ∈ Set.Ioo a b, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ 2 * ediam (Set.Ioo a b) →
      (c : ℝ≥0∞) * volume (closedBall x r) ≤ volume (closedBall x r ∩ Set.Ioo a b) :=
    fun _ hx _ hr hrd ↦ Ioo_measure_density hab hx hr hrd
  have hosc_dens : ∀ x ∈ Set.Ioo a b, ∀ r : ℝ, 0 < r →
      (c : ℝ≥0∞) * volume (closedBall x r) ≤ volume (closedBall x r ∩ Set.Ioo a b) →
      ⨍ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂volume.restrict (Set.Ioo a b)‖
          ∂volume.restrict (Set.Ioo a b) ≤ M_osc * r ^ (α : ℝ) := fun x hx r hr hd ↦ by
    rw [← hM_eq]
    exact TauCeti.MeasureTheory.setAverage_norm_sub_le_of_campanatoSeminormPow_le
      hp hc hcam_le hx hr hd
  have hholder :=
    TauCeti.MeasureTheory.holderOnWith_preciseRepresentative_restrict_of_setAverage_norm_sub_le
      hα_pos hc hint.locallyIntegrable hdens
      (fun x hx r hr hrd ↦ hosc_dens x hx r hr (hdens x hx r hr hrd))
  have hpref_nn :
      0 ≤ 2 * 2 ^ (α : ℝ) * (2 ^ finrank ℝ ℝ / ((c : ℝ) * (1 - 2 ^ (-(α : ℝ))))) := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-(α : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos))
    positivity
  have hconst_eq : Real.toNNReal (2 * 2 ^ (α : ℝ) *
      (2 ^ finrank ℝ ℝ / ((c : ℝ) * (1 - 2 ^ (-(α : ℝ)))))) * M_osc =
      Real.toNNReal (morreyHolderPrefactor p s * gagliardoSeminorm p s (Set.Ioo a b) f) := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hpref_nn, hM_osc_coe, Real.coe_toNNReal _
      (mul_nonneg (morreyHolderPrefactor_pos hp hsp).le (gagliardoSeminorm_nonneg _ _ _ _))]
    simp only [morreyHolderPrefactor, hα_coe, c]; norm_num; ring
  refine ⟨hconst_eq ▸ hholder, fun x hx ↦ ?_⟩
  have hdens_ba : ∀ r, 0 < r → r ≤ b - a →
      (c : ℝ≥0∞) * volume (closedBall x r) ≤ volume (closedBall x r ∩ Set.Ioo a b) := by
    intro r hr hrb
    have hmul : (c : ℝ≥0∞) * volume (closedBall x r) = ENNReal.ofReal (r / 2) := by
      rw [Real.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ≥0))]
      congr 1; norm_num [c]; ring
    rw [hmul]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
      ((by rw [min_eq_right hrb] : ENNReal.ofReal r = ENNReal.ofReal (min (b - a) r)).symm ▸
        measure_closedBall_inter_Ioo_ge hx hr)
  open TauCeti.MeasureTheory in
  exact
    tendsto_setAverage_closedBall_restrict_preciseRepresentative_of_setAverage_norm_sub_le
      hα_pos (sub_pos.mpr hab) hc
      hdens_ba (fun r hr hrb ↦ hosc_dens x hx r hr (hdens_ba r hr hrb))

/-- **1D Fractional Morrey–Campanato Embedding**: there exists `C > 0` depending only on `p` and
`s` (`1 ≤ p`, `1 < s * p`) such that for every `a < b` and every `f : ℝ → ℝ` locally integrable on
`(a, b)` with finite `W^{s,p}(a, b)` Gagliardo energy, the precise representative of `f` on `(a, b)`
is `(s - 1 / p)`-Hölder continuous on `(a, b)` with constant
`C * gagliardoSeminorm p s (Ioo a b) f`. -/
theorem exists_holderOnWith_preciseRepresentative_Ioo {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → ∀ {f : ℝ → ℝ},
      LocallyIntegrableOn f (Set.Ioo a b) volume → gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤ →
      HolderOnWith (Real.toNNReal (C * gagliardoSeminorm p s (Set.Ioo a b) f))
        (Real.toNNReal (s - 1 / p))
        (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f)
        (Set.Ioo a b) :=
  ⟨morreyHolderPrefactor p s, morreyHolderPrefactor_pos hp hsp, fun {_ _} hab {_} hl hf ↦
    (preciseRepresentative_Ioo_properties hab hp hsp hl hf).1⟩

end OneDimMorrey

/-! ### Canonical Endpoint Trace Values, `[a, b]` Extension, and Linearity -/

section EndpointTraces

/-- Canonical left-endpoint trace `u(a⁺)` on `(a, b)`. -/
def intervalTraceLeft (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  limUnder (𝓝[>] a)
    (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f)

/-- Canonical right-endpoint trace `u(b⁻)` on `(a, b)`. -/
def intervalTraceRight (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  limUnder (𝓝[<] b)
    (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f)

theorem intervalTraceLeft_def (a b : ℝ) (f : ℝ → ℝ) :
    intervalTraceLeft a b f = limUnder (𝓝[>] a)
      (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f) := rfl

theorem intervalTraceRight_def (a b : ℝ) (f : ℝ → ℝ) :
    intervalTraceRight a b f = limUnder (𝓝[<] b)
      (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f) := rfl

theorem intervalTraceLeft_congr_ae {a b : ℝ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    intervalTraceLeft a b f = intervalTraceLeft a b g := by
  rw [intervalTraceLeft_def, intervalTraceLeft_def,
    TauCeti.MeasureTheory.preciseRepresentative_congr_ae h]

theorem intervalTraceRight_congr_ae {a b : ℝ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    intervalTraceRight a b f = intervalTraceRight a b g := by
  rw [intervalTraceRight_def, intervalTraceRight_def,
    TauCeti.MeasureTheory.preciseRepresentative_congr_ae h]

/-- Continuous extension of the precise representative of `f` on `(a, b)` to `[a, b]` and `ℝ`. -/
def intervalContinuousRep (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then intervalTraceLeft a b f
  else if b ≤ t then intervalTraceRight a b f
  else TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f t

theorem intervalContinuousRep_def (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    intervalContinuousRep a b f t =
      if t ≤ a then intervalTraceLeft a b f
      else if b ≤ t then intervalTraceRight a b f
      else TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f t := rfl

theorem intervalContinuousRep_left {a b : ℝ} (f : ℝ → ℝ) :
    intervalContinuousRep a b f a = intervalTraceLeft a b f := by simp [intervalContinuousRep_def]

theorem intervalContinuousRep_right {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    intervalContinuousRep a b f b = intervalTraceRight a b f := by
  simp [intervalContinuousRep_def, not_le.mpr hab]

theorem intervalContinuousRep_eq_of_mem_Ioo {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (f : ℝ → ℝ) :
    intervalContinuousRep a b f t =
      TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f t := by
  simp [intervalContinuousRep_def, not_le.mpr ht.1, not_le.mpr ht.2]

private lemma tendsto_nhdsGT_of_holderOnWith {a b : ℝ} (hab : a < b) {K α : ℝ≥0} (hα : 0 < α)
    {u : ℝ → ℝ} (hu : HolderOnWith K α u (Set.Ioo a b)) :
    ∃ l : ℝ, Tendsto u (𝓝[>] a) (𝓝 l) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  set δ₀ : ℝ := (ε / (2 * ((K : ℝ) + 1))) ^ (α : ℝ)⁻¹
  have hδ₀_pos : 0 < δ₀ := by positivity
  set δ : ℝ := min (b - a) δ₀
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hab) hδ₀_pos
  have hsub : Set.Ioo a (a + δ) ⊆ Set.Ioo a b := fun x hx ↦
    ⟨hx.1, hx.2.trans_le (by linarith [min_le_left (b - a) δ₀])⟩
  refine ⟨u '' Set.Ioo a (a + δ),
    Filter.image_mem_map (Ioo_mem_nhdsGT (lt_add_of_pos_right a hδ_pos)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hdist_xy : dist x y ≤ δ₀ := by
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩).trans (min_le_right _ _)
  have hpow : dist x y ^ (α : ℝ) ≤ ε / (2 * ((K : ℝ) + 1)) :=
    (Real.rpow_le_rpow dist_nonneg hdist_xy (NNReal.coe_pos.mpr hα).le).trans_eq
      (Real.rpow_inv_rpow (by positivity) (NNReal.coe_pos.mpr hα).ne')
  calc dist (u x) (u y) ≤ (K : ℝ) * dist x y ^ (α : ℝ) := hu.dist_le (hsub hx) (hsub hy)
    _ ≤ (K : ℝ) * (ε / (2 * ((K : ℝ) + 1))) := mul_le_mul_of_nonneg_left hpow K.coe_nonneg
    _ ≤ ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma tendsto_nhdsLT_of_holderOnWith {a b : ℝ} (hab : a < b) {K α : ℝ≥0} (hα : 0 < α)
    {u : ℝ → ℝ} (hu : HolderOnWith K α u (Set.Ioo a b)) :
    ∃ l : ℝ, Tendsto u (𝓝[<] b) (𝓝 l) := by
  let v : ℝ → ℝ := fun t ↦ u (a + b - t)
  have hv : HolderOnWith K α v (Set.Ioo a b) := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hx' : a + b - x ∈ Set.Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : a + b - y ∈ Set.Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hdx : dist (a + b - x) (a + b - y) = dist x y := by
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm]; congr 1; ring
    simpa only [v, hdx] using hu.dist_le hx' hy'
  obtain ⟨l, hl⟩ := tendsto_nhdsGT_of_holderOnWith hab hα hv
  have hmap : Tendsto (fun t : ℝ ↦ a + b - t) (𝓝[<] b) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_sub_left (a + b)).continuousAt (x := b)).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change a < a + b - t; linarith [mem_Iio.mp ht]
  exact ⟨l, (hl.comp hmap).congr fun t ↦ by simp [v]⟩

/-- The precise representative of `f` on `(a, b)` converges to `intervalTraceLeft a b f` as
`t → a⁺`. -/
theorem tendsto_preciseRepresentative_Ioo_nhdsGT
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    Tendsto (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f)
      (𝓝[>] a) (𝓝 (intervalTraceLeft a b f)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα : 0 < Real.toNNReal (s - 1 / p) := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by rw [sub_nonneg, div_le_iff₀ hp0]; linarith)]
    rw [sub_pos, div_lt_iff₀ hp0]; linarith
  exact tendsto_nhds_limUnder (tendsto_nhdsGT_of_holderOnWith hab hα
    (preciseRepresentative_Ioo_properties hab hp hsp hf_loc hf_fin).1)

/-- The precise representative of `f` on `(a, b)` converges to `intervalTraceRight a b f` as
`t → b⁻`. -/
theorem tendsto_preciseRepresentative_Ioo_nhdsLT
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    Tendsto (TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f)
      (𝓝[<] b) (𝓝 (intervalTraceRight a b f)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα : 0 < Real.toNNReal (s - 1 / p) := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by rw [sub_nonneg, div_le_iff₀ hp0]; linarith)]
    rw [sub_pos, div_lt_iff₀ hp0]; linarith
  exact tendsto_nhds_limUnder (tendsto_nhdsLT_of_holderOnWith hab hα
    (preciseRepresentative_Ioo_properties hab hp hsp hf_loc hf_fin).1)

theorem ae_eq_intervalContinuousRep_Ioo
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    f =ᵐ[volume.restrict (Set.Ioo a b)] intervalContinuousRep a b f :=
  (ae_eq_preciseRepresentative_Ioo hab hp hs hf_loc hf_fin).trans
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (intervalContinuousRep_eq_of_mem_Ioo ht f).symm)

/-- The continuous extension `intervalContinuousRep a b f` is `(s - 1 / p)`-Hölder continuous on
the closed interval `[a, b]` with constant `C * gagliardoSeminorm p s (Set.Ioo a b) f`. -/
theorem exists_holderOnWith_Icc_intervalContinuousRep {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → ∀ {f : ℝ → ℝ},
      LocallyIntegrableOn f (Set.Ioo a b) volume → gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤ →
      HolderOnWith (Real.toNNReal (C * gagliardoSeminorm p s (Set.Ioo a b) f))
        (Real.toNNReal (s - 1 / p)) (intervalContinuousRep a b f) (Set.Icc a b) := by
  refine ⟨morreyHolderPrefactor p s, morreyHolderPrefactor_pos hp hsp,
    fun {a b} hab {f} hf_loc hf_fin ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα_pos : 0 < s - 1 / p := by rw [sub_pos, div_lt_iff₀ hp0]; linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hhol := (preciseRepresentative_Ioo_properties hab hp hsp hf_loc hf_fin).1
  have hL := tendsto_preciseRepresentative_Ioo_nhdsGT hab hp hsp hf_loc hf_fin
  have hR := tendsto_preciseRepresentative_Ioo_nhdsLT hab hp hsp hf_loc hf_fin
  have hstep0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep_lt : ∀ n : ℕ, 0 < (b - a) / ((n : ℝ) + 2) ∧ (b - a) / ((n : ℝ) + 2) < b - a :=
    fun n ↦ ⟨div_pos hba (by positivity),
      div_lt_self hba (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  set u := TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) f
  set ū := intervalContinuousRep a b f
  have seq_approx : ∀ x ∈ Set.Icc a b, ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ Set.Ioo a b) ∧
      Tendsto seq atTop (𝓝 x) ∧ Tendsto (fun n ↦ u (seq n)) atTop (𝓝 (ū x)) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hxa_eq | hxa
    · refine ⟨fun n ↦ a + (b - a) / ((n : ℝ) + 2),
        fun n ↦ ⟨by linarith [(hstep_lt n).1], by linarith [(hstep_lt n).2]⟩,
        by simpa [← hxa_eq] using tendsto_const_nhds.add hstep0, ?_⟩
      dsimp only [ū]; rw [← hxa_eq, intervalContinuousRep_left]
      exact hL.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hstep0,
        Eventually.of_forall fun n ↦ by change a < a + _; linarith [(hstep_lt n).1]⟩)
    · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · refine ⟨fun n ↦ b - (b - a) / ((n : ℝ) + 2),
          fun n ↦ ⟨by linarith [(hstep_lt n).2], by linarith [(hstep_lt n).1]⟩,
          by simpa [hxb_eq] using tendsto_const_nhds.sub hstep0, ?_⟩
        dsimp only [ū]; rw [hxb_eq, intervalContinuousRep_right hab]
        exact hR.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub hstep0,
          Eventually.of_forall fun n ↦ by change _ < b; linarith [(hstep_lt n).1]⟩)
      · exact ⟨fun _ ↦ x, fun _ ↦ ⟨hxa, hxb⟩, tendsto_const_nhds, by
          dsimp only [ū]; rw [intervalContinuousRep_eq_of_mem_Ioo ⟨hxa, hxb⟩]
          exact tendsto_const_nhds⟩
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  obtain ⟨sx, hsx_mem, hsx_lim, hux_lim⟩ := seq_approx x hx
  obtain ⟨sy, hsy_mem, hsy_lim, huy_lim⟩ := seq_approx y hy
  set K₀ := (Real.toNNReal (morreyHolderPrefactor p s * gagliardoSeminorm p s (Set.Ioo a b) f) : ℝ)
  have h_rhs_lim : Tendsto (fun n ↦ K₀ * dist (sx n) (sy n) ^ (Real.toNNReal (s - 1 / p) : ℝ))
      atTop (𝓝 (K₀ * dist x y ^ (Real.toNNReal (s - 1 / p) : ℝ))) :=
    tendsto_const_nhds.mul ((hsx_lim.dist hsy_lim).rpow_const
      (Or.inr (by rw [Real.coe_toNNReal _ hα_pos.le]; exact hα_pos.le)))
  exact le_of_tendsto_of_tendsto (hux_lim.dist huy_lim) h_rhs_lim
    (Eventually.of_forall fun n ↦ hhol.dist_le (hsx_mem n) (hsy_mem n))

/-- The continuous extension `intervalContinuousRep a b f` is globally continuous on `ℝ`. -/
theorem continuous_intervalContinuousRep
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    Continuous (intervalContinuousRep a b f) := by
  obtain ⟨_, _, hC⟩ := exists_holderOnWith_Icc_intervalContinuousRep hp hsp
  have hα_pos : 0 < Real.toNNReal (s - 1 / p) := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by rw [sub_nonneg, div_le_iff₀ hp0]; linarith)]
    rw [sub_pos, div_lt_iff₀ hp0]; linarith
  have hcont_Icc := (hC hab hf_loc hf_fin).continuousOn hα_pos
  have hcont_Iic : ContinuousOn (intervalContinuousRep a b f) (Set.Iic a) :=
    (continuousOn_const (c := intervalTraceLeft a b f)).congr fun t ht ↦ by
      simp [intervalContinuousRep_def, Set.mem_Iic.mp ht]
  have hcont_Ici : ContinuousOn (intervalContinuousRep a b f) (Set.Ici b) :=
    (continuousOn_const (c := intervalTraceRight a b f)).congr fun t ht ↦ by
      simp [intervalContinuousRep_def, Set.mem_Ici.mp ht,
        not_le.mpr (hab.trans_le (Set.mem_Ici.mp ht))]
  have hcont_Iic_b : ContinuousOn (intervalContinuousRep a b f) (Set.Iic b) := by
    rw [show Set.Iic b = Set.Iic a ∪ Set.Icc a b by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun h ↦ (le_total t a).imp id fun h2 ↦ ⟨h2, h⟩,
        fun h ↦ h.elim (·.trans hab.le) fun p ↦ p.2⟩]
    exact hcont_Iic.union_of_isClosed hcont_Icc isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic b ∪ Set.Ici b by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
    exact le_total t b]
  exact hcont_Iic_b.union_of_isClosed hcont_Ici isClosed_Iic isClosed_Ici

private lemma intervalTraceLeft_eq_of_tendsto_average {a b v : ℝ} (hab : a < b) {h L : ℝ → ℝ}
    (havg : ∀ x ∈ Set.Ioo a b,
      Tendsto (fun r ↦ ⨍ y in closedBall x r, h y ∂volume.restrict (Set.Ioo a b))
        (𝓝[>] 0) (𝓝 (L x)))
    (hL : Tendsto L (𝓝[>] a) (𝓝 v)) : intervalTraceLeft a b h = v := by
  have hev : L =ᶠ[𝓝[>] a]
      TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) h := by
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact (TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto (havg x hx)).symm
  exact (hL.congr' hev).limUnder_eq

private lemma tendsto_average_Ioo_of_continuousOn {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    Tendsto (fun r ↦ ⨍ y in closedBall x r, g y ∂volume.restrict (Set.Ioo a b))
      (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hsub₁⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (Icc_mem_nhds hx.1 hx.2)) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))]
    with r hr
  have hball_sub : closedBall x r ⊆ Set.Ioo a b := fun y hy ↦ by
    have hyx := abs_le.mp (by simpa [Real.dist_eq] using mem_closedBall.mp hy)
    have hrx := lt_min_iff.mp (hr.2.trans_le (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  have hvol_pos : (volume.restrict (Set.Ioo a b)) (closedBall x r) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.mpr hball_sub,
      Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by linarith [hr.1])).ne'
  have hvol_top : (volume.restrict (Set.Ioo a b)) (closedBall x r) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.mpr hball_sub,
      Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  have hg_int : IntegrableOn g (closedBall x r) (volume.restrict (Set.Ioo a b)) := by
    rw [IntegrableOn, Measure.restrict_restrict_of_subset hball_sub]
    exact (hg.mono (hball_sub.trans Ioo_subset_Icc_self)).integrableOn_compact
      (isCompact_closedBall x r)
  have hmem : ∀ᵐ y ∂(volume.restrict (Set.Ioo a b)).restrict (closedBall x r),
      g y ∈ closedBall (g x) (ε / 2) :=
    ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦
      (hsub₁ ((mem_closedBall.mp hy).trans_lt (hr.2.trans_le (min_le_left _ _)))).le
  exact (mem_closedBall.mp (Convex.set_average_mem (convex_closedBall (g x) (ε / 2))
    isClosed_closedBall hvol_pos hvol_top hmem hg_int)).trans_lt (half_lt_self hε)

theorem intervalTraceLeft_eq_of_continuousOn {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Set.Ioo a b)] g) (hg : ContinuousOn g (Set.Icc a b)) :
    intervalTraceLeft a b f = g a := by
  rw [intervalTraceLeft_congr_ae hf]
  refine intervalTraceLeft_eq_of_tendsto_average hab
    (fun x hx ↦ tendsto_average_Ioo_of_continuousOn hg hx) ?_
  have hle : 𝓝[>] a ≤ 𝓝[Set.Icc a b] a :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
  exact (hg a (left_mem_Icc.mpr hab.le)).tendsto.mono_left hle

theorem intervalTraceRight_eq_of_continuousOn {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Set.Ioo a b)] g) (hg : ContinuousOn g (Set.Icc a b)) :
    intervalTraceRight a b f = g b := by
  rw [intervalTraceRight_congr_ae hf, intervalTraceRight_def]
  have hev : (TauCeti.MeasureTheory.preciseRepresentative
      (volume.restrict (Set.Ioo a b)) g) =ᶠ[𝓝[<] b] g := by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto
      (tendsto_average_Ioo_of_continuousOn hg hx)
  have hle : 𝓝[<] b ≤ 𝓝[Set.Icc a b] b :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self)
  exact ((hg b (right_mem_Icc.mpr hab.le)).tendsto.mono_left hle).congr' hev.symm |>.limUnder_eq

private lemma preciseRepresentative_Ioo_zero (a b x : ℝ) :
    TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) (0 : ℝ → ℝ) x = 0 :=
  TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto (by simp)

@[simp]
theorem intervalTraceLeft_zero (a b : ℝ) : intervalTraceLeft a b 0 = 0 := by
  rw [intervalTraceLeft_def,
    show TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) (0 : ℝ → ℝ) = 0
      from funext (preciseRepresentative_Ioo_zero a b)]
  exact tendsto_const_nhds.limUnder_eq

@[simp]
theorem intervalTraceRight_zero (a b : ℝ) : intervalTraceRight a b 0 = 0 := by
  rw [intervalTraceRight_def,
    show TauCeti.MeasureTheory.preciseRepresentative (volume.restrict (Set.Ioo a b)) (0 : ℝ → ℝ) = 0
      from funext (preciseRepresentative_Ioo_zero a b)]
  exact tendsto_const_nhds.limUnder_eq

@[simp]
theorem intervalTraceLeft_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    intervalTraceLeft a b (fun _ ↦ c) = c :=
  intervalTraceLeft_eq_of_continuousOn hab .rfl continuousOn_const

@[simp]
theorem intervalTraceRight_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    intervalTraceRight a b (fun _ ↦ c) = c :=
  intervalTraceRight_eq_of_continuousOn hab .rfl continuousOn_const

/-- Time reversal `t ↦ a + b - t` preserves Lebesgue measure restricted to `(a, b)`. -/
lemma measurePreserving_sub_left_Ioo (a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ a + b - t)
      (volume.restrict (Set.Ioo a b)) (volume.restrict (Set.Ioo a b)) := by
  have hneg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    ⟨measurable_neg, by
      simpa [abs_neg, abs_one, ENNReal.ofReal_one, one_smul, neg_one_mul] using
        Real.smul_map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)⟩
  have hmp : MeasurePreserving (fun t : ℝ ↦ a + b - t) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left volume (a + b)).comp hneg
  have hpre : (fun t : ℝ ↦ a + b - t) ⁻¹' Set.Ioo a b = Set.Ioo a b := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hres := hmp.restrict_preimage (measurableSet_Ioo (a := a) (b := b))
  rwa [hpre] at hres

/-- Time reversal `t ↦ a + b - t` preserves the 1D Gagliardo energy on `(a, b)`. -/
lemma gagliardoEnergy_timeReverse (a b p s : ℝ) (f : ℝ → ℝ) :
    gagliardoEnergy p s (Set.Ioo a b) (fun t ↦ f (a + b - t)) =
      gagliardoEnergy p s (Set.Ioo a b) f := by
  have hmp := measurePreserving_sub_left_Ioo a b
  have hemb := (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
  rw [gagliardoEnergy_real_def, gagliardoEnergy_real_def]
  have hinner : ∀ x : ℝ, (∫⁻ y in Set.Ioo a b,
        ‖f (a + b - x) - f (a + b - y)‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s) ∂volume) =
      ∫⁻ z in Set.Ioo a b,
        ‖f (a + b - x) - f z‖ₑ ^ p / ‖(a + b - x) - z‖ₑ ^ (1 + p * s) ∂volume := fun x ↦ by
    have hcongr : (fun y : ℝ ↦ ‖f (a + b - x) - f (a + b - y)‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s)) =
        fun y ↦ ‖f (a + b - x) - f (a + b - y)‖ₑ ^ p /
          ‖(a + b - x) - (a + b - y)‖ₑ ^ (1 + p * s) := by
      ext y; rw [show (a + b - x) - (a + b - y) = -(x - y) by ring, eNorm_neg]
    rw [hcongr]
    exact hmp.lintegral_comp_emb hemb
      (fun z ↦ ‖f (a + b - x) - f z‖ₑ ^ p / ‖(a + b - x) - z‖ₑ ^ (1 + p * s))
  simp_rw [hinner]
  exact hmp.lintegral_comp_emb hemb
    (fun x' ↦ ∫⁻ z in Set.Ioo a b, ‖f x' - f z‖ₑ ^ p / ‖x' - z‖ₑ ^ (1 + p * s) ∂volume)

/-- Time reversal `t ↦ a + b - t` preserves local integrability on `(a, b)`. -/
lemma locallyIntegrableOn_timeReverse {a b : ℝ} {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ioo a b) volume) :
    LocallyIntegrableOn (fun t ↦ f (a + b - t)) (Set.Ioo a b) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed] at hf ⊢
  intro K hK_sub hK_comp
  have himg_sub : (fun t ↦ a + b - t) '' K ⊆ Set.Ioo a b := by
    rintro _ ⟨t, ht, rfl⟩; have htI := hK_sub ht; exact ⟨by linarith [htI.2], by linarith [htI.1]⟩
  have hpre : (fun t ↦ a + b - t) ⁻¹' ((fun t ↦ a + b - t) '' K) = K := by
    ext t; constructor
    · rintro ⟨s, hs, hst⟩; exact (by linarith : s = t) ▸ hs
    · intro ht; exact ⟨t, ht, rfl⟩
  have h1 : IntegrableOn f ((fun t ↦ a + b - t) '' K) (volume.restrict (Set.Ioo a b)) := by
    change Integrable f ((volume.restrict (Set.Ioo a b)).restrict ((fun t ↦ a + b - t) '' K))
    rw [Measure.restrict_restrict_of_subset himg_sub]
    exact hf _ himg_sub (hK_comp.image (continuous_const.sub continuous_id))
  have h2 := ((measurePreserving_sub_left_Ioo a b).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft (a + b)).measurableEmbedding).mpr h1
  change Integrable (fun t ↦ f (a + b - t)) (volume.restrict K)
  rw [← Measure.restrict_restrict_of_subset hK_sub, ← hpre]
  exact h2

theorem intervalTraceLeft_timeReverse
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    intervalTraceLeft a b (fun t ↦ f (a + b - t)) = intervalTraceRight a b f := by
  have hmp := measurePreserving_sub_left_Ioo a b
  have hemb := (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
  have hmap : Tendsto (fun t : ℝ ↦ a + b - t) (𝓝[>] a) (𝓝[<] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_sub_left (a + b)).continuousAt (x := a)).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change a + b - t < b; linarith [mem_Ioi.mp ht]
  refine intervalTraceLeft_eq_of_tendsto_average hab (fun x hx ↦ ?_)
    ((tendsto_preciseRepresentative_Ioo_nhdsLT hab hp hsp hf_loc hf_fin).comp hmap)
  have htend := (preciseRepresentative_Ioo_properties hab hp hsp hf_loc hf_fin).2 (a + b - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine htend.congr fun r ↦ ?_
  have hpre : (fun t ↦ a + b - t) ⁻¹' closedBall (a + b - x) r = closedBall x r := by
    ext t; simp only [Set.mem_preimage, mem_closedBall, Real.dist_eq]
    rw [show a + b - t - (a + b - x) = -(t - x) by ring, abs_neg]
  rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
    ← hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    ← hmp.setIntegral_preimage_emb hemb f (closedBall (a + b - x) r), hpre]

theorem intervalTraceRight_timeReverse
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    intervalTraceRight a b (fun t ↦ f (a + b - t)) = intervalTraceLeft a b f := by
  have h1 := intervalTraceLeft_timeReverse hab hp hsp (locallyIntegrableOn_timeReverse hf_loc)
    (by rw [gagliardoEnergy_timeReverse]; exact hf_fin)
  simpa [sub_sub_cancel] using h1.symm

theorem intervalTraceLeft_smul
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) (c : ℝ) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    intervalTraceLeft a b (c • f) = c * intervalTraceLeft a b f :=
  intervalTraceLeft_eq_of_tendsto_average hab
    (fun x hx ↦ ((preciseRepresentative_Ioo_properties hab hp hsp hf_loc hf_fin).2 x hx).const_mul
      c |>.congr fun r ↦ by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      simp_rw [Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring)
    ((tendsto_preciseRepresentative_Ioo_nhdsGT hab hp hsp hf_loc hf_fin).const_mul c)

theorem intervalTraceLeft_neg
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    intervalTraceLeft a b (-f) = -intervalTraceLeft a b f := by
  simpa [neg_one_smul] using intervalTraceLeft_smul hab hp hsp (-1) hf_loc hf_fin

theorem intervalTraceRight_smul
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) (c : ℝ) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    intervalTraceRight a b (c • f) = c * intervalTraceRight a b f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcf_loc : LocallyIntegrableOn (c • f) (Set.Ioo a b) volume := fun x hx ↦
    let ⟨t, ht, hft⟩ := hf_loc x hx; ⟨t, ht, hft.smul c⟩
  have hcf_fin : gagliardoEnergy p s (Set.Ioo a b) (c • f) ≠ ⊤ := by
    rw [gagliardoEnergy_smul hp0.le]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top) hf_fin
  rw [← intervalTraceLeft_timeReverse hab hp hsp hcf_loc hcf_fin,
    ← intervalTraceLeft_timeReverse hab hp hsp hf_loc hf_fin]
  exact intervalTraceLeft_smul hab hp hsp c (locallyIntegrableOn_timeReverse hf_loc)
    (by rw [gagliardoEnergy_timeReverse]; exact hf_fin)

theorem intervalTraceRight_neg
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤) :
    intervalTraceRight a b (-f) = -intervalTraceRight a b f := by
  simpa [neg_one_smul] using intervalTraceRight_smul hab hp hsp (-1) hf_loc hf_fin

theorem intervalTraceLeft_add
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤)
    (hg_loc : LocallyIntegrableOn g (Set.Ioo a b) volume)
    (hg_fin : gagliardoEnergy p s (Set.Ioo a b) g ≠ ⊤) :
    intervalTraceLeft a b (f + g) = intervalTraceLeft a b f + intervalTraceLeft a b g := by
  have hs0 : 0 ≤ s := (pos_of_mul_pos_left (zero_lt_one.trans hsp) (zero_lt_one.trans_le hp).le).le
  have hf_int := integrableOn_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top hab hp hs0
    hf_loc hf_fin
  have hg_int := integrableOn_Ioo_of_locallyIntegrableOn_of_gagliardoEnergy_ne_top hab hp hs0
    hg_loc hg_fin
  refine intervalTraceLeft_eq_of_tendsto_average hab (fun x hx ↦ ?_)
    ((tendsto_preciseRepresentative_Ioo_nhdsGT hab hp hsp hf_loc hf_fin).add
      (tendsto_preciseRepresentative_Ioo_nhdsGT hab hp hsp hg_loc hg_fin))
  refine (((preciseRepresentative_Ioo_properties hab hp hsp hf_loc hf_fin).2 x hx).add
    ((preciseRepresentative_Ioo_properties hab hp hsp hg_loc hg_fin).2 x hx)).congr fun r ↦ ?_
  have hf_sub : IntegrableOn f (closedBall x r) (volume.restrict (Set.Ioo a b)) := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall]
    exact hf_int.mono_set Set.inter_subset_right
  have hg_sub : IntegrableOn g (closedBall x r) (volume.restrict (Set.Ioo a b)) := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall]
    exact hg_int.mono_set Set.inter_subset_right
  exact (setAverage_add hf_sub hg_sub).symm

theorem intervalTraceRight_add
    {a b p s : ℝ} (hab : a < b) (hp : 1 ≤ p) (hsp : 1 < s * p) {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hf_fin : gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤)
    (hg_loc : LocallyIntegrableOn g (Set.Ioo a b) volume)
    (hg_fin : gagliardoEnergy p s (Set.Ioo a b) g ≠ ⊤) :
    intervalTraceRight a b (f + g) = intervalTraceRight a b f + intervalTraceRight a b g := by
  have hfg_fin : gagliardoEnergy p s (Set.Ioo a b) (f + g) ≠ ⊤ := by
    have h1 := gagliardoEnergy_add_le hp s (Set.Ioo a b) hf_loc.aestronglyMeasurable.aemeasurable
      (v := g)
    have h2p : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans_le hp).le
      (by norm_num)
    exact (h1.trans_lt (ENNReal.mul_lt_top h2p.lt_top
      (ENNReal.add_lt_top.mpr ⟨hf_fin.lt_top, hg_fin.lt_top⟩))).ne
  rw [← intervalTraceLeft_timeReverse hab hp hsp (hf_loc.add hg_loc) hfg_fin,
    ← intervalTraceLeft_timeReverse hab hp hsp hf_loc hf_fin,
    ← intervalTraceLeft_timeReverse hab hp hsp hg_loc hg_fin]
  exact intervalTraceLeft_add hab hp hsp (locallyIntegrableOn_timeReverse hf_loc)
    (by rw [gagliardoEnergy_timeReverse]; exact hf_fin)
    (locallyIntegrableOn_timeReverse hg_loc)
    (by rw [gagliardoEnergy_timeReverse]; exact hg_fin)

/-- **Endpoint difference bound** from the 1D fractional Morrey–Campanato embedding:
there exists `C > 0` depending only on `p` and `s` (`1 ≤ p`, `1 < s * p`) such that
`‖intervalTraceRight a b f - intervalTraceLeft a b f‖ₑ ^ p` is at most
`ENNReal.ofReal (C * (b - a) ^ (s * p - 1)) * gagliardoEnergy p s (Set.Ioo a b) f`. -/
theorem abs_intervalTraceRight_sub_left_rpow_le {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → ∀ {f : ℝ → ℝ},
      LocallyIntegrableOn f (Set.Ioo a b) volume → gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤ →
      ‖intervalTraceRight a b f - intervalTraceLeft a b f‖ₑ ^ p ≤
        ENNReal.ofReal (C * (b - a) ^ (s * p - 1)) * gagliardoEnergy p s (Set.Ioo a b) f := by
  obtain ⟨C₀, hC₀, hIcc⟩ := exists_holderOnWith_Icc_intervalContinuousRep hp hsp
  refine ⟨C₀ ^ p, Real.rpow_pos_of_pos hC₀ p, fun {a b} hab {f} hf_loc hf_fin ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdist := (hIcc hab hf_loc hf_fin).dist_le
    (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le)
  rw [intervalContinuousRep_right hab, intervalContinuousRep_left, Real.dist_eq, Real.dist_eq,
    abs_of_pos hba, Real.coe_toNNReal _ (mul_nonneg hC₀.le (gagliardoSeminorm_nonneg _ _ _ _)),
    Real.coe_toNNReal _ (by rw [sub_nonneg, div_le_iff₀ hp0]; linarith)] at hdist
  have hrpow := Real.rpow_le_rpow (abs_nonneg _) hdist hp0.le
  rw [Real.mul_rpow (mul_nonneg hC₀.le (gagliardoSeminorm_nonneg _ _ _ _))
      (Real.rpow_nonneg hba.le _),
    Real.mul_rpow hC₀.le (gagliardoSeminorm_nonneg _ _ _ _), ← Real.rpow_mul hba.le,
    show (s - 1 / p) * p = s * p - 1 by field_simp, gagliardoSeminorm_def,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow
  calc ‖intervalTraceRight a b f - intervalTraceLeft a b f‖ₑ ^ p
      = ENNReal.ofReal (|intervalTraceRight a b f - intervalTraceLeft a b f| ^ p) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    _ ≤ ENNReal.ofReal (C₀ ^ p * (gagliardoEnergy p s (Set.Ioo a b) f).toReal *
          (b - a) ^ (s * p - 1)) := ENNReal.ofReal_le_ofReal hrpow
    _ = ENNReal.ofReal (C₀ ^ p * (b - a) ^ (s * p - 1)) * gagliardoEnergy p s (Set.Ioo a b) f := by
        rw [mul_right_comm (C₀ ^ p),
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC₀.le _) (Real.rpow_nonneg hba.le _)),
          ENNReal.ofReal_toReal hf_fin]

end EndpointTraces

end Sobolev
