module

public import PaperLib.Probability.ParabolicSPDE.ParabolicFeffermanStein
public import PaperLib.Probability.ParabolicSPDE.StochasticSquareL2

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Average

/-!
# `ℓ²`-Valued Parabolic Calderón–Zygmund `Lᵖ` Estimates for the Stochastic Half-Kernel

Uniform `L^∞(ℓ²) → BMO_par` bound and full `Lᵖ` (`p ≥ 2`, `d : ℕ`) square-function
estimates for the stochastic half-order Bessel–heat kernel `N_u = N_u^{(0)} + N_u^{(1)}`,
built on `StochasticSquareL2` and `ParabolicFeffermanStein`.

## Main declarations

* `ProbabilityTheory.exists_parabolicSharpMaximal_stochasticLapSquareOp_le`
* `ProbabilityTheory.exists_lintegral_eStochasticLapSquareOp_rpow_le`
* `ProbabilityTheory.exists_lintegral_eStochasticSquareOp_rpow_le`
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Section 4: Uniform `L^∞(ℓ²) → BMO_par` bound for `eStochasticLapSquareOp` -/

section LapSquareBMO

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

private lemma volume_closedBall_le_pow (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 ≤ R) : volume (Metric.closedBall x₀ R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
  set B : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ∀ j : Fin d, y j ∈ Icc (x₀ j - R) (x₀ j + R)}
  have hsub : Metric.closedBall x₀ R ⊆ B := by
    intro y hy j
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hj : |y j - x₀ j| ≤ R := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - x₀) j).trans hy
    rw [abs_le] at hj
    exact ⟨by linarith, by linarith⟩
  have hvolB : volume B = ENNReal.ofReal ((2 * R) ^ d) := by
    have hpre : B = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun j : Fin d => Icc (x₀ j - R) (x₀ j + R)) := by
      ext y; simp only [B, mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_ofPred_eq]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    have hlen : ∀ j : Fin d, x₀ j + R - (x₀ j - R) = 2 * R := fun _ => by ring
    simp_rw [Real.volume_Icc, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]
  exact (measure_mono hsub).trans_eq hvolB

/-- Shifted-time representation of the Laplacian square-function slice: evaluating `H` at the same
space-time coordinate `(s, y)` for two points `w, w₀` in a parabolic cube. -/
private noncomputable def timeSliceLap (d : ℕ) (T : ℝ)
    (H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ × EuclideanSpace ℝ (Fin d))
    (p : ℝ × ℕ) : ℝ :=
  if p.1 ∈ Ioo (w.1 - T) w.1 then
    ∫ y : EuclideanSpace ℝ (Fin d), stochasticLapKernel d (w.1 - p.1) (w.2 - y) * H p.2 (p.1, y)
  else 0

private lemma measurable_timeSliceLap (d : ℕ) (T : ℝ)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ k, Measurable (H k))
    (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    Measurable (timeSliceLap d T H w) := by
  let E := EuclideanSpace ℝ (Fin d)
  refine measurable_from_prod_countable_left fun k => ?_
  have hm : Measurable (fun q : ℝ × E =>
      stochasticLapKernel d (w.1 - q.1) (w.2 - q.2) * H k (q.1, q.2)) :=
    ((measurable_stochasticLapKernel_uncurry d).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul
      (hH k)
  exact (hm.stronglyMeasurable.integral_prod_right.measurable).ite
    (measurableSet_Ioo.preimage measurable_id) measurable_const

private lemma eLpNorm_timeSliceLap_eq (d : ℕ) (T : ℝ)
    {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ k, Measurable (H k))
    (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    eLpNorm (timeSliceLap d T H w) 2 (volume.prod Measure.count) =
      eStochasticLapSquareOp d T H w := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm := measurable_timeSliceLap d T hH w
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
    lintegral_prod _ (hm.eNorm.pow_const (2 : ℝ)).aemeasurable]
  simp_rw [lintegral_count]
  rw [eStochasticLapSquareOp_def, eKernelSquareOp_def]
  congr 1
  rw [← lintegral_sub_left_eq_self (fun s : ℝ =>
    ∑' k : ℕ, ‖timeSliceLap d T H w (s, k)‖ₑ ^ (2 : ℝ)) w.1,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioo (0 : ℝ) T
  · have hs : w.1 - u ∈ Ioo (w.1 - T) w.1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [Set.indicator_of_mem hu]
    refine tsum_congr fun k => ?_
    simp only [timeSliceLap, hs, ↓reduceIte, sub_sub_cancel]
    congr 2
    rw [← integral_sub_left_eq_self (fun y : E =>
      stochasticLapKernel d u (w.2 - y) * H k (w.1 - u, y)) volume w.2]
    refine integral_congr_ae (.of_forall fun y => by simp only [sub_sub_cancel])
  · have hs : w.1 - u ∉ Ioo (w.1 - T) w.1 := fun h =>
      hu ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [Set.indicator_of_notMem hu, timeSliceLap, hs]

/-- Pointwise-in-`s` spatial `L¹` kernel difference bound for `w, w₀ ∈ Q` outside `Q*`. -/
private lemma stochasticLap_far_sec_le {T r t₀ Csp Ctm : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {w w₀ : ℝ × EuclideanSpace ℝ (Fin d)}
    (hr : 0 < r)
    (ht_lo : t₀ ≤ w.1) (ht_hi : w.1 < t₀ + r ^ 2)
    (ht0_lo : t₀ ≤ w₀.1) (ht0_hi : w₀.1 < t₀ + r ^ 2)
    (hx_dist : ‖w.2 - x₀‖ ≤ Real.sqrt d * r)
    (hx0_dist : ‖w₀.2 - x₀‖ ≤ Real.sqrt d * r)
    (hxx0_dist : ‖w.2 - w₀.2‖ ≤ Real.sqrt d * r)
    (hCsp : 0 < Csp)
    (hsp : ∀ u : ℝ, 0 < u → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticLapKernel d u (z - h) - stochasticLapKernel d u z| ≤
        Csp * ‖h‖ * u ^ (-1 : ℝ))
    (hCtm : 0 < Ctm)
    (htm : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticLapKernel d b z - stochasticLapKernel d a z| ≤
        Ctm * (b - a) * a ^ (-3 / 2 : ℝ))
    (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let R : ℝ := (2 * Real.sqrt d + 2) * r
    let Qstar : Set (ℝ × E) :=
      Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) ×ˢ Metric.closedBall x₀ R
    let Kdiff : ℝ × E → ℝ := fun q =>
      (if q.1 ∈ Ioo (w.1 - T) w.1 then stochasticLapKernel d (w.1 - q.1) (w.2 - q.2) else 0) -
      (if q.1 ∈ Ioo (w₀.1 - T) w₀.1 then
        stochasticLapKernel d (w₀.1 - q.1) (w₀.2 - q.2) else 0)
    (∫ y : E, (Qstarᶜ).indicator (fun q => |Kdiff q|) (s, y)) ^ 2 ≤
      (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator
        (fun _ => 4 * stochasticLapTailConst d ^ 2 / r ^ 2) s +
      (Iio (t₀ - 4 * r ^ 2)).indicator (fun s =>
        2 * Csp ^ 2 * (d : ℝ) * r ^ 2 * (t₀ - s) ^ (-2 : ℝ) +
        2 * Ctm ^ 2 * r ^ 4 * (t₀ - s) ^ (-3 : ℝ) +
        (Ioo (T - r ^ 2) T).indicator
          (fun _ => stochasticLapL1Const d ^ 2 / (4 * r ^ 2)) (t₀ - s)) s := by
  intro E R Qstar Kdiff
  set K := stochasticLapKernel d
  set φ : ℝ × E → ℝ := (Qstarᶜ).indicator fun q => |Kdiff q|
  set ψA : ℝ → ℝ := (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator
    fun _ => 4 * stochasticLapTailConst d ^ 2 / r ^ 2
  set ψB : ℝ → ℝ := (Iio (t₀ - 4 * r ^ 2)).indicator fun s =>
    2 * Csp ^ 2 * (d : ℝ) * r ^ 2 * (t₀ - s) ^ (-2 : ℝ) +
    2 * Ctm ^ 2 * r ^ 4 * (t₀ - s) ^ (-3 : ℝ) +
    (Ioo (T - r ^ 2) T).indicator (fun _ => stochasticLapL1Const d ^ 2 / (4 * r ^ 2)) (t₀ - s)
  have hL1p := stochasticLapL1Const_pos d
  have hTp := stochasticLapTailConst_pos d
  have hI_nn : 0 ≤ ∫ y : E, φ (s, y) := integral_nonneg fun y => by
    by_cases hq : (s, y) ∈ Qstar <;> simp [φ, hq]
  by_cases hs_hi : t₀ + r ^ 2 < s
  · have h0 : ∀ y : E, φ (s, y) = 0 := fun y => by
      have h1 : s ∉ Ioo (w.1 - T) w.1 := fun h => by linarith [h.2]
      have h2 : s ∉ Ioo (w₀.1 - T) w₀.1 := fun h => by linarith [h.2]
      have hKd : Kdiff (s, y) = 0 := by simp only [Kdiff, h1, h2, ↓reduceIte, sub_self]
      by_cases hq : (s, y) ∈ Qstar <;> simp [φ, hq, hKd]
    have hnn : 0 ≤ ψA s + ψB s := by
      have hs1 : s ∉ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) := fun h => by linarith [h.2]
      have hs2 : s ∉ Iio (t₀ - 4 * r ^ 2) := fun h => by
        have : s < t₀ - 4 * r ^ 2 := h; nlinarith
      simp [ψA, ψB, hs1, hs2]
    simpa [h0] using hnn
  push Not at hs_hi
  by_cases hs_mid : t₀ - 4 * r ^ 2 ≤ s
  · -- Region A: `s ∈ [t₀ - 4 r², t₀ + r²]`
    have hs_mem : s ∈ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) := ⟨hs_mid, hs_hi⟩
    have hs_nmem : s ∉ Iio (t₀ - 4 * r ^ 2) := fun h => by
      have : s < t₀ - 4 * r ^ 2 := h; linarith
    rw [show ψB s = 0 by simp [ψB, hs_nmem], add_zero, show ψA s =
      4 * stochasticLapTailConst d ^ 2 / r ^ 2 by simp [ψA, hs_mem]]
    set Sout : Set E := {y : E | R < ‖y - x₀‖}
    have hSout_m : MeasurableSet Sout := measurableSet_lt measurable_const
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    have htail_one : ∀ (u : ℝ × E), ‖u.2 - x₀‖ ≤ Real.sqrt d * r →
        Integrable (Sout.indicator fun y : E =>
          |if s ∈ Ioo (u.1 - T) u.1 then K (u.1 - s) (u.2 - y) else 0|) volume ∧
        ∫ y : E, Sout.indicator (fun y : E =>
          |if s ∈ Ioo (u.1 - T) u.1 then K (u.1 - s) (u.2 - y) else 0|) y ≤
            stochasticLapTailConst d / r := fun u hu_dist => by
      by_cases hsu : s ∈ Ioo (u.1 - T) u.1
      · have hpos : 0 < u.1 - s := by linarith [hsu.2]
        have hint : Integrable (Sout.indicator fun y : E => |K (u.1 - s) (u.2 - y)|) volume :=
          (((integrable_stochasticLapKernel hpos).comp_sub_left u.2).norm).indicator hSout_m
        refine ⟨by simpa [hsu] using hint, ?_⟩
        simp only [hsu, ↓reduceIte]
        have hdom : ∀ y : E, Sout.indicator (fun y : E => |K (u.1 - s) (u.2 - y)|) y ≤
            ({z : E | 2 * r ≤ ‖z‖}).indicator (fun z => |K (u.1 - s) z|) (u.2 - y) := by
          intro y
          by_cases hy : y ∈ Sout
          · have hnorm : 2 * r ≤ ‖u.2 - y‖ := by
              have htri : ‖y - x₀‖ ≤ ‖y - u.2‖ + ‖u.2 - x₀‖ := by
                simpa using norm_sub_le_norm_sub_add_norm_sub y u.2 x₀
              rw [norm_sub_rev y u.2] at htri
              have hRgt : R < ‖y - x₀‖ := hy
              simp only [R] at hRgt; nlinarith [Real.sqrt_nonneg d]
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hnorm]
          · rw [Set.indicator_of_notMem hy]
            exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
        have hmS : MeasurableSet {z : E | 2 * r ≤ ‖z‖} :=
          measurableSet_le measurable_const continuous_norm.measurable
        have hdom_int : Integrable (fun y : E => ({z : E | 2 * r ≤ ‖z‖}).indicator
            (fun z => |K (u.1 - s) z|) (u.2 - y)) volume :=
          (((integrable_stochasticLapKernel hpos).norm).indicator hmS).comp_sub_left u.2
        calc ∫ y : E, Sout.indicator (fun y => |K (u.1 - s) (u.2 - y)|) y
            ≤ ∫ y : E, ({z : E | 2 * r ≤ ‖z‖}).indicator
                (fun z => |K (u.1 - s) z|) (u.2 - y) := integral_mono hint hdom_int hdom
          _ = ∫ z in {z : E | 2 * r ≤ ‖z‖}, |K (u.1 - s) z| := by
              rw [integral_sub_left_eq_self _ volume u.2, integral_indicator hmS]
          _ ≤ stochasticLapTailConst d / r :=
              setIntegral_abs_stochasticLapKernel_le_of_norm_ge hpos hr
      · have hzero : (Sout.indicator fun y : E =>
            |if s ∈ Ioo (u.1 - T) u.1 then K (u.1 - s) (u.2 - y) else 0|) = 0 := by
          ext y; simp [hsu]
        rw [hzero]
        exact ⟨integrable_zero _ _ _, by simp only [Pi.zero_apply, integral_zero]; positivity⟩
    obtain ⟨hint1, hI1⟩ := htail_one w hx_dist
    obtain ⟨hint2, hI2⟩ := htail_one w₀ hx0_dist
    have hpt_A : ∀ y : E, φ (s, y) ≤
        Sout.indicator (fun y : E =>
          |if s ∈ Ioo (w.1 - T) w.1 then K (w.1 - s) (w.2 - y) else 0|) y +
        Sout.indicator (fun y : E =>
          |if s ∈ Ioo (w₀.1 - T) w₀.1 then K (w₀.1 - s) (w₀.2 - y) else 0|) y := by
      intro y
      by_cases hy : R < ‖y - x₀‖
      · have hq : (s, y) ∉ Qstar := fun h => by
          have hb : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2
          linarith
        simp only [φ, Kdiff, K, Set.indicator_of_mem (show (s, y) ∈ Qstarᶜ from hq),
          Set.indicator_of_mem (show y ∈ Sout from hy)]
        exact abs_sub _ _
      · have hq : (s, y) ∈ Qstar :=
          ⟨hs_mem, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
        simp [φ, Sout, hq, hy]
    have hI_le : ∫ y : E, φ (s, y) ≤ 2 * stochasticLapTailConst d / r := by
      calc ∫ y : E, φ (s, y)
          ≤ ∫ y : E, (Sout.indicator (fun y : E =>
              |if s ∈ Ioo (w.1 - T) w.1 then K (w.1 - s) (w.2 - y) else 0|) y +
            Sout.indicator (fun y : E =>
              |if s ∈ Ioo (w₀.1 - T) w₀.1 then K (w₀.1 - s) (w₀.2 - y) else 0|) y) :=
            integral_mono_of_nonneg (.of_forall fun y => by
              by_cases hq : (s, y) ∈ Qstar <;> simp [φ, hq]) (hint1.add hint2) (.of_forall hpt_A)
        _ ≤ stochasticLapTailConst d / r + stochasticLapTailConst d / r := by
            rw [integral_add hint1 hint2]; exact add_le_add hI1 hI2
        _ = 2 * stochasticLapTailConst d / r := by ring
    calc (∫ y : E, φ (s, y)) ^ 2
        ≤ (2 * stochasticLapTailConst d / r) ^ 2 := by nlinarith
      _ = 4 * stochasticLapTailConst d ^ 2 / r ^ 2 := by ring
  · -- Region B: `s < t₀ - 4 r²`
    push Not at hs_mid
    have hs_mem : s ∈ Iio (t₀ - 4 * r ^ 2) := hs_mid
    have hs_nmem : s ∉ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) := fun h => by linarith [h.1]
    rw [show ψA s = 0 by simp [ψA, hs_nmem], zero_add]
    simp only [ψB, Set.indicator_of_mem hs_mem]
    set τ : ℝ := t₀ - s
    have hτ_gt : 4 * r ^ 2 < τ := by simp [τ]; linarith
    have hτ_pos : 0 < τ := by nlinarith
    have hts_ge : τ ≤ w.1 - s := by simp [τ]; linarith
    have ht0s_ge : τ ≤ w₀.1 - s := by simp [τ]; linarith
    have hts_pos : 0 < w.1 - s := hτ_pos.trans_le hts_ge
    have ht0s_pos : 0 < w₀.1 - s := hτ_pos.trans_le ht0s_ge
    have hφ_eq : ∀ y : E, φ (s, y) = |Kdiff (s, y)| := fun y =>
      Set.indicator_of_mem (show (s, y) ∉ Qstar from fun h => by linarith [h.1.1]) _
    simp_rw [hφ_eq]
    have htail_nn : 0 ≤ (Ioo (T - r ^ 2) T).indicator
        (fun _ => stochasticLapL1Const d ^ 2 / (4 * r ^ 2)) τ :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    have hmain_nn : 0 ≤ 2 * Csp ^ 2 * (d : ℝ) * r ^ 2 * τ ^ (-2 : ℝ) +
        2 * Ctm ^ 2 * r ^ 4 * τ ^ (-3 : ℝ) := by positivity
    by_cases h1 : w.1 - s < T <;> by_cases h2 : w₀.1 - s < T
    · -- Subcase B1: both `w.1 - s < T` and `w₀.1 - s < T`
      have hm1 : s ∈ Ioo (w.1 - T) w.1 := ⟨by linarith, by linarith⟩
      have hm2 : s ∈ Ioo (w₀.1 - T) w₀.1 := ⟨by linarith, by linarith⟩
      have hK_eq : ∀ y : E, |Kdiff (s, y)| ≤
          |K (w.1 - s) (w.2 - y) - K (w.1 - s) (w₀.2 - y)| +
          |K (w.1 - s) (w₀.2 - y) - K (w₀.1 - s) (w₀.2 - y)| := fun y => by
        simp only [Kdiff, K, hm1, hm2, ↓reduceIte]; exact abs_sub_le _ _ _
      have hint_sp : Integrable (fun y : E =>
          |K (w.1 - s) (w.2 - y) - K (w.1 - s) (w₀.2 - y)|) volume :=
        (((integrable_stochasticLapKernel hts_pos).comp_sub_left w.2).sub
          ((integrable_stochasticLapKernel hts_pos).comp_sub_left w₀.2)).norm
      have hint_tm : Integrable (fun y : E =>
          |K (w.1 - s) (w₀.2 - y) - K (w₀.1 - s) (w₀.2 - y)|) volume :=
        (((integrable_stochasticLapKernel hts_pos).comp_sub_left w₀.2).sub
          ((integrable_stochasticLapKernel ht0s_pos).comp_sub_left w₀.2)).norm
      have hsp_bd : ∫ y : E, |K (w.1 - s) (w.2 - y) - K (w.1 - s) (w₀.2 - y)| ≤
          Csp * Real.sqrt d * r * τ ^ (-1 : ℝ) := by
        have htr : ∫ y : E, |K (w.1 - s) (w.2 - y) - K (w.1 - s) (w₀.2 - y)| =
            ∫ z : E, |K (w.1 - s) (z - (w₀.2 - w.2)) - K (w.1 - s) z| := by
          rw [← integral_sub_left_eq_self (fun y : E =>
            |K (w.1 - s) (w.2 - y) - K (w.1 - s) (w₀.2 - y)|) volume w₀.2]
          refine integral_congr_ae (.of_forall fun z => ?_)
          dsimp only
          have hsub : w.2 - (w₀.2 - z) = z - (w₀.2 - w.2) := by abel
          rw [hsub, sub_sub_cancel]
        rw [htr]
        have h1' := hsp (w.1 - s) hts_pos (w₀.2 - w.2)
        rw [norm_sub_rev] at h1'
        have hpow : (w.1 - s) ^ (-1 : ℝ) ≤ τ ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hτ_pos hts_ge (by norm_num)
        calc ∫ z : E, |K (w.1 - s) (z - (w₀.2 - w.2)) - K (w.1 - s) z|
            ≤ Csp * ‖w.2 - w₀.2‖ * (w.1 - s) ^ (-1 : ℝ) := h1'
          _ ≤ Csp * (Real.sqrt d * r) * τ ^ (-1 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hxx0_dist hCsp.le) hpow
                (by positivity) (by positivity)
          _ = Csp * Real.sqrt d * r * τ ^ (-1 : ℝ) := by ring
      have htm_bd : ∫ y : E, |K (w.1 - s) (w₀.2 - y) - K (w₀.1 - s) (w₀.2 - y)| ≤
          Ctm * r ^ 2 * τ ^ (-3 / 2 : ℝ) := by
        rw [integral_sub_left_eq_self (fun z : E =>
          |K (w.1 - s) z - K (w₀.1 - s) z|) volume w₀.2]
        set a : ℝ := min (w.1 - s) (w₀.1 - s)
        set b : ℝ := max (w.1 - s) (w₀.1 - s)
        have ha_ge : τ ≤ a := le_min hts_ge ht0s_ge
        have ha_pos : 0 < a := hτ_pos.trans_le ha_ge
        have hab : a ≤ b := min_le_max
        have hba : b - a ≤ r ^ 2 := by
          simp only [a, b, max_sub_min_eq_abs]
          rw [abs_le]; constructor <;> linarith
        have hb2a : b ≤ 2 * a := by linarith
        have hsymm : ∀ z : E, |K (w.1 - s) z - K (w₀.1 - s) z| = |K b z - K a z| := fun z => by
          rcases le_total (w.1 - s) (w₀.1 - s) with hle | hle
          · simp [a, b, min_eq_left hle, max_eq_right hle, abs_sub_comm]
          · simp [a, b, min_eq_right hle, max_eq_left hle]
        simp_rw [hsymm]
        have hpow : a ^ (-3 / 2 : ℝ) ≤ τ ^ (-3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hτ_pos ha_ge (by norm_num)
        calc ∫ z : E, |K b z - K a z|
            ≤ Ctm * (b - a) * a ^ (-3 / 2 : ℝ) := htm a b ha_pos hab hb2a
          _ ≤ Ctm * r ^ 2 * τ ^ (-3 / 2 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hba hCtm.le) hpow
                (by positivity) (by positivity)
      have hI_le : ∫ y : E, |Kdiff (s, y)| ≤
          Csp * Real.sqrt d * r * τ ^ (-1 : ℝ) + Ctm * r ^ 2 * τ ^ (-3 / 2 : ℝ) := by
        calc ∫ y : E, |Kdiff (s, y)|
            ≤ ∫ y : E, (|K (w.1 - s) (w.2 - y) - K (w.1 - s) (w₀.2 - y)| +
                |K (w.1 - s) (w₀.2 - y) - K (w₀.1 - s) (w₀.2 - y)|) :=
              integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hint_sp.add hint_tm)
                (.of_forall hK_eq)
          _ ≤ Csp * Real.sqrt d * r * τ ^ (-1 : ℝ) + Ctm * r ^ 2 * τ ^ (-3 / 2 : ℝ) := by
              rw [integral_add hint_sp hint_tm]; exact add_le_add hsp_bd htm_bd
      have hsq1 : (Csp * Real.sqrt d * r * τ ^ (-1 : ℝ)) ^ 2 =
          Csp ^ 2 * (d : ℝ) * r ^ 2 * τ ^ (-2 : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
          ← Real.rpow_natCast (τ ^ (-1 : ℝ)), ← Real.rpow_mul hτ_pos.le,
          show (-1 : ℝ) * (2 : ℕ) = -2 by norm_num]
      have hsq2 : (Ctm * r ^ 2 * τ ^ (-3 / 2 : ℝ)) ^ 2 = Ctm ^ 2 * r ^ 4 * τ ^ (-3 : ℝ) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (τ ^ (-3 / 2 : ℝ)),
          ← Real.rpow_mul hτ_pos.le, show (-3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num]
      have hI_nn' : 0 ≤ ∫ y : E, |Kdiff (s, y)| := integral_nonneg fun _ => abs_nonneg _
      have hquad : (∫ y : E, |Kdiff (s, y)|) ^ 2 ≤
          2 * (Csp * Real.sqrt d * r * τ ^ (-1 : ℝ)) ^ 2 +
          2 * (Ctm * r ^ 2 * τ ^ (-3 / 2 : ℝ)) ^ 2 := by
        set A1 := Csp * Real.sqrt d * r * τ ^ (-1 : ℝ)
        set A2 := Ctm * r ^ 2 * τ ^ (-3 / 2 : ℝ)
        exact (pow_le_pow_left₀ hI_nn' hI_le 2).trans (by nlinarith [sq_nonneg (A1 - A2)])
      rw [hsq1, hsq2] at hquad; linarith
    · -- Subcase B2a: `w.1 - s < T` and `T ≤ w₀.1 - s`
      push Not at h2
      have hm1 : s ∈ Ioo (w.1 - T) w.1 := ⟨by linarith, by linarith⟩
      have hm2 : s ∉ Ioo (w₀.1 - T) w₀.1 := fun h => by linarith [h.1]
      have hτ_mem : τ ∈ Ioo (T - r ^ 2) T :=
        ⟨by simp [τ]; linarith, by simp [τ]; linarith⟩
      have hK_eq : ∀ y : E, |Kdiff (s, y)| = |K (w.1 - s) (w.2 - y)| := fun y => by
        simp only [Kdiff, K, hm1, hm2, ↓reduceIte, sub_zero]
      simp_rw [hK_eq]
      rw [integral_sub_left_eq_self (fun z : E => |K (w.1 - s) z|) volume w.2,
        Set.indicator_of_mem hτ_mem]
      have hI_le : ∫ z : E, |K (w.1 - s) z| ≤ stochasticLapL1Const d / (2 * r) := by
        calc ∫ z : E, |K (w.1 - s) z|
            ≤ stochasticLapL1Const d * (w.1 - s) ^ (-1 / 2 : ℝ) :=
              integral_abs_stochasticLapKernel_le hts_pos
          _ ≤ stochasticLapL1Const d * (4 * r ^ 2) ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)) hL1p.le
          _ = stochasticLapL1Const d / (2 * r) := by
              rw [show (4 * r ^ 2 : ℝ) = (2 * r) ^ (2 : ℕ) by ring,
                ← Real.rpow_natCast (2 * r) 2, ← Real.rpow_mul (by positivity),
                show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
                div_eq_mul_inv]
      have hsq : (∫ z : E, |K (w.1 - s) z|) ^ 2 ≤ stochasticLapL1Const d ^ 2 / (4 * r ^ 2) :=
        (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hI_le 2).trans_eq (by ring)
      linarith
    · -- Subcase B2b: `T ≤ w.1 - s` and `w₀.1 - s < T`
      push Not at h1
      have hm1 : s ∉ Ioo (w.1 - T) w.1 := fun h => by linarith [h.1]
      have hm2 : s ∈ Ioo (w₀.1 - T) w₀.1 := ⟨by linarith, by linarith⟩
      have hτ_mem : τ ∈ Ioo (T - r ^ 2) T :=
        ⟨by simp [τ]; linarith, by simp [τ]; linarith⟩
      have hK_eq : ∀ y : E, |Kdiff (s, y)| = |K (w₀.1 - s) (w₀.2 - y)| := fun y => by
        simp only [Kdiff, K, hm1, hm2, ↓reduceIte, zero_sub, abs_neg]
      simp_rw [hK_eq]
      rw [integral_sub_left_eq_self (fun z : E => |K (w₀.1 - s) z|) volume w₀.2,
        Set.indicator_of_mem hτ_mem]
      have hI_le : ∫ z : E, |K (w₀.1 - s) z| ≤ stochasticLapL1Const d / (2 * r) := by
        calc ∫ z : E, |K (w₀.1 - s) z|
            ≤ stochasticLapL1Const d * (w₀.1 - s) ^ (-1 / 2 : ℝ) :=
              integral_abs_stochasticLapKernel_le ht0s_pos
          _ ≤ stochasticLapL1Const d * (4 * r ^ 2) ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)) hL1p.le
          _ = stochasticLapL1Const d / (2 * r) := by
              rw [show (4 * r ^ 2 : ℝ) = (2 * r) ^ (2 : ℕ) by ring,
                ← Real.rpow_natCast (2 * r) 2, ← Real.rpow_mul (by positivity),
                show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
                div_eq_mul_inv]
      have hsq : (∫ z : E, |K (w₀.1 - s) z|) ^ 2 ≤ stochasticLapL1Const d ^ 2 / (4 * r ^ 2) :=
        (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hI_le 2).trans_eq (by ring)
      linarith
    · -- Subcase B0: both `T ≤ w.1 - s` and `T ≤ w₀.1 - s`
      push Not at h1 h2
      have hm1 : s ∉ Ioo (w.1 - T) w.1 := fun h => by linarith [h.1]
      have hm2 : s ∉ Ioo (w₀.1 - T) w₀.1 := fun h => by linarith [h.1]
      have h0 : ∀ y : E, |Kdiff (s, y)| = 0 := fun y => by
        simp only [Kdiff, hm1, hm2, ↓reduceIte, sub_self, abs_zero]
      simp_rw [h0]; rw [integral_zero, zero_pow two_ne_zero]; linarith

/-- Integrated far-field oscillation bound in `L²(ℝ × ℕ)` for `timeSliceLap` on a cube. -/
private lemma stochasticLap_far_oscillation_le {T r t₀ M Csp Ctm : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {w w₀ : ℝ × EuclideanSpace ℝ (Fin d)}
    (hr : 0 < r) (hM : 0 ≤ M)
    (ht_lo : t₀ ≤ w.1) (ht_hi : w.1 < t₀ + r ^ 2)
    (ht0_lo : t₀ ≤ w₀.1) (ht0_hi : w₀.1 < t₀ + r ^ 2)
    (hx_dist : ‖w.2 - x₀‖ ≤ Real.sqrt d * r)
    (hx0_dist : ‖w₀.2 - x₀‖ ≤ Real.sqrt d * r)
    (hxx0_dist : ‖w.2 - w₀.2‖ ≤ Real.sqrt d * r)
    (hCsp : 0 < Csp)
    (hsp : ∀ u : ℝ, 0 < u → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticLapKernel d u (z - h) - stochasticLapKernel d u z| ≤
        Csp * ‖h‖ * u ^ (-1 : ℝ))
    (hCtm : 0 < Ctm)
    (htm : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticLapKernel d b z - stochasticLapKernel d a z| ≤
        Ctm * (b - a) * a ^ (-3 / 2 : ℝ))
    {Hfar : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hHfar_m : ∀ k, Measurable (Hfar k))
    (hHfar_bd : ∀ q, seqL2ENorm Hfar q ≤ ENNReal.ofReal M)
    (hHfar_zero : ∀ k q, q ∈ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) ×ˢ
      Metric.closedBall x₀ ((2 * Real.sqrt d + 2) * r) → Hfar k q = 0) :
    eLpNorm (timeSliceLap d T Hfar w - timeSliceLap d T Hfar w₀) 2 (volume.prod Measure.count) ≤
      ENNReal.ofReal (Real.sqrt (20 * stochasticLapTailConst d ^ 2 +
        (1 / 2) * Csp ^ 2 * (d : ℝ) + (1 / 16) * Ctm ^ 2 +
        stochasticLapL1Const d ^ 2 / 4) * M) := by
  let E := EuclideanSpace ℝ (Fin d)
  set K := stochasticLapKernel d
  set R : ℝ := (2 * Real.sqrt d + 2) * r
  set Qstar : Set (ℝ × E) := Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) ×ˢ Metric.closedBall x₀ R
  have hQstar_m : MeasurableSet Qstar := measurableSet_Icc.prod measurableSet_closedBall
  set Kdiff : ℝ × E → ℝ := fun q =>
    (if q.1 ∈ Ioo (w.1 - T) w.1 then K (w.1 - q.1) (w.2 - q.2) else 0) -
    (if q.1 ∈ Ioo (w₀.1 - T) w₀.1 then K (w₀.1 - q.1) (w₀.2 - q.2) else 0)
  set φ : ℝ × E → ℝ := (Qstarᶜ).indicator fun q => |Kdiff q|
  set ψA : ℝ → ℝ := (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator
    fun _ => 4 * stochasticLapTailConst d ^ 2 / r ^ 2
  set ψB : ℝ → ℝ := (Iio (t₀ - 4 * r ^ 2)).indicator fun s =>
    2 * Csp ^ 2 * (d : ℝ) * r ^ 2 * (t₀ - s) ^ (-2 : ℝ) +
    2 * Ctm ^ 2 * r ^ 4 * (t₀ - s) ^ (-3 : ℝ) +
    (Ioo (T - r ^ 2) T).indicator (fun _ => stochasticLapL1Const d ^ 2 / (4 * r ^ 2)) (t₀ - s)
  set Csq : ℝ := 20 * stochasticLapTailConst d ^ 2 + (1 / 2) * Csp ^ 2 * (d : ℝ) +
    (1 / 16) * Ctm ^ 2 + stochasticLapL1Const d ^ 2 / 4
  have hL1p := stochasticLapL1Const_pos d
  have hTp := stochasticLapTailConst_pos d
  have hCsq_nn : 0 ≤ Csq := by positivity
  -- Pointwise-in-`s` Cauchy–Schwarz over `y` and `tsum` over `k`.
  have hs_bound : ∀ s : ℝ, ∑' k : ℕ,
      ‖timeSliceLap d T Hfar w (s, k) - timeSliceLap d T Hfar w₀ (s, k)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (ψA s + ψB s) := fun s => by
    have hQsec : MeasurableSet {y : E | (s, y) ∈ Qstarᶜ} :=
      hQstar_m.compl.preimage ((measurable_const (a := s)).prodMk measurable_id)
    have hφ_ind : (fun y : E => φ (s, y)) = ({y : E | (s, y) ∈ Qstarᶜ}).indicator
        (fun y : E => |Kdiff (s, y)|) := by
      ext y
      by_cases hy : (s, y) ∈ Qstarᶜ
      · rw [show φ (s, y) = |Kdiff (s, y)| from Set.indicator_of_mem hy _,
          Set.indicator_of_mem (show y ∈ {y : E | (s, y) ∈ Qstarᶜ} from hy)]
      · rw [show φ (s, y) = 0 from Set.indicator_of_notMem hy _,
          Set.indicator_of_notMem (show y ∉ {y : E | (s, y) ∈ Qstarᶜ} from hy)]
    have hφs_int : Integrable (fun y : E => φ (s, y)) volume := by
      have h1 : Integrable (fun y : E =>
          if s ∈ Ioo (w.1 - T) w.1 then K (w.1 - s) (w.2 - y) else 0) volume := by
        by_cases h : s ∈ Ioo (w.1 - T) w.1
        · have hpos : 0 < w.1 - s := by linarith [h.2]
          simpa [h] using (integrable_stochasticLapKernel hpos).comp_sub_left w.2
        · simp [h]
      have h2 : Integrable (fun y : E =>
          if s ∈ Ioo (w₀.1 - T) w₀.1 then K (w₀.1 - s) (w₀.2 - y) else 0) volume := by
        by_cases h : s ∈ Ioo (w₀.1 - T) w₀.1
        · have hpos : 0 < w₀.1 - s := by linarith [h.2]
          simpa [h] using (integrable_stochasticLapKernel hpos).comp_sub_left w₀.2
        · simp [h]
      rw [hφ_ind]; exact (h1.sub h2).norm.indicator hQsec
    have hφs_m : Measurable (fun y : E => ENNReal.ofReal (φ (s, y))) := by
      have hmK : Measurable (fun y : E => |Kdiff (s, y)|) := by
        have hm1 : Measurable (fun y : E =>
            if s ∈ Ioo (w.1 - T) w.1 then K (w.1 - s) (w.2 - y) else 0) := by
          by_cases h : s ∈ Ioo (w.1 - T) w.1
          · simp only [h, ↓reduceIte, K]
            exact (measurable_stochasticLapKernel_uncurry d).comp
              ((measurable_const (a := w.1 - s)).prodMk
                ((measurable_const (a := w.2)).sub measurable_id))
          · simp [h]
        have hm2 : Measurable (fun y : E =>
            if s ∈ Ioo (w₀.1 - T) w₀.1 then K (w₀.1 - s) (w₀.2 - y) else 0) := by
          by_cases h : s ∈ Ioo (w₀.1 - T) w₀.1
          · simp only [h, ↓reduceIte, K]
            exact (measurable_stochasticLapKernel_uncurry d).comp
              ((measurable_const (a := w₀.1 - s)).prodMk
                ((measurable_const (a := w₀.2)).sub measurable_id))
          · simp [h]
        exact continuous_abs.measurable.comp (hm1.sub hm2)
      rw [show (fun y : E => ENNReal.ofReal (φ (s, y))) =
        fun y => ENNReal.ofReal (({y : E | (s, y) ∈ Qstarᶜ}).indicator
          (fun y : E => |Kdiff (s, y)|) y) from by rw [← hφ_ind]]
      exact ENNReal.measurable_ofReal.comp (hmK.indicator hQsec)
    have hdiff_k : ∀ k : ℕ,
        ‖timeSliceLap d T Hfar w (s, k) - timeSliceLap d T Hfar w₀ (s, k)‖ₑ ^ (2 : ℝ) ≤
          (∫⁻ y : E, ENNReal.ofReal (φ (s, y))) *
            ∫⁻ y : E, ENNReal.ofReal (φ (s, y)) * ‖Hfar k (s, y)‖ₑ ^ (2 : ℝ) := by
      intro k
      have hHk_bd : ∀ y : E, ‖Hfar k (s, y)‖ ≤ M := fun y => by
        have h1 := (enorm_le_seqL2ENorm Hfar k (s, y)).trans (hHfar_bd (s, y))
        rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at h1
      have hint_w : Integrable (fun y : E =>
          (if s ∈ Ioo (w.1 - T) w.1 then K (w.1 - s) (w.2 - y) else 0) *
            Hfar k (s, y)) volume := by
        by_cases h : s ∈ Ioo (w.1 - T) w.1
        · have hpos : 0 < w.1 - s := by linarith [h.2]
          simp only [h, ↓reduceIte]
          have hK := (integrable_stochasticLapKernel (d := d) hpos).comp_sub_left w.2
          refine (hK.norm.mul_const M).mono' (hK.aestronglyMeasurable.mul
            ((hHfar_m k).comp ((measurable_const (a := s)).prodMk
              measurable_id)).aestronglyMeasurable)
            (.of_forall fun y => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hHk_bd y) (norm_nonneg _))
        · simp [h]
      have hint_w0 : Integrable (fun y : E =>
          (if s ∈ Ioo (w₀.1 - T) w₀.1 then K (w₀.1 - s) (w₀.2 - y) else 0) *
            Hfar k (s, y)) volume := by
        by_cases h : s ∈ Ioo (w₀.1 - T) w₀.1
        · have hpos : 0 < w₀.1 - s := by linarith [h.2]
          simp only [h, ↓reduceIte]
          have hK := (integrable_stochasticLapKernel (d := d) hpos).comp_sub_left w₀.2
          refine (hK.norm.mul_const M).mono' (hK.aestronglyMeasurable.mul
            ((hHfar_m k).comp ((measurable_const (a := s)).prodMk
              measurable_id)).aestronglyMeasurable)
            (.of_forall fun y => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hHk_bd y) (norm_nonneg _))
        · simp [h]
      have hsub_eq : timeSliceLap d T Hfar w (s, k) - timeSliceLap d T Hfar w₀ (s, k) =
          ∫ y : E, Kdiff (s, y) * Hfar k (s, y) := by
        have h1 : timeSliceLap d T Hfar w (s, k) = ∫ y : E,
            (if s ∈ Ioo (w.1 - T) w.1 then K (w.1 - s) (w.2 - y) else 0) * Hfar k (s, y) := by
          by_cases h : s ∈ Ioo (w.1 - T) w.1 <;> simp [timeSliceLap, K, h]; rfl
        have h2 : timeSliceLap d T Hfar w₀ (s, k) = ∫ y : E,
            (if s ∈ Ioo (w₀.1 - T) w₀.1 then K (w₀.1 - s) (w₀.2 - y) else 0) *
              Hfar k (s, y) := by
          by_cases h : s ∈ Ioo (w₀.1 - T) w₀.1 <;> simp [timeSliceLap, K, h]; rfl
        rw [h1, h2, ← integral_sub hint_w hint_w0]
        refine integral_congr_ae (.of_forall fun y => by simp only [Kdiff]; ring)
      have h1 : ‖timeSliceLap d T Hfar w (s, k) - timeSliceLap d T Hfar w₀ (s, k)‖ₑ ≤
          ∫⁻ y : E, ENNReal.ofReal (φ (s, y)) * ‖Hfar k (s, y)‖ₑ := by
        rw [hsub_eq]
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
        by_cases hq : (s, y) ∈ Qstar
        · rw [hHfar_zero k (s, y) hq, mul_zero, eNorm_zero, mul_zero]
        · rw [eNorm_mul, show φ (s, y) = |Kdiff (s, y)| from Set.indicator_of_mem hq _,
            Real.eNorm_eq_ofReal_abs]
      have hrew : ∀ y : E, ENNReal.ofReal (φ (s, y)) * ‖Hfar k (s, y)‖ₑ =
          (ENNReal.ofReal (φ (s, y)) ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (φ (s, y)) ^ (1 / 2 : ℝ) * ‖Hfar k (s, y)‖ₑ) := fun y => by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ)
          (by positivity) (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          ENNReal.rpow_one]
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (hφs_m.pow_const (1 / 2 : ℝ)).aemeasurable
        ((hφs_m.pow_const (1 / 2 : ℝ)).mul
          ((hHfar_m k).comp ((measurable_const (a := s)).prodMk measurable_id)).eNorm).aemeasurable
      simp only [Pi.mul_apply] at hcs
      have hsq := ENNReal.rpow_le_rpow (h1.trans ((lintegral_congr hrew).trans_le hcs)) zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      refine hsq.trans_eq ?_
      congr 1
      · refine lintegral_congr fun y => by
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      · refine lintegral_congr fun y => by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]; rfl
    have hφs_nn : ∀ y : E, 0 ≤ φ (s, y) := fun y => by
      by_cases hq : (s, y) ∈ Qstar <;> simp [φ, hq]
    calc ∑' k : ℕ,
            ‖timeSliceLap d T Hfar w (s, k) - timeSliceLap d T Hfar w₀ (s, k)‖ₑ ^ (2 : ℝ)
        ≤ ∑' k : ℕ, (∫⁻ y : E, ENNReal.ofReal (φ (s, y))) *
            ∫⁻ y : E, ENNReal.ofReal (φ (s, y)) * ‖Hfar k (s, y)‖ₑ ^ (2 : ℝ) :=
          tsum_le_tsum hdiff_k
      _ = (∫⁻ y : E, ENNReal.ofReal (φ (s, y))) *
            ∫⁻ y : E, ENNReal.ofReal (φ (s, y)) * seqL2ENorm Hfar (s, y) ^ (2 : ℝ) := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          have hm : ∀ k : ℕ, AEMeasurable
              (fun y : E => ENNReal.ofReal (φ (s, y)) * ‖Hfar k (s, y)‖ₑ ^ (2 : ℝ)) volume :=
            fun k => (hφs_m.mul (((hHfar_m k).comp ((measurable_const (a := s)).prodMk
              measurable_id)).eNorm.pow_const (2 : ℝ))).aemeasurable
          rw [← lintegral_tsum hm]
          refine lintegral_congr fun y => by rw [ENNReal.tsum_mul_left, seqL2ENorm_rpow_two]
      _ ≤ (∫⁻ y : E, ENNReal.ofReal (φ (s, y))) *
            ∫⁻ y : E, ENNReal.ofReal (φ (s, y)) * ENNReal.ofReal (M ^ 2) := by
          refine mul_le_mul_right (lintegral_mono fun y => mul_le_mul_right ?_ _) _
          rw [ENNReal.ofReal_pow hM, ← ENNReal.rpow_natCast]
          exact ENNReal.rpow_le_rpow (hHfar_bd (s, y)) zero_le_two
      _ = ENNReal.ofReal (M ^ 2) * (∫⁻ y : E, ENNReal.ofReal (φ (s, y))) ^ (2 : ℝ) := by
          set Iφ : ℝ≥0∞ := ∫⁻ y : E, ENNReal.ofReal (φ (s, y))
          rw [lintegral_mul_const _ hφs_m, mul_comm Iφ (ENNReal.ofReal (M ^ 2)), ← mul_assoc,
            mul_comm Iφ (ENNReal.ofReal (M ^ 2)), mul_assoc,
            show Iφ * Iφ = Iφ ^ (2 : ℝ) by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]]
      _ = ENNReal.ofReal (M ^ 2) * ENNReal.ofReal ((∫ y : E, φ (s, y)) ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hφs_int (.of_forall hφs_nn),
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hφs_nn) zero_le_two, Real.rpow_two]
      _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (ψA s + ψB s) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (stochasticLap_far_sec_le hr ht_lo ht_hi ht0_lo ht0_hi hx_dist hx0_dist hxx0_dist
              hCsp hsp hCtm htm s)) _
  -- Integrate `ψA + ψB` over `s : ℝ`.
  have hψA_int : Integrable ψA volume :=
    IntegrableOn.integrable_indicator ((integrableOn_const_iff (hC := eNorm_ne_top)).2
      (Or.inr measure_Icc_lt_top)) measurableSet_Icc
  have hψA_val : ∫ s : ℝ, ψA s = 20 * stochasticLapTailConst d ^ 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, show t₀ + r ^ 2 - (t₀ - 4 * r ^ 2) = 5 * r ^ 2 by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    field_simp; ring
  set g1 : ℝ → ℝ := (Ioi (4 * r ^ 2)).indicator fun u =>
    2 * Csp ^ 2 * (d : ℝ) * r ^ 2 * u ^ (-2 : ℝ)
  set g2 : ℝ → ℝ := (Ioi (4 * r ^ 2)).indicator fun u =>
    2 * Ctm ^ 2 * r ^ 4 * u ^ (-3 : ℝ)
  set g3 : ℝ → ℝ := (Ioi (4 * r ^ 2)).indicator fun u =>
    (Ioo (T - r ^ 2) T).indicator (fun _ => stochasticLapL1Const d ^ 2 / (4 * r ^ 2)) u
  have hg1_int : Integrable g1 volume := IntegrableOn.integrable_indicator
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)).const_mul _)
    measurableSet_Ioi
  have hg2_int : Integrable g2 volume := IntegrableOn.integrable_indicator
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by positivity)).const_mul _)
    measurableSet_Ioi
  have hg3_dom : Integrable ((Ioo (T - r ^ 2) T).indicator
      (fun _ => stochasticLapL1Const d ^ 2 / (4 * r ^ 2))) volume :=
    IntegrableOn.integrable_indicator ((integrableOn_const_iff (hC := eNorm_ne_top)).2
      (Or.inr measure_Ioo_lt_top)) measurableSet_Ioo
  have hg3_int : Integrable g3 volume := hg3_dom.indicator measurableSet_Ioi
  have hψB_eq : ψB = fun s => g1 (t₀ - s) + g2 (t₀ - s) + g3 (t₀ - s) := by
    ext s
    by_cases hs : s < t₀ - 4 * r ^ 2
    · have hu : t₀ - s ∈ Ioi (4 * r ^ 2) := by change 4 * r ^ 2 < t₀ - s; linarith
      simp [ψB, g1, g2, g3, show s ∈ Iio (t₀ - 4 * r ^ 2) from hs, hu]
    · have hu : t₀ - s ∉ Ioi (4 * r ^ 2) := fun h =>
        hs (by have : 4 * r ^ 2 < t₀ - s := h; linarith)
      simp [ψB, g1, g2, g3, show s ∉ Iio (t₀ - 4 * r ^ 2) from hs, hu]
  have hψB_int : Integrable ψB volume := by
    rw [hψB_eq]; exact ((hg1_int.add hg2_int).add hg3_int).comp_sub_left t₀
  have hg1_val : ∫ u : ℝ, g1 u = (1 / 2) * Csp ^ 2 * (d : ℝ) := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity),
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    field_simp; ring
  have hg2_val : ∫ u : ℝ, g2 u = (1 / 16) * Ctm ^ 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by positivity),
      show (-3 : ℝ) + 1 = -2 by norm_num,
      show (4 * r ^ 2 : ℝ) ^ (-2 : ℝ) = ((4 * r ^ 2) ^ (2 : ℕ))⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast (4 * r ^ 2) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num]
    have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    field_simp; ring
  have hg3_le : ∫ u : ℝ, g3 u ≤ stochasticLapL1Const d ^ 2 / 4 := by
    have hmono : ∫ u : ℝ, g3 u ≤
        ∫ u : ℝ, (Ioo (T - r ^ 2) T).indicator
          (fun _ => stochasticLapL1Const d ^ 2 / (4 * r ^ 2)) u := by
      refine integral_mono hg3_int hg3_dom fun u => ?_
      by_cases hu : u ∈ Ioi (4 * r ^ 2)
      · simp [g3, Set.indicator_of_mem hu]
      · rw [show g3 u = 0 by simp [g3, Set.indicator_of_notMem hu]]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    refine hmono.trans_eq ?_
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, show T - (T - r ^ 2) = r ^ 2 by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    field_simp
  have hψB_le : ∫ s : ℝ, ψB s ≤ (1 / 2) * Csp ^ 2 * (d : ℝ) + (1 / 16) * Ctm ^ 2 +
      stochasticLapL1Const d ^ 2 / 4 := by
    rw [hψB_eq, integral_sub_left_eq_self (fun u => g1 u + g2 u + g3 u) volume t₀,
      integral_add (f := fun u => g1 u + g2 u) (hg1_int.add hg2_int) hg3_int,
      integral_add hg1_int hg2_int, hg1_val, hg2_val]
    linarith
  have hψ_nn : ∀ s : ℝ, 0 ≤ ψA s + ψB s := fun s =>
    add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
      (Set.indicator_nonneg (fun s hs => by
        have hpos : 0 < t₀ - s := by have : s < t₀ - 4 * r ^ 2 := hs; nlinarith
        exact add_nonneg (add_nonneg (by positivity) (by positivity))
          (Set.indicator_nonneg (fun _ _ => by positivity) _)) _)
  have hm_diff := (measurable_timeSliceLap d T hHfar_m w).sub
    (measurable_timeSliceLap d T hHfar_m w₀)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm_diff.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
    lintegral_prod _ (hm_diff.eNorm.pow_const (2 : ℝ)).aemeasurable]
  simp_rw [lintegral_count]
  have hlint_le : ∫⁻ s : ℝ, ∑' k : ℕ,
        ‖timeSliceLap d T Hfar w (s, k) - timeSliceLap d T Hfar w₀ (s, k)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((Real.sqrt Csq * M) ^ 2) := by
    calc ∫⁻ s : ℝ, ∑' k : ℕ,
            ‖timeSliceLap d T Hfar w (s, k) - timeSliceLap d T Hfar w₀ (s, k)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (ψA s + ψB s) :=
          lintegral_mono hs_bound
      _ = ENNReal.ofReal (M ^ 2) * ∫⁻ s : ℝ, ENNReal.ofReal (ψA s + ψB s) :=
          lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp_aemeasurable
            (hψA_int.add hψB_int).aestronglyMeasurable.aemeasurable)
      _ = ENNReal.ofReal (M ^ 2 * ∫ s : ℝ, (ψA s + ψB s)) := by
          have hψ_int : Integrable (fun s : ℝ => ψA s + ψB s) volume := hψA_int.add hψB_int
          rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (.of_forall hψ_nn),
            ← ENNReal.ofReal_mul (sq_nonneg M)]
      _ ≤ ENNReal.ofReal (M ^ 2 * Csq) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
          rw [integral_add hψA_int hψB_int, hψA_val]; simp only [Csq]; linarith
      _ = ENNReal.ofReal ((Real.sqrt Csq * M) ^ 2) := by
          congr 1; rw [mul_pow, Real.sq_sqrt hCsq_nn]; ring
  have hpow := ENNReal.rpow_le_rpow hlint_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  refine hpow.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast (Real.sqrt Csq * M) 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]

/-- **Uniform `L^∞(ℓ²) → BMO_par` bound** for `eStochasticLapSquareOp d T` across `T > 0`. -/
theorem exists_parabolicSharpMaximal_stochasticLapSquareOp_le (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {T M : ℝ}, 0 < T → 0 ≤ M →
        ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ k, Measurable (H k)) →
          (∫⁻ w, seqL2ENorm H w ^ (2 : ℝ) ∂volume < ∞) →
          (∀ w, seqL2ENorm H w ≤ ENNReal.ofReal M) →
          ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
            parabolicSharpMaximal d (fun w => (eStochasticLapSquareOp d T H w).toReal) z ≤
              ENNReal.ofReal (B * M) := by
  obtain ⟨Csp, hCsp, hsp⟩ := exists_integral_abs_stochasticLapKernel_sub_space_le d
  obtain ⟨Ctm, hCtm, htm⟩ := exists_integral_abs_stochasticLapKernel_sub_time_le d
  let E := EuclideanSpace ℝ (Fin d)
  set Cnear : ℝ := Real.sqrt ((1 / 2) * (5 * (4 * Real.sqrt d + 4) ^ d))
  set Cfar : ℝ := Real.sqrt (20 * stochasticLapTailConst d ^ 2 +
    (1 / 2) * Csp ^ 2 * (d : ℝ) + (1 / 16) * Ctm ^ 2 + stochasticLapL1Const d ^ 2 / 4)
  set B : ℝ := 2 * (Cnear + Cfar)
  have hBpos : 0 < B := by
    have := stochasticLapTailConst_pos d
    have := stochasticLapL1Const_pos d
    have hCfar_pos : 0 < Cfar := Real.sqrt_pos.2 (by positivity)
    have hCnear_nn : 0 ≤ Cnear := Real.sqrt_nonneg _
    linarith
  refine ⟨B, hBpos, fun {T M} hT hM {H} hHm hHL2 hHM z => ?_⟩
  let f : ℝ × E → ℝ := fun w => (eStochasticLapSquareOp d T H w).toReal
  have hf_L2 : MemLp f 2 volume := memLp_toReal_eStochasticLapSquareOp d hT hHm hHL2
  refine parabolicSharpMaximal_le fun k => ?_
  set i := parabolicDyadicIndex d k z
  set Q := parabolicCube d k i
  have hQpos : volume Q ≠ 0 := (volume_parabolicCube_pos d k i).ne'
  have hQnt : volume Q ≠ ∞ := volume_parabolicCube_ne_top d k i
  have hQfin : volume Q < ∞ := lt_top_iff_ne_top.2 hQnt
  have hfi : IntegrableOn f Q volume := by
    have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQnt
    exact (hf_L2.restrict Q).integrable one_le_two
  set r : ℝ := (2 : ℝ) ^ k
  have hr : 0 < r := by positivity
  set t₀ : ℝ := (i.1 : ℝ) * r ^ 2
  set x₀ : E := WithLp.toLp 2 (fun j : Fin d => (i.2 j : ℝ) * r)
  set R : ℝ := (2 * Real.sqrt d + 2) * r
  have hR : 0 < R := by positivity
  set Qstar : Set (ℝ × E) := Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) ×ˢ Metric.closedBall x₀ R
  have hQstar_m : MeasurableSet Qstar := measurableSet_Icc.prod measurableSet_closedBall
  set Hnear : ℕ → ℝ × E → ℝ := fun j => Qstar.indicator (H j)
  set Hfar : ℕ → ℝ × E → ℝ := fun j => (Qstarᶜ).indicator (H j)
  have hHnear_m : ∀ j, Measurable (Hnear j) := fun j => (hHm j).indicator hQstar_m
  have hHfar_m : ∀ j, Measurable (Hfar j) := fun j => (hHm j).indicator hQstar_m.compl
  have hHnear_le : ∀ w, seqL2ENorm Hnear w ≤ seqL2ENorm H w := seqL2ENorm_indicator_le H
  have hHfar_le : ∀ w, seqL2ENorm Hfar w ≤ seqL2ENorm H w := seqL2ENorm_indicator_le H
  have hHnear_L2 : ∫⁻ w, seqL2ENorm Hnear w ^ (2 : ℝ) < ∞ :=
    (lintegral_mono fun w => ENNReal.rpow_le_rpow (hHnear_le w) zero_le_two).trans_lt hHL2
  have hHfar_L2 : ∫⁻ w, seqL2ENorm Hfar w ^ (2 : ℝ) < ∞ :=
    (lintegral_mono fun w => ENNReal.rpow_le_rpow (hHfar_le w) zero_le_two).trans_lt hHL2
  -- Pick `w₀ ∈ Q` where `eStochasticLapSquareOp d T Hfar w₀ < ∞`.
  have hfar_ae_fin : ∀ᵐ w ∂volume, eStochasticLapSquareOp d T Hfar w < ∞ :=
    ae_lt_top_eStochasticLapSquareOp d hT hHfar_m hHfar_L2
  have hQ_exists : ∃ w₀ ∈ Q, eStochasticLapSquareOp d T Hfar w₀ < ∞ := by
    by_contra hnone
    push Not at hnone
    have hsub : Q ⊆ {w | ¬ eStochasticLapSquareOp d T Hfar w < ∞} :=
      fun w hw => not_lt.2 (hnone w hw)
    exact hQpos (measure_mono_null hsub (ae_iff.1 hfar_ae_fin))
  obtain ⟨w₀, hw₀Q, hw₀_fin⟩ := hQ_exists
  set cQ : ℝ := (eStochasticLapSquareOp d T Hfar w₀).toReal
  -- Cube coordinate bounds for any `w ∈ Q`.
  have hcube_bd : ∀ w ∈ Q,
      t₀ ≤ w.1 ∧ w.1 < t₀ + r ^ 2 ∧ ‖w.2 - x₀‖ ≤ Real.sqrt d * r := by
    intro w hw
    simp only [Q, parabolicCube_eq_prod] at hw
    have hr2 : (2 : ℝ) ^ (2 * k) = r ^ 2 := by
      rw [mul_comm (2 : ℤ) k, zpow_mul, zpow_two, sq]
    refine ⟨by simpa [t₀, hr2] using hw.1.1, by
        have h2 := hw.1.2; rw [hr2, add_mul, one_mul] at h2; exact h2, ?_⟩
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin d, ‖w.2 j - x₀ j‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
      calc ∑ j : Fin d, ‖w.2 j - x₀ j‖ ^ 2
          ≤ ∑ _j : Fin d, r ^ 2 := Finset.sum_le_sum fun j _ => by
            have hj := hw.2 j (mem_univ j)
            have hx0j : x₀ j = (i.2 j : ℝ) * r := rfl
            rw [Real.norm_eq_abs, hx0j, sq_le_sq₀ (abs_nonneg _) hr.le, abs_le]
            exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
        _ = (d : ℝ) * r ^ 2 := by simp
    calc Real.sqrt (∑ j : Fin d, ‖w.2 j - x₀ j‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]
  obtain ⟨ht0_lo, ht0_hi, hx0_dist⟩ := hcube_bd w₀ hw₀Q
  -- Volume of `Q*` and near-field `L²` average.
  have hvol_Qstar : volume Qstar ≤ ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d) * volume Q := by
    rw [show volume Q = ENNReal.ofReal (r ^ (d + 2)) from volume_parabolicCube d k i,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show t₀ + r ^ 2 - (t₀ - 4 * r ^ 2) = 5 * r ^ 2 by ring]
    calc ENNReal.ofReal (5 * r ^ 2) * volume (Metric.closedBall x₀ R)
        ≤ ENNReal.ofReal (5 * r ^ 2) * ENNReal.ofReal ((2 * R) ^ d) :=
          mul_le_mul_right (volume_closedBall_le_pow x₀ hR.le) _
      _ = ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d * r ^ (d + 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have h2R : 2 * R = (4 * Real.sqrt d + 4) * r := by simp [R]; ring
          rw [h2R, mul_pow, pow_add]; ring
      _ = ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d) * ENNReal.ofReal (r ^ (d + 2)) :=
          ENNReal.ofReal_mul (by positivity)
  have hnear_avg : ⨍⁻ w in Q, eStochasticLapSquareOp d T Hnear w ∂volume ≤
      ENNReal.ofReal (Cnear * M) := by
    have hm_n : AEMeasurable (eStochasticLapSquareOp d T Hnear) volume :=
      (measurable_eKernelSquareOp (K := stochasticLapKernel d)
        (measurable_stochasticLapKernel_uncurry d) T hHnear_m).aemeasurable
    have hcs : (⨍⁻ w in Q, eStochasticLapSquareOp d T Hnear w ∂volume) ^ (2 : ℝ) ≤
        ⨍⁻ w in Q, eStochasticLapSquareOp d T Hnear w ^ (2 : ℝ) ∂volume := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
        Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const
        hm_n.restrict
      simp only [one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at h1
      have hsq := ENNReal.rpow_le_rpow h1 zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.div_le_iff (ENNReal.rpow_pos (volume_parabolicCube_pos d k i) hQnt).ne'
          (ENNReal.rpow_ne_top_of_nonneg zero_le_two hQnt),
        div_eq_mul_inv, mul_assoc,
        show (volume Q)⁻¹ * (volume Q) ^ (2 : ℝ) = volume Q by
          rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add (-1) 2 hQpos hQnt]; norm_num]
      simpa [mul_comm] using hsq
    have hsq_le : ⨍⁻ w in Q, eStochasticLapSquareOp d T Hnear w ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (Cnear * M) ^ (2 : ℝ) := by
      rw [setLAverage_eq, ENNReal.div_le_iff hQpos hQnt]
      have hHnear_int : ∫⁻ w, seqL2ENorm Hnear w ^ (2 : ℝ) ≤
          ENNReal.ofReal (M ^ 2) * volume Qstar := by
        calc ∫⁻ w, seqL2ENorm Hnear w ^ (2 : ℝ)
            ≤ ∫⁻ w, Qstar.indicator (fun _ => ENNReal.ofReal (M ^ 2)) w :=
              lintegral_mono fun w => by
                by_cases hw : w ∈ Qstar
                · rw [Set.indicator_of_mem hw, ENNReal.ofReal_pow hM, ← ENNReal.rpow_natCast]
                  exact ENNReal.rpow_le_rpow ((hHnear_le w).trans (hHM w)) zero_le_two
                · have h0 : seqL2ENorm Hnear w = 0 := seqL2ENorm_indicator_of_notMem H hw
                  simp [h0]
          _ = ENNReal.ofReal (M ^ 2) * volume Qstar := lintegral_indicator_const hQstar_m _
      calc ∫⁻ w in Q, eStochasticLapSquareOp d T Hnear w ^ (2 : ℝ)
          ≤ ∫⁻ w, eStochasticLapSquareOp d T Hnear w ^ (2 : ℝ) :=
            setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ w, seqL2ENorm Hnear w ^ (2 : ℝ) :=
            lintegral_sq_eStochasticLapSquareOp_le d hT fun j => (hHnear_m j).aestronglyMeasurable
        _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (M ^ 2) * volume Qstar) :=
            mul_le_mul_right hHnear_int _
        _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (M ^ 2) *
              (ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d) * volume Q)) :=
            mul_le_mul_right (mul_le_mul_right hvol_Qstar _) _
        _ = ENNReal.ofReal (Cnear * M) ^ (2 : ℝ) * volume Q := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
            congr 2; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 := ENNReal.rpow_le_rpow (hcs.trans hsq_le)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
      ENNReal.rpow_one, ENNReal.rpow_one] at h2
  -- Pointwise-a.e. oscillation bound on `Q`.
  have hosc_ae : ∀ᵐ w ∂(volume.restrict Q),
      ‖f w - cQ‖ₑ ≤ eStochasticLapSquareOp d T Hnear w + ENNReal.ofReal (Cfar * M) := by
    filter_upwards [ae_restrict_mem (measurableSet_parabolicCube d k i),
      ae_restrict_of_ae (ae_lt_top_eStochasticLapSquareOp d hT hHm hHL2),
      ae_restrict_of_ae (ae_lt_top_eStochasticLapSquareOp d hT hHnear_m hHnear_L2)]
      with w hwQ hw_fin hwn_fin
    obtain ⟨ht_lo, ht_hi, hx_dist⟩ := hcube_bd w hwQ
    have hxx0_dist : ‖w.2 - w₀.2‖ ≤ Real.sqrt d * r := by
      obtain ⟨_, hx⟩ := abs_sub_lt_of_mem_parabolicCube hwQ hw₀Q
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin d, ‖w.2 j - w₀.2 j‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
        calc ∑ j : Fin d, ‖w.2 j - w₀.2 j‖ ^ 2
            ≤ ∑ _j : Fin d, r ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [Real.norm_eq_abs, sq_le_sq₀ (abs_nonneg _) hr.le]
              exact (hx j).le
          _ = (d : ℝ) * r ^ 2 := by simp
      calc Real.sqrt (∑ j : Fin d, ‖w.2 j - w₀.2 j‖ ^ 2)
          ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]
    let ν : Measure (ℝ × ℕ) := volume.prod Measure.count
    have hfar_diff : eLpNorm (timeSliceLap d T Hfar w - timeSliceLap d T Hfar w₀) 2 ν ≤
        ENNReal.ofReal (Cfar * M) :=
      stochasticLap_far_oscillation_le hr hM ht_lo ht_hi ht0_lo ht0_hi hx_dist hx0_dist hxx0_dist
        hCsp hsp hCtm htm hHfar_m (fun q => (hHfar_le q).trans (hHM q))
        (fun j q hq => Set.indicator_of_notMem (not_not.2 hq) _)
    -- Split `timeSliceLap H w = timeSliceLap Hnear w + timeSliceLap Hfar w`.
    have hts_split : timeSliceLap d T H w = timeSliceLap d T Hnear w + timeSliceLap d T Hfar w := by
      ext ⟨s, j⟩
      by_cases hs : s ∈ Ioo (w.1 - T) w.1
      · simp only [Pi.add_apply, timeSliceLap, hs, ↓reduceIte]
        have hu0 : 0 < w.1 - s := by linarith [hs.2]
        have hK := (integrable_stochasticLapKernel hu0).comp_sub_left w.2
        have hint_sub : ∀ (G : ℕ → ℝ × E → ℝ), (∀ n, Measurable (G n)) →
            (∀ q, seqL2ENorm G q ≤ ENNReal.ofReal M) →
            Integrable (fun y : E =>
              stochasticLapKernel d (w.1 - s) (w.2 - y) * G j (s, y)) volume :=
          fun G hGm hGM => (hK.norm.mul_const M).mono'
            (hK.aestronglyMeasurable.mul ((hGm j).comp
              ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable)
            (.of_forall fun y => by
              rw [norm_mul]
              have h1 := (enorm_le_seqL2ENorm G j (s, y)).trans (hGM (s, y))
              rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at h1
              exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        rw [← integral_add (hint_sub Hnear hHnear_m fun q => (hHnear_le q).trans (hHM q))
          (hint_sub Hfar hHfar_m fun q => (hHfar_le q).trans (hHM q))]
        refine integral_congr_ae (.of_forall fun y => ?_)
        by_cases hq : (s, y) ∈ Qstar <;> simp [Hnear, Hfar, hq]
      · simp [timeSliceLap, hs]
    have htri1 : eStochasticLapSquareOp d T H w ≤
        eStochasticLapSquareOp d T Hnear w + eStochasticLapSquareOp d T Hfar w₀ +
          ENNReal.ofReal (Cfar * M) := by
      have h1 : eLpNorm (timeSliceLap d T H w) 2 ν ≤
          eLpNorm (timeSliceLap d T Hnear w) 2 ν + eLpNorm (timeSliceLap d T Hfar w) 2 ν := by
        rw [hts_split]; exact eLpNorm_add_le one_le_two
      have h2 : eLpNorm (timeSliceLap d T Hfar w) 2 ν ≤
          eLpNorm (timeSliceLap d T Hfar w₀) 2 ν +
            eLpNorm (timeSliceLap d T Hfar w - timeSliceLap d T Hfar w₀) 2 ν := by
        have heq : timeSliceLap d T Hfar w = timeSliceLap d T Hfar w₀ +
            (timeSliceLap d T Hfar w - timeSliceLap d T Hfar w₀) := by ext p; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le one_le_two
      rw [eLpNorm_timeSliceLap_eq d T hHm w, eLpNorm_timeSliceLap_eq d T hHnear_m w,
        eLpNorm_timeSliceLap_eq d T hHfar_m w] at h1
      rw [eLpNorm_timeSliceLap_eq d T hHfar_m w, eLpNorm_timeSliceLap_eq d T hHfar_m w₀] at h2
      calc eStochasticLapSquareOp d T H w
          ≤ eStochasticLapSquareOp d T Hnear w + eStochasticLapSquareOp d T Hfar w := h1
        _ ≤ eStochasticLapSquareOp d T Hnear w +
              (eStochasticLapSquareOp d T Hfar w₀ + ENNReal.ofReal (Cfar * M)) :=
            add_le_add_right (h2.trans (add_le_add_right hfar_diff _)) _
        _ = eStochasticLapSquareOp d T Hnear w + eStochasticLapSquareOp d T Hfar w₀ +
              ENNReal.ofReal (Cfar * M) := (add_assoc _ _ _).symm
    have htri2 : eStochasticLapSquareOp d T Hfar w₀ ≤
        eStochasticLapSquareOp d T H w + eStochasticLapSquareOp d T Hnear w +
          ENNReal.ofReal (Cfar * M) := by
      have heq : timeSliceLap d T Hfar w₀ =
          (timeSliceLap d T H w + (-timeSliceLap d T Hnear w)) +
            (-(timeSliceLap d T Hfar w - timeSliceLap d T Hfar w₀)) := by
        rw [hts_split]; ext p; simp
      have h1 : eLpNorm (timeSliceLap d T Hfar w₀) 2 ν ≤
          eLpNorm (timeSliceLap d T H w + (-timeSliceLap d T Hnear w)) 2 ν +
            eLpNorm (-(timeSliceLap d T Hfar w - timeSliceLap d T Hfar w₀)) 2 ν := by
        conv_lhs => rw [heq]
        exact eLpNorm_add_le one_le_two
      have h2 : eLpNorm (timeSliceLap d T H w + (-timeSliceLap d T Hnear w)) 2 ν ≤
          eLpNorm (timeSliceLap d T H w) 2 ν + eLpNorm (-timeSliceLap d T Hnear w) 2 ν :=
        eLpNorm_add_le one_le_two
      rw [eLpNorm_neg, eLpNorm_timeSliceLap_eq d T hHm w,
        eLpNorm_timeSliceLap_eq d T hHnear_m w] at h2
      rw [eLpNorm_neg, eLpNorm_timeSliceLap_eq d T hHfar_m w₀] at h1
      exact h1.trans (add_le_add h2 hfar_diff)
    have hreal1 : f w ≤ (eStochasticLapSquareOp d T Hnear w).toReal + cQ + Cfar * M := by
      have ht := ENNReal.add_ne_top.2 ⟨hwn_fin.ne, hw₀_fin.ne⟩
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht, ENNReal.ofReal_ne_top⟩) htri1
      rwa [ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_add hwn_fin.ne hw₀_fin.ne,
        ENNReal.toReal_ofReal (by positivity)] at this
    have hreal2 : cQ ≤ f w + (eStochasticLapSquareOp d T Hnear w).toReal + Cfar * M := by
      have ht := ENNReal.add_ne_top.2 ⟨hw_fin.ne, hwn_fin.ne⟩
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht, ENNReal.ofReal_ne_top⟩) htri2
      rwa [ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_add hw_fin.ne hwn_fin.ne,
        ENNReal.toReal_ofReal (by positivity)] at this
    have habs : |f w - cQ| ≤ (eStochasticLapSquareOp d T Hnear w).toReal + Cfar * M :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |f w - cQ|
        ≤ ENNReal.ofReal ((eStochasticLapSquareOp d T Hnear w).toReal + Cfar * M) :=
          ENNReal.ofReal_le_ofReal habs
      _ = eStochasticLapSquareOp d T Hnear w + ENNReal.ofReal (Cfar * M) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
            ENNReal.ofReal_toReal hwn_fin.ne]
  -- Convert oscillation around `cQ` to oscillation around `⨍ y in Q, f y`.
  set avgQ : ℝ := ⨍ y in Q, f y ∂volume
  have havg_cQ :
      ⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume ≤ ENNReal.ofReal ((Cnear + Cfar) * M) := by
    calc ⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume
        ≤ ⨍⁻ w in Q, (eStochasticLapSquareOp d T Hnear w +
            ENNReal.ofReal (Cfar * M)) ∂volume := by
          rw [setLAverage_eq, setLAverage_eq]
          exact ENNReal.div_le_div_right (lintegral_mono_ae hosc_ae) _
      _ = (⨍⁻ w in Q, eStochasticLapSquareOp d T Hnear w ∂volume) +
            ENNReal.ofReal (Cfar * M) := by
          rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const,
            lintegral_const, Measure.restrict_apply_univ, ENNReal.add_div,
            ENNReal.mul_div_cancel_right hQpos hQnt]
      _ ≤ ENNReal.ofReal (Cnear * M) + ENNReal.ofReal (Cfar * M) := add_le_add_left hnear_avg _
      _ = ENNReal.ofReal ((Cnear + Cfar) * M) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hmean_diff : ‖avgQ - cQ‖ₑ ≤ ⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume := by
    have heq : avgQ - cQ = ⨍ y in Q, (f y - cQ) ∂volume := by
      simp only [avgQ]
      rw [setAverage_eq, setAverage_eq,
        integral_sub hfi ((integrableOn_const_iff (hC := eNorm_ne_top)).2 (Or.inr hQfin)),
        smul_sub, setIntegral_const, Measure.real_def]
      simp only [smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_pos hQpos hQnt).ne', one_mul]
    rw [heq, setAverage_eq, setLAverage_eq, eNorm_smul, Real.eNorm_eq_ofReal (by positivity),
      Measure.real_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQpos hQnt),
      ENNReal.ofReal_toReal hQnt, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_left (eNorm_integral_le_lintegral_eNorm _) _
  have hsub_avg : ⨍⁻ w in Q, ‖f w - avgQ‖ₑ ∂volume ≤
      2 * ⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume := by
    have htri : ∀ w, ‖f w - avgQ‖ₑ ≤ ‖f w - cQ‖ₑ + ‖avgQ - cQ‖ₑ := fun w => by
      rw [show f w - avgQ = (f w - cQ) - (avgQ - cQ) by ring]; exact eNorm_sub_le
    calc ⨍⁻ w in Q, ‖f w - avgQ‖ₑ ∂volume
        ≤ ⨍⁻ w in Q, (‖f w - cQ‖ₑ + ‖avgQ - cQ‖ₑ) ∂volume := by
          rw [setLAverage_eq, setLAverage_eq]
          exact ENNReal.div_le_div_right (lintegral_mono htri) _
      _ = (⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume) + ‖avgQ - cQ‖ₑ := by
          rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const,
            lintegral_const, Measure.restrict_apply_univ, ENNReal.add_div,
            ENNReal.mul_div_cancel_right hQpos hQnt]
      _ ≤ (⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume) +
            ⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume := add_le_add_right hmean_diff _
      _ = 2 * ⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume := (two_mul _).symm
  calc ⨍⁻ w in Q, ‖f w - avgQ‖ₑ ∂volume
      ≤ 2 * ⨍⁻ w in Q, ‖f w - cQ‖ₑ ∂volume := hsub_avg
    _ ≤ 2 * ENNReal.ofReal ((Cnear + Cfar) * M) := mul_le_mul_right havg_cQ 2
    _ = ENNReal.ofReal (B * M) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1; simp only [B]; ring

end LapSquareBMO

/-! ### Section 5: Parabolic Fefferman–Stein interpolation and full `Lᵖ` bound (`p ≥ 2`) -/

section StochasticSquareLp

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- **Uniform `Lᵖ` (`p ≥ 2`) bound for the Laplacian stochastic square function `N_u^{(1)}`**:
there exists `C(d, p) > 0` independent of `T > 0` such that
`∫⁻ z, eStochasticLapSquareOp d T H z ^ p ≤ C * ∫⁻ z, seqL2ENorm H z ^ p`. -/
theorem exists_lintegral_eStochasticLapSquareOp_rpow_le (d : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 < T →
        ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ k, AEStronglyMeasurable (H k) volume) →
          ∫⁻ z, eStochasticLapSquareOp d T H z ^ p ∂volume ≤
            ENNReal.ofReal C * ∫⁻ z, seqL2ENorm H z ^ p ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  set K := stochasticLapKernel d
  rcases hp.eq_or_lt with rfl | hp2
  · exact ⟨1 / 2, by norm_num, fun {T} hT {H} hH =>
      lintegral_sq_eStochasticLapSquareOp_le d hT hH⟩
  obtain ⟨B, hBpos, hBMO⟩ := exists_parabolicSharpMaximal_stochasticLapSquareOp_le d
  set C : ℝ := parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p 1 B
  have hCpos : 0 < C :=
    mul_pos (parabolicFeffermanSteinConst_pos d p)
      (parabolicMarcinkiewiczConst_pos hp2 one_pos hBpos.le)
  refine ⟨C, hCpos, fun {T} hT {H} hH => ?_⟩
  let H' : ℕ → ℝ × E → ℝ := fun k => (hH k).mk (H k)
  have hH'm : ∀ k, Measurable (H' k) := fun k => (hH k).stronglyMeasurable_mk.measurable
  have hHeq : ∀ k, H k =ᵐ[volume] H' k := fun k => (hH k).ae_eq_mk
  have hcongr1 : (fun z => eStochasticLapSquareOp d T H z ^ p) =ᵐ[volume]
      (fun z => eStochasticLapSquareOp d T H' z ^ p) :=
    (eKernelSquareOp_congr_ae (stochasticLapKernel d) T hHeq).mono fun z hz => by
      simp only [eStochasticLapSquareOp_def, hz]
  have hcongr2 : (fun z => seqL2ENorm H z ^ p) =ᵐ[volume] (fun z => seqL2ENorm H' z ^ p) :=
    (seqL2ENorm_congr_ae hHeq).mono fun z hz => by simp only [hz]
  rw [lintegral_congr_ae hcongr1, lintegral_congr_ae hcongr2]
  -- Step 1: prove the bound for measurable `G` with `∫⁻ seqL2ENorm G ^ 2 < ∞`.
  have hL2_case : ∀ {G : ℕ → ℝ × E → ℝ}, (∀ k, Measurable (G k)) →
      (∫⁻ z, seqL2ENorm G z ^ (2 : ℝ) < ∞) →
      ∫⁻ z, eStochasticLapSquareOp d T G z ^ p ∂volume ≤
        ENNReal.ofReal C * ∫⁻ z, seqL2ENorm G z ^ p ∂volume := fun {G} hGm hGL2 => by
    let f : ℝ × E → ℝ := fun z => (eStochasticLapSquareOp d T G z).toReal
    have hf_ae_fin : ∀ᵐ z ∂volume, eStochasticLapSquareOp d T G z < ∞ :=
      ae_lt_top_eStochasticLapSquareOp d hT hGm hGL2
    have hf_L2 : MemLp f 2 volume := memLp_toReal_eStochasticLapSquareOp d hT hGm hGL2
    have hfs := lintegral_enorm_rpow_le_of_parabolic_l2_bmo (d := d) (f := f) (size := seqL2ENorm G)
      (p := p) (A := 1) (B := B) hp2 hBpos.le hf_L2 (measurable_seqL2ENorm hGm).aemeasurable
      (fun lam hlam => ?_)
    · rw [← lintegral_congr_ae (hf_ae_fin.mono fun z hz => ?_)]
      · exact hfs
      · simp only [f, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
    · set Shi : Set (ℝ × E) := {z | ENNReal.ofReal lam < seqL2ENorm G z}
      have hShi_m : MeasurableSet Shi :=
        measurableSet_lt measurable_const (measurable_seqL2ENorm hGm)
      let G₁ : ℕ → ℝ × E → ℝ := fun k => Shi.indicator (G k)
      let G₂ : ℕ → ℝ × E → ℝ := fun k => (Shiᶜ).indicator (G k)
      have hG₁m : ∀ k, Measurable (G₁ k) := fun k => (hGm k).indicator hShi_m
      have hG₂m : ∀ k, Measurable (G₂ k) := fun k => (hGm k).indicator hShi_m.compl
      have hG₁_le : ∀ z, seqL2ENorm G₁ z ≤ seqL2ENorm G z := seqL2ENorm_indicator_le G
      have hG₂_le : ∀ z, seqL2ENorm G₂ z ≤ seqL2ENorm G z := seqL2ENorm_indicator_le G
      have hG₁L2 : ∫⁻ z, seqL2ENorm G₁ z ^ (2 : ℝ) < ∞ :=
        (lintegral_mono fun z => ENNReal.rpow_le_rpow (hG₁_le z) zero_le_two).trans_lt hGL2
      have hG₂L2 : ∫⁻ z, seqL2ENorm G₂ z ^ (2 : ℝ) < ∞ :=
        (lintegral_mono fun z => ENNReal.rpow_le_rpow (hG₂_le z) zero_le_two).trans_lt hGL2
      let f₁ : ℝ × E → ℝ := fun z => (eStochasticLapSquareOp d T G₁ z).toReal
      let f₂ : ℝ × E → ℝ := fun z => (eStochasticLapSquareOp d T G₂ z).toReal
      have hG₁_int : ∀ k : ℕ, ∀ᵐ z : ℝ × E ∂volume,
          ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)),
            Integrable (fun y : E => K u y * G₁ k (z.1 - u, z.2 - y)) volume :=
        fun k => ae_ae_integrable_kernel_mul_sub (K := K) (p := 2)
          (measurable_stochasticLapKernel_uncurry d) le_rfl
          (fun u hu => integrable_stochasticLapKernel hu.1) (hG₁m k)
          ((lintegral_mono fun z =>
            ENNReal.rpow_le_rpow (enorm_le_seqL2ENorm G₁ k z) zero_le_two).trans_lt hG₁L2)
      have hG₂_int : ∀ k : ℕ, ∀ᵐ z : ℝ × E ∂volume,
          ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)),
            Integrable (fun y : E => K u y * G₂ k (z.1 - u, z.2 - y)) volume :=
        fun k => ae_ae_integrable_kernel_mul_sub (K := K) (p := 2)
          (measurable_stochasticLapKernel_uncurry d) le_rfl
          (fun u hu => integrable_stochasticLapKernel hu.1) (hG₂m k)
          ((lintegral_mono fun z =>
            ENNReal.rpow_le_rpow (enorm_le_seqL2ENorm G₂ k z) zero_le_two).trans_lt hG₂L2)
      refine ⟨f₁, f₂, memLp_toReal_eStochasticLapSquareOp d hT hG₁m hG₁L2,
        memLp_toReal_eStochasticLapSquareOp d hT hG₂m hG₂L2, ?_, ?_, ?_⟩
      · -- Reverse triangle: `∀ᵐ z, ‖f z - f₂ z‖ₑ ≤ ‖f₁ z‖ₑ`.
        filter_upwards [hf_ae_fin, ae_lt_top_eStochasticLapSquareOp d hT hG₁m hG₁L2,
          ae_lt_top_eStochasticLapSquareOp d hT hG₂m hG₂L2,
          ae_all_iff.2 hG₁_int, ae_all_iff.2 hG₂_int] with z hzf hzf1 hzf2 hi1 hi2
        let μT : Measure (ℝ × ℕ) := (volume.restrict (Ioo (0 : ℝ) T)).prod Measure.count
        let sG : ℝ × ℕ → ℝ := fun q => ∫ y : E, K q.1 y * G q.2 (z.1 - q.1, z.2 - y)
        let sG₁ : ℝ × ℕ → ℝ :=
          fun q => ∫ y : E, K q.1 y * G₁ q.2 (z.1 - q.1, z.2 - y)
        let sG₂ : ℝ × ℕ → ℝ :=
          fun q => ∫ y : E, K q.1 y * G₂ q.2 (z.1 - q.1, z.2 - y)
        have hadd_ae : sG =ᵐ[μT] sG₁ + sG₂ := by
          have hall : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ k : ℕ,
              Integrable (fun y : E => K u y * G₁ k (z.1 - u, z.2 - y)) volume ∧
              Integrable (fun y : E => K u y * G₂ k (z.1 - u, z.2 - y)) volume :=
            ae_all_iff.2 fun k => (hi1 k).and (hi2 k)
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with q hq
          obtain ⟨h1, h2⟩ := hq q.2
          simp only [sG, sG₁, sG₂, Pi.add_apply]
          rw [← integral_add h1 h2]
          refine integral_congr_ae (.of_forall fun y => ?_)
          by_cases hmem : (z.1 - q.1, z.2 - y) ∈ Shi <;> simp [G₁, G₂, hmem]
        have hKm := measurable_stochasticLapKernel_uncurry d
        have htri1 : eStochasticLapSquareOp d T G z ≤
            eStochasticLapSquareOp d T G₁ z + eStochasticLapSquareOp d T G₂ z := by
          rw [eStochasticLapSquareOp_def, eStochasticLapSquareOp_def, eStochasticLapSquareOp_def,
            eKernelSquareOp_eq_eLpNorm (K := K) hKm T hGm z,
            eKernelSquareOp_eq_eLpNorm (K := K) hKm T hG₁m z,
            eKernelSquareOp_eq_eLpNorm (K := K) hKm T hG₂m z, eLpNorm_congr_ae hadd_ae]
          exact eLpNorm_add_le one_le_two
        have htri2 : eStochasticLapSquareOp d T G₂ z ≤
            eStochasticLapSquareOp d T G z + eStochasticLapSquareOp d T G₁ z := by
          have hsub_ae : sG₂ =ᵐ[μT] sG + (-sG₁) := hadd_ae.mono fun q hq => by
            simp only [Pi.add_apply, Pi.neg_apply] at hq ⊢; linarith
          rw [eStochasticLapSquareOp_def, eStochasticLapSquareOp_def, eStochasticLapSquareOp_def,
            eKernelSquareOp_eq_eLpNorm (K := K) hKm T hGm z,
            eKernelSquareOp_eq_eLpNorm (K := K) hKm T hG₁m z,
            eKernelSquareOp_eq_eLpNorm (K := K) hKm T hG₂m z, eLpNorm_congr_ae hsub_ae]
          have h1 := eLpNorm_add_le (f := sG) (g := -sG₁) (μ := μT) one_le_two
          rwa [eLpNorm_neg] at h1
        have hr1 : f z ≤ f₁ z + f₂ z := by
          have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hzf1.ne, hzf2.ne⟩) htri1
          rwa [ENNReal.toReal_add hzf1.ne hzf2.ne] at this
        have hr2 : f₂ z ≤ f z + f₁ z := by
          have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hzf.ne, hzf1.ne⟩) htri2
          rwa [ENNReal.toReal_add hzf.ne hzf1.ne] at this
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)
      · -- `L²` bound on `f₁`.
        calc ∫⁻ z, ‖f₁ z‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ z, eStochasticLapSquareOp d T G₁ z ^ (2 : ℝ) :=
              lintegral_mono fun z => ENNReal.rpow_le_rpow
                (by rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)
                zero_le_two
          _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ z, seqL2ENorm G₁ z ^ (2 : ℝ) :=
              lintegral_sq_eStochasticLapSquareOp_le d hT fun k => (hG₁m k).aestronglyMeasurable
          _ ≤ ENNReal.ofReal (1 ^ 2) * ∫⁻ z in Shi, seqL2ENorm G z ^ (2 : ℝ) := by
              have hG₁_eq : ∫⁻ z, seqL2ENorm G₁ z ^ (2 : ℝ) =
                  ∫⁻ z in Shi, seqL2ENorm G z ^ (2 : ℝ) := by
                rw [← lintegral_indicator hShi_m]
                refine lintegral_congr fun z => ?_
                by_cases hz : z ∈ Shi
                · rw [Set.indicator_of_mem hz, seqL2ENorm_indicator_of_mem G hz]
                · rw [Set.indicator_of_notMem hz, seqL2ENorm_indicator_of_notMem G hz]
                  simp
              rw [hG₁_eq]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num)) _
      · -- BMO bound on `f₂`.
        refine fun z => hBMO hT hlam.le hG₂m hG₂L2 (fun w => ?_) z
        by_cases hw : w ∈ Shi
        · have h0 : seqL2ENorm G₂ w = 0 :=
            seqL2ENorm_indicator_of_notMem G (show w ∉ Shiᶜ by simpa using hw)
          simp [h0]
        · exact (hG₂_le w).trans (not_lt.1 hw)
  -- Step 2: extend from `L² ∩ Lᵖ` to general `Lᵖ` via truncation + DCT + 3-step Fatou.
  by_cases htop : ∫⁻ z, seqL2ENorm H' z ^ p ∂volume = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']; exact le_top
  have hFp : ∫⁻ z, seqL2ENorm H' z ^ p ∂volume < ∞ := lt_top_iff_ne_top.2 htop
  let En : ℕ → Set (ℝ × E) := fun n =>
    Metric.ball (0 : ℝ × E) (n : ℝ) ∩ {z | seqL2ENorm H' z ≤ ENNReal.ofReal (n : ℝ)}
  have hEn_m : ∀ n, MeasurableSet (En n) := fun n =>
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_le (measurable_seqL2ENorm hH'm) measurable_const)
  let Hn : ℕ → ℕ → ℝ × E → ℝ := fun n k => (En n).indicator (H' k)
  have hHn_m : ∀ n k, Measurable (Hn n k) := fun n k => (hH'm k).indicator (hEn_m n)
  have hHn_le : ∀ n z, seqL2ENorm (Hn n) z ≤ seqL2ENorm H' z := fun n z => by
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun k =>
      ENNReal.rpow_le_rpow ?_ zero_le_two) (by positivity)
    by_cases hz : z ∈ En n <;> simp [Hn, hz]
  have hHn_L2 : ∀ n, ∫⁻ z, seqL2ENorm (Hn n) z ^ (2 : ℝ) < ∞ := fun n => by
    have hvol : volume (En n) < ∞ :=
      (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top
    calc ∫⁻ z, seqL2ENorm (Hn n) z ^ (2 : ℝ)
        ≤ ∫⁻ z, (En n).indicator (fun _ => ENNReal.ofReal ((n : ℝ) ^ 2)) z :=
          lintegral_mono fun z => by
            by_cases hz : z ∈ En n
            · rw [Set.indicator_of_mem hz, ENNReal.ofReal_pow (Nat.cast_nonneg n),
                ← ENNReal.rpow_natCast]
              exact ENNReal.rpow_le_rpow ((hHn_le n z).trans hz.2) zero_le_two
            · have h0 : seqL2ENorm (Hn n) z = 0 := seqL2ENorm_indicator_of_notMem H' hz
              simp [h0]
      _ = ENNReal.ofReal ((n : ℝ) ^ 2) * volume (En n) := lintegral_indicator_const (hEn_m n) _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  -- Dominated convergence in `y` for a.e. `z`, a.e. `u ∈ (0, T)`, and all `k`.
  have hNset : volume {w : ℝ × E | seqL2ENorm H' w = ∞} = 0 := by
    have hae := ae_lt_top ((measurable_seqL2ENorm hH'm).pow_const p) htop
    have hae' : ∀ᵐ w ∂volume, seqL2ENorm H' w ≠ ∞ := hae.mono fun w hw h => by
      rw [h, ENNReal.top_rpow_of_pos (by linarith)] at hw; exact hw.false
    simpa [ae_iff] using hae'
  have hNset_m : MeasurableSet {w : ℝ × E | seqL2ENorm H' w = ∞} :=
    measurableSet_eq_fun (measurable_seqL2ENorm hH'm) measurable_const
  have hdom_all : ∀ k : ℕ, ∀ᵐ z : ℝ × E ∂volume,
      ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)),
        Integrable (fun y : E => K u y * H' k (z.1 - u, z.2 - y)) volume :=
    fun k => ae_ae_integrable_kernel_mul_sub (K := K) (measurable_stochasticLapKernel_uncurry d) hp
      (fun u hu => integrable_stochasticLapKernel hu.1) (hH'm k)
      ((lintegral_mono fun z => ENNReal.rpow_le_rpow (enorm_le_seqL2ENorm H' k z)
        (by linarith)).trans_lt hFp)
  have hfatou_z : ∀ᵐ z : ℝ × E ∂volume,
      eStochasticLapSquareOp d T H' z ^ p ≤
        liminf (fun n : ℕ => eStochasticLapSquareOp d T (Hn n) z ^ p) atTop := by
    filter_upwards [ae_ae_ae_notMem_of_measure_zero (T := T) hNset_m hNset,
      ae_all_iff.2 hdom_all] with z hz_fin hz_int
    have hu_all : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)),
        (∀ᵐ y : E ∂volume, seqL2ENorm H' (z.1 - u, z.2 - y) ≠ ∞) ∧
        (∀ k : ℕ, Integrable (fun y : E => K u y * H' k (z.1 - u, z.2 - y)) volume) :=
      hz_fin.and (ae_all_iff.2 hz_int)
    have hfatou_u : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)),
        ∑' k : ℕ, ‖∫ y : E, K u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) ≤
          liminf (fun n : ℕ => ∑' k : ℕ,
            ‖∫ y : E, K u y * Hn n k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)) atTop := by
      filter_upwards [hu_all] with u ⟨hy_fin, hk_int⟩
      have hconv_k : ∀ k : ℕ,
          Tendsto (fun n : ℕ => ‖∫ y : E, K u y * Hn n k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ))
            atTop (𝓝 (‖∫ y : E, K u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ))) := by
        intro k
        have hK_m : Measurable (K u) := (measurable_stochasticLapKernel_uncurry d).comp
          ((measurable_const (a := u)).prodMk measurable_id)
        have htend_int : Tendsto (fun n : ℕ => ∫ y : E, K u y * Hn n k (z.1 - u, z.2 - y))
            atTop (𝓝 (∫ y : E, K u y * H' k (z.1 - u, z.2 - y))) := by
          refine tendsto_integral_of_dominated_convergence
            (fun y : E => ‖K u y * H' k (z.1 - u, z.2 - y)‖)
            (fun n => (hK_m.mul ((hHn_m n k).comp ((measurable_const (a := z.1 - u)).prodMk
              ((measurable_const (a := z.2)).sub measurable_id)))).aestronglyMeasurable)
            (hk_int k).norm (fun n => .of_forall fun y => ?_) ?_
          · by_cases hmem : (z.1 - u, z.2 - y) ∈ En n
            · simp [Hn, hmem]
            · simp only [Hn, Set.indicator_of_notMem hmem, mul_zero, norm_zero]
              exact norm_nonneg _
          · filter_upwards [hy_fin] with y hy
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨N1, hN1⟩ := exists_nat_gt ‖((z.1 - u, z.2 - y) : ℝ × E)‖
            obtain ⟨N2, hN2⟩ := exists_nat_gt (seqL2ENorm H' (z.1 - u, z.2 - y)).toReal
            filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
            have hmem : (z.1 - u, z.2 - y) ∈ En n := by
              refine ⟨?_, ?_⟩
              · rw [Metric.mem_ball, dist_zero_right]
                exact hN1.trans_le (Nat.cast_le.2 ((le_max_left N1 N2).trans hn))
              · simp only [Set.mem_ofPred_eq]
                rw [← ENNReal.ofReal_toReal hy]
                exact ENNReal.ofReal_le_ofReal (hN2.le.trans
                  (Nat.cast_le.2 ((le_max_right N1 N2).trans hn)))
            simp [Hn, hmem]
        exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
          (continuous_eNorm.continuousAt.tendsto.comp htend_int))
      have htsum_eq : ∀ n : ℕ,
          ∑' k : ℕ, ‖∫ y : E, K u y * Hn n k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) =
            ∫⁻ k : ℕ, ‖∫ y : E, K u y * Hn n k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)
              ∂Measure.count := fun _ => (lintegral_count _).symm
      simp_rw [htsum_eq]; rw [← lintegral_count]
      have hpt_lim : ∀ k : ℕ,
          ‖∫ y : E, K u y * H' k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ) =
            liminf (fun n : ℕ =>
              ‖∫ y : E, K u y * Hn n k (z.1 - u, z.2 - y)‖ₑ ^ (2 : ℝ)) atTop :=
        fun k => (hconv_k k).liminf_eq.symm
      simp_rw [hpt_lim]
      exact lintegral_liminf_le (fun _ => measurable_of_countable _)
    have hsq_le : eStochasticLapSquareOp d T H' z ^ (2 : ℝ) ≤
        liminf (fun n : ℕ => eStochasticLapSquareOp d T (Hn n) z ^ (2 : ℝ)) atTop := by
      rw [eStochasticLapSquareOp_def, eKernelSquareOp_rpow_two]
      simp_rw [eStochasticLapSquareOp_def, eKernelSquareOp_rpow_two]
      refine (lintegral_mono_ae hfatou_u).trans (lintegral_liminf_le fun n => ?_)
      exact Measurable.tsum fun k =>
        (((measurable_spatialConvSlice (K := K) (measurable_stochasticLapKernel_uncurry d)
          (hHn_m n k)).comp ((measurable_const (a := z)).prodMk measurable_id)).eNorm).pow_const
          (2 : ℝ)
    have hpow := ENNReal.rpow_le_rpow hsq_le (by positivity : (0 : ℝ) ≤ p / 2)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring,
      rpow_liminf_eq (by positivity : 0 < p / 2)] at hpow
    refine hpow.trans_eq ?_
    congr 1; ext n
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
  calc ∫⁻ z, eStochasticLapSquareOp d T H' z ^ p ∂volume
      ≤ ∫⁻ z, liminf (fun n : ℕ =>
          eStochasticLapSquareOp d T (Hn n) z ^ p) atTop ∂volume := lintegral_mono_ae hfatou_z
    _ ≤ liminf (fun n : ℕ =>
          ∫⁻ z, eStochasticLapSquareOp d T (Hn n) z ^ p ∂volume) atTop :=
        lintegral_liminf_le fun n => (measurable_eKernelSquareOp (K := K)
          (measurable_stochasticLapKernel_uncurry d) T (hHn_m n)).pow_const p
    _ ≤ ENNReal.ofReal C * ∫⁻ z, seqL2ENorm H' z ^ p ∂volume := by
        refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
        exact (hL2_case (hHn_m n) (hHn_L2 n)).trans
          (mul_le_mul_right (lintegral_mono fun z =>
            ENNReal.rpow_le_rpow (hHn_le n z) (by linarith)) _)

/-- **Full stochastic half-kernel square-function `Lᵖ` (`p ≥ 2`) bound**:
there exists `C(d, p) > 0` such that for all `T > 0` and all `AEStronglyMeasurable` `H k`,
`∫⁻ z, eStochasticSquareOp d T H z ^ p ≤ C * (T^{p/2} + 1) * ∫⁻ z, seqL2ENorm H z ^ p`. -/
theorem exists_lintegral_eStochasticSquareOp_rpow_le (d : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 < T →
        ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ k, AEStronglyMeasurable (H k) volume) →
          ∫⁻ z, eStochasticSquareOp d T H z ^ p ∂volume ≤
            ENNReal.ofReal (C * (T ^ (p / 2) + 1)) * ∫⁻ z, seqL2ENorm H z ^ p ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Clap, hClap_pos, hLap⟩ := exists_lintegral_eStochasticLapSquareOp_rpow_le d hp
  set C : ℝ := (2 : ℝ) ^ p * max 1 Clap
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun {T} hT {H} hH => ?_⟩
  let H' : ℕ → ℝ × E → ℝ := fun k => (hH k).mk (H k)
  have hH'm : ∀ k, Measurable (H' k) := fun k => (hH k).stronglyMeasurable_mk.measurable
  have hHeq : ∀ k, H k =ᵐ[volume] H' k := fun k => (hH k).ae_eq_mk
  have hcongr1 : (fun z => eStochasticSquareOp d T H z ^ p) =ᵐ[volume]
      (fun z => eStochasticSquareOp d T H' z ^ p) :=
    (eKernelSquareOp_congr_ae (stochasticHalfKernel d) T hHeq).mono fun z hz => by
      simp only [eStochasticSquareOp_def, hz]
  have hcongr2 : (fun z => seqL2ENorm H z ^ p) =ᵐ[volume] (fun z => seqL2ENorm H' z ^ p) :=
    (seqL2ENorm_congr_ae hHeq).mono fun z hz => by simp only [hz]
  rw [lintegral_congr_ae hcongr1, lintegral_congr_ae hcongr2]
  by_cases htop : ∫⁻ z, seqL2ENorm H' z ^ p ∂volume = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  have hFp : ∫⁻ z, seqL2ENorm H' z ^ p ∂volume < ∞ := lt_top_iff_ne_top.2 htop
  have hsm_int : ∀ k : ℕ, ∀ᵐ z : ℝ × E ∂volume,
      ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)),
        Integrable (fun y : E => stochasticSmoothKernel d u y * H' k (z.1 - u, z.2 - y)) volume :=
    fun k => ae_ae_integrable_kernel_mul_sub (K := stochasticSmoothKernel d)
      (measurable_stochasticSmoothKernel_uncurry d) hp
      (fun u hu => integrable_stochasticSmoothKernel hu.1) (hH'm k)
      ((lintegral_mono fun z => ENNReal.rpow_le_rpow (enorm_le_seqL2ENorm H' k z)
        (by linarith)).trans_lt hFp)
  have hlp_int : ∀ k : ℕ, ∀ᵐ z : ℝ × E ∂volume,
      ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)),
        Integrable (fun y : E => stochasticLapKernel d u y * H' k (z.1 - u, z.2 - y)) volume :=
    fun k => ae_ae_integrable_kernel_mul_sub (K := stochasticLapKernel d)
      (measurable_stochasticLapKernel_uncurry d) hp
      (fun u hu => integrable_stochasticLapKernel hu.1) (hH'm k)
      ((lintegral_mono fun z => ENNReal.rpow_le_rpow (enorm_le_seqL2ENorm H' k z)
        (by linarith)).trans_lt hFp)
  have hsplit_ae : ∀ᵐ z : ℝ × E ∂volume,
      eStochasticSquareOp d T H' z ≤
        eStochasticSmoothSquareOp d T H' z + eStochasticLapSquareOp d T H' z := by
    filter_upwards [ae_all_iff.2 hsm_int, ae_all_iff.2 hlp_int] with z h1 h2
    let μT : Measure (ℝ × ℕ) := (volume.restrict (Ioo (0 : ℝ) T)).prod Measure.count
    have hall : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ k : ℕ,
        Integrable (fun y : E => stochasticSmoothKernel d u y * H' k (z.1 - u, z.2 - y)) volume ∧
        Integrable (fun y : E => stochasticLapKernel d u y * H' k (z.1 - u, z.2 - y)) volume :=
      ae_all_iff.2 fun k => (h1 k).and (h2 k)
    have hadd_ae : (fun q : ℝ × ℕ =>
          ∫ y : E, stochasticHalfKernel d q.1 y * H' q.2 (z.1 - q.1, z.2 - y)) =ᵐ[μT]
        (fun q : ℝ × ℕ =>
          ∫ y : E, stochasticSmoothKernel d q.1 y * H' q.2 (z.1 - q.1, z.2 - y)) +
        (fun q : ℝ × ℕ =>
          ∫ y : E, stochasticLapKernel d q.1 y * H' q.2 (z.1 - q.1, z.2 - y)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with q hq
      obtain ⟨ha, hb⟩ := hq q.2
      simp only [Pi.add_apply]
      rw [← integral_add ha hb]
      refine integral_congr_ae (.of_forall fun y => by
        dsimp only; rw [stochasticHalfKernel_def, add_mul])
    rw [eStochasticSquareOp_def, eStochasticSmoothSquareOp_def, eStochasticLapSquareOp_def,
      eKernelSquareOp_eq_eLpNorm (K := stochasticHalfKernel d)
        (measurable_stochasticHalfKernel_uncurry d) T hH'm z,
      eKernelSquareOp_eq_eLpNorm (K := stochasticSmoothKernel d)
        (measurable_stochasticSmoothKernel_uncurry d) T hH'm z,
      eKernelSquareOp_eq_eLpNorm (K := stochasticLapKernel d)
        (measurable_stochasticLapKernel_uncurry d) T hH'm z,
      eLpNorm_congr_ae hadd_ae]
    exact eLpNorm_add_le one_le_two
  have hadd_pow : ∀ a b : ℝ≥0∞,
      (a + b) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (a ^ p + b ^ p) := fun a b => by
    have hp0 : 0 ≤ p := by linarith
    calc (a + b) ^ p
        ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow (by
          rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)) hp0
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) * (max a b) ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0,
            show (2 : ℝ≥0∞) ^ p = ENNReal.ofReal ((2 : ℝ) ^ p) by
              rw [← ENNReal.ofReal_rpow_of_pos two_pos]; norm_num]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (a ^ p + b ^ p) := by
          refine mul_le_mul_right ?_ _
          rcases le_total a b with h | h
          · rw [max_eq_right h]; exact le_add_self
          · rw [max_eq_left h]; exact le_self_add
  have hsm_bd := lintegral_eStochasticSmoothSquareOp_rpow_le d hT hp
    (fun k => (hH'm k).aestronglyMeasurable)
  have hlp_bd := hLap hT (fun k => (hH'm k).aestronglyMeasurable)
  have hm_sm : Measurable (fun z => eStochasticSmoothSquareOp d T H' z ^ p) :=
    (measurable_eKernelSquareOp (K := stochasticSmoothKernel d)
      (measurable_stochasticSmoothKernel_uncurry d) T hH'm).pow_const p
  have hm_lp : Measurable (fun z => eStochasticLapSquareOp d T H' z ^ p) :=
    (measurable_eKernelSquareOp (K := stochasticLapKernel d)
      (measurable_stochasticLapKernel_uncurry d) T hH'm).pow_const p
  have hm_sum : Measurable (fun z =>
      eStochasticSmoothSquareOp d T H' z ^ p + eStochasticLapSquareOp d T H' z ^ p) :=
    hm_sm.add hm_lp
  calc ∫⁻ z, eStochasticSquareOp d T H' z ^ p ∂volume
      ≤ ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ p) *
          (eStochasticSmoothSquareOp d T H' z ^ p +
            eStochasticLapSquareOp d T H' z ^ p) ∂volume :=
        lintegral_mono_ae (hsplit_ae.mono fun z hz =>
          (ENNReal.rpow_le_rpow hz (by linarith)).trans (hadd_pow _ _))
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          ((∫⁻ z, eStochasticSmoothSquareOp d T H' z ^ p ∂volume) +
            ∫⁻ z, eStochasticLapSquareOp d T H' z ^ p ∂volume) := by
        rw [lintegral_const_mul _ hm_sum, lintegral_add_left hm_sm]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal (T ^ (p / 2)) * (∫⁻ z, seqL2ENorm H' z ^ p ∂volume) +
            ENNReal.ofReal Clap * ∫⁻ z, seqL2ENorm H' z ^ p ∂volume) :=
        mul_le_mul_right (add_le_add hsm_bd hlp_bd) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (T ^ (p / 2) + Clap)) *
          ∫⁻ z, seqL2ENorm H' z ^ p ∂volume := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) hClap_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C * (T ^ (p / 2) + 1)) * ∫⁻ z, seqL2ENorm H' z ^ p ∂volume := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        simp only [C]
        have h1 : T ^ (p / 2) ≤ max 1 Clap * T ^ (p / 2) :=
          le_mul_of_one_le_left (by positivity) (le_max_left 1 Clap)
        have h2 : Clap ≤ max 1 Clap := le_max_right 1 Clap
        have h2p : 0 ≤ (2 : ℝ) ^ p := by positivity
        nlinarith

end StochasticSquareLp

end ProbabilityTheory
