module

public import PaperLib.Probability.ParabolicSPDE.HeatLaplacianKernel
public import PaperLib.Probability.ParabolicSPDE.ParabolicFeffermanStein

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Integral.Average

/-!
# Deterministic Parabolic Calderón–Zygmund `Lᵖ` Estimates

This module establishes the uniform deterministic parabolic `Lᵖ` (`p ≥ 2`, all `d : ℕ`)
singular-integral estimates built on `HeatLaplacianKernel` and `ParabolicFeffermanStein`:

1. **Uniform `L^∞ → BMO_par` estimate** (`exists_parabolicSharpMaximal_parabolicLapOp_le`) for
   the truncated parabolic Laplacian operators `parabolicLapOp d ε T` (`0 < ε ≤ T`).
2. **Uniform `Lᵖ` Calderón–Zygmund bound** (`exists_lintegral_parabolicLapOp_rpow_le`) for all
   `p ≥ 2` via parabolic Fefferman–Stein / Marcinkiewicz interpolation.

## Main declarations

* `ProbabilityTheory.exists_parabolicSharpMaximal_parabolicLapOp_le`
* `ProbabilityTheory.exists_lintegral_parabolicLapOp_rpow_le`
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Convolution ENNReal NNReal Real Laplacian

namespace ProbabilityTheory

/-! ### Uniform `L^∞ → BMO_par` and `Lᵖ` Calderón–Zygmund bounds -/

section ParabolicLapLp

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _


private lemma volume_closedBall_euclidean_le (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall x₀ R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
  set B : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ∀ j : Fin d, y j ∈ Icc (x₀ j - R) (x₀ j + R)}
  have hsub : Metric.closedBall x₀ R ⊆ B := by
    intro y hy j
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hj : |y j - x₀ j| ≤ R := by
      have h1 := PiLp.norm_apply_le (y - x₀) j
      simpa [Real.norm_eq_abs] using h1.trans hy
    rw [abs_le] at hj
    exact ⟨by linarith, by linarith⟩
  have hvolB : volume B = ENNReal.ofReal ((2 * R) ^ d) := by
    have hpre : B = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun j : Fin d => Icc (x₀ j - R) (x₀ j + R)) := by
      ext y
      simp only [B, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_ofPred_eq]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi]
    simp_rw [Real.volume_Icc, show ∀ j : Fin d, x₀ j + R - (x₀ j - R) = 2 * R by intro j; ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]
  exact (measure_mono hsub).trans_eq hvolB

private lemma integrable_kernel_mul_sub {ε T M : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hG : AEStronglyMeasurable G volume)
    (hM : ∀ w, ‖G w‖ ≤ M) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w => parabolicLapKernel d ε T w * G (z - w)) volume := by
  have hk := integrable_parabolicLapKernel (d := d) hε hεT
  have hGm : AEStronglyMeasurable (fun w => G (z - w)) volume :=
    hG.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
  refine (hk.norm.mul_const M).mono' (hk.aestronglyMeasurable.mul hGm) (.of_forall fun w => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

private lemma parabolicLapOp_add_pointwise {ε T M : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {G₁ G₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG₁ : AEStronglyMeasurable G₁ volume) (hG₂ : AEStronglyMeasurable G₂ volume)
    (hB₁ : ∀ z, ‖G₁ z‖ ≤ M) (hB₂ : ∀ z, ‖G₂ z‖ ≤ M) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabolicLapOp d ε T (G₁ + G₂) z =
      parabolicLapOp d ε T G₁ z + parabolicLapOp d ε T G₂ z := by
  simp only [parabolicLapOp_def, convolution_lsmul, smul_eq_mul, Pi.add_apply, mul_add]
  exact integral_add (integrable_kernel_mul_sub hε hεT hG₁ hB₁ z)
    (integrable_kernel_mul_sub hε hεT hG₂ hB₂ z)

private lemma parabolicLapOp_far_sec_le {ε T r t₀ t Csp Ctm : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hr : 0 < r) (ht_lo : t₀ ≤ t) (ht_hi : t < t₀ + r ^ 2)
    (hx_dist : ‖x - x₀‖ ≤ Real.sqrt d * r)
    (hCsp : 0 < Csp)
    (hsp : ∀ u : ℝ, 0 < u → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ z : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (z - h) -
          Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) z| ≤
        Csp * ‖h‖ * u ^ (-3 / 2 : ℝ))
    (hCtm : 0 < Ctm)
    (htm : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) z -
          Δ (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) z| ≤
        Ctm * (b - a) * a ^ (-2 : ℝ))
    (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let R : ℝ := (2 * Real.sqrt d + 2) * r
    let Qstar : Set (ℝ × E) := Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) ×ˢ Metric.closedBall x₀ R
    ∫ y : E, (Qstarᶜ).indicator (fun q : ℝ × E =>
        |parabolicLapKernel d ε T (t - q.1, x - q.2) -
          parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|) (s, y) ≤
      (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator (fun s =>
        (if ε ≤ t - s ∧ t - s ≤ T then
          4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0) +
        (if ε ≤ t₀ - s ∧ t₀ - s ≤ T then
          4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0)) s +
      (Iio (t₀ - 4 * r ^ 2)).indicator (fun s =>
        Csp * Real.sqrt d * r * (t₀ - s) ^ (-3 / 2 : ℝ) +
        Ctm * r ^ 2 * (t₀ - s) ^ (-2 : ℝ) +
        (Ico (ε - r ^ 2) ε).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) (t₀ - s) +
        (Ioc (T - r ^ 2) T).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) (t₀ - s)) s := by
  intro E R Qstar
  set φ : ℝ × E → ℝ := (Qstarᶜ).indicator fun q =>
    |parabolicLapKernel d ε T (t - q.1, x - q.2) -
      parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|
  have hφ_nn : ∀ q, 0 ≤ φ q := fun q => by
    by_cases hq : q ∈ Qstar <;> simp [φ, hq]
  set ψ_tail : ℝ → ℝ := (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator fun s =>
    (if ε ≤ t - s ∧ t - s ≤ T then
      4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0) +
    (if ε ≤ t₀ - s ∧ t₀ - s ≤ T then
      4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0)
  set ψ_past : ℝ → ℝ := (Iio (t₀ - 4 * r ^ 2)).indicator fun s =>
    Csp * Real.sqrt d * r * (t₀ - s) ^ (-3 / 2 : ℝ) +
    Ctm * r ^ 2 * (t₀ - s) ^ (-2 : ℝ) +
    (Ico (ε - r ^ 2) ε).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) (t₀ - s) +
    (Ioc (T - r ^ 2) T).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) (t₀ - s)
  change ∫ y : E, φ (s, y) ≤ ψ_tail s + ψ_past s
  by_cases hs_hi : t₀ + r ^ 2 < s
  · have h0 : ∀ y : E, φ (s, y) = 0 := fun y => by
      have h1 : ¬ (ε ≤ t - s ∧ t - s ≤ T) := fun h => by linarith
      have h2 : ¬ (ε ≤ t₀ - s ∧ t₀ - s ≤ T) := fun h => by linarith
      by_cases hq : (s, y) ∈ Qstar
      · simp [φ, hq]
      · simp only [φ, Set.indicator_of_mem (show (s, y) ∈ Qstarᶜ from hq),
          parabolicLapKernel_of_not_mem (z := (t - s, x - y)) h1,
          parabolicLapKernel_of_not_mem (z := (t₀ - s, x₀ - y)) h2, sub_self, abs_zero]
    have hnn : 0 ≤ ψ_tail s + ψ_past s := by
      have hs1 : s ∉ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) := fun h => by linarith [h.2]
      have hs2 : s ∉ Iio (t₀ - 4 * r ^ 2) := fun h => by
        have : s < t₀ - 4 * r ^ 2 := h; nlinarith
      simp [ψ_tail, ψ_past, hs1, hs2]
    simpa [h0] using hnn
  push Not at hs_hi
  by_cases hs_mid : t₀ - 4 * r ^ 2 ≤ s
  · -- Region A: `s ∈ [t₀ - 4 r², t₀ + r²]`.
    have hs_mem : s ∈ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) := ⟨hs_mid, hs_hi⟩
    have hs_nmem : s ∉ Iio (t₀ - 4 * r ^ 2) := fun h => by
      have : s < t₀ - 4 * r ^ 2 := h; linarith
    rw [show ψ_past s = 0 by simp [ψ_past, hs_nmem], add_zero]
    simp only [ψ_tail, Set.indicator_of_mem hs_mem]
    set S_out : Set E := {y : E | R < ‖y - x₀‖}
    have hSout_m : MeasurableSet S_out :=
      measurableSet_lt measurable_const
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    have hφ_eq : ∀ y : E, φ (s, y) ≤
        S_out.indicator (fun y => |parabolicLapKernel d ε T (t - s, x - y)|) y +
        S_out.indicator (fun y => |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) y := by
      intro y
      by_cases hy : R < ‖y - x₀‖
      · have hq : (s, y) ∉ Qstar := fun h => by
          have hb : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2
          linarith
        simp only [φ, Set.indicator_of_mem (show (s, y) ∈ Qstarᶜ from hq),
          Set.indicator_of_mem (show y ∈ S_out from hy)]
        exact abs_sub _ _
      · have hq : (s, y) ∈ Qstar := ⟨hs_mem, by
          rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
        simp [φ, S_out, hq, hy]
    have hint1 : Integrable (S_out.indicator fun y : E =>
        |parabolicLapKernel d ε T (t - s, x - y)|) volume := by
      by_cases hu : ε ≤ t - s ∧ t - s ≤ T
      · have hu0 : 0 < t - s := hε.trans_le hu.1
        have h1 : Integrable (fun y : E => |Δ (heatKernel (t - s) : E → ℝ) (x - y)|) volume :=
          ((integrable_laplacian_heatKernel hu0).comp_sub_left x).norm
        refine (h1.indicator hSout_m).congr (.of_forall fun y => ?_)
        by_cases hy : y ∈ S_out <;> simp [hu, hy]
      · have hz : (S_out.indicator fun y : E =>
            |parabolicLapKernel d ε T (t - s, x - y)|) = 0 := by
          ext y; by_cases hy : y ∈ S_out <;>
            simp [hy, parabolicLapKernel_of_not_mem (z := (t - s, x - y)) hu]
        rw [hz]; exact integrable_zero _ _ _
    have hint2 : Integrable (S_out.indicator fun y : E =>
        |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) volume := by
      by_cases hu : ε ≤ t₀ - s ∧ t₀ - s ≤ T
      · have hu0 : 0 < t₀ - s := hε.trans_le hu.1
        have h1 : Integrable (fun y : E => |Δ (heatKernel (t₀ - s) : E → ℝ) (x₀ - y)|)
            volume :=
          ((integrable_laplacian_heatKernel hu0).comp_sub_left x₀).norm
        refine (h1.indicator hSout_m).congr (.of_forall fun y => ?_)
        by_cases hy : y ∈ S_out <;> simp [hu, hy]
      · have hz : (S_out.indicator fun y : E =>
            |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) = 0 := by
          ext y; by_cases hy : y ∈ S_out <;>
            simp [hy, parabolicLapKernel_of_not_mem (z := (t₀ - s, x₀ - y)) hu]
        rw [hz]; exact integrable_zero _ _ _
    have hI1 : ∫ y : E,
          S_out.indicator (fun y => |parabolicLapKernel d ε T (t - s, x - y)|) y ≤
        if ε ≤ t - s ∧ t - s ≤ T then
          4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0 := by
      by_cases hu : ε ≤ t - s ∧ t - s ≤ T
      · simp only [hu, and_self, ↓reduceIte]
        have hu0 : 0 < t - s := hε.trans_le hu.1
        have hsub : ∀ y : E, S_out.indicator (fun y =>
            |parabolicLapKernel d ε T (t - s, x - y)|) y ≤
            ({z : E | 2 * r ≤ ‖z‖}).indicator
              (fun z => |Δ (heatKernel (t - s) : E → ℝ) z|) (x - y) := by
          intro y
          by_cases hy : y ∈ S_out
          · have hnorm : 2 * r ≤ ‖x - y‖ := by
              have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
                simpa using norm_sub_le_norm_sub_add_norm_sub y x x₀
              rw [norm_sub_rev y x] at htri
              have hRgt : R < ‖y - x₀‖ := hy
              simp only [R] at hRgt
              nlinarith [Real.sqrt_nonneg d, hr]
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hnorm]
            simp [hu]
          · rw [Set.indicator_of_notMem hy]
            exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
        have hmeas_tail : MeasurableSet {z : E | 2 * r ≤ ‖z‖} :=
          measurableSet_le measurable_const continuous_norm.measurable
        have hint_r : Integrable (fun y : E => ({z : E | 2 * r ≤ ‖z‖}).indicator
            (fun z => |Δ (heatKernel (t - s) : E → ℝ) z|) (x - y)) volume :=
          ((integrable_laplacian_heatKernel hu0).norm.indicator hmeas_tail).comp_sub_left x
        calc ∫ y : E,
              S_out.indicator (fun y => |parabolicLapKernel d ε T (t - s, x - y)|) y
            ≤ ∫ y : E, ({z : E | 2 * r ≤ ‖z‖}).indicator
                (fun z => |Δ (heatKernel (t - s) : E → ℝ) z|) (x - y) :=
              integral_mono_of_nonneg (.of_forall fun y => Set.indicator_nonneg
                (fun _ _ => abs_nonneg _) _) hint_r (.of_forall hsub)
          _ = ∫ z : E, ({z : E | 2 * r ≤ ‖z‖}).indicator
                (fun z => |Δ (heatKernel (t - s) : E → ℝ) z|) z :=
              integral_sub_left_eq_self _ volume x
          _ = ∫ z in {z : E | 2 * r ≤ ‖z‖}, |Δ (heatKernel (t - s) : E → ℝ) z| :=
              integral_indicator hmeas_tail
          _ ≤ 4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 :=
              setIntegral_abs_laplacian_heatKernel_le_of_norm_ge hu0 hr
      · simp only [hu, ↓reduceIte]
        have hz : ∀ y : E, S_out.indicator (fun y =>
            |parabolicLapKernel d ε T (t - s, x - y)|) y = 0 := fun y => by
          by_cases hy : y ∈ S_out <;>
            simp [hy, parabolicLapKernel_of_not_mem (z := (t - s, x - y)) hu]
        simp [hz]
    have hI2 : ∫ y : E, S_out.indicator (fun y =>
          |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) y ≤
        if ε ≤ t₀ - s ∧ t₀ - s ≤ T then
          4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0 := by
      by_cases hu : ε ≤ t₀ - s ∧ t₀ - s ≤ T
      · simp only [hu, and_self, ↓reduceIte]
        have hu0 : 0 < t₀ - s := hε.trans_le hu.1
        have hsub : ∀ y : E, S_out.indicator (fun y =>
            |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) y ≤
            ({z : E | 2 * r ≤ ‖z‖}).indicator
              (fun z => |Δ (heatKernel (t₀ - s) : E → ℝ) z|) (x₀ - y) := by
          intro y
          by_cases hy : y ∈ S_out
          · have hnorm : 2 * r ≤ ‖x₀ - y‖ := by
              rw [norm_sub_rev]
              have hRgt : R < ‖y - x₀‖ := hy
              have h2r : 2 * r ≤ R := by simp only [R]; nlinarith [Real.sqrt_nonneg d]
              linarith
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hnorm]
            simp [hu]
          · rw [Set.indicator_of_notMem hy]
            exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
        have hmeas_tail : MeasurableSet {z : E | 2 * r ≤ ‖z‖} :=
          measurableSet_le measurable_const continuous_norm.measurable
        have hint_r : Integrable (fun y : E => ({z : E | 2 * r ≤ ‖z‖}).indicator
            (fun z => |Δ (heatKernel (t₀ - s) : E → ℝ) z|) (x₀ - y)) volume :=
          ((integrable_laplacian_heatKernel hu0).norm.indicator hmeas_tail).comp_sub_left x₀
        calc ∫ y : E,
              S_out.indicator (fun y => |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) y
            ≤ ∫ y : E, ({z : E | 2 * r ≤ ‖z‖}).indicator
                (fun z => |Δ (heatKernel (t₀ - s) : E → ℝ) z|) (x₀ - y) :=
              integral_mono_of_nonneg (.of_forall fun y => Set.indicator_nonneg
                (fun _ _ => abs_nonneg _) _) hint_r (.of_forall hsub)
          _ = ∫ z : E, ({z : E | 2 * r ≤ ‖z‖}).indicator
                (fun z => |Δ (heatKernel (t₀ - s) : E → ℝ) z|) z :=
              integral_sub_left_eq_self _ volume x₀
          _ = ∫ z in {z : E | 2 * r ≤ ‖z‖}, |Δ (heatKernel (t₀ - s) : E → ℝ) z| :=
              integral_indicator hmeas_tail
          _ ≤ 4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 :=
              setIntegral_abs_laplacian_heatKernel_le_of_norm_ge hu0 hr
      · simp only [hu, ↓reduceIte]
        have hz : ∀ y : E, S_out.indicator (fun y =>
            |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) y = 0 := fun y => by
          by_cases hy : y ∈ S_out <;>
            simp [hy, parabolicLapKernel_of_not_mem (z := (t₀ - s, x₀ - y)) hu]
        simp [hz]
    calc ∫ y : E, φ (s, y)
        ≤ ∫ y : E,
            (S_out.indicator (fun y => |parabolicLapKernel d ε T (t - s, x - y)|) y +
            S_out.indicator (fun y => |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) y) :=
          integral_mono_of_nonneg (.of_forall fun y => hφ_nn (s, y)) (hint1.add hint2)
            (.of_forall hφ_eq)
      _ = (∫ y : E,
            S_out.indicator (fun y => |parabolicLapKernel d ε T (t - s, x - y)|) y) +
            (∫ y : E,
              S_out.indicator (fun y => |parabolicLapKernel d ε T (t₀ - s, x₀ - y)|) y) :=
          integral_add hint1 hint2
      _ ≤ _ := add_le_add hI1 hI2
  · -- Region B: `s < t₀ - 4 r²`.
    push Not at hs_mid
    have hs_mem : s ∈ Iio (t₀ - 4 * r ^ 2) := hs_mid
    have hs_nmem : s ∉ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) := fun h => by linarith [h.1]
    rw [show ψ_tail s = 0 by simp [ψ_tail, hs_nmem], zero_add]
    simp only [ψ_past, Set.indicator_of_mem hs_mem]
    set u₀ : ℝ := t₀ - s
    set u : ℝ := t - s
    have hu₀_gt : 4 * r ^ 2 < u₀ := by simp only [u₀]; linarith
    have hu₀_pos : 0 < u₀ := by nlinarith [sq_pos_of_pos hr]
    have hu_ge : u₀ ≤ u := by simp only [u₀, u]; linarith
    have hu_pos : 0 < u := hu₀_pos.trans_le hu_ge
    have hu_le2 : u ≤ 2 * u₀ := by simp only [u₀, u]; linarith
    have hdiff_u : u - u₀ ≤ r ^ 2 := by simp only [u₀, u]; linarith
    have hφ_s : ∀ y : E, φ (s, y) =
        |parabolicLapKernel d ε T (u, x - y) - parabolicLapKernel d ε T (u₀, x₀ - y)| := by
      intro y
      have hq : (s, y) ∉ Qstar := fun h => by linarith [h.1.1]
      simp [φ, hq, u, u₀]
    simp_rw [hφ_s]
    have hnn1 : 0 ≤ Csp * Real.sqrt d * r * u₀ ^ (-3 / 2 : ℝ) := by positivity
    have hnn2 : 0 ≤ Ctm * r ^ 2 * u₀ ^ (-2 : ℝ) := by positivity
    have hnn3 : 0 ≤ (Ico (ε - r ^ 2) ε).indicator
        (fun _ => lapHeatL1Const d / (4 * r ^ 2)) u₀ :=
      Set.indicator_nonneg (fun _ _ => by have := lapHeatL1Const_pos d; positivity) _
    have hnn4 : 0 ≤ (Ioc (T - r ^ 2) T).indicator
        (fun _ => lapHeatL1Const d / (4 * r ^ 2)) u₀ :=
      Set.indicator_nonneg (fun _ _ => by have := lapHeatL1Const_pos d; positivity) _
    by_cases hu_in : ε ≤ u ∧ u ≤ T <;> by_cases hu₀_in : ε ≤ u₀ ∧ u₀ ≤ T
    · have htri : ∀ y : E,
          |parabolicLapKernel d ε T (u, x - y) - parabolicLapKernel d ε T (u₀, x₀ - y)| ≤
            |Δ (heatKernel u : E → ℝ) (x - y) - Δ (heatKernel u : E → ℝ) (x₀ - y)| +
            |Δ (heatKernel u : E → ℝ) (x₀ - y) - Δ (heatKernel u₀ : E → ℝ) (x₀ - y)| := by
        intro y
        simp only [parabolicLapKernel_apply, hu_in, hu₀_in, and_self, ↓reduceIte]
        exact abs_sub_le _ _ _
      have hint_a : Integrable (fun y : E =>
          |Δ (heatKernel u : E → ℝ) (x - y) - Δ (heatKernel u : E → ℝ) (x₀ - y)|) volume :=
        (((integrable_laplacian_heatKernel hu_pos).comp_sub_left x).sub
          ((integrable_laplacian_heatKernel hu_pos).comp_sub_left x₀)).norm
      have hint_b : Integrable (fun y : E =>
          |Δ (heatKernel u : E → ℝ) (x₀ - y) - Δ (heatKernel u₀ : E → ℝ) (x₀ - y)|) volume :=
        (((integrable_laplacian_heatKernel hu_pos).comp_sub_left x₀).sub
          ((integrable_laplacian_heatKernel hu₀_pos).comp_sub_left x₀)).norm
      have hIa : ∫ y : E,
          |Δ (heatKernel u : E → ℝ) (x - y) - Δ (heatKernel u : E → ℝ) (x₀ - y)| ≤
          Csp * Real.sqrt d * r * u₀ ^ (-3 / 2 : ℝ) := by
        have hchg : ∫ y : E,
            |Δ (heatKernel u : E → ℝ) (x - y) - Δ (heatKernel u : E → ℝ) (x₀ - y)| =
            ∫ z : E, |Δ (heatKernel u : E → ℝ) (z - (x₀ - x)) -
              Δ (heatKernel u : E → ℝ) z| := by
          have heq : (fun y : E => |Δ (heatKernel u : E → ℝ) (x - y) -
              Δ (heatKernel u : E → ℝ) (x₀ - y)|) =
              fun y => (fun z : E => |Δ (heatKernel u : E → ℝ) (z - (x₀ - x)) -
                Δ (heatKernel u : E → ℝ) z|) (x₀ - y) := by
            ext y; simp [sub_sub_sub_cancel_left]
          rw [heq]
          exact integral_sub_left_eq_self (fun z : E =>
            |Δ (heatKernel u : E → ℝ) (z - (x₀ - x)) - Δ (heatKernel u : E → ℝ) z|) volume x₀
        rw [hchg]
        calc ∫ z : E, |Δ (heatKernel u : E → ℝ) (z - (x₀ - x)) - Δ (heatKernel u : E → ℝ) z|
            ≤ Csp * ‖x₀ - x‖ * u ^ (-3 / 2 : ℝ) := hsp u hu_pos (x₀ - x)
          _ ≤ Csp * (Real.sqrt d * r) * u₀ ^ (-3 / 2 : ℝ) := by
              rw [norm_sub_rev]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hx_dist hCsp.le)
                (Real.rpow_le_rpow_of_nonpos hu₀_pos hu_ge (by norm_num))
                (by positivity) (by positivity)
          _ = Csp * Real.sqrt d * r * u₀ ^ (-3 / 2 : ℝ) := by ring
      have hIb : ∫ y : E,
          |Δ (heatKernel u : E → ℝ) (x₀ - y) - Δ (heatKernel u₀ : E → ℝ) (x₀ - y)| ≤
          Ctm * r ^ 2 * u₀ ^ (-2 : ℝ) := by
        rw [integral_sub_left_eq_self (fun z : E =>
          |Δ (heatKernel u : E → ℝ) z - Δ (heatKernel u₀ : E → ℝ) z|) volume x₀]
        exact (htm u₀ u hu₀_pos hu_ge hu_le2).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_u hCtm.le)
            (by positivity))
      calc ∫ y : E, |parabolicLapKernel d ε T (u, x - y) -
            parabolicLapKernel d ε T (u₀, x₀ - y)|
          ≤ (∫ y : E, |Δ (heatKernel u : E → ℝ) (x - y) -
              Δ (heatKernel u : E → ℝ) (x₀ - y)|) +
            (∫ y : E, |Δ (heatKernel u : E → ℝ) (x₀ - y) -
              Δ (heatKernel u₀ : E → ℝ) (x₀ - y)|) :=
            (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hint_a.add hint_b)
              (.of_forall htri)).trans_eq (integral_add hint_a hint_b)
        _ ≤ Csp * Real.sqrt d * r * u₀ ^ (-3 / 2 : ℝ) + Ctm * r ^ 2 * u₀ ^ (-2 : ℝ) :=
            add_le_add hIa hIb
        _ ≤ _ := by linarith
    · have hu₀_mem : u₀ ∈ Ico (ε - r ^ 2) ε := by
        have hlt : u₀ < ε := by
          by_contra hge; push Not at hge
          exact hu₀_in ⟨hge, hu_ge.trans hu_in.2⟩
        exact ⟨by linarith [hu_in.1], hlt⟩
      have hI : ∫ y : E, |parabolicLapKernel d ε T (u, x - y) -
          parabolicLapKernel d ε T (u₀, x₀ - y)| ≤ lapHeatL1Const d / (4 * r ^ 2) := by
        have heq : (fun y : E => |parabolicLapKernel d ε T (u, x - y) -
            parabolicLapKernel d ε T (u₀, x₀ - y)|) =
            fun y : E => |Δ (heatKernel u : E → ℝ) (x - y)| := by
          ext y
          simp only [parabolicLapKernel_of_mem (z := (u, x - y)) hu_in,
            parabolicLapKernel_of_not_mem (z := (u₀, x₀ - y)) hu₀_in, sub_zero]
        rw [heq, integral_sub_left_eq_self (fun z : E => |Δ (heatKernel u : E → ℝ) z|) volume x]
        exact (integral_abs_laplacian_heatKernel_le hu_pos).trans
          (div_le_div_of_nonneg_left (lapHeatL1Const_pos d).le (by positivity)
            (hu₀_gt.le.trans hu_ge))
      rw [Set.indicator_of_mem hu₀_mem]
      linarith
    · have hu₀_mem : u₀ ∈ Ioc (T - r ^ 2) T := by
        have hgt : T < u := by
          by_contra hle; push Not at hle
          exact hu_in ⟨hu₀_in.1.trans hu_ge, hle⟩
        exact ⟨by linarith, hu₀_in.2⟩
      have hI : ∫ y : E, |parabolicLapKernel d ε T (u, x - y) -
          parabolicLapKernel d ε T (u₀, x₀ - y)| ≤ lapHeatL1Const d / (4 * r ^ 2) := by
        have heq : (fun y : E => |parabolicLapKernel d ε T (u, x - y) -
            parabolicLapKernel d ε T (u₀, x₀ - y)|) =
            fun y : E => |Δ (heatKernel u₀ : E → ℝ) (x₀ - y)| := by
          ext y
          simp only [parabolicLapKernel_of_not_mem (z := (u, x - y)) hu_in,
            parabolicLapKernel_of_mem (z := (u₀, x₀ - y)) hu₀_in, zero_sub, abs_neg]
        rw [heq,
          integral_sub_left_eq_self (fun z : E => |Δ (heatKernel u₀ : E → ℝ) z|) volume x₀]
        exact (integral_abs_laplacian_heatKernel_le hu₀_pos).trans
          (div_le_div_of_nonneg_left (lapHeatL1Const_pos d).le (by positivity) hu₀_gt.le)
      rw [Set.indicator_of_mem hu₀_mem]
      linarith
    · have h0 : ∀ y : E, |parabolicLapKernel d ε T (u, x - y) -
          parabolicLapKernel d ε T (u₀, x₀ - y)| = 0 := fun y => by
        simp only [parabolicLapKernel_of_not_mem (z := (u, x - y)) hu_in,
          parabolicLapKernel_of_not_mem (z := (u₀, x₀ - y)) hu₀_in, sub_self, abs_zero]
      simp only [h0, integral_zero]
      linarith

private lemma parabolicLapOp_far_kernel_integral_le {ε T r t₀ t Csp Ctm : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hεT : ε ≤ T) (hr : 0 < r) (ht_lo : t₀ ≤ t) (ht_hi : t < t₀ + r ^ 2)
    (hx_dist : ‖x - x₀‖ ≤ Real.sqrt d * r)
    (hCsp : 0 < Csp)
    (hsp : ∀ u : ℝ, 0 < u → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ z : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (z - h) -
          Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) z| ≤
        Csp * ‖h‖ * u ^ (-3 / 2 : ℝ))
    (hCtm : 0 < Ctm)
    (htm : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) z -
          Δ (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) z| ≤
        Ctm * (b - a) * a ^ (-2 : ℝ)) :
    let E := EuclideanSpace ℝ (Fin d)
    let R : ℝ := (2 * Real.sqrt d + 2) * r
    let Qstar : Set (ℝ × E) := Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) ×ˢ Metric.closedBall x₀ R
    ∫ q : ℝ × E, (Qstarᶜ).indicator (fun q : ℝ × E =>
        |parabolicLapKernel d ε T (t - q.1, x - q.2) -
          parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|) q ≤
      40 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) +
        (Csp * Real.sqrt d + Ctm / 4 + lapHeatL1Const d / 2) := by
  intro E R Qstar
  set Ctail : ℝ := 40 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)
  set Cpast : ℝ := Csp * Real.sqrt d + Ctm / 4 + lapHeatL1Const d / 2
  have hQstar_meas : MeasurableSet Qstar := measurableSet_Icc.prod measurableSet_closedBall
  have hhk : Integrable (parabolicLapKernel d ε T) volume := integrable_parabolicLapKernel hε hεT
  set φ : ℝ × E → ℝ := (Qstarᶜ).indicator fun q =>
    |parabolicLapKernel d ε T (t - q.1, x - q.2) -
      parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|
  have hφ_int : Integrable φ volume := by
    have hk1 : Integrable (fun q : ℝ × E => parabolicLapKernel d ε T (t - q.1, x - q.2))
        volume := by
      simpa [Prod.sub_def] using hhk.comp_sub_left (t, x)
    have hk2 : Integrable (fun q : ℝ × E => parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2))
        volume := by
      simpa [Prod.sub_def] using hhk.comp_sub_left (t₀, x₀)
    exact (hk1.sub hk2).norm.indicator hQstar_meas.compl
  have hφ_nn : ∀ q, 0 ≤ φ q := fun q => by
    by_cases hq : q ∈ Qstar <;> simp [φ, hq]
  set ψ_tail : ℝ → ℝ := (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator fun s =>
    (if ε ≤ t - s ∧ t - s ≤ T then
      4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0) +
    (if ε ≤ t₀ - s ∧ t₀ - s ≤ T then
      4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 else 0)
  set ψ_past : ℝ → ℝ := (Iio (t₀ - 4 * r ^ 2)).indicator fun s =>
    Csp * Real.sqrt d * r * (t₀ - s) ^ (-3 / 2 : ℝ) +
    Ctm * r ^ 2 * (t₀ - s) ^ (-2 : ℝ) +
    (Ico (ε - r ^ 2) ε).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) (t₀ - s) +
    (Ioc (T - r ^ 2) T).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) (t₀ - s)
  have hsec_le : ∀ s : ℝ, ∫ y : E, φ (s, y) ≤ ψ_tail s + ψ_past s :=
    parabolicLapOp_far_sec_le hε hr ht_lo ht_hi hx_dist hCsp hsp hCtm htm
  have hψ_tail_int : Integrable ψ_tail volume := by
    set K : ℝ := 4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2
    have hdom : Integrable ((Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator (fun _ => 2 * K))
        volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        ((integrableOn_const_iff (hC := eNorm_ne_top)).2 (Or.inr measure_Icc_lt_top))
    set S1 : Set ℝ := {s : ℝ | ε ≤ t - s ∧ t - s ≤ T}
    set S2 : Set ℝ := {s : ℝ | ε ≤ t₀ - s ∧ t₀ - s ≤ T}
    have hm1 : MeasurableSet S1 :=
      (measurableSet_le measurable_const (measurable_const.sub measurable_id)).inter
        (measurableSet_le (measurable_const.sub measurable_id) measurable_const)
    have hm2 : MeasurableSet S2 :=
      (measurableSet_le measurable_const (measurable_const.sub measurable_id)).inter
        (measurableSet_le (measurable_const.sub measurable_id) measurable_const)
    have hψm : Measurable ψ_tail := by
      have heq : ψ_tail = (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator
          (S1.indicator (fun _ => K) + S2.indicator (fun _ => K)) := by
        ext s; by_cases hs : s ∈ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) <;>
          simp [ψ_tail, hs, S1, S2, K, Set.indicator]
      rw [heq]
      exact ((measurable_const.indicator hm1).add
        (measurable_const.indicator hm2)).indicator measurableSet_Icc
    refine hdom.mono' hψm.aestronglyMeasurable (.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)
    · rw [Set.indicator_of_mem hs, show ψ_tail s =
          (if ε ≤ t - s ∧ t - s ≤ T then K else 0) +
          (if ε ≤ t₀ - s ∧ t₀ - s ≤ T then K else 0) by simp [ψ_tail, hs, K],
        Real.norm_of_nonneg (by positivity)]
      have hK : 0 ≤ K := by positivity
      split_ifs <;> linarith
    · simp [ψ_tail, hs]
  have hψ_tail_le : ∫ s : ℝ, ψ_tail s ≤ Ctail := by
    set K : ℝ := 4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2
    have hle : ∀ s : ℝ, ψ_tail s ≤
        (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator (fun _ => 2 * K) s := fun s => by
      by_cases hs : s ∈ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)
      · rw [Set.indicator_of_mem hs]
        simp only [ψ_tail, Set.indicator_of_mem hs]
        have hK : 0 ≤ K := by positivity
        split_ifs <;> linarith
      · simp [ψ_tail, hs]
    have hdom : Integrable ((Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator (fun _ => 2 * K))
        volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        ((integrableOn_const_iff (hC := eNorm_ne_top)).2 (Or.inr measure_Icc_lt_top))
    calc ∫ s : ℝ, ψ_tail s
        ≤ ∫ s : ℝ, (Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)).indicator (fun _ => 2 * K) s :=
          integral_mono_of_nonneg (.of_forall fun s => by
            by_cases hs : s ∈ Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2)
            · simp only [ψ_tail, Set.indicator_of_mem hs]; positivity
            · simp [ψ_tail, hs]) hdom (.of_forall hle)
      _ = (5 * r ^ 2) * (2 * K) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
            Real.volume_Icc, show t₀ + r ^ 2 - (t₀ - 4 * r ^ 2) = 5 * r ^ 2 by ring,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      _ = Ctail := by
          have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
          dsimp only [K, Ctail]; field_simp; ring
  set g1 : ℝ → ℝ := (Ioi (4 * r ^ 2)).indicator fun u =>
    Csp * Real.sqrt d * r * u ^ (-3 / 2 : ℝ)
  set g2 : ℝ → ℝ := (Ioi (4 * r ^ 2)).indicator fun u =>
    Ctm * r ^ 2 * u ^ (-2 : ℝ)
  set g3 : ℝ → ℝ := (Ioi (4 * r ^ 2)).indicator
    ((Ico (ε - r ^ 2) ε).indicator fun _ => lapHeatL1Const d / (4 * r ^ 2))
  set g4 : ℝ → ℝ := (Ioi (4 * r ^ 2)).indicator
    ((Ioc (T - r ^ 2) T).indicator fun _ => lapHeatL1Const d / (4 * r ^ 2))
  have hg1_int : Integrable g1 volume :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
        (by positivity : (0 : ℝ) < 4 * r ^ 2)).const_mul _)
  have hg2_int : Integrable g2 volume :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by positivity : (0 : ℝ) < 4 * r ^ 2)).const_mul _)
  have hg3_dom : Integrable
      ((Ico (ε - r ^ 2) ε).indicator fun _ => lapHeatL1Const d / (4 * r ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Ico).2
      ((integrableOn_const_iff (hC := eNorm_ne_top)).2 (Or.inr measure_Ico_lt_top))
  have hg3_int : Integrable g3 volume := hg3_dom.indicator measurableSet_Ioi
  have hg4_dom : Integrable
      ((Ioc (T - r ^ 2) T).indicator fun _ => lapHeatL1Const d / (4 * r ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((integrableOn_const_iff (hC := eNorm_ne_top)).2 (Or.inr measure_Ioc_lt_top))
  have hg4_int : Integrable g4 volume := hg4_dom.indicator measurableSet_Ioi
  have hψ_past_eq : ψ_past = fun s =>
      g1 (t₀ - s) + g2 (t₀ - s) + g3 (t₀ - s) + g4 (t₀ - s) := by
    ext s
    by_cases hs : s < t₀ - 4 * r ^ 2
    · have hs1 : s ∈ Iio (t₀ - 4 * r ^ 2) := hs
      have hs2 : t₀ - s ∈ Ioi (4 * r ^ 2) := by
        change 4 * r ^ 2 < t₀ - s; linarith
      simp [ψ_past, g1, g2, g3, g4, Set.indicator_of_mem hs1, Set.indicator_of_mem hs2]
    · have hs1 : s ∉ Iio (t₀ - 4 * r ^ 2) := hs
      have hs2 : t₀ - s ∉ Ioi (4 * r ^ 2) := by
        change ¬ (4 * r ^ 2 < t₀ - s); linarith
      simp [ψ_past, g1, g2, g3, g4, Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
  have hψ_past_int : Integrable ψ_past volume := by
    rw [hψ_past_eq]
    exact (((hg1_int.add hg2_int).add hg3_int).add hg4_int).comp_sub_left t₀
  have hg1_val : ∫ u : ℝ, g1 u = Csp * Real.sqrt d := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by positivity)]
    have hpow : (4 * r ^ 2) ^ (-3 / 2 + 1 : ℝ) = (2 * r)⁻¹ := by
      rw [show (-3 / 2 + 1 : ℝ) = -1 / 2 by norm_num, neg_div,
        Real.rpow_neg (by positivity), show (4 * r ^ 2) = (2 * r) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    have hrne : r ≠ 0 := hr.ne'
    field_simp; ring
  have hg2_val : ∫ u : ℝ, g2 u = Ctm / 4 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)]
    have hpow : (4 * r ^ 2) ^ (-2 + 1 : ℝ) = (4 * r ^ 2)⁻¹ := by
      rw [show (-2 + 1 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hpow]
    have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    field_simp; ring
  have hg3_le : ∫ u : ℝ, g3 u ≤ lapHeatL1Const d / 4 := by
    have hmono : ∫ u : ℝ, g3 u ≤
        ∫ u : ℝ, (Ico (ε - r ^ 2) ε).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) u := by
      refine integral_mono hg3_int hg3_dom fun u => ?_
      by_cases hu : u ∈ Ioi (4 * r ^ 2)
      · simp [g3, Set.indicator_of_mem hu]
      · rw [show g3 u = 0 by simp [g3, Set.indicator_of_notMem hu]]
        exact Set.indicator_nonneg (fun _ _ => by have := lapHeatL1Const_pos d; positivity) _
    refine hmono.trans_eq ?_
    rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real_def,
      Real.volume_Ico, show ε - (ε - r ^ 2) = r ^ 2 by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    field_simp
  have hg4_le : ∫ u : ℝ, g4 u ≤ lapHeatL1Const d / 4 := by
    have hmono : ∫ u : ℝ, g4 u ≤
        ∫ u : ℝ, (Ioc (T - r ^ 2) T).indicator (fun _ => lapHeatL1Const d / (4 * r ^ 2)) u := by
      refine integral_mono hg4_int hg4_dom fun u => ?_
      by_cases hu : u ∈ Ioi (4 * r ^ 2)
      · simp [g4, Set.indicator_of_mem hu]
      · rw [show g4 u = 0 by simp [g4, Set.indicator_of_notMem hu]]
        exact Set.indicator_nonneg (fun _ _ => by have := lapHeatL1Const_pos d; positivity) _
    refine hmono.trans_eq ?_
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
      Real.volume_Ioc, show T - (T - r ^ 2) = r ^ 2 by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    field_simp
  have hψ_past_le : ∫ s : ℝ, ψ_past s ≤ Cpast := by
    have h12 : Integrable (fun u => g1 u + g2 u) volume := hg1_int.add hg2_int
    have h123 : Integrable (fun u => g1 u + g2 u + g3 u) volume := h12.add hg3_int
    rw [hψ_past_eq,
      integral_sub_left_eq_self (fun u => g1 u + g2 u + g3 u + g4 u) volume t₀,
      integral_add h123 hg4_int, integral_add h12 hg3_int,
      integral_add hg1_int hg2_int, hg1_val, hg2_val]
    simp only [Cpast]
    linarith
  have hprod : ∫ q : ℝ × E, φ q = ∫ s : ℝ, ∫ y : E, φ (s, y) := by
    rw [Measure.volume_eq_prod] at hφ_int ⊢
    exact integral_prod φ hφ_int
  rw [show ∫ q : ℝ × E, (Qstarᶜ).indicator (fun q : ℝ × E =>
      |parabolicLapKernel d ε T (t - q.1, x - q.2) -
        parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|) q = ∫ q : ℝ × E, φ q from rfl, hprod]
  calc ∫ s : ℝ, ∫ y : E, φ (s, y)
      ≤ ∫ s : ℝ, (ψ_tail s + ψ_past s) :=
        integral_mono_of_nonneg (.of_forall fun s => integral_nonneg fun y => hφ_nn (s, y))
          (hψ_tail_int.add hψ_past_int) (.of_forall hsec_le)
    _ = (∫ s : ℝ, ψ_tail s) + (∫ s : ℝ, ψ_past s) := integral_add hψ_tail_int hψ_past_int
    _ ≤ Ctail + Cpast := add_le_add hψ_tail_le hψ_past_le

/-- **Uniform `L^∞ → BMO_par` bound** for `parabolicLapOp d ε T` across all `0 < ε ≤ T`. -/
theorem exists_parabolicSharpMaximal_parabolicLapOp_le (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {ε T M : ℝ}, 0 < ε → ε ≤ T → 0 ≤ M →
        ∀ {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
          AEStronglyMeasurable G volume → (∀ z, ‖G z‖ ≤ M) →
          ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
            parabolicSharpMaximal d (parabolicLapOp d ε T G) z ≤ ENNReal.ofReal (B * M) := by
  obtain ⟨Csp, hCsp, hsp⟩ := exists_integral_abs_laplacian_heatKernel_sub_space_le d
  obtain ⟨Ctm, hCtm, htm⟩ := exists_integral_abs_laplacian_heatKernel_sub_time_le d
  let E := EuclideanSpace ℝ (Fin d)
  set Cnear : ℝ := Real.sqrt (4 * (5 * (4 * Real.sqrt d + 4) ^ d))
  set Ctail : ℝ := 40 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)
  set Cpast : ℝ := Csp * Real.sqrt d + Ctm / 4 + lapHeatL1Const d / 2
  set B : ℝ := 2 * (Cnear + Ctail + Cpast)
  have hBpos : 0 < B := by
    have hL1 := lapHeatL1Const_pos d
    positivity
  refine ⟨B, hBpos, fun {ε T M} hε hεT hM {G} hGm hGM z => ?_⟩
  have hGtop : MemLp G ∞ volume := memLp_top_of_bound hGm M (.of_forall hGM)
  have hTGtop : MemLp (parabolicLapOp d ε T G) ∞ volume :=
    memLp_parabolicLapOp hε hεT le_top hGtop
  have hhk : Integrable (parabolicLapKernel d ε T) volume := integrable_parabolicLapKernel hε hεT
  -- It suffices to bound `⨍⁻ w in Q, ‖T G w - ⨍ y in Q, T G y‖ₑ` for every cube `Q ∋ z`.
  refine parabolicSharpMaximal_le fun k => ?_
  set i := parabolicDyadicIndex d k z
  set Q := parabolicCube d k i
  have hQfin : volume Q < ∞ := lt_top_iff_ne_top.2 (volume_parabolicCube_ne_top d k i)
  have hTGi : IntegrableOn (parabolicLapOp d ε T G) Q volume := by
    have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin.ne
    exact (hTGtop.restrict Q).integrable le_top
  set r : ℝ := (2 : ℝ) ^ k
  have hr : 0 < r := by positivity
  set t₀ : ℝ := (i.1 : ℝ) * r ^ 2
  set x₀ : E := WithLp.toLp 2 (fun j : Fin d => (i.2 j : ℝ) * r)
  set R : ℝ := (2 * Real.sqrt d + 2) * r
  have hR : 0 < R := by positivity
  set Qstar : Set (ℝ × E) := Icc (t₀ - 4 * r ^ 2) (t₀ + r ^ 2) ×ˢ Metric.closedBall x₀ R
  have hQstar_meas : MeasurableSet Qstar := measurableSet_Icc.prod measurableSet_closedBall
  set Gnear : ℝ × E → ℝ := Qstar.indicator G
  set Gfar : ℝ × E → ℝ := (Qstarᶜ).indicator G
  have hGsplit : G = Gnear + Gfar := by
    ext w
    by_cases hw : w ∈ Qstar <;> simp [Gnear, Gfar, hw]
  have hGnear_m : AEStronglyMeasurable Gnear volume := hGm.indicator hQstar_meas
  have hGfar_m : AEStronglyMeasurable Gfar volume := hGm.indicator hQstar_meas.compl
  have hGnear_bd : ∀ w, ‖Gnear w‖ ≤ M := fun w => by
    by_cases hw : w ∈ Qstar
    · simpa [Gnear, hw] using hGM w
    · simp [Gnear, hw, hM]
  have hGfar_bd : ∀ w, ‖Gfar w‖ ≤ M := fun w => by
    by_cases hw : w ∈ Qstar
    · simp [Gfar, hw, hM]
    · simpa [Gfar, hw] using hGM w
  have hTGsplit : ∀ w, parabolicLapOp d ε T G w =
      parabolicLapOp d ε T Gnear w + parabolicLapOp d ε T Gfar w := fun w => by
    conv_lhs => rw [hGsplit]
    exact parabolicLapOp_add_pointwise hε hεT hGnear_m hGfar_m hGnear_bd hGfar_bd w
  -- Near-field bound via `L²` Plancherel + Cauchy–Schwarz.
  have hvol_Qstar : volume Qstar ≤ ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d) * volume Q := by
    rw [show volume Q = ENNReal.ofReal (r ^ (d + 2)) from volume_parabolicCube d k i,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show t₀ + r ^ 2 - (t₀ - 4 * r ^ 2) = 5 * r ^ 2 by ring]
    calc ENNReal.ofReal (5 * r ^ 2) * volume (Metric.closedBall x₀ R)
        ≤ ENNReal.ofReal (5 * r ^ 2) * ENNReal.ofReal ((2 * R) ^ d) :=
          mul_le_mul_right (volume_closedBall_euclidean_le x₀ hR.le) _
      _ = ENNReal.ofReal (5 * r ^ 2 * (2 * R) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d * r ^ (d + 2)) := by
          congr 1
          have h2R : 2 * R = (4 * Real.sqrt d + 4) * r := by simp [R]; ring
          rw [h2R, mul_pow, pow_add]; ring
      _ = ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d) * ENNReal.ofReal (r ^ (d + 2)) :=
          ENNReal.ofReal_mul (by positivity)
  have hGnear_L2 : MemLp Gnear 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hGnear_m,
      ENNReal.toReal_ofNat]
    have hle : ∫⁻ w, ‖Gnear w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal M ^ (2 : ℝ) * volume Qstar := by
      calc ∫⁻ w, ‖Gnear w‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ w, Qstar.indicator (fun _ => ENNReal.ofReal M ^ (2 : ℝ)) w :=
            lintegral_mono fun w => by
              by_cases hw : w ∈ Qstar
              · rw [Set.indicator_of_mem hw]
                exact ENNReal.rpow_le_rpow
                  (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hGnear_bd w)) zero_le_two
              · simp [Gnear, hw]
        _ = ENNReal.ofReal M ^ (2 : ℝ) * volume Qstar :=
            lintegral_indicator_const hQstar_meas _
    have hfin_star : volume Qstar < ∞ :=
      hvol_Qstar.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQfin)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two
        ENNReal.ofReal_ne_top) hfin_star)).ne
  have hnear_avg : ⨍⁻ w in Q, ‖parabolicLapOp d ε T Gnear w‖ₑ ∂volume ≤
      ENNReal.ofReal (Cnear * M) := by
    have hQpos : volume Q ≠ 0 := (volume_parabolicCube_pos d k i).ne'
    have hQnt : volume Q ≠ ∞ := volume_parabolicCube_ne_top d k i
    have hcs : (⨍⁻ w in Q, ‖parabolicLapOp d ε T Gnear w‖ₑ ∂volume) ^ (2 : ℝ) ≤
        ⨍⁻ w in Q, ‖parabolicLapOp d ε T Gnear w‖ₑ ^ (2 : ℝ) ∂volume := by
      have hm_n := (memLp_parabolicLapOp hε hεT one_le_two hGnear_L2).aestronglyMeasurable.eNorm
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
        Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const hm_n.restrict
      simp only [one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at h1
      have hsq := ENNReal.rpow_le_rpow h1 zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.div_le_iff (ENNReal.rpow_pos (volume_parabolicCube_pos d k i) hQnt).ne'
          (ENNReal.rpow_ne_top_of_nonneg zero_le_two hQnt),
        show volume Q ^ (2 : ℝ) = volume Q * volume Q by rw [ENNReal.rpow_two, sq],
        div_eq_mul_inv, mul_assoc, ← mul_assoc (volume Q)⁻¹,
        ENNReal.inv_mul_cancel hQpos hQnt, one_mul, mul_comm]
      simpa only [Pi.mul_apply, one_mul] using hsq
    have hL2_est : ⨍⁻ w in Q, ‖parabolicLapOp d ε T Gnear w‖ₑ ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal ((Cnear * M) ^ 2) := by
      have hGsq : ∫⁻ w, ‖Gnear w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal M ^ (2 : ℝ) * volume Qstar := by
        calc ∫⁻ w, ‖Gnear w‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ w, Qstar.indicator (fun _ => ENNReal.ofReal M ^ (2 : ℝ)) w :=
              lintegral_mono fun w => by
                by_cases hw : w ∈ Qstar
                · rw [Set.indicator_of_mem hw]
                  exact ENNReal.rpow_le_rpow
                    (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hGnear_bd w))
                    zero_le_two
                · simp [Gnear, hw]
          _ = ENNReal.ofReal M ^ (2 : ℝ) * volume Qstar :=
              lintegral_indicator_const hQstar_meas _
      calc ⨍⁻ w in Q, ‖parabolicLapOp d ε T Gnear w‖ₑ ^ (2 : ℝ) ∂volume
          ≤ (∫⁻ w, ‖parabolicLapOp d ε T Gnear w‖ₑ ^ (2 : ℝ)) / volume Q := by
            rw [setLAverage_eq]
            exact ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _
        _ ≤ (4 * ∫⁻ w, ‖Gnear w‖ₑ ^ (2 : ℝ)) / volume Q :=
            ENNReal.div_le_div_right (lintegral_sq_parabolicLapOp_le hε hεT hGnear_L2) _
        _ ≤ (4 * (ENNReal.ofReal M ^ (2 : ℝ) *
              (ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d) * volume Q))) / volume Q := by
            refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
            exact hGsq.trans (mul_le_mul_right hvol_Qstar _)
        _ = 4 * ENNReal.ofReal M ^ (2 : ℝ) * ENNReal.ofReal (5 * (4 * Real.sqrt d + 4) ^ d) := by
            rw [← mul_assoc, ← mul_assoc, ENNReal.mul_div_cancel_right hQpos hQnt]
        _ = ENNReal.ofReal ((Cnear * M) ^ 2) := by
            have hCsq : Cnear ^ 2 = 4 * (5 * (4 * Real.sqrt d + 4) ^ d) :=
              Real.sq_sqrt (by positivity)
            rw [mul_pow, hCsq, ENNReal.ofReal_rpow_of_nonneg hM zero_le_two,
              show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [Real.rpow_two]; ring
    have hpow := ENNReal.rpow_le_rpow (hcs.trans hL2_est) (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
      show ((Cnear * M) ^ 2) ^ (1 / (2 : ℝ)) = Cnear * M by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hM)]] at hpow
    exact hpow
  -- Far-field pointwise oscillation bound on `Q`.
  have hfar_pt : ∀ w ∈ Q,
      |parabolicLapOp d ε T Gfar w - parabolicLapOp d ε T Gfar (t₀, x₀)| ≤
        (Ctail + Cpast) * M := by
    intro w hw
    rcases w with ⟨t, x⟩
    have hw_prod : (t, x) ∈ Ico (↑i.1 * (2 : ℝ) ^ (2 * k)) ((↑i.1 + 1) * (2 : ℝ) ^ (2 * k)) ×ˢ
        ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
          Set.univ.pi (fun j => Ico (↑(i.2 j) * (2 : ℝ) ^ k) ((↑(i.2 j) + 1) * (2 : ℝ) ^ k))) := by
      simpa only [Q, parabolicCube_eq_prod] using hw
    have hr2 : (2 : ℝ) ^ (2 * k) = r ^ 2 := by
      rw [show (2 : ℤ) * k = k * 2 by ring, zpow_mul]; simp [r]
    have ht_lo : t₀ ≤ t := by
      simpa only [t₀, hr2] using hw_prod.1.1
    have ht_hi : t < t₀ + r ^ 2 := by
      have := hw_prod.1.2
      rw [hr2] at this
      dsimp only [t₀]; linarith
    have hx_dist : ‖x - x₀‖ ≤ Real.sqrt d * r := by
      have hcoord : ∀ j : Fin d, |x j - x₀ j| ≤ r := fun j => by
        have hj := hw_prod.2 j (mem_univ j)
        simp only [x₀, r] at hj ⊢
        rw [abs_le]
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have hsq : ‖x - x₀‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin d, ‖(x - x₀) j‖ ^ 2
            ≤ ∑ _j : Fin d, r ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj := hcoord j
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              nlinarith [abs_nonneg (x j - x₀ j)]
          _ = (d : ℝ) * r ^ 2 := by simp
      calc ‖x - x₀‖ = Real.sqrt (‖x - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt d * r := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]
    -- Write both convolutions as integrals over `q = (s, y) ∈ ℝ × E`.
    have hconv_w : parabolicLapOp d ε T Gfar (t, x) =
        ∫ q : ℝ × E, parabolicLapKernel d ε T (t - q.1, x - q.2) * Gfar q := by
      rw [parabolicLapOp_def, convolution_lsmul_swap]; rfl
    have hconv_0 : parabolicLapOp d ε T Gfar (t₀, x₀) =
        ∫ q : ℝ × E, parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2) * Gfar q := by
      rw [parabolicLapOp_def, convolution_lsmul_swap]; rfl
    have hint_w : Integrable
        (fun q : ℝ × E => parabolicLapKernel d ε T (t - q.1, x - q.2) * Gfar q) volume := by
      simpa [Prod.sub_def, sub_sub_cancel] using
        (integrable_kernel_mul_sub hε hεT hGfar_m hGfar_bd (t, x)).comp_sub_left (t, x)
    have hint_0 : Integrable
        (fun q : ℝ × E => parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2) * Gfar q) volume := by
      simpa [Prod.sub_def, sub_sub_cancel] using
        (integrable_kernel_mul_sub hε hεT hGfar_m hGfar_bd (t₀, x₀)).comp_sub_left (t₀, x₀)
    rw [hconv_w, hconv_0, ← integral_sub hint_w hint_0]
    have hdiff_le : |∫ q : ℝ × E, (parabolicLapKernel d ε T (t - q.1, x - q.2) * Gfar q -
          parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2) * Gfar q)| ≤
        M * ∫ q : ℝ × E, (Qstarᶜ).indicator (fun q =>
          |parabolicLapKernel d ε T (t - q.1, x - q.2) -
            parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|) q := by
      have hint_ker : Integrable (fun q : ℝ × E =>
          (Qstarᶜ).indicator (fun q =>
            |parabolicLapKernel d ε T (t - q.1, x - q.2) -
              parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|) q) volume := by
        have hk1 : Integrable (fun q : ℝ × E => parabolicLapKernel d ε T (t - q.1, x - q.2))
            volume := by
          simpa [Prod.sub_def] using hhk.comp_sub_left (t, x)
        have hk2 : Integrable (fun q : ℝ × E => parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2))
            volume := by
          simpa [Prod.sub_def] using hhk.comp_sub_left (t₀, x₀)
        exact (hk1.sub hk2).norm.indicator hQstar_meas.compl
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint_ker.const_mul M) (.of_forall fun q => ?_)
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      by_cases hq : q ∈ Qstar
      · simp [Gfar, hq]
      · rw [Set.indicator_of_mem hq, mul_comm M]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hGfar_bd q)
          (abs_nonneg _)
    have hφ_int_le : ∫ q : ℝ × E, (Qstarᶜ).indicator (fun q : ℝ × E =>
          |parabolicLapKernel d ε T (t - q.1, x - q.2) -
            parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|) q ≤ Ctail + Cpast :=
      parabolicLapOp_far_kernel_integral_le hε hεT hr ht_lo ht_hi hx_dist hCsp hsp hCtm htm
    calc |∫ q : ℝ × E, (parabolicLapKernel d ε T (t - q.1, x - q.2) * Gfar q -
            parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2) * Gfar q)|
        ≤ M * ∫ q : ℝ × E, (Qstarᶜ).indicator (fun q : ℝ × E =>
            |parabolicLapKernel d ε T (t - q.1, x - q.2) -
              parabolicLapKernel d ε T (t₀ - q.1, x₀ - q.2)|) q := hdiff_le
      _ ≤ M * (Ctail + Cpast) := mul_le_mul_of_nonneg_left hφ_int_le hM
      _ = (Ctail + Cpast) * M := mul_comm _ _
  -- Combine near-field `L¹`-average and far-field pointwise oscillation around `T Gfar (t₀, x₀)`.
  set cQ : ℝ := parabolicLapOp d ε T Gfar (t₀, x₀)
  have hosc : ⨍⁻ w in Q, ‖parabolicLapOp d ε T G w - cQ‖ₑ ∂volume ≤
      ENNReal.ofReal ((Cnear + Ctail + Cpast) * M) := by
    have hQpos : volume Q ≠ 0 := (volume_parabolicCube_pos d k i).ne'
    have hQnt : volume Q ≠ ∞ := volume_parabolicCube_ne_top d k i
    have hpt : ∀ w ∈ Q, ‖parabolicLapOp d ε T G w - cQ‖ₑ ≤
        ‖parabolicLapOp d ε T Gnear w‖ₑ + ENNReal.ofReal ((Ctail + Cpast) * M) := by
      intro w hw
      have hsub : parabolicLapOp d ε T G w - cQ =
          parabolicLapOp d ε T Gnear w + (parabolicLapOp d ε T Gfar w - cQ) := by
        rw [hTGsplit w]; ring
      rw [hsub]
      refine (eNorm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hfar_pt w hw)
    calc ⨍⁻ w in Q, ‖parabolicLapOp d ε T G w - cQ‖ₑ ∂volume
        ≤ ⨍⁻ w in Q, (‖parabolicLapOp d ε T Gnear w‖ₑ +
            ENNReal.ofReal ((Ctail + Cpast) * M)) ∂volume := by
          rw [setLAverage_eq, setLAverage_eq]
          exact ENNReal.div_le_div_right
            (setLIntegral_mono' (measurableSet_parabolicCube d k i) hpt) _
      _ = (⨍⁻ w in Q, ‖parabolicLapOp d ε T Gnear w‖ₑ ∂volume) +
            ENNReal.ofReal ((Ctail + Cpast) * M) := by
          rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
            ENNReal.add_div, ENNReal.mul_div_cancel_right hQpos hQnt, ← setLAverage_eq]
      _ ≤ ENNReal.ofReal (Cnear * M) + ENNReal.ofReal ((Ctail + Cpast) * M) :=
          add_le_add_left hnear_avg _
      _ = ENNReal.ofReal ((Cnear + Ctail + Cpast) * M) := by
          have hCnear_nn : 0 ≤ Cnear := Real.sqrt_nonneg _
          have hCtail_nn : 0 ≤ Ctail := by simp only [Ctail]; positivity
          have hCpast_nn : 0 ≤ Cpast := by
            have hL1 := (lapHeatL1Const_pos d).le
            simp only [Cpast]; positivity
          rw [← ENNReal.ofReal_add (mul_nonneg hCnear_nn hM)
            (mul_nonneg (add_nonneg hCtail_nn hCpast_nn) hM)]
          congr 1; ring
  calc ⨍⁻ w in Q, ‖parabolicLapOp d ε T G w - ⨍ y in Q, parabolicLapOp d ε T G y ∂volume‖ₑ
        ∂volume
      ≤ 2 * ⨍⁻ w in Q, ‖parabolicLapOp d ε T G w - cQ‖ₑ ∂volume :=
        setLAverage_enorm_sub_setAverage_le hTGi cQ
    _ ≤ 2 * ENNReal.ofReal ((Cnear + Ctail + Cpast) * M) := mul_le_mul_right hosc 2
    _ = ENNReal.ofReal (B * M) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1; simp only [B]; ring

private lemma lintegral_parabolicLapOp_rpow_le_of_memLp_two
    {p B : ℝ} (hp : 2 < p) (hB : 0 < B)
    (hBMO : ∀ {ε T M : ℝ}, 0 < ε → ε ≤ T → 0 ≤ M →
      ∀ {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
        AEStronglyMeasurable G volume → (∀ z, ‖G z‖ ≤ M) →
        ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          parabolicSharpMaximal d (parabolicLapOp d ε T G) z ≤ ENNReal.ofReal (B * M))
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF2 : MemLp F 2 volume) :
    ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖parabolicLapOp d ε T F z‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p 2 B) *
        ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖F z‖ₑ ^ p ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  set F₀ : ℝ × E → ℝ := hF2.aestronglyMeasurable.mk F
  have hF₀m : StronglyMeasurable F₀ := hF2.aestronglyMeasurable.stronglyMeasurable_mk
  have hF_eq : F =ᵐ[volume] F₀ := hF2.aestronglyMeasurable.ae_eq_mk
  have hF₀2 : MemLp F₀ 2 volume := hF2.ae_eq hF_eq
  have hTF_eq : parabolicLapOp d ε T F =ᵐ[volume] parabolicLapOp d ε T F₀ := by
    have h0 : eLpNorm (parabolicLapOp d ε T (F - F₀)) 2 volume = 0 := by
      refine le_antisymm ?_ bot_le
      have hsub : eLpNorm (F - F₀) 2 volume = 0 := by
        have hsub_zero : F - F₀ =ᵐ[volume] 0 :=
          hF_eq.mono fun z hz => by simp [Pi.sub_apply, hz]
        rw [eLpNorm_congr_ae hsub_zero, eLpNorm_zero]
      calc eLpNorm (parabolicLapOp d ε T (F - F₀)) 2 volume
          ≤ eLpNorm (parabolicLapKernel d ε T) 1 volume * eLpNorm (F - F₀) 2 volume :=
            eLpNorm_parabolicLapOp_le_young hε hεT one_le_two (hF2.sub hF₀2).aestronglyMeasurable
        _ = 0 := by rw [hsub, mul_zero]
    have hzero : parabolicLapOp d ε T (F - F₀) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff two_ne_zero).1 h0
    filter_upwards [parabolicLapOp_sub_ae hε hεT one_le_two ENNReal.ofNat_ne_top hF2 hF₀2,
      hzero] with z hsub hz
    have hdiff0 : parabolicLapOp d ε T F z - parabolicLapOp d ε T F₀ z = 0 := by
      change (parabolicLapOp d ε T F - parabolicLapOp d ε T F₀) z = 0
      rw [← hsub]; exact hz
    linarith
  have hTF2 : MemLp (parabolicLapOp d ε T F) 2 volume := memLp_parabolicLapOp hε hεT one_le_two hF2
  refine lintegral_enorm_rpow_le_of_parabolic_l2_bmo hp hB.le hTF2
    hF2.aestronglyMeasurable.eNorm ?_
  intro lam hlam
  set S : Set (ℝ × E) := {z | lam < |F₀ z|}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hF₀m.measurable)
  set G₁ : ℝ × E → ℝ := S.indicator F₀
  set G₂ : ℝ × E → ℝ := (Sᶜ).indicator F₀
  have hG₁2 : MemLp G₁ 2 volume := hF₀2.indicator hSm.nullMeasurableSet
  have hG₂2 : MemLp G₂ 2 volume := hF₀2.indicator hSm.compl.nullMeasurableSet
  have hGsplit : F₀ = G₁ + G₂ := by
    ext z; by_cases hz : z ∈ S <;> simp [G₁, G₂, hz]
  have hG₂bd : ∀ z, ‖G₂ z‖ ≤ lam := fun z => by
    by_cases hz : z ∈ S
    · simp [G₂, hz, hlam.le]
    · rw [show G₂ z = F₀ z by simp [G₂, hz], Real.norm_eq_abs]
      exact not_lt.1 hz
  refine ⟨parabolicLapOp d ε T G₁, parabolicLapOp d ε T G₂,
    memLp_parabolicLapOp hε hεT one_le_two hG₁2,
    memLp_parabolicLapOp hε hεT one_le_two hG₂2, ?_, ?_, ?_⟩
  · filter_upwards [hTF_eq,
      parabolicLapOp_add_ae hε hεT one_le_two ENNReal.ofNat_ne_top hG₁2 hG₂2] with z hz1 hz2
    rw [hz1, hGsplit, hz2]
    simp
  · calc ∫⁻ z, ‖parabolicLapOp d ε T G₁ z‖ₑ ^ (2 : ℝ) ∂volume
        ≤ 4 * ∫⁻ z, ‖G₁ z‖ₑ ^ (2 : ℝ) ∂volume := lintegral_sq_parabolicLapOp_le hε hεT hG₁2
      _ = ENNReal.ofReal (2 ^ 2) * ∫⁻ z in S, ‖F₀ z‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) by norm_num]
          congr 1
          rw [← lintegral_indicator hSm]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ S <;> simp [G₁, hz]
      _ = ENNReal.ofReal (2 ^ 2) *
            ∫⁻ z in {z | ENNReal.ofReal lam < ‖F z‖ₑ}, ‖F z‖ₑ ^ (2 : ℝ) ∂volume := by
          congr 1
          have hset_eq : (S.indicator fun z => ‖F₀ z‖ₑ ^ (2 : ℝ)) =ᵐ[volume]
              ({z | ENNReal.ofReal lam < ‖F z‖ₑ}).indicator fun z => ‖F z‖ₑ ^ (2 : ℝ) := by
            filter_upwards [hF_eq] with z hz
            have hiff : z ∈ S ↔ ENNReal.ofReal lam < ‖F z‖ₑ := by
              rw [hz, ← ofReal_norm, Real.norm_eq_abs,
                ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]
              rfl
            by_cases hmem : z ∈ S
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.1 hmem), hz]
            · rw [Set.indicator_of_notMem hmem,
                Set.indicator_of_notMem (mt hiff.2 hmem)]
          rw [← lintegral_indicator hSm, lintegral_congr_ae hset_eq]
          have hSm2 : NullMeasurableSet {z | ENNReal.ofReal lam < ‖F z‖ₑ} volume :=
            nullMeasurableSet_lt aemeasurable_const hF2.aestronglyMeasurable.eNorm
          rw [lintegral_indicator₀ hSm2]
  · exact hBMO hε hεT hlam.le hG₂2.aestronglyMeasurable hG₂bd

/-- **Uniform parabolic Calderón–Zygmund `Lᵖ` bound (`p ≥ 2`)** for `parabolicLapOp d ε T`
across all `0 < ε ≤ T`. -/
theorem exists_lintegral_parabolicLapOp_rpow_le (d : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0, (0 : ℝ≥0) < C ∧
      ∀ {ε T : ℝ}, 0 < ε → ε ≤ T →
        ∀ {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
          MemLp F (ENNReal.ofReal p) volume →
          ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖parabolicLapOp d ε T F z‖ₑ ^ p ∂volume ≤
            (C : ℝ≥0∞) * ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖F z‖ₑ ^ p ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases hp.eq_or_lt with rfl | hp2
  · refine ⟨4, by norm_num, fun {ε T} hε hεT {F} hF => ?_⟩
    have hF2 : MemLp F 2 volume := by simpa using hF
    simpa using lintegral_sq_parabolicLapOp_le hε hεT hF2
  obtain ⟨B, hBpos, hBMO⟩ := exists_parabolicSharpMaximal_parabolicLapOp_le d
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hCpos : 0 < parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p 2 B :=
    mul_pos (parabolicFeffermanSteinConst_pos d p)
      (parabolicMarcinkiewiczConst_pos hp2 two_pos hBpos.le)
  set Cnn : ℝ≥0 := ⟨parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p 2 B,
    hCpos.le⟩
  refine ⟨Cnn, NNReal.coe_pos.1 hCpos, fun {ε T} hε hεT {F} hF => ?_⟩
  have hCcoe : (Cnn : ℝ≥0∞) =
      ENNReal.ofReal (parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p 2 B) :=
    (ENNReal.ofReal_eq_coe_nnreal hCpos.le).symm
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by simp [q, hp0]
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  set Fseq : ℕ → ℝ × E → ℝ := fun n => (Metric.ball (0 : ℝ × E) (n : ℝ)).indicator F
  have hFseq_p : ∀ n, MemLp (Fseq n) q volume := fun n =>
    hF.indicator
      (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ × E) (n : ℝ))).nullMeasurableSet
  have hFseq_2 : ∀ n, MemLp (Fseq n) 2 volume := fun n => by
    have hfin : volume (Metric.ball (0 : ℝ × E) (n : ℝ)) < ∞ := MeasureTheory.measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ × E) (n : ℝ))) :=
      isFiniteMeasure_restrict.2 hfin.ne
    have h2q : (2 : ℝ≥0∞) ≤ q := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp2.le
    have hres : MemLp F 2 (volume.restrict (Metric.ball (0 : ℝ × E) (n : ℝ))) :=
      (hF.restrict _).mono_exponent h2q
    have hmeas : MeasurableSet (Metric.ball (0 : ℝ × E) (n : ℝ)) := measurableSet_ball
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hmeas.nullMeasurableSet]
    exact hres.eLpNorm_lt_top
  have hdiff_tendsto : Tendsto (fun n => eLpNorm (F - Fseq n) q volume) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (F - Fseq n) q volume =
        (∫⁻ z, ‖(F - Fseq n) z‖ₑ ^ p) ^ (1 / p) := fun n => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        (hF.sub (hFseq_p n)).aestronglyMeasurable, hqtoReal]
    simp_rw [hle]
    have hdom : ∫⁻ z : ℝ × E, ‖F z‖ₑ ^ p ≠ ∞ := by
      have h := hF.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF.aestronglyMeasurable, hqtoReal] at h
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / p)).1 h).ne
    have hint_t : Tendsto (fun n => ∫⁻ z : ℝ × E, ‖(F - Fseq n) z‖ₑ ^ p) atTop (𝓝 0) := by
      have ht := tendsto_lintegral_of_dominated_convergence'
        (F := fun n z => ‖(F - Fseq n) z‖ₑ ^ p) (f := fun _ => (0 : ℝ≥0∞))
        (fun z : ℝ × E => ‖F z‖ₑ ^ p)
        (fun n => (hF.sub (hFseq_p n)).aestronglyMeasurable.eNorm.pow_const p)
        (fun n => .of_forall fun z => by
          by_cases hz : z ∈ Metric.ball (0 : ℝ × E) (n : ℝ)
          · simp [Fseq, Set.indicator_of_mem hz, ENNReal.zero_rpow_of_pos hp0]
          · simp [Fseq, Set.indicator_of_notMem hz])
        hdom
        (.of_forall fun z => by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
          filter_upwards [eventually_ge_atTop N] with n hn
          have hz : z ∈ Metric.ball (0 : ℝ × E) (n : ℝ) := by
            rw [Metric.mem_ball, dist_zero_right]
            exact hN.trans_le (Nat.cast_le.2 hn)
          simp [Fseq, Set.indicator_of_mem hz, ENNReal.zero_rpow_of_pos hp0])
      simpa using ht
    have hcomp :=
      (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hint_t
    have h0r : (0 : ℝ≥0∞) ^ (1 / p) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
    rw [h0r] at hcomp
    exact hcomp
  have hOp_tendsto :
      Tendsto (fun n => eLpNorm (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) q volume)
        atTop (𝓝 0) := by
    have hKfin : eLpNorm (parabolicLapKernel d ε T) 1 volume ≠ ∞ :=
      (memLp_one_iff_integrable.2 (integrable_parabolicLapKernel hε hεT)).eLpNorm_lt_top.ne
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ENNReal.Tendsto.const_mul hdiff_tendsto (.inr hKfin)))
      (fun _ => bot_le) (fun n => ?_)
    rw [eLpNorm_congr_ae (parabolicLapOp_sub_ae hε hεT hp1 hqtop hF (hFseq_p n)).symm]
    exact eLpNorm_parabolicLapOp_le_young hε hεT hp1 (hF.sub (hFseq_p n)).aestronglyMeasurable
  have hT_le : ∀ n, eLpNorm (parabolicLapOp d ε T (Fseq n)) q volume ≤
      (Cnn : ℝ≥0∞) ^ (1 / p) * eLpNorm F q volume := fun n => by
    have hbd := lintegral_parabolicLapOp_rpow_le_of_memLp_two hp2 hBpos hBMO hε hεT (hFseq_2 n)
    have hmono : ∫⁻ z, ‖Fseq n z‖ₑ ^ p ≤ ∫⁻ z, ‖F z‖ₑ ^ p :=
      lintegral_mono fun z => by
        by_cases hz : z ∈ Metric.ball (0 : ℝ × E) (n : ℝ)
        · simp [Fseq, Set.indicator_of_mem hz]
        · simp [Fseq, Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hp0]
    have hle : ∫⁻ z, ‖parabolicLapOp d ε T (Fseq n) z‖ₑ ^ p ≤
        (Cnn : ℝ≥0∞) * ∫⁻ z, ‖F z‖ₑ ^ p := by
      rw [hCcoe]; exact hbd.trans (by gcongr)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        (memLp_parabolicLapOp hε hεT hp1 (hFseq_p n)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF.aestronglyMeasurable, hqtoReal]
    calc (∫⁻ z, ‖parabolicLapOp d ε T (Fseq n) z‖ₑ ^ p) ^ (1 / p)
        ≤ ((Cnn : ℝ≥0∞) * ∫⁻ z, ‖F z‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hle (by positivity)
      _ = (Cnn : ℝ≥0∞) ^ (1 / p) * (∫⁻ z, ‖F z‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hnorm_le : eLpNorm (parabolicLapOp d ε T F) q volume ≤
      (Cnn : ℝ≥0∞) ^ (1 / p) * eLpNorm F q volume := by
    have htri : ∀ n, eLpNorm (parabolicLapOp d ε T F) q volume ≤
        eLpNorm (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) q volume +
          (Cnn : ℝ≥0∞) ^ (1 / p) * eLpNorm F q volume := fun n => by
      have heq : parabolicLapOp d ε T F =
          (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) +
            parabolicLapOp d ε T (Fseq n) := by ext z; simp
      calc eLpNorm (parabolicLapOp d ε T F) q volume
          ≤ eLpNorm (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) q volume +
              eLpNorm (parabolicLapOp d ε T (Fseq n)) q volume := by
            conv_lhs => rw [heq]
            exact eLpNorm_add_le hp1
        _ ≤ _ := add_le_add_right (hT_le n) _
    exact ge_of_tendsto (by simpa using hOp_tendsto.add tendsto_const_nhds) (.of_forall htri)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
      (memLp_parabolicLapOp hε hεT hp1 hF).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF.aestronglyMeasurable, hqtoReal] at hnorm_le
  have hpow := ENNReal.rpow_le_rpow hnorm_le hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  exact hpow

end ParabolicLapLp

end ProbabilityTheory
