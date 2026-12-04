module

public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Chiarenza–Frasca Maximal Theorem in Morrey Spaces

This module establishes the Chiarenza–Frasca boundedness theorem for the uncentered and centered
Hardy–Littlewood maximal operators (`TauCeti.uncenteredMaximalFunction` and
`TauCeti.maximalFunction`) on Morrey spaces `ℳ^{p, λ}(E, F; μ)` for `1 < p` and
`λ < finrank ℝ E` over a nontrivial finite-dimensional real normed space with additive Haar measure,
via the Hölder–Morrey closed-ball `L^1` estimate (`MeasureTheory.setLIntegral_closedBall_le_morrey`)
and a near-field and far-field decomposition on `closedBall x₀ (2 * r)`.

## Main declarations

* `MeasureTheory.setLIntegral_closedBall_le_morrey`: Hölder–Morrey closed-ball `L^1` estimate
  controlling `∫⁻ y in closedBall x R, ‖f y‖ₑ ∂μ` by `eMorreySeminorm μ p lam f`.
* `MeasureTheory.exists_eMorreySeminorm_uncenteredMaximalFunction_le`: Chiarenza–Frasca maximal
  theorem for `TauCeti.uncenteredMaximalFunction` on `ℳ^{p, λ}(μ)`.
* `MeasureTheory.exists_eMorreySeminorm_maximalFunction_le`: Chiarenza–Frasca maximal theorem for
  `TauCeti.maximalFunction` and its pointwise domination by `TauCeti.uncenteredMaximalFunction`.
* `MeasureTheory.MemMorrey.uncenteredMaximalFunction`, `MeasureTheory.MemMorrey.maximalFunction`:
  `MemMorrey` closure of the real-valued uncentered and centered maximal functions.
-/

@[expose] public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Chiarenza–Frasca Maximal Theorem (`thm:ha-chiarenza-frasca-adams`) -/

section ChiarenzaFrasca

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F]

/-- Hölder–Morrey closed-ball `L^1` estimate: for `1 ≤ p` and `R > 0`, `∫⁻_{closedBall x R} ‖f‖ₑ`
is controlled by `R ^ (n - (n - lam) / p) * eMorreySeminorm μ p lam f` without measurability
hypotheses on `f`. -/
theorem setLIntegral_closedBall_le_morrey (μ : Measure E) [μ.IsAddHaarMeasure]
    {p lam : ℝ} (hp : 1 ≤ p) (f : E → F) (x : E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in closedBall x R, ‖f y‖ₑ ∂μ ≤
      μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
        ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) - (finrank ℝ E - lam) / p)) *
          eMorreySeminorm μ p lam f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp hp0.le)
  have h1 := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := μ.restrict (closedBall x R)) (u := fun y ↦ ‖f y‖ₑ) hp
  rw [Measure.restrict_apply_univ] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show (p - 1) * (1 / p) = 1 - 1 / p by field_simp] at h2
  have hint_le : (∫⁻ y in closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (R ^ (lam / p)) * eMorreySeminorm μ p lam f := by
    have hm := ENNReal.rpow_le_rpow (le_eMorreySeminormPow (μ := μ) (p := p) (lam := lam)
      (f := f) x hR) (one_div_nonneg.mpr hp0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le] at hm
    have hmul : ENNReal.ofReal (R ^ (lam / p)) * ENNReal.ofReal (R ^ (-lam * (1 / p))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR,
        show lam / p + -lam * (1 / p) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    calc (∫⁻ y in closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p)
      _ = ENNReal.ofReal (R ^ (lam / p)) * (ENNReal.ofReal (R ^ (-lam * (1 / p))) *
            (∫⁻ y in closedBall x R, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p)) := by rw [← mul_assoc, hmul, one_mul]
      _ ≤ ENNReal.ofReal (R ^ (lam / p)) * eMorreySeminorm μ p lam f := mul_le_mul_right hm _
  calc ∫⁻ y in closedBall x R, ‖f y‖ₑ ∂μ
    _ ≤ μ (closedBall x R) ^ (1 - 1 / p) *
          (ENNReal.ofReal (R ^ (lam / p)) * eMorreySeminorm μ p lam f) :=
        h2.trans (mul_le_mul_right hint_le _)
    _ = μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
          ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) - (finrank ℝ E - lam) / p)) *
            eMorreySeminorm μ p lam f := by
        rw [μ.addHaar_closedBall' x hR.le, ← Real.rpow_natCast R,
          ENNReal.mul_rpow_of_nonneg _ _ hs,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le]
        have hre : ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) *
            ENNReal.ofReal (R ^ (lam / p)) =
              ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) - (finrank ℝ E - lam) / p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR]; congr 2; field_simp; ring
        calc (ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) *
              μ (closedBall (0 : E) 1) ^ (1 - 1 / p)) *
                (ENNReal.ofReal (R ^ (lam / p)) * eMorreySeminorm μ p lam f)
          _ = μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                (ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) *
                  ENNReal.ofReal (R ^ (lam / p))) * eMorreySeminorm μ p lam f := by ring
          _ = _ := by rw [hre]

/-- Far-field pointwise control of the uncentered maximal function of the exterior indicator
`1_{(closedBall x₀ (2 r))ᶜ} ‖f‖ₑ` on `closedBall x₀ r`. -/
private lemma uncenteredMaximalFunction_compl_closedBall_le (μ : Measure E) [μ.IsAddHaarMeasure]
    [Nontrivial E] {p lam : ℝ} (hp : 1 ≤ p) (hlam : lam < finrank ℝ E) (f : E → F)
    (x₀ : E) {r : ℝ} (hr : 0 < r) {y : E} (hy : y ∈ closedBall x₀ r) :
    TauCeti.uncenteredMaximalFunction μ
      ((closedBall x₀ (2 * r))ᶜ.indicator fun z ↦ ‖f z‖ₑ) y ≤
        (μ (ball (0 : E) 1))⁻¹ * μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
          ENNReal.ofReal (4 ^ ((finrank ℝ E : ℝ) - (finrank ℝ E - lam) / p) *
            (1 / 2) ^ (-((finrank ℝ E - lam) / p))) *
            ENNReal.ofReal (r ^ (-((finrank ℝ E - lam) / p))) *
              eMorreySeminorm μ p lam f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set δ := ((finrank ℝ E : ℝ) - lam) / p
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlam) hp0
  let g₂ : E → ℝ≥0∞ := (closedBall x₀ (2 * r))ᶜ.indicator fun z ↦ ‖f z‖ₑ
  refine TauCeti.uncenteredMaximalFunction_le fun z ρ hyz ↦ ?_
  have hρ : 0 < ρ := pos_of_mem_ball hyz
  by_cases hdisj : Disjoint (ball z ρ) (closedBall x₀ (2 * r))ᶜ
  · have hzero : ∀ w ∈ ball z ρ, ‖g₂ w‖ₑ = 0 := fun w hw ↦ by
      simp [g₂, indicator_of_notMem (disjoint_left.mp hdisj hw)]
    rw [setLAverage_congr_fun measurableSet_ball hzero]; simp
  · obtain ⟨w, hwB, hwC⟩ := not_disjoint_iff.mp hdisj
    have hw_gt : 2 * r < dist w x₀ := not_le.mp (by simpa [mem_closedBall] using hwC)
    have hr_lt_2ρ : r < 2 * ρ := by
      have : dist w x₀ < 2 * ρ + r :=
        calc dist w x₀ ≤ dist w z + dist z x₀ := dist_triangle w z x₀
          _ ≤ dist w z + (dist z y + dist y x₀) :=
              add_le_add_right (dist_triangle z y x₀) (dist w z)
          _ < ρ + (ρ + r) := add_lt_add (mem_ball.mp hwB)
              (add_lt_add_of_lt_of_le (mem_ball'.mp hyz) (mem_closedBall.mp hy))
          _ = 2 * ρ + r := by ring
      linarith
    have hsub : ball z ρ ⊆ closedBall x₀ (4 * ρ) := fun v hv ↦ mem_closedBall.mpr <| by
      calc dist v x₀ ≤ dist v z + (dist z y + dist y x₀) :=
            (dist_triangle v z x₀).trans (add_le_add_right (dist_triangle z y x₀) (dist v z))
        _ ≤ ρ + (ρ + r) := add_le_add (mem_ball.mp hv).le
            (add_le_add (mem_ball'.mp hyz).le (mem_closedBall.mp hy))
        _ ≤ 4 * ρ := by linarith
    have h4ρ : 0 < 4 * ρ := by positivity
    have hint : ∫⁻ v in ball z ρ, ‖g₂ v‖ₑ ∂μ ≤ ∫⁻ v in closedBall x₀ (4 * ρ), ‖f v‖ₑ ∂μ :=
      (lintegral_mono fun v ↦ by simp only [g₂, eNorm_eq_self]; exact indicator_le_self _ _ v).trans
        (lintegral_mono_set hsub)
    have hρ_decay : ENNReal.ofReal (ρ ^ (-δ)) ≤
        ENNReal.ofReal ((1 / 2) ^ (-δ)) * ENNReal.ofReal (r ^ (-δ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) hr.le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hδ.le))
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, μ.addHaar_ball z hρ.le, ← Real.rpow_natCast ρ]
    have hρn_pos : 0 < ρ ^ (finrank ℝ E : ℝ) := Real.rpow_pos_of_pos hρ _
    have hρn_ne0 : ENNReal.ofReal (ρ ^ (finrank ℝ E : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hρn_pos).ne'
    rw [ENNReal.mul_inv (.inl hρn_ne0) (.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos hρn_pos, ← Real.rpow_neg hρ.le]
    calc (ENNReal.ofReal (ρ ^ (-(finrank ℝ E : ℝ))) * (μ (ball (0 : E) 1))⁻¹) *
          ∫⁻ v in ball z ρ, ‖g₂ v‖ₑ ∂μ
      _ ≤ (ENNReal.ofReal (ρ ^ (-(finrank ℝ E : ℝ))) * (μ (ball (0 : E) 1))⁻¹) *
            (μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
              ENNReal.ofReal ((4 * ρ) ^ ((finrank ℝ E : ℝ) - δ)) *
                eMorreySeminorm μ p lam f) :=
          mul_le_mul_right (hint.trans (setLIntegral_closedBall_le_morrey μ hp f x₀ h4ρ)) _
      _ = (μ (ball (0 : E) 1))⁻¹ * μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
            ENNReal.ofReal (4 ^ ((finrank ℝ E : ℝ) - δ)) *
              ENNReal.ofReal (ρ ^ (-δ)) * eMorreySeminorm μ p lam f := by
          have hre : ENNReal.ofReal (ρ ^ (-(finrank ℝ E : ℝ))) *
              ENNReal.ofReal ((4 * ρ) ^ ((finrank ℝ E : ℝ) - δ)) =
                ENNReal.ofReal (4 ^ ((finrank ℝ E : ℝ) - δ)) * ENNReal.ofReal (ρ ^ (-δ)) := by
            rw [Real.mul_rpow (by positivity) hρ.le, ENNReal.ofReal_mul (by positivity),
              mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hρ]
            congr 3; ring
          calc (ENNReal.ofReal (ρ ^ (-(finrank ℝ E : ℝ))) * (μ (ball (0 : E) 1))⁻¹) *
                (μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                  ENNReal.ofReal ((4 * ρ) ^ ((finrank ℝ E : ℝ) - δ)) *
                    eMorreySeminorm μ p lam f)
            _ = (μ (ball (0 : E) 1))⁻¹ * μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                  (ENNReal.ofReal (ρ ^ (-(finrank ℝ E : ℝ))) *
                    ENNReal.ofReal ((4 * ρ) ^ ((finrank ℝ E : ℝ) - δ))) *
                      eMorreySeminorm μ p lam f := by ring
            _ = _ := by rw [hre, ← mul_assoc]
      _ ≤ _ := by
          refine mul_le_mul_left ?_ _
          rw [ENNReal.ofReal_mul (by positivity)]
          calc (μ (ball (0 : E) 1))⁻¹ * μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                ENNReal.ofReal (4 ^ ((finrank ℝ E : ℝ) - δ)) * ENNReal.ofReal (ρ ^ (-δ))
            _ ≤ (μ (ball (0 : E) 1))⁻¹ * μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                  ENNReal.ofReal (4 ^ ((finrank ℝ E : ℝ) - δ)) *
                    (ENNReal.ofReal ((1 / 2) ^ (-δ)) * ENNReal.ofReal (r ^ (-δ))) :=
                mul_le_mul_right hρ_decay _
            _ = _ := by ring

/-- Near-field `L^p` estimate for the uncentered maximal function of
`1_{closedBall x₀ (2 r)} ‖f‖ₑ`. -/
private lemma setLIntegral_rpow_uncenteredMaximalFunction_indicator_le (μ : Measure E)
    [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p) {f : E → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-lam)) ^ (1 / p) *
      (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ
        ((closedBall x₀ (2 * r)).indicator fun z ↦ ‖f z‖ₑ) y ^ p ∂μ) ^ (1 / p) ≤
      ((2 : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) * p) *
        (ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ finrank ℝ E) *
        ENNReal.ofReal (2 ^ lam)) ^ (1 / p) * eMorreySeminorm μ p lam f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let g₁ : E → ℝ≥0∞ := (closedBall x₀ (2 * r)).indicator fun z ↦ ‖f z‖ₑ
  have hg₁_meas : AEMeasurable (fun z ↦ ‖g₁ z‖ₑ) μ := by
    simpa [g₁] using hf.indicator measurableSet_closedBall
  have h1 : ∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₁ y ^ p ∂μ ≤
      (2 : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) * p) *
        ((ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ finrank ℝ E) *
          ∫⁻ y in closedBall x₀ (2 * r), ‖f y‖ₑ ^ p ∂μ) := by
    calc ∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₁ y ^ p ∂μ
      _ ≤ ∫⁻ y, (2 ^ finrank ℝ E * TauCeti.maximalFunction μ g₁ y) ^ p ∂μ :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦
            ENNReal.rpow_le_rpow
              (TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ g₁ y) hp0.le)
      _ = (2 : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) * p) * ∫⁻ y, TauCeti.maximalFunction μ g₁ y ^ p ∂μ := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast (2 : ℝ≥0∞),
            ← ENNReal.rpow_mul]
          exact lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
      _ ≤ _ := by
          refine mul_le_mul_right
            ((TauCeti.lintegral_rpow_maximalFunction_le μ hg₁_meas hp).trans_eq ?_) _
          have hint_eq : ∫⁻ y, ‖g₁ y‖ₑ ^ p ∂μ = ∫⁻ y in closedBall x₀ (2 * r), ‖f y‖ₑ ^ p ∂μ := by
            rw [← lintegral_indicator measurableSet_closedBall]
            exact lintegral_congr fun y ↦ by
              by_cases hy : y ∈ closedBall x₀ (2 * r) <;>
                simp [g₁, hy, ENNReal.zero_rpow_of_pos hp0]
          rw [TauCeti.maximalFunctionConst_def, hint_eq, mul_assoc]
  have h2 : ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x₀ (2 * r), ‖f y‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ lam) * eMorreySeminormPow μ p lam f := by
    have hrc : ENNReal.ofReal (r ^ (-lam)) =
        ENNReal.ofReal (2 ^ lam) * ENNReal.ofReal ((2 * r) ^ (-lam)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two lam), Real.mul_rpow zero_le_two hr.le,
        ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hrc, mul_assoc]
    exact mul_le_mul_right (le_eMorreySeminormPow x₀ (by positivity)) _
  have h3 : ENNReal.ofReal (r ^ (-lam)) *
      ∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₁ y ^ p ∂μ ≤
        ((2 : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) * p) *
          (ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ finrank ℝ E) *
            ENNReal.ofReal (2 ^ lam)) * eMorreySeminormPow μ p lam f :=
    calc ENNReal.ofReal (r ^ (-lam)) *
          ∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₁ y ^ p ∂μ
      _ ≤ ENNReal.ofReal (r ^ (-lam)) * ((2 : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) * p) *
            ((ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ finrank ℝ E) *
              ∫⁻ y in closedBall x₀ (2 * r), ‖f y‖ₑ ^ p ∂μ)) := mul_le_mul_right h1 _
      _ = (2 : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) * p) *
            (ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ finrank ℝ E) *
              (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x₀ (2 * r), ‖f y‖ₑ ^ p ∂μ) := by
          ring
      _ ≤ _ := by rw [mul_assoc (_ * _)]; exact mul_le_mul_right h2 _
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact (ENNReal.rpow_le_rpow h3 (by positivity)).trans_eq
    (by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← eMorreySeminorm_def])

/-- **Chiarenza–Frasca maximal theorem (uncentered)**: on a nontrivial finite-dimensional real
normed space `E` with additive Haar measure `μ`, for `1 < p` and `lam < finrank ℝ E`, the
uncentered Hardy–Littlewood maximal operator is bounded on `ℳ^{p, λ}(μ)`. -/
theorem exists_eMorreySeminorm_uncenteredMaximalFunction_le [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p) (hlam : lam < finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreySeminorm μ p lam (TauCeti.uncenteredMaximalFunction μ f) ≤
        C * eMorreySeminorm μ p lam f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  set n : ℝ := (finrank ℝ E : ℝ)
  set δ : ℝ := (n - lam) / p
  let C_loc : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (n * p) *
    (ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * 4 ^ finrank ℝ E) *
    ENNReal.ofReal (2 ^ lam)) ^ (1 / p)
  let C_far0 : ℝ≥0∞ := (μ (ball (0 : E) 1))⁻¹ * μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
    ENNReal.ofReal (4 ^ (n - δ) * (1 / 2) ^ (-δ))
  let C_far : ℝ≥0∞ := C_far0 * μ (closedBall (0 : E) 1) ^ (1 / p)
  have hC_top : C_loc + C_far ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_, ?_⟩
    · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ENNReal.ofReal_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_)
        ENNReal.ofReal_ne_top) ?_
      · exact ENNReal.inv_ne_top.mpr (measure_ball_pos μ 0 one_pos).ne'
      · exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp1 hp0.le))
          measure_closedBall_lt_top.ne
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  have hC1_top : C_loc + C_far + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hC_top, ENNReal.one_ne_top⟩
  refine ⟨(C_loc + C_far + 1).toNNReal,
    ENNReal.toNNReal_pos (zero_lt_one.trans_le le_add_self).ne' hC1_top, fun {f} hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC1_top]
  refine (?_ : eMorreySeminorm μ p lam _ ≤ (C_loc + C_far) * _).trans
    (mul_le_mul_left le_self_add _)
  rw [← ENNReal.rpow_le_rpow_iff hp0, eMorreySeminorm_rpow_eq hp0]
  refine eMorreySeminormPow_le_iff.mpr fun x₀ r hr ↦ ?_
  let g₁ : E → ℝ≥0∞ := (closedBall x₀ (2 * r)).indicator fun z ↦ ‖f z‖ₑ
  let g₂ : E → ℝ≥0∞ := (closedBall x₀ (2 * r))ᶜ.indicator fun z ↦ ‖f z‖ₑ
  have hg₁_meas : AEMeasurable (fun z ↦ ‖g₁ z‖ₑ) μ := by
    simpa [g₁] using hf.indicator measurableSet_closedBall
  have hsplit_pt (y : E) : TauCeti.uncenteredMaximalFunction μ f y ≤
      TauCeti.uncenteredMaximalFunction μ g₁ y + TauCeti.uncenteredMaximalFunction μ g₂ y := by
    have hsum : (fun z ↦ ‖f z‖ₑ) = g₁ + g₂ := funext fun z ↦ by
      by_cases hz : z ∈ closedBall x₀ (2 * r) <;> simp [g₁, g₂, hz]
    have h0 := uncenteredFractionalMaximalFunction_add_le (μ := μ) (α := 0) hg₁_meas (f₂ := g₂) y
    have hen : TauCeti.uncenteredMaximalFunction μ (fun z ↦ ‖f z‖ₑ) y =
        TauCeti.uncenteredMaximalFunction μ f y := by
      have h1 := congrFun (uncenteredFractionalMaximalFunction_enorm μ 0 f) y
      rwa [uncenteredFractionalMaximalFunction_zero_order,
        uncenteredFractionalMaximalFunction_zero_order] at h1
    simpa only [uncenteredFractionalMaximalFunction_zero_order, ← hsum, hen] using h0
  have hM_meas (u : E → ℝ≥0∞) : AEMeasurable (TauCeti.uncenteredMaximalFunction μ u) μ :=
    (TauCeti.measurable_uncenteredMaximalFunction μ u).aemeasurable
  have hmink :
      (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ f y ^ p ∂μ) ^ (1 / p) ≤
        (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₁ y ^ p ∂μ) ^ (1 / p) +
          (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₂ y ^ p ∂μ) ^ (1 / p) :=
    (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦
      ENNReal.rpow_le_rpow (hsplit_pt y) hp0.le) (by positivity)).trans
      (ENNReal.lintegral_Lp_add_le (hM_meas g₁).restrict (hM_meas g₂).restrict hp1)
  have hloc_bound : ENNReal.ofReal (r ^ (-lam)) ^ (1 / p) *
      (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₁ y ^ p ∂μ) ^ (1 / p) ≤
        C_loc * eMorreySeminorm μ p lam f :=
    setLIntegral_rpow_uncenteredMaximalFunction_indicator_le μ hp hf x₀ hr
  have hfar_bound : ENNReal.ofReal (r ^ (-lam)) ^ (1 / p) *
      (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₂ y ^ p ∂μ) ^ (1 / p) ≤
        C_far * eMorreySeminorm μ p lam f := by
    let B : ℝ≥0∞ := C_far0 * ENNReal.ofReal (r ^ (-δ)) * eMorreySeminorm μ p lam f
    have hpt : ∀ y ∈ closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₂ y ^ p ≤ B ^ p :=
      fun y hy ↦ ENNReal.rpow_le_rpow
        (uncenteredMaximalFunction_compl_closedBall_le μ hp1 hlam f x₀ hr hy) hp0.le
    have hint :
        (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₂ y ^ p ∂μ) ^ (1 / p) ≤
          B * μ (closedBall x₀ r) ^ (1 / p) := by
      refine (ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_closedBall hpt).trans_eq
        (setLIntegral_const _ _)) (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    calc ENNReal.ofReal (r ^ (-lam)) ^ (1 / p) *
          (∫⁻ y in closedBall x₀ r, TauCeti.uncenteredMaximalFunction μ g₂ y ^ p ∂μ) ^ (1 / p)
      _ ≤ ENNReal.ofReal (r ^ (-lam)) ^ (1 / p) * (B * μ (closedBall x₀ r) ^ (1 / p)) :=
          mul_le_mul_right hint _
      _ = C_far * eMorreySeminorm μ p lam f := by
          rw [μ.addHaar_closedBall' x₀ hr.le, ← Real.rpow_natCast r,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
            ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
          have hrc : ENNReal.ofReal (r ^ (-lam * (1 / p))) *
              ENNReal.ofReal (r ^ (-δ)) * ENNReal.ofReal (r ^ (n * (1 / p))) = 1 := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← Real.rpow_add hr, ← Real.rpow_add hr]
            have hexp : -lam * (1 / p) + -δ + n * (1 / p) = 0 := by
              dsimp only [δ]; field_simp; ring
            rw [hexp, Real.rpow_zero, ENNReal.ofReal_one]
          dsimp only [B, C_far]
          calc ENNReal.ofReal (r ^ (-lam * (1 / p))) *
                (C_far0 * ENNReal.ofReal (r ^ (-δ)) * eMorreySeminorm μ p lam f *
                  (ENNReal.ofReal (r ^ (n * (1 / p))) * μ (closedBall (0 : E) 1) ^ (1 / p)))
            _ = (ENNReal.ofReal (r ^ (-lam * (1 / p))) * ENNReal.ofReal (r ^ (-δ)) *
                  ENNReal.ofReal (r ^ (n * (1 / p)))) *
                    (C_far0 * μ (closedBall (0 : E) 1) ^ (1 / p) * eMorreySeminorm μ p lam f) := by
                ring
            _ = _ := by rw [hrc, one_mul]
  rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp0), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine (mul_le_mul_right hmink _).trans ?_
  rw [mul_add, add_mul]
  exact add_le_add hloc_bound hfar_bound

/-- **Chiarenza–Frasca maximal theorem (centered)**: on a nontrivial finite-dimensional real normed
space `E` with additive Haar measure `μ`, for `1 < p` and `lam < finrank ℝ E`, there exists `0 < C`
such that `‖M_μ f‖_{ℳ^{p, λ}} ≤ ‖M_μ^u f‖_{ℳ^{p, λ}} ≤ C * ‖f‖_{ℳ^{p, λ}}`. -/
theorem exists_eMorreySeminorm_maximalFunction_le [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p) (hlam : lam < finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreySeminorm μ p lam (TauCeti.maximalFunction μ f) ≤
        eMorreySeminorm μ p lam (TauCeti.uncenteredMaximalFunction μ f) ∧
      eMorreySeminorm μ p lam (TauCeti.uncenteredMaximalFunction μ f) ≤
        C * eMorreySeminorm μ p lam f := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eMorreySeminorm_uncenteredMaximalFunction_le (F := F) μ hp hlam
  refine ⟨C, hC_pos, fun {f} hf ↦ ⟨eMorreySeminorm_mono_ae (zero_lt_one.trans hp)
    (.of_forall fun x ↦ by
      simpa using TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x), hC hf⟩⟩

/-- If `f ∈ ℳ^{p, λ}(E, G; μ)` (`1 < p`, `lam < finrank ℝ E`), then the real-valued uncentered
maximal function `x ↦ (M_μ^u f x).toReal` belongs to `ℳ^{p, λ}(E, ℝ; μ)`. -/
theorem MemMorrey.uncenteredMaximalFunction [Nontrivial E] {G : Type*} [NormedAddCommGroup G]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < finrank ℝ E) {f : E → G} (hf : MemMorrey μ p lam f) :
    MemMorrey μ p lam (fun x ↦ (TauCeti.uncenteredMaximalFunction μ f x).toReal) := by
  obtain ⟨C, -, hC⟩ := exists_eMorreySeminorm_uncenteredMaximalFunction_le (F := G) μ hp hlam
  refine ⟨(TauCeti.measurable_uncenteredMaximalFunction μ f).ennreal_toReal.aestronglyMeasurable,
    (eMorreySeminorm_mono_ae (zero_lt_one.trans hp) (.of_forall fun x ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)).trans_lt
      ((hC hf.1.eNorm).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩

/-- If `f ∈ ℳ^{p, λ}(E, G; μ)` (`1 < p`, `lam < finrank ℝ E`), then the real-valued centered
maximal function `x ↦ (M_μ f x).toReal` belongs to `ℳ^{p, λ}(E, ℝ; μ)`. -/
theorem MemMorrey.maximalFunction [Nontrivial E] {G : Type*} [NormedAddCommGroup G]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < finrank ℝ E) {f : E → G} (hf : MemMorrey μ p lam f) :
    MemMorrey μ p lam (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) := by
  obtain ⟨C, -, hC⟩ := exists_eMorreySeminorm_maximalFunction_le (F := G) μ hp hlam
  have hCf := hC hf.1.eNorm
  refine ⟨(TauCeti.measurable_maximalFunction μ f).ennreal_toReal.aestronglyMeasurable,
    (eMorreySeminorm_mono_ae (zero_lt_one.trans hp) (.of_forall fun x ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)).trans_lt
      ((hCf.1.trans hCf.2).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩

end ChiarenzaFrasca

end MeasureTheory
