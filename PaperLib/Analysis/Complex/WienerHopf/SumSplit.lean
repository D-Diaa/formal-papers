module

public import TauCeti.Analysis.Complex.Laurent.Basic
public import TauCeti.Analysis.Complex.Laurent.Series
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Topology.MetricSpace.EBall

/-!
# Additive Wiener–Hopf Splitting and Pole Removal on Concentric Annuli

This module develops additive Wiener–Hopf decompositions, simple-pole removal via divided
differences, and closed-form scalar discrete Wiener–Hopf solutions on open concentric annuli
`Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` (`0 ≤ r₁ < r₂`) under standard Lean axioms:

1. **Additive Wiener–Hopf decomposition**:
   - `PaperLib.WienerHopf.addPlus` and `PaperLib.WienerHopf.addMinus`: inner-disk (`+`) and
     exterior (`-`) Laurent projections extracted along a circle `C(0, ρ)`.
   - `PaperLib.WienerHopf.analyticOnNhd_addPlus`, `PaperLib.WienerHopf.differentiableOn_addPlus`,
     `PaperLib.WienerHopf.analyticOnNhd_addMinus`, `PaperLib.WienerHopf.differentiableOn_addMinus`,
     `PaperLib.WienerHopf.tendsto_addMinus_cocompact`, and
     `PaperLib.WienerHopf.addPlus_add_addMinus`.
   - `PaperLib.WienerHopf.eq_addPlus_and_eq_addMinus_of_add_eq`: Liouville uniqueness of additive
     Wiener–Hopf decompositions normalized by vanishing at infinity.
2. **Pole-removal additive splitting for exterior simple poles**:
   - `PaperLib.WienerHopf.poleForcing`, `PaperLib.WienerHopf.polePlus`, and
     `PaperLib.WienerHopf.poleMinus`: exact splitting of `poleForcing c₀ z₀ z / Km z` into an
     inner-disk pole term `polePlus c₀ z₀ Km` and an exterior removable-singularity
     divided-difference term `poleMinus c₀ z₀ Km`.
   - `PaperLib.WienerHopf.polePlus_add_poleMinus`, `PaperLib.WienerHopf.differentiableOn_polePlus`,
     `PaperLib.WienerHopf.differentiableOn_poleMinus`,
     `PaperLib.WienerHopf.tendsto_poleMinus_cocompact`, and
     `PaperLib.WienerHopf.hasSum_poleForcing_div`.
3. **Scalar discrete Wiener–Hopf solution**:
   - `PaperLib.WienerHopf.whSolvePlus` and `PaperLib.WienerHopf.whSolveMinus`: explicit closed-form
     formulas for the inner-disk unknown `Ap` and exterior unknown `Fm` solving
     `Kp z * Km z * Ap z = Fp z + Fm z + D z` on `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁`.

## Main declarations

* `PaperLib.WienerHopf.addPlus`, `PaperLib.WienerHopf.addMinus`,
  `PaperLib.WienerHopf.addPlus_def`, `PaperLib.WienerHopf.addMinus_def`,
  `PaperLib.WienerHopf.addPlus_zero`, `PaperLib.WienerHopf.addPlus_eq_tsum`,
  `PaperLib.WienerHopf.addMinus_eq_tsum`
* `PaperLib.WienerHopf.analyticOnNhd_addPlus`, `PaperLib.WienerHopf.differentiableOn_addPlus`,
  `PaperLib.WienerHopf.analyticOnNhd_addMinus`, `PaperLib.WienerHopf.differentiableOn_addMinus`,
  `PaperLib.WienerHopf.tendsto_addMinus_cocompact`, `PaperLib.WienerHopf.addPlus_add_addMinus`,
  `PaperLib.WienerHopf.eq_addPlus_and_eq_addMinus_of_add_eq`
* `PaperLib.WienerHopf.poleForcing`, `PaperLib.WienerHopf.poleForcing_def`,
  `PaperLib.WienerHopf.poleForcing_zero`, `PaperLib.WienerHopf.polePlus`,
  `PaperLib.WienerHopf.polePlus_def`, `PaperLib.WienerHopf.polePlus_zero`,
  `PaperLib.WienerHopf.poleMinus`, `PaperLib.WienerHopf.poleMinus_def`,
  `PaperLib.WienerHopf.poleMinus_self`
* `PaperLib.WienerHopf.polePlus_add_poleMinus`, `PaperLib.WienerHopf.differentiableOn_polePlus`,
  `PaperLib.WienerHopf.differentiableOn_poleMinus`,
  `PaperLib.WienerHopf.tendsto_poleMinus_cocompact`,
  `PaperLib.WienerHopf.hasSum_poleForcing_div`
* `PaperLib.WienerHopf.whSolvePlus`, `PaperLib.WienerHopf.whSolveMinus`

## References

* G. Baxter, *A norm inequality for a "finite-section" Wiener-Hopf equation*, Illinois J. Math.
  **7** (1963), no. 1, DOI `10.1215/ijm/1255637484`.
* H. Bart, I. Gohberg, and M. A. Kaashoek, *Wiener-Hopf factorization, inverse Fourier transforms
  and exponentially dichotomous operators*, J. Funct. Anal. **68** (1986), no. 1, 1–42,
  DOI `10.1016/0022-1236(86)90055-8`.
* B. Sz.-Nagy, C. Foias, H. Bercovici, and L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, 2nd ed., Springer, 2010, DOI `10.1007/978-1-4419-6094-8`, ISBN `9781441960931`.
-/

public section

open Complex Set Metric Filter
open scoped Real ENNReal Topology

namespace PaperLib.WienerHopf

/-! ### 1. Additive Wiener–Hopf decomposition on open concentric annuli -/

/-- The inner-disk (`+`) additive Wiener–Hopf component of `D` extracted along `C(0, ρ)`. -/
@[expose] noncomputable def addPlus (D : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff D 0 ρ) 0 z

/-- Defining formula for `addPlus`. -/
theorem addPlus_def (D : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    addPlus D ρ z = TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff D 0 ρ) 0 z := rfl

/-- The exterior (`-`) additive Wiener–Hopf component of `D` extracted along `C(0, ρ)`. -/
@[expose] noncomputable def addMinus (D : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff D 0 ρ) 0 z

/-- Defining formula for `addMinus`. -/
theorem addMinus_def (D : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    addMinus D ρ z = TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff D 0 ρ) 0 z := rfl

/-- At the origin, `addPlus D ρ 0` evaluates to the zeroth circle Laurent coefficient. -/
@[simp]
theorem addPlus_zero (D : ℂ → ℂ) (ρ : ℝ) :
    addPlus D ρ 0 = TauCeti.circleLaurentCoeff D 0 ρ 0 := by
  rw [addPlus_def, TauCeti.laurentPosPart_at_center]

/-- Series representation of `addPlus D ρ z`. -/
theorem addPlus_eq_tsum (D : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    addPlus D ρ z = ∑' n : ℕ, z ^ n * TauCeti.circleLaurentCoeff D 0 ρ n := by
  rw [addPlus_def, TauCeti.laurentPosPart_def]
  simp_rw [sub_zero, smul_eq_mul]

/-- Series representation of `addMinus D ρ z`. -/
theorem addMinus_eq_tsum (D : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    addMinus D ρ z =
      ∑' n : ℕ, z ^ (-((n : ℤ) + 1)) * TauCeti.circleLaurentCoeff D 0 ρ (-((n : ℤ) + 1)) := by
  rw [addMinus_def, TauCeti.laurentNegPart_def]
  simp_rw [sub_zero, smul_eq_mul]

private lemma hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall
    {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂) {D : ℂ → ℂ}
    (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    TauCeti.HasLaurentSeriesOnAnnulus D (TauCeti.circleLaurentCoeff D 0 ρ)
      0 r₁ (ENNReal.ofReal r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans_lt (hρ.1.trans hρ.2)
  have hsub : Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ ⊆
      Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by
    rw [Metric.eball_ofReal]
  exact DifferentiableOn.hasLaurentSeriesOnAnnulus (hD.mono hsub) hr₁ hρ.1
    ((ENNReal.ofReal_lt_ofReal_iff hr₂).2 hρ.2)

/-- `addPlus D ρ` is complex-analytic on the entire inner disk `Metric.ball 0 r₂`. -/
theorem analyticOnNhd_addPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    AnalyticOnNhd ℂ (addPlus D ρ) (Metric.ball 0 r₂) := by
  have hser := hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ hρ hD
  intro w hw
  refine hser.analyticOnNhd_laurentPosPart w ?_
  rwa [Metric.eball_ofReal]

/-- `addPlus D ρ` is complex-differentiable on `Metric.ball 0 r₂`. -/
theorem differentiableOn_addPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    DifferentiableOn ℂ (addPlus D ρ) (Metric.ball 0 r₂) :=
  (analyticOnNhd_addPlus hr₁ hρ hD).differentiableOn

/-- `addMinus D ρ` is complex-analytic on the exterior `(Metric.closedBall 0 r₁)ᶜ`. -/
theorem analyticOnNhd_addMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    AnalyticOnNhd ℂ (addMinus D ρ) (Metric.closedBall 0 r₁)ᶜ :=
  (hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ hρ hD).analyticOnNhd_laurentNegPart

/-- `addMinus D ρ` is complex-differentiable on `(Metric.closedBall 0 r₁)ᶜ`. -/
theorem differentiableOn_addMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    DifferentiableOn ℂ (addMinus D ρ) (Metric.closedBall 0 r₁)ᶜ :=
  (analyticOnNhd_addMinus hr₁ hρ hD).differentiableOn

private lemma exists_norm_circleLaurentCoeff_neg_le (D : ℂ → ℂ) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ‖TauCeti.circleLaurentCoeff D 0 ρ (-((n : ℤ) + 1))‖ ≤ C * |ρ| ^ n := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · refine ⟨0, le_rfl, fun n ↦ ?_⟩
    simp [TauCeti.circleLaurentCoeff_def, circleIntegral.integral_radius_zero]
  · have h0 : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) |ρ| := by simp [eq_comm, hρ]
    by_cases hci : CircleIntegrable D 0 ρ
    · let M : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (circleMap 0 ρ) θ • D (circleMap 0 ρ θ)‖
      have hM : 0 ≤ M := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
      refine ⟨‖(2 * Real.pi * I : ℂ)⁻¹‖ * M, mul_nonneg (norm_nonneg _) hM, fun n ↦ ?_⟩
      have hexp : -(-((n : ℤ) + 1)) - 1 = (n : ℤ) := by omega
      rw [TauCeti.circleLaurentCoeff_def, hexp, norm_smul, circleIntegral]
      have hint_le :
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ (n : ℤ) • D (circleMap 0 ρ θ))‖ ≤
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖deriv (circleMap 0 ρ) θ •
                ((circleMap 0 ρ θ - 0) ^ (n : ℤ) • D (circleMap 0 ρ θ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      have hcongr :
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖deriv (circleMap 0 ρ) θ •
              ((circleMap 0 ρ θ - 0) ^ (n : ℤ) • D (circleMap 0 ρ θ))‖) =
            M * |ρ| ^ n := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [sub_zero, zpow_natCast, smul_eq_mul, norm_mul, norm_pow, norm_circleMap_zero]
        ring
      calc
        ‖(2 * Real.pi * I : ℂ)⁻¹‖ *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ (n : ℤ) • D (circleMap 0 ρ θ))‖
            ≤ ‖(2 * Real.pi * I : ℂ)⁻¹‖ * (M * |ρ| ^ n) :=
              mul_le_mul_of_nonneg_left (hint_le.trans_eq hcongr) (norm_nonneg _)
        _ = ‖(2 * Real.pi * I : ℂ)⁻¹‖ * M * |ρ| ^ n := by ring
    · refine ⟨0, le_rfl, fun n ↦ ?_⟩
      have hn_not : ¬ CircleIntegrable (fun z ↦ (z - 0) ^ (n : ℤ) • D z) 0 ρ := by
        intro hn
        apply hci
        have hn' := hn.sub_zpow_smul (-n : ℤ) h0
        rw [circleIntegrable_iff ρ]
        refine hn'.out.congr_ae (Eventually.of_forall fun θ ↦ ?_)
        have hcm : circleMap 0 ρ θ - 0 ≠ 0 := sub_ne_zero.mpr (circleMap_ne_center hρ)
        simp only [smul_smul, ← zpow_add₀ hcm, neg_add_cancel, zpow_zero, one_smul]
      rw [circleIntegrable_iff ρ] at hn_not
      have hint0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 ρ) θ •
            ((circleMap 0 ρ θ - 0) ^ (n : ℤ) • D (circleMap 0 ρ θ))) = 0 :=
        intervalIntegral.integral_undef hn_not
      have hexp : -(-((n : ℤ) + 1)) - 1 = (n : ℤ) := by omega
      rw [TauCeti.circleLaurentCoeff_def, hexp, circleIntegral, hint0, smul_zero, norm_zero,
        zero_mul]

/-- The exterior (`-`) additive Wiener–Hopf component vanishes at infinity (`Filter.cocompact ℂ`).
-/
theorem tendsto_addMinus_cocompact (D : ℂ → ℂ) (ρ : ℝ) :
    Filter.Tendsto (addMinus D ρ) (Filter.cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_circleLaurentCoeff_neg_le D ρ
  let R₀ : ℝ := 2 * (|ρ| + 1)
  have hR₀_pos : 0 < R₀ := by positivity
  have hnorm_lim : Filter.Tendsto (fun z : ℂ ↦ (2 * C) * ‖z‖⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
    have hinv : Filter.Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (Filter.cocompact ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    simpa only [mul_zero] using hinv.const_mul (2 * C)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [(isCompact_closedBall (0 : ℂ) R₀).compl_mem_cocompact] with z hz
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  have hz_pos : 0 < ‖z‖ := hR₀_pos.trans hz
  have hratio : |ρ| / ‖z‖ ≤ (1 / 2 : ℝ) := by
    have h1 : |ρ| ≤ R₀ / 2 := by dsimp [R₀]; linarith
    rw [div_le_iff₀ hz_pos]
    linarith [h1]
  have hterm : ∀ n : ℕ,
      ‖z ^ (-((n : ℤ) + 1)) * TauCeti.circleLaurentCoeff D 0 ρ (-((n : ℤ) + 1))‖ ≤
        (‖z‖⁻¹ * C) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hexp : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [norm_mul, hexp, zpow_neg, zpow_natCast, norm_inv, norm_pow, pow_succ']
    calc
      (‖z‖ * ‖z‖ ^ n)⁻¹ * ‖TauCeti.circleLaurentCoeff D 0 ρ (-((n + 1 : ℕ) : ℤ))‖
          ≤ (‖z‖ * ‖z‖ ^ n)⁻¹ * (C * |ρ| ^ n) :=
            mul_le_mul_of_nonneg_left (by simpa [hexp] using hbound n) (by positivity)
      _ = (‖z‖⁻¹ * C) * (|ρ| / ‖z‖) ^ n := by
            rw [div_pow, mul_inv]
            ring
      _ ≤ (‖z‖⁻¹ * C) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (abs_nonneg ρ) hz_pos.le) hratio n)
              (mul_nonneg (inv_nonneg.mpr hz_pos.le) hC)
  have hsum : Summable (fun n : ℕ ↦ (‖z‖⁻¹ * C) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖z ^ (-((n : ℤ) + 1)) * TauCeti.circleLaurentCoeff D 0 ρ (-((n : ℤ) + 1))‖) :=
    hsum.of_norm_bounded fun n ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hterm n
  rw [addMinus_eq_tsum]
  calc
    ‖∑' n : ℕ, z ^ (-((n : ℤ) + 1)) * TauCeti.circleLaurentCoeff D 0 ρ (-((n : ℤ) + 1))‖
        ≤ ∑' n : ℕ,
            ‖z ^ (-((n : ℤ) + 1)) * TauCeti.circleLaurentCoeff D 0 ρ (-((n : ℤ) + 1))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (‖z‖⁻¹ * C) * (1 / 2 : ℝ) ^ n :=
          hsum_norm.tsum_le_tsum hterm hsum
    _ = (2 * C) * ‖z‖⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring

/-- Additive Wiener–Hopf decomposition `addPlus D ρ z + addMinus D ρ z = D z` on the open
concentric annulus `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁`. -/
theorem addPlus_add_addMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) :
    addPlus D ρ z + addMinus D ρ z = D z := by
  have hser := hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ hρ hD
  have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ := by
    rwa [Metric.eball_ofReal]
  rw [addPlus_def, addMinus_def]
  exact (hser.eq_laurentPosPart_add_laurentNegPart hz').symm

/-- Liouville uniqueness of additive Wiener–Hopf decompositions on an open concentric annulus:
if `P + M = D` on `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` with `P` holomorphic on
`Metric.ball 0 r₂`, `M` holomorphic on `(Metric.closedBall 0 r₁)ᶜ`, and `M z → 0` along
`Filter.cocompact ℂ`, then `P = addPlus D ρ` on `Metric.ball 0 r₂` and `M = addMinus D ρ` on
`(Metric.closedBall 0 r₁)ᶜ`. -/
theorem eq_addPlus_and_eq_addMinus_of_add_eq {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (hρ : ρ ∈ Set.Ioo r₁ r₂) {P M D : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (Metric.ball 0 r₂))
    (hM : DifferentiableOn ℂ M (Metric.closedBall 0 r₁)ᶜ)
    (hM_lim : Filter.Tendsto M (Filter.cocompact ℂ) (𝓝 0))
    (heq : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, P z + M z = D z) :
    (∀ z ∈ Metric.ball 0 r₂, P z = addPlus D ρ z) ∧
      (∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, M z = addMinus D ρ z) := by
  classical
  let A : Set ℂ := Metric.ball 0 r₂ \ Metric.closedBall 0 r₁
  have hPM_diff : DifferentiableOn ℂ (fun z ↦ P z + M z) A :=
    (hP.mono Set.sdiff_subset).add (hM.mono fun _ hz ↦ hz.2)
  have hD : DifferentiableOn ℂ D A :=
    hPM_diff.congr (fun z hz ↦ (heq z hz).symm)
  let Ψ : ℂ → ℂ := fun z ↦
    if ‖z‖ < r₂ then P z - addPlus D ρ z else addMinus D ρ z - M z
  have hΨ_ann : ∀ z ∈ A, P z - addPlus D ρ z = addMinus D ρ z - M z := by
    intro z hz
    have h1 : P z + M z = D z := heq z hz
    have h2 : addPlus D ρ z + addMinus D ρ z = D z := addPlus_add_addMinus hr₁ hρ hD hz
    linear_combination h1 - h2
  have hΨ_plus : EqOn Ψ (fun z ↦ P z - addPlus D ρ z) (Metric.ball 0 r₂) := by
    intro z hz
    dsimp only [Ψ]
    exact ite_eq_left (c := ‖z‖ < r₂) (mem_ball_zero_iff.mp hz)
  have hΨ_minus : EqOn Ψ (fun z ↦ addMinus D ρ z - M z) (Metric.closedBall 0 r₁)ᶜ := by
    intro z hz
    dsimp only [Ψ]
    by_cases hzn : ‖z‖ < r₂
    · exact (ite_eq_left (c := ‖z‖ < r₂) hzn).trans (hΨ_ann z ⟨mem_ball_zero_iff.mpr hzn, hz⟩)
    · exact ite_eq_right (c := ‖z‖ < r₂) hzn
  have hΨ_diff : Differentiable ℂ Ψ := by
    intro z
    by_cases hzb : z ∈ Metric.ball (0 : ℂ) r₂
    · exact (((hP.sub (differentiableOn_addPlus hr₁ hρ hD)) z hzb).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzb) hΨ_plus)
    · have hzm : z ∈ (Metric.closedBall (0 : ℂ) r₁)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        rw [mem_ball_zero_iff, not_lt] at hzb
        exact (hρ.1.trans hρ.2).trans_le hzb
      have hopen : IsOpen (Metric.closedBall (0 : ℂ) r₁)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      exact ((((differentiableOn_addMinus hr₁ hρ hD).sub hM) z hzm).differentiableAt
        (hopen.mem_nhds hzm)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hzm) hΨ_minus)
  have hΨ_lim : Filter.Tendsto Ψ (Filter.cocompact ℂ) (𝓝 0) := by
    have hsub : Filter.Tendsto (fun z ↦ addMinus D ρ z - M z) (Filter.cocompact ℂ) (𝓝 0) := by
      simpa only [sub_zero] using (tendsto_addMinus_cocompact D ρ).sub hM_lim
    refine hsub.congr' ?_
    filter_upwards [(isCompact_closedBall (0 : ℂ) r₁).compl_mem_cocompact] with z hz
    exact (hΨ_minus hz).symm
  have hΨ_zero : ∀ z : ℂ, Ψ z = 0 :=
    fun z ↦ hΨ_diff.apply_eq_of_tendsto_cocompact z hΨ_lim
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h := hΨ_zero z
    rw [hΨ_plus hz] at h
    exact sub_eq_zero.mp h
  · have h := hΨ_zero z
    rw [hΨ_minus hz] at h
    exact (sub_eq_zero.mp h).symm

/-! ### 2. Pole-removal additive splitting for exterior simple poles -/

/-- Simple-pole forcing function `c₀ / (z / z₀ - 1)` with pole at `z₀`. -/
@[expose] noncomputable def poleForcing (c₀ z₀ z : ℂ) : ℂ :=
  c₀ / (z / z₀ - 1)

/-- Defining formula for `poleForcing`. -/
theorem poleForcing_def (c₀ z₀ z : ℂ) :
    poleForcing c₀ z₀ z = c₀ / (z / z₀ - 1) := rfl

/-- At the origin, `poleForcing c₀ z₀ 0 = -c₀`. -/
@[simp]
theorem poleForcing_zero (c₀ z₀ : ℂ) :
    poleForcing c₀ z₀ 0 = -c₀ := by
  rw [poleForcing_def, zero_div, zero_sub, div_eq_mul_inv, inv_neg, inv_one, mul_neg_one]

/-- Inner-disk (`+`) pole-removal part `poleForcing c₀ z₀ z / Km z₀` for a pole `z₀` outside
`Metric.ball 0 r₂`. -/
@[expose] noncomputable def polePlus (c₀ z₀ : ℂ) (Km : ℂ → ℂ) (z : ℂ) : ℂ :=
  poleForcing c₀ z₀ z / Km z₀

/-- Defining formula for `polePlus`. -/
theorem polePlus_def (c₀ z₀ : ℂ) (Km : ℂ → ℂ) (z : ℂ) :
    polePlus c₀ z₀ Km z = poleForcing c₀ z₀ z / Km z₀ := rfl

/-- At the origin, `polePlus c₀ z₀ Km 0 = -c₀ / Km z₀`. -/
@[simp]
theorem polePlus_zero (c₀ z₀ : ℂ) (Km : ℂ → ℂ) :
    polePlus c₀ z₀ Km 0 = -c₀ / Km z₀ := by
  simp [polePlus]

/-- Exterior (`-`) pole-removal remainder `c₀ * z₀ * dslope (fun w ↦ (Km w)⁻¹) z₀ z`. -/
@[expose] noncomputable def poleMinus (c₀ z₀ : ℂ) (Km : ℂ → ℂ) (z : ℂ) : ℂ :=
  c₀ * z₀ * dslope (fun w ↦ (Km w)⁻¹) z₀ z

/-- Defining formula for `poleMinus`. -/
theorem poleMinus_def (c₀ z₀ : ℂ) (Km : ℂ → ℂ) (z : ℂ) :
    poleMinus c₀ z₀ Km z = c₀ * z₀ * dslope (fun w ↦ (Km w)⁻¹) z₀ z := rfl

/-- Value of `poleMinus c₀ z₀ Km` at the pole `z₀`. -/
@[simp]
theorem poleMinus_self (c₀ z₀ : ℂ) (Km : ℂ → ℂ) :
    poleMinus c₀ z₀ Km z₀ = c₀ * z₀ * deriv (fun w ↦ (Km w)⁻¹) z₀ := by
  rw [poleMinus_def, dslope_same]

/-- Algebraic pole-removal identity `polePlus c₀ z₀ Km z + poleMinus c₀ z₀ Km z =
poleForcing c₀ z₀ z / Km z` away from `z₀` whenever `z₀ ≠ 0`. -/
theorem polePlus_add_poleMinus (c₀ : ℂ) {z₀ z : ℂ} (Km : ℂ → ℂ)
    (hz₀ : z₀ ≠ 0) (hz : z ≠ z₀) :
    polePlus c₀ z₀ Km z + poleMinus c₀ z₀ Km z = poleForcing c₀ z₀ z / Km z := by
  rw [polePlus_def, poleMinus_def, poleForcing_def, dslope_of_ne _ hz, slope_def_field]
  have hsub : z / z₀ - 1 = (z - z₀) / z₀ := div_sub_one hz₀
  rw [hsub, div_div_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- `polePlus c₀ z₀ Km` is complex-differentiable on `Metric.ball 0 r₂` whenever `r₂ ≤ ‖z₀‖`. -/
theorem differentiableOn_polePlus (c₀ : ℂ) {r₂ : ℝ} {z₀ : ℂ} (Km : ℂ → ℂ)
    (hr₂ : r₂ ≤ ‖z₀‖) :
    DifferentiableOn ℂ (polePlus c₀ z₀ Km) (Metric.ball 0 r₂) := by
  rcases le_or_gt r₂ 0 with hr₂_le | hr₂_pos
  · intro z hz
    exfalso
    exact (mem_ball_zero_iff.mp hz).not_ge (hr₂_le.trans (norm_nonneg z))
  · have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hr₂_pos.trans_le hr₂)
    have hdenom : ∀ z ∈ Metric.ball (0 : ℂ) r₂, z / z₀ - 1 ≠ 0 := by
      intro z hz hdiv
      have hzz₀ : z = z₀ := (div_eq_one_iff_eq hz₀_ne).mp (sub_eq_zero.mp hdiv)
      rw [mem_ball_zero_iff, hzz₀] at hz
      exact hz.not_ge hr₂
    have hnum : DifferentiableOn ℂ (poleForcing c₀ z₀) (Metric.ball 0 r₂) :=
      (differentiableOn_const c₀).div
        ((differentiableOn_id.div_const z₀).sub_const 1) hdenom
    exact hnum.div_const (Km z₀)

/-- `poleMinus c₀ z₀ Km` is complex-differentiable on `(Metric.closedBall 0 r₁)ᶜ` whenever `Km` is
differentiable and zero-free on `(Metric.closedBall 0 r₁)ᶜ` and `z₀ ∈ (Metric.closedBall 0 r₁)ᶜ`.
-/
theorem differentiableOn_poleMinus (c₀ : ℂ) {r₁ : ℝ} {z₀ : ℂ} {Km : ℂ → ℂ}
    (hz₀ : z₀ ∈ (Metric.closedBall (0 : ℂ) r₁)ᶜ)
    (hKm : DifferentiableOn ℂ Km (Metric.closedBall 0 r₁)ᶜ)
    (hKm₀ : ∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km z ≠ 0) :
    DifferentiableOn ℂ (poleMinus c₀ z₀ Km) (Metric.closedBall 0 r₁)ᶜ := by
  have hKm_inv : DifferentiableOn ℂ (fun w ↦ (Km w)⁻¹) (Metric.closedBall 0 r₁)ᶜ :=
    hKm.inv hKm₀
  have hopen : IsOpen (Metric.closedBall (0 : ℂ) r₁)ᶜ :=
    (Metric.isClosed_closedBall (x := (0 : ℂ))).isOpen_compl
  have hdslope : DifferentiableOn ℂ (dslope (fun w ↦ (Km w)⁻¹) z₀)
      (Metric.closedBall 0 r₁)ᶜ :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds hz₀)).mpr hKm_inv
  exact hdslope.const_mul (c₀ * z₀)

/-- `poleMinus c₀ z₀ Km` vanishes at infinity (`Filter.cocompact ℂ`) whenever `Km` tends to a
nonzero limit `K₀` along `Filter.cocompact ℂ`. -/
theorem tendsto_poleMinus_cocompact (c₀ z₀ : ℂ) {Km : ℂ → ℂ} {K₀ : ℂ}
    (hKm_lim : Filter.Tendsto Km (Filter.cocompact ℂ) (𝓝 K₀)) (hK₀ : K₀ ≠ 0) :
    Filter.Tendsto (poleMinus c₀ z₀ Km) (Filter.cocompact ℂ) (𝓝 0) := by
  have hinv_z : Filter.Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded z₀)
  have hKm_inv : Filter.Tendsto (fun z : ℂ ↦ (Km z)⁻¹) (Filter.cocompact ℂ) (𝓝 K₀⁻¹) :=
    hKm_lim.inv₀ hK₀
  have hdiff :
      Filter.Tendsto (fun z : ℂ ↦ (Km z)⁻¹ - (Km z₀)⁻¹) (Filter.cocompact ℂ)
        (𝓝 (K₀⁻¹ - (Km z₀)⁻¹)) :=
    hKm_inv.sub_const _
  have hprod :
      Filter.Tendsto (fun z : ℂ ↦ c₀ * z₀ * ((z - z₀)⁻¹ * ((Km z)⁻¹ - (Km z₀)⁻¹)))
        (Filter.cocompact ℂ) (𝓝 0) := by
    have hmul := hinv_z.mul hdiff
    rw [zero_mul] at hmul
    simpa only [mul_zero] using hmul.const_mul (c₀ * z₀)
  refine hprod.congr' ?_
  filter_upwards [(isCompact_singleton (x := z₀)).compl_mem_cocompact] with z hz
  rw [poleMinus_def, dslope_of_ne _ (mem_compl_singleton_iff.mp hz), slope_def_field,
    div_eq_inv_mul]

/-- Geometric power series expansion of `poleForcing c₀ z₀ z` on `Metric.ball 0 r₂` when
`0 < r₂ ≤ ‖z₀‖`. -/
theorem hasSum_poleForcing_div (c₀ : ℂ) {r₂ : ℝ} {z₀ : ℂ} (hr₂ : 0 < r₂) (hz₀ : r₂ ≤ ‖z₀‖)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r₂) :
    HasSum (fun n : ℕ ↦ -c₀ * z₀ ^ (-(n : ℤ)) * z ^ n) (poleForcing c₀ z₀ z) := by
  have hz₀_pos : 0 < ‖z₀‖ := hr₂.trans_le hz₀
  have hnorm_lt : ‖z / z₀‖ < 1 := by
    rw [norm_div, div_lt_one hz₀_pos]
    exact (mem_ball_zero_iff.mp hz).trans_le hz₀
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).const_smul (-c₀)
  have hsum_eq : (-c₀) • (1 - z / z₀)⁻¹ = poleForcing c₀ z₀ z := by
    rw [poleForcing_def, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv,
      show 1 - z * z₀⁻¹ = -(z * z₀⁻¹ - 1) by ring, inv_neg]
    ring
  rw [hsum_eq] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [smul_eq_mul, div_pow, zpow_neg, zpow_natCast]
  ring

/-! ### 3. Combined scalar discrete Wiener–Hopf solution theorem -/

private lemma whSolve_aux {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {Kp Km Ap Fm D Fp : ℂ → ℂ} {c₀ z₀ K₀ : ℂ}
    (hKp : DifferentiableOn ℂ Kp (Metric.ball 0 r₂))
    (hKm : DifferentiableOn ℂ Km (Metric.closedBall 0 r₁)ᶜ)
    (hKm₀ : ∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km z ≠ 0)
    (hKm_lim : Filter.Tendsto Km (Filter.cocompact ℂ) (𝓝 K₀))
    (hK₀ : K₀ ≠ 0)
    (hAp : DifferentiableOn ℂ Ap (Metric.ball 0 r₂))
    (hFm : DifferentiableOn ℂ Fm (Metric.closedBall 0 r₁)ᶜ)
    (hFm_lim : Filter.Tendsto Fm (Filter.cocompact ℂ) (𝓝 0))
    (hz₀ : r₂ ≤ ‖z₀‖)
    (hFp : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, Fp z = poleForcing c₀ z₀ z)
    (heq : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁,
      Kp z * Km z * Ap z = Fp z + Fm z + D z) :
    (∀ z ∈ Metric.ball 0 r₂,
      Kp z * Ap z = polePlus c₀ z₀ Km z + addPlus (fun w ↦ D w / Km w) ρ z) ∧
    (∀ z ∈ (Metric.closedBall 0 r₁)ᶜ,
      Fm z = -Km z * (poleMinus c₀ z₀ Km z + addMinus (fun w ↦ D w / Km w) ρ z)) := by
  have hr : r₁ < r₂ := hρ.1.trans hρ.2
  have hr₂ : 0 < r₂ := hr₁.trans_lt hr
  have hz₀_pos : 0 < ‖z₀‖ := hr₂.trans_le hz₀
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  have hz₀_mem : z₀ ∈ (Metric.closedBall (0 : ℂ) r₁)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact hr.trans_le hz₀
  let P : ℂ → ℂ := fun z ↦ Kp z * Ap z - polePlus c₀ z₀ Km z
  let M : ℂ → ℂ := fun z ↦ -Fm z / Km z - poleMinus c₀ z₀ Km z
  have hP : DifferentiableOn ℂ P (Metric.ball 0 r₂) :=
    (hKp.mul hAp).sub (differentiableOn_polePlus c₀ Km hz₀)
  have hM : DifferentiableOn ℂ M (Metric.closedBall 0 r₁)ᶜ :=
    (hFm.neg.div hKm hKm₀).sub (differentiableOn_poleMinus c₀ hz₀_mem hKm hKm₀)
  have hM_lim : Filter.Tendsto M (Filter.cocompact ℂ) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun z ↦ -Fm z / Km z) (Filter.cocompact ℂ) (𝓝 0) := by
      have hdiv : Filter.Tendsto (fun z ↦ (-Fm z) / Km z) (Filter.cocompact ℂ) (𝓝 (-0 / K₀)) :=
        hFm_lim.neg.div hKm_lim hK₀
      simpa only [neg_zero, zero_div] using hdiv
    simpa only [sub_zero] using h1.sub (tendsto_poleMinus_cocompact c₀ z₀ hKm_lim hK₀)
  have hPM_eq : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, P z + M z = D z / Km z := by
    intro z hz
    have hzz₀ : z ≠ z₀ := by
      intro h
      rw [h] at hz
      exact (mem_ball_zero_iff.mp hz.1).not_ge hz₀
    have hKmz : Km z ≠ 0 := hKm₀ z hz.2
    have hpole := polePlus_add_poleMinus c₀ Km hz₀_ne hzz₀
    have hweq := heq z hz
    rw [hFp z hz] at hweq
    dsimp only [P, M]
    calc
      Kp z * Ap z - polePlus c₀ z₀ Km z + (-Fm z / Km z - poleMinus c₀ z₀ Km z)
          = Kp z * Ap z - Fm z / Km z - (polePlus c₀ z₀ Km z + poleMinus c₀ z₀ Km z) := by ring
      _ = Kp z * Ap z - Fm z / Km z - poleForcing c₀ z₀ z / Km z := by rw [hpole]
      _ = (Kp z * Km z * Ap z - Fm z - poleForcing c₀ z₀ z) / Km z := by field_simp [hKmz]
      _ = D z / Km z := by rw [hweq]; ring
  obtain ⟨hP_eq, hM_eq⟩ := eq_addPlus_and_eq_addMinus_of_add_eq hr₁ hρ hP hM hM_lim hPM_eq
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h := hP_eq z hz
    dsimp only [P] at h
    exact sub_eq_iff_eq_add'.mp h
  · have h := hM_eq z hz
    dsimp only [M] at h
    have hKmz : Km z ≠ 0 := hKm₀ z hz
    field_simp [hKmz] at h
    linear_combination -h

/-- Closed-form inner-disk (`+`) solution of a scalar discrete Wiener–Hopf equation
`Kp z * Km z * Ap z = Fp z + Fm z + D z` on an open concentric annulus
`Metric.ball 0 r₂ \ Metric.closedBall 0 r₁`. -/
theorem whSolvePlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {Kp Km Ap Fm D Fp : ℂ → ℂ} {c₀ z₀ K₀ : ℂ}
    (hKp : DifferentiableOn ℂ Kp (Metric.ball 0 r₂))
    (hKp₀ : ∀ z ∈ Metric.ball 0 r₂, Kp z ≠ 0)
    (hKm : DifferentiableOn ℂ Km (Metric.closedBall 0 r₁)ᶜ)
    (hKm₀ : ∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km z ≠ 0)
    (hKm_lim : Filter.Tendsto Km (Filter.cocompact ℂ) (𝓝 K₀))
    (hK₀ : K₀ ≠ 0)
    (hAp : DifferentiableOn ℂ Ap (Metric.ball 0 r₂))
    (hFm : DifferentiableOn ℂ Fm (Metric.closedBall 0 r₁)ᶜ)
    (hFm_lim : Filter.Tendsto Fm (Filter.cocompact ℂ) (𝓝 0))
    (hz₀ : r₂ ≤ ‖z₀‖)
    (hFp : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, Fp z = poleForcing c₀ z₀ z)
    (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂))
    (heq : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁,
      Kp z * Km z * Ap z = Fp z + Fm z + D z) :
    ∀ z ∈ Metric.ball 0 r₂,
      Ap z = (polePlus c₀ z₀ Km z + addPlus (fun w ↦ D w / Km w) ρ z) / Kp z := by
  have _ := hD
  have hplus := (whSolve_aux hr₁ hρ hKp hKm hKm₀ hKm_lim hK₀ hAp hFm hFm_lim hz₀ hFp heq).1
  intro z hz
  exact eq_div_of_mul_eq (hKp₀ z hz) (by rw [mul_comm]; exact hplus z hz)

/-- Closed-form exterior (`-`) solution of a scalar discrete Wiener–Hopf equation
`Kp z * Km z * Ap z = Fp z + Fm z + D z` on an open concentric annulus
`Metric.ball 0 r₂ \ Metric.closedBall 0 r₁`. -/
theorem whSolveMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {Kp Km Ap Fm D Fp : ℂ → ℂ} {c₀ z₀ K₀ : ℂ}
    (hKp : DifferentiableOn ℂ Kp (Metric.ball 0 r₂))
    (hKm : DifferentiableOn ℂ Km (Metric.closedBall 0 r₁)ᶜ)
    (hKm₀ : ∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km z ≠ 0)
    (hKm_lim : Filter.Tendsto Km (Filter.cocompact ℂ) (𝓝 K₀))
    (hK₀ : K₀ ≠ 0)
    (hAp : DifferentiableOn ℂ Ap (Metric.ball 0 r₂))
    (hFm : DifferentiableOn ℂ Fm (Metric.closedBall 0 r₁)ᶜ)
    (hFm_lim : Filter.Tendsto Fm (Filter.cocompact ℂ) (𝓝 0))
    (hz₀ : r₂ ≤ ‖z₀‖)
    (hFp : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, Fp z = poleForcing c₀ z₀ z)
    (hD : DifferentiableOn ℂ D (Metric.ball 0 r₂))
    (heq : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁,
      Kp z * Km z * Ap z = Fp z + Fm z + D z) :
    ∀ z ∈ (Metric.closedBall 0 r₁)ᶜ,
      Fm z = -Km z * (poleMinus c₀ z₀ Km z + addMinus (fun w ↦ D w / Km w) ρ z) := by
  have _ := hD
  exact (whSolve_aux hr₁ hρ hKp hKm hKm₀ hKm_lim hK₀ hAp hFm hFm_lim hz₀ hFp heq).2

private theorem rational_whSolve_witness :
    let Kp : ℂ → ℂ := fun _ ↦ 1
    let Km : ℂ → ℂ := fun z ↦ 1 + z⁻¹
    let Ap : ℂ → ℂ := fun z ↦ (9 / 4 : ℂ) / (z - 3)
    let Fm : ℂ → ℂ := fun z ↦ (-3 : ℂ) / (4 * z)
    let D : ℂ → ℂ := fun _ ↦ 0
    let Fp : ℂ → ℂ := poleForcing 1 3
    (∀ z ∈ Metric.ball (0 : ℂ) 2 \ Metric.closedBall 0 1,
      Kp z * Km z * Ap z = Fp z + Fm z + D z) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 2,
      Ap z = (polePlus 1 3 Km z + addPlus (fun w ↦ D w / Km w) (3 / 2) z) / Kp z) ∧
    (∀ z ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ,
      Fm z = -Km z * (poleMinus 1 3 Km z + addMinus (fun w ↦ D w / Km w) (3 / 2) z)) := by
  intro Kp Km Ap Fm D Fp
  have hr₁ : (0 : ℝ) ≤ 1 := zero_le_one
  have hρ : (3 / 2 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hKp : DifferentiableOn ℂ Kp (Metric.ball 0 2) := differentiableOn_const 1
  have hKp₀ : ∀ z ∈ Metric.ball (0 : ℂ) 2, Kp z ≠ 0 := fun _ _ ↦ one_ne_zero
  have hKm_ne0 : ∀ z ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ, z ≠ 0 := by
    intro z hz h0
    rw [mem_compl_iff, mem_closedBall_zero_iff, h0, norm_zero] at hz
    exact hz zero_le_one
  have hKm : DifferentiableOn ℂ Km (Metric.closedBall 0 1)ᶜ := by
    refine (differentiableOn_const 1).add fun z hz ↦ ?_
    exact (differentiableAt_inv (hKm_ne0 z hz)).differentiableWithinAt
  have hKm₀ : ∀ z ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ, Km z ≠ 0 := by
    intro z hz h0
    have h1 : z⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
    have hnorm : ‖z‖ = 1 := by
      rw [← inv_inv z, norm_inv, h1, norm_neg, norm_one, inv_one]
    rw [mem_compl_iff, mem_closedBall_zero_iff, hnorm] at hz
    exact hz le_rfl
  have hKm_lim : Filter.Tendsto Km (Filter.cocompact ℂ) (𝓝 1) := by
    have hinv : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Filter.tendsto_inv₀_cobounded
    simpa only [Km, add_zero] using tendsto_const_nhds.add hinv
  have hAp : DifferentiableOn ℂ Ap (Metric.ball 0 2) := by
    refine (differentiableOn_const _).div (differentiableOn_id.sub_const 3) fun z hz hsub ↦ ?_
    have hz3 : z = 3 := sub_eq_zero.mp hsub
    rw [mem_ball_zero_iff, hz3, show (3 : ℂ) = ((3 : ℝ) : ℂ) by rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)] at hz
    linarith
  have hFm : DifferentiableOn ℂ Fm (Metric.closedBall 0 1)ᶜ :=
    (differentiableOn_const _).div (differentiableOn_id.const_mul 4)
      (fun z hz ↦ mul_ne_zero (by norm_num) (hKm_ne0 z hz))
  have hFm_lim : Filter.Tendsto Fm (Filter.cocompact ℂ) (𝓝 0) := by
    have hinv : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Filter.tendsto_inv₀_cobounded
    have hmul := hinv.const_mul ((-3 : ℂ) / 4)
    rw [mul_zero] at hmul
    refine hmul.congr fun z ↦ ?_
    simp only [Fm]
    ring
  have hz₀ : (2 : ℝ) ≤ ‖(3 : ℂ)‖ := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 2 \ Metric.closedBall 0 1,
      Kp z * Km z * Ap z = Fp z + Fm z + D z := by
    intro z hz
    have hz0 : z ≠ 0 := hKm_ne0 z hz.2
    have hz3 : z - 3 ≠ 0 := by
      intro hsub
      have h1 : z = 3 := sub_eq_zero.mp hsub
      have hb := hz.1
      rw [mem_ball_zero_iff, h1, show (3 : ℂ) = ((3 : ℝ) : ℂ) by rfl, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)] at hb
      linarith
    dsimp only [Kp, Km, Ap, Fm, D, Fp, poleForcing]
    rw [show z / 3 - 1 = (z - 3) / 3 by ring]
    field_simp [hz0, hz3]
    ring
  refine ⟨heq,
    whSolvePlus hr₁ hρ hKp hKp₀ hKm hKm₀ hKm_lim one_ne_zero hAp hFm hFm_lim hz₀
      (fun _ _ ↦ rfl) (differentiableOn_const 0) heq,
    whSolveMinus hr₁ hρ hKp hKm hKm₀ hKm_lim one_ne_zero hAp hFm hFm_lim hz₀
      (fun _ _ ↦ rfl) (differentiableOn_const 0) heq⟩

end PaperLib.WienerHopf
