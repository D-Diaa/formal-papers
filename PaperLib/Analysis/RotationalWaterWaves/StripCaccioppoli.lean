module

public import PaperLib.Analysis.RotationalWaterWaves.StripSobolev

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Explicit Strip Cutoffs and Unified Difference-Quotient Caccioppoli Bounds

Constructs an explicit $C^1(\mathbb{R})$ horizontal cutoff supported in $[-1/2, 3/2]$ and proves
the unified $D_\tau$ Caccioppoli $H^1 \to H^2$ estimate on the closed unit strip
$\overline{S} = \mathbb{R} \times [0, 1]$ for forced divergence-form solutions of the linearized
Dubreil–Jacotin system in the supercritical regime $I(s) < 1$.

## Main declarations

- `WaterWave.stripCutoff`, `WaterWave.stripCutoffDeriv`, `WaterWave.hasDerivAt_stripCutoff`:
  explicit $C^1(\mathbb{R})$ horizontal cutoff equal to $1$ on $[0, 1]$ and vanishing outside
  $(-1/2, 3/2)$.
- `WaterWave.caccioppoli_divergence_strip`: unified weighted $H^1 \to H^2$ Caccioppoli inequality
  via horizontal difference quotients $D_\tau$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Explicit $C^1$ cutoff and unified $D_\tau$ Caccioppoli $H^1 \to H^2$ estimate -/

section CaccioppoliEstimate

/-- Smoothstep $C^1$ ramp on $[0, 1]$: $0$ on $(-\infty, 0]$, $3t^2 - 2t^3$ on $[0, 1]$,
and $1$ on $[1, \infty)$. -/
noncomputable def smoothRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

/-- Continuous derivative of `smoothRamp`. -/
noncomputable def smoothRampDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 6 * t * (1 - t) else 0

private lemma smoothRamp_mem_Icc (t : ℝ) : 0 ≤ smoothRamp t ∧ smoothRamp t ≤ 1 := by
  dsimp only [smoothRamp]
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  · exact ⟨zero_le_one, le_rfl⟩

private lemma smoothRamp_eq_one_of_ge {x : ℝ} (hx : 1 ≤ x) : smoothRamp x = 1 := by
  dsimp only [smoothRamp]
  split_ifs with h1 h2
  · linarith
  · have hx1 : x = 1 := le_antisymm h2 hx
    rw [hx1]; norm_num
  · rfl

private lemma smoothRampDeriv_mem_Icc (t : ℝ) :
    0 ≤ smoothRampDeriv t ∧ smoothRampDeriv t ≤ 3 / 2 := by
  dsimp only [smoothRampDeriv]
  split_ifs with h1 h2
  · exact ⟨le_rfl, by norm_num⟩
  · push Not at h1
    constructor <;> nlinarith [sq_nonneg (t - 1 / 2)]
  · exact ⟨le_rfl, by norm_num⟩

private lemma hasDerivAt_smoothRamp (t : ℝ) :
    HasDerivAt smoothRamp (smoothRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothRamp =ᶠ[𝓝 t] fun _ ↦ 0 :=
      Filter.mem_of_superset (Iio_mem_nhds ht0) fun x hx ↦ by
        simp [smoothRamp, hx.le]
    simpa [smoothRampDeriv, ht0.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show smoothRampDeriv 0 = 0 by simp [smoothRampDeriv]]
    rw [hasDerivAt_iff_tendsto_slope]
    have hbound : ∀ x : ℝ, x ∈ Ioo (-1 : ℝ) 1 → x ≠ 0 →
        |slope smoothRamp 0 x| ≤ 3 * |x| := by
      intro x hx hne
      rw [slope_def_field, show smoothRamp 0 = 0 by simp [smoothRamp], sub_zero, sub_zero]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [show smoothRamp x = 0 by simp [smoothRamp, hneg.le], zero_div, abs_zero]
        positivity
      · rw [show smoothRamp x = 3 * x ^ 2 - 2 * x ^ 3 by
            simp [smoothRamp, not_le.mpr hpos, hx.2.le]]
        have heq : (3 * x ^ 2 - 2 * x ^ 3) / x = x * (3 - 2 * x) := by
          rw [div_eq_iff hne]; ring
        rw [heq, abs_mul, abs_of_pos hpos, abs_of_pos (by linarith [hx.2] : 0 < 3 - 2 * x)]
        nlinarith
    have hzero : Tendsto (fun x : ℝ ↦ 3 * |x|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ 3 * |x|) (𝓝 (0 : ℝ)) (𝓝 (3 * |0|)) :=
        (continuous_const.mul continuous_abs).continuousAt
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (Filter.mem_of_superset
      (inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))
        self_mem_nhdsWithin)
      fun x hx ↦ by simpa [Real.norm_eq_abs] using hbound x hx.1 (mem_compl_singleton_iff.mp hx.2))
      hzero
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : smoothRamp =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 - 2 * x ^ 3 :=
        Filter.mem_of_superset (Ioo_mem_nhds ht0 ht1) fun x hx ↦ by
          simp [smoothRamp, not_le.mpr hx.1, hx.2.le]
      have hd : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * t * (1 - t)) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * t)) t := by
          simpa [pow_one] using ((hasDerivAt_id t).pow 2).const_mul (3 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * t ^ 2)) t := by
          simpa using ((hasDerivAt_id t).pow 3).const_mul (2 : ℝ)
        exact (h1.sub h2).congr_deriv (by ring)
      simpa [smoothRampDeriv, not_le.mpr ht0, ht1.le] using hd.congr_of_eventuallyEq hev
    · rw [show smoothRampDeriv 1 = 0 by simp [smoothRampDeriv]]
      rw [hasDerivAt_iff_tendsto_slope]
      have hbound : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) 2 → x ≠ 1 →
          |slope smoothRamp 1 x| ≤ 3 * |x - 1| := by
        intro x hx hne
        rw [slope_def_field, smoothRamp_eq_one_of_ge le_rfl]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [show smoothRamp x = 3 * x ^ 2 - 2 * x ^ 3 by
              simp [smoothRamp, not_le.mpr hx.1, hlt.le]]
          have heq : (3 * x ^ 2 - 2 * x ^ 3 - 1) / (x - 1) = -(x - 1) * (2 * x + 1) := by
            rw [div_eq_iff (sub_ne_zero.mpr hne)]; ring
          rw [heq, abs_mul, abs_neg, abs_of_pos (by linarith [hx.1] : 0 < 2 * x + 1)]
          nlinarith [abs_nonneg (x - 1), hlt]
        · rw [smoothRamp_eq_one_of_ge hgt.le, sub_self, zero_div, abs_zero]
          positivity
      have hzero : Tendsto (fun x : ℝ ↦ 3 * |x - 1|) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ 3 * |x - 1|) (𝓝 (1 : ℝ)) (𝓝 (3 * |(1 : ℝ) - 1|)) :=
          (continuous_const.mul (continuous_id.sub continuous_const).abs).continuousAt
        simpa using h1.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' (Filter.mem_of_superset
        (inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one (by norm_num : (1 : ℝ) < 2)))
          self_mem_nhdsWithin)
        fun x hx ↦ by
          simpa [Real.norm_eq_abs] using hbound x hx.1 (mem_compl_singleton_iff.mp hx.2)) hzero
    · have hev : smoothRamp =ᶠ[𝓝 t] fun _ ↦ 1 :=
        Filter.mem_of_superset (Ioi_mem_nhds ht1) fun x hx ↦ smoothRamp_eq_one_of_ge hx.le
      simpa [smoothRampDeriv, not_le.mpr (zero_lt_one.trans ht1), not_le.mpr ht1] using
        (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_smoothRampDeriv : Continuous smoothRampDeriv := by
  have heq : smoothRampDeriv = fun t ↦ 6 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) := by
    ext t; dsimp only [smoothRampDeriv]
    split_ifs with h1 h2
    · rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]; ring
    · push Not at h1; rw [min_eq_right h2, max_eq_right h1.le]
    · push Not at h1 h2; rw [min_eq_left h2.le, max_eq_right zero_le_one]; ring
  rw [heq]
  have hc : Continuous (fun t : ℝ ↦ max 0 (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact (continuous_const.mul hc).mul (continuous_const.sub hc)

/-- Explicit $C^1(\mathbb{R})$ horizontal cutoff equal to $1$ on $[0, 1]$, supported in
$[-1/2, 3/2]$, with $0 \le \chi \le 1$ and $|\chi'| \le 3$. -/
noncomputable def stripCutoff (t : ℝ) : ℝ :=
  smoothRamp (2 * t + 1) * smoothRamp (3 - 2 * t)

/-- Explicit continuous derivative of `stripCutoff`. -/
noncomputable def stripCutoffDeriv (t : ℝ) : ℝ :=
  2 * smoothRampDeriv (2 * t + 1) * smoothRamp (3 - 2 * t) -
    2 * smoothRamp (2 * t + 1) * smoothRampDeriv (3 - 2 * t)

theorem hasDerivAt_stripCutoff (t : ℝ) :
    HasDerivAt stripCutoff (stripCutoffDeriv t) t := by
  have hlin1 : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 t := by
    refine (((hasDerivAt_id' t).const_mul (2 : ℝ)).add_const (1 : ℝ)).congr_deriv ?_; ring
  have hlin2 : HasDerivAt (fun x : ℝ ↦ 3 - 2 * x) (-2) t := by
    refine ((hasDerivAt_const t (3 : ℝ)).fun_sub
      ((hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv ?_; ring
  have h1 : HasDerivAt (fun x : ℝ ↦ smoothRamp (2 * x + 1))
      (2 * smoothRampDeriv (2 * t + 1)) t := by
    refine ((hasDerivAt_smoothRamp (2 * t + 1)).scomp t hlin1).congr_deriv ?_
    rw [smul_eq_mul]
  have h2 : HasDerivAt (fun x : ℝ ↦ smoothRamp (3 - 2 * x))
      ((-2) * smoothRampDeriv (3 - 2 * t)) t := by
    refine ((hasDerivAt_smoothRamp (3 - 2 * t)).scomp t hlin2).congr_deriv ?_
    rw [smul_eq_mul]
  exact (h1.fun_mul h2).congr_deriv (by dsimp only [stripCutoffDeriv]; ring)

theorem continuous_stripCutoff : Continuous stripCutoff :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_stripCutoff t).continuousAt

theorem continuous_stripCutoffDeriv : Continuous stripCutoffDeriv := by
  have hsr : Continuous smoothRamp :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothRamp x).continuousAt
  have h1 : Continuous (fun t : ℝ ↦ 2 * t + 1) :=
    (continuous_const.mul continuous_id).add continuous_const
  have h2 : Continuous (fun t : ℝ ↦ 3 - 2 * t) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  change Continuous (fun t : ℝ ↦ 2 * smoothRampDeriv (2 * t + 1) * smoothRamp (3 - 2 * t) -
    2 * smoothRamp (2 * t + 1) * smoothRampDeriv (3 - 2 * t))
  exact ((continuous_const.mul (continuous_smoothRampDeriv.comp h1)).mul (hsr.comp h2)).sub
    ((continuous_const.mul (hsr.comp h1)).mul (continuous_smoothRampDeriv.comp h2))

theorem stripCutoff_mem_Icc (t : ℝ) : 0 ≤ stripCutoff t ∧ stripCutoff t ≤ 1 := by
  have h1 := smoothRamp_mem_Icc (2 * t + 1)
  have h2 := smoothRamp_mem_Icc (3 - 2 * t)
  dsimp only [stripCutoff]
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩

theorem stripCutoff_eq_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : stripCutoff t = 1 := by
  have h1 : smoothRamp (2 * t + 1) = 1 := smoothRamp_eq_one_of_ge (by linarith [ht.1])
  have h2 : smoothRamp (3 - 2 * t) = 1 := smoothRamp_eq_one_of_ge (by linarith [ht.2])
  simp [stripCutoff, h1, h2]

@[simp]
theorem stripCutoff_zero : stripCutoff 0 = 1 := stripCutoff_eq_one ⟨le_rfl, zero_le_one⟩

@[simp]
theorem stripCutoff_one : stripCutoff 1 = 1 := stripCutoff_eq_one ⟨zero_le_one, le_rfl⟩

theorem stripCutoff_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 2) : stripCutoff t = 0 := by
  have h1 : smoothRamp (2 * t + 1) = 0 := by simp [smoothRamp, show 2 * t + 1 ≤ 0 by linarith]
  simp [stripCutoff, h1]

theorem stripCutoff_eq_zero_of_ge {t : ℝ} (ht : 3 / 2 ≤ t) : stripCutoff t = 0 := by
  have h2 : smoothRamp (3 - 2 * t) = 0 := by simp [smoothRamp, show 3 - 2 * t ≤ 0 by linarith]
  simp [stripCutoff, h2]

theorem abs_stripCutoffDeriv_le (t : ℝ) : |stripCutoffDeriv t| ≤ 3 := by
  have hr1 := smoothRamp_mem_Icc (2 * t + 1)
  have hr2 := smoothRamp_mem_Icc (3 - 2 * t)
  have hd1 := smoothRampDeriv_mem_Icc (2 * t + 1)
  have hd2 := smoothRampDeriv_mem_Icc (3 - 2 * t)
  dsimp only [stripCutoffDeriv]
  rw [abs_le]; constructor <;> nlinarith

private lemma caccioppoli_pointwise_alg {mH MH disp c₀ Hp χ χ' v vq vp g₁ g₂ : ℝ}
    (hmH : 0 < mH) (hc₀ : 0 < c₀) (hdisp : disp < 1)
    (hHp_ge : mH ≤ Hp) (hHp_le : Hp ≤ MH)
    (hc₀1 : c₀ ≤ 1 / MH) (hc₀2 : c₀ ≤ (1 - disp) / MH ^ 3) (hχ'_bd : |χ'| ≤ 3) :
    (c₀ / 2) * (χ ^ 2 * (vq ^ 2 + vp ^ 2)) ≤
      ((2 * χ * χ' * v + χ ^ 2 * vq) * (vq / Hp - g₁) +
        χ ^ 2 * vp * (vp / Hp ^ 3 - g₂)) -
      disp * (χ ^ 2 * vp ^ 2 / Hp ^ 3) +
      (9 * (4 / (c₀ * mH ^ 2) + 1)) * v ^ 2 +
      (1 + 1 / c₀) * (χ ^ 2 * (g₁ ^ 2 + g₂ ^ 2)) := by
  have hθ : 0 < 1 - disp := by linarith
  have hHp_pos : 0 < Hp := hmH.trans_le hHp_ge
  have hinv1 : c₀ ≤ 1 / Hp := hc₀1.trans (one_div_le_one_div_of_le hHp_pos hHp_le)
  have hinv3 : c₀ ≤ (1 - disp) / Hp ^ 3 :=
    hc₀2.trans (div_le_div_of_nonneg_left hθ.le (pow_pos hHp_pos 3)
      (pow_le_pow_left₀ hHp_pos.le hHp_le 3))
  have hχ'sq : χ' ^ 2 ≤ 9 := by nlinarith [sq_abs χ', abs_nonneg χ']
  have hY1 : -(2 * χ * χ' * v * (vq / Hp)) ≤
      (c₀ / 4) * (χ ^ 2 * vq ^ 2) + (4 / (c₀ * mH ^ 2)) * (χ' ^ 2 * v ^ 2) := by
    have hsq := sq_nonneg (c₀ * |χ * vq| - 4 * (|χ' * v| / mH))
    have h2 : |χ * vq| ^ 2 = χ ^ 2 * vq ^ 2 := by rw [sq_abs]; ring
    have h3 : (|χ' * v| / mH) ^ 2 = (χ' ^ 2 * v ^ 2) / mH ^ 2 := by
      rw [div_pow, sq_abs]; ring
    have h1 : 8 * c₀ * (|χ * vq| * (|χ' * v| / mH)) ≤
        c₀ ^ 2 * (χ ^ 2 * vq ^ 2) + 16 * ((χ' ^ 2 * v ^ 2) / mH ^ 2) := by
      nlinarith [hsq, h2, h3]
    have h4 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * c₀)
    have hl : 8 * c₀ * (|χ * vq| * (|χ' * v| / mH)) / (4 * c₀) =
        2 * |χ * vq| * (|χ' * v| / mH) := by
      rw [div_eq_iff (by positivity : (4 : ℝ) * c₀ ≠ 0)]; ring
    have hr : (c₀ ^ 2 * (χ ^ 2 * vq ^ 2) + 16 * ((χ' ^ 2 * v ^ 2) / mH ^ 2)) / (4 * c₀) =
        (c₀ / 4) * (χ ^ 2 * vq ^ 2) + (4 / (c₀ * mH ^ 2)) * (χ' ^ 2 * v ^ 2) := by
      field_simp [hc₀.ne', hmH.ne']; ring
    have hmul_le : 2 * |χ * vq| * (|χ' * v| / mH) ≤
        (c₀ / 4) * (χ ^ 2 * vq ^ 2) + (4 / (c₀ * mH ^ 2)) * (χ' ^ 2 * v ^ 2) := by linarith
    have habs_eq : |2 * χ * χ' * v * (vq / Hp)| = 2 * |χ * vq| * (|χ' * v| / Hp) := by
      rw [show 2 * χ * χ' * v * (vq / Hp) = 2 * (χ * vq) * ((χ' * v) / Hp) by ring,
        abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hHp_pos]
    have hneg := neg_le_abs (2 * χ * χ' * v * (vq / Hp))
    have hdiv_le : |χ' * v| / Hp ≤ |χ' * v| / mH :=
      div_le_div_of_nonneg_left (abs_nonneg _) hmH hHp_ge
    have hprod := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 2 * |χ * vq|)
    linarith
  have hY2 : 2 * χ * χ' * v * g₁ ≤ χ' ^ 2 * v ^ 2 + χ ^ 2 * g₁ ^ 2 := by
    nlinarith [sq_nonneg (χ' * v - χ * g₁)]
  have hY3 : χ ^ 2 * vq * g₁ ≤ (c₀ / 4) * (χ ^ 2 * vq ^ 2) + (1 / c₀) * (χ ^ 2 * g₁ ^ 2) := by
    have h1 : 4 * c₀ * (χ ^ 2 * vq * g₁) ≤ c₀ ^ 2 * (χ ^ 2 * vq ^ 2) + 4 * (χ ^ 2 * g₁ ^ 2) := by
      nlinarith [sq_nonneg (c₀ * (χ * vq) - 2 * (χ * g₁))]
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * c₀)
    have hl : 4 * c₀ * (χ ^ 2 * vq * g₁) / (4 * c₀) = χ ^ 2 * vq * g₁ := by
      rw [div_eq_iff (by positivity : (4 : ℝ) * c₀ ≠ 0)]; ring
    have hr : (c₀ ^ 2 * (χ ^ 2 * vq ^ 2) + 4 * (χ ^ 2 * g₁ ^ 2)) / (4 * c₀) =
        (c₀ / 4) * (χ ^ 2 * vq ^ 2) + (1 / c₀) * (χ ^ 2 * g₁ ^ 2) := by
      field_simp [hc₀.ne']
    linarith
  have hY4 : χ ^ 2 * vp * g₂ ≤
      (c₀ / 2) * (χ ^ 2 * vp ^ 2) + (1 / (2 * c₀)) * (χ ^ 2 * g₂ ^ 2) := by
    have h1 : 2 * c₀ * (χ ^ 2 * vp * g₂) ≤ c₀ ^ 2 * (χ ^ 2 * vp ^ 2) + χ ^ 2 * g₂ ^ 2 := by
      nlinarith [sq_nonneg (c₀ * (χ * vp) - χ * g₂)]
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * c₀)
    have hl : 2 * c₀ * (χ ^ 2 * vp * g₂) / (2 * c₀) = χ ^ 2 * vp * g₂ := by
      rw [div_eq_iff (by positivity : (2 : ℝ) * c₀ ≠ 0)]; ring
    have hr : (c₀ ^ 2 * (χ ^ 2 * vp ^ 2) + χ ^ 2 * g₂ ^ 2) / (2 * c₀) =
        (c₀ / 2) * (χ ^ 2 * vp ^ 2) + (1 / (2 * c₀)) * (χ ^ 2 * g₂ ^ 2) := by
      field_simp [hc₀.ne']
    linarith
  have hcoerc1 : c₀ * (χ ^ 2 * vq ^ 2) ≤ χ ^ 2 * vq ^ 2 / Hp := by
    have h1 := mul_le_mul_of_nonneg_right hinv1 (mul_nonneg (sq_nonneg χ) (sq_nonneg vq))
    have h2 : 1 / Hp * (χ ^ 2 * vq ^ 2) = χ ^ 2 * vq ^ 2 / Hp := by ring
    linarith
  have hcoerc2 : c₀ * (χ ^ 2 * vp ^ 2) ≤ (1 - disp) * (χ ^ 2 * vp ^ 2 / Hp ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_right hinv3 (mul_nonneg (sq_nonneg χ) (sq_nonneg vp))
    have h2 : (1 - disp) / Hp ^ 3 * (χ ^ 2 * vp ^ 2) = (1 - disp) * (χ ^ 2 * vp ^ 2 / Hp ^ 3) := by
      ring
    linarith
  have hhalf_g2 : (1 / (2 * c₀)) * (χ ^ 2 * g₂ ^ 2) ≤ (1 + 1 / c₀) * (χ ^ 2 * g₂ ^ 2) := by
    have h1 : 1 / (2 * c₀) ≤ 1 / c₀ := one_div_le_one_div_of_le hc₀ (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg χ) (sq_nonneg g₂))
  have hχ'v : (4 / (c₀ * mH ^ 2) + 1) * (χ' ^ 2 * v ^ 2) ≤
      (9 * (4 / (c₀ * mH ^ 2) + 1)) * v ^ 2 := by
    have h1 : χ' ^ 2 * v ^ 2 ≤ 9 * v ^ 2 := mul_le_mul_of_nonneg_right hχ'sq (sq_nonneg v)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / (c₀ * mH ^ 2) + 1)
    linarith
  have hsplit : (2 * χ * χ' * v + χ ^ 2 * vq) * (vq / Hp - g₁) +
        χ ^ 2 * vp * (vp / Hp ^ 3 - g₂) - disp * (χ ^ 2 * vp ^ 2 / Hp ^ 3) =
      χ ^ 2 * vq ^ 2 / Hp + (1 - disp) * (χ ^ 2 * vp ^ 2 / Hp ^ 3) +
        2 * χ * χ' * v * (vq / Hp) - 2 * χ * χ' * v * g₁ -
        χ ^ 2 * vq * g₁ - χ ^ 2 * vp * g₂ := by ring
  have hcomb : (c₀ / 2) * (χ ^ 2 * (vq ^ 2 + vp ^ 2)) =
      (c₀ / 2) * (χ ^ 2 * vq ^ 2) + (c₀ / 2) * (χ ^ 2 * vp ^ 2) := by ring
  have hcomb_g : (1 + 1 / c₀) * (χ ^ 2 * (g₁ ^ 2 + g₂ ^ 2)) =
      χ ^ 2 * g₁ ^ 2 + (1 / c₀) * (χ ^ 2 * g₁ ^ 2) + (1 + 1 / c₀) * (χ ^ 2 * g₂ ^ 2) := by ring
  have hcomb_v : (4 / (c₀ * mH ^ 2) + 1) * (χ' ^ 2 * v ^ 2) =
      (4 / (c₀ * mH ^ 2)) * (χ' ^ 2 * v ^ 2) + χ' ^ 2 * v ^ 2 := by ring
  rw [hsplit, hcomb, hcomb_g]
  linarith

private lemma split_rect_sq_sum {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b))
    (hF₁ : ContinuousOn (Function.uncurry F₁) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hF₂ : ContinuousOn (Function.uncurry F₂) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    (∫ q in a..b, ∫ p in (0 : ℝ)..1, w q * (F₁ q p ^ 2 + F₂ q p ^ 2)) =
      (∫ q in a..b, ∫ p in (0 : ℝ)..1, w q * F₁ q p ^ 2) +
      (∫ q in a..b, ∫ p in (0 : ℝ)..1, w q * F₂ q p ^ 2) := by
  have hcw : ContinuousOn (fun z : ℝ × ℝ ↦ w z.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hw.comp continuousOn_fst fun _ hz ↦ hz.1
  have hinner : ∀ q ∈ Icc a b,
      (∫ p in (0 : ℝ)..1, w q * (F₁ q p ^ 2 + F₂ q p ^ 2)) =
        (∫ p in (0 : ℝ)..1, w q * F₁ q p ^ 2) + (∫ p in (0 : ℝ)..1, w q * F₂ q p ^ 2) := by
    intro q hq
    have h1 : ContinuousOn (fun p ↦ w q * F₁ q p ^ 2) (Icc (0 : ℝ) 1) :=
      (hcw.mul (hF₁.pow 2)).comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
    have h2 : ContinuousOn (fun p ↦ w q * F₂ q p ^ 2) (Icc (0 : ℝ) 1) :=
      (hcw.mul (hF₂.pow 2)).comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
    have heq : (fun p ↦ w q * (F₁ q p ^ 2 + F₂ q p ^ 2)) =
        fun p ↦ w q * F₁ q p ^ 2 + w q * F₂ q p ^ 2 := by ext p; ring
    rw [heq, intervalIntegral.integral_add (h1.intervalIntegrable_of_Icc zero_le_one)
      (h2.intervalIntegrable_of_Icc zero_le_one)]
  have hcongr : (∫ q in a..b, ∫ p in (0 : ℝ)..1, w q * (F₁ q p ^ 2 + F₂ q p ^ 2)) =
      ∫ q in a..b, ((∫ p in (0 : ℝ)..1, w q * F₁ q p ^ 2) +
        (∫ p in (0 : ℝ)..1, w q * F₂ q p ^ 2)) :=
    intervalIntegral.integral_congr fun q hq ↦ hinner q (by rwa [uIcc_of_le hab] at hq)
  rw [hcongr, intervalIntegral.integral_add
    ((continuousOn_intervalIntegral_p (F := fun q p ↦ w q * F₁ q p ^ 2)
      (show ContinuousOn (Function.uncurry fun q p ↦ w q * F₁ q p ^ 2) _ from
        hcw.mul (hF₁.pow 2))).intervalIntegrable_of_Icc hab)
    ((continuousOn_intervalIntegral_p (F := fun q p ↦ w q * F₂ q p ^ 2)
      (show ContinuousOn (Function.uncurry fun q p ↦ w q * F₂ q p ^ 2) _ from
        hcw.mul (hF₂.pow 2))).intervalIntegrable_of_Icc hab)]

private lemma tendsto_rect_diffQuot_sq {a b : ℝ} (hba : b - a = 3) {F Fq : ℝ → ℝ → ℝ}
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a b))
    (hF_c : ContinuousOn (Function.uncurry F) closedUnitStrip)
    (hFq_c : ContinuousOn (Function.uncurry Fq) closedUnitStrip)
    (hdF : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ F q' p) (Fq q p) q) :
    Tendsto (fun n : ℕ ↦ ∫ q in a..b, ∫ p in (0 : ℝ)..1,
        w q * ((F (q + 1 / ((n : ℝ) + 1)) p - F q p) / (1 / ((n : ℝ) + 1))) ^ 2)
      atTop (𝓝 (∫ q in a..b, ∫ p in (0 : ℝ)..1, w q * Fq q p ^ 2)) := by
  have hab : a ≤ b := by linarith
  have hsubR : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  obtain ⟨wM, hwM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  obtain ⟨fM, hfM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hFq_c.mono hsubR)
  let M : ℝ := max 1 (max wM fM)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min 1 (ε / (12 * M ^ 2))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_leε : η ≤ ε / (12 * M ^ 2) := min_le_right _ _
  obtain ⟨δ, hδ_pos, hδ_unif⟩ :=
    tendsto_diffQuot_uniformOn_rect hFq_c hdF hη_pos (a := a) (b := b)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  set τ : ℝ := 1 / ((n : ℝ) + 1)
  have hτ_pos : 0 < τ := by positivity
  have hτ_le : τ ≤ δ := by
    have h1 : 1 / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have h2 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / δ) h1.le
    simpa [τ, one_div_one_div] using h2
  let d : ℝ → ℝ → ℝ := fun q p ↦ (F (q + τ) p - F q p) / τ
  have hshift : ContinuousOn (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip :=
    (continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hcd : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    (((hF_c.comp hshift hmaps).sub hF_c).div_const τ).mono hsubR
  have hcw : ContinuousOn (fun z : ℝ × ℝ ↦ w z.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hw.comp continuousOn_fst fun _ hz ↦ hz.1
  have hcf1 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, w q * d q p ^ 2) (Icc a b) :=
    continuousOn_intervalIntegral_p (F := fun q p ↦ w q * d q p ^ 2)
      (show ContinuousOn (Function.uncurry fun q p ↦ w q * d q p ^ 2) _ from hcw.mul (hcd.pow 2))
  have hcf2 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, w q * Fq q p ^ 2) (Icc a b) :=
    continuousOn_intervalIntegral_p (F := fun q p ↦ w q * Fq q p ^ 2)
      (show ContinuousOn (Function.uncurry fun q p ↦ w q * Fq q p ^ 2) _ from
        hcw.mul ((hFq_c.mono hsubR).pow 2))
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcf1.intervalIntegrable_of_Icc hab)
    (hcf2.intervalIntegrable_of_Icc hab)]
  have hle1 : |∫ q in a..b, ((∫ p in (0 : ℝ)..1, w q * d q p ^ 2) -
      ∫ p in (0 : ℝ)..1, w q * Fq q p ^ 2)| ≤
      ∫ q in a..b, |(∫ p in (0 : ℝ)..1, w q * d q p ^ 2) -
        ∫ p in (0 : ℝ)..1, w q * Fq q p ^ 2| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := a) (b := b)
        (f := fun q ↦ (∫ p in (0 : ℝ)..1, w q * d q p ^ 2) -
          ∫ p in (0 : ℝ)..1, w q * Fq q p ^ 2) hab
  have hpt_q : ∀ q ∈ Icc a b,
      |(∫ p in (0 : ℝ)..1, w q * d q p ^ 2) - ∫ p in (0 : ℝ)..1, w q * Fq q p ^ 2| ≤
        3 * M ^ 2 * η := by
    intro q hq
    have hc_d : ContinuousOn (fun p ↦ w q * d q p ^ 2) (Icc (0 : ℝ) 1) :=
      (hcw.mul (hcd.pow 2)).comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
    have hc_f : ContinuousOn (fun p ↦ w q * Fq q p ^ 2) (Icc (0 : ℝ) 1) :=
      (hcw.mul ((hFq_c.mono hsubR).pow 2)).comp (continuousOn_const.prodMk continuousOn_id)
        fun p hp ↦ ⟨hq, hp⟩
    rw [← intervalIntegral.integral_sub (hc_d.intervalIntegrable_of_Icc zero_le_one)
      (hc_f.intervalIntegrable_of_Icc zero_le_one)]
    have hle2 : |∫ p in (0 : ℝ)..1, (w q * d q p ^ 2 - w q * Fq q p ^ 2)| ≤
        ∫ p in (0 : ℝ)..1, |w q * d q p ^ 2 - w q * Fq q p ^ 2| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun p ↦ w q * d q p ^ 2 - w q * Fq q p ^ 2) zero_le_one
    have hpt_p : ∀ p ∈ Icc (0 : ℝ) 1, |w q * d q p ^ 2 - w q * Fq q p ^ 2| ≤ 3 * M ^ 2 * η := by
      intro p hp
      have hdiff : |d q p - Fq q p| ≤ η := hδ_unif τ hτ_pos hτ_le q hq p hp
      have hw_le : |w q| ≤ M := by
        have h1 := hwM q hq; rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      have hf_le : |Fq q p| ≤ M := by
        have h1 := hfM (q, p) ⟨hq, hp⟩; rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      have hsum_le : |d q p + Fq q p| ≤ 3 * M := by
        have htri := abs_add_le (d q p - Fq q p) (2 * Fq q p)
        have heq : (d q p - Fq q p) + 2 * Fq q p = d q p + Fq q p := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith
      have hfac : w q * d q p ^ 2 - w q * Fq q p ^ 2 =
          w q * (d q p - Fq q p) * (d q p + Fq q p) := by ring
      rw [hfac, abs_mul, abs_mul]
      calc |w q| * |d q p - Fq q p| * |d q p + Fq q p|
          ≤ M * η * (3 * M) :=
            mul_le_mul (mul_le_mul hw_le hdiff (abs_nonneg _) hM_pos.le) hsum_le
              (abs_nonneg _) (mul_nonneg hM_pos.le hη_pos.le)
        _ = 3 * M ^ 2 * η := by ring
    have hc_abs : ContinuousOn (fun p ↦ |w q * d q p ^ 2 - w q * Fq q p ^ 2|) (Icc (0 : ℝ) 1) :=
      (hc_d.sub hc_f).abs
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hc_abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one) intervalIntegrable_const hpt_p
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
    exact hle2.trans hmono
  have hc_abs_q : ContinuousOn (fun q ↦ |(∫ p in (0 : ℝ)..1, w q * d q p ^ 2) -
      ∫ p in (0 : ℝ)..1, w q * Fq q p ^ 2|) (Icc a b) := (hcf1.sub hcf2).abs
  have hmono_q := intervalIntegral.integral_mono_on hab
    (hc_abs_q.intervalIntegrable_of_Icc (μ := volume) hab) intervalIntegrable_const hpt_q
  rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hmono_q
  have h9 : 3 * (3 * M ^ 2 * η) < ε := by
    have h1 : 9 * M ^ 2 * η ≤ 9 * M ^ 2 * (ε / (12 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left hη_leε (by positivity)
    have h2 : 9 * M ^ 2 * (ε / (12 * M ^ 2)) = 3 * ε / 4 := by
      field_simp [hM_pos.ne']; ring
    linarith
  linarith

private lemma caccioppoli_h1_step {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s mH MH c₀ C₀ a b : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hdisp : laminarDispersionIntegral Ω s < 1)
    (hmH : 0 < mH) (hc₀ : 0 < c₀) (hab : a ≤ b)
    (hpmin : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p)
    (hpmax : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≤ MH)
    (hc₀1 : c₀ ≤ 1 / MH) (hc₀2 : c₀ ≤ (1 - laminarDispersionIntegral Ω s) / MH ^ 3)
    (hC₀ : C₀ = (2 / c₀) * max (9 * (4 / (c₀ * mH ^ 2) + 1)) (1 + 1 / c₀))
    {χ χ' : ℝ → ℝ} (hχ_deriv : ∀ q : ℝ, HasDerivAt χ (χ' q) q)
    (hχ_cont : Continuous χ) (hχ'_cont : Continuous χ')
    (hχ_a : χ a = 0) (hχ_b : χ b = 0) (hχ'_bd : ∀ q : ℝ, |χ' q| ≤ 3)
    {v vq vp g₁ g₂ dA dB dAq dBp : ℝ → ℝ → ℝ}
    (hcv : ContinuousOn (Function.uncurry v) closedUnitStrip)
    (hcvq : ContinuousOn (Function.uncurry vq) closedUnitStrip)
    (hcvp : ContinuousOn (Function.uncurry vp) closedUnitStrip)
    (hcg₁ : ContinuousOn (Function.uncurry g₁) closedUnitStrip)
    (hcg₂ : ContinuousOn (Function.uncurry g₂) closedUnitStrip)
    (hcdA : ContinuousOn (Function.uncurry dA) closedUnitStrip)
    (hcdB : ContinuousOn (Function.uncurry dB) closedUnitStrip)
    (hcdAq : ContinuousOn (Function.uncurry dAq) closedUnitStrip)
    (hcdBp : ContinuousOn (Function.uncurry dBp) closedUnitStrip)
    (hv_slice : ∀ q : ℝ, ContDiffOn ℝ 1 (fun p ↦ v q p) (Icc (0 : ℝ) 1))
    (hdA_eq : ∀ q p, dA q p = vq q p / laminarDerivProfile Ω s p - g₁ q p)
    (hdB_eq : ∀ q p, dB q p = vp q p / laminarDerivProfile Ω s p ^ 3 - g₂ q p)
    (hdv_q : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ v q' p) (vq q p) q)
    (hdv_p : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ v q p') (vp q p) (Icc (0 : ℝ) 1) p)
    (hdA_q : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ dA q' p) (dAq q p) q)
    (hdB_p : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ dB q p') (dBp q p) (Icc (0 : ℝ) 1) p)
    (hsum_zero : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1, dAq q p + dBp q p = 0)
    (htop_v : ∀ q, dB q 1 = v q 1) (hbot_v : ∀ q, v q 0 = 0) :
    (∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * (vq q p ^ 2 + vp q p ^ 2)) ≤
      C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1, v q p ^ 2) +
      C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * (g₁ q p ^ 2 + g₂ q p ^ 2)) := by
  have hsubR : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hHp_strip : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hHp_cont.comp continuousOn_snd fun _ hz ↦ hz.2
  have hχ2_cont : ContinuousOn (fun z : ℝ × ℝ ↦ χ z.1 ^ 2) closedUnitStrip :=
    (hχ_cont.continuousOn.comp continuousOn_fst fun _ _ ↦ mem_univ _).pow 2
  have hχχ'_cont : ContinuousOn (fun z : ℝ × ℝ ↦ 2 * χ z.1 * χ' z.1) closedUnitStrip :=
    (continuousOn_const.mul (hχ_cont.continuousOn.comp continuousOn_fst fun _ _ ↦ mem_univ _)).mul
      (hχ'_cont.continuousOn.comp continuousOn_fst fun _ _ ↦ mem_univ _)
  have hterm1 : (∫ p in (0 : ℝ)..1, ∫ q in a..b, χ q ^ 2 * v q p * dAq q p) =
      -∫ p in (0 : ℝ)..1, ∫ q in a..b, (2 * χ q * χ' q * v q p + χ q ^ 2 * vq q p) * dA q p := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    have hderiv_q : ∀ q ∈ Icc a b,
        HasDerivWithinAt (fun t ↦ χ t ^ 2 * v t p * dA t p)
          ((2 * χ q * χ' q * v q p + χ q ^ 2 * vq q p) * dA q p +
            χ q ^ 2 * v q p * dAq q p) (Icc a b) q := by
      intro q _
      have hχ2 : HasDerivWithinAt (fun t ↦ χ t ^ 2) (2 * χ q * χ' q) (Icc a b) q :=
        (((hχ_deriv q).fun_pow 2).hasDerivWithinAt (s := Icc a b)).congr_deriv (by ring)
      have h1 := hχ2.fun_mul (hdv_q q p hp).hasDerivWithinAt
      exact (h1.fun_mul (hdA_q q p hp).hasDerivWithinAt).congr_deriv (by ring)
    have hc_l : ContinuousOn (fun q ↦ (2 * χ q * χ' q * v q p + χ q ^ 2 * vq q p) * dA q p)
        (Icc a b) :=
      (((hχχ'_cont.mul hcv).add (hχ2_cont.mul hcvq)).mul hcdA).comp
        (continuousOn_id.prodMk continuousOn_const) fun q _ ↦ ⟨mem_univ q, hp⟩
    have hc_r : ContinuousOn (fun q ↦ χ q ^ 2 * v q p * dAq q p) (Icc a b) :=
      ((hχ2_cont.mul hcv).mul hcdAq).comp
        (continuousOn_id.prodMk continuousOn_const) fun q _ ↦ ⟨mem_univ q, hp⟩
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hab hderiv_q (hc_l.add hc_r)
    rw [hχ_a, hχ_b] at hftc
    simp only [zero_pow two_ne_zero, zero_mul, sub_self] at hftc
    rw [intervalIntegral.integral_add (hc_l.intervalIntegrable_of_Icc (μ := volume) hab)
      (hc_r.intervalIntegrable_of_Icc (μ := volume) hab)] at hftc
    linarith
  have hterm2 : (∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * v q p * dBp q p) =
      (∫ q in a..b, χ q ^ 2 * v q 1 ^ 2) -
      ∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * vp q p * dB q p := by
    have hinner : ∀ q ∈ Icc a b,
        (∫ p in (0 : ℝ)..1, χ q ^ 2 * v q p * dBp q p) =
          χ q ^ 2 * v q 1 ^ 2 - ∫ p in (0 : ℝ)..1, χ q ^ 2 * vp q p * dB q p := by
      intro q _
      have hderiv_p : ∀ p ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun τ ↦ χ q ^ 2 * v q τ * dB q τ)
            (χ q ^ 2 * vp q p * dB q p + χ q ^ 2 * v q p * dBp q p) (Icc (0 : ℝ) 1) p := by
        intro p hp
        have h1 := ((hdv_p q p hp).const_mul (χ q ^ 2)).fun_mul (hdB_p q p hp)
        exact h1.congr_deriv (by ring)
      have hc_l : ContinuousOn (fun p ↦ χ q ^ 2 * vp q p * dB q p) (Icc (0 : ℝ) 1) :=
        ((hχ2_cont.mul hcvp).mul hcdB).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hp ↦ ⟨mem_univ q, hp⟩
      have hc_r : ContinuousOn (fun p ↦ χ q ^ 2 * v q p * dBp q p) (Icc (0 : ℝ) 1) :=
        ((hχ2_cont.mul hcv).mul hcdBp).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hp ↦ ⟨mem_univ q, hp⟩
      have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hderiv_p (hc_l.add hc_r)
      rw [hbot_v q, htop_v q, mul_zero, zero_mul, sub_zero,
        intervalIntegral.integral_add (hc_l.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          (hc_r.intervalIntegrable_of_Icc (μ := volume) zero_le_one)] at hftc
      linarith [show χ q ^ 2 * v q 1 * v q 1 = χ q ^ 2 * v q 1 ^ 2 by ring]
    have hcongr : (∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * v q p * dBp q p) =
        ∫ q in a..b, (χ q ^ 2 * v q 1 ^ 2 - ∫ p in (0 : ℝ)..1, χ q ^ 2 * vp q p * dB q p) :=
      intervalIntegral.integral_congr fun q hq ↦ hinner q (by rwa [uIcc_of_le hab] at hq)
    rw [hcongr]
    have hc1 : ContinuousOn (fun q ↦ χ q ^ 2 * v q 1 ^ 2) (Icc a b) :=
      (hχ_cont.continuousOn.pow 2).mul ((hcv.comp (continuousOn_id.prodMk continuousOn_const)
        fun q _ ↦ ⟨mem_univ q, right_mem_Icc.mpr zero_le_one⟩).pow 2)
    have hc2 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, χ q ^ 2 * vp q p * dB q p) (Icc a b) :=
      continuousOn_intervalIntegral_p (F := fun q p ↦ χ q ^ 2 * vp q p * dB q p)
        (show ContinuousOn (Function.uncurry fun q p ↦ χ q ^ 2 * vp q p * dB q p) _ from
          ((hχ2_cont.mul hcvp).mul hcdB).mono hsubR)
    exact intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc (μ := volume) hab)
      (hc2.intervalIntegrable_of_Icc (μ := volume) hab)
  have htotal_zero :
      (∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * v q p * dAq q p) +
      (∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * v q p * dBp q p) = 0 := by
    have hc1 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, χ q ^ 2 * v q p * dAq q p) (Icc a b) :=
      continuousOn_intervalIntegral_p (F := fun q p ↦ χ q ^ 2 * v q p * dAq q p)
        (show ContinuousOn (Function.uncurry fun q p ↦ χ q ^ 2 * v q p * dAq q p) _ from
          ((hχ2_cont.mul hcv).mul hcdAq).mono hsubR)
    have hc2 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, χ q ^ 2 * v q p * dBp q p) (Icc a b) :=
      continuousOn_intervalIntegral_p (F := fun q p ↦ χ q ^ 2 * v q p * dBp q p)
        (show ContinuousOn (Function.uncurry fun q p ↦ χ q ^ 2 * v q p * dBp q p) _ from
          ((hχ2_cont.mul hcv).mul hcdBp).mono hsubR)
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc (μ := volume) hab)
      (hc2.intervalIntegrable_of_Icc (μ := volume) hab)]
    refine (intervalIntegral.integral_congr fun q _ ↦ ?_).trans intervalIntegral.integral_zero
    have h1 : ContinuousOn (fun p ↦ χ q ^ 2 * v q p * dAq q p) (Icc (0 : ℝ) 1) :=
      ((hχ2_cont.mul hcv).mul hcdAq).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ q, hp⟩
    have h2 : ContinuousOn (fun p ↦ χ q ^ 2 * v q p * dBp q p) (Icc (0 : ℝ) 1) :=
      ((hχ2_cont.mul hcv).mul hcdBp).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ q, hp⟩
    rw [← intervalIntegral.integral_add (h1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (h2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    refine (intervalIntegral.integral_congr fun p hp ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hp
    have hz := hsum_zero q p hp
    calc χ q ^ 2 * v q p * dAq q p + χ q ^ 2 * v q p * dBp q p
        = χ q ^ 2 * v q p * (dAq q p + dBp q p) := by ring
      _ = 0 := by rw [hz, mul_zero]
  rw [intervalIntegral_swap_rect hab (F := fun q p ↦ χ q ^ 2 * v q p * dAq q p)
      (show ContinuousOn (Function.uncurry fun q p ↦ χ q ^ 2 * v q p * dAq q p) _ from
        ((hχ2_cont.mul hcv).mul hcdAq).mono hsubR),
    hterm1,
    ← intervalIntegral_swap_rect hab
      (F := fun q p ↦ (2 * χ q * χ' q * v q p + χ q ^ 2 * vq q p) * dA q p)
      (show ContinuousOn (Function.uncurry fun q p ↦
        (2 * χ q * χ' q * v q p + χ q ^ 2 * vq q p) * dA q p) _ from
          ((((hχχ'_cont.mul hcv).add (hχ2_cont.mul hcvq)).mul hcdA).mono hsubR)),
    hterm2] at htotal_zero
  have htop_bound : (∫ q in a..b, χ q ^ 2 * v q 1 ^ 2) ≤
      laminarDispersionIntegral Ω s *
        ∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    have hc1 : ContinuousOn (fun q ↦ χ q ^ 2 * v q 1 ^ 2) (Icc a b) :=
      (hχ_cont.continuousOn.pow 2).mul ((hcv.comp (continuousOn_id.prodMk continuousOn_const)
        fun q _ ↦ ⟨mem_univ q, right_mem_Icc.mpr zero_le_one⟩).pow 2)
    have hc2 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1,
        χ q ^ 2 * vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3) (Icc a b) :=
      continuousOn_intervalIntegral_p
        (F := fun q p ↦ χ q ^ 2 * vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3)
        (show ContinuousOn (Function.uncurry fun q p ↦
          χ q ^ 2 * vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3) _ from
            ((hχ2_cont.mul (hcvp.pow 2)).div (hHp_strip.pow 3)
              fun _ hz ↦ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hz.2)) 3).ne').mono
              hsubR)
    refine intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable_of_Icc (μ := volume) hab)
      ((hc2.const_mul _).intervalIntegrable_of_Icc (μ := volume) hab) fun q _ ↦ ?_
    have hsq := sq_apply_one_le_dispersion_mul_energy hΩ hs (hv_slice q) (hbot_v q)
    have hderiv_eq : ∀ p ∈ Icc (0 : ℝ) 1, derivWithin (fun p' ↦ v q p') (Icc (0 : ℝ) 1) p =
        vp q p := fun p hp ↦ (hdv_p q p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
    have hcongr : (∫ p in (0 : ℝ)..1, derivWithin (fun p' ↦ v q p') (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile Ω s p ^ 3) =
        ∫ p in (0 : ℝ)..1, vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3 :=
      intervalIntegral.integral_congr fun p hp ↦ by
        rw [uIcc_of_le zero_le_one] at hp; rw [hderiv_eq p hp]
    rw [hcongr] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (χ q))
    have hpull : (∫ p in (0 : ℝ)..1, χ q ^ 2 * vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3) =
        χ q ^ 2 * ∫ p in (0 : ℝ)..1, vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpull]; linarith
  have hpt_alg : ∀ q ∈ Icc a b, ∀ p ∈ Icc (0 : ℝ) 1,
      (c₀ / 2) * (χ q ^ 2 * (vq q p ^ 2 + vp q p ^ 2)) ≤
        ((2 * χ q * χ' q * v q p + χ q ^ 2 * vq q p) * dA q p +
          χ q ^ 2 * vp q p * dB q p) -
        laminarDispersionIntegral Ω s * (χ q ^ 2 * vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3) +
        (9 * (4 / (c₀ * mH ^ 2) + 1)) * v q p ^ 2 +
        (1 + 1 / c₀) * (χ q ^ 2 * (g₁ q p ^ 2 + g₂ q p ^ 2)) := fun q _ p hp ↦ by
    rw [hdA_eq, hdB_eq]
    exact caccioppoli_pointwise_alg hmH hc₀ hdisp (hpmin p hp) (hpmax p hp)
      hc₀1 hc₀2 (hχ'_bd q)
  let F1 : ℝ → ℝ → ℝ := fun q p ↦ χ q ^ 2 * (vq q p ^ 2 + vp q p ^ 2)
  let F2 : ℝ → ℝ → ℝ := fun q p ↦ (2 * χ q * χ' q * v q p + χ q ^ 2 * vq q p) * dA q p
  let F3 : ℝ → ℝ → ℝ := fun q p ↦ χ q ^ 2 * vp q p * dB q p
  let F4 : ℝ → ℝ → ℝ := fun q p ↦ χ q ^ 2 * vp q p ^ 2 / laminarDerivProfile Ω s p ^ 3
  let F5 : ℝ → ℝ → ℝ := fun q p ↦ v q p ^ 2
  let F6 : ℝ → ℝ → ℝ := fun q p ↦ χ q ^ 2 * (g₁ q p ^ 2 + g₂ q p ^ 2)
  have hcF1 : ContinuousOn (Function.uncurry F1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    (hχ2_cont.mul ((hcvq.pow 2).add (hcvp.pow 2))).mono hsubR
  have hcF2 : ContinuousOn (Function.uncurry F2) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    ((((hχχ'_cont.mul hcv).add (hχ2_cont.mul hcvq)).mul hcdA)).mono hsubR
  have hcF3 : ContinuousOn (Function.uncurry F3) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    ((hχ2_cont.mul hcvp).mul hcdB).mono hsubR
  have hcF4 : ContinuousOn (Function.uncurry F4) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    ((hχ2_cont.mul (hcvp.pow 2)).div (hHp_strip.pow 3)
      fun _ hz ↦ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hz.2)) 3).ne').mono hsubR
  have hcF5 : ContinuousOn (Function.uncurry F5) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    (hcv.pow 2).mono hsubR
  have hcF6 : ContinuousOn (Function.uncurry F6) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    (hχ2_cont.mul ((hcg₁.pow 2).add (hcg₂.pow 2))).mono hsubR
  let Iint : (ℝ → ℝ → ℝ) → ℝ := fun F ↦ ∫ q in a..b, ∫ p in (0 : ℝ)..1, F q p
  have hint_le : (c₀ / 2) * Iint F1 ≤
      (Iint F2 + Iint F3) - laminarDispersionIntegral Ω s * Iint F4 +
      (9 * (4 / (c₀ * mH ^ 2) + 1)) * Iint F5 + (1 + 1 / c₀) * Iint F6 := by
    let c4 : ℝ := laminarDispersionIntegral Ω s
    let c5 : ℝ := 9 * (4 / (c₀ * mH ^ 2) + 1)
    let c6 : ℝ := 1 + 1 / c₀
    have hinner_le : ∀ q ∈ Icc a b,
        (c₀ / 2) * (∫ p in (0 : ℝ)..1, F1 q p) ≤
          (∫ p in (0 : ℝ)..1, F2 q p) + (∫ p in (0 : ℝ)..1, F3 q p) -
            c4 * (∫ p in (0 : ℝ)..1, F4 q p) +
            c5 * (∫ p in (0 : ℝ)..1, F5 q p) +
            c6 * (∫ p in (0 : ℝ)..1, F6 q p) := by
      intro q hq
      have hi : ∀ {F : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1) →
          IntervalIntegrable (fun p ↦ F q p) volume 0 1 := fun hF ↦
        (hF.comp (continuousOn_const.prodMk continuousOn_id)
          fun p hp ↦ ⟨hq, hp⟩).intervalIntegrable_of_Icc zero_le_one
      have hi1 := (hi hcF1).const_mul (c₀ / 2)
      have hiR := ((((hi hcF2).add (hi hcF3)).sub ((hi hcF4).const_mul c4)).add
        ((hi hcF5).const_mul c5)).add ((hi hcF6).const_mul c6)
      have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 hiR fun p hp ↦
        hpt_alg q hq p hp
      rw [intervalIntegral.integral_const_mul (c₀ / 2),
        intervalIntegral.integral_add ((((hi hcF2).add (hi hcF3)).sub
          ((hi hcF4).const_mul c4)).add ((hi hcF5).const_mul c5)) ((hi hcF6).const_mul c6),
        intervalIntegral.integral_add (((hi hcF2).add (hi hcF3)).sub ((hi hcF4).const_mul c4))
          ((hi hcF5).const_mul c5),
        intervalIntegral.integral_sub ((hi hcF2).add (hi hcF3)) ((hi hcF4).const_mul c4),
        intervalIntegral.integral_add (hi hcF2) (hi hcF3),
        intervalIntegral.integral_const_mul c4, intervalIntegral.integral_const_mul c5,
        intervalIntegral.integral_const_mul c6] at hmono
      exact hmono
    have ho : ∀ {F : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1) →
        IntervalIntegrable (fun q ↦ ∫ p in (0 : ℝ)..1, F q p) volume a b := fun hF ↦
      (continuousOn_intervalIntegral_p hF).intervalIntegrable_of_Icc hab
    have ho1 := (ho hcF1).const_mul (c₀ / 2)
    have hoR := ((((ho hcF2).add (ho hcF3)).sub ((ho hcF4).const_mul c4)).add
      ((ho hcF5).const_mul c5)).add ((ho hcF6).const_mul c6)
    have hmono := intervalIntegral.integral_mono_on hab ho1 hoR hinner_le
    rw [intervalIntegral.integral_const_mul (c₀ / 2),
      intervalIntegral.integral_add ((((ho hcF2).add (ho hcF3)).sub
        ((ho hcF4).const_mul c4)).add ((ho hcF5).const_mul c5)) ((ho hcF6).const_mul c6),
      intervalIntegral.integral_add (((ho hcF2).add (ho hcF3)).sub ((ho hcF4).const_mul c4))
        ((ho hcF5).const_mul c5),
      intervalIntegral.integral_sub ((ho hcF2).add (ho hcF3)) ((ho hcF4).const_mul c4),
      intervalIntegral.integral_add (ho hcF2) (ho hcF3),
      intervalIntegral.integral_const_mul c4, intervalIntegral.integral_const_mul c5,
      intervalIntegral.integral_const_mul c6] at hmono
    exact hmono
  have hF23_le : Iint F2 + Iint F3 ≤ laminarDispersionIntegral Ω s * Iint F4 := by
    dsimp only [Iint, F2, F3, F4]
    linarith [htotal_zero, htop_bound]
  have h5_nn : 0 ≤ Iint F5 := intervalIntegral.integral_nonneg hab fun _ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have h6_nn : 0 ≤ Iint F6 := intervalIntegral.integral_nonneg hab fun _ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hstep : (c₀ / 2) * Iint F1 ≤
      (9 * (4 / (c₀ * mH ^ 2) + 1)) * Iint F5 + (1 + 1 / c₀) * Iint F6 := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 / c₀)
  have hl : (2 / c₀) * ((c₀ / 2) * Iint F1) = Iint F1 := by field_simp [hc₀.ne']
  have hr : (2 / c₀) * ((9 * (4 / (c₀ * mH ^ 2) + 1)) * Iint F5 + (1 + 1 / c₀) * Iint F6) ≤
      C₀ * Iint F5 + C₀ * Iint F6 := by
    rw [hC₀]
    have hm1 : 9 * (4 / (c₀ * mH ^ 2) + 1) ≤ max (9 * (4 / (c₀ * mH ^ 2) + 1)) (1 + 1 / c₀) :=
      le_max_left _ _
    have hm2 : 1 + 1 / c₀ ≤ max (9 * (4 / (c₀ * mH ^ 2) + 1)) (1 + 1 / c₀) :=
      le_max_right _ _
    have hp1 := mul_le_mul_of_nonneg_right hm1 h5_nn
    have hp2 := mul_le_mul_of_nonneg_right hm2 h6_nn
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity : (0 : ℝ) ≤ 2 / c₀)
    linarith
  exact le_trans (by linarith) hr

/-- **Unified $D_\tau$ Caccioppoli $H^1 \to H^2$ estimate on the unit strip**:
in the supercritical regime $I(s) < 1$, there exists a constant $C_0 > 0$ depending only on
$(\Omega, s)$ such that every $u \in C^2(\overline{S})$ solving the forced divergence-form PDE
$\partial_q(u_q / H_p - G_1) + \partial_p(u_p / H_p^3 - G_2) = 0$ with $u(q, 0) = 0$ and
$(u_p / H_p^3 - G_2)|_{p=1} = u(q, 1)$ satisfies the weighted second-derivative estimate
$\iint \chi^2 (u_{qq}^2 + u_{qp}^2) \le C_0 \iint u_q^2 + C_0 \iint \chi^2 (G_{1,q}^2 + G_{2,q}^2)$
on $[q_0 - 1, q_0 + 2] \times [0, 1]$ with $\chi(q) = \mathrm{stripCutoff}(q - q_0)$. -/
theorem caccioppoli_divergence_strip {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hdisp : laminarDispersionIntegral Ω s < 1) :
    ∃ C₀ > 0, ∀ (u G₁ G₂ G₁q G₂q Aq Bp : ℝ → ℝ → ℝ),
      ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip →
      ContinuousOn (Function.uncurry G₁) closedUnitStrip →
      ContinuousOn (Function.uncurry G₂) closedUnitStrip →
      ContinuousOn (Function.uncurry G₁q) closedUnitStrip →
      ContinuousOn (Function.uncurry G₂q) closedUnitStrip →
      ContinuousOn (Function.uncurry Aq) closedUnitStrip →
      ContinuousOn (Function.uncurry Bp) closedUnitStrip →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ G₁ q' p) (G₁q q p) q) →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ G₂ q' p) (G₂q q p) q) →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun q' ↦ stripDerivQ u q' p / laminarDerivProfile Ω s p - G₁ q' p)
          (Aq q p) q) →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun p' ↦ stripDerivP u q p' / laminarDerivProfile Ω s p' ^ 3 - G₂ q p')
          (Bp q p) (Icc (0 : ℝ) 1) p) →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, Aq q p + Bp q p = 0) →
      (∀ q : ℝ, stripDerivP u q 1 / laminarDerivProfile Ω s 1 ^ 3 - G₂ q 1 = u q 1) →
      (∀ q : ℝ, u q 0 = 0) →
      ∀ q₀ : ℝ,
        (∫ q in (q₀ - 1)..(q₀ + 2), ∫ p in (0 : ℝ)..1,
            stripCutoff (q - q₀) ^ 2 * (stripDerivQQ u q p ^ 2 + stripDerivQP u q p ^ 2)) ≤
          C₀ * (∫ q in (q₀ - 1)..(q₀ + 2), ∫ p in (0 : ℝ)..1, stripDerivQ u q p ^ 2) +
          C₀ * (∫ q in (q₀ - 1)..(q₀ + 2), ∫ p in (0 : ℝ)..1,
            stripCutoff (q - q₀) ^ 2 * (G₁q q p ^ 2 + G₂q q p ^ 2)) := by
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let mH : ℝ := laminarDerivProfile Ω s pmin
  let MH : ℝ := laminarDerivProfile Ω s pmax
  have hmH_pos : 0 < mH := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  have hMH_pos : 0 < MH := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  let θ : ℝ := 1 - laminarDispersionIntegral Ω s
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  let c₀ : ℝ := min (1 / MH) (θ / MH ^ 3)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  let C₀ : ℝ := (2 / c₀) * max (9 * (4 / (c₀ * mH ^ 2) + 1)) (1 + 1 / c₀)
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 < 1 + 1 / c₀ := by positivity
    have h2 : 0 < max (9 * (4 / (c₀ * mH ^ 2) + 1)) (1 + 1 / c₀) :=
      lt_of_lt_of_le h1 (le_max_right _ _)
    positivity
  refine ⟨C₀, hC₀_pos, fun u G₁ G₂ G₁q G₂q Aq Bp hu hG₁ hG₂ hG₁q hG₂q hAq hBp
      hdG₁ hdG₂ hdA hdB hpde htop hbot q₀ ↦ ?_⟩
  set a := q₀ - 1
  set b := q₀ + 2
  have hba : b - a = 3 := by dsimp only [a, b]; ring
  have hab : a ≤ b := by linarith
  let χ : ℝ → ℝ := fun q ↦ stripCutoff (q - q₀)
  let χ' : ℝ → ℝ := fun q ↦ stripCutoffDeriv (q - q₀)
  have hχ_deriv : ∀ q : ℝ, HasDerivAt χ (χ' q) q := fun q ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - q₀) 1 q := (hasDerivAt_id' q).sub_const q₀
    refine ((hasDerivAt_stripCutoff (q - q₀)).scomp q hlin).congr_deriv ?_
    dsimp only [χ']; rw [smul_eq_mul, one_mul]
  have hχ_cont : Continuous χ := continuous_stripCutoff.comp (continuous_id.sub continuous_const)
  have hχ'_cont : Continuous χ' :=
    continuous_stripCutoffDeriv.comp (continuous_id.sub continuous_const)
  have hχ_a : χ a = 0 := stripCutoff_eq_zero_of_le (by dsimp only [a]; linarith)
  have hχ_b : χ b = 0 := stripCutoff_eq_zero_of_ge (by dsimp only [b]; linarith)
  have hχ'_bd : ∀ q : ℝ, |χ' q| ≤ 3 := fun q ↦ abs_stripCutoffDeriv_le (q - q₀)
  have hu1 := hu.of_le one_le_two
  have huq_cd1 := contDiffOn_stripDerivQ_of_contDiffOn_two hu
  have hup_cd1 := contDiffOn_stripDerivP_of_contDiffOn_two hu
  have hcu := hu.continuousOn
  have hcuq := continuousOn_stripDerivQ_of_contDiffOn_one hu1
  have hcup := continuousOn_stripDerivP_of_contDiffOn_one hu1
  have hcuqq := continuousOn_stripDerivQ_of_contDiffOn_one huq_cd1
  have hcuqp := continuousOn_stripDerivQ_of_contDiffOn_one hup_cd1
  have hHp_strip : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hHp_cont.comp continuousOn_snd fun _ hz ↦ hz.2
  let A : ℝ → ℝ → ℝ := fun q p ↦ stripDerivQ u q p / laminarDerivProfile Ω s p - G₁ q p
  let B : ℝ → ℝ → ℝ := fun q p ↦ stripDerivP u q p / laminarDerivProfile Ω s p ^ 3 - G₂ q p
  have hcA : ContinuousOn (Function.uncurry A) closedUnitStrip :=
    (hcuq.div hHp_strip
      fun _ hz ↦ (laminarDerivProfile_pos (hs.radicand_pos hz.2)).ne').sub hG₁
  have hcB : ContinuousOn (Function.uncurry B) closedUnitStrip :=
    (hcup.div (hHp_strip.pow 3)
      fun _ hz ↦ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hz.2)) 3).ne').sub hG₂
  have hdiff_ineq : ∀ τ : ℝ, 0 < τ →
      (∫ q in a..b, ∫ p in (0 : ℝ)..1,
          χ q ^ 2 * (((stripDerivQ u (q + τ) p - stripDerivQ u q p) / τ) ^ 2 +
            ((stripDerivP u (q + τ) p - stripDerivP u q p) / τ) ^ 2)) ≤
        C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1, ((u (q + τ) p - u q p) / τ) ^ 2) +
        C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
          χ q ^ 2 * (((G₁ (q + τ) p - G₁ q p) / τ) ^ 2 +
            ((G₂ (q + τ) p - G₂ q p) / τ) ^ 2)) := by
    intro τ hτ
    have hshift : ContinuousOn (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip :=
      (continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd
    have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    refine caccioppoli_h1_step (dA := fun q p ↦ (A (q + τ) p - A q p) / τ)
      (dB := fun q p ↦ (B (q + τ) p - B q p) / τ)
      (dAq := fun q p ↦ (Aq (q + τ) p - Aq q p) / τ)
      (dBp := fun q p ↦ (Bp (q + τ) p - Bp q p) / τ)
      hΩ hs hdisp hmH_pos hc₀_pos hab (fun p hp ↦ hpmin hp)
      (fun p hp ↦ hpmax hp) (min_le_left _ _) (min_le_right _ _) rfl
      hχ_deriv hχ_cont hχ'_cont hχ_a hχ_b hχ'_bd
      (((hcu.comp hshift hmaps).sub hcu).div_const τ)
      (((hcuq.comp hshift hmaps).sub hcuq).div_const τ)
      (((hcup.comp hshift hmaps).sub hcup).div_const τ)
      (((hG₁.comp hshift hmaps).sub hG₁).div_const τ)
      (((hG₂.comp hshift hmaps).sub hG₂).div_const τ)
      (((hcA.comp hshift hmaps).sub hcA).div_const τ)
      (((hcB.comp hshift hmaps).sub hcB).div_const τ)
      (((hAq.comp hshift hmaps).sub hAq).div_const τ)
      (((hBp.comp hshift hmaps).sub hBp).div_const τ)
      (fun q ↦ ContDiffOn.div (ContDiffOn.sub
        (contDiffOn_slice_p_of_contDiffOn_one hu1 (q + τ))
        (contDiffOn_slice_p_of_contDiffOn_one hu1 q)) contDiffOn_const fun _ _ ↦ hτ.ne')
      (fun q p ↦ by dsimp only [A]; ring)
      (fun q p ↦ by dsimp only [B]; ring)
      (fun q p hp ↦ by
        have h1 : HasDerivAt (fun q' ↦ u (q' + τ) p) (stripDerivQ u (q + τ) p) q := by
          refine ((hasDerivAt_q_of_contDiffOn_one hu1 hp (q := q + τ)).scomp q
            ((hasDerivAt_id' q).add_const τ)).congr_deriv ?_
          rw [smul_eq_mul, one_mul]
        have h2 := hasDerivAt_q_of_contDiffOn_one hu1 hp (q := q)
        exact (h1.fun_sub h2).div_const τ)
      (fun q p hp ↦ ((hasDerivWithinAt_p_of_contDiffOn_one hu1 hp (q := q + τ)).fun_sub
        (hasDerivWithinAt_p_of_contDiffOn_one hu1 hp (q := q))).div_const τ)
      (fun q p hp ↦ by
        have h1 : HasDerivAt (fun q' ↦ A (q' + τ) p) (Aq (q + τ) p) q := by
          refine ((hdA (q + τ) p hp).scomp q
            ((hasDerivAt_id' q).add_const τ)).congr_deriv ?_
          rw [smul_eq_mul, one_mul]
        have h2 : HasDerivAt (fun q' ↦ A q' p) (Aq q p) q := hdA q p hp
        exact (h1.fun_sub h2).div_const τ)
      (fun q p hp ↦ ((hdB (q + τ) p hp).fun_sub (hdB q p hp)).div_const τ)
      (fun q p hp ↦ by
        have h1 := hpde (q + τ) p hp
        have h2 := hpde q p hp
        calc (Aq (q + τ) p - Aq q p) / τ + (Bp (q + τ) p - Bp q p) / τ
            = ((Aq (q + τ) p + Bp (q + τ) p) - (Aq q p + Bp q p)) / τ := by ring
          _ = 0 := by rw [h1, h2, sub_self, zero_div])
      (fun q ↦ by dsimp only [B]; rw [htop (q + τ), htop q])
      (fun q ↦ by rw [hbot (q + τ), hbot q, sub_self, zero_div])
  have hsubR : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hχ2_c : ContinuousOn (fun q ↦ χ q ^ 2) (Icc a b) := hχ_cont.continuousOn.pow 2
  have ht_qq := tendsto_rect_diffQuot_sq hba (fun q ↦ χ q ^ 2) hχ2_c
    hcuq hcuqq (fun q p hp ↦ hasDerivAt_q_of_contDiffOn_one huq_cd1 hp)
  have ht_qp := tendsto_rect_diffQuot_sq hba (fun q ↦ χ q ^ 2) hχ2_c
    hcup hcuqp (fun q p hp ↦ hasDerivAt_q_of_contDiffOn_one hup_cd1 hp)
  have ht_uq := tendsto_rect_diffQuot_sq hba (fun _ ↦ (1 : ℝ)) continuousOn_const
    hcu hcuq (fun q p hp ↦ hasDerivAt_q_of_contDiffOn_one hu1 hp)
  have ht_G1 := tendsto_rect_diffQuot_sq hba (fun q ↦ χ q ^ 2) hχ2_c hG₁ hG₁q hdG₁
  have ht_G2 := tendsto_rect_diffQuot_sq hba (fun q ↦ χ q ^ 2) hχ2_c hG₂ hG₂q hdG₂
  have ht_lhs : Tendsto (fun n : ℕ ↦
      ∫ q in a..b, ∫ p in (0 : ℝ)..1,
        χ q ^ 2 * (((stripDerivQ u (q + 1 / ((n : ℝ) + 1)) p - stripDerivQ u q p) /
            (1 / ((n : ℝ) + 1))) ^ 2 +
          ((stripDerivP u (q + 1 / ((n : ℝ) + 1)) p - stripDerivP u q p) /
            (1 / ((n : ℝ) + 1))) ^ 2))
      atTop (𝓝 (∫ q in a..b, ∫ p in (0 : ℝ)..1,
        χ q ^ 2 * (stripDerivQQ u q p ^ 2 + stripDerivQP u q p ^ 2))) := by
    rw [split_rect_sq_sum hab (fun q ↦ χ q ^ 2) (stripDerivQQ u) (stripDerivQP u) hχ2_c
      (hcuqq.mono hsubR) (hcuqp.mono hsubR)]
    refine (ht_qq.add ht_qp).congr fun n ↦ ?_
    set τ : ℝ := 1 / ((n : ℝ) + 1)
    have hsh : ContinuousOn (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip :=
      (continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd
    have hmp : MapsTo (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    exact (split_rect_sq_sum hab (fun q ↦ χ q ^ 2)
      (fun q p ↦ (stripDerivQ u (q + τ) p - stripDerivQ u q p) / τ)
      (fun q p ↦ (stripDerivP u (q + τ) p - stripDerivP u q p) / τ) hχ2_c
      ((((hcuq.comp hsh hmp).sub hcuq).div_const τ).mono hsubR)
      ((((hcup.comp hsh hmp).sub hcup).div_const τ).mono hsubR)).symm
  have ht_rhs : Tendsto (fun n : ℕ ↦
      C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
          ((u (q + 1 / ((n : ℝ) + 1)) p - u q p) / (1 / ((n : ℝ) + 1))) ^ 2) +
      C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
        χ q ^ 2 * (((G₁ (q + 1 / ((n : ℝ) + 1)) p - G₁ q p) / (1 / ((n : ℝ) + 1))) ^ 2 +
          ((G₂ (q + 1 / ((n : ℝ) + 1)) p - G₂ q p) / (1 / ((n : ℝ) + 1))) ^ 2)))
      atTop (𝓝 (C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1, stripDerivQ u q p ^ 2) +
        C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
          χ q ^ 2 * (G₁q q p ^ 2 + G₂q q p ^ 2)))) := by
    rw [split_rect_sq_sum hab (fun q ↦ χ q ^ 2) G₁q G₂q hχ2_c (hG₁q.mono hsubR) (hG₂q.mono hsubR)]
    have h1 : Tendsto (fun n : ℕ ↦
        C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
          ((u (q + 1 / ((n : ℝ) + 1)) p - u q p) / (1 / ((n : ℝ) + 1))) ^ 2))
        atTop (𝓝 (C₀ * ∫ q in a..b, ∫ p in (0 : ℝ)..1, stripDerivQ u q p ^ 2)) := by
      simpa only [one_mul] using ht_uq.const_mul C₀
    have h2 : Tendsto (fun n : ℕ ↦
        C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
          χ q ^ 2 * (((G₁ (q + 1 / ((n : ℝ) + 1)) p - G₁ q p) / (1 / ((n : ℝ) + 1))) ^ 2 +
            ((G₂ (q + 1 / ((n : ℝ) + 1)) p - G₂ q p) / (1 / ((n : ℝ) + 1))) ^ 2)))
        atTop (𝓝 (C₀ * ((∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * G₁q q p ^ 2) +
          (∫ q in a..b, ∫ p in (0 : ℝ)..1, χ q ^ 2 * G₂q q p ^ 2)))) := by
      refine ((ht_G1.add ht_G2).const_mul C₀).congr fun n ↦ ?_
      set τ : ℝ := 1 / ((n : ℝ) + 1)
      have hsh : ContinuousOn (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip :=
        (continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd
      have hmp : MapsTo (fun z : ℝ × ℝ ↦ (z.1 + τ, z.2)) closedUnitStrip closedUnitStrip :=
        fun _ hz ↦ ⟨mem_univ _, hz.2⟩
      rw [split_rect_sq_sum hab (fun q ↦ χ q ^ 2)
        (fun q p ↦ (G₁ (q + τ) p - G₁ q p) / τ)
        (fun q p ↦ (G₂ (q + τ) p - G₂ q p) / τ) hχ2_c
        ((((hG₁.comp hsh hmp).sub hG₁).div_const τ).mono hsubR)
        ((((hG₂.comp hsh hmp).sub hG₂).div_const τ).mono hsubR)]
    exact h1.add h2
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
    (Eventually.of_forall fun n ↦ hdiff_ineq (1 / ((n : ℝ) + 1)) (by positivity))

end CaccioppoliEstimate

end WaterWave
