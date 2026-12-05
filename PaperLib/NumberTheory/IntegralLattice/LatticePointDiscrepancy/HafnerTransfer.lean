module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hafner's Borel-Mean Omega-Transfer Principle

Hafner's Borel-mean $\Omega_-$-transfer principle for polynomially bounded functions
$P : \mathbb{R} \to \mathbb{R}$ and the triple-logarithm weight
$\omega_{\alpha,\beta,\gamma}(w) = (\log w)^\alpha (\log_2 w)^\beta (\log_3 w)^{-\gamma}$ with
cutoff at $e^{e^e} + 1$.

## Main declarations

- **Borel means**: `PaperLib.AnalyticNumberTheory.borelMean`,
  `PaperLib.AnalyticNumberTheory.borelMean_const`,
  `PaperLib.AnalyticNumberTheory.borelMean_mono_le`,
  `PaperLib.AnalyticNumberTheory.integrableOn_gammaWeight_mul_of_rpow_bound`.
- **Triple-log weight & cutoff**: `PaperLib.AnalyticNumberTheory.tripleLogThreshold`,
  `PaperLib.AnalyticNumberTheory.tripleLogOmegaWeight`,
  `PaperLib.AnalyticNumberTheory.tripleLogOmegaWeight_mul_le`,
  `PaperLib.AnalyticNumberTheory.tripleLogOmegaCutoff`.
- **Transfer principle**: `PaperLib.AnalyticNumberTheory.exists_borelMean_tripleLogOmegaCutoff_le`,
  `PaperLib.AnalyticNumberTheory.omegaNeg_of_borelMean_omegaNeg`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.AnalyticNumberTheory

/-! ### 1. Borel Means and Gamma-Weighted Integrability -/

/-- Normalized Borel mean $\Gamma(k + 1)^{-1} \int_0^\infty e^{-u} u^k P(X u)\,\mathrm{d}u$. -/
noncomputable def borelMean (P : ℝ → ℝ) (X k : ℝ) : ℝ :=
  (Real.Gamma (k + 1))⁻¹ * ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * P (X * u)

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.borelMean`. -/
theorem borelMean_def (P : ℝ → ℝ) (X k : ℝ) :
    borelMean P X k =
      (Real.Gamma (k + 1))⁻¹ * ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * P (X * u) := by rfl

/-- Negation pulls out of `PaperLib.AnalyticNumberTheory.borelMean`. -/
@[simp]
theorem borelMean_neg (P : ℝ → ℝ) (X k : ℝ) :
    borelMean (fun w ↦ -P w) X k = -borelMean P X k := by
  simp only [borelMean_def, mul_neg, MeasureTheory.integral_neg]

/-- Scalar multiplication pulls out of `PaperLib.AnalyticNumberTheory.borelMean`. -/
theorem borelMean_const_mul (c : ℝ) (P : ℝ → ℝ) (X k : ℝ) :
    borelMean (fun w ↦ c * P w) X k = c * borelMean P X k := by
  simp only [borelMean_def]
  rw [show (fun u : ℝ ↦ Real.exp (-u) * u ^ k * (c * P (X * u))) =
      fun u ↦ c * (Real.exp (-u) * u ^ k * P (X * u)) by ext u; ring,
    MeasureTheory.integral_const_mul]; ring

/-- Additivity of `PaperLib.AnalyticNumberTheory.borelMean` for integrable inputs. -/
theorem borelMean_add {P Q : ℝ → ℝ} {X k : ℝ}
    (hP : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ k * P (X * u)) (Set.Ioi 0))
    (hQ : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ k * Q (X * u)) (Set.Ioi 0)) :
    borelMean (fun w ↦ P w + Q w) X k = borelMean P X k + borelMean Q X k := by
  simp only [borelMean_def, mul_add]; rw [MeasureTheory.integral_add hP hQ, mul_add]

/-- The Borel mean of a constant function equals that constant whenever `0 < k`. -/
@[simp]
theorem borelMean_const {C X k : ℝ} (hk : 0 < k) : borelMean (fun _ ↦ C) X k = C := by
  have hk1 : 0 < k + 1 := by linarith
  have hG : Real.Gamma (k + 1) = ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k := by
    simpa [add_sub_cancel_right] using Real.Gamma_eq_integral hk1
  rw [borelMean_def, MeasureTheory.integral_mul_const, ← hG,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hk1).ne']

/-- Non-vacuity normalization witness: the Borel mean of `1` is `1`. -/
theorem borelMean_const_one {X k : ℝ} (hk : 0 < k) : borelMean (fun _ ↦ (1 : ℝ)) X k = 1 :=
  borelMean_const hk

/-- Monotonicity of `PaperLib.AnalyticNumberTheory.borelMean` under pointwise inequalities on
`[0, ∞)`. -/
theorem borelMean_mono_le {P Q : ℝ → ℝ} {X k : ℝ} (hk : 0 < k) (hX : 0 < X)
    (hP : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ k * P (X * u)) (Set.Ioi 0))
    (hQ : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ k * Q (X * u)) (Set.Ioi 0))
    (hle : ∀ w ≥ 0, P w ≤ Q w) : borelMean P X k ≤ borelMean Q X k := by
  rw [borelMean_def, borelMean_def]
  exact mul_le_mul_of_nonneg_left
    (MeasureTheory.setIntegral_mono_on hP hQ measurableSet_Ioi fun u hu ↦
      mul_le_mul_of_nonneg_left (hle (X * u) (mul_nonneg hX.le hu.le))
        (mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu.le k)))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)

private theorem aemeas_comp_mul_of_Ici {P : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hmeas : MeasureTheory.AEStronglyMeasurable P (MeasureTheory.volume.restrict (Set.Ici 0))) :
    MeasureTheory.AEStronglyMeasurable (fun u ↦ P (X * u))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
  hmeas.comp_quasiMeasurePreserving (by
    simpa only [smul_eq_mul] using (MeasureTheory.Measure.quasiMeasurePreserving_smul
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) hX.ne').restrict (t := Set.Ici 0)
      fun u (hu : u ∈ Set.Ioi 0) ↦ mul_nonneg hX.le hu.le)

/-- Integrability of `exp (-u) * u ^ k * P (X * u)` on `(0, ∞)` under `O(1 + w ^ (3 / 2))`. -/
theorem integrableOn_gammaWeight_mul_of_rpow_bound {P : ℝ → ℝ} {C₀ X k : ℝ}
    (hk : 0 < k) (hX : 0 < X)
    (hmeas : MeasureTheory.AEStronglyMeasurable P (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hbound : ∀ w ≥ 0, |P w| ≤ C₀ * (1 + w ^ (3 / 2 : ℝ))) :
    MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ k * P (X * u)) (Set.Ioi 0) := by
  have h0 : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := k + 1) (by linarith)
  have h1 : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (k + 3 / 2)) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (s := k + 3 / 2 + 1) (by linarith)
  refine ((h0.const_mul C₀).add (h1.const_mul (C₀ * X ^ (3 / 2 : ℝ)))).mono'
    (((Real.measurable_exp.comp measurable_neg).mul (measurable_id.pow_const k))
      |>.aestronglyMeasurable.mul (aemeas_comp_mul_of_Ici hX hmeas)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hwt : 0 ≤ Real.exp (-u) * u ^ k :=
    mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu.le k)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt]
  calc Real.exp (-u) * u ^ k * |P (X * u)|
      ≤ Real.exp (-u) * u ^ k * (C₀ * (1 + (X * u) ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbound (X * u) (mul_nonneg hX.le hu.le)) hwt
    _ = C₀ * (Real.exp (-u) * u ^ k) +
          C₀ * X ^ (3 / 2 : ℝ) * (Real.exp (-u) * u ^ (k + 3 / 2)) := by
        rw [Real.mul_rpow hX.le hu.le, Real.rpow_add hu]; ring

/-! ### 2. Triple-Logarithm Threshold, Omega Weight, and Cutoff -/

/-- Threshold $e^{e^e} + 1$ ensuring $w$, $\log w$, $\log\log w$, and $\log_3 w$ exceed $1$. -/
noncomputable def tripleLogThreshold : ℝ := Real.exp (Real.exp (Real.exp 1)) + 1

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.tripleLogThreshold`. -/
theorem tripleLogThreshold_def :
    tripleLogThreshold = Real.exp (Real.exp (Real.exp 1)) + 1 := by rfl

/-- Strict lower bound $e^{e^e} < \mathrm{tripleLogThreshold}$. -/
theorem tripleLogThreshold_gt : Real.exp (Real.exp (Real.exp 1)) < tripleLogThreshold := by
  rw [tripleLogThreshold_def]; linarith

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]

private theorem four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  nlinarith [two_lt_exp_one]

private theorem four_lt_exp_exp_one : (4 : ℝ) < Real.exp (Real.exp 1) :=
  four_lt_exp_two.trans (Real.exp_lt_exp.mpr two_lt_exp_one)

private theorem sixteen_lt_exp_exp_exp_one : (16 : ℝ) < Real.exp (Real.exp (Real.exp 1)) := by
  have h4 : (16 : ℝ) < Real.exp 4 := by
    rw [show Real.exp 4 = (Real.exp 2) ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
    nlinarith [four_lt_exp_two]
  exact h4.trans (Real.exp_lt_exp.mpr four_lt_exp_exp_one)

/-- Elementary lower bound $16 < \mathrm{tripleLogThreshold}$. -/
theorem sixteen_lt_tripleLogThreshold : (16 : ℝ) < tripleLogThreshold :=
  sixteen_lt_exp_exp_exp_one.trans tripleLogThreshold_gt

/-- Lower bound $1 < \mathrm{tripleLogThreshold}$. -/
theorem one_lt_tripleLogThreshold : 1 < tripleLogThreshold := by
  linarith [sixteen_lt_tripleLogThreshold]

/-- Positivity $0 < \mathrm{tripleLogThreshold}$. -/
theorem tripleLogThreshold_pos : 0 < tripleLogThreshold := by
  linarith [sixteen_lt_tripleLogThreshold]

private theorem exp_exp_one_lt_log_of_ge {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    Real.exp (Real.exp 1) < Real.log w := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (tripleLogThreshold_gt.trans_le hw)

private theorem exp_one_lt_log_log_of_ge {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    Real.exp 1 < Real.log (Real.log w) := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (exp_exp_one_lt_log_of_ge hw)

/-- For `w ≥ tripleLogThreshold`, `1 < Real.log w`. -/
theorem one_lt_log_of_ge_tripleLogThreshold {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    1 < Real.log w := by linarith [exp_exp_one_lt_log_of_ge hw, four_lt_exp_exp_one]

/-- For `w ≥ tripleLogThreshold`, `0 < Real.log w`. -/
theorem log_pos_of_ge_tripleLogThreshold {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    0 < Real.log w := by linarith [one_lt_log_of_ge_tripleLogThreshold hw]

/-- For `w ≥ tripleLogThreshold`, `1 < Real.log (Real.log w)`. -/
theorem one_lt_log_log_of_ge_tripleLogThreshold {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    1 < Real.log (Real.log w) := by linarith [exp_one_lt_log_log_of_ge hw, two_lt_exp_one]

/-- For `w ≥ tripleLogThreshold`, `0 < Real.log (Real.log w)`. -/
theorem log_log_pos_of_ge_tripleLogThreshold {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    0 < Real.log (Real.log w) := by linarith [one_lt_log_log_of_ge_tripleLogThreshold hw]

/-- For `w ≥ tripleLogThreshold`, `1 < Real.log (Real.log (Real.log w))`. -/
theorem one_lt_log_log_log_of_ge_tripleLogThreshold {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    1 < Real.log (Real.log (Real.log w)) := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (exp_one_lt_log_log_of_ge hw)

/-- For `w ≥ tripleLogThreshold`, `0 < Real.log (Real.log (Real.log w))`. -/
theorem log_log_log_pos_of_ge_tripleLogThreshold {w : ℝ} (hw : tripleLogThreshold ≤ w) :
    0 < Real.log (Real.log (Real.log w)) := by
  linarith [one_lt_log_log_log_of_ge_tripleLogThreshold hw]

/-- Triple-logarithm $\Omega$-weight $(\log w)^\alpha (\log_2 w)^\beta (\log_3 w)^{-\gamma}$. -/
noncomputable def tripleLogOmegaWeight (α β γ w : ℝ) : ℝ :=
  Real.log w ^ α * Real.log (Real.log w) ^ β * Real.log (Real.log (Real.log w)) ^ (-γ)

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.tripleLogOmegaWeight`. -/
theorem tripleLogOmegaWeight_def (α β γ w : ℝ) :
    tripleLogOmegaWeight α β γ w =
      Real.log w ^ α * Real.log (Real.log w) ^ β *
        Real.log (Real.log (Real.log w)) ^ (-γ) := by rfl

/-- Strict positivity of `tripleLogOmegaWeight` whenever `exp (exp 1) < w`. -/
theorem tripleLogOmegaWeight_pos {α β γ w : ℝ} (hw : Real.exp (Real.exp 1) < w) :
    0 < tripleLogOmegaWeight α β γ w := by
  have h1 : Real.exp 1 < Real.log w := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hw
  have h2 : 1 < Real.log (Real.log w) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  rw [tripleLogOmegaWeight_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [two_lt_exp_one]) α)
    (Real.rpow_pos_of_pos (by linarith) β)) (Real.rpow_pos_of_pos (Real.log_pos h2) (-γ))

/-- Non-vacuity witness: `0 < tripleLogOmegaWeight α β γ w` for `w ≥ tripleLogThreshold`. -/
theorem tripleLogOmegaWeight_pos_of_ge {α β γ w : ℝ} (hw : tripleLogThreshold ≤ w) :
    0 < tripleLogOmegaWeight α β γ w :=
  tripleLogOmegaWeight_pos ((Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr
    (by linarith [two_lt_exp_one]))).trans (tripleLogThreshold_gt.trans_le hw))

/-- Monotonicity of `tripleLogOmegaWeight` on `[tripleLogThreshold, ∞)` for `α, β ≥ 0, γ ≤ 0`. -/
theorem tripleLogOmegaWeight_mono_of_nonpos {α β γ w₁ w₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ ≤ 0) (hw₁ : tripleLogThreshold ≤ w₁) (hle : w₁ ≤ w₂) :
    tripleLogOmegaWeight α β γ w₁ ≤ tripleLogOmegaWeight α β γ w₂ := by
  have hl1p := log_pos_of_ge_tripleLogThreshold hw₁
  have hl2p := log_log_pos_of_ge_tripleLogThreshold hw₁
  have hl3p := log_log_log_pos_of_ge_tripleLogThreshold hw₁
  have hl1 := Real.log_le_log (tripleLogThreshold_pos.trans_le hw₁) hle
  have hl2 := Real.log_le_log hl1p hl1; have hl3 := Real.log_le_log hl2p hl2
  rw [tripleLogOmegaWeight_def, tripleLogOmegaWeight_def]
  exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow hl1p.le hl1 hα) (Real.rpow_le_rpow hl2p.le hl2 hβ)
    (Real.rpow_nonneg hl2p.le _) (Real.rpow_nonneg (hl1p.le.trans hl1) _))
    (Real.rpow_le_rpow hl3p.le hl3 (neg_nonneg.mpr hγ)) (Real.rpow_nonneg hl3p.le _)
    (mul_nonneg (Real.rpow_nonneg (hl1p.le.trans hl1) _) (Real.rpow_nonneg (hl2p.le.trans hl2) _))

/-- Uniform upper comparability of `tripleLogOmegaWeight` on `[t, t ^ 3]` for all `γ ∈ ℝ`. -/
theorem tripleLogOmegaWeight_le_of_mem_Icc {α β γ t w : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : tripleLogThreshold ≤ t) (hw : w ∈ Set.Icc t (t ^ 3)) :
    tripleLogOmegaWeight α β γ w ≤
      (3 : ℝ) ^ α * (2 : ℝ) ^ β * max 1 ((2 : ℝ) ^ (-γ)) * tripleLogOmegaWeight α β γ t := by
  have htpos := tripleLogThreshold_pos.trans_le ht; have hwge := ht.trans hw.1
  have hl1t := log_pos_of_ge_tripleLogThreshold ht
  have hl2t := one_lt_log_log_of_ge_tripleLogThreshold ht
  have hl3t := one_lt_log_log_log_of_ge_tripleLogThreshold ht
  have hl1w : Real.log w ≤ 3 * Real.log t := by
    simpa [Real.log_pow] using Real.log_le_log (htpos.trans_le hw.1) hw.2
  have hl2w : Real.log (Real.log w) ≤ 2 * Real.log (Real.log t) := by
    have h3 : Real.log 3 < Real.exp 1 := by
      simpa [Real.log_exp] using
        Real.log_lt_log (by norm_num) (lt_trans (by norm_num) four_lt_exp_exp_one)
    have hlog3 := h3.trans (exp_one_lt_log_log_of_ge ht)
    calc Real.log (Real.log w) ≤ Real.log (3 * Real.log t) :=
          Real.log_le_log (log_pos_of_ge_tripleLogThreshold hwge) hl1w
      _ = Real.log 3 + Real.log (Real.log t) := Real.log_mul (by norm_num) hl1t.ne'
      _ ≤ 2 * Real.log (Real.log t) := by linarith
  have hl3w_lo : Real.log (Real.log (Real.log t)) ≤ Real.log (Real.log (Real.log w)) :=
    Real.log_le_log (by linarith) (Real.log_le_log hl1t (Real.log_le_log htpos hw.1))
  have hl3w_hi : Real.log (Real.log (Real.log w)) ≤ 2 * Real.log (Real.log (Real.log t)) := by
    have hlog2 : Real.log 2 < 1 := by
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) two_lt_exp_one
    calc Real.log (Real.log (Real.log w)) ≤ Real.log (2 * Real.log (Real.log t)) :=
          Real.log_le_log (log_log_pos_of_ge_tripleLogThreshold hwge) hl2w
      _ = Real.log 2 + Real.log (Real.log (Real.log t)) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log (Real.log (Real.log t)) := by linarith
  have hp1 : Real.log w ^ α ≤ (3 : ℝ) ^ α * Real.log t ^ α := by
    rw [← Real.mul_rpow (by norm_num) hl1t.le]
    exact Real.rpow_le_rpow (log_pos_of_ge_tripleLogThreshold hwge).le hl1w hα
  have hp2 : Real.log (Real.log w) ^ β ≤ (2 : ℝ) ^ β * Real.log (Real.log t) ^ β := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (log_log_pos_of_ge_tripleLogThreshold hwge).le hl2w hβ
  have h3t0 : 0 ≤ Real.log (Real.log (Real.log t)) ^ (-γ) := Real.rpow_nonneg (by linarith) _
  have hp3 : Real.log (Real.log (Real.log w)) ^ (-γ) ≤
      max 1 ((2 : ℝ) ^ (-γ)) * Real.log (Real.log (Real.log t)) ^ (-γ) := by
    by_cases hγ : 0 ≤ γ
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hl3w_lo (neg_nonpos.mpr hγ)).trans
        (le_mul_of_one_le_left h3t0 (le_max_left _ _))
    · have hle := Real.rpow_le_rpow (log_log_log_pos_of_ge_tripleLogThreshold hwge).le
        hl3w_hi (by linarith : 0 ≤ -γ)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h3t0)
  rw [tripleLogOmegaWeight_def, tripleLogOmegaWeight_def]
  have h12 := mul_le_mul hp1 hp2 (Real.rpow_nonneg (log_log_pos_of_ge_tripleLogThreshold hwge).le _)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hl1t.le _))
  exact (mul_le_mul h12 hp3 (Real.rpow_nonneg (log_log_log_pos_of_ge_tripleLogThreshold hwge).le _)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hl1t.le _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _)))).trans_eq
    (by ring)

/-- Scale comparison for `tripleLogOmegaWeight` at `8 * t ^ 2` for `t ≥ tripleLogThreshold`. -/
theorem tripleLogOmegaWeight_mul_le {α β γ t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ht : tripleLogThreshold ≤ t) :
    tripleLogOmegaWeight α β γ (8 * t ^ 2) ≤
      (3 : ℝ) ^ α * (2 : ℝ) ^ β * max 1 ((2 : ℝ) ^ (-γ)) * tripleLogOmegaWeight α β γ t := by
  have ht16 : (16 : ℝ) < t := sixteen_lt_tripleLogThreshold.trans_le ht
  exact tripleLogOmegaWeight_le_of_mem_Icc hα hβ ht ⟨by nlinarith, by nlinarith [sq_nonneg t]⟩

/-- Thresholded weight agreeing with `tripleLogOmegaWeight` for `w ≥ tripleLogThreshold`. -/
noncomputable def tripleLogOmegaCutoff (α β γ w : ℝ) : ℝ :=
  tripleLogOmegaWeight α β γ (max w tripleLogThreshold)

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.tripleLogOmegaCutoff`. -/
theorem tripleLogOmegaCutoff_def (α β γ w : ℝ) :
    tripleLogOmegaCutoff α β γ w =
      tripleLogOmegaWeight α β γ (max w tripleLogThreshold) := by rfl

/-- Strict positivity of `PaperLib.AnalyticNumberTheory.tripleLogOmegaCutoff` on `ℝ`. -/
theorem tripleLogOmegaCutoff_pos (α β γ w : ℝ) : 0 < tripleLogOmegaCutoff α β γ w :=
  tripleLogOmegaWeight_pos_of_ge (le_max_right w tripleLogThreshold)

/-- Nonnegativity of `PaperLib.AnalyticNumberTheory.tripleLogOmegaCutoff` on `ℝ`. -/
theorem tripleLogOmegaCutoff_nonneg (α β γ w : ℝ) : 0 ≤ tripleLogOmegaCutoff α β γ w :=
  (tripleLogOmegaCutoff_pos α β γ w).le

/-- Agreement of `tripleLogOmegaCutoff` and `tripleLogOmegaWeight` on `[tripleLogThreshold, ∞)`. -/
@[simp, grind =]
theorem tripleLogOmegaCutoff_eq_of_ge {α β γ w : ℝ} (hw : tripleLogThreshold ≤ w) :
    tripleLogOmegaCutoff α β γ w = tripleLogOmegaWeight α β γ w := by
  rw [tripleLogOmegaCutoff_def, max_eq_left hw]

/-- Continuity of `PaperLib.AnalyticNumberTheory.tripleLogOmegaCutoff` on `ℝ`. -/
theorem continuous_tripleLogOmegaCutoff (α β γ : ℝ) : Continuous (tripleLogOmegaCutoff α β γ) := by
  rw [show tripleLogOmegaCutoff α β γ = fun w ↦ Real.log (max w tripleLogThreshold) ^ α *
      Real.log (Real.log (max w tripleLogThreshold)) ^ β *
      Real.log (Real.log (Real.log (max w tripleLogThreshold))) ^ (-γ) by
    ext w; rw [tripleLogOmegaCutoff_def, tripleLogOmegaWeight_def]]
  have hm : Continuous (fun w : ℝ ↦ max w tripleLogThreshold) := continuous_id.max continuous_const
  have hl1 := hm.log fun w ↦ (tripleLogThreshold_pos.trans_le (le_max_right w _)).ne'
  have hl2 := hl1.log fun w ↦ (log_pos_of_ge_tripleLogThreshold (le_max_right w _)).ne'
  have hl3 := hl2.log fun w ↦ (log_log_pos_of_ge_tripleLogThreshold (le_max_right w _)).ne'
  exact ((hl1.rpow_const fun w ↦
      Or.inl (log_pos_of_ge_tripleLogThreshold (le_max_right w _)).ne').mul
    (hl2.rpow_const fun w ↦
      Or.inl (log_log_pos_of_ge_tripleLogThreshold (le_max_right w _)).ne')).mul
    (hl3.rpow_const fun w ↦
      Or.inl (log_log_log_pos_of_ge_tripleLogThreshold (le_max_right w _)).ne')

/-! ### 3. Borel-Mean Upper Bound for the Triple-Log Omega Cutoff -/

private theorem pow_mul_exp_neg_le_gamma_add_one {k : ℝ} (hk : 0 < k) :
    k ^ k * Real.exp (-k) ≤ Real.Gamma (k + 1) := by
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := k + 1) (by linarith)
  have h1 : k ^ k * Real.exp (-k) ≤ ∫ u in Set.Ioi k, Real.exp (-u) * u ^ k := by
    calc k ^ k * Real.exp (-k) = ∫ u in Set.Ioi k, k ^ k * Real.exp (-u) := by
          rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi k]
      _ ≤ ∫ u in Set.Ioi k, Real.exp (-u) * u ^ k :=
          MeasureTheory.setIntegral_mono_on ((integrableOn_exp_neg_Ioi k).const_mul _)
            (hint.mono_set (Set.Ioi_subset_Ioi hk.le)) measurableSet_Ioi fun u hu ↦ by
              nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk.le hu.le hk.le)
                (Real.exp_pos (-u)).le]
  have h2 : ∫ u in Set.Ioi k, Real.exp (-u) * u ^ k ≤ Real.Gamma (k + 1) := by
    rw [show Real.Gamma (k + 1) = ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k by
      simpa [add_sub_cancel_right] using Real.Gamma_eq_integral (by linarith : 0 < k + 1)]
    refine MeasureTheory.setIntegral_mono_set hint ?_
      (Eventually.of_forall (Set.Ioi_subset_Ioi hk.le))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu.le k)
  exact h1.trans h2

private theorem gammaWeight_mul_exp_tail_le {k u a b : ℝ} (hk : 0 < k) (hu : 0 < u)
    (hlog : Real.log (u / k * Real.exp (1 - a * (u / k))) ≤ -b) :
    (Real.Gamma (k + 1))⁻¹ * (Real.exp (-(a * u)) * u ^ k) ≤ Real.exp (-b * k) := by
  have hx0 : 0 < u / k := div_pos hu hk
  have hbase : u / k * Real.exp (1 - a * (u / k)) ≤ Real.exp (-b) := by
    simpa [Real.exp_log (mul_pos hx0 (Real.exp_pos _))] using Real.exp_le_exp.mpr hlog
  have hpow := Real.rpow_le_rpow (mul_pos hx0 (Real.exp_pos _)).le hbase hk.le
  have hlhs : (u / k * Real.exp (1 - a * (u / k))) ^ k =
      (Real.exp (-(a * u)) * u ^ k) / (k ^ k * Real.exp (-k)) := by
    rw [Real.mul_rpow hx0.le (Real.exp_pos _).le, Real.div_rpow hu.le hk.le, ← Real.exp_mul,
      show (1 - a * (u / k)) * k = k - a * u by field_simp [hk.ne'],
      Real.exp_sub, Real.exp_neg k, Real.exp_neg (a * u)]
    have hkk : k ^ k ≠ 0 := (Real.rpow_pos_of_pos hk k).ne'
    field_simp [(Real.exp_pos k).ne', (Real.exp_pos (a * u)).ne', hkk]
  rw [hlhs, show Real.exp (-b) ^ k = Real.exp (-b * k) by rw [← Real.exp_mul]] at hpow
  have hprod := (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hk k) (Real.exp_pos (-k)))).mp hpow
  exact (inv_mul_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))).mpr (by
    linarith [hprod.trans (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_gamma_add_one hk)
      (Real.exp_pos _).le)])

private theorem gammaWeight_le_left_tail {k u : ℝ} (hk : 0 < k) (hu0 : 0 < u) (huk : u ≤ k / 2) :
    (Real.Gamma (k + 1))⁻¹ * (Real.exp (-u) * u ^ k) ≤ Real.exp (-k / 6) := by
  have hx0 : 0 < u / k := div_pos hu0 hk
  have hx1 : u / k ≤ 1 / 2 := (div_le_iff₀ hk).mpr (by linarith)
  have hlog : Real.log (u / k * Real.exp (1 - 1 * (u / k))) ≤ -(1 / 6) := by
    have h2x := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (u / k))
    rw [Real.log_mul (by norm_num) hx0.ne'] at h2x
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [one_mul, Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
  have h := gammaWeight_mul_exp_tail_le hk hu0 hlog
  rwa [one_mul, show -(1 / 6 : ℝ) * k = -k / 6 by ring] at h

private theorem gammaWeight_mul_exp_half_le_right_tail {k u : ℝ} (hk : 0 < k) (huk : 8 * k ≤ u) :
    (Real.Gamma (k + 1))⁻¹ * (Real.exp (-u / 2) * u ^ k) ≤ Real.exp (-k / 2) := by
  have hu0 : 0 < u := by linarith
  have hy8 : 8 ≤ u / k := (le_div_iff₀ hk).mpr (by linarith)
  have hlog4 : Real.log 4 < 3 / 2 := by
    have h4sq : (4 : ℝ) ^ 2 < Real.exp 3 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [pow_pos (Real.exp_pos 1) 2]
    linarith [show 2 * Real.log 4 < 3 by
      simpa [Real.log_pow, Real.log_exp] using Real.log_lt_log (by norm_num) h4sq]
  have hlog : Real.log (u / k * Real.exp (1 - (1 / 2) * (u / k))) ≤ -(1 / 2) := by
    have h4y := Real.log_le_sub_one_of_pos (by positivity : 0 < u / k / 4)
    have hmul : Real.log (u / k) = Real.log 4 + Real.log (u / k / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hmul]; linarith
  have h := gammaWeight_mul_exp_tail_le hk hu0 hlog
  rwa [show -(1 / 2 * u) = -u / 2 by ring, show -(1 / 2 : ℝ) * k = -k / 2 by ring] at h

private theorem log_le_inv_mul_rpow {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    Real.log u ≤ r⁻¹ * u ^ r := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu r)
  rw [Real.log_rpow hu] at h1; exact (le_inv_mul_iff₀ hr).mpr (by linarith)

private theorem one_add_le_two_mul_rpow_three_halves {w : ℝ} (hw : 0 ≤ w) :
    1 + w ≤ 2 * (1 + w ^ (3 / 2 : ℝ)) := by
  rcases le_or_gt w 1 with hw1 | hw1
  · linarith [Real.rpow_nonneg hw (3 / 2 : ℝ)]
  · linarith [show w ≤ w ^ (3 / 2 : ℝ) by
      simpa using Real.rpow_le_rpow_of_exponent_le hw1.le (by norm_num : (1 : ℝ) ≤ 3 / 2)]

private theorem exists_tripleLogOmegaCutoff_lin_bound {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ w ≥ 0, Real.sqrt w * tripleLogOmegaCutoff α β γ w ≤ C * (1 + w) := by
  set p : ℝ := α + β + max (-γ) 0
  have hlog_pow : ∃ C₁ > 0, ∀ u ≥ tripleLogThreshold, Real.log u ^ p ≤ C₁ * u ^ (1 / 2 : ℝ) := by
    by_cases hp : p = 0
    · exact ⟨1, one_pos, fun u hu ↦ by
        simpa [hp] using Real.one_le_rpow (one_lt_tripleLogThreshold.trans_le hu).le (by norm_num)⟩
    · have hp_pos : 0 < p := lt_of_le_of_ne (by positivity) (Ne.symm hp)
      set r : ℝ := 1 / (2 * p); have hr : 0 < r := by positivity
      refine ⟨r⁻¹ ^ p, Real.rpow_pos_of_pos (inv_pos.mpr hr) p, fun u hu ↦ ?_⟩
      have hu0 := tripleLogThreshold_pos.trans_le hu
      have h := Real.rpow_le_rpow (log_pos_of_ge_tripleLogThreshold hu).le
        (log_le_inv_mul_rpow hu0 hr) hp_pos.le
      rwa [Real.mul_rpow (inv_pos.mpr hr).le (Real.rpow_nonneg hu0.le r), ← Real.rpow_mul hu0.le,
        show r * p = 1 / 2 by simp only [r]; field_simp [hp_pos.ne']] at h
  rcases hlog_pow with ⟨C₁, hC₁, hC₁_bd⟩
  refine ⟨C₁ * (1 + Real.sqrt tripleLogThreshold), by positivity, fun w hw ↦ ?_⟩
  set u : ℝ := max w tripleLogThreshold
  have hu : tripleLogThreshold ≤ u := le_max_right w tripleLogThreshold
  have hl1 := one_lt_log_of_ge_tripleLogThreshold hu
  have hl2 := one_lt_log_log_of_ge_tripleLogThreshold hu
  have hl3 := one_lt_log_log_log_of_ge_tripleLogThreshold hu
  have hl1_0 : 0 ≤ Real.log u := by linarith
  have hl2_le : Real.log (Real.log u) ≤ Real.log u :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hl3_le : Real.log (Real.log (Real.log u)) ≤ Real.log u :=
    ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hl2_le
  have hw_cut : tripleLogOmegaCutoff α β γ w ≤ Real.log u ^ p := by
    change tripleLogOmegaWeight α β γ u ≤ Real.log u ^ p; rw [tripleLogOmegaWeight_def]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hl2_le hβ)
      (Real.rpow_nonneg hl1_0 α)) ((Real.rpow_le_rpow_of_exponent_le hl3.le
      (le_max_left (-γ) 0)).trans (Real.rpow_le_rpow (by linarith) hl3_le (le_max_right _ _)))
      (Real.rpow_nonneg (by linarith) (-γ))
      (mul_nonneg (Real.rpow_nonneg hl1_0 α) (Real.rpow_nonneg hl1_0 β))
    rwa [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)] at hmul
  have hu_sqrt : u ^ (1 / 2 : ℝ) ≤ Real.sqrt w + Real.sqrt tripleLogThreshold := by
    rw [← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt (max_le (le_add_of_nonneg_right tripleLogThreshold_pos.le)
      (le_add_of_nonneg_left hw))).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [add_sq, Real.sq_sqrt hw, Real.sq_sqrt tripleLogThreshold_pos.le]
    nlinarith [Real.sqrt_nonneg w, Real.sqrt_nonneg tripleLogThreshold]
  have hsqrt_le : Real.sqrt w ≤ 1 + w := by nlinarith [Real.sqrt_nonneg w, Real.sq_sqrt hw]
  calc Real.sqrt w * tripleLogOmegaCutoff α β γ w
      ≤ Real.sqrt w * (C₁ * (Real.sqrt w + Real.sqrt tripleLogThreshold)) :=
        mul_le_mul_of_nonneg_left (hw_cut.trans ((hC₁_bd u hu).trans
          (mul_le_mul_of_nonneg_left hu_sqrt hC₁.le))) (Real.sqrt_nonneg w)
    _ = C₁ * (Real.sqrt w ^ 2 + Real.sqrt tripleLogThreshold * Real.sqrt w) := by ring
    _ ≤ C₁ * (w + Real.sqrt tripleLogThreshold * (1 + w)) := by rw [Real.sq_sqrt hw]; gcongr
    _ ≤ C₁ * (1 + Real.sqrt tripleLogThreshold) * (1 + w) := by
        nlinarith [Real.sqrt_nonneg tripleLogThreshold]

private theorem tripleLogOmegaWeight_ge_rpow_neg {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : tripleLogThreshold ≤ t) :
    Real.log t ^ (-max γ 0) ≤ tripleLogOmegaWeight α β γ t := by
  have hl1 := one_lt_log_of_ge_tripleLogThreshold ht
  have hl2 := one_lt_log_log_of_ge_tripleLogThreshold ht
  have hl3 := one_lt_log_log_log_of_ge_tripleLogThreshold ht
  have hl3_le : Real.log (Real.log (Real.log t)) ≤ Real.log t :=
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (Real.log t))).trans
      (by linarith)).trans ((Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log t)).trans
      (by linarith))
  have hc := (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < Real.log (Real.log (Real.log t)))
    hl3_le (neg_nonpos.mpr (le_max_right γ 0))).trans
    (Real.rpow_le_rpow_of_exponent_le hl3.le (by linarith [le_max_left γ 0] : -max γ 0 ≤ -γ))
  rw [tripleLogOmegaWeight_def]
  calc Real.log t ^ (-max γ 0) = 1 * 1 * Real.log t ^ (-max γ 0) := by ring
    _ ≤ Real.log t ^ α * Real.log (Real.log t) ^ β * Real.log (Real.log (Real.log t)) ^ (-γ) :=
        mul_le_mul (mul_le_mul (Real.one_le_rpow hl1.le hα) (Real.one_le_rpow hl2.le hβ)
          (by positivity) (by positivity)) hc (by positivity) (by positivity)

private theorem eventually_mul_rpow_exp_neg_le_one (C q a : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, C * t ^ q * Real.exp (-a * t) ≤ 1 :=
  (by simpa [mul_assoc, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q a ha).const_mul C :
      Tendsto (fun t : ℝ ↦ C * t ^ q * Real.exp (-a * t)) atTop (𝓝 0)).eventually
    (Iic_mem_nhds zero_lt_one)

private theorem setIntegral_gammaWeight_mul_left_le {α β γ Cg t : ℝ} (hCg : 0 < Cg)
    (ht16 : (16 : ℝ) < t) (hlogt : 1 < Real.log t)
    (hCg_bd : ∀ w ≥ 0, Real.sqrt w * tripleLogOmegaCutoff α β γ w ≤ Cg * (1 + w))
    (hg_int : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (t ^ 2 * Real.log t) *
      (Real.sqrt (1 / Real.log t * u) * tripleLogOmegaCutoff α β γ (1 / Real.log t * u)))
      (Set.Ioi 0)) :
    (Real.Gamma (t ^ 2 * Real.log t + 1))⁻¹ * ∫ u in Set.Ioc 0 (t ^ 2 * Real.log t / 2),
        Real.exp (-u) * u ^ (t ^ 2 * Real.log t) * (Real.sqrt (1 / Real.log t * u) *
          tripleLogOmegaCutoff α β γ (1 / Real.log t * u)) ≤
      Cg * (t ^ 2 * Real.log t) * t ^ 2 * Real.exp (-(t ^ 2 * Real.log t) / 6) := by
  set X : ℝ := 1 / Real.log t; set k : ℝ := t ^ 2 * Real.log t
  have hX : 0 < X := one_div_pos.mpr (by linarith)
  have hk : 0 < k := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hXk : X * k = t ^ 2 := by simp only [X, k]; field_simp [(by linarith : Real.log t ≠ 0)]
  have hGpos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hle1 : ∫ u in Set.Ioc 0 (k / 2), Real.exp (-u) * u ^ k *
      (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u)) ≤
      ∫ _ in Set.Ioc 0 (k / 2), Real.Gamma (k + 1) * Real.exp (-k / 6) * (2 * Cg * t ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on (hg_int.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
    have hwt : Real.exp (-u) * u ^ k ≤ Real.Gamma (k + 1) * Real.exp (-k / 6) := by
      have h := mul_le_mul_of_nonneg_left (gammaWeight_le_left_tail hk hu.1 hu.2) hGpos.le
      rwa [mul_inv_cancel_left₀ hGpos.ne'] at h
    have hXu : X * u ≤ t ^ 2 :=
      (mul_le_mul_of_nonneg_left hu.2 hX.le).trans (by rw [← mul_div_assoc, hXk]; nlinarith)
    have hf : Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u) ≤ 2 * Cg * t ^ 2 := by
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      have := hCg_bd (X * u) (mul_nonneg hX.le hu.1.le); nlinarith
    exact mul_le_mul hwt hf (mul_nonneg (Real.sqrt_nonneg _) (tripleLogOmegaCutoff_nonneg α β γ _))
      (by positivity)
  have h := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hGpos.le)
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
    sub_zero] at h
  exact h.trans_eq (by field_simp [hGpos.ne'])

private theorem setIntegral_gammaWeight_mul_mid_le {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {t : ℝ} (ht : tripleLogThreshold ≤ t)
    (hg_int : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (t ^ 2 * Real.log t) *
      (Real.sqrt (1 / Real.log t * u) * tripleLogOmegaCutoff α β γ (1 / Real.log t * u)))
      (Set.Ioi 0)) :
    (Real.Gamma (t ^ 2 * Real.log t + 1))⁻¹ *
        ∫ u in Set.Ioc (t ^ 2 * Real.log t / 2) (8 * (t ^ 2 * Real.log t)),
          Real.exp (-u) * u ^ (t ^ 2 * Real.log t) * (Real.sqrt (1 / Real.log t * u) *
            tripleLogOmegaCutoff α β γ (1 / Real.log t * u)) ≤
      Real.sqrt 8 * ((3 : ℝ) ^ α * (2 : ℝ) ^ β * max 1 ((2 : ℝ) ^ (-γ))) *
        t * tripleLogOmegaWeight α β γ t := by
  have ht16 : (16 : ℝ) < t := sixteen_lt_tripleLogThreshold.trans_le ht
  have hlogt : 1 < Real.log t := one_lt_log_of_ge_tripleLogThreshold ht
  set X : ℝ := 1 / Real.log t; set k : ℝ := t ^ 2 * Real.log t
  set C₁ : ℝ := (3 : ℝ) ^ α * (2 : ℝ) ^ β * max 1 ((2 : ℝ) ^ (-γ))
  set M₂ : ℝ := Real.sqrt 8 * C₁ * t * tripleLogOmegaWeight α β γ t
  have hX : 0 < X := one_div_pos.mpr (by linarith)
  have hk : 0 < k := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hXk : X * k = t ^ 2 := by simp only [X, k]; field_simp [(by linarith : Real.log t ≠ 0)]
  have hGpos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hfull : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := k + 1) (by linarith)
  have hsub1 : Set.Ioc (k / 2) (8 * k) ⊆ Set.Ioi (0 : ℝ) := fun _ hu ↦ lt_trans (by positivity) hu.1
  have hle2 : ∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k *
      (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u)) ≤
      M₂ * ∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hg_int.mono_set hsub1)
      ((hfull.mono_set hsub1).const_mul M₂) measurableSet_Ioc fun u hu ↦ ?_
    have hw_lo_u : t ≤ X * u := by
      have := (show t ^ 2 / 2 = X * (k / 2) by rw [← mul_div_assoc, hXk]).trans_lt
        (mul_lt_mul_of_pos_left hu.1 hX); nlinarith
    have hw_hi_8 : X * u ≤ 8 * t ^ 2 :=
      (mul_le_mul_of_nonneg_left hu.2 hX.le).trans (by rw [mul_left_comm, hXk])
    have hcut : tripleLogOmegaCutoff α β γ (X * u) ≤ C₁ * tripleLogOmegaWeight α β γ t := by
      rw [tripleLogOmegaCutoff_eq_of_ge (ht.trans hw_lo_u)]
      exact tripleLogOmegaWeight_le_of_mem_Icc hα hβ ht
        ⟨hw_lo_u, hw_hi_8.trans (by nlinarith [sq_nonneg t])⟩
    have hsq : Real.sqrt (X * u) ≤ Real.sqrt 8 * t :=
      (Real.sqrt_le_sqrt hw_hi_8).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)])
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul hsq hcut (tripleLogOmegaCutoff_nonneg α β γ _) (by positivity)).trans_eq
        (by ring))
      (mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg (by linarith [hu.1]) k))).trans_eq
      (mul_comm _ _)
  have hsub : ∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k ≤ Real.Gamma (k + 1) := by
    rw [show Real.Gamma (k + 1) = ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k by
      simpa [add_sub_cancel_right] using Real.Gamma_eq_integral (by linarith : 0 < k + 1)]
    refine MeasureTheory.setIntegral_mono_set hfull ?_ (Eventually.of_forall hsub1)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu.le k)
  have hM₂0 : 0 ≤ M₂ := mul_nonneg (by positivity) (tripleLogOmegaWeight_pos_of_ge ht).le
  calc (Real.Gamma (k + 1))⁻¹ * ∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k *
        (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u))
      ≤ (Real.Gamma (k + 1))⁻¹ * (M₂ * ∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k) :=
        mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr hGpos.le)
    _ ≤ (Real.Gamma (k + 1))⁻¹ * (M₂ * Real.Gamma (k + 1)) := by gcongr
    _ = M₂ := by field_simp [hGpos.ne']

private theorem setIntegral_gammaWeight_mul_right_le {α β γ Cg t : ℝ} (hCg : 0 < Cg)
    (ht16 : (16 : ℝ) < t) (hlogt : 1 < Real.log t)
    (hCg_bd : ∀ w ≥ 0, Real.sqrt w * tripleLogOmegaCutoff α β γ w ≤ Cg * (1 + w))
    (hg_int : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (t ^ 2 * Real.log t) *
      (Real.sqrt (1 / Real.log t * u) * tripleLogOmegaCutoff α β γ (1 / Real.log t * u)))
      (Set.Ioi 0)) :
    (Real.Gamma (t ^ 2 * Real.log t + 1))⁻¹ * ∫ u in Set.Ioi (8 * (t ^ 2 * Real.log t)),
        Real.exp (-u) * u ^ (t ^ 2 * Real.log t) * (Real.sqrt (1 / Real.log t * u) *
          tripleLogOmegaCutoff α β γ (1 / Real.log t * u)) ≤
      32 * Cg * Real.exp (-(t ^ 2 * Real.log t) / 2) := by
  set X : ℝ := 1 / Real.log t; set k : ℝ := t ^ 2 * Real.log t
  have hX : 0 < X := one_div_pos.mpr (by linarith)
  have hk : 0 < k := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hXk : X * k = t ^ 2 := by simp only [X, k]; field_simp [(by linarith : Real.log t ≠ 0)]
  have hGpos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hexp4_int : MeasureTheory.IntegrableOn (fun u : ℝ ↦
      Real.Gamma (k + 1) * (8 * Cg * Real.exp (-k / 2)) * Real.exp (-(1 / 4 : ℝ) * u))
      (Set.Ioi (8 * k)) :=
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 0).mono_set
      (Set.Ioi_subset_Ioi (by linarith))).const_mul _
  have hle3 : ∫ u in Set.Ioi (8 * k), Real.exp (-u) * u ^ k *
      (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u)) ≤ ∫ u in Set.Ioi (8 * k),
      Real.Gamma (k + 1) * (8 * Cg * Real.exp (-k / 2)) * Real.exp (-(1 / 4 : ℝ) * u) := by
    refine MeasureTheory.setIntegral_mono_on (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith)))
      hexp4_int measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := by linarith [hu.le]
    have hXle : X ≤ 1 := div_le_one_of_le₀ hlogt.le (by linarith)
    have hXu1 : 1 ≤ X * u := by
      have := mul_le_mul_of_nonneg_left hu.le hX.le; rw [mul_left_comm, hXk] at this; nlinarith
    have hf_bd : Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u) ≤ 2 * Cg * u := by
      have := hCg_bd (X * u) (by linarith); have := mul_le_of_le_one_left hu0.le hXle; nlinarith
    have huexp : u * Real.exp (-u / 4) ≤ 4 := by
      have h3 := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (u / 4)] : u / 4 ≤ Real.exp (u / 4))
        (Real.exp_pos (-u / 4)).le
      rw [← Real.exp_add, show u / 4 + -u / 4 = 0 by ring, Real.exp_zero] at h3; linarith
    have htail : Real.exp (-u / 2) * u ^ k ≤ Real.Gamma (k + 1) * Real.exp (-k / 2) := by
      have := mul_le_mul_of_nonneg_left (gammaWeight_mul_exp_half_le_right_tail hk hu.le) hGpos.le
      rwa [mul_inv_cancel_left₀ hGpos.ne'] at this
    have hexp_eq : Real.exp (-u) =
        Real.exp (-u / 2) * Real.exp (-u / 4) * Real.exp (-(1 / 4 : ℝ) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-u) * u ^ k * (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u))
        ≤ Real.exp (-u) * u ^ k * (2 * Cg * u) := mul_le_mul_of_nonneg_left hf_bd (by positivity)
      _ = 2 * Cg * (Real.exp (-u / 2) * u ^ k) * (u * Real.exp (-u / 4)) *
            Real.exp (-(1 / 4 : ℝ) * u) := by rw [hexp_eq]; ring
      _ ≤ 2 * Cg * (Real.Gamma (k + 1) * Real.exp (-k / 2)) * 4 *
            Real.exp (-(1 / 4 : ℝ) * u) := by gcongr
      _ = Real.Gamma (k + 1) * (8 * Cg * Real.exp (-k / 2)) * Real.exp (-(1 / 4 : ℝ) * u) := by ring
  have hexp4_le : ∫ u in Set.Ioi (8 * k), Real.exp (-(1 / 4 : ℝ) * u) ≤ 4 := by
    have hsub := MeasureTheory.setIntegral_mono_set
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 0)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ 8 * k)))
    rw [integral_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 0] at hsub
    simpa [neg_mul] using hsub.trans_eq (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hle3 (inv_nonneg.mpr hGpos.le)
  rw [MeasureTheory.integral_const_mul] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp4_le (by positivity))
    (by positivity))).trans_eq (by field_simp [hGpos.ne']; ring)

/-- Uniform Borel-mean upper bound for `Real.sqrt w * tripleLogOmegaCutoff α β γ w` at scale
$X = 1 / \log t$ and $k = t^2 \log t$. -/
theorem exists_borelMean_tripleLogOmegaCutoff_le {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ C₂ > 0, ∃ t₀ ≥ tripleLogThreshold + 1, ∀ t ≥ t₀,
      borelMean (fun w ↦ Real.sqrt w * tripleLogOmegaCutoff α β γ w)
        (1 / Real.log t) (t ^ 2 * Real.log t) ≤
        C₂ * t * tripleLogOmegaWeight α β γ t := by
  rcases exists_tripleLogOmegaCutoff_lin_bound (γ := γ) hα hβ with ⟨Cg, hCg, hCg_bd⟩
  set C₁ : ℝ := (3 : ℝ) ^ α * (2 : ℝ) ^ β * max 1 ((2 : ℝ) ^ (-γ)); set q : ℝ := max γ 0
  rcases ((eventually_mul_rpow_exp_neg_le_one (2 * Cg) (q + 4) (1 / 6) (by norm_num)).and
    (eventually_mul_rpow_exp_neg_le_one (32 * Cg) q (1 / 2)
      (by norm_num))).exists_forall_of_atTop with ⟨T₀, hT₀⟩
  refine ⟨Real.sqrt 8 * C₁ + 2, by positivity, max T₀ (tripleLogThreshold + 1),
    le_max_right _ _, fun t ht ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht_thr : tripleLogThreshold ≤ t := by linarith [(le_max_right T₀ _).trans ht]
  have ht16 : (16 : ℝ) < t := sixteen_lt_tripleLogThreshold.trans_le ht_thr
  have hlogt : 1 < Real.log t := one_lt_log_of_ge_tripleLogThreshold ht_thr
  set X : ℝ := 1 / Real.log t; set k : ℝ := t ^ 2 * Real.log t
  have hX : 0 < X := one_div_pos.mpr (by linarith)
  have hk : 0 < k := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  set g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ k *
    (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u))
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
    integrableOn_gammaWeight_mul_of_rpow_bound (C₀ := 2 * Cg) hk hX
      (Real.continuous_sqrt.mul (continuous_tripleLogOmegaCutoff α β γ)).aestronglyMeasurable
      fun w hw ↦ by
        dsimp only [Pi.mul_apply]
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg w) (tripleLogOmegaCutoff_nonneg α β γ w))]
        have h1 := one_add_le_two_mul_rpow_three_halves hw; have h2 := hCg_bd w hw; nlinarith
  have hsplit : ∫ u in Set.Ioi 0, g u = (∫ u in Set.Ioc 0 (k / 2), g u) +
      (∫ u in Set.Ioc (k / 2) (8 * k), g u) + (∫ u in Set.Ioi (8 * k), g u) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (k / 2)) (Set.Ioc (k / 2) (8 * k)) :=
      Set.disjoint_iff_forall_ne.mpr fun _ h1 _ h2 _ ↦ by linarith [h1.2, h2.1]
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ 8 * k),
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith))),
      ← Set.Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ k / 2) (by linarith : k / 2 ≤ 8 * k),
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set fun u (hu : u ∈ Set.Ioc (k / 2) (8 * k)) ↦ lt_trans (by positivity) hu.1)]
  have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hk_le_t3 : k ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have hk_ge_t : t ≤ k := by
    have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
    have h1 : t * 1 ≤ t * Real.log t := mul_le_mul_of_nonneg_left hlogt.le (by linarith)
    nlinarith
  have hw_lo : t ^ (1 - q) ≤ t * tripleLogOmegaWeight α β γ t := by
    rw [sub_eq_add_neg, Real.rpow_add (by linarith), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by linarith) hlog_le
      (neg_nonpos.mpr (le_max_right γ 0))).trans (tripleLogOmegaWeight_ge_rpow_neg hα hβ ht_thr))
      (by linarith)
  have hp1 : (Real.Gamma (k + 1))⁻¹ * ∫ u in Set.Ioc 0 (k / 2), g u ≤
      t * tripleLogOmegaWeight α β γ t := by
    have hpiece := setIntegral_gammaWeight_mul_left_le hCg ht16 hlogt hCg_bd hg_int
    have ht50 : 0 ≤ Cg * t ^ 5 := by positivity
    have h1 : Cg * k * t ^ 2 ≤ 2 * Cg * t ^ 5 := by nlinarith [sq_nonneg t]
    have hpow : t ^ (q + 4) * t ^ (1 - q) = t ^ 5 := by
      rw [← Real.rpow_add (by linarith), show q + 4 + (1 - q) = ((5 : ℕ) : ℝ) by ring,
        Real.rpow_natCast]
    have htail : Cg * k * t ^ 2 * Real.exp (-k / 6) ≤ t ^ (1 - q) :=
      calc Cg * k * t ^ 2 * Real.exp (-k / 6)
          ≤ (2 * Cg * t ^ 5) * Real.exp (-(1 / 6 : ℝ) * t) :=
            mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ = (2 * Cg * t ^ (q + 4) * Real.exp (-(1 / 6 : ℝ) * t)) * t ^ (1 - q) := by
            rw [← hpow]; ring
        _ ≤ 1 * t ^ (1 - q) := mul_le_mul_of_nonneg_right (hT₀ t ht_T₀).1 (by positivity)
        _ = t ^ (1 - q) := one_mul _
    linarith [hpiece, htail, hw_lo]
  have hp2 := setIntegral_gammaWeight_mul_mid_le hα hβ ht_thr hg_int
  have hp3 : (Real.Gamma (k + 1))⁻¹ * ∫ u in Set.Ioi (8 * k), g u ≤
      t * tripleLogOmegaWeight α β γ t := by
    have hpiece := setIntegral_gammaWeight_mul_right_le hCg ht16 hlogt hCg_bd hg_int
    have hpow : t ^ q * t ^ (1 - q) = t := by rw [← Real.rpow_add (by linarith)]; simp
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have htail : 32 * Cg * Real.exp (-k / 2) ≤ t ^ (1 - q) :=
      calc 32 * Cg * Real.exp (-k / 2)
          ≤ 32 * Cg * Real.exp (-(1 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ ≤ 32 * Cg * (t ^ q * t ^ (1 - q)) * Real.exp (-(1 / 2 : ℝ) * t) := by
            rw [hpow]; nlinarith [mul_nonneg (by positivity : 0 ≤ 32 * Cg)
              (Real.exp_pos (-(1 / 2 : ℝ) * t)).le]
        _ = (32 * Cg * t ^ q * Real.exp (-(1 / 2 : ℝ) * t)) * t ^ (1 - q) := by ring
        _ ≤ 1 * t ^ (1 - q) := mul_le_mul_of_nonneg_right (hT₀ t ht_T₀).2 (by positivity)
        _ = t ^ (1 - q) := one_mul _
    linarith [hpiece, htail, hw_lo]
  rw [borelMean_def]; change (Real.Gamma (k + 1))⁻¹ * ∫ u in Set.Ioi 0, g u ≤ _
  rw [hsplit, mul_add, mul_add]; linarith [hp1, hp2, hp3]

/-! ### 4. Hafner's Borel-Mean Omega-Transfer Theorem -/

/-- **Hafner's Borel-mean $\Omega_-$-transfer principle.** If $P$ is measurable on $[0, \infty)$,
locally bounded on compact intervals $[0, W]$, bounded by $O(1 + w^{3/2})$, and its negative
Borel means satisfy $c_0\, t\,\omega_{\alpha,\beta,\gamma}(t) \le -B_{1/\log t,\, t^2 \log t}(P)$
along an unbounded sequence $t \to \infty$, then
$P(w) \le -c\sqrt{w}\,\omega_{\alpha,\beta,\gamma}(w)$ along an unbounded sequence $w \to \infty$
for some $c > 0$. -/
theorem omegaNeg_of_borelMean_omegaNeg {P : ℝ → ℝ} {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hmeas : MeasureTheory.AEStronglyMeasurable P (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hloc : ∀ W ≥ 0, ∃ M : ℝ, ∀ w ∈ Set.Icc 0 W, |P w| ≤ M)
    (hpoly : ∃ C₀ > 0, ∀ w ≥ 0, |P w| ≤ C₀ * (1 + w ^ (3 / 2 : ℝ)))
    (hBorel : ∃ c₀ > 0, ∀ T₀ : ℝ, ∃ t ≥ T₀,
      c₀ * t * tripleLogOmegaWeight α β γ t ≤
        -borelMean P (1 / Real.log t) (t ^ 2 * Real.log t)) :
    ∃ c > 0, ∀ W₀ : ℝ, ∃ w ≥ W₀,
      P w ≤ -c * Real.sqrt w * tripleLogOmegaWeight α β γ w := by
  by_contra hnot; push Not at hnot
  rcases exists_borelMean_tripleLogOmegaCutoff_le (γ := γ) hα.le hβ with ⟨C₂, hC₂, t₀, ht₀, ht₀_bd⟩
  rcases hpoly with ⟨C₀, _, hC₀_bd⟩; rcases hBorel with ⟨c₀, hc₀, hc₀_bd⟩
  set c : ℝ := c₀ / (2 * C₂); have hc : 0 < c := by positivity
  rcases hnot c hc with ⟨W₀, hW₀⟩; set W : ℝ := max W₀ tripleLogThreshold
  rcases hloc W (tripleLogThreshold_pos.le.trans (le_max_right _ _)) with ⟨M, hM⟩
  set M₀ : ℝ := max M 0; have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hdom : ∀ w ≥ 0, -P w ≤ M₀ + c * (Real.sqrt w * tripleLogOmegaCutoff α β γ w) := by
    intro w hw; by_cases hwW : w ≤ W
    · exact ((neg_le_abs (P w)).trans ((hM w ⟨hw, hwW⟩).trans (le_max_left _ _))).trans
        (le_add_of_nonneg_right (mul_nonneg hc.le
          (mul_nonneg (Real.sqrt_nonneg w) (tripleLogOmegaCutoff_nonneg α β γ w))))
    · have hw_gt : W < w := lt_of_not_ge hwW
      rw [tripleLogOmegaCutoff_eq_of_ge ((le_max_right W₀ tripleLogThreshold).trans hw_gt.le)]
      linarith [hW₀ w ((le_max_left W₀ tripleLogThreshold).trans hw_gt.le)]
  set q : ℝ := max γ 0; set r : ℝ := 1 / (2 * (q + 1))
  have hq0 : 0 ≤ q := le_max_right γ 0; have hr : 0 < r := by positivity
  rcases hc₀_bd (max t₀ ((2 * M₀ / c₀ * r⁻¹ ^ q + 1) ^ 2)) with ⟨t, ht₁, ht_Borel⟩
  have ht_t₀ : t₀ ≤ t := (le_max_left _ _).trans ht₁
  have ht_thr : tripleLogThreshold ≤ t := by linarith [ht₀, ht_t₀]
  have ht16 : (16 : ℝ) < t := sixteen_lt_tripleLogThreshold.trans_le ht_thr
  have hlogt : 1 < Real.log t := one_lt_log_of_ge_tripleLogThreshold ht_thr
  set X : ℝ := 1 / Real.log t; set k : ℝ := t ^ 2 * Real.log t
  have hX : 0 < X := one_div_pos.mpr (by linarith)
  have hk : 0 < k := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hint_negP := integrableOn_gammaWeight_mul_of_rpow_bound (P := fun w ↦ -P w) hk hX hmeas.neg
    fun w hw ↦ by rw [abs_neg]; exact hC₀_bd w hw
  have hint_M₀ := integrableOn_gammaWeight_mul_of_rpow_bound (P := fun _ ↦ M₀) (C₀ := M₀) hk hX
    continuous_const.aestronglyMeasurable fun w hw ↦ by
      rw [abs_of_nonneg hM₀]
      exact le_mul_of_one_le_right hM₀ (by linarith [Real.rpow_nonneg hw (3 / 2 : ℝ)])
  rcases exists_tripleLogOmegaCutoff_lin_bound (γ := γ) hα.le hβ with ⟨Cg, hCg, hCg_bd⟩
  have hint_cut := integrableOn_gammaWeight_mul_of_rpow_bound
    (P := fun w ↦ c * (Real.sqrt w * tripleLogOmegaCutoff α β γ w)) (C₀ := 2 * c * Cg) hk hX
    (continuous_const.mul (Real.continuous_sqrt.mul
      (continuous_tripleLogOmegaCutoff α β γ))).aestronglyMeasurable fun w hw ↦ by
      rw [abs_of_nonneg (mul_nonneg hc.le (mul_nonneg (Real.sqrt_nonneg w)
        (tripleLogOmegaCutoff_nonneg α β γ w)))]
      have h1 := hCg_bd w hw; have h2 := one_add_le_two_mul_rpow_three_halves hw
      have := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCg.le)) hc.le
      linarith
  have hint_rhs : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-u) * u ^ k *
      (M₀ + c * (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u)))) (Set.Ioi 0) := by
    rw [show (fun u ↦ Real.exp (-u) * u ^ k *
        (M₀ + c * (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u)))) =
        fun u ↦ Real.exp (-u) * u ^ k * M₀ + Real.exp (-u) * u ^ k *
          (c * (Real.sqrt (X * u) * tripleLogOmegaCutoff α β γ (X * u))) by ext u; ring]
    exact hint_M₀.add hint_cut
  have hmono := borelMean_mono_le hk hX hint_negP hint_rhs hdom
  rw [borelMean_neg, borelMean_add hint_M₀ hint_cut, borelMean_const hk,
    borelMean_const_mul] at hmono
  have hcC₂ : c * C₂ = c₀ / 2 := by simp only [c]; field_simp [hC₂.ne']
  have hhalf : (c₀ / 2) * t * tripleLogOmegaWeight α β γ t ≤ M₀ := by
    have h1 := ht_Borel.trans (hmono.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (ht₀_bd t ht_t₀) hc.le) M₀))
    rw [show c * (C₂ * t * tripleLogOmegaWeight α β γ t) =
      (c * C₂) * t * tripleLogOmegaWeight α β γ t by ring, hcC₂] at h1; linarith
  have hlogt_q : Real.log t ^ q ≤ r⁻¹ ^ q * t ^ (1 / 2 : ℝ) := by
    have hrpow := Real.rpow_le_rpow (by linarith) (log_le_inv_mul_rpow (by linarith) hr) hq0
    rw [Real.mul_rpow (inv_pos.mpr hr).le (Real.rpow_nonneg (by linarith) r),
      ← Real.rpow_mul (by linarith)] at hrpow
    have hrq : r * q ≤ 1 / 2 := by
      simp only [r]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hrpow.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hrq) (by positivity))
  have hinv_r : r ^ q * r⁻¹ ^ q = 1 := by
    rw [← Real.mul_rpow hr.le (inv_pos.mpr hr).le, mul_inv_cancel₀ hr.ne', Real.one_rpow]
  have hinv_log : Real.log t ^ q * Real.log t ^ (-q) = 1 := by
    rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
  have ht_half : 2 * M₀ / c₀ < t * Real.log t ^ (-q) := by
    have hsq := Real.sqrt_le_sqrt ((le_max_right _ _).trans ht₁)
    rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hsq
    have h1 : 2 * M₀ / c₀ < r ^ q * t ^ (1 / 2 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left (by linarith : 2 * M₀ / c₀ * r⁻¹ ^ q < t ^ (1 / 2 : ℝ))
        (Real.rpow_pos_of_pos hr q)
      rwa [← mul_assoc, mul_comm (r ^ q) (2 * M₀ / c₀), mul_assoc, hinv_r, mul_one] at hmul
    have h2 : r ^ q * Real.log t ^ q ≤ t ^ (1 / 2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlogt_q (Real.rpow_nonneg hr.le q)
      rwa [← mul_assoc, hinv_r, one_mul] at hmul
    have h3 : r ^ q * t ^ (1 / 2 : ℝ) ≤ t * Real.log t ^ (-q) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (by positivity) :
        0 ≤ t ^ (1 / 2 : ℝ) * Real.log t ^ (-q))
      rw [show r ^ q * Real.log t ^ q * (t ^ (1 / 2 : ℝ) * Real.log t ^ (-q)) =
          r ^ q * t ^ (1 / 2 : ℝ) * (Real.log t ^ q * Real.log t ^ (-q)) by ring,
        hinv_log, mul_one, ← mul_assoc, ← Real.rpow_add (by linarith),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
      exact hmul
    exact h1.trans_le h3
  have hlt := mul_lt_mul_of_pos_left (ht_half.trans_le (mul_le_mul_of_nonneg_left
    (tripleLogOmegaWeight_ge_rpow_neg hα.le hβ ht_thr) (by linarith))) (by positivity : 0 < c₀ / 2)
  rw [show c₀ / 2 * (2 * M₀ / c₀) = M₀ by field_simp [hc₀.ne']] at hlt; linarith

/-- Non-vacuity witness for `PaperLib.AnalyticNumberTheory.omegaNeg_of_borelMean_omegaNeg`
instantiated on $P(w) = -w$ with $(\alpha, \beta, \gamma) = (1, 0, 0)$. -/
private theorem exists_omegaNeg_borelMean_witness :
    ∃ c > 0, ∀ W₀ : ℝ, ∃ w ≥ W₀,
      (-w : ℝ) ≤ -c * Real.sqrt w * tripleLogOmegaWeight 1 0 0 w := by
  refine omegaNeg_of_borelMean_omegaNeg (P := fun w : ℝ ↦ -w) one_pos le_rfl
    continuous_neg.aestronglyMeasurable
    (fun W _ ↦ ⟨W, fun w hw ↦ by rw [abs_neg, abs_of_nonneg hw.1]; exact hw.2⟩)
    ⟨1, one_pos, fun w hw ↦ by
      rw [abs_neg, abs_of_nonneg hw, one_mul]
      rcases le_or_gt w 1 with hw1 | hw1
      · linarith [Real.rpow_nonneg hw (3 / 2 : ℝ)]
      · have h : w ≤ w ^ (3 / 2 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hw1.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
        linarith⟩
    ⟨1, one_pos, fun T₀ ↦ ⟨max T₀ tripleLogThreshold, le_max_left _ _, ?_⟩⟩
  set t : ℝ := max T₀ tripleLogThreshold
  have ht : tripleLogThreshold ≤ t := le_max_right _ _
  have ht16 : (16 : ℝ) < t := sixteen_lt_tripleLogThreshold.trans_le ht
  have hlogt : 1 < Real.log t := one_lt_log_of_ge_tripleLogThreshold ht
  set k : ℝ := t ^ 2 * Real.log t; have hk1 : 0 < k + 1 := by positivity
  have hG2 : ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (k + 1) = Real.Gamma (k + 2) := by
    simpa [show k + 2 - 1 = k + 1 by ring] using
      (Real.Gamma_eq_integral (s := k + 2) (by linarith)).symm
  have hbm : -borelMean (fun w : ℝ ↦ -w) (1 / Real.log t) k = (1 / Real.log t) * (k + 1) := by
    rw [borelMean_neg, neg_neg, borelMean_def]
    have hcongr : ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * ((1 / Real.log t) * u) =
        ∫ u in Set.Ioi 0, (1 / Real.log t) * (Real.exp (-u) * u ^ (k + 1)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [show Real.exp (-u) * u ^ k * ((1 / Real.log t) * u) =
          (1 / Real.log t) * (Real.exp (-u) * (u ^ k * u)) by ring, Real.rpow_add_one hu.ne' k]
    rw [hcongr, MeasureTheory.integral_const_mul, hG2, show k + 2 = (k + 1) + 1 by ring,
      Real.Gamma_add_one hk1.ne']
    field_simp [(Real.Gamma_pos_of_pos hk1).ne']
  rw [hbm, show tripleLogOmegaWeight 1 0 0 t = Real.log t by rw [tripleLogOmegaWeight_def]; simp,
    one_mul]
  have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hmain : t ^ 2 ≤ (1 / Real.log t) * (k + 1) := by
    have : t ^ 2 = (1 / Real.log t) * k := by
      simp only [k]; field_simp [(by linarith : Real.log t ≠ 0)]
    nlinarith [one_div_pos.mpr (by linarith : 0 < Real.log t)]
  nlinarith

end PaperLib.AnalyticNumberTheory
