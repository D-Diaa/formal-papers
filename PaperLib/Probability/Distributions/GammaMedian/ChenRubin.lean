module

public import PaperLib.Probability.Distributions.GammaMedian.Lambda
public import TauCeti.Probability.Distributions.Gamma.Quantile

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Chen–Rubin Bounds and Large-Shape Asymptotics for the Gamma Median

This module establishes the equal-entropy pair `(u(d), v(d))` parametrizing the two sides of the
Gamma mode, proves the sharp Chen–Rubin inequalities `(α - 1 / 3) / r < Q_{α, r}(1 / 2) < α / r`
along with the exponential witness `Q_{1, 1}(1 / 2) = log 2`, proves the strict paired-CDF
inequality `scaledPairSum α (m α) d < 1` for `d > 0`, and deduces the large-shape limits
`α - m(α) → 1 / 3` and `m(α) / α → 1` without Stirling's formula or Gaussian approximations.

## Main declarations

- `ProbabilityTheory.gammaMedianPairU`, `ProbabilityTheory.gammaMedianPairV`,
  `ProbabilityTheory.gammaMedianPhi`, `ProbabilityTheory.gammaMedianPsi`,
  `ProbabilityTheory.gammaScaledPairSum`: equal-entropy mode factors, Kullback–Leibler divergence
  profile, and paired regularized Gamma cumulative sum.
- `ProbabilityTheory.sub_one_third_lt_inverseRegularizedGamma_one_half`,
  `ProbabilityTheory.inverseRegularizedGamma_one_half_lt_self`,
  `ProbabilityTheory.sub_one_third_div_lt_quantile_gammaMeasure_one_half`,
  `ProbabilityTheory.sub_one_third_lt_quantile_gammaMeasure_one_one_half`,
  `ProbabilityTheory.quantile_gammaMeasure_one_half_lt_div`,
  `ProbabilityTheory.quantile_gammaMeasure_one_one_half_lt_self`,
  `ProbabilityTheory.quantile_gammaMeasure_one_one_one_half`: Chen–Rubin bounds and `α = 1` witness.
- `ProbabilityTheory.tendsto_sub_quantile_gammaMeasure_one_one_half_atTop`,
  `ProbabilityTheory.tendsto_quantile_gammaMeasure_one_one_half_div_self_atTop`: large-shape
  asymptotics `α - m(α) → 1 / 3` and `m(α) / α → 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Function Topology TauCeti TauCeti.Probability

namespace ProbabilityTheory

private lemma exp_sub_one_pos {d : ℝ} (hd : 0 < d) : 0 < Real.exp d - 1 := by
  linarith [Real.add_one_lt_exp hd.ne']

/-- Lower equal-entropy Gamma mode factor `u(d) = d / (exp d - 1)`. -/
def gammaMedianPairU (d : ℝ) : ℝ := d / (Real.exp d - 1)

/-- Unfolding lemma for `ProbabilityTheory.gammaMedianPairU`. -/
theorem gammaMedianPairU_def (d : ℝ) : gammaMedianPairU d = d / (Real.exp d - 1) := by rfl

/-- Upper equal-entropy Gamma mode factor `v(d) = d * exp d / (exp d - 1)`. -/
def gammaMedianPairV (d : ℝ) : ℝ := d * Real.exp d / (Real.exp d - 1)

/-- Unfolding lemma for `ProbabilityTheory.gammaMedianPairV`. -/
theorem gammaMedianPairV_def (d : ℝ) :
    gammaMedianPairV d = d * Real.exp d / (Real.exp d - 1) := by rfl

/-- Equal-entropy profile `φ(w) = w - 1 - log w`. -/
def gammaMedianPhi (w : ℝ) : ℝ := w - 1 - Real.log w

/-- Unfolding lemma for `ProbabilityTheory.gammaMedianPhi`. -/
theorem gammaMedianPhi_def (w : ℝ) : gammaMedianPhi w = w - 1 - Real.log w := by rfl

/-- Paired entropy profile `ψ(d) = φ(v(d))`. -/
def gammaMedianPsi (d : ℝ) : ℝ := gammaMedianPhi (gammaMedianPairV d)

/-- Unfolding lemma for `ProbabilityTheory.gammaMedianPsi`. -/
theorem gammaMedianPsi_def (d : ℝ) :
    gammaMedianPsi d = gammaMedianPhi (gammaMedianPairV d) := by rfl

/-- Paired Gamma cumulative distribution sum `H_{α, x}(d) = P(α, x * v(d)) + P(α, x * u(d))`. -/
def gammaScaledPairSum (α x d : ℝ) : ℝ :=
  regularizedGamma α (x * gammaMedianPairV d) + regularizedGamma α (x * gammaMedianPairU d)

/-- Unfolding lemma for `ProbabilityTheory.gammaScaledPairSum`. -/
theorem gammaScaledPairSum_def (α x d : ℝ) :
    gammaScaledPairSum α x d =
      regularizedGamma α (x * gammaMedianPairV d) +
        regularizedGamma α (x * gammaMedianPairU d) := by rfl

/-- Evaluation at the origin: `gammaMedianPairU 0 = 0`. -/
@[simp, grind =]
theorem gammaMedianPairU_zero : gammaMedianPairU 0 = 0 := by simp [gammaMedianPairU]

/-- Evaluation at the origin: `gammaMedianPairV 0 = 0`. -/
@[simp, grind =]
theorem gammaMedianPairV_zero : gammaMedianPairV 0 = 0 := by simp [gammaMedianPairV]

/-- Evaluation at unit argument: `gammaMedianPhi 1 = 0`. -/
@[simp, grind =]
theorem gammaMedianPhi_one : gammaMedianPhi 1 = 0 := by simp [gammaMedianPhi]

/-- Evaluation at the origin: `gammaMedianPsi 0 = -1`. -/
@[simp, grind =]
theorem gammaMedianPsi_zero : gammaMedianPsi 0 = -1 := by simp [gammaMedianPsi, gammaMedianPhi]

/-- Evaluation at zero scale: `gammaScaledPairSum α 0 d = 0`. -/
@[simp, grind =]
theorem gammaScaledPairSum_zero_left (α d : ℝ) : gammaScaledPairSum α 0 d = 0 := by
  simp [gammaScaledPairSum]

/-- Strict positivity `0 < gammaMedianPairU d` for `0 < d`. -/
theorem gammaMedianPairU_pos {d : ℝ} (hd : 0 < d) : 0 < gammaMedianPairU d :=
  div_pos hd (exp_sub_one_pos hd)

/-- Strict lower bound `1 < gammaMedianPairV d` for `0 < d`. -/
theorem one_lt_gammaMedianPairV {d : ℝ} (hd : 0 < d) : 1 < gammaMedianPairV d := by
  rw [gammaMedianPairV_def, one_lt_div (exp_sub_one_pos hd)]
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hd.ne')
  have h1 : Real.exp d * (d - 1 + Real.exp (-d)) = d * Real.exp d - Real.exp d + 1 := by
    rw [mul_add, mul_sub, mul_one, ← Real.exp_add]; simp; ring
  have : 0 < Real.exp d * (d - 1 + Real.exp (-d)) := mul_pos (Real.exp_pos d) (by linarith)
  linarith

/-- Strict positivity `0 < gammaMedianPairV d` for `0 < d`. -/
theorem gammaMedianPairV_pos {d : ℝ} (hd : 0 < d) : 0 < gammaMedianPairV d :=
  zero_lt_one.trans (one_lt_gammaMedianPairV hd)

/-- Ratio relation `gammaMedianPairV d = exp d * gammaMedianPairU d`. -/
theorem gammaMedianPairV_eq_exp_mul (d : ℝ) :
    gammaMedianPairV d = Real.exp d * gammaMedianPairU d := by
  rw [gammaMedianPairV_def, gammaMedianPairU_def]; ring

/-- Difference relation `gammaMedianPairV d - gammaMedianPairU d = d` for `0 < d`. -/
theorem gammaMedianPairV_sub_gammaMedianPairU {d : ℝ} (hd : 0 < d) :
    gammaMedianPairV d - gammaMedianPairU d = d := by
  rw [gammaMedianPairV_def, gammaMedianPairU_def]
  have hE := (exp_sub_one_pos hd).ne'; field_simp

/-- Equal-entropy identity `φ(u(d)) = ψ(d)` for `0 < d`. -/
theorem gammaMedianPhi_gammaMedianPairU_eq {d : ℝ} (hd : 0 < d) :
    gammaMedianPhi (gammaMedianPairU d) = gammaMedianPsi d := by
  rw [gammaMedianPsi_def, gammaMedianPhi_def, gammaMedianPhi_def,
    gammaMedianPairV_eq_exp_mul,
    Real.log_mul (Real.exp_pos d).ne' (gammaMedianPairU_pos hd).ne', Real.log_exp]
  linarith [gammaMedianPairV_sub_gammaMedianPairU hd, gammaMedianPairV_eq_exp_mul d]

/-- Derivative of `gammaMedianPairU` on `(0, ∞)`. -/
theorem hasDerivAt_gammaMedianPairU {d : ℝ} (hd : 0 < d) :
    HasDerivAt gammaMedianPairU (-(Real.exp d * (d - 1) + 1) / (Real.exp d - 1) ^ 2) d :=
  ((hasDerivAt_id' d).div ((Real.hasDerivAt_exp d).sub_const 1)
    (exp_sub_one_pos hd).ne').congr_deriv (by ring)

/-- Derivative of `gammaMedianPairV` on `(0, ∞)`. -/
theorem hasDerivAt_gammaMedianPairV {d : ℝ} (hd : 0 < d) :
    HasDerivAt gammaMedianPairV (Real.exp d * (Real.exp d - 1 - d) / (Real.exp d - 1) ^ 2) d := by
  have hnum : HasDerivAt (fun x ↦ x * Real.exp x) (1 * Real.exp d + d * Real.exp d) d :=
    (hasDerivAt_id' d).mul (Real.hasDerivAt_exp d)
  exact (hnum.div ((Real.hasDerivAt_exp d).sub_const 1) (exp_sub_one_pos hd).ne').congr_deriv
    (by ring)

private lemma hasDerivAt_gammaMedianPhi {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt gammaMedianPhi (1 - w⁻¹) w :=
  (((hasDerivAt_id' w).sub_const 1).sub (Real.hasDerivAt_log hw)).congr_deriv (by ring)

/-- Derivative of `gammaMedianPsi` on `(0, ∞)`. -/
theorem hasDerivAt_gammaMedianPsi {d : ℝ} (hd : 0 < d) :
    HasDerivAt gammaMedianPsi
      ((Real.exp d * (d - 1) + 1) * (Real.exp d - 1 - d) / (d * (Real.exp d - 1) ^ 2)) d := by
  refine ((hasDerivAt_gammaMedianPhi (gammaMedianPairV_pos hd).ne').comp d
    (hasDerivAt_gammaMedianPairV hd)).congr_deriv ?_
  have hE := (exp_sub_one_pos hd).ne'; have hd0 := hd.ne'; have hexp := (Real.exp_pos d).ne'
  rw [gammaMedianPairV_def]; field_simp; ring

/-- Positivity of the derivative expression of `gammaMedianPsi` on `(0, ∞)`. -/
theorem deriv_gammaMedianPsi_pos {d : ℝ} (hd : 0 < d) :
    0 < (Real.exp d * (d - 1) + 1) * (Real.exp d - 1 - d) / (d * (Real.exp d - 1) ^ 2) := by
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd)
  have hE := exp_sub_one_pos hd; positivity

/-- Strict monotonicity of `gammaMedianPsi` on `(0, ∞)`. -/
theorem strictMonoOn_gammaMedianPsi : StrictMonoOn gammaMedianPsi (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun d hd ↦ (hasDerivAt_gammaMedianPsi hd).continuousAt.continuousWithinAt) fun d hd ↦ ?_
  rw [interior_Ioi] at hd; rw [(hasDerivAt_gammaMedianPsi hd).deriv]
  exact deriv_gammaMedianPsi_pos hd

/-- Strict monotonicity of `gammaMedianPairV` on `(0, ∞)`. -/
theorem strictMonoOn_gammaMedianPairV : StrictMonoOn gammaMedianPairV (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun d hd ↦ (hasDerivAt_gammaMedianPairV hd).continuousAt.continuousWithinAt) fun d hd ↦ ?_
  rw [interior_Ioi] at hd; rw [(hasDerivAt_gammaMedianPairV hd).deriv]
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hE := exp_sub_one_pos hd; positivity

/-- Strict antitonicity of `gammaMedianPairU` on `(0, ∞)`. -/
theorem strictAntiOn_gammaMedianPairU : StrictAntiOn gammaMedianPairU (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun d hd ↦ (hasDerivAt_gammaMedianPairU hd).continuousAt.continuousWithinAt) fun d hd ↦ ?_
  rw [interior_Ioi] at hd; rw [(hasDerivAt_gammaMedianPairU hd).deriv]
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd)
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (exp_sub_one_pos hd))

/-- Right-hand limit `Tendsto gammaMedianPairU (𝓝[>] 0) (𝓝 1)`. -/
theorem tendsto_gammaMedianPairU_nhdsGT_zero : Tendsto gammaMedianPairU (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope : Tendsto (fun d : ℝ ↦ (Real.exp d - 1) / d) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hderiv.tendsto_slope_zero_right
  have hinv := hslope.inv₀ one_ne_zero; rw [inv_one] at hinv
  exact hinv.congr' (by filter_upwards [self_mem_nhdsWithin] with d _; simp [gammaMedianPairU_def])

/-- Right-hand limit `Tendsto gammaMedianPairV (𝓝[>] 0) (𝓝 1)`. -/
theorem tendsto_gammaMedianPairV_nhdsGT_zero : Tendsto gammaMedianPairV (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hmul := hexp.mul tendsto_gammaMedianPairU_nhdsGT_zero; rw [mul_one] at hmul
  exact hmul.congr fun d ↦ (gammaMedianPairV_eq_exp_mul d).symm

/-- Right-hand limit `Tendsto gammaMedianPsi (𝓝[>] 0) (𝓝 0)`. -/
theorem tendsto_gammaMedianPsi_nhdsGT_zero : Tendsto gammaMedianPsi (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt gammaMedianPhi 1 :=
    ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log one_ne_zero))
  have hcomp : Tendsto (gammaMedianPhi ∘ gammaMedianPairV) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.comp tendsto_gammaMedianPairV_nhdsGT_zero
  exact hcomp.congr fun d ↦ (gammaMedianPsi_def d).symm

/-- Strict positivity `0 < gammaMedianPsi d` for `0 < d`. -/
theorem gammaMedianPsi_pos {d : ℝ} (hd : 0 < d) : 0 < gammaMedianPsi d := by
  have hlt := strictMonoOn_gammaMedianPsi (half_pos hd) hd (half_lt_self hd)
  have hge : 0 ≤ gammaMedianPsi (d / 2) := le_of_tendsto tendsto_gammaMedianPsi_nhdsGT_zero <| by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with t ht
    exact (strictMonoOn_gammaMedianPsi ht.1 (half_pos hd) ht.2).le
  linarith

/-- Limit at infinity `Tendsto gammaMedianPairU atTop (𝓝 0)`. -/
theorem tendsto_gammaMedianPairU_atTop : Tendsto gammaMedianPairU atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun d : ℝ ↦ 2 / d) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd; exact (gammaMedianPairU_pos hd).le
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hq := Real.quadratic_le_exp_of_nonneg hd.le
    rw [gammaMedianPairU_def, div_le_div_iff₀ (exp_sub_one_pos hd) hd]; nlinarith

/-- Limit at infinity `Tendsto gammaMedianPairV atTop atTop`. -/
theorem tendsto_gammaMedianPairV_atTop : Tendsto gammaMedianPairV atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with d hd
  change d ≤ gammaMedianPairV d
  linarith [gammaMedianPairU_pos hd, gammaMedianPairV_sub_gammaMedianPairU hd]

/-- Derivative of `gammaScaledPairSum α x` on `(0, ∞)`. -/
theorem hasDerivAt_gammaScaledPairSum {α x d : ℝ} (hα : 0 < α) (hx : 0 < x) (hd : 0 < d) :
    HasDerivAt (gammaScaledPairSum α x)
      (x / (Real.Gamma α * (Real.exp d - 1) ^ 2) *
        ((x * gammaMedianPairU d) ^ (α - 1) * Real.exp (-(x * gammaMedianPairU d)) *
          (Real.exp d * (d - 1) + 1) *
          (Real.exp ((α - x) * d - Real.gammaLambda d) - 1))) d := by
  have hxu := mul_pos hx (gammaMedianPairU_pos hd)
  have hxv := mul_pos hx (gammaMedianPairV_pos hd)
  have hPv : HasDerivAt (fun y ↦ regularizedGamma α (x * gammaMedianPairV y))
      ((x * gammaMedianPairV d) ^ (α - 1) * Real.exp (-(x * gammaMedianPairV d)) / Real.Gamma α *
        (x * (Real.exp d * (Real.exp d - 1 - d) / (Real.exp d - 1) ^ 2))) d :=
    (hasDerivAt_regularizedGamma hα hxv).comp d ((hasDerivAt_gammaMedianPairV hd).const_mul x)
  have hPu : HasDerivAt (fun y ↦ regularizedGamma α (x * gammaMedianPairU y))
      ((x * gammaMedianPairU d) ^ (α - 1) * Real.exp (-(x * gammaMedianPairU d)) / Real.Gamma α *
        (x * (-(Real.exp d * (d - 1) + 1) / (Real.exp d - 1) ^ 2))) d :=
    (hasDerivAt_regularizedGamma hα hxu).comp d ((hasDerivAt_gammaMedianPairU hd).const_mul x)
  have hsum : HasDerivAt (gammaScaledPairSum α x) _ d := hPv.add hPu
  refine hsum.congr_deriv ?_
  have hrpow : (x * gammaMedianPairV d) ^ (α - 1) =
      Real.exp ((α - 1) * d) * (x * gammaMedianPairU d) ^ (α - 1) := by
    rw [show x * gammaMedianPairV d = Real.exp d * (x * gammaMedianPairU d) by
        rw [gammaMedianPairV_eq_exp_mul]; ring,
      Real.mul_rpow (Real.exp_pos d).le hxu.le, ← Real.exp_mul, mul_comm d (α - 1)]
  have hexp_diff : Real.exp (-(x * gammaMedianPairV d)) =
      Real.exp (-(x * gammaMedianPairU d)) * Real.exp (-(x * d)) := by
    rw [← Real.exp_add]; congr 1
    linear_combination -x * gammaMedianPairV_sub_gammaMedianPairU hd
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd)
  have hlam : Real.exp ((α - x) * d - Real.gammaLambda d) * (Real.exp d * (d - 1) + 1) =
      Real.exp ((α - 1) * d) * Real.exp (-(x * d)) * Real.exp d * (Real.exp d - 1 - d) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.gammaLambda_def,
      Real.exp_log (div_pos hA hB),
      show Real.exp ((α - x) * d) = Real.exp ((α - 1) * d) * Real.exp (-(x * d)) * Real.exp d by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    field_simp [hA.ne', hB.ne']
  rw [hrpow, hexp_diff]
  generalize (x * gammaMedianPairU d) ^ (α - 1) = P
  generalize Real.exp (-(x * gammaMedianPairU d)) = E
  generalize Real.exp ((α - x) * d - Real.gammaLambda d) = R at hlam ⊢
  generalize Real.exp (-(x * d)) = Ex at hlam ⊢
  generalize Real.exp ((α - 1) * d) = Ea at hlam ⊢
  have hΓ := (Real.Gamma_pos_of_pos hα).ne'; have hEd := (exp_sub_one_pos hd).ne'
  field_simp; linear_combination P * E * hlam.symm

/-- Right-hand limit `Tendsto (gammaScaledPairSum α x) (𝓝[>] 0) (𝓝 (2 * regularizedGamma α x))`. -/
theorem tendsto_gammaScaledPairSum_nhdsGT_zero {α x : ℝ} :
    Tendsto (gammaScaledPairSum α x) (𝓝[>] 0) (𝓝 (2 * regularizedGamma α x)) := by
  have hc : Tendsto (regularizedGamma α) (𝓝 (x * 1)) (𝓝 (regularizedGamma α (x * 1))) :=
    (continuous_regularizedGamma α).continuousAt.tendsto
  have hv := hc.comp ((tendsto_const_nhds (x := x)).mul tendsto_gammaMedianPairV_nhdsGT_zero)
  have hu := hc.comp ((tendsto_const_nhds (x := x)).mul tendsto_gammaMedianPairU_nhdsGT_zero)
  rw [mul_one] at hv hu; have hadd := hv.add hu; rwa [← two_mul] at hadd

/-- Limit at infinity `Tendsto (gammaScaledPairSum α x) atTop (𝓝 1)`. -/
theorem tendsto_gammaScaledPairSum_atTop {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Tendsto (gammaScaledPairSum α x) atTop (𝓝 1) := by
  have hv := (tendsto_regularizedGamma_atTop hα).comp
    (tendsto_gammaMedianPairV_atTop.const_mul_atTop hx)
  have hc : Tendsto (regularizedGamma α) (𝓝 (x * 0)) (𝓝 (regularizedGamma α (x * 0))) :=
    (continuous_regularizedGamma α).continuousAt.tendsto
  have hu := hc.comp ((tendsto_const_nhds (x := x)).mul tendsto_gammaMedianPairU_atTop)
  rw [mul_zero, regularizedGamma_eq_zero_of_nonpos_right α le_rfl] at hu
  have hadd := hv.add hu; rwa [add_zero] at hadd

private lemma gammaScaledPairSum_deriv_pos_of_lt {α x d : ℝ} (hα : 0 < α) (hx : 0 < x) (hd : 0 < d)
    (hlt : Real.gammaLambda d < (α - x) * d) :
    0 < deriv (gammaScaledPairSum α x) d := by
  rw [(hasDerivAt_gammaScaledPairSum hα hx hd).deriv]
  have hmu := mul_pos hx (gammaMedianPairU_pos hd)
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd)
  have hE := exp_sub_one_pos hd; have hΓ := Real.Gamma_pos_of_pos hα
  have hpow := Real.rpow_pos_of_pos hmu (α - 1)
  have hexp_gt : 0 < Real.exp ((α - x) * d - Real.gammaLambda d) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]; linarith
  positivity

private lemma gammaScaledPairSum_deriv_neg_of_gt {α x d : ℝ} (hα : 0 < α) (hx : 0 < x) (hd : 0 < d)
    (hgt : (α - x) * d < Real.gammaLambda d) :
    deriv (gammaScaledPairSum α x) d < 0 := by
  rw [(hasDerivAt_gammaScaledPairSum hα hx hd).deriv]
  have hmu := mul_pos hx (gammaMedianPairU_pos hd)
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd)
  have hE := exp_sub_one_pos hd; have hΓ := Real.Gamma_pos_of_pos hα
  have hpow := Real.rpow_pos_of_pos hmu (α - 1)
  have hexp_lt : Real.exp ((α - x) * d - Real.gammaLambda d) - 1 < 0 := by
    rw [sub_neg, Real.exp_lt_one_iff]; linarith
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hexp_lt)

/-- **Chen–Rubin lower bound** on `inverseRegularizedGamma α (1 / 2)`:
for every `α > 0`, `α - 1 / 3 < inverseRegularizedGamma α (1 / 2)`. -/
theorem sub_one_third_lt_inverseRegularizedGamma_one_half {α : ℝ} (hα : 0 < α) :
    α - 1 / 3 < inverseRegularizedGamma α (1 / 2) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set m := inverseRegularizedGamma α (1 / 2)
  have hm := inverseRegularizedGamma_pos hα hhalf
  have hPm := regularizedGamma_inverseRegularizedGamma hα hhalf
  by_contra hc; push Not at hc
  have hmono : StrictMonoOn (gammaScaledPairSum α m) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun d hd ↦ (hasDerivAt_gammaScaledPairSum hα hm hd).continuousAt.continuousWithinAt)
      fun d hd ↦ ?_
    rw [interior_Ioi] at hd; have hd0 : 0 < d := hd
    exact gammaScaledPairSum_deriv_pos_of_lt hα hm hd0
      (by linarith [Real.gammaLambda_lt_div_three hd0, show d / 3 ≤ (α - m) * d by nlinarith])
  have hlim0 : Tendsto (gammaScaledPairSum α m) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_gammaScaledPairSum_nhdsGT_zero (α := α) (x := m)
    rwa [hPm, mul_one_div_cancel (by norm_num)] at h
  have hge1 : 1 ≤ gammaScaledPairSum α m 1 := le_of_tendsto hlim0 <| by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd; exact (hmono hd.1 one_pos hd.2).le
  have hle1 : gammaScaledPairSum α m 2 ≤ 1 :=
    ge_of_tendsto (tendsto_gammaScaledPairSum_atTop hα hm) <| by
      filter_upwards [eventually_ge_atTop 2] with d hd
      exact hmono.monotoneOn two_pos (mem_Ioi.mpr (by linarith)) hd
  linarith [hmono one_pos two_pos one_lt_two]

/-- **Chen–Rubin upper bound** on `inverseRegularizedGamma α (1 / 2)`:
for every `α > 0`, `inverseRegularizedGamma α (1 / 2) < α`. -/
theorem inverseRegularizedGamma_one_half_lt_self {α : ℝ} (hα : 0 < α) :
    inverseRegularizedGamma α (1 / 2) < α := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set m := inverseRegularizedGamma α (1 / 2)
  have hm := inverseRegularizedGamma_pos hα hhalf
  have hPm := regularizedGamma_inverseRegularizedGamma hα hhalf
  by_contra hc; push Not at hc
  have hanti : StrictAntiOn (gammaScaledPairSum α m) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun d hd ↦ (hasDerivAt_gammaScaledPairSum hα hm hd).continuousAt.continuousWithinAt)
      fun d hd ↦ ?_
    rw [interior_Ioi] at hd; have hd0 : 0 < d := hd
    have hnonpos : (α - m) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
    exact gammaScaledPairSum_deriv_neg_of_gt hα hm hd0 (by linarith [Real.gammaLambda_pos hd0])
  have hlim0 : Tendsto (gammaScaledPairSum α m) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_gammaScaledPairSum_nhdsGT_zero (α := α) (x := m)
    rwa [hPm, mul_one_div_cancel (by norm_num)] at h
  have hle1 : gammaScaledPairSum α m 1 ≤ 1 := ge_of_tendsto hlim0 <| by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd; exact (hanti hd.1 one_pos hd.2).le
  have hge1 : 1 ≤ gammaScaledPairSum α m 2 :=
    le_of_tendsto (tendsto_gammaScaledPairSum_atTop hα hm) <| by
      filter_upwards [eventually_ge_atTop 2] with d hd
      exact hanti.antitoneOn two_pos (mem_Ioi.mpr (by linarith)) hd
  linarith [hanti one_pos two_pos one_lt_two]

/-- **Chen–Rubin lower bound** on the Gamma median `(gammaMeasure α r).quantile (1 / 2)`:
for `0 < α` and `0 < r`, `(α - 1 / 3) / r < (gammaMeasure α r).quantile (1 / 2)`. -/
theorem sub_one_third_div_lt_quantile_gammaMeasure_one_half {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (α - 1 / 3) / r < (gammaMeasure α r).quantile (1 / 2) := by
  rw [quantile_gammaMeasure hα hr]
  exact div_lt_div_of_pos_right (sub_one_third_lt_inverseRegularizedGamma_one_half hα) hr

/-- Unit-rate Chen–Rubin lower bound: `α - 1 / 3 < (gammaMeasure α 1).quantile (1 / 2)`. -/
theorem sub_one_third_lt_quantile_gammaMeasure_one_one_half {α : ℝ} (hα : 0 < α) :
    α - 1 / 3 < (gammaMeasure α 1).quantile (1 / 2) := by
  simpa using sub_one_third_div_lt_quantile_gammaMeasure_one_half hα one_pos

/-- **Chen–Rubin upper bound** on the Gamma median `(gammaMeasure α r).quantile (1 / 2)`:
for `0 < α` and `0 < r`, `(gammaMeasure α r).quantile (1 / 2) < α / r`. -/
theorem quantile_gammaMeasure_one_half_lt_div {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (gammaMeasure α r).quantile (1 / 2) < α / r := by
  rw [quantile_gammaMeasure hα hr]
  exact div_lt_div_of_pos_right (inverseRegularizedGamma_one_half_lt_self hα) hr

/-- Unit-rate Chen–Rubin upper bound: `(gammaMeasure α 1).quantile (1 / 2) < α`. -/
theorem quantile_gammaMeasure_one_one_half_lt_self {α : ℝ} (hα : 0 < α) :
    (gammaMeasure α 1).quantile (1 / 2) < α := by
  simpa using quantile_gammaMeasure_one_half_lt_div hα one_pos

/-- Concrete exponential witness (`α = 1`, `r = 1`): `(gammaMeasure 1 1).quantile (1 / 2) = log 2`,
satisfying `2 / 3 < log 2 < 1`. -/
theorem quantile_gammaMeasure_one_one_one_half :
    (gammaMeasure 1 1).quantile (1 / 2) = Real.log 2 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [← inverseRegularizedGamma_eq_quantile one_pos, inverseRegularizedGamma_one hhalf,
    show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]

/-- Strict paired-CDF bound at the median: for `α > 0` and `d > 0`,
`gammaScaledPairSum α (inverseRegularizedGamma α (1 / 2)) d < 1`. -/
theorem gammaScaledPairSum_median_lt_one {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    gammaScaledPairSum α (inverseRegularizedGamma α (1 / 2)) d < 1 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set m := inverseRegularizedGamma α (1 / 2)
  have hm := inverseRegularizedGamma_pos hα hhalf
  have hPm := regularizedGamma_inverseRegularizedGamma hα hhalf
  have hlim0 : Tendsto (gammaScaledPairSum α m) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_gammaScaledPairSum_nhdsGT_zero (α := α) (x := m)
    rwa [hPm, mul_one_div_cancel (by norm_num)] at h
  by_cases hc : α - m ≤ Real.gammaLambda d / d
  · have hanti : StrictAntiOn (gammaScaledPairSum α m) (Ioc 0 d) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 d)
        (fun s hs ↦ (hasDerivAt_gammaScaledPairSum hα hm hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ ?_
      rw [interior_Ioc] at hs; have hs0 : 0 < s := hs.1
      exact gammaScaledPairSum_deriv_neg_of_gt hα hm hs0
        ((lt_div_iff₀ hs0).mp (hc.trans_lt (Real.strictAntiOn_gammaLambda_div_self hs0 hd hs.2)))
    have hd2 := half_pos hd
    have h1 := hanti ⟨hd2, (half_lt_self hd).le⟩ ⟨hd, le_rfl⟩ (half_lt_self hd)
    have h2 : gammaScaledPairSum α m (d / 2) ≤ 1 := ge_of_tendsto hlim0 <| by
      filter_upwards [Ioo_mem_nhdsGT hd2] with s hs
      exact (hanti ⟨hs.1, hs.2.le.trans (half_lt_self hd).le⟩ ⟨hd2, (half_lt_self hd).le⟩ hs.2).le
    linarith
  · push Not at hc
    have hmono : StrictMonoOn (gammaScaledPairSum α m) (Ici d) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici d)
        (fun s hs ↦ (hasDerivAt_gammaScaledPairSum hα hm
          (lt_of_lt_of_le hd hs)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs; have hs0 : 0 < s := hd.trans hs
      exact gammaScaledPairSum_deriv_pos_of_lt hα hm hs0
        ((div_lt_iff₀ hs0).mp ((Real.strictAntiOn_gammaLambda_div_self hd hs0 hs).trans hc))
    have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (lt_add_one d)
    have h2 : gammaScaledPairSum α m (d + 1) ≤ 1 :=
      ge_of_tendsto (tendsto_gammaScaledPairSum_atTop hα hm) <| by
        filter_upwards [eventually_ge_atTop (d + 1)] with s hs
        exact hmono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs
    linarith

private lemma rpow_mul_exp_gammaMedianPairU_eq {x c d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    (x * gammaMedianPairU d) ^ (x + c - 1) * Real.exp (-(x * gammaMedianPairU d)) =
      x ^ (x + c - 1) * Real.exp (-x) * (gammaMedianPairU d) ^ (c - 1) *
        Real.exp (-(x * gammaMedianPsi d)) := by
  have hu := gammaMedianPairU_pos hd
  rw [Real.mul_rpow hx.le hu.le, show x + c - 1 = x + (c - 1) by ring, Real.rpow_add hu,
    Real.rpow_def_of_pos hu]
  have hexp : Real.exp (Real.log (gammaMedianPairU d) * x) * Real.exp (-(x * gammaMedianPairU d)) =
      Real.exp (-x) * Real.exp (-(x * gammaMedianPsi d)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hphi := gammaMedianPhi_gammaMedianPairU_eq hd
    rw [gammaMedianPhi_def] at hphi; linear_combination -x * hphi
  calc x ^ (x + (c - 1)) *
        (Real.exp (Real.log (gammaMedianPairU d) * x) * gammaMedianPairU d ^ (c - 1)) *
        Real.exp (-(x * gammaMedianPairU d))
      = x ^ (x + (c - 1)) * gammaMedianPairU d ^ (c - 1) *
          (Real.exp (Real.log (gammaMedianPairU d) * x) *
            Real.exp (-(x * gammaMedianPairU d))) := by ring
    _ = x ^ (x + (c - 1)) * Real.exp (-x) * gammaMedianPairU d ^ (c - 1) *
          Real.exp (-(x * gammaMedianPsi d)) := by rw [hexp]; ring

/-- **Large-shape median offset limit**:
`Tendsto (fun α ↦ α - (gammaMeasure α 1).quantile (1 / 2)) atTop (𝓝 (1 / 3))`. -/
theorem tendsto_sub_quantile_gammaMeasure_one_one_half_atTop :
    Tendsto (fun α ↦ α - (gammaMeasure α 1).quantile (1 / 2)) atTop (𝓝 (1 / 3)) := by
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hc0 : c ≤ 0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      linarith [quantile_gammaMeasure_one_one_half_lt_self hα]
    push Not at hc0
    have hd₀_ex : c ∈ (fun d ↦ Real.gammaLambda d / d) '' Ioi 0 :=
      isPreconnected_Ioi.intermediate_value_Ioo
        (le_principal_iff.mpr (Ioi_mem_atTop 0)) (le_principal_iff.mpr self_mem_nhdsWithin)
        (fun d hd ↦ ((Real.hasDerivAt_gammaLambda hd.ne').div
          (hasDerivAt_id' d) hd.ne').continuousAt.continuousWithinAt)
        Real.tendsto_gammaLambda_div_self_atTop Real.tendsto_gammaLambda_div_self_nhdsGT_zero
        ⟨hc0, hc⟩
    obtain ⟨d₀, (hd₀ : 0 < d₀), hd₀_eq⟩ := hd₀_ex
    dsimp only at hd₀_eq
    set α₁ := 1 + c
    have hα₁ : 0 < α₁ := by linarith
    set g₁ := gammaScaledPairSum α₁ 1
    have hg₁_anti : StrictAntiOn g₁ (Ioc 0 d₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 d₀)
        (fun s hs ↦
          (hasDerivAt_gammaScaledPairSum hα₁ one_pos hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ ?_
      rw [interior_Ioc] at hs
      have hs_gt : c * s < Real.gammaLambda s :=
        (lt_div_iff₀ hs.1).mp (hd₀_eq ▸ Real.strictAntiOn_gammaLambda_div_self hs.1 hd₀ hs.2)
      exact gammaScaledPairSum_deriv_neg_of_gt hα₁ one_pos hs.1 (by dsimp [α₁]; linarith)
    have hd4 : 0 < d₀ / 4 := by positivity
    have hd2 : 0 < d₀ / 2 := by positivity
    set A₀ := g₁ (d₀ / 4) - g₁ (d₀ / 2)
    have hA₀_pos : 0 < A₀ := sub_pos.mpr
      (hg₁_anti ⟨hd4, by linarith⟩ ⟨hd2, by linarith⟩ (by linarith))
    have hpsi_lt : gammaMedianPsi (d₀ / 2) < gammaMedianPsi d₀ :=
      strictMonoOn_gammaMedianPsi hd2 hd₀ (by linarith)
    have hgap : 0 < gammaMedianPsi d₀ - gammaMedianPsi (d₀ / 2) := sub_pos.mpr hpsi_lt
    have hexp_lim : Tendsto (fun α : ℝ ↦
        Real.exp (-((gammaMedianPsi d₀ - gammaMedianPsi (d₀ / 2)) * (α - c - 1)))) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right atTop (-(c + 1)) tendsto_id).const_mul_atTop hgap)).congr
        fun α ↦ by dsimp only [Function.comp_apply, id_eq]; congr 1; ring
    filter_upwards [eventually_gt_atTop (c + 2),
      hexp_lim.eventually (gt_mem_nhds (half_pos hA₀_pos))] with α hα_gt hexp_small
    set x := α - c
    have hx1 : 1 < x := by dsimp [x]; linarith
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hα0 : 0 < α := by linarith
    have hα_eq : α = x + c := by dsimp [x]; ring
    set g := gammaScaledPairSum α x
    set K := (x ^ α * Real.exp (-x) / Real.Gamma α) / (Real.exp (-1) / Real.Gamma α₁)
    have hK_pos : 0 < K := div_pos
      (div_pos (mul_pos (Real.rpow_pos_of_pos hx0 α) (Real.exp_pos _)) (Real.Gamma_pos_of_pos hα0))
      (div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos hα₁))
    have hderiv_rel : ∀ s : ℝ, 0 < s →
        deriv g s = K * Real.exp (-((x - 1) * gammaMedianPsi s)) * deriv g₁ s := fun s hs ↦ by
      rw [(hasDerivAt_gammaScaledPairSum hα0 hx0 hs).deriv,
        (hasDerivAt_gammaScaledPairSum hα₁ one_pos hs).deriv]
      have hid_x := rpow_mul_exp_gammaMedianPairU_eq (x := x) (c := c) (d := s) hx0 hs
      have hid_1 := rpow_mul_exp_gammaMedianPairU_eq (x := 1) (c := c) (d := s) one_pos hs
      rw [← hα_eq] at hid_x
      rw [show (1 : ℝ) + c = α₁ from rfl] at hid_1
      have hxpow : x ^ α = x * x ^ (α - 1) := by
        rw [mul_comm, ← Real.rpow_add_one hx0.ne', sub_add_cancel]
      rw [hid_x, hid_1, Real.one_rpow, one_mul, show α - x = c by dsimp [x]; ring,
        show α₁ - 1 = c by dsimp [α₁]; ring,
        show Real.exp (-(x * gammaMedianPsi s)) =
          Real.exp (-((x - 1) * gammaMedianPsi s)) * Real.exp (-(1 * gammaMedianPsi s)) by
          rw [← Real.exp_add]; congr 1; ring]
      dsimp only [K]; rw [hxpow]
      have hΓ := (Real.Gamma_pos_of_pos hα0).ne'
      have hΓ₁ := (Real.Gamma_pos_of_pos hα₁).ne'
      have hEd := (exp_sub_one_pos hs).ne'
      have he1 := (Real.exp_pos (-1)).ne'
      field_simp
    have hsign_neg : ∀ s ∈ Ioo (0 : ℝ) d₀, deriv g₁ s < 0 ∧ deriv g s < 0 := fun s hs ↦ by
      have hs_gt : c * s < Real.gammaLambda s :=
        (lt_div_iff₀ hs.1).mp (hd₀_eq ▸ Real.strictAntiOn_gammaLambda_div_self hs.1 hd₀ hs.2)
      have h1 := gammaScaledPairSum_deriv_neg_of_gt hα₁ one_pos hs.1 (by dsimp [α₁]; linarith)
      refine ⟨h1, ?_⟩
      rw [hderiv_rel s hs.1]
      exact mul_neg_of_pos_of_neg (mul_pos hK_pos (Real.exp_pos _)) h1
    have hsign_pos : ∀ s : ℝ, d₀ < s → 0 < deriv g₁ s ∧ 0 < deriv g s := fun s hs ↦ by
      have hs0 := hd₀.trans hs
      have hlt_div : Real.gammaLambda s / s < c := by
        have h1 := Real.strictAntiOn_gammaLambda_div_self hd₀ hs0 hs
        dsimp only at h1; linarith
      have hs_lt : Real.gammaLambda s < c * s := (div_lt_iff₀ hs0).mp hlt_div
      have h1 := gammaScaledPairSum_deriv_pos_of_lt hα₁ one_pos hs0 (by dsimp [α₁]; linarith)
      refine ⟨h1, ?_⟩
      rw [hderiv_rel s hs0]; positivity
    have hg_anti : StrictAntiOn g (Ioc 0 d₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 d₀)
        (fun s hs ↦ (hasDerivAt_gammaScaledPairSum hα0 hx0 hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ ?_
      rw [interior_Ioc] at hs; exact (hsign_neg s hs).2
    have hg₁_mono : StrictMonoOn g₁ (Ici d₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici d₀)
        (fun s hs ↦ (hasDerivAt_gammaScaledPairSum hα₁ one_pos
          (hd₀.trans_le hs)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs; exact (hsign_pos s hs).1
    have hg₁_le_one : ∀ R : ℝ, d₀ ≤ R → g₁ R ≤ 1 := fun R hR ↦ by
      refine ge_of_tendsto (tendsto_gammaScaledPairSum_atTop hα₁ one_pos) ?_
      filter_upwards [eventually_ge_atTop R] with s hs
      exact hg₁_mono.monotoneOn hR (hR.trans hs) hs
    have htail_cmp : ∀ R : ℝ, d₀ ≤ R →
        g R - g d₀ ≤ K * Real.exp (-((x - 1) * gammaMedianPsi d₀)) := fun R hR ↦ by
      set Cpos := K * Real.exp (-((x - 1) * gammaMedianPsi d₀))
      have hanti_F : AntitoneOn (fun s ↦ g s - Cpos * g₁ s) (Ici d₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici d₀)
          (fun s hs ↦ ((hasDerivAt_gammaScaledPairSum hα0 hx0 (hd₀.trans_le hs)).sub
            ((hasDerivAt_gammaScaledPairSum hα₁ one_pos (hd₀.trans_le hs)).const_mul
              Cpos)).continuousAt.continuousWithinAt)
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [interior_Ici] at hs
          exact ((hasDerivAt_gammaScaledPairSum hα0 hx0 (hd₀.trans hs)).sub
            ((hasDerivAt_gammaScaledPairSum hα₁ one_pos
              (hd₀.trans hs)).const_mul Cpos)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici] at hs
          have hs0 := hd₀.trans hs
          have hdf : HasDerivAt (fun t ↦ g t - Cpos * g₁ t) (deriv g s - Cpos * deriv g₁ s) s :=
            ((hasDerivAt_gammaScaledPairSum hα0 hx0 hs0).congr_deriv
              (hasDerivAt_gammaScaledPairSum hα0 hx0 hs0).deriv.symm).sub
              (((hasDerivAt_gammaScaledPairSum hα₁ one_pos hs0).congr_deriv
                (hasDerivAt_gammaScaledPairSum hα₁ one_pos hs0).deriv.symm).const_mul Cpos)
          rw [hdf.deriv, hderiv_rel s hs0]
          have hpsi_ge : gammaMedianPsi d₀ ≤ gammaMedianPsi s :=
            (strictMonoOn_gammaMedianPsi hd₀ hs0 hs).le
          have hexp_le : Real.exp (-((x - 1) * gammaMedianPsi s)) ≤
              Real.exp (-((x - 1) * gammaMedianPsi d₀)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hd1_pos := (hsign_pos s hs).1.le
          have hmul : K * Real.exp (-((x - 1) * gammaMedianPsi s)) * deriv g₁ s ≤
              Cpos * deriv g₁ s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hK_pos.le) hd1_pos
          linarith
      have h1 := hanti_F (mem_Ici.mpr le_rfl) hR hR
      dsimp only at h1
      have hg₁0 : 0 ≤ g₁ d₀ :=
        add_nonneg (regularizedGamma_nonneg _ _) (regularizedGamma_nonneg _ _)
      have hg₁R : g₁ R - g₁ d₀ ≤ 1 := by linarith [hg₁_le_one R hR]
      have hC_pos : 0 < Cpos := mul_pos hK_pos (Real.exp_pos _)
      nlinarith
    have hmid_cmp : g (d₀ / 2) - g (d₀ / 4) ≤
        -(K * Real.exp (-((x - 1) * gammaMedianPsi (d₀ / 2))) * A₀) := by
      set Cneg := K * Real.exp (-((x - 1) * gammaMedianPsi (d₀ / 2)))
      have hanti_F : AntitoneOn (fun s ↦ g s - Cneg * g₁ s) (Icc (d₀ / 4) (d₀ / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (d₀ / 4) (d₀ / 2))
          (fun s hs ↦ ((hasDerivAt_gammaScaledPairSum hα0 hx0 (hd4.trans_le hs.1)).sub
            ((hasDerivAt_gammaScaledPairSum hα₁ one_pos (hd4.trans_le hs.1)).const_mul
              Cneg)).continuousAt.continuousWithinAt)
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [interior_Icc] at hs
          exact ((hasDerivAt_gammaScaledPairSum hα0 hx0 (hd4.trans hs.1)).sub
            ((hasDerivAt_gammaScaledPairSum hα₁ one_pos
              (hd4.trans hs.1)).const_mul Cneg)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hs
          have hs0 := hd4.trans hs.1
          have hdf : HasDerivAt (fun t ↦ g t - Cneg * g₁ t) (deriv g s - Cneg * deriv g₁ s) s :=
            ((hasDerivAt_gammaScaledPairSum hα0 hx0 hs0).congr_deriv
              (hasDerivAt_gammaScaledPairSum hα0 hx0 hs0).deriv.symm).sub
              (((hasDerivAt_gammaScaledPairSum hα₁ one_pos hs0).congr_deriv
                (hasDerivAt_gammaScaledPairSum hα₁ one_pos hs0).deriv.symm).const_mul Cneg)
          rw [hdf.deriv, hderiv_rel s hs0]
          have hpsi_le : gammaMedianPsi s ≤ gammaMedianPsi (d₀ / 2) :=
            (strictMonoOn_gammaMedianPsi hs0 hd2 hs.2).le
          have hexp_ge : Real.exp (-((x - 1) * gammaMedianPsi (d₀ / 2))) ≤
              Real.exp (-((x - 1) * gammaMedianPsi s)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hd1_neg := (hsign_neg s ⟨hs0, hs.2.trans (by linarith)⟩).1.le
          have hmul : K * Real.exp (-((x - 1) * gammaMedianPsi s)) * deriv g₁ s ≤
              Cneg * deriv g₁ s :=
            mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hexp_ge hK_pos.le) hd1_neg
          linarith
      have h1 := hanti_F ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      dsimp only [A₀] at h1 ⊢; linarith
    set E₂ := Real.exp (-((x - 1) * gammaMedianPsi (d₀ / 2)))
    have hE_ratio : Real.exp (-((x - 1) * gammaMedianPsi d₀)) < E₂ * (A₀ / 2) := by
      have hsplit_exp : Real.exp (-((x - 1) * gammaMedianPsi d₀)) =
          E₂ * Real.exp (-((gammaMedianPsi d₀ - gammaMedianPsi (d₀ / 2)) * (α - c - 1))) := by
        dsimp only [E₂, x]; rw [← Real.exp_add]; congr 1; ring
      rw [hsplit_exp]; exact mul_lt_mul_of_pos_left hexp_small (Real.exp_pos _)
    have hR_bound : ∀ R : ℝ, d₀ ≤ R →
        g R - g (d₀ / 4) ≤ -(K * E₂ * (A₀ / 2)) := fun R hR ↦ by
      have h1 := htail_cmp R hR
      have h2 : g d₀ ≤ g (d₀ / 2) :=
        (hg_anti ⟨hd2, by linarith⟩ ⟨hd₀, le_rfl⟩ (by linarith)).le
      linarith [mul_lt_mul_of_pos_left hE_ratio hK_pos, hmid_cmp]
    have hlim_R : 1 - g (d₀ / 4) ≤ -(K * E₂ * (A₀ / 2)) :=
      le_of_tendsto ((tendsto_gammaScaledPairSum_atTop hα0 hx0).sub_const (g (d₀ / 4))) <| by
        filter_upwards [eventually_ge_atTop d₀] with R hR
        exact hR_bound R hR
    have hlim_0 : g (d₀ / 4) ≤ 2 * regularizedGamma α x :=
      ge_of_tendsto (tendsto_gammaScaledPairSum_nhdsGT_zero (α := α) (x := x)) <| by
        filter_upwards [Ioo_mem_nhdsGT hd4] with ε hε
        exact (hg_anti ⟨hε.1, by linarith [hε.2]⟩ ⟨hd4, by linarith⟩ hε.2).le
    have hKE_pos : 0 < K * E₂ * (A₀ / 2) := by positivity
    have hPx_gt : 1 / 2 < regularizedGamma α x := by linarith
    have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hm_lt_x : inverseRegularizedGamma α (1 / 2) < x := by
      by_contra hge; push Not at hge
      have hle := regularizedGamma_monotone α hge
      rw [regularizedGamma_inverseRegularizedGamma hα0 hhalf] at hle; linarith
    rw [← inverseRegularizedGamma_eq_quantile hα0]; dsimp only [x] at hm_lt_x; linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    linarith [sub_one_third_lt_quantile_gammaMeasure_one_one_half hα]

/-- **Large-shape median ratio limit**:
`Tendsto (fun α ↦ (gammaMeasure α 1).quantile (1 / 2) / α) atTop (𝓝 1)`. -/
theorem tendsto_quantile_gammaMeasure_one_one_half_div_self_atTop :
    Tendsto (fun α ↦ (gammaMeasure α 1).quantile (1 / 2) / α) atTop (𝓝 1) := by
  have h1 : Tendsto (fun α : ℝ ↦
      1 - (α - (gammaMeasure α 1).quantile (1 / 2)) * α⁻¹) atTop (𝓝 (1 - 1 / 3 * 0)) :=
    tendsto_const_nhds.sub
      (tendsto_sub_quantile_gammaMeasure_one_one_half_atTop.mul tendsto_inv_atTop_zero)
  simp only [mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  field_simp [hα.ne']; ring

end ProbabilityTheory

end
