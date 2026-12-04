module

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.Defs
public import PaperLib.Probability.StatisticalMechanics.IsingCorrelation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Diluted Edwards–Anderson High-Temperature Expansion

Foundational elementary logarithmic/hyperbolic inequalities, the paramagnetic replica-symmetric
free energy $\Phi_{\mathrm{RS}, 0}(\beta, d)$, and the algebraic high-temperature cluster
expansion for the diluted Edwards–Anderson model under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.tanhHalf`: hyperbolic-tangent coupling factor $\tanh(\beta x / 2)$.
- `PaperLib.ProbabilityTheory.eaLogCoshMean`, `PaperLib.ProbabilityTheory.phiRS0`:
  $\mathbb{E}[\ln \cosh(\beta J / 2)]$ and
  $\Phi_{\mathrm{RS}, 0}(\beta, d) = \ln 2 + \frac{d}{2} \mathbb{E}[\ln \cosh(\beta J / 2)]$.
- `PaperLib.ProbabilityTheory.spinGlassNormPartition`: normalized high-temperature partition
  function $\widetilde{Z}_{G, J, \beta}$.

## Main results

- `PaperLib.ProbabilityTheory.log_one_add_le_cubic`,
  `PaperLib.ProbabilityTheory.neg_log_one_sub_le`,
  `PaperLib.ProbabilityTheory.hasSum_pow_div_neg_half_log_one_sub_sq`: elementary logarithmic Taylor
  inequalities and power-series expansion.
- `PaperLib.ProbabilityTheory.analyticAt_phiRS0`,
  `PaperLib.ProbabilityTheory.integral_tanhHalf_gaussianReal`,
  `PaperLib.ProbabilityTheory.integral_tanhHalf_sq_gaussianReal`: real-analyticity of
  $\Phi_{\mathrm{RS}, 0}$ and first/second Gaussian moments of $\theta_\beta$.
- `PaperLib.ProbabilityTheory.spinGlassIndPartition_eq_mul_spinGlassNormPartition`,
  `PaperLib.ProbabilityTheory.integral_spinGlassNormPartition_eq_one`,
  `PaperLib.ProbabilityTheory.integral_log_spinGlassNormPartition_nonpos`,
  `PaperLib.ProbabilityTheory.integral_log_spinGlassIndPartition_eq`: unit mean
  $\mathbb{E}_J[\widetilde{Z}] = 1$, Jensen upper bound $\mathbb{E}_J[\ln \widetilde{Z}] \le 0$,
  and the exact quenched log-partition split.

## References

- F. Guerra and F. L. Toninelli (2004), *The high temperature region of the Viana–Bray diluted
  spin glass model*, J. Stat. Phys. 115, 531–555.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary logarithmic bounds -/

section ElementaryBounds

/-- For every `x > -1`, `Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt f (t ^ 3 / (1 + t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have hsub := (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
      have hadd := hsub.fun_add ((hasDerivAt_pow 3 t).div_const 3)
      refine hadd.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have hp : 1 + t ≠ 0 := by linarith
      simpa using ((hasDerivAt_id t).const_add 1).log hp
    refine (h1.fun_sub h2).congr_deriv ?_
    have hp : 1 + t ≠ 0 := by linarith
    field_simp [hp]
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hnonneg : 0 ≤ f x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hmono : MonotoneOn f (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · intro t ht
          exact ((hderiv t (by linarith [ht.1])).continuousAt).continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have ht1 : 0 < 1 + t := by linarith [ht.1]
          rw [(hderiv t (by linarith [ht.1])).deriv]
          exact div_nonneg (pow_nonneg ht0 3) ht1.le
      rw [← hf0]
      exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    · have hanti : AntitoneOn f (Set.Icc x 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x 0) ?_ ?_ ?_
        · intro t ht
          exact ((hderiv t (by linarith [ht.1])).continuousAt).continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : t ≤ 0 := ht.2.le
          have ht1 : 0 < 1 + t := by linarith [ht.1]
          rw [(hderiv t (by linarith [ht.1])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) ht0) ht1.le
      rw [← hf0]
      exact hanti ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
  change 0 ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x) at hnonneg
  linarith

/-- For `0 ≤ u ≤ 1 / 2`, `-Real.log (1 - u) ≤ u + u ^ 2`. -/
theorem neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, t < 1 → HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log ht1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    refine (((h1.fun_add (hasDerivAt_id t)).fun_add h2)).congr_deriv ?_
    field_simp [ht1]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · intro t ht
      exact ((hderiv t (by linarith [ht.2])).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (by linarith [ht.2])).deriv]
      have ht0 : 0 ≤ t := ht.1.le
      have ht2 : t ≤ 1 / 2 := ht.2.le
      exact div_nonneg (mul_nonneg ht0 (by linarith)) (by linarith)
  have hge : 0 ≤ g u := by
    rw [← hg0]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  change 0 ≤ Real.log (1 - u) + u + u ^ 2 at hge
  linarith

/-- Power series expansion of `-(1 / 2) * Real.log (1 - x ^ 2)` for `|x| < 1`. -/
theorem hasSum_pow_div_neg_half_log_one_sub_sq {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ x ^ (2 * (m + 1)) / (2 * (m + 1) : ℝ))
      (-((1 / 2 : ℝ) * Real.log (1 - x ^ 2))) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hx2).div_const 2
  have heq : (fun m : ℕ ↦ (x ^ 2) ^ (m + 1) / ((m : ℝ) + 1) / 2) =
      fun m : ℕ ↦ x ^ (2 * (m + 1)) / (2 * (m + 1) : ℝ) := by
    ext m
    rw [← pow_mul, div_div]
    congr 1
    ring
  rw [heq] at hs
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs

end ElementaryBounds

/-! ### 2. Hyperbolic-tangent coupling factor and paramagnetic RS free energy -/

section ParamagneticRS

/-- Hyperbolic-tangent coupling factor `tanhHalf β x = Real.tanh (β * x / 2)`. -/
def tanhHalf (β x : ℝ) : ℝ := Real.tanh (β * x / 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.tanhHalf`. -/
theorem tanhHalf_def (β x : ℝ) : tanhHalf β x = Real.tanh (β * x / 2) := by rfl

/-- Symmetry under negation: `tanhHalf β (-x) = -tanhHalf β x`. -/
@[simp, grind =]
theorem tanhHalf_neg (β x : ℝ) : tanhHalf β (-x) = -tanhHalf β x := by
  simp [tanhHalf_def, mul_neg, neg_div, Real.tanh_neg]

/-- Exponential-ratio formula `tanhHalf β x = (exp (β * x) - 1) / (exp (β * x) + 1)`. -/
theorem tanhHalf_eq_exp_sub_div (β x : ℝ) :
    tanhHalf β x = (Real.exp (β * x) - 1) / (Real.exp (β * x) + 1) := by
  rw [tanhHalf_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp (β * x / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hden1 : Real.exp (β * x / 2) + Real.exp (-(β * x / 2)) ≠ 0 := by positivity
  have hden2 : Real.exp (β * x) + 1 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ two_ne_zero]
  have hexp : Real.exp (β * x) = Real.exp (β * x / 2) * Real.exp (β * x / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hneg : Real.exp (-(β * x / 2)) = (Real.exp (β * x / 2))⁻¹ := Real.exp_neg _
  rw [hexp, hneg]
  field_simp [hpos, hden1, hden2]

/-- Squared identity `tanhHalf β x ^ 2 = ((1 - exp (β * x)) / (1 + exp (β * x))) ^ 2`. -/
theorem tanhHalf_sq_eq (β x : ℝ) :
    tanhHalf β x ^ 2 = ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 := by
  rw [tanhHalf_eq_exp_sub_div]
  have hpos : Real.exp (β * x) + 1 ≠ 0 := by positivity
  have hpos' : 1 + Real.exp (β * x) ≠ 0 := by positivity
  field_simp [hpos, hpos']
  ring

/-- Strict bound `|tanhHalf β x| < 1` for all `β, x : ℝ`. -/
theorem abs_tanhHalf_lt_one (β x : ℝ) : |tanhHalf β x| < 1 := by
  have hsq : tanhHalf β x ^ 2 < 1 := by
    rw [tanhHalf_sq_eq]
    exact ksIntegrand_lt_one β x
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (tanhHalf β x)]

/-- Non-strict bound `|tanhHalf β x| ≤ 1`. -/
theorem abs_tanhHalf_le_one (β x : ℝ) : |tanhHalf β x| ≤ 1 :=
  (abs_tanhHalf_lt_one β x).le

/-- Identity `1 - tanhHalf β x ^ 2 = (Real.cosh (β * x / 2))⁻¹ ^ 2`. -/
theorem one_sub_tanhHalf_sq (β x : ℝ) :
    1 - tanhHalf β x ^ 2 = (Real.cosh (β * x / 2))⁻¹ ^ 2 := by
  rw [tanhHalf_def, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh (β * x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq (β * x / 2)
  field_simp [hcosh]
  linarith

private lemma tanh_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_nonneg ?_ (Real.cosh_pos y).le
  rw [Real.sinh_eq]
  have h1 : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Exponential lower bound `Real.exp (-|β * x|) ≤ 1 - |tanhHalf β x|`. -/
theorem exp_neg_abs_le_one_sub_abs_tanhHalf (β x : ℝ) :
    Real.exp (-|β * x|) ≤ 1 - |tanhHalf β x| := by
  have hth : |tanhHalf β x| = Real.tanh (|β * x| / 2) := by
    rw [tanhHalf_def]
    rcases le_or_gt 0 (β * x) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (tanh_nonneg_of_nonneg (by positivity))]
    · have hneg_val : Real.tanh (β * x / 2) = -Real.tanh (-(β * x / 2)) := by
        rw [Real.tanh_neg, neg_neg]
      rw [abs_of_neg h, show -(β * x) / 2 = -(β * x / 2) by ring, hneg_val, abs_neg,
        abs_of_nonneg (tanh_nonneg_of_nonneg (by linarith))]
  rw [hth, Real.tanh_eq_sinh_div_cosh]
  set t : ℝ := |β * x| / 2
  have hcosh : Real.cosh t > 0 := Real.cosh_pos t
  have hid : 1 - Real.sinh t / Real.cosh t = Real.exp (-t) / Real.cosh t := by
    have hs := Real.cosh_sub_sinh t
    field_simp [hcosh.ne']
    exact hs
  rw [hid, show |β * x| = 2 * t by ring]
  have hcle : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]
    have he1 : Real.exp (-t) ≤ Real.exp t :=
      Real.exp_le_exp.mpr (by linarith [show 0 ≤ t by positivity])
    linarith
  calc Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; ring_nf
    _ = Real.exp (-t) / Real.exp t := by rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (-t) / Real.cosh t := by gcongr

/-- Logarithmic bound `-Real.log (1 - |tanhHalf β x|) ≤ |β * x|`. -/
theorem neg_log_one_sub_abs_tanhHalf_le (β x : ℝ) :
    -Real.log (1 - |tanhHalf β x|) ≤ |β * x| := by
  have h1 : Real.exp (-|β * x|) ≤ 1 - |tanhHalf β x| := exp_neg_abs_le_one_sub_abs_tanhHalf β x
  have hlog := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at hlog
  linarith

/-- Logarithmic bound `-(1 / 2) * Real.log (1 - tanhHalf β x ^ 2) ≤ |β * x|`. -/
theorem neg_half_log_one_sub_tanhHalf_sq_le (β x : ℝ) :
    -((1 / 2 : ℝ) * Real.log (1 - tanhHalf β x ^ 2)) ≤ |β * x| := by
  have hlt : |tanhHalf β x| < 1 := abs_tanhHalf_lt_one β x
  have h1 : 1 - |tanhHalf β x| ≤ 1 - tanhHalf β x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (tanhHalf β x)]
  have hpos : 0 < 1 - |tanhHalf β x| := sub_pos.mpr hlt
  have hlog : Real.log (1 - |tanhHalf β x|) ≤ Real.log (1 - tanhHalf β x ^ 2) :=
    Real.log_le_log hpos h1
  have hnonpos : Real.log (1 - tanhHalf β x ^ 2) ≤ 0 := by
    refine Real.log_nonpos ?_ (by linarith [sq_nonneg (tanhHalf β x)])
    have := sq_abs (tanhHalf β x)
    nlinarith
  linarith [neg_log_one_sub_abs_tanhHalf_le β x]

/-- Measurability of `x ↦ tanhHalf β x`. -/
@[fun_prop]
theorem measurable_tanhHalf (β : ℝ) : Measurable (tanhHalf β) := by
  have h : tanhHalf β = fun x ↦ (Real.exp (β * x) - 1) / (Real.exp (β * x) + 1) :=
    funext (tanhHalf_eq_exp_sub_div β)
  rw [h]
  fun_prop

/-- Integrability of `x ↦ tanhHalf β x` against `gaussianReal 0 1`. -/
theorem integrable_tanhHalf (β : ℝ) : Integrable (tanhHalf β) (gaussianReal 0 1) :=
  Integrable.of_bound (measurable_tanhHalf β).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_tanhHalf_le_one β x)

/-- By oddness and Gaussian symmetry, `∫ x, tanhHalf β x ∂gaussianReal 0 1 = 0`. -/
@[simp]
theorem integral_tanhHalf_gaussianReal (β : ℝ) :
    ∫ x : ℝ, tanhHalf β x ∂gaussianReal 0 1 = 0 := by
  have hneg : (gaussianReal (0 : ℝ) 1).map (-id : ℝ → ℝ) = gaussianReal 0 1 := by
    have hlaw : HasLaw (-id : ℝ → ℝ) (gaussianReal (-0) 1) (gaussianReal 0 1) :=
      gaussianReal_neg ⟨aemeasurable_id, by simp⟩
    simpa using hlaw.map_eq
  have heq : ∫ x : ℝ, tanhHalf β x ∂gaussianReal 0 1 =
      ∫ x : ℝ, tanhHalf β (-x) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hneg]
    exact integral_map (measurable_neg.comp measurable_id).aemeasurable
      (measurable_tanhHalf β).aestronglyMeasurable
  simp_rw [tanhHalf_neg, integral_neg] at heq
  linarith

/-- Second moment of `tanhHalf β` under `gaussianReal 0 1` equals `(eaThreshold β).toReal⁻¹`
for `β > 0`. -/
theorem integral_tanhHalf_sq_gaussianReal {β : ℝ} (hβ : 0 < β) :
    ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1 = (eaThreshold β).toReal⁻¹ := by
  have hlt_top : eaThreshold β < ⊤ := eaThreshold_lt_top hβ
  have hpos_ea : 0 < eaThreshold β := zero_lt_one.trans (one_lt_eaThreshold β)
  have hpos_toReal : 0 < (eaThreshold β).toReal := ENNReal.toReal_pos hpos_ea.ne' hlt_top.ne
  have hinv : ENNReal.ofReal (∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1) = (eaThreshold β)⁻¹ := by
    simp_rw [tanhHalf_sq_eq]
    rw [eaThreshold_def, ksThreshold_def, inv_inv]
  rw [← ENNReal.ofReal_toReal hlt_top.ne, ← ENNReal.ofReal_inv_of_pos hpos_toReal] at hinv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (inv_nonneg.mpr hpos_toReal.le)).mp hinv

private lemma log_cosh_nonneg (t : ℝ) : 0 ≤ Real.log (Real.cosh t) := by
  refine Real.log_nonneg ?_
  rw [Real.cosh_eq]
  have h1 : (2 : ℝ) ≤ Real.exp t + Real.exp (-t) := by
    have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp t - 1), Real.exp_pos t, Real.exp_pos (-t)]
  linarith

private lemma log_cosh_le_abs (t : ℝ) : Real.log (Real.cosh t) ≤ |t| := by
  have hle : Real.cosh t ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
    have h2 : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
    linarith
  have hlog := Real.log_le_log (Real.cosh_pos t) hle
  rwa [Real.log_exp] at hlog

/-- Integrability of `x ↦ Real.log (Real.cosh (β * x / 2))` against `gaussianReal 0 1`. -/
theorem integrable_log_cosh_half (β : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log (Real.cosh (β * x / 2))) (gaussianReal 0 1) := by
  have hid : Integrable (fun x : ℝ ↦ |β / 2| * ‖x‖) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β / 2|
  have hmeas : Measurable (fun x : ℝ ↦ Real.log (Real.cosh (β * x / 2))) :=
    (Continuous.log (by fun_prop) fun x ↦ (Real.cosh_pos _).ne').measurable
  refine hid.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (log_cosh_nonneg _)]
  calc Real.log (Real.cosh (β * x / 2))
      ≤ |β * x / 2| := log_cosh_le_abs _
    _ = |β / 2| * ‖x‖ := by rw [Real.norm_eq_abs, ← abs_mul]; ring_nf

/-- Gaussian expectation `eaLogCoshMean β = ∫ x, Real.log (Real.cosh (β * x / 2)) ∂N(0,1)`. -/
def eaLogCoshMean (β : ℝ) : ℝ :=
  ∫ x : ℝ, Real.log (Real.cosh (β * x / 2)) ∂gaussianReal 0 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaLogCoshMean`. -/
theorem eaLogCoshMean_def (β : ℝ) :
    eaLogCoshMean β = ∫ x : ℝ, Real.log (Real.cosh (β * x / 2)) ∂gaussianReal 0 1 := by rfl

/-- Nonnegativity of `eaLogCoshMean β`. -/
theorem eaLogCoshMean_nonneg (β : ℝ) : 0 ≤ eaLogCoshMean β :=
  integral_nonneg fun _ ↦ log_cosh_nonneg _

/-- Paramagnetic replica-symmetric free energy
`phiRS0 β d = Real.log 2 + (d / 2) * eaLogCoshMean β`. -/
def phiRS0 (β d : ℝ) : ℝ :=
  Real.log 2 + (d / 2) * eaLogCoshMean β

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.phiRS0`. -/
theorem phiRS0_def (β d : ℝ) : phiRS0 β d = Real.log 2 + (d / 2) * eaLogCoshMean β := by rfl

/-- The affine function `d ↦ phiRS0 β d` is real-analytic at every `d : ℝ`. -/
theorem analyticAt_phiRS0 (β d : ℝ) : AnalyticAt ℝ (phiRS0 β) d := by
  have hfn : phiRS0 β = fun x : ℝ ↦ Real.log 2 + (x / 2) * eaLogCoshMean β :=
    funext (phiRS0_def β)
  rw [hfn]
  exact analyticAt_const.add
    (((analyticAt_id (𝕜 := ℝ)).fun_div analyticAt_const (by norm_num)).mul analyticAt_const)

end ParamagneticRS

/-! ### 3. High-temperature expansion of the normalized partition function -/

section HighTempPartition

private noncomputable def graphEdgeFinsetNoInst {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (· ∈ G.edgeSet)
  Finset.univ.filter fun e : Sym2 V ↦ e ∈ G.edgeSet

private lemma graphEdgeFinsetNoInst_eq_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    graphEdgeFinsetNoInst G = G.edgeFinset := by
  classical
  ext e
  simp [graphEdgeFinsetNoInst, SimpleGraph.mem_edgeFinset]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- Normalized high-temperature partition function
`2⁻ⁿ ∑_σ ∏_{e ∈ E(G)} (1 + tanh(β J_e / 2) σ_e)`. -/
def spinGlassNormPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) : ℝ :=
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ σ : V → Bool,
    ∏ e ∈ graphEdgeFinsetNoInst G, (1 + tanhHalf β (J e) * edgeSpinProd σ e)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.spinGlassNormPartition`. -/
theorem spinGlassNormPartition_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) [Fintype G.edgeSet] :
    spinGlassNormPartition G J β =
      let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
      (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ σ : V → Bool,
        ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e) := by
  unfold spinGlassNormPartition
  dsimp only
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [graphEdgeFinsetNoInst_eq_edgeFinset]

private lemma one_add_tanhHalf_mul_edgeSpinProd_pos {V : Type*} (β J_e : ℝ)
    (σ : V → Bool) (e : Sym2 V) : 0 < 1 + tanhHalf β J_e * edgeSpinProd σ e := by
  have h1 : |tanhHalf β J_e * edgeSpinProd σ e| < 1 := by
    rw [abs_mul, abs_edgeSpinProd, mul_one]
    exact abs_tanhHalf_lt_one β J_e
  linarith [(abs_lt.mp h1).1]

/-- Strict positivity of `spinGlassNormPartition G J β`. -/
theorem spinGlassNormPartition_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) : 0 < spinGlassNormPartition G J β := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [spinGlassNormPartition_def]
  refine mul_pos (pow_pos (by norm_num) _) (Finset.sum_pos (fun σ _ ↦ ?_) Finset.univ_nonempty)
  exact Finset.prod_pos fun e _ ↦ one_add_tanhHalf_mul_edgeSpinProd_pos β (J e) σ e

/-- Lower bound `∏_{e ∈ E(G)} exp(-|β * J e|) ≤ spinGlassNormPartition G J β`. -/
theorem prod_exp_neg_abs_le_spinGlassNormPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (J : Sym2 V → ℝ) (β : ℝ) :
    (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) ≤ spinGlassNormPartition G J β := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [spinGlassNormPartition_def]
  have hfac : ∀ (e : Sym2 V) (σ : V → Bool),
      Real.exp (-|β * J e|) ≤ 1 + tanhHalf β (J e) * edgeSpinProd σ e := fun e σ ↦ by
    have hlow : 1 - |tanhHalf β (J e)| ≤ 1 + tanhHalf β (J e) * edgeSpinProd σ e := by
      have habs : |tanhHalf β (J e) * edgeSpinProd σ e| = |tanhHalf β (J e)| := by
        rw [abs_mul, abs_edgeSpinProd, mul_one]
      linarith [(abs_le.mp habs.le).1]
    exact (exp_neg_abs_le_one_sub_abs_tanhHalf β (J e)).trans hlow
  have hterm : ∀ σ : V → Bool, (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) ≤
      ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e) := fun σ ↦
    prod_le_prod_nonneg G.edgeFinset (fun e _ ↦ (Real.exp_pos _).le) fun e _ ↦ hfac e σ
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, show Nat.card Bool = 2 from by simp,
      ← Fintype.card_eq_nat_card, Nat.cast_pow, Nat.cast_ofNat]
  have hsum : (2 : ℝ) ^ Fintype.card V * (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) ≤
      ∑ σ : V → Bool, ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e) := by
    calc (2 : ℝ) ^ Fintype.card V * (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|))
        = ∑ _σ : V → Bool, (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ ≤ ∑ σ : V → Bool, ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e) :=
            Finset.sum_le_sum fun σ _ ↦ hterm σ
  calc (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|))
      = (2 : ℝ)⁻¹ ^ Fintype.card V *
          ((2 : ℝ) ^ Fintype.card V * (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|))) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    _ ≤ (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ σ : V → Bool,
          ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e) := by gcongr

/-- Upper bound `spinGlassNormPartition G J β ≤ 2 ^ G.edgeFinset.card`. -/
theorem spinGlassNormPartition_le_two_pow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (J : Sym2 V → ℝ) (β : ℝ) :
    spinGlassNormPartition G J β ≤ (2 : ℝ) ^ G.edgeFinset.card := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [spinGlassNormPartition_def]
  have hterm : ∀ σ : V → Bool,
      (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) ≤
        (2 : ℝ) ^ G.edgeFinset.card := fun σ ↦ by
    calc ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)
        ≤ ∏ _e ∈ G.edgeFinset, (2 : ℝ) := by
          refine prod_le_prod_nonneg G.edgeFinset (fun e _ ↦
            (one_add_tanhHalf_mul_edgeSpinProd_pos β (J e) σ e).le) fun e _ ↦ ?_
          have h1 : |tanhHalf β (J e) * edgeSpinProd σ e| ≤ 1 := by
            rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_le_one β (J e)
          linarith [(abs_le.mp h1).2]
      _ = (2 : ℝ) ^ G.edgeFinset.card := by simp
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, show Nat.card Bool = 2 from by simp,
      ← Fintype.card_eq_nat_card, Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ℝ)⁻¹ ^ Fintype.card V *
        ∑ σ : V → Bool, ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)
      ≤ (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ _σ : V → Bool, (2 : ℝ) ^ G.edgeFinset.card :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)
    _ = (2 : ℝ) ^ G.edgeFinset.card := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
            ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

private lemma exp_half_mul_add_mul_edgeSpinProd (t s : ℝ) (hs : s = 1 ∨ s = -1) :
    Real.exp (t + t * s) = Real.exp t * Real.cosh t * (1 + Real.tanh t * s) := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rcases hs with rfl | rfl
  · rw [Real.exp_add, mul_one, mul_assoc, Real.tanh_eq_sinh_div_cosh]
    have hcs : Real.cosh t * (1 + Real.sinh t / Real.cosh t * 1) = Real.exp t := by
      field_simp [hc]; exact Real.cosh_add_sinh t
    rw [hcs]
  · rw [Real.exp_add, mul_neg, mul_one, mul_assoc, Real.tanh_eq_sinh_div_cosh]
    have hcs : Real.cosh t * (1 + Real.sinh t / Real.cosh t * -1) = Real.exp (-t) := by
      field_simp [hc]; exact Real.cosh_sub_sinh t
    rw [hcs]

/-- Exact algebraic decomposition of `spinGlassIndPartition`:
`spinGlassIndPartition G J β = 2^|V| * (∏_{e ∈ E} exp(β J_e/2) * cosh(β J_e/2)) *
spinGlassNormPartition G J β`. -/
theorem spinGlassIndPartition_eq_mul_spinGlassNormPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (J : Sym2 V → ℝ) (β : ℝ) :
    spinGlassIndPartition G J β =
      (2 : ℝ) ^ Fintype.card V *
        (∏ e ∈ G.edgeFinset, Real.exp (β * J e / 2) * Real.cosh (β * J e / 2)) *
        spinGlassNormPartition G J β := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [spinGlassIndPartition_def, spinGlassNormPartition_def]
  have hw : ∀ σ : V → Bool, spinGlassIndWeight G J β σ =
      (∏ e ∈ G.edgeFinset, Real.exp (β * J e / 2) * Real.cosh (β * J e / 2)) *
        (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) := fun σ ↦ by
    rw [spinGlassIndWeight_def, spinGlassIndEnergy_eq_sum_edgeFinset]
    have he : ∀ e ∈ G.edgeFinset,
        β * Sym2.lift ⟨fun u v ↦ if σ u = σ v then J s(u, v) else 0,
          fun u v ↦ by by_cases huv : σ u = σ v <;> simp [huv, Sym2.eq_swap, eq_comm]⟩ e =
          β * J e / 2 + (β * J e / 2) * edgeSpinProd σ e := fun e _ ↦ by
      induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk, edgeSpinProd_mk]
      by_cases huv : σ u = σ v
      · simp only [huv, ↓reduceIte]
        have hsq : isingSpin (σ v) * isingSpin (σ v) = 1 := by
          rw [← sq, isingSpin_sq]
        rw [hsq]; ring
      · simp only [huv, ↓reduceIte]
        have hopp : isingSpin (σ u) * isingSpin (σ v) = -1 := by
          cases h1 : σ u <;> cases h2 : σ v <;> simp_all
        rw [hopp]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl he, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hs : edgeSpinProd σ e = 1 ∨ edgeSpinProd σ e = -1 := by
      have hsq : edgeSpinProd σ e ^ 2 = 1 := edgeSpinProd_sq σ e
      exact sq_eq_one_iff.mp hsq
    rw [tanhHalf_def]
    exact exp_half_mul_add_mul_edgeSpinProd (β * J e / 2) (edgeSpinProd σ e) hs
  rw [Finset.sum_congr rfl fun σ _ ↦ hw σ, ← Finset.mul_sum]
  set P := ∏ e ∈ G.edgeFinset, Real.exp (β * J e / 2) * Real.cosh (β * J e / 2)
  set S := ∑ σ : V → Bool, ∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)
  have h2 : (2 : ℝ) ^ Fintype.card V * (2 : ℝ)⁻¹ ^ Fintype.card V = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  calc P * S = ((2 : ℝ) ^ Fintype.card V * (2 : ℝ)⁻¹ ^ Fintype.card V) * (P * S) := by
        rw [h2, one_mul]
    _ = (2 : ℝ) ^ Fintype.card V * P * ((2 : ℝ)⁻¹ ^ Fintype.card V * S) := by ring

/-- Measurability of `J ↦ spinGlassNormPartition G J β`. -/
@[fun_prop]
theorem measurable_spinGlassNormPartition {V : Type*} [Fintype V] (G : SimpleGraph V) (β : ℝ) :
    Measurable fun J : Sym2 V → ℝ ↦ spinGlassNormPartition G J β := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  simp_rw [spinGlassNormPartition_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦ ?_)
  exact Finset.measurable_prod G.edgeFinset fun e _ ↦
    measurable_const.add (((measurable_tanhHalf β).comp (measurable_pi_apply e)).mul
      measurable_const)

/-- Integrability of `J ↦ Real.log (spinGlassNormPartition G J β)` under
`treeSpinGlassMeasure V (gaussianReal 0 1)`. -/
theorem integrable_log_spinGlassNormPartition {V : Type*} [Fintype V] (G : SimpleGraph V) (β : ℝ) :
    Integrable (fun J : Sym2 V → ℝ ↦ Real.log (spinGlassNormPartition G J β))
      (treeSpinGlassMeasure V (gaussianReal 0 1)) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hint_eval (e : Sym2 V) :
      Integrable (fun J : Sym2 V → ℝ ↦ |β| * |J e|)
        (treeSpinGlassMeasure V (gaussianReal 0 1)) := by
    have hmp : MeasurePreserving (fun J : Sym2 V → ℝ ↦ J e)
        (treeSpinGlassMeasure V (gaussianReal 0 1)) (gaussianReal 0 1) := by
      change MeasurePreserving (fun J : Sym2 V → ℝ ↦ J e)
        (Measure.pi fun _ : Sym2 V ↦ gaussianReal 0 1) (gaussianReal 0 1)
      exact measurePreserving_eval _ e
    have h1 : Integrable (fun x : ℝ ↦ |β| * |x|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|
    simpa [Function.comp_def] using hmp.integrable_comp_of_integrable h1
  have hmaj : Integrable (fun J : Sym2 V → ℝ ↦
      (G.edgeFinset.card : ℝ) * Real.log 2 + ∑ e ∈ G.edgeFinset, |β| * |J e|)
      (treeSpinGlassMeasure V (gaussianReal 0 1)) :=
    (integrable_const _).add (integrable_finsetSum G.edgeFinset fun e _ ↦ hint_eval e)
  refine hmaj.mono' ((measurable_spinGlassNormPartition G β).log.aestronglyMeasurable)
    (ae_of_all _ fun J ↦ ?_)
  have hpos := spinGlassNormPartition_pos G J β
  have hlo : -(∑ e ∈ G.edgeFinset, |β * J e|) ≤ Real.log (spinGlassNormPartition G J β) := by
    have h1 := Real.log_le_log (Finset.prod_pos fun e _ ↦ Real.exp_pos _)
      (prod_exp_neg_abs_le_spinGlassNormPartition G J β)
    rwa [Real.log_prod (fun e _ ↦ (Real.exp_pos _).ne'),
      Finset.sum_congr rfl fun e _ ↦ Real.log_exp (-|β * J e|), Finset.sum_neg_distrib] at h1
  have hhi : Real.log (spinGlassNormPartition G J β) ≤ (G.edgeFinset.card : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log hpos (spinGlassNormPartition_le_two_pow G J β)
    rwa [Real.log_pow] at h1
  have hnonneg : 0 ≤ (G.edgeFinset.card : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have habs_eq : (∑ e ∈ G.edgeFinset, |β * J e|) = ∑ e ∈ G.edgeFinset, |β| * |J e| :=
    Finset.sum_congr rfl fun e _ ↦ abs_mul β (J e)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [habs_eq]
  · linarith [Finset.sum_nonneg (s := G.edgeFinset) fun e _ ↦
      mul_nonneg (abs_nonneg β) (abs_nonneg (J e))]

/-- Expectation of `spinGlassNormPartition G J β` under `treeSpinGlassMeasure V (gaussianReal 0 1)`
equals `1`. -/
@[simp]
theorem integral_spinGlassNormPartition_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (β : ℝ) :
    ∫ J : Sym2 V → ℝ, spinGlassNormPartition G J β
      ∂treeSpinGlassMeasure V (gaussianReal 0 1) = 1 := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let μ := treeSpinGlassMeasure V (gaussianReal 0 1)
  have hfn : (fun J : Sym2 V → ℝ ↦ spinGlassNormPartition G J β) = fun J ↦
      (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ σ : V → Bool,
        ∏ e : Sym2 V, if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) else 1 :=
    funext fun J ↦ by
      rw [spinGlassNormPartition_def]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      conv_lhs => rw [← Finset.univ_inter G.edgeFinset]
      rw [Finset.prod_ite_mem]
  have hint_prod : ∀ σ : V → Bool, Integrable (fun J : Sym2 V → ℝ ↦
      ∏ e : Sym2 V, if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) else 1)
      μ := fun σ ↦ by
    refine Integrable.of_bound ?_ ((2 : ℝ) ^ Fintype.card (Sym2 V)) (ae_of_all _ fun J ↦ ?_)
    · exact (Finset.measurable_prod Finset.univ fun e _ ↦ by
        by_cases he : e ∈ G.edgeFinset
        · simp only [he, ↓reduceIte]
          exact measurable_const.add (((measurable_tanhHalf β).comp (measurable_pi_apply e)).mul
            measurable_const)
        · simp [he]).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun e _ ↦ by
        by_cases he : e ∈ G.edgeFinset
        · simp only [he, ↓reduceIte]
          exact (one_add_tanhHalf_mul_edgeSpinProd_pos β (J e) σ e).le
        · simp [he])]
      calc ∏ e : Sym2 V, (if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) else 1)
          ≤ ∏ _e : Sym2 V, (2 : ℝ) := by
            refine prod_le_prod_nonneg Finset.univ (fun e _ ↦ by
              by_cases he : e ∈ G.edgeFinset
              · simp only [he, ↓reduceIte]
                exact (one_add_tanhHalf_mul_edgeSpinProd_pos β (J e) σ e).le
              · simp [he]) (fun e _ ↦ ?_)
            by_cases he : e ∈ G.edgeFinset
            · simp only [he, ↓reduceIte]
              have h1 : |tanhHalf β (J e) * edgeSpinProd σ e| ≤ 1 := by
                rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_le_one β (J e)
              linarith [(abs_le.mp h1).2]
            · simp [he]
        _ = (2 : ℝ) ^ Fintype.card (Sym2 V) := by simp
  change ∫ J : Sym2 V → ℝ, spinGlassNormPartition G J β ∂μ = 1
  rw [hfn, integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint_prod σ]
  have hσ_eq : ∀ σ : V → Bool, ∫ J : Sym2 V → ℝ,
      (∏ e : Sym2 V, if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) else 1)
      ∂μ = 1 := fun σ ↦ by
    change ∫ J : Sym2 V → ℝ,
      (∏ e : Sym2 V, if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) else 1)
      ∂(Measure.pi fun _ : Sym2 V ↦ gaussianReal 0 1) = 1
    rw [integral_fintype_prod_eq_prod
      (f := fun e (x : ℝ) ↦ if e ∈ G.edgeFinset then 1 + tanhHalf β x * edgeSpinProd σ e else 1)]
    refine Finset.prod_eq_one fun e _ ↦ ?_
    by_cases he : e ∈ G.edgeFinset
    · simp only [he, ↓reduceIte]
      rw [integral_add (integrable_const 1) ((integrable_tanhHalf β).mul_const _),
        integral_const, probReal_univ, one_smul, integral_mul_const,
        integral_tanhHalf_gaussianReal, zero_mul, add_zero]
    · simp [he]
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, show Nat.card Bool = 2 from by simp,
      ← Fintype.card_eq_nat_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl fun σ _ ↦ hσ_eq σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hcard, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]

/-- Jensen's upper bound: `𝔼_J[log (spinGlassNormPartition G J β)] ≤ 0`. -/
theorem integral_log_spinGlassNormPartition_nonpos {V : Type*} [Fintype V]
    (G : SimpleGraph V) (β : ℝ) :
    ∫ J : Sym2 V → ℝ, Real.log (spinGlassNormPartition G J β)
      ∂treeSpinGlassMeasure V (gaussianReal 0 1) ≤ 0 := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let μ := treeSpinGlassMeasure V (gaussianReal 0 1)
  have hint_norm : Integrable (fun J : Sym2 V → ℝ ↦ spinGlassNormPartition G J β) μ :=
    Integrable.of_bound (measurable_spinGlassNormPartition G β).aestronglyMeasurable
      ((2 : ℝ) ^ G.edgeFinset.card) (ae_of_all _ fun J ↦ by
        rw [Real.norm_of_nonneg (spinGlassNormPartition_pos G J β).le]
        exact spinGlassNormPartition_le_two_pow G J β)
  change ∫ J : Sym2 V → ℝ, Real.log (spinGlassNormPartition G J β) ∂μ ≤ 0
  have h1 : ∫ J : Sym2 V → ℝ, Real.log (spinGlassNormPartition G J β) ∂μ ≤
      ∫ J : Sym2 V → ℝ, (spinGlassNormPartition G J β - 1) ∂μ :=
    integral_mono (integrable_log_spinGlassNormPartition G β)
      (hint_norm.sub (integrable_const 1))
      (fun J ↦ Real.log_le_sub_one_of_pos (spinGlassNormPartition_pos G J β))
  have h2 : ∫ J : Sym2 V → ℝ, (spinGlassNormPartition G J β - 1) ∂μ = 0 := by
    rw [integral_sub hint_norm (integrable_const 1), integral_spinGlassNormPartition_eq_one,
      integral_const, probReal_univ, one_smul, sub_self]
  exact h1.trans h2.le

/-- Exact quenched log-partition expectation split on any finite graph `G`:
`𝔼_J[log Z^{ind}_{G, J, β}] = |V| log 2 + |E(G)| * eaLogCoshMean β + 𝔼_J[log tildeZ_{G, J, β}]`. -/
theorem integral_log_spinGlassIndPartition_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (β : ℝ) :
    (∫ J : Sym2 V → ℝ, Real.log (spinGlassIndPartition G J β)
        ∂treeSpinGlassMeasure V (gaussianReal 0 1)) =
      (Fintype.card V : ℝ) * Real.log 2 + (G.edgeFinset.card : ℝ) * eaLogCoshMean β +
        ∫ J : Sym2 V → ℝ, Real.log (spinGlassNormPartition G J β)
          ∂treeSpinGlassMeasure V (gaussianReal 0 1) := by
  classical
  let μ := treeSpinGlassMeasure V (gaussianReal 0 1)
  change ∫ J : Sym2 V → ℝ, Real.log (spinGlassIndPartition G J β) ∂μ = _
  have hmp (e : Sym2 V) : MeasurePreserving (fun J : Sym2 V → ℝ ↦ J e) μ (gaussianReal 0 1) := by
    change MeasurePreserving (fun J : Sym2 V → ℝ ↦ J e)
      (Measure.pi fun _ : Sym2 V ↦ gaussianReal 0 1) (gaussianReal 0 1)
    exact measurePreserving_eval _ e
  have hlog : ∀ J : Sym2 V → ℝ, Real.log (spinGlassIndPartition G J β) =
      (Fintype.card V : ℝ) * Real.log 2 +
        (∑ e ∈ G.edgeFinset, (β * J e / 2)) +
        (∑ e ∈ G.edgeFinset, Real.log (Real.cosh (β * J e / 2))) +
        Real.log (spinGlassNormPartition G J β) := fun J ↦ by
    rw [spinGlassIndPartition_eq_mul_spinGlassNormPartition,
      Real.log_mul (mul_pos (pow_pos two_pos _) (Finset.prod_pos fun e _ ↦
        mul_pos (Real.exp_pos _) (Real.cosh_pos _))).ne' (spinGlassNormPartition_pos G J β).ne',
      Real.log_mul (pow_pos two_pos _).ne' (Finset.prod_pos fun e _ ↦
        mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne',
      Real.log_pow, Real.log_prod (fun e _ ↦ (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne')]
    have hsum : (∑ e ∈ G.edgeFinset, Real.log (Real.exp (β * J e / 2) * Real.cosh (β * J e / 2))) =
        (∑ e ∈ G.edgeFinset, (β * J e / 2)) +
          ∑ e ∈ G.edgeFinset, Real.log (Real.cosh (β * J e / 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
    rw [hsum]
    ring
  have h1 : Integrable (fun _ : Sym2 V → ℝ ↦ (Fintype.card V : ℝ) * Real.log 2) μ :=
    integrable_const _
  have hlin (e : Sym2 V) : Integrable (fun J : Sym2 V → ℝ ↦ β * J e / 2) μ := by
    have hid : Integrable (fun x : ℝ ↦ β * x / 2) (gaussianReal 0 1) :=
      (((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).const_mul β).div_const 2
    simpa [Function.comp_def] using (hmp e).integrable_comp_of_integrable hid
  have h2 : Integrable (fun J : Sym2 V → ℝ ↦ ∑ e ∈ G.edgeFinset, β * J e / 2) μ :=
    integrable_finsetSum G.edgeFinset fun e _ ↦ hlin e
  have hcosh (e : Sym2 V) :
      Integrable (fun J : Sym2 V → ℝ ↦ Real.log (Real.cosh (β * J e / 2))) μ := by
    simpa [Function.comp_def] using
      (hmp e).integrable_comp_of_integrable (integrable_log_cosh_half β)
  have h3 : Integrable (fun J : Sym2 V → ℝ ↦ ∑ e ∈ G.edgeFinset,
      Real.log (Real.cosh (β * J e / 2))) μ :=
    integrable_finsetSum G.edgeFinset fun e _ ↦ hcosh e
  have h4 : Integrable (fun J : Sym2 V → ℝ ↦ Real.log (spinGlassNormPartition G J β)) μ :=
    integrable_log_spinGlassNormPartition G β
  let f1 : (Sym2 V → ℝ) → ℝ := fun _ ↦ (Fintype.card V : ℝ) * Real.log 2
  let f2 : (Sym2 V → ℝ) → ℝ := fun J ↦ ∑ e ∈ G.edgeFinset, β * J e / 2
  let f3 : (Sym2 V → ℝ) → ℝ := fun J ↦ ∑ e ∈ G.edgeFinset, Real.log (Real.cosh (β * J e / 2))
  let f4 : (Sym2 V → ℝ) → ℝ := fun J ↦ Real.log (spinGlassNormPartition G J β)
  have h1' : Integrable f1 μ := h1
  have h2' : Integrable f2 μ := h2
  have h3' : Integrable f3 μ := h3
  have h4' : Integrable f4 μ := h4
  have h12 : Integrable (fun J ↦ f1 J + f2 J) μ := h1'.add h2'
  have h123 : Integrable (fun J ↦ (f1 J + f2 J) + f3 J) μ := h12.add h3'
  have hlog_fn : (fun J : Sym2 V → ℝ ↦ Real.log (spinGlassIndPartition G J β)) =
      fun J ↦ ((f1 J + f2 J) + f3 J) + f4 J := funext hlog
  rw [hlog_fn, integral_add h123 h4', integral_add h12 h3',
    integral_add h1' h2', integral_const, probReal_univ, one_smul]
  have hlin_zero : ∫ J : Sym2 V → ℝ, (∑ e ∈ G.edgeFinset, β * J e / 2) ∂μ = 0 := by
    rw [integral_finsetSum G.edgeFinset fun e _ ↦ hlin e]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have heq : ∫ J : Sym2 V → ℝ, β * J e / 2 ∂μ =
        ∫ x : ℝ, β * x / 2 ∂gaussianReal 0 1 := by
      have hmap : (∫ x : ℝ, β * x / 2 ∂(μ.map fun J : Sym2 V → ℝ ↦ J e)) =
          ∫ J : Sym2 V → ℝ, β * J e / 2 ∂μ :=
        integral_map (measurable_pi_apply e).aemeasurable (by fun_prop)
      rw [(hmp e).map_eq] at hmap
      exact hmap.symm
    rw [heq, show (fun x : ℝ ↦ β * x / 2) = fun x ↦ (β / 2) * x from funext fun x ↦ by ring,
      integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hcosh_val : ∫ J : Sym2 V → ℝ,
      (∑ e ∈ G.edgeFinset, Real.log (Real.cosh (β * J e / 2))) ∂μ =
      (G.edgeFinset.card : ℝ) * eaLogCoshMean β := by
    rw [integral_finsetSum G.edgeFinset fun e _ ↦ hcosh e]
    have hfac : ∀ e ∈ G.edgeFinset,
        (∫ J : Sym2 V → ℝ, Real.log (Real.cosh (β * J e / 2)) ∂μ) = eaLogCoshMean β :=
      fun e _ ↦ by
        rw [eaLogCoshMean_def]
        have hmap : (∫ x : ℝ, Real.log (Real.cosh (β * x / 2))
            ∂(μ.map fun J : Sym2 V → ℝ ↦ J e)) =
            ∫ J : Sym2 V → ℝ, Real.log (Real.cosh (β * J e / 2)) ∂μ :=
          integral_map (measurable_pi_apply e).aemeasurable
            ((Continuous.log (by fun_prop) fun x ↦
              (Real.cosh_pos _).ne').measurable.aestronglyMeasurable)
        rw [(hmp e).map_eq] at hmap
        exact hmap.symm
    rw [Finset.sum_congr rfl hfac, Finset.sum_const, nsmul_eq_mul]
  rw [hlin_zero, add_zero, hcosh_val]

end HighTempPartition

end PaperLib.ProbabilityTheory
