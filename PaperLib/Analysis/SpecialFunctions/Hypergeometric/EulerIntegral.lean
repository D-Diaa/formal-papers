module

public import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Euler Integral Representation, Transformations, and Real Bridges for Cut-Plane `₂F₁`

This module extends `PaperLib.Complex.ordinaryHypergeometricCut` from
`PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric` with Euler integral
representations, cut-plane analytic continuations of classical identities, real-variable
compatibility, and the `(0, ∞)` half-line Beta bridge:

1. **Cut-plane membership, Euler integrability, and Beta integral representation**:
   - `Complex.re_lt_one_mem_cutPlane`, `Complex.ofReal_mem_cutPlane`: half-plane `{z : z.re < 1}`
     and real half-line `(-∞, 1)` inclusions into `PaperLib.Complex.cutPlane = ℂ \ [1, ∞)`;
   - `Complex.integrableOn_ordinaryHypergeometricIntegrand_of_mem_cutPlane` and
     `Complex.ordinaryHypergeometricCut_eq_betaIntegral`: integrability on `(0, 1)` and Beta
     normalization for `0 < b.re`, `0 < (c - b).re`, `z ∈ PaperLib.Complex.cutPlane`;
   - `Complex.ordinaryHypergeometricCut_zero_left`: `ordinaryHypergeometricCut 0 b c z = 1` on
     `PaperLib.Complex.cutPlane` for non-resonant `c`.
2. **Real restriction and elementary properties**:
   - `Real.integrableOn_eulerIntegrand`, `Complex.ordinaryHypergeometricCut_ofReal_eq`,
     `Complex.re_ordinaryHypergeometricCut_ofReal`, `Complex.im_ordinaryHypergeometricCut_ofReal`:
     compatibility of `PaperLib.Complex.ordinaryHypergeometricCut` at real arguments `x < 1` with
     the real Euler Beta integral (`0 < b < c`);
   - `Complex.re_ordinaryHypergeometricCut_zero`, `Complex.re_ordinaryHypergeometricCut_zero_left`,
     `Complex.re_ordinaryHypergeometricCut_symm`, `Complex.re_ordinaryHypergeometricCut_pos`:
     real-part evaluations, symmetry, and strict positivity.
3. **Euler's transformation and the half-line Beta bridge**:
   - `Complex.ordinaryHypergeometricCut_euler_transform` and
     `Complex.re_ordinaryHypergeometricCut_euler_transform` on `PaperLib.Complex.cutPlane` and
     `(-∞, 1)` for non-resonant `c`;
   - `Real.integrableOn_Ioi_rpow_mul_one_add_mul_rpow` and
     `Real.integral_Ioi_rpow_mul_one_add_mul_rpow`: the `(0, ∞)` integral of
     `x ^ (b - 1) * (1 + γ * x) ^ (-a) * (1 + x) ^ (a - c)` for `γ > 0`, `0 < b < c`.
4. **Evaluations outside the unit disk and cut-endpoint sharpness**:
   - `Complex.ordinaryHypergeometricCut_one_one_two_neg_two` (`= Real.log 3 / 2`);
   - `Real.not_integrableOn_Ioo_rpow_mul_one_sub_inv`.

## Main declarations

* `Complex.re_lt_one_mem_cutPlane`, `Complex.ofReal_mem_cutPlane`,
  `Complex.integrableOn_ordinaryHypergeometricIntegrand_of_mem_cutPlane`,
  `Complex.ordinaryHypergeometricCut_eq_betaIntegral`,
  `Complex.ordinaryHypergeometricCut_zero_left`.
* `Real.integrableOn_eulerIntegrand`, `Complex.ordinaryHypergeometricCut_ofReal_eq`,
  `Complex.re_ordinaryHypergeometricCut_ofReal`, `Complex.im_ordinaryHypergeometricCut_ofReal`,
  `Complex.re_ordinaryHypergeometricCut_zero`, `Complex.re_ordinaryHypergeometricCut_zero_left`,
  `Complex.re_ordinaryHypergeometricCut_symm`, `Complex.re_ordinaryHypergeometricCut_pos`.
* `Complex.ordinaryHypergeometricCut_euler_transform`,
  `Complex.re_ordinaryHypergeometricCut_euler_transform`,
  `Real.integrableOn_Ioi_rpow_mul_one_add_mul_rpow`,
  `Real.integral_Ioi_rpow_mul_one_add_mul_rpow`.
* `Complex.ordinaryHypergeometricCut_one_one_two_neg_two`,
  `Real.not_integrableOn_Ioo_rpow_mul_one_sub_inv`.
-/

public section

noncomputable section

open Filter MeasureTheory Set PaperLib.Complex
open scoped Nat Topology

private lemma pos_one_sub_mul_of_lt_one {x t : ℝ} (hx : x < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - x * t := by
  have h1 : 0 ≤ (1 - x) * t := mul_nonneg (sub_pos.mpr hx).le ht0
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · norm_num
  · have h2 : 0 < (1 - x) * t := mul_pos (sub_pos.mpr hx) ht0'
    linarith

/-! ### 1. Cut-Plane Membership, Integrability, and Euler Beta Integral -/

namespace Complex

/-- Every complex number with `z.re < 1` lies in `PaperLib.Complex.cutPlane`. -/
theorem re_lt_one_mem_cutPlane {z : ℂ} (hz : z.re < 1) : z ∈ cutPlane := by
  rw [mem_cutPlane_iff]
  rintro ⟨_, hre⟩
  linarith

/-- Every real number `x < 1`, coerced to `ℂ`, lies in `PaperLib.Complex.cutPlane`. -/
theorem ofReal_mem_cutPlane {x : ℝ} (hx : x < 1) : (x : ℂ) ∈ cutPlane :=
  re_lt_one_mem_cutPlane (by simpa using hx)

/-- Integrability of the complex Euler hypergeometric integrand on `(0, 1)` for `z ∈ cutPlane`,
`0 < b.re`, and `0 < (c - b).re`. -/
theorem integrableOn_ordinaryHypergeometricIntegrand_of_mem_cutPlane {a b c z : ℂ}
    (hz : z ∈ cutPlane) (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hbeta := betaIntegral_convergent hb hcb
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ (-a)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    exact (continuousAt_const.sub
      (continuous_ofReal.continuousAt.mul continuousAt_const)).cpow continuousAt_const
      (one_sub_mul_mem_slitPlane hz ht)
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (hbeta.mul_continuousOn hcont)
  exact hint.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo

/-- **Euler's Beta integral representation for `ordinaryHypergeometricCut`**: for `0 < b.re`,
`0 < (c - b).re`, and `z ∈ cutPlane`,
`ordinaryHypergeometricCut a b c z = (betaIntegral b (c - b))⁻¹ *`
`∫ t in Set.Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * z) ^ (-a)`. -/
theorem ordinaryHypergeometricCut_eq_betaIntegral (a : ℂ) {b c z : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hz : z ∈ cutPlane) :
    ordinaryHypergeometricCut a b c z =
      (betaIntegral b (c - b))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
  have hint :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a)) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; rfl
  rw [ordinaryHypergeometricCut_def, regularizedGaussHGFunCut_eq_betaIntegral a hb hcb hz, hint,
    betaIntegral_eq_Gamma_mul_div b (c - b) hb hcb, show b + (c - b) = c by ring, inv_div,
    div_eq_mul_inv, mul_assoc]

/-- Evaluation at zero first parameter on `PaperLib.Complex.cutPlane`:
`ordinaryHypergeometricCut 0 b c z = 1` whenever `c ≠ -k` for all `k : ℕ` and `z ∈ cutPlane`. -/
@[simp, grind =]
theorem ordinaryHypergeometricCut_zero_left {b c : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    {z : ℂ} (hz : z ∈ cutPlane) :
    ordinaryHypergeometricCut 0 b c z = 1 := by
  refine (analyticOnNhd_ordinaryHypergeometricCut 0 b c).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isConnected_cutPlane.isPreconnected (by simp : (0 : ℂ) ∈ cutPlane) ?_ hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [ordinaryHypergeometricCut_eq_ordinaryHypergeometric 0 b hc hw, ordinaryHypergeometric_eq_tsum]
  have hs : HasSum (fun n : ℕ ↦ ((n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (0 : ℂ) *
      (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval c)⁻¹) • w ^ n) 1 := by
    have hzero : ((0 ! : ℂ)⁻¹ * (ascPochhammer ℂ 0).eval (0 : ℂ) *
        (ascPochhammer ℂ 0).eval b * ((ascPochhammer ℂ 0).eval c)⁻¹) • w ^ 0 = 1 := by simp
    rw [← hzero]
    refine hasSum_single (0 : ℕ) fun n hn ↦ ?_
    have h0 : (ascPochhammer ℂ n).eval (0 : ℂ) = 0 := by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) (Nat.pos_of_ne_zero hn)
    simp [h0]
  exact hs.tsum_eq

end Complex

/-! ### 2. Real Integrability and Real-to-Complex Cut-Plane Bridges -/

namespace Real

/-- Integrability of the real Euler hypergeometric integrand on `(0, 1)` for `0 < b`, `b < c`, and
`x < 1`. -/
theorem integrableOn_eulerIntegrand {a b c x : ℝ} (hb : 0 < b) (hbc : b < c) (hx : x < 1) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb (sub_pos.mpr hbc)
    (u := 0) (v := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - x * t) ^ (-a)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    exact (pos_one_sub_mul_of_lt_one hx ht.1 ht.2).ne'
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (hbeta.mul_continuousOn hcont)

end Real

namespace Complex

/-- Compatibility of `ordinaryHypergeometricCut` at coerced real parameters `0 < b < c` and
`x < 1` with the normalized real Euler Beta integral. -/
theorem ordinaryHypergeometricCut_ofReal_eq (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : x < 1) :
    ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      (((ProbabilityTheory.beta b (c - b))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) : ℝ) : ℂ) := by
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  have hcbC : 0 < ((c : ℂ) - b).re := by simpa [sub_re] using hcb
  have hbeta : betaIntegral (b : ℂ) ((c : ℂ) - b) = (ProbabilityTheory.beta b (c - b) : ℂ) := by
    rw [betaIntegral_eq_Gamma_mul_div (b : ℂ) ((c : ℂ) - b) hbC hcbC, ProbabilityTheory.beta,
      show (b : ℂ) + ((c : ℂ) - b) = ((b + (c - b) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_sub c b, Gamma_ofReal, Gamma_ofReal, Gamma_ofReal]
    push_cast
    rfl
  have hint_real := Real.integrableOn_eulerIntegrand (a := a) hb hbc hx
  have hint_comm :
      ((∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) : ℝ) : ℂ) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ ((b : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - b - 1) *
            (1 - (t : ℂ) * x) ^ (-(a : ℂ)) := by
    rw [← ofRealCLM_apply, ← ofRealCLM.integral_comp_comm hint_real]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt : 0 < 1 - x * t := pos_one_sub_mul_of_lt_one hx ht.1.le ht.2.le
    have hb1 : (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hcb1 : (c : ℂ) - (b : ℂ) - 1 = ((c - b - 1 : ℝ) : ℂ) := by push_cast; rfl
    have ha1 : -(a : ℂ) = ((-a : ℝ) : ℂ) := by push_cast; rfl
    have h1xtC : 1 - (t : ℂ) * (x : ℂ) = ((1 - x * t : ℝ) : ℂ) := by
      push_cast
      rw [mul_comm]
    simp only [ofRealCLM_apply, ofReal_mul]
    rw [hb1, hcb1, ha1, h1xtC, ofReal_cpow ht.1.le, ofReal_cpow h1t.le, ofReal_cpow h1xt.le]
  rw [ordinaryHypergeometricCut_eq_betaIntegral (a : ℂ) hbC hcbC (ofReal_mem_cutPlane hx),
    ofReal_mul, ofReal_inv, hbeta, hint_comm]

/-- Real part of `ordinaryHypergeometricCut` at real parameters `0 < b < c` and `x < 1` as a
normalized real Euler Beta integral. -/
theorem re_ordinaryHypergeometricCut_ofReal (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : x < 1) :
    (ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re =
      (ProbabilityTheory.beta b (c - b))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  rw [ordinaryHypergeometricCut_ofReal_eq a hb hbc hx, ofReal_re]

/-- Vanishing of the imaginary part of `ordinaryHypergeometricCut` at real parameters `0 < b < c`
and `x < 1`. -/
theorem im_ordinaryHypergeometricCut_ofReal (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : x < 1) :
    (ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).im = 0 := by
  rw [ordinaryHypergeometricCut_ofReal_eq a hb hbc hx, ofReal_im]

/-- Real-part origin evaluation `(ordinaryHypergeometricCut a b c 0).re = 1` for non-resonant
`c : ℝ`. -/
theorem re_ordinaryHypergeometricCut_zero (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c ≠ -(k : ℝ)) :
    (ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) ((0 : ℝ) : ℂ)).re = 1 := by
  have hcC : ∀ k : ℕ, (c : ℂ) ≠ -(k : ℂ) := fun k ↦ by exact_mod_cast hc k
  rw [ofReal_zero, ordinaryHypergeometricCut_zero (a : ℂ) (b : ℂ) hcC, one_re]

/-- Real-part evaluation at zero first parameter for non-resonant `c : ℝ` and `x < 1`. -/
theorem re_ordinaryHypergeometricCut_zero_left {b c : ℝ} (hc : ∀ k : ℕ, c ≠ -(k : ℝ))
    {x : ℝ} (hx : x < 1) :
    (ordinaryHypergeometricCut (0 : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re = 1 := by
  have hcC : ∀ k : ℕ, (c : ℂ) ≠ -(k : ℂ) := fun k ↦ by exact_mod_cast hc k
  rw [ordinaryHypergeometricCut_zero_left hcC (ofReal_mem_cutPlane hx), one_re]

/-- Upper-parameter symmetry of the real part of `ordinaryHypergeometricCut` for all real
parameters `a, b, c` and `x < 1`. -/
theorem re_ordinaryHypergeometricCut_symm (a b c : ℝ) {x : ℝ} (hx : x < 1) :
    (ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re =
      (ordinaryHypergeometricCut (b : ℂ) (a : ℂ) (c : ℂ) (x : ℂ)).re := by
  rw [ordinaryHypergeometricCut_symm (a : ℂ) (b : ℂ) (c : ℂ) (ofReal_mem_cutPlane hx)]

/-- Strict positivity of `(ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re` for
`0 < b < c` and `x < 1`. -/
theorem re_ordinaryHypergeometricCut_pos (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : x < 1) :
    0 < (ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re := by
  have hB_pos : 0 < ProbabilityTheory.beta b (c - b) :=
    ProbabilityTheory.beta_pos hb (sub_pos.mpr hbc)
  rw [re_ordinaryHypergeometricCut_ofReal a hb hbc hx]
  refine mul_pos (inv_pos.mpr hB_pos) ?_
  let f : ℝ → ℝ := fun t ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)
  have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt : 0 < 1 - x * t := pos_one_sub_mul_of_lt_one hx ht.1.le ht.2.le
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos h1t _))
      (Real.rpow_pos_of_pos h1xt _)
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hf_pos t ht).le
  have hf_int := Real.integrableOn_eulerIntegrand (a := a) hb hbc hx
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support f := fun t ht ↦ (hf_pos t ht).ne'
  rw [integral_pos_iff_support_of_nonneg_ae hf_nn hf_int, Measure.restrict_apply_superset hsub]
  simp [Real.volume_Ioo]

/-! ### 3. Euler's Transformation on the Cut Plane and Real Half-Line Bridge -/

/-- **Euler's transformation on `PaperLib.Complex.cutPlane`**: for all `a, b, c : ℂ`
with `c ≠ -k` (`∀ k : ℕ`) and `z ∈ cutPlane`,
`ordinaryHypergeometricCut a b c z =`
`(1 - z) ^ (c - a - b) * ordinaryHypergeometricCut (c - a) (c - b) c z`. -/
theorem ordinaryHypergeometricCut_euler_transform (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hz : z ∈ cutPlane) :
    ordinaryHypergeometricCut a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometricCut (c - a) (c - b) c z := by
  have hg_ana : AnalyticOnNhd ℂ
      (fun w ↦ (1 - w) ^ (c - a - b) * ordinaryHypergeometricCut (c - a) (c - b) c w) cutPlane := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_cutPlane
    have hw_slit : 1 - w ∈ slitPlane := by
      simpa using one_sub_mul_mem_slitPlane hw (t := 1) ⟨zero_le_one, le_rfl⟩
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    have hpow : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - u) ^ (c - a - b)) w :=
      (h1.cpow_const hw_slit).differentiableAt
    have h2F1 : DifferentiableAt ℂ (ordinaryHypergeometricCut (c - a) (c - b) c) w :=
      (analyticOnNhd_ordinaryHypergeometricCut (c - a) (c - b) c w hw).differentiableAt
    exact (hpow.mul h2F1).differentiableWithinAt
  refine (analyticOnNhd_ordinaryHypergeometricCut a b c).eqOn_of_preconnected_of_eventuallyEq
    hg_ana isConnected_cutPlane.isPreconnected (by simp : (0 : ℂ) ∈ cutPlane) ?_ hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hc' : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦ hc n (by linear_combination h)
  rw [ordinaryHypergeometricCut_eq_ordinaryHypergeometric a b hc hw,
    ordinaryHypergeometric_euler_transform a b hc' hw,
    ordinaryHypergeometricCut_eq_ordinaryHypergeometric (c - a) (c - b) hc hw]

/-- **Real-part Euler transformation on `(-∞, 1)`**: for all `a, b, c : ℝ` with `c ≠ -k`
(`∀ k : ℕ`) and `x < 1`,
`(ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re = (1 - x) ^ (c - a - b) *`
`(ordinaryHypergeometricCut ((c - a : ℝ) : ℂ) ((c - b : ℝ) : ℂ) (c : ℂ) (x : ℂ)).re`. -/
theorem re_ordinaryHypergeometricCut_euler_transform (a b : ℝ) {c x : ℝ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℝ)) (hx : x < 1) :
    (ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re =
      (1 - x) ^ (c - a - b) *
        (ordinaryHypergeometricCut ((c - a : ℝ) : ℂ) ((c - b : ℝ) : ℂ) (c : ℂ) (x : ℂ)).re := by
  have hcC : ∀ k : ℕ, (c : ℂ) ≠ -(k : ℂ) := fun k ↦ by exact_mod_cast hc k
  have hC := ordinaryHypergeometricCut_euler_transform (a : ℂ) (b : ℂ) hcC
    (ofReal_mem_cutPlane hx)
  have h1x : 0 ≤ 1 - x := (sub_pos.mpr hx).le
  have hpow :
      ((1 : ℂ) - (x : ℂ)) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ)) =
        (((1 - x) ^ (c - a - b) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_sub, ← ofReal_sub, ofReal_cpow h1x]
  rw [hpow, ← ofReal_sub, ← ofReal_sub] at hC
  rw [hC, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

end Complex

namespace Real

private lemma abs_deriv_smul_one_add_mul_rpow (a b c γ : ℝ) {u : ℝ}
    (hγ : 0 < γ) (hu0 : 0 < u) (hu1 : u < 1) :
    |((1 - u) ^ 2)⁻¹| •
        ((u / (1 - u)) ^ (b - 1) * (1 + γ * (u / (1 - u))) ^ (-a) *
          (1 + u / (1 - u)) ^ (a - c)) =
      u ^ (b - 1) * (1 - u) ^ (c - b - 1) * (1 - (1 - γ) * u) ^ (-a) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1γu : 0 < 1 - (1 - γ) * u := pos_one_sub_mul_of_lt_one (by linarith) hu0.le hu1.le
  have hbase1 : 1 + u / (1 - u) = (1 - u)⁻¹ := by
    field_simp [h1u.ne']
    ring
  have hbase2 : 1 + γ * (u / (1 - u)) = (1 - (1 - γ) * u) / (1 - u) := by
    field_simp [h1u.ne']
    ring
  have e1 : ((1 - u) ^ (2 : ℕ))⁻¹ = (1 - u) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1u.le, Real.rpow_natCast]
  have e2 : (1 - u) ^ (-2 : ℝ) * (1 - u) ^ (-(b - 1)) * (1 - u) ^ a * (1 - u) ^ (c - a) =
      (1 - u) ^ (c - b - 1) := by
    rw [← Real.rpow_add h1u, ← Real.rpow_add h1u, ← Real.rpow_add h1u]
    congr 1
    ring
  rw [smul_eq_mul, abs_of_nonneg (by positivity), hbase1, hbase2,
    Real.div_rpow hu0.le h1u.le (b - 1),
    Real.div_rpow h1γu.le h1u.le (-a),
    Real.inv_rpow h1u.le, ← Real.rpow_neg h1u.le, neg_sub,
    div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg h1u.le, ← Real.rpow_neg h1u.le, neg_neg, e1]
  calc
    (1 - u) ^ (-2 : ℝ) *
        (u ^ (b - 1) * (1 - u) ^ (-(b - 1)) *
          ((1 - (1 - γ) * u) ^ (-a) * (1 - u) ^ a) * (1 - u) ^ (c - a))
      = u ^ (b - 1) *
          ((1 - u) ^ (-2 : ℝ) * (1 - u) ^ (-(b - 1)) * (1 - u) ^ a * (1 - u) ^ (c - a)) *
          (1 - (1 - γ) * u) ^ (-a) := by ring
    _ = u ^ (b - 1) * (1 - u) ^ (c - b - 1) * (1 - (1 - γ) * u) ^ (-a) := by rw [e2]

/-- Integrability on `(0, ∞)` of the half-line Euler hypergeometric integrand
`x ↦ x ^ (b - 1) * (1 + γ * x) ^ (-a) * (1 + x) ^ (a - c)` for `0 < γ` and `0 < b < c`. -/
theorem integrableOn_Ioi_rpow_mul_one_add_mul_rpow {a b c γ : ℝ}
    (hγ : 0 < γ) (hb : 0 < b) (hbc : b < c) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ (b - 1) * (1 + γ * x) ^ (-a) * (1 + x) ^ (a - c))
      (Set.Ioi (0 : ℝ)) volume := by
  have hchart : (fun u : ℝ ↦ u / (1 - u)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]
    norm_num
  rw [← hchart, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hu.2)).hasDerivWithinAt)
    (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self)]
  exact (integrableOn_eulerIntegrand (a := a) hb hbc (by linarith : 1 - γ < 1)).congr_fun
    (fun u hu ↦ (abs_deriv_smul_one_add_mul_rpow a b c γ hγ hu.1 hu.2).symm) measurableSet_Ioo

/-- **Half-line Euler hypergeometric integral**: for `0 < γ`, `0 < b < c`, and `a : ℝ`,
`∫ x in Set.Ioi 0, x ^ (b - 1) * (1 + γ * x) ^ (-a) * (1 + x) ^ (a - c) =`
`ProbabilityTheory.beta b (c - b) *`
`(PaperLib.Complex.ordinaryHypergeometricCut a b c (1 - γ)).re`. -/
theorem integral_Ioi_rpow_mul_one_add_mul_rpow {a b c γ : ℝ}
    (hγ : 0 < γ) (hb : 0 < b) (hbc : b < c) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (b - 1) * (1 + γ * x) ^ (-a) * (1 + x) ^ (a - c) =
      ProbabilityTheory.beta b (c - b) *
        (ordinaryHypergeometricCut (a : ℂ) (b : ℂ) (c : ℂ) ((1 - γ : ℝ) : ℂ)).re := by
  have hB : ProbabilityTheory.beta b (c - b) ≠ 0 :=
    (ProbabilityTheory.beta_pos hb (sub_pos.mpr hbc)).ne'
  have hchart : (fun u : ℝ ↦ u / (1 - u)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]
    norm_num
  rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hu.2)).hasDerivWithinAt)
    (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
    setIntegral_congr_fun measurableSet_Ioo
      (fun u hu ↦ abs_deriv_smul_one_add_mul_rpow a b c γ hγ hu.1 hu.2),
    Complex.re_ordinaryHypergeometricCut_ofReal a hb hbc (by linarith : 1 - γ < 1),
    ← mul_assoc, mul_inv_cancel₀ hB, one_mul]

end Real

/-! ### 4. Concrete Evaluations Outside the Unit Disk and Cut-Endpoint Sharpness -/

namespace Complex

/-- Concrete evaluation outside the closed unit disk (`z = -2`):
`ordinaryHypergeometricCut 1 1 2 (-2) = Complex.ofReal (Real.log 3 / 2)`. -/
theorem ordinaryHypergeometricCut_one_one_two_neg_two :
    ordinaryHypergeometricCut 1 1 2 (-2) = Complex.ofReal (Real.log 3 / 2) := by
  have hofReal := ordinaryHypergeometricCut_ofReal_eq 1 (b := 1) (c := 2) (x := -2)
    (by norm_num) (by norm_num) (by norm_num)
  have hcast :
      ordinaryHypergeometricCut ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((-2 : ℝ) : ℂ) =
        ordinaryHypergeometricCut 1 1 2 (-2) := by
    norm_num
  rw [hcast] at hofReal
  rw [hofReal]
  congr 1
  have hB : ProbabilityTheory.beta 1 (2 - 1) = 1 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ProbabilityTheory.beta_one_right zero_lt_one, div_one]
  rw [hB, inv_one, one_mul]
  have hint :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1 - 1) * (1 - (-2 : ℝ) * t) ^ (-(1 : ℝ))) =
        ∫ t in (0 : ℝ)..1, (2 * t + 1)⁻¹ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 - 1 = 0 by norm_num,
      neg_mul, sub_neg_eq_add, Real.rpow_neg_one]
    rw [add_comm]
  rw [hint]
  have hcomp := intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u⁻¹) (a := 0) (b := 1)
    (c := 2) two_ne_zero 1
  simp only [mul_zero, zero_add, mul_one, show (2 : ℝ) + 1 = 3 by norm_num, smul_eq_mul] at hcomp
  rw [integral_inv_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 3), div_one] at hcomp
  linarith

end Complex

namespace Real

/-- Sharpness of the `x < 1` cut condition: at `x = 1` with `(a, b, c) = (1, 1, 2)`, the Euler
integrand reduces to `(1 - t)⁻¹` on `(0, 1)`, which is not integrable. -/
theorem not_integrableOn_Ioo_rpow_mul_one_sub_inv :
    ¬ IntegrableOn
      (fun t : ℝ ↦
        t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1 - 1) * (1 - (1 : ℝ) * t) ^ (-(1 : ℝ)))
      (Set.Ioo (0 : ℝ) 1) volume := by
  intro h
  have h' : IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((0 : ℝ) - 1))
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    simp [Real.rpow_neg_one, show (2 : ℝ) - 1 - 1 = 0 by norm_num]
  rw [TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff] at h'
  norm_num at h'

end Real

end
