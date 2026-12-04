/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.Real.Sign

/-!
# Bridge Thresholding, Proximal Optimality, and Moreau–Yosida Resolvent

Scalar and weighted Euclidean $\ell^q$ bridge thresholding theory for $0 < q \le 1$: the
Marjanovic–Solo (2012) global minimizer classification of the nonconvex $\ell^q$-penalized proximal
objective, the exact trigonometric closed form at $q = 1/2$, endpoint limits to soft thresholding
($q \to 1^-$) and hard thresholding ($q \to 0^+$), vanishing shrinkage as $z \to +\infty$, and the
coordinatewise weighted Moreau–Yosida resolvent characterization on `EuclideanSpace ℝ J`.

## Main declarations

- `Real.bridgeProxObj`, `Real.bridgeInnerThresh`, `Real.bridgeThresholdConst`,
  `Real.bridgeOuterThresh`, `Real.bridgeOuterThresh_eq_add`
- `Real.bridgePosRoot`, `Real.bridgePosRoot_spec`, `Real.bridgePosRoot_unique`,
  `Real.bridgePosRoot_unique_of_inflection_le`
- `Real.bridgeHardThreshold`, `Real.bridgeThreshold`
- `Real.isMinOn_bridgeProxObj_zero_of_abs_lt`, `Real.isMinOn_bridgeProxObj_iff_of_abs_eq`,
  `Real.isMinOn_bridgeProxObj_iff_of_abs_gt`, `Real.isMinOn_bridgeProxObj_bridgeThreshold`
- `Real.bridgeThreshold_half_eq`
- `Real.tendsto_bridgeThreshold_nhdsWithin_one`, `Real.tendsto_bridgeThreshold_nhdsWithin_zero`,
  `Real.tendsto_bridgeThreshold_sub_self_atTop`
- `EuclideanSpace.bridgeThreshold`, `EuclideanSpace.mem_moreauYosidaResolvent_bridgeThreshold`
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Real

/-! ### 1. Scalar bridge proximal objective, thresholds, and positive root -/

/-- Scalar $\ell^q$ bridge proximal objective
$J_{q, \lambda}(z; \theta) = \frac{1}{2}(z - \theta)^2 + \lambda |\theta|^q$. -/
def bridgeProxObj (q lam z θ : ℝ) : ℝ := (z - θ) ^ 2 / 2 + lam * |θ| ^ q

/-- Definitional equality for `Real.bridgeProxObj`. -/
lemma bridgeProxObj_def (q lam z θ : ℝ) :
    bridgeProxObj q lam z θ = (z - θ) ^ 2 / 2 + lam * |θ| ^ q := rfl

/-- Simultaneous sign reflection preserves `Real.bridgeProxObj`. -/
@[simp, grind =]
lemma bridgeProxObj_neg (q lam z θ : ℝ) :
    bridgeProxObj q lam (-z) (-θ) = bridgeProxObj q lam z θ := by
  simp only [bridgeProxObj_def, abs_neg]; ring

/-- At $\lambda = 0$, `Real.bridgeProxObj` reduces to squared error. -/
@[simp, grind =]
lemma bridgeProxObj_zero_mid (q z θ : ℝ) : bridgeProxObj q 0 z θ = (z - θ) ^ 2 / 2 := by
  simp only [bridgeProxObj_def, zero_mul, add_zero]

/-- At $q = 1$, `Real.bridgeProxObj` reduces to the $\ell_1$ Lasso proximal objective. -/
@[simp, grind =]
lemma bridgeProxObj_one (lam z θ : ℝ) :
    bridgeProxObj 1 lam z θ = (z - θ) ^ 2 / 2 + lam * |θ| := by
  simp only [bridgeProxObj_def, rpow_one]

/-- Evaluation of `Real.bridgeProxObj` at $\theta = 0$ for nonzero $q$. -/
lemma bridgeProxObj_zero_right {q : ℝ} (hq : q ≠ 0) (lam z : ℝ) :
    bridgeProxObj q lam z 0 = z ^ 2 / 2 := by
  simp only [bridgeProxObj_def, sub_zero, abs_zero, zero_rpow hq, mul_zero, add_zero]

/-- Inner nonzero-minimizer threshold $\theta_{q, \lambda} = (2\lambda(1 - q))^{1 / (2 - q)}$. -/
def bridgeInnerThresh (q lam : ℝ) : ℝ := (2 * lam * (1 - q)) ^ (1 / (2 - q))

/-- Definitional equality for `Real.bridgeInnerThresh`. -/
lemma bridgeInnerThresh_def (q lam : ℝ) :
    bridgeInnerThresh q lam = (2 * lam * (1 - q)) ^ (1 / (2 - q)) := rfl

/-- At $q = 1$, `Real.bridgeInnerThresh` vanishes identically. -/
@[simp, grind =]
lemma bridgeInnerThresh_one (lam : ℝ) : bridgeInnerThresh 1 lam = 0 := by
  rw [bridgeInnerThresh_def]; norm_num

/-- At $q = 0$, `Real.bridgeInnerThresh` equals $\sqrt{2\lambda}$. -/
@[simp, grind =]
lemma bridgeInnerThresh_zero (lam : ℝ) : bridgeInnerThresh 0 lam = Real.sqrt (2 * lam) := by
  rw [bridgeInnerThresh_def, sub_zero, sub_zero, mul_one]
  rcases le_total 0 (2 * lam) with h | h
  · exact (Real.sqrt_eq_rpow (2 * lam)).symm
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    rcases eq_or_lt_of_le h with h0 | hneg
    · rw [h0]; norm_num
    · rw [Real.rpow_def_of_neg hneg, one_div_mul_eq_div, Real.cos_pi_div_two, mul_zero]

/-- At $q = 1/2$, `Real.bridgeInnerThresh` equals $\lambda^{2/3}$. -/
lemma bridgeInnerThresh_half (lam : ℝ) : bridgeInnerThresh (1 / 2) lam = lam ^ (2 / 3 : ℝ) := by
  rw [bridgeInnerThresh_def, show 2 * lam * (1 - 1 / 2) = lam by ring,
    show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num]

/-- Positivity of `Real.bridgeInnerThresh` for $q < 1$ and $\lambda > 0$. -/
lemma bridgeInnerThresh_pos {q lam : ℝ} (hq1 : q < 1) (hlam : 0 < lam) :
    0 < bridgeInnerThresh q lam := rpow_pos_of_pos (by nlinarith) _

/-- Power identity $\theta_{q, \lambda}^{2 - q} = 2\lambda(1 - q)$ for $q < 1$, $\lambda \ge 0$. -/
lemma bridgeInnerThresh_rpow_two_sub {q lam : ℝ} (hq1 : q < 1) (hlam : 0 ≤ lam) :
    (bridgeInnerThresh q lam) ^ (2 - q) = 2 * lam * (1 - q) := by
  rw [bridgeInnerThresh_def, ← rpow_mul (by nlinarith), one_div_mul_cancel (by linarith), rpow_one]

/-- Power identity $\theta_{q, \lambda}^{q - 1} = \theta_{q, \lambda} / (2\lambda(1 - q))$. -/
lemma bridgeInnerThresh_rpow_sub_one {q lam : ℝ} (hq1 : q < 1) (hlam : 0 < lam) :
    (bridgeInnerThresh q lam) ^ (q - 1) = bridgeInnerThresh q lam / (2 * lam * (1 - q)) := by
  rw [show q - 1 = 1 - (2 - q) by ring, rpow_sub (bridgeInnerThresh_pos hq1 hlam), rpow_one,
    bridgeInnerThresh_rpow_two_sub hq1 hlam.le]

/-- Universal jump-threshold constant $c_q = (2(1 - q))^{1 / (2 - q)}(1 + q / (2(1 - q)))$
for $0 \le q < 1$ (with $\lim_{q \to 1^-} c_q = 1$). -/
def bridgeThresholdConst (q : ℝ) : ℝ :=
  (2 * (1 - q)) ^ (1 / (2 - q)) * (1 + q / (2 * (1 - q)))

/-- Definitional equality for `Real.bridgeThresholdConst`. -/
lemma bridgeThresholdConst_def (q : ℝ) :
    bridgeThresholdConst q = (2 * (1 - q)) ^ (1 / (2 - q)) * (1 + q / (2 * (1 - q))) := rfl

/-- Boundary convention at $q = 1$: `Real.bridgeThresholdConst 1 = 0` via division by zero
(outside the $0 \le q < 1$ domain, where $\lim_{q \to 1^-} c_q = 1$). -/
lemma bridgeThresholdConst_one : bridgeThresholdConst 1 = 0 := by
  rw [bridgeThresholdConst_def]; norm_num

/-- At $q = 0$, `Real.bridgeThresholdConst` equals $\sqrt{2}$. -/
@[simp, grind =]
lemma bridgeThresholdConst_zero : bridgeThresholdConst 0 = Real.sqrt 2 := by
  rw [bridgeThresholdConst_def, sub_zero, sub_zero, zero_div, add_zero, mul_one, mul_one,
    ← Real.sqrt_eq_rpow]

/-- At $q = 1/2$, `Real.bridgeThresholdConst` equals $3/2$. -/
lemma bridgeThresholdConst_half : bridgeThresholdConst (1 / 2) = 3 / 2 := by
  rw [bridgeThresholdConst_def]; norm_num

/-- Positivity of `Real.bridgeThresholdConst` for $0 \le q < 1$. -/
lemma bridgeThresholdConst_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < bridgeThresholdConst q :=
  mul_pos (rpow_pos_of_pos (by linarith) _) (by positivity)

/-- Outer jump threshold $t_{q, \lambda} = \lambda^{1 / (2 - q)} c_q$ for $0 \le q < 1$
(with $\lim_{q \to 1^-} t_{q, \lambda} = \lambda$ for $\lambda > 0$). -/
def bridgeOuterThresh (q lam : ℝ) : ℝ := lam ^ (1 / (2 - q)) * bridgeThresholdConst q

/-- Definitional equality for `Real.bridgeOuterThresh`. -/
lemma bridgeOuterThresh_def (q lam : ℝ) :
    bridgeOuterThresh q lam = lam ^ (1 / (2 - q)) * bridgeThresholdConst q := rfl

/-- Boundary convention at $q = 1$: `Real.bridgeOuterThresh 1 lam = 0` via division by zero
(outside the $0 \le q < 1$ domain, where $\lim_{q \to 1^-} t_{q, \lambda} = \lambda$). -/
lemma bridgeOuterThresh_one (lam : ℝ) : bridgeOuterThresh 1 lam = 0 := by
  simp only [bridgeOuterThresh_def, bridgeThresholdConst_one, mul_zero]

/-- At $q = 0$, `Real.bridgeOuterThresh` equals $\sqrt{2\lambda}$. -/
@[simp, grind =]
lemma bridgeOuterThresh_zero (lam : ℝ) : bridgeOuterThresh 0 lam = Real.sqrt (2 * lam) := by
  rw [bridgeOuterThresh_def, bridgeThresholdConst_zero, sub_zero]
  rcases le_total 0 lam with h | h
  · rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul h, mul_comm]
  · have h2 : 2 * lam ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos h2]
    rcases eq_or_lt_of_le h with h0 | hneg
    · rw [h0, Real.zero_rpow (by norm_num), zero_mul]
    · rw [Real.rpow_def_of_neg hneg, one_div_mul_eq_div, Real.cos_pi_div_two, mul_zero, zero_mul]

/-- At $q = 1/2$, `Real.bridgeOuterThresh` equals $\frac{3}{2} \lambda^{2/3}$. -/
lemma bridgeOuterThresh_half (lam : ℝ) :
    bridgeOuterThresh (1 / 2) lam = (3 / 2 : ℝ) * lam ^ (2 / 3 : ℝ) := by
  rw [bridgeOuterThresh_def, bridgeThresholdConst_half, mul_comm]; norm_num

/-- Positivity of `Real.bridgeOuterThresh` for $0 \le q < 1$ and $\lambda > 0$. -/
lemma bridgeOuterThresh_pos {q lam : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hlam : 0 < lam) :
    0 < bridgeOuterThresh q lam :=
  mul_pos (rpow_pos_of_pos hlam _) (bridgeThresholdConst_pos hq0 hq1)

/-- Fixed-point representation of the outer bridge threshold:
$t_{q, \lambda} = \theta_{q, \lambda} + \lambda q \theta_{q, \lambda}^{q - 1}$. -/
theorem bridgeOuterThresh_eq_add {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    bridgeOuterThresh q lam =
      bridgeInnerThresh q lam + lam * q * (bridgeInnerThresh q lam) ^ (q - 1) := by
  have hinner :
      bridgeInnerThresh q lam = lam ^ (1 / (2 - q)) * (2 * (1 - q)) ^ (1 / (2 - q)) := by
    rw [bridgeInnerThresh_def, show 2 * lam * (1 - q) = lam * (2 * (1 - q)) by ring,
      mul_rpow hlam.le (by linarith)]
  rw [bridgeInnerThresh_rpow_sub_one hq1 hlam, bridgeOuterThresh_def, bridgeThresholdConst_def,
    ← mul_assoc, hinner]
  have hne1 : (1 - q : ℝ) ≠ 0 := by linarith
  have hne_lam : lam ≠ 0 := hlam.ne'
  field_simp

/-- Strict ordering $\theta_{q, \lambda} < t_{q, \lambda}$ for $0 < q < 1$ and $\lambda > 0$. -/
lemma bridgeInnerThresh_lt_bridgeOuterThresh {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) : bridgeInnerThresh q lam < bridgeOuterThresh q lam := by
  rw [bridgeOuterThresh_eq_add hq0 hq1 hlam]
  have hpos := bridgeInnerThresh_pos hq1 hlam
  linarith [show 0 < lam * q * (bridgeInnerThresh q lam) ^ (q - 1) by positivity]

private lemma bridgeSecant_innerThresh {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    bridgeInnerThresh q lam / 2 + lam * (bridgeInnerThresh q lam) ^ (q - 1) =
      bridgeOuterThresh q lam := by
  rw [bridgeOuterThresh_eq_add hq0 hq1 hlam, bridgeInnerThresh_rpow_sub_one hq1 hlam]
  have hne1 : (1 - q : ℝ) ≠ 0 := by linarith
  have hne_lam : lam ≠ 0 := hlam.ne'
  field_simp; ring

private lemma hasDerivAt_bridgeStationary {q lam θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun x : ℝ ↦ x + lam * q * x ^ (q - 1))
      (1 - lam * q * (1 - q) * (θ ^ (2 - q))⁻¹) θ := by
  have hpow : θ ^ (q - 1 - 1) = (θ ^ (2 - q))⁻¹ := by
    rw [← rpow_neg hθ.le]; congr 1; ring
  have hd : HasDerivAt (fun x : ℝ ↦ x + lam * q * x ^ (q - 1))
      (1 + lam * q * ((q - 1) * θ ^ (q - 1 - 1))) θ :=
    (hasDerivAt_id θ).add
      ((hasDerivAt_rpow_const (p := q - 1) (Or.inl hθ.ne')).const_mul (lam * q))
  exact hd.congr_deriv (by rw [hpow]; ring)

private lemma hasDerivAt_bridgeSecant {q lam θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun x : ℝ ↦ x / 2 + lam * x ^ (q - 1))
      (1 / 2 - lam * (1 - q) * (θ ^ (2 - q))⁻¹) θ := by
  have hpow : θ ^ (q - 1 - 1) = (θ ^ (2 - q))⁻¹ := by
    rw [← rpow_neg hθ.le]; congr 1; ring
  have hd : HasDerivAt (fun x : ℝ ↦ x / 2 + lam * x ^ (q - 1))
      (1 / 2 + lam * ((q - 1) * θ ^ (q - 1 - 1))) θ :=
    ((hasDerivAt_id θ).div_const 2).add
      ((hasDerivAt_rpow_const (p := q - 1) (Or.inl hθ.ne')).const_mul lam)
  exact hd.congr_deriv (by rw [hpow]; ring)

private lemma strictMonoOn_bridgeStationary_inflection {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) :
    StrictMonoOn (fun θ : ℝ ↦ θ + lam * q * θ ^ (q - 1))
      (Ici ((lam * q * (1 - q)) ^ (1 / (2 - q)))) := by
  have h1q : 0 < 1 - q := by linarith
  have hbase : 0 < lam * q * (1 - q) := by positivity
  have hinf : 0 < (lam * q * (1 - q)) ^ (1 / (2 - q)) := rpow_pos_of_pos hbase _
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun θ hθ ↦ ?_
  · refine ContinuousOn.add continuousOn_id (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le hinf hx).ne'
  · rw [interior_Ici] at hθ
    have hθpos : 0 < θ := hinf.trans hθ
    rw [(hasDerivAt_bridgeStationary hθpos).deriv]
    have hpow : lam * q * (1 - q) < θ ^ (2 - q) := by
      have hinf_pow :
          ((lam * q * (1 - q)) ^ (1 / (2 - q))) ^ (2 - q) = lam * q * (1 - q) := by
        rw [← rpow_mul hbase.le, one_div_mul_cancel (by linarith), rpow_one]
      rw [← hinf_pow]
      exact rpow_lt_rpow hinf.le hθ (by linarith)
    have hlt1 : lam * q * (1 - q) * (θ ^ (2 - q))⁻¹ < 1 := by
      calc lam * q * (1 - q) * (θ ^ (2 - q))⁻¹
          < lam * q * (1 - q) * (lam * q * (1 - q))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hbase.ne'
    linarith

private lemma strictMonoOn_bridgeStationary {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) :
    StrictMonoOn (fun θ : ℝ ↦ θ + lam * q * θ ^ (q - 1)) (Ici (bridgeInnerThresh q lam)) := by
  refine (strictMonoOn_bridgeStationary_inflection hq0 hq1 hlam).mono (Ici_subset_Ici.mpr ?_)
  rw [bridgeInnerThresh_def]
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  have h1 : lam * q ≤ 2 * lam := by nlinarith
  exact rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right h1 h1q.le) (by positivity)

private lemma strictAntiOn_bridgeSecant {q lam : ℝ} (hq1 : q < 1) (hlam : 0 < lam) :
    StrictAntiOn (fun θ : ℝ ↦ θ / 2 + lam * θ ^ (q - 1)) (Ioc 0 (bridgeInnerThresh q lam)) := by
  have hinner := bridgeInnerThresh_pos hq1 hlam
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (bridgeInnerThresh q lam)) ?_ fun θ hθ ↦ ?_
  · refine ContinuousOn.add (continuousOn_id.div_const 2) (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.1.ne'
  · rw [interior_Ioc] at hθ
    have hθpos : 0 < θ := hθ.1
    rw [(hasDerivAt_bridgeSecant hθpos).deriv]
    have hpow : θ ^ (2 - q) < 2 * lam * (1 - q) := by
      rw [← bridgeInnerThresh_rpow_two_sub hq1 hlam.le]
      exact rpow_lt_rpow hθpos.le hθ.2 (by linarith)
    have hgt : 1 / 2 < lam * (1 - q) * (θ ^ (2 - q))⁻¹ := by
      calc (1 / 2 : ℝ) = lam * (1 - q) * (2 * lam * (1 - q))⁻¹ := by
            have hne1 : (1 - q : ℝ) ≠ 0 := by linarith
            have hne_lam : lam ≠ 0 := hlam.ne'
            field_simp
        _ < lam * (1 - q) * (θ ^ (2 - q))⁻¹ := by gcongr
    linarith

private lemma strictMonoOn_bridgeSecant {q lam : ℝ} (hq1 : q < 1) (hlam : 0 < lam) :
    StrictMonoOn (fun θ : ℝ ↦ θ / 2 + lam * θ ^ (q - 1)) (Ici (bridgeInnerThresh q lam)) := by
  have hinner := bridgeInnerThresh_pos hq1 hlam
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun θ hθ ↦ ?_
  · refine ContinuousOn.add (continuousOn_id.div_const 2) (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le hinner hx).ne'
  · rw [interior_Ici] at hθ
    have hθpos : 0 < θ := hinner.trans hθ
    rw [(hasDerivAt_bridgeSecant hθpos).deriv]
    have hpow : 2 * lam * (1 - q) < θ ^ (2 - q) := by
      rw [← bridgeInnerThresh_rpow_two_sub hq1 hlam.le]
      exact rpow_lt_rpow hinner.le hθ (by linarith)
    have hlt : lam * (1 - q) * (θ ^ (2 - q))⁻¹ < 1 / 2 := by
      calc lam * (1 - q) * (θ ^ (2 - q))⁻¹
          < lam * (1 - q) * (2 * lam * (1 - q))⁻¹ := by gcongr
        _ = 1 / 2 := by
            have hne1 : (1 - q : ℝ) ≠ 0 := by linarith
            have hne_lam : lam ≠ 0 := hlam.ne'
            field_simp
    linarith

/-- Positive active root $\theta^* \in (\theta_{q, \lambda}, r)$ solving
$\theta + \lambda q \theta^{q - 1} = r$ for $r > t_{q, \lambda}$. -/
def bridgePosRoot (q lam r : ℝ) : ℝ :=
  Classical.epsilon fun θ : ℝ ↦
    bridgeInnerThresh q lam < θ ∧ θ < r ∧ θ + lam * q * θ ^ (q - 1) = r

/-- Definitional equality for `Real.bridgePosRoot`. -/
lemma bridgePosRoot_def (q lam r : ℝ) :
    bridgePosRoot q lam r =
      Classical.epsilon fun θ : ℝ ↦
        bridgeInnerThresh q lam < θ ∧ θ < r ∧ θ + lam * q * θ ^ (q - 1) = r := rfl

/-- Specification of `Real.bridgePosRoot`: for $0 < q < 1$, $\lambda > 0$, and
$r > t_{q, \lambda}$, $\theta^* = \mathrm{bridgePosRoot}(q, \lambda, r)$ satisfies
$\theta_{q, \lambda} < \theta^* < r$ and $\theta^* + \lambda q (\theta^*)^{q - 1} = r$. -/
theorem bridgePosRoot_spec {q lam r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    (hr : bridgeOuterThresh q lam < r) :
    bridgeInnerThresh q lam < bridgePosRoot q lam r ∧
      bridgePosRoot q lam r < r ∧
      bridgePosRoot q lam r + lam * q * (bridgePosRoot q lam r) ^ (q - 1) = r := by
  refine Classical.epsilon_spec
    (p := fun θ : ℝ ↦ bridgeInnerThresh q lam < θ ∧ θ < r ∧ θ + lam * q * θ ^ (q - 1) = r) ?_
  set φ : ℝ → ℝ := fun θ ↦ θ + lam * q * θ ^ (q - 1)
  have hinner := bridgeInnerThresh_pos hq1 hlam
  have hlt_r : bridgeInnerThresh q lam < r :=
    (bridgeInnerThresh_lt_bridgeOuterThresh hq0 hq1 hlam).trans hr
  have hcont : ContinuousOn φ (Icc (bridgeInnerThresh q lam) r) := by
    refine ContinuousOn.add continuousOn_id (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hinner.trans_le hx.1).ne'
  have hfa : φ (bridgeInnerThresh q lam) < r := by
    simpa [φ, ← bridgeOuterThresh_eq_add hq0 hq1 hlam] using hr
  have hrpos : 0 < r := hinner.trans hlt_r
  have hfb : r < φ r := by
    have hterm : 0 < lam * q * r ^ (q - 1) := by positivity
    dsimp only [φ]; linarith
  obtain ⟨θ, hθmem, hθeq⟩ := intermediate_value_Icc hlt_r.le hcont ⟨hfa.le, hfb.le⟩
  refine ⟨θ, ?_, ?_, hθeq⟩
  · exact lt_of_le_of_ne hθmem.1 fun h ↦ by rw [← h] at hθeq; linarith
  · exact lt_of_le_of_ne hθmem.2 fun h ↦ by rw [h] at hθeq; linarith

/-- Uniqueness of `Real.bridgePosRoot` on $(\theta_{q, \lambda}, \infty)$. -/
theorem bridgePosRoot_unique {q lam r θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    (hr : bridgeOuterThresh q lam < r) (hlo : bridgeInnerThresh q lam < θ)
    (heq : θ + lam * q * θ ^ (q - 1) = r) : θ = bridgePosRoot q lam r := by
  obtain ⟨hlo', _, heq'⟩ := bridgePosRoot_spec hq0 hq1 hlam hr
  exact (strictMonoOn_bridgeStationary hq0 hq1 hlam).injOn hlo.le hlo'.le (heq.trans heq'.symm)

/-- Scalar bridge hard-thresholding operator
$H_\lambda(z) = z \cdot \mathbf{1}_{|z| > \sqrt{2\lambda}}$. -/
def bridgeHardThreshold (lam z : ℝ) : ℝ := if |z| ≤ Real.sqrt (2 * lam) then 0 else z

/-- Definitional equality for `Real.bridgeHardThreshold`. -/
lemma bridgeHardThreshold_def (lam z : ℝ) :
    bridgeHardThreshold lam z = if |z| ≤ Real.sqrt (2 * lam) then 0 else z := rfl

/-- At $\lambda = 0$, scalar bridge hard thresholding is the identity on $\mathbb{R}$. -/
@[simp, grind =]
lemma bridgeHardThreshold_zero_left (z : ℝ) : bridgeHardThreshold 0 z = z := by
  rw [bridgeHardThreshold_def, mul_zero, Real.sqrt_zero]
  split_ifs with h
  · exact (abs_eq_zero.mp (le_antisymm h (abs_nonneg z))).symm
  · rfl

/-- Scalar bridge hard thresholding is odd in $z$. -/
@[simp, grind =]
lemma bridgeHardThreshold_neg (lam z : ℝ) :
    bridgeHardThreshold lam (-z) = -bridgeHardThreshold lam z := by
  simp only [bridgeHardThreshold_def, abs_neg]; split_ifs <;> ring

/-- Scalar bridge hard thresholding maps $0$ to $0$. -/
@[simp, grind =]
lemma bridgeHardThreshold_zero_right (lam : ℝ) : bridgeHardThreshold lam 0 = 0 := by
  rw [bridgeHardThreshold_def, abs_zero]
  split_ifs with h
  · rfl
  · exact absurd (Real.sqrt_nonneg _) h

/-- Scalar $\ell^q$ bridge-thresholding operator for $0 \le q \le 1$, interpolating between hard
thresholding ($q = 0$) and soft thresholding ($q = 1$). -/
def bridgeThreshold (q lam z : ℝ) : ℝ :=
  if q = 1 then softThreshold lam z
  else if q = 0 then bridgeHardThreshold lam z
  else if 0 < q ∧ q < 1 then
    if |z| ≤ bridgeOuterThresh q lam then 0 else Real.sign z * bridgePosRoot q lam |z|
  else 0

/-- Definitional equality for `Real.bridgeThreshold`. -/
lemma bridgeThreshold_def (q lam z : ℝ) :
    bridgeThreshold q lam z =
      if q = 1 then softThreshold lam z
      else if q = 0 then bridgeHardThreshold lam z
      else if 0 < q ∧ q < 1 then
        if |z| ≤ bridgeOuterThresh q lam then 0 else Real.sign z * bridgePosRoot q lam |z|
      else 0 := rfl

/-- At $q = 1$, `Real.bridgeThreshold` coincides with `Real.softThreshold`. -/
@[simp, grind =]
lemma bridgeThreshold_one (lam z : ℝ) : bridgeThreshold 1 lam z = softThreshold lam z := by
  rw [bridgeThreshold_def]; split_ifs <;> first | rfl | norm_num at *

/-- At $q = 0$, `Real.bridgeThreshold` coincides with `Real.bridgeHardThreshold`. -/
@[simp, grind =]
lemma bridgeThreshold_zero (lam z : ℝ) :
    bridgeThreshold 0 lam z = bridgeHardThreshold lam z := by
  rw [bridgeThreshold_def]; split_ifs <;> first | rfl | norm_num at *

/-- Scalar bridge thresholding is odd in $z$. -/
@[simp, grind =]
lemma bridgeThreshold_neg (q lam z : ℝ) :
    bridgeThreshold q lam (-z) = -bridgeThreshold q lam z := by
  simp only [bridgeThreshold_def, abs_neg, Real.sign_neg]
  split_ifs <;> simp [softThreshold_neg, bridgeHardThreshold_neg]

/-- For $\lambda \ge 0$, scalar bridge thresholding maps $0$ to $0$. -/
lemma bridgeThreshold_zero_right {q lam : ℝ} (hlam : 0 ≤ lam) : bridgeThreshold q lam 0 = 0 := by
  rw [bridgeThreshold_def]
  split_ifs with h1 h0 hq hle
  · exact softThreshold_zero_right_of_nonneg hlam
  · exact bridgeHardThreshold_zero_right lam
  · rfl
  · exfalso; apply hle
    rw [abs_zero, bridgeOuterThresh_def]
    exact mul_nonneg (rpow_nonneg hlam _) (bridgeThresholdConst_pos hq.1.le hq.2).le
  · rfl

/-- Deadzone branch of `Real.bridgeThreshold` for $0 < q < 1$: whenever
$|z| \le t_{q, \lambda}$, `bridgeThreshold q lam z = 0`. -/
lemma bridgeThreshold_of_abs_le {q lam z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hz : |z| ≤ bridgeOuterThresh q lam) : bridgeThreshold q lam z = 0 := by
  rw [bridgeThreshold_def]; split_ifs <;> first | rfl | linarith

/-- Active branch of `Real.bridgeThreshold` for $0 < q < 1$: whenever
$t_{q, \lambda} < |z|$, `bridgeThreshold q lam z = Real.sign z * bridgePosRoot q lam |z|`. -/
lemma bridgeThreshold_of_abs_gt {q lam z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hz : bridgeOuterThresh q lam < |z|) :
    bridgeThreshold q lam z = Real.sign z * bridgePosRoot q lam |z| := by
  rw [bridgeThreshold_def]; split_ifs <;> first | rfl | tauto | linarith

/-! ### 2. Marjanovic–Solo (2012) global minimizer characterization -/

private lemma sign_mul_abs_self (z : ℝ) : Real.sign z * |z| = z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma abs_sign_mul {z x : ℝ} (hz : z ≠ 0) : |Real.sign z * x| = |x| := by
  rcases lt_or_gt_of_ne hz with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private lemma bridgeProxObj_eq_abs_add (q lam z θ : ℝ) :
    bridgeProxObj q lam z θ = bridgeProxObj q lam |z| |θ| + (|z| * |θ| - z * θ) := by
  rw [bridgeProxObj_def, bridgeProxObj_def, abs_abs]
  ring_nf
  simp only [sq_abs]
  ring

private lemma bridgeProxObj_abs_le (q lam z θ : ℝ) :
    bridgeProxObj q lam |z| |θ| ≤ bridgeProxObj q lam z θ := by
  have hsign : 0 ≤ |z| * |θ| - z * θ :=
    sub_nonneg.mpr ((le_abs_self (z * θ)).trans_eq (abs_mul z θ))
  linarith [bridgeProxObj_eq_abs_add q lam z θ]

private lemma bridgeProxObj_sign_mul {q lam z θ : ℝ} (hz : z ≠ 0) (hθ : 0 ≤ θ) :
    bridgeProxObj q lam z (Real.sign z * θ) = bridgeProxObj q lam |z| θ := by
  rw [bridgeProxObj_eq_abs_add, abs_sign_mul hz, abs_of_nonneg hθ]
  have halign : |z| * θ = z * (Real.sign z * θ) := by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]; ring
    · rw [abs_of_pos h, Real.sign_of_pos h]; ring
  rw [halign, sub_self, add_zero]

private lemma abs_mul_abs_eq_mul_iff {z θ : ℝ} (hz : z ≠ 0) :
    |z| * |θ| = z * θ ↔ θ = Real.sign z * |θ| := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg]
    constructor
    · intro h
      have h1 : θ = -|θ| := (mul_left_cancel₀ hneg.ne (by linarith)).symm
      nth_rw 1 [h1]; ring
    · intro h
      rw [h, show (-1 : ℝ) * |θ| = -|θ| by ring, abs_neg, abs_abs]; ring
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, one_mul]
    exact ⟨fun h ↦ (mul_left_cancel₀ hpos.ne' h).symm, fun h ↦ by rw [h, abs_abs]⟩

private lemma bridgeProxObj_pos_sub_zero {q : ℝ} (hq : q ≠ 0) (lam r : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    bridgeProxObj q lam r θ - bridgeProxObj q lam r 0 =
      θ * (θ / 2 + lam * θ ^ (q - 1) - r) := by
  rw [bridgeProxObj_zero_right hq, bridgeProxObj_def, abs_of_pos hθ]
  have hpow : θ * θ ^ (q - 1) = θ ^ q := by
    nth_rw 2 [show q = (q - 1) + 1 by ring]
    rw [rpow_add hθ, rpow_one]; ring
  calc (r - θ) ^ 2 / 2 + lam * θ ^ q - r ^ 2 / 2
      = θ * (θ / 2 - r) + lam * (θ * θ ^ (q - 1)) := by rw [hpow]; ring
    _ = θ * (θ / 2 + lam * θ ^ (q - 1) - r) := by ring

private lemma hasDerivAt_bridgeProxObj_pos (q lam r : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (r - x) ^ 2 / 2 + lam * x ^ q)
      (-(r - u) + lam * (q * u ^ (q - 1))) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (r - x) ^ 2 / 2) (2 * (r - u) ^ 1 * (-1) / 2) u :=
    (((hasDerivAt_id u).const_sub r).pow 2).div_const 2
  have h2 : HasDerivAt (fun x : ℝ ↦ lam * x ^ q) (lam * (q * u ^ (q - 1))) u :=
    (hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul lam
  convert h1.add h2 using 1; ring

private lemma bridgeOuterThresh_le_secant {q lam θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hθ : 0 < θ) :
    bridgeOuterThresh q lam ≤ θ / 2 + lam * θ ^ (q - 1) ∧
      (θ / 2 + lam * θ ^ (q - 1) = bridgeOuterThresh q lam ↔ θ = bridgeInnerThresh q lam) := by
  have hinner := bridgeInnerThresh_pos hq1 hlam
  have hval := bridgeSecant_innerThresh hq0 hq1 hlam
  rcases lt_trichotomy θ (bridgeInnerThresh q lam) with hlt | rfl | hgt
  · have hlt_val := strictAntiOn_bridgeSecant hq1 hlam ⟨hθ, hlt.le⟩ ⟨hinner, le_rfl⟩ hlt
    dsimp only at hlt_val
    rw [hval] at hlt_val
    exact ⟨hlt_val.le, ⟨fun h ↦ absurd h hlt_val.ne', fun h ↦ absurd h hlt.ne⟩⟩
  · rw [hval]; exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hlt_val := strictMonoOn_bridgeSecant hq1 hlam le_rfl hgt.le hgt
    dsimp only at hlt_val
    rw [hval] at hlt_val
    exact ⟨hlt_val.le, ⟨fun h ↦ absurd h hlt_val.ne', fun h ↦ absurd h hgt.ne'⟩⟩

private lemma bridgeProxObj_zero_lt_of_abs_lt {q lam z θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hz : |z| < bridgeOuterThresh q lam) (hθ : θ ≠ 0) :
    bridgeProxObj q lam z 0 < bridgeProxObj q lam z θ := by
  have hθpos : 0 < |θ| := abs_pos.mpr hθ
  have hsec := (bridgeOuterThresh_le_secant hq0 hq1 hlam hθpos).1
  have hsub : 0 < bridgeProxObj q lam |z| |θ| - bridgeProxObj q lam |z| 0 := by
    rw [bridgeProxObj_pos_sub_zero hq0.ne' lam |z| hθpos]; exact mul_pos hθpos (by linarith)
  have h0 : bridgeProxObj q lam z 0 = bridgeProxObj q lam |z| 0 := by
    rw [bridgeProxObj_zero_right hq0.ne', bridgeProxObj_zero_right hq0.ne', sq_abs]
  linarith [bridgeProxObj_abs_le q lam z θ]

/-- Marjanovic–Solo (2012) deadzone regime: for $0 < q < 1$, $\lambda > 0$, and
$|z| < t_{q, \lambda}$, $\theta = 0$ is a global minimizer of `Real.bridgeProxObj q lam z`. -/
theorem isMinOn_bridgeProxObj_zero_of_abs_lt {q lam z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hz : |z| < bridgeOuterThresh q lam) :
    IsMinOn (bridgeProxObj q lam z) Set.univ 0 := by
  rw [isMinOn_univ_iff]
  intro θ
  rcases eq_or_ne θ 0 with rfl | hθ
  · exact le_rfl
  · exact (bridgeProxObj_zero_lt_of_abs_lt hq0 hq1 hlam hz hθ).le

/-- Uniqueness of the zero global minimizer in the deadzone $|z| < t_{q, \lambda}$. -/
theorem isMinOn_bridgeProxObj_iff_of_abs_lt {q lam z θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hz : |z| < bridgeOuterThresh q lam) :
    IsMinOn (bridgeProxObj q lam z) Set.univ θ ↔ θ = 0 := by
  constructor
  · intro hmin
    by_contra hθ
    have hlt := bridgeProxObj_zero_lt_of_abs_lt hq0 hq1 hlam hz hθ
    have hle : bridgeProxObj q lam z θ ≤ bridgeProxObj q lam z 0 := hmin (mem_univ 0)
    linarith
  · rintro rfl; exact isMinOn_bridgeProxObj_zero_of_abs_lt hq0 hq1 hlam hz

/-- Marjanovic–Solo (2012) jump-tie regime: for $0 < q < 1$, $\lambda > 0$, and
$|z| = t_{q, \lambda}$, the global minimizers of `Real.bridgeProxObj q lam z` are precisely
$0$ and $\mathrm{sign}(z) \theta_{q, \lambda}$. -/
theorem isMinOn_bridgeProxObj_iff_of_abs_eq {q lam z θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hz : |z| = bridgeOuterThresh q lam) :
    IsMinOn (bridgeProxObj q lam z) Set.univ θ ↔
      θ = 0 ∨ θ = Real.sign z * bridgeInnerThresh q lam := by
  have hzpos : 0 < |z| := hz ▸ bridgeOuterThresh_pos hq0.le hq1 hlam
  have hzne : z ≠ 0 := abs_pos.mp hzpos
  have hinner := bridgeInnerThresh_pos hq1 hlam
  have hnonneg : ∀ u : ℝ, 0 ≤ u →
      bridgeProxObj q lam |z| 0 ≤ bridgeProxObj q lam |z| u ∧
        (bridgeProxObj q lam |z| u = bridgeProxObj q lam |z| 0 ↔
          u = 0 ∨ u = bridgeInnerThresh q lam) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hupos
    · exact ⟨le_rfl, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩⟩
    · obtain ⟨hsec, heq⟩ := bridgeOuterThresh_le_secant hq0 hq1 hlam hupos
      have hsub := bridgeProxObj_pos_sub_zero hq0.ne' lam |z| hupos
      rw [hz] at hsub ⊢
      have hge : 0 ≤ bridgeProxObj q lam (bridgeOuterThresh q lam) u -
          bridgeProxObj q lam (bridgeOuterThresh q lam) 0 := by
        rw [hsub]; exact mul_nonneg hupos.le (sub_nonneg.mpr hsec)
      refine ⟨by linarith, ?_⟩
      rw [← sub_eq_zero, hsub, mul_eq_zero, sub_eq_zero, heq, or_iff_right hupos.ne']
  have h0 : bridgeProxObj q lam z 0 = bridgeProxObj q lam |z| 0 := by
    rw [bridgeProxObj_zero_right hq0.ne', bridgeProxObj_zero_right hq0.ne', sq_abs]
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle : bridgeProxObj q lam z θ ≤ bridgeProxObj q lam z 0 := hmin 0
    have hge_abs := (hnonneg |θ| (abs_nonneg θ)).1
    have heq1 : bridgeProxObj q lam |z| |θ| = bridgeProxObj q lam |z| 0 := by
      linarith [bridgeProxObj_abs_le q lam z θ]
    have hle_prod : |z| * |θ| ≤ z * θ := by
      linarith [bridgeProxObj_eq_abs_add q lam z θ]
    have heq2 : |z| * |θ| = z * θ :=
      le_antisymm hle_prod ((le_abs_self (z * θ)).trans_eq (abs_mul z θ))
    rcases (hnonneg |θ| (abs_nonneg θ)).2.mp heq1 with habs0 | habs_in
    · exact Or.inl (abs_eq_zero.mp habs0)
    · exact Or.inr (by rw [(abs_mul_abs_eq_mul_iff hzne).mp heq2, habs_in])
  · intro hmem θ'
    have hθ_eq : bridgeProxObj q lam z θ = bridgeProxObj q lam z 0 := by
      rcases hmem with rfl | rfl
      · rfl
      · rw [bridgeProxObj_sign_mul hzne hinner.le, h0]
        exact (hnonneg _ hinner.le).2.mpr (Or.inr rfl)
    linarith [bridgeProxObj_abs_le q lam z θ', (hnonneg |θ'| (abs_nonneg θ')).1]

/-- Marjanovic–Solo (2012) active-branch regime: for $0 < q < 1$, $\lambda > 0$, and
$|z| > t_{q, \lambda}$, $\mathrm{sign}(z) \cdot \mathrm{bridgePosRoot}(q, \lambda, |z|)$ is the
unique global minimizer of `Real.bridgeProxObj q lam z`. -/
theorem isMinOn_bridgeProxObj_iff_of_abs_gt {q lam z θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hz : bridgeOuterThresh q lam < |z|) :
    IsMinOn (bridgeProxObj q lam z) Set.univ θ ↔
      θ = Real.sign z * bridgePosRoot q lam |z| := by
  have hzpos : 0 < |z| := (bridgeOuterThresh_pos hq0.le hq1 hlam).trans hz
  have hzne : z ≠ 0 := abs_pos.mp hzpos
  set θStar := bridgePosRoot q lam |z|
  obtain ⟨hlo, _, heq⟩ := bridgePosRoot_spec hq0 hq1 hlam hz
  have hinner := bridgeInnerThresh_pos hq1 hlam
  have hStarPos : 0 < θStar := hinner.trans hlo
  set f : ℝ → ℝ := fun u ↦ (|z| - u) ^ 2 / 2 + lam * u ^ q
  have hf_eq : ∀ u : ℝ, 0 ≤ u → bridgeProxObj q lam |z| u = f u := fun u hu ↦ by
    simp only [bridgeProxObj_def, abs_of_nonneg hu, f]
  have hcont_pos : ∀ a : ℝ, 0 < a → ContinuousOn f (Ici a) := fun a ha ↦ by
    refine ContinuousOn.add ((continuousOn_const.sub continuousOn_id).pow 2 |>.div_const 2)
      (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha.trans_le hx).ne'
  have hanti_mid : StrictAntiOn f (Icc (bridgeInnerThresh q lam) θStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((hcont_pos _ hinner).mono Icc_subset_Ici_self) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_bridgeProxObj_pos q lam |z| (hinner.trans hu.1)).deriv]
    have hlt_stat := strictMonoOn_bridgeStationary hq0 hq1 hlam hu.1.le hlo.le hu.2
    linarith
  have hmono_hi : StrictMonoOn f (Ici θStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (hcont_pos _ hStarPos) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [(hasDerivAt_bridgeProxObj_pos q lam |z| (hStarPos.trans hu)).deriv]
    have hgt_stat := strictMonoOn_bridgeStationary hq0 hq1 hlam hlo.le (hlo.le.trans hu.le) hu
    linarith
  have hf_inner_lt_zero : f (bridgeInnerThresh q lam) < bridgeProxObj q lam |z| 0 := by
    rw [← hf_eq _ hinner.le, ← sub_lt_zero, bridgeProxObj_pos_sub_zero hq0.ne' lam |z| hinner,
      bridgeSecant_innerThresh hq0 hq1 hlam]
    exact mul_neg_of_pos_of_neg hinner (by linarith)
  have hf_star_lt_inner : f θStar < f (bridgeInnerThresh q lam) :=
    hanti_mid ⟨le_rfl, hlo.le⟩ ⟨hlo.le, le_rfl⟩ hlo
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≠ θStar →
      bridgeProxObj q lam |z| θStar < bridgeProxObj q lam |z| u := by
    intro u hu hune
    rw [hf_eq θStar hStarPos.le]
    rcases lt_or_ge u (bridgeInnerThresh q lam) with hu_in | hu_in
    · rcases eq_or_lt_of_le hu with rfl | hupos
      · exact hf_star_lt_inner.trans hf_inner_lt_zero
      · have hsec := (bridgeOuterThresh_le_secant hq0 hq1 hlam hupos).1
        have hsub : f (bridgeInnerThresh q lam) < f u := by
          rw [← hf_eq _ hinner.le, ← hf_eq _ hu, ← sub_pos]
          have h1 := bridgeProxObj_pos_sub_zero hq0.ne' lam |z| hupos
          have h2 : bridgeProxObj q lam |z| (bridgeInnerThresh q lam) - bridgeProxObj q lam |z| 0 =
              bridgeInnerThresh q lam * (bridgeOuterThresh q lam - |z|) := by
            rw [bridgeProxObj_pos_sub_zero hq0.ne' lam |z| hinner,
              bridgeSecant_innerThresh hq0 hq1 hlam]
          have h3 : u * (bridgeOuterThresh q lam - |z|) ≤
              u * (u / 2 + lam * u ^ (q - 1) - |z|) :=
            mul_le_mul_of_nonneg_left (by linarith) hupos.le
          have h4 : bridgeInnerThresh q lam * (bridgeOuterThresh q lam - |z|) <
              u * (bridgeOuterThresh q lam - |z|) :=
            mul_lt_mul_of_neg_right hu_in (by linarith)
          linarith
        rw [hf_eq _ hu]; exact hf_star_lt_inner.trans hsub
    · rw [hf_eq u hu]
      rcases lt_trichotomy u θStar with hlt | rfl | hgt
      · exact hanti_mid ⟨hu_in, hlt.le⟩ ⟨hlo.le, le_rfl⟩ hlt
      · exact absurd rfl hune
      · exact hmono_hi le_rfl hgt.le hgt
  have hval_star : bridgeProxObj q lam z (Real.sign z * θStar) = bridgeProxObj q lam |z| θStar :=
    bridgeProxObj_sign_mul hzne hStarPos.le
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle : bridgeProxObj q lam z θ ≤ bridgeProxObj q lam z (Real.sign z * θStar) :=
      hmin (Real.sign z * θStar)
    rw [hval_star] at hle
    have habs_eq : |θ| = θStar := by
      by_contra hne
      linarith [bridgeProxObj_abs_le q lam z θ, hnonneg |θ| (abs_nonneg θ) hne]
    have hle_prod : |z| * |θ| ≤ z * θ := by
      have hle_abs : bridgeProxObj q lam |z| θStar ≤ bridgeProxObj q lam |z| |θ| := by rw [habs_eq]
      linarith [bridgeProxObj_eq_abs_add q lam z θ]
    have halign : |z| * |θ| = z * θ :=
      le_antisymm hle_prod ((le_abs_self (z * θ)).trans_eq (abs_mul z θ))
    rw [(abs_mul_abs_eq_mul_iff hzne).mp halign, habs_eq]
  · rintro rfl θ'
    rw [hval_star]
    have hle_abs : bridgeProxObj q lam |z| θStar ≤ bridgeProxObj q lam |z| |θ'| := by
      rcases eq_or_ne |θ'| θStar with h | h
      · rw [h]
      · exact (hnonneg |θ'| (abs_nonneg θ') h).le
    linarith [bridgeProxObj_abs_le q lam z θ']

/-- Global proximal optimality of `Real.bridgeThreshold` for $0 < q \le 1$ and $\lambda > 0$. -/
theorem isMinOn_bridgeProxObj_bridgeThreshold {q lam : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlam : 0 < lam) (z : ℝ) :
    IsMinOn (bridgeProxObj q lam z) Set.univ (bridgeThreshold q lam z) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq1'
  · rw [bridgeThreshold_one]
    have h := isMinOn_proximal_softThreshold hlam.le z
    rw [isMinOn_univ_iff] at h ⊢
    intro θ
    simpa only [bridgeProxObj_one, one_div, inv_mul_eq_div] using h θ
  · rcases lt_trichotomy |z| (bridgeOuterThresh q lam) with hlt | heq | hgt
    · rw [bridgeThreshold_of_abs_le hq0 hq1' hlt.le]
      exact isMinOn_bridgeProxObj_zero_of_abs_lt hq0 hq1' hlam hlt
    · rw [bridgeThreshold_of_abs_le hq0 hq1' heq.le]
      exact (isMinOn_bridgeProxObj_iff_of_abs_eq hq0 hq1' hlam heq).mpr (Or.inl rfl)
    · rw [bridgeThreshold_of_abs_gt hq0 hq1' hgt]
      exact (isMinOn_bridgeProxObj_iff_of_abs_gt hq0 hq1' hlam hgt).mpr rfl

/-- Pointwise inequality form of global proximal optimality for `Real.bridgeThreshold`. -/
theorem bridgeProxObj_bridgeThreshold_le {q lam : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlam : 0 < lam) (z θ : ℝ) :
    bridgeProxObj q lam z (bridgeThreshold q lam z) ≤ bridgeProxObj q lam z θ :=
  isMinOn_bridgeProxObj_bridgeThreshold hq0 hq1 hlam z (mem_univ θ)

/-! ### 3. Exact trigonometric closed form at $q = 1 / 2$ -/

/-- Exact trigonometric closed form for $\ell^{1/2}$ bridge thresholding: for $\lambda > 0$ and
$|z| > \frac{3}{2} \lambda^{2/3}$,
$S_{1/2, \lambda}(z) = \frac{2}{3} z \left(1 + \cos\left(\frac{2\pi}{3} - \frac{2}{3}
\arccos\left(\frac{\lambda}{4}\left(\frac{|z|}{3}\right)^{-3/2}\right)\right)\right)$. -/
theorem bridgeThreshold_half_eq {lam z : ℝ} (hlam : 0 < lam)
    (hz : (3 / 2 : ℝ) * lam ^ (2 / 3 : ℝ) < |z|) :
    bridgeThreshold (1 / 2) lam z =
      (2 / 3 : ℝ) * z *
        (1 + Real.cos (2 * Real.pi / 3 -
          (2 / 3 : ℝ) * Real.arccos ((lam / 4) * (|z| / 3) ^ (-(3 / 2 : ℝ))))) := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have houter : bridgeOuterThresh (1 / 2) lam < |z| := by rwa [bridgeOuterThresh_half]
  rw [bridgeThreshold_of_abs_gt hq0 hq1 houter]
  set r := |z|
  have hrpos : 0 < r := (bridgeOuterThresh_pos hq0.le hq1 hlam).trans houter
  set u := (lam / 4) * (r / 3) ^ (-(3 / 2 : ℝ))
  have hupos : 0 < u := by positivity
  have hlam23_pos : 0 < lam ^ (2 / 3 : ℝ) := rpow_pos_of_pos hlam _
  have hpow_lt : (r / 3) ^ (-(3 / 2 : ℝ)) < (lam ^ (2 / 3 : ℝ) / 2) ^ (-(3 / 2 : ℝ)) :=
    rpow_lt_rpow_of_neg (by positivity) (by linarith) (by norm_num)
  have hpow_simp : (lam ^ (2 / 3 : ℝ) / 2) ^ (-(3 / 2 : ℝ)) = lam⁻¹ * (2 * Real.sqrt 2) := by
    rw [div_eq_mul_inv, mul_rpow hlam23_pos.le (by positivity), ← rpow_mul hlam.le,
      show (2 / 3 : ℝ) * -(3 / 2 : ℝ) = -1 by norm_num, rpow_neg hlam.le, rpow_one,
      inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_neg,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one,
      ← Real.sqrt_eq_rpow]
  have hu_lt_sqrt : u < Real.sqrt 2 / 2 := by
    calc u = (lam / 4) * (r / 3) ^ (-(3 / 2 : ℝ)) := rfl
      _ < (lam / 4) * (lam⁻¹ * (2 * Real.sqrt 2)) := by
          rw [← hpow_simp]; exact mul_lt_mul_of_pos_left hpow_lt (by positivity)
      _ = Real.sqrt 2 / 2 := by have hne : lam ≠ 0 := hlam.ne'; field_simp; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_lt_one : u < 1 := by linarith
  set α := Real.arccos u
  have hα_lt : α < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos (by norm_num) ⟨by linarith, by linarith⟩ hupos
  have hα_gt : Real.pi / 4 < α := by
    have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos])]
    exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ (hu_lt_sqrt.trans_eq hcos_pi4.symm)
  set β := 2 * Real.pi / 3 - (2 / 3 : ℝ) * α
  have hβ_gt : Real.pi / 3 < β := by dsimp only [β]; linarith
  have hβ_lt : β < Real.pi / 2 := by dsimp only [β]; linarith
  have hcosβ_lt : Real.cos β < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hβ_gt
  set θ := (2 / 3 : ℝ) * r * (1 + Real.cos β)
  have hθ_gt_inner : bridgeInnerThresh (1 / 2) lam < θ := by
    have hcosβ_pos : 0 < Real.cos β :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt⟩
    rw [bridgeInnerThresh_half]
    calc lam ^ (2 / 3 : ℝ) = (2 / 3 : ℝ) * ((3 / 2 : ℝ) * lam ^ (2 / 3 : ℝ)) * 1 := by ring
      _ < (2 / 3 : ℝ) * r * (1 + Real.cos β) := by gcongr; linarith
  have hθ_pos : 0 < θ := (bridgeInnerThresh_pos hq1 hlam).trans hθ_gt_inner
  have hcos3β : 1 + Real.cos (3 * β) = 2 * u ^ 2 := by
    rw [show 3 * β = 2 * Real.pi - 2 * α by dsimp only [β]; ring, Real.cos_two_pi_sub,
      Real.cos_two_mul, Real.cos_arccos (by linarith) (by linarith)]
    ring
  have hu_sq : u ^ 2 = lam ^ 2 * 27 / (16 * r ^ 3) := by
    have hr3pos : 0 < r / 3 := by positivity
    have hpow2 : ((r / 3) ^ (-(3 / 2 : ℝ))) ^ 2 = 27 / r ^ 3 := by
      rw [← rpow_natCast ((r / 3) ^ (-(3 / 2 : ℝ))) 2, ← rpow_mul hr3pos.le,
        show (-(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = -3 by norm_num, rpow_neg hr3pos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
      have hrne : r ≠ 0 := hrpos.ne'; field_simp; norm_num
    calc u ^ 2 = (lam / 4) ^ 2 * ((r / 3) ^ (-(3 / 2 : ℝ))) ^ 2 := by dsimp only [u]; ring
      _ = lam ^ 2 * 27 / (16 * r ^ 3) := by rw [hpow2]; ring
  have hsq_eq : (Real.sqrt θ * (r - θ)) ^ 2 = (lam / 2) ^ 2 := by
    have h1 : θ * (r - θ) ^ 2 = 2 * r ^ 3 / 27 * (1 - 3 * Real.cos β + 4 * Real.cos β ^ 3) := by
      dsimp only [θ]; ring
    have h2 : 1 - 3 * Real.cos β + 4 * Real.cos β ^ 3 = 1 + Real.cos (3 * β) := by
      rw [Real.cos_three_mul]; ring
    rw [mul_pow, Real.sq_sqrt hθ_pos.le, h1, h2, hcos3β, hu_sq]
    have hrne : r ≠ 0 := hrpos.ne'; field_simp; ring
  have hprod_eq : Real.sqrt θ * (r - θ) = lam / 2 := by
    have hθ_lt_r : θ < r := by
      calc θ = (2 / 3 : ℝ) * r * (1 + Real.cos β) := rfl
        _ < (2 / 3 : ℝ) * r * (3 / 2) := by gcongr; linarith
        _ = r := by ring
    exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (by positivity)).mp hsq_eq
  have heq_root : θ + lam * (1 / 2) * θ ^ ((1 / 2 : ℝ) - 1) = r := by
    have hsqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ_pos
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, rpow_neg hθ_pos.le, ← Real.sqrt_eq_rpow]
    have hne : Real.sqrt θ ≠ 0 := hsqrt_pos.ne'
    field_simp; linarith
  have hroot : θ = bridgePosRoot (1 / 2) lam r :=
    bridgePosRoot_unique hq0 hq1 hlam houter hθ_gt_inner heq_root
  rw [← hroot]
  calc Real.sign z * ((2 / 3 : ℝ) * r * (1 + Real.cos β))
      = (2 / 3 : ℝ) * (Real.sign z * |z|) * (1 + Real.cos β) := by dsimp only [r]; ring
    _ = (2 / 3 : ℝ) * z * (1 + Real.cos β) := by rw [sign_mul_abs_self]

/-! ### 4. Endpoint limits (`q → 1⁻`, `q → 0⁺`) and large-`|z|` asymptotic -/

private lemma metric_tendsto_nhdsWithin_of_eventually {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (h : ∀ ε > 0, ∀ᶠ q in 𝓝[s] a, dist (f q) b < ε) : Tendsto f (𝓝[s] a) (𝓝 b) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h ε hε))
  exact ⟨δ, hδ, fun q hq hd ↦ hb hd hq⟩

private lemma tendsto_nhdsWithin_of_continuousAt {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : ContinuousAt f a) (hab : f a = b) : Tendsto f (𝓝[s] a) (𝓝 b) :=
  hab ▸ hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_sub_one_nhdsWithin_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ ↦ c ^ (q - 1)) (𝓝[<] 1) (𝓝 1) := by
  have hexp : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[<] 1) (𝓝 0) :=
    tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by norm_num)
  simpa using tendsto_const_nhds.rpow hexp (Or.inl hc.ne')

private lemma tendsto_stationary_fixed_nhdsWithin_one {lam c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ ↦ c + lam * q * c ^ (q - 1)) (𝓝[<] 1) (𝓝 (c + lam)) := by
  have hq : Tendsto (fun q : ℝ ↦ q) (𝓝[<] 1) (𝓝 1) := continuousAt_id.continuousWithinAt
  simpa using tendsto_const_nhds.add
    ((tendsto_const_nhds.mul hq).mul (tendsto_rpow_sub_one_nhdsWithin_one hc))

private lemma tendsto_bridgeOuterThresh_nhdsWithin_one {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun q ↦ bridgeOuterThresh q lam) (𝓝[<] 1) (𝓝 lam) := by
  have h_eq : ∀ᶠ q in 𝓝[<] (1 : ℝ),
      bridgeOuterThresh q lam =
        lam ^ (1 / (2 - q)) *
          ((2 * (1 - q)) ^ (1 / (2 - q)) + q * (2 * (1 - q)) ^ ((q - 1) / (2 - q))) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hpos2 : 0 < 2 * (1 - q) := by linarith [show q < 1 from hq]
    have hne2 : 2 - q ≠ 0 := by linarith [show q < 1 from hq]
    rw [bridgeOuterThresh_def, bridgeThresholdConst_def, mul_add, mul_one, mul_div_left_comm,
      ← rpow_sub_one hpos2.ne', show 1 / (2 - q) - 1 = (q - 1) / (2 - q) by field_simp; ring]
  rw [tendsto_congr' h_eq]
  have hexp1 : Tendsto (fun q : ℝ ↦ 1 / (2 - q)) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_continuousAt (by fun_prop (disch := norm_num)) (by norm_num)
  have hlam_lim : Tendsto (fun q : ℝ ↦ lam ^ (1 / (2 - q))) (𝓝[<] 1) (𝓝 lam) := by
    simpa only [rpow_one] using tendsto_const_nhds.rpow hexp1 (Or.inl hlam.ne')
  have hbase0 : Tendsto (fun q : ℝ ↦ 2 * (1 - q)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by norm_num)
  have hterm1 : Tendsto (fun q : ℝ ↦ (2 * (1 - q)) ^ (1 / (2 - q))) (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_rpow one_ne_zero] using hbase0.rpow hexp1 (Or.inr zero_lt_one)
  have hmul_log :
      Tendsto (fun q : ℝ ↦ (2 * (1 - q)) * Real.log (2 * (1 - q))) (𝓝[<] 1) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (Real.continuous_mul_log.tendsto 0).comp hbase0
  have hexp_arg :
      Tendsto (fun q : ℝ ↦ Real.log (2 * (1 - q)) * ((q - 1) / (2 - q))) (𝓝[<] 1) (𝓝 0) := by
    have h_rewrite : ∀ᶠ q in 𝓝[<] (1 : ℝ),
        Real.log (2 * (1 - q)) * ((q - 1) / (2 - q)) =
          -(1 / (2 * (2 - q))) * ((2 * (1 - q)) * Real.log (2 * (1 - q))) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hne : 2 - q ≠ 0 := by linarith [show q < 1 from hq]
      field_simp; ring
    rw [tendsto_congr' h_rewrite]
    have hcoeff : Tendsto (fun q : ℝ ↦ -(1 / (2 * (2 - q)))) (𝓝[<] 1) (𝓝 (-(1 / 2))) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop (disch := norm_num)) (by norm_num)
    simpa using hcoeff.mul hmul_log
  have hterm2 : Tendsto (fun q : ℝ ↦ (2 * (1 - q)) ^ ((q - 1) / (2 - q))) (𝓝[<] 1) (𝓝 1) := by
    have hlog_exp :
        Tendsto (fun q : ℝ ↦ Real.exp (Real.log (2 * (1 - q)) * ((q - 1) / (2 - q))))
          (𝓝[<] 1) (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hexp_arg
    refine hlog_exp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (Real.rpow_def_of_pos (by linarith [show q < 1 from hq]) _).symm
  have hq_id : Tendsto (fun q : ℝ ↦ q) (𝓝[<] 1) (𝓝 1) := continuousAt_id.continuousWithinAt
  simpa only [zero_add, one_mul, mul_one] using hlam_lim.mul (hterm1.add (hq_id.mul hterm2))

/-- Endpoint limit $q \to 1^-$: for $\lambda > 0$, scalar bridge thresholding converges pointwise to
soft thresholding as $q \to 1^-$. -/
theorem tendsto_bridgeThreshold_nhdsWithin_one {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    Tendsto (fun q ↦ bridgeThreshold q lam z) (𝓝[<] 1) (𝓝 (softThreshold lam z)) := by
  have houter := tendsto_bridgeOuterThresh_nhdsWithin_one hlam
  have hinner : Tendsto (fun q ↦ bridgeInnerThresh q lam) (𝓝[<] 1) (𝓝 0) := by
    have hbase : Tendsto (fun q : ℝ ↦ 2 * lam * (1 - q)) (𝓝[<] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by ring)
    have hexp1 : Tendsto (fun q : ℝ ↦ 1 / (2 - q)) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop (disch := norm_num)) (by norm_num)
    simpa only [bridgeInnerThresh_def, zero_rpow one_ne_zero] using
      hbase.rpow hexp1 (Or.inr zero_lt_one)
  have hpos_ev : ∀ᶠ q in 𝓝[<] (1 : ℝ), (0 : ℝ) < q :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases lt_trichotomy |z| lam with hlt | heq | hgt
  · rw [softThreshold_of_abs_le hlt.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, houter.eventually (Ioi_mem_nhds hlt), hpos_ev]
      with q hq1 hq_lt hq0
    exact (bridgeThreshold_of_abs_le hq0 hq1 hq_lt.le).symm
  · rw [softThreshold_of_abs_le heq.le]
    refine metric_tendsto_nhdsWithin_of_eventually fun ε hε ↦ ?_
    have hstat_ev := (tendsto_stationary_fixed_nhdsWithin_one (lam := lam) (half_pos hε)).eventually
      (Ioi_mem_nhds (by linarith : lam < ε / 2 + lam))
    filter_upwards [self_mem_nhdsWithin, hpos_ev,
      hinner.eventually (Iio_mem_nhds (half_pos hε)), hstat_ev] with q hq1 hq0 hin_lt hstat
    rcases le_or_gt |z| (bridgeOuterThresh q lam) with hle | hgt_q
    · rw [bridgeThreshold_of_abs_le hq0 hq1 hle, dist_self]; exact hε
    · rw [bridgeThreshold_of_abs_gt hq0 hq1 hgt_q, Real.dist_eq, sub_zero, abs_mul]
      set θ := bridgePosRoot q lam |z|
      obtain ⟨hlo, _, hroot⟩ := bridgePosRoot_spec hq0 hq1 hlam hgt_q
      have hθ_lt : θ < ε / 2 :=
        ((strictMonoOn_bridgeStationary hq0 hq1 hlam).lt_iff_lt hlo.le hin_lt.le).mp
          (by linarith)
      have hθ_pos : 0 < θ := (bridgeInnerThresh_pos hq1 hlam).trans hlo
      have hsign_le : |Real.sign z| ≤ 1 := by
        rcases lt_trichotomy z 0 with hzn | rfl | hzp
        · rw [Real.sign_of_neg hzn, abs_neg, abs_one]
        · rw [Real.sign_zero, abs_zero]; norm_num
        · rw [Real.sign_of_pos hzp, abs_one]
      calc |Real.sign z| * |θ|
          ≤ 1 * θ := mul_le_mul hsign_le (le_of_eq (abs_of_pos hθ_pos)) (abs_nonneg θ) zero_le_one
        _ = θ := one_mul θ
        _ < ε := by linarith
  · have hzne : z ≠ 0 := abs_pos.mp (hlam.trans hgt)
    have habs_soft : |z| - lam = Real.sign z * softThreshold lam z := by
      rcases lt_or_gt_of_ne hzne with hzn | hzp
      · have habs : |z| = -z := abs_of_neg hzn
        rw [habs, Real.sign_of_neg hzn, softThreshold_of_le_neg hlam.le (by linarith)]; ring
      · have habs : |z| = z := abs_of_pos hzp
        rw [habs, Real.sign_of_pos hzp, softThreshold_of_ge hlam.le (by linarith), one_mul]
    refine metric_tendsto_nhdsWithin_of_eventually fun ε hε ↦ ?_
    set δ := min (ε / 2) ((|z| - lam) / 2)
    have hδpos : 0 < δ := lt_min (half_pos hε) (by linarith)
    set θ_lo := |z| - lam - δ
    set θ_hi := |z| - lam + δ
    have hθ_lo_pos : 0 < θ_lo := by
      have : δ ≤ (|z| - lam) / 2 := min_le_right _ _; dsimp only [θ_lo]; linarith
    have hθ_hi_pos : 0 < θ_hi := by linarith
    have hlim_lo : Tendsto (fun q : ℝ ↦ θ_lo + lam * q * θ_lo ^ (q - 1))
        (𝓝[<] 1) (𝓝 (|z| - δ)) := by
      simpa only [show θ_lo + lam = |z| - δ by dsimp only [θ_lo]; ring] using
        tendsto_stationary_fixed_nhdsWithin_one (lam := lam) hθ_lo_pos
    have hlim_hi : Tendsto (fun q : ℝ ↦ θ_hi + lam * q * θ_hi ^ (q - 1))
        (𝓝[<] 1) (𝓝 (|z| + δ)) := by
      simpa only [show θ_hi + lam = |z| + δ by dsimp only [θ_hi]; ring] using
        tendsto_stationary_fixed_nhdsWithin_one (lam := lam) hθ_hi_pos
    filter_upwards [self_mem_nhdsWithin, hpos_ev, houter.eventually (Iio_mem_nhds hgt),
      hinner.eventually (Iio_mem_nhds hθ_lo_pos),
      hlim_lo.eventually (Iio_mem_nhds (by linarith : |z| - δ < |z|)),
      hlim_hi.eventually (Ioi_mem_nhds (by linarith : |z| < |z| + δ))]
      with q hq1 hq0 hq_out hq_in hq_lo hq_hi
    rw [bridgeThreshold_of_abs_gt hq0 hq1 hq_out]
    set θ := bridgePosRoot q lam |z|
    obtain ⟨hlo, _, hroot⟩ := bridgePosRoot_spec hq0 hq1 hlam hq_out
    have hmono := strictMonoOn_bridgeStationary hq0 hq1 hlam
    have hθ_gt_lo : θ_lo < θ := (hmono.lt_iff_lt hq_in.le hlo.le).mp (by linarith)
    have hθ_lt_hi : θ < θ_hi :=
      (hmono.lt_iff_lt hlo.le (hq_in.le.trans (by linarith))).mp (by linarith)
    have hsoft_eq : softThreshold lam z = Real.sign z * (|z| - lam) := by
      rw [habs_soft, ← mul_assoc]
      rcases lt_or_gt_of_ne hzne with h | h
      · rw [Real.sign_of_neg h]; ring
      · rw [Real.sign_of_pos h]; ring
    rw [hsoft_eq, Real.dist_eq, ← mul_sub, abs_sign_mul hzne, abs_lt]
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith

private lemma tendsto_bridgeOuterThresh_nhdsWithin_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun q ↦ bridgeOuterThresh q lam) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * lam))) := by
  have hexp : Tendsto (fun q : ℝ ↦ 1 / (2 - q)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_nhdsWithin_of_continuousAt (by fun_prop (disch := norm_num)) (by norm_num)
  have h1 : Tendsto (fun q : ℝ ↦ lam ^ (1 / (2 - q))) (𝓝[>] 0) (𝓝 (Real.sqrt lam)) := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_const_nhds.rpow hexp (Or.inl hlam.ne')
  have h2 : Tendsto (fun q : ℝ ↦ bridgeThresholdConst q) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    have hbase : Tendsto (fun q : ℝ ↦ 2 * (1 - q)) (𝓝[>] 0) (𝓝 2) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by norm_num)
    have hpow : Tendsto (fun q : ℝ ↦ (2 * (1 - q)) ^ (1 / (2 - q))) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
      simpa only [Real.sqrt_eq_rpow] using hbase.rpow hexp (Or.inl (by norm_num))
    have hfac : Tendsto (fun q : ℝ ↦ 1 + q / (2 * (1 - q))) (𝓝[>] 0) (𝓝 1) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop (disch := norm_num)) (by norm_num)
    simpa only [bridgeThresholdConst_def, mul_one] using hpow.mul hfac
  simpa only [bridgeOuterThresh_def, ← Real.sqrt_mul hlam.le, mul_comm lam 2] using h1.mul h2

/-- Endpoint limit $q \to 0^+$: for $\lambda > 0$ and $|z| \ne \sqrt{2\lambda}$, scalar bridge
thresholding converges pointwise to hard thresholding as $q \to 0^+$. -/
theorem tendsto_bridgeThreshold_nhdsWithin_zero {lam z : ℝ} (hlam : 0 < lam)
    (hz : |z| ≠ Real.sqrt (2 * lam)) :
    Tendsto (fun q ↦ bridgeThreshold q lam z) (𝓝[>] 0) (𝓝 (bridgeHardThreshold lam z)) := by
  have houter := tendsto_bridgeOuterThresh_nhdsWithin_zero hlam
  have hlt1_ev : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hhard : bridgeHardThreshold lam z = 0 := by
      rw [bridgeHardThreshold_def]; split_ifs <;> first | rfl | linarith
    rw [hhard]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hlt1_ev, houter.eventually (Ioi_mem_nhds hlt)]
      with q hq0 hq1 hq_lt
    exact (bridgeThreshold_of_abs_le hq0 hq1 hq_lt.le).symm
  · have hhard : bridgeHardThreshold lam z = z := by
      rw [bridgeHardThreshold_def]; split_ifs <;> first | rfl | linarith
    rw [hhard]
    have hsqrt_pos : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (by positivity)
    have hinner : Tendsto (fun q ↦ bridgeInnerThresh q lam) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * lam))) := by
      have hbase : Tendsto (fun q : ℝ ↦ 2 * lam * (1 - q)) (𝓝[>] 0) (𝓝 (2 * lam)) :=
        tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by ring)
      have hexp : Tendsto (fun q : ℝ ↦ 1 / (2 - q)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
        tendsto_nhdsWithin_of_continuousAt (by fun_prop (disch := norm_num)) (by norm_num)
      simpa only [bridgeInnerThresh_def, Real.sqrt_eq_rpow] using
        hbase.rpow hexp (Or.inl (by positivity))
    set c := Real.sqrt (2 * lam) / 2
    have hcpos : 0 < c := half_pos hsqrt_pos
    have hmax_pos : 0 < max 1 c⁻¹ := lt_max_of_lt_left zero_lt_one
    have hroot_lim : Tendsto (fun q ↦ bridgePosRoot q lam |z|) (𝓝[>] 0) (𝓝 |z|) := by
      have h_le : ∀ᶠ q in 𝓝[>] (0 : ℝ),
          |z| - lam * max 1 c⁻¹ * q ≤ bridgePosRoot q lam |z| ∧
            bridgePosRoot q lam |z| ≤ |z| := by
        filter_upwards [self_mem_nhdsWithin, hlt1_ev, houter.eventually (Iio_mem_nhds hgt),
          hinner.eventually (Ioi_mem_nhds (half_lt_self hsqrt_pos))]
          with q hq0 hq1 hq_out hq_in
        have hq0' : 0 < q := hq0
        obtain ⟨hlo, hhi, hroot⟩ := bridgePosRoot_spec hq0' hq1 hlam hq_out
        set θ := bridgePosRoot q lam |z|
        have hpow_le : θ ^ (q - 1) ≤ max 1 c⁻¹ := by
          have h1 : θ ^ (q - 1) ≤ c ^ (q - 1) :=
            rpow_le_rpow_of_nonpos hcpos (hq_in.le.trans hlo.le) (by linarith)
          refine h1.trans ?_
          rcases le_or_gt 1 c with hc1 | hc1
          · exact (rpow_le_rpow_of_exponent_le hc1 (by linarith)).trans_eq
              (rpow_zero c) |>.trans (le_max_left 1 c⁻¹)
          · have h2 : c ^ (q - 1) ≤ c ^ (-1 : ℝ) :=
              rpow_le_rpow_of_exponent_ge hcpos hc1.le (by linarith)
            rw [rpow_neg_one] at h2
            exact h2.trans (le_max_right 1 c⁻¹)
        have hmul_le : lam * q * θ ^ (q - 1) ≤ lam * max 1 c⁻¹ * q := by
          calc lam * q * θ ^ (q - 1) ≤ lam * q * max 1 c⁻¹ :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = lam * max 1 c⁻¹ * q := by ring
        exact ⟨by linarith, hhi.le⟩
      have hlow_lim : Tendsto (fun q : ℝ ↦ |z| - lam * max 1 c⁻¹ * q) (𝓝[>] 0) (𝓝 |z|) :=
        tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by ring)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
        (h_le.mono fun _ h ↦ h.1) (h_le.mono fun _ h ↦ h.2)
    have h_ev : ∀ᶠ q in 𝓝[>] (0 : ℝ),
        bridgeThreshold q lam z = Real.sign z * bridgePosRoot q lam |z| := by
      filter_upwards [self_mem_nhdsWithin, hlt1_ev, houter.eventually (Iio_mem_nhds hgt)]
        with q hq0 hq1 hq_out
      exact bridgeThreshold_of_abs_gt hq0 hq1 hq_out
    rw [tendsto_congr' h_ev]
    simpa only [sign_mul_abs_self] using (tendsto_const_nhds (x := Real.sign z)).mul hroot_lim

/-- Vanishing-shrinkage asymptotic: for $0 < q < 1$ and $\lambda > 0$,
$S_{q, \lambda}(z) - z \to 0$ as $z \to +\infty$. -/
theorem tendsto_bridgeThreshold_sub_self_atTop {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) :
    Tendsto (fun z ↦ bridgeThreshold q lam z - z) atTop (𝓝 0) := by
  have hinner := bridgeInnerThresh_pos hq1 hlam
  set C := lam * q * (bridgeInnerThresh q lam) ^ (q - 1)
  have hθ_atTop : Tendsto (fun z : ℝ ↦ bridgePosRoot q lam z) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-C) tendsto_id)
    filter_upwards [eventually_gt_atTop (bridgeOuterThresh q lam)] with z hz
    obtain ⟨hlo, _, hroot⟩ := bridgePosRoot_spec hq0 hq1 hlam hz
    have hpow : (bridgePosRoot q lam z) ^ (q - 1) ≤ (bridgeInnerThresh q lam) ^ (q - 1) :=
      rpow_le_rpow_of_nonpos hinner hlo.le (by linarith)
    have hmul : lam * q * (bridgePosRoot q lam z) ^ (q - 1) ≤ C :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    dsimp only [id_eq]; linarith
  have hpow_lim : Tendsto (fun z : ℝ ↦ (bridgePosRoot q lam z) ^ (q - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (q - 1)) atTop (𝓝 0) := by
      simpa [show -(1 - q) = q - 1 by ring] using
        tendsto_rpow_neg_atTop (by linarith : 0 < 1 - q)
    exact h1.comp hθ_atTop
  have h_ev : ∀ᶠ z in atTop,
      bridgeThreshold q lam z - z = -(lam * q) * (bridgePosRoot q lam z) ^ (q - 1) := by
    filter_upwards [eventually_gt_atTop (max 0 (bridgeOuterThresh q lam))] with z hz
    have hz0 : 0 < z := (le_max_left _ _).trans_lt hz
    have hz_out : bridgeOuterThresh q lam < z := (le_max_right _ _).trans_lt hz
    have habs_z : |z| = z := abs_of_pos hz0
    rw [bridgeThreshold_of_abs_gt hq0 hq1 (by rwa [habs_z]), Real.sign_of_pos hz0, one_mul, habs_z]
    obtain ⟨_, _, hroot⟩ := bridgePosRoot_spec hq0 hq1 hlam hz_out
    linarith
  rw [tendsto_congr' h_ev]
  simpa only [mul_zero] using tendsto_const_nhds.mul hpow_lim

end Real

/-! ### 5. Vector weighted bridge thresholding and Moreau–Yosida resolvent -/

namespace EuclideanSpace

section Pointwise

variable {J : Type*}

/-- Coordinatewise weighted $\ell^q$ bridge-thresholding operator on `EuclideanSpace ℝ J`,
defined by $(S_{q, \lambda, w}(z))_j = S_{q, \lambda w_j}(z_j)$. -/
def bridgeThreshold (q lam : ℝ) (w z : EuclideanSpace ℝ J) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun j ↦ Real.bridgeThreshold q (lam * w j) (z j))

/-- Definitional equality for `EuclideanSpace.bridgeThreshold`. -/
lemma bridgeThreshold_def (q lam : ℝ) (w z : EuclideanSpace ℝ J) :
    bridgeThreshold q lam w z =
      WithLp.toLp 2 (fun j ↦ Real.bridgeThreshold q (lam * w j) (z j)) := rfl

/-- Coordinate evaluation of `EuclideanSpace.bridgeThreshold`. -/
@[simp, grind =]
lemma bridgeThreshold_apply (q lam : ℝ) (w z : EuclideanSpace ℝ J) (j : J) :
    (bridgeThreshold q lam w z) j = Real.bridgeThreshold q (lam * w j) (z j) := rfl

/-- At $q = 1$, `EuclideanSpace.bridgeThreshold` reduces to coordinatewise weighted soft
thresholding. -/
lemma bridgeThreshold_one (lam : ℝ) (w z : EuclideanSpace ℝ J) (j : J) :
    (bridgeThreshold 1 lam w z) j = Real.softThreshold (lam * w j) (z j) := by
  simp only [bridgeThreshold_apply, Real.bridgeThreshold_one]

/-- At $q = 0$, `EuclideanSpace.bridgeThreshold` reduces to coordinatewise weighted hard
thresholding. -/
lemma bridgeThreshold_zero (lam : ℝ) (w z : EuclideanSpace ℝ J) (j : J) :
    (bridgeThreshold 0 lam w z) j = Real.bridgeHardThreshold (lam * w j) (z j) := by
  simp only [bridgeThreshold_apply, Real.bridgeThreshold_zero]

/-- Coordinatewise weighted bridge thresholding is odd in $z$. -/
@[simp, grind =]
lemma bridgeThreshold_neg (q lam : ℝ) (w z : EuclideanSpace ℝ J) :
    bridgeThreshold q lam w (-z) = -bridgeThreshold q lam w z := by
  ext j
  simp only [bridgeThreshold_apply, WithLp.ofLp_neg, Pi.neg_apply, Real.bridgeThreshold_neg]

end Pointwise

section FiniteDimensional

variable {J : Type*} [Fintype J]

/-- Moreau–Yosida resolvent characterization of coordinatewise weighted bridge thresholding:
for $0 < q \le 1$, $\lambda > 0$, step size $s > 0$, and strictly positive weights $w_j > 0$,
`EuclideanSpace.bridgeThreshold q (lam * s) w (z - s • g)` lies in the Moreau–Yosida resolvent
of $u \mapsto \lambda \sum_{j \in J} w_j |u_j|^q$ with time step $s$ at $z - s g$. -/
theorem mem_moreauYosidaResolvent_bridgeThreshold {q lam s : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlam : 0 < lam) (hs : 0 < s) {w : EuclideanSpace ℝ J} (hw : ∀ j, 0 < w j)
    (z g : EuclideanSpace ℝ J) :
    EuclideanSpace.bridgeThreshold q (lam * s) w (z - s • g) ∈
      TauCeti.moreauYosidaResolvent
        (fun u : EuclideanSpace ℝ J ↦ ((lam * ∑ j : J, w j * |u j| ^ q : ℝ) : EReal))
        (Real.toNNReal s) (z - s • g) := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  set x := z - s • g
  set y := EuclideanSpace.bridgeThreshold q (lam * s) w x
  have hτ : 0 < Real.toNNReal s := Real.toNNReal_pos.mpr hs
  have hτ_coe : ((Real.toNNReal s : NNReal) : ℝ) = s := Real.coe_toNNReal s hs.le
  intro u
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, hτ_coe, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  have hsum :
      ∑ j : J, Real.bridgeProxObj q (lam * s * w j) (x j) (y j) ≤
        ∑ j : J, Real.bridgeProxObj q (lam * s * w j) (x j) (u j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpos_j : 0 < lam * s * w j := mul_pos (mul_pos hlam hs) (hw j)
    simpa only [y, bridgeThreshold_apply, mul_assoc] using
      Real.bridgeProxObj_bridgeThreshold_le hq0 hq1 hpos_j (x j) (u j)
  have hrewrite : ∀ v : EuclideanSpace ℝ J,
      lam * (∑ j : J, w j * |v j| ^ q) + (∑ j : J, (x j - v j) ^ 2) / (2 * s) =
        s⁻¹ * ∑ j : J, Real.bridgeProxObj q (lam * s * w j) (x j) (v j) := by
    intro v
    have hsne : s ≠ 0 := hs.ne'
    simp only [Real.bridgeProxObj_def]
    have h1 : lam * ∑ j : J, w j * |v j| ^ q = ∑ j : J, s⁻¹ * (lam * s * w j * |v j| ^ q) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
    have h2 : (∑ j : J, (x j - v j) ^ 2) / (2 * s) = ∑ j : J, s⁻¹ * ((x j - v j) ^ 2 / 2) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
    rw [h1, h2, add_comm, ← Finset.sum_add_distrib]
    simp_rw [← mul_add, ← Finset.mul_sum]
  rw [hrewrite y, hrewrite u]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs.le)

end FiniteDimensional

end EuclideanSpace

end

end
