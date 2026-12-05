module

public import PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exponentially-Weighted Energy and Spectral Gap near Critical Speed

This module develops the exponentially-weighted $1$-dimensional integral calculus and the
near-critical Sturm--Liouville spectral gap on the weighted orthogonal complement of the critical
vertical mode $\psi_s(p) = I(s)^{-1} \int_0^p H_p(\tau; s)^3\,d\tau$, providing the analytic
foundations for `WaterWave.grovesWahlen_critical_centerManifold`.

## Main declarations

- `WaterWave.expWeight`: exponentially decaying spatial weight $e^{-2\nu |q|}$ on $\mathbb{R}$,
  together with normalization, integration by parts, Hardy inequality
  (`WaterWave.weighted_hardy_real`), averaging-deviation bound
  (`WaterWave.abs_expWeight_avg_sub_le`), continuous local product bound
  (`WaterWave.weighted_local_product_bound`), parametric differentiation, and Gronwall positivity
  (`WaterWave.exp_neg_mul_le_of_abs_deriv_le`).
- `WaterWave.criticalMode`, `WaterWave.criticalModeNorm`, `WaterWave.criticalCubicCoeff`,
  `WaterWave.criticalExcess`: critical vertical mode $\psi_s$, weighted $L^2$ norm $m_0(s)$,
  cubic coefficient $\beta(s)$, and supercritical excess $\mu(s) = I(s)^{-1} - 1$.
- `WaterWave.critical_spectral_gap`, `WaterWave.exists_nearCritical_uniform_bounds`: elementary
  Cauchy--Schwarz spectral gap on $\psi_s^\perp$ and uniform near-critical laminar bounds.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-! ### Exponential spatial weight and 1D weighted integral calculus -/

section ExpWeightCalculus

/-- Exponentially decaying spatial weight $q \mapsto e^{-2\nu |q|}$ on $\mathbb{R}$. -/
def expWeight (ν q : ℝ) : ℝ := Real.exp (-2 * ν * |q|)

/-- Definitional function formula for `expWeight`. -/
lemma expWeight_def (ν : ℝ) : expWeight ν = fun q ↦ Real.exp (-2 * ν * |q|) := rfl

/-- Pointwise evaluation of `expWeight`. -/
@[simp, grind =] lemma expWeight_apply (ν q : ℝ) : expWeight ν q = Real.exp (-2 * ν * |q|) := rfl

/-- Strict positivity of `expWeight`. -/
theorem expWeight_pos (ν q : ℝ) : 0 < expWeight ν q := Real.exp_pos _

/-- Nonnegativity of `expWeight`. -/
theorem expWeight_nonneg (ν q : ℝ) : 0 ≤ expWeight ν q := (expWeight_pos ν q).le

/-- Even symmetry `expWeight ν (-q) = expWeight ν q`. -/
lemma expWeight_neg (ν q : ℝ) : expWeight ν (-q) = expWeight ν q := by
  simp only [expWeight_apply, abs_neg]

/-- Evaluation at the origin `expWeight ν 0 = 1`. -/
lemma expWeight_zero (ν : ℝ) : expWeight ν 0 = 1 := by
  simp only [expWeight_apply, abs_zero, mul_zero, Real.exp_zero]

/-- Continuity of `expWeight ν`. -/
theorem continuous_expWeight (ν : ℝ) : Continuous (expWeight ν) := by
  rw [expWeight_def]; fun_prop

/-- Triangle-inequality comparison $e^{-2\nu |x|} \le e^{2\nu |y|} e^{-2\nu |x + y|}$ for
$\nu \ge 0$. -/
theorem expWeight_le_exp_mul_expWeight {ν : ℝ} (hν : 0 ≤ ν) (x y : ℝ) :
    expWeight ν x ≤ Real.exp (2 * ν * |y|) * expWeight ν (x + y) := by
  rw [expWeight_apply, expWeight_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have htri : |x + y| ≤ |x| + |y| := abs_add_le x y
  nlinarith

/-- One-sided integral $\int_0^\infty e^{-2\nu q}\,dq = (2\nu)^{-1}$ for $\nu > 0$. -/
private lemma integral_Ioi_exp_neg_two_mul {ν : ℝ} (hν : 0 < ν) :
    (∫ q in Ioi (0 : ℝ), Real.exp (-(2 * ν) * q)) = (2 * ν)⁻¹ := by
  have h2ν : (0 : ℝ) < 2 * ν := by positivity
  have hint : IntegrableOn (fun q : ℝ ↦ Real.exp (-(2 * ν) * q)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h2ν) 0
  have htend := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint tendsto_id
  have hval : ∀ R : ℝ, (∫ q in (0 : ℝ)..R, Real.exp (-(2 * ν) * q)) =
      (2 * ν)⁻¹ - (2 * ν)⁻¹ * Real.exp (-(2 * ν) * R) := fun R ↦ by
    have hd : ∀ x ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t ↦ -(2 * ν)⁻¹ * Real.exp (-(2 * ν) * t))
          (Real.exp (-(2 * ν) * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * ν) * t) (-(2 * ν)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(2 * ν))
      refine ((Real.hasDerivAt_exp _).comp x h1 |>.const_mul (-(2 * ν)⁻¹)).congr_deriv ?_
      field_simp [h2ν.ne']
    have hcont : Continuous (fun q : ℝ ↦ Real.exp (-(2 * ν) * q)) := by fun_prop
    rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 R)]
    simp only [mul_zero, Real.exp_zero, mul_one]; ring
  have htend_rhs : Tendsto (fun R : ℝ ↦ (2 * ν)⁻¹ - (2 * ν)⁻¹ * Real.exp (-(2 * ν) * R))
      atTop (𝓝 ((2 * ν)⁻¹)) := by
    have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-(2 * ν) * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h2ν))
    simpa using tendsto_const_nhds.sub (h0.const_mul (2 * ν)⁻¹)
  exact tendsto_nhds_unique htend (htend_rhs.congr fun R ↦ (hval R).symm)

/-- Integrability of `expWeight ν` on $\mathbb{R}$ for $\nu > 0$. -/
theorem integrable_expWeight {ν : ℝ} (hν : 0 < ν) : Integrable (expWeight ν) := by
  have h2ν : (0 : ℝ) < 2 * ν := by positivity
  have hpos : IntegrableOn (expWeight ν) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h2ν) 0).congr_fun (fun q hq ↦ ?_)
      measurableSet_Ioi
    simp only [expWeight_apply, abs_of_pos (mem_Ioi.mp hq)]; ring_nf
  have hneg : IntegrableOn (expWeight ν) (Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Iic h2ν 0).congr_fun (fun q hq ↦ ?_) measurableSet_Iic
    simp only [expWeight_apply, abs_of_nonpos (mem_Iic.mp hq)]; ring_nf
  have h_union : IntegrableOn (expWeight ν) (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at h_union

/-- Exact integral $\int_{\mathbb{R}} e^{-2\nu |q|}\,dq = \nu^{-1}$ for $\nu > 0$. -/
theorem integral_expWeight {ν : ℝ} (hν : 0 < ν) : (∫ q : ℝ, expWeight ν q) = ν⁻¹ := by
  have hint := integrable_expWeight hν
  rw [← integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn hint.integrableOn]
  have hpos : (∫ q in Ioi (0 : ℝ), expWeight ν q) = (2 * ν)⁻¹ := by
    have hcongr : EqOn (expWeight ν) (fun q ↦ Real.exp (-(2 * ν) * q)) (Ioi (0 : ℝ)) :=
      fun q hq ↦ by simp only [expWeight_apply, abs_of_pos (mem_Ioi.mp hq)]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_exp_neg_two_mul hν]
  have hneg : (∫ q in Iic (0 : ℝ), expWeight ν q) = (2 * ν)⁻¹ := by
    have hsub : (∫ q in Iic (0 : ℝ), expWeight ν q) = ∫ q in Ioi (0 : ℝ), expWeight ν q := by
      have h1 := integral_comp_neg_Iic (c := (0 : ℝ)) (expWeight ν)
      simp only [expWeight_neg, neg_zero] at h1
      exact h1
    rw [hsub, hpos]
  rw [hpos, hneg]; field_simp [hν.ne']; ring

/-- Exact shifted integral $\int_{\mathbb{R}} e^{-2\nu |q - q_0|}\,dq = \nu^{-1}$ for $\nu > 0$. -/
theorem integral_expWeight_shift {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) :
    (∫ q : ℝ, expWeight ν (q - q₀)) = ν⁻¹ := by
  rw [MeasureTheory.integral_sub_right_eq_self (expWeight ν) q₀, integral_expWeight hν]

/-- Integrability of $q \mapsto e^{-2\nu |q - q_0|} f(q)$ for any bounded continuous function
$f : \mathbb{R} \to \mathbb{R}$ and $\nu > 0$. -/
theorem integrable_expWeight_shift_mul {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) :
    Integrable (fun q ↦ expWeight ν (q - q₀) * f q) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hw : Integrable (fun q ↦ expWeight ν (q - q₀)) :=
    (integrable_expWeight hν).comp_sub_right q₀
  refine (hw.const_mul (max M 0)).mono' ?_ (Eventually.of_forall fun q ↦ ?_)
  · exact ((continuous_expWeight ν).comp (continuous_id.sub continuous_const) |>.mul
      hf_cont).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expWeight_pos ν (q - q₀))]
    calc expWeight ν (q - q₀) * |f q|
        ≤ expWeight ν (q - q₀) * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM q).trans (le_max_left M 0)) (expWeight_nonneg _ _)
      _ = max M 0 * expWeight ν (q - q₀) := mul_comm _ _

/-- Right-half-line integration by parts against $e^{-2\nu(q - q_0)}$. -/
theorem integral_Ioi_expWeight_mul_deriv {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) {F F' : ℝ → ℝ}
    (hF_cont : Continuous F) (hF'_cont : Continuous F')
    (hF_bdd : ∃ M : ℝ, ∀ q : ℝ, |F q| ≤ M) (hF'_bdd : ∃ M : ℝ, ∀ q : ℝ, |F' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt F (F' q) q) :
    (∫ q in Ioi q₀, expWeight ν (q - q₀) * F' q) =
      2 * ν * (∫ q in Ioi q₀, expWeight ν (q - q₀) * F q) - F q₀ := by
  have hintF := (integrable_expWeight_shift_mul hν q₀ hF_cont hF_bdd).integrableOn (s := Ioi q₀)
  have hintF' := (integrable_expWeight_shift_mul hν q₀ hF'_cont hF'_bdd).integrableOn (s := Ioi q₀)
  have htend1 := intervalIntegral_tendsto_integral_Ioi (a := q₀) hintF' tendsto_id
  have htend2 := ((intervalIntegral_tendsto_integral_Ioi (a := q₀) hintF tendsto_id).const_mul
    (2 * ν)).sub_const (F q₀)
  obtain ⟨M, hM⟩ := hF_bdd
  have htend_bdry : Tendsto (fun R : ℝ ↦ Real.exp (-2 * ν * (R - q₀)) * F R) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ max M 0 * Real.exp (-2 * ν * (R - q₀))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun R : ℝ ↦ -2 * ν * (R - q₀)) atTop atBot := by
        simpa [sub_eq_add_neg] using
          (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
            (show -2 * ν < 0 by linarith)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (max M 0)
    refine squeeze_zero_norm' (Eventually.of_forall fun R ↦ ?_) h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM R).trans (le_max_left M 0)) (Real.exp_pos _).le
  have h_ibp : ∀ R ≥ q₀, (∫ q in q₀..R, expWeight ν (q - q₀) * F' q) =
      Real.exp (-2 * ν * (R - q₀)) * F R +
        (2 * ν * (∫ q in q₀..R, expWeight ν (q - q₀) * F q) - F q₀) := fun R hR ↦ by
    have hG : ∀ q ∈ uIcc q₀ R,
        HasDerivAt (fun t ↦ Real.exp (-2 * ν * (t - q₀)) * F t)
          (Real.exp (-2 * ν * (q - q₀)) * F' q - 2 * ν * (Real.exp (-2 * ν * (q - q₀)) * F q))
          q := fun q _ ↦ by
      have hexp : HasDerivAt (fun t ↦ Real.exp (-2 * ν * (t - q₀)))
          (-2 * ν * Real.exp (-2 * ν * (q - q₀))) q := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -2 * ν * (t - q₀)) (-2 * ν) q := by
          simpa using ((hasDerivAt_id q).sub_const q₀).const_mul (-2 * ν)
        exact ((Real.hasDerivAt_exp _).comp q hlin).congr_deriv (by ring)
      exact (hexp.mul (hd q)).congr_deriv (by ring)
    have hc1 : Continuous (fun q ↦ Real.exp (-2 * ν * (q - q₀)) * F' q) := by fun_prop
    have hc2 : Continuous (fun q ↦ Real.exp (-2 * ν * (q - q₀)) * F q) := by fun_prop
    have hftc := integral_eq_sub_of_hasDerivAt hG
      ((hc1.sub (continuous_const.mul hc2)).intervalIntegrable q₀ R)
    rw [integral_sub (hc1.intervalIntegrable q₀ R) ((hc2.intervalIntegrable q₀ R).const_mul _),
      intervalIntegral.integral_const_mul, sub_self, mul_zero, Real.exp_zero, one_mul] at hftc
    have hcongr1 : EqOn (fun q ↦ expWeight ν (q - q₀) * F' q)
        (fun q ↦ Real.exp (-2 * ν * (q - q₀)) * F' q) (uIcc q₀ R) := fun q hq ↦ by
      rw [uIcc_of_le hR] at hq
      simp only [expWeight_apply, abs_of_nonneg (sub_nonneg.mpr hq.1)]
    have hcongr2 : EqOn (fun q ↦ expWeight ν (q - q₀) * F q)
        (fun q ↦ Real.exp (-2 * ν * (q - q₀)) * F q) (uIcc q₀ R) := fun q hq ↦ by
      rw [uIcc_of_le hR] at hq
      simp only [expWeight_apply, abs_of_nonneg (sub_nonneg.mpr hq.1)]
    rw [integral_congr hcongr1, integral_congr hcongr2]; linarith
  have htend_sum := htend_bdry.add htend2
  rw [zero_add] at htend_sum
  refine tendsto_nhds_unique htend1 (htend_sum.congr' ?_)
  filter_upwards [eventually_ge_atTop q₀] with R hR
  exact (h_ibp R hR).symm

/-- Left-half-line integration by parts against $e^{-2\nu(q_0 - q)}$. -/
theorem integral_Iic_expWeight_mul_deriv {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) {F F' : ℝ → ℝ}
    (hF_cont : Continuous F) (hF'_cont : Continuous F')
    (hF_bdd : ∃ M : ℝ, ∀ q : ℝ, |F q| ≤ M) (hF'_bdd : ∃ M : ℝ, ∀ q : ℝ, |F' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt F (F' q) q) :
    (∫ q in Iic q₀, expWeight ν (q - q₀) * F' q) =
      F q₀ - 2 * ν * (∫ q in Iic q₀, expWeight ν (q - q₀) * F q) := by
  let G : ℝ → ℝ := fun t ↦ F (2 * q₀ - t)
  let G' : ℝ → ℝ := fun t ↦ -F' (2 * q₀ - t)
  have hG_cont : Continuous G := hF_cont.comp (continuous_const.sub continuous_id)
  have hG'_cont : Continuous G' := (hF'_cont.comp (continuous_const.sub continuous_id)).neg
  have hG_bdd : ∃ M : ℝ, ∀ t : ℝ, |G t| ≤ M := hF_bdd.imp fun M hM t ↦ hM _
  have hG'_bdd : ∃ M : ℝ, ∀ t : ℝ, |G' t| ≤ M := hF'_bdd.imp fun M hM t ↦ by
    simpa only [G', abs_neg] using hM _
  have hdG : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * q₀ - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (2 * q₀)
    exact ((hd (2 * q₀ - t)).comp t hlin).congr_deriv (by ring)
  have hright := integral_Ioi_expWeight_mul_deriv hν q₀ hG_cont hG'_cont hG_bdd hG'_bdd hdG
  have hflip : ∀ {H : ℝ → ℝ},
      (∫ q in Iic q₀, expWeight ν (q - q₀) * H q) =
        ∫ t in Ioi q₀, expWeight ν (t - q₀) * H (2 * q₀ - t) := fun {H} ↦ by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ (2 * q₀)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : q₀ < t
    · have h1 : 2 * q₀ - t ∈ Iio q₀ := by simp only [mem_Iio]; linarith
      have h2 : t ∈ Ioi q₀ := ht
      dsimp only; rw [indicator_of_mem h1, indicator_of_mem h2]
      have hsub : 2 * q₀ - t - q₀ = -(t - q₀) := by ring
      rw [hsub, expWeight_neg]
    · have h1 : 2 * q₀ - t ∉ Iio q₀ := by simp only [mem_Iio, not_lt]; linarith
      have h2 : t ∉ Ioi q₀ := ht
      dsimp only; rw [indicator_of_notMem h1, indicator_of_notMem h2]
  have hG0 : G q₀ = F q₀ := by simp only [G]; congr 1; ring
  have h1 : (∫ t in Ioi q₀, expWeight ν (t - q₀) * G' t) =
      -(∫ q in Iic q₀, expWeight ν (q - q₀) * F' q) := by
    rw [hflip (H := F'), ← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [G']; ring
  have h2 : (∫ t in Ioi q₀, expWeight ν (t - q₀) * G t) =
      ∫ q in Iic q₀, expWeight ν (q - q₀) * F q := (hflip (H := F)).symm
  rw [h1, h2, hG0] at hright; linarith

/-- Whole-line integration by parts against $e^{-2\nu |q - q_0|}$: the boundary terms at $q_0$
cancel identically, yielding $|\int e^{-2\nu |q - q_0|} F'(q)\,dq| \le 2\nu \int e^{-2\nu |q - q_0|}
|F(q)|\,dq$. -/
theorem abs_integral_expWeight_mul_deriv_le {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) {F F' : ℝ → ℝ}
    (hF_cont : Continuous F) (hF'_cont : Continuous F')
    (hF_bdd : ∃ M : ℝ, ∀ q : ℝ, |F q| ≤ M) (hF'_bdd : ∃ M : ℝ, ∀ q : ℝ, |F' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt F (F' q) q) :
    |∫ q : ℝ, expWeight ν (q - q₀) * F' q| ≤
      2 * ν * ∫ q : ℝ, expWeight ν (q - q₀) * |F q| := by
  have hI' := integrable_expWeight_shift_mul hν q₀ hF'_cont hF'_bdd
  have hI := integrable_expWeight_shift_mul hν q₀ hF_cont hF_bdd
  have hIabs := integrable_expWeight_shift_mul hν q₀ hF_cont.abs
    (hF_bdd.imp fun M hM q ↦ by simpa only [abs_abs] using hM q)
  rw [← integral_Iic_add_Ioi (b := q₀) hI'.integrableOn hI'.integrableOn,
    integral_Iic_expWeight_mul_deriv hν q₀ hF_cont hF'_cont hF_bdd hF'_bdd hd,
    integral_Ioi_expWeight_mul_deriv hν q₀ hF_cont hF'_cont hF_bdd hF'_bdd hd]
  have hcancel : (F q₀ - 2 * ν * ∫ q in Iic q₀, expWeight ν (q - q₀) * F q) +
      ((2 * ν * ∫ q in Ioi q₀, expWeight ν (q - q₀) * F q) - F q₀) =
      2 * ν * ((∫ q in Ioi q₀, expWeight ν (q - q₀) * F q) -
        (∫ q in Iic q₀, expWeight ν (q - q₀) * F q)) := by ring
  rw [hcancel, abs_mul, abs_of_pos (show 0 < 2 * ν by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_Iic_add_Ioi (b := q₀) hIabs.integrableOn hIabs.integrableOn]
  have hle_pos : |∫ q in Ioi q₀, expWeight ν (q - q₀) * F q| ≤
      ∫ q in Ioi q₀, expWeight ν (q - q₀) * |F q| := by
    calc |∫ q in Ioi q₀, expWeight ν (q - q₀) * F q|
        ≤ ∫ q in Ioi q₀, |expWeight ν (q - q₀) * F q| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun q ↦ expWeight ν (q - q₀) * F q)
      _ = ∫ q in Ioi q₀, expWeight ν (q - q₀) * |F q| :=
          setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by
            rw [abs_mul, abs_of_pos (expWeight_pos _ _)]
  have hle_neg : |∫ q in Iic q₀, expWeight ν (q - q₀) * F q| ≤
      ∫ q in Iic q₀, expWeight ν (q - q₀) * |F q| := by
    calc |∫ q in Iic q₀, expWeight ν (q - q₀) * F q|
        ≤ ∫ q in Iic q₀, |expWeight ν (q - q₀) * F q| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun q ↦ expWeight ν (q - q₀) * F q)
      _ = ∫ q in Iic q₀, expWeight ν (q - q₀) * |F q| :=
          setIntegral_congr_fun measurableSet_Iic fun q _ ↦ by
            rw [abs_mul, abs_of_pos (expWeight_pos _ _)]
  linarith [abs_sub (∫ q in Ioi q₀, expWeight ν (q - q₀) * F q)
    (∫ q in Iic q₀, expWeight ν (q - q₀) * F q)]

/-- Exponential-kernel averaging deviation bound: for any bounded $C^1$ function $g$ with bounded
derivative $g'$, $|\nu \int_{\mathbb{R}} e^{-2\nu |t - q_0|} g(t)\,dt - g(q_0)| \le
\frac{1}{2} \int_{\mathbb{R}} e^{-2\nu |t - q_0|} |g'(t)|\,dt$. -/
theorem abs_expWeight_avg_sub_le {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) {g g' : ℝ → ℝ}
    (hg_cont : Continuous g) (hg'_cont : Continuous g')
    (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, |g q| ≤ M) (hg'_bdd : ∃ M : ℝ, ∀ q : ℝ, |g' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt g (g' q) q) :
    |ν * (∫ t : ℝ, expWeight ν (t - q₀) * g t) - g q₀| ≤
      (1 / 2 : ℝ) * ∫ t : ℝ, expWeight ν (t - q₀) * |g' t| := by
  let G : ℝ → ℝ := fun t ↦ g t - g q₀
  have hG_cont : Continuous G := hg_cont.sub continuous_const
  have hG_bdd : ∃ M : ℝ, ∀ q : ℝ, |G q| ≤ M := by
    obtain ⟨M, hM⟩ := hg_bdd
    exact ⟨M + |g q₀|, fun q ↦ (abs_sub (g q) (g q₀)).trans (by linarith [hM q])⟩
  have hdG : ∀ q : ℝ, HasDerivAt G (g' q) q := fun q ↦ (hd q).sub_const (g q₀)
  have hG0 : G q₀ = 0 := sub_self (g q₀)
  have hpos := integral_Ioi_expWeight_mul_deriv hν q₀ hG_cont hg'_cont hG_bdd hg'_bdd hdG
  have hneg := integral_Iic_expWeight_mul_deriv hν q₀ hG_cont hg'_cont hG_bdd hg'_bdd hdG
  rw [hG0, sub_zero] at hpos; rw [hG0, zero_sub] at hneg
  have hIG := integrable_expWeight_shift_mul hν q₀ hG_cont hG_bdd
  have hIg := integrable_expWeight_shift_mul hν q₀ hg_cont hg_bdd
  have hIc : Integrable (fun t : ℝ ↦ expWeight ν (t - q₀) * g q₀) :=
    ((integrable_expWeight hν).comp_sub_right q₀).mul_const (g q₀)
  have hIg'abs := integrable_expWeight_shift_mul hν q₀ hg'_cont.abs
    (hg'_bdd.imp fun M hM q ↦ by simpa only [abs_abs] using hM q)
  have hdiff : ν * (∫ t : ℝ, expWeight ν (t - q₀) * g t) - g q₀ =
      ν * ∫ t : ℝ, expWeight ν (t - q₀) * G t := by
    have hsplit : (∫ t : ℝ, expWeight ν (t - q₀) * G t) =
        (∫ t : ℝ, expWeight ν (t - q₀) * g t) - (∫ t : ℝ, expWeight ν (t - q₀) * g q₀) := by
      have heq : (fun t ↦ expWeight ν (t - q₀) * G t) =
          fun t ↦ expWeight ν (t - q₀) * g t - expWeight ν (t - q₀) * g q₀ := by
        ext t; simp only [G]; ring
      rw [heq, integral_sub hIg hIc]
    rw [hsplit, MeasureTheory.integral_mul_const, integral_expWeight_shift hν q₀]
    field_simp [hν.ne']
  rw [hdiff, ← integral_Iic_add_Ioi (b := q₀) hIG.integrableOn hIG.integrableOn]
  have hcomb : ν * ((∫ t in Iic q₀, expWeight ν (t - q₀) * G t) +
      (∫ t in Ioi q₀, expWeight ν (t - q₀) * G t)) =
      (1 / 2 : ℝ) * ((∫ t in Ioi q₀, expWeight ν (t - q₀) * g' t) -
        (∫ t in Iic q₀, expWeight ν (t - q₀) * g' t)) := by linarith
  rw [hcomb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← integral_Iic_add_Ioi (b := q₀) hIg'abs.integrableOn hIg'abs.integrableOn]
  have h1 : |∫ t in Ioi q₀, expWeight ν (t - q₀) * g' t| ≤
      ∫ t in Ioi q₀, expWeight ν (t - q₀) * |g' t| := by
    calc |∫ t in Ioi q₀, expWeight ν (t - q₀) * g' t|
        ≤ ∫ t in Ioi q₀, |expWeight ν (t - q₀) * g' t| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ expWeight ν (t - q₀) * g' t)
      _ = ∫ t in Ioi q₀, expWeight ν (t - q₀) * |g' t| :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [abs_mul, abs_of_pos (expWeight_pos _ _)]
  have h2 : |∫ t in Iic q₀, expWeight ν (t - q₀) * g' t| ≤
      ∫ t in Iic q₀, expWeight ν (t - q₀) * |g' t| := by
    calc |∫ t in Iic q₀, expWeight ν (t - q₀) * g' t|
        ≤ ∫ t in Iic q₀, |expWeight ν (t - q₀) * g' t| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ expWeight ν (t - q₀) * g' t)
      _ = ∫ t in Iic q₀, expWeight ν (t - q₀) * |g' t| :=
          setIntegral_congr_fun measurableSet_Iic fun t _ ↦ by
            rw [abs_mul, abs_of_pos (expWeight_pos _ _)]
  linarith [abs_sub (∫ t in Ioi q₀, expWeight ν (t - q₀) * g' t)
    (∫ t in Iic q₀, expWeight ν (t - q₀) * g' t)]

/-- Exponentially-weighted Hardy inequality on $\mathbb{R}$: if $f(0) = 0$ and $f, f'$ are
continuous and bounded on $\mathbb{R}$, then
$\int_{\mathbb{R}} e^{-2\nu |q|} f(q)^2\,dq \le \nu^{-2} \int_{\mathbb{R}} e^{-2\nu |q|}
f'(q)^2\,dq$. -/
theorem weighted_hardy_real {ν : ℝ} (hν : 0 < ν) {f f' : ℝ → ℝ}
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) (hf'_bdd : ∃ M : ℝ, ∀ q : ℝ, |f' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt f (f' q) q) (hf0 : f 0 = 0) :
    (∫ q : ℝ, expWeight ν q * f q ^ 2) ≤ ν⁻¹ ^ 2 * ∫ q : ℝ, expWeight ν q * f' q ^ 2 := by
  have hf2_cont : Continuous (fun q ↦ f q ^ 2) := hf_cont.pow 2
  have hf2'_cont : Continuous (fun q ↦ 2 * f q * f' q) :=
    (continuous_const.mul hf_cont).mul hf'_cont
  have hf2_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q ^ 2| ≤ M := by
    obtain ⟨M, hM⟩ := hf_bdd
    exact ⟨max M 0 ^ 2, fun q ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hM q).trans (le_max_left _ _)) 2⟩
  have hf2'_bdd : ∃ M : ℝ, ∀ q : ℝ, |2 * f q * f' q| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hf_bdd; obtain ⟨M₂, hM₂⟩ := hf'_bdd
    refine ⟨2 * max M₁ 0 * max M₂ 0, fun q ↦ ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hM₁ q).trans (le_max_left _ _)) zero_le_two)
      ((hM₂ q).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hd2 : ∀ q : ℝ, HasDerivAt (fun t ↦ f t ^ 2) (2 * f q * f' q) q :=
    fun q ↦ ((hd q).pow 2).congr_deriv (by ring)
  have havg := abs_expWeight_avg_sub_le hν 0 hf2_cont hf2'_cont hf2_bdd hf2'_bdd hd2
  simp only [sub_zero, hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at havg
  have hIf2 : Integrable (fun q ↦ expWeight ν q * f q ^ 2) := by
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hf2_cont hf2_bdd
  have hIf'2 : Integrable (fun q ↦ expWeight ν q * f' q ^ 2) := by
    obtain ⟨M', hM'⟩ := hf'_bdd
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0
      (show Continuous (fun q ↦ f' q ^ 2) from hf'_cont.pow 2)
      ⟨max M' 0 ^ 2, fun q ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hM' q).trans (le_max_left _ _)) 2⟩
  have hIprod : Integrable (fun q ↦ expWeight ν q * |2 * f q * f' q|) := by
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hf2'_cont.abs
      (hf2'_bdd.imp fun M hM q ↦ by simpa only [abs_abs] using hM q)
  have hnonneg : 0 ≤ ∫ q : ℝ, expWeight ν q * f q ^ 2 :=
    integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
  have h1 : ν * (∫ q : ℝ, expWeight ν q * f q ^ 2) ≤
      (1 / 2 : ℝ) * ∫ q : ℝ, expWeight ν q * |2 * f q * f' q| :=
    (le_abs_self _).trans havg
  have hyoung : (1 / 2 : ℝ) * (∫ q : ℝ, expWeight ν q * |2 * f q * f' q|) ≤
      (ν / 2) * (∫ q : ℝ, expWeight ν q * f q ^ 2) +
        (2 * ν)⁻¹ * (∫ q : ℝ, expWeight ν q * f' q ^ 2) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul,
      ← integral_add (hIf2.const_mul _) (hIf'2.const_mul _)]
    refine integral_mono (hIprod.const_mul _)
      ((hIf2.const_mul _).add (hIf'2.const_mul _)) fun q ↦ ?_
    have hw := expWeight_nonneg ν q
    have hsq : 0 ≤ (Real.sqrt ν * |f q| - (Real.sqrt ν)⁻¹ * |f' q|) ^ 2 := sq_nonneg _
    have hsq_exp : (Real.sqrt ν * |f q| - (Real.sqrt ν)⁻¹ * |f' q|) ^ 2 =
        ν * f q ^ 2 - 2 * |f q| * |f' q| + ν⁻¹ * f' q ^ 2 := by
      have hne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
      have hmul : Real.sqrt ν * (Real.sqrt ν)⁻¹ = 1 := mul_inv_cancel₀ hne
      calc (Real.sqrt ν * |f q| - (Real.sqrt ν)⁻¹ * |f' q|) ^ 2
          = (Real.sqrt ν) ^ 2 * |f q| ^ 2 -
              2 * (Real.sqrt ν * (Real.sqrt ν)⁻¹) * |f q| * |f' q| +
              ((Real.sqrt ν) ^ 2)⁻¹ * |f' q| ^ 2 := by ring
        _ = ν * f q ^ 2 - 2 * |f q| * |f' q| + ν⁻¹ * f' q ^ 2 := by
            rw [Real.sq_sqrt hν.le, hmul, sq_abs, sq_abs]; ring
    have habs : |2 * f q * f' q| = 2 * |f q| * |f' q| := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    rw [habs]
    have h2 : |f q| * |f' q| ≤ (ν / 2) * f q ^ 2 + (2 * ν)⁻¹ * f' q ^ 2 := by
      have h3 : 2 * |f q| * |f' q| ≤ ν * f q ^ 2 + ν⁻¹ * f' q ^ 2 := by linarith
      have h4 : (2 * ν)⁻¹ = ν⁻¹ / 2 := by field_simp [hν.ne']
      rw [h4]; linarith
    have h5 : (1 / 2 : ℝ) * (expWeight ν q * (2 * |f q| * |f' q|)) =
        expWeight ν q * (|f q| * |f' q|) := by ring
    have h6 : ν / 2 * (expWeight ν q * f q ^ 2) + (2 * ν)⁻¹ * (expWeight ν q * f' q ^ 2) =
        expWeight ν q * ((ν / 2) * f q ^ 2 + (2 * ν)⁻¹ * f' q ^ 2) := by ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_left h2 hw
  have hfinal : (ν / 2) * (∫ q : ℝ, expWeight ν q * f q ^ 2) ≤
      (2 * ν)⁻¹ * (∫ q : ℝ, expWeight ν q * f' q ^ 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfinal (show (0 : ℝ) ≤ 2 * ν⁻¹ by positivity)
  have hlhs : 2 * ν⁻¹ * (ν / 2 * ∫ q : ℝ, expWeight ν q * f q ^ 2) =
      ∫ q : ℝ, expWeight ν q * f q ^ 2 := by field_simp [hν.ne']
  have hrhs : 2 * ν⁻¹ * ((2 * ν)⁻¹ * ∫ q : ℝ, expWeight ν q * f' q ^ 2) =
      ν⁻¹ ^ 2 * ∫ q : ℝ, expWeight ν q * f' q ^ 2 := by field_simp [hν.ne']
  linarith

/-- Continuous unit-chunk product bound: if $V \ge 0$ satisfies the uniform localized bound
$\int_{\mathbb{R}} e^{-2\nu |q - q_0|} V(q)\,dq \le B$ for every $q_0 \in \mathbb{R}$, then for
every bounded $C^1$ function $g$ with bounded derivative $g'$,
$\int_{\mathbb{R}} e^{-2\nu |q|} V(q) g(q)^2\,dq \le e^{4\nu} B \int_{\mathbb{R}} e^{-2\nu |q|}
(2 g(q)^2 + g'(q)^2)\,dq$. -/
theorem weighted_local_product_bound {ν B : ℝ} (hν : 0 < ν) {V g g' : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ q : ℝ, 0 ≤ V q)
    (hV_bdd : ∃ M : ℝ, ∀ q : ℝ, |V q| ≤ M)
    (hV_loc : ∀ q₀ : ℝ, (∫ q : ℝ, expWeight ν (q - q₀) * V q) ≤ B)
    (hg_cont : Continuous g) (hg'_cont : Continuous g')
    (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, |g q| ≤ M) (hg'_bdd : ∃ M : ℝ, ∀ q : ℝ, |g' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt g (g' q) q) :
    (∫ q : ℝ, expWeight ν q * V q * g q ^ 2) ≤
      Real.exp (4 * ν) * B * ∫ q : ℝ, expWeight ν q * (2 * g q ^ 2 + g' q ^ 2) := by
  let H : ℝ → ℝ := fun τ ↦ 2 * g τ ^ 2 + g' τ ^ 2
  have hH_cont : Continuous H := (continuous_const.mul (hg_cont.pow 2)).add (hg'_cont.pow 2)
  have hH_nn : ∀ τ : ℝ, 0 ≤ H τ := fun τ ↦ by dsimp only [H]; positivity
  have hH_bdd : ∃ M : ℝ, ∀ τ : ℝ, |H τ| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hg_bdd; obtain ⟨M₂, hM₂⟩ := hg'_bdd
    refine ⟨2 * max M₁ 0 ^ 2 + max M₂ 0 ^ 2, fun τ ↦ ?_⟩
    rw [abs_of_nonneg (hH_nn τ)]
    have h1 : g τ ^ 2 ≤ max M₁ 0 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hM₁ τ).trans (le_max_left _ _)) 2
    have h2 : g' τ ^ 2 ≤ max M₂ 0 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hM₂ τ).trans (le_max_left _ _)) 2
    dsimp only [H]; linarith
  have hsob : ∀ q : ℝ, g q ^ 2 ≤ ∫ u in (0 : ℝ)..1, H (q + u) := fun q ↦ by
    have hpt : ∀ u ∈ Icc (0 : ℝ) 1, g q ^ 2 ≤ g (q + u) ^ 2 + ∫ s in (0 : ℝ)..1,
        (g (q + s) ^ 2 + g' (q + s) ^ 2) := fun u hu ↦ by
      have hd_shift : ∀ s ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun t ↦ g (q + t) ^ 2) (2 * g (q + s) * g' (q + s)) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ q + t) 1 s := by
          simpa using (hasDerivAt_id s).const_add q
        have hdg : HasDerivAt (fun t : ℝ ↦ g (q + t)) (g' (q + s)) s := by
          simpa only [Function.comp_def, mul_one] using (hd (q + s)).comp s hlin
        exact (hdg.pow 2).congr_deriv (by ring)
      have hc2 : Continuous (fun s ↦ 2 * g (q + s) * g' (q + s)) := by
        exact (continuous_const.mul (hg_cont.comp (continuous_const.add continuous_id))).mul
          (hg'_cont.comp (continuous_const.add continuous_id))
      have hftc := integral_eq_sub_of_hasDerivAt hd_shift (hc2.intervalIntegrable 0 u)
      rw [add_zero] at hftc
      have hc_sum : Continuous (fun s ↦ g (q + s) ^ 2 + g' (q + s) ^ 2) := by
        exact ((hg_cont.comp (continuous_const.add continuous_id)).pow 2).add
          ((hg'_cont.comp (continuous_const.add continuous_id)).pow 2)
      have hbound1 : -(∫ s in (0 : ℝ)..u, 2 * g (q + s) * g' (q + s)) ≤
          ∫ s in (0 : ℝ)..u, (g (q + s) ^ 2 + g' (q + s) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact integral_mono_on hu.1 (hc2.neg.intervalIntegrable 0 u) (hc_sum.intervalIntegrable 0 u)
          fun s _ ↦ by nlinarith [sq_nonneg (g (q + s) + g' (q + s))]
      have hbound2 : (∫ s in (0 : ℝ)..u, (g (q + s) ^ 2 + g' (q + s) ^ 2)) ≤
          ∫ s in (0 : ℝ)..1, (g (q + s) ^ 2 + g' (q + s) ^ 2) :=
        integral_mono_interval le_rfl hu.1 hu.2
          (Eventually.of_forall fun s ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          (hc_sum.intervalIntegrable 0 1)
      linarith
    have hc_g2 : Continuous (fun u ↦ g (q + u) ^ 2) :=
      (hg_cont.comp (continuous_const.add continuous_id)).pow 2
    have hc_sum1 : Continuous (fun s ↦ g (q + s) ^ 2 + g' (q + s) ^ 2) :=
      hc_g2.add ((hg'_cont.comp (continuous_const.add continuous_id)).pow 2)
    have havg := integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      (intervalIntegrable_const (μ := volume))
      ((hc_g2.intervalIntegrable 0 1).add (intervalIntegrable_const (μ := volume))) hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      integral_add (hc_g2.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      ← integral_add (hc_g2.intervalIntegrable 0 1) (hc_sum1.intervalIntegrable 0 1)] at havg
    refine havg.trans_eq (integral_congr fun u _ ↦ ?_)
    dsimp only [H]; ring
  obtain ⟨MV, hMV⟩ := hV_bdd
  obtain ⟨MH, hMH⟩ := hH_bdd
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ expWeight ν z.1 * V z.1 * H (z.1 + z.2))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcont_z : Continuous (fun z : ℝ × ℝ ↦ expWeight ν z.1 * V z.1 * H (z.1 + z.2)) :=
      (((continuous_expWeight ν).comp continuous_fst).mul (hV_cont.comp continuous_fst)).mul
        (hH_cont.comp (continuous_fst.add continuous_snd))
    have hdom : Integrable (fun z : ℝ × ℝ ↦ (max MV 0 * max MH 0) * expWeight ν z.1)
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have h1 : Integrable (fun q : ℝ ↦ (max MV 0 * max MH 0) * expWeight ν q) volume :=
        (integrable_expWeight hν).const_mul _
      have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        integrable_const 1
      simpa only [mul_one] using h1.mul_prod h2
    refine hdom.mono' hcont_z.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (expWeight_nonneg _ _)
      (hV_nn z.1)) (hH_nn _))]
    have hvle : V z.1 ≤ max MV 0 := (le_abs_self _).trans ((hMV z.1).trans (le_max_left _ _))
    have hhle : H (z.1 + z.2) ≤ max MH 0 :=
      (le_abs_self _).trans ((hMH _).trans (le_max_left _ _))
    calc expWeight ν z.1 * V z.1 * H (z.1 + z.2)
        ≤ expWeight ν z.1 * max MV 0 * max MH 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvle (expWeight_nonneg _ _)) hhle
            (hH_nn _) (mul_nonneg (expWeight_nonneg _ _) (le_max_right _ _))
      _ = max MV 0 * max MH 0 * expWeight ν z.1 := by ring
  have hstep1 : (∫ q : ℝ, expWeight ν q * V q * g q ^ 2) ≤
      ∫ q : ℝ, ∫ u in Ioc (0 : ℝ) 1, expWeight ν q * V q * H (q + u) := by
    have hI_lhs : Integrable (fun q ↦ expWeight ν q * V q * g q ^ 2) := by
      have heq : (fun q ↦ expWeight ν q * V q * g q ^ 2) =
          fun q ↦ expWeight ν (q - 0) * (V q * g q ^ 2) := by ext q; simp only [sub_zero]; ring
      rw [heq]
      obtain ⟨Mg, hMg⟩ := hg_bdd
      exact integrable_expWeight_shift_mul hν 0 (hV_cont.mul (hg_cont.pow 2))
        ⟨max MV 0 * max Mg 0 ^ 2, fun q ↦ by
          rw [abs_mul, abs_pow]
          exact mul_le_mul ((hMV q).trans (le_max_left _ _))
            (pow_le_pow_left₀ (abs_nonneg _) ((hMg q).trans (le_max_left _ _)) 2)
            (pow_nonneg (abs_nonneg _) 2) (le_max_right _ _)⟩
    refine integral_mono hI_lhs hprod_int.integral_prod_left fun q ↦ ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    exact mul_le_mul_of_nonneg_left (hsob q) (mul_nonneg (expWeight_nonneg _ _) (hV_nn q))
  have hswap : (∫ q : ℝ, ∫ u in Ioc (0 : ℝ) 1, expWeight ν q * V q * H (q + u)) =
      ∫ u in Ioc (0 : ℝ) 1, ∫ τ : ℝ, expWeight ν (τ - u) * V (τ - u) * H τ := by
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun τ ↦ expWeight ν (τ - u) * V (τ - u) * H τ) (-u)
    simpa [sub_neg_eq_add, add_sub_cancel_right] using hshift
  have hprod_int2 : Integrable (fun z : ℝ × ℝ ↦ expWeight ν (z.2 - z.1) * V (z.2 - z.1) * H z.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hcont_z : Continuous (fun z : ℝ × ℝ ↦ expWeight ν (z.2 - z.1) * V (z.2 - z.1) * H z.2) :=
      (((continuous_expWeight ν).comp (continuous_snd.sub continuous_fst)).mul
        (hV_cont.comp (continuous_snd.sub continuous_fst))).mul (hH_cont.comp continuous_snd)
    have hdom : Integrable (fun z : ℝ × ℝ ↦ (Real.exp (2 * ν) * max MV 0 * max MH 0) *
        expWeight ν z.2) ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        integrable_const 1
      have h2 : Integrable (fun τ : ℝ ↦ (Real.exp (2 * ν) * max MV 0 * max MH 0) *
          expWeight ν τ) volume := (integrable_expWeight hν).const_mul _
      simpa only [one_mul] using h1.mul_prod h2
    refine hdom.mono' hcont_z.aestronglyMeasurable ?_
    have hae_fst : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod volume,
        z.1 ∈ Ioc (0 : ℝ) 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact Eventually.of_forall fun _ ↦ hu
    filter_upwards [hae_fst] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (expWeight_nonneg _ _)
      (hV_nn _)) (hH_nn _))]
    have hu_le : |z.1| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2
    have hw_le : expWeight ν (z.2 - z.1) ≤ Real.exp (2 * ν) * expWeight ν z.2 := by
      have h1 := expWeight_le_exp_mul_expWeight hν.le (z.2 - z.1) z.1
      rw [sub_add_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith)) (expWeight_nonneg _ _))
    have hvle : V (z.2 - z.1) ≤ max MV 0 := (le_abs_self _).trans ((hMV _).trans (le_max_left _ _))
    have hhle : H z.2 ≤ max MH 0 := (le_abs_self _).trans ((hMH _).trans (le_max_left _ _))
    have hew_nn : 0 ≤ Real.exp (2 * ν) * expWeight ν z.2 :=
      mul_nonneg (Real.exp_pos _).le (expWeight_nonneg _ _)
    calc expWeight ν (z.2 - z.1) * V (z.2 - z.1) * H z.2
        ≤ (Real.exp (2 * ν) * expWeight ν z.2) * max MV 0 * max MH 0 :=
          mul_le_mul (mul_le_mul hw_le hvle (hV_nn _) hew_nn) hhle
            (hH_nn _) (mul_nonneg hew_nn (le_max_right _ _))
      _ = Real.exp (2 * ν) * max MV 0 * max MH 0 * expWeight ν z.2 := by ring
  have hswap2 : (∫ u in Ioc (0 : ℝ) 1, ∫ τ : ℝ, expWeight ν (τ - u) * V (τ - u) * H τ) =
      ∫ τ : ℝ, H τ * (∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u)) := by
    rw [MeasureTheory.integral_integral_swap hprod_int2]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
  have hinner : ∀ τ : ℝ, (∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u)) ≤
      Real.exp (4 * ν) * B * expWeight ν τ := fun τ ↦ by
    have hpt : ∀ u ∈ Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u) ≤
        Real.exp (4 * ν) * expWeight ν τ * (expWeight ν ((τ - u) - τ) * V (τ - u)) := fun u hu ↦ by
      have hu_abs : |u| ≤ 1 := by rw [abs_of_pos hu.1]; exact hu.2
      have h1 : expWeight ν (τ - u) ≤ Real.exp (2 * ν) * expWeight ν τ := by
        have htri := expWeight_le_exp_mul_expWeight hν.le (τ - u) u
        rw [sub_add_cancel] at htri
        exact htri.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (expWeight_nonneg _ _))
      have h2 : (1 : ℝ) ≤ Real.exp (2 * ν) * expWeight ν ((τ - u) - τ) := by
        rw [sub_sub_cancel_left, expWeight_neg, expWeight_apply, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have h3 : Real.exp (2 * ν) * Real.exp (2 * ν) = Real.exp (4 * ν) := by
        rw [← Real.exp_add]; ring_nf
      calc expWeight ν (τ - u) * V (τ - u)
          ≤ (Real.exp (2 * ν) * expWeight ν τ) * V (τ - u) :=
            mul_le_mul_of_nonneg_right h1 (hV_nn _)
        _ ≤ (Real.exp (2 * ν) * expWeight ν τ) *
              (Real.exp (2 * ν) * expWeight ν ((τ - u) - τ)) * V (τ - u) := by
            have hmul := mul_le_mul_of_nonneg_left h2
              (mul_nonneg (Real.exp_pos (2 * ν)).le (expWeight_nonneg ν τ))
            rw [mul_one] at hmul
            exact mul_le_mul_of_nonneg_right hmul (hV_nn _)
        _ = Real.exp (4 * ν) * expWeight ν τ * (expWeight ν ((τ - u) - τ) * V (τ - u)) := by
            linear_combination h3 * (expWeight ν τ * expWeight ν (τ - u - τ) * V (τ - u))
    have hc_lhs : Continuous (fun u ↦ expWeight ν (τ - u) * V (τ - u)) :=
      ((continuous_expWeight ν).comp (continuous_const.sub continuous_id)).mul
        (hV_cont.comp (continuous_const.sub continuous_id))
    have hc_rhs : Continuous (fun u ↦ expWeight ν ((τ - u) - τ) * V (τ - u)) :=
      ((continuous_expWeight ν).comp
        ((continuous_const.sub continuous_id).sub continuous_const)).mul
        (hV_cont.comp (continuous_const.sub continuous_id))
    have hle1 : (∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u)) ≤
        Real.exp (4 * ν) * expWeight ν τ *
          ∫ u in Ioc (0 : ℝ) 1, expWeight ν ((τ - u) - τ) * V (τ - u) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_mono_on (hc_lhs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hc_rhs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
        measurableSet_Ioc hpt
    have hle2 : (∫ u in Ioc (0 : ℝ) 1, expWeight ν ((τ - u) - τ) * V (τ - u)) ≤
        ∫ s : ℝ, expWeight ν (s - τ) * V s := by
      have hch : (∫ u in Ioc (0 : ℝ) 1, expWeight ν ((τ - u) - τ) * V (τ - u)) =
          ∫ s in Ioc (τ - 1) τ, expWeight ν (s - τ) * V s := by
        rw [← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_of_le (by linarith : τ - 1 ≤ τ)]
        simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
          (f := fun s ↦ expWeight ν (s - τ) * V s) (a := (0 : ℝ)) (b := 1) τ
      rw [hch]
      exact setIntegral_le_integral (integrable_expWeight_shift_mul hν τ hV_cont ⟨MV, hMV⟩)
        (Eventually.of_forall fun s ↦ mul_nonneg (expWeight_nonneg _ _) (hV_nn s))
    have hfac_nn : 0 ≤ Real.exp (4 * ν) * expWeight ν τ :=
      mul_nonneg (Real.exp_pos _).le (expWeight_nonneg _ _)
    calc (∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u))
        ≤ Real.exp (4 * ν) * expWeight ν τ * ∫ s : ℝ, expWeight ν (s - τ) * V s :=
          hle1.trans (mul_le_mul_of_nonneg_left hle2 hfac_nn)
      _ ≤ Real.exp (4 * ν) * expWeight ν τ * B :=
          mul_le_mul_of_nonneg_left (hV_loc τ) hfac_nn
      _ = Real.exp (4 * ν) * B * expWeight ν τ := by ring
  have hIH : Integrable (fun τ ↦ expWeight ν τ * H τ) := by
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν 0 hH_cont ⟨MH, hMH⟩
  calc (∫ q : ℝ, expWeight ν q * V q * g q ^ 2)
      ≤ ∫ τ : ℝ, H τ * (∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u)) := by
        rw [← hswap2, ← hswap]; exact hstep1
    _ ≤ ∫ τ : ℝ, Real.exp (4 * ν) * B * (expWeight ν τ * H τ) := by
        refine integral_mono ?_ (hIH.const_mul _) fun τ ↦ ?_
        · have hcongr : (fun τ ↦ H τ * ∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u)) =
              fun τ ↦ ∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u) * H τ := by
            ext τ; rw [← MeasureTheory.integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
          rw [hcongr]; exact hprod_int2.integral_prod_right
        · calc H τ * (∫ u in Ioc (0 : ℝ) 1, expWeight ν (τ - u) * V (τ - u))
              ≤ H τ * (Real.exp (4 * ν) * B * expWeight ν τ) :=
                mul_le_mul_of_nonneg_left (hinner τ) (hH_nn τ)
            _ = Real.exp (4 * ν) * B * (expWeight ν τ * H τ) := by ring
    _ = Real.exp (4 * ν) * B * ∫ τ : ℝ, expWeight ν τ * H τ := MeasureTheory.integral_const_mul _ _

/-- Parametric differentiation of the exponential-weight convolution
$q_0 \mapsto \int_{\mathbb{R}} e^{-2\nu |t - q_0|} f(t)\,dt$. -/
theorem hasDerivAt_expWeight_integral {ν : ℝ} (hν : 0 < ν) {f f' : ℝ → ℝ}
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) (hf'_bdd : ∃ M : ℝ, ∀ q : ℝ, |f' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt f (f' q) q) (q₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ t : ℝ, expWeight ν (t - x) * f t)
      (∫ t : ℝ, expWeight ν (t - q₀) * f' t) q₀ := by
  have heq : (fun x ↦ ∫ t : ℝ, expWeight ν (t - x) * f t) =
      fun x ↦ ∫ u : ℝ, expWeight ν u * f (u + x) := by
    ext x
    have h := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun t ↦ expWeight ν (t - x) * f t) x
    simpa [add_sub_cancel_right] using h.symm
  have hval : (∫ t : ℝ, expWeight ν (t - q₀) * f' t) =
      ∫ u : ℝ, expWeight ν u * f' (u + q₀) := by
    have h := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun t ↦ expWeight ν (t - q₀) * f' t) q₀
    simpa [add_sub_cancel_right] using h.symm
  rw [heq, hval]
  obtain ⟨M', hM'⟩ := hf'_bdd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x u ↦ expWeight ν u * f (u + x))
    (F' := fun x u ↦ expWeight ν u * f' (u + x))
    (bound := fun u ↦ max M' 0 * expWeight ν u) (univ_mem)
    (Eventually.of_forall fun x ↦ ((continuous_expWeight ν).mul
      (hf_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    ?_
    (((continuous_expWeight ν).mul
      (hf'_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (Eventually.of_forall fun u x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expWeight_pos ν u), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM' _).trans (le_max_left _ _)) (expWeight_nonneg _ _))
    ((integrable_expWeight hν).const_mul (max M' 0))
    (Eventually.of_forall fun u x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ u + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add u
      simpa using ((hd (u + x)).comp x hlin).const_mul (expWeight ν u))).2
  obtain ⟨M, hM⟩ := hf_bdd
  refine ((integrable_expWeight hν).const_mul (max M 0)).mono'
    (((continuous_expWeight ν).mul
      (hf_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expWeight_pos ν u), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (expWeight_nonneg _ _)

/-- Two-sided Gronwall lower bound: if $F$ satisfies $|F'(q)| \le C F(q)$ for all $q$, then
$e^{-C |q - q_1|} F(q_1) \le F(q)$ for all $q, q_1 \in \mathbb{R}$. -/
theorem exp_neg_mul_le_of_abs_deriv_le {C : ℝ} {F F' : ℝ → ℝ}
    (hd : ∀ q : ℝ, HasDerivAt F (F' q) q)
    (hbound : ∀ q : ℝ, |F' q| ≤ C * F q) (q q₁ : ℝ) :
    Real.exp (-C * |q - q₁|) * F q₁ ≤ F q := by
  rcases le_or_gt q₁ q with hle | hlt
  · have hdt : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (C * x) * F x)
        (Real.exp (C * t) * (C * F t + F' t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ C * x) C t := by
        simpa using (hasDerivAt_id t).const_mul C
      have hexp : HasDerivAt (fun x ↦ Real.exp (C * x)) (C * Real.exp (C * t)) t :=
        ((Real.hasDerivAt_exp _).comp t hlin).congr_deriv (by ring)
      exact (hexp.mul (hd t)).congr_deriv (by ring)
    have hmono : Monotone (fun t ↦ Real.exp (C * t) * F t) :=
      monotone_of_deriv_nonneg (fun t ↦ (hdt t).differentiableAt) fun t ↦ by
        rw [(hdt t).deriv]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hbound t)).1])
    have h1 := hmono hle
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-C * q)).le
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hl : Real.exp (-C * q) * (Real.exp (C * q₁) * F q₁) =
        Real.exp (-C * (q - q₁)) * F q₁ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr : Real.exp (-C * q) * (Real.exp (C * q) * F q) = F q := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    linarith
  · have hdt : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (-C * x) * F x)
        (Real.exp (-C * t) * (-C * F t + F' t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -C * x) (-C) t := by
        simpa using (hasDerivAt_id t).const_mul (-C)
      have hexp : HasDerivAt (fun x ↦ Real.exp (-C * x)) (-C * Real.exp (-C * t)) t :=
        ((Real.hasDerivAt_exp _).comp t hlin).congr_deriv (by ring)
      exact (hexp.mul (hd t)).congr_deriv (by ring)
    have hanti : Antitone (fun t ↦ Real.exp (-C * t) * F t) :=
      antitone_of_deriv_nonpos (fun t ↦ (hdt t).differentiableAt) fun t ↦ by
        rw [(hdt t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [(abs_le.mp (hbound t)).2])
    have h1 := hanti hlt.le
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (C * q)).le
    rw [abs_of_neg (sub_neg.mpr hlt)]
    have hl : Real.exp (C * q) * (Real.exp (-C * q₁) * F q₁) =
        Real.exp (-C * -(q - q₁)) * F q₁ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr : Real.exp (C * q) * (Real.exp (-C * q) * F q) = F q := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    linarith

end ExpWeightCalculus

/-! ### Critical vertical mode, near-critical uniform bounds, and spectral gap -/

section CriticalModeAndSpectralGap

/-- Normalized critical vertical mode $\psi_s(p) = I(s)^{-1} \int_0^p H_p(\tau; s)^3\,d\tau$
satisfying $\psi_s(0) = 0$, $\psi_s(1) = 1$, and $\psi_s'(p) = H_p(p; s)^3 / I(s)$. -/
def criticalMode (Ω : ℝ → ℝ) (s p : ℝ) : ℝ :=
  (laminarDispersionIntegral Ω s)⁻¹ * ∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3

/-- Definitional function formula for `criticalMode`. -/
lemma criticalMode_def (Ω : ℝ → ℝ) (s : ℝ) :
    criticalMode Ω s = fun p ↦
      (laminarDispersionIntegral Ω s)⁻¹ * ∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3 := rfl

/-- Pointwise evaluation of `criticalMode`. -/
@[simp, grind =] lemma criticalMode_apply (Ω : ℝ → ℝ) (s p : ℝ) :
    criticalMode Ω s p =
      (laminarDispersionIntegral Ω s)⁻¹ * ∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3 := rfl

/-- Weighted $L^2$ norm $m_0(s) = \int_0^1 \frac{\psi_s(p)^2}{H_p(p; s)}\,dp$ of the critical
vertical mode. -/
def criticalModeNorm (Ω : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p

/-- Definitional function formula for `criticalModeNorm`. -/
lemma criticalModeNorm_def (Ω : ℝ → ℝ) :
    criticalModeNorm Ω = fun s ↦
      ∫ p in (0 : ℝ)..1, (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p := rfl

/-- Pointwise evaluation of `criticalModeNorm`. -/
@[simp, grind =] lemma criticalModeNorm_apply (Ω : ℝ → ℝ) (s : ℝ) :
    criticalModeNorm Ω s =
      ∫ p in (0 : ℝ)..1, (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p := rfl

/-- Cubic coefficient $\beta(s) = I(s)^{-3} \int_0^1 H_p(p; s)^5\,dp > 0$ of the critical
reduced Hamiltonian. -/
def criticalCubicCoeff (Ω : ℝ → ℝ) (s : ℝ) : ℝ :=
  (laminarDispersionIntegral Ω s)⁻¹ ^ 3 * ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5

/-- Definitional function formula for `criticalCubicCoeff`. -/
lemma criticalCubicCoeff_def (Ω : ℝ → ℝ) :
    criticalCubicCoeff Ω = fun s ↦
      (laminarDispersionIntegral Ω s)⁻¹ ^ 3 *
        ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5 := rfl

/-- Pointwise evaluation of `criticalCubicCoeff`. -/
@[simp, grind =] lemma criticalCubicCoeff_apply (Ω : ℝ → ℝ) (s : ℝ) :
    criticalCubicCoeff Ω s =
      (laminarDispersionIntegral Ω s)⁻¹ ^ 3 *
        ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5 := rfl

/-- Supercritical dispersion excess $\mu(s) = I(s)^{-1} - 1$. -/
def criticalExcess (Ω : ℝ → ℝ) (s : ℝ) : ℝ := (laminarDispersionIntegral Ω s)⁻¹ - 1

/-- Definitional function formula for `criticalExcess`. -/
lemma criticalExcess_def (Ω : ℝ → ℝ) :
    criticalExcess Ω = fun s ↦ (laminarDispersionIntegral Ω s)⁻¹ - 1 := rfl

/-- Pointwise evaluation of `criticalExcess`. -/
@[simp, grind =] lemma criticalExcess_apply (Ω : ℝ → ℝ) (s : ℝ) :
    criticalExcess Ω s = (laminarDispersionIntegral Ω s)⁻¹ - 1 := rfl

/-- Bed normalization $\psi_s(0) = 0$. -/
lemma criticalMode_zero (Ω : ℝ → ℝ) (s : ℝ) : criticalMode Ω s 0 = 0 := by
  simp only [criticalMode_apply, intervalIntegral.integral_same, mul_zero]

/-- Surface normalization $\psi_s(1) = 1$ for continuous $\Omega$ and admissible $s$. -/
theorem criticalMode_one {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : criticalMode Ω s 1 = 1 := by
  rw [criticalMode_apply, ← laminarDispersionIntegral_apply]
  exact inv_mul_cancel₀ (laminarDispersionIntegral_pos hΩ hs).ne'

/-- Within-$[0, 1]$ derivative $\psi_s'(p) = H_p(p; s)^3 / I(s)$ of `criticalMode`. -/
theorem hasDerivWithinAt_criticalMode {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s p : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (criticalMode Ω s)
      ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) (Icc (0 : ℝ) 1) p := by
  have hcont : ContinuousOn (fun τ ↦ (laminarDerivProfile Ω s τ) ^ 3) (Icc (0 : ℝ) 1) :=
    (continuousOn_laminarDerivProfile hΩ hs).pow 3
  have : Fact (p ∈ Icc (0 : ℝ) 1) := ⟨hp⟩
  have hd : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, (laminarDerivProfile Ω s τ) ^ 3)
      ((laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) p :=
    integral_hasDerivWithinAt_right
      ((hcont.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p) (hcont p hp)
  rw [criticalMode_def]
  exact (hd.const_mul (laminarDispersionIntegral Ω s)⁻¹).congr_deriv (by ring)

/-- Continuity of `criticalMode Ω s` on $[0, 1]$. -/
theorem continuousOn_criticalMode {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : ContinuousOn (criticalMode Ω s) (Icc (0 : ℝ) 1) :=
  fun _ hp ↦ (hasDerivWithinAt_criticalMode hΩ hs hp).continuousWithinAt

/-- Bounds $0 \le \psi_s(p) \le 1$ on $[0, 1]$. -/
theorem criticalMode_mem_Icc {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s p : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hp : p ∈ Icc (0 : ℝ) 1) :
    criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := by
  have hIpos := laminarDispersionIntegral_pos hΩ hs
  have hcont3 : ContinuousOn (fun τ ↦ (laminarDerivProfile Ω s τ) ^ 3) (Icc (0 : ℝ) 1) :=
    (continuousOn_laminarDerivProfile hΩ hs).pow 3
  have hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (laminarDerivProfile Ω s τ) ^ 3 :=
    fun τ hτ ↦ pow_nonneg (laminarDerivProfile_pos (hs.radicand_pos hτ)).le 3
  refine ⟨?_, ?_⟩
  · rw [criticalMode_apply]
    exact mul_nonneg (inv_nonneg.mpr hIpos.le)
      (integral_nonneg hp.1 fun τ hτ ↦ hnn τ ⟨hτ.1, hτ.2.trans hp.2⟩)
  · rw [criticalMode_apply, ← div_eq_inv_mul, div_le_one hIpos, laminarDispersionIntegral_apply]
    exact integral_mono_interval le_rfl hp.1 hp.2
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun τ hτ ↦ hnn τ (Ioc_subset_Icc_self hτ)))
      (hcont3.intervalIntegrable_of_Icc zero_le_one)

/-- Elementary 5-line Sturm--Liouville spectral gap on $\psi_s^\perp$: if $I(s) \le 1$ and
$u \in C^1([0, 1])$ satisfies $u(0) = 0$ and $\int_0^1 \frac{u(p)\psi_s(p)}{H_p(p; s)}\,dp = 0$,
then the quadratic form $Q_L(u) = \int_0^1 \frac{u'(p)^2}{H_p(p; s)^3}\,dp - u(1)^2$ controls both
the weighted $L^2$ norm and the weighted Dirichlet energy of $u$. -/
theorem critical_spectral_gap {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hI_le : laminarDispersionIntegral Ω s ≤ 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1))
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1))
    (hd : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' p) (Icc (0 : ℝ) 1) p)
    (hu0 : u 0 = 0)
    (horth : (∫ p in (0 : ℝ)..1, u p * criticalMode Ω s p / laminarDerivProfile Ω s p) = 0) :
    let Q := (∫ p in (0 : ℝ)..1, u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) - u 1 ^ 2
    let invInt := ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹
    (∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p) ≤
        laminarDispersionIntegral Ω s * invInt * Q ∧
      (∫ p in (0 : ℝ)..1, u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) ≤
        (1 + invInt / criticalModeNorm Ω s) * Q := by
  intro Q invInt
  have hIpos := laminarDispersionIntegral_pos hΩ hs
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun _ hp ↦ (hHp_pos _ hp).ne'
  set c := u 1
  let η : ℝ → ℝ := fun p ↦ u p - c * criticalMode Ω s p
  let η' : ℝ → ℝ := fun p ↦
    u' p - c * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hη_cont : ContinuousOn η (Icc (0 : ℝ) 1) := hu_cont.sub (continuousOn_const.mul hcψ)
  have hη'_cont : ContinuousOn η' (Icc (0 : ℝ) 1) :=
    hu'_cont.sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hdη : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η (η' p) (Icc (0 : ℝ) 1) p := fun p hp ↦
    (hd p hp).sub ((hasDerivWithinAt_criticalMode hΩ hs hp).const_mul c)
  have hη0 : η 0 = 0 := by simp only [η, hu0, criticalMode_zero, mul_zero, sub_zero]
  have hη1 : η 1 = 0 := by simp only [η, c, criticalMode_one hΩ hs, mul_one, sub_self]
  have hint_η' : (∫ p in (0 : ℝ)..1, η' p) = 0 := by
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hdη hη'_cont, hη1, hη0, sub_zero]
  have hint_Eη : IntervalIntegrable
      (fun p ↦ η' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    ((hη'_cont.pow 2).div (hcHp.pow 3) fun p hp ↦
      pow_ne_zero 3 (hHp_ne p hp)).intervalIntegrable_of_Icc zero_le_one
  have hint_Hp3 : IntervalIntegrable (fun p ↦ (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    (hcHp.pow 3).intervalIntegrable_of_Icc zero_le_one
  have hint_η'_int : IntervalIntegrable η' volume 0 1 :=
    hη'_cont.intervalIntegrable_of_Icc zero_le_one
  have hpyth_E : (∫ p in (0 : ℝ)..1, u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) =
      c ^ 2 / laminarDispersionIntegral Ω s +
        ∫ p in (0 : ℝ)..1, η' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3 := by
    have hcongr : EqOn (fun p ↦ u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)
        (fun p ↦ c ^ 2 / (laminarDispersionIntegral Ω s) ^ 2 * (laminarDerivProfile Ω s p) ^ 3 +
          2 * c / laminarDispersionIntegral Ω s * η' p +
          η' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only [η']
      have h1 : laminarDerivProfile Ω s p ≠ 0 := hHp_ne p hp
      have h2 : laminarDispersionIntegral Ω s ≠ 0 := hIpos.ne'
      field_simp; ring
    rw [integral_congr hcongr,
      integral_add ((hint_Hp3.const_mul _).add (hint_η'_int.const_mul _)) hint_Eη,
      integral_add (hint_Hp3.const_mul _) (hint_η'_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← laminarDispersionIntegral_apply, hint_η', mul_zero, add_zero]
    field_simp [hIpos.ne']
  set Eη := ∫ p in (0 : ℝ)..1, η' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3
  have hEη_nn : 0 ≤ Eη := integral_nonneg zero_le_one fun p hp ↦
    div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos p hp).le 3)
  have hEη_le_Q : Eη ≤ Q := by
    have h1 : c ^ 2 ≤ c ^ 2 / laminarDispersionIntegral Ω s :=
      (le_div_iff₀ hIpos).mpr (mul_le_of_le_one_right (sq_nonneg c) hI_le)
    dsimp only [Q, c] at h1 ⊢; linarith [hpyth_E]
  -- Pointwise Cauchy--Schwarz on `η(p) = ∫_0^p η'`: `η(p)^2 ≤ I(s) * Eη`
  have hη_sq_le : ∀ p ∈ Icc (0 : ℝ) 1, η p ^ 2 ≤ laminarDispersionIntegral Ω s * Eη := fun p hp ↦ by
    have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
    have hηp : η p = ∫ τ in (0 : ℝ)..p, η' τ := by
      rw [integral_eq_sub_of_hasDerivWithinAt_Icc hp.1 (fun τ hτ ↦ (hdη τ (hsub hτ)).mono hsub)
        (hη'_cont.mono hsub), hη0, sub_zero]
    have hcs : (∫ τ in (0 : ℝ)..p, η' τ) ^ 2 ≤
        (∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3) *
          (∫ τ in (0 : ℝ)..p, η' τ ^ 2 / (laminarDerivProfile Ω s τ) ^ 3) := by
      set A := ∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3
      set B := ∫ τ in (0 : ℝ)..p, η' τ
      set C := ∫ τ in (0 : ℝ)..p, η' τ ^ 2 / (laminarDerivProfile Ω s τ) ^ 3
      have hA_pos : 0 ≤ A := integral_nonneg hp.1 fun τ hτ ↦
        pow_nonneg (hHp_pos τ (hsub hτ)).le 3
      by_cases hA0 : A = 0
      · have hp0 : p = 0 := by
          by_contra hpne
          have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hpne)
          have hpos := integral_pos hp_pos
            (show ContinuousOn (fun τ ↦ (laminarDerivProfile Ω s τ) ^ 3) (Icc 0 p) from
              (hcHp.pow 3).mono hsub)
            (fun τ hτ ↦ pow_nonneg (hHp_pos τ (hsub (Ioc_subset_Icc_self hτ))).le 3)
            ⟨0, ⟨le_rfl, hp_pos.le⟩, pow_pos (hHp_pos 0 (left_mem_Icc.mpr zero_le_one)) 3⟩
          linarith
        simp only [B, hp0, intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, hA0, zero_mul, le_refl]
      · have hA_gt : 0 < A := lt_of_le_of_ne hA_pos (Ne.symm hA0)
        have hnn : 0 ≤ ∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3 *
            (A * (η' τ / (laminarDerivProfile Ω s τ) ^ 3) - B) ^ 2 :=
          integral_nonneg hp.1 fun τ hτ ↦
            mul_nonneg (pow_nonneg (hHp_pos τ (hsub hτ)).le 3) (sq_nonneg _)
        have hc_exp : EqOn
            (fun τ ↦ (laminarDerivProfile Ω s τ) ^ 3 *
              (A * (η' τ / (laminarDerivProfile Ω s τ) ^ 3) - B) ^ 2)
            (fun τ ↦ A ^ 2 * (η' τ ^ 2 / (laminarDerivProfile Ω s τ) ^ 3) -
              2 * A * B * η' τ + B ^ 2 * (laminarDerivProfile Ω s τ) ^ 3) (uIcc (0 : ℝ) p) := by
          rw [uIcc_of_le hp.1]; intro τ hτ; dsimp only
          have h1 : laminarDerivProfile Ω s τ ≠ 0 := hHp_ne τ (hsub hτ)
          field_simp; ring
        have hiC : IntervalIntegrable
            (fun τ ↦ η' τ ^ 2 / (laminarDerivProfile Ω s τ) ^ 3) volume 0 p :=
          (((hη'_cont.pow 2).div (hcHp.pow 3) fun τ hτ ↦ pow_ne_zero 3 (hHp_ne τ hτ)).mono
            hsub).intervalIntegrable_of_Icc hp.1
        have hiB : IntervalIntegrable η' volume 0 p :=
          (hη'_cont.mono hsub).intervalIntegrable_of_Icc hp.1
        have hiA : IntervalIntegrable (fun τ ↦ (laminarDerivProfile Ω s τ) ^ 3) volume 0 p :=
          ((hcHp.pow 3).mono hsub).intervalIntegrable_of_Icc hp.1
        rw [integral_congr hc_exp,
          integral_add ((hiC.const_mul _).sub (hiB.const_mul _)) (hiA.const_mul _),
          integral_sub (hiC.const_mul _) (hiB.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hnn
        have hAC : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right (by linarith) hA_gt
        linarith
    have h1 : (∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3) ≤
        laminarDispersionIntegral Ω s := by
      rw [laminarDispersionIntegral_apply]
      exact integral_mono_interval le_rfl hp.1 hp.2
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun τ hτ ↦
            pow_nonneg (hHp_pos τ (Ioc_subset_Icc_self hτ)).le 3)) hint_Hp3
    have h2 : (∫ τ in (0 : ℝ)..p, η' τ ^ 2 / (laminarDerivProfile Ω s τ) ^ 3) ≤ Eη :=
      integral_mono_interval le_rfl hp.1 hp.2
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun τ hτ ↦
            div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos τ (Ioc_subset_Icc_self hτ)).le 3)))
        hint_Eη
    rw [hηp]
    refine hcs.trans (mul_le_mul h1 h2 ?_ hIpos.le)
    exact integral_nonneg hp.1 fun τ hτ ↦
      div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos τ (hsub hτ)).le 3)
  have hint_inv : IntervalIntegrable (fun p ↦ (laminarDerivProfile Ω s p)⁻¹) volume 0 1 :=
    (hcHp.inv₀ hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hint_η2 : IntervalIntegrable (fun p ↦ η p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hη_cont.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hL2_η : (∫ p in (0 : ℝ)..1, η p ^ 2 / laminarDerivProfile Ω s p) ≤
      laminarDispersionIntegral Ω s * invInt * Eη := by
    have hmono := integral_mono_on zero_le_one hint_η2
      (hint_inv.const_mul (laminarDispersionIntegral Ω s * Eη)) fun p hp ↦ by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hη_sq_le p hp) (inv_nonneg.mpr (hHp_pos p hp).le)
    rw [intervalIntegral.integral_const_mul] at hmono
    dsimp only [invInt]; linarith
  -- Orthogonality identity: `∫ η^2 / H_p = ∫ u^2 / H_p + c^2 * m₀`
  have hint_u2 : IntervalIntegrable (fun p ↦ u p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hu_cont.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hint_uψ : IntervalIntegrable
      (fun p ↦ u p * criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hu_cont.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hint_ψ2 : IntervalIntegrable
      (fun p ↦ (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hcψ.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hpyth_L2 : (∫ p in (0 : ℝ)..1, η p ^ 2 / laminarDerivProfile Ω s p) =
      (∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p) +
        c ^ 2 * criticalModeNorm Ω s := by
    have hcongr : EqOn (fun p ↦ η p ^ 2 / laminarDerivProfile Ω s p)
        (fun p ↦ u p ^ 2 / laminarDerivProfile Ω s p -
          2 * c * (u p * criticalMode Ω s p / laminarDerivProfile Ω s p) +
          c ^ 2 * ((criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only [η]
      field_simp [hHp_ne p hp]; ring
    rw [integral_congr hcongr,
      integral_add (hint_u2.sub (hint_uψ.const_mul _)) (hint_ψ2.const_mul _),
      integral_sub hint_u2 (hint_uψ.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      horth, mul_zero, sub_zero, ← criticalModeNorm_apply]
  have hm0_pos : 0 < criticalModeNorm Ω s := by
    rw [criticalModeNorm_apply]
    exact integral_pos zero_lt_one ((hcψ.pow 2).div hcHp hHp_ne)
      (fun p hp ↦ div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le)
      ⟨1, right_mem_Icc.mpr zero_le_one, by
        rw [criticalMode_one hΩ hs, one_pow]
        exact div_pos zero_lt_one (hHp_pos 1 (right_mem_Icc.mpr zero_le_one))⟩
  have hinv_nn : 0 ≤ invInt := integral_nonneg zero_le_one fun p hp ↦
    inv_nonneg.mpr (hHp_pos p hp).le
  have hu2_nn : 0 ≤ ∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p :=
    integral_nonneg zero_le_one fun p hp ↦ div_nonneg (sq_nonneg _) (hHp_pos p hp).le
  refine ⟨?_, ?_⟩
  · have h1 : (∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p) ≤
        ∫ p in (0 : ℝ)..1, η p ^ 2 / laminarDerivProfile Ω s p := by
      nlinarith [sq_nonneg c, hm0_pos]
    exact h1.trans (hL2_η.trans (mul_le_mul_of_nonneg_left hEη_le_Q
      (mul_nonneg hIpos.le hinv_nn)))
  · have hc2 : c ^ 2 / laminarDispersionIntegral Ω s ≤ invInt / criticalModeNorm Ω s * Eη := by
      have h1 : c ^ 2 * criticalModeNorm Ω s ≤ laminarDispersionIntegral Ω s * invInt * Eη := by
        linarith
      rw [div_le_iff₀ hIpos]
      have h2 := (le_div_iff₀ hm0_pos).mpr h1
      calc c ^ 2 ≤ laminarDispersionIntegral Ω s * invInt * Eη / criticalModeNorm Ω s := h2
        _ = invInt / criticalModeNorm Ω s * Eη * laminarDispersionIntegral Ω s := by ring
    have hE_le : (∫ p in (0 : ℝ)..1, u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) ≤
        (1 + invInt / criticalModeNorm Ω s) * Eη := by
      rw [hpyth_E]; linarith
    exact hE_le.trans (mul_le_mul_of_nonneg_left hEη_le_Q
      (by positivity))

/-- Uniform near-critical laminar bounds: near an admissible critical speed $s_c$ ($I(s_c) = 1$)
for continuous $\Omega$, there exist $\delta_1 > 0$ and uniform positive bounds $m_H, M_H,
m_{0,\min}, m_{0,\max}, \beta_{\min}, \beta_{\max}, c_g$ valid across all $s \in [s_c, s_c +
\delta_1]$, together with arbitrarily small $\mu(s) = I(s)^{-1} - 1 > 0$ as $s \to s_c^+$. -/
theorem exists_nearCritical_uniform_bounds {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s_c : ℝ} (hsc : IsAdmissibleLaminarSpeed Ω s_c) (hcrit : laminarDispersionIntegral Ω s_c = 1) :
    ∃ (δ₁ mH MH m0Min m0Max βMin βMax cg : ℝ),
      0 < δ₁ ∧ 0 < mH ∧ mH ≤ MH ∧ 0 < m0Min ∧ m0Min ≤ m0Max ∧
      0 < βMin ∧ βMin ≤ βMax ∧ 0 < cg ∧
      (∀ s ∈ Icc s_c (s_c + δ₁),
        IsAdmissibleLaminarSpeed Ω s ∧
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral Ω s ∧
        laminarDispersionIntegral Ω s ≤ 1 ∧
        (∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ MH) ∧
        m0Min ≤ criticalModeNorm Ω s ∧ criticalModeNorm Ω s ≤ m0Max ∧
        βMin ≤ criticalCubicCoeff Ω s ∧ criticalCubicCoeff Ω s ≤ βMax ∧
        cg * (laminarDispersionIntegral Ω s *
          ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) ≤ 1 / 2 ∧
        cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
          criticalModeNorm Ω s) ≤ 1 / 2) ∧
      (∀ μ₀ > 0, ∃ δ ∈ Ioc (0 : ℝ) δ₁, ∀ s ∈ Ioo s_c (s_c + δ),
        0 < criticalExcess Ω s ∧ criticalExcess Ω s < μ₀) := by
  have hcontI : ContinuousAt (laminarDispersionIntegral Ω) s_c :=
    continuousAt_laminarDispersionIntegral hΩ hsc
  have hev : ∀ᶠ s in 𝓝 s_c, (1 / 2 : ℝ) < laminarDispersionIntegral Ω s :=
    hcontI.eventually (isOpen_Ioi.mem_nhds
      (by linarith : (1 / 2 : ℝ) < laminarDispersionIntegral Ω s_c))
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ₁ : ℝ := min (δ₀ / 2) 1
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₀) zero_lt_one
  have hadm : ∀ s ∈ Icc s_c (s_c + δ₁), IsAdmissibleLaminarSpeed Ω s :=
    fun s hs ↦ hsc.of_le hs.1
  obtain ⟨pMin, hpMin, hminHp⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    (continuousOn_laminarDerivProfile hΩ (hsc.of_le (by linarith : s_c ≤ s_c + δ₁)))
  obtain ⟨pMax, hpMax, hmaxHp⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    (continuousOn_laminarDerivProfile hΩ hsc)
  set mH := laminarDerivProfile Ω (s_c + δ₁) pMin
  set MH := laminarDerivProfile Ω s_c pMax
  have hmH_pos : 0 < mH := laminarDerivProfile_pos ((hsc.of_le (by linarith)).radicand_pos hpMin)
  have hHp_bounds : ∀ s ∈ Icc s_c (s_c + δ₁), ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ MH := fun s hs p hp ↦ by
    have hlow : mH ≤ laminarDerivProfile Ω s p := by
      refine (hminHp hp).trans ?_
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (laminarDerivProfile_strictAnti (hadm s hs).pos hlt
          ((hadm s hs).radicand_pos hp)).le
    have hhi : laminarDerivProfile Ω s p ≤ MH := by
      refine le_trans ?_ (hmaxHp hp)
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact le_rfl
      · exact (laminarDerivProfile_strictAnti hsc.pos hlt (hsc.radicand_pos hp)).le
    exact ⟨hlow, hhi⟩
  have hmH_le_MH : mH ≤ MH :=
    (hHp_bounds s_c ⟨le_rfl, by linarith⟩ 0 (left_mem_Icc.mpr zero_le_one)).1.trans
      (hHp_bounds s_c ⟨le_rfl, by linarith⟩ 0 (left_mem_Icc.mpr zero_le_one)).2
  have hMH_pos : 0 < MH := hmH_pos.trans_le hmH_le_MH
  let m0Min : ℝ := mH ^ 6 / (3 * MH)
  let m0Max : ℝ := mH⁻¹
  let βMin : ℝ := mH ^ 5
  let βMax : ℝ := 8 * MH ^ 5
  let cg : ℝ := (2 * (1 + mH⁻¹ / m0Min))⁻¹
  have hm0Min_pos : 0 < m0Min := by positivity
  have hm0_le : m0Min ≤ m0Max := by
    have hI_le1 : mH ^ 3 ≤ 1 := by
      have hcont3 : ContinuousOn (fun p ↦ (laminarDerivProfile Ω s_c p) ^ 3) (Icc (0 : ℝ) 1) :=
        (continuousOn_laminarDerivProfile hΩ hsc).pow 3
      have h1 := integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
        (intervalIntegrable_const (μ := volume))
        (hcont3.intervalIntegrable_of_Icc zero_le_one)
        fun p hp ↦ pow_le_pow_left₀ hmH_pos.le
          (hHp_bounds s_c ⟨le_rfl, by linarith⟩ p hp).1 3
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        ← laminarDispersionIntegral_apply, hcrit] at h1
      exact h1
    have h2 : mH ^ 6 ≤ 1 := by nlinarith [pow_pos hmH_pos 3]
    dsimp only [m0Min, m0Max]
    rw [div_le_iff₀ (by positivity)]
    have h4 : mH⁻¹ * (3 * MH) = 3 * (MH / mH) := by ring
    rw [h4]
    have h5 : 1 ≤ MH / mH := (one_le_div hmH_pos).mpr hmH_le_MH
    linarith
  have hβMin_pos : 0 < βMin := by positivity
  have hβ_le : βMin ≤ βMax := by
    dsimp only [βMin, βMax]
    nlinarith [pow_le_pow_left₀ hmH_pos.le hmH_le_MH 5, pow_pos hmH_pos 5]
  have hcg_pos : 0 < cg := by positivity
  refine ⟨δ₁, mH, MH, m0Min, m0Max, βMin, βMax, cg,
    hδ₁, hmH_pos, hmH_le_MH, hm0Min_pos, hm0_le, hβMin_pos, hβ_le, hcg_pos, fun s hs ↦ ?_,
    fun μ₀ hμ₀ ↦ ?_⟩
  · have hs_adm := hadm s hs
    have hI_gt : (1 / 2 : ℝ) < laminarDispersionIntegral Ω s := by
      apply hδ₀_ball
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_iff_le_add'.mpr hs.2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
    have hI_le : laminarDispersionIntegral Ω s ≤ 1 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hcrit.le
      · exact (hcrit ▸ laminarDispersionIntegral_strictAnti hΩ hsc hlt).le
    have hcHp := continuousOn_laminarDerivProfile hΩ hs_adm
    have hcψ := continuousOn_criticalMode hΩ hs_adm
    have hψ_ge : ∀ p ∈ Icc (0 : ℝ) 1, mH ^ 3 * p ≤ criticalMode Ω s p := fun p hp ↦ by
      rw [criticalMode_apply]
      have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
      have hcont3 : ContinuousOn (fun τ ↦ (laminarDerivProfile Ω s τ) ^ 3) (Icc (0 : ℝ) p) :=
        (hcHp.pow 3).mono hsub
      have hint_ge := integral_mono_on hp.1 (intervalIntegrable_const (μ := volume))
        (hcont3.intervalIntegrable_of_Icc hp.1)
        fun τ hτ ↦ pow_le_pow_left₀ hmH_pos.le (hHp_bounds s hs τ (hsub hτ)).1 3
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm p _] at hint_ge
      have hinv_ge : (1 : ℝ) ≤ (laminarDispersionIntegral Ω s)⁻¹ :=
        one_le_inv₀ (by linarith) |>.mpr hI_le
      calc mH ^ 3 * p = 1 * (mH ^ 3 * p) := (one_mul _).symm
        _ ≤ (laminarDispersionIntegral Ω s)⁻¹ *
            ∫ τ in (0 : ℝ)..p, (laminarDerivProfile Ω s τ) ^ 3 :=
          mul_le_mul hinv_ge hint_ge (mul_nonneg (pow_nonneg hmH_pos.le 3) hp.1) (by positivity)
    have hm0_lo : m0Min ≤ criticalModeNorm Ω s := by
      rw [criticalModeNorm_apply]
      have hcont_lo : ContinuousOn (fun p : ℝ ↦ mH ^ 6 / MH * p ^ 2) (Icc (0 : ℝ) 1) :=
        continuousOn_const.mul (continuousOn_id.pow 2)
      have hcont_hi : ContinuousOn (fun p : ℝ ↦ (criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
        (hcψ.pow 2).div hcHp fun p hp ↦ (hmH_pos.trans_le (hHp_bounds s hs p hp).1).ne'
      have hmono := integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
        (hcont_lo.intervalIntegrable_of_Icc zero_le_one)
        (hcont_hi.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ by
          have h1 : (mH ^ 3 * p) ^ 2 ≤ (criticalMode Ω s p) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (pow_nonneg hmH_pos.le 3) hp.1) (hψ_ge p hp) 2
          have h2 : (mH ^ 3 * p) ^ 2 / MH ≤ (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p :=
            div_le_div₀ (sq_nonneg _) h1 (hmH_pos.trans_le (hHp_bounds s hs p hp).1)
              (hHp_bounds s hs p hp).2
          have h3 : mH ^ 6 / MH * p ^ 2 = (mH ^ 3 * p) ^ 2 / MH := by ring
          rwa [h3]
      rw [intervalIntegral.integral_const_mul, integral_pow] at hmono
      dsimp only [m0Min]
      linarith [show mH ^ 6 / MH * ((1 : ℝ) ^ (2 + 1) - 0 ^ (2 + 1)) / (2 + 1) =
        mH ^ 6 / (3 * MH) by ring]
    have hm0_hi : criticalModeNorm Ω s ≤ m0Max := by
      rw [criticalModeNorm_apply]
      have hcont_lo : ContinuousOn (fun p : ℝ ↦ (criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
        (hcψ.pow 2).div hcHp fun p hp ↦ (hmH_pos.trans_le (hHp_bounds s hs p hp).1).ne'
      have hmono := integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
        (hcont_lo.intervalIntegrable_of_Icc zero_le_one)
        (intervalIntegrable_const (μ := volume)) fun p hp ↦ by
          have hψ := criticalMode_mem_Icc hΩ hs_adm hp
          have hsq : (criticalMode Ω s p) ^ 2 ≤ 1 := by nlinarith [hψ.1, hψ.2]
          calc (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p
              ≤ 1 / mH := div_le_div₀ zero_le_one hsq hmH_pos (hHp_bounds s hs p hp).1
            _ = m0Max := one_div mH
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    have hβ_lo : βMin ≤ criticalCubicCoeff Ω s := by
      rw [criticalCubicCoeff_apply]
      have hcont5 : ContinuousOn (fun p : ℝ ↦ (laminarDerivProfile Ω s p) ^ 5) (Icc (0 : ℝ) 1) :=
        hcHp.pow 5
      have hmono := integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
        (intervalIntegrable_const (μ := volume))
        (hcont5.intervalIntegrable_of_Icc zero_le_one)
        fun p hp ↦ pow_le_pow_left₀ hmH_pos.le (hHp_bounds s hs p hp).1 5
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
      have hinv3 : (1 : ℝ) ≤ (laminarDispersionIntegral Ω s)⁻¹ ^ 3 :=
        one_le_pow₀ ((one_le_inv₀ (by linarith)).mpr hI_le)
      calc βMin = 1 * mH ^ 5 := (one_mul _).symm
        _ ≤ (laminarDispersionIntegral Ω s)⁻¹ ^ 3 *
              ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5 :=
          mul_le_mul hinv3 hmono (pow_nonneg hmH_pos.le 5) (by positivity)
    have hβ_hi : criticalCubicCoeff Ω s ≤ βMax := by
      rw [criticalCubicCoeff_apply]
      have hcont5 : ContinuousOn (fun p : ℝ ↦ (laminarDerivProfile Ω s p) ^ 5) (Icc (0 : ℝ) 1) :=
        hcHp.pow 5
      have hmono := integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
        (hcont5.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (μ := volume))
        fun p hp ↦ pow_le_pow_left₀ (hmH_pos.trans_le (hHp_bounds s hs p hp).1).le
          (hHp_bounds s hs p hp).2 5
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
      have hinv_le : (laminarDispersionIntegral Ω s)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
      have hinv3 : (laminarDispersionIntegral Ω s)⁻¹ ^ 3 ≤ 8 := by
        calc (laminarDispersionIntegral Ω s)⁻¹ ^ 3 ≤ 2 ^ 3 :=
              pow_le_pow_left₀ (by positivity) hinv_le 3
          _ = 8 := by norm_num
      exact mul_le_mul hinv3 hmono
        (integral_nonneg zero_le_one fun p hp ↦
          pow_nonneg (hmH_pos.trans_le (hHp_bounds s hs p hp).1).le 5)
        (by norm_num)
    have hinv_int_le : (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) ≤ mH⁻¹ := by
      have hcont_inv : ContinuousOn (fun p : ℝ ↦ (laminarDerivProfile Ω s p)⁻¹) (Icc (0 : ℝ) 1) :=
        hcHp.inv₀ fun p hp ↦ (hmH_pos.trans_le (hHp_bounds s hs p hp).1).ne'
      have hmono := integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
        (hcont_inv.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (μ := volume))
        fun p hp ↦ inv_anti₀ hmH_pos (hHp_bounds s hs p hp).1
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    have hinv_int_nn : 0 ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹ :=
      integral_nonneg zero_le_one fun p hp ↦
        inv_nonneg.mpr (hmH_pos.trans_le (hHp_bounds s hs p hp).1).le
    have hcg2 : cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
        criticalModeNorm Ω s) ≤ 1 / 2 := by
      have hdiv : (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) / criticalModeNorm Ω s ≤
          mH⁻¹ / m0Min := div_le_div₀ (by positivity) hinv_int_le hm0Min_pos hm0_lo
      have hle : 1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) / criticalModeNorm Ω s ≤
          1 + mH⁻¹ / m0Min := by linarith
      calc cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) / criticalModeNorm Ω s)
          ≤ cg * (1 + mH⁻¹ / m0Min) := mul_le_mul_of_nonneg_left hle hcg_pos.le
        _ = 1 / 2 := by dsimp only [cg]; field_simp [show (1 : ℝ) + mH⁻¹ / m0Min ≠ 0 by positivity]
    have hcg1 : cg * (laminarDispersionIntegral Ω s *
        ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) ≤ 1 / 2 := by
      have h1 : laminarDispersionIntegral Ω s *
          (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) ≤ mH⁻¹ := by
        calc laminarDispersionIntegral Ω s * ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹
            ≤ 1 * mH⁻¹ := mul_le_mul hI_le hinv_int_le hinv_int_nn zero_le_one
          _ = mH⁻¹ := one_mul _
      have h2 : mH⁻¹ ≤ 1 + mH⁻¹ / m0Min := by
        have hm01 : m0Min ≤ 1 := by
          have h1' : mH ^ 3 ≤ 1 := by
            have hcont3 :
                ContinuousOn (fun p ↦ (laminarDerivProfile Ω s_c p) ^ 3) (Icc (0 : ℝ) 1) :=
              (continuousOn_laminarDerivProfile hΩ hsc).pow 3
            have hb := integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              (intervalIntegrable_const (μ := volume))
              (hcont3.intervalIntegrable_of_Icc zero_le_one)
              fun p hp ↦ pow_le_pow_left₀ hmH_pos.le
                (hHp_bounds s_c ⟨le_rfl, by linarith⟩ p hp).1 3
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
              ← laminarDispersionIntegral_apply, hcrit] at hb
            exact hb
          have hmH_le1 : mH ≤ 1 := by nlinarith [pow_pos hmH_pos 2]
          have hmH6_le : mH ^ 6 ≤ mH := by
            have h3 : mH ^ 3 * mH ^ 3 ≤ 1 * mH ^ 3 :=
              mul_le_mul_of_nonneg_right h1' (pow_nonneg hmH_pos.le 3)
            have h2 : mH ^ 2 ≤ 1 := by nlinarith
            have h4 : mH ^ 3 ≤ mH := by nlinarith
            nlinarith [show mH ^ 6 = mH ^ 3 * mH ^ 3 by ring]
          dsimp only [m0Min]
          rw [div_le_one (by positivity)]
          linarith
        have h3 : mH⁻¹ ≤ mH⁻¹ / m0Min := by
          rw [le_div_iff₀ hm0Min_pos]; nlinarith [inv_pos.mpr hmH_pos]
        linarith
      calc cg * (laminarDispersionIntegral Ω s *
            ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹)
          ≤ cg * (1 + mH⁻¹ / m0Min) := mul_le_mul_of_nonneg_left (h1.trans h2) hcg_pos.le
        _ = 1 / 2 := by dsimp only [cg]; field_simp [show (1 : ℝ) + mH⁻¹ / m0Min ≠ 0 by positivity]
    exact ⟨hs_adm, hI_gt.le, hI_le, hHp_bounds s hs, hm0_lo, hm0_hi, hβ_lo, hβ_hi, hcg1, hcg2⟩
  · have hcontμ : ContinuousAt (criticalExcess Ω) s_c := by
      rw [criticalExcess_def]
      exact (hcontI.inv₀ (by rw [hcrit]; norm_num)).sub continuousAt_const
    have hμ_crit : criticalExcess Ω s_c = 0 := by rw [criticalExcess_apply, hcrit]; norm_num
    have hevμ : ∀ᶠ s in 𝓝 s_c, criticalExcess Ω s < μ₀ :=
      hcontμ.eventually (isOpen_Iio.mem_nhds (show criticalExcess Ω s_c < μ₀ by
        rw [hμ_crit]; exact hμ₀))
    obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.eventually_nhds_iff.mp hevμ
    refine ⟨min (δ' / 2) δ₁, ⟨lt_min (half_pos hδ') hδ₁, min_le_right _ _⟩, fun s hs ↦ ?_⟩
    have hI_lt : laminarDispersionIntegral Ω s < 1 :=
      hcrit ▸ laminarDispersionIntegral_strictAnti hΩ hsc hs.1
    have hI_pos : 0 < laminarDispersionIntegral Ω s :=
      laminarDispersionIntegral_pos hΩ (hsc.of_le hs.1.le)
    refine ⟨?_, ?_⟩
    · rw [criticalExcess_apply, sub_pos]; exact one_lt_inv₀ hI_pos |>.mpr hI_lt
    · apply hδ'_ball
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le ((min_le_left _ _).trans (half_lt_self hδ').le)

end CriticalModeAndSpectralGap

end WaterWave
end
