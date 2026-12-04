module

public import PaperLib.Analysis.CompletelyMonotone.Hyperbolic
public import PaperLib.Analysis.CompletelyMonotone.ThorinBernstein

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Complex Hyperbolic Bessel–Laplace Transforms and Thorin–Bernstein Criterion

This module extends the hyperbolic Bessel–Laplace representation from
`PaperLib.Analysis.CompletelyMonotone.Hyperbolic` to the open right half-plane
`{v : ℂ | 0 < v.re}`, and proves the sector-analytic Strong-HCM to Thorin–Bernstein theorem via
Cauchy contour rotation, hyperbolic change of variables, and the Pick characterization of complete
Bernstein functions.

## Main declarations

* `HyperbolicLaplace.integral_cexp_neg_hyperbolic_div_eq_integral_hyperbolicBesselMeasure`:
  complex-analytic extension of the hyperbolic Bessel Laplace representation to
  `{v : ℂ | 0 < v.re}`.
* `HyperbolicLaplace.isThorinBernsteinFunction_neg_log_laplace_of_sector_hyperbolic_laplace`:
  the sector-analytic Strong-HCM to Thorin–Bernstein theorem.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal Interval NNReal

open TauCeti

namespace HyperbolicLaplace

/-! ### Complex-analytic helpers: right-half-plane identity, Schwarz reflection, sector rotation -/

/-- A strictly positive integrable function on `(0, ∞)` has strictly positive integral. -/
private lemma setIntegral_Ioi_pos {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < g x) : 0 < ∫ x in Ioi (0 : ℝ), g x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hpos x hx).le) hg,
    inter_eq_right.mpr fun x hx ↦ (hpos x hx).ne']; simp

/-- Coercion of a real `Ioi 0` Bochner integral into `ℂ`. -/
private lemma integral_ofReal_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), (g x : ℂ) = ((∫ x in Ioi (0 : ℝ), g x : ℝ) : ℂ) := by
  simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hg

/-- For `α > 0`, `v ↦ exp (-(α * (v + v⁻¹)))` is integrable on `(0, ∞)`. -/
private lemma integrableOn_exp_neg_mul_hyperbolic {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-(α * (v + v⁻¹)))) (Ioi 0) := by
  have h1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-(α * v))) (Ioi 0) := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hα
  exact h1.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [inv_pos.mpr hv]))

/-- Points in `ball w₀ (w₀.re / 2)` have real part and norm at least `w₀.re / 2`. -/
private lemma re_ge_half_of_mem_ball {w₀ w : ℂ} (hw₀ : 0 < w₀.re)
    (hw : w ∈ Metric.ball w₀ (w₀.re / 2)) :
    w₀.re / 2 ≤ w.re ∧ w₀.re / 2 ≤ ‖w‖ ∧ 0 < w.re ∧ w ≠ 0 := by
  have hre : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
  have hlt : ‖w - w₀‖ < w₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hge : w₀.re / 2 ≤ w.re := by linarith [(abs_le.mp (hre.trans hlt.le)).1]
  have hpos : 0 < w.re := by linarith
  exact ⟨hge, hge.trans (Complex.re_le_norm w), hpos, fun h ↦ by simp [h] at hpos⟩

/-- Two holomorphic functions on `{z : ℂ | 0 < z.re}` agreeing on `(0, ∞)` coincide there. -/
private lemma eqOn_re_pos_of_ofReal_pos_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ t : ℝ, 0 < t → f t = g t) : EqOn f g {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := (1 : ℂ)) (by simp) ?_
  exact (tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)),
    Eventually.of_forall fun n : ℕ ↦ by
      simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
      linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩).frequently
    (Frequently.of_forall fun n ↦ h _ (by positivity))

/-- `z ↦ conj (f (conj z))` is holomorphic on any conjugation-invariant open set where `f` is. -/
private lemma differentiableOn_conj_comp_conj {U : Set ℂ} (hU : IsOpen U)
    (hconj : ∀ z ∈ U, conj z ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z : ℂ ↦ conj (f (conj z))) U := fun z hz ↦ by
  have hdf := (hf.differentiableAt (hU.mem_nhds (hconj z hz))).hasDerivAt
  have hdg : HasDerivAt (fun w : ℂ ↦ conj (f (conj w))) (conj (deriv f (conj z))) z := by
    rw [hasDerivAt_iff_tendsto]
    refine ((hasDerivAt_iff_tendsto.mp hdf).comp (Complex.continuous_conj.tendsto z)).congr
      fun w ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul]
    have h1 : conj (f (conj w) - f (conj z) - (conj w - conj z) * deriv f (conj z)) =
        conj (f (conj w)) - conj (f (conj z)) - (w - z) * conj (deriv f (conj z)) := by
      simp [map_sub, map_mul]
    rw [← h1, Complex.norm_conj, ← map_sub, Complex.norm_conj]
  exact hdg.differentiableAt.differentiableWithinAt

/-- Holomorphicity on `{z : ℂ | 0 < z.re}` of the complex hyperbolic Bessel–Laplace integral. -/
private lemma differentiableOn_integral_cexp_neg_hyperbolic_div {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ r in Ioi (0 : ℝ),
      Complex.exp (-((a : ℂ) * (w / r + r / w) + (b : ℂ) * (r + r⁻¹))) / r)
      {z : ℂ | 0 < z.re} := fun w₀ hw₀ ↦ by
  have h0 : IntegrableOn (fun r : ℝ ↦ Real.exp (-(b * r + b / r)) / r) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrableOn_pow_mul_exp_neg_add_inv_div hb hb 0
  have hL_re : ∀ {w : ℂ} {r : ℝ}, 0 < w.re → 0 < r →
      (-((a : ℂ) * (w / r + r / w) + (b : ℂ) * (r + r⁻¹))).re ≤ -(b * r + b / r) := by
    intro w r hw hr
    have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr (by rintro rfl; simp at hw)
    have hre1 : 0 < (w / (r : ℂ) + (r : ℂ) / w).re := by
      rw [Complex.add_re, Complex.div_ofReal_re, div_eq_mul_inv (r : ℂ), Complex.re_ofReal_mul,
        Complex.inv_re]; positivity
    have hre2 : ((b : ℂ) * ((r : ℂ) + ((r⁻¹ : ℝ) : ℂ))).re = b * r + b / r := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul, hre2]; nlinarith
  set δ : ℝ := w₀.re / 2; have hδ : 0 < δ := half_pos hw₀
  have hbound : Integrable (fun r : ℝ ↦
      (a * (1 / r + r / δ ^ 2)) * (Real.exp (-(b * r + b / r)) / r))
      (volume.restrict (Ioi 0)) := by
    have h1 := integrableOn_pow_mul_exp_neg_add_inv_div hb hb 1
    have h2 : IntegrableOn (fun r : ℝ ↦ Real.exp (-(b * r + (b / 2) / r)) / r) (Ioi 0) := by
      simpa only [pow_zero, one_mul] using
        integrableOn_pow_mul_exp_neg_add_inv_div hb (half_pos hb) 0
    refine ((h2.const_mul (a * (2 / b))).add (h1.const_mul (a / δ ^ 2))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : Real.exp (-(b * r + b / r)) / r / r ≤
        (2 / b) * (Real.exp (-(b * r + (b / 2) / r)) / r) := by
      have h1' : (Real.exp (b / (2 * r)))⁻¹ / r ≤ 2 / b := by
        rw [div_le_div_iff₀ hr hb, inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * r)).mp
          (show b / (2 * r) ≤ Real.exp (b / (2 * r)) by
            linarith [Real.add_one_le_exp (b / (2 * r))])]
      have hsp : Real.exp (-(b * r + b / r)) =
          (Real.exp (b / (2 * r)))⁻¹ * Real.exp (-(b * r + (b / 2) / r)) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hsp, show (Real.exp (b / (2 * r)))⁻¹ * Real.exp (-(b * r + (b / 2) / r)) / r / r =
          ((Real.exp (b / (2 * r)))⁻¹ / r) * (Real.exp (-(b * r + (b / 2) / r)) / r) by ring]
      gcongr
    rw [show a * (1 / r + r / δ ^ 2) * (Real.exp (-(b * r + b / r)) / r) =
        a * (Real.exp (-(b * r + b / r)) / r / r) +
          (a / δ ^ 2) * (r ^ 1 * (Real.exp (-(b * r + b / r)) / r)) by ring]
    dsimp only [Pi.add_apply]; rw [mul_assoc a]; gcongr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (r : ℝ) ↦
      Complex.exp (-((a : ℂ) * (w / r + r / w) + (b : ℂ) * (r + r⁻¹))) / r)
    (F' := fun w (r : ℝ) ↦ -(a : ℂ) * ((r : ℂ)⁻¹ - (r : ℂ) / w ^ 2) *
      (Complex.exp (-((a : ℂ) * (w / r + r / w) + (b : ℂ) * (r + r⁻¹))) / r))
    (Metric.ball_mem_nhds w₀ hδ)
    (.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (h0.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by
        rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hL_re hw₀ hr)) hr.le))
    (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) w hw ↦ ?_) hbound
    ((ae_restrict_mem measurableSet_Ioi).mono fun r _ w hw ↦ ?_)).2.differentiableAt
    |>.differentiableWithinAt
  · obtain ⟨_, hnorm_ge, hwpos, _⟩ := re_ge_half_of_mem_ball hw₀ hw
    have hfac : ‖(r : ℂ)⁻¹ - (r : ℂ) / w ^ 2‖ ≤ 1 / r + r / δ ^ 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, one_div]
        gcongr)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le,
      norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hr.le]
    gcongr; exact hL_re hwpos hr
  · have hwne := (re_ge_half_of_mem_ball hw₀ hw).2.2.2
    have hd1 : HasDerivAt (fun z : ℂ ↦ z / (r : ℂ) + (r : ℂ) / z)
        ((r : ℂ)⁻¹ - (r : ℂ) / w ^ 2) w := by
      simpa [one_div, div_eq_mul_inv, neg_div, sub_eq_add_neg] using
        ((hasDerivAt_id w).div_const (r : ℂ)).fun_add
          ((hasDerivAt_inv hwne).const_mul (r : ℂ))
    have hd2 : HasDerivAt (fun z : ℂ ↦ -((a : ℂ) * (z / (r : ℂ) + (r : ℂ) / z) +
        (b : ℂ) * ((r : ℂ) + ((r⁻¹ : ℝ) : ℂ))))
        (-(a : ℂ) * ((r : ℂ)⁻¹ - (r : ℂ) / w ^ 2)) w := by
      simpa [neg_mul] using ((hd1.const_mul (a : ℂ)).add_const
        ((b : ℂ) * ((r : ℂ) + ((r⁻¹ : ℝ) : ℂ)))).fun_neg
    exact ((hd2.cexp).div_const (r : ℂ)).congr_deriv (by ring)

/-- Complex-analytic extension of the hyperbolic Bessel Laplace representation to the open
right half-plane `{v : ℂ | 0 < v.re}`. -/
theorem integral_cexp_neg_hyperbolic_div_eq_integral_hyperbolicBesselMeasure
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v : ℂ} (hv : 0 < v.re) :
    ∫ r in Ioi (0 : ℝ),
        Complex.exp (-((a : ℂ) * (v / r + r / v) + (b : ℂ) * (r + r⁻¹))) / r =
      ∫ t : ℝ≥0,
        Complex.exp (-((t : ℝ) : ℂ) * (v + v⁻¹)) ∂hyperbolicBesselMeasure a b := by
  have : IsFiniteMeasure (hyperbolicBesselMeasure a b) :=
    isFiniteMeasure_hyperbolicBesselMeasure ha hb
  have h0 : IntegrableOn (fun r : ℝ ↦ Real.exp (-(b * r + b / r)) / r) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrableOn_pow_mul_exp_neg_add_inv_div hb hb 0
  have hR : DifferentiableOn ℂ (fun w : ℂ ↦ ∫ t : ℝ≥0,
      Complex.exp (-((t : ℝ) : ℂ) * (w + w⁻¹)) ∂hyperbolicBesselMeasure a b)
      {z : ℂ | 0 < z.re} := fun w₀ hw₀ ↦ by
    set δ : ℝ := w₀.re / 2; have hδ : 0 < δ := half_pos hw₀
    have hmom1 : Integrable (fun t : ℝ≥0 ↦ (t : ℝ)) (hyperbolicBesselMeasure a b) := by
      simpa only [pow_one] using integrable_pow_hyperbolicBesselMeasure ha hb 1
    have hexp_le : ∀ {w : ℂ} (_ : 0 < w.re) (t : ℝ≥0),
        ‖Complex.exp (-((t : ℝ) : ℂ) * (w + w⁻¹))‖ ≤ 1 := fun {w} hw t ↦ by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr (by rintro rfl; simp at hw)
      have hre : 0 < (w + w⁻¹).re := by rw [Complex.add_re, Complex.inv_re]; positivity
      rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]; nlinarith [t.coe_nonneg]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w (t : ℝ≥0) ↦ Complex.exp (-((t : ℝ) : ℂ) * (w + w⁻¹)))
      (F' := fun w (t : ℝ≥0) ↦ -((t : ℝ) : ℂ) * (1 - w⁻¹ ^ 2) *
        Complex.exp (-((t : ℝ) : ℂ) * (w + w⁻¹)))
      (Metric.ball_mem_nhds w₀ hδ) (.of_forall fun _ ↦ by fun_prop)
      ((integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ (hexp_le hw₀))) (by fun_prop)
      (ae_of_all _ fun t w hw ↦ ?_) (hmom1.const_mul (1 + δ⁻¹ ^ 2))
      (ae_of_all _ fun t w hw ↦ ?_)).2.differentiableAt.differentiableWithinAt
    · obtain ⟨_, hnorm_ge, hwpos, _⟩ := re_ge_half_of_mem_ball hw₀ hw
      have hfac : ‖1 - w⁻¹ ^ 2‖ ≤ 1 + δ⁻¹ ^ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one, norm_pow, norm_inv]; gcongr)
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg]
      calc (t : ℝ) * ‖1 - w⁻¹ ^ 2‖ * ‖Complex.exp (-((t : ℝ) : ℂ) * (w + w⁻¹))‖
          ≤ (t : ℝ) * (1 + δ⁻¹ ^ 2) * 1 := by gcongr; exact hexp_le hwpos t
        _ = (1 + δ⁻¹ ^ 2) * (t : ℝ) := by ring
    · have hwne := (re_ge_half_of_mem_ball hw₀ hw).2.2.2
      have hd1 : HasDerivAt (fun z : ℂ ↦ z + z⁻¹) (1 - w⁻¹ ^ 2) w := by
        simpa [sub_eq_add_neg, inv_pow] using (hasDerivAt_id w).fun_add (hasDerivAt_inv hwne)
      exact ((hd1.const_mul (-((t : ℝ) : ℂ))).cexp).congr_deriv (by ring)
  refine eqOn_re_pos_of_ofReal_pos_eq
    (differentiableOn_integral_cexp_neg_hyperbolic_div ha hb) hR (fun x hx ↦ ?_) hv
  have hIntL : IntegrableOn
      (fun r : ℝ ↦ Real.exp (-(a * (x / r + r / x) + b * (r + r⁻¹))) / r) (Ioi 0) :=
    h0.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hr.le
        have h2 : b * (r + r⁻¹) = b * r + b / r := by rw [div_eq_mul_inv]; ring
        linarith [show 0 ≤ a * (x / r + r / x) by positivity])
  have hLreal : ∫ r in Ioi (0 : ℝ),
      Complex.exp (-((a : ℂ) * ((x : ℂ) / r + r / x) + (b : ℂ) * (r + r⁻¹))) / r =
      ((∫ r in Ioi (0 : ℝ),
        Real.exp (-(a * (x / r + r / x) + b * (r + r⁻¹))) / r : ℝ) : ℂ) := by
    rw [← integral_ofReal_Ioi hIntL]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      simp only [Complex.ofReal_div, Complex.ofReal_exp]; push_cast; rfl
  have hRreal : ∫ t : ℝ≥0, Complex.exp (-((t : ℝ) : ℂ) * ((x : ℂ) + (x : ℂ)⁻¹))
      ∂hyperbolicBesselMeasure a b = ((∫ t : ℝ≥0,
        Real.exp (-((x + x⁻¹) * (t : ℝ))) ∂hyperbolicBesselMeasure a b : ℝ) : ℂ) := by
    have hInt : Integrable (fun t : ℝ≥0 ↦ Real.exp (-((x + x⁻¹) * (t : ℝ))))
        (hyperbolicBesselMeasure a b) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, inv_pos.mpr hx]))
    change _ = Complex.ofRealCLM _; rw [← Complex.ofRealCLM.integral_comp_comm hInt]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_exp]; push_cast; congr 2; ring)
  have hlap := (representsLaplace_hyperbolicBesselMeasure ha hb).eq_laplaceTransform
    (by positivity : 0 ≤ x + x⁻¹)
  rw [laplaceTransform_apply] at hlap
  rw [hLreal, hRreal, integral_exp_neg_hyperbolic_div ha hb hx, hlap]

/-! ### Sector-analytic Strong-HCM to Thorin–Bernstein theorem -/

/-- Circular-sector Cauchy rotation for holomorphic `h` with vanishing arc majorant `B`. -/
private lemma integral_ray_rotate_eq {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {θ₁ θ₂ : ℝ}
    (hsec : ∀ r : ℝ, 0 < r → ∀ y ∈ [[θ₁, θ₂]],
      (r : ℂ) * Complex.exp (y * I) ∈ U)
    (hh : DifferentiableOn ℂ h U)
    (hint₁ : IntegrableOn (fun r : ℝ ↦ h ((r : ℂ) * Complex.exp (θ₁ * I))) (Ioi 0))
    (hint₂ : IntegrableOn (fun r : ℝ ↦ h ((r : ℂ) * Complex.exp (θ₂ * I))) (Ioi 0))
    {B : ℝ → ℝ}
    (hB : ∀ r : ℝ, 0 < r → ∀ y ∈ [[θ₁, θ₂]],
      r * ‖h ((r : ℂ) * Complex.exp (y * I))‖ ≤ B r)
    (hB0 : Tendsto B (𝓝[>] 0) (𝓝 0)) (hBtop : Tendsto B atTop (𝓝 0)) :
    Complex.exp (θ₁ * I) * ∫ r in Ioi (0 : ℝ), h ((r : ℂ) * Complex.exp (θ₁ * I)) =
      Complex.exp (θ₂ * I) *
        ∫ r in Ioi (0 : ℝ), h ((r : ℂ) * Complex.exp (θ₂ * I)) := by
  let H : ℂ → ℂ := fun ζ ↦ Complex.exp ζ * h (Complex.exp ζ)
  have hrect (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
      Complex.exp (θ₁ * I) * (∫ r in r₁..r₂, h ((r : ℂ) * Complex.exp (θ₁ * I))) -
        Complex.exp (θ₂ * I) * (∫ r in r₁..r₂, h ((r : ℂ) * Complex.exp (θ₂ * I))) =
        I * (∫ y in θ₁..θ₂, H (Real.log r₁ + y * I)) -
          I * (∫ y in θ₁..θ₂, H (Real.log r₂ + y * I)) := by
    have hHdiff : DifferentiableOn ℂ H
        (Complex.Rectangle ⟨Real.log r₁, θ₁⟩ ⟨Real.log r₂, θ₂⟩) := fun ζ hζ ↦ by
      have hexp : Complex.exp ζ = (Real.exp ζ.re : ℂ) * Complex.exp (ζ.im * I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      have hmem : Complex.exp ζ ∈ U := by
        rw [hexp]; exact hsec (Real.exp ζ.re) (Real.exp_pos _) ζ.im hζ.2
      exact (Complex.differentiableAt_exp.mul ((hh.differentiableAt (hU.mem_nhds hmem)).comp ζ
        Complex.differentiableAt_exp)).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      H ⟨Real.log r₁, θ₁⟩ ⟨Real.log r₂, θ₂⟩ hHdiff
    have hhoriz (θ : ℝ) (hθ : θ ∈ [[θ₁, θ₂]]) :
        ∫ x in Real.log r₁..Real.log r₂, H (x + θ * I) =
          Complex.exp (θ * I) * ∫ r in r₁..r₂, h ((r : ℂ) * Complex.exp (θ * I)) := by
      have hgcont : ContinuousOn (fun r : ℝ ↦ h ((r : ℂ) * Complex.exp (θ * I)))
          (Real.exp '' [[Real.log r₁, Real.log r₂]]) :=
        hh.continuousOn.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          (by rintro _ ⟨t, -, rfl⟩; exact hsec (Real.exp t) (Real.exp_pos t) θ hθ)
      have hcov := intervalIntegral.integral_deriv_smul_comp'
        (f := Real.exp) (f' := Real.exp) (g := fun r : ℝ ↦ h ((r : ℂ) * Complex.exp (θ * I)))
        (fun t _ ↦ Real.hasDerivAt_exp t) Real.continuous_exp.continuousOn hgcont
      rw [Real.exp_log hr₁, Real.exp_log hr₂] at hcov
      rw [← hcov, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [H, Function.comp_apply, Complex.real_smul, Complex.exp_add, Complex.ofReal_exp]
        ring
    dsimp only at hcauchy
    rw [hhoriz θ₁ Set.left_mem_uIcc, hhoriz θ₂ Set.right_mem_uIcc] at hcauchy
    linear_combination hcauchy
  have harc (r : ℝ) (hr : 0 < r) :
      ‖I * ∫ y in θ₁..θ₂, H (Real.log r + y * I)‖ ≤ |θ₂ - θ₁| * B r := by
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const (C := B r)
      (a := θ₁) (b := θ₂) (f := fun y : ℝ ↦ H (Real.log r + y * I)) (fun y hy ↦ by
        have hexp : Complex.exp ((Real.log r : ℂ) + y * I) = (r : ℂ) * Complex.exp (y * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
        simp only [H, hexp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hB r hr y (Set.uIoc_subset_uIcc hy))
  have hlim (g : ℝ → ℂ) (hg : IntegrableOn g (Ioi 0)) :
      Tendsto (fun n : ℕ ↦ ∫ r in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), g r) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), g r)) := by
    let s : ℕ → Set ℝ := fun n ↦ Ioc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)
    have hmono : Monotone s := fun m n hmn x hx ↦
      ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) (by gcongr)) hx.1, hx.2.trans (by gcongr)⟩
    have hunion : (⋃ n : ℕ, s n) = Ioi (0 : ℝ) := by
      ext r; simp only [mem_iUnion, mem_Ioc, mem_Ioi, s]
      refine ⟨fun ⟨n, h1, _⟩ ↦ lt_trans (inv_pos.mpr (by positivity)) h1, fun hr ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hr
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge r
      rw [one_div] at hN₁
      exact ⟨max N₁ N₂,
        (inv_anti₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_left N₁ N₂) 1)).trans_lt hN₁,
        hN₂.trans (le_trans (Nat.cast_le.mpr (le_max_right N₁ N₂)) (by linarith))⟩
    have ht := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc) hmono (by rwa [hunion])
    rw [hunion] at ht
    exact ht.congr fun n ↦ (intervalIntegral.integral_of_le ((inv_le_one_of_one_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))).symm
  have h1 := ((hlim _ hint₁).const_mul (Complex.exp (θ₁ * I))).sub
    ((hlim _ hint₂).const_mul (Complex.exp (θ₂ * I)))
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)⟩
  have ht1 := squeeze_zero_norm (fun n : ℕ ↦ harc (((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity)))
    (by simpa using (hB0.comp hinv_tend).const_mul |θ₂ - θ₁|)
  have ht2 := squeeze_zero_norm (fun n : ℕ ↦ harc ((n : ℝ) + 1) (by positivity))
    (by
      simpa using (hBtop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul |θ₂ - θ₁|)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (h1.congr fun n ↦ hrect _ _ (by positivity) (by positivity)) (by simpa using ht1.sub ht2))

/-- Open right half-plane convexity on arcs of length `< π`. -/
private lemma re_mul_cexp_pos_of_mem_uIcc {z : ℂ} {θ₁ θ₂ y : ℝ}
    (hθ₁ : |θ₁| < Real.pi / 2) (hθ₂ : |θ₂| < Real.pi / 2)
    (h1 : 0 < (z * Complex.exp (θ₁ * I)).re) (h2 : 0 < (z * Complex.exp (θ₂ * I)).re)
    (hy : y ∈ [[θ₁, θ₂]]) : 0 < (z * Complex.exp (y * I)).re := by
  have haux : ∀ {a b : ℝ}, |a| < Real.pi / 2 → |b| < Real.pi / 2 → a ≤ y → y ≤ b →
      0 < (z * Complex.exp (a * I)).re → 0 < (z * Complex.exp (b * I)).re →
      0 < (z * Complex.exp (y * I)).re := fun {a b} ha hb hay hyb hra hrb ↦ by
    rcases hay.eq_or_lt with rfl | hay'; · exact hra
    rcases hyb.eq_or_lt with rfl | hyb'; · exact hrb
    have hlt : b - a < Real.pi := by linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]
    have hsab : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
    have hs1 : 0 < Real.sin (b - y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (y - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have htrig : ((Real.sin (b - a) : ℝ) : ℂ) * Complex.exp (y * I) =
        ((Real.sin (b - y) : ℝ) : ℂ) * Complex.exp (a * I) +
          ((Real.sin (y - a) : ℝ) : ℂ) * Complex.exp (b * I) := by
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub] <;> ring
    have hre := congrArg Complex.re (congrArg (z * ·) htrig)
    rw [mul_left_comm, Complex.re_ofReal_mul, mul_add, Complex.add_re,
      mul_left_comm, Complex.re_ofReal_mul, mul_left_comm, Complex.re_ofReal_mul] at hre
    nlinarith
  rcases le_total θ₁ θ₂ with hle | hle
  · rw [Set.uIcc_of_le hle] at hy; exact haux hθ₁ hθ₂ hy.1 hy.2 h1 h2
  · rw [Set.uIcc_of_ge hle] at hy; exact haux hθ₂ hθ₁ hy.1 hy.2 h2 h1

/-- Hyperbolic change of variables `(ξ, η) = (u * v, u / v)` on `(0, ∞) × (0, ∞)`. -/
private lemma integral_hyperbolic_change_of_vars {f₁ f₂ : ℝ → ℂ}
    (hf₁ : IntegrableOn f₁ (Ioi 0)) (hf₂ : IntegrableOn f₂ (Ioi 0)) :
    IntegrableOn (fun u : ℝ ↦ ∫ v in Ioi (0 : ℝ),
        ((2 * u / v : ℝ) : ℂ) * (f₁ (u * v) * f₂ (u / v))) (Ioi 0) ∧
    (∫ ξ in Ioi (0 : ℝ), f₁ ξ) * (∫ η in Ioi (0 : ℝ), f₂ η) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        ((2 * u / v : ℝ) : ℂ) * (f₁ (u * v) * f₂ (u / v)) := by
  let g₁ : ℝ → ℂ := fun s ↦ Real.exp s • f₁ (Real.exp s)
  let g₂ : ℝ → ℂ := fun t ↦ Real.exp t • f₂ (Real.exp t)
  have hg₁ : Integrable g₁ := (integrable_comp_exp f₁).mpr hf₁
  have hg₂ : Integrable g₂ := (integrable_comp_exp f₂).mpr hf₂
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofLinearMap
      ((LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod
        (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ))
      (((1 / 2 : ℝ) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)).prod
        ((1 / 2 : ℝ) • (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)))
      (by ext <;> simp <;> ring) (by ext <;> simp <;> ring)
  have hL_det : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) = (-2 : ℝ) := by
    have hmat : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) =
          Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
          Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hmat, Matrix.det_fin_two]
    norm_num
  let eL : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let K : ℝ × ℝ → ℂ := fun p ↦ (2 : ℝ) • (g₁ (p.1 + p.2) * g₂ (p.1 - p.2))
  have hL_map : Measure.map eL (volume.prod volume) =
      (2 : ℝ≥0∞)⁻¹ • (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]; infer_instance
    change Measure.map (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (volume : Measure (ℝ × ℝ)) = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hL_det]; norm_num), hL_det,
      abs_inv, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  have hK_int : Integrable K (volume.prod volume) :=
    ((integrable_map_equiv eL (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2)).mp (by
      rw [hL_map]; exact (hg₁.mul_prod hg₂).smul_measure (by simp))).smul (2 : ℝ)
  have hK_eq_prod : ∫ p : ℝ × ℝ, K p ∂(volume.prod volume) =
      (∫ s : ℝ, g₁ s) * (∫ t : ℝ, g₂ t) := by
    have hmap :=
      integral_map_equiv eL (μ := volume.prod volume) (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2)
    rw [hL_map, integral_smul_measure] at hmap
    have h2 : ∫ p : ℝ × ℝ, (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) (eL p) ∂(volume.prod volume) =
        (2 : ℝ)⁻¹ • ∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.2 ∂(volume.prod volume) := by
      simpa [ENNReal.toReal_inv, ENNReal.toReal_ofNat] using hmap.symm
    change ∫ p : ℝ × ℝ, (2 : ℝ) • ((fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) (eL p))
        ∂(volume.prod volume) = _
    rw [integral_smul (2 : ℝ) _, h2, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul,
      MeasureTheory.integral_prod_mul]
  have hinner (x : ℝ) : ∫ y : ℝ, K (x, y) = Real.exp x • ∫ v in Ioi (0 : ℝ),
      ((2 * Real.exp x / v : ℝ) : ℂ) * (f₁ (Real.exp x * v) * f₂ (Real.exp x / v)) := by
    rw [← integral_comp_exp (fun v : ℝ ↦
        ((2 * Real.exp x / v : ℝ) : ℂ) * (f₁ (Real.exp x * v) * f₂ (Real.exp x / v))),
      ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [K, g₁, g₂, Complex.real_smul, Real.exp_add, Real.exp_sub]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'])
  refine ⟨by rw [← integrable_comp_exp]; exact hK_int.integral_prod_left.congr (ae_of_all _ hinner),
    ?_⟩
  rw [← integral_comp_exp f₁, ← integral_comp_exp f₂, ← hK_eq_prod, integral_prod _ hK_int]
  simp_rw [hinner]
  exact integral_comp_exp (fun u : ℝ ↦ ∫ v in Ioi (0 : ℝ),
    ((2 * u / v : ℝ) : ℂ) * (f₁ (u * v) * f₂ (u / v)))

/-- Contour rotation of the inner hyperbolic integral for `0 < A.re`. -/
private lemma integral_cexp_neg_hyperbolic_inner (a : ℂ) {A : ℂ} (hA : 0 < A.re) :
    ∫ v in Ioi (0 : ℝ), a * Complex.exp (-(A * v + conj A * (v : ℂ)⁻¹)) =
      (a * conj A / (‖A‖ : ℂ)) *
        ((∫ τ in Ioi (0 : ℝ), Real.exp (-(‖A‖ * (τ + τ⁻¹))) : ℝ) : ℂ) := by
  have hR : 0 < ‖A‖ := norm_pos_iff.mpr (by rintro rfl; simp at hA)
  set γ : ℝ := A.arg
  have hγ : |γ| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hA)
  have hA_pol : A = (‖A‖ : ℂ) * Complex.exp (γ * I) := (Complex.norm_mul_exp_arg_mul_I A).symm
  have hconjA_pol : conj A = (‖A‖ : ℂ) * Complex.exp (-(γ : ℂ) * I) := by
    simpa [neg_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      using congrArg (starRingEnd ℂ) hA_pol
  have hmul_pol (r y : ℝ) :
      A * ((r : ℂ) * Complex.exp (y * I)) =
        (‖A‖ * r : ℝ) * Complex.exp ((γ + y : ℝ) * I) ∧
      conj A * ((r : ℂ) * Complex.exp (y * I))⁻¹ =
        (‖A‖ * r⁻¹ : ℝ) * Complex.exp ((-(γ + y) : ℝ) * I) := by
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hA_pol]
      rw [mul_assoc (‖A‖ : ℂ), mul_left_comm (Complex.exp _), ← mul_assoc (‖A‖ : ℂ),
        ← Complex.exp_add]; push_cast; congr 2; ring
    · conv_lhs => rw [hconjA_pol, mul_inv, ← Complex.exp_neg]
      rw [mul_assoc (‖A‖ : ℂ), mul_left_comm (Complex.exp _), ← mul_assoc (‖A‖ : ℂ),
        ← Complex.exp_add]; push_cast; congr 2; ring
  have hre_bound : ∀ {r y : ℝ}, 0 < r → y ∈ [[(0 : ℝ), -γ]] →
      (-(A * ((r : ℂ) * Complex.exp (y * I)) +
        conj A * ((r : ℂ) * Complex.exp (y * I))⁻¹)).re ≤ -(A.re * (r + r⁻¹)) := by
    intro r y hr hy
    have hle : |γ + y| ≤ |γ| := by
      rcases le_total 0 (-γ) with h0 | h0
      · rw [Set.uIcc_of_le h0] at hy
        rw [abs_of_nonpos (by linarith [hy.1, hy.2]), abs_of_nonpos (by linarith)]; linarith [hy.1]
      · rw [Set.uIcc_of_ge h0] at hy
        rw [abs_of_nonneg (by linarith [hy.1, hy.2]), abs_of_nonneg (by linarith)]; linarith [hy.2]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (hγ.le.trans (by linarith [Real.pi_pos])) hle
    rw [Real.cos_abs, Real.cos_abs] at hcos
    have hge : A.re ≤ ‖A‖ * Real.cos (γ + y) :=
      (Complex.norm_mul_cos_arg A).symm.trans_le (mul_le_mul_of_nonneg_left hcos hR.le)
    rw [(hmul_pol r y).1, (hmul_pol r y).2, Complex.neg_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]; nlinarith [inv_pos.mpr hr]
  have hray_int (θ : ℝ) (hθ : θ ∈ [[(0 : ℝ), -γ]]) : IntegrableOn (fun r : ℝ ↦
      a * Complex.exp (-(A * ((r : ℂ) * Complex.exp (θ * I)) +
        conj A * ((r : ℂ) * Complex.exp (θ * I))⁻¹))) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_hyperbolic hA).const_mul ‖a‖).mono' (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hre_bound hr hθ)) (norm_nonneg a))
  have hrot := integral_ray_rotate_eq (U := {w : ℂ | 0 < w.re})
    (isOpen_lt continuous_const Complex.continuous_re) (θ₁ := 0) (θ₂ := -γ)
    (h := fun w : ℂ ↦ a * Complex.exp (-(A * w + conj A * w⁻¹)))
    (fun r hr y hy ↦ by
      have hy_lt : |y| < Real.pi / 2 := by
        rcases le_total 0 (-γ) with h0 | h0
        · rw [Set.uIcc_of_le h0] at hy; rw [abs_of_nonneg hy.1]; linarith [(abs_lt.mp hγ).1, hy.2]
        · rw [Set.uIcc_of_ge h0] at hy; rw [abs_of_nonpos hy.2]; linarith [(abs_lt.mp hγ).2, hy.1]
      change 0 < ((r : ℂ) * Complex.exp (y * I)).re
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos hr (Real.cos_pos_of_mem_Ioo (abs_lt.mp hy_lt)))
    (fun w hw ↦ (DifferentiableAt.const_mul (DifferentiableAt.cexp (DifferentiableAt.neg
      ((differentiableAt_id.const_mul A).add ((differentiableAt_inv
        (by rintro rfl; simp at hw)).const_mul (conj A))))) a).differentiableWithinAt)
    (hray_int 0 Set.left_mem_uIcc) (hray_int (-γ) Set.right_mem_uIcc)
    (B := fun r : ℝ ↦ ‖a‖ * (r * Real.exp (-(A.re * (r + r⁻¹)))))
    (fun r hr y hy ↦ by
      rw [norm_mul, Complex.norm_exp]
      linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hre_bound hr hy))
        (mul_nonneg hr.le (norm_nonneg a))])
    (by
      simpa using (squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right hr.le
          (Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hr])))
        (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul ‖a‖)
    (by
      have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hdom : Tendsto (fun r : ℝ ↦ r * Real.exp (-(A.re * r))) atTop (𝓝 0) := by
        simpa [mul_zero] using ((h1.comp (tendsto_id.const_mul_atTop hA)).const_mul A.re⁻¹).congr
          fun r ↦ by simp only [Function.comp_apply, id_eq]; field_simp [hA.ne']
      simpa using (squeeze_zero_norm' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [inv_pos.mpr hr])) hr.le) hdom).const_mul ‖a‖)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] at hrot
  rw [hrot, integral_const_mul]
  have hRHS_eq : ∫ τ in Ioi (0 : ℝ),
      Complex.exp (-(A * ((τ : ℂ) * Complex.exp ((-γ : ℝ) * I)) +
        conj A * ((τ : ℂ) * Complex.exp ((-γ : ℝ) * I))⁻¹)) =
      ((∫ τ in Ioi (0 : ℝ), Real.exp (-(‖A‖ * (τ + τ⁻¹))) : ℝ) : ℂ) := by
    rw [← integral_ofReal_Ioi (integrableOn_exp_neg_mul_hyperbolic hR)]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    simp only [Complex.ofReal_exp, (hmul_pol τ (-γ)).1, (hmul_pol τ (-γ)).2, add_neg_cancel,
      neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    push_cast; congr 1; ring
  have hphase : Complex.exp ((-γ : ℝ) * I) = conj A / (‖A‖ : ℂ) := by
    rw [hconjA_pol, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
    push_cast; simp [neg_mul]
  rw [hRHS_eq, hphase]; ring

/-- Rotated-ray Laplace transform of `F` along angle `-ψ`. -/
private def sectorLaplaceRay (F : ℂ → ℂ) (ψ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(ψ : ℂ) * I) *
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * Complex.exp (-(ψ : ℂ) * I)) * (ξ : ℂ)) *
      F (Complex.exp (-(ψ : ℂ) * I) * (ξ : ℂ))

/-- Slit-plane analytic continuation of the Laplace transform via half-argument ray rotation. -/
private def sectorLaplaceSlit (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  sectorLaplaceRay F (z.arg / 2) z

/-- Uniform radial majorant for `F` on closed sub-sectors `|y| ≤ |ψ| < π / 2`. -/
private lemma exists_sector_ray_majorant {F : ℂ → ℂ}
    (hM : ∀ ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → Real.cos ψ₀ * ‖w‖ ≤ w.re → ‖F w‖ ≤ M ‖w‖)
    {ψ : ℝ} (hψ : |ψ| < Real.pi / 2) :
    ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ {y : ℝ}, |y| ≤ |ψ| → ∀ {r : ℝ}, 0 < r →
        ‖F ((r : ℂ) * Complex.exp (y * I))‖ ≤ M r := by
  set ψ₀ : ℝ := max |ψ| (Real.pi / 4)
  have hψ₀ : ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨lt_of_lt_of_le (by positivity)
    (le_max_right _ _), max_lt hψ (by linarith [Real.pi_pos])⟩
  obtain ⟨M, hMnn, hMint, hM0, hMtop, hMle⟩ := hM ψ₀ hψ₀
  refine ⟨M, hMnn, hMint, hM0, hMtop, fun {y} hy {r} hr ↦ ?_⟩
  have hnorm : ‖(r : ℂ) * Complex.exp (y * I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcos : Real.cos ψ₀ ≤ Real.cos y := by
    rw [← Real.cos_abs y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y)
      (hψ₀.2.le.trans (by linarith [Real.pi_pos])) (hy.trans (le_max_left _ _))
  have hre : Real.cos ψ₀ * ‖(r : ℂ) * Complex.exp (y * I)‖ ≤
      ((r : ℂ) * Complex.exp (y * I)).re := by
    rw [hnorm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
    exact mul_le_mul_of_nonneg_left hcos hr.le
  have hle := hMle _
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)) hre
  rwa [hnorm] at hle

/-- Continuity of `r ↦ F (r * exp (θ * I))` on `(0, ∞)` when `|θ| < π / 2`. -/
private lemma continuousOn_sector_ray {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.re}) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    ContinuousOn (fun r : ℝ ↦ F ((r : ℂ) * Complex.exp (θ * I))) (Ioi 0) :=
  hF_holo.continuousOn.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    fun r (hr : 0 < r) ↦ by
      change 0 < ((r : ℂ) * Complex.exp (θ * I)).re
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos hr (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))

/-- Integrability of `r ↦ exp(-c r) F(r e^{iθ})` on `(0, ∞)` when `0 < c.re` and `|θ| < π / 2`. -/
private lemma integrableOn_cexp_mul_sector_ray {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hM : ∀ ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → Real.cos ψ₀ * ‖w‖ ≤ w.re → ‖F w‖ ≤ M ‖w‖)
    {c : ℂ} {θ : ℝ} (hc : 0 < c.re) (hθ : |θ| < Real.pi / 2) :
    IntegrableOn (fun r : ℝ ↦
      Complex.exp (-c * (r : ℂ)) * F ((r : ℂ) * Complex.exp (θ * I))) (Ioi 0) := by
  obtain ⟨M, hMnn, hMint, -, -, hMle⟩ := exists_sector_ray_majorant hM hθ
  refine hMint.mono'
    ((ContinuousOn.mul (by fun_prop) (continuousOn_sector_ray hF_holo hθ)).aestronglyMeasurable
      measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  calc Real.exp (-c.re * r) * ‖F ((r : ℂ) * Complex.exp (θ * I))‖
      ≤ 1 * M r := mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
        (hMle le_rfl hr) (norm_nonneg _) zero_le_one
    _ ≤ (1 + r) * M r := by nlinarith [hMnn r hr]

/-- Complex differentiation under the integral sign for `sectorLaplaceRay F ψ`. -/
private lemma hasDerivAt_sectorLaplaceRay {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hM : ∀ ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → Real.cos ψ₀ * ‖w‖ ≤ w.re → ‖F w‖ ≤ M ‖w‖)
    {ψ : ℝ} {z₀ : ℂ} (hψ : |ψ| < Real.pi / 2)
    (hz₀ : 0 < (z₀ * Complex.exp (-(ψ : ℂ) * I)).re) :
    HasDerivAt (sectorLaplaceRay F ψ) (-Complex.exp (-(2 * ψ : ℝ) * I) *
      ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
        Complex.exp (-(z₀ * Complex.exp (-(ψ : ℂ) * I)) * (ξ : ℂ)) *
        F (Complex.exp (-(ψ : ℂ) * I) * (ξ : ℂ))) z₀ := by
  obtain ⟨M, hMnn, hMint, -, -, hMle⟩ := exists_sector_ray_majorant hM hψ
  set eψ : ℂ := Complex.exp (-(ψ : ℂ) * I)
  have heψ_eq : eψ = Complex.exp ((-ψ : ℝ) * I) := by simp [eψ, neg_mul]
  have heψ_norm : ‖eψ‖ = 1 := by rw [heψ_eq]; exact Complex.norm_exp_ofReal_mul_I (-ψ)
  have hnegψ : |-ψ| < Real.pi / 2 := by rwa [abs_neg]
  have hFc : ContinuousOn (fun ξ : ℝ ↦ F (eψ * (ξ : ℂ))) (Ioi 0) :=
    (continuousOn_sector_ray hF_holo hnegψ).congr fun ξ _ ↦ by dsimp only; rw [heψ_eq, mul_comm]
  have hI0 : IntegrableOn (fun ξ : ℝ ↦
      Complex.exp (-(z₀ * eψ) * (ξ : ℂ)) * F (eψ * (ξ : ℂ))) (Ioi 0) :=
    (integrableOn_cexp_mul_sector_ray hF_holo hM hz₀ hnegψ).congr_fun
      (fun ξ _ ↦ by dsimp only; rw [heψ_eq, mul_comm (ξ : ℂ)]) measurableSet_Ioi
  set δ : ℝ := (z₀ * eψ).re / 2
  have hball_re : ∀ w ∈ Metric.ball z₀ δ, 0 < (w * eψ).re := fun w hw ↦ by
    have hdist : ‖w * eψ - z₀ * eψ‖ < δ := by
      rw [← sub_mul, norm_mul, heψ_norm, mul_one]
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre : |(w * eψ).re - (z₀ * eψ).re| ≤ ‖w * eψ - z₀ * eψ‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w * eψ - z₀ * eψ)
    have hsub := (abs_le.mp (hre.trans hdist.le)).1; dsimp [δ] at hsub; linarith
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (ξ : ℝ) ↦ Complex.exp (-(w * eψ) * (ξ : ℂ)) * F (eψ * (ξ : ℂ)))
    (F' := fun w (ξ : ℝ) ↦ -(eψ * (ξ : ℂ)) * Complex.exp (-(w * eψ) * (ξ : ℂ)) *
      F (eψ * (ξ : ℂ)))
    (Metric.ball_mem_nhds z₀ (half_pos hz₀))
    (.of_forall fun _ ↦ (ContinuousOn.mul (by fun_prop) hFc).aestronglyMeasurable
      measurableSet_Ioi)
    hI0 ((ContinuousOn.mul (ContinuousOn.mul (by fun_prop) (by fun_prop))
      hFc).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun ξ (hξ : 0 < ξ) w hw ↦ by
      rw [norm_mul, norm_mul, norm_neg, norm_mul, heψ_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hξ.le, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      have hre := hball_re w hw
      have hFl : ‖F (eψ * (ξ : ℂ))‖ ≤ M ξ := by
        rw [mul_comm, heψ_eq]; exact hMle (by simp) hξ
      calc ξ * Real.exp (-(w * eψ).re * ξ) * ‖F (eψ * (ξ : ℂ))‖
          ≤ ξ * 1 * M ξ := by gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
        _ ≤ (1 + ξ) * M ξ := by nlinarith [hMnn ξ hξ])
    hMint
    ((ae_restrict_mem measurableSet_Ioi).mono fun ξ _ w _ ↦ by
      have hd1 : HasDerivAt (fun z : ℂ ↦ -(z * eψ) * (ξ : ℂ)) (-(eψ * (ξ : ℂ))) w := by
        simpa using (((hasDerivAt_id w).mul_const eψ).fun_neg).mul_const (ξ : ℂ)
      exact ((hd1.cexp).mul_const (F (eψ * (ξ : ℂ)))).congr_deriv (by ring))).2
  refine (hd_int.const_mul eψ).congr_deriv ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  have he2 : eψ * eψ = Complex.exp (-(2 * ψ : ℝ) * I) := by
    simp only [eψ, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [← he2]; ring

/-- Contour-rotation invariance `sectorLaplaceRay F ψ₁ z = sectorLaplaceRay F ψ₂ z`, yielding
`HasDerivAt` for `sectorLaplaceSlit F` throughout `slitPlane`. -/
private lemma hasDerivAt_sectorLaplaceSlit {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hM : ∀ ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → Real.cos ψ₀ * ‖w‖ ≤ w.re → ‖F w‖ ≤ M ‖w‖)
    {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    HasDerivAt (sectorLaplaceSlit F) (-Complex.exp (-(2 * (z₀.arg / 2) : ℝ) * I) *
      ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
        Complex.exp (-(z₀ * Complex.exp (-(z₀.arg / 2 : ℝ) * I)) * (ξ : ℂ)) *
        F (Complex.exp (-(z₀.arg / 2 : ℝ) * I) * (ξ : ℂ))) z₀ := by
  have hopen_rhp : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hray_re : ∀ {θ r : ℝ}, |θ| < Real.pi / 2 → 0 < r →
      0 < ((r : ℂ) * Complex.exp (θ * I)).re := fun hθ hr ↦ by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))
  have hΦ_rotate : ∀ {ψ₁ ψ₂ : ℝ} {z : ℂ}, |ψ₁| < Real.pi / 2 →
      |ψ₂| < Real.pi / 2 → 0 < (z * Complex.exp (-(ψ₁ : ℂ) * I)).re →
      0 < (z * Complex.exp (-(ψ₂ : ℂ) * I)).re →
      sectorLaplaceRay F ψ₁ z = sectorLaplaceRay F ψ₂ z := by
    intro ψ₁ ψ₂ z hψ₁ hψ₂ hz₁ hz₂
    set ψm : ℝ := max |ψ₁| |ψ₂|
    have hψm : |ψm| < Real.pi / 2 := by
      rw [abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]; exact max_lt hψ₁ hψ₂
    obtain ⟨M, _, _, hM0, hMtop, hMle⟩ := exists_sector_ray_majorant hM hψm
    have hy_le : ∀ y ∈ [[(-ψ₁ : ℝ), -ψ₂]], |y| ≤ |ψm| := fun y hy ↦ by
      rw [abs_of_nonneg (le_trans (abs_nonneg ψ₁) (le_max_left _ _))]
      have h1 : |-ψ₁| ≤ ψm := by rw [abs_neg]; exact le_max_left _ _
      have h2 : |-ψ₂| ≤ ψm := by rw [abs_neg]; exact le_max_right _ _
      rcases le_total (-ψ₁) (-ψ₂) with hle | hle
      · rw [Set.uIcc_of_le hle] at hy
        exact abs_le.mpr
          ⟨by linarith [(abs_le.mp h1).1, hy.1], by linarith [(abs_le.mp h2).2, hy.2]⟩
      · rw [Set.uIcc_of_ge hle] at hy
        exact abs_le.mpr
          ⟨by linarith [(abs_le.mp h2).1, hy.1], by linarith [(abs_le.mp h1).2, hy.2]⟩
    have hre_y : ∀ y ∈ [[(-ψ₁ : ℝ), -ψ₂]],
        0 < (z * Complex.exp (y * I)).re := fun y hy ↦
      re_mul_cexp_pos_of_mem_uIcc (by rwa [abs_neg]) (by rwa [abs_neg])
        (by simpa [neg_mul] using hz₁) (by simpa [neg_mul] using hz₂) hy
    have hri : ∀ θ ∈ [[(-ψ₁ : ℝ), -ψ₂]], IntegrableOn (fun r : ℝ ↦
        Complex.exp (-z * ((r : ℂ) * Complex.exp (θ * I))) *
          F ((r : ℂ) * Complex.exp (θ * I))) (Ioi 0) := fun θ hθ ↦
      (integrableOn_cexp_mul_sector_ray hF_holo hM (hre_y θ hθ)
        ((hy_le θ hθ).trans_lt hψm)).congr_fun
        (fun r _ ↦ by dsimp only; congr 2; ring) measurableSet_Ioi
    have hrot := integral_ray_rotate_eq (U := {w : ℂ | 0 < w.re}) hopen_rhp
      (θ₁ := -ψ₁) (θ₂ := -ψ₂) (h := fun w : ℂ ↦ Complex.exp (-z * w) * F w)
      (fun r hr y hy ↦ hray_re ((hy_le y hy).trans_lt hψm) hr)
      (fun w hw ↦ ((differentiableAt_id.const_mul (-z)).cexp.mul
        (hF_holo.differentiableAt (hopen_rhp.mem_nhds hw))).differentiableWithinAt)
      (hri _ Set.left_mem_uIcc) (hri _ Set.right_mem_uIcc) (B := fun r : ℝ ↦ r * M r)
      (fun r hr y hy ↦ by
        have hre_eq : (-z * ((r : ℂ) * Complex.exp (y * I))).re =
            -r * (z * Complex.exp (y * I)).re := by
          have hm : -z * ((r : ℂ) * Complex.exp (y * I)) =
              ((-r : ℝ) : ℂ) * (z * Complex.exp (y * I)) := by push_cast; ring
          rw [hm, Complex.re_ofReal_mul]
        rw [norm_mul, Complex.norm_exp, hre_eq]
        have h1 : Real.exp (-r * (z * Complex.exp (y * I)).re) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hre_y y hy])
        calc r * (Real.exp (-r * (z * Complex.exp (y * I)).re) *
              ‖F ((r : ℂ) * Complex.exp (y * I))‖)
            ≤ r * (1 * M r) := mul_le_mul_of_nonneg_left
              (mul_le_mul h1 (hMle (hy_le y hy) hr) (norm_nonneg _) zero_le_one) hr.le
          _ = r * M r := by ring) hM0 hMtop
    simpa [sectorLaplaceRay, neg_mul, mul_comm, mul_left_comm, mul_assoc] using hrot
  have harg_half : ∀ {z : ℂ}, z ∈ slitPlane → |z.arg / 2| < Real.pi / 2 ∧
      0 < (z * Complex.exp (-(z.arg / 2 : ℝ) * I)).re := fun {z} hz ↦ by
    have hlt : |z.arg| < Real.pi := abs_lt.mpr
      ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z)
        (Complex.mem_slitPlane_iff_arg.mp hz).1⟩
    have hhalf : |z.arg / 2| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    refine ⟨hhalf, ?_⟩
    have hpol : z * Complex.exp (-(z.arg / 2 : ℝ) * I) =
        (‖z‖ : ℂ) * Complex.exp ((z.arg / 2 : ℝ) * I) := by
      conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hpol]
    exact hray_re hhalf (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz))
  obtain ⟨hhalf₀, hre₀⟩ := harg_half hz₀
  have hev : sectorLaplaceSlit F =ᶠ[𝓝 z₀] sectorLaplaceRay F (z₀.arg / 2) := by
    have hV : IsOpen
        (slitPlane ∩ {z : ℂ | 0 < (z * Complex.exp (-(z₀.arg / 2 : ℝ) * I)).re}) :=
      Complex.isOpen_slitPlane.inter (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_id.mul continuous_const)))
    refine Filter.eventually_of_mem (hV.mem_nhds ⟨hz₀, hre₀⟩) fun z ⟨hz, hzre⟩ ↦ ?_
    obtain ⟨hhalf, hre⟩ := harg_half hz
    exact hΦ_rotate hhalf hhalf₀ (by simpa [neg_mul] using hre) (by simpa [neg_mul] using hzre)
  exact (hasDerivAt_sectorLaplaceRay hF_holo hM hhalf₀
    (by simpa [neg_mul] using hre₀)).congr_of_eventuallyEq hev

/-- Positivity of the imaginary part of the `μ`-averaged rotated hyperbolic Bessel integral. -/
private lemma im_integral_hyperbolic_bessel_pos {r θ u : ℝ}
    (hr : 0 < r) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi) (hu : 0 < u)
    {μ : Measure ℝ≥0} [IsFiniteMeasure μ] (hμpos : μ (Ioi 0) ≠ 0) :
    0 < ((((2 * u : ℝ) : ℂ) * ∫ t : ℝ≥0,
      (((r * u : ℝ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) *
        conj (((r * u : ℝ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) +
          ((t : ℝ) : ℂ) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)) /
        (‖((r * u : ℝ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) +
          ((t : ℝ) : ℂ) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)‖ : ℂ)) *
      ((∫ τ in Ioi (0 : ℝ), Real.exp (-(‖((r * u : ℝ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) +
          ((t : ℝ) : ℂ) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)‖ * (τ + τ⁻¹))) : ℝ) : ℂ)
        ∂μ)).im := by
  set ψ : ℝ := θ / 2
  have hψ_pos : 0 < ψ := half_pos hθ_pos
  have hψ_abs : |ψ| < Real.pi / 2 := by rw [abs_of_pos hψ_pos]; dsimp [ψ]; linarith
  have hnegψ_I : -(ψ : ℂ) * I = ((-ψ : ℝ) : ℂ) * I := by push_cast; ring
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ_abs)
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  set a : ℂ := (r * u : ℝ) * Complex.exp ((ψ : ℂ) * I)
  set A : ℝ≥0 → ℂ := fun t ↦ a + ((t : ℝ) : ℂ) * Complex.exp (-(ψ : ℂ) * I)
  have hA_re : ∀ t : ℝ≥0, (A t).re = (r * u + (t : ℝ)) * Real.cos ψ := fun t ↦ by
    simp only [A, a, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      hnegψ_I, Real.cos_neg]; ring
  have hA_re_pos : ∀ t : ℝ≥0, 0 < (A t).re := fun t ↦ by
    rw [hA_re]; exact mul_pos (by nlinarith [t.coe_nonneg]) hcosψ
  have hA_conj (t : ℝ≥0) :
      conj (A t) = conj a + ((t : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
    simp [A, map_add, map_mul, ← Complex.exp_conj]
  have hbase_exp :
      IntegrableOn (fun v : ℝ ↦ Real.exp (-(r * u * Real.cos ψ * v))) (Ioi 0) := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 (by positivity : 0 < r * u * Real.cos ψ)
  have hnormA : ∀ t : ℝ≥0, r * u * Real.cos ψ ≤ ‖A t‖ := fun t ↦
    (show r * u * Real.cos ψ ≤ (A t).re by rw [hA_re]; nlinarith [t.coe_nonneg]).trans
      (Complex.re_le_norm _)
  have hA_cont : Continuous A := by dsimp [A]; fun_prop
  have hInt_t : Integrable (fun t : ℝ≥0 ↦ (a * conj (A t) / (‖A t‖ : ℂ)) *
      ((∫ τ in Ioi (0 : ℝ), Real.exp (-(‖A t‖ * (τ + τ⁻¹))) : ℝ) : ℂ)) μ := by
    have hcont_int : Continuous (fun t : ℝ≥0 ↦
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(‖A t‖ * (τ + τ⁻¹)))) :=
      continuous_of_dominated (bound := fun τ : ℝ ↦ Real.exp (-(r * u * Real.cos ψ * τ)))
        (fun _ ↦ by fun_prop)
        (fun t ↦ (ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          have hRpos : 0 < ‖A t‖ := lt_of_lt_of_le (by positivity) (hnormA t)
          exact Real.exp_le_exp.mpr
            (by nlinarith [hnormA t, inv_pos.mpr hτ, mul_pos hRpos (inv_pos.mpr hτ)]))
        hbase_exp ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by fun_prop)
    refine (integrable_const (‖a‖ * ∫ τ in Ioi (0 : ℝ),
        Real.exp (-(r * u * Real.cos ψ * τ)))).mono'
      ((Continuous.mul ((continuous_const.mul (Complex.continuous_conj.comp hA_cont)).div
        (Complex.continuous_ofReal.comp hA_cont.norm)
        fun t ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (hA_re_pos t)
          (Complex.re_le_norm _)).ne')
        (Complex.continuous_ofReal.comp hcont_int)).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    have hRpos : 0 < ‖A t‖ := lt_of_lt_of_le (by positivity) (hnormA t)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ hRpos.ne',
      Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_exp_neg_mul_hyperbolic hRpos) hbase_exp measurableSet_Ioi
      fun τ (hτ : 0 < τ) ↦ Real.exp_le_exp.mpr
        (by nlinarith [hnormA t, inv_pos.mpr hτ, mul_pos hRpos (inv_pos.mpr hτ)]))
      (norm_nonneg a)
  rw [Complex.im_ofReal_mul]
  refine mul_pos (by positivity) ?_
  change 0 < Complex.imCLM _
  rw [← Complex.imCLM.integral_comp_comm hInt_t]
  have hterm_im (t : ℝ≥0) : Complex.imCLM ((a * conj (A t) / (‖A t‖ : ℂ)) *
      ((∫ τ in Ioi (0 : ℝ), Real.exp (-(‖A t‖ * (τ + τ⁻¹))) : ℝ) : ℂ)) =
      (r * u * (t : ℝ) * Real.sin θ / ‖A t‖) *
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(‖A t‖ * (τ + τ⁻¹))) := by
    change ((a * conj (A t) / (‖A t‖ : ℂ)) * _).im = _
    rw [Complex.im_mul_ofReal, Complex.div_ofReal_im, hA_conj, mul_add, Complex.add_im,
      show (a * conj a).im = 0 by rw [Complex.mul_conj]; simp, zero_add]
    have h2 : a * (((t : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I)) =
        ((r * u * (t : ℝ) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      have hexp : Complex.exp ((ψ : ℂ) * I) * Complex.exp ((ψ : ℂ) * I) =
          Complex.exp ((θ : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; dsimp [ψ]; push_cast; ring
      rw [← hexp]; simp only [a]; push_cast; ring
    rw [h2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp_rw [hterm_im]
  have htau_pos (t : ℝ≥0) :
      0 < ∫ τ in Ioi (0 : ℝ), Real.exp (-(‖A t‖ * (τ + τ⁻¹))) :=
    setIntegral_Ioi_pos (integrableOn_exp_neg_mul_hyperbolic
      (lt_of_lt_of_le (hA_re_pos t) (Complex.re_le_norm _))) fun _ _ ↦ Real.exp_pos _
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ mul_nonneg (div_nonneg (by positivity) (norm_nonneg _))
      (htau_pos t).le) (by simpa [hterm_im] using Complex.imCLM.integrable_comp hInt_t)]
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hμpos) (measure_mono fun t ht ↦ ?_)
  have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hR : 0 < ‖A t‖ := lt_of_lt_of_le (hA_re_pos t) (Complex.re_le_norm _)
  exact (mul_pos (div_pos (by positivity) hR) (htau_pos t)).ne'

/-- Positivity of the imaginary part of the inner hyperbolic integral after substituting the
complex hyperbolic Bessel–Laplace measure representation of `F(uv) F(u/v)`. -/
private lemma im_hyperbolic_inner_pos {F : ℂ → ℂ} {r θ u : ℝ}
    (hr : 0 < r) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi) (hu : 0 < u)
    {μ : Measure ℝ≥0} [IsFiniteMeasure μ] (hμpos : μ (Ioi 0) ≠ 0)
    (hμrep : ∀ v : ℂ, 0 < v.re → F ((u : ℂ) * v) * F ((u : ℂ) / v) =
      ∫ t : ℝ≥0, Complex.exp (-((t : ℝ) : ℂ) * (v + v⁻¹)) ∂μ) :
    0 < (∫ v in Ioi (0 : ℝ), ((2 * u / v : ℝ) : ℂ) *
      ((((r : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * ((u * v : ℝ) : ℂ)) *
        Complex.exp (-((r : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) * ((u * v : ℝ) : ℂ)) *
        F (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * ((u * v : ℝ) : ℂ))) *
      (Complex.exp (-((r : ℂ) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)) * ((u / v : ℝ) : ℂ)) *
        F (Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * ((u / v : ℝ) : ℂ))))).im := by
  set ψ : ℝ := θ / 2
  have hψ_pos : 0 < ψ := half_pos hθ_pos
  have hψ_abs : |ψ| < Real.pi / 2 := by rw [abs_of_pos hψ_pos]; dsimp [ψ]; linarith
  have hnegψ : |-ψ| < Real.pi / 2 := by rwa [abs_neg]
  have hnegψ_I : -(ψ : ℂ) * I = ((-ψ : ℝ) : ℂ) * I := by push_cast; ring
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ_abs)
  set a : ℂ := (r * u : ℝ) * Complex.exp ((ψ : ℂ) * I)
  have ha_conj : conj a = (r * u : ℝ) * Complex.exp (-(ψ : ℂ) * I) := by
    simp [a, map_mul, ← Complex.exp_conj]
  set A : ℝ≥0 → ℂ := fun t ↦ a + ((t : ℝ) : ℂ) * Complex.exp (-(ψ : ℂ) * I)
  have hA_re : ∀ t : ℝ≥0, (A t).re = (r * u + (t : ℝ)) * Real.cos ψ := fun t ↦ by
    simp only [A, a, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      hnegψ_I, Real.cos_neg]; ring
  have hA_re_pos : ∀ t : ℝ≥0, 0 < (A t).re := fun t ↦ by
    rw [hA_re]; exact mul_pos (by nlinarith [t.coe_nonneg]) hcosψ
  have hA_conj (t : ℝ≥0) :
      conj (A t) = conj a + ((t : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
    simp [A, map_add, map_mul, ← Complex.exp_conj]
  have hbase_exp :
      IntegrableOn (fun v : ℝ ↦ Real.exp (-(r * u * Real.cos ψ * v))) (Ioi 0) := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 (by positivity : 0 < r * u * Real.cos ψ)
  have hG_eq_fub :
      (∫ v in Ioi (0 : ℝ), ((2 * u / v : ℝ) : ℂ) *
        ((((r : ℂ) * Complex.exp ((ψ : ℂ) * I) * ((u * v : ℝ) : ℂ)) *
          Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * ((u * v : ℝ) : ℂ)) *
          F (Complex.exp (-(ψ : ℂ) * I) * ((u * v : ℝ) : ℂ))) *
        (Complex.exp (-((r : ℂ) * Complex.exp (-(ψ : ℂ) * I)) * ((u / v : ℝ) : ℂ)) *
          F (Complex.exp ((ψ : ℂ) * I) * ((u / v : ℝ) : ℂ))))) =
      ((2 * u : ℝ) : ℂ) * ∫ t : ℝ≥0, (∫ v in Ioi (0 : ℝ),
        a * Complex.exp (-(A t * v + conj (A t) * (v : ℂ)⁻¹))) ∂μ := by
    rw [← integral_const_mul]
    have hstep :
        (∫ v in Ioi (0 : ℝ), ((2 * u / v : ℝ) : ℂ) *
          ((((r : ℂ) * Complex.exp ((ψ : ℂ) * I) * ((u * v : ℝ) : ℂ)) *
            Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * ((u * v : ℝ) : ℂ)) *
            F (Complex.exp (-(ψ : ℂ) * I) * ((u * v : ℝ) : ℂ))) *
          (Complex.exp (-((r : ℂ) * Complex.exp (-(ψ : ℂ) * I)) * ((u / v : ℝ) : ℂ)) *
            F (Complex.exp ((ψ : ℂ) * I) * ((u / v : ℝ) : ℂ))))) =
        ∫ v in Ioi (0 : ℝ), ((2 * u : ℝ) : ℂ) * ∫ t : ℝ≥0,
          a * Complex.exp (-(A t * v + conj (A t) * (v : ℂ)⁻¹)) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      have hFprod := hμrep ((v : ℂ) * Complex.exp (-(ψ : ℂ) * I)) (by
        rw [hnegψ_I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        exact mul_pos hv (Real.cos_pos_of_mem_Ioo (abs_lt.mp hnegψ)))
      rw [show (u : ℂ) * ((v : ℂ) * Complex.exp (-(ψ : ℂ) * I)) =
            Complex.exp (-(ψ : ℂ) * I) * ((u * v : ℝ) : ℂ) by push_cast; ring,
          show (u : ℂ) / ((v : ℂ) * Complex.exp (-(ψ : ℂ) * I)) =
            Complex.exp ((ψ : ℂ) * I) * ((u / v : ℝ) : ℂ) from by
            rw [div_mul_eq_div_div, div_eq_mul_inv, ← Complex.exp_neg]
            push_cast; simp [neg_mul]; ring] at hFprod
      have hvne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      have hexp_a :
          Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * ((u * v : ℝ) : ℂ)) *
          Complex.exp (-((r : ℂ) * Complex.exp (-(ψ : ℂ) * I)) * ((u / v : ℝ) : ℂ)) =
          Complex.exp (-(a * (v : ℂ) + conj a * (v : ℂ)⁻¹)) := by
        rw [← Complex.exp_add]; congr 1
        simp only [a, ha_conj]; push_cast; field_simp [hvne]; ring
      have hpre : ((2 * u / v : ℝ) : ℂ) *
          ((((r : ℂ) * Complex.exp ((ψ : ℂ) * I) * ((u * v : ℝ) : ℂ)) *
            Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * ((u * v : ℝ) : ℂ)) *
            F (Complex.exp (-(ψ : ℂ) * I) * ((u * v : ℝ) : ℂ))) *
          (Complex.exp (-((r : ℂ) * Complex.exp (-(ψ : ℂ) * I)) * ((u / v : ℝ) : ℂ)) *
            F (Complex.exp ((ψ : ℂ) * I) * ((u / v : ℝ) : ℂ)))) =
          ((2 * u : ℝ) : ℂ) *
            (a * Complex.exp (-(a * (v : ℂ) + conj a * (v : ℂ)⁻¹)) *
              (F (Complex.exp (-(ψ : ℂ) * I) * ((u * v : ℝ) : ℂ)) *
                F (Complex.exp ((ψ : ℂ) * I) * ((u / v : ℝ) : ℂ)))) := by
        have hrearr : ∀ c₁ c₂ c₃ c₄ c₅ c₆ : ℂ,
            c₁ * ((c₂ * c₃ * c₅) * (c₄ * c₆)) =
              (c₁ * c₂) * (c₃ * c₄) * (c₅ * c₆) := by intros; ring
        rw [hrearr, hexp_a]; simp only [a]; push_cast; field_simp [hvne]
      rw [hpre, hFprod, ← integral_const_mul]; congr 1
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only; rw [mul_assoc a, ← Complex.exp_add]; congr 2
      have hinv_e : ((v : ℂ) * Complex.exp (-(ψ : ℂ) * I))⁻¹ =
          (v : ℂ)⁻¹ * Complex.exp ((ψ : ℂ) * I) := by
        rw [mul_inv, ← Complex.exp_neg]; congr 2; ring
      rw [hinv_e]; dsimp only [A]; rw [hA_conj]; ring
    rw [hstep, integral_const_mul, integral_const_mul]; congr 1
    refine integral_integral_swap (((hbase_exp.const_mul ‖a‖).comp_fst μ).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
    have hae : ∀ᵐ p : ℝ × ℝ≥0 ∂((volume.restrict (Ioi 0)).prod μ),
        p.1 ∈ Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ ae_of_all _ fun _ ↦ hv
    refine hae.mono fun p (hv : 0 < p.1) ↦ ?_
    change ‖a * Complex.exp (-(A p.2 * (p.1 : ℂ) + conj (A p.2) * (p.1 : ℂ)⁻¹))‖ ≤
      ‖a‖ * Real.exp (-(r * u * Real.cos ψ * p.1))
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg a)
    have hre : (-(A p.2 * (p.1 : ℂ) + conj (A p.2) * (p.1 : ℂ)⁻¹)).re =
        -(A p.2).re * (p.1 + p.1⁻¹) := by
      rw [Complex.neg_re, Complex.add_re, Complex.re_mul_ofReal, ← Complex.ofReal_inv,
        Complex.re_mul_ofReal, Complex.conj_re]; ring
    rw [hre, hA_re]
    nlinarith [show 0 ≤ (r * u + (p.2 : ℝ)) * Real.cos ψ * p.1⁻¹ by positivity,
      show 0 ≤ (p.2 : ℝ) * Real.cos ψ * p.1 by positivity]
  rw [hG_eq_fub]; simp_rw [integral_cexp_neg_hyperbolic_inner a (hA_re_pos _)]
  exact im_integral_hyperbolic_bessel_pos hr hθ_pos hθ_lt hu hμpos

/-- Strict positivity of `(-z * deriv (sectorLaplaceSlit F) z * conj (sectorLaplaceSlit F z)).im`
on the upper half-plane under the complex hyperbolic Bessel–Laplace representation. -/
private lemma im_neg_mul_deriv_sectorLaplaceSlit_pos {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hF_real : ∀ x : ℝ, 0 < x → F x = (f x : ℂ))
    (hM : ∀ ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → Real.cos ψ₀ * ‖w‖ ≤ w.re → ‖F w‖ ≤ M ‖w‖)
    (hHCM : ∀ u : ℝ, 0 < u → ∃ μ : Measure ℝ≥0,
      IsFiniteMeasure μ ∧ μ (Ioi 0) ≠ 0 ∧
      ∀ v : ℂ, 0 < v.re → F ((u : ℂ) * v) * F ((u : ℂ) / v) =
        ∫ t : ℝ≥0, Complex.exp (-((t : ℝ) : ℂ) * (v + v⁻¹)) ∂μ)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 < (-z * deriv (sectorLaplaceSlit F) z * conj (sectorLaplaceSlit F z)).im := by
  have hopen_rhp : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hray_re : ∀ {θ r : ℝ}, |θ| < Real.pi / 2 → 0 < r →
      0 < ((r : ℂ) * Complex.exp (θ * I)).re := fun hθ hr ↦ by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))
  have hF_conj : ∀ {w : ℂ}, 0 < w.re → conj (F w) = F (conj w) := by
    have heq := eqOn_re_pos_of_ofReal_pos_eq
      (differentiableOn_conj_comp_conj hopen_rhp (fun _ hw ↦ by simpa using hw) hF_holo)
      hF_holo fun t ht ↦ by simp [hF_real t ht]
    exact fun {w} hw ↦ by simpa using heq (show (conj w).re > 0 by simpa using hw)
  have hz_im : 0 < z.im := hz
  have hz_slit : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz_im.ne')
  set r : ℝ := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz_slit)
  set θ : ℝ := z.arg
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz_im.le) fun h0 ↦ by
    have hsin : ‖z‖ * Real.sin θ = z.im := Complex.norm_mul_sin_arg z
    rw [← h0, Real.sin_zero, mul_zero] at hsin; exact hz_im.ne' hsin.symm
  have hθ_lt : θ < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz_im.ne')
  set ψ : ℝ := θ / 2; have hψ_pos : 0 < ψ := half_pos hθ_pos
  have hψ_abs : |ψ| < Real.pi / 2 := by rw [abs_of_pos hψ_pos]; dsimp [ψ]; linarith
  have hnegψ : |-ψ| < Real.pi / 2 := by rwa [abs_neg]
  have hnegψ_I : -(ψ : ℂ) * I = ((-ψ : ℝ) : ℂ) * I := by push_cast; ring
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ_abs)
  have hz_pol : z = (r : ℂ) * Complex.exp (θ * I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  have hze_eq : z * Complex.exp (-(ψ : ℂ) * I) = (r : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
    rw [hz_pol, mul_assoc, ← Complex.exp_add]; congr 2; dsimp [ψ]; push_cast; ring
  have hnegz_deriv : -z * deriv (sectorLaplaceSlit F) z =
      ∫ ξ in Ioi (0 : ℝ), ((r : ℂ) * (ξ : ℂ)) *
        Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (ξ : ℂ)) *
        F (Complex.exp (-(ψ : ℂ) * I) * (ξ : ℂ)) := by
    have hpre : -z * (-Complex.exp (-(2 * ψ : ℝ) * I)) = (r : ℂ) := by
      rw [hz_pol, neg_mul_neg, mul_assoc, ← Complex.exp_add,
        show (θ : ℂ) * I + -((2 * ψ : ℝ) : ℂ) * I = 0 by dsimp [ψ]; push_cast; ring,
        Complex.exp_zero, mul_one]
    rw [(hasDerivAt_sectorLaplaceSlit hF_holo hM hz_slit).deriv, ← mul_assoc, hpre,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [hze_eq]; ring
  obtain ⟨M, hMnn, hMint, -, -, hMle⟩ := exists_sector_ray_majorant hM hψ_abs
  have hconj_φ : conj (sectorLaplaceSlit F z) = Complex.exp ((ψ : ℂ) * I) * ∫ η in Ioi (0 : ℝ),
      Complex.exp (-((r : ℂ) * Complex.exp (-(ψ : ℂ) * I)) * (η : ℂ)) *
        F (Complex.exp ((ψ : ℂ) * I) * (η : ℂ)) := by
    have hInt : IntegrableOn (fun η : ℝ ↦
        Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (η : ℂ)) *
          F (Complex.exp (-(ψ : ℂ) * I) * (η : ℂ))) (Ioi 0) :=
      (integrableOn_cexp_mul_sector_ray hF_holo hM (hray_re hψ_abs hr) hnegψ).congr_fun
        (fun η _ ↦ by dsimp only; rw [hnegψ_I, mul_comm (η : ℂ)]) measurableSet_Ioi
    change conj (Complex.exp (-(ψ : ℂ) * I) * ∫ η in Ioi (0 : ℝ),
      Complex.exp (-(z * Complex.exp (-(ψ : ℂ) * I)) * (η : ℂ)) *
        F (Complex.exp (-(ψ : ℂ) * I) * (η : ℂ))) = _
    have he_conj : Complex.exp (conj (-(ψ : ℂ) * I)) = Complex.exp ((ψ : ℂ) * I) := by
      simp [neg_mul]
    rw [hze_eq, map_mul, ← Complex.exp_conj, he_conj]
    congr 1; change Complex.conjCLE.toContinuousLinearMap _ = _
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hInt]
    refine setIntegral_congr_fun measurableSet_Ioi fun η (hη : 0 < η) ↦ ?_
    change conj (Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (η : ℂ)) *
      F (Complex.exp (-(ψ : ℂ) * I) * (η : ℂ))) = _
    rw [map_mul, ← Complex.exp_conj,
      hF_conj (by rw [mul_comm, hnegψ_I]; exact hray_re hnegψ hη)]
    simp [← Complex.exp_conj]
  let f₁ : ℝ → ℂ := fun ξ ↦ ((r : ℂ) * Complex.exp ((ψ : ℂ) * I) * (ξ : ℂ)) *
    Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (ξ : ℂ)) *
    F (Complex.exp (-(ψ : ℂ) * I) * (ξ : ℂ))
  let f₂ : ℝ → ℂ := fun η ↦
    Complex.exp (-((r : ℂ) * Complex.exp (-(ψ : ℂ) * I)) * (η : ℂ)) *
      F (Complex.exp ((ψ : ℂ) * I) * (η : ℂ))
  have hf₁_cont : ContinuousOn f₁ (Ioi 0) :=
    ContinuousOn.mul (ContinuousOn.mul (by fun_prop) (by fun_prop))
      ((continuousOn_sector_ray hF_holo hnegψ).congr fun ξ _ ↦ by
        dsimp only; rw [hnegψ_I, mul_comm])
  have hf₁_int : IntegrableOn f₁ (Ioi 0) :=
    (hMint.const_mul r).mono' (hf₁_cont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun ξ (hξ : 0 < ξ) ↦ by
        have hne2 : ‖Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (ξ : ℂ))‖ =
            Real.exp (-(r * Real.cos ψ) * ξ) := by
          rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
            Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        simp only [f₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Real.norm_of_nonneg hξ.le, Complex.norm_exp_ofReal_mul_I ψ, mul_one, hne2]
        have h1 : Real.exp (-(r * Real.cos ψ) * ξ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hr hcosψ])
        have h2 : ‖F (Complex.exp (-(ψ : ℂ) * I) * (ξ : ℂ))‖ ≤ M ξ := by
          rw [mul_comm, hnegψ_I]; exact hMle (by simp) hξ
        calc r * ξ * Real.exp (-(r * Real.cos ψ) * ξ) *
              ‖F (Complex.exp (-(ψ : ℂ) * I) * (ξ : ℂ))‖
            ≤ r * ξ * 1 * M ξ := by gcongr
          _ ≤ r * ((1 + ξ) * M ξ) := by nlinarith [hMnn ξ hξ])
  have hf₂_int : IntegrableOn f₂ (Ioi 0) :=
    (integrableOn_cexp_mul_sector_ray hF_holo hM (c := (r : ℂ) * Complex.exp (-(ψ : ℂ) * I))
      (by rw [hnegψ_I]; exact hray_re hnegψ hr) hψ_abs).congr_fun
      (fun η _ ↦ by dsimp [f₂]; rw [mul_comm (η : ℂ)]) measurableSet_Ioi
  have hprod_id : -z * deriv (sectorLaplaceSlit F) z * conj (sectorLaplaceSlit F z) =
      (∫ ξ in Ioi (0 : ℝ), f₁ ξ) * (∫ η in Ioi (0 : ℝ), f₂ η) := by
    have hpull : Complex.exp ((ψ : ℂ) * I) * ∫ ξ in Ioi (0 : ℝ), ((r : ℂ) * (ξ : ℂ)) *
        Complex.exp (-((r : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (ξ : ℂ)) *
        F (Complex.exp (-(ψ : ℂ) * I) * (ξ : ℂ)) = ∫ ξ in Ioi (0 : ℝ), f₁ ξ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [f₁]; ring
    rw [hnegz_deriv, hconj_φ, ← hpull]; ring
  obtain ⟨hG_int, hhyp⟩ := integral_hyperbolic_change_of_vars hf₁_int hf₂_int
  rw [hprod_id, hhyp]
  change 0 < Complex.imCLM _
  rw [← Complex.imCLM.integral_comp_comm hG_int]
  refine setIntegral_Ioi_pos (Complex.imCLM.integrable_comp hG_int) fun u hu ↦ ?_
  obtain ⟨μ, hμfin, hμpos, hμrep⟩ := hHCM u hu
  exact @im_hyperbolic_inner_pos F r θ u hr hθ_pos hθ_lt hu μ hμfin hμpos hμrep

/-- Real-axis derivative formula for `sectorLaplaceSlit F` and the real Laplace transform `φ`. -/
private lemma hasDerivAt_sectorLaplaceSlit_and_real_laplace {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hF_real : ∀ x : ℝ, 0 < x → F x = (f x : ℂ))
    (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hM : ∀ ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → Real.cos ψ₀ * ‖w‖ ≤ w.re → ‖F w‖ ≤ M ‖w‖)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sectorLaplaceSlit F)
      (((∫ x in Ioi (0 : ℝ), (-x) * Real.exp (-(t * x)) * f x : ℝ) : ℂ)) (t : ℂ) ∧
    HasDerivAt (fun s : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x)
      (∫ x in Ioi (0 : ℝ), (-x) * Real.exp (-(t * x)) * f x) t := by
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (Complex.continuous_re.comp_continuousOn (hF_holo.continuousOn.comp
      (Complex.continuous_ofReal.continuousOn (s := Ioi 0))
      (fun _ hx ↦ by simpa [mem_Ioi] using hx))).congr
      fun x (hx : 0 < x) ↦ by simp [hF_real x hx]
  obtain ⟨M_base, hMb_nn, hMb_int, -, -, hMb_le⟩ :=
    hM (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hf_le_Mb : ∀ x : ℝ, 0 < x → f x ≤ M_base x := fun x hx ↦ by
    have hre : Real.cos (Real.pi / 4) * ‖(x : ℂ)‖ ≤ ((x : ℂ)).re := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.ofReal_re]
      nlinarith [Real.cos_le_one (Real.pi / 4)]
    simpa [hF_real x hx, Complex.norm_real, Real.norm_of_nonneg (hf_pos x hx).le,
      Real.norm_of_nonneg hx.le] using hMb_le (x : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne') hre
  have hf_int : IntegrableOn f (Ioi 0) :=
    hMb_int.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
        rw [Real.norm_of_nonneg (hf_pos x hx).le]
        exact (hf_le_Mb x hx).trans (by nlinarith [hMb_nn x hx]))
  have hφℂ_real : ∀ s : ℝ, 0 < s →
      sectorLaplaceSlit F s = ((∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x : ℝ) : ℂ) :=
    fun s hs ↦ by
      have hφ_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * f x) (Ioi 0) :=
        hf_int.mono' ((ContinuousOn.mul (by fun_prop) hf_cont).aestronglyMeasurable
          measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_pos x hx).le)]
            exact mul_le_of_le_one_left (hf_pos x hx).le (Real.exp_le_one_iff.mpr (by nlinarith)))
      simp only [sectorLaplaceSlit, sectorLaplaceRay, Complex.arg_ofReal_of_nonneg hs.le,
        zero_div, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, mul_one]
      rw [← integral_ofReal_Ioi hφ_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        simp [hF_real x hx, Complex.ofReal_exp]
  have hInt_neg : IntegrableOn (fun x : ℝ ↦ (-x) * Real.exp (-(t * x)) * f x) (Ioi 0) :=
    hMb_int.mono'
      ((ContinuousOn.mul (ContinuousOn.mul continuousOn_id.neg (by fun_prop))
        hf_cont).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
        have hfx := (hf_pos x hx).le
        have he : Real.exp (-(t * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hfm : f x ≤ M_base x := hf_le_Mb x hx
        rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) (Real.exp_pos _).le) hfx),
          neg_mul, neg_mul, neg_neg]
        calc x * Real.exp (-(t * x)) * f x ≤ x * 1 * M_base x := by gcongr
          _ ≤ (1 + x) * M_base x := by nlinarith [hMb_nn x hx])
  have hφℂ_deriv : HasDerivAt (sectorLaplaceSlit F)
      (((∫ x in Ioi (0 : ℝ), (-x) * Real.exp (-(t * x)) * f x : ℝ) : ℂ)) (t : ℂ) := by
    have hφℂ_d := hasDerivAt_sectorLaplaceSlit hF_holo hM (Complex.ofReal_mem_slitPlane.mpr ht)
    simp only [Complex.arg_ofReal_of_nonneg ht.le, zero_div, mul_zero, Complex.ofReal_zero,
      neg_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] at hφℂ_d
    refine hφℂ_d.congr_deriv ?_
    rw [← integral_ofReal_Ioi hInt_neg, neg_mul, one_mul, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      simp [hF_real x hx, Complex.ofReal_exp]
  refine ⟨hφℂ_deriv, ?_⟩
  have hd_ofReal := hφℂ_deriv.comp_ofReal.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ (hφℂ_real s hs).symm)
  simpa [Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_ofReal

/-- **Sector-analytic Strong-HCM to Thorin–Bernstein theorem.**
Let `F : ℂ → ℂ` be holomorphic on `{z | 0 < z.re}`, extending a strictly positive `f : ℝ → ℝ` on
`(0, ∞)` with integrable sector radial majorants satisfying `r * M r → 0` at `0⁺` and `∞`. If for
every `u > 0`, `F (u * v) * F (u / v) = ∫ t, exp (-t * (v + v⁻¹)) ∂μ` on `{v | 0 < v.re}` for a
finite Borel measure `μ` with `μ (Ioi 0) ≠ 0`, then $M_0 = \int_0^\infty f > 0$,
$\varphi(s) = \int_0^\infty e^{-s x} f(x)\,dx > 0$ on $[0, \infty)$, and
$s \mapsto -\log(\varphi(s) / M_0)$ is a Thorin–Bernstein function. -/
theorem isThorinBernsteinFunction_neg_log_laplace_of_sector_hyperbolic_laplace
    {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hF_real : ∀ x : ℝ, 0 < x → F x = (f x : ℂ))
    (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hM : ∀ ψ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ M : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → 0 ≤ M r) ∧
      IntegrableOn (fun r : ℝ ↦ (1 + r) * M r) (Ioi 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r * M r) atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → Real.cos ψ₀ * ‖w‖ ≤ w.re → ‖F w‖ ≤ M ‖w‖)
    (hHCM : ∀ u : ℝ, 0 < u → ∃ μ : Measure ℝ≥0,
      IsFiniteMeasure μ ∧ μ (Ioi 0) ≠ 0 ∧
      ∀ v : ℂ, 0 < v.re → F ((u : ℂ) * v) * F ((u : ℂ) / v) =
        ∫ t : ℝ≥0, Complex.exp (-((t : ℝ) : ℂ) * (v + v⁻¹)) ∂μ) :
    (0 < ∫ x in Ioi (0 : ℝ), f x) ∧
    (∀ s : ℝ, 0 ≤ s → 0 < ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x) ∧
    IsThorinBernsteinFunction
      (fun s : ℝ ↦ -Real.log ((∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x) /
        (∫ x in Ioi (0 : ℝ), f x))) := by
  set φ : ℝ → ℝ := fun s ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x
  set M₀ : ℝ := ∫ x in Ioi (0 : ℝ), f x
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (Complex.continuous_re.comp_continuousOn (hF_holo.continuousOn.comp
      (Complex.continuous_ofReal.continuousOn (s := Ioi 0))
      (fun _ hx ↦ by simpa [mem_Ioi] using hx))).congr
      fun x (hx : 0 < x) ↦ by simp [hF_real x hx]
  obtain ⟨M_base, hMb_nn, hMb_int, -, -, hMb_le⟩ :=
    hM (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hf_int : IntegrableOn f (Ioi 0) :=
    hMb_int.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
        rw [Real.norm_of_nonneg (hf_pos x hx).le]
        have hre : Real.cos (Real.pi / 4) * ‖(x : ℂ)‖ ≤ ((x : ℂ)).re := by
          rw [Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.ofReal_re]
          nlinarith [Real.cos_le_one (Real.pi / 4)]
        exact (show f x ≤ M_base x by
          simpa [hF_real x hx, Complex.norm_real, Real.norm_of_nonneg (hf_pos x hx).le,
            Real.norm_of_nonneg hx.le] using
            hMb_le (x : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne') hre).trans
          (by nlinarith [hMb_nn x hx]))
  have hM₀_pos : 0 < M₀ := setIntegral_Ioi_pos hf_int hf_pos
  have hφ_int : ∀ s : ℝ, 0 ≤ s →
      IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * f x) (Ioi 0) := fun s hs ↦
    hf_int.mono' ((ContinuousOn.mul (by fun_prop) hf_cont).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_pos x hx).le)]
        exact mul_le_of_le_one_left (hf_pos x hx).le (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hφ_pos : ∀ s : ℝ, 0 ≤ s → 0 < φ s := fun s hs ↦
    setIntegral_Ioi_pos (hφ_int s hs) fun x hx ↦ mul_pos (Real.exp_pos _) (hf_pos x hx)
  have hφ_cont : ContinuousOn φ (Ici 0) := fun _ _ ↦
    continuousWithinAt_of_dominated (bound := f)
      (Eventually.of_forall fun _ ↦
        (ContinuousOn.mul (by fun_prop) hf_cont).aestronglyMeasurable measurableSet_Ioi)
      (eventually_nhdsWithin_of_forall fun s (hs : 0 ≤ s) ↦
        (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_pos x hx).le)]
          exact mul_le_of_le_one_left (hf_pos x hx).le (Real.exp_le_one_iff.mpr (by nlinarith)))
      hf_int ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦
        ((Continuous.continuousAt (by fun_prop)).mul continuousAt_const).continuousWithinAt)
  let φℂ : ℂ → ℂ := sectorLaplaceSlit F
  have hφℂ_analytic : AnalyticOnNhd ℂ φℂ slitPlane :=
    DifferentiableOn.analyticOnNhd
      (fun _ hz ↦ (hasDerivAt_sectorLaplaceSlit hF_holo hM hz).differentiableAt
        |>.differentiableWithinAt) Complex.isOpen_slitPlane
  have hφℂ_real : ∀ t : ℝ, 0 < t → φℂ t = (φ t : ℂ) := fun t ht ↦ by
    simp only [φℂ, sectorLaplaceSlit, sectorLaplaceRay, Complex.arg_ofReal_of_nonneg ht.le,
      zero_div, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, mul_one]
    rw [← integral_ofReal_Ioi (hφ_int t ht.le)]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      simp [hF_real x hx, Complex.ofReal_exp]
  have hφℂ_conj : ∀ {z : ℂ}, z ∈ slitPlane → conj (φℂ (conj z)) = φℂ z := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ conj (φℂ (conj z))) slitPlane :=
      differentiableOn_conj_comp_conj Complex.isOpen_slitPlane
        (fun z hz ↦ (Complex.mem_slitPlane_iff.mp hz).elim
          (fun h ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using h)))
          (fun h ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using neg_ne_zero.mpr h))))
        hφℂ_analytic.differentiableOn
    exact fun {_} hz ↦ (hdiff.analyticOnNhd
      Complex.isOpen_slitPlane).eqOn_slitPlane_of_ofReal_pos_eq
      hφℂ_analytic (fun t ht ↦ by simp [hφℂ_real t ht]) hz
  have him_pos : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      0 < (-z * deriv φℂ z * conj (φℂ z)).im := fun _ hz ↦
    im_neg_mul_deriv_sectorLaplaceSlit_pos hF_holo hF_real hM hHCM hz
  have hφℂ_ne_zero : ∀ z ∈ slitPlane, φℂ z ≠ 0 := fun z hz h0 ↦ by
    rcases lt_trichotomy z.im 0 with him | him | him
    · have hpos := him_pos (conj z) (by change 0 < (conj z).im; simp [him])
      have hc0 : φℂ (conj z) = 0 := (map_eq_zero (starRingEnd ℂ)).mp (h0 ▸ hφℂ_conj hz)
      simp [hc0] at hpos
    · have hzre : 0 < z.re := (Complex.mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr him)
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hzeq, hφℂ_real z.re hzre, Complex.ofReal_eq_zero] at h0
      exact (hφ_pos z.re hzre.le).ne' h0
    · have hpos := him_pos z him; simp [h0] at hpos
  let H : ℂ → ℂ := fun z ↦ -z * deriv φℂ z / φℂ z
  have hH_analytic : AnalyticOnNhd ℂ H slitPlane :=
    ((analyticOnNhd_id.neg).mul hφℂ_analytic.deriv).div hφℂ_analytic hφℂ_ne_zero
  have hH_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (H z).im := fun z hz ↦ by
    have hne : φℂ z ≠ 0 :=
      hφℂ_ne_zero z (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz)))
    have hns : 0 < Complex.normSq (φℂ z) := Complex.normSq_pos.mpr hne
    have hH_eq :
        H z = (-z * deriv φℂ z * conj (φℂ z)) / ((Complex.normSq (φℂ z) : ℝ) : ℂ) := by
      dsimp only [H]
      rw [div_eq_div_iff hne (Complex.ofReal_ne_zero.mpr hns.ne'), ← Complex.mul_conj]; ring
    rw [hH_eq, Complex.div_ofReal_im]; exact div_nonneg (him_pos z hz).le hns.le
  let ψ_tb : ℝ → ℝ := fun s ↦ -Real.log (φ s / M₀)
  have hψ_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt ψ_tb (-(deriv φ t) / φ t) t := fun t ht ↦ by
    have hd : HasDerivAt φ _ t :=
      (hasDerivAt_sectorLaplaceSlit_and_real_laplace hF_holo hF_real hf_pos hM ht).2
    have hdφ : HasDerivAt φ (deriv φ t) t := hd.deriv ▸ hd
    refine ((hdφ.div_const M₀).log
      (div_pos (hφ_pos t ht.le) hM₀_pos).ne').fun_neg.congr_deriv ?_
    field_simp [hM₀_pos.ne', (hφ_pos t ht.le).ne']
  have hH_real : ∀ t : ℝ, 0 < t → H t = ((t * deriv ψ_tb t : ℝ) : ℂ) := fun t ht ↦ by
    obtain ⟨hdℂ, hdℝ⟩ := hasDerivAt_sectorLaplaceSlit_and_real_laplace hF_holo hF_real hf_pos hM ht
    have hdφ : deriv φ t = ∫ x in Ioi (0 : ℝ), (-x) * Real.exp (-(t * x)) * f x := hdℝ.deriv
    have hdφℂ : deriv φℂ (t : ℂ) = ((deriv φ t : ℝ) : ℂ) := by rw [hdφ]; exact hdℂ.deriv
    simp only [H, hdφℂ, hφℂ_real t ht, (hψ_hasDeriv t ht).deriv]
    push_cast; ring
  have hmul_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ t * deriv ψ_tb t := fun t ht ↦ by
    obtain ⟨-, hdℝ⟩ := hasDerivAt_sectorLaplaceSlit_and_real_laplace hF_holo hF_real hf_pos hM ht
    rw [(hψ_hasDeriv t ht).deriv, hdℝ.deriv]
    have hneg : ∫ x in Ioi (0 : ℝ), (-x) * Real.exp (-(t * x)) * f x ≤ 0 :=
      integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) (Real.exp_pos _).le)
          (hf_pos x hx).le)
    exact mul_nonneg ht.le (div_nonneg (neg_nonneg.mpr hneg) (hφ_pos t ht.le).le)
  obtain ⟨g, hg_cbf, hgeq⟩ :=
    exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd hH_analytic hH_real hH_im hmul_nonneg
  refine ⟨hM₀_pos, hφ_pos,
    isThorinBernsteinFunction_iff_exists_isCompleteBernsteinFunction_mul_deriv.mpr
      ⟨((hφ_cont.div_const M₀).log fun s hs ↦ (div_pos (hφ_pos s hs) hM₀_pos).ne').neg,
       fun t ht ↦ (hψ_hasDeriv t ht).differentiableAt.differentiableWithinAt,
       (show ψ_tb 0 = 0 by simp [ψ_tb, φ, M₀, div_self hM₀_pos.ne']).ge,
       g, hg_cbf, hgeq⟩⟩

end HyperbolicLaplace

end
