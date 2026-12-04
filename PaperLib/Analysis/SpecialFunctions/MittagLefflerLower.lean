module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerRational
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Optimal Inverse-Square Lower Bound for Self-Parameter Mittag-Leffler Functions

Establishes the sharp inverse-square rational lower bound
$$\frac{1}{\left(1 + \sqrt{\frac{\Gamma(1 - \alpha)}{\Gamma(1 + \alpha)}}\,z\right)^2}
  \le \Gamma(\alpha) E_{\alpha, \alpha}(-z)$$
for all $0 < \alpha < 1$ and $z \ge 0$, matching both the unit value at $z = 0$ and the exact
leading $z^{-2}$ asymptotic prefactor as $z \to \infty$. For $0 < \alpha \le 1/2$ the proof
applies Jensen's inequality to the concave function
$v \mapsto v\,\Gamma(\alpha) E_{\alpha, \alpha}(-w \sqrt{v})$ deduced from the Pollard branch-cut
representation; for $1/2 \le \alpha < 1$ it combines log-convexity of
$x \mapsto \Gamma(\alpha) E_{\alpha, \alpha}(-x)$ on small $z$ with harmonic-mean Jensen on the
branch-cut representation for large $z$, bridged by a log-convex Gamma-ratio overlap certificate.
Also proves the explicit specialization at $\alpha = 1/2$ and boundary sharpness at $\alpha = 1$.
All results are proved under standard Lean axioms.

## Main declarations

* `Real.inv_sq_le_mittagLeffler_self_neg`: optimal inverse-square lower bound for
  $\Gamma(\alpha) E_{\alpha, \alpha}(-z)$ when $0 < \alpha < 1$ and $z \ge 0$.
* `Real.inv_sq_le_mittagLeffler_self_neg_half`: explicit specialization
  $(1 + \sqrt{2}\,z)^{-2} \le \sqrt{\pi}\,E_{1/2, 1/2}(-z)$ at $\alpha = 1/2$.
* `Real.not_exists_inv_sq_le_mittagLeffler_one_one_neg`: boundary sharpness showing that no
  inverse-square rational lower bound holds at $\alpha = 1$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-! ### Section 1: Local Measure and Integrability Helpers -/

private lemma integrableOn_selfBranchCut {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u ^ α * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)) (Ioi 0) := by
  by_contra hnot
  have heq := mittagLeffler_self_neg_eq_branchCutIntegral hα0 hα1 hz
  rw [integral_undef hnot, mul_zero] at heq
  have hpos : 0 < Real.Gamma α * Real.mittagLeffler α α (-z) :=
    mul_pos (Real.Gamma_pos_of_pos hα0) (mittagLeffler_neg_pos hα0 hα1.le le_rfl hz.le)
  linarith

private lemma integrableOn_rpow_exp_neg_mittagLeffler_self_succ {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * Real.exp (-t) *
      (Real.Gamma α * mittagLeffler α α (-z * t ^ α))) (Ioi 0) := by
  by_contra hnot
  have heq := integral_rpow_exp_neg_mittagLeffler_self hα0 hα1 hz
  rw [integral_undef hnot, mul_zero] at heq
  have hpos : (0 : ℝ) < ((1 + z) ^ 2)⁻¹ := by positivity
  linarith

private noncomputable def gammaProbMeasure (s : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t : ℝ ↦
    (Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t))) : ℝ≥0∞)

private lemma isProbabilityMeasure_gammaProbMeasure {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (gammaProbMeasure s) := by
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hcoe : ∀ t > 0, (ρ t : ℝ) = (Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)) := fun t ht ↦
    Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hGs.le)
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
  have hint : Integrable (fun t : ℝ ↦ (ρ t : ℝ)) ν := by
    refine ((Real.GammaIntegral_convergent hs).const_mul (Real.Gamma s)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hcoe t ht]; ring
  constructor
  have hcast : (fun t ↦ (ρ t : ℝ≥0∞)) = fun t ↦ ENNReal.ofReal (ρ t : ℝ) :=
    funext fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
  change (ν.withDensity fun t ↦ (ρ t : ℝ≥0∞)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hcast,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
  have hval : ∫ t, (ρ t : ℝ) ∂ν = 1 := by
    have heq : ∫ t, (ρ t : ℝ) ∂ν =
        (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (s - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hcoe t ht]; ring
    rw [heq, ← Real.Gamma_eq_integral hs, inv_mul_cancel₀ hGs.ne']
  rw [hval, ENNReal.ofReal_one]

private lemma integrable_gammaProbMeasure_iff {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} :
    Integrable f (gammaProbMeasure s) ↔
      IntegrableOn (fun t : ℝ ↦ (Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)) * f t)
        (Ioi 0) := by
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hmeas : Measurable ρ :=
    ((measurable_const.mul ((measurable_id.pow_const (s - 1)).mul
      (Real.measurable_exp.comp measurable_id.neg))).real_toNNReal)
  change Integrable f ((volume.restrict (Ioi 0)).withDensity fun t ↦ (ρ t : ℝ≥0∞)) ↔ _
  rw [integrable_withDensity_iff_integrable_coe_smul hmeas]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (ρ t : ℝ) * f t = _
  rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hGs.le)
    (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))]

private lemma integral_gammaProbMeasure {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ t, f t ∂gammaProbMeasure s =
      (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) * f t := by
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hmeas : Measurable ρ :=
    ((measurable_const.mul ((measurable_id.pow_const (s - 1)).mul
      (Real.measurable_exp.comp measurable_id.neg))).real_toNNReal)
  change ∫ t, f t ∂((volume.restrict (Ioi 0)).withDensity fun t ↦ (ρ t : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hmeas, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  change (ρ t : ℝ) * f t = _
  rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hGs.le)
    (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))]
  ring

private lemma ae_gammaProbMeasure_Ioi {s : ℝ} :
    ∀ᵐ t ∂gammaProbMeasure s, t ∈ Ioi (0 : ℝ) := by
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hmeas : Measurable ρ :=
    ((measurable_const.mul ((measurable_id.pow_const (s - 1)).mul
      (Real.measurable_exp.comp measurable_id.neg))).real_toNNReal)
  change ∀ᵐ t ∂((volume.restrict (Ioi 0)).withDensity fun t ↦ (ρ t : ℝ≥0∞)), t ∈ Ioi 0
  rw [ae_withDensity_iff hmeas.coe_nnreal_ennreal]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht _
  exact ht

private lemma integrable_rpow_gammaProbMeasure {s p : ℝ} (hs : 0 < s) (hsp : 0 < s + p) :
    Integrable (fun t : ℝ ↦ t ^ p) (gammaProbMeasure s) := by
  rw [integrable_gammaProbMeasure_iff hs]
  refine ((Real.GammaIntegral_convergent hsp).const_mul (Real.Gamma s)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : t ^ (s - 1) * t ^ p = t ^ (s + p - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc (Real.Gamma s)⁻¹ * (Real.exp (-t) * t ^ (s + p - 1))
      = (Real.Gamma s)⁻¹ * Real.exp (-t) * (t ^ (s - 1) * t ^ p) := by rw [← hp]; ring
    _ = (Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)) * t ^ p := by ring

private lemma integral_rpow_gammaProbMeasure {s p : ℝ} (hs : 0 < s) (hsp : 0 < s + p) :
    ∫ t, t ^ p ∂gammaProbMeasure s = Real.Gamma (s + p) / Real.Gamma s := by
  rw [integral_gammaProbMeasure hs]
  have heq : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) * t ^ p =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (s + p - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hp : t ^ (s - 1) * t ^ p = t ^ (s + p - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc t ^ (s - 1) * Real.exp (-t) * t ^ p = Real.exp (-t) * (t ^ (s - 1) * t ^ p) := by ring
      _ = Real.exp (-t) * t ^ (s + p - 1) := by rw [hp]
  rw [heq, ← Real.Gamma_eq_integral hsp, inv_mul_eq_div]

private lemma convexOn_Ici_of_convexOn_Ioi {f : ℝ → ℝ} (hIoi : ConvexOn ℝ (Ioi 0) f)
    (hcont : ContinuousOn f (Ici 0)) : ConvexOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  have h1 : Tendsto (fun ε : ℝ ↦ f (a * (x + ε) + b * (y + ε))) (𝓝[>] 0)
      (𝓝 (f (a * x + b * y))) := by
    have hm : a * x + b * y ∈ Ici (0 : ℝ) := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    have ha' : Tendsto (fun ε : ℝ ↦ a * (x + ε) + b * (y + ε)) (𝓝[>] 0)
        (𝓝[Ici 0] (a * x + b * y)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hlin : Continuous (fun ε : ℝ ↦ a * (x + ε) + b * (y + ε)) := by fun_prop
        have h0 : a * (x + 0) + b * (y + 0) = a * x + b * y := by ring
        rw [← h0]; exact hlin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := mem_Ioi.mp hε
        exact add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb (by linarith))
    exact (hcont (a * x + b * y) hm).tendsto.comp ha'
  have h2 : Tendsto (fun ε : ℝ ↦ a * f (x + ε) + b * f (y + ε)) (𝓝[>] 0)
      (𝓝 (a * f x + b * f y)) := by
    have hxt : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝[Ici 0] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun ε : ℝ ↦ x + ε) := continuous_const.add continuous_id
        simpa only [add_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mem_Ici.mpr (add_nonneg hx0 (mem_Ioi.mp hε).le)
    have hyt : Tendsto (fun ε : ℝ ↦ y + ε) (𝓝[>] 0) (𝓝[Ici 0] y) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun ε : ℝ ↦ y + ε) := continuous_const.add continuous_id
        simpa only [add_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mem_Ici.mpr (add_nonneg hy0 (mem_Ioi.mp hε).le)
    exact (((hcont x hx).tendsto.comp hxt).const_mul a).add
      (((hcont y hy).tendsto.comp hyt).const_mul b)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := mem_Ioi.mp hε
  exact hIoi.2 (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) ha hb hab

private lemma integrableOn_exp_neg_mul_stableSubDensity {α w : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-w * u) *
      ProbabilityTheory.stableSubDensity (2 * α) u 1) (Ioi 0) := by
  by_contra hnot
  have heq := mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 hw
  rw [integral_undef hnot] at heq
  linarith [mittagLeffler_neg_pos hα0 hα1.le le_rfl hw.le]

/-! ### Section 2: Optimal Lower Bound for `Γ(α) E_{α,α}(-z)` (`0 < α < 1`) -/

private lemma concaveOn_div_sqrt_quad {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    ConcaveOn ℝ (Ioi 0) (fun v : ℝ ↦ v / (a + b * Real.sqrt v + c * v)) := by
  let f : ℝ → ℝ := fun v ↦ v / (a + b * Real.sqrt v + c * v)
  let f1 : ℝ → ℝ := fun v ↦
    (a + b * Real.sqrt v / 2) / (a + b * Real.sqrt v + c * v) ^ 2
  let f2 : ℝ → ℝ := fun v ↦
    -((b / (4 * Real.sqrt v)) * (3 * a + b * Real.sqrt v + 3 * c * v) + 2 * a * c) /
      (a + b * Real.sqrt v + c * v) ^ 3
  have hden_pos : ∀ v > 0, 0 < a + b * Real.sqrt v + c * v := fun v hv ↦ by
    have := Real.sqrt_pos.mpr hv; positivity
  have hd_base : ∀ v > 0, HasDerivAt (fun x : ℝ ↦ a + b * Real.sqrt x + c * x)
      (b * (1 / (2 * Real.sqrt v)) + c) v := fun v hv0 ↦ by
    have hsq := (Real.hasDerivAt_sqrt hv0.ne').const_mul b
    have hlin : HasDerivAt (fun x : ℝ ↦ c * x) c v := by
      simpa using (hasDerivAt_id v).const_mul c
    refine ((hsq.const_add a).add hlin).congr_deriv ?_
    ring
  have hd1 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt f (f1 v) v := fun v hv ↦ by
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    have hden_ne := (hden_pos v hv0).ne'
    refine ((hasDerivAt_id v).div (hd_base v hv0) hden_ne).congr_deriv ?_
    have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
    dsimp only [f1, id]
    rw [div_eq_div_iff (pow_ne_zero 2 hden_ne) (pow_ne_zero 2 hden_ne)]
    congr 1
    field_simp [hsv_pos.ne']
    rw [← hsq_v, Real.sqrt_sq hsv_pos.le]; ring
  have hd2 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt f1 (f2 v) v := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    have hden := hden_pos v hv0
    have hd_num : HasDerivAt (fun x : ℝ ↦ a + b * Real.sqrt x / 2)
        (b * (1 / (2 * Real.sqrt v)) / 2) v := by
      simpa using (((Real.hasDerivAt_sqrt hv0.ne').const_mul b).div_const 2).const_add a
    have hd_den : HasDerivAt (fun x : ℝ ↦ (a + b * Real.sqrt x + c * x) ^ 2)
        (2 * (a + b * Real.sqrt v + c * v) * (b * (1 / (2 * Real.sqrt v)) + c)) v := by
      refine ((hd_base v hv0).pow 2).congr_deriv ?_; ring
    refine (hd_num.div hd_den (pow_ne_zero 2 hden.ne')).congr_deriv ?_
    have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
    dsimp only [f2]
    have hnum_id : (b * (1 / (2 * Real.sqrt v)) / 2) * (a + b * Real.sqrt v + c * v) -
        (a + b * Real.sqrt v / 2) * (2 * (b * (1 / (2 * Real.sqrt v)) + c)) =
        -((b / (4 * Real.sqrt v)) * (3 * a + b * Real.sqrt v + 3 * c * v) + 2 * a * c) := by
      field_simp [hsv_pos.ne']
      rw [← hsq_v, Real.sqrt_sq hsv_pos.le]; ring
    rw [← hnum_id]; field_simp [hden.ne']
  have hf'_eq : Set.EqOn (deriv f) f1 (Ioi 0) := fun v hv ↦ (hd1 v hv).deriv
  refine concaveOn_of_deriv2_nonpos' (convex_Ioi 0)
    (fun v hv ↦ (hd1 v hv).differentiableAt.differentiableWithinAt)
    (fun v hv ↦ ((hd2 v hv).differentiableAt.differentiableWithinAt).congr hf'_eq (hf'_eq hv)) ?_
  intro v hv
  have hv0 : 0 < v := mem_Ioi.mp hv
  have hd2_eq : deriv (deriv f) v = f2 v := by
    have hev : deriv f =ᶠ[𝓝 v] f1 := by
      filter_upwards [Ioi_mem_nhds hv0] with x hx; exact (hd1 x hx).deriv
    exact (hev.deriv_eq).trans (hd2 v hv).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2_eq]
  dsimp only [f2]
  have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hden := hden_pos v hv0
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

private lemma concaveOn_mul_mittagLeffler_self_sqrt {α z : ℝ} (hα0 : 0 < α)
    (hα_half : α ≤ 1 / 2) (hz : 0 < z) :
    ConcaveOn ℝ (Ioi 0)
      (fun v : ℝ ↦ v * (Real.Gamma α * mittagLeffler α α (-z * Real.sqrt v))) := by
  have hα1 : α < 1 := by linarith
  have hcos_nn : 0 ≤ Real.cos (π * α) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hG1_α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  refine ⟨convex_Ioi 0, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hxy0 : 0 < p * x + q * y := by
    rcases hp.eq_or_lt with rfl | hp0
    · simp only [zero_mul, zero_add] at hpq ⊢; rw [hpq, one_mul]; exact hy0
    · exact add_pos_of_pos_of_nonneg (mul_pos hp0 hx0) (mul_nonneg hq hy0.le)
  have hrep : ∀ v > 0,
      v * (Real.Gamma α * mittagLeffler α α (-z * Real.sqrt v)) =
        (Real.Gamma (1 - α))⁻¹ *
          ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u) *
            (v / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt v +
              z ^ 2 * v)) := fun v hv ↦ by
    have hzv : 0 < z * Real.sqrt v := mul_pos hz (Real.sqrt_pos.mpr hv)
    rw [show -z * Real.sqrt v = -(z * Real.sqrt v) by ring,
      mittagLeffler_self_neg_eq_branchCutIntegral hα0 hα1 hzv,
      ← mul_assoc, mul_comm v, mul_assoc, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hv.le]; ring
  have hint : ∀ v > 0, IntegrableOn (fun u : ℝ ↦ u ^ α * Real.exp (-u) *
      (v / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt v +
        z ^ 2 * v))) (Ioi 0) := fun v hv ↦ by
    have hzv : 0 < z * Real.sqrt v := mul_pos hz (Real.sqrt_pos.mpr hv)
    refine ((integrableOn_selfBranchCut hα0 hα1 hzv).const_mul v).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [mul_pow, Real.sq_sqrt hv.le]; ring
  dsimp only [smul_eq_mul]
  rw [hrep x hx0, hrep y hy0, hrep (p * x + q * y) hxy0]
  have hlin : p * ((Real.Gamma (1 - α))⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u) *
        (x / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt x + z ^ 2 * x))) +
      q * ((Real.Gamma (1 - α))⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-u) *
        (y / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt y + z ^ 2 * y))) =
      (Real.Gamma (1 - α))⁻¹ * ∫ u in Ioi (0 : ℝ),
        (p * (u ^ α * Real.exp (-u) *
          (x / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt x + z ^ 2 * x))) +
        q * (u ^ α * Real.exp (-u) *
          (y / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt y + z ^ 2 * y)))) := by
    have hadd := integral_add ((hint x hx0).const_mul p) ((hint y hy0).const_mul q)
    change ∫ u in Ioi (0 : ℝ), (p * (u ^ α * Real.exp (-u) *
          (x / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt x + z ^ 2 * x))) +
        q * (u ^ α * Real.exp (-u) *
          (y / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt y + z ^ 2 * y)))) =
      (∫ u in Ioi (0 : ℝ), p * (u ^ α * Real.exp (-u) *
          (x / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt x + z ^ 2 * x)))) +
      ∫ u in Ioi (0 : ℝ), q * (u ^ α * Real.exp (-u) *
          (y / (u ^ (2 * α) + (2 * u ^ α * z * Real.cos (π * α)) * Real.sqrt y + z ^ 2 * y)))
      at hadd
    rw [hadd, integral_const_mul, integral_const_mul]; ring
  rw [hlin]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (((hint x hx0).const_mul p).add ((hint y hy0).const_mul q))
      (hint _ hxy0) measurableSet_Ioi fun u hu ↦ ?_)
    (inv_nonneg.mpr hG1_α.le)
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hconc := (concaveOn_div_sqrt_quad (a := u ^ (2 * α))
    (b := 2 * u ^ α * z * Real.cos (π * α)) (c := z ^ 2)
    (Real.rpow_pos_of_pos hu0 _)
    (by have := Real.rpow_nonneg hu0.le α; positivity)
    (sq_pos_of_pos hz)).2 hx hy hp hq hpq
  dsimp only [smul_eq_mul] at hconc
  calc p * (u ^ α * Real.exp (-u) *
          (x / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) * Real.sqrt x + z ^ 2 * x))) +
        q * (u ^ α * Real.exp (-u) *
          (y / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) * Real.sqrt y + z ^ 2 * y)))
      = u ^ α * Real.exp (-u) *
          (p * (x / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) * Real.sqrt x + z ^ 2 * x)) +
           q * (y / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) * Real.sqrt y +
             z ^ 2 * y))) := by ring
    _ ≤ u ^ α * Real.exp (-u) *
          ((p * x + q * y) / (u ^ (2 * α) +
            2 * u ^ α * z * Real.cos (π * α) * Real.sqrt (p * x + q * y) +
              z ^ 2 * (p * x + q * y))) :=
        mul_le_mul_of_nonneg_left hconc
          (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)

private lemma inv_sq_le_mittagLeffler_self_neg_of_le_half {α z : ℝ} (hα0 : 0 < α)
    (hα_half : α ≤ 1 / 2) (hz : 0 ≤ z) :
    ((1 + Real.sqrt (Real.Gamma (1 - α) / Real.Gamma (1 + α)) * z) ^ 2)⁻¹ ≤
      Real.Gamma α * Real.mittagLeffler α α (-z) := by
  have hα1 : α < 1 := by linarith
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG1_α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  rcases hz.eq_or_lt with rfl | hz0
  · simp [hGα.ne']
  · set c_inf : ℝ := Real.sqrt (Real.Gamma (1 - α) / Real.Gamma (1 + α))
    have hc_inf : 0 < c_inf := Real.sqrt_pos.mpr (div_pos hG1_α hG1α)
    set w : ℝ := c_inf * z
    have hw0 : 0 < w := mul_pos hc_inf hz0
    let μ : Measure ℝ := gammaProbMeasure (1 - α)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaProbMeasure (sub_pos.mpr hα1)
    let Φ : ℝ → ℝ := fun v ↦
      if 0 < v then v * (Real.Gamma α * mittagLeffler α α (-w * Real.sqrt v)) else 0
    have hcont : ContinuousOn (fun v ↦ -Φ v) (Ici 0) := by
      have hc_all : Continuous (fun v : ℝ ↦
          -(v * (Real.Gamma α * mittagLeffler α α (-w * Real.sqrt v)))) :=
        (continuous_id.mul (continuous_const.mul ((contDiff_mittagLeffler hα0 α).continuous.comp
          (continuous_const.mul Real.continuous_sqrt)))).neg
      refine hc_all.continuousOn.congr fun v hv ↦ ?_
      rcases (mem_Ici.mp hv).eq_or_lt with rfl | hv0
      · simp [Φ]
      · dsimp only [Φ]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hv0).elim]
    have hnegΦ_conv : ConvexOn ℝ (Ici 0) (fun v ↦ -Φ v) :=
      convexOn_Ici_of_convexOn_Ioi
        ((concaveOn_mul_mittagLeffler_self_sqrt hα0 hα_half hw0).neg.congr fun v hv ↦ by
          dsimp only [Φ, Pi.neg_apply]
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn (mem_Ioi.mp hv)).elim])
        hcont
    let f : ℝ → ℝ := fun t ↦ t ^ (2 * α)
    have hf_mem : ∀ᵐ t ∂μ, f t ∈ Ici (0 : ℝ) := by
      filter_upwards [ae_gammaProbMeasure_Ioi] with t ht
      exact Real.rpow_nonneg (mem_Ioi.mp ht).le _
    have hf_int : Integrable f μ :=
      integrable_rpow_gammaProbMeasure (sub_pos.mpr hα1) (by linarith)
    have hΦf_int : Integrable ((fun v ↦ -Φ v) ∘ f) μ := by
      rw [integrable_gammaProbMeasure_iff (sub_pos.mpr hα1)]
      refine (((integrableOn_rpow_exp_neg_mittagLeffler_self_succ hα0 hα1 hw0).const_mul
        (Real.Gamma (1 - α))⁻¹).neg).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hf_pos : 0 < f t := Real.rpow_pos_of_pos ht0 _
      have hsqrt_f : Real.sqrt (f t) = t ^ α := by
        dsimp only [f]
        rw [show 2 * α = α * (2 : ℕ) by norm_num; ring, Real.rpow_mul ht0.le, Real.rpow_natCast,
          Real.sqrt_sq (Real.rpow_nonneg ht0.le _)]
      dsimp only [Function.comp_apply, Pi.neg_apply, Φ]
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hf_pos).elim, hsqrt_f]
      have hp : t ^ (1 - α - 1) * f t = t ^ α := by
        dsimp only [f]; rw [← Real.rpow_add ht0]; congr 1; ring
      linear_combination (Real.Gamma (1 - α))⁻¹ * Real.exp (-t) *
        (Real.Gamma α * mittagLeffler α α (-w * t ^ α)) * hp
    have hjensen := hnegΦ_conv.map_integral_le hcont isClosed_Ici hf_mem hf_int hΦf_int
    have hint_f : ∫ t, f t ∂μ = Real.Gamma (1 + α) / Real.Gamma (1 - α) := by
      rw [integral_rpow_gammaProbMeasure (sub_pos.mpr hα1) (by linarith),
        show 1 - α + 2 * α = 1 + α by ring]
    have hint_Φf : ∫ t, -Φ (f t) ∂μ = -(Real.Gamma (1 + α) / Real.Gamma (1 - α)) *
        ((1 + w) ^ 2)⁻¹ := by
      rw [integral_gammaProbMeasure (sub_pos.mpr hα1)]
      have heq : (∫ t in Ioi (0 : ℝ), t ^ (1 - α - 1) * Real.exp (-t) * (-Φ (f t))) =
          -∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) *
            (Real.Gamma α * mittagLeffler α α (-w * t ^ α)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := mem_Ioi.mp ht
        have hf_pos : 0 < f t := Real.rpow_pos_of_pos ht0 _
        have hsqrt_f : Real.sqrt (f t) = t ^ α := by
          dsimp only [f]
          rw [show 2 * α = α * (2 : ℕ) by norm_num; ring, Real.rpow_mul ht0.le, Real.rpow_natCast,
            Real.sqrt_sq (Real.rpow_nonneg ht0.le _)]
        dsimp only [Φ]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hf_pos).elim, hsqrt_f]
        have hp : t ^ (1 - α - 1) * f t = t ^ α := by
          dsimp only [f]; rw [← Real.rpow_add ht0]; congr 1; ring
        linear_combination -Real.exp (-t) * (Real.Gamma α * mittagLeffler α α (-w * t ^ α)) * hp
      rw [heq, mul_neg]
      have hsub := integral_rpow_exp_neg_mittagLeffler_self hα0 hα1 hw0
      calc -((Real.Gamma (1 - α))⁻¹ *
              ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) *
                (Real.Gamma α * mittagLeffler α α (-w * t ^ α)))
          = -(Real.Gamma (1 + α) / Real.Gamma (1 - α)) *
              ((Real.Gamma (1 + α))⁻¹ *
                ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) *
                  (Real.Gamma α * mittagLeffler α α (-w * t ^ α))) := by
              rw [← neg_mul, ← mul_assoc]; congr 1; field_simp [hG1α.ne', hG1_α.ne']
        _ = -(Real.Gamma (1 + α) / Real.Gamma (1 - α)) * ((1 + w) ^ 2)⁻¹ := by rw [hsub]
    rw [hint_f, hint_Φf] at hjensen
    have hpos_ratio : 0 < Real.Gamma (1 + α) / Real.Gamma (1 - α) := div_pos hG1α hG1_α
    dsimp only [Φ] at hjensen
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hpos_ratio).elim] at hjensen
    have hsqrt_prod : c_inf * Real.sqrt (Real.Gamma (1 + α) / Real.Gamma (1 - α)) = 1 := by
      dsimp only [c_inf]
      rw [← Real.sqrt_mul (div_nonneg hG1_α.le hG1α.le),
        div_mul_div_cancel₀ hG1α.ne', div_self hG1_α.ne', Real.sqrt_one]
    have harg_eq : -w * Real.sqrt (Real.Gamma (1 + α) / Real.Gamma (1 - α)) = -z := by
      dsimp only [w]; rw [neg_mul, mul_right_comm, hsqrt_prod, one_mul]
    rw [harg_eq] at hjensen
    have hneg_le : -(Real.Gamma (1 + α) / Real.Gamma (1 - α) *
        (Real.Gamma α * mittagLeffler α α (-z))) ≤
        -(Real.Gamma (1 + α) / Real.Gamma (1 - α) * ((1 + w) ^ 2)⁻¹) := by linarith
    exact le_of_mul_le_mul_left (neg_le_neg_iff.mp hneg_le) hpos_ratio

private lemma exp_le_one_add_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Real.exp x ≤ (1 + x / 2) / (1 - x / 2) := by
  have h1x2 : 0 < 1 - x / 2 := by linarith
  rw [le_div_iff₀ h1x2]
  suffices h : 0 ≤ (1 + x / 2) - (1 - x / 2) * Real.exp x by linarith
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (1 + s / 2) - (1 - s / 2) * Real.exp s)
        ((1 - (1 - t) * Real.exp t) / 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-(1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_sub 1
    refine (h1.sub (h2.mul (Real.hasDerivAt_exp t))).congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun s : ℝ ↦ (1 + s / 2) - (1 - s / 2) * Real.exp s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous fun s : ℝ ↦ (1 + s / 2) - (1 - s / 2) * Real.exp s).continuousOn
      (fun t ht ↦ (hd t (by simpa [interior_Ici] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [(hd t ht).deriv]
    suffices hle1 : (1 - t) * Real.exp t ≤ 1 by linarith
    rcases le_or_gt 1 t with hge1 | hlt1
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le).trans zero_le_one
    · calc (1 - t) * Real.exp t
          ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t)]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simpa using hmono self_mem_Ici (mem_Ici.mpr hx0) hx0

private lemma gamma_log_convex_bounds {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    Real.Gamma (1 + α) ≤ (π / 4) ^ (1 - α) ∧
    (π / 4) ^ α ≤ Real.Gamma (1 + α) ∧
    (4 / π) ^ (2 * α - 1) ≤ Real.Gamma (1 + 2 * α) ∧
    Real.Gamma (1 + 3 * α) / Real.Gamma (1 + 2 * α) ≤ (1 + 2 * α) ^ α ∧
    Real.Gamma (2 - α) ≤ (π / 4) ^ (1 - α) ∧
    π / 4 ≤ Real.Gamma (1 + α) * Real.Gamma (2 - α) := by
  have hα0 : 0 < α := by linarith
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG12α : 0 < Real.Gamma (1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
  have hG13α : 0 < Real.Gamma (1 + 3 * α) := Real.Gamma_pos_of_pos (by positivity)
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hsq_pi4 : (Real.sqrt π / 2) ^ 2 = π / 4 := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  have hpow_pi4 : (2 - 2 * α) * Real.log (Real.sqrt π / 2) = Real.log ((π / 4) ^ (1 - α)) := by
    rw [Real.log_rpow (by positivity), ← hsq_pi4, Real.log_pow]; push_cast; ring
  have hlogG := Real.convexOn_log_Gamma
  have hG1α_ub : Real.Gamma (1 + α) ≤ (π / 4) ^ (1 - α) := by
    have hcomb : (2 - 2 * α) * (3 / 2 : ℝ) + (2 * α - 1) * 2 = 1 + α := by ring
    have hconv := (hlogG.2)
      (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3 / 2))
      (mem_Ioi.mpr zero_lt_two) (a := 2 - 2 * α) (b := 2 * α - 1)
      (by linarith) (by linarith) (by ring)
    simp only [Function.comp_apply, smul_eq_mul, hcomb, Real.Gamma_two, Real.log_one, mul_zero,
      add_zero, hG32] at hconv
    rw [hpow_pi4] at hconv
    exact (Real.log_le_log_iff hG1α (by positivity)).mp hconv
  have hG2_α_ub : Real.Gamma (2 - α) ≤ (π / 4) ^ (1 - α) := by
    have hcomb : (2 * α - 1) * (1 : ℝ) + (2 - 2 * α) * (3 / 2) = 2 - α := by ring
    have hconv := (hlogG.2)
      (mem_Ioi.mpr zero_lt_one)
      (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3 / 2)) (a := 2 * α - 1) (b := 2 - 2 * α)
      (by linarith) (by linarith) (by ring)
    simp only [Function.comp_apply, smul_eq_mul, hcomb, Real.Gamma_one, Real.log_one, mul_zero,
      zero_add, hG32] at hconv
    rw [hpow_pi4] at hconv
    exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith)) (by positivity)).mp hconv
  have hprod : π / 4 ≤ Real.Gamma (1 + α) * Real.Gamma (2 - α) := by
    have hconv := (hlogG.2)
      (mem_Ioi.mpr (by positivity : 0 < 1 + α))
      (mem_Ioi.mpr (by linarith : 0 < 2 - α)) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [Function.comp_apply, smul_eq_mul,
      show (1 / 2 : ℝ) * (1 + α) + (1 / 2 : ℝ) * (2 - α) = 3 / 2 by ring, hG32] at hconv
    rw [← Real.log_le_log_iff (by positivity)
      (mul_pos hG1α (Real.Gamma_pos_of_pos (by linarith))), ← hsq_pi4, Real.log_pow,
      Real.log_mul hG1α.ne' (Real.Gamma_pos_of_pos (by linarith)).ne']
    push_cast; linarith
  have hG1α_lb : (π / 4) ^ α ≤ Real.Gamma (1 + α) := by
    have h1 : (π / 4) ^ α * (π / 4) ^ (1 - α) = π / 4 := by
      rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
    have h2 : Real.Gamma (1 + α) * Real.Gamma (2 - α) ≤ Real.Gamma (1 + α) * (π / 4) ^ (1 - α) :=
      mul_le_mul_of_nonneg_left hG2_α_ub hG1α.le
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < (π / 4) ^ (1 - α))
  have hG12α_lb : (4 / π) ^ (2 * α - 1) ≤ Real.Gamma (1 + 2 * α) := by
    have hd_ne : 2 * α - 1 / 2 ≠ 0 := by linarith
    have hcomb : ((2 * α - 1) / (2 * α - 1 / 2)) * (3 / 2 : ℝ) +
        ((1 / 2) / (2 * α - 1 / 2)) * (1 + 2 * α) = 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd_ne]; ring
    have hsum : (2 * α - 1) / (2 * α - 1 / 2) + (1 / 2) / (2 * α - 1 / 2) = 1 := by
      rw [← add_div, div_eq_iff hd_ne]; ring
    have hconv := (hlogG.2)
      (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3 / 2))
      (mem_Ioi.mpr (by positivity : 0 < 1 + 2 * α))
      (a := (2 * α - 1) / (2 * α - 1 / 2)) (b := (1 / 2) / (2 * α - 1 / 2))
      (div_nonneg (by linarith) (by linarith)) (div_nonneg (by norm_num) (by linarith)) hsum
    simp only [Function.comp_apply, smul_eq_mul, hcomb, Real.Gamma_two, Real.log_one, hG32] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ 2 * α - 1 / 2)
    have hsimp : (2 * α - 1 / 2) *
        ((2 * α - 1) / (2 * α - 1 / 2) * Real.log (Real.sqrt π / 2) +
          (1 / 2) / (2 * α - 1 / 2) * Real.log (Real.Gamma (1 + 2 * α))) =
        (2 * α - 1) * Real.log (Real.sqrt π / 2) + (1 / 2) * Real.log (Real.Gamma (1 + 2 * α)) := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd_ne, ← mul_assoc, mul_div_cancel₀ _ hd_ne]
    rw [mul_zero, hsimp] at hmul
    have hpow_eq : Real.log ((4 / π) ^ (2 * α - 1)) =
        -2 * (2 * α - 1) * Real.log (Real.sqrt π / 2) := by
      have hsq : (Real.sqrt π / 2) ^ 2 = (4 / π)⁻¹ := by
        rw [hsq_pi4]; field_simp [Real.pi_ne_zero]
      rw [Real.log_rpow (by positivity),
        show Real.log (4 / π) = -Real.log ((4 / π)⁻¹) by rw [Real.log_inv, neg_neg],
        ← hsq, Real.log_pow]
      push_cast; ring
    rw [← Real.log_le_log_iff (by positivity) hG12α, hpow_eq]
    linarith
  have hR₃_ub : Real.Gamma (1 + 3 * α) / Real.Gamma (1 + 2 * α) ≤ (1 + 2 * α) ^ α := by
    have hcomb : (1 - α) * (1 + 2 * α) + α * (2 + 2 * α) = 1 + 3 * α := by ring
    have hconv := (hlogG.2)
      (mem_Ioi.mpr (by positivity : 0 < 1 + 2 * α))
      (mem_Ioi.mpr (by positivity : 0 < 2 + 2 * α))
      (a := 1 - α) (b := α) (by linarith) hα0.le (by ring)
    simp only [Function.comp_apply, smul_eq_mul] at hconv
    rw [hcomb] at hconv
    have hG22 : Real.Gamma (2 + 2 * α) = (1 + 2 * α) * Real.Gamma (1 + 2 * α) := by
      rw [show 2 + 2 * α = (1 + 2 * α) + 1 by ring, Real.Gamma_add_one (by positivity)]
    rw [hG22, Real.log_mul (by positivity) hG12α.ne'] at hconv
    have hsub : Real.log (Real.Gamma (1 + 3 * α) / Real.Gamma (1 + 2 * α)) ≤
        α * Real.log (1 + 2 * α) := by
      rw [Real.log_div hG13α.ne' hG12α.ne']; linarith
    rw [← Real.log_le_log_iff (div_pos hG13α hG12α) (by positivity), Real.log_rpow (by positivity)]
    exact hsub
  exact ⟨hG1α_ub, hG1α_lb, hG12α_lb, hR₃_ub, hG2_α_ub, hprod⟩

private lemma gamma_ratio_overlap_ge_half {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    let c₀ : ℝ := Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)
    let c_inf : ℝ := Real.sqrt (Real.Gamma (1 - α) / Real.Gamma (1 + α))
    let c : ℝ := -Real.cos (π * α)
    (c_inf ^ 2 * (Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α)) - 1) /
      (2 * c_inf + 2 * c * c_inf ^ 2 * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α))) ≤
      2 / c₀ - 2 / c_inf := by
  intro c₀ c_inf c
  have hα0 : 0 < α := by linarith
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG12α : 0 < Real.Gamma (1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
  have hG13α : 0 < Real.Gamma (1 + 3 * α) := Real.Gamma_pos_of_pos (by positivity)
  have hG1_α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hc₀ : 0 < c₀ := div_pos hG1α hG12α
  have hc_inf : 0 < c_inf := Real.sqrt_pos.mpr (div_pos hG1_α hG1α)
  have hc_sq : c_inf ^ 2 = Real.Gamma (1 - α) / Real.Gamma (1 + α) :=
    Real.sq_sqrt (div_nonneg hG1_α.le hG1α.le)
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    have hcos_le : Real.cos (π * α) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    linarith
  set R₂ : ℝ := Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)
  set R₃ : ℝ := Real.Gamma (1 + 3 * α) / Real.Gamma (1 + 2 * α)
  have hR₂ : 0 < R₂ := div_pos hG12α hG1α
  have hR₃ : 0 < R₃ := div_pos hG13α hG12α
  obtain ⟨hG1α_ub, hG1α_lb, hG12α_lb, hR₃_ub, hG2_α_ub, hG1α_G2_α_lb⟩ :=
    gamma_log_convex_bounds hα_half hα1
  set u : ℝ := Real.sqrt (1 - α)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (sub_pos.mpr hα1)
  have hu_sq : u ^ 2 = 1 - α := Real.sq_sqrt (sub_nonneg.mpr hα1.le)
  have hu_le1 : u ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hG2_α_eq : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne')]
  have hpi4_inv : (π / 4 : ℝ) = (4 / π)⁻¹ := by field_simp [Real.pi_ne_zero]
  have hKR₂_lb : (2 / Real.sqrt π) / u ≤ c_inf * R₂ := by
    have hR₂_lb : (4 / π) ^ α ≤ R₂ := by
      dsimp only [R₂]; rw [le_div_iff₀ hG1α]
      calc (4 / π) ^ α * Real.Gamma (1 + α)
          ≤ (4 / π) ^ α * (π / 4) ^ (1 - α) :=
            mul_le_mul_of_nonneg_left hG1α_ub (by positivity)
        _ = (4 / π) ^ (2 * α - 1) := by
            rw [hpi4_inv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_add (by positivity)]
            congr 1; ring
        _ ≤ Real.Gamma (1 + 2 * α) := hG12α_lb
    have hK_lb : (4 / π) ^ (1 / 2 - α) / u ≤ c_inf := by
      rw [div_le_iff₀ hu0, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, hu_sq, hc_sq,
        div_mul_eq_mul_div, le_div_iff₀ hG1α, mul_comm (Real.Gamma (1 - α)), ← hG2_α_eq,
        ← mul_le_mul_iff_of_pos_right hG1α, mul_assoc, mul_comm (Real.Gamma (2 - α))]
      calc ((4 / π) ^ (1 / 2 - α)) ^ 2 * (Real.Gamma (1 + α) * Real.Gamma (1 + α))
          ≤ ((4 / π) ^ (1 / 2 - α)) ^ 2 * ((π / 4) ^ (1 - α) * (π / 4) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hG1α_ub hG1α_ub hG1α.le (by positivity)) (by positivity)
        _ = π / 4 := by
            rw [← Real.rpow_natCast ((4 / π) ^ (1 / 2 - α)), ← Real.rpow_mul (by positivity),
              hpi4_inv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← mul_assoc, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            have hexp : (1 / 2 - α) * (2 : ℕ) + -(1 - α) + -(1 - α) = -1 := by push_cast; ring
            rw [hexp, Real.rpow_neg_one]
        _ ≤ Real.Gamma (1 + α) * Real.Gamma (2 - α) := hG1α_G2_α_lb
    calc (2 / Real.sqrt π) / u
        = ((4 / π) ^ (1 / 2 - α) / u) * (4 / π) ^ α := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add (by positivity),
              show 1 / 2 - α + α = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow,
              Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      _ ≤ c_inf * R₂ := mul_le_mul hK_lb hR₂_lb (by positivity) hc_inf.le
  have huKR₃_ub : u * (c_inf * R₃) ≤
      Real.sqrt 2 * (1 + (1 - 2 * u ^ 2) / 4) *
        ((1 - (1 - 2 * u ^ 2) / 2) + ((1 - 2 * u ^ 2) / 2) * (4 / π) * (2 + (1 - 2 * u ^ 2))) := by
    have huK_ub : u * c_inf ≤ (4 / π) ^ (α - 1 / 2) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, hu_sq, hc_sq,
        mul_div_assoc', div_le_iff₀ hG1α, ← hG2_α_eq]
      calc Real.Gamma (2 - α)
          ≤ (π / 4) ^ (1 - α) := hG2_α_ub
        _ = ((4 / π) ^ (α - 1 / 2)) ^ 2 * (π / 4) ^ α := by
            rw [← Real.rpow_natCast ((4 / π) ^ (α - 1 / 2)), ← Real.rpow_mul (by positivity),
              hpi4_inv, Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_add (by positivity)]
            congr 1; push_cast; ring
        _ ≤ ((4 / π) ^ (α - 1 / 2)) ^ 2 * Real.Gamma (1 + α) :=
            mul_le_mul_of_nonneg_left hG1α_lb (by positivity)
    set s : ℝ := 1 - 2 * u ^ 2
    have hs_eq : s = 2 * α - 1 := by dsimp only [s]; linarith only [hu_sq]
    have hs0 : 0 ≤ s := by linarith only [hs_eq, hα_half]
    have hs1 : s ≤ 1 := by linarith only [hs_eq, hα1]
    have hprod_rpow : (4 / π) ^ (α - 1 / 2) * (1 + 2 * α) ^ α =
        Real.sqrt (2 + s) * ((4 / π) * (2 + s)) ^ (s / 2) := by
      have h2s : 2 + s = 1 + 2 * α := by linarith only [hs_eq]
      rw [h2s, Real.sqrt_eq_rpow,
        Real.mul_rpow (by positivity) (by positivity),
        mul_left_comm, ← Real.rpow_add (by positivity),
        show α - 1 / 2 = s / 2 by linarith only [hs_eq],
        show 1 / 2 + s / 2 = α by linarith only [hs_eq]]
    have hsqrt_le : Real.sqrt (2 + s) ≤ Real.sqrt 2 * (1 + s / 4) := by
      rw [show 2 + s = 2 * (1 + s / 2) by ring, Real.sqrt_mul (by norm_num)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by linarith only [hs0])]
      nlinarith only [hs0]
    have hamgm : ((4 / π) * (2 + s)) ^ (s / 2) ≤
        (1 - s / 2) + (s / 2) * (4 / π) * (2 + s) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by linarith only [hs1] : 0 ≤ 1 - s / 2)
        (by linarith only [hs0] : 0 ≤ s / 2) zero_le_one
        (by positivity : 0 ≤ (4 / π) * (2 + s)) (by ring)
      rw [Real.one_rpow, one_mul] at hgm
      linarith only [hgm]
    calc u * (c_inf * R₃)
        = (u * c_inf) * R₃ := by ring
      _ ≤ (4 / π) ^ (α - 1 / 2) * (1 + 2 * α) ^ α :=
          mul_le_mul huK_ub hR₃_ub hR₃.le (by positivity)
      _ = Real.sqrt (2 + s) * ((4 / π) * (2 + s)) ^ (s / 2) := hprod_rpow
      _ ≤ (Real.sqrt 2 * (1 + s / 4)) * ((1 - s / 2) + (s / 2) * (4 / π) * (2 + s)) :=
          mul_le_mul hsqrt_le hamgm (by positivity) (by positivity)
  have hc_lb : 1 - 2 * u ^ 2 ≤ c := by
    have hsin_eq : Real.sin (π * (α - 1 / 2)) = c := by
      dsimp only [c]
      rw [show π * (α - 1 / 2) = π * α - π / 2 by ring, Real.sin_sub_pi_div_two]
    have hconc := (strictConcaveOn_sin_Icc.concaveOn.2)
      (mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (mem_Icc.mpr ⟨Real.pi_div_two_pos.le, by linarith only [Real.pi_pos]⟩)
      (a := 2 - 2 * α) (b := 2 * α - 1)
      (by linarith only [hα1]) (by linarith only [hα_half]) (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_two, mul_one]
      at hconc
    rw [show (2 * α - 1) * (π / 2) = π * (α - 1 / 2) by ring, hsin_eq] at hconc
    linarith only [hconc, hu_sq]
  have hpi_gt : (157 / 50 : ℝ) < π := by linarith only [Real.pi_gt_d2]
  have hpi_lt : π < 63 / 20 := by linarith only [Real.pi_lt_d2]
  have hsqrt_pi_pos : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_pi_lt : Real.sqrt π < 71 / 40 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hpi_lt]
  have hsqrt_2_lt : Real.sqrt 2 < 99 / 70 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_le_2div : u ≤ 2 / Real.sqrt π := by
    rw [le_div_iff₀ hsqrt_pi_pos]
    calc u * Real.sqrt π ≤ 1 * Real.sqrt π := mul_le_mul_of_nonneg_right hu_le1 hsqrt_pi_pos.le
      _ ≤ 2 := by linarith only [hsqrt_pi_lt]
  have hKR₂_ge1 : 1 ≤ c_inf * R₂ := by
    have h1 : (1 : ℝ) ≤ (2 / Real.sqrt π) / u :=
      (le_div_iff₀ hu0).mpr (by linarith only [hu_le_2div])
    exact h1.trans hKR₂_lb
  have hpoly_pos : 0 ≤ 4 * (c_inf * R₂ - 1) * c + 4 - c_inf * R₃ - 3 / (c_inf * R₂) := by
    rw [← mul_nonneg_iff_of_pos_right hu0]
    have ht1 : 4 * (2 / Real.sqrt π - u) * (1 - 2 * u ^ 2) ≤
        4 * (c_inf * R₂ - 1) * c * u := by
      have h1 : 2 / Real.sqrt π - u ≤ (c_inf * R₂ - 1) * u := by
        have h2 := (div_le_iff₀ hu0).mp hKR₂_lb; linarith only [h2]
      calc 4 * (2 / Real.sqrt π - u) * (1 - 2 * u ^ 2)
          ≤ 4 * ((c_inf * R₂ - 1) * u) * c :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_four) hc_lb
              (by linarith only [hu_sq, hα_half]) (by positivity)
        _ = 4 * (c_inf * R₂ - 1) * c * u := by ring
    have ht3 : 3 / (c_inf * R₂) * u ≤ (3 * Real.sqrt π / 2) * u ^ 2 := by
      have h1 : 3 / (c_inf * R₂) ≤ 3 * Real.sqrt π / 2 * u := by
        rw [div_le_iff₀ (by positivity)]
        have h2 := (div_le_iff₀ hu0).mp hKR₂_lb
        have hsp : Real.sqrt π * (2 / Real.sqrt π) = 2 :=
          mul_div_cancel₀ 2 hsqrt_pi_pos.ne'
        nlinarith only [h2, hsp, hu0, hsqrt_pi_pos]
      nlinarith only [h1, hu0]
    have hrat_coef1 : (80 / 71 : ℝ) ≤ 2 / Real.sqrt π := by
      rw [div_le_div_iff₀ (by norm_num) hsqrt_pi_pos]; linarith only [hsqrt_pi_lt]
    have hrat_coef2 : (4 / π : ℝ) ≤ 200 / 157 := by
      rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith only [hpi_gt]
    set s : ℝ := 1 - 2 * u ^ 2
    have hs_nn : 0 ≤ s := by dsimp only [s]; linarith only [hu_sq, hα_half]
    have hs_le1 : s ≤ 1 := by dsimp only [s]; nlinarith only [sq_nonneg u]
    have hterm_a : 4 * (80 / 71 - u) * s ≤ 4 * (2 / Real.sqrt π - u) * s := by
      nlinarith only [hrat_coef1, hs_nn]
    have hterm_b : u * (c_inf * R₃) ≤
        (99 / 70) * (1 + s / 4) * ((1 - s / 2) + (s / 2) * (200 / 157) * (2 + s)) := by
      refine huKR₃_ub.trans ?_
      have h1 : Real.sqrt 2 * (1 + s / 4) ≤ (99 / 70) * (1 + s / 4) := by
        nlinarith only [hsqrt_2_lt, hs_nn]
      have h2 : (1 - s / 2) + (s / 2) * (4 / π) * (2 + s) ≤
          (1 - s / 2) + (s / 2) * (200 / 157) * (2 + s) :=
        add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_coef2
          (by linarith only [hs_nn] : 0 ≤ s / 2)) (by linarith only [hs_nn] : 0 ≤ 2 + s)) _
      have h2_nn : 0 ≤ (1 - s / 2) + (s / 2) * (4 / π) * (2 + s) := by
        have : 0 ≤ (s / 2) * (4 / π) * (2 + s) := by positivity
        linarith only [hs_le1, this]
      exact mul_le_mul h1 h2 h2_nn (by positivity)
    have hterm_c : (3 * Real.sqrt π / 2) * u ^ 2 ≤ (3 * (71 / 40) / 2) * u ^ 2 := by
      nlinarith only [hsqrt_pi_lt, sq_nonneg u]
    have hq1 : 0 ≤ (-(9 / 50) + (17 / 25) * u + (9 / 25) * u ^ 2 - (34 / 25) * u ^ 3) ^ 2 :=
      sq_nonneg _
    have hq2 : 0 ≤ u * ((32 / 25) - (54 / 25) * u) ^ 2 := mul_nonneg hu0.le (sq_nonneg _)
    have hq3 : 0 ≤ s * (-(21 / 50) + (33 / 20) * u - (3 / 20) * u ^ 2) ^ 2 :=
      mul_nonneg hs_nn (sq_nonneg _)
    have hq4 : 0 ≤ s * ((3 / 200) * (1 - u) ^ 2 + (16277 / 10990000) * u ^ 4 +
        (27 / 5000) * u ^ 3) := mul_nonneg hs_nn (by positivity)
    have hq5 : 0 ≤ (1 / 50) * (u ^ 2 - 1 / 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hq6 : 0 ≤ (15339 / 5495000) * u ^ 4 + (8 / 625) * u ^ 3 +
        (453293 / 97536250) * u ^ 2 + (14 / 625) * u + 12674023 / 780290000 := by positivity
    have hid : 4 * (80 / 71 - u) * s + 4 * u -
          (99 / 70) * (1 + s / 4) * ((1 - s / 2) + (s / 2) * (200 / 157) * (2 + s)) -
          (3 * (71 / 40) / 2) * u ^ 2 =
        (-(9 / 50) + (17 / 25) * u + (9 / 25) * u ^ 2 - (34 / 25) * u ^ 3) ^ 2 +
        u * ((32 / 25) - (54 / 25) * u) ^ 2 +
        s * (-(21 / 50) + (33 / 20) * u - (3 / 20) * u ^ 2) ^ 2 +
        s * ((3 / 200) * (1 - u) ^ 2 + (16277 / 10990000) * u ^ 4 + (27 / 5000) * u ^ 3) +
        (1 / 50) * (u ^ 2 - 1 / 2) ^ 2 +
        ((15339 / 5495000) * u ^ 4 + (8 / 625) * u ^ 3 +
          (453293 / 97536250) * u ^ 2 + (14 / 625) * u + 12674023 / 780290000) := by
      dsimp only [s]; ring
    have hcert : 0 ≤ 4 * (80 / 71 - u) * s + 4 * u -
        (99 / 70) * (1 + s / 4) * ((1 - s / 2) + (s / 2) * (200 / 157) * (2 + s)) -
        (3 * (71 / 40) / 2) * u ^ 2 := by
      rw [hid]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hq1 hq2) hq3) hq4) hq5) hq6
    dsimp only [s] at hterm_a hterm_b hcert
    have hmid1 : 4 * (80 / 71 - u) * (1 - 2 * u ^ 2) + 4 * u -
        (99 / 70) * (1 + (1 - 2 * u ^ 2) / 4) *
          ((1 - (1 - 2 * u ^ 2) / 2) + ((1 - 2 * u ^ 2) / 2) * (200 / 157) *
            (2 + (1 - 2 * u ^ 2))) -
        (3 * (71 / 40) / 2) * u ^ 2 ≤
        4 * (2 / Real.sqrt π - u) * (1 - 2 * u ^ 2) + 4 * u -
        u * (c_inf * R₃) - (3 * Real.sqrt π / 2) * u ^ 2 := by
      linarith only [hterm_a, hterm_b, hterm_c]
    have hmid2 : 4 * (2 / Real.sqrt π - u) * (1 - 2 * u ^ 2) + 4 * u -
        u * (c_inf * R₃) - (3 * Real.sqrt π / 2) * u ^ 2 ≤
        (4 * (c_inf * R₂ - 1) * c + 4 - c_inf * R₃ - 3 / (c_inf * R₂)) * u := by
      have hrew : (4 * (c_inf * R₂ - 1) * c + 4 - c_inf * R₃ - 3 / (c_inf * R₂)) * u =
          4 * (c_inf * R₂ - 1) * c * u + 4 * u - u * (c_inf * R₃) -
            3 / (c_inf * R₂) * u := by ring
      rw [hrew]; linarith only [ht1, ht3]
    exact hcert.trans (hmid1.trans hmid2)
  have hden_pos : 0 < 2 * c_inf + 2 * c * c_inf ^ 2 * R₂ := by positivity
  rw [div_le_iff₀ hden_pos]
  have hrhs_eq : (2 / c₀ - 2 / c_inf) * (2 * c_inf + 2 * c * c_inf ^ 2 * R₂) -
      (c_inf ^ 2 * (Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α)) - 1) =
      (c_inf * R₂) * (4 * (c_inf * R₂ - 1) * c + 4 - c_inf * R₃ - 3 / (c_inf * R₂)) := by
    have hc₀_inv : c₀⁻¹ = R₂ := by dsimp only [c₀, R₂]; rw [inv_div]
    have hM₃ : Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α) = R₂ * R₃ := by
      dsimp only [R₂, R₃]; field_simp [hG1α.ne', hG12α.ne']
    rw [hM₃, show 2 / c₀ = 2 * R₂ by rw [div_eq_mul_inv, hc₀_inv]]
    field_simp [hc_inf.ne', hR₂.ne']; ring
  have hdiff_nn : 0 ≤ (c_inf * R₂) *
      (4 * (c_inf * R₂ - 1) * c + 4 - c_inf * R₃ - 3 / (c_inf * R₂)) :=
    mul_nonneg (by positivity) hpoly_pos
  linarith only [hdiff_nn, hrhs_eq]

private lemma log_convexOn_mittagLeffler_self_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ Real.log (Real.Gamma α * mittagLeffler α α (-x))) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let F : ℝ → ℝ := fun x ↦ Real.Gamma α * mittagLeffler α α (-x)
  have hF_pos : ∀ x ≥ 0, 0 < F x := fun x hx ↦
    mul_pos hGα (mittagLeffler_neg_pos hα0 hα1.le le_rfl hx)
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt F (-Real.Gamma α * prabhakar α (2 * α) 2 (-x)) x := fun x ↦ by
    have hd := ((hasDerivAt_mittagLeffler hα0 α (-x)).comp x (hasDerivAt_neg x)).const_mul
      (Real.Gamma α)
    refine hd.congr_deriv ?_
    rw [show α + α = 2 * α by ring]; ring
  let η : ℝ → ℝ := fun u ↦ ProbabilityTheory.stableSubDensity (2 * α) u 1
  have hη_nn : ∀ u, 0 ≤ η u := fun u ↦ ProbabilityTheory.stableSubDensity_nonneg _ _ _
  have hint_exp : ∀ δ > 0, IntegrableOn (fun u : ℝ ↦ Real.exp (-δ * u) * η u) (Ioi 0) :=
    fun δ hδ ↦ integrableOn_exp_neg_mul_stableSubDensity hα0 hα1 hδ
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Ioi 0)) := by
    have h1 := ((Real.measurable_exp.comp
      ((measurable_const (a := (1 : ℝ))).mul measurable_id)).aestronglyMeasurable
      (μ := volume.restrict (Ioi 0))).mul (hint_exp 1 zero_lt_one).aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.mul_apply, Function.comp_apply, id_eq, one_mul, neg_one_mul]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hdom : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ C > 0, ∀ u > 0, u ^ n * Real.exp (-δ * u) ≤ C := by
    intro n δ hδ
    refine ⟨(n.factorial : ℝ) / δ ^ n, by positivity, fun u hu ↦ ?_⟩
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hδ.le hu.le) (n + 1)
    have hterm : (δ * u) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (δ * u) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (δ * u) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hle : (δ * u) ^ n ≤ (n.factorial : ℝ) * Real.exp (δ * u) :=
      (div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp (hterm.trans hsum)
    have hle' : (δ * u) ^ n * Real.exp (-(δ * u)) ≤ (n.factorial : ℝ) := by
      calc (δ * u) ^ n * Real.exp (-(δ * u))
          ≤ ((n.factorial : ℝ) * Real.exp (δ * u)) * Real.exp (-(δ * u)) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = (n.factorial : ℝ) * (Real.exp (δ * u) * Real.exp (-(δ * u))) := by ring
        _ = (n.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [mul_pow, ← neg_mul] at hle'; rw [le_div_iff₀ (pow_pos hδ n)]; linarith
  have hderiv_lap : ∀ w > 0,
      HasDerivAt (fun s : ℝ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * η u)
        (∫ u in Ioi (0 : ℝ), -u * Real.exp (-w * u) * η u) w := fun w hw0 ↦ by
    obtain ⟨C, _, hbd⟩ := hdom 1 (w / 4) (by positivity)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u ↦ Real.exp (-s * u) * η u) (F' := fun s u ↦ -u * Real.exp (-s * u) * η u)
      (bound := fun u ↦ C * (Real.exp (-(w / 4) * u) * η u))
      (Metric.ball_mem_nhds w (half_pos hw0))
      (Eventually.of_forall fun _ ↦
        ((Real.measurable_exp.comp
          (measurable_const.mul measurable_id)).aestronglyMeasurable).mul hη_meas)
      (hint_exp w hw0)
      (((measurable_id.neg.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hη_meas)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
        have hu0 : 0 < u := mem_Ioi.mp hu
        have hs_ge : w / 2 ≤ s := by
          rw [Metric.mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
        rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hu0.le,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (hη_nn u)]
        calc u * Real.exp (-s * u) * η u
            ≤ (u * (Real.exp (-(w / 4) * u) * Real.exp (-(w / 4) * u))) * η u := by
              rw [← Real.exp_add]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith)) hu0.le) (hη_nn u)
          _ = (u ^ 1 * Real.exp (-(w / 4) * u)) * (Real.exp (-(w / 4) * u) * η u) := by ring
          _ ≤ C * (Real.exp (-(w / 4) * u) * η u) :=
              mul_le_mul_of_nonneg_right (hbd u hu0)
                (mul_nonneg (Real.exp_pos _).le (hη_nn u)))
      ((hint_exp (w / 4) (by positivity)).const_mul C)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
        have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * u)) (-u * Real.exp (-s * u)) s := by
          refine ((hasDerivAt_id s).neg.mul_const u).exp.congr_deriv ?_
          simp only [Pi.neg_apply, id_eq]; ring
        exact hd.mul_const (η u))).2
  have hd1_id : ∀ w > 0, Real.Gamma α * ∫ u in Ioi (0 : ℝ), -u * Real.exp (-w * u) * η u =
      -Real.Gamma α * prabhakar α (2 * α) 2 (-w) := fun w hw0 ↦ by
    have hfun : F =ᶠ[𝓝 w]
        fun s : ℝ ↦ Real.Gamma α * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * η u := by
      filter_upwards [Ioi_mem_nhds hw0] with s hs
      dsimp only [F, η]
      rw [mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 (mem_Ioi.mp hs)]
    exact (((hderiv_lap w hw0).const_mul (Real.Gamma α)).congr_of_eventuallyEq hfun).unique
      (hF_deriv w)
  have hlogF_Ioi : ConvexOn ℝ (Ioi 0) (fun x ↦ Real.log (F x)) := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
      (fun x hx ↦
        ((hF_deriv x).differentiableAt.log
          (hF_pos x (mem_Ioi.mp hx).le).ne').differentiableWithinAt)
      ?_ fun x hx ↦ ?_
    · have heq_d : Set.EqOn (deriv (fun t ↦ Real.log (F t)))
          (fun t ↦ (-Real.Gamma α * prabhakar α (2 * α) 2 (-t)) / F t) (Ioi 0) := fun t ht ↦
        ((hF_deriv t).log (hF_pos t (mem_Ioi.mp ht).le).ne').deriv
      refine fun t ht ↦ (((((hasDerivAt_prabhakar hα0 (2 * α) 2 (-t)).comp t
        (hasDerivAt_neg t)).const_mul (-Real.Gamma α)).div (hF_deriv t)
          (hF_pos t (mem_Ioi.mp ht).le).ne').differentiableAt.differentiableWithinAt).congr
        heq_d (heq_d ht)
    · have hx0 : 0 < x := mem_Ioi.mp hx
      have hev : deriv (fun t ↦ Real.log (F t)) =ᶠ[𝓝 x]
          fun t ↦ (-Real.Gamma α * prabhakar α (2 * α) 2 (-t)) / F t := by
        filter_upwards [Ioi_mem_nhds hx0] with t ht
        exact ((hF_deriv t).log (hF_pos t (mem_Ioi.mp ht).le).ne').deriv
      have hd2 := (((hasDerivAt_prabhakar hα0 (2 * α) 2 (-x)).comp x
        (hasDerivAt_neg x)).const_mul (-Real.Gamma α)).div (hF_deriv x)
          (hF_pos x hx0.le).ne'
      rw [Function.iterate_succ_apply', Function.iterate_one, hev.deriv_eq]
      have hd2' : HasDerivAt (fun t : ℝ ↦ -Real.Gamma α * prabhakar α (2 * α) 2 (-t) / F t)
          ((-Real.Gamma α * (2 * prabhakar α (α + 2 * α) (2 + 1) (-x) * -1) * F x -
              -Real.Gamma α * prabhakar α (2 * α) 2 (-x) *
                (-Real.Gamma α * prabhakar α (2 * α) 2 (-x))) / F x ^ 2) x := hd2
      rw [hd2'.deriv]
      obtain ⟨C₁, _, hbd1⟩ := hdom 1 (x / 4) (by positivity)
      obtain ⟨C₂, _, hbd2⟩ := hdom 2 (x / 4) (by positivity)
      have hint1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-x * u) * η u) (Ioi 0) :=
        ((hint_exp (x / 4) (by positivity)).const_mul C₁).mono'
          (((measurable_id.mul (Real.measurable_exp.comp
            (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hη_meas)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
            have hu0 : 0 < u := mem_Ioi.mp hu
            rw [norm_mul, norm_mul, Real.norm_of_nonneg hu0.le,
              Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (hη_nn u)]
            calc u * Real.exp (-x * u) * η u
                ≤ (u * (Real.exp (-(x / 4) * u) * Real.exp (-(x / 4) * u))) * η u := by
                  rw [← Real.exp_add]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (by nlinarith)) hu0.le) (hη_nn u)
              _ = (u ^ 1 * Real.exp (-(x / 4) * u)) * (Real.exp (-(x / 4) * u) * η u) := by ring
              _ ≤ C₁ * (Real.exp (-(x / 4) * u) * η u) :=
                  mul_le_mul_of_nonneg_right (hbd1 u hu0)
                    (mul_nonneg (Real.exp_pos _).le (hη_nn u)))
      have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-x * u) * η u) (Ioi 0) :=
        ((hint_exp (x / 4) (by positivity)).const_mul C₂).mono'
          ((((measurable_id.pow_const 2).mul (Real.measurable_exp.comp
            (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hη_meas)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
            have hu0 : 0 < u := mem_Ioi.mp hu
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg u),
              Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (hη_nn u)]
            calc u ^ 2 * Real.exp (-x * u) * η u
                ≤ (u ^ 2 * (Real.exp (-(x / 4) * u) * Real.exp (-(x / 4) * u))) * η u := by
                  rw [← Real.exp_add]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg u)) (hη_nn u)
              _ = (u ^ 2 * Real.exp (-(x / 4) * u)) * (Real.exp (-(x / 4) * u) * η u) := by ring
              _ ≤ C₂ * (Real.exp (-(x / 4) * u) * η u) :=
                  mul_le_mul_of_nonneg_right (hbd2 u hu0)
                    (mul_nonneg (Real.exp_pos _).le (hη_nn u)))
      have hd_int2 : HasDerivAt (fun w : ℝ ↦ ∫ u in Ioi (0 : ℝ), -u * Real.exp (-w * u) * η u)
          (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-x * u) * η u) x := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun w u ↦ -u * Real.exp (-w * u) * η u)
          (F' := fun w u ↦ u ^ 2 * Real.exp (-w * u) * η u)
          (bound := fun u ↦ C₂ * (Real.exp (-(x / 4) * u) * η u))
          (Metric.ball_mem_nhds x (half_pos hx0))
          (Eventually.of_forall fun _ ↦
            ((measurable_id.neg.mul (Real.measurable_exp.comp
              (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hη_meas)
          (hint1.neg.congr_fun (fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioi)
          ((((measurable_id.pow_const 2).mul (Real.measurable_exp.comp
            (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hη_meas)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
            have hu0 : 0 < u := mem_Ioi.mp hu
            have hw_ge : x / 2 ≤ w := by
              rw [Metric.mem_ball, Real.dist_eq] at hw; linarith [(abs_lt.mp hw).1]
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg u),
              Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (hη_nn u)]
            calc u ^ 2 * Real.exp (-w * u) * η u
                ≤ (u ^ 2 * (Real.exp (-(x / 4) * u) * Real.exp (-(x / 4) * u))) * η u := by
                  rw [← Real.exp_add]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg u)) (hη_nn u)
              _ = (u ^ 2 * Real.exp (-(x / 4) * u)) * (Real.exp (-(x / 4) * u) * η u) := by ring
              _ ≤ C₂ * (Real.exp (-(x / 4) * u) * η u) :=
                  mul_le_mul_of_nonneg_right (hbd2 u hu0)
                    (mul_nonneg (Real.exp_pos _).le (hη_nn u)))
          ((hint_exp (x / 4) (by positivity)).const_mul C₂)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ w _
            have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * u)) (-u * Real.exp (-w * u)) w := by
              refine ((hasDerivAt_id w).neg.mul_const u).exp.congr_deriv ?_
              simp only [Pi.neg_apply, id_eq]; ring
            refine ((hd.const_mul (-u)).mul_const (η u)).congr_deriv ?_; ring)).2
      have hfun2 :
          (fun w : ℝ ↦ -Real.Gamma α * prabhakar α (2 * α) 2 (-w)) =ᶠ[𝓝 x]
          fun w : ℝ ↦ Real.Gamma α * ∫ u in Ioi (0 : ℝ), -u * Real.exp (-w * u) * η u := by
        filter_upwards [Ioi_mem_nhds hx0] with w hw
        exact (hd1_id w (mem_Ioi.mp hw)).symm
      have hd2_eq : Real.Gamma α * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-x * u) * η u =
          -Real.Gamma α * (2 * prabhakar α (α + 2 * α) (2 + 1) (-x) * -1) := by
        refine ((hd_int2.const_mul (Real.Gamma α)).congr_of_eventuallyEq hfun2).unique ?_
        have hd := ((hasDerivAt_prabhakar hα0 (2 * α) 2 (-x)).comp x
          (hasDerivAt_neg x)).const_mul (-Real.Gamma α)
        refine hd.congr_deriv ?_; ring
      have hI0 : Real.Gamma α * ∫ u in Ioi (0 : ℝ), Real.exp (-x * u) * η u = F x := by
        dsimp only [F, η]
        rw [mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 hx0]
      set A₀ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-x * u) * η u
      set A₁ : ℝ := ∫ u in Ioi (0 : ℝ), u * Real.exp (-x * u) * η u
      set A₂ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-x * u) * η u
      have hA₁ : (∫ u in Ioi (0 : ℝ), -u * Real.exp (-x * u) * η u) = -A₁ := by
        dsimp only [A₁]; rw [← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
      have hint0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-x * u) * η u) (Ioi 0) := hint_exp x hx0
      have hquad_nn : ∀ t : ℝ, 0 ≤ A₀ * t ^ 2 - 2 * A₁ * t + A₂ := fun t ↦ by
        have hnn : 0 ≤ ∫ u in Ioi (0 : ℝ),
            (t ^ 2 * (Real.exp (-x * u) * η u) - 2 * t * (u * Real.exp (-x * u) * η u) +
              u ^ 2 * Real.exp (-x * u) * η u) := by
          refine setIntegral_nonneg measurableSet_Ioi fun u _ ↦ ?_
          have : t ^ 2 * (Real.exp (-x * u) * η u) - 2 * t * (u * Real.exp (-x * u) * η u) +
              u ^ 2 * Real.exp (-x * u) * η u =
              (t - u) ^ 2 * Real.exp (-x * u) * η u := by ring
          rw [this]; exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hη_nn u)
        have hi1 := integral_add ((hint0.const_mul (t ^ 2)).sub (hint1.const_mul (2 * t))) hint2
        have hi2 := integral_sub (hint0.const_mul (t ^ 2)) (hint1.const_mul (2 * t))
        simp only [Pi.sub_apply] at hi1 hi2
        rw [hi1, hi2, integral_const_mul, integral_const_mul] at hnn
        dsimp only [A₀, A₁, A₂]; linarith
      have hcs : A₁ ^ 2 ≤ A₀ * A₂ := by
        rcases (show 0 ≤ A₀ from setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (hη_nn _)).eq_or_lt with hA₀0 | hA₀_pos
        · have hA₁0 : A₁ = 0 := by
            by_contra hne
            have h := hquad_nn ((A₂ + 1) / (2 * A₁))
            rw [← hA₀0, zero_mul, zero_sub] at h
            have hsimp : 2 * A₁ * ((A₂ + 1) / (2 * A₁)) = A₂ + 1 :=
              mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
            linarith
          rw [hA₁0, ← hA₀0]; norm_num
        · have h := hquad_nn (A₁ / A₀)
          have hsimp : A₀ * (A₁ / A₀) ^ 2 - 2 * A₁ * (A₁ / A₀) + A₂ =
              (A₀ * A₂ - A₁ ^ 2) / A₀ := by field_simp [hA₀_pos.ne']; ring
          rw [hsimp, div_nonneg_iff] at h
          rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
          · linarith
          · linarith
      have h1_eq := hd1_id x hx0
      rw [hA₁] at h1_eq
      refine div_nonneg ?_ (sq_nonneg _)
      rw [← hI0, ← h1_eq, ← hd2_eq]
      have hGα_sq : 0 ≤ Real.Gamma α ^ 2 := sq_nonneg _
      nlinarith
  have hlogF_cont : ContinuousOn (fun x ↦ Real.log (F x)) (Ici 0) :=
    ((continuous_const.mul ((contDiff_mittagLeffler hα0 α).continuous.comp
      continuous_neg)).continuousOn).log fun x hx ↦ (hF_pos x (mem_Ici.mp hx)).ne'
  exact convexOn_Ici_of_convexOn_Ioi hlogF_Ioi hlogF_cont

private lemma inv_sq_le_mittagLeffler_self_neg_of_ge_half {α z : ℝ} (hα_half : 1 / 2 ≤ α)
    (hα1 : α < 1) (hz : 0 ≤ z) :
    ((1 + Real.sqrt (Real.Gamma (1 - α) / Real.Gamma (1 + α)) * z) ^ 2)⁻¹ ≤
      Real.Gamma α * Real.mittagLeffler α α (-z) := by
  have hα0 : 0 < α := by linarith
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG12α : 0 < Real.Gamma (1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
  have hG13α : 0 < Real.Gamma (1 + 3 * α) := Real.Gamma_pos_of_pos (by positivity)
  have hG1_α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  set c₀ : ℝ := Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)
  set c_inf : ℝ := Real.sqrt (Real.Gamma (1 - α) / Real.Gamma (1 + α))
  set c : ℝ := -Real.cos (π * α)
  have hc₀ : 0 < c₀ := div_pos hG1α hG12α
  have hc_inf : 0 < c_inf := Real.sqrt_pos.mpr (div_pos hG1_α hG1α)
  have hc_sq : c_inf ^ 2 = Real.Gamma (1 - α) / Real.Gamma (1 + α) :=
    Real.sq_sqrt (div_nonneg hG1_α.le hG1α.le)
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    have hcos_le : Real.cos (π * α) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    linarith
  have hc_lt1 : c < 1 := by
    dsimp only [c]
    have hgt : Real.cos π < Real.cos (π * α) :=
      Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
    rw [Real.cos_pi] at hgt; linarith
  set z_J : ℝ := (c_inf ^ 2 * (Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α)) - 1) /
    (2 * c_inf + 2 * c * c_inf ^ 2 * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)))
  have hov := gamma_ratio_overlap_ge_half hα_half hα1
  dsimp only at hov
  rcases le_or_gt z (2 / c₀ - 2 / c_inf) with hz_small | hz_large
  · let F : ℝ → ℝ := fun x ↦ Real.Gamma α * mittagLeffler α α (-x)
    have hF_pos : ∀ x ≥ 0, 0 < F x := fun x hx ↦
      mul_pos hGα (mittagLeffler_neg_pos hα0 hα1.le le_rfl hx)
    have hF_deriv : ∀ x : ℝ,
        HasDerivAt F (-Real.Gamma α * prabhakar α (2 * α) 2 (-x)) x := fun x ↦ by
      have hd := ((hasDerivAt_mittagLeffler hα0 α (-x)).comp x (hasDerivAt_neg x)).const_mul
        (Real.Gamma α)
      refine hd.congr_deriv ?_
      rw [show α + α = 2 * α by ring]; ring
    have hF'_zero : (-Real.Gamma α * prabhakar α (2 * α) 2 (-0)) / F 0 = -2 * c₀ := by
      dsimp only [F]
      rw [neg_zero, prabhakar_zero, mittagLeffler_zero, mul_inv_cancel₀ hGα.ne', div_one]
      have hG1α_eq : Real.Gamma (1 + α) = α * Real.Gamma α := by
        rw [add_comm, Real.Gamma_add_one hα0.ne']
      have hG12α_eq : Real.Gamma (1 + 2 * α) = (2 * α) * Real.Gamma (2 * α) := by
        rw [add_comm, Real.Gamma_add_one (by positivity)]
      dsimp only [c₀]; rw [hG1α_eq, hG12α_eq]
      field_simp [hα0.ne', hGα.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * α)).ne']
    have hlogF_conv := log_convexOn_mittagLeffler_self_neg hα0 hα1
    have hsec : (-2 * c₀) * z ≤ Real.log (F z) := by
      rcases hz.eq_or_lt with rfl | hz0
      · simp [F, mittagLeffler_zero, mul_inv_cancel₀ hGα.ne']
      · have hd0 : HasDerivAt (fun x ↦ Real.log (F x)) (-2 * c₀) 0 := by
          rw [← hF'_zero]; exact (hF_deriv 0).log (hF_pos 0 le_rfl).ne'
        have hlim : Tendsto (slope (fun x : ℝ ↦ Real.log (F x)) 0)
            (𝓝[>] 0) (𝓝 (-2 * c₀)) :=
          hd0.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ (mem_Ioi.mp ht).ne')
        have hlim' : Tendsto (fun t : ℝ ↦ (Real.log (F t) - Real.log (F 0)) / t)
            (𝓝[>] 0) (𝓝 (-2 * c₀)) :=
          hlim.congr fun t ↦ by simp [slope_def_field]
        have hF0_log : Real.log (F 0) = 0 := by
          dsimp only [F]; rw [neg_zero, mittagLeffler_zero, mul_inv_cancel₀ hGα.ne', Real.log_one]
        have hbound_slope : -2 * c₀ ≤ (Real.log (F z) - Real.log (F 0)) / z := by
          refine le_of_tendsto_of_tendsto hlim' tendsto_const_nhds ?_
          filter_upwards [Ioo_mem_nhdsGT hz0] with t ht
          have hsec_t := hlogF_conv.secant_mono self_mem_Ici (mem_Ici.mpr (mem_Ioo.mp ht).1.le)
            (mem_Ici.mpr hz) (mem_Ioo.mp ht).1.ne' hz0.ne' (mem_Ioo.mp ht).2.le
          simpa only [sub_zero] using hsec_t
        rw [hF0_log, sub_zero, le_div_iff₀ hz0] at hbound_slope
        linarith
    have hFz_ge : Real.exp (-2 * c₀ * z) ≤ F z := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (hF_pos z hz), Real.log_exp]; linarith
    have hcx_lt2 : c₀ * z < 2 := by
      have h1 : c₀ * z ≤ 2 - 2 * (c₀ / c_inf) := by
        calc c₀ * z ≤ c₀ * (2 / c₀ - 2 / c_inf) := mul_le_mul_of_nonneg_left hz_small hc₀.le
          _ = 2 - 2 * (c₀ / c_inf) := by field_simp [hc₀.ne', hc_inf.ne']
      have : 0 < 2 * (c₀ / c_inf) := by positivity
      linarith
    have hpade := exp_le_one_add_div_one_sub (mul_nonneg hc₀.le hz) hcx_lt2
    have h1_sub_pos : 0 < 1 - c₀ * z / 2 := by linarith
    have hpade_le : (1 + c₀ * z / 2) / (1 - c₀ * z / 2) ≤ 1 + c_inf * z := by
      rw [div_le_iff₀ h1_sub_pos]
      have hmul : (c₀ - c_inf + c₀ * c_inf * z / 2) * z ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg ?_ hz
        have h1 : c₀ * c_inf * z ≤ 2 * (c_inf - c₀) := by
          calc c₀ * c_inf * z ≤ c₀ * c_inf * (2 / c₀ - 2 / c_inf) :=
                mul_le_mul_of_nonneg_left hz_small (by positivity)
            _ = 2 * (c_inf - c₀) := by field_simp [hc₀.ne', hc_inf.ne']
        linarith
      linarith
    have hexp_sq : (1 + c_inf * z)⁻¹ ^ 2 ≤ Real.exp (-2 * c₀ * z) := by
      have h1 : (1 + c_inf * z)⁻¹ ≤ Real.exp (-(c₀ * z)) := by
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (hpade.trans hpade_le)
      calc (1 + c_inf * z)⁻¹ ^ 2
          ≤ Real.exp (-(c₀ * z)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (-2 * c₀ * z) := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [inv_pow] at hexp_sq
    exact hexp_sq.trans hFz_ge
  · have hz_ge_zJ : z_J ≤ z := hov.trans hz_large.le
    have hz0 : 0 < z := by
      obtain ⟨hG1α_ub, _, hG12α_lb, _, _, _⟩ := gamma_log_convex_bounds hα_half hα1
      have hpi_lt : π < 4 := by linarith [Real.pi_lt_d2]
      have hG1α_lt1 : Real.Gamma (1 + α) < 1 :=
        lt_of_le_of_lt hG1α_ub (Real.rpow_lt_one (by positivity) (by linarith) (sub_pos.mpr hα1))
      have hG1_α_gt1 : 1 < Real.Gamma (1 - α) := by
        have hrefl := Real.Gamma_mul_Gamma_one_sub α
        have hsin_pos : 0 < Real.sin (π * α) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        have hsin_le : Real.sin (π * α) ≤ 1 := Real.sin_le_one _
        have hGα_eq : Real.Gamma (1 + α) = α * Real.Gamma α := by
          rw [add_comm, Real.Gamma_add_one hα0.ne']
        have hGa_lt : Real.Gamma α < π := by nlinarith [Real.pi_gt_d2]
        rw [eq_div_iff hsin_pos.ne'] at hrefl
        nlinarith [mul_le_mul_of_nonneg_right hsin_le hGα.le]
      have hc_inf_gt1 : 1 < c_inf := by
        dsimp only [c_inf]; rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hG1α]; linarith
      have hc₀_lt1 : c₀ < 1 := by
        dsimp only [c₀]; rw [div_lt_one hG12α]
        have h1 : (1 : ℝ) ≤ (4 / π) ^ (2 * α - 1) :=
          Real.one_le_rpow (by rw [le_div_iff₀ Real.pi_pos]; linarith) (by linarith)
        linarith
      have hdiff_pos : 0 < 2 / c₀ - 2 / c_inf := by
        rw [sub_pos, div_lt_div_iff₀ hc_inf hc₀]; linarith
      linarith
    let μ : Measure ℝ := gammaProbMeasure (1 + α)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaProbMeasure (by positivity)
    let D : ℝ → ℝ := fun u ↦ u ^ (2 * α) - 2 * c * u ^ α * z + z ^ 2
    have hD_ge : ∀ u > 0, (1 - c ^ 2) * z ^ 2 ≤ D u := fun u hu ↦ by
      have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
        rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le]; congr 1; ring
      dsimp only [D]; rw [h2]
      have hsq : 0 ≤ (u ^ α - c * z) ^ 2 := sq_nonneg _
      nlinarith
    have hm_pos : 0 < (1 - c ^ 2) * z ^ 2 := by
      have : 0 < 1 - c ^ 2 := by nlinarith
      positivity
    have hD_int : Integrable D μ := by
      have h1 : Integrable (fun u : ℝ ↦ u ^ (2 * α)) μ :=
        integrable_rpow_gammaProbMeasure (by positivity) (by positivity)
      have h2 : Integrable (fun u : ℝ ↦ -2 * c * z * u ^ α) μ :=
        (integrable_rpow_gammaProbMeasure (by positivity) (by positivity)).const_mul _
      have h3 : Integrable (fun _ : ℝ ↦ z ^ 2) μ := integrable_const _
      have heq : D = fun u : ℝ ↦ u ^ (2 * α) + -2 * c * z * u ^ α + z ^ 2 :=
        funext fun _ ↦ by dsimp only [D]; ring
      rw [heq]; exact (h1.add h2).add h3
    have hinvD_int : Integrable (fun u : ℝ ↦ (D u)⁻¹) μ := by
      rw [integrable_gammaProbMeasure_iff (by positivity)]
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (t ^ (1 + α - 1) * Real.exp (-t)) * (D t)⁻¹)
          (volume.restrict (Ioi 0)) := by
        have hc1 : ContinuousOn
            (fun t : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (t ^ (1 + α - 1) * Real.exp (-t))) (Ioi 0) :=
          continuousOn_const.mul
            ((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
              (Real.continuous_exp.comp continuous_neg).continuousOn)
        have hcD : ContinuousOn D (Ioi 0) :=
          ((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').sub
            ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
              fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const)).add
            continuousOn_const
        exact (hc1.mul (hcD.inv₀ fun _ hu ↦
          (lt_of_lt_of_le hm_pos (hD_ge _ (mem_Ioi.mp hu))).ne')).aestronglyMeasurable
          measurableSet_Ioi
      refine ((Real.GammaIntegral_convergent (s := 1 + α) (by positivity)).const_mul
        ((Real.Gamma (1 + α))⁻¹ * ((1 - c ^ 2) * z ^ 2)⁻¹)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hDu := lt_of_lt_of_le hm_pos (hD_ge u hu0)
      rw [add_sub_cancel_left, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hG1α.le)
        (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)) (inv_nonneg.mpr hDu.le))]
      calc (Real.Gamma (1 + α))⁻¹ * (u ^ α * Real.exp (-u)) * (D u)⁻¹
          ≤ (Real.Gamma (1 + α))⁻¹ * (u ^ α * Real.exp (-u)) * ((1 - c ^ 2) * z ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos (hD_ge u hu0)) (by positivity)
        _ = (Real.Gamma (1 + α))⁻¹ * ((1 - c ^ 2) * z ^ 2)⁻¹ *
              (Real.exp (-u) * u ^ α) := by ring
    have hD_mem : ∀ᵐ u ∂μ, D u ∈ Ici ((1 - c ^ 2) * z ^ 2) := by
      filter_upwards [ae_gammaProbMeasure_Ioi] with u hu
      exact hD_ge u (mem_Ioi.mp hu)
    have hinv_Ioi : ConvexOn ℝ (Ioi (0 : ℝ)) Inv.inv := by
      refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
        (fun x hx ↦ (hasDerivAt_inv (mem_Ioi.mp hx).ne').differentiableAt.differentiableWithinAt)
        ?_ fun x hx ↦ ?_
      · have heq_d : Set.EqOn (deriv Inv.inv) (fun t : ℝ ↦ -(t * t)⁻¹) (Ioi 0) := fun t ht ↦ by
          rw [(hasDerivAt_inv (mem_Ioi.mp ht).ne').deriv, sq]
        refine fun t ht ↦
          ((((hasDerivAt_id t).mul (hasDerivAt_id t)).inv
            (mul_pos (mem_Ioi.mp ht)
              (mem_Ioi.mp ht)).ne').neg.differentiableAt.differentiableWithinAt).congr
            heq_d (heq_d ht)
      · have hx0 : 0 < x := mem_Ioi.mp hx
        have hev : deriv Inv.inv =ᶠ[𝓝 x] fun t : ℝ ↦ -(t * t)⁻¹ := by
          filter_upwards [Ioi_mem_nhds hx0] with t ht
          rw [(hasDerivAt_inv (mem_Ioi.mp ht).ne').deriv, sq]
        rw [Function.iterate_succ_apply', Function.iterate_one, hev.deriv_eq]
        have hd2 : HasDerivAt (fun t : ℝ ↦ -(t * t)⁻¹)
            (-(-(1 * x + x * 1) / (x * x) ^ 2)) x :=
          (((hasDerivAt_id x).mul (hasDerivAt_id x)).inv (mul_pos hx0 hx0).ne').neg
        rw [hd2.deriv, neg_div, neg_neg]
        positivity
    have hinv_conv : ConvexOn ℝ (Ici ((1 - c ^ 2) * z ^ 2)) Inv.inv :=
      hinv_Ioi.subset (fun _ hx ↦ lt_of_lt_of_le hm_pos (mem_Ici.mp hx)) (convex_Ici _)
    have hinv_cont : ContinuousOn Inv.inv (Ici ((1 - c ^ 2) * z ^ 2)) :=
      continuousOn_inv₀.mono fun _ hx ↦ (lt_of_lt_of_le hm_pos (mem_Ici.mp hx)).ne'
    have hjensen := hinv_conv.map_integral_le hinv_cont isClosed_Ici hD_mem hD_int hinvD_int
    have hint_D : ∫ u, D u ∂μ =
        Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α) -
          2 * c * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)) * z + z ^ 2 := by
      have h1 : Integrable (fun u : ℝ ↦ u ^ (2 * α)) μ :=
        integrable_rpow_gammaProbMeasure (by positivity) (by positivity)
      have h2 : Integrable (fun u : ℝ ↦ -2 * c * z * u ^ α) μ :=
        (integrable_rpow_gammaProbMeasure (by positivity) (by positivity)).const_mul _
      have h12 : Integrable (fun u : ℝ ↦ u ^ (2 * α) + -2 * c * z * u ^ α) μ := h1.add h2
      have h3 : Integrable (fun _ : ℝ ↦ z ^ 2) μ := integrable_const _
      have heq : D = fun u : ℝ ↦ (u ^ (2 * α) + -2 * c * z * u ^ α) + z ^ 2 :=
        funext fun _ ↦ by dsimp only [D]; ring
      rw [heq, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
        integral_const, probReal_univ, one_smul,
        integral_rpow_gammaProbMeasure (by positivity) (by positivity),
        integral_rpow_gammaProbMeasure (by positivity) (by positivity),
        show 1 + α + 2 * α = 1 + 3 * α by ring, show 1 + α + α = 1 + 2 * α by ring]
      ring
    have hF_eq : Real.Gamma α * mittagLeffler α α (-z) =
        c_inf ^ (-2 : ℝ) * ∫ u, (D u)⁻¹ ∂μ := by
      rw [mittagLeffler_self_neg_eq_branchCutIntegral hα0 hα1 hz0,
        integral_gammaProbMeasure (by positivity)]
      have hpref : (Real.Gamma (1 - α))⁻¹ = c_inf ^ (-2 : ℝ) * (Real.Gamma (1 + α))⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_inf.le,
          Real.rpow_natCast, hc_sq]
        field_simp [hG1α.ne', hG1_α.ne']
      rw [hpref, mul_assoc]
      congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      rw [add_sub_cancel_left]; dsimp only [D, c]; ring
    rw [hint_D] at hjensen
    have hED_pos : 0 < Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α) -
        2 * c * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)) * z + z ^ 2 :=
      lt_of_lt_of_le hm_pos (by
        have hge : ∫ _ : ℝ, (1 - c ^ 2) * z ^ 2 ∂μ ≤ ∫ u, D u ∂μ :=
          integral_mono_ae (integrable_const _) hD_int hD_mem
        rw [integral_const, probReal_univ, one_smul, hint_D] at hge
        exact hge)
    have hquad_cmp : c_inf ^ 2 *
        (Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α) -
          2 * c * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)) * z + z ^ 2) ≤
        (1 + c_inf * z) ^ 2 := by
      have hden_J : 0 < 2 * c_inf + 2 * c * c_inf ^ 2 *
          (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)) := by positivity
      have hz_mul := (div_le_iff₀ hden_J).mp hz_ge_zJ
      linarith
    have hcin_inv2 : c_inf ^ (-2 : ℝ) = (c_inf ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_inf.le, Real.rpow_natCast]
    calc ((1 + c_inf * z) ^ 2)⁻¹
        ≤ (c_inf ^ 2 *
            (Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α) -
              2 * c * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)) * z + z ^ 2))⁻¹ :=
          inv_anti₀ (by positivity) hquad_cmp
      _ = c_inf ^ (-2 : ℝ) *
            (Real.Gamma (1 + 3 * α) / Real.Gamma (1 + α) -
              2 * c * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α)) * z + z ^ 2)⁻¹ := by
          rw [hcin_inv2, mul_inv]
      _ ≤ c_inf ^ (-2 : ℝ) * ∫ u, (D u)⁻¹ ∂μ :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = Real.Gamma α * mittagLeffler α α (-z) := hF_eq.symm

/-- **Optimal inverse-square lower bound for $\Gamma(\alpha) E_{\alpha, \alpha}(-z)$**:
for $0 < \alpha < 1$ and $z \ge 0$,
$$\frac{1}{\left(1 + \sqrt{\frac{\Gamma(1 - \alpha)}{\Gamma(1 + \alpha)}}\,z\right)^2}
  \le \Gamma(\alpha) E_{\alpha, \alpha}(-z).$$ -/
theorem inv_sq_le_mittagLeffler_self_neg {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) :
    ((1 + Real.sqrt (Real.Gamma (1 - α) / Real.Gamma (1 + α)) * z) ^ 2)⁻¹ ≤
      Real.Gamma α * Real.mittagLeffler α α (-z) := by
  rcases le_or_gt α (1 / 2) with hle | hgt
  · exact inv_sq_le_mittagLeffler_self_neg_of_le_half hα0 hle hz
  · exact inv_sq_le_mittagLeffler_self_neg_of_ge_half hgt.le hα1 hz

/-- Explicit specialization of `Real.inv_sq_le_mittagLeffler_self_neg` at $\alpha = 1/2$:
for all $z \ge 0$,
$$\frac{1}{(1 + \sqrt{2}\,z)^2} \le \sqrt{\pi}\,E_{1/2, 1/2}(-z).$$ -/
theorem inv_sq_le_mittagLeffler_self_neg_half {z : ℝ} (hz : 0 ≤ z) :
    ((1 + Real.sqrt 2 * z) ^ 2)⁻¹ ≤
      Real.sqrt Real.pi * Real.mittagLeffler (1 / 2) (1 / 2) (-z) := by
  have h := inv_sq_le_mittagLeffler_self_neg (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hz
  have hG12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hG32 : Real.Gamma (1 + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), hG12]; ring
  have hratio : Real.Gamma (1 - 1 / 2 : ℝ) / Real.Gamma (1 + 1 / 2 : ℝ) = 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hG12, hG32]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
  rwa [hG12, hratio] at h

/-- Boundary sharpness at $\alpha = 1$: since $\Gamma(1) E_{1, 1}(-z) = \mathrm{e}^{-z}$ decays
exponentially, no inverse-square rational lower bound $((1 + c z)^2)^{-1}$ holds for all
$z \ge 0$. -/
theorem not_exists_inv_sq_le_mittagLeffler_one_one_neg :
    ¬ ∃ c : ℝ, ∀ z : ℝ, 0 ≤ z →
      ((1 + c * z) ^ 2)⁻¹ ≤ Real.Gamma 1 * Real.mittagLeffler 1 1 (-z) := by
  rintro ⟨c, hc⟩
  rcases lt_trichotomy c 0 with hcneg | rfl | hcpos
  · have hpos : 0 < -2 / c := div_pos_of_neg_of_neg (by norm_num) hcneg
    have h := hc (-2 / c) hpos.le
    rw [Real.Gamma_one, one_mul, mittagLeffler_one_one, mul_div_cancel₀ _ hcneg.ne] at h
    have h1 : ((1 + (-2 : ℝ)) ^ 2)⁻¹ = 1 := by norm_num
    rw [h1] at h
    have hexp : Real.exp (-(-2 / c)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
    linarith
  · have h := hc 1 zero_le_one
    rw [Real.Gamma_one, one_mul, mittagLeffler_one_one, zero_mul, add_zero, one_pow, inv_one] at h
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · set z : ℝ := max 1 (7 * (1 + c) ^ 2)
    have hz1 : 1 ≤ z := le_max_left _ _
    have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
    have h := hc z hz0.le
    rw [Real.Gamma_one, one_mul, mittagLeffler_one_one, Real.exp_neg] at h
    have hpow_le : (1 + c * z) ^ 2 < Real.exp z := by
      have hsum := Real.sum_le_exp_of_nonneg hz0.le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at hsum
      have h1 : (1 + c * z) ^ 2 ≤ ((1 + c) * z) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have h2 : ((1 + c) * z) ^ 2 < z ^ 3 / 6 := by
        have hge : 7 * (1 + c) ^ 2 ≤ z := le_max_right _ _
        have hsq_pos : 0 < z ^ 2 := sq_pos_of_pos hz0
        have : 6 * (1 + c) ^ 2 * z ^ 2 < z * z ^ 2 := by nlinarith
        nlinarith
      have h3 : z ^ 3 / 6 < Real.exp z := by
        have : 0 < 1 + z + z ^ 2 / 2 := by positivity
        linarith
      exact lt_of_le_of_lt h1 (lt_trans h2 h3)
    have hinv : (Real.exp z)⁻¹ < ((1 + c * z) ^ 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hpow_le
    linarith

end Real
