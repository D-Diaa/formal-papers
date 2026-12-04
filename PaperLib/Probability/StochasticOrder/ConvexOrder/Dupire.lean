module

public import PaperLib.Probability.ConvexOrder.CallOption
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Breeden–Litzenberger Identities and Dupire's Local Volatility Formula

This module develops European call-price surfaces for peacocks and Lebesgue marginal densities on
`ℝ`, the Breeden–Litzenberger strike-derivative formulas, and Dupire's forward partial differential
equation and local volatility formula (under standard Lean axioms):

1. Peacock call-price surfaces (`PaperLib.ProbabilityTheory.peacockCallPrice`), strike convexity,
   strike antitonicity, maturity monotonicity along `ProbabilityTheory.IsPeacock`, and the
   Radon–Nikodym bridge from `MeasureTheory.Measure.withDensity` call prices to Lebesgue density
   call prices (`PaperLib.ProbabilityTheory.densityCallPrice`).
2. First and second Breeden–Litzenberger strike-derivative identities for Lebesgue integrable
   densities with finite first absolute moment, recovering the complementary tail integral
   `-∫ x in Ioi K, f x` and, at continuity points of `f`, the density value `f K`.
3. Dupire's squared local volatility quotient (`PaperLib.ProbabilityTheory.dupireLocalVolSq`) and
   regularity-guarded forward partial differential equation predicate
   (`PaperLib.ProbabilityTheory.SatisfiesDupireForwardPDE`), proving domain monotonicity, forward
   PDE satisfaction under non-vanishing strike curvature, uniqueness of the volatility surface,
   nonnegativity along peacocks, and the Lebesgue density representation.
4. Smooth quadratic positive witnesses and zero-curvature / non-differentiable negative witnesses on
   `Set.univ`.

## Main definitions

* `PaperLib.ProbabilityTheory.peacockCallPrice`, `PaperLib.ProbabilityTheory.densityCallPrice`:
  European call-price surface `C_μ(t, K)` of a family of Borel measures on `ℝ` and Lebesgue density
  call-price transform `C_f(K)`.
* `PaperLib.ProbabilityTheory.dupireLocalVolSq`,
  `PaperLib.ProbabilityTheory.SatisfiesDupireForwardPDE`: Dupire's squared local volatility quotient
  and regularity-guarded forward PDE predicate.

## Main results

* `PaperLib.ProbabilityTheory.IsPeacock.monotone_peacockCallPrice`,
  `PaperLib.ProbabilityTheory.convexOn_peacockCallPrice_strike`,
  `PaperLib.ProbabilityTheory.antitone_peacockCallPrice_strike`: maturity monotonicity, strike
  convexity, and strike antitonicity of peacock call-price surfaces.
* `PaperLib.ProbabilityTheory.callPriceMeasure_withDensity_eq_densityCallPrice`,
  `PaperLib.ProbabilityTheory.peacockCallPrice_withDensity_eq_densityCallPrice`: Radon–Nikodym
  bridge between `MeasureTheory.Measure.withDensity` call prices and
  `PaperLib.ProbabilityTheory.densityCallPrice`.
* `PaperLib.ProbabilityTheory.hasDerivAt_densityCallPrice`,
  `PaperLib.ProbabilityTheory.deriv_densityCallPrice_eq`,
  `PaperLib.ProbabilityTheory.hasDerivAt_deriv_densityCallPrice`,
  `PaperLib.ProbabilityTheory.deriv_deriv_densityCallPrice_eq`: first and second
  Breeden–Litzenberger strike-derivative identities.
* `PaperLib.ProbabilityTheory.satisfiesDupireForwardPDE_dupireLocalVolSq`,
  `PaperLib.ProbabilityTheory.eq_dupireLocalVolSq_of_satisfiesDupireForwardPDE`,
  `PaperLib.ProbabilityTheory.dupireLocalVolSq_nonneg_of_isPeacock`,
  `PaperLib.ProbabilityTheory.satisfiesDupireForwardPDE_densityCallPrice`,
  `PaperLib.ProbabilityTheory.dupireLocalVolSq_densityCallPrice_eq`,
  `PaperLib.ProbabilityTheory.dupireLocalVolSq_peacockCallPrice_withDensity_eq`: Dupire forward PDE
  equivalence, uniqueness, peacock nonnegativity, and Lebesgue density formula.

## References

* F. Hirsch, C. Profeta, B. Roynette, and M. Yor, *Peacocks and Associated Martingales, with
  Explicit Constructions* (2011), Bocconi & Springer Series 3, Springer,
  doi:10.1007/978-88-470-1908-9, ISBN 978-88-470-1907-2.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders* (2007), Springer Series in Statistics,
  Springer, doi:10.1007/978-0-387-34675-5.
* I. Gyöngy, *Mimicking the one-dimensional marginal distributions of processes having an Itô
  differential*, Probability Theory and Related Fields 71(4) (1986), 501–516,
  doi:10.1007/bf00699039.
* S. Crépey, *Calibration of the Local Volatility in a Generalized Black–Scholes Model Using
  Tikhonov Regularization*, SIAM Journal on Mathematical Analysis 34(5) (2003), 1183–1206,
  doi:10.1137/s0036141001400202.
* S. Källblad, X. Tan, and N. Touzi, *Optimal Skorokhod embedding given full marginals and
  Azéma–Yor peacocks*, The Annals of Applied Probability 27(2) (2017), 686–719,
  doi:10.1214/16-aap1191.

## Tags

convex order, peacock, call price, Breeden-Litzenberger, Dupire formula, local volatility
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Call-price surfaces and Lebesgue density bridges -/

section CallPriceSurfaceAndDensityBridge

/-- Peacock call-price surface `C_μ(t, K) = callPriceMeasure (μ t) K` associated with a family of
Borel measures `μ : T → Measure ℝ` on `ℝ`. -/
noncomputable def peacockCallPrice {T : Type*} (μ : T → Measure ℝ) (t : T) (K : ℝ) : ℝ :=
  callPriceMeasure (μ t) K

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.peacockCallPrice`. -/
lemma peacockCallPrice_def {T : Type*} (μ : T → Measure ℝ) (t : T) :
    peacockCallPrice μ t = callPriceMeasure (μ t) := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.peacockCallPrice`. -/
@[simp, grind =]
lemma peacockCallPrice_apply {T : Type*} (μ : T → Measure ℝ) (t : T) (K : ℝ) :
    peacockCallPrice μ t K = callPriceMeasure (μ t) K := by rfl

/-- Along any peacock `μ : T → Measure ℝ` indexed by a preorder `T`, the maturity slice
`t ↦ peacockCallPrice μ t K` is monotone on `T` for every strike `K : ℝ`. -/
theorem IsPeacock.monotone_peacockCallPrice {T : Type*} [Preorder T] {μ : T → Measure ℝ}
    (hμ : IsPeacock μ) (K : ℝ) :
    Monotone (fun t ↦ peacockCallPrice μ t K) := by
  intro s t hst
  simpa only [peacockCallPrice_apply] using (hμ.convexOrder hst).callPriceMeasure_le K

/-- For any family of Borel measures `μ : T → Measure ℝ` and index `t : T` such that `μ t` has a
finite first moment, the strike slice `peacockCallPrice μ t` is convex on `Set.univ`. -/
theorem convexOn_peacockCallPrice_strike {T : Type*} (μ : T → Measure ℝ) (t : T)
    (hμ : HasFiniteFirstMoment (μ t)) :
    ConvexOn ℝ Set.univ (peacockCallPrice μ t) := by
  have : IsProbabilityMeasure (μ t) := hμ.isProbabilityMeasure
  rw [funext (peacockCallPrice_apply μ t)]
  exact convexOn_callPriceMeasure hμ.integrable_id

/-- For any family of Borel measures `μ : T → Measure ℝ` and index `t : T` such that `μ t` has a
finite first moment, the strike slice `peacockCallPrice μ t` is antitone on `ℝ`. -/
theorem antitone_peacockCallPrice_strike {T : Type*} (μ : T → Measure ℝ) (t : T)
    (hμ : HasFiniteFirstMoment (μ t)) :
    Antitone (peacockCallPrice μ t) := by
  have : IsProbabilityMeasure (μ t) := hμ.isProbabilityMeasure
  rw [funext (peacockCallPrice_apply μ t)]
  exact antitone_callPriceMeasure hμ.integrable_id

/-- Density call-price transform `C_f(K) = ∫ x, callPayoff K x * f x` of a function `f : ℝ → ℝ` at
strike `K : ℝ`. -/
noncomputable def densityCallPrice (f : ℝ → ℝ) (K : ℝ) : ℝ :=
  ∫ x, callPayoff K x * f x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.densityCallPrice`. -/
lemma densityCallPrice_def (f : ℝ → ℝ) :
    densityCallPrice f = fun K ↦ ∫ x, callPayoff K x * f x := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.densityCallPrice`. -/
@[simp, grind =]
lemma densityCallPrice_apply (f : ℝ → ℝ) (K : ℝ) :
    densityCallPrice f K = ∫ x, callPayoff K x * f x := by rfl

/-- For any a.e.-measurable nonnegative Lebesgue density `f : ℝ → ℝ` and strike `K : ℝ`,
`callPayoff K` is integrable under `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` if and only
if `x ↦ callPayoff K x * f x` is Lebesgue integrable. -/
theorem integrable_callPayoff_withDensity_iff {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x) (K : ℝ) :
    Integrable (callPayoff K) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ↔
      Integrable (fun x ↦ callPayoff K x * f x) := by
  have hnn_meas : AEMeasurable (fun x ↦ Real.toNNReal (f x)) volume :=
    continuous_real_toNNReal.measurable.comp_aemeasurable hf_meas
  have hwd : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ (Real.toNNReal (f x) : ENNReal) := rfl
  rw [hwd, integrable_withDensity_iff_integrable_smul₀ hnn_meas]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal (f x) (hf_nonneg x), mul_comm]

/-- For any a.e.-measurable nonnegative Lebesgue density `f : ℝ → ℝ` and strike `K : ℝ` such that
`x ↦ callPayoff K x * f x` is Lebesgue integrable, `callPriceMeasure` of
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` at `K` equals `densityCallPrice f K`. -/
theorem callPriceMeasure_withDensity_eq_densityCallPrice {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x) {K : ℝ}
    (hf_int : Integrable (fun x ↦ callPayoff K x * f x)) :
    callPriceMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) K =
      densityCallPrice f K := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hμ_int : Integrable (callPayoff K) μ :=
    (integrable_callPayoff_withDensity_iff hf_meas hf_nonneg K).mpr hf_int
  have hmeas_enn : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_meas
  have hmeas_pay : AEMeasurable (fun x ↦ ENNReal.ofReal (callPayoff K x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (lipschitzWith_one_callPayoff_right K).continuous.measurable.aemeasurable
  have hof : ENNReal.ofReal (callPriceMeasure μ K) = ENNReal.ofReal (densityCallPrice f K) := by
    rw [callPriceMeasure_apply, densityCallPrice_apply,
      ofReal_integral_eq_lintegral_ofReal hμ_int (ae_of_all _ (callPayoff_nonneg K)),
      ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_of_all _ fun x ↦ mul_nonneg (callPayoff_nonneg K x) (hf_nonneg x)),
      lintegral_withDensity_eq_lintegral_mul₀ hmeas_enn hmeas_pay]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf_nonneg x), mul_comm]
  exact (ENNReal.ofReal_eq_ofReal_iff (callPriceMeasure_nonneg μ K)
    (integral_nonneg fun x ↦ mul_nonneg (callPayoff_nonneg K x) (hf_nonneg x))).mp hof

/-- For a family of Lebesgue density marginals `s ↦ volume.withDensity (ENNReal.ofReal (f s ·))`
such that `f t` is a.e.-measurable and nonnegative and `x ↦ callPayoff K x * f t x` is Lebesgue
integrable, `peacockCallPrice` at `(t, K)` equals `densityCallPrice (f t) K`. -/
theorem peacockCallPrice_withDensity_eq_densityCallPrice {T : Type*} {f : T → ℝ → ℝ} (t : T)
    (hf_meas : AEMeasurable (f t) volume) (hf_nonneg : ∀ x, 0 ≤ f t x) {K : ℝ}
    (hf_int : Integrable (fun x ↦ callPayoff K x * f t x)) :
    peacockCallPrice (fun s ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f s x))) t K =
      densityCallPrice (f t) K := by
  rw [peacockCallPrice_apply]
  exact callPriceMeasure_withDensity_eq_densityCallPrice hf_meas hf_nonneg hf_int

end CallPriceSurfaceAndDensityBridge

/-! ### Breeden–Litzenberger strike-derivative identities -/

section BreedenLitzenberger

/-- If `f : ℝ → ℝ` and `x ↦ x * f x` are Lebesgue integrable on `ℝ`, then
`x ↦ callPayoff K x * f x` is Lebesgue integrable for every strike `K : ℝ`. -/
lemma integrable_callPayoff_mul {f : ℝ → ℝ} (hf : Integrable f)
    (hfx : Integrable (fun x ↦ x * f x)) (K : ℝ) :
    Integrable (fun x ↦ callPayoff K x * f x) := by
  have h_dom : Integrable (fun x ↦ ‖x * f x‖ + |K| * ‖f x‖) :=
    hfx.norm.add (hf.norm.const_mul |K|)
  have h_meas : AEStronglyMeasurable (fun x ↦ callPayoff K x * f x) volume :=
    (lipschitzWith_one_callPayoff_right K).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  refine h_dom.mono' h_meas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (callPayoff_nonneg K x), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul]
  have h_max : callPayoff K x ≤ |x| + |K| := by
    rw [callPayoff_apply]
    exact max_le ((le_abs_self _).trans (abs_sub _ _)) (add_nonneg (abs_nonneg x) (abs_nonneg K))
  calc callPayoff K x * |f x|
      ≤ (|x| + |K|) * |f x| := mul_le_mul_of_nonneg_right h_max (abs_nonneg _)
    _ = |x| * |f x| + |K| * |f x| := add_mul _ _ _

/-- For `a ≤ b` and `c, x : ℝ`, integrating `(Iic x).indicator (fun _ ↦ c)` over `Ioc a b` yields
`(callPayoff a x - callPayoff b x) * c`. -/
lemma setIntegral_Ioc_indicator_Iic_eq_callPayoff_sub {a b : ℝ} (hab : a ≤ b) (c x : ℝ) :
    (∫ u in Ioc a b, (Iic x).indicator (fun _ ↦ c) u) =
      (callPayoff a x - callPayoff b x) * c := by
  have h_max : max (min b x - a) 0 = callPayoff a x - callPayoff b x := by
    rw [callPayoff_apply, callPayoff_apply]
    rcases le_total x a with hxa | hax
    · rw [min_eq_right (hxa.trans hab), max_eq_right (sub_nonpos.mpr hxa),
        max_eq_right (sub_nonpos.mpr (hxa.trans hab)), sub_self]
    · rcases le_total x b with hxb | hbx
      · rw [min_eq_right hxb, max_eq_left (sub_nonneg.mpr hax),
          max_eq_right (sub_nonpos.mpr hxb), sub_zero]
      · rw [min_eq_left hbx, max_eq_left (sub_nonneg.mpr hab),
          max_eq_left (sub_nonneg.mpr hax), max_eq_left (sub_nonneg.mpr hbx)]
        ring
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc, indicator_indicator,
    Ioc_inter_Iic, integral_indicator_const c measurableSet_Ioc,
    Real.volume_real_Ioc, h_max, smul_eq_mul]

/-- If `f : ℝ → ℝ` and `x ↦ x * f x` are Lebesgue integrable on `ℝ`, then for all `K₀, K : ℝ`,
`densityCallPrice f K - densityCallPrice f K₀ = -∫ u in K₀..K, ∫ x in Ioi u, f x`. -/
theorem densityCallPrice_sub_eq_neg_intervalIntegral_tail {f : ℝ → ℝ} (hf : Integrable f)
    (hfx : Integrable (fun x ↦ x * f x)) (K₀ K : ℝ) :
    densityCallPrice f K - densityCallPrice f K₀ =
      -∫ u in K₀..K, ∫ x in Ioi u, f x := by
  have h_le : ∀ {a b : ℝ}, a ≤ b →
      densityCallPrice f b - densityCallPrice f a = -∫ u in Ioc a b, ∫ x in Ioi u, f x := by
    intro a b hab
    let μ : Measure ℝ := volume.restrict (Ioc a b)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
    have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
    let H : ℝ × ℝ → ℝ := S.indicator (fun p ↦ f p.2)
    have hH : Integrable H (μ.prod volume) := (hf.comp_snd (μ := μ)).indicator hS
    have h_fub := (integral_prod H hH).symm.trans (integral_prod_symm H hH)
    have h_lhs : (∫ u, (∫ x, H (u, x)) ∂μ) = ∫ u in Ioc a b, ∫ x in Ioi u, f x := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have h_ind : (fun x ↦ H (u, x)) = (Ici u).indicator f := rfl
      rw [h_ind, MeasureTheory.integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have h_rhs : (∫ x, (∫ u, H (u, x) ∂μ)) = densityCallPrice f a - densityCallPrice f b := by
      rw [densityCallPrice_apply, densityCallPrice_apply,
        ← integral_sub (integrable_callPayoff_mul hf hfx a) (integrable_callPayoff_mul hf hfx b)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have h_ind : (fun u ↦ H (u, x)) = (Iic x).indicator (fun _ ↦ f x) := rfl
      dsimp only
      rw [h_ind, setIntegral_Ioc_indicator_Iic_eq_callPayoff_sub hab (f x) x, sub_mul]
    linarith
  rcases le_total K₀ K with hle | hge
  · rw [intervalIntegral.integral_of_le hle]
    exact h_le hle
  · rw [intervalIntegral.integral_symm, neg_neg, intervalIntegral.integral_of_le hge]
    linarith [h_le hge]

private lemma setIntegral_Ioi_eq_sub_intervalIntegral {f : ℝ → ℝ} (hf : Integrable f) (u : ℝ) :
    (∫ x in Ioi u, f x) = (∫ x in Ioi (0 : ℝ), f x) - ∫ x in (0 : ℝ)..u, f x := by
  linarith [intervalIntegral.integral_interval_add_Ioi
    (a := (0 : ℝ)) (b := u) hf.integrableOn hf.integrableOn]

/-- First Breeden–Litzenberger identity (`HasDerivAt` form): if `f : ℝ → ℝ` and `x ↦ x * f x` are
Lebesgue integrable, then `densityCallPrice f` has derivative `-∫ x in Ioi K, f x` at every strike
`K : ℝ`. -/
theorem hasDerivAt_densityCallPrice {f : ℝ → ℝ} (hf : Integrable f)
    (hfx : Integrable (fun x ↦ x * f x)) (K : ℝ) :
    HasDerivAt (densityCallPrice f) (-∫ x in Ioi K, f x) K := by
  have h_cont : Continuous (fun u : ℝ ↦ ∫ x in Ioi u, f x) := by
    rw [funext (setIntegral_Ioi_eq_sub_intervalIntegral hf)]
    exact continuous_const.sub
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hf.intervalIntegrable) 0)
  have h_ftc : HasDerivAt (fun K' : ℝ ↦ ∫ u in (0 : ℝ)..K', ∫ x in Ioi u, f x)
      (∫ x in Ioi K, f x) K :=
    intervalIntegral.integral_hasDerivAt_right (h_cont.intervalIntegrable 0 K)
      (h_cont.stronglyMeasurableAtFilter volume (𝓝 K)) h_cont.continuousAt
  have h_sub : HasDerivAt
      (fun K' : ℝ ↦ densityCallPrice f 0 - ∫ u in (0 : ℝ)..K', ∫ x in Ioi u, f x)
      (-∫ x in Ioi K, f x) K := by
    simpa using h_ftc.const_sub (densityCallPrice f 0)
  refine h_sub.congr_of_eventuallyEq (Eventually.of_forall fun K' ↦ ?_)
  dsimp only
  linarith [densityCallPrice_sub_eq_neg_intervalIntegral_tail hf hfx 0 K']

/-- First Breeden–Litzenberger identity (`deriv` form): if `f : ℝ → ℝ` and `x ↦ x * f x` are
Lebesgue integrable, then `deriv (densityCallPrice f) K = -∫ x in Ioi K, f x` for every `K : ℝ`. -/
theorem deriv_densityCallPrice_eq {f : ℝ → ℝ} (hf : Integrable f)
    (hfx : Integrable (fun x ↦ x * f x)) (K : ℝ) :
    deriv (densityCallPrice f) K = -∫ x in Ioi K, f x :=
  (hasDerivAt_densityCallPrice hf hfx K).deriv

/-- Second Breeden–Litzenberger identity (`HasDerivAt` form): if `f : ℝ → ℝ` and `x ↦ x * f x` are
Lebesgue integrable and `f` is continuous at `K`, then `deriv (densityCallPrice f)` has derivative
`f K` at `K`. -/
theorem hasDerivAt_deriv_densityCallPrice {f : ℝ → ℝ} {K : ℝ} (hf : Integrable f)
    (hfx : Integrable (fun x ↦ x * f x)) (hcont : ContinuousAt f K) :
    HasDerivAt (deriv (densityCallPrice f)) (f K) K := by
  have h_ftc : HasDerivAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, f x) (f K) K :=
    intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  have h_sub : HasDerivAt
      (fun u : ℝ ↦ (∫ x in Ioi (0 : ℝ), f x) - ∫ x in (0 : ℝ)..u, f x) (-f K) K := by
    simpa using h_ftc.const_sub (∫ x in Ioi (0 : ℝ), f x)
  have h_neg : HasDerivAt (fun u : ℝ ↦ -∫ x in Ioi u, f x) (f K) K := by
    have hd := h_sub.neg
    rw [neg_neg] at hd
    exact hd.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp; rw [setIntegral_Ioi_eq_sub_intervalIntegral hf u])
  exact h_neg.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (deriv_densityCallPrice_eq hf hfx u))

/-- Second Breeden–Litzenberger identity (`deriv` form): if `f : ℝ → ℝ` and `x ↦ x * f x` are
Lebesgue integrable and `f` is continuous at `K`, then
`deriv (deriv (densityCallPrice f)) K = f K`. -/
theorem deriv_deriv_densityCallPrice_eq {f : ℝ → ℝ} {K : ℝ} (hf : Integrable f)
    (hfx : Integrable (fun x ↦ x * f x)) (hcont : ContinuousAt f K) :
    deriv (deriv (densityCallPrice f)) K = f K :=
  (hasDerivAt_deriv_densityCallPrice hf hfx hcont).deriv

end BreedenLitzenberger

/-! ### Dupire's forward partial differential equation and local volatility formula -/

section DupireForwardPDE

/-- Dupire's squared local volatility `2 * ∂_t C(t, K) / ∂_{KK}^2 C(t, K)` associated with a
call-price surface `C : ℝ → ℝ → ℝ` at `(t, K) : ℝ × ℝ` (`0` when `deriv (deriv (C t)) K = 0`). -/
noncomputable def dupireLocalVolSq (C : ℝ → ℝ → ℝ) (t K : ℝ) : ℝ :=
  2 * deriv (fun s ↦ C s K) t / deriv (deriv (C t)) K

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dupireLocalVolSq`. -/
lemma dupireLocalVolSq_def (C : ℝ → ℝ → ℝ) (t : ℝ) :
    dupireLocalVolSq C t = fun K ↦ 2 * deriv (fun s ↦ C s K) t / deriv (deriv (C t)) K := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.dupireLocalVolSq`. -/
@[simp, grind =]
lemma dupireLocalVolSq_apply (C : ℝ → ℝ → ℝ) (t K : ℝ) :
    dupireLocalVolSq C t K = 2 * deriv (fun s ↦ C s K) t / deriv (deriv (C t)) K := by rfl

/-- A squared volatility surface `σSq : ℝ → ℝ → ℝ` and a call-price surface `C : ℝ → ℝ → ℝ`
satisfy **Dupire's forward partial differential equation** on a domain `D : Set (ℝ × ℝ)` if at
every `p ∈ D`, `s ↦ C s p.2` is differentiable at `p.1`, `C p.1` is differentiable on a
neighborhood of `p.2`, `deriv (C p.1)` is differentiable at `p.2`, and
`deriv (fun s ↦ C s p.2) p.1 = (1 / 2) * σSq p.1 p.2 * deriv (deriv (C p.1)) p.2`. -/
def SatisfiesDupireForwardPDE (σSq C : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1) ∧
    (∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u) ∧
    (∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2) ∧
    ∀ p ∈ D, deriv (fun s ↦ C s p.2) p.1 = (1 / 2) * σSq p.1 p.2 * deriv (deriv (C p.1)) p.2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SatisfiesDupireForwardPDE`. -/
lemma satisfiesDupireForwardPDE_def (σSq C : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SatisfiesDupireForwardPDE σSq C D =
      ((∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1) ∧
        (∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u) ∧
        (∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2) ∧
        ∀ p ∈ D,
          deriv (fun s ↦ C s p.2) p.1 = (1 / 2) * σSq p.1 p.2 * deriv (deriv (C p.1)) p.2) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.SatisfiesDupireForwardPDE` in terms of
regularity in maturity and strike and the pointwise forward PDE identity. -/
@[grind =]
lemma satisfiesDupireForwardPDE_iff {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    SatisfiesDupireForwardPDE σSq C D ↔
      (∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1) ∧
        (∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u) ∧
        (∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2) ∧
        ∀ p ∈ D,
          deriv (fun s ↦ C s p.2) p.1 = (1 / 2) * σSq p.1 p.2 * deriv (deriv (C p.1)) p.2 := by
  rfl

/-- Maturity differentiability at any point `p ∈ D` of a solution to Dupire's forward PDE. -/
lemma SatisfiesDupireForwardPDE.differentiableAt_time {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (h : SatisfiesDupireForwardPDE σSq C D) {p : ℝ × ℝ} (hp : p ∈ D) :
    DifferentiableAt ℝ (fun s ↦ C s p.2) p.1 :=
  h.1 p hp

/-- Local strike differentiability near any point `p ∈ D` of a solution to Dupire's forward PDE. -/
lemma SatisfiesDupireForwardPDE.eventually_differentiableAt_strike {σSq C : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (h : SatisfiesDupireForwardPDE σSq C D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u :=
  h.2.1 p hp

/-- Second-order strike differentiability at any point `p ∈ D` of a solution to Dupire's forward
PDE. -/
lemma SatisfiesDupireForwardPDE.differentiableAt_deriv_strike {σSq C : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (h : SatisfiesDupireForwardPDE σSq C D) {p : ℝ × ℝ} (hp : p ∈ D) :
    DifferentiableAt ℝ (deriv (C p.1)) p.2 :=
  h.2.2.1 p hp

/-- Pointwise PDE identity `∂_t C = (1 / 2) * σSq * ∂_K² C` at any point `p ∈ D`. -/
lemma SatisfiesDupireForwardPDE.deriv_time_eq {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (h : SatisfiesDupireForwardPDE σSq C D) {p : ℝ × ℝ} (hp : p ∈ D) :
    deriv (fun s ↦ C s p.2) p.1 = (1 / 2) * σSq p.1 p.2 * deriv (deriv (C p.1)) p.2 :=
  h.2.2.2 p hp

/-- Restriction of `PaperLib.ProbabilityTheory.SatisfiesDupireForwardPDE` from `D₂` to a subset
`D₁ ⊆ D₂`. -/
theorem SatisfiesDupireForwardPDE.mono {σSq C : ℝ → ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    (h : SatisfiesDupireForwardPDE σSq C D₂) (hsub : D₁ ⊆ D₂) :
    SatisfiesDupireForwardPDE σSq C D₁ :=
  ⟨fun _ hp ↦ h.differentiableAt_time (hsub hp),
    fun _ hp ↦ h.eventually_differentiableAt_strike (hsub hp),
    fun _ hp ↦ h.differentiableAt_deriv_strike (hsub hp),
    fun _ hp ↦ h.deriv_time_eq (hsub hp)⟩

/-- On any domain `D : Set (ℝ × ℝ)` where `C` is maturity-differentiable, differentiable in strike
near each point, twice differentiable in strike, and satisfies `deriv (deriv (C p.1)) p.2 ≠ 0`,
`dupireLocalVolSq C` satisfies Dupire's forward PDE on `D`. -/
theorem satisfiesDupireForwardPDE_dupireLocalVolSq {C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (h_time : ∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1)
    (h_strike : ∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u)
    (h_strike2 : ∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2)
    (h_curv : ∀ p ∈ D, deriv (deriv (C p.1)) p.2 ≠ 0) :
    SatisfiesDupireForwardPDE (dupireLocalVolSq C) C D := by
  refine ⟨h_time, h_strike, h_strike2, fun p hp ↦ ?_⟩
  have hne := h_curv p hp
  rw [dupireLocalVolSq_apply]
  field_simp [hne]

/-- Uniqueness of Dupire's squared local volatility: if `SatisfiesDupireForwardPDE σSq C D` holds,
then `σSq t K = dupireLocalVolSq C t K` at every `(t, K) ∈ D` where `deriv (deriv (C t)) K ≠ 0`. -/
theorem eq_dupireLocalVolSq_of_satisfiesDupireForwardPDE {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hPDE : SatisfiesDupireForwardPDE σSq C D) {t K : ℝ} (hp : (t, K) ∈ D)
    (h_curv : deriv (deriv (C t)) K ≠ 0) :
    σSq t K = dupireLocalVolSq C t K := by
  have h1 := hPDE.deriv_time_eq hp
  dsimp only at h1
  rw [dupireLocalVolSq_apply, h1]
  field_simp [h_curv]

private lemma deriv_nonneg_of_monotone_of_differentiableAt {g : ℝ → ℝ} {x : ℝ}
    (hg : Monotone g) (hd : DifferentiableAt ℝ g x) : 0 ≤ deriv g x := by
  refine ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h (hh : 0 < h) ↦ ?_))
  dsimp only [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hg (le_add_of_nonneg_right hh.le)))

/-- If `μ : ℝ → Measure ℝ` is a peacock on `ℝ`, `s ↦ peacockCallPrice μ s K` is differentiable at
`t`, `peacockCallPrice μ t` is differentiable on `ℝ`, `deriv (peacockCallPrice μ t)` is
differentiable at `K`, and `deriv (deriv (peacockCallPrice μ t)) K ≠ 0`, then
`0 ≤ dupireLocalVolSq (peacockCallPrice μ) t K`. -/
theorem dupireLocalVolSq_nonneg_of_isPeacock {μ : ℝ → Measure ℝ}
    (hμ : IsPeacock μ) {t K : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ peacockCallPrice μ s K) t)
    (hd : Differentiable ℝ (peacockCallPrice μ t))
    (hd2 : DifferentiableAt ℝ (deriv (peacockCallPrice μ t)) K)
    (hK : deriv (deriv (peacockCallPrice μ t)) K ≠ 0) :
    0 ≤ dupireLocalVolSq (peacockCallPrice μ) t K := by
  rw [dupireLocalVolSq_apply]
  have h_dt : 0 ≤ deriv (fun s ↦ peacockCallPrice μ s K) t :=
    deriv_nonneg_of_monotone_of_differentiableAt (IsPeacock.monotone_peacockCallPrice hμ K) ht
  have h_conv_K : ConvexOn ℝ Set.univ (peacockCallPrice μ t) :=
    convexOn_peacockCallPrice_strike μ t (hμ.hasFiniteFirstMoment t)
  have h_mono_dK : Monotone (deriv (peacockCallPrice μ t)) := fun K₁ K₂ hle ↦
    h_conv_K.monotoneOn_deriv (fun x _ ↦ hd x) (mem_univ K₁) (mem_univ K₂) hle
  have h_dKK_pos : 0 < deriv (deriv (peacockCallPrice μ t)) K :=
    lt_of_le_of_ne' (deriv_nonneg_of_monotone_of_differentiableAt h_mono_dK hd2) hK
  exact div_nonneg (mul_nonneg zero_le_two h_dt) h_dKK_pos.le

/-- For any family `f : ℝ → ℝ → ℝ` on a domain `D : Set (ℝ × ℝ)` such that at every `p ∈ D`,
`f p.1` and `x ↦ x * f p.1 x` are Lebesgue integrable, `f p.1` is continuous at `p.2` with
`f p.1 p.2 ≠ 0`, and `s ↦ densityCallPrice (f s) p.2` is differentiable at `p.1`, the surface
`(t, K) ↦ 2 * deriv (fun s ↦ densityCallPrice (f s) K) t / f t K` satisfies Dupire's forward PDE
for `s ↦ densityCallPrice (f s)` on `D`. -/
theorem satisfiesDupireForwardPDE_densityCallPrice {f : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ∀ p ∈ D, Integrable (f p.1))
    (hfx : ∀ p ∈ D, Integrable (fun x ↦ x * f p.1 x))
    (hcont : ∀ p ∈ D, ContinuousAt (f p.1) p.2)
    (ht : ∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ densityCallPrice (f s) p.2) p.1)
    (hf_ne : ∀ p ∈ D, f p.1 p.2 ≠ 0) :
    SatisfiesDupireForwardPDE
      (fun t K ↦ 2 * deriv (fun s ↦ densityCallPrice (f s) K) t / f t K)
      (fun s ↦ densityCallPrice (f s)) D := by
  refine ⟨ht,
    fun p hp ↦ Eventually.of_forall fun u ↦
      (hasDerivAt_densityCallPrice (hf p hp) (hfx p hp) u).differentiableAt,
    fun p hp ↦
      (hasDerivAt_deriv_densityCallPrice (hf p hp) (hfx p hp) (hcont p hp)).differentiableAt,
    fun p hp ↦ ?_⟩
  rw [deriv_deriv_densityCallPrice_eq (hf p hp) (hfx p hp) (hcont p hp)]
  have hne := hf_ne p hp
  field_simp [hne]

/-- For any family `f : ℝ → ℝ → ℝ` such that `f t` and `x ↦ x * f t x` are Lebesgue integrable,
`f t` is continuous at `K` with `f t K ≠ 0`, and `s ↦ densityCallPrice (f s) K` is differentiable
at `t`, Dupire's squared local volatility for `s ↦ densityCallPrice (f s)` at `(t, K)` equals
`2 * deriv (fun s ↦ densityCallPrice (f s) K) t / f t K`. -/
theorem dupireLocalVolSq_densityCallPrice_eq {f : ℝ → ℝ → ℝ} {t K : ℝ}
    (hf : Integrable (f t)) (hfx : Integrable (fun x ↦ x * f t x))
    (hcont : ContinuousAt (f t) K)
    (ht : DifferentiableAt ℝ (fun s ↦ densityCallPrice (f s) K) t)
    (hf_ne : f t K ≠ 0) :
    dupireLocalVolSq (fun s ↦ densityCallPrice (f s)) t K =
      2 * deriv (fun s ↦ densityCallPrice (f s) K) t / f t K := by
  have hPDE := satisfiesDupireForwardPDE_densityCallPrice (f := f) (D := {(t, K)})
    (fun _ hp ↦ hp ▸ hf) (fun _ hp ↦ hp ▸ hfx) (fun _ hp ↦ hp ▸ hcont)
    (fun _ hp ↦ hp ▸ ht) (fun _ hp ↦ hp ▸ hf_ne)
  have hcurv : deriv (deriv (densityCallPrice (f t))) K ≠ 0 := by
    rwa [deriv_deriv_densityCallPrice_eq hf hfx hcont]
  exact (eq_dupireLocalVolSq_of_satisfiesDupireForwardPDE hPDE (mem_singleton (t, K)) hcurv).symm

/-- For any family of a.e.-measurable nonnegative Lebesgue densities `f : ℝ → ℝ → ℝ` with
`x ↦ callPayoff K x * f s x` Lebesgue integrable for all `s : ℝ` and marginal measures
`μ s = volume.withDensity (fun x ↦ ENNReal.ofReal (f s x))`, if `f t` and `x ↦ x * f t x` are
Lebesgue integrable, `f t` is continuous at `K` with `f t K ≠ 0`, and
`s ↦ peacockCallPrice μ s K` is differentiable at `t`, then
`dupireLocalVolSq (peacockCallPrice μ) t K = 2 * deriv (fun s ↦ peacockCallPrice μ s K) t / f t K`.
-/
theorem dupireLocalVolSq_peacockCallPrice_withDensity_eq {f : ℝ → ℝ → ℝ} {t K : ℝ}
    (hf_meas : ∀ s, AEMeasurable (f s) volume) (hf_nonneg : ∀ s x, 0 ≤ f s x)
    (hf_call : ∀ s, Integrable (fun x ↦ callPayoff K x * f s x))
    (hf : Integrable (f t)) (hfx : Integrable (fun x ↦ x * f t x))
    (hcont : ContinuousAt (f t) K)
    (ht : DifferentiableAt ℝ
      (fun s ↦ peacockCallPrice (fun u ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f u x))) s K)
      t)
    (hf_ne : f t K ≠ 0) :
    dupireLocalVolSq
        (peacockCallPrice (fun u ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f u x)))) t K =
      2 * deriv
        (fun s ↦ peacockCallPrice (fun u ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f u x))) s K)
        t / f t K := by
  let μ : ℝ → Measure ℝ := fun u ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f u x))
  have h_time : (fun s ↦ peacockCallPrice μ s K) = fun s ↦ densityCallPrice (f s) K :=
    funext fun s ↦ peacockCallPrice_withDensity_eq_densityCallPrice s
      (hf_meas s) (hf_nonneg s) (hf_call s)
  have h_strike : peacockCallPrice μ t = densityCallPrice (f t) :=
    funext fun K' ↦ peacockCallPrice_withDensity_eq_densityCallPrice t
      (hf_meas t) (hf_nonneg t) (integrable_callPayoff_mul hf hfx K')
  rw [h_time] at ht
  rw [dupireLocalVolSq_apply, h_time, h_strike, ← dupireLocalVolSq_apply]
  exact dupireLocalVolSq_densityCallPrice_eq hf hfx hcont ht hf_ne

/-! ### Positive and negative Dupire forward PDE witnesses -/

/-- Positive witness: the smooth quadratic surface `C(t, K) = t + K * K` satisfies Dupire's forward
PDE on `Set.univ` with constant unit squared local volatility `σSq ≡ 1`. -/
theorem satisfiesDupireForwardPDE_add_sq :
    SatisfiesDupireForwardPDE (fun _ _ ↦ 1) (fun t K ↦ t + K * K) Set.univ := by
  have hd_K1 : ∀ t K : ℝ, HasDerivAt (fun z : ℝ ↦ t + z * z) (2 * K) K := fun t K ↦
    (((hasDerivAt_id' K).mul (hasDerivAt_id' K)).const_add t).congr_deriv (by ring)
  have hd_K1_eq : ∀ t : ℝ, deriv (fun z : ℝ ↦ t + z * z) = fun K ↦ 2 * K := fun t ↦
    funext fun K ↦ (hd_K1 t K).deriv
  refine ⟨fun p _ ↦ ((hasDerivAt_id' p.1).add_const (p.2 * p.2)).differentiableAt,
    fun p _ ↦ Eventually.of_forall fun u ↦ (hd_K1 p.1 u).differentiableAt,
    fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · rw [hd_K1_eq p.1]
    exact ((hasDerivAt_id' p.2).const_mul 2).differentiableAt
  · rw [((hasDerivAt_id' p.1).add_const (p.2 * p.2)).deriv, hd_K1_eq p.1,
      ((hasDerivAt_id' p.2).const_mul 2).deriv]
    ring

/-- Zero-curvature negative witness: for every squared volatility surface `σSq : ℝ → ℝ → ℝ`, the
smooth surface `C(t, K) = t` does not satisfy Dupire's forward PDE on `Set.univ`. -/
theorem not_satisfiesDupireForwardPDE_fst (σSq : ℝ → ℝ → ℝ) :
    ¬ SatisfiesDupireForwardPDE σSq (fun t _ ↦ t) Set.univ := by
  intro h
  have h0 := h.deriv_time_eq (mem_univ (0, 0))
  have hd_t : deriv (fun s : ℝ ↦ s) 0 = 1 := (hasDerivAt_id' (0 : ℝ)).deriv
  have hd_K1 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun z ↦ (hasDerivAt_const z (0 : ℝ)).deriv
  have hd_K2 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) 0 = 0 := by
    rw [hd_K1, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv]
  dsimp only at h0
  rw [hd_t, hd_K2, mul_zero] at h0
  exact one_ne_zero h0

/-- Non-smooth negative witness: for every squared volatility surface `σSq : ℝ → ℝ → ℝ`, the
surface `C(t, K) = |t| + K * K` fails Dupire's forward PDE on `Set.univ` because `s ↦ |s|` is not
differentiable at `0`. -/
theorem not_satisfiesDupireForwardPDE_abs_add_sq (σSq : ℝ → ℝ → ℝ) :
    ¬ SatisfiesDupireForwardPDE σSq (fun t K ↦ |t| + K * K) Set.univ := by
  intro h
  have hd0 := h.differentiableAt_time (mem_univ (0, 0))
  dsimp only at hd0
  simp only [mul_zero, add_zero] at hd0
  have heven : HasDerivAt (fun s : ℝ ↦ |s|) (-deriv (fun s : ℝ ↦ |s|) 0) 0 := by
    have hd0' : HasDerivAt (fun s : ℝ ↦ |s|) (deriv (fun s : ℝ ↦ |s|) 0) (-(0 : ℝ)) := by
      simpa using hd0.hasDerivAt
    have hcomp := hd0'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hfn : ((fun s : ℝ ↦ |s|) ∘ Neg.neg) = fun s : ℝ ↦ |s| := funext abs_neg
    rw [hfn] at hcomp
    simpa using hcomp
  have hd_zero : deriv (fun s : ℝ ↦ |s|) 0 = 0 := by linarith [hd0.hasDerivAt.unique heven]
  have hd_ge_one : 1 ≤ deriv (fun s : ℝ ↦ |s|) 0 := by
    refine ge_of_tendsto hd0.hasDerivAt.tendsto_slope_zero_right
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s (hs : 0 < s) ↦ ?_))
    dsimp only [smul_eq_mul]
    rw [zero_add, abs_zero, sub_zero, abs_of_pos hs, inv_mul_cancel₀ hs.ne']
  linarith

end DupireForwardPDE

end PaperLib.ProbabilityTheory
