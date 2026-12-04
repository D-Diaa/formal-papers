module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Wellner and van Zuijlen Empirical-Process Inequalities

This module develops the Wellner--Bennett rate function `wellnerH`, its explicit Lambert-$W_0$
inverse `wellnerHInv`, the ratio monotonicity needed for uniform empirical-process envelopes, and
three classical maximal inequalities for empirical distribution functions:

1. **Wellner's (1978) maximal inequality** (`wellner_maximal_ineq_superUniform`,
   `wellner_maximal_ineq`, `wellner_maximal_ineq_le`) via a backward exponential submartingale on
   finite decreasing grids, Doob's maximal inequality, rational exhaustion, and quantile coupling.
2. **Uniform Wellner inequality** (`uniform_wellner_ineq_superUniform`, `uniform_wellner_ineq`)
   via dyadic peeling on $[2^{-k}, 2^{-(k-1)}]$ with Basel-normalized failure budgets.
3. **van Zuijlen's (1978) heterogeneous linear-bound inequality** (`van_zuijlen_ineq`,
   `van_zuijlen_lambertW`) via a Chernoff union bound over count levels $k = 1, \dots, N$ and
   exact Lambert-$W_0$ calibration.

## Main declarations

* `ProbabilityTheory.wellnerH`, `ProbabilityTheory.wellnerH_def`,
  `ProbabilityTheory.wellnerHInv`, `ProbabilityTheory.wellnerHInv_def`: Wellner--Bennett rate
  function $h(x) = x(\ln x - 1) + 1$ and inverse $h^{-1}(y) = \exp(1 + W_0((y - 1) / e))$.
* `ProbabilityTheory.wellnerH_wellnerHInv`, `ProbabilityTheory.wellnerHInv_wellnerH`,
  `ProbabilityTheory.strictMonoOn_wellnerH`, `ProbabilityTheory.strictMonoOn_wellnerHInv`,
  `ProbabilityTheory.monotoneOn_wellnerHInv`, `ProbabilityTheory.measurable_wellnerHInv`:
  inversion, monotonicity, and measurability API.
* `ProbabilityTheory.strictMonoOn_wellnerH_div`, `ProbabilityTheory.strictAntiOn_wellnerHInv_div`,
  `ProbabilityTheory.antitoneOn_wellnerHInv_div`, `ProbabilityTheory.mul_wellnerHInv_div_mono`:
  monotonicity of $x \mapsto h(x)/x$, $z \mapsto h^{-1}(z)/z$, and $u \mapsto u\,h^{-1}(c/u)$.
* `ProbabilityTheory.wellner_maximal_ineq_superUniform`, `ProbabilityTheory.wellner_maximal_ineq`,
  `ProbabilityTheory.wellner_maximal_ineq_le`: Wellner's maximal inequality.
* `ProbabilityTheory.uniform_wellner_ineq_superUniform`, `ProbabilityTheory.uniform_wellner_ineq`:
  uniform Wellner upper envelope on $(0, 1]$.
* `ProbabilityTheory.van_zuijlen_ineq`, `ProbabilityTheory.van_zuijlen_lambertW`: van Zuijlen's
  heterogeneous linear bound and its Lambert-$W_0$ calibration.

## References

* J. A. Wellner, *Limit theorems for the ratio of the empirical distribution function to the true
  distribution function*, Z. Wahrsch. Verw. Gebiete 45 (1978), 73--88.
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, Wiley,
  1986, Chapters 10 and 25.
* M. C. A. van Zuijlen, *Properties of the empirical distribution function for independent
  nonidentically distributed random variables*, Ann. Probab. 6 (1978), no. 2, 250--266.
* I. Meah, G. Blanchard, and E. Roquain, *False discovery proportion envelopes with
  $m$-consistency*, J. Mach. Learn. Res. 25 (2024), Paper No. 270.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Bennett--Wellner rate function and Lambert-$W_0$ inverse -/

/-- The Wellner--Bennett rate function $h(x) = x (\ln x - 1) + 1$. -/
def wellnerH (x : ℝ) : ℝ :=
  x * (Real.log x - 1) + 1

/-- Definitional unfolding of `ProbabilityTheory.wellnerH`. -/
theorem wellnerH_def (x : ℝ) : wellnerH x = x * (Real.log x - 1) + 1 := by
  rfl

/-- Normalization of `wellnerH` at $1$: $h(1) = 0$. -/
@[simp, grind =]
theorem wellnerH_one : wellnerH 1 = 0 := by
  simp [wellnerH_def]

/-- Nonnegativity of `wellnerH` on $[0, \infty)$. -/
theorem wellnerH_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wellnerH x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [wellnerH_def]
  · rw [wellnerH_def]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at hlog
    have hmul : x * (1 - x⁻¹) ≤ x * Real.log x :=
      mul_le_mul_of_nonneg_left (by linarith) hxpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hxpos.ne'] at hmul
    linarith

/-- `wellnerH` is continuous on $(0, \infty)$. -/
theorem continuousOn_wellnerH : ContinuousOn wellnerH (Ioi 0) := by
  have heq : wellnerH = fun x ↦ x * (Real.log x - 1) + 1 := funext wellnerH_def
  rw [heq]
  exact (continuousOn_id.mul
    ((Real.continuousOn_log.mono fun _ hx ↦ (mem_Ioi.mp hx).ne').sub continuousOn_const)).add
    continuousOn_const

/-- `wellnerH` is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_wellnerH : StrictMonoOn wellnerH (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_wellnerH.mono fun _ hx ↦ zero_lt_one.trans_le hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (Real.log t - 1) + 1)
      (1 * (Real.log x - 1) + x * x⁻¹) x :=
    ((hasDerivAt_id x).mul ((Real.hasDerivAt_log hx0.ne').sub_const 1)).add_const 1
  have heq : wellnerH = fun t : ℝ ↦ t * (Real.log t - 1) + 1 := funext wellnerH_def
  rw [heq, h1.deriv, one_mul, mul_inv_cancel₀ hx0.ne', sub_add_cancel]
  exact Real.log_pos hx

/-- Strict positivity of `wellnerH` on $(1, \infty)$. -/
theorem wellnerH_pos {x : ℝ} (hx : 1 < x) : 0 < wellnerH x := by
  simpa [wellnerH_one] using strictMonoOn_wellnerH self_mem_Ici hx.le hx

/-- Explicit Lambert-$W_0$ inverse of `wellnerH` on $[0, \infty)$ onto $[1, \infty)$, given by
$h^{-1}(y) = \exp(1 + W_0((y - 1) / e))$. -/
def wellnerHInv (y : ℝ) : ℝ :=
  Real.exp (1 + Real.lambertW ((y - 1) / Real.exp 1))

/-- Definitional unfolding of `ProbabilityTheory.wellnerHInv`. -/
theorem wellnerHInv_def (y : ℝ) :
    wellnerHInv y = Real.exp (1 + Real.lambertW ((y - 1) / Real.exp 1)) := by
  rfl

private lemma neg_exp_neg_one_le_mul_exp (w : ℝ) : -Real.exp (-1) ≤ w * Real.exp w := by
  have h1 : -(w + 1) + 1 ≤ Real.exp (-(w + 1)) := Real.add_one_le_exp (-(w + 1))
  have h2 := mul_le_mul_of_nonneg_right (show -w ≤ Real.exp (-(w + 1)) by linarith)
    (Real.exp_pos w).le
  rw [← Real.exp_add, show -(w + 1) + w = -1 by ring] at h2
  linarith

private lemma neg_exp_neg_one_le_sub_div_exp {y : ℝ} (hy : 0 ≤ y) :
    -Real.exp (-1) ≤ (y - 1) / Real.exp 1 := by
  rw [Real.exp_neg, sub_div, one_div]
  linarith [div_nonneg hy (Real.exp_pos 1).le]

private lemma neg_exp_neg_one_lt_sub_div_exp {y : ℝ} (hy : 0 < y) :
    -Real.exp (-1) < (y - 1) / Real.exp 1 := by
  rw [Real.exp_neg, sub_div, one_div]
  linarith [div_pos hy (Real.exp_pos 1)]

/-- Normalization of `wellnerHInv` at $0$: $h^{-1}(0) = 1$. -/
@[simp, grind =]
theorem wellnerHInv_zero : wellnerHInv 0 = 1 := by
  rw [wellnerHInv_def, show ((0 : ℝ) - 1) / Real.exp 1 = -Real.exp (-1) by rw [Real.exp_neg]; ring,
    Real.lambertW_neg_exp_neg_one]
  norm_num

/-- Lower bound $1 \le h^{-1}(y)$ for every $y \ge 0$. -/
theorem one_le_wellnerHInv {y : ℝ} (hy : 0 ≤ y) : 1 ≤ wellnerHInv y := by
  rw [wellnerHInv_def]
  exact Real.one_le_exp (by linarith [Real.lambertW_ge_neg_one (neg_exp_neg_one_le_sub_div_exp hy)])

/-- Strict lower bound $1 < h^{-1}(y)$ for every $y > 0$. -/
theorem one_lt_wellnerHInv {y : ℝ} (hy : 0 < y) : 1 < wellnerHInv y := by
  rw [wellnerHInv_def]
  exact Real.one_lt_exp_iff.mpr
    (by linarith [Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_sub_div_exp hy)])

/-- Right-inverse identity $h(h^{-1}(y)) = y$ for every $y \ge 0$. -/
theorem wellnerH_wellnerHInv {y : ℝ} (hy : 0 ≤ y) : wellnerH (wellnerHInv y) = y := by
  rw [wellnerH_def, wellnerHInv_def, Real.log_exp]
  set w := Real.lambertW ((y - 1) / Real.exp 1)
  have hmul : w * Real.exp w = (y - 1) / Real.exp 1 :=
    Real.lambertW_mul_exp (neg_exp_neg_one_le_sub_div_exp hy)
  calc Real.exp (1 + w) * (1 + w - 1) + 1
      = Real.exp 1 * (w * Real.exp w) + 1 := by rw [Real.exp_add]; ring
    _ = Real.exp 1 * ((y - 1) / Real.exp 1) + 1 := by rw [hmul]
    _ = y := by field_simp [(Real.exp_pos 1).ne']; ring

/-- Left-inverse identity $h^{-1}(h(x)) = x$ for every $x \ge 1$. -/
theorem wellnerHInv_wellnerH {x : ℝ} (hx : 1 ≤ x) : wellnerHInv (wellnerH x) = x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [wellnerHInv_def, wellnerH_def]
  set w := Real.log x - 1
  have hw : -1 ≤ w := by linarith [Real.log_nonneg hx]
  have harg : (x * (Real.log x - 1) + 1 - 1) / Real.exp 1 = w * Real.exp w := by
    rw [Real.exp_sub, Real.exp_log hx0]; ring
  rw [harg, Real.lambertW_mul_exp_self hw, show 1 + w = Real.log x by simp [w], Real.exp_log hx0]

/-- `wellnerHInv` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_wellnerHInv : StrictMonoOn wellnerHInv (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [wellnerHInv_def, wellnerHInv_def]
  have hW : Real.lambertW ((y₁ - 1) / Real.exp 1) < Real.lambertW ((y₂ - 1) / Real.exp 1) :=
    Real.lambertW_strictMonoOn (neg_exp_neg_one_le_sub_div_exp hy₁)
      (neg_exp_neg_one_le_sub_div_exp hy₂)
      (div_lt_div_of_pos_right (sub_lt_sub_right hlt 1) (Real.exp_pos 1))
  exact Real.exp_lt_exp.mpr (by linarith)

/-- `wellnerHInv` is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_wellnerHInv : MonotoneOn wellnerHInv (Ici 0) :=
  strictMonoOn_wellnerHInv.monotoneOn

/-- Order equivalence $h(x) \le y \iff x \le h^{-1}(y)$ for $x \ge 1$ and $y \ge 0$. -/
theorem wellnerH_le_iff {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    wellnerH x ≤ y ↔ x ≤ wellnerHInv y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← wellnerHInv_wellnerH hx]
    exact monotoneOn_wellnerHInv (wellnerH_nonneg (zero_le_one.trans hx)) hy h
  · rw [← wellnerH_wellnerHInv hy]
    exact strictMonoOn_wellnerH.monotoneOn hx (one_le_wellnerHInv hy) h

private lemma measurable_lambertW : Measurable Real.lambertW := by
  refine measurable_of_restrict_of_restrict_compl (s := Ici (-Real.exp (-1))) measurableSet_Ici
    (continuousOn_iff_continuous_domRestrict.mp Real.continuousOn_lambertW).measurable ?_
  have hconst : ∀ a b : ((Ici (-Real.exp (-1)))ᶜ : Set ℝ),
      Real.lambertW a.1 = Real.lambertW b.1 := by
    intro a b
    have hna : ∀ x : ℝ, x < -Real.exp (-1) → ¬ ∃ w ∈ Ici (-1 : ℝ), w * Real.exp w = x :=
      fun x hx ⟨w, _, hwx⟩ ↦ by linarith [neg_exp_neg_one_le_mul_exp w]
    rw [Real.lambertW_def, Real.lambertW_def, Function.invFunOn, Function.invFunOn]
    split_ifs with h1 h2 h3
    · exact False.elim (hna a.1 (not_le.mp a.2) h1)
    · exact False.elim (hna a.1 (not_le.mp a.2) h1)
    · exact False.elim (hna b.1 (not_le.mp b.2) h3)
    · rfl
  let a₀ : ((Ici (-Real.exp (-1)))ᶜ : Set ℝ) := ⟨-Real.exp (-1) - 1, by simp⟩
  have heq : (fun a : ((Ici (-Real.exp (-1)))ᶜ : Set ℝ) ↦ Real.lambertW a.1) =
      fun _ ↦ Real.lambertW a₀.1 := funext fun a ↦ hconst a a₀
  change Measurable (fun a : ((Ici (-Real.exp (-1)))ᶜ : Set ℝ) ↦ Real.lambertW a.1)
  rw [heq]
  exact measurable_const

/-- `wellnerHInv` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_wellnerHInv : Measurable wellnerHInv := by
  rw [show wellnerHInv = fun y ↦ Real.exp (1 + Real.lambertW ((y - 1) / Real.exp 1)) from
    funext wellnerHInv_def]
  exact Real.continuous_exp.measurable.comp
    (measurable_const.add (measurable_lambertW.comp
      ((measurable_id.sub_const 1).div_const (Real.exp 1))))

/-- The ratio $x \mapsto h(x) / x = \ln x - 1 + x^{-1}$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_wellnerH_div : StrictMonoOn (fun x ↦ wellnerH x / x) (Ici 1) := by
  have heq : EqOn (fun x ↦ wellnerH x / x) (fun x ↦ Real.log x - 1 + x⁻¹) (Ici 1) := fun x hx ↦ by
    dsimp only
    rw [wellnerH_def]
    field_simp [(zero_lt_one.trans_le hx).ne']
  refine StrictMonoOn.congr ?_ heq.symm
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun x hx ↦ ?_
  · exact ((Real.continuousOn_log.mono fun _ hx ↦ (zero_lt_one.trans_le hx).ne').sub
      continuousOn_const).add (continuousOn_inv₀.mono fun _ hx ↦ (zero_lt_one.trans_le hx).ne')
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log t - 1 + t⁻¹) (x⁻¹ + -(x ^ 2)⁻¹) x :=
      ((Real.hasDerivAt_log hx0.ne').sub_const 1).add (hasDerivAt_inv hx0.ne')
    rw [h1.deriv, show x⁻¹ + -(x ^ 2)⁻¹ = (x - 1) / x ^ 2 by field_simp [hx0.ne']; ring]
    exact div_pos (by linarith [mem_Ioi.mp hx]) (sq_pos_of_pos hx0)

/-- The inverse ratio $z \mapsto h^{-1}(z) / z$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_wellnerHInv_div : StrictAntiOn (fun z ↦ wellnerHInv z / z) (Ioi 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hz₁' : 0 < z₁ := mem_Ioi.mp hz₁
  have hz₂' : 0 < z₂ := mem_Ioi.mp hz₂
  have hx₁ : 1 < wellnerHInv z₁ := one_lt_wellnerHInv hz₁'
  have hx₂ : 1 < wellnerHInv z₂ := one_lt_wellnerHInv hz₂'
  have hratio := strictMonoOn_wellnerH_div hx₁.le hx₂.le
    (strictMonoOn_wellnerHInv hz₁'.le hz₂'.le hlt)
  dsimp only at hratio ⊢
  rw [wellnerH_wellnerHInv hz₁'.le, wellnerH_wellnerHInv hz₂'.le] at hratio
  simpa only [inv_div] using inv_strictAnti₀ (div_pos hz₁' (zero_lt_one.trans hx₁)) hratio

/-- The inverse ratio $z \mapsto h^{-1}(z) / z$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_wellnerHInv_div : AntitoneOn (fun z ↦ wellnerHInv z / z) (Ioi 0) :=
  strictAntiOn_wellnerHInv_div.antitoneOn

/-- For every $c > 0$, the scaled envelope $u \mapsto u\, h^{-1}(c / u)$ is monotone increasing
on $(0, \infty)$. -/
theorem mul_wellnerHInv_div_mono {c : ℝ} (hc : 0 < c) :
    MonotoneOn (fun u ↦ u * wellnerHInv (c / u)) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have hu₁' : 0 < u₁ := mem_Ioi.mp hu₁
  have hu₂' : 0 < u₂ := mem_Ioi.mp hu₂
  have hanti := antitoneOn_wellnerHInv_div (div_pos hc hu₂') (div_pos hc hu₁')
    (div_le_div_of_nonneg_left hc.le hu₁' hle)
  dsimp only at hanti ⊢
  have h1 : wellnerHInv (c / u₁) / (c / u₁) = (u₁ * wellnerHInv (c / u₁)) / c := by
    field_simp [hc.ne', hu₁'.ne']
  have h2 : wellnerHInv (c / u₂) / (c / u₂) = (u₂ * wellnerHInv (c / u₂)) / c := by
    field_simp [hc.ne', hu₂'.ne']
  rw [h1, h2] at hanti
  exact (div_le_div_iff_of_pos_right hc).mp hanti

/-! ### Section 2: Wellner's (1978) maximal inequality -/

private def unifUnit : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unifUnit : IsProbabilityMeasure unifUnit :=
  ⟨by simp [unifUnit]⟩

private def prodUnif (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ unifUnit)

private lemma isProbabilityMeasure_prodUnif (N : ℕ) : IsProbabilityMeasure (prodUnif N) := by
  have := isProbabilityMeasure_unifUnit
  dsimp only [prodUnif]
  infer_instance

private lemma unifUnit_real_Iic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    unifUnit.real (Iic u) = u := by
  rw [unifUnit, measureReal_restrict_apply measurableSet_Iic]
  have hset : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨hxu, hx0, _⟩ ↦ ⟨hx0, hxu⟩, fun ⟨hx0, hxu⟩ ↦ ⟨hxu, hx0, hxu.trans hu1⟩⟩
  rw [hset, Real.volume_real_Icc_of_le hu0, sub_zero]

private lemma integral_exp_indicator_unifUnit_Iic {u v c : ℝ}
    (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1) :
    ∫ x in Iic u, Real.exp (c * (Iic v).indicator (fun _ ↦ (1 : ℝ)) x) ∂unifUnit =
      v * Real.exp c + (u - v) := by
  have hunion : Iic u = Iic v ∪ Ioc v u := by
    ext x; simp only [mem_Iic, mem_union, mem_Ioc]
    exact ⟨fun hxu ↦ (le_or_gt x v).imp id fun h ↦ ⟨h, hxu⟩,
      fun h ↦ h.elim (fun h' ↦ h'.trans hvu) And.right⟩
  have hdisj : Disjoint (Iic v) (Ioc v u) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (not_lt.mpr hx₁) hx₂.1
  have := isProbabilityMeasure_unifUnit
  have hint : Integrable
      (fun x ↦ Real.exp (c * (Iic v).indicator (fun _ ↦ (1 : ℝ)) x)) unifUnit := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.indicator measurableSet_Iic))).aestronglyMeasurable
      (max (Real.exp c) 1) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ≤ v
    · simp [indicator_of_mem (mem_Iic.mpr hx), Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp [indicator_of_notMem (show x ∉ Iic v from hx)]
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
  have hI1 : ∫ x in Iic v, Real.exp (c * (Iic v).indicator (fun _ ↦ (1 : ℝ)) x) ∂unifUnit =
      v * Real.exp c := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ Real.exp c)
        (fun x hx ↦ by simp [indicator_of_mem hx]),
      setIntegral_const, smul_eq_mul, unifUnit_real_Iic hv0 (hvu.trans hu1)]
  have hI2 : ∫ x in Ioc v u, Real.exp (c * (Iic v).indicator (fun _ ↦ (1 : ℝ)) x) ∂unifUnit =
      u - v := by
    have hvol : unifUnit.real (Ioc v u) = u - v := by
      have hsub : Ioc v u ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hv0.trans hx.1.le, hx.2.trans hu1⟩
      rw [unifUnit, measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub,
        Real.volume_real_Ioc_of_le hvu]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1 : ℝ))
        (fun x hx ↦ by simp [indicator_of_notMem (show x ∉ Iic v from not_le.mpr hx.1)]),
      setIntegral_const, smul_eq_mul, mul_one, hvol]
  rw [hI1, hI2]

private lemma mul_exp_le_integral_exp_indicator_unifUnit {u v c : ℝ}
    (hu0 : 0 < u) (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1) :
    u * Real.exp ((v / u) * c) ≤
      ∫ x in Iic u, Real.exp (c * (Iic v).indicator (fun _ ↦ (1 : ℝ)) x) ∂unifUnit := by
  rw [integral_exp_indicator_unifUnit_Iic hv0 hvu hu1]
  have hconv := convexOn_exp.2 (mem_univ c) (mem_univ (0 : ℝ))
    (div_nonneg hv0 hu0.le) (div_nonneg (sub_nonneg.mpr hvu) hu0.le)
    (by field_simp [hu0.ne']; ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hu0.le
  have hrhs : u * (v / u * Real.exp c + (u - v) / u) = v * Real.exp c + (u - v) := by
    field_simp [hu0.ne']
  linarith

private def empCount (N : ℕ) (t : ℝ) (ω : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (ω i)

private lemma empCount_le_card (N : ℕ) (t : ℝ) (ω : Fin N → ℝ) : empCount N t ω ≤ N := by
  calc empCount N t ω
      ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        by_cases h : ω i ≤ t <;> simp [h]
    _ = N := by simp

private lemma empCount_mono {N : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (ω : Fin N → ℝ) :
    empCount N t₁ ω ≤ empCount N t₂ ω :=
  Finset.sum_le_sum fun i _ ↦ by
    by_cases h₁ : ω i ≤ t₁
    · simp [h₁, h₁.trans ht]
    · by_cases h₂ : ω i ≤ t₂ <;> simp [h₁, h₂]

private lemma measurable_empCount (N : ℕ) (t : ℝ) : Measurable (empCount N t) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)

private lemma integrable_exp_empCount {N : ℕ} {θ u : ℝ} (hθ : 0 ≤ θ) (hu0 : 0 < u) :
    Integrable (fun ω : Fin N → ℝ ↦ Real.exp (θ * ((N : ℝ)⁻¹ * empCount N u ω) / u))
      (prodUnif N) := by
  have := isProbabilityMeasure_prodUnif N
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_const.mul (measurable_empCount N u))).div_const
        u)).aestronglyMeasurable
    (Real.exp (θ * ((N : ℝ)⁻¹ * N) / u)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (empCount_le_card N u ω) (inv_nonneg.mpr (Nat.cast_nonneg N))) hθ)
    hu0.le)

private def wellnerTrunc (N : ℕ) (u : ℝ) (ω : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ max (ω i) u

private lemma measurable_wellnerTrunc (N : ℕ) (u : ℝ) : Measurable (wellnerTrunc N u) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).max measurable_const

private def wellnerFiltration (N : ℕ) {t : ℕ → ℝ} (ht : Antitone t) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → ℝ)) where
  seq k := MeasurableSpace.comap (wellnerTrunc N (t k)) inferInstance
  mono' k l hkl := by
    dsimp only
    have hcomp : wellnerTrunc N (t k) = wellnerTrunc N (t k) ∘ wellnerTrunc N (t l) := by
      funext ω i; simp only [Function.comp_apply, wellnerTrunc, max_assoc, max_eq_right (ht hkl)]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_wellnerTrunc N (t k)).comap_le
  le' k := (measurable_wellnerTrunc N (t k)).comap_le

private lemma setIntegral_piEquiv_fst {N : ℕ} (I : Finset (Fin N))
    {s : Set (Fin N → ℝ)} (hs : MeasurableSet s)
    {BI : Set ({i : Fin N // i ∈ I} → ℝ)} {CIc : Set ({i : Fin N // i ∉ I} → ℝ)}
    {f : (Fin N → ℝ) → ℝ} {g : ({i : Fin N // i ∈ I} → ℝ) → ℝ}
    (hpre : MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) (fun i ↦ i ∈ I) ⁻¹'
      (BI ×ˢ CIc) = s)
    (heq : ∀ ω ∈ s, f ω = g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ)
      (fun i ↦ i ∈ I) ω).1)) :
    ∫ ω in s, f ω ∂(prodUnif N) =
      (∫ x in BI, g x ∂(Measure.pi fun _ : {i : Fin N // i ∈ I} ↦ unifUnit)) *
        (Measure.pi fun _ : {i : Fin N // i ∉ I} ↦ unifUnit).real CIc := by
  classical
  have := isProbabilityMeasure_unifUnit
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) (fun i ↦ i ∈ I)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ unifUnit) (fun i ↦ i ∈ I)
  calc ∫ ω in s, f ω ∂(prodUnif N)
      = ∫ ω in e ⁻¹' (BI ×ˢ CIc), g (e ω).1 * 1 ∂(prodUnif N) := by
        rw [hpre]
        exact setIntegral_congr_fun hs fun ω hω ↦ by rw [mul_one, heq ω hω]
    _ = ∫ p in BI ×ˢ CIc, g p.1 * 1 ∂((Measure.pi fun _ : {i : Fin N // i ∈ I} ↦ unifUnit).prod
          (Measure.pi fun _ : {i : Fin N // i ∉ I} ↦ unifUnit)) := by
        convert hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ g p.1 * 1)
          (BI ×ˢ CIc) using 2
        · rfl
        · congr! 4
    _ = (∫ x in BI, g x ∂(Measure.pi fun _ : {i : Fin N // i ∈ I} ↦ unifUnit)) *
          ∫ _ in CIc, (1 : ℝ) ∂(Measure.pi fun _ : {i : Fin N // i ∉ I} ↦ unifUnit) :=
        setIntegral_prod_mul g (fun _ ↦ (1 : ℝ)) BI CIc
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

private lemma setIntegral_exp_empCount_step {N : ℕ} {θ u v : ℝ}
    (hθ : 0 ≤ θ) (hv0 : 0 < v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    ∫ ω in wellnerTrunc N u ⁻¹' A,
      Real.exp (θ * ((N : ℝ)⁻¹ * empCount N u ω) / u) ∂(prodUnif N) ≤
    ∫ ω in wellnerTrunc N u ⁻¹' A,
      Real.exp (θ * ((N : ℝ)⁻¹ * empCount N v ω) / v) ∂(prodUnif N) := by
  classical
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  have hu0 : 0 < u := hv0.trans_le hvu
  set fU : (Fin N → ℝ) → ℝ := fun ω ↦ Real.exp (θ * ((N : ℝ)⁻¹ * empCount N u ω) / u)
  set fV : (Fin N → ℝ) → ℝ := fun ω ↦ Real.exp (θ * ((N : ℝ)⁻¹ * empCount N v ω) / v)
  set s := wellnerTrunc N u ⁻¹' A
  have hs : MeasurableSet s := hA.preimage (measurable_wellnerTrunc N u)
  let E : Finset (Fin N) → Set (Fin N → ℝ) :=
    fun I ↦ Set.univ.pi fun i ↦ if i ∈ I then Iic u else Ioi u
  have hE_meas : ∀ I, MeasurableSet (E I) := fun I ↦
    MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioi]
  have hE_disj : Pairwise fun I J : Finset (Fin N) ↦ Disjoint (s ∩ E I) (s ∩ E J) := by
    intro I J hIJ
    refine Set.disjoint_left.mpr fun ω hωI hωJ ↦ hIJ (Finset.ext fun i ↦ ?_)
    have hI := hωI.2 i (mem_univ i)
    have hJ := hωJ.2 i (mem_univ i)
    by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J
    · simp [hiI, hiJ]
    · simp only [hiI, ↓reduceIte, mem_Iic] at hI
      simp only [hiJ, ↓reduceIte, mem_Ioi] at hJ
      exact absurd (hJ.trans_le hI) (lt_irrefl _)
    · simp only [hiI, ↓reduceIte, mem_Ioi] at hI
      simp only [hiJ, ↓reduceIte, mem_Iic] at hJ
      exact absurd (hI.trans_le hJ) (lt_irrefl _)
    · simp [hiI, hiJ]
  have hE_cover : s = ⋃ I : Finset (Fin N), (s ∩ E I) := by
    ext ω; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hωs ↦ ⟨Finset.univ.filter fun i : Fin N ↦ ω i ≤ u, hωs, fun i _ ↦ ?_⟩,
      fun ⟨_, hωs, _⟩ ↦ hωs⟩
    by_cases hi : ω i ≤ u <;> simp [hi, lt_of_not_ge]
  rw [hE_cover, integral_iUnion_fintype (fun I ↦ hs.inter (hE_meas I)) hE_disj
      (fun _ ↦ (integrable_exp_empCount hθ hu0).integrableOn),
    integral_iUnion_fintype (fun I ↦ hs.inter (hE_meas I)) hE_disj
      (fun _ ↦ (integrable_exp_empCount hθ hv0).integrableOn)]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) (fun i ↦ i ∈ I)
  set πI := Measure.pi (fun _ : {i : Fin N // i ∈ I} ↦ unifUnit)
  set BI : Set ({i : Fin N // i ∈ I} → ℝ) := Set.univ.pi fun _ ↦ Iic u
  set BIc : Set ({i : Fin N // i ∉ I} → ℝ) := Set.univ.pi fun _ ↦ Ioi u
  let emb : ({i : Fin N // i ∉ I} → ℝ) → (Fin N → ℝ) := fun y i ↦ if h : i ∈ I then u else y ⟨i, h⟩
  set CIc : Set ({i : Fin N // i ∉ I} → ℝ) := (emb ⁻¹' A) ∩ BIc
  have hpre : e ⁻¹' (BI ×ˢ CIc) = s ∩ E I := by
    ext ω
    simp only [mem_preimage, mem_prod, mem_inter_iff, BI, CIc, BIc, s, E, mem_univ_pi]
    constructor
    · rintro ⟨hBI, hAω, hBIc⟩
      have htr : wellnerTrunc N u ω = emb (e ω).2 := funext fun i ↦ by
        by_cases h : i ∈ I
        · simp [wellnerTrunc, emb, h, max_eq_right (show ω i ≤ u by simpa [e, h] using hBI ⟨i, h⟩)]
        · simp [wellnerTrunc, emb, e, h,
            max_eq_left (show u < ω i by simpa [e, h] using hBIc ⟨i, h⟩).le]
      exact ⟨by rwa [htr], fun i ↦ by
        by_cases h : i ∈ I
        · simpa [e, h] using hBI ⟨i, h⟩
        · simpa [e, h] using hBIc ⟨i, h⟩⟩
    · rintro ⟨hAω, hEω⟩
      have htr : emb (e ω).2 = wellnerTrunc N u ω := funext fun i ↦ by
        by_cases h : i ∈ I
        · simp [wellnerTrunc, emb, h, max_eq_right (show ω i ≤ u by simpa [h] using hEω i)]
        · simp [wellnerTrunc, emb, e, h,
            max_eq_left (show u < ω i by simpa [h] using hEω i).le]
      exact ⟨fun ⟨i, hi⟩ ↦ by simpa [e, hi] using hEω i, by rwa [htr],
        fun ⟨i, hi⟩ ↦ by simpa [e, hi] using hEω i⟩
  let cV : ℝ := θ * (N : ℝ)⁻¹ / v
  let gU : ({i : Fin N // i ∈ I} → ℝ) → ℝ :=
    fun _ ↦ Real.exp (θ * ((N : ℝ)⁻¹ * (I.card : ℝ)) / u)
  let gV : ({i : Fin N // i ∈ I} → ℝ) → ℝ :=
    fun x ↦ ∏ i : {i : Fin N // i ∈ I}, Real.exp (cV * (Iic v).indicator (fun _ ↦ (1 : ℝ)) (x i))
  have hfU_eq : ∀ ω ∈ s ∩ E I, fU ω = gU (e ω).1 := fun ω hω ↦ by
    have hcnt : empCount N u ω = (I.card : ℝ) := by
      unfold empCount
      have hsum : ∑ i : Fin N, (Iic u).indicator (fun _ ↦ (1 : ℝ)) (ω i) =
          ∑ i : Fin N, if i ∈ I then (1 : ℝ) else 0 := Finset.sum_congr rfl fun i _ ↦ by
        have hi := hω.2 i (mem_univ i)
        by_cases h : i ∈ I
        · simp only [h, ↓reduceIte, mem_Iic] at hi ⊢; simp [hi]
        · simp only [h, ↓reduceIte, mem_Ioi] at hi ⊢; simp [not_le.mpr hi]
      simp [hsum]
    simp only [fU, gU, hcnt]
  have hfV_eq : ∀ ω ∈ s ∩ E I, fV ω = gV (e ω).1 := fun ω hω ↦ by
    have hcnt : empCount N v ω =
        ∑ i : {i : Fin N // i ∈ I}, (Iic v).indicator (fun _ ↦ (1 : ℝ)) ((e ω).1 i) := by
      change ∑ i : Fin N, (Iic v).indicator (fun _ ↦ (1 : ℝ)) (ω i) =
        ∑ i : {i : Fin N // i ∈ I}, (Iic v).indicator (fun _ ↦ (1 : ℝ)) (ω i.1)
      rw [← Finset.sum_subtype I (fun _ ↦ Iff.rfl)
        (fun i ↦ (Iic v).indicator (fun _ ↦ (1 : ℝ)) (ω i))]
      refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_).symm
      exact indicator_of_notMem
        (not_le.mpr (hvu.trans_lt (by simpa [hiI] using hω.2 i (mem_univ i)))) _
    simp only [fV, gV, hcnt, cV, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [setIntegral_piEquiv_fst I (hs.inter (hE_meas I)) hpre hfU_eq,
    setIntegral_piEquiv_fst I (hs.inter (hE_meas I)) hpre hfV_eq]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hBI_real : πI.real BI = u ^ I.card := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ENNReal.toReal_pow, ← measureReal_def, unifUnit_real_Iic hu0.le hu1]
  have hIntU : ∫ x in BI, gU x ∂πI = u ^ I.card * Real.exp (θ * ((N : ℝ)⁻¹ * I.card) / u) := by
    rw [setIntegral_const, smul_eq_mul, hBI_real]
  have hIntV : ∫ x in BI, gV x ∂πI =
      (∫ x in Iic u, Real.exp (cV * (Iic v).indicator (fun _ ↦ (1 : ℝ)) x) ∂unifUnit) ^ I.card := by
    rw [Measure.restrict_pi_pi (μ := fun _ : {i : Fin N // i ∈ I} ↦ unifUnit) (fun _ ↦ Iic u),
      integral_fintype_prod_eq_pow
        (f := fun x ↦ Real.exp (cV * (Iic v).indicator (fun _ ↦ (1 : ℝ)) x)),
      Fintype.card_coe]
  rw [hIntU, hIntV]
  have hpow := pow_le_pow_left₀ (mul_nonneg hu0.le (Real.exp_pos _).le)
    (mul_exp_le_integral_exp_indicator_unifUnit (c := cV) hu0 hv0.le hvu hu1) I.card
  have hrew : (u * Real.exp (v / u * cV)) ^ I.card =
      u ^ I.card * Real.exp (θ * ((N : ℝ)⁻¹ * (I.card : ℝ)) / u) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    dsimp only [cV]
    rw [show (I.card : ℝ) * (v / u * (θ * (N : ℝ)⁻¹ / v)) =
      (v / v) * (θ * ((N : ℝ)⁻¹ * (I.card : ℝ)) / u) by ring, div_self hv0.ne', one_mul]
  linarith

private lemma prodUnif_finite_grid_maximal_ineq {N : ℕ} (hN : 0 < N) {a lam : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hlam : 1 < lam)
    {K : ℕ} {t : ℕ → ℝ} (ht_anti : Antitone t)
    (ht_ge : ∀ k, a ≤ t k) (ht_le : ∀ k, t k ≤ 1) (ht_K : t K = a) :
    (prodUnif N).real {ω | lam ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ ((N : ℝ)⁻¹ * empCount N (t k) ω) / t k} ≤
      Real.exp (-(N : ℝ) * a * wellnerH lam) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set θ : ℝ := (N : ℝ) * a * Real.log lam
  have hθpos : 0 < θ := mul_pos (mul_pos hNpos ha.1) (Real.log_pos hlam)
  let 𝒢 := wellnerFiltration N ht_anti
  let X : ℕ → (Fin N → ℝ) → ℝ :=
    fun k ω ↦ Real.exp (θ * ((N : ℝ)⁻¹ * empCount N (t k) ω) / t k)
  have hX_meas : ∀ k, Measurable[𝒢 k] (X k) := fun k ↦ by
    let g : (Fin N → ℝ) → ℝ :=
      fun y ↦ Real.exp (θ * ((N : ℝ)⁻¹ * empCount N (t k) y) / t k)
    have hg : Measurable g := Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_const.mul (measurable_empCount N (t k)))).div_const _)
    have hcomp : X k = g ∘ wellnerTrunc N (t k) := funext fun ω ↦ by
      simp only [Function.comp_apply, X, g, empCount]
      congr 4
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ω i ≤ t k
      · simp [wellnerTrunc, hi]
      · simp [wellnerTrunc, hi]
    rw [hcomp]
    exact hg.comp (Measurable.of_comap_le le_rfl)
  have hX_int : ∀ k, Integrable (X k) (prodUnif N) := fun k ↦
    integrable_exp_empCount hθpos.le (ha.1.trans_le (ht_ge k))
  have hsub : Submartingale X 𝒢 (prodUnif N) := by
    refine submartingale_of_setIntegral_le_succ (fun k ↦ (hX_meas k).stronglyMeasurable) hX_int
      fun k s hs ↦ ?_
    rcases hs with ⟨A, hA, rfl⟩
    exact setIntegral_exp_empCount_step hθpos.le (ha.1.trans_le (ht_ge (k + 1)))
      (ht_anti (Nat.le_succ k)) (ht_le k) hA
  set ε : ℝ≥0 := ⟨Real.exp (θ * lam), (Real.exp_pos _).le⟩
  have hmax := MeasureTheory.maximal_ineq hsub (fun _ _ ↦ (Real.exp_pos _).le) (ε := ε) K
  have hset_eq :
      {ω | lam ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ ((N : ℝ)⁻¹ * empCount N (t k) ω) / t k} =
      {ω | (ε : ℝ) ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ X k ω} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    change lam ≤ ((N : ℝ)⁻¹ * empCount N (t k) ω) / t k ↔
      Real.exp (θ * lam) ≤ Real.exp (θ * ((N : ℝ)⁻¹ * empCount N (t k) ω) / t k)
    rw [Real.exp_le_exp,
      show θ * ((N : ℝ)⁻¹ * empCount N (t k) ω) / t k =
        θ * (((N : ℝ)⁻¹ * empCount N (t k) ω) / t k) by ring,
      mul_le_mul_iff_right₀ hθpos]
  rw [hset_eq]
  have hIntK : ∫ ω, X K ω ∂(prodUnif N) ≤ Real.exp ((N : ℝ) * a * (lam - 1)) := by
    have hXK : ∀ ω, X K ω = ∏ i : Fin N,
        Real.exp (Real.log lam * (Iic a).indicator (fun _ ↦ (1 : ℝ)) (ω i)) := fun ω ↦ by
      simp only [X, ht_K, ← Real.exp_sum, empCount]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [θ]; field_simp [hNpos.ne', ha.1.ne']
    simp_rw [hXK]
    rw [prodUnif, integral_fintype_prod_eq_pow
      (f := fun x ↦ Real.exp (Real.log lam * (Iic a).indicator (fun _ ↦ (1 : ℝ)) x)),
      Fintype.card_fin]
    have h1d : ∫ x, Real.exp (Real.log lam * (Iic a).indicator (fun _ ↦ (1 : ℝ)) x) ∂unifUnit =
        1 + a * (lam - 1) := by
      have hae : (Iic (1 : ℝ)) =ᵐ[unifUnit] Set.univ := by
        rw [ae_eq_univ, compl_Iic, unifUnit, Measure.restrict_apply measurableSet_Ioi,
          show Ioi (1 : ℝ) ∩ Icc 0 1 = ∅ from eq_empty_of_forall_notMem fun _ ⟨h1, _, h2⟩ ↦
            by linarith [mem_Ioi.mp h1], measure_empty]
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        integral_exp_indicator_unifUnit_Iic ha.1.le ha.2 le_rfl,
        Real.exp_log (zero_lt_one.trans hlam)]
      ring
    rw [h1d]
    calc (1 + a * (lam - 1)) ^ N
        ≤ (Real.exp (a * (lam - 1))) ^ N :=
          pow_le_pow_left₀ (by nlinarith [ha.1]) (by linarith [Real.add_one_le_exp (a * (lam - 1))])
            N
      _ = Real.exp ((N : ℝ) * a * (lam - 1)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hmax' := hmax.trans (ENNReal.ofReal_le_ofReal
    ((setIntegral_le_integral (hX_int K) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans hIntK))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmax'
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  calc (prodUnif N).real {ω | (ε : ℝ) ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ X k ω}
      ≤ Real.exp ((N : ℝ) * a * (lam - 1)) / Real.exp (θ * lam) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr hreal
    _ = Real.exp (-(N : ℝ) * a * wellnerH lam) := by
      rw [← Real.exp_sub]; congr 1; simp only [θ, wellnerH_def]; ring

private lemma empCount_exists_Icc_eq_iUnion_rat {N : ℕ} {a lam : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hlam : 0 < lam) :
    {ω : Fin N → ℝ | ∃ t ∈ Icc a 1, lam * t < (N : ℝ)⁻¹ * empCount N t ω} =
      ⋃ q : {q : ℚ // (q : ℝ) ∈ Icc a 1},
        {ω : Fin N → ℝ | lam * (q.1 : ℝ) < (N : ℝ)⁻¹ * empCount N (q.1 : ℝ) ω} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
  refine ⟨fun ⟨t, ⟨hat, ht1⟩, hlt⟩ ↦ ?_, fun ⟨q, hq, hlt⟩ ↦ ⟨(q : ℝ), hq, hlt⟩⟩
  rcases ht1.eq_or_lt with rfl | htlt
  · exact ⟨1, ⟨by simpa using ha.2, by simp⟩, by simpa using hlt⟩
  · obtain ⟨q, htq, hqlt⟩ := exists_rat_btwn (lt_min htlt ((lt_div_iff₀' hlam).mpr hlt))
    refine ⟨q, ⟨hat.trans htq.le, (hqlt.trans_le (min_le_left _ _)).le⟩, ?_⟩
    exact ((lt_div_iff₀' hlam).mp (hqlt.trans_le (min_le_right _ _))).trans_le
      (mul_le_mul_of_nonneg_left (empCount_mono htq.le ω) (inv_nonneg.mpr (Nat.cast_nonneg N)))

private lemma measurableSet_exists_Icc_empCount {N : ℕ} {a lam : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hlam : 0 < lam) :
    MeasurableSet {ω : Fin N → ℝ | ∃ t ∈ Icc a 1, lam * t < (N : ℝ)⁻¹ * empCount N t ω} := by
  rw [empCount_exists_Icc_eq_iUnion_rat ha hlam]
  exact MeasurableSet.iUnion fun q ↦
    measurableSet_lt measurable_const (measurable_const.mul (measurable_empCount N (q.1 : ℝ)))

private lemma prodUnif_wellner_maximal_ineq {N : ℕ} (hN : 0 < N) {a lam : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hlam : 1 ≤ lam) :
    (prodUnif N).real {ω | ∃ t ∈ Icc a 1, lam * t < (N : ℝ)⁻¹ * empCount N t ω} ≤
      Real.exp (-(N : ℝ) * a * wellnerH lam) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  rcases hlam.eq_or_lt with rfl | hlam_gt
  · simp only [wellnerH_one, mul_zero, Real.exp_zero]; exact measureReal_le_one
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  classical
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Icc a 1} := ⟨⟨1, by simpa using ha.2, by simp⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {q : ℚ // (q : ℝ) ∈ Icc a 1}
  let S : ℕ → Finset ℝ := fun n ↦
    insert a ((Finset.range (n + 1)).image fun m ↦ ((e m).1 : ℝ))
  let A : ℕ → Set (Fin N → ℝ) := fun n ↦ {ω | ∃ x ∈ S n, lam * x < (N : ℝ)⁻¹ * empCount N x ω}
  have hA_mono : Monotone A := fun m n hmn ω ⟨x, hx, hlt⟩ ↦ by
    refine ⟨x, ?_, hlt⟩
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx ⊢
    exact hx.imp_right fun ⟨j, hj, h⟩ ↦ ⟨j, lt_of_lt_of_le hj (Nat.add_le_add_right hmn 1), h⟩
  have hA_union : ⋃ n : ℕ, A n =
      {ω | ∃ t ∈ Icc a 1, lam * t < (N : ℝ)⁻¹ * empCount N t ω} := by
    rw [empCount_exists_Icc_eq_iUnion_rat ha hlam_pos]
    ext ω; simp only [mem_iUnion, A, mem_ofPred_eq]
    constructor
    · rintro ⟨n, x, hx, hlt⟩
      have hxIcc : x ∈ Icc a 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
        rcases hx with rfl | ⟨j, _, rfl⟩
        · exact ⟨le_rfl, ha.2⟩
        · exact (e j).2
      have hmem : ω ∈ {ω | ∃ t ∈ Icc a 1, lam * t < (N : ℝ)⁻¹ * empCount N t ω} := ⟨x, hxIcc, hlt⟩
      rw [empCount_exists_Icc_eq_iUnion_rat ha hlam_pos] at hmem
      exact mem_iUnion.mp hmem
    · rintro ⟨q, hlt⟩
      obtain ⟨m, rfl⟩ := he q
      exact ⟨m, ((e m).1 : ℝ), Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), rfl⟩), hlt⟩
  have hA_bound : ∀ n, (prodUnif N).real (A n) ≤ Real.exp (-(N : ℝ) * a * wellnerH lam) := by
    intro n
    set L : List ℝ := (S n).sort (· ≥ ·)
    have ha_mem : a ∈ L := (Finset.mem_sort (· ≥ ·)).mpr (Finset.mem_insert_self a _)
    have hL_len : 0 < L.length := List.length_pos_of_mem ha_mem
    have hL_mem : ∀ x ∈ L, x ∈ Icc a 1 := fun x hx ↦ by
      rw [Finset.mem_sort] at hx
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with rfl | ⟨j, _, rfl⟩
      · exact ⟨le_rfl, ha.2⟩
      · exact (e j).2
    have hL_pair : L.Pairwise (· ≥ ·) := Finset.pairwise_sort (S n) (· ≥ ·)
    set K : ℕ := L.length - 1
    let t : ℕ → ℝ := fun k ↦ if h : k < L.length then L[k] else a
    have ht_anti : Antitone t := fun i j hij ↦ by
      dsimp only [t]
      split_ifs with hj hi hi
      · rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hL_pair i j hi hj hlt
      · exact absurd (hij.trans_lt hj) hi
      · exact (hL_mem L[i] (List.getElem_mem hi)).1
      · exact le_rfl
    have ht_ge : ∀ k, a ≤ t k := fun k ↦ by
      dsimp only [t]; split_ifs with hk
      · exact (hL_mem L[k] (List.getElem_mem hk)).1
      · exact le_rfl
    have ht_le : ∀ k, t k ≤ 1 := fun k ↦ by
      dsimp only [t]; split_ifs with hk
      · exact (hL_mem L[k] (List.getElem_mem hk)).2
      · exact ha.2
    have ht_K : t K = a := by
      have hKlt : K < L.length := by omega
      obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha_mem
      have hle : L[K] ≤ a := by
        rcases (show j ≤ K by omega).eq_or_lt with rfl | hjlt
        · exact hja.le
        · rw [← hja]; exact List.pairwise_iff_getElem.mp hL_pair j K hj hKlt hjlt
      simp only [t, hKlt, ↓reduceDIte]
      exact le_antisymm hle (hL_mem L[K] (List.getElem_mem hKlt)).1
    have hsub : A n ⊆ {ω | lam ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ ((N : ℝ)⁻¹ * empCount N (t k) ω) / t k} := by
      intro ω ⟨x, hxS, hlt⟩
      have hxL : x ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hxS
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxL
      subst hkx
      simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range]
      refine ⟨k, by omega, ?_⟩
      simp only [t, hk, ↓reduceDIte]
      exact (le_div_iff₀ (ha.1.trans_le (hL_mem L[k] (List.getElem_mem hk)).1)).mpr hlt.le
    exact (measureReal_mono hsub).trans
      (prodUnif_finite_grid_maximal_ineq hN ha hlam_gt ht_anti ht_ge ht_le ht_K)
  have htendReal : Tendsto (fun n ↦ (prodUnif N).real (A n)) atTop
      (𝓝 ((prodUnif N).real (⋃ n, A n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hA_mono)
  rw [← hA_union]
  exact le_of_tendsto htendReal (Eventually.of_forall hA_bound)

private lemma le_quantile_of_superUniform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsuper : ∀ t ∈ Ioc (0 : ℝ) 1, ν.real (Iic t) ≤ t) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ≤ ν.quantile u := by
  by_contra hlt
  push Not at hlt
  let x := (max 0 (ν.quantile u) + u) / 2
  have hx0 : 0 < x := by
    have : 0 ≤ max 0 (ν.quantile u) := le_max_left _ _
    dsimp only [x]; linarith [hu.1]
  have hxu : x < u := by
    have : max 0 (ν.quantile u) < u := max_lt hu.1 hlt
    dsimp only [x]; linarith
  have hqx : ν.quantile u ≤ x := by
    have : ν.quantile u ≤ max 0 (ν.quantile u) := le_max_right _ _
    dsimp only [x]; linarith [hu.1, hlt]
  have hcdf : u ≤ ν.real (Iic x) := by
    rw [← cdf_eq_real]
    exact (ν.quantile_le_iff hu.1 hu.2).mp hqx
  linarith [hsuper x ⟨hx0, hxu.le.trans hu.2.le⟩]

private lemma prodUnif_ae_mem_Ioo (N : ℕ) :
    ∀ᵐ u : Fin N → ℝ ∂(prodUnif N), ∀ i : Fin N, u i ∈ Ioo (0 : ℝ) 1 := by
  have := isProbabilityMeasure_unifUnit
  refine ae_all_iff.mpr fun i ↦ ?_
  have hnull : unifUnit (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unifUnit, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
      Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  exact ae_iff.mpr (Measure.pi_eval_preimage_null (fun _ : Fin N ↦ unifUnit) hnull)

/-- **Wellner's (1978) maximal inequality for super-uniform random variables.**
For mutually independent measurable random variables $U_1, \dots, U_N$ satisfying
$\mu\{U_i \le t\} \le t$ for all $t \in (0, 1]$, any $a \in (0, 1]$, and any $\lambda \ge 1$,
\[
  \mu\Bigl\{\omega : \exists t \in [a, 1],\;
    \lambda t < \frac{1}{N} \sum_{i=1}^N \mathbf{1}_{U_i(\omega) \le t}\Bigr\}
  \le \exp\bigl(-N a\, h(\lambda)\bigr).
\] -/
theorem wellner_maximal_ineq_superUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_super : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, μ.real {ω | U i ω ≤ t} ≤ t)
    {a lam : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hlam : 1 ≤ lam) :
    μ.real {ω | ∃ t ∈ Icc a 1,
      lam * t < (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} ≤
      Real.exp (-(N : ℝ) * a * wellnerH lam) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  let ν : Fin N → Measure ℝ := fun i ↦ μ.map (U i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hU_meas i).aemeasurable).mpr inferInstance
  let Q : (Fin N → ℝ) → (Fin N → ℝ) := fun u i ↦ (ν i).quantile (u i)
  have hmpQ : MeasurePreserving Q (prodUnif N) (Measure.pi ν) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin N ↦ unifUnit) ν fun i ↦ by
      have := hν_prob i
      rw [show unifUnit = volume.restrict (Ioo (0 : ℝ) 1) from
        (MeasureTheory.restrict_Ioo_eq_restrict_Icc (μ := volume)).symm]
      exact Measure.measurePreserving_quantile (ν i)
  have hmapU : μ.map (fun ω i ↦ U i ω) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hU_meas i).aemeasurable)).mp hU_indep
  set B : Set (Fin N → ℝ) := {x | ∃ t ∈ Icc a 1, lam * t < (N : ℝ)⁻¹ * empCount N t x}
  have hB_meas : MeasurableSet B := measurableSet_exists_Icc_empCount ha (zero_lt_one.trans_le hlam)
  have hU_meas_pi : Measurable (fun ω i ↦ U i ω) := measurable_pi_iff.mpr hU_meas
  change μ.real ((fun ω i ↦ U i ω) ⁻¹' B) ≤ _
  rw [← map_measureReal_apply hU_meas_pi hB_meas, hmapU, ← hmpQ.map_eq,
    map_measureReal_apply hmpQ.measurable hB_meas]
  have hae_sub : ∀ᵐ u ∂(prodUnif N), u ∈ Q ⁻¹' B → u ∈ B := by
    filter_upwards [prodUnif_ae_mem_Ioo N] with u hu ⟨t, ht, hlt⟩
    refine ⟨t, ht, hlt.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N)))⟩
    have := hν_prob i
    have hsuper_i : ∀ s ∈ Ioc (0 : ℝ) 1, (ν i).real (Iic s) ≤ s := fun s hs ↦ by
      rw [map_measureReal_apply (hU_meas i) measurableSet_Iic]
      exact hU_super i s hs
    have hle : u i ≤ Q u i := le_quantile_of_superUniform hsuper_i (hu i)
    by_cases hq : Q u i ≤ t
    · simp [hq, hle.trans hq]
    · by_cases hu_le : u i ≤ t <;> simp [hq, hu_le]
  have hmono : (prodUnif N).real (Q ⁻¹' B) ≤ (prodUnif N).real B :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  exact hmono.trans (prodUnif_wellner_maximal_ineq hN ha hlam)

/-- **Wellner's (1978) maximal inequality for independent uniform random variables on $[0, 1]$.** -/
theorem wellner_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_law : ∀ i, μ.map (U i) = volume.restrict (Icc (0 : ℝ) 1))
    {a lam : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hlam : 1 ≤ lam) :
    μ.real {ω | ∃ t ∈ Icc a 1,
      lam * t < (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} ≤
      Real.exp (-(N : ℝ) * a * wellnerH lam) := by
  refine wellner_maximal_ineq_superUniform hN hU_meas hU_indep (fun i t ht ↦ ?_) ha hlam
  change μ.real (U i ⁻¹' Iic t) ≤ t
  rw [← map_measureReal_apply (hU_meas i) measurableSet_Iic, hU_law i]
  exact (unifUnit_real_Iic ht.1.le ht.2).le

/-- Non-strict form of Wellner's (1978) maximal inequality on $[a, 1]$ for $\lambda \ge 1$. -/
theorem wellner_maximal_ineq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_law : ∀ i, μ.map (U i) = volume.restrict (Icc (0 : ℝ) 1))
    {a lam : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hlam : 1 ≤ lam) :
    μ.real {ω | ∃ t ∈ Icc a 1,
      lam * t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} ≤
      Real.exp (-(N : ℝ) * a * wellnerH lam) := by
  rcases hlam.eq_or_lt with rfl | hlam_gt
  · simp only [wellnerH_one, mul_zero, Real.exp_zero]; exact measureReal_le_one
  have hcont : ContinuousAt (fun r : ℝ ↦ Real.exp (-(N : ℝ) * a * wellnerH r)) lam :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul
        (continuousOn_wellnerH.continuousAt (Ioi_mem_nhds (zero_lt_one.trans hlam_gt))))
  have hseq : Tendsto (fun n : ℕ ↦ lam - (lam - 1) / ((n : ℝ) + 2)) atTop (𝓝 lam) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  refine ge_of_tendsto (hcont.tendsto.comp hseq) (Eventually.of_forall fun n ↦ ?_)
  set r := lam - (lam - 1) / ((n : ℝ) + 2)
  have hr_ge : 1 ≤ r := by
    have : (lam - 1) / ((n : ℝ) + 2) ≤ lam - 1 :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr_lt : r < lam := by
    have : 0 < (lam - 1) / ((n : ℝ) + 2) :=
      div_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hsub :
      {ω | ∃ t ∈ Icc a 1,
        lam * t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} ⊆
      {ω | ∃ t ∈ Icc a 1,
        r * t < (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} :=
    fun _ ⟨t, ht, hle⟩ ↦ ⟨t, ht, (mul_lt_mul_of_pos_right hr_lt (ha.1.trans_le ht.1)).trans_le hle⟩
  exact (measureReal_mono hsub).trans (wellner_maximal_ineq hN hU_meas hU_indep hU_law ha hr_ge)

/-! ### Section 3: Uniform Wellner inequality (dyadic peeling) -/

private lemma hasSum_inv_succ_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa [Finset.sum_range_one] using
    (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two

/-- **Uniform Wellner inequality for super-uniform random variables**
(Meah--Blanchard--Roquain 2024). -/
theorem uniform_wellner_ineq_superUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_super : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, μ.real {ω | U i ω ≤ t} ≤ t)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    1 - δ ≤ μ.real {ω | ∀ t ∈ Ioc (0 : ℝ) 1,
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω) ≤
        t * wellnerHInv
          ((2 * Real.log (Real.pi ^ 2 / 6 / δ) + 4 * Real.log (1 + Real.logb 2 (1 / t))) /
            ((N : ℝ) * t))} := by
  set κ : ℝ := Real.pi ^ 2 / 6
  have hκ_gt : 1 < κ := by have := Real.pi_gt_three; dsimp only [κ]; nlinarith
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_κδ_pos : 0 < Real.log (κ / δ) :=
    Real.log_pos ((one_lt_div hδ.1).mpr (hδ.2.trans_lt hκ_gt))
  let a : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (k + 1))⁻¹
  let δk : ℕ → ℝ := fun k ↦ δ / (κ * ((k + 1 : ℕ) : ℝ) ^ 2)
  let yk : ℕ → ℝ := fun k ↦
    (Real.log (κ / δ) + 2 * Real.log ((k + 1 : ℕ) : ℝ)) / ((N : ℝ) * a k)
  let lamk : ℕ → ℝ := fun k ↦ wellnerHInv (yk k)
  let B : ℕ → Set Ω := fun k ↦
    {ω | ∃ t ∈ Icc (a k) 1,
      lamk k * t < (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)}
  have ha_mem : ∀ k, a k ∈ Ioc (0 : ℝ) 1 := fun k ↦
    ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))⟩
  have hyk_nonneg : ∀ k, 0 ≤ yk k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact div_nonneg (by linarith [Real.log_nonneg hk1]) (mul_pos hNpos (ha_mem k).1).le
  have hlamk_ge : ∀ k, 1 ≤ lamk k := fun k ↦ one_le_wellnerHInv (hyk_nonneg k)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    (measurableSet_exists_Icc_empCount (ha_mem k) (zero_lt_one.trans_le (hlamk_ge k))).preimage
      (measurable_pi_iff.mpr hU_meas)
  have hB_bound : ∀ k, μ (B k) ≤ ENNReal.ofReal (δk k) := fun k ↦ by
    have hreal := wellner_maximal_ineq_superUniform hN hU_meas hU_indep hU_super
      (ha_mem k) (hlamk_ge k)
    have hexp : Real.exp (-(N : ℝ) * a k * wellnerH (lamk k)) = δk k := by
      rw [wellnerH_wellnerHInv (hyk_nonneg k)]
      have harg : -(N : ℝ) * a k * yk k =
          -(Real.log (κ / δ) + 2 * Real.log ((k + 1 : ℕ) : ℝ)) := by
        simp only [yk]; field_simp [hNpos.ne', (ha_mem k).1.ne']
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hδk_pos : 0 < δk k := div_pos hδ.1 (mul_pos hκ_pos (sq_pos_of_pos hkpos))
      have hlog : Real.log (δk k) = -(Real.log (κ / δ) + 2 * Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hrew : δk k = ((κ / δ) * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          simp only [δk]; field_simp [hδ.1.ne', hκ_pos.ne', hkpos.ne']
        rw [hrew, Real.log_inv, Real.log_mul (div_pos hκ_pos hδ.1).ne' (pow_ne_zero 2 hkpos.ne'),
          Real.log_pow]
        push_cast; ring
      rw [harg, ← hlog, Real.exp_log hδk_pos]
    rw [hexp] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B k))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum_δk : HasSum δk δ := by
    have h1 := hasSum_inv_succ_sq.mul_left (δ / κ)
    rw [div_mul_cancel₀ δ hκ_pos.ne'] at h1
    exact h1.congr_fun fun k ↦ by simp only [δk]; ring
  have hUnion_le : μ.real (⋃ k : ℕ, B k) ≤ δ := by
    have h1 : μ (⋃ k : ℕ, B k) ≤ ENNReal.ofReal δ :=
      calc μ (⋃ k : ℕ, B k)
          ≤ ∑' k : ℕ, μ (B k) := measure_iUnion_le B
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (δk k) := tsum_le_tsum hB_bound
        _ = ENNReal.ofReal (∑' k : ℕ, δk k) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ div_nonneg hδ.1.le (mul_nonneg hκ_pos.le (sq_nonneg _)))
            hsum_δk.summable).symm
        _ = ENNReal.ofReal δ := by rw [hsum_δk.tsum_eq]
    simpa [← measureReal_def, ENNReal.toReal_ofReal hδ.1.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have hcompl_sub :
      (⋃ k : ℕ, B k)ᶜ ⊆
        {ω | ∀ t ∈ Ioc (0 : ℝ) 1,
          (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω) ≤
            t * wellnerHInv
              ((2 * Real.log (κ / δ) + 4 * Real.log (1 + Real.logb 2 (1 / t))) /
                ((N : ℝ) * t))} := by
    intro ω hω t ht
    have hlogb_nn : 0 ≤ Real.logb 2 (1 / t) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ((one_le_div ht.1).mpr ht.2)
    set k : ℕ := Nat.floor (Real.logb 2 (1 / t))
    have hk_le : (k : ℝ) ≤ Real.logb 2 (1 / t) := Nat.floor_le hlogb_nn
    have hk_lt : Real.logb 2 (1 / t) < ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hpow_le : (2 : ℝ) ^ k ≤ 1 / t := by
      have h := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr ht.1)).mp
        hk_le
      rwa [Real.rpow_natCast] at h
    have hpow_gt : 1 / t < (2 : ℝ) ^ (k + 1) := by
      have h := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr ht.1)).mp
        hk_lt
      rwa [Real.rpow_natCast] at h
    have ha_le_t : a k ≤ t := by
      simpa [a] using (inv_strictAnti₀ (one_div_pos.mpr ht.1) hpow_gt).le
    have ht_le_2a : t ≤ 2 * a k := by
      have h1 : t ≤ ((2 : ℝ) ^ k)⁻¹ := by
        simpa using inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hpow_le
      have h2 : ((2 : ℝ) ^ k)⁻¹ = 2 * a k := by simp only [a, pow_succ]; field_simp
      linarith
    have hle_lam :
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω) ≤ lamk k * t := by
      by_contra hgt; push Not at hgt
      exact hω (mem_iUnion.mpr ⟨k, t, ⟨ha_le_t, ht.2⟩, hgt⟩)
    have hyk_le :
        yk k ≤ (2 * Real.log (κ / δ) + 4 * Real.log (1 + Real.logb 2 (1 / t))) / ((N : ℝ) * t) := by
      have hnum_le : Real.log (κ / δ) + 2 * Real.log ((k + 1 : ℕ) : ℝ) ≤
          Real.log (κ / δ) + 2 * Real.log (1 + Real.logb 2 (1 / t)) := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 (1 / t) := by push_cast; linarith
        linarith [Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk1_le]
      have hnum_nn : 0 ≤ Real.log (κ / δ) + 2 * Real.log (1 + Real.logb 2 (1 / t)) := by
        linarith [Real.log_nonneg (show 1 ≤ 1 + Real.logb 2 (1 / t) by linarith)]
      calc yk k
          ≤ (Real.log (κ / δ) + 2 * Real.log (1 + Real.logb 2 (1 / t))) / ((N : ℝ) * a k) :=
            div_le_div_of_nonneg_right hnum_le (mul_pos hNpos (ha_mem k).1).le
        _ ≤ (Real.log (κ / δ) + 2 * Real.log (1 + Real.logb 2 (1 / t))) / ((N : ℝ) * (t / 2)) :=
            div_le_div_of_nonneg_left hnum_nn (mul_pos hNpos (half_pos ht.1)) (by nlinarith)
        _ = (2 * Real.log (κ / δ) + 4 * Real.log (1 + Real.logb 2 (1 / t))) / ((N : ℝ) * t) := by
            field_simp [hNpos.ne', ht.1.ne']; ring
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)
        ≤ t * wellnerHInv (yk k) := by linarith [mul_comm (lamk k) t]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (monotoneOn_wellnerHInv (hyk_nonneg k) ((hyk_nonneg k).trans hyk_le) hyk_le) ht.1.le
  calc 1 - δ
      ≤ 1 - μ.real (⋃ k : ℕ, B k) := by linarith
    _ = μ.real (⋃ k : ℕ, B k)ᶜ := (probReal_compl_eq_one_sub (MeasurableSet.iUnion hB_meas)).symm
    _ ≤ _ := measureReal_mono hcompl_sub

/-- **Uniform Wellner inequality for independent uniform random variables on $[0, 1]$**
(Meah--Blanchard--Roquain 2024). -/
theorem uniform_wellner_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_law : ∀ i, μ.map (U i) = volume.restrict (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    1 - δ ≤ μ.real {ω | ∀ t ∈ Ioc (0 : ℝ) 1,
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω) ≤
        t * wellnerHInv
          ((2 * Real.log (Real.pi ^ 2 / 6 / δ) + 4 * Real.log (1 + Real.logb 2 (1 / t))) /
            ((N : ℝ) * t))} := by
  refine uniform_wellner_ineq_superUniform hN hU_meas hU_indep (fun i t ht ↦ ?_) hδ
  change μ.real (U i ⁻¹' Iic t) ≤ t
  rw [← map_measureReal_apply (hU_meas i) measurableSet_Iic, hU_law i]
  exact (unifUnit_real_Iic ht.1.le ht.2).le

/-! ### Section 4: van Zuijlen's (1978) heterogeneous linear-bound inequality -/

private lemma exists_monotone_cofinal {T : Set ℝ} (hT : T.Nonempty) :
    ∃ s : ℕ → ℝ, Monotone s ∧ (∀ n, s n ∈ T) ∧ (∀ t ∈ T, ∃ n, t ≤ s n) := by
  have hrun : ∀ x : ℕ → ℝ, (∀ n, x n ∈ T) →
      Monotone (fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one x) ∧
      (∀ n, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one x ∈ T) := fun x hxT ↦
    ⟨fun _ _ hmn ↦ Finset.sup'_mono x (Finset.range_mono (Nat.add_le_add_right hmn 1)) _, fun n ↦ by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one x
      exact hj ▸ hxT j⟩
  by_cases hbdd : BddAbove T
  · by_cases hM : sSup T ∈ T
    · exact ⟨fun _ ↦ sSup T, monotone_const, fun _ ↦ hM, fun t ht ↦ ⟨0, le_csSup hbdd ht⟩⟩
    · have hex : ∀ n : ℕ, ∃ x ∈ T, sSup T - 1 / ((n : ℝ) + 1) < x := fun n ↦
        exists_lt_of_lt_csSup hT (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose x hxT hxgt using hex
      refine ⟨_, (hrun x hxT).1, (hrun x hxT).2, fun t ht ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr
        (lt_of_le_of_ne (le_csSup hbdd ht) fun h ↦ hM (h ▸ ht)))
      exact ⟨n, by linarith [hxgt n,
        Finset.le_sup' x (Finset.mem_range.mpr (Nat.lt_succ_self n))]⟩
  · choose x hxT hxgt using fun n : ℕ ↦ by
      rw [bddAbove_def] at hbdd; push Not at hbdd; exact hbdd (n : ℝ)
    refine ⟨_, (hrun x hxT).1, (hrun x hxT).2, fun t _ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, by linarith [hxgt n,
      Finset.le_sup' x (Finset.mem_range.mpr (Nat.lt_succ_self n))]⟩

private lemma chernoff_sum_indicator_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {lam : ℝ} (hlam : 1 < lam) {k : ℕ} {t : ℝ}
    (ht : ∑ i : Fin N, cdf (μ.map (X i)) t ≤ (k : ℝ) / lam) :
    μ.real {ω | (k : ℝ) ≤ ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)} ≤
      (lam⁻¹ * Real.exp (1 - lam⁻¹)) ^ k := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  set θ : ℝ := Real.log lam
  have hθ_pos : 0 < θ := Real.log_pos hlam
  let f : Fin N → ℝ → ℝ := fun _ x ↦ Real.exp (θ * (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
  have hf_meas : ∀ i, Measurable (f i) := fun _ ↦
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.indicator measurableSet_Iic))
  have hf_int : Integrable (fun ω ↦ ∏ i : Fin N, f i (X i ω)) μ := by
    have hprod_meas : Measurable (fun ω ↦ ∏ i : Fin N, f i (X i ω)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf_meas i).comp (hX_meas i)
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable
      (lam ^ N) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
    calc ∏ i : Fin N, f i (X i ω)
        ≤ ∏ _i : Fin N, lam := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ by
          dsimp only [f]
          by_cases h : X i ω ≤ t
          · simp [h, θ, Real.exp_log hlam_pos]
          · simp [h, hlam.le]
      _ = lam ^ N := by simp
  have hmarkov :
      lam ^ k * μ.real {ω | (k : ℝ) ≤ ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)} ≤
        ∫ ω, ∏ i : Fin N, f i (X i ω) ∂μ := by
    have hpow : lam ^ k = Real.exp (θ * (k : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hlam_pos]
    rw [hpow]
    have hsub :
        {ω | (k : ℝ) ≤ ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)} ⊆
          {ω | Real.exp (θ * (k : ℝ)) ≤ ∏ i : Fin N, f i (X i ω)} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, f, ← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ_pos.le)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hf_int _)
  have hprod : ∫ ω, ∏ i : Fin N, f i (X i ω) ∂μ = ∏ i : Fin N, ∫ ω, f i (X i ω) ∂μ :=
    hX_indep.integral_fun_prod_comp (fun i ↦ (hX_meas i).aemeasurable)
      (fun i ↦ (hf_meas i).aestronglyMeasurable)
  have hfactor : ∀ i : Fin N, ∫ ω, f i (X i ω) ∂μ = 1 + (lam - 1) * cdf (μ.map (X i)) t := by
    intro i
    have hrew : (fun ω ↦ f i (X i ω)) =
        fun ω ↦ 1 + (lam - 1) * (X i ⁻¹' Iic t).indicator (1 : Ω → ℝ) ω := funext fun ω ↦ by
      dsimp only [f]
      by_cases h : X i ω ≤ t
      · simp [h, θ, Real.exp_log hlam_pos]
      · simp [h]
    have hset : MeasurableSet (X i ⁻¹' Iic t) := measurableSet_Iic.preimage (hX_meas i)
    have hint_ind : Integrable (fun ω ↦ (lam - 1) * (X i ⁻¹' Iic t).indicator (1 : Ω → ℝ) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hset).const_mul (lam - 1)
    rw [hrew, integral_add (integrable_const 1) hint_ind,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_indicator_one hset, Measure.cdf_map μ (X i) (hX_meas i).aemeasurable]
  have hmgf : ∏ i : Fin N, ∫ ω, f i (X i ω) ∂μ ≤ (Real.exp (1 - lam⁻¹)) ^ k :=
    calc ∏ i : Fin N, ∫ ω, f i (X i ω) ∂μ
        = ∏ i : Fin N, (1 + (lam - 1) * cdf (μ.map (X i)) t) :=
          Finset.prod_congr rfl fun i _ ↦ hfactor i
      _ ≤ ∏ i : Fin N, Real.exp ((lam - 1) * cdf (μ.map (X i)) t) :=
          Finset.prod_le_prod₀
            (fun i _ ↦ by
              linarith [mul_nonneg (sub_nonneg.mpr hlam.le) (cdf_nonneg (μ.map (X i)) t)])
            (fun i _ ↦ by linarith [Real.add_one_le_exp ((lam - 1) * cdf (μ.map (X i)) t)])
      _ = Real.exp ((lam - 1) * ∑ i : Fin N, cdf (μ.map (X i)) t) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp ((lam - 1) * ((k : ℝ) / lam)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith))
      _ = (Real.exp (1 - lam⁻¹)) ^ k := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hlam_pos.ne']
  calc μ.real {ω | (k : ℝ) ≤ ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)}
      ≤ (Real.exp (1 - lam⁻¹)) ^ k / lam ^ k :=
        (le_div_iff₀' (pow_pos hlam_pos k)).mpr (hmarkov.trans (hprod.le.trans hmgf))
    _ = (lam⁻¹ * Real.exp (1 - lam⁻¹)) ^ k := by rw [div_eq_inv_mul, ← inv_pow, ← mul_pow]

private lemma inv_mul_exp_one_sub_inv_lt_one {lam : ℝ} (hlam : 1 < lam) :
    lam⁻¹ * Real.exp (1 - lam⁻¹) < 1 := by
  have hu_pos : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have h1 : lam⁻¹ < Real.exp (-(1 - lam⁻¹)) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')]
  have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (1 - lam⁻¹))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2

private lemma van_zuijlen_measurable_cover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ U : Set Ω, MeasurableSet U ∧
      {ω | ∃ t : ℝ, lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, cdf (μ.map (X i)) t) <
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)} ⊆ U ∧
      μ.real U ≤ (lam⁻¹ * Real.exp (1 - lam⁻¹)) / (1 - lam⁻¹ * Real.exp (1 - lam⁻¹)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  let Fbar : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, cdf (μ.map (X i)) t
  let S : ℝ → Ω → ℝ := fun t ω ↦ ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)
  let E : ℕ → Set Ω := fun k ↦
    {ω | ∃ t : ℝ, Fbar t < (k : ℝ) / (lam * (N : ℝ)) ∧ (k : ℝ) ≤ S t ω}
  set r : ℝ := lam⁻¹ * Real.exp (1 - lam⁻¹)
  have hr_pos : 0 < r := mul_pos (inv_pos.mpr hlam_pos) (Real.exp_pos _)
  have hr_lt : r < 1 := inv_mul_exp_one_sub_inv_lt_one hlam
  have hEk_props : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (E k) ∧ μ.real (E k) ≤ r ^ k := by
    intro k _
    let Tk : Set ℝ := {t : ℝ | Fbar t < (k : ℝ) / (lam * (N : ℝ))}
    rcases Tk.eq_empty_or_nonempty with hEmpty | hNonempty
    · have hEempty : E k = ∅ := eq_empty_of_forall_notMem fun _ ⟨t, ht, _⟩ ↦ by
        have : t ∈ Tk := ht; rw [hEmpty] at this; exact this
      rw [hEempty]
      exact ⟨MeasurableSet.empty, by simp [pow_nonneg hr_pos.le]⟩
    · obtain ⟨s, hs_mono, hs_mem, hs_cof⟩ := exists_monotone_cofinal hNonempty
      have hS_mono : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → ∀ ω, S t₁ ω ≤ S t₂ ω := fun ht ω ↦
        empCount_mono ht (fun i ↦ X i ω)
      have hE_eq : E k = ⋃ n : ℕ, {ω | (k : ℝ) ≤ S (s n) ω} := by
        ext ω; simp only [E, mem_ofPred_eq, mem_iUnion]
        exact ⟨fun ⟨t, ht, hle⟩ ↦ let ⟨n, hn⟩ := hs_cof t ht; ⟨n, hle.trans (hS_mono hn ω)⟩,
          fun ⟨n, hle⟩ ↦ ⟨s n, hs_mem n, hle⟩⟩
      have hS_meas : ∀ t : ℝ, Measurable (S t) := fun t ↦
        Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.indicator measurableSet_Iic).comp (hX_meas i)
      refine ⟨hE_eq ▸ MeasurableSet.iUnion fun n ↦
          measurableSet_le measurable_const (hS_meas (s n)), ?_⟩
      have hseq_mono : Monotone fun n : ℕ ↦ {ω | (k : ℝ) ≤ S (s n) ω} :=
        fun _ _ hmn ω hω ↦ hω.trans (hS_mono (hs_mono hmn) ω)
      have htend : Tendsto (fun n : ℕ ↦ μ.real {ω | (k : ℝ) ≤ S (s n) ω}) atTop
          (𝓝 (μ.real (⋃ n : ℕ, {ω | (k : ℝ) ≤ S (s n) ω}))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
          (tendsto_measure_iUnion_atTop hseq_mono)
      rw [hE_eq]
      refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      have hsum_le : ∑ i : Fin N, cdf (μ.map (X i)) (s n) ≤ (k : ℝ) / lam := by
        have h1 := mul_lt_mul_of_pos_left (show Fbar (s n) < (k : ℝ) / (lam * (N : ℝ)) from
          hs_mem n) hNpos
        have hL : (N : ℝ) * Fbar (s n) = ∑ i : Fin N, cdf (μ.map (X i)) (s n) := by
          simp only [Fbar, mul_inv_cancel_left₀ hNpos.ne']
        have hR : (N : ℝ) * ((k : ℝ) / (lam * (N : ℝ))) = (k : ℝ) / lam := by
          field_simp [hNpos.ne', hlam_pos.ne']
        linarith
      exact chernoff_sum_indicator_le hX_meas hX_indep hlam hsum_le
  refine ⟨⋃ k ∈ Finset.Icc 1 N, E k,
    Finset.measurableSet_biUnion _ fun k hk ↦ (hEk_props k hk).1, ?_, ?_⟩
  · rintro ω ⟨t, hlt⟩
    set k : ℕ := (Finset.univ.filter fun i : Fin N ↦ X i ω ≤ t).card
    have hS_eq : S t ω = (k : ℝ) := by
      simp only [S, k]
      have h1 : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) =
          ∑ i : Fin N, if X i ω ≤ t then (1 : ℝ) else 0 := Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : X i ω ≤ t <;> simp [h]
      rw [h1, Finset.sum_boole]
    have hFbar_nn : 0 ≤ Fbar t :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ ↦ cdf_nonneg _ _)
    have hk_pos : 0 < (k : ℝ) := (mul_pos_iff_of_pos_left (inv_pos.mpr hNpos)).mp
      (hS_eq ▸ (mul_nonneg hlam_pos.le hFbar_nn).trans_lt hlt)
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos)
    have hkN : k ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
    refine mem_biUnion (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) ⟨t, ?_, hS_eq.ge⟩
    rw [lt_div_iff₀ (mul_pos hlam_pos hNpos)]
    have hmul : (N : ℝ) * (lam * Fbar t) < (N : ℝ) * ((N : ℝ)⁻¹ * S t ω) :=
      mul_lt_mul_of_pos_left hlt hNpos
    rw [hS_eq, mul_inv_cancel_left₀ hNpos.ne'] at hmul
    linarith
  · calc μ.real (⋃ k ∈ Finset.Icc 1 N, E k)
        ≤ ∑ k ∈ Finset.Icc 1 N, μ.real (E k) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, r ^ k := Finset.sum_le_sum fun k hk ↦ (hEk_props k hk).2
      _ = r * ∑ j ∈ Finset.range N, r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (· - 1) (· + 1)
            (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
            (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega)
            (fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              have hk_eq : k = (k - 1) + 1 := by omega
              conv_lhs => rw [hk_eq]
              rw [pow_succ'])
      _ = r * ((r ^ N - 1) / (r - 1)) := by rw [geom_sum_eq hr_lt.ne]
      _ = r * ((1 - r ^ N) / (1 - r)) := by
          congr 1; field_simp [sub_ne_zero.mpr hr_lt.ne, (sub_pos.mpr hr_lt).ne']; ring
      _ ≤ r / (1 - r) := by
          have h2 := div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le N))
            (sub_pos.mpr hr_lt).le
          calc r * ((1 - r ^ N) / (1 - r))
              ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left h2 hr_pos.le
            _ = r / (1 - r) := by ring

/-- **van Zuijlen's (1978) heterogeneous linear-bound inequality.** -/
theorem van_zuijlen_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {lam : ℝ} (hlam : 1 < lam) :
    μ.real {ω | ∃ t : ℝ,
      lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, cdf (μ.map (X i)) t) <
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)} ≤
      (lam⁻¹ * Real.exp (1 - lam⁻¹)) / (1 - lam⁻¹ * Real.exp (1 - lam⁻¹)) := by
  obtain ⟨_, _, hsub, hle⟩ := van_zuijlen_measurable_cover hN hX_meas hX_indep hlam
  exact (measureReal_mono hsub).trans hle

private lemma neg_exp_neg_one_lt_vanZuijlenArg {δ : ℝ} (hδ : 0 < δ) :
    -Real.exp (-1) < -δ / (Real.exp 1 * (1 + δ)) := by
  rw [Real.exp_neg]
  have hfrac : δ / (1 + δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrew : -δ / (Real.exp 1 * (1 + δ)) = -((Real.exp 1)⁻¹ * (δ / (1 + δ))) := by
    field_simp [hepos.ne', (by linarith : (1 : ℝ) + δ ≠ 0)]
  rw [hrew]
  nlinarith [inv_pos.mpr hepos]

private lemma vanZuijlen_lambertW_bounds {δ : ℝ} (hδ : 0 < δ) :
    -1 < Real.lambertW (-δ / (Real.exp 1 * (1 + δ))) ∧
      Real.lambertW (-δ / (Real.exp 1 * (1 + δ))) < 0 := by
  have hz_gt := neg_exp_neg_one_lt_vanZuijlenArg hδ
  have hz_neg : -δ / (Real.exp 1 * (1 + δ)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (by positivity)
  refine ⟨Real.lambertW_neg_one_lt hz_gt, ?_⟩
  rw [← Real.lambertW_zero]
  exact Real.lambertW_strictMonoOn hz_gt.le (neg_lt_zero.mpr (Real.exp_pos (-1))).le hz_neg

/-- For every $\delta > 0$, the Lambert-$W_0$ calibration factor
$\lambda(\delta) = (-W_0(-\delta / (e (1 + \delta))))^{-1}$ satisfies $\lambda(\delta) > 1$. -/
theorem one_lt_inv_neg_lambertW_vanZuijlen {δ : ℝ} (hδ : 0 < δ) :
    1 < (-Real.lambertW (-δ / (Real.exp 1 * (1 + δ))))⁻¹ := by
  obtain ⟨h1, h2⟩ := vanZuijlen_lambertW_bounds hδ
  exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩

/-- For every $\delta \in (0, 1]$, the Lambert-$W_0$ calibration factor satisfies
$\lambda(\delta) > 2$. -/
theorem two_lt_inv_neg_lambertW_vanZuijlen {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    2 < (-Real.lambertW (-δ / (Real.exp 1 * (1 + δ))))⁻¹ := by
  obtain ⟨_, h2⟩ := vanZuijlen_lambertW_bounds hδ.1
  set z := -δ / (Real.exp 1 * (1 + δ))
  have hz_ge : -Real.exp (-1) ≤ z := (neg_exp_neg_one_lt_vanZuijlenArg hδ.1).le
  have hhalf_lt : (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) < z := by
    have hfrac : δ / (1 + δ) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by linarith [hδ.1]) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hδ.2])
    have hexp_lt : Real.exp (-1 : ℝ) < Real.exp (-1 / 2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    have hrew : z = -(Real.exp (-1)) * (δ / (1 + δ)) := by
      simp only [z, Real.exp_neg]
      field_simp [(Real.exp_pos 1).ne', (by linarith [hδ.1] : (1 : ℝ) + δ ≠ 0)]
    rw [hrew]; nlinarith [Real.exp_pos (-1 : ℝ)]
  have hw_gt : (-1 / 2 : ℝ) < Real.lambertW z := by
    have hlt := Real.lambertW_strictMonoOn (neg_exp_neg_one_le_mul_exp (-1 / 2)) hz_ge hhalf_lt
    rwa [Real.lambertW_mul_exp_self (by norm_num : (-1 : ℝ) ≤ -1 / 2)] at hlt
  rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < -Real.lambertW z)]
  linarith

/-- Exact calibration identity for van Zuijlen's bound: for every $\delta > 0$, setting
$\lambda = (-W_0(-\delta / (e (1 + \delta))))^{-1}$ satisfies
$(\lambda^{-1} e^{1 - \lambda^{-1}}) / (1 - \lambda^{-1} e^{1 - \lambda^{-1}}) = \delta$. -/
theorem vanZuijlen_lambertW_ratio_eq {δ : ℝ} (hδ : 0 < δ) :
    ((-Real.lambertW (-δ / (Real.exp 1 * (1 + δ)))) *
        Real.exp (1 - (-Real.lambertW (-δ / (Real.exp 1 * (1 + δ)))))) /
      (1 - (-Real.lambertW (-δ / (Real.exp 1 * (1 + δ)))) *
        Real.exp (1 - (-Real.lambertW (-δ / (Real.exp 1 * (1 + δ)))))) = δ := by
  set z := -δ / (Real.exp 1 * (1 + δ))
  have hW := Real.lambertW_mul_exp (neg_exp_neg_one_lt_vanZuijlenArg hδ).le
  have hr : (-Real.lambertW z) * Real.exp (1 - (-Real.lambertW z)) = δ / (1 + δ) :=
    calc (-Real.lambertW z) * Real.exp (1 - (-Real.lambertW z))
        = -Real.exp 1 * (Real.lambertW z * Real.exp (Real.lambertW z)) := by
          rw [sub_neg_eq_add, Real.exp_add]; ring
      _ = -Real.exp 1 * z := by rw [hW]
      _ = δ / (1 + δ) := by
          simp only [z]; field_simp [(Real.exp_pos 1).ne', (by linarith : (1 : ℝ) + δ ≠ 0)]
  rw [hr]; field_simp [(by linarith : (1 : ℝ) + δ ≠ 0)]; ring

/-- **Lambert-$W_0$ calibrated van Zuijlen (1978) inequality.** -/
theorem van_zuijlen_lambertW {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ t : ℝ,
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) ≤
        ((N : ℝ)⁻¹ * ∑ i : Fin N, cdf (μ.map (X i)) t) /
          (-Real.lambertW (-δ / (Real.exp 1 * (1 + δ))))} := by
  set w := Real.lambertW (-δ / (Real.exp 1 * (1 + δ)))
  set lam := (-w)⁻¹
  obtain ⟨U, hU_meas, hsub, hle⟩ :=
    van_zuijlen_measurable_cover hN hX_meas hX_indep (one_lt_inv_neg_lambertW_vanZuijlen hδ)
  have hratio : (lam⁻¹ * Real.exp (1 - lam⁻¹)) / (1 - lam⁻¹ * Real.exp (1 - lam⁻¹)) = δ := by
    simpa only [lam, inv_inv] using vanZuijlen_lambertW_ratio_eq hδ
  rw [hratio] at hle
  have hcompl :
      Uᶜ ⊆ {ω | ∀ t : ℝ,
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) ≤
          ((N : ℝ)⁻¹ * ∑ i : Fin N, cdf (μ.map (X i)) t) / (-w)} := fun ω hω t ↦ by
    by_contra hgt; push Not at hgt
    rw [div_eq_inv_mul] at hgt
    exact hω (hsub ⟨t, hgt⟩)
  calc 1 - δ
      ≤ 1 - μ.real U := by linarith
    _ = μ.real Uᶜ := (probReal_compl_eq_one_sub hU_meas).symm
    _ ≤ _ := measureReal_mono hcompl

end ProbabilityTheory

end
