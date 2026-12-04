module

public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Moments.Determinacy

/-!
# Squared Bessel Semigroup, Transition Densities, and Projective Time-Inversion

This module constructs the transition kernel and continuous Lebesgue transition density of the
squared Bessel diffusion ($\mathrm{BESQ}^\delta$) of dimension $\delta \ge 0$ by rescaling the
noncentral chi-squared distribution, and develops its moment-generating function, Chapman–Kolmogorov
semigroup property, Shiga–Watanabe additivity, polynomial moments up to fourth order, single-step
projective time-inversion density identity, and exponential martingale kernel invariance.

## Main declarations

* `PaperLib.ProbabilityTheory.besqKernel`: transition measure of the squared Bessel diffusion of
  dimension $\delta$ over horizon $t \ge 0$ from initial state $x$.
* `PaperLib.ProbabilityTheory.besqDensity`: continuous Lebesgue transition density of
  `PaperLib.ProbabilityTheory.besqKernel` for $t > 0$.
* `PaperLib.ProbabilityTheory.mgf_id_besqKernel`: closed-form moment-generating function of
  `PaperLib.ProbabilityTheory.besqKernel`.
* `PaperLib.ProbabilityTheory.besqKernel_bind`: Chapman–Kolmogorov semigroup identity
  $\kappa_s(x, \cdot) \star \kappa_t = \kappa_{s+t}(x, \cdot)$.
* `PaperLib.ProbabilityTheory.besqKernel_conv`: Shiga–Watanabe additivity in dimension and
  starting point under measure convolution.
* `PaperLib.ProbabilityTheory.integral_id_besqKernel`,
  `PaperLib.ProbabilityTheory.integral_sq_besqKernel`,
  `PaperLib.ProbabilityTheory.integral_sub_pow_four_besqKernel`,
  `PaperLib.ProbabilityTheory.integral_sub_pow_four_besqKernel_le`: exact first, second, and
  fourth increment moments and fourth-order polynomial bound.
* `PaperLib.ProbabilityTheory.besqDensity_projective_step`: single-step projective time-inversion
  Radon–Nikodym density identity relating $\mathrm{BESQ}^\delta$ increments across
  $u = t_0^2 / s - t_0$.
* `PaperLib.ProbabilityTheory.integral_besqMartingale_besqKernel`: kernel invariance of the
  exponential martingale family $(t + a)^{-\delta / 2} \exp(y / (2(t + a)))$.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  `doi:10.1007/978-3-662-06400-9`.
* O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* T. Shiga and S. Watanabe, *Bessel diffusions as a one-parameter family of diffusion processes*,
  Probab. Theory Related Fields (1973), `doi:10.1007/bf00736006`.
* J. Pitman and M. Yor, *A decomposition of Bessel Bridges*, Probab. Theory Related Fields (1982),
  `doi:10.1007/bf00532802`.
* A. Göing-Jaeschke and M. Yor, *A survey and some generalizations of Bessel processes*, Bernoulli
  (2003), `doi:10.3150/bj/1068128980`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace PaperLib.ProbabilityTheory

section KernelAndDensity

/-- Transition measure of the squared Bessel diffusion ($\mathrm{BESQ}^\delta$) of dimension
$\delta$ over time horizon $t \ge 0$ starting from $x \in \mathbb{R}$ (clamped to $\max(x, 0)$).
At $t = 0$ it is the Dirac mass at $\max(x, 0)$, and for $t > 0$ it is the pushforward under
$z \mapsto t z$ of the noncentral chi-squared measure of degree $\delta$ and noncentrality
$\max(x, 0) / t$. -/
def besqKernel (δ : ℝ) (t : ℝ≥0) (x : ℝ) : Measure ℝ :=
  if t = 0 then Measure.dirac (max x 0)
  else (noncentralChiSquaredMeasure δ (max x 0 / (t : ℝ)).toNNReal).map ((t : ℝ) * ·)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.besqKernel`. -/
lemma besqKernel_def (δ : ℝ) (t : ℝ≥0) (x : ℝ) :
    besqKernel δ t x =
      if t = 0 then Measure.dirac (max x 0)
      else (noncentralChiSquaredMeasure δ (max x 0 / (t : ℝ)).toNNReal).map ((t : ℝ) * ·) := by
  rw [besqKernel]

/-- At horizon $t = 0$, the squared Bessel kernel is the Dirac point mass at $\max(x, 0)$. -/
@[simp, grind =]
lemma besqKernel_zero (δ x : ℝ) :
    besqKernel δ 0 x = Measure.dirac (max x 0) := by
  simp [besqKernel_def]

/-- For positive horizon $t > 0$, `PaperLib.ProbabilityTheory.besqKernel` is the $t$-rescaled
noncentral chi-squared law of degree $\delta$ and noncentrality $\max(x, 0) / t$. -/
lemma besqKernel_of_pos (δ : ℝ) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    besqKernel δ t x =
      (noncentralChiSquaredMeasure δ (max x 0 / (t : ℝ)).toNNReal).map ((t : ℝ) * ·) := by
  rw [besqKernel_def, ite_eq_right ht.ne']

/-- Clamping the initial state $x$ at zero leaves `PaperLib.ProbabilityTheory.besqKernel`
unchanged. -/
@[simp, grind =]
lemma besqKernel_max_zero (δ : ℝ) (t : ℝ≥0) (x : ℝ) :
    besqKernel δ t (max x 0) = besqKernel δ t x := by
  simp [besqKernel_def]

/-- Clamping negative or nonpositive initial states to $\max(x, 0)$ preserves
`PaperLib.ProbabilityTheory.besqKernel`. -/
lemma besqKernel_of_neg_start (δ : ℝ) (t : ℝ≥0) (x : ℝ) :
    besqKernel δ t x = besqKernel δ t (max x 0) :=
  (besqKernel_max_zero δ t x).symm

/-- Any nonpositive starting state $x \le 0$ produces the same transition measure as starting at
the origin. -/
lemma besqKernel_of_nonpos (δ : ℝ) (t : ℝ≥0) {x : ℝ} (hx : x ≤ 0) :
    besqKernel δ t x = besqKernel δ t 0 := by
  rw [← besqKernel_max_zero δ t x, max_eq_right hx]

/-- Continuous Lebesgue transition density of the squared Bessel kernel for horizon $t > 0$,
and identically $0$ at $t = 0$. -/
def besqDensity (δ : ℝ) (t : ℝ≥0) (x y : ℝ) : ℝ :=
  if 0 < t then
    (t : ℝ)⁻¹ * noncentralChiSquaredPDFReal δ (max x 0 / (t : ℝ)).toNNReal (y / (t : ℝ))
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.besqDensity`. -/
lemma besqDensity_def (δ : ℝ) (t : ℝ≥0) (x y : ℝ) :
    besqDensity δ t x y =
      if 0 < t then
        (t : ℝ)⁻¹ * noncentralChiSquaredPDFReal δ (max x 0 / (t : ℝ)).toNNReal (y / (t : ℝ))
      else 0 := by
  rw [besqDensity]

/-- At horizon $t = 0$, the continuous density `PaperLib.ProbabilityTheory.besqDensity` vanishes. -/
@[simp, grind =]
lemma besqDensity_zero (δ x y : ℝ) :
    besqDensity δ 0 x y = 0 := by
  simp [besqDensity_def]

/-- For positive horizon $t > 0$, `PaperLib.ProbabilityTheory.besqDensity` is the $t$-rescaled
noncentral chi-squared real density. -/
lemma besqDensity_of_pos (δ : ℝ) {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    besqDensity δ t x y =
      (t : ℝ)⁻¹ * noncentralChiSquaredPDFReal δ (max x 0 / (t : ℝ)).toNNReal (y / (t : ℝ)) := by
  rw [besqDensity_def, ite_eq_left ht]

/-- Clamping the starting state at zero leaves `PaperLib.ProbabilityTheory.besqDensity`
unchanged. -/
@[simp, grind =]
lemma besqDensity_max_zero (δ : ℝ) (t : ℝ≥0) (x y : ℝ) :
    besqDensity δ t (max x 0) y = besqDensity δ t x y := by
  simp [besqDensity_def]

/-- At nonpositive target argument $y \le 0$, `PaperLib.ProbabilityTheory.besqDensity` vanishes. -/
@[simp, grind =]
lemma besqDensity_of_nonpos (δ : ℝ) (t : ℝ≥0) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    besqDensity δ t x y = 0 := by
  by_cases ht : 0 < t
  · have hyt : y / (t : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy t.coe_nonneg
    rw [besqDensity_of_pos δ ht, noncentralChiSquaredPDFReal_of_nonpos hyt, mul_zero]
  · simp [besqDensity_def, ht]

/-- For every nonnegative dimension $\delta \ge 0$, `PaperLib.ProbabilityTheory.besqKernel` is a
probability measure. -/
theorem isProbabilityMeasure_besqKernel {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ≥0) (x : ℝ) :
    IsProbabilityMeasure (besqKernel δ t x) := by
  by_cases ht : t = 0
  · subst ht
    rw [besqKernel_zero]
    infer_instance
  · rw [besqKernel_of_pos δ (pos_iff_ne_zero.mpr ht)]
    let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hδ (max x 0 / (t : ℝ)).toNNReal
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_mul (t : ℝ)).aemeasurable).mpr
      inferInstance

/-- For fixed dimension $\delta$ and horizon $t$, `PaperLib.ProbabilityTheory.besqKernel` is
measurable in the starting state $x$. -/
@[fun_prop]
theorem measurable_besqKernel (δ : ℝ) (t : ℝ≥0) :
    Measurable (besqKernel δ t) := by
  by_cases ht : t = 0
  · subst ht
    have hfun : besqKernel δ 0 = fun x ↦ Measure.dirac (max x 0) :=
      funext (besqKernel_zero δ)
    rw [hfun]
    exact Measure.measurable_dirac.comp (measurable_id.max measurable_const)
  · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hfun : besqKernel δ t = fun x ↦
        (noncentralChiSquaredMeasure δ (max x 0 / (t : ℝ)).toNNReal).map ((t : ℝ) * ·) :=
      funext (besqKernel_of_pos δ hpos)
    rw [hfun]
    refine (Measure.measurable_map ((t : ℝ) * ·) (measurable_const_mul (t : ℝ))).comp ?_
    exact measurable_noncentralChiSquaredMeasure.comp
      (measurable_const.prodMk
        (((measurable_id.max measurable_const).div_const (t : ℝ)).real_toNNReal))

/-- Joint measurability of `PaperLib.ProbabilityTheory.besqKernel` in `(δ, t, x)`. -/
@[fun_prop]
theorem measurable_uncurry_besqKernel :
    Measurable fun p : ℝ × ℝ≥0 × ℝ ↦ besqKernel p.1 p.2.1 p.2.2 := by
  classical
  have hzero : Measurable fun p : ℝ × ℝ≥0 × ℝ ↦ Measure.dirac (max p.2.2 0) :=
    Measure.measurable_dirac.comp ((measurable_snd.comp measurable_snd).max measurable_const)
  have hmap_nonneg : Measurable fun p : ℝ × ℝ≥0 × ℝ ↦
      ((noncentralChiSquaredMeasure (max p.1 0) (max p.2.2 0 / (p.2.1 : ℝ)).toNNReal).map
        ((p.2.1 : ℝ) * ·)) := by
    let F : ℝ × ℝ≥0 × ℝ → FiniteMeasure ℝ := fun p ↦
      ⟨noncentralChiSquaredMeasure (max p.1 0) (max p.2.2 0 / (p.2.1 : ℝ)).toNNReal, by
        let _ := isProbabilityMeasure_noncentralChiSquaredMeasure (le_max_right p.1 0)
          (max p.2.2 0 / (p.2.1 : ℝ)).toNNReal
        infer_instance⟩
    have hF : Measurable F := by
      refine Measurable.subtype_mk ?_
      exact measurable_noncentralChiSquaredMeasure.comp
        ((measurable_fst.max measurable_const).prodMk
          ((((measurable_snd.comp measurable_snd).max measurable_const).div
            (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd))).real_toNNReal))
    have hmul : Measurable (Function.uncurry fun c z : ℝ ↦ c * z) := measurable_mul
    exact (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry hmul).comp
      (hF.prodMk (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)))
  have hpos_branch : Measurable fun p : ℝ × ℝ≥0 × ℝ ↦
      if (0 : ℝ) ≤ p.1 then
        (noncentralChiSquaredMeasure (max p.1 0) (max p.2.2 0 / (p.2.1 : ℝ)).toNNReal).map
          ((p.2.1 : ℝ) * ·)
      else (0 : Measure ℝ) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst) hmap_nonneg measurable_const
  have hpos_eq : (fun p : ℝ × ℝ≥0 × ℝ ↦
      (noncentralChiSquaredMeasure p.1 (max p.2.2 0 / (p.2.1 : ℝ)).toNNReal).map
        ((p.2.1 : ℝ) * ·)) = fun p ↦
      if (0 : ℝ) ≤ p.1 then
        (noncentralChiSquaredMeasure (max p.1 0) (max p.2.2 0 / (p.2.1 : ℝ)).toNNReal).map
          ((p.2.1 : ℝ) * ·)
      else (0 : Measure ℝ) := by
    funext p
    by_cases hp : (0 : ℝ) ≤ p.1
    · rw [ite_eq_left hp, max_eq_left hp]
    · rw [ite_eq_right hp, noncentralChiSquaredMeasure_of_neg (lt_of_not_ge hp), Measure.map_zero]
  rw [← hpos_eq] at hpos_branch
  have hfull : Measurable fun p : ℝ × ℝ≥0 × ℝ ↦
      if p.2.1 = 0 then Measure.dirac (max p.2.2 0)
      else (noncentralChiSquaredMeasure p.1 (max p.2.2 0 / (p.2.1 : ℝ)).toNNReal).map
        ((p.2.1 : ℝ) * ·) :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
      hzero hpos_branch
  exact hfull

/-- The squared Bessel transition measure is supported on $[0, \infty)$ for all parameters. -/
theorem ae_nonneg_besqKernel (δ : ℝ) (t : ℝ≥0) (x : ℝ) :
    ∀ᵐ y ∂besqKernel δ t x, 0 ≤ y := by
  by_cases ht : t = 0
  · subst ht
    simp [besqKernel_zero]
  · rw [besqKernel_of_pos δ (pos_iff_ne_zero.mpr ht),
      ae_map_iff (measurable_const_mul (t : ℝ)).aemeasurable measurableSet_Ici]
    filter_upwards [ae_nonneg_noncentralChiSquaredMeasure δ (max x 0 / (t : ℝ)).toNNReal] with z hz
    exact mul_nonneg t.coe_nonneg hz

/-- For positive dimension $\delta > 0$ and positive horizon $t > 0$, the squared Bessel transition
measure is almost surely concentrated on $(0, \infty)$. -/
theorem ae_pos_besqKernel {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    ∀ᵐ y ∂besqKernel δ t x, 0 < y := by
  have ht' : (0 : ℝ) < t := ht
  rw [besqKernel_of_pos δ ht,
    ae_map_iff (measurable_const_mul (t : ℝ)).aemeasurable measurableSet_Ioi]
  filter_upwards [ae_pos_noncentralChiSquaredMeasure hδ (max x 0 / (t : ℝ)).toNNReal] with z hz
  exact mul_pos ht' hz

/-- Starting at the origin for $t > 0$, `PaperLib.ProbabilityTheory.besqKernel` is the
$t$-rescaled central chi-squared measure of degree $\delta$. -/
theorem besqKernel_zero_start (δ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    besqKernel δ t 0 = (chiSquaredMeasure δ).map ((t : ℝ) * ·) := by
  rw [besqKernel_of_pos δ ht]
  simp

/-- Starting at the origin for $\delta > 0$ and $t > 0$, `PaperLib.ProbabilityTheory.besqKernel`
equals the gamma distribution of shape $\delta / 2$ and rate $1 / (2 t)$. -/
theorem besqKernel_zero_start_eq_gammaMeasure {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0} (ht : 0 < t) :
    besqKernel δ t 0 = gammaMeasure (δ / 2) (1 / (2 * (t : ℝ))) := by
  have ht' : (0 : ℝ) < t := ht
  rw [besqKernel_zero_start δ ht, chiSquaredMeasure_eq_gammaMeasure hδ,
    gammaMeasure_map_const_mul ht']
  congr 1
  field_simp

/-- The continuous transition density `PaperLib.ProbabilityTheory.besqDensity` is everywhere
nonnegative. -/
theorem besqDensity_nonneg (δ : ℝ) (t : ℝ≥0) (x y : ℝ) :
    0 ≤ besqDensity δ t x y := by
  rw [besqDensity_def]
  split_ifs with ht
  · exact mul_nonneg (inv_nonneg.mpr t.coe_nonneg)
      (noncentralChiSquaredPDFReal_nonneg δ _ _)
  · exact le_rfl

/-- Measurability of `PaperLib.ProbabilityTheory.besqDensity` in the target state $y$. -/
@[fun_prop]
theorem measurable_besqDensity (δ : ℝ) (t : ℝ≥0) (x : ℝ) :
    Measurable (besqDensity δ t x) := by
  by_cases ht : 0 < t
  · have hfun : besqDensity δ t x = fun y ↦
        (t : ℝ)⁻¹ * noncentralChiSquaredPDFReal δ (max x 0 / (t : ℝ)).toNNReal (y / (t : ℝ)) :=
      funext (besqDensity_of_pos δ ht x)
    rw [hfun]
    exact ((measurable_noncentralChiSquaredPDFReal δ _).comp
      (measurable_id.div_const (t : ℝ))).const_mul _
  · have hfun : besqDensity δ t x = fun _ ↦ 0 := by
      funext y
      rw [besqDensity_def, ite_eq_right ht]
    rw [hfun]
    exact measurable_const

/-- Joint measurability of `PaperLib.ProbabilityTheory.besqDensity` in $(x, y)$. -/
@[fun_prop]
theorem measurable_uncurry_besqDensity (δ : ℝ) (t : ℝ≥0) :
    Measurable fun p : ℝ × ℝ ↦ besqDensity δ t p.1 p.2 := by
  by_cases ht : 0 < t
  · have hfun : (fun p : ℝ × ℝ ↦ besqDensity δ t p.1 p.2) = fun p : ℝ × ℝ ↦
        (t : ℝ)⁻¹ * noncentralChiSquaredPDFReal δ (max p.1 0 / (t : ℝ)).toNNReal
          (p.2 / (t : ℝ)) :=
      funext fun p ↦ besqDensity_of_pos δ ht p.1 p.2
    rw [hfun]
    refine Measurable.const_mul ?_ _
    exact measurable_uncurry_noncentralChiSquaredPDFReal.comp
      ((measurable_const.prodMk
        (((measurable_fst.max measurable_const).div_const (t : ℝ)).real_toNNReal)).prodMk
        (measurable_snd.div_const (t : ℝ)))
  · have hfun : (fun p : ℝ × ℝ ↦ besqDensity δ t p.1 p.2) = fun _ ↦ 0 := by
      funext p
      rw [besqDensity_def, ite_eq_right ht]
    rw [hfun]
    exact measurable_const

/-- For positive dimension $\delta > 0$ and positive horizon $t > 0$,
`PaperLib.ProbabilityTheory.besqKernel` is absolutely continuous with respect to Lebesgue measure
with density `PaperLib.ProbabilityTheory.besqDensity`. -/
theorem besqKernel_eq_withDensity {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    besqKernel δ t x = volume.withDensity (fun y ↦ ENNReal.ofReal (besqDensity δ t x y)) := by
  have ht' : (0 : ℝ) < t := ht
  have hT : Measurable fun z : ℝ ↦ (t : ℝ) * z := measurable_const_mul (t : ℝ)
  set l : ℝ≥0 := (max x 0 / (t : ℝ)).toNNReal
  rw [besqKernel_of_pos δ ht, noncentralChiSquaredMeasure_eq_withDensity hδ l]
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs]
  have hjac : ∀ z : ℝ, noncentralChiSquaredPDF δ l z =
      ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (besqDensity δ t x ((t : ℝ) * z)) := by
    intro z
    rw [besqDensity_of_pos δ ht, ← ENNReal.ofReal_mul ht'.le, ← mul_assoc,
      mul_inv_cancel₀ ht'.ne', one_mul, mul_div_cancel_left₀ z ht'.ne',
      noncentralChiSquaredPDF_eq_ofReal]
  calc
    ∫⁻ z in ((t : ℝ) * ·) ⁻¹' s, noncentralChiSquaredPDF δ l z
        = ∫⁻ z in ((t : ℝ) * ·) ⁻¹' s,
            ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (besqDensity δ t x ((t : ℝ) * z)) := by
          simp_rw [hjac]
    _ = ENNReal.ofReal (t : ℝ) *
          ∫⁻ z in ((t : ℝ) * ·) ⁻¹' s, ENNReal.ofReal (besqDensity δ t x ((t : ℝ) * z)) :=
        lintegral_const_mul _ (((measurable_besqDensity δ t x).ennreal_ofReal).comp hT)
    _ = ENNReal.ofReal (t : ℝ) *
          ∫⁻ y in s, ENNReal.ofReal (besqDensity δ t x y) ∂(volume.map ((t : ℝ) * ·)) := by
        rw [setLIntegral_map hs ((measurable_besqDensity δ t x).ennreal_ofReal) hT]
    _ = ∫⁻ y in s, ENNReal.ofReal (besqDensity δ t x y) := by
        rw [Real.map_volume_mul_left ht'.ne', setLIntegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul ht'.le, abs_of_pos (inv_pos.mpr ht'), mul_inv_cancel₀ ht'.ne',
          ENNReal.ofReal_one, one_mul]

/-- Closed-form gamma density of `PaperLib.ProbabilityTheory.besqDensity` starting from $x = 0$
at positive dimension $\delta > 0$, horizon $t > 0$, and target state $y > 0$. -/
theorem besqDensity_zero_start {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    besqDensity δ t 0 y =
      (2 * (t : ℝ)) ^ (-(δ / 2)) / Real.Gamma (δ / 2) * y ^ (δ / 2 - 1) *
        Real.exp (-y / (2 * (t : ℝ))) := by
  have ht' : (0 : ℝ) < t := ht
  have hyt : 0 < y / (t : ℝ) := div_pos hy ht'
  rw [besqDensity_of_pos δ ht]
  simp only [max_self, zero_div, Real.toNNReal_zero, noncentralChiSquaredPDFReal_zero_noncentrality,
    hδ.le, hyt, and_self, ↓reduceIte, chiSquaredPDFReal_of_nonneg hyt.le]
  have hpow : (y / (t : ℝ)) ^ (δ / 2 - 1) = y ^ (δ / 2 - 1) * (t : ℝ) ^ (1 - δ / 2) := by
    rw [Real.div_rpow hy.le ht'.le, div_eq_mul_inv, ← Real.rpow_neg ht'.le]
    congr 2
    ring
  have h2t : (2 * (t : ℝ)) ^ (-(δ / 2)) = (2 : ℝ) ^ (-(δ / 2)) * (t : ℝ) ^ (-(δ / 2)) := by
    rw [Real.mul_rpow (by norm_num) ht'.le]
  have htcomb : (t : ℝ)⁻¹ * (t : ℝ) ^ (1 - δ / 2) = (t : ℝ) ^ (-(δ / 2)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht']
    congr 1
    ring
  have hexp : -(y / (t : ℝ)) / 2 = -y / (2 * (t : ℝ)) := by ring
  rw [hpow, hexp, h2t, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (t : ℝ)⁻¹ * (y ^ (δ / 2 - 1) * (t : ℝ) ^ (1 - δ / 2) * Real.exp (-y / (2 * (t : ℝ))) /
        ((2 : ℝ) ^ (δ / 2) * Real.Gamma (δ / 2)))
        = ((t : ℝ)⁻¹ * (t : ℝ) ^ (1 - δ / 2)) * ((2 : ℝ) ^ (δ / 2))⁻¹ / Real.Gamma (δ / 2) *
            y ^ (δ / 2 - 1) * Real.exp (-y / (2 * (t : ℝ))) := by ring
    _ = ((2 : ℝ) ^ (δ / 2))⁻¹ * (t : ℝ) ^ (-(δ / 2)) / Real.Gamma (δ / 2) *
          y ^ (δ / 2 - 1) * Real.exp (-y / (2 * (t : ℝ))) := by rw [htcomb]; ring

/-- Modified Bessel representation of `PaperLib.ProbabilityTheory.besqDensity` for $\delta \ge 0$,
$t > 0$, $x > 0$, and $y > 0$. -/
theorem besqDensity_eq_besselI {δ : ℝ} (hδ : 0 ≤ δ) {t : ℝ≥0} (ht : 0 < t)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    besqDensity δ t x y =
      (1 / (2 * (t : ℝ))) * Real.exp (-(x + y) / (2 * (t : ℝ))) *
        (y / x) ^ (δ / 4 - 1 / 2) * Real.besselI (δ / 2 - 1) (Real.sqrt (x * y) / (t : ℝ)) := by
  have ht' : (0 : ℝ) < t := ht
  have hxt : 0 < x / (t : ℝ) := div_pos hx ht'
  have hyt : 0 < y / (t : ℝ) := div_pos hy ht'
  set l : ℝ≥0 := (max x 0 / (t : ℝ)).toNNReal
  have hl_coe : (l : ℝ) = x / (t : ℝ) := by
    simp [l, max_eq_left hx.le, Real.coe_toNNReal _ hxt.le]
  have hl_pos : 0 < l := NNReal.coe_pos.mp (by rw [hl_coe]; exact hxt)
  rw [besqDensity_of_pos δ ht, noncentralChiSquaredPDFReal_eq_besselI hδ hl_pos hyt, hl_coe]
  have hdiv : y / (t : ℝ) / (x / (t : ℝ)) = y / x := div_div_div_cancel_right₀ ht'.ne' y x
  have hexp : -(y / (t : ℝ) + x / (t : ℝ)) / 2 = -(x + y) / (2 * (t : ℝ)) := by
    field_simp
    ring
  have hsqrt : Real.sqrt (x / (t : ℝ) * (y / (t : ℝ))) = Real.sqrt (x * y) / (t : ℝ) := by
    have hmul : x / (t : ℝ) * (y / (t : ℝ)) = (x * y) / (t : ℝ) ^ 2 := by ring
    rw [hmul, Real.sqrt_div (mul_nonneg hx.le hy.le), Real.sqrt_sq ht'.le]
  rw [hdiv, hexp, hsqrt]
  field_simp

end KernelAndDensity

section SemigroupAndAdditivity

/-- Exponential integrability of `PaperLib.ProbabilityTheory.besqKernel` for arbitrary dimension
$\delta$, initial state $x$, horizon $t$, and rate $\theta$ with $2 t \theta < 1$. -/
theorem integrable_exp_mul_besqKernel (δ x : ℝ) (t : ℝ≥0) {θ : ℝ} (hθ : 2 * (t : ℝ) * θ < 1) :
    Integrable (fun y ↦ Real.exp (θ * y)) (besqKernel δ t x) := by
  by_cases ht : t = 0
  · subst ht
    rw [besqKernel_zero]
    exact integrable_dirac (by simp)
  · rw [besqKernel_of_pos δ (pos_iff_ne_zero.mpr ht)]
    have hθ' : θ * (t : ℝ) < 2⁻¹ := by linarith
    have hint := integrable_exp_mul_noncentralChiSquaredMeasure (k := δ)
      (max x 0 / (t : ℝ)).toNNReal hθ'
    have hcomp : (fun z : ℝ ↦ Real.exp (θ * ((t : ℝ) * z))) =
        fun z ↦ Real.exp ((θ * (t : ℝ)) * z) := by
      funext z
      ring_nf
    rw [integrable_map_measure (by fun_prop) (measurable_const_mul (t : ℝ)).aemeasurable]
    simpa only [Function.comp_def, hcomp] using hint

/-- Moment-generating function of `PaperLib.ProbabilityTheory.besqKernel` for $\delta \ge 0$,
$x \ge 0$, and $2 t \theta < 1$. -/
@[simp]
theorem mgf_id_besqKernel {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} (hx : 0 ≤ x)
    (t : ℝ≥0) {θ : ℝ} (hθ : 2 * (t : ℝ) * θ < 1) :
    mgf id (besqKernel δ t x) θ =
      (1 - 2 * (t : ℝ) * θ) ^ (-(δ / 2)) * Real.exp (x * θ / (1 - 2 * (t : ℝ) * θ)) := by
  by_cases ht : t = 0
  · subst ht
    rw [besqKernel_zero, max_eq_left hx, mgf_dirac']
    simp [mul_comm]
  · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
    have ht' : (0 : ℝ) < t := hpos
    have _hθ' : θ * (t : ℝ) < 2⁻¹ := by linarith
    rw [besqKernel_of_pos δ hpos]
    have hmap : mgf id
        ((noncentralChiSquaredMeasure δ (max x 0 / (t : ℝ)).toNNReal).map ((t : ℝ) * ·)) θ =
        mgf id (noncentralChiSquaredMeasure δ (max x 0 / (t : ℝ)).toNNReal) ((t : ℝ) * θ) := by
      have hm := congrFun (mgf_id_map (μ := noncentralChiSquaredMeasure δ
        (max x 0 / (t : ℝ)).toNNReal) (measurable_const_mul (t : ℝ)).aemeasurable) θ
      rw [hm, mgf_const_mul]
      rfl
    rw [hmap, mgf_id_noncentralChiSquaredMeasure hδ _ (by linarith)]
    have hl : (((max x 0 / (t : ℝ)).toNNReal : ℝ≥0) : ℝ) = x / (t : ℝ) := by
      rw [max_eq_left hx, Real.coe_toNNReal _ (div_nonneg hx ht'.le)]
    rw [hl]
    congr 1
    · congr 1
      ring
    · congr 1
      field_simp

/-- Zero lies in the interior of the exponential-integrability domain of
`PaperLib.ProbabilityTheory.besqKernel` for all parameters $\delta$, $x$, and $t$. -/
theorem zero_mem_interior_integrableExpSet_besqKernel (δ x : ℝ) (t : ℝ≥0) :
    (0 : ℝ) ∈ interior (integrableExpSet id (besqKernel δ t x)) := by
  have hc : 0 < 1 / (2 * (t : ℝ) + 1) := by positivity
  refine mem_interior.mpr ⟨Iio (1 / (2 * (t : ℝ) + 1)), ?_, isOpen_Iio, hc⟩
  intro θ hθ
  simp only [mem_Iio] at hθ
  simp only [integrableExpSet, mem_ofPred_eq, id_eq]
  apply integrable_exp_mul_besqKernel δ x t
  by_cases hθ0 : θ ≤ 0
  · have hnonpos : 2 * (t : ℝ) * θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hθ0
    linarith
  · push Not at hθ0
    have _hlt : (2 * (t : ℝ)) * θ < (2 * (t : ℝ) + 1) * θ := by nlinarith
    have hlt2 : (2 * (t : ℝ) + 1) * θ < 1 :=
      (lt_div_iff₀' (by positivity)).mp hθ
    linarith

/-- **Chapman–Kolmogorov semigroup identity** for the squared Bessel transition kernel. -/
@[simp]
theorem besqKernel_bind {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} (hx : 0 ≤ x) (s t : ℝ≥0) :
    (besqKernel δ s x).bind (besqKernel δ t) = besqKernel δ (s + t) x := by
  let _ : IsProbabilityMeasure (besqKernel δ s x) := isProbabilityMeasure_besqKernel hδ s x
  let _ : IsProbabilityMeasure (besqKernel δ (s + t) x) :=
    isProbabilityMeasure_besqKernel hδ (s + t) x
  let _ : IsProbabilityMeasure ((besqKernel δ s x).bind (besqKernel δ t)) :=
    isProbabilityMeasure_bind (measurable_besqKernel δ t).aemeasurable
      (ae_of_all _ fun y ↦ isProbabilityMeasure_besqKernel hδ t y)
  have hc : 0 < 1 / (2 * ((s + t : ℝ≥0) : ℝ) + 1) := by positivity
  have hmgf : mgf id (besqKernel δ (s + t) x) =ᶠ[𝓝 0]
      mgf id ((besqKernel δ s x).bind (besqKernel δ t)) := by
    filter_upwards [Iio_mem_nhds hc] with θ hθ
    simp only [mem_Iio, NNReal.coe_add] at hθ
    have hθ_st : 2 * ((s : ℝ) + (t : ℝ)) * θ < 1 := by
      by_cases hθ0 : θ ≤ 0
      · have hnp : 2 * ((s : ℝ) + (t : ℝ)) * θ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hθ0
        linarith
      · push Not at hθ0
        have _h1 : 2 * ((s : ℝ) + (t : ℝ)) * θ < (2 * ((s : ℝ) + (t : ℝ)) + 1) * θ := by nlinarith
        have h2 : (2 * ((s : ℝ) + (t : ℝ)) + 1) * θ < 1 :=
          (lt_div_iff₀' (by positivity)).mp hθ
        linarith
    have hθ_t : 2 * (t : ℝ) * θ < 1 := by
      by_cases hθ0 : θ ≤ 0
      · have hnp : 2 * (t : ℝ) * θ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hθ0
        linarith
      · push Not at hθ0
        have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
        nlinarith
    have h1t : 0 < 1 - 2 * (t : ℝ) * θ := by linarith
    have h1st : 0 < 1 - 2 * ((s : ℝ) + (t : ℝ)) * θ := by linarith
    let θ' : ℝ := θ / (1 - 2 * (t : ℝ) * θ)
    have h1s' : 1 - 2 * (s : ℝ) * θ' =
        (1 - 2 * ((s : ℝ) + (t : ℝ)) * θ) / (1 - 2 * (t : ℝ) * θ) := by
      dsimp only [θ']
      rw [eq_div_iff h1t.ne', sub_mul, one_mul, mul_assoc (2 * (s : ℝ)),
        div_mul_cancel₀ _ h1t.ne']
      ring
    have hθ'_s : 2 * (s : ℝ) * θ' < 1 := by
      have hpos : 0 < 1 - 2 * (s : ℝ) * θ' := by
        rw [h1s']
        exact div_pos h1st h1t
      linarith
    have hint_bind : Integrable (fun z ↦ Real.exp (θ * z))
        ((besqKernel δ s x).bind (besqKernel δ t)) := by
      rw [Measure.integrable_bind_iff (measurable_besqKernel δ t) (by fun_prop)]
      refine ⟨ae_of_all _ fun y ↦ integrable_exp_mul_besqKernel δ y t hθ_t, ?_⟩
      · have hae_norm : (fun y ↦ ∫ z, ‖Real.exp (θ * z)‖ ∂besqKernel δ t y) =ᵐ[besqKernel δ s x]
            fun y ↦ (1 - 2 * (t : ℝ) * θ) ^ (-(δ / 2)) * Real.exp (θ' * y) := by
          filter_upwards [ae_nonneg_besqKernel δ s x] with y hy
          have hnorm : (∫ z, ‖Real.exp (θ * z)‖ ∂besqKernel δ t y) =
              mgf id (besqKernel δ t y) θ := by
            simp only [mgf, id_eq, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [hnorm, mgf_id_besqKernel hδ hy t hθ_t]
          dsimp only [θ']
          congr 2
          ring
        rw [integrable_congr hae_norm]
        exact (integrable_exp_mul_besqKernel δ x s hθ'_s).const_mul _
    symm
    have hmgf_bind : mgf id ((besqKernel δ s x).bind (besqKernel δ t)) θ =
        ∫ y, ∫ z, Real.exp (θ * z) ∂besqKernel δ t y ∂besqKernel δ s x := by
      simp only [mgf, id_eq]
      exact Measure.integral_bind (measurable_besqKernel δ t).aemeasurable hint_bind
    rw [hmgf_bind]
    have hae_mgf : (fun y ↦ ∫ z, Real.exp (θ * z) ∂besqKernel δ t y) =ᵐ[besqKernel δ s x]
        fun y ↦ (1 - 2 * (t : ℝ) * θ) ^ (-(δ / 2)) * Real.exp (θ' * y) := by
      filter_upwards [ae_nonneg_besqKernel δ s x] with y hy
      have hm := mgf_id_besqKernel hδ hy t hθ_t
      simp only [mgf, id_eq] at hm
      rw [hm]
      dsimp only [θ']
      congr 2
      ring
    rw [integral_congr_ae hae_mgf, integral_const_mul]
    have hm_s := mgf_id_besqKernel hδ hx s hθ'_s
    simp only [mgf, id_eq] at hm_s
    rw [hm_s, mgf_id_besqKernel hδ hx (s + t) (by simpa [NNReal.coe_add] using hθ_st)]
    simp only [NNReal.coe_add]
    have hrpow : (1 - 2 * (t : ℝ) * θ) ^ (-(δ / 2)) * (1 - 2 * (s : ℝ) * θ') ^ (-(δ / 2)) =
        (1 - 2 * ((s : ℝ) + (t : ℝ)) * θ) ^ (-(δ / 2)) := by
      rw [← Real.mul_rpow h1t.le (by linarith)]
      congr 1
      rw [h1s', mul_div_cancel₀ _ h1t.ne']
    have hexp : x * θ' / (1 - 2 * (s : ℝ) * θ') =
        x * θ / (1 - 2 * ((s : ℝ) + (t : ℝ)) * θ) := by
      rw [h1s']
      dsimp only [θ']
      rw [← mul_div_assoc, div_div_div_cancel_right₀ h1t.ne']
    rw [← mul_assoc, hrpow, hexp]
  exact (TauCeti.Measure.ext_of_mgf
    (zero_mem_interior_integrableExpSet_besqKernel δ x (s + t)) hmgf).symm

/-- **Shiga–Watanabe additivity**: convolution of independent squared Bessel transition laws at a
common horizon $t$ adds both dimensions and starting states. -/
@[simp]
theorem besqKernel_conv {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (t : ℝ≥0) :
    besqKernel δ₁ t x₁ ∗ besqKernel δ₂ t x₂ = besqKernel (δ₁ + δ₂) t (x₁ + x₂) := by
  by_cases ht : t = 0
  · subst ht
    simp [besqKernel_zero, max_eq_left hx₁, max_eq_left hx₂, max_eq_left (add_nonneg hx₁ hx₂)]
  · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
    have ht' : (0 : ℝ) < t := hpos
    rw [besqKernel_of_pos δ₁ hpos, besqKernel_of_pos δ₂ hpos, besqKernel_of_pos (δ₁ + δ₂) hpos]
    let L : ℝ →+ ℝ := AddMonoidHom.mk' ((t : ℝ) * ·) (mul_add (t : ℝ))
    let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hδ₂ (max x₂ 0 / (t : ℝ)).toNNReal
    have hmap :
        ((noncentralChiSquaredMeasure δ₁ (max x₁ 0 / (t : ℝ)).toNNReal).map L) ∗
          ((noncentralChiSquaredMeasure δ₂ (max x₂ 0 / (t : ℝ)).toNNReal).map L) =
        (noncentralChiSquaredMeasure δ₁ (max x₁ 0 / (t : ℝ)).toNNReal ∗
          noncentralChiSquaredMeasure δ₂ (max x₂ 0 / (t : ℝ)).toNNReal).map L :=
      (Measure.map_conv_addMonoidHom L (measurable_const_mul (t : ℝ))).symm
    change ((noncentralChiSquaredMeasure δ₁ (max x₁ 0 / (t : ℝ)).toNNReal).map L) ∗
        ((noncentralChiSquaredMeasure δ₂ (max x₂ 0 / (t : ℝ)).toNNReal).map L) =
      (noncentralChiSquaredMeasure (δ₁ + δ₂) (max (x₁ + x₂) 0 / (t : ℝ)).toNNReal).map L
    rw [hmap, noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure hδ₁ hδ₂]
    have hl : (max x₁ 0 / (t : ℝ)).toNNReal + (max x₂ 0 / (t : ℝ)).toNNReal =
        (max (x₁ + x₂) 0 / (t : ℝ)).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, max_eq_left hx₁, max_eq_left hx₂, max_eq_left (add_nonneg hx₁ hx₂),
        Real.coe_toNNReal _ (div_nonneg hx₁ ht'.le),
        Real.coe_toNNReal _ (div_nonneg hx₂ ht'.le),
        Real.coe_toNNReal _ (div_nonneg (add_nonneg hx₁ hx₂) ht'.le), add_div]
    rw [hl]

end SemigroupAndAdditivity

section MomentsAndInversion

/-- Every natural power $y^n$ is integrable under `PaperLib.ProbabilityTheory.besqKernel` for all
parameters $\delta$, $x$, and $t$. -/
theorem integrable_pow_besqKernel (δ x : ℝ) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun y ↦ y ^ n) (besqKernel δ t x) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_besqKernel δ x t) n

/-- Exact first moment of `PaperLib.ProbabilityTheory.besqKernel` for $\delta \ge 0$ and
$x \ge 0$. -/
@[simp]
theorem integral_id_besqKernel {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ∫ y, y ∂besqKernel δ t x = x + δ * (t : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    rw [besqKernel_zero, max_eq_left hx, integral_dirac]
    simp
  · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
    have ht' : (0 : ℝ) < t := hpos
    rw [besqKernel_of_pos δ hpos,
      integral_map (measurable_const_mul (t : ℝ)).aemeasurable (by fun_prop),
      integral_const_mul, integral_id_noncentralChiSquaredMeasure hδ]
    have hl : (((max x 0 / (t : ℝ)).toNNReal : ℝ≥0) : ℝ) = x / (t : ℝ) := by
      rw [max_eq_left hx, Real.coe_toNNReal _ (div_nonneg hx ht'.le)]
    rw [hl]
    field_simp
    ring

/-- Exact second raw moment of `PaperLib.ProbabilityTheory.besqKernel` for $\delta \ge 0$ and
$x \ge 0$. -/
@[simp]
theorem integral_sq_besqKernel {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ∫ y, y ^ 2 ∂besqKernel δ t x =
      x ^ 2 + 2 * (δ + 2) * x * (t : ℝ) + δ * (δ + 2) * (t : ℝ) ^ 2 := by
  by_cases ht : t = 0
  · subst ht
    rw [besqKernel_zero, max_eq_left hx, integral_dirac]
    simp
  · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
    have ht' : (0 : ℝ) < t := hpos
    set l : ℝ≥0 := (max x 0 / (t : ℝ)).toNNReal
    let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hδ l
    have hmem : MemLp id 2 (noncentralChiSquaredMeasure δ l) :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
        (integrable_pow_noncentralChiSquaredMeasure δ l 2)
    have hvar := variance_id_noncentralChiSquaredMeasure hδ l
    rw [variance_eq_sub hmem] at hvar
    simp only [Pi.pow_apply, id_eq] at hvar
    have hsq_nc : ∫ z, z ^ 2 ∂noncentralChiSquaredMeasure δ l =
        2 * (δ + 2 * (l : ℝ)) + (δ + (l : ℝ)) ^ 2 := by
      rw [integral_id_noncentralChiSquaredMeasure hδ] at hvar
      linarith
    rw [besqKernel_of_pos δ hpos,
      integral_map (measurable_const_mul (t : ℝ)).aemeasurable (by fun_prop)]
    have hpull : (∫ z, ((t : ℝ) * z) ^ 2 ∂noncentralChiSquaredMeasure δ l) =
        (t : ℝ) ^ 2 * ∫ z, z ^ 2 ∂noncentralChiSquaredMeasure δ l := by
      simp_rw [mul_pow]
      exact integral_const_mul _ _
    have hl : (l : ℝ) = x / (t : ℝ) := by
      simp [l, max_eq_left hx, Real.coe_toNNReal _ (div_nonneg hx ht'.le)]
    rw [hpull, hsq_nc, hl]
    field_simp
    ring

private lemma hasDerivAt_const_div_one_sub_pow (C c : ℝ) (n : ℕ) {θ : ℝ}
    (hb : 1 - 2 * c * θ ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ C / (1 - 2 * c * u) ^ n)
      ((2 * (n : ℝ) * c * C) / (1 - 2 * c * θ) ^ (n + 1)) θ := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - 2 * c * u) (-2 * c) θ := by
    simpa [neg_mul] using ((hasDerivAt_id θ).const_mul (2 * c)).const_sub 1
  have hpow : HasDerivAt (fun u : ℝ ↦ (1 - 2 * c * u) ^ n)
      ((n : ℝ) * (1 - 2 * c * θ) ^ (n - 1) * (-2 * c)) θ := hd.pow n
  have hdiv := (hasDerivAt_const θ C).div hpow (pow_ne_zero n hb)
  convert hdiv using 1
  cases n with
  | zero =>
    simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have _hpow_m : (1 - 2 * c * θ) ^ m ≠ 0 := pow_ne_zero m hb
    have hpow_m1 : (1 - 2 * c * θ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hb
    rw [eq_div_iff (pow_ne_zero 2 hpow_m1)]
    have hnum : (2 * ((m + 1 : ℕ) : ℝ) * c * C) / (1 - 2 * c * θ) ^ (m + 2) *
        ((1 - 2 * c * θ) ^ (m + 1)) ^ 2 =
        2 * ((m + 1 : ℕ) : ℝ) * c * C * (1 - 2 * c * θ) ^ m := by
      have hexp : ((1 - 2 * c * θ) ^ (m + 1)) ^ 2 =
          (1 - 2 * c * θ) ^ m * (1 - 2 * c * θ) ^ (m + 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [hexp, div_mul_eq_mul_div, ← mul_assoc,
        mul_div_cancel_right₀ _ (pow_ne_zero (m + 2) hb)]
    rw [hnum]
    ring

private lemma hasDerivAt_shifted_cgf_besqKernel (δ x : ℝ) (t : ℝ≥0) {θ : ℝ}
    (hθ : 2 * (t : ℝ) * θ < 1) :
    HasDerivAt
      (fun u : ℝ ↦ -(δ / 2) * Real.log (1 - 2 * (t : ℝ) * u) +
        x * u / (1 - 2 * (t : ℝ) * u) - u * x)
      (δ * (t : ℝ) / (1 - 2 * (t : ℝ) * θ) +
        x / (1 - 2 * (t : ℝ) * θ) ^ 2 - x) θ := by
  have hb : 1 - 2 * (t : ℝ) * θ ≠ 0 := ne_of_gt (by linarith)
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - 2 * (t : ℝ) * u) (-2 * (t : ℝ)) θ := by
    simpa [neg_mul] using ((hasDerivAt_id θ).const_mul (2 * (t : ℝ))).const_sub 1
  have h1 : HasDerivAt (fun u : ℝ ↦ -(δ / 2) * Real.log (1 - 2 * (t : ℝ) * u))
      (δ * (t : ℝ) / (1 - 2 * (t : ℝ) * θ)) θ := by
    convert (hd.log hb).const_mul (-(δ / 2)) using 1
    field_simp [hb]
  have h2 : HasDerivAt (fun u : ℝ ↦ x * u / (1 - 2 * (t : ℝ) * u))
      (x / (1 - 2 * (t : ℝ) * θ) ^ 2) θ := by
    have hq := ((hasDerivAt_id θ).const_mul x).div hd hb
    convert hq using 1
    · ext u
      simp
    · simp only [id_eq]
      field_simp [hb]
      ring
  have h3 : HasDerivAt (fun u : ℝ ↦ u * x) x θ := by
    simpa using (hasDerivAt_id θ).mul_const x
  exact (h1.add h2).sub h3

private lemma hasDerivAt_cumulant_step1 (δ x c : ℝ) {θ : ℝ} (hb : 1 - 2 * c * θ ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦ δ * c / (1 - 2 * c * u) + x / (1 - 2 * c * u) ^ 2 - x)
      (2 * δ * c ^ 2 / (1 - 2 * c * θ) ^ 2 + 4 * x * c / (1 - 2 * c * θ) ^ 3) θ := by
  have h1 := hasDerivAt_const_div_one_sub_pow (δ * c) c 1 hb
  have h2 := hasDerivAt_const_div_one_sub_pow x c 2 hb
  simp only [pow_one] at h1
  convert (h1.add h2).sub_const x using 1
  push_cast
  ring

private lemma hasDerivAt_cumulant_step2 (δ x c : ℝ) {θ : ℝ} (hb : 1 - 2 * c * θ ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦ 2 * δ * c ^ 2 / (1 - 2 * c * u) ^ 2 + 4 * x * c / (1 - 2 * c * u) ^ 3)
      (8 * δ * c ^ 3 / (1 - 2 * c * θ) ^ 3 + 24 * x * c ^ 2 / (1 - 2 * c * θ) ^ 4) θ := by
  have h1 := hasDerivAt_const_div_one_sub_pow (2 * δ * c ^ 2) c 2 hb
  have h2 := hasDerivAt_const_div_one_sub_pow (4 * x * c) c 3 hb
  convert h1.add h2 using 1
  push_cast
  ring

private lemma hasDerivAt_cumulant_step3 (δ x c : ℝ) {θ : ℝ} (hb : 1 - 2 * c * θ ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦ 8 * δ * c ^ 3 / (1 - 2 * c * u) ^ 3 + 24 * x * c ^ 2 / (1 - 2 * c * u) ^ 4)
      (48 * δ * c ^ 4 / (1 - 2 * c * θ) ^ 4 + 192 * x * c ^ 3 / (1 - 2 * c * θ) ^ 5) θ := by
  have h1 := hasDerivAt_const_div_one_sub_pow (8 * δ * c ^ 3) c 3 hb
  have h2 := hasDerivAt_const_div_one_sub_pow (24 * x * c ^ 2) c 4 hb
  convert h1.add h2 using 1
  push_cast
  ring

/-- Exact fourth increment moment of `PaperLib.ProbabilityTheory.besqKernel` for $\delta \ge 0$ and
$x \ge 0$. -/
theorem integral_sub_pow_four_besqKernel {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ∫ y, (y - x) ^ 4 ∂besqKernel δ t x =
      (48 * x ^ 2 + 24 * (δ + 2) * (δ + 4) * x * (t : ℝ) +
        δ * (δ + 2) * (δ + 4) * (δ + 6) * (t : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
  let μ : Measure ℝ := besqKernel δ t x
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_besqKernel hδ t x
  let Z : ℝ → ℝ := fun y ↦ y - x
  have hc : 0 < 1 / (2 * (t : ℝ) + 1) := by positivity
  have h0Z : (0 : ℝ) ∈ interior (integrableExpSet Z μ) := by
    refine mem_interior.mpr ⟨Iio (1 / (2 * (t : ℝ) + 1)), ?_, isOpen_Iio, hc⟩
    intro θ hθ
    simp only [mem_Iio] at hθ
    simp only [integrableExpSet, mem_ofPred_eq, Z]
    have hθ_t : 2 * (t : ℝ) * θ < 1 := by
      by_cases hθ0 : θ ≤ 0
      · have hnp : 2 * (t : ℝ) * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hθ0
        linarith
      · push Not at hθ0
        have hlt2 : (2 * (t : ℝ) + 1) * θ < 1 := (lt_div_iff₀' (by positivity)).mp hθ
        nlinarith
    have hrew : (fun y ↦ Real.exp (θ * (y - x))) =
        fun y ↦ Real.exp (-(θ * x)) * Real.exp (θ * y) := by
      funext y
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrew]
    exact (integrable_exp_mul_besqKernel δ x t hθ_t).const_mul _
  have hmom4 : ∫ y, (y - x) ^ 4 ∂μ = iteratedDeriv 4 (mgf Z μ) 0 := by
    simpa only [Pi.pow_apply, Z] using (iteratedDeriv_mgf_zero h0Z 4).symm
  let g : ℝ → ℝ := fun u ↦
    -(δ / 2) * Real.log (1 - 2 * (t : ℝ) * u) + x * u / (1 - 2 * (t : ℝ) * u) - u * x
  let g₁ : ℝ → ℝ := fun u ↦
    δ * (t : ℝ) / (1 - 2 * (t : ℝ) * u) + x / (1 - 2 * (t : ℝ) * u) ^ 2 - x
  let g₂ : ℝ → ℝ := fun u ↦
    2 * δ * (t : ℝ) ^ 2 / (1 - 2 * (t : ℝ) * u) ^ 2 +
      4 * x * (t : ℝ) / (1 - 2 * (t : ℝ) * u) ^ 3
  let g₃ : ℝ → ℝ := fun u ↦
    8 * δ * (t : ℝ) ^ 3 / (1 - 2 * (t : ℝ) * u) ^ 3 +
      24 * x * (t : ℝ) ^ 2 / (1 - 2 * (t : ℝ) * u) ^ 4
  let g₄ : ℝ → ℝ := fun u ↦
    48 * δ * (t : ℝ) ^ 4 / (1 - 2 * (t : ℝ) * u) ^ 4 +
      192 * x * (t : ℝ) ^ 3 / (1 - 2 * (t : ℝ) * u) ^ 5
  let M : ℝ → ℝ := fun u ↦ Real.exp (g u)
  have hU_open : IsOpen (Iio (1 / (2 * (t : ℝ) + 1))) := isOpen_Iio
  have hθ_lt : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)), 2 * (t : ℝ) * u < 1 := by
    intro u hu
    simp only [mem_Iio] at hu
    by_cases hu0 : u ≤ 0
    · have hnp : 2 * (t : ℝ) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hu0
      linarith
    · push Not at hu0
      have hlt2 : (2 * (t : ℝ) + 1) * u < 1 := (lt_div_iff₀' (by positivity)).mp hu
      nlinarith
  have hM_eq : mgf Z μ =ᶠ[𝓝 0] M := by
    filter_upwards [hU_open.mem_nhds hc] with u hu
    have hu_lt := hθ_lt u hu
    have hb : 0 < 1 - 2 * (t : ℝ) * u := by linarith
    have hshift : mgf Z μ u = mgf id μ u * Real.exp (-(u * x)) := by
      have hz : Z = fun y ↦ id y + (-x) := by
        funext y
        simp [Z, sub_eq_add_neg]
      rw [hz, mgf_add_const, mul_neg]
    rw [hshift, mgf_id_besqKernel hδ hx t hu_lt]
    dsimp only [M, g]
    rw [Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hdM₁ : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)),
      HasDerivAt M (M u * g₁ u) u := fun u hu ↦ by
    simpa only [M] using (hasDerivAt_shifted_cgf_besqKernel δ x t (hθ_lt u hu)).exp
  have hd_g₁ : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)), HasDerivAt g₁ (g₂ u) u := fun u hu ↦ by
    have hb : 1 - 2 * (t : ℝ) * u ≠ 0 := ne_of_gt (by linarith [hθ_lt u hu])
    exact hasDerivAt_cumulant_step1 δ x (t : ℝ) hb
  have hd_g₂ : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)), HasDerivAt g₂ (g₃ u) u := fun u hu ↦ by
    have hb : 1 - 2 * (t : ℝ) * u ≠ 0 := ne_of_gt (by linarith [hθ_lt u hu])
    exact hasDerivAt_cumulant_step2 δ x (t : ℝ) hb
  have hd_g₃ : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)), HasDerivAt g₃ (g₄ u) u := fun u hu ↦ by
    have hb : 1 - 2 * (t : ℝ) * u ≠ 0 := ne_of_gt (by linarith [hθ_lt u hu])
    exact hasDerivAt_cumulant_step3 δ x (t : ℝ) hb
  let P₁ : ℝ → ℝ := fun u ↦ g₁ u
  let P₂ : ℝ → ℝ := fun u ↦ g₁ u ^ 2 + g₂ u
  let P₃ : ℝ → ℝ := fun u ↦ g₁ u ^ 3 + 3 * g₁ u * g₂ u + g₃ u
  let P₄ : ℝ → ℝ := fun u ↦
    g₁ u ^ 4 + 6 * g₁ u ^ 2 * g₂ u + 3 * g₂ u ^ 2 + 4 * g₁ u * g₃ u + g₄ u
  have hdP₁ : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)), HasDerivAt P₁ (P₂ u - g₁ u * P₁ u) u := by
    intro u hu
    convert hd_g₁ u hu using 1
    dsimp only [P₁, P₂]
    ring
  have hdP₂ : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)), HasDerivAt P₂ (P₃ u - g₁ u * P₂ u) u := by
    intro u hu
    convert ((hd_g₁ u hu).pow 2).add (hd_g₂ u hu) using 1
    dsimp only [P₂, P₃]
    ring
  have hdP₃ : ∀ u ∈ Iio (1 / (2 * (t : ℝ) + 1)), HasDerivAt P₃ (P₄ u - g₁ u * P₃ u) u := by
    intro u hu
    have hprod := (((hd_g₁ u hu).const_mul 3).mul (hd_g₂ u hu))
    convert (((hd_g₁ u hu).pow 3).add hprod).add (hd_g₃ u hu) using 1
    dsimp only [P₃, P₄]
    ring
  have hd1 : deriv M =ᶠ[𝓝 0] fun u ↦ M u * P₁ u := by
    filter_upwards [hU_open.mem_nhds hc] with u hu using (hdM₁ u hu).deriv
  have hd2 : deriv (deriv M) =ᶠ[𝓝 0] fun u ↦ M u * P₂ u := by
    have hloc : ∀ᶠ u in 𝓝 0, deriv M u = M u * P₁ u := hd1
    filter_upwards [hU_open.mem_nhds hc, eventually_eventually_nhds.mpr hloc] with u hu hnhd
    rw [EventuallyEq.deriv_eq hnhd]
    refine HasDerivAt.deriv ?_
    convert (hdM₁ u hu).mul (hdP₁ u hu) using 1
    ring
  have hd3 : deriv (deriv (deriv M)) =ᶠ[𝓝 0] fun u ↦ M u * P₃ u := by
    have hloc : ∀ᶠ u in 𝓝 0, deriv (deriv M) u = M u * P₂ u := hd2
    filter_upwards [hU_open.mem_nhds hc, eventually_eventually_nhds.mpr hloc] with u hu hnhd
    rw [EventuallyEq.deriv_eq hnhd]
    refine HasDerivAt.deriv ?_
    convert (hdM₁ u hu).mul (hdP₂ u hu) using 1
    ring
  have hd4_at_zero : deriv (deriv (deriv (deriv M))) 0 = M 0 * P₄ 0 := by
    rw [EventuallyEq.deriv_eq hd3]
    refine HasDerivAt.deriv ?_
    convert (hdM₁ 0 hc).mul (hdP₃ 0 hc) using 1
    ring
  have hiter4 : iteratedDeriv 4 (mgf Z μ) 0 = M 0 * P₄ 0 := by
    rw [hM_eq.iteratedDeriv_eq 4]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact hd4_at_zero
  rw [hmom4, hiter4]
  have hM0 : M 0 = 1 := by simp [M, g]
  have hg10 : g₁ 0 = δ * (t : ℝ) := by simp [g₁]
  have hg20 : g₂ 0 = 2 * δ * (t : ℝ) ^ 2 + 4 * x * (t : ℝ) := by simp [g₂]
  have hg30 : g₃ 0 = 8 * δ * (t : ℝ) ^ 3 + 24 * x * (t : ℝ) ^ 2 := by simp [g₃]
  have hg40 : g₄ 0 = 48 * δ * (t : ℝ) ^ 4 + 192 * x * (t : ℝ) ^ 3 := by simp [g₄]
  dsimp only [P₄]
  rw [hM0, hg10, hg20, hg30, hg40]
  ring

/-- Polynomial upper bound on the fourth increment moment of `PaperLib.ProbabilityTheory.besqKernel`
suitable for Kolmogorov–Chentsov continuity estimates. -/
theorem integral_sub_pow_four_besqKernel_le {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ∫ y, (y - x) ^ 4 ∂besqKernel δ t x ≤
      (48 * x ^ 2 + 24 * (δ + 4) ^ 2 * x * (t : ℝ) + (δ + 6) ^ 4 * (t : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
  rw [integral_sub_pow_four_besqKernel hδ hx t]
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have _hmid : (δ + 2) * (δ + 4) ≤ (δ + 4) ^ 2 := by nlinarith
  have htail : δ * (δ + 2) * (δ + 4) * (δ + 6) ≤ (δ + 6) ^ 4 := by
    have h1 : δ ≤ δ + 6 := by linarith
    have h2 : δ + 2 ≤ δ + 6 := by linarith
    have h3 : δ + 4 ≤ δ + 6 := by linarith
    have hd2 : 0 ≤ δ + 2 := by linarith
    have hd4 : 0 ≤ δ + 4 := by linarith
    have hd6 : 0 ≤ δ + 6 := by linarith
    have hp1 : δ * (δ + 2) ≤ (δ + 6) * (δ + 6) := mul_le_mul h1 h2 hd2 hd6
    have hp2 : δ * (δ + 2) * (δ + 4) ≤ (δ + 6) * (δ + 6) * (δ + 6) :=
      mul_le_mul hp1 h3 hd4 (mul_nonneg hd6 hd6)
    calc
      δ * (δ + 2) * (δ + 4) * (δ + 6)
          ≤ (δ + 6) * (δ + 6) * (δ + 6) * (δ + 6) := mul_le_mul_of_nonneg_right hp2 hd6
      _ = (δ + 6) ^ 4 := by ring
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hxt : 0 ≤ x * (t : ℝ) := mul_nonneg hx ht0
  have h1 : 24 * (δ + 2) * (δ + 4) * x * (t : ℝ) ≤ 24 * (δ + 4) ^ 2 * x * (t : ℝ) := by
    nlinarith
  have h2 : δ * (δ + 2) * (δ + 4) * (δ + 6) * (t : ℝ) ^ 2 ≤ (δ + 6) ^ 4 * (t : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right htail (sq_nonneg _)
  linarith

/-- **Single-step projective time-inversion density identity** for the squared Bessel diffusion.
Under the projective map $u(s) = t_0^2 / s - t_0$ and spatial rescaling
$q_i = (t_0 / s_i)^2 y_i$ for $0 < s_1 < s_2 \le t_0$, the reverse-time transition density across
$\Delta u = t_0^2 (s_2 - s_1) / (s_1 s_2)$ times the Jacobian $(t_0 / s_1)^2$ equals the
forward transition density across $s_2 - s_1$ times the Doob $h$-transform ratio. -/
theorem besqDensity_projective_step {δ : ℝ} (hδ : 0 < δ) {s₁ s₂ t₀ : ℝ≥0}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ ≤ t₀) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    let Δu : ℝ≥0 :=
      ⟨((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ))) / ((s₁ : ℝ) * (s₂ : ℝ)), by
        have hsub : 0 < (s₂ : ℝ) - (s₁ : ℝ) := sub_pos.mpr hs₁₂
        have hs₂' : (0 : ℝ) < s₂ := hs₁.trans hs₁₂
        exact div_nonneg (mul_nonneg (sq_nonneg _) hsub.le)
          (mul_nonneg (NNReal.coe_nonneg _) hs₂'.le)⟩
    let q₁ : ℝ := ((t₀ : ℝ) / (s₁ : ℝ)) ^ 2 * y₁
    let q₂ : ℝ := ((t₀ : ℝ) / (s₂ : ℝ)) ^ 2 * y₂
    besqDensity δ Δu q₂ q₁ * ((t₀ : ℝ) / (s₁ : ℝ)) ^ 2 =
      besqDensity δ (s₂ - s₁) y₁ y₂ *
        ((y₁ ^ (δ / 2 - 1) * (s₁ : ℝ) ^ (-(δ / 2)) * Real.exp (-y₁ / (2 * (s₁ : ℝ)))) /
          (y₂ ^ (δ / 2 - 1) * (s₂ : ℝ) ^ (-(δ / 2)) * Real.exp (-y₂ / (2 * (s₂ : ℝ))))) := by
  intro Δu q₁ q₂
  have hs₁_pos : (0 : ℝ) < s₁ := hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := hs₁.trans hs₁₂
  have ht₀_pos : (0 : ℝ) < t₀ := hs₂_pos.trans_le hs₂
  have hsub_nn : 0 < s₂ - s₁ := tsub_pos_of_lt hs₁₂
  have hsub_coe : ((s₂ - s₁ : ℝ≥0) : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := NNReal.coe_sub hs₁₂.le
  have hsub_pos : 0 < (s₂ : ℝ) - (s₁ : ℝ) := sub_pos.mpr hs₁₂
  have hΔu_coe : (Δu : ℝ) = ((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ))) / ((s₁ : ℝ) * (s₂ : ℝ)) := rfl
  have hΔu_pos_real : (0 : ℝ) < Δu := by
    rw [hΔu_coe]
    positivity
  have hΔu_pos : 0 < Δu := hΔu_pos_real
  have hq₁_pos : 0 < q₁ := by
    dsimp only [q₁]
    positivity
  have hq₂_pos : 0 < q₂ := by
    dsimp only [q₂]
    positivity
  rw [besqDensity_eq_besselI hδ.le hΔu_pos hq₂_pos hq₁_pos,
    besqDensity_eq_besselI hδ.le hsub_nn hy₁ hy₂, hsub_coe, hΔu_coe]
  have hbessel_arg : Real.sqrt (q₂ * q₁) / (((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ))) /
      ((s₁ : ℝ) * (s₂ : ℝ))) = Real.sqrt (y₁ * y₂) / ((s₂ : ℝ) - (s₁ : ℝ)) := by
    have hprod : q₂ * q₁ = ((t₀ : ℝ) ^ 2 / ((s₁ : ℝ) * (s₂ : ℝ))) ^ 2 * (y₁ * y₂) := by
      dsimp only [q₁, q₂]
      field_simp
    have hfac_nonneg : 0 ≤ (t₀ : ℝ) ^ 2 / ((s₁ : ℝ) * (s₂ : ℝ)) := by positivity
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nonneg]
    field_simp
  rw [hbessel_arg]
  have hratio_q : q₁ / q₂ = ((s₂ : ℝ) / (s₁ : ℝ)) ^ 2 * (y₁ / y₂) := by
    dsimp only [q₁, q₂]
    field_simp
  have hrpow_q : (q₁ / q₂) ^ (δ / 4 - 1 / 2) =
      ((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2 - 1) * (y₁ / y₂) ^ (δ / 4 - 1 / 2) := by
    rw [hratio_q, Real.mul_rpow (sq_nonneg _) (div_pos hy₁ hy₂).le,
      ← Real.rpow_natCast ((s₂ : ℝ) / (s₁ : ℝ)) 2,
      ← Real.rpow_mul (div_pos hs₂_pos hs₁_pos).le]
    congr 2
    norm_num
    ring
  rw [hrpow_q]
  have hexp_lhs : -(q₂ + q₁) /
      (2 * (((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ))) / ((s₁ : ℝ) * (s₂ : ℝ)))) =
      -(y₁ + y₂) / (2 * ((s₂ : ℝ) - (s₁ : ℝ))) +
        (-y₁ / (2 * (s₁ : ℝ))) - (-y₂ / (2 * (s₂ : ℝ))) := by
    dsimp only [q₁, q₂]
    field_simp
    ring
  rw [hexp_lhs, Real.exp_sub, Real.exp_add]
  have hy_rpow : (y₁ / y₂) ^ (δ / 4 - 1 / 2) =
      (y₂ / y₁) ^ (δ / 4 - 1 / 2) * (y₁ ^ (δ / 2 - 1) / y₂ ^ (δ / 2 - 1)) := by
    have h1 : y₁ ^ (δ / 2 - 1) / y₂ ^ (δ / 2 - 1) = (y₁ / y₂) ^ (δ / 2 - 1) :=
      (Real.div_rpow hy₁.le hy₂.le _).symm
    have h2 : (y₂ / y₁) ^ (δ / 4 - 1 / 2) = (y₁ / y₂) ^ (-(δ / 4 - 1 / 2)) := by
      rw [← inv_div, Real.inv_rpow (div_pos hy₁ hy₂).le, ← Real.rpow_neg (div_pos hy₁ hy₂).le]
    rw [h1, h2, ← Real.rpow_add (div_pos hy₁ hy₂)]
    congr 1
    ring
  have hs_rpow : (1 / (2 * (((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ))) / ((s₁ : ℝ) * (s₂ : ℝ))))) *
      ((t₀ : ℝ) / (s₁ : ℝ)) ^ 2 * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2 - 1) =
      (1 / (2 * ((s₂ : ℝ) - (s₁ : ℝ)))) *
        ((s₁ : ℝ) ^ (-(δ / 2)) / (s₂ : ℝ) ^ (-(δ / 2))) := by
    have hcancel : (1 / (2 * (((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ))) / ((s₁ : ℝ) * (s₂ : ℝ))))) *
        ((t₀ : ℝ) / (s₁ : ℝ)) ^ 2 =
        (1 / (2 * ((s₂ : ℝ) - (s₁ : ℝ)))) * ((s₂ : ℝ) / (s₁ : ℝ)) := by
      field_simp
    rw [hcancel, mul_assoc]
    congr 1
    have hs_div : (s₂ : ℝ) / (s₁ : ℝ) * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2 - 1) =
        ((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2) := by
      have h1 : ((s₂ : ℝ) / (s₁ : ℝ)) ^ (1 : ℝ) * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2 - 1) =
          ((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2) := by
        rw [← Real.rpow_add (div_pos hs₂_pos hs₁_pos)]
        congr 1
        ring
      rwa [Real.rpow_one] at h1
    rw [hs_div, Real.div_rpow hs₂_pos.le hs₁_pos.le, Real.rpow_neg hs₁_pos.le,
      Real.rpow_neg hs₂_pos.le]
    field_simp
  rw [hy_rpow]
  set B := Real.besselI (δ / 2 - 1) (Real.sqrt (y₁ * y₂) / ((s₂ : ℝ) - (s₁ : ℝ)))
  set E₀ := Real.exp (-(y₁ + y₂) / (2 * ((s₂ : ℝ) - (s₁ : ℝ))))
  set E₁ := Real.exp (-y₁ / (2 * (s₁ : ℝ)))
  set E₂ := Real.exp (-y₂ / (2 * (s₂ : ℝ)))
  have hRearr :
      1 / (2 * ((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ)) / ((s₁ : ℝ) * (s₂ : ℝ)))) *
        (E₀ * E₁ / E₂) *
        (((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2 - 1) *
          ((y₂ / y₁) ^ (δ / 4 - 1 / 2) * (y₁ ^ (δ / 2 - 1) / y₂ ^ (δ / 2 - 1)))) *
        B * ((t₀ : ℝ) / (s₁ : ℝ)) ^ 2 =
      ((1 / (2 * (((t₀ : ℝ) ^ 2 * ((s₂ : ℝ) - (s₁ : ℝ))) / ((s₁ : ℝ) * (s₂ : ℝ))))) *
        ((t₀ : ℝ) / (s₁ : ℝ)) ^ 2 * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (δ / 2 - 1)) *
        (E₀ * (E₁ / E₂) * (y₂ / y₁) ^ (δ / 4 - 1 / 2) *
          (y₁ ^ (δ / 2 - 1) / y₂ ^ (δ / 2 - 1)) * B) := by ring
  rw [hRearr, hs_rpow]
  have hy₂_pow_ne : y₂ ^ (δ / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hy₂ _).ne'
  have hs₂_pow_ne : (s₂ : ℝ) ^ (-(δ / 2)) ≠ 0 := (Real.rpow_pos_of_pos hs₂_pos _).ne'
  have hE₂_ne : E₂ ≠ 0 := Real.exp_ne_zero _
  field_simp [hy₂_pow_ne, hs₂_pow_ne, hE₂_ne]

/-- Integrability of the exponential martingale profile
$y \mapsto (w + a)^{-\delta / 2} \exp(y / (2(w + a)))$ under
`PaperLib.ProbabilityTheory.besqKernel` across step $w - v$ for $a > 0$ and $v \le w$. -/
theorem integrable_besqMartingale_besqKernel (δ : ℝ) {a : ℝ} (ha : 0 < a)
    (x : ℝ) {v w : ℝ≥0} (hvw : v ≤ w) :
    Integrable (fun y ↦ ((w : ℝ) + a) ^ (-(δ / 2)) * Real.exp (y / (2 * ((w : ℝ) + a))))
      (besqKernel δ (w - v) x) := by
  have _hwa : 0 < (w : ℝ) + a := by positivity
  have hθ : 2 * ((w - v : ℝ≥0) : ℝ) * (1 / (2 * ((w : ℝ) + a))) < 1 := by
    rw [NNReal.coe_sub hvw]
    rw [mul_one_div, div_lt_one (by positivity)]
    have hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
    linarith
  have hfun : (fun y : ℝ ↦ ((w : ℝ) + a) ^ (-(δ / 2)) * Real.exp (y / (2 * ((w : ℝ) + a)))) =
      fun y ↦ ((w : ℝ) + a) ^ (-(δ / 2)) * Real.exp ((1 / (2 * ((w : ℝ) + a))) * y) := by
    funext y
    congr 2
    ring
  rw [hfun]
  exact (integrable_exp_mul_besqKernel δ x (w - v) hθ).const_mul _

/-- **Exponential martingale kernel invariance**: integrating the space-time profile
$(w + a)^{-\delta / 2} \exp(y / (2(w + a)))$ against `PaperLib.ProbabilityTheory.besqKernel`
over horizon $w - v$ ($v \le w$, $a > 0$) reproduces $(v + a)^{-\delta / 2} \exp(x / (2(v + a)))$.
-/
theorem integral_besqMartingale_besqKernel {δ : ℝ} (hδ : 0 ≤ δ) {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 0 ≤ x) {v w : ℝ≥0} (hvw : v ≤ w) :
    ∫ y, ((w : ℝ) + a) ^ (-(δ / 2)) * Real.exp (y / (2 * ((w : ℝ) + a)))
      ∂besqKernel δ (w - v) x =
      ((v : ℝ) + a) ^ (-(δ / 2)) * Real.exp (x / (2 * ((v : ℝ) + a))) := by
  have hwa : 0 < (w : ℝ) + a := by positivity
  have hva : 0 < (v : ℝ) + a := by positivity
  let θ : ℝ := 1 / (2 * ((w : ℝ) + a))
  have hθ : 2 * ((w - v : ℝ≥0) : ℝ) * θ < 1 := by
    dsimp only [θ]
    rw [NNReal.coe_sub hvw, mul_one_div, div_lt_one (by positivity)]
    have _hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
    linarith
  have hfun : (fun y : ℝ ↦ ((w : ℝ) + a) ^ (-(δ / 2)) * Real.exp (y / (2 * ((w : ℝ) + a)))) =
      fun y ↦ ((w : ℝ) + a) ^ (-(δ / 2)) * Real.exp (θ * y) := by
    funext y
    dsimp only [θ]
    congr 2
    ring
  rw [hfun, integral_const_mul]
  have hmgf := mgf_id_besqKernel hδ hx (w - v) hθ
  simp only [mgf, id_eq] at hmgf
  rw [hmgf, NNReal.coe_sub hvw]
  have hbase : 1 - 2 * ((w : ℝ) - (v : ℝ)) * θ = ((v : ℝ) + a) / ((w : ℝ) + a) := by
    dsimp only [θ]
    field_simp
    ring
  have hrpow : ((w : ℝ) + a) ^ (-(δ / 2)) * (((v : ℝ) + a) / ((w : ℝ) + a)) ^ (-(δ / 2)) =
      ((v : ℝ) + a) ^ (-(δ / 2)) := by
    rw [← Real.mul_rpow hwa.le (div_pos hva hwa).le, mul_div_cancel₀ _ hwa.ne']
  have hexp : x * θ / (((v : ℝ) + a) / ((w : ℝ) + a)) = x / (2 * ((v : ℝ) + a)) := by
    dsimp only [θ]
    field_simp
  rw [hbase, ← mul_assoc, hrpow, hexp]

/-- Concrete witness for $\delta = 3 / 2$, horizon $t = 1$, and starting point $x = 1$:
convolving two independent $\mathrm{BESQ}^{3/2}$ transition kernels produces the three-dimensional
$\mathrm{BESQ}^3$ kernel starting at $2$ with mean $5$. -/
theorem besqKernel_conv_three_halves_example :
    besqKernel (3 / 2) 1 1 ∗ besqKernel (3 / 2) 1 1 = besqKernel 3 1 2 ∧
      (∫ y, y ∂besqKernel (3 / 2) 1 1) = 5 / 2 ∧
      (∫ y, y ∂besqKernel 3 1 2) = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · convert besqKernel_conv (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) 1 using 2 <;> norm_num
  · rw [integral_id_besqKernel (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_id_besqKernel (by norm_num) (by norm_num)]
    norm_num

end MomentsAndInversion

end PaperLib.ProbabilityTheory
