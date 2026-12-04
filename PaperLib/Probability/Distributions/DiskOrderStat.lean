module

public import PaperLib.Probability.ExtremeValue.PoissonOrderStat
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Poisson.Tail

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.Radius

/-!
# Disk Radial Order Statistics and Capped Poisson Group-Size Laws

This module develops the exact distribution and moment theory for radial distances of independent
uniform points in a two-dimensional Euclidean disk together with capped Poisson group-size laws:

1. **Uniform disk radial distance law**: `ProbabilityTheory.diskRadialPDFReal` and
   `ProbabilityTheory.diskRadialMeasure`, with density `2 * x / D ^ 2` on `(0, D]`, closed-form
   cumulative distribution function `x ^ 2 / D ^ 2` on `[0, D]`, Lebesgue PDF existence, and
   identification as the pushforward of normalized Lebesgue measure on
   `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D` under `‖·‖`.
2. **`k`-th nearest radial distance order statistics**: `ProbabilityTheory.orderStatPDFReal`,
   binomial-tail cumulative distribution formula
   `ProbabilityTheory.cdf_kthSmallestDist_diskRadial`, exact density law
   `ProbabilityTheory.hasLaw_kthSmallestDist_diskRadial`, and alternating binomial expectation
   expansion `ProbabilityTheory.integral_kthSmallestDist_diskRadial_eq_sum`.
3. **Capped Poisson group-size law**: `ProbabilityTheory.cappedPoissonMeasure`, singleton
   probability masses below, at, and above the cap `Q`, upper-tail probabilities, and exact
   expectation expansion.
4. **Concrete positive and sharpness witnesses**: exact radial expectations for `(K, k) = (3, 1)`
   and `(3, 2)`, normalization check for `Q = 3`, and boundary sharpness witnesses.

## Main declarations

- `ProbabilityTheory.diskRadialPDFReal`, `ProbabilityTheory.diskRadialPDFReal_def`,
  `ProbabilityTheory.diskRadialMeasure`, `ProbabilityTheory.diskRadialMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_diskRadialMeasure`,
  `ProbabilityTheory.cdf_diskRadialMeasure_of_mem_Icc`,
  `ProbabilityTheory.hasPDF_diskRadialMeasure`,
  `ProbabilityTheory.map_norm_uniformClosedBall_eq_diskRadialMeasure`.
- `ProbabilityTheory.orderStatPDFReal`, `ProbabilityTheory.orderStatPDFReal_def`,
  `ProbabilityTheory.cdf_kthSmallestDist_diskRadial`,
  `ProbabilityTheory.hasLaw_kthSmallestDist_diskRadial`,
  `ProbabilityTheory.integral_kthSmallestDist_diskRadial`,
  `ProbabilityTheory.integral_kthSmallestDist_diskRadial_eq_sum`.
- `ProbabilityTheory.cappedPoissonMeasure`, `ProbabilityTheory.cappedPoissonMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_cappedPoissonMeasure`,
  `ProbabilityTheory.cappedPoissonMeasure_real_singleton_of_lt`,
  `ProbabilityTheory.cappedPoissonMeasure_real_singleton_self`,
  `ProbabilityTheory.cappedPoissonMeasure_real_singleton_of_gt`,
  `ProbabilityTheory.cappedPoissonMeasure_real_Ici`,
  `ProbabilityTheory.integral_cappedPoissonMeasure`.
- `ProbabilityTheory.integral_kthSmallestDist_diskRadial_witness_three_one`,
  `ProbabilityTheory.integral_kthSmallestDist_diskRadial_witness_three_two`,
  `ProbabilityTheory.cappedPoissonMeasure_witness_normalization_three`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Uniform Disk Radial Distance Law -/

/-- Real-valued probability density `2 * x / D ^ 2` on `(0, D]` for the radial distance of a
uniform point in a disk of radius `D`. -/
def diskRadialPDFReal (D x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ D then 2 * x / D ^ 2 else 0

/-- Definitional unfolding of `ProbabilityTheory.diskRadialPDFReal`. -/
lemma diskRadialPDFReal_def (D x : ℝ) :
    diskRadialPDFReal D x = if 0 < x ∧ x ≤ D then 2 * x / D ^ 2 else 0 := rfl

/-- `diskRadialPDFReal D x` vanishes for `x ≤ 0`. -/
@[simp]
theorem diskRadialPDFReal_of_nonpos (D : ℝ) {x : ℝ} (hx : x ≤ 0) :
    diskRadialPDFReal D x = 0 :=
  ite_eq_right fun h ↦ absurd h.1 (not_lt.mpr hx)

/-- `diskRadialPDFReal D x` vanishes for `D < x`. -/
@[simp]
theorem diskRadialPDFReal_of_gt {D x : ℝ} (hx : D < x) :
    diskRadialPDFReal D x = 0 :=
  ite_eq_right fun h ↦ absurd h.2 (not_le.mpr hx)

/-- On `(0, D]`, `diskRadialPDFReal D x` equals `2 * x / D ^ 2`. -/
@[simp]
theorem diskRadialPDFReal_of_mem_Ioc {D x : ℝ} (hx0 : 0 < x) (hxD : x ≤ D) :
    diskRadialPDFReal D x = 2 * x / D ^ 2 :=
  ite_eq_left ⟨hx0, hxD⟩

/-- `diskRadialPDFReal D x` is everywhere nonnegative. -/
theorem diskRadialPDFReal_nonneg (D x : ℝ) : 0 ≤ diskRadialPDFReal D x := by
  rw [diskRadialPDFReal_def]
  split_ifs with h
  · exact div_nonneg (mul_nonneg zero_le_two h.1.le) (sq_nonneg D)
  · exact le_rfl

/-- `diskRadialPDFReal D` is Borel measurable. -/
@[fun_prop]
theorem measurable_diskRadialPDFReal (D : ℝ) : Measurable (diskRadialPDFReal D) :=
  Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const

/-- Radial distance probability measure on `ℝ` for a uniform point in a disk of radius `D > 0`,
defined by Lebesgue density `diskRadialPDFReal D`. -/
def diskRadialMeasure (D : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (diskRadialPDFReal D x))

/-- Definitional unfolding of `ProbabilityTheory.diskRadialMeasure`. -/
lemma diskRadialMeasure_def (D : ℝ) :
    diskRadialMeasure D = volume.withDensity (fun x ↦ ENNReal.ofReal (diskRadialPDFReal D x)) :=
  rfl

private lemma setIntegral_diskRadialPDFReal_Ioc {D x : ℝ} (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    ∫ t in Set.Ioc 0 x, diskRadialPDFReal D t = x ^ 2 / D ^ 2 := by
  have hcongr : Set.EqOn (diskRadialPDFReal D) (fun t ↦ 2 * t / D ^ 2) (Set.Ioc 0 x) :=
    fun t ht ↦ diskRadialPDFReal_of_mem_Ioc ht.1 (ht.2.trans hxD)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u ^ 2 / D ^ 2) (2 * t / D ^ 2) t := fun t _ ↦
    ((hasDerivAt_pow 2 t).div_const (D ^ 2)).congr_deriv (by simp)
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hx0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t ↦ 2 * t / D ^ 2).intervalIntegrable 0 x)]
  ring

private lemma lintegral_diskRadialPDFReal_eq_one {D : ℝ} (hD : 0 < D) :
    ∫⁻ x, ENNReal.ofReal (diskRadialPDFReal D x) = 1 := by
  have hind : (fun x ↦ ENNReal.ofReal (diskRadialPDFReal D x)) =
      (Set.Ioc 0 D).indicator (fun x ↦ ENNReal.ofReal (diskRadialPDFReal D x)) := by
    ext x
    by_cases hx : x ∈ Set.Ioc 0 D
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_Ioc, not_and, not_le] at hx
      rcases le_or_gt x 0 with hx0 | hx0
      · simp [hx0]
      · simp [hx hx0]
  have hint : IntegrableOn (diskRadialPDFReal D) (Set.Ioc 0 D) :=
    ((by fun_prop : Continuous fun t ↦ 2 * t / D ^ 2).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ (diskRadialPDFReal_of_mem_Ioc ht.1 ht.2).symm) measurableSet_Ioc
  rw [hind, lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t ↦ diskRadialPDFReal_nonneg D t),
    setIntegral_diskRadialPDFReal_Ioc hD.le le_rfl, div_self (pow_ne_zero 2 hD.ne'),
    ENNReal.ofReal_one]

/-- For `0 < D`, `diskRadialMeasure D` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_diskRadialMeasure {D : ℝ} (hD : 0 < D) :
    IsProbabilityMeasure (diskRadialMeasure D) :=
  ⟨by rw [diskRadialMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_diskRadialPDFReal_eq_one hD]⟩

/-- For `0 < D` and `0 ≤ x ≤ D`, the cumulative distribution function of `diskRadialMeasure D`
at `x` equals `x ^ 2 / D ^ 2`. -/
theorem cdf_diskRadialMeasure_of_mem_Icc {D x : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    cdf (diskRadialMeasure D) x = x ^ 2 / D ^ 2 := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  have hint : Integrable (diskRadialPDFReal D) := by
    refine ⟨(measurable_diskRadialPDFReal D).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (diskRadialPDFReal_nonneg D)),
      lintegral_diskRadialPDFReal_eq_one hD]
    exact ENNReal.one_lt_top
  rw [cdf_eq_real, diskRadialMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (diskRadialPDFReal_nonneg D))
      (measurable_diskRadialPDFReal D).aestronglyMeasurable,
    ← Set.Iic_union_Ioc_eq_Iic hx0,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn,
    setIntegral_eq_zero_of_forall_eq_zero (fun t ht ↦ diskRadialPDFReal_of_nonpos D ht),
    zero_add, setIntegral_diskRadialPDFReal_Ioc hx0 hxD]

/-- For `0 < D` and `x ≤ 0`, the cumulative distribution function of `diskRadialMeasure D`
vanishes. -/
theorem cdf_diskRadialMeasure_of_nonpos {D x : ℝ} (hD : 0 < D) (hx : x ≤ 0) :
    cdf (diskRadialMeasure D) x = 0 := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  rw [cdf_eq_real, diskRadialMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iic]
  have hae : (fun t ↦ ENNReal.ofReal (diskRadialPDFReal D t)) =ᵐ[volume.restrict (Set.Iic x)]
      fun _ ↦ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp [diskRadialPDFReal_of_nonpos D (ht.trans hx)]
  rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.toReal_zero]

/-- For `0 < D` and `D ≤ x`, the cumulative distribution function of `diskRadialMeasure D`
equals `1`. -/
theorem cdf_diskRadialMeasure_of_le {D x : ℝ} (hD : 0 < D) (hx : D ≤ x) :
    cdf (diskRadialMeasure D) x = 1 := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  refine le_antisymm (cdf_le_one _ _) ?_
  calc (1 : ℝ) = D ^ 2 / D ^ 2 := (div_self (pow_ne_zero 2 hD.ne')).symm
    _ = cdf (diskRadialMeasure D) D := (cdf_diskRadialMeasure_of_mem_Icc hD hD.le le_rfl).symm
    _ ≤ cdf (diskRadialMeasure D) x := monotone_cdf (diskRadialMeasure D) hx

/-- Full piecewise formula for `cdf (diskRadialMeasure D)` when `0 < D`. -/
theorem cdf_diskRadialMeasure {D : ℝ} (hD : 0 < D) (x : ℝ) :
    cdf (diskRadialMeasure D) x =
      if x ≤ 0 then 0 else if x ≤ D then x ^ 2 / D ^ 2 else 1 := by
  split_ifs with hx0 hxD
  · exact cdf_diskRadialMeasure_of_nonpos hD hx0
  · exact cdf_diskRadialMeasure_of_mem_Icc hD (le_of_not_ge hx0) hxD
  · exact cdf_diskRadialMeasure_of_le hD (le_of_not_ge hxD)

/-- For `0 < D`, the identity variable under `diskRadialMeasure D` admits a Lebesgue density. -/
theorem hasPDF_diskRadialMeasure {D : ℝ} (hD : 0 < D) :
    HasPDF (id : ℝ → ℝ) (diskRadialMeasure D) := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_diskRadialPDFReal D).ennreal_ofReal.aemeasurable
    (diskRadialMeasure_def D ▸ HasLaw.id)

/-- Any random variable distributed according to `diskRadialMeasure D` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_diskRadialMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {D : ℝ} (hX : HasLaw X (diskRadialMeasure D) P) : HasPDF X P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_diskRadialPDFReal D).ennreal_ofReal.aemeasurable
    (diskRadialMeasure_def D ▸ hX)

/-- Pushing forward normalized Lebesgue measure on the closed planar disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D` (`0 < D`) under the Euclidean norm `‖·‖`
yields `diskRadialMeasure D`. -/
theorem map_norm_uniformClosedBall_eq_diskRadialMeasure {D : ℝ} (hD : 0 < D) :
    (ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D)).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) =
      diskRadialMeasure D := by
  have hcond_eq : ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D) =
      TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) D := by
    have hae : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) D =ᵐ[volume]
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D :=
      ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 D).le
        measurableSet_ball.nullMeasurableSet
        (measure_closedBall_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
          (x := 0) (r := D)).ne
    rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero hD.ne', ProbabilityTheory.cond,
      ProbabilityTheory.cond, Measure.addHaar_closedBall_eq_addHaar_ball volume 0 D,
      Measure.restrict_congr_set hae]
  have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure
    (c := (0 : EuclideanSpace ℝ (Fin 2))) hD.le
  have := isProbabilityMeasure_diskRadialMeasure hD
  rw [hcond_eq]
  refine (Measure.cdf_eq_iff _ _).1 ?_
  ext x
  have hball := TauCeti.Probability.cdf_map_norm_sub_uniformBallMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) hD.le x
  simp only [sub_zero, finrank_euclideanSpace_fin] at hball
  rw [hball, cdf_diskRadialMeasure hD x]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.le]
  · simp [hD.not_ge]
  · have hnot0 : ¬ x < 0 := not_lt.mpr hx.le
    have hnotle0 : ¬ x ≤ 0 := not_le.mpr hx
    rcases lt_trichotomy x D with hxD | rfl | hxD
    · simp [hnot0, hnotle0, hxD.not_ge, hxD.le, div_pow]
    · simp [hnot0, hnotle0, div_self (pow_ne_zero 2 hD.ne')]
    · simp [hnot0, hnotle0, hxD.le, hxD.not_ge]

/-- Random-vector form of `ProbabilityTheory.map_norm_uniformClosedBall_eq_diskRadialMeasure`:
if `Z` is uniformly distributed on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D` (`0 < D`),
then `‖Z‖` has law `diskRadialMeasure D`. -/
theorem HasLaw.norm_of_isUniform_closedBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hZ : pdf.IsUniform Z (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D) P volume) :
    HasLaw (fun ω ↦ ‖Z ω‖) (diskRadialMeasure D) P := by
  have hlaw : HasLaw Z (ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D)) P := hZ
  exact map_norm_uniformClosedBall_eq_diskRadialMeasure hD ▸
    HasLaw.comp ⟨continuous_norm.measurable.aemeasurable, rfl⟩ hlaw

/-! ### 2. `k`-th Nearest Radial Distance Order Statistic -/

/-- Real-valued probability density function of the `k`-th smallest radial distance among `K`
independent uniform points in a disk of radius `D`. -/
def orderStatPDFReal (K k : ℕ) (D x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ D then
    (k : ℝ) * (K.choose k : ℝ) * (x ^ 2 / D ^ 2) ^ (k - 1) *
      (1 - x ^ 2 / D ^ 2) ^ (K - k) * (2 * x / D ^ 2)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.orderStatPDFReal`. -/
lemma orderStatPDFReal_def (K k : ℕ) (D x : ℝ) :
    orderStatPDFReal K k D x =
      if 0 < x ∧ x ≤ D then
        (k : ℝ) * (K.choose k : ℝ) * (x ^ 2 / D ^ 2) ^ (k - 1) *
          (1 - x ^ 2 / D ^ 2) ^ (K - k) * (2 * x / D ^ 2)
      else 0 := rfl

/-- `orderStatPDFReal K k D x` vanishes for `x ≤ 0`. -/
@[simp]
theorem orderStatPDFReal_of_nonpos (K k : ℕ) (D : ℝ) {x : ℝ} (hx : x ≤ 0) :
    orderStatPDFReal K k D x = 0 :=
  ite_eq_right fun h ↦ absurd h.1 (not_lt.mpr hx)

/-- `orderStatPDFReal K k D x` vanishes for `D < x`. -/
@[simp]
theorem orderStatPDFReal_of_gt (K k : ℕ) {D x : ℝ} (hx : D < x) :
    orderStatPDFReal K k D x = 0 :=
  ite_eq_right fun h ↦ absurd h.2 (not_le.mpr hx)

/-- On `(0, D]`, `orderStatPDFReal K k D x` evaluates to its explicit polynomial-rational form. -/
@[simp]
theorem orderStatPDFReal_of_mem_Ioc (K k : ℕ) {D x : ℝ} (hx0 : 0 < x) (hxD : x ≤ D) :
    orderStatPDFReal K k D x =
      (k : ℝ) * (K.choose k : ℝ) * (x ^ 2 / D ^ 2) ^ (k - 1) *
        (1 - x ^ 2 / D ^ 2) ^ (K - k) * (2 * x / D ^ 2) :=
  ite_eq_left ⟨hx0, hxD⟩

/-- `orderStatPDFReal K k D x` is everywhere nonnegative. -/
theorem orderStatPDFReal_nonneg (K k : ℕ) (D x : ℝ) : 0 ≤ orderStatPDFReal K k D x := by
  rw [orderStatPDFReal_def]
  split_ifs with h
  · have hD : 0 < D := lt_of_lt_of_le h.1 h.2
    have h1 : 0 ≤ (x ^ 2 / D ^ 2) ^ (k - 1) := pow_nonneg (by positivity) _
    have h2 : 0 ≤ (1 - x ^ 2 / D ^ 2) ^ (K - k) :=
      pow_nonneg (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hD)).mpr
        (sq_le_sq' (by linarith [h.1]) h.2))) _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      h1) h2) (div_nonneg (mul_nonneg zero_le_two h.1.le) (sq_nonneg D))
  · exact le_rfl

/-- `orderStatPDFReal K k D` is Borel measurable. -/
@[fun_prop]
theorem measurable_orderStatPDFReal (K k : ℕ) (D : ℝ) : Measurable (orderStatPDFReal K k D) :=
  Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const

private lemma kthSmallestDist_eq_orderStatistic {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (x : Fin K → ℝ) :
    kthSmallestDist Finset.univ x k =
      TauCeti.orderStatistic ⟨k - 1, by omega⟩ x := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [kthSmallestDist_le_iff hk1 (by simpa using hkK) t,
    TauCeti.orderStatistic_le_iff ⟨k - 1, by omega⟩ x t]
  dsimp only
  omega

private lemma hasDerivAt_regularizedIncompleteBeta_sq_div {K k : ℕ} {D x : ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D) (hx0 : 0 < x) (hxD : x < D) :
    HasDerivAt
      (fun t : ℝ ↦ TauCeti.regularizedIncompleteBeta k ((K : ℝ) - k + 1) (t ^ 2 / D ^ 2))
      (orderStatPDFReal K k D x) x := by
  have ha : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hb : (0 : ℝ) < (K : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ K := Nat.cast_le.mpr hkK
    linarith
  have hu0 : 0 < x ^ 2 / D ^ 2 := div_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hD)
  have hu1 : x ^ 2 / D ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hD)).mpr (sq_lt_sq' (by linarith) hxD)
  have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 / D ^ 2) (2 * x / D ^ 2) x :=
    ((hasDerivAt_pow 2 x).div_const (D ^ 2)).congr_deriv (by simp)
  have hcomp := (TauCeti.hasDerivAt_regularizedIncompleteBeta ha hb hu0 hu1).comp_of_eq
    x hinner rfl
  refine hcomp.congr_deriv ?_
  rw [orderStatPDFReal_of_mem_Ioc K k hx0 hxD.le]
  have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have hKk_sub : (K : ℝ) - (k : ℝ) + 1 - 1 = ((K - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkK]; ring
  have hpow1 : (x ^ 2 / D ^ 2) ^ ((k : ℝ) - 1) = (x ^ 2 / D ^ 2) ^ (k - 1) := by
    rw [hk_sub, Real.rpow_natCast]
  have hpow2 : (1 - x ^ 2 / D ^ 2) ^ ((K : ℝ) - k + 1 - 1) =
      (1 - x ^ 2 / D ^ 2) ^ (K - k) := by
    rw [hKk_sub, Real.rpow_natCast]
  have hbeta : 1 / ProbabilityTheory.beta k ((K : ℝ) - k + 1) =
      (k : ℝ) * (K.choose k : ℝ) := by
    have hGk : Real.Gamma (k : ℝ) = ((k - 1).factorial : ℝ) := by
      rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel],
        Real.Gamma_nat_eq_factorial]
    have hGKk : Real.Gamma ((K : ℝ) - k + 1) = ((K - k).factorial : ℝ) := by
      rw [show (K : ℝ) - (k : ℝ) + 1 = ((K - k : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub hkK],
        Real.Gamma_nat_eq_factorial]
    have hGK : Real.Gamma ((k : ℝ) + ((K : ℝ) - k + 1)) = (K.factorial : ℝ) := by
      rw [show (k : ℝ) + ((K : ℝ) - k + 1) = (K : ℝ) + 1 by ring,
        Real.Gamma_nat_eq_factorial]
    rw [ProbabilityTheory.beta, hGk, hGKk, hGK]
    have hchoose : (K.choose k : ℝ) * (k.factorial : ℝ) * ((K - k).factorial : ℝ) =
        (K.factorial : ℝ) := by
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hkK)
    have hk_fac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      rw [← Nat.sub_add_cancel hk1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.sub_add_cancel hk1]
    have h1 : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (((K - k).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [one_div_div, div_eq_iff (mul_ne_zero h1 h2)]
    calc (K.factorial : ℝ)
        = (K.choose k : ℝ) * (k.factorial : ℝ) * ((K - k).factorial : ℝ) := hchoose.symm
      _ = (k : ℝ) * (K.choose k : ℝ) * (((k - 1).factorial : ℝ) * ((K - k).factorial : ℝ)) := by
          rw [hk_fac]; ring
  rw [hpow1, hpow2, div_eq_mul_inv, ← one_div, hbeta]
  ring

private lemma continuousOn_orderStatPDFReal_Icc (K k : ℕ) (D : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (k : ℝ) * (K.choose k : ℝ) * (t ^ 2 / D ^ 2) ^ (k - 1) *
      (1 - t ^ 2 / D ^ 2) ^ (K - k) * (2 * t / D ^ 2)) (Set.Icc 0 D) := by
  fun_prop

private lemma setIntegral_orderStatPDFReal_Ioc {K k : ℕ} {D x : ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    ∫ t in Set.Ioc 0 x, orderStatPDFReal K k D t =
      TauCeti.regularizedIncompleteBeta k ((K : ℝ) - k + 1) (x ^ 2 / D ^ 2) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hk_ne]
  let F : ℝ → ℝ := fun t ↦
    TauCeti.regularizedIncompleteBeta k ((K : ℝ) - k + 1) (t ^ 2 / D ^ 2)
  let g : ℝ → ℝ := fun t ↦ (k : ℝ) * (K.choose k : ℝ) * (t ^ 2 / D ^ 2) ^ (k - 1) *
    (1 - t ^ 2 / D ^ 2) ^ (K - k) * (2 * t / D ^ 2)
  have hFc : Continuous F :=
    (TauCeti.continuous_regularizedIncompleteBeta hk_ne ((K : ℝ) - k + 1)).comp (by fun_prop)
  have hint_g : IntervalIntegrable g volume 0 x :=
    ((continuousOn_orderStatPDFReal_Icc K k D).mono
      (Set.Icc_subset_Icc_right hxD)).intervalIntegrable_of_Icc hx0
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt F (g t) t := fun t ht ↦
    (hasDerivAt_regularizedIncompleteBeta_sq_div hk1 hkK hD ht.1 (ht.2.trans_le hxD)).congr_deriv
      (orderStatPDFReal_of_mem_Ioc K k ht.1 (ht.2.trans_le hxD).le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx_pos hderiv hint_g
    (hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hF0 : F 0 = 0 := by
    simp [F, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hk_ne]
  rw [hF0, sub_zero] at hftc
  dsimp only [F] at hftc
  rw [← hftc, ← intervalIntegral.integral_of_le hx0]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  rw [Set.uIoc_of_le hx0] at ht
  exact orderStatPDFReal_of_mem_Ioc K k ht.1 (ht.2.trans hxD)

private lemma lintegral_orderStatPDFReal_eq_one {K k : ℕ} {D : ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D) :
    ∫⁻ x, ENNReal.ofReal (orderStatPDFReal K k D x) = 1 := by
  have hind : (fun x ↦ ENNReal.ofReal (orderStatPDFReal K k D x)) =
      (Set.Ioc 0 D).indicator (fun x ↦ ENNReal.ofReal (orderStatPDFReal K k D x)) := by
    ext x
    by_cases hx : x ∈ Set.Ioc 0 D
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_Ioc, not_and, not_le] at hx
      rcases le_or_gt x 0 with hx0 | hx0
      · simp [hx0]
      · simp [hx hx0]
  have hint : IntegrableOn (orderStatPDFReal K k D) (Set.Ioc 0 D) :=
    ((continuousOn_orderStatPDFReal_Icc K k D).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ (orderStatPDFReal_of_mem_Ioc K k ht.1 ht.2).symm) measurableSet_Ioc
  have hb : (0 : ℝ) < (K : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ K := Nat.cast_le.mpr hkK
    linarith
  rw [hind, lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t ↦ orderStatPDFReal_nonneg K k D t),
    setIntegral_orderStatPDFReal_Ioc hk1 hkK hD hD.le le_rfl,
    div_self (pow_ne_zero 2 hD.ne'),
    TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (Nat.cast_nonneg k) hb le_rfl,
    ENNReal.ofReal_one]

/-- For `1 ≤ k ≤ K` and `0 < D`, `volume.withDensity (ENNReal.ofReal ∘ orderStatPDFReal K k D)`
is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_withDensity_orderStatPDFReal {K k : ℕ} {D : ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (orderStatPDFReal K k D x))) :=
  ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_orderStatPDFReal_eq_one hk1 hkK hD]⟩

private lemma cdf_withDensity_orderStatPDFReal {K k : ℕ} {D : ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D) (x : ℝ) :
    cdf (volume.withDensity (fun t ↦ ENNReal.ofReal (orderStatPDFReal K k D t))) x =
      if x ≤ 0 then 0
      else if x ≤ D then
        TauCeti.regularizedIncompleteBeta k ((K : ℝ) - k + 1) (x ^ 2 / D ^ 2)
      else 1 := by
  let ν : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (orderStatPDFReal K k D t))
  have := isProbabilityMeasure_withDensity_orderStatPDFReal hk1 hkK hD
  have hint : Integrable (orderStatPDFReal K k D) := by
    refine ⟨(measurable_orderStatPDFReal K k D).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (orderStatPDFReal_nonneg K k D)),
      lintegral_orderStatPDFReal_eq_one hk1 hkK hD]
    exact ENNReal.one_lt_top
  have hcdf_eq : ∀ y : ℝ, cdf ν y = ∫ t in Set.Iic y, orderStatPDFReal K k D t := fun y ↦ by
    rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (orderStatPDFReal_nonneg K k D))
        (measurable_orderStatPDFReal K k D).aestronglyMeasurable]
  have hle0 : ∀ y ≤ 0, cdf ν y = 0 := fun y hy ↦ by
    rw [hcdf_eq]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      orderStatPDFReal_of_nonpos K k D (ht.trans hy)
  have hIcc : ∀ y : ℝ, 0 ≤ y → y ≤ D →
      cdf ν y = TauCeti.regularizedIncompleteBeta k ((K : ℝ) - k + 1) (y ^ 2 / D ^ 2) :=
    fun y hy0 hyD ↦ by
      rw [hcdf_eq, ← Set.Iic_union_Ioc_eq_Iic hy0,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        setIntegral_eq_zero_of_forall_eq_zero (fun t ht ↦ orderStatPDFReal_of_nonpos K k D ht),
        zero_add, setIntegral_orderStatPDFReal_Ioc hk1 hkK hD hy0 hyD]
  have hb : (0 : ℝ) < (K : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ K := Nat.cast_le.mpr hkK
    linarith
  split_ifs with hx0 hxD
  · exact hle0 x hx0
  · exact hIcc x (le_of_not_ge hx0) hxD
  · refine le_antisymm (cdf_le_one _ _) ?_
    calc (1 : ℝ) = TauCeti.regularizedIncompleteBeta k ((K : ℝ) - k + 1) (D ^ 2 / D ^ 2) := by
          rw [div_self (pow_ne_zero 2 hD.ne'),
            TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (Nat.cast_nonneg k) hb le_rfl]
      _ = cdf ν D := (hIcc D hD.le le_rfl).symm
      _ ≤ cdf ν x := monotone_cdf ν (le_of_not_ge hxD)

private lemma aemeasurable_kthSmallestDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {X : Fin K → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) :
    AEMeasurable (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k) P := by
  have hfun : (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k) =
      TauCeti.orderStatistic ⟨k - 1, by omega⟩ ∘ (fun ω i ↦ X i ω) :=
    funext fun ω ↦ kthSmallestDist_eq_orderStatistic hk1 hkK (fun i ↦ X i ω)
  rw [hfun]
  exact (TauCeti.measurable_orderStatistic ⟨k - 1, by omega⟩).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)

/-- Cumulative distribution function of the `k`-th smallest radial distance among `K` independent
uniform disk radial distances on `[0, D]`: binomial tail sum
`∑ j ∈ Finset.Icc k K, (K.choose j : ℝ) * (x ^ 2 / D ^ 2) ^ j * (1 - x ^ 2 / D ^ 2) ^ (K - j)`. -/
theorem cdf_kthSmallestDist_diskRadial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D x : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    cdf (P.map (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k)) x =
      ∑ j ∈ Finset.Icc k K,
        (K.choose j : ℝ) * (x ^ 2 / D ^ 2) ^ j * (1 - x ^ 2 / D ^ 2) ^ (K - j) := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  have := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  have hmeas := aemeasurable_kthSmallestDist hk1 hkK hlaw
  rw [Measure.cdf_map P _ hmeas x]
  change P.real {ω | kthSmallestDist Finset.univ (fun i ↦ X i ω) k ≤ x} = _
  have hset : {ω | kthSmallestDist Finset.univ (fun i ↦ X i ω) k ≤ x} =
      {ω | TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω) ≤ x} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, kthSmallestDist_eq_orderStatistic hk1 hkK]
  rw [hset, TauCeti.Probability.measureReal_setOf_orderStatistic_le_iid hindep hlaw
    ⟨k - 1, by omega⟩ x, cdf_diskRadialMeasure_of_mem_Icc hD hx0 hxD, Nat.sub_add_cancel hk1]

/-- For `x ≤ 0`, the cumulative distribution function of the `k`-th smallest disk radial distance
vanishes (`1 ≤ k ≤ K`, `0 < D`). -/
theorem cdf_kthSmallestDist_diskRadial_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D x : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) (hx : x ≤ 0) :
    cdf (P.map (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k)) x = 0 := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  have := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  have hmeas := aemeasurable_kthSmallestDist hk1 hkK hlaw
  rw [Measure.cdf_map P _ hmeas x]
  change P.real {ω | kthSmallestDist Finset.univ (fun i ↦ X i ω) k ≤ x} = _
  have hset : {ω | kthSmallestDist Finset.univ (fun i ↦ X i ω) k ≤ x} =
      {ω | TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω) ≤ x} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, kthSmallestDist_eq_orderStatistic hk1 hkK]
  rw [hset, TauCeti.Probability.measureReal_setOf_orderStatistic_le_iid hindep hlaw
    ⟨k - 1, by omega⟩ x, cdf_diskRadialMeasure_of_nonpos hD hx, Nat.sub_add_cancel hk1]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_pos : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp [zero_pow hj_pos]

/-- For `D ≤ x`, the cumulative distribution function of the `k`-th smallest disk radial distance
equals `1` (`1 ≤ k ≤ K`, `0 < D`). -/
theorem cdf_kthSmallestDist_diskRadial_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D x : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) (hx : D ≤ x) :
    cdf (P.map (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k)) x = 1 := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  have := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  have hmeas := aemeasurable_kthSmallestDist hk1 hkK hlaw
  have := (Measure.isProbabilityMeasure_map_iff hmeas).mpr inferInstance
  refine le_antisymm (cdf_le_one _ _) ?_
  calc (1 : ℝ) = ∑ j ∈ Finset.Icc k K, (K.choose j : ℝ) * (D ^ 2 / D ^ 2) ^ j *
        (1 - D ^ 2 / D ^ 2) ^ (K - j) := by
        have h := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
          (m := k) (n := K) (1 : unitInterval)
        have hb : (0 : ℝ) < (K : ℝ) - k + 1 := by
          have : (k : ℝ) ≤ K := Nat.cast_le.mpr hkK
          linarith
        change ∑ j ∈ Finset.Icc k K, (K.choose j : ℝ) * (1 : ℝ) ^ j * (1 - 1) ^ (K - j) =
          TauCeti.regularizedIncompleteBeta k ((K : ℝ) - k + 1) 1 at h
        rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (Nat.cast_nonneg k) hb le_rfl] at h
        simpa [div_self (pow_ne_zero 2 hD.ne')] using h.symm
    _ = cdf (P.map (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k)) D :=
        (cdf_kthSmallestDist_diskRadial hk1 hkK hD hindep hlaw hD.le le_rfl).symm
    _ ≤ cdf (P.map (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k)) x :=
        monotone_cdf _ hx

/-- **Exact law of the `k`-th smallest radial distance**: for `1 ≤ k ≤ K` and `0 < D`, the `k`-th
nearest radial distance among `K` independent `diskRadialMeasure D` variables has Lebesgue density
`orderStatPDFReal K k D`. -/
theorem hasLaw_kthSmallestDist_diskRadial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) :
    HasLaw (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (orderStatPDFReal K k D x))) P := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  have := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  have hmeas := aemeasurable_kthSmallestDist hk1 hkK hlaw
  have := (Measure.isProbabilityMeasure_map_iff hmeas).mpr inferInstance
  have := isProbabilityMeasure_withDensity_orderStatPDFReal hk1 hkK hD
  refine ⟨hmeas, (Measure.cdf_eq_iff _ _).1 ?_⟩
  ext x
  rw [cdf_withDensity_orderStatPDFReal hk1 hkK hD x]
  split_ifs with hx0 hxD
  · exact cdf_kthSmallestDist_diskRadial_of_nonpos hk1 hkK hD hindep hlaw hx0
  · rw [cdf_kthSmallestDist_diskRadial hk1 hkK hD hindep hlaw (le_of_not_ge hx0) hxD]
    have hx0' : 0 ≤ x := le_of_not_ge hx0
    have hp0 : 0 ≤ x ^ 2 / D ^ 2 := div_nonneg (sq_nonneg x) (sq_nonneg D)
    have hp1 : x ^ 2 / D ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hD)).mpr (sq_le_sq' (by linarith) hxD)
    exact TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
      ⟨x ^ 2 / D ^ 2, hp0, hp1⟩
  · exact cdf_kthSmallestDist_diskRadial_of_le hk1 hkK hD hindep hlaw (le_of_not_ge hxD)

/-- For `1 ≤ k ≤ K` and `0 < D`, the `k`-th smallest disk radial distance admits a Lebesgue
density. -/
theorem hasPDF_kthSmallestDist_diskRadial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) :
    HasPDF (fun ω ↦ kthSmallestDist Finset.univ (fun i ↦ X i ω) k) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_orderStatPDFReal K k D).ennreal_ofReal.aemeasurable
    (hasLaw_kthSmallestDist_diskRadial hk1 hkK hD hindep hlaw)

/-- Expectation of a Borel measurable observable `g` of the `k`-th smallest disk radial distance
expressed as a Lebesgue integral against `orderStatPDFReal K k D` over `(0, D]`. -/
theorem integral_kthSmallestDist_diskRadial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (kthSmallestDist Finset.univ (fun i ↦ X i ω) k) ∂P =
      ∫ x in Set.Ioc 0 D, g x * orderStatPDFReal K k D x := by
  have hlaw_k := hasLaw_kthSmallestDist_diskRadial hk1 hkK hD hindep hlaw
  rw [← integral_map hlaw_k.aemeasurable hg.aestronglyMeasurable, hlaw_k.map_eq,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_orderStatPDFReal K k D).aemeasurable
      (ae_of_all _ (orderStatPDFReal_nonneg K k D)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 D) fun x hx ↦ by
      simp only [Set.mem_Ioc, not_and, not_le] at hx
      rcases le_or_gt x 0 with hx0 | hx0
      · simp [orderStatPDFReal_of_nonpos K k D hx0]
      · simp [orderStatPDFReal_of_gt K k (hx hx0)]]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
    rw [smul_eq_mul, mul_comm]

private lemma orderStatPDFReal_eq_sum (K : ℕ) {k : ℕ} {D x : ℝ}
    (hk1 : 1 ≤ k) (hD : 0 < D) (hx0 : 0 < x) (hxD : x ≤ D) :
    orderStatPDFReal K k D x =
      2 * (k : ℝ) * (K.choose k : ℝ) * ∑ j ∈ Finset.range (K - k + 1),
        ((-1 : ℝ) ^ j / D ^ (2 * (k + j))) * ((K - k).choose j : ℝ) *
          x ^ (2 * (k + j) - 1) := by
  rw [orderStatPDFReal_of_mem_Ioc K k hx0 hxD,
    mul_right_comm _ ((1 - x ^ 2 / D ^ 2) ^ (K - k)) (2 * x / D ^ 2),
    show (1 : ℝ) - x ^ 2 / D ^ 2 = -(x ^ 2 / D ^ 2) + 1 by ring,
    add_pow (-(x ^ 2 / D ^ 2)) (1 : ℝ) (K - k)]
  simp only [one_pow, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hDne : D ≠ 0 := hD.ne'
  have hexp1 : 2 * (k - 1) + 2 * j + 1 = 2 * (k + j) - 1 := by omega
  have hexp2 : 2 * (k - 1) + 2 * j + 2 = 2 * (k + j) := by omega
  rw [neg_pow (x ^ 2 / D ^ 2) j, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc (k : ℝ) * (K.choose k : ℝ) * (x ^ (2 * (k - 1)) / D ^ (2 * (k - 1))) * (2 * x / D ^ 2) *
        ((-1 : ℝ) ^ j * (x ^ (2 * j) / D ^ (2 * j)) * ((K - k).choose j : ℝ))
      = 2 * (k : ℝ) * (K.choose k : ℝ) *
          (((-1 : ℝ) ^ j * ((K - k).choose j : ℝ)) *
            ((x ^ (2 * (k - 1)) * x ^ (2 * j) * x) /
              (D ^ (2 * (k - 1)) * D ^ (2 * j) * D ^ 2))) := by ring
    _ = 2 * (k : ℝ) * (K.choose k : ℝ) *
          (((-1 : ℝ) ^ j / D ^ (2 * (k + j))) * ((K - k).choose j : ℝ) *
            x ^ (2 * (k + j) - 1)) := by
        rw [← pow_add, ← pow_succ, hexp1, ← pow_add, ← pow_add, hexp2]
        ring

/-- **Alternating binomial expectation expansion** for the `k`-th smallest radial distance among `K`
independent uniform disk points: for Borel measurable `g : ℝ → ℝ` satisfying
`IntegrableOn (fun x ↦ g x * x ^ (2 * k - 1)) (Set.Ioc 0 D)` (in particular whenever `g` is
integrable on `(0, D]`),
`∫ ω, g (kthSmallestDist Finset.univ (fun i ↦ X i ω) k) ∂P =
  2 * (k : ℝ) * (K.choose k : ℝ) * ∑ j ∈ Finset.range (K - k + 1),
    ((-1 : ℝ) ^ j / D ^ (2 * (k + j))) * ((K - k).choose j : ℝ) *
      ∫ x in Set.Ioc 0 D, g x * x ^ (2 * (k + j) - 1)`. -/
theorem integral_kthSmallestDist_diskRadial_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hg_int : IntegrableOn (fun x ↦ g x * x ^ (2 * k - 1)) (Set.Ioc 0 D)) :
    ∫ ω, g (kthSmallestDist Finset.univ (fun i ↦ X i ω) k) ∂P =
      2 * (k : ℝ) * (K.choose k : ℝ) * ∑ j ∈ Finset.range (K - k + 1),
        ((-1 : ℝ) ^ j / D ^ (2 * (k + j))) * ((K - k).choose j : ℝ) *
          ∫ x in Set.Ioc 0 D, g x * x ^ (2 * (k + j) - 1) := by
  rw [integral_kthSmallestDist_diskRadial hk1 hkK hD hindep hlaw hg]
  let c : ℕ → ℝ := fun j ↦
    2 * (k : ℝ) * (K.choose k : ℝ) *
      (((-1 : ℝ) ^ j / D ^ (2 * (k + j))) * ((K - k).choose j : ℝ))
  have hcongr : Set.EqOn (fun x ↦ g x * orderStatPDFReal K k D x)
      (fun x ↦ ∑ j ∈ Finset.range (K - k + 1), c j * (g x * x ^ (2 * (k + j) - 1)))
      (Set.Ioc 0 D) := fun x hx ↦ by
    dsimp only
    rw [orderStatPDFReal_eq_sum K hk1 hD hx.1 hx.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    ring
  have hint_j : ∀ j ∈ Finset.range (K - k + 1),
      IntegrableOn (fun x ↦ c j * (g x * x ^ (2 * (k + j) - 1))) (Set.Ioc 0 D) := by
    intro j _
    refine Integrable.const_mul ?_ (c j)
    have hexp : 2 * (k + j) - 1 = (2 * k - 1) + 2 * j := by omega
    have hmul : (fun x : ℝ ↦ g x * x ^ (2 * (k + j) - 1)) =
        fun x ↦ x ^ (2 * j) * (g x * x ^ (2 * k - 1)) := by
      ext x
      rw [hexp, pow_add]
      ring
    rw [hmul]
    refine hg_int.bdd_mul (c := D ^ (2 * j)) (continuous_pow (2 * j)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hx.1]
    exact pow_le_pow_left₀ hx.1.le hx.2 (2 * j)
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    integral_finsetSum _ hint_j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  dsimp only [c]
  ring

/-- Convenience corollary of `ProbabilityTheory.integral_kthSmallestDist_diskRadial_eq_sum` when `g`
itself is integrable on `(0, D]`. -/
theorem integral_kthSmallestDist_diskRadial_eq_sum_of_integrableOn {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hD : 0 < D) {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P)
    {g : ℝ → ℝ} (hg : Measurable g) (hg_int : IntegrableOn g (Set.Ioc 0 D)) :
    ∫ ω, g (kthSmallestDist Finset.univ (fun i ↦ X i ω) k) ∂P =
      2 * (k : ℝ) * (K.choose k : ℝ) * ∑ j ∈ Finset.range (K - k + 1),
        ((-1 : ℝ) ^ j / D ^ (2 * (k + j))) * ((K - k).choose j : ℝ) *
          ∫ x in Set.Ioc 0 D, g x * x ^ (2 * (k + j) - 1) := by
  have hint_pow : IntegrableOn (fun x ↦ g x * x ^ (2 * k - 1)) (Set.Ioc 0 D) := by
    rw [show (fun x : ℝ ↦ g x * x ^ (2 * k - 1)) = fun x ↦ x ^ (2 * k - 1) * g x from
      funext fun _ ↦ mul_comm _ _]
    refine hg_int.bdd_mul (c := D ^ (2 * k - 1))
      (continuous_pow (2 * k - 1)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hx.1]
    exact pow_le_pow_left₀ hx.1.le hx.2 (2 * k - 1)
  exact integral_kthSmallestDist_diskRadial_eq_sum hk1 hkK hD hindep hlaw hg hint_pow

/-- Closed-form `m`-th raw power moment of the `k`-th smallest disk radial distance (`1 ≤ k ≤ K`,
`0 < D`). -/
theorem integral_kthSmallestDist_diskRadial_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) (m : ℕ) :
    ∫ ω, kthSmallestDist Finset.univ (fun i ↦ X i ω) k ^ m ∂P =
      2 * (k : ℝ) * (K.choose k : ℝ) * D ^ m * ∑ j ∈ Finset.range (K - k + 1),
        (-1 : ℝ) ^ j * ((K - k).choose j : ℝ) / (2 * (k + j) + m) := by
  have hg_int : IntegrableOn (fun x : ℝ ↦ x ^ m) (Set.Ioc 0 D) :=
    (continuous_pow m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_kthSmallestDist_diskRadial_eq_sum_of_integrableOn hk1 hkK hD hindep hlaw
    (g := fun x : ℝ ↦ x ^ m) (by fun_prop) hg_int, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp1 : m + (2 * (k + j) - 1) = 2 * (k + j) + m - 1 := by omega
  have hexp2 : (2 * (k + j) + m - 1) + 1 = 2 * (k + j) + m := by omega
  have hint_j : ∫ x in Set.Ioc 0 D, x ^ m * x ^ (2 * (k + j) - 1) =
      D ^ (2 * (k + j) + m) / (2 * (k + j) + m) := by
    have hpow : (fun x : ℝ ↦ x ^ m * x ^ (2 * (k + j) - 1)) =
        fun x ↦ x ^ (2 * (k + j) + m - 1) := by
      ext x
      rw [← pow_add, hexp1]
    have hcast : ((2 * (k + j) + m - 1 : ℕ) : ℝ) + 1 = 2 * (k + j) + m := by
      exact_mod_cast hexp2
    rw [hpow, ← intervalIntegral.integral_of_le hD.le, integral_pow, hexp2,
      zero_pow (by omega), sub_zero, hcast]
  rw [hint_j, show D ^ (2 * (k + j) + m) = D ^ (2 * (k + j)) * D ^ m by rw [← pow_add]]
  have hDne : D ^ (2 * (k + j)) ≠ 0 := pow_ne_zero _ hD.ne'
  field_simp [hDne]

/-- Expected `k`-th smallest radial distance among `K` independent uniform disk points (`1 ≤ k ≤ K`,
`0 < D`). -/
theorem integral_kthSmallestDist_diskRadial_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K k : ℕ} {D : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hD : 0 < D)
    {X : Fin K → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (diskRadialMeasure D) P) :
    ∫ ω, kthSmallestDist Finset.univ (fun i ↦ X i ω) k ∂P =
      2 * (k : ℝ) * (K.choose k : ℝ) * D * ∑ j ∈ Finset.range (K - k + 1),
        (-1 : ℝ) ^ j * ((K - k).choose j : ℝ) / (2 * (k + j) + 1) := by
  simpa only [pow_one, Nat.cast_one] using
    integral_kthSmallestDist_diskRadial_pow hk1 hkK hD hindep hlaw 1

/-! ### 3. Capped Poisson Group-Size Distribution -/

/-- Capped Poisson distribution on `ℕ`: the pushforward of `poissonMeasure μ` under `min · Q`. -/
def cappedPoissonMeasure (μ : ℝ≥0) (Q : ℕ) : Measure ℕ :=
  (poissonMeasure μ).map (fun n ↦ min n Q)

/-- Definitional unfolding of `ProbabilityTheory.cappedPoissonMeasure`. -/
lemma cappedPoissonMeasure_def (μ : ℝ≥0) (Q : ℕ) :
    cappedPoissonMeasure μ Q = (poissonMeasure μ).map (fun n ↦ min n Q) := rfl

/-- `cappedPoissonMeasure μ Q` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_cappedPoissonMeasure (μ : ℝ≥0) (Q : ℕ) :
    IsProbabilityMeasure (cappedPoissonMeasure μ Q) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (α := ℕ)).aemeasurable).mpr inferInstance

/-- Below the cap (`k < Q`), the singleton mass of `cappedPoissonMeasure μ Q` at `{k}` equals the
uncapped Poisson mass `Real.exp (-μ) * μ ^ k / k!`. -/
@[simp]
theorem cappedPoissonMeasure_real_singleton_of_lt (μ : ℝ≥0) {Q k : ℕ} (hk : k < Q) :
    (cappedPoissonMeasure μ Q).real {k} =
      Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k / (k.factorial : ℝ) := by
  have hpre : (fun n : ℕ ↦ min n Q) ⁻¹' {k} = {k} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [cappedPoissonMeasure_def, map_measureReal_apply Measurable.of_discrete (.singleton k),
    hpre, poissonMeasure_real_singleton]

/-- At the cap `Q`, the singleton mass of `cappedPoissonMeasure μ Q` at `{Q}` equals the upper-tail
Poisson mass `1 - Real.exp (-μ) * ∑ q ∈ Finset.range Q, μ ^ q / q!`. -/
@[simp]
theorem cappedPoissonMeasure_real_singleton_self (μ : ℝ≥0) (Q : ℕ) :
    (cappedPoissonMeasure μ Q).real {Q} =
      1 - Real.exp (-(μ : ℝ)) * ∑ q ∈ Finset.range Q, (μ : ℝ) ^ q / (q.factorial : ℝ) := by
  have hpre : (fun n : ℕ ↦ min n Q) ⁻¹' {Q} = (Finset.range Q : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Finset.mem_coe,
      Finset.mem_range]
    omega
  rw [cappedPoissonMeasure_def, map_measureReal_apply Measurable.of_discrete (.singleton Q),
    hpre, probReal_compl_eq_one_sub .of_discrete, ← sum_measureReal_singleton, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [poissonMeasure_real_singleton]
  ring

/-- Strictly above the cap (`Q < k`), `cappedPoissonMeasure μ Q` assigns zero mass to `{k}`. -/
@[simp]
theorem cappedPoissonMeasure_real_singleton_of_gt (μ : ℝ≥0) {Q k : ℕ} (hk : Q < k) :
    (cappedPoissonMeasure μ Q).real {k} = 0 := by
  have hpre : (fun n : ℕ ↦ min n Q) ⁻¹' {k} = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [cappedPoissonMeasure_def, map_measureReal_apply Measurable.of_discrete (.singleton k),
    hpre, measureReal_empty]

/-- Upper-tail probability `(cappedPoissonMeasure μ Q).real (Set.Ici k)` for `1 ≤ k ≤ Q`. -/
theorem cappedPoissonMeasure_real_Ici (μ : ℝ≥0) {Q k : ℕ} (hk1 : 1 ≤ k) (hkQ : k ≤ Q) :
    (cappedPoissonMeasure μ Q).real (Set.Ici k) =
      1 - Real.exp (-(μ : ℝ)) * ∑ q ∈ Finset.range k, (μ : ℝ) ^ q / (q.factorial : ℝ) := by
  have hpre : (fun n : ℕ ↦ min n Q) ⁻¹' Set.Ici k = {n : ℕ | k - 1 < n} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [cappedPoissonMeasure_def, map_measureReal_apply Measurable.of_discrete measurableSet_Ici,
    hpre, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma μ (k - 1),
    show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel],
    TauCeti.regularizedGamma_natCast (by omega) μ.coe_nonneg]

/-- Upper-tail probability `(cappedPoissonMeasure μ Q).real (Set.Ici k)` expressed via the
regularized lower incomplete gamma function for `1 ≤ k ≤ Q`. -/
theorem cappedPoissonMeasure_real_Ici_eq_regularizedGamma (μ : ℝ≥0) {Q k : ℕ}
    (hk1 : 1 ≤ k) (hkQ : k ≤ Q) :
    (cappedPoissonMeasure μ Q).real (Set.Ici k) = TauCeti.regularizedGamma k (μ : ℝ) := by
  rw [cappedPoissonMeasure_real_Ici μ hk1 hkQ,
    TauCeti.regularizedGamma_natCast (by omega) μ.coe_nonneg]

/-- Every real-valued function on `ℕ` is integrable with respect to `cappedPoissonMeasure μ Q`. -/
theorem integrable_cappedPoissonMeasure (μ : ℝ≥0) (Q : ℕ) (f : ℕ → ℝ) :
    Integrable f (cappedPoissonMeasure μ Q) := by
  have hae : ∀ᵐ k ∂(cappedPoissonMeasure μ Q), k ∈ Finset.range (Q + 1) := by
    rw [cappedPoissonMeasure_def, ae_map_iff Measurable.of_discrete.aemeasurable .of_discrete]
    refine ae_of_all _ fun n ↦ Finset.mem_range.mpr ?_
    omega
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    ((Finset.range (Q + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ Q)⟩ fun k ↦ ‖f k‖)
    (hae.mono fun k hk ↦ Finset.le_sup' (fun k ↦ ‖f k‖) hk)

/-- Exact expectation expansion under `cappedPoissonMeasure μ Q`:
`∫ k, f k ∂(cappedPoissonMeasure μ Q) =
  Real.exp (-μ) * ∑ K ∈ Finset.range Q, (μ ^ K / K!) * f K +
    (1 - Real.exp (-μ) * ∑ q ∈ Finset.range Q, μ ^ q / q!) * f Q`. -/
theorem integral_cappedPoissonMeasure (μ : ℝ≥0) (Q : ℕ) (f : ℕ → ℝ) :
    ∫ k, f k ∂(cappedPoissonMeasure μ Q) =
      Real.exp (-(μ : ℝ)) * ∑ K ∈ Finset.range Q, ((μ : ℝ) ^ K / (K.factorial : ℝ)) * f K +
        (1 - Real.exp (-(μ : ℝ)) * ∑ q ∈ Finset.range Q, (μ : ℝ) ^ q / (q.factorial : ℝ)) *
          f Q := by
  have hae : ∀ᵐ k ∂(cappedPoissonMeasure μ Q), k ∈ (Finset.range (Q + 1) : Set ℕ) := by
    rw [cappedPoissonMeasure_def, ae_map_iff Measurable.of_discrete.aemeasurable .of_discrete]
    refine ae_of_all _ fun n ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    omega
  have hsum : ∑ K ∈ Finset.range Q, (cappedPoissonMeasure μ Q).real {K} * f K =
      Real.exp (-(μ : ℝ)) * ∑ K ∈ Finset.range Q, ((μ : ℝ) ^ K / (K.factorial : ℝ)) * f K := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [cappedPoissonMeasure_real_singleton_of_lt μ (Finset.mem_range.mp hK)]
    ring
  nth_rw 1 [← Measure.restrict_eq_self_of_ae_mem hae]
  rw [setIntegral_finset (Finset.range (Q + 1))
      (integrable_cappedPoissonMeasure μ Q f).integrableOn,
    Finset.sum_range_succ, cappedPoissonMeasure_real_singleton_self μ Q]
  simp only [smul_eq_mul]
  rw [hsum]

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

/-- Positive witness for `(K, k) = (3, 1)`: the expected nearest radial distance among `3`
independent uniform points in a disk of radius `D > 0` equals `16 / 35 * D`. -/
theorem integral_kthSmallestDist_diskRadial_witness_three_one {D : ℝ} (hD : 0 < D) :
    ∫ ω : Fin 3 → ℝ, kthSmallestDist Finset.univ (fun i ↦ ω i) 1
        ∂(Measure.pi fun _ : Fin 3 ↦ diskRadialMeasure D) =
      16 / 35 * D := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  have hindep : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin 3 ↦ diskRadialMeasure D) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin 3, HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (diskRadialMeasure D)
      (Measure.pi fun _ : Fin 3 ↦ diskRadialMeasure D) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ diskRadialMeasure D) i).map_eq⟩
  rw [integral_kthSmallestDist_diskRadial_id (by omega) (by omega) hD hindep hlaw]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

/-- Positive witness for `(K, k) = (3, 2)`: the expected second-nearest radial distance among `3`
independent uniform points in a disk of radius `D > 0` equals `24 / 35 * D`. -/
theorem integral_kthSmallestDist_diskRadial_witness_three_two {D : ℝ} (hD : 0 < D) :
    ∫ ω : Fin 3 → ℝ, kthSmallestDist Finset.univ (fun i ↦ ω i) 2
        ∂(Measure.pi fun _ : Fin 3 ↦ diskRadialMeasure D) =
      24 / 35 * D := by
  have := isProbabilityMeasure_diskRadialMeasure hD
  have hindep : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin 3 ↦ diskRadialMeasure D) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin 3, HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (diskRadialMeasure D)
      (Measure.pi fun _ : Fin 3 ↦ diskRadialMeasure D) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ diskRadialMeasure D) i).map_eq⟩
  rw [integral_kthSmallestDist_diskRadial_id (by omega) (by omega) hD hindep hlaw]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

/-- Positive normalization witness for `Q = 3`: the singleton masses of `cappedPoissonMeasure μ 3`
over `{0, 1, 2, 3}` sum identically to `1`. -/
theorem cappedPoissonMeasure_witness_normalization_three (μ : ℝ≥0) :
    ∑ k ∈ Finset.range 4, (cappedPoissonMeasure μ 3).real {k} = 1 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [cappedPoissonMeasure_real_singleton_of_lt μ (by omega),
    cappedPoissonMeasure_real_singleton_of_lt μ (by omega),
    cappedPoissonMeasure_real_singleton_of_lt μ (by omega),
    cappedPoissonMeasure_real_singleton_self μ 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

/-- Sharpness witness for `0 < D`: at `D = 0`, `diskRadialMeasure 0` collapses to the zero
measure and fails to be a probability measure. -/
theorem diskRadialMeasure_zero_sharpness :
    diskRadialMeasure 0 = 0 ∧ ¬ IsProbabilityMeasure (diskRadialMeasure 0) := by
  have hzero : diskRadialMeasure 0 = 0 := by
    rw [diskRadialMeasure_def, show (fun x : ℝ ↦ ENNReal.ofReal (diskRadialPDFReal 0 x)) = 0 from
      funext fun x ↦ by
        simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, diskRadialPDFReal_def]
        split_ifs with h
        · linarith [h.1, h.2]
        · exact le_rfl,
      withDensity_zero]
  exact ⟨hzero, fun h ↦ not_isProbabilityMeasure_zero (hzero ▸ h)⟩

/-- Sharpness witness for `k ≤ K`: for `K = 3` and `k = 4`, `kthSmallestDist` is identically `0`
while `orderStatPDFReal 3 4 D` vanishes identically. -/
theorem kthSmallestDist_diskRadial_out_of_range_sharpness (D : ℝ) (ω : Fin 3 → ℝ) :
    kthSmallestDist Finset.univ (fun i ↦ ω i) 4 = 0 ∧ orderStatPDFReal 3 4 D = fun _ ↦ 0 := by
  refine ⟨kthSmallestDist_of_lt (fun i ↦ ω i) (by simp), funext fun x ↦ ?_⟩
  simp [orderStatPDFReal_def]

/-- Sharpness witness for `k ≤ Q`: for `Q = 3` and `0 < μ`,
`(cappedPoissonMeasure μ 3).real (Set.Ici 4)` vanishes whereas the uncapped Poisson upper tail at
`4` is strictly positive. -/
theorem cappedPoissonMeasure_Ici_gt_sharpness {μ : ℝ≥0} (hμ : 0 < μ) :
    (cappedPoissonMeasure μ 3).real (Set.Ici 4) = 0 ∧
      0 < 1 - Real.exp (-(μ : ℝ)) * ∑ q ∈ Finset.range 4, (μ : ℝ) ^ q / (q.factorial : ℝ) := by
  have hpre : (fun n : ℕ ↦ min n 3) ⁻¹' Set.Ici 4 = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
    omega
  refine ⟨?_, ?_⟩
  · rw [cappedPoissonMeasure_def, map_measureReal_apply Measurable.of_discrete measurableSet_Ici,
      hpre, measureReal_empty]
  · rw [← TauCeti.regularizedGamma_natCast (by omega) μ.coe_nonneg]
    exact TauCeti.regularizedGamma_pos (by norm_num) hμ

end ProbabilityTheory

end
