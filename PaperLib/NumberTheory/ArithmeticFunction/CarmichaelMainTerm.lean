module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.SumPrimeReciprocals
import PaperLib.NumberTheory.ArithmeticFunction.MertensFirstAsymptotic
import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError

/-!
# Exponential-Integral Kernel and the Erdős–Pomerance–Schmutz Main-Term Prime Sum

This module establishes the deterministic analytic main term in the second-order normal behavior of
Carmichael's $\lambda$-function (Erdős–Pomerance–Schmutz, 1991):

1. **Exponential-integral kernel asymptotic** (via integration by parts and
   $\gamma = -\int_0^\infty e^{-t} \log t \, dt$):
   $$\int_a^b \frac{u - 1 + e^{-u}}{u^2}\,du = \log b + \gamma - 1 + \frac{1}{b}
     + O\!\left(a + e^{-b}\!\left(\frac{1}{b} + \log b + b + 1\right)\right).$$
2. **General exponential-kernel prime-sum asymptotic**: combining Mertens' first theorem with exact
   constant $-\gamma$ (`PaperLib.NumberTheory.ArithmeticFunction.MertensFirstAsymptotic`), Abel
   summation against Chebyshev's $\vartheta$-function (`abel_sum_primes_Ioc`), and the
   exponential-integral kernel yields, for all real numbers $2 \le y_1 \le L \le y_2$,
   $$L \sum_{q \le y_2} \frac{q \log q}{(q - 1)^2} - \vartheta(y_2)
     + \sum_{y_1 < q \le y_2} e^{-L / (q - 1)} \log q
     = L \left(\log L - 1 + \sum_{q\text{ prime}} \frac{\log q}{(q - 1)^2}\right)
       + O\!\left(\frac{L}{\log y_1} + \frac{L \log(y_2 / y_1)}{(\log y_1)^2}
         + \frac{L}{y_1} + \frac{L^2}{y_2} + \frac{L^2}{y_1} e^{-L / y_1}\right),$$
   together with the Erdős–Pomerance–Schmutz specialization at $L_2 = \log \log N$,
   $L_3 = \log \log \log N$, $y_1 = L_2 / (4 \log L_3)$, and $y_2 = L_2 L_3$.

## References

- P. Erdős, C. Pomerance, and E. Schmutz (1991), *Carmichael's lambda function*, *Acta Arith.*
  **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`).
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

/-! ### Part 1: Exponential-Integral Kernel Asymptotic -/

namespace PaperLib.Real

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Set.Ioi 0) := by
  refine Integrable.mono'
    (g := fun t : ℝ ↦ (2 * t ^ (-(1 / 2 : ℝ)) + t) * Real.exp (-t)) ?_ ?_ ?_
  · simp_rw [add_mul, mul_assoc]
    refine (Integrable.const_mul ?_ 2).add ?_
    · simpa [IntegrableOn, Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < -(1 / 2 : ℝ)) one_pos one_pos
    · simpa [IntegrableOn, Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < (1 : ℝ)) one_pos one_pos
  · exact ((Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := Real.neg_rpow_div_le_log ht.le one_half_pos
      linarith [show -t ^ (-(1 / 2 : ℝ)) / (1 / 2) = -(2 * t ^ (-(1 / 2 : ℝ))) by ring]
    · exact (Real.log_le_self ht.le).trans (le_add_of_nonneg_left (by positivity))

/-- Exact evaluation of the exponential-integral kernel on $(0, b]$:
for every $b > 0$,
$\int_0^b \frac{1 - e^{-u}}{u}\,du = \log b + \gamma - e^{-b} \log b
  + \int_b^\infty (\log u)\,e^{-u}\,du$. -/
theorem integral_one_sub_exp_neg_div_Ioc_eq {b : ℝ} (hb : 0 < b) :
    ∫ u in Set.Ioc 0 b, (1 - Real.exp (-u)) / u =
      Real.log b + Real.eulerMascheroniConstant - Real.exp (-b) * Real.log b +
        ∫ u in Set.Ioi b, Real.log u * Real.exp (-u) := by
  have hint_log : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi 0) :=
    integrableOn_log_mul_exp_neg_Ioi
  have hint_ker : IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 b) := by
    refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · exact ((continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
        continuousOn_id fun u (hu : u ∈ Set.Ioc 0 b) ↦ ne_of_gt hu.1).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Set.Ioc 0 b)
      have hu0 : 0 < u := hu.1
      have hnn : 0 ≤ 1 - Real.exp (-u) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
      have hle : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hu0.le)]
      exact (div_le_one hu0).mpr hle
  have hibp : ∀ δ : ℝ, 0 < δ → δ < b →
      ∫ u in δ..b, (1 - Real.exp (-u)) / u =
        (1 - Real.exp (-b)) * Real.log b - (1 - Real.exp (-δ)) * Real.log δ -
          ∫ u in δ..b, Real.log u * Real.exp (-u) := by
    intro δ hδ hδb
    have hF_deriv : ∀ u ∈ Set.uIcc δ b,
        HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) * Real.log t)
          (Real.exp (-u) * Real.log u + (1 - Real.exp (-u)) / u) u := by
      intro u hu
      rw [Set.uIcc_of_le hδb.le] at hu
      have hu0 : 0 < u := hδ.trans_le hu.1
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
        convert ((hasDerivAt_neg u).exp).const_sub (1 : ℝ) using 1; ring
      have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
      convert h1.mul h2 using 1
      ring
    have hcont1 : ContinuousOn (fun u : ℝ ↦ Real.exp (-u) * Real.log u) (Set.uIcc δ b) := by
      rw [Set.uIcc_of_le hδb.le]
      exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (Real.continuousOn_log.mono fun u hu ↦ (hδ.trans_le hu.1).ne')
    have hcont2 : ContinuousOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.uIcc δ b) := by
      rw [Set.uIcc_of_le hδb.le]
      exact (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
        continuousOn_id fun u hu ↦ (hδ.trans_le hu.1).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont1.add hcont2).intervalIntegrable
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
    have hcomm : ∫ u in δ..b, Real.exp (-u) * Real.log u =
        ∫ u in δ..b, Real.log u * Real.exp (-u) :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    linarith
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ ∫ u in δ..b, (1 - Real.exp (-u)) / u)
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioc 0 b, (1 - Real.exp (-u)) / u)) := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∫ u in δ..b, (1 - Real.exp (-u)) / u =
          ∫ u in Set.Ioc 0 b, (Set.Ioc δ b).indicator (fun u ↦ (1 - Real.exp (-u)) / u) u := by
      filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
      rw [intervalIntegral.integral_of_le hδ.2.le,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hδ.1.le)]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT hb] with δ _
      exact hint_ker.aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hb] with δ _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Set.Ioc 0 b)
      by_cases huδ : u ∈ Set.Ioc δ b
      · rw [Set.indicator_of_mem huδ, Real.norm_eq_abs]
        have hu0 : 0 < u := hu.1
        have hnn : 0 ≤ 1 - Real.exp (-u) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
        have hle : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
        rw [abs_of_nonneg (div_nonneg hnn hu0.le)]; exact (div_le_one hu0).mpr hle
      · simp [huδ]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Set.Ioc 0 b)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with δ hδ
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hδ.2, hu.2⟩)]
  have hlim_log : Tendsto (fun δ : ℝ ↦ ∫ u in δ..b, Real.log u * Real.exp (-u))
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioc 0 b, Real.log u * Real.exp (-u))) := by
    have hint_b : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioc 0 b) :=
      hint_log.mono_set Set.Ioc_subset_Ioi_self
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∫ u in δ..b, Real.log u * Real.exp (-u) =
          ∫ u in Set.Ioc 0 b, (Set.Ioc δ b).indicator (fun u ↦ Real.log u * Real.exp (-u)) u := by
      filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
      rw [intervalIntegral.integral_of_le hδ.2.le,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hδ.1.le)]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ ‖Real.log u * Real.exp (-u)‖) ?_ ?_ hint_b.norm ?_
    · filter_upwards [Ioo_mem_nhdsGT hb] with δ _
      exact hint_b.aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hb] with δ _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      by_cases huδ : u ∈ Set.Ioc δ b
      · rw [Set.indicator_of_mem huδ]
      · rw [Set.indicator_of_notMem huδ, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Set.Ioc 0 b)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with δ hδ
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hδ.2, hu.2⟩)]
  have hlim_bdry : Tendsto (fun δ : ℝ ↦ (1 - Real.exp (-δ)) * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun δ : ℝ ↦ δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun δ : ℝ ↦ 2 * Real.sqrt δ) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuous_sqrt.const_mul 2).continuousAt (x := (0 : ℝ))
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hsq
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ.1,
        abs_of_nonpos (Real.log_nonpos hδ.1.le hδ.2.le)]
      have h1 := Real.neg_rpow_div_le_log hδ.1.le one_half_pos
      have h2 : -Real.log δ ≤ 2 * δ ^ (-(1 / 2 : ℝ)) := by
        linarith [show -δ ^ (-(1 / 2 : ℝ)) / (1 / 2) = -(2 * δ ^ (-(1 / 2 : ℝ))) by ring]
      calc δ * -Real.log δ ≤ δ * (2 * δ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 hδ.1.le
        _ = 2 * (δ ^ (1 : ℝ) * δ ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 2 * Real.sqrt δ := by
            rw [← Real.rpow_add hδ.1, Real.sqrt_eq_rpow]; norm_num
    refine squeeze_zero_norm' ?_ (by simpa using hmul.abs)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ 1 - Real.exp (-δ) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith [hδ.1] : -δ ≤ 0)]
    have hle : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
    rw [abs_of_nonneg hnn, abs_of_pos hδ.1]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hlim_rhs : Tendsto (fun δ : ℝ ↦
      (1 - Real.exp (-b)) * Real.log b - (1 - Real.exp (-δ)) * Real.log δ -
        ∫ u in δ..b, Real.log u * Real.exp (-u))
      (𝓝[>] 0)
      (𝓝 ((1 - Real.exp (-b)) * Real.log b - 0 -
        ∫ u in Set.Ioc 0 b, Real.log u * Real.exp (-u))) :=
    (tendsto_const_nhds.sub hlim_bdry).sub hlim_log
  have heq_lim : ∫ u in Set.Ioc 0 b, (1 - Real.exp (-u)) / u =
      (1 - Real.exp (-b)) * Real.log b - ∫ u in Set.Ioc 0 b, Real.log u * Real.exp (-u) := by
    have hev : (fun δ : ℝ ↦ ∫ u in δ..b, (1 - Real.exp (-u)) / u) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ (1 - Real.exp (-b)) * Real.log b - (1 - Real.exp (-δ)) * Real.log δ -
          ∫ u in δ..b, Real.log u * Real.exp (-u) := by
      filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
      exact hibp δ hδ.1 hδ.2
    have h := tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
    linarith
  have hsplit_Ioi : ∫ u in Set.Ioi 0, Real.log u * Real.exp (-u) =
      (∫ u in Set.Ioc 0 b, Real.log u * Real.exp (-u)) +
        ∫ u in Set.Ioi b, Real.log u * Real.exp (-u) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_log.mono_set Set.Ioc_subset_Ioi_self)
        (hint_log.mono_set (Set.Ioi_subset_Ioi hb.le))]
  have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log
  linarith

/-- Asymptotic evaluation of the Erdős–Pomerance–Schmutz integral kernel:
for $0 < a \le 1 \le b$,
$\bigl|\int_a^b \frac{u - 1 + e^{-u}}{u^2}\,du - (\log b + \gamma - 1 + 1 / b)\bigr|
\le 2 a + e^{-b} (1 / b + \log b + b + 1)$. -/
theorem abs_integral_eps_kernel_sub_le {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) :
    |(∫ u in a..b, (u - 1 + Real.exp (-u)) / u ^ 2) -
        (Real.log b + Real.eulerMascheroniConstant - 1 + 1 / b)| ≤
      2 * a + Real.exp (-b) * (1 / b + Real.log b + b + 1) := by
  have hab : a ≤ b := ha1.trans hb1
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
        ((u * Real.exp (-u) - (1 - Real.exp (-u))) / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := (ha0.trans_le hu.1).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
      convert ((hasDerivAt_neg u).exp).const_sub (1 : ℝ) using 1; ring
    have hdiv := h1.div (hasDerivAt_id u) hu0
    exact hdiv.congr_deriv (by simp only [id_eq]; ring)
  have hcont_d : ContinuousOn (fun u : ℝ ↦ (u * Real.exp (-u) - (1 - Real.exp (-u))) / u ^ 2)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact ((continuousOn_id.mul (Real.continuous_exp.comp continuous_neg).continuousOn).sub
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)).div
      (continuousOn_id.pow 2) fun u hu ↦ pow_ne_zero 2 (ha0.trans_le hu.1).ne'
  have hcont_k : ContinuousOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
      continuousOn_id fun u hu ↦ (ha0.trans_le hu.1).ne'
  have hdecomp : ∫ u in a..b, (u - 1 + Real.exp (-u)) / u ^ 2 =
      ((1 - Real.exp (-b)) / b - (1 - Real.exp (-a)) / a) +
        ∫ u in a..b, (1 - Real.exp (-u)) / u := by
    have hpt : ∀ u ∈ Set.uIcc a b, (u - 1 + Real.exp (-u)) / u ^ 2 =
        (u * Real.exp (-u) - (1 - Real.exp (-u))) / u ^ 2 + (1 - Real.exp (-u)) / u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu0 : u ≠ 0 := (ha0.trans_le hu.1).ne'
      field_simp [hu0]; ring
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add hcont_d.intervalIntegrable hcont_k.intervalIntegrable,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable]
  have hint_ker_b : IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 b) := by
    refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · exact ((continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
        continuousOn_id fun u (hu : u ∈ Set.Ioc 0 b) ↦ ne_of_gt hu.1).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Set.Ioc 0 b)
      have hu0 : 0 < u := hu.1
      have hnn : 0 ≤ 1 - Real.exp (-u) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
      have hle : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hu0.le)]
      exact (div_le_one hu0).mpr hle
  have hsplit_ab : ∫ u in a..b, (1 - Real.exp (-u)) / u =
      (∫ u in Set.Ioc 0 b, (1 - Real.exp (-u)) / u) -
        ∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u := by
    rw [intervalIntegral.integral_of_le hab]
    have hunion : Set.Ioc 0 b = Set.Ioc 0 a ∪ Set.Ioc a b :=
      (Set.Ioc_union_Ioc_eq_Ioc ha0.le hab).symm
    have h := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_ker_b.mono_set (Set.Ioc_subset_Ioc_right hab))
      (hint_ker_b.mono_set (Set.Ioc_subset_Ioc_left ha0.le))
    rw [← hunion] at h; linarith
  have hsmall_a : 0 ≤ ∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u ∧
      ∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u ≤ a := by
    constructor
    · refine setIntegral_nonneg measurableSet_Ioc fun u (hu : u ∈ Set.Ioc 0 a) ↦
        div_nonneg ?_ hu.1.le
      linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -u ≤ 0)]
    · calc ∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u
          ≤ ∫ _ in Set.Ioc 0 a, (1 : ℝ) := by
            refine setIntegral_mono_on (hint_ker_b.mono_set (Set.Ioc_subset_Ioc_right hab))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun u (hu : u ∈ Set.Ioc 0 a) ↦ ?_
            exact (div_le_one hu.1).mpr (by linarith [Real.add_one_le_exp (-u)])
        _ = a := by simp [ha0.le]
  have hbdry_a : 0 ≤ 1 - (1 - Real.exp (-a)) / a ∧ 1 - (1 - Real.exp (-a)) / a ≤ a := by
    have h1 : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
    have h2 : a - a ^ 2 ≤ 1 - Real.exp (-a) := by
      have hexp := Real.add_one_le_exp a
      have hmul : (1 + a) * Real.exp (-a) ≤ 1 := by
        calc (1 + a) * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hinv : Real.exp (-a) ≤ (1 + a)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by linarith : 0 < 1 + a)]; linarith
      have halg : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp [(by linarith : 1 + a ≠ 0)]; ring
      have hcmp : a - a ^ 2 ≤ a / (1 + a) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 + a)]; nlinarith [sq_nonneg a]
      linarith
    constructor
    · linarith [(div_le_one ha0).mpr h1]
    · have hdiv : 1 - a ≤ (1 - Real.exp (-a)) / a := by rw [le_div_iff₀ ha0]; nlinarith
      linarith
  have htail_b : 0 ≤ ∫ u in Set.Ioi b, Real.log u * Real.exp (-u) ∧
      ∫ u in Set.Ioi b, Real.log u * Real.exp (-u) ≤ (b + 1) * Real.exp (-b) := by
    have hint_t : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Ioi b) :=
      (by simpa [IntegrableOn, Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < (1 : ℝ)) one_pos one_pos
        : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Ioi 0)).mono_set
        (Set.Ioi_subset_Ioi hb0.le)
    have hint_val : ∫ u in Set.Ioi b, u * Real.exp (-u) = (b + 1) * Real.exp (-b) := by
      have hderiv_u : ∀ u ∈ Set.Ici b,
          HasDerivAt (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) (u * Real.exp (-u)) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) u := by
          exact (((hasDerivAt_id u).add_const (1 : ℝ)).const_mul (-1)).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by simp only [id_eq]; ring) |>.congr_deriv (by ring)
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
          convert (hasDerivAt_neg u).exp using 1; ring
        exact (h1.mul h2).congr_deriv (by ring)
      have hlim_inf : Tendsto (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using
            tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 : ℝ) one_pos
        have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero
        have h3 : Tendsto (fun t : ℝ ↦ -(t * Real.exp (-t) + Real.exp (-t))) atTop (𝓝 0) := by
          simpa using (h1.add h2).neg
        exact h3.congr fun t ↦ by ring
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_u hint_t hlim_inf
      linarith
    constructor
    · refine setIntegral_nonneg measurableSet_Ioi fun u (hu : b < u) ↦
        mul_nonneg (Real.log_nonneg (hb1.trans hu.le)) (Real.exp_pos _).le
    · rw [← hint_val]
      refine setIntegral_mono_on
        (integrableOn_log_mul_exp_neg_Ioi.mono_set (Set.Ioi_subset_Ioi hb0.le))
        hint_t measurableSet_Ioi fun u (hu : b < u) ↦
          mul_le_mul_of_nonneg_right (Real.log_le_self (hb0.trans hu).le) (Real.exp_pos _).le
  rw [hdecomp, hsplit_ab, integral_one_sub_exp_neg_div_Ioc_eq hb0]
  have hid : ((1 - Real.exp (-b)) / b - (1 - Real.exp (-a)) / a) +
      (Real.log b + Real.eulerMascheroniConstant - Real.exp (-b) * Real.log b +
        (∫ u in Set.Ioi b, Real.log u * Real.exp (-u)) -
        ∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u) -
      (Real.log b + Real.eulerMascheroniConstant - 1 + 1 / b) =
      (1 - (1 - Real.exp (-a)) / a) - (∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u) -
      Real.exp (-b) / b - Real.exp (-b) * Real.log b +
      ∫ u in Set.Ioi b, Real.log u * Real.exp (-u) := by ring
  rw [hid, abs_le]
  have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hexpb_pos : 0 < Real.exp (-b) := Real.exp_pos _
  have h1 : 0 ≤ Real.exp (-b) / b := by positivity
  have h2 : 0 ≤ Real.exp (-b) * Real.log b := by positivity
  have h3 : 0 ≤ (b + 1) * Real.exp (-b) := by positivity
  have hrhs : 2 * a + Real.exp (-b) * (1 / b + Real.log b + b + 1) =
      2 * a + Real.exp (-b) / b + Real.exp (-b) * Real.log b + (b + 1) * Real.exp (-b) := by ring
  rw [hrhs]
  exact ⟨by linarith, by linarith⟩

end PaperLib.Real

/-! ### Part 3: Erdős–Pomerance–Schmutz Main-Term Prime Sum -/

namespace PaperLib.ArithmeticFunction

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

private lemma abel_sum_primes_Ioc {y₁ y₂ : ℝ} (hy₁ : 2 ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    {f df : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Icc y₁ y₂, HasDerivAt f (df t) t)
    (hdf_cont : ContinuousOn df (Set.Icc y₁ y₂)) :
    ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q), f (q : ℝ) * Real.log (q : ℝ) =
      f y₂ * Chebyshev.theta y₂ - f y₁ * Chebyshev.theta y₁ -
        ∫ t in y₁..y₂, Chebyshev.theta t * df t := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := fun t ↦ by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hf_int : IntegrableOn (deriv f) (Set.Icc y₁ y₂) :=
    hdf_cont.integrableOn_Icc.congr_fun (fun t ht ↦ ((hderiv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ y₁) hy₁₂
    (fun t ht ↦ (hderiv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, f (k : ℝ) * c k =
      ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q), f (q : ℝ) * Real.log (q : ℝ) := by
    have hflt : (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q) =
        (Ioc ⌊y₁⌋₊ ⌊y₂⌋₊).filter Nat.Prime := by
      ext q; simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]; tauto
    rw [hflt, sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [c]; split_ifs <;> ring
  rw [← hlhs, habel, hc_sum y₂, hc_sum y₁]
  congr 1
  rw [intervalIntegral.integral_of_le hy₁₂]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [hc_sum t, (hderiv t ⟨ht.1.le, ht.2⟩).deriv, mul_comm]

private lemma eps_window_abel_integral {C_θ L₂ L₃ : ℝ} (hC_θ : 0 < C_θ)
    (htheta : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C_θ * x / (Real.log x) ^ 2)
    (hL2_pos : 0 < L₂) (hL3_100 : 100 ≤ L₃) (hL3_eq : L₃ = Real.log L₂) :
    let y₁ := L₂ / (4 * Real.log L₃)
    let y₂ := L₂ * L₃
    let Q₀ := (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q)
    let f : ℝ → ℝ := fun t ↦ L₂ / t - 1 + Real.exp (-L₂ / t)
    |(∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) -
        (L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁)| ≤
      (5 * C_θ + 10) * (L₂ / L₃) := by
  dsimp only
  set y₁ : ℝ := L₂ / (4 * Real.log L₃)
  set y₂ : ℝ := L₂ * L₃
  set Q₀ : Finset ℕ := (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q)
  let f : ℝ → ℝ := fun t ↦ L₂ / t - 1 + Real.exp (-L₂ / t)
  let df : ℝ → ℝ := fun t ↦ -(L₂ / t ^ 2) * (1 - Real.exp (-L₂ / t))
  have hL3_pos : 0 < L₃ := by linarith
  have hlogL3_ge4 : 4 ≤ Real.log L₃ := by
    have he4 : Real.exp 4 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (4 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4.trans hL3_100)
  have hlogL3_pos : 0 < Real.log L₃ := by linarith
  have h4logL3_le : 4 * Real.log L₃ ≤ L₃ := by
    have hsq := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L₃ by positivity)
    rw [Real.log_sqrt hL3_pos.le] at hsq
    have hsq10 : 10 ≤ Real.sqrt L₃ := by
      rw [Real.le_sqrt (by norm_num) hL3_pos.le]; norm_num; linarith
    have h8sq : 8 * Real.sqrt L₃ ≤ L₃ := by
      have := Real.mul_self_sqrt hL3_pos.le; nlinarith only [this, hsq10]
    linarith
  have hL2_ge : L₃ ^ 3 ≤ L₂ := by
    have h4 := Real.pow_div_factorial_le_exp L₃ hL3_pos.le 4
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    have hexp : Real.exp L₃ = L₂ := by rw [hL3_eq, Real.exp_log hL2_pos]
    rw [hfac, hexp] at h4
    have h3 : 0 ≤ L₃ ^ 3 := by positivity
    nlinarith only [h4, hL3_100, h3]
  have hy₁_ge : L₃ ^ 2 ≤ y₁ := by
    dsimp only [y₁]; rw [le_div_iff₀ (by positivity)]
    calc L₃ ^ 2 * (4 * Real.log L₃) ≤ L₃ ^ 2 * L₃ :=
          mul_le_mul_of_nonneg_left h4logL3_le (by positivity)
      _ = L₃ ^ 3 := by ring
      _ ≤ L₂ := hL2_ge
  have hy₁_ge2 : 2 ≤ y₁ := by nlinarith only [hy₁_ge, hL3_100]
  have hy₁_pos : 0 < y₁ := by linarith
  have hy₁₂ : y₁ ≤ y₂ := by
    dsimp only [y₁, y₂]; rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ L₃ * (4 * Real.log L₃) := by nlinarith only [hL3_100, hlogL3_ge4]
    nlinarith only [h1, hL2_pos]
  have hy₂_ge2 : 2 ≤ y₂ := hy₁_ge2.trans hy₁₂
  have hy₂_pos : 0 < y₂ := by linarith
  have hlogy₁_eq : Real.log y₁ = L₃ - Real.log (4 * Real.log L₃) := by
    dsimp only [y₁]; rw [Real.log_div hL2_pos.ne' (by positivity), ← hL3_eq]
  have hlogy₁_ge : L₃ / 2 ≤ Real.log y₁ := by
    have h := (Real.log_le_log (by positivity) h4logL3_le).trans
      (by linarith : Real.log L₃ ≤ L₃ / 2)
    linarith
  have hlogy₁_pos : 0 < Real.log y₁ := by linarith
  have hlogy₂_ge : L₃ ≤ Real.log y₂ := by
    dsimp only [y₂]; rw [Real.log_mul hL2_pos.ne' hL3_pos.ne', ← hL3_eq]; linarith
  have hf_deriv : ∀ t ∈ Set.Icc y₁ y₂, HasDerivAt f (df t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hy₁_pos.trans_le ht.1).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ L₂ / x) (-L₂ / t ^ 2) t :=
      ((hasDerivAt_inv ht0).const_mul L₂).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ div_eq_mul_inv L₂ x) |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ -L₂ / x) (L₂ / t ^ 2) t :=
      ((hasDerivAt_inv ht0).const_mul (-L₂)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ div_eq_mul_inv (-L₂) x) |>.congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-L₂ / x))
        (Real.exp (-L₂ / t) * (L₂ / t ^ 2)) t := h2.exp
    exact ((h1.sub_const 1).add h3).congr_deriv (by dsimp only [df]; ring)
  have hdf_cont : ContinuousOn df (Set.Icc y₁ y₂) := by
    refine ((continuousOn_const.div (continuousOn_id.pow 2)
      fun t (ht : t ∈ Set.Icc y₁ y₂) ↦ pow_ne_zero 2 (hy₁_pos.trans_le ht.1).ne').neg).mul
      (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id
          fun t (ht : t ∈ Set.Icc y₁ y₂) ↦ (hy₁_pos.trans_le ht.1).ne')))
  have hf_cont : ContinuousOn f (Set.Icc y₁ y₂) := by
    refine ((continuousOn_const.div continuousOn_id
      fun t (ht : t ∈ Set.Icc y₁ y₂) ↦ (hy₁_pos.trans_le ht.1).ne').sub continuousOn_const).add
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id
          fun t (ht : t ∈ Set.Icc y₁ y₂) ↦ (hy₁_pos.trans_le ht.1).ne'))
  have habel := abel_sum_primes_Ioc hy₁_ge2 hy₁₂ hf_deriv hdf_cont
  have hibp_id : ∫ t in y₁..y₂, f t = f y₂ * y₂ - f y₁ * y₁ - ∫ t in y₁..y₂, t * df t := by
    have htf : ∀ t ∈ Set.uIcc y₁ y₂, HasDerivAt (fun x : ℝ ↦ f x * x) (df t * t + f t) t := by
      intro t ht; rw [Set.uIcc_of_le hy₁₂] at ht
      exact ((hf_deriv t ht).mul (hasDerivAt_id t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    have hcont_tdf : ContinuousOn (fun t : ℝ ↦ df t * t) (Set.uIcc y₁ y₂) := by
      rw [Set.uIcc_of_le hy₁₂]; exact hdf_cont.mul continuousOn_id
    have hcont_f : ContinuousOn f (Set.uIcc y₁ y₂) := by rwa [Set.uIcc_of_le hy₁₂]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt htf
      (hcont_tdf.add hcont_f).intervalIntegrable
    rw [intervalIntegral.integral_add hcont_tdf.intervalIntegrable
      hcont_f.intervalIntegrable] at hftc
    have hcomm : ∫ t in y₁..y₂, df t * t = ∫ t in y₁..y₂, t * df t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    linarith
  have hf_bd : ∀ t : ℝ, 0 < t → 0 ≤ f t ∧ f t ≤ L₂ / t := fun t ht ↦ by
    dsimp only [f]
    have h1 : 0 ≤ L₂ / t := by positivity
    have h2 : Real.exp (-L₂ / t) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith)
    have h3 : 1 - L₂ / t ≤ Real.exp (-L₂ / t) := by
      have := Real.add_one_le_exp (-L₂ / t); rw [neg_div] at this ⊢; linarith
    exact ⟨by linarith, by linarith⟩
  have hpartD_abel : |(∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) - ∫ t in y₁..y₂, f t| ≤
      5 * C_θ * (L₂ / L₃) := by
    have hrew : (∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) - ∫ t in y₁..y₂, f t =
        f y₂ * (Chebyshev.theta y₂ - y₂) - f y₁ * (Chebyshev.theta y₁ - y₁) -
          ∫ t in y₁..y₂, (Chebyshev.theta t - t) * df t := by
      have hth_int : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t * df t) volume y₁ y₂ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy₁₂]
        have hth_meas : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
        have hth_bdd : ∀ t ∈ Set.Ioc y₁ y₂, ‖Chebyshev.theta t‖ ≤ 2 * y₂ := fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg t)]
          exact (Chebyshev.theta_le_log4_mul_x (hy₁_pos.trans ht.1).le).trans
            (by nlinarith only [log_four_le_two, ht.1, ht.2, hy₁_pos])
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf_cont
        refine Integrable.mono' (g := fun _ : ℝ ↦ 2 * y₂ * M)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hth_meas.aestronglyMeasurable.mul
            ((hdf_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul]
        exact mul_le_mul (hth_bdd t ht) (hM t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) (by positivity)
      have htdf_int : IntervalIntegrable (fun t : ℝ ↦ t * df t) volume y₁ y₂ :=
        (continuousOn_id.mul hdf_cont).intervalIntegrable_of_Icc hy₁₂
      have hsub_int : ∫ t in y₁..y₂, (Chebyshev.theta t - t) * df t =
          (∫ t in y₁..y₂, Chebyshev.theta t * df t) - ∫ t in y₁..y₂, t * df t := by
        rw [← intervalIntegral.integral_sub hth_int htdf_int]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [habel, hibp_id, hsub_int]; ring
    rw [hrew]
    have hb1 : |f y₂ * (Chebyshev.theta y₂ - y₂)| ≤ C_θ * (L₂ / L₃) := by
      rw [abs_mul, abs_of_nonneg (hf_bd y₂ hy₂_pos).1]
      calc f y₂ * |Chebyshev.theta y₂ - y₂|
          ≤ (L₂ / y₂) * (C_θ * y₂ / (Real.log y₂) ^ 2) :=
            mul_le_mul (hf_bd y₂ hy₂_pos).2 (htheta y₂ hy₂_ge2) (abs_nonneg _) (by positivity)
        _ = C_θ * L₂ / (Real.log y₂) ^ 2 := by field_simp [hy₂_pos.ne']
        _ ≤ C_θ * L₂ / L₃ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL3_pos)
              (pow_le_pow_left₀ hL3_pos.le hlogy₂_ge 2)
        _ ≤ C_θ * (L₂ / L₃) := by
            rw [show C_θ * (L₂ / L₃) = C_θ * L₂ / L₃ by ring]
            exact div_le_div_of_nonneg_left (by positivity) hL3_pos (by nlinarith only [hL3_100])
    have hb2 : |f y₁ * (Chebyshev.theta y₁ - y₁)| ≤ C_θ * (L₂ / L₃) := by
      rw [abs_mul, abs_of_nonneg (hf_bd y₁ hy₁_pos).1]
      calc f y₁ * |Chebyshev.theta y₁ - y₁|
          ≤ (L₂ / y₁) * (C_θ * y₁ / (Real.log y₁) ^ 2) :=
            mul_le_mul (hf_bd y₁ hy₁_pos).2 (htheta y₁ hy₁_ge2) (abs_nonneg _) (by positivity)
        _ = C_θ * L₂ / (Real.log y₁) ^ 2 := by field_simp [hy₁_pos.ne']
        _ ≤ C_θ * L₂ / (L₃ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hlogy₁_ge 2)
        _ = C_θ * (L₂ / L₃) * (4 / L₃) := by ring
        _ ≤ C_θ * (L₂ / L₃) := by
            calc _ ≤ C_θ * (L₂ / L₃) * 1 :=
                  mul_le_mul_of_nonneg_left ((div_le_one hL3_pos).mpr (by linarith)) (by positivity)
              _ = C_θ * (L₂ / L₃) := by ring
    have hb3 : |∫ t in y₁..y₂, (Chebyshev.theta t - t) * df t| ≤ 3 * C_θ * (L₂ / L₃) := by
      have hdom : ∀ t ∈ Set.Ioc y₁ y₂,
          ‖(Chebyshev.theta t - t) * df t‖ ≤ (C_θ * L₂ / (Real.log y₁) ^ 2) * t⁻¹ := fun t ht ↦ by
        have ht0 : 0 < t := hy₁_pos.trans ht.1
        have ht2 : 2 ≤ t := hy₁_ge2.trans ht.1.le
        have hlog_ge : Real.log y₁ ≤ Real.log t := Real.log_le_log hy₁_pos ht.1.le
        rw [Real.norm_eq_abs, abs_mul]
        have hdf_abs : |df t| ≤ L₂ / t ^ 2 := by
          dsimp only [df]
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
          have h1 : 0 ≤ 1 - Real.exp (-L₂ / t) := by
            have hneg : -L₂ / t ≤ 0 := by rw [neg_div]; linarith [div_pos hL2_pos ht0]
            linarith [Real.exp_le_one_iff.mpr hneg]
          have h2 : 1 - Real.exp (-L₂ / t) ≤ 1 := by linarith [Real.exp_pos (-L₂ / t)]
          rw [abs_of_nonneg h1]
          exact mul_le_of_le_one_right (by positivity) h2
        calc |Chebyshev.theta t - t| * |df t|
            ≤ (C_θ * t / (Real.log t) ^ 2) * (L₂ / t ^ 2) :=
              mul_le_mul (htheta t ht2) hdf_abs (abs_nonneg _) (by positivity)
          _ ≤ (C_θ * t / (Real.log y₁) ^ 2) * (L₂ / t ^ 2) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogy₁_pos)
                  (pow_le_pow_left₀ hlogy₁_pos.le hlog_ge 2)) (by positivity)
          _ = (C_θ * L₂ / (Real.log y₁) ^ 2) * t⁻¹ := by field_simp [ht0.ne']
      have hint_dom : IntervalIntegrable
          (fun t : ℝ ↦ (C_θ * L₂ / (Real.log y₁) ^ 2) * t⁻¹) volume y₁ y₂ :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc y₁ y₂) ↦
          (hy₁_pos.trans_le ht.1).ne')).intervalIntegrable_of_Icc hy₁₂
      have hint_abs : |∫ t in y₁..y₂, (Chebyshev.theta t - t) * df t| ≤
          ∫ t in y₁..y₂, (C_θ * L₂ / (Real.log y₁) ^ 2) * t⁻¹ := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le hy₁₂
            (Eventually.of_forall hdom) hint_dom
      have heval : ∫ t in y₁..y₂, (C_θ * L₂ / (Real.log y₁) ^ 2) * t⁻¹ =
          (C_θ * L₂ / (Real.log y₁) ^ 2) * Real.log (y₂ / y₁) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy₁_pos hy₂_pos]
      have hratio : Real.log (y₂ / y₁) ≤ 2 * Real.log L₃ := by
        have hrat_eq : y₂ / y₁ = 4 * L₃ * Real.log L₃ := by
          dsimp only [y₁, y₂]; field_simp [hL2_pos.ne', hlogL3_pos.ne']
        rw [hrat_eq]
        calc Real.log (4 * L₃ * Real.log L₃) ≤ Real.log (L₃ ^ 2) :=
              Real.log_le_log (by positivity) (by nlinarith only [h4logL3_le, hL3_pos])
          _ = 2 * Real.log L₃ := by rw [Real.log_pow, Nat.cast_ofNat]
      calc _ ≤ (C_θ * L₂ / (Real.log y₁) ^ 2) * (2 * Real.log L₃) :=
            hint_abs.trans (heval ▸ mul_le_mul_of_nonneg_left hratio (by positivity))
        _ ≤ (C_θ * L₂ / (L₃ / 2) ^ 2) * (2 * Real.log L₃) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) hlogy₁_ge 2)) (by positivity)
        _ = 2 * C_θ * (L₂ / L₃) * (4 * Real.log L₃ / L₃) := by ring
        _ ≤ 2 * C_θ * (L₂ / L₃) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hL3_pos).mpr h4logL3_le) (by positivity)
        _ ≤ 3 * C_θ * (L₂ / L₃) := by nlinarith only [hC_θ, div_pos hL2_pos hL3_pos]
    calc |f y₂ * (Chebyshev.theta y₂ - y₂) - f y₁ * (Chebyshev.theta y₁ - y₁) -
            ∫ t in y₁..y₂, (Chebyshev.theta t - t) * df t|
        ≤ |f y₂ * (Chebyshev.theta y₂ - y₂) - f y₁ * (Chebyshev.theta y₁ - y₁)| +
            |∫ t in y₁..y₂, (Chebyshev.theta t - t) * df t| := abs_sub _ _
      _ ≤ |f y₂ * (Chebyshev.theta y₂ - y₂)| + |f y₁ * (Chebyshev.theta y₁ - y₁)| +
            |∫ t in y₁..y₂, (Chebyshev.theta t - t) * df t| := by
          have hab := abs_sub (f y₂ * (Chebyshev.theta y₂ - y₂))
            (f y₁ * (Chebyshev.theta y₁ - y₁))
          linarith
      _ ≤ 5 * C_θ * (L₂ / L₃) := by linarith
  set a : ℝ := 1 / L₃
  set b : ℝ := 4 * Real.log L₃
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; exact (div_le_one hL3_pos).mpr (by linarith)
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hsubst : ∫ t in y₁..y₂, f t =
      L₂ * ∫ u in a..b, (u - 1 + Real.exp (-u)) / u ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := a) (b := b) (f := fun u : ℝ ↦ L₂ / u) (f' := fun u : ℝ ↦ -L₂ / u ^ 2)
      (g := f)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le (ha1.trans hb1)] at hu
        have hu0 : u ≠ 0 := (ha0.trans_le hu.1).ne'
        exact ((hasDerivAt_inv hu0).const_mul L₂).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ div_eq_mul_inv L₂ x) |>.congr_deriv (by ring))
      (by
        rw [Set.uIcc_of_le (ha1.trans hb1)]
        exact (continuousOn_const.div (continuousOn_id.pow 2)
          fun u (hu : u ∈ Set.Icc a b) ↦ pow_ne_zero 2 (ha0.trans_le hu.1).ne'))
      (by
        refine hf_cont.mono ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le (ha1.trans hb1)] at hu
        have hu0 : 0 < u := ha0.trans_le hu.1
        refine ⟨div_le_div_of_nonneg_left hL2_pos.le hu0 hu.2, ?_⟩
        calc L₂ / u ≤ L₂ / a := div_le_div_of_nonneg_left hL2_pos.le ha0 hu.1
          _ = y₂ := by dsimp only [a, y₂]; field_simp [hL3_pos.ne'])
    have hga : L₂ / a = y₂ := by dsimp only [a, y₂]; field_simp [hL3_pos.ne']
    have hgb : L₂ / b = y₁ := rfl
    rw [hga, hgb, intervalIntegral.integral_symm y₁ y₂] at hcomp
    have hrew : ∫ u in a..b, (f ∘ fun u : ℝ ↦ L₂ / u) u * (-L₂ / u ^ 2) =
        -(L₂ * ∫ u in a..b, (u - 1 + Real.exp (-u)) / u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (ha1.trans hb1)] at hu
      have hu0 : u ≠ 0 := (ha0.trans_le hu.1).ne'
      dsimp only [Function.comp_apply, f]
      rw [show L₂ / (L₂ / u) = u by field_simp [hL2_pos.ne', hu0],
        show -L₂ / (L₂ / u) = -u by field_simp [hL2_pos.ne', hu0]]
      ring
    linarith
  have hpartE : |(∫ t in y₁..y₂, f t) -
      (L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁)| ≤
      10 * (L₂ / L₃) := by
    rw [hsubst]
    have hmain_eq : L₂ * (Real.log b + Real.eulerMascheroniConstant - 1 + 1 / b) =
        L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁ := by
      have hlogb : Real.log b = L₃ - Real.log y₁ := by rw [hlogy₁_eq]; dsimp only [b]; ring
      have hinvb : L₂ * (1 / b) = y₁ := by dsimp only [b, y₁]; ring
      rw [hlogb]; linarith
    rw [← hmain_eq, ← mul_sub, abs_mul, abs_of_pos hL2_pos]
    have hker := PaperLib.Real.abs_integral_eps_kernel_sub_le ha0 ha1 hb1
    have hexpb : Real.exp (-b) = L₃ ^ (-(4 : ℝ)) := by
      dsimp only [b]; rw [Real.rpow_def_of_pos hL3_pos]; congr 1; ring
    have hexpb_le : Real.exp (-b) * (1 / b + Real.log b + b + 1) ≤ 8 / L₃ := by
      have hpoly : 1 / b + Real.log b + b + 1 ≤ 2 * L₃ := by
        have h1b : 1 / b ≤ 1 := (div_le_one (by linarith)).mpr hb1
        have hlogb : Real.log b ≤ b :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        dsimp only [b] at h1b hlogb ⊢; linarith
      have hexp_inv : Real.exp (-b) ≤ 1 / L₃ ^ 2 := by
        rw [hexpb, Real.rpow_neg hL3_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
        have hsq : 1 ≤ L₃ ^ 2 := by nlinarith only [hL3_100]
        exact inv_anti₀ (sq_pos_of_pos hL3_pos) (by nlinarith only [hsq, sq_nonneg L₃])
      have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb1
      calc Real.exp (-b) * (1 / b + Real.log b + b + 1)
          ≤ (1 / L₃ ^ 2) * (2 * L₃) := mul_le_mul hexp_inv hpoly (by positivity) (by positivity)
        _ = 2 / L₃ := by field_simp [hL3_pos.ne']
        _ ≤ 8 / L₃ := div_le_div_of_nonneg_right (by norm_num) hL3_pos.le
    calc L₂ * |(∫ u in a..b, (u - 1 + Real.exp (-u)) / u ^ 2) -
            (Real.log b + Real.eulerMascheroniConstant - 1 + 1 / b)|
        ≤ L₂ * (2 * a + Real.exp (-b) * (1 / b + Real.log b + b + 1)) :=
          mul_le_mul_of_nonneg_left hker hL2_pos.le
      _ ≤ L₂ * (2 / L₃ + 8 / L₃) := by
          dsimp only [a]
          exact mul_le_mul_of_nonneg_left
            (by linarith [show 2 * (1 / L₃) = 2 / L₃ by ring]) hL2_pos.le
      _ = 10 * (L₂ / L₃) := by ring
  calc |(∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) -
          (L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁)|
      = |((∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) - ∫ t in y₁..y₂, f t) +
          ((∫ t in y₁..y₂, f t) -
            (L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁))| := by
        congr 1; ring
    _ ≤ |(∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) - ∫ t in y₁..y₂, f t| +
          |(∫ t in y₁..y₂, f t) -
            (L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁)| := abs_add_le _ _
    _ ≤ 5 * C_θ * (L₂ / L₃) + 10 * (L₂ / L₃) := add_le_add hpartD_abel hpartE
    _ = (5 * C_θ + 10) * (L₂ / L₃) := by ring

/-- **Erdős–Pomerance–Schmutz deterministic main-term prime sum**:
there exist $C > 0$ and $N_0 \in \mathbb{N}$ such that for every $N \ge N_0$, with
$L_2 = \log \log N$, $L_3 = \log \log \log N$, $y_1 = L_2 / (4 \log L_3)$, and $y_2 = L_2 L_3$,
$$\left|L_2 \sum_{q \le y_2} \frac{q \log q}{(q - 1)^2} - \vartheta(y_2)
  + \sum_{y_1 < q \le y_2} e^{-L_2 / (q - 1)} \log q
  - L_2 \left(L_3 - 1 + \sum_{q\text{ prime}} \frac{\log q}{(q - 1)^2}\right)\right|
  \le C \frac{L_2}{L_3}.$$ -/
theorem exists_abs_eps_main_sum_sub_le :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L₂ := Real.log (Real.log (N : ℝ))
      let L₃ := Real.log L₂
      let y₁ := L₂ / (4 * Real.log L₃)
      let y₂ := L₂ * L₃
      |L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
          Chebyshev.theta y₂ +
          (∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
            Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) -
          L₂ * (L₃ - 1 + ∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0)| ≤
        C * (L₂ / L₃) := by
  obtain ⟨C_m, hC_m, hmert⟩ :=
    PaperLib.Nat.exists_abs_sum_primesLE_log_div_sub_one_sub_log_add_gamma_le
  obtain ⟨C_θ, hC_θ, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le 2
  have hL2_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hL3_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL2_top
  have hev : ∀ᶠ N : ℕ in atTop,
      1 < Real.log (Real.log (N : ℝ)) ∧ 100 ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
    (hL2_top.eventually_gt_atTop 1).and (hL3_top.eventually_ge_atTop 100)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨2 * C_m + 6 * C_θ + 100, by positivity, N₀, fun N hN ↦ ?_⟩
  dsimp only
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  set L₃ : ℝ := Real.log L₂
  set y₁ : ℝ := L₂ / (4 * Real.log L₃)
  set y₂ : ℝ := L₂ * L₃
  have hL2_gt1 : 1 < L₂ := (hN₀ N hN).1
  have hL2_pos : 0 < L₂ := zero_lt_one.trans hL2_gt1
  have hL3_100 : 100 ≤ L₃ := (hN₀ N hN).2
  have hL3_pos : 0 < L₃ := by linarith
  have hlogL3_pos : 0 < Real.log L₃ := Real.log_pos (by linarith)
  have hlogL3_ge4 : 4 ≤ Real.log L₃ := by
    have he4 : Real.exp 4 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (4 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4.trans hL3_100)
  have h4logL3_le : 4 * Real.log L₃ ≤ L₃ := by
    have hsq := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L₃ by positivity)
    rw [Real.log_sqrt hL3_pos.le] at hsq
    have hsq10 : 10 ≤ Real.sqrt L₃ := by
      rw [Real.le_sqrt (by norm_num) hL3_pos.le]; norm_num; linarith
    have h8sq : 8 * Real.sqrt L₃ ≤ L₃ := by
      have := Real.mul_self_sqrt hL3_pos.le; nlinarith
    linarith
  have hL2_eq : L₂ = Real.exp L₃ := (Real.exp_log hL2_pos).symm
  have hL2_ge : L₃ ^ 3 ≤ L₂ := by
    have h4 : L₃ ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp L₃ :=
      Real.pow_div_factorial_le_exp L₃ hL3_pos.le 4
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hfac, ← hL2_eq] at h4
    nlinarith [pow_pos hL3_pos 3]
  have hy₁_ge : L₃ ^ 2 ≤ y₁ := by
    dsimp only [y₁]
    rw [le_div_iff₀ (by positivity)]
    calc L₃ ^ 2 * (4 * Real.log L₃) ≤ L₃ ^ 2 * L₃ :=
          mul_le_mul_of_nonneg_left h4logL3_le (by positivity)
      _ = L₃ ^ 3 := by ring
      _ ≤ L₂ := hL2_ge
  have hy₁_ge2 : 2 ≤ y₁ := by nlinarith
  have hy₁_pos : 0 < y₁ := by linarith
  have hy₁₂ : y₁ ≤ y₂ := by
    dsimp only [y₁, y₂]; rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ L₃ * (4 * Real.log L₃) := by nlinarith only [hL3_100, hlogL3_ge4]
    nlinarith only [h1, hL2_pos]
  have hy₂_ge2 : 2 ≤ y₂ := hy₁_ge2.trans hy₁₂
  have hy₂_pos : 0 < y₂ := by linarith
  have hlogy₁_eq : Real.log y₁ = L₃ - Real.log (4 * Real.log L₃) := by
    dsimp only [y₁]; rw [Real.log_div hL2_pos.ne' (by positivity)]
  have hlog4logL3_le : Real.log (4 * Real.log L₃) ≤ L₃ / 2 :=
    (Real.log_le_log (by positivity) h4logL3_le).trans (by linarith)
  have hlogy₁_ge : L₃ / 2 ≤ Real.log y₁ := by linarith
  have hlogy₁_pos : 0 < Real.log y₁ := by linarith
  have hlogy₂_ge : L₃ ≤ Real.log y₂ := by
    dsimp only [y₂]; rw [Real.log_mul hL2_pos.ne' hL3_pos.ne']; linarith
  -- Part A: tail of ∑_{q prime} log q / (q - 1)^2
  let g_eps : ℕ → ℝ := fun q ↦ if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0
  have hg_nn : ∀ q : ℕ, 0 ≤ g_eps q := fun q ↦ by
    dsimp only [g_eps]; split_ifs with hq
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)) (sq_nonneg _)
    · exact le_rfl
  have hg_sum : Summable g_eps := by
    refine ((ArithmeticFunction.summable_prime_gt_log_div_sq 0).mul_left 4).of_nonneg_of_le
      hg_nn fun q ↦ ?_
    dsimp only [g_eps]
    by_cases hqp : q.Prime
    · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqp h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hqp, hq0⟩ h)]
      have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
      rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hq0)]
      nlinarith only [hlog_nn, hq2, sq_nonneg ((q : ℝ) - 2)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqp),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hqp)]; norm_num
  have hpartA : |L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
      L₂ * ∑' q : ℕ, g_eps q| ≤ 32 * (L₂ / L₃) := by
    rw [← mul_sub, abs_mul, abs_of_pos hL2_pos]
    have hheq : ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 =
        ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, g_eps q :=
      sum_congr rfl fun q hq ↦ by simp [g_eps, (Nat.mem_primesLE.mp hq).2]
    have hdiff_nn : 0 ≤ (∑' q : ℕ, g_eps q) - ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, g_eps q := by
      linarith [hg_sum.sum_le_tsum (Nat.primesLE ⌊y₂⌋₊) fun q _ ↦ hg_nn q]
    have htail : (∑' q : ℕ, g_eps q) - ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, g_eps q ≤ 32 / y₂ := by
      have hsub_tsum : (∑' q : ℕ, g_eps q) - ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, g_eps q =
          ∑' q : ℕ, if q ∉ Nat.primesLE ⌊y₂⌋₊ then g_eps q else 0 := by
        have h1 := hg_sum.sum_add_tsum_compl (s := Nat.primesLE ⌊y₂⌋₊)
        have h2 : ∑' (x : ↥((Nat.primesLE ⌊y₂⌋₊ : Set ℕ)ᶜ)), g_eps x =
            ∑' q : ℕ, if q ∉ Nat.primesLE ⌊y₂⌋₊ then g_eps q else 0 := by
          rw [tsum_subtype ((Nat.primesLE ⌊y₂⌋₊ : Set ℕ)ᶜ) g_eps]
          refine tsum_congr fun q ↦ ?_
          by_cases hq : q ∈ Nat.primesLE ⌊y₂⌋₊ <;> simp [Set.indicator, hq]
        linarith
      rw [hsub_tsum]
      have hle_pt : ∀ q : ℕ, (if q ∉ Nat.primesLE ⌊y₂⌋₊ then g_eps q else 0) ≤
          4 * (if q.Prime ∧ y₂ < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0) := by
        intro q
        by_cases hq : q ∈ Nat.primesLE ⌊y₂⌋₊
        · simp only [hq, not_true_eq_false, ↓reduceIte]; split_ifs <;> positivity
        · simp only [hq, not_false_eq_true, ↓reduceIte, g_eps]
          by_cases hpr : q.Prime
          · have hgt : y₂ < (q : ℝ) := by
              rw [Nat.mem_primesLE, not_and_or] at hq
              rcases hq with hnotle | hnotpr
              · exact (Nat.lt_floor_add_one y₂).trans_le (by exact_mod_cast Nat.lt_of_not_ge hnotle)
              · exact absurd hpr hnotpr
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
            have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
            simp only [hpr, hgt, and_self, ↓reduceIte]
            rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hq0)]
            nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q), sq_nonneg ((q : ℝ) - 2)]
          · simp [hpr]
      have hsum_ind : Summable (fun q : ℕ ↦ if q ∉ Nat.primesLE ⌊y₂⌋₊ then g_eps q else 0) :=
        hg_sum.of_nonneg_of_le
          (fun q ↦ by by_cases h : q ∉ Nat.primesLE ⌊y₂⌋₊ <;> simp [h, hg_nn q])
          (fun q ↦ by by_cases h : q ∉ Nat.primesLE ⌊y₂⌋₊ <;> simp [h, hg_nn q])
      calc _ ≤ ∑' q : ℕ,
              4 * (if q.Prime ∧ y₂ < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0) :=
            hsum_ind.tsum_le_tsum hle_pt
              ((ArithmeticFunction.summable_prime_gt_log_div_sq y₂).mul_left 4)
        _ = 4 * ∑' q : ℕ,
              (if q.Prime ∧ y₂ < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0) :=
            tsum_mul_left
        _ ≤ 4 * (4 * Real.log 4 / y₂) :=
            mul_le_mul_of_nonneg_left
              (ArithmeticFunction.tsum_prime_gt_log_div_sq_le hy₂_pos) (by norm_num)
        _ ≤ 32 / y₂ := by
            rw [show 4 * (4 * Real.log 4 / y₂) = (16 * Real.log 4) / y₂ by ring]
            exact div_le_div_of_nonneg_right (by linarith [log_four_le_two]) hy₂_pos.le
    rw [hheq, abs_sub_comm, abs_of_nonneg hdiff_nn]
    calc L₂ * ((∑' q : ℕ, g_eps q) - ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, g_eps q)
        ≤ L₂ * (32 / y₂) := mul_le_mul_of_nonneg_left htail hL2_pos.le
      _ = 32 / L₃ := by dsimp only [y₂]; field_simp [hL2_pos.ne', hL3_pos.ne']
      _ ≤ 32 * (L₂ / L₃) := by
          rw [show 32 * (L₂ / L₃) = (32 * L₂) / L₃ by ring]
          exact div_le_div_of_nonneg_right (by nlinarith) hL3_pos.le
  -- Algebraic split
  let Q₀ := (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q)
  have hsplit_q : ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 =
      (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) +
        (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1)) +
        ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) := by
    have h1 : ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 =
        (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) +
          ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q hq ↦ ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
      field_simp [(by linarith : (q : ℝ) - 1 ≠ 0)]; ring
    have h2 : ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) =
        (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1)) +
          ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) := by
      rw [← sum_filter_add_sum_filter_not (Nat.primesLE ⌊y₂⌋₊) (fun q ↦ q ≤ ⌊y₁⌋₊)]
      congr 1
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext q; simp only [mem_filter, Nat.mem_primesLE]
        have hfl : ⌊y₁⌋₊ ≤ ⌊y₂⌋₊ := Nat.floor_mono hy₁₂
        exact ⟨fun ⟨⟨_, hpr⟩, hle⟩ ↦ ⟨hle, hpr⟩, fun ⟨hle, hpr⟩ ↦ ⟨⟨hle.trans hfl, hpr⟩, hle⟩⟩
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext q; simp only [Q₀, mem_filter, not_le]
    linarith
  have htheta_split : Chebyshev.theta y₂ = Chebyshev.theta y₁ +
      ∑ q ∈ Q₀, Real.log (q : ℝ) := by
    have hth : ∀ x : ℝ, Chebyshev.theta x = ∑ q ∈ Nat.primesLE ⌊x⌋₊, Real.log (q : ℝ) := fun x ↦ by
      rw [Chebyshev.theta_eq_sum_Icc]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hq⟩, hp⟩ ↦ ⟨hq, hp⟩, fun ⟨hq, hp⟩ ↦ ⟨⟨Nat.zero_le _, hq⟩, hp⟩⟩
    rw [hth y₂, hth y₁, ← sum_filter_add_sum_filter_not (Nat.primesLE ⌊y₂⌋₊) (fun q ↦ q ≤ ⌊y₁⌋₊)]
    congr 1
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [mem_filter, Nat.mem_primesLE]
      have hfl : ⌊y₁⌋₊ ≤ ⌊y₂⌋₊ := Nat.floor_mono hy₁₂
      exact ⟨fun ⟨⟨_, hpr⟩, hle⟩ ↦ ⟨hle, hpr⟩, fun ⟨hle, hpr⟩ ↦ ⟨⟨hle.trans hfl, hpr⟩, hle⟩⟩
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Q₀, mem_filter, not_le]
  -- Part B1 & B2
  have hpartB1 : |L₂ * (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1)) -
      L₂ * (Real.log y₁ - Real.eulerMascheroniConstant)| ≤ 2 * C_m * (L₂ / L₃) := by
    rw [← mul_sub, abs_mul, abs_of_pos hL2_pos]
    calc L₂ * |(∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1)) -
            (Real.log y₁ - Real.eulerMascheroniConstant)|
        ≤ L₂ * (C_m / Real.log y₁) := mul_le_mul_of_nonneg_left (hmert y₁ hy₁_ge2) hL2_pos.le
      _ ≤ L₂ * (C_m / (L₃ / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC_m.le (by positivity) hlogy₁_ge)
            hL2_pos.le
      _ = 2 * C_m * (L₂ / L₃) := by ring
  have hpartB2 : |Chebyshev.theta y₁ - y₁| ≤ C_θ * (L₂ / L₃) := by
    calc |Chebyshev.theta y₁ - y₁| ≤ C_θ * y₁ / (Real.log y₁) ^ 2 := htheta y₁ hy₁_ge2
      _ ≤ C_θ * y₁ / (L₃ / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hlogy₁_ge 2)
      _ ≤ C_θ * L₂ / (L₃ / 2) ^ 2 := by
          have hy₁_le_L₂ : y₁ ≤ L₂ := div_le_self hL2_pos.le (by linarith)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy₁_le_L₂ hC_θ.le)
            (by positivity)
      _ = C_θ * (L₂ / L₃) * (4 / L₃) := by ring
      _ ≤ C_θ * (L₂ / L₃) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hL3_pos).mpr (by linarith)) (by positivity)
      _ = C_θ * (L₂ / L₃) := by ring
  -- Part C: replace q - 1 by q on Q₀
  let f : ℝ → ℝ := fun t ↦ L₂ / t - 1 + Real.exp (-L₂ / t)
  have hpartC_shift : |(∑ q ∈ Q₀, (L₂ / ((q : ℝ) - 1) - 1 + Real.exp (-L₂ / ((q : ℝ) - 1))) *
      Real.log (q : ℝ)) - ∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)| ≤ 16 * (L₂ / L₃) := by
    rw [← sum_sub_distrib]
    have hpt : ∀ q ∈ Q₀,
        |(L₂ / ((q : ℝ) - 1) - 1 + Real.exp (-L₂ / ((q : ℝ) - 1))) * Real.log (q : ℝ) -
            f (q : ℝ) * Real.log (q : ℝ)| ≤
          2 * L₂ * (if q.Prime ∧ y₁ < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0) := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqP, hqgt⟩
      have hpr := (Nat.mem_primesLE.mp hqP).2
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
      have hq_gt_y1 : y₁ < (q : ℝ) :=
        (Nat.lt_floor_add_one y₁).trans_le (by exact_mod_cast hqgt)
      simp only [hpr, hq_gt_y1, and_self, ↓reduceIte]
      rw [← sub_mul, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg q)]
      set u : ℝ := L₂ / ((q : ℝ) - 1)
      set v : ℝ := L₂ / (q : ℝ)
      have hv_le_u : v ≤ u :=
        div_le_div_of_nonneg_left hL2_pos.le (by linarith) (by linarith)
      have hexp_lip : Real.exp (-v) - Real.exp (-u) ≤ u - v ∧
          0 ≤ Real.exp (-v) - Real.exp (-u) := by
        have h1 : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-v) - Real.exp (-u) = Real.exp (-v) * (1 - Real.exp (-(u - v))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have h3 : 1 - Real.exp (-(u - v)) ≤ u - v := by linarith [Real.add_one_le_exp (-(u - v))]
        have h4 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have : 0 ≤ v := by dsimp [v]; positivity
          linarith)
        have h5 : 0 ≤ 1 - Real.exp (-(u - v)) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -(u - v) ≤ 0)]
        exact ⟨by rw [h2]; exact (mul_le_of_le_one_left h5 h4).trans h3, by linarith⟩
      have hf_diff : |(u - 1 + Real.exp (-u)) - (v - 1 + Real.exp (-v))| ≤ u - v := by
        rw [show (u - 1 + Real.exp (-u)) - (v - 1 + Real.exp (-v)) =
          (u - v) - (Real.exp (-v) - Real.exp (-u)) by ring,
          abs_of_nonneg (by linarith)]
        linarith
      have huv_le : u - v ≤ 2 * L₂ / (q : ℝ) ^ 2 := by
        dsimp only [u, v]
        rw [show L₂ / ((q : ℝ) - 1) - L₂ / (q : ℝ) = L₂ / ((q : ℝ) * ((q : ℝ) - 1)) by
          field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]; ring]
        have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        rw [div_le_div_iff₀ (mul_pos hq_pos hq1_pos) (sq_pos_of_pos hq_pos)]
        nlinarith only [hL2_pos, hq2, sq_nonneg ((q : ℝ) - 2)]
      have hf_eq : f (q : ℝ) = v - 1 + Real.exp (-v) := by
        dsimp only [f, v]; congr 2; ring
      have hu_eq : L₂ / ((q : ℝ) - 1) - 1 + Real.exp (-L₂ / ((q : ℝ) - 1)) =
          u - 1 + Real.exp (-u) := by dsimp only [u]; congr 2; ring
      rw [hf_eq, hu_eq]
      exact (mul_le_mul_of_nonneg_right (hf_diff.trans huv_le)
        (Real.log_natCast_nonneg q)).trans_eq (by ring)
    calc _ ≤ ∑ q ∈ Q₀, 2 * L₂ *
            (if q.Prime ∧ y₁ < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt)
      _ = 2 * L₂ * ∑ q ∈ Q₀,
            (if q.Prime ∧ y₁ < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0) :=
          (mul_sum _ _ _).symm
      _ ≤ 2 * L₂ * (4 * Real.log 4 / y₁) :=
          mul_le_mul_of_nonneg_left
            (((ArithmeticFunction.summable_prime_gt_log_div_sq y₁).sum_le_tsum Q₀
              fun _ _ ↦ by split_ifs <;> positivity).trans
              (ArithmeticFunction.tsum_prime_gt_log_div_sq_le hy₁_pos)) (by positivity)
      _ ≤ 2 * L₂ * (8 / y₁) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith [log_four_le_two]) hy₁_pos.le)
            (by positivity)
      _ = 64 * Real.log L₃ := by
          dsimp only [y₁]; field_simp [hL2_pos.ne', hlogL3_pos.ne']; ring
      _ ≤ 16 * L₃ := by linarith
      _ ≤ 16 * (L₂ / L₃) := by
          have : L₃ ^ 2 ≤ L₂ := by nlinarith [hL2_ge]
          rw [show 16 * (L₂ / L₃) = (16 * L₂) / L₃ by ring, le_div_iff₀ hL3_pos]; nlinarith
  -- Parts D & E: Abel summation and integral evaluation
  have hpartDE := eps_window_abel_integral hC_θ htheta hL2_pos hL3_100 rfl
  -- Final assembly
  have hQ0_comb : L₂ * (∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)) -
      (∑ q ∈ Q₀, Real.log (q : ℝ)) +
      (∑ q ∈ Q₀, Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) =
      ∑ q ∈ Q₀, (L₂ / ((q : ℝ) - 1) - 1 + Real.exp (-L₂ / ((q : ℝ) - 1))) *
        Real.log (q : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have htotal_id :
      L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
        Chebyshev.theta y₂ +
        (∑ q ∈ Q₀, Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) -
        L₂ * (L₃ - 1 + ∑' q : ℕ, g_eps q) =
      (L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
        L₂ * ∑' q : ℕ, g_eps q) +
      (L₂ * (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1)) -
        L₂ * (Real.log y₁ - Real.eulerMascheroniConstant)) -
      (Chebyshev.theta y₁ - y₁) +
      ((∑ q ∈ Q₀, (L₂ / ((q : ℝ) - 1) - 1 + Real.exp (-L₂ / ((q : ℝ) - 1))) *
          Real.log (q : ℝ)) - ∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) +
      ((∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) -
        (L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁)) := by
    rw [hsplit_q, htheta_split]
    have hmul : L₂ * ((∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) +
        (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1)) +
        ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)) =
        L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) +
        L₂ * (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) / ((q : ℝ) - 1)) +
        L₂ * (∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)) := by ring
    rw [hmul]; linarith [hQ0_comb]
  change |L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
      Chebyshev.theta y₂ + (∑ q ∈ Q₀, Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) -
      L₂ * (L₃ - 1 + ∑' q : ℕ, g_eps q)| ≤ _
  rw [htotal_id]
  have htri5 : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ,
      |x₁ + x₂ - x₃ + x₄ + x₅| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| := by
    intro x₁ x₂ x₃ x₄ x₅
    calc _ ≤ |x₁ + x₂ - x₃ + x₄| + |x₅| := abs_add_le _ _
      _ ≤ |x₁ + x₂ - x₃| + |x₄| + |x₅| := by linarith [abs_add_le (x₁ + x₂ - x₃) x₄]
      _ ≤ |x₁ + x₂| + |x₃| + |x₄| + |x₅| := by linarith [abs_sub (x₁ + x₂) x₃]
      _ ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| := by linarith [abs_add_le x₁ x₂]
  refine (htri5 _ _ _ _ _).trans ?_
  have hpartDE' : |(∑ q ∈ Q₀, f (q : ℝ) * Real.log (q : ℝ)) -
      (L₂ * (L₃ - Real.log y₁ + Real.eulerMascheroniConstant - 1) + y₁)| ≤
      (5 * C_θ + 10) * (L₂ / L₃) := hpartDE
  linarith [show (2 * C_m + 6 * C_θ + 100) * (L₂ / L₃) =
    32 * (L₂ / L₃) + 2 * C_m * (L₂ / L₃) + C_θ * (L₂ / L₃) + 16 * (L₂ / L₃) +
      (5 * C_θ + 10) * (L₂ / L₃) + 42 * (L₂ / L₃) by ring,
    show 0 ≤ 42 * (L₂ / L₃) by positivity]

end PaperLib.ArithmeticFunction
