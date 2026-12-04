module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Probability.Concentration.KmtEmpiricalBridge
public import PaperLib.Statistics.GoodnessOfFit.AndersonDarlingCdf
public import PaperLib.Statistics.GoodnessOfFit.AndersonDarlingSeries
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid.Defs
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Anderson–Darling Goodness-of-Fit Statistic and Karhunen–Loève Convergence

This module defines the one-sample Anderson–Darling goodness-of-fit statistics
`Statistics.andersonDarlingUniformStat` and `Statistics.andersonDarlingStat`, proves the
probability-integral-transform reduction for atomless probability measures, establishes exact
finite-sample unbiasedness `E[A_m^2] = 1`, and proves weak convergence in distribution to the
Karhunen–Loève series `Statistics.andersonDarlingLimitRV` via the orthonormal weighted shifted
Legendre basis `Statistics.andersonDarlingLegendreBasis`, Bessel's inequality, a uniform `L¹`
truncation bound, the multivariate CLT, and Lévy's continuity theorem (all under standard Lean
axioms `propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Statistics

/-! ### 1. Anderson–Darling Statistics, PIT Reduction, and Finite-Sample Unbiasedness -/

section Definitions

/-- Uniform-space Anderson–Darling quadratic empirical distribution function statistic
$A_m^2(u) = m \int_0^1 \frac{(F_m(t) - t)^2}{t(1-t)}\,dt$. -/
def andersonDarlingUniformStat {m : ℕ} [NeZero m] (u : Fin m → ℝ) : ℝ :=
  (m : ℝ) * ∫ t in Ioo (0 : ℝ) 1, (empiricalCdfOfFintype u t - t) ^ 2 / (t * (1 - t))

theorem andersonDarlingUniformStat_def {m : ℕ} [NeZero m] (u : Fin m → ℝ) :
    andersonDarlingUniformStat u =
      (m : ℝ) * ∫ t in Ioo (0 : ℝ) 1, (empiricalCdfOfFintype u t - t) ^ 2 / (t * (1 - t)) := by
  rfl

theorem andersonDarlingUniformStat_nonneg {m : ℕ} [NeZero m] (u : Fin m → ℝ) :
    0 ≤ andersonDarlingUniformStat u :=
  mul_nonneg (Nat.cast_nonneg m) <| setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
    div_nonneg (sq_nonneg _) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))

/-- Anderson–Darling goodness-of-fit statistic for a Borel probability measure $Q$:
$A_m^2(y; Q) = m \int_{\mathbb{R}} \frac{(F_m(x) - F_Q(x))^2}{F_Q(x)(1 - F_Q(x))}\,dQ(x)$. -/
def andersonDarlingStat (Q : Measure ℝ) {m : ℕ} [NeZero m] (y : Fin m → ℝ) : ℝ :=
  (m : ℝ) * ∫ x, (empiricalCdfOfFintype y x - cdf Q x) ^ 2 / (cdf Q x * (1 - cdf Q x)) ∂Q

theorem andersonDarlingStat_def (Q : Measure ℝ) {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    andersonDarlingStat Q y =
      (m : ℝ) * ∫ x, (empiricalCdfOfFintype y x - cdf Q x) ^ 2 / (cdf Q x * (1 - cdf Q x)) ∂Q := by
  rfl

theorem andersonDarlingStat_nonneg (Q : Measure ℝ) {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    0 ≤ andersonDarlingStat Q y :=
  mul_nonneg (Nat.cast_nonneg m) <| integral_nonneg fun x ↦
    div_nonneg (sq_nonneg _) (mul_nonneg (cdf_nonneg Q x) (sub_nonneg.mpr (cdf_le_one Q x)))

/-- Probability-integral-transform reduction of `andersonDarlingStat Q y` to
`andersonDarlingUniformStat (fun j ↦ cdf Q (y j))` for atomless probability measures $Q$. -/
theorem andersonDarlingStat_eq_andersonDarlingUniformStat (Q : Measure ℝ)
    [IsProbabilityMeasure Q] [NullSingletonClass Q] {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    andersonDarlingStat Q y = andersonDarlingUniformStat (fun j ↦ cdf Q (y j)) := by
  have hmap := Measure.cdf_map_eq_volume_restrict Q
  have hm := (cdf Q).mono.measurable
  have hAE : ∀ᵐ x ∂Q, ∀ j : Fin m, cdf Q x ≠ cdf Q (y j) := ae_all_iff.mpr fun j ↦ by
    rw [ae_iff, show {a | ¬cdf Q a ≠ cdf Q (y j)} = cdf Q ⁻¹' {cdf Q (y j)} from by ext; simp,
      ← Measure.map_apply hm (measurableSet_singleton _), hmap,
      Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  have hae : (fun x ↦ (empiricalCdfOfFintype y x - cdf Q x) ^ 2 / (cdf Q x * (1 - cdf Q x))) =ᵐ[Q]
      fun x ↦ (empiricalCdfOfFintype (fun j ↦ cdf Q (y j)) (cdf Q x) - cdf Q x) ^ 2 /
        (cdf Q x * (1 - cdf Q x)) := by
    filter_upwards [hAE] with x hx
    simp only [empiricalCdfOfFintype_apply]
    congr 4
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hyx : y j ≤ x
    · simp [hyx, (cdf Q).mono hyx]
    · rw [indicator_of_notMem (mt mem_Iic.mp hyx), indicator_of_notMem (mt mem_Iic.mp fun h ↦
        hx j (le_antisymm ((cdf Q).mono (not_le.mp hyx).le) h))]
  have hm_u : Measurable fun t : ℝ ↦
      (empiricalCdfOfFintype (fun j ↦ cdf Q (y j)) t - t) ^ 2 / (t * (1 - t)) :=
    (((empiricalCdfOfFintype _).mono.measurable.sub measurable_id).pow_const 2).div
      (measurable_id.mul (measurable_const.sub measurable_id))
  rw [andersonDarlingStat_def, andersonDarlingUniformStat_def, integral_congr_ae hae,
    ← integral_map hm.aemeasurable hm_u.aestronglyMeasurable, hmap,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma uniformUnit_ae_Ioo_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {U : Fin m → Ω → ℝ} (hU : ∀ i, HasLaw (U i) uniformUnitMeasure P) :
    ∀ᵐ ω ∂P, ∀ i : Fin m, U i ω ∈ Set.Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun i ↦ by
  rw [ae_iff, (hU i).measure_eq (p := fun u : ℝ ↦ u ∉ Set.Ioo (0 : ℝ) 1)
      measurableSet_Ioo.compl,
    show {u : ℝ | u ∉ Set.Ioo (0 : ℝ) 1} = (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
    uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioo.compl]
  refine measure_mono_null (fun u ⟨hu_not, hu0, hu1⟩ ↦ ?_)
    ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
  rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu_not
  exact hu_not.imp (fun h ↦ le_antisymm h hu0) (fun h ↦ le_antisymm hu1 h)

private lemma integrableOn_andersonDarlingUniform_integrand {m : ℕ} [NeZero m] {u : Fin m → ℝ}
    (hu : ∀ i : Fin m, u i ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ (empiricalCdfOfFintype u t - t) ^ 2 / (t * (1 - t)))
      (Set.Ioo 0 1) := by
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have ha0 : 0 < a := (Finset.lt_inf'_iff _).mpr fun i _ ↦ (hu i).1
  have hb1 : b < 1 := (Finset.sup'_lt_iff _).mpr fun i _ ↦ (hu i).2
  have hab : a ≤ b := (Finset.inf'_le u (Finset.mem_univ 0)).trans
    (Finset.le_sup' u (Finset.mem_univ 0))
  let M : ℝ := max (1 / (1 - a)) (max (1 / b) (1 / min (a * (1 - a)) (b * (1 - b))))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      (empiricalCdfOfFintype u t - t) ^ 2 / (t * (1 - t))) (volume.restrict (Set.Ioo 0 1)) :=
    ((((empiricalCdfOfFintype u).mono.measurable.sub measurable_id).pow_const 2).div
      (measurable_id.mul (measurable_const.sub measurable_id))).aestronglyMeasurable
  refine (integrableOn_const (C := M) (by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)))]
  rcases lt_or_ge t a with hta | hat
  · have hedf0 : empiricalCdfOfFintype u t = 0 := by
      rw [empiricalCdfOfFintype_apply, Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
        (mt mem_Iic.mp (not_le_of_gt (hta.trans_le (Finset.inf'_le u (Finset.mem_univ i))))) _,
        mul_zero]
    rw [hedf0, zero_sub, neg_sq, sq, mul_div_mul_left _ _ ht.1.ne']
    exact (div_le_div₀ zero_le_one ht.2.le (sub_pos.mpr (hab.trans_lt hb1)) (by linarith)).trans
      (le_max_left _ _)
  · rcases lt_or_ge b t with hbt | htb
    · have hedf1 : empiricalCdfOfFintype u t = 1 := by
        rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
        have hs : ∑ i : Fin m, (Iic t).indicator (1 : ℝ → ℝ) (u i) = (m : ℝ) := by
          trans ∑ _ : Fin m, (1 : ℝ)
          · exact Finset.sum_congr rfl fun i _ ↦ by
              rw [indicator_of_mem (mem_Iic.mpr ((Finset.le_sup' u (Finset.mem_univ i)).trans
                hbt.le)), Pi.one_apply]
          · simp
        rw [hs, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))]
      rw [hedf1, sq, show (1 - t) * (1 - t) / (t * (1 - t)) = (1 - t) / t by
        field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']]
      exact (div_le_div₀ zero_le_one (by linarith [ht.1]) (ha0.trans_le hab) hbt.le).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hnum : (empiricalCdfOfFintype u t - t) ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).mpr <| abs_le.mpr
          ⟨by linarith [empiricalCdfOfFintype_nonneg u t, ht.2],
           by linarith [empiricalCdfOfFintype_le_one u t, ht.1]⟩
      have hden : min (a * (1 - a)) (b * (1 - b)) ≤ t * (1 - t) := by
        rcases le_total (a + t) 1 with hsum | hsum
        · exact (min_le_left _ _).trans (by nlinarith)
        · exact (min_le_right _ _).trans (by nlinarith)
      have hmin_pos : 0 < min (a * (1 - a)) (b * (1 - b)) :=
        lt_min (mul_pos ha0 (sub_pos.mpr (hab.trans_lt hb1)))
          (mul_pos (ha0.trans_le hab) (sub_pos.mpr hb1))
      exact (div_le_div₀ zero_le_one hnum hmin_pos hden).trans
        ((le_max_right _ _).trans (le_max_right _ _))

private lemma measurable_andersonDarlingUniform_kernel {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    [NeZero m] {U : Fin m → Ω → ℝ} (hU : ∀ i, Measurable (U i)) :
    Measurable (uncurry fun ω (t : ℝ) ↦
      (empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t - t) ^ 2 / (t * (1 - t))) := by
  have hind : ∀ i : Fin m, Measurable (fun p : Ω × ℝ ↦
      (Iic p.2).indicator (1 : ℝ → ℝ) (U i p.1)) := fun i ↦ by
    have heq : (fun p : Ω × ℝ ↦ (Iic p.2).indicator (1 : ℝ → ℝ) (U i p.1)) =
        {p : Ω × ℝ | U i p.1 ≤ p.2}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨ω, t⟩; simp [indicator, mem_Iic]
    rw [heq]
    exact measurable_const.indicator (measurableSet_le ((hU i).comp measurable_fst) measurable_snd)
  have hedf : Measurable (fun p : Ω × ℝ ↦ empiricalCdfOfFintype (fun i : Fin m ↦ U i p.1) p.2) :=
    by
    simp_rw [empiricalCdfOfFintype_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hind i)
  exact ((hedf.sub measurable_snd).pow_const 2).div
    (measurable_snd.mul (measurable_const.sub measurable_snd))

private lemma measurable_adUniform_slice {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} [NeZero m]
    {U : Fin m → Ω → ℝ} (hU_meas : ∀ i, Measurable (U i)) (t : ℝ) :
    Measurable (fun ω ↦
      (empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t - t) ^ 2 / (t * (1 - t))) := by
  have hind : ∀ i : Fin m, Measurable (fun ω ↦ (Iic t).indicator (1 : ℝ → ℝ) (U i ω)) :=
    fun i ↦ (measurable_const.indicator measurableSet_Iic).comp (hU_meas i)
  have hedf : Measurable (fun ω ↦ empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t) := by
    simp_rw [empiricalCdfOfFintype_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hind i)
  exact ((hedf.sub measurable_const).pow_const 2).div_const (t * (1 - t))

private lemma integrable_adUniform_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} [NeZero m] {U : Fin m → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun ω ↦
      (empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t - t) ^ 2 / (t * (1 - t))) P := by
  have hden_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  refine (integrable_const (t * (1 - t))⁻¹).mono'
    (measurable_adUniform_slice hU_meas t).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), div_eq_mul_inv]
  have hnum : (empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t - t) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr <| abs_le.mpr
      ⟨by linarith [empiricalCdfOfFintype_nonneg (fun i : Fin m ↦ U i ω) t, ht.2],
       by linarith [empiricalCdfOfFintype_le_one (fun i : Fin m ↦ U i ω) t, ht.1]⟩
  exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden_pos.le)).trans_eq (one_mul _)

private lemma lintegral_adUniform_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} [NeZero m] {U : Fin m → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_map : ∀ i, P.map (U i) = uniformUnitMeasure)
    (hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ ω, ENNReal.ofReal
        ((empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t - t) ^ 2 / (t * (1 - t))) ∂P =
      ENNReal.ofReal (m : ℝ)⁻¹ := by
  have _ : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have hden_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hcdf_t : cdf uniformUnitMeasure t = t := by
    rw [cdf_eq_real, uniformUnitMeasure_real_Iic_of_mem ⟨ht.1.le, ht.2.le⟩]
  have hmse := integral_sq_empiricalCdfOfFintype_sub_cdf (μ := P) (Q := uniformUnitMeasure)
    hU_meas hU_map hU_indep t
  rw [hcdf_t, Fintype.card_fin] at hmse
  have hint_val : ∫ ω,
      (empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t - t) ^ 2 / (t * (1 - t)) ∂P =
      (m : ℝ)⁻¹ := by
    rw [integral_div, hmse, div_div, mul_comm (m : ℝ), ← div_div, div_self hden_pos.ne', one_div]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_adUniform_slice hU_meas ht)
      (Eventually.of_forall fun ω ↦ div_nonneg (sq_nonneg _) hden_pos.le), hint_val]

private lemma integrable_andersonDarlingUniformStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} [NeZero m] {U : Fin m → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_map : ∀ i, P.map (U i) = uniformUnitMeasure)
    (hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P) :
    Integrable (fun ω ↦ andersonDarlingUniformStat (fun i : Fin m ↦ U i ω)) P ∧
      ∫ ω, andersonDarlingUniformStat (fun i : Fin m ↦ U i ω) ∂P = 1 := by
  have _ : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have hU_law : ∀ i, HasLaw (U i) uniformUnitMeasure P :=
    fun i ↦ ⟨(hU_meas i).aemeasurable, hU_map i⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos m).ne'
  let F : Ω → ℝ → ℝ := fun ω t ↦
    (empiricalCdfOfFintype (fun i : Fin m ↦ U i ω) t - t) ^ 2 / (t * (1 - t))
  have hF_meas := measurable_andersonDarlingUniform_kernel hU_meas
  have hF_enn : Measurable (uncurry fun ω t ↦ ENNReal.ofReal (F ω t)) :=
    ENNReal.measurable_ofReal.comp hF_meas
  let G_enn : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (F ω t)
  have hG_meas : Measurable G_enn :=
    Measurable.lintegral_prod_right hF_enn
  have htonelli : ∫⁻ ω, G_enn ω ∂P = ENNReal.ofReal (m : ℝ)⁻¹ := by
    rw [show (∫⁻ ω, G_enn ω ∂P) =
        ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (F ω t) ∂(volume.restrict (Set.Ioo 0 1)) ∂P from rfl,
      lintegral_lintegral_swap hF_enn.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        lintegral_adUniform_slice hU_meas hU_map hU_indep ht,
      setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hG_fin : ∀ᵐ ω ∂P, G_enn ω < ⊤ :=
    ae_lt_top hG_meas (by rw [htonelli]; exact ENNReal.ofReal_ne_top)
  have h_eq_G : (fun ω ↦ andersonDarlingUniformStat (fun i : Fin m ↦ U i ω)) =ᵐ[P]
      fun ω ↦ (m : ℝ) * (G_enn ω).toReal := by
    filter_upwards [uniformUnit_ae_Ioo_fin hU_law] with ω hUω
    rw [andersonDarlingUniformStat_def]; congr 1
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] F ω :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦
        div_nonneg (sq_nonneg _) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)))
    exact integral_eq_lintegral_of_nonneg_ae hnn
      (integrableOn_andersonDarlingUniform_integrand hUω).aestronglyMeasurable
  have hG_int : Integrable (fun ω ↦ (G_enn ω).toReal) P := by
    refine ⟨(ENNReal.measurable_toReal.comp hG_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae : (fun ω ↦ ‖(G_enn ω).toReal‖ₑ) =ᵐ[P] G_enn := by
      filter_upwards [hG_fin] with ω hfin
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
    rw [lintegral_congr_ae hae, htonelli]
    exact ENNReal.ofReal_lt_top
  have hG_val : ∫ ω, (G_enn ω).toReal ∂P = (m : ℝ)⁻¹ := by
    have hae : (fun ω ↦ ENNReal.ofReal (G_enn ω).toReal) =ᵐ[P] G_enn :=
      hG_fin.mono fun ω hfin ↦ ENNReal.ofReal_toReal hfin.ne
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (ENNReal.measurable_toReal.comp hG_meas).aestronglyMeasurable,
      lintegral_congr_ae hae, htonelli, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨(hG_int.const_mul (m : ℝ)).congr h_eq_G.symm, ?_⟩
  rw [integral_congr_ae h_eq_G, integral_const_mul, hG_val, mul_inv_cancel₀ hm_ne]

/-- **Exact finite-sample unbiasedness of the Anderson–Darling statistic** (finite-index form):
for every $m \ge 1$, every atomless Borel probability measure $Q$, and every pairwise independent
identically distributed sample $X_0, \dots, X_{m-1} \sim Q$, $\mathbb{E}[A_m^2] = 1$. -/
theorem integral_andersonDarlingStat_fin_eq_one
    (Q : Measure ℝ) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} [NeZero m] {X : Fin m → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hlaw : ∀ i : Fin m, HasLaw (X i) Q P) :
    ∫ ω, andersonDarlingStat Q (fun i : Fin m ↦ X i ω) ∂P = 1 := by
  let X' : Fin m → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hX'_law : ∀ i, HasLaw (X' i) Q P := fun i ↦ (hlaw i).congr (hX'_ae i).symm
  have hX'_indep : Pairwise fun i j ↦ IndepFun (X' i) (X' j) P :=
    fun _ _ hij ↦ (hindep hij).congr (hX'_ae _) (hX'_ae _)
  have hae_stat : (fun ω ↦ andersonDarlingStat Q (fun i : Fin m ↦ X i ω)) =ᵐ[P]
      fun ω ↦ andersonDarlingUniformStat (fun i : Fin m ↦ cdf Q (X' i ω)) := by
    filter_upwards [ae_all_iff.mpr hX'_ae] with ω hω
    rw [show (fun i : Fin m ↦ X i ω) = fun i ↦ X' i ω from funext hω]
    exact andersonDarlingStat_eq_andersonDarlingUniformStat Q _
  rw [integral_congr_ae hae_stat]
  let U : Fin m → Ω → ℝ := fun i ω ↦ cdf Q (X' i ω)
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦ ((cdf Q).mono.measurable).comp (hX'_meas i)
  have hU_map : ∀ i, P.map (U i) = uniformUnitMeasure := fun i ↦ by
    rw [show U i = cdf Q ∘ X' i from rfl,
      ← Measure.map_map (cdf Q).mono.measurable (hX'_meas i), (hX'_law i).map_eq,
      Measure.cdf_map_eq_volume_restrict Q, uniformUnitMeasure_def]
  have hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P :=
    fun _ _ hij ↦ (hX'_indep hij).comp (cdf Q).mono.measurable (cdf Q).mono.measurable
  exact (integrable_andersonDarlingUniformStat hU_meas hU_map hU_indep).2

/-- **Exact finite-sample unbiasedness of the Anderson–Darling statistic**: for every $m \ge 1$,
every atomless Borel probability measure $Q$, and every i.i.d. sequence $X_n \sim Q$,
$\mathbb{E}[A_m^2] = 1$. -/
theorem integral_andersonDarlingStat_eq_one
    (Q : Measure ℝ) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} [NeZero m] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) Q P) :
    ∫ ω, andersonDarlingStat Q (fun i : Fin m ↦ X i.val ω) ∂P = 1 :=
  integral_andersonDarlingStat_fin_eq_one Q
    (fun _ _ hij ↦ hindep.indepFun (Fin.val_injective.ne hij))
    (fun i ↦ hlaw i.val)

end Definitions

/-! ### 2. Karhunen–Loève / Weighted Legendre Convergence -/

section KarhunenLoeve

/-- Weighted shifted Legendre basis function on $[0, 1]$:
$\phi_j(t) = 2\sqrt{\frac{2j+3}{(j+1)(j+2)}} \sqrt{t(1-t)}\, P_{j+1}'(2t - 1)$. -/
def andersonDarlingLegendreBasis (j : ℕ) (t : ℝ) : ℝ :=
  2 * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
    Real.sqrt (t * (1 - t)) *
    (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)

theorem andersonDarlingLegendreBasis_def (j : ℕ) :
    andersonDarlingLegendreBasis j = fun t ↦
      2 * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
        Real.sqrt (t * (1 - t)) *
        (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1) := by
  rfl

@[simp, grind =]
theorem andersonDarlingLegendreBasis_apply (j : ℕ) (t : ℝ) :
    andersonDarlingLegendreBasis j t =
      2 * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
        Real.sqrt (t * (1 - t)) *
        (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1) := by
  rfl

@[fun_prop]
theorem continuous_andersonDarlingLegendreBasis (j : ℕ) :
    Continuous (andersonDarlingLegendreBasis j) := by
  rw [andersonDarlingLegendreBasis_def]
  fun_prop

private lemma integral_one_sub_sq_mul_deriv_legendre (j k : ℕ) :
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) *
        (Polynomial.derivative (Polynomial.legendre (j + 1))).eval u *
        (Polynomial.derivative (Polynomial.legendre (k + 1))).eval u =
      if j = k then (((j : ℝ) + 1) * ((j : ℝ) + 2)) * (2 / (2 * (j : ℝ) + 3)) else 0 := by
  let q : ℝ[X] :=
    (1 - X ^ 2) * Polynomial.derivative (Polynomial.legendre (j + 1))
  have hq_deriv : Polynomial.derivative q =
      -Polynomial.C (((j : ℝ) + 1) * ((j : ℝ) + 2)) * Polynomial.legendre (j + 1) := by
    have hode := Polynomial.legendre_ode (j + 1)
    rw [Function.iterate_succ_apply', Function.iterate_one] at hode
    have hd : Polynomial.derivative q =
        (-Polynomial.C 2 * X) * Polynomial.derivative (Polynomial.legendre (j + 1)) +
          (1 - X ^ 2) *
            Polynomial.derivative (Polynomial.derivative (Polynomial.legendre (j + 1))) := by
      dsimp [q]; rw [Polynomial.derivative_mul]
      simp [Polynomial.derivative_sub, Polynomial.derivative_pow]
    have hcast : ((↑(j + 1) : ℝ) * (↑(j + 1) + 1)) = ((j : ℝ) + 1) * ((j : ℝ) + 2) := by
      push_cast; ring
    rw [hcast] at hode
    calc derivative q
        = -C 2 * X * derivative (legendre (j + 1)) +
            (1 - X ^ 2) * derivative (derivative (legendre (j + 1))) := hd
      _ = ((1 - X ^ 2) * derivative (derivative (legendre (j + 1))) -
            C 2 * X * derivative (legendre (j + 1)) +
            C (((j : ℝ) + 1) * ((j : ℝ) + 2)) * legendre (j + 1)) -
            C (((j : ℝ) + 1) * ((j : ℝ) + 2)) * legendre (j + 1) := by ring
      _ = -C (((j : ℝ) + 1) * ((j : ℝ) + 2)) * legendre (j + 1) := by
          rw [hode]; ring
  have hderiv_u : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ q.eval t)
        ((derivative q).eval u) u := fun u _ ↦ q.hasDerivAt u
  have hderiv_v : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ (Polynomial.legendre (k + 1)).eval t)
        ((Polynomial.derivative (Polynomial.legendre (k + 1))).eval u) u := fun u _ ↦
    (Polynomial.legendre (k + 1)).hasDerivAt u
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
    (q.derivative.continuous.intervalIntegrable (-1) 1)
    ((Polynomial.derivative (Polynomial.legendre (k + 1))).continuous.intervalIntegrable (-1) 1)
  have hq1 : q.eval 1 = 0 := by simp [q]
  have hqm1 : q.eval (-1) = 0 := by simp [q]
  have hLHS : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) *
      (Polynomial.derivative (Polynomial.legendre (j + 1))).eval u *
      (Polynomial.derivative (Polynomial.legendre (k + 1))).eval u =
      ∫ u in (-1 : ℝ)..1, q.eval u *
        (Polynomial.derivative (Polynomial.legendre (k + 1))).eval u := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [q, mul_assoc]
  rw [hLHS, hibp, hq1, hqm1, zero_mul, zero_mul, sub_zero, zero_sub]
  have hRHS : ∫ u in (-1 : ℝ)..1,
      (derivative q).eval u * (Polynomial.legendre (k + 1)).eval u =
      -(((j : ℝ) + 1) * ((j : ℝ) + 2)) * ∫ u in (-1 : ℝ)..1,
        (Polynomial.legendre (j + 1)).eval u * (Polynomial.legendre (k + 1)).eval u := by
    rw [hq_deriv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [mul_assoc]
  rw [hRHS, show -(-(((j : ℝ) + 1) * ((j : ℝ) + 2)) * ∫ u in (-1 : ℝ)..1,
      (Polynomial.legendre (j + 1)).eval u * (Polynomial.legendre (k + 1)).eval u) =
      (((j : ℝ) + 1) * ((j : ℝ) + 2)) * ∫ u in (-1 : ℝ)..1,
        (Polynomial.legendre (j + 1)).eval u * (Polynomial.legendre (k + 1)).eval u by ring,
    Polynomial.integral_legendre_mul_legendre (j + 1) (k + 1)]
  split_ifs with hjk1 hjk2 hjk3
  · have hjk : j = k := Nat.add_right_cancel hjk1
    subst hjk; push_cast; ring
  · rw [Nat.add_right_cancel hjk1] at hjk2; exact absurd rfl hjk2
  · subst hjk3; exact absurd rfl hjk1
  · simp

/-- Orthonormality of `andersonDarlingLegendreBasis` on $[0, 1]$. -/
theorem integral_andersonDarlingLegendreBasis_mul (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, andersonDarlingLegendreBasis j t * andersonDarlingLegendreBasis k t =
      if j = k then 1 else 0 := by
  let c : ℕ → ℝ := fun n ↦ 2 * Real.sqrt ((2 * (n : ℝ) + 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
  have hcongr : ∫ t in (0 : ℝ)..1,
      andersonDarlingLegendreBasis j t * andersonDarlingLegendreBasis k t =
      ∫ t in (0 : ℝ)..1, (c j * c k / 4) * ((1 - (2 * t - 1) ^ 2) *
        (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1) *
        (Polynomial.derivative (Polynomial.legendre (k + 1))).eval (2 * t - 1)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hsq : Real.sqrt (t * (1 - t)) * Real.sqrt (t * (1 - t)) = t * (1 - t) :=
      Real.mul_self_sqrt (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    have h14 : t * (1 - t) = (1 - (2 * t - 1) ^ 2) / 4 := by ring
    rw [andersonDarlingLegendreBasis_apply, andersonDarlingLegendreBasis_apply]
    calc c j * Real.sqrt (t * (1 - t)) *
          (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1) *
          (c k * Real.sqrt (t * (1 - t)) *
            (Polynomial.derivative (Polynomial.legendre (k + 1))).eval (2 * t - 1))
        = c j * c k * (Real.sqrt (t * (1 - t)) * Real.sqrt (t * (1 - t))) *
            ((Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1) *
              (Polynomial.derivative (Polynomial.legendre (k + 1))).eval (2 * t - 1)) := by ring
      _ = (c j * c k / 4) * ((1 - (2 * t - 1) ^ 2) *
            (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1) *
            (Polynomial.derivative (Polynomial.legendre (k + 1))).eval (2 * t - 1)) := by
          rw [hsq, h14]; ring
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun u ↦ (1 - u ^ 2) * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval u *
      (Polynomial.derivative (Polynomial.legendre (k + 1))).eval u) (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  rw [hcongr, intervalIntegral.integral_const_mul, hsub, integral_one_sub_sq_mul_deriv_legendre]
  split_ifs with hjk
  · subst hjk
    have hpos : 0 < (2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by positivity
    dsimp [c]
    rw [show 2 * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
        (2 * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) =
        4 * (Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
          Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) by ring,
      Real.mul_self_sqrt hpos.le]
    field_simp
  · simp

theorem setIntegral_Ioo_andersonDarlingLegendreBasis_mul (j k : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1,
        andersonDarlingLegendreBasis j t * andersonDarlingLegendreBasis k t =
      if j = k then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_andersonDarlingLegendreBasis_mul]

private noncomputable def adWt (j : ℕ) : ℝ := (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹

private noncomputable def adLegendreFun {m : ℕ} [NeZero m] (u : Fin m → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt m * (empiricalCdfOfFintype u t - t) / Real.sqrt (t * (1 - t))

private lemma adLegendreFun_sq_eq {m : ℕ} [NeZero m] (u : Fin m → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    adLegendreFun u t ^ 2 = (m : ℝ) * (empiricalCdfOfFintype u t - t) ^ 2 / (t * (1 - t)) := by
  have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
  rw [adLegendreFun, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt ht_nn,
    mul_div_assoc]

private lemma integrableOn_adLegendreFun_sq {m : ℕ} [NeZero m] {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ adLegendreFun u t ^ 2) (Set.Ioo 0 1) ∧
      ∫ t in Set.Ioo (0 : ℝ) 1, adLegendreFun u t ^ 2 = andersonDarlingUniformStat u := by
  have hi : IntegrableOn (fun t : ℝ ↦
      (m : ℝ) * ((empiricalCdfOfFintype u t - t) ^ 2 / (t * (1 - t)))) (Set.Ioo 0 1) :=
    (integrableOn_andersonDarlingUniform_integrand hu).const_mul (m : ℝ)
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (m : ℝ) * ((empiricalCdfOfFintype u t - t) ^ 2 / (t * (1 - t))) = adLegendreFun u t ^ 2 :=
    fun t ht ↦ by rw [adLegendreFun_sq_eq u ht, mul_div_assoc]
  refine ⟨hi.congr_fun hcongr measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ (hcongr t ht).symm),
    integral_const_mul, andersonDarlingUniformStat_def]

private lemma adLegendreFun_mul_basis_eq {m : ℕ} [NeZero m] (u : Fin m → ℝ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    adLegendreFun u t * andersonDarlingLegendreBasis j t =
      2 * Real.sqrt m * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
        (empiricalCdfOfFintype u t - t) *
        (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1) := by
  have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsqrt : Real.sqrt (t * (1 - t)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [adLegendreFun, andersonDarlingLegendreBasis_apply]
  field_simp [hsqrt]

private lemma integrableOn_adLegendreFun_mul_basis {m : ℕ} [NeZero m] (u : Fin m → ℝ) (j : ℕ) :
    IntegrableOn (fun t ↦ adLegendreFun u t * andersonDarlingLegendreBasis j t) (Set.Ioo 0 1) := by
  let h : ℝ → ℝ := fun t ↦
    2 * Real.sqrt m * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
      (empiricalCdfOfFintype u t - t) *
      (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)
  have hmeas : Measurable h :=
    (measurable_const.mul ((empiricalCdfOfFintype u).mono.measurable.sub measurable_id)).mul
      ((Polynomial.derivative (Polynomial.legendre (j + 1))).continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).measurable
  have hcont_p : Continuous (fun t : ℝ ↦
      (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) :=
    (Polynomial.derivative (Polynomial.legendre (j + 1))).continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_p.continuousOn
  let C : ℝ := |2 * Real.sqrt m *
    Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))| * 1 * M
  have hint : IntegrableOn h (Set.Ioo 0 1) := by
    refine (integrableOn_const (C := C) (by simp)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hdiff : |empiricalCdfOfFintype u t - t| ≤ 1 := abs_le.mpr
      ⟨by linarith [empiricalCdfOfFintype_nonneg u t, ht.2],
       by linarith [empiricalCdfOfFintype_le_one u t, ht.1]⟩
    have hMt : |(Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM t ⟨ht.1.le, ht.2.le⟩
    dsimp [h, C]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) hMt (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) zero_le_one)
  exact hint.congr_fun (fun t ht ↦ (adLegendreFun_mul_basis_eq u j ht).symm) measurableSet_Ioo

private lemma bessel_andersonDarlingUniform {m : ℕ} [NeZero m] {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (J : ℕ) :
    ∑ j ∈ Finset.range J,
        (∫ t in Set.Ioo (0 : ℝ) 1, adLegendreFun u t * andersonDarlingLegendreBasis j t) ^ 2 ≤
      andersonDarlingUniformStat u := by
  let c : ℕ → ℝ := fun j ↦
    ∫ t in Set.Ioo (0 : ℝ) 1, adLegendreFun u t * andersonDarlingLegendreBasis j t
  let s : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range J, c j * andersonDarlingLegendreBasis j t
  have hs_cont : Continuous s := continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_andersonDarlingLegendreBasis j)
  have h1 : IntegrableOn (fun t ↦ adLegendreFun u t ^ 2) (Set.Ioo 0 1) :=
    (integrableOn_adLegendreFun_sq hu).1
  have h2 : IntegrableOn (fun t ↦ 2 * (adLegendreFun u t * s t)) (Set.Ioo 0 1) := by
    have heq : (fun t ↦ 2 * (adLegendreFun u t * s t)) =
        fun t ↦ ∑ j ∈ Finset.range J,
          (2 * c j) * (adLegendreFun u t * andersonDarlingLegendreBasis j t) := by
      ext t; dsimp [s]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun j _ ↦
      (integrableOn_adLegendreFun_mul_basis u j).const_mul (2 * c j)
  have h3 : IntegrableOn (fun t ↦ s t ^ 2) (Set.Ioo 0 1) :=
    (hs_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsq_nonneg : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
      ((adLegendreFun u t ^ 2 - 2 * (adLegendreFun u t * s t)) + s t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioo fun t _ ↦ by
      have : (adLegendreFun u t ^ 2 - 2 * (adLegendreFun u t * s t)) + s t ^ 2 =
          (adLegendreFun u t - s t) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  have hsplit1 : ∫ t in Set.Ioo (0 : ℝ) 1,
      ((adLegendreFun u t ^ 2 - 2 * (adLegendreFun u t * s t)) + s t ^ 2) =
      (∫ t in Set.Ioo (0 : ℝ) 1, (adLegendreFun u t ^ 2 - 2 * (adLegendreFun u t * s t))) +
        ∫ t in Set.Ioo (0 : ℝ) 1, s t ^ 2 :=
    integral_add (h1.sub h2) h3
  have hsplit2 : ∫ t in Set.Ioo (0 : ℝ) 1, (adLegendreFun u t ^ 2 - 2 * (adLegendreFun u t * s t)) =
      (∫ t in Set.Ioo (0 : ℝ) 1, adLegendreFun u t ^ 2) -
        ∫ t in Set.Ioo (0 : ℝ) 1, 2 * (adLegendreFun u t * s t) :=
    integral_sub h1 h2
  rw [hsplit1, hsplit2] at hsq_nonneg
  have hcross : ∫ t in Set.Ioo (0 : ℝ) 1, 2 * (adLegendreFun u t * s t) =
      2 * ∑ j ∈ Finset.range J, c j ^ 2 := by
    have heq : (fun t ↦ 2 * (adLegendreFun u t * s t)) =
        fun t ↦ ∑ j ∈ Finset.range J,
          (2 * c j) * (adLegendreFun u t * andersonDarlingLegendreBasis j t) := by
      ext t; dsimp [s]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, integral_finsetSum _ fun j _ ↦
      (integrableOn_adLegendreFun_mul_basis u j).const_mul (2 * c j)]
    simp_rw [integral_const_mul, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]; ring
  have hdiag : ∫ t in Set.Ioo (0 : ℝ) 1, s t ^ 2 = ∑ j ∈ Finset.range J, c j ^ 2 := by
    have heq : (fun t ↦ s t ^ 2) = fun t ↦ ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
        (c j * c k) * (andersonDarlingLegendreBasis j t * andersonDarlingLegendreBasis k t) := by
      ext t; dsimp [s]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_jk (j k : ℕ) : IntegrableOn (fun t ↦
        (c j * c k) * (andersonDarlingLegendreBasis j t * andersonDarlingLegendreBasis k t))
        (Set.Ioo 0 1) :=
      (((continuous_andersonDarlingLegendreBasis j).mul
        (continuous_andersonDarlingLegendreBasis k)).const_mul
        (c j * c k)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [heq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
    simp_rw [integral_const_mul, setIntegral_Ioo_andersonDarlingLegendreBasis_mul]
    simp [Finset.mem_range.mp hj, sq]
  rw [hcross, hdiag, (integrableOn_adLegendreFun_sq hu).2] at hsq_nonneg
  linarith

private lemma integral_indicator_sub_id_mul_deriv_legendre (j : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, ((Set.Iic t).indicator (1 : ℝ → ℝ) a - t) *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) =
      -(Polynomial.legendre (j + 1)).eval (2 * a - 1) := by
  let q : ℝ → ℝ := fun t ↦ (Polynomial.legendre (j + 1)).eval (2 * t - 1)
  have hq_deriv : ∀ t, HasDerivAt q
      (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) t := fun t ↦ by
    have hd := (Polynomial.legendre (j + 1)).hasDerivAt (2 * t - 1)
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have hcomp := hd.comp t hlin
    dsimp [q]
    have hfn : (fun t ↦ (Polynomial.legendre (j + 1)).eval (2 * t - 1)) =
        (fun x ↦ (Polynomial.legendre (j + 1)).eval x) ∘ (fun x ↦ 2 * x - 1) := rfl
    rw [hfn, mul_comm 2 _]
    exact hcomp
  have hq'_cont : Continuous (fun t ↦
      2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) :=
    continuous_const.mul ((Polynomial.derivative (Polynomial.legendre (j + 1))).continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const))
  have h1 : IntervalIntegrable (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) a *
      (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hq'_cont.continuousOn
    refine (integrableOn_const (C := M) (by simp)).mono' ?_ ?_
    · have hind : Measurable (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) a) := by
        have : (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) a) =
            (Set.Ici a).indicator (fun _ ↦ (1 : ℝ)) := by
          ext t; simp [Set.indicator, Set.mem_Iic, Set.mem_Ici]
        rw [this]; exact measurable_const.indicator measurableSet_Ici
      exact (hind.mul hq'_cont.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      have hi_le : |(Set.Iic t).indicator (1 : ℝ → ℝ) a| ≤ 1 := by
        by_cases h : a ≤ t <;> simp [h]
      have hMt : |2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)| ≤ M :=
        by simpa only [Real.norm_eq_abs] using hM t ⟨ht.1.le, ht.2⟩
      exact (mul_le_mul hi_le hMt (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : IntervalIntegrable (fun t ↦ t *
      (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1))) volume 0 1 :=
    (continuous_id.mul hq'_cont).intervalIntegrable 0 1
  have hsplit : ∫ t in (0 : ℝ)..1, ((Set.Iic t).indicator (1 : ℝ → ℝ) a - t) *
      (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) =
      (∫ t in (0 : ℝ)..1, (Set.Iic t).indicator (1 : ℝ → ℝ) a *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1))) -
      (∫ t in (0 : ℝ)..1, t *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1))) := by
    simp_rw [sub_mul]; exact intervalIntegral.integral_sub h1 h2
  have h_ind : ∫ t in (0 : ℝ)..1, (Set.Iic t).indicator (1 : ℝ → ℝ) a *
      (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) =
      1 - q a := by
    have h1L : IntervalIntegrable (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) a *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)))
        volume 0 a :=
      h1.mono_set (by rw [Set.uIcc_of_le ha.1.le, Set.uIcc_of_le zero_le_one]
                      exact Set.Icc_subset_Icc_right ha.2.le)
    have h1R : IntervalIntegrable (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) a *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)))
        volume a 1 :=
      h1.mono_set (by rw [Set.uIcc_of_le ha.2.le, Set.uIcc_of_le zero_le_one]
                      exact Set.Icc_subset_Icc_left ha.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1L h1R]
    have hL : ∫ t in (0 : ℝ)..a, (Set.Iic t).indicator (1 : ℝ → ℝ) a *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) = 0 := by
      rw [intervalIntegral.integral_of_le ha.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le_of_gt ht.2))]
    have hR : ∫ t in a..1, (Set.Iic t).indicator (1 : ℝ → ℝ) a *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) =
        q 1 - q a := by
      have hc : Set.EqOn (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) a *
          (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)))
          (fun t ↦ 2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1))
          (Set.Ioc a 1) := fun t ht ↦ by simp [ht.1.le]
      rw [intervalIntegral.integral_of_le ha.2.le, setIntegral_congr_fun measurableSet_Ioc hc,
        ← intervalIntegral.integral_of_le ha.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hq_deriv t)
          (hq'_cont.intervalIntegrable a 1)]
    rw [hL, zero_add, hR, show q 1 = 1 from by
      dsimp [q]; rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Polynomial.legendre_eval_one]]
  have h_id : ∫ t in (0 : ℝ)..1, t *
      (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) = 1 := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ hq_deriv t)
      (continuous_const.intervalIntegrable 0 1) (hq'_cont.intervalIntegrable 0 1)
    have hq_orth : ∫ t in (0 : ℝ)..1, q t = 0 := by
      have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
        (fun u ↦ (Polynomial.legendre (j + 1)).eval u * (Polynomial.legendre 0).eval u)
        (by norm_num : (2 : ℝ) ≠ 0) 1
      simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul,
        Polynomial.legendre_zero, Polynomial.eval_one] at hsub
      have hsub' : ∫ t in (0 : ℝ)..1, (Polynomial.legendre (j + 1)).eval (2 * t - 1) =
          2⁻¹ * ∫ u in (-1 : ℝ)..1,
            (Polynomial.legendre (j + 1)).eval u * (Polynomial.legendre 0).eval u := by
        simpa [Polynomial.legendre_zero, Polynomial.eval_one] using hsub
      change ∫ t in (0 : ℝ)..1, (Polynomial.legendre (j + 1)).eval (2 * t - 1) = 0
      rw [hsub', Polynomial.integral_legendre_mul_legendre (j + 1) 0]
      simp
    change ∫ t in (0 : ℝ)..1, id t *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) = 1
    rw [hibp, show q 1 = 1 from by
      dsimp [q]; rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Polynomial.legendre_eval_one]]
    simp [hq_orth]
  rw [hsplit, h_ind, h_id]; dsimp [q]; ring

private lemma fourierCoeff_adLegendreFun_eq {m : ℕ} [NeZero m] {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, adLegendreFun u t * andersonDarlingLegendreBasis j t =
      (Real.sqrt (((j : ℝ) + 1) * ((j : ℝ) + 2)))⁻¹ *
        ((Real.sqrt (m : ℝ))⁻¹ *
          ∑ i : Fin m, -Polynomial.shiftedLegendreOrthonormal (j + 1) (u i)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      adLegendreFun u t * andersonDarlingLegendreBasis j t =
        (Real.sqrt m * Real.sqrt ((2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) *
          (m : ℝ)⁻¹) * ∑ i : Fin m, ((Set.Iic t).indicator (1 : ℝ → ℝ) (u i) - t) *
            (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) := by
    intro t ht
    rw [adLegendreFun_mul_basis_eq u j ht, empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hedf_sub : (m : ℝ)⁻¹ * ∑ i : Fin m, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) - t =
        (m : ℝ)⁻¹ * ∑ i : Fin m, ((Set.Iic t).indicator (1 : ℝ → ℝ) (u i) - t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_ne]
    rw [hedf_sub]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hint (i : Fin m) : IntervalIntegrable (fun t ↦
      ((Set.Iic t).indicator (1 : ℝ → ℝ) (u i) - t) *
        (2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)))
      volume 0 1 := by
    have hq'_cont : Continuous (fun t ↦
        2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)) :=
      continuous_const.mul ((Polynomial.derivative (Polynomial.legendre (j + 1))).continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hq'_cont.continuousOn
    refine (integrableOn_const (C := M) (by simp)).mono' ?_ ?_
    · have hind : Measurable (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (u i)) := by
        have : (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (u i)) =
            (Set.Ici (u i)).indicator (fun _ ↦ (1 : ℝ)) := by
          ext t; simp [Set.indicator, Set.mem_Iic, Set.mem_Ici]
        rw [this]; exact measurable_const.indicator measurableSet_Ici
      exact ((hind.sub measurable_id).mul hq'_cont.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      have hi_le : |(Set.Iic t).indicator (1 : ℝ → ℝ) (u i) - t| ≤ 1 := by
        have h0 : 0 ≤ (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) := by
          by_cases h : u i ≤ t <;> simp [h]
        have h1 : (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) ≤ 1 := by
          by_cases h : u i ≤ t <;> simp [h]
        exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hMt : |2 * (Polynomial.derivative (Polynomial.legendre (j + 1))).eval (2 * t - 1)| ≤ M :=
        by simpa only [Real.norm_eq_abs] using hM t ⟨ht.1.le, ht.2⟩
      exact (mul_le_mul hi_le hMt (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  simp_rw [fun i ↦ integral_indicator_sub_id_mul_deriv_legendre j (hu i)]
  have h2j : 2 * ((j + 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) + 3 := by push_cast; ring
  have hshift (i : Fin m) :
      -(Polynomial.legendre (j + 1)).eval (2 * u i - 1) =
        (Real.sqrt (2 * (j : ℝ) + 3))⁻¹ * -Polynomial.shiftedLegendreOrthonormal (j + 1) (u i) := by
    rw [Polynomial.shiftedLegendreOrthonormal_apply, h2j, mul_neg,
      inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  simp_rw [hshift, ← Finset.mul_sum]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_sqrt_id : Real.sqrt (m : ℝ) * (m : ℝ)⁻¹ = (Real.sqrt (m : ℝ))⁻¹ := by
    have hmsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have hne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    calc Real.sqrt (m : ℝ) * (m : ℝ)⁻¹
        = Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))⁻¹ := by rw [hmsq]
      _ = Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ := by
          rw [mul_inv_rev, mul_assoc]
      _ = (Real.sqrt (m : ℝ))⁻¹ := by rw [mul_inv_cancel₀ hne, one_mul]
  rw [Real.sqrt_div (by positivity), show (Real.sqrt (m : ℝ)) *
      (Real.sqrt (2 * (j : ℝ) + 3) / Real.sqrt (((j : ℝ) + 1) * ((j : ℝ) + 2))) * (m : ℝ)⁻¹ *
      ((Real.sqrt (2 * (j : ℝ) + 3))⁻¹ *
        ∑ i : Fin m, -Polynomial.shiftedLegendreOrthonormal (j + 1) (u i)) =
      (Real.sqrt (((j : ℝ) + 1) * ((j : ℝ) + 2)))⁻¹ *
        ((Real.sqrt (m : ℝ) * (m : ℝ)⁻¹) *
          (Real.sqrt (2 * (j : ℝ) + 3) * (Real.sqrt (2 * (j : ℝ) + 3))⁻¹) *
          ∑ i : Fin m, -Polynomial.shiftedLegendreOrthonormal (j + 1) (u i)) by ring]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one, hm_sqrt_id]

private noncomputable def adTruncStat (J : ℕ) {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, adWt j *
    ((Real.sqrt (m : ℝ))⁻¹ *
      ∑ i : Fin m, -Polynomial.shiftedLegendreOrthonormal (j + 1) (u i)) ^ 2

private lemma adTruncStat_le_andersonDarlingUniformStat (J : ℕ) {m : ℕ} [NeZero m]
    {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    adTruncStat J u ≤ andersonDarlingUniformStat u := by
  have heq : adTruncStat J u = ∑ j ∈ Finset.range J,
      (∫ t in Set.Ioo (0 : ℝ) 1, adLegendreFun u t * andersonDarlingLegendreBasis j t) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [adTruncStat, adWt]
    rw [fourierCoeff_adLegendreFun_eq hu j]
    simp only [mul_pow, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤
      ((j : ℝ) + 1) * ((j : ℝ) + 2)),
      Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [heq]
  exact bessel_andersonDarlingUniform hu J

private lemma integral_shiftedLegendreOrthonormal_uniformUnit_zero (j : ℕ) :
    ∫ u, -Polynomial.shiftedLegendreOrthonormal (j + 1) u ∂uniformUnitMeasure = 0 := by
  rw [integral_neg, uniformUnitMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := Polynomial.integral_shiftedLegendreOrthonormal_mul (j + 1) 0
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Polynomial.shiftedLegendreOrthonormal_zero, mul_one] at h
  rw [h, neg_zero]

private lemma integral_shiftedLegendreOrthonormal_uniformUnit_sq (j : ℕ) :
    ∫ u, (-Polynomial.shiftedLegendreOrthonormal (j + 1) u) ^ 2 ∂uniformUnitMeasure = 1 := by
  simp_rw [neg_sq, sq]
  rw [uniformUnitMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    Polynomial.integral_shiftedLegendreOrthonormal_mul (j + 1) (j + 1)]
  simp

private lemma adWt_eq (j : ℕ) :
    adWt j = ((j : ℝ) + 1)⁻¹ - (((j + 1 : ℕ) : ℝ) + 1)⁻¹ := by
  dsimp [adWt]; push_cast; field_simp; ring

private lemma integral_adTruncStat_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : ℕ) {m : ℕ} [NeZero m] {U : Fin m → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_map : ∀ i, P.map (U i) = uniformUnitMeasure)
    (hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P) :
    Integrable (fun ω ↦ adTruncStat J (fun i ↦ U i ω)) P ∧
      ∫ ω, adTruncStat J (fun i ↦ U i ω) ∂P = 1 - ((J : ℝ) + 1)⁻¹ := by
  have _ : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have hU_law : ∀ i, HasLaw (U i) uniformUnitMeasure P :=
    fun i ↦ ⟨(hU_meas i).aemeasurable, hU_map i⟩
  let Y : ℕ → Fin m → Ω → ℝ := fun j i ω ↦
    -Polynomial.shiftedLegendreOrthonormal (j + 1) (U i ω)
  have hY_meas (j : ℕ) (i : Fin m) : Measurable (Y j i) :=
    ((Polynomial.continuous_shiftedLegendreOrthonormal (j + 1)).neg.measurable).comp (hU_meas i)
  have hY_memLp (j : ℕ) (i : Fin m) : MemLp (Y j i) 2 P := by
    refine MemLp.of_bound (hY_meas j i).aestronglyMeasurable
      (Real.sqrt (2 * ((j + 1 : ℕ) : ℝ) + 1)) ?_
    filter_upwards [uniformUnit_ae_Ioo_fin hU_law] with ω hω
    rw [Real.norm_eq_abs]; dsimp [Y]; rw [abs_neg]
    exact Polynomial.abs_shiftedLegendreOrthonormal_le (j + 1) ⟨(hω i).1.le, (hω i).2.le⟩
  have hY_zero (j : ℕ) (i : Fin m) : ∫ ω, Y j i ω ∂P = 0 := by
    let g : ℝ → ℝ := fun u ↦ -Polynomial.shiftedLegendreOrthonormal (j + 1) u
    have hcont : Continuous g := (Polynomial.continuous_shiftedLegendreOrthonormal (j + 1)).neg
    have hmap := integral_map (μ := P) (hU_meas i).aemeasurable hcont.aestronglyMeasurable
    change ∫ ω, g (U i ω) ∂P = 0
    rw [← hmap, hU_map i]
    exact integral_shiftedLegendreOrthonormal_uniformUnit_zero j
  have hY_sq (j : ℕ) (i : Fin m) : ∫ ω, (Y j i ω) ^ 2 ∂P = 1 := by
    let g : ℝ → ℝ := fun u ↦ (-Polynomial.shiftedLegendreOrthonormal (j + 1) u) ^ 2
    have hcont : Continuous g :=
      ((Polynomial.continuous_shiftedLegendreOrthonormal (j + 1)).neg).pow 2
    have hmap := integral_map (μ := P) (hU_meas i).aemeasurable hcont.aestronglyMeasurable
    change ∫ ω, g (U i ω) ∂P = 1
    rw [← hmap, hU_map i]
    exact integral_shiftedLegendreOrthonormal_uniformUnit_sq j
  have hterm_int (j : ℕ) :
      Integrable (fun ω ↦ adWt j * ((Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin m, Y j i ω) ^ 2) P := by
    have hsum_Lp : MemLp (fun ω ↦ ∑ i : Fin m, Y j i ω) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ hY_memLp j i
    exact ((hsum_Lp.const_mul (Real.sqrt (m : ℝ))⁻¹).integrable_sq).const_mul (adWt j)
  have hterm_val (j : ℕ) :
      ∫ ω, adWt j * ((Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin m, Y j i ω) ^ 2 ∂P = adWt j := by
    have hmul_int (i k : Fin m) : Integrable (fun ω ↦ Y j i ω * Y j k ω) P :=
      (hY_memLp j i).integrable_mul (hY_memLp j k)
    have hsum_sq : (fun ω ↦ (∑ i : Fin m, Y j i ω) ^ 2) =
        fun ω ↦ ∑ i : Fin m, ∑ k : Fin m, Y j i ω * Y j k ω := by
      ext ω; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    have hcross (i k : Fin m) : ∫ ω, Y j i ω * Y j k ω ∂P = if i = k then 1 else 0 := by
      by_cases hik : i = k
      · subst hik; simp_rw [← sq]; simp [hY_sq j i]
      · simp only [hik, ↓reduceIte]
        have hind : IndepFun (Y j i) (Y j k) P :=
          (hU_indep hik).comp
            (Polynomial.continuous_shiftedLegendreOrthonormal (j + 1)).neg.measurable
            (Polynomial.continuous_shiftedLegendreOrthonormal (j + 1)).neg.measurable
        rw [hind.integral_fun_mul_eq_mul_integral
            (hY_memLp j i).aestronglyMeasurable (hY_memLp j k).aestronglyMeasurable,
          hY_zero j i, zero_mul]
    have hS : ∫ ω, (∑ i : Fin m, Y j i ω) ^ 2 ∂P = (m : ℝ) := by
      rw [hsum_sq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hmul_int i k]
      simp_rw [integral_finsetSum _ fun k _ ↦ hmul_int _ k, hcross]
      simp
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m), ← mul_assoc]
    rw [integral_const_mul, hS]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos m).ne'
    rw [mul_assoc, inv_mul_cancel₀ hm_ne, mul_one]
  change Integrable (fun ω ↦ ∑ j ∈ Finset.range J,
      adWt j * ((Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin m, Y j i ω) ^ 2) P ∧
    ∫ ω, ∑ j ∈ Finset.range J,
      adWt j * ((Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin m, Y j i ω) ^ 2 ∂P = 1 - ((J : ℝ) + 1)⁻¹
  refine ⟨integrable_finsetSum _ fun j _ ↦ hterm_int j, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
  simp_rw [hterm_val, adWt_eq, Finset.sum_range_sub' (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) J]
  simp

private lemma integral_abs_andersonDarlingUniformStat_sub_trunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (J : ℕ) {m : ℕ} [NeZero m] {U : Fin m → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_map : ∀ i, P.map (U i) = uniformUnitMeasure)
    (hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P) :
    Integrable (fun ω ↦ |andersonDarlingUniformStat (fun i ↦ U i ω) -
        adTruncStat J (fun i ↦ U i ω)|) P ∧
      ∫ ω, |andersonDarlingUniformStat (fun i ↦ U i ω) -
          adTruncStat J (fun i ↦ U i ω)| ∂P = ((J : ℝ) + 1)⁻¹ := by
  have _ : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have hU_law : ∀ i, HasLaw (U i) uniformUnitMeasure P :=
    fun i ↦ ⟨(hU_meas i).aemeasurable, hU_map i⟩
  have had := integrable_andersonDarlingUniformStat hU_meas hU_map hU_indep
  have htr := integral_adTruncStat_eq J hU_meas hU_map hU_indep
  have hae : (fun ω ↦ |andersonDarlingUniformStat (fun i ↦ U i ω) -
        adTruncStat J (fun i ↦ U i ω)|) =ᵐ[P]
      fun ω ↦ andersonDarlingUniformStat (fun i ↦ U i ω) - adTruncStat J (fun i ↦ U i ω) := by
    filter_upwards [uniformUnit_ae_Ioo_fin hU_law] with ω hω
    exact abs_of_nonneg (sub_nonneg.mpr (adTruncStat_le_andersonDarlingUniformStat J hω))
  refine ⟨(had.1.sub htr.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub had.1 htr.1, had.2, htr.2]
  ring

private lemma aemeasurable_andersonDarlingUniformStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} [NeZero m] {U : Fin m → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_map : ∀ i, P.map (U i) = uniformUnitMeasure)
    (hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P) :
    AEMeasurable (fun ω ↦ andersonDarlingUniformStat (fun i ↦ U i ω)) P :=
  (integrable_andersonDarlingUniformStat hU_meas hU_map hU_indep).1.aemeasurable

private lemma hasLaw_proj_andersonDarlingLimitMeasure (J : ℕ) :
    HasLaw (fun z : ℕ → ℝ ↦ WithLp.toLp 2 (fun j : Fin J ↦ z j.val))
      (multivariateGaussian 0 (1 : Matrix (Fin J) (Fin J) ℝ))
      andersonDarlingLimitMeasure := by
  have hmeas_res : Measurable (fun (z : ℕ → ℝ) (j : Fin J) ↦ z j.val) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hmeas_lp : Measurable (WithLp.toLp 2 : (Fin J → ℝ) → EuclideanSpace ℝ (Fin J)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable
  refine ⟨(hmeas_lp.comp hmeas_res).aemeasurable, ?_⟩
  rw [show (fun z : ℕ → ℝ ↦ WithLp.toLp 2 (fun j : Fin J ↦ z j.val)) =
      (WithLp.toLp 2 : (Fin J → ℝ) → EuclideanSpace ℝ (Fin J)) ∘
        (fun z (j : Fin J) ↦ z j.val) from rfl,
    ← Measure.map_map hmeas_lp hmeas_res, andersonDarlingLimitMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi, map_pi_eq_stdGaussian, multivariateGaussian_zero_one]

private lemma integrable_and_integral_trunc_limit (J : ℕ) :
    Integrable (fun z : ℕ → ℝ ↦ ∑ j : Fin J, adWt j.val * (z j.val) ^ 2)
        andersonDarlingLimitMeasure ∧
      ∫ z : ℕ → ℝ, (∑ j : Fin J, adWt j.val * (z j.val) ^ 2) ∂andersonDarlingLimitMeasure =
        1 - ((J : ℝ) + 1)⁻¹ := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hterm_int (j : Fin J) :
      Integrable (fun z : ℕ → ℝ ↦ adWt j.val * (z j.val) ^ 2) andersonDarlingLimitMeasure := by
    let g : ℝ → ℝ := fun x ↦ adWt j.val * x ^ 2
    have hcont : Continuous g := continuous_const.mul (continuous_pow 2)
    have hgm : Integrable g (gaussianReal 0 1) := hsq.const_mul _
    rw [← adLimit_map_eval j.val] at hgm
    exact (integrable_map_measure hcont.aestronglyMeasurable
      (measurable_pi_apply j.val).aemeasurable).mp hgm
  have hterm_val (j : Fin J) :
      ∫ z : ℕ → ℝ, adWt j.val * (z j.val) ^ 2 ∂andersonDarlingLimitMeasure = adWt j.val := by
    let g : ℝ → ℝ := fun x ↦ adWt j.val * x ^ 2
    have hcont : Continuous g := continuous_const.mul (continuous_pow 2)
    have hm := integral_map (μ := andersonDarlingLimitMeasure)
      (φ := fun z : ℕ → ℝ ↦ z j.val) (measurable_pi_apply j.val).aemeasurable
      hcont.aestronglyMeasurable
    change ∫ z : ℕ → ℝ, g (z j.val) ∂andersonDarlingLimitMeasure = adWt j.val
    rw [← hm, adLimit_map_eval, integral_const_mul,
      TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp
  refine ⟨integrable_finsetSum _ fun j _ ↦ hterm_int j, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
  simp_rw [hterm_val, Fin.sum_univ_eq_sum_range, adWt_eq,
    Finset.sum_range_sub' (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) J]
  simp

/-- **Karhunen–Loève weak convergence for the uniform Anderson–Darling statistic**:
for i.i.d. $U_0, U_1, \dots \sim \mathrm{Unif}(0, 1)$, the Anderson–Darling statistics
$A_{m+1}^2(U_0, \dots, U_m)$ converge in distribution as $m \to \infty$ to the Karhunen–Loève
series `andersonDarlingLimitRV` under `andersonDarlingLimitMeasure`. -/
theorem tendstoInDistribution_andersonDarlingUniformStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (hindep : iIndepFun U P) (hlaw : ∀ n, HasLaw (U n) uniformUnitMeasure P) :
    TendstoInDistribution
      (fun m ω ↦ andersonDarlingUniformStat (fun i : Fin (m + 1) ↦ U i.val ω))
      atTop andersonDarlingLimitRV (fun _ ↦ P) andersonDarlingLimitMeasure := by
  have _ : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  let U' : ℕ → Ω → ℝ := fun n ↦ (hlaw n).aemeasurable.mk (U n)
  have hU'_meas : ∀ n, Measurable (U' n) := fun n ↦ (hlaw n).aemeasurable.measurable_mk
  have hU'_ae : ∀ n, U n =ᵐ[P] U' n := fun n ↦ (hlaw n).aemeasurable.ae_eq_mk
  have hU'_law : ∀ n, HasLaw (U' n) uniformUnitMeasure P := fun n ↦ (hlaw n).congr (hU'_ae n).symm
  have hU'_indep : iIndepFun U' P := hindep.congr hU'_ae
  let A'_m : ℕ → Ω → ℝ := fun m ω ↦ andersonDarlingUniformStat (fun i : Fin (m + 1) ↦ U' i.val ω)
  have hA'_meas (m : ℕ) : AEMeasurable (A'_m m) P :=
    aemeasurable_andersonDarlingUniformStat (fun i ↦ hU'_meas i.val)
      (fun i ↦ (hU'_law i.val).map_eq)
      (fun _ _ hij ↦ hU'_indep.indepFun (Fin.val_injective.ne hij))
  have hAA'_ae (m : ℕ) :
      (fun ω ↦ andersonDarlingUniformStat (fun i : Fin (m + 1) ↦ U i.val ω)) =ᵐ[P] A'_m m := by
    filter_upwards [ae_all_iff.mpr fun i : Fin (m + 1) ↦ hU'_ae i.val] with ω hω
    dsimp [A'_m]; rw [show (fun i : Fin (m + 1) ↦ U i.val ω) =
      fun i ↦ U' i.val ω from funext hω]
  refine (MeasureTheory.TendstoInDistribution.of_tendsto_charFun hA'_meas
    aemeasurable_andersonDarlingLimitRV fun t ↦ ?_).congr (fun m ↦ (hAA'_ae m).symm)
    EventuallyEq.rfl
  by_cases ht0 : t = 0
  · subst ht0; simp [charFun_zero]
  have ht_pos : 0 < |t| := abs_pos.mpr ht0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, |t| * ((J : ℝ) + 1)⁻¹ < ε / 3 := by
    obtain ⟨J, hJ⟩ := exists_nat_gt (3 * |t| / ε)
    refine ⟨J, ?_⟩
    have h1 : 3 * |t| / ε < (J : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    calc |t| * ((J : ℝ) + 1)⁻¹ = |t| / ((J : ℝ) + 1) := by rw [← div_eq_mul_inv]
      _ < ε / 3 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun k ω ↦
    WithLp.toLp 2 (fun j : Fin J ↦ -Polynomial.shiftedLegendreOrthonormal (j.val + 1) (U' k ω))
  have hV_meas (k : ℕ) : Measurable (V k) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        (Polynomial.continuous_shiftedLegendreOrthonormal (j.val + 1)).neg.measurable.comp
          (hU'_meas k))
  have hV_indep : iIndepFun V P := hU'_indep.comp
    (fun _ u ↦ WithLp.toLp 2 (fun j : Fin J ↦ -Polynomial.shiftedLegendreOrthonormal (j.val + 1) u))
    fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        (Polynomial.continuous_shiftedLegendreOrthonormal (j.val + 1)).neg.measurable)
  have hV_ident (k : ℕ) : IdentDistrib (V k) (V 0) P P := by
    refine ⟨(hV_meas k).aemeasurable, (hV_meas 0).aemeasurable, ?_⟩
    let g : ℝ → EuclideanSpace ℝ (Fin J) := fun u ↦
      WithLp.toLp 2 (fun j : Fin J ↦ -Polynomial.shiftedLegendreOrthonormal (j.val + 1) u)
    have hg : Measurable g := (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        (Polynomial.continuous_shiftedLegendreOrthonormal (j.val + 1)).neg.measurable)
    change P.map (g ∘ U' k) = P.map (g ∘ U' 0)
    rw [← Measure.map_map hg (hU'_meas k), ← Measure.map_map hg (hU'_meas 0),
      (hU'_law k).map_eq, (hU'_law 0).map_eq]
  have hU'0_ae : ∀ᵐ ω ∂P, U' 0 ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change P (U' 0 ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply (hU'_meas 0) measurableSet_Icc.compl, (hU'_law 0).map_eq,
      uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Icc.compl]
    simp
  have hV_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖V 0 ω‖ ≤ C := by
    let C : ℝ := Real.sqrt (∑ j : Fin J, (Real.sqrt (2 * ((j.val + 1 : ℕ) : ℝ) + 1)) ^ 2)
    refine ⟨C, ?_⟩
    filter_upwards [hU'0_ae] with ω hω
    have hC_sq : C ^ 2 = ∑ j : Fin J, (Real.sqrt (2 * ((j.val + 1 : ℕ) : ℝ) + 1)) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq_le : ‖V 0 ω‖ ^ 2 ≤ C ^ 2 := by
      rw [hC_sq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have habs : |(V 0 ω) j| ≤ Real.sqrt (2 * ((j.val + 1 : ℕ) : ℝ) + 1) := by
        dsimp [V]
        rw [abs_neg]
        exact Polynomial.abs_shiftedLegendreOrthonormal_le (j.val + 1) hω
      rw [← sq_abs ((V 0 ω) j)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [← Real.sqrt_sq (norm_nonneg _)]
    calc Real.sqrt (‖V 0 ω‖ ^ 2) ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = C := Real.sqrt_sq (Real.sqrt_nonneg _)
  obtain ⟨C, hC⟩ := hV_bdd
  have hV_Lp : MemLp (V 0) 2 P := MemLp.of_bound (hV_meas 0).aestronglyMeasurable C hC
  have hV_coord_int (j : Fin J) : ∫ ω, V 0 ω j ∂P = 0 := by
    let g : ℝ → ℝ := fun u ↦ -Polynomial.shiftedLegendreOrthonormal (j.val + 1) u
    have hcont : Continuous g := (Polynomial.continuous_shiftedLegendreOrthonormal (j.val + 1)).neg
    have hmap := integral_map (μ := P) (hU'_meas 0).aemeasurable hcont.aestronglyMeasurable
    change ∫ ω, g (U' 0 ω) ∂P = 0
    rw [← hmap, (hU'_law 0).map_eq]
    exact integral_shiftedLegendreOrthonormal_uniformUnit_zero j.val
  have hV_mean : ∫ ω, V 0 ω ∂P = 0 := by
    ext j
    have hcomp := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin J) →L[ℝ] ℝ).integral_comp_comm
      (hV_Lp.integrable one_le_two)
    change (EuclideanSpace.proj j) (∫ ω, V 0 ω ∂P) = 0
    rw [← hcomp]
    exact hV_coord_int j
  have hV_cov : TauCeti.covMatrix (P.map (V 0)) = 1 := by
    ext a b
    rw [ProbabilityTheory.covMatrix_map_apply hV_Lp a b]
    have ha_Lp : MemLp (fun ω ↦ V 0 ω a) 2 P :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin J) →L[ℝ] ℝ).comp_memLp' hV_Lp
    have hb_Lp : MemLp (fun ω ↦ V 0 ω b) 2 P :=
      (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin J) →L[ℝ] ℝ).comp_memLp' hV_Lp
    rw [covariance_eq_sub ha_Lp hb_Lp]
    have hm1 : ∫ ω, V 0 ω a ∂P = 0 := hV_coord_int a
    have hm2 : ∫ ω, V 0 ω b ∂P = 0 := hV_coord_int b
    rw [hm1, hm2, mul_zero, sub_zero]
    let g : ℝ → ℝ := fun u ↦ Polynomial.shiftedLegendreOrthonormal (a.val + 1) u *
      Polynomial.shiftedLegendreOrthonormal (b.val + 1) u
    have hcont : Continuous g :=
      (Polynomial.continuous_shiftedLegendreOrthonormal _).mul
        (Polynomial.continuous_shiftedLegendreOrthonormal _)
    have heq : (fun ω ↦ V 0 ω a * V 0 ω b) = fun ω ↦ g (U' 0 ω) := by
      ext ω; dsimp [V, g]; ring
    have hmap := integral_map (μ := P) (hU'_meas 0).aemeasurable hcont.aestronglyMeasurable
    change ∫ ω, V 0 ω a * V 0 ω b ∂P = (1 : Matrix (Fin J) (Fin J) ℝ) a b
    rw [heq, ← hmap, (hU'_law 0).map_eq, uniformUnitMeasure_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
        Polynomial.integral_shiftedLegendreOrthonormal_mul]
    simp [Matrix.one_apply, Fin.ext_iff]
  let Z_J : (ℕ → ℝ) → EuclideanSpace ℝ (Fin J) := fun z ↦
    WithLp.toLp 2 (fun j : Fin J ↦ z j.val)
  have hZ_J_law : HasLaw Z_J
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (V 0)))) andersonDarlingLimitMeasure := by
    rw [hV_cov]; exact hasLaw_proj_andersonDarlingLimitMeasure J
  have hCLT := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hV_indep hV_ident hV_Lp hZ_J_law
  simp_rw [hV_mean, smul_zero, sub_zero] at hCLT
  let L_J : EuclideanSpace ℝ (Fin J) → ℝ := fun v ↦ ∑ j : Fin J, adWt j.val * (v j) ^ 2
  have hL_J_cont : Continuous L_J := continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((EuclideanSpace.proj j).continuous.pow 2)
  have hCLT_L : TendstoInDistribution
      (fun m ω ↦ adTruncStat J (fun i : Fin (m + 1) ↦ U' i.val ω))
      atTop (L_J ∘ Z_J) (fun _ ↦ P) andersonDarlingLimitMeasure := by
    have hcomp := (hCLT.comp_tendsto (tendsto_add_atTop_nat 1)).continuous_comp hL_J_cont
    refine hcomp.congr (fun m ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun z ↦ rfl)
    dsimp [Function.comp_def, L_J, adTruncStat]
    have hsum_coord (j : Fin J) : (∑ k ∈ Finset.range (m + 1), V k ω) j =
        ∑ i : Fin (m + 1), -Polynomial.shiftedLegendreOrthonormal (j.val + 1) (U' i.val ω) := by
      have hproj := map_sum (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin J) →L[ℝ] ℝ)
        (fun k ↦ V k ω) (Finset.range (m + 1))
      change (EuclideanSpace.proj j) (∑ k ∈ Finset.range (m + 1), V k ω) = _
      rw [hproj]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ -Polynomial.shiftedLegendreOrthonormal (j.val + 1) (U' i ω)) (m + 1)).symm
    have hfin_eq : (∑ j : Fin J, adWt j.val *
        ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * (∑ k ∈ Finset.range (m + 1), V k ω) j) ^ 2) =
        ∑ j ∈ Finset.range J, adWt j *
          ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
            ∑ i : Fin (m + 1), -Polynomial.shiftedLegendreOrthonormal (j +
              1) (U' i.val ω)) ^ 2 := by
      calc (∑ j : Fin J, adWt j.val *
            ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * (∑ k ∈ Finset.range (m + 1), V k ω) j) ^ 2)
          = ∑ j : Fin J, adWt j.val * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              ∑ i : Fin (m + 1),
                -Polynomial.shiftedLegendreOrthonormal (j.val + 1) (U' i.val ω)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hsum_coord j]
        _ = ∑ j ∈ Finset.range J, adWt j * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              ∑ i : Fin (m + 1),
                -Polynomial.shiftedLegendreOrthonormal (j + 1) (U' i.val ω)) ^ 2 :=
            Fin.sum_univ_eq_sum_range (fun j ↦ adWt j * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              ∑ i : Fin (m + 1),
                -Polynomial.shiftedLegendreOrthonormal (j + 1) (U' i.val ω)) ^ 2) J
    simpa only [PiLp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one] using hfin_eq
  have hchar_conv := hCLT_L.tendsto_charFun t
  rw [Metric.tendsto_atTop] at hchar_conv
  obtain ⟨M, hM⟩ := hchar_conv (ε / 3) (by positivity)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hS_meas (n : ℕ) : AEMeasurable (fun ω ↦ adTruncStat J (fun i : Fin (n +
    1) ↦ U' i.val ω)) P :=
    hCLT_L.forall_aemeasurable n
  have h1 : dist (charFun (P.map (A'_m m)) t)
      (charFun (P.map (fun ω ↦ adTruncStat J (fun i : Fin (m + 1) ↦ U' i.val ω))) t) < ε / 3 := by
    rw [dist_eq_norm]
    have hdiff := integral_abs_andersonDarlingUniformStat_sub_trunc J
      (fun i : Fin (m + 1) ↦ hU'_meas i.val) (fun i ↦ (hU'_law i.val).map_eq)
      (fun _ _ hij ↦ hU'_indep.indepFun (Fin.val_injective.ne hij))
    have hle := ProbabilityTheory.norm_charFun_map_sub_le_integral_norm_sub
      (hS_meas m) (hA'_meas m) hdiff.1 t
    simp only [Real.norm_eq_abs] at hle
    exact (hle.trans_eq (by rw [hdiff.2])).trans_lt hJ
  have h2 : dist (charFun (P.map (fun ω ↦ adTruncStat J (fun i : Fin (m + 1) ↦ U' i.val ω))) t)
      (charFun (andersonDarlingLimitMeasure.map (L_J ∘ Z_J)) t) < ε / 3 := hM m hm
  have h3 : dist (charFun (andersonDarlingLimitMeasure.map (L_J ∘ Z_J)) t)
      (charFun (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) t) < ε / 3 := by
    rw [dist_eq_norm, norm_sub_rev]
    have hLZ := integrable_and_integral_trunc_limit J
    have hLZ_int : Integrable (L_J ∘ Z_J) andersonDarlingLimitMeasure := hLZ.1
    have hLZ_val : ∫ z, (L_J ∘ Z_J) z ∂andersonDarlingLimitMeasure = 1 - ((J : ℝ) + 1)⁻¹ := hLZ.2
    have hdiff_ae : (fun z : ℕ →
      ℝ ↦ |(L_J ∘ Z_J) z - andersonDarlingLimitRV z|) =ᵐ[andersonDarlingLimitMeasure]
        fun z ↦ andersonDarlingLimitRV z - (L_J ∘ Z_J) z := by
      filter_upwards [adLimitENN_ae_lt_top, adLimitRV_ae_eq_toReal] with z hfin hrv
      have hsum_le : ∑ j ∈ Finset.range J,
          ENNReal.ofReal (adWt j * (z j) ^ 2) ≤
          ∑' j : ℕ, ENNReal.ofReal ((((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2) :=
        Summable.sum_le_tsum (Finset.range J) (fun _ _ ↦ by positivity) CompleteLattice.summable
      have hle : (L_J ∘ Z_J) z ≤ andersonDarlingLimitRV z := by
        dsimp [Function.comp_def, L_J, Z_J]
        have hfin_eq : (∑ j : Fin J, adWt j.val * (z j.val) ^ 2) =
            ∑ j ∈ Finset.range J, adWt j * (z j) ^ 2 :=
          Fin.sum_univ_eq_sum_range (fun j ↦ adWt j * (z j) ^ 2) J
        rw [hfin_eq, hrv]
        have h1' : ∑ j ∈ Finset.range J, adWt j * (z j) ^ 2 =
            (∑ j ∈ Finset.range J, ENNReal.ofReal (adWt j * (z j) ^ 2)).toReal := by
          rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ENNReal.toReal_ofReal (by dsimp [adWt]; positivity)]
        rw [h1']
        exact ENNReal.toReal_mono hfin.ne hsum_le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff_int : Integrable (fun z ↦ ‖andersonDarlingLimitRV z - (L_J ∘ Z_J) z‖)
        andersonDarlingLimitMeasure := (integrable_andersonDarlingLimitRV.sub hLZ_int).norm
    have hcf := ProbabilityTheory.norm_charFun_map_sub_le_integral_norm_sub
      hLZ_int.aemeasurable aemeasurable_andersonDarlingLimitRV hdiff_int t
    simp only [Real.norm_eq_abs] at hcf
    have hint_eq : ∫ z, |andersonDarlingLimitRV z - (L_J ∘ Z_J) z| ∂andersonDarlingLimitMeasure =
        ((J : ℝ) + 1)⁻¹ := by
      have hdiff_ae' : (fun z ↦ |andersonDarlingLimitRV z -
        (L_J ∘ Z_J) z|) =ᵐ[andersonDarlingLimitMeasure]
          fun z ↦ andersonDarlingLimitRV z - (L_J ∘ Z_J) z := by
        filter_upwards [hdiff_ae] with z hz; simpa only [abs_sub_comm] using hz
      rw [integral_congr_ae hdiff_ae', integral_sub integrable_andersonDarlingLimitRV hLZ_int,
        integral_andersonDarlingLimitRV_eq_one, hLZ_val]
      ring
    exact (hcf.trans_eq (by rw [hint_eq])).trans_lt hJ
  have htri : dist (charFun (P.map (A'_m m)) t)
      (charFun (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) t) ≤
      dist (charFun (P.map (A'_m m)) t)
        (charFun (P.map (fun ω ↦ adTruncStat J (fun i : Fin (m + 1) ↦ U' i.val ω))) t) +
      dist (charFun (P.map (fun ω ↦ adTruncStat J (fun i : Fin (m + 1) ↦ U' i.val ω))) t)
        (charFun (andersonDarlingLimitMeasure.map (L_J ∘ Z_J)) t) +
      dist (charFun (andersonDarlingLimitMeasure.map (L_J ∘ Z_J)) t)
        (charFun (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) t) := by
    let x := charFun (P.map (A'_m m)) t
    let y := charFun (P.map (fun ω ↦ adTruncStat J (fun i : Fin (m + 1) ↦ U' i.val ω))) t
    let w := charFun (andersonDarlingLimitMeasure.map (L_J ∘ Z_J)) t
    let z := charFun (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) t
    calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
      _ ≤ dist x y + (dist y w + dist w z) := add_le_add_right (dist_triangle y w z) (dist x y)
      _ = dist x y + dist y w + dist w z := by ring
  linarith

/-- **Karhunen–Loève weak convergence for the Anderson–Darling statistic**:
for any atomless Borel probability measure $Q$ and any i.i.d. sequence $X_0, X_1, \dots \sim Q$,
the Anderson–Darling statistics $A_{m+1}^2(X_0, \dots, X_m; Q)$ converge in distribution as
$m \to \infty$ to `andersonDarlingLimitRV` under `andersonDarlingLimitMeasure`. -/
theorem tendstoInDistribution_andersonDarlingStat
    (Q : Measure ℝ) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) Q P) :
    TendstoInDistribution
      (fun m ω ↦ andersonDarlingStat Q (fun i : Fin (m + 1) ↦ X i.val ω))
      atTop andersonDarlingLimitRV (fun _ ↦ P) andersonDarlingLimitMeasure := by
  let X' : ℕ → Ω → ℝ := fun n ↦ (hlaw n).aemeasurable.mk (X n)
  have hX'_meas : ∀ n, Measurable (X' n) := fun n ↦ (hlaw n).aemeasurable.measurable_mk
  have hX'_ae : ∀ n, X n =ᵐ[P] X' n := fun n ↦ (hlaw n).aemeasurable.ae_eq_mk
  have hX'_law : ∀ n, HasLaw (X' n) Q P := fun n ↦ (hlaw n).congr (hX'_ae n).symm
  have hX'_indep : iIndepFun X' P := hindep.congr hX'_ae
  let U : ℕ → Ω → ℝ := fun n ω ↦ cdf Q (X' n ω)
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦ (cdf Q).mono.measurable.comp (hX'_meas n)
  have hU_law : ∀ n, HasLaw (U n) uniformUnitMeasure P := fun n ↦ by
    refine ⟨(hU_meas n).aemeasurable, ?_⟩
    rw [show U n = cdf Q ∘ X' n from rfl,
      ← Measure.map_map (cdf Q).mono.measurable (hX'_meas n), (hX'_law n).map_eq,
      Measure.cdf_map_eq_volume_restrict Q, uniformUnitMeasure_def]
  have hU_indep : iIndepFun U P :=
    hX'_indep.comp (fun _ ↦ cdf Q) fun _ ↦ (cdf Q).mono.measurable
  have hae (m : ℕ) : (fun ω ↦ andersonDarlingUniformStat (fun i : Fin (m + 1) ↦ U i.val ω)) =ᵐ[P]
      fun ω ↦ andersonDarlingStat Q (fun i : Fin (m + 1) ↦ X i.val ω) := by
    filter_upwards [ae_all_iff.mpr fun i : Fin (m + 1) ↦ hX'_ae i.val] with ω hω
    rw [show (fun i : Fin (m + 1) ↦ X i.val ω) = fun i ↦ X' i.val ω from funext hω,
      andersonDarlingStat_eq_andersonDarlingUniformStat Q]
  exact (tendstoInDistribution_andersonDarlingUniformStat hU_indep hU_law).congr hae
    EventuallyEq.rfl

end KarhunenLoeve

end Statistics
