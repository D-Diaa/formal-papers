module

public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.HelmholtzHeat
public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.Pointwise

import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Heat–Frullani Semigroup Representation of the Pointwise Logarithmic Laplacian

This module establishes the heat-semigroup Frullani representation of the Chen–Weth pointwise
logarithmic Laplacian on test functions `φ ∈ 𝓓(E, ℝ)` (`dim E ≥ 1`) together with global
`L¹(0, ∞)` decay under standard Lean axioms:

1. **Exponential Frullani and Euler–Mascheroni integral calculus**
   (`Distribution.integral_frullani_exp_sub_exp_div`): exact Bochner evaluation
   `∫ u in Ioi 0, (exp (-u) - exp (-(s * u))) / u = log s` for `s > 0`, together with the step
   cutoff shift `∫ u in Ioi 0, (exp (-u) - 1_{u ≤ s⁻¹}) / u = -γ_E + log s`.
2. **Heat–Frullani representation and global `L¹(0, ∞)` decay**
   (`Distribution.heatFrullaniIntegrand`,
   `Distribution.exists_integral_abs_heatFrullaniIntegrand_le`,
   `Distribution.logLaplacianPointwise_eq_heatFrullani_integral`): for every `φ ∈ 𝓓(E, ℝ)` and
   `1 ≤ dim E`,
   `logLaplacianPointwise φ x = ∫ u in Ioi 0, (exp (-u) * φ x - (K_u ⋆ φ) x) / u`,
   with `∫ u in Ioi 0, |(exp (-u) * φ x - (K_u ⋆ φ) x) / u| ≤ C * (1 + ‖x‖) ^ (-dim E)`.

## Main declarations

* `Distribution.integral_frullani_exp_sub_exp_div`: exponential Frullani integral on `Ioi 0`.
* `Distribution.heatFrullaniIntegrand`: heat-semigroup Frullani integrand
  `(exp (-u) * f x - (K_u ⋆ f) x) / u`.
* `Distribution.measurable_heatFrullaniIntegrand_uncurry`: joint measurability of
  `(x, u) ↦ heatFrullaniIntegrand f x u` for continuous `f`.
* `Distribution.exists_integral_abs_heatFrullaniIntegrand_le`: global `L¹(Ioi 0)` integrability and
  `O((1 + ‖x‖) ^ (-dim E))` bound on `|heatFrullaniIntegrand φ x ·|`.
* `Distribution.logLaplacianPointwise_eq_heatFrullani_integral`: exact Heat–Frullani identity for
  `logLaplacianPointwise φ x` (`1 ≤ dim E`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Convolution Distributions Real RealInnerProductSpace

namespace Distribution

/-! ### 1. One-dimensional Frullani, Euler–Mascheroni, and resolvent-Laplace identities -/

section OneDimCalculus

/-- Cutoff exponential-step Frullani profile `g_a(u) = (exp (-u) - 1_{u ≤ a}) / u`. -/
private def expStepFrullani (a u : ℝ) : ℝ :=
  (Real.exp (-u) - (Iic a).indicator (fun _ ↦ (1 : ℝ)) u) / u

private lemma measurable_expStepFrullani (a : ℝ) : Measurable (expStepFrullani a) :=
  (measurable_id.neg.exp.sub (measurable_const.indicator measurableSet_Iic)).div measurable_id

/-- Integrability and `2 + |log a|` bound on `∫_{u > 0} |expStepFrullani a u|`. -/
private lemma integrableOn_expStepFrullani {a : ℝ} (ha : 0 < a) :
    IntegrableOn (expStepFrullani a) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), |expStepFrullani a u| ≤ 2 + |Real.log a| := by
  have hm : AEStronglyMeasurable (expStepFrullani a) (volume.restrict (Ioi 0)) :=
    (measurable_expStepFrullani a).aestronglyMeasurable
  have h1m_exp : ∀ u > (0 : ℝ), |(Real.exp (-u) - 1) / u| ≤ 1 := fun u hu ↦ by
    have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [abs_div, abs_of_pos hu, abs_of_nonpos (by linarith), div_le_one hu]; linarith
  have hexp_tail : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (max 1 a)) volume ∧
      ∫ u in Ioi (max 1 a), Real.exp (-u) ≤ 1 := by
    have hi0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) volume :=
      integrableOn_exp_neg_Ioi 0
    refine ⟨hi0.mono_set (Ioi_subset_Ioi (lt_of_lt_of_le zero_lt_one (le_max_left 1 a)).le), ?_⟩
    calc ∫ u in Ioi (max 1 a), Real.exp (-u)
        ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) :=
          setIntegral_mono_set hi0 (.of_forall fun u ↦ (Real.exp_pos _).le)
            (Eventually.of_forall (Ioi_subset_Ioi
              (lt_of_lt_of_le zero_lt_one (le_max_left 1 a)).le))
      _ = 1 := integral_exp_neg_Ioi_zero
  have hout : IntegrableOn (expStepFrullani a) (Ioi (max 1 a)) volume ∧
      ∫ u in Ioi (max 1 a), |expStepFrullani a u| ≤ 1 := by
    have hi : IntegrableOn (expStepFrullani a) (Ioi (max 1 a)) volume := by
      refine hexp_tail.1.mono' (measurable_expStepFrullani a).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : max 1 a < u)
      have hu1 : 1 < u := (le_max_left 1 a).trans_lt hu
      have hua : a < u := (le_max_right 1 a).trans_lt hu
      dsimp only [expStepFrullani]
      rw [Set.indicator_of_notMem (not_le.mpr hua), sub_zero, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.exp_pos _), abs_of_pos (zero_lt_one.trans hu1)]
      exact div_le_self (Real.exp_pos _).le hu1.le
    refine ⟨hi, (setIntegral_mono_on hi.abs hexp_tail.1 measurableSet_Ioi fun u hu ↦ ?_).trans
      hexp_tail.2⟩
    have hu1 : 1 < u := (le_max_left 1 a).trans_lt hu
    have hua : a < u := (le_max_right 1 a).trans_lt hu
    dsimp only [expStepFrullani]
    rw [Set.indicator_of_notMem (not_le.mpr hua), sub_zero, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (zero_lt_one.trans hu1)]
    exact div_le_self (Real.exp_pos _).le hu1.le
  rcases le_or_gt a 1 with ha1 | ha1
  · have hmax : max 1 a = 1 := max_eq_left ha1
    rw [hmax] at hout
    have hin1 : IntegrableOn (expStepFrullani a) (Ioc 0 a) volume ∧
        ∫ u in Ioc 0 a, |expStepFrullani a u| ≤ 1 := by
      have hi : IntegrableOn (expStepFrullani a) (Ioc 0 a) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
          (measurable_expStepFrullani a).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        dsimp only [expStepFrullani]
        rw [Set.indicator_of_mem hu.2, Real.norm_eq_abs]; exact h1m_exp u hu.1
      refine ⟨hi, ?_⟩
      calc ∫ u in Ioc 0 a, |expStepFrullani a u|
          ≤ ∫ _ in Ioc (0 : ℝ) a, (1 : ℝ) :=
            setIntegral_mono_on hi.abs (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc fun u hu ↦ by
                dsimp only [expStepFrullani]; rw [Set.indicator_of_mem hu.2]; exact h1m_exp u hu.1
        _ = a := by simp [Measure.real, ENNReal.toReal_ofReal ha.le]
        _ ≤ 1 := ha1
    have hin2 : IntegrableOn (expStepFrullani a) (Ioc a 1) volume ∧
        ∫ u in Ioc a 1, |expStepFrullani a u| ≤ |Real.log a| := by
      have hinv_ii : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a 1 :=
        (continuousOn_id.inv₀ fun u hu ↦
          ne_of_gt (ha.trans_le (uIcc_of_le ha1 ▸ hu).1)).intervalIntegrable
      have hinv_ioc : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc a 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).mp hinv_ii
      have hpt : ∀ u ∈ Ioc a 1, |expStepFrullani a u| ≤ u⁻¹ := fun u hu ↦ by
        have hu_pos : 0 < u := ha.trans hu.1
        dsimp only [expStepFrullani]
        rw [Set.indicator_of_notMem (not_le.mpr hu.1), sub_zero, abs_div,
          abs_of_pos (Real.exp_pos _), abs_of_pos hu_pos, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.mpr hu_pos).le
          (Real.exp_le_one_iff.mpr (by linarith))
      have hi : IntegrableOn (expStepFrullani a) (Ioc a 1) volume :=
        hinv_ioc.mono' (measurable_expStepFrullani a).aestronglyMeasurable
          (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ by
            rw [Real.norm_eq_abs]; exact hpt u hu)
      refine ⟨hi, ?_⟩
      calc ∫ u in Ioc a 1, |expStepFrullani a u|
          ≤ ∫ u in Ioc a 1, u⁻¹ := setIntegral_mono_on hi.abs hinv_ioc measurableSet_Ioc hpt
        _ = -Real.log a := by
            rw [← intervalIntegral.integral_of_le ha1, integral_inv_of_pos ha one_pos,
              one_div, Real.log_inv]
        _ ≤ |Real.log a| := neg_le_abs _
    have hsplit : Ioi (0 : ℝ) = (Ioc 0 a ∪ Ioc a 1) ∪ Ioi 1 := by
      rw [Ioc_union_Ioc_eq_Ioc ha.le ha1, Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hdisj1 : Disjoint (Ioc 0 a) (Ioc a 1) :=
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ hu2.1.not_ge hu1.2
    have hdisj2 : Disjoint (Ioc 0 a ∪ Ioc a 1) (Ioi 1) := by
      rw [Ioc_union_Ioc_eq_Ioc ha.le ha1]
      exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ (mem_Ioi.mp hu2).not_ge hu1.2
    have htot : IntegrableOn (expStepFrullani a) (Ioi 0) volume := by
      rw [hsplit]; exact (hin1.1.union hin2.1).union hout.1
    refine ⟨htot, ?_⟩
    rw [hsplit, setIntegral_union hdisj2 measurableSet_Ioi (hin1.1.union hin2.1).abs hout.1.abs,
      setIntegral_union hdisj1 measurableSet_Ioc hin1.1.abs hin2.1.abs]
    linarith [hin1.2, hin2.2, hout.2]
  · have hmax : max 1 a = a := max_eq_right ha1.le
    rw [hmax] at hout
    have hin1 : IntegrableOn (expStepFrullani a) (Ioc 0 1) volume ∧
        ∫ u in Ioc 0 1, |expStepFrullani a u| ≤ 1 := by
      have hi : IntegrableOn (expStepFrullani a) (Ioc 0 1) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
          (measurable_expStepFrullani a).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        dsimp only [expStepFrullani]
        rw [Set.indicator_of_mem (hu.2.trans ha1.le), Real.norm_eq_abs]; exact h1m_exp u hu.1
      refine ⟨hi, ?_⟩
      calc ∫ u in Ioc 0 1, |expStepFrullani a u|
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
            setIntegral_mono_on hi.abs (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc fun u hu ↦ by
                dsimp only [expStepFrullani]; rw [Set.indicator_of_mem (hu.2.trans ha1.le)]
                exact h1m_exp u hu.1
        _ = 1 := by simp [Measure.real]
    have hin2 : IntegrableOn (expStepFrullani a) (Ioc 1 a) volume ∧
        ∫ u in Ioc 1 a, |expStepFrullani a u| ≤ |Real.log a| := by
      have hinv_ii : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 1 a :=
        (continuousOn_id.inv₀ fun u hu ↦
          ne_of_gt (zero_lt_one.trans_le (uIcc_of_le ha1.le ▸ hu).1)).intervalIntegrable
      have hinv_ioc : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc 1 a) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).mp hinv_ii
      have hpt : ∀ u ∈ Ioc 1 a, |expStepFrullani a u| ≤ u⁻¹ := fun u hu ↦ by
        have hu_pos : 0 < u := zero_lt_one.trans hu.1
        have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        dsimp only [expStepFrullani]
        rw [Set.indicator_of_mem hu.2, abs_div, abs_of_nonpos (by linarith), abs_of_pos hu_pos,
          neg_sub, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.mpr hu_pos).le (by linarith [Real.exp_pos (-u)])
      have hi : IntegrableOn (expStepFrullani a) (Ioc 1 a) volume :=
        hinv_ioc.mono' (measurable_expStepFrullani a).aestronglyMeasurable
          (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ by
            rw [Real.norm_eq_abs]; exact hpt u hu)
      refine ⟨hi, ?_⟩
      calc ∫ u in Ioc 1 a, |expStepFrullani a u|
          ≤ ∫ u in Ioc 1 a, u⁻¹ := setIntegral_mono_on hi.abs hinv_ioc measurableSet_Ioc hpt
        _ = Real.log a := by
            rw [← intervalIntegral.integral_of_le ha1.le, integral_inv_of_pos one_pos ha, div_one]
        _ ≤ |Real.log a| := le_abs_self _
    have hsplit : Ioi (0 : ℝ) = (Ioc 0 1 ∪ Ioc 1 a) ∪ Ioi a := by
      rw [Ioc_union_Ioc_eq_Ioc zero_le_one ha1.le, Ioc_union_Ioi_eq_Ioi ha.le]
    have hdisj1 : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 a) :=
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ hu2.1.not_ge hu1.2
    have hdisj2 : Disjoint (Ioc (0 : ℝ) 1 ∪ Ioc 1 a) (Ioi a) := by
      rw [Ioc_union_Ioc_eq_Ioc zero_le_one ha1.le]
      exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ (mem_Ioi.mp hu2).not_ge hu1.2
    have htot : IntegrableOn (expStepFrullani a) (Ioi 0) volume := by
      rw [hsplit]; exact (hin1.1.union hin2.1).union hout.1
    refine ⟨htot, ?_⟩
    rw [hsplit, setIntegral_union hdisj2 measurableSet_Ioi (hin1.1.union hin2.1).abs hout.1.abs,
      setIntegral_union hdisj1 measurableSet_Ioc hin1.1.abs hin2.1.abs]
    linarith [hin1.2, hin2.2, hout.2]

/-- Integrability of `u ↦ log u * exp (-u)` on `Ioi 0` and evaluation of `∫_{u > 0} g_1(u) = -γ_E`
via integration by parts on `(0, 1]` and `(1, ∞)`. -/
private lemma integral_expStepFrullani_one :
    ∫ u in Ioi (0 : ℝ), expStepFrullani 1 u = -Real.eulerMascheroniConstant := by
  have hlog_le_half : ∀ u ∈ Ioc (0 : ℝ) 1, |Real.log u| ≤ 2 * u ^ (-(1 / 2 : ℝ)) := fun u hu ↦ by
    have hu_pos : 0 < u := hu.1
    have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu.2
    have hrp_pos : 0 < u ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hu_pos _
    have h1 := Real.add_one_le_exp (Real.log (u ^ (-(1 / 2 : ℝ))))
    rw [Real.exp_log hrp_pos, Real.log_rpow hu_pos] at h1
    rw [abs_of_nonpos hlog_nonpos]; linarith
  have hlog_exp_int : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Ioi 0) volume := by
    have hin : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Ioc 0 1) volume := by
      have hrp : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by norm_num)).const_mul 2
      refine hrp.mono' ((Real.measurable_log.mul measurable_id.neg.exp).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [hu.1]))).trans (hlog_le_half u hu)
    have hout : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Ioi 1) volume := by
      have hgam2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((2 : ℝ) - 1)) (Ioi 1) volume :=
        (Real.GammaIntegral_convergent (s := 2) two_pos).mono_set (Ioi_subset_Ioi zero_le_one)
      refine hgam2.mono' ((Real.measurable_log.mul measurable_id.neg.exp).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu_pos : 0 < u := zero_lt_one.trans hu
      have hlu : 0 ≤ Real.log u := Real.log_nonneg hu.le
      have hlt : Real.log u ≤ u := by
        linarith [Real.add_one_le_exp (Real.log u), Real.exp_log hu_pos]
      rw [Real.norm_of_nonneg (mul_nonneg hlu (Real.exp_pos _).le),
        show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, mul_comm (Real.exp (-u))]
      exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hin.union hout
  have hg1_int := (integrableOn_expStepFrullani one_pos).1
  -- Difference on `Ioc 0 1` integrates to `0`.
  have hdiff_in : ∫ u in Ioc (0 : ℝ) 1,
      (expStepFrullani 1 u - Real.log u * Real.exp (-u)) = 0 := by
    let F : ℝ → ℝ := fun u ↦ (Real.exp (-u) - 1) * Real.log u
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivAt F (expStepFrullani 1 u - Real.log u * Real.exp (-u)) u := fun u hu ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1) (-Real.exp (-u)) u := by
        simpa using ((hasDerivAt_id u).neg.exp).sub_const 1
      refine (h1.mul (Real.hasDerivAt_log hu.1.ne')).congr_deriv ?_
      dsimp only [expStepFrullani]
      rw [Set.indicator_of_mem hu.2.le]; ring
    have hii : IntervalIntegrable
        (fun u : ℝ ↦ expStepFrullani 1 u - Real.log u * Real.exp (-u)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact Integrable.sub (hg1_int.mono_set Ioc_subset_Ioi_self)
        (hlog_exp_int.mono_set Ioc_subset_Ioi_self)
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun u : ℝ ↦ 2 * u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ ↦ 2 * u ^ (1 / 2 : ℝ)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num)))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hle1 : |Real.exp (-u) - 1| ≤ u := by
        have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
        have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
        rw [abs_of_nonpos (by linarith)]; linarith
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.exp (-u) - 1| * |Real.log u|
          ≤ u * (2 * u ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hle1 (hlog_le_half u ⟨hu.1, hu.2.le⟩) (abs_nonneg _) hu.1.le
        _ = 2 * (u ^ (1 : ℝ) * u ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 2 * u ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hu.1]; norm_num
    have hF1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt F 1 :=
        ((Real.continuous_exp.comp continuous_neg).sub continuous_const).continuousAt.mul
          (Real.continuousAt_log one_ne_zero)
      simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      hderiv hii hF0 hF1
    rwa [intervalIntegral.integral_of_le zero_le_one, sub_zero] at hftc
  -- Difference on `Ioi 1` integrates to `0`.
  have hdiff_out : ∫ u in Ioi (1 : ℝ),
      (expStepFrullani 1 u - Real.log u * Real.exp (-u)) = 0 := by
    let F : ℝ → ℝ := fun u ↦ Real.exp (-u) * Real.log u
    let f' : ℝ → ℝ := fun u ↦ Real.exp (-u) / u - Real.log u * Real.exp (-u)
    have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt F (f' u) u := fun u (hu : 1 ≤ u) ↦ by
      have hu_ne : u ≠ 0 := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      refine (h1.mul (Real.hasDerivAt_log hu_ne)).congr_deriv ?_
      dsimp only [f']; ring
    have heq_out : EqOn (fun u : ℝ ↦ expStepFrullani 1 u - Real.log u * Real.exp (-u)) f'
        (Ioi 1) := fun u (hu : 1 < u) ↦ by
      dsimp only [expStepFrullani, f']
      rw [Set.indicator_of_notMem (not_le.mpr hu), sub_zero]
    have hf'_int : IntegrableOn f' (Ioi 1) volume :=
      IntegrableOn.congr_fun (Integrable.sub (hg1_int.mono_set (Ioi_subset_Ioi zero_le_one))
        (hlog_exp_int.mono_set (Ioi_subset_Ioi zero_le_one))) heq_out measurableSet_Ioi
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have hdom : Tendsto (fun u : ℝ ↦ u ^ (1 : ℝ) * Real.exp (-1 * u)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := zero_lt_one.trans_le hu
      have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
      have hlt : Real.log u ≤ u := by
        linarith [Real.add_one_le_exp (Real.log u), Real.exp_log hu_pos]
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hlu), Real.rpow_one, neg_one_mul,
        mul_comm]
      exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
    rw [setIntegral_congr_fun measurableSet_Ioi heq_out,
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int hF_top]
    simp [F]
  have hdiff_tot : ∫ u in Ioi (0 : ℝ), (expStepFrullani 1 u - Real.log u * Real.exp (-u)) = 0 := by
    have hd_int : IntegrableOn (fun u : ℝ ↦ expStepFrullani 1 u - Real.log u * Real.exp (-u))
        (Ioi 0) volume := Integrable.sub hg1_int hlog_exp_int
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union
        (Set.disjoint_left.mpr fun u (hu1 : u ∈ Ioc 0 1) hu2 ↦ (mem_Ioi.mp hu2).not_ge hu1.2)
        measurableSet_Ioi (hd_int.mono_set Ioc_subset_Ioi_self)
        (hd_int.mono_set (Ioi_subset_Ioi zero_le_one)),
      hdiff_in, hdiff_out, add_zero]
  rw [integral_sub hg1_int hlog_exp_int, sub_eq_zero] at hdiff_tot
  rw [hdiff_tot, Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]

/-- Exact Frullani integral `∫_{u > 0} (exp (-u) - exp (-(s * u))) / u = log s` (`s > 0`) together
with `∫_{u > 0} expStepFrullani a u = -γ_E - log a` (`a > 0`). -/
private lemma integral_frullani_exp_and_step {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - Real.exp (-(s * u))) / u) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - Real.exp (-(s * u))) / u = Real.log s ∧
      ∫ u in Ioi (0 : ℝ), expStepFrullani s⁻¹ u = -Real.eulerMascheroniConstant + Real.log s := by
  have hg_inv := (integrableOn_expStepFrullani (inv_pos.mpr hs)).1
  -- Rescale `expStepFrullani 1` by `u ↦ s * u` on `Ioi 0`.
  let sc : ℝ → ℝ := fun u ↦ s * u
  have hsc_img : sc '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi, sc]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ mul_pos hs hu, fun hv ↦ ⟨v / s, div_pos hv hs, ?_⟩⟩
    field_simp [hs.ne']
  have hsc_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt sc s (Ioi 0) u := fun u _ ↦ by
    simpa using ((hasDerivAt_id u).const_mul s).hasDerivWithinAt
  have hsc_mono : MonotoneOn sc (Ioi (0 : ℝ)) := fun _ _ _ _ hle ↦
    mul_le_mul_of_nonneg_left hle hs.le
  have hg1 := (integrableOn_expStepFrullani one_pos).1
  have hsc_int : IntegrableOn (fun u : ℝ ↦ s • expStepFrullani 1 (s * u)) (Ioi 0) volume := by
    rw [← hsc_img] at hg1
    exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi hsc_deriv hsc_mono (expStepFrullani 1)).mp hg1
  have hsc_val : ∫ u in Ioi (0 : ℝ), s • expStepFrullani 1 (s * u) =
      -Real.eulerMascheroniConstant := by
    rw [← integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hsc_deriv
      hsc_mono (expStepFrullani 1), hsc_img, integral_expStepFrullani_one]
  have hdiff_eq : EqOn (fun u : ℝ ↦ (Real.exp (-u) - Real.exp (-(s * u))) / u)
      (fun u ↦ expStepFrullani s⁻¹ u - s • expStepFrullani 1 (s * u)) (Ioi 0) :=
    fun u (hu : 0 < u) ↦ by
      have hind_eq : (Iic s⁻¹).indicator (fun _ ↦ (1 : ℝ)) u =
          (Iic (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (s * u) := by
        have hiff : u ≤ s⁻¹ ↔ s * u ≤ 1 := by
          rw [← one_div, le_div_iff₀ hs, mul_comm]
        by_cases h : u ≤ s⁻¹
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
      dsimp only [expStepFrullani, smul_eq_mul]
      rw [hind_eq]; field_simp [hs.ne', hu.ne']; ring
  have hfrul_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - Real.exp (-(s * u))) / u)
      (Ioi 0) volume :=
    IntegrableOn.congr_fun (Integrable.sub hg_inv hsc_int) hdiff_eq.symm measurableSet_Ioi
  have hfrul_val : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - Real.exp (-(s * u))) / u = Real.log s := by
    have hf_loc : LocallyIntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) volume :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi
    have hL : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
      rw [show (1 : ℝ) = Real.exp (-0) by simp]
      exact ((Real.continuous_exp.comp continuous_neg).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hR : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have heq_f : (fun u : ℝ ↦ u⁻¹ • (Real.exp (-(1 * u)) - Real.exp (-(s * u)))) =
        fun u ↦ (Real.exp (-u) - Real.exp (-(s * u))) / u := funext fun u ↦ by
      simp [one_mul, div_eq_inv_mul]
    have h1 := Frullani.integral_Ioi_eq hf_loc one_pos hs hL hR (by rwa [heq_f])
    simp only [one_mul, smul_eq_mul, div_one, sub_zero, mul_one] at h1
    simpa only [div_eq_inv_mul] using h1
  refine ⟨hfrul_int, hfrul_val, ?_⟩
  have hsub : (∫ u in Ioi (0 : ℝ), expStepFrullani s⁻¹ u) -
      ∫ u in Ioi (0 : ℝ), s • expStepFrullani 1 (s * u) = Real.log s := by
    rw [← integral_sub hg_inv hsc_int, ← setIntegral_congr_fun measurableSet_Ioi hdiff_eq,
      hfrul_val]
  linarith [hsc_val]

/-- Exponential Frullani integral `∫ u in Ioi 0, (exp (-u) - exp (-(s * u))) / u = log s` for every
`s > 0`. -/
theorem integral_frullani_exp_sub_exp_div {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - Real.exp (-(s * u))) / u) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - Real.exp (-(s * u))) / u = Real.log s :=
  ⟨(integral_frullani_exp_and_step hs).1, (integral_frullani_exp_and_step hs).2.1⟩

end OneDimCalculus

/-! ### 2. Heat–Frullani representation and global `L¹(0, ∞)` decay on `𝓓(E, ℝ)` -/

section HeatFrullaniPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Heat-semigroup Frullani integrand `(exp (-u) * f x - (K_u ⋆ f) x) / u`. -/
@[expose] def heatFrullaniIntegrand (f : E → ℝ) (x : E) (u : ℝ) : ℝ :=
  (Real.exp (-u) * f x - (TauCeti.heatKernel u ⋆ f) x) / u

/-- Definitional unfolding of `Distribution.heatFrullaniIntegrand`. -/
theorem heatFrullaniIntegrand_def (f : E → ℝ) (x : E) (u : ℝ) :
    heatFrullaniIntegrand f x u =
      (Real.exp (-u) * f x - (TauCeti.heatKernel u ⋆ f) x) / u := rfl

/-- Joint measurability of `(x, u) ↦ heatFrullaniIntegrand f x u` for any continuous function
`f : E → ℝ`. -/
theorem measurable_heatFrullaniIntegrand_uncurry {f : E → ℝ} (hf : Continuous f) :
    Measurable fun p : E × ℝ ↦ heatFrullaniIntegrand f p.1 p.2 := by
  have hconv : Measurable fun p : E × ℝ ↦ (TauCeti.heatKernel p.2 ⋆ f) p.1 :=
    (TauCeti.stronglyMeasurable_heatKernel_convolution (E := E) hf).measurable.comp
      (measurable_snd.prodMk measurable_fst)
  exact ((measurable_snd.neg.exp.mul (hf.measurable.comp measurable_fst)).sub hconv).div
    measurable_snd

/-- **Global `L¹(Ioi 0)` integrability and `O((1 + ‖x‖) ^ (-dim E))` bound** for
`u ↦ |heatFrullaniIntegrand φ x u|` on every `φ : 𝓓((⊤ : Opens E), ℝ)` (`dim E ≥ 1`). -/
theorem exists_integral_abs_heatFrullaniIntegrand_le
    (hd : 1 ≤ Module.finrank ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ C > 0, ∀ x : E,
      IntegrableOn (heatFrullaniIntegrand (φ : E → ℝ) x) (Ioi 0) volume ∧
        ∫ u in Ioi (0 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u| ≤
          C * (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨R₀, hKR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 R₀
  have hKR : tsupport (φ : E → ℝ) ⊆ closedBall (0 : E) R :=
    hKR₀.trans (closedBall_subset_closedBall (le_max_right 1 R₀))
  have hzero_out : ∀ y : E, y ∉ closedBall (0 : E) R → φ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hKR hm)
  obtain ⟨M₀, hM₀_raw⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let M_φ : ℝ := max 1 M₀
  have hφ_bd : ∀ y : E, ‖φ y‖ ≤ M_φ := fun y ↦ (hM₀_raw y).trans (le_max_right 1 M₀)
  obtain ⟨M₂, hM₂_raw⟩ := (φ.contDiff.of_le (by simp)).continuous_laplacian
    |>.bounded_above_of_compact_support φ.hasCompactSupport.laplacian
  let M_Δ : ℝ := max 1 M₂
  have hΔ_bd : ∀ y : E, ‖Δ (φ : E → ℝ) y‖ ≤ M_Δ := fun y ↦ (hM₂_raw y).trans (le_max_right 1 M₂)
  have hφ_int : Integrable (φ : E → ℝ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  let L₁ : ℝ := ∫ y : E, ‖φ y‖
  have hL₁_nn : 0 ≤ L₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hγ_pos : 0 < logLaplacianGamma d := logLaplacianGamma_pos d
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left 1 R₀)
  have hMφ_pos : 0 < M_φ := lt_of_lt_of_le one_pos (le_max_left 1 M₀)
  have hMΔ_pos : 0 < M_Δ := lt_of_lt_of_le one_pos (le_max_left 1 M₂)
  let I_rpow : ℝ := ∫ u in Ioi (1 : ℝ), u ^ (-(d : ℝ) / 2 - 1)
  have hI_rpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(d : ℝ) / 2 - 1)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hI_rpow_nn : 0 ≤ I_rpow :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 1 < u) ↦
      Real.rpow_nonneg (zero_lt_one.trans hu).le _
  let C_near : ℝ := (M_φ + M_Δ + M_φ + (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * I_rpow) * (R + 3) ^ d
  let C_far : ℝ := logLaplacianGamma d * (R + 1) ^ d * L₁ + 1
  let C : ℝ := max C_near C_far
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C_far]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  have hmeas_x : AEStronglyMeasurable (heatFrullaniIntegrand (φ : E → ℝ) x)
      (volume.restrict (Ioi 0)) :=
    ((measurable_heatFrullaniIntegrand_uncurry φ.continuous).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have h1x_pos : 0 < 1 + ‖x‖ := by positivity
  by_cases hx : ‖x‖ ≤ R + 2
  · -- Near region `‖x‖ ≤ R + 2`: Duhamel on `(0, 1]` + heat decay on `(1, ∞)`.
    have hsm_bd : ∀ u ∈ Ioc (0 : ℝ) 1, |heatFrullaniIntegrand (φ : E → ℝ) x u| ≤ M_φ + M_Δ :=
      fun u hu ↦ by
        have hduhamel := TauCeti.heatKernel_convolution_sub_eq_integral
          (φ.contDiff.of_le (by simp)) φ.hasCompactSupport hu.1 x
        have hconv_le : |∫ s in (0 : ℝ)..u, (TauCeti.heatKernel s ⋆ Δ (φ : E → ℝ)) x| ≤
            M_Δ * u := by
          rw [intervalIntegral.integral_of_le hu.1.le]
          have hc : ContinuousOn (fun s : ℝ ↦ (TauCeti.heatKernel s ⋆ Δ (φ : E → ℝ)) x)
              (Ioc 0 u) := fun s hs ↦
            (TauCeti.hasDerivAt_heatKernel_convolution hs.1 (.of_forall hΔ_bd) x)
              |>.continuousAt.continuousWithinAt
          have hint_s : IntegrableOn (fun s : ℝ ↦ (TauCeti.heatKernel s ⋆ Δ (φ : E → ℝ)) x)
              (Ioc 0 u) volume :=
            (integrableOn_const (C := M_Δ) measure_Ioc_lt_top.ne).mono'
              (hc.aestronglyMeasurable measurableSet_Ioc)
              (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦
                TauCeti.norm_heatKernel_convolution_le hs.1 (.of_forall hΔ_bd) x)
          calc |∫ s in Ioc (0 : ℝ) u, (TauCeti.heatKernel s ⋆ Δ (φ : E → ℝ)) x|
              ≤ ∫ s in Ioc (0 : ℝ) u, |(TauCeti.heatKernel s ⋆ Δ (φ : E → ℝ)) x| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ in Ioc (0 : ℝ) u, M_Δ :=
                setIntegral_mono_on hint_s.abs (integrableOn_const measure_Ioc_lt_top.ne)
                  measurableSet_Ioc fun s hs ↦ by
                    simpa [Real.norm_eq_abs] using
                      TauCeti.norm_heatKernel_convolution_le hs.1 (.of_forall hΔ_bd) x
            _ = M_Δ * u := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]; simp [Measure.real,
                  ENNReal.toReal_ofReal hu.1.le]
        have h1m : |Real.exp (-u) - 1| ≤ u := by
          have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
          have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
          rw [abs_of_nonpos (by linarith)]; linarith
        have hnum : |Real.exp (-u) * φ x - (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x| ≤
            (M_φ + M_Δ) * u := by
          have hrew : Real.exp (-u) * φ x - (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x =
              (Real.exp (-u) - 1) * φ x - ((TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x - φ x) := by ring
          rw [hrew, hduhamel]
          calc |(Real.exp (-u) - 1) * φ x - ∫ s in (0 : ℝ)..u,
                  (TauCeti.heatKernel s ⋆ Δ (φ : E → ℝ)) x|
              ≤ |(Real.exp (-u) - 1) * φ x| +
                  |∫ s in (0 : ℝ)..u, (TauCeti.heatKernel s ⋆ Δ (φ : E → ℝ)) x| := abs_sub _ _
            _ ≤ (u * M_φ) + M_Δ * u := by
                rw [abs_mul]
                exact add_le_add (mul_le_mul h1m (by simpa [Real.norm_eq_abs] using hφ_bd x)
                  (abs_nonneg _) hu.1.le) hconv_le
            _ = (M_φ + M_Δ) * u := by ring
        dsimp only [heatFrullaniIntegrand]
        rw [abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
        exact hnum
    have hlg_bd : ∀ u > (1 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u| ≤
        M_φ * Real.exp (-u) +
          (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * u ^ (-(d : ℝ) / 2 - 1) := fun u hu ↦ by
      have hu_pos : 0 < u := zero_lt_one.trans hu
      have hK_conv : |(TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x| ≤
          (4 * Real.pi * u) ^ (-(d : ℝ) / 2) * L₁ := by
        rw [convolution_lsmul_swap]
        have hi_y : Integrable (fun y : E ↦ TauCeti.heatKernel u (x - y) • φ y) volume := by
          refine (hφ_int.norm.const_mul ((4 * Real.pi * u) ^ (-(d : ℝ) / 2))).mono'
            (((TauCeti.contDiff_heatKernel u (k := 0)).continuous.comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
              hφ_int.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hu_pos _).le]
          exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hu_pos _) (norm_nonneg _)
        calc |∫ y : E, TauCeti.heatKernel u (x - y) • φ y|
            ≤ ∫ y : E, |TauCeti.heatKernel u (x - y) • φ y| := abs_integral_le_integral_abs
          _ ≤ ∫ y : E, (4 * Real.pi * u) ^ (-(d : ℝ) / 2) * ‖φ y‖ :=
              integral_mono hi_y.abs (hφ_int.norm.const_mul _) fun y ↦ by
                rw [smul_eq_mul, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hu_pos _),
                  Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hu_pos _) (abs_nonneg _)
          _ = (4 * Real.pi * u) ^ (-(d : ℝ) / 2) * L₁ := integral_const_mul _ _
      dsimp only [heatFrullaniIntegrand]
      rw [abs_div, abs_of_pos hu_pos]
      have h1 : |Real.exp (-u) * φ x| / u ≤ M_φ * Real.exp (-u) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (-u))]
        exact (div_le_self (by positivity) hu.le).trans
          (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hφ_bd x)
            (Real.exp_pos _).le)
      have h2 : |(TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x| / u ≤
          (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * u ^ (-(d : ℝ) / 2 - 1) := by
        calc |(TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x| / u
            ≤ ((4 * Real.pi * u) ^ (-(d : ℝ) / 2) * L₁) / u :=
              div_le_div_of_nonneg_right hK_conv hu_pos.le
          _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * (u ^ (-(d : ℝ) / 2) * u ^ (-(1 : ℝ))) := by
              rw [show (4 * Real.pi * u : ℝ) = (4 * Real.pi) * u by ring,
                Real.mul_rpow (by positivity) hu_pos.le, Real.rpow_neg_one]; ring
          _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * u ^ (-(d : ℝ) / 2 - 1) := by
              rw [← Real.rpow_add hu_pos]; ring_nf
      calc |Real.exp (-u) * φ x - (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x| / u
          ≤ (|Real.exp (-u) * φ x| + |(TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x|) / u :=
            div_le_div_of_nonneg_right (abs_sub _ _) hu_pos.le
        _ = |Real.exp (-u) * φ x| / u + |(TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x| / u :=
            add_div _ _ _
        _ ≤ _ := add_le_add h1 h2
    have hin : IntegrableOn (heatFrullaniIntegrand (φ : E → ℝ) x) (Ioc 0 1) volume :=
      (integrableOn_const (C := M_φ + M_Δ) measure_Ioc_lt_top.ne).mono'
        (hmeas_x.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact hsm_bd u hu)
    have hdom_out : IntegrableOn (fun u : ℝ ↦ M_φ * Real.exp (-u) +
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * u ^ (-(d : ℝ) / 2 - 1)) (Ioi 1) volume :=
      ((integrableOn_exp_neg_Ioi 1).const_mul M_φ).add (hI_rpow_int.const_mul _)
    have hout : IntegrableOn (heatFrullaniIntegrand (φ : E → ℝ) x) (Ioi 1) volume :=
      hdom_out.mono' (hmeas_x.mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_mem measurableSet_Ioi |>.mono fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact hlg_bd u hu)
    have htot : IntegrableOn (heatFrullaniIntegrand (φ : E → ℝ) x) (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hin.union hout
    refine ⟨htot, ?_⟩
    have hb_in : ∫ u in Ioc (0 : ℝ) 1, |heatFrullaniIntegrand (φ : E → ℝ) x u| ≤ M_φ + M_Δ := by
      calc ∫ u in Ioc (0 : ℝ) 1, |heatFrullaniIntegrand (φ : E → ℝ) x u|
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (M_φ + M_Δ) :=
            setIntegral_mono_on hin.abs (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc hsm_bd
        _ = M_φ + M_Δ := by simp [Measure.real]
    have hb_out : ∫ u in Ioi (1 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u| ≤
        M_φ + (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * I_rpow := by
      calc ∫ u in Ioi (1 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u|
          ≤ ∫ u in Ioi (1 : ℝ), (M_φ * Real.exp (-u) +
              (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * u ^ (-(d : ℝ) / 2 - 1)) :=
            setIntegral_mono_on hout.abs hdom_out measurableSet_Ioi hlg_bd
        _ = M_φ * Real.exp (-1) + (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * I_rpow := by
            rw [integral_add ((integrableOn_exp_neg_Ioi 1).const_mul _) (hI_rpow_int.const_mul _),
              integral_const_mul, integral_exp_neg_Ioi 1, integral_const_mul]
        _ ≤ M_φ * 1 + (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * I_rpow := by
            gcongr; exact Real.exp_le_one_iff.mpr (by norm_num)
        _ = M_φ + (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * I_rpow := by ring
    have hpow_lb : ((R + 3) ^ d)⁻¹ ≤ (1 + ‖x‖) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg h1x_pos.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos h1x_pos d) (pow_le_pow_left₀ h1x_pos.le (by linarith) d)
    have hsum_le : ∫ u in Ioi (0 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u| ≤
        M_φ + M_Δ + M_φ + (4 * Real.pi) ^ (-(d : ℝ) / 2) * L₁ * I_rpow := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union
          (Set.disjoint_left.mpr fun u (hu1 : u ∈ Ioc 0 1) hu2 ↦ (mem_Ioi.mp hu2).not_ge hu1.2)
          measurableSet_Ioi hin.abs hout.abs]
      linarith
    calc ∫ u in Ioi (0 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u|
        ≤ C_near * ((R + 3) ^ d)⁻¹ := by
          have hne : (R + 3) ^ d ≠ 0 := (pow_pos (by positivity) d).ne'
          refine hsum_le.trans_eq ?_; dsimp [C_near]; field_simp [hne]
      _ ≤ C_near * (1 + ‖x‖) ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_lb (by dsimp [C_near]; positivity)
      _ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1x_pos.le _)
  · -- Far region `‖x‖ > R + 2`: `φ x = 0` and Schwinger (`β = 0`) integrates `K_u(x - y) / u`.
    push Not at hx
    have hφx0 : φ x = 0 := hzero_out x (by simp [mem_closedBall]; linarith)
    let μ_u : Measure ℝ := volume.restrict (Ioi 0)
    let Q : ℝ × E → ℝ := fun q ↦ (TauCeti.heatKernel q.1 (x - q.2) * q.1 ^ ((0 : ℝ) - 1)) * ‖φ q.2‖
    have hQ_meas : AEStronglyMeasurable Q (μ_u.prod volume) := by
      have hk : Measurable fun q : ℝ × E ↦
          TauCeti.heatKernel q.1 (x - q.2) * q.1 ^ ((0 : ℝ) - 1) := by
        simp only [TauCeti.heatKernel_apply]
        exact (((measurable_const.mul measurable_fst).pow_const _).mul
          ((((continuous_const.sub continuous_snd).norm.pow 2).measurable.neg.div
            (measurable_const.mul measurable_fst)).exp)).mul (measurable_fst.pow_const _)
      exact (hk.mul (φ.continuous.norm.measurable.comp measurable_snd)).aestronglyMeasurable
    have hy_slice : ∀ y : E, Integrable (fun u : ℝ ↦ Q (u, y)) μ_u ∧
        ∫ u, ‖Q (u, y)‖ ∂μ_u ≤
          logLaplacianGamma d * (R + 1) ^ d * (1 + ‖x‖) ^ (-(d : ℝ)) * ‖φ y‖ := fun y ↦ by
      by_cases hyR : y ∈ closedBall (0 : E) R
      · have hy_le : ‖y‖ ≤ R := by simpa [mem_closedBall] using hyR
        have hxy_lb : (1 + ‖x‖) / (R + 1) ≤ ‖x - y‖ := by
          have htri := norm_le_norm_add_norm_sub' x y
          rw [div_le_iff₀ (by dsimp [R]; positivity)]
          have hR1 : 1 ≤ R := le_max_left 1 R₀
          nlinarith
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (div_pos h1x_pos (by dsimp [R]; positivity))
          hxy_lb
        have hsch := integral_heatKernel_mul_rpow_Ioi (E := E) (β := 0) (by positivity)
          (norm_pos_iff.mp hxy_pos)
        refine ⟨hsch.1.mul_const ‖φ y‖, ?_⟩
        have heq_n : EqOn (fun u : ℝ ↦ ‖Q (u, y)‖) (fun u ↦ Q (u, y)) (Ioi 0) :=
          fun u (hu : 0 < u) ↦ Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (TauCeti.heatKernel_pos hu _).le (Real.rpow_nonneg hu.le _))
            (norm_nonneg _))
        have hpow_le : ‖x - y‖ ^ (-(d : ℝ)) ≤ (R + 1) ^ d * (1 + ‖x‖) ^ (-(d : ℝ)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos
            (div_pos h1x_pos (by dsimp [R]; positivity)) hxy_lb
            (neg_nonpos.mpr (Nat.cast_nonneg d))
          rw [Real.div_rpow h1x_pos.le (by dsimp [R]; positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by dsimp [R]; positivity), neg_neg, Real.rpow_natCast, mul_comm] at h1
          exact h1
        rw [setIntegral_congr_fun measurableSet_Ioi heq_n]
        dsimp only [Q]
        rw [integral_mul_const, hsch.2, sub_zero,
          mul_zero, Real.rpow_zero, mul_one, zero_sub, ← logLaplacianGamma_eq_Gamma_div hd]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpow_le (logLaplacianGamma_pos d).le).trans_eq (by ring))
          (norm_nonneg _)
      · have h0 : φ y = 0 := hzero_out y hyR
        exact ⟨by simp [Q, h0], by simp [Q, h0]⟩
    have hQ_int : Integrable Q (μ_u.prod volume) := by
      rw [integrable_prod_iff' hQ_meas]
      refine ⟨.of_forall fun y ↦ (hy_slice y).1, ?_⟩
      refine (hφ_int.norm.const_mul
        (logLaplacianGamma d * (R + 1) ^ d * (1 + ‖x‖) ^ (-(d : ℝ)))).mono'
        hQ_meas.prod_swap.norm.integral_prod_right' (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hy_slice y).2
    have hpt_u : ∀ u > (0 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u| ≤ ∫ y : E, Q (u, y) :=
      fun u hu ↦ by
        dsimp only [heatFrullaniIntegrand]
        rw [hφx0, mul_zero, zero_sub, abs_div, abs_neg, abs_of_pos hu, convolution_lsmul_swap,
          div_eq_mul_inv, show u⁻¹ = u ^ ((0 : ℝ) - 1) by rw [zero_sub, Real.rpow_neg_one]]
        have hi_y : Integrable (fun y : E ↦ TauCeti.heatKernel u (x - y) • φ y) volume := by
          refine (hφ_int.norm.const_mul ((4 * Real.pi * u) ^ (-(d : ℝ) / 2))).mono'
            (((TauCeti.contDiff_heatKernel u (k := 0)).continuous.comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
              hφ_int.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hu _).le]
          exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hu _) (norm_nonneg _)
        calc |∫ y : E, TauCeti.heatKernel u (x - y) • φ y| * u ^ ((0 : ℝ) - 1)
            ≤ (∫ y : E, |TauCeti.heatKernel u (x - y) • φ y|) * u ^ ((0 : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (Real.rpow_nonneg hu.le _)
          _ = ∫ y : E, Q (u, y) := by
              rw [← integral_mul_const]
              exact integral_congr_ae (.of_forall fun y ↦ by
                dsimp only [Q, smul_eq_mul]
                rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hu _), ← Real.norm_eq_abs]; ring)
    have hu_dom : IntegrableOn (fun u : ℝ ↦ ∫ y : E, Q (u, y)) (Ioi 0) volume :=
      hQ_int.integral_prod_left
    have htot : IntegrableOn (heatFrullaniIntegrand (φ : E → ℝ) x) (Ioi 0) volume :=
      hu_dom.mono' hmeas_x (ae_restrict_mem measurableSet_Ioi |>.mono fun u hu ↦ by
        rw [Real.norm_eq_abs]; exact hpt_u u hu)
    refine ⟨htot, ?_⟩
    have hQ_nonneg : ∀ u y, 0 < u → 0 ≤ Q (u, y) := fun u y hu ↦
      mul_nonneg (mul_nonneg (TauCeti.heatKernel_pos hu _).le (Real.rpow_nonneg hu.le _))
        (norm_nonneg _)
    calc ∫ u in Ioi (0 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u|
        ≤ ∫ u, (∫ y : E, Q (u, y)) ∂μ_u :=
          setIntegral_mono_on htot.abs hu_dom measurableSet_Ioi hpt_u
      _ = ∫ y : E, ∫ u, Q (u, y) ∂μ_u := integral_integral_swap hQ_int
      _ ≤ ∫ y : E, logLaplacianGamma d * (R + 1) ^ d * (1 + ‖x‖) ^ (-(d : ℝ)) * ‖φ y‖ := by
          refine integral_mono hQ_int.integral_prod_right (hφ_int.norm.const_mul _) fun y ↦ ?_
          have heq_n : EqOn (fun u : ℝ ↦ Q (u, y)) (fun u ↦ ‖Q (u, y)‖) (Ioi 0) :=
            fun u hu ↦ (Real.norm_of_nonneg (hQ_nonneg u y hu)).symm
          exact (setIntegral_congr_fun measurableSet_Ioi heq_n).trans_le (hy_slice y).2
      _ = (logLaplacianGamma d * (R + 1) ^ d * L₁) * (1 + ‖x‖) ^ (-(d : ℝ)) := by
          rw [integral_const_mul]; dsimp [L₁]; ring
      _ ≤ C_far * (1 + ‖x‖) ^ (-(d : ℝ)) := by
          dsimp [C_far]; nlinarith [Real.rpow_nonneg h1x_pos.le (-(d : ℝ))]
      _ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1x_pos.le _)

/-- Zero-order Heat–Frullani spectral shift identity:
`∫_{u > 0} (exp (-u) - ∫_{z ∈ closedBall 0 1} K_u(z) dz) / u du = logLaplacianRho (dim E)`
(`dim E ≥ 1`). -/
private lemma integral_heatKernel_closedBall_frullani
    (hd : 1 ≤ Module.finrank ℝ E) :
    IntegrableOn
      (fun u : ℝ ↦ (Real.exp (-u) - ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z) / u)
      (Ioi 0) volume ∧
    ∫ u in Ioi (0 : ℝ),
        (Real.exp (-u) - ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z) / u =
      logLaplacianRho (Module.finrank ℝ E) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hgam_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hball_u : ∀ u > (0 : ℝ),
      ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z =
        (Real.Gamma ((d : ℝ) / 2))⁻¹ *
          ∫ w in Ioi (0 : ℝ), (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) *
            (Iic ((4 * u)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) w := fun u hu ↦ by
    have hcb : volume.restrict (closedBall (0 : E) 1) = volume.restrict (ball (0 : E) 1) := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← ball_union_sphere,
        inter_union_distrib_left]
      exact le_antisymm ((measure_union_le _ _).trans (by
        rw [measure_mono_null inter_subset_right
          (Measure.addHaar_sphere_of_ne_zero volume (0 : E) one_ne_zero), add_zero]))
        (measure_mono subset_union_left)
    have hsph_val : (volume : Measure E).toSphere.real univ =
        2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
      rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ,
        ENNReal.toReal_ofReal (by positivity)]
    have hrad : ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z =
        (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
          ∫ r in Ioo (0 : ℝ) 1,
            r ^ (d - 1) * ((4 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * u))) := by
      rw [hcb, TauCeti.setIntegral_ball_zero_eq_integral_Ioo
        (TauCeti.integrable_heatKernel hu).integrableOn]
      have hin : EqOn
          (fun r : ℝ ↦ r ^ (d - 1) • ∫ θ : sphere (0 : E) 1,
            TauCeti.heatKernel u (r • (θ : E)) ∂(volume : Measure E).toSphere)
          (fun r : ℝ ↦ (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
            (r ^ (d - 1) * ((4 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * u)))))
          (Ioo 0 1) := fun r hr ↦ by
        have hconst : ∀ θ : sphere (0 : E) 1, TauCeti.heatKernel u (r • (θ : E)) =
            (4 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * u)) := fun θ ↦ by
          rw [TauCeti.heatKernel_apply, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg hr.1.le]
        simp_rw [hconst, integral_const, smul_eq_mul, hsph_val]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hin, integral_const_mul]
    let g : ℝ → ℝ := fun r ↦ r ^ 2 / (4 * u)
    have hg_img : g '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) ((4 * u)⁻¹) := by
      ext w; simp only [mem_image, mem_Ioo, g]
      refine ⟨fun ⟨r, hr, hrw⟩ ↦ ?_, fun hw ↦ ?_⟩
      · have hr_pos : 0 < r := hr.1
        refine ⟨hrw ▸ by positivity, hrw ▸ ?_⟩
        rw [div_lt_iff₀ (by positivity), inv_mul_cancel₀ (by positivity)]
        exact pow_lt_one₀ hr.1.le hr.2 two_ne_zero
      · have hw_pos : 0 < w := hw.1
        have h4uw_lt : 4 * u * w < 1 := by
          have := mul_lt_mul_of_pos_left hw.2 (by positivity : 0 < 4 * u)
          rwa [mul_inv_cancel₀ (by positivity)] at this
        refine ⟨Real.sqrt (4 * u * w), ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩, ?_⟩
        · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) h4uw_lt
        · rw [Real.sq_sqrt (by positivity)]; field_simp [hu.ne']
    have hg_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt g (r / (2 * u)) (Ioo 0 1) r :=
      fun r _ ↦ (((hasDerivAt_pow 2 r).div_const (4 * u)).congr_deriv (by ring)).hasDerivWithinAt
    have hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ _ hle ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1.le hle 2) (by positivity)
    have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hg_deriv
      hg_mono (fun w : ℝ ↦ w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w))
    rw [hg_img, ← integral_Ioc_eq_integral_Ioo,
      show Ioc (0 : ℝ) ((4 * u)⁻¹) = Ioi 0 ∩ Iic ((4 * u)⁻¹) from rfl,
      ← setIntegral_indicator measurableSet_Iic] at hcov
    have hpull : EqOn
        (fun r : ℝ ↦ (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
          (r ^ (d - 1) * ((4 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * u)))))
        (fun r : ℝ ↦ (Real.Gamma ((d : ℝ) / 2))⁻¹ *
          ((r / (2 * u)) • ((g r) ^ ((d : ℝ) / 2 - 1) * Real.exp (-(g r))))) (Ioo 0 1) :=
      fun r hr ↦ by
        dsimp only [g, smul_eq_mul]
        have hr_pow : (r ^ 2 / (4 * u)) ^ ((d : ℝ) / 2 - 1) =
            r ^ (d - 2 : ℝ) * ((4 * u) ^ (-(d : ℝ) / 2) * (4 * u)) := by
          rw [Real.div_rpow (sq_nonneg r) (by positivity), ← Real.rpow_natCast r 2,
            ← Real.rpow_mul hr.1.le,
            show (2 : ℕ) * ((d : ℝ) / 2 - 1) = (d : ℝ) - 2 by push_cast; ring,
            div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ 4 * u),
            show -((d : ℝ) / 2 - 1) = -(d : ℝ) / 2 + 1 by ring,
            Real.rpow_add (by positivity), Real.rpow_one]
        have hr_d1 : r * r ^ ((d : ℝ) - 2) = r ^ (d - 1) := by
          rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one]
          conv_lhs => rw [show r * r ^ ((d : ℝ) - 2) = r ^ (1 : ℝ) * r ^ ((d : ℝ) - 2) by
            rw [Real.rpow_one]]
          rw [← Real.rpow_add hr.1]; congr 1; ring
        have hpi_u : (4 * Real.pi * u) ^ (-(d : ℝ) / 2) =
            Real.pi ^ (-(d : ℝ) / 2) * (4 * u) ^ (-(d : ℝ) / 2) := by
          rw [show 4 * Real.pi * u = Real.pi * (4 * u) by ring,
            Real.mul_rpow Real.pi_pos.le (by positivity)]
        have hpi_mul : Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add Real.pi_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
            Real.rpow_zero]
        rw [hr_pow, hpi_u, show -r ^ 2 / (4 * u) = -(r ^ 2 / (4 * u)) by ring]
        calc (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
                (r ^ (d - 1) * ((Real.pi ^ (-(d : ℝ) / 2) * (4 * u) ^ (-(d : ℝ) / 2)) *
                  Real.exp (-(r ^ 2 / (4 * u)))))
            = (Real.Gamma ((d : ℝ) / 2))⁻¹ *
                (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2)) *
                (2 * r ^ (d - 1) * (4 * u) ^ (-(d : ℝ) / 2) *
                  Real.exp (-(r ^ 2 / (4 * u)))) := by ring
          _ = (Real.Gamma ((d : ℝ) / 2))⁻¹ * ((r / (2 * u)) *
                (r ^ ((d : ℝ) - 2) * ((4 * u) ^ (-(d : ℝ) / 2) * (4 * u)) *
                  Real.exp (-(r ^ 2 / (4 * u))))) := by
              rw [hpi_mul, mul_one, ← hr_d1]; field_simp [hu.ne']; ring
    rw [hrad, ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hpull,
      integral_const_mul, ← hcov]
    refine congrArg ((Real.Gamma ((d : ℝ) / 2))⁻¹ * ·)
      (setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_)
    by_cases h : w ≤ (4 * u)⁻¹
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  -- Step 2: Apply Fubini to `H(u, w) = w ^ (d / 2 - 1) * exp (-w) * expStepFrullani ((4 * w)⁻¹) u`.
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let H : ℝ × ℝ → ℝ := fun p ↦
    p.2 ^ ((d : ℝ) / 2 - 1) * Real.exp (-p.2) * expStepFrullani ((4 * p.2)⁻¹) p.1
  have hH_meas : AEStronglyMeasurable H (μ₀.prod μ₀) := by
    have hstep : Measurable fun p : ℝ × ℝ ↦ expStepFrullani ((4 * p.2)⁻¹) p.1 := by
      have hind : Measurable fun p : ℝ × ℝ ↦
          (Iic ((4 * p.2)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) p.1 := by
        have heq : (fun p : ℝ × ℝ ↦ (Iic ((4 * p.2)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) p.1) =
            {p : ℝ × ℝ | p.1 ≤ (4 * p.2)⁻¹}.indicator fun _ ↦ (1 : ℝ) := by
          ext p
          by_cases h : p.1 ≤ (4 * p.2)⁻¹
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        rw [heq]
        exact measurable_const.indicator
          (measurableSet_le measurable_fst ((measurable_const.mul measurable_snd).inv))
      exact (measurable_fst.neg.exp.sub hind).div measurable_fst
    exact (((measurable_snd.pow_const _).mul measurable_snd.neg.exp).mul hstep).aestronglyMeasurable
  have hw_log_int : IntegrableOn
      (fun w : ℝ ↦ w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))) (Ioi 0) volume := by
    have hin : IntegrableOn
        (fun w : ℝ ↦ w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))) (Ioc 0 1) volume := by
      have hrp : IntegrableOn (fun w : ℝ ↦ (4 / (d : ℝ)) * w ^ ((d : ℝ) / 4 - 1))
          (Ioc 0 1) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith)).const_mul _
      refine hrp.mono' (((measurable_id.pow_const _).mul
          (Real.measurable_log.mul measurable_id.neg.exp)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have hw_pos : 0 < w := hw.1
      have hlog_le : |Real.log w| ≤ (4 / (d : ℝ)) * w ^ (-(d : ℝ) / 4) := by
        have hd0 : (0 : ℝ) < d := by linarith
        have hln : Real.log w ≤ 0 := Real.log_nonpos hw_pos.le hw.2
        have hrp_pos : 0 < w ^ (-(d : ℝ) / 4) := Real.rpow_pos_of_pos hw_pos _
        have h1 := Real.add_one_le_exp (Real.log (w ^ (-(d : ℝ) / 4)))
        rw [Real.exp_log hrp_pos, Real.log_rpow hw_pos] at h1
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : (d : ℝ) / 4 * (-Real.log w) ≤ w ^ (-(d : ℝ) / 4))
          (by positivity : 0 ≤ 4 / (d : ℝ))
        rw [abs_of_nonpos hln]
        rwa [show 4 / (d : ℝ) * ((d : ℝ) / 4 * -Real.log w) = -Real.log w by
          field_simp [hd0.ne']] at hmul
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw_pos _),
        abs_of_pos (Real.exp_pos _)]
      calc w ^ ((d : ℝ) / 2 - 1) * (|Real.log w| * Real.exp (-w))
          ≤ w ^ ((d : ℝ) / 2 - 1) * (|Real.log w| * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by linarith [hw_pos])) (abs_nonneg _)) (by positivity)
        _ ≤ w ^ ((d : ℝ) / 2 - 1) * ((4 / (d : ℝ)) * w ^ (-(d : ℝ) / 4)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (4 / (d : ℝ)) * (w ^ ((d : ℝ) / 2 - 1) * w ^ (-(d : ℝ) / 4)) := by ring
        _ = (4 / (d : ℝ)) * w ^ ((d : ℝ) / 4 - 1) := by
            rw [← Real.rpow_add hw_pos]; congr 2; ring
    have hout : IntegrableOn
        (fun w : ℝ ↦ w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))) (Ioi 1) volume := by
      have hgam : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) * w ^ (((d : ℝ) / 2 + 1) - 1))
          (Ioi 1) volume :=
        (Real.GammaIntegral_convergent (by linarith)).mono_set (Ioi_subset_Ioi zero_le_one)
      refine hgam.mono' (((measurable_id.pow_const _).mul
          (Real.measurable_log.mul measurable_id.neg.exp)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
      have hw_pos : 0 < w := zero_lt_one.trans hw
      have hlw : 0 ≤ Real.log w := Real.log_nonneg hw.le
      have hlt : Real.log w ≤ w := by
        linarith [Real.add_one_le_exp (Real.log w), Real.exp_log hw_pos]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hlw (by positivity)))]
      calc w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))
          ≤ w ^ ((d : ℝ) / 2 - 1) * (w ^ (1 : ℝ) * Real.exp (-w)) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlt (by positivity)) (by positivity)
        _ = Real.exp (-w) * (w ^ ((d : ℝ) / 2 - 1) * w ^ (1 : ℝ)) := by ring
        _ = Real.exp (-w) * w ^ (((d : ℝ) / 2 + 1) - 1) := by
            rw [← Real.rpow_add hw_pos]; congr 2; ring
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hin.union hout
  have hH_int : Integrable H (μ₀.prod μ₀) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      exact (integrableOn_expStepFrullani (inv_pos.mpr (by positivity : 0 < 4 * w))).1.const_mul
        (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w))
    · have hdom : IntegrableOn
          (fun w : ℝ ↦ (2 + Real.log 4) * (Real.exp (-w) * w ^ ((d : ℝ) / 2 - 1)) +
            ‖w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))‖) (Ioi 0) volume :=
        ((Real.GammaIntegral_convergent hd_pos).const_mul _).add hw_log_int.norm
      refine hdom.mono' hH_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hbd := (integrableOn_expStepFrullani (inv_pos.mpr (by positivity : 0 < 4 * w))).2
      have hlog4 : |Real.log ((4 * w)⁻¹)| ≤ Real.log 4 + |Real.log w| := by
        rw [Real.log_inv, abs_neg, Real.log_mul (by norm_num) hw.ne']
        exact (abs_add_le _ _).trans (by rw [abs_of_pos (Real.log_pos (by norm_num))])
      have heq_n : EqOn (fun u : ℝ ↦ ‖H (u, w)‖)
          (fun u ↦ (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) * |expStepFrullani ((4 * w)⁻¹) u|)
          (Ioi 0) := fun u _ ↦ by
        dsimp only [H]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc ∫ u, ‖H (u, w)‖ ∂μ₀
          = (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) *
              ∫ u in Ioi (0 : ℝ), |expStepFrullani ((4 * w)⁻¹) u| := by
            rw [setIntegral_congr_fun measurableSet_Ioi heq_n, integral_const_mul]
        _ ≤ (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) * (2 + Real.log 4 + |Real.log w|) :=
            mul_le_mul_of_nonneg_left (hbd.trans (by linarith)) (by positivity)
        _ = (2 + Real.log 4) * (Real.exp (-w) * w ^ ((d : ℝ) / 2 - 1)) +
              ‖w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw _),
              abs_of_pos (Real.exp_pos _)]; ring
  have hu_eq : EqOn
      (fun u : ℝ ↦ (Real.exp (-u) - ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z) / u)
      (fun u ↦ (Real.Gamma ((d : ℝ) / 2))⁻¹ * ∫ w, H (u, w) ∂μ₀) (Ioi 0) :=
    fun u (hu : 0 < u) ↦ by
      dsimp only
      have hexp_u : Real.exp (-u) = (Real.Gamma ((d : ℝ) / 2))⁻¹ *
          ∫ w in Ioi (0 : ℝ), (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) * Real.exp (-u) := by
        rw [integral_mul_const, show (fun w : ℝ ↦ w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) =
          fun w ↦ Real.exp (-w) * w ^ ((d : ℝ) / 2 - 1) from funext fun _ ↦ mul_comm _ _,
          ← Real.Gamma_eq_integral hd_pos, inv_mul_cancel_left₀ hgam_ne]
      have hi1 : IntegrableOn
          (fun w : ℝ ↦ (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) * Real.exp (-u)) (Ioi 0) volume := by
        have hg := (Real.GammaIntegral_convergent hd_pos).mul_const (Real.exp (-u))
        exact IntegrableOn.congr_fun hg (fun w _ ↦ by ring) measurableSet_Ioi
      have hi2 : IntegrableOn
          (fun w : ℝ ↦ (w ^ ((d : ℝ) / 2 - 1) * Real.exp (-w)) *
            (Iic ((4 * u)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) w) (Ioi 0) volume := by
        refine (Real.GammaIntegral_convergent hd_pos).mono'
          (((measurable_id.pow_const _).mul measurable_id.neg.exp).mul
            (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
        by_cases h : w ≤ (4 * u)⁻¹
        · rw [Set.indicator_of_mem h, mul_one, Real.norm_of_nonneg (by positivity), mul_comm]
        · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]; positivity
      rw [hball_u u hu]
      conv_lhs => rw [hexp_u]
      rw [← mul_sub, ← integral_sub hi1 hi2, mul_div_assoc, ← integral_div]
      refine congrArg ((Real.Gamma ((d : ℝ) / 2))⁻¹ * ·)
        (setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_)
      have hind_swap : (Iic ((4 * u)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) w =
          (Iic ((4 * w)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) u := by
        have hiff : w ≤ (4 * u)⁻¹ ↔ u ≤ (4 * w)⁻¹ := by
          rw [← one_div, le_div_iff₀ (by positivity), ← one_div, le_div_iff₀ (by positivity)]
          constructor <;> intro h <;> linarith
        by_cases h : w ≤ (4 * u)⁻¹
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
      dsimp only [H, expStepFrullani]
      rw [hind_swap, ← mul_sub, mul_div_assoc]
  have hint_lhs : IntegrableOn
      (fun u : ℝ ↦ (Real.exp (-u) - ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z) / u)
      (Ioi 0) volume :=
    IntegrableOn.congr_fun (hH_int.integral_prod_left.const_mul _) hu_eq.symm measurableSet_Ioi
  refine ⟨hint_lhs, ?_⟩
  have hdigamma_re : (Complex.digamma ((d : ℂ) / 2)).re =
      (∫ w in Ioi (0 : ℝ), w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))) /
        Real.Gamma ((d : ℝ) / 2) := by
    let s : ℝ := (d : ℝ) / 2
    have hs_eq : ((d : ℂ) / 2) = (s : ℂ) := by dsimp [s]; push_cast; ring
    have hpole : ∀ m : ℕ, (s : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re, s] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m, hd_pos]
    have hdC : HasDerivAt (fun x : ℝ ↦ Complex.Gamma (x : ℂ))
        (deriv Complex.Gamma (s : ℂ)) s := by
      simpa using (Complex.differentiableAt_Gamma (s : ℂ) hpole).hasDerivAt.comp_ofReal
    have hdR : HasDerivAt (fun x : ℝ ↦ (Real.Gamma x : ℂ))
        ((∫ w in Ioi (0 : ℝ), w ^ (s - 1) * (Real.log w * Real.exp (-w)) : ℝ) : ℂ) s :=
      (Real.hasDerivAt_Gamma_of_pos hd_pos).ofReal_comp
    have hfun : (fun x : ℝ ↦ Complex.Gamma (x : ℂ)) = fun x : ℝ ↦ (Real.Gamma x : ℂ) :=
      funext Complex.Gamma_ofReal
    rw [hfun] at hdC
    rw [hs_eq, Complex.digamma_def, logDeriv_apply, hdC.unique hdR, Complex.Gamma_ofReal,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hw_slice : EqOn (fun w : ℝ ↦ ∫ u, H (u, w) ∂μ₀)
      (fun w ↦ (2 * Real.log 2 - Real.eulerMascheroniConstant) *
          (Real.exp (-w) * w ^ ((d : ℝ) / 2 - 1)) +
        w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))) (Ioi 0) :=
    fun w (hw : 0 < w) ↦ by
      dsimp only [H]
      rw [integral_const_mul, (integral_frullani_exp_and_step (by positivity : 0 < 4 * w)).2.2,
        Real.log_mul (by norm_num) hw.ne',
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      ring
  calc ∫ u in Ioi (0 : ℝ),
          (Real.exp (-u) - ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z) / u
      = (Real.Gamma ((d : ℝ) / 2))⁻¹ * ∫ u, ∫ w, H (u, w) ∂μ₀ ∂μ₀ := by
        rw [setIntegral_congr_fun measurableSet_Ioi hu_eq, integral_const_mul]
    _ = (Real.Gamma ((d : ℝ) / 2))⁻¹ * ∫ w, ∫ u, H (u, w) ∂μ₀ ∂μ₀ := by
        rw [integral_integral_swap hH_int]
    _ = (Real.Gamma ((d : ℝ) / 2))⁻¹ *
          ((2 * Real.log 2 - Real.eulerMascheroniConstant) * Real.Gamma ((d : ℝ) / 2) +
            ∫ w in Ioi (0 : ℝ), w ^ ((d : ℝ) / 2 - 1) * (Real.log w * Real.exp (-w))) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hw_slice,
          integral_add ((Real.GammaIntegral_convergent hd_pos).const_mul _) hw_log_int,
          integral_const_mul, ← Real.Gamma_eq_integral hd_pos]
    _ = logLaplacianRho d := by
        rw [logLaplacianRho_def, hdigamma_re]
        field_simp [hgam_ne]; ring

/-- **Heat–Frullani representation of the pointwise logarithmic Laplacian** (`dim E ≥ 1`):
for every test function `φ : 𝓓((⊤ : Opens E), ℝ)` and every `x : E`,
`logLaplacianPointwise φ x = ∫ u in Ioi 0, heatFrullaniIntegrand φ x u`. -/
theorem logLaplacianPointwise_eq_heatFrullani_integral
    (hd : 1 ≤ Module.finrank ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    logLaplacianPointwise (φ : E → ℝ) x =
      ∫ u in Ioi (0 : ℝ), heatFrullaniIntegrand (φ : E → ℝ) x u := by
  let d : ℕ := Module.finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨M₁, hM₁_raw⟩ := ((φ.contDiff.continuous_fderiv (by simp)).norm)
    |>.bounded_above_of_compact_support ((φ.hasCompactSupport.fderiv ℝ).norm)
  let L : ℝ := max 0 M₁
  have hL_nn : 0 ≤ L := le_max_left 0 M₁
  have hlip : ∀ z : E, |φ x - φ (x - z)| ≤ L * ‖z‖ := fun z ↦ by
    have hdiff : Differentiable ℝ (φ : E → ℝ) :=
      (φ.contDiff.of_le (by simp)).differentiable one_ne_zero
    have hb : ∀ w : E, ‖fderiv ℝ (φ : E → ℝ) w‖ ≤ L := fun w ↦ by
      have hw : ‖fderiv ℝ (φ : E → ℝ) w‖ ≤ M₁ := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₁_raw w
      exact hw.trans (le_max_right 0 M₁)
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdiff w) (fun w _ ↦ hb w)
        (mem_univ (x - z)) (mem_univ x)
  let μ_u : Measure ℝ := volume.restrict (Ioi 0)
  -- Piece 1: Inner integral over `closedBall (0 : E) 1`.
  let μ_in : Measure E := volume.restrict (closedBall (0 : E) 1)
  let F₁ : ℝ × E → ℝ := fun p ↦
    (TauCeti.heatKernel p.1 p.2 * p.1 ^ ((0 : ℝ) - 1)) * (φ x - φ (x - p.2))
  have hF₁_meas : AEStronglyMeasurable F₁ (μ_u.prod μ_in) := by
    simp only [F₁, TauCeti.heatKernel_apply]
    exact ((((measurable_const.mul measurable_fst).pow_const _).mul
      (((continuous_snd.norm.pow 2).measurable.neg.div
        (measurable_const.mul measurable_fst)).exp)).mul (measurable_fst.pow_const _)).mul
      (measurable_const.sub (φ.continuous.measurable.comp
        (measurable_const.sub measurable_snd))) |>.aestronglyMeasurable
  have hz_ne_ae : ∀ᵐ z ∂μ_in, z ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))
  have hF₁_int : Integrable F₁ (μ_u.prod μ_in) := by
    rw [integrable_prod_iff' hF₁_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hz_ne_ae] with z hz
      exact (integral_heatKernel_mul_rpow_Ioi (E := E) (β := 0) (by positivity) hz).1.mul_const
        (φ x - φ (x - z))
    · have hrpow_cb : IntegrableOn (fun z : E ↦ ‖z‖ ^ (1 - (d : ℝ)))
          (closedBall (0 : E) 1) volume :=
        (TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume)
          (s := 1 - (d : ℝ)) (by linarith) (R := 2)).mono_set
          (closedBall_subset_ball (by norm_num))
      refine (hrpow_cb.const_mul (logLaplacianGamma d * L)).mono'
        hF₁_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [hz_ne_ae] with z hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsch := integral_heatKernel_mul_rpow_Ioi (E := E) (β := 0) (by positivity) hz
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_n : EqOn (fun u : ℝ ↦ ‖F₁ (u, z)‖)
          (fun u ↦ (TauCeti.heatKernel u z * u ^ ((0 : ℝ) - 1)) * |φ x - φ (x - z)|) (Ioi 0) :=
        fun u (hu : 0 < u) ↦ by
          dsimp only [F₁]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
            (mul_nonneg (TauCeti.heatKernel_pos hu z).le (Real.rpow_nonneg hu.le _))]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_n, integral_mul_const, hsch.2,
        sub_zero, mul_zero, Real.rpow_zero, mul_one, zero_sub, ← logLaplacianGamma_eq_Gamma_div hd]
      calc (logLaplacianGamma d * ‖z‖ ^ (-(d : ℝ))) * |φ x - φ (x - z)|
          ≤ (logLaplacianGamma d * ‖z‖ ^ (-(d : ℝ))) * (L * ‖z‖) :=
            mul_le_mul_of_nonneg_left (hlip z)
              (mul_nonneg (logLaplacianGamma_pos d).le (Real.rpow_nonneg hz_pos.le _))
        _ = (logLaplacianGamma d * L) * (‖z‖ ^ (-(d : ℝ)) * ‖z‖ ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (logLaplacianGamma d * L) * ‖z‖ ^ (1 - (d : ℝ)) := by
            rw [← Real.rpow_add hz_pos]; congr 2; ring
  have hF₁_val : ∫ u, ∫ z, F₁ (u, z) ∂μ_in ∂μ_u =
      logLaplacianGamma d * ∫ y in closedBall x 1, (φ x - φ y) / ‖x - y‖ ^ d := by
    rw [integral_integral_swap hF₁_int, logLaplacian_inner_eq_translate, ← integral_const_mul]
    refine integral_congr_ae (hz_ne_ae.mono fun z hz ↦ ?_)
    have hsch := (integral_heatKernel_mul_rpow_Ioi (E := E) (β := 0) (by positivity) hz).2
    dsimp only [F₁]
    rw [integral_mul_const, hsch, sub_zero, mul_zero, Real.rpow_zero, mul_one, zero_sub,
      ← logLaplacianGamma_eq_Gamma_div hd, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
    ring
  -- Piece 2: Outer integral over `(closedBall (0 : E) 1)ᶜ`.
  let μ_out : Measure E := volume.restrict (closedBall (0 : E) 1)ᶜ
  let F₂ : ℝ × E → ℝ := fun p ↦
    (TauCeti.heatKernel p.1 p.2 * p.1 ^ ((0 : ℝ) - 1)) * φ (x - p.2)
  have hF₂_meas : AEStronglyMeasurable F₂ (μ_u.prod μ_out) := by
    simp only [F₂, TauCeti.heatKernel_apply]
    exact ((((measurable_const.mul measurable_fst).pow_const _).mul
      (((continuous_snd.norm.pow 2).measurable.neg.div
        (measurable_const.mul measurable_fst)).exp)).mul (measurable_fst.pow_const _)).mul
      (φ.continuous.measurable.comp (measurable_const.sub measurable_snd)) |>.aestronglyMeasurable
  have hφ_sub_int : Integrable (fun z : E ↦ φ (x - z)) volume := by
    have hφ_int : Integrable (φ : E → ℝ) volume :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    exact (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding |>.mpr hφ_int
  have hF₂_int : Integrable F₂ (μ_u.prod μ_out) := by
    rw [integrable_prod_iff' hF₂_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
      have hz_gt1 : 1 < ‖z‖ := by simpa [mem_closedBall] using hz
      exact (integral_heatKernel_mul_rpow_Ioi (E := E) (β := 0) (by positivity)
        (norm_pos_iff.mp (zero_lt_one.trans hz_gt1))).1.mul_const (φ (x - z))
    · refine (hφ_sub_int.norm.integrableOn.const_mul (logLaplacianGamma d)).mono'
        hF₂_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
      have hz_gt1 : 1 < ‖z‖ := by simpa [mem_closedBall] using hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz_gt1
      have hsch := integral_heatKernel_mul_rpow_Ioi (E := E) (β := 0) (by positivity)
        (norm_pos_iff.mp hz_pos)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_n : EqOn (fun u : ℝ ↦ ‖F₂ (u, z)‖)
          (fun u ↦ (TauCeti.heatKernel u z * u ^ ((0 : ℝ) - 1)) * ‖φ (x - z)‖) (Ioi 0) :=
        fun u (hu : 0 < u) ↦ by
          dsimp only [F₂]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
            (mul_nonneg (TauCeti.heatKernel_pos hu z).le (Real.rpow_nonneg hu.le _)),
            Real.norm_eq_abs]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_n, integral_mul_const, hsch.2,
        sub_zero, mul_zero, Real.rpow_zero, mul_one, zero_sub, ← logLaplacianGamma_eq_Gamma_div hd]
      have hrp_le1 : ‖z‖ ^ (-(d : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hz_gt1.le
          (neg_nonpos.mpr (Nat.cast_nonneg d))
      calc (logLaplacianGamma d * ‖z‖ ^ (-(d : ℝ))) * ‖φ (x - z)‖
          ≤ (logLaplacianGamma d * 1) * ‖φ (x - z)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrp_le1 (logLaplacianGamma_pos d).le) (norm_nonneg _)
        _ = logLaplacianGamma d * ‖φ (x - z)‖ := by ring
  have hF₂_val : ∫ u, ∫ z, F₂ (u, z) ∂μ_out ∂μ_u =
      logLaplacianGamma d * ∫ y in (closedBall x 1)ᶜ, φ y / ‖x - y‖ ^ d := by
    rw [integral_integral_swap hF₂_int, logLaplacian_outer_eq_translate, ← integral_const_mul]
    refine setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun z hz ↦ ?_
    have hz_gt1 : 1 < ‖z‖ := by simpa [mem_closedBall] using hz
    have hsch := (integral_heatKernel_mul_rpow_Ioi (E := E) (β := 0) (by positivity)
      (norm_pos_iff.mp (zero_lt_one.trans hz_gt1))).2
    dsimp only [F₂]
    rw [integral_mul_const, hsch, sub_zero, mul_zero, Real.rpow_zero, mul_one, zero_sub,
      ← logLaplacianGamma_eq_Gamma_div hd, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
    ring
  -- Piece 3: Combine with `integral_heatKernel_closedBall_frullani`.
  have hF₃ := integral_heatKernel_closedBall_frullani (E := E) hd
  have hsplit_u : EqOn (heatFrullaniIntegrand (φ : E → ℝ) x)
      (fun u : ℝ ↦ (∫ z, F₁ (u, z) ∂μ_in) - (∫ z, F₂ (u, z) ∂μ_out) +
        ((Real.exp (-u) - ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z) / u) * φ x)
      (Ioi 0) := fun u (hu : 0 < u) ↦ by
    have hK_int := TauCeti.integrable_heatKernel (E := E) hu
    obtain ⟨M₀, hM₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hKφ_int : Integrable (fun z : E ↦ TauCeti.heatKernel u z * φ (x - z)) volume := by
      refine (hK_int.norm.const_mul (max 0 M₀)).mono'
        (hK_int.aestronglyMeasurable.mul
          (φ.continuous.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [norm_mul, mul_comm (max 0 M₀)]
      exact mul_le_mul_of_nonneg_left ((hM₀ (x - z)).trans (le_max_right 0 M₀)) (norm_nonneg _)
    have hconv_split : (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x =
        (∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z * φ (x - z)) +
          ∫ z in (closedBall (0 : E) 1)ᶜ, TauCeti.heatKernel u z * φ (x - z) := by
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← setIntegral_union disjoint_compl_right isClosed_closedBall.measurableSet.compl
        hKφ_int.integrableOn hKφ_int.integrableOn, union_compl_self, setIntegral_univ]
    have hin_eq : ∫ z, F₁ (u, z) ∂μ_in =
        u⁻¹ * ((∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z) * φ x -
          ∫ z in closedBall (0 : E) 1, TauCeti.heatKernel u z * φ (x - z)) := by
      have hf1_eq : (fun z : E ↦ F₁ (u, z)) = fun z ↦ u⁻¹ *
          (TauCeti.heatKernel u z * φ x - TauCeti.heatKernel u z * φ (x - z)) := funext fun z ↦ by
        dsimp only [F₁]; rw [zero_sub, Real.rpow_neg_one]; ring
      rw [hf1_eq, integral_const_mul,
        integral_sub (hK_int.integrableOn.mul_const _) hKφ_int.integrableOn, integral_mul_const]
    have hout_eq : ∫ z, F₂ (u, z) ∂μ_out =
        u⁻¹ * ∫ z in (closedBall (0 : E) 1)ᶜ, TauCeti.heatKernel u z * φ (x - z) := by
      have hf2_eq : (fun z : E ↦ F₂ (u, z)) =
          fun z ↦ u⁻¹ * (TauCeti.heatKernel u z * φ (x - z)) := funext fun z ↦ by
        dsimp only [F₂]; rw [zero_sub, Real.rpow_neg_one]; ring
      rw [hf2_eq, integral_const_mul]
    dsimp only
    rw [heatFrullaniIntegrand_def, hconv_split, hin_eq, hout_eq]
    field_simp [hu.ne']; ring
  have hi12 : IntegrableOn (fun u : ℝ ↦ (∫ z, F₁ (u, z) ∂μ_in) - ∫ z, F₂ (u, z) ∂μ_out)
      (Ioi 0) volume :=
    Integrable.sub hF₁_int.integral_prod_left hF₂_int.integral_prod_left
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_u,
    integral_add hi12 (hF₃.1.mul_const (φ x)),
    integral_sub hF₁_int.integral_prod_left hF₂_int.integral_prod_left,
    integral_mul_const, hF₁_val, hF₂_val, hF₃.2, logLaplacianPointwise_def]

end HeatFrullaniPointwise

end Distribution

end
