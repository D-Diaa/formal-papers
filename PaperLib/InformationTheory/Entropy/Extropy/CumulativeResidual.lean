module

public import PaperLib.Statistics.Survival.Orderings

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Quantile

/-!
# Cumulative Residual Extropy on the Real Line

This module defines the **cumulative residual extropy**
`PaperLib.InformationTheory.cumResidualExtropy` of a Borel measure `μ` on `ℝ` as
$$\mathcal{E}(\mu) = -\frac{1}{2} \int_{(0, \infty)} S_\mu(w)^2 \,\mathrm{d}w,$$
where $S_\mu(w) = 1 - F_\mu(w)$ is the survival function of `μ` (Jahanshahi, Zarei, and
Khammar 2019), together with the **dynamic cumulative residual extropy**
`PaperLib.InformationTheory.dynCumResidualExtropy` at residual age `s` (Sathar and Nair 2021):
$$\mathcal{E}(\mu; s) = -\frac{1}{2} \int_{(0, \infty)}
  \left(\frac{S_\mu(s + w)}{S_\mu(s)}\right)^2 \,\mathrm{d}w.$$

We establish nonpositivity, closed-form evaluations on zero, Dirac, exponential, and uniform
laws, antitonicity under the usual stochastic order, hazard-rate order, and dispersive order
(Shaked and Shanthikumar 2007), a quantile-density integral representation for absolutely
continuous nonnegative laws, and the memoryless constancy of dynamic cumulative residual
extropy for exponential distributions.

## Main declarations

- `PaperLib.InformationTheory.cumResidualExtropy`
- `PaperLib.InformationTheory.cumResidualExtropy_def`
- `PaperLib.InformationTheory.cumResidualExtropy_nonpos`
- `PaperLib.InformationTheory.cumResidualExtropy_zero`
- `PaperLib.InformationTheory.cumResidualExtropy_dirac_of_nonpos`
- `PaperLib.InformationTheory.cumResidualExtropy_dirac_of_pos`
- `PaperLib.InformationTheory.cumResidualExtropy_expMeasure`
- `PaperLib.InformationTheory.cumResidualExtropy_uniformMeasure`
- `PaperLib.InformationTheory.cumResidualExtropy_anti_of_stochOrderLe`
- `PaperLib.InformationTheory.cumResidualExtropy_anti_of_hazardRateLe`
- `PaperLib.InformationTheory.cumResidualExtropy_anti_of_dispersiveLe`
- `PaperLib.InformationTheory.cumResidualExtropy_eq_integral_quantile`
- `PaperLib.InformationTheory.dynCumResidualExtropy`
- `PaperLib.InformationTheory.dynCumResidualExtropy_def`
- `PaperLib.InformationTheory.dynCumResidualExtropy_nonpos`
- `PaperLib.InformationTheory.dynCumResidualExtropy_of_survivalFun_eq_zero`
- `PaperLib.InformationTheory.dynCumResidualExtropy_zero`
- `PaperLib.InformationTheory.dynCumResidualExtropy_expMeasure`

## References

- S. M. A. Jahanshahi, H. Zarei, and A. H. Khammar, *On cumulative residual extropy*,
  *Probability in the Engineering and Informational Sciences* 34 (2020), 605–625,
  DOI `10.1017/s0269964819000196`.
- E. I. Abdul Sathar and R. Dhanya Nair, *On dynamic survival extropy*,
  *Communications in Statistics - Theory and Methods* 50 (2021), 1295–1313,
  DOI `10.1080/03610926.2019.1649426`.
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders*, Springer, New York, 2007,
  DOI `10.1007/978-0-387-34675-5`.
- Herbert A. David and Haikady N. Nagaraja, *Order Statistics*, 3rd ed., John Wiley & Sons, 2003,
  DOI `10.1002/0471722162`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace PaperLib.InformationTheory

/-! ### Private integration and quantile helpers -/

section PrivateHelpers

private lemma integral_sq_sub_div_Ioc {a : ℝ} (ha : 0 < a) :
    ∫ w in Set.Ioc (0 : ℝ) a, ((a - w) / a) ^ 2 = a / 3 := by
  have ha_ne : a ≠ 0 := ha.ne'
  rw [← intervalIntegral.integral_of_le ha.le]
  let F : ℝ → ℝ := fun w ↦ -((a - w) ^ 3) / (3 * a ^ 2)
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) a, HasDerivAt F (((a - w) / a) ^ 2) w := fun w _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ a - x) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub a
    have h2 : HasDerivAt (fun x : ℝ ↦ -((a - x) ^ 3) / (3 * a ^ 2))
        (-(3 * (a - w) ^ 2 * (-1)) / (3 * a ^ 2)) w :=
      ((h1.pow 3).neg).div_const (3 * a ^ 2)
    refine h2.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun w : ℝ ↦ ((a - w) / a) ^ 2) volume 0 a :=
    (((continuous_const.sub continuous_id).div_const a).pow 2).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  field_simp
  ring

private lemma tendsto_quantile_nhdsGT_zero_of_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) (hF : ∀ w > 0, 0 < cdf μ w) :
    Tendsto μ.quantile (𝓝[>] 0) (𝓝 0) := by
  have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  rw [survivalFun_def] at hS0
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    obtain ⟨hp0, hp1⟩ := hp
    exact ha.trans_le ((Measure.lt_quantile_iff μ hp0 hp1).mpr (by linarith)).le
  · have hb2 : 0 < b / 2 := half_pos hb
    have hFb : 0 < cdf μ (b / 2) := hF (b / 2) hb2
    have hmin : 0 < min (1 : ℝ) (cdf μ (b / 2)) := lt_min zero_lt_one hFb
    filter_upwards [Ioo_mem_nhdsGT hmin] with p hp
    obtain ⟨hp0, hplt⟩ := hp
    have hp1 : p < 1 := hplt.trans_le (min_le_left _ _)
    have hple : p ≤ cdf μ (b / 2) := hplt.le.trans (min_le_right _ _)
    exact ((Measure.quantile_le_iff μ hp0 hp1).mpr hple).trans_lt (half_lt_self hb)

private lemma eq_withDensity_indicator_Ioi {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ0 : μ (Set.Iio 0) = 0) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) :
    μ = volume.withDensity fun x ↦ ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator f x) := by
  have hzero_int : ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (f x) = 0 := by
    rw [← withDensity_apply _ measurableSet_Iio, ← hμ, hμ0]
  have hae_neg : ∀ᵐ x ∂volume, x ∈ Set.Iio (0 : ℝ) → ENNReal.ofReal (f x) = 0 :=
    (ae_restrict_iff' measurableSet_Iio).mp
      ((lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict).mp hzero_int)
  rw [hμ]
  refine withDensity_congr_ae ?_
  filter_upwards [hae_neg, (Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx_neg hx0
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le), ENNReal.ofReal_zero, hx_neg hlt]
  · exact absurd rfl hx0
  · rw [Set.indicator_of_mem hgt]

private lemma nullSingletonClass_of_eq_withDensity {μ : Measure ℝ} {g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :
    NullSingletonClass μ := by
  refine ⟨fun x ↦ ?_⟩
  rw [hμ, withDensity_apply _ (measurableSet_singleton x),
    setLIntegral_measure_zero _ _ (measure_singleton x)]

end PrivateHelpers

/-! ### Cumulative residual extropy: basic properties and closed forms -/

section CumResidualExtropy

/-- The **cumulative residual extropy** of a Borel measure `μ` on `ℝ`, defined by
$\mathcal{E}(\mu) = -\frac{1}{2} \int_{(0, \infty)} S_\mu(w)^2 \,\mathrm{d}w$,
where $S_\mu(w) = 1 - F_\mu(w)$ is the survival function of `μ`. If $S_\mu^2$ is not
Lebesgue integrable on $(0, \infty)$, the Bochner integral takes its default value `0`. -/
@[expose] noncomputable def cumResidualExtropy (μ : Measure ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ w in Set.Ioi (0 : ℝ), (ProbabilityTheory.survivalFun μ w) ^ 2

/-- Definitional expansion of `cumResidualExtropy`. -/
theorem cumResidualExtropy_def (μ : Measure ℝ) :
    cumResidualExtropy μ = -(1 / 2 : ℝ) * ∫ w in Set.Ioi (0 : ℝ), (survivalFun μ w) ^ 2 := rfl

/-- Cumulative residual extropy is always nonpositive. -/
theorem cumResidualExtropy_nonpos (μ : Measure ℝ) : cumResidualExtropy μ ≤ 0 := by
  rw [cumResidualExtropy_def]
  have hint : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), (survivalFun μ w) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  linarith

/-- Cumulative residual extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem cumResidualExtropy_zero : cumResidualExtropy (0 : Measure ℝ) = 0 := by
  rw [cumResidualExtropy_def]
  have hzero : ∫ w in Set.Ioi (0 : ℝ), (survivalFun (0 : Measure ℝ) w) ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by
      rw [survivalFun_zero, ite_eq_left (mem_Ioi.mp hw).le, sq, zero_mul]
  rw [hzero, mul_zero]

/-- Cumulative residual extropy of a point mass at `a ≤ 0` vanishes. -/
theorem cumResidualExtropy_dirac_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    cumResidualExtropy (Measure.dirac a) = 0 := by
  rw [cumResidualExtropy_def]
  have hzero : ∫ w in Set.Ioi (0 : ℝ), (survivalFun (Measure.dirac a) w) ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by
      rw [survivalFun_dirac, ite_eq_right (not_lt.mpr (ha.trans (mem_Ioi.mp hw).le)), sq, zero_mul]
  rw [hzero, mul_zero]

/-- Cumulative residual extropy of a point mass at `a > 0` equals `-a / 2`. -/
theorem cumResidualExtropy_dirac_of_pos {a : ℝ} (ha : 0 < a) :
    cumResidualExtropy (Measure.dirac a) = -(a / 2) := by
  rw [cumResidualExtropy_def, ← integral_indicator measurableSet_Ioi]
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun w ↦ survivalFun (Measure.dirac a) w ^ 2) =
      (Set.Ioo (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) := by
    funext w
    by_cases hw0 : 0 < w
    · rw [Set.indicator_of_mem hw0, survivalFun_dirac]
      by_cases hwa : w < a
      · rw [ite_eq_left hwa, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hw0, hwa⟩), one_pow]
      · rw [ite_eq_right hwa,
          Set.indicator_of_notMem (Set.notMem_Ioo_of_ge (not_lt.mp hwa)), sq, zero_mul]
    · rw [Set.indicator_of_notMem hw0,
        Set.indicator_of_notMem (Set.notMem_Ioo_of_le (not_lt.mp hw0))]
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le ha.le]
  ring

/-- Cumulative residual extropy of the exponential distribution with rate `r > 0` equals
`-1 / (4 * r)`. -/
theorem cumResidualExtropy_expMeasure {r : ℝ} (hr : 0 < r) :
    cumResidualExtropy (expMeasure r) = -(1 / (4 * r)) := by
  rw [cumResidualExtropy_def]
  have hcongr : Set.EqOn (fun w ↦ survivalFun (expMeasure r) w ^ 2)
      (fun w ↦ Real.exp (-(2 * r) * w)) (Set.Ioi (0 : ℝ)) := fun w hw ↦ by
    dsimp only
    rw [survivalFun_expMeasure_of_nonneg hr (mem_Ioi.mp hw).le, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_exp_mul_Ioi (by linarith : -(2 * r) < 0) (0 : ℝ)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp
  norm_num

/-- Cumulative residual extropy of the uniform distribution on `(0, a]` (`a > 0`) equals
`-a / 6`. -/
theorem cumResidualExtropy_uniformMeasure {a : ℝ} (ha : 0 < a) :
    cumResidualExtropy (TauCeti.Probability.uniformMeasure 0 a) = -(a / 6) := by
  rw [cumResidualExtropy_def, ← integral_indicator measurableSet_Ioi]
  have hind : (Set.Ioi (0 : ℝ)).indicator
      (fun w ↦ survivalFun (TauCeti.Probability.uniformMeasure 0 a) w ^ 2) =
      (Set.Ioc (0 : ℝ) a).indicator (fun w ↦ ((a - w) / a) ^ 2) := by
    funext w
    by_cases hw0 : 0 < w
    · rw [Set.indicator_of_mem hw0, survivalFun_def, TauCeti.Probability.cdf_uniformMeasure ha,
        ite_eq_right (not_le.mpr hw0)]
      by_cases hwa : a ≤ w
      · rw [ite_eq_left hwa]
        rcases hwa.eq_or_lt with rfl | hgt
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hw0, le_rfl⟩)]; simp
        · rw [Set.indicator_of_notMem (Set.notMem_Ioc_of_gt hgt)]; simp
      · rw [ite_eq_right hwa, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hw0, (not_le.mp hwa).le⟩),
          sub_zero, sub_zero]
        congr 1
        have ha_ne : a ≠ 0 := ha.ne'
        field_simp
    · rw [Set.indicator_of_notMem hw0,
        Set.indicator_of_notMem (Set.notMem_Ioc_of_le (not_lt.mp hw0))]
  rw [hind, integral_indicator measurableSet_Ioc, integral_sq_sub_div_Ioc ha]
  ring

end CumResidualExtropy

/-! ### Stochastic order antitonicity and quantile representation -/

section OrdersAndQuantile

/-- **Antitonicity under usual stochastic dominance:** if `StochOrderLe μ ν` (i.e.
$S_\mu(w) \le S_\nu(w)$ for all $w \in \mathbb{R}$) and $S_\nu^2$ is integrable on $(0, \infty)$,
then $\mathcal{E}(\nu) \le \mathcal{E}(\mu)$. -/
theorem cumResidualExtropy_anti_of_stochOrderLe {μ ν : Measure ℝ} (hst : StochOrderLe μ ν)
    (hν_int : IntegrableOn (fun w ↦ survivalFun ν w ^ 2) (Set.Ioi 0)) :
    cumResidualExtropy ν ≤ cumResidualExtropy μ := by
  have hst' := stochOrderLe_iff.mp hst
  have hμ_int : IntegrableOn (fun w ↦ survivalFun μ w ^ 2) (Set.Ioi 0) := by
    refine hν_int.mono' ((measurable_survivalFun μ).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (survivalFun_nonneg μ w) (hst' w) 2
  have hint_le : ∫ w in Set.Ioi (0 : ℝ), survivalFun μ w ^ 2 ≤
      ∫ w in Set.Ioi (0 : ℝ), survivalFun ν w ^ 2 :=
    setIntegral_mono_on hμ_int hν_int measurableSet_Ioi fun w _ ↦
      pow_le_pow_left₀ (survivalFun_nonneg μ w) (hst' w) 2
  rw [cumResidualExtropy_def, cumResidualExtropy_def]
  linarith

/-- **Antitonicity under hazard-rate ordering:** for probability laws `μ, ν` carried on
`[0, ∞)` with $S_\mu(0) = S_\nu(0) = 1$, if `HazardRateLe μ ν` and $S_\nu^2$ is integrable on
$(0, \infty)$, then $\mathcal{E}(\nu) \le \mathcal{E}(\mu)$. -/
theorem cumResidualExtropy_anti_of_hazardRateLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hSμ0 : survivalFun μ 0 = 1) (hSν0 : survivalFun ν 0 = 1)
    (hhr : HazardRateLe μ ν)
    (hν_int : IntegrableOn (fun w ↦ survivalFun ν w ^ 2) (Set.Ioi 0)) :
    cumResidualExtropy ν ≤ cumResidualExtropy μ :=
  cumResidualExtropy_anti_of_stochOrderLe
    (stochOrderLe_of_hazardRateLe hμ0 hν0 hSμ0 hSν0 hhr) hν_int

/-- **Antitonicity under dispersive ordering:** for atomless probability laws `μ, ν` carried on
`[0, ∞)` with strictly positive CDF on `(0, ∞)`, if `DispersiveLe μ ν` and $S_\nu^2$ is
integrable on $(0, \infty)$, then $\mathcal{E}(\nu) \le \mathcal{E}(\mu)$. -/
theorem cumResidualExtropy_anti_of_dispersiveLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hFμ : ∀ w > 0, 0 < cdf μ w) (hFν : ∀ w > 0, 0 < cdf ν w)
    (hdisp : DispersiveLe μ ν)
    (hν_int : IntegrableOn (fun w ↦ survivalFun ν w ^ 2) (Set.Ioi 0)) :
    cumResidualExtropy ν ≤ cumResidualExtropy μ := by
  have hdisp' := dispersiveLe_iff.mp hdisp
  have hst : StochOrderLe μ ν := stochOrderLe_iff_quantile_le.mpr fun q hq0 hq1 ↦ by
    have hlim_μ := tendsto_const_nhds (x := μ.quantile q).sub
      (tendsto_quantile_nhdsGT_zero_of_Iio_zero hμ0 hFμ)
    have hlim_ν := tendsto_const_nhds (x := ν.quantile q).sub
      (tendsto_quantile_nhdsGT_zero_of_Iio_zero hν0 hFν)
    have hle := le_of_tendsto_of_tendsto hlim_μ hlim_ν ?_
    · simpa only [sub_zero] using hle
    · filter_upwards [Ioo_mem_nhdsGT hq0] with p hp
      exact hdisp' hp.1 hp.2 hq1
  exact cumResidualExtropy_anti_of_stochOrderLe hst hν_int

/-- **Quantile-density representation of cumulative residual extropy:** for a probability law
`μ` carried on `[0, ∞)` with Lebesgue density `f` strictly positive on `(0, ∞)`,
$$\mathcal{E}(\mu) = -\frac{1}{2} \int_{(0, 1)} \frac{(1 - v)^2}{f(Q_\mu(v))} \,\mathrm{d}v.$$ -/
theorem cumResidualExtropy_eq_integral_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ0 : μ (Set.Iio 0) = 0)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_pos : ∀ x > 0, 0 < f x) :
    cumResidualExtropy μ =
      -(1 / 2 : ℝ) * ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ 2 / f (μ.quantile v) := by
  let f₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator f
  have hμ' : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x) :=
    eq_withDensity_indicator_Ioi hμ0 hμ hfm
  have hfm' : AEMeasurable f₀ := hfm.indicator measurableSet_Ioi
  have hnn' : 0 ≤ᵐ[volume] f₀ :=
    ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y hy ↦ (hf_pos y hy).le) x
  let _ : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ'
  have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero hμ0
  rw [survivalFun_def] at hS0
  have hcdf0 : cdf μ 0 = 0 := by linarith
  have hIoi_eq : ∫ w in Set.Ioi (0 : ℝ), survivalFun μ w ^ 2 =
      ∫ w, survivalFun μ w ^ 2 / f₀ w ∂μ := by
    rw [← integral_indicator measurableSet_Ioi, hμ',
      TauCeti.Probability.integral_withDensity_ofReal hfm' hnn']
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [f₀]
    by_cases hw : 0 < w
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, smul_eq_mul,
        mul_div_cancel₀ _ (hf_pos w hw).ne']
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_smul]
  have hfm'_μ : AEMeasurable f₀ μ :=
    hfm'.mono_ac (hμ' ▸ withDensity_absolutelyContinuous _ _)
  have hmeas_g : AEStronglyMeasurable (fun w : ℝ ↦ survivalFun μ w ^ 2 / f₀ w) μ :=
    (((measurable_survivalFun μ).pow_const 2).aemeasurable.div hfm'_μ).aestronglyMeasurable
  rw [cumResidualExtropy_def, hIoi_eq]
  nth_rw 1 [← Measure.map_quantile_volume_Ioo μ]
  rw [integral_map (Measure.measurable_quantile μ).aemeasurable
      ((Measure.map_quantile_volume_Ioo μ).symm ▸ hmeas_g)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  have hq_pos : 0 < μ.quantile v := (Measure.lt_quantile_iff μ hv.1 hv.2).mpr (by linarith [hv.1])
  have hSq : survivalFun μ (μ.quantile v) = 1 - v := by
    rw [survivalFun_def, Measure.cdf_quantile_of_noAtoms μ hv.1 hv.2]
  dsimp only [f₀]
  rw [hSq, Set.indicator_of_mem hq_pos]

end OrdersAndQuantile

/-! ### Dynamic cumulative residual extropy -/

section DynamicCumResidualExtropy

/-- The **dynamic cumulative residual extropy** of a Borel measure `μ` on `ℝ` at residual age
`s : ℝ`, defined by
$$\mathcal{E}(\mu; s) = -\frac{1}{2} \int_{(0, \infty)}
  \left(\frac{S_\mu(s + w)}{S_\mu(s)}\right)^2 \,\mathrm{d}w.$$ -/
@[expose] noncomputable def dynCumResidualExtropy (μ : Measure ℝ) (s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ w in Set.Ioi (0 : ℝ),
    (ProbabilityTheory.survivalFun μ (s + w) / ProbabilityTheory.survivalFun μ s) ^ 2

/-- Definitional expansion of `dynCumResidualExtropy`. -/
theorem dynCumResidualExtropy_def (μ : Measure ℝ) (s : ℝ) :
    dynCumResidualExtropy μ s =
      -(1 / 2 : ℝ) * ∫ w in Set.Ioi (0 : ℝ),
        (survivalFun μ (s + w) / survivalFun μ s) ^ 2 := rfl

/-- Dynamic cumulative residual extropy is always nonpositive. -/
theorem dynCumResidualExtropy_nonpos (μ : Measure ℝ) (s : ℝ) :
    dynCumResidualExtropy μ s ≤ 0 := by
  rw [dynCumResidualExtropy_def]
  have hint : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), (survivalFun μ (s + w) / survivalFun μ s) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  linarith

/-- When $S_\mu(s) = 0$, the dynamic cumulative residual extropy $\mathcal{E}(\mu; s)$ vanishes. -/
theorem dynCumResidualExtropy_of_survivalFun_eq_zero {μ : Measure ℝ} {s : ℝ}
    (hs : survivalFun μ s = 0) : dynCumResidualExtropy μ s = 0 := by
  rw [dynCumResidualExtropy_def, hs]
  simp

/-- Dynamic cumulative residual extropy of the zero measure vanishes at every `s ≥ 0`. -/
theorem dynCumResidualExtropy_zero {s : ℝ} (hs : 0 ≤ s) :
    dynCumResidualExtropy (0 : Measure ℝ) s = 0 :=
  dynCumResidualExtropy_of_survivalFun_eq_zero (by rw [survivalFun_zero, ite_eq_left hs])

/-- **Memoryless constancy:** for the exponential distribution with rate `r > 0`, the dynamic
cumulative residual extropy at any residual age `s ≥ 0` is constant and equal to
`-1 / (4 * r)`. -/
theorem dynCumResidualExtropy_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    dynCumResidualExtropy (expMeasure r) s = -(1 / (4 * r)) := by
  have hSs : survivalFun (expMeasure r) s ≠ 0 := (survivalFun_expMeasure_pos hr s).ne'
  have hcongr : Set.EqOn
      (fun w ↦ (survivalFun (expMeasure r) (s + w) / survivalFun (expMeasure r) s) ^ 2)
      (fun w ↦ survivalFun (expMeasure r) w ^ 2) (Set.Ioi (0 : ℝ)) := fun w hw ↦ by
    dsimp only
    rw [survivalFun_expMeasure_add hr hs (mem_Ioi.mp hw).le, mul_div_cancel_left₀ _ hSs]
  rw [dynCumResidualExtropy_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← cumResidualExtropy_def, cumResidualExtropy_expMeasure hr]

end DynamicCumResidualExtropy

end PaperLib.InformationTheory
