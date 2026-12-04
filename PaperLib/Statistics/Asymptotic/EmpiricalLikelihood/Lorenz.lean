module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Quantile.Finite

/-!
# Gastwirth Lorenz Curves, Empirical Estimators, and Truncated-Mean Bahadur Asymptotics

This module develops population and empirical Gastwirth Lorenz and generalized Lorenz curves on
$\mathbb{R}$, establishes their $45^\circ$ equality-line bounds, defines plug-in empirical
truncated variance estimators, and proves the Yang–Qin–Belinga-Hall (2012) Bahadur–quantile
asymptotics for truncated sample means.

## Main declarations

* `PaperLib.MeasureTheory.Measure.generalizedLorenzCurve`,
  `PaperLib.MeasureTheory.Measure.quantileLorenzCurve`,
  `PaperLib.MeasureTheory.Measure.lorenzCurve`: Gastwirth generalized Lorenz curve $\theta(t)$,
  quantile Lorenz integral $\int_0^t F^{-1}(u)\,du$, and normalized Lorenz curve
  $L(t) = \theta(t) / \mu$.
* `PaperLib.MeasureTheory.Measure.generalizedLorenzCurve_eq_quantileLorenzCurve_of_cdf_eq`,
  `generalizedLorenzCurve_eq_quantileLorenzCurve_of_noAtoms`, `generalizedLorenzCurve_nonneg`,
  `monotoneOn_generalizedLorenzCurve`: quantile integral representation, nonnegativity, and
  monotonicity on $[0, 1]$.
* `PaperLib.MeasureTheory.Measure.lorenzCurve_le_cdf_quantile`, `lorenzCurve_le_of_cdf_eq`,
  `lorenzCurve_le_of_noAtoms`, `quantileLorenzCurve_div_le`: $45^\circ$ equality-line bounds.
* `PaperLib.ProbabilityTheory.sampleQuantileOfFintype`, `empiricalGeneralizedLorenz`,
  `empiricalLorenz`, `measurable_sampleQuantileOfFintype`,
  `measurable_empiricalGeneralizedLorenz`, `measurable_empiricalLorenz`,
  `empiricalLorenz_le_empiricalCdf`: finite-sample empirical quantile and Lorenz estimators,
  measurability, and equality-line bound.
* `PaperLib.ProbabilityTheory.empiricalTruncatedVar`,
  `PaperLib.ProbabilityTheory.empiricalExcessTruncatedVar`:
  plug-in variance estimators for truncated and excess truncated observations.
* `PaperLib.ProbabilityTheory.truncated_variances_pos`,
  `tendstoInProbability_sqrt_mul_sampleQuantileOfFintype_sub_tight`,
  `tendstoInProbability_average_What_sq`, `tendstoInDistribution_inv_sqrt_sum_What`,
  `tendstoInProbability_inv_sqrt_max_What`, `tendstoInProbability_empiricalTruncatedVar`,
  `tendstoInProbability_empiricalExcessTruncatedVar`: asymptotic variance positivity,
  $\sqrt{n}$-tightness, truncated second-moment convergence, truncated-mean CLT, maximal-term
  negligibility, and plug-in variance consistency.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Population Lorenz and Generalized Lorenz Curves -/

namespace PaperLib.MeasureTheory.Measure

/-- Gastwirth's generalized Lorenz curve $\theta(t) = \int_{(-\infty, F^{-1}(t)]} x \, d\mu(x)$
for $t \in (0, 1)$, extended by $0$ for $t \le 0$ and by the full mean $\int x \, d\mu(x)$ for
$t \ge 1$. -/
def generalizedLorenzCurve (μ : Measure ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then ∫ x, x ∂μ else ∫ x in Set.Iic (μ.quantile t), x ∂μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.generalizedLorenzCurve`. -/
lemma generalizedLorenzCurve_def (μ : Measure ℝ) (t : ℝ) : generalizedLorenzCurve μ t =
    if t ≤ 0 then 0 else if 1 ≤ t then ∫ x, x ∂μ else ∫ x in Set.Iic (μ.quantile t), x ∂μ := by
  rfl

/-- Quantile-integral representation $\int_0^t \mu.\mathrm{quantile}(u) \, du$ of the generalized
Lorenz curve. -/
def quantileLorenzCurve (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ u in Set.Ioo 0 t, μ.quantile u

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.quantileLorenzCurve`. -/
lemma quantileLorenzCurve_def (μ : Measure ℝ) (t : ℝ) :
    quantileLorenzCurve μ t = ∫ u in Set.Ioo 0 t, μ.quantile u := by rfl

/-- Gastwirth's normalized Lorenz curve $L(t) = \theta(t) / \int x \, d\mu(x)$. -/
def lorenzCurve (μ : Measure ℝ) (t : ℝ) : ℝ := generalizedLorenzCurve μ t / (∫ x, x ∂μ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.lorenzCurve`. -/
lemma lorenzCurve_def (μ : Measure ℝ) (t : ℝ) :
    lorenzCurve μ t = generalizedLorenzCurve μ t / (∫ x, x ∂μ) := by rfl

/-- At nonpositive levels $t \le 0$, the generalized Lorenz curve vanishes. -/
@[simp, grind =]
lemma generalizedLorenzCurve_of_nonpos {μ : Measure ℝ} {t : ℝ} (ht : t ≤ 0) :
    generalizedLorenzCurve μ t = 0 := by rw [generalizedLorenzCurve_def]; split_ifs; rfl

/-- At levels $t \ge 1$, the generalized Lorenz curve equals the population mean $\int x \, d\mu$.
-/
@[simp, grind =]
lemma generalizedLorenzCurve_of_one_le {μ : Measure ℝ} {t : ℝ} (ht : 1 ≤ t) :
    generalizedLorenzCurve μ t = ∫ x, x ∂μ := by
  rw [generalizedLorenzCurve_def, ite_eq_right (by linarith), ite_eq_left ht]

/-- At interior levels $t \in (0, 1)$, the generalized Lorenz curve equals the truncated integral
$\int_{(-\infty, \mu.\mathrm{quantile}(t)]} x \, d\mu(x)$. -/
@[simp, grind =]
lemma generalizedLorenzCurve_of_mem_Ioo {μ : Measure ℝ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    generalizedLorenzCurve μ t = ∫ x in Set.Iic (μ.quantile t), x ∂μ := by
  rw [generalizedLorenzCurve_def, ite_eq_right (by linarith [ht.1]),
    ite_eq_right (by linarith [ht.2])]

/-- Indicator-integral form of `generalizedLorenzCurve` on $(0, 1)$. -/
lemma generalizedLorenzCurve_eq_integral_indicator {μ : Measure ℝ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    generalizedLorenzCurve μ t = ∫ x, (Set.Iic (μ.quantile t)).indicator (fun y => y) x ∂μ := by
  rw [generalizedLorenzCurve_of_mem_Ioo ht, integral_indicator measurableSet_Iic]

/-- When $\mathrm{cdf}\,\mu\,(\mu.\mathrm{quantile}\,t) = t$ at an interior level $t \in (0, 1)$,
the generalized Lorenz curve coincides with the quantile Lorenz integral. -/
theorem generalizedLorenzCurve_eq_quantileLorenzCurve_of_cdf_eq (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hcdf : ProbabilityTheory.cdf μ (μ.quantile t) = t) :
    generalizedLorenzCurve μ t = quantileLorenzCurve μ t := by
  rw [generalizedLorenzCurve_eq_integral_indicator ht, quantileLorenzCurve_def]
  let g : ℝ → ℝ := (Set.Iic (μ.quantile t)).indicator (fun y => y)
  have hmeas : AEStronglyMeasurable g ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) := by
    have hm : AEStronglyMeasurable g μ := (hint.indicator measurableSet_Iic).aestronglyMeasurable
    rwa [← Measure.map_quantile_volume_Ioo μ] at hm
  rw [(by congr 1; exact (Measure.map_quantile_volume_Ioo μ).symm :
      ∫ x, g x ∂μ = ∫ x, g x ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile)).trans
      (integral_map (Measure.measurable_quantile μ).aemeasurable hmeas),
    setIntegral_congr_fun measurableSet_Ioo (fun u _ =>
      show g (μ.quantile u) = {a | μ.quantile a ≤ μ.quantile t}.indicator μ.quantile u by
        by_cases hq : μ.quantile u ≤ μ.quantile t <;> simp [g, hq]),
    setIntegral_indicator (measurableSet_le (Measure.measurable_quantile μ) measurable_const),
    show Set.Ioo (0 : ℝ) 1 ∩ {u : ℝ | μ.quantile u ≤ μ.quantile t} = Set.Ioc 0 t by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_Ioc]
      exact ⟨fun ⟨⟨hu0, hu1⟩, hq⟩ => ⟨hu0, hcdf ▸ (Measure.quantile_le_iff μ hu0 hu1).mp hq⟩,
        fun ⟨hu0, hut⟩ => ⟨⟨hu0, hut.trans_lt ht.2⟩,
          (Measure.quantile_le_iff μ hu0 (hut.trans_lt ht.2)).mpr (hcdf.symm ▸ hut)⟩⟩]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc.symm

/-- For an atomless probability measure on $\mathbb{R}$, the generalized Lorenz curve coincides with
the quantile Lorenz integral at every interior level $t \in (0, 1)$. -/
theorem generalizedLorenzCurve_eq_quantileLorenzCurve_of_noAtoms (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {t : ℝ} (hint : Integrable id μ)
    (ht : t ∈ Set.Ioo 0 1) : generalizedLorenzCurve μ t = quantileLorenzCurve μ t :=
  generalizedLorenzCurve_eq_quantileLorenzCurve_of_cdf_eq μ hint ht
    (Measure.cdf_quantile_of_noAtoms μ ht.1 ht.2)

/-- For a measure supported almost everywhere on $[0, \infty)$, the generalized Lorenz curve is
nonnegative everywhere. -/
theorem generalizedLorenzCurve_nonneg {μ : Measure ℝ} (hnn : ∀ᵐ x ∂μ, 0 ≤ x) (t : ℝ) :
    0 ≤ generalizedLorenzCurve μ t := by
  rw [generalizedLorenzCurve_def]; split_ifs
  exacts [le_rfl, integral_nonneg_of_ae hnn, integral_nonneg_of_ae (ae_restrict_of_ae hnn)]

/-- For an integrable measure supported almost everywhere on $[0, \infty)$, the generalized
Lorenz curve is monotone nondecreasing on $[0, 1]$. -/
theorem monotoneOn_generalizedLorenzCurve (μ : Measure ℝ)
    (hint : Integrable id μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    MonotoneOn (generalizedLorenzCurve μ) (Set.Icc 0 1) := by
  intro s hs t ht hst; rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [generalizedLorenzCurve_of_nonpos le_rfl]; exact generalizedLorenzCurve_nonneg hnn t
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [generalizedLorenzCurve_of_mem_Ioo ⟨hs0, hlt⟩, generalizedLorenzCurve_of_one_le le_rfl]
    exact setIntegral_le_integral hint hnn
  · rw [generalizedLorenzCurve_of_mem_Ioo ⟨hs0, hlt.trans ht1⟩,
      generalizedLorenzCurve_of_mem_Ioo ⟨hs0.trans hlt, ht1⟩]
    exact setIntegral_mono_set hint.integrableOn (ae_restrict_of_ae hnn) (Eventually.of_forall
      (Set.Iic_subset_Iic.mpr
        (Measure.monotoneOn_quantile μ ⟨hs0, hlt.trans ht1⟩ ⟨hs0.trans hlt, ht1⟩ hst)))

/-- For any integrable probability measure on $\mathbb{R}$ with positive mean and any interior
level $t \in (0, 1)$, the Lorenz ordinate $L(t)$ is bounded above by
$\mathrm{cdf}\,\mu\,(\mu.\mathrm{quantile}\,t)$. -/
theorem lorenzCurve_le_cdf_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hmean : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    lorenzCurve μ t ≤ ProbabilityTheory.cdf μ (μ.quantile t) := by
  rw [lorenzCurve_def, generalizedLorenzCurve_of_mem_Ioo ht, div_le_iff₀ hmean]
  set q := μ.quantile t; have hint' : Integrable (fun x : ℝ => x) μ := hint
  have hsplit : (∫ x in Set.Iic q, x ∂μ) + (∫ x in Set.Ioi q, x ∂μ) = ∫ x, x ∂μ := by
    simpa only [compl_Iic] using integral_add_compl measurableSet_Iic hint'
  have hle_q : ∫ x in Set.Iic q, x ∂μ ≤ q * μ.real (Set.Iic q) := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on hint'.integrableOn
      (integrableOn_const (measure_ne_top μ (Set.Iic q))) measurableSet_Iic (fun _ hx => hx)
  have hge_q : q * μ.real (Set.Ioi q) ≤ ∫ x in Set.Ioi q, x ∂μ := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
      (integrableOn_const (measure_ne_top μ (Set.Ioi q))) hint'.integrableOn measurableSet_Ioi
      (fun _ (hx : q < _) => hx.le)
  have hsum : μ.real (Set.Iic q) + μ.real (Set.Ioi q) = 1 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_eq_real, add_sub_cancel]
  have h1 : μ.real (Set.Ioi q) * (∫ x in Set.Iic q, x ∂μ) ≤
      μ.real (Set.Iic q) * (∫ x in Set.Ioi q, x ∂μ) :=
    (mul_le_mul_of_nonneg_left hle_q measureReal_nonneg).trans
      ((by ring : μ.real (Set.Ioi q) * (q * μ.real (Set.Iic q)) =
        μ.real (Set.Iic q) * (q * μ.real (Set.Ioi q))).trans_le
        (mul_le_mul_of_nonneg_left hge_q measureReal_nonneg))
  rw [cdf_eq_real]
  calc ∫ x in Set.Iic q, x ∂μ
      = (μ.real (Set.Iic q) + μ.real (Set.Ioi q)) * (∫ x in Set.Iic q, x ∂μ) := by
        rw [hsum, one_mul]
    _ ≤ μ.real (Set.Iic q) * (∫ x in Set.Iic q, x ∂μ) +
        μ.real (Set.Iic q) * (∫ x in Set.Ioi q, x ∂μ) := by rw [add_mul]; exact add_le_add le_rfl h1
    _ = μ.real (Set.Iic q) * ∫ x, x ∂μ := by rw [← mul_add, hsplit]

/-- $45^\circ$ equality-line bound: when $\mathrm{cdf}\,\mu\,(\mu.\mathrm{quantile}\,t) = t$ on
$(0, 1)$, $L(t) \le t$ for all $t \in [0, 1]$. -/
theorem lorenzCurve_le_of_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hmean : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hcdf : t ∈ Set.Ioo 0 1 → ProbabilityTheory.cdf μ (μ.quantile t) = t) :
    lorenzCurve μ t ≤ t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [lorenzCurve_def, generalizedLorenzCurve_of_nonpos le_rfl, zero_div]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [lorenzCurve_def, generalizedLorenzCurve_of_one_le le_rfl, div_self hmean.ne']
  exact (lorenzCurve_le_cdf_quantile μ hint hmean ⟨ht0, ht1⟩).trans_eq (hcdf ⟨ht0, ht1⟩)

/-- $45^\circ$ equality-line bound for atomless laws: $L(t) \le t$ for all $t \in [0, 1]$. -/
theorem lorenzCurve_le_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (hmean : 0 < ∫ x, x ∂μ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : lorenzCurve μ t ≤ t :=
  lorenzCurve_le_of_cdf_eq μ hint hmean ht (fun h => Measure.cdf_quantile_of_noAtoms μ h.1 h.2)

/-- Universal $45^\circ$ equality-line bound for the quantile Lorenz integral: for any integrable
probability measure on $\mathbb{R}$ with positive mean (even with atoms) and any $t \in [0, 1]$,
$\mathrm{quantileLorenzCurve}\,\mu\,t / \int x \, d\mu \le t$. -/
theorem quantileLorenzCurve_div_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hmean : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    quantileLorenzCurve μ t / (∫ x, x ∂μ) ≤ t := by
  rw [quantileLorenzCurve_def, div_le_iff₀ hmean]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [Measure.setIntegral_quantile_eq_integral μ, one_mul]
  have hsplit : (∫ u in Set.Ioo 0 t, μ.quantile u) + (∫ u in Set.Ico t 1, μ.quantile u) =
      ∫ x, x ∂μ := by
    rw [← setIntegral_union
      (Set.disjoint_left (s := Set.Ioo 0 t) (t := Set.Ico t 1) |>.mpr fun _ hx1 hx2 =>
        hx1.2.not_ge hx2.1)
      measurableSet_Ico (((Measure.integrableOn_quantile_iff μ).mpr hint).mono_set
        (Set.Ioo_subset_Ioo_right ht1.le))
          (((Measure.integrableOn_quantile_iff μ).mpr hint).mono_set
        (Set.Ico_subset_Ioo_left ht0)),
      Set.Ioo_union_Ico_eq_Ioo ht0 ht1.le, Measure.setIntegral_quantile_eq_integral μ]
  set q := μ.quantile t
  have hle_q : ∫ u in Set.Ioo 0 t, μ.quantile u ≤ t * q := by
    simpa [setIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht0.le,
      max_eq_left ht0.le, smul_eq_mul] using setIntegral_mono_on
      (((Measure.integrableOn_quantile_iff μ).mpr hint).mono_set (Set.Ioo_subset_Ioo_right ht1.le))
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun u (hu : u ∈ Set.Ioo 0 t) =>
        Measure.monotoneOn_quantile μ ⟨hu.1, hu.2.trans ht1⟩ ⟨ht0, ht1⟩ hu.2.le
  have hge_q : (1 - t) * q ≤ ∫ u in Set.Ico t 1, μ.quantile u := by
    simpa [setIntegral_const, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le),
      max_eq_left (sub_nonneg.mpr ht1.le), smul_eq_mul] using setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      (((Measure.integrableOn_quantile_iff μ).mpr hint).mono_set (Set.Ico_subset_Ioo_left ht0))
      measurableSet_Ico fun u (hu : u ∈ Set.Ico t 1) =>
        Measure.monotoneOn_quantile μ ⟨ht0, ht1⟩ ⟨ht0.trans_le hu.1, hu.2⟩ hu.1
  have h1 : (1 - t) * (∫ u in Set.Ioo 0 t, μ.quantile u) ≤
      t * (∫ u in Set.Ico t 1, μ.quantile u) :=
    (mul_le_mul_of_nonneg_left hle_q (sub_nonneg.mpr ht1.le)).trans
      ((by ring : (1 - t) * (t * q) = t * ((1 - t) * q)).trans_le
        (mul_le_mul_of_nonneg_left hge_q ht0.le))
  calc ∫ u in Set.Ioo 0 t, μ.quantile u
      = t * (∫ u in Set.Ioo 0 t, μ.quantile u) +
        (1 - t) * (∫ u in Set.Ioo 0 t, μ.quantile u) := by ring
    _ ≤ t * (∫ u in Set.Ioo 0 t, μ.quantile u) + t * (∫ u in Set.Ico t 1, μ.quantile u) :=
        add_le_add le_rfl h1
    _ = t * ∫ x, x ∂μ := by rw [← mul_add, hsplit]

end PaperLib.MeasureTheory.Measure

/-! ### 2. Empirical Lorenz Estimators and Plug-In Variance Estimators -/

namespace PaperLib.ProbabilityTheory

section EmpiricalLorenz

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- The empirical quantile $\hat{\psi}_t$ of a nonempty finite sample $x : \kappa \to \mathbb{R}$
at level $t \in \mathbb{R}$. -/
def sampleQuantileOfFintype (x : κ → ℝ) (t : ℝ) : ℝ :=
  (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sampleQuantileOfFintype`. -/
lemma sampleQuantileOfFintype_def (x : κ → ℝ) (t : ℝ) : sampleQuantileOfFintype x t =
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile t := by rfl

/-- The empirical generalized Lorenz curve $\hat{\theta}(t)$ of a nonempty finite sample
$x : \kappa \to \mathbb{R}$. -/
def empiricalGeneralizedLorenz (x : κ → ℝ) (t : ℝ) : ℝ :=
  PaperLib.MeasureTheory.Measure.generalizedLorenzCurve
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.empiricalGeneralizedLorenz`. -/
lemma empiricalGeneralizedLorenz_def (x : κ → ℝ) (t : ℝ) : empiricalGeneralizedLorenz x t =
    PaperLib.MeasureTheory.Measure.generalizedLorenzCurve
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t := by
  rfl

/-- The empirical normalized Lorenz curve $\hat{L}(t)$ of a nonempty finite sample
$x : \kappa \to \mathbb{R}$. -/
def empiricalLorenz (x : κ → ℝ) (t : ℝ) : ℝ :=
  PaperLib.MeasureTheory.Measure.lorenzCurve
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.empiricalLorenz`. -/
lemma empiricalLorenz_def (x : κ → ℝ) (t : ℝ) : empiricalLorenz x t =
    PaperLib.MeasureTheory.Measure.lorenzCurve
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t := by rfl

/-- At interior levels $t \in (0, 1)$, the empirical generalized Lorenz curve evaluates to the
truncated sample mean $|\kappa|^{-1} \sum_i x_i \mathbf{1}_{(-\infty, \hat{\psi}_t]}(x_i)$. -/
@[simp, grind =]
lemma empiricalGeneralizedLorenz_of_mem_Ioo (x : κ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    empiricalGeneralizedLorenz x t = ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
      ∑ i, (Set.Iic (sampleQuantileOfFintype x t)).indicator (fun y => y) (x i) := by
  rw [empiricalGeneralizedLorenz_def,
    PaperLib.MeasureTheory.Measure.generalizedLorenzCurve_eq_integral_indicator ht,
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (f := fun y : ℝ =>
        (Set.Iic ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile
          t)).indicator (fun z => z) y)
      (measurable_id.indicator measurableSet_Iic).stronglyMeasurable, smul_eq_mul]; rfl

private lemma sampleQuantile_eq_sup' (x : κ → ℝ) :
    sampleQuantileOfFintype x 1 = Finset.univ.sup' Finset.univ_nonempty x := by
  classical
  let μ : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcdf_M : 1 ≤ cdf μ M := by
    change 1 ≤ empiricalCdfOfFintype x M; rw [empiricalCdfOfFintype_apply]
    have h1 : ∀ i : κ, (Set.Iic M).indicator (1 : ℝ → ℝ) (x i) = 1 := fun i =>
      Set.indicator_of_mem (Finset.le_sup' x (Finset.mem_univ i)) _
    rw [show (∑ i : κ, (Set.Iic M).indicator (1 : ℝ → ℝ) (x i)) = (Fintype.card κ : ℕ) by
      simp [h1], inv_mul_cancel₀ hcard]
  have hleast : IsLeast {y : ℝ | 1 ≤ cdf μ y} M := by
    refine ⟨hcdf_M, fun y hy => ?_⟩; by_contra hlt; push Not at hlt
    obtain ⟨i₀, _, hi₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hlt
    have hy' : 1 ≤ empiricalCdfOfFintype x y := hy; rw [empiricalCdfOfFintype_apply] at hy'
    have hsum_le : (∑ i : κ, (Set.Iic y).indicator (1 : ℝ → ℝ) (x i)) ≤
        ((Fintype.card κ : ℕ) : ℝ) - 1 := by
      calc (∑ i : κ, (Set.Iic y).indicator (1 : ℝ → ℝ) (x i))
          = (Set.Iic y).indicator (1 : ℝ → ℝ) (x i₀) +
            ∑ i ∈ Finset.univ.erase i₀, (Set.Iic y).indicator (1 : ℝ → ℝ) (x i) :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
        _ ≤ 0 + ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := add_le_add
            (Set.indicator_of_notMem (not_le.mpr hi₀) _).le
            (Finset.sum_le_sum fun i _ => by by_cases hi : x i ≤ y <;> simp [hi])
        _ = ((Fintype.card κ : ℕ) : ℝ) - 1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
    have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℕ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    rw [mul_sub, inv_mul_cancel₀ hcard, mul_one] at hmul; linarith [inv_pos.mpr hcard_pos]
  rw [sampleQuantileOfFintype_def, Measure.quantile_def]; exact hleast.csInf_eq

/-- For every fixed threshold $t \in \mathbb{R}$, the empirical quantile $x \mapsto \hat{\psi}_t(x)$
is Borel measurable on $\mathbb{R}^\kappa$. -/
theorem measurable_sampleQuantileOfFintype (t : ℝ) :
    Measurable (fun x : κ → ℝ => sampleQuantileOfFintype x t) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [show (fun x : κ → ℝ => sampleQuantileOfFintype x t) = fun _ => 0 from funext fun x =>
      Measure.quantile_of_nonpos (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ht0]
    exact measurable_const
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · exact Measure.measurable_quantile_probabilityMeasure.comp
      ((TauCeti.Probability.measurable_empiricalMeasureOfFintype (κ := κ) (α := ℝ)).prodMk
        (measurable_const : Measurable (fun _ : κ → ℝ => (⟨t, ht0, ht1⟩ : Set.Ioo (0 : ℝ) 1))))
  · simp_rw [sampleQuantile_eq_sup']; refine measurable_of_Iic fun c => ?_
    rw [show (fun x : κ → ℝ => Finset.univ.sup' Finset.univ_nonempty x) ⁻¹' Set.Iic c =
        ⋂ i : κ, (fun x : κ → ℝ => x i) ⁻¹' Set.Iic c by ext x; simp [Finset.sup'_le_iff]]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Iic
  · rw [show (fun x : κ → ℝ => sampleQuantileOfFintype x t) = fun _ => 0 from funext fun x =>
      Measure.quantile_of_one_lt (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ht1]
    exact measurable_const

private lemma integrable_id_empiricalMeasureOfFintype (x : κ → ℝ) :
    Integrable id (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, integrable_finsetSum_measure]
  intro i _; exact (integrable_dirac (by simp)).smul_measure (by simp)

private lemma integral_id_empiricalMeasureOfFintype (x : κ → ℝ) :
    ∫ y, y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, x i := by
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (f := fun y : ℝ => y)
    stronglyMeasurable_id, smul_eq_mul]

/-- For every fixed threshold $t \in \mathbb{R}$, the empirical generalized Lorenz ordinate
$x \mapsto \hat{\theta}_t(x)$ is Borel measurable on $\mathbb{R}^\kappa$. -/
theorem measurable_empiricalGeneralizedLorenz (t : ℝ) :
    Measurable (fun x : κ → ℝ => empiricalGeneralizedLorenz x t) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [show (fun x : κ → ℝ => empiricalGeneralizedLorenz x t) = fun _ => 0 from
      funext fun x => PaperLib.MeasureTheory.Measure.generalizedLorenzCurve_of_nonpos ht0]
    exact measurable_const
  rcases lt_or_ge t 1 with ht1 | ht1
  · simp_rw [empiricalGeneralizedLorenz_of_mem_Ioo _ ⟨ht0, ht1⟩]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_pi_apply i).indicator
        (measurableSet_le (measurable_pi_apply i) (measurable_sampleQuantileOfFintype t)))
  · rw [show (fun x : κ → ℝ => empiricalGeneralizedLorenz x t) =
        fun x : κ → ℝ => ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, x i by
      ext x
      rw [empiricalGeneralizedLorenz_def,
        PaperLib.MeasureTheory.Measure.generalizedLorenzCurve_of_one_le ht1,
        integral_id_empiricalMeasureOfFintype]]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)

/-- For every fixed threshold $t \in \mathbb{R}$, the empirical normalized Lorenz ordinate
$x \mapsto \hat{L}_t(x)$ is Borel measurable on $\mathbb{R}^\kappa$. -/
theorem measurable_empiricalLorenz (t : ℝ) : Measurable (fun x : κ → ℝ => empiricalLorenz x t) := by
  rw [show (fun x : κ → ℝ => empiricalLorenz x t) = fun x : κ → ℝ =>
      empiricalGeneralizedLorenz x t / (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, x i) by
    ext x; rw [empiricalLorenz_def, PaperLib.MeasureTheory.Measure.lorenzCurve_def,
      empiricalGeneralizedLorenz_def, integral_id_empiricalMeasureOfFintype]]
  exact (measurable_empiricalGeneralizedLorenz t).div
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i))

/-- Empirical $45^\circ$ equality-line bound: when $\sum_i x_i > 0$ and $t \in (0, 1)$,
$\hat{L}(t) \le \hat{F}_x(\hat{\psi}_t)$. -/
theorem empiricalLorenz_le_empiricalCdf {x : κ → ℝ} (hsum : 0 < ∑ i, x i) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    empiricalLorenz x t ≤ empiricalCdfOfFintype x (sampleQuantileOfFintype x t) :=
  PaperLib.MeasureTheory.Measure.lorenzCurve_le_cdf_quantile _
    (integrable_id_empiricalMeasureOfFintype x)
    (by rw [integral_id_empiricalMeasureOfFintype]
        exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hsum) ht

/-- Plug-in empirical variance estimator $\hat{\sigma}_p^2$ of the truncated observations
$x_i \mathbf{1}_{(-\infty, \hat{\psi}_t]}(x_i)$. -/
def empiricalTruncatedVar (x : κ → ℝ) (t : ℝ) : ℝ :=
  let q := sampleQuantileOfFintype x t
  let m := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Set.Iic q).indicator (fun y => y) (x i)
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((Set.Iic q).indicator (fun y => y) (x i) - m) ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.empiricalTruncatedVar`. -/
lemma empiricalTruncatedVar_def (x : κ → ℝ) (t : ℝ) : empiricalTruncatedVar x t =
    let q := sampleQuantileOfFintype x t
    let m := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Set.Iic q).indicator (fun y => y) (x i)
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((Set.Iic q).indicator (fun y => y) (x i) - m) ^ 2 := by
  rfl

/-- Plug-in empirical variance estimator $\hat{\sigma}_v^2$ of the excess truncated observations
$(x_i - \hat{\psi}_t) \mathbf{1}_{(-\infty, \hat{\psi}_t]}(x_i)$. -/
def empiricalExcessTruncatedVar (x : κ → ℝ) (t : ℝ) : ℝ :=
  let q := sampleQuantileOfFintype x t
  let u := fun y => (Set.Iic q).indicator (fun z => z - q) y
  let m := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, u (x i)
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (u (x i) - m) ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.empiricalExcessTruncatedVar`. -/
lemma empiricalExcessTruncatedVar_def (x : κ → ℝ) (t : ℝ) : empiricalExcessTruncatedVar x t =
    let q := sampleQuantileOfFintype x t
    let u := fun y => (Set.Iic q).indicator (fun z => z - q) y
    let m := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, u (x i)
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (u (x i) - m) ^ 2 := by rfl

end EmpiricalLorenz

/-! ### 3. Yang–Qin–Belinga-Hall Truncated-Mean Bahadur–Quantile Asymptotics -/

section BahadurHelpers

private lemma tendsto_inv_sqrt_nat_succ :
    Tendsto (fun n : ℕ => (√((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

private lemma finite_sample_variance_eq_sub {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ) :
    let m := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, z i
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (z i - m) ^ 2 =
      (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, z i ^ 2) - m ^ 2 := by
  intro m; have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : ∑ i : κ, z i = ((Fintype.card κ : ℕ) : ℝ) * m := by
    dsimp only [m]; rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  rw [show ∑ i : κ, (z i - m) ^ 2 = (∑ i : κ, z i ^ 2) - ((Fintype.card κ : ℕ) : ℝ) * m ^ 2 by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]; ring,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

private lemma exists_radius_cdf_linear_lower_bound {μ : Measure ℝ} {ψ₀ f₀ : ℝ}
    (hderiv : HasDerivAt (cdf μ) f₀ ψ₀) (hf₀ : 0 < f₀) :
    ∃ r > 0, ∀ h, 0 < h → h < r →
      (f₀ / 2) * h < cdf μ (ψ₀ + h) - cdf μ ψ₀ ∧ (f₀ / 2) * h < cdf μ ψ₀ - cdf μ (ψ₀ - h) := by
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hderiv.eventually (Ioi_mem_nhds (half_lt_self hf₀))))
  refine ⟨r, hr_pos, fun h hh0 hhr => ⟨?_, ?_⟩⟩
  · have hsl := hr (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0])
      (Set.mem_compl_singleton_iff.mpr (by linarith))
    rwa [slope_def_field, add_sub_cancel_left, lt_div_iff₀ hh0] at hsl
  · have hsl := hr (by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh0])
      (Set.mem_compl_singleton_iff.mpr (by linarith))
    rw [slope_def_field, show ψ₀ - h - ψ₀ = -h by ring, div_neg, lt_neg, div_lt_iff₀ hh0] at hsl
    linarith

private lemma memLp_indicator_Iic_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hY2 : MemLp Y 2 P) (q : ℝ) :
    MemLp ((Set.Iic q).indicator (fun y => y) ∘ Y) 2 P :=
  hY2.mono ((measurable_id.indicator measurableSet_Iic).comp_aemeasurable hY).aestronglyMeasurable
    (ae_of_all P fun ω => norm_indicator_le_norm_self (fun y => y) (Y ω))

private lemma memLp_indicator_Iic_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hY2 : MemLp Y 2 P) (q : ℝ) :
    MemLp ((Set.Iic q).indicator (fun y => y - q) ∘ Y) 2 P :=
  (hY2.sub (memLp_const q)).mono (((measurable_id.sub measurable_const).indicator
    measurableSet_Iic).comp_aemeasurable hY).aestronglyMeasurable
    (ae_of_all P fun ω => norm_indicator_le_norm_self (fun y => y - q) (Y ω))

private lemma aemeasurable_What_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) (t₀ θ₀ : ℝ) :
    AEMeasurable (fun ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1),
      ((Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
        (fun y => y) (X i ω) - θ₀)) P :=
  (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    ((measurable_pi_apply i).indicator
      (measurableSet_le (measurable_pi_apply i) (measurable_sampleQuantileOfFintype t₀))).sub
      measurable_const)).comp_aemeasurable (AEMeasurable.of_eval fun j => hX j)

private lemma ae_distinct_on_Ioo_of_continuousOn_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {a b : ℝ} (hcont : ∀ x ∈ Set.Ioo a b, ContinuousAt (cdf (P.map (X 0))) x) :
    ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → X i ω ∈ Set.Ioo a b → X i ω ≠ X j ω := by
  let μ := P.map (X 0); rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j; · subst hij; exact Eventually.of_forall fun _ h => absurd rfl h
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioo a b ∧ p.1 = p.2}
  have hS : MeasurableSet S := (measurableSet_Ioo.preimage measurable_fst).inter
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hzero : P ((fun ω => (X i ω, X j ω)) ⁻¹' S) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable
      ((hident i).aemeasurable_fst.prodMk (hident j).aemeasurable_fst) hS,
      (hindep.indepFun hij).map_prod_eq_prod_map_map
        (hident i).aemeasurable_fst (hident j).aemeasurable_fst,
      (hident i).map_eq, (hident j).map_eq, Measure.prod_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
    simp only [Pi.zero_apply]; by_cases hx : x ∈ Set.Ioo a b
    · rw [show Prod.mk x ⁻¹' S = {x} by
          rcases hx with ⟨hxa, hxb⟩; ext y; simp [S, hxa, hxb, eq_comm],
        (Measure.continuousAt_cdf_iff μ x).mp (hcont x hx)]
    · rw [show Prod.mk x ⁻¹' S = ∅ by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun h1 _ => hx h1, measure_empty]
  have hae : ∀ᵐ ω ∂P, (X i ω, X j ω) ∉ S := by
    rw [ae_iff]; convert hzero using 2; ext ω; simp [S, and_assoc]
  filter_upwards [hae] with ω hω _ hx hEq; exact hω ⟨hx, hEq⟩

private lemma empiricalCdf_sampleQuantile_bounds {n : ℕ} {x : Fin (n + 1) → ℝ}
    {t₀ ψ₀ δ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) (hq : |sampleQuantileOfFintype x t₀ - ψ₀| < δ)
    (hdist : ∀ i j : Fin (n + 1), i ≠ j → x i ∈ Set.Ioo (ψ₀ - δ) (ψ₀ + δ) → x i ≠ x j) :
    0 ≤ √((n + 1 : ℕ) : ℝ) * (empiricalCdfOfFintype x (sampleQuantileOfFintype x t₀) - t₀) ∧
      √((n + 1 : ℕ) : ℝ) * (empiricalCdfOfFintype x (sampleQuantileOfFintype x t₀) - t₀) ≤
        (√((n + 1 : ℕ) : ℝ))⁻¹ := by
  classical
  let Phat : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
  set q := sampleQuantileOfFintype x t₀
  have hq_ioo : q ∈ Set.Ioo (ψ₀ - δ) (ψ₀ + δ) := by
    rw [abs_sub_lt_iff] at hq; exact ⟨by linarith, by linarith⟩
  have hae_mem : ∀ᵐ y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ),
      y ∈ Finset.univ.image x := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
    exact fun i _ => Measure.ae_smul_measure (by simp) _
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Measure.quantile_mem_finset Phat hae_mem ht₀)
  have huniq : ∀ j : Fin (n + 1), x j = q ↔ j = i₀ := fun j =>
    ⟨fun hj => by by_contra hji; exact hdist j i₀ hji (hj.symm ▸ hq_ioo) (hj.trans hi₀.symm),
      fun h => h ▸ hi₀⟩
  have hsplit : Phat.real (Set.Iic q) = Phat.real (Set.Iio q) + Phat.real {q} := by
    rw [← Set.Iio_union_right, measureReal_union (Set.disjoint_left.mpr fun _ hx h => lt_irrefl _
      (Set.mem_singleton_iff.mp h ▸ hx)) (measurableSet_singleton q)]
  have hsing : Phat.real {q} = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hq_eq : Phat.quantile t₀ = q := rfl
    have hsum : (∑ j : Fin (n + 1), ({q} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x j)) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [Set.indicator, hi₀, hq_eq]
      · intro j _ hji; simp [Set.indicator, show x j ≠ q from fun h => hji ((huniq j).mp h)]
      · simp
    rw [measureReal_def, ← lintegral_indicator_one (measurableSet_singleton q)]
    change (∫⁻ y, ({q} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) y
      ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal = _
    rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype
      (f := ({q} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞))
      (measurable_const.indicator (measurableSet_singleton q)), Fintype.card_fin, hsum, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hge : empiricalCdfOfFintype x q ≤ t₀ + ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hq_iio : Phat.real (Set.Iio q) ≤ t₀ := Measure.measureReal_Iio_quantile_le Phat ht₀.1
    rw [empiricalCdfOfFintype_def, cdf_eq_real, hsplit, hsing]; linarith
  have hN_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsqrt_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_pos
  refine ⟨mul_nonneg hsqrt_pos.le (sub_nonneg.mpr (Measure.le_cdf_quantile Phat ht₀.2)), ?_⟩
  calc √((n + 1 : ℕ) : ℝ) * (empiricalCdfOfFintype x q - t₀)
      ≤ √((n + 1 : ℕ) : ℝ) * (√((n + 1 : ℕ) : ℝ) * √((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Real.mul_self_sqrt hN_pos.le]
        exact mul_le_mul_of_nonneg_left (by linarith) hsqrt_pos.le
    _ = (√((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]

private lemma abs_indicator_Iic_sub_le (x q ψ₀ δ : ℝ) (hq : |q - ψ₀| ≤ δ) :
    |(Set.Iic q).indicator (1 : ℝ → ℝ) x - (Set.Iic ψ₀).indicator (1 : ℝ → ℝ) x| ≤
      (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator (1 : ℝ → ℝ) x := by
  obtain ⟨hq1, hq2⟩ := abs_sub_le_iff.mp hq
  by_cases hx1 : x ≤ q <;> by_cases hx2 : x ≤ ψ₀ <;>
    by_cases hx3 : ψ₀ - δ < x <;> by_cases hx4 : x ≤ ψ₀ + δ
  all_goals simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc, Pi.one_apply,
    hx1, hx2, hx3, hx4, and_self, and_true, and_false, ↓reduceIte, sub_self, abs_zero, zero_sub,
    sub_zero, abs_neg, abs_one]; first | exact le_rfl | exact zero_le_one | linarith

private lemma abs_sub_mul_indicator_Iic_sub_le (x q ψ₀ h : ℝ) (hq : |q - ψ₀| ≤ h) :
    |(x - ψ₀) * ((Set.Iic q).indicator (1 : ℝ → ℝ) x -
        (Set.Iic ψ₀).indicator (1 : ℝ → ℝ) x)| ≤
      h * (Set.Ioc (ψ₀ - h) (ψ₀ + h)).indicator (1 : ℝ → ℝ) x := by
  have hh : 0 ≤ h := (abs_nonneg _).trans hq; obtain ⟨hq1, hq2⟩ := abs_sub_le_iff.mp hq
  by_cases hx1 : x ≤ q <;> by_cases hx2 : x ≤ ψ₀ <;>
    by_cases hx3 : ψ₀ - h < x <;> by_cases hx4 : x ≤ ψ₀ + h
  all_goals
    simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc, Pi.one_apply, hx1, hx2, hx3, hx4,
      and_self, and_true, and_false, ↓reduceIte, sub_self, mul_zero, abs_zero, mul_one,
      zero_sub, sub_zero]
    first | exact le_rfl | exact hh | exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_indicator_mul_sub_le (x q ψ₀ δ : ℝ) (hq : |q - ψ₀| ≤ δ) :
    |(Set.Iic q).indicator (fun y => y) x - (Set.Iic ψ₀).indicator (fun y => y) x| ≤
      |x| * (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator (1 : ℝ → ℝ) x := by
  rw [show (Set.Iic q).indicator (fun y => y) x - (Set.Iic ψ₀).indicator (fun y => y) x =
      x * ((Set.Iic q).indicator (1 : ℝ → ℝ) x - (Set.Iic ψ₀).indicator (1 : ℝ → ℝ) x) by
    by_cases h1 : x ≤ q <;> by_cases h2 : x ≤ ψ₀ <;> simp [h1, h2], abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_indicator_Iic_sub_le x q ψ₀ δ hq) (abs_nonneg x)

private lemma abs_indicator_mul_sq_sub_le (x q ψ₀ δ : ℝ) (hq : |q - ψ₀| ≤ δ) :
    |((Set.Iic q).indicator (fun y => y) x) ^ 2 -
        ((Set.Iic ψ₀).indicator (fun y => y) x) ^ 2| ≤
      x ^ 2 * (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator (1 : ℝ → ℝ) x := by
  rw [show ((Set.Iic q).indicator (fun y => y) x) ^ 2 -
      ((Set.Iic ψ₀).indicator (fun y => y) x) ^ 2 =
      x ^ 2 * ((Set.Iic q).indicator (1 : ℝ → ℝ) x - (Set.Iic ψ₀).indicator (1 : ℝ → ℝ) x) by
    by_cases h1 : x ≤ q <;> by_cases h2 : x ≤ ψ₀ <;> simp [h1, h2],
    abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_left (abs_indicator_Iic_sub_le x q ψ₀ δ hq) (sq_nonneg x)

private lemma excess_indicator_eq_min (x y : ℝ) :
    (Set.Iic y).indicator (fun z => z - y) x = min (x - y) 0 := by
  by_cases h : x ≤ y
  · rw [Set.indicator_of_mem h, min_eq_left (sub_nonpos.mpr h)]
  · rw [Set.indicator_of_notMem h, min_eq_right (sub_nonneg.mpr (not_le.mp h).le)]

private lemma abs_excess_indicator_sub_le (x y₁ y₂ : ℝ) :
    |(Set.Iic y₁).indicator (fun z => z - y₁) x -
        (Set.Iic y₂).indicator (fun z => z - y₂) x| ≤ |y₁ - y₂| := by
  rw [excess_indicator_eq_min, excess_indicator_eq_min]
  have hb : -(y₁ - y₂) ≤ |y₁ - y₂| ∧ y₁ - y₂ ≤ |y₁ - y₂| :=
    ⟨neg_le_abs (y₁ - y₂), le_abs_self (y₁ - y₂)⟩
  rcases le_total (x - y₁) 0 with h1 | h1 <;> rcases le_total (x - y₂) 0 with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2, abs_le]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · rw [min_eq_left h1, min_eq_right h2, sub_zero, abs_of_nonpos h1]; linarith [hb.1, hb.2]
  · rw [min_eq_right h1, min_eq_left h2, zero_sub, abs_neg, abs_of_nonpos h2]; linarith [hb.1, hb.2]
  · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _

private lemma tendsto_integral_indicator_Ioc_zero {μ : Measure ℝ}
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hg_int : Integrable g μ)
    {ψ₀ : ℝ} (hnull : μ {ψ₀} = 0) :
    Tendsto (fun δ : ℝ => ∫ y, (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator g y ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hae : ∀ᵐ y ∂μ, y ≠ ψ₀ := by rw [ae_iff]; convert hnull using 2; ext y; simp
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun δ : ℝ => (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator g y)
      (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hae] with y hy; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hy))] with δ hδ
    exact (Set.indicator_of_notMem (fun hmem =>
      hδ.2.not_ge (abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)) g).symm
  simpa using tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun δ => (hg_meas.indicator measurableSet_Ioc).aestronglyMeasurable)
    (Eventually.of_forall fun δ => Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun z _ => hg_nn z) y)]
      by_cases h : y ∈ Set.Ioc (ψ₀ - δ) (ψ₀ + δ) <;> simp [h, hg_nn y]) hg_int hlim

private lemma measureReal_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω)
    {c : ℝ} (hc : 0 < c) : P.real {ω | c ≤ f ω} ≤ (∫ ω, f ω ∂P) / c := by
  rw [le_div_iff₀ hc, mul_comm]
  have hmeas : NullMeasurableSet {ω | c ≤ f ω} P :=
    nullMeasurableSet_le aemeasurable_const hf.aemeasurable
  exact (by rw [integral_indicator₀ hmeas, setIntegral_const, smul_eq_mul, mul_comm] :
      c * P.real {ω | c ≤ f ω} = ∫ ω, {ω | c ≤ f ω}.indicator (fun _ => c) ω ∂P).trans_le
    (integral_mono ((integrable_const c).indicator₀ hmeas) hf
      fun ω => by by_cases hω : c ≤ f ω <;> simp [hω, hf_nn ω])

private lemma prob_abs_empiricalCdf_sub_cdf_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X' : Fin (n + 1) → Ω → ℝ}
    (hX'_meas : ∀ j, Measurable (X' j)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX'_map : ∀ j, P.map (X' j) = μ) (hX'_indep : Pairwise fun i j => IndepFun (X' i) (X' j) P)
    (y : ℝ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |empiricalCdfOfFintype (fun j => X' j ω) y - cdf μ y|} ≤
      (1 / (4 * ((n + 1 : ℕ) : ℝ))) / c ^ 2 := by
  let F : Ω → ℝ := fun ω => (empiricalCdfOfFintype (fun j => X' j ω) y - cdf μ y) ^ 2
  have hF_int : Integrable F P := Integrable.of_bound
    (((measurable_empiricalCdfOfFintype_apply y).comp
      (Measurable.of_eval hX'_meas)).sub measurable_const |>.pow_const 2).aestronglyMeasurable 1
    (ae_of_all P fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 := empiricalCdfOfFintype_nonneg (fun j => X' j ω) y
      have h2 := empiricalCdfOfFintype_le_one (fun j => X' j ω) y
      have h3 := cdf_nonneg μ y; have h4 := cdf_le_one μ y
      exact pow_le_one₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩))
  have hmse := integral_sq_empiricalCdfOfFintype_sub_cdf_le hX'_meas hX'_map hX'_indep y
  rw [Fintype.card_fin] at hmse
  exact (measureReal_mono (fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact sq_le_sq.mpr (by rwa [abs_of_pos hc]))
    (measure_ne_top P _)).trans ((measureReal_ge_le_integral_div hF_int
      (fun _ => sq_nonneg _) (sq_pos_of_pos hc)).trans
      (div_le_div_of_nonneg_right hmse (sq_nonneg c)))

private def TendstoInProbConst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ |f n ω - c|}) atTop (𝓝 0)

private lemma tendstoInProbConst_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 c)) :
    TendstoInProbConst P f c := fun ε hε => by
  simpa only [Real.dist_eq] using
    (tendstoInMeasure_iff_measureReal_dist.mp (tendstoInMeasure_of_tendsto_ae hf hae)) ε hε

private lemma tendstoInProbConst_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} (hbound : ∀ n ω, |f n ω| ≤ g n ω)
    (hg : TendstoInProbConst P g 0) : TendstoInProbConst P f 0 := fun ε hε =>
  squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono (fun ω hω => by
    simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
    exact (hω.trans (hbound n ω)).trans (le_abs_self _)) (measure_ne_top P _)) (hg ε hε)

private lemma tendstoInProbConst_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInProbConst P f a) (hg : TendstoInProbConst P g b) :
    TendstoInProbConst P (fun n ω => f n ω + g n ω) (a + b) := fun ε hε => by
  have hsub : ∀ n, {ω | ε ≤ |(f n ω + g n ω) - (a + b)|} ⊆
      {ω | ε / 2 ≤ |f n ω - a|} ∪ {ω | ε / 2 ≤ |g n ω - b|} := fun n ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
    linarith [show |(f n ω + g n ω) - (a + b)| ≤ |f n ω - a| + |g n ω - b| by
      simpa only [add_sub_add_comm] using abs_add_le (f n ω - a) (g n ω - b)]
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (measureReal_mono (hsub n) (measure_ne_top P _)).trans (measureReal_union_le _ _))
    (by simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))

private lemma tendstoInProbConst_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {a : ℝ} (k : ℝ) (hf : TendstoInProbConst P f a) :
    TendstoInProbConst P (fun n ω => k * f n ω) (k * a) := fun ε hε => by
  rcases eq_or_ne k 0 with rfl | hk; · simp [not_le_of_gt hε]
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  refine (hf (ε / |k|) (div_pos hε hk_pos)).congr fun n => ?_; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, div_le_iff₀ hk_pos]; rw [← mul_sub, abs_mul, mul_comm]

private lemma tendstoInProbConst_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInProbConst P f a) (hg : TendstoInProbConst P g b) :
    TendstoInProbConst P (fun n ω => f n ω - g n ω) (a - b) := by
  simpa only [sub_eq_add_neg, neg_mul, one_mul] using
    tendstoInProbConst_add hf (tendstoInProbConst_const_mul (-1) hg)

private lemma tendstoInProbConst_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {a : ℝ} (hf : TendstoInProbConst P f a) :
    TendstoInProbConst P (fun n ω => (f n ω) ^ 2) (a ^ 2) := fun ε hε => by
  let M : ℝ := 1 + 2 * |a|; have hM : 0 < M := by positivity
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono (fun ω hω => ?_) (measure_ne_top P _))
    (hf (min 1 (ε / M)) (lt_min zero_lt_one (div_pos hε hM)))
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hfac : |f n ω + a| ≤ M := by
    rw [show f n ω + a = (f n ω - a) + 2 * a by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith [hlt.trans_le (min_le_left _ _)])
  exact hω.not_gt (by
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul_of_nonneg_right hfac (abs_nonneg (f n ω - a))).trans_lt
      ((mul_lt_mul_of_pos_left (hlt.trans_le (min_le_right _ _)) hM).trans_eq
        (mul_div_cancel₀ ε hM.ne')))

private lemma tendstoInProbConst_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} {b : ℝ}
    (hf : TendstoInProbConst P f 0) (hg : TendstoInProbConst P g b) :
    TendstoInProbConst P (fun n ω => f n ω * g n ω) 0 := fun ε hε => by
  let M : ℝ := |b| + 1; have hM : 0 < M := by positivity
  have hsub : ∀ n, {ω | ε ≤ |f n ω * g n ω - 0|} ⊆
      {ω | ε / M ≤ |f n ω - 0|} ∪ {ω | 1 ≤ |g n ω - b|} := fun n ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero] at hω ⊢; by_contra! hnot
    have hg_le : |g n ω| ≤ M := by
      rw [show g n ω = (g n ω - b) + b by ring]; linarith [abs_add_le (g n ω - b) b]
    exact hω.not_gt ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hg_le (abs_nonneg _))
      |>.trans_lt ((mul_lt_mul_of_pos_right hnot.1 hM).trans_eq (div_mul_cancel₀ ε hM.ne')))
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (measureReal_mono (hsub n) (measure_ne_top P _)).trans (measureReal_union_le _ _))
    (by simpa using (hf (ε / M) (div_pos hε hM)).add (hg 1 zero_lt_one))

private def avgFinSucc {Ω : Type*} (n : ℕ) (f : Ω → Fin (n + 1) → ℝ) (ω : Ω) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), f ω i

private lemma tendstoInProbConst_avgFinSucc_sub_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u v b : (n : ℕ) → Ω → Fin (n + 1) → ℝ}
    (hle : ∀ n ω i, |u n ω i - v n ω i| ≤ b n ω i)
    (hb : TendstoInProbConst P (fun n => avgFinSucc n (b n)) 0) :
    TendstoInProbConst P (fun n ω => avgFinSucc n (u n) ω - avgFinSucc n (v n) ω) 0 :=
  tendstoInProbConst_of_abs_le (fun n ω => by
    dsimp only [avgFinSucc]; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hle n ω i)) (inv_nonneg.mpr (Nat.cast_nonneg _))) hb

private lemma tendstoInProbConst_sampleVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {g : ℝ → ℝ} (hmem : MemLp (g ∘ Y) 2 P)
    {z : (n : ℕ) → Ω → Fin (n + 1) → ℝ}
    (hm1 : TendstoInProbConst P (fun n => avgFinSucc n (z n)) (∫ ω, g (Y ω) ∂P))
    (hm2 : TendstoInProbConst P (fun n => avgFinSucc n (fun ω i => (z n ω i) ^ 2))
      (∫ ω, (g (Y ω)) ^ 2 ∂P)) :
    TendstoInProbConst P (fun n ω => let m := avgFinSucc n (z n) ω
      avgFinSucc n (fun ω i => (z n ω i - m) ^ 2) ω) Var[g ∘ Y; P] := by
  intro ε hε
  refine ((tendstoInProbConst_sub hm2 (tendstoInProbConst_sq hm1)) ε hε).congr fun n => ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; rw [variance_eq_sub hmem]
  have hvar := finite_sample_variance_eq_sub (z n ω)
  dsimp only [avgFinSucc] at hvar ⊢; simp only [Fintype.card_fin] at hvar; rw [hvar]; rfl

private lemma strong_law_ae_fin_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω => g (X 0 ω)) P) :
    TendstoInProbConst P (fun n => avgFinSucc n (fun ω i => g (X i ω)))
      (∫ ω, g (X 0 ω) ∂P) :=
  tendstoInProbConst_of_ae_tendsto (fun n =>
    ((measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin (n + 1)))
      fun i _ => hg_meas.comp (measurable_pi_apply i))).comp_aemeasurable
      (AEMeasurable.of_eval fun j => (hident j).aemeasurable_fst)).aestronglyMeasurable)
    (by filter_upwards [strong_law_ae (fun i => g ∘ X i) hg_int
          (fun i j hij => (hindep.indepFun hij).comp hg_meas hg_meas)
          fun i => (hident i).comp hg_meas] with ω hω
        refine (hω.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)
        simp only [Function.comp_apply, smul_eq_mul, avgFinSucc]
        rw [← Fin.sum_univ_eq_sum_range (fun k => g (X k ω))])

private lemma tendstoInProbConst_avg_indicator_diff_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {t₀ ψ₀ : ℝ} (hnull_ψ₀ : (P.map (X 0)) {ψ₀} = 0)
    (hq_prob : TendstoInProbConst P
      (fun n ω => sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀) ψ₀)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun ω => g (X 0 ω)) P)
    (hbound : ∀ x q δ : ℝ, |q - ψ₀| ≤ δ →
      |f x q - f x ψ₀| ≤ g x * (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator (1 : ℝ → ℝ) x) :
    TendstoInProbConst P (fun n ω =>
      avgFinSucc n (fun ω i =>
        f (X i ω) (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)) ω -
      avgFinSucc n (fun ω i => f (X i ω) ψ₀) ω) 0 := by
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  let q : (n : ℕ) → Ω → ℝ := fun n ω => sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀
  intro ε hε; rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨b, hb0, hbs⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp ((tendsto_integral_indicator_Ioc_zero
    hg_meas hg_nn ((integrable_map_measure hg_meas.aestronglyMeasurable hX0).mpr hg_int)
    hnull_ψ₀).eventually (gt_mem_nhds (half_pos hε)))
  let δ : ℝ := b / 2; have hδ_pos : 0 < δ := half_pos hb0
  let g_δ : ℝ → ℝ := fun y => g y * (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator (1 : ℝ → ℝ) y
  have hg_δ_meas : Measurable g_δ := hg_meas.mul (measurable_const.indicator measurableSet_Ioc)
  have hg_δ_int : Integrable (fun ω => g_δ (X 0 ω)) P :=
    hg_int.mono' (hg_δ_meas.comp_aemeasurable hX0).aestronglyMeasurable (ae_of_all P fun ω => by
      simp only [Real.norm_eq_abs, g_δ, abs_mul, abs_of_nonneg (hg_nn _)]
      by_cases h : X 0 ω ∈ Set.Ioc (ψ₀ - δ) (ψ₀ + δ) <;> simp [h, hg_nn _])
  have hint_lt : ∫ ω, g_δ (X 0 ω) ∂P < ε / 2 := by
    have hcongr : g_δ = (Set.Ioc (ψ₀ - δ) (ψ₀ + δ)).indicator g := funext fun y => by
      by_cases h : y ∈ Set.Ioc (ψ₀ - δ) (ψ₀ + δ) <;> simp [g_δ, h]
    rw [← integral_map hX0 hg_δ_meas.aestronglyMeasurable, hcongr]
    exact hbs ⟨hδ_pos, half_lt_self hb0⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hq_prob δ hδ_pos).eventually (gt_mem_nhds (half_pos hη)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (((strong_law_ae_fin_succ hindep hident hg_δ_meas hg_δ_int)
      (ε / 2 - ∫ ω, g_δ (X 0 ω) ∂P) (by linarith)).eventually (gt_mem_nhds (half_pos hη)))
  dsimp only at hN₁ hN₂; refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add (hN₁ n ((le_max_left _ _).trans hn))
      (hN₂ n ((le_max_right _ _).trans hn))).trans_eq (add_halves η)))
  simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero] at hω ⊢; by_contra! hnot
  have havg_le : |avgFinSucc n (fun ω i => f (X i ω) (q n ω)) ω -
        avgFinSucc n (fun ω i => f (X i ω) ψ₀) ω| ≤ avgFinSucc n (fun ω i => g_δ (X i ω)) ω := by
    dsimp only [avgFinSucc]; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hbound _ _ δ hnot.1.le)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  linarith [(abs_lt.mp hnot.2).2, half_lt_self hε]

end BahadurHelpers

section BahadurTheorems

/-- Strict positivity of the population truncated-mean variance
$\sigma_p^2 = \mathrm{Var}(X_0 \mathbf{1}_{X_0 \le \psi_0})$ and excess truncated-mean variance
$\sigma_v^2 = \mathrm{Var}((X_0 - \psi_0)\mathbf{1}_{X_0 \le \psi_0})$ when $X_0 \in L^2(P)$ and
$F_\mu$ has positive derivative $f_0 > 0$ at $\psi_0 = F_\mu^{-1}(t_0)$ for $t_0 \in (0, 1)$. -/
theorem truncated_variances_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀) :
    let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
    0 < Var[(Set.Iic ψ₀).indicator (fun y => y) ∘ X 0; P] ∧
      0 < Var[(Set.Iic ψ₀).indicator (fun y => y - ψ₀) ∘ X 0; P] := by
  dsimp only; let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hnull_ψ₀ : μ {ψ₀} = 0 := (Measure.continuousAt_cdf_iff μ ψ₀).mp hderiv.continuousAt
  have hcdf_ψ₀ : cdf μ ψ₀ = t₀ := Measure.cdf_quantile' μ ht₀.1 ht₀.2 hnull_ψ₀
  have hIoi_ne : μ (Set.Ioi ψ₀) ≠ 0 := fun h0 => by
    have hreal : μ.real (Set.Ioi ψ₀) = 0 := by simp [measureReal_def, h0]
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_ψ₀] at hreal; linarith [ht₀.2]
  have hae_zero : ∀ {g : ℝ → ℝ}, Measurable g → MemLp (g ∘ X 0) 2 P →
      Var[g ∘ X 0; P] = 0 → (∀ y > ψ₀, g y = 0) → ∀ᵐ y ∂μ, g y = 0 :=
    fun {g} hg hmem hvar hgt => by
      have hae_μ : ∀ᵐ y ∂μ, g y = ∫ ω, g (X 0 ω) ∂P :=
        (ae_map_iff hX0 (measurableSet_eq_fun hg measurable_const)).mpr
          (ae_eq_integral_of_variance_eq_zero (μ := P) hmem hvar)
      have hc0 : ∫ ω, g (X 0 ω) ∂P = 0 := by
        by_contra hc_ne; exact hIoi_ne (measure_mono_null (Set.subset_def.mpr fun y hy hEq =>
          hc_ne ((hgt y hy).symm.trans hEq).symm) (ae_iff.mp hae_μ))
      simpa [hc0] using hae_μ
  constructor
  · refine lt_of_le_of_ne (variance_nonneg _ P) (Ne.symm fun hvar => ?_)
    have hae := hae_zero (measurable_id.indicator measurableSet_Iic)
      (memLp_indicator_Iic_id hX0 hX2 ψ₀) hvar
      (fun y hy => Set.indicator_of_notMem (not_le.mpr hy) _)
    obtain ⟨r, hr_pos, hr⟩ := exists_radius_cdf_linear_lower_bound hderiv hf₀
    let h : ℝ := min (r / 2) (if 0 < ψ₀ then ψ₀ / 2 else 1)
    have hh_pos : 0 < h := by
      dsimp only [h]; split_ifs with hψ
      exacts [lt_min (half_pos hr_pos) (half_pos hψ), lt_min (half_pos hr_pos) zero_lt_one]
    have hnot_zero : (0 : ℝ) ∉ Set.Ioo (ψ₀ - h) ψ₀ := by
      rintro ⟨h1, h2⟩; by_cases hψ : 0 < ψ₀
      · have hh_le : h ≤ ψ₀ / 2 := by dsimp only [h]; split_ifs; exact min_le_right _ _
        linarith
      · linarith
    have hreal_Ioc : μ.real (Set.Ioc (ψ₀ - h) ψ₀) = 0 := by
      rw [← measureReal_congr (Ioo_ae_eq_Ioc' hnull_ψ₀), measureReal_def,
        measure_mono_null (Set.subset_def.mpr fun y (hy : y ∈ Set.Ioo (ψ₀ - h) ψ₀) =>
          show (Set.Iic ψ₀).indicator (fun z => z) y ≠ 0 by
            rw [Set.indicator_of_mem hy.2.le]; exact fun hy0 => hnot_zero (hy0 ▸ hy))
          (ae_iff.mp hae), ENNReal.toReal_zero]
    rw [Measure.measureReal_Ioc_eq_cdf_sub μ (by linarith)] at hreal_Ioc
    linarith [(hr h hh_pos ((min_le_left _ _).trans_lt (half_lt_self hr_pos))).2,
      mul_pos (half_pos hf₀) hh_pos]
  · refine lt_of_le_of_ne (variance_nonneg _ P) (Ne.symm fun hvar => ?_)
    have hae := hae_zero ((measurable_id.sub measurable_const).indicator measurableSet_Iic)
      (memLp_indicator_Iic_sub hX0 hX2 ψ₀) hvar
      (fun y hy => Set.indicator_of_notMem (not_le.mpr hy) _)
    have hreal_Iio : μ.real (Set.Iio ψ₀) = 0 := by
      rw [measureReal_def, measure_mono_null (Set.subset_def.mpr fun y (hy : y < ψ₀) =>
        show (Set.Iic ψ₀).indicator (fun z => z - ψ₀) y ≠ 0 by
          rw [Set.indicator_of_mem hy.le]; exact sub_ne_zero.mpr hy.ne)
        (ae_iff.mp hae), ENNReal.toReal_zero]
    rw [measureReal_congr (Iio_ae_eq_Iic' hnull_ψ₀), ← cdf_eq_real, hcdf_ψ₀] at hreal_Iio
    linarith [ht₀.1]

/-- $\sqrt{n}$-tightness of the sample quantile $\hat{\psi}_n(t_0)$ around
$\psi_0 = F_\mu^{-1}(t_0)$ when $F_\mu$ has positive derivative $f_0 > 0$ at $\psi_0$. -/
theorem tendstoInProbability_sqrt_mul_sampleQuantileOfFintype_sub_tight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀) :
    let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
    ∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop,
      P.real {ω | M < √((n + 1 : ℕ) : ℝ) *
        |sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀ - ψ₀|} < ε := by
  dsimp only; intro ε hε; let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
  have hcdf_ψ₀ : cdf μ ψ₀ = t₀ :=
    Measure.cdf_quantile' μ ht₀.1 ht₀.2 ((Measure.continuousAt_cdf_iff μ ψ₀).mp hderiv.continuousAt)
  obtain ⟨r, hr_pos, hr⟩ := exists_radius_cdf_linear_lower_bound hderiv hf₀
  let M : ℝ := √(3 / (ε * f₀ ^ 2)); have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : f₀ ^ 2 * M ^ 2 = 3 / ε := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hf₀.ne']
  obtain ⟨X', hX'_meas, hX'_ae⟩ : ∃ X' : ℕ → Ω → ℝ,
      (∀ i, Measurable (X' i)) ∧ (∀ᵐ ω ∂P, ∀ i, X i ω = X' i ω) :=
    ⟨fun i => (hident i).aemeasurable_fst.mk (X i),
      fun i => (hident i).aemeasurable_fst.measurable_mk,
      ae_all_iff.mpr fun i => (hident i).aemeasurable_fst.ae_eq_mk⟩
  have hX'_ae_i : ∀ i, X i =ᵐ[P] X' i := fun i => hX'_ae.mono fun ω hω => hω i
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [((by simpa using tendsto_const_nhds.mul tendsto_inv_sqrt_nat_succ :
    Tendsto (fun n : ℕ => M * (√((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0))).eventually
    (gt_mem_nhds hr_pos)] with n hn
  let N : ℝ := ((n + 1 : ℕ) : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsqrt_pos : 0 < √N := Real.sqrt_pos.mpr hN_pos
  let h : ℝ := M * (√N)⁻¹; have hh_pos : 0 < h := mul_pos hM_pos (inv_pos.mpr hsqrt_pos)
  let c : ℝ := (f₀ / 2) * h; have hc_pos : 0 < c := mul_pos (half_pos hf₀) hh_pos
  let q' : Ω → ℝ := fun ω => sampleQuantileOfFintype (fun j : Fin (n + 1) => X' j ω) t₀
  let emp : Ω → ℝ → ℝ := fun ω y => empiricalCdfOfFintype (fun j : Fin (n + 1) => X' j ω) y
  have hcheb : ∀ y : ℝ, P.real {ω | c ≤ |emp ω y - cdf μ y|} ≤ 1 / (f₀ ^ 2 * M ^ 2) := fun y =>
    (prob_abs_empiricalCdf_sub_cdf_ge (fun j : Fin (n + 1) => hX'_meas j)
      (fun j => (Measure.map_congr (hX'_ae_i j)).symm.trans (hident j).map_eq)
      (fun i j hij => (hindep.indepFun (Fin.val_ne_of_ne hij)).congr
        (hX'_ae_i i) (hX'_ae_i j)) y hc_pos).trans_eq (by
        dsimp only [c, h, N]
        rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add_one]
        field_simp [hf₀.ne', hM_pos.ne']; norm_num)
  have hae_eq :
      {ω | M < √N * |sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀ - ψ₀|} =ᵐ[P]
      {ω | M < √N * |q' ω - ψ₀|} :=
    hX'_ae.mono fun ω hω => by simp [q', hω]
  have hsub_union : {ω | M < √N * |q' ω - ψ₀|} ⊆
      {ω | c ≤ |emp ω (ψ₀ + h) - cdf μ (ψ₀ + h)|} ∪
        {ω | c ≤ |emp ω (ψ₀ - h) - cdf μ (ψ₀ - h)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hlt_abs : h < |q' ω - ψ₀| := by
      dsimp only [h]; rw [← div_eq_mul_inv, div_lt_iff₀ hsqrt_pos, mul_comm]; exact hω
    rcases lt_abs.mp hlt_abs with hgt | hlt_neg
    · left
      have hcdf_lt := (Measure.lt_quantile_iff _ ht₀.1 ht₀.2).mp
        (show sampleQuantileOfFintype (fun j : Fin (n + 1) => X' j ω) t₀ > ψ₀ + h by
          dsimp only [q'] at hgt; linarith)
      rw [← empiricalCdfOfFintype_def] at hcdf_lt
      have hlin := (hr h hh_pos hn).1; rw [hcdf_ψ₀] at hlin; dsimp only [c, emp]
      exact (by linarith : (f₀ / 2) * h ≤ cdf μ (ψ₀ + h) - emp ω (ψ₀ + h)).trans
        ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    · right
      have ht_le := (Measure.quantile_le_iff _ ht₀.1 ht₀.2).mp
        (show sampleQuantileOfFintype (fun j : Fin (n + 1) => X' j ω) t₀ ≤ ψ₀ - h by
          dsimp only [q'] at hlt_neg; linarith)
      rw [← empiricalCdfOfFintype_def] at ht_le
      have hlin := (hr h hh_pos hn).2; rw [hcdf_ψ₀] at hlin; dsimp only [c, emp]
      exact (by linarith : (f₀ / 2) * h ≤ emp ω (ψ₀ - h) - cdf μ (ψ₀ - h)).trans (le_abs_self _)
  rw [measureReal_congr hae_eq]
  calc P.real {ω | M < √N * |q' ω - ψ₀|}
      ≤ P.real ({ω | c ≤ |emp ω (ψ₀ + h) - cdf μ (ψ₀ + h)|} ∪
          {ω | c ≤ |emp ω (ψ₀ - h) - cdf μ (ψ₀ - h)|}) :=
        measureReal_mono hsub_union (measure_ne_top P _)
    _ ≤ P.real {ω | c ≤ |emp ω (ψ₀ + h) - cdf μ (ψ₀ + h)|} +
        P.real {ω | c ≤ |emp ω (ψ₀ - h) - cdf μ (ψ₀ - h)|} := measureReal_union_le _ _
    _ ≤ 1 / (f₀ ^ 2 * M ^ 2) + 1 / (f₀ ^ 2 * M ^ 2) := add_le_add (hcheb _) (hcheb _)
    _ = (2 / 3) * ε := by rw [hM_sq]; field_simp [hε.ne']; ring
    _ < ε := by linarith

private lemma tendstoInProbConst_sampleQuantile
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀) :
    TendstoInProbConst P
      (fun n ω => sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)
      ((P.map (X 0)).quantile t₀) := fun δ hδ => by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, _, htight⟩ := tendstoInProbability_sqrt_mul_sampleQuantileOfFintype_sub_tight
    hindep hident ht₀ hderiv hf₀ (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp htight
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (eventually_gt_atTop (M / δ)))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact ((div_lt_iff₀ hδ).mp (hN₂ n ((le_max_right _ _).trans hn))).trans_le
      (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))) (measure_ne_top P _)).trans_lt
    ((hN₁ n ((le_max_left _ _).trans hn)).trans (half_lt_self hε))

private lemma tendstoInProbConst_truncated_first_and_second_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀) :
    let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
    TendstoInProbConst P (fun n => avgFinSucc n (fun ω i =>
        (Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
          (fun y => y) (X i ω)))
      (∫ ω, (Set.Iic ψ₀).indicator (fun y => y) (X 0 ω) ∂P) ∧
    TendstoInProbConst P (fun n => avgFinSucc n (fun ω i =>
        ((Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
          (fun y => y) (X i ω)) ^ 2))
      (∫ ω, ((Set.Iic ψ₀).indicator (fun y => y) (X 0 ω)) ^ 2 ∂P) := by
  dsimp only; let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
  have hnull_ψ₀ : μ {ψ₀} = 0 := (Measure.continuousAt_cdf_iff μ ψ₀).mp hderiv.continuousAt
  have hq_prob := tendstoInProbConst_sampleQuantile hindep hident ht₀ hderiv hf₀
  have hU1_mem := memLp_indicator_Iic_id (hident 0).aemeasurable_fst hX2 ψ₀
  refine ⟨?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using tendstoInProbConst_add
      (tendstoInProbConst_avg_indicator_diff_zero hindep hident hnull_ψ₀ hq_prob
        (f := fun x q => (Set.Iic q).indicator (fun y => y) x) continuous_abs.measurable
        (fun y => abs_nonneg y) (hX2.integrable one_le_two).norm
        (fun x q δ hq => abs_indicator_mul_sub_le x q ψ₀ δ hq))
      (strong_law_ae_fin_succ hindep hident (g := fun y => (Set.Iic ψ₀).indicator (fun z => z) y)
        (measurable_id.indicator measurableSet_Iic) (hU1_mem.integrable one_le_two))
  · simpa only [sub_add_cancel, zero_add] using tendstoInProbConst_add
      (tendstoInProbConst_avg_indicator_diff_zero hindep hident hnull_ψ₀ hq_prob
        (f := fun x q => ((Set.Iic q).indicator (fun y => y) x) ^ 2) (continuous_pow 2).measurable
        (fun y => sq_nonneg y) hX2.integrable_sq
        (fun x q δ hq => abs_indicator_mul_sq_sub_le x q ψ₀ δ hq))
      (strong_law_ae_fin_succ hindep hident
        (g := fun y : ℝ => ((Set.Iic ψ₀).indicator (fun z => z) y) ^ 2)
        ((measurable_id.indicator measurableSet_Iic).pow_const 2) hU1_mem.integrable_sq)

/-- **Condition A1**: convergence in probability of the average squared truncated score
$(n + 1)^{-1} \sum_{i=0}^n \widehat{W}_{n,i}^2 \to \sigma_p^2$. -/
theorem tendstoInProbability_average_What_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀) :
    let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
    let θ₀ := PaperLib.MeasureTheory.Measure.generalizedLorenzCurve μ t₀
    let What : (n : ℕ) → Ω → Fin (n + 1) → ℝ := fun n ω i =>
      (Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
        (fun y => y) (X i ω) - θ₀
    let σpSq : ℝ := Var[(Set.Iic ψ₀).indicator (fun y => y) ∘ X 0; P]
    ∀ ε > 0, Tendsto (fun n => P.real {ω |
      ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, (What n ω i) ^ 2 - σpSq|}) atTop (𝓝 0) := by
  dsimp only; let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
  let θ₀ := PaperLib.MeasureTheory.Measure.generalizedLorenzCurve μ t₀
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  obtain ⟨hm1, hm2⟩ :=
    tendstoInProbConst_truncated_first_and_second_moments hindep hident hX2 ht₀ hderiv hf₀
  have hmean_eq : ∫ ω, (Set.Iic ψ₀).indicator (fun y => y) (X 0 ω) ∂P = θ₀ :=
    (integral_map hX0 (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable).symm.trans
      (PaperLib.MeasureTheory.Measure.generalizedLorenzCurve_eq_integral_indicator ht₀).symm
  have hvar_eq : Var[(Set.Iic ψ₀).indicator (fun y => y) ∘ X 0; P] =
      (∫ ω, ((Set.Iic ψ₀).indicator (fun y => y) (X 0 ω)) ^ 2 ∂P) - θ₀ ^ 2 := by
    rw [variance_eq_sub (memLp_indicator_Iic_id hX0 hX2 ψ₀)]
    change (∫ ω, ((Set.Iic ψ₀).indicator (fun y => y) (X 0 ω)) ^ 2 ∂P) -
      (∫ ω, (Set.Iic ψ₀).indicator (fun y => y) (X 0 ω) ∂P) ^ 2 = _; rw [hmean_eq]
  have hlin := tendstoInProbConst_add
    (tendstoInProbConst_sub hm2 (tendstoInProbConst_const_mul (2 * θ₀) hm1))
    (tendstoInProbConst_of_ae_tendsto (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds (x := θ₀ ^ 2)))
  intro ε hε; refine (hlin ε hε).congr fun n => ?_; congr 1; ext ω
  simp only [Set.mem_ofPred_eq]; rw [hvar_eq]
  have hcard : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  let q := sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀
  have hexp : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
      ((Set.Iic q).indicator (fun y => y) (X i ω) - θ₀) ^ 2 =
      avgFinSucc n (fun ω i => ((Set.Iic (sampleQuantileOfFintype
        (fun j : Fin (n + 1) => X j ω) t₀)).indicator (fun y => y) (X i ω)) ^ 2) ω -
      2 * θ₀ * avgFinSucc n (fun ω i => (Set.Iic (sampleQuantileOfFintype
        (fun j : Fin (n + 1) => X j ω) t₀)).indicator (fun y => y) (X i ω)) ω + θ₀ ^ 2 := by
    dsimp only [avgFinSucc, q]
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_add, mul_sub, ← mul_assoc _ _ (θ₀ ^ 2), inv_mul_cancel₀ hcard, one_mul]; ring
  have hconst_eq : (∫ ω, ((Set.Iic ψ₀).indicator (fun y => y) (X 0 ω)) ^ 2 ∂P) -
      2 * θ₀ * (∫ ω, (Set.Iic ψ₀).indicator (fun y => y) (X 0 ω) ∂P) + θ₀ ^ 2 =
      (∫ ω, ((Set.Iic ψ₀).indicator (fun y => y) (X 0 ω)) ^ 2 ∂P) - θ₀ ^ 2 := by rw [hmean_eq]; ring
  dsimp only [q, θ₀, ψ₀, μ] at hexp hconst_eq ⊢; rw [hexp, hconst_eq]

/-- **Condition A2**: asymptotic normality $(n + 1)^{-1/2} \sum_{i=0}^n \widehat{W}_{n,i}
\xrightarrow{d} \mathcal{N}(0, \sigma_v^2)$ via the Bahadur–quantile approximation. -/
theorem tendstoInDistribution_inv_sqrt_sum_What
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀)
    (hcont : ∃ δ > 0, ContinuousOn (cdf (P.map (X 0)))
      (Set.Icc ((P.map (X 0)).quantile t₀ - δ) ((P.map (X 0)).quantile t₀ + δ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      ⟨Var[(Set.Iic ((P.map (X 0)).quantile t₀)).indicator
        (fun y => y - (P.map (X 0)).quantile t₀) ∘ X 0; P], variance_nonneg _ _⟩) P') :
    let μ := P.map (X 0)
    let θ₀ := PaperLib.MeasureTheory.Measure.generalizedLorenzCurve μ t₀
    let What : (n : ℕ) → Ω → Fin (n + 1) → ℝ := fun n ω i =>
      (Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
        (fun y => y) (X i ω) - θ₀
    TendstoInDistribution (fun n ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, What n ω i)
      atTop Z (fun _ => P) P' := by
  dsimp only; let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
  let θ₀ := PaperLib.MeasureTheory.Measure.generalizedLorenzCurve μ t₀
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hcdf_ψ₀ : cdf μ ψ₀ = t₀ :=
    Measure.cdf_quantile' μ ht₀.1 ht₀.2 ((Measure.continuousAt_cdf_iff μ ψ₀).mp hderiv.continuousAt)
  let g_v : ℝ → ℝ := (Set.Iic ψ₀).indicator (fun y => y - ψ₀)
  let V : ℕ → Ω → ℝ := fun i => g_v ∘ X i
  have hg_v_meas : Measurable g_v :=
    (measurable_id.sub measurable_const).indicator measurableSet_Iic
  have hV_mean : P[V 0] = θ₀ - t₀ * ψ₀ := by
    let f₁ : Ω → ℝ := (Set.Iic ψ₀).indicator (fun y => y) ∘ X 0
    let f₂ : Ω → ℝ := (Set.Iic ψ₀).indicator (1 : ℝ → ℝ) ∘ X 0
    have hf₁ : Integrable f₁ P := (memLp_indicator_Iic_id hX0 hX2 ψ₀).integrable one_le_two
    have hf₂ : Integrable f₂ P :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).comp_aemeasurable hX0
    have hV_eq : V 0 = fun ω => f₁ ω - ψ₀ * f₂ ω := by
      ext ω; by_cases h : X 0 ω ≤ ψ₀ <;> simp [V, g_v, f₁, f₂, h]
    rw [hV_eq, integral_sub hf₁ (hf₂.const_mul ψ₀), integral_const_mul,
      show ∫ ω, f₁ ω ∂P = θ₀ from (integral_map hX0
        (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable).symm.trans
        (PaperLib.MeasureTheory.Measure.generalizedLorenzCurve_eq_integral_indicator ht₀).symm,
      show ∫ ω, f₂ ω ∂P = t₀ from (integral_map hX0
        (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable).symm.trans (by
          rw [integral_indicator measurableSet_Iic]; simp only [setIntegral_const, smul_eq_mul]
          exact (mul_one _).trans (by rw [← cdf_eq_real, hcdf_ψ₀]))]
    ring
  have hZ' : HasLaw Z (gaussianReal 0 Var[V 0; P].toNNReal) P' :=
    (by ext; exact (Real.coe_toNNReal _ (variance_nonneg _ _)).symm :
      (⟨Var[V 0; P], variance_nonneg _ _⟩ : ℝ≥0) = Var[V 0; P].toNNReal) ▸ hZ
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub hZ' (memLp_indicator_Iic_sub hX0 hX2 ψ₀)
    (hindep.comp (fun _ => g_v) (fun _ => hg_v_meas))
    (fun i => (hident i).comp hg_v_meas)).comp_tendsto (tendsto_add_atTop_nat 1)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := hcont
  have hae_dist := ae_distinct_on_Ioo_of_continuousOn_cdf hindep hident
    (fun x hx => hδ_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt
    (fun n => aemeasurable_What_sum (fun i => (hident i).aemeasurable_fst) n t₀ θ₀) fun ε hε => ?_
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨M, hM_pos, htight⟩ := tendstoInProbability_sqrt_mul_sampleQuantileOfFintype_sub_tight
    hindep hident ht₀ hderiv hf₀ (η / 4) (by positivity)
  have hstep : Tendsto (fun n : ℕ => M * (√((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_inv_sqrt_nat_succ
  have hcdf_lim : Tendsto (fun n : ℕ => (M / (ε / 2)) *
      (cdf μ (ψ₀ + M * (√((n + 1 : ℕ) : ℝ))⁻¹) - cdf μ (ψ₀ - M * (√((n + 1 : ℕ) : ℝ))⁻¹)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((hderiv.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hstep)).sub
        (hderiv.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub hstep)))
  have hpsi_lim : Tendsto (fun n : ℕ => |ψ₀| * (√((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_inv_sqrt_nat_succ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp htight
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hcdf_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 4)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (((tendstoInProbConst_sampleQuantile hindep hident ht₀ hderiv hf₀) δ hδ_pos).eventually
      (gt_mem_nhds (by positivity : 0 < η / 2)))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp (hpsi_lim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let N : ℝ := ((n + 1 : ℕ) : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsqrt_pos : 0 < √N := Real.sqrt_pos.mpr hN_pos
  let h : ℝ := M * (√N)⁻¹; have hh_pos : 0 < h := mul_pos hM_pos (inv_pos.mpr hsqrt_pos)
  let I_h : Fin (n + 1) → Ω → ℝ := fun i ω =>
    (Set.Ioc (ψ₀ - h) (ψ₀ + h)).indicator (1 : ℝ → ℝ) (X i ω)
  have hI_int : ∀ i : Fin (n + 1), Integrable (I_h i) P := fun i =>
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).comp_aemeasurable
      (hident i).aemeasurable_fst
  let U : Ω → ℝ := fun ω => M * (N⁻¹ * ∑ i : Fin (n + 1), I_h i ω)
  have hU_markov : P.real {ω | ε / 2 ≤ U ω} < η / 4 := by
    have hm := measureReal_ge_le_integral_div (f := U)
      (((integrable_finsetSum Finset.univ fun i _ => hI_int i).const_mul (M * N⁻¹)).congr
        (ae_of_all P fun ω => by dsimp only [U]; rw [mul_assoc]))
      (fun ω => mul_nonneg hM_pos.le (mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
      (half_pos hε)
    have hterm : ∀ i : Fin (n + 1), ∫ ω, I_h i ω ∂P = cdf μ (ψ₀ + h) - cdf μ (ψ₀ - h) := fun i =>
      (integral_map (hident i).aemeasurable_fst
        (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable).symm.trans (by
          rw [(hident i).map_eq, integral_indicator measurableSet_Ioc]
          simp only [setIntegral_const, smul_eq_mul]
          exact (mul_one _).trans (Measure.measureReal_Ioc_eq_cdf_sub μ (by linarith [hh_pos])))
    have hU_eq : ∫ ω, U ω ∂P = M * (cdf μ (ψ₀ + h) - cdf μ (ψ₀ - h)) := by
      calc ∫ ω, U ω ∂P
          = (M * N⁻¹) * ∑ i : Fin (n + 1), ∫ ω, I_h i ω ∂P := by
            rw [show U = fun ω => (M * N⁻¹) * ∑ i : Fin (n + 1), I_h i ω by
                ext ω; dsimp only [U]; rw [mul_assoc],
              integral_const_mul, integral_finsetSum Finset.univ fun i _ => hI_int i]
        _ = M * (cdf μ (ψ₀ + h) - cdf μ (ψ₀ - h)) := by
            simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [N]; field_simp [hN_pos.ne']
    rw [hU_eq, mul_div_right_comm] at hm
    exact hm.trans_lt (hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))
  let qn : Ω → ℝ := fun ω => sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀
  have hae_sub : {ω | ε ≤ dist ((√N)⁻¹ * ∑ i : Fin (n + 1),
          ((Set.Iic (qn ω)).indicator (fun y => y) (X i ω) - θ₀))
        ((√N)⁻¹ * (∑ k ∈ Finset.range (n + 1), V k ω - N * P[V 0]))} ≤ᵐ[P]
      ({ω | M < √N * |qn ω - ψ₀|} ∪ {ω | ε / 2 ≤ U ω}) ∪ {ω | δ ≤ |qn ω - ψ₀|} := by
    filter_upwards [hae_dist] with ω hω_dist hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot; obtain ⟨⟨hnot_M, hnot_U⟩, hnot_δ⟩ := hnot
    set q := qn ω; have hsq : √N * √N = N := Real.mul_self_sqrt hN_pos.le
    let emp := empiricalCdfOfFintype (fun j : Fin (n + 1) => X j ω)
    let ind : ℝ → Fin (n + 1) → ℝ := fun y i => (Set.Iic y).indicator (1 : ℝ → ℝ) (X i ω)
    have hdiff_id : ((√N)⁻¹ * ∑ i : Fin (n + 1),
          ((Set.Iic q).indicator (fun y => y) (X i ω) - θ₀)) -
        ((√N)⁻¹ * (∑ k ∈ Finset.range (n + 1), V k ω - N * P[V 0])) =
        ((√N)⁻¹ * ∑ i : Fin (n + 1), (X i ω - ψ₀) * (ind q i - ind ψ₀ i)) +
          ψ₀ * (√N * (emp q - t₀)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => V k ω), hV_mean]; dsimp only [emp]
      have hinv_sqrt : (√N)⁻¹ = √N * N⁻¹ := by
        calc (√N)⁻¹ = √N * (√N * √N)⁻¹ := by field_simp [hsqrt_pos.ne']
          _ = √N * N⁻¹ := by rw [hsq]
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin, ← mul_sub,
        show (∑ i : Fin (n + 1), ((Set.Iic q).indicator (fun y => y) (X i ω) - θ₀)) -
            ((∑ i : Fin (n + 1), V i ω) - N * (θ₀ - t₀ * ψ₀)) =
            (∑ i : Fin (n + 1), (X i ω - ψ₀) * (ind q i - ind ψ₀ i)) +
              ψ₀ * ((∑ i : Fin (n + 1), ind q i) - N * t₀) by
          have hc : ∀ c : ℝ, N * c = ∑ _i : Fin (n + 1), c := fun c => by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hc (θ₀ - t₀ * ψ₀), hc t₀]
          simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : X i ω ≤ q <;> by_cases h2 : X i ω ≤ ψ₀ <;>
            simp [V, g_v, ind, h1, h2] <;> ring,
        mul_add, hinv_sqrt]; congr 1
      calc √N * N⁻¹ * (ψ₀ * ((∑ i : Fin (n + 1), ind q i) - N * t₀))
          = ψ₀ * (√N * (N⁻¹ * (∑ i : Fin (n + 1), ind q i) - (N⁻¹ * N) * t₀)) := by ring
        _ = ψ₀ * (√N * (N⁻¹ * ∑ i : Fin (n + 1), ind q i - t₀)) := by
            rw [inv_mul_cancel₀ hN_pos.ne', one_mul]
    have hr1 : |(√N)⁻¹ * ∑ i : Fin (n + 1), (X i ω - ψ₀) * (ind q i - ind ψ₀ i)| ≤ U ω := by
      have hq_le_h : |q - ψ₀| ≤ h := by
        dsimp only [h]; rw [← div_eq_mul_inv, le_div_iff₀ hsqrt_pos, mul_comm]; exact hnot_M
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_sub_mul_indicator_Iic_sub_le _ _ _ h hq_le_h))
        (inv_nonneg.mpr hsqrt_pos.le)).trans_eq ?_
      rw [← Finset.mul_sum]; dsimp only [U, h]
      calc (√N)⁻¹ * (M * (√N)⁻¹ * ∑ i : Fin (n + 1), I_h i ω)
          = M * (((√N)⁻¹ * (√N)⁻¹) * ∑ i : Fin (n + 1), I_h i ω) := by ring
        _ = M * (N⁻¹ * ∑ i : Fin (n + 1), I_h i ω) := by rw [← mul_inv, hsq]
    have hcdf_b := empiricalCdf_sampleQuantile_bounds ht₀ hnot_δ
      (fun i j hij hxi => hω_dist i j (Fin.val_ne_of_ne hij) hxi)
    have hr2 : |ψ₀ * (√N * (emp q - t₀))| < ε / 2 := by
      rw [abs_mul, abs_of_nonneg hcdf_b.1]
      exact (mul_le_mul_of_nonneg_left hcdf_b.2 (abs_nonneg ψ₀)).trans_lt
        (hN₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    rw [Real.dist_eq, hdiff_id] at hω
    linarith [abs_add_le
      ((√N)⁻¹ * ∑ i : Fin (n + 1), (X i ω - ψ₀) * (ind q i - ind ψ₀ i))
      (ψ₀ * (√N * (emp q - t₀)))]
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)).trans_lt
    (((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)).trans_lt
      (by linarith [hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)),
        hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))]))

/-- Negligibility of the maximal normalized score term
$\max_{0 \le i \le n} (n + 1)^{-1/2} |\widehat{W}_{n,i}| \to 0$ in probability. -/
theorem tendstoInProbability_inv_sqrt_max_What
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) {t₀ : ℝ} :
    let μ := P.map (X 0)
    let θ₀ := PaperLib.MeasureTheory.Measure.generalizedLorenzCurve μ t₀
    let What : (n : ℕ) → Ω → Fin (n + 1) → ℝ := fun n ω i =>
      (Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
        (fun y => y) (X i ω) - θ₀
    ∀ ε > 0, Tendsto (fun n => P.real {ω | ∃ i : Fin (n + 1),
      ε ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ * |What n ω i|}) atTop (𝓝 0) := by
  dsimp only; let μ := P.map (X 0)
  let θ₀ := PaperLib.MeasureTheory.Measure.generalizedLorenzCurve μ t₀
  intro ε hε; let c : ℝ := ε / 2; have hc : 0 < c := half_pos hε
  let F : ℕ → Ω → ℝ := fun n ω =>
    {x : ℝ | c ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ x ^ 2}.indicator (fun x => x ^ 2) (X 0 ω)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) P := fun n =>
    (((continuous_pow 2).measurable.indicator
      (measurableSet_le measurable_const (continuous_pow 2).measurable)).comp_aemeasurable
      (hident 0).aemeasurable_fst).aestronglyMeasurable
  have hF_dom : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ X 0 ω ^ 2 := fun n => ae_of_all P fun ω => by
    dsimp only [F]; rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg x) _)]
    by_cases h : c ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ X 0 ω ^ 2
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun ω => X 0 ω ^ 2)
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_dom) hX2.integrable_sq
    (Eventually.of_forall fun ω => tendsto_const_nhds.congr' (by
      filter_upwards [(Tendsto.const_mul_atTop (sq_pos_of_pos hc)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
        (eventually_gt_atTop (X 0 ω ^ 2))] with n hn
      exact (Set.indicator_of_notMem (not_le.mpr hn) _).symm))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa using hdct.const_mul (c ^ 2)⁻¹)
  filter_upwards [((by simpa using tendsto_inv_sqrt_nat_succ.mul_const |θ₀| :
    Tendsto (fun n : ℕ => (√((n + 1 : ℕ) : ℝ))⁻¹ * |θ₀|) atTop (𝓝 0))).eventually
    (gt_mem_nhds hc)] with n hn
  let N : ℝ := ((n + 1 : ℕ) : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsqrt_pos : 0 < √N := Real.sqrt_pos.mpr hN_pos
  have hsub : {ω | ∃ i : Fin (n + 1), ε ≤ (√N)⁻¹ *
        |(Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
          (fun y => y) (X i ω) - θ₀|} ⊆
      ⋃ i : Fin (n + 1), {ω | c ^ 2 * N ≤ X i ω ^ 2} := by
    intro ω ⟨i, hi⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hi ⊢; refine ⟨i, ?_⟩
    have hwhat_le : |(Set.Iic (sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀)).indicator
        (fun y => y) (X i ω) - θ₀| ≤ |X i ω| + |θ₀| :=
      (abs_sub _ _).trans (add_le_add (by
        by_cases h : X i ω ≤ sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀ <;>
          simp [h]) le_rfl)
    have h1 : ε ≤ (√N)⁻¹ * |X i ω| + (√N)⁻¹ * |θ₀| :=
      hi.trans ((mul_le_mul_of_nonneg_left hwhat_le (inv_nonneg.mpr hsqrt_pos.le)).trans_eq
        (mul_add _ _ _))
    simpa [mul_pow, Real.sq_sqrt hN_pos.le] using pow_le_pow_left₀ (by positivity)
      (by rw [← le_div_iff₀ hsqrt_pos, div_eq_inv_mul]; dsimp only [c, N] at *; linarith :
        c * √N ≤ |X i ω|) 2
  have hsum_le : ∑ i : Fin (n + 1), P.real {ω | c ^ 2 * N ≤ X i ω ^ 2} ≤
      ∑ _i : Fin (n + 1), ((c ^ 2)⁻¹ * (∫ ω, F n ω ∂P) / N) := Finset.sum_le_sum fun i _ => by
    rw [show P.real {ω | c ^ 2 * N ≤ X i ω ^ 2} = P.real {ω | c ^ 2 * N ≤ X 0 ω ^ 2} by
      simp only [measureReal_def]; congr 1
      simpa [Set.preimage, Set.mem_Ici] using ((hident i).comp (continuous_pow 2).measurable
        ).measure_mem_eq (measurableSet_Ici (a := c ^ 2 * N))]
    exact (measureReal_mono (fun ω hω => by
      simp only [Set.mem_ofPred_eq, F] at hω ⊢; rwa [Set.indicator_of_mem hω])
      (measure_ne_top P _)).trans ((measureReal_ge_le_integral_div
        (hX2.integrable_sq.mono' (hF_meas n) (hF_dom n))
        (fun ω => Set.indicator_nonneg (fun x _ => sq_nonneg x) _)
        (mul_pos (sq_pos_of_pos hc) hN_pos)).trans_eq (by rw [div_mul_eq_div_div, inv_mul_eq_div]))
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_iUnion_fintype_le _)).trans
    (hsum_le.trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hN_pos.ne'))

/-- Consistency in probability of the plug-in empirical truncated variance estimator
$\hat{\sigma}_p^2 \to \sigma_p^2$. -/
theorem tendstoInProbability_empiricalTruncatedVar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀) :
    let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
    let σpSq : ℝ := Var[(Set.Iic ψ₀).indicator (fun y => y) ∘ X 0; P]
    ∀ ε > 0, Tendsto (fun n => P.real {ω |
      ε ≤ |empiricalTruncatedVar (fun j : Fin (n + 1) => X j ω) t₀ - σpSq|})
      atTop (𝓝 0) := by
  dsimp only; let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
  obtain ⟨hm1, hm2⟩ :=
    tendstoInProbConst_truncated_first_and_second_moments hindep hident hX2 ht₀ hderiv hf₀
  have hsv := tendstoInProbConst_sampleVar
    (memLp_indicator_Iic_id (hident 0).aemeasurable_fst hX2 ψ₀) hm1 hm2
  dsimp only [ψ₀, μ] at hsv
  intro ε hε; refine (hsv ε hε).congr fun n => ?_; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, empiricalTruncatedVar_def, avgFinSucc, Fintype.card_fin]

/-- Consistency in probability of the plug-in empirical excess truncated variance estimator
$\hat{\sigma}_v^2 \to \sigma_v^2$. -/
theorem tendstoInProbability_empiricalExcessTruncatedVar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 1) {f₀ : ℝ}
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀ ((P.map (X 0)).quantile t₀)) (hf₀ : 0 < f₀) :
    let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
    let σvSq : ℝ := Var[(Set.Iic ψ₀).indicator (fun y => y - ψ₀) ∘ X 0; P]
    ∀ ε > 0, Tendsto (fun n => P.real {ω |
      ε ≤ |empiricalExcessTruncatedVar (fun j : Fin (n + 1) => X j ω) t₀ - σvSq|})
      atTop (𝓝 0) := by
  dsimp only; let μ := P.map (X 0); let ψ₀ := μ.quantile t₀
  let g_v : ℝ → ℝ := (Set.Iic ψ₀).indicator (fun y => y - ψ₀)
  have hg_v_meas : Measurable g_v :=
    (measurable_id.sub measurable_const).indicator measurableSet_Iic
  have hV_mem : MemLp (g_v ∘ X 0) 2 P := memLp_indicator_Iic_sub (hident 0).aemeasurable_fst hX2 ψ₀
  let q : (n : ℕ) → Ω → ℝ := fun n ω => sampleQuantileOfFintype (fun j : Fin (n + 1) => X j ω) t₀
  let u : (n : ℕ) → Ω → Fin (n + 1) → ℝ := fun n ω i =>
    (Set.Iic (q n ω)).indicator (fun z => z - q n ω) (X i ω)
  have hq_abs : TendstoInProbConst P (fun n ω => |q n ω - ψ₀|) 0 := fun ε hε =>
    ((tendstoInProbConst_sampleQuantile hindep hident ht₀ hderiv hf₀) ε hε).congr fun n => by
      dsimp only [q, ψ₀, μ]; congr 1; ext ω; simp [abs_abs]
  have hm1_diff := tendstoInProbConst_avgFinSucc_sub_zero (u := u) (v := fun _ ω i => g_v (X i ω))
    (b := fun n ω _ => |q n ω - ψ₀|) (fun _ _ _ => abs_excess_indicator_sub_le _ _ _)
    (fun ε hε => (hq_abs ε hε).congr fun n => by
      have hcard : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_zero, avgFinSucc,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hcard, one_mul])
  have hm2_diff := tendstoInProbConst_avgFinSucc_sub_zero
    (u := fun n ω i => (u n ω i) ^ 2) (v := fun _ ω i => (g_v (X i ω)) ^ 2)
    (b := fun n ω i => |q n ω - ψ₀| ^ 2 + 2 * (|q n ω - ψ₀| * |g_v (X i ω)|))
    (fun n ω i => by
      have hs : |u n ω i + g_v (X i ω)| ≤ |q n ω - ψ₀| + 2 * |g_v (X i ω)| := by
        rw [show u n ω i + g_v (X i ω) = (u n ω i - g_v (X i ω)) + 2 * g_v (X i ω) by ring]
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          linarith [abs_excess_indicator_sub_le (X i ω) (q n ω) ψ₀])
      rw [sq_sub_sq, abs_mul]; exact (mul_le_mul hs (abs_excess_indicator_sub_le _ _ _)
        (abs_nonneg _) (by positivity)).trans_eq (by ring))
    (fun ε hε => by
      simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using ((tendstoInProbConst_add
        (tendstoInProbConst_sq hq_abs) (tendstoInProbConst_const_mul 2
          (tendstoInProbConst_mul_zero hq_abs (strong_law_ae_fin_succ hindep hident
            (g := fun y => |g_v y|) (continuous_abs.measurable.comp hg_v_meas)
            (hV_mem.integrable one_le_two).norm)))) ε hε).congr fun n => by
        have hcard : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_zero]; dsimp only [avgFinSucc]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]; field_simp [hcard]; ring_nf)
  have hm1 : TendstoInProbConst P (fun n => avgFinSucc n (u n)) (∫ ω, g_v (X 0 ω) ∂P) := by
    simpa only [sub_add_cancel, zero_add] using tendstoInProbConst_add hm1_diff
      (strong_law_ae_fin_succ hindep hident hg_v_meas (hV_mem.integrable one_le_two))
  have hm2 : TendstoInProbConst P (fun n => avgFinSucc n (fun ω i => (u n ω i) ^ 2))
      (∫ ω, (g_v (X 0 ω)) ^ 2 ∂P) := by
    simpa only [sub_add_cancel, zero_add] using tendstoInProbConst_add hm2_diff
      (strong_law_ae_fin_succ hindep hident (g := fun y => (g_v y) ^ 2)
        (hg_v_meas.pow_const 2) hV_mem.integrable_sq)
  have hsv := tendstoInProbConst_sampleVar hV_mem hm1 hm2
  dsimp only [u, q, g_v, ψ₀, μ] at hsv; intro ε hε
  refine (hsv ε hε).congr fun n => ?_; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, empiricalExcessTruncatedVar_def, avgFinSucc, Fintype.card_fin]

end BahadurTheorems

end PaperLib.ProbabilityTheory
