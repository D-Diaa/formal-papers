module

public import PaperLib.Analysis.SpecialFunctions.MainardiWrightTransform
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import PaperLib.Probability.LevyProcess.FirstHittingSubordinator
public import PaperLib.Probability.LevyProcess.ParametricStable
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.FractionalCalculus.Tempered
import PaperLib.Analysis.SpecialFunctions.TemperedFractional
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Stable.Smooth
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Canonical `α`-Stable Subordinator, Inverse `α`-Stable Subordinator, MGF, and RL PDE

Canonical zero-drift `α`-stable subordinator (`0 < α < 1`), inverse `α`-stable subordinator and
Mainardi--Wright law, self-similarity, moments, Mittag--Leffler MGFs, and the Meerschaert--Straka
(2013) Riemann--Liouville fractional PDE under standard Lean axioms.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

section AlphaSubordinator

private theorem ext_of_laplace_nonneg {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (h : ∀ lam : ℝ, 0 ≤ lam → ∫ x, Real.exp (-lam * x) ∂μ = ∫ x, Real.exp (-lam * x) ∂ν) :
    μ = ν := by
  have hae {ρ : Measure ℝ} (hρ : ρ (Iio 0) = 0) :=
    ae_iff.mpr (measure_mono_null (fun _ ↦ not_le.mp) hρ)
  have hback {ρ : Measure ℝ} (hρ : ρ (Iio 0) = 0) := (Measure.map_map
    NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable).trans ((Measure.map_congr
      ((hae hρ).mono fun _ ↦ Real.coe_toNNReal _)).trans Measure.map_id)
  have hmap {ρ : Measure ℝ} (hρ : ρ (Iio 0) = 0) (t : ℝ) :
      ∫ y : ℝ≥0, Real.exp (-t * y) ∂ρ.map Real.toNNReal = ∫ x, Real.exp (-t * x) ∂ρ :=
    (integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop : Continuous fun
      x : ℝ≥0 ↦ Real.exp (-t * x)).aestronglyMeasurable).trans <|
      integral_congr_ae ((hae hρ).mono fun x hx ↦ by simp [Real.coe_toNNReal x hx])
  rw [← hback hμ, ← hback hν]; congr 1
  exact TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦
    (hmap hμ t).trans ((h t ht).trans (hmap hν t).symm)

/-- Canonical `α`-stable subordinator Lévy measure `(α / Γ(1 - α)) x^{-(α + 1)}` on `(0, ∞)`. -/
def alphaSubLevyMeasure (α : ℝ) : Measure ℝ := alphaStableLevyMeasure α (α / Real.Gamma (1 - α))

/-- Definitional unfolding of `alphaSubLevyMeasure`. -/
theorem alphaSubLevyMeasure_def (α : ℝ) :
    alphaSubLevyMeasure α = alphaStableLevyMeasure α (α / Real.Gamma (1 - α)) := by rfl

/-- Every `alphaSubLevyMeasure α` is `σ`-finite. -/
instance instSigmaFiniteAlphaSubLevyMeasure (α : ℝ) : SigmaFinite (alphaSubLevyMeasure α) :=
  alphaSubLevyMeasure_def α ▸ instSigmaFiniteAlphaStableLevyMeasure α _

/-- For `0 < α < 1`, `alphaSubLevyMeasure α` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_alphaSubLevyMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSubordinatorLevyMeasure (alphaSubLevyMeasure α) :=
  have hσ : 0 < α / Real.Gamma (1 - α) := div_pos hα0 (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  alphaSubLevyMeasure_def α ▸ isSubordinatorLevyMeasure_iff_finiteVariation.mpr
    ⟨isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure hα0 (by linarith) hσ,
      isFiniteVariationLevyMeasure_alphaStableLevyMeasure_of_lt_one hα0 hα1 hσ⟩

/-- Canonical `α`-stable subordinator `prmSubordinator (alphaSubLevyMeasure α)`. -/
def alphaSubordinator (α : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ := prmSubordinator (alphaSubLevyMeasure α)

/-- Definitional unfolding of `alphaSubordinator`. -/
theorem alphaSubordinator_def (α : ℝ) :
    alphaSubordinator α = prmSubordinator (alphaSubLevyMeasure α) := by rfl

/-- Laplace exponent of `alphaSubLevyMeasure α`: `∫ x in Ioi 0, (1 - exp (-s * x)) ∂ν = s ^ α`. -/
theorem integral_Ioi_one_sub_exp_alphaSubLevyMeasure {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 ≤ s) : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-s * x)) ∂alphaSubLevyMeasure α = s ^ α := by
  let c := α / Real.Gamma (1 - α); have hΓ := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  rw [alphaSubLevyMeasure_def, alphaStableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (measurable_alphaStableLevyDensity α
      c).ennreal_ofReal (ae_of_all _ fun _ ↦ by simp)]
  simp only [ENNReal.toReal_ofReal (alphaStableLevyDensity_nonneg α c _), smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs_pos; · simp [Real.zero_rpow hα0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [alphaStableLevyDensity_of_pos hα0
      (by linarith) (div_pos hα0 hΓ) hx, div_eq_mul_inv, ← Real.rpow_neg (mem_Ioi.mp hx).le,
      mul_assoc, neg_mul, ← Real.rpow_one (s * x)], integral_const_mul,
    TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow hs_pos hα0 hα1, div_one]
  field_simp [hα0.ne', hΓ.ne']

/-- Zero-drift subordinator law for `alphaSubordinator α` with `alphaSubLevyMeasure α`. -/
theorem hasZeroDriftSubordinatorLaw_alphaSubordinator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasZeroDriftSubordinatorLaw ((volume.restrict (Ioi (0 : ℝ))).prod
      (alphaSubLevyMeasure α)).poissonLaw (alphaSubordinator α) (alphaSubLevyMeasure α) :=
  hasZeroDriftSubordinatorLaw_prmSubordinator
    (isSubordinatorLevyMeasure_alphaSubLevyMeasure hα0 hα1)

/-- For `0 < α < 1`, `alphaSubordinator α` is a subordinator. -/
theorem isSubordinator_alphaSubordinator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSubordinator ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
      (alphaSubordinator α) := (hasZeroDriftSubordinatorLaw_alphaSubordinator hα0 hα1).1

/-- `alphaSubordinator α` has Bernstein Laplace exponent `s ↦ s ^ α`. -/
theorem hasSubordinatorLaplaceExponent_alphaSubordinator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSubordinatorLaplaceExponent ((volume.restrict (Ioi (0 : ℝ))).prod
      (alphaSubLevyMeasure α)).poissonLaw (alphaSubordinator α) (fun s : ℝ ↦ s ^ α) :=
  have h := (hasZeroDriftSubordinatorLaw_alphaSubordinator hα0 hα1).hasSubordinatorLaplaceExponent
  hasSubordinatorLaplaceExponent_iff.mpr ⟨h.isSubordinator, h.isBernsteinFunction.congr
    fun _ hs ↦ (integral_Ioi_one_sub_exp_alphaSubLevyMeasure hα0 hα1 hs).symm, by simp
    [Real.zero_rpow hα0.ne'], fun _ ht _ hs ↦ by rw [h.integral_exp_neg_mul ht hs,
    integral_Ioi_one_sub_exp_alphaSubLevyMeasure hα0 hα1 hs]⟩

/-- At any `t ≥ 0`, `alphaSubordinator α t` has law `stableSubMeasure (2 * α) t`. -/
theorem hasLaw_alphaSubordinator {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    HasLaw (alphaSubordinator α t) (stableSubMeasure (2 * α) t)
      (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw) := by
  have hexp := hasSubordinatorLaplaceExponent_alphaSubordinator hα0 hα1
  have hmeas := hexp.isSubordinator.1.measurable_eval ht
  have := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
    hexp.isSubordinator.1.isProbabilityMeasure
  have ⟨h2α0, h2α2⟩ : 0 < 2 * α ∧ 2 * α < 2 := ⟨by linarith, by linarith⟩
  have := isProbabilityMeasure_stableSubMeasure h2α0 h2α2 t
  refine ⟨hmeas.aemeasurable, ext_of_laplace_nonneg (Measure.map_apply hmeas measurableSet_Iio ▸
    measure_mono_null (fun _ hη ↦ not_lt_of_ge (hexp.isSubordinator.nonneg _ ht) hη) measure_empty)
    (stableSubMeasure_Iio_zero h2α0 h2α2 t) fun u hu ↦ ?_⟩
  rw [integral_map hmeas.aemeasurable (by fun_prop), hexp.integral_exp_neg_mul ht hu]
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [stableSubMeasure_zero h2α0 h2α2]
  simpa [integral_stableSubMeasure_eq_setIntegral h2α0 h2α2 ht_pos, neg_mul,
    show (2 * α) / 2 = α by ring] using (laplace_stableSubDensity h2α0 h2α2 ht_pos hu).symm

end AlphaSubordinator

section InverseStableDensityAndMeasure

/-- Probability density of the inverse `α`-stable subordinator at time `t` evaluated at `u`. -/
def inverseStableDensity (α t u : ℝ) : ℝ :=
  if 0 < t ∧ 0 ≤ u then t ^ (-α) * Real.mWright α (u / t ^ α) else 0

/-- Definitional unfolding of `inverseStableDensity`. -/
theorem inverseStableDensity_def (α t u : ℝ) : inverseStableDensity α t u =
    if 0 < t ∧ 0 ≤ u then t ^ (-α) * Real.mWright α (u / t ^ α) else 0 := by rfl

/-- Explicit Mainardi--Wright formula for `inverseStableDensity α t u` on `t > 0`, `u ≥ 0`. -/
@[simp, grind =] theorem inverseStableDensity_of_pos {α t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    inverseStableDensity α t u = t ^ (-α) * Real.mWright α (u / t ^ α) := by
  rw [inverseStableDensity_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨ht, hu⟩).elim]

/-- Vanishing of `inverseStableDensity α t u` when `t ≤ 0`. -/
@[simp, grind =] theorem inverseStableDensity_of_nonpos_left {α t u : ℝ} (ht : t ≤ 0) :
    inverseStableDensity α t u = 0 := by rw [inverseStableDensity_def]; simp [ht]

/-- Vanishing of `inverseStableDensity α t u` when `u < 0`. -/
@[simp, grind =] theorem inverseStableDensity_of_neg_right {α t u : ℝ} (hu : u < 0) :
    inverseStableDensity α t u = 0 := by rw [inverseStableDensity_def]; simp [hu]

private lemma measurable_uncurry_inverseStableDensity (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ inverseStableDensity α p.1 p.2) := by
  have hm : Measurable (fun x : ℝ ↦ Real.mWright α x) := by
    simp_rw [Real.mWright_apply]
    exact measurable_const.mul (Measurable.tsum fun _ ↦ by fun_prop)
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le
    measurable_const measurable_snd)) ((measurable_fst.pow_const _).mul (hm.comp
      (measurable_snd.div (measurable_fst.pow_const _)))) measurable_const

/-- Measurability of `inverseStableDensity α t`. -/
@[fun_prop] theorem measurable_inverseStableDensity (α t : ℝ) :
    Measurable (inverseStableDensity α t) :=
  (measurable_uncurry_inverseStableDensity α).comp (measurable_const.prodMk measurable_id)

/-- Nonnegativity of `inverseStableDensity α t u` for `0 < α < 1`. -/
theorem inverseStableDensity_nonneg {α t u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ inverseStableDensity α t u := by
  rw [inverseStableDensity_def]; split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg h.1.le _)
      (Real.mWright_nonneg hα0 hα1 (div_nonneg h.2 (Real.rpow_nonneg h.1.le _)))
  · exact le_rfl

/-- Strict positivity of `inverseStableDensity α t u` for `0 < α < 1`, `t > 0`, `u ≥ 0`. -/
theorem inverseStableDensity_pos {α t u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hu : 0 ≤ u) : 0 < inverseStableDensity α t u :=
  (inverseStableDensity_of_pos ht hu).symm ▸ mul_pos (Real.rpow_pos_of_pos ht _)
    (Real.mWright_pos_of_nonneg hα0 hα1 (div_nonneg hu (Real.rpow_nonneg ht.le _)))

/-- Value of `inverseStableDensity α t 0` for `0 < α < 1` and `t > 0`. -/
theorem inverseStableDensity_zero_right {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    inverseStableDensity α t 0 = t ^ (-α) / Real.Gamma (1 - α) := by
  rw [inverseStableDensity_of_pos ht le_rfl, zero_div, Real.mWright_zero_eq_inv_gamma hα0 hα1,
    div_eq_mul_inv]

/-- Joint continuity of `(t, u) ↦ inverseStableDensity α t u` on `(0, ∞) × [0, ∞)`. -/
theorem continuousOn_inverseStableDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ inverseStableDensity α p.1 p.2) (Ioi 0 ×ˢ Ici 0) :=
  have hrp (e : ℝ) : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ e) (Ioi 0 ×ˢ Ici 0) :=
    continuousOn_fst.rpow_const fun _ hp ↦ Or.inl hp.1.ne'
  ((hrp (-α)).mul ((Real.continuous_mWright hα0 hα1).comp_continuousOn (continuousOn_snd.div
    (hrp α) fun _ hp ↦ (Real.rpow_pos_of_pos hp.1 _).ne'))).congr fun _ hp ↦
    inverseStableDensity_of_pos hp.1 hp.2

/-- Joint `C^∞` smoothness of `(t, u) ↦ inverseStableDensity α t u` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_inverseStableDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ inverseStableDensity α p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
  have hrp (e : ℝ) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ e) (Ioi 0 ×ˢ Ioi 0) :=
    contDiff_fst.contDiffOn.rpow_const_of_ne fun _ hp ↦ hp.1.ne'
  ((hrp (-α)).mul ((Real.contDiff_mWright hα0 hα1).comp_contDiffOn
    (contDiff_snd.contDiffOn.div (hrp α) fun _ hp ↦ (Real.rpow_pos_of_pos hp.1 _).ne'))).congr
    fun _ hp ↦ inverseStableDensity_of_pos hp.1 hp.2.le

private lemma inverseStableDensity_eq_pdf {α t u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    inverseStableDensity α t u = (t / α) * u ^ (-1 - 1 / α) * TauCeti.Probability.stablePDFReal
      α 1 (stableSubScale (2 * α) 1) (stableSubLoc (2 * α) 1) (t * u ^ (-1 / α)) := by
  have hpdf (x : ℝ) : stableSubDensity (2 * α) 1 x = TauCeti.Probability.stablePDFReal α 1
      (stableSubScale (2 * α) 1) (stableSubLoc (2 * α) 1) x := by
    simp [stableSubDensity_def, show (2 * α) / 2 = α by ring]
  rcases le_or_gt t 0 with ht | ht
  · rw [inverseStableDensity_of_nonpos_left ht, ← hpdf, stableSubDensity_of_nonpos_right
      (by linarith) (by linarith) 1 (mul_nonpos_of_nonpos_of_nonneg ht (by positivity)), mul_zero]
  · rw [inverseStableDensity_of_pos ht hu.le,
      Real.rpow_neg_mul_mWright_eq_stableSubDensity hα0 hα1 ht hu, hpdf]

/-- Global `C^∞` smoothness in `t ∈ ℝ` of `t ↦ inverseStableDensity α t u` for fixed `u > 0`. -/
theorem contDiff_inverseStableDensity_time {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ inverseStableDensity α t u) := by
  simp_rw [inverseStableDensity_eq_pdf hα0 hα1 hu]
  exact (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ (t / α) * u ^ (-1 - 1 / α))).mul
    ((TauCeti.Probability.contDiff_stablePDFReal α 1 _ _).comp (by fun_prop))

/-- Boundary limit at `u → 0+`: `inverseStableDensity α t u → t ^ (-α) / Real.Gamma (1 - α)`. -/
theorem tendsto_inverseStableDensity_zero {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    Tendsto (inverseStableDensity α t) (𝓝[>] 0) (𝓝 (t ^ (-α) / Real.Gamma (1 - α))) := by
  simpa only [ContinuousWithinAt, Function.comp_def, id_eq,
      inverseStableDensity_zero_right hα0 hα1 ht]
    using (((continuousOn_inverseStableDensity hα0 hα1).comp (continuousOn_const.prodMk
      continuousOn_id) fun _ hu ↦ ⟨ht, hu⟩) 0 le_rfl).mono Ioi_subset_Ici_self

/-- Marginal probability measure of the inverse `α`-stable subordinator at time `t`. -/
def inverseStableMeasure (α t : ℝ) : Measure ℝ :=
  if 0 < t then volume.withDensity (fun u ↦ ENNReal.ofReal (inverseStableDensity α t u))
  else Measure.dirac 0

/-- Definitional unfolding of `inverseStableMeasure`. -/
theorem inverseStableMeasure_def (α t : ℝ) : inverseStableMeasure α t =
    if 0 < t then volume.withDensity (fun u ↦ ENNReal.ofReal (inverseStableDensity α t u))
    else Measure.dirac 0 := by rfl

/-- Density representation of `inverseStableMeasure α t` for `t > 0`. -/
theorem inverseStableMeasure_of_pos {α t : ℝ} (ht : 0 < t) : inverseStableMeasure α t =
    volume.withDensity (fun u ↦ ENNReal.ofReal (inverseStableDensity α t u)) := by
  rw [inverseStableMeasure_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- At `t ≤ 0`, `inverseStableMeasure α t = Measure.dirac 0`. -/
@[simp, grind =] theorem inverseStableMeasure_of_nonpos {α t : ℝ} (ht : t ≤ 0) :
    inverseStableMeasure α t = Measure.dirac 0 := by rw [inverseStableMeasure_def]; simp [ht]

/-- `inverseStableMeasure α t` gives zero mass to `(-∞, 0)`. -/
theorem inverseStableMeasure_Iio_zero (α t : ℝ) : inverseStableMeasure α t (Iio 0) = 0 := by
  by_cases ht : 0 < t
  · rw [inverseStableMeasure_of_pos ht, withDensity_apply _ measurableSet_Iio,
      setLIntegral_congr_fun measurableSet_Iio fun u hu ↦ by
        rw [inverseStableDensity_of_neg_right hu, ENNReal.ofReal_zero], lintegral_zero]
  · simp [inverseStableMeasure_of_nonpos (not_lt.mp ht)]

/-- Integrability of `inverseStableDensity α t` on `(0, ∞)` for `0 < α < 1` and `t > 0`. -/
theorem integrableOn_inverseStableDensity_Ioi {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) : IntegrableOn (inverseStableDensity α t) (Ioi 0) :=
  ((((Real.integrableOn_mWright_Ioi hα0 hα1).integrable_indicator
    measurableSet_Ioi).comp_mul_left' (inv_pos.mpr (Real.rpow_pos_of_pos ht α)).ne').const_mul
    (t ^ (-α))).integrableOn.congr_fun (fun u hu ↦ by simp [mul_pos (inv_pos.mpr
      (Real.rpow_pos_of_pos ht α)) hu, inverseStableDensity_of_pos ht (mem_Ioi.mp hu).le,
      div_eq_inv_mul]) measurableSet_Ioi

/-- Normalization of `inverseStableDensity α t` on `(0, ∞)`. -/
theorem integral_inverseStableDensity_Ioi {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), inverseStableDensity α t u = 1 := by
  have htα := Real.rpow_pos_of_pos ht α
  have hcov := integral_comp_mul_left_Ioi (Real.mWright α) 0 (inv_pos.mpr htα)
  simp only [mul_zero, smul_eq_mul, inv_inv] at hcov
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [inverseStableDensity_of_pos ht
      (mem_Ioi.mp hu).le, div_eq_inv_mul], integral_const_mul, hcov,
    Real.integral_mWright_Ioi hα0 hα1, mul_one, Real.rpow_neg ht.le, inv_mul_cancel₀ htα.ne']

private lemma lintegral_inverseStableDensity_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) {s : Set ℝ} (hs : s ⊆ Ioi 0) : ∫⁻ u in s, ENNReal.ofReal
      (inverseStableDensity α t u) = ENNReal.ofReal (∫ u in s, inverseStableDensity α t u) :=
  (ofReal_integral_eq_lintegral_ofReal ((integrableOn_inverseStableDensity_Ioi hα0 hα1
    ht).mono_set hs) (ae_of_all _ fun _ ↦ inverseStableDensity_nonneg hα0 hα1)).symm

/-- For `0 < α < 1` and all `t : ℝ`, `inverseStableMeasure α t` is a probability measure. -/
theorem isProbabilityMeasure_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (inverseStableMeasure α t) := by
  by_cases ht : 0 < t
  · refine ⟨?_⟩
    rw [inverseStableMeasure_of_pos ht, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_congr_ae (g := (Ioi 0).indicator fun u ↦ ENNReal.ofReal
        (inverseStableDensity α t u)) ((ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ 0} =
        0)).mono fun u hu ↦ by rcases lt_or_gt_of_ne hu with h | h <;> simp [h, h.not_gt]),
      lintegral_indicator measurableSet_Ioi, lintegral_inverseStableDensity_eq hα0 hα1 ht
        Subset.rfl, integral_inverseStableDensity_Ioi hα0 hα1 ht, ENNReal.ofReal_one]
  · rw [inverseStableMeasure_of_nonpos (not_lt.mp ht)]; infer_instance

private lemma inverseStableMeasure_singleton {α t x : ℝ} (ht : 0 < t) :
    inverseStableMeasure α t {x} = 0 := by
  simp [inverseStableMeasure_of_pos ht, withDensity_apply _ (measurableSet_singleton x)]

private lemma inverseStableMeasure_Iic_of_nonpos {α t r : ℝ} (ht : 0 < t) (hr : r ≤ 0) :
    inverseStableMeasure α t (Iic r) = 0 :=
  measure_mono_null (fun _ hu ↦ (le_trans hu hr).eq_or_lt.symm.imp id id)
    (measure_union_null (inverseStableMeasure_Iio_zero α t) (inverseStableMeasure_singleton ht))

private lemma inverseStableMeasure_Iic_of_pos {α t r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) : inverseStableMeasure α t (Iic r) =
      ENNReal.ofReal (∫ u in Ioc (0 : ℝ) r, inverseStableDensity α t u) := by
  rw [le_antisymm (((measure_mono (show Iic r ⊆ Iic 0 ∪ Ioc 0 r from fun _ hx ↦
      (le_or_gt _ 0).imp id fun h0 ↦ ⟨h0, hx⟩)).trans (measure_union_le _ _)).trans_eq
      (by rw [inverseStableMeasure_Iic_of_nonpos ht le_rfl, zero_add]))
      (measure_mono Ioc_subset_Iic_self), inverseStableMeasure_of_pos ht, withDensity_apply _
      measurableSet_Ioc, lintegral_inverseStableDensity_eq hα0 hα1 ht Ioc_subset_Ioi_self]

/-- Self-similarity scaling of `inverseStableMeasure`: for `0 < α < 1` and `0 ≤ t`,
`(inverseStableMeasure α 1).map (fun u ↦ t ^ α * u) = inverseStableMeasure α t`. -/
theorem inverseStableMeasure_map_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    (inverseStableMeasure α 1).map (fun u ↦ t ^ α * u) = inverseStableMeasure α t := by
  have hP1 := isProbabilityMeasure_inverseStableMeasure (t := 1) hα0 hα1
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [Real.zero_rpow hα0.ne']
  have := isProbabilityMeasure_inverseStableMeasure (t := t) hα0 hα1
  have hm : Measurable (fun u : ℝ ↦ t ^ α * u) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hP1
  refine Measure.ext_of_Iic _ _ fun r ↦ ?_; have hc := Real.rpow_pos_of_pos ht_pos α
  rw [Measure.map_apply hm measurableSet_Iic,
    show (fun u : ℝ ↦ t ^ α * u) ⁻¹' Iic r = Iic (r / t ^ α) by ext u; simp [le_div_iff₀' hc]]
  rcases le_or_gt r 0 with hr | hr
  · rw [inverseStableMeasure_Iic_of_nonpos one_pos (div_nonpos_of_nonpos_of_nonneg hr hc.le),
      inverseStableMeasure_Iic_of_nonpos ht_pos hr]
  have hcov := intervalIntegral.integral_comp_mul_left (Real.mWright α)
    (inv_ne_zero hc.ne') (a := 0) (b := r)
  simp only [mul_zero, inv_inv, ← div_eq_inv_mul, smul_eq_mul] at hcov
  rw [inverseStableMeasure_Iic_of_pos hα0 hα1 one_pos, inverseStableMeasure_Iic_of_pos hα0 hα1
    ht_pos, setIntegral_congr_fun (g := Real.mWright α) measurableSet_Ioc fun _ hu ↦ by
    simp [inverseStableDensity_of_pos one_pos hu.1.le], ← intervalIntegral.integral_of_le
    (div_pos hr hc).le, ← one_mul (∫ x in _.._, _), ← inv_mul_cancel₀ hc.ne', mul_assoc, ← hcov,
    intervalIntegral.integral_of_le hr.le, ← Real.rpow_neg ht_pos.le, ← integral_const_mul]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ hv ↦
    (inverseStableDensity_of_pos ht_pos hv.1.le).symm

/-- Canonical inverse `α`-stable subordinator `firstHittingInverse (alphaSubordinator α)`. -/
def inverseStableSubordinator (α : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ :=
  firstHittingInverse (alphaSubordinator α)

/-- Definitional unfolding of `inverseStableSubordinator`. -/
theorem inverseStableSubordinator_def (α : ℝ) :
    inverseStableSubordinator α = firstHittingInverse (alphaSubordinator α) := by rfl

/-- Measurability of `inverseStableSubordinator α t` for `0 < α < 1` and all `t : ℝ`. -/
@[fun_prop] theorem measurable_inverseStableSubordinator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (t : ℝ) : Measurable (inverseStableSubordinator α t) :=
  inverseStableSubordinator_def α ▸
    (isSubordinator_alphaSubordinator hα0 hα1).measurable_firstHittingInverse t

/-- Marginal distribution of `inverseStableSubordinator α t` for `0 < α < 1` and `t ≥ 0`. -/
theorem hasLaw_inverseStableSubordinator {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    HasLaw (inverseStableSubordinator α t) (inverseStableMeasure α t)
      (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
  have hexp := hasSubordinatorLaplaceExponent_alphaSubordinator hα0 hα1
  have hsub := hexp.isSubordinator; have hmeas := measurable_inverseStableSubordinator hα0 hα1 t
  have ⟨h2α0, h2α2⟩ : 0 < 2 * α ∧ 2 * α < 2 := ⟨by linarith, by linarith⟩
  have hDr0 {r : ℝ} (hr : 0 < r) (x : ℝ) : P {η | alphaSubordinator α r η = x} = 0 := by
    rw [show {η | alphaSubordinator α r η = x} = alphaSubordinator α r ⁻¹' {x} from rfl,
      ← Measure.map_apply (hsub.1.measurable_eval hr.le) (measurableSet_singleton x),
      (hasLaw_alphaSubordinator hα0 hα1 hr.le).map_eq, stableSubMeasure_eq_withDensity h2α0 h2α2 hr]
    simp [withDensity_apply _ (measurableSet_singleton x)]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [inverseStableMeasure_of_nonpos le_rfl]; refine hasLaw_dirac_of_ae_eq ?_
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ ae_iff.mpr <| measure_mono_null (fun η hη ↦
      le_antisymm (not_lt.mp hη) (hsub.nonneg η (by positivity)))
      (hDr0 (by positivity : (0 : ℝ) < 1 / (n + 1)) 0)] with η hη
    exact le_antisymm (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat <|
      Filter.Eventually.of_forall fun n ↦ firstHittingInverse_le_of_lt le_rfl (by positivity)
        (hη n)) (firstHittingInverse_nonneg _ _ _)
  have := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hsub.1.isProbabilityMeasure
  have := isProbabilityMeasure_inverseStableMeasure (t := t) hα0 hα1
  refine ⟨hmeas.aemeasurable, Measure.ext_of_Iic _ _ fun r ↦ ?_⟩
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hae_ex : ∀ᵐ η ∂P, ∃ u ≥ 0, t < alphaSubordinator α u η := by
    filter_upwards [hexp.ae_tendsto_atTop ⟨1, one_pos, by simp⟩] with η hη
    obtain ⟨R, hR⟩ := (tendsto_atTop_atTop.mp hη) (t + 1)
    exact ⟨max R 0, le_max_right _ _, by linarith [hR (max R 0) (le_max_left _ _)]⟩
  rcases le_or_gt r 0 with hr | hr
  · rw [inverseStableMeasure_Iic_of_nonpos ht_pos hr]
    refine measure_mono_null ?_ (ae_iff.mp hae_ex)
    intro η hη hex; rw [mem_preimage, mem_Iic] at hη
    have hle := le_apply_firstHittingInverse (hsub.1.isCadlag η) (hsub.monotoneOn η) ht hex
    rw [← inverseStableSubordinator_def, le_antisymm (hη.trans hr)
      (firstHittingInverse_nonneg _ _ _), hsub.1.zero_apply η] at hle; linarith
  have heq : P (inverseStableSubordinator α t ⁻¹' Iic r) = P (alphaSubordinator α r ⁻¹' Ioi t) :=
    measure_congr <| (hae_ex.and (ae_iff.mpr (by simpa using hDr0 hr t))).mono fun η ⟨hex, hη⟩ ↦
      ⟨fun hle ↦ lt_of_le_of_ne ((le_apply_firstHittingInverse (hsub.1.isCadlag η)
        (hsub.monotoneOn η) ht hex).trans (hsub.monotoneOn η (firstHittingInverse_nonneg _ _ _)
          hr.le hle)) (Ne.symm hη), fun hgt ↦ firstHittingInverse_le_of_lt ht hr.le hgt⟩
  rw [heq, ← Measure.map_apply (hsub.1.measurable_eval hr.le) measurableSet_Ioi,
    (hasLaw_alphaSubordinator hα0 hα1 hr.le).map_eq, ← stableSubMeasure_map_scale h2α0 h2α2 hr,
    Measure.map_apply (by fun_prop) measurableSet_Ioi, show (fun s : ℝ ↦ r ^ (2 / (2 * α)) * s)
      ⁻¹' Ioi t = Ioi (t * r ^ (-1 / α)) by ext s; simp [show (2 : ℝ) / (2 * α) = 1 / α by ring,
      mul_comm _ s, ← div_lt_iff₀ (Real.rpow_pos_of_pos hr _), div_eq_mul_inv,
      Real.rpow_neg hr.le], stableSubMeasure_eq_withDensity h2α0 h2α2 one_pos, withDensity_apply _
      measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal (integrable_stableSubDensity (2 * α)
      1).integrableOn (ae_of_all _ fun _ ↦ stableSubDensity_nonneg _ _ _),
    inverseStableMeasure_Iic_of_pos hα0 hα1 ht_pos, integral_Ioc_eq_integral_Ioo]
  congr 1; let φ : ℝ → ℝ := fun u ↦ t * u ^ (-1 / α)
  have hanti : StrictAntiOn φ (Ioi 0) := fun _ hx _ _ hxy ↦ mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg hx hxy (div_neg_of_neg_of_pos neg_one_lt_zero hα0)) ht_pos
  have hinv {s : ℝ} (hs0 : 0 < s) : φ ((s / t) ^ (-α)) = s := by
    simp [φ, ← Real.rpow_mul (div_pos hs0 ht_pos).le, show (-α) * (-1 / α) = 1 by field_simp,
      mul_div_cancel₀ _ ht_pos.ne']
  rw [← show φ '' Ioo (0 : ℝ) r = Ioi (t * r ^ (-1 / α)) from Subset.antisymm
      (fun _ ⟨_, hu, he⟩ ↦ he ▸ hanti hu.1 hr hu.2) (fun s hs ↦
        have hs0 : 0 < s := (mul_pos ht_pos (by positivity)).trans hs
        ⟨(s / t) ^ (-α), ⟨by positivity, (hanti.lt_iff_gt hr (mem_Ioi.mpr (by positivity))).mp <|
          by change φ r < φ ((s / t) ^ (-α)); rwa [hinv hs0]⟩, hinv hs0⟩),
    integral_image_eq_integral_abs_deriv_smul (f' := fun u : ℝ ↦ -(t / α * u ^ (-1 - 1 / α)))
      measurableSet_Ioo (fun u hu ↦ (((Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
        (p := -1 / α)).const_mul t).hasDerivWithinAt).congr_deriv (by
        rw [show -1 / α - 1 = -1 - 1 / α by ring]; ring)) (hanti.injOn.mono Ioo_subset_Ioi_self)]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    rw [smul_eq_mul, abs_neg, abs_of_pos (mul_pos (div_pos ht_pos hα0)
        (Real.rpow_pos_of_pos hu.1 _)), inverseStableDensity_of_pos ht_pos hu.1.le,
      Real.rpow_neg_mul_mWright_eq_stableSubDensity hα0 hα1 ht_pos hu.1]

end InverseStableDensityAndMeasure

section MomentsMGFAndRLPDE

private lemma mul_isd_one_ae {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (f : ℝ → ℝ) :
    (fun x : ℝ ↦ (ENNReal.ofReal (inverseStableDensity α 1 x)).toReal * f (t ^ α * x)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.mWright α x * f (t ^ α * x)) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton 0)] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h, h.not_gt]
  · simp [h, h.le, ENNReal.toReal_ofReal (Real.mWright_nonneg hα0 hα1 h.le)]

private lemma integrable_inverseStableMeasure_iff {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) : Integrable f (inverseStableMeasure α t) ↔
      IntegrableOn (fun x : ℝ ↦ Real.mWright α x * f (t ^ α * x)) (Ioi 0) := by
  rw [← inverseStableMeasure_map_scale hα0 hα1 ht.le, integrable_map_measure
      hf.aestronglyMeasurable (by fun_prop : Measurable _).aemeasurable,
    inverseStableMeasure_of_pos one_pos, integrable_withDensity_iff_integrable_smul'
      (measurable_inverseStableDensity α 1).ennreal_ofReal (ae_of_all _ fun _ ↦ by simp),
    ← integrable_indicator_iff measurableSet_Ioi]
  simpa [smul_eq_mul] using integrable_congr (mul_isd_one_ae hα0 hα1 f)

private lemma integral_inverseStableMeasure_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) : ∫ u, f u ∂inverseStableMeasure α t =
      ∫ x in Ioi (0 : ℝ), Real.mWright α x * f (t ^ α * x) := by
  rw [← inverseStableMeasure_map_scale hα0 hα1 ht.le, integral_map (by fun_prop :
      Measurable _).aemeasurable hf.aestronglyMeasurable, inverseStableMeasure_of_pos one_pos,
    integral_withDensity_eq_integral_toReal_smul (measurable_inverseStableDensity α
      1).ennreal_ofReal (ae_of_all _ fun _ ↦ by simp), ← integral_indicator measurableSet_Ioi]
  simpa [smul_eq_mul] using integral_congr_ae (mul_isd_one_ae hα0 hα1 f)

/-- Fractional moment integrability for `inverseStableMeasure α t`. -/
theorem integrable_rpow_inverseStableMeasure {α t r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hr : -1 < r) : Integrable (fun u : ℝ ↦ u ^ r) (inverseStableMeasure α t) :=
  (integrable_inverseStableMeasure_iff hα0 hα1 ht (by fun_prop)).mpr <| IntegrableOn.congr_fun
    ((Real.integrableOn_rpow_mul_mWright_Ioi hα0 hα1 hr).const_mul ((t ^ α) ^ r)) (fun _ hx ↦
      by rw [Real.mul_rpow (Real.rpow_pos_of_pos ht α).le (mem_Ioi.mp hx).le]; ring)
    measurableSet_Ioi

/-- Fractional moments of `inverseStableMeasure α t` for `0 < α < 1`, `t > 0`, and `r > -1`. -/
theorem integral_rpow_inverseStableMeasure {α t r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hr : -1 < r) : ∫ u, u ^ r ∂inverseStableMeasure α t =
      t ^ (α * r) * Real.Gamma (r + 1) / Real.Gamma (α * r + 1) := by
  rw [integral_inverseStableMeasure_eq hα0 hα1 ht (by fun_prop), setIntegral_congr_fun
      (g := fun x ↦ (t ^ α) ^ r * (x ^ r * Real.mWright α x)) measurableSet_Ioi fun _ hx ↦
        by rw [Real.mul_rpow (Real.rpow_pos_of_pos ht α).le (mem_Ioi.mp hx).le]; ring,
    integral_const_mul, Real.integral_rpow_mul_mWright_Ioi_of_neg_one_lt hα0 hα1 hr,
    ← Real.rpow_mul ht.le]
  ring_nf

/-- Expectation of `inverseStableMeasure α t` for `0 < α < 1` and `t ≥ 0`. -/
theorem integral_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    ∫ u, u ∂inverseStableMeasure α t = t ^ α / Real.Gamma (α + 1) := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [Real.zero_rpow hα0.ne']
  simpa [show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two] using
    integral_rpow_inverseStableMeasure hα0 hα1 ht_pos (r := 1) (by linarith)

/-- Second moment of `inverseStableMeasure α t` for `0 < α < 1` and `t ≥ 0`. -/
theorem integral_sq_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    ∫ u, u ^ 2 ∂inverseStableMeasure α t = 2 * t ^ (2 * α) / Real.Gamma (2 * α + 1) := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [Real.zero_rpow (by linarith : 2 * α ≠ 0)]
  simpa [Real.rpow_two, show (2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, mul_comm, mul_div_assoc] using
    integral_rpow_inverseStableMeasure hα0 hα1 ht_pos (r := 2) (by linarith)

/-- Exponential integrability of `u ↦ exp (w * u)` under `inverseStableMeasure α t`. -/
theorem integrable_exp_mul_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (w * u)) (inverseStableMeasure α t) := by
  by_cases ht : 0 < t
  · exact (integrable_inverseStableMeasure_iff hα0 hα1 ht (by fun_prop)).mpr
      ((Real.integrableOn_exp_mul_mWright_Ioi hα0 hα1 (w * t ^ α)).congr_fun
        (fun _ _ ↦ by ring_nf) measurableSet_Ioi)
  · rw [inverseStableMeasure_of_nonpos (not_lt.mp ht)]; exact integrable_dirac (by simp)

/-- Exponential integrability of `u ↦ exp (r * |u|)` under `inverseStableMeasure α t`. -/
theorem integrable_exp_abs_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (r * |u|)) (inverseStableMeasure α t) := by
  refine ((integrable_exp_mul_inverseStableMeasure (t := t) hα0 hα1 |r|).add
    (integrable_exp_mul_inverseStableMeasure (t := t) hα0 hα1 (-|r|))).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self r) (abs_nonneg u))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 u with hu | hu
  · simpa [abs_of_nonneg hu] using le_add_of_le_of_nonneg hle (Real.exp_pos _).le
  · simpa [abs_of_nonpos hu, mul_neg] using le_add_of_nonneg_of_le (Real.exp_pos _).le hle

/-- `id` lies in `L^q(inverseStableMeasure α t)` for every finite `q : ℝ≥0∞`. -/
theorem memLp_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0∞} (hq : q ≠ ⊤) : MemLp id q (inverseStableMeasure α t) :=
  ENNReal.coe_toNNReal hq ▸ memLp_of_mem_interior_integrableExpSet (by
    rw [show integrableExpSet id (inverseStableMeasure α t) = univ from
      eq_univ_iff_forall.mpr (integrable_exp_mul_inverseStableMeasure hα0 hα1), interior_univ]
    trivial) q.toNNReal

/-- Variance of `inverseStableMeasure α t` for `0 < α < 1` and `t ≥ 0`. -/
theorem variance_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    Var[id; inverseStableMeasure α t] =
      t ^ (2 * α) * (2 / Real.Gamma (2 * α + 1) - (Real.Gamma (α + 1))⁻¹ ^ 2) := by
  have := isProbabilityMeasure_inverseStableMeasure (t := t) hα0 hα1
  rw [variance_eq_sub (memLp_inverseStableMeasure hα0 hα1 (by simp))]
  change (∫ u, u ^ 2 ∂inverseStableMeasure α t) - (∫ u, u ∂inverseStableMeasure α t) ^ 2 = _
  rw [integral_sq_inverseStableMeasure hα0 hα1 ht, integral_inverseStableMeasure hα0 hα1 ht,
    div_pow, ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht, mul_comm α (2 : ℕ)]; norm_num; ring

/-- Strict positivity of `Var[id; inverseStableMeasure α t]` for `0 < α < 1` and `t > 0`. -/
theorem variance_inverseStableMeasure_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < Var[id; inverseStableMeasure α t] := by
  have := isProbabilityMeasure_inverseStableMeasure (t := t) hα0 hα1
  refine lt_of_le_of_ne (variance_nonneg id _) fun heq ↦ (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ?_
  have h := ae_eq_integral_of_variance_eq_zero (memLp_inverseStableMeasure hα0 hα1 (by simp))
    heq.symm
  exact ((prob_compl_eq_zero_iff (measurableSet_singleton _)).mp (ae_iff.mp h)).symm.trans
    (inverseStableMeasure_singleton ht)

/-- Real Mittag--Leffler moment generating function of `inverseStableMeasure α t`. -/
theorem integral_exp_mul_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 ≤ t) (w : ℝ) :
    ∫ u, Real.exp (w * u) ∂inverseStableMeasure α t = Real.mittagLefflerOne α (w * t ^ α) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow hα0.ne', Real.mittagLefflerOne_zero]
  exact (integral_inverseStableMeasure_eq hα0 hα1 ht_pos (by fun_prop)).trans <|
    (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf).trans
      (Real.integral_exp_mul_mWright_Ioi_eq_mittagLefflerOne hα0 hα1 (w * t ^ α))

/-- Complex Mittag--Leffler moment generating function of `inverseStableMeasure α t`. -/
theorem integral_cexp_mul_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 ≤ t) (z : ℂ) : ∫ u, Complex.exp (z * u) ∂inverseStableMeasure α t =
      Complex.mittagLefflerOne α (z * (t ^ α : ℝ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow hα0.ne', Complex.mittagLefflerOne_zero]
  let F : ℕ → ℝ → ℂ := fun m u ↦ (z * u) ^ m / (m.factorial : ℂ)
  have hae : ∀ᵐ u ∂inverseStableMeasure α t, 0 ≤ u :=
    ae_iff.mpr (measure_mono_null (fun _ ↦ not_le.mp) (inverseStableMeasure_Iio_zero α t))
  have hnorm (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : ‖F m u‖ = ‖z‖ ^ m / m.factorial * u ^ (m : ℝ) := by
    simp [F, Real.norm_of_nonneg hu, Real.rpow_natCast]; ring
  have hrm (m : ℕ) : (∫ u, u ^ (m : ℝ) ∂inverseStableMeasure α t) / m.factorial =
      (t ^ α) ^ m / Real.Gamma (α * m + 1) := by
    rw [integral_rpow_inverseStableMeasure hα0 hα1 ht_pos (by linarith),
      Real.Gamma_nat_eq_factorial, ← Real.rpow_natCast (t ^ α) m, ← Real.rpow_mul ht_pos.le,
      mul_comm α m]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm (fun m ↦
    ((integrable_rpow_inverseStableMeasure hα0 hα1 ht_pos (by linarith)).const_mul _).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable (hae.mono fun _ hu ↦ (hnorm m hu).le))
    ((by simpa [Complex.norm_mul] using (Real.hasSum_mittagLeffler hα0 1 (‖z‖ * t ^ α)).summable :
      Summable fun m : ℕ ↦ (‖z‖ * t ^ α) ^ m / Real.Gamma (α * m + 1)).congr fun m ↦ by
      rw [integral_congr_ae (hae.mono fun _ hu ↦ hnorm m hu), integral_const_mul, div_mul_comm,
        hrm m, mul_pow]; ring)
  simp_rw [fun u ↦ show (∑' m : ℕ, F m u) = Complex.exp (z * u) from congrFun
    Complex.exp_eq_exp_ℂ (z * u) ▸ (NormedSpace.expSeries_div_hasSum_exp (z * u)).tsum_eq,
    fun m ↦ show (∫ u, F m u ∂inverseStableMeasure α t) = (z * (t ^ α : ℝ)) ^ m /
      Complex.Gamma ((α : ℂ) * m + 1) by
      simp_rw [fun u : ℝ ↦ show F m u = (z ^ m / m.factorial) * ((u ^ (m : ℝ) : ℝ) : ℂ) by
        simp [F, mul_pow, Real.rpow_natCast]; ring, integral_const_mul, integral_complex_ofReal]
      rw [div_mul_eq_mul_div, mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div, hrm m]
      push_cast; rw [← Complex.Gamma_ofReal, show ((α * (m : ℝ) + 1 : ℝ) : ℂ) = (α : ℂ) * m + 1
        by push_cast; ring, mul_pow, mul_div_assoc']] at hsum
  exact Complex.mittagLefflerOne_def α _ ▸
    hsum.unique (Complex.hasSum_mittagLeffler (by simpa using hα0) 1 (z * (t ^ α : ℝ)))

private lemma norm_exp_mul_le {c x B : ℝ} (hx : |x| ≤ B) : ‖Real.exp c * x‖ ≤ Real.exp c * B := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le

private lemma aesm_exp_mul_isd {α : ℝ} (s u : ℝ) : AEStronglyMeasurable
    (fun t : ℝ ↦ Real.exp (-s * t) * inverseStableDensity α t u) (volume.restrict (Ioi 0)) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
    ((measurable_uncurry_inverseStableDensity α).comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable

private lemma integrable_exp_neg_mul_isd_prod {α s r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * inverseStableDensity α p.1
      p.2) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) r))) := by
  have hG : Measurable fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * inverseStableDensity α p.1 p.2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
      (measurable_uncurry_inverseStableDensity α)
  have hint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hG.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr <|
    (MeasureTheory.lintegral_prod _ hG.eNorm.aemeasurable).trans_lt <| (lintegral_mono_ae
      (g := fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)).trans_lt hint⟩
  simp_rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (inverseStableDensity_nonneg hα0
    hα1)), ENNReal.ofReal_mul (Real.exp_pos _).le, lintegral_const_mul _
    (measurable_inverseStableDensity α t).ennreal_ofReal]
  exact mul_le_of_le_one_right' ((lintegral_mono_set Ioc_subset_Ioi_self).trans_eq <| by
    rw [lintegral_inverseStableDensity_eq hα0 hα1 ht Subset.rfl,
      integral_inverseStableDensity_Ioi hα0 hα1 ht, ENNReal.ofReal_one])

/-- Time Laplace transform of `inverseStableDensity α · u` for `0 < α < 1`, `u > 0`, `s > 0`. -/
theorem laplace_inverseStableDensity_time {α u s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (hs : 0 < s) : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      inverseStableDensity α t u = s ^ (α - 1) * Real.exp (-u * s ^ α) := by
  let φ : ℝ → ℝ := fun v ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * inverseStableDensity α t v
  have ⟨h2α0, h2α2⟩ : 0 < 2 * α ∧ 2 * α < 2 := ⟨by linarith, by linarith⟩
  have hsc := stableSubScale_pos h2α0 h2α2 one_pos
  have hΓ := Real.Gamma_pos_of_pos (inv_pos.mpr hα0)
  have hcont_φ : ContinuousOn φ (Ioi 0) := fun v (hv : 0 < v) ↦ by
    have hv2 : 0 < v / 2 := half_pos hv
    let C := Real.Gamma α⁻¹ / (Real.pi * α * stableSubScale (2 * α) 1) *
      (v / 2) ^ (-1 - 1 / α) / α
    refine (continuousAt_of_dominated (Filter.Eventually.of_forall (aesm_exp_mul_isd s))
      (eventually_nhds_iff.mpr ⟨Ioi (v / 2), fun w hw ↦ ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ norm_exp_mul_le (B := C * t) ?_, isOpen_Ioi, half_lt_self hv⟩)
      (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := s) (by norm_num) hs).const_mul
        C).congr (Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]; ring))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (continuousOn_const.mul
        ((continuousOn_inverseStableDensity hα0 hα1).comp (continuousOn_const.prodMk
          continuousOn_id) fun _ hw ↦ ⟨ht, (mem_Ioi.mp hw).le⟩) v hv).continuousAt
        (isOpen_Ioi.mem_nhds hv))).continuousWithinAt
    have ht0 : 0 < t := ht
    have hs1 := stableSubDensity_le h2α0 h2α2 one_pos (t * w ^ (-1 / α))
    rw [show (2 * α) / 2 = α by ring] at hs1; rw [abs_of_nonneg (inverseStableDensity_nonneg hα0
      hα1), inverseStableDensity_of_pos ht (hv2.trans_le hw.le).le,
      Real.rpow_neg_mul_mWright_eq_stableSubDensity hα0 hα1 ht (hv2.trans_le hw.le)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv2 hw.le
      (by linarith [one_div_pos.mpr hα0])) (by positivity)) hs1 (stableSubDensity_nonneg _ _ _)
      (by positivity)).trans_eq (by ring)
  have hcdf (r : ℝ) (hr : 0 < r) : ∫ v in (0 : ℝ)..r, φ v = (1 - Real.exp (-r * s ^ α)) / s := by
    have hlap := (hasSubordinatorLaplaceExponent_alphaSubordinator hα0
      hα1).laplace_cdf_firstHittingInverse ⟨1, one_pos, by simp⟩ hr.le hs
    simp_rw [← inverseStableSubordinator_def] at hlap; rw [intervalIntegral.integral_of_le hr.le]
    refine (integral_integral_swap (f := fun t v ↦ Real.exp (-s * t) * inverseStableDensity α t v)
      (integrable_exp_neg_mul_isd_prod (r := r) hα0 hα1 hs)).symm.trans
      ((setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).trans hlap)
    rw [integral_const_mul, Measure.real_def, show {η | inverseStableSubordinator α t η ≤ r} =
        inverseStableSubordinator α t ⁻¹' Iic r from rfl, ← Measure.map_apply
        (measurable_inverseStableSubordinator hα0 hα1 t) measurableSet_Iic,
      (hasLaw_inverseStableSubordinator hα0 hα1 ht.le).map_eq, inverseStableMeasure_Iic_of_pos hα0
        hα1 ht, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        inverseStableDensity_nonneg hα0 hα1)]
  exact (intervalIntegral.integral_hasDerivAt_right ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      hu.le).mpr (integrable_exp_neg_mul_isd_prod (r := u) hα0 hα1 hs).integral_prod_right)
    (hcont_φ.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hcont_φ.continuousAt
    (Ioi_mem_nhds hu)) |>.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hu) fun r hr ↦
    (hcdf r hr).symm)).unique <| (((hasDerivAt_const u (1 : ℝ)).sub
    (((hasDerivAt_id u).neg.mul_const (s ^ α)).exp)).div_const s).congr_deriv (by
      rw [show (-id) u = -u from rfl, neg_one_mul, zero_sub, mul_neg, neg_neg, mul_div_assoc,
        Real.rpow_sub_one hs.ne', mul_comm])

private lemma bound_cd_Icc (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc a b, |f x| ≤ C ∧ |deriv f x| ≤ C :=
  let ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
  let ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  ⟨max (max C₀ C₁) 0, le_max_right _ _, fun x hx ↦ ⟨(hC₀ x hx).trans ((le_max_left _ _).trans
    (le_max_left _ _)), (hC₁ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

private lemma bound_inverseStableDensity_time_and_deriv {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) : ∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
    |inverseStableDensity α t u| ≤ C ∧ |deriv (fun s ↦ inverseStableDensity α s u) t| ≤ C := by
  have hmcd := Real.contDiff_mWright hα0 hα1
  obtain ⟨C, _, hC⟩ := bound_cd_Icc 0 1
    ((contDiff_inverseStableDensity_time hα0 hα1 hu).of_le (by simp))
  obtain ⟨K, _, hK⟩ := bound_cd_Icc 0 u (hmcd.of_le (by simp))
  refine ⟨max C (max K (α * K + α * u * K)), by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · exact ⟨(hC t ⟨ht, ht1⟩).1.trans (le_max_left _ _), (hC t ⟨ht, ht1⟩).2.trans (le_max_left _ _)⟩
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hp : t ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (neg_nonpos.mpr hα0.le)
  have hp1 : t ^ (-α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
  have hx : u * t ^ (-α) ∈ Icc 0 u := ⟨by positivity, mul_le_of_le_one_right hu.le hp⟩
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-α)) (-α * t ^ (-α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.mWright α (u * s ^ (-α)))
      (deriv (Real.mWright α) (u * t ^ (-α)) * (u * (-α * t ^ (-α - 1)))) t := by
    have hd2' := (hmcd.differentiable (by simp) (u * t ^ (-α))).hasDerivAt.comp t (hd1.const_mul u)
    simpa [Function.comp_def] using hd2'
  have hev : (fun s : ℝ ↦ inverseStableDensity α s u) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ s ^ (-α)) * fun s : ℝ ↦ Real.mWright α (u * s ^ (-α)) :=
    eventually_of_mem (Ioi_mem_nhds ht0) fun s hs ↦ by
      dsimp only
      rw [inverseStableDensity_of_pos hs hu.le, div_eq_mul_inv, ← Real.rpow_neg hs.le]; rfl
  refine ⟨?_, ?_⟩
  · rw [inverseStableDensity_of_pos ht0 hu.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact ((mul_le_mul hp (hK _ hx).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hev.deriv_eq, (hd1.mul hd2).deriv]; refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos hα0, abs_of_pos hu,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    calc _ ≤ α * 1 * K + 1 * (K * (u * (α * 1))) :=
          add_le_add (by gcongr; exact (hK _ hx).1) (by gcongr; exact (hK _ hx).2)
      _ = α * K + α * u * K := by ring
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

private lemma hasDerivAt_inverseStableDensity_right {α t v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hv : 0 < v) : HasDerivAt (inverseStableDensity α t)
      (t ^ (-2 * α) * deriv (Real.mWright α) (v / t ^ α)) v :=
  ((((Real.contDiff_mWright hα0 hα1).differentiable (by simp)
    (v / t ^ α)).hasDerivAt.comp v ((hasDerivAt_id v).div_const (t ^ α))).const_mul
    (t ^ (-α))).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hv) fun _ hx ↦
      inverseStableDensity_of_pos ht hx.le) |>.congr_deriv (by rw [one_div, ← Real.rpow_neg ht.le,
        mul_left_comm, ← Real.rpow_add ht, show -α + -α = -2 * α by ring, mul_comm])

private lemma bound_deriv_x_inverseStableDensity {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 < a) :
    ∃ M ≥ (0 : ℝ), ∀ t > (0 : ℝ), ∀ v ∈ Icc a b, |deriv (inverseStableDensity α t) v| ≤ M := by
  let G : ℝ × ℝ → ℝ := fun p ↦ (p.1 / α) * p.2 ^ (-1 - 1 / α) * TauCeti.Probability.stablePDFReal
    α 1 (stableSubScale (2 * α) 1) (stableSubLoc (2 * α) 1) (p.1 * p.2 ^ (-1 / α))
  have hG_cd : ContDiffOn ℝ 1 G (univ ×ˢ Ioi 0) :=
    have hrp (e : ℝ) : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2 ^ e) (univ ×ˢ Ioi 0) :=
      contDiff_snd.contDiffOn.rpow_const_of_ne fun _ hp ↦ (mem_Ioi.mp hp.2).ne'
    ((contDiff_fst.contDiffOn.div_const α).mul (hrp (-1 - 1 / α))).mul
      (((TauCeti.Probability.contDiff_stablePDFReal α 1 _ _).of_le (by simp)).comp_contDiffOn
        (contDiff_fst.contDiffOn.mul (hrp (-1 / α))))
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    (((hG_cd.continuousOn_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) le_rfl).clm_apply
      (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))).mono (prod_mono (subset_univ _) fun _ hv ↦
        ha.trans_le hv.1))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    ((Real.contDiff_mWright hα0 hα1).continuous_deriv (by simp)).continuousOn
  refine ⟨max (max M₀ M₁) 0, le_max_right _ _, fun t ht v hv ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have htv : (t, v) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨trivial, ha.trans_le hv.1⟩
    have hev : inverseStableDensity α t =ᶠ[𝓝 v] G ∘ (fun x : ℝ ↦ (t, x)) :=
      eventually_of_mem (Ioi_mem_nhds htv.2) fun _ hx ↦ inverseStableDensity_eq_pdf hα0 hα1 hx
    rw [hev.deriv_eq, ((((hG_cd.differentiableOn one_ne_zero (t, v) htv).differentiableAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds htv)).hasFDerivAt).comp_hasDerivAt v
      (show HasDerivAt (fun x : ℝ ↦ (t, x)) (0, 1) v from (hasDerivAt_const v t).prodMk
        (hasDerivAt_id v))).deriv]
    exact (hM₀ (t, v) ⟨⟨ht.le, ht1⟩, hv⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rw [(hasDerivAt_inverseStableDensity_right hα0 hα1 ht (ha.trans_le hv.1)).deriv, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht _)]
    exact ((mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith))
      (hM₁ _ ⟨div_nonneg (ha.le.trans hv.1) (Real.rpow_pos_of_pos ht _).le,
        (div_le_self (ha.le.trans hv.1) (Real.one_le_rpow ht1.le hα0.le)).trans hv.2⟩)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))

/-- Meerschaert--Straka (2013) Riemann--Liouville fractional PDE for `inverseStableDensity`. -/
theorem riemannLiouvilleDeriv_inverseStableDensity {α u t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (ht : 0 < t) : riemannLiouvilleDeriv α 0 (fun s : ℝ ↦
      inverseStableDensity α s u) t = -deriv (fun v : ℝ ↦ inverseStableDensity α t v) u := by
  let h : ℝ → ℝ := fun s ↦ inverseStableDensity α s u
  have hh1 : ContDiff ℝ 1 h := (contDiff_inverseStableDensity_time hα0 hα1 hu).of_le (by simp)
  have h0 : h 0 = 0 := inverseStableDensity_of_nonpos_left le_rfl
  let f : ℝ → ℝ := fun s ↦ riemannLiouvilleDeriv α 0 h s
  let g : ℝ → ℝ := fun s ↦ -deriv (fun v : ℝ ↦ inverseStableDensity α s v) u
  have hfg : EqOn f (temperedCaputoDeriv α 0 0 h) (Ioi 0) := fun s hs ↦ by
    dsimp only [f]; rw [riemannLiouvilleDeriv_eq_caputoDeriv_add (b := s + 1) hα1 hh1.contDiffOn
      ⟨hs, lt_add_one s⟩, h0, smul_zero, add_zero, temperedCaputoDeriv_zero_rho]
  have hf_cont : ContinuousOn f (Ioi 0) :=
    ((continuousOn_temperedCaputoDeriv hα1 hh1).mono Ioi_subset_Ici_self).congr hfg
  obtain ⟨C, _, hbdd⟩ := bound_inverseStableDensity_time_and_deriv hα0 hα1 hu
  have hg_cont : ContinuousOn g (Ioi 0) :=
    have hrp (e : ℝ) : ContinuousOn (fun s : ℝ ↦ s ^ e) (Ioi 0) :=
      continuousOn_id.rpow_const fun _ hs ↦ Or.inl (mem_Ioi.mp hs).ne'
    (ContinuousOn.neg ((hrp (-2 * α)).mul (((Real.contDiff_mWright hα0
      hα1).continuous_deriv (by simp)).comp_continuousOn ((continuousOn_const (c := u)).div
        (hrp α) fun _ hs ↦ (Real.rpow_pos_of_pos hs _).ne')))).congr fun s hs ↦ by
      simp only [g, Pi.neg_apply, Pi.mul_apply, Function.comp_apply, Pi.div_apply,
        (hasDerivAt_inverseStableDensity_right hα0 hα1 hs hu).deriv]
  obtain ⟨M, _, hM⟩ :=
    bound_deriv_x_inverseStableDensity (b := u + 1) hα0 hα1 (half_pos hu)
  have hu_mem : u ∈ Ioo (u / 2) (u + 1) := ⟨half_lt_self hu, lt_add_one u⟩
  refine eqOn_Ioi_of_laplace_eq hf_cont hg_cont ((integrableOn_exp_neg_mul_temperedCaputoDeriv hα1
      le_rfl one_pos hh1 ⟨C, hbdd⟩).congr_fun (fun s hs ↦ by rw [hfg hs]) measurableSet_Ioi)
    (((integrableOn_exp_mul_Ioi neg_one_lt_zero 0).mul_const M).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hg_cont).aestronglyMeasurable measurableSet_Ioi) (ae_restrict_of_forall_mem
        measurableSet_Ioi fun s hs ↦ norm_exp_mul_le (by
          dsimp only [g]; rw [abs_neg]; exact hM s hs u ⟨hu_mem.1.le, hu_mem.2.le⟩)))
    (fun lam hlam1 ↦ ?_) ht
  have hlam : 0 < lam := zero_lt_one.trans hlam1
  have hF'_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-lam * s) *
      deriv (inverseStableDensity α s) u) (volume.restrict (Ioi 0)) :=
    (((Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ ↦ -lam * s)).continuousOn.mul
      hg_cont).neg.aestronglyMeasurable measurableSet_Ioi).congr
      (Filter.Eventually.of_forall fun s ↦ by simp [g])
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v s ↦ Real.exp (-lam * s) * inverseStableDensity α s v)
    (F' := fun v s ↦ Real.exp (-lam * s) * deriv (inverseStableDensity α s) v)
    (isOpen_Ioo.mem_nhds hu_mem) (Filter.Eventually.of_forall (aesm_exp_mul_isd lam))
    (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const C).mono'
      (aesm_exp_mul_isd lam u) (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        norm_exp_mul_le (hbdd s hs.le).1)) hF'_meas
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs v hv ↦
      norm_exp_mul_le (hM s hs v ⟨hv.1.le, hv.2.le⟩))
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const M)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs v hv ↦
      (hasDerivAt_inverseStableDensity_right hα0 hα1 hs
        ((half_pos hu).trans hv.1)).differentiableAt.hasDerivAt.const_mul
        (Real.exp (-lam * s)))).2
  have hR := (hder.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hu_mem) fun v hv ↦
    (laplace_inverseStableDensity_time hα0 hα1 ((half_pos hu).trans hv.1) hlam).symm)).unique <|
    (((hasDerivAt_id u).neg.mul_const (lam ^ α)).exp.const_mul (lam ^ (α - 1))).congr_deriv
      (by rw [Pi.neg_apply, id_eq, neg_one_mul, mul_neg, mul_comm (Real.exp _), mul_neg,
        ← mul_assoc, ← Real.rpow_add hlam, show α - 1 + α = 2 * α - 1 by ring])
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hfg hs],
    laplace_temperedCaputoDeriv hα1 le_rfl hlam hh1 ⟨C, hbdd⟩, add_zero, h0, mul_zero, sub_zero,
    laplace_inverseStableDensity_time hα0 hα1 hu hlam, ← mul_assoc, ← Real.rpow_add hlam,
    show α + (α - 1) = 2 * α - 1 by ring, ← neg_eq_iff_eq_neg.mpr hR, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp [g]; ring

end MomentsMGFAndRLPDE

end ProbabilityTheory
