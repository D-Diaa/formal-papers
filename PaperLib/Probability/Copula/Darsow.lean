module

public import PaperLib.Probability.Copula.Measure
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Darsow–Nguyen–Olsen Fold Product and Copula-Based Markov Chains

This module develops the Darsow–Nguyen–Olsen fold product (`*`-product) of bivariate copulas,
the canonical copula transition Markov kernel `Copula.markovKernel`, and the Markov-chain
Chapman–Kolmogorov correspondence equating the two-time lag-$n$ joint distribution of a
stationary copula-based Markov chain to the $n$-fold copula iterate `Copula.foldPow C n`.

## Main declarations

* `ProbabilityTheory.IsCopulaKernel.ae_eq`, `ProbabilityTheory.IsCopulaKernel.ae_eq_condCdf`,
  `ProbabilityTheory.IsCopulaKernel.mix`, `ProbabilityTheory.Copula.condCdf_mix_ae`,
  `ProbabilityTheory.Copula.condCdf_indep_ae`,
  `ProbabilityTheory.Copula.condCdf_frechetUpper_ae`,
  `ProbabilityTheory.Copula.condCdf_frechetLower_ae`: `unitUniformMeasure`-a.e. uniqueness and
  explicit kernel formulas for mixtures and canonical copulas.
* `ProbabilityTheory.Copula.foldProd`, `ProbabilityTheory.Copula.foldProd_def`,
  `ProbabilityTheory.Copula.foldProd_congr_kernel`: the Darsow–Nguyen–Olsen fold product
  `(C₁ * C₂)(u, v) = ∫ t in 0..1, (C₁.swap).condCdf t u * C₂.condCdf t v` and kernel invariance.
* `ProbabilityTheory.Copula.frechetUpper_foldProd`,
  `ProbabilityTheory.Copula.foldProd_frechetUpper`, `ProbabilityTheory.Copula.indep_foldProd`,
  `ProbabilityTheory.Copula.foldProd_indep`,
  `ProbabilityTheory.Copula.frechetLower_foldProd_frechetLower`,
  `ProbabilityTheory.Copula.mix_foldProd`, `ProbabilityTheory.Copula.foldProd_mix`,
  `ProbabilityTheory.Copula.foldProd_assoc`: identity, absorption, involution, bilinearity over
  convex mixtures, and associativity of the fold product.
* `ProbabilityTheory.Copula.foldPow`, `ProbabilityTheory.Copula.foldPow_mix_indep`: $n$-fold
  copula iterates and Longla's independence-perturbation power formula.
* `ProbabilityTheory.Copula.markovKernel`, `ProbabilityTheory.Copula.stationary_markovKernel`,
  `ProbabilityTheory.Copula.markovChainLaw_pair_eq_foldPow_measure`: canonical copula Markov
  kernel, uniformity stationarity, and lag-$n$ joint distribution theorem.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Almost-Everywhere Uniqueness and Kernel Identities -/

section KernelUniqueness

private lemma unitUniformMeasure_restrict_Iic_eq_Ioc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    unitUniformMeasure.restrict (Set.Iic u) = volume.restrict (Set.Ioc (0 : ℝ) u) := by
  have h1 : unitUniformMeasure.restrict (Set.Iic u) = volume.restrict (Set.Icc (0 : ℝ) u) := by
    rw [unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    congr 1; ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩
  rw [h1]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private lemma integrable_kernel_slice {C : Copula} {K : ℝ → ℝ → ℝ}
    (hK : IsCopulaKernel C K) (v : ℝ) :
    Integrable (fun u ↦ K u v) unitUniformMeasure := by
  refine Integrable.of_bound (hK.measurable_left v).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg ((hK.isUnitCdf hu).mem_Icc v).1]
  exact ((hK.isUnitCdf hu).mem_Icc v).2

private lemma setIntegral_Iic_kernel_eq {C : Copula} {K : ℝ → ℝ → ℝ}
    (hK : IsCopulaKernel C K) (u v : ℝ) :
    ∫ x in Set.Iic u, K x v ∂unitUniformMeasure = C.cdf u v := by
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hnull : unitUniformMeasure (Set.Iic u) = 0 := by
      rw [← ofReal_measureReal, measureReal_Iic_unitUniformMeasure,
        min_eq_left (hu0.le.trans zero_le_one), max_eq_left hu0.le, ENNReal.ofReal_zero]
    rw [setIntegral_measure_zero _ hnull, C.cdf_of_nonpos_left hu0.le]
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [unitUniformMeasure_restrict_Iic_eq_Ioc ⟨hu0, hu1⟩,
        ← intervalIntegral.integral_of_le hu0, hK.integral_eq_of_real ⟨hu0, hu1⟩ v]
    · have huniv : Set.Iic u =ᵐ[unitUniformMeasure] Set.univ := by
        filter_upwards [ae_mem_Icc_unitUniformMeasure] with x hx
        exact ⟨fun _ ↦ trivial, fun _ ↦ hx.2.trans hu1.le⟩
      rw [setIntegral_congr_set huniv, setIntegral_univ, integral_unitUniformMeasure,
        hK.integral_eq_of_real ⟨zero_le_one, le_rfl⟩ v,
        C.cdf_of_one_le_left le_rfl, C.cdf_of_one_le_left hu1.le]

private lemma ae_eq_of_setIntegral_Iic_eq {f g : ℝ → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf_int : Integrable f unitUniformMeasure)
    (hg_int : Integrable g unitUniformMeasure)
    (heq : ∀ u : ℝ, ∫ x in Set.Iic u, f x ∂unitUniformMeasure =
      ∫ x in Set.Iic u, g x ∂unitUniformMeasure) :
    f =ᵐ[unitUniformMeasure] g := by
  let d : ℝ → ℝ := fun u ↦ f u - g u
  have hd_meas : Measurable d := hf_meas.sub hg_meas
  have hd_int : Integrable d unitUniformMeasure := hf_int.sub hg_int
  let μp : Measure ℝ := unitUniformMeasure.withDensity fun u ↦ ENNReal.ofReal (max (d u) 0)
  let μm : Measure ℝ := unitUniformMeasure.withDensity fun u ↦ ENNReal.ofReal (max (-d u) 0)
  have hp_meas : Measurable fun u ↦ ENNReal.ofReal (max (d u) 0) :=
    (hd_meas.max measurable_const).ennreal_ofReal
  have hm_meas : Measurable fun u ↦ ENNReal.ofReal (max (-d u) 0) :=
    (hd_meas.neg.max measurable_const).ennreal_ofReal
  have hp_int : Integrable (fun u ↦ max (d u) 0) unitUniformMeasure :=
    hd_int.sup (integrable_const 0)
  have hm_int : Integrable (fun u ↦ max (-d u) 0) unitUniformMeasure :=
    hd_int.neg.sup (integrable_const 0)
  have hfin_p : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hp_int.2
  have hfin_m : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hm_int.2
  have heq_meas : μp = μm := by
    refine Measure.ext_of_Iic μp μm fun u ↦ ?_
    rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
        (Eventually.of_forall fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hm_int.integrableOn
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    congr 1
    have hsub : ∫ x in Set.Iic u, d x ∂unitUniformMeasure = 0 := by
      rw [integral_sub hf_int.integrableOn hg_int.integrableOn, heq u, sub_self]
    have hsplit : (fun x ↦ d x) = fun x ↦ max (d x) 0 - max (-d x) 0 := by
      ext x; rcases le_total 0 (d x) with hx | hx <;> simp [hx]
    rw [hsplit, integral_sub hp_int.integrableOn hm_int.integrableOn] at hsub
    linarith
  have hle_null : ∀ (fp fm : ℝ → ℝ≥0∞), Measurable fp → Measurable fm →
      IsFiniteMeasure (unitUniformMeasure.withDensity fp) →
      unitUniformMeasure.withDensity fp = unitUniformMeasure.withDensity fm →
      ∀ n : ℕ, ∀ᵐ u ∂unitUniformMeasure, ¬ (fp u + (1 / ((n : ℝ≥0∞) + 1)) ≤ fm u) := by
    intro fp fm hfp hfm hfin_wd hwd n
    set S : Set ℝ := {u | fp u + (1 / ((n : ℝ≥0∞) + 1)) ≤ fm u}
    have hS : MeasurableSet S := measurableSet_le (hfp.add measurable_const) hfm
    have h1 : (unitUniformMeasure.withDensity fp) S +
        (1 / ((n : ℝ≥0∞) + 1)) * unitUniformMeasure S ≤
        (unitUniformMeasure.withDensity fm) S := by
      rw [withDensity_apply _ hS, withDensity_apply _ hS,
        ← setLIntegral_const S (1 / ((n : ℝ≥0∞) + 1)),
        ← lintegral_add_left' hfp.aemeasurable]
      exact setLIntegral_mono' hS fun u hu ↦ hu
    rw [← hwd] at h1
    have hmul0 : (1 / ((n : ℝ≥0∞) + 1)) * unitUniformMeasure S = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left (measure_ne_top _ S)).mp
        (by simpa using h1))
    have hS0 : unitUniformMeasure S = 0 := by
      rcases mul_eq_zero.mp hmul0 with hinv | hmeas0
      · exfalso
        exact (ENNReal.div_ne_zero.mpr
          ⟨one_ne_zero, ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, by simp⟩⟩) hinv
      · exact hmeas0
    rw [ae_iff]
    simp only [not_not]
    exact hS0
  have hae1 := ae_all_iff.mpr (hle_null _ _ hp_meas hm_meas hfin_p heq_meas)
  have hae2 := ae_all_iff.mpr (hle_null _ _ hm_meas hp_meas hfin_m heq_meas.symm)
  filter_upwards [hae1, hae2] with u hu1 hu2
  have hpeq : ENNReal.ofReal (max (d u) 0) = ENNReal.ofReal (max (-d u) 0) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
      have hle : 1 / ((n : ℝ≥0∞) + 1) ≤ (n : ℝ≥0∞)⁻¹ := by
        rw [one_div]; gcongr; norm_cast; omega
      exact hu1 n (le_trans (add_le_add_right hle _) (lt_tsub_iff_left.mp hn).le)
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hgt).ne'
      have hle : 1 / ((n : ℝ≥0∞) + 1) ≤ (n : ℝ≥0∞)⁻¹ := by
        rw [one_div]; gcongr; norm_cast; omega
      exact hu2 n (le_trans (add_le_add_right hle _) (lt_tsub_iff_left.mp hn).le)
  have hu' := congrArg ENNReal.toReal hpeq
  rw [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)] at hu'
  have hsplit : d u = max (d u) 0 - max (-d u) 0 := by
    rcases le_total 0 (d u) with h | h <;> simp [h]
  have hd0 : d u = 0 := by linarith
  exact sub_eq_zero.mp hd0

/-- **Uniqueness of regular conditional CDF kernels**: any two regular conditional CDF kernels
`K₁, K₂` for the same bivariate copula `C` agree `unitUniformMeasure`-almost everywhere in the
first coordinate for every `v : ℝ`. -/
theorem IsCopulaKernel.ae_eq {C : Copula} {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsCopulaKernel C K₁) (hK₂ : IsCopulaKernel C K₂) (v : ℝ) :
    (fun u ↦ K₁ u v) =ᵐ[unitUniformMeasure] (fun u ↦ K₂ u v) :=
  ae_eq_of_setIntegral_Iic_eq (hK₁.measurable_left v) (hK₂.measurable_left v)
    (integrable_kernel_slice hK₁ v) (integrable_kernel_slice hK₂ v) fun u ↦ by
      rw [setIntegral_Iic_kernel_eq hK₁ u v, setIntegral_Iic_kernel_eq hK₂ u v]

/-- Every regular conditional CDF kernel `K` of `C` agrees `unitUniformMeasure`-a.e. with the
canonical kernel `C.condCdf` for every `v : ℝ`. -/
theorem IsCopulaKernel.ae_eq_condCdf {C : Copula} {K : ℝ → ℝ → ℝ}
    (hK : IsCopulaKernel C K) (v : ℝ) :
    (fun u ↦ K u v) =ᵐ[unitUniformMeasure] (fun u ↦ C.condCdf u v) :=
  hK.ae_eq C.isCopulaKernel_condCdf v

/-- Convex combinations of regular conditional CDF kernels are regular conditional CDF kernels
for `Copula.mix`. -/
theorem IsCopulaKernel.mix {t : unitInterval} {C₁ C₂ : Copula} {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsCopulaKernel C₁ K₁) (hK₂ : IsCopulaKernel C₂ K₂) :
    IsCopulaKernel (Copula.mix t C₁ C₂)
      (fun u v ↦ (1 - (t : ℝ)) * K₁ u v + (t : ℝ) * K₂ u v) := by
  have ht0 : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ht1 : (0 : ℝ) ≤ t := t.2.1
  refine isCopulaKernel_iff.mpr ⟨fun u hu ↦ isUnitCdf_iff.mpr ?_, fun v ↦ ?_, fun u hu v hv ↦ ?_⟩
  · refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only
      exact add_le_add (mul_le_mul_of_nonneg_left ((hK₁.isUnitCdf hu).monotone hxy) ht0)
        (mul_le_mul_of_nonneg_left ((hK₂.isUnitCdf hu).monotone hxy) ht1)
    · exact ((continuousWithinAt_const.mul ((hK₁.isUnitCdf hu).continuousWithinAt x)).add
        (continuousWithinAt_const.mul ((hK₂.isUnitCdf hu).continuousWithinAt x)))
    · simp [(hK₁.isUnitCdf hu).eq_zero_of_lt_zero hx, (hK₂.isUnitCdf hu).eq_zero_of_lt_zero hx]
    · simp [(hK₁.isUnitCdf hu).eq_one_of_one_le hx, (hK₂.isUnitCdf hu).eq_one_of_one_le hx]
  · exact (measurable_const.mul (hK₁.measurable_left v)).add
      (measurable_const.mul (hK₂.measurable_left v))
  · have hi₁ : IntervalIntegrable (fun x ↦ K₁ x v) volume 0 u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
      refine Integrable.of_bound (hK₁.measurable_left v).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hu.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg ((hK₁.isUnitCdf hx').mem_Icc v).1]
      exact ((hK₁.isUnitCdf hx').mem_Icc v).2
    have hi₂ : IntervalIntegrable (fun x ↦ K₂ x v) volume 0 u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
      refine Integrable.of_bound (hK₂.measurable_left v).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hu.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg ((hK₂.isUnitCdf hx').mem_Icc v).1]
      exact ((hK₂.isUnitCdf hx').mem_Icc v).2
    rw [intervalIntegral.integral_add (hi₁.const_mul _) (hi₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hK₁.integral_eq hu hv, hK₂.integral_eq hu hv,
      Copula.cdf_def, Copula.cdf_def, Copula.cdf_def, Copula.mix_apply]

namespace Copula

/-- Almost-everywhere linearity of `Copula.condCdf` under convex mixtures `Copula.mix`. -/
theorem condCdf_mix_ae (t : unitInterval) (C₁ C₂ : Copula) (v : ℝ) :
    (fun u ↦ (Copula.mix t C₁ C₂).condCdf u v) =ᵐ[unitUniformMeasure]
      fun u ↦ (1 - (t : ℝ)) * C₁.condCdf u v + (t : ℝ) * C₂.condCdf u v :=
  (C₁.isCopulaKernel_condCdf.mix C₂.isCopulaKernel_condCdf).ae_eq_condCdf v |>.symm

private lemma isCopulaKernel_indep :
    IsCopulaKernel Copula.indep (fun _ v ↦ max 0 (min v 1)) := by
  have hcdf : (fun v : ℝ ↦ max 0 (min v 1)) = ↑(ProbabilityTheory.cdf unitUniformMeasure) := by
    ext v; exact (cdf_unitUniformMeasure v).symm
  refine isCopulaKernel_iff.mpr
    ⟨fun _ _ ↦ hcdf ▸ isUnitCdf_cdf_unitUniformMeasure, fun _ ↦ measurable_const,
      fun u hu v hv ↦ ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    min_eq_left hv.2, max_eq_right hv.1, Copula.cdf_def, Copula.indep_apply,
    Set.coe_projIcc, Set.coe_projIcc, min_eq_right hu.2, max_eq_right hu.1,
    min_eq_right hv.2, max_eq_right hv.1]

/-- For the independence copula `Copula.indep`, `Copula.indep.condCdf u v = max 0 (min v 1)` for
`unitUniformMeasure`-almost every `u`. -/
theorem condCdf_indep_ae (v : ℝ) :
    (fun u ↦ Copula.indep.condCdf u v) =ᵐ[unitUniformMeasure] fun _ ↦ max 0 (min v 1) :=
  isCopulaKernel_indep.ae_eq_condCdf v |>.symm

private def upperKernel (u v : ℝ) : ℝ :=
  if v < 0 then 0 else if 1 ≤ v then 1 else if u ≤ v then 1 else 0

private lemma isUnitCdf_upperKernel (u : ℝ) : IsUnitCdf (upperKernel u) := by
  refine isUnitCdf_iff.mpr ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x hx ↦ by simp [upperKernel, hx],
    fun x hx ↦ by simp [upperKernel, (by linarith : ¬ x < 0), hx]⟩
  · dsimp only [upperKernel]
    split_ifs <;> linarith
  · rcases lt_or_ge x 0 with hx0 | hx0
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx0)
          fun y hy ↦ by simp [upperKernel, mem_Iio.mp hy])).continuousWithinAt
    · rcases le_or_gt 1 x with hx1 | hx1
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy ↦ ?_) ?_
        · have hy1 : 1 ≤ y := hx1.trans hy
          simp [upperKernel, (by linarith : ¬ y < 0), hy1]
        · simp [upperKernel, (by linarith : ¬ x < 0), hx1]
      · rcases le_or_gt u x with hux | hux
        · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [inter_mem_nhdsWithin (Set.Ici x) (Iio_mem_nhds hx1)] with y hy
            have hy0 : ¬ y < 0 := by linarith [show x ≤ y from hy.1]
            have hy1 : ¬ 1 ≤ y := not_le.mpr hy.2
            have hyu : u ≤ y := hux.trans hy.1
            simp [upperKernel, hy0, hy1, hyu]
          · simp [upperKernel, not_lt.mpr hx0, not_le.mpr hx1, hux]
        · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [inter_mem_nhdsWithin (Set.Ici x)
              (Iio_mem_nhds (lt_min hux hx1))] with y hy
            have hy0 : ¬ y < 0 := by linarith [show x ≤ y from hy.1]
            have hy1 : ¬ 1 ≤ y := not_le.mpr (lt_of_lt_of_le hy.2 (min_le_right _ _))
            have hyu : ¬ u ≤ y := not_le.mpr (lt_of_lt_of_le hy.2 (min_le_left _ _))
            simp [upperKernel, hy0, hy1, hyu]
          · simp [upperKernel, not_lt.mpr hx0, not_le.mpr hx1, not_le.mpr hux]

private lemma isCopulaKernel_frechetUpper : IsCopulaKernel Copula.frechetUpper upperKernel := by
  refine isCopulaKernel_iff.mpr ⟨fun u _ ↦ isUnitCdf_upperKernel u, fun v ↦ ?_, fun u hu v hv ↦ ?_⟩
  · by_cases hv0 : v < 0
    · simp [upperKernel, hv0]
    · by_cases hv1 : 1 ≤ v
      · simp [upperKernel, hv0, hv1]
      · have hrew : (fun u ↦ upperKernel u v) = fun u ↦ if u ≤ v then (1 : ℝ) else 0 := by
          ext u; simp [upperKernel, hv0, hv1]
        rw [hrew]
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
  · rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · simp [upperKernel, Copula.cdf_def, Set.coe_projIcc, min_eq_right hu.2, max_eq_right hu.1]
    · have hrew : EqOn (fun x ↦ upperKernel x v) (Set.indicator (Set.Iic v) 1) (Set.uIcc 0 u) := by
        intro x _
        simp [upperKernel, not_lt.mpr hv.1, not_le.mpr hv1, Set.indicator]
      rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_of_le hu.1,
        MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic v ∩ Set.Ioc (0 : ℝ) u = Set.Ioc (0 : ℝ) (min u v) := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
        exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩
      simp only [Pi.one_apply]
      rw [hinter, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min hu.1 hv.1)), sub_zero,
        Copula.cdf_def, Copula.frechetUpper_apply, Set.coe_projIcc, Set.coe_projIcc,
        min_eq_right hu.2, max_eq_right hu.1, min_eq_right hv.2, max_eq_right hv.1]

/-- For the upper Fréchet–Hoeffding copula `Copula.frechetUpper` and any `v : ℝ`,
`Copula.frechetUpper.condCdf u v = if u < v then 1 else 0` for `unitUniformMeasure`-a.e. `u`. -/
theorem condCdf_frechetUpper_ae (v : ℝ) :
    (fun u ↦ Copula.frechetUpper.condCdf u v) =ᵐ[unitUniformMeasure]
      fun u ↦ if u < v then 1 else 0 := by
  rcases lt_or_ge v 0 with hv0 | hv0
  · filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    rw [Copula.frechetUpper.condCdf_of_neg u hv0,
      ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (hv0.le.trans hu.1.le) hlt).elim]
  · rcases lt_or_ge v 1 with hv1 | hv1
    · have hne : ∀ᵐ u ∂unitUniformMeasure, u ≠ v := by
        rw [ae_iff]
        simp [measure_singleton]
      filter_upwards [isCopulaKernel_frechetUpper.ae_eq_condCdf v, hne] with u hu hne_u
      rw [← hu]
      simp only [upperKernel, not_lt.mpr hv0, not_le.mpr hv1, ↓reduceIte]
      by_cases hlt : u < v
      · simp [hlt, hlt.le]
      · have hnle : ¬ u ≤ v := fun hle ↦ hlt (lt_of_le_of_ne hle hne_u)
        simp [hlt, hnle]
    · filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      rw [Copula.frechetUpper.condCdf_of_one_le u hv1,
        ite_eq_left_iff.mpr fun hnlt ↦ (hnlt (hu.2.trans_le hv1)).elim]

private def lowerKernel (u v : ℝ) : ℝ :=
  if v < 0 then 0 else if 1 ≤ v then 1 else if 1 - v ≤ u then 1 else 0

private lemma isUnitCdf_lowerKernel (u : ℝ) : IsUnitCdf (lowerKernel u) := by
  refine isUnitCdf_iff.mpr ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x hx ↦ by simp [lowerKernel, hx],
    fun x hx ↦ by simp [lowerKernel, (by linarith : ¬ x < 0), hx]⟩
  · dsimp only [lowerKernel]
    split_ifs <;> linarith
  · rcases lt_or_ge x 0 with hx0 | hx0
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx0)
          fun y hy ↦ by simp [lowerKernel, mem_Iio.mp hy])).continuousWithinAt
    · rcases le_or_gt 1 x with hx1 | hx1
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy ↦ ?_) ?_
        · have hy1 : 1 ≤ y := hx1.trans hy
          simp [lowerKernel, (by linarith : ¬ y < 0), hy1]
        · simp [lowerKernel, (by linarith : ¬ x < 0), hx1]
      · rcases le_or_gt (1 - x) u with hux | hux
        · have heq : EqOn (lowerKernel u) (fun _ ↦ (1 : ℝ)) (Set.Ici x) := by
            intro y hy
            have hy' : x ≤ y := hy
            have hy0 : ¬ y < 0 := by linarith
            have hyu : 1 - y ≤ u := by linarith
            by_cases hy1 : 1 ≤ y <;> simp [lowerKernel, hy0, hy1, hyu]
          exact (continuousWithinAt_const (b := (1 : ℝ))).congr heq (heq le_rfl)
        · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [inter_mem_nhdsWithin (Set.Ici x)
              (Iio_mem_nhds (lt_min (by linarith : x < 1 - u) hx1))] with y hy
            have hy0 : ¬ y < 0 := by linarith [show x ≤ y from hy.1]
            have hy1 : ¬ 1 ≤ y := not_le.mpr (lt_of_lt_of_le hy.2 (min_le_right _ _))
            have hyu : ¬ 1 - y ≤ u := by linarith [lt_of_lt_of_le hy.2 (min_le_left _ _)]
            simp [lowerKernel, hy0, hy1, hyu]
          · simp [lowerKernel, not_lt.mpr hx0, not_le.mpr hx1, not_le.mpr hux]

private lemma isCopulaKernel_frechetLower : IsCopulaKernel Copula.frechetLower lowerKernel := by
  refine isCopulaKernel_iff.mpr ⟨fun u _ ↦ isUnitCdf_lowerKernel u, fun v ↦ ?_, fun u hu v hv ↦ ?_⟩
  · by_cases hv0 : v < 0
    · simp [lowerKernel, hv0]
    · by_cases hv1 : 1 ≤ v
      · simp [lowerKernel, hv0, hv1]
      · have hrew : (fun u ↦ lowerKernel u v) = fun u ↦ if 1 - v ≤ u then (1 : ℝ) else 0 := by
          ext u; simp [lowerKernel, hv0, hv1]
        rw [hrew]
        exact Measurable.ite (measurableSet_le measurable_const measurable_id)
          measurable_const measurable_const
  · rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · simp [lowerKernel, Copula.cdf_def, Set.coe_projIcc, min_eq_right hu.2, max_eq_right hu.1]
    · have hrew : EqOn (fun x ↦ lowerKernel x v) (Set.indicator (Set.Ici (1 - v)) 1)
          (Set.uIcc 0 u) := by
        intro x _; simp [lowerKernel, not_lt.mpr hv.1, not_le.mpr hv1, Set.indicator]
      rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_of_le hu.1,
        MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici]
      simp only [Pi.one_apply]
      have hint_eq : ∫ x in Set.Ici (1 - v) ∩ Set.Ioc (0 : ℝ) u, (1 : ℝ) =
          ∫ x in Set.Ioc (max 0 (1 - v)) u, (1 : ℝ) := by
        rcases le_or_gt (1 - v) 0 with hv0' | hv0'
        · have hs : Set.Ici (1 - v) ∩ Set.Ioc (0 : ℝ) u = Set.Ioc (max 0 (1 - v)) u := by
            ext x
            simp only [mem_inter_iff, mem_Ici, mem_Ioc, max_eq_left hv0']
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv0'.trans h.1.le, h⟩⟩
          rw [hs]
        · have hs : Set.Ici (1 - v) ∩ Set.Ioc (0 : ℝ) u = Set.Icc (max 0 (1 - v)) u := by
            ext x
            simp only [mem_inter_iff, mem_Ici, mem_Ioc, max_eq_right hv0'.le]
            exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hv0'.trans_le h.1, h.2⟩⟩
          rw [hs]
          exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
      rw [hint_eq, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioc,
        Copula.cdf_def, Copula.frechetLower_apply, Set.coe_projIcc, Set.coe_projIcc,
        min_eq_right hu.2, max_eq_right hu.1, min_eq_right hv.2, max_eq_right hv.1]
      rcases le_total u (1 - v) with hle | hle
      · have hm : max 0 (1 - v) = 1 - v := max_eq_right (sub_nonneg.mpr hv.2)
        rw [hm, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle), ENNReal.toReal_zero,
          max_eq_right (by linarith)]
      · have hm : max 0 (1 - v) = 1 - v := max_eq_right (sub_nonneg.mpr hv.2)
        rw [hm, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), max_eq_left (by linarith)]
        ring

/-- For the lower Fréchet–Hoeffding copula `Copula.frechetLower` and `v ∈ [0, 1)`,
`Copula.frechetLower.condCdf u v = if 1 - v ≤ u then 1 else 0` for `unitUniformMeasure`-a.e. `u`. -/
theorem condCdf_frechetLower_ae {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (fun u ↦ Copula.frechetLower.condCdf u v) =ᵐ[unitUniformMeasure]
      fun u ↦ if 1 - v ≤ u then 1 else 0 := by
  filter_upwards [isCopulaKernel_frechetLower.ae_eq_condCdf v] with u hu
  rw [← hu]
  simp [lowerKernel, not_lt.mpr hv0, not_le.mpr hv1]

end Copula

end KernelUniqueness

/-! ### 2. Darsow–Nguyen–Olsen Fold Product and Iterates -/

namespace Copula

private lemma integrable_condCdf_prod (C₁ C₂ : Copula) (u v : ℝ) :
    Integrable (fun t ↦ (C₁.swap).condCdf t u * C₂.condCdf t v) unitUniformMeasure := by
  refine Integrable.of_bound
    (((C₁.swap).measurable_condCdf_left u).mul (C₂.measurable_condCdf_left v)).aestronglyMeasurable
    1 ?_
  filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
  have h1 := ((C₁.swap).isUnitCdf_condCdf t).mem_Icc u
  have h2 := (C₂.isUnitCdf_condCdf t).mem_Icc v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  calc (C₁.swap).condCdf t u * C₂.condCdf t v ≤ 1 * 1 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
    _ = 1 := one_mul 1

private lemma condCdf_zero_ae (C : Copula) :
    (fun t ↦ C.condCdf t 0) =ᵐ[unitUniformMeasure] fun _ ↦ (0 : ℝ) := by
  have hint0 : ∫ t, C.condCdf t 0 ∂unitUniformMeasure = 0 := by
    rw [integral_unitUniformMeasure, C.isCopulaKernel_condCdf.integral_eq ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩, C.cdf_of_nonpos_right 1 le_rfl]
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t ↦ ((C.isUnitCdf_condCdf t).mem_Icc 0).1)
    (integrable_kernel_slice C.isCopulaKernel_condCdf 0)).mp hint0

/-- The **Darsow–Nguyen–Olsen fold product** (`*`-product) of two bivariate copulas `C₁` and `C₂`,
defined on `(u, v) ∈ [0, 1]²` by
`(C₁.foldProd C₂)(u, v) = ∫ t in 0..1, (C₁.swap).condCdf t u * C₂.condCdf t v`. -/
def foldProd (C₁ C₂ : Copula) : Copula where
  toFun u v := ∫ t in (0 : ℝ)..1, (C₁.swap).condCdf t u * C₂.condCdf t v
  zero_right' u := by
    rw [← integral_unitUniformMeasure]
    have hae : (fun t ↦ (C₁.swap).condCdf t u * C₂.condCdf t (0 : unitInterval)) =ᵐ[
        unitUniformMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condCdf_zero_ae C₂] with t ht
      change (C₁.swap).condCdf t u * C₂.condCdf t 0 = 0
      rw [ht, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  zero_left' v := by
    rw [← integral_unitUniformMeasure]
    have hae : (fun t ↦ (C₁.swap).condCdf t (0 : unitInterval) * C₂.condCdf t v) =ᵐ[
        unitUniformMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condCdf_zero_ae C₁.swap] with t ht
      change (C₁.swap).condCdf t 0 * C₂.condCdf t v = 0
      rw [ht, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  one_right' u := by
    have h1 : ∀ t, (C₁.swap).condCdf t u * C₂.condCdf t (1 : unitInterval) =
        (C₁.swap).condCdf t u := fun t ↦ by
      change (C₁.swap).condCdf t u * C₂.condCdf t 1 = (C₁.swap).condCdf t u
      rw [C₂.condCdf_one, mul_one]
    simp_rw [h1]
    exact (C₁.swap).isCopulaKernel_condCdf.integral_eq_self u.2
  one_left' v := by
    have h1 : ∀ t, (C₁.swap).condCdf t (1 : unitInterval) * C₂.condCdf t v =
        C₂.condCdf t v := fun t ↦ by
      change (C₁.swap).condCdf t 1 * C₂.condCdf t v = C₂.condCdf t v
      rw [(C₁.swap).condCdf_one, one_mul]
    simp_rw [h1]
    exact C₂.isCopulaKernel_condCdf.integral_eq_self v.2
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have h22 := integrable_condCdf_prod C₁ C₂ u₂ v₂
    have h21 := integrable_condCdf_prod C₁ C₂ u₂ v₁
    have h12 := integrable_condCdf_prod C₁ C₂ u₁ v₂
    have h11 := integrable_condCdf_prod C₁ C₂ u₁ v₁
    rw [← integral_unitUniformMeasure, ← integral_unitUniformMeasure,
      ← integral_unitUniformMeasure, ← integral_unitUniformMeasure]
    have heq :
        ∫ t, (C₁.swap).condCdf t u₂ * C₂.condCdf t v₂ ∂unitUniformMeasure -
          ∫ t, (C₁.swap).condCdf t u₂ * C₂.condCdf t v₁ ∂unitUniformMeasure -
          ∫ t, (C₁.swap).condCdf t u₁ * C₂.condCdf t v₂ ∂unitUniformMeasure +
          ∫ t, (C₁.swap).condCdf t u₁ * C₂.condCdf t v₁ ∂unitUniformMeasure =
        ∫ t, ((C₁.swap).condCdf t u₂ - (C₁.swap).condCdf t u₁) *
          (C₂.condCdf t v₂ - C₂.condCdf t v₁) ∂unitUniformMeasure := by
      have hs1 := integral_sub h22 h21
      have hs2 := integral_sub (h22.sub h21) h12
      have ha := integral_add ((h22.sub h21).sub h12) h11
      dsimp only [Pi.sub_apply, Pi.add_apply] at hs1 hs2 ha
      rw [← hs1, ← hs2, ← ha]
      congr 1
      ext t
      ring
    rw [heq]
    refine integral_nonneg fun t ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (((C₁.swap).isUnitCdf_condCdf t).monotone hu))
      (sub_nonneg.mpr ((C₂.isUnitCdf_condCdf t).monotone hv))

/-- Definitional unfolding of `ProbabilityTheory.Copula.foldProd`. -/
theorem foldProd_def (C₁ C₂ : Copula) (u v : unitInterval) :
    C₁.foldProd C₂ u v = ∫ t in (0 : ℝ)..1, (C₁.swap).condCdf t u * C₂.condCdf t v := by
  rw [← toFun_eq_coe]
  rfl

/-- Integration against `unitUniformMeasure` formula for `Copula.foldProd`. -/
theorem foldProd_eq_integral_unitUniformMeasure (C₁ C₂ : Copula) (u v : unitInterval) :
    C₁.foldProd C₂ u v = ∫ t, (C₁.swap).condCdf t u * C₂.condCdf t v ∂unitUniformMeasure := by
  rw [foldProd_def, integral_unitUniformMeasure]

/-- Computing `Copula.foldProd` using any regular conditional CDF kernels `K₁` for `C₁.swap` and
`K₂` for `C₂`. -/
theorem foldProd_congr_kernel {C₁ C₂ : Copula} {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsCopulaKernel C₁.swap K₁) (hK₂ : IsCopulaKernel C₂ K₂) (u v : unitInterval) :
    C₁.foldProd C₂ u v = ∫ t in (0 : ℝ)..1, K₁ t u * K₂ t v := by
  rw [foldProd_eq_integral_unitUniformMeasure, ← integral_unitUniformMeasure]
  refine integral_congr_ae ?_
  filter_upwards [hK₁.ae_eq_condCdf u, hK₂.ae_eq_condCdf v] with t ht₁ ht₂
  rw [ht₁, ht₂]

private lemma condCdf_projIcc_ae (C : Copula) (u : ℝ) :
    (fun t ↦ C.condCdf t (Set.projIcc 0 1 zero_le_one u : ℝ)) =ᵐ[unitUniformMeasure]
      fun t ↦ C.condCdf t u := by
  rcases lt_or_ge u 0 with hu0 | hu0
  · filter_upwards [condCdf_zero_ae C] with t ht
    rw [Set.projIcc_of_le_left zero_le_one hu0.le, C.condCdf_of_neg t hu0]
    exact ht
  · rcases le_or_gt u 1 with hu1 | hu1
    · refine Eventually.of_forall fun t ↦ ?_
      rw [Set.projIcc_of_mem zero_le_one ⟨hu0, hu1⟩]
    · refine Eventually.of_forall fun t ↦ ?_
      dsimp only
      rw [Set.projIcc_of_right_le zero_le_one hu1.le]
      change C.condCdf t 1 = C.condCdf t u
      rw [C.condCdf_one, C.condCdf_of_one_le t hu1.le]

/-- Real-extended CDF identity `(C₁.foldProd C₂).cdf u v = ∫ t in 0..1, (C₁.swap).condCdf t u *
C₂.condCdf t v` for all `u, v : ℝ`. -/
theorem cdf_foldProd (C₁ C₂ : Copula) (u v : ℝ) :
    (C₁.foldProd C₂).cdf u v = ∫ t in (0 : ℝ)..1, (C₁.swap).condCdf t u * C₂.condCdf t v := by
  rw [Copula.cdf_def, foldProd_def, ← integral_unitUniformMeasure, ← integral_unitUniformMeasure]
  refine integral_congr_ae ?_
  filter_upwards [condCdf_projIcc_ae C₁.swap u, condCdf_projIcc_ae C₂ v] with t ht₁ ht₂
  rw [ht₁, ht₂]

private lemma ae_Iio_eq_Iic_unitUniformMeasure (u : ℝ) :
    ∀ᵐ t ∂unitUniformMeasure, (t ∈ Set.Iio u) ↔ (t ∈ Set.Iic u) := by
  have hset : (Set.Iio u : Set ℝ) =ᵐ[unitUniformMeasure] Set.Iic u := by
    rw [unitUniformMeasure_def]
    exact ae_restrict_of_ae Iio_ae_eq_Iic
  exact hset

/-- Left identity of `Copula.foldProd`: `Copula.frechetUpper.foldProd C = C`. -/
@[simp]
theorem frechetUpper_foldProd (C : Copula) : Copula.frechetUpper.foldProd C = C := by
  ext u v
  rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
  · have hu : u = 1 := Subtype.ext hu1
    rw [hu, Copula.one_left, Copula.one_left]
  · rw [foldProd_eq_integral_unitUniformMeasure, ← C.cdf_coe,
      ← setIntegral_Iic_kernel_eq C.isCopulaKernel_condCdf u v,
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae ?_
    have hswap : Copula.frechetUpper.swap = Copula.frechetUpper := Copula.swap_frechetUpper
    rw [hswap]
    filter_upwards [condCdf_frechetUpper_ae u, ae_Iio_eq_Iic_unitUniformMeasure u] with t ht htu
    rw [ht]
    by_cases htu' : t < u
    · have hmem : t ∈ Set.Iic (u : ℝ) := htu'.le
      simp [htu', hmem]
    · have hnot : t ∉ Set.Iic (u : ℝ) := fun hm ↦ htu' (htu.mpr hm)
      simp [htu', hnot]

/-- Right identity of `Copula.foldProd`: `C.foldProd Copula.frechetUpper = C`. -/
@[simp]
theorem foldProd_frechetUpper (C : Copula) : C.foldProd Copula.frechetUpper = C := by
  ext u v
  rcases eq_or_lt_of_le v.2.2 with hv1 | hv1
  · have hv : v = 1 := Subtype.ext hv1
    rw [hv, Copula.one_right, Copula.one_right]
  · have hss : C u v = C.swap.swap u v := by rw [C.swap_swap]
    rw [foldProd_eq_integral_unitUniformMeasure, hss, Copula.swap_apply,
      ← (C.swap).cdf_coe, ← setIntegral_Iic_kernel_eq (C.swap).isCopulaKernel_condCdf v u,
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae ?_
    filter_upwards [condCdf_frechetUpper_ae v, ae_Iio_eq_Iic_unitUniformMeasure v] with t ht htv
    rw [ht]
    by_cases htv' : t < v
    · have hmem : t ∈ Set.Iic (v : ℝ) := htv'.le
      simp [htv', hmem]
    · have hnot : t ∉ Set.Iic (v : ℝ) := fun hm ↦ htv' (htv.mpr hm)
      simp [htv', hnot]

/-- Left absorption of the independence copula: `Copula.indep.foldProd C = Copula.indep`. -/
@[simp]
theorem indep_foldProd (C : Copula) : Copula.indep.foldProd C = Copula.indep := by
  ext u v
  rw [foldProd_eq_integral_unitUniformMeasure, Copula.indep_apply]
  have hswap : Copula.indep.swap = Copula.indep := Copula.swap_indep
  rw [hswap]
  have hae : (fun t ↦ Copula.indep.condCdf t u * C.condCdf t v) =ᵐ[unitUniformMeasure]
      fun t ↦ (u : ℝ) * C.condCdf t v := by
    filter_upwards [condCdf_indep_ae u] with t ht
    rw [ht, min_eq_left u.2.2, max_eq_right u.2.1]
  rw [integral_congr_ae hae, integral_const_mul, integral_unitUniformMeasure,
    C.isCopulaKernel_condCdf.integral_eq_self v.2]

/-- Right absorption of the independence copula: `C.foldProd Copula.indep = Copula.indep`. -/
@[simp]
theorem foldProd_indep (C : Copula) : C.foldProd Copula.indep = Copula.indep := by
  ext u v
  rw [foldProd_eq_integral_unitUniformMeasure, Copula.indep_apply]
  have hae : (fun t ↦ (C.swap).condCdf t u * Copula.indep.condCdf t v) =ᵐ[unitUniformMeasure]
      fun t ↦ (C.swap).condCdf t u * (v : ℝ) := by
    filter_upwards [condCdf_indep_ae v] with t ht
    rw [ht, min_eq_left v.2.2, max_eq_right v.2.1]
  rw [integral_congr_ae hae, integral_mul_const, integral_unitUniformMeasure,
    (C.swap).isCopulaKernel_condCdf.integral_eq_self u.2]

/-- Anti-comonotone involution: `Copula.frechetLower.foldProd Copula.frechetLower =
Copula.frechetUpper`. -/
@[simp]
theorem frechetLower_foldProd_frechetLower :
    Copula.frechetLower.foldProd Copula.frechetLower = Copula.frechetUpper := by
  ext u v
  rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
  · have hu : u = 1 := Subtype.ext hu1
    rw [hu, Copula.one_left, Copula.one_left]
  · rcases eq_or_lt_of_le v.2.2 with hv1 | hv1
    · have hv : v = 1 := Subtype.ext hv1
      rw [hv, Copula.one_right, Copula.one_right]
    · rw [foldProd_eq_integral_unitUniformMeasure, Copula.frechetUpper_apply]
      have hswap : Copula.frechetLower.swap = Copula.frechetLower := Copula.swap_frechetLower
      rw [hswap]
      have hae : (fun t ↦ Copula.frechetLower.condCdf t u * Copula.frechetLower.condCdf t v) =ᵐ[
          unitUniformMeasure]
          Set.indicator (Set.Ici (max (1 - (u : ℝ)) (1 - (v : ℝ)))) (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [condCdf_frechetLower_ae u.2.1 hu1,
          condCdf_frechetLower_ae v.2.1 hv1] with t htu htv
        rw [htu, htv]
        simp only [Set.indicator, Set.mem_Ici, max_le_iff]
        split_ifs <;> simp_all
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ici,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def, unitUniformMeasure_def,
        Measure.restrict_apply measurableSet_Ici]
      have hinter : Set.Ici (max (1 - (u : ℝ)) (1 - (v : ℝ))) ∩ Set.Icc (0 : ℝ) 1 =
          Set.Icc (max (1 - (u : ℝ)) (1 - (v : ℝ))) 1 := by
        ext t; simp only [mem_inter_iff, mem_Ici]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩,
          fun h ↦ ⟨h.1, le_trans (sub_nonneg.mpr u.2.2) ((le_max_left _ _).trans h.1), h.2⟩⟩
      rw [hinter, Real.volume_Icc]
      have hlen : 0 ≤ 1 - max (1 - (u : ℝ)) (1 - (v : ℝ)) := by
        have := u.2.1; have := v.2.1; simp [max_le_iff]; constructor <;> linarith
      rw [ENNReal.toReal_ofReal hlen]
      rcases le_total (u : ℝ) (v : ℝ) with huv | huv
      · rw [min_eq_left huv, max_eq_left (by linarith : 1 - (v : ℝ) ≤ 1 - (u : ℝ))]; ring
      · rw [min_eq_right huv, max_eq_right (by linarith : 1 - (u : ℝ) ≤ 1 - (v : ℝ))]; ring

/-- Left linearity of `Copula.foldProd` over convex mixtures `Copula.mix`. -/
theorem mix_foldProd (t : unitInterval) (C₁ C₂ D : Copula) :
    (Copula.mix t C₁ C₂).foldProd D = Copula.mix t (C₁.foldProd D) (C₂.foldProd D) := by
  ext u v
  have hswap_mix : (Copula.mix t C₁ C₂).swap = Copula.mix t C₁.swap C₂.swap := by
    ext x y; simp [Copula.mix_apply, Copula.swap_apply]
  rw [foldProd_eq_integral_unitUniformMeasure, Copula.mix_apply,
    foldProd_eq_integral_unitUniformMeasure, foldProd_eq_integral_unitUniformMeasure, hswap_mix]
  have hae : (fun s ↦ (Copula.mix t C₁.swap C₂.swap).condCdf s u * D.condCdf s v) =ᵐ[
      unitUniformMeasure]
      fun s ↦ (1 - (t : ℝ)) * ((C₁.swap).condCdf s u * D.condCdf s v) +
        (t : ℝ) * ((C₂.swap).condCdf s u * D.condCdf s v) := by
    filter_upwards [condCdf_mix_ae t C₁.swap C₂.swap u] with s hs
    rw [hs]; ring
  rw [integral_congr_ae hae,
    integral_add ((integrable_condCdf_prod C₁ D u v).const_mul _)
      ((integrable_condCdf_prod C₂ D u v).const_mul _),
    integral_const_mul, integral_const_mul]

/-- Right linearity of `Copula.foldProd` over convex mixtures `Copula.mix`. -/
theorem foldProd_mix (t : unitInterval) (C D₁ D₂ : Copula) :
    C.foldProd (Copula.mix t D₁ D₂) = Copula.mix t (C.foldProd D₁) (C.foldProd D₂) := by
  ext u v
  rw [foldProd_eq_integral_unitUniformMeasure, Copula.mix_apply,
    foldProd_eq_integral_unitUniformMeasure, foldProd_eq_integral_unitUniformMeasure]
  have hae : (fun s ↦ (C.swap).condCdf s u * (Copula.mix t D₁ D₂).condCdf s v) =ᵐ[
      unitUniformMeasure]
      fun s ↦ (1 - (t : ℝ)) * ((C.swap).condCdf s u * D₁.condCdf s v) +
        (t : ℝ) * ((C.swap).condCdf s u * D₂.condCdf s v) := by
    filter_upwards [condCdf_mix_ae t D₁ D₂ v] with s hs
    rw [hs]; ring
  rw [integral_congr_ae hae,
    integral_add ((integrable_condCdf_prod C D₁ u v).const_mul _)
      ((integrable_condCdf_prod C D₂ u v).const_mul _),
    integral_const_mul, integral_const_mul]

/-- The $n$-fold Darsow–Nguyen–Olsen iterate `C.foldPow n` of a bivariate copula `C`, with
`C.foldPow 0 = Copula.frechetUpper` and `C.foldPow (n + 1) = (C.foldPow n).foldProd C`. -/
def foldPow (C : Copula) : ℕ → Copula
  | 0 => Copula.frechetUpper
  | n + 1 => (foldPow C n).foldProd C

/-- Zero-step iterate equals `Copula.frechetUpper`. -/
@[simp]
theorem foldPow_zero (C : Copula) : C.foldPow 0 = Copula.frechetUpper := (rfl)

/-- One-step iterate equals `C`. -/
@[simp]
theorem foldPow_one (C : Copula) : C.foldPow 1 = C := by
  rw [foldPow, foldPow_zero, frechetUpper_foldProd]

/-- Inductive step `C.foldPow (n + 1) = (C.foldPow n).foldProd C`. -/
theorem foldPow_succ (C : Copula) (n : ℕ) : C.foldPow (n + 1) = (C.foldPow n).foldProd C := (rfl)

/-- **Longla's independence-perturbation power formula**: for any copula `C`, parameter
`θ ∈ [0, 1]`, and `n : ℕ`, the $n$-fold iterate of `Copula.mix θ Copula.indep C` equals
`Copula.mix ⟨(θ : ℝ) ^ n, ...⟩ Copula.indep (C.foldPow n)`. -/
theorem foldPow_mix_indep (C : Copula) (θ : unitInterval) (n : ℕ) :
    (Copula.mix θ Copula.indep C).foldPow n =
      Copula.mix ⟨(θ : ℝ) ^ n, pow_nonneg θ.2.1 n, pow_le_one₀ θ.2.1 θ.2.2⟩
        Copula.indep (C.foldPow n) := by
  induction n with
  | zero =>
    ext u v
    simp [foldPow_zero, Copula.mix_apply]
  | succ n ih =>
    rw [foldPow_succ, foldPow_succ, ih, mix_foldProd, indep_foldProd, foldProd_mix, foldProd_indep]
    ext u v
    simp only [Copula.mix_apply, pow_succ]
    ring

/-! ### 3. Canonical Copula Transition Markov Kernel and Chapman–Kolmogorov -/

/-- The canonical one-step transition Markov kernel `C.markovKernel : Kernel ℝ ℝ` of a bivariate
copula `C`, sending `u : ℝ` to the pushforward of `unitUniformMeasure` under
`t ↦ C.condQuantile u t`. -/
def markovKernel (C : Copula) : Kernel ℝ ℝ where
  toFun u := unitUniformMeasure.map (fun t : ℝ ↦ C.condQuantile u t)
  measurable' := Measure.measurable_of_measurable_coe _ fun S hS ↦ by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ C.condQuantile p.1 p.2) :=
      measurable_condQuantile C
    have heq : (fun u ↦ (unitUniformMeasure.map (fun t : ℝ ↦ C.condQuantile u t)) S) =
        fun u ↦ ∫⁻ t, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (C.condQuantile u t)
          ∂unitUniformMeasure := by
      ext u
      have hslice : Measurable (fun t : ℝ ↦ C.condQuantile u t) :=
        hmeas.comp measurable_prodMk_left
      rw [Measure.map_apply hslice hS, ← lintegral_indicator_one (hS.preimage hslice)]
      rfl
    rw [heq]
    exact ((measurable_const.indicator hS).comp hmeas).lintegral_prod_right'

/-- `C.markovKernel` is a Markov kernel for every bivariate copula `C`. -/
instance instIsMarkovKernelMarkovKernel (C : Copula) : IsMarkovKernel C.markovKernel where
  isProbabilityMeasure _ :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_condQuantile C).comp measurable_prodMk_left).aemeasurable).mpr inferInstance

/-- For `u ∈ [0, 1]` and all `v : ℝ`, `(C.markovKernel u).real (Set.Iic v) = C.condCdf u v`. -/
theorem markovKernel_real_Iic (C : Copula) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) :
    (C.markovKernel u).real (Set.Iic v) = C.condCdf u v := by
  have hmeas : Measurable (fun t : ℝ ↦ C.condQuantile u t) :=
    (measurable_condQuantile C).comp measurable_prodMk_left
  rw [markovKernel, Kernel.coe_mk, map_measureReal_apply hmeas measurableSet_Iic]
  have hae : ((fun t : ℝ ↦ C.condQuantile u t) ⁻¹' Set.Iic v : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Iic (C.condCdf u v) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with t ht
    simp only [Set.mem_preimage, Set.mem_Iic, Copula.condQuantile_def]
    exact unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) ht.1 ht.2.le v
  rw [measureReal_congr hae,
    measureReal_Iic_unitUniformMeasure_of_mem_Icc ((C.isUnitCdf_condCdf u).mem_Icc v)]

/-- The uniform probability measure `unitUniformMeasure` is stationary for `C.markovKernel`. -/
theorem stationary_markovKernel (C : Copula) :
    C.markovKernel ∘ₘ unitUniformMeasure = unitUniformMeasure := by
  have : IsProbabilityMeasure (C.markovKernel ∘ₘ unitUniformMeasure) := inferInstance
  refine Measure.ext_of_Iic _ _ fun v ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  have hlint : ∫⁻ u, (C.markovKernel u) (Set.Iic v) ∂unitUniformMeasure =
      ENNReal.ofReal (∫ u, C.condCdf u v ∂unitUniformMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_kernel_slice C.isCopulaKernel_condCdf v)
      (Eventually.of_forall fun u ↦ ((C.isUnitCdf_condCdf u).mem_Icc v).1)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
    rw [← ofReal_measureReal, C.markovKernel_real_Iic hu v]
  rw [measureReal_def, Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable _),
    hlint, ENNReal.toReal_ofReal (integral_nonneg fun u ↦ ((C.isUnitCdf_condCdf u).mem_Icc v).1),
    integral_unitUniformMeasure,
    C.isCopulaKernel_condCdf.integral_eq_of_real ⟨zero_le_one, le_rfl⟩ v,
    C.cdf_of_one_le_left le_rfl, measureReal_Iic_unitUniformMeasure, Set.coe_projIcc, min_comm]

private lemma lintegral_measure_eq_lintegral_markovKernel (C : Copula) {g : ℝ × ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, g p ∂C.measure = ∫⁻ u, (∫⁻ t, g (u, t) ∂(C.markovKernel u)) ∂unitUniformMeasure := by
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (p.1, C.condQuantile p.1 p.2)) :=
    measurable_fst.prodMk (measurable_condQuantile C)
  rw [Copula.measure_def, lintegral_map hg hφ]
  change ∫⁻ a, (g ∘ fun p : ℝ × ℝ ↦ (p.1, C.condQuantile p.1 p.2)) a
      ∂(unitUniformMeasure.prod unitUniformMeasure) = _
  rw [lintegral_prod _ (hg.comp hφ).aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hslice : Measurable (fun t : ℝ ↦ C.condQuantile u t) :=
    (measurable_condQuantile C).comp measurable_prodMk_left
  change ∫⁻ y, (g ∘ Prod.mk u) (C.condQuantile u y) ∂unitUniformMeasure = _
  rw [markovKernel, Kernel.coe_mk]
  exact (lintegral_map (hg.comp measurable_prodMk_left) hslice).symm

private lemma map_swap_measure_eq (C : Copula) :
    C.measure.map Prod.swap = C.swap.measure := by
  have : IsProbabilityMeasure (C.measure.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  rw [eq_measure_iff_jointCdf]
  intro x y
  rw [jointCdf_def,
    map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : Prod.swap ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic y ×ˢ Set.Iic x := by
    ext ⟨a, b⟩; simp [and_comm]
  rw [hpre, ← jointCdf_def, C.jointCdf_measure, Copula.cdf_def, Copula.cdf_def, Copula.swap_apply]

/-- **Chapman–Kolmogorov fold-product identity**: integrating the two-step kernel composition
`C₂.markovKernel ∘ₖ C₁.markovKernel` (first `C₁`, then `C₂`) over `(-∞, u]` against
`unitUniformMeasure` yields `(C₁.foldProd C₂).cdf u v`. -/
theorem comp_markovKernel_restrict_Iic_real (C₁ C₂ : Copula) (u v : ℝ) :
    ((C₂.markovKernel ∘ₖ C₁.markovKernel) ∘ₘ
        (unitUniformMeasure.restrict (Set.Iic u))).real (Set.Iic v) =
      (C₁.foldProd C₂).cdf u v := by
  have h1 : ((C₂.markovKernel ∘ₖ C₁.markovKernel) ∘ₘ
      (unitUniformMeasure.restrict (Set.Iic u))) (Set.Iic v) =
      ∫⁻ x in Set.Iic u, (∫⁻ t, C₂.markovKernel t (Set.Iic v) ∂(C₁.markovKernel x))
        ∂unitUniformMeasure := by
    rw [Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.comp_apply' _ _ _ measurableSet_Iic]
  have h2 : ∫⁻ x in Set.Iic u, (∫⁻ t, C₂.markovKernel t (Set.Iic v) ∂(C₁.markovKernel x))
      ∂unitUniformMeasure =
      ∫⁻ p, (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        C₂.markovKernel p.2 (Set.Iic v) ∂C₁.measure := by
    let f : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * C₂.markovKernel p.2 (Set.Iic v)
    have hf : Measurable f :=
      ((measurable_const.indicator measurableSet_Iic).comp measurable_fst).mul
        ((Kernel.measurable_coe _ measurableSet_Iic).comp measurable_snd)
    change _ = ∫⁻ p, f p ∂C₁.measure
    rw [lintegral_measure_eq_lintegral_markovKernel C₁ hf, ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [f]
    by_cases hx : x ∈ Set.Iic u
    · simp [hx]
    · simp [hx]
  have h3 : ∫⁻ p, (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
      C₂.markovKernel p.2 (Set.Iic v) ∂C₁.measure =
      ∫⁻ t, (C₁.swap).markovKernel t (Set.Iic u) * C₂.markovKernel t (Set.Iic v)
        ∂unitUniformMeasure := by
    have hmeas_g : Measurable (fun q : ℝ × ℝ ↦
        (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 * C₂.markovKernel q.1 (Set.Iic v)) :=
      ((measurable_const.indicator measurableSet_Iic).comp measurable_snd).mul
        ((Kernel.measurable_coe _ measurableSet_Iic).comp measurable_fst)
    have hswap_eq : ∫⁻ p, (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        C₂.markovKernel p.2 (Set.Iic v) ∂C₁.measure =
        ∫⁻ q, (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 * C₂.markovKernel q.1 (Set.Iic v)
          ∂(C₁.measure.map Prod.swap) := by
      rw [lintegral_map hmeas_g measurable_swap]
      rfl
    rw [hswap_eq, map_swap_measure_eq,
      lintegral_measure_eq_lintegral_markovKernel C₁.swap hmeas_g]
    refine lintegral_congr fun t ↦ ?_
    dsimp only
    rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Iic),
      lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply_univ,
      one_mul]
  have hlint : ∫⁻ t, (C₁.swap).markovKernel t (Set.Iic u) * C₂.markovKernel t (Set.Iic v)
      ∂unitUniformMeasure =
      ENNReal.ofReal (∫ t, (C₁.swap).condCdf t u * C₂.condCdf t v ∂unitUniformMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_condCdf_prod C₁ C₂ u v)
      (Eventually.of_forall fun t ↦ mul_nonneg
        ((C₁.swap.isUnitCdf_condCdf t).mem_Icc u).1 ((C₂.isUnitCdf_condCdf t).mem_Icc v).1)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
    rw [← ofReal_measureReal, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul measureReal_nonneg,
      C₁.swap.markovKernel_real_Iic ht u, C₂.markovKernel_real_Iic ht v]
  rw [measureReal_def, h1, h2, h3, hlint,
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ mul_nonneg
      ((C₁.swap.isUnitCdf_condCdf t).mem_Icc u).1 ((C₂.isUnitCdf_condCdf t).mem_Icc v).1),
    integral_unitUniformMeasure, cdf_foldProd]

private lemma measure_ext_of_Iic_rat {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : ℚ, μ (Set.Iic (q : ℝ)) = ν (Set.Iic (q : ℝ))) : μ = ν := by
  refine Measure.ext_of_Iic μ ν fun v ↦ ?_
  have hex : ∀ n : ℕ, ∃ q : ℚ, v < (q : ℝ) ∧ (q : ℝ) < v + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right v (by positivity))
  let q : ℕ → ℚ := fun n ↦ Classical.choose (hex n)
  have hq_gt : ∀ n : ℕ, v < (q n : ℝ) := fun n ↦ (Classical.choose_spec (hex n)).1
  have hq_lt : ∀ n : ℕ, (q n : ℝ) < v + 1 / ((n : ℝ) + 1) :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  let S : ℕ → Set ℝ := fun n ↦ ⋂ k ≤ n, Set.Iic (q k : ℝ)
  have hS_anti : Antitone S := fun m n hmn ↦
    Set.iInter₂_mono' fun k hk ↦ ⟨k, hk.trans hmn, le_rfl⟩
  have hS_meas : ∀ n, MeasurableSet (S n) :=
    fun n ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ measurableSet_Iic
  have hS_inter : (⋂ n, S n) = Set.Iic v := by
    ext x
    simp only [S, Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun hxv n k _ ↦ hxv.trans (hq_gt k).le⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hstep : (q n : ℝ) ≤ v + ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        have : 1 < ε * (n : ℝ) := by
          have := (div_lt_iff₀ hε).mp hn
          linarith
        nlinarith
      linarith [hq_lt n]
    exact (hx n n le_rfl).trans hstep
  have hS_eq : ∀ n, μ (S n) = ν (S n) := by
    intro n
    have hfinset : (⋂ k ≤ n, Set.Iic (q k : ℝ)) =
        Set.Iic ((Finset.range (n + 1)).inf'
          Finset.nonempty_range_add_one fun k ↦ (q k : ℝ)) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Iic, Finset.le_inf'_iff, Finset.mem_range,
        Nat.lt_succ_iff]
    have hex_min : ∃ m ≤ n,
        ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one fun k ↦ (q k : ℝ)) =
          (q m : ℝ) := by
      obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf'
        (Finset.nonempty_range_add_one (n := n)) (fun k ↦ (q k : ℝ))
      exact ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), hmeq⟩
    obtain ⟨m, _, hm⟩ := hex_min
    simp only [S, hfinset, hm]
    exact h (q m)
  have ht1 := tendsto_measure_iInter_atTop
    (fun n ↦ (hS_meas n).nullMeasurableSet) hS_anti ⟨0, measure_ne_top μ (S 0)⟩
  have ht2 := tendsto_measure_iInter_atTop
    (fun n ↦ (hS_meas n).nullMeasurableSet) hS_anti ⟨0, measure_ne_top ν (S 0)⟩
  rw [hS_inter] at ht1 ht2
  rw [show (⇑μ ∘ S) = (⇑ν ∘ S) from funext hS_eq] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma markovKernel_foldProd_ae (C₁ C₂ : Copula) :
    ∀ᵐ x ∂unitUniformMeasure,
      (C₁.foldProd C₂).markovKernel x = (C₂.markovKernel ∘ₖ C₁.markovKernel) x := by
  have hrat : ∀ q : ℚ, ∀ᵐ x ∂unitUniformMeasure,
      ((C₁.foldProd C₂).markovKernel x).real (Set.Iic (q : ℝ)) =
        ((C₂.markovKernel ∘ₖ C₁.markovKernel) x).real (Set.Iic (q : ℝ)) := by
    intro q
    have hmeas1 : Measurable fun x ↦ ((C₁.foldProd C₂).markovKernel x).real (Set.Iic (q : ℝ)) :=
      (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal
    have hmeas2 : Measurable fun x ↦
        ((C₂.markovKernel ∘ₖ C₁.markovKernel) x).real (Set.Iic (q : ℝ)) :=
      (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal
    have hint1 : Integrable (fun x ↦ ((C₁.foldProd C₂).markovKernel x).real (Set.Iic (q : ℝ)))
        unitUniformMeasure :=
      Integrable.of_bound hmeas1.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le)
    have hint2 : Integrable
        (fun x ↦ ((C₂.markovKernel ∘ₖ C₁.markovKernel) x).real (Set.Iic (q : ℝ)))
        unitUniformMeasure :=
      Integrable.of_bound hmeas2.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le)
    refine ae_eq_of_setIntegral_Iic_eq hmeas1 hmeas2 hint1 hint2 fun u ↦ ?_
    have hlhs : ∫ x in Set.Iic u,
        ((C₁.foldProd C₂).markovKernel x).real (Set.Iic (q : ℝ)) ∂unitUniformMeasure =
        (C₁.foldProd C₂).cdf u (q : ℝ) := by
      have hae : (fun x ↦ ((C₁.foldProd C₂).markovKernel x).real (Set.Iic (q : ℝ))) =ᵐ[
          unitUniformMeasure] fun x ↦ (C₁.foldProd C₂).condCdf x (q : ℝ) := by
        filter_upwards [ae_mem_Icc_unitUniformMeasure] with x hx
        exact (C₁.foldProd C₂).markovKernel_real_Iic hx (q : ℝ)
      rw [setIntegral_congr_ae measurableSet_Iic (hae.mono fun x hx _ ↦ hx),
        setIntegral_Iic_kernel_eq (C₁.foldProd C₂).isCopulaKernel_condCdf u (q : ℝ)]
    have hrhs : ∫ x in Set.Iic u,
        ((C₂.markovKernel ∘ₖ C₁.markovKernel) x).real (Set.Iic (q : ℝ)) ∂unitUniformMeasure =
        (C₁.foldProd C₂).cdf u (q : ℝ) := by
      have hlint : ∫⁻ x in Set.Iic u,
          ((C₂.markovKernel ∘ₖ C₁.markovKernel) x) (Set.Iic (q : ℝ)) ∂unitUniformMeasure =
          ENNReal.ofReal (∫ x in Set.Iic u,
            ((C₂.markovKernel ∘ₖ C₁.markovKernel) x).real (Set.Iic (q : ℝ))
              ∂unitUniformMeasure) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint2.integrableOn
          (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
        refine lintegral_congr fun _ ↦ ?_
        rw [← ofReal_measureReal]
      rw [← comp_markovKernel_restrict_Iic_real C₁ C₂ u (q : ℝ), measureReal_def,
        Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable _), hlint,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ measureReal_nonneg)]
    rw [hlhs, hrhs]
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  refine measure_ext_of_Iic_rat fun q ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, hx q]

/-- **Associativity of the Darsow–Nguyen–Olsen fold product**:
`(C₁.foldProd C₂).foldProd C₃ = C₁.foldProd (C₂.foldProd C₃)`. -/
theorem foldProd_assoc (C₁ C₂ C₃ : Copula) :
    (C₁.foldProd C₂).foldProd C₃ = C₁.foldProd (C₂.foldProd C₃) := by
  ext u v
  rw [← ((C₁.foldProd C₂).foldProd C₃).cdf_coe, ← (C₁.foldProd (C₂.foldProd C₃)).cdf_coe,
    ← comp_markovKernel_restrict_Iic_real (C₁.foldProd C₂) C₃ u v,
    ← comp_markovKernel_restrict_Iic_real C₁ (C₂.foldProd C₃) u v]
  congr 1
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),
    Measure.bind_apply hS (Kernel.aemeasurable _)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  set N : Set ℝ :=
    {z : ℝ | (C₂.foldProd C₃).markovKernel z S ≠ (C₃.markovKernel ∘ₖ C₂.markovKernel) z S}
  have hN : MeasurableSet N :=
    (measurableSet_eq_fun (Kernel.measurable_coe _ hS) (Kernel.measurable_coe _ hS)).compl
  have hN_null : unitUniformMeasure N = 0 := by
    rw [← ae_iff]
    filter_upwards [markovKernel_foldProd_ae C₂ C₃] with z hz
    simp [hz]
  have hae_push : (fun x ↦ (C₁.markovKernel x) N) =ᵐ[unitUniformMeasure] 0 := by
    rw [← lintegral_eq_zero_iff (Kernel.measurable_coe _ hN),
      ← Measure.bind_apply hN (Kernel.aemeasurable _), C₁.stationary_markovKernel, hN_null]
  filter_upwards [markovKernel_foldProd_ae C₁ C₂, hae_push] with x hx12 hxN
  rw [Kernel.comp_apply' _ _ _ hS, Kernel.comp_apply' _ _ _ hS, hx12, Kernel.comp_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _) (Kernel.measurable_coe _ hS).aemeasurable]
  refine lintegral_congr_ae ?_
  have heqN : {b : ℝ | ¬ ∫⁻ y, (C₃.markovKernel y) S ∂C₂.markovKernel b =
      ((C₂.foldProd C₃).markovKernel b) S} = N := by
    ext b
    simp only [N, Set.mem_ofPred_eq, ne_eq, Kernel.comp_apply' _ _ _ hS, eq_comm]
  rw [Filter.EventuallyEq, ae_iff, heqN]
  exact hxN

private lemma markovKernel_foldPow_ae (C : Copula) (n : ℕ) :
    ∀ᵐ x ∂unitUniformMeasure, (C.foldPow n).markovKernel x = (C.markovKernel ^ n) x := by
  induction n with
  | zero =>
    rw [foldPow_zero, pow_zero]
    have hrat : ∀ q : ℚ, ∀ᵐ x ∂unitUniformMeasure,
        (Copula.frechetUpper.markovKernel x).real (Set.Iic (q : ℝ)) =
          (Measure.dirac x).real (Set.Iic (q : ℝ)) := by
      intro q
      have hne : ∀ᵐ x ∂unitUniformMeasure, x ≠ (q : ℝ) := by
        rw [ae_iff]
        simp [measure_singleton]
      filter_upwards [ae_mem_Icc_unitUniformMeasure,
        condCdf_frechetUpper_ae (q : ℝ), hne] with x hx hcond hxne
      rw [Copula.frechetUpper.markovKernel_real_Iic hx (q : ℝ), hcond,
        measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      by_cases hxq : x < (q : ℝ)
      · have hle : x ≤ (q : ℝ) := hxq.le
        simp [hxq, hle]
      · have hnle : ¬ x ≤ (q : ℝ) := fun hle ↦ hxq (lt_of_le_of_ne hle hxne)
        simp [hxq, hnle]
    filter_upwards [ae_all_iff.mpr hrat] with x hx
    change Copula.frechetUpper.markovKernel x = Kernel.id x
    rw [Kernel.id_apply]
    refine measure_ext_of_Iic_rat fun q ↦ ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal, hx q]
  | succ n ih =>
    rw [foldPow_succ, show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one]
    filter_upwards [markovKernel_foldProd_ae (C.foldPow n) C, ih] with x hprod hih
    rw [hprod]
    refine Measure.ext fun S hS ↦ ?_
    rw [Kernel.comp_apply' _ _ _ hS, Kernel.comp_apply' _ _ _ hS, hih]

private lemma markovChainLaw_pair_Iic_lintegral (C : Copula) (n : ℕ) (u v : ℝ) :
    TauCeti.Probability.markovChainLaw unitUniformMeasure C.markovKernel
        ((fun ω : ℕ → ℝ ↦ (ω 0, ω n)) ⁻¹' (Set.Iic u ×ˢ Set.Iic v)) =
      ∫⁻ x in Set.Iic u, (C.markovKernel ^ n) x (Set.Iic v) ∂unitUniformMeasure := by
  have h0m : Measurable (fun ω : ℕ → ℝ ↦ ω 0) := measurable_pi_apply 0
  have hnm : Measurable (fun ω : ℕ → ℝ ↦ ω n) := measurable_pi_apply n
  have hS : MeasurableSet ((fun ω : ℕ → ℝ ↦ (ω 0, ω n)) ⁻¹' (Set.Iic u ×ˢ Set.Iic v)) :=
    ((measurableSet_Iic.prod measurableSet_Iic).preimage (h0m.prodMk hnm))
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS (Kernel.aemeasurable _),
    ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.markovChainKernel_apply]
  by_cases hx : x ≤ u
  · simp only [Set.mem_Iic, hx, Set.indicator_of_mem]
    set P₀ := TauCeti.Probability.markovChainLaw (Measure.dirac x) C.markovKernel
    have h0 : P₀ ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic u) = 1 := by
      rw [← Measure.map_apply h0m measurableSet_Iic,
        TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.dirac_apply' _ measurableSet_Iic]
      simp [hx]
    have hcompl0 : P₀ ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic u)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (h0m measurableSet_Iic), h0, tsub_self]
    have hsplit := measure_inter_add_sdiff (μ := P₀)
      (s := (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Set.Iic v)
      (t := (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic u) (h0m measurableSet_Iic)
    have hdiff0 : P₀ (((fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Set.Iic v) \
        ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic u)) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) hcompl0
    have hinter : P₀ ((fun ω : ℕ → ℝ ↦ (ω 0, ω n)) ⁻¹' (Set.Iic u ×ˢ Set.Iic v)) =
        P₀ ((fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Set.Iic v) := by
      have hset : ((fun ω : ℕ → ℝ ↦ (ω 0, ω n)) ⁻¹' (Set.Iic u ×ˢ Set.Iic v)) =
          ((fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Set.Iic v) ∩ ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic u) := by
        ext ω; simp [and_comm]
      rw [hset, ← hsplit, hdiff0, add_zero]
    rw [hinter, ← Measure.map_apply hnm measurableSet_Iic, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (Kernel.measurable _)]
  · simp only [Set.mem_Iic, hx, not_false_eq_true, Set.indicator_of_notMem]
    set P₀ := TauCeti.Probability.markovChainLaw (Measure.dirac x) C.markovKernel
    have h0 : P₀ ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic u) = 0 := by
      rw [← Measure.map_apply h0m measurableSet_Iic,
        TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.dirac_apply' _ measurableSet_Iic]
      simp [hx]
    exact measure_mono_null (fun _ h ↦ h.1) h0

/-- **Lag-$n$ two-time distribution of a stationary copula-based Markov chain**: for any bivariate
copula `C` and `n : ℕ`, the joint law of `(X₀, Xₙ)` under
`TauCeti.Probability.markovChainLaw unitUniformMeasure C.markovKernel` equals
`(C.foldPow n).measure`. -/
theorem markovChainLaw_pair_eq_foldPow_measure (C : Copula) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw unitUniformMeasure C.markovKernel).map
        (fun ω : ℕ → ℝ ↦ (ω 0, ω n)) =
      (C.foldPow n).measure := by
  have hmk : IsMarkovKernel (C.markovKernel ^ n) := by
    induction n with
    | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
    | succ n ih =>
      rw [pow_succ]
      change IsMarkovKernel ((C.markovKernel ^ n) ∘ₖ C.markovKernel)
      have := ih
      infer_instance
  have hmeas_pair : Measurable (fun ω : ℕ → ℝ ↦ (ω 0, ω n)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply n)
  have : IsProbabilityMeasure
      ((TauCeti.Probability.markovChainLaw unitUniformMeasure C.markovKernel).map
        (fun ω : ℕ → ℝ ↦ (ω 0, ω n))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_pair.aemeasurable).mpr inferInstance
  rw [eq_measure_iff_jointCdf]
  intro u v
  rw [← setIntegral_Iic_kernel_eq (C.foldPow n).isCopulaKernel_condCdf u v,
    jointCdf_def, map_measureReal_apply hmeas_pair (measurableSet_Iic.prod measurableSet_Iic)]
  have hint : Integrable (fun x ↦ ((C.markovKernel ^ n) x).real (Set.Iic v))
      (unitUniformMeasure.restrict (Set.Iic u)) :=
    (Integrable.of_bound
      (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))).integrableOn
  have hlint : ∫⁻ x in Set.Iic u, (C.markovKernel ^ n) x (Set.Iic v) ∂unitUniformMeasure =
      ENNReal.ofReal
        (∫ x in Set.Iic u, ((C.markovKernel ^ n) x).real (Set.Iic v) ∂unitUniformMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_measureReal (measure_ne_top ((C.markovKernel ^ n) x) _)]
  rw [measureReal_def, markovChainLaw_pair_Iic_lintegral C n u v, hlint,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ measureReal_nonneg)]
  refine setIntegral_congr_ae measurableSet_Iic ?_
  filter_upwards [ae_mem_Icc_unitUniformMeasure, markovKernel_foldPow_ae C n] with x hx hpow _
  rw [← hpow, (C.foldPow n).markovKernel_real_Iic hx v]

/-- Non-degeneracy witness: the fold product of `Copula.frechetUpper` with itself equals
`Copula.frechetUpper` and differs from the independence copula `Copula.indep`. -/
theorem exists_foldProd_ne_indep :
    ∃ C₁ C₂ : Copula, C₁.foldProd C₂ ≠ Copula.indep := by
  refine ⟨Copula.frechetUpper, Copula.frechetUpper, fun h ↦ ?_⟩
  rw [frechetUpper_foldProd] at h
  have hval := congr_arg (fun C : Copula ↦ C (⟨1 / 2, by norm_num⟩ : unitInterval)
    (⟨1 / 2, by norm_num⟩ : unitInterval)) h
  rw [Copula.frechetUpper_apply, Copula.indep_apply] at hval
  norm_num at hval

end Copula

end ProbabilityTheory
