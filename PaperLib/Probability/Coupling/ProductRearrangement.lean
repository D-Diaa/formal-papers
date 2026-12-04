module

public import PaperLib.Probability.Copula.Measure

import PaperLib.Statistics.Dependence.Quadrant.Hoeffding
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Real

/-!
# Fréchet–Hoeffding Product Rearrangement and Discontinuous Monotone Quantile Invariance

This module proves reflection invariance of `unitUniformMeasure` and coordinate-swap symmetry of
`MeasureTheory.Measure.antitheticCoupling`, establishes the sharp
upper-tail Fréchet–Hoeffding inequalities and their simultaneous threshold-wise attainment without
atomlessness assumptions, proves the bivariate exceedance layer-cake identity on `[0, ∞)²`,
and proves the **Fréchet–Hoeffding Product Rearrangement Theorem** in both the unconditional
`ℝ≥0∞` lower-integral form and the real Bochner-integral form (under either `MemLp id 2` or
bounded nonnegative interval support), together with almost-everywhere quantile invariance under
possibly discontinuous nondecreasing maps on order-connected full-mass sets and strict separation
witnesses on two-point laws.

## Main declarations

* `ProbabilityTheory.map_one_sub_unitUniformMeasure`,
  `ProbabilityTheory.measurePreserving_one_sub_unitUniformMeasure`,
  `MeasureTheory.Measure.map_swap_antitheticCoupling`: reflection invariance of
  `unitUniformMeasure` and coordinate-swap symmetry of `antitheticCoupling`.
* `ProbabilityTheory.frechetLower_le_measureReal_Ioi_prod`,
  `ProbabilityTheory.measureReal_Ioi_prod_le_frechetUpper`,
  `ProbabilityTheory.quantileCoupling_measureReal_Ioi_prod`,
  `ProbabilityTheory.antitheticCoupling_measureReal_Ioi_prod`: upper-tail Fréchet–Hoeffding
  bounds and simultaneous attainment at every `(s, t) : ℝ × ℝ`, including marginals with atoms.
* `ProbabilityTheory.lintegral_ofReal_mul_eq_lintegral_Ioi_prod`: bivariate exceedance layer-cake
  identity for measures supported almost everywhere on `[0, ∞) × [0, ∞)`.
* `ProbabilityTheory.lintegral_quantile_mul_one_sub_le_lintegral_ofReal_mul`,
  `ProbabilityTheory.lintegral_ofReal_mul_le_lintegral_quantile_mul`,
  `ProbabilityTheory.integral_quantile_mul_one_sub_le_of_memLp`,
  `ProbabilityTheory.integral_mul_le_integral_quantile_mul_of_memLp`,
  `ProbabilityTheory.integral_quantile_mul_one_sub_le_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_mul_le_integral_quantile_mul_of_ae_mem_Icc`,
  `ProbabilityTheory.csInf_image_integral_mul_isCoupling_of_memLp`,
  `ProbabilityTheory.csSup_image_integral_mul_isCoupling_of_memLp`,
  `ProbabilityTheory.csInf_image_integral_mul_isCoupling_of_ae_mem_Icc`,
  `ProbabilityTheory.csSup_image_integral_mul_isCoupling_of_ae_mem_Icc`: `ℝ≥0∞` and Bochner-integral
  Fréchet–Hoeffding product rearrangement bounds, attainment, and `sInf`/`sSup` characterizations.
* `ProbabilityTheory.aemeasurable_of_monotoneOn_ordConnected`,
  `ProbabilityTheory.quantile_map_ae_of_monotoneOn`,
  `ProbabilityTheory.quantile_map_ae_of_monotone`,
  `ProbabilityTheory.integral_quantile_mul_quantile_map_of_monotoneOn`,
  `ProbabilityTheory.integral_quantile_mul_quantile_map_one_sub_of_monotoneOn`: `μ`-a.e.
  measurability and almost-everywhere quantile invariance under discontinuous monotone maps, with
  interval-integral corollaries.
* `ProbabilityTheory.twoPointMeasure`, `ProbabilityTheory.strict_separation_twoPointMeasure`,
  `ProbabilityTheory.exists_strict_separation_nonneg_product`: strict two-point separation
  `L < E_indep < U` and hypothesis-sharpness witnesses.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Extremal Fréchet–Hoeffding Quantile Couplings -/

/-- Reflection `u ↦ 1 - u` preserves the unit uniform probability measure on `[0, 1]`. -/
@[simp, grind =]
theorem map_one_sub_unitUniformMeasure :
    unitUniformMeasure.map (fun u : ℝ ↦ 1 - u) = unitUniformMeasure := by
  rw [unitUniformMeasure_eq_Ioo]
  ext s hs
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have hvol : volume.map (fun u : ℝ ↦ 1 - u) = volume := by
    have hfun : (fun u : ℝ ↦ 1 - u) = fun u ↦ (-1 : ℝ) * u + 1 := funext fun u ↦ by ring
    rw [hfun, TauCeti.map_volume_mul_add (by norm_num) 1]; simp
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 =
      (fun u : ℝ ↦ 1 - u) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioo, and_congr_right_iff]; intro _
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hs.preimage hmeas), hpre,
    ← Measure.map_apply hmeas (hs.inter measurableSet_Ioo), hvol, Measure.restrict_apply hs]

/-- Reflection `u ↦ 1 - u` is measure-preserving for `unitUniformMeasure`. -/
theorem measurePreserving_one_sub_unitUniformMeasure :
    MeasurePreserving (fun u : ℝ ↦ 1 - u) unitUniformMeasure unitUniformMeasure :=
  ⟨by fun_prop, map_one_sub_unitUniformMeasure⟩

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- Coordinate-swap symmetry of `MeasureTheory.Measure.antitheticCoupling`. -/
@[simp, grind =]
theorem map_swap_antitheticCoupling (μ ν : Measure ℝ) :
    (μ.antitheticCoupling ν).map Prod.swap = ν.antitheticCoupling μ := by
  have hcomp : Prod.swap ∘ (fun u : ℝ ↦ (μ.quantile u, ν.quantile (1 - u))) =
      (fun v : ℝ ↦ (ν.quantile v, μ.quantile (1 - v))) ∘ (fun u : ℝ ↦ 1 - u) := by
    ext u <;> simp
  rw [antitheticCoupling_def, antitheticCoupling_def,
    Measure.map_map measurable_swap (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← ProbabilityTheory.unitUniformMeasure_eq_Ioo,
    ProbabilityTheory.map_one_sub_unitUniformMeasure]

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 2. Fréchet–Hoeffding Upper-Tail Bounds and Simultaneous Attainment -/

/-- **Fréchet–Hoeffding upper-tail lower bound**: every coupling `π` of probability measures `μ`
and `ν` satisfies `max 0 (μ.real (Ioi s) + ν.real (Ioi t) - 1) ≤ π.real (Ioi s ×ˢ Ioi t)`. -/
theorem frechetLower_le_measureReal_Ioi_prod {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (s t : ℝ) :
    max 0 (μ.real (Set.Ioi s) + ν.real (Set.Ioi t) - 1) ≤ π.real (Set.Ioi s ×ˢ Set.Ioi t) := by
  have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  refine max_le measureReal_nonneg ?_
  have hsurv := jointSurvival_eq π s t
  rw [jointSurvival_def, hπ.fst_eq, hπ.snd_eq] at hsurv
  have hcdf : 0 ≤ jointCdf π s t := jointCdf_nonneg π s t
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]; linarith

/-- **Fréchet–Hoeffding upper-tail upper bound**: every coupling `π` of probability measures `μ`
and `ν` satisfies `π.real (Set.Ioi s ×ˢ Set.Ioi t) ≤ min (μ.real (Set.Ioi s)) (ν.real (Ioi t))`. -/
theorem measureReal_Ioi_prod_le_frechetUpper {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (s t : ℝ) :
    π.real (Set.Ioi s ×ˢ Set.Ioi t) ≤ min (μ.real (Set.Ioi s)) (ν.real (Set.Ioi t)) := by
  have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  refine le_min ?_ ?_
  · calc π.real (Set.Ioi s ×ˢ Set.Ioi t) ≤ π.real (Set.Ioi s ×ˢ Set.univ) :=
          measureReal_mono (Set.prod_mono Subset.rfl (subset_univ _))
      _ = μ.real (Set.Ioi s) := by
          rw [measureReal_def, hπ.measure_prod_univ measurableSet_Ioi, ← measureReal_def]
  · calc π.real (Set.Ioi s ×ˢ Set.Ioi t) ≤ π.real (Set.univ ×ˢ Set.Ioi t) :=
          measureReal_mono (Set.prod_mono (subset_univ _) Subset.rfl)
      _ = ν.real (Set.Ioi t) := by
          rw [measureReal_def, hπ.measure_univ_prod measurableSet_Ioi, ← measureReal_def]

/-- **Simultaneous comonotone attainment of the upper-tail Fréchet–Hoeffding bound** at every
`(s, t) : ℝ × ℝ` (with or without atoms). -/
@[simp, grind =]
theorem quantileCoupling_measureReal_Ioi_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ) :
    (μ.quantileCoupling ν).real (Set.Ioi s ×ˢ Set.Ioi t) =
      min (μ.real (Set.Ioi s)) (ν.real (Set.Ioi t)) := by
  have hsurv := jointSurvival_eq (μ.quantileCoupling ν) s t
  rw [jointSurvival_def, (μ.isCoupling_quantileCoupling ν).fst_eq,
    (μ.isCoupling_quantileCoupling ν).snd_eq, jointCdf_quantileCoupling] at hsurv
  rw [hsurv, Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
  rcases le_total (cdf μ s) (cdf ν t) with hle | hle
  · rw [min_eq_left hle, min_eq_right (by linarith)]; ring
  · rw [min_eq_right hle, min_eq_left (by linarith)]; ring

/-- **Simultaneous countermonotone attainment of the lower Fréchet–Hoeffding upper-tail bound** at
every `(s, t) : ℝ × ℝ` (with or without atoms). -/
@[simp, grind =]
theorem antitheticCoupling_measureReal_Ioi_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ) :
    (μ.antitheticCoupling ν).real (Set.Ioi s ×ˢ Set.Ioi t) =
      max 0 (μ.real (Set.Ioi s) + ν.real (Set.Ioi t) - 1) := by
  have hsurv := jointSurvival_eq (μ.antitheticCoupling ν) s t
  rw [jointSurvival_def, (μ.isCoupling_antitheticCoupling ν).fst_eq,
    (μ.isCoupling_antitheticCoupling ν).snd_eq, jointCdf_antitheticCoupling] at hsurv
  rw [hsurv, Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
  rcases le_total (cdf μ s + cdf ν t - 1) 0 with hle | hle
  · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
  · rw [max_eq_left hle, max_eq_left (by linarith)]; ring

private lemma antitheticCoupling_Ioi_prod_le {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (s t : ℝ) :
    μ.antitheticCoupling ν (Set.Ioi s ×ˢ Set.Ioi t) ≤ π (Set.Ioi s ×ˢ Set.Ioi t) := by
  have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  rw [← ofReal_measureReal, ← ofReal_measureReal, antitheticCoupling_measureReal_Ioi_prod]
  exact ENNReal.ofReal_le_ofReal (frechetLower_le_measureReal_Ioi_prod hπ s t)

private lemma measure_Ioi_prod_le_quantileCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (s t : ℝ) :
    π (Set.Ioi s ×ˢ Set.Ioi t) ≤ μ.quantileCoupling ν (Set.Ioi s ×ˢ Set.Ioi t) := by
  have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  rw [← ofReal_measureReal, ← ofReal_measureReal, quantileCoupling_measureReal_Ioi_prod]
  exact ENNReal.ofReal_le_ofReal (measureReal_Ioi_prod_le_frechetUpper hπ s t)

/-! ### 3. Bivariate Layer-Cake Exceedance Identity -/

/-- **Bivariate layer-cake exceedance identity**: for any Borel measure `π` on `ℝ × ℝ` supported
almost everywhere on `[0, ∞) × [0, ∞)` (including every nonnegative probability measure),
`∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π =
∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), π (Set.Ioi s ×ˢ Set.Ioi t)`. -/
theorem lintegral_ofReal_mul_eq_lintegral_Ioi_prod {π : Measure (ℝ × ℝ)}
    (hπ : ∀ᵐ z ∂π, 0 ≤ z.1 ∧ 0 ≤ z.2) :
    ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), π (Set.Ioi s ×ˢ Set.Ioi t) := by
  have hmul : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.1 * z.2)) =ᵐ[π]
      fun z : ℝ × ℝ ↦ ENNReal.ofReal z.2 * ENNReal.ofReal z.1 := by
    filter_upwards [hπ] with z hz; rw [mul_comm z.1 z.2, ENNReal.ofReal_mul hz.2]
  rw [lintegral_congr_ae hmul,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter π
      (f := fun z : ℝ × ℝ ↦ ENNReal.ofReal z.2) (g := fun z : ℝ × ℝ ↦ ENNReal.ofReal z.1)
      (by fun_prop) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  congr 1; ext ⟨x, y⟩
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_Ioi]
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mem_Ioi.mp ht).le,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mem_Ioi.mp hs).le, and_comm]

private lemma measure_Iio_zero_eq_zero_iff_ae_nonneg {μ : Measure ℝ} :
    μ (Set.Iio (0 : ℝ)) = 0 ↔ ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
  rw [ae_iff, hset]

/-- Any coupling of measures supported on `[0, ∞)` is supported a.e. on `[0, ∞) × [0, ∞)`. -/
theorem ae_nonneg_of_isCoupling_of_Iio_zero {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    ∀ᵐ z ∂π, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  (hπ.measurePreserving_fst.quasiMeasurePreserving.ae
      (measure_Iio_zero_eq_zero_iff_ae_nonneg.mp hμ)).and
    (hπ.measurePreserving_snd.quasiMeasurePreserving.ae
      (measure_Iio_zero_eq_zero_iff_ae_nonneg.mp hν))

/-- Bivariate layer-cake exceedance identity for any coupling of measures supported on `[0, ∞)`. -/
theorem lintegral_ofReal_mul_eq_lintegral_Ioi_prod_of_isCoupling {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} (hπ : TauCeti.IsCoupling π μ ν) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) :
    ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), π (Set.Ioi s ×ˢ Set.Ioi t) :=
  lintegral_ofReal_mul_eq_lintegral_Ioi_prod (ae_nonneg_of_isCoupling_of_Iio_zero hπ hμ hν)

/-! ### 4. Fréchet–Hoeffding Product Rearrangement Theorem -/

/-- Lower-integral quantile representation for `μ.quantileCoupling ν`. -/
theorem lintegral_ofReal_mul_quantileCoupling (μ ν : Measure ℝ) :
    ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂(μ.quantileCoupling ν) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u * ν.quantile u) := by
  rw [Measure.quantileCoupling_def, lintegral_map (by fun_prop) (by fun_prop)]

/-- Lower-integral quantile representation for `μ.antitheticCoupling ν`. -/
theorem lintegral_ofReal_mul_antitheticCoupling (μ ν : Measure ℝ) :
    ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂(μ.antitheticCoupling ν) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u * ν.quantile (1 - u)) := by
  rw [Measure.antitheticCoupling_def, lintegral_map (by fun_prop) (by fun_prop)]

section LIntegralRearrangement

variable {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Unconditional `ℝ≥0∞` Fréchet–Hoeffding lower bound (coupling form)** on `[0, ∞)`. -/
theorem lintegral_ofReal_mul_antitheticCoupling_le (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂(μ.antitheticCoupling ν) ≤
      ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  rw [lintegral_ofReal_mul_eq_lintegral_Ioi_prod_of_isCoupling
      (μ.isCoupling_antitheticCoupling ν) hμ hν,
    lintegral_ofReal_mul_eq_lintegral_Ioi_prod_of_isCoupling hπ hμ hν]
  exact setLIntegral_mono' measurableSet_Ioi fun s _ ↦
    setLIntegral_mono' measurableSet_Ioi fun t _ ↦ antitheticCoupling_Ioi_prod_le hπ s t

/-- **Unconditional `ℝ≥0∞` Fréchet–Hoeffding upper bound (coupling form)** on `[0, ∞)`. -/
theorem lintegral_ofReal_mul_le_quantileCoupling (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π ≤
      ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂(μ.quantileCoupling ν) := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  rw [lintegral_ofReal_mul_eq_lintegral_Ioi_prod_of_isCoupling hπ hμ hν,
    lintegral_ofReal_mul_eq_lintegral_Ioi_prod_of_isCoupling
      (μ.isCoupling_quantileCoupling ν) hμ hν]
  exact setLIntegral_mono' measurableSet_Ioi fun s _ ↦
    setLIntegral_mono' measurableSet_Ioi fun t _ ↦ measure_Ioi_prod_le_quantileCoupling hπ s t

/-- **Unconditional `ℝ≥0∞` Fréchet–Hoeffding product rearrangement lower bound** on `[0, ∞)`. -/
theorem lintegral_quantile_mul_one_sub_le_lintegral_ofReal_mul (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u * ν.quantile (1 - u))) ≤
      ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π := by
  rw [← lintegral_ofReal_mul_antitheticCoupling]
  exact lintegral_ofReal_mul_antitheticCoupling_le hπ hμ hν

/-- **Unconditional `ℝ≥0∞` Fréchet–Hoeffding product rearrangement upper bound** on `[0, ∞)`. -/
theorem lintegral_ofReal_mul_le_lintegral_quantile_mul (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    (∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π) ≤
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u * ν.quantile u) := by
  rw [← lintegral_ofReal_mul_quantileCoupling]
  exact lintegral_ofReal_mul_le_quantileCoupling hπ hμ hν

/-- Exact `sInf` characterization in `ℝ≥0∞` over `{π | TauCeti.IsCoupling π μ ν}` on `[0, ∞)`. -/
theorem sInf_image_lintegral_ofReal_mul_isCoupling [IsProbabilityMeasure ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    sInf ((fun π : Measure (ℝ × ℝ) ↦ ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π) ''
        {π | TauCeti.IsCoupling π μ ν}) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u * ν.quantile (1 - u)) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · rw [← lintegral_ofReal_mul_antitheticCoupling]
    exact sInf_le ⟨μ.antitheticCoupling ν, μ.isCoupling_antitheticCoupling ν, rfl⟩
  · rintro _ ⟨π, hπ, rfl⟩; exact lintegral_quantile_mul_one_sub_le_lintegral_ofReal_mul hπ hμ hν

/-- Exact `sSup` characterization in `ℝ≥0∞` over `{π | TauCeti.IsCoupling π μ ν}` on `[0, ∞)`. -/
theorem sSup_image_lintegral_ofReal_mul_isCoupling [IsProbabilityMeasure ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    sSup ((fun π : Measure (ℝ × ℝ) ↦ ∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π) ''
        {π | TauCeti.IsCoupling π μ ν}) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u * ν.quantile u) := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨π, hπ, rfl⟩; exact lintegral_ofReal_mul_le_lintegral_quantile_mul hπ hμ hν
  · rw [← lintegral_ofReal_mul_quantileCoupling]
    exact le_sSup ⟨μ.quantileCoupling ν, μ.isCoupling_quantileCoupling ν, rfl⟩

end LIntegralRearrangement

/-! #### 4b. Real Bochner-Integral Product Rearrangement (`MemLp id 2` and Bounded `[0, a]`) -/

/-- Bochner product expectation under `μ.quantileCoupling ν` equals
`∫ u in 0..1, μ.quantile u * ν.quantile u`. -/
theorem integral_mul_quantileCoupling (μ ν : Measure ℝ) :
    ∫ z, z.1 * z.2 ∂(μ.quantileCoupling ν) = ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile u := by
  rw [Measure.quantileCoupling_def,
    integral_map (f := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) (by fun_prop),
    ← unitUniformMeasure_eq_Ioo, integral_unitUniformMeasure]

/-- Bochner product expectation under `μ.antitheticCoupling ν` equals
`∫ u in 0..1, μ.quantile u * ν.quantile (1 - u)`. -/
theorem integral_mul_antitheticCoupling (μ ν : Measure ℝ) :
    ∫ z, z.1 * z.2 ∂(μ.antitheticCoupling ν) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile (1 - u) := by
  rw [Measure.antitheticCoupling_def,
    integral_map (f := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) (by fun_prop),
    ← unitUniformMeasure_eq_Ioo, integral_unitUniformMeasure]

private lemma memLp_fst_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) : MemLp Prod.fst 2 π :=
  (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
    (by rw [← Measure.fst, hπ.fst_eq]; exact hμ)

private lemma memLp_snd_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hν : MemLp id 2 ν) : MemLp Prod.snd 2 π :=
  (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
    (by rw [← Measure.snd, hπ.snd_eq]; exact hν)

/-- Under `MemLp id 2 μ` and `MemLp id 2 ν`, `z ↦ z.1 * z.2` is integrable under any coupling. -/
theorem integrable_mul_of_isCoupling_of_memLp {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π :=
  (memLp_fst_of_isCoupling hπ hμ).integrable_mul (memLp_snd_of_isCoupling hπ hν)

private lemma integral_mul_le_of_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (h₁ : TauCeti.IsCoupling π₁ μ ν) (h₂ : TauCeti.IsCoupling π₂ μ ν)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y) :
    (∫ z, z.1 * z.2 ∂π₁) ≤ ∫ z, z.1 * z.2 ∂π₂ := by
  have hp₁ : IsProbabilityMeasure π₁ := h₁.isProbabilityMeasure
  have hp₂ : IsProbabilityMeasure π₂ := h₂.isProbabilityMeasure
  have hf₁ := memLp_fst_of_isCoupling h₁ hμ; have hs₁ := memLp_snd_of_isCoupling h₁ hν
  have hf₂ := memLp_fst_of_isCoupling h₂ hμ; have hs₂ := memLp_snd_of_isCoupling h₂ hν
  have heq : ∀ {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (h : TauCeti.IsCoupling π μ ν),
      (∫ z, z.1 * z.2 ∂π) = (∫ x, x ∂μ) * (∫ y, y ∂ν) + cov[Prod.fst, Prod.snd; π] := by
    intro π _ h
    have hc := covariance_eq_sub (memLp_fst_of_isCoupling h hμ) (memLp_snd_of_isCoupling h hν)
    dsimp only [Pi.mul_apply] at hc
    rw [h.integral_comp_fst (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      h.integral_comp_snd (f := fun y : ℝ ↦ y) aestronglyMeasurable_id] at hc
    linarith
  have hcov : cov[Prod.fst, Prod.snd; π₁] ≤ cov[Prod.fst, Prod.snd; π₂] := by
    rw [covariance_fst_snd_eq_integral_jointCdf_sub hf₁ hs₁,
      covariance_fst_snd_eq_integral_jointCdf_sub hf₂ hs₂]
    refine integral_mono (integrable_jointCdf_sub hf₁ hs₁) (integrable_jointCdf_sub hf₂ hs₂)
      fun p ↦ ?_
    rw [h₁.fst_eq, h₁.snd_eq, h₂.fst_eq, h₂.snd_eq]; exact sub_le_sub_right (hcdf p.1 p.2) _
  linarith [heq h₁, heq h₂]

section MemLpRearrangement

variable {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]

/-- Under `MemLp id 2`, `u ↦ μ.quantile u * ν.quantile u` is interval integrable on `0..1`. -/
theorem intervalIntegrable_quantile_mul_of_memLp [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    IntervalIntegrable (fun u ↦ μ.quantile u * ν.quantile u) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hmap := integrable_mul_of_isCoupling_of_memLp (μ.isCoupling_quantileCoupling ν) hμ hν
  rw [Measure.quantileCoupling_def] at hmap
  have hint := (integrable_map_measure (by fun_prop) (by fun_prop)).mp hmap
  rwa [← unitUniformMeasure_eq_Ioo, unitUniformMeasure_def,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at hint

/-- Under `MemLp id 2`, `u ↦ μ.quantile u * ν.quantile (1 - u)` is interval integrable on `0..1`. -/
theorem intervalIntegrable_quantile_mul_one_sub_of_memLp [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    IntervalIntegrable (fun u ↦ μ.quantile u * ν.quantile (1 - u)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hmap := integrable_mul_of_isCoupling_of_memLp (μ.isCoupling_antitheticCoupling ν) hμ hν
  rw [Measure.antitheticCoupling_def] at hmap
  have hint := (integrable_map_measure (by fun_prop) (by fun_prop)).mp hmap
  rwa [← unitUniformMeasure_eq_Ioo, unitUniformMeasure_def,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at hint

/-- **Real Bochner Fréchet–Hoeffding lower bound under `MemLp id 2` (coupling form)**. -/
theorem integral_mul_antitheticCoupling_le_of_memLp (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (∫ z, z.1 * z.2 ∂(μ.antitheticCoupling ν)) ≤ ∫ z, z.1 * z.2 ∂π := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  refine integral_mul_le_of_jointCdf_le (μ.isCoupling_antitheticCoupling ν) hπ hμ hν
    fun x y ↦ ?_
  rw [jointCdf_antitheticCoupling]; exact frechetLower_le_jointCdf hπ x y

/-- **Real Bochner Fréchet–Hoeffding upper bound under `MemLp id 2` (coupling form)**. -/
theorem integral_mul_le_quantileCoupling_of_memLp (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (∫ z, z.1 * z.2 ∂π) ≤ ∫ z, z.1 * z.2 ∂(μ.quantileCoupling ν) := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  refine integral_mul_le_of_jointCdf_le hπ (μ.isCoupling_quantileCoupling ν) hμ hν fun x y ↦ ?_
  rw [jointCdf_quantileCoupling]; exact jointCdf_le_frechetUpper hπ x y

/-- **Real Bochner Fréchet–Hoeffding product rearrangement lower bound (`MemLp id 2`)**. -/
theorem integral_quantile_mul_one_sub_le_of_memLp (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile (1 - u)) ≤ ∫ z, z.1 * z.2 ∂π := by
  rw [← integral_mul_antitheticCoupling]
  exact integral_mul_antitheticCoupling_le_of_memLp hπ hμ hν

/-- **Real Bochner Fréchet–Hoeffding product rearrangement upper bound (`MemLp id 2`)**. -/
theorem integral_mul_le_integral_quantile_mul_of_memLp (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (∫ z, z.1 * z.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile u := by
  rw [← integral_mul_quantileCoupling]
  exact integral_mul_le_quantileCoupling_of_memLp hπ hμ hν

/-- **Exact `sInf` product rearrangement identity (`MemLp id 2`)** over `{π | IsCoupling π μ ν}`. -/
theorem csInf_image_integral_mul_isCoupling_of_memLp [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    sInf ((fun π : Measure (ℝ × ℝ) ↦ ∫ z, z.1 * z.2 ∂π) '' {π | TauCeti.IsCoupling π μ ν}) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile (1 - u) := by
  refine le_antisymm ?_ (le_csInf
    ⟨_, μ.antitheticCoupling ν, μ.isCoupling_antitheticCoupling ν, rfl⟩ ?_)
  · rw [← integral_mul_antitheticCoupling]
    exact csInf_le ⟨_, by rintro _ ⟨π, hπ, rfl⟩; exact
        integral_quantile_mul_one_sub_le_of_memLp hπ hμ hν⟩
      ⟨μ.antitheticCoupling ν, μ.isCoupling_antitheticCoupling ν, rfl⟩
  · rintro _ ⟨π, hπ, rfl⟩; exact integral_quantile_mul_one_sub_le_of_memLp hπ hμ hν

/-- **Exact `sSup` product rearrangement identity (`MemLp id 2`)** over `{π | IsCoupling π μ ν}`. -/
theorem csSup_image_integral_mul_isCoupling_of_memLp [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    sSup ((fun π : Measure (ℝ × ℝ) ↦ ∫ z, z.1 * z.2 ∂π) '' {π | TauCeti.IsCoupling π μ ν}) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile u := by
  refine le_antisymm
    (csSup_le ⟨_, μ.quantileCoupling ν, μ.isCoupling_quantileCoupling ν, rfl⟩ ?_) ?_
  · rintro _ ⟨π, hπ, rfl⟩; exact integral_mul_le_integral_quantile_mul_of_memLp hπ hμ hν
  · rw [← integral_mul_quantileCoupling]
    exact le_csSup ⟨_, by rintro _ ⟨π, hπ, rfl⟩; exact
        integral_mul_le_integral_quantile_mul_of_memLp hπ hμ hν⟩
      ⟨μ.quantileCoupling ν, μ.isCoupling_quantileCoupling ν, rfl⟩

end MemLpRearrangement

section BoundedNonnegRearrangement

variable {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]

/-- Any finite measure supported almost everywhere on `[0, a]` satisfies `MemLp id 2`. -/
theorem memLp_id_two_of_ae_mem_Icc {ρ : Measure ℝ} [IsFiniteMeasure ρ] {a : ℝ}
    (hρ : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) a) : MemLp id 2 ρ := by
  refine MemLp.of_bound aestronglyMeasurable_id |a| ?_
  filter_upwards [hρ] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2.trans (le_abs_self a)

/-- Under bounded nonnegative supports `[0, a]` and `[0, b]`, `z ↦ z.1 * z.2` is integrable. -/
theorem integrable_mul_of_isCoupling_of_ae_mem_Icc {a b : ℝ} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) a) (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) b) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  exact integrable_mul_of_isCoupling_of_memLp hπ
    (memLp_id_two_of_ae_mem_Icc hμ) (memLp_id_two_of_ae_mem_Icc hν)

/-- **Real Bochner Fréchet–Hoeffding lower bound under bounded nonnegative support**. -/
theorem integral_quantile_mul_one_sub_le_of_ae_mem_Icc {a b : ℝ} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) a) (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) b) :
    (∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile (1 - u)) ≤ ∫ z, z.1 * z.2 ∂π := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  exact integral_quantile_mul_one_sub_le_of_memLp hπ
    (memLp_id_two_of_ae_mem_Icc hμ) (memLp_id_two_of_ae_mem_Icc hν)

/-- **Real Bochner Fréchet–Hoeffding upper bound under bounded nonnegative support**. -/
theorem integral_mul_le_integral_quantile_mul_of_ae_mem_Icc {a b : ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) a)
    (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) b) :
    (∫ z, z.1 * z.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile u := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  exact integral_mul_le_integral_quantile_mul_of_memLp hπ
    (memLp_id_two_of_ae_mem_Icc hμ) (memLp_id_two_of_ae_mem_Icc hν)

/-- Exact `sInf` product rearrangement identity under bounded nonnegative supports `[0, a]`,
`[0, b]`. -/
theorem csInf_image_integral_mul_isCoupling_of_ae_mem_Icc [IsProbabilityMeasure ν] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) a) (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) b) :
    sInf ((fun π : Measure (ℝ × ℝ) ↦ ∫ z, z.1 * z.2 ∂π) '' {π | TauCeti.IsCoupling π μ ν}) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile (1 - u) :=
  csInf_image_integral_mul_isCoupling_of_memLp
    (memLp_id_two_of_ae_mem_Icc hμ) (memLp_id_two_of_ae_mem_Icc hν)

/-- Exact `sSup` product rearrangement identity under bounded nonnegative supports `[0, a]`,
`[0, b]`. -/
theorem csSup_image_integral_mul_isCoupling_of_ae_mem_Icc [IsProbabilityMeasure ν] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) a) (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) b) :
    sSup ((fun π : Measure (ℝ × ℝ) ↦ ∫ z, z.1 * z.2 ∂π) '' {π | TauCeti.IsCoupling π μ ν}) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * ν.quantile u :=
  csSup_image_integral_mul_isCoupling_of_memLp
    (memLp_id_two_of_ae_mem_Icc hμ) (memLp_id_two_of_ae_mem_Icc hν)

end BoundedNonnegRearrangement

/-! ### 5. Monotone Pushforward Quantile Invariance (Without Continuity) -/

/-- Any `φ : ℝ → ℝ` monotone on an order-connected full-mass set `s` is `μ`-a.e. measurable. -/
theorem aemeasurable_of_monotoneOn_ordConnected {μ : Measure ℝ} {s : Set ℝ} {φ : ℝ → ℝ}
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hφ : MonotoneOn φ s) : AEMeasurable φ μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμs]
  exact aemeasurable_restrict_of_monotoneOn hs.measurableSet hφ

/-- **Almost-everywhere quantile invariance under discontinuous monotone maps (`MonotoneOn`)**:
for `[IsProbabilityMeasure μ]` and `MonotoneOn φ s` on an `OrdConnected` full-mass set `s`,
`(μ.map φ).quantile =ᵐ[unitUniformMeasure] fun u ↦ φ (μ.quantile u)`. -/
theorem quantile_map_ae_of_monotoneOn {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {φ : ℝ → ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hφ : MonotoneOn φ s) :
    (μ.map φ).quantile =ᵐ[unitUniformMeasure] fun u ↦ φ (μ.quantile u) := by
  have hφm : AEMeasurable φ μ := aemeasurable_of_monotoneOn_ordConnected hs hμs hφ
  have hcomp_mono : MonotoneOn (fun u ↦ φ (μ.quantile u)) (Set.Ioo (0 : ℝ) 1) :=
    hφ.comp μ.monotoneOn_quantile fun u hu ↦ hs.quantile_mem hμs hu.1 hu.2
  have hmap : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u ↦ φ (μ.quantile u)) = μ.map φ := by
    have hφm' : AEMeasurable φ ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) := by
      rwa [μ.map_quantile_volume_Ioo]
    calc (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (φ ∘ μ.quantile)
        = ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile).map φ :=
            (AEMeasurable.map_map_of_aemeasurable hφm'
              (Measure.measurable_quantile μ).aemeasurable).symm
      _ = μ.map φ := by rw [μ.map_quantile_volume_Ioo]
  rw [unitUniformMeasure_eq_Ioo, ← hmap]; exact Measure.quantile_map_volume_Ioo_ae hcomp_mono

/-- Reflected almost-everywhere quantile invariance at `1 - u` under `MonotoneOn φ s`. -/
theorem quantile_map_one_sub_ae_of_monotoneOn {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {φ : ℝ → ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hφ : MonotoneOn φ s) :
    (fun u ↦ (μ.map φ).quantile (1 - u)) =ᵐ[unitUniformMeasure]
      fun u ↦ φ (μ.quantile (1 - u)) :=
  measurePreserving_one_sub_unitUniformMeasure.quasiMeasurePreserving.ae_eq_comp
    (quantile_map_ae_of_monotoneOn hs hμs hφ)

/-- **Almost-everywhere quantile invariance under globally `Monotone φ`** (without continuity). -/
theorem quantile_map_ae_of_monotone {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hφ : Monotone φ) : (μ.map φ).quantile =ᵐ[unitUniformMeasure] fun u ↦ φ (μ.quantile u) :=
  quantile_map_ae_of_monotoneOn ordConnected_univ (Eventually.of_forall fun _ ↦ mem_univ _)
    (hφ.monotoneOn Set.univ)

/-- Reflected almost-everywhere quantile invariance at `1 - u` under globally `Monotone φ`. -/
theorem quantile_map_one_sub_ae_of_monotone {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hφ : Monotone φ) :
    (fun u ↦ (μ.map φ).quantile (1 - u)) =ᵐ[unitUniformMeasure] fun u ↦ φ (μ.quantile (1 - u)) :=
  quantile_map_one_sub_ae_of_monotoneOn ordConnected_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hφ.monotoneOn Set.univ)

/-- **Comonotone interval-integral substitution under `MonotoneOn`**. -/
theorem integral_quantile_mul_quantile_map_of_monotoneOn (μ : Measure ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {s : Set ℝ} {φ : ℝ → ℝ} (hs : s.OrdConnected)
    (hνs : ∀ᵐ y ∂ν, y ∈ s) (hφ : MonotoneOn φ s) :
    (∫ u in (0 : ℝ)..1, μ.quantile u * (ν.map φ).quantile u) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * φ (ν.quantile u) := by
  rw [← integral_unitUniformMeasure, ← integral_unitUniformMeasure]
  exact integral_congr_ae
    ((quantile_map_ae_of_monotoneOn hs hνs hφ).mono fun u hu ↦ by dsimp only at hu ⊢; rw [hu])

/-- **Countermonotone interval-integral substitution under `MonotoneOn`**. -/
theorem integral_quantile_mul_quantile_map_one_sub_of_monotoneOn (μ : Measure ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {s : Set ℝ} {φ : ℝ → ℝ} (hs : s.OrdConnected)
    (hνs : ∀ᵐ y ∂ν, y ∈ s) (hφ : MonotoneOn φ s) :
    (∫ u in (0 : ℝ)..1, μ.quantile u * (ν.map φ).quantile (1 - u)) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * φ (ν.quantile (1 - u)) := by
  rw [← integral_unitUniformMeasure, ← integral_unitUniformMeasure]
  exact integral_congr_ae ((quantile_map_one_sub_ae_of_monotoneOn hs hνs hφ).mono fun u hu ↦ by
    dsimp only at hu ⊢; rw [hu])

/-- **Comonotone interval-integral substitution under `Monotone`**. -/
theorem integral_quantile_mul_quantile_map_of_monotone (μ : Measure ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {φ : ℝ → ℝ} (hφ : Monotone φ) :
    (∫ u in (0 : ℝ)..1, μ.quantile u * (ν.map φ).quantile u) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * φ (ν.quantile u) :=
  integral_quantile_mul_quantile_map_of_monotoneOn μ ordConnected_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hφ.monotoneOn Set.univ)

/-- **Countermonotone interval-integral substitution under `Monotone`**. -/
theorem integral_quantile_mul_quantile_map_one_sub_of_monotone (μ : Measure ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {φ : ℝ → ℝ} (hφ : Monotone φ) :
    (∫ u in (0 : ℝ)..1, μ.quantile u * (ν.map φ).quantile (1 - u)) =
      ∫ u in (0 : ℝ)..1, μ.quantile u * φ (ν.quantile (1 - u)) :=
  integral_quantile_mul_quantile_map_one_sub_of_monotoneOn μ ordConnected_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hφ.monotoneOn Set.univ)

private lemma integral_map_prod_id_mul {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} {φ : ℝ → ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hφm : AEMeasurable φ ν) :
    (∫ w, w.1 * w.2 ∂(π.map (Prod.map id φ))) = ∫ z, z.1 * φ z.2 ∂π := by
  have hpm : AEMeasurable (Prod.map (id : ℝ → ℝ) φ) π :=
    measurable_fst.aemeasurable.prodMk
      (hφm.comp_quasiMeasurePreserving hπ.measurePreserving_snd.quasiMeasurePreserving)
  exact integral_map (f := fun w : ℝ × ℝ ↦ w.1 * w.2) hpm (by fun_prop)

/-- **Transformed product rearrangement lower bound (`MonotoneOn`, bounded range)**. -/
theorem integral_quantile_mul_comp_one_sub_le_of_monotoneOn {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ} {φ : ℝ → ℝ} {a b : ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) a)
    (hs : s.OrdConnected) (hνs : ∀ᵐ y ∂ν, y ∈ s) (hφ : MonotoneOn φ s)
    (hφb : ∀ y ∈ s, φ y ∈ Set.Icc (0 : ℝ) b) :
    (∫ u in (0 : ℝ)..1, μ.quantile u * φ (ν.quantile (1 - u))) ≤ ∫ z, z.1 * φ z.2 ∂π := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  have hφm : AEMeasurable φ ν := aemeasurable_of_monotoneOn_ordConnected hs hνs hφ
  have hπ' : TauCeti.IsCoupling (π.map (Prod.map id φ)) μ (ν.map φ) := by
    simpa only [Measure.map_id] using hπ.map₀ aemeasurable_id hφm
  have hνφ := (ae_map_iff hφm measurableSet_Icc).mpr (hνs.mono fun y hy ↦ hφb y hy)
  rw [← integral_quantile_mul_quantile_map_one_sub_of_monotoneOn μ hs hνs hφ,
    ← integral_map_prod_id_mul hπ hφm]
  exact integral_quantile_mul_one_sub_le_of_ae_mem_Icc hπ' hμ hνφ

/-- **Transformed product rearrangement upper bound (`MonotoneOn`, bounded range)**. -/
theorem integral_mul_comp_le_integral_quantile_mul_comp_of_monotoneOn {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ} {φ : ℝ → ℝ} {a b : ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) a)
    (hs : s.OrdConnected) (hνs : ∀ᵐ y ∂ν, y ∈ s) (hφ : MonotoneOn φ s)
    (hφb : ∀ y ∈ s, φ y ∈ Set.Icc (0 : ℝ) b) :
    (∫ z, z.1 * φ z.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, μ.quantile u * φ (ν.quantile u) := by
  have hprobν : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  have hφm : AEMeasurable φ ν := aemeasurable_of_monotoneOn_ordConnected hs hνs hφ
  have hπ' : TauCeti.IsCoupling (π.map (Prod.map id φ)) μ (ν.map φ) := by
    simpa only [Measure.map_id] using hπ.map₀ aemeasurable_id hφm
  have hνφ := (ae_map_iff hφm measurableSet_Icc).mpr (hνs.mono fun y hy ↦ hφb y hy)
  rw [← integral_quantile_mul_quantile_map_of_monotoneOn μ hs hνs hφ,
    ← integral_map_prod_id_mul hπ hφm]
  exact integral_mul_le_integral_quantile_mul_of_ae_mem_Icc hπ' hμ hνφ

/-! ### 6. Two-Point Strict Separation (`L < E_indep < U`) and Sharpness Witnesses -/

/-- Symmetric two-point Borel probability measure `(1/2) δ_a + (1/2) δ_b` on `ℝ`. -/
def twoPointMeasure (a b : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b

/-- Definitional unfolding of `ProbabilityTheory.twoPointMeasure`. -/
theorem twoPointMeasure_def (a b : ℝ) :
    twoPointMeasure a b = (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b := (rfl)

/-- Every `twoPointMeasure a b` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTwoPointMeasure (a b : ℝ) :
    IsProbabilityMeasure (twoPointMeasure a b) where
  measure_univ := by
    simp only [twoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_twoPointMeasure (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x, f x ∂(twoPointMeasure a b) = (f a + f b) / 2 := by
  have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have ha : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure hhalf
  have hb : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure hhalf
  rw [twoPointMeasure_def, integral_add_measure ha hb, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- Cumulative distribution function of `twoPointMeasure a b` for `a < b`. -/
theorem cdf_twoPointMeasure {a b : ℝ} (hab : a < b) (x : ℝ) :
    cdf (twoPointMeasure a b) x = if x < a then 0 else if x < b then 1 / 2 else 1 := by
  rw [cdf_eq_real, measureReal_def]
  simp only [twoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
  rcases lt_or_ge x a with hxa | hax
  · have hxb : ¬ b ≤ x := fun h ↦ (hab.trans_le h).not_gt hxa
    simp [hxa, not_le.mpr hxa, hxb]
  · rcases lt_or_ge x b with hxb | hbx
    · simp [not_lt.mpr hax, hax, hxb, not_le.mpr hxb]
    · simp [not_lt.mpr hax, hax, not_lt.mpr hbx, hbx, ENNReal.inv_two_add_inv_two]

private lemma quantile_twoPointMeasure_of_le_half {a b u : ℝ} (hab : a < b) (hu0 : 0 < u)
    (hu : u ≤ 1 / 2) : (twoPointMeasure a b).quantile u = a := by
  have hu1 : u < 1 := by linarith
  refine le_antisymm ((Measure.quantile_le_iff _ hu0 hu1).mpr ?_) ?_
  · rw [cdf_twoPointMeasure hab a]; simp [hab]; linarith
  · by_contra hlt; push Not at hlt
    have hc : cdf (twoPointMeasure a b) ((twoPointMeasure a b).quantile u) < u := by
      rw [cdf_twoPointMeasure hab]; simp [hlt, hu0]
    exact lt_irrefl _ ((Measure.lt_quantile_iff (twoPointMeasure a b) hu0 hu1).mpr hc)

private lemma quantile_twoPointMeasure_of_half_lt {a b u : ℝ} (hab : a < b) (hu : 1 / 2 < u)
    (hu1 : u < 1) : (twoPointMeasure a b).quantile u = b := by
  have hu0 : 0 < u := by linarith
  refine le_antisymm ((Measure.quantile_le_iff _ hu0 hu1).mpr ?_) ?_
  · rw [cdf_twoPointMeasure hab b]; simp [hab.not_gt, hu1.le]
  · by_contra hlt; push Not at hlt
    have hc : cdf (twoPointMeasure a b) ((twoPointMeasure a b).quantile u) < u := by
      rw [cdf_twoPointMeasure hab]; split_ifs
      · exact hu0
      · exact hu
    exact lt_irrefl _ ((Measure.lt_quantile_iff (twoPointMeasure a b) hu0 hu1).mpr hc)

/-- Exact countermonotone product expectation `L = a * b` for `twoPointMeasure a b` (`a < b`). -/
theorem integral_mul_antitheticCoupling_twoPointMeasure {a b : ℝ} (hab : a < b) :
    ∫ u in (0 : ℝ)..1,
      (twoPointMeasure a b).quantile u * (twoPointMeasure a b).quantile (1 - u) = a * b := by
  rw [← integral_unitUniformMeasure]
  have hnot_half : ∀ᵐ u ∂unitUniformMeasure, u ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
  have hae : (fun u : ℝ ↦ (twoPointMeasure a b).quantile u *
      (twoPointMeasure a b).quantile (1 - u)) =ᵐ[unitUniformMeasure] fun _ ↦ a * b := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure, hnot_half] with u hu hne
    rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
    · rw [quantile_twoPointMeasure_of_le_half hab hu.1 hlt.le,
        quantile_twoPointMeasure_of_half_lt hab (by linarith) (by linarith [hu.1])]
    · exact absurd rfl hne
    · rw [quantile_twoPointMeasure_of_half_lt hab hgt hu.2,
        quantile_twoPointMeasure_of_le_half hab (by linarith [hu.2]) (by linarith), mul_comm]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Exact independent product expectation `E_indep = ((a + b) / 2) ^ 2` on `twoPointMeasure a b`. -/
theorem integral_mul_prod_twoPointMeasure (a b : ℝ) :
    ∫ z, z.1 * z.2 ∂((twoPointMeasure a b).prod (twoPointMeasure a b)) = ((a + b) / 2) ^ 2 := by
  rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_twoPointMeasure]; ring

/-- Exact comonotone product expectation `U = (a ^ 2 + b ^ 2) / 2` for `twoPointMeasure a b`. -/
theorem integral_mul_quantileCoupling_twoPointMeasure (a b : ℝ) :
    ∫ u in (0 : ℝ)..1, (twoPointMeasure a b).quantile u * (twoPointMeasure a b).quantile u =
      (a ^ 2 + b ^ 2) / 2 := by
  have hmap : unitUniformMeasure.map (twoPointMeasure a b).quantile = twoPointMeasure a b := by
    rw [unitUniformMeasure_eq_Ioo]; exact (twoPointMeasure a b).map_quantile_volume_Ioo
  have hsq : ∫ x, x ^ 2 ∂(twoPointMeasure a b) =
      ∫ u, ((twoPointMeasure a b).quantile u) ^ 2 ∂unitUniformMeasure := by
    conv_lhs => rw [← hmap]
    exact integral_map (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
  rw [← integral_unitUniformMeasure, ← integral_twoPointMeasure (fun x ↦ x ^ 2) a b, hsq]
  congr 1; ext u; ring

/-- **Strict separation `L < E_indep < U` on any non-degenerate two-point law** (`a < b`). -/
theorem strict_separation_twoPointMeasure {a b : ℝ} (hab : a < b) :
    (∫ u in (0 : ℝ)..1,
        (twoPointMeasure a b).quantile u * (twoPointMeasure a b).quantile (1 - u)) <
      (∫ z, z.1 * z.2 ∂((twoPointMeasure a b).prod (twoPointMeasure a b))) ∧
    (∫ z, z.1 * z.2 ∂((twoPointMeasure a b).prod (twoPointMeasure a b))) <
      (∫ u in (0 : ℝ)..1, (twoPointMeasure a b).quantile u * (twoPointMeasure a b).quantile u) := by
  rw [integral_mul_antitheticCoupling_twoPointMeasure hab,
    integral_mul_prod_twoPointMeasure, integral_mul_quantileCoupling_twoPointMeasure]
  have hpos : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Positive witness on `[0, 3]` (`twoPointMeasure 1 3`): `0 < 3 < 4 < 5`. -/
theorem exists_strict_separation_nonneg_product :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 3) ∧
      0 < (∫ u in (0 : ℝ)..1, μ.quantile u * μ.quantile (1 - u)) ∧
      (∫ u in (0 : ℝ)..1, μ.quantile u * μ.quantile (1 - u)) < ∫ z, z.1 * z.2 ∂(μ.prod μ) ∧
      (∫ z, z.1 * z.2 ∂(μ.prod μ)) < ∫ u in (0 : ℝ)..1, μ.quantile u * μ.quantile u := by
  refine ⟨twoPointMeasure 1 3, inferInstance, ?_, ?_,
    strict_separation_twoPointMeasure (by norm_num : (1 : ℝ) < 3)⟩
  · have hc : {x : ℝ | x ∉ Set.Icc (0 : ℝ) 3} = (Set.Icc (0 : ℝ) 3)ᶜ := rfl
    rw [ae_iff, hc, twoPointMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  · rw [integral_mul_antitheticCoupling_twoPointMeasure (by norm_num : (1 : ℝ) < 3)]; norm_num

/-- Non-tautology witness: `μ.prod μ` on `twoPointMeasure 1 3` attains neither extremal bound. -/
theorem exists_isCoupling_not_extremal_product :
    ∃ (μ : Measure ℝ) (π : Measure (ℝ × ℝ)), IsProbabilityMeasure μ ∧ TauCeti.IsCoupling π μ μ ∧
      (∫ z, z.1 * z.2 ∂(μ.antitheticCoupling μ)) < (∫ z, z.1 * z.2 ∂π) ∧
      (∫ z, z.1 * z.2 ∂π) < (∫ z, z.1 * z.2 ∂(μ.quantileCoupling μ)) ∧
      μ.antitheticCoupling μ ≠ π ∧ μ.quantileCoupling μ ≠ π ∧
      μ.antitheticCoupling μ ≠ μ.quantileCoupling μ := by
  let μ := twoPointMeasure 1 3
  obtain ⟨h1, h2⟩ := strict_separation_twoPointMeasure (by norm_num : (1 : ℝ) < 3)
  rw [← integral_mul_antitheticCoupling] at h1; rw [← integral_mul_quantileCoupling] at h2
  exact ⟨μ, μ.prod μ, inferInstance, TauCeti.isCoupling_prod μ μ, h1, h2,
    fun h ↦ h1.ne (congrArg (fun ρ ↦ ∫ z, z.1 * z.2 ∂ρ) h),
    fun h ↦ h2.ne (congrArg (fun ρ ↦ ∫ z, z.1 * z.2 ∂ρ) h.symm),
    fun h ↦ (h1.trans h2).ne (congrArg (fun ρ ↦ ∫ z, z.1 * z.2 ∂ρ) h)⟩

/-- Sharpness witness for `lintegral_ofReal_mul_eq_lintegral_Ioi_prod` at `dirac (-1, -1)`. -/
theorem exists_not_exceedance_of_neg_support :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ (∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂π) ≠
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), π (Set.Ioi s ×ˢ Set.Ioi t) := by
  refine ⟨Measure.dirac ((-1 : ℝ), (-1 : ℝ)), inferInstance, ?_⟩
  have hzero : (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
      Measure.dirac ((-1 : ℝ), (-1 : ℝ)) (Set.Ioi s ×ˢ Set.Ioi t)) = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun s hs ↦
      (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun _ _ ↦ by
        rw [Measure.dirac_apply' _ (measurableSet_Ioi.prod measurableSet_Ioi)]
        simp [not_lt.mpr (by linarith [mem_Ioi.mp hs] : (-1 : ℝ) ≤ s)]).trans lintegral_zero).trans
      lintegral_zero
  rw [lintegral_dirac, hzero]; norm_num

/-- Sharpness witness for `quantile_map_ae_of_monotone`: fails for antitone `x ↦ 1 - x`. -/
theorem exists_not_quantile_map_ae_of_antitone :
    ∃ (μ : Measure ℝ) (φ : ℝ → ℝ), IsProbabilityMeasure μ ∧ Antitone φ ∧
      ¬ ((μ.map φ).quantile =ᵐ[unitUniformMeasure] fun u ↦ φ (μ.quantile u)) := by
  refine ⟨unitUniformMeasure, fun x ↦ 1 - x, inferInstance, fun _ _ h ↦ by linarith, fun hae ↦ ?_⟩
  rw [map_one_sub_unitUniformMeasure] at hae
  have hq : unitUniformMeasure.quantile =ᵐ[unitUniformMeasure] id := by
    rw [unitUniformMeasure_eq_Ioo]
    simpa only [Measure.map_id] using Measure.quantile_map_volume_Ioo_ae (monotone_id.monotoneOn _)
  have hnot_half : ∀ᵐ u ∂unitUniformMeasure, u ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
  obtain ⟨u, ⟨hu_eq, hu_q⟩, hu_ne⟩ := (hae.and hq |>.and hnot_half).exists
  dsimp only [id_eq] at hu_eq hu_q; exact hu_ne (by linarith)

end ProbabilityTheory
