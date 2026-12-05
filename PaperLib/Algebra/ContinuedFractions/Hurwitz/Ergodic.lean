module

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Distortion
public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Nakada's Invariant Ergodic Measure and the Complex Hurwitz–Lévy Constant

Constructs H. Nakada's (1987) absolutely continuous invariant probability measure for the complex
Hurwitz Gauss map `HurwitzContFract.gaussMap`, proves ergodicity via bounded cylinder distortion
and outer regularity of planar Lebesgue measure, and applies Birkhoff's pointwise ergodic theorem to
`z ↦ -Real.log ‖z‖` to establish the existence and strict positivity of the complex Hurwitz–Lévy
constant governing the almost-everywhere exponential growth rate of convergent denominators:

1. **Pushforward transfer densities (`transferDensity`, `transferDensityReal`)**: explicit
   Radon–Nikodym densities `ρₙ` of `(gaussMap^[n])_* (volume.restrict square)` over regular
   rank-`n` prefixes, exact `lintegral` and measure pushforward identities, and uniform two-sided
   bounds `densityLowerConst ≤ ρₙ(w) ≤ densityUpperConst` on `square`.
2. **Nakada's invariant probability measure (`exists_nakadaDensity`, `nakadaDensity`,
   `nakadaMeasure`)**: Banach–Alaoglu weak-star compactness of Cesàro averages in
   `Lp ℝ 2 (volume.restrict square)` yielding a Borel measurable density
   `nakadaDensity : ℂ → [densityLowerConst, densityUpperConst]`, mutual absolute continuity with
   `volume.restrict square`, unit total mass, and `gaussMap`-invariance.
3. **Ergodicity (`ergodic_gaussMap_nakadaMeasure`)**: uniform cylinder density lower bound via
   full-range norm-`8` children, countable maximal disjoint regular cylinder coverings of open
   sets, outer regularity exhaustion, and `QuasiErgodic` transfer to `volume.restrict square`.
4. **Complex Hurwitz–Lévy constant (`levyConstant`)**: polar-coordinate `L¹` integrability and
   explicit positive/upper bounds `(1 / 2) * Real.log 2 ≤ levyConstant ≤ (π * C / 4) * (1 + log 2)`,
   almost-everywhere convergence `Real.log ‖(convDen z n : ℂ)‖ / n → levyConstant` on `square`,
   and concrete sharpness/Lyapunov witnesses at `0`, `cylinder 1 ![⟨3, 0⟩]`, and `√2 - 1`.

## Main declarations

- `HurwitzContFract.instIsProbabilityMeasureRestrictSquare`,
  `HurwitzContFract.densityLowerConst`, `HurwitzContFract.densityUpperConst`,
  `HurwitzContFract.densityLowerConst_pos`, `HurwitzContFract.densityLowerConst_lt_one`,
  `HurwitzContFract.densityUpperConst_pos`, `HurwitzContFract.one_lt_densityUpperConst`.
- `HurwitzContFract.transferDensity`, `HurwitzContFract.transferDensityReal`,
  `HurwitzContFract.measurable_transferDensity`,
  `HurwitzContFract.lintegral_square_comp_iterate_gaussMap`,
  `HurwitzContFract.map_iterate_gaussMap_restrict_square`,
  `HurwitzContFract.transferDensity_le`, `HurwitzContFract.le_transferDensity_of_mem_square`,
  `HurwitzContFract.transferDensityReal_bounds`,
  `HurwitzContFract.integral_square_transferDensityReal`.
- `HurwitzContFract.exists_nakadaDensity`, `HurwitzContFract.nakadaDensity`,
  `HurwitzContFract.nakadaMeasure`, `HurwitzContFract.measurable_nakadaDensity`,
  `HurwitzContFract.nakadaDensity_bounds`, `HurwitzContFract.instIsProbabilityMeasureNakadaMeasure`,
  `HurwitzContFract.le_nakadaMeasure`, `HurwitzContFract.nakadaMeasure_le`,
  `HurwitzContFract.ae_nakadaMeasure_eq`,
  `HurwitzContFract.measurePreserving_gaussMap_nakadaMeasure`.
- `HurwitzContFract.densityLowerConst_mul_volume_real_le_inter_cylinder`,
  `HurwitzContFract.densityLowerConst_mul_volume_real_le_inter_open`,
  `HurwitzContFract.ergodic_gaussMap_nakadaMeasure`,
  `HurwitzContFract.quasiErgodic_gaussMap_restrict_square`,
  `HurwitzContFract.nakadaMeasure_eq_zero_or_one_of_ae_inv`.
- `HurwitzContFract.lintegral_square_neg_log_norm_le`,
  `HurwitzContFract.integrableOn_neg_log_norm_square`,
  `HurwitzContFract.integrable_neg_log_norm_nakadaMeasure`,
  `HurwitzContFract.levyConstant`, `HurwitzContFract.levyConstant_bounds`,
  `HurwitzContFract.levyConstant_pos`,
  `HurwitzContFract.ae_tendsto_birkhoffAverage_neg_log_norm`,
  `HurwitzContFract.ae_tendsto_div_log_norm_convDen`,
  `HurwitzContFract.exists_pos_ae_tendsto_log_norm_convDen`.
- `HurwitzContFract.nakadaMeasure_cylinder_one_three_witness`,
  `HurwitzContFract.not_tendsto_div_log_norm_convDen_zero`,
  `HurwitzContFract.tendsto_div_log_norm_convDen_sqrt_two_sub_one`.
-/

@[expose] public section

namespace HurwitzContFract

open Complex Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-- Planar Lebesgue measure restricted to the fundamental square `square` is a probability
measure. -/
instance instIsProbabilityMeasureRestrictSquare :
    IsProbabilityMeasure (MeasureTheory.volume.restrict square) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_square]⟩

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 :=
  (div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two

private lemma one_sub_inv_sqrt_two_pos : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr inv_sqrt_two_lt_one

private lemma two_sqrt_two_add_one_pos : 0 < 2 * Real.sqrt 2 + 1 := by linarith [sqrt_two_pos]

private lemma exists_mem_of_isRegularPrefix {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) : (cylinder n a).Nonempty :=
  ha.mono interior_subset

private lemma volume_ne_top_of_subset_square {S : Set ℂ} (hS : S ⊆ square) :
    MeasureTheory.volume S ≠ ⊤ :=
  ((measure_mono hS).trans_lt (by rw [volume_square]; exact ENNReal.one_lt_top)).ne

private lemma volume_real_square : MeasureTheory.volume.real square = 1 := by
  simp [Measure.real, volume_square]

private lemma norm_toComplex_eq_two_sqrt_two_of_norm_eq_eight {b : GaussianInt}
    (hb : b.norm = 8) : ‖(b : ℂ)‖ = 2 * Real.sqrt 2 := by
  have hsq : ‖(b : ℂ)‖ ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    rw [norm_toComplex_sq_eq_norm, hb, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith [norm_nonneg (b : ℂ)]

/-! ### Uniform density constants and pushforward transfer densities -/

/-- Uniform positive lower constant `α₋ / ((2√2 + 1)⁴ α₊)` for pushforward and invariant densities
on the fundamental square. -/
noncomputable def densityLowerConst : ℝ :=
  distortionLowerConst / ((2 * Real.sqrt 2 + 1) ^ 4 * distortionUpperConst)

/-- Uniform upper constant `α₊ / cylinderLowerConst` for pushforward and invariant densities on the
fundamental square. -/
noncomputable def densityUpperConst : ℝ :=
  distortionUpperConst / cylinderLowerConst

theorem densityLowerConst_def :
    densityLowerConst =
      distortionLowerConst / ((2 * Real.sqrt 2 + 1) ^ 4 * distortionUpperConst) := rfl

theorem densityUpperConst_def :
    densityUpperConst = distortionUpperConst / cylinderLowerConst := rfl

/-- Strict positivity of `densityLowerConst`. -/
theorem densityLowerConst_pos : 0 < densityLowerConst := by
  rw [densityLowerConst_def]
  exact div_pos distortionLowerConst_pos
    (mul_pos (pow_pos two_sqrt_two_add_one_pos 4) distortionUpperConst_pos)

/-- `densityLowerConst < 1`. -/
theorem densityLowerConst_lt_one : densityLowerConst < 1 := by
  rw [densityLowerConst_def, div_lt_one
    (mul_pos (pow_pos two_sqrt_two_add_one_pos 4) distortionUpperConst_pos)]
  have h1 : (1 : ℝ) < (2 * Real.sqrt 2 + 1) ^ 4 :=
    one_lt_pow₀ (by linarith [sqrt_two_pos]) (by decide)
  exact distortionLowerConst_lt_one.trans
    (one_lt_mul_of_lt_of_le h1 one_lt_distortionUpperConst.le)

/-- Strict positivity of `densityUpperConst`. -/
theorem densityUpperConst_pos : 0 < densityUpperConst := by
  rw [densityUpperConst_def]; exact div_pos distortionUpperConst_pos cylinderLowerConst_pos

/-- `1 < densityUpperConst`. -/
theorem one_lt_densityUpperConst : 1 < densityUpperConst := by
  rw [densityUpperConst_def, one_lt_div cylinderLowerConst_pos, cylinderLowerConst_def]
  linarith [distortionLowerConst_lt_one, one_lt_distortionUpperConst]

/-- `densityLowerConst < densityUpperConst`. -/
theorem densityLowerConst_lt_densityUpperConst : densityLowerConst < densityUpperConst :=
  densityLowerConst_lt_one.trans one_lt_densityUpperConst

private lemma densityLowerConst_mul_volume_real_cylinder_le {n : ℕ} {a : Fin n → GaussianInt}
    {b : GaussianInt} (ha : IsRegularPrefix n a) (hb : b.norm = 8) :
    densityLowerConst * MeasureTheory.volume.real (cylinder n a) ≤
      distortionLowerConst / ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 := by
  have hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖ :=
    norm_prefixPrevDen_lt_norm_prefixDen_of_isRegularPrefix ha
  have hq_pos : 0 < ‖(prefixDen n a : ℂ)‖ := norm_prefixDen_pos_of_norm_lt hq
  have hb_norm : ‖(b : ℂ)‖ = 2 * Real.sqrt 2 := norm_toComplex_eq_two_sqrt_two_of_norm_eq_eight hb
  have hq1_le : ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ≤
      (2 * Real.sqrt 2 + 1) * ‖(prefixDen n a : ℂ)‖ := by
    rw [prefixDen_snoc, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    have htri := norm_add_le ((b : ℂ) * (prefixDen n a : ℂ)) (prefixPrevDen n a : ℂ)
    rw [norm_mul, hb_norm] at htri; linarith
  have hq1_pow : ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 ≤
      (2 * Real.sqrt 2 + 1) ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hq1_le 4).trans_eq (mul_pow _ _ 4)
  have ha_up := volume_real_cylinder_le_distortionUpperConst_div (exists_mem_of_isRegularPrefix ha)
  have hq1_pos : 0 < ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ := by
    have htri := norm_sub_le ((b : ℂ) * (prefixDen n a : ℂ) + (prefixPrevDen n a : ℂ))
      (prefixPrevDen n a : ℂ)
    rw [add_sub_cancel_right, norm_mul, hb_norm] at htri
    rw [prefixDen_snoc, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    nlinarith [one_lt_sqrt_two]
  have hpow_ne : (2 * Real.sqrt 2 + 1) ^ 4 ≠ 0 := (pow_pos two_sqrt_two_add_one_pos 4).ne'
  have hup_ne : distortionUpperConst ≠ 0 := distortionUpperConst_pos.ne'
  have hqn_ne : ‖(prefixDen n a : ℂ)‖ ^ 4 ≠ 0 := (pow_pos hq_pos 4).ne'
  calc densityLowerConst * MeasureTheory.volume.real (cylinder n a)
      ≤ densityLowerConst * (distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4) :=
        mul_le_mul_of_nonneg_left ha_up densityLowerConst_pos.le
    _ = distortionLowerConst / ((2 * Real.sqrt 2 + 1) ^ 4 * ‖(prefixDen n a : ℂ)‖ ^ 4) := by
        rw [densityLowerConst_def]; field_simp [hpow_ne, hup_ne, hqn_ne]
    _ ≤ distortionLowerConst / ‖(prefixDen (n + 1) (Fin.snoc a b) : ℂ)‖ ^ 4 :=
        div_le_div_of_nonneg_left distortionLowerConst_pos.le (pow_pos hq1_pos 4) hq1_pow

/-- Extended-real Radon–Nikodym pushforward density `ρₙ` of
`(gaussMap^[n])_* (volume.restrict square)` with respect to planar Lebesgue measure on `square`. -/
noncomputable def transferDensity (n : ℕ) (w : ℂ) : ℝ≥0∞ :=
  ∑' a : regularPrefixes n,
    (range n a.1).indicator
      (fun z ↦ ENNReal.ofReal ((‖(prefixPrevDen n a.1 : ℂ) * z + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹)) w

theorem transferDensity_def (n : ℕ) (w : ℂ) :
    transferDensity n w = ∑' a : regularPrefixes n, (range n a.1).indicator
      (fun z ↦
        ENNReal.ofReal ((‖(prefixPrevDen n a.1 : ℂ) * z + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹)) w :=
  rfl

/-- At `n = 0`, `transferDensity 0` is the indicator `square.indicator 1`. -/
@[simp, grind =]
theorem transferDensity_zero (w : ℂ) : transferDensity 0 w = square.indicator 1 w := by
  let a₀ : regularPrefixes 0 := ⟨Fin.elim0, isRegularPrefix_zero Fin.elim0⟩
  rw [transferDensity_def, tsum_eq_single a₀ fun a ha ↦
    (ha (Subtype.ext (Subsingleton.elim a.1 a₀.1))).elim]
  by_cases hw : w ∈ square <;> simp [a₀, hw, GaussianInt.toComplex_zero, GaussianInt.toComplex_one]

theorem transferDensity_zero_of_mem_square {w : ℂ} (hw : w ∈ square) : transferDensity 0 w = 1 := by
  simp [hw]

theorem transferDensity_of_notMem_square {n : ℕ} {w : ℂ} (hw : w ∉ square) :
    transferDensity n w = 0 :=
  (transferDensity_def n w).trans <| tsum_eq_zero_iff.mpr fun a ↦
    indicator_of_notMem (fun hwr ↦ hw (range_subset_square n a.1 hwr)) _

private lemma measurable_branchTerm (n : ℕ) (a : Fin n → GaussianInt) :
    Measurable ((range n a).indicator
      (fun z ↦ ENNReal.ofReal ((‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹))) := by
  refine Measurable.indicator ?_ (measurableSet_range n a)
  have hcont : Continuous fun z : ℂ ↦ (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) := by
    fun_prop
  exact ((hcont.norm.pow 4).measurable.inv).ennreal_ofReal

/-- Measurability of `transferDensity n`. -/
theorem measurable_transferDensity (n : ℕ) : Measurable (transferDensity n) :=
  Measurable.tsum fun a : regularPrefixes n ↦ measurable_branchTerm n a.1

/-- Exact `lintegral` pushforward identity on `square` for `gaussMap^[n]` and
`transferDensity n`. -/
theorem lintegral_square_comp_iterate_gaussMap (n : ℕ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in square, f (gaussMap^[n] x) = ∫⁻ w in square, transferDensity n w * f w := by
  rw [lintegral_square_eq_tsum_regular_cylinder n (fun x ↦ f (gaussMap^[n] x))]
  have hterm : ∀ a : regularPrefixes n, ∫⁻ x in cylinder n a.1, f (gaussMap^[n] x) =
      ∫⁻ w in square, (range n a.1).indicator (fun z ↦ ENNReal.ofReal
        ((‖(prefixPrevDen n a.1 : ℂ) * z + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹)) w * f w := fun a ↦ by
    rw [lintegral_cylinder_comp_iterate_gaussMap (exists_mem_of_isRegularPrefix a.2) f]
    have hrest : MeasureTheory.volume.restrict (range n a.1) =
        (MeasureTheory.volume.restrict square).restrict (range n a.1) := by
      rw [Measure.restrict_restrict (measurableSet_range n a.1),
        Set.inter_eq_left.mpr (range_subset_square n a.1)]
    rw [hrest, ← lintegral_indicator (measurableSet_range n a.1)]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ range n a.1 <;> simp [hw]
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun (a : regularPrefixes n) w ↦
      (range n a.1).indicator (fun z ↦ ENNReal.ofReal
        ((‖(prefixPrevDen n a.1 : ℂ) * z + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹)) w * f w)
    fun a ↦ ((measurable_branchTerm n a.1).mul hf).aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  rw [ENNReal.tsum_mul_right, ← transferDensity_def]

/-- Exact Lebesgue measure formula for `(gaussMap^[n]) ⁻¹' B ∩ square` via `transferDensity n`. -/
theorem volume_preimage_iterate_gaussMap_inter_square (n : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasureTheory.volume ((gaussMap^[n]) ⁻¹' B ∩ square) =
      ∫⁻ w in B ∩ square, transferDensity n w := by
  have hpre : MeasurableSet ((gaussMap^[n]) ⁻¹' B) := hB.preimage (measurable_gaussMap.iterate n)
  calc MeasureTheory.volume ((gaussMap^[n]) ⁻¹' B ∩ square)
      = ∫⁻ x in square, ((gaussMap^[n]) ⁻¹' B).indicator (1 : ℂ → ℝ≥0∞) x := by
        rw [lintegral_indicator hpre]
        simp [Measure.restrict_apply hpre]
    _ = ∫⁻ x in square, B.indicator (1 : ℂ → ℝ≥0∞) (gaussMap^[n] x) := by
        refine lintegral_congr fun x ↦ ?_; by_cases hx : gaussMap^[n] x ∈ B <;> simp [hx]
    _ = ∫⁻ w in square, transferDensity n w * B.indicator (1 : ℂ → ℝ≥0∞) w :=
        lintegral_square_comp_iterate_gaussMap n (measurable_const.indicator hB)
    _ = ∫⁻ w in B ∩ square, transferDensity n w := by
        rw [← Measure.restrict_restrict hB, ← lintegral_indicator hB]
        refine lintegral_congr fun w ↦ ?_; by_cases hw : w ∈ B <;> simp [hw]

/-- The pushforward of `volume.restrict square` under `gaussMap^[n]` has density
`transferDensity n` with respect to `volume.restrict square`. -/
theorem map_iterate_gaussMap_restrict_square (n : ℕ) :
    (MeasureTheory.volume.restrict square).map (gaussMap^[n]) =
      (MeasureTheory.volume.restrict square).withDensity (transferDensity n) := by
  ext B hB
  rw [Measure.map_apply (measurable_gaussMap.iterate n) hB,
    Measure.restrict_apply (hB.preimage (measurable_gaussMap.iterate n)),
    withDensity_apply _ hB, Measure.restrict_restrict hB,
    volume_preimage_iterate_gaussMap_inter_square n hB]

/-- Every `transferDensity n` integrates to `1` over `square`. -/
theorem lintegral_square_transferDensity (n : ℕ) : ∫⁻ w in square, transferDensity n w = 1 := by
  simpa [volume_square] using (volume_preimage_iterate_gaussMap_inter_square n .univ).symm

/-- Uniform pointwise upper bound `transferDensity n w ≤ ENNReal.ofReal densityUpperConst`. -/
theorem transferDensity_le (n : ℕ) (w : ℂ) :
    transferDensity n w ≤ ENNReal.ofReal densityUpperConst := by
  rw [transferDensity_def]
  have hterm : ∀ a : regularPrefixes n,
      (range n a.1).indicator (fun z ↦ ENNReal.ofReal
        ((‖(prefixPrevDen n a.1 : ℂ) * z + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹)) w ≤
        ENNReal.ofReal densityUpperConst * MeasureTheory.volume (cylinder n a.1) := fun a ↦ by
    by_cases hw : w ∈ range n a.1
    · rw [indicator_of_mem hw]
      have hw_norm : ‖w‖ ≤ 1 / Real.sqrt 2 := by
        simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square (range_subset_square n a.1 hw)
      have hq := norm_prefixPrevDen_lt_norm_prefixDen_of_isRegularPrefix a.2
      have hjac := inv_norm_denom_pow_four_le_distortionUpperConst_div hq hw_norm
      have hcyl := cylinderLowerConst_div_le_volume_real_cylinder a.2
      have hreal : (‖(prefixPrevDen n a.1 : ℂ) * w + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹ ≤
          densityUpperConst * MeasureTheory.volume.real (cylinder n a.1) := by
        calc (‖(prefixPrevDen n a.1 : ℂ) * w + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹
            ≤ distortionUpperConst / ‖(prefixDen n a.1 : ℂ)‖ ^ 4 := hjac
          _ = densityUpperConst * (cylinderLowerConst / ‖(prefixDen n a.1 : ℂ)‖ ^ 4) := by
              rw [densityUpperConst_def]; field_simp [cylinderLowerConst_pos.ne']
          _ ≤ densityUpperConst * MeasureTheory.volume.real (cylinder n a.1) :=
              mul_le_mul_of_nonneg_left hcyl densityUpperConst_pos.le
      calc ENNReal.ofReal ((‖(prefixPrevDen n a.1 : ℂ) * w + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹)
          ≤ ENNReal.ofReal (densityUpperConst * MeasureTheory.volume.real (cylinder n a.1)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal densityUpperConst * MeasureTheory.volume (cylinder n a.1) := by
            rw [ENNReal.ofReal_mul densityUpperConst_pos.le, Measure.real,
              ENNReal.ofReal_toReal (volume_cylinder_lt_top n a.1).ne]
    · simp [hw]
  calc ∑' a : regularPrefixes n, (range n a.1).indicator (fun z ↦ ENNReal.ofReal
          ((‖(prefixPrevDen n a.1 : ℂ) * z + (prefixDen n a.1 : ℂ)‖ ^ 4)⁻¹)) w
      ≤ ∑' a : regularPrefixes n,
          ENNReal.ofReal densityUpperConst * MeasureTheory.volume (cylinder n a.1) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal densityUpperConst := by
        rw [ENNReal.tsum_mul_left, tsum_volume_regular_cylinder_eq_one, mul_one]

/-- Finiteness guard: `transferDensity n w < ⊤` everywhere on `ℂ`. -/
theorem transferDensity_lt_top (n : ℕ) (w : ℂ) : transferDensity n w < ⊤ :=
  (transferDensity_le n w).trans_lt ENNReal.ofReal_lt_top

/-- Uniform pointwise lower bound `ENNReal.ofReal densityLowerConst ≤ transferDensity n w` for
every `n : ℕ` and every `w ∈ square`. -/
theorem le_transferDensity_of_mem_square (n : ℕ) {w : ℂ} (hw : w ∈ square) :
    ENNReal.ofReal densityLowerConst ≤ transferDensity n w := by
  cases n with
  | zero =>
    rw [transferDensity_zero_of_mem_square hw, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal densityLowerConst_lt_one.le
  | succ m =>
    classical
    let bChoice : regularPrefixes m → GaussianInt :=
      fun a ↦ Classical.choose (exists_full_range_child a.2)
    have hb_spec : ∀ a : regularPrefixes m,
        range (m + 1) (Fin.snoc a.1 (bChoice a)) = square ∧
          IsRegularPrefix (m + 1) (Fin.snoc a.1 (bChoice a)) ∧ (bChoice a).norm = 8 :=
      fun a ↦ Classical.choose_spec (exists_full_range_child a.2)
    let child : regularPrefixes m → regularPrefixes (m + 1) :=
      fun a ↦ ⟨Fin.snoc a.1 (bChoice a), (hb_spec a).2.1⟩
    have hchild_inj : Function.Injective child := fun a₁ a₂ heq ↦
      Subtype.ext (by
        simpa [child, Fin.init_snoc] using
          congrArg (fun x : regularPrefixes (m + 1) ↦ Fin.init x.1) heq)
    have hw_norm : ‖w‖ ≤ 1 / Real.sqrt 2 := by
      simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square hw
    let gTerm : regularPrefixes (m + 1) → ℝ≥0∞ := fun c ↦ (range (m + 1) c.1).indicator
      (fun z ↦ ENNReal.ofReal
        ((‖(prefixPrevDen (m + 1) c.1 : ℂ) * z + (prefixDen (m + 1) c.1 : ℂ)‖ ^ 4)⁻¹)) w
    have hterm : ∀ a : regularPrefixes m,
        ENNReal.ofReal densityLowerConst * MeasureTheory.volume (cylinder m a.1) ≤
          gTerm (child a) := fun a ↦ by
      have hw_range : w ∈ range (m + 1) (child a).1 := by
        change w ∈ range (m + 1) (Fin.snoc a.1 (bChoice a)); rwa [(hb_spec a).1]
      dsimp only [gTerm]; rw [indicator_of_mem hw_range]
      have hq1 := norm_prefixPrevDen_lt_norm_prefixDen_of_isRegularPrefix (child a).2
      have hjac := distortionLowerConst_div_le_inv_norm_denom_pow_four hq1 hw_norm
      have hlow := densityLowerConst_mul_volume_real_cylinder_le a.2 (hb_spec a).2.2
      rw [← ENNReal.ofReal_toReal (volume_cylinder_lt_top m a.1).ne, ← Measure.real,
        ← ENNReal.ofReal_mul densityLowerConst_pos.le]
      exact ENNReal.ofReal_le_ofReal (hlow.trans hjac)
    calc ENNReal.ofReal densityLowerConst
        = ∑' a : regularPrefixes m,
            ENNReal.ofReal densityLowerConst * MeasureTheory.volume (cylinder m a.1) := by
          rw [ENNReal.tsum_mul_left, tsum_volume_regular_cylinder_eq_one, mul_one]
      _ ≤ ∑' a : regularPrefixes m, gTerm (child a) := tsum_le_tsum hterm
      _ ≤ ∑' c : regularPrefixes (m + 1), gTerm c :=
          tsum_comp_le_tsum_of_injective hchild_inj gTerm
      _ = transferDensity (m + 1) w := (transferDensity_def (m + 1) w).symm

/-- Real-valued pushforward transfer density `ρₙ(w) = (transferDensity n w).toReal`. -/
noncomputable def transferDensityReal (n : ℕ) (w : ℂ) : ℝ := (transferDensity n w).toReal

theorem transferDensityReal_def (n : ℕ) (w : ℂ) :
    transferDensityReal n w = (transferDensity n w).toReal := rfl

@[simp, grind =]
theorem transferDensityReal_zero (w : ℂ) : transferDensityReal 0 w = square.indicator 1 w := by
  rw [transferDensityReal_def, transferDensity_zero]; by_cases hw : w ∈ square <;> simp [hw]

/-- Measurability of `transferDensityReal n`. -/
theorem measurable_transferDensityReal (n : ℕ) : Measurable (transferDensityReal n) :=
  (measurable_transferDensity n).ennreal_toReal

theorem transferDensityReal_nonneg (n : ℕ) (w : ℂ) : 0 ≤ transferDensityReal n w :=
  ENNReal.toReal_nonneg

theorem transferDensityReal_of_notMem_square {n : ℕ} {w : ℂ} (hw : w ∉ square) :
    transferDensityReal n w = 0 := by
  rw [transferDensityReal_def, transferDensity_of_notMem_square hw, ENNReal.toReal_zero]

theorem transferDensityReal_le (n : ℕ) (w : ℂ) : transferDensityReal n w ≤ densityUpperConst :=
  ENNReal.toReal_le_of_le_ofReal densityUpperConst_pos.le (transferDensity_le n w)

/-- Uniform two-sided bounds `densityLowerConst ≤ transferDensityReal n w ≤ densityUpperConst`
for every `n : ℕ` and `w ∈ square`. -/
theorem transferDensityReal_bounds (n : ℕ) {w : ℂ} (hw : w ∈ square) :
    densityLowerConst ≤ transferDensityReal n w ∧ transferDensityReal n w ≤ densityUpperConst := by
  refine ⟨?_, transferDensityReal_le n w⟩
  rw [transferDensityReal_def, ← ENNReal.toReal_ofReal densityLowerConst_pos.le]
  exact ENNReal.toReal_mono (transferDensity_lt_top n w).ne (le_transferDensity_of_mem_square n hw)

/-- Real-valued pushforward identity for `transferDensityReal n` on measurable sets. -/
theorem setIntegral_transferDensityReal (n : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    ∫ w in B ∩ square, transferDensityReal n w =
      MeasureTheory.volume.real ((gaussMap^[n]) ⁻¹' B ∩ square) := by
  simp only [transferDensityReal_def]
  rw [integral_toReal (measurable_transferDensity n).aemeasurable
    (Eventually.of_forall fun w ↦ transferDensity_lt_top n w),
    ← volume_preimage_iterate_gaussMap_inter_square n hB, Measure.real]

/-- Every `transferDensityReal n` integrates to `1` over `square`. -/
theorem integral_square_transferDensityReal (n : ℕ) :
    ∫ w in square, transferDensityReal n w = 1 := by
  simpa [volume_real_square] using setIntegral_transferDensityReal n MeasurableSet.univ

/-! ### Nakada's invariant probability measure via Banach–Alaoglu on `L²(square)` -/

/-- Existence of a Borel measurable `gaussMap`-invariant probability density bounded uniformly in
`[densityLowerConst, densityUpperConst]`. -/
theorem exists_nakadaDensity :
    ∃ h : ℂ → ℝ, Measurable h ∧
      (∀ z : ℂ, densityLowerConst ≤ h z ∧ h z ≤ densityUpperConst) ∧
      (∫ z in square, h z = 1) ∧
      ∀ B : Set ℂ, MeasurableSet B →
        ∫ z in gaussMap ⁻¹' B ∩ square, h z = ∫ z in B ∩ square, h z := by
  let m : Measure ℂ := MeasureTheory.volume.restrict square
  have hm_univ : m Set.univ = 1 := measure_univ
  let hCesaro : ℕ → ℂ → ℝ := fun N w ↦
    ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), transferDensityReal k w
  have hCes_meas : ∀ N : ℕ, Measurable (hCesaro N) := fun N ↦
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_transferDensityReal k)
  have hCes_nn : ∀ (N : ℕ) (w : ℂ), 0 ≤ hCesaro N w := fun N w ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ transferDensityReal_nonneg k w)
  have hCes_hi : ∀ (N : ℕ) (w : ℂ), hCesaro N w ≤ densityUpperConst := fun N w ↦ by
    have hsum : ∑ k ∈ Finset.range (N + 1), transferDensityReal k w ≤
        (N + 1 : ℝ) * densityUpperConst :=
      (Finset.sum_le_sum fun k _ ↦ transferDensityReal_le k w).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (inv_mul_cancel_left₀ (by positivity) _)
  have hCes_lo : ∀ (N : ℕ) {w : ℂ}, w ∈ square → densityLowerConst ≤ hCesaro N w :=
    fun N {w} hw ↦ by
      have hsum : (N + 1 : ℝ) * densityLowerConst ≤
          ∑ k ∈ Finset.range (N + 1), transferDensityReal k w :=
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] :
          (N + 1 : ℝ) * densityLowerConst = ∑ _ ∈ Finset.range (N + 1), densityLowerConst).trans_le
          (Finset.sum_le_sum fun k _ ↦ (transferDensityReal_bounds k hw).1)
      exact (inv_mul_cancel_left₀ (by positivity : (N + 1 : ℝ) ≠ 0) densityLowerConst).symm.trans_le
        (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hCes_norm : ∀ (N : ℕ) (w : ℂ), ‖hCesaro N w‖ ≤ densityUpperConst := fun N w ↦ by
    rw [Real.norm_of_nonneg (hCes_nn N w)]; exact hCes_hi N w
  have hh_mem2 : ∀ N : ℕ, MemLp (hCesaro N) 2 m := fun N ↦
    MemLp.of_bound (hCes_meas N).aestronglyMeasurable densityUpperConst
      (Eventually.of_forall (hCes_norm N))
  have hh_int : ∀ N : ℕ, Integrable (hCesaro N) m := fun N ↦ (hh_mem2 N).integrable one_le_two
  let u : ℕ → WeakDual ℝ (Lp ℝ 2 m) := fun N ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 m) ((hh_mem2 N).toLp (hCesaro N)))
  have hu_ball : ∀ N : ℕ, u N ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 m)) densityUpperConst := fun N ↦ by
    rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map, Lp.norm_toLp]
    have he := eLpNorm_le_of_ae_bound (μ := m) (p := 2) (hCes_meas N).aestronglyMeasurable
      (Eventually.of_forall (hCes_norm N))
    rw [hm_univ, ENNReal.one_rpow, one_mul] at he
    exact ENNReal.toReal_le_of_le_ofReal densityUpperConst_pos.le he
  obtain ⟨φ, _, hφ_clust⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ 2 m))
      densityUpperConst).exists_mapClusterPt (f := atTop)
      (Filter.tendsto_principal.mpr (Eventually.of_forall hu_ball))
  let g : Lp ℝ 2 m := (InnerProductSpace.toDual ℝ (Lp ℝ 2 m)).symm φ.toStrongDual
  have hg_int : Integrable (g : ℂ → ℝ) m := (Lp.memLp g).integrable one_le_two
  have hclust_inner : ∀ f : Lp ℝ 2 m, MapClusterPt (inner ℝ g f) atTop
      (fun N : ℕ ↦ inner ℝ ((hh_mem2 N).toLp (hCesaro N)) f) := fun f ↦ by
    have hc := hφ_clust.continuousAt_comp (WeakDual.eval_continuous f).continuousAt
    have heval_g : φ f = inner ℝ g f := by
      rw [← WeakDual.toStrongDual_apply, ← InnerProductSpace.toDual_symm_apply]
    rwa [heval_g] at hc
  have hset_inner_g : ∀ {s : Set ℂ} (hs : MeasurableSet s),
      inner ℝ g (indicatorConstLp 2 hs (measure_ne_top m s) (1 : ℝ)) = ∫ w in s, g w ∂m :=
    fun hs ↦ by rw [real_inner_comm, L2.inner_indicatorConstLp_one hs (measure_ne_top m _) g]
  have hset_inner_N : ∀ (N : ℕ) {s : Set ℂ} (hs : MeasurableSet s),
      inner ℝ ((hh_mem2 N).toLp (hCesaro N))
        (indicatorConstLp 2 hs (measure_ne_top m s) (1 : ℝ)) = ∫ w in s, hCesaro N w ∂m :=
    fun N {_} hs ↦ by
      rw [real_inner_comm, L2.inner_indicatorConstLp_one hs (measure_ne_top m _)]
      exact setIntegral_congr_ae hs (((hh_mem2 N).coeFn_toLp).mono fun _ hx _ ↦ hx)
  have hclust_set : ∀ {s : Set ℂ}, MeasurableSet s →
      MapClusterPt (∫ w in s, g w ∂m) atTop (fun N : ℕ ↦ ∫ w in s, hCesaro N w ∂m) := fun hs ↦ by
    have hc := hclust_inner (indicatorConstLp 2 hs (measure_ne_top m _) (1 : ℝ))
    rwa [hset_inner_g hs, funext fun N ↦ hset_inner_N N hs] at hc
  have hCes_set_eq : ∀ (N : ℕ) {B : Set ℂ}, MeasurableSet B → ∫ w in B, hCesaro N w ∂m =
      ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        MeasureTheory.volume.real ((gaussMap^[k]) ⁻¹' B ∩ square) := fun N {B} hB ↦ by
    have hk_int : ∀ k ∈ Finset.range (N + 1), IntegrableOn (transferDensityReal k) B m :=
      fun k _ ↦ (Integrable.of_bound (measurable_transferDensityReal k).aestronglyMeasurable
        densityUpperConst (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (transferDensityReal_nonneg k w)]
          exact transferDensityReal_le k w)).integrableOn
    change ∫ w in B, ((N + 1 : ℝ)⁻¹) * (∑ k ∈ Finset.range (N + 1), transferDensityReal k w) ∂m = _
    rw [integral_const_mul, integral_finsetSum _ hk_int]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.restrict_restrict hB, setIntegral_transferDensityReal k hB]
  have hmem_Icc : ∀ {s : Set ℂ} (hs : MeasurableSet s),
      ∫ w in s, g w ∂m ∈
        Set.Icc (∫ _ in s, densityLowerConst ∂m) (∫ _ in s, densityUpperConst ∂m) := fun {s} hs ↦ by
    refine isClosed_Icc.mem_of_mapClusterPt (hclust_set hs) (Eventually.of_forall fun N ↦ ?_)
    have hae_sq : ∀ᵐ w ∂(m.restrict s), w ∈ square :=
      ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_square)
    exact ⟨setIntegral_mono_ae_restrict (integrable_const _).integrableOn (hh_int N).integrableOn
        (hae_sq.mono fun _ hw ↦ hCes_lo N hw),
      setIntegral_mono_ae_restrict (hh_int N).integrableOn (integrable_const _).integrableOn
        (Eventually.of_forall fun w ↦ hCes_hi N w)⟩
  have hg_lo : (fun _ : ℂ ↦ densityLowerConst) ≤ᵐ[m] g :=
    ae_le_of_forall_setIntegral_le (integrable_const _) hg_int fun _ hs _ ↦ (hmem_Icc hs).1
  have hg_hi : (g : ℂ → ℝ) ≤ᵐ[m] fun _ : ℂ ↦ densityUpperConst :=
    ae_le_of_forall_setIntegral_le hg_int (integrable_const _) fun _ hs _ ↦ (hmem_Icc hs).2
  have hg_univ : ∫ w, g w ∂m = 1 := by
    have hN : ∀ N : ℕ, ∫ w in Set.univ, hCesaro N w ∂m = 1 := fun N ↦ by
      rw [hCes_set_eq N MeasurableSet.univ]
      simp only [Set.preimage_univ, Set.univ_inter, volume_real_square, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact inv_mul_cancel₀ (by positivity)
    simpa using isClosed_singleton.mem_of_mapClusterPt (hclust_set .univ) (Eventually.of_forall hN)
  have hg_inv : ∀ B : Set ℂ, MeasurableSet B →
      ∫ w in gaussMap ⁻¹' B, g w ∂m = ∫ w in B, g w ∂m := fun B hB ↦ by
    have hpre : MeasurableSet (gaussMap ⁻¹' B) := hB.preimage measurable_gaussMap
    let fDiff : Lp ℝ 2 m := indicatorConstLp 2 hpre (measure_ne_top m _) (1 : ℝ) -
      indicatorConstLp 2 hB (measure_ne_top m _) (1 : ℝ)
    have h_g_diff : inner ℝ g fDiff = (∫ w in gaussMap ⁻¹' B, g w ∂m) - ∫ w in B, g w ∂m := by
      rw [inner_sub_right, hset_inner_g hpre, hset_inner_g hB]
    have h_N_diff : ∀ N : ℕ, inner ℝ ((hh_mem2 N).toLp (hCesaro N)) fDiff =
        ((N + 1 : ℝ)⁻¹) * (MeasureTheory.volume.real ((gaussMap^[N + 1]) ⁻¹' B ∩ square) -
          MeasureTheory.volume.real (B ∩ square)) := fun N ↦ by
      rw [inner_sub_right, hset_inner_N N hpre, hset_inner_N N hB, hCes_set_eq N hpre,
        hCes_set_eq N hB, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      have hstep : ∀ k : ℕ, (gaussMap^[k]) ⁻¹' (gaussMap ⁻¹' B) = (gaussMap^[k + 1]) ⁻¹' B :=
        fun k ↦ by ext x; simp only [Set.mem_preimage, Function.iterate_succ_apply']
      simp_rw [hstep]
      simpa using Finset.sum_range_sub
        (fun k ↦ MeasureTheory.volume.real ((gaussMap^[k]) ⁻¹' B ∩ square)) (N + 1)
    have htend :
        Tendsto (fun N : ℕ ↦ inner ℝ ((hh_mem2 N).toLp (hCesaro N)) fDiff) atTop (𝓝 0) := by
      rw [funext h_N_diff]
      refine squeeze_zero_norm (fun N ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_mul, Real.norm_of_nonneg (by positivity), one_div]
      have h1a : MeasureTheory.volume.real ((gaussMap^[N + 1]) ⁻¹' B ∩ square) ≤ 1 :=
        (measureReal_mono Set.inter_subset_right (volume_ne_top_of_subset_square le_rfl)).trans_eq
          volume_real_square
      have h1b : MeasureTheory.volume.real (B ∩ square) ≤ 1 :=
        (measureReal_mono Set.inter_subset_right (volume_ne_top_of_subset_square le_rfl)).trans_eq
          volume_real_square
      refine mul_le_of_le_one_right (by positivity) (Real.norm_eq_abs _ ▸ abs_le.mpr ?_)
      have h0a : 0 ≤ MeasureTheory.volume.real ((gaussMap^[N + 1]) ⁻¹' B ∩ square) :=
        measureReal_nonneg
      have h0b : 0 ≤ MeasureTheory.volume.real (B ∩ square) := measureReal_nonneg
      exact ⟨by linarith, by linarith⟩
    have hzero : inner ℝ g fDiff = 0 :=
      eq_of_nhds_neBot ((hclust_inner fDiff).clusterPt.mono htend)
    linarith [h_g_diff, hzero]
  let g₀ : ℂ → ℝ := (Lp.aestronglyMeasurable g).mk g
  let h : ℂ → ℝ := fun z ↦ max densityLowerConst (min densityUpperConst (g₀ z))
  have hh_ae : (g : ℂ → ℝ) =ᵐ[m] h := by
    filter_upwards [hg_lo, hg_hi, (Lp.aestronglyMeasurable g).ae_eq_mk] with z hlo hhi heq
    dsimp only [h, g₀] at heq ⊢
    rw [min_eq_right (heq ▸ hhi), max_eq_right (heq ▸ hlo), heq]
  refine ⟨h, measurable_const.max (measurable_const.min
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable),
    fun z ↦ ⟨le_max_left _ _, max_le densityLowerConst_lt_densityUpperConst.le (min_le_left _ _)⟩,
    (integral_congr_ae hh_ae).symm.trans hg_univ, fun B hB ↦ ?_⟩
  have hpre : MeasurableSet (gaussMap ⁻¹' B) := hB.preimage measurable_gaussMap
  rw [← Measure.restrict_restrict hpre, ← Measure.restrict_restrict hB]
  change ∫ z in gaussMap ⁻¹' B, h z ∂m = ∫ z in B, h z ∂m
  rw [← setIntegral_congr_ae hpre (hh_ae.mono fun _ hz _ ↦ hz),
    ← setIntegral_congr_ae hB (hh_ae.mono fun _ hz _ ↦ hz), hg_inv B hB]

/-- Borel measurable invariant Radon–Nikodym density
`h : ℂ → [densityLowerConst, densityUpperConst]` of Nakada's invariant probability measure on
`square`. -/
noncomputable def nakadaDensity : ℂ → ℝ := Classical.choose exists_nakadaDensity

theorem nakadaDensity_def : nakadaDensity = Classical.choose exists_nakadaDensity := rfl

private lemma nakadaDensity_spec :
    Measurable nakadaDensity ∧
    (∀ z : ℂ, densityLowerConst ≤ nakadaDensity z ∧ nakadaDensity z ≤ densityUpperConst) ∧
    (∫ z in square, nakadaDensity z = 1) ∧
    ∀ B : Set ℂ, MeasurableSet B →
      ∫ z in gaussMap ⁻¹' B ∩ square, nakadaDensity z = ∫ z in B ∩ square, nakadaDensity z := by
  rw [nakadaDensity_def]; exact Classical.choose_spec exists_nakadaDensity

/-- Measurability of `nakadaDensity`. -/
theorem measurable_nakadaDensity : Measurable nakadaDensity := nakadaDensity_spec.1

/-- Uniform two-sided bounds `densityLowerConst ≤ nakadaDensity z ≤ densityUpperConst`. -/
theorem nakadaDensity_bounds (z : ℂ) :
    densityLowerConst ≤ nakadaDensity z ∧ nakadaDensity z ≤ densityUpperConst :=
  nakadaDensity_spec.2.1 z

theorem densityLowerConst_le_nakadaDensity (z : ℂ) : densityLowerConst ≤ nakadaDensity z :=
  (nakadaDensity_bounds z).1

theorem nakadaDensity_le_densityUpperConst (z : ℂ) : nakadaDensity z ≤ densityUpperConst :=
  (nakadaDensity_bounds z).2

theorem nakadaDensity_pos (z : ℂ) : 0 < nakadaDensity z :=
  densityLowerConst_pos.trans_le (densityLowerConst_le_nakadaDensity z)

/-- `nakadaDensity` integrates to `1` over `square`. -/
theorem integral_square_nakadaDensity : ∫ z in square, nakadaDensity z = 1 :=
  nakadaDensity_spec.2.2.1

/-- Nakada's `gaussMap`-invariant probability measure on `ℂ`, supported on `square` with density
`nakadaDensity` relative to `volume.restrict square`. -/
noncomputable def nakadaMeasure : Measure ℂ :=
  (MeasureTheory.volume.restrict square).withDensity (fun z ↦ ENNReal.ofReal (nakadaDensity z))

theorem nakadaMeasure_def : nakadaMeasure =
    (MeasureTheory.volume.restrict square).withDensity (fun z ↦ ENNReal.ofReal (nakadaDensity z)) :=
  rfl

/-- Evaluation of `nakadaMeasure` on measurable sets via `lintegral` on `B ∩ square`. -/
theorem nakadaMeasure_apply {B : Set ℂ} (hB : MeasurableSet B) :
    nakadaMeasure B = ∫⁻ z in B ∩ square, ENNReal.ofReal (nakadaDensity z) := by
  rw [nakadaMeasure_def, withDensity_apply _ hB, Measure.restrict_restrict hB]

private lemma integrableOn_nakadaDensity_square :
    IntegrableOn nakadaDensity square MeasureTheory.volume :=
  Integrable.of_bound measurable_nakadaDensity.aestronglyMeasurable densityUpperConst
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (nakadaDensity_pos z).le]; exact nakadaDensity_le_densityUpperConst z)

private lemma integrableOn_nakadaDensity_inter_square (B : Set ℂ) :
    IntegrableOn nakadaDensity (B ∩ square) MeasureTheory.volume :=
  integrableOn_nakadaDensity_square.mono_set Set.inter_subset_right

/-- Real-valued evaluation `nakadaMeasure.real B = ∫ z in B ∩ square, nakadaDensity z` on
measurable sets. -/
theorem nakadaMeasure_real_apply {B : Set ℂ} (hB : MeasurableSet B) :
    nakadaMeasure.real B = ∫ z in B ∩ square, nakadaDensity z := by
  rw [Measure.real, nakadaMeasure_apply hB,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_nakadaDensity_inter_square B)
      (Eventually.of_forall fun z ↦ (nakadaDensity_pos z).le),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ (nakadaDensity_pos z).le)]

/-- Lower comparison `ENNReal.ofReal densityLowerConst * volume (B ∩ square) ≤ nakadaMeasure B`. -/
theorem le_nakadaMeasure (B : Set ℂ) :
    ENNReal.ofReal densityLowerConst * MeasureTheory.volume (B ∩ square) ≤ nakadaMeasure B := by
  have hle : (MeasureTheory.volume.restrict square).withDensity
      (fun _ ↦ ENNReal.ofReal densityLowerConst) ≤ nakadaMeasure := by
    rw [nakadaMeasure_def]
    exact withDensity_mono (Eventually.of_forall fun z ↦
      ENNReal.ofReal_le_ofReal (densityLowerConst_le_nakadaDensity z))
  simpa [withDensity_const, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_square]
    using hle B

/-- Upper comparison `nakadaMeasure B ≤ ENNReal.ofReal densityUpperConst * volume (B ∩ square)`. -/
theorem nakadaMeasure_le (B : Set ℂ) :
    nakadaMeasure B ≤ ENNReal.ofReal densityUpperConst * MeasureTheory.volume (B ∩ square) := by
  have hle : nakadaMeasure ≤ (MeasureTheory.volume.restrict square).withDensity
      (fun _ ↦ ENNReal.ofReal densityUpperConst) := by
    rw [nakadaMeasure_def]
    exact withDensity_mono (Eventually.of_forall fun z ↦
      ENNReal.ofReal_le_ofReal (nakadaDensity_le_densityUpperConst z))
  simpa [withDensity_const, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_square]
    using hle B

/-- Two-sided `ENNReal` bounds for `nakadaMeasure` on subsets of `square`. -/
theorem nakadaMeasure_bounds_of_subset_square {B : Set ℂ} (hB : B ⊆ square) :
    ENNReal.ofReal densityLowerConst * MeasureTheory.volume B ≤ nakadaMeasure B ∧
      nakadaMeasure B ≤ ENNReal.ofReal densityUpperConst * MeasureTheory.volume B := by
  have hinter : B ∩ square = B := Set.inter_eq_left.mpr hB
  have h1 := le_nakadaMeasure B; have h2 := nakadaMeasure_le B
  rw [hinter] at h1 h2; exact ⟨h1, h2⟩

@[simp, grind =]
theorem nakadaMeasure_compl_square : nakadaMeasure squareᶜ = 0 := by
  simpa using nakadaMeasure_le squareᶜ

@[simp, grind =]
theorem nakadaMeasure_square : nakadaMeasure square = 1 := by
  rw [nakadaMeasure_apply measurableSet_square, Set.inter_self,
    ← ofReal_integral_eq_lintegral_ofReal integrableOn_nakadaDensity_square
      (Eventually.of_forall fun z ↦ (nakadaDensity_pos z).le),
    integral_square_nakadaDensity, ENNReal.ofReal_one]

/-- `nakadaMeasure` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureNakadaMeasure : IsProbabilityMeasure nakadaMeasure where
  measure_univ := by
    rw [← Set.union_compl_self square,
      measure_union disjoint_compl_right measurableSet_square.compl,
      nakadaMeasure_square, nakadaMeasure_compl_square, add_zero]

/-- Two-sided real measure bounds for `nakadaMeasure.real` on subsets of `square`. -/
theorem nakadaMeasure_real_bounds_of_subset_square {B : Set ℂ} (hB : B ⊆ square) :
    densityLowerConst * MeasureTheory.volume.real B ≤ nakadaMeasure.real B ∧
      nakadaMeasure.real B ≤ densityUpperConst * MeasureTheory.volume.real B := by
  obtain ⟨hlo, hhi⟩ := nakadaMeasure_bounds_of_subset_square hB
  refine ⟨?_, ?_⟩
  · have h1 := ENNReal.toReal_mono (measure_ne_top nakadaMeasure B) hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal densityLowerConst_pos.le, ← Measure.real,
      ← Measure.real] at h1
  · have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_ne_top_of_subset_square hB)) hhi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal densityUpperConst_pos.le, ← Measure.real,
      ← Measure.real] at h2

/-- Null sets of `nakadaMeasure` coincide with sets whose intersection with `square` is Lebesgue
null. -/
theorem nakadaMeasure_eq_zero_iff {B : Set ℂ} :
    nakadaMeasure B = 0 ↔ MeasureTheory.volume (B ∩ square) = 0 :=
  ⟨fun h0 ↦ by
    have hle := (le_nakadaMeasure B).trans_eq h0
    rw [nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_pos.mpr densityLowerConst_pos).ne',
  fun h0 ↦ nonpos_iff_eq_zero.mp ((nakadaMeasure_le B).trans_eq (by rw [h0, mul_zero]))⟩

/-- `nakadaMeasure` is absolutely continuous with respect to `volume.restrict square`. -/
theorem absolutelyContinuous_nakadaMeasure_restrict_square :
    nakadaMeasure ≪ MeasureTheory.volume.restrict square :=
  Measure.AbsolutelyContinuous.mk fun _ _ h0 ↦
    nakadaMeasure_eq_zero_iff.mpr (by rwa [Measure.restrict_apply' measurableSet_square] at h0)

/-- `volume.restrict square` is absolutely continuous with respect to `nakadaMeasure`. -/
theorem absolutelyContinuous_restrict_square_nakadaMeasure :
    MeasureTheory.volume.restrict square ≪ nakadaMeasure :=
  Measure.AbsolutelyContinuous.mk fun _ _ h0 ↦ by
    rw [Measure.restrict_apply' measurableSet_square]; exact nakadaMeasure_eq_zero_iff.mp h0

/-- The almost-everywhere filters of `nakadaMeasure` and `volume.restrict square` are identical. -/
theorem ae_nakadaMeasure_eq :
    ae nakadaMeasure = ae (MeasureTheory.volume.restrict square) :=
  Filter.ext fun s ↦ by
    rw [mem_ae_iff, mem_ae_iff, nakadaMeasure_eq_zero_iff,
      Measure.restrict_apply' measurableSet_square]

/-- `gaussMap`-invariance of `nakadaMeasure` on measurable sets. -/
theorem nakadaMeasure_preimage_gaussMap {B : Set ℂ} (hB : MeasurableSet B) :
    nakadaMeasure (gaussMap ⁻¹' B) = nakadaMeasure B := by
  have hpre : MeasurableSet (gaussMap ⁻¹' B) := hB.preimage measurable_gaussMap
  rw [nakadaMeasure_apply hpre, nakadaMeasure_apply hB,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_nakadaDensity_inter_square (gaussMap ⁻¹' B))
      (Eventually.of_forall fun z ↦ (nakadaDensity_pos z).le),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_nakadaDensity_inter_square B)
      (Eventually.of_forall fun z ↦ (nakadaDensity_pos z).le),
    nakadaDensity_spec.2.2.2 B hB]

/-- The complex Gauss map preserves `nakadaMeasure`. -/
theorem measurePreserving_gaussMap_nakadaMeasure :
    MeasurePreserving gaussMap nakadaMeasure nakadaMeasure where
  measurable := measurable_gaussMap
  map_eq := Measure.ext fun _ hB ↦ by
    rw [Measure.map_apply measurable_gaussMap hB, nakadaMeasure_preimage_gaussMap hB]

/-! ### Ergodicity of the complex Gauss map -/

private lemma preimage_iterate_eq_of_preimage_eq {E : Set ℂ} (hinv : gaussMap ⁻¹' E = E) :
    ∀ n : ℕ, (gaussMap^[n]) ⁻¹' E = E
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ, Set.preimage_comp, preimage_iterate_eq_of_preimage_eq hinv n, hinv]

/-- Uniform cylinder density lower bound for strictly `gaussMap`-invariant measurable sets:
`densityLowerConst * m(E ∩ square) * m(Cₙ(a)) ≤ m(E ∩ Cₙ(a))` for every regular prefix `a`. -/
theorem densityLowerConst_mul_volume_real_le_inter_cylinder {E : Set ℂ} (hE : MeasurableSet E)
    (hinv : gaussMap ⁻¹' E = E) {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    densityLowerConst * MeasureTheory.volume.real (E ∩ square) *
        MeasureTheory.volume.real (cylinder n a) ≤
      MeasureTheory.volume.real (E ∩ cylinder n a) := by
  obtain ⟨b, hrange, hreg_b, hnorm_b⟩ := exists_full_range_child ha
  set c : Fin (n + 1) → GaussianInt := Fin.snoc a b
  have hsub : invBranch (n + 1) c '' (E ∩ range (n + 1) c) ⊆ E ∩ cylinder n a := by
    rw [← preimage_iterate_gaussMap_inter_cylinder,
      preimage_iterate_eq_of_preimage_eq hinv (n + 1)]
    exact Set.inter_subset_inter_right E (cylinder_snoc_subset a b)
  have hmono : MeasureTheory.volume.real (invBranch (n + 1) c '' (E ∩ range (n + 1) c)) ≤
      MeasureTheory.volume.real (E ∩ cylinder n a) :=
    measureReal_mono hsub
      (volume_ne_top_of_subset_square (Set.inter_subset_right.trans (cylinder_subset_square n a)))
  have hdist := distortionLowerConst_mul_volume_real_le_preimage
    (exists_mem_of_isRegularPrefix hreg_b) hE
  have hlow := densityLowerConst_mul_volume_real_cylinder_le ha hnorm_b
  calc densityLowerConst * MeasureTheory.volume.real (E ∩ square) *
          MeasureTheory.volume.real (cylinder n a)
      = MeasureTheory.volume.real (E ∩ square) *
          (densityLowerConst * MeasureTheory.volume.real (cylinder n a)) := by ring
    _ ≤ MeasureTheory.volume.real (E ∩ square) *
          (distortionLowerConst / ‖(prefixDen (n + 1) c : ℂ)‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hlow measureReal_nonneg
    _ = distortionLowerConst * MeasureTheory.volume.real (E ∩ range (n + 1) c) /
          ‖(prefixDen (n + 1) c : ℂ)‖ ^ 4 := by rw [hrange]; ring
    _ ≤ MeasureTheory.volume.real (E ∩ cylinder n a) := hdist.trans hmono

private abbrev CylIdx : Type := Σ n : ℕ, regularPrefixes n

private def isMinimalCylIn (U : Set ℂ) (p : CylIdx) : Prop :=
  cylinder p.1 p.2.1 ⊆ U ∧
    ∀ (m : ℕ) (hm : m < p.1), ¬ cylinder m (fun i : Fin m ↦ p.2.1 ⟨i.1, i.2.trans hm⟩) ⊆ U

private lemma not_inter_of_isMinimalCylIn_lt {U : Set ℂ} {p q : CylIdx}
    (hp : isMinimalCylIn U p) (hq : isMinimalCylIn U q) (hlt : p.1 < q.1)
    {z : ℂ} (hzp : z ∈ cylinder p.1 p.2.1) (hzq : z ∈ cylinder q.1 q.2.1) : False := by
  have hpref : p.2.1 = fun i : Fin p.1 ↦ q.2.1 ⟨i.1, i.2.trans hlt⟩ := funext fun i ↦ by
    rw [← digit_eq_of_mem_cylinder hzp i, ← digit_eq_of_mem_cylinder hzq ⟨i.1, i.2.trans hlt⟩]
  exact hq.2 p.1 hlt (hpref ▸ hp.1)

private lemma pairwise_disjoint_minimalCyl (U : Set ℂ) :
    Pairwise fun p q : {p : CylIdx // isMinimalCylIn U p} ↦
      Disjoint (cylinder p.1.1 p.1.2.1) (cylinder q.1.1 q.1.2.1) := by
  intro p q hpq; rw [Set.disjoint_left]; intro z hzp hzq
  rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
  · exact not_inter_of_isMinimalCylIn_lt p.2 q.2 hlt hzp hzq
  · rcases p with ⟨⟨n, a⟩, hp⟩; rcases q with ⟨⟨n', b⟩, hq⟩
    dsimp only at heq hzp hzq; subst heq
    have hab : a.1 = b.1 := by
      by_contra hne; exact Set.disjoint_left.mp (disjoint_cylinder hne) hzp hzq
    exact hpq (Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext hab))))
  · exact not_inter_of_isMinimalCylIn_lt q.2 p.2 hgt hzq hzp

/-- Uniform open-set density lower bound for strictly `gaussMap`-invariant measurable sets:
`densityLowerConst * m(E ∩ square) * m(U ∩ square) ≤ m(E ∩ (U ∩ square))` for every open `U`. -/
theorem densityLowerConst_mul_volume_real_le_inter_open {E : Set ℂ} (hE : MeasurableSet E)
    (hinv : gaussMap ⁻¹' E = E) {U : Set ℂ} (hU : IsOpen U) :
    densityLowerConst * MeasureTheory.volume.real (E ∩ square) *
        MeasureTheory.volume.real (U ∩ square) ≤
      MeasureTheory.volume.real (E ∩ (U ∩ square)) := by
  classical
  let M : Set ℂ := ⋃ p : {p : CylIdx // isMinimalCylIn U p}, cylinder p.1.1 p.1.2.1
  have hM_sub : M ⊆ U ∩ square :=
    Set.iUnion_subset fun p ↦ Set.subset_inter p.2.1 (cylinder_subset_square _ _)
  have hdiff_sub : (U ∩ square) \ M ⊆ {z ∈ square | ¬ IsRegularComplex z} := by
    intro z ⟨⟨hzU, hzSq⟩, hzNotM⟩
    refine ⟨hzSq, fun hreg ↦ hzNotM ?_⟩
    obtain ⟨hrat, hseq⟩ := (isRegularComplex_def z).mp hreg
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU z hzU
    obtain ⟨N, hN⟩ := tendsto_diam_cylinder_zero r hr_pos
    let aPrefix : ∀ n : ℕ, Fin n → GaussianInt := fun n i ↦ digit z (i.1 + 1)
    have hz_cyl : ∀ n : ℕ, z ∈ cylinder n (aPrefix n) := fun n ↦
      mem_cylinder_digit hzSq fun k _ ↦ rem_ne_zero_of_not_isGaussianRational hrat k
    have hex : ∃ n : ℕ, cylinder n (aPrefix n) ⊆ U := ⟨N, fun y hy ↦ hr_ball <|
      Metric.mem_ball.mpr <| (Metric.dist_le_diam_of_mem
        (Metric.isBounded_ball.subset
          ((cylinder_subset_square N (aPrefix N)).trans square_subset_ball))
        hy (hz_cyl N)).trans_lt (hN N le_rfl (aPrefix N) ⟨z, hz_cyl N⟩)⟩
    let n₀ : ℕ := Nat.find hex
    let p₀ : CylIdx := ⟨n₀, ⟨aPrefix n₀, (isRegularSeq_iff_forall (digit z)).mp hseq n₀⟩⟩
    exact Set.mem_iUnion.mpr ⟨⟨p₀, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩, hz_cyl n₀⟩
  have hM_vol : MeasureTheory.volume M = MeasureTheory.volume (U ∩ square) :=
    measure_congr (ae_eq_set.mpr
      ⟨measure_mono_null hdiff_sub volume_not_isRegularComplex_eq_zero,
        by rw [Set.sdiff_eq_empty.mpr hM_sub, measure_empty]⟩).symm
  have hdisj := pairwise_disjoint_minimalCyl U
  have hM_fin : MeasureTheory.volume M ≠ ⊤ :=
    volume_ne_top_of_subset_square (hM_sub.trans Set.inter_subset_right)
  have hsum_M : HasSum (fun p : {p : CylIdx // isMinimalCylIn U p} ↦
      MeasureTheory.volume.real (cylinder p.1.1 p.1.2.1))
      (MeasureTheory.volume.real (U ∩ square)) := by
    have hvol_eq : ∑' p : {p : CylIdx // isMinimalCylIn U p},
        MeasureTheory.volume (cylinder p.1.1 p.1.2.1) = MeasureTheory.volume M :=
      (measure_iUnion hdisj fun p ↦ measurableSet_cylinder p.1.1 p.1.2.1).symm
    have hhs := ENNReal.hasSum_toReal (hvol_eq.symm ▸ hM_fin)
    have htr := ENNReal.tsum_toReal_eq fun p : {p : CylIdx // isMinimalCylIn U p} ↦
      (volume_cylinder_lt_top p.1.1 p.1.2.1).ne
    simp only [Measure.real] at hhs htr ⊢
    rwa [← htr, hvol_eq, hM_vol] at hhs
  have hdisj_E : Pairwise fun p q : {p : CylIdx // isMinimalCylIn U p} ↦
      Disjoint (E ∩ cylinder p.1.1 p.1.2.1) (E ∩ cylinder q.1.1 q.1.2.1) :=
    fun p q hpq ↦ (hdisj hpq).mono Set.inter_subset_right Set.inter_subset_right
  have hEM_fin : MeasureTheory.volume (E ∩ M) ≠ ⊤ :=
    volume_ne_top_of_subset_square
      (Set.inter_subset_right.trans (hM_sub.trans Set.inter_subset_right))
  have hsum_EM : HasSum (fun p : {p : CylIdx // isMinimalCylIn U p} ↦
      MeasureTheory.volume.real (E ∩ cylinder p.1.1 p.1.2.1))
      (MeasureTheory.volume.real (E ∩ M)) := by
    have hvol_eq : ∑' p : {p : CylIdx // isMinimalCylIn U p},
        MeasureTheory.volume (E ∩ cylinder p.1.1 p.1.2.1) = MeasureTheory.volume (E ∩ M) := by
      rw [Set.inter_iUnion, measure_iUnion hdisj_E
        fun p ↦ hE.inter (measurableSet_cylinder p.1.1 p.1.2.1)]
    have hhs := ENNReal.hasSum_toReal (hvol_eq.symm ▸ hEM_fin)
    have htr := ENNReal.tsum_toReal_eq fun p : {p : CylIdx // isMinimalCylIn U p} ↦
      ((measure_mono (Set.inter_subset_right (s := E))).trans_lt
        (volume_cylinder_lt_top p.1.1 p.1.2.1)).ne
    simp only [Measure.real] at hhs htr ⊢
    rwa [← htr, hvol_eq] at hhs
  have hle_EM := hasSum_le
    (fun p ↦ densityLowerConst_mul_volume_real_le_inter_cylinder hE hinv p.1.2.2)
    (hsum_M.mul_left (densityLowerConst * MeasureTheory.volume.real (E ∩ square))) hsum_EM
  exact hle_EM.trans (measureReal_mono (Set.inter_subset_inter_right E hM_sub)
    (volume_ne_top_of_subset_square (Set.inter_subset_right.trans Set.inter_subset_right)))

/-- **Ergodicity of the complex Gauss map** with respect to Nakada's invariant probability measure
`nakadaMeasure`. -/
theorem ergodic_gaussMap_nakadaMeasure : Ergodic gaussMap nakadaMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_gaussMap_nakadaMeasure fun E hE hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  by_cases hE0 : nakadaMeasure E = 0
  · exact Or.inl hE0
  · refine Or.inr ?_
    rw [nakadaMeasure_eq_zero_iff] at hE0 ⊢
    have hE_pos : 0 < MeasureTheory.volume.real (E ∩ square) :=
      ENNReal.toReal_pos hE0 (volume_ne_top_of_subset_square Set.inter_subset_right)
    set K : Set ℂ := Eᶜ ∩ square
    have hK_meas : MeasurableSet K := hE.compl.inter measurableSet_square
    have hK_fin : MeasureTheory.volume K ≠ ⊤ :=
      volume_ne_top_of_subset_square Set.inter_subset_right
    by_contra hK0
    have hK_pos : 0 < MeasureTheory.volume.real K := ENNReal.toReal_pos hK0 hK_fin
    have hdc_pos := densityLowerConst_pos
    have hprod_pos : 0 < densityLowerConst * MeasureTheory.volume.real (E ∩ square) *
        MeasureTheory.volume.real K := mul_pos (mul_pos hdc_pos hE_pos) hK_pos
    set η : ℝ := (1 / 2 : ℝ) * (densityLowerConst * MeasureTheory.volume.real (E ∩ square) *
      MeasureTheory.volume.real K)
    have hη_pos : 0 < η := mul_pos (by norm_num) hprod_pos
    obtain ⟨U, hKU, hU_open, _, hU_diff⟩ :=
      hK_meas.exists_isOpen_sdiff_lt hK_fin (ENNReal.ofReal_pos.mpr hη_pos).ne'
    have hEU_sub : E ∩ (U ∩ square) ⊆ U \ K := fun _ ⟨hzE, hzU, _⟩ ↦
      ⟨hzU, fun ⟨hzEc, _⟩ ↦ hzEc hzE⟩
    have hEU_le : MeasureTheory.volume.real (E ∩ (U ∩ square)) ≤ η := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_mono hEU_sub).trans hU_diff.le)
      rwa [ENNReal.toReal_ofReal hη_pos.le, ← Measure.real] at htr
    have hK_le : MeasureTheory.volume.real K ≤ MeasureTheory.volume.real (U ∩ square) :=
      measureReal_mono (Set.subset_inter hKU Set.inter_subset_right)
        (volume_ne_top_of_subset_square Set.inter_subset_right)
    have hlow := (mul_le_mul_of_nonneg_left hK_le (mul_pos hdc_pos hE_pos).le).trans
      (densityLowerConst_mul_volume_real_le_inter_open hE hinv hU_open)
    linarith [show η = (1 / 2 : ℝ) * (densityLowerConst * MeasureTheory.volume.real (E ∩ square) *
      MeasureTheory.volume.real K) from rfl]

/-- Zero-one law for `gaussMap`-almost-invariant sets under `nakadaMeasure`. -/
theorem nakadaMeasure_eq_zero_or_one_of_ae_inv {E : Set ℂ}
    (hE : NullMeasurableSet E nakadaMeasure) (hinv : gaussMap ⁻¹' E =ᵐ[nakadaMeasure] E) :
    nakadaMeasure E = 0 ∨ nakadaMeasure E = 1 :=
  ergodic_gaussMap_nakadaMeasure.prob_eq_zero_or_one hE hinv

/-- The complex Gauss map is quasi-ergodic with respect to planar Lebesgue measure restricted to
`square`. -/
theorem quasiErgodic_gaussMap_restrict_square :
    QuasiErgodic gaussMap (MeasureTheory.volume.restrict square) where
  aemeasurable := measurable_gaussMap.aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [Measure.map_apply measurable_gaussMap hs, Measure.restrict_apply' measurableSet_square,
      ← nakadaMeasure_eq_zero_iff, nakadaMeasure_preimage_gaussMap hs, nakadaMeasure_eq_zero_iff]
    rwa [Measure.restrict_apply' measurableSet_square] at h0
  aeconst_set s hs hinv := by
    rw [← ae_nakadaMeasure_eq] at hinv ⊢
    exact ergodic_gaussMap_nakadaMeasure.aeconst_set
      (hs.mono_ac absolutelyContinuous_nakadaMeasure_restrict_square) hinv

/-! ### Integrability of `-Real.log ‖z‖` and the complex Hurwitz–Lévy constant -/

private lemma hasDerivAt_radial_log_antideriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2) * Real.log t + t ^ 2 / 4) (-r * Real.log r) r := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-r) r := by
    convert ((hasDerivAt_pow 2 r).div_const 2).neg using 1; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (r / 2) r := by
    convert (hasDerivAt_pow 2 r).div_const 4 using 1; ring
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2) * Real.log t + t ^ 2 / 4)
      (-r * Real.log r + -(r ^ 2 / 2) * r⁻¹ + r / 2) r :=
    (hd1.mul (Real.hasDerivAt_log hr)).add hd2
  convert hd using 1; field_simp [hr]; ring

private lemma lintegral_Ioc_mul_neg_log_le :
    ∫⁻ r in Set.Ioc (0 : ℝ) (1 / Real.sqrt 2), ENNReal.ofReal (-r * Real.log r) ≤
      ENNReal.ofReal ((1 + Real.log 2) / 8) := by
  let a : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by positivity
  have ha_le : ∀ k : ℕ, a k ≤ 1 / Real.sqrt 2 := fun k ↦ by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_le_succ (Nat.zero_le k))).trans ?_
    change (1 / 2 : ℝ) ^ 1 ≤ 1 / Real.sqrt 2
    rw [pow_one, one_div_le_one_div (by norm_num) sqrt_two_pos]
    have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [sqrt_two_pos]
  have hmeas_base : Measurable (fun t : ℝ ↦ ENNReal.ofReal (-t * Real.log t)) :=
    (measurable_id.neg.mul Real.measurable_log).ennreal_ofReal
  let g : ℕ → ℝ → ℝ≥0∞ := fun k r ↦
    (Set.Ioc (a k) (1 / Real.sqrt 2)).indicator (fun t ↦ ENNReal.ofReal (-t * Real.log t)) r
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ hmeas_base.indicator measurableSet_Ioc
  have hg_mono : Monotone g := fun j k hjk r ↦
    Set.indicator_le_indicator_of_subset (Set.Ioc_subset_Ioc_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hjk 1)))
      (fun _ ↦ zero_le) r
  have hg_sup : (⨆ k : ℕ, g k) =
      (Set.Ioc (0 : ℝ) (1 / Real.sqrt 2)).indicator (fun t ↦ ENNReal.ofReal (-t * Real.log t)) := by
    ext r
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) (1 / Real.sqrt 2)
    · rw [iSup_apply, indicator_of_mem hr]
      refine le_antisymm (iSup_le fun k ↦ by
        dsimp only [g]
        by_cases hk : r ∈ Set.Ioc (a k) (1 / Real.sqrt 2)
        · rw [indicator_of_mem hk]
        · rw [indicator_of_notMem hk]; exact zero_le) ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr.1 (by norm_num : (1 / 2 : ℝ) < 1)
      have hmem : r ∈ Set.Ioc (a k) (1 / Real.sqrt 2) :=
        ⟨lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hk, hr.2⟩
      exact le_iSup_of_le k (by dsimp only [g]; rw [indicator_of_mem hmem])
    · rw [iSup_apply, indicator_of_notMem hr]
      refine iSup_eq_bot.mpr fun k ↦ ?_
      have hnot : r ∉ Set.Ioc (a k) (1 / Real.sqrt 2) := fun hk ↦ hr ⟨(ha_pos k).trans hk.1, hk.2⟩
      dsimp only [g]; rw [indicator_of_notMem hnot]; rfl
  rw [← lintegral_indicator measurableSet_Ioc, ← hg_sup]
  simp_rw [iSup_apply]
  rw [lintegral_iSup hg_meas hg_mono]
  refine iSup_le fun k ↦ ?_
  rw [lintegral_indicator measurableSet_Ioc]
  let F : ℝ → ℝ := fun t ↦ -(t ^ 2 / 2) * Real.log t + t ^ 2 / 4
  have hcont_on : ContinuousOn (fun t : ℝ ↦ -t * Real.log t) (Set.Icc (a k) (1 / Real.sqrt 2)) :=
    continuousOn_id.neg.mul (Real.continuousOn_log.mono fun t ht ↦ ((ha_pos k).trans_le ht.1).ne')
  have hint_on : IntervalIntegrable (fun t : ℝ ↦ -t * Real.log t) MeasureTheory.volume
      (a k) (1 / Real.sqrt 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (ha_le k)).mpr hcont_on.integrableOn_Icc
  have hftc : ∫ t in (a k)..(1 / Real.sqrt 2), (-t * Real.log t) = F (1 / Real.sqrt 2) - F (a k) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [Set.uIcc_of_le (ha_le k)] at ht
        exact hasDerivAt_radial_log_antideriv ((ha_pos k).trans_le ht.1).ne') hint_on
  have hF_ak_nn : 0 ≤ F (a k) := by
    have hlog_np := Real.log_nonpos (ha_pos k).le ((ha_le k).trans inv_sqrt_two_lt_one.le)
    dsimp only [F]; nlinarith [sq_nonneg (a k)]
  have hF_top : F (1 / Real.sqrt 2) = (1 + Real.log 2) / 8 := by
    dsimp only [F]
    have hlog : Real.log (1 / Real.sqrt 2) = -(Real.log 2 / 2) := by
      rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num)]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), hlog]; ring
  have hnn_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (a k) (1 / Real.sqrt 2))]
      fun t : ℝ ↦ -t * Real.log t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hlog_np := Real.log_nonpos ((ha_pos k).trans ht.1).le (ht.2.trans inv_sqrt_two_lt_one.le)
    change 0 ≤ -t * Real.log t
    nlinarith [(ha_pos k).trans ht.1]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_le k)).mp hint_on) hnn_ae,
    ← intervalIntegral.integral_of_le (ha_le k), hftc]
  exact ENNReal.ofReal_le_ofReal (by linarith [hF_ak_nn, hF_top])

/-- Polar-coordinate upper bound `(π / 4) * (1 + log 2)` on the Lebesgue integral of `-log ‖z‖`
over `square`. -/
theorem lintegral_square_neg_log_norm_le :
    ∫⁻ z in square, ENNReal.ofReal (-Real.log ‖z‖) ≤
      ENNReal.ofReal ((Real.pi / 4) * (1 + Real.log 2)) := by
  let D : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ 1 / Real.sqrt 2}
  let Φ : ℂ → ℝ≥0∞ := D.indicator (fun z ↦ ENNReal.ofReal (-Real.log ‖z‖))
  have hle_global : ∫⁻ z in square, ENNReal.ofReal (-Real.log ‖z‖) ≤ ∫⁻ z, Φ z := by
    rw [← lintegral_indicator measurableSet_square]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ square
    · rw [indicator_of_mem hz]
      by_cases hz0 : z = 0
      · subst hz0; simp [Φ]
      · have hzD : z ∈ D := ⟨norm_pos_iff.mpr hz0,
          by simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square hz⟩
        simp [Φ, hzD]
    · simp [hz]
  have hpolar : ∫⁻ z, Φ z =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioc (0 : ℝ) (1 / Real.sqrt 2)).indicator
          (fun r ↦ ENNReal.ofReal (-r * Real.log r)) p.1 := by
    rw [← Complex.lintegral_comp_polarCoord_symm Φ, polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hr_pos : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
    by_cases hr_le : p.1 ≤ 1 / Real.sqrt 2
    · have hpD : Complex.polarCoord.symm p ∈ D := ⟨by rw [hnorm]; exact hr_pos, by rwa [hnorm]⟩
      have hpIoc : p.1 ∈ Set.Ioc (0 : ℝ) (1 / Real.sqrt 2) := ⟨hr_pos, hr_le⟩
      dsimp only [Φ]
      rw [indicator_of_mem hpD, indicator_of_mem hpIoc, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr_pos.le]
      congr 1; ring
    · have hpNotD : Complex.polarCoord.symm p ∉ D := fun h ↦ hr_le (hnorm ▸ h.2)
      have hpNotIoc : p.1 ∉ Set.Ioc (0 : ℝ) (1 / Real.sqrt 2) := fun h ↦ hr_le h.2
      dsimp only [Φ]
      rw [indicator_of_notMem hpNotD, indicator_of_notMem hpNotIoc, smul_zero]
  have hmeas_ind : Measurable ((Set.Ioc (0 : ℝ) (1 / Real.sqrt 2)).indicator
      (fun r : ℝ ↦ ENNReal.ofReal (-r * Real.log r))) :=
    ((measurable_id.neg.mul Real.measurable_log).ennreal_ofReal).indicator measurableSet_Ioc
  have hprod : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioc (0 : ℝ) (1 / Real.sqrt 2)).indicator
          (fun r ↦ ENNReal.ofReal (-r * Real.log r)) p.1 =
      (∫⁻ r in Set.Ioc (0 : ℝ) (1 / Real.sqrt 2), ENNReal.ofReal (-r * Real.log r)) *
        ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) (1 / Real.sqrt 2)).indicator
        (fun r ↦ ENNReal.ofReal (-r * Real.log r)) p.1)
        (hmeas_ind.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, lintegral_mul_const _ hmeas_ind]
    congr 1
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  calc ∫⁻ z in square, ENNReal.ofReal (-Real.log ‖z‖)
      ≤ (∫⁻ r in Set.Ioc (0 : ℝ) (1 / Real.sqrt 2), ENNReal.ofReal (-r * Real.log r)) *
          ENNReal.ofReal (2 * Real.pi) := hle_global.trans (hpolar.trans hprod).le
    _ ≤ ENNReal.ofReal ((1 + Real.log 2) / 8) * ENNReal.ofReal (2 * Real.pi) := by
        gcongr; exact lintegral_Ioc_mul_neg_log_le
    _ = ENNReal.ofReal ((Real.pi / 4) * (1 + Real.log 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + Real.log 2) / 8)]; congr 1; ring

private lemma neg_log_norm_nonneg_of_mem_square {z : ℂ} (hz : z ∈ square) :
    0 ≤ -Real.log ‖z‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · linarith [Real.log_nonpos (norm_nonneg z) (norm_lt_one_of_mem_square hz).le]

private lemma half_mul_log_two_le_neg_log_norm_of_mem_puncturedSquare {z : ℂ}
    (hz : z ∈ puncturedSquare) : (1 / 2) * Real.log 2 ≤ -Real.log ‖z‖ := by
  have hle : ‖z‖ ≤ 1 / Real.sqrt 2 := by
    simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square hz.1
  have hlog := Real.log_le_log (norm_pos_iff.mpr hz.2) hle
  rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num)] at hlog
  linarith

private lemma ae_mem_puncturedSquare_restrict_square :
    ∀ᵐ z ∂MeasureTheory.volume.restrict square, z ∈ puncturedSquare := by
  rw [ae_restrict_iff' measurableSet_square]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz0 hz
  exact ⟨hz, hz0⟩

/-- `z ↦ -Real.log ‖z‖` is integrable on `square` with respect to planar Lebesgue measure. -/
theorem integrableOn_neg_log_norm_square :
    IntegrableOn (fun z : ℂ ↦ -Real.log ‖z‖) square MeasureTheory.volume := by
  have hmeas : Measurable (fun z : ℂ ↦ -Real.log ‖z‖) :=
    (Real.measurable_log.comp continuous_norm.measurable).neg
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_square fun z hz ↦
    Real.eNorm_eq_ofReal (neg_log_norm_nonneg_of_mem_square hz)]
  exact lintegral_square_neg_log_norm_le.trans_lt ENNReal.ofReal_lt_top

/-- Two-sided bounds on `∫ z in square, -Real.log ‖z‖`. -/
theorem integral_square_neg_log_norm_bounds :
    (1 / 2) * Real.log 2 ≤ ∫ z in square, -Real.log ‖z‖ ∧
      ∫ z in square, -Real.log ‖z‖ ≤ (Real.pi / 4) * (1 + Real.log 2) := by
  refine ⟨?_, ?_⟩
  · have h1 := integral_mono_ae (integrable_const ((1 / 2) * Real.log 2))
      integrableOn_neg_log_norm_square
      (ae_mem_puncturedSquare_restrict_square.mono fun _ hz ↦
        half_mul_log_two_le_neg_log_norm_of_mem_puncturedSquare hz)
    simpa using h1
  · have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict square] fun z : ℂ ↦ -Real.log ‖z‖ :=
      (ae_restrict_mem measurableSet_square).mono fun _ hz ↦ neg_log_norm_nonneg_of_mem_square hz
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((ofReal_integral_eq_lintegral_ofReal integrableOn_neg_log_norm_square hnn).trans_le
        lintegral_square_neg_log_norm_le)

/-- `z ↦ -Real.log ‖z‖` is integrable with respect to Nakada's invariant probability measure
`nakadaMeasure`. -/
theorem integrable_neg_log_norm_nakadaMeasure :
    Integrable (fun z : ℂ ↦ -Real.log ‖z‖) nakadaMeasure := by
  have hmeas : Measurable (fun z : ℂ ↦ -Real.log ‖z‖) :=
    (Real.measurable_log.comp continuous_norm.measurable).neg
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, nakadaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ measurable_nakadaDensity.ennreal_ofReal hmeas.eNorm]
  have hle : ∫⁻ z in square, ENNReal.ofReal (nakadaDensity z) * ‖-Real.log ‖z‖‖ₑ ≤
      ENNReal.ofReal densityUpperConst * ∫⁻ z in square, ENNReal.ofReal (-Real.log ‖z‖) := by
    rw [← lintegral_const_mul _ hmeas.ennreal_ofReal]
    refine setLIntegral_mono (measurable_const.mul hmeas.ennreal_ofReal) fun z hz ↦ ?_
    rw [Real.eNorm_eq_ofReal (neg_log_norm_nonneg_of_mem_square hz)]
    gcongr; exact nakadaDensity_le_densityUpperConst z
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_square_neg_log_norm_le.trans_lt ENNReal.ofReal_lt_top))

/-- The **complex Hurwitz–Lévy constant** `B = ∫ z, -Real.log ‖z‖ ∂nakadaMeasure`, governing the
almost-everywhere exponential growth rate `lim_{n → ∞} (log ‖qₙ(z)‖) / n = B` of Hurwitz
convergent denominators. -/
noncomputable def levyConstant : ℝ := ∫ z, -Real.log ‖z‖ ∂nakadaMeasure

theorem levyConstant_def : levyConstant = ∫ z, -Real.log ‖z‖ ∂nakadaMeasure := rfl

/-- Explicit positive lower bound `(1 / 2) * Real.log 2 ≤ levyConstant`. -/
theorem half_mul_log_two_le_levyConstant : (1 / 2) * Real.log 2 ≤ levyConstant := by
  rw [levyConstant_def]
  have hae : ∀ᵐ z ∂nakadaMeasure, (1 / 2) * Real.log 2 ≤ -Real.log ‖z‖ := by
    rw [ae_nakadaMeasure_eq]
    exact ae_mem_puncturedSquare_restrict_square.mono fun _ hz ↦
      half_mul_log_two_le_neg_log_norm_of_mem_puncturedSquare hz
  simpa using integral_mono_ae (integrable_const ((1 / 2) * Real.log 2))
    integrable_neg_log_norm_nakadaMeasure hae

/-- Explicit upper bound `levyConstant ≤ (Real.pi * densityUpperConst / 4) * (1 + Real.log 2)`. -/
theorem levyConstant_le :
    levyConstant ≤ (Real.pi * densityUpperConst / 4) * (1 + Real.log 2) := by
  rw [levyConstant_def, nakadaMeasure_def, integral_withDensity_eq_integral_toReal_smul
    measurable_nakadaDensity.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmeas_log : Measurable (fun z : ℂ ↦ -Real.log ‖z‖) :=
    (Real.measurable_log.comp continuous_norm.measurable).neg
  have hle : ∀ᵐ z ∂MeasureTheory.volume.restrict square,
      (ENNReal.ofReal (nakadaDensity z)).toReal • (-Real.log ‖z‖) ≤
        densityUpperConst * (-Real.log ‖z‖) :=
    (ae_restrict_mem measurableSet_square).mono fun z hz ↦ by
      rw [ENNReal.toReal_ofReal (nakadaDensity_pos z).le, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (nakadaDensity_le_densityUpperConst z)
        (neg_log_norm_nonneg_of_mem_square hz)
  have hint_lhs : Integrable
      (fun z : ℂ ↦ (ENNReal.ofReal (nakadaDensity z)).toReal • (-Real.log ‖z‖))
      (MeasureTheory.volume.restrict square) :=
    (integrableOn_neg_log_norm_square.const_mul densityUpperConst).mono'
      (measurable_nakadaDensity.ennreal_ofReal.ennreal_toReal.smul hmeas_log).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_square).mono fun z hz ↦ by
        rw [ENNReal.toReal_ofReal (nakadaDensity_pos z).le, smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg (nakadaDensity_pos z).le
            (neg_log_norm_nonneg_of_mem_square hz))]
        exact mul_le_mul_of_nonneg_right (nakadaDensity_le_densityUpperConst z)
          (neg_log_norm_nonneg_of_mem_square hz))
  calc ∫ z in square, (ENNReal.ofReal (nakadaDensity z)).toReal • (-Real.log ‖z‖)
      ≤ ∫ z in square, densityUpperConst * (-Real.log ‖z‖) :=
        integral_mono_ae hint_lhs
          (integrableOn_neg_log_norm_square.const_mul densityUpperConst) hle
    _ = densityUpperConst * ∫ z in square, -Real.log ‖z‖ := integral_const_mul _ _
    _ ≤ densityUpperConst * ((Real.pi / 4) * (1 + Real.log 2)) :=
        mul_le_mul_of_nonneg_left integral_square_neg_log_norm_bounds.2 densityUpperConst_pos.le
    _ = (Real.pi * densityUpperConst / 4) * (1 + Real.log 2) := by ring

/-- Two-sided explicit bounds on `levyConstant`. -/
theorem levyConstant_bounds :
    (1 / 2) * Real.log 2 ≤ levyConstant ∧
      levyConstant ≤ (Real.pi * densityUpperConst / 4) * (1 + Real.log 2) :=
  ⟨half_mul_log_two_le_levyConstant, levyConstant_le⟩

/-- Strict positivity of the complex Hurwitz–Lévy constant `levyConstant`. -/
theorem levyConstant_pos : 0 < levyConstant :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    half_mul_log_two_le_levyConstant

/-- Birkhoff averages of `-Real.log ‖z‖` along `gaussMap`-orbits converge `nakadaMeasure`-almost
everywhere to `levyConstant`. -/
theorem ae_tendsto_birkhoffAverage_neg_log_norm_nakadaMeasure :
    ∀ᵐ z ∂nakadaMeasure,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ gaussMap (fun w : ℂ ↦ -Real.log ‖w‖) n z) atTop
        (𝓝 levyConstant) :=
  levyConstant_def ▸ ergodic_gaussMap_nakadaMeasure.ae_tendsto_birkhoffAverage_integral
    integrable_neg_log_norm_nakadaMeasure

/-- Birkhoff averages of `-Real.log ‖z‖` along `gaussMap`-orbits converge Lebesgue-almost
everywhere on `square` to `levyConstant`. -/
theorem ae_tendsto_birkhoffAverage_neg_log_norm :
    ∀ᵐ z ∂MeasureTheory.volume.restrict square,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ gaussMap (fun w : ℂ ↦ -Real.log ‖w‖) n z) atTop
        (𝓝 levyConstant) := by
  rw [← ae_nakadaMeasure_eq]; exact ae_tendsto_birkhoffAverage_neg_log_norm_nakadaMeasure

private lemma tendsto_birkhoffAverage_sub_div_log_norm_convDen {z : ℂ}
    (hz : z ∈ irrationalSquare) :
    Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ gaussMap (fun w : ℂ ↦ -Real.log ‖w‖) n z -
      Real.log ‖(convDen z n : ℂ)‖ / (n : ℝ)) atTop (𝓝 0) := by
  set C : ℝ := Real.log (1 / (1 - 1 / Real.sqrt 2))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds 0 hε)] with n hn1 hn_eps
  rw [Real.dist_eq, sub_zero] at hn_eps ⊢
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsum_eq : birkhoffSum gaussMap (fun w : ℂ ↦ -Real.log ‖w‖) n z =
      ∑ k ∈ Finset.range n, (-Real.log ‖rem z k‖) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [rem_of_mem_square hz.1 k]
  have hdiff : birkhoffAverage ℝ gaussMap (fun w : ℂ ↦ -Real.log ‖w‖) n z -
      Real.log ‖(convDen z n : ℂ)‖ / (n : ℝ) =
      (∑ k ∈ Finset.range n, (-Real.log ‖rem z k‖) - Real.log ‖(convDen z n : ℂ)‖) / (n : ℝ) := by
    rw [birkhoffAverage, smul_eq_mul, hsum_eq, inv_mul_eq_div, sub_div]
  rw [hdiff, abs_div, abs_of_pos hn_pos]
  have hbd := sum_neg_log_norm_rem_sub_log_norm_convDen
    (z := z) (n := n) fun k _ ↦ rem_ne_zero_of_not_isGaussianRational hz.2 k
  exact (div_le_div_of_nonneg_right hbd hn_pos.le).trans_lt (lt_of_le_of_lt (le_abs_self _) hn_eps)

/-- **Complex Hurwitz–Lévy Constant Theorem**: for planar Lebesgue-almost every `z ∈ square`,
`Real.log ‖(convDen z n : ℂ)‖ / n` converges to `levyConstant` as `n → ∞`. -/
theorem ae_tendsto_div_log_norm_convDen :
    ∀ᵐ z ∂MeasureTheory.volume.restrict square,
      Tendsto (fun n : ℕ ↦ Real.log ‖(convDen z n : ℂ)‖ / (n : ℝ)) atTop (𝓝 levyConstant) := by
  have hae_irr : ∀ᵐ z ∂MeasureTheory.volume.restrict square, z ∈ irrationalSquare := by
    rw [ae_restrict_iff' measurableSet_square]
    filter_upwards [compl_mem_ae_iff.mpr volume_square_diff_irrationalSquare] with z hz hsq
    exact by_contra fun hnot ↦ hz ⟨hsq, hnot⟩
  filter_upwards [ae_tendsto_birkhoffAverage_neg_log_norm, hae_irr] with z hbirk hirr
  simpa [sub_zero] using hbirk.sub (tendsto_birkhoffAverage_sub_div_log_norm_convDen hirr)

/-- Almost-everywhere convergence of `Real.log ‖(convDen z n : ℂ)‖ / n` to `levyConstant` with
respect to `nakadaMeasure`. -/
theorem ae_tendsto_div_log_norm_convDen_nakadaMeasure :
    ∀ᵐ z ∂nakadaMeasure,
      Tendsto (fun n : ℕ ↦ Real.log ‖(convDen z n : ℂ)‖ / (n : ℝ)) atTop (𝓝 levyConstant) := by
  rw [ae_nakadaMeasure_eq]; exact ae_tendsto_div_log_norm_convDen

/-- Existential form of the complex Hurwitz–Lévy constant theorem: there exists `B > 0` such that
`(1 / n) * Real.log ‖(convDen z n : ℂ)‖ → B` for Lebesgue-almost every `z ∈ square`. -/
theorem exists_pos_ae_tendsto_log_norm_convDen :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ z ∂MeasureTheory.volume.restrict square,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log ‖(convDen z n : ℂ)‖) atTop (𝓝 B) := by
  refine ⟨levyConstant, levyConstant_pos, ?_⟩
  filter_upwards [ae_tendsto_div_log_norm_convDen] with z hz
  simpa only [one_div, inv_mul_eq_div] using hz

/-! ### Non-vacuity and sharpness witnesses -/

/-- `nakadaMeasure` assigns strictly nontrivial probability in `(0, 1)` to
`cylinder 1 ![⟨3, 0⟩]`. -/
theorem nakadaMeasure_cylinder_one_three_witness :
    0 < nakadaMeasure.real (cylinder 1 ![⟨3, 0⟩]) ∧
      nakadaMeasure.real (cylinder 1 ![⟨3, 0⟩]) < 1 := by
  have hreg : ∀ b : GaussianInt, 8 ≤ b.norm → IsRegularPrefix 1 ![b] := fun b hb ↦
    isRegularPrefix_iff_interior_range_nonempty.mpr (by
      rw [range_one_eq_square_of_eight_le_norm hb, interior_square]
      exact ⟨0, by simp [Complex.mem_reProdIm]; norm_num⟩)
  have h3_pos : 0 < nakadaMeasure.real (cylinder 1 ![⟨3, 0⟩]) :=
    lt_of_lt_of_le (mul_pos densityLowerConst_pos (volume_real_cylinder_pos (hreg _ (by decide))))
      (nakadaMeasure_real_bounds_of_subset_square (cylinder_subset_square 1 ![⟨3, 0⟩])).1
  have h4_pos : 0 < nakadaMeasure.real (cylinder 1 ![⟨4, 0⟩]) :=
    lt_of_lt_of_le (mul_pos densityLowerConst_pos (volume_real_cylinder_pos (hreg _ (by decide))))
      (nakadaMeasure_real_bounds_of_subset_square (cylinder_subset_square 1 ![⟨4, 0⟩])).1
  have hdisj : Disjoint (cylinder 1 ![⟨3, 0⟩]) (cylinder 1 ![⟨4, 0⟩]) :=
    disjoint_cylinder fun h ↦ by have h0 := congrFun h 0; simp at h0
  have hsum_le : nakadaMeasure.real (cylinder 1 ![⟨3, 0⟩]) +
      nakadaMeasure.real (cylinder 1 ![⟨4, 0⟩]) ≤ 1 := by
    rw [← measureReal_union hdisj (measurableSet_cylinder 1 ![⟨4, 0⟩])]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
      (by simp [Measure.real])
  exact ⟨h3_pos, by linarith⟩

/-- Sharpness witness for the almost-everywhere quantifier in `ae_tendsto_div_log_norm_convDen`:
at `0 ∈ square`, `Real.log ‖(convDen 0 n : ℂ)‖ / n = 0` does not converge to `levyConstant`. -/
theorem not_tendsto_div_log_norm_convDen_zero :
    ¬ Tendsto (fun n : ℕ ↦ Real.log ‖(convDen (0 : ℂ) n : ℂ)‖ / (n : ℝ)) atTop
        (𝓝 levyConstant) := by
  have hpair : ∀ n : ℕ, (convDen (0 : ℂ) n = 0 ∨ convDen (0 : ℂ) n = 1) ∧
      (convPrevDen (0 : ℂ) n = 0 ∨ convPrevDen (0 : ℂ) n = 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨Or.inr (convDen_zero 0), Or.inl (convPrevDen_zero 0)⟩
    | succ n ih =>
      have hr : rem (0 : ℂ) n = 0 := by
        rw [rem_of_mem_square zero_mem_square]; exact Function.iterate_fixed gaussMap_zero n
      rw [convDen_succ, convPrevDen_succ, digit_succ_of_eq_zero hr, zero_mul, zero_add]
      exact ⟨ih.2, ih.1⟩
  have hzero : (fun n : ℕ ↦ Real.log ‖(convDen (0 : ℂ) n : ℂ)‖ / (n : ℝ)) = fun _ ↦ 0 :=
    funext fun n ↦ by
      rcases (hpair n).1 with h | h <;>
        simp [h, GaussianInt.toComplex_zero, GaussianInt.toComplex_one]
  rw [hzero]
  exact fun ht ↦ levyConstant_pos.ne' (tendsto_nhds_unique tendsto_const_nhds ht).symm

/-- Explicit Lyapunov exponent witness at the quadratic irrational fixed point
`√2 - 1 ∈ irrationalSquare`: `Real.log ‖(convDen (√2 - 1) n : ℂ)‖ / n → Real.log (√2 + 1)`. -/
theorem tendsto_div_log_norm_convDen_sqrt_two_sub_one :
    Tendsto (fun n : ℕ ↦ Real.log ‖(convDen ((Real.sqrt 2 - 1 : ℝ) : ℂ) n : ℂ)‖ / (n : ℝ))
      atTop (𝓝 (Real.log (Real.sqrt 2 + 1))) := by
  set z₀ : ℂ := ((Real.sqrt 2 - 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ irrationalSquare := sqrt_two_sub_one_mem_irrationalSquare
  have hfix : Function.IsFixedPt gaussMap z₀ := gaussMap_sqrt_two_sub_one
  have hval : -Real.log ‖z₀‖ = Real.log (Real.sqrt 2 + 1) := by
    have hnorm : ‖z₀‖ = Real.sqrt 2 - 1 := by
      dsimp only [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr one_lt_sqrt_two).le]
    have hinv : (Real.sqrt 2 - 1)⁻¹ = Real.sqrt 2 + 1 :=
      inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    rw [hnorm, ← Real.log_inv, hinv]
  have hbirk : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ gaussMap (fun w : ℂ ↦ -Real.log ‖w‖) n z₀)
      atTop (𝓝 (Real.log (Real.sqrt 2 + 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    rw [hfix.birkhoffAverage_eq ℝ _ (Nat.cast_ne_zero.mpr (by omega)), hval]
  simpa [sub_zero] using hbirk.sub (tendsto_birkhoffAverage_sub_div_log_norm_convDen hz₀)

end HurwitzContFract
