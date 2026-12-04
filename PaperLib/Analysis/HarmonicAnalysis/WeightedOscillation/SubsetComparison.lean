module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Doubling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted Layer-Cake Representation, Muckenhoupt Subset Comparison, and Exponential-Tail Moments

This module establishes the analytic tools linking exponential-tail distribution estimates to
weighted $L^p(\omega^{1-p})$ oscillation bounds for Muckenhoupt weights on Euclidean cubes:

1. **Weighted layer-cake representation**: expresses `∫⁻ x in E, g x ^ p * w x ∂μ` (and its
   real-valued `‖f x‖ₑ ^ p` and Bochner-integral counterparts) via the `μ.withDensity w`
   distribution function over `(0, ∞)`.
2. **Exponential-tail moment integral**: evaluates
   `∫⁻ t in Ioi 0, ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(a * t)))` in closed form as
   `ENNReal.ofReal (p * Real.Gamma p / a ^ p)`.
3. **Muckenhoupt subset comparison on open and closed cubes**: derives explicit power-law subset
   comparison `(volume.withDensity ν) E / (volume.withDensity ν) Q ≤ 2 * (volume E / volume Q) ^ δ`
   on open cubes `ball c r` and closed cubes `closedBall c r` in `(ι → ℝ)` for every $A_p$
   (`1 < p`) and $A_1$ weight `ν`, via the embedding $A_p \subseteq A_\infty$ and the
   Hytönen–Pérez–Rela subset concentration inequality.
4. **Essential-infimum and dual-weight estimates for $A_1$ weights**, together with the general
   **exponential-decay-to-$L^p(\omega^{1-p})$ moment bound** turning a Lebesgue exponential tail
   bound on `ball c r` into a quantitative weighted $L^p(\omega^{1-p})$ bound.

## Main declarations

* `MeasureTheory.setLIntegral_rpow_mul_weight_eq_lintegral_distribution`,
  `MeasureTheory.setLIntegral_enorm_rpow_mul_weight_eq_lintegral_distribution`,
  `MeasureTheory.setIntegral_abs_rpow_mul_eq_integral_distribution`: weighted layer-cake formulas.
* `MeasureTheory.lintegral_Ioi_rpow_mul_exp_neg_mul`: exponential-tail moment evaluation via
  `Real.Gamma`.
* `MeasureTheory.IsMuckenhouptWeight.exists_subset_comparison_cube`,
  `MeasureTheory.IsMuckenhouptOne.exists_subset_comparison_cube`,
  `MeasureTheory.IsMuckenhouptWeight.exists_subset_comparison_closedCube`,
  `MeasureTheory.IsMuckenhouptOne.exists_subset_comparison_closedCube`: quantitative subset
  comparison on open and closed cubes in `(ι → ℝ)`.
* `MeasureTheory.IsMuckenhouptOne.isMuckenhouptWeight_rpow_one_sub`,
  `MeasureTheory.IsMuckenhouptOne.one_le_muckenhouptOneConst_volume`,
  `MeasureTheory.IsMuckenhouptOne.setLAverage_le_muckenhouptOneConst_mul_essInf`,
  `MeasureTheory.IsMuckenhouptOne.essInf_ball_pos`,
  `MeasureTheory.IsMuckenhouptOne.essInf_ball_lt_top`,
  `MeasureTheory.IsMuckenhouptOne.rpow_withDensity_rpow_one_sub_div_le_inv_essInf`: $A_1$ cube
  essential-infimum and dual-weight bounds.
* `MeasureTheory.rpow_setLIntegral_rpow_mul_weight_div_le_of_exp_decay`: general
  exponential-decay-to-$L^p(\omega^{1-p})$ moment bound on cubes.
* `MeasureTheory.lintegral_Ioi_rpow_mul_exp_neg_mul_one_one`,
  `MeasureTheory.subset_comparison_const_one`: concrete positive sanity witnesses.

## Source correspondence

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS, 2001 (Ch. 1); T. Hytönen, C. Pérez, and E. Rela,
  *Sharp reverse Hölder property for $A_\infty$ weights on spaces of homogeneous type*,
  J. Funct. Anal. 263 (2012), 3883–3899; J. García-Cuerva, *Weighted $H^p$ spaces*,
  Dissertationes Math. 162 (1979), 1–63.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Weighted Layer-Cake Representation -/

section WeightedLayerCake

variable {α : Type*} [MeasurableSpace α]

/-- Weighted layer-cake representation for an `ℝ≥0∞`-valued function: for any `w` that is
`AEMeasurable` with respect to `μ`, measurable set `E`, `g` that is `AEMeasurable` on
`μ.restrict E`, and `0 < p`,
`∫⁻ x in E, g x ^ p * w x ∂μ =
  ∫⁻ t in Ioi 0, ENNReal.ofReal (p * t ^ (p - 1)) * (μ.withDensity w) {x ∈ E | ofReal t < g x}`. -/
theorem setLIntegral_rpow_mul_weight_eq_lintegral_distribution (μ : Measure α) {w : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) {E : Set α} (hE : MeasurableSet E) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict E)) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x in E, g x ^ p * w x ∂μ =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) * (μ.withDensity w) {x ∈ E | ENNReal.ofReal t < g x} := by
  have hg_ac : AEMeasurable g ((μ.restrict E).withDensity w) :=
    hg.mono_ac (withDensity_absolutelyContinuous (μ.restrict E) w)
  have hdens : ∫⁻ x in E, g x ^ p * w x ∂μ = ∫⁻ x, g x ^ p ∂((μ.restrict E).withDensity w) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.restrict (hg.pow_const p)]
    exact lintegral_congr fun x ↦ mul_comm _ _
  rw [hdens, TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul _ hg_ac hp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hmeas_eq :
      ((μ.restrict E).withDensity w) {x | ENNReal.ofReal t < g x} =
        (μ.withDensity w) {x ∈ E | ENNReal.ofReal t < g x} := by
    rw [← restrict_withDensity hE, Measure.restrict_apply' hE]
    congr 1
    ext x
    simp [and_comm]
  rw [hmeas_eq, ENNReal.ofReal_mul hp.le]
  ring

/-- Weighted layer-cake representation for the extended norm of a real-valued function `f` that is
`AEStronglyMeasurable` on `μ.restrict E`. -/
theorem setLIntegral_enorm_rpow_mul_weight_eq_lintegral_distribution (μ : Measure α)
    {w : α → ℝ≥0∞} (hw : AEMeasurable w μ) {E : Set α} (hE : MeasurableSet E) {f : α → ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict E)) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x in E, ‖f x‖ₑ ^ p * w x ∂μ =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) *
          (μ.withDensity w) {x ∈ E | ENNReal.ofReal t < ‖f x‖ₑ} :=
  setLIntegral_rpow_mul_weight_eq_lintegral_distribution μ hw hE hf.eNorm hp

/-- Bochner-integral weighted layer-cake representation: if `w` is a.e. finite and `AEMeasurable`,
`E` is measurable, `f` is `AEStronglyMeasurable` on `μ.restrict E`, `0 < p`, and
`fun x ↦ |f x| ^ p * (w x).toReal` is integrable on `E`, then
`∫ x in E, |f x| ^ p * (w x).toReal ∂μ =
  ∫ t in Ioi 0, p * t ^ (p - 1) * (μ.withDensity w).real {x ∈ E | t < |f x|}`. -/
theorem setIntegral_abs_rpow_mul_eq_integral_distribution (μ : Measure α) {w : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hw_fin : ∀ᵐ x ∂μ, w x < ∞) {E : Set α} (hE : MeasurableSet E)
    {f : α → ℝ} (hf : AEStronglyMeasurable f (μ.restrict E)) {p : ℝ} (hp : 0 < p)
    (hint : IntegrableOn (fun x ↦ |f x| ^ p * (w x).toReal) E μ) :
    ∫ x in E, |f x| ^ p * (w x).toReal ∂μ =
      ∫ t in Ioi (0 : ℝ),
        p * t ^ (p - 1) * (μ.withDensity w).real {x ∈ E | t < |f x|} := by
  have hlhs_nn : 0 ≤ᵐ[μ.restrict E] fun x ↦ |f x| ^ p * (w x).toReal :=
    .of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ENNReal.toReal_nonneg
  have hofReal_eq : (fun x ↦ ENNReal.ofReal (|f x| ^ p * (w x).toReal)) =ᵐ[μ.restrict E]
      fun x ↦ ‖f x‖ₑ ^ p * w x := by
    filter_upwards [ae_restrict_of_ae hw_fin] with x hx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_toReal hx.ne]
  have hlint_eq : ∫⁻ x in E, ENNReal.ofReal (|f x| ^ p * (w x).toReal) ∂μ =
      ∫⁻ x in E, ‖f x‖ₑ ^ p * w x ∂μ := lintegral_congr_ae hofReal_eq
  have hlint_lt_top : ∫⁻ x in E, ‖f x‖ₑ ^ p * w x ∂μ < ∞ := by
    rw [← hlint_eq]
    exact hint.lintegral_lt_top
  have hlevel_eq : ∀ t ∈ Ioi (0 : ℝ),
      {x ∈ E | ENNReal.ofReal t < ‖f x‖ₑ} = {x ∈ E | t < |f x|} := fun t (ht : 0 < t) ↦ by
    ext x
    simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    refine and_congr_right fun _ ↦ ?_
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
  have hlevel_fin : ∀ t ∈ Ioi (0 : ℝ), (μ.withDensity w) {x ∈ E | t < |f x|} ≠ ∞ := by
    intro t (ht : 0 < t)
    have htp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (t ^ p) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht p)
    have hcheb : ENNReal.ofReal (t ^ p) * (μ.withDensity w) {x ∈ E | t < |f x|} ≤
        ∫⁻ x in E, ‖f x‖ₑ ^ p * w x ∂μ := by
      have hmeas_eq : (μ.withDensity w) {x ∈ E | t < |f x|} =
          ((μ.restrict E).withDensity w) {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
        rw [← restrict_withDensity hE, Measure.restrict_apply' hE, ← hlevel_eq t ht]
        congr 1; ext x; simp [and_comm]
      have hmarkov : ENNReal.ofReal (t ^ p) *
            ((μ.restrict E).withDensity w) {x | ENNReal.ofReal (t ^ p) ≤ ‖f x‖ₑ ^ p} ≤
          ∫⁻ x, ‖f x‖ₑ ^ p ∂((μ.restrict E).withDensity w) :=
        mul_meas_ge_le_lintegral₀
          ((hf.eNorm.pow_const p).mono_ac (withDensity_absolutelyContinuous _ _)) _
      have hinc : {x | ENNReal.ofReal t < ‖f x‖ₑ} ⊆
          {x | ENNReal.ofReal (t ^ p) ≤ ‖f x‖ₑ ^ p} := fun x hx ↦ by
        rw [mem_ofPred_eq] at hx ⊢
        rw [← ENNReal.ofReal_rpow_of_nonneg ht.le hp.le]
        exact ENNReal.rpow_le_rpow hx.le hp.le
      have hdens : ∫⁻ x, ‖f x‖ₑ ^ p ∂((μ.restrict E).withDensity w) =
          ∫⁻ x in E, ‖f x‖ₑ ^ p * w x ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hw.restrict (hf.eNorm.pow_const p)]
        exact lintegral_congr fun x ↦ mul_comm _ _
      rw [hmeas_eq, ← hdens]
      exact (mul_le_mul_right (measure_mono hinc) _).trans hmarkov
    exact fun htop ↦ (hlint_lt_top.ne (top_le_iff.mp (by
      simpa [htop, ENNReal.mul_top htp_pos.ne'] using hcheb)))
  have hdist_meas : Measurable fun t : ℝ ↦ (μ.withDensity w) {x ∈ E | t < |f x|} :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hx ↦ ⟨hx.1, h.trans_lt hx.2⟩
  have hrhs_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ p * t ^ (p - 1) * (μ.withDensity w).real {x ∈ E | t < |f x|})
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      hdist_meas.ennreal_toReal).aestronglyMeasurable
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ p * t ^ (p - 1) * (μ.withDensity w).real {x ∈ E | t < |f x|} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ht.le _)) measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hlhs_nn hint.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hrhs_nn hrhs_meas, hlint_eq,
    setLIntegral_enorm_rpow_mul_weight_eq_lintegral_distribution μ hw hE hf hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [hlevel_eq t ht, ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ht.le _)),
    measureReal_def, ENNReal.ofReal_toReal (hlevel_fin t ht)]

end WeightedLayerCake

/-! ### 2. Exponential-Tail Moment Integral via the Gamma Function -/

section ExponentialMoment

/-- Closed-form evaluation of the exponential-tail moment integral: for `0 < p` and `0 < a`,
`∫⁻ t in Ioi 0, ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(a * t))) =
  ENNReal.ofReal (p * Real.Gamma p / a ^ p)`. -/
theorem lintegral_Ioi_rpow_mul_exp_neg_mul {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(a * t))) =
      ENNReal.ofReal (p * Real.Gamma p / a ^ p) := by
  have hgamma : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (Real.Gamma p) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ Real.exp (-t) * t ^ (p - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
    rw [Real.Gamma_eq_integral hp,
      ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hp) hnn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hscale := TauCeti.setLIntegral_comp_mul_left_mul_rpow
    (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) ha measurableSet_Ioi (S := Ioi (0 : ℝ))
    (T := Ioi (0 : ℝ)) (fun s ↦ by simp [mul_pos_iff_of_pos_left ha]) (fun _ hs ↦ hs.le) (p - 1)
  rw [sub_add_cancel, hgamma] at hscale
  have hrewrite :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(a * t))) =
        ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(a * t))) * ENNReal.ofReal (t ^ (p - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ht.le _)),
      ENNReal.ofReal_mul hp.le, mul_assoc, mul_comm (ENNReal.ofReal (t ^ (p - 1)))]
  rw [hrewrite, hscale, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
    ← ENNReal.ofReal_mul hp.le]
  congr 1
  rw [Real.rpow_neg ha.le]
  field_simp [(Real.rpow_pos_of_pos ha p).ne']

/-- Concrete witness at `p = 1` and `a = 1`: the exponential-tail moment integral equals `1`. -/
theorem lintegral_Ioi_rpow_mul_exp_neg_mul_one_one :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((1 : ℝ) * t ^ ((1 : ℝ) - 1) * Real.exp (-((1 : ℝ) * t))) = 1 := by
  rw [lintegral_Ioi_rpow_mul_exp_neg_mul one_pos one_pos, Real.Gamma_one, Real.one_rpow,
    mul_one, div_one, ENNReal.ofReal_one]

end ExponentialMoment

/-! ### 3. Explicit Subset Comparison for Muckenhoupt Weights on Cubes -/

section SubsetComparison

variable {ι : Type*} [Fintype ι]

private lemma closedBall_sdiff_ball_volume_eq_zero (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (ι → ℝ)) (closedBall c r \ ball c r) = 0 := by
  rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, Real.volume_pi_closedBall c hr.le, Real.volume_pi_ball c hr, tsub_self]

private lemma subset_comparison_closedBall_of_ball {ν : (ι → ℝ) → ℝ≥0∞} {C : ℝ≥0∞} {δ : ℝ}
    (hopen : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ι → ℝ)}, MeasurableSet E → E ⊆ ball c r →
      (volume.withDensity ν) E / (volume.withDensity ν) (ball c r) ≤
        C * (volume E / volume (ball c r)) ^ δ)
    (c : ι → ℝ) {r : ℝ} (hr : 0 < r) {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    (hEc : E ⊆ closedBall c r) :
    (volume.withDensity ν) E / (volume.withDensity ν) (closedBall c r) ≤
      C * (volume E / volume (closedBall c r)) ^ δ := by
  have hnull : (volume : Measure (ι → ℝ)) (closedBall c r \ ball c r) = 0 :=
    closedBall_sdiff_ball_volume_eq_zero c hr
  have hball_ae : closedBall c r =ᵐ[volume] ball c r :=
    MeasureTheory.ae_eq_set.mpr ⟨hnull,
      measure_mono_null (sdiff_eq_empty.mpr Metric.ball_subset_closedBall).subset measure_empty⟩
  have hE_ae : E =ᵐ[volume] E ∩ ball c r := by
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) hnull
      exact ⟨hEc hx.1, fun hxb ↦ hx.2 ⟨hx.1, hxb⟩⟩
    · exact measure_mono_null (sdiff_eq_empty.mpr inter_subset_left).subset measure_empty
  have hac : volume.withDensity ν ≪ volume := withDensity_absolutelyContinuous volume ν
  rw [measure_congr (hE_ae.filter_mono hac.ae_le), measure_congr (hball_ae.filter_mono hac.ae_le),
    measure_congr hE_ae, measure_congr hball_ae]
  exact hopen c hr (hE.inter measurableSet_ball) inter_subset_right

/-- **Explicit subset comparison on open cubes for $A_p$ weights (`1 < p`)**: for any
`IsMuckenhouptWeight volume p ν` on `(ι → ℝ)`, there exists `δ > 0` (independent of the cube and
subset) such that every measurable `E ⊆ ball c r` (`0 < r`) satisfies
`(volume.withDensity ν) E / (volume.withDensity ν) (ball c r) ≤
  2 * (volume E / volume (ball c r)) ^ δ`. -/
theorem IsMuckenhouptWeight.exists_subset_comparison_cube {p : ℝ} (hp : 1 < p)
    {ν : (ι → ℝ) → ℝ≥0∞} (hν : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) p ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ι → ℝ)},
      MeasurableSet E → E ⊆ ball c r →
        (volume.withDensity ν) E / (volume.withDensity ν) (ball c r) ≤
          2 * (volume E / volume (ball c r)) ^ δ := by
  have hfw : IsFujiiWilsonWeight (volume : Measure (ι → ℝ)) ν := hν.isFujiiWilsonWeight hp
  refine ⟨1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume ν).toReal), ?_,
    fun c r hr E hE hEB ↦ hfw.withDensity_div_le_of_subset_hpr hr hE hEB⟩
  have hA0 : 0 ≤ (fujiiWilsonConst volume ν).toReal := ENNReal.toReal_nonneg
  positivity

/-- **Explicit subset comparison on open cubes for $A_1$ weights**: for any
`IsMuckenhouptOne volume ν` on `(ι → ℝ)`, there exists `δ > 0` such that every measurable
`E ⊆ ball c r` (`0 < r`) satisfies
`(volume.withDensity ν) E / (volume.withDensity ν) (ball c r) ≤
  2 * (volume E / volume (ball c r)) ^ δ`. -/
theorem IsMuckenhouptOne.exists_subset_comparison_cube {ν : (ι → ℝ) → ℝ≥0∞}
    (hν : IsMuckenhouptOne (volume : Measure (ι → ℝ)) ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ι → ℝ)},
      MeasurableSet E → E ⊆ ball c r →
        (volume.withDensity ν) E / (volume.withDensity ν) (ball c r) ≤
          2 * (volume E / volume (ball c r)) ^ δ :=
  (hν.isMuckenhouptWeight one_lt_two).exists_subset_comparison_cube one_lt_two

/-- **Explicit subset comparison on closed cubes for $A_p$ weights (`1 < p`)**: for any
`IsMuckenhouptWeight volume p ν` on `(ι → ℝ)`, there exists `δ > 0` such that every measurable
`E ⊆ closedBall c r` (`0 < r`) satisfies
`(volume.withDensity ν) E / (volume.withDensity ν) (closedBall c r) ≤
  2 * (volume E / volume (closedBall c r)) ^ δ`. -/
theorem IsMuckenhouptWeight.exists_subset_comparison_closedCube {p : ℝ} (hp : 1 < p)
    {ν : (ι → ℝ) → ℝ≥0∞} (hν : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) p ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ι → ℝ)},
      MeasurableSet E → E ⊆ closedBall c r →
        (volume.withDensity ν) E / (volume.withDensity ν) (closedBall c r) ≤
          2 * (volume E / volume (closedBall c r)) ^ δ := by
  obtain ⟨δ, hδ, hopen⟩ := hν.exists_subset_comparison_cube hp
  exact ⟨δ, hδ, fun c _ hr _ hE hEc ↦ subset_comparison_closedBall_of_ball hopen c hr hE hEc⟩

/-- **Explicit subset comparison on closed cubes for $A_1$ weights**: for any
`IsMuckenhouptOne volume ν` on `(ι → ℝ)`, there exists `δ > 0` such that every measurable
`E ⊆ closedBall c r` (`0 < r`) satisfies
`(volume.withDensity ν) E / (volume.withDensity ν) (closedBall c r) ≤
  2 * (volume E / volume (closedBall c r)) ^ δ`. -/
theorem IsMuckenhouptOne.exists_subset_comparison_closedCube {ν : (ι → ℝ) → ℝ≥0∞}
    (hν : IsMuckenhouptOne (volume : Measure (ι → ℝ)) ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ι → ℝ)},
      MeasurableSet E → E ⊆ closedBall c r →
        (volume.withDensity ν) E / (volume.withDensity ν) (closedBall c r) ≤
          2 * (volume E / volume (closedBall c r)) ^ δ :=
  (hν.isMuckenhouptWeight one_lt_two).exists_subset_comparison_closedCube one_lt_two

/-- Concrete witness: the constant weight `1` satisfies subset comparison with `C* = 1` and
`δ = 1`. -/
theorem subset_comparison_const_one (c : ι → ℝ) (r : ℝ) (E : Set (ι → ℝ)) :
    (volume.withDensity (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞))) E /
        (volume.withDensity (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞))) (ball c r) ≤
      ENNReal.ofReal 1 * (volume E / volume (ball c r)) ^ (1 : ℝ) := by
  simp

end SubsetComparison

/-! ### 4. $A_1$ Essential-Infimum Bounds and Exponential-Decay-to-$L^p(\omega^{1-p})$ Moments -/

section A1DualAndEssInf

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If `w` is an $A_1(\mu)$ weight and `1 < p`, then the dual-style power weight `w ^ (1 - p)` is
an $A_p(\mu)$ weight (since `w ∈ A_1 ⊆ A_{p'}` and `-(1 / (p' - 1)) = 1 - p`). -/
theorem IsMuckenhouptOne.isMuckenhouptWeight_rpow_one_sub {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptWeight μ p (fun x ↦ w x ^ (1 - p)) := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hmul1 : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hexp : -(1 / (q - 1)) = 1 - p := by
    have : 1 / (q - 1) = p - 1 := by field_simp [hq1.ne']; linarith
    linarith
  have hw_parts := isMuckenhouptOne_iff.mp hw
  have hwq : IsMuckenhouptWeight μ q w := hw.isMuckenhouptWeight hq
  simpa only [hexp] using (isMuckenhouptWeight_dual_iff hpq.symm hw_parts.1 hw_parts.2.1).mpr hwq

end A1DualAndEssInf

section ExpDecayMoment

variable {ι : Type*} [Fintype ι]

/-- Every $A_1$ weight on `(ι → ℝ)` with Lebesgue measure has `[w]_{A_1} ≥ 1`. -/
theorem IsMuckenhouptOne.one_le_muckenhouptOneConst_volume {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) :
    1 ≤ muckenhouptOneConst (volume : Measure (ι → ℝ)) w := by
  have hw2 : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) 2 w := hw.isMuckenhouptWeight one_lt_two
  have hB_pos : (0 : ℝ≥0∞) < volume (ball (0 : ι → ℝ) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hwB_pos : 0 < (volume.withDensity w) (ball (0 : ι → ℝ) 1) := hw2.withDensity_ball_pos hB_pos
  have hwB_top : (volume.withDensity w) (ball (0 : ι → ℝ) 1) < ∞ :=
    hw2.withDensity_ball_lt_top one_lt_two one_pos measure_ball_lt_top
  have hw_ae := (isMuckenhouptOne_iff.mp hw).2.1
  have havg_ae : ∀ᵐ y ∂volume.restrict (ball (0 : ι → ℝ) 1),
      ⨍⁻ z in ball (0 : ι → ℝ) 1, w z ∂volume ≤ muckenhouptOneConst volume w * w y := by
    filter_upwards
      [ae_restrict_of_ae (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw_ae),
        ae_restrict_mem measurableSet_ball] with y hy hyB
    have hle : ⨍⁻ z in ball (0 : ι → ℝ) 1, w z ∂volume ≤
        TauCeti.uncenteredMaximalFunction volume w y := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction (volume : Measure (ι → ℝ)) w hyB
    exact hle.trans hy
  have hint : (volume.withDensity w) (ball (0 : ι → ℝ) 1) ≤
      muckenhouptOneConst volume w * (volume.withDensity w) (ball (0 : ι → ℝ) 1) := by
    calc (volume.withDensity w) (ball (0 : ι → ℝ) 1)
      _ = (⨍⁻ z in ball (0 : ι → ℝ) 1, w z ∂volume) * volume (ball (0 : ι → ℝ) 1) := by
          rw [setLAverage_eq, withDensity_apply _ measurableSet_ball,
            ENNReal.div_mul_cancel hB_pos.ne' measure_ball_lt_top.ne]
      _ = ∫⁻ _ in ball (0 : ι → ℝ) 1, ⨍⁻ z in ball (0 : ι → ℝ) 1, w z ∂volume ∂volume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in ball (0 : ι → ℝ) 1, muckenhouptOneConst volume w * w y ∂volume :=
          lintegral_mono_ae havg_ae
      _ = muckenhouptOneConst volume w * (volume.withDensity w) (ball (0 : ι → ℝ) 1) := by
          rw [lintegral_const_mul'' _ (isMuckenhouptOne_iff.mp hw).1.restrict,
            withDensity_apply _ measurableSet_ball]
  exact (ENNReal.mul_le_mul_iff_left hwB_pos.ne' hwB_top.ne).mp (by simpa only [one_mul] using hint)

/-- For an $A_1$ weight `w` on `(ι → ℝ)` and any open cube `ball c r`, the average of `w` on
`ball c r` is bounded by `[w]_{A_1} * essInf w (volume.restrict (ball c r))`. -/
theorem IsMuckenhouptOne.setLAverage_le_muckenhouptOneConst_mul_essInf {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (c : ι → ℝ) (r : ℝ) :
    ⨍⁻ y in ball c r, w y ∂volume ≤
      muckenhouptOneConst (volume : Measure (ι → ℝ)) w * essInf w (volume.restrict (ball c r)) := by
  have hA1 : 1 ≤ muckenhouptOneConst (volume : Measure (ι → ℝ)) w :=
    hw.one_le_muckenhouptOneConst_volume
  have hA_pos : muckenhouptOneConst (volume : Measure (ι → ℝ)) w ≠ 0 :=
    (zero_lt_one.trans_le hA1).ne'
  have hA_top : muckenhouptOneConst (volume : Measure (ι → ℝ)) w ≠ ∞ :=
    (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  have hw_ae := (isMuckenhouptOne_iff.mp hw).2.1
  have hdiv_ae : ∀ᵐ y ∂volume.restrict (ball c r),
      (⨍⁻ z in ball c r, w z ∂volume) / muckenhouptOneConst volume w ≤ w y := by
    filter_upwards
      [ae_restrict_of_ae (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw_ae),
        ae_restrict_mem measurableSet_ball] with y hy hyB
    have hle : ⨍⁻ z in ball c r, w z ∂volume ≤ TauCeti.uncenteredMaximalFunction volume w y := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction (volume : Measure (ι → ℝ)) w hyB
    exact ENNReal.div_le_of_le_mul' (hle.trans hy)
  have hess : (⨍⁻ z in ball c r, w z ∂volume) / muckenhouptOneConst volume w ≤
      essInf w (volume.restrict (ball c r)) :=
    le_essInf_of_ae_le _ hdiv_ae
  calc ⨍⁻ y in ball c r, w y ∂volume
    _ = muckenhouptOneConst volume w *
          ((⨍⁻ y in ball c r, w y ∂volume) / muckenhouptOneConst volume w) :=
        (ENNReal.mul_div_cancel hA_pos hA_top).symm
    _ ≤ muckenhouptOneConst volume w * essInf w (volume.restrict (ball c r)) :=
        mul_le_mul_right hess _

/-- For an $A_1$ weight `w` on `(ι → ℝ)` and any open cube `ball c r` (`0 < r`), the essential
infimum of `w` on `ball c r` is strictly positive. -/
theorem IsMuckenhouptOne.essInf_ball_pos {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < essInf w (volume.restrict (ball c r)) := by
  have hw2 : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) 2 w := hw.isMuckenhouptWeight one_lt_two
  have hB_pos : (0 : ℝ≥0∞) < volume (ball c r) := Metric.measure_ball_pos volume c hr
  have hwB_pos : 0 < (volume.withDensity w) (ball c r) := hw2.withDensity_ball_pos hB_pos
  have havg_pos : 0 < ⨍⁻ y in ball c r, w y ∂volume := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_pos hwB_pos.ne' measure_ball_lt_top.ne
  have hle := hw.setLAverage_le_muckenhouptOneConst_mul_essInf c r
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, mul_zero] at hle
  exact havg_pos.not_ge hle

/-- For an $A_1$ weight `w` on `(ι → ℝ)` and any open cube `ball c r` (`0 < r`), the essential
infimum of `w` on `ball c r` is finite. -/
theorem IsMuckenhouptOne.essInf_ball_lt_top {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    essInf w (volume.restrict (ball c r)) < ∞ := by
  have hw2 : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) 2 w := hw.isMuckenhouptWeight one_lt_two
  have hB_pos : (0 : ℝ≥0∞) < volume (ball c r) := Metric.measure_ball_pos volume c hr
  have hwB_top : (volume.withDensity w) (ball c r) < ∞ :=
    hw2.withDensity_ball_lt_top one_lt_two hr measure_ball_lt_top
  have hle : essInf w (volume.restrict (ball c r)) * volume (ball c r) ≤
      (volume.withDensity w) (ball c r) := by
    rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
    exact lintegral_mono_ae ae_essInf_le
  have hdiv : essInf w (volume.restrict (ball c r)) ≤
      (volume.withDensity w) (ball c r) / volume (ball c r) :=
    ENNReal.le_div_iff_mul_le (.inl hB_pos.ne') (.inl measure_ball_lt_top.ne) |>.mpr hle
  exact hdiv.trans_lt (ENNReal.div_lt_top hwB_top.ne hB_pos.ne')

/-- For an $A_1$ weight `w` on `(ι → ℝ)`, `1 < p`, and any open cube `ball c r` (`0 < r`),
`((volume.withDensity (fun x ↦ w x ^ (1 - p))) (ball c r) /
  (volume.withDensity w) (ball c r)) ^ (1 / p) ≤ (essInf w (volume.restrict (ball c r)))⁻¹`. -/
theorem IsMuckenhouptOne.rpow_withDensity_rpow_one_sub_div_le_inv_essInf {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {p : ℝ} (hp : 1 < p) (c : ι → ℝ)
    {r : ℝ} (hr : 0 < r) :
    ((volume.withDensity (fun x ↦ w x ^ (1 - p))) (ball c r) /
        (volume.withDensity w) (ball c r)) ^ (1 / p) ≤
      (essInf w (volume.restrict (ball c r)))⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hw2 : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) 2 w := hw.isMuckenhouptWeight one_lt_two
  have hB_pos : (0 : ℝ≥0∞) < volume (ball c r) := Metric.measure_ball_pos volume c hr
  have hwB_pos : 0 < (volume.withDensity w) (ball c r) := hw2.withDensity_ball_pos hB_pos
  have hwB_top : (volume.withDensity w) (ball c r) < ∞ :=
    hw2.withDensity_ball_lt_top one_lt_two hr measure_ball_lt_top
  have hw_ae := (isMuckenhouptOne_iff.mp hw).2.1
  have hpt : ∀ᵐ x ∂volume.restrict (ball c r),
      w x ^ (1 - p) ≤ essInf w (volume.restrict (ball c r)) ^ (-p) * w x := by
    filter_upwards [ae_restrict_of_ae hw_ae,
      ae_essInf_le (f := w) (μ := volume.restrict (ball c r))] with x ⟨hx0, hxtop⟩ hxinf
    have hsplit : w x ^ (1 - p) = w x ^ (-p) * w x := by
      rw [show (1 : ℝ) - p = -p + 1 by ring, ENNReal.rpow_add _ _ hx0.ne' hxtop.ne,
        ENNReal.rpow_one]
    have hrpow : w x ^ (-p) ≤ essInf w (volume.restrict (ball c r)) ^ (-p) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxinf hp_pos.le)
    rw [hsplit]
    exact mul_le_mul_left hrpow (w x)
  have hν_le : (volume.withDensity (fun x ↦ w x ^ (1 - p))) (ball c r) ≤
      essInf w (volume.restrict (ball c r)) ^ (-p) * (volume.withDensity w) (ball c r) := by
    rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball,
      ← lintegral_const_mul'' _ (isMuckenhouptOne_iff.mp hw).1.restrict]
    exact lintegral_mono_ae hpt
  have hdiv : (volume.withDensity (fun x ↦ w x ^ (1 - p))) (ball c r) /
      (volume.withDensity w) (ball c r) ≤ essInf w (volume.restrict (ball c r)) ^ (-p) :=
    (ENNReal.div_le_iff hwB_pos.ne' hwB_top.ne).mpr hν_le
  calc ((volume.withDensity (fun x ↦ w x ^ (1 - p))) (ball c r) /
        (volume.withDensity w) (ball c r)) ^ (1 / p)
    _ ≤ (essInf w (volume.restrict (ball c r)) ^ (-p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hdiv (by positivity)
    _ = essInf w (volume.restrict (ball c r)) ^ (-1 : ℝ) := by
        rw [← ENNReal.rpow_mul, neg_mul, mul_one_div_cancel hp_pos.ne']
    _ = (essInf w (volume.restrict (ball c r)))⁻¹ := ENNReal.rpow_neg_one _

private lemma real_exp_decay_moment_const_eq {A m M C₁ C₂ C_star δ p : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hM : 0 < M) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC_star : 0 < C_star) (hδ : 0 < δ) (hp : 0 < p) :
    m⁻¹ * (C_star * C₁ ^ δ * (p * Real.Gamma p / (C₂ * δ / (A * m * M)) ^ p)) ^ (1 / p) =
      A * (C_star * p * Real.Gamma p) ^ (1 / p) * (C₁ ^ (δ / p) / (C₂ * δ)) * M := by
  have hG : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have ha : 0 < C₂ * δ / (A * m * M) := by positivity
  have hrearr :
      C_star * C₁ ^ δ * (p * Real.Gamma p / (C₂ * δ / (A * m * M)) ^ p) =
        (C_star * p * Real.Gamma p) * C₁ ^ δ / (C₂ * δ / (A * m * M)) ^ p := by ring
  rw [hrearr, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hC₁.le, ← Real.rpow_mul ha.le,
    mul_one_div_cancel hp.ne', Real.rpow_one, mul_one_div]
  field_simp [hm.ne', hC₂.ne', hδ.ne', hA.ne', hM.ne']

/-- **General exponential-decay-to-$L^p(\omega^{1-p})$ moment bound on cubes**:
if `w` is an $A_1$ weight on `(ι → ℝ)`, `1 < p`, `g` satisfies an exponential Lebesgue tail decay
estimate on `ball c r` (`0 < r`) with parameters `C₁, C₂, M > 0` scaled by
`[w]_{A_1} * essInf_Q w`, and the dual power weight `ν := fun x ↦ w x ^ (1 - p)` satisfies subset
comparison on `ball c r` with constants `C_star, δ > 0`, then the normalized weighted `L^p` moment
`((∫⁻ x in ball c r, g x ^ p * w x ^ (1 - p) ∂volume) /
  (volume.withDensity w) (ball c r)) ^ (1 / p)`
is bounded by
`ENNReal.ofReal ([w]_{A_1}.toReal * (C_star * p * Real.Gamma p) ^ (1 / p) *
  (C₁ ^ (δ / p) / (C₂ * δ)) * M)`. -/
theorem rpow_setLIntegral_rpow_mul_weight_div_le_of_exp_decay
    {w g : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w)
    {c : ι → ℝ} {r : ℝ} (hr : 0 < r) (hg : AEMeasurable g (volume.restrict (ball c r)))
    {p C₁ C₂ C_star δ M : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC_star : 0 < C_star) (hδ : 0 < δ) (hM : 0 < M)
    (hdecay : ∀ lam : ℝ, 0 < lam →
      volume {x ∈ ball c r | ENNReal.ofReal lam < g x} ≤
        ENNReal.ofReal C₁ * volume (ball c r) *
          ENNReal.ofReal (Real.exp (-(C₂ * lam /
            ((muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
              (essInf w (volume.restrict (ball c r))).toReal * M)))))
    (hcomp : ∀ {E : Set (ι → ℝ)}, MeasurableSet E → E ⊆ ball c r →
      (volume.withDensity (fun x ↦ w x ^ (1 - p))) E /
          (volume.withDensity (fun x ↦ w x ^ (1 - p))) (ball c r) ≤
        ENNReal.ofReal C_star * (volume E / volume (ball c r)) ^ δ) :
    ((∫⁻ x in ball c r, g x ^ p * w x ^ (1 - p) ∂volume) /
        (volume.withDensity w) (ball c r)) ^ (1 / p) ≤
      ENNReal.ofReal ((muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
        (C_star * p * Real.Gamma p) ^ (1 / p) * (C₁ ^ (δ / p) / (C₂ * δ)) * M) := by
  let Q := ball c r
  let ν : (ι → ℝ) → ℝ≥0∞ := fun x ↦ w x ^ (1 - p)
  let A : ℝ := (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal
  let m : ℝ := (essInf w (volume.restrict Q)).toReal
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hA_pos : 0 < A := ENNReal.toReal_pos
    (zero_lt_one.trans_le hw.one_le_muckenhouptOneConst_volume).ne'
    (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  have hm_pos : 0 < m :=
    ENNReal.toReal_pos (hw.essInf_ball_pos c hr).ne' (hw.essInf_ball_lt_top c hr).ne
  have hQ_pos : (0 : ℝ≥0∞) < volume Q := Metric.measure_ball_pos volume c hr
  have hQ_top : volume Q < ∞ := measure_ball_lt_top
  have hν_wt : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) p ν :=
    hw.isMuckenhouptWeight_rpow_one_sub hp
  have hνQ_pos : 0 < (volume.withDensity ν) Q := hν_wt.withDensity_ball_pos hQ_pos
  have hνQ_top : (volume.withDensity ν) Q < ∞ :=
    hν_wt.withDensity_ball_lt_top hp hr hQ_top
  let g' : (ι → ℝ) → ℝ≥0∞ := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  have hg_ae : g =ᵐ[volume.restrict Q] g' := hg.ae_eq_mk
  have hlint_congr : ∫⁻ x in Q, g x ^ p * ν x ∂volume = ∫⁻ x in Q, g' x ^ p * ν x ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    rw [hx]
  let a : ℝ := C₂ * δ / (A * m * M)
  have ha_pos : 0 < a := by positivity
  have hdist_bound : ∀ t : ℝ, 0 < t →
      (volume.withDensity ν) {x ∈ Q | ENNReal.ofReal t < g' x} ≤
        (volume.withDensity ν) Q * ENNReal.ofReal (C_star * C₁ ^ δ * Real.exp (-(a * t))) := by
    intro t ht
    let E := {x ∈ Q | ENNReal.ofReal t < g' x}
    have hE_meas : MeasurableSet E :=
      measurableSet_ball.inter (measurableSet_lt measurable_const hg'_meas)
    have hE_sub : E ⊆ Q := fun _ hx ↦ hx.1
    have hvol_eq : volume E = volume {x ∈ Q | ENNReal.ofReal t < g x} := by
      have hset_ae : {x | ENNReal.ofReal t < g' x} =ᵐ[volume.restrict Q]
          {x | ENNReal.ofReal t < g x} := by
        filter_upwards [hg_ae] with x hx
        exact (congrArg (ENNReal.ofReal t < ·) hx.symm).to_iff
      have hres := measure_congr hset_ae
      rw [Measure.restrict_apply' measurableSet_ball,
        Measure.restrict_apply' measurableSet_ball] at hres
      change volume ({x | ENNReal.ofReal t < g' x} ∩ Q) =
        volume ({x | ENNReal.ofReal t < g x} ∩ Q) at hres
      have hs1 : {x | ENNReal.ofReal t < g' x} ∩ Q = E := by ext; simp [E, and_comm]
      have hs2 : {x | ENNReal.ofReal t < g x} ∩ Q = {x ∈ Q | ENNReal.ofReal t < g x} := by
        ext; simp [and_comm]
      rwa [hs1, hs2] at hres
    have hvol_div : volume E / volume Q ≤
        ENNReal.ofReal (C₁ * Real.exp (-(C₂ * t / (A * m * M)))) := by
      rw [hvol_eq, ENNReal.div_le_iff hQ_pos.ne' hQ_top.ne]
      calc volume {x ∈ Q | ENNReal.ofReal t < g x}
        _ ≤ ENNReal.ofReal C₁ * volume Q * ENNReal.ofReal (Real.exp (-(C₂ * t / (A * m * M)))) :=
            hdecay t ht
        _ = ENNReal.ofReal (C₁ * Real.exp (-(C₂ * t / (A * m * M)))) * volume Q := by
            rw [ENNReal.ofReal_mul hC₁.le]; ring
    have hν_div : (volume.withDensity ν) E / (volume.withDensity ν) Q ≤
        ENNReal.ofReal (C_star * C₁ ^ δ * Real.exp (-(a * t))) := by
      calc (volume.withDensity ν) E / (volume.withDensity ν) Q
        _ ≤ ENNReal.ofReal C_star * (volume E / volume Q) ^ δ := hcomp hE_meas hE_sub
        _ ≤ ENNReal.ofReal C_star *
              ENNReal.ofReal (C₁ * Real.exp (-(C₂ * t / (A * m * M)))) ^ δ :=
            mul_le_mul_right (ENNReal.rpow_le_rpow hvol_div hδ.le) _
        _ = ENNReal.ofReal (C_star * C₁ ^ δ * Real.exp (-(a * t))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) hδ.le,
              Real.mul_rpow hC₁.le (Real.exp_pos _).le, ← Real.exp_mul,
              ← ENNReal.ofReal_mul hC_star.le]
            congr 1
            have hexp : -(C₂ * t / (A * m * M)) * δ = -(a * t) := by dsimp [a]; ring
            rw [hexp, mul_assoc]
    exact ((ENNReal.div_le_iff hνQ_pos.ne' hνQ_top.ne).mp hν_div).trans_eq (mul_comm _ _)
  have hlint_le : ∫⁻ x in Q, g x ^ p * ν x ∂volume ≤
      (volume.withDensity ν) Q * ENNReal.ofReal (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p)) := by
    rw [hlint_congr, setLIntegral_rpow_mul_weight_eq_lintegral_distribution volume
      ((isMuckenhouptOne_iff.mp hw).1.pow_const _) measurableSet_ball hg'_meas.aemeasurable hp_pos]
    calc ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (p * t ^ (p - 1)) *
            (volume.withDensity ν) {x ∈ Q | ENNReal.ofReal t < g' x}
      _ ≤ ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (p * t ^ (p - 1)) *
              ((volume.withDensity ν) Q *
                ENNReal.ofReal (C_star * C₁ ^ δ * Real.exp (-(a * t)))) :=
          setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦
            mul_le_mul_right (hdist_bound t ht) _
      _ = ((volume.withDensity ν) Q * ENNReal.ofReal (C_star * C₁ ^ δ)) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(a * t))) := by
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hνQ_top.ne ENNReal.ofReal_ne_top)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          rw [ENNReal.ofReal_mul (mul_nonneg hC_star.le (Real.rpow_nonneg hC₁.le _)),
            ENNReal.ofReal_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _))]
          ring
      _ = (volume.withDensity ν) Q *
            ENNReal.ofReal (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p)) := by
          rw [lintegral_Ioi_rpow_mul_exp_neg_mul hp_pos ha_pos, mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hC_star.le (Real.rpow_nonneg hC₁.le _))]
  have hdiv_le : (∫⁻ x in Q, g x ^ p * ν x ∂volume) / (volume.withDensity w) Q ≤
      ((volume.withDensity ν) Q / (volume.withDensity w) Q) *
        ENNReal.ofReal (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p)) := by
    calc (∫⁻ x in Q, g x ^ p * ν x ∂volume) / (volume.withDensity w) Q
      _ ≤ ((volume.withDensity ν) Q *
            ENNReal.ofReal (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p))) /
          (volume.withDensity w) Q := ENNReal.div_le_div_right hlint_le _
      _ = ((volume.withDensity ν) Q / (volume.withDensity w) Q) *
            ENNReal.ofReal (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p)) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  have hinv_m : (essInf w (volume.restrict Q))⁻¹ = ENNReal.ofReal m⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_toReal (hw.essInf_ball_lt_top c hr).ne]
  have hG_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
  calc ((∫⁻ x in Q, g x ^ p * ν x ∂volume) / (volume.withDensity w) Q) ^ (1 / p)
    _ ≤ (((volume.withDensity ν) Q / (volume.withDensity w) Q) *
          ENNReal.ofReal (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hdiv_le (by positivity)
    _ = ((volume.withDensity ν) Q / (volume.withDensity w) Q) ^ (1 / p) *
          ENNReal.ofReal (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p)) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ (essInf w (volume.restrict Q))⁻¹ *
          ENNReal.ofReal ((C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p)) ^ (1 / p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        exact mul_le_mul_left (hw.rpow_withDensity_rpow_one_sub_div_le_inv_essInf hp c hr) _
    _ = ENNReal.ofReal (m⁻¹ * (C_star * C₁ ^ δ * (p * Real.Gamma p / a ^ p)) ^ (1 / p)) := by
        rw [hinv_m, ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (A * (C_star * p * Real.Gamma p) ^ (1 / p) *
          (C₁ ^ (δ / p) / (C₂ * δ)) * M) := by
        rw [real_exp_decay_moment_const_eq hA_pos hm_pos hM hC₁ hC₂ hC_star hδ hp_pos]

end ExpDecayMoment

end MeasureTheory

end
