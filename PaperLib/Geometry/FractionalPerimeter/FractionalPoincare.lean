module

public import PaperLib.Geometry.FractionalPerimeter.EllipticKernel
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial Rearrangement, Fractional Poincaré Inequality, and Radial Riesz Integrals

This module establishes reusable measure-theoretic and integral estimates for fractional perimeters
and Riesz kernels on `EuclideanSpace ℝ (Fin d)`:

1. **Radial rearrangement**: comparing the Riesz kernel integral
   `∫_{Ω \ E} ‖x - y‖ ^ (-(d + s)) dy` against the concentric ball replacement
   `∫_{Ω \ B_ρ(x)} ‖x - y‖ ^ (-(d + s)) dy` when `|Ω ∩ B_ρ(x)| = |Ω ∩ E|`, for both Lebesgue
   lower integrals (`MeasureTheory.setLIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq` and
   `MeasureTheory.setLIntegral_norm_sub_rpow_le_of_isOpen_measure_inter_ball_eq`) and Bochner
   integrals (`MeasureTheory.setIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq`).
2. **Indicator oscillation and fractional Poincaré inequality in a ball**: exact identity
   `MeasureTheory.setLIntegral_indicator_sub_average_eq` for
   `∫_{B_r(c)} |χ_E - (χ_E)_{B_r(c)}|`, the lower bound
   `MeasureTheory.min_measure_inter_measure_sdiff_le_setLIntegral_indicator_sub_average`, and the
   localized fractional Poincaré inequality
   `MeasureTheory.setLIntegral_indicator_sub_average_le_fractionalPerimeter`.
3. **Exact radial annulus and exterior-ball Riesz integrals**:
   `MeasureTheory.integrableOn_norm_sub_rpow_annulus`,
   `MeasureTheory.setIntegral_norm_sub_rpow_annulus`, and
   `MeasureTheory.setIntegral_norm_sub_rpow_compl_ball`.

## Main declarations

* `MeasureTheory.setLIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq`
* `MeasureTheory.setLIntegral_norm_sub_rpow_le_of_isOpen_measure_inter_ball_eq`
* `MeasureTheory.setIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq`
* `MeasureTheory.setLIntegral_indicator_sub_average_eq`
* `MeasureTheory.min_measure_inter_measure_sdiff_le_setLIntegral_indicator_sub_average`
* `MeasureTheory.setLIntegral_indicator_sub_average_le_fractionalPerimeter`
* `MeasureTheory.integrableOn_norm_sub_rpow_annulus`
* `MeasureTheory.setIntegral_norm_sub_rpow_annulus`
* `MeasureTheory.setIntegral_norm_sub_rpow_compl_ball`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Radial Rearrangement Inequality -/

section Rearrangement

/-- Radial rearrangement inequality for the Riesz kernel `y ↦ ‖x - y‖ ^ (-(d + s))` (`d + s ≥ 0`)
on a measurable set `Ω` of finite measure: replacing `E` by a concentric ball `B_ρ(x)` (`ρ > 0`)
with `|Ω ∩ B_ρ(x)| = |Ω ∩ E|` does not increase the integral over `Ω \ E`. -/
theorem setLIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq
    {d : ℕ} {s : ℝ} {Ω E : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤) (hE : MeasurableSet E)
    (hρ : 0 < ρ) (hds : 0 ≤ (d : ℝ) + s)
    (heq : volume (Ω ∩ Metric.ball x ρ) = volume (Ω ∩ E)) :
    ∫⁻ y in Ω \ Metric.ball x ρ, ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) ≤
      ∫⁻ y in Ω \ E, ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : Ω \ Metric.ball x ρ = ∅ := by
      ext y
      simp [Subsingleton.elim y x, mem_ball_self hρ]
    rw [hempty]
    simp
  have hfin_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp hfin_pos
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x ρ
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s)))
  let c : ℝ≥0∞ := ENNReal.ofReal (ρ ^ (-((d : ℝ) + s)))
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hM_lt : volume (Ω ∩ B ∩ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_left.trans inter_subset_left)) hΩ_fin
  have hΩE_split : Ω ∩ E = (Ω ∩ B ∩ E) ∪ ((Ω ∩ E) \ B) := by
    ext y
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  have hΩB_split : Ω ∩ B = (Ω ∩ B ∩ E) ∪ ((Ω ∩ B) \ E) := by
    ext y
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  have hdisj_EB : Disjoint (Ω ∩ B ∩ E) ((Ω ∩ E) \ B) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1.2
  have hdisj_BE : Disjoint (Ω ∩ B ∩ E) ((Ω ∩ B) \ E) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hvol_EB : volume (Ω ∩ E) = volume (Ω ∩ B ∩ E) + volume ((Ω ∩ E) \ B) := by
    conv_lhs => rw [hΩE_split]
    exact measure_union hdisj_EB ((hΩ.inter hE).diff hB_meas)
  have hvol_BE : volume (Ω ∩ B) = volume (Ω ∩ B ∩ E) + volume ((Ω ∩ B) \ E) := by
    conv_lhs => rw [hΩB_split]
    exact measure_union hdisj_BE ((hΩ.inter hB_meas).diff hE)
  have hvol_sdiff : volume ((Ω ∩ E) \ B) = volume ((Ω ∩ B) \ E) := by
    have hsum : volume (Ω ∩ B ∩ E) + volume ((Ω ∩ B) \ E) =
        volume (Ω ∩ B ∩ E) + volume ((Ω ∩ E) \ B) := by
      rw [← hvol_BE, ← hvol_EB, heq]
    exact (WithTop.add_left_cancel hM_lt.ne hsum).symm
  have hle_EB : ∫⁻ y in (Ω ∩ E) \ B, f y ≤ c * volume ((Ω ∩ E) \ B) := by
    calc
      ∫⁻ y in (Ω ∩ E) \ B, f y ≤ ∫⁻ _ in (Ω ∩ E) \ B, c := by
        refine setLIntegral_mono' ((hΩ.inter hE).diff hB_meas) fun y hy ↦ ?_
        have hyB : ρ ≤ ‖x - y‖ := by
          rw [← dist_eq_norm, dist_comm, ← not_lt, ← mem_ball]
          exact hy.2
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hρ hyB (neg_nonpos.mpr hds))
      _ = c * volume ((Ω ∩ E) \ B) := setLIntegral_const _ _
  have hge_BE : c * volume ((Ω ∩ B) \ E) ≤ ∫⁻ y in (Ω ∩ B) \ E, f y := by
    have hne : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), y ≠ x :=
      compl_mem_ae_iff.mpr (measure_singleton x)
    calc
      c * volume ((Ω ∩ B) \ E) = ∫⁻ _ in (Ω ∩ B) \ E, c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in (Ω ∩ B) \ E, f y := by
        refine setLIntegral_mono_ae' ((hΩ.inter hB_meas).diff hE) ?_
        filter_upwards [hne] with y hy_ne hy_mem
        have hy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy_ne))
        have hy_lt : ‖x - y‖ ≤ ρ := by
          rw [← dist_eq_norm, dist_comm]
          exact (mem_ball.mp hy_mem.1.2).le
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hy_pos hy_lt (neg_nonpos.mpr hds))
  have hcomp_sdiff : ∫⁻ y in (Ω ∩ E) \ B, f y ≤ ∫⁻ y in (Ω ∩ B) \ E, f y :=
    hle_EB.trans (by rw [hvol_sdiff]; exact hge_BE)
  have hsplit_B : Ω \ B = (Ω \ (B ∪ E)) ∪ ((Ω ∩ E) \ B) := by
    ext y
    simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have hsplit_E : Ω \ E = (Ω \ (B ∪ E)) ∪ ((Ω ∩ B) \ E) := by
    ext y
    simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have hdisj1 : Disjoint (Ω \ (B ∪ E)) ((Ω ∩ E) \ B) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 (Or.inr h2.1.2)
  have hdisj2 : Disjoint (Ω \ (B ∪ E)) ((Ω ∩ B) \ E) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 (Or.inl h2.1.2)
  have hint_B : ∫⁻ y in Ω \ B, f y =
      (∫⁻ y in Ω \ (B ∪ E), f y) + (∫⁻ y in (Ω ∩ E) \ B, f y) := by
    rw [hsplit_B, Measure.restrict_union₀ hdisj1.aedisjoint
      ((hΩ.inter hE).diff hB_meas).nullMeasurableSet, lintegral_add_measure]
  have hint_E : ∫⁻ y in Ω \ E, f y =
      (∫⁻ y in Ω \ (B ∪ E), f y) + (∫⁻ y in (Ω ∩ B) \ E, f y) := by
    rw [hsplit_E, Measure.restrict_union₀ hdisj2.aedisjoint
      ((hΩ.inter hB_meas).diff hE).nullMeasurableSet, lintegral_add_measure]
  change (∫⁻ y in Ω \ B, f y) ≤ ∫⁻ y in Ω \ E, f y
  rw [hint_B, hint_E]
  exact add_le_add_right hcomp_sdiff _

/-- Radial rearrangement inequality for the Riesz kernel `y ↦ ‖x - y‖ ^ (-(d + s))` (`d + s ≥ 0`)
on an open set `Ω` of finite measure. -/
theorem setLIntegral_norm_sub_rpow_le_of_isOpen_measure_inter_ball_eq
    {d : ℕ} {s : ℝ} {Ω E : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hΩ_fin : volume Ω < ⊤) (hE : MeasurableSet E)
    (hρ : 0 < ρ) (hds : 0 ≤ (d : ℝ) + s)
    (heq : volume (Ω ∩ Metric.ball x ρ) = volume (Ω ∩ E)) :
    ∫⁻ y in Ω \ Metric.ball x ρ, ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) ≤
      ∫⁻ y in Ω \ E, ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) :=
  setLIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq
    hΩ.measurableSet hΩ_fin hE hρ hds heq

/-- Bochner-integral radial rearrangement inequality for `y ↦ ‖x - y‖ ^ (-(d + s))` (`d + s ≥ 0`)
on a measurable set `Ω` of finite measure when the kernel is integrable on `Ω \ E`. -/
theorem setIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq
    {d : ℕ} {s : ℝ} {Ω E : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤) (hE : MeasurableSet E)
    (hρ : 0 < ρ) (hds : 0 ≤ (d : ℝ) + s)
    (heq : volume (Ω ∩ Metric.ball x ρ) = volume (Ω ∩ E))
    (hint : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-((d : ℝ) + s))) (Ω \ E) volume) :
    ∫ y in Ω \ Metric.ball x ρ, ‖x - y‖ ^ (-((d : ℝ) + s)) ≤
      ∫ y in Ω \ E, ‖x - y‖ ^ (-((d : ℝ) + s)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖x - y‖ ^ (-((d : ℝ) + s))
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hg_meas : Measurable g := by
    dsimp only [g]
    fun_prop
  have hball_lt : volume (Ω \ Metric.ball x ρ) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hΩ_fin
  have hint_ball : IntegrableOn g (Ω \ Metric.ball x ρ) volume := by
    refine IntegrableOn.of_bound hball_lt hg_meas.aestronglyMeasurable
      (ρ ^ (-((d : ℝ) + s))) ?_
    filter_upwards [ae_restrict_mem (hΩ.diff measurableSet_ball)] with y hy
    have hyB : ρ ≤ ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm, ← not_lt, ← mem_ball]
      exact hy.2
    rw [Real.norm_of_nonneg (hg_nonneg y)]
    exact Real.rpow_le_rpow_of_nonpos hρ hyB (neg_nonpos.mpr hds)
  have hle_lint := setLIntegral_norm_sub_rpow_le_of_measure_inter_ball_eq
    hΩ hΩ_fin hE hρ hds heq
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ball (ae_of_all _ hg_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nonneg)] at hle_lint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg_nonneg)).mp hle_lint

end Rearrangement

/-! ### Indicator Oscillation and Fractional Poincaré Inequality in a Ball -/

section FractionalPoincare

/-- Exact `L¹` oscillation of the indicator of a measurable set `E` on a ball `Metric.ball c r`
(`r > 0`): `∫_{B_r(c)} |χ_E(x) - (χ_E)_{B_r(c)}| dx = 2 |E ∩ B_r(c)| |B_r(c) \ E| / |B_r(c)|`. -/
theorem setLIntegral_indicator_sub_average_eq
    {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.ball c r,
        ‖E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x -
          ⨍ y in Metric.ball c r, E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y‖ₑ =
      2 * volume (E ∩ Metric.ball c r) * volume (Metric.ball c r \ E) /
        volume (Metric.ball c r) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball c r
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  let avg : ℝ := ⨍ y in B, χ y
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hEB_meas : MeasurableSet (E ∩ B) := hE.inter hB_meas
  have hBE_meas : MeasurableSet (B \ E) := hB_meas.diff hE
  have hB_pos : 0 < volume B := measure_ball_pos volume c hr
  have hB_lt : volume B < ⊤ := measure_ball_lt_top
  have hB_real_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
  have hEB_lt : volume (E ∩ B) < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right) hB_lt
  have hBE_lt : volume (B \ E) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hB_lt
  have hB_eq : (E ∩ B) ∪ (B \ E) = B := by
    ext x
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint (E ∩ B) (B \ E) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
  have hvol_add : volume B = volume (E ∩ B) + volume (B \ E) := by
    conv_lhs => rw [← hB_eq]
    exact measure_union hdisj hBE_meas
  have hvol_real_add : (volume B).toReal = (volume (E ∩ B)).toReal + (volume (B \ E)).toReal := by
    rw [hvol_add, ENNReal.toReal_add hEB_lt.ne hBE_lt.ne]
  have havg_eq : avg = (volume (E ∩ B)).toReal / (volume B).toReal := by
    dsimp only [avg, χ]
    rw [setAverage_eq, smul_eq_mul, setIntegral_indicator hE]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      inter_comm B E, inv_mul_eq_div]
  have hone_sub_avg : 1 - avg = (volume (B \ E)).toReal / (volume B).toReal := by
    rw [havg_eq, one_sub_div hB_real_pos.ne', hvol_real_add, add_sub_cancel_left]
  have hval_EB : EqOn (fun x ↦ ‖χ x - avg‖ₑ) (fun _ ↦ volume (B \ E) / volume B) (E ∩ B) := by
    intro x hx
    have hx_ind : χ x = 1 := indicator_of_mem hx.1 _
    have hnonneg : 0 ≤ 1 - avg := by
      rw [hone_sub_avg]
      exact div_nonneg ENNReal.toReal_nonneg hB_real_pos.le
    dsimp only
    rw [hx_ind, Real.eNorm_of_nonneg hnonneg, hone_sub_avg,
      ENNReal.ofReal_div_of_pos hB_real_pos, ENNReal.ofReal_toReal hBE_lt.ne,
      ENNReal.ofReal_toReal hB_lt.ne]
  have hval_BE : EqOn (fun x ↦ ‖χ x - avg‖ₑ) (fun _ ↦ volume (E ∩ B) / volume B) (B \ E) := by
    intro x hx
    have hx_ind : χ x = 0 := indicator_of_notMem hx.2 _
    have hnonneg : 0 ≤ avg := by
      rw [havg_eq]
      exact div_nonneg ENNReal.toReal_nonneg hB_real_pos.le
    dsimp only
    rw [hx_ind, zero_sub, eNorm_neg, Real.eNorm_of_nonneg hnonneg, havg_eq,
      ENNReal.ofReal_div_of_pos hB_real_pos, ENNReal.ofReal_toReal hEB_lt.ne,
      ENNReal.ofReal_toReal hB_lt.ne]
  calc
    ∫⁻ x in B, ‖χ x - avg‖ₑ
        = (∫⁻ x in E ∩ B, ‖χ x - avg‖ₑ) + (∫⁻ x in B \ E, ‖χ x - avg‖ₑ) := by
      conv_lhs => rw [← hB_eq]
      rw [Measure.restrict_union₀ hdisj.aedisjoint hBE_meas.nullMeasurableSet,
        lintegral_add_measure]
    _ = (∫⁻ _ in E ∩ B, volume (B \ E) / volume B) +
          (∫⁻ _ in B \ E, volume (E ∩ B) / volume B) := by
      rw [setLIntegral_congr_fun hEB_meas hval_EB, setLIntegral_congr_fun hBE_meas hval_BE]
    _ = (volume (B \ E) / volume B) * volume (E ∩ B) +
          (volume (E ∩ B) / volume B) * volume (B \ E) := by
      rw [setLIntegral_const, setLIntegral_const]
    _ = 2 * volume (E ∩ B) * volume (B \ E) / volume B := by
      simp only [div_eq_mul_inv]
      ring

/-- Lower bound for the `L¹` oscillation of the indicator of a measurable set `E` on
`Metric.ball c r` (`r > 0`) by `min |E ∩ B_r(c)| |B_r(c) \ E|`. -/
theorem min_measure_inter_measure_sdiff_le_setLIntegral_indicator_sub_average
    {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    min (volume (E ∩ Metric.ball c r)) (volume (Metric.ball c r \ E)) ≤
      ∫⁻ x in Metric.ball c r,
        ‖E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x -
          ⨍ y in Metric.ball c r, E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y‖ₑ := by
  rw [setLIntegral_indicator_sub_average_eq hE c hr]
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball c r
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hBE_meas : MeasurableSet (B \ E) := hB_meas.diff hE
  have hB_pos : 0 < volume B := measure_ball_pos volume c hr
  have hB_lt : volume B < ⊤ := measure_ball_lt_top
  have hB_eq : (E ∩ B) ∪ (B \ E) = B := by
    ext x
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint (E ∩ B) (B \ E) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
  have hvol_add : volume B = volume (E ∩ B) + volume (B \ E) := by
    conv_lhs => rw [← hB_eq]
    exact measure_union hdisj hBE_meas
  refine (ENNReal.le_div_iff_mul_le (Or.inl hB_pos.ne') (Or.inl hB_lt.ne)).2 ?_
  change min (volume (E ∩ B)) (volume (B \ E)) * volume B ≤
    2 * volume (E ∩ B) * volume (B \ E)
  rw [hvol_add]
  rcases le_total (volume (E ∩ B)) (volume (B \ E)) with hle | hle
  · rw [min_eq_left hle]
    calc
      volume (E ∩ B) * (volume (E ∩ B) + volume (B \ E))
          ≤ volume (E ∩ B) * (volume (B \ E) + volume (B \ E)) := by gcongr
      _ = 2 * volume (E ∩ B) * volume (B \ E) := by ring
  · rw [min_eq_right hle]
    calc
      volume (B \ E) * (volume (E ∩ B) + volume (B \ E))
          ≤ volume (B \ E) * (volume (E ∩ B) + volume (E ∩ B)) := by gcongr
      _ = 2 * volume (E ∩ B) * volume (B \ E) := by ring

/-- Localized fractional Poincaré inequality in a centered ball `Metric.ball 0 r` (`d ≥ 1`,
`0 < α`, `r > 0`):
`∫_{B_r(0)} |χ_E(x) - (χ_E)_{B_r(0)}| dx ≤`
`  (2 ^ (d + α + 1) / |B_1(0)|) * r ^ α * Per_α(E; B_r(0))`. -/
theorem setLIntegral_indicator_sub_average_le_fractionalPerimeter
    {d : ℕ} (hd : 1 ≤ d) {α r : ℝ} (hα0 : 0 < α) (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x -
          ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
            E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y‖ₑ ≤
      ENNReal.ofReal
        (2 ^ ((d : ℝ) + α + 1) / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          r ^ α) *
        fractionalPerimeter α E (Metric.ball 0 r) := by
  rw [setLIntegral_indicator_sub_average_eq hE 0 hr]
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * r)
  have h2r_pos : 0 < 2 * r := by positivity
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdα_nonneg : 0 ≤ (d : ℝ) + α := by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hinter_bound :
      c⁻¹ ^ ((d : ℝ) + α) * volume (E ∩ B) * volume (B \ E) ≤
        fractionalPerimeter α E B := by
    have hker : ∀ y ∈ B \ E, ∀ x ∈ E ∩ B,
        c⁻¹ ^ ((d : ℝ) + α) ≤ (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + α) := by
      intro y hy x hx
      have hx_lt : ‖x‖ < r := by simpa [B, mem_ball_zero_iff] using hx.2
      have hy_lt : ‖y‖ < r := by simpa [B, mem_ball_zero_iff] using hy.1
      have hxy_le : ‖x - y‖ ≤ 2 * r := by
        calc
          ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ r + r := add_le_add hx_lt.le hy_lt.le
          _ = 2 * r := by ring
      refine ENNReal.rpow_le_rpow ?_ hdα_nonneg
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hxy_le)
    calc
      c⁻¹ ^ ((d : ℝ) + α) * volume (E ∩ B) * volume (B \ E)
          = ∫⁻ _ in B \ E, c⁻¹ ^ ((d : ℝ) + α) * volume (E ∩ B) := by
        rw [setLIntegral_const]
      _ = ∫⁻ _ in B \ E, ∫⁻ _ in E ∩ B, c⁻¹ ^ ((d : ℝ) + α) := by
        simp_rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B \ E, ∫⁻ x in E ∩ B, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + α) := by
        refine setLIntegral_mono' (measurableSet_ball.diff hE) fun y hy ↦ ?_
        exact setLIntegral_mono' (hE.inter measurableSet_ball) fun x hx ↦ hker y hy x hx
      _ = nonlocalInteraction α (E ∩ B) (B \ E) := by
        rw [nonlocalInteraction_def]
        simp only [hfin]
      _ ≤ nonlocalInteraction α (E ∩ B) Eᶜ :=
        nonlocalInteraction_mono Subset.rfl (Set.sdiff_subset_compl (s := B) (t := E))
      _ ≤ fractionalPerimeter α E B := by
        rw [fractionalPerimeter_def]
        exact le_self_add
  have hprod_bound :
      volume (E ∩ B) * volume (B \ E) ≤
        ENNReal.ofReal ((2 * r) ^ ((d : ℝ) + α)) * fractionalPerimeter α E B := by
    have hinv_mul : c ^ ((d : ℝ) + α) * c⁻¹ ^ ((d : ℝ) + α) = 1 := by
      rw [ENNReal.inv_rpow, ENNReal.mul_inv_cancel
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h2r_pos) hc_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hdα_nonneg hc_top)]
    calc
      volume (E ∩ B) * volume (B \ E)
          = c ^ ((d : ℝ) + α) * (c⁻¹ ^ ((d : ℝ) + α) * volume (E ∩ B) * volume (B \ E)) := by
        rw [← mul_assoc, ← mul_assoc, hinv_mul, one_mul]
      _ ≤ c ^ ((d : ℝ) + α) * fractionalPerimeter α E B := by gcongr
      _ = ENNReal.ofReal ((2 * r) ^ ((d : ℝ) + α)) * fractionalPerimeter α E B := by
        rw [← ENNReal.ofReal_rpow_of_pos h2r_pos]
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hden_pos : 0 < r ^ d * ω := mul_pos (pow_pos hr d) hω_pos
  have hball1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hvolB : volume B = ENNReal.ofReal (r ^ d * ω) := by
    change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) = ENNReal.ofReal (r ^ d * ω)
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr, hfin, hball1,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le d)]
  have hconst_real :
      2 * (2 * r) ^ ((d : ℝ) + α) / (r ^ d * ω) =
        2 ^ ((d : ℝ) + α + 1) / ω * r ^ α := by
    have h1 : (2 * r) ^ ((d : ℝ) + α) = 2 ^ ((d : ℝ) + α) * r ^ ((d : ℝ) + α) :=
      Real.mul_rpow zero_le_two hr.le
    have h2 : (r : ℝ) ^ d = r ^ (d : ℝ) := (Real.rpow_natCast r d).symm
    have h3 : (2 : ℝ) ^ ((d : ℝ) + α) * 2 = 2 ^ ((d : ℝ) + α + 1) := by
      conv_rhs => rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have h4 : r ^ ((d : ℝ) + α) / r ^ (d : ℝ) = r ^ α := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, add_neg_cancel_comm]
    rw [h1, h2]
    calc
      2 * (2 ^ ((d : ℝ) + α) * r ^ ((d : ℝ) + α)) / (r ^ (d : ℝ) * ω)
          = ((2 ^ ((d : ℝ) + α) * 2) / ω) * (r ^ ((d : ℝ) + α) / r ^ (d : ℝ)) := by ring
      _ = 2 ^ ((d : ℝ) + α + 1) / ω * r ^ α := by rw [h3, h4]
  have hconst_ennreal :
      2 * ENNReal.ofReal ((2 * r) ^ ((d : ℝ) + α)) / volume B =
        ENNReal.ofReal (2 ^ ((d : ℝ) + α + 1) / ω * r ^ α) := by
    rw [hvolB, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_div_of_pos hden_pos, hconst_real]
  calc
    2 * volume (E ∩ B) * volume (B \ E) / volume B
        = 2 * (volume (E ∩ B) * volume (B \ E)) / volume B := by rw [mul_assoc]
    _ ≤ 2 * (ENNReal.ofReal ((2 * r) ^ ((d : ℝ) + α)) * fractionalPerimeter α E B) /
          volume B := by gcongr
    _ = (2 * ENNReal.ofReal ((2 * r) ^ ((d : ℝ) + α)) / volume B) *
          fractionalPerimeter α E B := by
      simp only [div_eq_mul_inv]
      ring
    _ = ENNReal.ofReal (2 ^ ((d : ℝ) + α + 1) / ω * r ^ α) *
          fractionalPerimeter α E B := by rw [hconst_ennreal]

end FractionalPoincare

/-! ### Exact Radial Annulus and Exterior-Ball Riesz Integrals -/

section RadialRieszIntegrals

/-- Integrability of `y ↦ ‖x - y‖ ^ (-(d + s))` on the spherical annulus `ball x r \ ball x ρ`
for `s > 0` and `ρ > 0`. -/
theorem integrableOn_norm_sub_rpow_annulus
    {d : ℕ} {s : ℝ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IntegrableOn (fun y ↦ ‖x - y‖ ^ (-((d : ℝ) + s)))
      (Metric.ball x r \ Metric.ball x ρ) volume :=
  (integrableOn_norm_sub_rpow_compl_ball hs x hρ).mono_set (fun _ hy ↦ hy.2)

private theorem toSphere_real_univ_eq {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hd)
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (R := 1)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hint_pow : ∫ t in Ioo (0 : ℝ) 1, t ^ (d - 1) = (d : ℝ)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hd1_real : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast hd1
    rw [hd1, hd1_real, one_pow, zero_pow (by omega), sub_zero, one_div]
  rw [hfin, hint_pow] at h
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ
        = (d : ℝ) * ((d : ℝ)⁻¹ *
            (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
    _ = (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by rw [h]

private theorem setIntegral_norm_rpow_radial_set
    {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioi 0)
    (hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-((d : ℝ) + s)))
      {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ S} volume) :
    ∫ z in {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ S}, ‖z‖ ^ (-((d : ℝ) + s)) =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ t in S, t ^ (-1 - s) := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hd)
  let A : Set (EuclideanSpace ℝ (Fin d)) := {z | ‖z‖ ∈ S}
  have hA_meas : MeasurableSet A := hS_meas.preimage continuous_norm.measurable
  let f : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator (fun z ↦ ‖z‖ ^ (-((d : ℝ) + s)))
  have hf_int : Integrable f volume := hint.integrable_indicator hA_meas
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let ωS : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ
  have houter : EqOn
      (fun t : ℝ ↦ t ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          f (t • (u : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere)
      (S.indicator (fun t : ℝ ↦ ωS * t ^ (-1 - s))) (Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hnorm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖t • (u : EuclideanSpace ℝ (Fin d))‖ = t := fun u ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg ht_pos.le]
    by_cases htS : t ∈ S
    · have hmem : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          t • (u : EuclideanSpace ℝ (Fin d)) ∈ A := fun u ↦ by
        change ‖t • (u : EuclideanSpace ℝ (Fin d))‖ ∈ S
        rw [hnorm u]
        exact htS
      have hinner : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          f (t • (u : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere =
          ωS * t ^ (-((d : ℝ) + s)) := by
        have hcongr : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            f (t • (u : EuclideanSpace ℝ (Fin d))) = t ^ (-((d : ℝ) + s)) := fun u ↦ by
          simp only [f, indicator_of_mem (hmem u), hnorm u]
        simp_rw [hcongr]
        rw [integral_const, smul_eq_mul, measureReal_def]
        rfl
      have hpow : t ^ (d - 1) * t ^ (-((d : ℝ) + s)) = t ^ (-1 - s) := by
        rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one,
          ← Real.rpow_add ht_pos]
        congr 1
        ring
      dsimp only
      rw [indicator_of_mem htS, smul_eq_mul, hfin, hinner]
      calc
        t ^ (d - 1) * (ωS * t ^ (-((d : ℝ) + s)))
            = ωS * (t ^ (d - 1) * t ^ (-((d : ℝ) + s))) := by ring
        _ = ωS * t ^ (-1 - s) := by rw [hpow]
    · have hnot : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          t • (u : EuclideanSpace ℝ (Fin d)) ∉ A := fun u hmem ↦ by
        change ‖t • (u : EuclideanSpace ℝ (Fin d))‖ ∈ S at hmem
        rw [hnorm u] at hmem
        exact htS hmem
      have hinner : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          f (t • (u : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere = 0 := by
        have hcongr : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            f (t • (u : EuclideanSpace ℝ (Fin d))) = 0 := fun u ↦
          indicator_of_notMem (hnot u) _
        simp_rw [hcongr, integral_zero]
      dsimp only
      rw [indicator_of_notMem htS, smul_eq_mul, hinner, mul_zero]
  change ∫ z in A, ‖z‖ ^ (-((d : ℝ) + s)) = _
  rw [← integral_indicator hA_meas]
  change ∫ z, f z = _
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere f hf_int,
    setIntegral_congr_fun measurableSet_Ioi houter,
    setIntegral_indicator hS_meas, inter_eq_right.mpr hS_sub,
    integral_const_mul]
  change ωS * ∫ t in S, t ^ (-1 - s) = _
  rw [show ωS = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ from rfl,
    toSphere_real_univ_eq hd]

/-- Exact integral of `y ↦ ‖x - y‖ ^ (-(d + s))` over the spherical annulus `ball x r \ ball x ρ`
for `d ≥ 1`, `s > 0`, and `0 < ρ ≤ r`. -/
theorem setIntegral_norm_sub_rpow_annulus
    {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in Metric.ball x r \ Metric.ball x ρ, ‖x - y‖ ^ (-((d : ℝ) + s)) =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((ρ ^ (-s) - r ^ (-s)) / s) := by
  have hpres : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) volume volume :=
    measurePreserving_add_right volume x
  have hemb : MeasurableEmbedding (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) :=
    (MeasurableEquiv.addRight x : EuclideanSpace ℝ (Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d)).measurableEmbedding
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) ⁻¹'
      (Metric.ball x r \ Metric.ball x ρ) =
      {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ico ρ r} := by
    ext z
    simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, add_sub_cancel_right,
      mem_ofPred_eq, mem_Ico, not_lt]
    tauto
  have htrans : ∫ y in Metric.ball x r \ Metric.ball x ρ, ‖x - y‖ ^ (-((d : ℝ) + s)) =
      ∫ z in {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ico ρ r}, ‖z‖ ^ (-((d : ℝ) + s)) := by
    rw [← hpres.setIntegral_preimage_emb hemb, hpre]
    refine setIntegral_congr_fun (measurableSet_Ico.preimage continuous_norm.measurable)
      fun z _ ↦ ?_
    simp [norm_neg]
  have hint_rad : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-((d : ℝ) + s)))
      {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ico ρ r} volume := by
    have hset : {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ico ρ r} =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r \ Metric.ball 0 ρ := by
      ext z
      simp only [mem_ofPred_eq, mem_Ico, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
      tauto
    rw [hset]
    simpa only [zero_sub, norm_neg] using integrableOn_norm_sub_rpow_annulus hs hρ 0 r
  have hIco : ∫ t in Ico ρ r, t ^ (-1 - s) = (ρ ^ (-s) - r ^ (-s)) / s := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hρr]
    have hnotmem : (0 : ℝ) ∉ uIcc ρ r := by
      rw [uIcc_of_le hρr]
      exact fun h ↦ absurd h.1 (not_le_of_gt hρ)
    rw [integral_rpow (Or.inr ⟨by linarith, hnotmem⟩)]
    have hexp : (-1 - s : ℝ) + 1 = -s := by ring
    rw [hexp]
    ring
  rw [htrans, setIntegral_norm_rpow_radial_set hd measurableSet_Ico
    (fun _ ht ↦ hρ.trans_le ht.1) hint_rad, hIco]

/-- Exact integral of `y ↦ ‖x - y‖ ^ (-(d + s))` over the exterior ball `(Metric.ball x r)ᶜ`
for `d ≥ 1`, `s > 0`, and `r > 0`. -/
theorem setIntegral_norm_sub_rpow_compl_ball
    {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-((d : ℝ) + s)) =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (r ^ (-s) / s) := by
  have hpres : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) volume volume :=
    measurePreserving_add_right volume x
  have hemb : MeasurableEmbedding (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) :=
    (MeasurableEquiv.addRight x : EuclideanSpace ℝ (Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d)).measurableEmbedding
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) ⁻¹' (Metric.ball x r)ᶜ =
      {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ici r} := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_right,
      mem_ofPred_eq, mem_Ici, not_lt]
  have htrans : ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-((d : ℝ) + s)) =
      ∫ z in {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ici r}, ‖z‖ ^ (-((d : ℝ) + s)) := by
    rw [← hpres.setIntegral_preimage_emb hemb, hpre]
    refine setIntegral_congr_fun (measurableSet_Ici.preimage continuous_norm.measurable)
      fun z _ ↦ ?_
    simp [norm_neg]
  have hint_rad : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-((d : ℝ) + s)))
      {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ici r} volume := by
    have hset : {z : EuclideanSpace ℝ (Fin d) | ‖z‖ ∈ Ici r} =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ := by
      ext z
      simp only [mem_ofPred_eq, mem_Ici, mem_compl_iff, mem_ball_zero_iff, not_lt]
    rw [hset]
    simpa only [zero_sub, norm_neg] using integrableOn_norm_sub_rpow_compl_ball hs 0 hr
  have hIci : ∫ t in Ici r, t ^ (-1 - s) = r ^ (-s) / s := by
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by linarith) hr]
    have hexp : (-1 - s : ℝ) + 1 = -s := by ring
    rw [hexp]
    ring
  rw [htrans, setIntegral_norm_rpow_radial_set hd measurableSet_Ici
    (Ici_subset_Ioi.mpr hr) hint_rad, hIci]

end RadialRieszIntegrals

end MeasureTheory
