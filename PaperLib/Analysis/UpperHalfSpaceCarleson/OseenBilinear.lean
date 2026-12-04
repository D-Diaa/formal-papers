module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CriticalKato
public import PaperLib.Analysis.UpperHalfSpaceCarleson.OseenTensor

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three-Dimensional Bilinear Oseen–Duhamel Operator and Pointwise Kato Estimates

This module defines the bilinear Oseen–Duhamel operator `oseenBilinear` on
`EuclideanSpace ℝ (Fin 3)` and establishes its weighted damped Duhamel `L²` energy inequality,
parabolic scaling covariance, joint measurability, bilinearity on finite-Kato fields, lattice
covering / Cauchy–Schwarz box bounds, and pointwise Kato bilinear estimate:

1. **Weighted damped Duhamel `L²` energy inequality** (`α ≤ 0`, `ε > 0`, `a ≥ 0`):
   `a ∫_0^R (t + ε)^α ‖y(t)‖² dt ≤ Re ∫_0^R (t + ε)^α conj(y(t)) g(t) dt`
   (and the unweighted `α = 0` corollary).
2. **Bilinear Oseen–Duhamel operator** (`\label{def:uhc-mild-ns}`(iii)):
   `ℬ(u, v)(x, t)_j = -∫_0^t ∫_{ℝ³} ∑_{k, l} K_{jkl}(x - y, t - s) u_k(y, s) v_l(y, s)`,
   with scaling covariance (`\label{prop:uhc-ns-scaling}`(ii)), joint measurability, and
   `ℬ(u, u) - ℬ(v, v) = ℬ(u, u - v) + ℬ(u - v, v)` on `(0, T)`.
3. **Lattice covering, box Cauchy–Schwarz, and pointwise Kato bilinear estimate (`α ≤ 0`)**:
   `√t ‖ℬ(u, v)(x, t)‖ ≤ C ‖u‖_{X_{3 + 2α, T}} ‖v‖_{X_{3 + 2α, T}}`.

## Main declarations

* `MeasureTheory.weighted_mul_integral_norm_sq_dampedDuhamel_le`,
  `MeasureTheory.mul_integral_norm_sq_dampedDuhamel_le`: weighted and unweighted damped Duhamel
  `L²` energy inequalities.
* `MeasureTheory.oseenBilinear`, `MeasureTheory.oseenBilinear_criticalVelocityRescale`,
  `MeasureTheory.aestronglyMeasurable_oseenBilinear_coord`.
* `MeasureTheory.cover_univ_by_lattice_balls`, `MeasureTheory.cover_double_ball_by_balls`,
  `MeasureTheory.box_weighted_cauchySchwarz_kato`, `MeasureTheory.box_cauchySchwarz_kato`,
  `MeasureTheory.double_ball_weighted_cauchySchwarz_kato`, `MeasureTheory.lattice_sum_le_cube`,
  `MeasureTheory.lintegral_lattice_tail_kato`.
* `MeasureTheory.exists_lintegral_heatKernel_mul_le`,
  `MeasureTheory.integrable_oseenKernel_mul_of_kato`,
  `MeasureTheory.oseenBilinear_self_sub_self_of_kato`.
* `MeasureTheory.exists_sqrt_mul_norm_oseenBilinear_le`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace

namespace MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma finrank_fin3 : finrank ℝ E3 = 3 := by simp

/-! ### 1. Damped Duhamel `L²` energy inequality -/

/-- **Weighted damped Duhamel `L²` energy inequality** for `α ≤ 0`, `ε > 0`, `a ≥ 0`:
for `g ∈ L¹(0, R; ℂ)` and `y(t) = ∫_0^t e^{-a(t - s)} g(s) ds`,
`a ∫_0^R (t + ε)^α ‖y(t)‖² dt ≤ Re ∫_0^R (t + ε)^α conj(y(t)) g(t) dt`. -/
theorem weighted_mul_integral_norm_sq_dampedDuhamel_le {α ε a R : ℝ} (hα : α ≤ 0)
    (hε : 0 < ε) (ha : 0 ≤ a) {g : ℝ → ℂ} (hg : IntegrableOn g (Ioo (0 : ℝ) R) volume) :
    let y : ℝ → ℂ := fun t ↦
      ∫ s in Ioo (0 : ℝ) t, (Real.exp (-(a * (t - s))) : ℂ) * g s
    a * ∫ t in Ioo (0 : ℝ) R, (t + ε) ^ α * ‖y t‖ ^ 2 ≤
      (∫ t in Ioo (0 : ℝ) R, (((t + ε) ^ α : ℝ) : ℂ) * (star (y t) * g t)).re := by
  intro y
  by_cases hR : R ≤ 0
  · rw [Ioo_eq_empty (not_lt.mpr hR)]; simp
  push Not at hR
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) R); have hgμ : Integrable g μ := hg
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ g p.1 * star (g p.2)) (μ.prod μ) :=
    hgμ.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hgμ)
  have hmem_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioo (0 : ℝ) R ∧ p.2 ∈ Ioo (0 : ℝ) R := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hwt_le (t : ℝ) (ht : 0 ≤ t) : (t + ε) ^ α ≤ ε ^ α :=
    Real.rpow_le_rpow_of_nonpos hε (by linarith) hα
  have hwt_pos (t : ℝ) (ht : 0 ≤ t) : 0 < (t + ε) ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hwt_m1_le (t : ℝ) (ht : 0 ≤ t) : (t + ε) ^ (α - 1) ≤ ε ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)
  have hkernel_eq (s u : ℝ) (hs : s ∈ Ioo (0 : ℝ) R) (hu : u ∈ Ioo (0 : ℝ) R) :
      (max s u + ε) ^ α * Real.exp (-(a * |s - u|)) =
        (R + ε) ^ α * Real.exp (-(a * (2 * R - s - u))) +
        ∫ t in Ioo (max s u) R,
          (2 * a * (t + ε) ^ α + (-α) * (t + ε) ^ (α - 1)) *
            Real.exp (-(a * (2 * t - s - u))) := by
    have hmR : max s u ≤ R := max_le hs.2.le hu.2.le
    have habs : |s - u| = 2 * max s u - s - u := by
      rcases le_total s u with hsu | hus
      · rw [max_eq_right hsu, abs_of_nonpos (sub_nonpos.mpr hsu)]; ring
      · rw [max_eq_left hus, abs_of_nonneg (sub_nonneg.mpr hus)]; ring
    have hftc : ∫ t in (max s u)..R,
        (2 * a * (t + ε) ^ α + (-α) * (t + ε) ^ (α - 1)) *
          Real.exp (-(a * (2 * t - s - u))) =
        (max s u + ε) ^ α * Real.exp (-(a * (2 * max s u - s - u))) -
        (R + ε) ^ α * Real.exp (-(a * (2 * R - s - u))) := by
      have hd : ∀ t ∈ uIcc (max s u) R,
          HasDerivAt (fun t ↦ -((t + ε) ^ α * Real.exp (-(a * (2 * t - s - u)))))
            ((2 * a * (t + ε) ^ α + (-α) * (t + ε) ^ (α - 1)) *
              Real.exp (-(a * (2 * t - s - u)))) t := fun t ht ↦ by
        rw [uIcc_of_le hmR] at ht
        have hm0 : 0 < max s u := lt_max_of_lt_left hs.1
        have hte : 0 < t + ε := by linarith [ht.1]
        have hd1 : HasDerivAt (fun t ↦ (t + ε) ^ α) (α * (t + ε) ^ (α - 1)) t := by
          simpa using ((hasDerivAt_id t).add_const ε).rpow_const (Or.inl hte.ne')
        have hd2 : HasDerivAt (fun t ↦ Real.exp (-(a * (2 * t - s - u))))
            (-(2 * a) * Real.exp (-(a * (2 * t - s - u)))) t := by
          have hlin : HasDerivAt (fun t ↦ -(a * (2 * t - s - u))) (-(a * (2 * 1))) t :=
            HasDerivAt.neg (HasDerivAt.const_mul a
              (((hasDerivAt_id t).const_mul 2).sub_const s |>.sub_const u))
          exact hlin.exp.congr_deriv (by ring)
        exact (hd1.mul hd2).neg.congr_deriv (by ring)
      have hcont : ContinuousOn (fun t ↦
          (2 * a * (t + ε) ^ α + (-α) * (t + ε) ^ (α - 1)) *
            Real.exp (-(a * (2 * t - s - u)))) (uIcc (max s u) R) := fun t ht ↦ by
        rw [uIcc_of_le hmR] at ht
        have hm0 : 0 < max s u := lt_max_of_lt_left hs.1
        have hte : t + ε ≠ 0 := by linarith [ht.1]
        have hc1 := ((continuous_id.add continuous_const).continuousAt).rpow_const (p := α)
          (Or.inl hte)
        have hc2 := ((continuous_id.add continuous_const).continuousAt).rpow_const (p := α - 1)
          (Or.inl hte)
        exact (((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).mul
          (by fun_prop)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := max s u) (b := R) hd
        hcont.intervalIntegrable]; ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hmR, hftc, habs]; ring
  set Φ : ℝ × ℝ → ℂ := fun p ↦
    (((max p.1 p.2 + ε) ^ α * Real.exp (-(a * |p.1 - p.2|)) : ℝ) : ℂ) * (g p.1 * star (g p.2))
  have hΦ_int : Integrable Φ (μ.prod μ) := by
    have hmeas_wt : Measurable (fun p : ℝ × ℝ ↦ (max p.1 p.2 + ε) ^ α) :=
      ((continuous_fst.max continuous_snd).add continuous_const).measurable.pow_const α
    refine (hprod_int.norm.const_mul (ε ^ α)).mono'
      (((Complex.continuous_ofReal.measurable.comp (hmeas_wt.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_fst.sub continuous_snd).abs).neg)).measurable)
        ).aestronglyMeasurable).mul hprod_int.aestronglyMeasurable)
      (hmem_prod.mono fun p ⟨hp1, _⟩ ↦ ?_)
    dsimp only [Φ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (hwt_pos _ (le_max_of_le_left hp1.1.le)).le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hwt_le _ (le_max_of_le_left hp1.1.le))
        (Real.exp_pos _).le).trans (mul_le_of_le_one_right (Real.rpow_nonneg hε.le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (abs_nonneg _)))))) (norm_nonneg _)
  have hway1 : ∫ p, Φ p ∂(μ.prod μ) =
      ((2 * (∫ t in Ioo (0 : ℝ) R, (((t + ε) ^ α : ℝ) : ℂ) * (star (y t) * g t)).re : ℝ) : ℂ) := by
    set S1 : Set (ℝ × ℝ) := {p | p.2 < p.1}; set S2 : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hS1 : MeasurableSet S1 := (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hS2 : MeasurableSet S2 := (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [Measure.prod_apply hm]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr (.of_forall fun s ↦ ?_)
      change μ (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [show Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} by ext u; simp [eq_comm]]
      exact le_antisymm
        ((Measure.restrict_apply_le (Ioo (0 : ℝ) R) {s}).trans_eq Real.volume_singleton) bot_le
    have hsplit : ∫ p, Φ p ∂(μ.prod μ) =
        ∫ p, S1.indicator Φ p ∂(μ.prod μ) + ∫ p, S2.indicator Φ p ∂(μ.prod μ) := by
      rw [← integral_add (hΦ_int.indicator hS1) (hΦ_int.indicator hS2)]
      refine integral_congr_ae ((by rw [ae_iff]; simpa only [not_not] using hdiag :
          ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2).mono fun ⟨s, u⟩ hne ↦ ?_)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [S1, S2, hlt, not_lt.mpr hlt.le]
      · simp [S1, S2, show u < s from hgt, not_lt.mpr hgt.le]
    have hI1 : ∫ p, S1.indicator Φ p ∂(μ.prod μ) =
        ∫ s in Ioo (0 : ℝ) R, (((s + ε) ^ α : ℝ) : ℂ) * (star (y s) * g s) := by
      rw [integral_prod _ (hΦ_int.indicator hS1)]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hinner : ∫ u in Ioo (0 : ℝ) R, S1.indicator Φ (s, u) = ∫ u in Ioo (0 : ℝ) s,
            (((s + ε) ^ α : ℝ) : ℂ) * ((Real.exp (-(a * (s - u))) : ℂ) * (g s * star (g u))) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Ioo (0 : ℝ) s
        · rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) R from ⟨hu.1, hu.2.trans hs.2⟩),
            indicator_of_mem hu, indicator_of_mem (show u < s from hu.2)]
          dsimp only [Φ]
          rw [max_eq_left hu.2.le, abs_of_pos (sub_pos.mpr hu.2), Complex.ofReal_mul]; ring
        · by_cases huR : u ∈ Ioo (0 : ℝ) R
          · simp [S1, hu, huR, show ¬ u < s from fun hlt ↦ hu ⟨huR.1, hlt⟩]
          · simp [hu, huR]
      rw [hinner, integral_const_mul, show star (y s) =
          ∫ u in Ioo (0 : ℝ) s, (Real.exp (-(a * (s - u))) : ℂ) * star (g u) from by
            simp only [y, Complex.star_def, ← integral_conj, map_mul, Complex.conj_ofReal],
        ← integral_mul_const]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hI2 : ∫ p, S2.indicator Φ p ∂(μ.prod μ) =
        star (∫ s in Ioo (0 : ℝ) R, (((s + ε) ^ α : ℝ) : ℂ) * (star (y s) * g s)) := by
      rw [integral_prod_symm _ (hΦ_int.indicator hS2), Complex.star_def, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hinner : ∫ s in Ioo (0 : ℝ) R, S2.indicator Φ (s, u) = ∫ s in Ioo (0 : ℝ) u,
            (((u + ε) ^ α : ℝ) : ℂ) * ((Real.exp (-(a * (u - s))) : ℂ) * (g s * star (g u))) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo (0 : ℝ) u
        · rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) R from ⟨hs.1, hs.2.trans hu.2⟩),
            indicator_of_mem hs, indicator_of_mem (show s < u from hs.2)]
          dsimp only [Φ]
          rw [max_eq_right hs.2.le, abs_of_neg (sub_neg.mpr hs.2), neg_sub, Complex.ofReal_mul]
          ring
        · by_cases hsR : s ∈ Ioo (0 : ℝ) R
          · simp [S2, hs, hsR, show ¬ s < u from fun hlt ↦ hs ⟨hsR.1, hlt⟩]
          · simp [hs, hsR]
      rw [hinner, integral_const_mul]
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply, y,
        ← integral_mul_const]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hsplit, hI1, hI2, Complex.star_def, Complex.add_conj]
  set T3 : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 < q.2 ∧ q.1.2 < q.2}
  have hT3 : MeasurableSet T3 :=
    ((isOpen_lt (continuous_fst.comp continuous_fst) continuous_snd).inter
      (isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd)).measurableSet
  set w : ℝ → ℝ := fun t ↦ 2 * a * (t + ε) ^ α + (-α) * (t + ε) ^ (α - 1)
  have hw_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t :=
    add_nonneg (mul_nonneg (by positivity) (hwt_pos t ht).le)
      (mul_nonneg (neg_nonneg.mpr hα) (Real.rpow_nonneg (by linarith) _))
  set Cw : ℝ := 2 * a * ε ^ α + (-α) * ε ^ (α - 1)
  have hw_le (t : ℝ) (ht : 0 ≤ t) : w t ≤ Cw :=
    add_le_add (mul_le_mul_of_nonneg_left (hwt_le t ht) (by positivity))
      (mul_le_mul_of_nonneg_left (hwt_m1_le t ht) (neg_nonneg.mpr hα))
  set Ψ : (ℝ × ℝ) × ℝ → ℂ := fun q ↦
    T3.indicator (fun q ↦ ((w q.2 * Real.exp (-(a * (2 * q.2 - q.1.1 - q.1.2))) : ℝ) : ℂ) *
      (g q.1.1 * star (g q.1.2))) q
  have hΨ_int : Integrable Ψ ((μ.prod μ).prod μ) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ Cw * (‖g q.1.1‖ * ‖g q.1.2‖))
        ((μ.prod μ).prod μ) :=
      ((hprod_int.norm.mul_prod (integrable_const (1 : ℝ))).const_mul Cw).congr
        (.of_forall fun q ↦ by simp)
    have hmeas_w : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ w q.2) :=
      (measurable_const.mul ((continuous_snd.add continuous_const).measurable.pow_const α)).add
        (measurable_const.mul ((continuous_snd.add continuous_const).measurable.pow_const (α - 1)))
    have hmem3 : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μ.prod μ).prod μ),
        (q.1.1 ∈ Ioo (0 : ℝ) R ∧ q.1.2 ∈ Ioo (0 : ℝ) R) ∧ q.2 ∈ Ioo (0 : ℝ) R := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
    refine hdom.mono'
      (((Complex.continuous_ofReal.measurable.comp (hmeas_w.mul (Real.continuous_exp.comp
        ((continuous_const.mul ((continuous_const.mul continuous_snd).sub
          (continuous_fst.comp continuous_fst) |>.sub
          (continuous_snd.comp continuous_fst))).neg)).measurable)
        ).aestronglyMeasurable.mul hprod_int.aestronglyMeasurable.comp_fst).indicator hT3)
      (hmem3.mono fun q ⟨_, hq2⟩ ↦ ?_)
    dsimp only [Ψ]
    by_cases hq : q ∈ T3
    · rw [indicator_of_mem hq, norm_mul, norm_mul, Complex.norm_real, norm_star,
        Real.norm_of_nonneg (mul_nonneg (hw_nn q.2 hq2.1.le) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (hw_nn q.2 hq2.1.le)
          (Real.exp_le_one_iff.mpr (by nlinarith [hq.1, hq.2]))).trans (hw_le q.2 hq2.1.le))
        (by positivity)
    · rw [indicator_of_notMem hq, norm_zero]
      exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hε.le _))
        (mul_nonneg (neg_nonneg.mpr hα) (Real.rpow_nonneg hε.le _))) (by positivity)
  have hway2 : ∫ p, Φ p ∂(μ.prod μ) =
      (((R + ε) ^ α * ‖y R‖ ^ 2 + ∫ t in Ioo (0 : ℝ) R, w t * ‖y t‖ ^ 2 : ℝ) : ℂ) := by
    have hfactorR : (fun p : ℝ × ℝ ↦
        (((R + ε) ^ α * Real.exp (-(a * (2 * R - p.1 - p.2))) : ℝ) : ℂ) *
          (g p.1 * star (g p.2))) =
        fun p ↦ (((R + ε) ^ α : ℝ) : ℂ) *
          (((Real.exp (-(a * (R - p.1))) : ℂ) * g p.1) *
            star ((Real.exp (-(a * (R - p.2))) : ℂ) * g p.2)) := by
      ext ⟨s, u⟩; simp only [Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [show (Real.exp (-(a * (2 * R - s - u))) : ℂ) =
          (Real.exp (-(a * (R - s))) : ℂ) * (Real.exp (-(a * (R - u))) : ℂ) by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring]; ring
    have h1 : Integrable (fun p : ℝ × ℝ ↦
        (((R + ε) ^ α * Real.exp (-(a * (2 * R - p.1 - p.2))) : ℝ) : ℂ) *
          (g p.1 * star (g p.2))) (μ.prod μ) := by
      rw [hfactorR]
      have hyR_int : Integrable (fun s : ℝ ↦ (Real.exp (-(a * (R - s))) : ℂ) * g s) μ :=
        hgμ.norm.mono' ((by fun_prop : Continuous fun s : ℝ ↦
          (Real.exp (-(a * (R - s))) : ℂ)).aestronglyMeasurable.mul hgμ.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))
      exact (hyR_int.mul_prod
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hyR_int)).const_mul _
    have hterm1 : ∫ p, (((R + ε) ^ α * Real.exp (-(a * (2 * R - p.1 - p.2))) : ℝ) : ℂ) *
        (g p.1 * star (g p.2)) ∂(μ.prod μ) = (((R + ε) ^ α * ‖y R‖ ^ 2 : ℝ) : ℂ) := by
      rw [hfactorR, integral_const_mul,
        integral_prod_mul (f := fun s ↦ (Real.exp (-(a * (R - s))) : ℂ) * g s)
          (g := fun u ↦ star ((Real.exp (-(a * (R - u))) : ℂ) * g u)),
        Complex.star_def, integral_conj,
        show (∫ s in Ioo (0 : ℝ) R, (Real.exp (-(a * (R - s))) : ℂ) * g s) = y R from rfl,
        Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    have hterm2 : ∫ p, (∫ t, Ψ (p, t) ∂μ) ∂(μ.prod μ) =
        ((∫ t in Ioo (0 : ℝ) R, w t * ‖y t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_prod _ hΨ_int, integral_prod_symm _ hΨ_int]
      have hinner (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
          ∫ p, Ψ (p, t) ∂(μ.prod μ) = ((w t * ‖y t‖ ^ 2 : ℝ) : ℂ) := by
        have hfactor : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), Ψ (p, t) = ((w t : ℝ) : ℂ) *
            ((Ioo (0 : ℝ) t).indicator (fun s ↦ (Real.exp (-(a * (t - s))) : ℂ) * g s) p.1 *
              (Ioo (0 : ℝ) t).indicator
                (fun u ↦ star ((Real.exp (-(a * (t - u))) : ℂ) * g u)) p.2) := by
          filter_upwards [hmem_prod] with ⟨s, u⟩ ⟨hs, hu⟩
          dsimp only [Ψ, T3]
          by_cases hst : s < t
          · by_cases hut : u < t
            · rw [indicator_of_mem (show s < t ∧ u < t from ⟨hst, hut⟩),
                indicator_of_mem (show s ∈ Ioo (0 : ℝ) t from ⟨hs.1, hst⟩),
                indicator_of_mem (show u ∈ Ioo (0 : ℝ) t from ⟨hu.1, hut⟩)]
              simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
              rw [show ((w t * Real.exp (-(a * (2 * t - s - u))) : ℝ) : ℂ) =
                  ((w t : ℝ) : ℂ) * (Real.exp (-(a * (t - s))) : ℂ) *
                    (Real.exp (-(a * (t - u))) : ℂ) from by
                      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
                      rw [mul_assoc (w t), ← Real.exp_add]; congr 2; ring]; ring
            · simp [hst, hut]
          · simp [hst]
        rw [integral_congr_ae hfactor, integral_const_mul, integral_prod_mul,
          show ∫ s in Ioo (0 : ℝ) R,
            (Ioo (0 : ℝ) t).indicator (fun s ↦ (Real.exp (-(a * (t - s))) : ℂ) * g s) s = y t
          from by rw [setIntegral_indicator measurableSet_Ioo,
            inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ht.2.le)],
          show ∫ u in Ioo (0 : ℝ) R, (Ioo (0 : ℝ) t).indicator
              (fun u ↦ star ((Real.exp (-(a * (t - u))) : ℂ) * g u)) u =
            star (y t) from by rw [setIntegral_indicator measurableSet_Ioo,
              inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ht.2.le),
              Complex.star_def, ← integral_conj],
          Complex.star_def, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
      rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_complex_ofReal]
    have hsplit_Φ : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
        Φ p = (((R + ε) ^ α * Real.exp (-(a * (2 * R - p.1 - p.2))) : ℝ) : ℂ) *
          (g p.1 * star (g p.2)) + ∫ t, Ψ (p, t) ∂μ := by
      filter_upwards [hmem_prod] with ⟨s, u⟩ ⟨hs, hu⟩
      have hinner : ∫ t, Ψ ((s, u), t) ∂μ =
          ((∫ t in Ioo (max s u) R, w t * Real.exp (-(a * (2 * t - s - u))) : ℝ) : ℂ) *
            (g s * star (g u)) := by
        rw [← integral_complex_ofReal, ← integral_mul_const,
          ← inter_eq_self_of_subset_right (Ioo_subset_Ioo_left (lt_max_of_lt_left hs.1).le :
            Ioo (max s u) R ⊆ Ioo (0 : ℝ) R), ← setIntegral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [Ψ, T3]
        by_cases hmt : max s u < t
        · simp [(le_max_left s u).trans_lt hmt, (le_max_right s u).trans_lt hmt, hmt, ht.2]
        · simp [hmt, show ¬ (s < t ∧ u < t) from fun ⟨h1, h2⟩ ↦ hmt (max_lt h1 h2)]
      rw [hinner, ← add_mul, ← Complex.ofReal_add, ← hkernel_eq s u hs hu]
    rw [integral_congr_ae hsplit_Φ, integral_add h1 hΨ_int.integral_prod_left, hterm1, hterm2]
    push_cast; rfl
  have hre := congrArg Complex.re (hway1.symm.trans hway2)
  simp only [Complex.ofReal_re] at hre
  have hy_bound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) : ‖y t‖ ≤ ∫ s in Ioo (0 : ℝ) R, ‖g s‖ := by
    have hgn : IntegrableOn (fun s ↦ ‖g s‖) (Ioo (0 : ℝ) R) volume := hg.norm
    calc ‖y t‖ ≤ ∫ s in Ioo (0 : ℝ) t, ‖(Real.exp (-(a * (t - s))) : ℂ) * g s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioo (0 : ℝ) t, ‖g s‖ := by
          have hle : ∀ s ∈ Ioo (0 : ℝ) t, ‖(Real.exp (-(a * (t - s))) : ℂ) * g s‖ ≤ ‖g s‖ :=
            fun s hs ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact mul_le_of_le_one_left (norm_nonneg _)
                (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
          exact setIntegral_mono_on
            ((hgn.mono_set (Ioo_subset_Ioo_right ht.2.le)).mono'
              (((by fun_prop : Continuous fun s : ℝ ↦
                (Real.exp (-(a * (t - s))) : ℂ)).aestronglyMeasurable.mul
                (hg.aestronglyMeasurable.mono_measure
                  (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))).norm)
              ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
                simpa only [norm_norm] using hle s hs))
            (hgn.mono_set (Ioo_subset_Ioo_right ht.2.le)) measurableSet_Ioo hle
      _ ≤ ∫ s in Ioo (0 : ℝ) R, ‖g s‖ := setIntegral_mono_set hgn
          (.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall (Ioo_subset_Ioo_right ht.2.le))
  have hy_meas : AEStronglyMeasurable y μ := by
    have hprod_y : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p ↦ (Real.exp (-(a * (p.1 - p.2))) : ℂ) * g p.2) q) (μ.prod μ) :=
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        (Real.exp (-(a * (p.1 - p.2))) : ℂ)).aestronglyMeasurable).mul
        hgμ.aestronglyMeasurable.comp_snd).indicator
        (isOpen_lt continuous_snd continuous_fst).measurableSet
    refine hprod_y.integral_prod_right'.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    change ∫ s in Ioo (0 : ℝ) R, {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p ↦ (Real.exp (-(a * (p.1 - p.2))) : ℂ) * g p.2) (t, s) =
      ∫ s in Ioo (0 : ℝ) t, (Real.exp (-(a * (t - s))) : ℂ) * g s
    rw [← inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ht.2.le :
      Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) R), ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    by_cases hst : s < t
    · rw [indicator_of_mem (show s < t from hst),
        indicator_of_mem (show s ∈ Ioo (0 : ℝ) t from ⟨hs.1, hst⟩)]
    · rw [indicator_of_notMem (show ¬ s < t from hst),
        indicator_of_notMem (show s ∉ Ioo (0 : ℝ) t from fun h ↦ hst h.2)]
  set M := ∫ s in Ioo (0 : ℝ) R, ‖g s‖
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hwt_int (c β : ℝ) (hc : 0 ≤ c) (hβ : β ≤ 0) :
      IntegrableOn (fun t ↦ c * (t + ε) ^ β * ‖y t‖ ^ 2) (Ioo (0 : ℝ) R) volume :=
    (integrable_const (c * ε ^ β * M ^ 2)).mono'
      (((measurable_const.mul ((continuous_id.add continuous_const).measurable.pow_const β)
        ).aestronglyMeasurable).mul (hy_meas.norm.pow 2))
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc
          (Real.rpow_nonneg (by linarith [ht.1]) _)) (sq_nonneg _))]
        have hsq : ‖y t‖ ^ 2 ≤ M ^ 2 := by
          have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
          nlinarith [hy_bound t ht, norm_nonneg (y t)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hε (by linarith [ht.1]) hβ) hc) hsq (sq_nonneg _)
          (mul_nonneg hc (Real.rpow_nonneg hε.le _)))
  have hsplit_w : ∫ t in Ioo (0 : ℝ) R, w t * ‖y t‖ ^ 2 =
      2 * a * (∫ t in Ioo (0 : ℝ) R, (t + ε) ^ α * ‖y t‖ ^ 2) +
      ∫ t in Ioo (0 : ℝ) R, (-α) * (t + ε) ^ (α - 1) * ‖y t‖ ^ 2 := by
    rw [show (fun t ↦ w t * ‖y t‖ ^ 2) =
        fun t ↦ 2 * a * (t + ε) ^ α * ‖y t‖ ^ 2 + (-α) * (t + ε) ^ (α - 1) * ‖y t‖ ^ 2 from by
          ext t; dsimp only [w]; ring,
      integral_add (hwt_int (2 * a) α (by positivity) hα)
        (hwt_int (-α) (α - 1) (neg_nonneg.mpr hα) (by linarith)),
      show (fun t ↦ 2 * a * (t + ε) ^ α * ‖y t‖ ^ 2) =
        fun t ↦ (2 * a) * ((t + ε) ^ α * ‖y t‖ ^ 2) from by ext t; ring, integral_const_mul]
  have hB_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) R, (-α) * (t + ε) ^ (α - 1) * ‖y t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hα) (Real.rpow_nonneg (by linarith [ht.1]) _))
        (sq_nonneg _)
  have hR_nn : 0 ≤ (R + ε) ^ α * ‖y R‖ ^ 2 := mul_nonneg (hwt_pos R hR.le).le (sq_nonneg _)
  linarith

/-- **Damped Duhamel `L²` energy inequality**: for `a ≥ 0`, `R : ℝ`, and
`g ∈ L¹(0, R; ℂ)`, the Duhamel integral `y(t) = ∫_0^t e^{-a(t - s)} g(s) ds` satisfies
`a ∫_0^R ‖y(t)‖² dt ≤ Re ∫_0^R conj(y(t)) g(t) dt`. -/
theorem mul_integral_norm_sq_dampedDuhamel_le {a R : ℝ} (ha : 0 ≤ a)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioo (0 : ℝ) R) volume) :
    let y : ℝ → ℂ := fun t ↦
      ∫ s in Ioo (0 : ℝ) t, (Real.exp (-(a * (t - s))) : ℂ) * g s
    a * ∫ t in Ioo (0 : ℝ) R, ‖y t‖ ^ 2 ≤
      (∫ t in Ioo (0 : ℝ) R, star (y t) * g t).re := by
  simpa using weighted_mul_integral_norm_sq_dampedDuhamel_le (α := 0) (ε := 1) le_rfl one_pos ha hg

/-! ### 2. Bilinear Oseen–Duhamel operator, scaling covariance, and joint measurability -/

/-- The **3D bilinear Oseen–Duhamel operator** (`\label{def:uhc-mild-ns}`(iii)):
`ℬ(u, v)(x, t)_j = -∫_0^t ∫_{ℝ³} ∑_{k, l} K_{jkl}(x - y, t - s) u_k(y, s) v_l(y, s)`. -/
def oseenBilinear
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j ↦
    -∫ s in Ioo (0 : ℝ) t, ∫ y : EuclideanSpace ℝ (Fin 3),
      ∑ k : Fin 3, ∑ l : Fin 3, oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l)

theorem oseenBilinear_def
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    oseenBilinear u v x t = WithLp.toLp 2 fun j ↦
      -∫ s in Ioo (0 : ℝ) t, ∫ y : EuclideanSpace ℝ (Fin 3),
        ∑ k : Fin 3, ∑ l : Fin 3,
          oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l) := rfl

@[simp, grind =] theorem oseenBilinear_apply
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (j : Fin 3) :
    oseenBilinear u v x t j =
      -∫ s in Ioo (0 : ℝ) t, ∫ y : EuclideanSpace ℝ (Fin 3),
        ∑ k : Fin 3, ∑ l : Fin 3,
          oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l) := rfl

@[simp] theorem oseenBilinear_zero_left
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    oseenBilinear 0 v x t = 0 := by ext j; simp [oseenBilinear_apply]

@[simp] theorem oseenBilinear_zero_right
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    oseenBilinear u 0 x t = 0 := by ext j; simp [oseenBilinear_apply]

/-- **Exact parabolic scaling covariance of `oseenBilinear`** (`\label{prop:uhc-ns-scaling}`(ii)):
`ℬ(u_c, v_c)(x, t) = c • ℬ(u, v)(c • x, c² t)` for every `c > 0` and `t : ℝ`. -/
theorem oseenBilinear_criticalVelocityRescale {c : ℝ} (hc : 0 < c)
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    oseenBilinear (criticalVelocityRescale c u) (criticalVelocityRescale c v) x t =
      c • oseenBilinear u v (c • x) (c ^ 2 * t) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  ext j; simp only [oseenBilinear_apply, PiLp.smul_apply, smul_eq_mul, mul_neg]; congr 1
  have hinner (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      ∫ y : E3, ∑ k : Fin 3, ∑ l : Fin 3,
          oseenTensorKernel j k l (t - s) (x - y) *
            (criticalVelocityRescale c u y s k * criticalVelocityRescale c v y s l) =
        c ^ 3 * ∫ z : E3, ∑ k : Fin 3, ∑ l : Fin 3,
          oseenTensorKernel j k l (c ^ 2 * t - c ^ 2 * s) (c • x - z) *
            (u z (c ^ 2 * s) k * v z (c ^ 2 * s) l) := by
    have hK (k l : Fin 3) (y : E3) :
        oseenTensorKernel j k l (t - s) (x - y) =
          c ^ 4 * oseenTensorKernel j k l (c ^ 2 * t - c ^ 2 * s) (c • x - c • y) := by
      have h := oseenTensorKernel_parabolicScale j k l hc (sub_pos.mpr hs.2) (x - y)
      rw [mul_sub, smul_sub] at h
      rw [h, ← mul_assoc, ← Real.rpow_natCast c 4, ← Real.rpow_add hc,
        show ((4 : ℕ) : ℝ) + (-4 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul]
    rw [show (fun y : E3 ↦ ∑ k : Fin 3, ∑ l : Fin 3,
          oseenTensorKernel j k l (t - s) (x - y) *
            (criticalVelocityRescale c u y s k * criticalVelocityRescale c v y s l)) =
        fun y ↦ c ^ 6 * ∑ k : Fin 3, ∑ l : Fin 3,
          oseenTensorKernel j k l (c ^ 2 * t - c ^ 2 * s) (c • x - c • y) *
            (u (c • y) (c ^ 2 * s) k * v (c • y) (c ^ 2 * s) l) from by
          ext y
          simp only [Finset.mul_sum, criticalVelocityRescale_apply, PiLp.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            rw [hK k l y]; ring,
      integral_const_mul, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E3))
        (fun z ↦ ∑ k : Fin 3, ∑ l : Fin 3, oseenTensorKernel j k l (c ^ 2 * t - c ^ 2 * s)
          (c • x - z) * (u z (c ^ 2 * s) k * v z (c ^ 2 * s) l)) c (hR := hc.le),
      finrank_fin3, smul_eq_mul, ← mul_assoc]
    congr 1; field_simp [hc.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
  have hsmulSet : c ^ 2 • Ioo (0 : ℝ) t = Ioo (0 : ℝ) (c ^ 2 * t) := by
    ext σ; simp only [mem_smul_set, mem_Ioo, smul_eq_mul]
    exact ⟨fun ⟨s, hs, hseq⟩ ↦ hseq ▸ ⟨mul_pos hc2 hs.1, mul_lt_mul_of_pos_left hs.2 hc2⟩,
      fun hσ ↦ ⟨(c ^ 2)⁻¹ * σ, ⟨mul_pos (inv_pos.mpr hc2) hσ.1,
        (inv_mul_lt_iff₀ hc2).mpr hσ.2⟩, mul_inv_cancel_left₀ hc2.ne' σ⟩⟩
  have hchg := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℝ))
    (fun σ ↦ ∫ z : E3, ∑ k : Fin 3, ∑ l : Fin 3,
      oseenTensorKernel j k l (c ^ 2 * t - σ) (c • x - z) * (u z σ k * v z σ l))
    (Ioo (0 : ℝ) t) hc2
  simp only [Module.finrank_self, pow_one, smul_eq_mul, hsmulSet] at hchg
  rw [hchg, ← mul_assoc]; congr 1; field_simp [hc.ne']

/-- Joint measurability of `(s, y) ↦ oseenTensorKernel j k l (t - s) (x - y)` on `(0, t) × ℝ³`. -/
private lemma aestronglyMeasurable_oseenTensorKernel_sub (j k l : Fin 3) (x : E3) {t : ℝ} :
    AEStronglyMeasurable (fun p : ℝ × E3 ↦ oseenTensorKernel j k l (t - p.1) (x - p.2))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
  have hm : StronglyMeasurable (fun p : ℝ × E3 ↦ oseenKernelPos j k l (t - p.1, x - p.2)) :=
    (stronglyMeasurable_oseenKernelPos j k l).comp_measurable
      ((continuous_const.sub continuous_fst).measurable.prodMk
        (continuous_const.sub continuous_snd).measurable)
  refine hm.aestronglyMeasurable.congr ?_
  rw [show ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume : Measure E3)) =
    volume.restrict (Ioo (0 : ℝ) t ×ˢ Set.univ) from by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
  exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun p hp ↦
    oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hp.1.2) (x - p.2)

/-- **Joint measurability of `oseenBilinear`** on `ℝ³ × ℝ` when `u` and `v` have jointly
measurable coordinates. -/
theorem aestronglyMeasurable_oseenBilinear_coord
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ u y s k)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (hv : ∀ l, AEStronglyMeasurable (Function.uncurry fun y s ↦ v y s l)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (j : Fin 3) :
    AEStronglyMeasurable (Function.uncurry fun x t ↦ oseenBilinear u v x t j)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) := by
  set S : Set ((E3 × ℝ) × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1.2}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_snd.comp continuous_fst))).measurableSet
  have hinner_meas : AEStronglyMeasurable (fun q : (E3 × ℝ) × ℝ ↦
      S.indicator (fun q ↦ ∫ y : E3, ∑ k : Fin 3, ∑ l : Fin 3,
        oseenKernelPos j k l (q.1.2 - q.2, q.1.1 - y) * (u y q.2 k * v y q.2 l)) q)
      (((volume : Measure E3).prod volume).prod volume) := by
    have hbig : AEStronglyMeasurable (fun r : ((E3 × ℝ) × ℝ) × E3 ↦ ∑ k : Fin 3, ∑ l : Fin 3,
          oseenKernelPos j k l (r.1.1.2 - r.1.2, r.1.1.1 - r.2) * (u r.2 r.1.2 k * v r.2 r.1.2 l))
        ((((volume : Measure E3).prod volume).prod volume).prod volume) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ ?_
      have hK : StronglyMeasurable (fun r : ((E3 × ℝ) × ℝ) × E3 ↦
          oseenKernelPos j k l (r.1.1.2 - r.1.2, r.1.1.1 - r.2)) :=
        (stronglyMeasurable_oseenKernelPos j k l).comp_measurable
          (((continuous_snd.comp (continuous_fst.comp continuous_fst)).sub
            (continuous_snd.comp continuous_fst)).measurable.prodMk
            (((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub
              continuous_snd).measurable))
      have hφ : MeasurePreserving (fun r : ((E3 × ℝ) × ℝ) × E3 ↦ ((r.2, r.1.2), r.1.1))
          ((((volume : Measure E3).prod volume).prod volume).prod volume)
          (((volume : Measure E3).prod volume).prod ((volume : Measure E3).prod volume)) :=
        (((measurePreserving_prodAssoc _ _ _).symm).comp
          ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)).comp
          Measure.measurePreserving_swap
      exact hK.aestronglyMeasurable.mul
        (((hu k).comp_fst.comp_quasiMeasurePreserving hφ.quasiMeasurePreserving).mul
          ((hv l).comp_fst.comp_quasiMeasurePreserving hφ.quasiMeasurePreserving))
    exact hbig.integral_prod_right'.indicator hS
  refine hinner_meas.integral_prod_right'.neg.congr (.of_forall fun ⟨x, t⟩ ↦ ?_)
  dsimp only [Function.uncurry, Pi.neg_apply, oseenBilinear_apply]
  congr 1; rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only
  by_cases hs : s ∈ Ioo (0 : ℝ) t
  · rw [indicator_of_mem (show ((x, t), s) ∈ S from hs), indicator_of_mem hs]
    exact integral_congr_ae (.of_forall fun y ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hs.2)])
  · rw [indicator_of_notMem (show ((x, t), s) ∉ S from hs), indicator_of_notMem hs]

/-! ### 3. Lattice coverings, pointwise Kato estimate (`α ≤ 0`), and bilinearity on `(0, T)` -/

private lemma mem_lattice_ball_floor (x y : E3) {r : ℝ} (hr : 0 < r) :
    y ∈ ball (x + (r / 2) • WithLp.toLp 2 (fun i : Fin 3 ↦ (⌊(y i - x i) / (r / 2)⌋ : ℝ))) r := by
  set h : ℝ := r / 2; have hh : 0 < h := half_pos hr
  set c : E3 := x + h • WithLp.toLp 2 (fun j : Fin 3 ↦ (⌊(y j - x j) / h⌋ : ℝ))
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum_lt : ∑ i : Fin 3, ‖(y - c) i‖ ^ 2 < 3 * h ^ 2 := by
    refine (Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ h ^ 2) Finset.univ_nonempty
      fun i _ ↦ ?_).trans_eq (by simp)
    have hcoord : |y i - c i| < h := by
      rw [show y i - c i = h * Int.fract ((y i - x i) / h) from by
            simp only [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Int.fract]
            change y i - (x i + h * (⌊(y i - x i) / h⌋ : ℝ)) = _
            field_simp [hh.ne']; ring,
        abs_mul, abs_of_pos hh, abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_lt_of_lt_one_right hh (Int.fract_lt_one _)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg (y i - c i)]) hcoord
  exact ((Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt).trans
    (Real.sqrt_lt_sqrt (by positivity) (by simp only [h]; nlinarith [hr]))).trans_eq
    (Real.sqrt_sq hr.le)

/-- Covering `ℝ³` by balls of radius `r` centered on the `(r/2)`-grid `x + (r/2) ℤ³`. -/
theorem cover_univ_by_lattice_balls (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ⋃ q : Fin 3 → ℤ,
      ball (x + (r / 2) • WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))) r :=
  fun y _ ↦ mem_iUnion.mpr ⟨fun i ↦ ⌊(y i - x i) / (r / 2)⌋, mem_lattice_ball_floor x y hr⟩

/-- Covering `ball x₀ (2 * r)` by `729` lattice balls of radius `r`. -/
theorem cover_double_ball_by_balls (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ball x₀ (2 * r) ⊆ ⋃ q ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-4 : ℤ) 4),
      ball (x₀ + (r / 2) • WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))) r := by
  intro y hy; rw [mem_ball, dist_eq_norm] at hy
  refine mem_iUnion₂.mpr ⟨fun i ↦ ⌊(y i - x₀ i) / (r / 2)⌋, ?_, mem_lattice_ball_floor x₀ y hr⟩
  rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have hcoord : |y i - x₀ i| < 2 * r :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (y - x₀) i) hy
  have hdiv : |(y i - x₀ i) / (r / 2)| < 4 := by
    rw [abs_div, abs_of_pos (half_pos hr), div_lt_iff₀ (half_pos hr)]; linarith
  have ⟨_, hhi⟩ := abs_lt.mp hdiv
  have hlt : (⌊(y i - x₀ i) / (r / 2)⌋ : ℝ) ≤ (4 : ℤ) := by
    push_cast; exact ((Int.floor_le _).trans_lt hhi).le
  exact ⟨Int.le_floor.mpr (by push_cast; linarith), by exact_mod_cast hlt⟩

/-- Weighted Cauchy–Schwarz over a Carleson box `B(x₀, r) × (0, r²)` (`r² < T`). -/
theorem box_weighted_cauchySchwarz_kato {α : ℝ} {T : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (hv : AEStronglyMeasurable (Function.uncurry v)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (huT : katoSolutionSeminorm α T u ≠ ⊤) (hvT : katoSolutionSeminorm α T v ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (hrT : ENNReal.ofReal (r ^ 2) < T) :
    ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
      ENNReal.ofReal (|u y s| * |v y s| * s ^ α) ≤
      ENNReal.ofReal (r ^ (2 * α + 3) *
        ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal)) := by
  set μq : Measure (E3 × ℝ) :=
    (volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) (r ^ 2)))
  have hmeas_w (w : E3 → ℝ → ℝ)
      (hw : AEStronglyMeasurable (Function.uncurry w) ((volume : Measure E3).prod volume)) :
      AEMeasurable (fun p : E3 × ℝ ↦ ENNReal.ofReal (|w p.1 p.2| * p.2 ^ (α / 2))) μq :=
    ((hw.norm.aemeasurable.mono_measure (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self)).mul
      (continuous_snd.measurable.pow_const _).aemeasurable).ennreal_ofReal
  have hL2 (w : E3 → ℝ → ℝ)
      (hw : AEStronglyMeasurable (Function.uncurry w) ((volume : Measure E3).prod volume))
      (hwT : katoSolutionSeminorm α T w ≠ ⊤) :
      (∫⁻ p, ENNReal.ofReal (|w p.1 p.2| * p.2 ^ (α / 2)) ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (r ^ ((2 * α + 3) / 2) * (katoSolutionSeminorm α T w).toReal) := by
    have heq : ∫⁻ p, ENNReal.ofReal (|w p.1 p.2| * p.2 ^ (α / 2)) ^ (2 : ℝ) ∂μq =
        ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r, ENNReal.ofReal (|w y s| ^ 2 * s ^ α) := by
      rw [lintegral_prod_symm _ ((hmeas_w w hw).pow_const _)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hs.1.le _))
          zero_le_two, Real.rpow_two, mul_pow, ← Real.rpow_two (s ^ (α / 2)),
        ← Real.rpow_mul hs.1.le, show α / 2 * 2 = α by ring]
    rw [heq]
    have hcar := le_katoSolutionSeminorm_carleson (α := α) (T := T) (u := w) x₀ hr hrT
    rw [finrank_fin3] at hcar
    have hcar2 : ENNReal.ofReal (r ^ (-(2 * α + 3))) *
        ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r, ENNReal.ofReal (|w y s| ^ 2 * s ^ α) ≤
        ENNReal.ofReal (katoSolutionSeminorm α T w).toReal ^ 2 := by
      have h := ENNReal.rpow_le_rpow hcar zero_le_two
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_toReal hwT] at h
      exact_mod_cast h
    have hmul := mul_le_mul_right hcar2 (ENNReal.ofReal (r ^ (2 * α + 3)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmul
    refine (ENNReal.rpow_le_rpow hmul (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    have hrpos : 0 ≤ r ^ (2 * α + 3) := Real.rpow_nonneg hr.le _
    have hwpos : 0 ≤ (katoSolutionSeminorm α T w).toReal := ENNReal.toReal_nonneg
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hrpos (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_mul hr.le, ← ENNReal.ofReal_pow hwpos 2,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hwpos 2) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_natCast, ← Real.rpow_mul hwpos,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1; congr 1; congr 1; ring
  have heq_lhs : ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|u y s| * |v y s| * s ^ α) =
      ∫⁻ p, ENNReal.ofReal (|u p.1 p.2| * p.2 ^ (α / 2)) *
        ENNReal.ofReal (|v p.1 p.2| * p.2 ^ (α / 2)) ∂μq := by
    rw [lintegral_prod_symm (f := fun p : E3 × ℝ ↦ ENNReal.ofReal (|u p.1 p.2| * p.2 ^ (α / 2)) *
      ENNReal.ofReal (|v p.1 p.2| * p.2 ^ (α / 2))) ((hmeas_w u hu).mul (hmeas_w v hv))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    dsimp only; rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hs.1.le _))]
    congr 1
    have hspow : s ^ (α / 2) * s ^ (α / 2) = s ^ α := by rw [← Real.rpow_add hs.1, add_halves]
    linear_combination (|u y s| * |v y s|) * hspow.symm
  rw [heq_lhs]
  refine ((ENNReal.lintegral_mul_le_Lp_mul_Lq μq Real.HolderConjugate.two_two
    (hmeas_w u hu) (hmeas_w v hv)).trans (mul_le_mul' (hL2 u hu huT) (hL2 v hv hvT))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg)]
  congr 1
  have hpow : r ^ ((2 * α + 3) / 2) * r ^ ((2 * α + 3) / 2) = r ^ (2 * α + 3) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  linear_combination ((katoSolutionSeminorm α T u).toReal *
    (katoSolutionSeminorm α T v).toReal) * hpow

/-- Unweighted Cauchy–Schwarz over a Carleson box `B(x₀, r) × (0, r²)` (`α ≤ 0`, `r² < T`). -/
theorem box_cauchySchwarz_kato {α : ℝ} (hα : α ≤ 0) {T : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (hv : AEStronglyMeasurable (Function.uncurry v)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (huT : katoSolutionSeminorm α T u ≠ ⊤) (hvT : katoSolutionSeminorm α T v ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (hrT : ENNReal.ofReal (r ^ 2) < T) :
    ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
      ENNReal.ofReal (|u y s| * |v y s|) ≤
      ENNReal.ofReal (r ^ (3 : ℝ) *
        ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal)) := by
  have hle : ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|u y s| * |v y s|) ≤
      ENNReal.ofReal ((r ^ 2) ^ (-α)) *
        ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|u y s| * |v y s| * s ^ α) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg r) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hweight : 1 ≤ (r ^ 2) ^ (-α) * s ^ α := by
      have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs.1 hs.2.le hα)
        (Real.rpow_nonneg (sq_nonneg r) (-α))
      rwa [← Real.rpow_add (sq_pos_of_pos hr), neg_add_cancel, Real.rpow_zero] at h1
    nlinarith [mul_le_mul_of_nonneg_right hweight (by positivity : 0 ≤ |u y s| * |v y s|)]
  refine hle.trans ((mul_le_mul_right
    (box_weighted_cauchySchwarz_kato hu hv huT hvT x₀ hr hrT) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg r) _)]
  congr 1; rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  have hpow : r ^ (((2 : ℕ) : ℝ) * (-α)) * r ^ (2 * α + 3) = r ^ (3 : ℝ) := by
    rw [← Real.rpow_add hr]; congr 1; push_cast; ring
  linear_combination ((katoSolutionSeminorm α T u).toReal *
    (katoSolutionSeminorm α T v).toReal) * hpow

/-- Convergence of the 3D inverse-quartic lattice sum `∑_{q ∈ ℤ³} (1 + ‖q‖)^{-4} < ∞`. -/
theorem lattice_sum_le_cube :
    ∃ S : ℝ, 0 < S ∧ ∑' q : Fin 3 → ℤ, ENNReal.ofReal
        ((1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) :
          EuclideanSpace ℝ (Fin 3))‖) ^ (-4 : ℝ)) ≤
        ENNReal.ofReal S := by
  have hnat : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-4 / 3 : ℝ)) :=
    ((Real.summable_nat_rpow_inv (p := 4 / 3)).mpr (by norm_num)
      |>.comp_injective Nat.succ_injective).congr fun k ↦ by
      dsimp only [Function.comp_def]
      rw [Nat.cast_succ, add_comm (k : ℝ) 1, ← Real.rpow_neg (by positivity)]; congr 1; ring
  have h1d : Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-4 / 3 : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr fun k ↦ ?_, hnat.congr fun k ↦ ?_⟩ <;>
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  set S1 : ℝ := ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-4 / 3 : ℝ)
  have hS1_pos : 0 < S1 :=
    (by norm_num : (0 : ℝ) < (1 + |((0 : ℤ) : ℝ)|) ^ (-4 / 3 : ℝ)).trans_le
      (h1d.le_tsum (0 : ℤ) fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
  refine ⟨S1 ^ 3, pow_pos hS1_pos 3, ?_⟩
  have hterm (q : Fin 3 → ℤ) :
      (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ) ≤
      ∏ i : Fin 3, (1 + |(q i : ℝ)|) ^ (-4 / 3 : ℝ) := by
    set qv : E3 := WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))
    have hprod_le : ∏ i : Fin 3, (1 + |(q i : ℝ)|) ≤ (1 + ‖qv‖) ^ 3 := by
      have hi (i : Fin 3) : 1 + |(q i : ℝ)| ≤ 1 + ‖qv‖ := by
        have h : |(q i : ℝ)| ≤ ‖qv‖ := by
          simpa [qv, Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) qv i
        linarith
      rw [Fin.prod_univ_three, pow_three, mul_assoc]
      exact mul_le_mul (hi 0) (mul_le_mul (hi 1) (hi 2) (by positivity) (by positivity))
        (by positivity) (by positivity)
    have h1 := Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun _ _ ↦ by positivity)
      hprod_le (by norm_num : (-4 / 3 : ℝ) ≤ 0)
    rw [← Real.rpow_natCast (1 + ‖qv‖) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (-4 / 3 : ℝ) = -4 by norm_num] at h1
    refine h1.trans_eq ?_; simp only [Fin.prod_univ_three]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  let e3 : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
    { toFun := fun q ↦ (q 0, (q 1, q 2)), invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun q ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have h2d : Summable (fun p : ℤ × ℤ ↦
      (1 + |(p.1 : ℝ)|) ^ (-4 / 3 : ℝ) * (1 + |(p.2 : ℝ)|) ^ (-4 / 3 : ℝ)) :=
    h1d.mul_of_nonneg h1d (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun _ ↦ Real.rpow_nonneg (by positivity) _)
  have h3d : Summable (fun p : ℤ × (ℤ × ℤ) ↦ (1 + |(p.1 : ℝ)|) ^ (-4 / 3 : ℝ) *
      ((1 + |(p.2.1 : ℝ)|) ^ (-4 / 3 : ℝ) * (1 + |(p.2.2 : ℝ)|) ^ (-4 / 3 : ℝ))) :=
    h1d.mul_of_nonneg h2d (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))
  have hfun : (fun q : Fin 3 → ℤ ↦ ∏ i : Fin 3, (1 + |(q i : ℝ)|) ^ (-4 / 3 : ℝ)) =
      fun q ↦ (1 + |((e3 q).1 : ℝ)|) ^ (-4 / 3 : ℝ) *
        ((1 + |((e3 q).2.1 : ℝ)|) ^ (-4 / 3 : ℝ) * (1 + |((e3 q).2.2 : ℝ)|) ^ (-4 / 3 : ℝ)) := by
    ext q; simp [e3, Fin.prod_univ_three, mul_assoc]
  have htsum3 : ∑' q : Fin 3 → ℤ, ∏ i : Fin 3, (1 + |(q i : ℝ)|) ^ (-4 / 3 : ℝ) = S1 ^ 3 := by
    have h2 : S1 * S1 = ∑' p : ℤ × ℤ,
        (1 + |(p.1 : ℝ)|) ^ (-4 / 3 : ℝ) * (1 + |(p.2 : ℝ)|) ^ (-4 / 3 : ℝ) :=
      tsum_mul_tsum_of_summable_norm h1d.norm h1d.norm
    have h3 : S1 * (S1 * S1) = ∑' p : ℤ × (ℤ × ℤ), (1 + |(p.1 : ℝ)|) ^ (-4 / 3 : ℝ) *
        ((1 + |(p.2.1 : ℝ)|) ^ (-4 / 3 : ℝ) * (1 + |(p.2.2 : ℝ)|) ^ (-4 / 3 : ℝ)) := by
      rw [h2]; exact tsum_mul_tsum_of_summable_norm h1d.norm h2d.norm
    rw [hfun, e3.tsum_eq (fun p : ℤ × (ℤ × ℤ) ↦ (1 + |(p.1 : ℝ)|) ^ (-4 / 3 : ℝ) *
      ((1 + |(p.2.1 : ℝ)|) ^ (-4 / 3 : ℝ) * (1 + |(p.2.2 : ℝ)|) ^ (-4 / 3 : ℝ))), ← h3]; ring
  exact (tsum_le_tsum fun q ↦ ENNReal.ofReal_le_ofReal (hterm q)).trans_eq
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (by positivity) _) (by rw [hfun]; exact e3.summable_iff.mpr h3d), htsum3])

/-- Weighted Cauchy–Schwarz on `ball x₀ (2 * r) × (0, r²)` using the `729`-ball covering of radius
`r` (so every ball has `r² < T`). -/
theorem double_ball_weighted_cauchySchwarz_kato {α : ℝ} {T : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (hv : AEStronglyMeasurable (Function.uncurry v)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (huT : katoSolutionSeminorm α T u ≠ ⊤) (hvT : katoSolutionSeminorm α T v ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (hrT : ENNReal.ofReal (r ^ 2) < T) :
    ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ (2 * r),
      ENNReal.ofReal (|u y s| * |v y s| * s ^ α) ≤
      ENNReal.ofReal (729 * r ^ (2 * α + 3) *
        ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal)) := by
  set Q : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-4 : ℤ) 4
  set center : (Fin 3 → ℤ) → E3 := fun q ↦
    x₀ + (r / 2) • WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))
  have hQcard : Q.card = 729 := by
    simp only [Q, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    decide
  set μp : Measure (ℝ × E3) := (volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod volume
  set f : ℝ × E3 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|u p.2 p.1| * |v p.2 p.1| * p.1 ^ α)
  have hf_meas : AEMeasurable f μp :=
    ((((hu.norm.aemeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).mul
      (hv.norm.aemeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving)).mul
      (continuous_fst.measurable.pow_const α).aemeasurable).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)).ennreal_ofReal
  have hmeas_q (q : Fin 3 → ℤ) :
      AEMeasurable (fun p : ℝ × E3 ↦ (ball (center q) r).indicator (fun y ↦ f (p.1, y)) p.2) μp :=
    (hf_meas.indicator (MeasurableSet.univ.prod (measurableSet_ball (x := center q) (ε := r)))
      ).congr (.of_forall fun p ↦ by by_cases hy : p.2 ∈ ball (center q) r <;> simp [hy])
  calc ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ (2 * r), f (s, y)
    _ = ∫⁻ p, (ball x₀ (2 * r)).indicator (fun y ↦ f (p.1, y)) p.2 ∂μp := by
        rw [lintegral_prod _ ((hf_meas.indicator
          (MeasurableSet.univ.prod (measurableSet_ball (x := x₀) (ε := 2 * r)))).congr
          (.of_forall fun p ↦ by by_cases hy : p.2 ∈ ball x₀ (2 * r) <;> simp [hy]))]
        exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
          (lintegral_indicator measurableSet_ball _).symm
    _ ≤ ∫⁻ p, ∑ q ∈ Q, (ball (center q) r).indicator (fun y ↦ f (p.1, y)) p.2 ∂μp := by
        refine lintegral_mono fun ⟨s, y⟩ ↦ ?_
        by_cases hy : y ∈ ball x₀ (2 * r)
        · rw [indicator_of_mem hy]
          obtain ⟨q, hqQ, hyq⟩ := mem_iUnion₂.mp (cover_double_ball_by_balls x₀ hr hy)
          exact (indicator_of_mem hyq (fun y ↦ f (s, y))).symm.trans_le
            (Finset.single_le_sum (f := fun q ↦ (ball (center q) r).indicator
              (fun y ↦ f (s, y)) y) (fun _ _ ↦ bot_le) hqQ)
        · rw [indicator_of_notMem hy]; exact bot_le
    _ = ∑ q ∈ Q, ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball (center q) r, f (s, y) := by
        rw [lintegral_finsetSum' _ fun q _ ↦ hmeas_q q]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [lintegral_prod _ (hmeas_q q)]
        exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
          lintegral_indicator measurableSet_ball _
    _ ≤ ∑ _q ∈ Q, ENNReal.ofReal (r ^ (2 * α + 3) *
          ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal)) :=
        Finset.sum_le_sum fun q _ ↦
          box_weighted_cauchySchwarz_kato hu hv huT hvT (center q) hr hrT
    _ = ENNReal.ofReal (729 * r ^ (2 * α + 3) *
          ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal)) := by
        rw [Finset.sum_const, hQcard, nsmul_eq_mul,
          show ((729 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 729 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- Lattice-sum Kato tail bound: if `K(s, y) ≤ A * (1 + ‖q‖)^{-4}` on every lattice ball
`ball (x₀ + (r/2) • q) r` for `s ∈ (0, r²)`, then
`∫_0^{r²} ∫_{ℝ³} K(s, y) |u(y, s)| |v(y, s)| ≤ A * r^3 * Slat * M_u * M_v`. -/
theorem lintegral_lattice_tail_kato {α : ℝ} (hα : α ≤ 0) {T : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (hv : AEStronglyMeasurable (Function.uncurry v)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (huT : katoSolutionSeminorm α T u ≠ ⊤) (hvT : katoSolutionSeminorm α T v ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r A Slat : ℝ} (hr : 0 < r)
    (hrT : ENNReal.ofReal (r ^ 2) < T) (hA : 0 ≤ A)
    (hSlat : ∑' q : Fin 3 → ℤ, ENNReal.ofReal
      ((1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : EuclideanSpace ℝ (Fin 3))‖) ^ (-4 : ℝ)) ≤
      ENNReal.ofReal Slat) {K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : ∀ (q : Fin 3 → ℤ) (s : ℝ), s ∈ Ioo (0 : ℝ) (r ^ 2) →
      ∀ y : EuclideanSpace ℝ (Fin 3),
        y ∈ ball (x₀ + (r / 2) • WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))) r →
        K s y ≤ A * (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) :
          EuclideanSpace ℝ (Fin 3))‖) ^ (-4 : ℝ)) :
    ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (K s y * (|u y s| * |v y s|)) ≤
      ENNReal.ofReal (A * r ^ (3 : ℝ) * Slat *
        ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal)) := by
  set Mu : ℝ := (katoSolutionSeminorm α T u).toReal
  set Mv : ℝ := (katoSolutionSeminorm α T v).toReal
  set center : (Fin 3 → ℤ) → E3 := fun q ↦ x₀ + (r / 2) • WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))
  set μr : Measure (ℝ × E3) := (volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod volume
  have hm_uv : AEMeasurable (fun p : ℝ × E3 ↦ ENNReal.ofReal (|u p.2 p.1| * |v p.2 p.1|)) μr :=
    (((hu.norm.aemeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).mul
      (hv.norm.aemeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).ennreal_ofReal
  have hmeas_q (q : Fin 3 → ℤ) : AEMeasurable (fun p : ℝ × E3 ↦ (ball (center q) r).indicator
      (fun y ↦ ENNReal.ofReal (A *
        (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ)) *
        ENNReal.ofReal (|u y p.1| * |v y p.1|)) p.2) μr := by
    set cq : ℝ≥0∞ := ENNReal.ofReal (A *
      (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ))
    exact (((aemeasurable_const (b := cq)).mul hm_uv).indicator
      (MeasurableSet.univ.prod (measurableSet_ball (x := center q) (ε := r)))).congr
      (.of_forall fun p ↦ by by_cases hy : p.2 ∈ ball (center q) r <;> simp [hy, cq])
  calc ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y : E3, ENNReal.ofReal (K s y * (|u y s| * |v y s|))
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y : E3, ∑' q : Fin 3 → ℤ, (ball (center q) r).indicator
          (fun y ↦ ENNReal.ofReal (A *
            (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ)) *
            ENNReal.ofReal (|u y s| * |v y s|)) y := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ lintegral_mono fun y ↦ ?_
        obtain ⟨q, hq⟩ := mem_iUnion.mp (cover_univ_by_lattice_balls x₀ hr (mem_univ y))
        refine le_trans ?_ (le_tsum (fun q ↦ (ball (center q) r).indicator (fun y ↦
          ENNReal.ofReal (A *
            (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ)) *
            ENNReal.ofReal (|u y s| * |v y s|)) y) q)
        rw [indicator_of_mem hq, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK q s hs y hq) (by positivity))
    _ = ∑' q : Fin 3 → ℤ, ENNReal.ofReal (A *
          (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ)) *
          ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball (center q) r,
            ENNReal.ofReal (|u y s| * |v y s|) := by
        rw [← lintegral_prod _ (AEMeasurable.tsum hmeas_q), lintegral_tsum hmeas_q]
        refine tsum_congr fun q ↦ ?_
        rw [lintegral_prod _ (hmeas_q q)]
        simp_rw [lintegral_indicator measurableSet_ball,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑' q : Fin 3 → ℤ, ENNReal.ofReal (A * r ^ (3 : ℝ) * (Mu * Mv)) *
          ENNReal.ofReal ((1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ)) := by
        refine tsum_le_tsum fun q ↦ ?_
        refine (mul_le_mul_right (box_cauchySchwarz_kato hα hu hv huT hvT (center q) hr hrT)
          _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
        congr 1; ring
    _ ≤ ENNReal.ofReal (A * r ^ (3 : ℝ) * Slat * (Mu * Mv)) := by
        rw [ENNReal.tsum_mul_left]
        refine (mul_le_mul_right hSlat _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
        congr 1; ring

/-- Pointwise Kato product bound on `(t / 2, t)`: `|u y s| * |v y s| ≤ 2 t⁻¹ M_u M_v`. -/
private lemma abs_mul_abs_le_two_inv_t {α : ℝ} {T : ℝ≥0∞} {u v : E3 → ℝ → ℝ}
    (huT : katoSolutionSeminorm α T u ≠ ⊤) (hvT : katoSolutionSeminorm α T v ≠ ⊤)
    {t s : ℝ} (ht : 0 < t) (htT : ENNReal.ofReal t < T) (hs : s ∈ Ioo (t / 2) t) (y : E3) :
    |u y s| * |v y s| ≤ 2 * t⁻¹ *
      ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal) := by
  have hspos : 0 < s := by linarith [hs.1]
  have h1 : Real.sqrt s * |u y s| ≤ (katoSolutionSeminorm α T u).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal huT).mp (le_katoSolutionSeminorm_sup y hspos
      ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt htT))
  have h2 : Real.sqrt s * |v y s| ≤ (katoSolutionSeminorm α T v).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hvT).mp (le_katoSolutionSeminorm_sup y hspos
      ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt htT))
  have hmul : s * (|u y s| * |v y s|) ≤
      (katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal := by
    have := mul_le_mul h1 h2 (by positivity) ENNReal.toReal_nonneg
    rwa [show Real.sqrt s * |u y s| * (Real.sqrt s * |v y s|) =
      (Real.sqrt s) ^ 2 * (|u y s| * |v y s|) by ring, Real.sq_sqrt hspos.le] at this
  have hsinv : s⁻¹ ≤ 2 * t⁻¹ := by
    rw [show (2 : ℝ) * t⁻¹ = (t / 2)⁻¹ by field_simp [ht.ne']]
    exact inv_anti₀ (half_pos ht) hs.1.le
  calc |u y s| * |v y s| = s⁻¹ * (s * (|u y s| * |v y s|)) := by field_simp [hspos.ne']
    _ ≤ s⁻¹ * _ := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ ≤ 2 * t⁻¹ * _ := mul_le_mul_of_nonneg_right hsinv
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private lemma Ioo_eq_union_half (t : ℝ) : Ioo (0 : ℝ) t = Ioo (0 : ℝ) (t / 2) ∪ Ico (t / 2) t := by
  ext s; simp only [mem_Ioo, mem_union, mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge s (t / 2)).imp (⟨h1, ·⟩) (⟨·, h2⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩

/-- Universal `L¹` bound on `|K_{jkl}(t - s, x - y)| * (|u(y, s)| * |v(y, s)|)` over
`(0, t) × ℝ³` for scalar finite-Kato fields (`α ≤ 0`). -/
private lemma exists_lintegral_oseenKernel_mul_le :
    ∃ C > 0, ∀ {α : ℝ}, α ≤ 0 → ∀ {T : ℝ≥0∞} {u v : E3 → ℝ → ℝ},
      AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E3).prod volume) →
      AEStronglyMeasurable (Function.uncurry v) ((volume : Measure E3).prod volume) →
      katoSolutionSeminorm α T u ≠ ⊤ → katoSolutionSeminorm α T v ≠ ⊤ →
      ∀ (j k l : Fin 3) (x : E3) {t : ℝ}, 0 < t → ENNReal.ofReal t < T →
        ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : E3,
          ENNReal.ofReal (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s| * |v y s|)) ≤
        ENNReal.ofReal (C * (Real.sqrt t)⁻¹ *
          ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal)) := by
  obtain ⟨CK, hCK, hK⟩ := exists_abs_oseenTensorKernel_le
  obtain ⟨Slat, hSlat_pos, hlat_sum⟩ := lattice_sum_le_cube
  set L1 : ℝ := ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∫ z : E3, |oseenTensorKernel j k l 1 z|
  have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hL1_le (j k l : Fin 3) : ∫ z : E3, |oseenTensorKernel j k l 1 z| ≤ L1 := by
    have hnn (j' k' l' : Fin 3) : 0 ≤ ∫ z : E3, |oseenTensorKernel j' k' l' 1 z| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    exact (Finset.single_le_sum (f := fun l' ↦ ∫ z : E3, |oseenTensorKernel j k l' 1 z|)
      (fun l' _ ↦ hnn j k l') (Finset.mem_univ l)).trans
      ((Finset.single_le_sum (f := fun k' ↦ ∑ l' : Fin 3, ∫ z : E3, |oseenTensorKernel j k' l' 1 z|)
        (fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ hnn j k' l') (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun j' ↦ ∑ k' : Fin 3, ∑ l' : Fin 3,
          ∫ z : E3, |oseenTensorKernel j' k' l' 1 z|)
          (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ hnn j' k' l')
          (Finset.mem_univ j)))
  refine ⟨2 * Real.sqrt 2 * L1 + 1024 * CK * Slat + 1, by positivity,
    fun {α} hα {T u v} hu hv huT hvT j k l x {t} ht htT ↦ ?_⟩
  set Mu : ℝ := (katoSolutionSeminorm α T u).toReal
  set Mv : ℝ := (katoSolutionSeminorm α T v).toReal
  have hMu_nn : 0 ≤ Mu := ENNReal.toReal_nonneg; have hMv_nn : 0 ≤ Mv := ENNReal.toReal_nonneg
  have hnear : ∫⁻ s in Ico (t / 2) t, ∫⁻ y : E3,
      ENNReal.ofReal (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s| * |v y s|)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * L1 * (Real.sqrt t)⁻¹ * (Mu * Mv)) := by
    have hslice (s : ℝ) (hs : s ∈ Ioo (t / 2) t) :
        ∫⁻ y : E3,
          ENNReal.ofReal (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s| * |v y s|)) ≤
          ENNReal.ofReal (2 * L1 * (Mu * Mv) * t⁻¹) *
            ENNReal.ofReal (Real.sqrt (t - s))⁻¹ := by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hK_eq : ∫⁻ y, ENNReal.ofReal |oseenTensorKernel j k l (t - s) (x - y)| =
          ENNReal.ofReal ((Real.sqrt (t - s))⁻¹ * ∫ z, |oseenTensorKernel j k l 1 z|) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (((integrable_oseenTensorKernel j k l hts).abs).comp_sub_left x)
          (ae_of_all _ fun _ ↦ abs_nonneg _),
          integral_sub_left_eq_self (fun z ↦ |oseenTensorKernel j k l (t - s) z|) volume x,
          integral_abs_oseenTensorKernel j k l hts]
      calc ∫⁻ y, ENNReal.ofReal (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s| * |v y s|))
        _ ≤ ENNReal.ofReal (2 * t⁻¹ * (Mu * Mv)) *
              ∫⁻ y, ENNReal.ofReal |oseenTensorKernel j k l (t - s) (x - y)| := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn))]
            exact ENNReal.ofReal_le_ofReal (by
              rw [mul_comm |oseenTensorKernel j k l (t - s) (x - y)|]
              exact mul_le_mul_of_nonneg_right
                (abs_mul_abs_le_two_inv_t huT hvT ht htT hs y) (abs_nonneg _))
        _ ≤ ENNReal.ofReal (2 * L1 * (Mu * Mv) * t⁻¹) *
              ENNReal.ofReal (Real.sqrt (t - s))⁻¹ := by
            rw [hK_eq, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn)),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL1_nn)
                (mul_nonneg hMu_nn hMv_nn)) (by positivity))]
            refine ENNReal.ofReal_le_ofReal ?_
            have hnn : 0 ≤ 2 * t⁻¹ * (Mu * Mv) * (Real.sqrt (t - s))⁻¹ :=
              mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn)) (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left (hL1_le j k l) hnn]
    have hint_sqrt : ∫⁻ s in Ioo (t / 2) t, ENNReal.ofReal (Real.sqrt (t - s))⁻¹ =
        ENNReal.ofReal (Real.sqrt 2 * Real.sqrt t) := by
      have hchg : ∫⁻ s in Ioo (t / 2) t, ENNReal.ofReal (Real.sqrt (t - s))⁻¹ =
          ∫⁻ τ in Ioo (0 : ℝ) (t / 2), ENNReal.ofReal (τ ^ (-1 / 2 : ℝ)) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) (fun τ ↦
            (Ioo (0 : ℝ) (t / 2)).indicator (fun w ↦ ENNReal.ofReal (w ^ (-1 / 2 : ℝ))) τ) t]
        refine lintegral_congr fun s ↦ ?_
        have hmem : t - s ∈ Ioo (0 : ℝ) (t / 2) ↔ s ∈ Ioo (t / 2) t := by
          simp only [mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
        by_cases hs : s ∈ Ioo (t / 2) t
        · simp only [indicator_of_mem hs, indicator_of_mem (hmem.mpr hs)]
          congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_pos.mpr hs.2).le]; norm_num
        · simp [hs, mt hmem.mp hs]
      rw [hchg, ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos ht).le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num)))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ Real.rpow_nonneg hτ.1.le _)]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (half_pos ht).le,
        integral_rpow (Or.inl (by norm_num)), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow, Real.sqrt_div ht.le]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [hsq2]
    rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
    refine ((setLIntegral_mono' measurableSet_Ioo hslice).trans_eq
      (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint_sqrt])).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL1_nn)
      (mul_nonneg hMu_nn hMv_nn)) (by positivity))]
    congr 1; have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']; rw [hst]
  have hfar : ∫⁻ s in Ioo (0 : ℝ) (t / 2), ∫⁻ y : E3,
      ENNReal.ofReal (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s| * |v y s|)) ≤
      ENNReal.ofReal (1024 * CK * Slat * (Real.sqrt t)⁻¹ * (Mu * Mv)) := by
    set r : ℝ := Real.sqrt (t / 2); have hr : 0 < r := Real.sqrt_pos.mpr (half_pos ht)
    have hr2 : r ^ 2 = t / 2 := Real.sq_sqrt (half_pos ht).le
    have hrT : ENNReal.ofReal (r ^ 2) < T :=
      (ENNReal.ofReal_le_ofReal (by rw [hr2]; linarith)).trans_lt htT
    rw [← hr2]
    refine (lintegral_lattice_tail_kato hα hu hv huT hvT x hr hrT (A := 256 * CK * r ^ (-4 : ℝ))
      (by positivity) hlat_sum (K := fun s y ↦ |oseenTensorKernel j k l (t - s) (x - y)|)
      fun q s hs y hy ↦ ?_).trans ?_
    · set qv : E3 := WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))
      have hsqts : r ≤ Real.sqrt (t - s) := Real.sqrt_le_sqrt (by linarith [hs.2, hr2])
      have htri : (r / 2) * ‖qv‖ - r ≤ ‖x - y‖ := by
        have h1 : ‖y - (x + (r / 2) • qv)‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
        have h3 := norm_sub_le (y - x) (y - (x + (r / 2) • qv))
        rw [show (y - x) - (y - (x + (r / 2) • qv)) = (r / 2) • qv by abel,
          norm_smul, Real.norm_of_nonneg (half_pos hr).le, norm_sub_rev y x] at h3
        linarith
      refine (hK j k l (by linarith [hs.2, hr2]) (x - y)).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (show (r / 4) * (1 + ‖qv‖) ≤ ‖x - y‖ + Real.sqrt (t - s) by
            linarith [norm_nonneg (x - y)]) (by norm_num)) hCK.le).trans_eq ?_)
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hr.le (by positivity),
        show (4 : ℝ) ^ (-4 : ℝ) = (256 : ℝ)⁻¹ by rw [Real.rpow_neg (by positivity)]; norm_num]
      ring
    · refine ENNReal.ofReal_le_ofReal ?_
      have hrpow : r ^ (-4 : ℝ) * r ^ (3 : ℝ) = r⁻¹ := by
        rw [← Real.rpow_add hr, show (-4 : ℝ) + 3 = -1 by norm_num, Real.rpow_neg_one]
      have hr_inv : r⁻¹ ≤ 4 * (Real.sqrt t)⁻¹ := by
        rw [show r = Real.sqrt (t / 2) from rfl, Real.sqrt_div ht.le, inv_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (by positivity)
      have h1 : 256 * CK * r ^ (-4 : ℝ) * r ^ (3 : ℝ) * Slat * (Mu * Mv) =
          256 * CK * Slat * (Mu * Mv) * r⁻¹ := by
        linear_combination (256 * CK * Slat * (Mu * Mv)) * hrpow
      rw [h1]
      have hnn : 0 ≤ 256 * CK * Slat * (Mu * Mv) :=
        mul_nonneg (mul_nonneg (by positivity) hSlat_pos.le) (mul_nonneg hMu_nn hMv_nn)
      nlinarith [mul_le_mul_of_nonneg_left hr_inv hnn]
  have hdisj : Disjoint (Ioo (0 : ℝ) (t / 2)) (Ico (t / 2) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [Ioo_eq_union_half t, lintegral_union measurableSet_Ico hdisj]
  refine (add_le_add hfar hnear).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn))
    (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn))]
  exact ENNReal.ofReal_le_ofReal (by
    have hnonneg : 0 ≤ (Real.sqrt t)⁻¹ * (Mu * Mv) :=
      mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn)
    nlinarith)

/-- Universal `L^∞` bound on the heat Duhamel integral
`∫_0^t ∫_{ℝ³} W_{t - s}(x - y) |u(y, s)| |v(y, s)| dy ds ≤ C * M_u * M_v` for `α ≤ 0` and
`0 < t < T`. -/
theorem exists_lintegral_heatKernel_mul_le :
    ∃ C > 0, ∀ {α : ℝ}, α ≤ 0 → ∀ {T : ℝ≥0∞} {u v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ},
      AEStronglyMeasurable (Function.uncurry u)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) →
      AEStronglyMeasurable (Function.uncurry v)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) →
      katoSolutionSeminorm α T u ≠ ⊤ → katoSolutionSeminorm α T v ≠ ⊤ →
      ∀ (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}, 0 < t → ENNReal.ofReal t < T →
        ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (TauCeti.heatKernel (t - s) (x - y) * (|u y s| * |v y s|)) ≤
        ENNReal.ofReal (C * ((katoSolutionSeminorm α T u).toReal *
          (katoSolutionSeminorm α T v).toReal)) := by
  obtain ⟨Slat, hSlat_pos, hlat_sum⟩ := lattice_sum_le_cube
  refine ⟨1 + 32768 * Slat, by positivity, fun {α} hα {T u v} hu hv huT hvT x {t} ht htT ↦ ?_⟩
  set Mu : ℝ := (katoSolutionSeminorm α T u).toReal
  set Mv : ℝ := (katoSolutionSeminorm α T v).toReal
  have hMu_nn : 0 ≤ Mu := ENNReal.toReal_nonneg; have hMv_nn : 0 ≤ Mv := ENNReal.toReal_nonneg
  have hnear : ∫⁻ s in Ico (t / 2) t, ∫⁻ y : E3,
      ENNReal.ofReal (TauCeti.heatKernel (t - s) (x - y) * (|u y s| * |v y s|)) ≤
      ENNReal.ofReal (1 * (Mu * Mv)) := by
    have hslice (s : ℝ) (hs : s ∈ Ioo (t / 2) t) :
        ∫⁻ y : E3, ENNReal.ofReal (TauCeti.heatKernel (t - s) (x - y) * (|u y s| * |v y s|)) ≤
          ENNReal.ofReal (2 * t⁻¹ * (Mu * Mv)) := by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      calc ∫⁻ y : E3, ENNReal.ofReal (TauCeti.heatKernel (t - s) (x - y) * (|u y s| * |v y s|))
        _ ≤ ENNReal.ofReal (2 * t⁻¹ * (Mu * Mv)) *
              ∫⁻ y : E3, ENNReal.ofReal (TauCeti.heatKernel (t - s) (x - y)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn))]
            exact ENNReal.ofReal_le_ofReal <| by
              rw [mul_comm (2 * t⁻¹ * (Mu * Mv))]
              exact mul_le_mul_of_nonneg_left
                (abs_mul_abs_le_two_inv_t huT hvT ht htT hs y) (TauCeti.heatKernel_pos hts _).le
        _ = ENNReal.ofReal (2 * t⁻¹ * (Mu * Mv)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              ((TauCeti.integrable_heatKernel (E := E3) hts).comp_sub_left x)
              (.of_forall fun _ ↦ (TauCeti.heatKernel_pos hts _).le),
              integral_sub_left_eq_self (fun z : E3 ↦ TauCeti.heatKernel (t - s) z) volume x,
              TauCeti.integral_heatKernel (E := E3) hts, ENNReal.ofReal_one, mul_one]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    refine ((setLIntegral_mono' measurableSet_Ioo hslice).trans_eq (by
      rw [setLIntegral_const, Real.volume_Ioo, show t - t / 2 = t / 2 by ring,
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn))])).trans_eq ?_
    congr 1; field_simp [ht.ne']
  have hfar : ∫⁻ s in Ioo (0 : ℝ) (t / 2), ∫⁻ y : E3,
      ENNReal.ofReal (TauCeti.heatKernel (t - s) (x - y) * (|u y s| * |v y s|)) ≤
      ENNReal.ofReal (32768 * Slat * (Mu * Mv)) := by
    set r : ℝ := Real.sqrt (t / 2); have hr : 0 < r := Real.sqrt_pos.mpr (half_pos ht)
    have hr2 : r ^ 2 = t / 2 := Real.sq_sqrt (half_pos ht).le
    have hrT : ENNReal.ofReal (r ^ 2) < T :=
      (ENNReal.ofReal_le_ofReal (by rw [hr2]; linarith)).trans_lt htT
    rw [← hr2]
    refine (lintegral_lattice_tail_kato hα hu hv huT hvT x hr hrT (A := 32768 * r ^ (-3 : ℝ))
      (by positivity) hlat_sum (K := fun s y ↦ TauCeti.heatKernel (t - s) (x - y))
      fun q s hs y hy ↦ ?_).trans_eq ?_
    · have hts : r ^ 2 ≤ t - s := by linarith [hs.2, hr2]
      have hts_le : t - s ≤ 2 * r ^ 2 := by linarith [hs.1, hr2]
      set qv : E3 := WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))
      rw [TauCeti.heatKernel_apply, finrank_fin3]
      have hcoeff : (4 * Real.pi * (t - s)) ^ (-(3 : ℝ) / 2) ≤ r ^ (-3 : ℝ) :=
        (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr)
          (by nlinarith [Real.two_le_pi, sq_pos_of_pos hr]) (by norm_num)).trans_eq
          (by rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; norm_num)
      have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (4 * (t - s))) ≤ 32768 * (1 + ‖qv‖) ^ (-4 : ℝ) := by
        have hqpos : 0 < 1 + ‖qv‖ := by positivity
        rw [Real.rpow_neg hqpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hqpos 4)]
        by_cases hq5 : ‖qv‖ ≤ 5
        · have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (4 * (t - s))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by nlinarith [sq_pos_of_pos hr]))
          have hpow4 : (1 + ‖qv‖) ^ (4 : ℝ) ≤ 1296 :=
            (Real.rpow_le_rpow hqpos.le (by linarith : 1 + ‖qv‖ ≤ (6 : ℝ))
              (by norm_num)).trans_eq (by norm_num)
          nlinarith [Real.exp_pos (-‖x - y‖ ^ 2 / (4 * (t - s)))]
        · push Not at hq5
          have hdist : ‖y - (x + (r / 2) • qv)‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
          have hxy : r / 4 * (1 + ‖qv‖) ≤ ‖x - y‖ := by
            have htri := norm_sub_le (y - x) (y - (x + (r / 2) • qv))
            rw [show (y - x) - (y - (x + (r / 2) • qv)) = (r / 2) • qv by abel, norm_smul,
              Real.norm_of_nonneg (half_pos hr).le, norm_sub_rev y x] at htri
            nlinarith [norm_nonneg (x - y)]
          set u : ℝ := ‖x - y‖ ^ 2 / (4 * (t - s))
          have hts_pos : 0 < t - s := (sq_pos_of_pos hr).trans_le hts
          have hu_ge : (1 + ‖qv‖) ^ 2 / 128 ≤ u :=
            calc (1 + ‖qv‖) ^ 2 / 128
              _ = (r / 4 * (1 + ‖qv‖)) ^ 2 / (8 * r ^ 2) := by field_simp [hr.ne']; ring
              _ ≤ ‖x - y‖ ^ 2 / (8 * r ^ 2) := div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hxy 2) (by positivity)
              _ ≤ ‖x - y‖ ^ 2 / (4 * (t - s)) := div_le_div_of_nonneg_left (sq_nonneg _)
                  (by positivity) (by linarith)
          have hexp_inv : Real.exp (-u) * u ^ 2 ≤ 2 := by
            have hu_nn : 0 ≤ u := by positivity
            have h1 := Real.sum_le_exp_of_nonneg hu_nn 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1
            rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos u)]; linarith
          rw [show -‖x - y‖ ^ 2 / (4 * (t - s)) = -u by ring,
            show (1 + ‖qv‖) ^ (4 : ℝ) = ((1 + ‖qv‖) ^ 2) ^ 2 by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
          have hprod : Real.exp (-u) * ((1 + ‖qv‖) ^ 2 / 128) ^ 2 ≤ 2 :=
            (mul_le_mul_of_nonneg_left (by nlinarith [hu_ge]) (Real.exp_pos _).le).trans hexp_inv
          linarith
      calc (4 * Real.pi * (t - s)) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * (t - s)))
        _ ≤ r ^ (-3 : ℝ) * (32768 * (1 + ‖qv‖) ^ (-4 : ℝ)) :=
            mul_le_mul hcoeff hexp_le (Real.exp_pos _).le (Real.rpow_nonneg hr.le _)
        _ = 32768 * r ^ (-3 : ℝ) * (1 + ‖qv‖) ^ (-4 : ℝ) := by ring
    · congr 1
      have hrpow : r ^ (-3 : ℝ) * r ^ (3 : ℝ) = 1 := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
      linear_combination (32768 * Slat * (Mu * Mv)) * hrpow
  have hdisj : Disjoint (Ioo (0 : ℝ) (t / 2)) (Ico (t / 2) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [Ioo_eq_union_half t, lintegral_union measurableSet_Ico hdisj]
  refine (add_le_add hfar hnear).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn))
    (mul_nonneg (by positivity) (mul_nonneg hMu_nn hMv_nn))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hMu_nn hMv_nn])

/-- Joint integrability of `(s, y) ↦ K_{jkl}(t - s, x - y) * (u_k(y, s) * v_l(y, s))` on
`(0, t) × ℝ³` whenever `α ≤ 0`, `0 < t < T`, and `u, v` have finite Kato seminorms. -/
theorem integrable_oseenKernel_mul_of_kato {α : ℝ} (hα : α ≤ 0) {T : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (hv : AEStronglyMeasurable (Function.uncurry v)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (huT : katoSolutionSeminorm α T u ≠ ⊤) (hvT : katoSolutionSeminorm α T v ≠ ⊤)
    (j k l : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 < t)
    (htT : ENNReal.ofReal t < T) :
    Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        oseenTensorKernel j k l (t - p.1) (x - p.2) * (u p.2 p.1 * v p.2 p.1))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
  obtain ⟨C, _, hbound⟩ := exists_lintegral_oseenKernel_mul_le
  have hmu : AEStronglyMeasurable (fun p : ℝ × E3 ↦ u p.2 p.1)
      ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) :=
    (hu.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
      ).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmv : AEStronglyMeasurable (fun p : ℝ × E3 ↦ v p.2 p.1)
      ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) :=
    (hv.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
      ).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hm := (aestronglyMeasurable_oseenTensorKernel_sub j k l x).mul (hmu.mul hmv)
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun p : ℝ × E3 ↦
      ‖oseenTensorKernel j k l (t - p.1) (x - p.2) * (u p.2 p.1 * v p.2 p.1)‖ₑ) =
      fun p ↦ ENNReal.ofReal (|oseenTensorKernel j k l (t - p.1) (x - p.2)| *
        (|u p.2 p.1| * |v p.2 p.1|)) := by
    ext p; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul]
  rw [heq, lintegral_prod _ (by rw [← heq]; exact hm.eNorm)]
  exact (hbound hα hu hv huT hvT j k l x ht htT).trans_lt ENNReal.ofReal_lt_top

/-- **Quadratic difference identity** on `(0, T)` for finite-Kato velocity fields:
`ℬ(u, u)(x, t) - ℬ(v, v)(x, t) = ℬ(u, u - v)(x, t) + ℬ(u - v, v)(x, t)`. -/
theorem oseenBilinear_self_sub_self_of_kato {α : ℝ} (hα : α ≤ 0) {T : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ u y s k)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (hv : ∀ l, AEStronglyMeasurable (Function.uncurry fun y s ↦ v y s l)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume))
    (huT : vecKatoSolutionSeminorm α T u ≠ ⊤) (hvT : vecKatoSolutionSeminorm α T v ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 < t) (htT : ENNReal.ofReal t < T) :
    oseenBilinear u u x t - oseenBilinear v v x t =
      oseenBilinear u (u - v) x t + oseenBilinear (u - v) v x t := by
  have hwk (w : E3 → ℝ → E3) (hwT : vecKatoSolutionSeminorm α T w ≠ ⊤) (k : Fin 3) :
      katoSolutionSeminorm α T (fun y s ↦ w y s k) ≠ ⊤ :=
    ne_top_of_le_ne_top hwT (Finset.single_le_sum
      (f := fun i ↦ katoSolutionSeminorm α T (fun y s ↦ w y s i))
      (fun _ _ ↦ bot_le) (Finset.mem_univ k))
  have huk := hwk u huT; have hvk := hwk v hvT
  have hsubk (k : Fin 3) : katoSolutionSeminorm α T (fun y s ↦ (u - v) y s k) ≠ ⊤ := by
    have hvneg : AEStronglyMeasurable (Function.uncurry (fun y s ↦ -(v y s k)))
        ((volume : Measure E3).prod volume) := (hv k).neg
    have hle : katoSolutionSeminorm α T (fun y s ↦ (u - v) y s k) ≤
        katoSolutionSeminorm α T (fun y s ↦ u y s k) +
          katoSolutionSeminorm α T (fun y s ↦ v y s k) := by
      have h := katoSolutionSeminorm_add_le (α := α) (T := T) (hu k) hvneg
      rw [show (fun y s ↦ (u - v) y s k) = fun y s ↦ u y s k + -(v y s k) by
        ext y s; simp [sub_eq_add_neg]]
      exact h.trans_eq (by congr 1; exact katoSolutionSeminorm_neg α T (fun y s ↦ v y s k))
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨huk k, hvk k⟩) hle
  ext j; simp only [PiLp.sub_apply, PiLp.add_apply, oseenBilinear_apply]
  have hint (w₁ w₂ : E3 → ℝ → E3)
      (hw₁ : ∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ w₁ y s k)
        ((volume : Measure E3).prod volume))
      (hw₂ : ∀ l, AEStronglyMeasurable (Function.uncurry fun y s ↦ w₂ y s l)
        ((volume : Measure E3).prod volume))
      (hw₁T : ∀ k, katoSolutionSeminorm α T (fun y s ↦ w₁ y s k) ≠ ⊤)
      (hw₂T : ∀ l, katoSolutionSeminorm α T (fun y s ↦ w₂ y s l) ≠ ⊤) :
      Integrable (fun p : ℝ × E3 ↦ ∑ k : Fin 3, ∑ l : Fin 3,
        oseenTensorKernel j k l (t - p.1) (x - p.2) * (w₁ p.2 p.1 k * w₂ p.2 p.1 l))
        ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_oseenKernel_mul_of_kato hα (hw₁ k) (hw₂ l) (hw₁T k) (hw₂T l) j k l x ht htT
  have hI_uu := hint u u hu hu huk huk; have hI_vv := hint v v hv hv hvk hvk
  have hI_ud := hint u (u - v) hu (fun k ↦ (hu k).sub (hv k)) huk hsubk
  have hI_dv := hint (u - v) v (fun k ↦ (hu k).sub (hv k)) hv hsubk hvk
  rw [← integral_prod _ hI_uu, ← integral_prod _ hI_vv, ← integral_prod _ hI_ud,
    ← integral_prod _ hI_dv, neg_sub_neg, ← integral_sub hI_vv hI_uu,
    ← neg_add, ← integral_add hI_ud hI_dv, ← integral_neg]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Pi.sub_apply, PiLp.sub_apply, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Pointwise Kato bilinear estimate for all `α ≤ 0`**:
`√t ‖ℬ(u, v)(x, t)‖ ≤ C ‖u‖_{X_{3 + 2α, T}} ‖v‖_{X_{3 + 2α, T}}`
for `x ∈ ℝ³` and `0 < t < T`. -/
theorem exists_sqrt_mul_norm_oseenBilinear_le :
    ∃ C > 0, ∀ {α : ℝ}, α ≤ 0 → ∀ {T : ℝ≥0∞}
      {u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ u y s k)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) →
      (∀ l, AEStronglyMeasurable (Function.uncurry fun y s ↦ v y s l)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) →
      ∀ (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}, 0 < t → ENNReal.ofReal t < T →
        ENNReal.ofReal (Real.sqrt t * ‖oseenBilinear u v x t‖) ≤
          ENNReal.ofReal C *
            (vecKatoSolutionSeminorm α T u * vecKatoSolutionSeminorm α T v) := by
  obtain ⟨C₀, hC₀, hscalar⟩ := exists_lintegral_oseenKernel_mul_le
  refine ⟨3 * C₀, by positivity, fun {α} hα {T u v} hu hv x {t} ht htT ↦ ?_⟩
  have hvanish (w : E3 → ℝ → E3) (hw0 : vecKatoSolutionSeminorm α T w = 0)
      (y : E3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) t) (i : Fin 3) : w y s i = 0 := by
    have hi0 : katoSolutionSeminorm α T (fun y s ↦ w y s i) = 0 :=
      le_antisymm ((Finset.single_le_sum
        (f := fun j ↦ katoSolutionSeminorm α T (fun y s ↦ w y s j))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans_eq hw0) bot_le
    have hle := le_katoSolutionSeminorm_sup (α := α) (T := T) (u := fun y s ↦ w y s i)
      y hs.1 ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt htT)
    rw [hi0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle (Real.sqrt_pos.mpr hs.1))
      (abs_nonneg _))
  by_cases hu_top : vecKatoSolutionSeminorm α T u = ⊤
  · by_cases hv0 : vecKatoSolutionSeminorm α T v = 0
    · have hB0 : oseenBilinear u v x t = 0 := by
        ext j; rw [oseenBilinear_apply, PiLp.zero_apply, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [hvanish v hv0 _ hs]
      simp [hB0]
    · rw [hu_top, ENNReal.top_mul hv0,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  by_cases hv_top : vecKatoSolutionSeminorm α T v = ⊤
  · by_cases hu0 : vecKatoSolutionSeminorm α T u = 0
    · have hB0 : oseenBilinear u v x t = 0 := by
        ext j; rw [oseenBilinear_apply, PiLp.zero_apply, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [hvanish u hu0 _ hs]
      simp [hB0]
    · rw [hv_top, ENNReal.mul_top hu0,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  set Mu : Fin 3 → ℝ := fun k ↦ (katoSolutionSeminorm α T (fun y s ↦ u y s k)).toReal
  set Mv : Fin 3 → ℝ := fun l ↦ (katoSolutionSeminorm α T (fun y s ↦ v y s l)).toReal
  have hMu_lt (k : Fin 3) : katoSolutionSeminorm α T (fun y s ↦ u y s k) ≠ ⊤ :=
    ne_top_of_le_ne_top hu_top (Finset.single_le_sum
      (f := fun k' ↦ katoSolutionSeminorm α T (fun y s ↦ u y s k'))
      (fun _ _ ↦ bot_le) (Finset.mem_univ k))
  have hMv_lt (l : Fin 3) : katoSolutionSeminorm α T (fun y s ↦ v y s l) ≠ ⊤ :=
    ne_top_of_le_ne_top hv_top (Finset.single_le_sum
      (f := fun l' ↦ katoSolutionSeminorm α T (fun y s ↦ v y s l'))
      (fun _ _ ↦ bot_le) (Finset.mem_univ l))
  have hcomp_bound (j : Fin 3) : Real.sqrt t * |oseenBilinear u v x t j| ≤
      C₀ * (∑ k : Fin 3, Mu k) * (∑ l : Fin 3, Mv l) := by
    rw [oseenBilinear_apply, abs_neg]
    have hmeas_kl (k l : Fin 3) :
        AEMeasurable (fun p : ℝ × E3 ↦ ENNReal.ofReal
          (|oseenTensorKernel j k l (t - p.1) (x - p.2)| * (|u p.2 p.1 k| * |v p.2 p.1 l|)))
          ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) :=
      (integrable_oseenKernel_mul_of_kato hα (hu k) (hv l) (hMu_lt k) (hMv_lt l) j k l x ht htT
        ).aestronglyMeasurable.eNorm.congr (.of_forall fun p ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul])
    have h1 : ENNReal.ofReal |∫ s in Ioo (0 : ℝ) t, ∫ y : E3,
          ∑ k : Fin 3, ∑ l : Fin 3, oseenTensorKernel j k l (t - s) (x - y) *
            (u y s k * v y s l)| ≤
        ∑ k : Fin 3, ∑ l : Fin 3, ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : E3,
          ENNReal.ofReal (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s k| * |v y s l|)) := by
      have hle : ENNReal.ofReal |∫ s in Ioo (0 : ℝ) t, ∫ y : E3, ∑ k : Fin 3, ∑ l : Fin 3,
            oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l)| ≤
          ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : E3, ∑ k : Fin 3, ∑ l : Fin 3, ENNReal.ofReal
            (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s k| * |v y s l|)) := by
        have houter := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioo (0 : ℝ) t))
          (fun s ↦ ∫ y : E3, ∑ k : Fin 3, ∑ l : Fin 3,
            oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l))
        simp only [Real.eNorm_eq_ofReal_abs] at houter
        refine houter.trans (lintegral_mono fun s ↦ ?_)
        have hinner := eNorm_integral_le_lintegral_eNorm (μ := (volume : Measure E3))
          (fun y : E3 ↦ ∑ k : Fin 3, ∑ l : Fin 3,
            oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l))
        simp only [Real.eNorm_eq_ofReal_abs] at hinner
        refine hinner.trans (lintegral_mono fun y ↦ ?_)
        refine (ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ ↦ by rw [abs_mul, abs_mul])))).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
      refine hle.trans_eq ?_
      rw [← lintegral_prod _ (Finset.aemeasurable_fun_sum _ fun k _ ↦
        Finset.aemeasurable_fun_sum _ fun l _ ↦ hmeas_kl k l),
        lintegral_finsetSum' _ fun k _ ↦ Finset.aemeasurable_fun_sum _ fun l _ ↦ hmeas_kl k l]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lintegral_finsetSum' _ fun l _ ↦ hmeas_kl k l]
      exact Finset.sum_congr rfl fun l _ ↦ lintegral_prod _ (hmeas_kl k l)
    have h2 : ∑ k : Fin 3, ∑ l : Fin 3, ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : E3,
          ENNReal.ofReal (|oseenTensorKernel j k l (t - s) (x - y)| * (|u y s k| * |v y s l|)) ≤
        ENNReal.ofReal (C₀ * (Real.sqrt t)⁻¹ * ((∑ k : Fin 3, Mu k) * (∑ l : Fin 3, Mv l))) := by
      refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
        hscalar hα (hu k) (hv l) (hMu_lt k) (hMv_lt l) j k l x ht htT).trans_eq ?_
      symm
      rw [show C₀ * (Real.sqrt t)⁻¹ * ((∑ k : Fin 3, Mu k) * (∑ l : Fin 3, Mv l)) =
          ∑ k : Fin 3, ∑ l : Fin 3, C₀ * (Real.sqrt t)⁻¹ * (Mu k * Mv l) from by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul],
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)))).mp (h1.trans h2)
    exact (mul_le_mul_of_nonneg_left hreal (Real.sqrt_nonneg t)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr ht).ne']; rfl)
  have hnorm_sum : ‖oseenBilinear u v x t‖ ≤ ∑ j : Fin 3, |oseenBilinear u v x t j| := by
    set w := oseenBilinear u v x t
    have hsq : ‖w‖ ^ 2 ≤ (∑ j : Fin 3, |w j|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs]
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
    nlinarith [norm_nonneg w, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (w j)]
  have hMsum (w : E3 → ℝ → E3)
      (hw : ∀ i : Fin 3, katoSolutionSeminorm α T (fun y s ↦ w y s i) ≠ ⊤) :
      ENNReal.ofReal (∑ i : Fin 3, (katoSolutionSeminorm α T (fun y s ↦ w y s i)).toReal) =
        vecKatoSolutionSeminorm α T w := by
    rw [vecKatoSolutionSeminorm_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (hw i)
  rw [← hMsum u hMu_lt, ← hMsum v hMv_lt,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_le : Real.sqrt t * ∑ j : Fin 3, |oseenBilinear u v x t j| ≤
      3 * C₀ * ((∑ k : Fin 3, Mu k) * (∑ l : Fin 3, Mv l)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ ↦ hcomp_bound j).trans_eq (by simp; ring)
  exact (mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg t)).trans hsum_le

end MeasureTheory
