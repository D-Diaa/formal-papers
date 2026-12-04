module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kadlec–Kufner Weighted Hardy Inequalities on `(0, 1)` and `(-1, 1)`

Establishes the one-dimensional Kadlec–Kufner weighted Hardy inequalities with both
logarithmic-critical weights $(x \log^2(2/x))^{-1}$ and power weights $x^{\alpha - 1}$
($\alpha > 0$) on `(0, 1)`, together with their symmetric two-endpoint versions on `(-1, 1)` with
weights $(1 - \zeta^2)^{-1} \log^{-2}(2/(1 - \zeta^2))$ and $(1 - \zeta^2)^{\alpha - 1}$, and
`ContDiffOn` specializations.

## Main declarations

* `WeightedSobolev.hardyPowerConst`, `WeightedSobolev.hardyPowerConst_pos`.
* `WeightedSobolev.hardyLogSq_lintegral`, `WeightedSobolev.hardyLogSq_integrableOn`,
  `WeightedSobolev.hardyLogSq`.
* `WeightedSobolev.hardyPower_lintegral`, `WeightedSobolev.hardyPower_integrableOn`,
  `WeightedSobolev.hardyPower`.
* `WeightedSobolev.symmetricHardyLogSq_lintegral`,
  `WeightedSobolev.symmetricHardyLogSq_integrableOn`,
  `WeightedSobolev.symmetricHardyLogSq`, `WeightedSobolev.symmetricHardyLogSq_of_contDiffOn`.
* `WeightedSobolev.symmetricHardyPower_lintegral`,
  `WeightedSobolev.symmetricHardyPower_integrableOn`,
  `WeightedSobolev.symmetricHardyPower`, `WeightedSobolev.symmetricHardyPower_of_contDiffOn`.
-/

public section

noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Weighted Hardy Inequalities on `(0, 1)` -/

/-- Explicit constant in the power-weighted Kadlec–Kufner Hardy inequality on `(0, 1)`. -/
def hardyPowerConst (α : ℝ) : ℝ :=
  max (α⁻¹ * (2 : ℝ) ^ (α + 4)) (α ^ (-2 : ℤ) * (4 + α * (2 : ℝ) ^ (α + 2)))

/-- Defining formula for `WeightedSobolev.hardyPowerConst`. -/
theorem hardyPowerConst_def (α : ℝ) :
    hardyPowerConst α =
      max (α⁻¹ * (2 : ℝ) ^ (α + 4)) (α ^ (-2 : ℤ) * (4 + α * (2 : ℝ) ^ (α + 2))) := by
  rfl

/-- `WeightedSobolev.hardyPowerConst α` is strictly positive for `0 < α`. -/
theorem hardyPowerConst_pos {α : ℝ} (hα : 0 < α) : 0 < hardyPowerConst α := by
  rw [hardyPowerConst_def]
  exact lt_max_of_lt_left (by positivity)

private lemma aestronglyMeasurable_of_hasDerivAt_Ioo {a b : ℝ} {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    AEStronglyMeasurable f' (volume.restrict (Ioo a b)) :=
  (aestronglyMeasurable_deriv f (volume.restrict (Ioo a b))).congr
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
      (hf_deriv x hx).deriv))

private lemma sq_one_le_integral_half_one {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_sq : IntegrableOn (fun t ↦ f' t ^ 2) (Ioo (1 / 2) 1)) :
    f 1 ^ 2 ≤ ∫ t in Ioo (1 / 2 : ℝ) 1, (4 * f t ^ 2 + (1 / 2) * f' t ^ 2) := by
  have hsub_icc : Ioo (1 / 2 : ℝ) 1 ⊆ Icc 0 1 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)
  have hf_sq : IntegrableOn (fun t ↦ f t ^ 2) (Ioo (1 / 2) 1) :=
    ((hf_cont.pow 2).integrableOn_Icc).mono_set hsub_icc
  have hf_m : AEStronglyMeasurable f (volume.restrict (Ioo (1 / 2) 1)) :=
    (hf_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hsub_icc le_rfl)
  have hf'_m : AEStronglyMeasurable f' (volume.restrict (Ioo (1 / 2) 1)) :=
    (aestronglyMeasurable_of_hasDerivAt_Ioo hf_deriv).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
  have hrhs_int : IntegrableOn (fun t ↦ 2 * f t ^ 2 + (1 / 2) * f' t ^ 2) (Ioo (1 / 2) 1) :=
    (Integrable.const_mul hf_sq 2).add (Integrable.const_mul hf'_sq (1 / 2))
  have hprod_int : IntegrableOn (fun t ↦ 2 * f t * f' t) (Ioo (1 / 2) 1) := by
    refine hrhs_int.mono' ((hf_m.const_mul 2).mul hf'_m) (Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith [sq_nonneg (2 * |f t| - |f' t|), sq_abs (f t), sq_abs (f' t)]
  set E := ∫ t in Ioo (1 / 2 : ℝ) 1, (2 * f t ^ 2 + (1 / 2) * f' t ^ 2)
  have hpt : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, f 1 ^ 2 ≤ f s ^ 2 + E := by
    intro s hs
    have hsub : Ioo s 1 ⊆ Ioo (1 / 2 : ℝ) 1 := Ioo_subset_Ioo_left hs.1.le
    have hftc : ∫ t in s..1, 2 * f t * f' t = f 1 ^ 2 - f s ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le
        ((hf_cont.pow 2).mono (Icc_subset_Icc (by linarith [hs.1]) le_rfl))
        (fun t ht ↦ ((hf_deriv t ⟨by linarith [hs.1, ht.1], ht.2⟩).pow 2).congr_deriv (by ring))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).2 (hprod_int.mono_set hsub))
    have hle : ∫ t in s..1, 2 * f t * f' t ≤ E := by
      rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
      calc ∫ t in Ioo s 1, 2 * f t * f' t
          ≤ ∫ t in Ioo s 1, (2 * f t ^ 2 + (1 / 2) * f' t ^ 2) :=
            setIntegral_mono_on (hprod_int.mono_set hsub) (hrhs_int.mono_set hsub)
              measurableSet_Ioo fun t _ ↦ by nlinarith [sq_nonneg (2 * f t - f' t)]
        _ ≤ E := setIntegral_mono_set hrhs_int (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun _ h ↦ hsub h)
    linarith
  have hfin : volume (Ioo (1 / 2 : ℝ) 1) ≠ ⊤ := by simp
  have hint_avg := setIntegral_mono_on (integrableOn_const (C := f 1 ^ 2) hfin)
    (hf_sq.add (integrableOn_const (C := E) hfin)) measurableSet_Ioo hpt
  simp only [Pi.add_apply] at hint_avg
  rw [setIntegral_const, smul_eq_mul, integral_add hf_sq (integrableOn_const (C := E) hfin),
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num)] at hint_avg
  have h4 : ∫ t in Ioo (1 / 2 : ℝ) 1, (4 * f t ^ 2 + (1 / 2) * f' t ^ 2) =
      2 * (∫ t in Ioo (1 / 2 : ℝ) 1, f t ^ 2) + E := by
    rw [integral_add (Integrable.const_mul hf_sq 4) (Integrable.const_mul hf'_sq (1 / 2)),
      integral_const_mul, integral_const_mul]
    simp only [E, integral_add (Integrable.const_mul hf_sq 2) (Integrable.const_mul hf'_sq (1 / 2)),
      integral_const_mul]
    ring
  linarith

private lemma integrableOn_deriv_sq_of_lintegral_lt_top {f f' v : ℝ → ℝ} {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hv_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ v t)
    (hf'_m : AEStronglyMeasurable f' (volume.restrict (Ioo 0 1)))
    (hδ : ∃ δ > 0, ∀ t ∈ Ioo a 1, δ ≤ v t)
    (hR_lt : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (f t ^ 2 + f' t ^ 2)) < ⊤) :
    IntegrableOn (fun t ↦ f' t ^ 2) (Ioo a 1) := by
  obtain ⟨δ, hδ_pos, hvδ⟩ := hδ
  have hsub : Ioo a 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left ha.1.le
  refine ⟨(hf'_m.pow 2).mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  have hle : ∫⁻ t in Ioo a 1, ‖f' t ^ 2‖ₑ ≤
      (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (f t ^ 2 + f' t ^ 2)) := by
    calc ∫⁻ t in Ioo a 1, ‖f' t ^ 2‖ₑ
        = (ENNReal.ofReal δ)⁻¹ * ∫⁻ t in Ioo a 1, ENNReal.ofReal (δ * f' t ^ 2) := by
          rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.2 hδ_pos).ne')]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_mul hδ_pos.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hδ_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal δ)⁻¹ *
            ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (f t ^ 2 + f' t ^ 2)) := by
          refine mul_le_mul_right ((setLIntegral_mono_ae' measurableSet_Ioo
            (Eventually.of_forall fun t ht ↦ ENNReal.ofReal_le_ofReal ?_)).trans
            (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)) _
          have hvt := hvδ t ht; have hvn := hv_nonneg t (hsub ht)
          nlinarith [sq_nonneg (f t), sq_nonneg (f' t)]
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hδ_pos)) hR_lt)

private lemma hardy_general_lintegral {f f' w W v : ℝ → ℝ} {C_top c₂ C_d C : ℝ}
    (hC_top : 0 ≤ C_top) (hc₂ : 0 ≤ c₂) (hC_d : 0 ≤ C_d) (hC : 0 < C)
    (hCd_sum : C_d + 2 * c₂ ≤ C)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hw_cont : ContinuousOn w (Ioc 0 1))
    (hw_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ w x)
    (hW_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ W t)
    (hv_cont : ContinuousOn v (Ioo 0 1))
    (hv_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ v t)
    (hv_pos_on : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ t ∈ Ioo ε 1, δ ≤ v t)
    (hw_int_top : ∀ ε ∈ Ioo (0 : ℝ) 1, ∫ x in Ioo ε 1, w x ≤ C_top)
    (hw_int_le : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo ε 1, ∫ x in Ioo ε t, w x ≤ W t)
    (hW_sq : ∀ t ∈ Ioo (0 : ℝ) 1, W t ^ 2 ≤ (c₂ / 2) * w t * v t)
    (hvC_half : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, 8 * C_top ≤ v t * C)
    (hvCd_half : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, C_top ≤ v t * C_d) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (w x * f x ^ 2) ∂volume ≤
      ENNReal.ofReal C * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (f t ^ 2 + f' t ^ 2)) := by
  set R := ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (f t ^ 2 + f' t ^ 2))
  rcases eq_or_ne R ⊤ with hR | hR
  · rw [hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']; exact le_top
  have hR_lt : R < ⊤ := lt_top_iff_ne_top.2 hR
  have hf'_m : AEStronglyMeasurable f' (volume.restrict (Ioo 0 1)) :=
    aestronglyMeasurable_of_hasDerivAt_Ioo hf_deriv
  have hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) :=
    (hf_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hf_sq_int : IntegrableOn (fun t ↦ f t ^ 2) (Ioo 0 1) :=
    ((hf_cont.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hv_m : AEStronglyMeasurable v (volume.restrict (Ioo 0 1)) :=
    hv_cont.aestronglyMeasurable measurableSet_Ioo
  have hw_m : AEStronglyMeasurable w (volume.restrict (Ioo 0 1)) :=
    (hw_cont.aestronglyMeasurable measurableSet_Ioc).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  have hf'_sq_half : IntegrableOn (fun t ↦ f' t ^ 2) (Ioo (1 / 2) 1) :=
    integrableOn_deriv_sq_of_lintegral_lt_top (by norm_num) hv_nonneg hf'_m
      (hv_pos_on (1 / 2) (by norm_num)) hR_lt
  have hf1_bound : ENNReal.ofReal (2 * C_top * f 1 ^ 2) ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (C * f t ^ 2 + C_d * f' t ^ 2)) := by
    have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (by norm_num)
    have hint_half : IntegrableOn (fun t ↦ v t * (C * f t ^ 2 + C_d * f' t ^ 2))
        (Ioo (1 / 2) 1) := by
      refine ⟨(hv_m.mul (((hf_m.pow 2).const_mul C).add
        ((hf'_m.pow 2).const_mul C_d))).mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
      have hle : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ‖v t * (C * f t ^ 2 + C_d * f' t ^ 2)‖ₑ ≤
          ENNReal.ofReal (max C C_d) * R := by
        calc ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ‖v t * (C * f t ^ 2 + C_d * f' t ^ 2)‖ₑ
            ≤ ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
                ENNReal.ofReal (max C C_d * (v t * (f t ^ 2 + f' t ^ 2))) := by
              refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
              have hvn := hv_nonneg t (hsub ht)
              rw [Real.eNorm_eq_ofReal (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := mul_le_mul_of_nonneg_right (le_max_left C C_d) (sq_nonneg (f t))
              have h2 := mul_le_mul_of_nonneg_right (le_max_right C C_d) (sq_nonneg (f' t))
              nlinarith
          _ = ENNReal.ofReal (max C C_d) *
                ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (v t * (f t ^ 2 + f' t ^ 2)) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
                ENNReal.ofReal_mul (le_max_of_le_left hC.le)
          _ ≤ ENNReal.ofReal (max C C_d) * R :=
              mul_le_mul_right (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl) _
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR_lt)
    have hhalf_int : 2 * C_top * f 1 ^ 2 ≤
        ∫ t in Ioo (1 / 2 : ℝ) 1, v t * (C * f t ^ 2 + C_d * f' t ^ 2) := by
      have hsq_half := sq_one_le_integral_half_one hf_cont hf_deriv hf'_sq_half
      have h_lhs_int : IntegrableOn (fun t ↦ 2 * C_top * (4 * f t ^ 2 + (1 / 2) * f' t ^ 2))
          (Ioo (1 / 2) 1) :=
        Integrable.const_mul ((Integrable.const_mul (hf_sq_int.mono_set hsub) 4).add
          (Integrable.const_mul hf'_sq_half (1 / 2))) _
      calc 2 * C_top * f 1 ^ 2
          ≤ 2 * C_top * ∫ t in Ioo (1 / 2 : ℝ) 1, (4 * f t ^ 2 + (1 / 2) * f' t ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_half (by positivity)
        _ = ∫ t in Ioo (1 / 2 : ℝ) 1, 2 * C_top * (4 * f t ^ 2 + (1 / 2) * f' t ^ 2) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ t in Ioo (1 / 2 : ℝ) 1, v t * (C * f t ^ 2 + C_d * f' t ^ 2) := by
            refine setIntegral_mono_on h_lhs_int hint_half measurableSet_Ioo fun t ht ↦ ?_
            have h1 := mul_le_mul_of_nonneg_right (hvC_half t ht) (sq_nonneg (f t))
            have h2 := mul_le_mul_of_nonneg_right (hvCd_half t ht) (sq_nonneg (f' t))
            linarith
    calc ENNReal.ofReal (2 * C_top * f 1 ^ 2)
        ≤ ENNReal.ofReal (∫ t in Ioo (1 / 2 : ℝ) 1, v t * (C * f t ^ 2 + C_d * f' t ^ 2)) :=
          ENNReal.ofReal_le_ofReal hhalf_int
      _ = ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (v t * (C * f t ^ 2 + C_d * f' t ^ 2)) :=
          ofReal_integral_eq_lintegral_ofReal hint_half
            ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
              have hvn := hv_nonneg t (hsub ht); positivity))
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (C * f t ^ 2 + C_d * f' t ^ 2)) :=
          lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hbound_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in Ioo ε 1, ENNReal.ofReal (w x * f x ^ 2) ≤ ENNReal.ofReal C * R := by
    intro ε hε
    have hsub : Ioo ε 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hε.1.le
    have hsub_Ioc : Icc ε 1 ⊆ Ioc (0 : ℝ) 1 := Icc_subset_Ioc_left hε.1
    have hsub_Icc : Icc ε 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hε.1.le
    have hf'_sq_eps := integrableOn_deriv_sq_of_lintegral_lt_top hε hv_nonneg hf'_m
      (hv_pos_on ε hε) hR_lt
    have hf'_m_eps := hf'_m.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hf_m_eps := hf_m.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hw_m_eps := hw_m.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hprod_eps : IntegrableOn (fun t ↦ 2 * f t * f' t) (Ioo ε 1) := by
      refine ((Integrable.const_mul (hf_sq_int.mono_set hsub) 2).add
        (Integrable.const_mul hf'_sq_eps (1 / 2))).mono'
        ((hf_m_eps.const_mul 2).mul hf'_m_eps) (Eventually.of_forall fun t ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_two, Pi.add_apply]
      nlinarith [sq_nonneg (2 * |f t| - |f' t|), sq_abs (f t), sq_abs (f' t)]
    have habs_eps : IntegrableOn (fun t ↦ |f t * f' t|) (Ioo ε 1) := by
      refine ((hf_sq_int.mono_set hsub).add hf'_sq_eps).mono' (hf_m_eps.mul hf'_m_eps).norm
        (Eventually.of_forall fun t ↦ ?_)
      simp only [Real.norm_eq_abs, abs_abs, abs_mul, Pi.add_apply]
      nlinarith [sq_nonneg (|f t| - |f' t|), sq_abs (f t), sq_abs (f' t)]
    have hw_int_eps : IntegrableOn w (Ioo ε 1) :=
      ((hw_cont.mono hsub_Ioc).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hpt_x : ∀ x ∈ Ioo ε 1, ENNReal.ofReal (f x ^ 2) ≤
        ENNReal.ofReal (f 1 ^ 2) + 2 * ∫⁻ t in Ioo x 1, ENNReal.ofReal |f t * f' t| := by
      intro x hx
      have hx1 : Ioo x 1 ⊆ Ioo ε 1 := Ioo_subset_Ioo_left hx.1.le
      have hftc : ∫ t in x..1, 2 * f t * f' t = f 1 ^ 2 - f x ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le
          ((hf_cont.pow 2).mono (Icc_subset_Icc (by linarith [hε.1, hx.1]) le_rfl))
          (fun t ht ↦ ((hf_deriv t ⟨by linarith [hε.1, hx.1, ht.1], ht.2⟩).pow 2).congr_deriv
            (by ring))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le).2 (hprod_eps.mono_set hx1))
      have hneg : -(∫ t in x..1, 2 * f t * f' t) ≤ 2 * ∫ t in Ioo x 1, |f t * f' t| := by
        calc -(∫ t in x..1, 2 * f t * f' t)
            ≤ |∫ t in Ioo x 1, 2 * f t * f' t| := by
              rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
              exact neg_le_abs _
          _ ≤ ∫ t in Ioo x 1, |2 * f t * f' t| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := volume.restrict (Ioo x 1))
                  fun t ↦ 2 * f t * f' t
          _ = 2 * ∫ t in Ioo x 1, |f t * f' t| := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
                rw [mul_assoc, abs_mul, abs_two]
      calc ENNReal.ofReal (f x ^ 2)
          ≤ ENNReal.ofReal (f 1 ^ 2 + 2 * ∫ t in Ioo x 1, |f t * f' t|) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (f 1 ^ 2) + 2 * ∫⁻ t in Ioo x 1, ENNReal.ofReal |f t * f' t| := by
            rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg zero_le_two
              (integral_nonneg fun _ ↦ abs_nonneg _)), ENNReal.ofReal_mul zero_le_two,
              ofReal_integral_eq_lintegral_ofReal (habs_eps.mono_set hx1)
                (Eventually.of_forall fun _ ↦ abs_nonneg _)]
            norm_num
    set Jε := ∫⁻ x in Ioo ε 1, ENNReal.ofReal (w x * f x ^ 2)
    have hJε_lt : Jε < ⊤ := by
      have hint : IntegrableOn (fun x ↦ w x * f x ^ 2) (Ioo ε 1) :=
        (((hw_cont.mono hsub_Ioc).mul ((hf_cont.mono hsub_Icc).pow 2)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [show Jε = ∫⁻ x in Ioo ε 1, ‖w x * f x ^ 2‖ₑ from setLIntegral_congr_fun measurableSet_Ioo
        fun x hx ↦ (Real.eNorm_eq_ofReal (mul_nonneg (hw_nonneg x (hsub hx)) (sq_nonneg _))).symm]
      exact hint.hasFiniteIntegral
    let μ := volume.restrict (Ioo ε 1)
    let F : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
      if x < t then ENNReal.ofReal (w x) * ENNReal.ofReal |f t * f' t| else 0
    have hFm : AEMeasurable (Function.uncurry F) (μ.prod μ) := by
      have hset : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator fun p ↦
          ENNReal.ofReal (w p.1) * ENNReal.ofReal |f p.2 * f' p.2| := by
        ext ⟨x, t⟩; simp [F, Set.indicator]
      rw [hset]
      refine AEMeasurable.indicator ?_ (isOpen_lt continuous_fst continuous_snd).measurableSet
      exact (hw_m_eps.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).ennreal_ofReal.mul
        ((habs_eps.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).ennreal_ofReal)
    have hlhs_swap : (∫⁻ x in Ioo ε 1, ENNReal.ofReal (w x) *
          ∫⁻ t in Ioo x 1, ENNReal.ofReal |f t * f' t|) = ∫⁻ x, ∫⁻ t, F x t ∂μ ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hF_ind : (fun t ↦ F x t) =
          (Ioi x).indicator fun t ↦ ENNReal.ofReal (w x) * ENNReal.ofReal |f t * f' t| := by
        ext t; simp [F, Set.indicator]
      have hinter : Ioi x ∩ Ioo ε 1 = Ioo x 1 := by
        ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hx.1.trans h1, h3⟩⟩
      rw [hF_ind, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hinter,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hrhs_swap : (∫⁻ t, ∫⁻ x, F x t ∂μ ∂μ) ≤
        ∫⁻ t in Ioo ε 1, ENNReal.ofReal (W t * |f t * f' t|) := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
      have hF_ind : (fun x ↦ F x t) =
          (Iio t).indicator fun x ↦ ENNReal.ofReal (w x) * ENNReal.ofReal |f t * f' t| := by
        ext x; simp [F, Set.indicator]
      have hinter : Iio t ∩ Ioo ε 1 = Ioo ε t := by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩
      rw [hF_ind, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hinter,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hw_nn_et : 0 ≤ᵐ[volume.restrict (Ioo ε t)] w :=
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
          hw_nonneg x (hsub (Ioo_subset_Ioo_right ht.2.le hx)))
      have hW_lt : (∫⁻ x in Ioo ε t, ENNReal.ofReal (w x)) ≤ ENNReal.ofReal (W t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hw_int_eps.mono_set (Ioo_subset_Ioo_right ht.2.le)) hw_nn_et]
        exact ENNReal.ofReal_le_ofReal (hw_int_le ε hε t ht)
      rw [ENNReal.ofReal_mul (hW_nonneg t (hsub ht))]
      gcongr
    have hamgm : 2 * ∫⁻ t in Ioo ε 1, ENNReal.ofReal (W t * |f t * f' t|) ≤
        (2⁻¹ : ℝ≥0∞) * Jε +
          ENNReal.ofReal c₂ * ∫⁻ t in Ioo ε 1, ENNReal.ofReal (v t * f' t ^ 2) := by
      have hhalf_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
      have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have h1_m : AEMeasurable (fun t ↦ (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (w t * f t ^ 2))
          (volume.restrict (Ioo ε 1)) :=
        ((hw_m_eps.mul (hf_m_eps.pow 2)).aemeasurable.ennreal_ofReal).const_mul _
      rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' h1_m]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
      have hwt := hw_nonneg t (hsub ht); have hvt := hv_nonneg t (hsub ht)
      have hWt := hW_nonneg t (hsub ht); have hW2 := hW_sq t (hsub ht)
      have hsq_le : (2 * (W t * |f t * f' t|)) ^ 2 ≤
          ((1 / 2) * (w t * f t ^ 2) + c₂ * (v t * f' t ^ 2)) ^ 2 := by
        have h1 : (2 * (W t * |f t * f' t|)) ^ 2 = 4 * W t ^ 2 * (f t ^ 2 * f' t ^ 2) := by
          rw [mul_pow, mul_pow, sq_abs, mul_pow]; ring
        have h2 : 4 * W t ^ 2 * (f t ^ 2 * f' t ^ 2) ≤
            4 * ((1 / 2) * (w t * f t ^ 2)) * (c₂ * (v t * f' t ^ 2)) := by
          have hnn : 0 ≤ f t ^ 2 * f' t ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          calc 4 * W t ^ 2 * (f t ^ 2 * f' t ^ 2)
              ≤ 4 * ((c₂ / 2) * w t * v t) * (f t ^ 2 * f' t ^ 2) := by gcongr
            _ = 4 * ((1 / 2) * (w t * f t ^ 2)) * (c₂ * (v t * f' t ^ 2)) := by ring
        nlinarith [sq_nonneg ((1 / 2) * (w t * f t ^ 2) - c₂ * (v t * f' t ^ 2))]
      calc (2 : ℝ≥0∞) * ENNReal.ofReal (W t * |f t * f' t|)
          = ENNReal.ofReal (2 * (W t * |f t * f' t|)) := by
            rw [h2_eq, ← ENNReal.ofReal_mul zero_le_two]
        _ ≤ ENNReal.ofReal ((1 / 2) * (w t * f t ^ 2) + c₂ * (v t * f' t ^ 2)) :=
            ENNReal.ofReal_le_ofReal (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le)
        _ = (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (w t * f t ^ 2) +
              ENNReal.ofReal c₂ * ENNReal.ofReal (v t * f' t ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hc₂, hhalf_eq]
    have hw_top_le : ENNReal.ofReal (f 1 ^ 2) * ∫⁻ x in Ioo ε 1, ENNReal.ofReal (w x) ≤
        ENNReal.ofReal (C_top * f 1 ^ 2) := by
      have hw_nn_eps : 0 ≤ᵐ[volume.restrict (Ioo ε 1)] w :=
        (ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun x hx ↦ hw_nonneg x (hsub hx))
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int_eps hw_nn_eps,
        ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (f 1 ^ 2)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw_int_top ε hε) (sq_nonneg _))
    have hJ_split : Jε ≤ ENNReal.ofReal (C_top * f 1 ^ 2) +
        ((2⁻¹ : ℝ≥0∞) * Jε +
          ENNReal.ofReal c₂ * ∫⁻ t in Ioo ε 1, ENNReal.ofReal (v t * f' t ^ 2)) := by
      have hmono1 : Jε ≤ ∫⁻ x in Ioo ε 1, (ENNReal.ofReal (w x) * ENNReal.ofReal (f 1 ^ 2) +
          (2 : ℝ≥0∞) * (ENNReal.ofReal (w x) *
            ∫⁻ t in Ioo x 1, ENNReal.ofReal |f t * f' t|)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun x hx ↦ ?_)
        calc ENNReal.ofReal (w x * f x ^ 2)
            = ENNReal.ofReal (w x) * ENNReal.ofReal (f x ^ 2) :=
              ENNReal.ofReal_mul (hw_nonneg x (hsub hx))
          _ ≤ ENNReal.ofReal (w x) *
                (ENNReal.ofReal (f 1 ^ 2) + 2 * ∫⁻ t in Ioo x 1, ENNReal.ofReal |f t * f' t|) :=
              mul_le_mul_right (hpt_x x hx) _
          _ = ENNReal.ofReal (w x) * ENNReal.ofReal (f 1 ^ 2) +
                (2 : ℝ≥0∞) * (ENNReal.ofReal (w x) *
                  ∫⁻ t in Ioo x 1, ENNReal.ofReal |f t * f' t|) := by rw [mul_add]; ring
      rw [lintegral_add_left' ((hw_m_eps.aemeasurable.ennreal_ofReal).mul_const _),
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, mul_comm (∫⁻ x in Ioo ε 1, _),
        hlhs_swap, lintegral_lintegral_swap hFm] at hmono1
      exact hmono1.trans (add_le_add hw_top_le ((mul_le_mul_right hrhs_swap 2).trans hamgm))
    have hhalf_le : (2⁻¹ : ℝ≥0∞) * Jε ≤ ENNReal.ofReal (C_top * f 1 ^ 2) +
        ENNReal.ofReal c₂ * ∫⁻ t in Ioo ε 1, ENNReal.ofReal (v t * f' t ^ 2) := by
      refine ENNReal.le_of_add_le_add_left
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)) hJε_lt.ne) ?_
      calc (2⁻¹ : ℝ≥0∞) * Jε + (2⁻¹ : ℝ≥0∞) * Jε
          = Jε := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
        _ ≤ _ := hJ_split
        _ = (2⁻¹ : ℝ≥0∞) * Jε + (ENNReal.ofReal (C_top * f 1 ^ 2) +
              ENNReal.ofReal c₂ * ∫⁻ t in Ioo ε 1, ENNReal.ofReal (v t * f' t ^ 2)) := by ac_rfl
    have h2_Jε : Jε ≤ ENNReal.ofReal (2 * C_top * f 1 ^ 2) +
        ENNReal.ofReal (2 * c₂) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * f' t ^ 2) := by
      have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      calc Jε = 2 * ((2⁻¹ : ℝ≥0∞) * Jε) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        _ ≤ 2 * (ENNReal.ofReal (C_top * f 1 ^ 2) +
              ENNReal.ofReal c₂ * ∫⁻ t in Ioo ε 1, ENNReal.ofReal (v t * f' t ^ 2)) :=
            mul_le_mul_right hhalf_le 2
        _ ≤ ENNReal.ofReal (2 * C_top * f 1 ^ 2) +
              ENNReal.ofReal (2 * c₂) *
                ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * f' t ^ 2) := by
            rw [mul_add, ← mul_assoc (2 : ℝ≥0∞), h2_eq, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul zero_le_two, ← mul_assoc 2 C_top]
            gcongr
    have hsum_m : AEMeasurable (fun t ↦ ENNReal.ofReal (v t * (C * f t ^ 2 + C_d * f' t ^ 2)))
        (volume.restrict (Ioo 0 1)) :=
      (hv_m.mul (((hf_m.pow 2).const_mul C).add
        ((hf'_m.pow 2).const_mul C_d))).aemeasurable.ennreal_ofReal
    calc Jε ≤ (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * (C * f t ^ 2 + C_d * f' t ^ 2))) +
            ENNReal.ofReal (2 * c₂) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (v t * f' t ^ 2) :=
          h2_Jε.trans (add_le_add hf1_bound le_rfl)
      _ = ∫⁻ t in Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (v t * (C * f t ^ 2 + C_d * f' t ^ 2)) +
              ENNReal.ofReal (2 * c₂ * (v t * f' t ^ 2))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hsum_m]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * c₂)]
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (C * (v t * (f t ^ 2 + f' t ^ 2))) := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
          have hvn := hv_nonneg t ht
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_d := mul_le_mul_of_nonneg_right hCd_sum (sq_nonneg (f' t))
          nlinarith [sq_nonneg (f t), sq_nonneg (f' t)]
      _ = ENNReal.ofReal C * R := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [ENNReal.ofReal_mul hC.le]
  let s : ℕ → Set ℝ := fun n ↦ Ioo (1 / ((n : ℝ) + 2)) 1
  have hs_union : ⋃ n : ℕ, s n = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_iUnion, s, mem_Ioo]
    refine ⟨fun ⟨n, hx1, hx2⟩ ↦ ⟨lt_trans (by positivity) hx1, hx2⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
    exact ⟨n, lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hn, hx1⟩
  have hs_mono : Monotone s := fun m n hmn ↦ Ioo_subset_Ioo_left
    (one_div_le_one_div_of_le (by positivity) (by gcongr))
  rw [← hs_union, setLIntegral_iUnion_of_directed _ hs_mono.directed_le]
  exact iSup_le fun n ↦ hbound_eps (1 / ((n : ℝ) + 2))
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

private lemma hardy_integrableOn_of_lintegral {g₁ g₂ : ℝ → ℝ} {s : Set ℝ} {C : ℝ}
    (hs : MeasurableSet s) (hg₁_m : AEStronglyMeasurable g₁ (volume.restrict s))
    (hg₁_nn : ∀ x ∈ s, 0 ≤ g₁ x) (hg₂_nn : ∀ x ∈ s, 0 ≤ g₂ x)
    (hle : ∫⁻ x in s, ENNReal.ofReal (g₁ x) ∂volume ≤
      ENNReal.ofReal C * ∫⁻ x in s, ENNReal.ofReal (g₂ x) ∂volume)
    (hrhs : IntegrableOn g₂ s) : IntegrableOn g₁ s := by
  refine ⟨hg₁_m, ?_⟩
  have h1 := setLIntegral_congr_fun (μ := volume) hs fun x hx ↦ Real.eNorm_eq_ofReal (hg₁_nn x hx)
  have h2 := setLIntegral_congr_fun (μ := volume) hs fun x hx ↦
    (Real.eNorm_eq_ofReal (hg₂_nn x hx)).symm
  rw [HasFiniteIntegral, h1]
  exact (hle.trans_eq (by rw [h2])).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs.hasFiniteIntegral)

private lemma hardy_integral_of_lintegral {g₁ g₂ : ℝ → ℝ} {s : Set ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hs : MeasurableSet s)
    (hg₁_m : AEStronglyMeasurable g₁ (volume.restrict s))
    (hg₁_nn : ∀ x ∈ s, 0 ≤ g₁ x) (hg₂_nn : ∀ x ∈ s, 0 ≤ g₂ x)
    (hle : ∫⁻ x in s, ENNReal.ofReal (g₁ x) ∂volume ≤
      ENNReal.ofReal C * ∫⁻ x in s, ENNReal.ofReal (g₂ x) ∂volume)
    (hrhs : IntegrableOn g₂ s) :
    ∫ x in s, g₁ x ≤ C * ∫ x in s, g₂ x := by
  have hlhs := hardy_integrableOn_of_lintegral hs hg₁_m hg₁_nn hg₂_nn hle hrhs
  have hnn1 : 0 ≤ᵐ[volume.restrict s] g₁ := (ae_restrict_iff' hs).2 (Eventually.of_forall hg₁_nn)
  have hnn2 : 0 ≤ᵐ[volume.restrict s] g₂ := (ae_restrict_iff' hs).2 (Eventually.of_forall hg₂_nn)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (setIntegral_nonneg hs hg₂_nn)),
    ofReal_integral_eq_lintegral_ofReal hlhs hnn1, ENNReal.ofReal_mul hC,
    ofReal_integral_eq_lintegral_ofReal hrhs hnn2]
  exact hle

private lemma hasDerivAt_inv_log_two_div {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    HasDerivAt (fun t ↦ (Real.log (2 / t))⁻¹) (x * (Real.log (2 / x)) ^ 2)⁻¹ x := by
  have hlog : Real.log (2 / x) ≠ 0 := (Real.log_pos ((one_lt_div hx0).2 (by linarith))).ne'
  have hdiv : HasDerivAt (fun t : ℝ ↦ 2 / t) (-(2 / x ^ 2)) x := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hx0.ne').const_mul (2 : ℝ)
  have hlog_der : HasDerivAt (fun t ↦ Real.log (2 / t)) (-x⁻¹) x := by
    refine (hdiv.log (by positivity)).congr_deriv ?_; field_simp
  refine (hlog_der.inv hlog).congr_deriv ?_; field_simp

private lemma continuousOn_inv_log_Ioc :
    ContinuousOn (fun x ↦ (x * (Real.log (2 / x)) ^ 2)⁻¹) (Ioc 0 1) := by
  have h2x : ContinuousOn (fun x : ℝ ↦ 2 / x) (Ioc 0 1) :=
    continuousOn_const.div continuousOn_id fun _ hx ↦ hx.1.ne'
  have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (2 / x)) (Ioc 0 1) :=
    h2x.log fun _ hx ↦ (div_pos two_pos hx.1).ne'
  exact (continuousOn_id.mul (hlog.pow 2)).inv₀ fun _ hx ↦ mul_ne_zero hx.1.ne'
    (pow_ne_zero 2 (Real.log_pos ((one_lt_div hx.1).2 (by linarith [hx.2]))).ne')

/-- **Kadlec–Kufner logarithmic-critical weighted Hardy inequality on `(0, 1)`** (`lintegral`). -/
theorem hardyLogSq_lintegral {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((f x) ^ 2 / (x * (Real.log (2 / x)) ^ 2)) ∂volume ≤
      ENNReal.ofReal (16 / Real.log 2) *
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x * ((f x) ^ 2 + (f' x) ^ 2)) ∂volume := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).2
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hw_cont := continuousOn_inv_log_Ioc
  have hw_int : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc ε 1,
      ∫ x in Ioo ε t, (x * (Real.log (2 / x)) ^ 2)⁻¹ ≤ (Real.log (2 / t))⁻¹ := by
    intro ε hε t ht
    have hsub : Icc ε t ⊆ Ioc 0 1 := fun x hx ↦ ⟨lt_of_lt_of_le hε.1 hx.1, hx.2.trans ht.2⟩
    have hftc : ∫ x in ε..t, (x * (Real.log (2 / x)) ^ 2)⁻¹ =
        (Real.log (2 / t))⁻¹ - (Real.log (2 / ε))⁻¹ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ by
          rw [uIcc_of_le ht.1.le] at hx
          exact hasDerivAt_inv_log_two_div (hsub hx).1 (hsub hx).2)
        ((hw_cont.mono hsub).intervalIntegrable_of_Icc ht.1.le)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le, hftc]
    have hε_pos : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε.1).2 (by linarith [hε.2]))
    linarith [inv_pos.2 hε_pos]
  have hgen := hardy_general_lintegral (w := fun x ↦ (x * (Real.log (2 / x)) ^ 2)⁻¹)
    (W := fun t ↦ (Real.log (2 / t))⁻¹) (v := id)
    (C_top := (Real.log 2)⁻¹) (c₂ := 2) (C_d := 2 / Real.log 2) (C := 16 / Real.log 2)
    (by positivity) (by norm_num) (by positivity) (by positivity)
    (calc 2 / Real.log 2 + 2 * 2 = (2 + 4 * Real.log 2) / Real.log 2 := by field_simp; ring
      _ ≤ 16 / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hlog2_pos.le)
    hf_cont hf_deriv hw_cont (fun x hx ↦ inv_nonneg.2 (mul_nonneg hx.1.le (sq_nonneg _)))
    (fun t ht ↦ inv_nonneg.2 (Real.log_pos ((one_lt_div ht.1).2 (by linarith [ht.2]))).le)
    continuousOn_id (fun t ht ↦ ht.1.le) (fun ε hε ↦ ⟨ε, hε.1, fun _ ht ↦ ht.1.le⟩)
    (fun ε hε ↦ by simpa using hw_int ε hε 1 ⟨hε.2, le_rfl⟩)
    (fun ε hε t ht ↦ hw_int ε hε t ⟨ht.1, ht.2.le⟩)
    (fun t ht ↦ le_of_eq (by
      have hlog : Real.log (2 / t) ≠ 0 :=
        (Real.log_pos ((one_lt_div ht.1).2 (by linarith [ht.2]))).ne'
      have ht0 : t ≠ 0 := ht.1.ne'
      rw [id_eq]; field_simp))
    (fun t ht ↦ by
      have h12t : (1 : ℝ) ≤ 2 * t := by linarith [ht.1]
      calc 8 * (Real.log 2)⁻¹ = 1 * (8 / Real.log 2) := by ring
        _ ≤ (2 * t) * (8 / Real.log 2) := mul_le_mul_of_nonneg_right h12t (by positivity)
        _ = id t * (16 / Real.log 2) := by rw [id_eq]; ring)
    (fun t ht ↦ by
      have h12t : (1 : ℝ) ≤ 2 * t := by linarith [ht.1]
      calc (Real.log 2)⁻¹ = 1 * (Real.log 2)⁻¹ := by ring
        _ ≤ (2 * t) * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_right h12t (by positivity)
        _ = id t * (2 / Real.log 2) := by rw [id_eq]; ring)
  simpa only [id_eq, div_eq_mul_inv, mul_comm (f _ ^ 2)] using hgen

/-- Integrability of the Hardy-log-weighted square on `(0, 1)`. -/
theorem hardyLogSq_integrableOn {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hrhs : IntegrableOn (fun x ↦ x * ((f x) ^ 2 + (f' x) ^ 2)) (Ioo 0 1)) :
    IntegrableOn (fun x ↦ (f x) ^ 2 / (x * (Real.log (2 / x)) ^ 2)) (Ioo 0 1) := by
  have hm : AEStronglyMeasurable (fun x ↦ (f x) ^ 2 / (x * (Real.log (2 / x)) ^ 2))
      (volume.restrict (Ioo 0 1)) := by
    have hf_m := (hf_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (μ := volume) Ioo_subset_Icc_self le_rfl)
    have hden : AEStronglyMeasurable (fun x ↦ (x * (Real.log (2 / x)) ^ 2)⁻¹)
        (volume.restrict (Ioo 0 1)) :=
      (continuousOn_inv_log_Ioc.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo
    exact ((hf_m.pow 2).mul hden).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  exact hardy_integrableOn_of_lintegral measurableSet_Ioo hm
    (fun x hx ↦ div_nonneg (sq_nonneg _) (mul_nonneg hx.1.le (sq_nonneg _)))
    (fun x hx ↦ mul_nonneg hx.1.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (hardyLogSq_lintegral hf_cont hf_deriv) hrhs

/-- **Kadlec–Kufner logarithmic-critical weighted Hardy inequality on `(0, 1)`** (Bochner). -/
theorem hardyLogSq {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hrhs : IntegrableOn (fun x ↦ x * ((f x) ^ 2 + (f' x) ^ 2)) (Ioo 0 1)) :
    ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 / (x * (Real.log (2 / x)) ^ 2) ≤
      (16 / Real.log 2) * ∫ x in Ioo (0 : ℝ) 1, x * ((f x) ^ 2 + (f' x) ^ 2) :=
  hardy_integral_of_lintegral (div_nonneg (by norm_num) (Real.log_pos one_lt_two).le)
    measurableSet_Ioo (hardyLogSq_integrableOn hf_cont hf_deriv hrhs).aestronglyMeasurable
    (fun x hx ↦ div_nonneg (sq_nonneg _) (mul_nonneg hx.1.le (sq_nonneg _)))
    (fun x hx ↦ mul_nonneg hx.1.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (hardyLogSq_lintegral hf_cont hf_deriv) hrhs

/-- **Kadlec–Kufner power-weighted Hardy inequality on `(0, 1)`** (`lintegral`). -/
theorem hardyPower_lintegral {α : ℝ} (hα : 0 < α) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α - 1) * (f x) ^ 2) ∂volume ≤
      ENNReal.ofReal (hardyPowerConst α) *
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α + 1) * ((f x) ^ 2 + (f' x) ^ 2)) ∂volume := by
  have hw_cont : ContinuousOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioc 0 1) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'
  have hv_cont : ContinuousOn (fun x : ℝ ↦ x ^ (α + 1)) (Ioo 0 1) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'
  have hw_int : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc ε 1,
      ∫ x in Ioo ε t, x ^ (α - 1) ≤ α⁻¹ * t ^ α := by
    intro ε hε t ht
    have hftc : ∫ x in ε..t, x ^ (α - 1) = (t ^ α - ε ^ α) / α := by
      simpa [sub_add_cancel] using
        integral_rpow (a := ε) (b := t) (r := α - 1) (Or.inl (by linarith))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le, hftc,
      div_eq_inv_mul]
    have hε_nn : 0 ≤ ε ^ α := Real.rpow_nonneg hε.1.le α
    nlinarith [inv_pos.2 hα]
  have h1_le_half : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, (1 : ℝ) ≤ (2 : ℝ) ^ (α + 1) * t ^ (α + 1) := by
    intro t ht
    calc (1 : ℝ) = (1 : ℝ) ^ (α + 1) := (Real.one_rpow _).symm
      _ ≤ (2 * t) ^ (α + 1) := Real.rpow_le_rpow zero_le_one (by linarith [ht.1]) (by positivity)
      _ = (2 : ℝ) ^ (α + 1) * t ^ (α + 1) := Real.mul_rpow (by norm_num) (by linarith [ht.1])
  refine hardy_general_lintegral (w := fun x ↦ x ^ (α - 1)) (W := fun t ↦ α⁻¹ * t ^ α)
    (v := fun t ↦ t ^ (α + 1)) (C_top := α⁻¹) (c₂ := 2 * α ^ (-2 : ℤ))
    (C_d := α⁻¹ * (2 : ℝ) ^ (α + 1)) (C := hardyPowerConst α)
    (by positivity) (by positivity) (by positivity) (hardyPowerConst_pos hα) ?_
    hf_cont hf_deriv hw_cont (fun _ hx ↦ Real.rpow_nonneg hx.1.le _)
    (fun _ ht ↦ mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _))
    hv_cont (fun _ ht ↦ Real.rpow_nonneg ht.1.le _)
    (fun ε hε ↦ ⟨ε ^ (α + 1), Real.rpow_pos_of_pos hε.1 _, fun _ ht ↦
      Real.rpow_le_rpow hε.1.le ht.1.le (by linarith)⟩)
    (fun ε hε ↦ by simpa using hw_int ε hε 1 ⟨hε.2, le_rfl⟩)
    (fun ε hε t ht ↦ hw_int ε hε t ⟨ht.1, ht.2.le⟩)
    (fun t ht ↦ le_of_eq (by
      have hpow : t ^ (α - 1) * t ^ (α + 1) = (t ^ α) ^ 2 := by
        rw [← Real.rpow_add ht.1, show (α - 1) + (α + 1) = α * 2 by ring,
          Real.rpow_mul ht.1.le, Real.rpow_two]
      rw [mul_pow, zpow_neg, zpow_two, inv_pow, mul_assoc _ (t ^ (α - 1)), hpow]; ring))
    (fun t ht ↦ by
      have h24 : (2 : ℝ) ^ (α + 1) * 8 = (2 : ℝ) ^ (α + 4) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
        congr 1; ring
      have hhc : α⁻¹ * (2 : ℝ) ^ (α + 4) ≤ hardyPowerConst α := by
        rw [hardyPowerConst_def]; exact le_max_left _ _
      calc 8 * α⁻¹ = 1 * (8 * α⁻¹) := by ring
        _ ≤ ((2 : ℝ) ^ (α + 1) * t ^ (α + 1)) * (8 * α⁻¹) :=
            mul_le_mul_of_nonneg_right (h1_le_half t ht) (by positivity)
        _ = t ^ (α + 1) * (α⁻¹ * ((2 : ℝ) ^ (α + 1) * 8)) := by ring
        _ = t ^ (α + 1) * (α⁻¹ * (2 : ℝ) ^ (α + 4)) := by rw [h24]
        _ ≤ t ^ (α + 1) * hardyPowerConst α :=
            mul_le_mul_of_nonneg_left hhc (Real.rpow_nonneg (by linarith [ht.1]) _))
    (fun t ht ↦ by
      calc α⁻¹ = 1 * α⁻¹ := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ (α + 1) * t ^ (α + 1)) * α⁻¹ :=
            mul_le_mul_of_nonneg_right (h1_le_half t ht) (by positivity)
        _ = t ^ (α + 1) * (α⁻¹ * (2 : ℝ) ^ (α + 1)) := by ring)
  have h2pow : (2 : ℝ) ^ (α + 1) ≤ (2 : ℝ) ^ (α + 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hEq : α⁻¹ * (2 : ℝ) ^ (α + 1) + 2 * (2 * α ^ (-2 : ℤ)) =
      α ^ (-2 : ℤ) * (4 + α * (2 : ℝ) ^ (α + 1)) := by
    rw [zpow_neg, zpow_two]; have hα0 : α ≠ 0 := hα.ne'; field_simp; ring
  rw [hEq, hardyPowerConst_def]
  refine le_trans ?_ (le_max_right _ _)
  gcongr

/-- Integrability of the power-weighted square on `(0, 1)`. -/
theorem hardyPower_integrableOn {α : ℝ} (hα : 0 < α) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hrhs : IntegrableOn (fun x ↦ x ^ (α + 1) * ((f x) ^ 2 + (f' x) ^ 2)) (Ioo 0 1)) :
    IntegrableOn (fun x ↦ x ^ (α - 1) * (f x) ^ 2) (Ioo 0 1) := by
  have hw_c : ContinuousOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioo 0 1) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'
  have hw_m : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (α - 1)) (volume.restrict (Ioo 0 1)) :=
    hw_c.aestronglyMeasurable measurableSet_Ioo
  have hf_m : AEStronglyMeasurable (fun x ↦ (f x) ^ 2) (volume.restrict (Ioo 0 1)) :=
    ((hf_cont.pow 2).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (μ := volume) Ioo_subset_Icc_self le_rfl)
  exact hardy_integrableOn_of_lintegral measurableSet_Ioo (hw_m.mul hf_m)
    (fun _ hx ↦ mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))
    (fun _ hx ↦ mul_nonneg (Real.rpow_nonneg hx.1.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (hardyPower_lintegral hα hf_cont hf_deriv) hrhs

/-- **Kadlec–Kufner power-weighted Hardy inequality on `(0, 1)`** (Bochner). -/
theorem hardyPower {α : ℝ} (hα : 0 < α) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hrhs : IntegrableOn (fun x ↦ x ^ (α + 1) * ((f x) ^ 2 + (f' x) ^ 2)) (Ioo 0 1)) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (f x) ^ 2 ≤
      hardyPowerConst α * ∫ x in Ioo (0 : ℝ) 1, x ^ (α + 1) * ((f x) ^ 2 + (f' x) ^ 2) :=
  hardy_integral_of_lintegral (hardyPowerConst_pos hα).le measurableSet_Ioo
    (hardyPower_integrableOn hα hf_cont hf_deriv hrhs).aestronglyMeasurable
    (fun _ hx ↦ mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))
    (fun _ hx ↦ mul_nonneg (Real.rpow_nonneg hx.1.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (hardyPower_lintegral hα hf_cont hf_deriv) hrhs

/-! ### 2. Symmetric Weighted Hardy Inequalities on `(-1, 1)` -/

private lemma lintegral_Ioo_neg_one_one_split (h : ℝ → ℝ≥0∞) :
    ∫⁻ ζ in Ioo (-1 : ℝ) 1, h ζ =
      (∫⁻ x in Ioo (0 : ℝ) 1, h (x - 1)) + ∫⁻ x in Ioo (0 : ℝ) 1, h (1 - x) := by
  have hae : (Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 : Set ℝ) := by
    refine ae_iff.2 (measure_mono_null (fun ζ hζ ↦ ?_) (measure_singleton (0 : ℝ)))
    simp only [mem_ofPred_eq, mem_Ioo, mem_union, mem_singleton_iff] at hζ ⊢
    by_contra h0
    apply hζ
    constructor <;> intro hmem
    · rcases lt_trichotomy ζ 0 with hlt | rfl | hgt
      · exact Or.inl ⟨hmem.1, hlt⟩
      · exact False.elim (h0 rfl)
      · exact Or.inr ⟨hgt, hmem.2⟩
    · rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) :=
    Set.disjoint_left.2 fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  rw [Measure.restrict_congr_set hae, Measure.restrict_union hdisj measurableSet_Ioo,
    lintegral_add_measure]
  have mp_left : MeasurePreserving (fun x : ℝ ↦ x + (-1))
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (-1 : ℝ) 0)) := by
    have hpre : (fun x : ℝ ↦ x + (-1)) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo 0 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have mp :=
      (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-1)).restrict_preimage
        (measurableSet_Ioo (a := (-1 : ℝ)) (b := 0))
    rwa [hpre] at mp
  have mp_right : MeasurePreserving (fun x : ℝ ↦ 1 - x)
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have mp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rwa [hpre] at mp
  have h1 := (mp_left.lintegral_comp_emb (Homeomorph.addRight (-1 : ℝ)).measurableEmbedding h).symm
  have h2 := (mp_right.lintegral_comp_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding h).symm
  simp only [← sub_eq_add_neg] at h1 h2
  rw [h1, h2]

private lemma symm_hardy_log_pt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((x * (2 - x)) * (Real.log (2 / (x * (2 - x)))) ^ 2)⁻¹ ≤
      4 * (x * (Real.log (2 / x)) ^ 2)⁻¹ := by
  have hx2 : 0 < 2 - x := by linarith
  have h1x : 1 ≤ 2 - x := by linarith
  have hxx : x * (2 - x) < 1 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hx1.ne)]
  have hlog1 : 0 < Real.log (2 / x) := Real.log_pos ((one_lt_div hx0).2 (by linarith))
  have hlog2 : 0 < Real.log (2 / (x * (2 - x))) :=
    Real.log_pos ((one_lt_div (mul_pos hx0 hx2)).2 (by linarith))
  have hdiv_le : 2 / x ≤ (2 / (x * (2 - x))) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hx0 (by positivity)]
    have hid : 2 ^ 2 * x - 2 * (x * (2 - x)) ^ 2 =
        2 * x * ((1 - x) ^ 2 * (2 - x) + x) := by ring
    have hnn : 0 ≤ 2 ^ 2 * x - 2 * (x * (2 - x)) ^ 2 := by rw [hid]; positivity
    linarith
  have hlog_le : Real.log (2 / x) ≤ 2 * Real.log (2 / (x * (2 - x))) := by
    calc Real.log (2 / x) ≤ Real.log ((2 / (x * (2 - x))) ^ 2) :=
          Real.log_le_log (by positivity) hdiv_le
      _ = 2 * Real.log (2 / (x * (2 - x))) := by rw [Real.log_pow]; norm_num
  have hden : x * (Real.log (2 / x)) ^ 2 ≤
      4 * ((x * (2 - x)) * (Real.log (2 / (x * (2 - x)))) ^ 2) := by
    have hx_le : x ≤ x * (2 - x) := le_mul_of_one_le_right hx0.le h1x
    have hsq : (Real.log (2 / x)) ^ 2 ≤ 4 * (Real.log (2 / (x * (2 - x)))) ^ 2 := by
      have := pow_le_pow_left₀ hlog1.le hlog_le 2
      linarith [show (2 * Real.log (2 / (x * (2 - x)))) ^ 2 =
        4 * (Real.log (2 / (x * (2 - x)))) ^ 2 by ring]
    calc x * (Real.log (2 / x)) ^ 2
        ≤ (x * (2 - x)) * (4 * (Real.log (2 / (x * (2 - x)))) ^ 2) :=
          mul_le_mul hx_le hsq (sq_nonneg _) (mul_nonneg hx0.le hx2.le)
      _ = 4 * ((x * (2 - x)) * (Real.log (2 / (x * (2 - x)))) ^ 2) := by ring
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) = (x * (Real.log (2 / x)) ^ 2) * (x * (Real.log (2 / x)) ^ 2)⁻¹ :=
        (mul_inv_cancel₀ (by positivity)).symm
    _ ≤ (4 * ((x * (2 - x)) * (Real.log (2 / (x * (2 - x)))) ^ 2)) *
          (x * (Real.log (2 / x)) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hden (by positivity)
    _ = (4 * (x * (Real.log (2 / x)) ^ 2)⁻¹) *
          ((x * (2 - x)) * (Real.log (2 / (x * (2 - x)))) ^ 2) := by ring

private lemma symm_hardy_power_pt {α x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x * (2 - x)) ^ (α - 1) ≤ max 1 ((2 : ℝ) ^ (α - 1)) * x ^ (α - 1) := by
  have hx2 : 0 < 2 - x := by linarith
  rw [Real.mul_rpow hx0.le hx2.le, mul_comm (x ^ (α - 1))]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
  rcases le_or_gt 1 α with h1α | hα1
  · exact (Real.rpow_le_rpow hx2.le (by linarith) (by linarith)).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)).trans
      (by rw [Real.one_rpow]; exact le_max_left _ _)

private lemma symm_split_deriv {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' ζ) ζ) :
    (ContinuousOn (fun x ↦ f (x - 1)) (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ f (t - 1)) (f' (x - 1)) x) ∧
    (ContinuousOn (fun x ↦ f (1 - x)) (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ f (1 - t)) (-f' (1 - x)) x) := by
  refine ⟨⟨hf_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx ↦ ?_⟩,
    ⟨hf_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩, fun x hx ↦ ?_⟩⟩
  · have hd := (hf_deriv (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp x
      ((hasDerivAt_id x).sub_const 1)
    exact hd.congr_deriv (mul_one _)
  · have hd := (hf_deriv (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    exact hd.congr_deriv (by ring)

/-- **Symmetric Kadlec–Kufner logarithmic-critical Hardy inequality on `(-1, 1)`** (`lintegral`). -/
theorem symmetricHardyLogSq_lintegral {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' ζ) ζ) :
    ∫⁻ ζ in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((f ζ) ^ 2 / ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2)) ∂volume ≤
      ENNReal.ofReal (64 / Real.log 2) *
        ∫⁻ ζ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((1 - ζ ^ 2) * ((f ζ) ^ 2 + (f' ζ) ^ 2)) ∂volume := by
  obtain ⟨⟨hl_c, hl_d⟩, ⟨hr_c, hr_d⟩⟩ := symm_split_deriv hf_cont hf_deriv
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl := hardyLogSq_lintegral hl_c hl_d
  have hr := hardyLogSq_lintegral hr_c hr_d
  have hstep : ∀ (g g' : ℝ → ℝ) (σ : ℝ → ℝ)
      (hσ : ∀ x ∈ Ioo (0 : ℝ) 1, 1 - σ x ^ 2 = x * (2 - x)),
      (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((g x) ^ 2 / (x * (Real.log (2 / x)) ^ 2))) ≤
        ENNReal.ofReal (16 / Real.log 2) *
          ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x * ((g x) ^ 2 + (g' x) ^ 2)) →
      ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((g x) ^ 2 / ((1 - σ x ^ 2) * (Real.log (2 / (1 - σ x ^ 2))) ^ 2)) ≤
        ENNReal.ofReal (64 / Real.log 2) *
          ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - σ x ^ 2) * ((g x) ^ 2 + (g' x) ^ 2)) := by
    intro g g' σ hσ hhardy
    have h4 : (64 / Real.log 2 : ℝ) = 4 * (16 / Real.log 2) := by ring
    calc ∫⁻ x in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((g x) ^ 2 / ((1 - σ x ^ 2) * (Real.log (2 / (1 - σ x ^ 2))) ^ 2))
        ≤ ∫⁻ x in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (4 * ((g x) ^ 2 / (x * (Real.log (2 / x)) ^ 2))) := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun x hx ↦ ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hσ x hx, div_eq_mul_inv (g x ^ 2), div_eq_mul_inv (g x ^ 2)]
          calc g x ^ 2 * (x * (2 - x) * Real.log (2 / (x * (2 - x))) ^ 2)⁻¹
              ≤ g x ^ 2 * (4 * (x * Real.log (2 / x) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left (symm_hardy_log_pt hx.1 hx.2) (sq_nonneg _)
            _ = 4 * (g x ^ 2 * (x * Real.log (2 / x) ^ 2)⁻¹) := by ring
      _ = ENNReal.ofReal 4 *
            ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((g x) ^ 2 / (x * (Real.log (2 / x)) ^ 2)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_mul (by norm_num)
      _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (16 / Real.log 2) *
            ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x * ((g x) ^ 2 + (g' x) ^ 2))) :=
          mul_le_mul_right hhardy _
      _ ≤ ENNReal.ofReal (64 / Real.log 2) *
            ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - σ x ^ 2) * ((g x) ^ 2 + (g' x) ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← h4]
          refine mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo
            (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)) _
          rw [hσ x hx]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx.1.le (by linarith [hx.2]))
            (by positivity)
  have hl_s := hstep (fun x ↦ f (x - 1)) (fun x ↦ f' (x - 1)) (fun x ↦ x - 1)
    (fun _ _ ↦ by ring) hl
  have hr_s := hstep (fun x ↦ f (1 - x)) (fun x ↦ -f' (1 - x)) (fun x ↦ 1 - x)
    (fun _ _ ↦ by ring) hr
  simp only [neg_sq] at hr_s
  rw [lintegral_Ioo_neg_one_one_split, lintegral_Ioo_neg_one_one_split, mul_add]
  exact add_le_add hl_s hr_s

/-- Integrability of the symmetric Hardy-log-weighted square on `(-1, 1)`. -/
theorem symmetricHardyLogSq_integrableOn {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' ζ) ζ)
    (hrhs : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) * ((f ζ) ^ 2 + (f' ζ) ^ 2)) (Ioo (-1) 1)) :
    IntegrableOn (fun ζ ↦ (f ζ) ^ 2 / ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2))
      (Ioo (-1) 1) := by
  have hm : AEStronglyMeasurable
      (fun ζ ↦ (f ζ) ^ 2 / ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2))
      (volume.restrict (Ioo (-1) 1)) := by
    have hf_m := (hf_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (μ := volume) Ioo_subset_Icc_self le_rfl)
    have h1z : ContinuousOn (fun ζ : ℝ ↦ 1 - ζ ^ 2) (Ioo (-1) 1) :=
      (continuous_const.sub (continuous_id.pow 2)).continuousOn
    have h1z_pos : ∀ ζ ∈ Ioo (-1 : ℝ) 1, 0 < 1 - ζ ^ 2 := fun _ hζ ↦ by
      nlinarith [hζ.1, hζ.2]
    have hden_c : ContinuousOn
        (fun ζ : ℝ ↦ ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2)⁻¹) (Ioo (-1) 1) :=
      (h1z.mul (((continuousOn_const.div h1z fun ζ hζ ↦ (h1z_pos ζ hζ).ne').log
        fun ζ hζ ↦ (div_pos two_pos (h1z_pos ζ hζ)).ne').pow 2)).inv₀ fun ζ hζ ↦
          mul_ne_zero (h1z_pos ζ hζ).ne'
            (pow_ne_zero 2 (Real.log_pos ((one_lt_div (h1z_pos ζ hζ)).2
              (by linarith [sq_nonneg ζ]))).ne')
    have hden_m : AEStronglyMeasurable
        (fun ζ : ℝ ↦ ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2)⁻¹)
        (volume.restrict (Ioo (-1) 1)) :=
      hden_c.aestronglyMeasurable measurableSet_Ioo
    exact ((hf_m.pow 2).mul hden_m).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  exact hardy_integrableOn_of_lintegral measurableSet_Ioo hm
    (fun ζ hζ ↦ div_nonneg (sq_nonneg _)
      (mul_nonneg (by nlinarith [hζ.1, hζ.2]) (sq_nonneg _)))
    (fun ζ hζ ↦ mul_nonneg (by nlinarith [hζ.1, hζ.2]) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (symmetricHardyLogSq_lintegral hf_cont hf_deriv) hrhs

/-- **Symmetric Kadlec–Kufner logarithmic-critical Hardy inequality on `(-1, 1)`** (Bochner). -/
theorem symmetricHardyLogSq {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' ζ) ζ)
    (hrhs : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) * ((f ζ) ^ 2 + (f' ζ) ^ 2)) (Ioo (-1) 1)) :
    ∫ ζ in Ioo (-1 : ℝ) 1,
        (f ζ) ^ 2 / ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2) ≤
      (64 / Real.log 2) * ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) * ((f ζ) ^ 2 + (f' ζ) ^ 2) :=
  hardy_integral_of_lintegral (div_nonneg (by norm_num) (Real.log_pos one_lt_two).le)
    measurableSet_Ioo
    (symmetricHardyLogSq_integrableOn hf_cont hf_deriv hrhs).aestronglyMeasurable
    (fun ζ hζ ↦ div_nonneg (sq_nonneg _)
      (mul_nonneg (by nlinarith [hζ.1, hζ.2]) (sq_nonneg _)))
    (fun ζ hζ ↦ mul_nonneg (by nlinarith [hζ.1, hζ.2]) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (symmetricHardyLogSq_lintegral hf_cont hf_deriv) hrhs

/-- **Symmetric Kadlec–Kufner power-weighted Hardy inequality on `(-1, 1)`** (`lintegral`). -/
theorem symmetricHardyPower_lintegral {α : ℝ} (hα : 0 < α) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' ζ) ζ) :
    ∫⁻ ζ in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - ζ ^ 2) ^ (α - 1) * (f ζ) ^ 2) ∂volume ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (α - 1)) * hardyPowerConst α) *
        ∫⁻ ζ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((1 - ζ ^ 2) ^ (α + 1) * ((f ζ) ^ 2 + (f' ζ) ^ 2)) ∂volume := by
  obtain ⟨⟨hl_c, hl_d⟩, ⟨hr_c, hr_d⟩⟩ := symm_split_deriv hf_cont hf_deriv
  have hl := hardyPower_lintegral hα hl_c hl_d
  have hr := hardyPower_lintegral hα hr_c hr_d
  set M := max 1 ((2 : ℝ) ^ (α - 1))
  have hM : 0 ≤ M := le_max_of_le_left zero_le_one
  have hstep : ∀ (g g' : ℝ → ℝ) (σ : ℝ → ℝ)
      (hσ : ∀ x ∈ Ioo (0 : ℝ) 1, 1 - σ x ^ 2 = x * (2 - x)),
      (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α - 1) * (g x) ^ 2)) ≤
        ENNReal.ofReal (hardyPowerConst α) *
          ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α + 1) * ((g x) ^ 2 + (g' x) ^ 2)) →
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - σ x ^ 2) ^ (α - 1) * (g x) ^ 2) ≤
        ENNReal.ofReal (M * hardyPowerConst α) *
          ∫⁻ x in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - σ x ^ 2) ^ (α + 1) * ((g x) ^ 2 + (g' x) ^ 2)) := by
    intro g g' σ hσ hhardy
    calc ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - σ x ^ 2) ^ (α - 1) * (g x) ^ 2)
        ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (M * (x ^ (α - 1) * (g x) ^ 2)) := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun x hx ↦ ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hσ x hx, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (symm_hardy_power_pt hx.1 hx.2) (sq_nonneg _)
      _ = ENNReal.ofReal M *
            ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α - 1) * (g x) ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_mul hM
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (hardyPowerConst α) *
            ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α + 1) * ((g x) ^ 2 + (g' x) ^ 2))) :=
          mul_le_mul_right hhardy _
      _ ≤ ENNReal.ofReal (M * hardyPowerConst α) *
            ∫⁻ x in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((1 - σ x ^ 2) ^ (α + 1) * ((g x) ^ 2 + (g' x) ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM]
          refine mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo
            (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)) _
          rw [hσ x hx]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1.le
            (le_mul_of_one_le_right hx.1.le (by linarith [hx.2])) (by linarith)) (by positivity)
  have hl_s := hstep (fun x ↦ f (x - 1)) (fun x ↦ f' (x - 1)) (fun x ↦ x - 1)
    (fun _ _ ↦ by ring) hl
  have hr_s := hstep (fun x ↦ f (1 - x)) (fun x ↦ -f' (1 - x)) (fun x ↦ 1 - x)
    (fun _ _ ↦ by ring) hr
  simp only [neg_sq] at hr_s
  rw [lintegral_Ioo_neg_one_one_split, lintegral_Ioo_neg_one_one_split, mul_add]
  exact add_le_add hl_s hr_s

/-- Integrability of the symmetric power-weighted square on `(-1, 1)`. -/
theorem symmetricHardyPower_integrableOn {α : ℝ} (hα : 0 < α) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' ζ) ζ)
    (hrhs : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ (α + 1) * ((f ζ) ^ 2 + (f' ζ) ^ 2))
      (Ioo (-1) 1)) :
    IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ (α - 1) * (f ζ) ^ 2) (Ioo (-1) 1) := by
  have h1z : ContinuousOn (fun ζ : ℝ ↦ 1 - ζ ^ 2) (Ioo (-1) 1) :=
    (continuous_const.sub (continuous_id.pow 2)).continuousOn
  have hw_m : AEStronglyMeasurable (fun ζ : ℝ ↦ (1 - ζ ^ 2) ^ (α - 1))
      (volume.restrict (Ioo (-1) 1)) :=
    (h1z.rpow_const fun ζ hζ ↦ by
      have hpos : 0 < 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
      exact Or.inl hpos.ne').aestronglyMeasurable measurableSet_Ioo
  have hf_m : AEStronglyMeasurable (fun ζ ↦ (f ζ) ^ 2) (volume.restrict (Ioo (-1) 1)) :=
    ((hf_cont.pow 2).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (μ := volume) Ioo_subset_Icc_self le_rfl)
  exact hardy_integrableOn_of_lintegral measurableSet_Ioo (hw_m.mul hf_m)
    (fun ζ hζ ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hζ.1, hζ.2]) _) (sq_nonneg _))
    (fun ζ hζ ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hζ.1, hζ.2]) _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (symmetricHardyPower_lintegral hα hf_cont hf_deriv) hrhs

/-- **Symmetric Kadlec–Kufner power-weighted Hardy inequality on `(-1, 1)`** (Bochner). -/
theorem symmetricHardyPower {α : ℝ} (hα : 0 < α) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' ζ) ζ)
    (hrhs : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ (α + 1) * ((f ζ) ^ 2 + (f' ζ) ^ 2))
      (Ioo (-1) 1)) :
    ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (α - 1) * (f ζ) ^ 2 ≤
      max 1 ((2 : ℝ) ^ (α - 1)) * hardyPowerConst α *
        ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (α + 1) * ((f ζ) ^ 2 + (f' ζ) ^ 2) :=
  hardy_integral_of_lintegral
    (mul_nonneg (le_max_of_le_left zero_le_one) (hardyPowerConst_pos hα).le) measurableSet_Ioo
    (symmetricHardyPower_integrableOn hα hf_cont hf_deriv hrhs).aestronglyMeasurable
    (fun ζ hζ ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hζ.1, hζ.2]) _) (sq_nonneg _))
    (fun ζ hζ ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hζ.1, hζ.2]) _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (symmetricHardyPower_lintegral hα hf_cont hf_deriv) hrhs

private lemma contDiffOn_Icc_hasDerivAt {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-1) 1)) :
    (∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (deriv f ζ) ζ) ∧
      IntegrableOn (fun ζ ↦ (f ζ) ^ 2 + (deriv f ζ) ^ 2) (Ioo (-1) 1) := by
  have hg_cont : ContinuousOn (derivWithin f (Icc (-1) 1)) (Icc (-1) 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  have hf_der : ∀ ζ ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (deriv f ζ) ζ := fun ζ hζ ↦
    (((hf ζ (Ioo_subset_Icc_self hζ)).contDiffAt (Icc_mem_nhds hζ.1 hζ.2)).differentiableAt
      one_ne_zero).hasDerivAt
  have hsum_icc : IntegrableOn (fun ζ ↦ (f ζ) ^ 2 + (derivWithin f (Icc (-1) 1) ζ) ^ 2)
      (Ioo (-1) 1) :=
    ((((hf.continuousOn.pow 2).integrableOn_Icc).add
      ((hg_cont.pow 2).integrableOn_Icc)).mono_set Ioo_subset_Icc_self).congr_fun
      (fun _ _ ↦ rfl) measurableSet_Ioo
  refine ⟨hf_der, hsum_icc.congr_fun (fun ζ hζ ↦ ?_) measurableSet_Ioo⟩
  dsimp only
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hζ.1 hζ.2)]

/-- `ContDiffOn ℝ 1` specialization of `WeightedSobolev.symmetricHardyLogSq`. -/
theorem symmetricHardyLogSq_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-1) 1)) :
    ∫ ζ in Ioo (-1 : ℝ) 1,
        (f ζ) ^ 2 / ((1 - ζ ^ 2) * (Real.log (2 / (1 - ζ ^ 2))) ^ 2) ≤
      (64 / Real.log 2) *
        ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) * ((f ζ) ^ 2 + (deriv f ζ) ^ 2) := by
  obtain ⟨hf_der, hsum_int⟩ := contDiffOn_Icc_hasDerivAt hf
  have hrhs : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) * ((f ζ) ^ 2 + (deriv f ζ) ^ 2)) (Ioo (-1) 1) := by
    refine hsum_int.mono'
      (((continuous_const.sub (continuous_id.pow 2)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).mul hsum_int.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun ζ hζ ↦ ?_))
    have h1z0 : 0 ≤ 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
    have h1z1 : 1 - ζ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ζ]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1z0,
      abs_of_nonneg (by positivity : 0 ≤ (f ζ) ^ 2 + (deriv f ζ) ^ 2)]
    exact mul_le_of_le_one_left (by positivity) h1z1
  exact symmetricHardyLogSq hf.continuousOn hf_der hrhs

/-- `ContDiffOn ℝ 1` specialization of `WeightedSobolev.symmetricHardyPower`. -/
theorem symmetricHardyPower_of_contDiffOn {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc (-1) 1)) :
    ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (α - 1) * (f ζ) ^ 2 ≤
      max 1 ((2 : ℝ) ^ (α - 1)) * hardyPowerConst α *
        ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (α + 1) * ((f ζ) ^ 2 + (deriv f ζ) ^ 2) := by
  obtain ⟨hf_der, hsum_int⟩ := contDiffOn_Icc_hasDerivAt hf
  have h1z_c : ContinuousOn (fun ζ : ℝ ↦ (1 - ζ ^ 2) ^ (α + 1)) (Ioo (-1) 1) :=
    ((continuous_const.sub (continuous_id.pow 2)).continuousOn).rpow_const fun ζ hζ ↦ by
      have hpos : 0 < 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
      exact Or.inl hpos.ne'
  have hrhs : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ (α + 1) * ((f ζ) ^ 2 + (deriv f ζ) ^ 2))
      (Ioo (-1) 1) := by
    refine hsum_int.mono' ((h1z_c.aestronglyMeasurable measurableSet_Ioo).mul
      hsum_int.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun ζ hζ ↦ ?_))
    have h1z0 : 0 ≤ 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
    have h1z1 : (1 - ζ ^ 2) ^ (α + 1) ≤ 1 :=
      Real.rpow_le_one h1z0 (by nlinarith [sq_nonneg ζ]) (by positivity)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1z0 _),
      abs_of_nonneg (by positivity : 0 ≤ (f ζ) ^ 2 + (deriv f ζ) ^ 2)]
    exact mul_le_of_le_one_left (by positivity) h1z1
  exact symmetricHardyPower hα hf.continuousOn hf_der hrhs

end WeightedSobolev

end
