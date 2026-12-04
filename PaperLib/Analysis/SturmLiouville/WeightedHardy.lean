module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Power-Weighted One-Dimensional Hardy Inequalities on `(0, 1)`

This module establishes the one-dimensional power-weighted Hardy inequality on `(0, 1)` for
exponents `0 ≤ α < 1`, together with its unweighted `L²(0, 1)` and `L∞(0, 1)` Sobolev corollaries
and the corresponding `L∞` and `L²` Poincaré bounds on `(0, L)` for functions vanishing at an
endpoint.

## Main declarations

- `MeasureTheory.hardyConstAlpha`: the sharp power-weighted Hardy constant `4 / (1 - α) ^ 2`.
- `MeasureTheory.integrableOn_rpow_sub_two_mul_sq`: integrability of `x ^ (α - 2) * u x ^ 2` on
  `(0, 1)` when `0 ≤ α < 1`, `u 0 = 0`, and `x ^ α * u' x ^ 2` is integrable on `(0, 1)`.
- `MeasureTheory.integral_rpow_sub_two_mul_sq_le_weighted_hardy`: the power-weighted Hardy
  inequality `∫ x in Ioo 0 1, x ^ (α - 2) * u x ^ 2 ≤`
  `(4 / (1 - α) ^ 2) * ∫ x in Ioo 0 1, x ^ α * u' x ^ 2`.
- `MeasureTheory.integral_sq_le_weighted_hardy`: unweighted `L²(0, 1)` bound
  `∫ x in Ioo 0 1, u x ^ 2 ≤ (4 / (1 - α) ^ 2) * ∫ x in Ioo 0 1, x ^ α * u' x ^ 2`.
- `MeasureTheory.one_sub_mul_sq_le_integral_rpow_mul_sq_of_right_zero`: weighted `L∞` bound
  `(1 - α) * u x ^ 2 ≤ ∫ t in Ioo 0 1, t ^ α * u' t ^ 2` when `u 1 = 0`.
- `MeasureTheory.sq_le_mul_integral_sq_of_left_zero` and
  `MeasureTheory.integral_sq_le_sq_mul_integral_sq_of_left_zero`: `L∞` and `L²` Poincaré bounds on
  `(0, L)` for functions vanishing at `0`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal

namespace MeasureTheory

/-- The power-weighted Hardy constant `4 / (1 - α) ^ 2` on `(0, 1)` for `0 ≤ α < 1`. -/
noncomputable def hardyConstAlpha (α : ℝ) : ℝ :=
  4 / (1 - α) ^ 2

theorem hardyConstAlpha_def (α : ℝ) : hardyConstAlpha α = 4 / (1 - α) ^ 2 :=
  rfl

@[simp]
theorem hardyConstAlpha_zero : hardyConstAlpha 0 = 4 := by
  norm_num [hardyConstAlpha]

theorem hardyConstAlpha_pos {α : ℝ} (hα : α < 1) : 0 < hardyConstAlpha α := by
  rw [hardyConstAlpha_def]
  have h1 : 0 < 1 - α := sub_pos.mpr hα
  positivity

/-- Cauchy-Schwarz inequality in interval integral form:
`(∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2)`. -/
private theorem intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b)
    (hg : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun t ↦ f t * g t) volume a b) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  have hnonneg : ∀ c : ℝ,
      0 ≤ (∫ t in a..b, f t ^ 2) + 2 * c * (∫ t in a..b, f t * g t) +
        c ^ 2 * (∫ t in a..b, g t ^ 2) := by
    intro c
    have hint : IntervalIntegrable (fun t ↦ (f t + c * g t) ^ 2) volume a b := by
      have h1 : (fun t ↦ (f t + c * g t) ^ 2) =
          fun t ↦ f t ^ 2 + 2 * c * (f t * g t) + c ^ 2 * g t ^ 2 := by
        ext t; ring
      rw [h1]
      exact (hf.add (hfg.const_mul (2 * c))).add (hg.const_mul (c ^ 2))
    have hpos : 0 ≤ ∫ t in a..b, (f t + c * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have hlin : ∫ t in a..b, (f t + c * g t) ^ 2 =
        (∫ t in a..b, f t ^ 2) + 2 * c * (∫ t in a..b, f t * g t) +
          c ^ 2 * (∫ t in a..b, g t ^ 2) := by
      have h1 : (fun t ↦ (f t + c * g t) ^ 2) =
          fun t ↦ f t ^ 2 + (2 * c * (f t * g t) + c ^ 2 * g t ^ 2) := by
        ext t; ring
      rw [h1, intervalIntegral.integral_add hf ((hfg.const_mul (2 * c)).add (hg.const_mul (c ^ 2))),
        intervalIntegral.integral_add (hfg.const_mul (2 * c)) (hg.const_mul (c ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, g t ^ 2
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  rcases hC.eq_or_lt with hC0 | hCpos
  · have hlin := fun c : ℝ ↦ hnonneg c
    simp only [← hC0, mul_zero, add_zero] at hlin
    by_contra hB0
    have hBne : B ≠ 0 := by
      intro h0
      rw [h0, ← hC0] at hB0
      simp at hB0
    have := hlin (-(A + 1) / (2 * B))
    have heq : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by
      field_simp [hBne]
      linarith
    linarith
  · have := hnonneg (-B / C)
    have heq : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCpos.ne']
      ring
    rw [heq] at this
    rw [sub_nonneg, div_le_iff₀ hCpos] at this
    linarith

/-- On `(0, L)` with `0 < L`, if `u` is continuous on `[0, L]`, `u 0 = 0`, and `u` has
derivative `u'` on `(0, L)` with `u' ^ 2` integrable on `(0, L)`, then `u x ^ 2 ≤ L * ∫_0^L u' ^ 2`
for every `x ∈ [0, L]`. -/
theorem sq_le_mul_integral_sq_of_left_zero {L : ℝ} (hL : 0 < L) {u u' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 L)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ u' x ^ 2) (Ioo 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    u x ^ 2 ≤ L * ∫ t in Ioo 0 L, u' t ^ 2 := by
  rcases hx.1.eq_or_lt with rfl | hxpos
  · rw [hu0]; norm_num
    exact mul_nonneg hL.le (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ sq_nonneg _)
  have hu'_Ioc : IntegrableOn (fun t ↦ u' t ^ 2) (Ioc 0 L) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hu'_sub : IntegrableOn (fun t ↦ u' t ^ 2) (Ioc 0 x) :=
    hu'_Ioc.mono_set (Ioc_subset_Ioc_right hx.2)
  have hu'_1 : IntegrableOn u' (Ioc 0 x) := by
    have hdom : IntegrableOn (fun t ↦ (1 + u' t ^ 2) / 2) (Ioc 0 x) :=
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hu'_sub).div_const 2
    refine hdom.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · have hae : u' =ᵐ[volume.restrict (Ioo 0 x)] deriv u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hu_deriv t ⟨ht.1, ht.2.trans_le hx.2⟩).deriv.symm
      have hmeas : AEStronglyMeasurable u' (volume.restrict (Ioo 0 x)) :=
        (aestronglyMeasurable_deriv u (volume.restrict (Ioo 0 x))).congr hae.symm
      rwa [AEStronglyMeasurable, restrict_Ioo_eq_restrict_Ioc] at hmeas
    · simp only [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|u' t| - 1), sq_abs (u' t)]
  have hftc : ∫ t in (0 : ℝ)..x, u' t = u x - u 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := u) (f' := u') hxpos
    · intro t ht
      exact hu_deriv t ⟨ht.1, ht.2.trans_le hx.2⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
      exact hu'_1
    · exact (hu_cont 0 ⟨le_rfl, hL.le⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hL))
    · exact (hu_cont x hx).mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset (Icc_mem_nhdsLT hxpos)
          (Icc_subset_Icc_right hx.2)))
  rw [hu0, sub_zero] at hftc
  have hcs := intervalIntegral_mul_sq_le hx.1 (f := fun _ ↦ (1 : ℝ)) (g := u')
    intervalIntegrable_const
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).2 hu'_sub)
    (by simpa using (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).2 hu'_1)
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero] at hcs
  rw [← hftc]
  have hint_le : ∫ t in (0 : ℝ)..x, u' t ^ 2 ≤ ∫ t in Ioo 0 L, u' t ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.1, ← integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hu'_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x, u' t ^ 2 :=
    intervalIntegral.integral_nonneg hx.1 fun t _ ↦ sq_nonneg _
  calc (∫ t in (0 : ℝ)..x, u' t) ^ 2 ≤ x * ∫ t in (0 : ℝ)..x, u' t ^ 2 := hcs
    _ ≤ L * ∫ t in Ioo 0 L, u' t ^ 2 :=
      mul_le_mul hx.2 hint_le hint_nonneg hL.le

/-- `L²` Poincaré inequality on `(0, L)` for functions vanishing at `0`:
`∫ x in Ioo 0 L, u x ^ 2 ≤ L ^ 2 * ∫ t in Ioo 0 L, u' t ^ 2`. -/
theorem integral_sq_le_sq_mul_integral_sq_of_left_zero {L : ℝ} (hL : 0 < L) {u u' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 L)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ u' x ^ 2) (Ioo 0 L)) :
    ∫ x in Ioo 0 L, u x ^ 2 ≤ L ^ 2 * ∫ t in Ioo 0 L, u' t ^ 2 := by
  set M := L * ∫ t in Ioo 0 L, u' t ^ 2
  have hu_int : IntegrableOn (fun x ↦ u x ^ 2) (Ioo 0 L) :=
    (hu_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M) (Ioo 0 L) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle : ∫ x in Ioo 0 L, u x ^ 2 ≤ ∫ _ in Ioo 0 L, M := by
    refine setIntegral_mono_on hu_int hconst_int measurableSet_Ioo fun x hx ↦ ?_
    exact sq_le_mul_integral_sq_of_left_zero hL hu_cont hu0 hu_deriv hu'_int
      (Ioo_subset_Icc_self hx)
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul] at hle
  calc ∫ x in Ioo 0 L, u x ^ 2 ≤ L * M := hle
    _ = L ^ 2 * ∫ t in Ioo 0 L, u' t ^ 2 := by dsimp [M]; ring

/-- Sobolev `L∞` bound on `(0, 1)` for functions vanishing at `x = 1` with `x ^ α * u' x ^ 2`
integrable (`0 ≤ α < 1`): `(1 - α) * u x ^ 2 ≤ ∫ t in Ioo 0 1, t ^ α * u' t ^ 2`. -/
theorem one_sub_mul_sq_le_integral_rpow_mul_sq_of_right_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1)) (hu1 : u 1 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ x ^ α * u' x ^ 2) (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (1 - α) * u x ^ 2 ≤ ∫ t in Ioo 0 1, t ^ α * u' t ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rcases hx.2.eq_or_lt with rfl | hxlt1
  · rw [hu1]; norm_num
    exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (rpow_nonneg ht.1.le _) (sq_nonneg _)
  have hnegα_nonpos : -α ≤ 0 := neg_nonpos.mpr hα0
  have hnegα : -1 < -α := by linarith
  have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hnegα
  have hu'_Ioc : IntegrableOn (fun t ↦ t ^ α * u' t ^ 2) (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hu'_1_Ioo : IntegrableOn u' (Ioo 0 1) := by
    have hdom : IntegrableOn (fun t ↦ (t ^ (-α) + t ^ α * u' t ^ 2) / 2) (Ioo 0 1) :=
      (hpow_int.add hu'_int).div_const 2
    refine hdom.mono' ?_ ?_
    · have hae : u' =ᵐ[volume.restrict (Ioo 0 1)] deriv u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hu_deriv t ht).deriv.symm
      exact (aestronglyMeasurable_deriv u (volume.restrict (Ioo 0 1))).congr hae.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [Real.norm_eq_abs]
      have hsq1 : (t ^ (-α / 2)) ^ 2 = t ^ (-α) := by
        rw [← rpow_natCast, ← rpow_mul ht.1.le]; congr 1; ring
      have hsq2 : (t ^ (α / 2)) ^ 2 = t ^ α := by
        rw [← rpow_natCast, ← rpow_mul ht.1.le]; congr 1; ring
      have hmid : t ^ (-α / 2) * t ^ (α / 2) = 1 := by
        rw [← rpow_add ht.1, neg_div, neg_add_cancel, rpow_zero]
      have hsq : 0 ≤ (t ^ (-α / 2) - t ^ (α / 2) * |u' t|) ^ 2 := sq_nonneg _
      have hexp : (t ^ (-α / 2) - t ^ (α / 2) * |u' t|) ^ 2 =
          t ^ (-α) - 2 * |u' t| + t ^ α * u' t ^ 2 := by
        calc (t ^ (-α / 2) - t ^ (α / 2) * |u' t|) ^ 2
            = (t ^ (-α / 2)) ^ 2 -
                2 * (t ^ (-α / 2) * t ^ (α / 2)) * |u' t| + (t ^ (α / 2)) ^ 2 * |u' t| ^ 2 := by
              ring
          _ = t ^ (-α) - 2 * |u' t| + t ^ α * u' t ^ 2 := by
              rw [hsq1, hsq2, hmid, sq_abs]; ring
      linarith
  have hu'_1_Ioc : IntegrableOn u' (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hftc : ∫ t in x..1, u' t = u 1 - u x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := u) (f' := u') hxlt1
    · intro t ht
      exact hu_deriv t ⟨hx.1.trans_lt ht.1, ht.2⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
      exact hu'_1_Ioc.mono_set (Ioc_subset_Ioc_left hx.1)
    · exact (hu_cont x hx).mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset (Icc_mem_nhdsGT hxlt1)
          (Icc_subset_Icc_left hx.1)))
    · exact (hu_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  rw [hu1, zero_sub] at hftc
  have hf_sq : IntervalIntegrable (fun t : ℝ ↦ (t ^ (-α / 2)) ^ 2) volume x 1 := by
    have heq : (fun t : ℝ ↦ (t ^ (-α / 2)) ^ 2) =ᵐ[volume.restrict (Ioc x 1)]
        fun t ↦ t ^ (-α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htpos : 0 < t := hx.1.trans_lt ht.1
      rw [← rpow_natCast, ← rpow_mul htpos.le]
      congr 1; ring
    have hpow_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Ioc x 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hpow_int.mono_set (Ioo_subset_Ioo_left hx.1)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
    exact hpow_ioc.congr_fun_ae heq.symm
  have hg_sq : IntervalIntegrable (fun t : ℝ ↦ (t ^ (α / 2) * u' t) ^ 2) volume x 1 := by
    have heq : (fun t : ℝ ↦ (t ^ (α / 2) * u' t) ^ 2) =ᵐ[volume.restrict (Ioc x 1)]
        fun t ↦ t ^ α * u' t ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htpos : 0 < t := hx.1.trans_lt ht.1
      rw [mul_pow, ← rpow_natCast, ← rpow_mul htpos.le]
      congr 2; ring
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
    exact (hu'_Ioc.mono_set (Ioc_subset_Ioc_left hx.1)).congr_fun_ae heq.symm
  have hfg : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (-α / 2) * (t ^ (α / 2) * u' t)) volume x 1 := by
    have heq : (fun t : ℝ ↦ t ^ (-α / 2) * (t ^ (α / 2) * u' t)) =ᵐ[volume.restrict (Ioc x 1)]
        u' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htpos : 0 < t := hx.1.trans_lt ht.1
      rw [← mul_assoc, ← rpow_add htpos, neg_div, neg_add_cancel, rpow_zero, one_mul]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
    exact (hu'_1_Ioc.mono_set (Ioc_subset_Ioc_left hx.1)).congr_fun_ae heq.symm
  have hcs := intervalIntegral_mul_sq_le hx.2 hf_sq hg_sq hfg
  have hfg_eq : ∫ t in x..1, t ^ (-α / 2) * (t ^ (α / 2) * u' t) = ∫ t in x..1, u' t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [uIoc_of_le hx.2] at ht
    have htpos : 0 < t := hx.1.trans_lt ht.1
    rw [← mul_assoc, ← rpow_add htpos, neg_div, neg_add_cancel, rpow_zero, one_mul]
  have hf_eq : ∫ t in x..1, (t ^ (-α / 2)) ^ 2 ≤ 1 / (1 - α) := by
    have heq : ∫ t in x..1, (t ^ (-α / 2)) ^ 2 = ∫ t in x..1, t ^ (-α) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hx.2] at ht
      have htpos : 0 < t := hx.1.trans_lt ht.1
      rw [← rpow_natCast, ← rpow_mul htpos.le]
      congr 1; ring
    rw [heq, integral_rpow (Or.inl hnegα), one_rpow]
    have hden : -α + 1 = 1 - α := by ring
    rw [hden]
    have hnonneg : 0 ≤ x ^ (1 - α) := rpow_nonneg hx.1 _
    exact div_le_div_of_nonneg_right (by linarith) h1α.le
  have hg_eq : ∫ t in x..1, (t ^ (α / 2) * u' t) ^ 2 ≤ ∫ t in Ioo 0 1, t ^ α * u' t ^ 2 := by
    have heq : ∫ t in x..1, (t ^ (α / 2) * u' t) ^ 2 = ∫ t in x..1, t ^ α * u' t ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hx.2] at ht
      have htpos : 0 < t := hx.1.trans_lt ht.1
      rw [mul_pow, ← rpow_natCast, ← rpow_mul htpos.le]
      congr 2; ring
    rw [heq, intervalIntegral.integral_of_le hx.2, ← integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hu'_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        mul_nonneg (rpow_nonneg ht.1.le _) (sq_nonneg _))
      (Eventually.of_forall (Ioc_subset_Ioc_left hx.1))
  rw [hfg_eq, hftc, neg_sq] at hcs
  have hf_nonneg : 0 ≤ ∫ t in x..1, (t ^ (-α / 2)) ^ 2 :=
    intervalIntegral.integral_nonneg hx.2 fun t _ ↦ sq_nonneg _
  have hg_nonneg : 0 ≤ ∫ t in x..1, (t ^ (α / 2) * u' t) ^ 2 :=
    intervalIntegral.integral_nonneg hx.2 fun t _ ↦ sq_nonneg _
  have hbound : u x ^ 2 ≤ (1 / (1 - α)) * ∫ t in Ioo 0 1, t ^ α * u' t ^ 2 :=
    hcs.trans (mul_le_mul hf_eq hg_eq hg_nonneg (by positivity))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1α, mul_comm] at hbound
  exact hbound

/-- Pointwise growth bound near `x = 0` when `u 0 = 0` and `x ^ α * u' x ^ 2` is integrable:
`x ^ (α - 1) * u x ^ 2 ≤ (1 / (1 - α)) * ∫ t in Ioo 0 x, t ^ α * u' t ^ 2` for `x ∈ (0, 1]`. -/
private theorem rpow_sub_one_mul_sq_le_of_left_zero {α : ℝ} (hα1 : α < 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ x ^ α * u' x ^ 2) (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioc 0 1) :
    x ^ (α - 1) * u x ^ 2 ≤ (1 / (1 - α)) * ∫ t in Ioo 0 x, t ^ α * u' t ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hnegα : -1 < -α := by linarith
  have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hnegα
  have hu'_Ioc : IntegrableOn (fun t ↦ t ^ α * u' t ^ 2) (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hu'_1_Ioo : IntegrableOn u' (Ioo 0 1) := by
    have hdom : IntegrableOn (fun t ↦ (t ^ (-α) + t ^ α * u' t ^ 2) / 2) (Ioo 0 1) :=
      (hpow_int.add hu'_int).div_const 2
    refine hdom.mono' ?_ ?_
    · have hae : u' =ᵐ[volume.restrict (Ioo 0 1)] deriv u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hu_deriv t ht).deriv.symm
      exact (aestronglyMeasurable_deriv u (volume.restrict (Ioo 0 1))).congr hae.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [Real.norm_eq_abs]
      have hsq1 : (t ^ (-α / 2)) ^ 2 = t ^ (-α) := by
        rw [← rpow_natCast, ← rpow_mul ht.1.le]; congr 1; ring
      have hsq2 : (t ^ (α / 2)) ^ 2 = t ^ α := by
        rw [← rpow_natCast, ← rpow_mul ht.1.le]; congr 1; ring
      have hmid : t ^ (-α / 2) * t ^ (α / 2) = 1 := by
        rw [← rpow_add ht.1, neg_div, neg_add_cancel, rpow_zero]
      have hsq : 0 ≤ (t ^ (-α / 2) - t ^ (α / 2) * |u' t|) ^ 2 := sq_nonneg _
      have hexp : (t ^ (-α / 2) - t ^ (α / 2) * |u' t|) ^ 2 =
          t ^ (-α) - 2 * |u' t| + t ^ α * u' t ^ 2 := by
        calc (t ^ (-α / 2) - t ^ (α / 2) * |u' t|) ^ 2
            = (t ^ (-α / 2)) ^ 2 -
                2 * (t ^ (-α / 2) * t ^ (α / 2)) * |u' t| + (t ^ (α / 2)) ^ 2 * |u' t| ^ 2 := by
              ring
          _ = t ^ (-α) - 2 * |u' t| + t ^ α * u' t ^ 2 := by
              rw [hsq1, hsq2, hmid, sq_abs]; ring
      linarith
  have hu'_1_Ioc : IntegrableOn u' (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hftc : ∫ t in (0 : ℝ)..x, u' t = u x - u 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := u) (f' := u') hx.1
    · intro t ht
      exact hu_deriv t ⟨ht.1, ht.2.trans_le hx.2⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
      exact hu'_1_Ioc.mono_set (Ioc_subset_Ioc_right hx.2)
    · exact (hu_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    · exact (hu_cont x ⟨hx.1.le, hx.2⟩).mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset (Icc_mem_nhdsLT hx.1)
          (Icc_subset_Icc_right hx.2)))
  rw [hu0, sub_zero] at hftc
  have hf_sq : IntervalIntegrable (fun t : ℝ ↦ (t ^ (-α / 2)) ^ 2) volume 0 x := by
    have heq : (fun t : ℝ ↦ (t ^ (-α / 2)) ^ 2) =ᵐ[volume.restrict (Ioc 0 x)]
        fun t ↦ t ^ (-α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← rpow_natCast, ← rpow_mul ht.1.le]
      congr 1; ring
    have hpow_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Ioc 0 x) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hpow_int.mono_set (Ioo_subset_Ioo_right hx.2)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
    exact hpow_ioc.congr_fun_ae heq.symm
  have hg_sq : IntervalIntegrable (fun t : ℝ ↦ (t ^ (α / 2) * u' t) ^ 2) volume 0 x := by
    have heq : (fun t : ℝ ↦ (t ^ (α / 2) * u' t) ^ 2) =ᵐ[volume.restrict (Ioc 0 x)]
        fun t ↦ t ^ α * u' t ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [mul_pow, ← rpow_natCast, ← rpow_mul ht.1.le]
      congr 2; ring
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
    exact (hu'_Ioc.mono_set (Ioc_subset_Ioc_right hx.2)).congr_fun_ae heq.symm
  have hfg : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (-α / 2) * (t ^ (α / 2) * u' t)) volume 0 x := by
    have heq : (fun t : ℝ ↦ t ^ (-α / 2) * (t ^ (α / 2) * u' t)) =ᵐ[volume.restrict (Ioc 0 x)]
        u' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← mul_assoc, ← rpow_add ht.1, neg_div, neg_add_cancel, rpow_zero, one_mul]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
    exact (hu'_1_Ioc.mono_set (Ioc_subset_Ioc_right hx.2)).congr_fun_ae heq.symm
  have hcs := intervalIntegral_mul_sq_le hx.1.le hf_sq hg_sq hfg
  have hfg_eq : ∫ t in (0 : ℝ)..x, t ^ (-α / 2) * (t ^ (α / 2) * u' t) =
      ∫ t in (0 : ℝ)..x, u' t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [uIoc_of_le hx.1.le] at ht
    rw [← mul_assoc, ← rpow_add ht.1, neg_div, neg_add_cancel, rpow_zero, one_mul]
  have hf_eq : ∫ t in (0 : ℝ)..x, (t ^ (-α / 2)) ^ 2 = x ^ (1 - α) / (1 - α) := by
    have heq : ∫ t in (0 : ℝ)..x, (t ^ (-α / 2)) ^ 2 = ∫ t in (0 : ℝ)..x, t ^ (-α) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hx.1.le] at ht
      rw [← rpow_natCast, ← rpow_mul ht.1.le]
      congr 1; ring
    rw [heq, integral_rpow (Or.inl hnegα), zero_rpow (by linarith)]
    have hden : -α + 1 = 1 - α := by ring
    rw [hden, sub_zero]
  have hg_eq : ∫ t in (0 : ℝ)..x, (t ^ (α / 2) * u' t) ^ 2 =
      ∫ t in Ioo 0 x, t ^ α * u' t ^ 2 := by
    have heq : ∫ t in (0 : ℝ)..x, (t ^ (α / 2) * u' t) ^ 2 =
        ∫ t in (0 : ℝ)..x, t ^ α * u' t ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hx.1.le] at ht
      rw [mul_pow, ← rpow_natCast, ← rpow_mul ht.1.le]
      congr 2; ring
    rw [heq, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  rw [hfg_eq, hftc, hf_eq, hg_eq] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (rpow_nonneg hx.1.le (α - 1))
  have hcancel : x ^ (α - 1) * (x ^ (1 - α) / (1 - α)) = 1 / (1 - α) := by
    rw [mul_div_assoc', ← rpow_add hx.1]
    have hexp : α - 1 + (1 - α) = 0 := by ring
    rw [hexp, rpow_zero]
  calc x ^ (α - 1) * u x ^ 2
      ≤ x ^ (α - 1) * (x ^ (1 - α) / (1 - α) * ∫ t in Ioo 0 x, t ^ α * u' t ^ 2) := hmul
    _ = (x ^ (α - 1) * (x ^ (1 - α) / (1 - α))) * ∫ t in Ioo 0 x, t ^ α * u' t ^ 2 := by ring
    _ = (1 / (1 - α)) * ∫ t in Ioo 0 x, t ^ α * u' t ^ 2 := by rw [hcancel]

/-- Finite-interval truncation of the power-weighted Hardy inequality on `[ε, 1]`
for `0 < ε < 1`. -/
private theorem truncated_weighted_hardy_le {α ε : ℝ} (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ x ^ α * u' x ^ 2) (Ioo 0 1)) :
    ∫ x in Ioo ε 1, x ^ (α - 2) * u x ^ 2 ≤
      (1 / (1 - α) ^ 2) * (∫ t in Ioo 0 ε, t ^ α * u' t ^ 2) +
        (2 / (1 - α)) * (∫ x in Ioo ε 1, x ^ (α - 2) * u x ^ 2) ^ ((1 : ℝ) / 2) *
          (∫ x in Ioo 0 1, x ^ α * u' x ^ 2) ^ ((1 : ℝ) / 2) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have hu'_Ioc : IntegrableOn (fun t ↦ t ^ α * u' t ^ 2) (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hu'_eps : IntegrableOn (fun t ↦ t ^ α * u' t ^ 2) (Ioc ε 1) :=
    hu'_Ioc.mono_set (Ioc_subset_Ioc_left hε0.le)
  have hu_cont_eps : ContinuousOn u (Icc ε 1) :=
    hu_cont.mono (Icc_subset_Icc_left hε0.le)
  have hF_deriv : ∀ x ∈ Ioo ε 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (α - 1) / (α - 1) * u t ^ 2)
        (x ^ (α - 2) * u x ^ 2 + (2 / (α - 1)) * (x ^ (α - 1) * u x * u' x)) x := by
    intro x hx
    have hxpos : 0 < x := hε0.trans hx.1
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ (α - 1) / (α - 1)) (x ^ (α - 2)) x := by
      have h1 := (hasDerivAt_rpow_const (p := α - 1) (Or.inl hxpos.ne')).div_const (α - 1)
      have heq : (α - 1) * x ^ (α - 1 - 1) / (α - 1) = x ^ (α - 2) := by
        field_simp [hα1_ne]
        congr 1; ring
      rwa [heq] at h1
    have hq : HasDerivAt (u * u) (2 * u x * u' x) x := by
      convert (hu_deriv x ⟨hxpos, hx.2⟩).mul (hu_deriv x ⟨hxpos, hx.2⟩) using 1
      ring
    have hpq := hp.mul hq
    convert hpq using 1
    · ext t; simp [sq]
    · simp only [Pi.mul_apply]; field_simp [hα1_ne]
  have hterm1 : IntegrableOn (fun x : ℝ ↦ x ^ (α - 2) * u x ^ 2) (Ioc ε 1) := by
    refine ((continuousOn_id.rpow_const fun x (hx : x ∈ Icc ε 1) ↦
      Or.inl (hε0.trans_le hx.1).ne').mul
      (hu_cont_eps.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hterm2 :
      IntegrableOn (fun x : ℝ ↦ (2 / (α - 1)) * (x ^ (α - 1) * u x * u' x)) (Ioc ε 1) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (2 / (1 - α)) *
        ((x ^ (α - 2) * u x ^ 2 + x ^ α * u' x ^ 2) / 2)) (Ioc ε 1) :=
      ((hterm1.add hu'_eps).div_const 2).const_mul (2 / (1 - α))
    refine h1.mono' ?_ ?_
    · have hae :
          (fun x : ℝ ↦ (2 / (α - 1)) * (x ^ (α - 1) * u x * u' x)) =ᵐ[volume.restrict (Ioc ε 1)]
          fun x ↦ (2 / (α - 1)) * (x ^ (α - 1) * u x * deriv u x) := by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [(hu_deriv x ⟨hε0.trans hx.1, hx.2⟩).deriv]
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ ↦ (2 / (α - 1)) * (x ^ (α - 1) * u x * deriv u x))
          (volume.restrict (Ioc ε 1)) := by
        refine aestronglyMeasurable_const.mul ?_
        have hleft : AEStronglyMeasurable
            (fun x : ℝ ↦ x ^ (α - 1) * u x) (volume.restrict (Ioc ε 1)) :=
          (((continuousOn_id.rpow_const fun x (hx : x ∈ Icc ε 1) ↦
            Or.inl (hε0.trans_le hx.1).ne').mul
            hu_cont_eps).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
        refine hleft.mul ?_
        rw [AEStronglyMeasurable, ← restrict_Ioo_eq_restrict_Ioc]
        exact aestronglyMeasurable_deriv u (volume.restrict (Ioo ε 1))
      exact hmeas.congr hae.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxpos : 0 < x := hε0.trans hx.1
      simp only [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_ofNat]
      have habs : |α - 1| = 1 - α := by rw [abs_of_neg (by linarith)]; ring
      rw [habs, abs_of_pos (rpow_pos_of_pos hxpos _)]
      have hsq : x ^ (α - 1) * |u x| * |u' x| ≤ (x ^ (α - 2) * u x ^ 2 + x ^ α * u' x ^ 2) / 2 := by
        have hid : (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|) =
            x ^ (α - 1) * |u x| * |u' x| := by
          have hp : x ^ ((α - 2) / 2) * x ^ (α / 2) = x ^ (α - 1) := by
            rw [← rpow_add hxpos]; congr 1; ring
          calc (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|)
              = (x ^ ((α - 2) / 2) * x ^ (α / 2)) * |u x| * |u' x| := by ring
            _ = x ^ (α - 1) * |u x| * |u' x| := by rw [hp]
        have hsq1 : (x ^ ((α - 2) / 2) * |u x|) ^ 2 = x ^ (α - 2) * u x ^ 2 := by
          rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
        have hsq2 : (x ^ (α / 2) * |u' x|) ^ 2 = x ^ α * u' x ^ 2 := by
          rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
        nlinarith [sq_nonneg (x ^ ((α - 2) / 2) * |u x| - x ^ (α / 2) * |u' x|)]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hftc : ∫ x in ε..1, (x ^ (α - 2) * u x ^ 2 + (2 / (α - 1)) * (x ^ (α - 1) * u x * u' x)) =
      (1 : ℝ) ^ (α - 1) / (α - 1) * u 1 ^ 2 - ε ^ (α - 1) / (α - 1) * u ε ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hε1 hF_deriv
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le]
      exact hterm1.add hterm2
    · have hcont_pt : ContinuousWithinAt
          (fun t : ℝ ↦ t ^ (α - 1) / (α - 1) * u t ^ 2) (Icc ε 1) ε :=
        ((continuousOn_id.rpow_const fun x (hx : x ∈ Icc ε 1) ↦
          Or.inl (hε0.trans_le hx.1).ne').div_const
          (α - 1) |>.mul (hu_cont_eps.pow 2)).continuousWithinAt ⟨le_rfl, hε1.le⟩
      exact hcont_pt.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hε1))
    · have hcont_pt : ContinuousWithinAt
          (fun t : ℝ ↦ t ^ (α - 1) / (α - 1) * u t ^ 2) (Icc ε 1) 1 :=
        ((continuousOn_id.rpow_const fun x (hx : x ∈ Icc ε 1) ↦
          Or.inl (hε0.trans_le hx.1).ne').div_const
          (α - 1) |>.mul (hu_cont_eps.pow 2)).continuousWithinAt ⟨hε1.le, le_rfl⟩
      exact hcont_pt.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hε1))
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le).2 hterm1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le).2 hterm2)] at hftc
  have hcs := intervalIntegral_mul_sq_le hε1.le
    (f := fun x : ℝ ↦ x ^ ((α - 2) / 2) * |u x|)
    (g := fun x : ℝ ↦ x ^ (α / 2) * |u' x|)
    (by
      have heq : (fun x : ℝ ↦ (x ^ ((α - 2) / 2) * |u x|) ^ 2) =ᵐ[volume.restrict (Ioc ε 1)]
          fun x ↦ x ^ (α - 2) * u x ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hxpos : 0 < x := hε0.trans hx.1
        rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le]
      exact hterm1.congr_fun_ae heq.symm)
    (by
      have heq : (fun x : ℝ ↦ (x ^ (α / 2) * |u' x|) ^ 2) =ᵐ[volume.restrict (Ioc ε 1)]
          fun x ↦ x ^ α * u' x ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hxpos : 0 < x := hε0.trans hx.1
        rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le]
      exact hu'_eps.congr_fun_ae heq.symm)
    (by
      have heq :
          (fun x : ℝ ↦ (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|)) =ᵐ[
            volume.restrict (Ioc ε 1)]
          fun x ↦ x ^ (α - 1) * |u x| * |u' x| := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hxpos : 0 < x := hε0.trans hx.1
        have hp : x ^ ((α - 2) / 2) * x ^ (α / 2) = x ^ (α - 1) := by
          rw [← rpow_add hxpos]; congr 1; ring
        calc (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|)
            = (x ^ ((α - 2) / 2) * x ^ (α / 2)) * |u x| * |u' x| := by ring
          _ = x ^ (α - 1) * |u x| * |u' x| := by rw [hp]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le]
      have hdom_abs :
          IntegrableOn (fun x : ℝ ↦ (x ^ (α - 2) * u x ^ 2 + x ^ α * u' x ^ 2) / 2) (Ioc ε 1) :=
        (hterm1.add hu'_eps).div_const 2
      have habs_int : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * |u x| * |u' x|) (Ioc ε 1) := by
        refine hdom_abs.mono' ?_ ?_
        · have hae : (fun x : ℝ ↦ x ^ (α - 1) * |u x| * |u' x|) =ᵐ[volume.restrict (Ioc ε 1)]
              fun x ↦ |(2 / (α - 1)) * (x ^ (α - 1) * u x * u' x)| * ((1 - α) / 2) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            have hxpos : 0 < x := hε0.trans hx.1
            simp only [abs_mul, abs_div, Nat.abs_ofNat]
            have habs : |α - 1| = 1 - α := by rw [abs_of_neg (by linarith)]; ring
            rw [habs, abs_of_pos (rpow_pos_of_pos hxpos _)]
            field_simp [h1α.ne']
          exact (hterm2.norm.mul_const ((1 - α) / 2)).aestronglyMeasurable.congr hae.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hxpos : 0 < x := hε0.trans hx.1
          simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hxpos _), abs_abs]
          have hid : (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|) =
              x ^ (α - 1) * |u x| * |u' x| := by
            have hp : x ^ ((α - 2) / 2) * x ^ (α / 2) = x ^ (α - 1) := by
              rw [← rpow_add hxpos]; congr 1; ring
            calc (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|)
                = (x ^ ((α - 2) / 2) * x ^ (α / 2)) * |u x| * |u' x| := by ring
              _ = x ^ (α - 1) * |u x| * |u' x| := by rw [hp]
          have hsq1 : (x ^ ((α - 2) / 2) * |u x|) ^ 2 = x ^ (α - 2) * u x ^ 2 := by
            rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
          have hsq2 : (x ^ (α / 2) * |u' x|) ^ 2 = x ^ α * u' x ^ 2 := by
            rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
          nlinarith [sq_nonneg (x ^ ((α - 2) / 2) * |u x| - x ^ (α / 2) * |u' x|)]
      exact habs_int.congr_fun_ae heq.symm)
  set I_eps := ∫ x in Ioo ε 1, x ^ (α - 2) * u x ^ 2
  set J := ∫ x in Ioo 0 1, x ^ α * u' x ^ 2
  have hI_eq : ∫ x in ε..1, (x ^ ((α - 2) / 2) * |u x|) ^ 2 = I_eps := by
    rw [intervalIntegral.integral_of_le hε1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hxpos : 0 < x := hε0.trans hx.1
    rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
  have hJ_le : ∫ x in ε..1, (x ^ (α / 2) * |u' x|) ^ 2 ≤ J := by
    rw [intervalIntegral.integral_of_le hε1.le, integral_Ioc_eq_integral_Ioo]
    have heq : ∫ x in Ioo ε 1, (x ^ (α / 2) * |u' x|) ^ 2 = ∫ x in Ioo ε 1, x ^ α * u' x ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hxpos : 0 < x := hε0.trans hx.1
      rw [mul_pow, ← rpow_natCast, ← rpow_mul hxpos.le, sq_abs]; congr 2; ring
    rw [heq]
    exact setIntegral_mono_set hu'_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _))
      (Eventually.of_forall (Ioo_subset_Ioo_left hε0.le))
  have hI_nonneg : 0 ≤ I_eps :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (rpow_nonneg (hε0.trans hx.1).le _) (sq_nonneg _)
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦ mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  have hcross_le :
      |∫ x in ε..1, x ^ (α - 1) * u x * u' x| ≤ I_eps ^ ((1 : ℝ) / 2) * J ^ ((1 : ℝ) / 2) := by
    have habs1 : |∫ x in ε..1, x ^ (α - 1) * u x * u' x| ≤
        ∫ x in ε..1, (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|) := by
      calc |∫ x in ε..1, x ^ (α - 1) * u x * u' x|
          ≤ ∫ x in ε..1, |x ^ (α - 1) * u x * u' x| :=
            intervalIntegral.abs_integral_le_integral_abs hε1.le
        _ = ∫ x in ε..1, (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with x hx
          rw [uIoc_of_le hε1.le] at hx
          have hxpos : 0 < x := hε0.trans hx.1
          simp only [abs_mul, abs_of_pos (rpow_pos_of_pos hxpos _)]
          have hp : x ^ ((α - 2) / 2) * x ^ (α / 2) = x ^ (α - 1) := by
            rw [← rpow_add hxpos]; congr 1; ring
          calc x ^ (α - 1) * |u x| * |u' x|
              = (x ^ ((α - 2) / 2) * x ^ (α / 2)) * |u x| * |u' x| := by rw [hp]
            _ = (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|) := by ring
    have hprod_le : (∫ x in ε..1, (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|)) ^ 2 ≤
        I_eps * J := by
      rw [hI_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hJ_le hI_nonneg)
    have hnonneg_mid :
        0 ≤ ∫ x in ε..1, (x ^ ((α - 2) / 2) * |u x|) * (x ^ (α / 2) * |u' x|) :=
      intervalIntegral.integral_nonneg hε1.le fun x hx ↦
        mul_nonneg (mul_nonneg (rpow_nonneg (hε0.trans_le (mem_Icc.mp hx).1).le _) (abs_nonneg _))
          (mul_nonneg (rpow_nonneg (hε0.trans_le (mem_Icc.mp hx).1).le _) (abs_nonneg _))
    have hsqrt := rpow_le_rpow (sq_nonneg _) hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← rpow_natCast, ← rpow_mul hnonneg_mid, mul_rpow hI_nonneg hJ_nonneg] at hsqrt
    norm_num at hsqrt
    exact habs1.trans hsqrt
  have hI_left : ∫ x in ε..1, x ^ (α - 2) * u x ^ 2 = I_eps := by
    rw [intervalIntegral.integral_of_le hε1.le, integral_Ioc_eq_integral_Ioo]
  rw [hI_left, intervalIntegral.integral_const_mul, one_rpow] at hftc
  have hbdry_right : (1 / (α - 1)) * u 1 ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)) (sq_nonneg _)
  have hbdry_left : -(ε ^ (α - 1) / (α - 1) * u ε ^ 2) ≤
      (1 / (1 - α) ^ 2) * ∫ t in Ioo 0 ε, t ^ α * u' t ^ 2 := by
    have heq : -(ε ^ (α - 1) / (α - 1) * u ε ^ 2) = (1 / (1 - α)) * (ε ^ (α - 1) * u ε ^ 2) := by
      field_simp [hα1_ne, h1α.ne']
      ring
    rw [heq]
    have hpt := rpow_sub_one_mul_sq_le_of_left_zero hα1 hu_cont hu0 hu_deriv hu'_int ⟨hε0, hε1.le⟩
    calc (1 / (1 - α)) * (ε ^ (α - 1) * u ε ^ 2)
        ≤ (1 / (1 - α)) * ((1 / (1 - α)) * ∫ t in Ioo 0 ε, t ^ α * u' t ^ 2) :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = (1 / (1 - α) ^ 2) * ∫ t in Ioo 0 ε, t ^ α * u' t ^ 2 := by
          field_simp [h1α.ne']
  have hcross_term : -((2 / (α - 1)) * ∫ x in ε..1, x ^ (α - 1) * u x * u' x) ≤
      (2 / (1 - α)) * I_eps ^ ((1 : ℝ) / 2) * J ^ ((1 : ℝ) / 2) := by
    have heq : -((2 / (α - 1)) * ∫ x in ε..1, x ^ (α - 1) * u x * u' x) =
        (2 / (1 - α)) * ∫ x in ε..1, x ^ (α - 1) * u x * u' x := by
      field_simp [hα1_ne, h1α.ne']
      ring
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcross_le) (by positivity)
  linarith

/-- Quadratic closure lemma: if `0 ≤ A`, `0 ≤ B`, `0 ≤ δ`, and `A ≤ δ + B * A ^ (1/2)`, then
`A ≤ (B + 2 * δ ^ (1/2)) ^ 2`. -/
private theorem le_sq_of_le_add_mul_rpow_half {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (h : A ≤ δ + B * A ^ ((1 : ℝ) / 2)) :
    A ≤ (B + 2 * δ ^ ((1 : ℝ) / 2)) ^ 2 := by
  set s := A ^ ((1 : ℝ) / 2)
  set d := δ ^ ((1 : ℝ) / 2)
  have hs : 0 ≤ s := rpow_nonneg hA _
  have hd : 0 ≤ d := rpow_nonneg hδ _
  have hs2 : s ^ 2 = A := by
    rw [← rpow_natCast, ← rpow_mul hA]; norm_num
  have hd2 : d ^ 2 = δ := by
    rw [← rpow_natCast, ← rpow_mul hδ]; norm_num
  have hquad : s ^ 2 ≤ d ^ 2 + B * s := by linarith
  have hs_le : s ≤ B + 2 * d := by
    by_contra hgt
    push Not at hgt
    nlinarith
  calc A = s ^ 2 := hs2.symm
    _ ≤ (B + 2 * d) ^ 2 := pow_le_pow_left₀ hs hs_le 2

/-- Integrability of `x ^ (α - 2) * u x ^ 2` on `(0, 1)` under the weighted Hardy hypotheses
(`0 ≤ α < 1`, `u` continuous on `[0, 1]` with `u 0 = 0`, differentiable on `(0, 1)`, and
`x ^ α * u' x ^ 2` integrable on `(0, 1)`). -/
theorem integrableOn_rpow_sub_two_mul_sq {α : ℝ} (hα1 : α < 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ x ^ α * u' x ^ 2) (Ioo 0 1)) :
    IntegrableOn (fun x ↦ x ^ (α - 2) * u x ^ 2) (Ioo 0 1) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set J := ∫ x in Ioo 0 1, x ^ α * u' x ^ 2
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦ mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  set B := (2 / (1 - α)) * J ^ ((1 : ℝ) / 2)
  have hB_nonneg : 0 ≤ B := mul_nonneg (by positivity) (rpow_nonneg hJ_nonneg _)
  have hunif : ∀ n : ℕ, ∫ x in Ioo (1 / ((n : ℝ) + 2)) 1, x ^ (α - 2) * u x ^ 2 ≤
      (B + 2 * ((1 / (1 - α) ^ 2) * J) ^ ((1 : ℝ) / 2)) ^ 2 := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have htrunc := truncated_weighted_hardy_le hα1 hε0 hε1 hu_cont hu0 hu_deriv hu'_int
    have hδ_le : (1 / (1 - α) ^ 2) * ∫ t in Ioo 0 ε, t ^ α * u' t ^ 2 ≤ (1 / (1 - α) ^ 2) * J := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_set hu'_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          mul_nonneg (rpow_nonneg ht.1.le _) (sq_nonneg _))
        (Eventually.of_forall (Ioo_subset_Ioo_right hε1.le))
    have hI_nonneg : 0 ≤ ∫ x in Ioo ε 1, x ^ (α - 2) * u x ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun x hx ↦
        mul_nonneg (rpow_nonneg (hε0.trans hx.1).le _) (sq_nonneg _)
    exact le_sq_of_le_add_mul_rpow_half hI_nonneg hB_nonneg (by positivity) (by linarith)
  set C := (B + 2 * ((1 / (1 - α) ^ 2) * J) ^ ((1 : ℝ) / 2)) ^ 2
  have hC_nonneg : 0 ≤ C := sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (α - 2) * u x ^ 2)
      (volume.restrict (Ioo 0 1)) := by
    refine ((continuousOn_id.rpow_const fun x (hx : x ∈ Ioo 0 1) ↦ Or.inl hx.1.ne').mul
      (hu_cont.pow 2 |>.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  have hnonneg_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 1), 0 ≤ x ^ (α - 2) * u x ^ 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  let f_n : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    (Ioo (1 / ((n : ℝ) + 2)) 1).indicator (fun t ↦ ENNReal.ofReal (t ^ (α - 2) * u t ^ 2)) x
  have hf_meas : ∀ n, AEMeasurable (f_n n) (volume.restrict (Ioo 0 1)) := fun n ↦
    hmeas.aemeasurable.ennreal_ofReal.indicator measurableSet_Ioo
  have hf_mono : ∀ᵐ x ∂volume.restrict (Ioo 0 1), Monotone (fun n ↦ f_n n x) := by
    refine ae_of_all _ fun x m n hmn ↦ ?_
    refine indicator_le_indicator_of_subset (Ioo_subset_Ioo_left ?_) (fun _ ↦ zero_le) x
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    linarith [Nat.cast_le (α := ℝ).mpr hmn]
  have hf_lim : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ f_n n x) atTop (𝓝 (ENNReal.ofReal (x ^ (α - 2) * u x ^ 2))) := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hεx : 1 / ((n : ℝ) + 2) < x := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < x * (N : ℝ) := by
        have := (div_lt_iff₀ hx.1).mp hN
        linarith [mul_comm (N : ℝ) x]
      nlinarith [Nat.cast_le (α := ℝ).mpr hn]
    have hmem : x ∈ Ioo (1 / ((n : ℝ) + 2)) 1 := ⟨hεx, hx.2⟩
    dsimp only [f_n]
    rw [indicator_of_mem hmem]
  have hlint_lim := lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hf_lim))
  have hlint_le :
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α - 2) * u x ^ 2) ≤ ENNReal.ofReal C := by
    refine le_of_tendsto hlint_lim (Eventually.of_forall fun n ↦ ?_)
    set ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsub : Ioo ε 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hε0.le
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hsub]
    have hint_ε : IntegrableOn (fun x : ℝ ↦ x ^ (α - 2) * u x ^ 2) (Ioo ε 1) :=
      ((continuousOn_id.rpow_const fun x (hx : x ∈ Icc ε 1) ↦ Or.inl (hε0.trans_le hx.1).ne').mul
        (hu_cont.pow 2 |>.mono (Icc_subset_Icc_left hε0.le))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ε
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        mul_nonneg (rpow_nonneg (hε0.trans hx.1).le _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hunif n)
  exact ⟨hmeas,
    (hasFiniteIntegral_iff_ofReal hnonneg_ae).2 (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩

/-- **Power-weighted one-dimensional Hardy inequality on `(0, 1)`**:
for `0 ≤ α < 1` and `u` continuous on `[0, 1]` with `u 0 = 0`, differentiable on `(0, 1)`, and
`x ^ α * u' x ^ 2` integrable on `(0, 1)`,
`∫ x in Ioo 0 1, x ^ (α - 2) * u x ^ 2 ≤ (4 / (1 - α) ^ 2) * ∫ x in Ioo 0 1, x ^ α * u' x ^ 2`. -/
theorem integral_rpow_sub_two_mul_sq_le_weighted_hardy {α : ℝ} (hα1 : α < 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ x ^ α * u' x ^ 2) (Ioo 0 1)) :
    ∫ x in Ioo 0 1, x ^ (α - 2) * u x ^ 2 ≤
      hardyConstAlpha α * ∫ x in Ioo 0 1, x ^ α * u' x ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hint_full := integrableOn_rpow_sub_two_mul_sq hα1 hu_cont hu0 hu_deriv hu'_int
  set I := ∫ x in Ioo 0 1, x ^ (α - 2) * u x ^ 2
  set J := ∫ x in Ioo 0 1, x ^ α * u' x ^ 2
  have hI_nonneg : 0 ≤ I :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦ mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦ mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  have hlim_I : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (1 / ((n : ℝ) + 2)) 1, x ^ (α - 2) * u x ^ 2)
      atTop (𝓝 I) := by
    have hdom : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1,
        (Ioo (1 / ((n : ℝ) + 2)) 1).indicator (fun t ↦ t ^ (α - 2) * u t ^ 2) x)
        atTop (𝓝 I) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ x ^ (α - 2) * u x ^ 2)
        (Eventually.of_forall fun n ↦ hint_full.aestronglyMeasurable.indicator measurableSet_Ioo)
        (Eventually.of_forall fun n ↦
          (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ ?_))
        hint_full
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ ?_))
      · have hnonneg : 0 ≤ x ^ (α - 2) * u x ^ 2 :=
          mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
        by_cases hxmem : x ∈ Ioo (1 / ((n : ℝ) + 2)) 1
        · rw [norm_indicator_eq_indicator_norm, indicator_of_mem hxmem, Real.norm_eq_abs,
            abs_of_nonneg hnonneg]
        · rw [norm_indicator_eq_indicator_norm, indicator_of_notMem hxmem]
          exact hnonneg
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hεx : 1 / ((n : ℝ) + 2) < x := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < x * (N : ℝ) := by
            have := (div_lt_iff₀ hx.1).mp hN
            linarith [mul_comm (N : ℝ) x]
          nlinarith [Nat.cast_le (α := ℝ).mpr hn]
        have hmem : x ∈ Ioo (1 / ((n : ℝ) + 2)) 1 := ⟨hεx, hx.2⟩
        rw [indicator_of_mem hmem]
    refine hdom.congr fun n ↦ ?_
    set ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_left hε0.le)]
  have hlim_δ : Tendsto (fun n : ℕ ↦ ∫ t in Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)), t ^ α * u' t ^ 2)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1,
        (Ioo (0 : ℝ) (1 / ((n : ℝ) + 2))).indicator (fun s ↦ s ^ α * u' s ^ 2) t)
        atTop (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ t ^ α * u' t ^ 2)
        (Eventually.of_forall fun n ↦ hu'_int.aestronglyMeasurable.indicator measurableSet_Ioo)
        (Eventually.of_forall fun n ↦
          (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_))
        hu'_int
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_))
      · have hnonneg : 0 ≤ t ^ α * u' t ^ 2 :=
          mul_nonneg (rpow_nonneg ht.1.le _) (sq_nonneg _)
        by_cases htmem : t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 2))
        · rw [norm_indicator_eq_indicator_norm, indicator_of_mem htmem, Real.norm_eq_abs,
            abs_of_nonneg hnonneg]
        · rw [norm_indicator_eq_indicator_norm, indicator_of_notMem htmem]
          exact hnonneg
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hεt : 1 / ((n : ℝ) + 2) < t := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < t * (N : ℝ) := by
            have := (div_lt_iff₀ ht.1).mp hN
            linarith [mul_comm (N : ℝ) t]
          nlinarith [Nat.cast_le (α := ℝ).mpr hn]
        have hnot : t ∉ Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)) := fun h ↦ hεt.not_gt h.2
        rw [indicator_of_notMem hnot]
    rw [integral_zero] at hdom
    refine hdom.congr fun n ↦ ?_
    set ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right hε1.le)]
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      (1 / (1 - α) ^ 2) * (∫ t in Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)), t ^ α * u' t ^ 2) +
        (2 / (1 - α)) * (∫ x in Ioo (1 / ((n : ℝ) + 2)) 1, x ^ (α - 2) * u x ^ 2) ^ ((1 : ℝ) / 2) *
          J ^ ((1 : ℝ) / 2))
      atTop (𝓝 ((1 / (1 - α) ^ 2) * 0 + (2 / (1 - α)) * I ^ ((1 : ℝ) / 2) * J ^ ((1 : ℝ) / 2))) :=
    (tendsto_const_nhds.mul hlim_δ).add
      ((tendsto_const_nhds.mul (hlim_I.rpow_const (Or.inr (by norm_num)))).mul tendsto_const_nhds)
  have hI_le : I ≤ (2 / (1 - α)) * I ^ ((1 : ℝ) / 2) * J ^ ((1 : ℝ) / 2) := by
    have hle := le_of_tendsto_of_tendsto hlim_I hrhs_lim (Eventually.of_forall fun n ↦ ?_)
    · simpa using hle
    · set ε : ℝ := 1 / ((n : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact truncated_weighted_hardy_le hα1 hε0 hε1 hu_cont hu0 hu_deriv hu'_int
  rcases hI_nonneg.eq_or_lt with hI0 | hIpos
  · rw [← hI0]
    exact mul_nonneg (hardyConstAlpha_pos hα1).le hJ_nonneg
  · have hI_sqrt_pos : 0 < I ^ ((1 : ℝ) / 2) := rpow_pos_of_pos hIpos _
    have hI_split : I = I ^ ((1 : ℝ) / 2) * I ^ ((1 : ℝ) / 2) := by
      rw [← rpow_add hIpos]; norm_num
    have hcancel : I ^ ((1 : ℝ) / 2) ≤ (2 / (1 - α)) * J ^ ((1 : ℝ) / 2) := by
      nlinarith
    have hsq := pow_le_pow_left₀ hI_sqrt_pos.le hcancel 2
    rw [mul_pow, ← rpow_natCast (I ^ ((1 : ℝ) / 2)), ← rpow_mul hI_nonneg,
      ← rpow_natCast (J ^ ((1 : ℝ) / 2)), ← rpow_mul hJ_nonneg] at hsq
    norm_num at hsq
    rw [hardyConstAlpha_def]
    have hconst : (2 * (1 - α)⁻¹) ^ 2 = 4 * ((1 - α) ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]; ring
    simp only [div_eq_mul_inv] at hsq ⊢
    rw [hconst] at hsq
    exact hsq

/-- Unweighted `L²(0, 1)` bound implied by the power-weighted Hardy inequality for `0 ≤ α < 1`:
since `x ^ (α - 2) ≥ 1` on `(0, 1)`,
`∫ x in Ioo 0 1, u x ^ 2 ≤ (4 / (1 - α) ^ 2) * ∫ x in Ioo 0 1, x ^ α * u' x ^ 2`. -/
theorem integral_sq_le_weighted_hardy {α : ℝ} (hα1 : α < 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1)) (hu0 : u 0 = 0)
    (hu_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt u (u' x) x)
    (hu'_int : IntegrableOn (fun x ↦ x ^ α * u' x ^ 2) (Ioo 0 1)) :
    ∫ x in Ioo 0 1, u x ^ 2 ≤
      hardyConstAlpha α * ∫ x in Ioo 0 1, x ^ α * u' x ^ 2 := by
  have hint_w := integrableOn_rpow_sub_two_mul_sq hα1 hu_cont hu0 hu_deriv hu'_int
  have hint_u : IntegrableOn (fun x ↦ u x ^ 2) (Ioo 0 1) :=
    (hu_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hle : ∫ x in Ioo 0 1, u x ^ 2 ≤ ∫ x in Ioo 0 1, x ^ (α - 2) * u x ^ 2 := by
    refine setIntegral_mono_on hint_u hint_w measurableSet_Ioo fun x hx ↦ ?_
    have h1 : 1 ≤ x ^ (α - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith)
    nlinarith [sq_nonneg (u x)]
  exact hle.trans
    (integral_rpow_sub_two_mul_sq_le_weighted_hardy hα1 hu_cont hu0 hu_deriv hu'_int)

end MeasureTheory
