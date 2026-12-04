module

public import PaperLib.Analysis.RadonTransform.AbelBetaKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Ultraspherical Weight Integrals, Annulus Slice Fubini, and Pairing Uniqueness

This module develops Ultraspherical weight rescaling, spherical annulus slice Fubini identities on
`(-r, r)` and `[-1, 1]`, continuous pairing uniqueness, even folding identities, and `k = 1`
specializations to `MeasureTheory.abelBetaKernel`. All results are proved unconditionally under
standard Lean axioms:

- **Ultraspherical weight Beta evaluations and linear rescaling**
  (`PaperLib.MeasureTheory.integral_Ioo_sub_sq_rpow`,
  `PaperLib.MeasureTheory.integral_Ioo_sub_sq_rpow_eq_mul_Gamma_div`,
  `PaperLib.MeasureTheory.integral_Ioo_sub_sq_rpow_mul_div`): symmetric Ultraspherical Beta
  evaluations on `(-r, r)` in both Legendre-duplicated and Euler Beta ratio forms, radical power
  identities, bounded measurable integrability, and linear rescaling `z = r * α`.
- **Spherical annulus slice domain and Fubini reduction**
  (`PaperLib.MeasureTheory.annulusSliceSet`, `PaperLib.MeasureTheory.annulusSliceIntegrand`,
  `PaperLib.MeasureTheory.integral_Ioo_integral_Ioo_max_annulus_sub_sq_rpow`): horizontal slice
  integrals, product integrability, and two-dimensional Fubini identities on
  `{(z, r) ∈ ℝ × ℝ | 1 / 2 < r < 1 ∧ |z| < r}`.
- **Ultraspherical pairing uniqueness, even folding, and `k = 1` specialization**
  (`PaperLib.MeasureTheory.eqOn_Icc_of_integral_one_sub_sq_rpow_mul_eq`,
  `PaperLib.MeasureTheory.mul_pow_integral_one_sub_sq_rpow_even`,
  `PaperLib.MeasureTheory.annulusSliceIntegrand_one`): pointwise uniqueness on `[-1, 1]` from
  continuous test-function pairing, even-function folding identities, and `k = 1` bridges to
  `MeasureTheory.abelBetaKernel`.

## Main definitions

* `PaperLib.MeasureTheory.annulusSliceSet`: the open spherical annulus slice region
  `{(z, r) ∈ ℝ × ℝ | 1 / 2 < r ∧ r < 1 ∧ |z| < r}`.
* `PaperLib.MeasureTheory.annulusSliceIntegrand`: the indicator-weighted integrand
  `1_{Ω_ann}(z, r) * r ^ (-(k - 1)) * (r ^ 2 - z ^ 2) ^ ((k - 2) / 2) * g (z / r)`.

## Main results

* `PaperLib.MeasureTheory.integral_Ioo_sub_sq_rpow`,
  `PaperLib.MeasureTheory.integral_Ioo_sub_sq_rpow_eq_mul_Gamma_div`,
  `PaperLib.MeasureTheory.integral_Ioo_sub_sq_rpow_mul_div`: symmetric Ultraspherical Beta
  evaluations and linear rescaling `z = r * α` on `(-r, r)`.
* `PaperLib.MeasureTheory.integral_annulusSliceIntegrand_fst`,
  `PaperLib.MeasureTheory.integrable_annulusSliceIntegrand`,
  `PaperLib.MeasureTheory.integral_integral_Ioi_abs_annulus_sub_sq_rpow`,
  `PaperLib.MeasureTheory.integral_Ioo_integral_Ioo_max_annulus_sub_sq_rpow`: spherical annulus
  slice integrability and two-dimensional Fubini reductions.
* `PaperLib.MeasureTheory.eqOn_Icc_of_integral_one_sub_sq_rpow_mul_eq`,
  `PaperLib.MeasureTheory.mul_pow_integral_one_sub_sq_rpow_even`: continuous test-function
  uniqueness on `[-1, 1]` and even folding identities.
* `PaperLib.MeasureTheory.annulusSliceIntegrand_one`,
  `PaperLib.MeasureTheory.integral_Ioo_sub_sq_rpow_one_eq_pi`,
  `PaperLib.MeasureTheory.intervalIntegrable_abelBetaKernel_one_mul`: `k = 1` specializations and
  bridges to `MeasureTheory.abelBetaKernel`.

## References

* S. Helgason, *The Radon Transform*, 2nd ed., Progress in Mathematics 5, Birkhäuser Boston, 1999,
  Ch. I, Sections 1–2.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 8, ISBN
  0-07-100276-6.
* [E. T. Whittaker and G. N. Watson, *A course of modern analysis*][WW21] (2021), Cambridge
  University Press, Ch. XII, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9.

## Tags

ultraspherical weight, beta integral, fubini, annulus slice, abel-beta kernel, radon transform
-/

public section

namespace PaperLib.MeasureTheory

open Filter Set
open _root_.MeasureTheory

section UltrasphericalBetaAndRescaling

private lemma sub_rpow_mul_sub_neg_rpow_eq {k : ℕ} {r z : ℝ} (hz : z ∈ Ioo (-r) r) :
    (r - z) ^ ((k : ℝ) / 2 - 1) * (z - -r) ^ ((k : ℝ) / 2 - 1) =
      (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) := by
  have hz1 : 0 ≤ r - z := by linarith [hz.2]
  have hz2 : 0 ≤ z - -r := by linarith [hz.1]
  have hexp : (k : ℝ) / 2 - 1 = ((k : ℝ) - 2) / 2 := by ring
  rw [hexp, ← Real.mul_rpow hz1 hz2]
  congr 1
  ring

private lemma mul_sub_mul_sq_rpow_eq_pow_mul {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) :
    r * (r ^ 2 - (r * α) ^ 2) ^ (((k : ℝ) - 2) / 2) =
      r ^ (k - 1) * (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) := by
  have hsub : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hfac : r ^ 2 - (r * α) ^ 2 = r ^ 2 * (1 - α ^ 2) := by ring
  have hrpow : (r ^ 2) ^ (((k : ℝ) - 2) / 2) = r ^ ((k : ℝ) - 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have hrk : r * r ^ ((k : ℝ) - 2) = r ^ (k - 1) := by
    have hcast : 1 + ((k : ℝ) - 2) = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    calc
      r * r ^ ((k : ℝ) - 2) = r ^ (1 : ℝ) * r ^ ((k : ℝ) - 2) := by rw [Real.rpow_one]
      _ = r ^ (1 + ((k : ℝ) - 2)) := (Real.rpow_add hr 1 ((k : ℝ) - 2)).symm
      _ = r ^ (k - 1) := by rw [hcast, Real.rpow_natCast]
  rw [hfac, Real.mul_rpow (sq_nonneg r) hsub, hrpow, ← mul_assoc, hrk]

/-- Symmetric Beta integral of `(r^2 - z^2)^((k-2)/2)` on `(-r, r)` in Legendre-duplicated form
for `k ≥ 1` and `r > 0`:
`∫ z in Ioo (-r) r, (r ^ 2 - z ^ 2) ^ ((k - 2) / 2) = (2 * r) ^ (k - 1) * (Γ(k / 2)^2 / Γ(k))`.
-/
theorem integral_Ioo_sub_sq_rpow {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    (∫ z in Ioo (-r) r, (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) =
      (2 * r) ^ (k - 1) *
        (Real.Gamma ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) / Real.Gamma (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hα : 0 < (k : ℝ) / 2 := by linarith
  have hlt : -r < r := by linarith
  have hbeta := integral_sub_rpow_mul_sub_rpow hα hα hlt
  rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo] at hbeta
  have hcongr : (∫ z in Ioo (-r) r,
        (r - z) ^ ((k : ℝ) / 2 - 1) * (z - -r) ^ ((k : ℝ) / 2 - 1)) =
      ∫ z in Ioo (-r) r, (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hz ↦ sub_rpow_mul_sub_neg_rpow_eq hz
  rw [hcongr] at hbeta
  have hexp1 : (k : ℝ) / 2 + (k : ℝ) / 2 - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hexp2 : (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) := by ring
  have h2r : r - -r = 2 * r := by ring
  rw [h2r, hexp1, Real.rpow_natCast, hexp2] at hbeta
  exact hbeta

/-- Symmetric Beta integral of `(r^2 - z^2)^((k-2)/2)` on `(-r, r)` in Euler Beta ratio form for
`k ≥ 1` and `r > 0`:
`∫ z in Ioo (-r) r, (r^2 - z^2)^((k-2)/2) = r^(k-1) * (Γ(k/2) Γ(1/2) / Γ((k+1)/2))`. -/
theorem integral_Ioo_sub_sq_rpow_eq_mul_Gamma_div {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    (∫ z in Ioo (-r) r, (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) =
      r ^ (k - 1) *
        (Real.Gamma ((k : ℝ) / 2) * Real.Gamma (1 / 2 : ℝ) /
          Real.Gamma (((k : ℝ) + 1) / 2)) := by
  rw [integral_Ioo_sub_sq_rpow hk hr, Real.Gamma_one_half_eq]
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hdup := Real.Gamma_mul_Gamma_add_half ((k : ℝ) / 2)
  have he1 : (k : ℝ) / 2 + 1 / 2 = ((k : ℝ) + 1) / 2 := by ring
  have he2 : 2 * ((k : ℝ) / 2) = (k : ℝ) := by ring
  have he3 : 1 - (k : ℝ) = -(((k - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [he1, he2, he3, Real.rpow_neg two_pos.le, Real.rpow_natCast] at hdup
  have hγk : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hγk1 : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2pow : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have hrpow : r ^ (k - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [mul_pow]
  field_simp [hγk, hγk1, h2pow, hrpow]
  calc
    (2 : ℝ) ^ (k - 1) * Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((k : ℝ) + 1) / 2) =
        (Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((k : ℝ) + 1) / 2)) * (2 : ℝ) ^ (k - 1) := by ring
    _ = (Real.Gamma (k : ℝ) * ((2 : ℝ) ^ (k - 1))⁻¹ * √Real.pi) * (2 : ℝ) ^ (k - 1) := by
        rw [hdup]
    _ = Real.Gamma (k : ℝ) * √Real.pi := by field_simp [h2pow]

/-- For `k ≥ 1` and `r > 0`, the kernel `z ↦ (r^2 - z^2)^((k-2)/2)` is Lebesgue integrable on
`(-r, r)`. -/
theorem integrableOn_Ioo_sub_sq_rpow {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : ℝ ↦ (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) (Ioo (-r) r) volume := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hα : 0 < (k : ℝ) / 2 := by linarith
  refine (integrableOn_Ioo_sub_rpow_mul_sub_rpow hα hα (by linarith : -r < r)).congr_fun
    (fun _ hz ↦ sub_rpow_mul_sub_neg_rpow_eq hz) measurableSet_Ioo

/-- Radical algebraic identity on `(-r, r)`: for `k ≥ 1` and `s ∈ (-r, r)`,
`(r / √(r^2 - s^2)) * (√(r^2 - s^2)) ^ (k - 1) = (r^2 - s^2)^((k-2)/2) * r`. -/
theorem div_sqrt_mul_sqrt_pow_eq_rpow_mul_sub_one {k : ℕ} (hk : 1 ≤ k) {s r : ℝ}
    (hs : s ∈ Ioo (-r) r) :
    (r / Real.sqrt (r ^ 2 - s ^ 2)) * (Real.sqrt (r ^ 2 - s ^ 2)) ^ (k - 1) =
      (r ^ 2 - s ^ 2) ^ (((k : ℝ) - 2) / 2) * r := by
  have hsub : 0 < r ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsqrt : Real.sqrt (r ^ 2 - s ^ 2) = (r ^ 2 - s ^ 2) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow (r ^ 2 - s ^ 2)
  have hpow : (Real.sqrt (r ^ 2 - s ^ 2)) ^ (k - 1) =
      (r ^ 2 - s ^ 2) ^ (((k : ℝ) - 1) / 2) := by
    rw [hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul hsub.le]
    congr 1
    rw [Nat.cast_sub hk]
    ring
  rw [hpow, hsqrt, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hsub]
  have hexp : ((k : ℝ) - 1) / 2 - 1 / 2 = ((k : ℝ) - 2) / 2 := by ring
  rw [hexp, mul_comm]

/-- Rescaled radical algebraic identity on `(-1, 1)`: for `k ≥ 1`, `r > 0`, and `α ∈ (-1, 1)`,
`(r / √(r^2 - (r*α)^2)) * (√(r^2 - (r*α)^2)) ^ (k - 1) = r ^ (k - 1) * (1 - α^2)^((k-2)/2)`. -/
theorem div_sqrt_mul_sqrt_pow_mul_eq_pow_mul_rpow {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) :
    (r / Real.sqrt (r ^ 2 - (r * α) ^ 2)) * (Real.sqrt (r ^ 2 - (r * α) ^ 2)) ^ (k - 1) =
      r ^ (k - 1) * (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) := by
  have hs : r * α ∈ Ioo (-r) r := ⟨by nlinarith [hα.1], by nlinarith [hα.2]⟩
  rw [div_sqrt_mul_sqrt_pow_eq_rpow_mul_sub_one hk hs, mul_comm _ r]
  exact mul_sub_mul_sq_rpow_eq_pow_mul hk hr ⟨hα.1.le, hα.2.le⟩

/-- For `k ≥ 1`, `r > 0`, and any function `g : ℝ → ℝ` that is a.e. strongly measurable and
norm-bounded by `C` a.e. on `(-r, r)`, the weighted function `z ↦ (r^2 - z^2)^((k-2)/2) * g z` is
Lebesgue integrable on `(-r, r)`. -/
theorem integrableOn_Ioo_sub_sq_rpow_mul {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo (-r) r)))
    {C : ℝ} (hg_bound : ∀ᵐ z ∂volume.restrict (Ioo (-r) r), ‖g z‖ ≤ C) :
    IntegrableOn (fun z : ℝ ↦ (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g z)
      (Ioo (-r) r) volume := by
  refine Integrable.mono' ((integrableOn_Ioo_sub_sq_rpow hk hr).mul_const C) ?_ ?_
  · exact (((measurable_const.sub (measurable_id.pow_const 2)).pow_const
      _).aestronglyMeasurable).mul hg_meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_bound] with z hz hCz
    have hsub : 0 ≤ (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) :=
      Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsub]
    exact mul_le_mul_of_nonneg_left hCz hsub

/-- For `k ≥ 1`, `r > 0`, and continuous `g : ℝ → ℝ`, the rescaled weighted function
`z ↦ (r^2 - z^2)^((k-2)/2) * g (z / r)` is Lebesgue integrable on `(-r, r)`. -/
theorem integrableOn_Ioo_sub_sq_rpow_mul_div_of_continuous {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : 0 < r) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun z : ℝ ↦ (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r))
      (Ioo (-r) r) volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (hg.comp (continuous_id.div_const r)).continuousOn
  refine integrableOn_Ioo_sub_sq_rpow_mul (C := C) hk hr
    (hg.comp (continuous_id.div_const r)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact hC z ⟨hz.1.le, hz.2.le⟩

/-- Linear rescaling `z = r * α` for the weighted integral on `(-r, r)` (`k ≥ 1`, `r > 0`,
continuous `g : ℝ → ℝ`):
`∫ z in Ioo (-r) r, (r^2 - z^2)^((k-2)/2) * g (z/r) =`
`r ^ (k - 1) * ∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * g α`. -/
theorem integral_Ioo_sub_sq_rpow_mul_div {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z in Ioo (-r) r, (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r)) =
      r ^ (k - 1) * ∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * g α := by
  -- Step 1: Verify integrability on `(-1, 1)` and apply change of variables `z = r * α`.
  have hint1 : Integrable (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * g α)
      (volume.restrict (Ioo (-1) 1)) :=
    (integrableOn_Ioo_sub_sq_rpow_mul_div_of_continuous hk one_pos hg).congr_fun
      (fun α _ ↦ by simp) measurableSet_Ioo
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun z : ℝ ↦ (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r)) (a := -1) (b := 1) hr.ne'
  simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
  have hle1 : (-1 : ℝ) ≤ 1 := by norm_num
  have hler : -r ≤ r := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hler]
  have h1 : (∫ z in (-r)..r, (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r)) =
      r * ∫ α in (-1 : ℝ)..1,
        (r ^ 2 - (r * α) ^ 2) ^ (((k : ℝ) - 2) / 2) * g (r * α / r) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hpull := (ContinuousLinearMap.lsmul ℝ ℝ (r ^ (k - 1))).integral_comp_comm hint1
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hpull
  rw [h1, intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← hpull]
  -- Step 2: Factor `r * (r^2 - (r * α)^2)^((k-2)/2) = r^(k-1) * (1 - α^2)^((k-2)/2)` on `(-1, 1)`.
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
  rw [mul_div_cancel_left₀ α hr.ne', ← mul_assoc,
    mul_sub_mul_sq_rpow_eq_pow_mul hk hr ⟨hα.1.le, hα.2.le⟩, mul_assoc]

end UltrasphericalBetaAndRescaling

section AnnulusSliceFubini

open Filter Set

/-- Open region `Ω_ann = {(z, r) ∈ ℝ × ℝ | 1 / 2 < r ∧ r < 1 ∧ |z| < r}` for the spherical
annulus slice integral. -/
def annulusSliceSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 / 2 < p.2 ∧ p.2 < 1 ∧ |p.1| < p.2}

/-- Membership characterization for `PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma mem_annulusSliceSet_iff {p : ℝ × ℝ} :
    p ∈ annulusSliceSet ↔ 1 / 2 < p.2 ∧ p.2 < 1 ∧ |p.1| < p.2 := by
  rfl

/-- Constructor for membership in `PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma mem_annulusSliceSet_mk {z r : ℝ} (hr₁ : 1 / 2 < r) (hr₂ : r < 1) (hz : |z| < r) :
    (z, r) ∈ annulusSliceSet :=
  ⟨hr₁, hr₂, hz⟩

/-- Lower radial bound `1 / 2 < p.2` for `p ∈ PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma one_half_lt_snd_of_mem_annulusSliceSet {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) :
    1 / 2 < p.2 :=
  hp.1

/-- Upper radial bound `p.2 < 1` for `p ∈ PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma snd_lt_one_of_mem_annulusSliceSet {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) :
    p.2 < 1 :=
  hp.2.1

/-- Horizontal bound `|p.1| < p.2` for `p ∈ PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma abs_fst_lt_snd_of_mem_annulusSliceSet {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) :
    |p.1| < p.2 :=
  hp.2.2

/-- Strict positivity `0 < p.2` for `p ∈ PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma snd_pos_of_mem_annulusSliceSet {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) : 0 < p.2 := by
  linarith [hp.1]

/-- First coordinate bound `p.1 ∈ Ioo (-1) 1` for `p ∈ PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma fst_mem_Ioo_of_mem_annulusSliceSet {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) :
    p.1 ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (hp.2.2.trans hp.2.1)

/-- Second coordinate interval membership `p.2 ∈ Ioo (1 / 2) 1` for
`p ∈ PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma snd_mem_Ioo_of_mem_annulusSliceSet {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) :
    p.2 ∈ Ioo (1 / 2 : ℝ) 1 :=
  ⟨hp.1, hp.2.1⟩

/-- Normalized ratio `p.1 / p.2` lies in `Ioo (-1) 1` for
`p ∈ PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma fst_div_snd_mem_Ioo_of_mem_annulusSliceSet {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) :
    p.1 / p.2 ∈ Ioo (-1 : ℝ) 1 := by
  have hr : 0 < p.2 := snd_pos_of_mem_annulusSliceSet hp
  rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hr, div_lt_one hr]
  exact hp.2.2

/-- Exclusion from `PaperLib.MeasureTheory.annulusSliceSet` when `p.2 ∉ Ioo (1 / 2) 1`. -/
lemma notMem_annulusSliceSet_of_snd_notMem {p : ℝ × ℝ} (hr : p.2 ∉ Ioo (1 / 2 : ℝ) 1) :
    p ∉ annulusSliceSet :=
  fun hp ↦ hr (snd_mem_Ioo_of_mem_annulusSliceSet hp)

/-- The spherical annulus slice region `PaperLib.MeasureTheory.annulusSliceSet` is nonempty. -/
lemma annulusSliceSet_nonempty : annulusSliceSet.Nonempty :=
  ⟨(0, 3 / 4), by norm_num [mem_annulusSliceSet_iff]⟩

/-- `PaperLib.MeasureTheory.annulusSliceSet` is an open subset of `ℝ × ℝ`. -/
lemma isOpen_annulusSliceSet : IsOpen annulusSliceSet :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_fst.abs continuous_snd))

/-- `PaperLib.MeasureTheory.annulusSliceSet` is Borel measurable in `ℝ × ℝ`. -/
@[measurability]
lemma measurableSet_annulusSliceSet : MeasurableSet annulusSliceSet :=
  isOpen_annulusSliceSet.measurableSet

/-- `PaperLib.MeasureTheory.annulusSliceSet` is contained in `Ioo (-1) 1 ×ˢ Ioo (1 / 2) 1`. -/
lemma annulusSliceSet_subset_Ioo_prod_Ioo :
    annulusSliceSet ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) 1 :=
  fun _ hp ↦ ⟨fst_mem_Ioo_of_mem_annulusSliceSet hp, snd_mem_Ioo_of_mem_annulusSliceSet hp⟩

/-- Integrand `F_{k, g}` for the two-dimensional spherical annulus slice Fubini identity on
`ℝ × ℝ`. -/
noncomputable def annulusSliceIntegrand (k : ℕ) (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  annulusSliceSet.indicator (fun p ↦
    (p.2 ^ ((k : ℤ) - 1))⁻¹ * (p.2 ^ 2 - p.1 ^ 2) ^ (((k : ℝ) - 2) / 2) * g (p.1 / p.2)) p

/-- Pointwise evaluation of `PaperLib.MeasureTheory.annulusSliceIntegrand`. -/
lemma annulusSliceIntegrand_apply (k : ℕ) (g : ℝ → ℝ) (p : ℝ × ℝ) :
    annulusSliceIntegrand k g p = annulusSliceSet.indicator (fun p ↦
      (p.2 ^ ((k : ℤ) - 1))⁻¹ * (p.2 ^ 2 - p.1 ^ 2) ^ (((k : ℝ) - 2) / 2) * g (p.1 / p.2)) p := by
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.annulusSliceIntegrand` inside
`PaperLib.MeasureTheory.annulusSliceSet`. -/
lemma annulusSliceIntegrand_of_mem (k : ℕ) (g : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ annulusSliceSet) :
    annulusSliceIntegrand k g p =
      (p.2 ^ ((k : ℤ) - 1))⁻¹ * (p.2 ^ 2 - p.1 ^ 2) ^ (((k : ℝ) - 2) / 2) * g (p.1 / p.2) := by
  rw [annulusSliceIntegrand_apply, indicator_of_mem hp]

/-- Vanishing of `PaperLib.MeasureTheory.annulusSliceIntegrand` outside
`PaperLib.MeasureTheory.annulusSliceSet`. -/
@[simp]
lemma annulusSliceIntegrand_of_notMem (k : ℕ) (g : ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∉ annulusSliceSet) :
    annulusSliceIntegrand k g p = 0 := by
  rw [annulusSliceIntegrand_apply, indicator_of_notMem hp]

/-- Horizontal slice representation of `PaperLib.MeasureTheory.annulusSliceIntegrand` for
`r ∈ Ioo (1 / 2) 1`. -/
lemma annulusSliceIntegrand_snd_slice (k : ℕ) (g : ℝ → ℝ) {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1) :
    (fun z : ℝ ↦ annulusSliceIntegrand k g (z, r)) = (Ioo (-r) r).indicator fun z ↦
      (r ^ ((k : ℤ) - 1))⁻¹ * ((r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r)) := by
  ext z
  by_cases hz : z ∈ Ioo (-r) r
  · have hp : (z, r) ∈ annulusSliceSet := ⟨hr.1, hr.2, abs_lt.mpr hz⟩
    rw [annulusSliceIntegrand_of_mem k g hp, indicator_of_mem hz, mul_assoc]
  · have hp : (z, r) ∉ annulusSliceSet := fun h ↦ hz (abs_lt.mp h.2.2)
    rw [annulusSliceIntegrand_of_notMem k g hp, indicator_of_notMem hz]

/-- Horizontal slices of `PaperLib.MeasureTheory.annulusSliceIntegrand` vanish identically outside
`Ioo (1 / 2) 1`. -/
lemma annulusSliceIntegrand_snd_slice_eq_zero_of_notMem (k : ℕ) (g : ℝ → ℝ) {r : ℝ}
    (hr : r ∉ Ioo (1 / 2 : ℝ) 1) :
    (fun z : ℝ ↦ annulusSliceIntegrand k g (z, r)) = 0 :=
  funext fun _ ↦ annulusSliceIntegrand_of_notMem k g (notMem_annulusSliceSet_of_snd_notMem hr)

/-- Borel measurability of `PaperLib.MeasureTheory.annulusSliceIntegrand` when `g` is measurable.
-/
@[fun_prop]
lemma measurable_annulusSliceIntegrand (k : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (annulusSliceIntegrand k g) := by
  have hfun : annulusSliceIntegrand k g = annulusSliceSet.indicator (fun p ↦
      (p.2 ^ ((k : ℤ) - 1))⁻¹ * (p.2 ^ 2 - p.1 ^ 2) ^ (((k : ℝ) - 2) / 2) * g (p.1 / p.2)) := by
    ext p
    exact annulusSliceIntegrand_apply k g p
  rw [hfun]
  refine Measurable.indicator (((?_: Measurable fun p : ℝ × ℝ ↦ (p.2 ^ ((k : ℤ) - 1))⁻¹).mul
    ?_).mul (hg.comp (measurable_fst.div measurable_snd))) measurableSet_annulusSliceSet
  · rcases k with _ | k
    · simp only [CharP.cast_eq_zero, zero_sub, zpow_neg_one, inv_inv]
      exact measurable_snd
    · have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      simp only [hk, zpow_natCast]
      exact (measurable_snd.pow_const k).inv
  · exact ((measurable_snd.pow_const 2).sub (measurable_fst.pow_const 2)).pow_const _

/-- Pointwise norm identity `‖F_{k, g}(p)‖ = F_{k, |g|}(p)` for
`PaperLib.MeasureTheory.annulusSliceIntegrand`. -/
lemma norm_annulusSliceIntegrand_eq (k : ℕ) (g : ℝ → ℝ) (p : ℝ × ℝ) :
    ‖annulusSliceIntegrand k g p‖ = annulusSliceIntegrand k (fun α ↦ |g α|) p := by
  by_cases hp : p ∈ annulusSliceSet
  · have hr0 : 0 < p.2 := snd_pos_of_mem_annulusSliceSet hp
    have hsub : 0 ≤ (p.2 ^ 2 - p.1 ^ 2) ^ (((k : ℝ) - 2) / 2) :=
      Real.rpow_nonneg (by nlinarith [abs_lt.mp hp.2.2]) _
    have hrk : 0 ≤ (p.2 ^ ((k : ℤ) - 1))⁻¹ := by positivity
    rw [annulusSliceIntegrand_of_mem k g hp, annulusSliceIntegrand_of_mem k (fun α ↦ |g α|) hp,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrk, abs_of_nonneg hsub]
  · simp [hp]

/-- Nonnegativity of `PaperLib.MeasureTheory.annulusSliceIntegrand` when `g ≥ 0` on `(-1, 1)`. -/
lemma annulusSliceIntegrand_nonneg (k : ℕ) {g : ℝ → ℝ}
    (hg : ∀ α ∈ Ioo (-1 : ℝ) 1, 0 ≤ g α) (p : ℝ × ℝ) :
    0 ≤ annulusSliceIntegrand k g p := by
  by_cases hp : p ∈ annulusSliceSet
  · have hr0 : 0 < p.2 := snd_pos_of_mem_annulusSliceSet hp
    have hsub : 0 ≤ (p.2 ^ 2 - p.1 ^ 2) ^ (((k : ℝ) - 2) / 2) :=
      Real.rpow_nonneg (by nlinarith [abs_lt.mp hp.2.2]) _
    have hrk : 0 ≤ (p.2 ^ ((k : ℤ) - 1))⁻¹ := by positivity
    have hg0 : 0 ≤ g (p.1 / p.2) := hg _ (fst_div_snd_mem_Ioo_of_mem_annulusSliceSet hp)
    rw [annulusSliceIntegrand_of_mem k g hp]
    positivity
  · simp [hp]

/-- For `k ≥ 1`, continuous `g : ℝ → ℝ`, and `r : ℝ`, the horizontal slice integral
`∫ z, annulusSliceIntegrand k g (z, r)` equals
`1_{Ioo (1/2) 1}(r) * ∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * g α`. -/
theorem integral_annulusSliceIntegrand_fst {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    (∫ z : ℝ, annulusSliceIntegrand k g (z, r)) =
      (Ioo (1 / 2 : ℝ) 1).indicator
        (fun _ ↦ ∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * g α) r := by
  by_cases hr : r ∈ Ioo (1 / 2 : ℝ) 1
  · have hr0 : 0 < r := by linarith [hr.1]
    have hk_sub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [indicator_of_mem hr, annulusSliceIntegrand_snd_slice k g hr, hk_sub, zpow_natCast,
      integral_indicator measurableSet_Ioo, integral_const_mul,
      integral_Ioo_sub_sq_rpow_mul_div hk hr0 hg, inv_mul_cancel_left₀ (pow_ne_zero _ hr0.ne')]
  · rw [indicator_of_notMem hr, annulusSliceIntegrand_snd_slice_eq_zero_of_notMem k g hr]
    exact integral_zero _ _

/-- For `k ≥ 1` and continuous `g : ℝ → ℝ`, `PaperLib.MeasureTheory.annulusSliceIntegrand k g`
is integrable on `ℝ × ℝ` with respect to product Lebesgue measure. -/
theorem integrable_annulusSliceIntegrand {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (annulusSliceIntegrand k g) (volume.prod volume) := by
  -- Step 1: Verify measurability and horizontal slice integrability at every `r : ℝ`.
  have hF_meas := measurable_annulusSliceIntegrand k hg.measurable
  rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun r ↦ ?_, ?_⟩
  · by_cases hr : r ∈ Ioo (1 / 2 : ℝ) 1
    · rw [annulusSliceIntegrand_snd_slice k g hr, integrable_indicator_iff measurableSet_Ioo]
      exact (integrableOn_Ioo_sub_sq_rpow_mul_div_of_continuous hk
        (by linarith [hr.1]) hg).const_mul _
    · rw [annulusSliceIntegrand_snd_slice_eq_zero_of_notMem k g hr]
      exact integrable_zero _ _ _
  -- Step 2: Integrate the norm slice via `F_{k, |g|}` and check integrability over `(1/2, 1)`.
  · simp_rw [norm_annulusSliceIntegrand_eq, integral_annulusSliceIntegrand_fst hk hg.abs]
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)

/-- Two-dimensional Fubini and rescaling identity for the spherical annulus slice integral in
whole-line indicator form (`k ≥ 1`, continuous `g : ℝ → ℝ`):
`∫ z, ∫ r in Ioi |z|, 1_{Ioo (1/2) 1}(r) * r^(-(k-1)) * (r^2 - z^2)^((k-2)/2) * g (z/r) =`
`(1 / 2) * ∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * g α`. -/
theorem integral_integral_Ioi_abs_annulus_sub_sq_rpow {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z : ℝ, ∫ r in Ioi |z|,
      (Ioo (1 / 2 : ℝ) 1).indicator
        (fun r ↦ (r ^ (k - 1))⁻¹ * (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r)) r) =
      (1 / 2 : ℝ) * ∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * g α := by
  -- Step 1: Identify each inner `Ioi |z|` integral with the vertical slice of `F_{k, g}`.
  have hk_sub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hF_z : ∀ z : ℝ,
      (∫ r in Ioi |z|,
        (Ioo (1 / 2 : ℝ) 1).indicator
          (fun r ↦ (r ^ (k - 1))⁻¹ * (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r)) r) =
        ∫ r : ℝ, annulusSliceIntegrand k g (z, r) := by
    intro z
    rw [← integral_indicator measurableSet_Ioi]
    congr 1 with r
    by_cases hr1 : r ∈ Ioi |z|
    · by_cases hr2 : r ∈ Ioo (1 / 2 : ℝ) 1
      · have hp : (z, r) ∈ annulusSliceSet := ⟨hr2.1, hr2.2, hr1⟩
        simp only [annulusSliceIntegrand_of_mem k g hp, hk_sub, zpow_natCast, indicator_of_mem hr1,
          indicator_of_mem hr2]
      · have hp : (z, r) ∉ annulusSliceSet := fun h ↦ hr2 ⟨h.1, h.2.1⟩
        simp only [annulusSliceIntegrand_of_notMem k g hp, indicator_of_mem hr1,
          indicator_of_notMem hr2]
    · have hp : (z, r) ∉ annulusSliceSet := fun h ↦ hr1 h.2.2
      simp only [annulusSliceIntegrand_of_notMem k g hp, indicator_of_notMem hr1]
  -- Step 2: Apply Fubini's theorem and integrate the constant horizontal slice over `(1/2, 1)`.
  have hF_int := integrable_annulusSliceIntegrand hk hg
  simp_rw [hF_z]
  rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  simp_rw [integral_annulusSliceIntegrand_fst hk hg]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  ring

/-- Explicit bounded-domain spherical annulus slice Fubini identity on `z ∈ (-1, 1)` and
`r ∈ (max |z| (1/2), 1)` (`k ≥ 1`, continuous `g : ℝ → ℝ`):
`∫ z in Ioo (-1) 1, ∫ r in Ioo (max |z| (1/2)) 1, r^(-(k-1)) * (r^2 - z^2)^((k-2)/2) * g (z/r) =`
`(1 / 2) * ∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * g α`. -/
theorem integral_Ioo_integral_Ioo_max_annulus_sub_sq_rpow {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z in Ioo (-1 : ℝ) 1, ∫ r in Ioo (max |z| (1 / 2)) 1,
      (r ^ (k - 1))⁻¹ * (r ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * g (z / r)) =
      (1 / 2 : ℝ) * ∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * g α := by
  rw [← integral_integral_Ioi_abs_annulus_sub_sq_rpow hk hg, ← integral_indicator measurableSet_Ioo]
  congr 1 with z
  have hinter : Ioi |z| ∩ Ioo (1 / 2 : ℝ) 1 = Ioo (max |z| (1 / 2)) 1 := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo, max_lt_iff]
    tauto
  rw [setIntegral_indicator measurableSet_Ioo, hinter]
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    have hge : 1 ≤ |z| := le_of_not_gt (hz ∘ abs_lt.mp)
    have hemp : Ioo (max |z| (1 / 2)) 1 = ∅ :=
      Ioo_eq_empty (not_lt.mpr (hge.trans (le_max_left _ _)))
    rw [hemp, setIntegral_empty]

end AnnulusSliceFubini

section UltrasphericalUniquenessAndFolding

open Filter Set

/-- For `k ≥ 1` and continuous `g : ℝ → ℝ`, the weighted function
`α ↦ (1 - α^2)^((k-2)/2) * g α` is interval-integrable on `[-1, 1]`. -/
theorem intervalIntegrable_one_sub_sq_rpow_mul {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * g α) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  simpa using integrableOn_Ioo_sub_sq_rpow_mul_div_of_continuous hk one_pos hg

/-- Vanishing-integral uniqueness on `[-1, 1]` for the Ultraspherical weight `(1 - α^2)^((k-2)/2)`
(`k ≥ 1`): if `Φ : ℝ → ℝ` is continuous and `∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * (Φ α - C)^2 = 0`,
then `Φ α = C` for all `α ∈ [-1, 1]`. -/
theorem eqOn_Icc_of_integral_one_sub_sq_rpow_mul_sq_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {C : ℝ}
    (h0 : (∫ α in (-1 : ℝ)..1,
      (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (Φ α - C) ^ 2) = 0) :
    ∀ α ∈ Icc (-1 : ℝ) 1, Φ α = C := by
  -- Step 1: Deduce a.e. vanishing of the nonnegative integrable integrand on `(-1, 1)`.
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hint_ioo : IntegrableOn
      (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (Φ α - C) ^ 2) (Ioo (-1) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp
      (intervalIntegrable_one_sub_sq_rpow_mul hk ((hΦ.sub continuous_const).pow 2))
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at h0
  have hae : ∀ᵐ α ∂volume.restrict (Ioo (-1 : ℝ) 1),
      (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (Φ α - C) ^ 2 = 0 := by
    refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ hint_ioo).mp h0
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    have hsub : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    positivity
  -- Step 2: Upgrade a.e. vanishing to pointwise vanishing on the open interval `(-1, 1)`.
  have hcont_ioo : ContinuousOn
      (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (Φ α - C) ^ 2) (Ioo (-1 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ((hΦ.sub continuous_const).pow 2).continuousOn
    refine (continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun α hα ↦ Or.inl ?_
    have hsub : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    exact hsub.ne'
  have h_zero : EqOn (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (Φ α - C) ^ 2)
      0 (Ioo (-1 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont_ioo continuousOn_const
  -- Step 3: Cancel the strictly positive weight on `(-1, 1)` and extend to `[-1, 1]`.
  have h_ioo : EqOn Φ (fun _ ↦ C) (Ioo (-1 : ℝ) 1) := fun α hα ↦ by
    have hf0 : (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (Φ α - C) ^ 2 = 0 := h_zero hα
    have hsub : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    have hrpow : (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hsub _).ne'
    have hsq : (Φ α - C) ^ 2 = 0 := (mul_eq_zero.mp hf0).resolve_left hrpow
    linarith [sq_eq_zero_iff.mp hsq]
  have h_clos : EqOn Φ (fun _ ↦ C) (closure (Ioo (-1 : ℝ) 1)) :=
    h_ioo.of_subset_closure hΦ.continuousOn continuousOn_const subset_closure Subset.rfl
  rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at h_clos

/-- Integrability of the shifted-exponent square integrand `α ↦ (1 - α^2)^(k/2) * (L α - R)^2`
on `(-1, 1)` when `L : ℝ → ℝ` is continuous. -/
theorem integrableOn_Ioo_one_sub_sq_rpow_mul_sq_sub (k : ℕ)
    {L : ℝ → ℝ} (hL : Continuous L) (R : ℝ) :
    IntegrableOn
      (fun α : ℝ ↦ (1 - α ^ 2) ^ ((k : ℝ) / 2) * (L α - R) ^ 2) (Ioo (-1) 1) volume := by
  have hcont : Continuous (fun α : ℝ ↦ (1 - α ^ 2) ^ ((k : ℝ) / 2) * (L α - R) ^ 2) :=
    ((continuous_const.sub (continuous_id.pow 2)).rpow_const
      fun _ ↦ Or.inr (by positivity)).mul ((hL.sub continuous_const).pow 2)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
    (hcont.intervalIntegrable (-1) 1)

/-- Let `k ≥ 1`, let `L : ℝ → ℝ` be continuous, and let `R : ℝ`. If
`∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * ψ α * L α = R * ∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * ψ α`
for every continuous `ψ : ℝ → ℝ`, then `∫ α in Ioo (-1) 1, (1 - α^2)^(k/2) * (L α - R)^2 = 0`. -/
theorem integral_Ioo_one_sub_sq_rpow_mul_sq_sub_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {L : ℝ → ℝ} (hL : Continuous L) {R : ℝ}
    (h_int : ∀ ψ : ℝ → ℝ, Continuous ψ →
      (∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α * L α) =
        R * ∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α) :
    (∫ α in Ioo (-1 : ℝ) 1, (1 - α ^ 2) ^ ((k : ℝ) / 2) * (L α - R) ^ 2) = 0 := by
  -- Step 1: Test against `ψ α = (1 - α^2) * (L α - R)` and rewrite the shifted-exponent integrand.
  let ψ : ℝ → ℝ := fun α ↦ (1 - α ^ 2) * (L α - R)
  have hψ : Continuous ψ :=
    (continuous_const.sub (continuous_id.pow 2)).mul (hL.sub continuous_const)
  have hf_eq : ∀ α ∈ Ioo (-1 : ℝ) 1,
      (1 - α ^ 2) ^ ((k : ℝ) / 2) * (L α - R) ^ 2 =
        (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α * L α -
          R * ((1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α) := by
    intro α hα
    have hsub : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    have hrpow : (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (1 - α ^ 2) =
        (1 - α ^ 2) ^ ((k : ℝ) / 2) := by
      have hexp : ((k : ℝ) - 2) / 2 + 1 = (k : ℝ) / 2 := by ring
      rw [← Real.rpow_add_one hsub.ne', hexp]
    dsimp only [ψ]
    calc
      (1 - α ^ 2) ^ ((k : ℝ) / 2) * (L α - R) ^ 2 =
          ((1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (1 - α ^ 2)) * (L α - R) ^ 2 := by rw [hrpow]
      _ = (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ((1 - α ^ 2) * (L α - R)) * L α -
            R * ((1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ((1 - α ^ 2) * (L α - R))) := by ring
  -- Step 2: Split the difference of integrable functions and apply the pairing hypothesis.
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hint1 : IntegrableOn
      (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α * L α) (Ioo (-1) 1) volume := by
    simpa [mul_assoc] using
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp
        (intervalIntegrable_one_sub_sq_rpow_mul hk (hψ.mul hL))
  have hint2 : IntegrableOn
      (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α) (Ioo (-1) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp
      (intervalIntegrable_one_sub_sq_rpow_mul hk hψ)
  rw [setIntegral_congr_fun measurableSet_Ioo hf_eq, integral_sub hint1 (hint2.const_mul R),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle,
    h_int ψ hψ, sub_self]

/-- Pointwise uniqueness on `[-1, 1]` from pairing against all continuous test functions with the
Ultraspherical weight `(1 - α^2)^((k-2)/2)` (`k ≥ 1`): if `L : ℝ → ℝ` is continuous and
`∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * ψ α * L α = R * ∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * ψ α`
for every continuous `ψ : ℝ → ℝ`, then `L α = R` for all `α ∈ [-1, 1]`. -/
theorem eqOn_Icc_of_integral_one_sub_sq_rpow_mul_eq {k : ℕ} (hk : 1 ≤ k)
    {L : ℝ → ℝ} (hL : Continuous L) {R : ℝ}
    (h_int : ∀ ψ : ℝ → ℝ, Continuous ψ →
      (∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α * L α) =
        R * ∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * ψ α) :
    ∀ α ∈ Icc (-1 : ℝ) 1, L α = R := by
  refine eqOn_Icc_of_integral_one_sub_sq_rpow_mul_sq_eq_zero hk hL ?_
  have hg : Continuous (fun α : ℝ ↦ L α - R) := hL.sub continuous_const
  have hint1 : IntervalIntegrable
      (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (L α - R) * L α) volume (-1) 1 := by
    simpa [mul_assoc] using intervalIntegrable_one_sub_sq_rpow_mul hk (hg.mul hL)
  have hint2 : IntervalIntegrable
      (fun α : ℝ ↦ R * ((1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (L α - R))) volume (-1) 1 :=
    (intervalIntegrable_one_sub_sq_rpow_mul hk hg).const_mul R
  have hcongr : (fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (L α - R) ^ 2) =
      fun α : ℝ ↦ (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (L α - R) * L α -
        R * ((1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * (L α - R)) := by
    ext α
    ring
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    h_int (fun α ↦ L α - R) hg, sub_self]

section EvenFolding

open scoped Pointwise

/-- For `k ≥ 1`, `q ≥ 0`, and any continuous even function `h : ℝ → ℝ`,
`∫ z in Ioo (-q) q, h z * (q^2 - z^2)^((k-2)/2) = 2 * ∫ τ in 0..q, h τ * (q^2 - τ^2)^((k-2)/2)`.
-/
theorem integral_Ioo_mul_sub_sq_rpow_even {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q)
    {h : ℝ → ℝ} (hh : Continuous h) (heven : Function.Even h) :
    (∫ z in Ioo (-q) q, h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) =
      2 * ∫ τ in (0 : ℝ)..q, h τ * (q ^ 2 - τ ^ 2) ^ (((k : ℝ) - 2) / 2) := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp
  -- Step 1: Establish integrability on `(-q, q)` and restrict to `(0, q)` and `(-q, 0)`.
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -q) (b := q)).exists_bound_of_continuousOn hh.continuousOn
  have hint_all : IntegrableOn
      (fun z ↦ h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) (Ioo (-q) q) volume := by
    have h1 := integrableOn_Ioo_sub_sq_rpow_mul (C := C) hk hq_pos hh.aestronglyMeasurable ?_
    · exact h1.congr_fun (fun z _ ↦ mul_comm _ _) measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hC z ⟨hz.1.le, hz.2.le⟩
  have hint : IntegrableOn
      (fun z ↦ h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) (Ioo 0 q) volume :=
    hint_all.mono_set (Ioo_subset_Ioo_left (by linarith))
  have hpre : -Ioo (0 : ℝ) q = Ioo (-q) 0 := by simp [neg_zero]
  have hf_even : (fun z ↦ h (-z) * (q ^ 2 - (-z) ^ 2) ^ (((k : ℝ) - 2) / 2)) =
      fun z ↦ h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) := by
    ext z
    rw [heven z, neg_sq]
  -- Step 2: Split `[-q, q]` at `0` and fold the negative half by reflection invariance.
  have hint_neg : IntervalIntegrable
      (fun z ↦ h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) volume (-q) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    have h1 := hint.comp_neg (μ := volume)
    rwa [hpre, hf_even] at h1
  have hint_pos : IntervalIntegrable
      (fun z ↦ h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) volume 0 q :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hq_pos.le).mpr hint
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -q ≤ q),
    ← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun z ↦ h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2)) (a := 0) (b := q)
  simp only [neg_zero, hf_even] at hcomp
  rw [← hcomp]
  ring

/-- For `k ≥ 1`, `q ≥ 0`, and any continuous even function `h : ℝ → ℝ`,
`q^k * ∫ α in (-1)..1, (1 - α^2)^((k-2)/2) * h (q*α) =`
`2 * q * ∫ τ in 0..q, h τ * (q^2 - τ^2)^((k-2)/2)`. -/
theorem mul_pow_integral_one_sub_sq_rpow_even {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q)
    {h : ℝ → ℝ} (hh : Continuous h) (heven : Function.Even h) :
    q ^ k * (∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((k : ℝ) - 2) / 2) * h (q * α)) =
      2 * q * ∫ τ in (0 : ℝ)..q, h τ * (q ^ 2 - τ ^ 2) ^ (((k : ℝ) - 2) / 2) := by
  rcases eq_or_lt_of_le hq with rfl | hq0
  · have hk0 : k ≠ 0 := by omega
    simp [zero_pow hk0]
  · have hqk : q ^ k = q * q ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [hqk, mul_assoc]
    have hhq : Continuous (fun α : ℝ ↦ h (q * α)) := hh.comp (continuous_const.mul continuous_id)
    have hdiv := (integral_Ioo_sub_sq_rpow_mul_div hk hq0 hhq).symm
    have hcongr_div : (∫ z in Ioo (-q) q,
          (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) * h (q * (z / q))) =
        ∫ z in Ioo (-q) q, h z * (q ^ 2 - z ^ 2) ^ (((k : ℝ) - 2) / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
      rw [mul_div_cancel₀ z hq0.ne', mul_comm]
    rw [hcongr_div] at hdiv
    rw [hdiv, integral_Ioo_mul_sub_sq_rpow_even hk hq hh heven]
    ring

end EvenFolding

/-- At parameter `k = 1`, `PaperLib.MeasureTheory.annulusSliceIntegrand 1 g p` coincides with
the indicator over `PaperLib.MeasureTheory.annulusSliceSet` of
`p ↦ MeasureTheory.abelBetaKernel p.2 p.1 * g (p.1 / p.2)`. -/
theorem annulusSliceIntegrand_one (g : ℝ → ℝ) (p : ℝ × ℝ) :
    annulusSliceIntegrand 1 g p =
      annulusSliceSet.indicator (fun p ↦ abelBetaKernel p.2 p.1 * g (p.1 / p.2)) p := by
  rw [annulusSliceIntegrand_apply]
  congr 1 with q
  rw [abelBetaKernel_apply]
  norm_num

/-- At `k = 1`, the Ultraspherical weight integral `∫ z in Ioo (-r) r, (r^2 - z^2)^((1-2)/2)`
coincides with `∫ z in Ioo (-r) r, MeasureTheory.abelBetaKernel r z`. -/
theorem integral_Ioo_sub_sq_rpow_one_eq_integral_abelBetaKernel (r : ℝ) :
    (∫ z in Ioo (-r) r, (r ^ 2 - z ^ 2) ^ (((1 : ℝ) - 2) / 2)) =
      ∫ z in Ioo (-r) r, abelBetaKernel r z := by
  congr 1 with z
  rw [abelBetaKernel_apply]
  norm_num

/-- At `k = 1` and `r > 0`, the symmetric Ultraspherical weight integral on `(-r, r)` evaluates to
`π`, matching `MeasureTheory.integral_Ioo_symm_abelBetaKernel`. -/
theorem integral_Ioo_sub_sq_rpow_one_eq_pi {r : ℝ} (hr : 0 < r) :
    (∫ z in Ioo (-r) r, (r ^ 2 - z ^ 2) ^ (((1 : ℝ) - 2) / 2)) = Real.pi := by
  rw [integral_Ioo_sub_sq_rpow_one_eq_integral_abelBetaKernel, integral_Ioo_symm_abelBetaKernel hr]

/-- At `k = 1`, for any function `g : ℝ → ℝ`, the Ultraspherical pairing integral
`∫ α in (-1)..1, (1 - α^2)^((1-2)/2) * g α` equals
`∫ α in (-1)..1, MeasureTheory.abelBetaKernel 1 α * g α`. -/
theorem integral_one_sub_sq_rpow_one_mul_eq_integral_abelBetaKernel (g : ℝ → ℝ) :
    (∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((1 : ℝ) - 2) / 2) * g α) =
      ∫ α in (-1 : ℝ)..1, abelBetaKernel 1 α * g α := by
  congr 1 with α
  rw [abelBetaKernel_apply]
  norm_num

/-- For any function `g : ℝ → ℝ` continuous on `[-1, 1]`, the Abel–Beta weighted function
`α ↦ MeasureTheory.abelBetaKernel 1 α * g α` is interval-integrable on `[-1, 1]`. -/
theorem intervalIntegrable_abelBetaKernel_one_mul {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    IntervalIntegrable (fun α ↦ abelBetaKernel 1 α * g α) volume (-1) 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  refine (integrableOn_Ioo_sub_sq_rpow_mul (C := C) (k := 1) le_rfl one_pos
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_).congr_fun
    (fun α _ ↦ by rw [abelBetaKernel_apply]; norm_num) measurableSet_Ioo
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
  exact hC α ⟨hα.1.le, hα.2.le⟩

end UltrasphericalUniquenessAndFolding

section SanityExamples

-- Non-vacuity and boundary exclusion sanity examples for `annulusSliceSet` and
-- `annulusSliceIntegrand`.
example : ((0, 3 / 4) : ℝ × ℝ) ∈ annulusSliceSet :=
  mem_annulusSliceSet_mk (by norm_num) (by norm_num) (by norm_num)

example : ((1 / 2, 1 / 2) : ℝ × ℝ) ∉ annulusSliceSet :=
  fun hp ↦ lt_irrefl (1 / 2 : ℝ) (one_half_lt_snd_of_mem_annulusSliceSet hp)

example : ((0, 1) : ℝ × ℝ) ∉ annulusSliceSet :=
  fun hp ↦ lt_irrefl (1 : ℝ) (snd_lt_one_of_mem_annulusSliceSet hp)

example : annulusSliceIntegrand 2 (fun α ↦ α ^ 2 + 1) (0, 3 / 4) ≠ 0 := by
  have hp : ((0, 3 / 4) : ℝ × ℝ) ∈ annulusSliceSet :=
    mem_annulusSliceSet_mk (by norm_num) (by norm_num) (by norm_num)
  rw [annulusSliceIntegrand_of_mem 2 _ hp]
  norm_num

example : annulusSliceIntegrand 2 (fun α ↦ α ^ 2 + 1) (1, 3 / 4) = 0 :=
  annulusSliceIntegrand_of_notMem 2 _ (fun hp ↦ by
    have hlt := abs_fst_lt_snd_of_mem_annulusSliceSet hp
    norm_num at hlt)

-- Non-vacuity check for `eqOn_Icc_of_integral_one_sub_sq_rpow_mul_eq` and
-- `mul_pow_integral_one_sub_sq_rpow_even` on a concrete constant/even function.
example : ∀ α ∈ Icc (-1 : ℝ) 1, (fun _ : ℝ ↦ (3 : ℝ)) α = 3 :=
  eqOn_Icc_of_integral_one_sub_sq_rpow_mul_eq (k := 2) (by norm_num) continuous_const fun _ _ ↦ by
    simp only [mul_comm _ (3 : ℝ), ← intervalIntegral.integral_const_mul]

example :
    (1 : ℝ) ^ 2 * (∫ α in (-1 : ℝ)..1, (1 - α ^ 2) ^ (((2 : ℝ) - 2) / 2) * (1 * α) ^ 2) =
      2 * 1 * ∫ τ in (0 : ℝ)..1, τ ^ 2 * (1 ^ 2 - τ ^ 2) ^ (((2 : ℝ) - 2) / 2) :=
  mul_pow_integral_one_sub_sq_rpow_even (k := 2) (by norm_num) zero_le_one (continuous_pow 2)
    fun x ↦ by simp

end SanityExamples

end PaperLib.MeasureTheory
