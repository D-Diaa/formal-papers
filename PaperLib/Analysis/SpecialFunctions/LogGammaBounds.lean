/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Logarithmic Gamma Integral and Elementary Upper Bounds for `Γ(q + 1)`

This module establishes the Lebesgue evaluation of the logarithmic power integral
`∫⁻ s in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (Real.log (t / s) ^ q)` as
`ENNReal.ofReal (t * Real.Gamma (q + 1))` for `0 < t` and `0 < q`, together with the elementary
upper bounds `Real.Gamma (q + 1) ≤ 2 * (2 * q) ^ q` (`0 < q`) and
`Real.Gamma (q + 1) ^ (1 / q) ≤ 4 * q` (`1 ≤ q`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Real.lintegral_rpow_log_div_eq_mul_gamma`: logarithmic Gamma integral
  `∫⁻ s in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (Real.log (t / s) ^ q) =`
  `ENNReal.ofReal (t * Real.Gamma (q + 1))` for `0 < t` and `0 < q`.
* `PaperLib.Real.gamma_add_one_le_two_mul_pow`: elementary upper bound
  `Real.Gamma (q + 1) ≤ 2 * (2 * q) ^ q` for `0 < q`.
* `PaperLib.Real.gamma_add_one_rpow_inv_le`: root-normalized upper bound
  `Real.Gamma (q + 1) ^ (1 / q) ≤ 4 * q` for `1 ≤ q`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Real

/-- **Logarithmic Gamma integral:** for `0 < t` and `0 < q`,
`∫⁻ s in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (Real.log (t / s) ^ q)` equals
`ENNReal.ofReal (t * Real.Gamma (q + 1))`. -/
theorem lintegral_rpow_log_div_eq_mul_gamma {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (Real.log (t / s) ^ q) =
      ENNReal.ofReal (t * Real.Gamma (q + 1)) := by
  set φ : ℝ → ℝ := fun u ↦ t * Real.exp (-u)
  have himg : φ '' Ioi 0 = Ioo 0 t := by
    ext s
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨mul_pos ht (Real.exp_pos _), mul_lt_of_lt_one_right ht ?_⟩
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu)
    · rintro ⟨hs0, hst⟩
      refine ⟨Real.log (t / s), Real.log_pos ((one_lt_div hs0).2 hst), ?_⟩
      rw [Real.exp_neg, Real.exp_log (div_pos ht hs0), inv_div, mul_div_cancel₀ _ ht.ne']
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-t * Real.exp (-u)) (Ioi 0) u := by
    intro u _
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa [φ, neg_mul] using (h.const_mul t).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := by
    intro u₁ _ u₂ _ h
    have h' := mul_left_cancel₀ ht.ne' h
    exact neg_inj.1 (Real.exp_injective h')
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun s ↦ ENNReal.ofReal (Real.log (t / s) ^ q))
  rw [himg] at hchange
  have hcongr : ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal |(-t * Real.exp (-u))| * ENNReal.ofReal (Real.log (t / φ u) ^ q) =
      ENNReal.ofReal t * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ q) := by
    have hrhs : ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal |(-t * Real.exp (-u))| * ENNReal.ofReal (Real.log (t / φ u) ^ q) =
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-u) * u ^ q) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u (_ : 0 < u) ↦ ?_
      have habs : |(-t * Real.exp (-u))| = t * Real.exp (-u) := by
        rw [neg_mul, abs_neg, abs_of_pos (mul_pos ht (Real.exp_pos _))]
      have hlog : Real.log (t / φ u) = u := by
        simp only [φ]
        rw [div_mul_eq_div_div, div_self ht.ne', one_div, Real.exp_neg, inv_inv, Real.log_exp]
      rw [habs, hlog, ← ENNReal.ofReal_mul (mul_pos ht (Real.exp_pos _)).le,
        ← ENNReal.ofReal_mul ht.le, mul_assoc]
    rw [hrhs, lintegral_const_mul _ (by fun_prop)]
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ q) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (by linarith : 0 < q + 1)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u : ℝ ↦ Real.exp (-u) * u ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le q)
  rw [hchange, hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← ENNReal.ofReal_mul ht.le, Real.Gamma_eq_integral (by linarith : 0 < q + 1),
    add_sub_cancel_right]

/-- **Elementary upper bound for Gamma:** `Real.Gamma (q + 1) ≤ 2 * (2 * q) ^ q` for `0 < q`. -/
theorem gamma_add_one_le_two_mul_pow {q : ℝ} (hq : 0 < q) :
    Real.Gamma (q + 1) ≤ 2 * (2 * q) ^ q := by
  rw [Real.Gamma_eq_integral (by linarith : 0 < q + 1), add_sub_cancel_right]
  have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ q) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (by linarith : 0 < q + 1)
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(2⁻¹ * u))) (Ioi 0) := by
    have hbig : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun x : ℝ ↦ Real.exp (0 * x) := by
      simp [Asymptotics.isBigO_refl]
    simpa [neg_mul] using
      (integrableOn_exp_neg_mul_of_isBigO_exp (a := 0) (b := 2⁻¹) (c := 0)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ici) hbig (by norm_num)).mono_set
        Ioi_subset_Ici_self
  have hint2 : IntegrableOn (fun u : ℝ ↦ (2 * q) ^ q * Real.exp (-(2⁻¹ * u))) (Ioi 0) :=
    hint_exp.const_mul _
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      Real.exp (-u) * u ^ q ≤ (2 * q) ^ q * Real.exp (-(2⁻¹ * u)) := fun u (hu : 0 < u) ↦ by
    have hv : u / (2 * q) ≤ Real.exp (u / (2 * q)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hrpow : (u / (2 * q)) ^ q ≤ Real.exp (2⁻¹ * u) := by
      have h1 := Real.rpow_le_rpow (by positivity) hv hq.le
      rw [← Real.exp_mul, show u / (2 * q) * q = 2⁻¹ * u by field_simp] at h1
      exact h1
    calc Real.exp (-u) * u ^ q
        = Real.exp (-u) * ((2 * q) ^ q * (u / (2 * q)) ^ q) := by
          rw [Real.div_rpow hu.le (by positivity),
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) q).ne']
      _ ≤ Real.exp (-u) * ((2 * q) ^ q * Real.exp (2⁻¹ * u)) := by gcongr
      _ = (2 * q) ^ q * (Real.exp (-u) * Real.exp (2⁻¹ * u)) := by ring
      _ = (2 * q) ^ q * Real.exp (-(2⁻¹ * u)) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hval : ∫ u in Ioi (0 : ℝ), Real.exp (-(2⁻¹ * u)) = 2 := by
    rw [MeasureTheory.integral_comp_mul_left_Ioi (fun x ↦ Real.exp (-x)) (0 : ℝ)
        (by norm_num : (0 : ℝ) < 2⁻¹),
      mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul]
    norm_num
  calc ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ q
      ≤ ∫ u in Ioi (0 : ℝ), (2 * q) ^ q * Real.exp (-(2⁻¹ * u)) :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioi hpt
    _ = (2 * q) ^ q * ∫ u in Ioi (0 : ℝ), Real.exp (-(2⁻¹ * u)) := integral_const_mul _ _
    _ = 2 * (2 * q) ^ q := by rw [hval, mul_comm]

/-- For `1 ≤ q`, `Real.Gamma (q + 1) ^ (1 / q) ≤ 4 * q`. -/
theorem gamma_add_one_rpow_inv_le {q : ℝ} (hq : 1 ≤ q) :
    Real.Gamma (q + 1) ^ (1 / q) ≤ 4 * q := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hgamma_nn : 0 ≤ Real.Gamma (q + 1) :=
    Real.Gamma_nonneg_of_nonneg (by positivity)
  calc Real.Gamma (q + 1) ^ (1 / q)
      ≤ (2 * (2 * q) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow hgamma_nn (gamma_add_one_le_two_mul_pow hq0) (by positivity)
    _ = 2 ^ (1 / q) * ((2 * q) ^ q) ^ (1 / q) :=
        Real.mul_rpow zero_le_two (by positivity)
    _ = 2 ^ (1 / q) * (2 * q) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ 2 ^ (1 : ℝ) * (2 * q) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hq0).2 hq)) (by positivity)
    _ = 4 * q := by ring

-- Strictness / non-vacuity check at `q = 1`, `t = 1`.
example :
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.log (1 / s) ^ (1 : ℝ)) =
      ENNReal.ofReal (1 * Real.Gamma (1 + 1)) ∧
    Real.Gamma ((1 : ℝ) + 1) < 2 * (2 * 1) ^ (1 : ℝ) ∧
    Real.Gamma ((1 : ℝ) + 1) ^ (1 / (1 : ℝ)) < 4 * 1 := by
  refine ⟨lintegral_rpow_log_div_eq_mul_gamma zero_lt_one zero_lt_one, ?_, ?_⟩ <;> norm_num

end PaperLib.Real

end
