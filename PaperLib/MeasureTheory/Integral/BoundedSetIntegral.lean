/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounded-Set Integrability and $L^2$ Cauchy–Schwarz Bounds

This module establishes two foundational Bochner set-integral results unconditionally under
standard Lean axioms:

1. Automatic integrability of every continuous real-valued function on a bounded measurable set of
   finite measure in a proper normed abelian group equipped with its Borel $\sigma$-algebra.
2. The $L^2$ Cauchy–Schwarz inequality
   $$\left(\int_s g(x)\,\mathrm{d}\mu(x)\right)^2
     \le \mu_{\mathrm{real}}(s) \int_s g(x)^2\,\mathrm{d}\mu(x)$$
   for real-valued functions $g$ with $g, g^2 \in L^1(s, \mu)$ on a finite-measure measurable set
   $s$, together with its specialization to continuous functions on bounded measurable sets.

## Main results

- `PaperLib.MeasureTheory.integrableOn_of_continuous_isBounded`: every continuous function
  `g : E → ℝ` on a proper normed abelian group `E` with a Borel $\sigma$-algebra is Bochner
  integrable on any bounded measurable set of finite measure.
- `PaperLib.MeasureTheory.sq_setIntegral_le_measure_mul_setIntegral_sq_of_integrableOn`: $L^2$
  Cauchy–Schwarz bound for real-valued set integrals on a measurable set of finite measure when
  both `g` and `g ^ 2` are integrable on `s`.
- `PaperLib.MeasureTheory.sq_setIntegral_le_measure_mul_setIntegral_sq`: $L^2$ Cauchy–Schwarz bound
  for continuous real-valued functions on bounded measurable sets of finite measure in a proper
  normed abelian group.

## References

- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987, ISBN 0-07-100276-6.
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, John Wiley & Sons,
  New York, 1984.

## Tags

Bochner integral, set integral, bounded set, proper space, Cauchy–Schwarz inequality
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-- Every continuous real-valued function on a proper normed abelian group with its Borel
$\sigma$-algebra is Bochner integrable on any bounded measurable set of finite measure. -/
theorem integrableOn_of_continuous_isBounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : Set E} {μ : Measure E} (hsMeas : MeasurableSet s)
    (hsBdd : Bornology.IsBounded s) (hsFin : μ s ≠ ⊤) {g : E → ℝ} (hg : Continuous g) :
    IntegrableOn g s μ := by
  obtain ⟨C, hC⟩ := hsBdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine IntegrableOn.of_bound hsFin.lt_top hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hsMeas] with x hx
  exact hC x (subset_closure hx)

/-- Set-integral $L^2$ Cauchy–Schwarz inequality on a measurable set `s` of finite measure:
`(∫ x in s, g x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, g x ^ 2 ∂μ` whenever `g` and `g ^ 2` are integrable
on `s`. -/
theorem sq_setIntegral_le_measure_mul_setIntegral_sq_of_integrableOn {α : Type*}
    [MeasurableSpace α] {s : Set α} {μ : Measure α} (hsMeas : MeasurableSet s) (hsFin : μ s ≠ ⊤)
    {g : α → ℝ} (h1 : IntegrableOn g s μ) (h2 : IntegrableOn (fun x ↦ g x ^ 2) s μ) :
    (∫ x in s, g x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, g x ^ 2 ∂μ := by
  by_cases hm : μ.real s = 0
  · have hμ0 : μ s = 0 :=
      (ENNReal.toReal_eq_zero_iff (μ s)).mp hm |>.resolve_right hsFin
    have hrest : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr hμ0
    simp only [hrest, integral_zero_measure, hm, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, le_refl]
  · have hm_pos : 0 < μ.real s :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm)
    set I : ℝ := ∫ x in s, g x ∂μ
    set J : ℝ := ∫ x in s, g x ^ 2 ∂μ
    set c : ℝ := (μ.real s)⁻¹ * I
    have hconst : IntegrableOn (fun _ : α ↦ c ^ 2) s μ :=
      integrableOn_const hsFin
    have hlin : IntegrableOn (fun x ↦ 2 * c * g x) s μ :=
      h1.const_mul (2 * c)
    have hsub : IntegrableOn (fun x ↦ g x ^ 2 - 2 * c * g x) s μ :=
      h2.sub hlin
    have hexp : (fun x ↦ (g x - c) ^ 2) = fun x ↦ g x ^ 2 - 2 * c * g x + c ^ 2 := by
      ext x
      ring
    have hquad : 0 ≤ J - 2 * c * I + μ.real s * c ^ 2 := by
      have hnn : 0 ≤ ∫ x in s, (g x - c) ^ 2 ∂μ :=
        setIntegral_nonneg hsMeas fun _ _ ↦ sq_nonneg _
      rw [hexp, integral_add hsub hconst, integral_sub h2 hlin, integral_const_mul,
        setIntegral_const, smul_eq_mul] at hnn
      exact hnn
    have hmul : 0 ≤ μ.real s * (J - 2 * c * I + μ.real s * c ^ 2) :=
      mul_nonneg hm_pos.le hquad
    have hsimp : μ.real s * (J - 2 * c * I + μ.real s * c ^ 2) = μ.real s * J - I ^ 2 := by
      dsimp only [c]
      field_simp [hm]
      ring
    rw [hsimp] at hmul
    linarith

/-- Set-integral $L^2$ Cauchy–Schwarz inequality for a continuous real-valued function on a bounded
measurable set of finite measure in a proper normed abelian group with its Borel $\sigma$-algebra.
-/
theorem sq_setIntegral_le_measure_mul_setIntegral_sq {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {s : Set E} {μ : Measure E}
    (hsMeas : MeasurableSet s) (hsFin : μ s ≠ ⊤) {g : E → ℝ} (hg : Continuous g)
    (hsBdd : Bornology.IsBounded s) :
    (∫ x in s, g x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, g x ^ 2 ∂μ :=
  sq_setIntegral_le_measure_mul_setIntegral_sq_of_integrableOn hsMeas hsFin
    (integrableOn_of_continuous_isBounded hsMeas hsBdd hsFin hg)
    (integrableOn_of_continuous_isBounded hsMeas hsBdd hsFin (hg.pow 2))

end PaperLib.MeasureTheory
