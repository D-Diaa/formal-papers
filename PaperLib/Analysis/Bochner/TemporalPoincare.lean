/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Bochner Temporal Poincaré and $L^2$-from-$L^\infty$ Inequalities on $[0, T]$

This module establishes $L^2$-from-$L^\infty$ bounds on $[0, T]$ and Bochner temporal Poincaré
inequalities (pointwise, $L^\infty$-from-$L^2$, and $L^2$-from-$L^2$) in both integral and
derivative form, unconditionally under standard Lean axioms:

1. **Sharp $L^2$-from-$L^\infty$ bounds on $[0, T]$**: for $v : \mathbb{R} \to E$ into a normed
   abelian group with $\|v(t)\| \le M$ on $[0, T]$, $\int_0^T \|v(t)\|^2\,\mathrm{d}t \le T M^2$
   and its square-root form.
2. **Bochner temporal Poincaré inequalities (integral form)**: for $v : \mathbb{R} \to E$ into a
   real normed vector space, $\left\|\int_0^t v(s)\,\mathrm{d}s\right\|^2 \le
   t \int_0^t \|v(s)\|^2\,\mathrm{d}s$, its $L^\infty$-from-$L^2$ consequence on $[0, T]$, and
   the integrated $L^2$-from-$L^2$ bound $\int_0^T \left\|\int_0^t v(s)\,\mathrm{d}s\right\|^2\,
   \mathrm{d}t \le \frac{T^2}{2}\int_0^T \|v(s)\|^2\,\mathrm{d}s$.
3. **Bochner temporal Poincaré inequalities (derivative form)**: when $E$ is complete and
   $u(0) = 0$ with $u'(s) = v(s)$ continuously on $[0, T]$, the fundamental theorem of calculus
   transfers all three estimates directly to $u$.

## Main results

* `PaperLib.Analysis.Bochner.integral_norm_sq_le_mul_sq`,
  `PaperLib.Analysis.Bochner.sqrt_integral_norm_sq_le_sqrt_mul`: sharp $L^2$-from-$L^\infty$ bounds
  on $[0, T]$.
* `PaperLib.Analysis.Bochner.norm_integral_sq_le_mul_integral_sq`,
  `PaperLib.Analysis.Bochner.norm_integral_le_sqrt_mul_sqrt_integral_sq`,
  `PaperLib.Analysis.Bochner.integral_norm_primitive_sq_le_half_sq_mul`: Bochner temporal Poincaré
  inequalities in integral form.
* `PaperLib.Analysis.Bochner.norm_sq_le_mul_integral_deriv_sq`,
  `PaperLib.Analysis.Bochner.norm_le_sqrt_mul_sqrt_integral_deriv_sq`,
  `PaperLib.Analysis.Bochner.integral_norm_sq_le_half_sq_mul_integral_deriv_sq`: Bochner temporal
  Poincaré inequalities in derivative form (`HasDerivAt`).

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1973, DOI `10.1007/978-3-642-65393-3`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010, DOI `10.1007/978-0-387-70914-7`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, DOI `10.1090/gsm/019`.
-/

public section
noncomputable section
namespace PaperLib.Analysis.Bochner

open MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E]

/-- **Sharp $L^2$-from-$L^\infty$ bound on $[0, T]$.** -/
theorem integral_norm_sq_le_mul_sq {v : ℝ → E} {T M : ℝ} (hT : 0 ≤ T)
    (hv : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖v t‖ ≤ M) :
    ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2 ≤ T * M ^ 2 := by
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    intervalIntegral.integral_mono_on hT hv intervalIntegrable_const fun t ht ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound t ht) 2

/-- **Square-root form of the sharp $L^2$-from-$L^\infty$ bound on $[0, T]$.** -/
theorem sqrt_integral_norm_sq_le_sqrt_mul {v : ℝ → E} {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hv : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖v t‖ ≤ M) :
    Real.sqrt (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ≤ Real.sqrt T * M := by
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul hT]
  exact Real.sqrt_le_sqrt (integral_norm_sq_le_mul_sq hT hv hbound)

variable [NormedSpace ℝ E]

/-- **Pointwise Bochner temporal Poincaré inequality (integral form).** -/
theorem norm_integral_sq_le_mul_integral_sq {v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hv : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 t) :
    ‖∫ s in (0 : ℝ)..t, v s‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2 := by
  have hle := (intervalIntegral.norm_integral_le_integral_norm ht).trans
    (by simpa only [sub_zero] using TauCeti.integral_le_sqrt_mul_sqrt_integral_sq ht hv)
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hnn])

/-- **$L^\infty$-from-$L^2$ Bochner temporal Poincaré inequality (integral form).** -/
theorem norm_integral_le_sqrt_mul_sqrt_integral_sq {v : ℝ → E} {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hv : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 T) :
    ‖∫ s in (0 : ℝ)..t, v s‖ ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2) := by
  have hvt := hv.mono_set
    (by rw [uIcc_of_le ht, uIcc_of_le (ht.trans htT)]; exact Icc_subset_Icc_right htT)
  have hmono := intervalIntegral.integral_mono_interval le_rfl ht htT
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hv
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (ht.trans htT)]
  exact Real.sqrt_le_sqrt ((norm_integral_sq_le_mul_integral_sq ht hvt).trans
    (mul_le_mul htT hmono (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
      (ht.trans htT)))

/-- **$L^2$-from-$L^2$ Bochner temporal Poincaré inequality (integral form).** -/
theorem integral_norm_primitive_sq_le_half_sq_mul {v : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hv1 : IntervalIntegrable v volume 0 T)
    (hv2 : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 T) :
    ∫ t in (0 : ℝ)..T, ‖∫ s in (0 : ℝ)..t, v s‖ ^ 2 ≤
      (T ^ 2 / 2) * ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
  have hcont : ContinuousOn (fun t ↦ ‖∫ s in (0 : ℝ)..t, v s‖ ^ 2) (Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hv1 left_mem_uIcc
    rw [uIcc_of_le hT] at hprim
    exact hprim.norm.pow 2
  have hle : ∫ t in (0 : ℝ)..T, ‖∫ s in (0 : ℝ)..t, v s‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, t * (∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2) :=
    intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable_of_Icc hT)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 T) fun t ht ↦
        (norm_integral_sq_le_mul_integral_sq ht.left (hv2.mono_set (by
          rw [uIcc_of_le ht.left, uIcc_of_le hT]
          exact Icc_subset_Icc_right ht.right))).trans
        (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.left ht.right
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hv2) ht.left)
  exact hle.trans_eq (by rw [intervalIntegral.integral_mul_const, integral_id]; ring)

/-- **Pointwise Bochner temporal Poincaré inequality (`HasDerivAt` form).** -/
theorem norm_sq_le_mul_integral_deriv_sq [CompleteSpace E] {u v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hu0 : u 0 = 0) (hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt u (v s) s)
    (hv : ContinuousOn v (Icc 0 t)) :
    ‖u t‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2 := by
  have hftc : ∫ s in (0 : ℝ)..t, v s = u t := by
    simpa only [hu0, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (uIcc_of_le ht ▸ hs)) (hv.intervalIntegrable_of_Icc ht)
  rw [← hftc]
  exact norm_integral_sq_le_mul_integral_sq ht ((hv.norm.pow 2).intervalIntegrable_of_Icc ht)

/-- **$L^\infty$-from-$L^2$ Bochner temporal Poincaré inequality (`HasDerivAt` form).** -/
theorem norm_le_sqrt_mul_sqrt_integral_deriv_sq [CompleteSpace E] {u v : ℝ → E} {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hu0 : u 0 = 0)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt u (v s) s) (hv : ContinuousOn v (Icc 0 T)) :
    ‖u t‖ ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2) := by
  have hftc : ∫ s in (0 : ℝ)..t, v s = u t := by
    simpa only [hu0, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (Icc_subset_Icc_right htT (uIcc_of_le ht ▸ hs)))
      ((hv.mono (Icc_subset_Icc_right htT)).intervalIntegrable_of_Icc ht)
  rw [← hftc]
  exact norm_integral_le_sqrt_mul_sqrt_integral_sq ht htT
    ((hv.norm.pow 2).intervalIntegrable_of_Icc (ht.trans htT))

/-- **$L^2$-from-$L^2$ Bochner temporal Poincaré inequality (`HasDerivAt` form).** -/
theorem integral_norm_sq_le_half_sq_mul_integral_deriv_sq [CompleteSpace E] {u v : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hu0 : u 0 = 0) (hderiv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt u (v s) s)
    (hv : ContinuousOn v (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ≤ (T ^ 2 / 2) * ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
  rw [intervalIntegral.integral_congr (g := fun t ↦ ‖∫ s in (0 : ℝ)..t, v s‖ ^ 2) fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (Icc_subset_Icc_right ht.right (uIcc_of_le ht.left ▸ hs)))
      ((hv.mono (Icc_subset_Icc_right ht.right)).intervalIntegrable_of_Icc ht.left)
    simp only [hu0, sub_zero] at h
    exact congrArg (fun x ↦ ‖x‖ ^ 2) h.symm]
  exact integral_norm_primitive_sq_le_half_sq_mul hT (hv.intervalIntegrable_of_Icc hT)
    ((hv.norm.pow 2).intervalIntegrable_of_Icc hT)

-- Sharpness check for the temporal Poincaré inequality (`v ≡ 1`, `u(t) = t` on `[0, T]`).
example {T : ℝ} :
    (∀ t ∈ Icc (0 : ℝ) T,
      ‖∫ _ in (0 : ℝ)..t, (1 : ℝ)‖ ^ 2 = t * ∫ _ in (0 : ℝ)..t, ‖(1 : ℝ)‖ ^ 2) ∧
    (∫ t in (0 : ℝ)..T, ‖∫ _ in (0 : ℝ)..t, (1 : ℝ)‖ ^ 2 = T ^ 3 / 3) := by
  refine ⟨fun t ht ↦ by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, norm_one,
      Real.norm_eq_abs, abs_of_nonneg ht.left, sq], ?_⟩
  rw [show (fun t : ℝ ↦ ‖∫ _ in (0 : ℝ)..t, (1 : ℝ)‖ ^ 2) = fun t ↦ t ^ 2 from
    funext fun t ↦ by simp [Real.norm_eq_abs], integral_pow]
  norm_num

end PaperLib.Analysis.Bochner
