/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Dennis–Moré Characterization of Q-Superlinear Convergence

Operator quasi-Newton descent, the general normed-space Dennis–Moré characterization of
Q-superlinear convergence, its iterate-Hessian, scalar, and Euclidean matrix specializations, and
concrete positive (exact Newton) and sharpness (Gauss–Newton) witnesses.

## Main definitions

* `Optimization.newtonWitnessSeq`: exact 1D Newton witness sequence for `g(x) = x + x ^ 2`
  starting at `x 0 = 1 / 4`.
* `Optimization.gaussNewtonWitnessSeq`: 1D Gauss–Newton sharpness witness sequence for
  `j(u) = (1 / 2) * (u ^ 2 / 4 + 1) ^ 2 + (1 / 2) * u ^ 2` starting at `u 0 = 1 / 2`.

## Main results

* `Optimization.inner_neg_symm_lt_zero`: operator quasi-Newton strict descent direction lemma.
* `Optimization.eventually_quasiNewton_step_ne_zero`,
  `Optimization.dennisMore_iff_convergesQSuperlinearlyTo`,
  `Optimization.dennisMore_at_iter_iff_convergesQSuperlinearlyTo`: nonzero quasi-Newton steps and
  the fixed-Hessian and iterate-Hessian Dennis–Moré characterizations on real normed spaces.
* `Optimization.tendsto_dennisMore_ratio_scalar`,
  `Optimization.not_convergesQSuperlinearlyTo_of_scalar_hessian_gap`,
  `Optimization.dennisMore_matrix_iff_convergesQSuperlinearlyTo`: scalar Hessian-gap limit and
  non-superlinear obstruction, and finite-dimensional Euclidean matrix specialization.
* `Optimization.convergesQSuperlinearlyTo_newtonWitnessSeq`,
  `Optimization.tendsto_dennisMore_newtonWitnessSeq`: Q-superlinear convergence and vanishing
  Dennis–Moré ratio for `Optimization.newtonWitnessSeq`.
* `Optimization.gaussNewtonWitnessSeq_ne_zero`,
  `Optimization.convergesQLinearlyTo_gaussNewtonWitnessSeq`,
  `Optimization.tendsto_dennisMore_gaussNewtonWitnessSeq`,
  `Optimization.not_convergesQSuperlinearlyTo_gaussNewtonWitnessSeq`: Q-linear convergence with
  nonzero Dennis–Moré gap `1 / 2` and failure of Q-superlinear convergence for
  `Optimization.gaussNewtonWitnessSeq`.

## References

* J. E. Dennis Jr. and J. J. Moré, *A Characterization of Superlinear Convergence and Its
  Application to Quasi-Newton Methods*, Math. Comp. **28** (1974), no. 126, 549–560,
  `doi:10.1090/s0025-5718-1974-0343581-1`.
* C. G. Broyden, J. E. Dennis Jr., and J. J. Moré, *On the Local and Superlinear Convergence of
  Quasi-Newton Methods*, J. Inst. Math. Appl. **12** (1973), 223–245,
  `doi:10.1093/imamat/12.3.223`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, New York, 2006,
  `doi:10.1007/978-0-387-40065-5` (Theorem 3.7).
* J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Classics in Applied Mathematics, Vol. 30, SIAM, Philadelphia, 2000,
  `doi:10.1137/1.9780898719468`.

## Tags

Dennis-Moré theorem, quasi-Newton methods, Q-superlinear convergence, Newton method,
Gauss-Newton method
-/

public section

open Filter Set Matrix
open scoped Topology RealInnerProductSpace

namespace Optimization

/-! ### Operator Quasi-Newton Descent -/

section OperatorDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Operator quasi-Newton descent lemma**: if `W : E ≃L[ℝ] E` is strictly positive
(`∀ v ≠ 0, 0 < ⟪W v, v⟫`) and `g ≠ 0`, then `-(W.symm g)` is a strict descent direction,
i.e., `⟪g, -(W.symm g)⟫ < 0`. -/
theorem inner_neg_symm_lt_zero {W : E ≃L[ℝ] E} (hW : ∀ v ≠ 0, 0 < ⟪W v, v⟫)
    {g : E} (hg : g ≠ 0) : ⟪g, -(W.symm g)⟫ < 0 := by
  have hv : W.symm g ≠ 0 := fun h0 ↦ hg (by simpa using congrArg W h0)
  have hpos : 0 < ⟪W (W.symm g), W.symm g⟫ := hW (W.symm g) hv
  rw [ContinuousLinearEquiv.apply_symm_apply] at hpos
  rw [inner_neg_right]
  linarith

end OperatorDescent

/-! ### Dennis–Moré Characterization on Real Normed Spaces -/

section DennisMoreNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eventually_norm_ge_of_hasFDerivAt_equiv
    {g : E → E} {H : E → (E →L[ℝ] E)} {xStar : E} {HStar : E ≃L[ℝ] E} {x : ℕ → E}
    (hg_deriv : HasFDerivAt g (H xStar) xStar) (hg_zero : g xStar = 0)
    (hHStar : (HStar : E →L[ℝ] E) = H xStar) (hx_tend : Tendsto x atTop (𝓝 xStar)) :
    ∃ c > 0, ∀ᶠ k in atTop, c * ‖x k - xStar‖ ≤ ‖g (x k)‖ := by
  have hinv_pos : 0 < ‖(HStar.symm : E →L[ℝ] E)‖ + 1 := by positivity
  set c : ℝ := 1 / (2 * (‖(HStar.symm : E →L[ℝ] E)‖ + 1)) with hc_def
  have hc_pos : 0 < c := by positivity
  have hbound : ∀ v : E, 2 * c * ‖v‖ ≤ ‖H xStar v‖ := fun v ↦ by
    have h1 : ‖v‖ = ‖(HStar.symm : E →L[ℝ] E) (H xStar v)‖ := by
      rw [← hHStar]
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    have h2 := ContinuousLinearMap.le_opNorm (HStar.symm : E →L[ℝ] E) (H xStar v)
    have h3 : ‖v‖ ≤ (‖(HStar.symm : E →L[ℝ] E)‖ + 1) * ‖H xStar v‖ :=
      h1 ▸ h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h2c : 2 * c = 1 / (‖(HStar.symm : E →L[ℝ] E)‖ + 1) := by
      rw [hc_def]
      field_simp [hinv_pos.ne']
    rw [h2c, one_div, inv_mul_le_iff₀ hinv_pos]
    linarith
  refine ⟨c, hc_pos, (hx_tend.eventually (hg_deriv.isLittleO.bound hc_pos)).mono fun k hk ↦ ?_⟩
  rw [hg_zero, sub_zero] at hk
  have htri := norm_sub_norm_le (H xStar (x k - xStar)) (g (x k))
  rw [norm_sub_rev] at htri
  linarith [hbound (x k - xStar)]

/-- Near a nondegenerate zero `xStar` of `g`, the quasi-Newton steps `x (k + 1) - x k` are
eventually nonzero whenever `x k → xStar` and `x k ≠ xStar` eventually. -/
theorem eventually_quasiNewton_step_ne_zero
    {g : E → E} {H : E → (E →L[ℝ] E)} {xStar : E} {HStar : E ≃L[ℝ] E}
    {x : ℕ → E} {B : ℕ → (E →L[ℝ] E)}
    (hg_deriv : HasFDerivAt g (H xStar) xStar) (hg_zero : g xStar = 0)
    (hHStar : (HStar : E →L[ℝ] E) = H xStar) (hx_tend : Tendsto x atTop (𝓝 xStar))
    (hx_ne : ∀ᶠ k in atTop, x k ≠ xStar)
    (hstep : ∀ᶠ k in atTop, B k (x (k + 1) - x k) = -(g (x k))) :
    ∀ᶠ k in atTop, x (k + 1) - x k ≠ 0 := by
  obtain ⟨c, hc_pos, hge⟩ :=
    eventually_norm_ge_of_hasFDerivAt_equiv hg_deriv hg_zero hHStar hx_tend
  filter_upwards [hge, hx_ne, hstep] with k hgek hnek hstepk hzero
  rw [hzero, map_zero, eq_comm, neg_eq_zero] at hstepk
  rw [hstepk, norm_zero] at hgek
  linarith [mul_pos hc_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hnek))]

private lemma eventually_norm_g_div_step_tendsto_zero_iff
    {g : E → E} {H : E → (E →L[ℝ] E)} {xStar : E} {HStar : E ≃L[ℝ] E} {x : ℕ → E}
    (hg_deriv : HasFDerivAt g (H xStar) xStar) (hg_zero : g xStar = 0)
    (hHStar : (HStar : E →L[ℝ] E) = H xStar) (hx_tend : Tendsto x atTop (𝓝 xStar))
    (hx_ne : ∀ᶠ k in atTop, x k ≠ xStar)
    (hstep_ne : ∀ᶠ k in atTop, x (k + 1) - x k ≠ 0) :
    ConvergesQSuperlinearlyTo x xStar ↔
      Tendsto (fun k ↦ ‖g (x (k + 1))‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  -- Step 1: Obtain lower and upper linear error bounds on `‖g (x (k + 1))‖` near `xStar`.
  obtain ⟨c, hc_pos, hge⟩ :=
    eventually_norm_ge_of_hasFDerivAt_equiv hg_deriv hg_zero hHStar hx_tend
  have hge_succ := (tendsto_add_atTop_nat 1).eventually hge
  have hle_succ : ∀ᶠ k in atTop, ‖g (x (k + 1))‖ ≤ (‖H xStar‖ + 1) * ‖x (k + 1) - xStar‖ := by
    filter_upwards [(hx_tend.comp (tendsto_add_atTop_nat 1)).eventually
      (hg_deriv.isLittleO.bound zero_lt_one)] with k hk
    change ‖g (x (k + 1)) - g xStar - H xStar (x (k + 1) - xStar)‖ ≤ 1 * ‖x (k + 1) - xStar‖ at hk
    rw [hg_zero, sub_zero, one_mul] at hk
    linarith [norm_le_norm_sub_add (g (x (k + 1))) (H xStar (x (k + 1) - xStar)),
      ContinuousLinearMap.le_opNorm (H xStar) (x (k + 1) - xStar)]
  rw [convergesQSuperlinearlyTo_iff_tendsto_norm_div hx_ne]
  refine ⟨fun hsup ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [mul_zero] using hsup.const_mul (2 * (‖H xStar‖ + 1))),
    fun hg_lim ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [mul_zero] using hg_lim.const_mul (2 / c))⟩
  · -- Step 2 (→): `‖x (k + 1) - xStar‖ / ‖x k - xStar‖ < 1 / 2` gives `‖s k‖ ≥ (1 / 2) * ‖e k‖`.
    filter_upwards [hle_succ, hsup (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hx_ne] with k hlek hhk hnek
    have hxk_pos : 0 < ‖x k - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hnek)
    have hsucc_lt := (div_lt_iff₀ hxk_pos).mp hhk
    have htri := norm_sub_le_norm_sub_add_norm_sub (x k) (x (k + 1)) xStar
    rw [norm_sub_rev (x k) (x (k + 1))] at htri
    calc ‖g (x (k + 1))‖ / ‖x (k + 1) - x k‖
        ≤ ((‖H xStar‖ + 1) * ‖x (k + 1) - xStar‖) / ((1 / 2) * ‖x k - xStar‖) :=
          div_le_div₀ (by positivity) hlek (by positivity) (by linarith)
      _ = 2 * (‖H xStar‖ + 1) * (‖x (k + 1) - xStar‖ / ‖x k - xStar‖) := by ring
  · -- Step 3 (←): `‖g (x (k + 1))‖ / ‖s k‖ < c / 2` gives `‖e (k + 1)‖ ≤ ‖e k‖` and
    -- `‖e k‖ ≥ (1 / 2) * ‖s k‖`.
    filter_upwards [hge_succ, hg_lim (Iio_mem_nhds (half_pos hc_pos)),
      hstep_ne] with k hgek hsmk hsnk
    have hsk_pos : 0 < ‖x (k + 1) - x k‖ := norm_pos_iff.mpr hsnk
    have hstep_le := norm_sub_le_norm_sub_add_norm_sub (x (k + 1)) xStar (x k)
    rw [norm_sub_rev xStar (x k)] at hstep_le
    have hg_lt := (div_lt_iff₀ hsk_pos).mp hsmk
    have hmul_le := mul_le_mul_of_nonneg_left hstep_le (half_pos hc_pos).le
    have herr_le : ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ :=
      le_of_mul_le_mul_left (by linarith) (half_pos hc_pos)
    have h1 : ‖x (k + 1) - xStar‖ ≤ (1 / c) * ‖g (x (k + 1))‖ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_pos]
      linarith
    calc ‖x (k + 1) - xStar‖ / ‖x k - xStar‖
        ≤ ((1 / c) * ‖g (x (k + 1))‖) / ((1 / 2) * ‖x (k + 1) - x k‖) :=
          div_le_div₀ (by positivity) h1 (by positivity) (by linarith)
      _ = (2 / c) * (‖g (x (k + 1))‖ / ‖x (k + 1) - x k‖) := by ring

private lemma tendsto_taylor_remainder_div_step_zero
    {g : E → E} {H : E → (E →L[ℝ] E)} {xStar : E} {x : ℕ → E}
    (hg_deriv : HasFDerivAt g (H xStar) xStar) (hx_tend : Tendsto x atTop (𝓝 xStar))
    (hstep_ne : ∀ᶠ k in atTop, x (k + 1) - x k ≠ 0) :
    Tendsto (fun k ↦ ‖g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)‖ /
      (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ho := hg_deriv.isLittleO.bound (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hx_tend.eventually ho).and (((hx_tend.comp (tendsto_add_atTop_nat 1)).eventually ho).and
      hstep_ne))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk_o, hsucc_o, hsnk⟩ := hN k hk
  have hstep_le := norm_sub_le_norm_sub_add_norm_sub (x (k + 1)) xStar (x k)
  rw [norm_sub_rev xStar (x k)] at hstep_le
  have hden_pos : 0 < ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hsnk) hstep_le
  have hdecomp : g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k) =
      (g (x (k + 1)) - g xStar - H xStar (x (k + 1) - xStar)) -
        (g (x k) - g xStar - H xStar (x k - xStar)) := by
    rw [show H xStar (x (k + 1) - x k) = H xStar (x (k + 1) - xStar) - H xStar (x k - xStar) by
      rw [← map_sub]; congr 1; abel]
    abel
  have hnum_le : ‖g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)‖ ≤
      (ε / 2) * (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
    rw [hdecomp]
    calc _ ≤ ‖g (x (k + 1)) - g xStar - H xStar (x (k + 1) - xStar)‖ +
              ‖g (x k) - g xStar - H xStar (x k - xStar)‖ := norm_sub_le _ _
      _ ≤ (ε / 2) * ‖x (k + 1) - xStar‖ + (ε / 2) * ‖x k - xStar‖ := add_le_add hsucc_o hk_o
      _ = (ε / 2) * (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith [(div_le_iff₀ hden_pos).mpr hnum_le]

/-- **Dennis–Moré characterization of Q-superlinear convergence (Nocedal & Wright, Theorem 3.7)**:
for a quasi-Newton sequence `B k (x (k + 1) - x k) = -(g (x k))` converging to a nondegenerate
zero `xStar` of `g` with `HasFDerivAt g (H xStar) xStar` and `x k ≠ xStar` eventually,
`x` converges Q-superlinearly to `xStar` if and only if
`‖(B k - H xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ → 0`. -/
theorem dennisMore_iff_convergesQSuperlinearlyTo
    {g : E → E} {H : E → (E →L[ℝ] E)} {xStar : E} {HStar : E ≃L[ℝ] E}
    {x : ℕ → E} {B : ℕ → (E →L[ℝ] E)}
    (hg_deriv : HasFDerivAt g (H xStar) xStar) (hg_zero : g xStar = 0)
    (hHStar : (HStar : E →L[ℝ] E) = H xStar) (hx_tend : Tendsto x atTop (𝓝 xStar))
    (hx_ne : ∀ᶠ k in atTop, x k ≠ xStar)
    (hstep : ∀ᶠ k in atTop, B k (x (k + 1) - x k) = -(g (x k))) :
    ConvergesQSuperlinearlyTo x xStar ↔
      Tendsto (fun k ↦ ‖(B k - H xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖)
        atTop (𝓝 0) := by
  -- Step 1: Establish nonzero steps, Taylor remainder decay, coercivity, and the residual identity.
  have hstep_ne :=
    eventually_quasiNewton_step_ne_zero hg_deriv hg_zero hHStar hx_tend hx_ne hstep
  have hrem := tendsto_taylor_remainder_div_step_zero hg_deriv hx_tend hstep_ne
  obtain ⟨c, hc_pos, hge⟩ :=
    eventually_norm_ge_of_hasFDerivAt_equiv hg_deriv hg_zero hHStar hx_tend
  have hge_succ := (tendsto_add_atTop_nat 1).eventually hge
  have hkey : ∀ᶠ k in atTop, (B k - H xStar) (x (k + 1) - x k) =
      (g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)) - g (x (k + 1)) :=
    hstep.mono fun k hk ↦ by rw [sub_apply, hk]; abel
  refine ⟨fun hsup ↦ ?_, fun hdm ↦ ?_⟩
  · -- Step 2 (→): Q-superlinear convergence bounds `(B k - H xStar) s k` via
    -- `3 * ρ_k + ‖g (x (k + 1))‖ / ‖s k‖`.
    have hg_lim := (eventually_norm_g_div_step_tendsto_zero_iff hg_deriv hg_zero hHStar
      hx_tend hx_ne hstep_ne).mp hsup
    have hhalf := ((convergesQSuperlinearlyTo_iff_tendsto_norm_div hx_ne).mp hsup)
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [mul_zero, add_zero] using (hrem.const_mul 3).add hg_lim)
    filter_upwards [hkey, hhalf, hx_ne, hstep_ne] with k hkeyk hhk hnek hsnk
    have hxk_pos : 0 < ‖x k - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hnek)
    have hsk_pos : 0 < ‖x (k + 1) - x k‖ := norm_pos_iff.mpr hsnk
    have hsucc_lt := (div_lt_iff₀ hxk_pos).mp hhk
    have htri_x := norm_sub_le_norm_sub_add_norm_sub (x k) (x (k + 1)) xStar
    rw [norm_sub_rev (x k) (x (k + 1))] at htri_x
    have hsum_pos : 0 < ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ := by positivity
    have hdiv1 : ‖(B k - H xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ ≤
        ‖g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ +
        ‖g (x (k + 1))‖ / ‖x (k + 1) - x k‖ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hkeyk ▸ norm_sub_le _ _) hsk_pos.le
    have hdiv2 :
        ‖g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ ≤
          3 * (‖g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)‖ /
            (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hsk_pos hsum_pos]
      linarith [mul_le_mul_of_nonneg_left (show ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ ≤
          3 * ‖x (k + 1) - x k‖ by linarith)
        (norm_nonneg (g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)))]
    have hres := hdiv1.trans (add_le_add hdiv2 (le_refl (‖g (x (k + 1))‖ / ‖x (k + 1) - x k‖)))
    simpa only [map_sub, sub_apply] using hres
  · -- Step 3 (←): Vanishing Dennis–Moré ratio bounds `‖g (x (k + 1))‖ / ‖s k‖` via coercivity.
    rw [eventually_norm_g_div_step_tendsto_zero_iff hg_deriv hg_zero hHStar hx_tend hx_ne hstep_ne]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [add_zero, mul_zero] using (hdm.add hrem).const_mul 2)
    filter_upwards [hkey, hge_succ, hrem (Iio_mem_nhds (by positivity : 0 < c / 4)),
      hstep_ne] with k hkeyk hgek hremk hsnk
    have hsk_pos : 0 < ‖x (k + 1) - x k‖ := norm_pos_iff.mpr hsnk
    have hstep_le := norm_sub_le_norm_sub_add_norm_sub (x (k + 1)) xStar (x k)
    rw [norm_sub_rev xStar (x k)] at hstep_le
    have hsum_pos : 0 < ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ :=
      lt_of_lt_of_le hsk_pos hstep_le
    set R : E := g (x (k + 1)) - g (x k) - H xStar (x (k + 1) - x k)
    have htri_g : ‖g (x (k + 1))‖ ≤ ‖(B k - H xStar) (x (k + 1) - x k)‖ + ‖R‖ := by
      have hgx : g (x (k + 1)) = R - (B k - H xStar) (x (k + 1) - x k) := by rw [hkeyk]; abel
      linarith [hgx ▸ norm_sub_le R ((B k - H xStar) (x (k + 1) - x k))]
    have htri_x := norm_sub_le_norm_sub_add_norm_sub (x k) (x (k + 1)) xStar
    rw [norm_sub_rev (x k) (x (k + 1))] at htri_x
    set rk : ℝ := ‖R‖ / (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)
    have hrem_bound : ‖R‖ ≤ (1 / 2) * ‖g (x (k + 1))‖ + rk * ‖x (k + 1) - x k‖ := by
      have hrk_lt : rk < c / 4 := hremk
      calc ‖R‖ = rk * (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
            dsimp only [rk]; rw [div_mul_cancel₀ _ hsum_pos.ne']
        _ ≤ rk * (2 * ‖x (k + 1) - xStar‖ + ‖x (k + 1) - x k‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * rk * ‖x (k + 1) - xStar‖ + rk * ‖x (k + 1) - x k‖ := by ring
        _ ≤ (c / 2) * ‖x (k + 1) - xStar‖ + rk * ‖x (k + 1) - x k‖ := by
            linarith [mul_le_mul_of_nonneg_right (show 2 * rk ≤ c / 2 by linarith)
              (norm_nonneg (x (k + 1) - xStar))]
        _ ≤ (1 / 2) * ‖g (x (k + 1))‖ + rk * ‖x (k + 1) - x k‖ := by linarith
    have hmul : (‖(B k - H xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) * ‖x (k + 1) - x k‖ =
        ‖(B k - H xStar) (x (k + 1) - x k)‖ := div_mul_cancel₀ _ hsk_pos.ne'
    have hfin : ‖g (x (k + 1))‖ ≤
        2 * (‖(B k - H xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ + rk) *
          ‖x (k + 1) - x k‖ := by linarith
    simpa only [rk, R, map_sub, sub_apply, sub_sub_sub_comm] using (div_le_iff₀ hsk_pos).mpr hfin

/-- **Iterate-Hessian Dennis–Moré characterization**: when `H` is continuous at `xStar`,
`x` converges Q-superlinearly to `xStar` if and only if
`‖(B k - H (x k)) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ → 0`. -/
theorem dennisMore_at_iter_iff_convergesQSuperlinearlyTo
    {g : E → E} {H : E → (E →L[ℝ] E)} {xStar : E} {HStar : E ≃L[ℝ] E}
    {x : ℕ → E} {B : ℕ → (E →L[ℝ] E)}
    (hg_deriv : HasFDerivAt g (H xStar) xStar) (hH_cont : ContinuousAt H xStar)
    (hg_zero : g xStar = 0) (hHStar : (HStar : E →L[ℝ] E) = H xStar)
    (hx_tend : Tendsto x atTop (𝓝 xStar)) (hx_ne : ∀ᶠ k in atTop, x k ≠ xStar)
    (hstep : ∀ᶠ k in atTop, B k (x (k + 1) - x k) = -(g (x k))) :
    ConvergesQSuperlinearlyTo x xStar ↔
      Tendsto (fun k ↦ ‖(B k - H (x k)) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖)
        atTop (𝓝 0) := by
  rw [dennisMore_iff_convergesQSuperlinearlyTo hg_deriv hg_zero hHStar hx_tend hx_ne hstep]
  have hH_lim : Tendsto (fun k ↦ ‖H (x k) - H xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hH_cont.tendsto.comp hx_tend)
  have hdiff : ∀ k, |‖(B k - H (x k)) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ -
      ‖(B k - H xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖| ≤ ‖H (x k) - H xStar‖ := fun k ↦ by
    by_cases h0 : ‖x (k + 1) - x k‖ = 0
    · simp only [h0, div_zero, sub_self, abs_zero, norm_nonneg]
    · have hpos : 0 < ‖x (k + 1) - x k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc _ ≤ ‖(B k - H (x k)) (x (k + 1) - x k) - (B k - H xStar) (x (k + 1) - x k)‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖-((H (x k) - H xStar) (x (k + 1) - x k))‖ := by
            congr 1; simp only [sub_apply]; abel
        _ = ‖(H (x k) - H xStar) (x (k + 1) - x k)‖ := norm_neg _
        _ ≤ ‖H (x k) - H xStar‖ * ‖x (k + 1) - x k‖ := ContinuousLinearMap.le_opNorm _ _
  constructor
  · intro h1
    have hlim : Tendsto (fun k ↦ ‖(B k - H xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ +
        ‖H (x k) - H xStar‖) atTop (𝓝 0) := by simpa only [add_zero] using h1.add hH_lim
    exact squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by linarith [(abs_le.mp (hdiff k)).2]) hlim
  · intro h2
    have hlim : Tendsto (fun k ↦ ‖(B k - H (x k)) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ +
        ‖H (x k) - H xStar‖) atTop (𝓝 0) := by simpa only [add_zero] using h2.add hH_lim
    exact squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by linarith [(abs_le.mp (hdiff k)).1]) hlim

end DennisMoreNormed

/-! ### Scalar & Matrix Specializations -/

section DennisMoreScalar

private noncomputable def scalarMulCLM (a : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a

private lemma scalarMulCLM_apply (a v : ℝ) : scalarMulCLM a v = a * v := by
  simp only [scalarMulCLM, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    mul_comm]

private lemma scalarUnitsEquiv_coe {a : ℝ} (ha : a ≠ 0) :
    ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) =
      scalarMulCLM a := by
  ext
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
    Units.val_mk0, scalarMulCLM_apply, mul_comm]

private lemma eventually_scalarMulCLM_step {g W : ℝ → ℝ} {x : ℕ → ℝ}
    (hstep : ∀ᶠ k in atTop, W (x k) * (x (k + 1) - x k) = -(g (x k))) :
    ∀ᶠ k in atTop, scalarMulCLM (W (x k)) (x (k + 1) - x k) = -(g (x k)) :=
  hstep.mono fun k hk ↦ by rw [scalarMulCLM_apply, hk]

/-- Scalar Dennis–Moré limit: for a 1D quasi-Newton iteration
`W (x k) * (x (k + 1) - x k) = -(g (x k))` converging to a simple root `xStar` of `g` with
`H = g'` and `W` continuous at `xStar`, the Dennis–Moré ratio converges to `|W xStar - H xStar|`.
-/
theorem tendsto_dennisMore_ratio_scalar
    {g H W : ℝ → ℝ} {xStar : ℝ} {x : ℕ → ℝ}
    (hg_deriv : HasDerivAt g (H xStar) xStar)
    (hH_cont : ContinuousAt H xStar) (hW_cont : ContinuousAt W xStar)
    (hg_zero : g xStar = 0) (hH_ne : H xStar ≠ 0)
    (hx_tend : Tendsto x atTop (𝓝 xStar)) (hx_ne : ∀ᶠ k in atTop, x k ≠ xStar)
    (hstep : ∀ᶠ k in atTop, W (x k) * (x (k + 1) - x k) = -(g (x k))) :
    Tendsto (fun k ↦ |(W (x k) - H (x k)) * (x (k + 1) - x k)| / |x (k + 1) - x k|)
      atTop (𝓝 |W xStar - H xStar|) := by
  have hstep_ne := eventually_quasiNewton_step_ne_zero
    (H := fun t ↦ scalarMulCLM (H t)) (B := fun k ↦ scalarMulCLM (W (x k)))
    hg_deriv.hasFDerivAt hg_zero (scalarUnitsEquiv_coe hH_ne) hx_tend hx_ne
    (eventually_scalarMulCLM_step hstep)
  refine (((hW_cont.tendsto.comp hx_tend).sub (hH_cont.tendsto.comp hx_tend)).abs).congr' ?_
  filter_upwards [hstep_ne] with k hsnk
  dsimp only [Function.comp_def]
  rw [abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hsnk)]

/-- **Failure of Q-superlinear convergence under a scalar Hessian gap**: if `W xStar ≠ H xStar`
in a 1D quasi-Newton iteration at a simple root `xStar`, then `x` cannot converge Q-superlinearly
to `xStar`. -/
theorem not_convergesQSuperlinearlyTo_of_scalar_hessian_gap
    {g H W : ℝ → ℝ} {xStar : ℝ} {x : ℕ → ℝ}
    (hg_deriv : HasDerivAt g (H xStar) xStar)
    (hH_cont : ContinuousAt H xStar) (hW_cont : ContinuousAt W xStar)
    (hg_zero : g xStar = 0) (hH_ne : H xStar ≠ 0)
    (hx_tend : Tendsto x atTop (𝓝 xStar)) (hx_ne : ∀ᶠ k in atTop, x k ≠ xStar)
    (hstep : ∀ᶠ k in atTop, W (x k) * (x (k + 1) - x k) = -(g (x k)))
    (hgap : W xStar ≠ H xStar) :
    ¬ ConvergesQSuperlinearlyTo x xStar := by
  intro hsup
  have hH_clm_cont : ContinuousAt (fun t ↦ scalarMulCLM (H t)) xStar :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp hH_cont
  have hdm_clm := (dennisMore_at_iter_iff_convergesQSuperlinearlyTo
    (H := fun t ↦ scalarMulCLM (H t)) (B := fun k ↦ scalarMulCLM (W (x k)))
    hg_deriv.hasFDerivAt hH_clm_cont hg_zero (scalarUnitsEquiv_coe hH_ne) hx_tend hx_ne
    (eventually_scalarMulCLM_step hstep)).mp hsup
  have h0 : |W xStar - H xStar| = 0 := tendsto_nhds_unique
    (tendsto_dennisMore_ratio_scalar hg_deriv hH_cont hW_cont hg_zero hH_ne hx_tend hx_ne hstep)
    (hdm_clm.congr fun k ↦ by
      simp only [sub_apply, scalarMulCLM_apply, Real.norm_eq_abs, sub_mul])
  exact hgap (sub_eq_zero.mp (abs_eq_zero.mp h0))

end DennisMoreScalar

section DennisMoreMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matrix Dennis–Moré characterization on `EuclideanSpace ℝ ι`**: for a matrix quasi-Newton
iteration `B k *ᵥ (x (k + 1) - x k) = -(g (x k))` converging to a nondegenerate zero `xStar`
of `g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` whose Fréchet derivative is
`(H xStar).toEuclideanLin.toContinuousLinearMap` with `IsUnit (H xStar).det` and `H` continuous
at `xStar`, `x` converges Q-superlinearly to `xStar` if and only if
`‖WithLp.toLp 2 ((B k - H (x k)) *ᵥ (x (k + 1) - x k))‖ / ‖x (k + 1) - x k‖ → 0`. -/
theorem dennisMore_matrix_iff_convergesQSuperlinearlyTo
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {H : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ}
    (hg_deriv : HasFDerivAt g (H xStar).toEuclideanLin.toContinuousLinearMap xStar)
    (hH_cont : ContinuousAt H xStar) (hg_zero : g xStar = 0)
    (hH_unit : IsUnit (H xStar).det)
    (hx_tend : Tendsto x atTop (𝓝 xStar)) (hx_ne : ∀ᶠ k in atTop, x k ≠ xStar)
    (hstep : ∀ᶠ k in atTop, B k *ᵥ (x (k + 1) - x k).ofLp = -(g (x k)).ofLp) :
    ConvergesQSuperlinearlyTo x xStar ↔
      Tendsto (fun k ↦
        ‖WithLp.toLp 2 ((B k - H (x k)) *ᵥ (x (k + 1) - x k).ofLp)‖ /
          ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  let HStar : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    ContinuousLinearEquiv.equivOfInverse
      (H xStar).toEuclideanLin.toContinuousLinearMap
      (H xStar)⁻¹.toEuclideanLin.toContinuousLinearMap
      (fun v ↦ WithLp.ofLp_injective 2 (by
        simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH_unit,
          Matrix.one_mulVec]))
      (fun v ↦ WithLp.ofLp_injective 2 (by
        simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH_unit,
          Matrix.one_mulVec]))
  let toCLM : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by
        ext v i
        simp only [Matrix.toEuclideanLin, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.add_mulVec, add_apply, WithLp.ofLp_add, Pi.add_apply]
      map_smul' := fun r M ↦ by
        ext v i
        simp only [Matrix.toEuclideanLin, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.smul_mulVec, RingHom.id_apply, FunLike.coe_smul,
          Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul] }
  have hH_clm_cont : ContinuousAt (fun z ↦ (H z).toEuclideanLin.toContinuousLinearMap) xStar :=
    (toCLM.continuous_of_finiteDimensional.continuousAt).comp hH_cont
  have hstep_clm : ∀ᶠ k in atTop,
      (B k).toEuclideanLin.toContinuousLinearMap (x (k + 1) - x k) = -(g (x k)) :=
    hstep.mono fun k hk ↦ WithLp.ofLp_injective 2 (by
      simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_neg] using hk)
  rw [dennisMore_at_iter_iff_convergesQSuperlinearlyTo (HStar := HStar)
    (H := fun z ↦ (H z).toEuclideanLin.toContinuousLinearMap)
    (B := fun k ↦ (B k).toEuclideanLin.toContinuousLinearMap)
    hg_deriv hH_clm_cont hg_zero rfl hx_tend hx_ne hstep_clm]
  refine tendsto_congr fun k ↦ ?_
  congr 2
  apply WithLp.ofLp_injective
  simp only [sub_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_sub, Matrix.sub_mulVec]

end DennisMoreMatrix

/-! ### Concrete Positive and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Positive Newton witness sequence: exact Newton iteration on `g(x) = x + x ^ 2` starting at
`x 0 = 1 / 4`, namely `x (k + 1) = x k - (x k + x k ^ 2) / (1 + 2 * x k)`. -/
@[expose] noncomputable def newtonWitnessSeq : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => let xk := newtonWitnessSeq k; xk - (xk + xk ^ 2) / (1 + 2 * xk)

/-- Initial value of `Optimization.newtonWitnessSeq`. -/
@[simp, grind =] lemma newtonWitnessSeq_zero : newtonWitnessSeq 0 = 1 / 4 := rfl

/-- Recurrence step of `Optimization.newtonWitnessSeq`. -/
@[simp, grind =] lemma newtonWitnessSeq_succ (k : ℕ) :
    newtonWitnessSeq (k + 1) =
      newtonWitnessSeq k - (newtonWitnessSeq k + newtonWitnessSeq k ^ 2) /
        (1 + 2 * newtonWitnessSeq k) := rfl

private lemma newton_step_algebra {t : ℝ} (ht : 1 + 2 * t ≠ 0) :
    t - (t + t ^ 2) / (1 + 2 * t) = t ^ 2 / (1 + 2 * t) := by
  rw [eq_div_iff ht, sub_mul, div_mul_cancel₀ _ ht]
  ring

private lemma newtonWitnessSeq_mem_Ioc (k : ℕ) :
    0 < newtonWitnessSeq k ∧ newtonWitnessSeq k ≤ 1 / 4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hden : 0 < 1 + 2 * newtonWitnessSeq k := by linarith [ih.1]
    rw [newtonWitnessSeq_succ, newton_step_algebra hden.ne']
    exact ⟨div_pos (sq_pos_of_pos ih.1) hden, (div_le_iff₀ hden).mpr (by nlinarith [ih.1, ih.2])⟩

private lemma newtonWitnessSeq_le_pow (k : ℕ) :
    newtonWitnessSeq k ≤ (1 / 4 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ⟨hpos, hle⟩ := newtonWitnessSeq_mem_Ioc k
    rw [newtonWitnessSeq_succ, newton_step_algebra (by linarith)]
    calc newtonWitnessSeq k ^ 2 / (1 + 2 * newtonWitnessSeq k)
        ≤ newtonWitnessSeq k ^ 2 := div_le_self (sq_nonneg _) (by linarith)
      _ = newtonWitnessSeq k * newtonWitnessSeq k := sq _
      _ ≤ (1 / 4) * (1 / 4 : ℝ) ^ (k + 1) := mul_le_mul hle ih hpos.le (by norm_num)
      _ = (1 / 4 : ℝ) ^ (k + 2) := by rw [← pow_succ']

/-- Positive witness: the exact Newton sequence `Optimization.newtonWitnessSeq` converges
Q-superlinearly to `0`. -/
theorem convergesQSuperlinearlyTo_newtonWitnessSeq :
    ConvergesQSuperlinearlyTo newtonWitnessSeq 0 := by
  have hlim : Tendsto newtonWitnessSeq atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (newtonWitnessSeq_mem_Ioc k).1.le) newtonWitnessSeq_le_pow
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  refine convergesQSuperlinearlyTo_of_eventually_le_mul_sq (C := 1) hlim
    (Eventually.of_forall fun k ↦ ?_)
  have ⟨hpos_k, _⟩ := newtonWitnessSeq_mem_Ioc k
  have ⟨hpos_s, _⟩ := newtonWitnessSeq_mem_Ioc (k + 1)
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos_s, Real.dist_eq, sub_zero, abs_of_pos hpos_k,
    one_mul, newtonWitnessSeq_succ, newton_step_algebra (by linarith)]
  exact div_le_self (sq_nonneg _) (by linarith)

/-- Positive witness: `Optimization.newtonWitnessSeq` has Dennis–Moré ratio tending to `0`. -/
theorem tendsto_dennisMore_newtonWitnessSeq :
    Tendsto (fun k ↦
      |((1 + 2 * newtonWitnessSeq k) - 1) *
        (newtonWitnessSeq (k + 1) - newtonWitnessSeq k)| /
        |newtonWitnessSeq (k + 1) - newtonWitnessSeq k|) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ t + t ^ 2
  let H : ℝ → ℝ := fun t ↦ 1 + 2 * t
  have hg_deriv : HasDerivAt g (H 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num [H])
  let HStar : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hHStar : (HStar : ℝ →L[ℝ] ℝ) = scalarMulCLM (H 0) := by
    ext
    simp only [HStar, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply,
      scalarMulCLM_apply, H, mul_zero, add_zero, one_mul]
  have hstep : ∀ᶠ k in atTop,
      scalarMulCLM (H (newtonWitnessSeq k)) (newtonWitnessSeq (k + 1) - newtonWitnessSeq k) =
        -(g (newtonWitnessSeq k)) :=
    Eventually.of_forall fun k ↦ by
      have hden : 1 + 2 * newtonWitnessSeq k ≠ 0 := by linarith [(newtonWitnessSeq_mem_Ioc k).1]
      rw [scalarMulCLM_apply, newtonWitnessSeq_succ, sub_sub_cancel_left, mul_neg,
        mul_div_cancel₀ _ hden]
  have hdm := (dennisMore_iff_convergesQSuperlinearlyTo
    (H := fun t ↦ scalarMulCLM (H t)) (B := fun k ↦ scalarMulCLM (H (newtonWitnessSeq k)))
    hg_deriv.hasFDerivAt (by norm_num [g]) hHStar convergesQSuperlinearlyTo_newtonWitnessSeq.tendsto
    (Eventually.of_forall fun k ↦ (newtonWitnessSeq_mem_Ioc k).1.ne') hstep).mp
    convergesQSuperlinearlyTo_newtonWitnessSeq
  refine hdm.congr fun k ↦ ?_
  have hnum : (scalarMulCLM (H (newtonWitnessSeq k)) - scalarMulCLM (H 0))
        (newtonWitnessSeq (k + 1) - newtonWitnessSeq k) =
      ((1 + 2 * newtonWitnessSeq k) - 1) * (newtonWitnessSeq (k + 1) - newtonWitnessSeq k) := by
    simp only [sub_apply, scalarMulCLM_apply, H]
    ring
  rw [hnum, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Sharpness witness sequence: Gauss–Newton iteration on
`j(u) = (1 / 2) * (u ^ 2 / 4 + 1) ^ 2 + (1 / 2) * u ^ 2` starting at `u 0 = 1 / 2`, namely
`u (k + 1) = u k - ((u k ^ 2 / 4 + 1) * (u k / 2) + u k) / (1 + (u k / 2) ^ 2)`. -/
@[expose] noncomputable def gaussNewtonWitnessSeq : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 =>
    let uk := gaussNewtonWitnessSeq k; uk - ((uk ^ 2 / 4 + 1) * (uk / 2) + uk) / (1 + (uk / 2) ^ 2)

/-- Initial value of `Optimization.gaussNewtonWitnessSeq`. -/
@[simp, grind =] lemma gaussNewtonWitnessSeq_zero : gaussNewtonWitnessSeq 0 = 1 / 2 := rfl

/-- Recurrence step of `Optimization.gaussNewtonWitnessSeq`. -/
@[simp, grind =] lemma gaussNewtonWitnessSeq_succ (k : ℕ) :
    gaussNewtonWitnessSeq (k + 1) =
      gaussNewtonWitnessSeq k -
        ((gaussNewtonWitnessSeq k ^ 2 / 4 + 1) * (gaussNewtonWitnessSeq k / 2) +
          gaussNewtonWitnessSeq k) / (1 + (gaussNewtonWitnessSeq k / 2) ^ 2) := rfl

private lemma gaussNewtonWitnessSeq_step_eq (k : ℕ) :
    gaussNewtonWitnessSeq (k + 1) =
      -(gaussNewtonWitnessSeq k / 2) *
        ((1 - gaussNewtonWitnessSeq k ^ 2 / 4) / (1 + gaussNewtonWitnessSeq k ^ 2 / 4)) := by
  have hden1 : 1 + (gaussNewtonWitnessSeq k / 2) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + gaussNewtonWitnessSeq k ^ 2 / 4 ≠ 0 := by positivity
  rw [gaussNewtonWitnessSeq_succ]
  field_simp [hden1, hden2]
  ring

private lemma abs_gaussNewtonWitnessSeq_step_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |-(u / 2) * ((1 - u ^ 2 / 4) / (1 + u ^ 2 / 4))| ≤ (1 / 2) * |u| := by
  have hsq : u ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq.mpr (show |u| ≤ |(1 / 2 : ℝ)| by
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    linarith
  have hfrac : |(1 - u ^ 2 / 4) / (1 + u ^ 2 / 4)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 - u ^ 2 / 4),
      abs_of_pos (by positivity : 0 < 1 + u ^ 2 / 4), div_le_one (by positivity)]
    nlinarith [sq_nonneg u]
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |u| / 2 * |(1 - u ^ 2 / 4) / (1 + u ^ 2 / 4)| ≤ |u| / 2 * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (1 / 2) * |u| := by ring

private lemma abs_gaussNewtonWitnessSeq_le_half (k : ℕ) : |gaussNewtonWitnessSeq k| ≤ 1 / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [gaussNewtonWitnessSeq_step_eq]
    linarith [abs_gaussNewtonWitnessSeq_step_le ih]

/-- Sharpness witness: every iterate of `Optimization.gaussNewtonWitnessSeq` is nonzero. -/
theorem gaussNewtonWitnessSeq_ne_zero (k : ℕ) : gaussNewtonWitnessSeq k ≠ 0 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsq : gaussNewtonWitnessSeq k ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq.mpr (show |gaussNewtonWitnessSeq k| ≤ |(1 / 2 : ℝ)| by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact abs_gaussNewtonWitnessSeq_le_half k)
      linarith
    rw [gaussNewtonWitnessSeq_step_eq]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ih two_ne_zero))
      (div_ne_zero (by linarith) (by positivity))

/-- Sharpness witness: `Optimization.gaussNewtonWitnessSeq` converges Q-linearly to `0` with
factor `1 / 2`. -/
theorem convergesQLinearlyTo_gaussNewtonWitnessSeq :
    ConvergesQLinearlyTo gaussNewtonWitnessSeq 0 (1 / 2) := by
  refine ⟨by norm_num, by norm_num, Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, gaussNewtonWitnessSeq_step_eq]
  exact abs_gaussNewtonWitnessSeq_step_le (abs_gaussNewtonWitnessSeq_le_half k)

private lemma hasDerivAt_gaussNewton_grad :
    HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 4 + 1) * (u / 2) + u)
      (1 + (0 / 2) ^ 2 + (1 / 2) * (0 ^ 2 / 4 + 1)) 0 := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 4 + 1) ((2 * (0 : ℝ) ^ (2 - 1)) / 4) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).add_const 1
  have h := (h1.fun_mul ((hasDerivAt_id (0 : ℝ)).div_const 2)).fun_add (hasDerivAt_id (0 : ℝ))
  exact h.congr_deriv (by norm_num)

private lemma gaussNewtonWitnessSeq_step_rel :
    ∀ᶠ k in atTop, (1 + (gaussNewtonWitnessSeq k / 2) ^ 2) *
      (gaussNewtonWitnessSeq (k + 1) - gaussNewtonWitnessSeq k) =
      -((gaussNewtonWitnessSeq k ^ 2 / 4 + 1) * (gaussNewtonWitnessSeq k / 2) +
        gaussNewtonWitnessSeq k) :=
  Eventually.of_forall fun k ↦ by
    have hden : 1 + (gaussNewtonWitnessSeq k / 2) ^ 2 ≠ 0 := by positivity
    rw [gaussNewtonWitnessSeq_succ]
    field_simp [hden]
    ring

/-- Sharpness witness: the Dennis–Moré ratio of `Optimization.gaussNewtonWitnessSeq` converges to
`1 / 2`, the exact second-order residual curvature gap `|W(0) - j''(0)|`. -/
theorem tendsto_dennisMore_gaussNewtonWitnessSeq :
    Tendsto (fun k ↦
      |((1 + (gaussNewtonWitnessSeq k / 2) ^ 2) -
          (1 + (gaussNewtonWitnessSeq k / 2) ^ 2 +
            (1 / 2) * (gaussNewtonWitnessSeq k ^ 2 / 4 + 1))) *
        (gaussNewtonWitnessSeq (k + 1) - gaussNewtonWitnessSeq k)| /
        |gaussNewtonWitnessSeq (k + 1) - gaussNewtonWitnessSeq k|)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlim := tendsto_dennisMore_ratio_scalar
    (g := fun u : ℝ ↦ (u ^ 2 / 4 + 1) * (u / 2) + u)
    (H := fun u : ℝ ↦ 1 + (u / 2) ^ 2 + (1 / 2) * (u ^ 2 / 4 + 1))
    (W := fun u : ℝ ↦ 1 + (u / 2) ^ 2) (xStar := 0)
    hasDerivAt_gaussNewton_grad (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    convergesQLinearlyTo_gaussNewtonWitnessSeq.tendsto
    (Eventually.of_forall gaussNewtonWitnessSeq_ne_zero) gaussNewtonWitnessSeq_step_rel
  convert hlim using 1
  norm_num

/-- Sharpness witness: `Optimization.gaussNewtonWitnessSeq` converges Q-linearly to `0` yet does
**not** converge Q-superlinearly to `0`. -/
theorem not_convergesQSuperlinearlyTo_gaussNewtonWitnessSeq :
    ¬ ConvergesQSuperlinearlyTo gaussNewtonWitnessSeq 0 :=
  not_convergesQSuperlinearlyTo_of_scalar_hessian_gap
    (g := fun u : ℝ ↦ (u ^ 2 / 4 + 1) * (u / 2) + u)
    (H := fun u : ℝ ↦ 1 + (u / 2) ^ 2 + (1 / 2) * (u ^ 2 / 4 + 1))
    (W := fun u : ℝ ↦ 1 + (u / 2) ^ 2) (xStar := 0)
    hasDerivAt_gaussNewton_grad (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    convergesQLinearlyTo_gaussNewtonWitnessSeq.tendsto
    (Eventually.of_forall gaussNewtonWitnessSeq_ne_zero) gaussNewtonWitnessSeq_step_rel
    (by norm_num)

end ConcreteWitnesses

end Optimization
