module

public import PaperLib.Analysis.FractionalSobolev.ResolventPDE

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# First-Order Gradient Regularity and Bounds for the Fractional Heat and Resolvent Kernels

Let `E` be a finite-dimensional real inner product space of dimension `N = Module.finrank ℝ E`
equipped with Lebesgue measure, and let `0 < s < 1` and `0 < η`. This module establishes `C¹`
regularity away from the origin, sharp gradient bounds, and global `L¹` gradient integrability
when `1 / 2 < s < 1` for the Gaussian heat kernel `TauCeti.heatKernel`, the subordinated heat
kernel `fracHeatKernel s t`, and the fractional resolvent kernel `fracResolventKernel s η`:

1. **Heat kernel first derivative**: exact Fréchet derivative
   `fderiv ℝ (TauCeti.heatKernel u) x = (-(2 * u)⁻¹ * TauCeti.heatKernel u x) • innerSL ℝ x`,
   exact operator norm `(2 * u)⁻¹ * ‖x‖ * TauCeti.heatKernel u x`, off-diagonal polynomial
   bounds `O(‖x‖^{-N - 1 - 2α} u^α)` for `α ≥ 0`, and on-diagonal bound `O(u^{-(N + 1) / 2})`.
2. **Fractional heat and resolvent kernel gradients**: `C¹(E \ {0})` differentiability of
   `fracHeatKernel s t` and `fracResolventKernel s η`, continuity of `fderiv` on `{0}ᶜ`,
   off-diagonal tail bound `O(‖x‖^{-N - 2s - 1})`, Riesz singular bound `O(‖x‖^{2s - 1 - N})`
   for `2s < N + 1`, and global `L¹(E)` integrability of `fderiv ℝ (fracResolventKernel s η)`
   when `1 / 2 < s < 1`.

## Main declarations

* `TauCeti.RealFracSobolev.hasFDerivAt_heatKernel`,
  `TauCeti.RealFracSobolev.fderiv_heatKernel`,
  `TauCeti.RealFracSobolev.norm_fderiv_heatKernel`,
  `TauCeti.RealFracSobolev.norm_fderiv_heatKernel_le_rpow_mul_norm_rpow`,
  `TauCeti.RealFracSobolev.norm_fderiv_heatKernel_onDiag_le`.
* `TauCeti.RealFracSobolev.hasFDerivAt_fracHeatKernel`,
  `TauCeti.RealFracSobolev.norm_fderiv_fracHeatKernel_tail_le`,
  `TauCeti.RealFracSobolev.norm_fderiv_fracHeatKernel_onDiag_le`.
* `TauCeti.RealFracSobolev.hasFDerivAt_fracResolventKernel`,
  `TauCeti.RealFracSobolev.differentiableAt_fracResolventKernel`,
  `TauCeti.RealFracSobolev.continuousOn_fderiv_fracResolventKernel`,
  `TauCeti.RealFracSobolev.exists_norm_fderiv_fracResolventKernel_tail_le`,
  `TauCeti.RealFracSobolev.exists_norm_fderiv_fracResolventKernel_riesz_le`,
  `TauCeti.RealFracSobolev.integrable_fderiv_fracResolventKernel`,
  `TauCeti.RealFracSobolev.integrable_norm_fderiv_fracResolventKernel`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Heat Kernel First Derivative -/

section HeatKernelGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact Fréchet derivative of the Gaussian heat kernel `TauCeti.heatKernel u` at `x : E`
(meaningful as a heat kernel for `0 < u`; the algebraic derivative identity holds for all `u`). -/
theorem hasFDerivAt_heatKernel (u : ℝ) (x : E) :
    HasFDerivAt (TauCeti.heatKernel u)
      ((-(2 * u)⁻¹ * TauCeti.heatKernel u x) • innerSL ℝ x) x := by
  set c : ℝ := (4 * π * u) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have heq : (TauCeti.heatKernel u : E → ℝ) =
      fun y ↦ c * Real.exp (-(4 * u)⁻¹ * ‖y‖ ^ 2) := funext fun y ↦ by
    dsimp only [c]; rw [TauCeti.heatKernel_apply]; congr 2; ring
  have hsq : HasFDerivAt (fun y : E ↦ -(4 * u)⁻¹ * ‖y‖ ^ 2)
      ((-(4 * u)⁻¹) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(4 * u)⁻¹)
  have hexp := (hsq.exp).const_mul c
  rw [← heq] at hexp
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hval : TauCeti.heatKernel u x = c * Real.exp (-(4 * u)⁻¹ * ‖x‖ ^ 2) := by
    dsimp only [c]; rw [TauCeti.heatKernel_apply]; congr 2; ring
  rw [hval]; ring

/-- Formula for `fderiv ℝ (TauCeti.heatKernel u) x`. -/
theorem fderiv_heatKernel (u : ℝ) (x : E) :
    fderiv ℝ (TauCeti.heatKernel u) x =
      (-(2 * u)⁻¹ * TauCeti.heatKernel u x) • innerSL ℝ x :=
  (hasFDerivAt_heatKernel u x).fderiv

/-- Exact operator norm of `fderiv ℝ (TauCeti.heatKernel u) x` for `0 < u`. -/
theorem norm_fderiv_heatKernel {u : ℝ} (hu : 0 < u) (x : E) :
    ‖fderiv ℝ (TauCeti.heatKernel u) x‖ = (2 * u)⁻¹ * ‖x‖ * TauCeti.heatKernel u x := by
  rw [fderiv_heatKernel u x, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (by positivity)), abs_of_pos (TauCeti.heatKernel_pos hu x),
    innerSL_apply_norm]
  ring

private lemma rpow_mul_exp_neg_le {m y : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y) :
    y ^ m * Real.exp (-y) ≤ (m + 1) ^ m := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp only [Real.rpow_zero, one_mul]; exact Real.exp_le_one_iff.mpr (by linarith)
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [Real.zero_rpow hm_pos.ne', zero_mul]; positivity
    · have hpow : (y / m) ^ m ≤ Real.exp y := calc
        (y / m) ^ m ≤ (Real.exp (y / m)) ^ m := Real.rpow_le_rpow (by positivity)
          ((Real.add_one_le_exp (y / m)).trans' (by linarith)) hm_pos.le
        _ = Real.exp y := by rw [← Real.exp_mul, div_mul_cancel₀ _ hm_pos.ne']
      refine le_trans ?_ (Real.rpow_le_rpow hm_pos.le (by linarith) hm_pos.le)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
      calc y ^ m = m ^ m * (y / m) ^ m := by
            rw [Real.div_rpow hy_pos.le hm_pos.le]
            field_simp [(Real.rpow_pos_of_pos hm_pos m).ne']
        _ ≤ m ^ m * Real.exp y := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Off-diagonal polynomial bound for `fderiv ℝ (TauCeti.heatKernel u) x`:
for `α ≥ 0`, `u > 0`, and `x ≠ 0`,
`‖fderiv ℝ (TauCeti.heatKernel u) x‖ ≤ C(N, α) * ‖x‖ ^ (-N - 1 - 2 * α) * u ^ α`. -/
theorem norm_fderiv_heatKernel_le_rpow_mul_norm_rpow {α u : ℝ} (hα : 0 ≤ α) (hu : 0 < u)
    {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (TauCeti.heatKernel u) x‖ ≤
      (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * 2⁻¹ *
        4 ^ ((Module.finrank ℝ E : ℝ) / 2 + α + 1) *
        ((Module.finrank ℝ E : ℝ) / 2 + α + 2) ^ ((Module.finrank ℝ E : ℝ) / 2 + α + 1) *
        ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 1 - 2 * α) * u ^ α := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set m : ℝ := N / 2 + α + 1
  set y : ℝ := ‖x‖ ^ 2 / (4 * u)
  have hbd := rpow_mul_exp_neg_le (by positivity : 0 ≤ m) (by positivity : 0 ≤ y)
  rw [show m + 1 = N / 2 + α + 2 by simp only [m]; ring] at hbd
  have hrew : ‖fderiv ℝ (TauCeti.heatKernel u) x‖ =
      (4 * π) ^ (-N / 2) * 2⁻¹ * 4 ^ m * ‖x‖ ^ (-N - 1 - 2 * α) * u ^ α *
        (y ^ m * Real.exp (-y)) := by
    rw [norm_fderiv_heatKernel hu x, TauCeti.heatKernel_apply,
      show -(Module.finrank ℝ E : ℝ) / 2 = -N / 2 by rfl,
      Real.mul_rpow (by positivity) hu.le, show -‖x‖ ^ 2 / (4 * u) = -y by simp [y]; ring]
    have hy_rpow : y ^ m = ‖x‖ ^ (N + 2 * α + 2) * (4 : ℝ) ^ (-m) * u ^ (-m) := by
      simp only [y]
      rw [Real.div_rpow (sq_nonneg _) (by positivity), div_eq_mul_inv,
        Real.mul_rpow zero_le_four hu.le, mul_inv, ← Real.rpow_neg zero_le_four,
        ← Real.rpow_neg hu.le, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
      push_cast; rw [show 2 * m = N + 2 * α + 2 by simp only [m]; ring, mul_assoc]
    have hu_comb : u⁻¹ * u ^ (-N / 2) = u ^ α * u ^ (-m) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu, ← Real.rpow_add hu]
      congr 1; simp only [m]; ring
    have h4_comb : (4 : ℝ) ^ m * (4 : ℝ) ^ (-m) = 1 := by
      rw [← Real.rpow_add four_pos, add_neg_cancel, Real.rpow_zero]
    have hx_comb : ‖x‖ ^ (-N - 1 - 2 * α) * ‖x‖ ^ (N + 2 * α + 2) = ‖x‖ := by
      rw [← Real.rpow_add hx_pos, show -N - 1 - 2 * α + (N + 2 * α + 2) = 1 by ring, Real.rpow_one]
    rw [hy_rpow]
    calc (2 * u)⁻¹ * ‖x‖ * ((4 * π) ^ (-N / 2) * u ^ (-N / 2) * Real.exp (-y))
        = (4 * π) ^ (-N / 2) * 2⁻¹ * ‖x‖ * (u⁻¹ * u ^ (-N / 2)) * Real.exp (-y) := by
          rw [mul_inv]; ring
      _ = (4 * π) ^ (-N / 2) * 2⁻¹ * (‖x‖ ^ (-N - 1 - 2 * α) * ‖x‖ ^ (N + 2 * α + 2)) *
            (u ^ α * u ^ (-m)) * (4 ^ m * 4 ^ (-m)) * Real.exp (-y) := by
          rw [hx_comb, hu_comb, h4_comb, mul_one]
      _ = _ := by ring
  rw [hrew]
  calc (4 * π) ^ (-N / 2) * 2⁻¹ * 4 ^ m * ‖x‖ ^ (-N - 1 - 2 * α) * u ^ α *
        (y ^ m * Real.exp (-y))
      ≤ (4 * π) ^ (-N / 2) * 2⁻¹ * 4 ^ m * ‖x‖ ^ (-N - 1 - 2 * α) * u ^ α *
          (N / 2 + α + 2) ^ m := by gcongr
    _ = _ := by ring

/-- On-diagonal upper bound for `fderiv ℝ (TauCeti.heatKernel u) x`:
for `u > 0` and all `x : E`,
`‖fderiv ℝ (TauCeti.heatKernel u) x‖ ≤
(4 * π) ^ (-N / 2) * (3 / 2) ^ (1 / 2) * u ^ (-(N + 1) / 2)`. -/
theorem norm_fderiv_heatKernel_onDiag_le {u : ℝ} (hu : 0 < u) (x : E) :
    ‖fderiv ℝ (TauCeti.heatKernel u) x‖ ≤
      (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) *
        u ^ (-((Module.finrank ℝ E : ℝ) + 1) / 2) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set y : ℝ := ‖x‖ ^ 2 / (4 * u)
  have hbd := rpow_mul_exp_neg_le (m := (1 / 2 : ℝ)) (by norm_num) (by positivity : 0 ≤ y)
  have hy_half : y ^ (1 / 2 : ℝ) = ‖x‖ / (2 * u ^ (1 / 2 : ℝ)) := by
    rw [← Real.sqrt_eq_rpow, show y = (‖x‖ / (2 * √u)) ^ 2 by
      simp only [y]; rw [div_pow, mul_pow, Real.sq_sqrt hu.le]; ring,
      Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow]
  have hu_pow : u⁻¹ * u ^ (1 / 2 : ℝ) * u ^ (-N / 2) = u ^ (-(N + 1) / 2) := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
  have hrew : ‖fderiv ℝ (TauCeti.heatKernel u) x‖ =
      (4 * π) ^ (-N / 2) * u ^ (-(N + 1) / 2) * (y ^ (1 / 2 : ℝ) * Real.exp (-y)) := by
    rw [norm_fderiv_heatKernel hu x, TauCeti.heatKernel_apply,
      show -(Module.finrank ℝ E : ℝ) / 2 = -N / 2 by rfl,
      Real.mul_rpow (by positivity) hu.le, show -‖x‖ ^ 2 / (4 * u) = -y by simp [y]; ring,
      hy_half, ← hu_pow]
    have hu_h : u ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    field_simp
  rw [hrew]
  calc (4 * π) ^ (-N / 2) * u ^ (-(N + 1) / 2) * (y ^ (1 / 2 : ℝ) * Real.exp (-y))
      ≤ (4 * π) ^ (-N / 2) * u ^ (-(N + 1) / 2) * ((1 / 2 : ℝ) + 1) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by norm_num; ring

end HeatKernelGrad

/-! ### 2. `fracHeatKernel` and `fracResolventKernel` `C¹(E \ {0})` Regularity and `L¹` Gradient -/

section KernelGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma half_norm_le_of_mem_ball {x₀ z : E} (hz : z ∈ ball x₀ (‖x₀‖ / 2)) :
    ‖x₀‖ / 2 ≤ ‖z‖ := by
  have hzx : ‖x₀ - z‖ < ‖x₀‖ / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hz
  linarith [norm_sub_norm_le x₀ z]

omit [FiniteDimensional ℝ E] in
private lemma measurable_heatKernel_uncurry :
    Measurable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) := by
  have heq : (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) =
      fun p : ℝ≥0 × E ↦ (4 * π * (p.1 : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 : ℝ))) := funext fun _ ↦ TauCeti.heatKernel_apply _ _
  rw [heq]
  have hu : Measurable (fun p : ℝ≥0 × E ↦ (p.1 : ℝ)) := measurable_subtype_coe.comp measurable_fst
  exact ((measurable_const.mul hu).pow_const _).mul (Real.continuous_exp.measurable.comp
    (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
      (measurable_const.mul hu)))

omit [FiniteDimensional ℝ E] in
private lemma integrable_heatKernel_fracSubordinatorMeasure_of_ne {s t : ℝ} (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    Integrable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) (fracSubordinatorMeasure s t) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have : IsProbabilityMeasure (fracSubordinatorMeasure s t) :=
    isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁ ht.le
  set C : ℝ := (4 * π) ^ (-N / 2) * 4 ^ (N / 2) * (N / 2 + 1) ^ (N / 2) * ‖x‖ ^ (-N)
  refine (integrable_const C).mono'
    (measurable_heatKernel_uncurry.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr
    (fracSubordinatorMeasure_singleton_zero hs₀ hs₁ ht)] with u hu
  have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
  rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hu_pos x).le, TauCeti.heatKernel_apply]
  set y : ℝ := ‖x‖ ^ 2 / (4 * (u : ℝ))
  have hy_pow : y ^ (N / 2) = ‖x‖ ^ N * (4 : ℝ) ^ (-N / 2) * (u : ℝ) ^ (-N / 2) := by
    simp only [y]
    rw [Real.div_rpow (sq_nonneg _) (by positivity), div_eq_mul_inv,
      Real.mul_rpow zero_le_four hu_pos.le, mul_inv, ← Real.rpow_neg zero_le_four,
      ← Real.rpow_neg hu_pos.le, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
    push_cast; rw [show (2 : ℝ) * (N / 2) = N by ring, neg_div, mul_assoc]
  have h4 : (4 : ℝ) ^ (N / 2) * (4 : ℝ) ^ (-N / 2) = 1 := by
    rw [← Real.rpow_add four_pos, show N / 2 + -N / 2 = 0 by ring, Real.rpow_zero]
  have hxN : ‖x‖ ^ (-N) * ‖x‖ ^ N = 1 := by
    rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
  calc (4 * π * (u : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (u : ℝ)))
      = (4 * π) ^ (-N / 2) * (4 ^ (N / 2) * 4 ^ (-N / 2)) * (‖x‖ ^ (-N) * ‖x‖ ^ N) *
          (u : ℝ) ^ (-N / 2) * Real.exp (-y) := by
        rw [h4, hxN, mul_one, mul_one, show -(Module.finrank ℝ E : ℝ) / 2 = -N / 2 by rfl,
          Real.mul_rpow (by positivity) hu_pos.le, show -‖x‖ ^ 2 / (4 * (u : ℝ)) = -y by
            simp [y]; ring]
    _ = (4 * π) ^ (-N / 2) * 4 ^ (N / 2) * ‖x‖ ^ (-N) * (y ^ (N / 2) * Real.exp (-y)) := by
        rw [hy_pow]; ring
    _ ≤ C := by
        have hbd := rpow_mul_exp_neg_le (div_nonneg hN_nn zero_le_two) (by positivity : 0 ≤ y)
        calc (4 * π) ^ (-N / 2) * 4 ^ (N / 2) * ‖x‖ ^ (-N) * (y ^ (N / 2) * Real.exp (-y))
            ≤ (4 * π) ^ (-N / 2) * 4 ^ (N / 2) * ‖x‖ ^ (-N) * (N / 2 + 1) ^ (N / 2) := by gcongr
          _ = C := by dsimp only [C]; ring

private lemma setIntegral_coe_Iic_fracSubordinatorMeasure_le {s t R : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (ht : 0 < t) (hR : 0 < R) :
    ∫ u : ℝ≥0 in {u : ℝ≥0 | (u : ℝ) ≤ R}, (u : ℝ) ∂(fracSubordinatorMeasure s t) ≤
      (1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹ * t * R ^ (1 - s) := by
  set μ := fracSubordinatorMeasure s t
  set S : Set ℝ≥0 := {u : ℝ≥0 | (u : ℝ) ≤ R}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  let f : ℝ≥0 → ℝ := S.indicator (fun u ↦ (u : ℝ))
  have hf_meas : Measurable f := measurable_subtype_coe.indicator hS_meas
  have hf_bdd : ∀ u : ℝ≥0, ‖f u‖ ≤ R := fun u ↦ by
    by_cases hu : u ∈ S
    · simp only [f, indicator_of_mem hu, Real.norm_of_nonneg u.coe_nonneg]; exact hu
    · simp only [f, indicator_of_notMem hu, norm_zero]; exact hR.le
  have hf_int : Integrable f μ := (integrable_const R).mono' hf_meas.aestronglyMeasurable
    (.of_forall hf_bdd)
  have hf_nn : 0 ≤ᵐ[μ] f := .of_forall fun u ↦ indicator_nonneg (fun v _ ↦ v.coe_nonneg) u
  have hlayer := (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn).trans
    (lintegral_eq_lintegral_meas_lt μ hf_nn hf_meas.aemeasurable)
  have hcut : ∫⁻ v in Ioi (0 : ℝ), μ {u : ℝ≥0 | v < f u} ≤
      ∫⁻ v in Ioo (0 : ℝ) R, ENNReal.ofReal ((1 - Real.exp (-1))⁻¹ * t * v ^ (-s)) := by
    have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) R ∪ Ici R := by
      ext v; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hv ↦ (lt_or_ge v R).imp (fun h ↦ ⟨hv, h⟩) id,
        fun h ↦ h.elim And.left (lt_of_lt_of_le hR)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) R) (Ici R) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    have hzero : ∫⁻ v in Ici R, μ {u : ℝ≥0 | v < f u} = 0 :=
      setLIntegral_eq_zero measurableSet_Ici fun v (hv : R ≤ v) ↦ by
        have hemp : {u : ℝ≥0 | v < f u} = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu ↦
          not_lt_of_ge ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hf_bdd u).trans hv)) hu
        simp [hemp]
    rw [hzero, add_zero]
    refine setLIntegral_mono' measurableSet_Ioo fun v hv ↦ ?_
    have hsub : {u : ℝ≥0 | v < f u} ⊆ {u : ℝ≥0 | v < (u : ℝ)} := fun u hu ↦ by
      by_cases huS : u ∈ S
      · simpa [f, huS] using hu
      · exfalso; simp [f, huS] at hu; linarith [hv.1]
    exact (measure_mono hsub).trans ((ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (fracSubordinatorMeasure_tail_le hs₀ hs₁.le ht hv.1)))
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hs1 : 0 < 1 - s := sub_pos.mpr hs₁
  have hrpow_int : IntegrableOn (fun v : ℝ ↦ (1 - Real.exp (-1))⁻¹ * t * v ^ (-s))
      (Ioo 0 R) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)).const_mul _
  have hrpow_eval : ∫ v in Ioo (0 : ℝ) R, (1 - Real.exp (-1))⁻¹ * t * v ^ (-s) =
      (1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹ * t * R ^ (1 - s) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith : -1 < -s)),
      Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero]
    ring_nf
  rw [← integral_indicator hS_meas]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlayer ▸ hcut.trans_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hrpow_int
    ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ by have : 0 < v := hv.1; positivity),
    hrpow_eval]

private lemma fracSubordinatorMeasure_eq_map {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) :
    fracSubordinatorMeasure s t =
      (fracSubordinatorMeasure s 1).map (Real.toNNReal (t ^ s⁻¹) * ·) := by
  set c : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
  have hc_val : (c : ℝ) = t ^ s⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun r : ℝ ↦ Real.exp (-r ^ s)) := by
    simpa using TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow
      (x := 1) zero_le_one hs₀.le hs₁
  rw [fracSubordinatorMeasure_def, fracSubordinatorMeasure_def,
    TauCeti.subordinatorMeasure_def, TauCeti.subordinatorMeasure_def]
  simp only [Real.toNNReal_one, NNReal.coe_one, one_mul, Real.coe_toNNReal t ht.le]
  rw [← TauCeti.bernsteinMeasure_comp_const_mul hcm c]
  refine TauCeti.eq_bernsteinMeasure _ ((TauCeti.representsLaplace_bernsteinMeasure
    ((TauCeti.isBernsteinFunction_rpow hs₀.le hs₁).isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
      ht.le |>.congr fun r _ ↦ by ring_nf)).congr fun r hr ↦ ?_)
  rw [Real.mul_rpow c.coe_nonneg hr, hc_val, ← Real.rpow_mul ht.le, inv_mul_cancel₀ hs₀.ne',
    Real.rpow_one]

private lemma integrableOn_mul_exp_neg_mul_Ioi {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-η * t)) (Ioi 0) volume := by
  have h2 : 0 < η / 2 := half_pos hη
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h2) 0).const_mul (2 * (η / 2)⁻¹)).mono'
    ((measurable_id.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_nonneg _))]
  have hbd : (η / 2 * t) * Real.exp (-(η / 2 * t)) ≤ 2 := by
    have h1 := rpow_mul_exp_neg_le zero_le_one (mul_nonneg h2.le ht.le)
    rw [Real.rpow_one] at h1; linarith
  calc t * Real.exp (-η * t)
      = (η / 2)⁻¹ * ((η / 2 * t) * (Real.exp (-(η / 2 * t)) * Real.exp (-(η / 2) * t))) := by
        rw [← Real.exp_add, show -(η / 2 * t) + -(η / 2) * t = -η * t by ring]
        field_simp [h2.ne']
    _ = (η / 2)⁻¹ * ((η / 2 * t) * Real.exp (-(η / 2 * t))) * Real.exp (-(η / 2) * t) := by ring
    _ ≤ (η / 2)⁻¹ * 2 * Real.exp (-(η / 2) * t) := by gcongr
    _ = 2 * (η / 2)⁻¹ * Real.exp (-(η / 2) * t) := by ring

omit [FiniteDimensional ℝ E] in
private lemma measurable_fracHeatKernel_time {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (z : E) :
    Measurable (fun t : ℝ ↦ fracHeatKernel s t z) := by
  let F : ℝ → ℝ≥0 → ℝ := fun t v ↦
    if 0 < t then TauCeti.heatKernel (t ^ s⁻¹ * (v : ℝ)) z else 0
  have hF_m : Measurable (Function.uncurry F) := by
    have htnn : Measurable (fun q : ℝ × ℝ≥0 ↦ Real.toNNReal (q.1 ^ s⁻¹ * (q.2 : ℝ))) :=
      ((measurable_fst.pow_const s⁻¹).mul
        (measurable_subtype_coe.comp measurable_snd)).real_toNNReal
    have heq_F : Function.uncurry F = fun q : ℝ × ℝ≥0 ↦
        if 0 < q.1 then
          TauCeti.heatKernel ((Real.toNNReal (q.1 ^ s⁻¹ * (q.2 : ℝ)) : ℝ≥0) : ℝ) z
        else 0 := funext fun ⟨t, v⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair, F]
      split_ifs with ht
      · rw [Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg ht.le _) v.coe_nonneg)]
      · rfl
    rw [heq_F]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_heatKernel_uncurry.comp (htnn.prodMk measurable_const)) measurable_const
  have heq_z : (fun t : ℝ ↦ fracHeatKernel s t z) =
      fun t ↦ ∫ v : ℝ≥0, F t v ∂(fracSubordinatorMeasure s 1) := funext fun t ↦ by
    by_cases ht : 0 < t
    · set c : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
      have hc_val : (c : ℝ) = t ^ s⁻¹ := Real.coe_toNNReal _ (by positivity)
      have hmg : Measurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) z) :=
        measurable_heatKernel_uncurry.comp (measurable_id.prodMk measurable_const)
      have hmap : Measurable (fun v : ℝ≥0 ↦ c * v) := measurable_const.mul measurable_id
      rw [fracHeatKernel_of_pos hs₀ hs₁ ht, fracSubordinatorMeasure_eq_map hs₀ hs₁.le ht]
      change ∫ u : ℝ≥0, TauCeti.heatKernel (u : ℝ) z
          ∂((fracSubordinatorMeasure s 1).map (fun v : ℝ≥0 ↦ c * v)) = _
      rw [integral_map hmap.aemeasurable hmg.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp [F, ht, hc_val]
    · simp [fracHeatKernel_of_not_pos (by tauto), F, ht]
  exact heq_z ▸ hF_m.stronglyMeasurable.integral_prod_right.measurable

private lemma aestronglyMeasurable_fderiv_heatKernel_subordinator {s t : ℝ} (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (ht : 0 < t) (x : E) :
    AEStronglyMeasurable (fun u : ℝ≥0 ↦ fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x)
      (fracSubordinatorMeasure s t) := by
  have hg_meas : Measurable (fun u : ℝ≥0 ↦
      (-(2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) x) • innerSL ℝ x) :=
    ((((measurable_subtype_coe.const_mul 2).inv.neg).mul
      (measurable_heatKernel_uncurry.comp (measurable_id.prodMk measurable_const))).smul_const _)
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr
    (fracSubordinatorMeasure_singleton_zero hs₀ hs₁ ht)] with u _
  exact (fderiv_heatKernel (u : ℝ) x).symm

/-- Fréchet differentiability of `fracHeatKernel s t` at every `x ≠ 0` for `0 < s < 1` and
`0 < t`. -/
theorem hasFDerivAt_fracHeatKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t)
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fracHeatKernel s t)
      (∫ u : ℝ≥0, fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x ∂(fracSubordinatorMeasure s t)) x := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set μ := fracSubordinatorMeasure s t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht.le
  set r : ℝ := ‖x‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hx)
  set A₀ : ℝ := (4 * π) ^ (-N / 2) * 2⁻¹ * 4 ^ (N / 2 + 0 + 1) *
    (N / 2 + 0 + 2) ^ (N / 2 + 0 + 1)
  have hA₀_nn : 0 ≤ A₀ := by positivity
  set B : ℝ := A₀ * r ^ (-N - 1 - 2 * 0)
  have hF_meas : ∀ᶠ z : E in 𝓝 x,
      AEStronglyMeasurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) z) μ :=
    .of_forall fun z ↦
      (measurable_heatKernel_uncurry.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have h0 : ∀ᵐ (u : ℝ≥0) ∂μ, u ≠ 0 :=
    compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)
  have h_bound : ∀ᵐ (u : ℝ≥0) ∂μ, ∀ z ∈ ball x r,
      ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) z‖ ≤ B := by
    filter_upwards [h0] with u hu z hz
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    have hz_ge : r ≤ ‖z‖ := half_norm_le_of_mem_ball hz
    have hbd := norm_fderiv_heatKernel_le_rpow_mul_norm_rpow (α := 0) le_rfl hu_pos
      (norm_pos_iff.mp (hr_pos.trans_le hz_ge))
    rw [Real.rpow_zero, mul_one] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_left ?_ hA₀_nn)
    exact Real.rpow_le_rpow_of_nonpos hr_pos hz_ge
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
  have h_diff : ∀ᵐ (u : ℝ≥0) ∂μ, ∀ z ∈ ball x r,
      HasFDerivAt (fun w : E ↦ TauCeti.heatKernel (u : ℝ) w)
        (fderiv ℝ (TauCeti.heatKernel (u : ℝ)) z) z :=
    .of_forall fun u z _ ↦
      (hasFDerivAt_heatKernel (u : ℝ) z).congr_fderiv (fderiv_heatKernel (u : ℝ) z).symm
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z (u : ℝ≥0) ↦ TauCeti.heatKernel (u : ℝ) z)
    (F' := fun z (u : ℝ≥0) ↦ fderiv ℝ (TauCeti.heatKernel (u : ℝ)) z)
    (ball_mem_nhds x hr_pos) hF_meas
    (integrable_heatKernel_fracSubordinatorMeasure_of_ne hs₀ hs₁.le ht hx)
    (aestronglyMeasurable_fderiv_heatKernel_subordinator hs₀ hs₁.le ht x)
    h_bound (integrable_const B) h_diff).congr_of_eventuallyEq
    (.of_forall fun z ↦ fracHeatKernel_of_pos hs₀ hs₁ ht z)

private lemma fderiv_fracHeatKernel_eq_smul {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t)
    {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fracHeatKernel s t) x =
      (∫ u : ℝ≥0, -(2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) x ∂(fracSubordinatorMeasure s t)) •
        innerSL ℝ x := by
  set μ := fracSubordinatorMeasure s t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht.le
  rw [(hasFDerivAt_fracHeatKernel hs₀ hs₁ ht hx).fderiv]
  have hcongr : (fun u : ℝ≥0 ↦ fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x) =ᵐ[μ]
      fun u : ℝ≥0 ↦ (-(2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) x) • innerSL ℝ x :=
    .of_forall fun u ↦ fderiv_heatKernel (u : ℝ) x
  rw [integral_congr_ae hcongr, integral_smul_const]

/-- Off-diagonal polynomial tail bound for `fderiv ℝ (fracHeatKernel s t) x`: for `0 < s < 1`,
there exists `C > 0` such that `‖fderiv ℝ (fracHeatKernel s t) x‖ ≤ C * t * ‖x‖ ^ (-N - 2s - 1)`
for all `t > 0` and `x ≠ 0`. -/
theorem norm_fderiv_fracHeatKernel_tail_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : E, x ≠ 0 →
      ‖fderiv ℝ (fracHeatKernel s t) x‖ ≤
        C * t * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hs1 : 0 < 1 - s := sub_pos.mpr hs₁
  have hc_exp : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set A₁ : ℝ := (4 * π) ^ (-N / 2) * 2⁻¹ * 4 ^ (N / 2 + 1 + 1) *
    (N / 2 + 1 + 2) ^ (N / 2 + 1 + 1)
  set A₀ : ℝ := (4 * π) ^ (-N / 2) * 2⁻¹ * 4 ^ (N / 2 + 0 + 1) *
    (N / 2 + 0 + 2) ^ (N / 2 + 0 + 1)
  refine ⟨A₁ * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹) + A₀ * (1 - Real.exp (-1))⁻¹,
    by positivity, fun t ht x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set R : ℝ := ‖x‖ ^ 2
  have hR_pos : 0 < R := sq_pos_of_pos hx_pos
  set μ := fracSubordinatorMeasure s t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht.le
  set S : Set ℝ≥0 := {u : ℝ≥0 | (u : ℝ) ≤ R}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  have h0 : ∀ᵐ (u : ℝ≥0) ∂μ, u ≠ 0 :=
    compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)
  have hint_D : Integrable (fun u : ℝ≥0 ↦ fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x) μ := by
    refine (integrable_const (A₀ * ‖x‖ ^ (-N - 1))).mono'
      (aestronglyMeasurable_fderiv_heatKernel_subordinator hs₀ hs₁.le ht x) ?_
    filter_upwards [h0] with u hu
    simpa [A₀, N, Real.rpow_zero] using norm_fderiv_heatKernel_le_rpow_mul_norm_rpow (α := 0)
      le_rfl (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)) hx
  have hint_norm := hint_D.norm
  have hnorm_le : ‖fderiv ℝ (fracHeatKernel s t) x‖ ≤
      (∫ u in S, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ) +
        (∫ u in Sᶜ, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ) := by
    rw [(hasFDerivAt_fracHeatKernel hs₀ hs₁ ht hx).fderiv]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_add_compl hS_meas hint_norm).symm
  have hint_uS : IntegrableOn (fun u : ℝ≥0 ↦ (u : ℝ)) S μ :=
    (integrableOn_const (C := R) (hs := measure_ne_top μ S)).mono'
      measurable_subtype_coe.aestronglyMeasurable.restrict
      ((ae_restrict_mem hS_meas).mono fun u hu ↦ by rw [Real.norm_of_nonneg u.coe_nonneg]; exact hu)
  have hI1 : ∫ u in S, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ ≤
      A₁ * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹) * t * ‖x‖ ^ (-N - 2 * s - 1) := by
    have hle : ∫ u in S, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ ≤
        A₁ * ‖x‖ ^ (-N - 3) * ∫ u in S, (u : ℝ) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae hint_norm.integrableOn (hint_uS.const_mul _) ?_
      filter_upwards [ae_restrict_of_ae h0] with u hu
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      have hbd := norm_fderiv_heatKernel_le_rpow_mul_norm_rpow (α := 1) zero_le_one hu_pos hx
      rw [Real.rpow_one, show -N - 1 - 2 * (1 : ℝ) = -N - 3 by ring] at hbd
      exact hbd.trans_eq (by ring)
    have hmom := setIntegral_coe_Iic_fracSubordinatorMeasure_le hs₀ hs₁ ht hR_pos
    have hpow_R : ‖x‖ ^ (-N - 3) * R ^ (1 - s) = ‖x‖ ^ (-N - 2 * s - 1) := by
      simp only [R, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    calc ∫ u in S, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ
        ≤ A₁ * ‖x‖ ^ (-N - 3) * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹ * t * R ^ (1 - s)) :=
          hle.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
      _ = A₁ * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹) * t * ‖x‖ ^ (-N - 2 * s - 1) := by
          rw [← hpow_R]; ring
  have hI2 : ∫ u in Sᶜ, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ ≤
      A₀ * (1 - Real.exp (-1))⁻¹ * t * ‖x‖ ^ (-N - 2 * s - 1) := by
    have hle : ∫ u in Sᶜ, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ ≤
        (μ Sᶜ).toReal * (A₀ * ‖x‖ ^ (-N - 1)) := by
      rw [← smul_eq_mul, ← measureReal_def, ← setIntegral_const]
      refine integral_mono_ae hint_norm.integrableOn (integrableOn_const (measure_ne_top μ _)) ?_
      filter_upwards [ae_restrict_of_ae h0] with u hu
      simpa [A₀, N, Real.rpow_zero] using norm_fderiv_heatKernel_le_rpow_mul_norm_rpow (α := 0)
        le_rfl (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)) hx
    have hSc : Sᶜ = {u : ℝ≥0 | R < (u : ℝ)} := by ext u; simp [S, not_le]
    have htail : (μ Sᶜ).toReal ≤ (1 - Real.exp (-1))⁻¹ * t * R ^ (-s) :=
      hSc ▸ fracSubordinatorMeasure_tail_le hs₀ hs₁.le ht hR_pos
    have hpow_R2 : R ^ (-s) * ‖x‖ ^ (-N - 1) = ‖x‖ ^ (-N - 2 * s - 1) := by
      simp only [R, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    calc ∫ u in Sᶜ, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ
        ≤ ((1 - Real.exp (-1))⁻¹ * t * R ^ (-s)) * (A₀ * ‖x‖ ^ (-N - 1)) :=
          hle.trans (mul_le_mul_of_nonneg_right htail (by positivity))
      _ = A₀ * (1 - Real.exp (-1))⁻¹ * t * ‖x‖ ^ (-N - 2 * s - 1) := by rw [← hpow_R2]; ring
  linarith

/-- On-diagonal upper bound for `fderiv ℝ (fracHeatKernel s t) x`: for `0 < s < 1`, there exists
`C > 0` such that `‖fderiv ℝ (fracHeatKernel s t) x‖ ≤ C * t ^ (-(N + 1) / (2 * s))` for all
`t > 0` and `x : E`. -/
theorem norm_fderiv_fracHeatKernel_onDiag_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : E,
      ‖fderiv ℝ (fracHeatKernel s t) x‖ ≤
        C * t ^ (-((Module.finrank ℝ E : ℝ) + 1) / (2 * s)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN1_pos : 0 < (N + 1) / 2 := by positivity
  set C₀ : ℝ := (4 * π) ^ (-N / 2) * (3 / 2 : ℝ) ^ (1 / 2 : ℝ)
  set C₁ : ℝ := C₀ * ((Real.Gamma ((N + 1) / 2))⁻¹ * s⁻¹ * Real.Gamma (((N + 1) / 2) / s))
  refine ⟨C₁, by positivity, fun t ht x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have hzero : fderiv ℝ (fracHeatKernel s t) (0 : E) = 0 := by
      by_cases hd : DifferentiableAt ℝ (fracHeatKernel s t) (0 : E)
      · have hneg : HasFDerivAt (fun y : E ↦ -y) (-ContinuousLinearMap.id ℝ E) (0 : E) :=
          (hasFDerivAt_id (0 : E)).neg
        have hd0 : HasFDerivAt (fracHeatKernel s t)
            (fderiv ℝ (fracHeatKernel s t) (0 : E)) (-(0 : E)) := by
          simpa using hd.hasFDerivAt
        have hcomp : HasFDerivAt (fracHeatKernel s t ∘ fun y : E ↦ -y)
            (-(fderiv ℝ (fracHeatKernel s t) (0 : E))) (0 : E) := by
          simpa using HasFDerivAt.comp (0 : E) hd0 hneg
        rw [show (fracHeatKernel s t ∘ fun y : E ↦ -y) = fracHeatKernel s t from
          funext (fracHeatKernel_neg s t)] at hcomp
        have heq := hcomp.fderiv.symm.trans hd.hasFDerivAt.fderiv
        ext v
        have hv := ContinuousLinearMap.ext_iff.mp heq v
        simp only [neg_apply, zero_apply] at hv ⊢
        linarith
      · exact fderiv_zero_of_not_differentiableAt hd
    rw [hzero, norm_zero]; positivity
  · set μ := fracSubordinatorMeasure s t
    have : IsProbabilityMeasure μ := isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht.le
    have h0 : ∀ᵐ (u : ℝ≥0) ∂μ, u ≠ 0 :=
      compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)
    have hint_base : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ (-((N + 1) / 2))) μ := by
      refine ⟨(measurable_subtype_coe.pow_const _).aestronglyMeasurable, ?_⟩
      dsimp only [HasFiniteIntegral]
      rw [show (∫⁻ u : ℝ≥0, ‖(u : ℝ) ^ (-((N + 1) / 2))‖ₑ ∂μ) =
          ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-((N + 1) / 2))) ∂μ from
          lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg u.coe_nonneg _),
        lintegral_rpow_neg_fracSubordinatorMeasure_eq hs₀ hs₁.le ht hN1_pos]
      exact ENNReal.ofReal_lt_top
    have hint_rpow := hint_base.const_mul C₀
    have hpt : ∀ {u : ℝ≥0}, u ≠ 0 →
        ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ≤ C₀ * (u : ℝ) ^ (-((N + 1) / 2)) :=
      fun {u} hu ↦ by
        have hbd := norm_fderiv_heatKernel_onDiag_le (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)) x
        refine hbd.trans_eq ?_
        dsimp only [C₀, N]
        rw [show -((Module.finrank ℝ E : ℝ) + 1) / 2 = -(((Module.finrank ℝ E : ℝ) + 1) / 2) by
          ring]
    have hint_D : Integrable (fun u : ℝ≥0 ↦ fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x) μ :=
      hint_rpow.mono' (aestronglyMeasurable_fderiv_heatKernel_subordinator hs₀ hs₁.le ht x)
        (h0.mono fun _ hu ↦ hpt hu)
    have h_eval : ∫ u : ℝ≥0, (u : ℝ) ^ (-((N + 1) / 2)) ∂μ =
        (Real.Gamma ((N + 1) / 2))⁻¹ * s⁻¹ * Real.Gamma (((N + 1) / 2) / s) *
          t ^ (-((N + 1) / 2) / s) := by
      have hnn : 0 ≤ᵐ[μ] fun u : ℝ≥0 ↦ (u : ℝ) ^ (-((N + 1) / 2)) :=
        .of_forall fun u ↦ Real.rpow_nonneg u.coe_nonneg _
      rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
        ofReal_integral_eq_lintegral_ofReal hint_base hnn,
        lintegral_rpow_neg_fracSubordinatorMeasure_eq hs₀ hs₁.le ht hN1_pos,
        ENNReal.toReal_ofReal (by positivity)]
    calc ‖fderiv ℝ (fracHeatKernel s t) x‖
        ≤ ∫ u : ℝ≥0, ‖fderiv ℝ (TauCeti.heatKernel (u : ℝ)) x‖ ∂μ := by
          rw [(hasFDerivAt_fracHeatKernel hs₀ hs₁ ht hx).fderiv]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ≥0, C₀ * (u : ℝ) ^ (-((N + 1) / 2)) ∂μ :=
          integral_mono_ae hint_D.norm hint_rpow (h0.mono fun _ hu ↦ hpt hu)
      _ = C₁ * t ^ (-(N + 1) / (2 * s)) := by
          rw [integral_const_mul, h_eval, show -((N + 1) / 2) / s = -(N + 1) / (2 * s) by ring]
          dsimp only [C₁]; ring

private lemma aestronglyMeasurable_fderiv_fracHeatKernel_time {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {x : E} (hx : x ≠ 0) :
    AEStronglyMeasurable (fun t : ℝ ↦ fderiv ℝ (fracHeatKernel s t) x)
      (volume.restrict (Ioi 0)) := by
  let F : ℝ → ℝ≥0 → ℝ := fun t v ↦
    if 0 < t then -(2 * (t ^ s⁻¹ * (v : ℝ)))⁻¹ * TauCeti.heatKernel (t ^ s⁻¹ * (v : ℝ)) x else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have htv : Measurable (fun q : ℝ × ℝ≥0 ↦ q.1 ^ s⁻¹ * (q.2 : ℝ)) :=
      (measurable_fst.pow_const s⁻¹).mul (measurable_subtype_coe.comp measurable_snd)
    have heq_F : Function.uncurry F = fun q : ℝ × ℝ≥0 ↦
        if 0 < q.1 then
          -(2 * (q.1 ^ s⁻¹ * (q.2 : ℝ)))⁻¹ *
            TauCeti.heatKernel ((Real.toNNReal (q.1 ^ s⁻¹ * (q.2 : ℝ)) : ℝ≥0) : ℝ) x
        else 0 := funext fun ⟨t, v⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair, F]
      split_ifs with ht
      · rw [Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg ht.le _) v.coe_nonneg)]
      · rfl
    rw [heq_F]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (((htv.const_mul 2).inv.neg).mul
        (measurable_heatKernel_uncurry.comp (htv.real_toNNReal.prodMk measurable_const)))
      measurable_const
  have hsc_meas : Measurable (fun t : ℝ ↦ ∫ v : ℝ≥0, F t v ∂(fracSubordinatorMeasure s 1)) :=
    (hF_meas.stronglyMeasurable.integral_prod_right (ν := fracSubordinatorMeasure s 1)).measurable
  refine (hsc_meas.smul_const (innerSL ℝ x)).aestronglyMeasurable.restrict.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [fderiv_fracHeatKernel_eq_smul hs₀ hs₁ ht hx]
  congr 1
  set c : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
  have hc_val : (c : ℝ) = t ^ s⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hmeas_g : Measurable (fun u : ℝ≥0 ↦
      -(2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) x) :=
    ((measurable_subtype_coe.const_mul 2).inv.neg).mul
      (measurable_heatKernel_uncurry.comp (measurable_id.prodMk measurable_const))
  have hmap : Measurable (fun v : ℝ≥0 ↦ c * v) := measurable_const.mul measurable_id
  rw [fracSubordinatorMeasure_eq_map hs₀ hs₁.le ht]
  change (∫ v : ℝ≥0, F t v ∂fracSubordinatorMeasure s 1) =
    ∫ u : ℝ≥0, -(2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) x
      ∂((fracSubordinatorMeasure s 1).map (fun v : ℝ≥0 ↦ c * v))
  rw [integral_map hmap.aemeasurable hmeas_g.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [F]; rw [ite_eq_left_iff.mpr (fun h ↦ (h ht).elim), NNReal.coe_mul, hc_val]

private lemma aestronglyMeasurable_exp_smul_fderiv_fracHeatKernel {s η : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {x : E} (hx : x ≠ 0) :
    AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x)
      (volume.restrict (Ioi 0)) :=
  ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable.restrict).smul
    (aestronglyMeasurable_fderiv_fracHeatKernel_time hs₀ hs₁ hx)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_exp_smul_fderiv_fracHeatKernel_le {s η C₂' r t : ℝ} (hC₂' : 0 ≤ C₂')
    (hr : 0 < r) (ht : 0 < t)
    (htail : ∀ t' : ℝ, 0 < t' → ∀ z : E, z ≠ 0 →
      ‖fderiv ℝ (fracHeatKernel s t') z‖ ≤
        C₂' * t' * ‖z‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1))
    (hs₀ : 0 < s) {z : E} (hz : r ≤ ‖z‖) :
    ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) z‖ ≤
      C₂' * r ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) * (t * Real.exp (-η * t)) := by
  have hpow : ‖z‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) ≤
      r ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) :=
    Real.rpow_le_rpow_of_nonpos hr hz
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-η * t) * ‖fderiv ℝ (fracHeatKernel s t) z‖
      ≤ Real.exp (-η * t) *
          (C₂' * t * ‖z‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1)) :=
        mul_le_mul_of_nonneg_left
          (htail t ht z (norm_pos_iff.mp (hr.trans_le hz))) (Real.exp_nonneg _)
    _ ≤ Real.exp (-η * t) *
          (C₂' * t * r ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1)) := by
        gcongr
    _ = C₂' * r ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) * (t * Real.exp (-η * t)) := by ring

/-- Fréchet differentiability of `fracResolventKernel s η` at every `x ≠ 0` for `0 < s < 1` and
`0 < η`, with derivative `∫ t in Ioi 0, exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x`. -/
theorem hasFDerivAt_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fracResolventKernel s η)
      (∫ t in Ioi (0 : ℝ), Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x) x := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set r : ℝ := ‖x‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hx)
  obtain ⟨C₂, _, htail_k⟩ := exists_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  obtain ⟨C₂', hC₂'_pos, htail_dk⟩ := norm_fderiv_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  set μ_t : Measure ℝ := volume.restrict (Ioi 0)
  have hF_meas : ∀ᶠ z : E in 𝓝 x,
      AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-η * t) * fracHeatKernel s t z) μ_t :=
    .of_forall fun z ↦
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (measurable_fracHeatKernel_time hs₀ hs₁ z)).aestronglyMeasurable.restrict
  have hF_int : Integrable (fun t : ℝ ↦ Real.exp (-η * t) * fracHeatKernel s t x) μ_t := by
    refine ((integrableOn_mul_exp_neg_mul_Ioi hη).const_mul (C₂ * ‖x‖ ^ (-N - 2 * s))).mono'
      hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x))]
    calc Real.exp (-η * t) * fracHeatKernel s t x
        ≤ Real.exp (-η * t) * (C₂ * t * ‖x‖ ^ (-N - 2 * s)) :=
          mul_le_mul_of_nonneg_left (htail_k t ht x hx) (Real.exp_nonneg _)
      _ = C₂ * ‖x‖ ^ (-N - 2 * s) * (t * Real.exp (-η * t)) := by ring
  set B : ℝ := C₂' * r ^ (-N - 2 * s - 1)
  have h_bound : ∀ᵐ t ∂μ_t, ∀ z ∈ ball x r,
      ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) z‖ ≤ B * (t * Real.exp (-η * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    exact norm_exp_smul_fderiv_fracHeatKernel_le hC₂'_pos.le hr_pos ht htail_dk hs₀
      (half_norm_le_of_mem_ball hz)
  have h_diff : ∀ᵐ t ∂μ_t, ∀ z ∈ ball x r,
      HasFDerivAt (fun w : E ↦ Real.exp (-η * t) * fracHeatKernel s t w)
        (Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) z) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le (half_norm_le_of_mem_ball hz))
    exact (hasFDerivAt_fracHeatKernel hs₀ hs₁ ht hz_ne).differentiableAt.hasFDerivAt.const_mul
      (Real.exp (-η * t))
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z (t : ℝ) ↦ Real.exp (-η * t) * fracHeatKernel s t z)
    (F' := fun z (t : ℝ) ↦ Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) z)
    (ball_mem_nhds x hr_pos) hF_meas hF_int
    (aestronglyMeasurable_exp_smul_fderiv_fracHeatKernel hs₀ hs₁ hx) h_bound
    ((integrableOn_mul_exp_neg_mul_Ioi hη).const_mul B) h_diff).congr_of_eventuallyEq
    (.of_forall fun z ↦ fracResolventKernel_of_pos hs₀ hs₁ hη z)

/-- Differentiability of `fracResolventKernel s η` at every `x ≠ 0` for `0 < s < 1` and `0 < η`. -/
theorem differentiableAt_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fracResolventKernel s η) x :=
  (hasFDerivAt_fracResolventKernel hs₀ hs₁ hη hx).differentiableAt

/-- Continuity of `fderiv ℝ (fracResolventKernel s η)` on `{0}ᶜ` for `0 < s < 1` and `0 < η`. -/
theorem continuousOn_fderiv_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) :
    ContinuousOn (fderiv ℝ (fracResolventKernel s η)) ({(0 : E)}ᶜ) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  intro x₀ hx₀
  set r : ℝ := ‖x₀‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hx₀)
  obtain ⟨C₂', hC₂'_pos, htail_dk⟩ := norm_fderiv_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  set μ_t : Measure ℝ := volume.restrict (Ioi 0)
  have hfderiv_eq : ∀ z ∈ ball x₀ r, fderiv ℝ (fracResolventKernel s η) z =
      ∫ t : ℝ, Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) z ∂μ_t := fun z hz ↦
    (hasFDerivAt_fracResolventKernel hs₀ hs₁ hη
      (norm_pos_iff.mp (hr_pos.trans_le (half_norm_le_of_mem_ball hz)))).fderiv
  have hcont_ball : ContinuousAt (fun z : E ↦
      ∫ t : ℝ, Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) z ∂μ_t) x₀ := by
    set B : ℝ := C₂' * r ^ (-N - 2 * s - 1)
    refine continuousAt_of_dominated (bound := fun t : ℝ ↦ B * (t * Real.exp (-η * t))) ?_ ?_
      ((integrableOn_mul_exp_neg_mul_Ioi hη).const_mul B) ?_
    · filter_upwards [ball_mem_nhds x₀ hr_pos] with z hz
      exact aestronglyMeasurable_exp_smul_fderiv_fracHeatKernel hs₀ hs₁
        (norm_pos_iff.mp (hr_pos.trans_le (half_norm_le_of_mem_ball hz)))
    · filter_upwards [ball_mem_nhds x₀ hr_pos] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact norm_exp_smul_fderiv_fracHeatKernel_le hC₂'_pos.le hr_pos ht htail_dk hs₀
        (half_norm_le_of_mem_ball hz)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hsc_cont : ContinuousAt (fun z : E ↦
          ∫ u : ℝ≥0, -(2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) z
            ∂(fracSubordinatorMeasure s t)) x₀ := by
        set μ := fracSubordinatorMeasure s t
        have : IsProbabilityMeasure μ :=
          isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht.le
        set A₀ : ℝ := (4 * π) ^ (-N / 2) * 2⁻¹ * 4 ^ (N / 2 + 0 + 1) *
          (N / 2 + 0 + 2) ^ (N / 2 + 0 + 1)
        have h0 : ∀ᵐ (u : ℝ≥0) ∂μ, u ≠ 0 :=
          compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)
        refine continuousAt_of_dominated (bound := fun _ : ℝ≥0 ↦ A₀ * r ^ (-N - 2)) ?_ ?_
          (integrable_const _) ?_
        · filter_upwards with z
          exact (((measurable_subtype_coe.const_mul 2).inv.neg).mul
            (measurable_heatKernel_uncurry.comp
              (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        · filter_upwards [ball_mem_nhds x₀ hr_pos] with z hz
          filter_upwards [h0] with u hu
          have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
          have hz_ge : r ≤ ‖z‖ := half_norm_le_of_mem_ball hz
          have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hz_ge)
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
          have hbd := norm_fderiv_heatKernel_le_rpow_mul_norm_rpow (α := 0) le_rfl hu_pos hz_ne
          rw [Real.rpow_zero, mul_one, norm_fderiv_heatKernel hu_pos z] at hbd
          rw [Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_nonneg (inv_nonneg.mpr (by positivity)),
            abs_of_pos (TauCeti.heatKernel_pos hu_pos z)]
          have hle_z : (2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) z ≤ A₀ * ‖z‖ ^ (-N - 2) := by
            refine le_of_mul_le_mul_right ?_ hz_pos
            calc (2 * (u : ℝ))⁻¹ * TauCeti.heatKernel (u : ℝ) z * ‖z‖
                = (2 * (u : ℝ))⁻¹ * ‖z‖ * TauCeti.heatKernel (u : ℝ) z := by ring
              _ ≤ A₀ * ‖z‖ ^ (-N - 1) := by simpa [A₀, N] using hbd
              _ = A₀ * ‖z‖ ^ (-N - 2) * ‖z‖ := by
                  rw [show (-N - 1 : ℝ) = -N - 2 + 1 by ring, Real.rpow_add hz_pos,
                    Real.rpow_one]; ring
          exact hle_z.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr_pos hz_ge
              (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]))
            (by positivity))
        · filter_upwards [h0] with u hu
          have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
          exact ((TauCeti.contDiff_heatKernel (u : ℝ) (k := 1)).continuous.continuousAt.const_mul
            (-(2 * (u : ℝ))⁻¹))
      have hfd_cont : ContinuousAt (fun z : E ↦ fderiv ℝ (fracHeatKernel s t) z) x₀ := by
        refine (hsc_cont.smul (innerSL ℝ (E := E)).continuous.continuousAt).congr ?_
        filter_upwards [ball_mem_nhds x₀ hr_pos] with z hz
        exact (fderiv_fracHeatKernel_eq_smul hs₀ hs₁ ht
          (norm_pos_iff.mp (hr_pos.trans_le (half_norm_le_of_mem_ball hz)))).symm
      exact (continuousAt_const (y := Real.exp (-η * t))).smul hfd_cont
  exact (hcont_ball.congr (eventually_nhds_iff.mpr ⟨ball x₀ r,
    fun z hz ↦ (hfderiv_eq z hz).symm, isOpen_ball, mem_ball_self hr_pos⟩)).continuousWithinAt

/-- Off-diagonal polynomial tail bound for `fderiv ℝ (fracResolventKernel s η) x`: for
`0 < s < 1` and `0 < η`, there exists `K₁ > 0` such that
`‖fderiv ℝ (fracResolventKernel s η) x‖ ≤ K₁ * ‖x‖ ^ (-N - 2 * s - 1)` for all `x ≠ 0`. -/
theorem exists_norm_fderiv_fracResolventKernel_tail_le {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ x : E, x ≠ 0 →
      ‖fderiv ℝ (fracResolventKernel s η) x‖ ≤
        K₁ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨C₂, hC₂_pos, htail⟩ := norm_fderiv_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  refine ⟨C₂ * η ^ (-2 : ℝ), by positivity, fun x hx ↦ ?_⟩
  rw [(hasFDerivAt_fracResolventKernel hs₀ hs₁ hη hx).fderiv]
  set μ_t : Measure ℝ := volume.restrict (Ioi 0)
  have hint_t : Integrable (fun t : ℝ ↦ Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x)
      μ_t := by
    refine ((integrableOn_mul_exp_neg_mul_Ioi hη).const_mul (C₂ * ‖x‖ ^ (-N - 2 * s - 1))).mono'
      (aestronglyMeasurable_exp_smul_fderiv_fracHeatKernel hs₀ hs₁ hx) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact norm_exp_smul_fderiv_fracHeatKernel_le hC₂_pos.le (norm_pos_iff.mpr hx) ht htail hs₀
      le_rfl
  have heval : ∫ t in Ioi (0 : ℝ), t * Real.exp (-η * t) = η ^ (-2 : ℝ) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := η) two_pos hη
    have hg2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hg2, mul_one, one_div, Real.inv_rpow hη.le, ← Real.rpow_neg hη.le] at h1
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans h1
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, show -η * t = -(η * t) by ring]
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), C₂ * ‖x‖ ^ (-N - 2 * s - 1) * (t * Real.exp (-η * t)) :=
        setIntegral_mono_on hint_t.norm
          ((integrableOn_mul_exp_neg_mul_Ioi hη).const_mul _) measurableSet_Ioi fun t ht ↦
          norm_exp_smul_fderiv_fracHeatKernel_le hC₂_pos.le (norm_pos_iff.mpr hx) ht htail hs₀
            le_rfl
    _ = C₂ * η ^ (-2 : ℝ) * ‖x‖ ^ (-N - 2 * s - 1) := by
        rw [integral_const_mul, heval]; ring

/-- Local Riesz singular gradient bound for `fracResolventKernel`: when `0 < s < 1`,
`2 * s < dim E + 1`, and `0 < η`, there exists `K₂ > 0` such that
`‖fderiv ℝ (fracResolventKernel s η) x‖ ≤ K₂ * ‖x‖ ^ (2 * s - 1 - dim E)` for all `x ≠ 0`. -/
theorem exists_norm_fderiv_fracResolventKernel_riesz_le {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < (Module.finrank ℝ E : ℝ) + 1) (hη : 0 < η) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ x : E, x ≠ 0 →
      ‖fderiv ℝ (fracResolventKernel s η) x‖ ≤
        K₂ * ‖x‖ ^ (2 * s - 1 - (Module.finrank ℝ E : ℝ)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨C₁, hC₁_pos, honDiag⟩ := norm_fderiv_fracHeatKernel_onDiag_le (E := E) hs₀ hs₁
  obtain ⟨C₂, hC₂_pos, htail⟩ := norm_fderiv_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  have hexp_lt : -(N + 1) / (2 * s) < -1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hden_pos : 0 < (N + 1) / (2 * s) - 1 := by
    have : 1 < (N + 1) / (2 * s) := (one_lt_div (by positivity)).mpr hN
    linarith
  refine ⟨C₂ / 2 + C₁ / ((N + 1) / (2 * s) - 1), by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set T : ℝ := ‖x‖ ^ (2 * s)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hx_pos _
  rw [(hasFDerivAt_fracResolventKernel hs₀ hs₁ hη hx).fderiv]
  have hint_norm : IntegrableOn
      (fun t : ℝ ↦ ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖) (Ioi 0) volume := by
    refine ((integrableOn_mul_exp_neg_mul_Ioi hη).const_mul (C₂ * ‖x‖ ^ (-N - 2 * s - 1))).mono'
      (aestronglyMeasurable_exp_smul_fderiv_fracHeatKernel hs₀ hs₁ hx).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_norm]
    exact norm_exp_smul_fderiv_fracHeatKernel_le hC₂_pos.le hx_pos ht htail hs₀ le_rfl
  have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) T ∪ Ici T := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun ht ↦ (lt_or_ge t T).imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim And.left (lt_of_lt_of_le hT_pos)⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) T) (Ici T) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hnorm_le : ‖∫ t in Ioi (0 : ℝ), Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖ ≤
      (∫ t in Ioo (0 : ℝ) T, ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖) +
        (∫ t in Ici T, ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖) := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    conv_lhs => rw [hsplit]
    exact setIntegral_union hdisj measurableSet_Ici
      (hint_norm.mono_set Ioo_subset_Ioi_self) (hint_norm.mono_set (Ici_subset_Ioi.mpr hT_pos))
  have hI1 : ∫ t in Ioo (0 : ℝ) T, ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖ ≤
      (C₂ / 2) * ‖x‖ ^ (2 * s - 1 - N) := by
    have ht_int : IntegrableOn (fun t : ℝ ↦ C₂ * ‖x‖ ^ (-N - 2 * s - 1) * t) (Ioo 0 T) volume :=
      IntegrableOn.congr_fun (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := (1 : ℝ))
        hT_pos).mpr (by norm_num)).const_mul _) (fun t _ ↦ by rw [Real.rpow_one]) measurableSet_Ioo
    refine (setIntegral_mono_on (hint_norm.mono_set Ioo_subset_Ioi_self) ht_int measurableSet_Ioo
      fun t ht ↦ ?_).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-η * t) * ‖fderiv ℝ (fracHeatKernel s t) x‖
          ≤ 1 * (C₂ * t * ‖x‖ ^ (-N - 2 * s - 1)) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])) (htail t ht.1 x hx)
              (norm_nonneg _) zero_le_one
        _ = C₂ * ‖x‖ ^ (-N - 2 * s - 1) * t := by ring
    · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT_pos.le, integral_id, zero_pow two_ne_zero, sub_zero,
        show T ^ 2 = ‖x‖ ^ (4 * s) by
          simp only [T, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; ring]
      calc C₂ * ‖x‖ ^ (-N - 2 * s - 1) * (‖x‖ ^ (4 * s) / 2)
          = (C₂ / 2) * (‖x‖ ^ (-N - 2 * s - 1) * ‖x‖ ^ (4 * s)) := by ring
        _ = (C₂ / 2) * ‖x‖ ^ (2 * s - 1 - N) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hI2 : ∫ t in Ici T, ‖Real.exp (-η * t) • fderiv ℝ (fracHeatKernel s t) x‖ ≤
      (C₁ / ((N + 1) / (2 * s) - 1)) * ‖x‖ ^ (2 * s - 1 - N) := by
    rw [integral_Ici_eq_integral_Ioi]
    refine (setIntegral_mono_on (hint_norm.mono_set (Ioi_subset_Ioi hT_pos.le))
      ((integrableOn_Ioi_rpow_of_lt hexp_lt hT_pos).const_mul C₁) measurableSet_Ioi
      fun t ht ↦ ?_).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-η * t) * ‖fderiv ℝ (fracHeatKernel s t) x‖
          ≤ 1 * (C₁ * t ^ (-(N + 1) / (2 * s))) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hT_pos.trans ht]))
              (honDiag t (hT_pos.trans ht) x) (norm_nonneg _) zero_le_one
        _ = C₁ * t ^ (-(N + 1) / (2 * s)) := one_mul _
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt hT_pos,
        show T ^ (-(N + 1) / (2 * s) + 1) = ‖x‖ ^ (2 * s - 1 - N) by
          simp only [T, ← Real.rpow_mul hx_pos.le]; congr 1; field_simp [hs₀.ne']; ring]
      have hden_eq : -(-(N + 1) / (2 * s) + 1) = (N + 1) / (2 * s) - 1 := by ring
      rw [neg_div, ← div_neg, hden_eq]; ring
  linarith

/-- Global `L¹` integrability of `fderiv ℝ (fracResolventKernel s η)` when `1 / 2 < s < 1` and
`0 < η`. -/
theorem integrable_fderiv_fracResolventKernel {s η : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (hη : 0 < η) :
    Integrable (fderiv ℝ (fracResolventKernel s η : E → ℝ)) volume := by
  have hs_pos : 0 < s := by linarith
  rcases subsingleton_or_nontrivial E with _ | _
  · have heq : (fderiv ℝ (fracResolventKernel s η : E → ℝ)) = 0 := by
      ext x v; simp [Subsingleton.elim v 0]
    rw [heq]; exact integrable_zero _ _ _
  · set N : ℝ := (Module.finrank ℝ E : ℝ)
    have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr Module.finrank_pos
    have hN : 2 * s < N + 1 := by linarith
    have hmeas : Measurable (fderiv ℝ (fracResolventKernel s η : E → ℝ)) :=
      (continuousOn_fderiv_fracResolventKernel hs_pos hs₁ hη).measurable_of_countable_compl
        (by rw [compl_compl]; exact countable_singleton (0 : E))
    rw [← integrableOn_univ]
    have hcover : (univ : Set E) = ball (0 : E) 2 ∪ (closedBall (0 : E) 1)ᶜ := by
      ext x; simp only [mem_univ, mem_union, mem_ball_zero_iff, mem_compl_iff,
        mem_closedBall_zero_iff, not_le, true_iff]
      rcases lt_or_ge ‖x‖ 2 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rw [hcover, integrableOn_union]
    obtain ⟨K₁, _, htail⟩ := exists_norm_fderiv_fracResolventKernel_tail_le (E := E) hs_pos hs₁ hη
    obtain ⟨K₂, _, hriesz⟩ :=
      exists_norm_fderiv_fracResolventKernel_riesz_le (E := E) hs_pos hs₁ hN hη
    constructor
    · refine ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) (R := 2)
        (by linarith : -N < 2 * s - 1 - N)).const_mul K₂).mono'
        hmeas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))]
        with x hx0
      exact hriesz x hx0
    · refine (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) one_pos).mpr
        (by linarith : -N - 2 * s - 1 < -N)).const_mul K₁).mono'
        hmeas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
      have hx1 : 1 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
      exact htail x (norm_pos_iff.mp (zero_lt_one.trans hx1))

/-- Global `L¹` integrability of `x ↦ ‖fderiv ℝ (fracResolventKernel s η) x‖` when
`1 / 2 < s < 1` and `0 < η`. -/
theorem integrable_norm_fderiv_fracResolventKernel {s η : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (hη : 0 < η) :
    Integrable (fun x : E ↦ ‖fderiv ℝ (fracResolventKernel s η : E → ℝ) x‖) volume :=
  (integrable_fderiv_fracResolventKernel hs₀ hs₁ hη).norm

end KernelGrad

end TauCeti.RealFracSobolev
