module

public import PaperLib.Probability.StochasticProcess.BifractionalBrownian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Houdré–Villa Lower Increment Bound for Bifractional Brownian Motion

This module establishes the lower increment second-moment bound of Houdré and Villa (2003) for
bifractional Brownian motion with parameters `0 < H ≤ 1` and `0 < K ≤ 1`:

1. `ProbabilityTheory.le_bifbmCov_increment`:
   `2 ^ (-K) * |t - s| ^ (2 * H * K) ≤ bifbmCov H K t t + bifbmCov H K s s - 2 * bifbmCov H K s t`
   for all `s t : ℝ≥0`.
2. `ProbabilityTheory.IsBifractionalBrownianMotion.le_integral_sub_sq`:
   `2 ^ (-K) * |t - s| ^ (2 * H * K) ≤ ∫ ω, (X t ω - X s ω) ^ 2 ∂P` for any bifractional
   Brownian motion `X` with parameters `0 < H ≤ 1` and `0 < K ≤ 1`.
3. `ProbabilityTheory.not_le_bifbmCov_increment_two_half`: sharpness counterexample showing that
   the lower increment bound fails at `(H, K) = (2, 1 / 2)` (`H > 1`).

## Main declarations

* `ProbabilityTheory.le_bifbmCov_increment`
* `ProbabilityTheory.IsBifractionalBrownianMotion.le_integral_sub_sq`
* `ProbabilityTheory.not_le_bifbmCov_increment_two_half`
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Real

namespace ProbabilityTheory

/-! ### Houdré–Villa lower increment bound for `bifbmCov` -/

section IncrementLowerBound

private lemma bifbm_unit_lower_ineq {K : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ (1 - K) * (1 + x ^ 2) ^ K ≤
      1 + x ^ (2 * K) + (2 : ℝ) ^ (-K) * (1 - x) ^ (2 * K) := by
  have h1K_le : 1 - K ≤ (2 : ℝ) ^ (-K) := by
    have h_exp : 1 - K ≤ Real.exp (-K) := by linarith [Real.add_one_le_exp (-K)]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp_pow : Real.exp (-K) ≤ (2 : ℝ) ^ (-K) := by
      rw [Real.rpow_neg zero_le_two, ← Real.exp_one_rpow (-K), Real.rpow_neg (Real.exp_pos 1).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
        (Real.rpow_le_rpow zero_le_two h2_le_e hK0.le)
    exact h_exp.trans hexp_pow
  have hconc_tan (w : ℝ) (hw : 0 ≤ w) : w ^ K ≤ 1 + K * (w - 1) := by
    rcases hw.eq_or_lt with rfl | hw_pos
    · rw [Real.zero_rpow hK0.ne']
      linarith
    · by_cases hw1 : w = 1
      · simp [hw1]
      · have hderiv_f : ∀ u ∈ Ioi (0 : ℝ),
            HasDerivAt (fun z : ℝ ↦ 1 + K * (z - 1) - z ^ K) (K - K * u ^ (K - 1)) u :=
          fun u hu ↦ by
            have hd1 : HasDerivAt (fun z : ℝ ↦ 1 + K * (z - 1)) K u := by
              simpa using (((hasDerivAt_id u).sub_const 1).const_mul K).const_add 1
            exact hd1.sub (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hu).ne'))
        rcases lt_trichotomy w 1 with hlt | rfl | hgt
        · have hanti : AntitoneOn (fun z : ℝ ↦ 1 + K * (z - 1) - z ^ K) (Icc w 1) :=
            antitoneOn_of_deriv_nonpos (convex_Icc w 1)
              (ContinuousOn.sub (by fun_prop)
                (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
                  Or.inl (hw_pos.trans_le hz.1).ne'))
              (fun z hz ↦
                (hderiv_f z (hw_pos.trans_le
                  (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
              fun z hz ↦ by
                rw [interior_Icc] at hz
                have hz' := Set.mem_Ioo.mp hz
                rw [(hderiv_f z (hw_pos.trans hz'.1)).deriv]
                have hpow_ge : 1 ≤ z ^ (K - 1) := by
                  simpa using Real.rpow_le_rpow_of_nonpos (hw_pos.trans hz'.1) hz'.2.le
                    (sub_nonpos.mpr hK1)
                nlinarith
          have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
          simp at hle
          linarith
        · exact absurd rfl hw1
        · have hmono : MonotoneOn (fun z : ℝ ↦ 1 + K * (z - 1) - z ^ K) (Icc 1 w) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 1 w)
              (ContinuousOn.sub (by fun_prop)
                (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
                  Or.inl (zero_lt_one.trans_le hz.1).ne'))
              (fun z hz ↦
                (hderiv_f z
                  (zero_lt_one.trans_le
                    (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
              fun z hz ↦ by
                rw [interior_Icc] at hz
                have hz' := Set.mem_Ioo.mp hz
                rw [(hderiv_f z (zero_lt_one.trans hz'.1)).deriv]
                have hpow_le : z ^ (K - 1) ≤ 1 := by
                  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz'.1.le (sub_nonpos.mpr hK1)
                nlinarith
          have hle := hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
          simp at hle
          linarith
  have hrewrite : (2 : ℝ) ^ (1 - K) * (1 + x ^ 2) ^ K = 2 * ((1 + x ^ 2) / 2) ^ K := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_sub two_pos, Real.rpow_one]
    ring
  have h2K_bound : (2 : ℝ) ^ (1 - K) * (1 + x ^ 2) ^ K ≤ 2 - K * (1 - x ^ 2) := by
    rw [hrewrite]
    linarith [hconc_tan ((1 + x ^ 2) / 2) (by positivity)]
  rcases le_total K (1 / 2) with hK_half | hK_half
  · have hx_sq_le : x ^ 2 ≤ x ^ (2 * K) := by
      rw [← Real.rpow_natCast x 2]
      exact Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by positivity) (by norm_num; linarith)
    have h_half_pow : ((1 + x ^ 2) / 2) ^ K ≤ ((1 + x ^ (2 * K)) / 2) ^ K :=
      Real.rpow_le_rpow (by positivity) (by linarith) hK0.le
    have h_tan2 := hconc_tan ((1 + x ^ (2 * K)) / 2) (by positivity)
    have hsubadd : 1 - x ^ (2 * K) ≤ (1 - x) ^ (2 * K) := by
      have h1 := Real.rpow_add_le_add_rpow hx0 (sub_nonneg.mpr hx1) (by positivity : 0 ≤ 2 * K)
        (by linarith)
      rw [add_sub_cancel, Real.one_rpow] at h1
      linarith
    have hstep1 : (2 : ℝ) ^ (1 - K) * (1 + x ^ 2) ^ K ≤
        1 + x ^ (2 * K) + (1 - K) * (1 - x ^ (2 * K)) := by
      rw [hrewrite]
      linarith
    have hstep2 : (1 - K) * (1 - x ^ (2 * K)) ≤ (2 : ℝ) ^ (-K) * (1 - x) ^ (2 * K) :=
      mul_le_mul h1K_le hsubadd (sub_nonneg.mpr (Real.rpow_le_one hx0 hx1 (by positivity)))
        (Real.rpow_nonneg zero_le_two _)
    linarith
  · suffices hmid : 1 - x ^ (2 * K) - K * (1 - x ^ 2) ≤ (2 : ℝ) ^ (-K) * (1 - x) ^ (2 * K) by
      linarith
    rcases hx0.eq_or_lt with rfl | hx_pos
    · simp [Real.zero_rpow (by positivity : 2 * K ≠ 0)]
      linarith
    · rcases hx1.eq_or_lt with rfl | hx_lt
      · simp only [Real.one_rpow, sub_self, one_pow, mul_zero]
        positivity
      · let ψ : ℝ → ℝ := fun k ↦ 1 - x ^ (2 * k) - k * (1 - x ^ 2)
        have hψ_deriv (k : ℝ) :
            HasDerivAt ψ (-2 * x ^ (2 * k) * Real.log x - (1 - x ^ 2)) k := by
          have hd1 : HasDerivAt (fun z : ℝ ↦ x ^ (2 * z))
              (x ^ (2 * k) * Real.log x * 2) k :=
            (((hasDerivAt_id k).const_mul 2).const_rpow (a := x) hx_pos).congr_deriv (by
              simp only [id_eq]
              ring)
          have hd2 : HasDerivAt (fun z : ℝ ↦ z * (1 - x ^ 2)) (1 - x ^ 2) k := by
            simpa using (hasDerivAt_id k).mul_const (1 - x ^ 2)
          refine ((hd1.const_sub 1).sub hd2).congr_deriv ?_
          ring
        have hlogx : Real.log x < 0 := Real.log_neg hx_pos hx_lt
        have hhalf_neg : -2 * x * Real.log x - (1 - x ^ 2) ≤ 0 := by
          let η : ℝ → ℝ := fun y ↦ (-2 * y) * Real.log y - (1 - y ^ 2)
          have hη_deriv : ∀ y ∈ Ioi (0 : ℝ),
              HasDerivAt η (2 * (y - 1 - Real.log y)) y := fun y hy ↦ by
            have hy0 : (y : ℝ) ≠ 0 := (Set.mem_Ioi.mp hy).ne'
            have hd1 : HasDerivAt (fun z : ℝ ↦ (-2 * z) * Real.log z)
                ((-2 * 1) * Real.log y + (-2 * y) * y⁻¹) y :=
              ((hasDerivAt_id y).const_mul (-2)).mul (Real.hasDerivAt_log hy0)
            have hd2 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-(2 * y)) y := by
              simpa using ((hasDerivAt_pow 2 y).const_sub 1)
            refine (hd1.sub hd2).congr_deriv ?_
            field_simp [hy0]
            ring
          have hη_mono : MonotoneOn η (Icc x 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc x 1)
              (ContinuousOn.sub
                ((continuousOn_const.mul continuousOn_id).mul
                  (Real.continuousOn_log.mono fun y hy ↦ (hx_pos.trans_le hy.1).ne'))
                (by fun_prop))
              (fun y hy ↦
                (hη_deriv y
                  (hx_pos.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
              fun y hy ↦ by
                rw [interior_Icc] at hy
                have hy' := Set.mem_Ioo.mp hy
                rw [(hη_deriv y (hx_pos.trans hy'.1)).deriv]
                linarith [Real.log_le_sub_one_of_pos (hx_pos.trans hy'.1)]
          have hle := hη_mono ⟨le_rfl, hx_lt.le⟩ ⟨hx_lt.le, le_rfl⟩ hx_lt.le
          have hη1 : η 1 = 0 := by simp [η]
          dsimp [η] at hle
          linarith
        have hψ_anti : AntitoneOn ψ (Icc (1 / 2) 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
            (fun k _ ↦ (hψ_deriv k).continuousAt.continuousWithinAt)
            (fun k _ ↦ (hψ_deriv k).differentiableAt.differentiableWithinAt) fun k hk ↦ ?_
          rw [interior_Icc] at hk
          have hk' := Set.mem_Ioo.mp hk
          rw [(hψ_deriv k).deriv]
          have hpow_ge : x ^ (2 * k) ≤ x := by
            conv_rhs => rw [← Real.rpow_one x]
            exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt.le (by linarith [hk'.1])
          nlinarith [mul_nonneg (sub_nonneg.mpr hpow_ge) (neg_nonneg.mpr hlogx.le)]
        have hψ_le : ψ K ≤ ψ (1 / 2) :=
          hψ_anti ⟨le_rfl, by norm_num⟩ ⟨hK_half, hK1⟩ hK_half
        have hψ_half : ψ (1 / 2) = (1 / 2 : ℝ) * (1 - x) ^ 2 := by
          dsimp [ψ]
          rw [show 2 * (1 / 2 : ℝ) = 1 by ring, Real.rpow_one]
          ring
        have hhalf_le : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-K) := by
          rw [one_div, Real.rpow_neg zero_le_two]
          have h2le : (2 : ℝ) ^ K ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hK1
          exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _) h2le
        have hsq_le : (1 - x) ^ 2 ≤ (1 - x) ^ (2 * K) := by
          rw [← Real.rpow_natCast (1 - x) 2]
          exact Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hx1) (by linarith)
            (by positivity) (by norm_num; linarith)
        have hprod : (1 / 2 : ℝ) * (1 - x) ^ 2 ≤ (2 : ℝ) ^ (-K) * (1 - x) ^ (2 * K) :=
          mul_le_mul hhalf_le hsq_le (sq_nonneg _) (Real.rpow_nonneg zero_le_two _)
        exact hψ_le.trans (hψ_half.trans_le hprod)

private lemma le_bifbmCov_increment_of_le {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) {a b : ℝ≥0} (hab : a ≤ b) :
    (2 : ℝ) ^ (-K) * |(b : ℝ) - (a : ℝ)| ^ (2 * H * K) ≤
      bifbmCov H K b b + bifbmCov H K a a - 2 * bifbmCov H K a b := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg b) with hb0 | hb_pos
  · have ha0 : (a : ℝ) = 0 :=
      le_antisymm ((NNReal.coe_le_coe.mpr hab).trans hb0.symm.le) a.coe_nonneg
    simp only [bifbmCov_apply, ← hb0, ha0, sub_self, abs_zero,
      Real.zero_rpow (by positivity : 2 * H * K ≠ 0),
      Real.zero_rpow (by positivity : 2 * H ≠ 0)]
    linarith
  · have h2pow : 2 * (2 : ℝ) ^ (-K) = (2 : ℝ) ^ (1 - K) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-K) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-K) by norm_num,
        ← Real.rpow_add two_pos, sub_eq_add_neg]
    have h2sub : (2 : ℝ) ^ (1 - K) - (2 : ℝ) ^ (-K) = (2 : ℝ) ^ (-K) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_neg zero_le_two]
      ring
    let u : ℝ := (a : ℝ) / (b : ℝ)
    have hu0 : 0 ≤ u := div_nonneg a.coe_nonneg hb_pos.le
    have hu1 : u ≤ 1 := (div_le_one hb_pos).mpr (NNReal.coe_le_coe.mpr hab)
    let x : ℝ := u ^ H
    have hx0 : 0 ≤ x := Real.rpow_nonneg hu0 H
    have hx1 : x ≤ 1 := Real.rpow_le_one hu0 hu1 hH0.le
    have h1_sub_x : (1 - x) ^ (2 * K) ≤ (1 - u) ^ (2 * H * K) := by
      have hsuper : x ^ H⁻¹ + (1 - x) ^ H⁻¹ ≤ (x + (1 - x)) ^ H⁻¹ := by
        have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ H⁻¹) :=
          convexOn_rpow ((one_le_inv₀ hH0).mpr hH1)
        have h1 := hconv.2 (show (1 : ℝ) ∈ Ici (0 : ℝ) from zero_le_one)
          (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
          hx0 (sub_nonneg.mpr hx1) (by ring)
        have h2 := hconv.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
          (show (1 : ℝ) ∈ Ici (0 : ℝ) from zero_le_one)
          hx0 (sub_nonneg.mpr hx1) (by ring)
        simp only [smul_eq_mul, Real.one_rpow,
          Real.zero_rpow (inv_ne_zero hH0.ne'), mul_zero, zero_add, add_zero, mul_one] at h1 h2
        rw [add_sub_cancel, Real.one_rpow]
        linarith
      rw [add_sub_cancel, Real.one_rpow] at hsuper
      have hxu : x ^ H⁻¹ = u := by
        dsimp [x]
        rw [← Real.rpow_mul hu0, mul_inv_cancel₀ hH0.ne', Real.rpow_one]
      rw [hxu] at hsuper
      have hpow2H : ((1 - x) ^ H⁻¹) ^ (2 * H) ≤ (1 - u) ^ (2 * H) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hx1) _) (by linarith) (by positivity)
      rw [← Real.rpow_mul (sub_nonneg.mpr hx1),
        show H⁻¹ * (2 * H) = 2 by field_simp [hH0.ne']] at hpow2H
      have hpowK := Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hx1) 2) hpow2H hK0.le
      rwa [← Real.rpow_mul (sub_nonneg.mpr hx1), ← Real.rpow_mul (sub_nonneg.mpr hu1)] at hpowK
    have hx2 : x ^ 2 = u ^ (2 * H) := by
      dsimp [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]
      norm_num [mul_comm]
    have hx2K : x ^ (2 * K) = u ^ (2 * H * K) := by
      dsimp [x]
      rw [← Real.rpow_mul hu0, ← mul_assoc, mul_comm H 2]
    have hunit_u : (2 : ℝ) ^ (1 - K) * (u ^ (2 * H) + 1) ^ K ≤
        1 + u ^ (2 * H * K) + (2 : ℝ) ^ (-K) * (1 - u) ^ (2 * H * K) := by
      have h := bifbm_unit_lower_ineq hK0 hK1 hx0 hx1
      rw [hx2, hx2K, add_comm 1 (u ^ (2 * H))] at h
      exact h.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left h1_sub_x (Real.rpow_nonneg zero_le_two _)) _)
    have ha_eq : (a : ℝ) = u * (b : ℝ) := (div_mul_cancel₀ _ hb_pos.ne').symm
    have hba_eq : (b : ℝ) - (a : ℝ) = (1 - u) * (b : ℝ) := by rw [ha_eq]; ring
    rw [bifbmCov_self hH0.ne' hK0.ne' b, bifbmCov_self hH0.ne' hK0.ne' a, bifbmCov_apply,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), hba_eq, ha_eq,
      Real.mul_rpow hu0 hb_pos.le, Real.mul_rpow hu0 hb_pos.le,
      Real.mul_rpow (sub_nonneg.mpr hu1) hb_pos.le, ← add_one_mul,
      Real.mul_rpow (add_nonneg (Real.rpow_nonneg hu0 _) zero_le_one)
        (Real.rpow_nonneg hb_pos.le _),
      ← Real.rpow_mul hb_pos.le, ← mul_assoc]
    have hscaled := mul_le_mul_of_nonneg_right hunit_u
      (Real.rpow_nonneg hb_pos.le (2 * H * K))
    have h2pow_eq : 2 * ((2 : ℝ) ^ (-K) *
        ((u ^ (2 * H) + 1) ^ K * (b : ℝ) ^ (2 * H * K) -
          (1 - u) ^ (2 * H * K) * (b : ℝ) ^ (2 * H * K))) =
        (2 : ℝ) ^ (1 - K) * (u ^ (2 * H) + 1) ^ K * (b : ℝ) ^ (2 * H * K) -
          (2 : ℝ) ^ (1 - K) * (1 - u) ^ (2 * H * K) * (b : ℝ) ^ (2 * H * K) := by
      rw [← h2pow]
      ring
    have hsub_b : ((2 : ℝ) ^ (1 - K) - (2 : ℝ) ^ (-K)) * (1 - u) ^ (2 * H * K) *
        (b : ℝ) ^ (2 * H * K) =
        (2 : ℝ) ^ (-K) * (1 - u) ^ (2 * H * K) * (b : ℝ) ^ (2 * H * K) := by
      rw [h2sub]
    rw [h2pow_eq]
    ring_nf at hscaled hsub_b ⊢
    linarith

/-- **Lower increment bound for `bifbmCov`** (Houdré–Villa 2003): for `0 < H ≤ 1` and
`0 < K ≤ 1`,
`2 ^ (-K) * |t - s| ^ (2 * H * K) ≤ bifbmCov H K t t + bifbmCov H K s s - 2 * bifbmCov H K s t`.
-/
theorem le_bifbmCov_increment {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) (s t : ℝ≥0) :
    (2 : ℝ) ^ (-K) * |(t : ℝ) - (s : ℝ)| ^ (2 * H * K) ≤
      bifbmCov H K t t + bifbmCov H K s s - 2 * bifbmCov H K s t := by
  rcases le_total s t with hst | hts
  · exact le_bifbmCov_increment_of_le hH0 hH1 hK0 hK1 hst
  · rw [abs_sub_comm, add_comm (bifbmCov H K t t), bifbmCov_symm H K s t]
    exact le_bifbmCov_increment_of_le hH0 hH1 hK0 hK1 hts

/-- **Lower increment second-moment bound for bifractional Brownian motion**: for any
`IsBifractionalBrownianMotion H K X P` with `0 < H ≤ 1` and `0 < K ≤ 1`,
`2 ^ (-K) * |t - s| ^ (2 * H * K) ≤ ∫ ω, (X t ω - X s ω) ^ 2 ∂P`. -/
theorem IsBifractionalBrownianMotion.le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H K : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsBifractionalBrownianMotion H K X P)
    (hH0 : 0 < H) (hH1 : H ≤ 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (s t : ℝ≥0) :
    (2 : ℝ) ^ (-K) * |(t : ℝ) - (s : ℝ)| ^ (2 * H * K) ≤ ∫ ω, (X t ω - X s ω) ^ 2 ∂P := by
  rw [hX.integral_sub_sq hH0.ne' hK0.ne' s t, ← bifbmCov_self hH0.ne' hK0.ne' t,
    ← bifbmCov_self hH0.ne' hK0.ne' s]
  exact le_bifbmCov_increment hH0 hH1 hK0 hK1 s t

/-- **Sharpness witness in `H`**: at `(H, K) = (2, 1 / 2)` (`H > 1`), the lower increment bound
`2 ^ (-K) * |t - s| ^ (2 * H * K) ≤ bifbmCov H K t t + bifbmCov H K s s - 2 * bifbmCov H K s t`
fails at `(s, t) = (3, 4)`. -/
theorem not_le_bifbmCov_increment_two_half :
    ¬ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * |((4 : ℝ≥0) : ℝ) - ((3 : ℝ≥0) : ℝ)| ^
        (2 * (2 : ℝ) * (1 / 2 : ℝ)) ≤
      bifbmCov 2 (1 / 2) 4 4 + bifbmCov 2 (1 / 2) 3 3 - 2 * bifbmCov 2 (1 / 2) 3 4) := by
  intro hle
  rw [bifbmCov_self (by norm_num) (by norm_num) 4,
    bifbmCov_self (by norm_num) (by norm_num) 3, bifbmCov_apply] at hle
  simp only [NNReal.coe_ofNat] at hle
  have hpow2 : (2 : ℝ) * (2 : ℝ) * (1 / 2 : ℝ) = 2 := by norm_num
  have hpow4 : (2 : ℝ) * (2 : ℝ) = 4 := by norm_num
  have h4_3 : |(4 : ℝ) - 3| = 1 := by norm_num
  rw [hpow2, hpow4, h4_3, Real.one_rpow, mul_one, Real.rpow_two, Real.rpow_two,
    show (4 : ℝ) ^ (4 : ℝ) = 256 by norm_num,
    show (3 : ℝ) ^ (4 : ℝ) = 81 by norm_num,
    show (81 + 256 : ℝ) ^ (1 / 2 : ℝ) = √337 by
      rw [show (81 + 256 : ℝ) = 337 by norm_num, Real.sqrt_eq_rpow]] at hle
  have hpow_neg : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (√2)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
  have hlin : 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (√337 - 1)) = √2 * (√337 - 1) := by
    rw [hpow_neg]
    have hs2 : √2 ≠ 0 := by positivity
    calc 2 * ((√2)⁻¹ * (√337 - 1))
        = (√2 * √2) * ((√2)⁻¹ * (√337 - 1)) := by rw [Real.mul_self_sqrt zero_le_two]
      _ = √2 * (√337 - 1) := by field_simp [hs2]
  have hmul : (√2)⁻¹ ≤ 25 - √2 * (√337 - 1) := by
    have hle' : (√2)⁻¹ ≤ 4 ^ 2 + 3 ^ 2 - 2 * ((√2)⁻¹ * (√337 - 1)) := by
      simpa only [hpow_neg] using hle
    linarith [hlin, show 2 * ((√2)⁻¹ * (√337 - 1)) = √2 * (√337 - 1) by
      rw [← hpow_neg]; exact hlin]
  have hmul2 : 1 ≤ 25 * √2 - 2 * (√337 - 1) := by
    have hs2 : 0 < √2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hmul hs2.le
    rw [mul_inv_cancel₀ hs2.ne'] at hstep
    have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    nlinarith
  have hsqrt_cmp : 2 * √337 ≤ 25 * √2 + 1 := by linarith
  have h2_upper : (25 : ℝ) * √2 < 35.36 := by
    have hlt : √2 < 35.36 / 25 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have h337_lower : 18.35 < √337 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end IncrementLowerBound

end ProbabilityTheory
