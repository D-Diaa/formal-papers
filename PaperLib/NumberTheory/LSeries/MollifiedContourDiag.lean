/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.CutoffProfile
public import PaperLib.NumberTheory.LSeries.SelbergMollifierQuad
public import PaperLib.NumberTheory.LSeries.ShiftedZetaContour

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.Analytic.SelbergMollifier
import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Single-Frequency Evaluation and Diagonal Contour Shift for the Mollified Square

This module evaluates the single-frequency Gaussian-Mellin vertical integrals arising in the
Dirichlet-series expansion of
`‖riemannZeta ((1 / 2 + δ) + t * I) * selbergMollifierPoly X δ ((1 / 2 + δ) + t * I)‖ ^ 2`
and establishes the contour-shift upper bound for the diagonal `riemannZeta (1 + 2 * u)` term:

1. **Vertical-line shift to `PaperLib.RiemannZeta.gaussianCutoff`**:
   shifting `w = u - δ` from `Re w = 1 - δ` to `Re w = 1` and `w' = u + δ` from `Re w' = 1 + δ` to
   `Re w' = 1` evaluates each single-frequency integral in closed form via `cutoffTimeWeight`.
2. **Diagonal contour shift to `Re u = -3 / 8`**:
   because `shiftedPoleKernel δ u` vanishes at `u = 0`, the pole of `riemannZeta (1 + 2 * u)` at
   `u = 0` cancels identically; shifting to `Re u = -3 / 8` extracts the `u = +δ` residue bounded
   by `1 + 4 * X ^ (-2 * δ)`, drops the nonpositive `u = -δ` residue, and bounds the `Re u = -3 / 8`
   integral by `O(X ^ 2 * t ^ (-3 / 8))`.

## Main definitions

- `PaperLib.LSeries.mollifiedOffDiagTerm`: off-diagonal Gaussian-Mellin oscillatory summand for
  `(q₁, q₂) ∈ Q × Q` and `p : ℕ × ℕ`.

## Main results

- `PaperLib.LSeries.integral_shifted_mellin_m_eq`: closed-form evaluation of the single-frequency
  vertical integral on `Re u = 1` via `cutoffTimeWeight`.
- `PaperLib.LSeries.mollifiedOffDiagTerm_of_diag_eq`,
  `PaperLib.LSeries.mollifiedOffDiagTerm_of_ne`: diagonal vanishing (`@[simp]`) and off-diagonal
  formula for `mollifiedOffDiagTerm`.
- `PaperLib.LSeries.exists_diagonal_mollified_contour_le`: diagonal shifted-mollifier contour
  upper bound `1 + 4 * X ^ (-2 * δ) + O(X ^ 2 * t ^ (-3 / 8))`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §4.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §9.22.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate ComplexOrder Interval
open PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta

namespace PaperLib.LSeries

/-! ### 1. Vertical Line Shift for `gaussianCutoff` and Single-Frequency Evaluation -/

private lemma finset_prod_rpow_nonneg_mp {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a b hab ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a b)
    have hb : ∀ i ∈ b, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hab, Finset.prod_insert hab,
      Real.mul_rpow ha (Finset.prod_nonneg hb), ih hb]

private lemma integral_vertical_gaussianCutoff_eq {v σ₀ : ℝ} (hv : 0 < v) (hσ_lo : 1 / 2 ≤ σ₀)
    (hσ_hi : σ₀ ≤ 3 / 2) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, (v : ℂ) ^ (-((σ₀ : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.exp (((σ₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
            ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      PaperLib.RiemannZeta.gaussianCutoff v := by
  let g : ℂ → ℂ := fun w ↦ (v : ℂ) ^ (-w) * (Complex.exp (w ^ 2) / w)
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hcp : (fun z : ℂ ↦ (v : ℂ) ^ (-z)) =
        fun z : ℂ ↦ Complex.exp ((Real.log v : ℂ) * (-z)) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'),
        ← Complex.ofReal_log hv.le]
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (v : ℂ) ^ (-z)) w := by
      rw [hcp]
      exact Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).mul differentiableAt_id.neg)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) w :=
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2)).div differentiableAt_id hw_ne
    exact (hd1.mul hd2).differentiableWithinAt
  have hg_vert_int : ∀ σ : ℝ, 1 / 2 ≤ σ → Integrable
      (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro σ hσ
    have hdom : Integrable
        (fun y : ℝ ↦ (2 * v ^ (-σ) * Real.exp (σ ^ 2)) * Real.exp (-1 * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq one_pos).const_mul _
    have hcont : Continuous (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        ((hg_diff.differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
          (by simp; linarith))).continuousAt).comp
          (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    dsimp only [g]
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv,
      show (-w).re = -σ by simp [w], Complex.norm_exp,
      show (w ^ 2).re = σ ^ 2 - y ^ 2 by dsimp [w]; rw [sq]; simp [Complex.mul_re]; ring,
      sub_eq_add_neg, Real.exp_add]
    have hw_lo : (1 / 2 : ℝ) ≤ ‖w‖ := by
      have h := Complex.abs_re_le_norm w
      have hw_re : w.re = σ := by simp [w]
      rw [hw_re, abs_of_pos (by linarith)] at h; linarith
    have hdiv : Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) / ‖w‖ ≤
        2 * Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) := by
      calc Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) / ‖w‖
          ≤ Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hw_lo
        _ = 2 * Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) := by ring
    calc v ^ (-σ) * (Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) / ‖w‖)
        ≤ v ^ (-σ) * (2 * Real.exp (σ ^ 2) * Real.exp (-(y ^ 2))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (2 * v ^ (-σ) * Real.exp (σ ^ 2)) * Real.exp (-1 * y ^ 2) := by
          rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
  let a : ℝ := min σ₀ 1
  let b : ℝ := max σ₀ 1
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have ha_lo : 1 / 2 ≤ a := le_min hσ_lo (by norm_num)
  have hb_hi : b ≤ 3 / 2 := max_le hσ_hi (by norm_num)
  have hhor_tend : ∀ ε : ℝ, |ε| = 1 → Tendsto (fun R : ℝ ↦
      ∫ x in a..b, g ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro ε hε
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C_v : ℝ := max (v ^ (-(1 / 2 : ℝ))) (v ^ (-(3 / 2 : ℝ))) * Real.exp (9 / 4) * 2
    refine squeeze_zero' (g := fun R : ℝ ↦ C_v * Real.exp (-(R ^ 2)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        refine (intervalIntegral.norm_integral_le_of_norm_le hab
          (g := fun _ ↦ C_v * Real.exp (-(R ^ 2)))
          (Eventually.of_forall fun x hx ↦ ?_)
          (intervalIntegrable_const (μ := volume))).trans ?_
        · have hx_lo : 1 / 2 ≤ x := ha_lo.trans hx.1.le
          have hx_hi : x ≤ 3 / 2 := hx.2.trans hb_hi
          set w : ℂ := (x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I
          dsimp only [g]
          rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv,
            show (-w).re = -x by simp [w], Complex.norm_exp]
          have hw_re2 : (w ^ 2).re ≤ 9 / 4 - R ^ 2 := by
            have heq : (w ^ 2).re = x ^ 2 - (ε * R) ^ 2 := by
              dsimp [w]; rw [sq]; simp [Complex.mul_re]; ring
            have hε2 : (ε * R) ^ 2 = R ^ 2 := by
              rw [mul_pow, ← sq_abs ε, hε, one_pow, one_mul]
            rw [heq, hε2]; nlinarith
          have hw_lo : (1 / 2 : ℝ) ≤ ‖w‖ := by
            have h := Complex.abs_re_le_norm w
            have hw_re : w.re = x := by simp [w]
            rw [hw_re, abs_of_pos (by linarith)] at h; linarith
          have hv_x : v ^ (-x) ≤ max (v ^ (-(1 / 2 : ℝ))) (v ^ (-(3 / 2 : ℝ))) := by
            rcases le_or_gt 1 v with hv1 | hv1
            · exact (Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow_of_exponent_ge hv hv1.le (by linarith)).trans
                (le_max_right _ _)
          have hexp_le : Real.exp ((w ^ 2).re) ≤ Real.exp (9 / 4) * Real.exp (-(R ^ 2)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          calc v ^ (-x) * (Real.exp ((w ^ 2).re) / ‖w‖)
              ≤ max (v ^ (-(1 / 2 : ℝ))) (v ^ (-(3 / 2 : ℝ))) *
                  ((Real.exp (9 / 4) * Real.exp (-(R ^ 2))) / (1 / 2)) :=
                mul_le_mul hv_x
                  (div_le_div₀ (by positivity) hexp_le (by norm_num) hw_lo)
                  (by positivity) (by positivity)
            _ = C_v * Real.exp (-(R ^ 2)) := by dsimp [C_v]; ring
        · rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) (by linarith : b - a ≤ 1))
      ?_
    have hexp_r : Tendsto (fun R : ℝ ↦ Real.exp (-(R ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    simpa only [mul_zero] using hexp_r.const_mul C_v
  have hint_eq_ab : (∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * Complex.I) := by
    have ht_b := intervalIntegral_tendsto_integral (hg_vert_int b (ha_lo.trans hab))
      tendsto_neg_atTop_atBot tendsto_id
    have ht_a := intervalIntegral_tendsto_integral (hg_vert_int a ha_lo)
      tendsto_neg_atTop_atBot tendsto_id
    have ht_bot :
        Tendsto (fun R : ℝ ↦ ∫ x in a..b, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) :=
      (hhor_tend (-1) (by norm_num)).congr fun R ↦ by simp
    have ht_top :
        Tendsto (fun R : ℝ ↦ ∫ x in a..b, g ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) :=
      (hhor_tend 1 (by norm_num)).congr fun R ↦ by simp
    have ht_rect : Tendsto (fun R : ℝ ↦ RiemannZeta.rectInt g a b (-R) R) atTop
        (𝓝 (Complex.I * ((∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * Complex.I)))) := by
      simpa [RiemannZeta.rectInt_def, mul_sub] using
        (((ht_bot.sub ht_top).add (ht_b.const_mul Complex.I)).sub
          (ht_a.const_mul Complex.I))
    have hev_zero : ∀ᶠ R : ℝ in atTop, RiemannZeta.rectInt g a b (-R) R = 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact RiemannZeta.rectInt_eq_zero_of_diff hab (by linarith)
        (hg_diff.mono fun z hz ↦ by change 0 < z.re; linarith [hz.1.1, ha_lo])
    have hdiff0 := tendsto_nhds_unique ht_rect
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left Complex.I_ne_zero)
  rw [PaperLib.RiemannZeta.gaussianCutoff_def]
  congr 1
  rcases le_total σ₀ 1 with hle | hge
  · have ha_eq : a = σ₀ := min_eq_left hle
    have hb_eq : b = 1 := max_eq_right hle
    rw [ha_eq, hb_eq, Complex.ofReal_one] at hint_eq_ab
    exact hint_eq_ab.symm
  · have ha_eq : a = 1 := min_eq_right hge
    have hb_eq : b = σ₀ := max_eq_left hge
    rw [ha_eq, hb_eq, Complex.ofReal_one] at hint_eq_ab
    exact hint_eq_ab

/-- Single-frequency shifted Gaussian-Mellin vertical integral evaluation in terms of
`cutoffTimeWeight` at `2 * π * m * exp (±2 * δ)`. -/
theorem integral_shifted_mellin_m_eq {t δ m : ℝ} (ht : 0 < t) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 6) (hm : 0 < m) :
    ((Real.pi⁻¹ : ℝ) : ℂ) *
        (∫ y : ℝ,
          ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
            (m : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
            Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
            shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      (((m ^ (-δ) * cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t +
        (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ δ *
          cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t) : ℝ) : ℂ) := by
  set v_plus : ℝ := 2 * Real.pi * m * Real.exp (-2 * δ) / t
  set v_minus : ℝ := 2 * Real.pi * m * Real.exp (2 * δ) / t
  have hvp : 0 < v_plus := by dsimp [v_plus]; positivity
  have hvm : 0 < v_minus := by dsimp [v_minus]; positivity
  let f_plus : ℝ → ℂ := fun y ↦
    let w : ℂ := ((1 - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ((m ^ (-δ) : ℝ) : ℂ) * ((v_plus : ℂ) ^ (-w) * (Complex.exp (w ^ 2) / w))
  let f_minus : ℝ → ℂ := fun y ↦
    let w' : ℂ := ((1 + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    (((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ δ : ℝ) : ℂ) *
      ((v_minus : ℂ) ^ (-w') * (Complex.exp (w' ^ 2) / w'))
  have hcongr : ∀ y : ℝ,
      ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
        (m : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
        shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I) =
      (1 / 2 : ℂ) * (f_plus y + f_minus y) := by
    intro y
    set u : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    set w : ℂ := ((1 - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    set w' : ℂ := ((1 + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hw_eq : u - (δ : ℂ) = w := by dsimp [u, w]; push_cast; ring
    have hw'_eq : u + (δ : ℂ) = w' := by dsimp [u, w']; push_cast; ring
    have hp1 : ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) * (m : ℂ) ^ (-u) *
        Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) =
        ((m ^ (-δ) : ℝ) : ℂ) * (v_plus : ℂ) ^ (-w) * Complex.exp (w ^ 2) := by
      rw [hw_eq,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hvp.ne'),
        ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hm.le,
        ← Complex.ofReal_log hvp.le, Real.rpow_def_of_pos hm, Complex.ofReal_exp]
      simp only [← Complex.exp_add]
      congr 1
      have hlog_vp : Real.log v_plus =
          Real.log m + (-2 * δ) - Real.log (t / (2 * Real.pi)) := by
        dsimp only [v_plus]
        rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hm.ne', Real.log_exp,
          Real.log_div ht.ne' (by positivity)]
        ring
      rw [hlog_vp]; dsimp only [u, w]; push_cast; ring
    have hp2 : ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) * (m : ℂ) ^ (-u) *
        Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) =
        (((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ δ : ℝ) : ℂ) *
          (v_minus : ℂ) ^ (-w') * Complex.exp (w' ^ 2) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hvm.ne'),
        ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hm.le,
        ← Complex.ofReal_log hvm.le,
        Real.rpow_def_of_pos (by positivity : 0 < t / (2 * Real.pi)),
        Real.rpow_def_of_pos hm, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
      simp only [← Complex.exp_add]
      congr 1
      have hlog_vm : Real.log v_minus =
          Real.log m + 2 * δ - Real.log (t / (2 * Real.pi)) := by
        dsimp only [v_minus]
        rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hm.ne', Real.log_exp,
          Real.log_div ht.ne' (by positivity)]
        ring
      rw [hlog_vm]; dsimp only [u, w']; push_cast; ring
    dsimp only [f_plus, f_minus]
    rw [shiftedPoleKernel_def]
    have h1_part : (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) * (m : ℂ) ^ (-u) *
          Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)) * (u - (δ : ℂ))⁻¹ =
        ((m ^ (-δ) : ℝ) : ℂ) * ((v_plus : ℂ) ^ (-w) * (Complex.exp (w ^ 2) / w)) := by
      rw [hp1, hw_eq, div_eq_mul_inv]; ring
    have h2_part : (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) * (m : ℂ) ^ (-u) *
          Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)) * (u + (δ : ℂ))⁻¹ =
        (((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ δ : ℝ) : ℂ) *
          ((v_minus : ℂ) ^ (-w') * (Complex.exp (w' ^ 2) / w')) := by
      rw [hp2, hw'_eq, div_eq_mul_inv]; ring
    linear_combination (1 / 2 : ℂ) * h1_part + (1 / 2 : ℂ) * h2_part
  have hint_g : ∀ (v σ : ℝ), 0 < v → 1 / 2 ≤ σ →
      Integrable (fun y : ℝ ↦ (v : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
          ((σ : ℂ) + (y : ℂ) * Complex.I))) volume := by
    intro v σ hv hσ
    have hdom : Integrable
        (fun y : ℝ ↦ (2 * v ^ (-σ) * Real.exp (σ ^ 2)) * Real.exp (-1 * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq one_pos).const_mul _
    have hcont : Continuous (fun y : ℝ ↦ (v : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
          ((σ : ℂ) + (y : ℂ) * Complex.I))) := by
      have hcp : (fun y : ℝ ↦ (v : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) =
          fun y : ℝ ↦ Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * (Real.log v : ℂ)) := by
        ext y; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'),
          ← Complex.ofReal_log hv.le, mul_comm]
      refine (by rw [hcp]; fun_prop : Continuous _).mul
        ((by fun_prop : Continuous _).div (by fun_prop) fun y h ↦ ?_)
      have := congrArg Complex.re h; simp at this; linarith
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv,
      show (-w).re = -σ by simp [w], Complex.norm_exp,
      show (w ^ 2).re = σ ^ 2 - y ^ 2 by dsimp [w]; rw [sq]; simp [Complex.mul_re]; ring,
      sub_eq_add_neg, Real.exp_add]
    have hw_lo : (1 / 2 : ℝ) ≤ ‖w‖ := by
      have h := Complex.abs_re_le_norm w
      have hw_re : w.re = σ := by simp [w]
      rw [hw_re, abs_of_pos (by linarith)] at h; linarith
    calc v ^ (-σ) * (Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) / ‖w‖)
        ≤ v ^ (-σ) * ((Real.exp (σ ^ 2) * Real.exp (-(y ^ 2))) / (1 / 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hw_lo) (by positivity)
      _ = (2 * v ^ (-σ) * Real.exp (σ ^ 2)) * Real.exp (-1 * y ^ 2) := by
          rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
  have hint_fp : Integrable f_plus volume :=
    (hint_g v_plus (1 - δ) hvp (by linarith)).const_mul _
  have hint_fm : Integrable f_minus volume :=
    (hint_g v_minus (1 + δ) hvm (by linarith)).const_mul _
  simp_rw [hcongr]
  rw [integral_const_mul, integral_add hint_fp hint_fm]
  dsimp only [f_plus, f_minus]
  rw [integral_const_mul, integral_const_mul]
  have h2pi : ∀ z : ℂ, ((Real.pi⁻¹ : ℝ) : ℂ) * ((1 / 2 : ℂ) * z) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * z := fun z ↦ by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [h2pi, mul_add, ← mul_assoc,
    mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹) ((m ^ (-δ) : ℝ) : ℂ), mul_assoc,
    integral_vertical_gaussianCutoff_eq hvp (by linarith) (by linarith),
    ← mul_assoc,
    mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹)
      ((((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ δ : ℝ) : ℂ)), mul_assoc,
    integral_vertical_gaussianCutoff_eq hvm (by linarith) (by linarith),
    PaperLib.RiemannZeta.gaussianCutoff_eq_ofReal_re hvp,
    PaperLib.RiemannZeta.gaussianCutoff_eq_ofReal_re hvm]
  dsimp only [v_plus, v_minus]
  have hwp : (PaperLib.RiemannZeta.gaussianCutoff (2 * Real.pi * m * Real.exp (-2 * δ) / t)).re =
      cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t := rfl
  have hwm : (PaperLib.RiemannZeta.gaussianCutoff (2 * Real.pi * m * Real.exp (2 * δ) / t)).re =
      cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t := rfl
  rw [hwp, hwm]
  push_cast
  ring

/-! ### 2. Off-Diagonal Term Definition and Diagonal Contour Shift -/

/-- Off-diagonal Gaussian-Mellin oscillatory summand for `(q₁, q₂) ∈ Q × Q` and `p : ℕ × ℕ`
(`a₁ = p.1 + 1`, `a₂ = p.2 + 1`): zero on the diagonal `(p.1 + 1) * P(q₁) = (p.2 + 1) * P(q₂)`,
and otherwise the oscillatory phase `(((p.2 + 1) * P(q₂)) / ((p.1 + 1) * P(q₁))) ^ (t * I)`
weighted by the sum of the `-2 * δ` and `+2 * δ` `cutoffTimeWeight` profiles. -/
noncomputable def mollifiedOffDiagTerm (X δ t : ℝ) (q₁ q₂ : Finset ℕ) (p : ℕ × ℕ) : ℂ :=
  if (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r) then 0
  else
    let P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
    let P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
    let m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
    let w_plus : ℝ := m ^ (-(1 / 2 + δ)) *
      cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t
    let w_minus : ℝ := (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
      cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t
    ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
        (P₁ * P₂) ^ (-(1 / 2 + δ)) * (w_plus + w_minus) : ℝ) : ℂ) *
      (((((p.2 : ℝ) + 1) * P₂) / (((p.1 : ℝ) + 1) * P₁) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)

/-- `mollifiedOffDiagTerm` vanishes on the diagonal `(p.1 + 1) * P(q₁) = (p.2 + 1) * P(q₂)`. -/
@[simp]
theorem mollifiedOffDiagTerm_of_diag_eq (X δ t : ℝ) (q₁ q₂ : Finset ℕ) {p : ℕ × ℕ}
    (h : (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r)) :
    mollifiedOffDiagTerm X δ t q₁ q₂ p = 0 := by
  simp [mollifiedOffDiagTerm, h]

/-- Explicit expansion of `mollifiedOffDiagTerm` off the diagonal
`(p.1 + 1) * P(q₁) ≠ (p.2 + 1) * P(q₂)`. -/
theorem mollifiedOffDiagTerm_of_ne (X δ t : ℝ) (q₁ q₂ : Finset ℕ) {p : ℕ × ℕ}
    (h : (p.1 + 1) * (∏ r ∈ q₁, r) ≠ (p.2 + 1) * (∏ r ∈ q₂, r)) :
    mollifiedOffDiagTerm X δ t q₁ q₂ p =
      let P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
      let P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
      let m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
      let w_plus : ℝ := m ^ (-(1 / 2 + δ)) *
        cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t
      let w_minus : ℝ := (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
        cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t
      ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
          (P₁ * P₂) ^ (-(1 / 2 + δ)) * (w_plus + w_minus) : ℝ) : ℂ) *
        (((((p.2 : ℝ) + 1) * P₂) / (((p.1 : ℝ) + 1) * P₁) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  simp [mollifiedOffDiagTerm, h]

private lemma mixed_quadForm_neg_nonpos {X δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 2) :
    (riemannZeta (((1 - 2 * δ : ℝ) : ℂ))).re *
        (∑ q₁ ∈ selbergPrimeSets ⌊X⌋₊, ∑ q₂ ∈ selbergPrimeSets ⌊X⌋₊,
          selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-1 : ℝ)) *
            (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ)))) ≤ 0 := by
  set σ : ℝ := 1 - 2 * δ
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  have hζ_nonpos : (riemannZeta (σ : ℂ)).re ≤ 0 := by
    have hlt : (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) < 0 := by
      simpa only [TauCeti.ofReal_riemannZeta_ofReal_re] using TauCeti.riemannZeta_lt_zero hσ0 hσ1
    exact (by exact_mod_cast hlt : (riemannZeta (σ : ℂ)).re < 0).le
  set Q := selbergPrimeSets ⌊X⌋₊
  let b_val : ℕ → ℝ := fun p ↦ if 2 ≤ p then (p : ℝ) ^ (-1 : ℝ) else 0
  let h_val : ℕ → ℝ :=
    fun p ↦ if 2 ≤ p then (p : ℝ) ^ (-(1 + 2 * δ)) - ((p : ℝ) ^ (-1 : ℝ)) ^ 2 else 0
  have hquad_nn : 0 ≤ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
      selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
        (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-1 : ℝ)) *
        (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ))) := by
    have hcongr : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
          (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-1 : ℝ)) *
          (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ)))) =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (∏ p ∈ symmDiff q₁ q₂, b_val p) *
            (∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p)) := by
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      have hp1 := (mem_selbergPrimeSets_iff.mp hq₁).2.1
      have hp2 := (mem_selbergPrimeSets_iff.mp hq₂).2.1
      have hsym : (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-1 : ℝ)) =
          ∏ p ∈ symmDiff q₁ q₂, b_val p := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ge2 : 2 ≤ p := by
          rcases Finset.mem_symmDiff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hp1 p h).two_le
          · exact (hp2 p h).two_le
        simp [b_val, hp_ge2]
      have hint : (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ))) =
          ∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ge2 : 2 ≤ p := (hp1 p (Finset.mem_inter.mp hp).1).two_le
        dsimp only [b_val, h_val]
        simp only [hp_ge2, ↓reduceIte]; ring
      rw [hsym, hint]
    rw [hcongr,
      ← AnalyticNumberTheory.sum_selbergShift_sq_eq_double_sum selbergPrimeSets_downward
        (selbergMollifierWeight X δ) b_val h_val]
    refine Finset.sum_nonneg fun A _ ↦ mul_nonneg (Finset.prod_nonneg fun p _ ↦ ?_) (sq_nonneg _)
    dsimp only [h_val]
    split_ifs with hp
    · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have hsq : ((p : ℝ) ^ (-1 : ℝ)) ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]; norm_num
      rw [hsq]
      exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
    · exact le_rfl
  exact mul_nonpos_of_nonpos_of_nonneg hζ_nonpos hquad_nn

private noncomputable def diagSQuad (X δ : ℝ) (u : ℂ) : ℂ :=
  ∑ q₁ ∈ selbergPrimeSets ⌊X⌋₊, ∑ q₂ ∈ selbergPrimeSets ⌊X⌋₊,
    ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
        ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
      ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^ (-(1 + (δ : ℂ) + u))

private noncomputable def diagF (X δ t : ℝ) (u : ℂ) : ℂ :=
  ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
    (RiemannZeta.zetaMulSubOne (1 + 2 * u) / ((4 * δ : ℝ) : ℂ)) *
    diagSQuad X δ u * Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)

private lemma card_selbergPrimeSets_le_loc {X : ℝ} (hX_pos : 0 < X) :
    ((selbergPrimeSets ⌊X⌋₊).card : ℝ) ≤ X := by
  set Q := selbergPrimeSets ⌊X⌋₊
  have hinj : Set.InjOn (fun A : Finset ℕ ↦ ∏ p ∈ A, p) (Q : Set (Finset ℕ)) :=
    fun A₁ hA₁ A₂ hA₂ hEq ↦
      prod_injOn_prime_finset (mem_selbergPrimeSets_iff.mp hA₁).2.1
        (mem_selbergPrimeSets_iff.mp hA₂).2.1 hEq
  have hsub : Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p) ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨A, hA, rfl⟩
    obtain ⟨_, hAp, hAprod⟩ := mem_selbergPrimeSets_iff.mp hA
    exact Finset.mem_Icc.mpr ⟨prod_pos_of_forall_prime hAp, hAprod⟩
  have hle_nat : Q.card ≤ ⌊X⌋₊ := by
    calc Q.card = (Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_le_card hsub
      _ = ⌊X⌋₊ := by simp
  exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le hX_pos.le)

private lemma diag_residues_le {X δ t : ℝ} (hX : 4 ≤ X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 6)
    (hXδ : X ^ (-2 * δ) ≤ 1 / 2) (ht_pos : 0 < t) :
    ((2 : ℂ) * diagF X δ t (δ : ℂ)).re ≤ 1 + 4 * X ^ (-2 * δ) ∧
      -((2 : ℂ) * diagF X δ t (-(δ : ℂ))).re ≤ 0 := by
  set Q := selbergPrimeSets ⌊X⌋₊
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  constructor
  · have hs1 : (1 : ℂ) + 2 * (δ : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hz_eq : RiemannZeta.zetaMulSubOne (1 + 2 * (δ : ℂ)) / ((4 * δ : ℝ) : ℂ) =
        (1 / 2 : ℂ) * riemannZeta (((1 + 2 * δ : ℝ) : ℂ)) := by
      have h1 : (1 : ℂ) + 2 * (δ : ℂ) = ((1 + 2 * δ : ℝ) : ℂ) := by push_cast; ring
      rw [RiemannZeta.riemannZeta_eq_zetaMulSubOne_div (h1 ▸ hs1), ← h1]
      push_cast; field_simp [hδc]; ring
    have hS_pos : diagSQuad X δ (δ : ℂ) =
        ((∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-(1 + 2 * δ))) *
            (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ))) : ℝ) : ℂ) := by
      dsimp only [diagSQuad]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      have hp1 := (mem_selbergPrimeSets_iff.mp hq₁).2.1
      have hp2 := (mem_selbergPrimeSets_iff.mp hq₂).2.1
      have hpos_s : 0 < ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ) := by
        exact_mod_cast prod_pos_of_forall_prime fun p hp ↦ by
          rcases Finset.mem_symmDiff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact hp1 p h
          · exact hp2 p h
      have hexp_eq : -(1 + (δ : ℂ) + (δ : ℂ)) = ((-(1 + 2 * δ) : ℝ) : ℂ) := by push_cast; ring
      rw [show ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) = (((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ) : ℂ)
        from (Complex.ofReal_natCast _).symm, hexp_eq, ← Complex.ofReal_cpow hpos_s.le]
      have hprod_i : (((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ)) ^ (-(1 + 2 * δ)) =
          ∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [Nat.cast_prod]
        exact finset_prod_rpow_nonneg_mp _ _ (fun _ _ ↦ by positivity) _
      have hprod_s : (((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ)) ^ (-(1 + 2 * δ)) =
          ∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [Nat.cast_prod]
        exact finset_prod_rpow_nonneg_mp _ _ (fun _ _ ↦ by positivity) _
      rw [hprod_i, hprod_s]; push_cast; ring
    have hF_pos : (2 : ℂ) * diagF X δ t (δ : ℂ) =
        riemannZeta (((1 + 2 * δ : ℝ) : ℂ)) * diagSQuad X δ (δ : ℂ) := by
      dsimp only [diagF]
      rw [sub_self, Complex.cpow_zero, sub_self, Complex.exp_zero, hz_eq]; ring
    rw [hF_pos, hS_pos, mul_comm, Complex.re_ofReal_mul, mul_comm]
    exact selbergMollifier_quadForm_pos_le hX hδ0 (by linarith) hXδ
  · have hs1 : (1 : ℂ) + 2 * (-(δ : ℂ)) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hz_eq : RiemannZeta.zetaMulSubOne (1 + 2 * (-(δ : ℂ))) / ((4 * δ : ℝ) : ℂ) =
        -(1 / 2 : ℂ) * riemannZeta (((1 - 2 * δ : ℝ) : ℂ)) := by
      have h1 : (1 : ℂ) + 2 * (-(δ : ℂ)) = ((1 - 2 * δ : ℝ) : ℂ) := by push_cast; ring
      rw [RiemannZeta.riemannZeta_eq_zetaMulSubOne_div (h1 ▸ hs1), ← h1]
      push_cast; field_simp [hδc]; ring
    have hS_neg : diagSQuad X δ (-(δ : ℂ)) =
        ((∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-1 : ℝ)) *
            (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ))) : ℝ) : ℂ) := by
      dsimp only [diagSQuad]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      have hp1 := (mem_selbergPrimeSets_iff.mp hq₁).2.1
      have hp2 := (mem_selbergPrimeSets_iff.mp hq₂).2.1
      have hpos_s : 0 < ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ) := by
        exact_mod_cast prod_pos_of_forall_prime fun p hp ↦ by
          rcases Finset.mem_symmDiff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact hp1 p h
          · exact hp2 p h
      have hexp_eq : -(1 + (δ : ℂ) + -(δ : ℂ)) = ((-1 : ℝ) : ℂ) := by push_cast; ring
      rw [show ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) = (((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ) : ℂ)
        from (Complex.ofReal_natCast _).symm, hexp_eq, ← Complex.ofReal_cpow hpos_s.le]
      have hprod_i : (((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ)) ^ (-(1 + 2 * δ)) =
          ∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [Nat.cast_prod]
        exact finset_prod_rpow_nonneg_mp _ _ (fun _ _ ↦ by positivity) _
      have hprod_s : (((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ)) ^ (-1 : ℝ) =
          ∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-1 : ℝ) := by
        rw [Nat.cast_prod]
        exact finset_prod_rpow_nonneg_mp _ _ (fun _ _ ↦ by positivity) _
      rw [hprod_i, hprod_s]; push_cast; ring
    have hF_neg : -((2 : ℂ) * diagF X δ t (-(δ : ℂ))) =
        (((t / (2 * Real.pi)) ^ (-2 * δ) : ℝ) : ℂ) *
          (riemannZeta (((1 - 2 * δ : ℝ) : ℂ)) * diagSQuad X δ (-(δ : ℂ))) := by
      dsimp only [diagF]
      have hexp_t : -(δ : ℂ) - (δ : ℂ) = ((-2 * δ : ℝ) : ℂ) := by push_cast; ring
      rw [hexp_t, ← Complex.ofReal_cpow (by positivity), neg_sq, sub_self, Complex.exp_zero,
        hz_eq]
      ring
    rw [← Complex.neg_re, hF_neg, Complex.re_ofReal_mul, hS_neg, mul_comm (riemannZeta _),
      Complex.re_ofReal_mul, mul_comm _ (riemannZeta _).re]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mixed_quadForm_neg_nonpos hδ0 (by linarith))

private noncomputable def diagDFun (X δ t : ℝ) (u : ℂ) : ℂ :=
  diagF X δ t u / (u - (δ : ℂ)) - diagF X δ t u / (u - (-(δ : ℂ)))

private lemma differentiable_diagF (X δ : ℝ) {t : ℝ} (ht_pos : 0 < t) :
    Differentiable ℂ (diagF X δ t) := by
  have hS_diff : Differentiable ℂ (diagSQuad X δ) := by
    refine Differentiable.fun_sum fun q₁ hq₁ ↦ Differentiable.fun_sum fun q₂ hq₂ ↦ ?_
    have hp1 := (mem_selbergPrimeSets_iff.mp hq₁).2.1
    have hp2 := (mem_selbergPrimeSets_iff.mp hq₂).2.1
    have hpos : 0 < ∏ p ∈ symmDiff q₁ q₂, p := prod_pos_of_forall_prime fun p hp ↦ by
      rcases Finset.mem_symmDiff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
      · exact hp1 p h
      · exact hp2 p h
    have hne : ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    refine Differentiable.const_mul ?_ _
    have heq : (fun u : ℂ ↦ ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^ (-(1 + (δ : ℂ) + u))) =
        fun u : ℂ ↦ Complex.exp
          (Complex.log ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) * (-(1 + (δ : ℂ) + u))) := by
      ext u; rw [Complex.cpow_def_of_ne_zero hne]
    rw [heq]; fun_prop
  have hcp : (fun u : ℂ ↦ ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ))) =
      fun u : ℂ ↦ Complex.exp ((Real.log (t / (2 * Real.pi)) : ℂ) * (u - (δ : ℂ))) := by
    ext u
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      ← Complex.ofReal_log (by positivity)]
  have hd_pow :
      Differentiable ℂ (fun u : ℂ ↦ ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ))) := by
    rw [hcp]; fun_prop
  have hd_z : Differentiable ℂ
      (fun u : ℂ ↦ RiemannZeta.zetaMulSubOne (1 + 2 * u) / ((4 * δ : ℝ) : ℂ)) :=
    (RiemannZeta.differentiable_zetaMulSubOne.comp
      ((differentiable_const _).add (differentiable_id.const_mul 2))).div_const _
  have hd_exp : Differentiable ℂ (fun u : ℂ ↦ Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)) :=
    Complex.differentiable_exp.comp ((differentiable_id.pow 2).sub_const _)
  exact ((hd_pow.mul hd_z).mul hS_diff).mul hd_exp

private lemma diagDFun_eq_integrand {X δ t : ℝ} (hδ0 : 0 < δ) {u : ℂ} (hu0 : u ≠ 0)
    (hum : u - (δ : ℂ) ≠ 0) (hup : u + (δ : ℂ) ≠ 0) :
    ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
        riemannZeta (1 + 2 * u) * diagSQuad X δ u *
        Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u =
      diagDFun X δ t u := by
  have hs1 : 1 + 2 * u ≠ 1 := fun h ↦
    hu0 (mul_left_cancel₀ two_ne_zero (by linear_combination h))
  rw [RiemannZeta.riemannZeta_eq_zetaMulSubOne_div hs1]
  dsimp only [diagDFun, diagF]
  rw [shiftedPoleKernel_def, sub_neg_eq_add, show (1 + 2 * u) - 1 = 2 * u by ring]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have h2u : (2 : ℂ) * u ≠ 0 := mul_ne_zero two_ne_zero hu0
  push_cast
  field_simp [hu0, hum, hup, hδc, h2u]
  ring

private lemma norm_diagSQuad_le {X δ : ℝ} (hX : 4 ≤ X) (hδ0 : 0 < δ) {u : ℂ}
    (hu_re : -(3 / 8 : ℝ) ≤ u.re) :
    ‖diagSQuad X δ u‖ ≤ X ^ 2 := by
  have hX_pos : 0 < X := by linarith
  set Q := selbergPrimeSets ⌊X⌋₊
  have hcard_Q : (Q.card : ℝ) ≤ X := card_selbergPrimeSets_le_loc hX_pos
  dsimp only [diagSQuad]
  refine (norm_sum_le _ _).trans ?_
  have hrow : ∀ q₁ ∈ Q, ‖∑ q₂ ∈ Q,
      ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
          ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
        ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^ (-(1 + (δ : ℂ) + u))‖ ≤ X := by
    intro q₁ hq₁
    refine (norm_sum_le _ _).trans ?_
    have hterm1 : ∀ q₂ ∈ Q,
        ‖((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
          ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^ (-(1 + (δ : ℂ) + u))‖ ≤ 1 := by
      intro q₂ hq₂
      have hp1 := (mem_selbergPrimeSets_iff.mp hq₁).2.1
      have hp2 := (mem_selbergPrimeSets_iff.mp hq₂).2.1
      have hpos_i : 1 ≤ ∏ p ∈ q₁ ∩ q₂, p :=
        prod_pos_of_forall_prime fun p hp ↦ hp1 p (Finset.mem_inter.mp hp).1
      have hpos_s : 1 ≤ ∏ p ∈ symmDiff q₁ q₂, p :=
        prod_pos_of_forall_prime fun p hp ↦ by
          rcases Finset.mem_symmDiff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact hp1 p h
          · exact hp2 p h
      set Gi : ℝ := ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ)
      set Gs : ℝ := ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℝ)
      have hGi1 : 1 ≤ Gi := by dsimp [Gi]; exact_mod_cast hpos_i
      have hGs1 : 1 ≤ Gs := by dsimp [Gs]; exact_mod_cast hpos_s
      have hGs_pos : 0 < Gs := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        show ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) = (Gs : ℂ) from
          (Complex.ofReal_natCast _).symm,
        Complex.norm_cpow_eq_rpow_re_of_pos hGs_pos]
      have hw1 := abs_selbergMollifierWeight_le_one (X := X) (by linarith) hδ0.le q₁
      have hw2 := abs_selbergMollifierWeight_le_one (X := X) (by linarith) hδ0.le q₂
      have hGi_le1 : |Gi ^ (-(1 + 2 * δ))| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hGi1 (by linarith)
      have hGs_le1 : Gs ^ (-(1 + (δ : ℂ) + u)).re ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hGs1 (by simp; linarith)
      calc |selbergMollifierWeight X δ q₁| * |selbergMollifierWeight X δ q₂| *
            |Gi ^ (-(1 + 2 * δ))| * Gs ^ (-(1 + (δ : ℂ) + u)).re
          ≤ 1 * 1 * 1 * 1 :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one)
                hGi_le1 (abs_nonneg _) (by positivity))
              hGs_le1 (by positivity) (by positivity)
        _ = 1 := by ring
    calc (∑ q₂ ∈ Q, _) ≤ ∑ _q₂ ∈ Q, (1 : ℝ) := Finset.sum_le_sum hterm1
      _ = (Q.card : ℝ) := by simp
      _ ≤ X := hcard_Q
  calc (∑ q₁ ∈ Q, _) ≤ ∑ _q₁ ∈ Q, X := Finset.sum_le_sum hrow
    _ = (Q.card : ℝ) * X := by simp
    _ ≤ X * X := mul_le_mul_of_nonneg_right hcard_Q hX_pos.le
    _ = X ^ 2 := (sq X).symm

private lemma diag_sigma_gap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 6) {σ : ℝ}
    (hσ : σ = -(3 / 8 : ℝ) ∨ σ = 1) {sgn : ℝ} (hsgn : |sgn| = 1) :
    (1 / 6 : ℝ) ≤ |σ + sgn * δ| := by
  rcases hσ with rfl | rfl
  · have h := abs_sub_abs_le_abs_sub (-(3 / 8 : ℝ)) (-(sgn * δ))
    rw [sub_neg_eq_add, abs_neg, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hδ0,
      show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at h
    linarith
  · have h := abs_sub_abs_le_abs_sub (1 : ℝ) (-(sgn * δ))
    rw [sub_neg_eq_add, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hδ0, abs_one] at h
    linarith

private lemma norm_diagDFun_vert_le {X δ t Cζ Aζ B_yA M_cpt : ℝ}
    (hCζ : 0 < Cζ) (hAζ0 : 0 ≤ Aζ)
    (hζ_strip : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 4 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Cζ * (1 + |s.im|) ^ Aζ)
    (hB_yA : 0 < B_yA)
    (hB_yA_bd : ∀ u : ℝ, 0 ≤ u → (1 + u) ^ Aζ * Real.exp (-(1 / 2) * u) ≤ B_yA)
    (hM_cpt_bd : ∀ x ∈ ({(1 / 4 : ℝ), 3} : Set ℝ) ×ℂ Set.Icc (-2 : ℝ) 2, ‖riemannZeta x‖ ≤ M_cpt)
    (hX : 4 ≤ X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 6) (ht_pos : 0 < t)
    {σ : ℝ} (hσ : σ = -(3 / 8 : ℝ) ∨ σ = 1) (y : ℝ) :
    let M_ζ := max (Cζ * (2 : ℝ) ^ Aζ * B_yA) (max M_cpt 1)
    ‖diagDFun X δ t ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (6 * ((t / (2 * Real.pi)) ^ (σ - δ)) * M_ζ * X ^ 2 * Real.exp (σ ^ 2)) *
        Real.exp (-(1 / 2) * y ^ 2) := by
  intro M_ζ
  have hM_ζ_pos : 0 < M_ζ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hσ_lo : -(3 / 8 : ℝ) ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set u : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hu0 : u ≠ 0 := fun h ↦ hσ_ne0 (by have := congrArg Complex.re h; simpa [u] using this)
  have hum_lo : (1 / 6 : ℝ) ≤ ‖u - (δ : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (u - (δ : ℂ))
    have hre : (u - (δ : ℂ)).re = σ - δ := by simp [u]
    have hg := diag_sigma_gap hδ0 hδ1 hσ (sgn := -1) (by norm_num)
    rw [show σ + -1 * δ = σ - δ by ring] at hg
    rw [hre] at h; linarith
  have hup_lo : (1 / 6 : ℝ) ≤ ‖u + (δ : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (u + (δ : ℂ))
    have hre : (u + (δ : ℂ)).re = σ + δ := by simp [u]
    have hg := diag_sigma_gap hδ0 hδ1 hσ (sgn := 1) (by norm_num)
    rw [one_mul] at hg
    rw [hre] at h; linarith
  have hum : u - (δ : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hum_lo; norm_num at hum_lo
  have hup : u + (δ : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hup_lo; norm_num at hup_lo
  rw [← diagDFun_eq_integrand hδ0 hu0 hum hup]
  have hpk_le : ‖shiftedPoleKernel δ u‖ ≤ 6 := by
    rw [shiftedPoleKernel_def, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have htri := norm_add_le ((u - (δ : ℂ))⁻¹) ((u + (δ : ℂ))⁻¹)
    rw [norm_inv, norm_inv] at htri
    have hi1 : ‖u - (δ : ℂ)‖⁻¹ ≤ 6 := (inv_anti₀ (by norm_num) hum_lo).trans_eq (by norm_num)
    have hi2 : ‖u + (δ : ℂ)‖⁻¹ ≤ 6 := (inv_anti₀ (by norm_num) hup_lo).trans_eq (by norm_num)
    linarith
  have hζ_u : ‖riemannZeta (1 + 2 * u)‖ ≤ M_ζ * Real.exp ((1 / 2) * y ^ 2) := by
    rcases le_or_gt 1 |y| with hy1 | hy1
    · have hσ_hi : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
      have h1 := hζ_strip (1 + 2 * u) (by simp [u]; linarith) (by simp [u]; linarith)
        (by simp [u, abs_mul]; linarith)
      have him : |(1 + 2 * u).im| = 2 * |y| := by simp [u, abs_mul]
      rw [him] at h1
      have hrp : (1 + 2 * |y|) ^ Aζ ≤ (2 : ℝ) ^ Aζ * (1 + |y|) ^ Aζ := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hAζ0
      have hB := hB_yA_bd |y| (abs_nonneg y)
      have hexp_y : (1 + |y|) ^ Aζ ≤ B_yA * Real.exp ((1 / 2) * y ^ 2) := by
        calc (1 + |y|) ^ Aζ
            = ((1 + |y|) ^ Aζ * Real.exp (-(1 / 2) * |y|)) * Real.exp ((1 / 2) * |y|) := by
              rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ B_yA * Real.exp ((1 / 2) * y ^ 2) :=
              mul_le_mul hB (Real.exp_le_exp.mpr (by nlinarith [sq_abs y]))
                (Real.exp_pos _).le hB_yA.le
      calc ‖riemannZeta (1 + 2 * u)‖
          ≤ Cζ * ((2 : ℝ) ^ Aζ * (B_yA * Real.exp ((1 / 2) * y ^ 2))) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (hrp.trans (mul_le_mul_of_nonneg_left hexp_y (by positivity))) hCζ.le)
        _ = (Cζ * (2 : ℝ) ^ Aζ * B_yA) * Real.exp ((1 / 2) * y ^ 2) := by ring
        _ ≤ M_ζ * Real.exp ((1 / 2) * y ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hmem : 1 + 2 * u ∈ ({(1 / 4 : ℝ), 3} : Set ℝ) ×ℂ Set.Icc (-2 : ℝ) 2 := by
        refine ⟨?_, ?_⟩
        · rcases hσ with rfl | rfl <;> simp [u] <;> norm_num
        · change (1 + 2 * u).im ∈ Set.Icc (-2 : ℝ) 2
          have him : (1 + 2 * u).im = 2 * y := by simp [u]
          rw [him, Set.mem_Icc]
          exact ⟨by linarith [(abs_lt.mp hy1).1], by linarith [(abs_lt.mp hy1).2]⟩
      have hb := hM_cpt_bd (1 + 2 * u) hmem
      have hM_le : M_cpt ≤ M_ζ := (le_max_left _ _).trans (le_max_right _ _)
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((1 / 2) * y ^ 2) := Real.one_le_exp (by positivity)
      calc ‖riemannZeta (1 + 2 * u)‖ ≤ M_cpt := hb
        _ ≤ M_ζ * 1 := by linarith
        _ ≤ M_ζ * Real.exp ((1 / 2) * y ^ 2) := mul_le_mul_of_nonneg_left hexp_ge1 hM_ζ_pos.le
  have hexp_u :
      ‖Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)‖ ≤ Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre : (u ^ 2 - (δ : ℂ) ^ 2).re = σ ^ 2 - y ^ 2 - δ ^ 2 := by
      dsimp [u]; rw [sq, sq]; simp [Complex.mul_re]; ring
    rw [hre]; nlinarith [sq_nonneg δ]
  rw [norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    show (u - (δ : ℂ)).re = σ - δ by simp [u] ]
  calc (t / (2 * Real.pi)) ^ (σ - δ) * ‖riemannZeta (1 + 2 * u)‖ * ‖diagSQuad X δ u‖ *
        ‖Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)‖ * ‖shiftedPoleKernel δ u‖
      ≤ (t / (2 * Real.pi)) ^ (σ - δ) * (M_ζ * Real.exp ((1 / 2) * y ^ 2)) * X ^ 2 *
          (Real.exp (σ ^ 2) * Real.exp (-(y ^ 2))) * 6 :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hζ_u (by positivity))
              (norm_diagSQuad_le hX hδ0 (by rw [show u.re = σ by simp [u] ]; exact hσ_lo))
              (norm_nonneg _) (by positivity))
            hexp_u (norm_nonneg _) (by positivity))
          hpk_le (norm_nonneg _) (by positivity)
    _ = (6 * ((t / (2 * Real.pi)) ^ (σ - δ)) * M_ζ * X ^ 2 * Real.exp (σ ^ 2)) *
          (Real.exp ((1 / 2) * y ^ 2) * Real.exp (-(y ^ 2))) := by ring
    _ = (6 * ((t / (2 * Real.pi)) ^ (σ - δ)) * M_ζ * X ^ 2 * Real.exp (σ ^ 2)) *
          Real.exp (-(1 / 2) * y ^ 2) := by
        congr 1; rw [← Real.exp_add]; congr 1; ring

private lemma tendsto_diagDFun_horiz {X δ t : ℝ} (hX : 4 ≤ X) (hδ0 : 0 < δ) (ht : 200 ≤ t)
    {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun R : ℝ ↦
      ∫ x in (-(3 / 8 : ℝ))..1, diagDFun X δ t ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨Cζ, Aζ, hCζ, hAζ0, hζ_strip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip 0 4
  obtain ⟨B_yA, hB_yA, hB_yA_bd⟩ :=
    RiemannZeta.exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  have ht_pos : 0 < t := by linarith
  have hX_pos : 0 < X := by linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C_h : ℝ := 4 * t * Cζ * (3 : ℝ) ^ Aζ * B_yA * X ^ 2 * Real.exp 1
  refine squeeze_zero' (g := fun R : ℝ ↦ 2 * C_h * Real.exp (-(1 / 2) * R ^ 2))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : -(3 / 8 : ℝ) ≤ 1)
        (g := fun _ ↦ C_h * Real.exp (-(1 / 2) * R ^ 2))
        (Eventually.of_forall fun x hx ↦ ?_)
        (intervalIntegrable_const (μ := volume))).trans ?_
      · set u : ℂ := (x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I
        have him_u : |u.im| = R := by
          simp [u, abs_mul, hε, abs_of_pos (by linarith : 0 < R)]
        have hu0 : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_im, abs_zero] at him_u; linarith
        have hum_lo : (1 : ℝ) ≤ ‖u - (δ : ℂ)‖ := by
          have h := Complex.abs_im_le_norm (u - (δ : ℂ))
          have him : |(u - (δ : ℂ)).im| = R := by simpa [u] using him_u
          linarith
        have hup_lo : (1 : ℝ) ≤ ‖u + (δ : ℂ)‖ := by
          have h := Complex.abs_im_le_norm (u + (δ : ℂ))
          have him : |(u + (δ : ℂ)).im| = R := by simpa [u] using him_u
          linarith
        have hum : u - (δ : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hum_lo; linarith
        have hup : u + (δ : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hup_lo; linarith
        rw [← diagDFun_eq_integrand hδ0 hu0 hum hup]
        have hpk_le : ‖shiftedPoleKernel δ u‖ ≤ 1 := by
          rw [shiftedPoleKernel_def, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
          have htri := norm_add_le ((u - (δ : ℂ))⁻¹) ((u + (δ : ℂ))⁻¹)
          rw [norm_inv, norm_inv] at htri
          linarith [inv_le_one_of_one_le₀ hum_lo, inv_le_one_of_one_le₀ hup_lo]
        have hpow_t : (t / (2 * Real.pi)) ^ (x - δ) ≤ t := by
          calc (t / (2 * Real.pi)) ^ (x - δ)
              ≤ (t / (2 * Real.pi)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four])
                  (by linarith [hx.2])
            _ ≤ t := by
                rw [Real.rpow_one]
                exact div_le_self ht_pos.le (by linarith [Real.two_le_pi])
        have hζ_R : ‖riemannZeta (1 + 2 * u)‖ ≤
            Cζ * (3 : ℝ) ^ Aζ * B_yA * Real.exp ((1 / 2) * R ^ 2) := by
          have him2 : |(1 + 2 * u).im| = 2 * R := by
            have : (1 + 2 * u).im = 2 * u.im := by simp
            rw [this, abs_mul, show |(2 : ℝ)| = 2 by norm_num, him_u]
          have h1 := hζ_strip (1 + 2 * u) (by simp [u]; linarith [hx.1.le])
            (by simp [u]; linarith [hx.2]) (by rw [him2]; linarith)
          rw [him2] at h1
          have hrp : (1 + 2 * R) ^ Aζ ≤ (3 : ℝ) ^ Aζ * (1 + R) ^ Aζ := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) (by linarith) hAζ0
          have hB := hB_yA_bd R (by linarith)
          have hexp_R : (1 + R) ^ Aζ ≤ B_yA * Real.exp ((1 / 2) * R ^ 2) := by
            calc (1 + R) ^ Aζ
                = ((1 + R) ^ Aζ * Real.exp (-(1 / 2) * R)) * Real.exp ((1 / 2) * R) := by
                  rw [mul_assoc, ← Real.exp_add]; simp
              _ ≤ B_yA * Real.exp ((1 / 2) * R ^ 2) :=
                  mul_le_mul hB (Real.exp_le_exp.mpr (by nlinarith))
                    (Real.exp_pos _).le hB_yA.le
          calc ‖riemannZeta (1 + 2 * u)‖
              ≤ Cζ * ((3 : ℝ) ^ Aζ * (B_yA * Real.exp ((1 / 2) * R ^ 2))) :=
                h1.trans (mul_le_mul_of_nonneg_left
                  (hrp.trans (mul_le_mul_of_nonneg_left hexp_R (by positivity))) hCζ.le)
            _ = Cζ * (3 : ℝ) ^ Aζ * B_yA * Real.exp ((1 / 2) * R ^ 2) := by ring
        have hexp_u : ‖Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)‖ ≤
            Real.exp 1 * Real.exp (-(R ^ 2)) := by
          rw [Complex.norm_exp, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hre : (u ^ 2 - (δ : ℂ) ^ 2).re = x ^ 2 - (ε * R) ^ 2 - δ ^ 2 := by
            dsimp [u]; rw [sq, sq]; simp [Complex.mul_re]; ring
          have hε2 : (ε * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs ε, hε, one_pow, one_mul]
          have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1.le, hx.2]
          rw [hre, hε2]; nlinarith [sq_nonneg δ]
        rw [norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
          show (u - (δ : ℂ)).re = x - δ by simp [u] ]
        calc (t / (2 * Real.pi)) ^ (x - δ) * ‖riemannZeta (1 + 2 * u)‖ * ‖diagSQuad X δ u‖ *
              ‖Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)‖ * ‖shiftedPoleKernel δ u‖
            ≤ t * (Cζ * (3 : ℝ) ^ Aζ * B_yA * Real.exp ((1 / 2) * R ^ 2)) * X ^ 2 *
                (Real.exp 1 * Real.exp (-(R ^ 2))) * 1 :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul (mul_le_mul hpow_t hζ_R (norm_nonneg _) ht_pos.le)
                    (norm_diagSQuad_le hX hδ0 (by rw [show u.re = x by simp [u] ]; exact hx.1.le))
                    (norm_nonneg _) (by positivity))
                  hexp_u (norm_nonneg _) (by positivity))
                hpk_le (norm_nonneg _) (by positivity)
          _ = (C_h / 4) * (Real.exp ((1 / 2) * R ^ 2) * Real.exp (-(R ^ 2))) := by
              dsimp [C_h]; ring
          _ = (C_h / 4) * Real.exp (-(1 / 2) * R ^ 2) := by
              congr 1; rw [← Real.exp_add]; congr 1; ring
          _ ≤ C_h * Real.exp (-(1 / 2) * R ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C_h by dsimp [C_h]; positivity])
                (Real.exp_pos _).le
      · rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : 1 - -(3 / 8 : ℝ) ≤ 2)
            (by dsimp [C_h]; positivity))
          (Real.exp_pos _).le)
    ?_
  have hexp_r : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / 2) * R ^ 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun R : ℝ ↦ (1 / 2 : ℝ) * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)
    exact (tendsto_neg_atTop_atBot.comp h1).congr fun R ↦ by dsimp; ring
  simpa only [mul_zero] using hexp_r.const_mul (2 * C_h)

/-- Diagonal contour-shift upper bound on `Re u = 1` for `riemannZeta (1 + 2 * u)` weighted
by Selberg's shifted mollifier quadratic form. -/
theorem exists_diagonal_mollified_contour_le :
    ∃ C_dg : ℝ, 0 < C_dg ∧
      ∀ (X δ t : ℝ), 4 ≤ X → 0 < δ → δ ≤ 1 / 6 → X ^ (-2 * δ) ≤ 1 / 2 → 200 ≤ t →
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ,
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
              riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
              (∑ q₁ ∈ selbergPrimeSets ⌊X⌋₊, ∑ q₂ ∈ selbergPrimeSets ⌊X⌋₊,
                ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
                    ((∏ p ∈ q₁ ∩ q₂, p : ℕ) : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
                  ((∏ p ∈ symmDiff q₁ q₂, p : ℕ) : ℂ) ^
                    (-(1 + (δ : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)))) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
              shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re ≤
          1 + 4 * X ^ (-2 * δ) + C_dg * X ^ 2 * t ^ (-(3 / 8 : ℝ)) := by
  obtain ⟨Cζ, Aζ, hCζ, hAζ0, hζ_strip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip 0 4
  obtain ⟨B_yA, hB_yA, hB_yA_bd⟩ :=
    RiemannZeta.exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  let K_cpt : Set ℂ := ({(1 / 4 : ℝ), 3} : Set ℝ) ×ℂ Set.Icc (-2 : ℝ) 2
  have hK_compact : IsCompact K_cpt :=
    ((Set.finite_singleton (3 : ℝ) |>.insert (1 / 4 : ℝ)).isCompact).reProdIm isCompact_Icc
  have hζ_cont_K : ContinuousOn riemannZeta K_cpt := by
    intro z hz
    have hz1 : z ≠ 1 := by
      rintro rfl
      rcases hz.1 with h | h <;> norm_num at h
    exact (differentiableAt_riemannZeta hz1).continuousAt.continuousWithinAt
  obtain ⟨M_cpt, hM_cpt_bd⟩ := hK_compact.exists_bound_of_continuousOn hζ_cont_K
  let M_ζ : ℝ := max (Cζ * (2 : ℝ) ^ Aζ * B_yA) (max M_cpt 1)
  have hM_ζ_pos : 0 < M_ζ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  let I_gauss : ℝ := ∫ y : ℝ, Real.exp (-(1 / 2) * y ^ 2)
  have hI_nn : 0 ≤ I_gauss := integral_nonneg fun _ ↦ by positivity
  let C_dg : ℝ := 48 * Real.pi⁻¹ * M_ζ * Real.exp (9 / 64) * (I_gauss + 1) + 1
  refine ⟨C_dg, by positivity, fun X δ t hX hδ0 hδ1 hXδ ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hF_diff : Differentiable ℂ (diagF X δ t) := differentiable_diagF X δ ht_pos
  have hnorm_D_vert : ∀ σ : ℝ, (σ = -(3 / 8 : ℝ) ∨ σ = 1) → ∀ y : ℝ,
      ‖diagDFun X δ t ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (6 * ((t / (2 * Real.pi)) ^ (σ - δ)) * M_ζ * X ^ 2 * Real.exp (σ ^ 2)) *
          Real.exp (-(1 / 2) * y ^ 2) := fun σ hσ y ↦
    norm_diagDFun_vert_le hCζ hAζ0 hζ_strip hB_yA hB_yA_bd hM_cpt_bd hX hδ0 hδ1 ht_pos hσ y
  have hvert_int : ∀ σ : ℝ, (σ = -(3 / 8 : ℝ) ∨ σ = 1) →
      Integrable (fun y : ℝ ↦ diagDFun X δ t ((σ : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro σ hσ
    have hcont : Continuous (fun y : ℝ ↦ diagDFun X δ t ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      set u : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hum : u - (δ : ℂ) ≠ 0 := fun h ↦ by
        have hre : (u - (δ : ℂ)).re = σ - δ := by simp [u]
        rw [h, Complex.zero_re] at hre
        have hg := diag_sigma_gap hδ0 hδ1 hσ (sgn := -1) (by norm_num)
        rw [show σ + -1 * δ = σ - δ by ring, ← hre, abs_zero] at hg; norm_num at hg
      have hup : u - (-(δ : ℂ)) ≠ 0 := fun h ↦ by
        have hre : (u - (-(δ : ℂ))).re = σ + δ := by simp [u]
        rw [h, Complex.zero_re] at hre
        have hg := diag_sigma_gap hδ0 hδ1 hσ (sgn := 1) (by norm_num)
        rw [one_mul, ← hre, abs_zero] at hg; norm_num at hg
      exact (((hF_diff.differentiableAt.div (differentiableAt_id.sub_const _) hum).sub
        (hF_diff.differentiableAt.div (differentiableAt_id.sub_const _) hup)).continuousAt).comp
        (f := fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall (hnorm_D_vert σ hσ))
  let σ_l : ℝ := -(3 / 8)
  have hshift_id : (∫ y : ℝ, diagDFun X δ t ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * (diagF X δ t (δ : ℂ) - diagF X δ t (-(δ : ℂ))) +
        ∫ y : ℝ, diagDFun X δ t ((σ_l : ℂ) + (y : ℂ) * Complex.I) := by
    have ht_1 : Tendsto
        (fun R : ℝ ↦ ∫ y in (-R)..R, diagDFun X δ t (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 (∫ y : ℝ, diagDFun X δ t ((1 : ℂ) + (y : ℂ) * Complex.I))) :=
      (intervalIntegral_tendsto_integral (hvert_int 1 (Or.inr rfl))
        tendsto_neg_atTop_atBot tendsto_id).congr fun _ ↦
        intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
    have ht_l : Tendsto
        (fun R : ℝ ↦ ∫ y in (-R)..R, diagDFun X δ t ((σ_l : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (∫ y : ℝ, diagDFun X δ t ((σ_l : ℂ) + (y : ℂ) * Complex.I))) :=
      (intervalIntegral_tendsto_integral (hvert_int σ_l (Or.inl rfl))
        tendsto_neg_atTop_atBot tendsto_id).congr fun _ ↦
        intervalIntegral.integral_congr fun _ _ ↦ rfl
    have ht_bot : Tendsto
        (fun R : ℝ ↦
          ∫ x in σ_l..1, diagDFun X δ t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) :=
      (tendsto_diagDFun_horiz hX hδ0 ht (ε := -1) (by norm_num)).congr fun _ ↦ by simp [σ_l]
    have ht_top : Tendsto
        (fun R : ℝ ↦
          ∫ x in σ_l..1, diagDFun X δ t ((x : ℂ) + (R : ℂ) * Complex.I))
        atTop (𝓝 0) :=
      (tendsto_diagDFun_horiz hX hδ0 ht (ε := 1) (by norm_num)).congr fun _ ↦ by simp [σ_l]
    have ht_rect : Tendsto
        (fun R : ℝ ↦ RiemannZeta.rectInt (diagDFun X δ t) σ_l 1 (-R) R) atTop
        (𝓝 (Complex.I * ((∫ y : ℝ, diagDFun X δ t ((1 : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y : ℝ, diagDFun X δ t ((σ_l : ℂ) + (y : ℂ) * Complex.I)))) := by
      simpa [RiemannZeta.rectInt_def, mul_sub] using
        (((ht_bot.sub ht_top).add (ht_1.const_mul Complex.I)).sub
          (ht_l.const_mul Complex.I))
    have hev_rect : ∀ᶠ R : ℝ in atTop,
        RiemannZeta.rectInt (diagDFun X δ t) σ_l 1 (-R) R =
          2 * (Real.pi : ℂ) * Complex.I * (diagF X δ t (δ : ℂ) - diagF X δ t (-(δ : ℂ))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      let edges := Set.uIcc σ_l 1 ×ℂ ({-R, R} : Set ℝ) ∪
        ({σ_l, 1} : Set ℝ) ×ℂ Set.uIcc (-R) R
      have hm_ne : ∀ z ∈ edges, z - (δ : ℂ) ≠ 0 := by
        intro z hz h; rw [sub_eq_zero.mp h] at hz
        rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp [σ_l] at * <;> linarith
      have hp_ne : ∀ z ∈ edges, z - (-(δ : ℂ)) ≠ 0 := by
        intro z hz h; rw [sub_eq_zero.mp h] at hz
        rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp [σ_l] at * <;> linarith
      let negDiagF : ℂ → ℂ := -diagF X δ t
      have hc1 : ContinuousOn (fun z ↦ diagF X δ t z / (z - (δ : ℂ))) edges :=
        hF_diff.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const) hm_ne
      have hc2 : ContinuousOn (fun z ↦ negDiagF z / (z - (-(δ : ℂ)))) edges :=
        hF_diff.neg.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const) hp_ne
      have hcongr : RiemannZeta.rectInt (diagDFun X δ t) σ_l 1 (-R) R =
          RiemannZeta.rectInt
            (fun z ↦ diagF X δ t z / (z - (δ : ℂ)) + negDiagF z / (z - (-(δ : ℂ))))
            σ_l 1 (-R) R :=
        RiemannZeta.rectInt_congr (fun _ _ ↦ by dsimp [diagDFun, negDiagF]; ring)
          (fun _ _ ↦ by dsimp [diagDFun, negDiagF]; ring)
          (fun _ _ ↦ by dsimp [diagDFun, negDiagF]; ring)
          (fun _ _ ↦ by dsimp [diagDFun, negDiagF]; ring)
      have hr1 := RiemannZeta.rectInt_div_sub_eq (F := diagF X δ t) (p := (δ : ℂ))
        (a := σ_l) (b := 1) (c := -R) (d := R) (U := Set.univ) isOpen_univ
        (Set.subset_univ _) (by simp [σ_l]; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith) hF_diff.differentiableOn
      have hr2 := RiemannZeta.rectInt_div_sub_eq (F := negDiagF) (p := -(δ : ℂ))
        (a := σ_l) (b := 1) (c := -R) (d := R) (U := Set.univ) isOpen_univ
        (Set.subset_univ _) (by simp [σ_l]; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith) hF_diff.neg.differentiableOn
      rw [hcongr, RiemannZeta.rectInt_add_continuous hc1 hc2, hr1, hr2]
      dsimp [negDiagF]; ring
    have heq_I := tendsto_nhds_unique ht_rect
      (tendsto_const_nhds.congr' (hev_rect.mono fun _ h ↦ h.symm))
    have h := congrArg (Complex.I⁻¹ * ·) heq_I
    rw [inv_mul_cancel_left₀ Complex.I_ne_zero,
      show Complex.I⁻¹ *
          (2 * (Real.pi : ℂ) * Complex.I * (diagF X δ t (δ : ℂ) - diagF X δ t (-(δ : ℂ)))) =
        2 * (Real.pi : ℂ) * (diagF X δ t (δ : ℂ) - diagF X δ t (-(δ : ℂ))) by
        field_simp [Complex.I_ne_zero] ] at h
    exact eq_add_of_sub_eq h
  have hint_1_eq : (∫ y : ℝ,
      ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
        riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
        diagSQuad X δ ((1 : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
        shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, diagDFun X δ t ((1 : ℂ) + (y : ℂ) * Complex.I) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ diagDFun_eq_integrand hδ0 ?_ ?_ ?_)
    · intro h; have := congrArg Complex.re h; simp at this
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  change (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ,
      ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (((1 : ℂ) + (y : ℂ) * Complex.I) - (δ : ℂ)) *
        riemannZeta (1 + 2 * ((1 : ℂ) + (y : ℂ) * Complex.I)) *
        diagSQuad X δ ((1 : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
        shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re ≤ _
  rw [hint_1_eq, hshift_id, mul_add, Complex.add_re]
  have hpi_cancel : ((Real.pi⁻¹ : ℝ) : ℂ) *
      (2 * (Real.pi : ℂ) * (diagF X δ t (δ : ℂ) - diagF X δ t (-(δ : ℂ)))) =
      (2 : ℂ) * diagF X δ t (δ : ℂ) - (2 : ℂ) * diagF X δ t (-(δ : ℂ)) := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hpi_cancel, Complex.sub_re]
  obtain ⟨hres_pos, hres_neg⟩ := diag_residues_le hX hδ0 hδ1 hXδ ht_pos
  have hline_ub : (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, diagDFun X δ t ((σ_l : ℂ) + (y : ℂ) * Complex.I)).re ≤
      C_dg * X ^ 2 * t ^ (-(3 / 8 : ℝ)) := by
    refine (Complex.abs_re_le_norm _).trans' (le_abs_self _) |>.trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hdom_l : Integrable (fun y : ℝ ↦
        (6 * ((t / (2 * Real.pi)) ^ (σ_l - δ)) * M_ζ * X ^ 2 * Real.exp (σ_l ^ 2)) *
          Real.exp (-(1 / 2) * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have hint_le := (norm_integral_le_integral_norm _).trans
      (integral_mono (hvert_int σ_l (Or.inl rfl)).norm hdom_l
        (hnorm_D_vert σ_l (Or.inl rfl)))
    rw [integral_const_mul] at hint_le
    have hrp_t : (t / (2 * Real.pi)) ^ (σ_l - δ) ≤ 8 * t ^ (-(3 / 8 : ℝ)) := by
      have h1 : (t / (2 * Real.pi)) ^ (σ_l - δ) ≤
          (t / (2 * Real.pi)) ^ (-(3 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le
          (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four])
          (by dsimp [σ_l]; linarith)
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h2 : (t / (2 * Real.pi)) ^ (-(3 / 8 : ℝ)) =
          (2 * Real.pi) ^ (3 / 8 : ℝ) * t ^ (-(3 / 8 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (inv_nonneg.mpr h2pi_pos.le),
          Real.inv_rpow h2pi_pos.le, ← Real.rpow_neg h2pi_pos.le, neg_neg, mul_comm]
      have h2pi_8 : (2 * Real.pi) ^ (3 / 8 : ℝ) ≤ 8 := by
        calc (2 * Real.pi) ^ (3 / 8 : ℝ)
            ≤ (8 : ℝ) ^ (3 / 8 : ℝ) :=
              Real.rpow_le_rpow h2pi_pos.le (by linarith [Real.pi_lt_four]) (by norm_num)
          _ ≤ (8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := Real.rpow_one 8
      exact h1.trans
        (h2.trans_le (mul_le_mul_of_nonneg_right h2pi_8 (Real.rpow_nonneg ht_pos.le _)))
    have hexp_sq : σ_l ^ 2 = 9 / 64 := by dsimp [σ_l]; norm_num
    rw [hexp_sq] at hint_le
    change ‖∫ y : ℝ, diagDFun X δ t ((σ_l : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (6 * ((t / (2 * Real.pi)) ^ (σ_l - δ)) * M_ζ * X ^ 2 * Real.exp (9 / 64)) * I_gauss at hint_le
    calc Real.pi⁻¹ * ‖∫ y : ℝ, diagDFun X δ t ((σ_l : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ Real.pi⁻¹ * ((6 * ((t / (2 * Real.pi)) ^ (σ_l - δ)) * M_ζ * X ^ 2 *
            Real.exp (9 / 64)) * I_gauss) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ Real.pi⁻¹ * ((6 * (8 * t ^ (-(3 / 8 : ℝ))) * M_ζ * X ^ 2 *
            Real.exp (9 / 64)) * (I_gauss + 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (by linarith) hI_nn (by positivity))
            (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrp_t (by norm_num)) hM_ζ_pos.le)
              (sq_nonneg X))
            (Real.exp_pos _).le
      _ ≤ C_dg * X ^ 2 * t ^ (-(3 / 8 : ℝ)) := by
          dsimp only [C_dg]
          have : 0 ≤ X ^ 2 * t ^ (-(3 / 8 : ℝ)) := by positivity
          nlinarith
  linarith


end PaperLib.LSeries
