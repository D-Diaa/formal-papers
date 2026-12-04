/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.LogDecayChar
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.PiecewiseSmooth

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mellin Transforms of Piecewise `C¹` Functions with Isolated Jump Singularities

This module establishes entireness, the exact Mellin–Euler jump integration-by-parts identity, and
uniform vertical-strip `|s|⁻¹` decay for Mellin transforms of piecewise `C¹` (and piecewise smooth)
functions on `(0, ∞)` with finitely many jump singularities and super-exponential logarithmic
decay:

1. **Entireness**: `MeasureTheory.differentiable_mellin_of_piecewiseC1_logSuperExpDecay` and
   `MeasureTheory.differentiable_mellin_of_piecewiseSmooth_logSuperExpDecay` show that `mellin φ`
   is entire on `ℂ`.
2. **Exact Mellin–Euler jump identity**: `MeasureTheory.mul_mellin_eq_neg_mellin_euler_sub_jumps`
   proves
   `s * mellin φ s = -mellin (eulerHomogOp φ) s - ∑ t ∈ S, (t : ℂ)^s * (rightLim φ t - leftLim φ t)`
   by piecewise integration by parts across the sorted finite singularity set in logarithmic
   coordinates.
3. **Uniform vertical-strip `|s|⁻¹` decay**: `MeasureTheory.mellinL1Norm_le_add_of_mem_Icc`,
   `MeasureTheory.exists_bound_norm_mul_mellin_verticalStrip`,
   `MeasureTheory.exists_bound_norm_mellin_div_norm_verticalStrip`,
   `MeasureTheory.isBigO_mellin_inv_verticalStrip`, and their piecewise-smooth corollaries prove
   `|mellin φ s| ≪ |s|⁻¹` uniformly on every vertical strip `a ≤ s.re ≤ b`.

## Main declarations

* `MeasureTheory.differentiable_mellin_of_piecewiseC1_logSuperExpDecay`
* `MeasureTheory.differentiable_mellin_of_piecewiseSmooth_logSuperExpDecay`
* `MeasureTheory.mul_mellin_eq_neg_mellin_euler_sub_jumps`
* `MeasureTheory.mul_mellin_eq_neg_mellin_euler_sub_jumps_of_piecewiseSmooth`
* `MeasureTheory.mellinL1Norm_le_add_of_mem_Icc`
* `MeasureTheory.exists_bound_norm_mul_mellin_verticalStrip`
* `MeasureTheory.exists_bound_norm_mellin_div_norm_verticalStrip`
* `MeasureTheory.isBigO_mellin_inv_verticalStrip`
* `MeasureTheory.exists_bound_norm_mul_mellin_verticalStrip_of_piecewiseSmooth`
* `MeasureTheory.exists_bound_norm_mellin_div_norm_verticalStrip_of_piecewiseSmooth`
* `MeasureTheory.isBigO_mellin_inv_verticalStrip_of_piecewiseSmooth`
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set
open scoped FourierTransform Real Topology

namespace MeasureTheory

/-! ### 1. Entireness of the Mellin Transform -/

section Entireness

/-- If `φ : ℝ → ℂ` is piecewise `C¹` on `(0, ∞)` with finitely many singularities `S` and has
super-exponential logarithmic decay, then `mellin φ` is entire on `ℂ`. -/
theorem differentiable_mellin_of_piecewiseC1_logSuperExpDecay {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) :
    Differentiable ℂ (mellin φ) := fun s ↦
  mellin_differentiableAt_of_isBigO_rpow hφ.locallyIntegrableOn
    (hdec.isBigO_rpow_atTop (s.re + 1)) (lt_add_one s.re)
    (hdec.isBigO_rpow_nhdsGT_zero (s.re - 1)) (sub_one_lt s.re)

/-- If `φ : ℝ → ℂ` is piecewise smooth on `(0, ∞)` with finitely many singularities `S` and has
super-exponential logarithmic decay, then `mellin φ` is entire on `ℂ`. -/
theorem differentiable_mellin_of_piecewiseSmooth_logSuperExpDecay {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseSmoothPos φ S) (hdec : HasLogSuperExpDecay φ) :
    Differentiable ℂ (mellin φ) :=
  differentiable_mellin_of_piecewiseC1_logSuperExpDecay hφ.toPiecewiseC1Pos hdec

end Entireness

/-! ### 2. Exact Mellin–Euler Jump Identity -/

section JumpIdentity

private lemma cexp_mul_eq_phase_mul_mellinLogPullback (g : ℝ → ℂ) (s : ℂ) (u : ℝ) :
    Complex.exp (s * (u : ℂ)) * g (Real.exp u) =
      Complex.exp (((s.im * u : ℝ) : ℂ) * Complex.I) * mellinLogPullback s.re g (-u) := by
  rw [mellinLogPullback_apply, neg_neg, Complex.real_smul, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  conv_lhs => rw [← Complex.re_add_im s]
  push_cast
  ring

private lemma integrable_cexp_mul_comp_exp {g : ℝ → ℂ} {s : ℂ} (hg : MellinConvergent g s) :
    Integrable (fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) * g (Real.exp u)) volume := by
  have hint : Integrable (fun u : ℝ ↦ mellinLogPullback s.re g (-u)) volume :=
    (mellinConvergent_iff_integrable_mellinLogPullback.1 hg).comp_neg
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (((s.im * u : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  refine hint.norm.mono' ?_ ?_
  · exact (hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable).congr
      (.of_forall fun u ↦ (cexp_mul_eq_phase_mul_mellinLogPullback g s u).symm)
  · filter_upwards with u
    rw [cexp_mul_eq_phase_mul_mellinLogPullback, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integrable_jump_deriv {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) volume := by
  have h1 := (integrable_cexp_mul_comp_exp (hdec.mellinConvergent hφ s)).const_mul s
  have h2 := integrable_cexp_mul_comp_exp (hdec.mellinConvergent_euler hφ s)
  exact (h1.add h2).congr (.of_forall fun u ↦ by dsimp only [Pi.add_apply]; ring)

private lemma integral_cexp_mul_comp_exp_eq_mellin (g : ℝ → ℂ) (s : ℂ) :
    (∫ u : ℝ, Complex.exp (s * (u : ℂ)) * g (Real.exp u)) = mellin g s := by
  rw [mellin_eq_fourier_mellinLogPullback, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self (fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) * g (Real.exp u))]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [cexp_mul_eq_phase_mul_mellinLogPullback, neg_neg, smul_eq_mul]
  congr 2
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast
  field_simp [h2π]

private lemma tendsto_cexp_mul_comp_exp_zero_atTop {φ : ℝ → ℂ}
    (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    Tendsto (fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) * φ (Real.exp u)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|s.re| + 1)
  obtain ⟨C, hC, T, _, h⟩ := hdec.exp_decay_real N
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun u : ℝ ↦ C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (max T 0)] with u hu
  have hu0 : 0 < u := lt_of_le_of_lt (le_max_right T 0) hu
  have huT : T < |u| := by rw [abs_of_pos hu0]; exact lt_of_le_of_lt (le_max_left T 0) hu
  have hbd := (h u huT).1.le
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  calc Real.exp (s.re * u) * ‖φ (Real.exp u)‖
      ≤ Real.exp (s.re * u) * (C * Real.exp (-(N : ℝ) * |u|)) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = C * (Real.exp (s.re * u) * Real.exp (-(N : ℝ) * u)) := by
        rw [abs_of_pos hu0]; ring
    _ = C * Real.exp (s.re * u + -(N : ℝ) * u) := by rw [← Real.exp_add]
    _ ≤ C * Real.exp (-u) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        have hre : s.re ≤ |s.re| := le_abs_self _
        nlinarith

private lemma tendsto_cexp_mul_comp_exp_zero_atBot {φ : ℝ → ℂ}
    (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    Tendsto (fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) * φ (Real.exp u)) atBot (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|s.re| + 1)
  obtain ⟨C, hC, T, _, h⟩ := hdec.exp_decay_real N
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun u : ℝ ↦ C * Real.exp u) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_lt_atBot (min (-T) 0)] with u hu
  have hu0 : u < 0 := lt_of_lt_of_le hu (min_le_right (-T) 0)
  have huT : T < |u| := by
    rw [abs_of_neg hu0]
    have : u < -T := lt_of_lt_of_le hu (min_le_left (-T) 0)
    linarith
  have hbd := (h u huT).1.le
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  calc Real.exp (s.re * u) * ‖φ (Real.exp u)‖
      ≤ Real.exp (s.re * u) * (C * Real.exp (-(N : ℝ) * |u|)) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = C * (Real.exp (s.re * u) * Real.exp ((N : ℝ) * u)) := by
        rw [abs_of_neg hu0, mul_neg, neg_mul, neg_neg]; ring
    _ = C * Real.exp (s.re * u + (N : ℝ) * u) := by rw [← Real.exp_add]
    _ ≤ C * Real.exp u := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        have hre : -|s.re| ≤ s.re := neg_abs_le _
        nlinarith

private lemma hasDerivAt_cexp_mul_comp_exp {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (s : ℂ) {u : ℝ} (hu : u ∉ Real.log '' (S : Set ℝ)) :
    HasDerivAt (fun v : ℝ ↦ Complex.exp (s * (v : ℂ)) * φ (Real.exp v))
      (Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) u := by
  have hopen : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) := isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hnotS : Real.exp u ∉ (S : Set ℝ) := fun hmem ↦ hu ⟨Real.exp u, hmem, Real.log_exp u⟩
  have hdiff : DifferentiableAt ℝ φ (Real.exp u) :=
    (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds ⟨Real.exp_pos u, hnotS⟩)
  have h1 : HasDerivAt (fun v : ℝ ↦ Complex.exp (s * (v : ℂ)))
      (s * Complex.exp (s * (u : ℂ))) u := by
    have hc : HasDerivAt (fun v : ℝ ↦ s * (v : ℂ)) s u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul s
    simpa [mul_comm] using hc.cexp
  have h2 : HasDerivAt (fun v : ℝ ↦ φ (Real.exp v)) (eulerHomogOp φ (Real.exp u)) u := by
    rw [← deriv_comp_exp_eq_eulerHomogOp hdiff]
    exact (hdiff.hasDerivAt.scomp u (Real.hasDerivAt_exp u)).congr_deriv
      (by rw [deriv_comp_exp_eq_eulerHomogOp hdiff, eulerHomogOp_apply])
  have hmul : HasDerivAt (fun v : ℝ ↦ Complex.exp (s * (v : ℂ)) * φ (Real.exp v))
      (s * Complex.exp (s * (u : ℂ)) * φ (Real.exp u) +
        Complex.exp (s * (u : ℂ)) * eulerHomogOp φ (Real.exp u)) u :=
    h1.mul h2
  exact hmul.congr_deriv (by ring)

private lemma intervalIntegral_jump_deriv_Ioo {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) {a b : ℝ} (hab : a < b)
    (hdisj : Disjoint (Ioo a b) (Real.log '' (S : Set ℝ))) :
    (∫ u in a..b,
        Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) =
      Complex.exp (s * (b : ℂ)) * leftLim (fun v ↦ φ (Real.exp v)) b -
        Complex.exp (s * (a : ℂ)) * rightLim (fun v ↦ φ (Real.exp v)) a := by
  have hcomp := hφ.comp_exp
  have hF'int := integrable_jump_deriv hφ hdec s
  have hR : Tendsto (fun v : ℝ ↦ Complex.exp (s * (v : ℂ)) * φ (Real.exp v)) (𝓝[>] a)
      (𝓝 (Complex.exp (s * (a : ℂ)) * rightLim (fun v ↦ φ (Real.exp v)) a)) := by
    have hexp : ContinuousAt (fun v : ℝ ↦ Complex.exp (s * (v : ℂ))) a := by fun_prop
    exact (hexp.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_rightLim_of_tendsto (hcomp.hasRightLim_all a))
  have hL : Tendsto (fun v : ℝ ↦ Complex.exp (s * (v : ℂ)) * φ (Real.exp v)) (𝓝[<] b)
      (𝓝 (Complex.exp (s * (b : ℂ)) * leftLim (fun v ↦ φ (Real.exp v)) b)) := by
    have hexp : ContinuousAt (fun v : ℝ ↦ Complex.exp (s * (v : ℂ))) b := by fun_prop
    exact (hexp.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_leftLim_of_tendsto (hcomp.hasLeftLim_all b))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab ?_
    hF'int.intervalIntegrable hR hL
  intro u hu
  exact hasDerivAt_cexp_mul_comp_exp hφ s (Set.disjoint_left.mp hdisj hu)

private lemma setIntegral_jump_deriv_Iic {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) {b : ℝ}
    (hdisj : Disjoint (Iio b) (Real.log '' (S : Set ℝ))) :
    (∫ u in Iic b,
        Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) =
      Complex.exp (s * (b : ℂ)) * leftLim (fun v ↦ φ (Real.exp v)) b := by
  have hcomp := hφ.comp_exp
  have hF'int := integrable_jump_deriv hφ hdec s
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ u in R..b,
      Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) atBot
      (𝓝 (∫ u in Iic b,
        Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u)))) :=
    intervalIntegral_tendsto_integral_Iic b hF'int.integrableOn tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦
      Complex.exp (s * (b : ℂ)) * leftLim (fun v ↦ φ (Real.exp v)) b -
        Complex.exp (s * (R : ℂ)) * φ (Real.exp R)) atBot
      (𝓝 (Complex.exp (s * (b : ℂ)) * leftLim (fun v ↦ φ (Real.exp v)) b)) := by
    simpa using tendsto_const_nhds.sub (tendsto_cexp_mul_comp_exp_zero_atBot hdec s)
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [eventually_lt_atBot b] with R hRb
  have hdisjRb : Disjoint (Ioo R b) (Real.log '' (S : Set ℝ)) :=
    hdisj.mono_left (fun u hu ↦ hu.2)
  have hcontR : ContinuousAt (fun v ↦ φ (Real.exp v)) R :=
    hcomp.continuousAt_of_notMem (Set.disjoint_left.mp hdisj hRb)
  rw [intervalIntegral_jump_deriv_Ioo hφ hdec s hRb hdisjRb, hcontR.continuousWithinAt.rightLim_eq]

private lemma setIntegral_jump_deriv_Ioi_disj {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) {a : ℝ}
    (hdisj : Disjoint (Ioi a) (Real.log '' (S : Set ℝ))) :
    (∫ u in Ioi a,
        Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) =
      -(Complex.exp (s * (a : ℂ)) * rightLim (fun v ↦ φ (Real.exp v)) a) := by
  have hcomp := hφ.comp_exp
  have hF'int := integrable_jump_deriv hφ hdec s
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ u in a..R,
      Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) atTop
      (𝓝 (∫ u in Ioi a,
        Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u)))) :=
    intervalIntegral_tendsto_integral_Ioi a hF'int.integrableOn tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦
      Complex.exp (s * (R : ℂ)) * φ (Real.exp R) -
        Complex.exp (s * (a : ℂ)) * rightLim (fun v ↦ φ (Real.exp v)) a) atTop
      (𝓝 (-(Complex.exp (s * (a : ℂ)) * rightLim (fun v ↦ φ (Real.exp v)) a))) := by
    simpa using (tendsto_cexp_mul_comp_exp_zero_atTop hdec s).sub tendsto_const_nhds
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [eventually_gt_atTop a] with R haR
  have hdisjaR : Disjoint (Ioo a R) (Real.log '' (S : Set ℝ)) :=
    hdisj.mono_left (fun u hu ↦ hu.1)
  have hcontR : ContinuousAt (fun v ↦ φ (Real.exp v)) R :=
    hcomp.continuousAt_of_notMem (Set.disjoint_left.mp hdisj haR)
  rw [intervalIntegral_jump_deriv_Ioo hφ hdec s haR hdisjaR, hcontR.continuousWithinAt.leftLim_eq]

private lemma setIntegral_jump_deriv_Ioi_of_sorted {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    ∀ (L : List ℝ) (a : ℝ), L.Pairwise (· < ·) → (∀ x ∈ L, a < x) →
      (∀ u ∈ Real.log '' (S : Set ℝ), a < u → u ∈ L) →
      (∫ u in Ioi a,
          Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) =
        -(Complex.exp (s * (a : ℂ)) * rightLim (fun v ↦ φ (Real.exp v)) a) +
          (L.map fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) *
            (leftLim (fun v ↦ φ (Real.exp v)) u - rightLim (fun v ↦ φ (Real.exp v)) u)).sum := by
  have hF'int := integrable_jump_deriv hφ hdec s
  intro L
  induction L with
  | nil =>
    intro a _ _ hcov
    have hdisj : Disjoint (Ioi a) (Real.log '' (S : Set ℝ)) :=
      Set.disjoint_left.mpr fun u hu hmem ↦ by simpa using hcov u hmem hu
    simpa using setIntegral_jump_deriv_Ioi_disj hφ hdec s hdisj
  | cons b rest ih =>
    intro a hpw hgt hcov
    rw [List.pairwise_cons] at hpw
    have hab : a < b := hgt b (List.mem_cons_self ..)
    have hdisj_ab : Disjoint (Ioo a b) (Real.log '' (S : Set ℝ)) := by
      refine Set.disjoint_left.mpr fun u hu hmem ↦ ?_
      rcases List.mem_cons.mp (hcov u hmem hu.1) with rfl | hrest
      · exact hu.2.ne rfl
      · exact (hpw.1 u hrest).not_gt hu.2
    have hcov_rest : ∀ u ∈ Real.log '' (S : Set ℝ), b < u → u ∈ rest := by
      intro u hmem hbu
      rcases List.mem_cons.mp (hcov u hmem (hab.trans hbu)) with rfl | hrest
      · exact (lt_irrefl _ hbu).elim
      · exact hrest
    have hunion : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hab.le).symm
    have hdisj_sets : Disjoint (Ioc a b) (Ioi b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [hunion, setIntegral_union hdisj_sets measurableSet_Ioi hF'int.integrableOn
      hF'int.integrableOn, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral_jump_deriv_Ioo hφ hdec s hab hdisj_ab,
      ih b hpw.2 hpw.1 hcov_rest]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **Exact Mellin–Euler jump identity**: if `φ : ℝ → ℂ` is piecewise `C¹` on `(0, ∞)` with
finitely many isolated jump singularities `S ⊂ (0, ∞)` and super-exponential logarithmic decay,
then for every `s : ℂ`,
`s * mellin φ s = -mellin (eulerHomogOp φ) s - ∑ t ∈ S, (t : ℂ)^s * (rightLim φ t - leftLim φ t)`.
-/
theorem mul_mellin_eq_neg_mellin_euler_sub_jumps {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    s * mellin φ s =
      -mellin (eulerHomogOp φ) s -
        ∑ t ∈ S, (t : ℂ) ^ s * (rightLim φ t - leftLim φ t) := by
  classical
  have hF'int := integrable_jump_deriv hφ hdec s
  have h1 := integrable_cexp_mul_comp_exp (hdec.mellinConvergent hφ s)
  have h2 := integrable_cexp_mul_comp_exp (hdec.mellinConvergent_euler hφ s)
  have hlhs : (∫ u : ℝ,
      Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) =
      s * mellin φ s + mellin (eulerHomogOp φ) s := by
    have hrew : (fun u : ℝ ↦
        Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) =
        fun u : ℝ ↦ s * (Complex.exp (s * (u : ℂ)) * φ (Real.exp u)) +
          Complex.exp (s * (u : ℂ)) * eulerHomogOp φ (Real.exp u) := by
      ext u; ring
    rw [hrew, integral_add (h1.const_mul s) h2, integral_const_mul,
      integral_cexp_mul_comp_exp_eq_mellin, integral_cexp_mul_comp_exp_eq_mellin]
  set U : Finset ℝ := S.image Real.log
  set L : List ℝ := U.sort (· ≤ ·)
  have hL_nodup : L.Nodup := U.sort_nodup (· ≤ ·)
  have hL_pw : L.Pairwise (· < ·) :=
    ((U.pairwise_sort (· ≤ ·)).and hL_nodup).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  have hmem_L : ∀ u : ℝ, u ∈ L ↔ u ∈ U := fun u ↦ U.mem_sort (· ≤ ·)
  have hsum_L : (L.map fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) *
      (leftLim (fun v ↦ φ (Real.exp v)) u - rightLim (fun v ↦ φ (Real.exp v)) u)).sum =
      -∑ t ∈ S, (t : ℂ) ^ s * (rightLim φ t - leftLim φ t) := by
    have hto : L.toFinset = U := by
      ext u; simp [hmem_L]
    have hLsum : (L.map fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) *
        (leftLim (fun v ↦ φ (Real.exp v)) u - rightLim (fun v ↦ φ (Real.exp v)) u)).sum =
        ∑ u ∈ U, Complex.exp (s * (u : ℂ)) *
          (leftLim (fun v ↦ φ (Real.exp v)) u - rightLim (fun v ↦ φ (Real.exp v)) u) := by
      rw [← hto, List.sum_toFinset _ hL_nodup]
    rw [hLsum, Finset.sum_image (by
      intro x hx y hy hxy
      exact Real.log_injOn_pos (hφ.pos x hx) (hφ.pos y hy) hxy), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : 0 < t := hφ.pos t ht
    rw [leftLim_comp_exp, rightLim_comp_exp, Real.exp_log ht0,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      Complex.ofReal_log ht0.le, mul_comm (Complex.log (t : ℂ)) s]
    ring
  have hint_eq : (∫ u : ℝ,
      Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) =
      (L.map fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) *
        (leftLim (fun v ↦ φ (Real.exp v)) u - rightLim (fun v ↦ φ (Real.exp v)) u)).sum := by
    cases hL : L with
    | nil =>
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have : Real.log t ∈ L := (hmem_L _).mpr (Finset.mem_image_of_mem Real.log ht)
        rw [hL] at this
        simp at this
      have hderiv_all : ∀ u : ℝ,
          HasDerivAt (fun v : ℝ ↦ Complex.exp (s * (v : ℂ)) * φ (Real.exp v))
            (Complex.exp (s * (u : ℂ)) * (s * φ (Real.exp u) + eulerHomogOp φ (Real.exp u))) u :=
        fun u ↦ hasDerivAt_cexp_mul_comp_exp hφ s (by simp [hS_empty])
      simpa using integral_eq_zero_of_hasDerivAt_of_integrable hderiv_all hF'int h1
    | cons b rest =>
      rw [hL] at hL_pw
      rw [List.pairwise_cons] at hL_pw
      have hdisj_Iio : Disjoint (Iio b) (Real.log '' (S : Set ℝ)) := by
        refine Set.disjoint_left.mpr fun u hu hmem ↦ ?_
        obtain ⟨t, htS, rfl⟩ := hmem
        have hmemL : Real.log t ∈ b :: rest := by
          rw [← hL]
          exact (hmem_L _).mpr (Finset.mem_image_of_mem Real.log htS)
        rcases List.mem_cons.mp hmemL with heq | hrest
        · exact hu.ne heq
        · exact (hL_pw.1 _ hrest).not_gt hu
      have hcov_rest : ∀ u ∈ Real.log '' (S : Set ℝ), b < u → u ∈ rest := by
        rintro _ ⟨t, htS, rfl⟩ hbu
        have hmemL : Real.log t ∈ b :: rest := by
          rw [← hL]
          exact (hmem_L _).mpr (Finset.mem_image_of_mem Real.log htS)
        rcases List.mem_cons.mp hmemL with heq | hrest
        · exact (hbu.ne' heq).elim
        · exact hrest
      have hsplit := integral_add_compl (s := Iic b) measurableSet_Iic hF'int
      rw [compl_Iic] at hsplit
      rw [← hsplit, setIntegral_jump_deriv_Iic hφ hdec s hdisj_Iio,
        setIntegral_jump_deriv_Ioi_of_sorted hφ hdec s rest b hL_pw.2 hL_pw.1 hcov_rest]
      simp only [List.map_cons, List.sum_cons]
      ring
  have hcomb : s * mellin φ s + mellin (eulerHomogOp φ) s =
      -∑ t ∈ S, (t : ℂ) ^ s * (rightLim φ t - leftLim φ t) := by
    rw [← hlhs, hint_eq, hsum_L]
  linear_combination hcomb

/-- Exact Mellin–Euler jump identity for piecewise smooth functions on `(0, ∞)`. -/
theorem mul_mellin_eq_neg_mellin_euler_sub_jumps_of_piecewiseSmooth {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseSmoothPos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    s * mellin φ s =
      -mellin (eulerHomogOp φ) s -
        ∑ t ∈ S, (t : ℂ) ^ s * (rightLim φ t - leftLim φ t) :=
  mul_mellin_eq_neg_mellin_euler_sub_jumps hφ.toPiecewiseC1Pos hdec s

end JumpIdentity

/-! ### 3. Uniform Vertical-Strip `|s|⁻¹` Decay -/

section VerticalStripDecay

private lemma integrableOn_rpow_mul_norm_of_mellinConvergent {g : ℝ → ℂ} {σ : ℝ}
    (hσ : MellinConvergent g (σ : ℂ)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * ‖g t‖) (Ioi 0) volume :=
  IntegrableOn.congr_fun hσ.norm (fun t ht ↦ by
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp) measurableSet_Ioi

/-- For any function `g : ℝ → ℂ` that is Mellin convergent at real abscissae `a` and `b`, the
weighted `L¹` seminorm `mellinL1Norm g σ` is bounded on `[a, b]` by
`mellinL1Norm g a + mellinL1Norm g b`. -/
theorem mellinL1Norm_le_add_of_mem_Icc {g : ℝ → ℂ} {a b σ : ℝ}
    (ha : MellinConvergent g (a : ℂ)) (hb : MellinConvergent g (b : ℂ))
    (hσa : a ≤ σ) (hσb : σ ≤ b) :
    mellinL1Norm g σ ≤ mellinL1Norm g a + mellinL1Norm g b := by
  have hint_a := integrableOn_rpow_mul_norm_of_mellinConvergent ha
  have hint_b := integrableOn_rpow_mul_norm_of_mellinConvergent hb
  have hσ : MellinConvergent g (σ : ℂ) :=
    ha.mono_strip hb (by simpa using hσa) (by simpa using hσb)
  have hint_σ := integrableOn_rpow_mul_norm_of_mellinConvergent hσ
  rw [mellinL1Norm_def, mellinL1Norm_def, mellinL1Norm_def, ← integral_add hint_a hint_b]
  refine setIntegral_mono_on hint_σ (hint_a.add hint_b) measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have hrpow : t ^ (σ - 1) ≤ t ^ (a - 1) + t ^ (b - 1) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have hle : t ^ (σ - 1) ≤ t ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      linarith [Real.rpow_nonneg ht0.le (b - 1)]
    · have hle : t ^ (σ - 1) ≤ t ^ (b - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      linarith [Real.rpow_nonneg ht0.le (a - 1)]
  calc t ^ (σ - 1) * ‖g t‖ ≤ (t ^ (a - 1) + t ^ (b - 1)) * ‖g t‖ :=
        mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
    _ = t ^ (a - 1) * ‖g t‖ + t ^ (b - 1) * ‖g t‖ := add_mul _ _ _

/-- **Uniform vertical-strip `|s|⁻¹` decay (multiplicative form)**: for a piecewise `C¹` function
`φ` on `(0, ∞)` with finitely many jump singularities `S` and super-exponential logarithmic decay,
on any closed vertical strip `a ≤ s.re ≤ b` there exists `C ≥ 0` such that
`‖s‖ * ‖mellin φ s‖ ≤ C`. -/
theorem exists_bound_norm_mul_mellin_verticalStrip {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖s‖ * ‖mellin φ s‖ ≤ C := by
  let C : ℝ := mellinL1Norm (eulerHomogOp φ) a + mellinL1Norm (eulerHomogOp φ) b +
    ∑ t ∈ S, max (t ^ a) (t ^ b) * ‖rightLim φ t - leftLim φ t‖
  have hC0 : 0 ≤ C := by
    refine add_nonneg (add_nonneg (mellinL1Norm_nonneg _ _) (mellinL1Norm_nonneg _ _)) ?_
    refine Finset.sum_nonneg fun t ht ↦ mul_nonneg ?_ (norm_nonneg _)
    exact le_trans (Real.rpow_nonneg (hφ.pos t ht).le a) (le_max_left _ _)
  refine ⟨C, hC0, fun s hsa hsb ↦ ?_⟩
  rw [← norm_mul, mul_mellin_eq_neg_mellin_euler_sub_jumps hφ hdec s]
  calc ‖-mellin (eulerHomogOp φ) s - ∑ t ∈ S, (t : ℂ) ^ s * (rightLim φ t - leftLim φ t)‖
      ≤ ‖-mellin (eulerHomogOp φ) s‖ +
          ‖∑ t ∈ S, (t : ℂ) ^ s * (rightLim φ t - leftLim φ t)‖ := norm_sub_le _ _
    _ = ‖mellin (eulerHomogOp φ) s‖ +
          ‖∑ t ∈ S, (t : ℂ) ^ s * (rightLim φ t - leftLim φ t)‖ := by rw [norm_neg]
    _ ≤ mellinL1Norm (eulerHomogOp φ) s.re +
          ∑ t ∈ S, ‖(t : ℂ) ^ s * (rightLim φ t - leftLim φ t)‖ :=
        add_le_add (norm_mellin_le_mellinL1Norm (eulerHomogOp φ) s) (norm_sum_le _ _)
    _ ≤ (mellinL1Norm (eulerHomogOp φ) a + mellinL1Norm (eulerHomogOp φ) b) +
          ∑ t ∈ S, max (t ^ a) (t ^ b) * ‖rightLim φ t - leftLim φ t‖ := by
        refine add_le_add (mellinL1Norm_le_add_of_mem_Icc (hdec.mellinConvergent_euler hφ a)
          (hdec.mellinConvergent_euler hφ b) hsa hsb) ?_
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht0 : 0 < t := hφ.pos t ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rcases le_or_gt t 1 with ht1 | ht1
        · exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hsa).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le ht1.le hsb).trans (le_max_right _ _)

/-- **Uniform vertical-strip `|s|⁻¹` decay (quotient form)**: on any closed vertical strip
`a ≤ s.re ≤ b`, there exists `C ≥ 0` such that `‖mellin φ s‖ ≤ C / ‖s‖` for all `s ≠ 0`. -/
theorem exists_bound_norm_mellin_div_norm_verticalStrip {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ 0 → ‖mellin φ s‖ ≤ C / ‖s‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_norm_mul_mellin_verticalStrip hφ hdec a b
  refine ⟨C, hC0, fun s hsa hsb hs0 ↦ ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hs0), mul_comm]
  exact hC s hsa hsb

/-- **Uniform vertical-strip `O(|s|⁻¹)` asymptotics**: on any closed vertical strip
`{s : ℂ | a ≤ s.re ∧ s.re ≤ b}`, `mellin φ s = O(‖s‖⁻¹)` along `cocompact ℂ`. -/
theorem isBigO_mellin_inv_verticalStrip {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (a b : ℝ) :
    (fun s : ℂ ↦ mellin φ s) =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | a ≤ s.re ∧ s.re ≤ b}]
      (fun s : ℂ ↦ ‖s‖⁻¹) := by
  obtain ⟨C, _, hC⟩ := exists_bound_norm_mellin_div_norm_verticalStrip hφ hdec a b
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hne0 : ∀ᶠ s : ℂ in cocompact ℂ, s ≠ 0 := by
    have hmem : ({(0 : ℂ)} : Set ℂ)ᶜ ∈ cocompact ℂ :=
      Filter.mem_cocompact.mpr ⟨{(0 : ℂ)}, isCompact_singleton, Subset.rfl⟩
    exact Filter.eventually_of_mem hmem fun s hs ↦ hs
  have hstrip : ∀ᶠ s : ℂ in cocompact ℂ ⊓ 𝓟 {s : ℂ | a ≤ s.re ∧ s.re ≤ b},
      s ≠ 0 ∧ a ≤ s.re ∧ s.re ≤ b :=
    (hne0.filter_mono inf_le_left).and
      (Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h))
  filter_upwards [hstrip] with s ⟨hs0, hsa, hsb⟩
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg s)), ← div_eq_mul_inv]
  exact hC s hsa hsb hs0

/-- Uniform vertical-strip `|s|⁻¹` decay (multiplicative form) for piecewise smooth functions. -/
theorem exists_bound_norm_mul_mellin_verticalStrip_of_piecewiseSmooth {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseSmoothPos φ S) (hdec : HasLogSuperExpDecay φ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖s‖ * ‖mellin φ s‖ ≤ C :=
  exists_bound_norm_mul_mellin_verticalStrip hφ.toPiecewiseC1Pos hdec a b

/-- Uniform vertical-strip `|s|⁻¹` decay (quotient form) for piecewise smooth functions. -/
theorem exists_bound_norm_mellin_div_norm_verticalStrip_of_piecewiseSmooth {φ : ℝ → ℂ}
    {S : Finset ℝ} (hφ : IsPiecewiseSmoothPos φ S) (hdec : HasLogSuperExpDecay φ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ 0 → ‖mellin φ s‖ ≤ C / ‖s‖ :=
  exists_bound_norm_mellin_div_norm_verticalStrip hφ.toPiecewiseC1Pos hdec a b

/-- Uniform vertical-strip `O(|s|⁻¹)` asymptotics for piecewise smooth functions. -/
theorem isBigO_mellin_inv_verticalStrip_of_piecewiseSmooth {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseSmoothPos φ S) (hdec : HasLogSuperExpDecay φ) (a b : ℝ) :
    (fun s : ℂ ↦ mellin φ s) =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | a ≤ s.re ∧ s.re ≤ b}]
      (fun s : ℂ ↦ ‖s‖⁻¹) :=
  isBigO_mellin_inv_verticalStrip hφ.toPiecewiseC1Pos hdec a b

end VerticalStripDecay

end MeasureTheory
