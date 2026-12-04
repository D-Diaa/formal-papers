/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.FourierJump
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.JumpMellin
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.LogDecayChar
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.PiecewiseSmooth

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Complements on Multiplicative Poisson Summation with Isolated Jump Singularities

This module re-exports the piecewise regularity, logarithmic super-exponential decay, character
logarithm, Mellin jump-decay, and periodic piecewise-`C¹` Dirichlet–Jordan convergence modules,
and proves the multiplicative Poisson summation formula on `(0, ∞)` and its quotients by the
discrete cyclic subgroups `θ^ℤ` (`0 < θ`, `θ ≠ 1`) for functions with isolated jump singularities:

1. **Exponential `ℤ`-periodization**: `MeasureTheory.periodizeExp φ x = ∑' m : ℤ, φ (exp (x + m))`
   is `1`-periodic and piecewise `C¹` with locally finite singularity set
   `{x | ∃ e ∈ Real.log '' S, ∃ m : ℤ, x = e + m}`, commutes with one-sided limits and
   `symmLimAvg` via dominated convergence, and has `m`-th Fourier coefficient
   `mellin φ (-2 * Real.pi * Complex.I * m)`.
2. **Multiplicative Poisson summation for `θ = e` and general `θ ∈ (0, ∞) \ {1}`**:
   * `MeasureTheory.tendsto_multiplicative_poisson_exp` and
     `MeasureTheory.tendsto_multiplicative_poisson_exp_pos` establish the base case `θ = e`.
   * `MeasureTheory.tendsto_multiplicative_poisson` proves for every `0 < θ`, `θ ≠ 1`,
     character `χ : zpowSubgroup θ hθ →* Circle`, logarithmic representative `c` satisfying
     `IsLogCharVal θ hθ χ c`, shift `s : ℂ`, and basepoint `0 < u`:
     ```
     (1 / |Real.log θ|) * ∑_{|m| ≤ N}
       (u : ℂ) ^ (-(c + 2π i m / log θ)) * mellin φ (s + c + 2π i m / log θ)
       → ∑' m : ℤ, ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (θ ^ m) : ℂ) * symmLimAvg φ (u * θ ^ m)
     ```
     as `N → ∞`, together with specializations at `u = 1`, `s = 0`, continuity orbits, piecewise
     smooth functions, and branch independence in the choice of `c = log χ(θ)`.
3. **Concrete non-vacuity and sharpness witness**: `MeasureTheory.halfGaussJump`
   (`t ↦ if t ≤ 1 then exp(-(log t)²) else 0`) is piecewise smooth with a genuine jump `-1 ≠ 0` at
   `t = 1`, satisfies `HasLogSuperExpDecay`, has an entire Mellin transform with uniform
   vertical-strip `|s|⁻¹` decay, and instantiates multiplicative Poisson summation with a strictly
   positive real limit `≥ 1 / 2` at `u = 1`.

## Main declarations

* `MeasureTheory.periodizeExp`, `MeasureTheory.periodizeExp_periodic`,
  `MeasureTheory.periodizeExp_isPiecewiseC1Real`, `MeasureTheory.rightLim_periodizeExp`,
  `MeasureTheory.leftLim_periodizeExp`, `MeasureTheory.symmLimAvg_periodizeExp`,
  `MeasureTheory.periodicFourierCoeff_periodizeExp`.
* `MeasureTheory.tendsto_multiplicative_poisson_exp`,
  `MeasureTheory.tendsto_multiplicative_poisson_exp_pos`,
  `MeasureTheory.tendsto_multiplicative_poisson`,
  `MeasureTheory.tendsto_multiplicative_poisson_of_piecewiseSmooth`,
  `MeasureTheory.tendsto_multiplicative_poisson_one`,
  `MeasureTheory.tendsto_multiplicative_poisson_zero`,
  `MeasureTheory.tendsto_multiplicative_poisson_of_notMem`,
  `MeasureTheory.tendsto_multiplicative_poisson_branch_independent`.
* `MeasureTheory.halfGaussJump`, `MeasureTheory.isPiecewiseSmoothPos_halfGaussJump`,
  `MeasureTheory.hasLogSuperExpDecay_halfGaussJump`, `MeasureTheory.jump_halfGaussJump_one`,
  `MeasureTheory.exists_piecewiseSmooth_mellin_entire_decay_and_poisson`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Real Topology

namespace MeasureTheory

/-! ### 1. Exponential `ℤ`-Periodization and Its Fourier Coefficients -/

section PeriodizeExp

/-- The `1`-periodic exponential periodization `x ↦ ∑' m : ℤ, φ (Real.exp (x + m))` of a function
`φ : ℝ → ℂ` on `(0, ∞)`. -/
def periodizeExp (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' m : ℤ, φ (Real.exp (x + (m : ℝ)))

/-- Function-level unfolding of `MeasureTheory.periodizeExp`. -/
theorem periodizeExp_def (φ : ℝ → ℂ) :
    periodizeExp φ = fun x : ℝ ↦ ∑' m : ℤ, φ (Real.exp (x + (m : ℝ))) := by rfl

/-- Pointwise evaluation of `MeasureTheory.periodizeExp`. -/
@[simp, grind =]
theorem periodizeExp_apply (φ : ℝ → ℂ) (x : ℝ) :
    periodizeExp φ x = ∑' m : ℤ, φ (Real.exp (x + (m : ℝ))) := by rfl

private lemma summable_exp_neg_abs_int (K : ℝ) :
    Summable fun m : ℤ ↦ K * Real.exp (-|(m : ℝ)|) := by
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hnat : Summable fun n : ℕ ↦ Real.exp (-|(n : ℝ)|) := by
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-1 : ℝ)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1; ring
  have hint : Summable fun m : ℤ ↦ Real.exp (-|(m : ℝ)|) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using hnat
    · simpa using hnat
  exact hint.mul_left K

private lemma exists_summable_bound_on_Icc {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (a b : ℝ) :
    ∃ bound : ℤ → ℝ, Summable bound ∧
      ∀ x ∈ Icc a b, ∀ m : ℤ,
        ‖φ (Real.exp (x + (m : ℝ)))‖ ≤ bound m ∧
        ‖eulerHomogOp φ (Real.exp (x + (m : ℝ)))‖ ≤ bound m := by
  obtain ⟨C, hC, T, hT, hdecay⟩ := hdec.exp_decay_real 1
  set R₀ : ℝ := max |a| |b|
  set R : ℝ := R₀ + T + 1
  have hcomp := hφ.comp_exp
  obtain ⟨M₁, hM₁0, hM₁⟩ := hcomp.exists_norm_le_on_Icc (-R) R
  obtain ⟨M₂, hM₂0, hM₂⟩ := hcomp.exists_norm_deriv_le_on_Icc (-R) R
  set M_S : ℝ := ∑ t ∈ S, ‖eulerHomogOp φ t‖
  have hMS0 : 0 ≤ M_S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set M : ℝ := max M₁ (M₂ + M_S)
  have hM0 : 0 ≤ M := le_trans hM₁0 (le_max_left _ _)
  set K : ℝ := max (M * Real.exp (R₀ + T)) (C * Real.exp R₀)
  refine ⟨fun m : ℤ ↦ K * Real.exp (-|(m : ℝ)|), summable_exp_neg_abs_int K, fun x hx m ↦ ?_⟩
  have hxR₀ : |x| ≤ R₀ := by
    rw [abs_le]
    have ha : -|a| ≤ a := neg_abs_le a
    have hb : b ≤ |b| := le_abs_self b
    exact ⟨by linarith [le_max_left |a| |b|, hx.1], by linarith [le_max_right |a| |b|, hx.2]⟩
  by_cases hbig : T < |x + (m : ℝ)|
  · have hbd := hdecay (x + (m : ℝ)) hbig
    have htri : |(m : ℝ)| - R₀ ≤ |x + (m : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub (m : ℝ) (-x)
      rw [sub_neg_eq_add, abs_neg, add_comm] at h1
      linarith
    have hexp : C * Real.exp (-(1 : ℕ) * |x + (m : ℝ)|) ≤ K * Real.exp (-|(m : ℝ)|) := by
      calc C * Real.exp (-(1 : ℕ) * |x + (m : ℝ)|)
          = C * Real.exp (-|x + (m : ℝ)|) := by simp
        _ ≤ C * Real.exp (R₀ - |(m : ℝ)|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
        _ = (C * Real.exp R₀) * Real.exp (-|(m : ℝ)|) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ K * Real.exp (-|(m : ℝ)|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact ⟨hbd.1.le.trans hexp, hbd.2.le.trans hexp⟩
  · push Not at hbig
    have hu_mem : x + (m : ℝ) ∈ Icc (-R) R := by
      have hR₀0 : 0 ≤ R₀ := le_trans (abs_nonneg a) (le_max_left _ _)
      have habs := abs_le.mp hbig
      exact ⟨by linarith, by linarith⟩
    have hm_le : |(m : ℝ)| ≤ R₀ + T := by
      have h1 : |(m : ℝ)| = |(x + (m : ℝ)) - x| := by ring_nf
      rw [h1]
      exact (abs_sub _ _).trans (by linarith)
    have hMle : M ≤ K * Real.exp (-|(m : ℝ)|) := by
      calc M = (M * Real.exp (R₀ + T)) * Real.exp (-(R₀ + T)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ K * Real.exp (-(R₀ + T)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ K * Real.exp (-|(m : ℝ)|) := by
            have hK0 : 0 ≤ K := le_trans (mul_nonneg hM0 (Real.exp_pos _).le) (le_max_left _ _)
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK0
    constructor
    · exact ((hM₁ (x + (m : ℝ)) hu_mem).trans (le_max_left _ _)).trans hMle
    · by_cases hmemS : Real.exp (x + (m : ℝ)) ∈ S
      · have hleS : ‖eulerHomogOp φ (Real.exp (x + (m : ℝ)))‖ ≤ M_S :=
          Finset.single_le_sum (f := fun t ↦ ‖eulerHomogOp φ t‖)
            (fun _ _ ↦ norm_nonneg _) hmemS
        exact (le_trans hleS (by linarith [le_max_right M₁ (M₂ + M_S)])).trans hMle
      · have hopen : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) :=
          isOpen_Ioi.sdiff S.finite_toSet.isClosed
        have hdiff : DifferentiableAt ℝ φ (Real.exp (x + (m : ℝ))) :=
          (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
            (hopen.mem_nhds ⟨Real.exp_pos _, hmemS⟩)
        rw [← deriv_comp_exp_eq_eulerHomogOp hdiff]
        have hle2 := hM₂ (x + (m : ℝ)) hu_mem
        exact (le_trans hle2 (by linarith [le_max_right M₁ (M₂ + M_S)])).trans hMle

/-- For piecewise `C¹` `φ` with super-exponential logarithmic decay, `m ↦ φ (Real.exp (x + m))`
is summable for every `x : ℝ`. -/
theorem summable_comp_exp_add_int {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (x : ℝ) :
    Summable fun m : ℤ ↦ φ (Real.exp (x + (m : ℝ))) := by
  obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec x x
  exact hsum.of_norm_bounded fun m ↦ (hbd x ⟨le_rfl, le_rfl⟩ m).1

/-- `periodizeExp φ` is `1`-periodic on `ℝ`. -/
theorem periodizeExp_periodic (φ : ℝ → ℂ) : Function.Periodic (periodizeExp φ) 1 := by
  intro x
  rw [periodizeExp_apply, periodizeExp_apply]
  refine (tsum_congr fun m : ℤ ↦ ?_).trans
    (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun m : ℤ ↦ φ (Real.exp (x + (m : ℝ)))))
  simp only [Equiv.coe_addRight]
  congr 2
  push_cast
  ring

private lemma tendsto_add_const_nhdsGT (x c : ℝ) :
    Tendsto (fun u : ℝ ↦ u + c) (𝓝[>] x) (𝓝[>] (x + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : x < u)
  change x + c < u + c; linarith

private lemma tendsto_add_const_nhdsLT (x c : ℝ) :
    Tendsto (fun u : ℝ ↦ u + c) (𝓝[<] x) (𝓝[<] (x + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < x)
  change u + c < x + c; linarith

private lemma tendsto_comp_exp_add_int_nhdsGT {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (x : ℝ) (m : ℤ) :
    Tendsto (fun u : ℝ ↦ φ (Real.exp (u + (m : ℝ)))) (𝓝[>] x)
      (𝓝 (rightLim φ (Real.exp (x + (m : ℝ))))) := by
  have h1 := tendsto_rightLim_of_tendsto (hφ.comp_exp.hasRightLim_all (x + (m : ℝ)))
  rw [rightLim_comp_exp] at h1
  exact h1.comp (tendsto_add_const_nhdsGT x (m : ℝ))

private lemma tendsto_comp_exp_add_int_nhdsLT {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (x : ℝ) (m : ℤ) :
    Tendsto (fun u : ℝ ↦ φ (Real.exp (u + (m : ℝ)))) (𝓝[<] x)
      (𝓝 (leftLim φ (Real.exp (x + (m : ℝ))))) := by
  have h1 := tendsto_leftLim_of_tendsto (hφ.comp_exp.hasLeftLim_all (x + (m : ℝ)))
  rw [leftLim_comp_exp] at h1
  exact h1.comp (tendsto_add_const_nhdsLT x (m : ℝ))

/-- Right limit of `periodizeExp φ` equals the `tsum` of right limits of `φ` along the `e^ℤ`-orbit.
-/
theorem rightLim_periodizeExp {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (x : ℝ) :
    rightLim (periodizeExp φ) x = ∑' m : ℤ, rightLim φ (Real.exp (x + (m : ℝ))) := by
  obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (x - 1) (x + 1)
  have hev : ∀ᶠ u in 𝓝[>] x, ∀ m : ℤ, ‖φ (Real.exp (u + (m : ℝ)))‖ ≤ bound m := by
    filter_upwards [Ioc_mem_nhdsGT (lt_add_one x)] with u hu m
    exact (hbd u ⟨by linarith [hu.1], hu.2⟩ m).1
  exact rightLim_eq_of_tendsto
    (tendsto_tsum_of_dominated_convergence hsum (tendsto_comp_exp_add_int_nhdsGT hφ x) hev)

/-- Left limit of `periodizeExp φ` equals the `tsum` of left limits of `φ` along the `e^ℤ`-orbit.
-/
theorem leftLim_periodizeExp {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (x : ℝ) :
    leftLim (periodizeExp φ) x = ∑' m : ℤ, leftLim φ (Real.exp (x + (m : ℝ))) := by
  obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (x - 1) (x + 1)
  have hev : ∀ᶠ u in 𝓝[<] x, ∀ m : ℤ, ‖φ (Real.exp (u + (m : ℝ)))‖ ≤ bound m := by
    filter_upwards [Ico_mem_nhdsLT (sub_one_lt x)] with u hu m
    exact (hbd u ⟨hu.1, by linarith [hu.2]⟩ m).1
  exact leftLim_eq_of_tendsto
    (tendsto_tsum_of_dominated_convergence hsum (tendsto_comp_exp_add_int_nhdsLT hφ x) hev)

/-- `symmLimAvg (periodizeExp φ) x = ∑' m : ℤ, symmLimAvg φ (Real.exp (x + m))`. -/
theorem symmLimAvg_periodizeExp {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (x : ℝ) :
    symmLimAvg (periodizeExp φ) x = ∑' m : ℤ, symmLimAvg φ (Real.exp (x + (m : ℝ))) := by
  obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (x - 1) (x + 1)
  have hsumR : Summable fun m : ℤ ↦ rightLim φ (Real.exp (x + (m : ℝ))) := by
    refine hsum.of_norm_bounded fun m ↦ ?_
    refine le_of_tendsto (tendsto_comp_exp_add_int_nhdsGT hφ x m).norm ?_
    filter_upwards [Ioc_mem_nhdsGT (lt_add_one x)] with u hu
    exact (hbd u ⟨by linarith [hu.1], hu.2⟩ m).1
  have hsumL : Summable fun m : ℤ ↦ leftLim φ (Real.exp (x + (m : ℝ))) := by
    refine hsum.of_norm_bounded fun m ↦ ?_
    refine le_of_tendsto (tendsto_comp_exp_add_int_nhdsLT hφ x m).norm ?_
    filter_upwards [Ico_mem_nhdsLT (sub_one_lt x)] with u hu
    exact (hbd u ⟨hu.1, by linarith [hu.2]⟩ m).1
  rw [symmLimAvg_apply, rightLim_periodizeExp hφ hdec x, leftLim_periodizeExp hφ hdec x,
    ← hsumR.tsum_add hsumL, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  rw [symmLimAvg_apply, div_eq_mul_inv]

/-- `periodizeExp φ` is piecewise `C¹` on `ℝ` with locally finite singularity set
`{x : ℝ | ∃ e ∈ Real.log '' (S : Set ℝ), ∃ m : ℤ, x = e + m}`. -/
theorem periodizeExp_isPiecewiseC1Real {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) :
    IsPiecewiseC1Real (periodizeExp φ)
      {x : ℝ | ∃ e ∈ Real.log '' (S : Set ℝ), ∃ m : ℤ, x = e + (m : ℝ)} := by
  set E : Set ℝ := {x : ℝ | ∃ e ∈ Real.log '' (S : Set ℝ), ∃ m : ℤ, x = e + (m : ℝ)}
  have hfin_log : (Real.log '' (S : Set ℝ)).Finite := S.finite_toSet.image Real.log
  have hfin_E : ∀ a b : ℝ, (E ∩ Icc a b).Finite := finite_inter_Icc_zshift hfin_log
  have hopen_compl : IsOpen Eᶜ :=
    ((isClosed_and_discrete_iff_finite_inter_Icc E).mpr hfin_E).1.isOpen_compl
  have hopen_pos : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) := isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hnotS : ∀ {u : ℝ}, u ∉ E → ∀ m : ℤ, Real.exp (u + (m : ℝ)) ∉ (S : Set ℝ) := by
    intro u hu m hmem
    apply hu
    refine ⟨Real.log (Real.exp (u + (m : ℝ))), ⟨_, hmem, rfl⟩, -m, ?_⟩
    rw [Real.log_exp]; push_cast; ring
  have hhasDeriv : ∀ u ∈ Eᶜ,
      HasDerivAt (periodizeExp φ) (∑' m : ℤ, eulerHomogOp φ (Real.exp (u + (m : ℝ)))) u := by
    intro u hu
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_compl u hu
    obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (u - r) (u + r)
    have hIoo_sub : Ioo (u - r) (u + r) ⊆ Eᶜ := fun v hv ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    refine hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo
      (fun m v hv ↦ ?_) (fun m v hv ↦ (hbd v (Ioo_subset_Icc_self hv) m).2)
      (show u ∈ Ioo (u - r) (u + r) by constructor <;> linarith)
      (summable_comp_exp_add_int hφ hdec u)
      (show u ∈ Ioo (u - r) (u + r) by constructor <;> linarith)
    have hdiff : DifferentiableAt ℝ φ (Real.exp (v + (m : ℝ))) :=
      (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hopen_pos.mem_nhds ⟨Real.exp_pos _, hnotS (hIoo_sub hv) m⟩)
    have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (w + (m : ℝ))) (Real.exp (v + (m : ℝ))) v := by
      simpa using ((hasDerivAt_id v).add_const (m : ℝ)).exp
    exact (hdiff.hasDerivAt.scomp v h1).congr_deriv (by rw [eulerHomogOp_apply])
  have hderiv_eq : ∀ u ∈ Eᶜ,
      deriv (periodizeExp φ) u = ∑' m : ℤ, eulerHomogOp φ (Real.exp (u + (m : ℝ))) :=
    fun u hu ↦ (hhasDeriv u hu).deriv
  have hcont_eul : ContinuousOn (eulerHomogOp φ) (Ioi (0 : ℝ) \ (S : Set ℝ)) := by
    rw [eulerHomogOp_def]
    exact continuousOn_id.smul (hφ.contDiffOn.continuousOn_deriv_of_isOpen hopen_pos le_rfl)
  have hcont_deriv : ContinuousOn (deriv (periodizeExp φ)) Eᶜ := by
    intro u hu
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_compl u hu
    obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (u - r) (u + r)
    have hlim : Tendsto (fun v : ℝ ↦ ∑' m : ℤ, eulerHomogOp φ (Real.exp (v + (m : ℝ)))) (𝓝 u)
        (𝓝 (∑' m : ℤ, eulerHomogOp φ (Real.exp (u + (m : ℝ))))) := by
      refine tendsto_tsum_of_dominated_convergence hsum (fun m ↦ ?_) ?_
      · have hcat : ContinuousAt (eulerHomogOp φ) (Real.exp (u + (m : ℝ))) :=
          hcont_eul.continuousAt (hopen_pos.mem_nhds ⟨Real.exp_pos _, hnotS hu m⟩)
        have hcomp_c : ContinuousAt (fun v : ℝ ↦ eulerHomogOp φ (Real.exp (v + (m : ℝ)))) u :=
          hcat.comp (f := fun v : ℝ ↦ Real.exp (v + (m : ℝ)))
            (Continuous.continuousAt (by fun_prop))
        exact hcomp_c.tendsto
      · filter_upwards [Ioo_mem_nhds (sub_lt_self u hr) (lt_add_of_pos_right u hr)] with v hv m
        exact (hbd v (Ioo_subset_Icc_self hv) m).2
    have hcat_deriv : ContinuousAt (deriv (periodizeExp φ)) u := by
      rw [ContinuousAt, hderiv_eq u hu]
      refine hlim.congr' ?_
      filter_upwards [hopen_compl.mem_nhds hu] with v hv
      exact (hderiv_eq v hv).symm
    exact hcat_deriv.continuousWithinAt
  have hcd1 : ContDiffOn ℝ 1 (periodizeExp φ) Eᶜ := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hopen_compl]
    refine ⟨fun u hu ↦ (hhasDeriv u hu).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr hcont_deriv⟩
  refine
    { finite_inter_Icc := hfin_E
      contDiffOn := hcd1
      hasRightLim := ?_
      hasLeftLim := ?_
      hasRightLim_deriv := ?_
      hasLeftLim_deriv := ?_ }
  · intro x _
    obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (x - 1) (x + 1)
    refine ⟨∑' m : ℤ, rightLim φ (Real.exp (x + (m : ℝ))),
      tendsto_tsum_of_dominated_convergence hsum (tendsto_comp_exp_add_int_nhdsGT hφ x) ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (lt_add_one x)] with u hu m
    exact (hbd u ⟨by linarith [hu.1], hu.2⟩ m).1
  · intro x _
    obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (x - 1) (x + 1)
    refine ⟨∑' m : ℤ, leftLim φ (Real.exp (x + (m : ℝ))),
      tendsto_tsum_of_dominated_convergence hsum (tendsto_comp_exp_add_int_nhdsLT hφ x) ?_⟩
    filter_upwards [Ico_mem_nhdsLT (sub_one_lt x)] with u hu m
    exact (hbd u ⟨hu.1, by linarith [hu.2]⟩ m).1
  · intro x _
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ioc_disjoint_of_finite_inter_Icc zero_lt_one (hfin_E x (x + 1))
    obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (x - 1) (x + 1)
    have hlim_sum : Tendsto (fun u : ℝ ↦ ∑' m : ℤ, eulerHomogOp φ (Real.exp (u + (m : ℝ))))
        (𝓝[>] x) (𝓝 (∑' m : ℤ, rightLim (eulerHomogOp φ) (Real.exp (x + (m : ℝ))))) := by
      refine tendsto_tsum_of_dominated_convergence hsum (fun m ↦ ?_) ?_
      · have hex : ∃ l, Tendsto (eulerHomogOp φ) (𝓝[>] (Real.exp (x + (m : ℝ)))) (𝓝 l) := by
          by_cases hmem : Real.exp (x + (m : ℝ)) ∈ (S : Set ℝ)
          · exact hφ.hasRightLim_euler _ hmem
          · exact ⟨eulerHomogOp φ (Real.exp (x + (m : ℝ))),
              (hcont_eul.continuousAt
                (hopen_pos.mem_nhds ⟨Real.exp_pos _, hmem⟩)).tendsto.mono_left nhdsWithin_le_nhds⟩
        have h1 := tendsto_comp_exp_nhdsGT_iff.mpr (tendsto_rightLim_of_tendsto hex)
        exact h1.comp (tendsto_add_const_nhdsGT x (m : ℝ))
      · filter_upwards [Ioc_mem_nhdsGT (lt_add_one x)] with u hu m
        exact (hbd u ⟨by linarith [hu.1], hu.2⟩ m).2
    refine ⟨_, hlim_sum.congr' ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right x hδ.1)] with u hu
    exact (hderiv_eq u (Set.disjoint_right.mp hdisj hu)).symm
  · intro x _
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ico_disjoint_of_finite_inter_Icc zero_lt_one (hfin_E (x - 1) x)
    obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (x - 1) (x + 1)
    have hlim_sum : Tendsto (fun u : ℝ ↦ ∑' m : ℤ, eulerHomogOp φ (Real.exp (u + (m : ℝ))))
        (𝓝[<] x) (𝓝 (∑' m : ℤ, leftLim (eulerHomogOp φ) (Real.exp (x + (m : ℝ))))) := by
      refine tendsto_tsum_of_dominated_convergence hsum (fun m ↦ ?_) ?_
      · have hex : ∃ l, Tendsto (eulerHomogOp φ) (𝓝[<] (Real.exp (x + (m : ℝ)))) (𝓝 l) := by
          by_cases hmem : Real.exp (x + (m : ℝ)) ∈ (S : Set ℝ)
          · exact hφ.hasLeftLim_euler _ hmem
          · exact ⟨eulerHomogOp φ (Real.exp (x + (m : ℝ))),
              (hcont_eul.continuousAt
                (hopen_pos.mem_nhds ⟨Real.exp_pos _, hmem⟩)).tendsto.mono_left nhdsWithin_le_nhds⟩
        have h1 := tendsto_comp_exp_nhdsLT_iff.mpr (tendsto_leftLim_of_tendsto hex)
        exact h1.comp (tendsto_add_const_nhdsLT x (m : ℝ))
      · filter_upwards [Ico_mem_nhdsLT (sub_one_lt x)] with u hu m
        exact (hbd u ⟨hu.1, by linarith [hu.2]⟩ m).2
    refine ⟨_, hlim_sum.congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self x hδ.1)] with u hu
    exact (hderiv_eq u (Set.disjoint_right.mp hdisj hu)).symm

/-- The `m`-th Fourier coefficient of `periodizeExp φ` equals `mellin φ (-2π i m)`. -/
theorem periodicFourierCoeff_periodizeExp {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (m : ℤ) :
    periodicFourierCoeff (periodizeExp φ) m =
      mellin φ (-2 * Real.pi * Complex.I * (m : ℂ)) := by
  obtain ⟨bound, hsum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec 0 1
  have hcomp := hφ.comp_exp
  rw [periodicFourierCoeff_def, intervalIntegral.integral_of_le zero_le_one]
  have hpull : (fun y : ℝ ↦
      periodizeExp φ y * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))) =
      fun y : ℝ ↦ ∑' k : ℤ,
        φ (Real.exp (y + (k : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ)) := by
    ext y; rw [periodizeExp_apply, tsum_mul_right]
  rw [hpull]
  let F : ℤ → ℝ → ℂ := fun k y ↦
    φ (Real.exp (y + (k : ℝ))) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))
  have hF_int : ∀ k : ℤ, IntegrableOn (F k) (Ioc 0 1) volume := by
    intro k
    have hmeas_shift : AEStronglyMeasurable (fun y : ℝ ↦ φ (Real.exp (y + (k : ℝ)))) volume :=
      hcomp.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving
    have hmeas : AEStronglyMeasurable (F k) (volume.restrict (Ioc 0 1)) :=
      (hmeas_shift.mul (Continuous.aestronglyMeasurable (by fun_prop))).restrict
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas (bound k) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    dsimp only [F]
    have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))‖ = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ) =
          ((-2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm1, mul_one]
    exact (hbd y (Ioc_subset_Icc_self hy) k).1
  have hF_sum : Summable fun k : ℤ ↦ ∫ y in Ioc (0 : ℝ) 1, ‖F k y‖ := by
    refine Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      norm_nonneg _) (fun k ↦ ?_) hsum
    have hle : ∀ y ∈ Ioc (0 : ℝ) 1, ‖F k y‖ ≤ bound k := fun y hy ↦ by
      dsimp only [F]
      have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))‖ = 1 := by
        have harg : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ) =
            ((-2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm1, mul_one]
      exact (hbd y (Ioc_subset_Icc_self hy) k).1
    calc (∫ y in Ioc (0 : ℝ) 1, ‖F k y‖)
        ≤ ∫ _ in Ioc (0 : ℝ) 1, bound k :=
          setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp)) measurableSet_Ioc hle
      _ = bound k := by simp
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  let G : ℝ → ℂ := fun y ↦
    φ (Real.exp y) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))
  have hterm : ∀ k : ℤ, (∫ y in Ioc (0 : ℝ) 1, F k y) = ∫ y in Ioc (k : ℝ) ((k : ℝ) + 1), G y := by
    intro k
    have hshift := intervalIntegral.integral_comp_add_right (f := G) (k : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [zero_add, add_comm (1 : ℝ) (k : ℝ), intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hshift
    rw [← hshift]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    dsimp only [F, G]
    congr 1
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((y + (k : ℝ) : ℝ) : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ) +
          ((-(m * k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  have hG_int : Integrable G volume := by
    have hconv := mellinConvergent_iff_integrable_mellinLogPullback.1
      (hdec.mellinConvergent hφ (-2 * Real.pi * Complex.I * (m : ℂ)))
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)).re = 0 := by
      have : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
          ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre] at hconv
    have hcomp_int : Integrable (fun y : ℝ ↦ φ (Real.exp y)) volume := by
      simpa [mellinLogPullback_apply] using hconv.comp_neg
    refine hcomp_int.norm.mono'
      (hcomp_int.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards with y
    dsimp only [G]
    have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))‖ = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ) =
          ((-2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm1, mul_one]
  have hunion : (⋃ k : ℤ, Ioc (k : ℝ) ((k : ℝ) + 1)) = univ := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    refine ⟨⌈y⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one y
      push_cast; linarith
    · have := Int.le_ceil y
      push_cast; linarith
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ Ioc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y h1 h2
    have hlt : k₁ < k₂ ∨ k₂ < k₁ := lt_or_gt_of_ne hne
    rcases hlt with h | h
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
      linarith [h1.2, h2.1]
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
      linarith [h2.2, h1.1]
  have htsum_eq : (∑' k : ℤ, ∫ y in Ioc (k : ℝ) ((k : ℝ) + 1), G y) = ∫ y : ℝ, G y := by
    rw [← integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
        (by rw [hunion]; exact hG_int.integrableOn),
      hunion, Measure.restrict_univ]
  rw [htsum_eq, mellin_eq_fourier_mellinLogPullback, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self G]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [G]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)).re = 0 := by
    have : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have him : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)).im = -2 * Real.pi * (m : ℝ) := by
    have : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  rw [hre, him, mellinLogPullback_apply, neg_zero, zero_mul, Real.exp_zero, one_smul, smul_eq_mul,
    mul_comm]
  congr 2
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast
  field_simp [h2π]

end PeriodizeExp

/-! ### 2. Multiplicative Poisson Summation on `(0, ∞)` and `θ^ℤ` -/

section MultiplicativePoisson

/-- **Multiplicative Poisson summation for `θ = e` (negative-frequency indexing)**: for any
piecewise `C¹` function `φ` on `(0, ∞)` with finitely many jump singularities `S` and
super-exponential logarithmic decay,
`∑_{|m| ≤ N} mellin φ (-2π i m) * exp(2π i m x) → ∑' m : ℤ, symmLimAvg φ (exp (x + m))`
for every `x : ℝ`. -/
theorem tendsto_multiplicative_poisson_exp {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      mellin φ (-2 * Real.pi * Complex.I * (m : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))
      atTop (𝓝 (∑' m : ℤ, symmLimAvg φ (Real.exp (x + (m : ℝ))))) := by
  have hconv := tendsto_periodicFourierPartialSum_symmLimAvg (periodizeExp_periodic φ)
    (periodizeExp_isPiecewiseC1Real hφ hdec) x
  rw [symmLimAvg_periodizeExp hφ hdec x] at hconv
  refine hconv.congr fun N ↦ ?_
  rw [periodicFourierPartialSum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [periodicFourierCoeff_periodizeExp hφ hdec m]

/-- **Multiplicative Poisson summation for `θ = e` (positive-frequency indexing)**:
`∑_{|m| ≤ N} mellin φ (2π i m) * exp(-2π i m x) → ∑' m : ℤ, symmLimAvg φ (exp (x + m))`. -/
theorem tendsto_multiplicative_poisson_exp_pos {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      mellin φ (2 * Real.pi * Complex.I * (m : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))
      atTop (𝓝 (∑' m : ℤ, symmLimAvg φ (Real.exp (x + (m : ℝ))))) := by
  refine (tendsto_multiplicative_poisson_exp hφ hdec x).congr fun N ↦ ?_
  refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro m₁ _ m₂ _ h; omega
  · intro m hm; refine ⟨-m, ?_, neg_neg m⟩; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro m _
    congr 2 <;> (push_cast; ring)

/-- **General multiplicative Poisson summation over `θ^ℤ` (`0 < θ`, `θ ≠ 1`)**: for any piecewise
`C¹` function `φ` on `(0, ∞)` with finitely many jump singularities `S` and super-exponential
logarithmic decay, any character `χ : zpowSubgroup θ hθ →* Circle` with logarithmic representative
`c` (`IsLogCharVal θ hθ χ c`), any `s : ℂ`, and any `0 < u`:
```
(|log θ|⁻¹ : ℂ) * ∑_{|m| ≤ N}
  (u : ℂ) ^ (-(c + 2π i m / log θ)) * mellin φ (s + c + 2π i m / log θ)
  → ∑' m : ℤ, ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (θ ^ m) : ℂ) * symmLimAvg φ (u * θ ^ m)
```
as `N → ∞`. -/
theorem tendsto_multiplicative_poisson {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) {c : ℂ} (hc : IsLogCharVal θ hθ χ c)
    (s : ℂ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N : ℕ ↦ ((|Real.log θ|⁻¹ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        (u : ℂ) ^ (-(c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ))) *
          mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ)))
      atTop
      (𝓝 (∑' m : ℤ,
        ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (zpowGen θ hθ ^ m) : ℂ) * symmLimAvg φ (u * θ ^ m))) := by
  set a : ℝ := Real.log θ
  have ha : a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hθ hθ1
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  set w : ℂ := (s + c) * (a : ℂ)
  let φ₀ : ℝ → ℂ := fun v ↦ (v : ℂ) ^ w * φ (v ^ a)
  have hφ₀ : IsPiecewiseC1Pos φ₀ (S.image fun t ↦ t ^ a⁻¹) := hφ.comp_rpow_mul_cpow ha w
  have hdec₀ : HasLogSuperExpDecay φ₀ := hdec.comp_rpow_mul_cpow hφ ha w
  set x : ℝ := Real.log u / a
  have hbase := (tendsto_multiplicative_poisson_exp_pos hφ₀ hdec₀ x).const_mul ((u : ℂ) ^ (-c))
  have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hrhs : (u : ℂ) ^ (-c) * (∑' m : ℤ, symmLimAvg φ₀ (Real.exp (x + (m : ℝ)))) =
      ∑' m : ℤ, ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (zpowGen θ hθ ^ m) : ℂ) *
        symmLimAvg φ (u * θ ^ m) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    set y : ℝ := x + (m : ℝ)
    have hay : Real.exp (a * y) = u * θ ^ m := by
      have h1 : a * y = Real.log u + Real.log θ * (m : ℝ) := by
        dsimp only [y, x]
        have : a * (Real.log u / a + (m : ℝ)) = Real.log u + a * (m : ℝ) := by
          field_simp [ha]
        exact this
      rw [h1, Real.exp_add, Real.exp_log hu, ← Real.rpow_def_of_pos hθ, Real.rpow_intCast]
    have hcomp_lim : symmLimAvg φ₀ (Real.exp y) =
        ((Real.exp y : ℝ) : ℂ) ^ w * symmLimAvg φ (u * θ ^ m) := by
      have hct : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ w) (Real.exp y) :=
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (Real.exp_pos y).ne')
      have hφ_comp := hφ.comp_exp
      have hrpow_eq : (fun z : ℝ ↦ φ ((Real.exp z) ^ a)) = fun z : ℝ ↦ φ (Real.exp (a * z)) := by
        ext z; rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp, mul_comm]
      have hR : ∃ l, Tendsto (fun v : ℝ ↦ φ (v ^ a)) (𝓝[>] (Real.exp y)) (𝓝 l) := by
        simp_rw [← tendsto_comp_exp_nhdsGT_iff]
        have h1 : Tendsto (fun z : ℝ ↦ φ (Real.exp (a * z))) (𝓝[>] y)
            (𝓝 (if 0 < a then rightLim (fun t ↦ φ (Real.exp t)) (a * y)
              else leftLim (fun t ↦ φ (Real.exp t)) (a * y))) := by
          split_ifs with hpos
          · exact (tendsto_rightLim_of_tendsto (hφ_comp.hasRightLim_all (a * y))).comp
              (tendsto_mul_left_nhdsGT_of_pos hpos y)
          · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
            exact (tendsto_leftLim_of_tendsto (hφ_comp.hasLeftLim_all (a * y))).comp
              (tendsto_mul_left_nhdsGT_of_neg hneg y)
        exact ⟨_, by simpa [hrpow_eq] using h1⟩
      have hL : ∃ l, Tendsto (fun v : ℝ ↦ φ (v ^ a)) (𝓝[<] (Real.exp y)) (𝓝 l) := by
        simp_rw [← tendsto_comp_exp_nhdsLT_iff]
        have h1 : Tendsto (fun z : ℝ ↦ φ (Real.exp (a * z))) (𝓝[<] y)
            (𝓝 (if 0 < a then leftLim (fun t ↦ φ (Real.exp t)) (a * y)
              else rightLim (fun t ↦ φ (Real.exp t)) (a * y))) := by
          split_ifs with hpos
          · exact (tendsto_leftLim_of_tendsto (hφ_comp.hasLeftLim_all (a * y))).comp
              (tendsto_mul_left_nhdsLT_of_pos hpos y)
          · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
            exact (tendsto_rightLim_of_tendsto (hφ_comp.hasRightLim_all (a * y))).comp
              (tendsto_mul_left_nhdsLT_of_neg hneg y)
        exact ⟨_, by simpa [hrpow_eq] using h1⟩
      have hmul_avg := symmLimAvg_mul_of_continuousAt hct hR hL
      have havg_rpow : symmLimAvg (fun v : ℝ ↦ φ (v ^ a)) (Real.exp y) =
          symmLimAvg φ (u * θ ^ m) := by
        rw [← symmLimAvg_comp_exp (fun v : ℝ ↦ φ (v ^ a)) y, hrpow_eq,
          symmLimAvg_comp_exp_mul φ ha y, hay]
      rw [havg_rpow] at hmul_avg
      exact hmul_avg
    rw [hcomp_lim, ← mul_assoc]
    congr 1
    have hpow_y : ((Real.exp y : ℝ) : ℂ) ^ w = Complex.exp (w * (y : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
        ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp, mul_comm]
    have hpow_u : (u : ℂ) ^ (-c) = Complex.exp (-c * (Real.log u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero huc_ne, ← Complex.ofReal_log hu.le, mul_comm]
    have hpos_prod : 0 < u * θ ^ m := mul_pos hu (zpow_pos hθ m)
    have hpow_us : ((u * θ ^ m : ℝ) : ℂ) ^ s =
        Complex.exp (s * ((Real.log u : ℂ) + (m : ℂ) * (Real.log θ : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos_prod.ne'),
        ← Complex.ofReal_log hpos_prod.le, Real.log_mul hu.ne' (zpow_pos hθ m).ne',
        Real.log_zpow, mul_comm]
      push_cast; rfl
    rw [hpow_y, hpow_u, hpow_us, hc.2 m, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlogθC : (Real.log θ : ℂ) ≠ 0 := haC
    dsimp only [w, y, x, a]
    push_cast
    field_simp [hlogθC]
    ring
  rw [hrhs] at hbase
  refine hbase.congr fun N ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmellin : mellin φ₀ (2 * Real.pi * Complex.I * (m : ℂ)) =
      ((|a|⁻¹ : ℝ) : ℂ) *
        mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (a : ℂ)) := by
    have h1 : mellin φ₀ (2 * Real.pi * Complex.I * (m : ℂ)) =
        mellin (fun v : ℝ ↦ φ (v ^ a)) (2 * Real.pi * Complex.I * (m : ℂ) + w) :=
      mellin_cpow_smul (fun v : ℝ ↦ φ (v ^ a)) (2 * Real.pi * Complex.I * (m : ℂ)) w
    rw [h1, mellin_comp_rpow, Complex.real_smul]
    congr 2
    dsimp only [w]
    field_simp [haC]
    ring
  have huc : (u : ℂ) ^ (-c) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
      (u : ℂ) ^ (-(c + 2 * Real.pi * Complex.I * (m : ℂ) / (a : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero huc_ne, Complex.cpow_def_of_ne_zero huc_ne,
      ← Complex.ofReal_log hu.le, ← Complex.exp_add]
    congr 1
    dsimp only [x]
    push_cast
    field_simp [haC]
    ring
  rw [hmellin]
  calc (u : ℂ) ^ (-c) *
        (((|a|⁻¹ : ℝ) : ℂ) *
            mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (a : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))
      = ((|a|⁻¹ : ℝ) : ℂ) *
          (((u : ℂ) ^ (-c) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
            mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (a : ℂ))) := by ring
    _ = ((|a|⁻¹ : ℝ) : ℂ) *
          ((u : ℂ) ^ (-(c + 2 * Real.pi * Complex.I * (m : ℂ) / (a : ℂ))) *
            mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (a : ℂ))) := by rw [huc]

/-- General multiplicative Poisson summation over `θ^ℤ` for piecewise smooth functions. -/
theorem tendsto_multiplicative_poisson_of_piecewiseSmooth {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseSmoothPos φ S) (hdec : HasLogSuperExpDecay φ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) {c : ℂ} (hc : IsLogCharVal θ hθ χ c)
    (s : ℂ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N : ℕ ↦ ((|Real.log θ|⁻¹ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        (u : ℂ) ^ (-(c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ))) *
          mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ)))
      atTop
      (𝓝 (∑' m : ℤ,
        ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (zpowGen θ hθ ^ m) : ℂ) * symmLimAvg φ (u * θ ^ m))) :=
  tendsto_multiplicative_poisson hφ.toPiecewiseC1Pos hdec hθ hθ1 χ hc s hu

/-- Specialization of multiplicative Poisson summation at `u = 1`:
`(|log θ|⁻¹ : ℂ) * ∑_{|m| ≤ N} mellin φ (s + c + 2π i m / log θ)
  → ∑' m : ℤ, ((θ ^ m : ℝ) : ℂ) ^ s * (χ (θ ^ m) : ℂ) * symmLimAvg φ (θ ^ m)`. -/
theorem tendsto_multiplicative_poisson_one {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) {c : ℂ} (hc : IsLogCharVal θ hθ χ c) (s : ℂ) :
    Tendsto (fun N : ℕ ↦ ((|Real.log θ|⁻¹ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ)))
      atTop
      (𝓝 (∑' m : ℤ, ((θ ^ m : ℝ) : ℂ) ^ s * (χ (zpowGen θ hθ ^ m) : ℂ) *
        symmLimAvg φ (θ ^ m))) := by
  simpa using tendsto_multiplicative_poisson hφ hdec hθ hθ1 χ hc s zero_lt_one

/-- Specialization of multiplicative Poisson summation at `s = 0`:
`(|log θ|⁻¹ : ℂ) * ∑_{|m| ≤ N} (u : ℂ) ^ (-(c + 2π i m / log θ)) * mellin φ (c + 2π i m / log θ)
  → ∑' m : ℤ, (χ (θ ^ m) : ℂ) * symmLimAvg φ (u * θ ^ m)`. -/
theorem tendsto_multiplicative_poisson_zero {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) {c : ℂ} (hc : IsLogCharVal θ hθ χ c)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N : ℕ ↦ ((|Real.log θ|⁻¹ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        (u : ℂ) ^ (-(c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ))) *
          mellin φ (c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ)))
      atTop
      (𝓝 (∑' m : ℤ, (χ (zpowGen θ hθ ^ m) : ℂ) * symmLimAvg φ (u * θ ^ m))) := by
  simpa using tendsto_multiplicative_poisson hφ hdec hθ hθ1 χ hc 0 hu

/-- Continuity-orbit specialization of multiplicative Poisson summation: if `u * θ ^ m ∉ S` for all
`m : ℤ`, then `symmLimAvg φ (u * θ ^ m)` simplifies directly to `φ (u * θ ^ m)`. -/
theorem tendsto_multiplicative_poisson_of_notMem {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) {c : ℂ} (hc : IsLogCharVal θ hθ χ c)
    (s : ℂ) {u : ℝ} (hu : 0 < u) (hdisj : ∀ m : ℤ, u * θ ^ m ∉ S) :
    Tendsto (fun N : ℕ ↦ ((|Real.log θ|⁻¹ : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        (u : ℂ) ^ (-(c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ))) *
          mellin φ (s + c + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ)))
      atTop
      (𝓝 (∑' m : ℤ,
        ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (zpowGen θ hθ ^ m) : ℂ) * φ (u * θ ^ m))) := by
  have hbase := tendsto_multiplicative_poisson hφ hdec hθ hθ1 χ hc s hu
  have hopen : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) := isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have heq : (∑' m : ℤ,
      ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (zpowGen θ hθ ^ m) : ℂ) * symmLimAvg φ (u * θ ^ m)) =
      ∑' m : ℤ, ((u * θ ^ m : ℝ) : ℂ) ^ s * (χ (zpowGen θ hθ ^ m) : ℂ) * φ (u * θ ^ m) := by
    refine tsum_congr fun m ↦ ?_
    have hcont : ContinuousAt φ (u * θ ^ m) :=
      hφ.contDiffOn.continuousOn.continuousAt
        (hopen.mem_nhds ⟨mul_pos hu (zpow_pos hθ m), hdisj m⟩)
    rw [symmLimAvg_eq_of_continuousAt hcont]
  rwa [heq] at hbase

/-- **Branch independence of multiplicative Poisson summation**: if `c₁` and `c₂` are two
logarithmic representatives of the same character `χ : θ^ℤ → Circle`, then the difference of the
two symmetric partial sums tends to `0` as `N → ∞`, and both converge to the same limit. -/
theorem tendsto_multiplicative_poisson_branch_independent {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) {c₁ c₂ : ℂ}
    (hc₁ : IsLogCharVal θ hθ χ c₁) (hc₂ : IsLogCharVal θ hθ χ c₂)
    (s : ℂ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N : ℕ ↦
      ((|Real.log θ|⁻¹ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          (u : ℂ) ^ (-(c₁ + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ))) *
            mellin φ (s + c₁ + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ)) -
      ((|Real.log θ|⁻¹ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          (u : ℂ) ^ (-(c₂ + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ))) *
            mellin φ (s + c₂ + 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log θ : ℂ)))
      atTop (𝓝 0) := by
  have h1 := tendsto_multiplicative_poisson hφ hdec hθ hθ1 χ hc₁ s hu
  have h2 := tendsto_multiplicative_poisson hφ hdec hθ hθ1 χ hc₂ s hu
  simpa using h1.sub h2

end MultiplicativePoisson

/-! ### 3. Concrete Non-Vacuity and Sharpness Witness -/

section NonVacuityWitness

/-- Concrete piecewise smooth test function with a genuine jump discontinuity at `t = 1` and
super-exponential logarithmic decay: `halfGaussJump t = exp(-(log t)²)` for `t ≤ 1` and `0` for
`t > 1`. -/
def halfGaussJump (t : ℝ) : ℂ :=
  if t ≤ 1 then (Real.exp (-(Real.log t) ^ 2) : ℂ) else 0

private def gaussLog (t : ℝ) : ℂ :=
  (Real.exp (-(Real.log t) ^ 2) : ℂ)

private lemma contDiffOn_gaussLog : ContDiffOn ℝ ∞ gaussLog (Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ht.ne'
  have hreal : ContDiffOn ℝ ∞ (fun t : ℝ ↦ Real.exp (-(Real.log t) ^ 2)) (Ioi (0 : ℝ)) :=
    Real.contDiff_exp.comp_contDiffOn ((hlog.pow 2).neg)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal

private lemma contDiffOn_eulerIter_gaussLog (k : ℕ) :
    ContDiffOn ℝ ∞ (eulerHomogOp^[k] gaussLog) (Ioi (0 : ℝ)) := by
  induction k with
  | zero => simpa using contDiffOn_gaussLog
  | succ k ih =>
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_def]
    have hderiv : ContDiffOn ℝ ∞ (deriv (eulerHomogOp^[k] gaussLog)) (Ioi (0 : ℝ)) :=
      (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp ih |>.2
    exact contDiffOn_id.smul hderiv

private lemma eulerIter_halfGaussJump_eq_left (k : ℕ) :
    EqOn (eulerHomogOp^[k] halfGaussJump) (eulerHomogOp^[k] gaussLog) (Ioo (0 : ℝ) 1) := by
  refine eulerHomogOp_iterate_congr_open k isOpen_Ioo fun t ht ↦ ?_
  simp [halfGaussJump, gaussLog, ht.2.le]

private lemma eulerIter_halfGaussJump_eq_right (k : ℕ) :
    EqOn (eulerHomogOp^[k] halfGaussJump) 0 (Ioi (1 : ℝ)) := by
  have h0 : EqOn halfGaussJump (0 : ℝ → ℂ) (Ioi (1 : ℝ)) := fun t ht ↦ by
    simp [halfGaussJump, not_le.mpr ht]
  have h1 := eulerHomogOp_iterate_congr_open k isOpen_Ioi h0
  have hz : ∀ n : ℕ, eulerHomogOp^[n] (0 : ℝ → ℂ) = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [eulerHomogOp_iterate_succ, ih, eulerHomogOp_zero]
  rwa [hz k] at h1

/-- `halfGaussJump` is piecewise smooth on `(0, ∞)` with isolated jump singularity `{1}`. -/
theorem isPiecewiseSmoothPos_halfGaussJump : IsPiecewiseSmoothPos halfGaussJump {1} := by
  have hcd : ContDiffOn ℝ ∞ halfGaussJump (Ioi (0 : ℝ) \ ({1} : Set ℝ)) := by
    intro t ⟨ht0, ht1⟩
    have hne : t ≠ 1 := by simpa using ht1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht0 hlt
      have heq : halfGaussJump =ᶠ[𝓝 t] gaussLog := by
        filter_upwards [hmem] with u hu
        simp [halfGaussJump, gaussLog, hu.2.le]
      exact ((contDiffOn_gaussLog.contDiffAt (isOpen_Ioi.mem_nhds ht0)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · have hmem : Ioi (1 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hgt
      have heq : halfGaussJump =ᶠ[𝓝 t] (0 : ℝ → ℂ) := by
        filter_upwards [hmem] with u hu
        simp [halfGaussJump, not_le.mpr hu]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  refine
    { pos := fun t ht ↦ by
        have ht1 : t = 1 := by simpa using ht
        subst ht1
        exact zero_lt_one
      contDiffOn := by simpa using hcd
      hasRightLim_eulerIter := ?_
      hasLeftLim_eulerIter := ?_ }
  · intro k t ht
    have ht1 : t = 1 := by simpa using ht
    subst ht1
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
    exact (eulerIter_halfGaussJump_eq_right k hu).symm
  · intro k t ht
    have ht1 : t = 1 := by simpa using ht
    subst ht1
    have hct : ContinuousAt (eulerHomogOp^[k] gaussLog) 1 :=
      (contDiffOn_eulerIter_gaussLog k).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds zero_lt_one)
    refine ⟨(eulerHomogOp^[k] gaussLog) 1, (hct.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (eulerIter_halfGaussJump_eq_left k hu).symm

/-- `halfGaussJump` satisfies `HasLogSuperExpDecay`. -/
theorem hasLogSuperExpDecay_halfGaussJump : HasLogSuperExpDecay halfGaussJump := by
  intro N
  refine ⟨3, by norm_num, (N : ℝ) + 2, by positivity, fun t ht hlog ↦ ?_⟩
  have hne1 : t ≠ 1 := by
    intro h; subst h; simp at hlog; linarith
  have hexp_le : Real.exp (-(Real.log t) ^ 2) ≤ Real.exp (-(N : ℝ) * |Real.log t|) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : (Real.log t) ^ 2 = |Real.log t| ^ 2 := (sq_abs _).symm
    rw [hsq]
    nlinarith [abs_nonneg (Real.log t)]
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hval : ‖halfGaussJump t‖ < 3 * Real.exp (-(N : ℝ) * |Real.log t|) := by
      simp only [halfGaussJump, hlt.le, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      linarith [Real.exp_pos (-(N : ℝ) * |Real.log t|)]
    have heul_eq : eulerHomogOp halfGaussJump t =
        ((-2 * Real.log t * Real.exp (-(Real.log t) ^ 2) : ℝ) : ℂ) := by
      have heq : halfGaussJump =ᶠ[𝓝 t] gaussLog := by
        filter_upwards [Ioo_mem_nhds ht hlt] with u hu
        simp [halfGaussJump, gaussLog, hu.2.le]
      rw [eulerHomogOp_congr_nhds heq, eulerHomogOp_apply]
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(Real.log u) ^ 2))
          ((-2 * Real.log t / t) * Real.exp (-(Real.log t) ^ 2)) t := by
        have hlogd : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
        have hsqd : HasDerivAt (fun u : ℝ ↦ -(Real.log u) ^ 2)
            (-(2 * (Real.log t) ^ 1 * t⁻¹)) t := (hlogd.pow 2).neg
        exact hsqd.exp.congr_deriv (by field_simp [ht.ne'])
      have h2 : HasDerivAt gaussLog
          (((-2 * Real.log t / t) * Real.exp (-(Real.log t) ^ 2) : ℝ) : ℂ) t :=
        h1.ofReal_comp
      rw [h2.deriv, Complex.real_smul]
      push_cast
      field_simp [ht.ne']
    have heul : ‖eulerHomogOp halfGaussJump t‖ < 3 * Real.exp (-(N : ℝ) * |Real.log t|) := by
      rw [heul_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      have hlin : |Real.log t| ≤ Real.exp |Real.log t| := by
        linarith [Real.add_one_le_exp |Real.log t|]
      have hprod : 2 * |Real.log t| * Real.exp (-(Real.log t) ^ 2) ≤
          2 * Real.exp (-(N : ℝ) * |Real.log t|) := by
        calc 2 * |Real.log t| * Real.exp (-(Real.log t) ^ 2)
            ≤ 2 * Real.exp |Real.log t| * Real.exp (-(Real.log t) ^ 2) := by
              gcongr
          _ = 2 * Real.exp (|Real.log t| - |Real.log t| ^ 2) := by
              rw [mul_assoc, ← Real.exp_add, sq_abs, sub_eq_add_neg]
          _ ≤ 2 * Real.exp (-(N : ℝ) * |Real.log t|) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
              nlinarith [abs_nonneg (Real.log t)]
      linarith [Real.exp_pos (-(N : ℝ) * |Real.log t|)]
    exact ⟨hval, heul⟩
  · have hval : ‖halfGaussJump t‖ < 3 * Real.exp (-(N : ℝ) * |Real.log t|) := by
      simp only [halfGaussJump, not_le.mpr hgt, ↓reduceIte, norm_zero]
      positivity
    have heul0 : eulerHomogOp halfGaussJump t = 0 := by
      simpa using eulerIter_halfGaussJump_eq_right 1 hgt
    have heul : ‖eulerHomogOp halfGaussJump t‖ < 3 * Real.exp (-(N : ℝ) * |Real.log t|) := by
      rw [heul0, norm_zero]
      positivity
    exact ⟨hval, heul⟩

/-- `halfGaussJump` has a genuine nonzero jump `rightLim - leftLim = -1` at `t = 1`. -/
theorem jump_halfGaussJump_one :
    rightLim halfGaussJump 1 - leftLim halfGaussJump 1 = -1 := by
  have hR : rightLim halfGaussJump 1 = 0 := by
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
    simp [halfGaussJump, not_le.mpr hu]
  have hL : leftLim halfGaussJump 1 = 1 := by
    have hct : ContinuousAt gaussLog 1 :=
      contDiffOn_gaussLog.continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    have h1 : gaussLog 1 = 1 := by simp [gaussLog]
    refine leftLim_eq_of_tendsto ((h1 ▸ hct.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    simp [halfGaussJump, gaussLog, hu.2.le]
  rw [hR, hL]
  ring

/-- `symmLimAvg halfGaussJump 1 = 1 / 2`. -/
theorem symmLimAvg_halfGaussJump_one : symmLimAvg halfGaussJump 1 = 1 / 2 := by
  have hR : rightLim halfGaussJump 1 = 0 := by
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
    simp [halfGaussJump, not_le.mpr hu]
  have hL : leftLim halfGaussJump 1 = 1 := by
    have hct : ContinuousAt gaussLog 1 :=
      contDiffOn_gaussLog.continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    have h1 : gaussLog 1 = 1 := by simp [gaussLog]
    refine leftLim_eq_of_tendsto ((h1 ▸ hct.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    simp [halfGaussJump, gaussLog, hu.2.le]
  rw [symmLimAvg_apply, hR, hL, zero_add]

/-- Concrete joint non-vacuity and sharpness witness: `halfGaussJump` is piecewise smooth with a
nonzero jump at `t = 1`, has super-exponential logarithmic decay, an entire Mellin transform with
uniform vertical-strip `|s|⁻¹` decay, and a nonzero multiplicative Poisson summation limit
(real part `≥ 1 / 2`) at `u = 1`. -/
theorem exists_piecewiseSmooth_mellin_entire_decay_and_poisson :
    ∃ (φ : ℝ → ℂ) (S : Finset ℝ),
      IsPiecewiseSmoothPos φ S ∧
      HasLogSuperExpDecay φ ∧
      (∃ t ∈ S, rightLim φ t - leftLim φ t ≠ 0) ∧
      Differentiable ℂ (mellin φ) ∧
      (∀ a b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖s‖ * ‖mellin φ s‖ ≤ C) ∧
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        mellin φ (2 * Real.pi * Complex.I * (m : ℂ)))
        atTop (𝓝 (∑' m : ℤ, symmLimAvg φ (Real.exp (m : ℝ)))) ∧
      (∑' m : ℤ, symmLimAvg φ (Real.exp (m : ℝ))) ≠ 0 := by
  have hpois : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      mellin halfGaussJump (2 * Real.pi * Complex.I * (m : ℂ)))
      atTop (𝓝 (∑' m : ℤ, symmLimAvg halfGaussJump (Real.exp (m : ℝ)))) := by
    simpa using tendsto_multiplicative_poisson_exp_pos
      isPiecewiseSmoothPos_halfGaussJump.toPiecewiseC1Pos hasLogSuperExpDecay_halfGaussJump 0
  refine ⟨halfGaussJump, {1}, isPiecewiseSmoothPos_halfGaussJump,
    hasLogSuperExpDecay_halfGaussJump, ⟨1, by simp, by rw [jump_halfGaussJump_one]; norm_num⟩,
    differentiable_mellin_of_piecewiseSmooth_logSuperExpDecay
      isPiecewiseSmoothPos_halfGaussJump hasLogSuperExpDecay_halfGaussJump,
    fun a b ↦ exists_bound_norm_mul_mellin_verticalStrip_of_piecewiseSmooth
      isPiecewiseSmoothPos_halfGaussJump hasLogSuperExpDecay_halfGaussJump a b,
    hpois, ?_⟩
  have hsum : Summable fun m : ℤ ↦ symmLimAvg halfGaussJump (Real.exp (m : ℝ)) := by
    have hdec := hasLogSuperExpDecay_halfGaussJump
    have hφ := isPiecewiseSmoothPos_halfGaussJump.toPiecewiseC1Pos
    obtain ⟨bound, hbound_sum, hbd⟩ := exists_summable_bound_on_Icc hφ hdec (-1) 1
    refine hbound_sum.of_norm_bounded fun m ↦ ?_
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · have hexp_lt : Real.exp (m : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by exact_mod_cast hlt)
      have hct : ContinuousAt halfGaussJump (Real.exp (m : ℝ)) :=
        hφ.contDiffOn.continuousOn.continuousAt
          ((isOpen_Ioi.sdiff (Finset.finite_toSet _).isClosed).mem_nhds
            ⟨Real.exp_pos _, by simpa using hexp_lt.ne⟩)
      rw [symmLimAvg_eq_of_continuousAt hct]
      simpa using (hbd 0 ⟨by norm_num, by norm_num⟩ m).1
    · rw [Int.cast_zero, Real.exp_zero, symmLimAvg_halfGaussJump_one]
      have h0 := (hbd 0 ⟨by norm_num, by norm_num⟩ 0).1
      simp only [Int.cast_zero, add_zero, Real.exp_zero, halfGaussJump, le_refl, ↓reduceIte,
        Real.log_one, zero_pow two_ne_zero, neg_zero, Complex.ofReal_one, norm_one] at h0
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]; linarith
    · have hexp_gt : 1 < Real.exp (m : ℝ) := Real.one_lt_exp_iff.mpr (by exact_mod_cast hgt)
      have hct : ContinuousAt halfGaussJump (Real.exp (m : ℝ)) :=
        hφ.contDiffOn.continuousOn.continuousAt
          ((isOpen_Ioi.sdiff (Finset.finite_toSet _).isClosed).mem_nhds
            ⟨Real.exp_pos _, by simpa using hexp_gt.ne'⟩)
      rw [symmLimAvg_eq_of_continuousAt hct]
      simp only [halfGaussJump, not_le.mpr hexp_gt, ↓reduceIte, norm_zero]
      exact le_trans (norm_nonneg _) (hbd 0 ⟨by norm_num, by norm_num⟩ m).1
  have hre_nonneg : ∀ m : ℤ, 0 ≤ (symmLimAvg halfGaussJump (Real.exp (m : ℝ))).re := by
    intro m
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · have hexp_lt : Real.exp (m : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by exact_mod_cast hlt)
      have hct : ContinuousAt halfGaussJump (Real.exp (m : ℝ)) :=
        isPiecewiseSmoothPos_halfGaussJump.toPiecewiseC1Pos.contDiffOn.continuousOn.continuousAt
          ((isOpen_Ioi.sdiff (Finset.finite_toSet _).isClosed).mem_nhds
            ⟨Real.exp_pos _, by simpa using hexp_lt.ne⟩)
      rw [symmLimAvg_eq_of_continuousAt hct]
      simp only [halfGaussJump, hexp_lt.le, ↓reduceIte, Complex.ofReal_re]
      exact (Real.exp_pos _).le
    · rw [Int.cast_zero, Real.exp_zero, symmLimAvg_halfGaussJump_one]
      norm_num
    · have hexp_gt : 1 < Real.exp (m : ℝ) := Real.one_lt_exp_iff.mpr (by exact_mod_cast hgt)
      have hct : ContinuousAt halfGaussJump (Real.exp (m : ℝ)) :=
        isPiecewiseSmoothPos_halfGaussJump.toPiecewiseC1Pos.contDiffOn.continuousOn.continuousAt
          ((isOpen_Ioi.sdiff (Finset.finite_toSet _).isClosed).mem_nhds
            ⟨Real.exp_pos _, by simpa using hexp_gt.ne'⟩)
      rw [symmLimAvg_eq_of_continuousAt hct]
      simp only [halfGaussJump, not_le.mpr hexp_gt, ↓reduceIte, Complex.zero_re, le_refl]
  have hre_ge : (1 / 2 : ℝ) ≤ (∑' m : ℤ, symmLimAvg halfGaussJump (Real.exp (m : ℝ))).re := by
    rw [Complex.re_tsum hsum]
    have hre_sum : Summable fun m : ℤ ↦ (symmLimAvg halfGaussJump (Real.exp (m : ℝ))).re :=
      Complex.reCLM.summable hsum
    have hle := hre_sum.le_tsum (0 : ℤ) (fun m _ ↦ hre_nonneg m)
    rw [Int.cast_zero, Real.exp_zero, symmLimAvg_halfGaussJump_one] at hle
    simpa using hle
  intro hzero
  rw [hzero, Complex.zero_re] at hre_ge
  linarith

end NonVacuityWitness

end MeasureTheory
