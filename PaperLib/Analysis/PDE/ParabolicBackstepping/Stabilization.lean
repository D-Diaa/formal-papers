/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ParabolicBackstepping.Basic
public import PaperLib.Analysis.PDE.ParabolicBackstepping.BesselKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Backstepping Modes, Base-Case Stabilization, and Sharpness

Establishes an explicit trigonometric backstepping mode for the modified Bessel kernel, an
unconditional base-case exponential stabilization result in spatial `L^p(0, 1)` and
`W^{1,p}(0, 1)` (`1 ≤ p ≤ ∞`), and sharpness counterexamples for the spectral-margin and
boundary-compatibility hypotheses in 1D parabolic backstepping, proved strictly under standard
Lean axioms.

## Main results

* `PaperLib.ParabolicBackstepping.hasDerivAt_integral_upper_diag`: Leibniz rule for
  differentiating `x ↦ ∫ y in a..x, φ x y`.
* `PaperLib.ParabolicBackstepping.bessel_cos_mode_backstepping_identity`: exact backstepping
  transformation and Robin boundary compatibility of `cos(√λ₀ x)` for `besselKernel lam0`.
* `PaperLib.ParabolicBackstepping.baseCase_bessel_cos_stabilization`: explicit exponentially
  decaying classical closed-loop solution `e^{-λ₀ t} cos(√λ₀ x)` in `L^p(0, 1)` and
  `W^{1,p}(0, 1)`.
* `PaperLib.ParabolicBackstepping.sharpness_sSup_c_lt_lam0_necessary`: counterexample showing
  exponential decay fails when `sup c < λ₀` is violated (`c ≡ λ₀ = 1`).
* `PaperLib.ParabolicBackstepping.sharpness_boundaryCompatibility_necessary`: counterexample
  showing no classical closed-loop solution exists when Robin compatibility at `x = 1` fails.

## References

* M. Krstic and A. Smyshlyaev, *Boundary Control of PDEs*, SIAM, 2008,
  DOI: 10.1137/1.9780898718607, ISBN: 9780898716504.
* A. Smyshlyaev and M. Krstic, *Closed-Form Boundary State Feedbacks for a Class of 1-D Partial
  Integro-Differential Equations*, IEEE Trans. Autom. Control 49(12), 2004, pp. 2185–2202,
  DOI: 10.1109/tac.2004.838495.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  DOI: 10.1142/3302, ISBN: 9789810228835.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBackstepping

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Interval
open _root_.ParabolicBackstepping

/-! ### Moving-Upper-Limit Leibniz Rule -/

section BaseCaseAndSharpness

/-- Leibniz differentiation rule for a parameter-dependent integral whose upper limit equals the
differentiation variable: `d/dx ∫ y in a..x, φ x y = φ x x + ∫ y in a..x, φ' x y`. -/
theorem hasDerivAt_integral_upper_diag {φ φ' : ℝ → ℝ → ℝ} (a x₀ : ℝ)
    (hφ : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2))
    (hφ' : Continuous (fun q : ℝ × ℝ ↦ φ' q.1 q.2))
    (hderiv : ∀ x y : ℝ, HasDerivAt (fun u ↦ φ u y) (φ' x y) x) :
    HasDerivAt (fun x ↦ ∫ y in a..x, φ x y)
      (φ x₀ x₀ + ∫ y in a..x₀, φ' x₀ y) x₀ := by
  have hg1 : HasDerivAt (fun x ↦ ∫ y in a..x₀, φ x y)
      (∫ y in a..x₀, φ' x₀ y) x₀ := by
    have hK : IsCompact (Icc (x₀ - 1) (x₀ + 1) ×ˢ uIcc a x₀) :=
      isCompact_Icc.prod isCompact_uIcc
    have hneK : (Icc (x₀ - 1) (x₀ + 1) ×ˢ uIcc a x₀).Nonempty :=
      ⟨(x₀, a), ⟨⟨by linarith, by linarith⟩, left_mem_uIcc⟩⟩
    obtain ⟨pₘ, _, hpₘ⟩ := hK.exists_isMaxOn hneK hφ'.norm.continuousOn
    let M : ℝ := ‖φ' pₘ.1 pₘ.2‖
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ M) (x₀ := x₀) (s := Ioo (x₀ - 1) (x₀ + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Ioo_mem_nhds (by linarith) (by linarith)
    · exact Eventually.of_forall fun x ↦
        (hφ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
    · exact (hφ'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun y hy x hx ↦
        show ‖φ' x y‖ ≤ M from hpₘ (show (x, y) ∈ Icc (x₀ - 1) (x₀ + 1) ×ˢ uIcc a x₀ from
          ⟨Ioo_subset_Icc_self hx, uIoc_subset_uIcc hy⟩)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun y _ x _ ↦ hderiv x y
  have hg2 : HasDerivAt (fun x ↦ ∫ y in x₀..x, φ x y) (φ x₀ x₀) x₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hca : ContinuousAt (fun q : ℝ × ℝ ↦ φ q.1 q.2) (x₀, x₀) := hφ.continuousAt
    rw [Metric.continuousAt_iff] at hca
    obtain ⟨δ, hδ_pos, hδ⟩ := hca ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hconst : h • φ x₀ x₀ = ∫ _ in x₀..(x₀ + h), φ x₀ x₀ := by
      simp [intervalIntegral.integral_const]
    have hsub : ((∫ y in x₀..(x₀ + h), φ (x₀ + h) y) - (∫ y in x₀..x₀, φ x₀ y)) -
        h • φ x₀ x₀ = ∫ y in x₀..(x₀ + h), (φ (x₀ + h) y - φ x₀ x₀) := by
      rw [intervalIntegral.integral_same, sub_zero, hconst, ← intervalIntegral.integral_sub]
      · exact (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
      · exact intervalIntegrable_const
    rw [hsub]
    have hbound : ‖∫ y in x₀..(x₀ + h), (φ (x₀ + h) y - φ x₀ x₀)‖ ≤
        ε * |(x₀ + h) - x₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have hy' := uIoc_subset_uIcc hy
      have hy_abs : |y - x₀| < δ := by
        rw [mem_uIcc] at hy'
        rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at hh ⊢ <;>
          exact ⟨by linarith, by linarith⟩
      have hdist : dist (x₀ + h, y) (x₀, x₀) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (by simpa [add_sub_cancel_left] using hh) hy_abs
      exact (hδ hdist).le
    rw [add_sub_cancel_left] at hbound
    simpa [Real.norm_eq_abs] using hbound
  have hsum := (hg1.add hg2).congr_deriv (add_comm _ _)
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
    (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable).symm

private noncomputable def bkx (lam0 x y : ℝ) : ℝ :=
  (lam0 / 2) * besselSeries1 (lam0 * (x ^ 2 - y ^ 2)) +
    (lam0 ^ 2 * x ^ 2 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2))

private noncomputable def bky (lam0 x y : ℝ) : ℝ :=
  -(lam0 ^ 2 * x * y / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2))

private noncomputable def bkxx (lam0 x y : ℝ) : ℝ :=
  (lam0 / 2) * ((1 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))) +
    ((lam0 ^ 2 * (2 * x) / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
      (lam0 ^ 2 * x ^ 2 / 4) *
        (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))))

private noncomputable def bkyy (lam0 x y : ℝ) : ℝ :=
  -(lam0 ^ 2 * x / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) -
    (lam0 ^ 2 * x * y / 4) *
      (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (-(2 * y))))

private lemma continuous_bkx (lam0 : ℝ) : Continuous (fun q : ℝ × ℝ ↦ bkx lam0 q.1 q.2) := by
  unfold bkx
  have harg : Continuous (fun q : ℝ × ℝ ↦ lam0 * (q.1 ^ 2 - q.2 ^ 2)) :=
    continuous_const.mul ((continuous_fst.pow 2).sub (continuous_snd.pow 2))
  exact (continuous_const.mul (contDiff_besselSeries1.continuous.comp harg)).add
    (((continuous_const.mul (continuous_fst.pow 2)).div_const 4).mul
      (contDiff_besselSeries2.continuous.comp harg))

private lemma continuous_bkxx (lam0 : ℝ) : Continuous (fun q : ℝ × ℝ ↦ bkxx lam0 q.1 q.2) := by
  unfold bkxx
  have harg : Continuous (fun q : ℝ × ℝ ↦ lam0 * (q.1 ^ 2 - q.2 ^ 2)) :=
    continuous_const.mul ((continuous_fst.pow 2).sub (continuous_snd.pow 2))
  have hs2 : Continuous (fun q : ℝ × ℝ ↦ besselSeries2 (lam0 * (q.1 ^ 2 - q.2 ^ 2))) :=
    contDiff_besselSeries2.continuous.comp harg
  have hds2 : Continuous (fun q : ℝ × ℝ ↦ deriv besselSeries2 (lam0 * (q.1 ^ 2 - q.2 ^ 2))) :=
    (contDiff_besselSeries2.continuous_deriv (by simp)).comp harg
  exact (continuous_const.mul ((continuous_const.mul hs2).mul
    (continuous_const.mul (continuous_const.mul continuous_fst)))).add
    ((((continuous_const.mul (continuous_const.mul continuous_fst)).div_const 4).mul hs2).add
      (((continuous_const.mul (continuous_fst.pow 2)).div_const 4).mul
        (hds2.mul (continuous_const.mul (continuous_const.mul continuous_fst)))))

private lemma hasDerivAt_besselKernel_x (lam0 x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ besselKernel lam0 (u, y)) (bkx lam0 x y) x := by
  have ha : HasDerivAt (fun u : ℝ ↦ lam0 * (u ^ 2 - y ^ 2)) (lam0 * (2 * x)) x := by
    simpa using (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul lam0)
  have hcomp := (hasDerivAt_besselSeries1 (lam0 * (x ^ 2 - y ^ 2))).comp x ha
  have hlin : HasDerivAt (fun u : ℝ ↦ (lam0 / 2) * u) (lam0 / 2) x := by
    simpa using (hasDerivAt_id x).const_mul (lam0 / 2)
  have hfun : (fun u : ℝ ↦ besselKernel lam0 (u, y)) =
      (fun u ↦ (lam0 / 2) * u) * (besselSeries1 ∘ fun u ↦ lam0 * (u ^ 2 - y ^ 2)) := by
    ext u
    rw [besselKernel_def]
    rfl
  rw [hfun]
  refine (hlin.mul hcomp).congr_deriv ?_
  unfold bkx
  simp only [Function.comp_apply]
  ring

private lemma hasDerivAt_besselKernel_y (lam0 x y : ℝ) :
    HasDerivAt (fun v : ℝ ↦ besselKernel lam0 (x, v)) (bky lam0 x y) y := by
  have ha : HasDerivAt (fun v : ℝ ↦ lam0 * (x ^ 2 - v ^ 2)) (lam0 * (-(2 * y))) y := by
    have hv := ((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul lam0
    refine hv.congr_deriv ?_; simp
  have hcomp := (hasDerivAt_besselSeries1 (lam0 * (x ^ 2 - y ^ 2))).comp y ha
  have hfun : (fun v : ℝ ↦ besselKernel lam0 (x, v)) =
      fun v ↦ ((lam0 / 2) * x) * (besselSeries1 ∘ fun v ↦ lam0 * (x ^ 2 - v ^ 2)) v := by
    ext v
    rw [besselKernel_def]
    rfl
  rw [hfun]
  refine (hcomp.const_mul ((lam0 / 2) * x)).congr_deriv ?_
  unfold bky
  ring

private lemma hasDerivAt_bkx_x (lam0 x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ bkx lam0 u y) (bkxx lam0 x y) x := by
  have ha : HasDerivAt (fun u : ℝ ↦ lam0 * (u ^ 2 - y ^ 2)) (lam0 * (2 * x)) x := by
    simpa using (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul lam0)
  have hd2 : HasDerivAt besselSeries2 (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)))
      (lam0 * (x ^ 2 - y ^ 2)) :=
    (contDiff_besselSeries2.differentiable (by simp) _).hasDerivAt
  have hp1 := ((hasDerivAt_besselSeries1 (lam0 * (x ^ 2 - y ^ 2))).comp x ha).const_mul (lam0 / 2)
  have hp2a : HasDerivAt (fun u : ℝ ↦ lam0 ^ 2 * u ^ 2 / 4) (lam0 ^ 2 * (2 * x) / 4) x := by
    simpa using (((hasDerivAt_pow 2 x).const_mul (lam0 ^ 2)).div_const 4)
  have hp2b : HasDerivAt (fun u : ℝ ↦ besselSeries2 (lam0 * (u ^ 2 - y ^ 2)))
      (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))) x := by
    simpa only [Function.comp_def] using hd2.comp x ha
  exact (hp1.add (hp2a.mul hp2b)).congr_deriv (by unfold bkxx; rfl)

private lemma hasDerivAt_bky_y (lam0 x y : ℝ) :
    HasDerivAt (fun v : ℝ ↦ bky lam0 x v) (bkyy lam0 x y) y := by
  have ha : HasDerivAt (fun v : ℝ ↦ lam0 * (x ^ 2 - v ^ 2)) (lam0 * (-(2 * y))) y := by
    have hv := ((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul lam0
    refine hv.congr_deriv ?_; simp
  have hd2 : HasDerivAt besselSeries2 (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)))
      (lam0 * (x ^ 2 - y ^ 2)) :=
    (contDiff_besselSeries2.differentiable (by simp) _).hasDerivAt
  have hp2a : HasDerivAt (fun v : ℝ ↦ -(lam0 ^ 2 * x * v / 4)) (-(lam0 ^ 2 * x / 4)) y := by
    have hv := (((hasDerivAt_id y).const_mul (lam0 ^ 2 * x)).div_const 4).neg
    refine hv.congr_deriv ?_; simp
  have hp2b : HasDerivAt (fun v : ℝ ↦ besselSeries2 (lam0 * (x ^ 2 - v ^ 2)))
      (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (-(2 * y)))) y := by
    simpa only [Function.comp_def] using hd2.comp y ha
  refine (hp2a.mul hp2b).congr_deriv ?_
  unfold bkyy; ring

private lemma bkxx_sub_bkyy_eq (lam0 x y : ℝ) :
    bkxx lam0 x y - bkyy lam0 x y = lam0 * besselKernel lam0 (x, y) := by
  have hode := besselSeries2_ode (lam0 * (x ^ 2 - y ^ 2))
  unfold bkxx bkyy
  rw [besselKernel_def]
  have hlin :
      ((lam0 / 2) * ((1 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))) +
        ((lam0 ^ 2 * (2 * x) / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
          (lam0 ^ 2 * x ^ 2 / 4) *
            (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))))) -
      (-(lam0 ^ 2 * x / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) -
        (lam0 ^ 2 * x * y / 4) *
          (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (-(2 * y))))) =
      (lam0 ^ 2 * x / 2) *
        ((lam0 * (x ^ 2 - y ^ 2)) * deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
          2 * besselSeries2 (lam0 * (x ^ 2 - y ^ 2))) := by ring
  rw [hlin, hode]
  ring

/-- Exact backstepping transformation and Robin boundary compatibility of `cos(√λ₀ x)` for
`besselKernel lam0`, proved strictly under standard Lean axioms. -/
theorem bessel_cos_mode_backstepping_identity {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    (∀ x : ℝ, Real.cos (Real.sqrt lam0 * x) +
      ∫ y in (0 : ℝ)..x, besselKernel lam0 (x, y) * Real.cos (Real.sqrt lam0 * y) = 1) ∧
    derivWithin (fun x : ℝ ↦ Real.cos (Real.sqrt lam0 * x)) (Icc 0 1) 1 =
      controlLaw (besselKernel lam0) (fun q ↦ Real.cos (Real.sqrt lam0 * q.1)) 0 := by
  let r : ℝ := Real.sqrt lam0
  have hr2 : r * r = lam0 := Real.mul_self_sqrt hlam0
  let w0 : ℝ → ℝ := fun y ↦ Real.cos (r * y)
  let w0' : ℝ → ℝ := fun y ↦ -r * Real.sin (r * y)
  let w0'' : ℝ → ℝ := fun y ↦ -lam0 * Real.cos (r * y)
  have hw0_cont : Continuous w0 := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hw0_deriv : ∀ y : ℝ, HasDerivAt w0 (w0' y) y := by
    intro y
    have hc := (Real.hasDerivAt_cos (r * y)).comp y ((hasDerivAt_id y).const_mul r)
    refine hc.congr_deriv ?_
    simp [w0']; ring
  have hw0'_deriv : ∀ y : ℝ, HasDerivAt w0' (w0'' y) y := by
    intro y
    have hc := ((Real.hasDerivAt_sin (r * y)).comp y ((hasDerivAt_id y).const_mul r)).const_mul (-r)
    refine hc.congr_deriv ?_
    dsimp only [w0'']
    calc (-r) * (Real.cos (r * y) * (r * 1)) = -(r * r) * Real.cos (r * y) := by ring
      _ = -lam0 * Real.cos (r * y) := by rw [hr2]
  let v : ℝ → ℝ := fun x ↦ w0 x + ∫ y in (0 : ℝ)..x, besselKernel lam0 (x, y) * w0 y
  let v1 : ℝ → ℝ := fun x ↦ w0' x + (lam0 / 2) * x * w0 x +
    ∫ y in (0 : ℝ)..x, bkx lam0 x y * w0 y
  have hker_cont : Continuous (fun q : ℝ × ℝ ↦ besselKernel lam0 q * w0 q.2) :=
    (contDiff_besselKernel lam0).continuous.mul (hw0_cont.comp continuous_snd)
  have hkx_cont : Continuous (fun q : ℝ × ℝ ↦ bkx lam0 q.1 q.2 * w0 q.2) :=
    (continuous_bkx lam0).mul (hw0_cont.comp continuous_snd)
  have hbkxx_cont : Continuous (fun q : ℝ × ℝ ↦ bkxx lam0 q.1 q.2 * w0 q.2) :=
    (continuous_bkxx lam0).mul (hw0_cont.comp continuous_snd)
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (v1 x) x := by
    intro x
    have hi := hasDerivAt_integral_upper_diag (φ := fun u y ↦ besselKernel lam0 (u, y) * w0 y)
      (φ' := fun u y ↦ bkx lam0 u y * w0 y) 0 x hker_cont hkx_cont
      fun u y ↦ (hasDerivAt_besselKernel_x lam0 u y).mul_const (w0 y)
    refine ((hw0_deriv x).add hi).congr_deriv ?_
    simp only [v1, besselKernel_diag]
    ring
  have hv1_deriv : ∀ x : ℝ, HasDerivAt v1 0 x := by
    intro x
    have hi := hasDerivAt_integral_upper_diag (φ := fun u y ↦ bkx lam0 u y * w0 y)
      (φ' := fun u y ↦ bkxx lam0 u y * w0 y) 0 x hkx_cont hbkxx_cont
      fun u y ↦ (hasDerivAt_bkx_x lam0 u y).mul_const (w0 y)
    have hdiag : HasDerivAt (fun u : ℝ ↦ (lam0 / 2) * u * w0 u)
        ((lam0 / 2) * w0 x + (lam0 / 2) * x * w0' x) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (lam0 / 2) * u) (lam0 / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (lam0 / 2)
      exact hlin.mul (hw0_deriv x)
    have hsum := ((hw0'_deriv x).add hdiag).add hi
    let F : ℝ → ℝ := fun y ↦ bky lam0 x y * w0 y - besselKernel lam0 (x, y) * w0' y
    have hF : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt F (bkxx lam0 x y * w0 y) y := by
      intro y _
      have hdF := ((hasDerivAt_bky_y lam0 x y).mul (hw0_deriv y)).sub
        ((hasDerivAt_besselKernel_y lam0 x y).mul (hw0'_deriv y))
      refine hdF.congr_deriv ?_
      have heq := bkxx_sub_bkyy_eq lam0 x y
      have hw0y : Real.cos (r * y) = w0 y := rfl
      dsimp only [w0''] at *
      rw [hw0y]
      calc bkyy lam0 x y * w0 y + bky lam0 x y * w0' y -
            (bky lam0 x y * w0' y + besselKernel lam0 (x, y) * (-lam0 * w0 y))
          = (bkyy lam0 x y + lam0 * besselKernel lam0 (x, y)) * w0 y := by ring
        _ = bkxx lam0 x y * w0 y := by rw [← heq]; ring
    have hint_eq : ∫ y in (0 : ℝ)..x, bkxx lam0 x y * w0 y = F x - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((hbkxx_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable)
    refine hsum.congr_deriv ?_
    rw [hint_eq]
    have hF0 : F 0 = 0 := by simp [F, bky, w0']
    have hkx_diag : bkx lam0 x x + bky lam0 x x = lam0 / 2 := by
      unfold bkx bky
      simp [besselSeries1_zero, besselSeries2_zero]
      ring
    have hdiag_mul : bkx lam0 x x * w0 x + bky lam0 x x * w0 x = (lam0 / 2) * w0 x := by
      rw [← add_mul, hkx_diag]
    have hw0x : Real.cos (r * x) = w0 x := rfl
    rw [hF0, sub_zero]
    dsimp only [F, w0'']
    rw [besselKernel_diag, hw0x]
    linarith [hdiag_mul]
  have hv1_zero : ∀ x : ℝ, v1 x = 0 := by
    intro x
    have hc := is_const_of_deriv_eq_zero
      (fun u ↦ (hv1_deriv u).differentiableAt) (fun u ↦ (hv1_deriv u).deriv) x 0
    have h0 : v1 0 = 0 := by simp [v1, w0']
    exact hc.trans h0
  have hv_one : ∀ x : ℝ, v x = 1 := by
    intro x
    have hv0 : ∀ u : ℝ, HasDerivAt v 0 u := fun u ↦ (hv1_zero u) ▸ hv_deriv u
    have hc := is_const_of_deriv_eq_zero
      (fun u ↦ (hv0 u).differentiableAt) (fun u ↦ (hv0 u).deriv) x 0
    have h0 : v 0 = 1 := by simp [v, w0]
    exact hc.trans h0
  refine ⟨hv_one, ?_⟩
  have h1 := hv1_zero 1
  have hd1 : derivWithin w0 (Icc 0 1) 1 = w0' 1 :=
    (hw0_deriv 1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1
      (right_mem_Icc.2 zero_le_one))
  have hint : (∫ y in (0 : ℝ)..1, bkx lam0 1 y * w0 y) =
      ∫ y in (0 : ℝ)..1, partialKX (besselKernel lam0) 1 y * w0 y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hmem : (1, y) ∈ triangleD := mem_triangleD_iff.2 ⟨hy.1, hy.2, le_rfl⟩
    rw [(partialKX_partialKY_besselKernel lam0 hmem).1]
    unfold bkx
    ring
  rw [hd1, controlLaw_def, besselKernel_diag]
  dsimp only [v1] at h1
  rw [hint] at h1
  linarith

private lemma inH2Theta_cos_scaled {theta : ℝ≥0}
    (htheta1 : theta ≤ (1 / 2 : ℝ≥0)) (lam0 : ℝ) :
    InH2Theta theta (fun x : ℝ ↦ Real.cos (Real.sqrt lam0 * x)) := by
  let r : ℝ := Real.sqrt lam0
  let w0 : ℝ → ℝ := fun x ↦ Real.cos (r * x)
  have hcd : ContDiff ℝ ⊤ w0 := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hcongr : EqOn (derivWithin w0 (Icc 0 1)) (fun y : ℝ ↦ -r * Real.sin (r * y)) (Icc 0 1) := by
    intro y hy
    have hd : HasDerivAt w0 (-r * Real.sin (r * y)) y := by
      have h1 := ((Real.hasDerivAt_cos (r * y)).comp y ((hasDerivAt_id y).const_mul r))
      refine h1.congr_deriv ?_; simp [mul_comm]
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
  have hd2 : EqOn
      (fun x ↦ derivWithin (fun y ↦ derivWithin w0 (Icc 0 1) y) (Icc 0 1) x)
      (fun x ↦ -r ^ 2 * Real.cos (r * x)) (Icc 0 1) := by
    intro x hx
    change derivWithin (derivWithin w0 (Icc 0 1)) (Icc 0 1) x = -r ^ 2 * Real.cos (r * x)
    rw [derivWithin_congr hcongr (hcongr hx)]
    have hd : HasDerivAt (fun y : ℝ ↦ -r * Real.sin (r * y)) (-r ^ 2 * Real.cos (r * x)) x := by
      have hc := ((Real.hasDerivAt_sin (r * x)).comp x
        ((hasDerivAt_id x).const_mul r)).const_mul (-r)
      refine hc.congr_deriv ?_; ring
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  rw [inH2Theta_iff]
  refine ⟨hcd.contDiffOn.of_le le_top, ⟨‖-r ^ 2‖₊ * ‖r‖₊, ?_⟩⟩
  have hlip : LipschitzWith (‖-r ^ 2‖₊ * ‖r‖₊) (fun x : ℝ ↦ -r ^ 2 * Real.cos (r * x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    have hcos := Real.lipschitzWith_cos.dist_le_mul (r * x) (r * y)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_one, one_mul] at hcos
    push_cast
    calc |(-r ^ 2)| * |Real.cos (r * x) - Real.cos (r * y)|
        ≤ |(-r ^ 2)| * (|r| * |x - y|) := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |(-r ^ 2)| * |r| * |x - y| := by ring
  intro x hx y hy
  rw [hd2 hx, hd2 hy]
  have he1 : edist (-r ^ 2 * Real.cos (r * x)) (-r ^ 2 * Real.cos (r * y)) ≤
      (‖-r ^ 2‖₊ * ‖r‖₊ : ℝ≥0∞) * edist x y := hlip.edist_le_mul x y
  have hed_le : edist x y ≤ 1 := by
    rw [edist_dist, Real.dist_eq]
    have habs : |x - y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    simpa using ENNReal.ofReal_le_ofReal habs
  have hp_le : edist x y ≤ edist x y ^ (theta : ℝ) := by
    have ht1 : (theta : ℝ) ≤ 1 := by exact_mod_cast htheta1.trans (by norm_num)
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge hed_le ht1
  exact he1.trans (mul_le_mul_of_nonneg_left hp_le (by positivity))

/-- Explicit base-case stabilization for the constant zero plant `c = 0`, `f = 0`, and `λ₀ > 0`:
the cosine mode `w(x, t) = e^{-λ₀ t} cos(√λ₀ x)` is a classical closed-loop solution under
`besselKernel lam0` with exact exponential decay rate `λ₀` in both `L^p(0, 1)` and `W^{1,p}(0, 1)`,
proved under standard Lean axioms. -/
theorem baseCase_bessel_cos_stabilization {p : ℝ≥0∞} (hp : 1 ≤ p)
    {theta : ℝ≥0} (htheta0 : 0 < theta) (htheta1 : theta ≤ (1 / 2 : ℝ≥0))
    {lam0 : ℝ} (hlam0 : 0 < lam0) :
    let w0 : ℝ → ℝ := fun x ↦ Real.cos (Real.sqrt lam0 * x)
    let w : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-lam0 * q.2) * Real.cos (Real.sqrt lam0 * q.1)
    HasStandingCoeffAssumptions theta 0 0 0 0 0 (fun _ ↦ 0) (fun s ↦ s) lam0 ∧
    InInitialSetW0 theta (besselKernel lam0) w0 ∧
    (∀ T > 0, IsClosedLoopSolution T 0 0 (besselKernel lam0) w0 w) ∧
    (∀ t : ℝ, lpNorm01 p (fun x ↦ w (x, t)) = Real.exp (-lam0 * t) * lpNorm01 p w0) ∧
    (∀ t : ℝ, w1pNorm p (fun x ↦ w (x, t)) = Real.exp (-lam0 * t) * w1pNorm p w0) := by
  let r : ℝ := Real.sqrt lam0
  have hr2 : r * r = lam0 := Real.mul_self_sqrt hlam0.le
  let w0 : ℝ → ℝ := fun x ↦ Real.cos (r * x)
  let w : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-lam0 * q.2) * Real.cos (r * q.1)
  have hstand : HasStandingCoeffAssumptions theta 0 0 0 0 0 (fun _ ↦ 0) (fun s ↦ s) lam0 := by
    rw [hasStandingCoeffAssumptions_iff]
    refine ⟨htheta0, htheta1, continuousOn_const, ?_, fun _ _ _ _ ↦ by simp,
      continuousOn_const, continuousOn_const, fun T _ ↦ ?_, ?_, fun _ _ _ _ _ _ ↦ by simp,
      continuousOn_id, fun s hs ↦ hs, continuousOn_const, fun _ _ ↦ le_rfl,
      tendsto_const_nhds, hlam0, ?_⟩
    · rw [inParabolicHolderInf_iff]
      exact ⟨0, 0, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
    · rw [inW212_iff]
      exact ⟨0, 0, 0, TauCeti.hasWeakLineDerivOn_zero, TauCeti.hasWeakLineDerivOn_zero,
        TauCeti.hasWeakLineDerivOn_zero, MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero⟩
    · refine ⟨0, ?_⟩
      rintro _ ⟨q, _, rfl⟩
      simp
    · have him : ((fun q : ℝ × ℝ ↦ (0 : ℝ)) '' closedQInf) = {0} := by
        ext z
        simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hz ↦ ⟨(0, 0),
          mem_closedQInf_iff.2 ⟨left_mem_Icc.2 zero_le_one, le_rfl⟩, hz.symm⟩⟩
      simpa [him] using hlam0
  have hw0_set : InInitialSetW0 theta (besselKernel lam0) w0 := by
    rw [inInitialSetW0_iff]
    refine ⟨inH2Theta_cos_scaled htheta1 lam0, ?_, ?_⟩
    · have hd0 : HasDerivAt w0 (-r * Real.sin (r * 0)) 0 := by
        have h1 := (Real.hasDerivAt_cos (r * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul r)
        refine h1.congr_deriv ?_; simp [mul_comm]
      rw [hd0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0
        (left_mem_Icc.2 zero_le_one))]
      simp
    · have hid := (bessel_cos_mode_backstepping_identity hlam0.le).2
      rw [controlLaw_def] at hid
      simpa only [w0, r] using hid
  have hsol : ∀ T > 0, IsClosedLoopSolution T 0 0 (besselKernel lam0) w0 w := by
    intro T hT
    have hpx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        partialX w x t = Real.exp (-lam0 * t) * (-r * Real.sin (r * x)) := by
      intro x hx t
      rw [partialX_def]
      have hd : HasDerivAt (fun y : ℝ ↦ w (y, t)) (Real.exp (-lam0 * t) * (-r * Real.sin (r * x)))
          x := by
        have h1 := ((Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id x).const_mul r)).const_mul
          (Real.exp (-lam0 * t))
        refine h1.congr_deriv ?_; ring
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hpxx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        partialXX w x t = Real.exp (-lam0 * t) * (-lam0 * Real.cos (r * x)) := by
      intro x hx t
      have hcongr : EqOn (fun y : ℝ ↦ partialX w y t)
          (fun y : ℝ ↦ Real.exp (-lam0 * t) * (-r * Real.sin (r * y))) (Icc 0 1) :=
        fun y hy ↦ hpx y hy t
      rw [partialXX_def, derivWithin_congr hcongr (hcongr hx)]
      have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam0 * t) * (-r * Real.sin (r * y)))
          (Real.exp (-lam0 * t) * (-lam0 * Real.cos (r * x))) x := by
        have h1 := (((Real.hasDerivAt_sin (r * x)).comp x
          ((hasDerivAt_id x).const_mul r)).const_mul (-r)).const_mul (Real.exp (-lam0 * t))
        refine h1.congr_deriv ?_
        calc Real.exp (-lam0 * t) * ((-r) * (Real.cos (r * x) * (r * 1)))
            = Real.exp (-lam0 * t) * (-(r * r) * Real.cos (r * x)) := by ring
          _ = Real.exp (-lam0 * t) * (-lam0 * Real.cos (r * x)) := by rw [hr2]
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hpt : ∀ x : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
        partialT T w x t = Real.exp (-lam0 * t) * (-lam0 * Real.cos (r * x)) := by
      intro x t ht
      rw [partialT_def]
      have hd : HasDerivAt (fun s : ℝ ↦ w (x, s))
          (Real.exp (-lam0 * t) * (-lam0 * Real.cos (r * x))) t := by
        have h1 := (((hasDerivAt_id t).const_mul (-lam0)).exp).mul_const (Real.cos (r * x))
        refine h1.congr_deriv ?_; simp only [id_eq]; ring
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
    have hc21 : InC21 T w := by
      rw [inC21_iff]
      have hw_cont : Continuous w :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_fst))
      have hx_cont : Continuous
          (fun p : ℝ × ℝ ↦ Real.exp (-lam0 * p.2) * (-r * Real.sin (r * p.1))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst)))
      have hxx_cont : Continuous
          (fun p : ℝ × ℝ ↦ Real.exp (-lam0 * p.2) * (-lam0 * Real.cos (r * p.1))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))
      refine ⟨hT, fun x hx t ht ↦ ⟨?_, ?_, ?_⟩, hw_cont.continuousOn, ?_, ?_, ?_⟩
      · exact (((Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id x).const_mul r)).const_mul
          (Real.exp (-lam0 * t))).differentiableAt.differentiableWithinAt
      · have hd2 : DifferentiableWithinAt ℝ
            (fun y : ℝ ↦ Real.exp (-lam0 * t) * (-r * Real.sin (r * y))) (Icc 0 1) x :=
          ((((Real.hasDerivAt_sin (r * x)).comp x ((hasDerivAt_id x).const_mul r)).const_mul
            (-r)).const_mul (Real.exp (-lam0 * t))).differentiableAt.differentiableWithinAt
        exact hd2.congr (fun y hy ↦ hpx y hy t) (hpx x hx t)
      · exact ((((hasDerivAt_id t).const_mul (-lam0)).exp).mul_const
          (Real.cos (r * x))).differentiableAt.differentiableWithinAt
      · exact hx_cont.continuousOn.congr fun q hq ↦ hpx q.1 (mem_closedQ_iff.1 hq).1 q.2
      · exact hxx_cont.continuousOn.congr fun q hq ↦ hpxx q.1 (mem_closedQ_iff.1 hq).1 q.2
      · exact hxx_cont.continuousOn.congr fun q hq ↦ hpt q.1 q.2 (mem_closedQ_iff.1 hq).2
    rw [isClosedLoopSolution_iff, isPlantSolution_iff]
    refine ⟨hc21, fun x hx t ht ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [hpt x t (Ioo_subset_Icc_self ht), hpxx x (Ioo_subset_Icc_self hx) t]
      simp
    · rw [hpx 0 (left_mem_Icc.2 zero_le_one) t]
      simp
    · rw [hpx 1 (right_mem_Icc.2 zero_le_one) t]
      have hcl : controlLaw (besselKernel lam0) w t =
          Real.exp (-lam0 * t) * controlLaw (besselKernel lam0) (fun q ↦ w0 q.1) 0 := by
        rw [controlLaw_def, controlLaw_def]
        have hint : (∫ y in (0 : ℝ)..1, partialKX (besselKernel lam0) 1 y * w (y, t)) =
            Real.exp (-lam0 * t) *
              ∫ y in (0 : ℝ)..1, partialKX (besselKernel lam0) 1 y * w0 y := by
          have hfun : (fun y : ℝ ↦ partialKX (besselKernel lam0) 1 y * w (y, t)) =
              fun y : ℝ ↦ Real.exp (-lam0 * t) * (partialKX (besselKernel lam0) 1 y * w0 y) := by
            ext y; dsimp [w, w0]; ring
          rw [hfun, intervalIntegral.integral_const_mul]
        rw [hint]
        dsimp [w, w0]
        ring
      rw [hcl, ← (bessel_cos_mode_backstepping_identity hlam0.le).2]
      have hd1 : HasDerivAt w0 (-r * Real.sin (r * 1)) 1 := by
        have h1 := (Real.hasDerivAt_cos (r * 1)).comp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).const_mul r)
        refine h1.congr_deriv ?_; simp [mul_comm]
      rw [hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1
        (right_mem_Icc.2 zero_le_one))]
    · simp [w, w0]
  refine ⟨hstand, hw0_set, hsol, ?_, ?_⟩
  · intro t
    have hfn : (fun x : ℝ ↦ w (x, t)) = fun x : ℝ ↦ Real.exp (-lam0 * t) * w0 x := rfl
    rw [hfn, lpNorm01_const_mul, abs_of_pos (Real.exp_pos _)]
  · intro t
    have hfn : (fun x : ℝ ↦ w (x, t)) = fun x : ℝ ↦ Real.exp (-lam0 * t) * w0 x := rfl
    rw [hfn, w1pNorm_const_mul hp, abs_of_pos (Real.exp_pos _)]

/-- Sharpness of the spectral-margin hypothesis `sup c < λ₀`: when `λ₀ = 1`, `c ≡ 1`, `c₁ ≡ 1`,
`c₂ = c₃ = f = 0`, all standing assumptions except `sup c < λ₀` hold, `besselKernel 1` solves the
kernel PDE in `C^2(D)`, `cos ∈ W₀`, and `w(x, t) = cos x` is a stationary closed-loop solution for
all `T > 0` whose `L^p(0, 1)` norm fails to decay exponentially. -/
theorem sharpness_sSup_c_lt_lam0_necessary {p : ℝ≥0∞} (hp : 1 ≤ p)
    {theta : ℝ≥0} (htheta1 : theta ≤ (1 / 2 : ℝ≥0)) :
    InParabolicHolderInf theta (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧
    (∀ T > 0, InW212 T (0 : ℝ × ℝ → ℝ)) ∧
    InC2D (besselKernel 1) ∧
    IsKernelPDE 1 (fun _ ↦ 1) 0 (besselKernel 1) ∧
    InInitialSetW0 theta (besselKernel 1) Real.cos ∧
    (∀ T > 0, IsClosedLoopSolution T (fun _ ↦ 1) 0 (besselKernel 1) Real.cos
      (fun q ↦ Real.cos q.1)) ∧
    ¬ ∃ sigma0 C0 : ℝ, 0 < sigma0 ∧ 0 < C0 ∧
      ∀ (T : ℝ) (t : ℝ), 0 < T → t ∈ Ioo 0 T →
        lpNorm01 p (fun x ↦ (fun q : ℝ × ℝ ↦ Real.cos q.1) (x, t)) ≤
          C0 * Real.exp (-sigma0 * t) * lpNorm01 p Real.cos := by
  have hholder : InParabolicHolderInf theta (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := by
    rw [inParabolicHolderInf_iff]
    exact ⟨0, 1, fun _ _ ↦ by norm_num, fun _ _ _ _ ↦ by simp⟩
  have hw212 : ∀ T > 0, InW212 T (0 : ℝ × ℝ → ℝ) := fun T _ ↦ by
    rw [inW212_iff]
    exact ⟨0, 0, 0, TauCeti.hasWeakLineDerivOn_zero, TauCeti.hasWeakLineDerivOn_zero,
      TauCeti.hasWeakLineDerivOn_zero, MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero⟩
  have hk_pde : IsKernelPDE 1 (fun _ ↦ 1) 0 (besselKernel 1) := by
    have hb := isKernelPDE_besselKernel 1
    rw [isKernelPDE_iff] at hb ⊢
    refine ⟨fun q hq ↦ ?_, hb.2.1, hb.2.2.1, hb.2.2.2⟩
    have hmu : muCoeff 1 (fun _ ↦ (1 : ℝ)) q.1 q.2 = muCoeff 1 0 q.1 q.2 := by
      simp [muCoeff_def]
    simpa only [hmu] using hb.1 q hq
  have hw0_set : InInitialSetW0 theta (besselKernel 1) Real.cos := by
    rw [inInitialSetW0_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa using inH2Theta_cos_scaled htheta1 1
    · have hd0 : HasDerivAt Real.cos (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
      rw [hd0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0
        (left_mem_Icc.2 zero_le_one))]
      simp
    · have hid := (bessel_cos_mode_backstepping_identity zero_le_one).2
      simpa [controlLaw_def] using hid
  have hsol : ∀ T > 0, IsClosedLoopSolution T (fun _ ↦ 1) 0 (besselKernel 1) Real.cos
      (fun q ↦ Real.cos q.1) := by
    intro T hT
    let w : ℝ × ℝ → ℝ := fun q ↦ Real.cos q.1
    have hpx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, partialX w x t = -Real.sin x := by
      intro x hx t
      rw [partialX_def]
      exact (Real.hasDerivAt_cos x).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have hpxx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, partialXX w x t = -Real.cos x := by
      intro x hx t
      have hcongr : EqOn (fun y : ℝ ↦ partialX w y t) (fun y : ℝ ↦ -Real.sin y) (Icc 0 1) :=
        fun y hy ↦ hpx y hy t
      rw [partialXX_def, derivWithin_congr hcongr (hcongr hx)]
      exact (Real.hasDerivAt_sin x).neg.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have hpt : ∀ x : ℝ, ∀ t ∈ Icc (0 : ℝ) T, partialT T w x t = 0 := by
      intro x t ht
      rw [partialT_def]
      exact (hasDerivAt_const t (Real.cos x)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hT t ht)
    have hc21 : InC21 T w := by
      rw [inC21_iff]
      refine ⟨hT, fun x hx t ht ↦ ⟨?_, ?_, ?_⟩,
        (Real.continuous_cos.comp continuous_fst).continuousOn, ?_, ?_, ?_⟩
      · exact (Real.hasDerivAt_cos x).differentiableAt.differentiableWithinAt
      · exact (Real.hasDerivAt_sin x).neg.differentiableAt.differentiableWithinAt.congr
          (fun y hy ↦ hpx y hy t) (hpx x hx t)
      · exact (hasDerivAt_const t (Real.cos x)).differentiableAt.differentiableWithinAt
      · exact (Real.continuous_sin.comp continuous_fst).neg.continuousOn.congr
          fun q hq ↦ hpx q.1 (mem_closedQ_iff.1 hq).1 q.2
      · exact (Real.continuous_cos.comp continuous_fst).neg.continuousOn.congr
          fun q hq ↦ hpxx q.1 (mem_closedQ_iff.1 hq).1 q.2
      · exact continuousOn_const.congr fun q hq ↦ hpt q.1 q.2 (mem_closedQ_iff.1 hq).2
    rw [isClosedLoopSolution_iff, isPlantSolution_iff]
    refine ⟨hc21, fun x hx t ht ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun x _ ↦ rfl⟩
    · rw [hpt x t (Ioo_subset_Icc_self ht), hpxx x (Ioo_subset_Icc_self hx) t]
      simp
    · rw [hpx 0 (left_mem_Icc.2 zero_le_one) t]; simp
    · rw [hpx 1 (right_mem_Icc.2 zero_le_one) t]
      have hid := (bessel_cos_mode_backstepping_identity zero_le_one).2
      have hder : derivWithin (fun x : ℝ ↦ Real.cos (Real.sqrt 1 * x)) (Icc 0 1) 1 =
          -Real.sin 1 := by
        simpa using (Real.hasDerivAt_cos 1).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one))
      rw [hder] at hid
      simpa [controlLaw_def, w] using hid
  refine ⟨hholder, hw212, inC2D_besselKernel 1, hk_pde, hw0_set, hsol, ?_⟩
  rintro ⟨sigma0, C0, hsig, hC0, hdec⟩
  have hcos1_pos : 0 < Real.cos 1 := Real.cos_one_pos
  have hle_cos : ∀ x ∈ Ioo (0 : ℝ) 1, Real.cos 1 ≤ Real.cos x := fun x hx ↦
    (Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le.trans (by linarith [Real.two_le_pi])⟩
      ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ hx.2).le
  have hnorm_pos : 0 < lpNorm01 p Real.cos :=
    lt_of_lt_of_le hcos1_pos (le_lpNorm01_of_le hp hcos1_pos.le Real.continuous_cos.continuousOn
      fun x hx ↦ (hle_cos x hx).trans (le_abs_self _))
  let t : ℝ := max 1 ((Real.log (2 * C0)) / sigma0)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound := hdec (t + 1) t (by linarith) ⟨ht_pos, by linarith⟩
  have h1_le : 1 ≤ C0 * Real.exp (-sigma0 * t) := by
    have hmul : lpNorm01 p Real.cos * 1 ≤ lpNorm01 p Real.cos * (C0 * Real.exp (-sigma0 * t)) := by
      simpa [mul_comm, mul_assoc] using hbound
    exact le_of_mul_le_mul_left hmul hnorm_pos
  have hlog : Real.log (2 * C0) / sigma0 ≤ t := le_max_right _ _
  have hst : Real.log (2 * C0) ≤ sigma0 * t := by
    rw [mul_comm sigma0 t]
    exact (div_le_iff₀ hsig).1 hlog
  have hexp : 2 * C0 ≤ Real.exp (sigma0 * t) := by
    rw [← Real.exp_log (by positivity : 0 < 2 * C0)]
    exact Real.exp_le_exp.2 hst
  have hneg : Real.exp (-sigma0 * t) ≤ (2 * C0)⁻¹ := by
    rw [show -sigma0 * t = -(sigma0 * t) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  have hcontra : C0 * Real.exp (-sigma0 * t) ≤ 1 / 2 := by
    calc C0 * Real.exp (-sigma0 * t) ≤ C0 * (2 * C0)⁻¹ :=
          mul_le_mul_of_nonneg_left hneg hC0.le
      _ = 1 / 2 := by field_simp [hC0.ne']
  linarith

/-- Sharpness of the Robin compatibility condition in `InInitialSetW0`: for `λ₀ = 1`, `c = 0`,
`f = 0`, `k = besselKernel 1`, the datum `w₀ ≡ 1` lies in `H^{2+θ}([0, 1])` with `w₀'(0) = 0`,
violates compatibility at `x = 1`, and admits no classical closed-loop solution on any horizon
`T > 0`. -/
theorem sharpness_boundaryCompatibility_necessary {theta : ℝ≥0} :
    InH2Theta theta (fun _ : ℝ ↦ (1 : ℝ)) ∧
    derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) 0 = 0 ∧
    ¬ InInitialSetW0 theta (besselKernel 1) (fun _ : ℝ ↦ (1 : ℝ)) ∧
    ∀ T > 0, ¬ ∃ w : ℝ × ℝ → ℝ,
      IsClosedLoopSolution T 0 0 (besselKernel 1) (fun _ : ℝ ↦ (1 : ℝ)) w := by
  let w0 : ℝ → ℝ := fun _ ↦ 1
  have hh2 : InH2Theta theta w0 := by
    rw [inH2Theta_iff]
    refine ⟨contDiffOn_const, ⟨0, fun x hx y hy ↦ ?_⟩⟩
    have hd0 : ∀ z ∈ Icc (0 : ℝ) 1,
        derivWithin (fun u ↦ derivWithin w0 (Icc 0 1) u) (Icc 0 1) z = 0 := by
      intro z hz
      have hcongr : EqOn (derivWithin w0 (Icc 0 1)) (fun _ ↦ (0 : ℝ)) (Icc 0 1) := by
        intro u hu
        exact (hasDerivAt_const u (1 : ℝ)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one u hu)
      change derivWithin (derivWithin w0 (Icc 0 1)) (Icc 0 1) z = 0
      rw [derivWithin_congr hcongr (hcongr hz)]
      exact (hasDerivAt_const z (0 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one z hz)
    have h0x := hd0 x hx
    have h0y := hd0 y hy
    dsimp only
    rw [h0x, h0y, edist_self]
    simp
  have hw0_0 : derivWithin w0 (Icc 0 1) 0 = 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
  have hcl_neg : controlLaw (besselKernel 1) (fun _ ↦ (1 : ℝ)) 0 < 0 := by
    rw [controlLaw_def, besselKernel_diag]
    have hnonneg : 0 ≤ ∫ y in (0 : ℝ)..1, partialKX (besselKernel 1) 1 y * 1 := by
      refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
      rw [mul_one]
      exact (partialKX_besselKernel_pos_on_boundary zero_lt_one hy).le
    linarith
  have hnot_w0 : ¬ InInitialSetW0 theta (besselKernel 1) w0 := by
    intro h
    rw [inInitialSetW0_iff] at h
    have hw1 : derivWithin w0 (Icc 0 1) 1 = 0 :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one))
    rw [controlLaw_def] at hcl_neg
    linarith [h.2.2]
  refine ⟨hh2, hw0_0, hnot_w0, ?_⟩
  rintro T hT ⟨w, hw⟩
  rw [isClosedLoopSolution_iff, isPlantSolution_iff] at hw
  rcases hw with ⟨hc21, -, -, hbc1, hinit⟩
  have hc21_unfold := (inC21_iff T w).1 hc21
  have hw_cont0 : ContinuousOn (fun x : ℝ ↦ w (x, 0)) (Icc 0 1) :=
    hc21_unfold.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ mem_closedQ_iff.2 ⟨hx, left_mem_Icc.2 hT.le⟩
  have hw_init_icc : EqOn (fun x : ℝ ↦ w (x, 0)) (fun _ ↦ 1) (Icc 0 1) := by
    intro x hx
    have hmem : x ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
      exact hx
    have hne : Filter.NeBot (𝓝[Ioo (0 : ℝ) 1] x) := mem_closure_iff_nhdsWithin_neBot.1 hmem
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hw_cont0 x hx).tendsto.mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
      tendsto_const_nhds (eventually_nhdsWithin_of_forall fun y hy ↦ hinit y hy)
  have hpx_at_0 : partialX w 1 0 = 0 := by
    rw [partialX_def, derivWithin_congr hw_init_icc (hw_init_icc (right_mem_Icc.2 zero_le_one))]
    exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one))
  have hF : Filter.NeBot (𝓝[Ioo 0 T] (0 : ℝ)) := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ioo hT.ne]
    exact left_mem_Icc.2 hT.le
  have hlim_left : Tendsto (fun t : ℝ ↦ partialX w 1 t) (𝓝[Ioo 0 T] 0) (𝓝 0) := by
    have hcont_t : ContinuousOn (fun t : ℝ ↦ partialX w 1 t) (Icc 0 T) :=
      hc21_unfold.2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ mem_closedQ_iff.2 ⟨right_mem_Icc.2 zero_le_one, ht⟩
    simpa [hpx_at_0] using (hcont_t.continuousWithinAt (left_mem_Icc.2 hT.le)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hlim_right : Tendsto (fun t : ℝ ↦ controlLaw (besselKernel 1) w t) (𝓝[Ioo 0 T] 0)
      (𝓝 (controlLaw (besselKernel 1) (fun _ ↦ 1) 0)) := by
    simp_rw [controlLaw_def]
    have hterm1 : Tendsto (fun t : ℝ ↦ -(besselKernel 1 (1, 1) * w (1, t))) (𝓝[Ioo 0 T] 0)
        (𝓝 (-(besselKernel 1 (1, 1) * 1))) := by
      have hwt : ContinuousOn (fun t : ℝ ↦ w (1, t)) (Icc 0 T) :=
        hc21_unfold.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ mem_closedQ_iff.2 ⟨right_mem_Icc.2 zero_le_one, ht⟩
      have hlim_w1 : Tendsto (fun t : ℝ ↦ w (1, t)) (𝓝[Ioo 0 T] 0) (𝓝 1) := by
        simpa [hw_init_icc (right_mem_Icc.2 zero_le_one)] using
          (hwt.continuousWithinAt (left_mem_Icc.2 hT.le)).tendsto.mono_left
            (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      exact (tendsto_const_nhds.mul hlim_w1).neg
    have hkx_cont : ContinuousOn (fun y : ℝ ↦ partialKX (besselKernel 1) 1 y) (Icc 0 1) := by
      have hcont : ContinuousOn
          (fun y : ℝ ↦ (1 / 2 : ℝ) * besselSeries1 (1 * (1 ^ 2 - y ^ 2)) +
            (1 ^ 2 * 1 ^ 2 / 4) * besselSeries2 (1 * (1 ^ 2 - y ^ 2))) (Icc 0 1) := by
        have hc1 : Continuous (fun y : ℝ ↦ besselSeries1 (1 * (1 ^ 2 - y ^ 2))) :=
          contDiff_besselSeries1.continuous.comp
            (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))
        have hc2 : Continuous (fun y : ℝ ↦ besselSeries2 (1 * (1 ^ 2 - y ^ 2))) :=
          contDiff_besselSeries2.continuous.comp
            (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))
        exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).continuousOn
      exact hcont.congr fun y hy ↦ (partialKX_partialKY_besselKernel 1
        (mem_triangleD_iff.2 ⟨hy.1, hy.2, le_rfl⟩)).1
    have hclosedQ : closedQ T = Icc 0 1 ×ˢ Icc 0 T := by
      ext q; exact mem_closedQ_iff
    have hcompQ : IsCompact (closedQ T) := by
      rw [hclosedQ]
      exact isCompact_Icc.prod isCompact_Icc
    obtain ⟨pm, _, hpm⟩ := hcompQ.exists_isMaxOn
      ⟨(0, 0), mem_closedQ_iff.2 ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 hT.le⟩⟩
      hc21_unfold.2.2.1.norm
    obtain ⟨ym, _, hym⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, left_mem_Icc.2 zero_le_one⟩ hkx_cont.norm
    let Cbound : ℝ := ‖partialKX (besselKernel 1) 1 ym‖ * ‖w pm‖
    have hterm2 : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..1, partialKX (besselKernel 1) 1 y * w (y, t))
        (𝓝[Ioo 0 T] 0) (𝓝 (∫ y in (0 : ℝ)..1, partialKX (besselKernel 1) 1 y * 1)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ Cbound) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hwt : ContinuousOn (fun y : ℝ ↦ w (y, t)) (Icc 0 1) :=
          hc21_unfold.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y hy ↦ mem_closedQ_iff.2 ⟨hy, Ioo_subset_Icc_self ht⟩
        rw [uIoc_of_le zero_le_one]
        exact ((hkx_cont.mul hwt).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards with y hy
        rw [uIoc_of_le zero_le_one] at hy
        have hmem_y : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
        have hmem_q : (y, t) ∈ closedQ T := mem_closedQ_iff.2 ⟨hmem_y, Ioo_subset_Icc_self ht⟩
        simpa only [Cbound, norm_mul] using
          mul_le_mul (hym hmem_y) (hpm hmem_q) (norm_nonneg _) (norm_nonneg _)
      · filter_upwards with y hy
        rw [uIoc_of_le zero_le_one] at hy
        have hmem_y : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
        have hwt : ContinuousOn (fun t : ℝ ↦ w (y, t)) (Icc 0 T) :=
          hc21_unfold.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
            fun t ht ↦ mem_closedQ_iff.2 ⟨hmem_y, ht⟩
        have hlim_wy : Tendsto (fun t : ℝ ↦ w (y, t)) (𝓝[Ioo 0 T] 0) (𝓝 1) := by
          simpa [hw_init_icc hmem_y] using
            (hwt.continuousWithinAt (left_mem_Icc.2 hT.le)).tendsto.mono_left
              (nhdsWithin_mono 0 Ioo_subset_Icc_self)
        exact tendsto_const_nhds.mul hlim_wy
    have hsub := hterm1.sub hterm2
    simpa only [neg_mul] using hsub
  have hlim_eq : Tendsto (fun t : ℝ ↦ partialX w 1 t) (𝓝[Ioo 0 T] 0)
      (𝓝 (controlLaw (besselKernel 1) (fun _ ↦ 1) 0)) :=
    hlim_right.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hbc1 t ht).symm)
  have hcontra : (0 : ℝ) = controlLaw (besselKernel 1) (fun _ ↦ (1 : ℝ)) 0 :=
    tendsto_nhds_unique hlim_left hlim_eq
  linarith

end BaseCaseAndSharpness

end PaperLib.ParabolicBackstepping

end
