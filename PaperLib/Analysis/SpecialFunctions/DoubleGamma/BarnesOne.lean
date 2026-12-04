module

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Barnes
public import PaperLib.Analysis.SpecialFunctions.LogBarnesG

import PaperLib.Analysis.SpecialFunctions.DoubleGamma.LogDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Specialization of the Normalized Barnes Double Gamma Function at `τ = 1`

Global identification of the normalized Barnes double gamma function `G(z; 1)` at modular parameter
`τ = 1` with the classical Barnes `G`-function `AutomorphicForm.barnesG` on `ℂ` (and `Real.barnesG`
on `ℝ`), together with equality of their normalized holomorphic logarithms on `Complex.slitPlane`.

## Main declarations

* `Complex.barnesDoubleGamma_one_eq_barnesG`: `Complex.barnesDoubleGamma 1 z =
  AutomorphicForm.barnesG z` for all `z : ℂ`.
* `Real.barnesDoubleGamma_one_eq_barnesG`: `Real.barnesDoubleGamma 1 x = Real.barnesG x` for all
  `x : ℝ`.
* `Complex.logBarnesDoubleGamma_one_eq_logBarnesG`: `Complex.logBarnesDoubleGamma 1 z =
  Complex.logBarnesG z` for all `z ∈ Complex.slitPlane`.
-/

public section

open Complex Real Filter Set Topology
open scoped Topology

namespace Complex

private theorem eq_zero_of_hasDerivAt_zero_Ioi {g : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt g 0 t) (h1 : g 1 = 0) {x : ℝ} (hx : 0 < x) : g x = 0 := by
  have hc := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd s hs).deriv) hx zero_lt_one
  rwa [h1] at hc

private theorem hasDerivAt_digamma_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.digamma (Real.polygamma 1 t) t := by
  have hnp : ∀ k : ℕ, t + (k : ℝ) ≠ 0 := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd := (Real.differentiableAt_polygamma 0 hnp).hasDerivAt
  rwa [show Real.polygamma 0 = Real.digamma from funext Real.polygamma_zero,
    ← Real.polygamma_one t] at hd

private theorem barnesDoubleGamma_one_eq_barnesG_of_pos {x : ℝ} (hx : 0 < x) :
    Real.barnesDoubleGamma 1 x = Real.barnesG x := by
  let L₁ : ℝ → ℝ := fun t ↦ Real.log (2 * Real.pi) / 2 * (t - 1) - Real.doubleGammaLog 1 t
  let L₂ : ℝ → ℝ := fun t ↦ Real.log (Real.barnesG t)
  let D₁ : ℝ → ℝ := fun t ↦ Real.log (2 * Real.pi) / 2 -
    (deriv (doubleGammaLog 1) (t : ℂ)).re -
    (Real.log (2 * Real.pi) / 2 + 1 / 2 - t + (t - 1) * Real.digamma t)
  let D₂ : ℝ → ℝ := fun t ↦ -(iteratedDeriv 2 (doubleGammaLog 1) (t : ℂ)).re -
    (-1 + Real.digamma t + (t - 1) * Real.polygamma 1 t)
  have hnp (t : ℝ) (ht : 0 < t) : ∀ m : ℕ, t ≠ -(m : ℝ) := fun m _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnp_add (t : ℝ) (ht : 0 < t) : ∀ k : ℕ, t + (k : ℝ) ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hD2_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt D₂ 0 t := by
    have htC : 0 < (t : ℂ).re := by simpa using ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ (iteratedDeriv 2 (doubleGammaLog 1) (s : ℂ)).re)
        (iteratedDeriv 3 (doubleGammaLog 1) (t : ℂ)).re t := by
      have hc := (hasDerivAt_doubleGammaLog_deriv2 zero_lt_one htC).comp_ofReal
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
      rwa [Complex.reCLM_apply, ← iteratedDeriv_three_doubleGammaLog zero_lt_one htC] at hre
    have hpoly1 : HasDerivAt (Real.polygamma 1) (Real.polygamma 2 t) t :=
      (Real.differentiableAt_polygamma 1 (hnp_add t ht)).hasDerivAt.congr_deriv
        (Real.polygamma_succ 1 t).symm
    have hd2 : HasDerivAt (fun s : ℝ ↦ -1 + Real.digamma s + (s - 1) * Real.polygamma 1 s)
        (2 * Real.polygamma 1 t + (t - 1) * Real.polygamma 2 t) t :=
      ((((hasDerivAt_digamma_of_pos ht).const_add (-1)).add
        (((hasDerivAt_id t).sub_const 1).mul hpoly1)).congr_deriv (by simp only [id_eq]; ring))
    exact (hd1.neg.sub hd2).congr_deriv
      (by linarith [neg_re_iteratedDeriv_three_doubleGammaLog_one ht])
  have hD2_one : D₂ 1 = 0 := by
    dsimp only [D₂]
    rw [Complex.ofReal_one, re_iteratedDeriv_two_doubleGammaLog_one_one, Real.digamma_one]; ring
  have hD1_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt D₁ 0 t := by
    have htC : 0 < (t : ℂ).re := by simpa using ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ (deriv (doubleGammaLog 1) (s : ℂ)).re)
        (iteratedDeriv 2 (doubleGammaLog 1) (t : ℂ)).re t := by
      have hc := (hasDerivAt_doubleGammaLog_deriv1 zero_lt_one htC).comp_ofReal
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
      rwa [Complex.reCLM_apply, ← iteratedDeriv_two_doubleGammaLog zero_lt_one htC] at hre
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (2 * Real.pi) / 2 + 1 / 2 - s +
        (s - 1) * Real.digamma s) (-1 + Real.digamma t + (t - 1) * Real.polygamma 1 t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.log (2 * Real.pi) / 2 + 1 / 2 - s) (-1) t :=
        ((hasDerivAt_const t (Real.log (2 * Real.pi) / 2 + 1 / 2)).sub
          (hasDerivAt_id t)).congr_deriv (by ring)
      exact (hlin.add (((hasDerivAt_id t).sub_const 1).mul
        (hasDerivAt_digamma_of_pos ht))).congr_deriv (by simp only [id_eq]; ring)
    exact ((hd1.const_sub (Real.log (2 * Real.pi) / 2)).sub hd2).congr_deriv
      (eq_zero_of_hasDerivAt_zero_Ioi hD2_deriv hD2_one ht)
  have hD1_one : D₁ 1 = 0 := by
    dsimp only [D₁]; rw [Complex.ofReal_one, re_deriv_doubleGammaLog_one_one]; ring
  have hL_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s : ℝ ↦ L₁ s - L₂ s) 0 t := by
    have htC : 0 < (t : ℂ).re := by simpa using ht
    have hd_dg : HasDerivAt (Real.doubleGammaLog 1) (deriv (doubleGammaLog 1) (t : ℂ)).re t := by
      have hc := (hasDerivAt_doubleGammaLog zero_lt_one htC).comp_ofReal
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
      have hfun : (⇑Complex.reCLM ∘ fun s : ℝ ↦ doubleGammaLog 1 (s : ℂ)) = Real.doubleGammaLog 1 :=
        by ext s; simp [doubleGammaLog_ofReal]
      rwa [hfun, Complex.reCLM_apply, ← deriv_doubleGammaLog zero_lt_one htC] at hre
    have hd_L1 : HasDerivAt L₁
        (Real.log (2 * Real.pi) / 2 - (deriv (doubleGammaLog 1) (t : ℂ)).re) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.log (2 * Real.pi) / 2 * (s - 1))
          (Real.log (2 * Real.pi) / 2) t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul (Real.log (2 * Real.pi) / 2)
      exact hlin.sub hd_dg
    have hd_L2 : HasDerivAt L₂
        (Real.log (2 * Real.pi) / 2 + 1 / 2 - t + (t - 1) * Real.digamma t) t := by
      have hd_g1 := Real.hasDerivAt_log_barnesG_add_one (by linarith : -1 < t)
      have hd_gam := Real.hasDerivAt_log_Gamma (hnp t ht)
      have h_eq : L₂ =ᶠ[𝓝 t]
          fun s : ℝ ↦ Real.log (Real.barnesG (s + 1)) - Real.log (Real.Gamma s) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
        dsimp only [L₂]
        rw [Real.barnesG_add_one hs.ne',
          Real.log_mul (Real.Gamma_pos_of_pos hs).ne' (Real.barnesG_pos hs).ne']; ring
      refine ((hd_g1.sub hd_gam).congr_of_eventuallyEq h_eq).congr_deriv ?_
      rw [Real.digamma_apply_add_one (hnp t ht)]; field_simp [ht.ne']; ring
    exact (hd_L1.sub hd_L2).congr_deriv (eq_zero_of_hasDerivAt_zero_Ioi hD1_deriv hD1_one ht)
  have hL_one : L₁ 1 - L₂ 1 = 0 := by
    dsimp only [L₁, L₂]
    have hdg1 : Real.doubleGammaLog 1 1 = 0 := by
      simpa [Real.doubleGammaQ_one] using Real.doubleGammaLog_half_Q 1
    rw [sub_self, mul_zero, hdg1, Real.barnesG_one, Real.log_one, sub_zero, sub_self]
  have hL_eq : L₁ x = L₂ x :=
    sub_eq_zero.mp (eq_zero_of_hasDerivAt_zero_Ioi hL_deriv hL_one hx)
  have hbdg_exp : Real.barnesDoubleGamma 1 x = Real.exp (L₁ x) := by
    apply Complex.ofReal_injective
    rw [barnesDoubleGamma_ofReal, barnesDoubleGamma_of_pos zero_lt_one,
      Real.barnesDoubleGammaConst_one, Real.barnesDoubleGammaLin_one,
      Real.barnesDoubleGammaQuad_one, Real.sqrt_one, Complex.ofReal_one,
      inv_one, inv_one, one_mul,
      doubleGamma_eq_exp_doubleGammaLog zero_lt_one (by simpa using hx),
      doubleGammaLog_ofReal, ← Complex.exp_neg, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; dsimp only [L₁]; push_cast; ring
  rw [hbdg_exp, hL_eq, Real.exp_log (Real.barnesG_pos hx)]

/-- Global identification `Complex.barnesDoubleGamma 1 z = AutomorphicForm.barnesG z` on `ℂ`. -/
theorem barnesDoubleGamma_one_eq_barnesG (z : ℂ) :
    barnesDoubleGamma 1 z = AutomorphicForm.barnesG z := by
  have hf_an : AnalyticOnNhd ℂ (barnesDoubleGamma 1) univ :=
    (differentiable_barnesDoubleGamma zero_lt_one).differentiableOn.analyticOnNhd isOpen_univ
  have hg_an : AnalyticOnNhd ℂ AutomorphicForm.barnesG univ :=
    AutomorphicForm.differentiable_barnesG.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), barnesDoubleGamma 1 w = AutomorphicForm.barnesG w := by
    have ht : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n h1 ↦ ?_⟩
      · have htR : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at htR
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp htR
      · have hre := congrArg Complex.re h1
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact ht.frequently (Frequently.of_forall fun n : ℕ ↦ by
      have hx : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
      rw [← barnesDoubleGamma_ofReal, barnesDoubleGamma_one_eq_barnesG_of_pos hx,
        Real.ofReal_barnesG])
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an isPreconnected_univ trivial hfreq trivial

/-- Identification `Complex.logBarnesDoubleGamma 1 z = Complex.logBarnesG z` on
`Complex.slitPlane`. -/
theorem logBarnesDoubleGamma_one_eq_logBarnesG {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    logBarnesDoubleGamma 1 z = logBarnesG z :=
  eqOn_logBarnesG (differentiableOn_logBarnesDoubleGamma zero_lt_one)
    (fun _ hw ↦ (exp_logBarnesDoubleGamma zero_lt_one hw).trans
      (barnesDoubleGamma_one_eq_barnesG _))
    (logBarnesDoubleGamma_one_arg 1) hz

end Complex

namespace Real

/-- Global identification `Real.barnesDoubleGamma 1 x = Real.barnesG x` on `ℝ`. -/
theorem barnesDoubleGamma_one_eq_barnesG (x : ℝ) :
    barnesDoubleGamma 1 x = Real.barnesG x := by
  rw [barnesDoubleGamma_def, Complex.barnesDoubleGamma_one_eq_barnesG, Real.barnesG_def]

end Real
