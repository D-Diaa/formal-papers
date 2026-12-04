/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedComposition.LaguerrePaleyWiener

import PaperLib.Analysis.Complex.AngularDerivative
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

/-!
# Parabolic Perturbation Compactness, Uniform Iteration, and Semigroup Scaling on `H²`

This module develops the perturbation and dynamical ingredients bridging the canonical parabolic
linear-fractional model `PaperLib.Complex.parabolicLinFrac s` (`0 < s.re`) to general parabolic
essentially linear fractional self-maps `φ` of `Metric.ball (0 : ℂ) 1` under standard Lean axioms:

1. **Parabolic Cayley step and uniformly convergent iteration**:
   `PaperLib.Complex.tendsto_cayley_sub_of_parabolic` proves
   `(1 + φ z) / (1 - φ z) - (1 + z) / (1 - z) → s` along `𝓝[ball 0 1] 1`, and
   `PaperLib.Complex.tendstoUniformlyOn_iterate_of_parabolic_elf` combines Julia's horocycle
   invariance, Denjoy–Wolff local uniform convergence, and uniform interior bounds away from `1` to
   prove global uniform iteration convergence `φ^[n] → 1` on `ball 0 1`.
2. **Hilbert–Schmidt / compact difference `C_φ - C_{parabolicLinFrac s}`**:
   `PaperLib.HardySpace.summable_norm_sq_compositionOp_sub_parabolicLinFrac` and
   `PaperLib.HardySpace.isCompactOperator_compositionOp_sub_parabolicLinFrac` combine third-order
   boundary Taylor comparison (`‖φ z - parabolicLinFrac s z‖ ≤ C * ‖z - 1‖ ^ 3`) with horodisk
   defect lower bounds (`1 - ‖φ z‖ ^ 2 ≥ c * ‖z - 1‖ ^ 2`) and the exact Szegő kernel difference
   identity to prove `∑' n, ‖(C_φ - C_{parabolicLinFrac s}) (hardyBasis n)‖ ^ 2 < ∞`, yielding
   compactness of `C_φ - C_{parabolicLinFrac s}` and coincidence of Fredholm essential spectra
   `essentialSpectrum ℂ C_φ = {e^{-s t} : t ≥ 0} ∪ {0}`
   (`PaperLib.HardySpace.essentialSpectrum_compositionOp_parabolic_elf`).
3. **Approximate-point semigroup scaling of eigenvalues**:
   `PaperLib.HardySpace.mul_exp_mem_approximatePointSpectrum_of_hasEigenvalue` proves that if `μ` is
   an eigenvalue of `C_φ`, then `μ * exp (-s * t)` belongs to `C_φ.approximatePointSpectrum` for
   every `t ≥ 0`.

## Main results

* `PaperLib.Complex.tendsto_cayley_sub_of_parabolic`,
  `PaperLib.Complex.tendstoUniformlyOn_iterate_of_parabolic_elf`
* `PaperLib.HardySpace.summable_norm_sq_compositionOp_sub_parabolicLinFrac`,
  `PaperLib.HardySpace.isCompactOperator_compositionOp_sub_parabolicLinFrac`,
  `PaperLib.HardySpace.essentialSpectrum_compositionOp_parabolic_elf`,
  `PaperLib.HardySpace.mul_exp_mem_approximatePointSpectrum_of_hasEigenvalue`

## References

* J. H. Shapiro, *Composition Operators and Classical Function Theory*, Springer, 1993,
  `doi:10.1007/978-1-4612-0887-7`.
* F. Bracci, M. D. Contreras, and S. Díaz-Madrigal, *Continuous Semigroups of Holomorphic Self-maps
  of the Unit Disc*, Springer, 2020, `doi:10.1007/978-3-030-36782-4`.
* R. K. Singh and J. S. Manhas, *Composition Operators on Function Spaces*, North-Holland, 1993,
  `doi:10.1016/s0304-0208(08)x7086-0`.
* P. S. Bourdon and J. H. Shapiro, *Cyclic phenomena for composition operators*, Memoirs of the
  American Mathematical Society (1997), `doi:10.1090/memo/0596`.
* P. S. Bourdon, *Components of linear-fractional composition operators*, J. Math. Anal. Appl.
  **279** (2003), no. 1, 228–245, `doi:10.1016/s0022-247x(03)00004-0`.
* J. Moorhouse, *Compact differences of composition operators*, J. Funct. Anal. **219** (2005),
  no. 1, 70–92, `doi:10.1016/j.jfa.2004.01.012`.
* P. S. Bourdon, *J. Operator Theory* **67** (2012), 537–560.
-/

public section

noncomputable section

open _root_.Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Complex

/-! ### 1. Parabolic Cayley Asymptotics and Global Uniform Iteration on `ball 0 1` -/

section ParabolicIteration

private lemma tendsto_real_ball_one :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[ball (0 : ℂ) 1] 1) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (_root_.Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
         rw [mem_ball_zero_iff, _root_.Complex.norm_real, Real.norm_of_nonneg hr0.le]
         exact hr1⟩

private lemma real_mem_ball_inter_eventually {z : ℂ} {δ : ℝ}
    (hz : z ∈ ball (0 : ℂ) 1 ∩ ball (1 : ℂ) δ) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) ∈ ball (0 : ℂ) 1 ∩ ball (1 : ℂ) δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (dist_nonneg (x := z) (y := 1)) hz.2
  filter_upwards [Ioo_mem_nhdsLT (max_lt one_pos (by linarith : 1 - δ < 1))] with r ⟨hr_lo, hr_hi⟩
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left 0 (1 - δ)) hr_lo
  have hr_gap : 1 - r < δ := by linarith [le_max_right (0 : ℝ) (1 - δ)]
  refine ⟨by
    rw [mem_ball_zero_iff, _root_.Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_hi,
    by rw [mem_ball, dist_eq_norm, show (r : ℂ) - 1 = -((1 - r : ℝ) : ℂ) by push_cast; ring,
         norm_neg, _root_.Complex.norm_real, Real.norm_of_nonneg (by linarith)]
       exact hr_gap⟩

private lemma norm_sub_linear_ball_le {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < δ → ‖φ z - z‖ ≤ ε * ‖z - 1‖ := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hderiv (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const |>.mem_nhds
      (show ‖(1 : ℂ) - 1‖ < ε by simpa using hε)))
  refine ⟨δ, hδ, fun z hz_ball hz_dist ↦ ?_⟩
  set S : Set ℂ := ball (0 : ℂ) 1 ∩ ball (1 : ℂ) δ
  have hzS : z ∈ S := ⟨hz_ball, by rwa [mem_ball, dist_eq_norm]⟩
  have hS_conv : Convex ℝ S := (convex_ball 0 1).inter (convex_ball 1 δ)
  let g : ℂ → ℂ := fun w ↦ φ w - w
  have hg_deriv : ∀ w ∈ S, HasDerivWithinAt g (deriv φ w - 1) S w := fun w hw ↦
    (((hφ.differentiableAt (isOpen_ball.mem_nhds hw.1)).hasDerivAt).fun_sub
      (hasDerivAt_id' w)).hasDerivWithinAt
  have hg_bound : ∀ w ∈ S, ‖deriv φ w - 1‖ ≤ ε := fun w hw ↦ (hsub ⟨hw.2, hw.1⟩).le
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have hga : Tendsto (fun r : ℝ ↦ g (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    simpa [g] using (hfix.comp tendsto_real_ball_one).sub
      ((_root_.Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
  have hza : Tendsto (fun r : ℝ ↦ z - (r : ℂ)) (𝓝[<] 1) (𝓝 (z - 1)) :=
    tendsto_const_nhds.sub
      ((_root_.Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
  exact le_of_tendsto_of_tendsto
    (by simpa [sub_zero] using (tendsto_const_nhds (x := g z) |>.sub hga).norm)
    (hza.norm.const_mul ε)
    ((real_mem_ball_inter_eventually hzS).mono fun r hr ↦
      hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) hg_deriv hg_bound hr hzS)

private lemma tendsto_one_sub_div_one_sub {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1)) :
    Tendsto (fun z : ℂ ↦ (1 - φ z) / (1 - z)) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hlin⟩ := norm_sub_linear_ball_le hφ hfix hderiv (half_pos hε)
  refine ⟨δ, hδ, fun z hz_ball hz_dist ↦ ?_⟩
  rw [dist_eq_norm] at hz_dist ⊢
  have h1z : 1 - z ≠ 0 := fun h0 ↦
    (mem_ball_zero_iff.mp hz_ball).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have hnorm_pos : 0 < ‖z - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ h1z (by rw [h, sub_self]))
  rw [show (1 - φ z) / (1 - z) - 1 = -(φ z - z) / (1 - z) by field_simp [h1z]; ring,
    norm_div, norm_neg, norm_sub_rev (1 : ℂ) z]
  exact ((div_le_iff₀ hnorm_pos).mpr (hlin z hz_ball hz_dist)).trans_lt (half_lt_self hε)

private lemma norm_sub_quad_ball_le {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < δ →
      ‖φ z - z - (s / 2) * (z - 1) ^ 2‖ ≤ ε * ‖z - 1‖ ^ 2 := by
  have hs_dd : Tendsto (deriv (deriv φ)) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s) := by
    rwa [show iteratedDeriv 2 φ = iteratedDeriv (1 + 1) φ from rfl,
      iteratedDeriv_succ, iteratedDeriv_one] at hs_lim
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hs_dd (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const |>.mem_nhds
      (show ‖s - s‖ < ε by simpa using hε)))
  refine ⟨δ, hδ, fun z hz_ball hz_dist ↦ ?_⟩
  set S : Set ℂ := ball (0 : ℂ) 1 ∩ ball (1 : ℂ) δ
  have hzS : z ∈ S := ⟨hz_ball, by rwa [mem_ball, dist_eq_norm]⟩
  have hS_conv : Convex ℝ S := (convex_ball 0 1).inter (convex_ball 1 δ)
  let ψ : ℂ → ℂ := fun w ↦ φ w - w - (s / 2) * (w - 1) ^ 2
  let ψ' : ℂ → ℂ := fun w ↦ deriv φ w - 1 - s * (w - 1)
  have hψ_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt ψ (ψ' w) w := fun w hw ↦ by
    convert (((hφ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).fun_sub
      (hasDerivAt_id' w)).fun_sub
      ((((hasDerivAt_id' w).sub_const 1).fun_pow 2).const_mul (s / 2)) using 1
    push_cast; ring
  have hψ'_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt ψ' (deriv (deriv φ) w - s) w := fun w hw ↦ by
    convert ((((hφ.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt).fun_sub
      (hasDerivAt_const w (1 : ℂ))).fun_sub
      (((hasDerivAt_id' w).sub_const 1).const_mul s) using 1
    ring
  have hψ'_lip : ∀ a ∈ S, ∀ u ∈ S, ‖ψ' u - ψ' a‖ ≤ ε * ‖u - a‖ := fun a ha u hu ↦
    hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (s := S)
      (fun w hw ↦ (hψ'_deriv w hw.1).hasDerivWithinAt)
      (fun w hw ↦ (hsub ⟨hw.2, hw.1⟩).le) ha hu
  have hseg : ∀ a ∈ S, ∀ b ∈ S, ‖ψ b - ψ a - ψ' a * (b - a)‖ ≤ ε * ‖b - a‖ ^ 2 := by
    intro a ha b hb
    have hseg_sub : segment ℝ a b ⊆ S := hS_conv.segment_subset ha hb
    have hseg_cl : segment ℝ a b ⊆ closedBall a ‖b - a‖ :=
      (convex_closedBall a ‖b - a‖).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by simp [dist_eq_norm])
    have hmv := (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f := fun u ↦ ψ u - ψ' a * (u - a)) (f' := fun u ↦ ψ' u - ψ' a)
      (fun u hu ↦ by
        have hd_lin := ((hasDerivAt_id' u).sub_const a).const_mul (ψ' a)
        rw [mul_one] at hd_lin
        exact ((hψ_deriv u (hseg_sub hu).1).fun_sub hd_lin).hasDerivWithinAt)
      (fun u hu ↦ (hψ'_lip a ha u (hseg_sub hu)).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hseg_cl hu) hε.le))
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    simpa [sub_sub, add_comm, add_left_comm, sq, mul_assoc] using hmv
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have hr_cast : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (_root_.Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hψa : Tendsto (fun r : ℝ ↦ ψ (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    simpa [ψ] using ((hfix.comp tendsto_real_ball_one).sub hr_cast).sub
      (((hr_cast.sub_const 1).pow 2).const_mul (s / 2))
  have hψ'a : Tendsto (fun r : ℝ ↦ ψ' (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    simpa [ψ'] using
      ((hderiv.comp tendsto_real_ball_one).sub (tendsto_const_nhds (x := (1 : ℂ)))).sub
        ((hr_cast.sub_const 1).const_mul s)
  have hza : Tendsto (fun r : ℝ ↦ z - (r : ℂ)) (𝓝[<] 1) (𝓝 (z - 1)) :=
    tendsto_const_nhds.sub hr_cast
  exact le_of_tendsto_of_tendsto
    (by simpa using ((tendsto_const_nhds (x := ψ z) |>.sub hψa).sub (hψ'a.mul hza)).norm)
    ((hza.norm.pow 2).const_mul ε)
    ((real_mem_ball_inter_eventually hzS).mono fun r hr ↦ hseg (r : ℂ) hr z hzS)

/-- **Parabolic Cayley translation limit**: if `φ` maps `ball 0 1` holomorphically into `ball 0 1`
with interior limits `φ z → 1`, `deriv φ z → 1`, and `iteratedDeriv 2 φ z → s` along
`𝓝[ball 0 1] 1`, then `(1 + φ z) / (1 - φ z) - (1 + z) / (1 - z) → s` along `𝓝[ball 0 1] 1`. -/
theorem tendsto_cayley_sub_of_parabolic {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s)) :
    Tendsto (fun z : ℂ ↦ (1 + φ z) / (1 - φ z) - (1 + z) / (1 - z))
      (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s) := by
  have hnum : Tendsto (fun z : ℂ ↦ 2 * (φ z - z) / (1 - z) ^ 2)
      (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hq⟩ := norm_sub_quad_ball_le hφ hfix hderiv hs_lim (by positivity : 0 < ε / 4)
    refine ⟨δ, hδ, fun z hz_ball hz_dist ↦ ?_⟩
    rw [dist_eq_norm] at hz_dist ⊢
    have h1z : 1 - z ≠ 0 := fun h0 ↦
      (mem_ball_zero_iff.mp hz_ball).ne (by rw [← sub_eq_zero.mp h0, norm_one])
    have hz1 : z - 1 ≠ 0 := fun h0 ↦ h1z (by linear_combination -h0)
    have hpos : 0 < ‖z - 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz1)
    rw [show 2 * (φ z - z) / (1 - z) ^ 2 - s =
        2 * (φ z - z - (s / 2) * (z - 1) ^ 2) / (z - 1) ^ 2 by field_simp [h1z, hz1]; ring,
      norm_div, norm_mul, _root_.Complex.norm_ofNat, norm_pow]
    have hle := hq z hz_ball hz_dist
    rw [div_lt_iff₀ hpos]
    nlinarith
  have hden := tendsto_one_sub_div_one_sub hφ hfix hderiv
  have hdiv : Tendsto (fun z : ℂ ↦ (2 * (φ z - z) / (1 - z) ^ 2) / ((1 - φ z) / (1 - z)))
      (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s) := by
    simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h1z : 1 - z ≠ 0 := fun h0 ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have h1φ : 1 - φ z ≠ 0 := fun h0 ↦
    (mem_ball_zero_iff.mp (hmaps hz)).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  field_simp [h1z, h1φ]
  ring

private lemma cayley_re_eq_of_mem_ball {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  have h1u : 1 - u ≠ 0 := fun h0 ↦
    (mem_ball_zero_iff.mp hu).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  rw [_root_.Complex.div_re, _root_.Complex.normSq_eq_norm_sq]
  simp only [_root_.Complex.add_re, _root_.Complex.one_re, _root_.Complex.sub_re,
    _root_.Complex.add_im, _root_.Complex.one_im, zero_add, _root_.Complex.sub_im, zero_sub,
    _root_.Complex.sq_norm, _root_.Complex.normSq_apply]
  field_simp [(sq_pos_of_pos (norm_pos_iff.mpr h1u)).ne']
  ring

private lemma cayley_re_mono_of_parabolic {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1)) :
    HasAngularDerivAt φ 1 1 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ((1 + z) / (1 - z)).re ≤ ((1 + φ z) / (1 - φ z)).re := by
  have hslope := tendsto_one_sub_div_one_sub hφ hfix hderiv
  have hang : HasAngularDerivAt φ 1 1 1 :=
    hasAngularDerivAt_iff.mpr
      ⟨norm_one, norm_one, hasNontangentialLimit_iff.mpr fun M _ ↦
        hslope.mono_left (nhdsWithin_mono 1 (stolzRegion_subset_ball 1 M))⟩
  refine ⟨hang, fun z hz ↦ ?_⟩
  have hjulia := julia_lemma_of_hasAngularDerivAt hφ hmaps hang z hz
  rw [norm_one, one_mul] at hjulia
  have h1z_pos : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, norm_one]))
  have h1φ_pos : 0 < ‖1 - φ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    (mem_ball_zero_iff.mp (hmaps hz)).ne (by rw [← sub_eq_zero.mp h0, norm_one]))
  have hz_def : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hφ_def : 0 < 1 - ‖φ z‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.mp (hmaps hz), norm_nonneg (φ z)]
  rw [cayley_re_eq_of_mem_ball hz, cayley_re_eq_of_mem_ball (hmaps hz),
    div_le_div_iff₀ h1z_pos h1φ_pos]
  rw [div_le_div_iff₀ hφ_def hz_def] at hjulia
  linarith

/-- **Uniformly convergent iteration for parabolic essentially linear fractional self-maps**: every
essentially linear fractional self-map `φ` of `Metric.ball (0 : ℂ) 1` satisfying `φ z → 1`,
`deriv φ z → 1`, and `iteratedDeriv 2 φ z → s` (`0 < s.re`) along `𝓝[ball 0 1] 1` has iterates
`φ^[n]` converging uniformly to `1` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_iterate_of_parabolic_elf {φ : ℂ → ℂ}
    (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) :
    TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ (1 : ℂ)) atTop (ball 0 1) := by
  have hnot_ell : ¬ IsEllipticAut φ := by
    intro he
    obtain ⟨_, hbij, _⟩ := isEllipticAut_iff.mp he
    obtain ⟨U, hU, hU_maps⟩ := hφ.exists_isInternallyTangentSubdisk_one hfix
    exact hU.ssubset_ball.not_subset fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
      exact hU_maps hz
  obtain ⟨hang, hhoro_mono⟩ := cayley_re_mono_of_parabolic hφ.differentiableOn hφ.mapsTo hfix hderiv
  obtain ⟨w₀, ⟨hw₀_cl, hloc, _, _⟩, _⟩ := denjoy_wolff hφ.differentiableOn hφ.mapsTo hnot_ell
  have hw₀_one : w₀ = 1 :=
    eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt hφ.differentiableOn hφ.mapsTo
      hw₀_cl hloc le_rfl (by simpa using hang)
  subst hw₀_one
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcay_re : Tendsto (fun z : ℂ ↦ ((1 + φ z) / (1 - φ z)).re - ((1 + z) / (1 - z)).re)
      (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s.re) := by
    simpa only [Function.comp_def, _root_.Complex.sub_re] using
      (_root_.Complex.continuous_re.tendsto s).comp
        (tendsto_cayley_sub_of_parabolic hφ.differentiableOn hφ.mapsTo hfix hderiv hs_lim)
  obtain ⟨δ₀, hδ₀, hstep⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcay_re (isOpen_lt continuous_const continuous_id |>.mem_nhds (half_lt_self hs_re)))
  set ε₁ : ℝ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  set M : ℝ := 4 / ε₁ ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  have hhoro_dist : ∀ u ∈ ball (0 : ℂ) 1, M ≤ ((1 + u) / (1 - u)).re → dist 1 u < ε := by
    intro u hu hMu
    rw [cayley_re_eq_of_mem_ball hu] at hMu
    have h1u_pos : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      (mem_ball_zero_iff.mp hu).ne (by rw [← sub_eq_zero.mp h0, norm_one]))
    have hmul : M * ‖1 - u‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 := (le_div_iff₀ h1u_pos).mp hMu
    have hle1 : M * ‖1 - u‖ ^ 2 ≤ 1 := hmul.trans (by nlinarith [norm_nonneg u])
    have hsq_lt : ‖1 - u‖ ^ 2 < ε₁ ^ 2 := by
      by_contra! hge
      have h1 : M * ε₁ ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hge hM_pos.le).trans hle1
      have h2 : M * ε₁ ^ 2 = 4 + ε₁ ^ 2 := by
        dsimp only [M]
        field_simp [(sq_pos_of_pos hε₁).ne']
      linarith [sq_nonneg ε₁]
    have hlt_ε₁ : ‖1 - u‖ < ε₁ := lt_of_pow_lt_pow_left₀ 2 hε₁.le hsq_lt
    rw [dist_eq_norm]
    exact hlt_ε₁.trans_le (min_le_left _ _)
  have hhoro_iter : ∀ (m : ℕ), ∀ u ∈ ball (0 : ℂ) 1,
      ((1 + u) / (1 - u)).re ≤ ((1 + φ^[m] u) / (1 - φ^[m] u)).re := fun m ↦ by
    induction m with
    | zero => intro u _; simp
    | succ m ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact (ih u hu).trans (hhoro_mono (φ^[m] u) (hφ.mapsTo.iterate m hu))
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (M / (s.re / 2))
  have hK₁_mul : M ≤ (K₁ : ℝ) * (s.re / 2) := (div_le_iff₀ (half_pos hs_re)).mp hK₁
  obtain ⟨R, hR1, _, hR_bd⟩ := exists_norm_le_lt_one_of_dist_ge hφ hfix hδ₀
  have hR_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR1
  have hR_unif : TendstoUniformlyOn (fun n w ↦ φ^[n] w) (fun _ ↦ (1 : ℂ))
      atTop (closedBall (0 : ℂ) R) :=
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball |>.mp hloc
      (closedBall (0 : ℂ) R) hR_sub (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hR_unif ε hε)
  refine eventually_atTop.mpr ⟨K₁ + K₂, fun n hn z hz ↦ ?_⟩
  by_cases hex : ∃ j < K₁, δ₀ ≤ ‖φ^[j] z - 1‖
  · obtain ⟨j, hj_lt, hj_ge⟩ := hex
    have hw_mem : φ^[j + 1] z ∈ closedBall (0 : ℂ) R := by
      rw [Function.iterate_succ_apply']
      exact mem_closedBall_zero_iff.mpr (hR_bd (φ^[j] z) (hφ.mapsTo.iterate j hz) hj_ge)
    have hm_ge : K₂ ≤ n - (j + 1) := by omega
    have hsplit : φ^[n] z = φ^[n - (j + 1)] (φ^[j + 1] z) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    exact hK₂ (n - (j + 1)) hm_ge (φ^[j + 1] z) hw_mem
  · push Not at hex
    have hacc : ∀ r ≤ K₁, (r : ℝ) * (s.re / 2) ≤ ((1 + φ^[r] z) / (1 - φ^[r] z)).re := by
      intro r hr
      induction r with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, Function.iterate_zero, id_eq]
        rw [cayley_re_eq_of_mem_ball hz]
        exact div_nonneg (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) (sq_nonneg _)
      | succ r ih =>
        have hr_lt : r < K₁ := Nat.lt_of_succ_le hr
        have hprev := ih hr_lt.le
        have hstep_r : s.re / 2 < ((1 + φ (φ^[r] z)) / (1 - φ (φ^[r] z))).re -
            ((1 + φ^[r] z) / (1 - φ^[r] z)).re :=
          hstep ⟨by rw [mem_ball, dist_eq_norm]; exact hex r hr_lt, hφ.mapsTo.iterate r hz⟩
        rw [Function.iterate_succ_apply', Nat.cast_succ]
        linarith
    have hM_K₁ : M ≤ ((1 + φ^[K₁] z) / (1 - φ^[K₁] z)).re := hK₁_mul.trans (hacc K₁ le_rfl)
    have hM_n : M ≤ ((1 + φ^[n] z) / (1 - φ^[n] z)).re := by
      have hsplit : φ^[n] z = φ^[n - K₁] (φ^[K₁] z) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [hsplit]
      exact hM_K₁.trans (hhoro_iter (n - K₁) (φ^[K₁] z) (hφ.mapsTo.iterate K₁ hz))
    exact hhoro_dist (φ^[n] z) (hφ.mapsTo.iterate n hz) hM_n

end ParabolicIteration

end PaperLib.Complex

namespace PaperLib.HardySpace

open _root_.Complex _root_.TauCeti _root_.TauCeti.HardySpace

/-! ### 2. Hilbert–Schmidt Difference `C_φ - C_{parabolicLinFrac s}` and Essential Spectrum -/

section CompactPerturbation

private lemma isCompactOperator_of_summable_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H) (D : H →L[ℂ] H)
    (hsum : Summable fun n : ℕ ↦ ‖D (b n)‖ ^ 2) :
    IsCompactOperator D := by
  have hcomp_fin : ∀ n : ℕ, IsCompactOperator (D.comp (b.finiteProjection n)) := fun n ↦ by
    rw [← b.finiteInclusion_comp_coordinateCutoff n, ← ContinuousLinearMap.comp_assoc]
    exact ((isCompactOperator_of_locallyCompactSpace_rng
      (b.finiteInclusion n).toContinuousLinearMap).clm_comp D).comp_clm (b.coordinateCutoff n)
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ ↦ D.comp (b.finiteProjection n)) ?_ (Eventually.of_forall hcomp_fin)
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2) atTop (𝓝 0) := by
    have hshift : ∀ M : ℕ, ∑' k : ℕ, ‖D (b (k + M))‖ ^ 2 =
        (∑' i : ℕ, ‖D (b i)‖ ^ 2) - ∑ i ∈ Finset.range M, ‖D (b i)‖ ^ 2 := fun M ↦ by
      linarith [hsum.sum_add_tsum_nat_add M]
    have hbase : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖D (b (k + M))‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hshift]
      have hsub_t :=
        (tendsto_const_nhds (x := ∑' i : ℕ, ‖D (b i)‖ ^ 2)).sub hsum.hasSum.tendsto_sum_nat
      rwa [sub_self] at hsub_t
    exact hbase.comp (tendsto_add_atTop_nat 1)
  have hsqrt_lim : Tendsto (fun N : ℕ ↦ √(∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htail_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hsqrt_lim
  rw [norm_sub_rev]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  set g : H := x - b.finiteProjection N x
  have hDg_eq : (D - D.comp (b.finiteProjection N)) x = D g := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub]
  rw [hDg_eq]
  have hg_repr : ∀ i : ℕ, b.repr g i = if i < N + 1 then 0 else b.repr x i := fun i ↦ by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, b.repr_finiteProjection]; split_ifs <;> simp
  let tseq : ℕ → ℝ := fun i ↦ if i < N + 1 then 0 else ‖D (b i)‖
  have ht_sq_sum : Summable fun i : ℕ ↦ tseq i ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by dsimp [tseq]; split_ifs; · simp
                  exact le_rfl) hsum
  have ht_tsum : ∑' i : ℕ, tseq i ^ 2 = ∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2 := by
    rw [← ht_sq_sum.sum_add_tsum_nat_add (N + 1),
      Finset.sum_eq_zero fun i hi ↦ by
        rw [show tseq i = 0 from ite_eq_left (Finset.mem_range.mp hi), zero_pow two_ne_zero],
      zero_add]
    refine tsum_congr fun k ↦ ?_
    dsimp only [tseq]
    rw [ite_eq_right (by omega)]
  let uLp : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ ‖b.repr x i‖,
    memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (b.repr x)).summable (by norm_num))⟩
  let vLp : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨tseq,
    memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using ht_sq_sum)⟩
  have hu_norm : ‖uLp‖ = ‖x‖ := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) uLp
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr x)
    simp only [uLp, ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      norm_norm] at h1 h2
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (h1.trans h2.symm)
  have hv_norm : ‖vLp‖ = √(∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2) := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) vLp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h1
    rw [ht_tsum] at h1
    rw [← h1, Real.sqrt_sq (norm_nonneg vLp)]
  have hmul_sum : Summable fun i : ℕ ↦ ‖b.repr x i‖ * tseq i := by
    simpa [uLp, vLp, mul_comm] using lp.summable_inner (𝕜 := ℝ) vLp uLp
  have hterm_le : ∀ i : ℕ, ‖b.repr g i • D (b i)‖ ≤ ‖b.repr x i‖ * tseq i := fun i ↦ by
    rw [norm_smul, hg_repr i]
    dsimp [tseq]
    split_ifs <;> simp
  have hDg_sum : HasSum (fun i : ℕ ↦ b.repr g i • D (b i)) (D g) := by
    simpa only [Function.comp_def, map_smul] using (b.hasSum_repr g).map D D.continuous
  have hDg_norm : ‖D g‖ ≤ ∑' i : ℕ, ‖b.repr x i‖ * tseq i := by
    rw [← hDg_sum.tsum_eq]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      hmul_sum)).trans ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
        hmul_sum).tsum_le_tsum hterm_le hmul_sum)
  have hinner_eq : ∑' i : ℕ, ‖b.repr x i‖ * tseq i = ⟪vLp, uLp⟫_ℝ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun i ↦ ?_
    change ‖b.repr x i‖ * tseq i = ⟪tseq i, ‖b.repr x i‖⟫_ℝ
    simp [RCLike.inner_apply]
  calc ‖D g‖ ≤ ⟪vLp, uLp⟫_ℝ := hDg_norm.trans_eq hinner_eq
    _ ≤ ‖⟪vLp, uLp⟫_ℝ‖ := le_abs_self _
    _ ≤ ‖vLp‖ * ‖uLp‖ := norm_inner_le_norm vLp uLp
    _ = √(∑' k : ℕ, ‖D (b (k + (N + 1)))‖ ^ 2) * ‖x‖ := by rw [hv_norm, hu_norm]

private lemma norm_sub_parabolicLinFrac_cubic_le {φ : ℂ → ℂ}
    (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) :
    ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < δ →
      ‖φ z - PaperLib.Complex.parabolicLinFrac s z‖ ≤ C * ‖z - 1‖ ^ 3 := by
  set ψ := PaperLib.Complex.parabolicLinFrac s
  have hψ_elf := PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re
  have hup3 : PaperLib.Complex.HasContinuousDerivUpTo 3 1 φ :=
    hφ.hasContinuousDerivUpTo_three_one hfix
  obtain ⟨L₃, hL₃⟩ := (PaperLib.Complex.hasContinuousIteratedDerivExt_iff_exists_tendsto
    hφ.differentiableOn (by simp)).mp
    (PaperLib.Complex.hasContinuousDerivUpTo_iff.mp hup3 3 le_rfl)
  obtain ⟨δ₁, hδ₁, hφ3_bd⟩ := Metric.mem_nhdsWithin_iff.mp
    (hL₃ (isOpen_lt continuous_norm continuous_const |>.mem_nhds (lt_add_one ‖L₃‖)))
  have hc_ψ : ContDiffAt ℂ (3 : ℕ) ψ 1 := by
    have hfun : ψ = fun z ↦ (s + (2 - s) * z) / ((s + 2) - s * z) :=
      funext (PaperLib.Complex.parabolicLinFrac_def s)
    rw [hfun]
    exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (by rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero)
  have hup3_ψ := PaperLib.Complex.hasContinuousDerivUpTo_iff.mp
    (PaperLib.Complex.HasContinuousDerivUpTo.of_contDiffAt hψ_elf.differentiableOn hc_ψ)
  have h1_cl : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; simp
  have hψ3_lim := (hup3_ψ 3 le_rfl).tendsto_boundaryIteratedDeriv h1_cl
  obtain ⟨δ₂, hδ₂, hψ3_bd⟩ := Metric.mem_nhdsWithin_iff.mp
    (hψ3_lim (isOpen_lt continuous_norm continuous_const |>.mem_nhds
      (lt_add_one ‖PaperLib.Complex.boundaryIteratedDeriv 3 ψ 1‖)))
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set C : ℝ := (‖L₃‖ + 1) + (‖PaperLib.Complex.boundaryIteratedDeriv 3 ψ 1‖ + 1)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨δ, hδ, C, hC0, fun z hz_ball hz_dist ↦ ?_⟩
  set S : Set ℂ := ball (0 : ℂ) 1 ∩ ball (1 : ℂ) δ
  have hzS : z ∈ S := ⟨hz_ball, by rwa [mem_ball, dist_eq_norm]⟩
  have hS_conv : Convex ℝ S := (convex_ball 0 1).inter (convex_ball 1 δ)
  let d₀ : ℂ → ℂ := fun w ↦ φ w - ψ w
  let d₁ : ℂ → ℂ := fun w ↦ deriv φ w - deriv ψ w
  let d₂ : ℂ → ℂ := fun w ↦ deriv (deriv φ) w - deriv (deriv ψ) w
  let d₃ : ℂ → ℂ := fun w ↦ iteratedDeriv 3 φ w - iteratedDeriv 3 ψ w
  have hd₀ : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt d₀ (d₁ w) w := fun w hw ↦
    ((hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).fun_sub
      ((hψ_elf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
  have hd₁ : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt d₁ (d₂ w) w := fun w hw ↦
    (((hφ.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt).fun_sub
      (((hψ_elf.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hw)).hasDerivAt)
  have hd₂ : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt d₂ (d₃ w) w := fun w hw ↦ by
    have hi3_φ : deriv (deriv (deriv φ)) w = iteratedDeriv 3 φ w := by
      rw [show iteratedDeriv 3 φ = iteratedDeriv (2 + 1) φ from rfl, iteratedDeriv_succ,
        show iteratedDeriv 2 φ = iteratedDeriv (1 + 1) φ from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hi3_ψ : deriv (deriv (deriv ψ)) w = iteratedDeriv 3 ψ w := by
      rw [show iteratedDeriv 3 ψ = iteratedDeriv (2 + 1) ψ from rfl, iteratedDeriv_succ,
        show iteratedDeriv 2 ψ = iteratedDeriv (1 + 1) ψ from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    convert ((((hφ.differentiableOn.deriv isOpen_ball).deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt).fun_sub
      ((((hψ_elf.differentiableOn.deriv isOpen_ball).deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hw)).hasDerivAt) using 1
    rw [hi3_φ, hi3_ψ]
  have hd₃_bd : ∀ w ∈ S, ‖d₃ w‖ ≤ C := fun w hw ↦ by
    have hb₁ : w ∈ ball (1 : ℂ) δ₁ ∩ ball (0 : ℂ) 1 :=
      ⟨ball_subset_ball (min_le_left _ _) hw.2, hw.1⟩
    have hb₂ : w ∈ ball (1 : ℂ) δ₂ ∩ ball (0 : ℂ) 1 :=
      ⟨ball_subset_ball (min_le_right _ _) hw.2, hw.1⟩
    exact (norm_sub_le _ _).trans (add_le_add (hφ3_bd hb₁).le (hψ3_bd hb₂).le)
  have hlip₂ : ∀ a ∈ S, ∀ u ∈ S, ‖d₂ u - d₂ a‖ ≤ C * ‖u - a‖ := fun a ha u hu ↦
    hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (s := S)
      (fun w hw ↦ (hd₂ w hw.1).hasDerivWithinAt) hd₃_bd ha hu
  have hlip₁ : ∀ a ∈ S, ∀ v ∈ S, ‖d₁ v - d₁ a - d₂ a * (v - a)‖ ≤ C * ‖v - a‖ ^ 2 := by
    intro a ha v hv
    have hseg_sub : segment ℝ a v ⊆ S := hS_conv.segment_subset ha hv
    have hseg_cl : segment ℝ a v ⊆ closedBall a ‖v - a‖ :=
      (convex_closedBall a ‖v - a‖).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by simp [dist_eq_norm])
    have hmv := (convex_segment a v).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f := fun u ↦ d₁ u - d₂ a * (u - a)) (f' := fun u ↦ d₂ u - d₂ a)
      (fun u hu ↦ by
        have hd_lin := ((hasDerivAt_id' u).sub_const a).const_mul (d₂ a)
        rw [mul_one] at hd_lin
        exact ((hd₁ u (hseg_sub hu).1).fun_sub hd_lin).hasDerivWithinAt)
      (fun u hu ↦ (hlip₂ a ha u (hseg_sub hu)).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hseg_cl hu) hC0))
      (left_mem_segment ℝ a v) (right_mem_segment ℝ a v)
    simpa [sub_sub, add_comm, add_left_comm, sq, mul_assoc] using hmv
  have hlip₀ : ∀ a ∈ S, ∀ b ∈ S,
      ‖d₀ b - d₀ a - d₁ a * (b - a) - (d₂ a / 2) * (b - a) ^ 2‖ ≤ C * ‖b - a‖ ^ 3 := by
    intro a ha b hb
    have hseg_sub : segment ℝ a b ⊆ S := hS_conv.segment_subset ha hb
    have hseg_cl : segment ℝ a b ⊆ closedBall a ‖b - a‖ :=
      (convex_closedBall a ‖b - a‖).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by simp [dist_eq_norm])
    have hmv := (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f := fun v ↦ d₀ v - d₁ a * (v - a) - (d₂ a / 2) * (v - a) ^ 2)
      (f' := fun v ↦ d₁ v - d₁ a - d₂ a * (v - a))
      (fun v hv ↦ by
        have hd_q : HasDerivAt (fun v ↦ d₁ a * (v - a) + (d₂ a / 2) * (v - a) ^ 2)
            (d₁ a + d₂ a * (v - a)) v := by
          convert (((hasDerivAt_id' v).sub_const a).const_mul (d₁ a)).fun_add
            ((((hasDerivAt_id' v).sub_const a).fun_pow 2).const_mul (d₂ a / 2)) using 1
          push_cast; ring
        convert ((hd₀ v (hseg_sub hv).1).fun_sub hd_q).hasDerivWithinAt using 1
        · ext u; ring
        · ring)
      (fun v hv ↦ (hlip₁ a ha v (hseg_sub hv)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hseg_cl hv) 2) hC0))
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    refine (le_of_eq ?_).trans (hmv.trans_eq ?_)
    · congr 1; ring
    · ring
  have hψ0_lim : Tendsto ψ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have ht := (hup3_ψ 0 (by omega)).tendsto_boundaryIteratedDeriv h1_cl
    rwa [iteratedDeriv_zero, PaperLib.Complex.boundaryIteratedDeriv_zero_of_contDiffAt hc_ψ h1_cl,
      show ψ 1 = 1 from PaperLib.Complex.parabolicLinFrac_one s] at ht
  have hψ1_lim : Tendsto (deriv ψ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have ht := (hup3_ψ 1 (by omega)).tendsto_boundaryIteratedDeriv h1_cl
    rwa [iteratedDeriv_one,
      PaperLib.Complex.boundaryIteratedDeriv_one_of_contDiffAt hc_ψ h1_cl (by omega),
      PaperLib.Complex.deriv_parabolicLinFrac_one] at ht
  have hψ2_lim : Tendsto (deriv (deriv ψ)) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s) := by
    have ht := (hup3_ψ 2 (by omega)).tendsto_boundaryIteratedDeriv h1_cl
    rwa [show iteratedDeriv 2 ψ = iteratedDeriv (1 + 1) ψ from rfl, iteratedDeriv_succ,
      iteratedDeriv_one,
      PaperLib.Complex.boundaryIteratedDeriv_eq_of_contDiffAt hc_ψ h1_cl (by omega : 2 ≤ 3),
      PaperLib.Complex.iteratedDeriv_two_parabolicLinFrac_one] at ht
  have hφ2_lim : Tendsto (deriv (deriv φ)) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s) := by
    rwa [show iteratedDeriv 2 φ = iteratedDeriv (1 + 1) φ from rfl, iteratedDeriv_succ,
      iteratedDeriv_one] at hs_lim
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have hr_cast : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (_root_.Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hd₀_r : Tendsto (fun r : ℝ ↦ d₀ (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    simpa [d₀] using (hfix.comp PaperLib.Complex.tendsto_real_ball_one).sub
      (hψ0_lim.comp PaperLib.Complex.tendsto_real_ball_one)
  have hd₁_r : Tendsto (fun r : ℝ ↦ d₁ (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    simpa [d₁] using (hderiv.comp PaperLib.Complex.tendsto_real_ball_one).sub
      (hψ1_lim.comp PaperLib.Complex.tendsto_real_ball_one)
  have hd₂_r : Tendsto (fun r : ℝ ↦ d₂ (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    simpa [d₂] using (hφ2_lim.comp PaperLib.Complex.tendsto_real_ball_one).sub
      (hψ2_lim.comp PaperLib.Complex.tendsto_real_ball_one)
  have hzr : Tendsto (fun r : ℝ ↦ z - (r : ℂ)) (𝓝[<] 1) (𝓝 (z - 1)) :=
    tendsto_const_nhds.sub hr_cast
  exact le_of_tendsto_of_tendsto
    (by simpa using (((tendsto_const_nhds (x := d₀ z) |>.sub hd₀_r).sub
      (hd₁_r.mul hzr)).sub ((hd₂_r.div_const 2).mul (hzr.pow 2))).norm)
    ((hzr.norm.pow 3).const_mul C)
    ((PaperLib.Complex.real_mem_ball_inter_eventually hzS).mono fun r hr ↦ hlip₀ (r : ℂ) hr z hzS)

private lemma exists_horodisk_defect_lower_bound {φ : ℂ → ℂ}
    (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1)) :
    ∃ δ > 0, ∃ c > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < δ →
      c * ‖z - 1‖ ^ 2 ≤ 1 - ‖φ z‖ ^ 2 := by
  obtain ⟨U, hU, hU_maps⟩ := hφ.exists_isInternallyTangentSubdisk_one hfix
  rcases PaperLib.Complex.isInternallyTangentSubdisk_iff.mp hU with ⟨_, ρ, ⟨hρ0, hρ1⟩, rfl⟩
  obtain ⟨δ, hδ, hlin⟩ := PaperLib.Complex.norm_sub_linear_ball_le hφ.differentiableOn hfix hderiv
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨δ, hδ, (1 - ρ) / (4 * ρ), div_pos (by linarith) (by positivity),
    fun z hz_ball hz_dist ↦ ?_⟩
  have hw := hU_maps hz_ball
  rw [_root_.Complex.real_smul, mul_one, PaperLib.Complex.mem_ball_one_sub_iff hρ0] at hw
  have htri : ‖1 - z‖ - ‖φ z - z‖ ≤ ‖1 - φ z‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (1 - z) (φ z - z)
  have h1z_eq : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev 1 z
  have hdiff_le := hlin z hz_ball hz_dist
  have hhalf : (1 / 2 : ℝ) * ‖z - 1‖ ≤ ‖1 - φ z‖ := by linarith
  have hsq : (1 / 4 : ℝ) * ‖z - 1‖ ^ 2 ≤ ‖1 - φ z‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hhalf 2
    linarith
  have hdiv : ((1 - ρ) / ρ) * ‖1 - φ z‖ ^ 2 ≤ 1 - ‖φ z‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
    linarith [hw.le]
  calc ((1 - ρ) / (4 * ρ)) * ‖z - 1‖ ^ 2
      = ((1 - ρ) / ρ) * ((1 / 4 : ℝ) * ‖z - 1‖ ^ 2) := by ring
    _ ≤ ((1 - ρ) / ρ) * ‖1 - φ z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg (by linarith) hρ0.le)
    _ ≤ 1 - ‖φ z‖ ^ 2 := hdiv

private lemma tsum_norm_pow_sub_sq_eq {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hb : b ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖a ^ n - b ^ n‖ ^ 2) ∧
    (∑' n : ℕ, ‖a ^ n - b ^ n‖ ^ 2) =
      ‖a - b‖ ^ 2 * (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) /
        ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) * ‖1 - starRingEnd ℂ b * a‖ ^ 2) ∧
    2 * (1 - starRingEnd ℂ b * a).re = (1 - ‖a‖ ^ 2) + (1 - ‖b‖ ^ 2) + ‖a - b‖ ^ 2 := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have ha_def : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hb_def : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h1ba_ne : 1 - starRingEnd ℂ b * a ≠ 0 := fun h0 ↦ by
    have h1 : ‖starRingEnd ℂ b * a‖ < 1 := by
      rw [norm_mul, _root_.Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg b]
    rw [sub_eq_zero.mp h0 |>.symm, norm_one] at h1
    exact lt_irrefl 1 h1
  have h1ba_sq : 0 < ‖1 - starRingEnd ℂ b * a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1ba_ne)
  have hre_id : 2 * (1 - starRingEnd ℂ b * a).re =
      (1 - ‖a‖ ^ 2) + (1 - ‖b‖ ^ 2) + ‖a - b‖ ^ 2 := by
    simp only [_root_.Complex.sub_re, _root_.Complex.sub_im, _root_.Complex.one_re,
      _root_.Complex.mul_re, _root_.Complex.conj_re, _root_.Complex.conj_im,
      _root_.Complex.sq_norm, _root_.Complex.normSq_apply]
    ring
  set ka : HardySpace := reproducingKernel ⟨a, ha⟩
  set kb : HardySpace := reproducingKernel ⟨b, hb⟩
  have hterm_eq : ∀ n : ℕ,
      ‖a ^ n - b ^ n‖ ^ 2 = ‖hardyBasis.repr (ka - kb) n‖ ^ 2 := fun n ↦ by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hardyBasis_repr_reproducingKernel,
      hardyBasis_repr_reproducingKernel]
    change ‖a ^ n - b ^ n‖ ^ 2 = ‖(starRingEnd ℂ a) ^ n - (starRingEnd ℂ b) ^ n‖ ^ 2
    rw [← map_pow, ← map_pow, ← map_sub, _root_.Complex.norm_conj]
  have hsumm : Summable fun n : ℕ ↦ ‖a ^ n - b ^ n‖ ^ 2 := by
    simp_rw [hterm_eq]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (hardyBasis.repr (ka - kb))).summable (by norm_num)
  refine ⟨hsumm, ?_, hre_id⟩
  have htsum : (∑' n : ℕ, ‖a ^ n - b ^ n‖ ^ 2) = ‖ka - kb‖ ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr (ka - kb))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hlp
    rw [hlp]
    exact tsum_congr hterm_eq
  rw [htsum, norm_sub_sq (𝕜 := ℂ), norm_reproducingKernel_sq ⟨a, ha⟩,
    norm_reproducingKernel_sq ⟨b, hb⟩, inner_reproducingKernel ⟨a, ha⟩ kb,
    diskFunction_reproducingKernel ⟨b, hb⟩ ha_lt, RCLike.re_to_complex, Subtype.coe_mk,
    Subtype.coe_mk, _root_.Complex.inv_re, _root_.Complex.normSq_eq_norm_sq]
  have ha_ne : 1 - ‖a‖ ^ 2 ≠ 0 := ha_def.ne'
  have hb_ne : 1 - ‖b‖ ^ 2 ≠ 0 := hb_def.ne'
  have hq_ne : ‖1 - starRingEnd ℂ b * a‖ ^ 2 ≠ 0 := h1ba_sq.ne'
  field_simp [ha_ne, hb_ne, hq_ne]
  simp only [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, _root_.Complex.sub_re,
    _root_.Complex.sub_im, _root_.Complex.one_re, _root_.Complex.one_im, _root_.Complex.mul_re,
    _root_.Complex.mul_im, _root_.Complex.conj_re, _root_.Complex.conj_im]
  ring

private lemma kernel_diff_ratio_le_near {a b : ℂ} {t c C : ℝ}
    (hc : 0 < c) (ht : 0 < t)
    (ha : c * t ^ 2 ≤ 1 - ‖a‖ ^ 2) (hb : c * t ^ 2 ≤ 1 - ‖b‖ ^ 2)
    (hre : 2 * (1 - starRingEnd ℂ b * a).re = (1 - ‖a‖ ^ 2) + (1 - ‖b‖ ^ 2) + ‖a - b‖ ^ 2)
    (hab : ‖a - b‖ ≤ C * t ^ 3) :
    ‖a - b‖ ^ 2 * (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) /
      ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) * ‖1 - starRingEnd ℂ b * a‖ ^ 2) ≤
      2 * C ^ 2 / c ^ 3 := by
  set u : ℝ := 1 - ‖a‖ ^ 2
  set v : ℝ := 1 - ‖b‖ ^ 2
  have hct_pos : 0 < c * t ^ 2 := by positivity
  have hu_pos : 0 < u := lt_of_lt_of_le hct_pos ha
  have hv_pos : 0 < v := lt_of_lt_of_le hct_pos hb
  have h1ba_ge : c * t ^ 2 ≤ ‖1 - starRingEnd ℂ b * a‖ := by
    have hre_ge : c * t ^ 2 ≤ (1 - starRingEnd ℂ b * a).re := by
      linarith [sq_nonneg ‖a - b‖]
    exact hre_ge.trans (_root_.Complex.re_le_norm _)
  have h1ba_sq : (c * t ^ 2) ^ 2 ≤ ‖1 - starRingEnd ℂ b * a‖ ^ 2 :=
    pow_le_pow_left₀ hct_pos.le h1ba_ge 2
  have hq_pos : 0 < ‖1 - starRingEnd ℂ b * a‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hct_pos) h1ba_sq
  have hden_pos : 0 < u * v * ‖1 - starRingEnd ℂ b * a‖ ^ 2 :=
    mul_pos (mul_pos hu_pos hv_pos) hq_pos
  rw [div_le_div_iff₀ hden_pos (pow_pos hc 3)]
  have h1ab_le : 1 - ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ u + v := by
    have hid : (u + v) - (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) = u * v := by dsimp [u, v]; ring
    linarith [mul_nonneg hu_pos.le hv_pos.le]
  have h1ab_nonneg : 0 ≤ 1 - ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have ha_sq : ‖a‖ ^ 2 ≤ 1 := by dsimp [u] at hu_pos; linarith
    have hb_sq : ‖b‖ ^ 2 ≤ 1 := by dsimp [v] at hv_pos; linarith
    exact sub_nonneg.mpr ((mul_le_mul ha_sq hb_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have huv_step : (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) * (c * t ^ 2) ≤ 2 * (u * v) := by
    have h1 : (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) * (c * t ^ 2) ≤ (u + v) * (c * t ^ 2) :=
      mul_le_mul_of_nonneg_right h1ab_le hct_pos.le
    have h2 : u * (c * t ^ 2) ≤ u * v := mul_le_mul_of_nonneg_left hb hu_pos.le
    have h3 : v * (c * t ^ 2) ≤ v * u := mul_le_mul_of_nonneg_left ha hv_pos.le
    linarith
  have hab_sq : ‖a - b‖ ^ 2 ≤ C ^ 2 * t ^ 6 := by
    calc ‖a - b‖ ^ 2 ≤ (C * t ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
      _ = C ^ 2 * t ^ 6 := by ring
  refine le_of_mul_le_mul_right (a := t ^ 6) ?_ (pow_pos ht 6)
  calc ‖a - b‖ ^ 2 * (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) * c ^ 3 * t ^ 6
      = ‖a - b‖ ^ 2 * ((1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) * (c * t ^ 2)) * (c * t ^ 2) ^ 2 := by ring
    _ ≤ (C ^ 2 * t ^ 6) * (2 * (u * v)) * ‖1 - starRingEnd ℂ b * a‖ ^ 2 := by
        refine mul_le_mul (mul_le_mul hab_sq huv_step (mul_nonneg h1ab_nonneg hct_pos.le)
          (by positivity)) h1ba_sq (sq_nonneg _) (by positivity)
    _ = 2 * C ^ 2 * (u * v * ‖1 - starRingEnd ℂ b * a‖ ^ 2) * t ^ 6 := by ring

private lemma kernel_diff_ratio_le_far {a b : ℂ} {R : ℝ}
    (hR1 : R < 1) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hre : 2 * (1 - starRingEnd ℂ b * a).re = (1 - ‖a‖ ^ 2) + (1 - ‖b‖ ^ 2) + ‖a - b‖ ^ 2) :
    ‖a - b‖ ^ 2 * (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) /
      ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) * ‖1 - starRingEnd ℂ b * a‖ ^ 2) ≤
      8 / (1 - R ^ 2) ^ 4 := by
  have hR0 : 0 ≤ R := (norm_nonneg a).trans ha
  have hR2 : 0 < 1 - R ^ 2 := by nlinarith
  have hd₁ : 1 - R ^ 2 ≤ 1 - ‖a‖ ^ 2 := by linarith [pow_le_pow_left₀ (norm_nonneg a) ha 2]
  have hd₂ : 1 - R ^ 2 ≤ 1 - ‖b‖ ^ 2 := by linarith [pow_le_pow_left₀ (norm_nonneg b) hb 2]
  have h1ba_ge : 1 - R ^ 2 ≤ ‖1 - starRingEnd ℂ b * a‖ := by
    have hre_ge : 1 - R ^ 2 ≤ (1 - starRingEnd ℂ b * a).re := by linarith [sq_nonneg ‖a - b‖]
    exact hre_ge.trans (_root_.Complex.re_le_norm _)
  have h1ba_sq : (1 - R ^ 2) ^ 2 ≤ ‖1 - starRingEnd ℂ b * a‖ ^ 2 :=
    pow_le_pow_left₀ hR2.le h1ba_ge 2
  have hden_ge : (1 - R ^ 2) ^ 4 ≤
      (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) * ‖1 - starRingEnd ℂ b * a‖ ^ 2 := by
    calc (1 - R ^ 2) ^ 4 = ((1 - R ^ 2) * (1 - R ^ 2)) * (1 - R ^ 2) ^ 2 := by ring
      _ ≤ ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) * ‖1 - starRingEnd ℂ b * a‖ ^ 2 :=
          mul_le_mul (mul_le_mul hd₁ hd₂ hR2.le (hR2.le.trans hd₁)) h1ba_sq
            (sq_nonneg _) (mul_nonneg (hR2.le.trans hd₁) (hR2.le.trans hd₂))
  have hdiff_le2 : ‖a - b‖ ≤ 2 := (norm_sub_le a b).trans (by linarith)
  have hsq4 : ‖a - b‖ ^ 2 ≤ 4 := by
    calc ‖a - b‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_le2 2
      _ = 4 := by norm_num
  have hfac0 : 0 ≤ 1 - ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have ha1 : ‖a‖ ^ 2 ≤ 1 := by linarith
    have hb1 : ‖b‖ ^ 2 ≤ 1 := by linarith
    exact sub_nonneg.mpr ((mul_le_mul ha1 hb1 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hfac2 : 1 - ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ 2 := by linarith [mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)]
  have hnum8 : ‖a - b‖ ^ 2 * (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) ≤ 8 := by
    calc ‖a - b‖ ^ 2 * (1 - ‖a‖ ^ 2 * ‖b‖ ^ 2) ≤ 4 * 2 :=
          mul_le_mul hsq4 hfac2 hfac0 (by norm_num)
      _ = 8 := by norm_num
  exact (div_le_div_of_nonneg_right hnum8 (lt_of_lt_of_le (pow_pos hR2 4) hden_ge).le).trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hR2 4) hden_ge)

/-- **Square-summable Fourier action (Hilbert–Schmidt property) of
`C_φ - C_{parabolicLinFrac s}`**: for every parabolic essentially linear fractional self-map `φ`
of `ball 0 1` (`φ z → 1`, `deriv φ z → 1`, `iteratedDeriv 2 φ z → s` with `0 < s.re`),
`∑' n, ‖(C_φ - C_{parabolicLinFrac s}) (hardyBasis n)‖ ^ 2` converges. -/
theorem summable_norm_sq_compositionOp_sub_parabolicLinFrac {φ : ℂ → ℂ}
    (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) :
    Summable fun n : ℕ ↦
      ‖(compositionOp φ hφ.differentiableOn hφ.mapsTo -
        compositionOp (PaperLib.Complex.parabolicLinFrac s)
          (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re).differentiableOn
          (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re).mapsTo)
        (hardyBasis n)‖ ^ 2 := by
  set ψ := PaperLib.Complex.parabolicLinFrac s
  have hψ_elf := PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re
  set D := compositionOp φ hφ.differentiableOn hφ.mapsTo -
    compositionOp ψ hψ_elf.differentiableOn hψ_elf.mapsTo
  have hc_ψ : ContDiffAt ℂ (2 : ℕ) ψ 1 := by
    have hfun : ψ = fun z ↦ (s + (2 - s) * z) / ((s + 2) - s * z) :=
      funext (PaperLib.Complex.parabolicLinFrac_def s)
    rw [hfun]
    exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (by rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero)
  have h1_cl : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; simp
  have hup2_ψ := PaperLib.Complex.hasContinuousDerivUpTo_iff.mp
    (PaperLib.Complex.HasContinuousDerivUpTo.of_contDiffAt hψ_elf.differentiableOn hc_ψ)
  have hψ_fix : Tendsto ψ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have ht := (hup2_ψ 0 (by omega)).tendsto_boundaryIteratedDeriv h1_cl
    rwa [iteratedDeriv_zero, PaperLib.Complex.boundaryIteratedDeriv_zero_of_contDiffAt hc_ψ h1_cl,
      show ψ 1 = 1 from PaperLib.Complex.parabolicLinFrac_one s] at ht
  have hψ_deriv : Tendsto (deriv ψ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have ht := (hup2_ψ 1 (by omega)).tendsto_boundaryIteratedDeriv h1_cl
    rwa [iteratedDeriv_one,
      PaperLib.Complex.boundaryIteratedDeriv_one_of_contDiffAt hc_ψ h1_cl (by omega),
      PaperLib.Complex.deriv_parabolicLinFrac_one] at ht
  obtain ⟨δ_c, hδ_c, C_cub, _, hcub⟩ :=
    norm_sub_parabolicLinFrac_cubic_le hφ hfix hderiv hs_lim hs_re
  obtain ⟨δ_1, hδ_1, c₁, hc₁, hdef₁⟩ := exists_horodisk_defect_lower_bound hφ hfix hderiv
  obtain ⟨δ_2, hδ_2, c₂, hc₂, hdef₂⟩ := exists_horodisk_defect_lower_bound hψ_elf hψ_fix hψ_deriv
  set δ : ℝ := min δ_c (min δ_1 δ_2)
  have hδ : 0 < δ := lt_min hδ_c (lt_min hδ_1 hδ_2)
  set c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  obtain ⟨R₁, hR₁1, _, hR₁_bd⟩ := PaperLib.Complex.exists_norm_le_lt_one_of_dist_ge hφ hfix hδ
  obtain ⟨R₂, hR₂1, _, hR₂_bd⟩ :=
    PaperLib.Complex.exists_norm_le_lt_one_of_dist_ge hψ_elf hψ_fix hδ
  set R : ℝ := max R₁ R₂
  have hR1 : R < 1 := max_lt hR₁1 hR₂1
  set B : ℝ := max (2 * C_cub ^ 2 / c ^ 3) (8 / (1 - R ^ 2) ^ 4)
  have hpt_bd : ∀ z ∈ ball (0 : ℂ) 1,
      Summable (fun n : ℕ ↦ ‖φ z ^ n - ψ z ^ n‖ ^ 2) ∧
        ∑' n : ℕ, ‖φ z ^ n - ψ z ^ n‖ ^ 2 ≤ B := by
    intro z hz
    obtain ⟨hsumm, htsum_eq, hre_id⟩ :=
      tsum_norm_pow_sub_sq_eq (hφ.mapsTo hz) (hψ_elf.mapsTo hz)
    refine ⟨hsumm, ?_⟩
    rw [htsum_eq]
    rcases lt_or_ge ‖z - 1‖ δ with hz_lt | hz_ge
    · refine (kernel_diff_ratio_le_near hc ?_ ?_ ?_ hre_id
        (hcub z hz (hz_lt.trans_le (min_le_left _ _)))).trans (le_max_left _ _)
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 ↦
          (mem_ball_zero_iff.mp hz).ne (by rw [h1, norm_one]))
      · exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg _)).trans
          (hdef₁ z hz (hz_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      · exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg _)).trans
          (hdef₂ z hz (hz_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    · exact (kernel_diff_ratio_le_far hR1
        ((hR₁_bd z hz hz_ge).trans (le_max_left _ _))
        ((hR₂_bd z hz hz_ge).trans (le_max_right _ _)) hre_id).trans (le_max_right _ _)
  refine summable_of_sum_range_le (c := B) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  let g : ℕ → ℂ → ℝ := fun n z ↦ ‖(D (hardyBasis n)).diskFunction z‖ ^ 2
  have hlim_fin : ∀ S : Finset ℕ,
      Tendsto (fun r : ℝ ↦ ∑ n ∈ S, Real.circleAverage (g n) 0 r)
        (𝓝[<] 1) (𝓝 (∑ n ∈ S, ‖D (hardyBasis n)‖ ^ 2)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert n S hn ih =>
      simp_rw [Finset.sum_insert hn]
      exact ((D (hardyBasis n)).tendsto_circleAverage_norm_sq_diskFunction).add ih
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  refine le_of_tendsto (hlim_fin (Finset.range N)) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
  have hsp_sub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_pos hr0]; exact sphere_subset_ball hr1
  have hg_cont : ∀ n : ℕ, ContinuousOn (g n) (sphere (0 : ℂ) |r|) := fun n ↦
    (((D (hardyBasis n)).differentiableOn_diskFunction.continuousOn.mono hsp_sub).norm).pow 2
  have hg_int : ∀ n ∈ Finset.range N, CircleIntegrable (g n) 0 r := fun n _ ↦
    (hg_cont n).circleIntegrable'
  have hsum_cont : ∀ S : Finset ℕ,
      ContinuousOn (fun z ↦ ∑ n ∈ S, g n z) (sphere (0 : ℂ) |r|) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert n S hn ih =>
      simp_rw [Finset.sum_insert hn]
      exact (hg_cont n).add ih
  have hsum_int : CircleIntegrable (fun z ↦ ∑ n ∈ Finset.range N, g n z) 0 r :=
    (hsum_cont (Finset.range N)).circleIntegrable'
  rw [← Real.circleAverage_fun_sum hg_int]
  refine Real.circleAverage_mono_on_of_le_circle hsum_int fun z hz_sp ↦ ?_
  have hz : z ∈ ball (0 : ℂ) 1 := hsp_sub hz_sp
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hgn_eq : ∀ n : ℕ, g n z = ‖φ z ^ n - ψ z ^ n‖ ^ 2 := fun n ↦ by
    dsimp only [g, D]
    rw [sub_apply, sub_eq_add_neg, diskFunction_add _ _ hz_norm,
      ← neg_one_smul ℂ (compositionOp ψ hψ_elf.differentiableOn hψ_elf.mapsTo (hardyBasis n)),
      diskFunction_smul, neg_one_mul, ← sub_eq_add_neg,
      diskFunction_compositionOp _ _ _ hz, diskFunction_compositionOp _ _ _ hz,
      diskFunction_hardyBasis, diskFunction_hardyBasis]
  simp_rw [hgn_eq]
  exact ((hpt_bd z hz).1.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _).trans
    (hpt_bd z hz).2

/-- **Compactness of `C_φ - C_{parabolicLinFrac s}`**: for every parabolic essentially linear
fractional self-map `φ` of `ball 0 1` (`φ z → 1`, `deriv φ z → 1`, `iteratedDeriv 2 φ z → s` with
`0 < s.re`), `C_φ - C_{parabolicLinFrac s}` is a compact operator on `HardySpace`. -/
theorem isCompactOperator_compositionOp_sub_parabolicLinFrac {φ : ℂ → ℂ}
    (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) :
    IsCompactOperator
      (compositionOp φ hφ.differentiableOn hφ.mapsTo -
        compositionOp (PaperLib.Complex.parabolicLinFrac s)
          (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re).differentiableOn
          (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re).mapsTo) :=
  isCompactOperator_of_summable_norm_sq hardyBasis _
    (summable_norm_sq_compositionOp_sub_parabolicLinFrac hφ hfix hderiv hs_lim hs_re)

/-- **Exact Fredholm essential spectrum of parabolic essentially linear fractional composition
operators**: `(compositionOp φ ...).essentialSpectrum ℂ = {e^{-s t} : t ≥ 0} ∪ {0}`. -/
theorem essentialSpectrum_compositionOp_parabolic_elf {φ : ℂ → ℂ}
    (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) :
    (compositionOp φ hφ.differentiableOn hφ.mapsTo).essentialSpectrum ℂ =
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = _root_.Complex.exp (-s * (t : ℂ))} ∪ {0} := by
  set C₀ := compositionOp (PaperLib.Complex.parabolicLinFrac s)
    (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re).differentiableOn
    (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs_re).mapsTo
  set K := compositionOp φ hφ.differentiableOn hφ.mapsTo - C₀
  have hdecomp : compositionOp φ hφ.differentiableOn hφ.mapsTo = C₀ + K := by
    dsimp only [K]; abel
  rw [hdecomp, ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator C₀
    (isCompactOperator_compositionOp_sub_parabolicLinFrac hφ hfix hderiv hs_lim hs_re),
    essentialSpectrum_compositionOp_parabolicLinFrac hs_re]

end CompactPerturbation

/-! ### 3. Semigroup Scaling of Eigenvalues into the Approximate-Point Spectrum -/

section SemigroupScaling

/-- **Parabolic semigroup scaling of eigenvalues into `approximatePointSpectrum`**: if `μ` is an
eigenvalue of `C_φ` for a parabolic essentially linear fractional self-map `φ` (`φ z → 1`,
`deriv φ z → 1`, `iteratedDeriv 2 φ z → s` with `0 < s.re`), then `μ * exp (-s * t)` belongs to
`(compositionOp φ ...).approximatePointSpectrum` for every `t ≥ 0`. -/
theorem mul_exp_mem_approximatePointSpectrum_of_hasEigenvalue {φ : ℂ → ℂ}
    (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (compositionOp φ hφ.differentiableOn hφ.mapsTo).toLinearMap μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ * _root_.Complex.exp (-s * (t : ℂ)) ∈
      (compositionOp φ hφ.differentiableOn hφ.mapsTo).approximatePointSpectrum := by
  obtain ⟨f, hf_eig, hf_ne⟩ := hμ.exists_hasEigenvector
  have hf_eq : compositionOp φ hφ.differentiableOn hφ.mapsTo f = μ • f :=
    Module.End.mem_eigenspace_iff.mp hf_eig
  have h1z_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  let e_t : ℂ → ℂ := fun z ↦ _root_.Complex.exp (-(t : ℂ) * ((1 + z) / (1 - z)))
  have he_bh : _root_.Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) e_t := by
    rw [_root_.Complex.isBoundedHolomorphicOn_iff]
    refine ⟨((((differentiableOn_const (1 : ℂ)).add differentiableOn_id).div
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) h1z_ne).const_mul
      (-(t : ℂ))).cexp, 1, zero_le_one, fun z hz ↦ ?_⟩
    rw [_root_.Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-(t : ℂ) * ((1 + z) / (1 - z))).re = -t * ((1 + z) / (1 - z)).re := by
      simp [_root_.Complex.mul_re]
    have hcay_nonneg : 0 ≤ ((1 + z) / (1 - z)).re := by
      rw [PaperLib.Complex.cayley_re_eq_of_mem_ball hz]
      exact div_nonneg (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) (sq_nonneg _)
    rw [hre]
    nlinarith
  have he_iter :
      ∀ k : ℕ, _root_.Complex.IsBoundedHolomorphicOn (ball 0 1) (e_t ∘ φ^[k]) := fun k ↦
    PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate he_bh hφ.differentiableOn hφ.mapsTo k
  let wseq : ℕ → HardySpace := fun k ↦ analyticToeplitz (e_t ∘ φ^[k]) (he_iter k) f
  have hwseq_ne : ∀ k : ℕ, wseq k ≠ 0 := fun k hk0 ↦ by
    have hnot_zero : ¬ EqOn (e_t ∘ φ^[k]) 0 (ball 0 1) := fun h0 ↦
      _root_.Complex.exp_ne_zero _ (h0 (mem_ball_self one_pos))
    exact hf_ne (analyticToeplitz_injective_of_not_eqOn_zero (he_iter k) hnot_zero
      (hk0.trans (map_zero _).symm))
  let g_t : ℂ → ℂ := fun ζ ↦
    _root_.Complex.exp (-(t : ℂ) * ((1 + φ ζ) / (1 - φ ζ) - (1 + ζ) / (1 - ζ))) -
      _root_.Complex.exp (-s * (t : ℂ))
  let Δ_t : ℂ → ℂ := fun ζ ↦ if ζ = 1 then 0 else g_t ζ
  have hΔ_eq_ball : ∀ ζ ∈ ball (0 : ℂ) 1, Δ_t ζ = g_t ζ := fun ζ hζ ↦
    ite_eq_right fun h1 ↦ (mem_ball_zero_iff.mp hζ).ne (by rw [h1, norm_one])
  have hΔ_bh : _root_.Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) Δ_t := by
    rw [_root_.Complex.isBoundedHolomorphicOn_iff]
    have hg_diff : DifferentiableOn ℂ g_t (ball (0 : ℂ) 1) :=
      ((((((differentiableOn_const (1 : ℂ)).add hφ.differentiableOn).div
        ((differentiableOn_const (1 : ℂ)).sub hφ.differentiableOn)
        fun ζ hζ ↦ h1z_ne (φ ζ) (hφ.mapsTo hζ)).sub
        (((differentiableOn_const (1 : ℂ)).add differentiableOn_id).div
          ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) h1z_ne)).const_mul
        (-(t : ℂ))).cexp).sub (differentiableOn_const _)
    refine ⟨hg_diff.congr fun ζ hζ ↦ hΔ_eq_ball ζ hζ, 2, zero_le_two, fun ζ hζ ↦ ?_⟩
    rw [hΔ_eq_ball ζ hζ]
    refine (norm_sub_le _ _).trans ?_
    have hstep_nonneg : 0 ≤ ((1 + φ ζ) / (1 - φ ζ) - (1 + ζ) / (1 - ζ)).re := by
      rw [_root_.Complex.sub_re]
      linarith [(PaperLib.Complex.cayley_re_mono_of_parabolic
        hφ.differentiableOn hφ.mapsTo hfix hderiv).2 ζ hζ]
    have h1 :
        ‖_root_.Complex.exp (-(t : ℂ) * ((1 + φ ζ) / (1 - φ ζ) - (1 + ζ) / (1 - ζ)))‖ ≤ 1 := by
      rw [_root_.Complex.norm_exp, Real.exp_le_one_iff,
        show (-(t : ℂ) * ((1 + φ ζ) / (1 - φ ζ) - (1 + ζ) / (1 - ζ))).re =
          -t * ((1 + φ ζ) / (1 - φ ζ) - (1 + ζ) / (1 - ζ)).re by simp [_root_.Complex.mul_re]]
      nlinarith
    have h2 : ‖_root_.Complex.exp (-s * (t : ℂ))‖ ≤ 1 := by
      rw [_root_.Complex.norm_exp, Real.exp_le_one_iff,
        show (-s * (t : ℂ)).re = -s.re * t by simp [_root_.Complex.mul_re]]
      nlinarith
    linarith
  have hΔ_cont : ContinuousWithinAt Δ_t (insert (1 : ℂ) (ball (0 : ℂ) 1)) 1 := by
    have hg_lim : Tendsto g_t (𝓝[ball (0 : ℂ) 1] 1) (𝓝 0) := by
      have hsub_lim := PaperLib.Complex.tendsto_cayley_sub_of_parabolic
        hφ.differentiableOn hφ.mapsTo hfix hderiv hs_lim
      have hexp_lim : Tendsto
          (fun ζ ↦ _root_.Complex.exp (-(t : ℂ) * ((1 + φ ζ) / (1 - φ ζ) - (1 + ζ) / (1 - ζ))))
          (𝓝[ball (0 : ℂ) 1] 1) (𝓝 (_root_.Complex.exp (-s * (t : ℂ)))) := by
        simpa only [Function.comp_def, show -(t : ℂ) * s = -s * (t : ℂ) by ring] using
          (_root_.Complex.continuous_exp.tendsto (-(t : ℂ) * s)).comp
            (hsub_lim.const_mul (-(t : ℂ)))
      dsimp only [g_t]
      simpa only [sub_self] using
        hexp_lim.sub (tendsto_const_nhds (x := _root_.Complex.exp (-s * (t : ℂ))))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hg_δ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_lim ε hε
    refine ⟨δ, hδ, fun ζ hζ_mem hdist ↦ ?_⟩
    have hΔ1 : Δ_t 1 = 0 := ite_eq_left rfl
    rcases mem_insert_iff.mp hζ_mem with rfl | hζ_ball
    · simpa [hΔ1] using hε
    · rw [hΔ_eq_ball ζ hζ_ball, hΔ1]
      exact hg_δ hζ_ball hdist
  have huci :=
    PaperLib.Complex.tendstoUniformlyOn_iterate_of_parabolic_elf hφ hfix hderiv hs_lim hs_re
  have hTΔ_lim : Tendsto
      (fun k : ℕ ↦ analyticToeplitz (Δ_t ∘ φ^[k])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate
          hΔ_bh hφ.differentiableOn hφ.mapsTo k))
      atTop (𝓝 0) := by
    simpa only [show Δ_t 1 = 0 from ite_eq_left rfl, _root_.zero_smul] using
      tendsto_analyticToeplitz_comp_iterate hΔ_bh hφ.differentiableOn hφ.mapsTo huci hΔ_cont
  have hwseq_res : ∀ k : ℕ,
      compositionOp φ hφ.differentiableOn hφ.mapsTo (wseq k) -
        (μ * _root_.Complex.exp (-s * (t : ℂ))) • wseq k =
      μ • analyticToeplitz (Δ_t ∘ φ^[k])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate
          hΔ_bh hφ.differentiableOn hφ.mapsTo k) (wseq k) := by
    intro k
    rw [← sub_eq_zero, ← (compositionOp _ _ _ _ - _ - _).eqOn_diskFunction_zero_iff]
    intro z hz
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ.mapsTo hz
    have hφkz : φ^[k] z ∈ ball (0 : ℂ) 1 := hφ.mapsTo.iterate k hz
    have hfφ : f.diskFunction (φ z) = μ * f.diskFunction z := by
      rw [← diskFunction_compositionOp hφ.differentiableOn hφ.mapsTo f hz, hf_eq, diskFunction_smul]
    have hiter_comm : φ^[k] (φ z) = φ (φ^[k] z) :=
      (Function.iterate_succ_apply φ k z).symm.trans (Function.iterate_succ_apply' φ k z)
    have hexp_split : e_t (φ (φ^[k] z)) =
        _root_.Complex.exp (-(t : ℂ) *
          ((1 + φ (φ^[k] z)) / (1 - φ (φ^[k] z)) - (1 + φ^[k] z) / (1 - φ^[k] z))) *
          e_t (φ^[k] z) := by
      dsimp only [e_t]
      rw [← _root_.Complex.exp_add]
      congr 1
      ring
    rw [sub_eq_add_neg, diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ (μ • _), diskFunction_smul,
      neg_one_mul, sub_eq_add_neg, diskFunction_add _ _ hz_norm,
      ← neg_one_smul ℂ ((μ * _) • wseq k), diskFunction_smul, neg_one_mul,
      diskFunction_compositionOp _ _ _ hz,
      diskFunction_smul, diskFunction_smul,
      diskFunction_analyticToeplitz
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate
          hΔ_bh hφ.differentiableOn hφ.mapsTo k) _ hz,
      diskFunction_analyticToeplitz (he_iter k) f hφz,
      diskFunction_analyticToeplitz (he_iter k) f hz,
      Function.comp_apply, Function.comp_apply, Function.comp_apply,
      hΔ_eq_ball (φ^[k] z) hφkz, hiter_comm, hfφ, hexp_split, Pi.zero_apply]
    dsimp only [g_t]
    ring
  let useq : ℕ → HardySpace := fun k ↦ ((‖wseq k‖⁻¹ : ℝ) : ℂ) • wseq k
  have huseq_norm : ∀ k : ℕ, ‖useq k‖ = 1 := fun k ↦ by
    rw [norm_smul, _root_.Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hwseq_ne k))]
  rw [ContinuousLinearMap.mem_approximatePointSpectrum_iff]
  refine ⟨useq, huseq_norm, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp hTΔ_lim).const_mul ‖μ‖)
  have hact_u : compositionOp φ hφ.differentiableOn hφ.mapsTo (useq k) -
      (μ * _root_.Complex.exp (-s * (t : ℂ))) • useq k =
      μ • analyticToeplitz (Δ_t ∘ φ^[k])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate
          hΔ_bh hφ.differentiableOn hφ.mapsTo k) (useq k) := by
    dsimp only [useq]
    rw [map_smul, smul_comm _ ((‖wseq k‖⁻¹ : ℝ) : ℂ), ← smul_sub, hwseq_res k,
      map_smul, smul_comm]
  rw [hact_u, norm_smul]
  exact mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm _ (useq k)).trans_eq (by rw [huseq_norm k, mul_one]))
    (norm_nonneg μ)

end SemigroupScaling

end PaperLib.HardySpace
