/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_1.ExpSchwartz

import Mathlib.Analysis.Calculus.ParametricIntegral
import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The Mellin Transform Isomorphism on $\mathcal{S}_I(\mathbb{R}_{>0})$

This module establishes the Mellin transform topological isomorphism on $\mathbb{R}_{>0}$
(Proposition D.3.2.5 / Section 4.4.1):

1. **Holomorphicity and uniform vertical quadratic decay**
   (`MeasureTheory.differentiableOn_mellinPosRealFun`,
   `MeasureTheory.vertical_decay_mellinPosRealFun`):
   for every `ϕ : ExpSchwartzPosReal I` on an open interval `I`, the Mellin integral
   `s ↦ ∫ t, ϕ t * t^s ∂posRealHaar` is holomorphic on `C_I = {s : ℂ | s.re ∈ I}`, its vertical
   slice at `a ∈ I` equals `mellinSliceFourierCLE (T_a ϕ)`, and it obeys uniform `O((1 + y²)⁻¹)`
   vertical decay on every closed subinterval `[[a₁, a₂]] ⊆ I`.
2. **Contour-shift independence of the inverse Mellin transform**
   (`MeasureTheory.mellinPosRealInv_independent`):
   for any nonempty convex interval `I` and `F : AnalyticSchwartzStrip I`, shifting the vertical
   inversion contour between any `a₁, a₂ ∈ I` leaves the reconstructed function on `ℝ≥0ˣ` invariant.
3. **Mellin linear topological isomorphism** (`MeasureTheory.mellinPosRealCLE`):
   `ExpSchwartzPosReal I ≃L[ℂ] AnalyticSchwartzStrip I`, intertwining:
   - left translation `L_q` (`translateCLE`) with multiplication by `q^s` (`mulCpowCLE`),
   - left translation `L_{q⁻¹}` with multiplication by `q^{-s}`,
   - unitary power twist `t ↦ t^{i x₀} ϕ(t)` (`mulUnitaryCLE`) with imaginary vertical shift
     `F(s) ↦ F(s + i x₀)` (`shiftImCLE`).
4. **Non-vacuity witness** (`MeasureTheory.mellinPosRealCLE_logGaussian_zero`):
   the Mellin transform of `logGaussian univ` at `s = 0` equals `√π ≠ 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ContDiff FourierTransform NNReal SchwartzMap

namespace MeasureTheory

section MellinIsomorphism

variable {I : Set ℝ}

/-- Pointwise Mellin transform of `ϕ : ExpSchwartzPosReal I` at `s : ℂ`, normalized to `0` outside
`verticalStripSet I`. Inside `C_I` it equals `∫ t, ϕ t * t^s ∂posRealHaar`. -/
def mellinPosRealFun (ϕ : ExpSchwartzPosReal I) (s : ℂ) : ℂ :=
  by
    classical
    exact if s.re ∈ I then ∫ t, ϕ t * (posRealVal t : ℂ) ^ s ∂posRealHaar else 0

theorem mellinPosRealFun_of_mem (ϕ : ExpSchwartzPosReal I) {s : ℂ} (hs : s.re ∈ I) :
    mellinPosRealFun ϕ s = ∫ t, ϕ t * (posRealVal t : ℂ) ^ s ∂posRealHaar := by
  classical
  simp [mellinPosRealFun, hs]

theorem mellinPosRealFun_of_notMem (ϕ : ExpSchwartzPosReal I) {s : ℂ} (hs : s.re ∉ I) :
    mellinPosRealFun ϕ s = 0 := by
  classical
  simp [mellinPosRealFun, hs]

/-- On any vertical line `s = a + i y` (`a ∈ I`), the Mellin integral equals the rescaled Fourier
transform `mellinSliceFourierCLE (T_a ϕ) y`. -/
theorem mellinPosRealFun_eq_sliceFourier (ϕ : ExpSchwartzPosReal I) {a : ℝ} (ha : a ∈ I) (y : ℝ) :
    mellinPosRealFun ϕ ((a : ℂ) + (y : ℂ) * Complex.I) =
      (mellinSliceFourierCLE (ϕ.twistSchwartz ha) : ℝ → ℂ) y := by
  have hmem : ((a : ℂ) + (y : ℂ) * Complex.I).re ∈ I := by simpa using ha
  rw [mellinPosRealFun_of_mem ϕ hmem, integral_posRealHaar_eq_integral_exp,
    mellinSliceFourierCLE_eq_integral]
  congr 1
  ext u
  rw [ExpSchwartzPosReal.twistSchwartz_apply, posRealVal_posRealExp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp]
  rw [← mul_assoc, mul_comm (Complex.exp ((u : ℂ) * ((y : ℂ) * Complex.I))) _,
    ← Complex.exp_add, mul_comm (ϕ (posRealExp u)) _]
  congr 2
  push_cast
  ring

/-- Uniform domination bound for the exponential twist on a closed subinterval `[[a₁, a₂]] ⊆ I`:
for `σ ∈ [[a₁, a₂]]`, `|exp(σ u) ϕ(exp u)| ≤ |T_{a₁} ϕ(u)| + |T_{a₂} ϕ(u)|`. -/
private theorem norm_exp_mul_le_twist_add (ϕ : ExpSchwartzPosReal I) {a₁ a₂ σ : ℝ}
    (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hσ : σ ∈ Set.uIcc a₁ a₂) (u : ℝ) :
    ‖(Real.exp (σ * u) : ℂ) * ϕ (posRealExp u)‖ ≤
      ‖(ϕ.twistSchwartz ha₁ : ℝ → ℂ) u‖ + ‖(ϕ.twistSchwartz ha₂ : ℝ → ℂ) u‖ := by
  rw [ExpSchwartzPosReal.twistSchwartz_apply, ExpSchwartzPosReal.twistSchwartz_apply,
    norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hmax : Real.exp (σ * u) ≤ max (Real.exp (a₁ * u)) (Real.exp (a₂ * u)) := by
    rcases le_total 0 u with hu | hu
    · rcases Set.mem_uIcc.mp hσ with ⟨_, h2⟩ | ⟨_, h1⟩
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hu)).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hu)).trans (le_max_left _ _)
    · rcases Set.mem_uIcc.mp hσ with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h1 hu)).trans (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h2 hu)).trans (le_max_right _ _)
  exact hmax.trans (max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
    (le_add_of_nonneg_left (Real.exp_pos _).le))

/-- On any open set `I`, `mellinPosRealFun ϕ` is complex differentiable on `verticalStripSet I`. -/
theorem differentiableOn_mellinPosRealFun (hI : IsOpen I) (ϕ : ExpSchwartzPosReal I) :
    DifferentiableOn ℂ (mellinPosRealFun ϕ) (verticalStripSet I) := by
  intro s₀ hs₀
  have hs₀_re : s₀.re ∈ I := hs₀
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hI s₀.re hs₀_re
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < ε := by dsimp [δ]; linarith
  have ha₁ : s₀.re - δ ∈ I := hε (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt)
  have ha₂ : s₀.re + δ ∈ I := hε (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact hδ_lt)
  let F : ℂ → ℝ → ℂ := fun s u ↦ Complex.exp (s * (u : ℂ)) * ϕ (posRealExp u)
  let F' : ℂ → ℝ → ℂ := fun s u ↦ (u : ℂ) * Complex.exp (s * (u : ℂ)) * ϕ (posRealExp u)
  have hball_sub : Metric.ball s₀ δ ⊆ verticalStripSet I := by
    intro s hs
    have hre : |s.re - s₀.re| < δ := by
      calc |s.re - s₀.re| = |(s - s₀).re| := by simp
        _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        _ = dist s s₀ := (dist_eq_norm s s₀).symm
        _ < δ := Metric.mem_ball.mp hs
    exact hε (by rw [Metric.mem_ball, Real.dist_eq]; exact hre.trans hδ_lt)
  have heq_ball : ∀ s ∈ Metric.ball s₀ δ, mellinPosRealFun ϕ s = ∫ u : ℝ, F s u := by
    intro s hs
    rw [mellinPosRealFun_of_mem ϕ (hball_sub hs), integral_posRealHaar_eq_integral_exp]
    congr 1
    ext u
    rw [posRealVal_posRealExp,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    simp [F, mul_comm]
  let bound : ℝ → ℝ := fun u ↦
    |u| * (‖(ϕ.twistSchwartz ha₁ : ℝ → ℂ) u‖ + ‖(ϕ.twistSchwartz ha₂ : ℝ → ℂ) u‖)
  have hbound_int : Integrable bound := by
    have h1 := (ϕ.twistSchwartz ha₁).integrable_pow_mul volume 1
    have h2 := (ϕ.twistSchwartz ha₂).integrable_pow_mul volume 1
    have hsum : Integrable (fun u : ℝ ↦
        ‖u‖ ^ 1 * ‖(ϕ.twistSchwartz ha₁ : ℝ → ℂ) u‖ +
          ‖u‖ ^ 1 * ‖(ϕ.twistSchwartz ha₂ : ℝ → ℂ) u‖) := h1.add h2
    refine hsum.congr (.of_forall fun u ↦ ?_)
    simp [bound, Real.norm_eq_abs, mul_add]
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ_pos] with s _
    have hcont : Continuous (F s) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((ϕ.continuous ⟨s₀.re, hs₀_re⟩).comp continuous_posRealExp)
    exact hcont.aestronglyMeasurable
  have hF_int0 : Integrable (F s₀) volume := by
    have hnorm : ∀ u : ℝ, ‖F s₀ u‖ = ‖(ϕ.twistSchwartz hs₀_re : ℝ → ℂ) u‖ := fun u ↦ by
      rw [ExpSchwartzPosReal.twistSchwartz_apply]
      simp only [F, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    have hcont : Continuous (F s₀) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((ϕ.continuous ⟨s₀.re, hs₀_re⟩).comp continuous_posRealExp)
    exact ((ϕ.twistSchwartz hs₀_re).integrable.norm).mono' hcont.aestronglyMeasurable
      (.of_forall fun u ↦ (hnorm u).le)
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume := by
    have hcont : Continuous (F' s₀) :=
      ((Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
        ((ϕ.continuous ⟨s₀.re, hs₀_re⟩).comp continuous_posRealExp))
    exact hcont.aestronglyMeasurable
  have hF'_bound : ∀ᵐ u ∂volume, ∀ s ∈ Metric.ball s₀ δ, ‖F' s u‖ ≤ bound u := by
    refine .of_forall fun u s hs ↦ ?_
    have hre : s.re ∈ Set.uIcc (s₀.re - δ) (s₀.re + δ) := by
      have hdist : |s.re - s₀.re| < δ := by
        calc |s.re - s₀.re| = |(s - s₀).re| := by simp
          _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
          _ = dist s s₀ := (dist_eq_norm s s₀).symm
          _ < δ := Metric.mem_ball.mp hs
      rw [Set.uIcc_of_le (by linarith)]
      exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
    have hle := norm_exp_mul_le_twist_add ϕ ha₁ ha₂ hre u
    have hnormF' : ‖F' s u‖ = |u| * ‖(Real.exp (s.re * u) : ℂ) * ϕ (posRealExp u)‖ := by
      simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        abs_of_pos (Real.exp_pos _), mul_assoc]
    rw [hnormF']
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg u)
  have hF_deriv : ∀ᵐ u ∂volume, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun z ↦ F z u) (F' s u) s := by
    refine .of_forall fun u s _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ z * (u : ℂ)) (u : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (u : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * (u : ℂ)) * ϕ (posRealExp u))
        (Complex.exp (s * (u : ℂ)) * (u : ℂ) * ϕ (posRealExp u)) s :=
      (h1.cexp).mul_const (ϕ (posRealExp u))
    have hval : Complex.exp (s * (u : ℂ)) * (u : ℂ) * ϕ (posRealExp u) = F' s u := by
      dsimp [F']; ring
    rw [hval] at h2
    exact h2
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ_pos)
    hF_meas hF_int0 hF'_meas hF'_bound hbound_int hF_deriv
  have hderiv_at : HasDerivAt (mellinPosRealFun ϕ) (∫ u : ℝ, F' s₀ u) s₀ :=
    hderiv.2.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hδ_pos)
      fun s hs ↦ heq_ball s hs)
  exact hderiv_at.differentiableAt.differentiableWithinAt

/-- Derivative of `u ↦ (Real.exp (a * u) : ℂ)` as a real-variable function into `ℂ`. -/
private theorem hasDerivAt_ofReal_exp_mul (a u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (Real.exp (a * v) : ℂ))
      ((a : ℂ) * (Real.exp (a * u) : ℂ)) u := by
  have hlin : HasDerivAt (fun v : ℝ ↦ (a : ℂ) * (v : ℂ)) (a : ℂ) u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (a : ℂ)
  have hexp := hlin.cexp
  have hfun : (fun v : ℝ ↦ Complex.exp ((a : ℂ) * (v : ℂ))) =
      fun v : ℝ ↦ (Real.exp (a * v) : ℂ) := by
    ext v; rw [Complex.ofReal_exp, Complex.ofReal_mul]
  rw [hfun, ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm] at hexp
  exact hexp

/-- Uniform quadratic vertical decay of `mellinPosRealFun ϕ` on any closed subinterval
`[[a₁, a₂]] ⊆ I`. -/
theorem vertical_decay_mellinPosRealFun (ϕ : ExpSchwartzPosReal I)
    {a₁ a₂ : ℝ} (hsub : Set.uIcc a₁ a₂ ⊆ I) :
    ∃ C : ℝ, ∀ σ ∈ Set.uIcc a₁ a₂, ∀ y : ℝ,
      ‖mellinPosRealFun ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + y ^ 2) := by
  have ha₁ : a₁ ∈ I := hsub left_mem_uIcc
  have ha₂ : a₂ ∈ I := hsub right_mem_uIcc
  let g : ℝ → ℂ := fun u ↦ ϕ (posRealExp u)
  have hg_eq : ∀ {a : ℝ} (ha : a ∈ I) (u : ℝ),
      (ϕ.twistSchwartz ha : ℝ → ℂ) u = (Real.exp (a * u) : ℂ) * g u := fun ha u ↦
    ϕ.twistSchwartz_apply ha u
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hfn : g = fun u ↦ (Real.exp (-a₁ * u) : ℂ) * (ϕ.twistSchwartz ha₁ : ℝ → ℂ) u := by
      ext u
      rw [hg_eq ha₁ u, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -a₁ * u + a₁ * u = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hfn]
    exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id))).mul (ϕ.twistSchwartz ha₁).smooth'
  have hderiv1 : ∀ {a : ℝ} (ha : a ∈ I) (u : ℝ),
      deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u =
        (Real.exp (a * u) : ℂ) * ((a : ℂ) * g u + deriv g u) := by
    intro a ha u
    have hfun : (ϕ.twistSchwartz ha : ℝ → ℂ) = fun v ↦ (Real.exp (a * v) : ℂ) * g v :=
      funext (hg_eq ha)
    rw [hfun]
    have hexp := hasDerivAt_ofReal_exp_mul a u
    have hg1 : HasDerivAt g (deriv g u) u :=
      (hg_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * g v)
        ((a : ℂ) * (Real.exp (a * u) : ℂ) * g u + (Real.exp (a * u) : ℂ) * deriv g u) u :=
      hexp.mul hg1
    rw [hprod.deriv]
    ring
  have hderiv2 : ∀ {a : ℝ} (ha : a ∈ I) (u : ℝ),
      deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u =
        (Real.exp (a * u) : ℂ) *
          (((a : ℂ) ^ 2) * g u + 2 * (a : ℂ) * deriv g u + deriv (deriv g) u) := by
    intro a ha u
    have hfun : deriv (ϕ.twistSchwartz ha : ℝ → ℂ) =
        fun v ↦ (Real.exp (a * v) : ℂ) * ((a : ℂ) * g v + deriv g v) :=
      funext (hderiv1 ha)
    rw [hfun]
    have hexp := hasDerivAt_ofReal_exp_mul a u
    have hg1 : HasDerivAt g (deriv g u) u :=
      (hg_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hg'smooth : ContDiff ℝ ∞ (deriv g) :=
      (contDiff_succ_iff_deriv (n := (∞ : WithTop ℕ∞))).mp hg_smooth |>.2.2
    have hg2 : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
      (hg'smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hcomb : HasDerivAt (fun v : ℝ ↦ (a : ℂ) * g v + deriv g v)
        ((a : ℂ) * deriv g u + deriv (deriv g) u) u :=
      (hg1.const_mul (a : ℂ)).add hg2
    have hprod : HasDerivAt (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * ((a : ℂ) * g v + deriv g v))
        ((a : ℂ) * (Real.exp (a * u) : ℂ) * ((a : ℂ) * g u + deriv g u) +
          (Real.exp (a * u) : ℂ) * ((a : ℂ) * deriv g u + deriv (deriv g) u)) u :=
      hexp.mul hcomb
    rw [hprod.deriv]
    ring
  have hpointwise : ∀ {a σ : ℝ} (ha : a ∈ I) (u : ℝ),
      (Real.exp (σ * u) : ℂ) *
          (((σ : ℂ) ^ 2) * g u + 2 * (σ : ℂ) * deriv g u + deriv (deriv g) u) =
        (Real.exp ((σ - a) * u) : ℂ) *
          (deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u +
            2 * ((σ - a : ℝ) : ℂ) * deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u +
            (((σ - a : ℝ) : ℂ) ^ 2) * (ϕ.twistSchwartz ha : ℝ → ℂ) u) := by
    intro a σ ha u
    rw [hderiv2 ha u, hderiv1 ha u, hg_eq ha u]
    have hexp : (Real.exp ((σ - a) * u) : ℂ) * (Real.exp (a * u) : ℂ) =
        (Real.exp (σ * u) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    calc (Real.exp (σ * u) : ℂ) *
          (((σ : ℂ) ^ 2) * g u + 2 * (σ : ℂ) * deriv g u + deriv (deriv g) u)
        = (Real.exp ((σ - a) * u) : ℂ) * (Real.exp (a * u) : ℂ) *
          (((σ : ℂ) ^ 2) * g u + 2 * (σ : ℂ) * deriv g u + deriv (deriv g) u) := by rw [hexp]
      _ = (Real.exp ((σ - a) * u) : ℂ) *
          ((Real.exp (a * u) : ℂ) *
            (((a : ℂ) ^ 2) * g u + 2 * (a : ℂ) * deriv g u + deriv (deriv g) u) +
            2 * ((σ - a : ℝ) : ℂ) * ((Real.exp (a * u) : ℂ) * ((a : ℂ) * g u + deriv g u)) +
            (((σ - a : ℝ) : ℂ) ^ 2) * ((Real.exp (a * u) : ℂ) * g u)) := by
        push_cast; ring
  let D : ℝ := |a₂ - a₁|
  let dom (a : ℝ) (ha : a ∈ I) (u : ℝ) : ℝ :=
    ‖deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u‖ +
      2 * D * ‖deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ +
      (D ^ 2 + 1) * ‖(ϕ.twistSchwartz ha : ℝ → ℂ) u‖
  have hdom_int : ∀ {a : ℝ} (ha : a ∈ I), Integrable (dom a ha) := fun ha ↦ by
    have h0 : Integrable (fun u ↦ ‖(ϕ.twistSchwartz ha : ℝ → ℂ) u‖) :=
      (ϕ.twistSchwartz ha).integrable.norm
    have h1 : Integrable (fun u ↦ ‖deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u‖) := by
      have hi : Integrable (⇑(SchwartzMap.derivCLM ℝ ℂ (ϕ.twistSchwartz ha))) volume :=
        (SchwartzMap.derivCLM ℝ ℂ (ϕ.twistSchwartz ha)).integrable
      simpa [SchwartzMap.derivCLM_apply] using hi.norm
    have h2 : Integrable (fun u ↦ ‖deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u‖) := by
      have hi : Integrable
          (⇑(SchwartzMap.derivCLM ℝ ℂ (SchwartzMap.derivCLM ℝ ℂ (ϕ.twistSchwartz ha)))) volume :=
        (SchwartzMap.derivCLM ℝ ℂ (SchwartzMap.derivCLM ℝ ℂ (ϕ.twistSchwartz ha))).integrable
      refine hi.norm.congr (.of_forall fun u ↦ ?_)
      dsimp only
      have heq : ⇑(SchwartzMap.derivCLM ℝ ℂ (ϕ.twistSchwartz ha)) =
          deriv (ϕ.twistSchwartz ha : ℝ → ℂ) := by
        ext v; exact SchwartzMap.derivCLM_apply ℝ (ϕ.twistSchwartz ha) v
      rw [SchwartzMap.derivCLM_apply, heq]
    exact (h2.add (h1.const_mul (2 * D))).add (h0.const_mul (D ^ 2 + 1))
  let C : ℝ := (∫ u, dom a₁ ha₁ u) + (∫ u, dom a₂ ha₂ u)
  refine ⟨C, fun σ hσ y ↦ ?_⟩
  have hσI : σ ∈ I := hsub hσ
  let ψ : 𝓢(ℝ, ℂ) := ϕ.twistSchwartz hσI
  let ψ'' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ (SchwartzMap.derivCLM ℝ ℂ ψ)
  have hfourier2 :
      -((y : ℂ) ^ 2) * (mellinSliceFourierCLE ψ : ℝ → ℂ) y =
        (mellinSliceFourierCLE ψ'' : ℝ → ℂ) y := by
    have hderiv_eq : ∀ f : 𝓢(ℝ, ℂ), LineDeriv.lineDerivOp (1 : ℝ) f =
        SchwartzMap.derivCLM ℝ ℂ f := fun f ↦ by
      ext u
      rw [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        fderiv_eq_smul_deriv, one_smul]
    have hstep : ∀ f : 𝓢(ℝ, ℂ),
        𝓕 ((SchwartzMap.derivCLM ℝ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-(y / (2 * Real.pi))) =
          -((y : ℂ) * Complex.I) * 𝓕 (f : ℝ → ℂ) (-(y / (2 * Real.pi))) := fun f ↦ by
      have hline := congrArg (fun h : 𝓢(ℝ, ℂ) ↦ (h : ℝ → ℂ) (-(y / (2 * Real.pi))))
        (SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ))
      rw [hderiv_eq] at hline
      change 𝓕 ((SchwartzMap.derivCLM ℝ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-(y / (2 * Real.pi))) = _ at hline
      rw [hline, _root_.smul_apply, smul_eq_mul,
        SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
          Function.HasTemperateGrowth (fun x : ℝ ↦ inner ℝ x (1 : ℝ))),
        Complex.real_smul]
      have hinner : inner ℝ (-(y / (2 * Real.pi))) (1 : ℝ) = -(y / (2 * Real.pi)) := by
        simp
      rw [hinner, SchwartzMap.fourier_coe, Complex.ofReal_neg, ← mul_assoc]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hcalc : (2 * (Real.pi : ℂ) * Complex.I) * -((y / (2 * Real.pi) : ℝ) : ℂ) =
          -((y : ℂ) * Complex.I) := by
        push_cast
        field_simp [hpi]
      rw [hcalc]
    rw [mellinSliceFourierCLE_apply, mellinSliceFourierCLE_apply]
    change -((y : ℂ) ^ 2) * 𝓕 (ψ : ℝ → ℂ) (-(y / (2 * Real.pi))) =
      𝓕 ((SchwartzMap.derivCLM ℝ ℂ (SchwartzMap.derivCLM ℝ ℂ ψ) : 𝓢(ℝ, ℂ)) : ℝ → ℂ)
        (-(y / (2 * Real.pi)))
    rw [hstep (SchwartzMap.derivCLM ℝ ℂ ψ), hstep ψ, ← mul_assoc]
    congr 1
    ring_nf
    simp [Complex.I_sq]
  have h1y2 : (1 + y ^ 2) * ‖mellinPosRealFun ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (∫ u : ℝ, ‖(ψ : ℝ → ℂ) u‖) + ∫ u : ℝ, ‖(ψ'' : ℝ → ℂ) u‖ := by
    rw [mellinPosRealFun_eq_sliceFourier ϕ hσI y]
    have h0_bound : ‖(mellinSliceFourierCLE ψ : ℝ → ℂ) y‖ ≤ ∫ u : ℝ, ‖(ψ : ℝ → ℂ) u‖ := by
      rw [mellinSliceFourierCLE_eq_integral]
      calc ‖∫ u : ℝ, Complex.exp ((u : ℂ) * ((y : ℂ) * Complex.I)) * (ψ : ℝ → ℂ) u‖
          ≤ ∫ u : ℝ, ‖Complex.exp ((u : ℂ) * ((y : ℂ) * Complex.I)) * (ψ : ℝ → ℂ) u‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ u : ℝ, ‖(ψ : ℝ → ℂ) u‖ := by
            congr 1; ext u
            rw [norm_mul, show (u : ℂ) * ((y : ℂ) * Complex.I) = ((u * y : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2_bound : y ^ 2 * ‖(mellinSliceFourierCLE ψ : ℝ → ℂ) y‖ ≤
        ∫ u : ℝ, ‖(ψ'' : ℝ → ℂ) u‖ := by
      have hnorm_eq : y ^ 2 * ‖(mellinSliceFourierCLE ψ : ℝ → ℂ) y‖ =
          ‖(mellinSliceFourierCLE ψ'' : ℝ → ℂ) y‖ := by
        rw [← hfourier2, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq, mellinSliceFourierCLE_eq_integral]
      calc ‖∫ u : ℝ, Complex.exp ((u : ℂ) * ((y : ℂ) * Complex.I)) * (ψ'' : ℝ → ℂ) u‖
          ≤ ∫ u : ℝ, ‖Complex.exp ((u : ℂ) * ((y : ℂ) * Complex.I)) * (ψ'' : ℝ → ℂ) u‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ u : ℝ, ‖(ψ'' : ℝ → ℂ) u‖ := by
            congr 1; ext u
            rw [norm_mul, show (u : ℂ) * ((y : ℂ) * Complex.I) = ((u * y : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith
  have hpt : ∀ u : ℝ, ‖(ψ : ℝ → ℂ) u‖ + ‖(ψ'' : ℝ → ℂ) u‖ ≤ dom a₁ ha₁ u + dom a₂ ha₂ u := by
    intro u
    have hdom_nonneg : ∀ {a : ℝ} (ha : a ∈ I), 0 ≤ dom a ha u := fun ha ↦ by
      dsimp [dom]; positivity
    have hcase : ∀ {a : ℝ} (ha : a ∈ I), (σ - a) * u ≤ 0 → |σ - a| ≤ D →
        ‖(ψ : ℝ → ℂ) u‖ + ‖(ψ'' : ℝ → ℂ) u‖ ≤ dom a ha u := by
      intro a ha hsign hdist
      have hexp_le : Real.exp ((σ - a) * u) ≤ 1 := Real.exp_le_one_iff.mpr hsign
      have hψ_le : ‖(ψ : ℝ → ℂ) u‖ ≤ ‖(ϕ.twistSchwartz ha : ℝ → ℂ) u‖ := by
        rw [ExpSchwartzPosReal.twistSchwartz_apply, ExpSchwartzPosReal.twistSchwartz_apply,
          norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (by linarith)
      have hψ''_eq : (ψ'' : ℝ → ℂ) u =
          (Real.exp ((σ - a) * u) : ℂ) *
            (deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u +
              2 * ((σ - a : ℝ) : ℂ) * deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u +
              (((σ - a : ℝ) : ℂ) ^ 2) * (ϕ.twistSchwartz ha : ℝ → ℂ) u) := by
        change deriv (deriv (ϕ.twistSchwartz hσI : ℝ → ℂ)) u = _
        rw [hderiv2 hσI u, hpointwise ha u]
      have hψ''_le : ‖(ψ'' : ℝ → ℂ) u‖ ≤
          ‖deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u‖ +
            2 * D * ‖deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ +
            D ^ 2 * ‖(ϕ.twistSchwartz ha : ℝ → ℂ) u‖ := by
        rw [hψ''_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have htri : ‖deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u +
            2 * ((σ - a : ℝ) : ℂ) * deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u +
            (((σ - a : ℝ) : ℂ) ^ 2) * (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ ≤
            ‖deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u‖ +
              2 * D * ‖deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ +
              D ^ 2 * ‖(ϕ.twistSchwartz ha : ℝ → ℂ) u‖ := by
          have h1 := norm_add_le
            (deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u +
              2 * ((σ - a : ℝ) : ℂ) * deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u)
            ((((σ - a : ℝ) : ℂ) ^ 2) * (ϕ.twistSchwartz ha : ℝ → ℂ) u)
          have h2 := norm_add_le
            (deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u)
            (2 * ((σ - a : ℝ) : ℂ) * deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u)
          have hnorm1 : ‖2 * ((σ - a : ℝ) : ℂ) * deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ ≤
              2 * D * ‖deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
            gcongr
          have hnorm2 : ‖(((σ - a : ℝ) : ℂ) ^ 2) * (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ ≤
              D ^ 2 * ‖(ϕ.twistSchwartz ha : ℝ → ℂ) u‖ := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            gcongr
          linarith
        calc Real.exp ((σ - a) * u) *
              ‖deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u +
                2 * ((σ - a : ℝ) : ℂ) * deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u +
                (((σ - a : ℝ) : ℂ) ^ 2) * (ϕ.twistSchwartz ha : ℝ → ℂ) u‖
            ≤ 1 * (‖deriv (deriv (ϕ.twistSchwartz ha : ℝ → ℂ)) u‖ +
                2 * D * ‖deriv (ϕ.twistSchwartz ha : ℝ → ℂ) u‖ +
                D ^ 2 * ‖(ϕ.twistSchwartz ha : ℝ → ℂ) u‖) :=
              mul_le_mul hexp_le htri (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      dsimp [dom]
      linarith
    have hdist1 : |σ - a₁| ≤ D := by
      dsimp [D]
      rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hdist2 : |σ - a₂| ≤ D := by
      dsimp [D]
      rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rcases le_total 0 u with hu | hu
      · exact (hcase ha₂ (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu) hdist2).trans
          (le_add_of_nonneg_left (hdom_nonneg ha₁))
      · exact (hcase ha₁ (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu) hdist1).trans
          (le_add_of_nonneg_right (hdom_nonneg ha₂))
    · rcases le_total 0 u with hu | hu
      · exact (hcase ha₁ (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu) hdist1).trans
          (le_add_of_nonneg_right (hdom_nonneg ha₂))
      · exact (hcase ha₂ (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu) hdist2).trans
          (le_add_of_nonneg_left (hdom_nonneg ha₁))
  have hint_bound : (∫ u : ℝ, ‖(ψ : ℝ → ℂ) u‖) + (∫ u : ℝ, ‖(ψ'' : ℝ → ℂ) u‖) ≤ C := by
    rw [← integral_add ψ.integrable.norm ψ''.integrable.norm]
    calc ∫ u : ℝ, (‖(ψ : ℝ → ℂ) u‖ + ‖(ψ'' : ℝ → ℂ) u‖)
        ≤ ∫ u : ℝ, (dom a₁ ha₁ u + dom a₂ ha₂ u) :=
          integral_mono (ψ.integrable.norm.add ψ''.integrable.norm)
            ((hdom_int ha₁).add (hdom_int ha₂)) hpt
      _ = C := integral_add (hdom_int ha₁) (hdom_int ha₂)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2), mul_comm]
  exact h1y2.trans hint_bound

/-- The Mellin transform $\mathcal{M}_{\mathbb{R}_{>0}} : \mathcal{S}_I(\mathbb{R}_{>0}) \to
\mathcal{AS}(C_I)$ for an open set `I ⊆ ℝ`. -/
def mellinPosReal (hI : IsOpen I) (ϕ : ExpSchwartzPosReal I) : AnalyticSchwartzStrip I where
  toFun := mellinPosRealFun ϕ
  eq_zero_of_notMem _ hs := mellinPosRealFun_of_notMem ϕ hs
  differentiableOn := differentiableOn_mellinPosRealFun hI ϕ
  slice_mem _ ha := ⟨mellinSliceFourierCLE (ϕ.twistSchwartz ha),
    fun y ↦ (mellinPosRealFun_eq_sliceFourier ϕ ha y).symm⟩
  vertical_decay _ _ hsub := vertical_decay_mellinPosRealFun ϕ hsub

@[simp, grind =]
theorem mellinPosReal_apply_of_mem (hI : IsOpen I) (ϕ : ExpSchwartzPosReal I)
    {s : ℂ} (hs : s.re ∈ I) :
    mellinPosReal hI ϕ s = ∫ t, ϕ t * (posRealVal t : ℂ) ^ s ∂posRealHaar :=
  mellinPosRealFun_of_mem ϕ hs

@[simp, grind =]
theorem sliceSchwartz_mellinPosReal (hI : IsOpen I) (ϕ : ExpSchwartzPosReal I)
    {a : ℝ} (ha : a ∈ I) :
    (mellinPosReal hI ϕ).sliceSchwartz ha = mellinSliceFourierCLE (ϕ.twistSchwartz ha) := by
  ext y
  rw [AnalyticSchwartzStrip.sliceSchwartz_apply]
  exact mellinPosRealFun_eq_sliceFourier ϕ ha y

/-- **Contour-shift independence of the inverse Mellin transform**: for a convex interval `I` and
`F : AnalyticSchwartzStrip I`, shifting the vertical contour between `a₁, a₂ ∈ I` yields the same
function on `ℝ≥0ˣ`. -/
theorem mellinPosRealInv_independent (hI_conv : Convex ℝ I) (F : AnalyticSchwartzStrip I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (u : ℝ) :
    (Real.exp (-a₁ * u) : ℂ) * (mellinSliceFourierCLE.symm (F.sliceSchwartz ha₁) : ℝ → ℂ) u =
      (Real.exp (-a₂ * u) : ℂ) * (mellinSliceFourierCLE.symm (F.sliceSchwartz ha₂) : ℝ → ℂ) u := by
  rw [mellinSliceFourierCLE_symm_eq_integral, mellinSliceFourierCLE_symm_eq_integral]
  let η : ℝ := a₁ - a₂
  let h : ℂ → ℂ := fun z ↦
    Complex.exp (-((u : ℂ) * ((a₁ : ℂ) + z * Complex.I))) * F ((a₁ : ℂ) + z * Complex.I)
  have hsub : Set.uIcc a₁ a₂ ⊆ I := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact hI_conv.ordConnected.out ha₁ ha₂ ⟨h1, h2⟩
    · exact hI_conv.ordConnected.out ha₂ ha₁ ⟨h2, h1⟩
  obtain ⟨C, hC⟩ := F.vertical_decay a₁ a₂ hsub
  have hmem_re : ∀ r ∈ Set.uIcc 0 η, a₁ - r ∈ Set.uIcc a₁ a₂ := fun r hr ↦ by
    rcases Set.mem_uIcc.mp hr with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  have hdiff : DifferentiableOn ℂ h (Set.univ ×ℂ Set.uIcc 0 η) := by
    have hmaps : MapsTo (fun z : ℂ ↦ (a₁ : ℂ) + z * Complex.I)
        (Set.univ ×ℂ Set.uIcc 0 η) (verticalStripSet I) := by
      intro z hz
      rw [Complex.mem_reProdIm] at hz
      have hre : ((a₁ : ℂ) + z * Complex.I).re = a₁ - z.im := by simp [sub_eq_add_neg]
      rw [mem_verticalStripSet_iff, hre]
      exact hsub (hmem_re z.im hz.2)
    have hlin : Differentiable ℂ (fun z : ℂ ↦ (a₁ : ℂ) + z * Complex.I) :=
      (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
    exact ((differentiable_const _).mul hlin).neg.cexp.differentiableOn.mul
      (F.differentiableOn.comp hlin.differentiableOn hmaps)
  let Mexp : ℝ := max (Real.exp (-u * a₁)) (Real.exp (-u * a₂))
  have hbound : ∀ t : ℝ, ∀ r ∈ Set.uIcc 0 η,
      ‖h ((t : ℂ) + (r : ℂ) * Complex.I)‖ ≤ (Mexp * max C 0) / (1 + t ^ 2) := by
    intro t r hr
    have harg : (a₁ : ℂ) + ((t : ℂ) + (r : ℂ) * Complex.I) * Complex.I =
        ((a₁ - r : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    dsimp [h]
    rw [harg, norm_mul, Complex.norm_exp]
    have hre_exp : (-((u : ℂ) * (((a₁ - r : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re =
        -u * (a₁ - r) := by
      simp [mul_add]
    rw [hre_exp]
    have hσ : a₁ - r ∈ Set.uIcc a₁ a₂ := hmem_re r hr
    have hexp_le : Real.exp (-u * (a₁ - r)) ≤ Mexp := by
      rcases le_total 0 (-u) with hu | hu
      · rcases Set.mem_uIcc.mp hσ with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hu)).trans (le_max_right _ _)
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hu)).trans (le_max_left _ _)
      · rcases Set.mem_uIcc.mp hσ with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1 hu)).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h2 hu)).trans (le_max_right _ _)
    have hF_le := (hC (a₁ - r) hσ t).trans
      (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
    have hMexp0 : 0 ≤ Mexp := le_trans (Real.exp_pos _).le (le_max_left _ _)
    rw [mul_div_assoc]
    exact mul_le_mul hexp_le hF_le (norm_nonneg _) hMexp0
  have hshift := Complex.integral_shift_im_of_differentiableOn hdiff hbound
  have hlhs : (Real.exp (-a₁ * u) : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.exp (-((u : ℂ) * ((y : ℂ) * Complex.I))) *
          (F.sliceSchwartz ha₁ : ℝ → ℂ) y) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, h (y : ℂ) := by
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    congr 1
    ext y
    rw [AnalyticSchwartzStrip.sliceSchwartz_apply, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add]
    dsimp [h]
    congr 2
    push_cast; ring
  have hrhs : (Real.exp (-a₂ * u) : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.exp (-((u : ℂ) * ((y : ℂ) * Complex.I))) *
          (F.sliceSchwartz ha₂ : ℝ → ℂ) y) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, h ((y : ℂ) + (η : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    congr 1
    ext y
    rw [AnalyticSchwartzStrip.sliceSchwartz_apply, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add]
    dsimp [h]
    have harg : (a₁ : ℂ) + ((y : ℂ) + (η : ℂ) * Complex.I) * Complex.I =
        (a₂ : ℂ) + (y : ℂ) * Complex.I := by
      dsimp [η]; push_cast; ring_nf; simp [Complex.I_sq]
    rw [harg]
    congr 2
    push_cast; ring
  rw [hlhs, hrhs, hshift]

/-- The inverse Mellin transform $\mathcal{M}_{\mathbb{R}_{>0}}^{-1} : \mathcal{AS}(C_I) \to
\mathcal{S}_I(\mathbb{R}_{>0})$ for a nonempty convex interval `I ⊆ ℝ`. -/
def mellinPosRealInv (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (F : AnalyticSchwartzStrip I) : ExpSchwartzPosReal I where
  toFun t :=
    let a₀ := hI_nonempty.some
    let ha₀ := hI_nonempty.some_mem
    (Real.exp (-a₀ * posRealLog t) : ℂ) *
      (mellinSliceFourierCLE.symm (F.sliceSchwartz ha₀) : ℝ → ℂ) (posRealLog t)
  twist_mem a ha := by
    refine ⟨mellinSliceFourierCLE.symm (F.sliceSchwartz ha), fun u ↦ ?_⟩
    simp only [posRealLog_posRealExp]
    rw [mellinPosRealInv_independent hI_conv F hI_nonempty.some_mem ha u, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : a * u + -a * u = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]

@[simp, grind =]
theorem twistSchwartz_mellinPosRealInv (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (F : AnalyticSchwartzStrip I) {a : ℝ} (ha : a ∈ I) :
    (mellinPosRealInv hI_nonempty hI_conv F).twistSchwartz ha =
      mellinSliceFourierCLE.symm (F.sliceSchwartz ha) := by
  ext u
  rw [ExpSchwartzPosReal.twistSchwartz_apply]
  change (Real.exp (a * u) : ℂ) * ((Real.exp (-hI_nonempty.some * posRealLog (posRealExp u)) : ℂ) *
    (mellinSliceFourierCLE.symm (F.sliceSchwartz hI_nonempty.some_mem) : ℝ → ℂ)
      (posRealLog (posRealExp u))) = _
  rw [posRealLog_posRealExp, mellinPosRealInv_independent hI_conv F hI_nonempty.some_mem ha u,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have h0 : a * u + -a * u = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Integrability of `t ↦ ϕ t * t^s` against `posRealHaar` for `s.re ∈ I`. -/
theorem integrable_mellinPosReal_integrand (hI_nonempty : I.Nonempty)
    (ϕ : ExpSchwartzPosReal I) {s : ℂ} (hs : s.re ∈ I) :
    Integrable (fun t ↦ ϕ t * (posRealVal t : ℂ) ^ s) posRealHaar := by
  rw [integrable_posRealHaar_iff_exp]
  have hnorm : ∀ u : ℝ, ‖ϕ (posRealExp u) * (posRealVal (posRealExp u) : ℂ) ^ s‖ =
      ‖(ϕ.twistSchwartz hs : ℝ → ℂ) u‖ := fun u ↦ by
    rw [ExpSchwartzPosReal.twistSchwartz_apply, posRealVal_posRealExp, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos u), ← Real.exp_mul, mul_comm u s.re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  have hcont : Continuous (fun u : ℝ ↦
      ϕ (posRealExp u) * (posRealVal (posRealExp u) : ℂ) ^ s) :=
    ((ϕ.continuous hI_nonempty).comp continuous_posRealExp).mul
      (Continuous.cpow (Complex.continuous_ofReal.comp
        (continuous_posRealVal.comp continuous_posRealExp)) continuous_const
        fun u ↦ Or.inl (by
          rw [posRealVal_posRealExp, Complex.ofReal_re]
          exact Real.exp_pos u))
  exact (ϕ.twistSchwartz hs).integrable.norm.mono' hcont.aestronglyMeasurable
    (.of_forall fun u ↦ (hnorm u).le)

/-- `mellinPosReal` as a `ℂ`-linear map. -/
def mellinPosRealLM (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) :
    ExpSchwartzPosReal I →ₗ[ℂ] AnalyticSchwartzStrip I where
  toFun := mellinPosReal hI_open
  map_add' ϕ₁ ϕ₂ := by
    ext s
    by_cases hs : s.re ∈ I
    · change mellinPosReal hI_open (ϕ₁ + ϕ₂) s =
        mellinPosReal hI_open ϕ₁ s + mellinPosReal hI_open ϕ₂ s
      rw [mellinPosReal_apply_of_mem hI_open _ hs, mellinPosReal_apply_of_mem hI_open _ hs,
        mellinPosReal_apply_of_mem hI_open _ hs]
      have h1 := integrable_mellinPosReal_integrand hI_nonempty ϕ₁ hs
      have h2 := integrable_mellinPosReal_integrand hI_nonempty ϕ₂ hs
      simpa [add_mul] using integral_add h1 h2
    · change mellinPosRealFun (ϕ₁ + ϕ₂) s = mellinPosRealFun ϕ₁ s + mellinPosRealFun ϕ₂ s
      simp [mellinPosRealFun_of_notMem _ hs]
  map_smul' c ϕ := by
    ext s
    by_cases hs : s.re ∈ I
    · change mellinPosReal hI_open (c • ϕ) s = c * mellinPosReal hI_open ϕ s
      rw [mellinPosReal_apply_of_mem hI_open _ hs, mellinPosReal_apply_of_mem hI_open _ hs]
      simpa [mul_assoc] using integral_const_mul c (fun t ↦ ϕ t * (posRealVal t : ℂ) ^ s)
    · change mellinPosRealFun (c • ϕ) s = c * mellinPosRealFun ϕ s
      simp [mellinPosRealFun_of_notMem _ hs]

/-- `mellinPosRealInv` as a `ℂ`-linear map. -/
def mellinPosRealInvLM (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I) :
    AnalyticSchwartzStrip I →ₗ[ℂ] ExpSchwartzPosReal I where
  toFun := mellinPosRealInv hI_nonempty hI_conv
  map_add' F₁ F₂ := by
    ext t
    have hslice : (F₁ + F₂).sliceSchwartz hI_nonempty.some_mem =
        F₁.sliceSchwartz hI_nonempty.some_mem + F₂.sliceSchwartz hI_nonempty.some_mem := by
      ext y
      simp only [AnalyticSchwartzStrip.sliceSchwartz_apply, AnalyticSchwartzStrip.add_apply,
        _root_.add_apply]
    change (Real.exp (-hI_nonempty.some * posRealLog t) : ℂ) *
        (mellinSliceFourierCLE.symm ((F₁ + F₂).sliceSchwartz hI_nonempty.some_mem) : ℝ → ℂ)
          (posRealLog t) =
      (Real.exp (-hI_nonempty.some * posRealLog t) : ℂ) *
          (mellinSliceFourierCLE.symm (F₁.sliceSchwartz hI_nonempty.some_mem) : ℝ → ℂ)
            (posRealLog t) +
        (Real.exp (-hI_nonempty.some * posRealLog t) : ℂ) *
          (mellinSliceFourierCLE.symm (F₂.sliceSchwartz hI_nonempty.some_mem) : ℝ → ℂ)
            (posRealLog t)
    rw [hslice, map_add]
    exact mul_add _ _ _
  map_smul' c F := by
    ext t
    have hslice : (c • F).sliceSchwartz hI_nonempty.some_mem =
        c • F.sliceSchwartz hI_nonempty.some_mem := by
      ext y
      simp only [AnalyticSchwartzStrip.sliceSchwartz_apply, AnalyticSchwartzStrip.smul_apply,
        _root_.smul_apply, smul_eq_mul]
    change (Real.exp (-hI_nonempty.some * posRealLog t) : ℂ) *
        (mellinSliceFourierCLE.symm ((c • F).sliceSchwartz hI_nonempty.some_mem) : ℝ → ℂ)
          (posRealLog t) =
      c * ((Real.exp (-hI_nonempty.some * posRealLog t) : ℂ) *
        (mellinSliceFourierCLE.symm (F.sliceSchwartz hI_nonempty.some_mem) : ℝ → ℂ) (posRealLog t))
    rw [hslice, map_smul]
    change _ * (c * _) = _
    ring

theorem continuous_mellinPosRealLM (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) :
    Continuous (mellinPosRealLM hI_open hI_nonempty) := by
  rw [AnalyticSchwartzStrip.continuous_linearMap_iff]
  intro a ha
  let rhs : ExpSchwartzPosReal I →L[ℂ] 𝓢(ℝ, ℂ) :=
    mellinSliceFourierCLE.toContinuousLinearMap.comp (ExpSchwartzPosReal.twistCLM I ha)
  have heq : ⇑((AnalyticSchwartzStrip.sliceLinearMap I ha).comp
      (mellinPosRealLM hI_open hI_nonempty)) = ⇑rhs := by
    ext ϕ y
    change ((mellinPosReal hI_open ϕ).sliceSchwartz ha : ℝ → ℂ) y = (rhs ϕ : ℝ → ℂ) y
    rw [sliceSchwartz_mellinPosReal]
    rfl
  rw [heq]
  exact rhs.continuous

theorem continuous_mellinPosRealInvLM (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I) :
    Continuous (mellinPosRealInvLM hI_nonempty hI_conv) := by
  rw [ExpSchwartzPosReal.continuous_linearMap_iff]
  intro a ha
  let rhs : AnalyticSchwartzStrip I →L[ℂ] 𝓢(ℝ, ℂ) :=
    mellinSliceFourierCLE.symm.toContinuousLinearMap.comp (AnalyticSchwartzStrip.sliceCLM I ha)
  have heq : ⇑((ExpSchwartzPosReal.twistLinearMap I ha).comp
      (mellinPosRealInvLM hI_nonempty hI_conv)) = ⇑rhs := by
    ext F u
    change ((mellinPosRealInv hI_nonempty hI_conv F).twistSchwartz ha : ℝ → ℂ) u =
      (rhs F : ℝ → ℂ) u
    rw [twistSchwartz_mellinPosRealInv]
    rfl
  rw [heq]
  exact rhs.continuous

/-- **Mellin transform linear topological isomorphism on $\mathbb{R}_{>0}$** (Proposition D.3.2.5 /
Section 4.4.1): for any nonempty open convex interval `I ⊆ ℝ`,
`mellinPosRealCLE` is a `ℂ`-linear topological isomorphism
`ExpSchwartzPosReal I ≃L[ℂ] AnalyticSchwartzStrip I`. -/
def mellinPosRealCLE (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I) :
    ExpSchwartzPosReal I ≃L[ℂ] AnalyticSchwartzStrip I where
  toLinearMap := mellinPosRealLM hI_open hI_nonempty
  invFun := mellinPosRealInvLM hI_nonempty hI_conv
  left_inv ϕ := by
    let a := hI_nonempty.some
    have ha : a ∈ I := hI_nonempty.some_mem
    ext t
    have htw :
        (mellinPosRealInv hI_nonempty hI_conv (mellinPosReal hI_open ϕ)).twistSchwartz ha =
          ϕ.twistSchwartz ha := by
      rw [twistSchwartz_mellinPosRealInv, sliceSchwartz_mellinPosReal,
        ContinuousLinearEquiv.symm_apply_apply]
    have hu := congrArg (fun ψ : 𝓢(ℝ, ℂ) ↦ (ψ : ℝ → ℂ) (posRealLog t)) htw
    simp only [ExpSchwartzPosReal.twistSchwartz_apply, posRealExp_posRealLog] at hu
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hu
  right_inv F := by
    ext s
    by_cases hs : s.re ∈ I
    · have hsl : (mellinPosReal hI_open (mellinPosRealInv hI_nonempty hI_conv F)).sliceSchwartz hs =
          F.sliceSchwartz hs := by
        rw [sliceSchwartz_mellinPosReal, twistSchwartz_mellinPosRealInv,
          ContinuousLinearEquiv.apply_symm_apply]
      have hy := congrArg (fun ψ : 𝓢(ℝ, ℂ) ↦ (ψ : ℝ → ℂ) s.im) hsl
      simp only [AnalyticSchwartzStrip.sliceSchwartz_apply, Complex.re_add_im] at hy
      exact hy
    · change mellinPosRealFun (mellinPosRealInv hI_nonempty hI_conv F) s = F.toFun s
      rw [F.eq_zero_of_notMem s hs, mellinPosRealFun_of_notMem _ hs]
  continuous_toFun := continuous_mellinPosRealLM hI_open hI_nonempty
  continuous_invFun := continuous_mellinPosRealInvLM hI_nonempty hI_conv

@[simp, grind =]
theorem mellinPosRealCLE_apply_of_mem (hI_open : IsOpen I) (hI_nonempty : I.Nonempty)
    (hI_conv : Convex ℝ I) (ϕ : ExpSchwartzPosReal I) {s : ℂ} (hs : s.re ∈ I) :
    mellinPosRealCLE hI_open hI_nonempty hI_conv ϕ s =
      ∫ t, ϕ t * (posRealVal t : ℂ) ^ s ∂posRealHaar :=
  mellinPosRealFun_of_mem ϕ hs

theorem mellinPosRealCLE_apply_of_notMem (hI_open : IsOpen I) (hI_nonempty : I.Nonempty)
    (hI_conv : Convex ℝ I) (ϕ : ExpSchwartzPosReal I) {s : ℂ} (hs : s.re ∉ I) :
    mellinPosRealCLE hI_open hI_nonempty hI_conv ϕ s = 0 :=
  mellinPosRealFun_of_notMem ϕ hs

/-! ### Equivariance properties of $\mathcal{M}_{\mathbb{R}_{>0}}$ -/

/-- **Left translation equivariance of $\mathcal{M}_{\mathbb{R}_{>0}}$**:
left translation by `q ∈ ℝ≥0ˣ` (`L_q ϕ(t) = ϕ(q⁻¹ t)`) intertwines under `mellinPosRealCLE` with
multiplication by `q^s`. -/
theorem mellinPosRealCLE_translate (hI_open : IsOpen I) (hI_nonempty : I.Nonempty)
    (hI_conv : Convex ℝ I) (q : ℝ≥0ˣ) (ϕ : ExpSchwartzPosReal I) :
    mellinPosRealCLE hI_open hI_nonempty hI_conv (ExpSchwartzPosReal.translateCLE I q ϕ) =
      AnalyticSchwartzStrip.mulCpowCLE I q (mellinPosRealCLE hI_open hI_nonempty hI_conv ϕ) := by
  ext s
  change mellinPosRealCLE hI_open hI_nonempty hI_conv (ExpSchwartzPosReal.translateCLE I q ϕ) s =
    AnalyticSchwartzStrip.mulCpowCLE I q (mellinPosRealCLE hI_open hI_nonempty hI_conv ϕ) s
  by_cases hs : s.re ∈ I
  · rw [mellinPosRealCLE_apply_of_mem hI_open hI_nonempty hI_conv _ hs,
      AnalyticSchwartzStrip.mulCpowCLE_apply,
      mellinPosRealCLE_apply_of_mem hI_open hI_nonempty hI_conv _ hs]
    have hshift : ∫ t, ϕ (q⁻¹ * t) * (posRealVal t : ℂ) ^ s ∂posRealHaar =
        ∫ t, ϕ (q⁻¹ * (q * t)) * (posRealVal (q * t) : ℂ) ^ s ∂posRealHaar :=
      (MeasureTheory.integral_mul_left_eq_self
        (fun t ↦ ϕ (q⁻¹ * t) * (posRealVal t : ℂ) ^ s) q).symm
    change ∫ t, ϕ (q⁻¹ * t) * (posRealVal t : ℂ) ^ s ∂posRealHaar = _
    rw [hshift]
    have hfun : (fun t : ℝ≥0ˣ ↦ ϕ (q⁻¹ * (q * t)) * (posRealVal (q * t) : ℂ) ^ s) =
        fun t ↦ (posRealVal q : ℂ) ^ s * (ϕ t * (posRealVal t : ℂ) ^ s) := by
      ext t
      rw [inv_mul_cancel_left, posRealVal_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (posRealVal_pos q).le (posRealVal_pos t).le s]
      ring
    rw [hfun, integral_const_mul]
  · rw [mellinPosRealCLE_apply_of_notMem hI_open hI_nonempty hI_conv _ hs,
      AnalyticSchwartzStrip.mulCpowCLE_apply,
      mellinPosRealCLE_apply_of_notMem hI_open hI_nonempty hI_conv _ hs, mul_zero]

/-- Specialization of `mellinPosRealCLE_translate` to `q⁻¹`: left translation by `q⁻¹` intertwines
with multiplication by `q^{-s}` (Section 4.4.1, item (4)). -/
theorem mellinPosRealCLE_translate_inv (hI_open : IsOpen I) (hI_nonempty : I.Nonempty)
    (hI_conv : Convex ℝ I) (q : ℝ≥0ˣ) (ϕ : ExpSchwartzPosReal I) (s : ℂ) :
    mellinPosRealCLE hI_open hI_nonempty hI_conv (ExpSchwartzPosReal.translateCLE I q⁻¹ ϕ) s =
      (posRealVal q : ℂ) ^ (-s) * mellinPosRealCLE hI_open hI_nonempty hI_conv ϕ s := by
  rw [mellinPosRealCLE_translate hI_open hI_nonempty hI_conv q⁻¹ ϕ,
    AnalyticSchwartzStrip.mulCpowCLE_inv_apply]

/-- **Unitary power twist equivariance of $\mathcal{M}_{\mathbb{R}_{>0}}$**:
multiplying `ϕ` by `t^{i x₀}` intertwines under `mellinPosRealCLE` with vertical imaginary shift
`F(s) ↦ F(s + i x₀)`. -/
theorem mellinPosRealCLE_mulUnitary (hI_open : IsOpen I) (hI_nonempty : I.Nonempty)
    (hI_conv : Convex ℝ I) (x₀ : ℝ) (ϕ : ExpSchwartzPosReal I) :
    mellinPosRealCLE hI_open hI_nonempty hI_conv (ExpSchwartzPosReal.mulUnitaryCLE I x₀ ϕ) =
      AnalyticSchwartzStrip.shiftImCLE I x₀ (mellinPosRealCLE hI_open hI_nonempty hI_conv ϕ) := by
  ext s
  change mellinPosRealCLE hI_open hI_nonempty hI_conv (ExpSchwartzPosReal.mulUnitaryCLE I x₀ ϕ) s =
    AnalyticSchwartzStrip.shiftImCLE I x₀ (mellinPosRealCLE hI_open hI_nonempty hI_conv ϕ) s
  by_cases hs : s.re ∈ I
  · have hs' : (s + (x₀ : ℂ) * Complex.I).re ∈ I := by simpa using hs
    rw [mellinPosRealCLE_apply_of_mem hI_open hI_nonempty hI_conv _ hs,
      AnalyticSchwartzStrip.shiftImCLE_apply,
      mellinPosRealCLE_apply_of_mem hI_open hI_nonempty hI_conv _ hs']
    congr 1
    ext t
    simp only [ExpSchwartzPosReal.mulUnitaryCLE_apply]
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t))]
    ring
  · have hs' : (s + (x₀ : ℂ) * Complex.I).re ∉ I := by simpa using hs
    rw [mellinPosRealCLE_apply_of_notMem hI_open hI_nonempty hI_conv _ hs,
      AnalyticSchwartzStrip.shiftImCLE_apply,
      mellinPosRealCLE_apply_of_notMem hI_open hI_nonempty hI_conv _ hs']

/-- Non-vacuity witness: the Mellin transform of `logGaussian univ` at `s = 0` is `√π ≠ 0`. -/
theorem mellinPosRealCLE_logGaussian_zero :
    mellinPosRealCLE isOpen_univ Set.univ_nonempty convex_univ
      (ExpSchwartzPosReal.logGaussian Set.univ) 0 = (Real.sqrt Real.pi : ℂ) := by
  rw [mellinPosRealCLE_apply_of_mem isOpen_univ Set.univ_nonempty convex_univ _ (Set.mem_univ _),
    integral_posRealHaar_eq_integral_exp]
  simp only [ExpSchwartzPosReal.logGaussian_apply, posRealLog_posRealExp, Complex.cpow_zero,
    mul_one]
  have hreal : (fun u : ℝ ↦ Complex.exp (-((u : ℂ) ^ 2))) =
      fun u : ℝ ↦ ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) := by
    ext u
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hreal, integral_complex_ofReal]
  congr 1
  simpa [neg_mul, one_mul] using integral_gaussian (1 : ℝ)

theorem mellinPosRealCLE_logGaussian_ne_zero :
    mellinPosRealCLE isOpen_univ Set.univ_nonempty convex_univ
      (ExpSchwartzPosReal.logGaussian Set.univ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun F : AnalyticSchwartzStrip Set.univ ↦ F 0) h
  rw [mellinPosRealCLE_logGaussian_zero, AnalyticSchwartzStrip.zero_apply] at h0
  have hpos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  exact hpos.ne' (Complex.ofReal_eq_zero.mp h0)

end MellinIsomorphism

end MeasureTheory
