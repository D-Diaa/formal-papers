/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import PaperLib.Analysis.Spectral.SteepestDescentWeylCore.FokasItsKitaev

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures

/-!
# Complex Equilibrium $g$-Function, Deift--Zhou Lens Opening, and Global Parametrix

Complex equilibrium $g$-function on canonical `MeasureTheory.logPotential`, boundary jumps across
$\mathbb{R}$, normalization at $\infty$, the Deift--Zhou first transformation $Y \mapsto T$, the
exact $3$-matrix LDU lens-opening factorization with Cauchy--Riemann exponential decay, and the
exact single-cut global parametrix $P^{(\infty)}$ on $\mathbb{C} \setminus [a, b]$, all proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RiemannHilbert.eqGFunction`: complex equilibrium $g$-function
  $g_\mu(z) = \int_{\mathbb{R}} \log(z - t)\,d\mu(t)$.
* `PaperLib.RiemannHilbert.sigmaThreeExp`: diagonal Pauli exponential
  $e^{\alpha \sigma_3} = \mathrm{diag}(e^\alpha, e^{-\alpha})$.
* `PaperLib.RiemannHilbert.deiftZhouT`: Deift--Zhou first transformation $Y \mapsto T$.
* `PaperLib.RiemannHilbert.lensUpperJump`, `PaperLib.RiemannHilbert.lensGlobalJump`,
  `PaperLib.RiemannHilbert.lensBandJump`: the three $2 \times 2$ lens-opening jump matrices.
* `PaperLib.RiemannHilbert.globalParametrixBeta`, `PaperLib.RiemannHilbert.globalParametrix`:
  single-cut fourth-root factor and exact global parametrix $P^{(\infty)}$ on
  $\mathbb{C} \setminus [a, b]$.

## Main results

* `PaperLib.RiemannHilbert.integrable_log_sub_of_slit`,
  `PaperLib.RiemannHilbert.re_eqGFunction_eq_neg_logPotential`,
  `PaperLib.RiemannHilbert.im_eqGFunction_eq_integral_arg`,
  `PaperLib.RiemannHilbert.eqGFunction_conj`,
  `PaperLib.RiemannHilbert.hasDerivAt_eqGFunction`,
  `PaperLib.RiemannHilbert.differentiableOn_eqGFunction`: integrability, potential bridge,
  Schwarz reflection, Stieltjes derivative, and holomorphy of $g_\mu$.
* `PaperLib.RiemannHilbert.tendsto_eqGFunction_sub_conj_of_noAtoms`,
  `PaperLib.RiemannHilbert.tendsto_eqGFunction_sub_conj_of_gt`,
  `PaperLib.RiemannHilbert.tendsto_eqGFunction_sub_conj_of_lt`,
  `PaperLib.RiemannHilbert.tendsto_exp_eqGFunction_sub_conj_of_notMem`,
  `PaperLib.RiemannHilbert.tendsto_eqGFunction_add_conj`,
  `PaperLib.RiemannHilbert.tendsto_eqGFunction_sub_log_cocompact`,
  `PaperLib.RiemannHilbert.tendsto_eqGFunction_sub_log_of_tendsto_abs_im`,
  `PaperLib.RiemannHilbert.tendsto_exp_mul_eqGFunction_mul_inv_pow_cocompact`: boundary jumps,
  boundary sums, and normalization at $\infty$.
* `PaperLib.RiemannHilbert.deiftZhouT_jump_factor`,
  `PaperLib.RiemannHilbert.lensBandJump_eq_lensUpperJump_mul`,
  `PaperLib.RiemannHilbert.exists_re_lt_zero_upper_lens`,
  `PaperLib.RiemannHilbert.tendsto_lensUpperJump_atTop_one`,
  `PaperLib.RiemannHilbert.exists_tendsto_lensUpperJump_upper_lens`,
  `PaperLib.RiemannHilbert.not_tendsto_lensUpperJump_atTop_one_of_re_pos`: jump conjugation,
  LDU lens-opening factorization, exponential lens decay, and sign sharpness.
* `PaperLib.RiemannHilbert.det_globalParametrix`,
  `PaperLib.RiemannHilbert.differentiableOn_globalParametrix`,
  `PaperLib.RiemannHilbert.tendsto_globalParametrix_atTop`,
  `PaperLib.RiemannHilbert.tendsto_globalParametrix_jump`: unit determinant, holomorphy,
  normalization at $\infty$, and exact band jump of $P^{(\infty)}$.

## References

* P. Deift, *Orthogonal Polynomials and Random Matrices: A Riemann-Hilbert Approach*, Courant
  Lecture Notes in Mathematics, vol. 3, AMS, 2000, doi:10.1090/cln/003.
* P. Deift, T. Kriecherbauer, K. T.-R. McLaughlin, S. Venakides, and X. Zhou, *Uniform
  asymptotics for polynomials orthogonal with respect to varying exponential weights and
  applications to universality questions in random matrix theory*, Comm. Pure Appl. Math. 52
  (1999), no. 11, 1335--1425, doi:10.1002/(sici)1097-0312(199911)52:11<1335::aid-cpa1>3.0.co;2-1.
* R. Killip and B. Simon, *Sum rules for Jacobi matrices and their applications to spectral
  theory*, Ann. of Math. (2) 158 (2003), no. 1, 253--321, doi:10.4007/annals.2003.158.253.
* B. Simon, *Orthogonal Polynomials on the Unit Circle*, AMS Colloquium Publications, vol. 54,
  AMS, 2005, doi:10.1090/coll/054.2.
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open RiemannHilbert (fokasItsKitaevJump fokasItsKitaevJump_def)
open scoped BigOperators Matrix Topology

namespace PaperLib.RiemannHilbert

/-! ### Part 1: Complex Equilibrium $g$-Function on Canonical `MeasureTheory.logPotential` -/

/-- The complex equilibrium $g$-function $g(z) = \int_{\mathbb{R}} \log(z - t)\,d\mu(t)$. -/
def eqGFunction (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.log (z - (t : ℂ)) ∂μ

/-- Definitional unfolding of `PaperLib.RiemannHilbert.eqGFunction`. -/
theorem eqGFunction_def (μ : Measure ℝ) (z : ℂ) :
    eqGFunction μ z = ∫ t : ℝ, Complex.log (z - (t : ℂ)) ∂μ := by rfl

/-- The $g$-function of the zero measure vanishes identically. -/
@[simp, grind =]
theorem eqGFunction_zero (z : ℂ) : eqGFunction 0 z = 0 := by simp [eqGFunction_def]

private lemma sub_ofReal_mem_slitPlane {a b : ℝ} {z : ℂ} (hz : z.im ≠ 0 ∨ b < z.re)
    {t : ℝ} (ht : t ∈ Icc a b) : z - (t : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with him | hre
  · exact Or.inr (by simpa using him)
  · exact Or.inl (by simp; linarith [ht.2])

/-- For a finite measure $\mu$ supported on $[a, b]$ and $z \in \mathbb{C} \setminus (-\infty, b]$,
the integrand $t \mapsto \log(z - t)$ is $\mu$-integrable. -/
theorem integrable_log_sub_of_slit {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : z.im ≠ 0 ∨ b < z.re) :
    Integrable (fun t : ℝ ↦ Complex.log (z - (t : ℂ))) μ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.log (z - (t : ℂ))) (Icc a b) := fun t ht ↦
    ((continuous_const.sub Complex.continuous_ofReal).continuousAt.clog
      (sub_ofReal_mem_slitPlane hz ht)).continuousWithinAt
  have hint := hcont.integrableOn_compact isCompact_Icc (μ := μ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ)] at hint

/-- Canonical bridge to `MeasureTheory.logPotential`:
$\mathrm{Re}\, g(z) = -U^\mu(z)$ off $(-\infty, b]$ for compactly supported finite measures. -/
theorem re_eqGFunction_eq_neg_logPotential {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : z.im ≠ 0 ∨ b < z.re) :
    (eqGFunction μ z).re = -MeasureTheory.logPotential μ z := by
  have hint := integrable_log_sub_of_slit hμ hz
  rw [eqGFunction_def, MeasureTheory.logPotential_def, integral_neg, neg_neg]
  simpa [Complex.reCLM_apply, Complex.log_re] using (Complex.reCLM.integral_comp_comm hint).symm

/-- Imaginary part formula: $\mathrm{Im}\, g(z) = \int_{\mathbb{R}} \arg(z - t)\,d\mu(t)$. -/
theorem im_eqGFunction_eq_integral_arg {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : z.im ≠ 0 ∨ b < z.re) :
    (eqGFunction μ z).im = ∫ t : ℝ, (z - (t : ℂ)).arg ∂μ := by
  have hint := integrable_log_sub_of_slit hμ hz
  rw [eqGFunction_def]
  simpa [Complex.imCLM_apply, Complex.log_im] using (Complex.imCLM.integral_comp_comm hint).symm

/-- Schwarz reflection symmetry $g(\bar{z}) = \overline{g(z)}$ on
$\mathbb{C} \setminus (-\infty, b]$. -/
theorem eqGFunction_conj {μ : Measure ℝ} {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : z.im ≠ 0 ∨ b < z.re) :
    eqGFunction μ (starRingEnd ℂ z) = starRingEnd ℂ (eqGFunction μ z) := by
  rw [eqGFunction_def, eqGFunction_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.mpr hμ] with t ht
  have hslit := sub_ofReal_mem_slitPlane hz ht
  have harg : (z - (t : ℂ)).arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)).ne
  have hconj : starRingEnd ℂ (z - (t : ℂ)) = starRingEnd ℂ z - (t : ℂ) := by simp
  rw [← hconj, Complex.log_conj (z - (t : ℂ)) harg]

/-- Complex differentiability of `eqGFunction μ` on $\mathbb{C} \setminus (-\infty, b]$:
its derivative is the Stieltjes transform $\int_{\mathbb{R}} (z - t)^{-1}\,d\mu(t)$. -/
theorem hasDerivAt_eqGFunction {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : z.im ≠ 0 ∨ b < z.re) :
    HasDerivAt (eqGFunction μ) (∫ t : ℝ, (z - (t : ℂ))⁻¹ ∂μ) z := by
  have hball : ∃ r > 0, ∀ w ∈ Metric.ball z r,
      (w.im ≠ 0 ∨ b < w.re) ∧ ∀ t ∈ Icc a b, r ≤ ‖w - (t : ℂ)‖ := by
    rcases hz with him | hre
    · refine ⟨|z.im| / 2, half_pos (abs_pos.mpr him), fun w hw ↦ ?_⟩
      have h1 : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
      have h2 : ‖w - z‖ < |z.im| / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h3 : |z.im| ≤ |w.im| + |w.im - z.im| := by
        simpa [sub_add_cancel, abs_sub_comm] using abs_add_le w.im (z.im - w.im)
      have hwim : |z.im| / 2 < |w.im| := by linarith
      refine ⟨Or.inl fun h0 ↦ by rw [h0, abs_zero] at hwim; linarith [abs_pos.mpr him],
        fun t _ ↦ ?_⟩
      exact hwim.le.trans (by simpa using Complex.abs_im_le_norm (w - (t : ℂ)))
    · refine ⟨(z.re - b) / 2, half_pos (sub_pos.mpr hre), fun w hw ↦ ?_⟩
      have h1 : |w.re - z.re| ≤ ‖w - z‖ := by simpa using Complex.abs_re_le_norm (w - z)
      have h2 : ‖w - z‖ < (z.re - b) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h3 : -(z.re - b) / 2 < w.re - z.re := by linarith [(abs_lt.mp (h1.trans_lt h2)).1]
      refine ⟨Or.inr (by linarith), fun t ht ↦ ?_⟩
      have hle : (w - (t : ℂ)).re ≤ ‖w - (t : ℂ)‖ := Complex.re_le_norm _
      simp only [sub_re, ofReal_re] at hle; linarith [ht.2]
  obtain ⟨r, hr, hbr⟩ := hball
  have hmem : ∀ᵐ t ∂μ, t ∈ Icc a b := mem_ae_iff.mpr hμ
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) μ := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) (Icc a b) := fun t ht ↦
      ((continuous_const.sub Complex.continuous_ofReal).continuousAt.inv₀
        (Complex.slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz ht))).continuousWithinAt
    have hint := hcont.integrableOn_compact isCompact_Icc (μ := μ)
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hint
    exact hint.aestronglyMeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z r)
    (F := fun w (t : ℝ) ↦ Complex.log (w - (t : ℂ))) (F' := fun w (t : ℝ) ↦ (w - (t : ℂ))⁻¹)
    (Metric.ball_mem_nhds z hr)
    (Eventually.mono (Metric.ball_mem_nhds z hr) fun w hw ↦
      (integrable_log_sub_of_slit hμ (hbr w hw).1).aestronglyMeasurable)
    (integrable_log_sub_of_slit hμ hz) hF'_meas
    (hmem.mono fun t ht w hw ↦ by rw [norm_inv]; exact inv_anti₀ hr ((hbr w hw).2 t ht))
    (integrable_const r⁻¹)
    (hmem.mono fun t ht w hw ↦ by
      simpa using ((hasDerivAt_id w).sub_const (t : ℂ)).clog
        (sub_ofReal_mem_slitPlane (hbr w hw).1 ht))).2
  exact (show eqGFunction μ = fun w ↦ ∫ t : ℝ, Complex.log (w - (t : ℂ)) ∂μ from
    funext fun w ↦ eqGFunction_def μ w) ▸ hd

/-- `eqGFunction μ` is holomorphic on $\mathbb{C} \setminus (-\infty, b]$. -/
theorem differentiableOn_eqGFunction {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) :
    DifferentiableOn ℂ (eqGFunction μ) {z : ℂ | z.im ≠ 0 ∨ b < z.re} :=
  fun _ hz ↦ (hasDerivAt_eqGFunction hμ hz).differentiableAt.differentiableWithinAt

private lemma tendsto_ofReal_mul_I_nhdsGT :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const
    Complex.I

private lemma tendsto_add_mul_I_sub_ofReal_nhdsGT (x t : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((x : ℂ) - (t : ℂ))) := by
  simpa using (tendsto_const_nhds.add tendsto_ofReal_mul_I_nhdsGT).sub tendsto_const_nhds

private lemma sub_ofReal_mul_I_eq_conj (x ε : ℝ) :
    (x : ℂ) - (ε : ℂ) * Complex.I = starRingEnd ℂ ((x : ℂ) + (ε : ℂ) * Complex.I) :=
  Complex.ext (by simp) (by simp)

private lemma tendsto_arg_sub_ofReal_nhdsGT (x t : ℝ) (hne : t ≠ x) :
    Tendsto (fun ε : ℝ ↦ (((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)).arg)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Ioi x).indicator (fun _ ↦ Real.pi) t)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le)]
    have hslit : (x : ℂ) - (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have harg0 : ((x : ℂ) - (t : ℂ)).arg = 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (by linarith)
    simpa [Function.comp_def, harg0] using
      (Complex.continuousAt_arg hslit).tendsto.comp (tendsto_add_mul_I_sub_ofReal_nhdsGT x t)
  · rw [Set.indicator_of_mem hgt]
    have hlim : Tendsto (fun ε : ℝ ↦ -(((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((t : ℂ) - (x : ℂ))) := by
      simpa [sub_eq_add_neg, add_comm] using (tendsto_add_mul_I_sub_ofReal_nhdsGT x t).neg
    have hslit : (t : ℂ) - (x : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have harg0 : ((t : ℂ) - (x : ℂ)).arg = 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (by linarith)
    have hneg_lim : Tendsto (fun ε : ℝ ↦ (-(((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ))).arg +
        Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
      have h1 := ((Complex.continuousAt_arg hslit).tendsto.comp hlim).add
        (tendsto_const_nhds (x := Real.pi))
      simpa [Function.comp_def, harg0] using h1
    refine hneg_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have him : 0 < (((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)).im := by simpa using hε
    linarith [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]

private lemma tendsto_eqGFunction_sub_conj_of_singleton_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) {x : ℝ} (hx0 : μ {x} = 0) :
    Tendsto (fun ε : ℝ ↦ eqGFunction μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        eqGFunction μ ((x : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (Real.pi : ℂ) * Complex.I * (μ.real (Ioi x) : ℂ))) := by
  have harg_lim : Tendsto (fun ε : ℝ ↦ ∫ t : ℝ, (((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)).arg ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, (Ioi x).indicator (fun _ ↦ Real.pi) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.pi) ?_ ?_
      (integrable_const Real.pi) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont : Continuous (fun t : ℝ ↦ (((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)).arg) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inr
            (by simpa using (show 0 < ε from hε).ne')))).comp
            (continuous_const.sub Complex.continuous_ofReal).continuousAt
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact Eventually.of_forall fun t ↦ by simpa using Complex.abs_arg_le_pi _
    · have hne : ∀ᵐ t ∂μ, t ≠ x := by rw [ae_iff]; simpa using hx0
      exact hne.mono fun t ht ↦ tendsto_arg_sub_ofReal_nhdsGT x t ht
  have hind : ∫ t : ℝ, (Ioi x).indicator (fun _ ↦ Real.pi) t ∂μ = Real.pi * μ.real (Ioi x) := by
    rw [integral_indicator measurableSet_Ioi, integral_const, smul_eq_mul, mul_comm,
      Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
  rw [hind] at harg_lim
  have hlim : Tendsto (fun ε : ℝ ↦ (2 : ℂ) * Complex.I *
      ((∫ t : ℝ, (((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)).arg ∂μ : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (Real.pi : ℂ) * Complex.I * (μ.real (Ioi x) : ℂ))) := by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp harg_lim).const_mul ((2 : ℂ) * Complex.I)
    rw [show (2 : ℂ) * Complex.I * ((Real.pi * μ.real (Ioi x) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (μ.real (Ioi x) : ℂ) by push_cast; ring] at h1
    exact h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz : ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simpa using (show 0 < ε from hε).ne'
  rw [sub_ofReal_mul_I_eq_conj, eqGFunction_conj hμ (Or.inl hz), Complex.sub_conj,
    im_eqGFunction_eq_integral_arg hμ (Or.inl hz)]
  push_cast; ring

/-- Boundary jump of `eqGFunction μ` across $\mathbb{R}$ for atomless compactly supported measures:
$g(x + i \varepsilon) - g(x - i \varepsilon) \to 2 \pi i \, \mu((x, \infty))$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_eqGFunction_sub_conj_of_noAtoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ eqGFunction μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        eqGFunction μ ((x : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (Real.pi : ℂ) * Complex.I * (μ.real (Ioi x) : ℂ))) :=
  tendsto_eqGFunction_sub_conj_of_singleton_zero hμ (measure_singleton x)

/-- To the right of the support ($x > b$), the boundary jump of `eqGFunction μ` vanishes. -/
theorem tendsto_eqGFunction_sub_conj_of_gt {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {x : ℝ} (hx : b < x) :
    Tendsto (fun ε : ℝ ↦ eqGFunction μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        eqGFunction μ ((x : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hx0 : μ {x} = 0 := measure_mono_null (fun t ht ↦ by
    simp only [mem_singleton_iff] at ht; subst ht; simp [not_le.mpr hx]) hμ
  have hIoi : μ (Ioi x) = 0 := measure_mono_null (fun t ht ↦ by
    simp only [mem_compl_iff, mem_Icc, not_and, not_le]; intro _; exact hx.trans ht) hμ
  simpa [Measure.real_def, hIoi] using tendsto_eqGFunction_sub_conj_of_singleton_zero hμ hx0

/-- To the left of the support ($x < a$), the boundary jump of `eqGFunction μ` equals $2 \pi i$
for any probability measure $\mu$ supported on $[a, b]$. -/
theorem tendsto_eqGFunction_sub_conj_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {x : ℝ} (hx : x < a) :
    Tendsto (fun ε : ℝ ↦ eqGFunction μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        eqGFunction μ ((x : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (Real.pi : ℂ) * Complex.I)) := by
  have hx0 : μ {x} = 0 := measure_mono_null (fun t ht ↦ by
    simp only [mem_singleton_iff] at ht; subst ht; simp [not_le.mpr hx]) hμ
  have hcompl : μ (Ioi x)ᶜ = 0 := measure_mono_null (fun t ht ↦ by
    simp only [mem_compl_iff, mem_Ioi, not_lt] at ht
    simp only [mem_compl_iff, mem_Icc, not_and, not_le]; intro ha; linarith) hμ
  have hIoi : μ.real (Ioi x) = 1 := by
    rw [Measure.real_def, (prob_compl_eq_zero_iff measurableSet_Ioi).mp hcompl]; simp
  simpa [hIoi] using tendsto_eqGFunction_sub_conj_of_singleton_zero hμ hx0

/-- Off $[a, b]$, $\exp(n (g(x + i \varepsilon) - g(x - i \varepsilon))) \to 1$ as
$\varepsilon \to 0^+$ for every $n \in \mathbb{N}$. -/
theorem tendsto_exp_eqGFunction_sub_conj_of_notMem {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) {x : ℝ} (hx : x ∉ Icc a b) (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ Complex.exp ((n : ℂ) *
        (eqGFunction μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
          eqGFunction μ ((x : ℂ) - (ε : ℂ) * Complex.I))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · have h1 := ((tendsto_eqGFunction_sub_conj_of_lt hμ hlt).const_mul (n : ℂ)).cexp
    have hexp : Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rwa [hexp] at h1
  · simpa using ((tendsto_eqGFunction_sub_conj_of_gt hμ hgt).const_mul (n : ℂ)).cexp

/-- Boundary sum of `eqGFunction μ` off $[a, b]$:
$g(x + i \varepsilon) + g(x - i \varepsilon) \to -2 U^\mu(x)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_eqGFunction_add_conj {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) {x : ℝ} (hx : x ∉ Icc a b) :
    Tendsto (fun ε : ℝ ↦ eqGFunction μ ((x : ℂ) + (ε : ℂ) * Complex.I) +
        eqGFunction μ ((x : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * (MeasureTheory.logPotential μ (x : ℂ) : ℂ))) := by
  -- Step 1: Isolate `x` uniformly from `[a, b]` by a positive distance `δ`.
  have hpos : ∃ δ > 0, ∀ t ∈ Icc a b, δ ≤ |x - t| := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · exact ⟨a - x, sub_pos.mpr hlt,
      fun t ht ↦ by rw [abs_of_neg (by linarith [ht.1])]; linarith [ht.1]⟩
    · exact ⟨x - b, sub_pos.mpr hgt,
      fun t ht ↦ by rw [abs_of_pos (by linarith [ht.2])]; linarith [ht.2]⟩
  obtain ⟨δ, hδ, hδ_le⟩ := hpos
  let R : ℝ := max |x - a| |x - b| + 1
  -- Step 2: Apply dominated convergence to `logPotential μ (x + i ε)`.
  have hlog_lim : Tendsto (fun ε : ℝ ↦ MeasureTheory.logPotential μ ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (MeasureTheory.logPotential μ (x : ℂ))) := by
    simp_rw [MeasureTheory.logPotential_def]
    let M : ℝ := max |Real.log δ| |Real.log (R + 1)|
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrable_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont : Continuous (fun t : ℝ ↦ -Real.log ‖((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)‖) :=
        continuous_iff_continuousAt.mpr fun t ↦ by
          have hne : ‖((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)‖ ≠ 0 := by
            intro h0
            have him := congr_arg Complex.im (norm_eq_zero.mp h0)
            simp at him; linarith [show 0 < ε from hε]
          have hg : ContinuousAt (fun t : ℝ ↦ ‖((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)‖) t :=
            (continuous_const.sub Complex.continuous_ofReal).norm.continuousAt
          exact (ContinuousAt.comp (g := Real.log)
            (f := fun t : ℝ ↦ ‖((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)‖)
            (Real.continuousAt_log hne) hg).neg
      exact hcont.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      filter_upwards [mem_ae_iff.mpr hμ] with t ht
      have hlow : δ ≤ ‖((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)‖ :=
        (hδ_le t ht).trans (by simpa using Complex.abs_re_le_norm (((x : ℂ) +
          (ε : ℂ) * Complex.I) - (t : ℂ)))
      have hhi : ‖((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ)‖ ≤ R + 1 := by
        have h1 : ‖((x : ℂ) - (t : ℂ)) + (ε : ℂ) * Complex.I‖ ≤
            ‖(x : ℂ) - (t : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
        have h2 : ‖(x : ℂ) - (t : ℂ)‖ = |x - t| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h3 : ‖(ε : ℂ) * Complex.I‖ = ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, Complex.norm_I,
            mul_one]
        have hxt : |x - t| ≤ R := by
          have : |x - t| ≤ max |x - a| |x - b| := abs_le.mpr
            ⟨by linarith [ht.2, neg_le_abs (x - b), le_max_right |x - a| |x - b|],
              by linarith [ht.1, le_abs_self (x - a), le_max_left |x - a| |x - b|]⟩
          linarith
        rw [show ((x : ℂ) + (ε : ℂ) * Complex.I) - (t : ℂ) =
          ((x : ℂ) - (t : ℂ)) + (ε : ℂ) * Complex.I by ring]; linarith
      rw [Real.norm_eq_abs, abs_neg]
      have hlog1 := Real.log_le_log hδ hlow
      have hlog2 := Real.log_le_log (hδ.trans_le hlow) hhi
      have hM1 : |Real.log δ| ≤ M := le_max_left _ _
      have hM2 : |Real.log (R + 1)| ≤ M := le_max_right _ _
      exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log δ)],
        by linarith [le_abs_self (Real.log (R + 1))]⟩
    · filter_upwards [mem_ae_iff.mpr hμ] with t ht
      have hne : ‖(x : ℂ) - (t : ℂ)‖ ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hδ.trans_le (hδ_le t ht)).ne'
      exact ((Real.continuousAt_log hne).tendsto.comp
        (tendsto_add_mul_I_sub_ofReal_nhdsGT x t).norm).neg
  -- Step 3: Relate `g(x + i ε) + g(x - i ε)` to `-2 * logPotential` via Schwarz symmetry.
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp hlog_lim).const_mul (-2 : ℂ)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz : ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simpa using (show 0 < ε from hε).ne'
  dsimp only [Function.comp_def]
  rw [sub_ofReal_mul_I_eq_conj, eqGFunction_conj hμ (Or.inl hz), Complex.add_conj,
    re_eqGFunction_eq_neg_logPotential hμ (Or.inl hz)]
  push_cast; ring

private lemma log_sub_sub_log_eq_log_one_sub_div {z : ℂ} {t : ℝ} (hz : 2 * |t| < ‖z‖) :
    Complex.log (z - (t : ℂ)) - Complex.log z = Complex.log (1 - (t : ℂ) / z) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; linarith [abs_nonneg t]
  have hzt0 : z - (t : ℂ) ≠ 0 := fun h0 ↦ by
    have hnorm : ‖z‖ = |t| := by rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_nonneg t]
  have hexp : Complex.exp (Complex.log (z - (t : ℂ)) - Complex.log z) = 1 - (t : ℂ) / z := by
    rw [Complex.exp_sub, Complex.exp_log hzt0, Complex.exp_log hz0, sub_div, div_self hz0]
  have him : -Real.pi < (Complex.log (z - (t : ℂ)) - Complex.log z).im ∧
      (Complex.log (z - (t : ℂ)) - Complex.log z).im ≤ Real.pi := by
    simp only [sub_im, Complex.log_im]
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · have h1 := Complex.arg_neg_iff.mpr hneg
      have h2 := Complex.neg_pi_lt_arg z
      have h3 := Complex.arg_neg_iff.mpr (by simpa using hneg : (z - (t : ℂ)).im < 0)
      have h4 := Complex.neg_pi_lt_arg (z - (t : ℂ))
      exact ⟨by linarith, by linarith⟩
    · have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzero])
      have hzt_re : z - (t : ℂ) = ((z.re - t : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hzero])
      have habs : |z.re| = ‖z‖ := by conv_rhs => rw [hz_re]; simp
      rcases le_or_gt 0 z.re with hge | hlt
      · have hgt : t < z.re := by
          rw [abs_of_nonneg hge] at habs; linarith [le_abs_self t, abs_nonneg t]
        rw [hzt_re, Complex.arg_ofReal_of_nonneg (by linarith), hz_re,
          Complex.arg_ofReal_of_nonneg hge]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · have hlt' : z.re - t < 0 := by
          rw [abs_of_neg hlt] at habs; linarith [neg_le_abs t, abs_nonneg t]
        rw [hzt_re, Complex.arg_ofReal_of_neg hlt', hz_re, Complex.arg_ofReal_of_neg hlt]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · have h1 := Complex.arg_nonneg_iff.mpr hpos.le
      have h2 := Complex.arg_lt_pi_iff.mpr (Or.inr hpos.ne')
      have h3 := Complex.arg_nonneg_iff.mpr (by simpa using hpos.le : 0 ≤ (z - (t : ℂ)).im)
      have h4 := Complex.arg_lt_pi_iff.mpr (Or.inr (by simpa using hpos.ne' : (z - (t : ℂ)).im ≠ 0))
      exact ⟨by linarith, by linarith⟩
  rw [← hexp, Complex.log_exp him.1 him.2]

/-- Normalization at $\infty$: for every compactly supported probability measure $\mu$,
$g(z) - \log z \to 0$ as $\|z\| \to \infty$ (`cocompact ℂ`). -/
theorem tendsto_eqGFunction_sub_log_cocompact {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun z : ℂ ↦ eqGFunction μ z - Complex.log z) (cocompact ℂ) (𝓝 0) := by
  let M : ℝ := max |a| |b| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  -- Step 1: Establish the uniform `O(1 / ‖z‖)` bound for `‖z‖ > 2 M`.
  have hbd : ∀ᶠ z : ℂ in cocompact ℂ, ‖eqGFunction μ z - Complex.log z‖ ≤ 2 * M / ‖z‖ := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (2 * M)] with z hz
    have hzn : 0 < ‖z‖ := (by positivity : (0 : ℝ) < 2 * M).trans hz
    have hmem : ∀ᵐ t ∂μ, t ∈ Icc a b := mem_ae_iff.mpr hμ
    have htM : ∀ t ∈ Icc a b, |t| ≤ M := fun t ht ↦ by
      have : |t| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [ht.1, neg_le_abs a, le_max_left |a| |b|],
        by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
      linarith
    have hslit : ∀ t ∈ Icc a b, 1 - (t : ℂ) / z ∈ Complex.slitPlane := fun t ht ↦ by
      have hlt : ‖-(t : ℂ) / z‖ < 1 := by
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_lt_one hzn]
        linarith [htM t ht]
      rw [Complex.mem_slitPlane_iff]; left
      have hre := (abs_le.mp (Complex.abs_re_le_norm (-(t : ℂ) / z))).1
      rw [show 1 - (t : ℂ) / z = 1 + (-(t : ℂ) / z) by ring, add_re, one_re]; linarith
    have hcont_log : ContinuousOn (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) / z)) (Icc a b) :=
      fun t ht ↦ ((continuous_const.sub (Complex.continuous_ofReal.div_const z)).continuousAt.clog
        (hslit t ht)).continuousWithinAt
    have hint_log : Integrable (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) / z)) μ := by
      have h := hcont_log.integrableOn_compact isCompact_Icc (μ := μ)
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h
    -- Step 2: Rewrite `g(z) - log z` as `∫ log(1 - t / z) dμ` and bound the integrand.
    have hsub : eqGFunction μ z - Complex.log z = ∫ t : ℝ, Complex.log (1 - (t : ℂ) / z) ∂μ := by
      have hint1 : Integrable (fun t : ℝ ↦ Complex.log (z - (t : ℂ))) μ :=
        (hint_log.add (integrable_const (Complex.log z))).congr (hmem.mono fun t ht ↦ by
          simp only [Pi.add_apply]
          linear_combination -(log_sub_sub_log_eq_log_one_sub_div (by linarith [htM t ht])))
      rw [eqGFunction_def, show Complex.log z = ∫ _ : ℝ, Complex.log z ∂μ by simp,
        ← integral_sub hint1 (integrable_const _)]
      exact integral_congr_ae (hmem.mono fun t ht ↦
        log_sub_sub_log_eq_log_one_sub_div (by linarith [htM t ht]))
    rw [hsub]
    calc ‖∫ t : ℝ, Complex.log (1 - (t : ℂ) / z) ∂μ‖
        ≤ ∫ t : ℝ, ‖Complex.log (1 - (t : ℂ) / z)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (2 * M / ‖z‖) ∂μ := by
          refine integral_mono_ae hint_log.norm (integrable_const _) (hmem.mono fun t ht ↦ ?_)
          have hw : ‖-(t : ℂ) / z‖ ≤ 1 / 2 := by
            rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hzn]
            linarith [htM t ht]
          have hle := Complex.norm_log_one_add_le (z := -(t : ℂ) / z) (by linarith)
          rw [show 1 + -(t : ℂ) / z = 1 - (t : ℂ) / z by ring] at hle
          have hnorm_w : ‖-(t : ℂ) / z‖ ≤ M / ‖z‖ := by
            rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            exact div_le_div_of_nonneg_right (htM t ht) hzn.le
          have h1sub : (1 - ‖-(t : ℂ) / z‖)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hsq : ‖-(t : ℂ) / z‖ ^ 2 ≤ ‖-(t : ℂ) / z‖ * (1 / 2) := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          have hmid : ‖-(t : ℂ) / z‖ ^ 2 * (1 - ‖-(t : ℂ) / z‖)⁻¹ / 2 + ‖-(t : ℂ) / z‖ ≤
              (3 / 2) * ‖-(t : ℂ) / z‖ := by
            have : ‖-(t : ℂ) / z‖ ^ 2 * (1 - ‖-(t : ℂ) / z‖)⁻¹ ≤ ‖-(t : ℂ) / z‖ * (1 / 2) * 2 :=
              mul_le_mul hsq h1sub (inv_nonneg.mpr (by linarith)) (by positivity)
            linarith
          have h32 : (3 / 2) * ‖-(t : ℂ) / z‖ ≤ 2 * M / ‖z‖ := by
            have : (3 / 2) * ‖-(t : ℂ) / z‖ ≤ 2 * (M / ‖z‖) := by
              linarith [norm_nonneg (-(t : ℂ) / z)]
            linarith [show 2 * (M / ‖z‖) = 2 * M / ‖z‖ by ring]
          exact hle.trans (hmid.trans h32)
      _ = 2 * M / ‖z‖ := by simp
  -- Step 3: Squeeze to `0` along `cocompact ℂ`.
  refine squeeze_zero_norm' hbd ?_
  have h0 := (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul (2 * M)
  rw [mul_zero] at h0
  exact h0.congr fun z ↦ by simp [div_eq_mul_inv]

/-- Normalization along any filter where $|\mathrm{Im}\, z| \to \infty$:
$g(z) - \log z \to 0$. -/
theorem tendsto_eqGFunction_sub_log_of_tendsto_abs_im {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) {l : Filter ℂ}
    (hl : Tendsto (fun z : ℂ ↦ |z.im|) l atTop) :
    Tendsto (fun z : ℂ ↦ eqGFunction μ z - Complex.log z) l (𝓝 0) := by
  have hco : Tendsto id l (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun z ↦ Complex.abs_im_le_norm z) hl
  exact (tendsto_eqGFunction_sub_log_cocompact hμ).comp hco

/-- Multiplicative normalization at $\infty$:
$e^{n g(z)} z^{-n} \to 1$ along `cocompact ℂ` for every $n \in \mathbb{N}$. -/
theorem tendsto_exp_mul_eqGFunction_mul_inv_pow_cocompact {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (n : ℕ) :
    Tendsto (fun z : ℂ ↦ Complex.exp ((n : ℂ) * eqGFunction μ z) * z⁻¹ ^ n)
      (cocompact ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ ↦ Complex.exp ((n : ℂ) * (eqGFunction μ z - Complex.log z)))
      (cocompact ℂ) (𝓝 1) := by
    simpa using ((tendsto_eqGFunction_sub_log_cocompact hμ).const_mul (n : ℂ)).cexp
  refine h1.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz
  rw [mul_sub, Complex.exp_sub, Complex.exp_nat_mul (Complex.log z), Complex.exp_log hz0,
    div_eq_mul_inv, inv_pow]

/-! ### Part 2: Deift--Zhou First Transformation $Y \mapsto T$ and Lens-Opening Factorization -/

/-- The diagonal Pauli exponential $e^{\alpha \sigma_3} = \mathrm{diag}(e^\alpha, e^{-\alpha})$. -/
def sigmaThreeExp (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp α, Complex.exp (-α)]

/-- Definitional unfolding of `PaperLib.RiemannHilbert.sigmaThreeExp`. -/
theorem sigmaThreeExp_def (α : ℂ) :
    sigmaThreeExp α = Matrix.diagonal ![Complex.exp α, Complex.exp (-α)] := by rfl

/-- At $\alpha = 0$, $e^{0 \cdot \sigma_3} = I_2$. -/
@[simp, grind =]
theorem sigmaThreeExp_zero : sigmaThreeExp 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaThreeExp_def]

/-- Homomorphism property $e^{(\alpha + \beta) \sigma_3} = e^{\alpha \sigma_3} e^{\beta \sigma_3}$.
-/
theorem sigmaThreeExp_add (α β : ℂ) :
    sigmaThreeExp (α + β) = sigmaThreeExp α * sigmaThreeExp β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaThreeExp_def, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add]
  ring

/-- Multiplication rule $e^{\alpha \sigma_3} e^{\beta \sigma_3} = e^{(\alpha + \beta) \sigma_3}$.
-/
@[simp, grind =]
theorem sigmaThreeExp_mul (α β : ℂ) :
    sigmaThreeExp α * sigmaThreeExp β = sigmaThreeExp (α + β) :=
  (sigmaThreeExp_add α β).symm

/-- Unit determinant: $\det(e^{\alpha \sigma_3}) = 1$. -/
@[simp, grind =]
theorem det_sigmaThreeExp (α : ℂ) : (sigmaThreeExp α).det = 1 := by
  rw [sigmaThreeExp_def, Matrix.det_diagonal, Fin.prod_univ_two]; simp [← Complex.exp_add]

/-- Matrix inverse: $(e^{\alpha \sigma_3})^{-1} = e^{-\alpha \sigma_3}$. -/
@[simp, grind =]
theorem sigmaThreeExp_inv (α : ℂ) : (sigmaThreeExp α)⁻¹ = sigmaThreeExp (-α) :=
  Matrix.inv_eq_right_inv (by rw [sigmaThreeExp_mul, add_neg_cancel, sigmaThreeExp_zero])

/-- The Deift--Zhou first transformation
$T(z) = e^{-(n \ell / 2)\sigma_3} Y(z) e^{-n (g(z) - \ell / 2) \sigma_3}$. -/
def deiftZhouT (g : ℂ → ℂ) (ℓ : ℝ) (n : ℕ) (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  sigmaThreeExp (-(n : ℂ) * (ℓ : ℂ) / 2) * Y z *
    sigmaThreeExp (-(n : ℂ) * (g z - (ℓ : ℂ) / 2))

/-- Definitional unfolding of `PaperLib.RiemannHilbert.deiftZhouT`. -/
theorem deiftZhouT_def (g : ℂ → ℂ) (ℓ : ℝ) (n : ℕ) (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    deiftZhouT g ℓ n Y z = sigmaThreeExp (-(n : ℂ) * (ℓ : ℂ) / 2) * Y z *
      sigmaThreeExp (-(n : ℂ) * (g z - (ℓ : ℂ) / 2)) := by rfl

/-- The Deift--Zhou first transformation preserves determinant pointwise. -/
@[simp, grind =]
theorem det_deiftZhouT (g : ℂ → ℂ) (ℓ : ℝ) (n : ℕ) (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    (deiftZhouT g ℓ n Y z).det = (Y z).det := by
  simp [deiftZhouT_def, Matrix.det_mul]

/-- Exact algebraic conjugation of the Fokas--Its--Kitaev jump matrix under $Y \mapsto T$ with
varying exponential weight $w_n(x) = e^{-n V(x)}$. -/
theorem deiftZhouT_jump_factor (V : ℝ → ℝ) (ℓ : ℝ) (n : ℕ) (x : ℝ) (gPlus gMinus : ℂ) :
    sigmaThreeExp ((n : ℂ) * (gMinus - (ℓ : ℂ) / 2)) *
        fokasItsKitaevJump (fun t ↦ Real.exp (-(n : ℝ) * V t)) x *
        sigmaThreeExp (-((n : ℂ) * (gPlus - (ℓ : ℂ) / 2))) =
      !![Complex.exp (-(n : ℂ) * (gPlus - gMinus)),
          Complex.exp ((n : ℂ) * (gPlus + gMinus - (V x : ℂ) - (ℓ : ℂ)));
        0, Complex.exp ((n : ℂ) * (gPlus - gMinus))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sigmaThreeExp_def, fokasItsKitaevJump_def, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add]; congr 1; ring

/-- Lower-triangular lens jump matrix $L(\varphi) = \begin{pmatrix} 1 & 0 \\ e^\varphi & 1
\end{pmatrix}$. -/
def lensUpperJump (φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; Complex.exp φ, 1]

/-- Definitional unfolding of `PaperLib.RiemannHilbert.lensUpperJump`. -/
theorem lensUpperJump_def (φ : ℂ) : lensUpperJump φ = !![1, 0; Complex.exp φ, 1] := by rfl

/-- Unit determinant of `lensUpperJump`. -/
@[simp, grind =]
theorem det_lensUpperJump (φ : ℂ) : (lensUpperJump φ).det = 1 := by
  simp [lensUpperJump_def, Matrix.det_fin_two]

/-- Constant off-diagonal jump matrix $J_\infty = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ on
the band $[a, b]$. -/
def lensGlobalJump : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Definitional unfolding of `PaperLib.RiemannHilbert.lensGlobalJump`. -/
theorem lensGlobalJump_def : lensGlobalJump = !![0, 1; -1, 0] := by rfl

/-- Unit determinant of `lensGlobalJump`. -/
@[simp, grind =]
theorem det_lensGlobalJump : lensGlobalJump.det = 1 := by
  simp [lensGlobalJump_def, Matrix.det_fin_two]

/-- Oscillatory band jump matrix $\begin{pmatrix} e^{-\alpha} & 1 \\ 0 & e^\alpha \end{pmatrix}$
on the support $[a, b]$. -/
def lensBandJump (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-α), 1; 0, Complex.exp α]

/-- Definitional unfolding of `PaperLib.RiemannHilbert.lensBandJump`. -/
theorem lensBandJump_def (α : ℂ) :
    lensBandJump α = !![Complex.exp (-α), 1; 0, Complex.exp α] := by rfl

/-- Unit determinant of `lensBandJump`. -/
@[simp, grind =]
theorem det_lensBandJump (α : ℂ) : (lensBandJump α).det = 1 := by
  simp [lensBandJump_def, Matrix.det_fin_two, ← Complex.exp_add]

/-- Exact $3$-matrix LDU lens-opening factorization:
$\begin{pmatrix} e^{-\alpha} & 1 \\ 0 & e^\alpha \end{pmatrix}
  = \begin{pmatrix} 1 & 0 \\ e^\alpha & 1 \end{pmatrix}
    \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}
    \begin{pmatrix} 1 & 0 \\ e^{-\alpha} & 1 \end{pmatrix}$. -/
theorem lensBandJump_eq_lensUpperJump_mul (α : ℂ) :
    lensBandJump α = lensUpperJump α * lensGlobalJump * lensUpperJump (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lensBandJump_def, lensUpperJump_def, lensGlobalJump_def, Matrix.mul_apply,
      Fin.sum_univ_two, ← Complex.exp_add]

/-- Cauchy--Riemann sign criterion for upper-lens opening: if $\varphi$ is complex differentiable
at $x \in \mathbb{R}$ with $\mathrm{Re}\,\varphi(x) = 0$ and $\mathrm{Im}\,\varphi'(x) > 0$, then
$\mathrm{Re}\,\varphi(x + i y) < 0$ for all sufficiently small $y > 0$. -/
theorem exists_re_lt_zero_upper_lens {φ : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hφ : HasDerivAt φ d (x : ℂ)) (hre : (φ (x : ℂ)).re = 0) (him : 0 < d.im) :
    ∃ δ > 0, ∀ y ∈ Ioo (0 : ℝ) δ, (φ ((x : ℂ) + (y : ℂ) * Complex.I)).re < 0 := by
  let f : ℝ → ℝ := fun y ↦ (φ ((x : ℂ) + (y : ℂ) * Complex.I)).re
  have hpath : HasDerivAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) Complex.I 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const Complex.I).const_add (x : ℂ)
  have hcomp : HasDerivAt (fun y : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * Complex.I)) (Complex.I * d) 0 := by
    have hφ0 : HasFDerivAt φ ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)
        ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hφ.hasFDerivAt.restrictScalars ℝ
    have hcd := hφ0.comp_hasDerivAt 0 hpath
    simpa [Function.comp_def, mul_comm] using hcd
  have hf : HasDerivAt f (-d.im) 0 := by
    simpa [f, Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), y⁻¹ • (f y - f 0) < 0 := by
    simpa [zero_add] using
      hf.tendsto_slope_zero_right.eventually (gt_mem_nhds (neg_lt_zero.mpr him))
  obtain ⟨δ, hδ, hIoo⟩ := (nhdsGT_basis _).eventually_iff.mp hev
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hlt := hIoo hy
  rw [smul_eq_mul, show f 0 = 0 by simp [f, hre], sub_zero] at hlt
  have hinv : 0 < y⁻¹ := inv_pos.mpr hy.1
  exact ((mul_neg_iff.mp hlt).resolve_right fun ⟨h1, _⟩ ↦ not_lt.mpr hinv.le h1).2

/-- Exponential decay of the upper-lens jump matrix whenever $\mathrm{Re}\, w < 0$:
$L(2 n w) \to I_2$ as $n \to \infty$. -/
theorem tendsto_lensUpperJump_atTop_one {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun n : ℕ ↦ lensUpperJump (2 * (n : ℂ) * w)) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [lensUpperJump_def, Matrix.of_apply,
    Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ n : ℕ, ‖Complex.exp (2 * (n : ℂ) * w)‖ = (Real.exp (2 * w.re)) ^ n := fun n ↦ by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1; simp; ring
    simp_rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))
  · exact tendsto_const_nhds

/-- Combined Cauchy--Riemann lens-opening decay: for sufficiently small $y > 0$,
$L(2 n \varphi(x + i y)) \to I_2$ as $n \to \infty$. -/
theorem exists_tendsto_lensUpperJump_upper_lens {φ : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hφ : HasDerivAt φ d (x : ℂ)) (hre : (φ (x : ℂ)).re = 0) (him : 0 < d.im) :
    ∃ δ > 0, ∀ y ∈ Ioo (0 : ℝ) δ,
      Tendsto (fun n : ℕ ↦ lensUpperJump (2 * (n : ℂ) * φ ((x : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hlt⟩ := exists_re_lt_zero_upper_lens hφ hre him
  exact ⟨δ, hδ, fun y hy ↦ tendsto_lensUpperJump_atTop_one (hlt y hy)⟩

/-! ### Part 3: Exact Global Parametrix $P^{(\infty)}(z)$ on $\mathbb{C} \setminus [a, b]$ -/

/-- The fourth-root factor $\beta(z) = \exp\!\bigl(\frac{1}{4}\log\frac{z - b}{z - a}\bigr)$. -/
def globalParametrixBeta (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((1 / 4 : ℂ) * Complex.log ((z - (b : ℂ)) / (z - (a : ℂ))))

/-- Definitional unfolding of `PaperLib.RiemannHilbert.globalParametrixBeta`. -/
theorem globalParametrixBeta_def (a b : ℝ) (z : ℂ) :
    globalParametrixBeta a b z =
      Complex.exp ((1 / 4 : ℂ) * Complex.log ((z - (b : ℂ)) / (z - (a : ℂ)))) := by rfl

/-- `globalParametrixBeta` never vanishes. -/
@[simp]
theorem globalParametrixBeta_ne_zero (a b : ℝ) (z : ℂ) : globalParametrixBeta a b z ≠ 0 :=
  Complex.exp_ne_zero _

private def paramMat (β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![β + β⁻¹, -Complex.I * (β - β⁻¹); Complex.I * (β - β⁻¹), β + β⁻¹]

private lemma paramMat_mul {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    paramMat u * paramMat v = paramMat (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paramMat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hu, hv]
  · linear_combination -(u ^ 2 - 1) * (v ^ 2 - 1) * Complex.I_sq
  · ring
  · ring
  · linear_combination -(u ^ 2 - 1) * (v ^ 2 - 1) * Complex.I_sq

private lemma paramMat_one : paramMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [paramMat] <;> norm_num

private lemma paramMat_I : paramMat Complex.I = lensGlobalJump := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [paramMat, lensGlobalJump_def] <;>
    ring_nf <;> simp [Complex.I_sq]

private lemma paramMat_inv {β : ℂ} (hβ : β ≠ 0) : (paramMat β)⁻¹ = paramMat β⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [paramMat_mul hβ (inv_ne_zero hβ), mul_inv_cancel₀ hβ,
    paramMat_one])

/-- The exact global parametrix $P^{(\infty)}(z)$ for a single-cut interval $[a, b]$. -/
def globalParametrix (a b : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let β := globalParametrixBeta a b z
  (1 / 2 : ℂ) • !![β + β⁻¹, -Complex.I * (β - β⁻¹); Complex.I * (β - β⁻¹), β + β⁻¹]

/-- Definitional unfolding of `PaperLib.RiemannHilbert.globalParametrix`. -/
theorem globalParametrix_def (a b : ℝ) (z : ℂ) :
    globalParametrix a b z =
      let β := globalParametrixBeta a b z
      (1 / 2 : ℂ) • !![β + β⁻¹, -Complex.I * (β - β⁻¹); Complex.I * (β - β⁻¹), β + β⁻¹] := by rfl

private lemma globalParametrix_eq_paramMat (a b : ℝ) (z : ℂ) :
    globalParametrix a b z = paramMat (globalParametrixBeta a b z) := by rfl

/-- The global parametrix has determinant $1$ everywhere on $\mathbb{C}$. -/
@[simp, grind =]
theorem det_globalParametrix (a b : ℝ) (z : ℂ) : (globalParametrix a b z).det = 1 := by
  have hβ := globalParametrixBeta_ne_zero a b z
  rw [globalParametrix_def]
  simp only [Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue]
  field_simp [hβ]
  linear_combination (globalParametrixBeta a b z ^ 2 - 1) ^ 2 * Complex.I_sq

private lemma ratio_im_eq (a b : ℝ) (z : ℂ) :
    ((z - (b : ℂ)) / (z - (a : ℂ))).im = z.im * (b - a) / Complex.normSq (z - (a : ℂ)) := by
  rw [Complex.div_im]; simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]; ring

private lemma sub_ofReal_ne_zero_of_notMem_Icc {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z.im ≠ 0 ∨ z.re < a ∨ b < z.re) : z - (a : ℂ) ≠ 0 := fun h0 ↦ by
  have hEq := sub_eq_zero.mp h0
  rcases hz with him | hlt | hgt
  · exact him (by simp [hEq])
  · simp [hEq] at hlt
  · simp [hEq] at hgt; linarith

private lemma ratio_mem_slitPlane {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z.im ≠ 0 ∨ z.re < a ∨ b < z.re) :
    (z - (b : ℂ)) / (z - (a : ℂ)) ∈ Complex.slitPlane := by
  have hza : z - (a : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_notMem_Icc hab hz
  have hnsq : 0 < Complex.normSq (z - (a : ℂ)) := Complex.normSq_pos.mpr hza
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hlr : z.re < a ∨ b < z.re := hz.resolve_left (not_not.mpr him)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz_eq, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    rcases hlr with hlt | hgt
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  · right; rw [ratio_im_eq]; exact div_ne_zero (mul_ne_zero him (sub_pos.mpr hab).ne') hnsq.ne'

/-- Entrywise holomorphy of `globalParametrix a b` on $\mathbb{C} \setminus [a, b]$ for $a < b$. -/
theorem differentiableOn_globalParametrix {a b : ℝ} (hab : a < b) (i j : Fin 2) :
    DifferentiableOn ℂ (fun z ↦ globalParametrix a b z i j)
      {z : ℂ | z.im ≠ 0 ∨ z.re < a ∨ b < z.re} := by
  intro z hz
  have hza : z - (a : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_notMem_Icc hab hz
  have hβ : DifferentiableAt ℂ (globalParametrixBeta a b) z := by
    have hrat : DifferentiableAt ℂ (fun w : ℂ ↦ (w - (b : ℂ)) / (w - (a : ℂ))) z :=
      (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) hza
    have hmul := (hrat.clog (ratio_mem_slitPlane hab hz)).const_mul (1 / 4 : ℂ)
    exact (show globalParametrixBeta a b = fun w ↦
      Complex.exp ((1 / 4 : ℂ) * Complex.log ((w - (b : ℂ)) / (w - (a : ℂ)))) from
      funext fun w ↦ globalParametrixBeta_def a b w) ▸ hmul.cexp
  have hβinv := hβ.inv (globalParametrixBeta_ne_zero a b z)
  have hdiff : DifferentiableAt ℂ (fun w ↦ globalParametrix a b w i j) z := by
    fin_cases i <;> fin_cases j <;>
      simp only [globalParametrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    · exact (hβ.add hβinv).const_mul _
    · exact ((hβ.sub hβinv).const_mul _).const_mul _
    · exact ((hβ.sub hβinv).const_mul _).const_mul _
    · exact (hβ.add hβinv).const_mul _
  exact hdiff.differentiableWithinAt

/-- Asymptotic normalization at $\infty$: $P^{(\infty)}(z) \to I_2$ as $\|z\| \to \infty$. -/
theorem tendsto_globalParametrix_atTop (a b : ℝ) :
    Tendsto (globalParametrix a b) (cocompact ℂ) (𝓝 1) := by
  have hinv : Tendsto (fun z : ℂ ↦ (z - (a : ℂ))⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsub : Tendsto (fun z : ℂ ↦ ‖z - (a : ℂ)‖) (cocompact ℂ) atTop :=
      tendsto_atTop_mono (fun z ↦ by linarith [norm_sub_norm_le z (a : ℂ)])
        (tendsto_atTop_add_const_right (cocompact ℂ) (-‖(a : ℂ)‖)
          (tendsto_norm_cocompact_atTop (E := ℂ)))
    simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hsub
  have hrat : Tendsto (fun z : ℂ ↦ (z - (b : ℂ)) / (z - (a : ℂ))) (cocompact ℂ) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℂ ↦ (1 : ℂ) + ((a : ℂ) - (b : ℂ)) * (z - (a : ℂ))⁻¹)
        (cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul ((a : ℂ) - (b : ℂ)))
    refine h1.congr' ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop ‖(a : ℂ)‖] with z hz
    have hza : z - (a : ℂ) ≠ 0 := fun h0 ↦ by have := sub_eq_zero.mp h0; subst this; linarith
    field_simp [hza]; ring
  have hβ : Tendsto (globalParametrixBeta a b) (cocompact ℂ) (𝓝 1) := by
    have h1slit : (1 : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl one_pos)
    have hlog : Tendsto (fun z : ℂ ↦ Complex.log ((z - (b : ℂ)) / (z - (a : ℂ))))
        (cocompact ℂ) (𝓝 0) := by
      simpa [Function.comp_def,
        Complex.log_one] using (continuousAt_id.clog h1slit).tendsto.comp hrat
    have hexp : Tendsto (fun z : ℂ ↦
        Complex.exp ((1 / 4 : ℂ) * Complex.log ((z - (b : ℂ)) / (z - (a : ℂ)))))
        (cocompact ℂ) (𝓝 1) := by
      simpa using (hlog.const_mul (1 / 4 : ℂ)).cexp
    exact (show globalParametrixBeta a b = fun z ↦
      Complex.exp ((1 / 4 : ℂ) * Complex.log ((z - (b : ℂ)) / (z - (a : ℂ)))) from
      funext fun z ↦ globalParametrixBeta_def a b z) ▸ hexp
  have hβinv : Tendsto (fun z : ℂ ↦ (globalParametrixBeta a b z)⁻¹) (cocompact ℂ) (𝓝 1) := by
    simpa using hβ.inv₀ one_ne_zero
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [globalParametrix_def, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  · have h1 := (hβ.add hβinv).const_mul (1 / 2 : ℂ)
    rwa [show (1 / 2 : ℂ) * (1 + 1) = 1 by norm_num] at h1
  · simpa using ((hβ.sub hβinv).const_mul (-Complex.I)).const_mul (1 / 2 : ℂ)
  · simpa using ((hβ.sub hβinv).const_mul Complex.I).const_mul (1 / 2 : ℂ)
  · have h1 := (hβ.add hβinv).const_mul (1 / 2 : ℂ)
    rwa [show (1 / 2 : ℂ) * (1 + 1) = 1 by norm_num] at h1

/-- Exact band jump relation on $(a, b)$:
$(P^{(\infty)}(x - i \varepsilon))^{-1} P^{(\infty)}(x + i \varepsilon) \to J_\infty$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_globalParametrix_jump {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    Tendsto (fun ε : ℝ ↦ (globalParametrix a b ((x : ℂ) - (ε : ℂ) * Complex.I))⁻¹ *
        globalParametrix a b ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 lensGlobalJump) := by
  have hab : a < b := hax.trans hxb
  -- Step 1: Track the ratio `q ε = (x + i ε - b) / (x + i ε - a)` in the upper half-plane.
  let q : ℝ → ℂ := fun ε ↦ (((x : ℂ) + (ε : ℂ) * Complex.I) - (b : ℂ)) /
      (((x : ℂ) + (ε : ℂ) * Complex.I) - (a : ℂ))
  have hq_im_pos : ∀ {ε : ℝ}, 0 < ε → 0 < (q ε).im := fun {ε} hε ↦ by
    dsimp only [q]; rw [ratio_im_eq]
    have hza : ((x : ℂ) + (ε : ℂ) * Complex.I) - (a : ℂ) ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.im h0; simp at this; linarith
    exact div_pos (mul_pos (by simpa using hε) (sub_pos.mpr hab)) (Complex.normSq_pos.mpr hza)
  have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (((x - b) / (x - a) : ℝ) : ℂ)) := by
    have hden_ne : (x : ℂ) - (a : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hax).ne'
    have hdiv := (tendsto_add_mul_I_sub_ofReal_nhdsGT x b).div
      (tendsto_add_mul_I_sub_ofReal_nhdsGT x a) hden_ne
    rw [show ((x : ℂ) - (b : ℂ)) / ((x : ℂ) - (a : ℂ)) = (((x - b) / (x - a) : ℝ) : ℂ) by
      push_cast; ring] at hdiv
    exact hdiv
  -- Step 2: Show `arg (q ε) → π` and deduce the fourth-root jump ratio `β₋⁻¹ * β₊ → i`.
  have hq_arg : Tendsto (fun ε : ℝ ↦ (q ε).arg) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    have hneg_lim : Tendsto (fun ε : ℝ ↦ -q ε) (𝓝[>] (0 : ℝ))
        (𝓝 (((b - x) / (x - a) : ℝ) : ℂ)) := by
      have h := hq_lim.neg
      rw [show -(((x - b) / (x - a) : ℝ) : ℂ) = (((b - x) / (x - a) : ℝ) : ℂ) by
        push_cast; ring] at h
      exact h
    have hpos : 0 < (b - x) / (x - a) := div_pos (sub_pos.mpr hxb) (sub_pos.mpr hax)
    have hslit : (((b - x) / (x - a) : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hpos))
    have harg0 : (((b - x) / (x - a) : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hpos.le
    have h1 : Tendsto (fun ε : ℝ ↦ (-q ε).arg + Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
      have h := ((Complex.continuousAt_arg hslit).tendsto.comp hneg_lim).add
        (tendsto_const_nhds (x := Real.pi))
      rw [harg0, zero_add] at h
      exact h
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    linarith [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hq_im_pos hε)]
  have hratio : Tendsto (fun ε : ℝ ↦
      (globalParametrixBeta a b ((x : ℂ) - (ε : ℂ) * Complex.I))⁻¹ *
        globalParametrixBeta a b ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 Complex.I) := by
    have hI : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using Complex.exp_pi_div_two_mul_I
    have h1 : Tendsto (fun ε : ℝ ↦ Complex.exp ((((q ε).arg / 2 : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 Complex.I) := by
      have harg2 : Tendsto (fun ε : ℝ ↦ (((q ε).arg / 2 : ℝ) : ℂ) * Complex.I)
          (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) := by
        simpa using ((Complex.continuous_ofReal.tendsto _).comp (hq_arg.div_const 2)).mul_const
          Complex.I
      simpa [hI] using harg2.cexp
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hq_conj : (((x : ℂ) - (ε : ℂ) * Complex.I) - (b : ℂ)) /
        (((x : ℂ) - (ε : ℂ) * Complex.I) - (a : ℂ)) = starRingEnd ℂ (q ε) := by
      dsimp only [q]; rw [sub_ofReal_mul_I_eq_conj]; simp
    have harg_ne : (q ε).arg ≠ Real.pi :=
      (Complex.arg_lt_pi_iff.mpr (Or.inr (hq_im_pos hε).ne')).ne
    rw [globalParametrixBeta_def, globalParametrixBeta_def, ← Complex.exp_neg, ← Complex.exp_add,
      hq_conj, Complex.log_conj (q ε) harg_ne]
    congr 1
    have hsub_conj : Complex.log (q ε) - starRingEnd ℂ (Complex.log (q ε)) =
        2 * ((q ε).arg : ℂ) * Complex.I := by
      rw [Complex.sub_conj, Complex.log_im]; push_cast; ring
    push_cast; linear_combination -(1 / 4 : ℂ) * hsub_conj
  -- Step 3: Push the scalar limit through the homomorphism `paramMat` to obtain `lensGlobalJump`.
  have hmat : Tendsto (fun ε : ℝ ↦ paramMat
      ((globalParametrixBeta a b ((x : ℂ) - (ε : ℂ) * Complex.I))⁻¹ *
        globalParametrixBeta a b ((x : ℂ) + (ε : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (paramMat Complex.I)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hinv := hratio.inv₀ Complex.I_ne_zero
    fin_cases i <;> fin_cases j <;>
      simp only [paramMat, Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Fin.isValue]
    · exact (hratio.add hinv).const_mul _
    · exact ((hratio.sub hinv).const_mul _).const_mul _
    · exact ((hratio.sub hinv).const_mul _).const_mul _
    · exact (hratio.add hinv).const_mul _
  rw [paramMat_I] at hmat
  refine hmat.congr fun ε ↦ ?_
  rw [globalParametrix_eq_paramMat, globalParametrix_eq_paramMat,
    paramMat_inv (globalParametrixBeta_ne_zero _ _ _),
    paramMat_mul (inv_ne_zero (globalParametrixBeta_ne_zero _ _ _))
      (globalParametrixBeta_ne_zero _ _ _)]

/-! ### Part 4: Sharpness and Non-Degenerate Witnesses -/

/-- Sharpness of the lens-opening sign condition: if $\mathrm{Re}\, w > 0$, then the $(1, 0)$ entry
of `lensUpperJump (2 * n * w)` diverges in norm to $\infty$ and the matrix does not converge to
$I_2$. -/
theorem not_tendsto_lensUpperJump_atTop_one_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun n : ℕ ↦ ‖lensUpperJump (2 * (n : ℂ) * w) 1 0‖) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦ lensUpperJump (2 * (n : ℂ) * w)) atTop (𝓝 1) := by
  have hnorm : ∀ n : ℕ, ‖lensUpperJump (2 * (n : ℂ) * w) 1 0‖ = Real.exp (2 * (n : ℝ) * w.re) := by
    intro n
    simp only [lensUpperJump_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.isValue, Complex.norm_exp]
    congr 1; simp
  have hdiv : Tendsto (fun n : ℕ ↦ ‖lensUpperJump (2 * (n : ℂ) * w) 1 0‖) atTop atTop := by
    simp_rw [hnorm]
    have hlin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * w.re) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith : 0 < 2 * w.re)).congr fun n ↦ by
        ring
    exact Real.tendsto_exp_atTop.comp hlin
  refine ⟨hdiv, fun hconv ↦ ?_⟩
  have h10 : Tendsto (fun n : ℕ ↦ ‖lensUpperJump (2 * (n : ℂ) * w) 1 0‖) atTop (𝓝 0) := by
    have h1 := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hconv) 1)) 0).norm
    simpa using h1
  obtain ⟨n, h1, h2⟩ := ((h10.eventually (gt_mem_nhds one_pos)).and
    (hdiv.eventually_gt_atTop 1)).exists
  linarith

private theorem equilibriumArcsine_gFunction_witness :
    (eqGFunction equilibriumArcsineMeasure Complex.I).re =
        -MeasureTheory.logPotential equilibriumArcsineMeasure Complex.I ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        MeasureTheory.logPotential equilibriumArcsineMeasure (x : ℂ) = Real.log 2) ∧
      (eqGFunction equilibriumArcsineMeasure (2 : ℂ)).re =
        Real.log (2 + Real.sqrt 3) - Real.log 2 ∧
      (globalParametrix (-1) 1 Complex.I).det = 1 ∧
      Tendsto (fun ε : ℝ ↦ (globalParametrix (-1) 1 ((0 : ℂ) - (ε : ℂ) * Complex.I))⁻¹ *
          globalParametrix (-1) 1 ((0 : ℂ) + (ε : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 lensGlobalJump) := by
  refine ⟨?_, ?_, ?_, det_globalParametrix (-1) 1 Complex.I, ?_⟩
  · exact re_eqGFunction_eq_neg_logPotential equilibriumArcsineMeasure_compl_Icc
      (Or.inl (by simp))
  · exact fun x hx ↦ logPotential_equilibriumArcsineMeasure_of_mem_Icc hx
  · have hre := re_eqGFunction_eq_neg_logPotential equilibriumArcsineMeasure_compl_Icc
      (z := (2 : ℂ)) (Or.inr (by norm_num))
    have hpot := logPotential_equilibriumArcsineMeasure_of_one_lt (x := (2 : ℝ)) (by norm_num)
    rw [hre, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, hpot]; norm_num
  · simpa using tendsto_globalParametrix_jump (a := (-1 : ℝ)) (b := 1) (x := 0)
      (by norm_num) (by norm_num)

private theorem not_tendsto_lensUpperJump_one_of_re_pos_witness :
    ∃ (φ : ℂ → ℂ) (z : ℂ), 0 < (φ z).re ∧
      Tendsto (fun n : ℕ ↦ ‖lensUpperJump (2 * (n : ℂ) * φ z) 1 0‖) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦ lensUpperJump (2 * (n : ℂ) * φ z)) atTop (𝓝 1) :=
  ⟨id, 1, by simp, not_tendsto_lensUpperJump_atTop_one_of_re_pos (by simp)⟩

end PaperLib.RiemannHilbert
