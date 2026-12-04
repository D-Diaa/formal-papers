/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.RadialMaximal
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Regular
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BlaschkeFactorization
import TauCeti.MeasureTheory.Group.Circle

/-!
# Ahern–Clark Singular Factor Elimination for Inner Functions

This module proves the Ahern–Clark theorem (1974) unconditionally under standard Lean axioms: if
$p > 1 / 2$ and $\Theta$ is an inner function on the open unit disc `Metric.ball (0 : ℂ) 1` whose
complex derivative $\Theta'$ belongs to the Hardy space $H^p(\mathbb{D})$, then $\Theta$ has no
non-trivial singular inner factor and is therefore a Blaschke product.

## Proof outline

1. **Circle geometry and radial MVT**: for every inner function $\Theta$, almost every
   $\theta \in (0, 2\pi]$, and every $r \in [0, 1)$,
   $(1 - \|\Theta(r e^{i\theta})\|) / (1 - r) \le N(\Theta')(\theta)$.
2. **Ahern–Clark singular elimination ($p > 1 / 2$)**: factor $\Theta = B S$ with Herglotz measure
   $\mu$ on `Circle` via `exists_blaschke_herglotz_factorization`. Using Vitali covering on
   `Circle`, if $\mu \ne 0$ then $\mu$ is singular to arc-length measure and satisfies
   $\lim_{r \to 0^+} \mu(\overline{B}(\zeta, r)) / r = +\infty$ for $\mu$-a.e. $\zeta$. Selecting a
   stopping radius $r(\zeta)$ with $r(\zeta)^2 \le h \, \mu(\overline{B}(\zeta, r(\zeta)))$ yields
   arc-length measure $\gtrsim \sqrt{h}$ where $N(\Theta') \gtrsim 1 / h$, contradicting
   $N(\Theta') \in L^p$ since $p > 1 / 2$. Hence $\mu = 0$ and $\Theta$ is a Blaschke product.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.norm_exp_I_sub_exp_I_le`: chord-to-arc upper bound on
  the unit circle.
- `PaperLib.Analysis.InnerFunctionRegularity.two_div_pi_mul_abs_le_norm_exp_I_sub`: Jordan lower
  bound relating arc length and chord length on the unit circle.
- `PaperLib.Analysis.InnerFunctionRegularity.one_sub_norm_div_le_radialMaximal`: radial mean-value
  estimate for inner functions.
- `PaperLib.Analysis.InnerFunctionRegularity.exists_blaschkeProduct_of_memDiskHardySpace_deriv`:
  every inner function with $\Theta' \in H^p(\mathbb{D})$ ($p > 1 / 2$) is a Blaschke product.

## References

- P. R. Ahern and D. N. Clark, *On inner functions with $H^p$-derivative*, Michigan Math. J. 21
  (1974), 115–127. DOI: `10.1307/mmj/1029001255`.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal

/-! ### 1. Elementary Circle Geometry and Radial MVT Estimates -/

section GeometryAndMVT

private lemma ray_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

/-- Chord length on the unit circle is bounded above by angle difference. -/
theorem norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt g (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) Set.univ t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have hcomp : HasDerivAt g (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t :=
      (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t hlin
    exact hcomp.hasDerivWithinAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ
    (mem_univ b) (mem_univ a)
  simpa [g, Real.norm_eq_abs] using hmv

private lemma norm_exp_I_sub_exp_I_eq (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  have hsq : ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
      Real.cos_sub a b
    have h2 : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((a - b) / 2)
      have hcs := Real.sin_sq_add_cos_sq ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at h
      linarith
    have hca := Real.sin_sq_add_cos_sq a
    have hcb := Real.sin_sq_add_cos_sq b
    rw [mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ :=
    norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin ((a - b) / 2)| := by positivity
  nlinarith [sq_nonneg
    (‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ -
      2 * |Real.sin ((a - b) / 2)|)]

/-- Jordan's inequality on the unit circle: for $|a - b| \le \pi$,
$(2 / \pi) |a - b| \le \|e^{ia} - e^{ib}\|$. -/
theorem two_div_pi_mul_abs_le_norm_exp_I_sub {a b : ℝ} (hab : |a - b| ≤ Real.pi) :
    (2 / Real.pi) * |a - b| ≤
      ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ := by
  rw [norm_exp_I_sub_exp_I_eq]
  have h0 : 0 ≤ |a - b| / 2 := by positivity
  have h1 : |a - b| / 2 ≤ Real.pi / 2 := by linarith
  have hsin := Real.mul_le_sin h0 h1
  have habs : |Real.sin ((a - b) / 2)| = Real.sin (|a - b| / 2) := by
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg h]))]
    · have hnn : 0 ≤ Real.sin (-(a - b) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos h])
      have hneg : Real.sin ((a - b) / 2) = -Real.sin (-(a - b) / 2) := by
        rw [← Real.sin_neg]
        congr 1
        ring
      rw [abs_of_nonpos h, hneg, abs_neg, abs_of_nonneg hnn]
  rw [habs]
  linarith

private lemma norm_sub_le_radialMaximal_mul {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ (ball 0 1)) (θ : ℝ) {r ρ : ℝ}
    (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (hρ1 : ρ < 1) :
    ENNReal.ofReal ‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      ENNReal.ofReal (ρ - r) * diskRadialMaximal (deriv Θ) θ := by
  by_cases htop : diskRadialMaximal (deriv Θ) θ = ⊤
  · rw [htop]
    rcases eq_or_lt_of_le hrρ with rfl | hlt
    · simp
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne']
      exact le_top
  · set M : ℝ := (diskRadialMaximal (deriv Θ) θ).toReal
    have hM_eq : ENNReal.ofReal M = diskRadialMaximal (deriv Θ) θ :=
      ENNReal.ofReal_toReal htop
    have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let g : ℝ → ℂ := fun t ↦ Θ ((t : ℂ) * ζ)
    have hderiv : ∀ t ∈ Set.Icc r ρ,
        HasDerivWithinAt g (deriv Θ ((t : ℂ) * ζ) * ζ) (Set.Icc r ρ) t := by
      intro t ht
      have ht_ball : (t : ℂ) * ζ ∈ ball (0 : ℂ) 1 :=
        ray_mem_ball (hr0.trans ht.1) (ht.2.trans_lt hρ1) θ
      have hΘ_at : HasDerivAt Θ (deriv Θ ((t : ℂ) * ζ)) ((t : ℂ) * ζ) :=
        (hΘ.differentiableAt (isOpen_ball.mem_nhds ht_ball)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ζ) ζ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
      have hcomp : HasDerivAt g (deriv Θ ((t : ℂ) * ζ) * ζ) t :=
        hΘ_at.comp t hlin
      exact hcomp.hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Icc r ρ, ‖deriv Θ ((t : ℂ) * ζ) * ζ‖ ≤ M := by
      intro t ht
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hle : ENNReal.ofReal ‖deriv Θ ((t : ℂ) * ζ)‖ ≤ diskRadialMaximal (deriv Θ) θ := by
        rw [diskRadialMaximal_def]
        exact le_biSup (fun s : ℝ ↦
          ENNReal.ofReal ‖deriv Θ ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
          ⟨hr0.trans ht.1, ht.2.trans_lt hρ1⟩
      rw [← hM_eq] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hle
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc r ρ) (left_mem_Icc.mpr hrρ) (right_mem_Icc.mpr hrρ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrρ)] at hmv
    calc ENNReal.ofReal ‖g ρ - g r‖
        ≤ ENNReal.ofReal (M * (ρ - r)) := ENNReal.ofReal_le_ofReal hmv
      _ = ENNReal.ofReal (ρ - r) * ENNReal.ofReal M := by
          rw [mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr hrρ)]
      _ = ENNReal.ofReal (ρ - r) * diskRadialMaximal (deriv Θ) θ := by rw [hM_eq]

/-- Radial mean-value estimate: at any angle $\theta$ where $\|\Theta(\rho e^{i\theta})\| \to 1$
as $\rho \to 1^-$, $(1 - \|\Theta(r e^{i\theta})\|) / (1 - r) \le N(\Theta')(\theta)$ for all
$r \in [0, 1)$. -/
theorem one_sub_norm_div_le_radialMaximal {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ)
    {θ : ℝ}
    (hlim : Tendsto (fun ρ : ℝ ↦ ‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      (𝓝[<] 1) (𝓝 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ENNReal.ofReal ((1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (1 - r)) ≤
      diskRadialMaximal (deriv Θ) θ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_ne0 : ENNReal.ofReal (1 - r) ≠ 0 := (ENNReal.ofReal_pos.mpr h1r).ne'
  have hlim_sub : Tendsto
      (fun ρ : ℝ ↦ ENNReal.ofReal (‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ -
        ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖))
      (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hlim.sub tendsto_const_nhds)
  have hle_mul :
      ENNReal.ofReal (1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
        ENNReal.ofReal (1 - r) * diskRadialMaximal (deriv Θ) θ := by
    refine le_of_tendsto hlim_sub ?_
    filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ
    have htri : ‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ -
        ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        ‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
      norm_sub_norm_le _ _
    calc ENNReal.ofReal (‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ -
            ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
        ≤ ENNReal.ofReal ‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
          ENNReal.ofReal_le_ofReal htri
      _ ≤ ENNReal.ofReal (ρ - r) * diskRadialMaximal (deriv Θ) θ :=
          norm_sub_le_radialMaximal_mul hΘ.differentiableOn θ hr0 hρ.1.le hρ.2
      _ ≤ ENNReal.ofReal (1 - r) * diskRadialMaximal (deriv Θ) θ :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith [hρ.2])) _
  have hdiv : ENNReal.ofReal ((1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (1 - r)) =
      ENNReal.ofReal (1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) /
        ENNReal.ofReal (1 - r) :=
    ENNReal.ofReal_div_of_pos h1r
  rw [hdiv, ENNReal.div_le_iff_le_mul (Or.inl h1r_ne0) (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm (diskRadialMaximal (deriv Θ) θ)]
  exact hle_mul

end GeometryAndMVT

/-! ### 2. Ahern–Clark Singular Factor Elimination (`1 / 2 < p`) -/

section SingularElimination

private noncomputable def circleArcMeasure : Measure Circle :=
  (volume.restrict (Set.Ioc 0 (2 * Real.pi))).map Circle.exp

private lemma circleArcMeasure_univ :
    circleArcMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [circleArcMeasure, Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]

private lemma isFiniteMeasure_circleArcMeasure : IsFiniteMeasure circleArcMeasure := by
  refine ⟨?_⟩
  rw [circleArcMeasure_univ]
  exact ENNReal.ofReal_lt_top

private lemma exists_angle_Ioc_circleExp (ζ : Circle) :
    ∃ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), Circle.exp θ = ζ := by
  let α : ℝ := Complex.arg (ζ : ℂ)
  have hα_exp : Circle.exp α = ζ := by
    apply Subtype.ext
    rw [Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h
  by_cases hpos : 0 < α
  · refine ⟨α, ⟨hpos, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩, hα_exp⟩
  · refine ⟨α + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg (ζ : ℂ)],
      by linarith [not_lt.mp hpos]⟩, ?_⟩
    apply Subtype.ext
    rw [Circle.coe_exp, ← hα_exp, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma ofReal_le_circleArcMeasure_closedBall (ζ : Circle) {r : ℝ}
    (_hr0 : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal r ≤ circleArcMeasure (closedBall ζ r) := by
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_angle_Ioc_circleExp ζ
  have hr_pi : r < Real.pi := hr1.trans_lt (by linarith [Real.pi_gt_three])
  rw [circleArcMeasure,
    Measure.map_apply Circle.exp.continuous.measurable isClosed_closedBall.measurableSet,
    Measure.restrict_apply (isClosed_closedBall.measurableSet.preimage
      Circle.exp.continuous.measurable)]
  by_cases hθ_le : θ ≤ Real.pi
  · have hsub : Set.Ioo θ (θ + r) ⊆ Circle.exp ⁻¹' closedBall ζ r ∩ Set.Ioc 0 (2 * Real.pi) := by
      intro t ht
      refine ⟨?_, ⟨hθ_mem.1.trans ht.1, ht.2.le.trans (by linarith)⟩⟩
      rw [mem_preimage, mem_closedBall, ← hθ_eq]
      change dist (Circle.exp t : ℂ) (Circle.exp θ : ℂ) ≤ r
      rw [dist_eq_norm, Circle.coe_exp, Circle.coe_exp]
      exact (norm_exp_I_sub_exp_I_le t θ).trans
        (by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2])
    calc ENNReal.ofReal r = volume (Set.Ioo θ (θ + r)) := by
            rw [Real.volume_Ioo, add_sub_cancel_left]
      _ ≤ volume (Circle.exp ⁻¹' closedBall ζ r ∩ Set.Ioc 0 (2 * Real.pi)) := measure_mono hsub
  · have hsub : Set.Ioo (θ - r) θ ⊆ Circle.exp ⁻¹' closedBall ζ r ∩ Set.Ioc 0 (2 * Real.pi) := by
      intro t ht
      refine ⟨?_, ⟨by linarith [not_le.mp hθ_le, ht.1], ht.2.le.trans hθ_mem.2⟩⟩
      rw [mem_preimage, mem_closedBall, ← hθ_eq]
      change dist (Circle.exp t : ℂ) (Circle.exp θ : ℂ) ≤ r
      rw [dist_eq_norm, Circle.coe_exp, Circle.coe_exp]
      exact (norm_exp_I_sub_exp_I_le t θ).trans
        (by rw [abs_of_neg (sub_neg.mpr ht.2)]; linarith [ht.1])
    calc ENNReal.ofReal r = volume (Set.Ioo (θ - r) θ) := by
            rw [Real.volume_Ioo, sub_sub_cancel]
      _ ≤ volume (Circle.exp ⁻¹' closedBall ζ r ∩ Set.Ioc 0 (2 * Real.pi)) := measure_mono hsub

private lemma countable_of_pairwiseDisjoint_closedBall_circle {u : Set Circle}
    {r : Circle → ℝ} (hr0 : ∀ ζ ∈ u, 0 < r ζ) (hr1 : ∀ ζ ∈ u, r ζ ≤ 1)
    (hdisj : u.PairwiseDisjoint fun ζ ↦ closedBall ζ (r ζ)) :
    u.Countable := by
  have hunion : u = ⋃ n : ℕ, {ζ ∈ u | 1 / ((n : ℝ) + 1) ≤ r ζ} := by
    ext ζ
    simp only [mem_iUnion]
    constructor
    · intro hζ
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r ζ)
      refine ⟨n, hζ, ?_⟩
      have hpos : 0 < r ζ := hr0 ζ hζ
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hpos).mp hn
      nlinarith
    · rintro ⟨_, hζ, _⟩; exact hζ
  rw [hunion]
  refine Set.countable_iUnion fun n ↦ ?_
  let A := {ζ ∈ u | 1 / ((n : ℝ) + 1) ≤ r ζ}
  refine Set.Finite.countable ?_
  by_contra hinf
  have hinf' : A.Infinite := hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * Real.pi) * ((n : ℝ) + 1))
  obtain ⟨F, hFA, hFcard⟩ := hinf'.exists_subset_card_eq N
  have hdisjF : (F : Set Circle).PairwiseDisjoint fun ζ ↦ closedBall ζ (r ζ) :=
    hdisj.subset (hFA.trans fun _ h ↦ h.1)
  have hsum_le : ∑ ζ ∈ F, circleArcMeasure (closedBall ζ (r ζ)) ≤ circleArcMeasure Set.univ := by
    rw [← measure_biUnion_finset hdisjF (fun _ _ ↦ isClosed_closedBall.measurableSet)]
    exact measure_mono (subset_univ _)
  have hterm : ∀ ζ ∈ F,
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ circleArcMeasure (closedBall ζ (r ζ)) :=
    fun ζ hζ ↦ (ENNReal.ofReal_le_ofReal (hFA hζ).2).trans
      (ofReal_le_circleArcMeasure_closedBall ζ (hr0 ζ (hFA hζ).1) (hr1 ζ (hFA hζ).1))
  have hcard_le : ENNReal.ofReal ((N : ℝ) * (1 / ((n : ℝ) + 1))) ≤
      ENNReal.ofReal (2 * Real.pi) := by
    calc ENNReal.ofReal ((N : ℝ) * (1 / ((n : ℝ) + 1)))
        = ∑ _ζ ∈ F, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ ∑ ζ ∈ F, circleArcMeasure (closedBall ζ (r ζ)) := Finset.sum_le_sum hterm
      _ ≤ circleArcMeasure Set.univ := hsum_le
      _ = ENNReal.ofReal (2 * Real.pi) := circleArcMeasure_univ
  have hreal := (ENNReal.ofReal_le_ofReal_iff Real.two_pi_pos.le).mp hcard_le
  have hmul : (N : ℝ) ≤ (2 * Real.pi) * ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_iff₀ hpos] at hreal
    exact hreal
  linarith

private lemma poisson_integral_ge_of_closedBall {μ : Measure Circle} [IsFiniteMeasure μ]
    {ζ ξ : Circle} {h r : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (_hr0 : 0 < r) (hhr : h ≤ r)
    (hξ : ξ ∈ closedBall ζ r) :
    (h / (9 * r ^ 2)) * μ.real (closedBall ζ r) ≤
      ∫ η : Circle,
        (1 - ‖(((1 - h : ℝ) : ℂ) * (ξ : ℂ))‖ ^ 2) /
          ‖(η : ℂ) - ((1 - h : ℝ) : ℂ) * (ξ : ℂ)‖ ^ 2 ∂μ := by
  let w : ℂ := ((1 - h : ℝ) : ℂ) * (ξ : ℂ)
  have hw_norm : ‖w‖ = 1 - h := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]
  have hcont : Continuous (fun η : Circle ↦ (1 - ‖w‖ ^ 2) / ‖(η : ℂ) - w‖ ^ 2) := by
    refine continuous_const.div ?_ (fun η ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
    · exact ((continuous_subtype_val.sub continuous_const).norm).pow 2
    · intro h0
      have heq : (η : ℂ) = w := sub_eq_zero.mp h0
      have h1 : ‖w‖ = 1 := by rw [← heq, Circle.norm_coe]
      linarith [hw_norm]
  have hint : Integrable (fun η : Circle ↦ (1 - ‖w‖ ^ 2) / ‖(η : ℂ) - w‖ ^ 2) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : ∀ η : Circle, 0 ≤ (1 - ‖w‖ ^ 2) / ‖(η : ℂ) - w‖ ^ 2 := fun η ↦ by
    refine div_nonneg ?_ (sq_nonneg _)
    rw [hw_norm]; nlinarith
  have hpt : ∀ η ∈ closedBall ζ r,
      h / (9 * r ^ 2) ≤ (1 - ‖w‖ ^ 2) / ‖(η : ℂ) - w‖ ^ 2 := by
    intro η hη
    have hηξ : ‖(η : ℂ) - (ξ : ℂ)‖ ≤ 2 * r := by
      have h1 : dist (η : ℂ) (ξ : ℂ) ≤ dist η ζ + dist ξ ζ := dist_triangle_right η ξ ζ
      rw [dist_eq_norm] at h1
      linarith [mem_closedBall.mp hη, mem_closedBall.mp hξ]
    have hden_le : ‖(η : ℂ) - w‖ ≤ 3 * r := by
      have heq : (η : ℂ) - w = ((η : ℂ) - (ξ : ℂ)) + (h : ℂ) * (ξ : ℂ) := by
        dsimp only [w]; push_cast; ring
      rw [heq]
      calc ‖((η : ℂ) - (ξ : ℂ)) + (h : ℂ) * (ξ : ℂ)‖
          ≤ ‖(η : ℂ) - (ξ : ℂ)‖ + ‖(h : ℂ) * (ξ : ℂ)‖ := norm_add_le _ _
        _ = ‖(η : ℂ) - (ξ : ℂ)‖ + h := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le, Circle.norm_coe, mul_one]
        _ ≤ 2 * r + r := by linarith
        _ = 3 * r := by ring
    have hden_pos : 0 < ‖(η : ℂ) - w‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have heq : (η : ℂ) = w := sub_eq_zero.mp h0
      have h1 : ‖w‖ = 1 := by rw [← heq, Circle.norm_coe]
      linarith [hw_norm]
    have hden2 : ‖(η : ℂ) - w‖ ^ 2 ≤ 9 * r ^ 2 := by
      calc ‖(η : ℂ) - w‖ ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ hden_pos.le hden_le 2
        _ = 9 * r ^ 2 := by ring
    have hnum_ge : h ≤ 1 - ‖w‖ ^ 2 := by
      rw [hw_norm]; nlinarith
    calc h / (9 * r ^ 2)
        ≤ h / ‖(η : ℂ) - w‖ ^ 2 :=
          div_le_div_of_nonneg_left hh0.le (sq_pos_of_pos hden_pos) hden2
      _ ≤ (1 - ‖w‖ ^ 2) / ‖(η : ℂ) - w‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum_ge (sq_nonneg _)
  have h1 : ∫ η in closedBall ζ r, (h / (9 * r ^ 2)) ∂μ ≤
      ∫ η in closedBall ζ r, (1 - ‖w‖ ^ 2) / ‖(η : ℂ) - w‖ ^ 2 ∂μ :=
    setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top μ _).ne))
      hint.integrableOn isClosed_closedBall.measurableSet hpt
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  refine h1.trans ?_
  exact setIntegral_le_integral hint (ae_of_all _ hnonneg)

private lemma ennreal_tsum_sq_le_sq_tsum {α : Type*} (f : α → ℝ≥0∞) :
    (∑' a, f a ^ 2) ≤ (∑' a, f a) ^ 2 := by
  rw [sq, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a ↦ ?_
  rw [sq]
  have ha : f a ≤ ∑' b, f b := by simpa using sum_le_tsum ({a} : Finset α) (f := f)
  exact mul_le_mul_right ha (f a)

private lemma measure_zero_of_singular_and_memDiskHardySpace_deriv {p : ℝ} (hp₁ : 1 / 2 < p)
    {Θ B S : ℂ → ℂ} {μ : Measure Circle} [IsFiniteMeasure μ]
    (hΘ : IsDiskInnerFunction Θ) (hB : IsDiskInnerFunction B) (hS : IsDiskInnerFunction S)
    (hΘ_mul : ∀ w ∈ ball (0 : ℂ) 1, Θ w = B w * S w)
    (hS_log : ∀ w ∈ ball (0 : ℂ) 1,
      -Real.log ‖S w‖ = ∫ η : Circle, (1 - ‖w‖ ^ 2) / ‖(η : ℂ) - w‖ ^ 2 ∂μ)
    (hderiv : MemDiskHardySpace (deriv Θ) p) :
    μ = 0 := by
  by_contra hμ_ne
  have hp0 : 0 < p := by linarith
  have hμ_univ_pos : 0 < μ Set.univ :=
    pos_iff_ne_zero.mpr (fun h0 ↦ hμ_ne (Measure.measure_univ_eq_zero.mp h0))
  set c : ℝ := μ.real Set.univ
  have hc_pos : 0 < c := ENNReal.toReal_pos hμ_univ_pos.ne' (measure_ne_top μ Set.univ)
  have hc_eq : ENNReal.ofReal c = μ Set.univ := ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)
  -- Step 1: On the set `G` where `μ(B(ζ, h)) / h → 0`, we have `μ G = 0` via Vitali.
  let G : Set Circle :=
    {ζ : Circle | Tendsto (fun h : ℝ ↦ μ.real (closedBall ζ h) / h) (𝓝[>] 0) (𝓝 0)}
  have hμG : μ G = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hμG_le : ∀ δ : ℝ, 0 < δ → μ G ≤ ENNReal.ofReal (8 * Real.pi * δ) := by
      intro δ hδ
      have hr_ex : ∀ ζ ∈ G, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧
          μ.real (closedBall ζ (4 * r)) ≤ δ * (4 * r) := by
        intro ζ hζ
        have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
            (0 < s ∧ s < 1 / 2) ∧ μ.real (closedBall ζ s) / s < δ :=
          Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
            (hζ.eventually (Iio_mem_nhds hδ))
        obtain ⟨s, ⟨hs0, hs1⟩, hs_lt⟩ := hev.exists
        refine ⟨s / 4, by linarith, by linarith, ?_⟩
        rw [show 4 * (s / 4) = s by ring]
        exact ((div_lt_iff₀ hs0).mp hs_lt).le
      classical
      let r : Circle → ℝ := fun ζ ↦ if h : ζ ∈ G then (hr_ex ζ h).choose else 0
      have hr_spec : ∀ ζ ∈ G, 0 < r ζ ∧ r ζ ≤ 1 / 8 ∧
          μ.real (closedBall ζ (4 * r ζ)) ≤ δ * (4 * r ζ) := fun ζ hζ ↦ by
        simp only [r, dite_eq_left hζ]
        exact (hr_ex ζ hζ).choose_spec
      obtain ⟨u, huG, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall G id r (1 / 8)
          (fun ζ hζ ↦ (hr_spec ζ hζ).2.1) 4 (by norm_num)
      have hu_cnt : u.Countable :=
        countable_of_pairwiseDisjoint_closedBall_circle
          (fun ζ hζ ↦ (hr_spec ζ (huG hζ)).1)
          (fun ζ hζ ↦ (hr_spec ζ (huG hζ)).2.1.trans (by norm_num)) hu_disj
      have hG_sub : G ⊆ ⋃ ζ ∈ u, closedBall ζ (4 * r ζ) := by
        intro ζ hζ
        obtain ⟨ξ, hξu, hsub⟩ := hu_cov ζ hζ
        exact mem_biUnion hξu (hsub (mem_closedBall_self (hr_spec ζ hζ).1.le))
      have : Countable u := hu_cnt.to_subtype
      calc μ G ≤ μ (⋃ ζ ∈ u, closedBall ζ (4 * r ζ)) := measure_mono hG_sub
        _ = μ (⋃ ζ : u, closedBall ζ.1 (4 * r ζ.1)) := by rw [biUnion_eq_iUnion]
        _ ≤ ∑' ζ : u, μ (closedBall ζ.1 (4 * r ζ.1)) := measure_iUnion_le _
        _ ≤ ∑' ζ : u, ENNReal.ofReal (4 * δ * r ζ.1) := by
            refine tsum_le_tsum fun ζ ↦ ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
              show 4 * δ * r ζ.1 = δ * (4 * r ζ.1) by ring]
            exact ENNReal.ofReal_le_ofReal (hr_spec ζ.1 (huG ζ.2)).2.2
        _ = ENNReal.ofReal (4 * δ) * ∑' ζ : u, ENNReal.ofReal (r ζ.1) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext ζ
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (4 * δ) * ∑' ζ : u, circleArcMeasure (closedBall ζ.1 (r ζ.1)) := by
            refine mul_le_mul_right (tsum_le_tsum fun ζ ↦ ?_) _
            exact ofReal_le_circleArcMeasure_closedBall ζ.1 (hr_spec ζ.1 (huG ζ.2)).1
              ((hr_spec ζ.1 (huG ζ.2)).2.1.trans (by norm_num))
        _ = ENNReal.ofReal (4 * δ) * circleArcMeasure (⋃ ζ : u, closedBall ζ.1 (r ζ.1)) := by
            congr 1
            exact (measure_iUnion (f := fun ζ : u ↦ closedBall ζ.1 (r ζ.1))
              (fun a b hab ↦ hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
              (fun _ ↦ isClosed_closedBall.measurableSet)).symm
        _ ≤ ENNReal.ofReal (4 * δ) * circleArcMeasure Set.univ :=
            mul_le_mul_right (measure_mono (subset_univ _)) _
        _ = ENNReal.ofReal (8 * Real.pi * δ) := by
            rw [circleArcMeasure_univ, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    set ε' : ℝ := (ε : ℝ) / (8 * Real.pi + 1)
    have hε'_pos : 0 < ε' := div_pos hε (by positivity)
    refine (hμG_le ε' hε'_pos).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [ε']
    have hden : 0 < 8 * Real.pi + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [ε.coe_nonneg]
  -- Step 2: `Circle.exp θ ∈ G` for a.e. `θ ∈ Ioc 0 (2π)`, giving a null Borel set `E₀`
  -- with `μ E₀ᶜ = 0`.
  have hae_G : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), Circle.exp θ ∈ G := by
    filter_upwards [hS.ae_tendsto_norm_one] with θ hθ
    change Tendsto (fun h : ℝ ↦ μ.real (closedBall (Circle.exp θ) h) / h) (𝓝[>] 0) (𝓝 0)
    have h1 : Tendsto
        (fun h : ℝ ↦ 9 * (-Real.log ‖S (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖))
        (𝓝[>] 0) (𝓝 0) := by
      have hsub_lim : Tendsto (fun h : ℝ ↦ 1 - h) (𝓝[>] 0) (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun h : ℝ ↦ 1 - h) := continuous_const.sub continuous_id
          simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          change 1 - h < 1
          linarith [mem_Ioi.mp hh]
      have hnorm_lim : Tendsto
          (fun h : ℝ ↦ ‖S (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
          (𝓝[>] 0) (𝓝 1) := hθ.comp hsub_lim
      have hlog_lim : Tendsto
          (fun h : ℝ ↦ -Real.log ‖S (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.log_one] using
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hnorm_lim).neg
      simpa using hlog_lim.const_mul (9 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_nonneg ENNReal.toReal_nonneg (mem_Ioi.mp hh).le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
      have hpoi := poisson_integral_ge_of_closedBall (μ := μ) (ζ := Circle.exp θ)
        (ξ := Circle.exp θ) hh.1 (by linarith [hh.2]) hh.1 le_rfl (mem_closedBall_self hh.1.le)
      have hw_ball : ((1 - h : ℝ) : ℂ) * (Circle.exp θ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [Circle.coe_exp]
        exact ray_mem_ball (by linarith [hh.2]) (by linarith [hh.1]) θ
      rw [← hS_log _ hw_ball, Circle.coe_exp] at hpoi
      have hsimp : h / (9 * h ^ 2) = (9 * h)⁻¹ := by
        field_simp [hh.1.ne']
      rw [hsimp] at hpoi
      have hmul := mul_le_mul_of_nonneg_left hpoi (by positivity : (0 : ℝ) ≤ 9)
      have hleft : 9 * ((9 * h)⁻¹ * μ.real (closedBall (Circle.exp θ) h)) =
          μ.real (closedBall (Circle.exp θ) h) / h := by
        field_simp [hh.1.ne']
      linarith
  have hnull_pre : volume ({θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | Circle.exp θ ∉ G}) = 0 := by
    have h0 := ae_iff.mp hae_G
    rwa [Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm] at h0
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_pre
  let N' : Set ℝ := N ∩ Set.Ioc 0 (2 * Real.pi)
  have hN'_meas : MeasurableSet N' := hN_meas.inter measurableSet_Ioc
  have hN'_zero : volume N' = 0 := measure_mono_null Set.inter_subset_left hN_zero
  let E₀ : Set Circle := Circle.exp '' N'
  have hE₀_sub_G : Gᶜ ⊆ E₀ := by
    intro ζ hζ
    obtain ⟨θ, hθ_mem, rfl⟩ := exists_angle_Ioc_circleExp ζ
    exact ⟨θ, ⟨hN_sub ⟨hθ_mem, hζ⟩, hθ_mem⟩, rfl⟩
  have hE₀_arc_zero : circleArcMeasure E₀ = 0 := by
    have hpre : Circle.exp ⁻¹' E₀ ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆ N' := by
      intro θ ⟨⟨φ, hφN', hφeq⟩, hθ_mem⟩
      have hEq : θ = φ := by
        have h1 : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
          simpa [Circle.coe_exp] using congrArg Subtype.val hφeq
        rw [Complex.exp_eq_exp_iff_exists_int] at h1
        obtain ⟨k, hk⟩ := h1
        have hreal : φ = θ + (k : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hk
          simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero, zero_mul,
            sub_zero] at this
          linarith
        have hk0 : k = 0 := by
          by_contra hk_ne
          have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have hdiff : |φ - θ| < 2 * Real.pi := by
            rw [abs_lt]
            constructor <;> linarith [hφN'.2.1, hφN'.2.2, hθ_mem.1, hθ_mem.2]
          have hdiff_eq : |φ - θ| = |(k : ℝ)| * (2 * Real.pi) := by
            rw [hreal, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
          nlinarith [Real.two_pi_pos]
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at hreal
        exact hreal.symm
      rwa [hEq]
    have hE₀_meas : MeasurableSet E₀ := by
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      have hexp : Circle.exp ∘ ((↑) : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ) =
          AddCircle.homeomorphCircle' ∘ (AddCircle.measurableEquivIoc (2 * Real.pi) 0).symm := by
        funext θ
        rw [Function.comp_apply, Function.comp_apply,
          (MeasurableEquiv.symm_apply_eq _).2 (AddCircle.equivIoc_coe_eq θ.2).symm,
          AddCircle.homeomorphCircle'_apply_mk]
      have he : MeasurableEmbedding (Circle.exp ∘ ((↑) : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ)) :=
        hexp ▸ AddCircle.homeomorphCircle'.toMeasurableEquiv.measurableEmbedding.comp
          (AddCircle.measurableEquivIoc (2 * Real.pi) 0).symm.measurableEmbedding
      have hsub_meas : MeasurableSet (((↑) : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ) ⁻¹' N') :=
        hN'_meas.preimage measurable_subtype_coe
      have himg : (Circle.exp ∘ ((↑) : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ)) ''
          (((↑) : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ) ⁻¹' N') = E₀ := by
        ext ζ
        simp only [mem_image, Function.comp_apply, mem_preimage, Subtype.exists, mem_Ioc, zero_add]
        constructor
        · rintro ⟨θ, _, hθN', rfl⟩; exact ⟨θ, hθN', rfl⟩
        · rintro ⟨θ, hθN', rfl⟩; exact ⟨θ, hθN'.2, hθN', rfl⟩
      rw [← himg]
      exact he.measurableSet_image.mpr hsub_meas
    rw [circleArcMeasure, Measure.map_apply Circle.exp.continuous.measurable hE₀_meas,
      Measure.restrict_apply (hE₀_meas.preimage Circle.exp.continuous.measurable)]
    exact measure_mono_null hpre hN'_zero
  have hμE₀c : μ E₀ᶜ = 0 := measure_mono_null (Set.compl_subset_comm.mp hE₀_sub_G) hμG
  -- Step 3: `μ B₁ = 0` where `B₁ = {ζ ∈ E₀ | ∀ δ > 0, ∃ s ∈ (0, δ), μ.real (closedBall ζ s) < s}`.
  let B₁ : Set Circle :=
    {ζ ∈ E₀ | ∀ δ : ℝ, 0 < δ → ∃ s ∈ Set.Ioo 0 δ, μ.real (closedBall ζ s) < s}
  have hμB₁ : μ B₁ = 0 := by
    have : IsFiniteMeasure circleArcMeasure := isFiniteMeasure_circleArcMeasure
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hε4 : 0 < (ε : ℝ≥0∞) / 4 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
    obtain ⟨U, hE₀U, hUopen, hU_lt⟩ :=
      E₀.exists_isOpen_lt_of_lt (μ := circleArcMeasure) ((ε : ℝ≥0∞) / 4)
        (by rw [hE₀_arc_zero]; exact hε4)
    have hr_ex : ∀ ζ ∈ B₁, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧
        closedBall ζ (4 * r) ⊆ U ∧ μ.real (closedBall ζ (4 * r)) < 4 * r := by
      intro ζ hζ
      obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.isOpen_iff.mp hUopen ζ (hE₀U hζ.1)
      let δ : ℝ := min (δ₀ / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
      obtain ⟨s, ⟨hs0, hsδ⟩, hs_lt⟩ := hζ.2 δ hδ_pos
      refine ⟨s / 4, by linarith, by linarith [hsδ.trans_le (min_le_right _ _)], ?_, ?_⟩
      · rw [show 4 * (s / 4) = s by ring]
        exact (closedBall_subset_ball (by linarith [hsδ.trans_le (min_le_left _ _)])).trans
          hball_sub
      · rw [show 4 * (s / 4) = s by ring]; exact hs_lt
    classical
    let r : Circle → ℝ := fun ζ ↦ if h : ζ ∈ B₁ then (hr_ex ζ h).choose else 0
    have hr_spec : ∀ ζ ∈ B₁, 0 < r ζ ∧ r ζ ≤ 1 / 8 ∧
        closedBall ζ (4 * r ζ) ⊆ U ∧ μ.real (closedBall ζ (4 * r ζ)) < 4 * r ζ := fun ζ hζ ↦ by
      simp only [r, dite_eq_left hζ]
      exact (hr_ex ζ hζ).choose_spec
    obtain ⟨u, huB, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall B₁ id r (1 / 8)
        (fun ζ hζ ↦ (hr_spec ζ hζ).2.1) 4 (by norm_num)
    have hu_cnt : u.Countable :=
      countable_of_pairwiseDisjoint_closedBall_circle
        (fun ζ hζ ↦ (hr_spec ζ (huB hζ)).1)
        (fun ζ hζ ↦ (hr_spec ζ (huB hζ)).2.1.trans (by norm_num)) hu_disj
    have : Countable u := hu_cnt.to_subtype
    have hB_sub : B₁ ⊆ ⋃ ζ ∈ u, closedBall ζ (4 * r ζ) := by
      intro ζ hζ
      obtain ⟨ξ, hξu, hsub⟩ := hu_cov ζ hζ
      exact mem_biUnion hξu (hsub (mem_closedBall_self (hr_spec ζ hζ).1.le))
    have hu_sub_U : (⋃ ζ : u, closedBall ζ.1 (r ζ.1)) ⊆ U := by
      refine iUnion_subset fun ζ ↦ ?_
      exact (closedBall_subset_closedBall (by linarith [(hr_spec ζ.1 (huB ζ.2)).1])).trans
        (hr_spec ζ.1 (huB ζ.2)).2.2.1
    calc μ B₁ ≤ μ (⋃ ζ ∈ u, closedBall ζ (4 * r ζ)) := measure_mono hB_sub
      _ = μ (⋃ ζ : u, closedBall ζ.1 (4 * r ζ.1)) := by rw [biUnion_eq_iUnion]
      _ ≤ ∑' ζ : u, μ (closedBall ζ.1 (4 * r ζ.1)) := measure_iUnion_le _
      _ ≤ ∑' ζ : u, ENNReal.ofReal (4 * r ζ.1) := by
          refine tsum_le_tsum fun ζ ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal (hr_spec ζ.1 (huB ζ.2)).2.2.2.le
      _ = 4 * ∑' ζ : u, ENNReal.ofReal (r ζ.1) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext ζ
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      _ ≤ 4 * ∑' ζ : u, circleArcMeasure (closedBall ζ.1 (r ζ.1)) := by
          refine mul_le_mul_right (tsum_le_tsum fun ζ ↦ ?_) _
          exact ofReal_le_circleArcMeasure_closedBall ζ.1 (hr_spec ζ.1 (huB ζ.2)).1
            ((hr_spec ζ.1 (huB ζ.2)).2.1.trans (by norm_num))
      _ = 4 * circleArcMeasure (⋃ ζ : u, closedBall ζ.1 (r ζ.1)) := by
          congr 1
          exact (measure_iUnion (f := fun ζ : u ↦ closedBall ζ.1 (r ζ.1))
            (fun a b hab ↦ hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
            (fun _ ↦ isClosed_closedBall.measurableSet)).symm
      _ ≤ 4 * circleArcMeasure U := mul_le_mul_right (measure_mono hu_sub_U) _
      _ ≤ 4 * ((ε : ℝ≥0∞) / 4) := mul_le_mul_right hU_lt.le _
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  -- Step 4: Find `N` such that `K_N := {ζ ∈ E₀ | ∀ r ∈ (0, 1/(N+1)), r ≤ μ.real (closedBall ζ r)}`
  -- has `μ K_N ≥ c / 2`.
  let K : ℕ → Set Circle := fun n ↦
    {ζ ∈ E₀ | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), r ≤ μ.real (closedBall ζ r)}
  have hK_mono : Monotone K := fun m n hmn ζ hζ ↦
    ⟨hζ.1, fun r hr ↦ hζ.2 r ⟨hr.1, hr.2.trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩⟩
  have hK_cov : E₀ \ B₁ ⊆ ⋃ n : ℕ, K n := by
    intro ζ ⟨hζE, hζB⟩
    have hnot : ¬ ∀ δ : ℝ, 0 < δ → ∃ s ∈ Set.Ioo 0 δ, μ.real (closedBall ζ s) < s :=
      fun h ↦ hζB ⟨hζE, h⟩
    push Not at hnot
    obtain ⟨δ, hδ, hge⟩ := hnot
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine mem_iUnion.mpr ⟨n, hζE, fun r hr ↦ hge r ⟨hr.1, hr.2.trans ?_⟩⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hδ).mp hn
    nlinarith
  have hμ_iUnion : μ (⋃ n : ℕ, K n) = μ Set.univ := by
    refine le_antisymm (measure_mono (subset_univ _)) ?_
    have hsub : (Set.univ : Set Circle) ⊆ (⋃ n : ℕ, K n) ∪ B₁ ∪ E₀ᶜ := by
      intro ζ _
      by_cases hE : ζ ∈ E₀
      · by_cases hB : ζ ∈ B₁
        · exact Or.inl (Or.inr hB)
        · exact Or.inl (Or.inl (hK_cov ⟨hE, hB⟩))
      · exact Or.inr hE
    calc μ Set.univ ≤ μ (((⋃ n : ℕ, K n) ∪ B₁) ∪ E₀ᶜ) := measure_mono hsub
      _ ≤ μ ((⋃ n : ℕ, K n) ∪ B₁) + μ E₀ᶜ := measure_union_le _ _
      _ ≤ μ (⋃ n : ℕ, K n) + μ B₁ + μ E₀ᶜ := add_le_add_left (measure_union_le _ _) _
      _ = μ (⋃ n : ℕ, K n) := by rw [hμB₁, hμE₀c, add_zero, add_zero]
  have hsup : ⨆ n : ℕ, μ (K n) = ENNReal.ofReal c := by
    rw [← hK_mono.measure_iUnion, hμ_iUnion, hc_eq]
  have hhalf_lt : ENNReal.ofReal (c / 2) < ⨆ n : ℕ, μ (K n) := by
    rw [hsup]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (half_lt_self hc_pos)
  obtain ⟨N, hN_gt⟩ := lt_iSup_iff.mp hhalf_lt
  -- Step 5: For every small `h > 0`, construct a measurable subset `Uh ⊆ Circle` with
  -- `circleArcMeasure Uh ≥ β * √h` on which `diskRadialMaximal (deriv Θ) ≥ α₀ / h`.
  set α₀ : ℝ := 1 - Real.exp (-1 / 9)
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) / 9 < 0)]
  set β : ℝ := min (1 / 8) (Real.sqrt (c / 32))
  have hβ_pos : 0 < β := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  set I_rad : ℝ≥0∞ :=
    ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), diskRadialMaximal (deriv Θ) θ ^ p
  have hI_lt_top : I_rad < ⊤ := lintegral_diskRadialMaximal_rpow_lt_top hderiv
  have hlower : ∀ h : ℝ, 0 < h → h < min (1 / (2 * ((N : ℝ) + 1))) (1 / 10) →
      ENNReal.ofReal (β * α₀ ^ p * h ^ (1 / 2 - p)) ≤ I_rad := by
    intro h hh0 hh_lt
    have hh_N : h < 1 / ((N : ℝ) + 1) := by
      have h1 := hh_lt.trans_le (min_le_left _ _)
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have : 1 / (2 * ((N : ℝ) + 1)) < 1 / ((N : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
      exact h1.trans this
    have hh_10 : h < 1 / 10 := hh_lt.trans_le (min_le_right _ _)
    have hh_half : h ≤ 1 / 2 := by linarith
    let A : Circle → Set ℝ := fun ζ ↦
      {r ∈ Set.Icc h (1 / 2) | r ^ 2 ≤ h * μ.real (closedBall ζ r)}
    let r : Circle → ℝ := fun ζ ↦ sSup (A ζ)
    have hr_mem : ∀ ζ ∈ K N, r ζ ∈ A ζ := by
      intro ζ hζ
      have hh_mem : h ∈ A ζ := by
        refine ⟨⟨le_rfl, hh_half⟩, ?_⟩
        have hge : h ≤ μ.real (closedBall ζ h) := hζ.2 h ⟨hh0, hh_N⟩
        nlinarith
      have hbdd : BddAbove (A ζ) := ⟨1 / 2, fun s hs ↦ hs.1.2⟩
      have hr_ge : h ≤ r ζ := le_csSup hbdd hh_mem
      have hr_le : r ζ ≤ 1 / 2 := csSup_le ⟨h, hh_mem⟩ (fun s hs ↦ hs.1.2)
      refine ⟨⟨hr_ge, hr_le⟩, ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : r ζ - min (ε / (2 * (r ζ + 1))) (r ζ) < r ζ := by
        have : 0 < min (ε / (2 * (r ζ + 1))) (r ζ) :=
          lt_min (div_pos hε (by linarith)) (lt_of_lt_of_le hh0 hr_ge)
        linarith
      obtain ⟨s, hsA, hs_gt⟩ := exists_lt_of_lt_csSup ⟨h, hh_mem⟩ hlt
      have hs_le : s ≤ r ζ := le_csSup hbdd hsA
      have hμ_mono : μ.real (closedBall ζ s) ≤ μ.real (closedBall ζ (r ζ)) :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (closedBall_subset_closedBall hs_le))
      have hs_sq : s ^ 2 ≤ h * μ.real (closedBall ζ (r ζ)) :=
        hsA.2.trans (mul_le_mul_of_nonneg_left hμ_mono hh0.le)
      have hdiff : r ζ - s ≤ ε / (2 * (r ζ + 1)) := by
        have := min_le_left (ε / (2 * (r ζ + 1))) (r ζ)
        linarith
      have hsq_diff : r ζ ^ 2 - s ^ 2 ≤ ε := by
        have hr1_pos : 0 < 2 * (r ζ + 1) := by linarith
        have hsum : r ζ + s ≤ 2 * (r ζ + 1) := by linarith
        have hmul : (r ζ - s) * (r ζ + s) ≤ (ε / (2 * (r ζ + 1))) * (2 * (r ζ + 1)) :=
          mul_le_mul hdiff hsum (by linarith [hsA.1.1]) (div_nonneg hε.le hr1_pos.le)
        have hcancel : (ε / (2 * (r ζ + 1))) * (2 * (r ζ + 1)) = ε :=
          div_mul_cancel₀ ε hr1_pos.ne'
        nlinarith
      linarith
    obtain ⟨u, huK, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (K N) id r (1 / 2)
        (fun ζ hζ ↦ (hr_mem ζ hζ).1.2) 4 (by norm_num)
    have hu_cnt : u.Countable :=
      countable_of_pairwiseDisjoint_closedBall_circle
        (fun ζ hζ ↦ lt_of_lt_of_le hh0 (hr_mem ζ (huK hζ)).1.1)
        (fun ζ hζ ↦ (hr_mem ζ (huK hζ)).1.2.trans (by norm_num)) hu_disj
    have : Countable u := hu_cnt.to_subtype
    let Uh : Set Circle := ⋃ ζ : u, closedBall ζ.1 (r ζ.1)
    have hUh_meas : MeasurableSet Uh :=
      MeasurableSet.iUnion fun _ ↦ isClosed_closedBall.measurableSet
    -- Lower bound on `circleArcMeasure Uh`.
    have hUh_arc : ENNReal.ofReal (β * Real.sqrt h) ≤ circleArcMeasure Uh := by
      have hUh_eq : circleArcMeasure Uh = ∑' ζ : u, circleArcMeasure (closedBall ζ.1 (r ζ.1)) :=
        measure_iUnion (fun (a b : u) hab ↦ hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
          (fun _ ↦ isClosed_closedBall.measurableSet)
      by_cases hbig : ∃ ζ ∈ u, 1 / 8 < r ζ
      · obtain ⟨ζ, hζu, hζbig⟩ := hbig
        have hsqrt_le : Real.sqrt h ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        calc ENNReal.ofReal (β * Real.sqrt h)
            ≤ ENNReal.ofReal (1 / 8) :=
              ENNReal.ofReal_le_ofReal
                (by nlinarith [min_le_left (1 / 8) (Real.sqrt (c / 32)), hβ_pos])
          _ ≤ ENNReal.ofReal (r ζ) := ENNReal.ofReal_le_ofReal hζbig.le
          _ ≤ circleArcMeasure (closedBall ζ (r ζ)) :=
              ofReal_le_circleArcMeasure_closedBall ζ (lt_of_lt_of_le hh0 (hr_mem ζ (huK hζu)).1.1)
                ((hr_mem ζ (huK hζu)).1.2.trans (by norm_num))
          _ ≤ circleArcMeasure Uh :=
              measure_mono (subset_iUnion (fun x : u ↦ closedBall x.1 (r x.1)) ⟨ζ, hζu⟩)
      · push Not at hbig
        have hKN_sub : K N ⊆ ⋃ ζ : u, closedBall ζ.1 (4 * r ζ.1) := by
          intro ζ hζ
          obtain ⟨ξ, hξu, hsub⟩ := hu_cov ζ hζ
          exact mem_iUnion.mpr ⟨⟨ξ, hξu⟩, hsub (mem_closedBall_self
            (lt_of_lt_of_le hh0 (hr_mem ζ hζ).1.1).le)⟩
        have h4r_bound : ∀ ζ : u,
            μ (closedBall ζ.1 (4 * r ζ.1)) ≤ ENNReal.ofReal ((16 / h) * r ζ.1 ^ 2) := by
          intro ζ
          have hr_pos : 0 < r ζ.1 := lt_of_lt_of_le hh0 (hr_mem ζ.1 (huK ζ.2)).1.1
          have h4r_in : 4 * r ζ.1 ∈ Set.Icc h (1 / 2) :=
            ⟨by linarith [(hr_mem ζ.1 (huK ζ.2)).1.1], by linarith [hbig ζ.1 ζ.2]⟩
          have hnotA : 4 * r ζ.1 ∉ A ζ.1 := by
            intro hmem
            have hbdd : BddAbove (A ζ.1) := ⟨1 / 2, fun s hs ↦ hs.1.2⟩
            have hle := le_csSup hbdd hmem
            change 4 * r ζ.1 ≤ r ζ.1 at hle
            linarith
          have hlt : h * μ.real (closedBall ζ.1 (4 * r ζ.1)) < (4 * r ζ.1) ^ 2 := by
            by_contra hge
            exact hnotA ⟨h4r_in, not_lt.mp hge⟩
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, le_div_iff₀' hh0]
          dsimp only [Measure.real] at hlt
          nlinarith
        have hsq_le : ENNReal.ofReal (c / 2) ≤
            ENNReal.ofReal (16 / h) * (circleArcMeasure Uh) ^ 2 := by
          calc ENNReal.ofReal (c / 2)
              ≤ μ (K N) := hN_gt.le
            _ ≤ μ (⋃ ζ : u, closedBall ζ.1 (4 * r ζ.1)) := measure_mono hKN_sub
            _ ≤ ∑' ζ : u, μ (closedBall ζ.1 (4 * r ζ.1)) := measure_iUnion_le _
            _ ≤ ∑' ζ : u, ENNReal.ofReal ((16 / h) * r ζ.1 ^ 2) :=
                tsum_le_tsum h4r_bound
            _ = ENNReal.ofReal (16 / h) * ∑' ζ : u, (ENNReal.ofReal (r ζ.1)) ^ 2 := by
                rw [← ENNReal.tsum_mul_left]
                congr 1; ext ζ
                rw [ENNReal.ofReal_mul (by positivity), sq, sq,
                  ENNReal.ofReal_mul (lt_of_lt_of_le hh0 (hr_mem ζ.1 (huK ζ.2)).1.1).le]
            _ ≤ ENNReal.ofReal (16 / h) * (∑' ζ : u, ENNReal.ofReal (r ζ.1)) ^ 2 :=
                mul_le_mul_right (ennreal_tsum_sq_le_sq_tsum _) _
            _ ≤ ENNReal.ofReal (16 / h) * (circleArcMeasure Uh) ^ 2 := by
                rw [hUh_eq]
                refine mul_le_mul_right (pow_le_pow_left' (tsum_le_tsum fun ζ ↦ ?_) 2) _
                exact ofReal_le_circleArcMeasure_closedBall ζ.1
                  (lt_of_lt_of_le hh0 (hr_mem ζ.1 (huK ζ.2)).1.1)
                  ((hr_mem ζ.1 (huK ζ.2)).1.2.trans (by norm_num))
        have hUh_ne_top : circleArcMeasure Uh ≠ ⊤ :=
          ((measure_mono (subset_univ Uh)).trans_lt
            (by rw [circleArcMeasure_univ]; exact ENNReal.ofReal_lt_top)).ne
        rw [← ENNReal.ofReal_toReal hUh_ne_top] at hsq_le ⊢
        rw [sq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (by positivity)] at hsq_le
        have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq_le
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq_ge : c * h / 32 ≤ (circleArcMeasure Uh).toReal ^ 2 := by
          have : (16 / h) * ((circleArcMeasure Uh).toReal * (circleArcMeasure Uh).toReal) =
              16 * (circleArcMeasure Uh).toReal ^ 2 / h := by ring
          rw [this, le_div_iff₀ hh0] at hreal
          linarith
        have hroot : Real.sqrt (c * h / 32) ≤ (circleArcMeasure Uh).toReal := by
          rw [← Real.sqrt_sq ENNReal.toReal_nonneg]
          exact Real.sqrt_le_sqrt hsq_ge
        calc β * Real.sqrt h ≤ Real.sqrt (c / 32) * Real.sqrt h :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg h)
          _ = Real.sqrt (c * h / 32) := by
              rw [← Real.sqrt_mul (by positivity)]; ring_nf
          _ ≤ (circleArcMeasure Uh).toReal := hroot
    -- Pointwise lower bound on `diskRadialMaximal (deriv Θ)` for a.e.
    -- `θ ∈ Ioc 0 (2π) ∩ exp⁻¹' Uh`.
    let S_θ : Set ℝ := Set.Ioc 0 (2 * Real.pi) ∩ Circle.exp ⁻¹' Uh
    have hS_θ_meas : MeasurableSet S_θ :=
      measurableSet_Ioc.inter (hUh_meas.preimage Circle.exp.continuous.measurable)
    have hS_θ_vol : volume S_θ = circleArcMeasure Uh := by
      rw [circleArcMeasure, Measure.map_apply Circle.exp.continuous.measurable hUh_meas,
        Measure.restrict_apply (hUh_meas.preimage Circle.exp.continuous.measurable),
        Set.inter_comm]
    have hae_rad : ∀ᵐ θ : ℝ ∂volume.restrict S_θ,
        ENNReal.ofReal ((α₀ / h) ^ p) ≤ diskRadialMaximal (deriv Θ) θ ^ p := by
      have hres : ∀ᵐ θ : ℝ ∂volume.restrict S_θ,
          Tendsto (fun ρ : ℝ ↦ ‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
            (𝓝[<] 1) (𝓝 1) :=
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hΘ.ae_tendsto_norm_one
      filter_upwards [hres, ae_restrict_mem hS_θ_meas] with θ hθ_lim hθ_mem
      obtain ⟨⟨ζ, hζu⟩, hξ_mem⟩ := mem_iUnion.mp hθ_mem.2
      have hr_spec := hr_mem ζ (huK hζu)
      have hr_pos : 0 < r ζ := lt_of_lt_of_le hh0 hr_spec.1.1
      have hpoi := poisson_integral_ge_of_closedBall (μ := μ) hh0 (by linarith) hr_pos
        hr_spec.1.1 hξ_mem
      have hw_ball : ((1 - h : ℝ) : ℂ) * (Circle.exp θ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [Circle.coe_exp]
        exact ray_mem_ball (by linarith) (by linarith) θ
      rw [← hS_log _ hw_ball] at hpoi
      have hlog_ge : 1 / 9 ≤ -Real.log ‖S (((1 - h : ℝ) : ℂ) * (Circle.exp θ : ℂ))‖ := by
        have h1 : 1 / 9 ≤ (h / (9 * r ζ ^ 2)) * μ.real (closedBall ζ (r ζ)) := by
          have hr2 : 0 < 9 * r ζ ^ 2 := by positivity
          rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
          linarith [hr_spec.2]
        exact h1.trans hpoi
      have hS_norm_le : ‖S (((1 - h : ℝ) : ℂ) * (Circle.exp θ : ℂ))‖ ≤ Real.exp (-1 / 9) := by
        by_cases hS0 : ‖S (((1 - h : ℝ) : ℂ) * (Circle.exp θ : ℂ))‖ = 0
        · rw [hS0]; exact (Real.exp_pos _).le
        · have hSpos : 0 < ‖S (((1 - h : ℝ) : ℂ) * (Circle.exp θ : ℂ))‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS0)
          rw [← Real.log_le_iff_le_exp hSpos]
          linarith
      have hΘ_norm_le :
          ‖Θ (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Real.exp (-1 / 9) := by
        have hw' : ((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
          ray_mem_ball (by linarith) (by linarith) θ
        rw [hΘ_mul _ hw', norm_mul]
        calc ‖B (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
              ‖S (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
            ≤ 1 * ‖S (((1 - h : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
              mul_le_mul_of_nonneg_right (hB.norm_le_one hw') (norm_nonneg _)
          _ = ‖S (((1 - h : ℝ) : ℂ) * (Circle.exp θ : ℂ))‖ := by rw [one_mul, Circle.coe_exp]
          _ ≤ Real.exp (-1 / 9) := hS_norm_le
      have hrad := one_sub_norm_div_le_radialMaximal hΘ hθ_lim (r := 1 - h)
        (by linarith) (by linarith)
      rw [sub_sub_cancel] at hrad
      have hge_div : ENNReal.ofReal (α₀ / h) ≤ diskRadialMaximal (deriv Θ) θ := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans hrad
        exact div_le_div_of_nonneg_right (by dsimp only [α₀]; linarith) hh0.le
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
      exact ENNReal.rpow_le_rpow hge_div hp0.le
    calc ENNReal.ofReal (β * α₀ ^ p * h ^ (1 / 2 - p))
        = ENNReal.ofReal ((α₀ / h) ^ p) * ENNReal.ofReal (β * Real.sqrt h) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.div_rpow hα₀_pos.le hh0.le, Real.sqrt_eq_rpow,
              Real.rpow_sub hh0]
            ring
      _ ≤ ENNReal.ofReal ((α₀ / h) ^ p) * volume S_θ := by
            rw [hS_θ_vol]
            exact mul_le_mul_right hUh_arc _
      _ = ∫⁻ _θ in S_θ, ENNReal.ofReal ((α₀ / h) ^ p) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ θ in S_θ, diskRadialMaximal (deriv Θ) θ ^ p := lintegral_mono_ae hae_rad
      _ ≤ I_rad := lintegral_mono_set Set.inter_subset_left
  -- Step 6: Contradict `I_rad < ⊤` by letting `h → 0⁺` (`1 / 2 - p < 0`).
  have hM_lt : ∃ M : ℝ, 0 < M ∧ I_rad ≤ ENNReal.ofReal M :=
    ⟨I_rad.toReal + 1, by linarith [ENNReal.toReal_nonneg (a := I_rad)], by
      conv_lhs => rw [← ENNReal.ofReal_toReal hI_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨M, hM0, hIM⟩ := hM_lt
  set q : ℝ := p - 1 / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  set h₁ : ℝ := (β * α₀ ^ p / (2 * M)) ^ (1 / q)
  have hh₁_pos : 0 < h₁ := Real.rpow_pos_of_pos (by positivity) _
  set h : ℝ := min (min (1 / (4 * ((N : ℝ) + 1))) (1 / 20)) h₁
  have hh_pos : 0 < h := lt_min (lt_min (by positivity) (by norm_num)) hh₁_pos
  have hh_lt : h < min (1 / (2 * ((N : ℝ) + 1))) (1 / 10) := by
    refine lt_min ?_ ?_
    · calc h ≤ 1 / (4 * ((N : ℝ) + 1)) := (min_le_left _ _).trans (min_le_left _ _)
        _ < 1 / (2 * ((N : ℝ) + 1)) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hle_M : ENNReal.ofReal (β * α₀ ^ p * h ^ (1 / 2 - p)) ≤ ENNReal.ofReal M :=
    (hlower h hh_pos hh_lt).trans hIM
  have hreal_M := (ENNReal.ofReal_le_ofReal_iff hM0.le).mp hle_M
  have hh_le_h₁ : h ≤ h₁ := min_le_right _ _
  have hpow_le : h ^ q ≤ β * α₀ ^ p / (2 * M) := by
    calc h ^ q ≤ h₁ ^ q := Real.rpow_le_rpow hh_pos.le hh_le_h₁ hq_pos.le
      _ = β * α₀ ^ p / (2 * M) := by
          dsimp only [h₁]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hinv_eq : h ^ (1 / 2 - p) = (h ^ q)⁻¹ := by
    rw [show (1 : ℝ) / 2 - p = -q by dsimp only [q]; ring, Real.rpow_neg hh_pos.le]
  rw [hinv_eq, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hh_pos q)] at hreal_M
  have h2M : β * α₀ ^ p ≤ M * (β * α₀ ^ p / (2 * M)) :=
    hreal_M.trans (mul_le_mul_of_nonneg_left hpow_le hM0.le)
  have hcancel : M * (β * α₀ ^ p / (2 * M)) = (β * α₀ ^ p) / 2 := by
    field_simp [hM0.ne']
  have hpos_prod : 0 < β * α₀ ^ p := by positivity
  linarith

/-- **Ahern–Clark Singular Factor Elimination**: for any $p > 1 / 2$ and any inner function
$\Theta$ on $\mathbb{D}$ with $\Theta' \in H^p(\mathbb{D})$, $\Theta$ is a Blaschke product. -/
theorem exists_blaschkeProduct_of_memDiskHardySpace_deriv {p : ℝ} (hp₁ : 1 / 2 < p)
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) (hderiv : MemDiskHardySpace (deriv Θ) p) :
    ∃ (ι : Type) (z : ι → ℂ), IsDiskBlaschkeProductWithZeros Θ z := by
  obtain ⟨ι, z, B, S, μ, _, hB_bp, hS_inner, _, hΘ_mul, hS_log, hμ_zero⟩ :=
    exists_blaschke_herglotz_factorization hΘ
  have hμ0 : μ = 0 :=
    measure_zero_of_singular_and_memDiskHardySpace_deriv hp₁ hΘ hB_bp.isDiskInnerFunction
      hS_inner hΘ_mul hS_log hderiv
  exact ⟨ι, z, hμ_zero hμ0⟩

end SingularElimination

end PaperLib.Analysis.InnerFunctionRegularity
