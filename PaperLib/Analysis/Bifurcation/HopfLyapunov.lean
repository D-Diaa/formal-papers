module

public import PaperLib.Analysis.Bifurcation.HopfNormalForm
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.PlanarPolynomial.EquilibriumClassification
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Calculus.PeanoTaylor.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First Lyapunov Coefficient and Hopf Bifurcation Stability Direction

Quartic normal-form Lyapunov functions for planar non-degenerate center equilibria
($\det DF(x_0) > 0$, $\mathrm{tr}\,DF(x_0) = 0$), establishing supercritical Hopf local asymptotic
stability ($l_1(V, x_0) < 0$) and subcritical Hopf local repelling instability
($l_1(V, x_0) > 0$) under $C^3$ regularity and standard Lean axioms, building on
`PaperLib.Analysis.Bifurcation.HopfNormalForm`, together with exact cubic normal-form
benchmarks and the linear center sharpness counterexample.

## Main declarations

- `Bifurcation.isLocallyAsymptoticallyStableAt_of_hopfFirstLyapunov_neg`,
  `Bifurcation.isLocallyAsymptoticallyStable_of_hopfFirstLyapunov_neg`: supercritical Hopf
  nonlinear local asymptotic stability when $l_1(V, x_0) < 0$, in both the `PaperLib.Dynamics`
  and `ODE` equilibrium stability formulations.
- `Bifurcation.isLocallyRepellingAt_of_hopfFirstLyapunov_pos`: subcritical Hopf nonlinear local
  repelling instability when $l_1(V, x_0) > 0$.
- `Bifurcation.hopfFirstLyapunov_cubicNormalForm`,
  `Bifurcation.hopfFirstLyapunov_cubicNormalForm_witness`,
  `Bifurcation.hopfFirstLyapunov_linearCenter_counterexample`: exact cubic normal-form evaluation
  ($l_1 = c$), supercritical/subcritical stability witnesses ($c = \mp 1$), and linear-center
  sharpness ($l_1 = 0$).

## References

- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Springer, 1983, §3.4, Eq. (3.4.11).
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer, 2001, §4.4.
-/

public section

open Asymptotics Filter Metric Set Topology

namespace Bifurcation

/-! ### 1. Quartic Lyapunov polynomials and monomial estimates -/

private noncomputable def hopfLyapCoeff
    (om a20 a11 a02 b20 b11 b02 a30 _a21 a12 _a03 _b30 b21 _b12 b03 : ℝ) : ℝ :=
  (a30 + a12 + b21 + b03) / 16 +
    (a11 * (a20 + a02) - b11 * (b20 + b02) - a20 * b20 + a02 * b02) / (16 * om)

private noncomputable def cubicLyap (om a20 a11 a02 b20 b11 b02 : ℝ) (y : ℝ × ℝ) : ℝ :=
  (2 * a11 + b20 + 2 * b02) / (6 * om) * y.1 ^ 3 +
    (-a20 / (2 * om)) * y.1 ^ 2 * y.2 +
    (b02 / (2 * om)) * y.1 * y.2 ^ 2 +
    (-(2 * a20 + a02 + 2 * b11) / (6 * om)) * y.2 ^ 3

private noncomputable def cubicLyapGrad (om a20 a11 a02 b20 b11 b02 : ℝ) (y : ℝ × ℝ) :
    ℝ × ℝ :=
  (3 * ((2 * a11 + b20 + 2 * b02) / (6 * om)) * y.1 ^ 2 +
     2 * (-a20 / (2 * om)) * y.1 * y.2 + (b02 / (2 * om)) * y.2 ^ 2,
   (-a20 / (2 * om)) * y.1 ^ 2 + 2 * (b02 / (2 * om)) * y.1 * y.2 +
     3 * (-(2 * a20 + a02 + 2 * b11) / (6 * om)) * y.2 ^ 2)

private lemma hasFDerivAt_cubicLyap (om a20 a11 a02 b20 b11 b02 : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (cubicLyap om a20 a11 a02 b20 b11 b02)
      ((cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst
  have h2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) y := hasFDerivAt_snd
  have hc := (((((h1.pow 3).const_mul ((2 * a11 + b20 + 2 * b02) / (6 * om))).add
    (((h1.pow 2).const_mul (-a20 / (2 * om))).mul h2)).add
    ((h1.const_mul (b02 / (2 * om))).mul (h2.pow 2))).add
    ((h2.pow 3).const_mul (-(2 * a20 + a02 + 2 * b11) / (6 * om))))
  refine hc.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
  simp only [cubicLyapGrad, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma cubicLyap_annihilator (om a20 a11 a02 b20 b11 b02 : ℝ) (hom : om ≠ 0)
    (y : ℝ × ℝ) :
    (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 * (-om * y.2) +
      (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 * (om * y.1) +
      (y.1 * (2⁻¹ * (a20 * y.1 ^ 2 + 2 * a11 * y.1 * y.2 + a02 * y.2 ^ 2)) +
        y.2 * (2⁻¹ * (b20 * y.1 ^ 2 + 2 * b11 * y.1 * y.2 + b02 * y.2 ^ 2))) = 0 := by
  simp only [cubicLyapGrad]
  field_simp [hom]
  ring

private noncomputable def quarticR4Coeffs
    (om a20 a11 a02 b20 b11 b02 a30 a21 _a12 a03 b30 _b21 b12 b03 : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let p30 := (2 * a11 + b20 + 2 * b02) / (6 * om)
  let p21 := -a20 / (2 * om)
  let p12 := b02 / (2 * om)
  let p03 := -(2 * a20 + a02 + 2 * b11) / (6 * om)
  let b40 := a30 / 6 + (3 * p30 * a20 + p21 * b20) / 2
  let b31 := a21 / 2 + b30 / 6 + 3 * p30 * a11 + p21 * (a20 + b11) + p12 * b20
  let b13 := a03 / 6 + b12 / 2 + p21 * a02 + p12 * (a11 + b02) + 3 * p03 * b11
  let b04 := b03 / 6 + (p12 * a02 + 3 * p03 * b02) / 2
  (b40, b31, b13, b04)

private noncomputable def quarticLyapCoeffs
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let (b40, b31, b13, b04) :=
    quarticR4Coeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
  let l1 := hopfLyapCoeff om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
  (b31 / (4 * om), -(b40 - l1) / om, (b04 - l1) / om, -b13 / (4 * om))

private noncomputable def quarticLyap (q40 q31 q13 q04 : ℝ) (y : ℝ × ℝ) : ℝ :=
  q40 * y.1 ^ 4 + q31 * y.1 ^ 3 * y.2 + q13 * y.1 * y.2 ^ 3 + q04 * y.2 ^ 4

private noncomputable def quarticLyapGrad (q40 q31 q13 q04 : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (4 * q40 * y.1 ^ 3 + 3 * q31 * y.1 ^ 2 * y.2 + q13 * y.2 ^ 3,
   q31 * y.1 ^ 3 + 3 * q13 * y.1 * y.2 ^ 2 + 4 * q04 * y.2 ^ 3)

private lemma hasFDerivAt_quarticLyap (q40 q31 q13 q04 : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (quarticLyap q40 q31 q13 q04)
      ((quarticLyapGrad q40 q31 q13 q04 y).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (quarticLyapGrad q40 q31 q13 q04 y).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst
  have h2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) y := hasFDerivAt_snd
  have hc := (((((h1.pow 4).const_mul q40).add (((h1.pow 3).const_mul q31).mul h2)).add
    ((h1.const_mul q13).mul (h2.pow 3))).add ((h2.pow 4).const_mul q04))
  refine hc.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
  simp only [quarticLyapGrad, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma quarticLyap_annihilator
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) (hom : om ≠ 0)
    (y : ℝ × ℝ) :
    let (q40, q31, q13, q04) :=
      quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
    let l1 := hopfLyapCoeff om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
    (quarticLyapGrad q40 q31 q13 q04 y).1 * (-om * y.2) +
      (quarticLyapGrad q40 q31 q13 q04 y).2 * (om * y.1) +
      (y.1 * (6⁻¹ * (a30 * y.1 ^ 3 + 3 * a21 * y.1 ^ 2 * y.2 + 3 * a12 * y.1 * y.2 ^ 2 +
            a03 * y.2 ^ 3)) +
        y.2 * (6⁻¹ * (b30 * y.1 ^ 3 + 3 * b21 * y.1 ^ 2 * y.2 + 3 * b12 * y.1 * y.2 ^ 2 +
            b03 * y.2 ^ 3))) +
      ((cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 *
          (2⁻¹ * (a20 * y.1 ^ 2 + 2 * a11 * y.1 * y.2 + a02 * y.2 ^ 2)) +
        (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 *
          (2⁻¹ * (b20 * y.1 ^ 2 + 2 * b11 * y.1 * y.2 + b02 * y.2 ^ 2))) =
      l1 * (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
  dsimp only [quarticLyapCoeffs, quarticR4Coeffs, quarticLyapGrad, cubicLyapGrad, hopfLyapCoeff]
  field_simp [hom]
  ring

private noncomputable def hopfLyapPoly
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) (y : ℝ × ℝ) : ℝ :=
  let (q40, q31, q13, q04) :=
    quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
  (y.1 ^ 2 + y.2 ^ 2) / 2 + cubicLyap om a20 a11 a02 b20 b11 b02 y +
    quarticLyap q40 q31 q13 q04 y

private noncomputable def hopfLyapPolyGrad
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  let (q40, q31, q13, q04) :=
    quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
  (y.1 + (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 +
     (quarticLyapGrad q40 q31 q13 q04 y).1,
   y.2 + (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 +
     (quarticLyapGrad q40 q31 q13 q04 y).2)

private lemma continuous_hopfLyapPoly
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) :
    Continuous (hopfLyapPoly om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03) := by
  unfold hopfLyapPoly cubicLyap quarticLyap
  fun_prop

private lemma continuous_hopfLyapPolyGrad
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) :
    Continuous
      (hopfLyapPolyGrad om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03) := by
  unfold hopfLyapPolyGrad cubicLyapGrad quarticLyapGrad
  fun_prop

private lemma hopfLyapPoly_zero
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) :
    hopfLyapPoly om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 (0, 0) = 0 := by
  simp [hopfLyapPoly, cubicLyap, quarticLyap]

private lemma hasFDerivAt_hopfLyapPoly
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (hopfLyapPoly om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03)
      ((hopfLyapPolyGrad om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 y).1 •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (hopfLyapPolyGrad om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 y).2 •
          ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  let h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst
  let h2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) y := hasFDerivAt_snd
  have hsq : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2)
      (y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    have hdiv : (fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2) =
        fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) := by funext x; ring
    rw [hdiv]
    refine (((h1.pow 2).add (h2.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hc3 := hasFDerivAt_cubicLyap om a20 a11 a02 b20 b11 b02 y
  let q := quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
  have hq4 := hasFDerivAt_quarticLyap q.1 q.2.1 q.2.2.1 q.2.2.2 y
  refine ((hsq.add hc3).add hq4).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
  simp only [hopfLyapPolyGrad, q, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma radialClamp_continuous (r : ℝ) (hr : 0 < r) :
    Continuous (fun y : ℝ × ℝ ↦ min 1 (r / max ‖y‖ (r / 2)) • y) := by
  have hden : ∀ y : ℝ × ℝ, max ‖y‖ (r / 2) ≠ 0 := fun y ↦
    ne_of_gt (lt_of_lt_of_le (half_pos hr) (le_max_right _ _))
  exact (continuous_const.min (continuous_const.div
    (continuous_norm.max continuous_const) hden)).smul continuous_id

private lemma radialClamp_eq_self {r : ℝ} (hr : 0 < r) {y : ℝ × ℝ}
    (hy : y ∈ Metric.closedBall 0 r) :
    min 1 (r / max ‖y‖ (r / 2)) • y = y := by
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hden_le : max ‖y‖ (r / 2) ≤ r := max_le hy (half_le_self hr.le)
  have hden_pos : 0 < max ‖y‖ (r / 2) := lt_of_lt_of_le (half_pos hr) (le_max_right _ _)
  have h1 : 1 ≤ r / max ‖y‖ (r / 2) := (one_le_div hden_pos).mpr hden_le
  rw [min_eq_left h1, one_smul]

private lemma radialClamp_mem {r : ℝ} (hr : 0 < r) (y : ℝ × ℝ) :
    min 1 (r / max ‖y‖ (r / 2)) • y ∈ Metric.closedBall 0 r := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
  have hden_pos : 0 < max ‖y‖ (r / 2) := lt_of_lt_of_le (half_pos hr) (le_max_right _ _)
  have hmin_nonneg : 0 ≤ min 1 (r / max ‖y‖ (r / 2)) :=
    le_min zero_le_one (div_nonneg hr.le hden_pos.le)
  rw [Real.norm_of_nonneg hmin_nonneg]
  by_cases hy : ‖y‖ ≤ r
  · have h1 : 1 ≤ r / max ‖y‖ (r / 2) :=
      (one_le_div hden_pos).mpr (max_le hy (half_le_self hr.le))
    rwa [min_eq_left h1, one_mul]
  · have hy_gt : r < ‖y‖ := not_le.mp hy
    have hmax : max ‖y‖ (r / 2) = ‖y‖ := max_eq_left ((half_le_self hr.le).trans hy_gt.le)
    rw [hmax]
    have hle1 : r / ‖y‖ ≤ 1 := (div_le_one (hr.trans hy_gt)).mpr hy_gt.le
    rw [min_eq_right hle1, div_mul_cancel₀ _ (hr.trans hy_gt).ne']

private lemma norm_sq_le_sum_sq (y : ℝ × ℝ) : ‖y‖ ^ 2 ≤ y.1 ^ 2 + y.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_cases |y.1| |y.2| with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, sq_abs]; linarith [sq_nonneg y.2]
  · rw [h, sq_abs]; linarith [sq_nonneg y.1]

private lemma sum_sq_le_two_norm_sq (y : ℝ × ℝ) : y.1 ^ 2 + y.2 ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
  have h1 : y.1 ^ 2 ≤ ‖y‖ ^ 2 := by
    have h := norm_fst_le y
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg y.1, norm_nonneg y, sq_abs y.1]
  have h2 : y.2 ^ 2 ≤ ‖y‖ ^ 2 := by
    have h := norm_snd_le y
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg y.2, norm_nonneg y, sq_abs y.2]
  linarith

private lemma isLittleO_pow_three_sq_norm (p : ℝ × ℝ → ℝ)
    (hp : ∃ C ≥ 0, ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) 1, |p y| ≤ C * ‖y‖ ^ 3) :
    p =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hp
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ := min 1 (c / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hy1 : y ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hy.trans_le (min_le_left _ _)).le
  have hyc : ‖y‖ ≤ c / (C + 1) := (hy.trans_le (min_le_right _ _)).le
  have hCyc : C * ‖y‖ ≤ c := by
    have h1 : (C + 1) * ‖y‖ ≤ c := (le_div_iff₀' (by positivity)).mp hyc
    nlinarith [norm_nonneg y]
  calc ‖p y‖ = |p y| := Real.norm_eq_abs _
    _ ≤ C * ‖y‖ ^ 3 := hbound y hy1
    _ = (C * ‖y‖) * ‖y‖ ^ 2 := by ring
    _ ≤ c * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hCyc (sq_nonneg _)
    _ = c * ‖‖y‖ ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg _)]

private lemma isLittleO_pow_five_four_norm (p : ℝ × ℝ → ℝ)
    (hp : ∃ C ≥ 0, ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) 1, |p y| ≤ C * ‖y‖ ^ 5) :
    p =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 4 := by
  obtain ⟨C, hC, hbound⟩ := hp
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ := min 1 (c / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hy1 : y ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hy.trans_le (min_le_left _ _)).le
  have hyc : ‖y‖ ≤ c / (C + 1) := (hy.trans_le (min_le_right _ _)).le
  have hCyc : C * ‖y‖ ≤ c := by
    have h1 : (C + 1) * ‖y‖ ≤ c := (le_div_iff₀' (by positivity)).mp hyc
    nlinarith [norm_nonneg y]
  calc ‖p y‖ = |p y| := Real.norm_eq_abs _
    _ ≤ C * ‖y‖ ^ 5 := hbound y hy1
    _ = (C * ‖y‖) * ‖y‖ ^ 4 := by ring
    _ ≤ c * ‖y‖ ^ 4 := mul_le_mul_of_nonneg_right hCyc (pow_nonneg (norm_nonneg _) 4)
    _ = c * ‖‖y‖ ^ 4‖ := by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]

private lemma abs_monomial_deg_le {y : ℝ × ℝ} {a b k : ℕ}
    (hy1 : ‖y‖ ≤ 1) (hab : k ≤ a + b) :
    |y.1 ^ a * y.2 ^ b| ≤ ‖y‖ ^ k := by
  rw [abs_mul, abs_pow, abs_pow]
  have h1 : |y.1| ^ a ≤ ‖y‖ ^ a := pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le y) a
  have h2 : |y.2| ^ b ≤ ‖y‖ ^ b := pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le y) b
  have hm : ‖y‖ ^ a * ‖y‖ ^ b ≤ ‖y‖ ^ k := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg _) hy1 hab
  exact (mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg (norm_nonneg _) _)).trans hm

private lemma abs_poly2_le (c20 c11 c02 : ℝ) {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1) :
    |c20 * y.1 ^ 2 + c11 * (y.1 * y.2) + c02 * y.2 ^ 2| ≤
      (|c20| + |c11| + |c02|) * ‖y‖ ^ 2 := by
  have hm : ∀ (a b : ℕ), 2 ≤ a + b → ∀ c : ℝ,
      |c * (y.1 ^ a * y.2 ^ b)| ≤ |c| * ‖y‖ ^ 2 := fun a b hk c ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_monomial_deg_le hy hk) (abs_nonneg c)
  have t1 := hm 2 0 (by decide) c20
  have t2 := hm 1 1 (by decide) c11
  have t3 := hm 0 2 (by decide) c02
  simp only [pow_zero, pow_one, mul_one, one_mul] at t1 t2 t3
  have ha1 := abs_add_le (c20 * y.1 ^ 2 + c11 * (y.1 * y.2)) (c02 * y.2 ^ 2)
  have ha2 := abs_add_le (c20 * y.1 ^ 2) (c11 * (y.1 * y.2))
  linarith

private lemma abs_poly3_le (c30 c21 c12 c03 : ℝ) {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1) :
    |c30 * y.1 ^ 3 + c21 * (y.1 ^ 2 * y.2) + c12 * (y.1 * y.2 ^ 2) + c03 * y.2 ^ 3| ≤
      (|c30| + |c21| + |c12| + |c03|) * ‖y‖ ^ 3 := by
  have hm : ∀ (a b : ℕ), 3 ≤ a + b → ∀ c : ℝ,
      |c * (y.1 ^ a * y.2 ^ b)| ≤ |c| * ‖y‖ ^ 3 := fun a b hk c ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_monomial_deg_le hy hk) (abs_nonneg c)
  have t1 := hm 3 0 (by decide) c30
  have t2 := hm 2 1 (by decide) c21
  have t3 := hm 1 2 (by decide) c12
  have t4 := hm 0 3 (by decide) c03
  simp only [pow_zero, pow_one, mul_one, one_mul] at t1 t2 t3 t4
  have ha1 := abs_add_le
    (c30 * y.1 ^ 3 + c21 * (y.1 ^ 2 * y.2) + c12 * (y.1 * y.2 ^ 2)) (c03 * y.2 ^ 3)
  have ha2 := abs_add_le (c30 * y.1 ^ 3 + c21 * (y.1 ^ 2 * y.2)) (c12 * (y.1 * y.2 ^ 2))
  have ha3 := abs_add_le (c30 * y.1 ^ 3) (c21 * (y.1 ^ 2 * y.2))
  linarith

private lemma abs_poly4_deg3_le (c40 c31 c13 c04 : ℝ) {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1) :
    |c40 * y.1 ^ 4 + c31 * (y.1 ^ 3 * y.2) + c13 * (y.1 * y.2 ^ 3) + c04 * y.2 ^ 4| ≤
      (|c40| + |c31| + |c13| + |c04|) * ‖y‖ ^ 3 := by
  have hm : ∀ (a b : ℕ), 3 ≤ a + b → ∀ c : ℝ,
      |c * (y.1 ^ a * y.2 ^ b)| ≤ |c| * ‖y‖ ^ 3 := fun a b hk c ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_monomial_deg_le hy hk) (abs_nonneg c)
  have t1 := hm 4 0 (by decide) c40
  have t2 := hm 3 1 (by decide) c31
  have t3 := hm 1 3 (by decide) c13
  have t4 := hm 0 4 (by decide) c04
  simp only [pow_zero, pow_one, mul_one, one_mul] at t1 t2 t3 t4
  have ha1 := abs_add_le
    (c40 * y.1 ^ 4 + c31 * (y.1 ^ 3 * y.2) + c13 * (y.1 * y.2 ^ 3)) (c04 * y.2 ^ 4)
  have ha2 := abs_add_le (c40 * y.1 ^ 4 + c31 * (y.1 ^ 3 * y.2)) (c13 * (y.1 * y.2 ^ 3))
  have ha3 := abs_add_le (c40 * y.1 ^ 4) (c31 * (y.1 ^ 3 * y.2))
  linarith

private lemma hopfLyapPoly_rem_isLittleO
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) (hom : om ≠ 0) :
    let gradW := hopfLyapPolyGrad om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
    let l₁ := hopfLyapCoeff om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
    let Q₂ : ℝ × ℝ → ℝ × ℝ := fun y ↦
      (2⁻¹ * (a20 * y.1 ^ 2 + 2 * a11 * y.1 * y.2 + a02 * y.2 ^ 2),
       2⁻¹ * (b20 * y.1 ^ 2 + 2 * b11 * y.1 * y.2 + b02 * y.2 ^ 2))
    let Q₃ : ℝ × ℝ → ℝ × ℝ := fun y ↦
      (6⁻¹ * (a30 * y.1 ^ 3 + 3 * a21 * y.1 ^ 2 * y.2 + 3 * a12 * y.1 * y.2 ^ 2 + a03 * y.2 ^ 3),
       6⁻¹ * (b30 * y.1 ^ 3 + 3 * b21 * y.1 ^ 2 * y.2 + 3 * b12 * y.1 * y.2 ^ 2 + b03 * y.2 ^ 3))
    let T₃ : ℝ × ℝ → ℝ × ℝ := fun y ↦ (-om * y.2, om * y.1) + Q₂ y + Q₃ y
    (fun y : ℝ × ℝ ↦
        (gradW y).1 * (T₃ y).1 + (gradW y).2 * (T₃ y).2 - l₁ * (y.1 ^ 2 + y.2 ^ 2) ^ 2)
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 4 := by
  intro gradW l₁ Q₂ Q₃ T₃
  let q40 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).1
  let q31 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).2.1
  let q13 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).2.2.1
  let q04 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).2.2.2
  let p30 := (2 * a11 + b20 + 2 * b02) / (6 * om)
  let p21 := -a20 / (2 * om)
  let p12 := b02 / (2 * om)
  let p03 := -(2 * a20 + a02 + 2 * b11) / (6 * om)
  have h_alg : ∀ y : ℝ × ℝ,
      (gradW y).1 * (T₃ y).1 + (gradW y).2 * (T₃ y).2 - l₁ * (y.1 ^ 2 + y.2 ^ 2) ^ 2 =
        (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 * (Q₃ y).1 +
          (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 * (Q₃ y).2 +
          (quarticLyapGrad q40 q31 q13 q04 y).1 * ((Q₂ y).1 + (Q₃ y).1) +
          (quarticLyapGrad q40 q31 q13 q04 y).2 * ((Q₂ y).2 + (Q₃ y).2) := fun y ↦ by
    have ha3 := cubicLyap_annihilator om a20 a11 a02 b20 b11 b02 hom y
    have ha4 := quarticLyap_annihilator om a20 a11 a02 b20 b11 b02
      a30 a21 a12 a03 b30 b21 b12 b03 hom y
    dsimp only [T₃, Q₂, Q₃, gradW, hopfLyapPolyGrad, q40, q31, q13, q04, l₁,
      Prod.fst_add, Prod.snd_add] at ha3 ha4 ⊢
    linear_combination ha3 + ha4
  let K3 : ℝ := |3 * p30| + |2 * p21| + |p12| + |p21| + |2 * p12| + |3 * p03|
  let K4 : ℝ := |4 * q40| + |3 * q31| + |q13| + |q31| + |3 * q13| + |4 * q04|
  let Ma3 : ℝ := |6⁻¹ * a30| + |2⁻¹ * a21| + |2⁻¹ * a12| + |6⁻¹ * a03|
  let Mb3 : ℝ := |6⁻¹ * b30| + |2⁻¹ * b21| + |2⁻¹ * b12| + |6⁻¹ * b03|
  let Ma2 : ℝ := |2⁻¹ * a20| + |a11| + |2⁻¹ * a02|
  let Mb2 : ℝ := |2⁻¹ * b20| + |b11| + |2⁻¹ * b02|
  have hK3_nn : 0 ≤ K3 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  have hK4_nn : 0 ≤ K4 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  have hMa3_nn : 0 ≤ Ma3 :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  have hMb3_nn : 0 ≤ Mb3 :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  have hMa2_nn : 0 ≤ Ma2 := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have hMb2_nn : 0 ≤ Mb2 := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have hC_nn : 0 ≤ K3 * (Ma3 + Mb3) + K4 * (Ma2 + Ma3 + Mb2 + Mb3) :=
    add_nonneg (mul_nonneg hK3_nn (add_nonneg hMa3_nn hMb3_nn))
      (mul_nonneg hK4_nn (add_nonneg (add_nonneg (add_nonneg hMa2_nn hMa3_nn) hMb2_nn) hMb3_nn))
  refine isLittleO_pow_five_four_norm _
    ⟨K3 * (Ma3 + Mb3) + K4 * (Ma2 + Ma3 + Mb2 + Mb3), hC_nn, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hcg1 : |(cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1| ≤
      (|3 * p30| + |2 * p21| + |p12|) * ‖y‖ ^ 2 := by
    have eq1 : (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 =
        (3 * p30) * y.1 ^ 2 + (2 * p21) * (y.1 * y.2) + p12 * y.2 ^ 2 := by
      simp only [cubicLyapGrad, p30, p21, p12]; ring
    rw [eq1]; exact abs_poly2_le _ _ _ hy
  have hcg2 : |(cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2| ≤
      (|p21| + |2 * p12| + |3 * p03|) * ‖y‖ ^ 2 := by
    have eq2 : (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 =
        p21 * y.1 ^ 2 + (2 * p12) * (y.1 * y.2) + (3 * p03) * y.2 ^ 2 := by
      simp only [cubicLyapGrad, p21, p12, p03]; ring
    rw [eq2]; exact abs_poly2_le _ _ _ hy
  have hqg1 : |(quarticLyapGrad q40 q31 q13 q04 y).1| ≤
      (|4 * q40| + |3 * q31| + |q13|) * ‖y‖ ^ 3 := by
    have eq1 : (quarticLyapGrad q40 q31 q13 q04 y).1 =
        (4 * q40) * y.1 ^ 3 + (3 * q31) * (y.1 ^ 2 * y.2) + 0 * (y.1 * y.2 ^ 2) +
          q13 * y.2 ^ 3 := by
      simp only [quarticLyapGrad]; ring
    rw [eq1]
    simpa [abs_zero] using abs_poly3_le (4 * q40) (3 * q31) 0 q13 hy
  have hqg2 : |(quarticLyapGrad q40 q31 q13 q04 y).2| ≤
      (|q31| + |3 * q13| + |4 * q04|) * ‖y‖ ^ 3 := by
    have eq2 : (quarticLyapGrad q40 q31 q13 q04 y).2 =
        q31 * y.1 ^ 3 + 0 * (y.1 ^ 2 * y.2) + (3 * q13) * (y.1 * y.2 ^ 2) +
          (4 * q04) * y.2 ^ 3 := by
      simp only [quarticLyapGrad]; ring
    rw [eq2]
    simpa [abs_zero] using abs_poly3_le q31 0 (3 * q13) (4 * q04) hy
  have hq3_1 : |(Q₃ y).1| ≤ Ma3 * ‖y‖ ^ 3 := by
    have eq1 : (Q₃ y).1 = (6⁻¹ * a30) * y.1 ^ 3 + (2⁻¹ * a21) * (y.1 ^ 2 * y.2) +
        (2⁻¹ * a12) * (y.1 * y.2 ^ 2) + (6⁻¹ * a03) * y.2 ^ 3 := by
      simp only [Q₃]; ring
    rw [eq1]; exact abs_poly3_le _ _ _ _ hy
  have hq3_2 : |(Q₃ y).2| ≤ Mb3 * ‖y‖ ^ 3 := by
    have eq2 : (Q₃ y).2 = (6⁻¹ * b30) * y.1 ^ 3 + (2⁻¹ * b21) * (y.1 ^ 2 * y.2) +
        (2⁻¹ * b12) * (y.1 * y.2 ^ 2) + (6⁻¹ * b03) * y.2 ^ 3 := by
      simp only [Q₃]; ring
    rw [eq2]; exact abs_poly3_le _ _ _ _ hy
  have hq2_1 : |(Q₂ y).1| ≤ Ma2 * ‖y‖ ^ 2 := by
    have eq1 : (Q₂ y).1 = (2⁻¹ * a20) * y.1 ^ 2 + a11 * (y.1 * y.2) + (2⁻¹ * a02) * y.2 ^ 2 := by
      simp only [Q₂]; ring
    rw [eq1]; exact abs_poly2_le _ _ _ hy
  have hq2_2 : |(Q₂ y).2| ≤ Mb2 * ‖y‖ ^ 2 := by
    have eq2 : (Q₂ y).2 = (2⁻¹ * b20) * y.1 ^ 2 + b11 * (y.1 * y.2) + (2⁻¹ * b02) * y.2 ^ 2 := by
      simp only [Q₂]; ring
    rw [eq2]; exact abs_poly2_le _ _ _ hy
  have hy32 : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hy (by decide)
  have hq23_1 : |(Q₂ y).1 + (Q₃ y).1| ≤ (Ma2 + Ma3) * ‖y‖ ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add hq2_1 (hq3_1.trans
      (mul_le_mul_of_nonneg_left hy32 hMa3_nn)))).trans (le_of_eq (by ring))
  have hq23_2 : |(Q₂ y).2 + (Q₃ y).2| ≤ (Mb2 + Mb3) * ‖y‖ ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add hq2_2 (hq3_2.trans
      (mul_le_mul_of_nonneg_left hy32 hMb3_nn)))).trans (le_of_eq (by ring))
  have htri1 := abs_add_le
    ((cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 * (Q₃ y).1 +
      (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 * (Q₃ y).2 +
      (quarticLyapGrad q40 q31 q13 q04 y).1 * ((Q₂ y).1 + (Q₃ y).1))
    ((quarticLyapGrad q40 q31 q13 q04 y).2 * ((Q₂ y).2 + (Q₃ y).2))
  have htri2 := abs_add_le
    ((cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 * (Q₃ y).1 +
      (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 * (Q₃ y).2)
    ((quarticLyapGrad q40 q31 q13 q04 y).1 * ((Q₂ y).1 + (Q₃ y).1))
  have htri3 := abs_add_le
    ((cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 * (Q₃ y).1)
    ((cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 * (Q₃ y).2)
  have hm1 : |(cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 * (Q₃ y).1| ≤
      K3 * Ma3 * ‖y‖ ^ 5 := by
    rw [abs_mul]
    have hc1 : |3 * p30| + |2 * p21| + |p12| ≤ K3 := by
      dsimp only [K3]
      linarith only [abs_nonneg p21, abs_nonneg (2 * p12), abs_nonneg (3 * p03)]
    have ha_c : |(cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1| ≤ K3 * ‖y‖ ^ 2 :=
      hcg1.trans (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
    exact (mul_le_mul ha_c hq3_1 (abs_nonneg _) (mul_nonneg hK3_nn (sq_nonneg _))).trans
      (le_of_eq (by ring))
  have hm2 : |(cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 * (Q₃ y).2| ≤
      K3 * Mb3 * ‖y‖ ^ 5 := by
    rw [abs_mul]
    have hc2 : |p21| + |2 * p12| + |3 * p03| ≤ K3 := by
      dsimp only [K3]
      linarith only [abs_nonneg (3 * p30), abs_nonneg (2 * p21), abs_nonneg p12]
    have hb_c : |(cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2| ≤ K3 * ‖y‖ ^ 2 :=
      hcg2.trans (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))
    exact (mul_le_mul hb_c hq3_2 (abs_nonneg _) (mul_nonneg hK3_nn (sq_nonneg _))).trans
      (le_of_eq (by ring))
  have hm3 : |(quarticLyapGrad q40 q31 q13 q04 y).1 * ((Q₂ y).1 + (Q₃ y).1)| ≤
      K4 * (Ma2 + Ma3) * ‖y‖ ^ 5 := by
    rw [abs_mul]
    have hq1 : |4 * q40| + |3 * q31| + |q13| ≤ K4 := by
      dsimp only [K4]
      linarith only [abs_nonneg q31, abs_nonneg (3 * q13), abs_nonneg (4 * q04)]
    have ha_q : |(quarticLyapGrad q40 q31 q13 q04 y).1| ≤ K4 * ‖y‖ ^ 3 :=
      hqg1.trans (mul_le_mul_of_nonneg_right hq1 (pow_nonneg (norm_nonneg _) 3))
    exact (mul_le_mul ha_q hq23_1 (abs_nonneg _)
      (mul_nonneg hK4_nn (pow_nonneg (norm_nonneg _) 3))).trans (le_of_eq (by ring))
  have hm4 : |(quarticLyapGrad q40 q31 q13 q04 y).2 * ((Q₂ y).2 + (Q₃ y).2)| ≤
      K4 * (Mb2 + Mb3) * ‖y‖ ^ 5 := by
    rw [abs_mul]
    have hq2 : |q31| + |3 * q13| + |4 * q04| ≤ K4 := by
      dsimp only [K4]
      linarith only [abs_nonneg (4 * q40), abs_nonneg (3 * q31), abs_nonneg q13]
    have hb_q : |(quarticLyapGrad q40 q31 q13 q04 y).2| ≤ K4 * ‖y‖ ^ 3 :=
      hqg2.trans (mul_le_mul_of_nonneg_right hq2 (pow_nonneg (norm_nonneg _) 3))
    exact (mul_le_mul hb_q hq23_2 (abs_nonneg _)
      (mul_nonneg hK4_nn (pow_nonneg (norm_nonneg _) 3))).trans (le_of_eq (by ring))
  rw [h_alg]
  calc |(cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).1 * (Q₃ y).1 +
        (cubicLyapGrad om a20 a11 a02 b20 b11 b02 y).2 * (Q₃ y).2 +
        (quarticLyapGrad q40 q31 q13 q04 y).1 * ((Q₂ y).1 + (Q₃ y).1) +
        (quarticLyapGrad q40 q31 q13 q04 y).2 * ((Q₂ y).2 + (Q₃ y).2)|
      ≤ (K3 * Ma3 * ‖y‖ ^ 5 + K3 * Mb3 * ‖y‖ ^ 5) +
          K4 * (Ma2 + Ma3) * ‖y‖ ^ 5 + K4 * (Mb2 + Mb3) * ‖y‖ ^ 5 := by
        linarith only [htri1, htri2, htri3, hm1, hm2, hm3, hm4]
    _ = (K3 * (Ma3 + Mb3) + K4 * (Ma2 + Ma3 + Mb2 + Mb3)) * ‖y‖ ^ 5 := by ring

/-! ### 2. Supercritical and subcritical Hopf stability theorems -/

private lemma exists_normForm_lyapunov_data {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 3 V x₀)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V x₀).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix V x₀).trace = 0)
    (hl₁ : hopfFirstLyapunov V x₀ < 0) :
    ∃ (r : ℝ) (W D : (ℝ × ℝ) → ℝ),
      0 < r ∧ Continuous W ∧ W (0, 0) = 0 ∧
      (∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) r, ‖y‖ ^ 2 / 4 ≤ W y) ∧
      Continuous D ∧
      (∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) r, (-hopfFirstLyapunov V x₀ / 2) * ‖y‖ ^ 4 ≤ D y) ∧
      (∀ {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ},
        γ t ∈ Metric.closedBall (0 : ℝ × ℝ) r →
        HasDerivWithinAt γ (hopfNormalFormField V x₀ hdet htr (γ t)) s t →
        HasDerivWithinAt (fun u ↦ W (γ u)) (-D (γ t)) s t) := by
  let M := PaperLib.Dynamics.planarDerivMatrix V x₀
  let om := Real.sqrt M.det
  have hom : om ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  let Vnorm := hopfNormalFormField V x₀ hdet htr
  have hVnorm_c3 : ContDiffAt ℝ 3 Vnorm (0, 0) :=
    hopfNormalFormField_contDiffAt hV hdet htr
  have hVnorm_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 3 Vnorm (0, 0) :=
    PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hVnorm_c3 (by simp)
  have hVnorm0 : Vnorm (0, 0) = 0 := by
    simp only [Vnorm, hopfNormalFormField_apply]
    rw [show (0, 0) = (0 : ℝ × ℝ) from rfl, map_zero, add_zero, hV0, map_zero]
  have hVnorm_d1 :
      HasFDerivAt Vnorm (PaperLib.Dynamics.matToPlanarCLM !![0, -om; om, 0]) (0, 0) :=
    hopfNormalFormField_hasFDerivAt hdet htr rfl (hV.differentiableAt (by simp))
  have hVnorm_cont_ev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ContinuousAt Vnorm y :=
    (hVnorm_c3.eventually (by simp)).mono fun y hy ↦ hy.continuousAt
  obtain ⟨r_c, hr_c, hVnorm_contBall⟩ := Metric.eventually_nhds_iff.mp hVnorm_cont_ev
  let d2 := iteratedFDeriv ℝ 2 Vnorm (0, 0)
  let d3 := iteratedFDeriv ℝ 3 Vnorm (0, 0)
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let a20 := (d2 ![e₁, e₁]).1; let a11 := (d2 ![e₁, e₂]).1; let a02 := (d2 ![e₂, e₂]).1
  let b20 := (d2 ![e₁, e₁]).2; let b11 := (d2 ![e₁, e₂]).2; let b02 := (d2 ![e₂, e₂]).2
  let a30 := (d3 ![e₁, e₁, e₁]).1; let a21 := (d3 ![e₁, e₁, e₂]).1
  let a12 := (d3 ![e₁, e₂, e₂]).1; let a03 := (d3 ![e₂, e₂, e₂]).1
  let b30 := (d3 ![e₁, e₁, e₁]).2; let b21 := (d3 ![e₁, e₁, e₂]).2
  let b12 := (d3 ![e₁, e₂, e₂]).2; let b03 := (d3 ![e₂, e₂, e₂]).2
  let Q₂ : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (2⁻¹ * (a20 * y.1 ^ 2 + 2 * a11 * y.1 * y.2 + a02 * y.2 ^ 2),
     2⁻¹ * (b20 * y.1 ^ 2 + 2 * b11 * y.1 * y.2 + b02 * y.2 ^ 2))
  let Q₃ : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (6⁻¹ * (a30 * y.1 ^ 3 + 3 * a21 * y.1 ^ 2 * y.2 + 3 * a12 * y.1 * y.2 ^ 2 + a03 * y.2 ^ 3),
     6⁻¹ * (b30 * y.1 ^ 3 + 3 * b21 * y.1 ^ 2 * y.2 + 3 * b12 * y.1 * y.2 ^ 2 + b03 * y.2 ^ 3))
  let T₃ : ℝ × ℝ → ℝ × ℝ := fun y ↦ (-om * y.2, om * y.1) + Q₂ y + Q₃ y
  have hT₃_eq : ∀ y, T₃ y = PaperLib.PeanoTaylor.peanoTaylorPoly Vnorm 3 (0, 0) y := fun y ↦
    (peanoTaylor_three_expand hVnorm_id hVnorm0 hVnorm_d1 y).symm
  let R_V : ℝ × ℝ → ℝ × ℝ := fun y ↦ Vnorm y - T₃ y
  have hRV_o : R_V =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    simpa only [R_V, hT₃_eq, ← Prod.zero_eq_mk, sub_zero] using
      hVnorm_id.taylor_isLittleO (by decide)
  have hl₁_eq : hopfLyapCoeff om a20 a11 a02 b20 b11 b02
      a30 a21 a12 a03 b30 b21 b12 b03 = hopfFirstLyapunov V x₀ := by
    have hjet : (fun y : ℝ × ℝ ↦
        (hopfNormalFormLinearEquiv hdet htr).symm
            (V (x₀ + hopfNormalFormLinearEquiv hdet htr y)) -
          ((-Real.sqrt M.det * y.2, Real.sqrt M.det * y.1) + Q₂ y + Q₃ y))
        =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
      refine hRV_o.congr_left fun y ↦ ?_
      simp only [R_V, T₃, Vnorm, hopfNormalFormField_apply, M, om]
    exact (hopfFirstLyapunov_eq_of_isLittleO hV0 hV hdet htr
      a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 hjet).symm
  let l₁ := hopfFirstLyapunov V x₀
  let W := hopfLyapPoly om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
  let gradW := hopfLyapPolyGrad om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03
  let q40 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).1
  let q31 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).2.1
  let q13 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).2.2.1
  let q04 := (quarticLyapCoeffs om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03).2.2.2
  let p30 := (2 * a11 + b20 + 2 * b02) / (6 * om)
  let p21 := -a20 / (2 * om)
  let p12 := b02 / (2 * om)
  let p03 := -(2 * a20 + a02 + 2 * b11) / (6 * om)
  have hW_rem_o : (fun y : ℝ × ℝ ↦ W y - (y.1 ^ 2 + y.2 ^ 2) / 2) =o[𝓝 (0 : ℝ × ℝ)]
      fun y ↦ ‖y‖ ^ 2 := by
    refine isLittleO_pow_three_sq_norm _ ?_
    let C : ℝ := |p30| + |p21| + |p12| + |p03| + |q40| + |q31| + |q13| + |q04|
    refine ⟨C, by positivity, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hW_sub : W y - (y.1 ^ 2 + y.2 ^ 2) / 2 =
        (p30 * y.1 ^ 3 + p21 * (y.1 ^ 2 * y.2) + p12 * (y.1 * y.2 ^ 2) + p03 * y.2 ^ 3) +
          (q40 * y.1 ^ 4 + q31 * (y.1 ^ 3 * y.2) + q13 * (y.1 * y.2 ^ 3) + q04 * y.2 ^ 4) := by
      simp only [W, hopfLyapPoly, cubicLyap, quarticLyap, p30, p21, p12, p03,
        q40, q31, q13, q04]
      ring
    rw [hW_sub]
    have h3 := abs_poly3_le p30 p21 p12 p03 hy
    have h4 := abs_poly4_deg3_le q40 q31 q13 q04 hy
    exact (abs_add_le _ _).trans (by nlinarith [pow_nonneg (norm_nonneg y) 3])
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.eventually_nhds_iff.mp
    (hW_rem_o.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  have hgradW_O : ∃ Cg ≥ 0, ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) 1,
      |(gradW y).1| + |(gradW y).2| ≤ Cg * ‖y‖ := by
    let Cg : ℝ := 2 +
      |3 * p30| + |2 * p21| + |p12| + |4 * q40| + |3 * q31| + |q13| +
      |p21| + |2 * p12| + |3 * p03| + |q31| + |3 * q13| + |4 * q04|
    refine ⟨Cg, by positivity, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hg1 : (gradW y).1 = y.1 +
        (3 * p30 * y.1 ^ 2 + (2 * p21) * (y.1 * y.2) + p12 * y.2 ^ 2) +
        (4 * q40 * y.1 ^ 3 + (3 * q31) * (y.1 ^ 2 * y.2) +
          0 * (y.1 * y.2 ^ 2) + q13 * y.2 ^ 3) := by
      simp only [gradW, hopfLyapPolyGrad, cubicLyapGrad, quarticLyapGrad, p30, p21, p12,
        q40, q31, q13]
      ring
    have hg2 : (gradW y).2 = y.2 +
        (p21 * y.1 ^ 2 + (2 * p12) * (y.1 * y.2) + (3 * p03) * y.2 ^ 2) +
        (q31 * y.1 ^ 3 + 0 * (y.1 ^ 2 * y.2) + (3 * q13) * (y.1 * y.2 ^ 2) +
          (4 * q04) * y.2 ^ 3) := by
      simp only [gradW, hopfLyapPolyGrad, cubicLyapGrad, quarticLyapGrad, p21, p12, p03,
        q31, q13, q04]
      ring
    have hy21 : ‖y‖ ^ 2 ≤ ‖y‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg y) hy (by decide : 1 ≤ 2)
    have hy31 : ‖y‖ ^ 3 ≤ ‖y‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg y) hy (by decide : 1 ≤ 3)
    have hb1 : |(gradW y).1| ≤
        (1 + |3 * p30| + |2 * p21| + |p12| + |4 * q40| + |3 * q31| + |q13|) * ‖y‖ := by
      rw [hg1]
      have h0 := norm_fst_le y
      rw [Real.norm_eq_abs] at h0
      have h2 := abs_poly2_le (3 * p30) (2 * p21) p12 hy
      have h3 := abs_poly3_le (4 * q40) (3 * q31) 0 q13 hy
      rw [abs_zero] at h3
      have ht1 := abs_add_le (y.1 + (3 * p30 * y.1 ^ 2 + 2 * p21 * (y.1 * y.2) + p12 * y.2 ^ 2))
        (4 * q40 * y.1 ^ 3 + 3 * q31 * (y.1 ^ 2 * y.2) + 0 * (y.1 * y.2 ^ 2) + q13 * y.2 ^ 3)
      have ht2 := abs_add_le y.1 (3 * p30 * y.1 ^ 2 + 2 * p21 * (y.1 * y.2) + p12 * y.2 ^ 2)
      nlinarith [abs_nonneg (3 * p30), abs_nonneg (2 * p21), abs_nonneg p12,
        abs_nonneg (4 * q40), abs_nonneg (3 * q31), abs_nonneg q13]
    have hb2 : |(gradW y).2| ≤
        (1 + |p21| + |2 * p12| + |3 * p03| + |q31| + |3 * q13| + |4 * q04|) * ‖y‖ := by
      rw [hg2]
      have h0 := norm_snd_le y
      rw [Real.norm_eq_abs] at h0
      have h2 := abs_poly2_le p21 (2 * p12) (3 * p03) hy
      have h3 := abs_poly3_le q31 0 (3 * q13) (4 * q04) hy
      rw [abs_zero] at h3
      have ht1 := abs_add_le (y.2 + (p21 * y.1 ^ 2 + 2 * p12 * (y.1 * y.2) + 3 * p03 * y.2 ^ 2))
        (q31 * y.1 ^ 3 + 0 * (y.1 ^ 2 * y.2) + 3 * q13 * (y.1 * y.2 ^ 2) + 4 * q04 * y.2 ^ 3)
      have ht2 := abs_add_le y.2 (p21 * y.1 ^ 2 + 2 * p12 * (y.1 * y.2) + 3 * p03 * y.2 ^ 2)
      nlinarith [abs_nonneg p21, abs_nonneg (2 * p12), abs_nonneg (3 * p03),
        abs_nonneg q31, abs_nonneg (3 * q13), abs_nonneg (4 * q04)]
    nlinarith [norm_nonneg y]
  have hRV_dot_o : (fun y : ℝ × ℝ ↦ (gradW y).1 * (R_V y).1 + (gradW y).2 * (R_V y).2)
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 4 := by
    obtain ⟨Cg, hCg, hCg_bound⟩ := hgradW_O
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' : 0 < c / (Cg + 1) := div_pos hc (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one, hRV_o.bound hc'] with
      y hy1 hyR
    have hyc1 : y ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := Metric.ball_subset_closedBall hy1
    have h1 : |(R_V y).1| ≤ ‖R_V y‖ := (Real.norm_eq_abs _).symm.trans_le (norm_fst_le _)
    have h2 : |(R_V y).2| ≤ ‖R_V y‖ := (Real.norm_eq_abs _).symm.trans_le (norm_snd_le _)
    have hg := hCg_bound y hyc1
    have hdot : |(gradW y).1 * (R_V y).1 + (gradW y).2 * (R_V y).2| ≤
        (Cg * ‖y‖) * ‖R_V y‖ := by
      calc |(gradW y).1 * (R_V y).1 + (gradW y).2 * (R_V y).2|
          ≤ |(gradW y).1| * |(R_V y).1| + |(gradW y).2| * |(R_V y).2| := by
            simpa [abs_mul] using
              abs_add_le ((gradW y).1 * (R_V y).1) ((gradW y).2 * (R_V y).2)
        _ ≤ |(gradW y).1| * ‖R_V y‖ + |(gradW y).2| * ‖R_V y‖ := add_le_add
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = (|(gradW y).1| + |(gradW y).2|) * ‖R_V y‖ := by ring
        _ ≤ (Cg * ‖y‖) * ‖R_V y‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    have hRnorm : ‖R_V y‖ ≤ (c / (Cg + 1)) * ‖y‖ ^ 3 := by
      simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using hyR
    calc ‖(gradW y).1 * (R_V y).1 + (gradW y).2 * (R_V y).2‖
        = |(gradW y).1 * (R_V y).1 + (gradW y).2 * (R_V y).2| := Real.norm_eq_abs _
      _ ≤ (Cg * ‖y‖) * ((c / (Cg + 1)) * ‖y‖ ^ 3) :=
          hdot.trans (mul_le_mul_of_nonneg_left hRnorm (mul_nonneg hCg (norm_nonneg _)))
      _ = (Cg / (Cg + 1)) * c * ‖y‖ ^ 4 := by ring
      _ ≤ 1 * c * ‖y‖ ^ 4 := by
          gcongr
          exact (div_le_one (by positivity : 0 < Cg + 1)).mpr (by linarith)
      _ = c * ‖‖y‖ ^ 4‖ := by
          rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  have hpoly_rem_o : (fun y : ℝ × ℝ ↦
      (gradW y).1 * (T₃ y).1 + (gradW y).2 * (T₃ y).2 - l₁ * (y.1 ^ 2 + y.2 ^ 2) ^ 2)
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 4 := by
    simpa only [l₁, ← hl₁_eq, gradW, T₃, Q₂, Q₃] using
      hopfLyapPoly_rem_isLittleO om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 hom
  have hderiv_o : (fun y : ℝ × ℝ ↦
      (gradW y).1 * (Vnorm y).1 + (gradW y).2 * (Vnorm y).2 - l₁ * (y.1 ^ 2 + y.2 ^ 2) ^ 2)
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 4 := by
    have hsum := hpoly_rem_o.add hRV_dot_o
    refine hsum.congr_left fun y ↦ ?_
    simp only [R_V, Prod.fst_sub, Prod.snd_sub]
    ring
  obtain ⟨r₂, hr₂, hr₂_bound⟩ := Metric.eventually_nhds_iff.mp
    (hderiv_o.bound (show 0 < (-l₁) / 2 by linarith [hl₁]))
  let r : ℝ := min (r_c / 2) (min (r₁ / 2) (r₂ / 2))
  have hr : 0 < r := lt_min (half_pos hr_c) (lt_min (half_pos hr₁) (half_pos hr₂))
  let clamp : ℝ × ℝ → ℝ × ℝ := fun y ↦ min 1 (r / max ‖y‖ (r / 2)) • y
  let D : ℝ × ℝ → ℝ := fun y ↦
    -((gradW (clamp y)).1 * (Vnorm (clamp y)).1 + (gradW (clamp y)).2 * (Vnorm (clamp y)).2)
  have hclamp_cont : Continuous clamp := radialClamp_continuous r hr
  have hclamp_mem : ∀ y, clamp y ∈ Metric.closedBall (0 : ℝ × ℝ) r := radialClamp_mem hr
  have hr_rc : r < r_c := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_c)
  have hr_r1 : r < r₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hr₁)
  have hr_r2 : r < r₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self hr₂)
  have hVnorm_clamp_cont : Continuous (fun y ↦ Vnorm (clamp y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hc_in : clamp y ∈ Metric.ball (0 : ℝ × ℝ) r_c :=
      Metric.closedBall_subset_ball hr_rc (hclamp_mem y)
    exact (hVnorm_contBall hc_in).comp hclamp_cont.continuousAt
  have hD_cont : Continuous D := by
    let cg := continuous_hopfLyapPolyGrad om a20 a11 a02 b20 b11 b02
      a30 a21 a12 a03 b30 b21 b12 b03
    have hc1 : Continuous (fun y ↦ (gradW (clamp y)).1) :=
      continuous_fst.comp (cg.comp hclamp_cont)
    have hc2 : Continuous (fun y ↦ (gradW (clamp y)).2) :=
      continuous_snd.comp (cg.comp hclamp_cont)
    exact ((hc1.mul (continuous_fst.comp hVnorm_clamp_cont)).add
      (hc2.mul (continuous_snd.comp hVnorm_clamp_cont))).neg
  refine ⟨r, W, D, hr,
    continuous_hopfLyapPoly om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03,
    hopfLyapPoly_zero om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03, ?_,
    hD_cont, ?_, ?_⟩
  · intro y hy
    have hy1 : dist y (0, 0) < r₁ := (Metric.mem_closedBall.mp hy).trans_lt hr_r1
    have hb := hr₁_bound hy1
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs] at hb
    have hrem : (y.1 ^ 2 + y.2 ^ 2) / 2 - (1 / 4) * ‖y‖ ^ 2 ≤ W y := by
      have h1 := (abs_le.mp hb).1
      linarith
    have hns := norm_sq_le_sum_sq y
    linarith
  · intro y hy
    have hcl : clamp y = y := radialClamp_eq_self hr hy
    have hy2 : dist y (0, 0) < r₂ := (Metric.mem_closedBall.mp hy).trans_lt hr_r2
    have hb := hr₂_bound hy2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), Real.norm_eq_abs] at hb
    have hle : (gradW y).1 * (Vnorm y).1 + (gradW y).2 * (Vnorm y).2 ≤
        l₁ * (y.1 ^ 2 + y.2 ^ 2) ^ 2 + ((-l₁) / 2) * ‖y‖ ^ 4 := by
      have h1 := (abs_le.mp hb).2
      linarith
    have hns4 : ‖y‖ ^ 4 ≤ (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
      have hns := norm_sq_le_sum_sq y
      have hsq : (‖y‖ ^ 2) ^ 2 ≤ (y.1 ^ 2 + y.2 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hns 2
      linarith
    have hl1_neg : l₁ < 0 := hl₁
    have hl1_mul : l₁ * (y.1 ^ 2 + y.2 ^ 2) ^ 2 ≤ l₁ * ‖y‖ ^ 4 :=
      mul_le_mul_of_nonpos_left hns4 hl1_neg.le
    have hD_eq : D y = -((gradW y).1 * (Vnorm y).1 + (gradW y).2 * (Vnorm y).2) := by
      simp only [D, hcl]
    rw [hD_eq]
    linarith
  · intro γ s t hγ_mem hγ_deriv
    have hcl : clamp (γ t) = γ t := radialClamp_eq_self hr hγ_mem
    have hW_fd := hasFDerivAt_hopfLyapPoly om a20 a11 a02 b20 b11 b02
      a30 a21 a12 a03 b30 b21 b12 b03 (γ t)
    refine (hW_fd.comp_hasDerivWithinAt t hγ_deriv).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hD_eq : D (γ t) = -((gradW (γ t)).1 * (Vnorm (γ t)).1 +
        (gradW (γ t)).2 * (Vnorm (γ t)).2) := by
      simp only [D, hcl]
    change (gradW (γ t)).1 * (Vnorm (γ t)).1 + (gradW (γ t)).2 * (Vnorm (γ t)).2 = -D (γ t)
    linarith [hD_eq]

/-- **Supercritical Hopf nonlinear asymptotic stability**
(`PaperLib.Dynamics.IsLocallyAsymptoticallyStableAt`): if $V$ is $C^3$ at an equilibrium $x_0$
with $\det DF(x_0) > 0$, $\mathrm{tr}\,DF(x_0) = 0$, and strictly negative first Lyapunov
coefficient $l_1(V, x_0) < 0$, then $x_0$ is locally asymptotically stable for all global forward
$C^1$ integral curves of $V$. -/
theorem isLocallyAsymptoticallyStableAt_of_hopfFirstLyapunov_neg
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 3 V x₀)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V x₀).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix V x₀).trace = 0)
    (hl₁ : hopfFirstLyapunov V x₀ < 0) :
    PaperLib.Dynamics.IsLocallyAsymptoticallyStableAt V x₀ := by
  obtain ⟨r, W, D, hr, hW_cont, hW0, hW_lb, hD_cont, hD_lb, hdec⟩ :=
    exists_normForm_lyapunov_data hV0 hV hdet htr hl₁
  have hV_cont_ev : ∀ᶠ x in 𝓝 x₀, ContinuousAt V x :=
    (hV.eventually (by simp)).mono fun x hx ↦ hx.continuousAt
  obtain ⟨rV, hrV, hV_contBall⟩ := Metric.eventually_nhds_iff.mp hV_cont_ev
  let e := hopfNormalFormLinearEquiv hdet htr
  let Wx : ℝ × ℝ → ℝ := fun x ↦ W (e.symm (x - x₀))
  let Dx : ℝ × ℝ → ℝ := fun x ↦ D (e.symm (x - x₀))
  let rx : ℝ := min (r / (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1)) (rV / 2)
  have hrx : 0 < rx := lt_min (div_pos hr (by positivity)) (half_pos hrV)
  have hV_cont : ContinuousOn V (Metric.closedBall x₀ rx) := fun x hx ↦
    (hV_contBall ((Metric.mem_closedBall.mp hx).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hrV)))).continuousWithinAt
  have hmap : ∀ x ∈ Metric.closedBall x₀ rx, e.symm (x - x₀) ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm (x - x₀)
    have h2 : ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖x - x₀‖ ≤
        ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * rx :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    have h3 : ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * rx ≤ r := by
      have hp : 0 < ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1 := by positivity
      calc ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * rx
          ≤ ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ *
              (r / (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
        _ ≤ (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) *
              (r / (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1)) := by
            gcongr; linarith
        _ = r := mul_div_cancel₀ r hp.ne'
    exact h1.trans (h2.trans h3)
  have hWx_cont : Continuous Wx :=
    hW_cont.comp (e.symm.continuous.comp (continuous_id.sub continuous_const))
  have hDx_cont : Continuous Dx :=
    hD_cont.comp (e.symm.continuous.comp (continuous_id.sub continuous_const))
  have hWx0 : Wx x₀ = 0 := by
    change W (e.symm (x₀ - x₀)) = 0
    rw [sub_self, map_zero, Prod.zero_eq_mk, hW0]
  have hWx_pos : ∀ x ∈ Metric.closedBall x₀ rx, x ≠ x₀ → 0 < Wx x := by
    intro x hx hne
    have hne0 : e.symm (x - x₀) ≠ 0 := by
      intro h0
      apply hne
      have h1 := congrArg e h0
      rw [e.apply_symm_apply, map_zero] at h1
      exact sub_eq_zero.mp h1
    have hnorm_pos : 0 < ‖e.symm (x - x₀)‖ ^ 2 / 4 :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne0)) (by norm_num)
    exact lt_of_lt_of_le hnorm_pos (hW_lb _ (hmap x hx))
  have hDx_pos : ∀ x ∈ Metric.closedBall x₀ rx, x ≠ x₀ → 0 < Dx x := by
    intro x hx hne
    have hne0 : e.symm (x - x₀) ≠ 0 := by
      intro h0
      apply hne
      have h1 := congrArg e h0
      rw [e.apply_symm_apply, map_zero] at h1
      exact sub_eq_zero.mp h1
    have hnorm_pos : 0 < (-hopfFirstLyapunov V x₀ / 2) * ‖e.symm (x - x₀)‖ ^ 4 :=
      mul_pos (by linarith [hl₁]) (pow_pos (norm_pos_iff.mpr hne0) 4)
    exact lt_of_lt_of_le hnorm_pos (hD_lb _ (hmap x hx))
  refine PaperLib.Dynamics.isLocallyAsymptoticallyStableAt_of_lyapunov hV0 hrx hV_cont
    hWx_cont hWx0 hWx_pos hDx_cont hDx_pos ?_
  intro T _ γ hγ hball t ht
  let η : ℝ → ℝ × ℝ := fun u ↦ e.symm (γ u - x₀)
  have hη_deriv :
      HasDerivWithinAt η (hopfNormalFormField V x₀ hdet htr (η t)) (Icc 0 T) t := by
    have hsub : HasDerivWithinAt (fun s ↦ γ s - x₀) (V (γ t)) (Icc 0 T) t :=
      (hγ t ht).sub_const x₀
    have hc := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hsub
    refine hc.congr_deriv ?_
    change e.symm (V (γ t)) = hopfNormalFormField V x₀ hdet htr (η t)
    rw [hopfNormalFormField_apply]
    dsimp only [η, e]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  exact hdec (hmap (γ t) (hball t ht)) hη_deriv

private lemma normForm_ode_locallyAsymptoticallyStable {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 3 V x₀)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V x₀).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix V x₀).trace = 0)
    (hl₁ : hopfFirstLyapunov V x₀ < 0) :
    ODE.IsLocallyAsymptoticallyStable (hopfNormalFormField V x₀ hdet htr) (0, 0) := by
  let Vnorm := hopfNormalFormField V x₀ hdet htr
  obtain ⟨r, W, D, hr, hW_cont, hW0, hW_lb, _, hD_lb, hdec⟩ :=
    exists_normForm_lyapunov_data hV0 hV hdet htr hl₁
  have hVnorm0 : Vnorm (0, 0) = 0 := by
    simp only [Vnorm, hopfNormalFormField_apply]
    rw [show (0, 0) = (0 : ℝ × ℝ) from rfl, map_zero, add_zero, hV0, map_zero]
  have hW_pos : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) r, y ≠ 0 → 0 < W y := fun y hy hne ↦
    lt_of_lt_of_le (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by norm_num)) (hW_lb y hy)
  have hD_pos : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) r, y ≠ 0 → 0 < D y := fun y hy hne ↦
    lt_of_lt_of_le (mul_pos (by linarith [hl₁]) (pow_pos (norm_pos_iff.mpr hne) 4)) (hD_lb y hy)
  have hlyap : ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol Vnorm univ (y 0) T y → ‖y 0‖ < δ →
      ∀ t ∈ Icc 0 T, ‖y t‖ < ε := by
    intro ε hε
    let ρ : ℝ := min (ε / 2) (r / 2)
    have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
    have hρ_lt_ε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hρ_le_r : ρ ≤ r := (min_le_right _ _).trans (half_le_self hr.le)
    let S : Set (ℝ × ℝ) := Metric.sphere (0 : ℝ × ℝ) ρ
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
    obtain ⟨yS, hyS_mem, hyS_min⟩ := (isCompact_sphere (0 : ℝ × ℝ) ρ).exists_isMinOn hS_ne
      hW_cont.continuousOn
    let m := W yS
    have hm : 0 < m := by
      refine hW_pos yS (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hρ_le_r) hyS_mem) fun h0 ↦ ?_
      rw [h0, Metric.mem_sphere, dist_self] at hyS_mem; exact hρ.ne hyS_mem
    obtain ⟨δ₁, hδ₁, hδ₁W⟩ := Metric.continuousAt_iff.mp
      (hW_cont.continuousAt (x := (0, 0))) m hm
    refine ⟨min δ₁ (ρ / 2), lt_min hδ₁ (half_pos hρ), fun T hT y hy hy0 t ht ↦ ?_⟩
    have hy0_lt_ρ : ‖y 0‖ < ρ := (hy0.trans_le (min_le_right _ _)).trans_le (half_le_self hρ.le)
    have hWy0_lt : W (y 0) < m := by
      have h1 := hδ₁W (by
        simpa only [← Prod.zero_eq_mk, dist_zero_right] using hy0.trans_le (min_le_left _ _))
      rw [hW0, Real.dist_eq, sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    suffices hstay : ‖y t‖ < ρ from hstay.trans hρ_lt_ε
    by_contra hexit
    rw [not_lt] at hexit
    have hy_cont : ContinuousOn y (Icc 0 T) := hy.continuousOn
    have hnorm_cont : ContinuousOn (fun s ↦ ‖y s‖) (Icc 0 T) := hy_cont.norm
    obtain ⟨t₁, ht₁, hnt₁⟩ :=
      intermediate_value_Icc ht.1 (hnorm_cont.mono (Icc_subset_Icc_right ht.2)) ⟨hy0_lt_ρ.le, hexit⟩
    let E : Set ℝ := {s ∈ Icc 0 T | ρ ≤ ‖y s‖}
    have hE_closed : IsClosed E := by
      let φ : ℝ → ℝ := fun s ↦ ‖y (max 0 (min s T))‖
      have hclamp_cont : Continuous (fun s : ℝ ↦ max 0 (min s T)) :=
        continuous_const.max (continuous_id.min continuous_const)
      have hclamp_mem : ∀ s : ℝ, max 0 (min s T) ∈ Icc 0 T := fun s ↦
        ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
      have hclamp_eq : ∀ {s}, s ∈ Icc 0 T → max 0 (min s T) = s := fun {s} hs ↦ by
        rw [min_eq_left hs.2, max_eq_right hs.1]
      have hφ_cont : Continuous φ := (hy_cont.comp_continuous hclamp_cont hclamp_mem).norm
      have hE_eq : E = Icc 0 T ∩ {s | ρ ≤ φ s} := by
        ext s
        simp only [E, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hs, hρs⟩; exact ⟨hs, by simpa [φ, hclamp_eq hs] using hρs⟩
        · rintro ⟨hs, hρs⟩; exact ⟨hs, by simpa [φ, hclamp_eq hs] using hρs⟩
      rw [hE_eq]
      exact isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
    have hE_ne : E.Nonempty := ⟨t₁, ⟨ht₁.1, ht₁.2.trans ht.2⟩, hnt₁.ge⟩
    have hE_bdd : BddBelow E := ⟨0, fun s (hs : s ∈ Icc 0 T ∧ ρ ≤ ‖y s‖) ↦ hs.1.1⟩
    let T₀ := sInf E
    have hT₀_mem : T₀ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hT₀_pos : 0 < T₀ := lt_of_le_of_ne hT₀_mem.1.1 fun h0 ↦ by
      have := h0 ▸ hT₀_mem.2; linarith
    have hle_ρ : ∀ s ∈ Icc 0 T₀, ‖y s‖ ≤ ρ := by
      intro s hs
      by_cases hsT : s = T₀
      · subst hsT
        by_contra hgt
        rw [not_le] at hgt
        have hcont_s : ContinuousWithinAt (fun u ↦ ‖y u‖) (Icc 0 T) T₀ :=
          hnorm_cont T₀ hT₀_mem.1
        obtain ⟨δu, hδu, hball⟩ := Metric.mem_nhdsWithin_iff.mp
          (hcont_s (lt_mem_nhds hgt))
        let u := max 0 (T₀ - δu / 2)
        have hu_lt : u < T₀ := max_lt hT₀_pos (by linarith)
        have hu_Icc : u ∈ Icc 0 T := ⟨le_max_left _ _, hu_lt.le.trans hT₀_mem.1.2⟩
        have hu_ge : ρ ≤ ‖y u‖ := by
          refine (hball ⟨?_, hu_Icc⟩).le
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : T₀ - δu / 2 ≤ u := le_max_right _ _
          exact ⟨by linarith, by linarith⟩
        exact (not_lt.mpr (csInf_le hE_bdd ⟨hu_Icc, hu_ge⟩)) hu_lt
      · have hs_lt : s < T₀ := lt_of_le_of_ne hs.2 hsT
        by_contra hgt
        rw [not_le] at hgt
        exact (not_lt.mpr (csInf_le hE_bdd
          ⟨⟨hs.1, hs_lt.le.trans hT₀_mem.1.2⟩, hgt.le⟩)) hs_lt
    have hT₀_eq : ‖y T₀‖ = ρ := le_antisymm (hle_ρ T₀ ⟨hT₀_mem.1.1, le_rfl⟩) hT₀_mem.2
    have hball_r : ∀ s ∈ Icc 0 T₀, y s ∈ Metric.closedBall (0 : ℝ × ℝ) r := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hle_ρ s hs).trans hρ_le_r
    have hantitone : AntitoneOn (fun s ↦ W (y s)) (Icc 0 T₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₀)
        (hW_cont.comp_continuousOn (hy_cont.mono (Icc_subset_Icc_right hT₀_mem.1.2))) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hs_sub : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le hT₀_mem.1.2)
        have hd_at : HasDerivAt y (Vnorm (y s)) s :=
          (hy.hasDerivWithinAt ⟨hs.1.le, hs.2.le.trans hT₀_mem.1.2⟩).hasDerivAt hs_sub
        have hwd := hasDerivWithinAt_univ.mp
          (hdec (hball_r s (Ioo_subset_Icc_self hs)) (hasDerivWithinAt_univ.mpr hd_at))
        exact hwd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsIcc : s ∈ Icc 0 T₀ := Ioo_subset_Icc_self hs
        have hs_sub : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le hT₀_mem.1.2)
        have hd_at : HasDerivAt y (Vnorm (y s)) s :=
          (hy.hasDerivWithinAt ⟨hs.1.le, hs.2.le.trans hT₀_mem.1.2⟩).hasDerivAt hs_sub
        have hwd := hasDerivWithinAt_univ.mp
          (hdec (hball_r s hsIcc) (hasDerivWithinAt_univ.mpr hd_at))
        rw [hwd.deriv, neg_nonpos]
        by_cases h0 : y s = 0
        · rw [h0]
          by_contra hneg
          rw [not_le] at hneg
          have hW_min : IsLocalMin (fun u ↦ W (y u)) s := by
            refine Filter.Eventually.mono (Icc_mem_nhds hs.1 hs.2) fun u hu ↦ ?_
            dsimp only
            rw [h0, Prod.zero_eq_mk, hW0]
            by_cases hu0 : y u = 0
            · rw [hu0, Prod.zero_eq_mk, hW0]
            · exact (hW_pos (y u) (hball_r u hu) hu0).le
          have hwd0 := hW_min.hasDerivAt_eq_zero hwd
          rw [h0] at hwd0
          linarith
        · exact (hD_pos (y s) (hball_r s hsIcc) h0).le
    have hWT_le := hantitone ⟨le_rfl, hT₀_mem.1.1⟩ ⟨hT₀_mem.1.1, le_rfl⟩ hT₀_mem.1.1
    have hWT_ge : m ≤ W (y T₀) :=
      hyS_min (by simpa [S, Metric.mem_sphere, dist_zero_right] using hT₀_eq)
    linarith
  refine ⟨⟨hVnorm0, fun ε hε ↦ by
      obtain ⟨δ, hδ, hstay⟩ := hlyap ε hε
      exact ⟨δ, hδ, fun T hT y hy hy0 t ht ↦ by
        simpa only [← Prod.zero_eq_mk, sub_zero] using
          hstay T hT y hy (by simpa only [← Prod.zero_eq_mk, sub_zero] using hy0) t ht⟩⟩, ?_⟩
  obtain ⟨δ₀, hδ₀, hδ₀_stay⟩ := hlyap (r / 2) (half_pos hr)
  refine ⟨δ₀, hδ₀, fun y hy hy0 ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  let ρ₁ := min (η / 2) (r / 2)
  have hρ₁ : 0 < ρ₁ := lt_min (half_pos hη) (half_pos hr)
  obtain ⟨δ₁, hδ₁, hδ₁_stay⟩ := hlyap ρ₁ hρ₁
  let δ₁' := min δ₁ (r / 2)
  have hδ₁' : 0 < δ₁' := lt_min hδ₁ (half_pos hr)
  have hstay_r2 : ∀ t ≥ 0, ‖y t‖ < r / 2 := fun t ht ↦
    hδ₀_stay t ht y (hy.restrict_Icc ht)
      (by simpa only [← Prod.zero_eq_mk, sub_zero] using hy0) t ⟨ht, le_rfl⟩
  have hexists_enter : ∃ T₀ ≥ 0, ‖y T₀‖ < δ₁' := by
    by_contra hno
    push Not at hno
    have hκ : 0 < (-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4 :=
      mul_pos (by linarith [hl₁]) (pow_pos hδ₁' 4)
    let T := max 0 ((W (y 0) + 1) / ((-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4))
    have hT : 0 ≤ T := le_max_left _ _
    have hantitone : AntitoneOn (fun s ↦ W (y s) +
        ((-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4) * s) (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        ((hW_cont.comp_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self)).add
          (continuous_const.mul continuous_id).continuousOn) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hmem_r : y s ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hstay_r2 s hs.1.le).le.trans (half_le_self hr.le)
        have hd_at : HasDerivAt y (Vnorm (y s)) s :=
          (hy.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        have hwd := hasDerivWithinAt_univ.mp (hdec hmem_r (hasDerivWithinAt_univ.mpr hd_at))
        exact (hwd.add ((hasDerivAt_id s).const_mul _)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hmem_r : y s ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hstay_r2 s hs.1.le).le.trans (half_le_self hr.le)
        have hd_at : HasDerivAt y (Vnorm (y s)) s :=
          (hy.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        have hwd := hasDerivWithinAt_univ.mp (hdec hmem_r (hasDerivWithinAt_univ.mpr hd_at))
        have hsum_d : HasDerivAt
            (fun u ↦ W (y u) + ((-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4) * u)
            (-D (y s) + ((-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4) * 1) s :=
          hwd.fun_add ((hasDerivAt_id s).const_mul ((-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4))
        rw [hsum_d.deriv]
        have hD_ge : (-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4 ≤ D (y s) := by
          have h1 := pow_le_pow_left₀ hδ₁'.le (hno s hs.1.le) 4
          exact (mul_le_mul_of_nonneg_left h1 (by linarith [hl₁])).trans (hD_lb _ hmem_r)
        linarith
    have hle := hantitone ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [mul_zero, add_zero] at hle
    have hWT : 0 ≤ W (y T) := by
      have hmem_r : y T ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hstay_r2 T hT).le.trans (half_le_self hr.le)
      exact (div_nonneg (sq_nonneg _) (by norm_num)).trans (hW_lb _ hmem_r)
    have hκT : W (y 0) + 1 ≤ ((-hopfFirstLyapunov V x₀ / 2) * δ₁' ^ 4) * T :=
      (div_le_iff₀' hκ).mp (le_max_right _ _)
    linarith
  obtain ⟨T₀, hT₀, hyT₀⟩ := hexists_enter
  refine ⟨T₀, fun t ht ↦ ?_⟩
  let y_shift : ℝ → ℝ × ℝ := fun s ↦ y (T₀ + s)
  have hy_shift : ODE.IsLocalForwardODESol Vnorm univ (y T₀) (t - T₀) y_shift := by
    refine ⟨sub_nonneg.mpr ht, by simp [y_shift], fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have h1 := hy.hasDerivWithinAt (add_nonneg hT₀ hs.1)
    have h2 : HasDerivWithinAt (fun u : ℝ ↦ T₀ + u) 1 (Icc 0 (t - T₀)) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 (t - T₀))).const_add T₀
    simpa [y_shift, Vnorm, Function.comp_def, one_smul] using
      HasDerivWithinAt.scomp s h1 h2 (fun u hu ↦ add_nonneg hT₀ hu.1)
  have hmem := hδ₁_stay (t - T₀) (sub_nonneg.mpr ht) y_shift
    (by simpa [y_shift] using hy_shift) (by simpa [y_shift] using hyT₀.trans_le (min_le_left _ _))
    (t - T₀) ⟨sub_nonneg.mpr ht, le_rfl⟩
  simp only [y_shift, add_sub_cancel] at hmem
  rw [dist_eq_norm, ← Prod.zero_eq_mk, sub_zero]
  exact hmem.trans_le ((min_le_left _ _).trans (half_lt_self hη).le)

/-- **Supercritical Hopf nonlinear asymptotic stability** (`ODE.IsLocallyAsymptoticallyStable`):
under $C^3$ regularity at $x_0$ with $V(x_0) = 0$, $\det DF(x_0) > 0$, $\mathrm{tr}\,DF(x_0) = 0$,
and $l_1(V, x_0) < 0$, $x_0$ is locally asymptotically stable in the finite-horizon Lyapunov and
forward-ODE sense of `PaperLib.Analysis.ODE.PlanarEquilibrium`. -/
theorem isLocallyAsymptoticallyStable_of_hopfFirstLyapunov_neg
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 3 V x₀)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V x₀).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix V x₀).trace = 0)
    (hl₁ : hopfFirstLyapunov V x₀ < 0) :
    ODE.IsLocallyAsymptoticallyStable V x₀ := by
  let e := hopfNormalFormLinearEquiv hdet htr
  have hnorm : ODE.IsLocallyAsymptoticallyStable (hopfNormalFormField V x₀ hdet htr) (0, 0) :=
    normForm_ode_locallyAsymptoticallyStable hV0 hV hdet htr hl₁
  have hconj := (ODE.isLocallyAsymptoticallyStable_conj_iff e
    (hopfNormalFormField V x₀ hdet htr) (0, 0)).mpr hnorm
  have hconj_eq : (fun y ↦ e (hopfNormalFormField V x₀ hdet htr (e.symm y))) =
      fun y ↦ V (x₀ + y) := by
    funext y
    rw [hopfNormalFormField_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have he0 : e (0, 0) = (0, 0) := map_zero e
  have htr_f : ODE.IsLocallyAsymptoticallyStable (fun y ↦ V (x₀ + y)) (0, 0) := by
    rwa [hconj_eq, he0] at hconj
  refine ⟨⟨hV0, fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hstay⟩ := htr_f.1.2 ε hε
    refine ⟨δ, hδ, fun T hT x hx hx0 t ht ↦ ?_⟩
    let y : ℝ → ℝ × ℝ := fun s ↦ x s - x₀
    have hy : ODE.IsLocalForwardODESol (fun p ↦ V (x₀ + p)) univ (y 0) T y :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa [y, add_sub_cancel] using (hx.hasDerivWithinAt hs).sub_const x₀⟩
    simpa only [y, ← Prod.zero_eq_mk, sub_zero] using
      hstay T hT y hy (by simpa only [y, ← Prod.zero_eq_mk, sub_zero] using hx0) t ht
  · obtain ⟨δ, hδ, hattr⟩ := htr_f.2
    refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
    let y : ℝ → ℝ × ℝ := fun s ↦ x s - x₀
    have hy : ODE.IsGlobalForwardODESol (fun p ↦ V (x₀ + p)) univ (y 0) y :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa [y, add_sub_cancel] using (hx.hasDerivWithinAt hs).sub_const x₀⟩
    have hlim := hattr y hy (by simpa only [y, ← Prod.zero_eq_mk, sub_zero] using hx0)
    have hx_eq : x = fun s ↦ x₀ + y s := funext fun s ↦ by simp [y]
    rw [hx_eq]
    have hlim' : Tendsto (fun s ↦ x₀ + y s) atTop (𝓝 (x₀ + (0, 0))) :=
      tendsto_const_nhds.add hlim
    rwa [← Prod.zero_eq_mk, add_zero] at hlim'

private lemma planarDerivMatrix_neg (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀ =
      -PaperLib.Dynamics.planarDerivMatrix V x₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PaperLib.Dynamics.planarDerivMatrix_def]

/-- **Subcritical Hopf nonlinear instability (repelling equilibrium)**: if $V$ is $C^3$ at an
equilibrium $x_0$ with $\det DF(x_0) > 0$, $\mathrm{tr}\,DF(x_0) = 0$, and strictly positive first
Lyapunov coefficient $l_1(V, x_0) > 0$, then $x_0$ is locally repelling for $V$. -/
theorem isLocallyRepellingAt_of_hopfFirstLyapunov_pos
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 3 V x₀)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V x₀).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix V x₀).trace = 0)
    (hl₁ : 0 < hopfFirstLyapunov V x₀) :
    PaperLib.Dynamics.IsLocallyRepellingAt V x₀ := by
  have hdet' : 0 < (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).det := by
    rw [planarDerivMatrix_neg]; simpa [Matrix.det_fin_two] using hdet
  have htr' : (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).trace = 0 := by
    rw [planarDerivMatrix_neg]; simp [htr]
  have hl₁' : hopfFirstLyapunov (fun x ↦ -V x) x₀ < 0 := by
    rw [hopfFirstLyapunov_neg_field]; linarith
  exact (PaperLib.Dynamics.isLocallyRepellingAt_iff V x₀).mpr
    (isLocallyAsymptoticallyStableAt_of_hopfFirstLyapunov_neg
      (by simp [hV0]) hV.neg hdet' htr' hl₁')

/-! ### 3. Cubic normal-form witnesses and linear-center benchmark -/

/-- Exact value of `hopfFirstLyapunov` for the cubic Hopf normal form
$V_c(x, y) = (-y + c x (x^2 + y^2),\, x + c y (x^2 + y^2))$: $l_1(V_c, (0, 0)) = c$. -/
theorem hopfFirstLyapunov_cubicNormalForm (c : ℝ) :
    hopfFirstLyapunov
      (fun x : ℝ × ℝ ↦ (-x.2 + c * x.1 * (x.1 ^ 2 + x.2 ^ 2),
        x.1 + c * x.2 * (x.1 ^ 2 + x.2 ^ 2))) (0, 0) = c := by
  let V : ℝ × ℝ → ℝ × ℝ := fun x ↦
    (-x.2 + c * x.1 * (x.1 ^ 2 + x.2 ^ 2), x.1 + c * x.2 * (x.1 ^ 2 + x.2 ^ 2))
  have hV0 : V (0, 0) = 0 := by simp [V]
  have hVc : ContDiff ℝ ⊤ V :=
    ((contDiff_snd.neg).add ((contDiff_const.mul contDiff_fst).mul
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).prodMk
      (contDiff_fst.add ((contDiff_const.mul contDiff_snd).mul
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  have hV3 : ContDiffAt ℝ 3 V (0, 0) := (hVc.of_le le_top).contDiffAt
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have hr : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    simpa using (h1.pow 2).fun_add (h2.pow 2)
  have hd1 : HasFDerivAt (fun x : ℝ × ℝ ↦ -x.2 + c * x.1 * (x.1 ^ 2 + x.2 ^ 2))
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have hm := (h1.const_mul c).fun_mul hr
    simpa using h2.neg.fun_add hm
  have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + c * x.2 * (x.1 ^ 2 + x.2 ^ 2))
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    have hm := (h2.const_mul c).fun_mul hr
    simpa using h1.fun_add hm
  have hMat : PaperLib.Dynamics.planarDerivMatrix V (0, 0) = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PaperLib.Dynamics.planarDerivMatrix_def, (hd1.prodMk hd2).fderiv, V]
  have hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det := by
    rw [hMat]; norm_num [Matrix.det_fin_two]
  have htr : (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).trace = 0 := by
    rw [hMat]; simp [Matrix.trace_fin_two]
  have hdet_eq : (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det = 1 := by
    rw [hMat]; norm_num [Matrix.det_fin_two]
  have hjet : (fun y : ℝ × ℝ ↦
      (hopfNormalFormLinearEquiv hdet htr).symm
          (V ((0, 0) + hopfNormalFormLinearEquiv hdet htr y)) -
        ((-Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det * y.2,
            Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det * y.1) +
          (2⁻¹ * (0 * y.1 ^ 2 + 2 * 0 * y.1 * y.2 + 0 * y.2 ^ 2),
           2⁻¹ * (0 * y.1 ^ 2 + 2 * 0 * y.1 * y.2 + 0 * y.2 ^ 2)) +
          (6⁻¹ * ((6 * c) * y.1 ^ 3 + 3 * 0 * y.1 ^ 2 * y.2 + 3 * (2 * c) * y.1 * y.2 ^ 2 +
              0 * y.2 ^ 3),
           6⁻¹ * (0 * y.1 ^ 3 + 3 * (2 * c) * y.1 ^ 2 * y.2 + 3 * 0 * y.1 * y.2 ^ 2 +
              (6 * c) * y.2 ^ 3))))
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    have hzero : ∀ y : ℝ × ℝ,
        (hopfNormalFormLinearEquiv hdet htr).symm
            (V ((0, 0) + hopfNormalFormLinearEquiv hdet htr y)) -
          ((-Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det * y.2,
              Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V (0, 0)).det * y.1) +
            (2⁻¹ * (0 * y.1 ^ 2 + 2 * 0 * y.1 * y.2 + 0 * y.2 ^ 2),
             2⁻¹ * (0 * y.1 ^ 2 + 2 * 0 * y.1 * y.2 + 0 * y.2 ^ 2)) +
            (6⁻¹ * ((6 * c) * y.1 ^ 3 + 3 * 0 * y.1 ^ 2 * y.2 + 3 * (2 * c) * y.1 * y.2 ^ 2 +
                0 * y.2 ^ 3),
             6⁻¹ * (0 * y.1 ^ 3 + 3 * (2 * c) * y.1 ^ 2 * y.2 + 3 * 0 * y.1 * y.2 ^ 2 +
                (6 * c) * y.2 ^ 3))) = 0 := by
      intro y
      have he_eq : hopfNormalFormLinearEquiv hdet htr y = (-y.1, -y.2) := by
        rw [hopfNormalFormLinearEquiv_apply hdet htr, hdet_eq, Real.sqrt_one, hMat]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]
        ext <;> ring
      have he_symm : ∀ w : ℝ × ℝ,
          (hopfNormalFormLinearEquiv hdet htr).symm w = (-w.1, -w.2) := by
        intro w
        apply (hopfNormalFormLinearEquiv hdet htr).injective
        rw [ContinuousLinearEquiv.apply_symm_apply, hopfNormalFormLinearEquiv_apply hdet htr,
          hdet_eq, Real.sqrt_one, hMat]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]
        ext <;> ring
      have h0add : (0, 0) + hopfNormalFormLinearEquiv hdet htr y =
          hopfNormalFormLinearEquiv hdet htr y := by ext <;> simp
      rw [h0add, he_eq, he_symm, hdet_eq, Real.sqrt_one]
      ext <;> dsimp [V] <;> ring
    simp_rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hval := hopfFirstLyapunov_eq_of_isLittleO hV0 hV3 hdet htr
    0 0 0 0 0 0 (6 * c) 0 (2 * c) 0 0 (2 * c) 0 (6 * c) hjet
  rw [hval]
  ring

/-- **Supercritical and subcritical cubic normal-form benchmarks**:
$(-y - x(x^2+y^2), x - y(x^2+y^2))$ has $l_1 = -1 < 0$ and is locally asymptotically stable
(in both `PaperLib.Dynamics` and `ODE` senses), while $(-y + x(x^2+y^2), x + y(x^2+y^2))$ has
$l_1 = 1 > 0$ and is locally repelling. -/
theorem hopfFirstLyapunov_cubicNormalForm_witness :
    let V_sup : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦
      (-x.2 + (-1) * x.1 * (x.1 ^ 2 + x.2 ^ 2), x.1 + (-1) * x.2 * (x.1 ^ 2 + x.2 ^ 2))
    let V_sub : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦
      (-x.2 + 1 * x.1 * (x.1 ^ 2 + x.2 ^ 2), x.1 + 1 * x.2 * (x.1 ^ 2 + x.2 ^ 2))
    hopfFirstLyapunov V_sup (0, 0) = -1 ∧
      hopfFirstLyapunov V_sub (0, 0) = 1 ∧
      PaperLib.Dynamics.IsLocallyAsymptoticallyStableAt V_sup (0, 0) ∧
      ODE.IsLocallyAsymptoticallyStable V_sup (0, 0) ∧
      PaperLib.Dynamics.IsLocallyRepellingAt V_sub (0, 0) := by
  dsimp only
  let V_sup : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦
    (-x.2 + (-1) * x.1 * (x.1 ^ 2 + x.2 ^ 2), x.1 + (-1) * x.2 * (x.1 ^ 2 + x.2 ^ 2))
  let V_sub : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦
    (-x.2 + 1 * x.1 * (x.1 ^ 2 + x.2 ^ 2), x.1 + 1 * x.2 * (x.1 ^ 2 + x.2 ^ 2))
  have hl_sup : hopfFirstLyapunov V_sup (0, 0) = -1 := hopfFirstLyapunov_cubicNormalForm (-1)
  have hl_sub : hopfFirstLyapunov V_sub (0, 0) = 1 := hopfFirstLyapunov_cubicNormalForm 1
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have hr : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    simpa using (h1.pow 2).fun_add (h2.pow 2)
  have hmat_eq : ∀ c : ℝ, PaperLib.Dynamics.planarDerivMatrix
      (fun x : ℝ × ℝ ↦ (-x.2 + c * x.1 * (x.1 ^ 2 + x.2 ^ 2),
        x.1 + c * x.2 * (x.1 ^ 2 + x.2 ^ 2))) (0, 0) = !![0, -1; 1, 0] := fun c ↦ by
    have hd1 : HasFDerivAt (fun x : ℝ × ℝ ↦ -x.2 + c * x.1 * (x.1 ^ 2 + x.2 ^ 2))
        (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      simpa using h2.neg.fun_add ((h1.const_mul c).fun_mul hr)
    have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + c * x.2 * (x.1 ^ 2 + x.2 ^ 2))
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      simpa using h1.fun_add ((h2.const_mul c).fun_mul hr)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PaperLib.Dynamics.planarDerivMatrix_def, (hd1.prodMk hd2).fderiv]
  have hc_fn : ∀ c : ℝ, ContDiff ℝ ⊤
      (fun x : ℝ × ℝ ↦ (-x.2 + c * x.1 * (x.1 ^ 2 + x.2 ^ 2),
        x.1 + c * x.2 * (x.1 ^ 2 + x.2 ^ 2))) := fun c ↦
    ((contDiff_snd.neg).add ((contDiff_const.mul contDiff_fst).mul
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).prodMk
      (contDiff_fst.add ((contDiff_const.mul contDiff_snd).mul
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  refine ⟨hl_sup, hl_sub,
    isLocallyAsymptoticallyStableAt_of_hopfFirstLyapunov_neg (by simp)
      ((hc_fn (-1)).of_le le_top).contDiffAt (by rw [hmat_eq]; norm_num [Matrix.det_fin_two])
      (by rw [hmat_eq]; simp [Matrix.trace_fin_two]) (by linarith),
    isLocallyAsymptoticallyStable_of_hopfFirstLyapunov_neg (by simp)
      ((hc_fn (-1)).of_le le_top).contDiffAt (by rw [hmat_eq]; norm_num [Matrix.det_fin_two])
      (by rw [hmat_eq]; simp [Matrix.trace_fin_two]) (by linarith),
    isLocallyRepellingAt_of_hopfFirstLyapunov_pos (by simp)
      ((hc_fn 1).of_le le_top).contDiffAt (by rw [hmat_eq]; norm_num [Matrix.det_fin_two])
      (by rw [hmat_eq]; simp [Matrix.trace_fin_two]) (by linarith)⟩

/-- **Sharpness counterexample (linear center)**: for $V_0(x, y) = (-y, x)$, we have
$l_1(V_0, (0, 0)) = 0$ and $(0, 0)$ is neither locally asymptotically stable nor locally repelling,
because circular orbits $(\varepsilon \cos t, \varepsilon \sin t)$ never decay to $(0, 0)$. -/
theorem hopfFirstLyapunov_linearCenter_counterexample :
    let V₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦ (-x.2, x.1)
    hopfFirstLyapunov V₀ (0, 0) = 0 ∧
      ¬ PaperLib.Dynamics.IsLocallyAsymptoticallyStableAt V₀ (0, 0) ∧
      ¬ PaperLib.Dynamics.IsLocallyRepellingAt V₀ (0, 0) := by
  dsimp only
  let V₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦ (-x.2, x.1)
  have hl0 : hopfFirstLyapunov V₀ (0, 0) = 0 := by
    simpa [V₀] using hopfFirstLyapunov_cubicNormalForm 0
  have hnot_att : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ¬ PaperLib.Dynamics.IsLocallyAsymptoticallyStableAt
        (fun x : ℝ × ℝ ↦ (-sgn * x.2, sgn * x.1)) (0, 0) := by
    intro sgn _ ⟨_, _, δ₀, hδ₀, hattr⟩
    let r := δ₀ / 2
    have hr : 0 < r := half_pos hδ₀
    let γ : ℝ → ℝ × ℝ := fun t ↦ (r * Real.cos (sgn * t), r * Real.sin (sgn * t))
    have hγ : ∀ t ≥ 0, HasDerivAt γ (-sgn * (γ t).2, sgn * (γ t).1) t := fun t _ ↦ by
      have harg : HasDerivAt (fun u : ℝ ↦ sgn * u) sgn t := by
        simpa using (hasDerivAt_id t).const_mul sgn
      have hc : HasDerivAt (fun u ↦ r * Real.cos (sgn * u))
          (r * (-Real.sin (sgn * t) * sgn)) t :=
        ((Real.hasDerivAt_cos (sgn * t)).comp t harg).const_mul r
      have hs : HasDerivAt (fun u ↦ r * Real.sin (sgn * u))
          (r * (Real.cos (sgn * t) * sgn)) t :=
        ((Real.hasDerivAt_sin (sgn * t)).comp t harg).const_mul r
      exact (hc.congr_deriv (by dsimp [γ]; ring)).prodMk (hs.congr_deriv (by dsimp [γ]; ring))
    have hγ0 : γ 0 ∈ Metric.ball (0 : ℝ × ℝ) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [γ, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, Prod.norm_def,
        Real.norm_eq_abs, abs_zero, abs_of_pos hr]
      rw [max_eq_left hr.le]
      exact half_lt_self hδ₀
    have hlim := (hattr (γ 0) hγ0).2 γ (fun t ht ↦ (hγ t ht).hasDerivWithinAt) rfl
    have hnorm_lim := hlim.norm
    have hge : ∀ t : ℝ, r / 2 ≤ ‖γ t‖ := fun t ↦ by
      have hsq : (γ t).1 ^ 2 + (γ t).2 ^ 2 = r ^ 2 := by
        dsimp [γ]
        calc (r * Real.cos (sgn * t)) ^ 2 + (r * Real.sin (sgn * t)) ^ 2
            = r ^ 2 * (Real.sin (sgn * t) ^ 2 + Real.cos (sgn * t) ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      have hns := sum_sq_le_two_norm_sq (γ t)
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [norm_nonneg (γ t)]
    have hlim_ge : r / 2 ≤ (0 : ℝ) := by
      have h0 : Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 0) := by
        simpa [Prod.zero_eq_mk] using hnorm_lim
      exact ge_of_tendsto h0 (Eventually.of_forall hge)
    linarith
  refine ⟨hl0, ?_, ?_⟩
  · simpa [V₀] using hnot_att 1 (Or.inl rfl)
  · rw [PaperLib.Dynamics.isLocallyRepellingAt_iff]
    have hneg_eq : (fun x : ℝ × ℝ ↦ -V₀ x) =
        fun x : ℝ × ℝ ↦ (-(-1 : ℝ) * x.2, (-1 : ℝ) * x.1) := by
      funext x; ext <;> dsimp [V₀] <;> ring
    rw [hneg_eq]
    exact hnot_att (-1) (Or.inr rfl)

end Bifurcation
