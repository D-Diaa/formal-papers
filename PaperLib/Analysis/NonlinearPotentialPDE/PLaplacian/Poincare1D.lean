module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedSine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Sharp One-Dimensional `p`-Poincaré Inequalities and Generalized `sin_p` Rayleigh Identities

This module develops the sharp one-dimensional `p`-Poincaré inequalities (`1 < p < ∞`) via the
generalized $p$-trigonometric functions (`Real.piP`, `Real.sinP`, `Real.cosP`) and a
one-dimensional Picone identity:

1. **Generalized eigenvalue constant `eigenPiP`**: $\pi_p^{\mathrm{eig}} = (p - 1)^{1/p} \pi_p$,
   positivity, evaluation `eigenPiP 2 = π`, trigonometric and Beta integral representations.
2. **Rayleigh identities for `Real.sinP`**: exact half-period and full-period energy identities on
   `[0, π_p / 2]` and `[0, π_p]`, together with scaled Rayleigh identities on `[a, b]` (`a < b`)
   for half-interval and full-interval `sin_p` eigenmodes.
3. **Sharp 1D `p`-Poincaré inequalities**: Jordan-type lower bound for `Real.sinP` on
   `[0, π_p / 2]`, the 1D Picone estimate on subintervals away from endpoint zeros, and sharp
   `p`-Poincaré inequalities `poincare1D_half_right_zero_of_integral`,
   `poincare1D_half_left_zero_of_integral`, `poincare1D_full_of_integral` and their `C¹`
   (`HasDerivAt` and `ContDiff`) corollaries.

## Main declarations

* `PLaplacian.eigenPiP`, `PLaplacian.eigenPiP_def`, `PLaplacian.eigenPiP_pos`,
  `PLaplacian.eigenPiP_two`, `PLaplacian.eigenPiP_eq_trig`, `PLaplacian.eigenPiP_eq_integral`,
  `PLaplacian.eigenPiP_rpow`, `PLaplacian.eigenPiP_div_rpow`.
* `PLaplacian.integral_abs_cosP_rpow_eq`, `PLaplacian.integral_abs_sinP_rpow_pos`,
  `PLaplacian.integral_abs_sinP_rpow_piP_eq`, `PLaplacian.integral_abs_cosP_rpow_piP_eq`,
  `PLaplacian.integral_abs_cosP_rpow_piP_eq_mul`, `PLaplacian.integral_abs_sinP_rpow_piP_pos`,
  `PLaplacian.integral_abs_sinP_half_left_zero_pos`,
  `PLaplacian.integral_abs_deriv_sinP_half_left_zero_eq`,
  `PLaplacian.integral_abs_sinP_half_right_zero_pos`,
  `PLaplacian.integral_abs_deriv_sinP_half_right_zero_eq`,
  `PLaplacian.integral_abs_sinP_full_pos`, `PLaplacian.integral_abs_deriv_sinP_full_eq`.
* `PLaplacian.sinP_ge_div_piP_div_two`, `PLaplacian.poincare1D_half_right_zero_of_integral`,
  `PLaplacian.poincare1D_half_left_zero_of_integral`, `PLaplacian.poincare1D_full_of_integral`,
  `PLaplacian.poincare1D_half_right_zero`, `PLaplacian.poincare1D_half_left_zero`,
  `PLaplacian.poincare1D_full`, `PLaplacian.poincare1D_full_of_contDiff`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace PLaplacian

/-! ### 1. Generalized eigenvalue constant `eigenPiP` -/

section EigenPiP

/-- The generalized 1D $p$-Laplace eigenvalue constant $\pi_p^{\mathrm{eig}} :=
(p - 1)^{1/p}\,\pi_p$, giving the sharp Poincaré constant $(b - a) / \pi_p^{\mathrm{eig}}$ and
first Dirichlet $p$-eigenvalue $(\pi_p^{\mathrm{eig}} / (b - a))^p$ on $(a, b)$. -/
def eigenPiP (p : ℝ) : ℝ := (p - 1) ^ (1 / p) * Real.piP p

/-- Definitional unfolding of `eigenPiP p`. -/
theorem eigenPiP_def (p : ℝ) : eigenPiP p = (p - 1) ^ (1 / p) * Real.piP p := by
  rw [eigenPiP]

/-- For every $p > 1$, `eigenPiP p` is strictly positive. -/
theorem eigenPiP_pos {p : ℝ} (hp : 1 < p) : 0 < eigenPiP p :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp) _) (Real.piP_pos hp)

/-- At $p = 2$, `eigenPiP 2 = π`. -/
@[simp, grind =]
theorem eigenPiP_two : eigenPiP 2 = Real.pi := by
  rw [eigenPiP_def, Real.piP_two]
  norm_num

/-- Trigonometric closed form: `eigenPiP p = 2 * π * (p - 1)^(1/p) / (p * sin (π / p))`. -/
theorem eigenPiP_eq_trig (p : ℝ) :
    eigenPiP p = 2 * Real.pi * (p - 1) ^ (1 / p) / (p * Real.sin (Real.pi / p)) := by
  rw [eigenPiP_def, Real.piP_def]
  ring

/-- Beta-integral representation of `eigenPiP p` for $p > 1$:
`eigenPiP p = 2 * (p - 1) ^ (1 / p) * ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (-(1 / p))`. -/
theorem eigenPiP_eq_integral {p : ℝ} (hp : 1 < p) :
    eigenPiP p = 2 * (p - 1) ^ (1 / p) * ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (-(1 / p)) := by
  rw [eigenPiP_def, show Real.piP p = 2 * (Real.piP p / 2) by ring,
    Real.piP_div_two_eq_integral hp]
  ring

/-- Power identity `(eigenPiP p) ^ p = (p - 1) * (Real.piP p) ^ p` for $p > 1$. -/
theorem eigenPiP_rpow {p : ℝ} (hp : 1 < p) :
    eigenPiP p ^ p = (p - 1) * Real.piP p ^ p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have hpi : 0 ≤ Real.piP p := (Real.piP_pos hp).le
  rw [eigenPiP_def, Real.mul_rpow (Real.rpow_nonneg hp1 _) hpi,
    ← Real.rpow_mul hp1, one_div_mul_cancel hp0, Real.rpow_one]

/-- Quotient power identity `(eigenPiP p / L) ^ p = (p - 1) * (Real.piP p / L) ^ p`
for $p > 1$ and $L \ge 0$. -/
theorem eigenPiP_div_rpow {p L : ℝ} (hp : 1 < p) (hL : 0 ≤ L) :
    (eigenPiP p / L) ^ p = (p - 1) * (Real.piP p / L) ^ p := by
  rw [Real.div_rpow (eigenPiP_pos hp).le hL, eigenPiP_rpow hp,
    Real.div_rpow (Real.piP_pos hp).le hL, mul_div_assoc']

end EigenPiP

/-! ### 2. Rayleigh identities for `Real.sinP` and `Real.cosP` -/

section RayleighSinP

/-- Half-period Rayleigh identity for `Real.sinP` on $[0, \pi_p / 2]$: for $p > 1$,
$\int_0^{\pi_p / 2} |\cos_p(t)|^p\,dt = (p - 1) \int_0^{\pi_p / 2} |\sin_p(t)|^p\,dt$. -/
theorem integral_abs_cosP_rpow_eq {p : ℝ} (hp : 1 < p) :
    ∫ t in (0 : ℝ)..(Real.piP p / 2), |Real.cosP p t| ^ p =
      (p - 1) * ∫ t in (0 : ℝ)..(Real.piP p / 2), |Real.sinP p t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont_sin : Continuous (fun t ↦ |Real.sinP p t| ^ p) :=
    (Real.continuous_sinP hp).abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hcont_cos : Continuous (fun t ↦ |Real.cosP p t| ^ p) :=
    (Real.continuous_cosP hp).abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hcont_rhs : Continuous (fun t ↦ 1 - p * |Real.sinP p t| ^ p) :=
    continuous_const.sub (continuous_const.mul hcont_sin)
  have hftc : ∫ t in (0 : ℝ)..(Real.piP p / 2), (1 - p * |Real.sinP p t| ^ p) =
      TauCeti.Manifold.signedPower p (Real.cosP p (Real.piP p / 2)) *
        Real.sinP p (Real.piP p / 2) -
      TauCeti.Manifold.signedPower p (Real.cosP p 0) * Real.sinP p 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_signedPower_cosP_mul_sinP hp t)
      (hcont_rhs.intervalIntegrable _ _)
  rw [Real.cosP_piP_div_two hp, TauCeti.Manifold.signedPower_zero, zero_mul, Real.sinP_zero hp,
    mul_zero, sub_self] at hftc
  have heq : (fun t ↦ 1 - p * |Real.sinP p t| ^ p) =
      fun t ↦ |Real.cosP p t| ^ p - (p - 1) * |Real.sinP p t| ^ p :=
    funext fun t ↦ (Real.abs_cosP_rpow_sub_mul_abs_sinP_rpow hp t).symm
  rw [heq, intervalIntegral.integral_sub (hcont_cos.intervalIntegrable _ _)
    ((hcont_sin.const_mul (p - 1)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
  exact hftc

/-- Strict positivity of $\int_0^{\pi_p / 2} |\sin_p(t)|^p\,dt$ for $p > 1$. -/
theorem integral_abs_sinP_rpow_pos {p : ℝ} (hp : 1 < p) :
    0 < ∫ t in (0 : ℝ)..(Real.piP p / 2), |Real.sinP p t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hT2 : 0 < Real.piP p / 2 := half_pos (Real.piP_pos hp)
  have hcont : ContinuousOn (fun t ↦ |Real.sinP p t| ^ p) (Icc 0 (Real.piP p / 2)) :=
    ((Real.continuous_sinP hp).abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
  refine intervalIntegral.integral_pos hT2 hcont (fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_
  refine ⟨Real.piP p / 2, right_mem_Icc.mpr hT2.le, ?_⟩
  rw [Real.sinP_piP_div_two hp, abs_one, Real.one_rpow]
  exact zero_lt_one

/-- Full half-period symmetry for `|sinP|^p` on $[0, \pi_p]$. -/
theorem integral_abs_sinP_rpow_piP_eq {p : ℝ} (hp : 1 < p) :
    ∫ t in (0 : ℝ)..(Real.piP p), |Real.sinP p t| ^ p =
      2 * ∫ t in (0 : ℝ)..(Real.piP p / 2), |Real.sinP p t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : Continuous (fun t ↦ |Real.sinP p t| ^ p) :=
    (Real.continuous_sinP hp).abs.rpow_const fun _ ↦ Or.inr hp0.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.piP p / 2))
    (hcont.intervalIntegrable (Real.piP p / 2) (Real.piP p))]
  have hrefl : ∫ t in (Real.piP p / 2)..(Real.piP p), |Real.sinP p t| ^ p =
      ∫ t in (0 : ℝ)..(Real.piP p / 2), |Real.sinP p t| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ |Real.sinP p t| ^ p) (Real.piP p) (a := (0 : ℝ)) (b := Real.piP p / 2)
    have hcongr : ∫ x in (0 : ℝ)..(Real.piP p / 2), |Real.sinP p (Real.piP p - x)| ^ p =
        ∫ x in (0 : ℝ)..(Real.piP p / 2), |Real.sinP p x| ^ p :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [Real.sinP_piP_sub hp]
    rw [sub_zero, show Real.piP p - Real.piP p / 2 = Real.piP p / 2 by ring] at hcomp
    exact hcomp.symm.trans hcongr
  rw [hrefl, two_mul]

/-- Full half-period symmetry for `|cosP|^p` on $[0, \pi_p]$. -/
theorem integral_abs_cosP_rpow_piP_eq {p : ℝ} (hp : 1 < p) :
    ∫ t in (0 : ℝ)..(Real.piP p), |Real.cosP p t| ^ p =
      2 * ∫ t in (0 : ℝ)..(Real.piP p / 2), |Real.cosP p t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : Continuous (fun t ↦ |Real.cosP p t| ^ p) :=
    (Real.continuous_cosP hp).abs.rpow_const fun _ ↦ Or.inr hp0.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.piP p / 2))
    (hcont.intervalIntegrable (Real.piP p / 2) (Real.piP p))]
  have hrefl : ∫ t in (Real.piP p / 2)..(Real.piP p), |Real.cosP p t| ^ p =
      ∫ t in (0 : ℝ)..(Real.piP p / 2), |Real.cosP p t| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ |Real.cosP p t| ^ p) (Real.piP p) (a := (0 : ℝ)) (b := Real.piP p / 2)
    have hcongr : ∫ x in (0 : ℝ)..(Real.piP p / 2), |Real.cosP p (Real.piP p - x)| ^ p =
        ∫ x in (0 : ℝ)..(Real.piP p / 2), |Real.cosP p x| ^ p :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [Real.cosP_piP_sub hp, abs_neg]
    rw [sub_zero, show Real.piP p - Real.piP p / 2 = Real.piP p / 2 by ring] at hcomp
    exact hcomp.symm.trans hcongr
  rw [hrefl, two_mul]

/-- Full half-period Rayleigh identity on $[0, \pi_p]$ for $p > 1$. -/
theorem integral_abs_cosP_rpow_piP_eq_mul {p : ℝ} (hp : 1 < p) :
    ∫ t in (0 : ℝ)..(Real.piP p), |Real.cosP p t| ^ p =
      (p - 1) * ∫ t in (0 : ℝ)..(Real.piP p), |Real.sinP p t| ^ p := by
  rw [integral_abs_cosP_rpow_piP_eq hp, integral_abs_sinP_rpow_piP_eq hp,
    integral_abs_cosP_rpow_eq hp]
  ring

/-- Strict positivity of $\int_0^{\pi_p} |\sin_p(t)|^p\,dt$ for $p > 1$. -/
theorem integral_abs_sinP_rpow_piP_pos {p : ℝ} (hp : 1 < p) :
    0 < ∫ t in (0 : ℝ)..(Real.piP p), |Real.sinP p t| ^ p := by
  rw [integral_abs_sinP_rpow_piP_eq hp]
  exact mul_pos two_pos (integral_abs_sinP_rpow_pos hp)

private lemma hasDerivAt_sinP_affine {p : ℝ} (hp : 1 < p) (α β s : ℝ) :
    HasDerivAt (fun t ↦ Real.sinP p (α * t + β)) (α * Real.cosP p (α * s + β)) s := by
  have hlin : HasDerivAt (fun t ↦ α * t + β) α s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul α).add_const β
  exact ((Real.hasDerivAt_sinP hp (α * s + β)).comp s hlin).congr_deriv (mul_comm _ _)

private lemma integral_abs_sinP_affine_eq {p a b α β : ℝ} (hα : α ≠ 0) :
    ∫ t in a..b, |Real.sinP p (α * t + β)| ^ p =
      α⁻¹ * ∫ u in (α * a + β)..(α * b + β), |Real.sinP p u| ^ p := by
  have h := intervalIntegral.integral_comp_mul_add
    (fun u ↦ |Real.sinP p u| ^ p) hα β (a := a) (b := b)
  simpa only [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hα] using h

private lemma integral_abs_deriv_sinP_affine_eq {p a b α β : ℝ} (hp : 1 < p) (hα : 0 < α) :
    ∫ t in a..b, |deriv (fun s ↦ Real.sinP p (α * s + β)) t| ^ p =
      α ^ p * α⁻¹ * ∫ u in (α * a + β)..(α * b + β), |Real.cosP p u| ^ p := by
  have hd : ∀ t, deriv (fun s ↦ Real.sinP p (α * s + β)) t = α * Real.cosP p (α * t + β) :=
    fun t ↦ (hasDerivAt_sinP_affine hp α β t).deriv
  simp_rw [hd, abs_mul, abs_of_pos hα, Real.mul_rpow hα.le (abs_nonneg _),
    intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_mul_add
    (fun u ↦ |Real.cosP p u| ^ p) hα.ne' β (a := a) (b := b)
  rw [smul_eq_mul] at h
  rw [h, mul_assoc]

/-- Strict positivity of the $L^p(a, b)$ energy of the half-interval mode vanishing at $a$. -/
theorem integral_abs_sinP_half_left_zero_pos {p a b : ℝ} (hp : 1 < p) (hab : a < b) :
    0 < ∫ t in a..b, |Real.sinP p (Real.piP p * (t - a) / (2 * (b - a)))| ^ p := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set α : ℝ := Real.piP p / (2 * (b - a))
  have hα : 0 < α := div_pos (Real.piP_pos hp) (mul_pos two_pos hba)
  have harg (t : ℝ) : Real.piP p * (t - a) / (2 * (b - a)) = α * t + -α * a := by
    dsimp only [α]; field_simp [hba.ne']; ring
  simp_rw [harg, integral_abs_sinP_affine_eq hα.ne']
  have ha0 : α * a + -α * a = 0 := by ring
  have hb0 : α * b + -α * a = Real.piP p / 2 := by
    dsimp only [α]; field_simp [hba.ne']; ring
  rw [ha0, hb0]
  exact mul_pos (inv_pos.mpr hα) (integral_abs_sinP_rpow_pos hp)

/-- Scaled Rayleigh identity on $[a, b]$ ($a < b$) for the half-interval mode vanishing at $a$. -/
theorem integral_abs_deriv_sinP_half_left_zero_eq {p a b : ℝ} (hp : 1 < p) (hab : a < b) :
    ∫ t in a..b, |deriv (fun s ↦ Real.sinP p (Real.piP p * (s - a) / (2 * (b - a)))) t| ^ p =
      (eigenPiP p / (2 * (b - a))) ^ p *
        ∫ t in a..b, |Real.sinP p (Real.piP p * (t - a) / (2 * (b - a)))| ^ p := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set α : ℝ := Real.piP p / (2 * (b - a))
  have hα : 0 < α := div_pos (Real.piP_pos hp) (mul_pos two_pos hba)
  have harg (s : ℝ) : Real.piP p * (s - a) / (2 * (b - a)) = α * s + -α * a := by
    dsimp only [α]; field_simp [hba.ne']; ring
  have ha0 : α * a + -α * a = 0 := by ring
  have hb0 : α * b + -α * a = Real.piP p / 2 := by dsimp only [α]; field_simp [hba.ne']; ring
  simp_rw [harg]
  rw [integral_abs_deriv_sinP_affine_eq hp hα, integral_abs_sinP_affine_eq hα.ne',
    ha0, hb0, integral_abs_cosP_rpow_eq hp]
  have hpow : (eigenPiP p / (2 * (b - a))) ^ p = (p - 1) * α ^ p := by
    simpa only [α, div_div] using eigenPiP_div_rpow hp (mul_nonneg zero_le_two hba.le)
  rw [hpow]
  ring

/-- Strict positivity of the $L^p(a, b)$ energy of the half-interval mode vanishing at $b$. -/
theorem integral_abs_sinP_half_right_zero_pos {p a b : ℝ} (hp : 1 < p) (hab : a < b) :
    0 < ∫ t in a..b, |Real.sinP p (Real.piP p * (b - t) / (2 * (b - a)))| ^ p := by
  have hsym : ∫ t in a..b, |Real.sinP p (Real.piP p * (b - t) / (2 * (b - a)))| ^ p =
      ∫ t in a..b, |Real.sinP p (Real.piP p * (t - a) / (2 * (b - a)))| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ |Real.sinP p (Real.piP p * (u - a) / (2 * (b - a)))| ^ p) (a + b) (a := a) (b := b)
    rw [show a + b - b = a by ring, show a + b - a = b by ring] at hcomp
    have harg (t : ℝ) : Real.piP p * (b - t) / (2 * (b - a)) =
        Real.piP p * (a + b - t - a) / (2 * (b - a)) := by ring_nf
    simp_rw [harg]
    exact hcomp
  rw [hsym]
  exact integral_abs_sinP_half_left_zero_pos hp hab

/-- Scaled Rayleigh identity on $[a, b]$ ($a < b$) for the half-interval mode vanishing at $b$. -/
theorem integral_abs_deriv_sinP_half_right_zero_eq {p a b : ℝ} (hp : 1 < p) (hab : a < b) :
    ∫ t in a..b, |deriv (fun s ↦ Real.sinP p (Real.piP p * (b - s) / (2 * (b - a)))) t| ^ p =
      (eigenPiP p / (2 * (b - a))) ^ p *
        ∫ t in a..b, |Real.sinP p (Real.piP p * (b - t) / (2 * (b - a)))| ^ p := by
  have hd_refl : ∀ t,
      deriv (fun s ↦ Real.sinP p (Real.piP p * (b - s) / (2 * (b - a)))) t =
        -deriv (fun s ↦ Real.sinP p (Real.piP p * (s - a) / (2 * (b - a)))) (a + b - t) := by
    intro t
    have h1 := hasDerivAt_sinP_affine hp (-(Real.piP p / (2 * (b - a))))
      ((Real.piP p / (2 * (b - a))) * b) t
    have h2 := hasDerivAt_sinP_affine hp (Real.piP p / (2 * (b - a)))
      (-(Real.piP p / (2 * (b - a))) * a) (a + b - t)
    have heq1 : (fun s ↦ Real.sinP p (Real.piP p * (b - s) / (2 * (b - a)))) =
        fun s ↦ Real.sinP p (-(Real.piP p / (2 * (b - a))) * s +
          (Real.piP p / (2 * (b - a))) * b) := funext fun s ↦ by congr 1; ring
    have heq2 : (fun s ↦ Real.sinP p (Real.piP p * (s - a) / (2 * (b - a)))) =
        fun s ↦ Real.sinP p ((Real.piP p / (2 * (b - a))) * s +
          -(Real.piP p / (2 * (b - a))) * a) := funext fun s ↦ by congr 1; ring
    rw [heq1, h1.deriv, heq2, h2.deriv]
    have harg : -(Real.piP p / (2 * (b - a))) * t + (Real.piP p / (2 * (b - a))) * b =
        (Real.piP p / (2 * (b - a))) * (a + b - t) + -(Real.piP p / (2 * (b - a))) * a := by ring
    rw [harg]; ring
  have hval_refl : ∫ t in a..b, |Real.sinP p (Real.piP p * (b - t) / (2 * (b - a)))| ^ p =
      ∫ t in a..b, |Real.sinP p (Real.piP p * (t - a) / (2 * (b - a)))| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ |Real.sinP p (Real.piP p * (u - a) / (2 * (b - a)))| ^ p) (a + b) (a := a) (b := b)
    rw [show a + b - b = a by ring, show a + b - a = b by ring] at hcomp
    have harg (t : ℝ) : Real.piP p * (b - t) / (2 * (b - a)) =
        Real.piP p * (a + b - t - a) / (2 * (b - a)) := by ring_nf
    simp_rw [harg]
    exact hcomp
  have hd_int : ∫ t in a..b,
        |deriv (fun s ↦ Real.sinP p (Real.piP p * (b - s) / (2 * (b - a)))) t| ^ p =
      ∫ t in a..b, |deriv (fun s ↦ Real.sinP p (Real.piP p * (s - a) / (2 * (b - a)))) t| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ |deriv (fun s ↦ Real.sinP p (Real.piP p * (s - a) / (2 * (b - a)))) u| ^ p)
      (a + b) (a := a) (b := b)
    rw [show a + b - b = a by ring, show a + b - a = b by ring] at hcomp
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hcomp
    rw [hd_refl t, abs_neg]
  rw [hd_int, hval_refl, integral_abs_deriv_sinP_half_left_zero_eq hp hab]

/-- Strict positivity of the $L^p(a, b)$ energy of the full-interval mode vanishing at $a$ and
$b$. -/
theorem integral_abs_sinP_full_pos {p a b : ℝ} (hp : 1 < p) (hab : a < b) :
    0 < ∫ t in a..b, |Real.sinP p (Real.piP p * (t - a) / (b - a))| ^ p := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set α : ℝ := Real.piP p / (b - a)
  have hα : 0 < α := div_pos (Real.piP_pos hp) hba
  have harg (t : ℝ) : Real.piP p * (t - a) / (b - a) = α * t + -α * a := by
    dsimp only [α]; field_simp [hba.ne']; ring
  simp_rw [harg, integral_abs_sinP_affine_eq hα.ne']
  have ha0 : α * a + -α * a = 0 := by ring
  have hb0 : α * b + -α * a = Real.piP p := by
    dsimp only [α]; field_simp [hba.ne']; ring
  rw [ha0, hb0]
  exact mul_pos (inv_pos.mpr hα) (integral_abs_sinP_rpow_piP_pos hp)

/-- Scaled Rayleigh identity on $[a, b]$ ($a < b$) for the full-interval mode vanishing at $a$ and
$b$. -/
theorem integral_abs_deriv_sinP_full_eq {p a b : ℝ} (hp : 1 < p) (hab : a < b) :
    ∫ t in a..b, |deriv (fun s ↦ Real.sinP p (Real.piP p * (s - a) / (b - a))) t| ^ p =
      (eigenPiP p / (b - a)) ^ p *
        ∫ t in a..b, |Real.sinP p (Real.piP p * (t - a) / (b - a))| ^ p := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set α : ℝ := Real.piP p / (b - a)
  have hα : 0 < α := div_pos (Real.piP_pos hp) hba
  have harg (s : ℝ) : Real.piP p * (s - a) / (b - a) = α * s + -α * a := by
    dsimp only [α]; field_simp [hba.ne']; ring
  have ha0 : α * a + -α * a = 0 := by ring
  have hb0 : α * b + -α * a = Real.piP p := by dsimp only [α]; field_simp [hba.ne']; ring
  simp_rw [harg]
  rw [integral_abs_deriv_sinP_affine_eq hp hα, integral_abs_sinP_affine_eq hα.ne',
    ha0, hb0, integral_abs_cosP_rpow_piP_eq_mul hp]
  rw [eigenPiP_div_rpow hp hba.le]
  dsimp only [α]
  ring

end RayleighSinP

/-! ### 3. Jordan-type bound for `Real.sinP`, 1D Picone estimate, and sharp 1D Poincaré -/

section PiconeAndPoincare1D

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * TauCeti.Manifold.signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t : ℝ ↦ (-t) ^ p :=
      (gt_mem_nhds hs).mono fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
    have h1 : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-s) ^ (p - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hs).ne')).comp s (hasDerivAt_id s).neg
    refine h1.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [TauCeti.Manifold.signedPower_of_neg p hs]; ring
  · rw [TauCeti.Manifold.signedPower_zero, mul_zero, hasDerivAt_iff_tendsto]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have htend : Tendsto (fun x : ℝ ↦ |x| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have h := ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).continuousAt (x := 0)).tendsto
      simpa only [abs_zero, Real.zero_rpow hp1.ne'] using h
    refine squeeze_zero (fun _ ↦ by positivity) ?_ htend
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow hp1.ne']
    · have h0 := Real.zero_rpow (zero_lt_one.trans hp).ne'
      have hdiv : ‖x - 0‖⁻¹ * ‖|x| ^ p - |0| ^ p - (x - 0) • 0‖ = |x| ^ (p - 1) := by
        rw [sub_zero, abs_zero, h0, sub_zero, smul_eq_mul, mul_zero, sub_zero,
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p),
          mul_comm |x|⁻¹, ← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr hx)]
        congr 1
      exact hdiv.le
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t : ℝ ↦ t ^ p :=
      (lt_mem_nhds hs).mono fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    refine h1.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [TauCeti.Manifold.signedPower_of_nonneg hp hs.le]

/-- Jordan-type linear lower bound for `Real.sinP` on $[0, \pi_p / 2]$: for $p > 1$ and
$x \in [0, \pi_p / 2]$, $x / (\pi_p / 2) \le \sin_p(x)$. -/
theorem sinP_ge_div_piP_div_two {p x : ℝ} (hp : 1 < p) (hx : x ∈ Icc 0 (Real.piP p / 2)) :
    x / (Real.piP p / 2) ≤ Real.sinP p x := by
  have hT : 0 < Real.piP p / 2 := half_pos (Real.piP_pos hp)
  have hcos_nonneg : ∀ t ∈ Icc 0 (Real.piP p / 2), 0 ≤ Real.cosP p t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [Real.cosP_piP_div_two hp]
    · exact (Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [hT, ht.1], hlt⟩).le
  have hcos_anti : AntitoneOn (Real.cosP p) (Icc 0 (Real.piP p / 2)) := by
    intro y hy z hz hyz
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hsin_le : Real.sinP p y ≤ Real.sinP p z :=
      (Real.strictMonoOn_sinP hp).monotoneOn
        ⟨by linarith [hT, hy.1], hy.2⟩ ⟨by linarith [hT, hz.1], hz.2⟩ hyz
    have hsin_nn : 0 ≤ Real.sinP p y := by
      rw [← Real.sinP_zero hp]
      exact (Real.strictMonoOn_sinP hp).monotoneOn
        ⟨by linarith [hT], by linarith [hT]⟩ ⟨by linarith [hT, hy.1], hy.2⟩ hy.1
    have hsin_z_nn : 0 ≤ Real.sinP p z := hsin_nn.trans hsin_le
    have hpow_sin : |Real.sinP p y| ^ p ≤ |Real.sinP p z| ^ p := by
      rw [abs_of_nonneg hsin_nn, abs_of_nonneg hsin_z_nn]
      exact Real.rpow_le_rpow hsin_nn hsin_le hp0.le
    have hpyth_y := Real.abs_sinP_rpow_add_abs_cosP_rpow hp y
    have hpyth_z := Real.abs_sinP_rpow_add_abs_cosP_rpow hp z
    have hpow_cos : (Real.cosP p z) ^ p ≤ (Real.cosP p y) ^ p := by
      rw [← abs_of_nonneg (hcos_nonneg z hz), ← abs_of_nonneg (hcos_nonneg y hy)]
      linarith
    by_contra! hlt
    exact absurd hpow_cos (Real.rpow_lt_rpow (hcos_nonneg y hy) hlt hp0).not_ge
  have hcont_cos : Continuous (Real.cosP p) := Real.continuous_cosP hp
  have hI1 : x * Real.cosP p x ≤ Real.sinP p x := by
    have hftc : ∫ t in (0 : ℝ)..x, Real.cosP p t = Real.sinP p x := by
      simpa only [Real.sinP_zero hp, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ Real.hasDerivAt_sinP hp t) (hcont_cos.intervalIntegrable 0 x)
    rw [← hftc]
    have hconst : ∫ _ in (0 : ℝ)..x, Real.cosP p x = x * Real.cosP p x := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hx.1 (intervalIntegrable_const)
      (hcont_cos.intervalIntegrable 0 x) fun t ht ↦ hcos_anti ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2
  have hI2 : 1 - Real.sinP p x ≤ (Real.piP p / 2 - x) * Real.cosP p x := by
    have hftc : ∫ t in x..(Real.piP p / 2), Real.cosP p t = 1 - Real.sinP p x := by
      simpa only [Real.sinP_piP_div_two hp] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ Real.hasDerivAt_sinP hp t) (hcont_cos.intervalIntegrable x (Real.piP p / 2))
    rw [← hftc]
    have hconst : ∫ _ in x..(Real.piP p / 2), Real.cosP p x =
        (Real.piP p / 2 - x) * Real.cosP p x := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hx.2 (hcont_cos.intervalIntegrable x (Real.piP p / 2))
      intervalIntegrable_const fun t ht ↦ hcos_anti hx ⟨hx.1.trans ht.1, ht.2⟩ ht.1
  have h1 : (Real.piP p / 2 - x) * (x * Real.cosP p x) ≤
      (Real.piP p / 2 - x) * Real.sinP p x :=
    mul_le_mul_of_nonneg_left hI1 (sub_nonneg.mpr hx.2)
  have h2 : x * (1 - Real.sinP p x) ≤ x * ((Real.piP p / 2 - x) * Real.cosP p x) :=
    mul_le_mul_of_nonneg_left hI2 hx.1
  rw [div_le_iff₀ hT]
  nlinarith

private lemma intervalIntegrable_of_hasDerivAt_rpow {p a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {φ φ' : ℝ → ℝ} (hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hint : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume a b) :
    IntervalIntegrable φ' volume a b := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have haesm_Ioo : AEStronglyMeasurable φ' (volume.restrict (Ioo a b)) := by
    refine (aestronglyMeasurable_deriv φ (volume.restrict (Ioo a b))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hderiv t ht).deriv
  have haesm : AEStronglyMeasurable φ' (volume.restrict (Ioc a b)) := by
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  have hint_Ioc : Integrable (fun t ↦ ‖φ' t‖ ^ p) (volume.restrict (Ioc a b)) := by
    simpa only [Real.norm_eq_abs] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint).integrable
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hmemLp : MemLp φ' q (volume.restrict (Ioc a b)) :=
    (integrable_norm_rpow_iff haesm hq0 hq_top).mp
      (by simpa only [q, ENNReal.toReal_ofReal hp0.le] using hint_Ioc)
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((hmemLp.mono_exponent hq1).integrable le_rfl)

private lemma holder_intervalIntegral_abs_le {p c d : ℝ} (hp : 1 < p) (hcd : c ≤ d)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume c d)
    (hfp : IntervalIntegrable (fun t ↦ |f t| ^ p) volume c d) :
    (∫ t in c..d, |f t|) ^ p ≤ (d - c) ^ (p - 1) * ∫ t in c..d, |f t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hf_int : Integrable (fun t ↦ |f t|) (volume.restrict (Ioc c d)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hf).norm
  have hfp_int : Integrable (fun t ↦ |f t| ^ p) (volume.restrict (Ioc c d)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hfp
  have hlin := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Ioc c d)) (u := fun t ↦ ‖f t‖ₑ) hp.le
  have hmu : (volume.restrict (Ioc c d)) Set.univ = ENNReal.ofReal (d - c) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  have h1 : (∫⁻ t in Ioc c d, ‖f t‖ₑ) = ENNReal.ofReal (∫ t in c..d, |f t|) := by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [intervalIntegral.integral_of_le hcd,
      ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  have h2 : (∫⁻ t in Ioc c d, ‖f t‖ₑ ^ p) = ENNReal.ofReal (∫ t in c..d, |f t| ^ p) := by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [intervalIntegral.integral_of_le hcd,
      ofReal_integral_eq_lintegral_ofReal hfp_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  have hpos_i1 : 0 ≤ ∫ t in c..d, |f t| :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ abs_nonneg _
  rw [hmu, h1, h2, ENNReal.ofReal_rpow_of_nonneg hpos_i1 hp0.le,
    ENNReal.ofReal_rpow_of_nonneg hdc hp1, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdc _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hdc _)
    (intervalIntegral.integral_nonneg hcd fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p))).mp hlin

private lemma picone1D_ineq_on_Icc {p l r α β : ℝ} (hp : 1 < p) (hlr : l ≤ r) (hα : α ≠ 0)
    (hpos : ∀ t ∈ Icc l r, α * t + β ∈ Ioo 0 (Real.piP p)) {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc l r))
    (hderiv : ∀ t ∈ Ioo l r, HasDerivAt φ (φ' t) t)
    (hint1 : IntervalIntegrable φ' volume l r)
    (hintp : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume l r) :
    ((p - 1) * |α| ^ p) * ∫ t in l..r, |φ t| ^ p ≤
      (∫ t in l..r, |φ' t| ^ p) +
        (|φ l| ^ p * (TauCeti.Manifold.signedPower p (α * Real.cosP p (α * l + β)) /
            (Real.sinP p (α * l + β)) ^ (p - 1)) -
         |φ r| ^ p * (TauCeti.Manifold.signedPower p (α * Real.cosP p (α * r + β)) /
            (Real.sinP p (α * r + β)) ^ (p - 1))) := by
  rcases hlr.eq_or_lt with rfl | hlt
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let w : ℝ → ℝ := fun t ↦ Real.sinP p (α * t + β)
  let w' : ℝ → ℝ := fun t ↦ α * Real.cosP p (α * t + β)
  let Q : ℝ → ℝ := fun t ↦ TauCeti.Manifold.signedPower p (w' t) / (w t) ^ (p - 1)
  let Q' : ℝ → ℝ := fun t ↦ -(p - 1) * |α| ^ p - (p - 1) * (|w' t| / w t) ^ p
  let F : ℝ → ℝ := fun t ↦ |φ t| ^ p * Q t
  let F' : ℝ → ℝ := fun t ↦ p * TauCeti.Manifold.signedPower p (φ t) * φ' t * Q t + |φ t| ^ p * Q' t
  have hw_pos : ∀ t ∈ Icc l r, 0 < w t := fun t ht ↦ Real.sinP_pos_of_mem_Ioo hp (hpos t ht)
  have hw_cont : Continuous w := (Real.continuous_sinP hp).comp (by fun_prop)
  have hw'_cont : Continuous w' :=
    continuous_const.mul ((Real.continuous_cosP hp).comp (by fun_prop))
  have hQ_cont : ContinuousOn Q (Icc l r) :=
    ((TauCeti.Manifold.continuous_signedPower hp).comp hw'_cont).continuousOn.div
      ((hw_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr hp1.le))
      fun t ht ↦ (Real.rpow_pos_of_pos (hw_pos t ht) _).ne'
  have hQ'_cont : ContinuousOn Q' (Icc l r) :=
    continuousOn_const.sub (continuousOn_const.mul
      ((hw'_cont.abs.continuousOn.div hw_cont.continuousOn fun t ht ↦ (hw_pos t ht).ne').rpow_const
        fun _ _ ↦ Or.inr hp0.le))
  have hφ_pow_cont : ContinuousOn (fun t ↦ |φ t| ^ p) (Icc l r) :=
    hcont.abs.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hF_cont : ContinuousOn F (Icc l r) := hφ_pow_cont.mul hQ_cont
  have hQ_deriv : ∀ t ∈ Ioo l r, HasDerivAt Q (Q' t) t := fun t ht ↦ by
    have hwt : 0 < w t := hw_pos t (Ioo_subset_Icc_self ht)
    have hdw : HasDerivAt w (w' t) t := hasDerivAt_sinP_affine hp α β t
    have hd_den : HasDerivAt (fun s ↦ (w s) ^ (p - 1)) ((p - 1) * (w t) ^ (p - 2) * w' t) t := by
      have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hwt.ne')).comp t hdw
      refine hd.congr_deriv ?_
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [hexp]
    have hd_num : HasDerivAt (fun s ↦ TauCeti.Manifold.signedPower p (w' s))
        (-(p - 1) * |α| ^ p * (w t) ^ (p - 1)) t := by
      have heq : (fun s ↦ TauCeti.Manifold.signedPower p (w' s)) =
          fun s ↦ TauCeti.Manifold.signedPower p α *
            TauCeti.Manifold.signedPower p (Real.cosP p (α * s + β)) :=
        funext fun s ↦ TauCeti.Manifold.signedPower_mul p α _
      rw [heq]
      have hlin : HasDerivAt (fun s ↦ α * s + β) α t := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul α).add_const β
      have hcos := ((Real.hasDerivAt_signedPower_cosP hp (α * t + β)).comp t hlin).const_mul
        (TauCeti.Manifold.signedPower p α)
      refine hcos.congr_deriv ?_
      have hsp : TauCeti.Manifold.signedPower p α * α = |α| ^ p :=
        TauCeti.Manifold.signedPower_mul_self hp α
      calc TauCeti.Manifold.signedPower p α *
            (-(p - 1) * TauCeti.Manifold.signedPower p (w t) * α)
          = -(p - 1) * (TauCeti.Manifold.signedPower p α * α) *
              TauCeti.Manifold.signedPower p (w t) := by ring
        _ = -(p - 1) * |α| ^ p * (w t) ^ (p - 1) := by
            rw [hsp, TauCeti.Manifold.signedPower_of_nonneg hp hwt.le]
    have hdiv := hd_num.div hd_den (Real.rpow_pos_of_pos hwt _).ne'
    refine hdiv.congr_deriv ?_
    have hden_ne : (w t) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hwt _).ne'
    have hsq_eq : (w t ^ (p - 1)) ^ 2 = w t ^ (2 * (p - 1)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hwt.le]; congr 1; push_cast; ring
    have hpow_div : w t ^ (p - 2) / (w t ^ (p - 1)) ^ 2 = (w t ^ p)⁻¹ := by
      rw [hsq_eq, div_eq_mul_inv, ← Real.rpow_neg hwt.le, ← Real.rpow_add hwt,
        ← Real.rpow_neg hwt.le]
      congr 1; ring
    have h1 : (-(p - 1) * |α| ^ p * w t ^ (p - 1) * w t ^ (p - 1)) / (w t ^ (p - 1)) ^ 2 =
        -(p - 1) * |α| ^ p := by field_simp [hden_ne]
    have h2 : (TauCeti.Manifold.signedPower p (w' t) * ((p - 1) * w t ^ (p - 2) * w' t)) /
        (w t ^ (p - 1)) ^ 2 = (p - 1) * (|w' t| / w t) ^ p := by
      have hmul : TauCeti.Manifold.signedPower p (w' t) * w' t = |w' t| ^ p :=
        TauCeti.Manifold.signedPower_mul_self hp (w' t)
      rw [show (TauCeti.Manifold.signedPower p (w' t) * ((p - 1) * w t ^ (p - 2) * w' t)) /
          (w t ^ (p - 1)) ^ 2 =
          (p - 1) * (TauCeti.Manifold.signedPower p (w' t) * w' t) *
            (w t ^ (p - 2) / (w t ^ (p - 1)) ^ 2) by ring,
        hmul, hpow_div, Real.div_rpow (abs_nonneg _) hwt.le, div_eq_mul_inv, mul_assoc]
    rw [sub_div, h1, h2]
  have hF_deriv : ∀ t ∈ Ioo l r, HasDerivAt F (F' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ |φ s| ^ p) (p * TauCeti.Manifold.signedPower p (φ t) * φ' t) t :=
      (hasDerivAt_abs_rpow hp (φ t)).comp t (hderiv t ht)
    exact (h1.mul (hQ_deriv t ht)).congr_deriv (by dsimp only [F'])
  have hF'_int : IntervalIntegrable F' volume l r := by
    have hcoeff_cont : ContinuousOn (fun t ↦ p * TauCeti.Manifold.signedPower p (φ t) * Q t)
        (uIcc l r) := by
      rw [uIcc_of_le hlt.le]
      exact (continuousOn_const.mul
        ((TauCeti.Manifold.continuous_signedPower hp).comp_continuousOn hcont)).mul hQ_cont
    have hterm1 : IntervalIntegrable
        (fun t ↦ p * TauCeti.Manifold.signedPower p (φ t) * φ' t * Q t) volume l r := by
      have heq : (fun t ↦ p * TauCeti.Manifold.signedPower p (φ t) * φ' t * Q t) =
          fun t ↦ (p * TauCeti.Manifold.signedPower p (φ t) * Q t) * φ' t :=
        funext fun t ↦ by ring
      rw [heq]
      exact hint1.continuousOn_mul hcoeff_cont
    exact hterm1.add ((hφ_pow_cont.mul hQ'_cont).intervalIntegrable_of_Icc hlt.le)
  have hftc : ∫ t in l..r, F' t = F r - F l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hF_cont hF_deriv hF'_int
  have hpt : ∀ t ∈ Ioo l r, F' t ≤ |φ' t| ^ p - ((p - 1) * |α| ^ p) * |φ t| ^ p := fun t ht ↦ by
    have hwt : 0 < w t := hw_pos t (Ioo_subset_Icc_self ht)
    set A : ℝ := |φ' t|
    set R : ℝ := |φ t| * (|w' t| / w t)
    have hA : 0 ≤ A := abs_nonneg _
    have hR : 0 ≤ R := mul_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) hwt.le)
    have hw1 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
    have hw2 : 0 ≤ (p - 1) / p := div_nonneg hp1.le hp0.le
    have hwsum : 1 / p + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
    have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hA p) (Real.rpow_nonneg hR p) hwsum
    have hgeo : (A ^ p) ^ (1 / p) * (R ^ p) ^ ((p - 1) / p) = A * R ^ (p - 1) := by
      rw [← Real.rpow_mul hA, mul_one_div_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul hR, mul_div_cancel₀ _ hp0.ne']
    have harith : p * ((1 / p) * A ^ p + ((p - 1) / p) * R ^ p) =
        A ^ p + (p - 1) * R ^ p := by field_simp [hp0.ne']
    have hy_mul : p * (A * R ^ (p - 1)) ≤ A ^ p + (p - 1) * R ^ p := by
      rw [← hgeo, ← harith]
      exact mul_le_mul_of_nonneg_left hy hp0.le
    have hprod_le : p * TauCeti.Manifold.signedPower p (φ t) * φ' t * Q t ≤
        p * (A * R ^ (p - 1)) := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0, TauCeti.Manifold.abs_signedPower hp]
      have hQabs : |Q t| = (|w' t| / w t) ^ (p - 1) := by
        dsimp only [Q]
        rw [abs_div, TauCeti.Manifold.abs_signedPower hp,
          abs_of_pos (Real.rpow_pos_of_pos hwt _), Real.div_rpow (abs_nonneg _) hwt.le]
      rw [hQabs, show R ^ (p - 1) = |φ t| ^ (p - 1) * (|w' t| / w t) ^ (p - 1) from
        Real.mul_rpow (abs_nonneg _) (div_nonneg (abs_nonneg _) hwt.le)]
      dsimp only [A]; ring
    have hRp : R ^ p = |φ t| ^ p * (|w' t| / w t) ^ p :=
      Real.mul_rpow (abs_nonneg _) (div_nonneg (abs_nonneg _) hwt.le)
    have hQ'split : |φ t| ^ p * Q' t =
        -((p - 1) * |α| ^ p * |φ t| ^ p) - (p - 1) * R ^ p := by
      dsimp only [Q']; rw [hRp]; ring
    dsimp only [F']
    linarith
  have hrhs_int : IntervalIntegrable (fun t ↦ |φ' t| ^ p - ((p - 1) * |α| ^ p) * |φ t| ^ p)
      volume l r :=
    hintp.sub ((hφ_pow_cont.intervalIntegrable_of_Icc hlt.le).const_mul _)
  have hint_le' : F r - F l ≤
      (∫ t in l..r, |φ' t| ^ p) - ((p - 1) * |α| ^ p) * ∫ t in l..r, |φ t| ^ p := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hlt.le hF'_int hrhs_int hpt
    rw [hftc, intervalIntegral.integral_sub hintp
      ((hφ_pow_cont.intervalIntegrable_of_Icc hlt.le).const_mul _),
      intervalIntegral.integral_const_mul] at hm
    exact hm
  linarith

private lemma picone_boundary_abs_le {p δ w_val cos_val α φ_val K I : ℝ}
    (hp : 1 < p) (hδ : 0 < δ) (hw : 0 < w_val) (hK : 0 < K) (hα : α ≠ 0) (hI : 0 ≤ I)
    (hcos : |cos_val| ≤ 1) (hφ : |φ_val| ^ p ≤ δ ^ (p - 1) * I) (hsin : K * δ ≤ w_val) :
    |φ_val| ^ p * (|TauCeti.Manifold.signedPower p (α * cos_val)| / w_val ^ (p - 1)) ≤
      (|α| / K) ^ (p - 1) * I := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hKδ_pos : 0 < K * δ := mul_pos hK hδ
  have hnum : |TauCeti.Manifold.signedPower p (α * cos_val)| ≤ |α| ^ (p - 1) := by
    rw [TauCeti.Manifold.abs_signedPower hp, abs_mul]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_right (abs_nonneg _) hcos) hp1.le
  have hden : (K * δ) ^ (p - 1) ≤ w_val ^ (p - 1) :=
    Real.rpow_le_rpow hKδ_pos.le hsin hp1.le
  have hq : |TauCeti.Manifold.signedPower p (α * cos_val)| / w_val ^ (p - 1) ≤
      |α| ^ (p - 1) / (K * δ) ^ (p - 1) :=
    div_le_div₀ (Real.rpow_nonneg (abs_nonneg _) _) hnum (Real.rpow_pos_of_pos hKδ_pos _) hden
  calc |φ_val| ^ p * (|TauCeti.Manifold.signedPower p (α * cos_val)| / w_val ^ (p - 1))
      ≤ (δ ^ (p - 1) * I) * (|α| ^ (p - 1) / (K * δ) ^ (p - 1)) :=
        mul_le_mul hφ hq (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hw.le _))
          (mul_nonneg (Real.rpow_nonneg hδ.le _) hI)
    _ = (|α| / K) ^ (p - 1) * I := by
        rw [Real.mul_rpow hK.le hδ.le, Real.div_rpow (abs_nonneg _) hK.le]
        have hδp : δ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
        have hKp : K ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
        field_simp [hδp, hKp, hα]

/-- **Sharp 1D $p$-Poincaré inequality (right endpoint zero, integral form)**: for $1 < p$,
$a < b$, any continuous $\varphi$ on $[a, b]$ with $\varphi(b) = 0$, derivative $\varphi'$ on
$(a, b)$ satisfying $\varphi(b) - \varphi(t) = \int_t^b \varphi'(s)\,ds$ on $[a, b]$, and
$|\varphi'|^p$ integrable on $[a, b]$,
$$\left(\frac{\pi_p^{\mathrm{eig}}}{2(b - a)}\right)^p \int_a^b |\varphi(t)|^p\,dt
  \le \int_a^b |\varphi'(t)|^p\,dt.$$ -/
theorem poincare1D_half_right_zero_of_integral {p a b : ℝ} (hp : 1 < p) (hab : a < b)
    {φ φ' : ℝ → ℝ} (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hint : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume a b)
    (hftc : ∀ t ∈ Icc a b, φ b - φ t = ∫ s in t..b, φ' s) (hφb : φ b = 0) :
    (eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..b, |φ t| ^ p ≤
      ∫ t in a..b, |φ' t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hba : 0 < b - a := sub_pos.mpr hab
  have hT : 0 < Real.piP p := Real.piP_pos hp
  have hint1 : IntervalIntegrable φ' volume a b :=
    intervalIntegrable_of_hasDerivAt_rpow hp hab.le hderiv hint
  have hφp_int : IntervalIntegrable (fun t ↦ |φ t| ^ p) volume a b :=
    (hcont.abs.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hab.le
  set c : ℝ := Real.piP p / (2 * (b - a))
  have hc_pos : 0 < c := div_pos hT (mul_pos two_pos hba)
  set α : ℝ := -c
  set β : ℝ := c * b
  have hlam : (p - 1) * |α| ^ p = (eigenPiP p / (2 * (b - a))) ^ p := by
    rw [abs_neg, abs_of_pos hc_pos]
    exact (eigenPiP_div_rpow hp (mul_nonneg zero_le_two hba.le)).symm
  have hbound : ∀ r ∈ Ioo a b,
      (eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..r, |φ t| ^ p ≤
        (∫ t in a..r, |φ' t| ^ p) + (Real.piP p / 2) ^ (p - 1) * ∫ s in r..b, |φ' s| ^ p := by
    intro r hr
    have har : a ≤ r := hr.1.le
    have hrb : r ≤ b := hr.2.le
    have hIar : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hrb
    have hpos : ∀ t ∈ Icc a r, α * t + β ∈ Ioo 0 (Real.piP p) := fun t ht ↦ by
      have harg : α * t + β = c * (b - t) := by dsimp only [α, β]; ring
      rw [harg]
      constructor
      · exact mul_pos hc_pos (sub_pos.mpr (ht.2.trans_lt hr.2))
      · calc c * (b - t) ≤ c * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hc_pos.le
          _ = Real.piP p / 2 := by dsimp only [c]; field_simp [hba.ne']
          _ < Real.piP p := half_lt_self hT
    have hpic := picone1D_ineq_on_Icc hp har (neg_ne_zero.mpr hc_pos.ne') hpos
      (hcont.mono hIar) (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hr.2⟩)
      (hint1.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hab.le]; exact ⟨har, hrb⟩)))
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hab.le]; exact ⟨har, hrb⟩)))
    have hFa : α * a + β = Real.piP p / 2 := by
      dsimp only [α, β, c]; field_simp [hba.ne']; ring
    rw [hlam, hFa, Real.cosP_piP_div_two hp, mul_zero, TauCeti.Manifold.signedPower_zero,
      zero_div, mul_zero, zero_sub] at hpic
    have hFr_arg : α * r + β = c * (b - r) := by dsimp only [α, β]; ring
    have hFr_mem : c * (b - r) ∈ Icc 0 (Real.piP p / 2) := by
      constructor
      · exact mul_nonneg hc_pos.le (sub_nonneg.mpr hrb)
      · calc c * (b - r) ≤ c * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hr.1]) hc_pos.le
          _ = Real.piP p / 2 := by dsimp only [c]; field_simp [hba.ne']
    have hw_lower : (b - r) / (b - a) ≤ Real.sinP p (c * (b - r)) := by
      have hj := sinP_ge_div_piP_div_two hp hFr_mem
      rwa [show c * (b - r) / (Real.piP p / 2) = (b - r) / (b - a) by
        dsimp only [c]; field_simp [hba.ne', hT.ne']] at hj
    have hw_pos : 0 < Real.sinP p (α * r + β) := by
      rw [hFr_arg]; exact lt_of_lt_of_le (div_pos (sub_pos.mpr hr.2) hba) hw_lower
    have hint_rb_nn : 0 ≤ ∫ s in r..b, |φ' s| ^ p :=
      intervalIntegral.integral_nonneg hrb fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hholder : |φ r| ^ p ≤ (b - r) ^ (p - 1) * ∫ s in r..b, |φ' s| ^ p := by
      have hφr_eq : |φ r| = |∫ s in r..b, φ' s| := by
        have := hftc r (Ioo_subset_Icc_self hr)
        rw [hφb, zero_sub] at this
        rw [← abs_neg (φ r), this]
      have hφr_le : |φ r| ≤ ∫ s in r..b, |φ' s| :=
        hφr_eq.symm ▸ intervalIntegral.abs_integral_le_integral_abs hrb
      have hsub : uIcc r b ⊆ uIcc a b :=
        uIcc_subset_uIcc (by rw [uIcc_of_le hab.le]; exact ⟨har, hrb⟩) right_mem_uIcc
      exact (Real.rpow_le_rpow (abs_nonneg _) hφr_le hp0.le).trans
        (holder_intervalIntegral_abs_le hp hrb (hint1.mono_set hsub) (hint.mono_set hsub))
    have hbd := picone_boundary_abs_le hp (sub_pos.mpr hr.2) hw_pos (inv_pos.mpr hba)
      (neg_ne_zero.mpr hc_pos.ne') hint_rb_nn (Real.abs_cosP_le_one hp (α * r + β)) hholder
      (by rwa [inv_mul_eq_div, hFr_arg])
    have hratio : |α| / (b - a)⁻¹ = Real.piP p / 2 := by
      dsimp only [α, c]; rw [abs_neg, abs_of_pos (div_pos hT (mul_pos two_pos hba))];
      field_simp [hba.ne']
    rw [hratio] at hbd
    have hFr_abs : -(|φ r| ^ p * (TauCeti.Manifold.signedPower p (α * Real.cosP p (α * r + β)) /
          (Real.sinP p (α * r + β)) ^ (p - 1))) ≤
        (Real.piP p / 2) ^ (p - 1) * ∫ s in r..b, |φ' s| ^ p := by
      refine (neg_le_abs _).trans ?_
      rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hw_pos _)]
    linarith
  have hev : ∀ᶠ r in 𝓝[<] b,
      (eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..r, |φ t| ^ p ≤
        (∫ t in a..r, |φ' t| ^ p) + (Real.piP p / 2) ^ (p - 1) * ∫ s in r..b, |φ' s| ^ p :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) hbound
  have hle_Icc : 𝓝[<] b ≤ 𝓝[Icc a b] b :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self)
  have hc1 : ContinuousOn (fun r ↦ ∫ t in a..r, |φ t| ^ p) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hφp_int left_mem_uIcc
  have hc2 : ContinuousOn (fun r ↦ ∫ t in a..r, |φ' t| ^ p) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hc3 : ContinuousOn (fun r ↦ ∫ s in r..b, |φ' s| ^ p) (Icc a b) := by
    have hsplit : ∀ r ∈ Icc a b,
        ∫ s in r..b, |φ' s| ^ p = (∫ s in a..b, |φ' s| ^ p) - ∫ s in a..r, |φ' s| ^ p := by
      intro r hr
      have h1 := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hab.le]; exact hr))
      have h2 := hint.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hab.le]; exact hr) right_mem_uIcc)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    exact (continuousOn_const.sub hc2).congr hsplit
  have ht1 : Tendsto (fun r ↦ (eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..r, |φ t| ^ p)
      (𝓝[<] b) (𝓝 ((eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..b, |φ t| ^ p)) :=
    ((hc1.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.mono_left hle_Icc).const_mul _
  have ht2 : Tendsto
      (fun r ↦ (∫ t in a..r, |φ' t| ^ p) + (Real.piP p / 2) ^ (p - 1) * ∫ s in r..b, |φ' s| ^ p)
      (𝓝[<] b) (𝓝 (∫ t in a..b, |φ' t| ^ p)) := by
    have ht2a := (hc2.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.mono_left hle_Icc
    have ht2b := (hc3.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.mono_left hle_Icc
    simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using
      ht2a.add (ht2b.const_mul ((Real.piP p / 2) ^ (p - 1)))
  exact le_of_tendsto_of_tendsto ht1 ht2 hev

/-- **Sharp 1D $p$-Poincaré inequality (left endpoint zero, integral form)**: for $1 < p$,
$a < b$, any continuous $\varphi$ on $[a, b]$ with $\varphi(a) = 0$, derivative $\varphi'$ on
$(a, b)$ satisfying $\varphi(t) - \varphi(a) = \int_a^t \varphi'(s)\,ds$ on $[a, b]$, and
$|\varphi'|^p$ integrable on $[a, b]$,
$$\left(\frac{\pi_p^{\mathrm{eig}}}{2(b - a)}\right)^p \int_a^b |\varphi(t)|^p\,dt
  \le \int_a^b |\varphi'(t)|^p\,dt.$$ -/
theorem poincare1D_half_left_zero_of_integral {p a b : ℝ} (hp : 1 < p) (hab : a < b)
    {φ φ' : ℝ → ℝ} (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hint : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume a b)
    (hftc : ∀ t ∈ Icc a b, φ t - φ a = ∫ s in a..t, φ' s) (hφa : φ a = 0) :
    (eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..b, |φ t| ^ p ≤
      ∫ t in a..b, |φ' t| ^ p := by
  let ψ : ℝ → ℝ := fun t ↦ φ (a + b - t)
  let ψ' : ℝ → ℝ := fun t ↦ -φ' (a + b - t)
  have hmaps : MapsTo (fun t ↦ a + b - t) (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcont_ψ : ContinuousOn ψ (Icc a b) := hcont.comp (by fun_prop) hmaps
  have hderiv_ψ : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t :=
      (hasDerivAt_id t).const_sub (a + b)
    exact ((hderiv (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t hlin).congr_deriv
      (by dsimp only [ψ']; ring)
  have hint_ψ : IntervalIntegrable (fun t ↦ |ψ' t| ^ p) volume a b := by
    have heq : (fun t ↦ |ψ' t| ^ p) = fun t ↦ |φ' (a + b - t)| ^ p :=
      funext fun t ↦ by dsimp only [ψ']; rw [abs_neg]
    rw [heq]
    have hcomp := hint.comp_sub_left (a + b)
    simpa only [show a + b - b = a by ring, show a + b - a = b by ring] using hcomp.symm
  have hftc_ψ : ∀ t ∈ Icc a b, ψ b - ψ t = ∫ s in t..b, ψ' s := fun t ht ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left φ' (a + b) (a := t) (b := b)
    rw [show a + b - b = a by ring] at hcomp
    dsimp only [ψ, ψ']
    rw [show a + b - b = a by ring, intervalIntegral.integral_neg, hcomp,
      ← hftc (a + b - t) (hmaps ht)]
    ring
  have hψb : ψ b = 0 := by dsimp only [ψ]; rw [show a + b - b = a by ring, hφa]
  have hmain := poincare1D_half_right_zero_of_integral hp hab hcont_ψ hderiv_ψ hint_ψ hftc_ψ hψb
  have hval_eq : ∫ t in a..b, |ψ t| ^ p = ∫ t in a..b, |φ t| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ |φ t| ^ p) (a + b) (a := a)
      (b := b)
    simpa only [show a + b - b = a by ring, show a + b - a = b by ring] using hcomp
  have hgrad_eq : ∫ t in a..b, |ψ' t| ^ p = ∫ t in a..b, |φ' t| ^ p := by
    have heq : (fun t ↦ |ψ' t| ^ p) = fun t ↦ |φ' (a + b - t)| ^ p :=
      funext fun t ↦ by dsimp only [ψ']; rw [abs_neg]
    rw [heq]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ |φ' t| ^ p) (a + b) (a := a)
      (b := b)
    simpa only [show a + b - b = a by ring, show a + b - a = b by ring] using hcomp
  rwa [hval_eq, hgrad_eq] at hmain

/-- **Sharp 1D $p$-Poincaré inequality (both endpoints zero, integral form)**: for $1 < p$,
$a < b$, any continuous $\varphi$ on $[a, b]$ with $\varphi(a) = \varphi(b) = 0$, derivative
$\varphi'$ on $(a, b)$ satisfying $\varphi(t) - \varphi(a) = \int_a^t \varphi'(s)\,ds$ on
$[a, b]$, and $|\varphi'|^p$ integrable on $[a, b]$,
$$\left(\frac{\pi_p^{\mathrm{eig}}}{b - a}\right)^p \int_a^b |\varphi(t)|^p\,dt
  \le \int_a^b |\varphi'(t)|^p\,dt.$$ -/
theorem poincare1D_full_of_integral {p a b : ℝ} (hp : 1 < p) (hab : a < b)
    {φ φ' : ℝ → ℝ} (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hint : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume a b)
    (hftc : ∀ t ∈ Icc a b, φ t - φ a = ∫ s in a..t, φ' s) (hφa : φ a = 0) (hφb : φ b = 0) :
    (eigenPiP p / (b - a)) ^ p * ∫ t in a..b, |φ t| ^ p ≤ ∫ t in a..b, |φ' t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hba : 0 < b - a := sub_pos.mpr hab
  have hT : 0 < Real.piP p := Real.piP_pos hp
  have hint1 : IntervalIntegrable φ' volume a b :=
    intervalIntegrable_of_hasDerivAt_rpow hp hab.le hderiv hint
  have hφp_int : IntervalIntegrable (fun t ↦ |φ t| ^ p) volume a b :=
    (hcont.abs.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hab.le
  have hftc_right : ∀ t ∈ Icc a b, φ b - φ t = ∫ s in t..b, φ' s := fun t ht ↦ by
    have h1 := hint1.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hab.le]; exact ht))
    have h2 := hint1.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab.le]; exact ht)
      right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [← hftc t ht, ← hftc b (right_mem_Icc.mpr hab.le)] at hadd
    linarith
  set c : ℝ := Real.piP p / (b - a)
  have hc_pos : 0 < c := div_pos hT hba
  set α : ℝ := c
  set β : ℝ := -c * a
  have hlam : (p - 1) * |α| ^ p = (eigenPiP p / (b - a)) ^ p := by
    rw [abs_of_pos hc_pos]
    exact (eigenPiP_div_rpow hp hba.le).symm
  have hbound : ∀ δ ∈ Ioo 0 ((b - a) / 2),
      (eigenPiP p / (b - a)) ^ p * ∫ t in (a + δ)..(b - δ), |φ t| ^ p ≤
        (∫ t in (a + δ)..(b - δ), |φ' t| ^ p) +
          (Real.piP p / 2) ^ (p - 1) * (∫ s in a..(a + δ), |φ' s| ^ p) +
          (Real.piP p / 2) ^ (p - 1) * (∫ s in (b - δ)..b, |φ' s| ^ p) := by
    intro δ hδ
    set l : ℝ := a + δ
    set r : ℝ := b - δ
    have hal : a ≤ l := by dsimp only [l]; linarith [hδ.1]
    have hlr : l ≤ r := by dsimp only [l, r]; linarith [hδ.2]
    have hrb : r ≤ b := by dsimp only [r]; linarith [hδ.1]
    have hIlr : Icc l r ⊆ Icc a b := Icc_subset_Icc hal hrb
    have hpos : ∀ t ∈ Icc l r, α * t + β ∈ Ioo 0 (Real.piP p) := fun t ht ↦ by
      have harg : α * t + β = c * (t - a) := by dsimp only [α, β]; ring
      rw [harg]
      constructor
      · exact mul_pos hc_pos (by dsimp only [l] at ht; linarith [ht.1, hδ.1])
      · have hta : t - a < b - a := by dsimp only [r] at ht; linarith [ht.2, hδ.1]
        calc c * (t - a) < c * (b - a) := mul_lt_mul_of_pos_left hta hc_pos
          _ = Real.piP p := by dsimp only [c]; field_simp [hba.ne']
    have hsub_lr : uIcc l r ⊆ uIcc a b := by
      rw [uIcc_of_le hlr, uIcc_of_le hab.le]; exact hIlr
    have hpic := picone1D_ineq_on_Icc hp hlr hc_pos.ne' hpos (hcont.mono hIlr)
      (fun t ht ↦ hderiv t ⟨by dsimp only [l] at ht; linarith [ht.1, hδ.1],
        by dsimp only [r] at ht; linarith [ht.2, hδ.1]⟩)
      (hint1.mono_set hsub_lr) (hint.mono_set hsub_lr)
    rw [hlam] at hpic
    have hFl_arg : α * l + β = c * δ := by dsimp only [α, β, l]; ring
    have hFr_arg : α * r + β = Real.piP p - c * δ := by
      dsimp only [α, β, r, c]; field_simp [hba.ne']; ring
    have hcδ_mem : c * δ ∈ Icc 0 (Real.piP p / 2) := by
      constructor
      · exact mul_nonneg hc_pos.le hδ.1.le
      · calc c * δ ≤ c * ((b - a) / 2) := mul_le_mul_of_nonneg_left hδ.2.le hc_pos.le
          _ = Real.piP p / 2 := by dsimp only [c]; field_simp [hba.ne']
    have hw_lower : 2 * δ / (b - a) ≤ Real.sinP p (c * δ) := by
      have hj := sinP_ge_div_piP_div_two hp hcδ_mem
      rwa [show c * δ / (Real.piP p / 2) = 2 * δ / (b - a) by
        dsimp only [c]; field_simp [hba.ne', hT.ne']] at hj
    have hsin_l : 2 / (b - a) * δ ≤ Real.sinP p (α * l + β) := by
      rw [hFl_arg, div_mul_eq_mul_div]; exact hw_lower
    have hsin_r : 2 / (b - a) * δ ≤ Real.sinP p (α * r + β) := by
      rw [hFr_arg, Real.sinP_piP_sub hp, div_mul_eq_mul_div]; exact hw_lower
    have hK : 0 < 2 / (b - a) := div_pos two_pos hba
    have hsin_l_pos : 0 < Real.sinP p (α * l + β) := lt_of_lt_of_le (mul_pos hK hδ.1) hsin_l
    have hsin_r_pos : 0 < Real.sinP p (α * r + β) := lt_of_lt_of_le (mul_pos hK hδ.1) hsin_r
    have hint_al_nn : 0 ≤ ∫ s in a..l, |φ' s| ^ p :=
      intervalIntegral.integral_nonneg hal fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hint_rb_nn : 0 ≤ ∫ s in r..b, |φ' s| ^ p :=
      intervalIntegral.integral_nonneg hrb fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hholder_l : |φ l| ^ p ≤ δ ^ (p - 1) * ∫ s in a..l, |φ' s| ^ p := by
      have hφl_eq : |φ l| = |∫ s in a..l, φ' s| := by
        have := hftc l (hIlr (left_mem_Icc.mpr hlr)); rw [hφa, sub_zero] at this; rw [this]
      have hφl_le : |φ l| ≤ ∫ s in a..l, |φ' s| :=
        hφl_eq.symm ▸ intervalIntegral.abs_integral_le_integral_abs hal
      have hsub_al : uIcc a l ⊆ uIcc a b :=
        uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab.le]; exact ⟨hal, hlr.trans hrb⟩)
      have hh := holder_intervalIntegral_abs_le hp hal (hint1.mono_set hsub_al)
        (hint.mono_set hsub_al)
      rw [show l - a = δ by dsimp only [l]; ring] at hh
      exact (Real.rpow_le_rpow (abs_nonneg _) hφl_le hp0.le).trans hh
    have hholder_r : |φ r| ^ p ≤ δ ^ (p - 1) * ∫ s in r..b, |φ' s| ^ p := by
      have hφr_eq : |φ r| = |∫ s in r..b, φ' s| := by
        have := hftc_right r (hIlr (right_mem_Icc.mpr hlr))
        rw [hφb, zero_sub] at this; rw [← abs_neg (φ r), this]
      have hφr_le : |φ r| ≤ ∫ s in r..b, |φ' s| :=
        hφr_eq.symm ▸ intervalIntegral.abs_integral_le_integral_abs hrb
      have hsub_rb : uIcc r b ⊆ uIcc a b :=
        uIcc_subset_uIcc (by rw [uIcc_of_le hab.le]; exact ⟨hal.trans hlr, hrb⟩) right_mem_uIcc
      have hh := holder_intervalIntegral_abs_le hp hrb (hint1.mono_set hsub_rb)
        (hint.mono_set hsub_rb)
      rw [show b - r = δ by dsimp only [r]; ring] at hh
      exact (Real.rpow_le_rpow (abs_nonneg _) hφr_le hp0.le).trans hh
    have hratio : |α| / (2 / (b - a)) = Real.piP p / 2 := by
      dsimp only [α, c]; rw [abs_of_pos (div_pos hT hba)]; field_simp [hba.ne']
    have hbd_l := picone_boundary_abs_le hp hδ.1 hsin_l_pos hK hc_pos.ne' hint_al_nn
      (Real.abs_cosP_le_one hp (α * l + β)) hholder_l hsin_l
    have hbd_r := picone_boundary_abs_le hp hδ.1 hsin_r_pos hK hc_pos.ne' hint_rb_nn
      (Real.abs_cosP_le_one hp (α * r + β)) hholder_r hsin_r
    rw [hratio] at hbd_l hbd_r
    have hFl_abs : |φ l| ^ p * (TauCeti.Manifold.signedPower p (α * Real.cosP p (α * l + β)) /
          (Real.sinP p (α * l + β)) ^ (p - 1)) ≤
        (Real.piP p / 2) ^ (p - 1) * ∫ s in a..l, |φ' s| ^ p := by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hsin_l_pos _)]
    have hFr_abs : -(|φ r| ^ p * (TauCeti.Manifold.signedPower p (α * Real.cosP p (α * r + β)) /
          (Real.sinP p (α * r + β)) ^ (p - 1))) ≤
        (Real.piP p / 2) ^ (p - 1) * ∫ s in r..b, |φ' s| ^ p := by
      refine (neg_le_abs _).trans ?_
      rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hsin_r_pos _)]
    linarith
  have hmem_nhds : Ioo 0 ((b - a) / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (half_pos hba)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (eigenPiP p / (b - a)) ^ p * ∫ t in (a + δ)..(b - δ), |φ t| ^ p ≤
        (∫ t in (a + δ)..(b - δ), |φ' t| ^ p) +
          (Real.piP p / 2) ^ (p - 1) * (∫ s in a..(a + δ), |φ' s| ^ p) +
          (Real.piP p / 2) ^ (p - 1) * (∫ s in (b - δ)..b, |φ' s| ^ p) :=
    Filter.eventually_of_mem hmem_nhds hbound
  have hc1 : ContinuousOn (fun x ↦ ∫ t in a..x, |φ t| ^ p) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hφp_int left_mem_uIcc
  have hc2 : ContinuousOn (fun x ↦ ∫ t in a..x, |φ' t| ^ p) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hc3 : ContinuousOn (fun x ↦ ∫ s in x..b, |φ' s| ^ p) (Icc a b) := by
    have hsplit : ∀ x ∈ Icc a b,
        ∫ s in x..b, |φ' s| ^ p = (∫ s in a..b, |φ' s| ^ p) - ∫ s in a..x, |φ' s| ^ p := by
      intro x hx
      have h1 := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hab.le]; exact hx))
      have h2 := hint.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hab.le]; exact hx) right_mem_uIcc)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    exact (continuousOn_const.sub hc2).congr hsplit
  have ht_left : Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] 0) (𝓝[Icc a b] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun δ : ℝ ↦ a + δ) 0 := by fun_prop
      simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact Filter.eventually_of_mem hmem_nhds fun δ hδ ↦ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have ht_right : Tendsto (fun δ : ℝ ↦ b - δ) (𝓝[>] 0) (𝓝[Icc a b] b) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun δ : ℝ ↦ b - δ) 0 := by fun_prop
      simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact Filter.eventually_of_mem hmem_nhds fun δ hδ ↦ ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have heq_sub_φ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∫ t in (a + δ)..(b - δ), |φ t| ^ p =
        (∫ t in a..(b - δ), |φ t| ^ p) - ∫ t in a..(a + δ), |φ t| ^ p :=
    Filter.eventually_of_mem hmem_nhds fun δ hδ ↦ by
      have hsub1 : uIcc a (b - δ) ⊆ uIcc a b := by
        rw [uIcc_of_le (by linarith [hδ.2] : a ≤ b - δ), uIcc_of_le hab.le]
        exact Icc_subset_Icc_right (by linarith [hδ.1])
      have hsub2 : uIcc a (a + δ) ⊆ uIcc a b := by
        rw [uIcc_of_le (by linarith [hδ.1] : a ≤ a + δ), uIcc_of_le hab.le]
        exact Icc_subset_Icc_right (by linarith [hδ.2])
      exact (intervalIntegral.integral_interval_sub_left
        (hφp_int.mono_set hsub1) (hφp_int.mono_set hsub2)).symm
  have heq_sub_φ' : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∫ t in (a + δ)..(b - δ), |φ' t| ^ p =
        (∫ t in a..(b - δ), |φ' t| ^ p) - ∫ t in a..(a + δ), |φ' t| ^ p :=
    Filter.eventually_of_mem hmem_nhds fun δ hδ ↦ by
      have hsub1 : uIcc a (b - δ) ⊆ uIcc a b := by
        rw [uIcc_of_le (by linarith [hδ.2] : a ≤ b - δ), uIcc_of_le hab.le]
        exact Icc_subset_Icc_right (by linarith [hδ.1])
      have hsub2 : uIcc a (a + δ) ⊆ uIcc a b := by
        rw [uIcc_of_le (by linarith [hδ.1] : a ≤ a + δ), uIcc_of_le hab.le]
        exact Icc_subset_Icc_right (by linarith [hδ.2])
      exact (intervalIntegral.integral_interval_sub_left
        (hint.mono_set hsub1) (hint.mono_set hsub2)).symm
  have ht1 : Tendsto (fun δ ↦ (eigenPiP p / (b - a)) ^ p * ∫ t in (a + δ)..(b - δ), |φ t| ^ p)
      (𝓝[>] 0) (𝓝 ((eigenPiP p / (b - a)) ^ p * ∫ t in a..b, |φ t| ^ p)) := by
    have hbase : Tendsto (fun δ ↦ (∫ t in a..(b - δ), |φ t| ^ p) - ∫ t in a..(a + δ), |φ t| ^ p)
        (𝓝[>] 0) (𝓝 (∫ t in a..b, |φ t| ^ p)) := by
      have ha := (hc1.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.comp ht_right
      have hb := (hc1.continuousWithinAt (left_mem_Icc.mpr hab.le)).tendsto.comp ht_left
      simpa only [Function.comp_apply, intervalIntegral.integral_same, sub_zero] using ha.sub hb
    exact (hbase.congr' (heq_sub_φ.mono fun _ h ↦ h.symm)).const_mul _
  have ht2 : Tendsto
      (fun δ ↦ (∫ t in (a + δ)..(b - δ), |φ' t| ^ p) +
        (Real.piP p / 2) ^ (p - 1) * (∫ s in a..(a + δ), |φ' s| ^ p) +
        (Real.piP p / 2) ^ (p - 1) * (∫ s in (b - δ)..b, |φ' s| ^ p))
      (𝓝[>] 0) (𝓝 (∫ t in a..b, |φ' t| ^ p)) := by
    have hbase : Tendsto (fun δ ↦ (∫ t in a..(b - δ), |φ' t| ^ p) - ∫ t in a..(a + δ), |φ' t| ^ p)
        (𝓝[>] 0) (𝓝 (∫ t in a..b, |φ' t| ^ p)) := by
      have ha := (hc2.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.comp ht_right
      have hb := (hc2.continuousWithinAt (left_mem_Icc.mpr hab.le)).tendsto.comp ht_left
      simpa only [Function.comp_apply, intervalIntegral.integral_same, sub_zero] using ha.sub hb
    have hterm1 : Tendsto (fun δ ↦ ∫ t in (a + δ)..(b - δ), |φ' t| ^ p)
        (𝓝[>] 0) (𝓝 (∫ t in a..b, |φ' t| ^ p)) :=
      hbase.congr' (heq_sub_φ'.mono fun _ h ↦ h.symm)
    have hterm2 : Tendsto (fun δ ↦ (Real.piP p / 2) ^ (p - 1) * (∫ s in a..(a + δ), |φ' s| ^ p))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hc2.continuousWithinAt (left_mem_Icc.mpr hab.le)).tendsto.comp ht_left
      simpa only [Function.comp_apply, intervalIntegral.integral_same, mul_zero] using
        h0.const_mul _
    have hterm3 : Tendsto (fun δ ↦ (Real.piP p / 2) ^ (p - 1) * (∫ s in (b - δ)..b, |φ' s| ^ p))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hc3.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.comp ht_right
      simpa only [Function.comp_apply, intervalIntegral.integral_same, mul_zero] using
        h0.const_mul _
    simpa only [add_zero] using (hterm1.add hterm2).add hterm3
  exact le_of_tendsto_of_tendsto ht1 ht2 hev

/-- **Sharp 1D $p$-Poincaré inequality (right endpoint zero, $C^1$/`HasDerivAt` form)**: for
$1 < p$, $a < b$, and any $\varphi$ differentiable on $[a, b]$ with continuous derivative $\varphi'$
on $[a, b]$ and $\varphi(b) = 0$,
$$\left(\frac{\pi_p^{\mathrm{eig}}}{2(b - a)}\right)^p \int_a^b |\varphi(t)|^p\,dt
  \le \int_a^b |\varphi'(t)|^p\,dt.$$ -/
theorem poincare1D_half_right_zero {p a b : ℝ} (hp : 1 < p) (hab : a < b) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hcont' : ContinuousOn φ' (Icc a b))
    (hφb : φ b = 0) :
    (eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..b, |φ t| ^ p ≤ ∫ t in a..b, |φ' t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : ContinuousOn φ (Icc a b) := HasDerivAt.continuousOn hderiv
  have hint : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume a b :=
    (hcont'.abs.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hab.le
  have hftc : ∀ t ∈ Icc a b, φ b - φ t = ∫ s in t..b, φ' s := fun t ht ↦ by
    have hsub : uIcc t b ⊆ Icc a b := by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hderiv s (hsub hs))
      ((hcont'.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)).symm
  exact poincare1D_half_right_zero_of_integral hp hab hcont
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht)) hint hftc hφb

/-- **Sharp 1D $p$-Poincaré inequality (left endpoint zero, $C^1$/`HasDerivAt` form)**: for
$1 < p$, $a < b$, and any $\varphi$ differentiable on $[a, b]$ with continuous derivative $\varphi'$
on $[a, b]$ and $\varphi(a) = 0$,
$$\left(\frac{\pi_p^{\mathrm{eig}}}{2(b - a)}\right)^p \int_a^b |\varphi(t)|^p\,dt
  \le \int_a^b |\varphi'(t)|^p\,dt.$$ -/
theorem poincare1D_half_left_zero {p a b : ℝ} (hp : 1 < p) (hab : a < b) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hcont' : ContinuousOn φ' (Icc a b))
    (hφa : φ a = 0) :
    (eigenPiP p / (2 * (b - a))) ^ p * ∫ t in a..b, |φ t| ^ p ≤ ∫ t in a..b, |φ' t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : ContinuousOn φ (Icc a b) := HasDerivAt.continuousOn hderiv
  have hint : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume a b :=
    (hcont'.abs.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hab.le
  have hftc : ∀ t ∈ Icc a b, φ t - φ a = ∫ s in a..t, φ' s := fun t ht ↦ by
    have hsub : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hderiv s (hsub hs))
      ((hcont'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm
  exact poincare1D_half_left_zero_of_integral hp hab hcont
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht)) hint hftc hφa

/-- **Sharp 1D $p$-Poincaré inequality (both endpoints zero, $C^1$/`HasDerivAt` form)**: for
$1 < p$, $a < b$, and any $\varphi$ differentiable on $[a, b]$ with continuous derivative $\varphi'$
on $[a, b]$ and $\varphi(a) = \varphi(b) = 0$,
$$\left(\frac{\pi_p^{\mathrm{eig}}}{b - a}\right)^p \int_a^b |\varphi(t)|^p\,dt
  \le \int_a^b |\varphi'(t)|^p\,dt.$$ -/
theorem poincare1D_full {p a b : ℝ} (hp : 1 < p) (hab : a < b) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hcont' : ContinuousOn φ' (Icc a b))
    (hφa : φ a = 0) (hφb : φ b = 0) :
    (eigenPiP p / (b - a)) ^ p * ∫ t in a..b, |φ t| ^ p ≤ ∫ t in a..b, |φ' t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : ContinuousOn φ (Icc a b) := HasDerivAt.continuousOn hderiv
  have hint : IntervalIntegrable (fun t ↦ |φ' t| ^ p) volume a b :=
    (hcont'.abs.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hab.le
  have hftc : ∀ t ∈ Icc a b, φ t - φ a = ∫ s in a..t, φ' s := fun t ht ↦ by
    have hsub : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hderiv s (hsub hs))
      ((hcont'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm
  exact poincare1D_full_of_integral hp hab hcont
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht)) hint hftc hφa hφb

/-- Global $C^1$ specialization of `poincare1D_full` using `deriv φ`. -/
theorem poincare1D_full_of_contDiff {p a b : ℝ} (hp : 1 < p) (hab : a < b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    (eigenPiP p / (b - a)) ^ p * ∫ t in a..b, |φ t| ^ p ≤ ∫ t in a..b, |deriv φ t| ^ p :=
  poincare1D_full hp hab (fun t _ ↦ (hφ.differentiable one_ne_zero t).hasDerivAt)
    (hφ.continuous_deriv le_rfl).continuousOn hφa hφb

end PiconeAndPoincare1D

end PLaplacian

end
