/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Radial Screened-Helmholtz PDEs and Exponential-Bessel Laplace Transforms

This module develops radial screened-Helmholtz differential identities for the 2D cylindrical
kernel `K_0(m r)` and 3D spherical Yukawa kernel `exp (-m r) / r`, together with closed-form
evaluations of the exponential-Macdonald Laplace transform `∫ u in Ioi 0, exp (-a u) K_0(B u) du`
across all three parameter regimes `B < a`, `a < B`, and `B = a`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PDE.radialBesselKZero_solves_helmholtz`: 2D cylindrical screened-Helmholtz radial equation
  `f''(r) + (1 / r) * f'(r) - m ^ 2 * f(r) = 0` for `f(r) = K_0(m r)`.
* `PDE.sphericalYukawa_solves_helmholtz`: 3D spherical Yukawa screened-Helmholtz radial equation
  `g''(r) + (2 / r) * g'(r) - m ^ 2 * g(r) = 0` for `g(r) = exp (-m r) / r`.
* `PDE.integral_Ioi_exp_neg_mul_besselK_zero_of_gt`,
  `PDE.integral_Ioi_exp_neg_mul_besselK_zero_of_lt`,
  `PDE.integral_Ioi_exp_neg_mul_besselK_zero_eq`: Laplace transform of `K_0(B u)` on `(0, ∞)`
  in all three regimes `B < a`, `a < B`, and `B = a`.

## References

* J. V. Beck, K. D. Cole, A. Haji-Sheikh, and B. Litkouhi, *Heat Conduction Using Green's
  Functions*, Taylor & Francis, 1992, `doi:10.1201/9780429258367`.
* L. J. Gray, T. Kaplan, J. D. Richardson, and G. H. Paulino, *Green's Functions and Boundary
  Integral Analysis for Exponentially Graded Materials: Heat Conduction*, J. Appl. Mech. **70**
  (2003), 543–549, `doi:10.1115/1.1485753`.

## Tags

Helmholtz equation, Yukawa potential, modified Bessel function, Laplace transform
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PDE

/-! ### 2D/3D Radial Screened-Helmholtz PDEs -/

/-- **2D cylindrical screened-Helmholtz radial equation**: for `0 < m` and `0 < r`,
`f(r) = K_0(m * r)` satisfies `f''(r) + (1 / r) * f'(r) - m ^ 2 * f(r) = 0`. -/
theorem radialBesselKZero_solves_helmholtz {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    deriv (deriv (fun ξ ↦ Real.besselK 0 (m * ξ))) r +
      (1 / r) * deriv (fun ξ ↦ Real.besselK 0 (m * ξ)) r -
      m ^ 2 * Real.besselK 0 (m * r) = 0 := by
  have hd1 : ∀ {ξ : ℝ}, 0 < ξ →
      HasDerivAt (fun u ↦ Real.besselK 0 (m * u)) (m * deriv (Real.besselK 0) (m * ξ)) ξ := by
    intro ξ hξ
    have hK : HasDerivAt (Real.besselK 0) (deriv (Real.besselK 0) (m * ξ)) (m * ξ) :=
      (Real.hasDerivAt_besselK 0 (mul_pos hm hξ)).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ ↦ m * u) m ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul m
    exact (hK.comp ξ hlin).congr_deriv (mul_comm _ _)
  have hderiv1 : deriv (fun ξ ↦ Real.besselK 0 (m * ξ)) r = m * deriv (Real.besselK 0) (m * r) :=
    (hd1 hr).deriv
  have hev : deriv (fun ξ ↦ Real.besselK 0 (m * ξ)) =ᶠ[𝓝 r]
      fun ξ ↦ m * deriv (Real.besselK 0) (m * ξ) := by
    filter_upwards [eventually_gt_nhds hr] with ξ hξ using (hd1 hξ).deriv
  have hdK_eq : deriv (Real.besselK 0) =ᶠ[𝓝 (m * r)] fun x ↦ -Real.besselK 1 x := by
    filter_upwards [eventually_gt_nhds (mul_pos hm hr)] with x hx
    rw [Real.deriv_besselK 0 hx]
    simp only [zero_div, zero_mul, zero_sub, zero_add]
  have hdK_diff : DifferentiableAt ℝ (deriv (Real.besselK 0)) (m * r) :=
    (Real.hasDerivAt_besselK 1 (mul_pos hm hr)).differentiableAt.neg.congr_of_eventuallyEq hdK_eq
  have hlin_r : HasDerivAt (fun u : ℝ ↦ m * u) m r := by
    simpa using (hasDerivAt_id' r).const_mul m
  have hd2 : HasDerivAt (fun ξ ↦ m * deriv (Real.besselK 0) (m * ξ))
      (m ^ 2 * deriv (deriv (Real.besselK 0)) (m * r)) r :=
    ((hdK_diff.hasDerivAt.comp r hlin_r).const_mul m).congr_deriv (by ring)
  have hderiv2 : deriv (deriv (fun ξ ↦ Real.besselK 0 (m * ξ))) r =
      m ^ 2 * deriv (deriv (Real.besselK 0)) (m * r) := by
    rw [hev.deriv_eq, hd2.deriv]
  rw [hderiv1, hderiv2]
  have hode := Real.sq_mul_deriv_deriv_besselK_sub 0 (mul_pos hm hr)
  rw [zero_pow two_ne_zero, add_zero] at hode
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [mul_zero]
  calc r ^ 2 * (m ^ 2 * deriv (deriv (Real.besselK 0)) (m * r) +
          1 / r * (m * deriv (Real.besselK 0) (m * r)) - m ^ 2 * Real.besselK 0 (m * r))
      = (m * r) ^ 2 * deriv (deriv (Real.besselK 0)) (m * r) +
          (m * r) * deriv (Real.besselK 0) (m * r) -
          (m * r) ^ 2 * Real.besselK 0 (m * r) := by
        field_simp [hr.ne']
    _ = 0 := hode

/-- **3D spherical screened-Helmholtz (Yukawa) radial equation**: for `0 < r`,
`g(r) = exp (-m * r) / r` satisfies `g''(r) + (2 / r) * g'(r) - m ^ 2 * g(r) = 0`. -/
theorem sphericalYukawa_solves_helmholtz (m : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun ξ ↦ Real.exp (-m * ξ) / ξ)) r +
      (2 / r) * deriv (fun ξ ↦ Real.exp (-m * ξ) / ξ) r -
      m ^ 2 * (Real.exp (-m * r) / r) = 0 := by
  have hexp_at : ∀ ξ : ℝ,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-m * u)) (-m * Real.exp (-m * ξ)) ξ := fun ξ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id' ξ).const_mul (-m)).exp
  have hd1 : ∀ {ξ : ℝ}, 0 < ξ →
      HasDerivAt (fun u ↦ Real.exp (-m * u) / u)
        (((-m * ξ - 1) / ξ ^ 2) * Real.exp (-m * ξ)) ξ := by
    intro ξ hξ
    refine ((hexp_at ξ).div (hasDerivAt_id' ξ) hξ.ne').congr_deriv ?_
    field_simp [hξ.ne']
  have hderiv1 : deriv (fun ξ ↦ Real.exp (-m * ξ) / ξ) r =
      ((-m * r - 1) / r ^ 2) * Real.exp (-m * r) :=
    (hd1 hr).deriv
  have hev : deriv (fun ξ ↦ Real.exp (-m * ξ) / ξ) =ᶠ[𝓝 r]
      fun ξ ↦ ((-m * ξ - 1) / ξ ^ 2) * Real.exp (-m * ξ) := by
    filter_upwards [eventually_gt_nhds hr] with ξ hξ using (hd1 hξ).deriv
  have hnum : HasDerivAt (fun ξ : ℝ ↦ -m * ξ - 1) (-m) r := by
    simpa using ((hasDerivAt_id' r).const_mul (-m)).sub_const 1
  have hden : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have hquot : HasDerivAt (fun ξ : ℝ ↦ (-m * ξ - 1) / ξ ^ 2)
      ((m * r + 2) / r ^ 3) r := by
    refine (hnum.div hden (pow_ne_zero 2 hr.ne')).congr_deriv ?_
    field_simp [hr.ne']
    ring
  have hderiv2 : deriv (deriv (fun ξ ↦ Real.exp (-m * ξ) / ξ)) r =
      ((m * r + 2) / r ^ 3) * Real.exp (-m * r) +
        ((-m * r - 1) / r ^ 2) * (-m * Real.exp (-m * r)) := by
    rw [hev.deriv_eq, (hquot.fun_mul (hexp_at r)).deriv]
  rw [hderiv1, hderiv2]
  field_simp [hr.ne']
  ring

/-! ### Exponential-Bessel Laplace Transforms via Hyperbolic Half-Angle Substitution -/

private lemma integrableOn_Ioi_inv_add_mul_cosh {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ ↦ (a + B * Real.cosh t)⁻¹) (Ioi 0) := by
  have hpos_c : ∀ t : ℝ, 0 < a + B * Real.cosh t := fun _ ↦ by positivity
  have hcont : Continuous fun t : ℝ ↦ (a + B * Real.cosh t)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t ↦ (hpos_c t).ne'
  have hdom : IntegrableOn (fun t : ℝ ↦ (2 / B) * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul (2 / B)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos_c t).le)]
  have hcosh : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have hden : (B / 2) * Real.exp t ≤ a + B * Real.cosh t := by nlinarith
  calc (a + B * Real.cosh t)⁻¹
      ≤ ((B / 2) * Real.exp t)⁻¹ := inv_anti₀ (by positivity) hden
    _ = (2 / B) * Real.exp (-t) := by
      rw [Real.exp_neg]
      field_simp [hB.ne']

private lemma integral_Ioi_exp_neg_mul_eq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-c * u) = c⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hc) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hc.ne']

private lemma integral_Ioi_exp_neg_mul_besselK_zero_eq_integral_cosh {a B : ℝ}
    (ha : 0 < a) (hB : 0 < B) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.besselK 0 (B * u) =
      ∫ t in Ioi (0 : ℝ), (a + B * Real.cosh t)⁻¹ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(a + B * Real.cosh p.2) * p.1)
  have hpos_c : ∀ t : ℝ, 0 < a + B * Real.cosh t := fun _ ↦ by positivity
  have hint_u : ∀ t : ℝ, Integrable (fun u : ℝ ↦ g (u, t)) μ := fun t ↦
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (hpos_c t)) 0
  have hint_t : Integrable (fun t : ℝ ↦ ∫ u : ℝ, ‖g (u, t)‖ ∂μ) μ := by
    have heq : (fun t : ℝ ↦ ∫ u : ℝ, ‖g (u, t)‖ ∂μ) = fun t : ℝ ↦ (a + B * Real.cosh t)⁻¹ := by
      ext t
      have hnorm : (fun u : ℝ ↦ ‖g (u, t)‖) = fun u : ℝ ↦ Real.exp (-(a + B * Real.cosh t) * u) :=
        funext fun u ↦ Real.norm_of_nonneg (Real.exp_pos _).le
      rw [hnorm]
      exact integral_Ioi_exp_neg_mul_eq (hpos_c t)
    rw [heq]
    exact integrableOn_Ioi_inv_add_mul_cosh ha hB
  have hprod : Integrable g (μ.prod μ) :=
    (integrable_prod_iff' (by fun_prop : Continuous g).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hint_u, hint_t⟩
  have hswap := (integral_prod g hprod).symm.trans (integral_prod_symm g hprod)
  have hlhs : ∫ u : ℝ, (∫ t : ℝ, g (u, t) ∂μ) ∂μ =
      ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.besselK 0 (B * u) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Real.besselK_def]
    have h1 : (fun t : ℝ ↦ Real.exp (-(B * u) * Real.cosh t) * Real.cosh (0 * t)) =
        fun t : ℝ ↦ Real.exp (-B * u * Real.cosh t) := by
      ext t; simp [mul_comm, mul_assoc]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [← Real.exp_add]
    congr 1
    ring
  have hrhs : ∫ t : ℝ, (∫ u : ℝ, g (u, t) ∂μ) ∂μ =
      ∫ t in Ioi (0 : ℝ), (a + B * Real.cosh t)⁻¹ :=
    integral_congr_ae (Eventually.of_forall fun t ↦ integral_Ioi_exp_neg_mul_eq (hpos_c t))
  rw [← hlhs, ← hrhs]
  exact hswap

private lemma one_sub_tanh_sq (u : ℝ) :
    1 - Real.tanh u ^ 2 = (Real.cosh u ^ 2)⁻¹ := by
  have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]
  linear_combination Real.cosh_sq_sub_sinh_sq u

private lemma one_sub_tanh_half_sq_pos (t : ℝ) : 0 < 1 - Real.tanh (t / 2) ^ 2 := by
  rw [one_sub_tanh_sq]
  positivity

private lemma hasDerivAt_tanh_half (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.tanh (τ / 2)) ((1 - Real.tanh (t / 2) ^ 2) / 2) t := by
  have hfun : (fun τ : ℝ ↦ Real.tanh (τ / 2)) =
      (fun u : ℝ ↦ Real.sinh u / Real.cosh u) ∘ (fun τ : ℝ ↦ τ / 2) :=
    funext fun τ ↦ Real.tanh_eq_sinh_div_cosh (τ / 2)
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2) t :=
    (hasDerivAt_id' t).div_const 2
  have hcosh_ne : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos (t / 2)).ne'
  have h2 := ((Real.hasDerivAt_sinh (t / 2)).div (Real.hasDerivAt_cosh (t / 2)) hcosh_ne).comp t h1
  rw [hfun]
  refine h2.congr_deriv ?_
  rw [one_sub_tanh_sq]
  field_simp [hcosh_ne]
  linear_combination Real.cosh_sq_sub_sinh_sq (t / 2)

private lemma cosh_eq_one_add_tanh_half_sq (t : ℝ) :
    Real.cosh t = (1 + Real.tanh (t / 2) ^ 2) / (1 - Real.tanh (t / 2) ^ 2) := by
  have hcosh_ne : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos (t / 2)).ne'
  rw [one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
  have hdouble : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    have h := Real.cosh_add (t / 2) (t / 2)
    rw [show t / 2 + t / 2 = t by ring, ← sq, ← sq] at h
    exact h
  rw [hdouble]
  field_simp [hcosh_ne]

private lemma tendsto_tanh_half_atTop :
    Tendsto (fun t : ℝ ↦ Real.tanh (t / 2)) atTop (𝓝 1) := by
  have heq : (fun t : ℝ ↦ Real.tanh (t / 2)) =
      fun t : ℝ ↦ (1 - Real.exp (-t)) / (1 + Real.exp (-t)) := by
    ext t
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp1 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp2 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hne : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [hexp2]
    field_simp [hne]
    linear_combination 2 * Real.exp (-(t / 2)) * hexp1
  rw [heq]
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hdiv : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / (1 + Real.exp (-t)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp_lim).div (tendsto_const_nhds.add hexp_lim)
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simpa using hdiv

private lemma abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  have hpos : 0 < 1 - Real.tanh u ^ 2 := by rw [one_sub_tanh_sq]; positivity
  simpa using sq_lt_sq.mp (by linarith : Real.tanh u ^ 2 < (1 : ℝ) ^ 2)

private lemma sqrt_sub_div_add_eq {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    Real.sqrt ((u - v) / (u + v)) = Real.sqrt (u ^ 2 - v ^ 2) / (u + v) := by
  have hu : 0 < u := hv.trans hvu
  refine eq_div_of_mul_eq (by positivity) ?_
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ((u - v) / (u + v)) * (u + v)),
    mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hvu.le) (by positivity))]
  have hsq : (u - v) / (u + v) * (u + v) ^ 2 = u ^ 2 - v ^ 2 := by
    field_simp [(by positivity : u + v ≠ 0)]
    ring
  rw [hsq]

private lemma inv_add_mul_cosh_half_angle {a B : ℝ} (ha : 0 < a) (hB : 0 < B) (t : ℝ) :
    0 < a * (1 - Real.tanh (t / 2) ^ 2) + B * (1 + Real.tanh (t / 2) ^ 2) ∧
      (a + B * Real.cosh t)⁻¹ =
        (1 - Real.tanh (t / 2) ^ 2) /
          (a * (1 - Real.tanh (t / 2) ^ 2) + B * (1 + Real.tanh (t / 2) ^ 2)) := by
  have h1x_pos : 0 < 1 - Real.tanh (t / 2) ^ 2 := one_sub_tanh_half_sq_pos t
  have hden_pos : 0 < a * (1 - Real.tanh (t / 2) ^ 2) + B * (1 + Real.tanh (t / 2) ^ 2) := by
    positivity
  refine ⟨hden_pos, ?_⟩
  rw [cosh_eq_one_add_tanh_half_sq t]
  field_simp [h1x_pos.ne', hden_pos.ne']

/-- **Exponential-Bessel Laplace transform (`B < a` regime)**: for `0 < B` and `B < a`,
`∫ u in Ioi 0, exp (-a * u) * K_0(B * u) = log ((a + √(a ^ 2 - B ^ 2)) / B) / √(a ^ 2 - B ^ 2)`. -/
theorem integral_Ioi_exp_neg_mul_besselK_zero_of_gt {a B : ℝ} (hB : 0 < B) (hBa : B < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.besselK 0 (B * u) =
      Real.log ((a + Real.sqrt (a ^ 2 - B ^ 2)) / B) / Real.sqrt (a ^ 2 - B ^ 2) := by
  have ha : 0 < a := hB.trans hBa
  -- Step 1: Reduce via Fubini to `∫ t in Ioi 0, (a + B * cosh t)⁻¹` and set half-angle params.
  rw [integral_Ioi_exp_neg_mul_besselK_zero_eq_integral_cosh ha hB]
  set Δ : ℝ := Real.sqrt (a ^ 2 - B ^ 2)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by nlinarith)
  have hΔ_sq : Δ ^ 2 = a ^ 2 - B ^ 2 := Real.sq_sqrt (by nlinarith)
  set r : ℝ := Real.sqrt ((a - B) / (a + B))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hBa) (add_pos ha hB))
  have hr_lt : r < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by rw [one_pow, div_lt_one (add_pos ha hB)]; linarith)
  have hrΔ : r = Δ / (a + B) := sqrt_sub_div_add_eq hB hBa
  let H : ℝ → ℝ := fun t ↦
    Real.log ((1 + r * Real.tanh (t / 2)) / (1 - r * Real.tanh (t / 2))) / Δ
  have hpos_plus : ∀ t : ℝ, 0 < 1 + r * Real.tanh (t / 2) := fun t ↦ by
    have ht := abs_lt.mp (abs_tanh_lt_one (t / 2))
    nlinarith [ht.1, ht.2]
  have hpos_minus : ∀ t : ℝ, 0 < 1 - r * Real.tanh (t / 2) := fun t ↦ by
    have ht := abs_lt.mp (abs_tanh_lt_one (t / 2))
    nlinarith [ht.1, ht.2]
  -- Step 2: Verify `H'(t) = (a + B * cosh t)⁻¹` on `[0, ∞)`.
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt H (a + B * Real.cosh t)⁻¹ t := by
    intro t _
    set x : ℝ := Real.tanh (t / 2)
    have hx_deriv : HasDerivAt (fun τ : ℝ ↦ Real.tanh (τ / 2)) ((1 - x ^ 2) / 2) t :=
      hasDerivAt_tanh_half t
    have hp_deriv : HasDerivAt (fun τ : ℝ ↦ 1 + r * Real.tanh (τ / 2))
        (r * ((1 - x ^ 2) / 2)) t := by
      simpa using (hx_deriv.const_mul r).const_add 1
    have hm_deriv : HasDerivAt (fun τ : ℝ ↦ 1 - r * Real.tanh (τ / 2))
        (-r * ((1 - x ^ 2) / 2)) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hx_deriv.const_mul r)).congr_deriv (by ring)
    have hlogp : HasDerivAt (fun τ : ℝ ↦ Real.log (1 + r * Real.tanh (τ / 2)))
        (r * ((1 - x ^ 2) / 2) / (1 + r * x)) t :=
      hp_deriv.log (hpos_plus t).ne'
    have hlogm : HasDerivAt (fun τ : ℝ ↦ Real.log (1 - r * Real.tanh (τ / 2)))
        (-r * ((1 - x ^ 2) / 2) / (1 - r * x)) t :=
      hm_deriv.log (hpos_minus t).ne'
    have hH_eq : H = fun τ : ℝ ↦
        (Real.log (1 + r * Real.tanh (τ / 2)) - Real.log (1 - r * Real.tanh (τ / 2))) / Δ := by
      ext τ
      dsimp only [H]
      rw [Real.log_div (hpos_plus τ).ne' (hpos_minus τ).ne']
    rw [hH_eq]
    refine ((hlogp.sub hlogm).div_const Δ).congr_deriv ?_
    obtain ⟨hden_pos, hrew_rhs⟩ := inv_add_mul_cosh_half_angle ha hB t
    change 0 < a * (1 - x ^ 2) + B * (1 + x ^ 2) at hden_pos
    change (a + B * Real.cosh t)⁻¹ = (1 - x ^ 2) / (a * (1 - x ^ 2) + B * (1 + x ^ 2)) at hrew_rhs
    have hp_eq : 1 + r * x = (a + B + Δ * x) / (a + B) := by
      rw [hrΔ]; field_simp [(by positivity : a + B ≠ 0)]
    have hm_eq : 1 - r * x = (a + B - Δ * x) / (a + B) := by
      rw [hrΔ]; field_simp [(by positivity : a + B ≠ 0)]
    have hp_ne : a + B + Δ * x ≠ 0 := (div_ne_zero_iff.mp (hp_eq ▸ (hpos_plus t).ne')).1
    have hm_ne : a + B - Δ * x ≠ 0 := (div_ne_zero_iff.mp (hm_eq ▸ (hpos_minus t).ne')).1
    rw [hrew_rhs, hp_eq, hm_eq, hrΔ]
    field_simp [hΔ_pos.ne', hp_ne, hm_ne, hden_pos.ne', (by positivity : a + B ≠ 0)]
    linear_combination 2 * x ^ 2 * (1 - x ^ 2) * hΔ_sq
  -- Step 3: Evaluate the `t → ∞` limit and apply the improper FTC on `(0, ∞)`.
  have hratio : (1 + r) / (1 - r) = (a + Δ) / B := by
    rw [hrΔ]
    have haBΔ : a + B - Δ ≠ 0 := by
      intro heq
      have h1 : Δ = a + B := by linarith
      have h2 : Δ ^ 2 = (a + B) ^ 2 := by rw [h1]
      rw [hΔ_sq] at h2
      nlinarith
    field_simp [hB.ne', (by positivity : a + B ≠ 0), haBΔ]
    linear_combination hΔ_sq
  have htop : Tendsto H atTop (𝓝 (Real.log ((a + Δ) / B) / Δ)) := by
    have hnum : Tendsto (fun t : ℝ ↦ 1 + r * Real.tanh (t / 2)) atTop (𝓝 (1 + r)) := by
      simpa using tendsto_const_nhds.add (tendsto_tanh_half_atTop.const_mul r)
    have hden : Tendsto (fun t : ℝ ↦ 1 - r * Real.tanh (t / 2)) atTop (𝓝 (1 - r)) := by
      simpa using tendsto_const_nhds.sub (tendsto_tanh_half_atTop.const_mul r)
    have hdiv : Tendsto (fun t : ℝ ↦ (1 + r * Real.tanh (t / 2)) / (1 - r * Real.tanh (t / 2)))
        atTop (𝓝 ((1 + r) / (1 - r))) :=
      hnum.div hden (sub_ne_zero.mpr hr_lt.ne')
    have hpos_lim : (1 + r) / (1 - r) ≠ 0 :=
      div_ne_zero (by linarith) (sub_ne_zero.mpr hr_lt.ne')
    have hlog := (Real.continuousAt_log hpos_lim).tendsto.comp hdiv
    rw [hratio] at hlog
    exact hlog.div_const Δ
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_inv_add_mul_cosh ha hB) htop
  rw [hftc]
  have hH0 : H 0 = 0 := by simp [H]
  rw [hH0, sub_zero]

/-- **Exponential-Bessel Laplace transform (`a < B` regime)**: for `0 < a` and `a < B`,
`∫ u in Ioi 0, exp (-a * u) * K_0(B * u) = arccos (a / B) / √(B ^ 2 - a ^ 2)`. -/
theorem integral_Ioi_exp_neg_mul_besselK_zero_of_lt {a B : ℝ} (ha : 0 < a) (haB : a < B) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.besselK 0 (B * u) =
      Real.arccos (a / B) / Real.sqrt (B ^ 2 - a ^ 2) := by
  have hB : 0 < B := ha.trans haB
  -- Step 1: Reduce via Fubini to `∫ t in Ioi 0, (a + B * cosh t)⁻¹` and set half-angle params.
  rw [integral_Ioi_exp_neg_mul_besselK_zero_eq_integral_cosh ha hB]
  set Δ : ℝ := Real.sqrt (B ^ 2 - a ^ 2)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by nlinarith)
  have hΔ_sq : Δ ^ 2 = B ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  set s : ℝ := Real.sqrt ((B - a) / (B + a))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr haB) (add_pos hB ha))
  have hs_sq : s ^ 2 = (B - a) / (B + a) := Real.sq_sqrt (by positivity)
  have hsΔ : s = Δ / (B + a) := sqrt_sub_div_add_eq ha haB
  let H : ℝ → ℝ := fun t ↦ 2 * Real.arctan (s * Real.tanh (t / 2)) / Δ
  -- Step 2: Verify `H'(t) = (a + B * cosh t)⁻¹` on `[0, ∞)`.
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt H (a + B * Real.cosh t)⁻¹ t := by
    intro t _
    set x : ℝ := Real.tanh (t / 2)
    have hx_deriv : HasDerivAt (fun τ : ℝ ↦ Real.tanh (τ / 2)) ((1 - x ^ 2) / 2) t :=
      hasDerivAt_tanh_half t
    have hu_deriv : HasDerivAt (fun τ : ℝ ↦ s * Real.tanh (τ / 2)) (s * ((1 - x ^ 2) / 2)) t :=
      hx_deriv.const_mul s
    have harc0 := (Real.hasDerivAt_arctan (s * x)).comp t hu_deriv
    have harc : HasDerivAt (fun τ : ℝ ↦ Real.arctan (s * Real.tanh (τ / 2)))
        ((1 + (s * x) ^ 2)⁻¹ * (s * ((1 - x ^ 2) / 2))) t :=
      harc0.congr_deriv (by ring)
    refine ((harc.const_mul 2).div_const Δ).congr_deriv ?_
    obtain ⟨hden_pos, hrew_rhs⟩ := inv_add_mul_cosh_half_angle ha hB t
    change 0 < a * (1 - x ^ 2) + B * (1 + x ^ 2) at hden_pos
    change (a + B * Real.cosh t)⁻¹ = (1 - x ^ 2) / (a * (1 - x ^ 2) + B * (1 + x ^ 2)) at hrew_rhs
    have hs_eq : 1 + (s * x) ^ 2 = ((B + a) ^ 2 + Δ ^ 2 * x ^ 2) / (B + a) ^ 2 := by
      rw [hsΔ]
      field_simp [(by positivity : B + a ≠ 0)]
    have hs_ne : (B + a) ^ 2 + Δ ^ 2 * x ^ 2 ≠ 0 := by positivity
    rw [hrew_rhs, hs_eq, hsΔ]
    field_simp [hΔ_pos.ne', hs_ne, hden_pos.ne', (by positivity : B + a ≠ 0)]
    linear_combination -x ^ 2 * (1 - x ^ 2) * hΔ_sq
  -- Step 3: Identify `2 * arctan s = arccos (a / B)`, take `t → ∞`, and apply improper FTC.
  have harccos_eq : 2 * Real.arctan s = Real.arccos (a / B) := by
    set θ : ℝ := Real.arctan s
    have hθ_pos : 0 < θ := Real.arctan_pos.mpr hs_pos
    have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two s
    have hcos : Real.cos (2 * θ) = a / B := by
      rw [Real.cos_two_mul]
      have hcos_ne : Real.cos θ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'
      have htan_sq : Real.sin θ ^ 2 / Real.cos θ ^ 2 = (B - a) / (B + a) := by
        rw [← div_pow, ← Real.tan_eq_sin_div_cos, Real.tan_arctan, hs_sq]
      rw [Real.sin_sq] at htan_sq
      have hcos_sq : Real.cos θ ^ 2 = (B + a) / (2 * B) := by
        field_simp [hcos_ne, (by positivity : B + a ≠ 0)] at htan_sq
        field_simp [hB.ne']
        linarith
      rw [hcos_sq]
      field_simp [hB.ne']
      ring
    rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]
  have htop : Tendsto H atTop (𝓝 (Real.arccos (a / B) / Δ)) := by
    have hu : Tendsto (fun t : ℝ ↦ s * Real.tanh (t / 2)) atTop (𝓝 s) := by
      simpa using tendsto_tanh_half_atTop.const_mul s
    have harc := ((Real.continuous_arctan.tendsto s).comp hu).const_mul 2
    rw [harccos_eq] at harc
    exact harc.div_const Δ
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_inv_add_mul_cosh ha hB) htop
  rw [hftc]
  have hH0 : H 0 = 0 := by simp [H]
  rw [hH0, sub_zero]

/-- **Exponential-Bessel Laplace transform (`B = a` critical regime)**: for `0 < a`,
`∫ u in Ioi 0, exp (-a * u) * K_0(a * u) = 1 / a`. -/
theorem integral_Ioi_exp_neg_mul_besselK_zero_eq {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.besselK 0 (a * u) = 1 / a := by
  rw [integral_Ioi_exp_neg_mul_besselK_zero_eq_integral_cosh ha ha]
  let H : ℝ → ℝ := fun t ↦ Real.tanh (t / 2) / a
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt H (a + a * Real.cosh t)⁻¹ t := by
    intro t _
    refine ((hasDerivAt_tanh_half t).div_const a).congr_deriv ?_
    rw [cosh_eq_one_add_tanh_half_sq t]
    have h1x : 1 - Real.tanh (t / 2) ^ 2 ≠ 0 := (one_sub_tanh_half_sq_pos t).ne'
    have hden_pos : 0 < a + a * ((1 + Real.tanh (t / 2) ^ 2) / (1 - Real.tanh (t / 2) ^ 2)) := by
      rw [← cosh_eq_one_add_tanh_half_sq t]
      positivity
    field_simp [ha.ne', h1x, hden_pos.ne']
    ring
  have htop : Tendsto H atTop (𝓝 (1 / a)) :=
    tendsto_tanh_half_atTop.div_const a
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_inv_add_mul_cosh ha ha) htop
  rw [hftc]
  have hH0 : H 0 = 0 := by simp [H]
  rw [hH0, sub_zero]

end PDE

end
