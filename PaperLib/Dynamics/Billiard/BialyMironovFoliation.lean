/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Billiard.BialyMironovIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bialy–Mironov Jacobi Decomposition and Periodic Integral Non-Positivity

This module formalizes the Jacobi-type foliation decomposition of the weighted Bialy–Mironov
quadratic form along a nonzero slope field, the cubic-momentum chain rule and periodic vanishing
identities along invariant curves, and the resulting non-positivity criteria for the periodic
Bialy–Mironov integral over $[0, 2\pi]$. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

- `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand`: the weighted Bialy–Mironov quadratic
  integrand $Q_{h, h', h''}(\delta)$.
- `PaperLib.Dynamics.Billiard.bmFoliationDivergence`: the foliation divergence integrand
  $D_{h, h', h''}(\delta, w)$.
- `PaperLib.Dynamics.Billiard.bmFoliationDefect`: the foliation quadratic defect integrand
  $\Delta_{h, h', h''}(\delta, w)$.

## Main results

- `PaperLib.Dynamics.Billiard.bm_jacobi_pointwise_identity`,
  `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand_eq_sub_bmFoliationDefect`,
  `PaperLib.Dynamics.Billiard.bmFoliationDefect_nonneg`,
  `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand_le_bmFoliationDivergence`: pointwise Jacobi
  algebraic identity, exact decomposition $Q = D - \Delta$, defect non-negativity, and divergence
  upper bound when $h + h'' \ge 0$, $\sin\delta \ge 0$, and $w > 0$.
- `PaperLib.Dynamics.Billiard.hasDerivAt_neg_one_third_pow_three`,
  `PaperLib.Dynamics.Billiard.hasDerivAt_one_third_pow_three`,
  `PaperLib.Dynamics.Billiard.intervalIntegral_cubic_momentum_first_eq_zero`,
  `PaperLib.Dynamics.Billiard.intervalIntegral_cubic_momentum_second_eq_zero`,
  `PaperLib.Dynamics.Billiard.intervalIntegral_cubic_momentum_sum_eq_zero`: cubic-momentum chain
  rule and periodic interval-integral vanishing along curves with matching endpoint momenta.
- `PaperLib.Dynamics.Billiard.intervalIntegral_bmQuadraticIntegrand_eq_bialyMironovIntegrandU`,
  `PaperLib.Dynamics.Billiard.bialyMironovIntegrandU_le_intervalIntegral_bmFoliationDivergence`,
  `PaperLib.Dynamics.Billiard.intervalIntegral_bialyMironovIntegrandU_nonpos_of_quadratic_nonpos`,
  `PaperLib.Dynamics.Billiard.intervalIntegral_bialyMironovIntegrandU_nonpos_of_foliation_bound`:
  half-angle integral bridge to `Dynamics.bialyMironovIntegrandU` and non-positivity of the
  periodic Bialy–Mironov integral under either a non-positive quadratic integrand or a positive
  slope field bounded above by a periodic cubic-momentum derivative sum.
- `PaperLib.Dynamics.Billiard.exists_bmFoliationDefect_pos`,
  `PaperLib.Dynamics.Billiard.exists_bmFoliationDefect_neg`: positive and negative sign witnesses
  for `PaperLib.Dynamics.Billiard.bmFoliationDefect`.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff--Poritsky conjecture for centrally-symmetric billiard
  tables* (2022), Annals of Mathematics 196(1), Sections 2--4.
* M. Bialy, *Convex billiards and a theorem by E. Hopf* (1993), Mathematische Zeitschrift 214,
  Sections 1--2.
* S. Tabachnikov, *Geometry and Billiards* (2005), Student Mathematical Library 30, American
  Mathematical Society, Providence, RI, Chapters 2 and 4, ISBN 978-0-8218-3919-5.

## Tags

billiard, Birkhoff-Poritsky, Jacobi foliation, Bialy-Mironov, periodic integral
-/

public section

namespace PaperLib.Dynamics.Billiard

open _root_.Dynamics

section FoliationIntegrands

/-- Weighted Bialy–Mironov quadratic integrand
$Q_{h, h', h''}(\delta) = \frac{1}{2}(h + h'') \sin \delta
(S_{11} p^2 + S_{22} (p')^2 + 2 S_{12} p p')$ at real jet values
$(h, h', h'', \delta) \in \mathbb{R}^4$. -/
noncomputable def bmQuadraticIntegrand (h dh ddh d : ℝ) : ℝ :=
  1 / 2 * (h + ddh) * Real.sin d *
    (bmS11 h dh ddh d * (bmMomentumP h dh d) ^ 2 +
      bmS22 h dh ddh d * (bmMomentumPPrime h dh d) ^ 2 +
      2 * bmS12 h ddh d * bmMomentumP h dh d * bmMomentumPPrime h dh d)

/-- Definitional pointwise formula for `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand`. -/
@[grind =]
lemma bmQuadraticIntegrand_apply (h dh ddh d : ℝ) :
    bmQuadraticIntegrand h dh ddh d =
      1 / 2 * (h + ddh) * Real.sin d *
        (bmS11 h dh ddh d * (bmMomentumP h dh d) ^ 2 +
          bmS22 h dh ddh d * (bmMomentumPPrime h dh d) ^ 2 +
          2 * bmS12 h ddh d * bmMomentumP h dh d * bmMomentumPPrime h dh d) := by
  rfl

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand` at $\delta = 0$. -/
@[simp]
lemma bmQuadraticIntegrand_zero_delta (h dh ddh : ℝ) :
    bmQuadraticIntegrand h dh ddh 0 = 0 := by
  simp [bmQuadraticIntegrand_apply]

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand` at $\delta = \pi$. -/
@[simp]
lemma bmQuadraticIntegrand_pi_delta (h dh ddh : ℝ) :
    bmQuadraticIntegrand h dh ddh Real.pi = 0 := by
  simp [bmQuadraticIntegrand_apply]

/-- Foliation divergence integrand
$D_{h, h', h''}(\delta, w) = \frac{1}{2}(h + h'') \sin \delta
((S_{11} + S_{12} w) p^2 + w^{-1} (S_{12} + S_{22} w) (p')^2)$ associated to real jet values
$(h, h', h'', \delta) \in \mathbb{R}^4$ and slope parameter $w \in \mathbb{R}$. -/
noncomputable def bmFoliationDivergence (h dh ddh d w : ℝ) : ℝ :=
  1 / 2 * (h + ddh) * Real.sin d *
    ((bmS11 h dh ddh d + bmS12 h ddh d * w) * (bmMomentumP h dh d) ^ 2 +
      w⁻¹ * (bmS12 h ddh d + bmS22 h dh ddh d * w) * (bmMomentumPPrime h dh d) ^ 2)

/-- Definitional pointwise formula for `PaperLib.Dynamics.Billiard.bmFoliationDivergence`. -/
@[grind =]
lemma bmFoliationDivergence_apply (h dh ddh d w : ℝ) :
    bmFoliationDivergence h dh ddh d w =
      1 / 2 * (h + ddh) * Real.sin d *
        ((bmS11 h dh ddh d + bmS12 h ddh d * w) * (bmMomentumP h dh d) ^ 2 +
          w⁻¹ * (bmS12 h ddh d + bmS22 h dh ddh d * w) * (bmMomentumPPrime h dh d) ^ 2) := by
  rfl

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmFoliationDivergence` at $\delta = 0$. -/
@[simp]
lemma bmFoliationDivergence_zero_delta (h dh ddh w : ℝ) :
    bmFoliationDivergence h dh ddh 0 w = 0 := by
  simp [bmFoliationDivergence_apply]

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmFoliationDivergence` at $\delta = \pi$. -/
@[simp]
lemma bmFoliationDivergence_pi_delta (h dh ddh w : ℝ) :
    bmFoliationDivergence h dh ddh Real.pi w = 0 := by
  simp [bmFoliationDivergence_apply]

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmFoliationDivergence` at the totalized zero slope
$w = 0$. -/
@[simp]
lemma bmFoliationDivergence_zero_slope (h dh ddh d : ℝ) :
    bmFoliationDivergence h dh ddh d 0 =
      1 / 2 * (h + ddh) * Real.sin d * (bmS11 h dh ddh d * (bmMomentumP h dh d) ^ 2) := by
  simp [bmFoliationDivergence_apply]

/-- Foliation quadratic defect integrand
$\Delta_{h, h', h''}(\delta, w) = \frac{1}{2}(h + h'') \sin \delta \, (S_{12} / w) (w p - p')^2$
associated to real jet values $(h, h', h'', \delta) \in \mathbb{R}^4$ and slope parameter
$w \in \mathbb{R}$. -/
noncomputable def bmFoliationDefect (h dh ddh d w : ℝ) : ℝ :=
  1 / 2 * (h + ddh) * Real.sin d * (bmS12 h ddh d / w) *
    (w * bmMomentumP h dh d - bmMomentumPPrime h dh d) ^ 2

/-- Definitional pointwise formula for `PaperLib.Dynamics.Billiard.bmFoliationDefect`. -/
@[grind =]
lemma bmFoliationDefect_apply (h dh ddh d w : ℝ) :
    bmFoliationDefect h dh ddh d w =
      1 / 2 * (h + ddh) * Real.sin d * (bmS12 h ddh d / w) *
        (w * bmMomentumP h dh d - bmMomentumPPrime h dh d) ^ 2 := by
  rfl

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmFoliationDefect` at $\delta = 0$. -/
@[simp]
lemma bmFoliationDefect_zero_delta (h dh ddh w : ℝ) :
    bmFoliationDefect h dh ddh 0 w = 0 := by
  simp [bmFoliationDefect_apply]

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmFoliationDefect` at $\delta = \pi$. -/
@[simp]
lemma bmFoliationDefect_pi_delta (h dh ddh w : ℝ) :
    bmFoliationDefect h dh ddh Real.pi w = 0 := by
  simp [bmFoliationDefect_apply]

/-- Evaluation of `PaperLib.Dynamics.Billiard.bmFoliationDefect` at the totalized zero slope
$w = 0$. -/
@[simp]
lemma bmFoliationDefect_zero_slope (h dh ddh d : ℝ) :
    bmFoliationDefect h dh ddh d 0 = 0 := by
  simp [bmFoliationDefect_apply]

end FoliationIntegrands

section JacobiDecomposition

/-- Pointwise Jacobi algebraic decomposition of the unweighted Bialy–Mironov quadratic form for any
nonzero slope $w \ne 0$:
$S_{11} p^2 + S_{22} (p')^2 + 2 S_{12} p p' =
(S_{11} + S_{12} w) p^2 + \frac{S_{12} + S_{22} w}{w} (p')^2 - \frac{S_{12}}{w} (w p - p')^2$. -/
theorem bm_jacobi_pointwise_identity (h dh ddh d : ℝ) {w : ℝ} (hw : w ≠ 0) :
    bmS11 h dh ddh d * (bmMomentumP h dh d) ^ 2 +
        bmS22 h dh ddh d * (bmMomentumPPrime h dh d) ^ 2 +
        2 * bmS12 h ddh d * bmMomentumP h dh d * bmMomentumPPrime h dh d =
      (bmS11 h dh ddh d + bmS12 h ddh d * w) * (bmMomentumP h dh d) ^ 2 +
        ((bmS12 h ddh d + bmS22 h dh ddh d * w) / w) * (bmMomentumPPrime h dh d) ^ 2 -
        (bmS12 h ddh d / w) * (w * bmMomentumP h dh d - bmMomentumPPrime h dh d) ^ 2 := by
  field_simp [hw]
  ring

/-- Exact decomposition $Q_{h, h', h''}(\delta) = D_{h, h', h''}(\delta, w) -
\Delta_{h, h', h''}(\delta, w)$ of `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand` into
`PaperLib.Dynamics.Billiard.bmFoliationDivergence` minus
`PaperLib.Dynamics.Billiard.bmFoliationDefect` for any nonzero slope $w \ne 0$. -/
theorem bmQuadraticIntegrand_eq_sub_bmFoliationDefect (h dh ddh d : ℝ) {w : ℝ} (hw : w ≠ 0) :
    bmQuadraticIntegrand h dh ddh d =
      bmFoliationDivergence h dh ddh d w - bmFoliationDefect h dh ddh d w := by
  rw [bmQuadraticIntegrand_apply, bm_jacobi_pointwise_identity h dh ddh d hw,
    bmFoliationDivergence_apply, bmFoliationDefect_apply]
  field_simp [hw]

/-- Non-negativity of the mixed partial derivative expression `Dynamics.bmS12` when
$h + h'' \ge 0$ and $\sin \delta \ge 0$. -/
lemma bmS12_nonneg {h ddh d : ℝ} (hconv : 0 ≤ h + ddh) (hsin : 0 ≤ Real.sin d) :
    0 ≤ bmS12 h ddh d := by
  rw [bmS12_apply]
  positivity

/-- Pointwise non-negativity $\Delta_{h, h', h''}(\delta, w) \ge 0$ of
`PaperLib.Dynamics.Billiard.bmFoliationDefect` whenever $h + h'' \ge 0$, $\sin \delta \ge 0$, and
$w > 0$. -/
theorem bmFoliationDefect_nonneg {h dh ddh d w : ℝ} (hconv : 0 ≤ h + ddh)
    (hsin : 0 ≤ Real.sin d) (hw : 0 < w) :
    0 ≤ bmFoliationDefect h dh ddh d w := by
  have hs12 : 0 ≤ bmS12 h ddh d := bmS12_nonneg hconv hsin
  rw [bmFoliationDefect_apply]
  positivity

/-- Pointwise divergence upper bound $Q_{h, h', h''}(\delta) \le D_{h, h', h''}(\delta, w)$
whenever $h + h'' \ge 0$, $\sin \delta \ge 0$, and $w > 0$. -/
theorem bmQuadraticIntegrand_le_bmFoliationDivergence {h dh ddh d w : ℝ} (hconv : 0 ≤ h + ddh)
    (hsin : 0 ≤ Real.sin d) (hw : 0 < w) :
    bmQuadraticIntegrand h dh ddh d ≤ bmFoliationDivergence h dh ddh d w := by
  rw [bmQuadraticIntegrand_eq_sub_bmFoliationDefect h dh ddh d hw.ne']
  linarith [bmFoliationDefect_nonneg (dh := dh) hconv hsin hw]

/-- Derivative of `Dynamics.bialyMironovIntegrandU` with respect to $\delta$ expressed directly as
`PaperLib.Dynamics.Billiard.bmQuadraticIntegrand`. -/
theorem hasDerivAt_bmQuadraticIntegrand_delta (h dh ddh δ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ bialyMironovIntegrandU h dh ddh u)
      (bmQuadraticIntegrand h dh ddh δ) δ := by
  rw [bmQuadraticIntegrand_apply]
  exact hasDerivAt_bialyMironovIntegrandU_delta h dh ddh δ

/-- Half-angle integration of `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand` over $[0, d]$
recovers `Dynamics.bialyMironovIntegrandU`. -/
theorem intervalIntegral_bmQuadraticIntegrand_eq_bialyMironovIntegrandU (h dh ddh d : ℝ) :
    ∫ δ in (0 : ℝ)..d, bmQuadraticIntegrand h dh ddh δ = bialyMironovIntegrandU h dh ddh d := by
  simp only [bmQuadraticIntegrand_apply]
  exact intervalIntegral_bm_quadratic_form_eq_bialyMironovIntegrandU h dh ddh d

end JacobiDecomposition

section CubicMomentumChainRule

/-- Chain-rule identity along a curve $u \mapsto g_1(u)$: if $u \mapsto P_1(u, g_1(u))$ has
derivative $-(S_{11}(u) + S_{12}(u) w_1(u))$ at $u$, then the cubic primitive
$u \mapsto -(1 / 3) P_1(u, g_1(u))^3$ has derivative
$(S_{11}(u) + S_{12}(u) w_1(u)) P_1(u, g_1(u))^2$ at $u$. -/
theorem hasDerivAt_neg_one_third_pow_three {P1 : ℝ → ℝ → ℝ} {g1 s11 s12 w1 : ℝ → ℝ} {u : ℝ}
    (hP : HasDerivAt (fun t : ℝ ↦ P1 t (g1 t)) (-(s11 u + s12 u * w1 u)) u) :
    HasDerivAt (fun t : ℝ ↦ -(1 / 3 : ℝ) * (P1 t (g1 t)) ^ 3)
      ((s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2) u := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (P1 t (g1 t)) ^ 3)
      (↑3 * (P1 u (g1 u)) ^ (3 - 1) * (-(s11 u + s12 u * w1 u))) u := hP.pow 3
  exact (hpow.const_mul (-(1 / 3 : ℝ))).congr_deriv (by ring)

/-- Chain-rule identity along a curve $u \mapsto g_2(u)$: if $u \mapsto P_2(u, g_2(u))$ has
derivative $S_{12}'(u) + S_{22}(u) w_2(u)$ at $u$, then the cubic primitive
$u \mapsto (1 / 3) P_2(u, g_2(u))^3$ has derivative
$(S_{12}'(u) + S_{22}(u) w_2(u)) P_2(u, g_2(u))^2$ at $u$. -/
theorem hasDerivAt_one_third_pow_three {P2 : ℝ → ℝ → ℝ} {g2 s12' s22 w2 : ℝ → ℝ} {u : ℝ}
    (hP : HasDerivAt (fun t : ℝ ↦ P2 t (g2 t)) (s12' u + s22 u * w2 u) u) :
    HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * (P2 t (g2 t)) ^ 3)
      ((s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2) u := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (P2 t (g2 t)) ^ 3)
      (↑3 * (P2 u (g2 u)) ^ (3 - 1) * (s12' u + s22 u * w2 u)) u := hP.pow 3
  exact (hpow.const_mul (1 / 3 : ℝ)).congr_deriv (by ring)

/-- Periodic vanishing of the first cubic-momentum derivative integral over $[a, b]$ under
interval integrability when $P_1(a, g_1(a)) = P_1(b, g_1(b))$. -/
theorem intervalIntegral_cubic_momentum_first_eq_zero {P1 : ℝ → ℝ → ℝ} {g1 s11 s12 w1 : ℝ → ℝ}
    {a b : ℝ}
    (hP : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ P1 t (g1 t)) (-(s11 u + s12 u * w1 u)) u)
    (hint : IntervalIntegrable (fun u : ℝ ↦ (s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2)
      MeasureTheory.volume a b)
    (hper : P1 a (g1 a) = P1 b (g1 b)) :
    ∫ u in a..b, (s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2 = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_neg_one_third_pow_three (hP u hu)) hint]
  rw [hper]
  ring

/-- Periodic vanishing of the first cubic-momentum derivative integral over $[a, b]$ under
continuity on `Set.uIcc a b` when $P_1(a, g_1(a)) = P_1(b, g_1(b))$. -/
theorem intervalIntegral_cubic_momentum_first_eq_zero_of_continuousOn
    {P1 : ℝ → ℝ → ℝ} {g1 s11 s12 w1 : ℝ → ℝ} {a b : ℝ}
    (hP : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ P1 t (g1 t)) (-(s11 u + s12 u * w1 u)) u)
    (hcont : ContinuousOn (fun u : ℝ ↦ (s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2) (Set.uIcc a b))
    (hper : P1 a (g1 a) = P1 b (g1 b)) :
    ∫ u in a..b, (s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2 = 0 :=
  intervalIntegral_cubic_momentum_first_eq_zero hP hcont.intervalIntegrable hper

/-- Periodic vanishing of the second cubic-momentum derivative integral over $[a, b]$ under
interval integrability when $P_2(a, g_2(a)) = P_2(b, g_2(b))$. -/
theorem intervalIntegral_cubic_momentum_second_eq_zero {P2 : ℝ → ℝ → ℝ} {g2 s12' s22 w2 : ℝ → ℝ}
    {a b : ℝ}
    (hP : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ P2 t (g2 t)) (s12' u + s22 u * w2 u) u)
    (hint : IntervalIntegrable (fun u : ℝ ↦ (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2)
      MeasureTheory.volume a b)
    (hper : P2 a (g2 a) = P2 b (g2 b)) :
    ∫ u in a..b, (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2 = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_one_third_pow_three (hP u hu)) hint]
  rw [hper]
  ring

/-- Periodic vanishing of the second cubic-momentum derivative integral over $[a, b]$ under
continuity on `Set.uIcc a b` when $P_2(a, g_2(a)) = P_2(b, g_2(b))$. -/
theorem intervalIntegral_cubic_momentum_second_eq_zero_of_continuousOn
    {P2 : ℝ → ℝ → ℝ} {g2 s12' s22 w2 : ℝ → ℝ} {a b : ℝ}
    (hP : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ P2 t (g2 t)) (s12' u + s22 u * w2 u) u)
    (hcont : ContinuousOn (fun u : ℝ ↦ (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2)
      (Set.uIcc a b))
    (hper : P2 a (g2 a) = P2 b (g2 b)) :
    ∫ u in a..b, (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2 = 0 :=
  intervalIntegral_cubic_momentum_second_eq_zero hP hcont.intervalIntegrable hper

/-- Vanishing of the interval integral of a periodic cubic-momentum derivative sum over $[a, b]$. -/
theorem intervalIntegral_cubic_momentum_sum_eq_zero
    {P1 P2 : ℝ → ℝ → ℝ} {g1 g2 s11 s12 w1 s12' s22 w2 : ℝ → ℝ} {a b : ℝ}
    (hP1 : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ P1 t (g1 t)) (-(s11 u + s12 u * w1 u)) u)
    (hP2 : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ P2 t (g2 t)) (s12' u + s22 u * w2 u) u)
    (hint1 : IntervalIntegrable (fun u : ℝ ↦ (s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2)
      MeasureTheory.volume a b)
    (hint2 : IntervalIntegrable (fun u : ℝ ↦ (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2)
      MeasureTheory.volume a b)
    (hper1 : P1 a (g1 a) = P1 b (g1 b))
    (hper2 : P2 a (g2 a) = P2 b (g2 b)) :
    ∫ u in a..b,
      ((s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2 +
        (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2) = 0 := by
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral_cubic_momentum_first_eq_zero hP1 hint1 hper1,
    intervalIntegral_cubic_momentum_second_eq_zero hP2 hint2 hper2, add_zero]

end CubicMomentumChainRule

section PeriodicIntegralNonpositivity

private lemma continuous_bmQuadraticIntegrand (h dh ddh : ℝ) :
    Continuous (fun δ : ℝ ↦ bmQuadraticIntegrand h dh ddh δ) := by
  have heq : (fun δ : ℝ ↦ bmQuadraticIntegrand h dh ddh δ) =
      fun δ : ℝ ↦
        1 / 2 * (h + ddh) * Real.sin δ *
          ((1 / 2 * (ddh - h) * Real.sin δ - dh * Real.cos δ) *
              (h * Real.cos δ - dh * Real.sin δ) ^ 2 +
            (1 / 2 * (ddh - h) * Real.sin δ + dh * Real.cos δ) *
              (h * Real.cos δ + dh * Real.sin δ) ^ 2 +
            2 * (1 / 2 * (h + ddh) * Real.sin δ) *
              (h * Real.cos δ - dh * Real.sin δ) *
              (h * Real.cos δ + dh * Real.sin δ)) := by
    ext δ
    simp only [bmQuadraticIntegrand_apply, bmS11_apply, bmS22_apply, bmS12_apply,
      bmMomentumP_apply, bmMomentumPPrime_apply]
  rw [heq]
  fun_prop

/-- Pointwise non-positivity of `Dynamics.bialyMironovIntegrandU` at $(h, h', h'', d)$ for
$d \ge 0$ whenever `PaperLib.Dynamics.Billiard.bmQuadraticIntegrand` is non-positive on
$[0, d]$. -/
theorem bialyMironovIntegrandU_nonpos_of_quadratic_nonpos {h dh ddh d : ℝ} (hd : 0 ≤ d)
    (hQ : ∀ δ ∈ Set.Icc 0 d, bmQuadraticIntegrand h dh ddh δ ≤ 0) :
    bialyMironovIntegrandU h dh ddh d ≤ 0 := by
  rw [← intervalIntegral_bmQuadraticIntegrand_eq_bialyMironovIntegrandU]
  have hint1 : IntervalIntegrable (fun δ : ℝ ↦ bmQuadraticIntegrand h dh ddh δ)
      MeasureTheory.volume 0 d :=
    (continuous_bmQuadraticIntegrand h dh ddh).intervalIntegrable 0 d
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume 0 d :=
    continuous_const.intervalIntegrable 0 d
  simpa using intervalIntegral.integral_mono_on hd hint1 hint2 hQ

/-- Pointwise half-angle integral bound $U(h, h', h'', d) \le \int_0^d D_{h, h', h''}(\delta,
w(\delta)) \, \mathrm{d}\delta$ for $0 \le d \le \pi$, $h + h'' \ge 0$, and a positive slope
profile $w(\delta) > 0$ whose divergence integrand is interval-integrable on $[0, d]$. -/
theorem bialyMironovIntegrandU_le_intervalIntegral_bmFoliationDivergence {h dh ddh d : ℝ}
    {w : ℝ → ℝ} (hconv : 0 ≤ h + ddh) (hd0 : 0 ≤ d) (hdpi : d ≤ Real.pi)
    (hw : ∀ δ ∈ Set.Icc 0 d, 0 < w δ)
    (hintD : IntervalIntegrable (fun δ : ℝ ↦ bmFoliationDivergence h dh ddh δ (w δ))
      MeasureTheory.volume 0 d) :
    bialyMironovIntegrandU h dh ddh d ≤
      ∫ δ in (0 : ℝ)..d, bmFoliationDivergence h dh ddh δ (w δ) := by
  rw [← intervalIntegral_bmQuadraticIntegrand_eq_bialyMironovIntegrandU]
  have hintQ : IntervalIntegrable (fun δ : ℝ ↦ bmQuadraticIntegrand h dh ddh δ)
      MeasureTheory.volume 0 d :=
    (continuous_bmQuadraticIntegrand h dh ddh).intervalIntegrable 0 d
  refine intervalIntegral.integral_mono_on hd0 hintQ hintD fun δ hδ ↦ ?_
  have hsin : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 (hδ.2.trans hdpi)
  exact bmQuadraticIntegrand_le_bmFoliationDivergence hconv hsin (hw δ hδ)

/-- Non-positivity of the periodic Bialy–Mironov integral $\int_0^{2\pi} U(h(\psi), h'(\psi),
h''(\psi), d(\psi)) \, \mathrm{d}\psi \le 0$ for continuous $h, h', h'', d : \mathbb{R} \to
\mathbb{R}$ with $0 \le d(\psi)$ on $[0, 2\pi]$ when the weighted quadratic integrand
$Q_{h(\psi), h'(\psi), h''(\psi)}(\delta)$ is non-positive for all $\delta \in [0, d(\psi)]$. -/
theorem intervalIntegral_bialyMironovIntegrandU_nonpos_of_quadratic_nonpos
    {h dh ddh d : ℝ → ℝ}
    (hh : Continuous h) (hdh : Continuous dh) (hddh : Continuous ddh) (hd : Continuous d)
    (hd_nonneg : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ d ψ)
    (hQ : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi), ∀ δ ∈ Set.Icc 0 (d ψ),
      bmQuadraticIntegrand (h ψ) (dh ψ) (ddh ψ) δ ≤ 0) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ) ≤ 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hintU : IntervalIntegrable
      (fun ψ : ℝ ↦ bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_bialyMironovIntegrandU_comp hh hdh hddh hd).intervalIntegrable 0 (2 * Real.pi)
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable 0 (2 * Real.pi)
  have hle : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi),
      bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ) ≤ 0 :=
    fun ψ hψ ↦ bialyMironovIntegrandU_nonpos_of_quadratic_nonpos (hd_nonneg ψ hψ) (hQ ψ hψ)
  simpa using intervalIntegral.integral_mono_on h2pi hintU hint0 hle

/-- Non-positivity of the periodic Bialy–Mironov integral $\int_0^{2\pi} U(h(\psi), h'(\psi),
h''(\psi), d(\psi)) \, \mathrm{d}\psi \le 0$ for continuous $h, h', h'', d : \mathbb{R} \to
\mathbb{R}$ with $h(\psi) + h''(\psi) \ge 0$ and $0 \le d(\psi) \le \pi$ on $[0, 2\pi]$ whenever
there exists a positive slope field $w(\psi, \delta) > 0$ whose divergence integral over
$[0, d(\psi)]$ is bounded above on $[0, 2\pi]$ by a periodic cubic-momentum derivative sum. -/
theorem intervalIntegral_bialyMironovIntegrandU_nonpos_of_foliation_bound
    {h dh ddh d : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {P1 P2 : ℝ → ℝ → ℝ} {g1 g2 s11 s12 w1 s12' s22 w2 : ℝ → ℝ}
    (hh : Continuous h) (hdh : Continuous dh) (hddh : Continuous ddh) (hd : Continuous d)
    (hconv : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ h ψ + ddh ψ)
    (hd_bounds : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ d ψ ∧ d ψ ≤ Real.pi)
    (hw_pos : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi), ∀ δ ∈ Set.Icc 0 (d ψ), 0 < w ψ δ)
    (hintD : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi),
      IntervalIntegrable (fun δ : ℝ ↦ bmFoliationDivergence (h ψ) (dh ψ) (ddh ψ) δ (w ψ δ))
        MeasureTheory.volume 0 (d ψ))
    (hbound : ∀ ψ ∈ Set.Icc 0 (2 * Real.pi),
      (∫ δ in (0 : ℝ)..(d ψ), bmFoliationDivergence (h ψ) (dh ψ) (ddh ψ) δ (w ψ δ)) ≤
        (s11 ψ + s12 ψ * w1 ψ) * (P1 ψ (g1 ψ)) ^ 2 +
          (s12' ψ + s22 ψ * w2 ψ) * (P2 ψ (g2 ψ)) ^ 2)
    (hP1 : ∀ u ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ P1 t (g1 t)) (-(s11 u + s12 u * w1 u)) u)
    (hP2 : ∀ u ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ P2 t (g2 t)) (s12' u + s22 u * w2 u) u)
    (hint1 : IntervalIntegrable (fun u : ℝ ↦ (s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hint2 : IntervalIntegrable (fun u : ℝ ↦ (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hper1 : P1 0 (g1 0) = P1 (2 * Real.pi) (g1 (2 * Real.pi)))
    (hper2 : P2 0 (g2 0) = P2 (2 * Real.pi) (g2 (2 * Real.pi))) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ) ≤ 0 := by
  -- Step 1: Integrate the pointwise divergence bound over `[0, 2 * Real.pi]`.
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hintU : IntervalIntegrable
      (fun ψ : ℝ ↦ bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_bialyMironovIntegrandU_comp hh hdh hddh hd).intervalIntegrable 0 (2 * Real.pi)
  have hintSum : IntervalIntegrable
      (fun u : ℝ ↦ (s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2 +
        (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := hint1.add hint2
  have hmono : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ)) ≤
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        ((s11 u + s12 u * w1 u) * (P1 u (g1 u)) ^ 2 +
          (s12' u + s22 u * w2 u) * (P2 u (g2 u)) ^ 2) := by
    refine intervalIntegral.integral_mono_on h2pi hintU hintSum fun ψ hψ ↦ ?_
    exact (bialyMironovIntegrandU_le_intervalIntegral_bmFoliationDivergence
      (hconv ψ hψ) (hd_bounds ψ hψ).1 (hd_bounds ψ hψ).2 (hw_pos ψ hψ) (hintD ψ hψ)).trans
      (hbound ψ hψ)
  -- Step 2: Cancel the periodic cubic-momentum boundary integral to `0`.
  rwa [intervalIntegral_cubic_momentum_sum_eq_zero hP1 hP2 hint1 hint2 hper1 hper2] at hmono

end PeriodicIntegralNonpositivity

section Witnesses

-- Concrete unit-circle witness ($h \equiv 1$, $h' \equiv 0$, $h'' \equiv 0$, $d \equiv \pi / 2$,
-- $w \equiv 1$) satisfying all hypotheses of
-- `PaperLib.Dynamics.Billiard.intervalIntegral_bialyMironovIntegrandU_nonpos_of_foliation_bound`
-- with vanishing defect and non-positive periodic integral.
example :
    ∃ (h dh ddh d : ℝ → ℝ) (w : ℝ → ℝ → ℝ),
      Continuous h ∧ Continuous dh ∧ Continuous ddh ∧ Continuous d ∧
      (∀ ψ ∈ Set.Icc 0 (2 * Real.pi), 0 < h ψ + ddh ψ) ∧
      (∀ ψ ∈ Set.Icc 0 (2 * Real.pi), 0 < d ψ ∧ d ψ ≤ Real.pi) ∧
      (∀ ψ ∈ Set.Icc 0 (2 * Real.pi), ∀ δ ∈ Set.Icc 0 (d ψ), 0 < w ψ δ) ∧
      (∀ ψ δ : ℝ, bmFoliationDivergence (h ψ) (dh ψ) (ddh ψ) δ (w ψ δ) = 0) ∧
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ) ≤ 0) := by
  have hdiv : ∀ δ : ℝ, bmFoliationDivergence 1 0 0 δ 1 = 0 := fun δ ↦ by
    simp only [bmFoliationDivergence_apply, bmS11_apply, bmS22_apply, bmS12_apply,
      bmMomentumP_apply, bmMomentumPPrime_apply]
    ring
  have hfun : (fun δ : ℝ ↦ bmFoliationDivergence 1 0 0 δ 1) = fun _ ↦ (0 : ℝ) :=
    funext hdiv
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Real.pi / 2, fun _ _ ↦ 1,
    continuous_const, continuous_const, continuous_const, continuous_const,
    fun _ _ ↦ by norm_num,
    fun _ _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩,
    fun _ _ _ _ ↦ by norm_num,
    fun _ δ ↦ hdiv δ,
    ?_⟩
  refine intervalIntegral_bialyMironovIntegrandU_nonpos_of_foliation_bound
    (w := fun _ _ ↦ 1)
    (P1 := fun _ _ ↦ 0) (P2 := fun _ _ ↦ 0) (g1 := fun _ ↦ 0) (g2 := fun _ ↦ 0)
    (s11 := fun _ ↦ 0) (s12 := fun _ ↦ 0) (w1 := fun _ ↦ 0)
    (s12' := fun _ ↦ 0) (s22 := fun _ ↦ 0) (w2 := fun _ ↦ 0)
    continuous_const continuous_const continuous_const continuous_const
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (fun _ _ _ _ ↦ by norm_num)
    (fun _ _ ↦ by
      rw [hfun]
      exact continuous_const.intervalIntegrable 0 (Real.pi / 2))
    (fun _ _ ↦ by
      rw [hfun]
      simp)
    (fun u _ ↦ (hasDerivAt_const u (0 : ℝ)).congr_deriv (by ring))
    (fun u _ ↦ (hasDerivAt_const u (0 : ℝ)).congr_deriv (by ring))
    (by simp)
    (by simp)
    rfl rfl

/-- Non-vacuity witness showing that `PaperLib.Dynamics.Billiard.bmFoliationDefect` can be
strictly positive when $h + h'' > 0$, $\sin\delta > 0$, $w > 0$, and $w p \ne p'$. -/
theorem exists_bmFoliationDefect_pos :
    ∃ h dh ddh d w : ℝ,
      0 < h + ddh ∧ 0 < Real.sin d ∧ 0 < w ∧ 0 < bmFoliationDefect h dh ddh d w := by
  refine ⟨1, 1, 0, Real.pi / 2, 1, by norm_num, ?_, by norm_num, ?_⟩
  · rw [Real.sin_pi_div_two]
    norm_num
  · simp only [bmFoliationDefect_apply, bmS12_apply, bmMomentumP_apply, bmMomentumPPrime_apply,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num

/-- Non-tautology witness showing that `PaperLib.Dynamics.Billiard.bmFoliationDefect` is strictly
negative for a negative slope $w < 0$ (demonstrating that the $w > 0$ hypothesis in
`PaperLib.Dynamics.Billiard.bmFoliationDefect_nonneg` is essential). -/
theorem exists_bmFoliationDefect_neg :
    ∃ h dh ddh d w : ℝ,
      0 < h + ddh ∧ 0 < Real.sin d ∧ w < 0 ∧ bmFoliationDefect h dh ddh d w < 0 := by
  refine ⟨1, 0, 0, Real.pi / 4, -1, by norm_num, ?_, by norm_num, ?_⟩
  · rw [Real.sin_pi_div_four]
    positivity
  · simp only [bmFoliationDefect_apply, bmS12_apply, bmMomentumP_apply, bmMomentumPPrime_apply,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end Witnesses

end PaperLib.Dynamics.Billiard
