/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ScalarConservation.WeakSolution
public import PaperLib.Analysis.PDE.TrafficNetwork.ConcaveFlux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Greenshields Fundamental Diagram and One-Dimensional LWR Conservation Law

This module extends `TrafficNetwork.greenshieldsFlux` from
`PaperLib.Analysis.PDE.TrafficNetwork.ConcaveFlux` with the Greenshields velocity–density relation,
algebraic and extremal capacity bounds, global concavity and strict concavity on `ℝ`, derivative
and arbitrary-order smoothness, and the Lighthill–Whitham–Richards (LWR) conservation-law
specialization of `PaperLib.Analysis.PDE.ScalarConservation.WeakSolution`. All declarations are
proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.TrafficNetwork.greenshieldsVelocity`: Greenshields velocity–density relation
  $v(\rho) = v_0 (1 - \rho / \hat{\rho})$.
* `PaperLib.TrafficNetwork.IsLWRWeakSolution`: weak solutions of the one-dimensional LWR
  conservation law $\partial_t \rho + \partial_x(\mathcal{Q}_{v_0, \hat{\rho}}(\rho)) = 0$ on
  $(0, \infty) \times \mathbb{R}$.
* `PaperLib.TrafficNetwork.IsLWRClassicalSolution`: classical $C^1$ solutions of the
  one-dimensional LWR conservation law on $(0, \infty) \times \mathbb{R}$.

## Main results

* `PaperLib.TrafficNetwork.greenshieldsFlux_eq_mul_velocity`,
  `PaperLib.TrafficNetwork.greenshieldsFlux_zero`,
  `PaperLib.TrafficNetwork.greenshieldsFlux_jam`,
  `PaperLib.TrafficNetwork.greenshieldsFlux_nonneg_iff`,
  `PaperLib.TrafficNetwork.greenshieldsFlux_le_max`,
  `PaperLib.TrafficNetwork.greenshieldsFlux_at_half_jam`,
  `PaperLib.TrafficNetwork.greenshieldsVelocity_at_half_jam`: algebraic factorization, boundary
  zeros, nonnegativity characterization, and capacity attainment at $\hat{\rho} / 2$.
* `PaperLib.TrafficNetwork.concaveOn_greenshieldsFlux`,
  `PaperLib.TrafficNetwork.strictConcaveOn_greenshieldsFlux`,
  `PaperLib.TrafficNetwork.hasDerivAt_greenshieldsFlux`,
  `PaperLib.TrafficNetwork.contDiff_greenshieldsFlux`: global concavity, strict concavity, first
  derivative, and $C^k$ smoothness of `TrafficNetwork.greenshieldsFlux`.
* `PaperLib.TrafficNetwork.IsLWRClassicalSolution.isLWRWeakSolution`,
  `PaperLib.TrafficNetwork.isLWRClassicalSolution_const`,
  `PaperLib.TrafficNetwork.isLWRWeakSolution_const`,
  `PaperLib.TrafficNetwork.not_isLWRClassicalSolution_time`: compatibility of classical and weak LWR
  solutions, constant-density LWR solutions, and time-linear non-solution witness.

## References

* G. M. Coclite, M. Garavello, and B. Piccoli, *Traffic Flow on a Road Network*, SIAM J. Math.
  Anal. **36** (2005), no. 6, 1862–1886, DOI `10.1137/s0036141004402683`.
* V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, Berlin, 2015,
  ISBN `978-3-662-48790-7`, DOI `10.1007/978-3-662-48792-1`, Zbl `1332.00009`.
* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge University Press, 2011,
  DOI `10.1017/cbo9780511910135`.
* M. E. Taylor, *Partial differential equations I. Basic theory*, 2nd ed., Springer, New York,
  2011, ISBN `978-1-4419-7054-1`, DOI `10.1007/978-1-4419-7055-8`, `MR2744150`.
-/

public section

noncomputable section

open Set
open TrafficNetwork (greenshieldsFlux greenshieldsFlux_apply)

namespace PaperLib.TrafficNetwork

/-! ### 1. Greenshields velocity–density relation and algebraic/extremal properties -/

section VelocityAndFlux

/-- Greenshields velocity–density relation $v(\rho) = v_0 (1 - \rho / \hat{\rho})$ for free-flow
speed `v₀` and jam density `rhoHat`. -/
def greenshieldsVelocity (v₀ rhoHat rho : ℝ) : ℝ := v₀ * (1 - rho / rhoHat)

/-- Definitional unfolding lemma for `greenshieldsVelocity`. -/
theorem greenshieldsVelocity_def (v₀ rhoHat rho : ℝ) :
    greenshieldsVelocity v₀ rhoHat rho = v₀ * (1 - rho / rhoHat) := by rfl

/-- Fundamental-diagram factorization: flux equals density times Greenshields velocity. -/
theorem greenshieldsFlux_eq_mul_velocity (v₀ rhoHat rho : ℝ) :
    greenshieldsFlux v₀ rhoHat rho = rho * greenshieldsVelocity v₀ rhoHat rho := by
  simp only [greenshieldsFlux_apply, greenshieldsVelocity]
  ring

/-- Greenshields flux vanishes at vacuum density `rho = 0`. -/
theorem greenshieldsFlux_zero (v₀ rhoHat : ℝ) :
    greenshieldsFlux v₀ rhoHat 0 = 0 := by
  simp [greenshieldsFlux_apply]

/-- Greenshields flux vanishes at jam density `rho = rhoHat`. -/
theorem greenshieldsFlux_jam (v₀ rhoHat : ℝ) :
    greenshieldsFlux v₀ rhoHat rhoHat = 0 := by
  by_cases h : rhoHat = 0 <;> simp [greenshieldsFlux_apply, h]

/-- For positive free-flow speed `0 < v₀` and jam density `0 < rhoHat`, the Greenshields flux is
nonnegative if and only if `0 ≤ rho ∧ rho ≤ rhoHat`. -/
theorem greenshieldsFlux_nonneg_iff {v₀ rhoHat : ℝ} (hv₀ : 0 < v₀) (hrhoHat : 0 < rhoHat)
    (rho : ℝ) :
    0 ≤ greenshieldsFlux v₀ rhoHat rho ↔ 0 ≤ rho ∧ rho ≤ rhoHat := by
  rw [greenshieldsFlux_apply]
  constructor
  · intro h
    have h1 : 0 ≤ rho * (1 - rho / rhoHat) :=
      nonneg_of_mul_nonneg_right (by simpa [mul_assoc] using h) hv₀
    refine ⟨?_, ?_⟩
    · by_contra! hneg
      have hpos : 0 < 1 - rho / rhoHat := by
        linarith [div_neg_of_neg_of_pos hneg hrhoHat]
      linarith [mul_neg_of_neg_of_pos hneg hpos]
    · by_contra! hgt
      have hneg : 1 - rho / rhoHat < 0 := by
        linarith [(one_lt_div hrhoHat).2 hgt]
      linarith [mul_neg_of_pos_of_neg (lt_trans hrhoHat hgt) hneg]
  · rintro ⟨h0, h1⟩
    exact mul_nonneg (mul_nonneg hv₀.le h0) (sub_nonneg.2 ((div_le_one hrhoHat).2 h1))

/-- Maximum capacity bound `greenshieldsFlux v₀ rhoHat rho ≤ v₀ * rhoHat / 4` for `0 ≤ v₀` and
`0 < rhoHat`. -/
theorem greenshieldsFlux_le_max {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀) (hrhoHat : 0 < rhoHat)
    (rho : ℝ) :
    greenshieldsFlux v₀ rhoHat rho ≤ v₀ * rhoHat / 4 := by
  have hdiff : v₀ * rhoHat / 4 - greenshieldsFlux v₀ rhoHat rho =
      (v₀ / rhoHat) * (rho - rhoHat / 2) ^ 2 := by
    rw [greenshieldsFlux_apply]
    field_simp [hrhoHat.ne']
    ring
  linarith [mul_nonneg (div_nonneg hv₀ hrhoHat.le) (sq_nonneg (rho - rhoHat / 2))]

/-- Optimal capacity flux `v₀ * rhoHat / 4` is attained at half the jam density `rhoHat / 2`. -/
theorem greenshieldsFlux_at_half_jam (v₀ : ℝ) {rhoHat : ℝ} (hrhoHat : rhoHat ≠ 0) :
    greenshieldsFlux v₀ rhoHat (rhoHat / 2) = v₀ * rhoHat / 4 := by
  rw [greenshieldsFlux_apply]
  field_simp [hrhoHat]
  ring

/-- Greenshields velocity at half the jam density equals half the free-flow speed `v₀ / 2`. -/
theorem greenshieldsVelocity_at_half_jam (v₀ : ℝ) {rhoHat : ℝ} (hrhoHat : rhoHat ≠ 0) :
    greenshieldsVelocity v₀ rhoHat (rhoHat / 2) = v₀ / 2 := by
  rw [greenshieldsVelocity_def]
  field_simp [hrhoHat]
  ring

end VelocityAndFlux

/-! ### 2. Global concavity, derivative, and smoothness of the Greenshields flux -/

section ConcavityAndSmoothness

private lemma greenshieldsFlux_convex_comb_sub {v₀ rhoHat : ℝ} (hrhoHat : rhoHat ≠ 0)
    (x y a b : ℝ) (hab : a + b = 1) :
    greenshieldsFlux v₀ rhoHat (a * x + b * y) -
      (a * greenshieldsFlux v₀ rhoHat x + b * greenshieldsFlux v₀ rhoHat y) =
      (v₀ / rhoHat) * a * b * (x - y) ^ 2 := by
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  simp only [greenshieldsFlux_apply]
  field_simp [hrhoHat]
  ring

/-- Global concavity of the Greenshields flux on `ℝ` when `0 ≤ v₀` and `0 < rhoHat`. -/
theorem concaveOn_greenshieldsFlux {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀) (hrhoHat : 0 < rhoHat) :
    ConcaveOn ℝ univ (greenshieldsFlux v₀ rhoHat) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := greenshieldsFlux_convex_comb_sub (v₀ := v₀) hrhoHat.ne' x y a b hab
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hv₀ hrhoHat.le) ha) hb)
    (sq_nonneg (x - y))]

/-- Global strict concavity of the Greenshields flux on `ℝ` when `0 < v₀` and `0 < rhoHat`. -/
theorem strictConcaveOn_greenshieldsFlux {v₀ rhoHat : ℝ} (hv₀ : 0 < v₀) (hrhoHat : 0 < rhoHat) :
    StrictConcaveOn ℝ univ (greenshieldsFlux v₀ rhoHat) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := greenshieldsFlux_convex_comb_sub (v₀ := v₀) hrhoHat.ne' x y a b hab
  linarith [mul_pos (mul_pos (mul_pos (div_pos hv₀ hrhoHat) ha) hb)
    (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))]

/-- First derivative `v₀ * (1 - 2 * rho / rhoHat)` of the Greenshields flux at `rho`. -/
theorem hasDerivAt_greenshieldsFlux (v₀ rhoHat rho : ℝ) :
    HasDerivAt (greenshieldsFlux v₀ rhoHat) (v₀ * (1 - 2 * rho / rhoHat)) rho := by
  have h1 : HasDerivAt (fun r : ℝ ↦ v₀ * r) v₀ rho := by
    simpa using (hasDerivAt_id rho).const_mul v₀
  have h2 : HasDerivAt (fun r : ℝ ↦ 1 - r / rhoHat) (-(1 / rhoHat)) rho := by
    simpa using ((hasDerivAt_id rho).div_const rhoHat).const_sub (1 : ℝ)
  convert h1.mul h2 using 1
  · ext r
    simp [greenshieldsFlux_apply, div_eq_mul_inv]
  · ring

/-- Smoothness of class `ContDiff ℝ k` of the Greenshields flux for any order `k`. -/
@[fun_prop]
theorem contDiff_greenshieldsFlux (v₀ rhoHat : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (greenshieldsFlux v₀ rhoHat) := by
  have heq : greenshieldsFlux v₀ rhoHat = fun rho : ℝ ↦ v₀ * rho * (1 - rho / rhoHat) := by
    ext rho
    exact greenshieldsFlux_apply v₀ rhoHat rho
  rw [heq]
  exact (contDiff_const.mul contDiff_id).mul (contDiff_const.sub (contDiff_id.div_const rhoHat))

end ConcavityAndSmoothness

/-! ### 3. One-dimensional LWR conservation law specialization -/

section LWRConservation

/-- Weak solution of the one-dimensional Lighthill–Whitham–Richards (LWR) conservation law
$\partial_t \rho + \partial_x(\mathcal{Q}_{v_0, \hat{\rho}}(\rho)) = 0$ on
$(0, \infty) \times \mathbb{R}$, specialized from `IsScalarConservationWeakSolution`. -/
def IsLWRWeakSolution (v₀ rhoHat : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  PaperLib.Analysis.PDE.IsScalarConservationWeakSolution (greenshieldsFlux v₀ rhoHat) ρ

/-- Definitional characterization of `IsLWRWeakSolution`. -/
theorem isLWRWeakSolution_def (v₀ rhoHat : ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsLWRWeakSolution v₀ rhoHat ρ ↔
      PaperLib.Analysis.PDE.IsScalarConservationWeakSolution (greenshieldsFlux v₀ rhoHat) ρ := by
  rfl

/-- Classical $C^1$ solution of the one-dimensional LWR conservation law
$\partial_t \rho + \partial_x(\mathcal{Q}_{v_0, \hat{\rho}}(\rho)) = 0$ on
$(0, \infty) \times \mathbb{R}$, specialized from `IsScalarConservationClassicalSolution`. -/
def IsLWRClassicalSolution (v₀ rhoHat : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  PaperLib.Analysis.PDE.IsScalarConservationClassicalSolution (greenshieldsFlux v₀ rhoHat) ρ

/-- Definitional characterization of `IsLWRClassicalSolution`. -/
theorem isLWRClassicalSolution_def (v₀ rhoHat : ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsLWRClassicalSolution v₀ rhoHat ρ ↔
      PaperLib.Analysis.PDE.IsScalarConservationClassicalSolution
        (greenshieldsFlux v₀ rhoHat) ρ := by
  rfl

/-- Every classical $C^1$ solution of the one-dimensional LWR conservation law is a weak LWR
solution. -/
theorem IsLWRClassicalSolution.isLWRWeakSolution {v₀ rhoHat : ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsLWRClassicalSolution v₀ rhoHat ρ) : IsLWRWeakSolution v₀ rhoHat ρ :=
  PaperLib.Analysis.PDE.IsScalarConservationClassicalSolution.isWeakSolution
    (contDiff_greenshieldsFlux v₀ rhoHat 1) h

/-- Any constant density profile is a classical $C^1$ solution of the one-dimensional LWR
conservation law. -/
theorem isLWRClassicalSolution_const (v₀ rhoHat c : ℝ) :
    IsLWRClassicalSolution v₀ rhoHat (fun _ _ ↦ c) :=
  PaperLib.Analysis.PDE.isScalarConservationClassicalSolution_const
    (greenshieldsFlux v₀ rhoHat) c

/-- Any constant density profile is a weak solution of the one-dimensional LWR conservation law. -/
theorem isLWRWeakSolution_const (v₀ rhoHat c : ℝ) :
    IsLWRWeakSolution v₀ rhoHat (fun _ _ ↦ c) :=
  PaperLib.Analysis.PDE.isScalarConservationWeakSolution_const
    (greenshieldsFlux v₀ rhoHat) c

/-- The time-linear density `(t, x) ↦ t` is never a classical solution of the one-dimensional LWR
conservation law. -/
theorem not_isLWRClassicalSolution_time (v₀ rhoHat : ℝ) :
    ¬ IsLWRClassicalSolution v₀ rhoHat (fun t _ ↦ t) :=
  PaperLib.Analysis.PDE.not_isScalarConservationClassicalSolution_time
    (greenshieldsFlux v₀ rhoHat)

end LWRConservation

section Examples

/- Non-vacuity and sharpness witness: for `v₀ = 1, rhoHat = 1`, peak flux `1 / 4` and velocity
`1 / 2` are attained at half jam density `1 / 2`. -/
example : greenshieldsFlux 1 1 (1 / 2) = 1 / 4 ∧ greenshieldsVelocity 1 1 (1 / 2) = 1 / 2 :=
  ⟨by simpa using greenshieldsFlux_at_half_jam 1 one_ne_zero,
    greenshieldsVelocity_at_half_jam 1 one_ne_zero⟩

/- Sharpness witness: outside `[0, rhoHat]`, the Greenshields flux becomes negative. -/
example : greenshieldsFlux 1 1 2 < 0 := by
  have hnot : ¬ (0 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 1) := by norm_num
  have hle : ¬ (0 ≤ greenshieldsFlux 1 1 2) :=
    (greenshieldsFlux_nonneg_iff one_pos one_pos 2).not.mpr hnot
  exact lt_of_not_ge hle

/- Non-vacuity witness: uniform density `1 / 2` is both a classical and a weak LWR solution. -/
example : IsLWRClassicalSolution 1 1 (fun _ _ ↦ (1 / 2 : ℝ)) ∧
    IsLWRWeakSolution 1 1 (fun _ _ ↦ (1 / 2 : ℝ)) :=
  ⟨isLWRClassicalSolution_const 1 1 (1 / 2), isLWRWeakSolution_const 1 1 (1 / 2)⟩

/- Sharpness witness: time-linear density `(t, x) ↦ t` fails to be a classical LWR solution. -/
example : ¬ IsLWRClassicalSolution 1 1 (fun t _ ↦ t) :=
  not_isLWRClassicalSolution_time 1 1

end Examples

end PaperLib.TrafficNetwork
