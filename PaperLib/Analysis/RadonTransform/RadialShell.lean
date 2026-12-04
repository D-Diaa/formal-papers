/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.RadialRecurrence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetric Interval Calculus and Archimedes Radial Shell Inversion

This module formalizes the one-dimensional inversion calculi and unit-ball radial extension
underlying three-dimensional Funk and Archimedes hat-box Radon inversion:
1. **Symmetric interval folding and left-derivative calculus**
   (`PaperLib.MeasureTheory.intervalIntegral_symm_eq_zero_to`,
   `PaperLib.MeasureTheory.derivWithin_Iic_const_mul_symm_intervalIntegral`): folding
   $\int_{-u}^u M(z)\,dz = \int_0^u (M(z) + M(-z))\,dz$ and differentiating within $(-\infty, u_0]$.
2. **Archimedes radial-shell tail integral and second-derivative inversion**
   (`PaperLib.MeasureTheory.radialShellTailIntegral`,
   `PaperLib.MeasureTheory.iteratedDeriv_two_of_intervalIntegral_eq_radialShellTailIntegral`): tail
   integral $\Psi_{S, R}(s) = 2\pi \int_s^R S(r)\,r\,dr$, improper $(s, \infty)$ reduction,
   evenness, first derivative $-2\pi S(s) s$, and second-derivative inversion
   $\Phi''(0) = -2\pi S(0)$ without differentiability of $S$ at $0$.
3. **Radial-shell primitive and truncated $\min(r, s)$ kernel identity**
   (`PaperLib.MeasureTheory.radialShellPrimitive`,
   `intervalIntegral_two_pi_mul_min_eq_intervalIntegral_radialShellTailIntegral`):
   primitive $H_{S, R}(s) = \int_0^s 2\pi S(r) r^2\,dr + s \Psi_{S, R}(s)$ and Fubini-type
   minimum kernel reduction on $[0, R]$ and $(0, \infty)$.
4. **Unit-ball hat-box radial extension and bounded compact-support integrability**
   (`PaperLib.MeasureTheory.hatBoxRadialExtension`,
   `PaperLib.MeasureTheory.integrable_hatBoxRadialExtension`,
   `PaperLib.MeasureTheory.integrable_indicator_Ioo_mul_comp_div`): proper-space compact-support
   domination, $L^1(\mathbb{R}^3)$ integrability on the open unit shell $0 < \|x\| < 1$, radial
   moment $1/3$, and cylindrical slice $L^1(\mathbb{R} \times \mathbb{R})$ integrability.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.radialShellTailIntegral`: Archimedes radial-shell tail integral
  $\Psi_{S, R}(s) = 2\pi \int_s^R S(r)\,r\,dr$.
* `PaperLib.MeasureTheory.radialShellPrimitive`: explicit primitive
  $H_{S, R}(s) = \int_0^s 2\pi S(r)\,r^2\,dr + s\,\Psi_{S, R}(s)$.
* `PaperLib.MeasureTheory.hatBoxRadialExtension`: unit-shell radial extension
  $F_g(x) = \mathbf{1}_{(0, 1)}(\|x\|)\,g(x_3 / \|x\|)$ on $\mathbb{R}^3$.

## Main results

* `intervalIntegral_symm_eq_zero_to`, `hasDerivWithinAt_const_mul_symm_intervalIntegral`,
  `derivWithin_Iic_const_mul_symm_intervalIntegral`,
  `derivWithin_Iic_one_inv_two_pi_mul_symm_intervalIntegral`: symmetric interval folding and
  left-derivative calculus at $u_0 = 1$.
* `radialShellTailIntegral_eq_two_pi_mul_radialPolyIntegral_zero`,
  `setIntegral_Ioi_eq_intervalIntegral_of_eq_zero_of_lt`,
  `radialShellTailIntegral_eq_two_pi_mul_setIntegral_Ioi`,
  `hasDerivAt_radialShellTailIntegral`, `even_radialShellTailIntegral`,
  `eq_radialShellTailIntegral_of_intervalIntegral_eq`,
  `iteratedDeriv_two_of_intervalIntegral_eq_radialShellTailIntegral`,
  `exists_not_differentiableAt_iteratedDeriv_two_radialShellTailIntegral`: tail integral calculus,
  uniqueness from nonnegative half-line integrals, second-derivative inversion at $0$, and
  non-differentiable profile sharpness.
* `hasDerivAt_radialShellPrimitive`, `intervalIntegral_radialShellTailIntegral`,
  `intervalIntegral_two_pi_mul_min_eq_intervalIntegral_radialShellTailIntegral`,
  `setIntegral_Ioi_two_pi_mul_min_eq_intervalIntegral_radialShellTailIntegral`: primitive FTC
  evaluation and truncated $\min(r, s)$ kernel identities on $[0, R]$ and $(0, \infty)$.
* `integrable_of_norm_le_of_eq_zero_of_norm_gt`, `integrable_hatBoxRadialExtension`,
  `setIntegral_Ioi_indicator_Ioo_sq`, `integrable_indicator_Ioo_mul_comp_div`,
  `not_integrable_indicator_Ioo_mul_const_one`: proper-space compact-support integrability,
  unit-ball extension $L^1$ integrability, radial moment $1/3$, cylindrical slice
  $L^1(\mathbb{R} \times \mathbb{R})$ integrability, and compact-support sharpness.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters
  7--8, ISBN 0-07-100276-6.
* S. Helgason, *The Radon Transform* (1999), Progress in Mathematics 5, Chapter I, Sections 1--2.

## Tags

radon transform, funk transform, radial shell, interval integral, archimedes hat-box
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section SymmetricIntervalFTC

open intervalIntegral
open scoped Topology

/-- Symmetric interval integral folding: for continuous $M : \mathbb{R} \to \mathbb{R}$ and
$u \in \mathbb{R}$, $\int_{-u}^u M(z)\,dz = \int_0^u (M(z) + M(-z))\,dz$. -/
theorem intervalIntegral_symm_eq_zero_to {M : ℝ → ℝ} (hM : Continuous M) (u : ℝ) :
    (∫ z in -u..u, M z) = ∫ z in (0 : ℝ)..u, (M z + M (-z)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hM.intervalIntegrable (-u) 0)
    (hM.intervalIntegrable 0 u)]
  have hrefl : (∫ z in -u..(0 : ℝ), M z) = ∫ z in (0 : ℝ)..u, M (-z) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg M (a := 0) (b := u)).symm
  have hneg : Continuous fun z : ℝ ↦ M (-z) := hM.comp continuous_neg
  rw [hrefl, ← intervalIntegral.integral_add (hneg.intervalIntegrable 0 u)
    (hM.intervalIntegrable 0 u)]
  exact intervalIntegral.integral_congr fun z _ ↦ add_comm (M (-z)) (M z)

/-- Two-sided derivative $\frac{d}{du}\bigl(c \int_{-u}^u M(z)\,dz\bigr)\big|_{u = u_0} =
c(M(u_0) + M(-u_0))$ for continuous $M : \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_const_mul_symm_intervalIntegral {M : ℝ → ℝ} (hM : Continuous M) (c u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * ∫ z in -u..u, M z) (c * (M u₀ + M (-u₀))) u₀ := by
  have hsum : Continuous fun z : ℝ ↦ M z + M (-z) := hM.add (hM.comp continuous_neg)
  have hftc : HasDerivAt (fun u : ℝ ↦ ∫ z in (0 : ℝ)..u, (M z + M (-z)))
      (M u₀ + M (-u₀)) u₀ :=
    intervalIntegral.integral_hasDerivAt_right (hsum.intervalIntegrable 0 u₀)
      (hsum.stronglyMeasurableAtFilter volume (𝓝 u₀)) hsum.continuousAt
  rw [show (fun u : ℝ ↦ c * ∫ z in -u..u, M z) =
    fun u : ℝ ↦ c * ∫ z in (0 : ℝ)..u, (M z + M (-z)) from
      funext fun u ↦ congrArg (c * ·) (intervalIntegral_symm_eq_zero_to hM u)]
  exact hftc.const_mul c

/-- Left-hand derivative `HasDerivWithinAt` on $(-\infty, u_0]$ for
$u \mapsto c \int_{-u}^u M(z)\,dz$ when $M$ is continuous on $\mathbb{R}$. -/
theorem hasDerivWithinAt_const_mul_symm_intervalIntegral {M : ℝ → ℝ} (hM : Continuous M)
    (c u₀ : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ c * ∫ z in -u..u, M z) (c * (M u₀ + M (-u₀)))
      (Set.Iic u₀) u₀ :=
  (hasDerivAt_const_mul_symm_intervalIntegral hM c u₀).hasDerivWithinAt

/-- Left-hand `derivWithin` evaluation on $(-\infty, u_0]$ for
$u \mapsto c \int_{-u}^u M(z)\,dz$ when $M$ is continuous on $\mathbb{R}$. -/
theorem derivWithin_Iic_const_mul_symm_intervalIntegral {M : ℝ → ℝ} (hM : Continuous M)
    (c u₀ : ℝ) :
    derivWithin (fun u : ℝ ↦ c * ∫ z in -u..u, M z) (Set.Iic u₀) u₀ =
      c * (M u₀ + M (-u₀)) :=
  (hasDerivWithinAt_const_mul_symm_intervalIntegral hM c u₀).derivWithin
    (uniqueDiffWithinAt_Iic u₀)

/-- Normalized Funk-inversion left-hand derivative at $u_0 = 1$ within $(-\infty, 1]$:
$\frac{d}{du}\big|_{u=1,\,u \le 1} \bigl((2\pi)^{-1}(\pi \int_{-u}^u M(z)\,dz)\bigr) =
(M(1) + M(-1)) / 2$. -/
theorem derivWithin_Iic_one_inv_two_pi_mul_symm_intervalIntegral {M : ℝ → ℝ}
    (hM : Continuous M) :
    derivWithin (fun u : ℝ ↦ (2 * Real.pi)⁻¹ * (Real.pi * ∫ z in -u..u, M z))
        (Set.Iic 1) 1 =
      (M 1 + M (-1)) / 2 := by
  have hfun : (fun u : ℝ ↦ (2 * Real.pi)⁻¹ * (Real.pi * ∫ z in -u..u, M z)) =
      fun u : ℝ ↦ (2 : ℝ)⁻¹ * ∫ z in -u..u, M z := by
    ext u
    field_simp [Real.pi_ne_zero]
  rw [hfun, derivWithin_Iic_const_mul_symm_intervalIntegral hM (2 : ℝ)⁻¹ 1]
  ring

end SymmetricIntervalFTC

section RadialShellTailInversion

open intervalIntegral
open scoped Topology

/-- The Archimedes radial-shell tail integral $\Psi_{S, R}(s) = 2\pi \int_s^R S(r)\,r\,dr$. -/
@[expose] noncomputable def radialShellTailIntegral (S : ℝ → ℝ) (R s : ℝ) : ℝ :=
  2 * Real.pi * ∫ r in s..R, S r * r

/-- Function-level unfolding of `PaperLib.MeasureTheory.radialShellTailIntegral`. -/
lemma radialShellTailIntegral_def (S : ℝ → ℝ) (R : ℝ) :
    radialShellTailIntegral S R = fun s ↦ 2 * Real.pi * ∫ r in s..R, S r * r := rfl

/-- Pointwise evaluation $\Psi_{S, R}(s) = 2\pi \int_s^R S(r)\,r\,dr$ of
`radialShellTailIntegral`. -/
theorem radialShellTailIntegral_apply (S : ℝ → ℝ) (R s : ℝ) :
    radialShellTailIntegral S R s = 2 * Real.pi * ∫ r in s..R, S r * r := rfl

/-- At the upper truncation endpoint $s = R$, `radialShellTailIntegral` vanishes. -/
@[simp, grind =]
theorem radialShellTailIntegral_self (S : ℝ → ℝ) (R : ℝ) :
    radialShellTailIntegral S R R = 0 := by
  simp [radialShellTailIntegral_apply]

/-- Bridge $\Psi_{S, R}(s) = 2\pi\,\Psi_0(S, R, s)$ to the zeroth polynomial-weighted radial
integral `radialPolyIntegral`. -/
theorem radialShellTailIntegral_eq_two_pi_mul_radialPolyIntegral_zero
    (S : ℝ → ℝ) (R s : ℝ) :
    radialShellTailIntegral S R s = 2 * Real.pi * radialPolyIntegral S R 0 s := by
  rw [radialShellTailIntegral_apply, radialPolyIntegral_apply]
  simp

/-- Improper half-line integral reduction $\int_{(s, \infty)} h(r)\,dr = \int_s^R h(r)\,dr$ when
$h$ is integrable on $(s, R]$, vanishes on $(R, \infty)$, and $s \le R$. -/
theorem setIntegral_Ioi_eq_intervalIntegral_of_eq_zero_of_lt {h : ℝ → ℝ} {s R : ℝ}
    (hint : IntegrableOn h (Set.Ioc s R)) (hsupp : ∀ r : ℝ, R < r → h r = 0) (hsR : s ≤ R) :
    (∫ r in Set.Ioi s, h r) = ∫ r in s..R, h r := by
  have hdisj : Disjoint (Set.Ioc s R) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ not_lt_of_ge hr₁.2 hr₂
  have hint_tail : IntegrableOn h (Set.Ioi R) := by
    refine (integrableOn_zero (s := Set.Ioi R)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    exact (hsupp r hr).symm
  have hzero_tail : (∫ r in Set.Ioi R, h r) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hsupp r hr
  rw [← Set.Ioc_union_Ioi_eq_Ioi hsR,
    setIntegral_union hdisj measurableSet_Ioi hint hint_tail, hzero_tail, add_zero,
    intervalIntegral.integral_of_le hsR]

/-- Improper half-line representation $\Psi_{S, R}(s) = 2\pi \int_{(s, \infty)} S(r)\,r\,dr$ for
continuous $S$ vanishing above $R$ with $s \le R$. -/
theorem radialShellTailIntegral_eq_two_pi_mul_setIntegral_Ioi {S : ℝ → ℝ} {R s : ℝ}
    (hS : Continuous S) (hsupp : ∀ r : ℝ, R < r → S r = 0) (hsR : s ≤ R) :
    radialShellTailIntegral S R s = 2 * Real.pi * ∫ r in Set.Ioi s, S r * r := by
  have hint : IntegrableOn (fun r : ℝ ↦ S r * r) (Set.Ioc s R) :=
    ((hS.mul continuous_id).intervalIntegrable s R).1
  rw [radialShellTailIntegral_apply,
    setIntegral_Ioi_eq_intervalIntegral_of_eq_zero_of_lt hint
      (fun r hr ↦ by rw [hsupp r hr, zero_mul]) hsR]

/-- First derivative $\Psi'_{S, R}(s) = -2\pi\,S(s)\,s$ of `radialShellTailIntegral` for continuous
$S$. -/
theorem hasDerivAt_radialShellTailIntegral {S : ℝ → ℝ} (hS : Continuous S) (R s : ℝ) :
    HasDerivAt (radialShellTailIntegral S R) (-2 * Real.pi * S s * s) s := by
  rw [funext (radialShellTailIntegral_eq_two_pi_mul_radialPolyIntegral_zero S R)]
  convert (hasDerivAt_radialPolyIntegral_zero hS R s).const_mul (2 * Real.pi) using 1
  ring

/-- Pointwise `deriv` formula `deriv (radialShellTailIntegral S R) s = -2 * π * S s * s` for
continuous $S$. -/
theorem deriv_radialShellTailIntegral {S : ℝ → ℝ} (hS : Continuous S) (R s : ℝ) :
    deriv (radialShellTailIntegral S R) s = -2 * Real.pi * S s * s :=
  (hasDerivAt_radialShellTailIntegral hS R s).deriv

/-- Continuity of `radialShellTailIntegral S R` on $\mathbb{R}$ when $S$ is continuous. -/
@[fun_prop]
theorem continuous_radialShellTailIntegral {S : ℝ → ℝ} (hS : Continuous S) (R : ℝ) :
    Continuous (radialShellTailIntegral S R) :=
  Differentiable.continuous fun s ↦ (hasDerivAt_radialShellTailIntegral hS R s).differentiableAt

/-- Reflection symmetry $\Psi_{S, R}(-s) = \Psi_{S, R}(s)$ when $S$ is continuous and even. -/
theorem radialShellTailIntegral_neg {S : ℝ → ℝ} (hS : Continuous S) (heven : Function.Even S)
    (R s : ℝ) :
    radialShellTailIntegral S R (-s) = radialShellTailIntegral S R s := by
  rw [radialShellTailIntegral_eq_two_pi_mul_radialPolyIntegral_zero,
    radialShellTailIntegral_eq_two_pi_mul_radialPolyIntegral_zero,
    even_radialPolyIntegral hS heven R 0 s]

/-- Evenness of `radialShellTailIntegral S R` when $S$ is continuous and even. -/
theorem even_radialShellTailIntegral {S : ℝ → ℝ} (hS : Continuous S) (heven : Function.Even S)
    (R : ℝ) :
    Function.Even (radialShellTailIntegral S R) :=
  radialShellTailIntegral_neg hS heven R

/-- Oddness of the origin-anchored interval integral $\int_0^{-s} \Phi(t)\,dt =
-\int_0^s \Phi(t)\,dt$ for any even function $\Phi : \mathbb{R} \to \mathbb{R}$. -/
theorem intervalIntegral_zero_neg_of_even {Φ : ℝ → ℝ} (heven : Function.Even Φ) (s : ℝ) :
    (∫ t in (0 : ℝ)..(-s), Φ t) = -∫ t in (0 : ℝ)..s, Φ t := by
  have hcomp : (∫ t in (0 : ℝ)..s, Φ (-t)) = ∫ t in (-s)..(0 : ℝ), Φ t := by
    simpa only [neg_zero] using intervalIntegral.integral_comp_neg Φ (a := 0) (b := s)
  rw [show (fun t : ℝ ↦ Φ (-t)) = Φ from funext heven] at hcomp
  rw [intervalIntegral.integral_symm (-s) (0 : ℝ), ← hcomp]

/-- Uniqueness of continuous even functions from nonnegative half-line integrals: if continuous even
functions $\Phi, \Psi : \mathbb{R} \to \mathbb{R}$ satisfy
$\int_0^s \Phi(t)\,dt = \int_0^s \Psi(t)\,dt$ for all $s \ge 0$, then $\Phi(s) = \Psi(s)$ for all
$s \in \mathbb{R}$. -/
theorem eq_of_even_of_intervalIntegral_eq_of_nonneg {Φ Ψ : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hΦ_even : Function.Even Φ) (hΨ_even : Function.Even Ψ)
    (h_int : ∀ s : ℝ, 0 ≤ s → (∫ t in (0 : ℝ)..s, Φ t) = ∫ t in (0 : ℝ)..s, Ψ t)
    (s : ℝ) :
    Φ s = Ψ s := by
  have hall : ∀ u : ℝ, (∫ t in (0 : ℝ)..u, Φ t) = ∫ t in (0 : ℝ)..u, Ψ t := fun u ↦ by
    rcases le_or_gt 0 u with hu | hu
    · exact h_int u hu
    · have hneg : 0 ≤ -u := by linarith
      calc
        (∫ t in (0 : ℝ)..u, Φ t) = -(∫ t in (0 : ℝ)..(-u), Φ t) := by
          simpa only [neg_neg] using intervalIntegral_zero_neg_of_even hΦ_even (-u)
        _ = -(∫ t in (0 : ℝ)..(-u), Ψ t) := by rw [h_int (-u) hneg]
        _ = ∫ t in (0 : ℝ)..u, Ψ t := by
          simpa only [neg_neg] using (intervalIntegral_zero_neg_of_even hΨ_even (-u)).symm
  have hdΦ : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Φ t) (Φ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hΦ.intervalIntegrable 0 s)
      (hΦ.stronglyMeasurableAtFilter volume (𝓝 s)) hΦ.continuousAt
  have hdΨ : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Ψ t) (Ψ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hΨ.intervalIntegrable 0 s)
      (hΨ.stronglyMeasurableAtFilter volume (𝓝 s)) hΨ.continuousAt
  rw [funext hall] at hdΦ
  exact hdΦ.unique hdΨ

/-- Pointwise radial-shell identification $\Phi(s) = \Psi_{S, R}(s)$ on all of $\mathbb{R}$ from
equality of nonnegative half-line integrals $\int_0^s \Phi = \int_0^s \Psi_{S, R}$ ($s \ge 0$). -/
theorem eq_radialShellTailIntegral_of_intervalIntegral_eq {Φ S : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΦ_even : Function.Even Φ)
    (hS : Continuous S) (hS_even : Function.Even S) {R : ℝ}
    (h_int : ∀ s : ℝ, 0 ≤ s →
      (∫ t in (0 : ℝ)..s, Φ t) = ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t)
    (s : ℝ) :
    Φ s = radialShellTailIntegral S R s :=
  eq_of_even_of_intervalIntegral_eq_of_nonneg hΦ (continuous_radialShellTailIntegral hS R)
    hΦ_even (even_radialShellTailIntegral hS hS_even R) h_int s

/-- First-derivative radial-shell formula `HasDerivAt Φ (-2 * π * S s * s) s` when continuous even
$\Phi$ and $S$ have equal half-line integrals on $[0, s]$. -/
theorem hasDerivAt_of_intervalIntegral_eq_radialShellTailIntegral {Φ S : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΦ_even : Function.Even Φ)
    (hS : Continuous S) (hS_even : Function.Even S) {R : ℝ}
    (h_int : ∀ s : ℝ, 0 ≤ s →
      (∫ t in (0 : ℝ)..s, Φ t) = ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t)
    (s : ℝ) :
    HasDerivAt Φ (-2 * Real.pi * S s * s) s := by
  rw [funext (eq_radialShellTailIntegral_of_intervalIntegral_eq hΦ hΦ_even hS hS_even h_int)]
  exact hasDerivAt_radialShellTailIntegral hS R s

/-- Pointwise `deriv` formula $\Phi'(s) = -2\pi\,S(s)\,s$ from equality of nonnegative half-line
integrals. -/
theorem deriv_of_intervalIntegral_eq_radialShellTailIntegral {Φ S : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΦ_even : Function.Even Φ)
    (hS : Continuous S) (hS_even : Function.Even S) {R : ℝ}
    (h_int : ∀ s : ℝ, 0 ≤ s →
      (∫ t in (0 : ℝ)..s, Φ t) = ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t)
    (s : ℝ) :
    deriv Φ s = -2 * Real.pi * S s * s :=
  (hasDerivAt_of_intervalIntegral_eq_radialShellTailIntegral hΦ hΦ_even hS hS_even h_int s).deriv

/-- Origin product derivative: if $g : \mathbb{R} \to \mathbb{R}$ is continuous at $0$ (not
necessarily differentiable at $0$), then $s \mapsto g(s)\,s$ has derivative $g(0)$ at $0$. -/
theorem hasDerivAt_mul_self_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun s : ℝ ↦ g s * s) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  simp only [smul_eq_mul, zero_add, mul_zero, sub_zero]
  field_simp [ht0]

/-- Second derivative `HasDerivAt (deriv (radialShellTailIntegral S R)) (-2 * π * S 0) 0` at the
origin for continuous $S$ without assuming differentiability of $S$ at $0$. -/
theorem hasDerivAt_deriv_radialShellTailIntegral_zero {S : ℝ → ℝ} (hS : Continuous S) (R : ℝ) :
    HasDerivAt (deriv (radialShellTailIntegral S R)) (-2 * Real.pi * S 0) 0 := by
  rw [funext (deriv_radialShellTailIntegral hS R)]
  exact hasDerivAt_mul_self_zero ((continuous_const.mul hS).continuousAt)

/-- Pointwise second derivative `deriv (deriv (radialShellTailIntegral S R)) 0 = -2 * π * S 0` for
continuous $S$. -/
theorem deriv_deriv_radialShellTailIntegral_zero {S : ℝ → ℝ} (hS : Continuous S) (R : ℝ) :
    deriv (deriv (radialShellTailIntegral S R)) 0 = -2 * Real.pi * S 0 :=
  (hasDerivAt_deriv_radialShellTailIntegral_zero hS R).deriv

/-- Second `iteratedDeriv` evaluation $\Psi''_{S, R}(0) = -2\pi\,S(0)$ for continuous $S$. -/
theorem iteratedDeriv_two_radialShellTailIntegral_zero {S : ℝ → ℝ} (hS : Continuous S) (R : ℝ) :
    iteratedDeriv 2 (radialShellTailIntegral S R) 0 = -2 * Real.pi * S 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_radialShellTailIntegral_zero hS R

/-- Archimedes second-derivative inversion `HasDerivAt (deriv Φ) (-2 * π * S 0) 0` at the origin
for continuous even $\Phi$ and $S$ with matching nonnegative half-line integrals. -/
theorem hasDerivAt_deriv_of_intervalIntegral_eq_radialShellTailIntegral {Φ S : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΦ_even : Function.Even Φ)
    (hS : Continuous S) (hS_even : Function.Even S) {R : ℝ}
    (h_int : ∀ s : ℝ, 0 ≤ s →
      (∫ t in (0 : ℝ)..s, Φ t) = ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t) :
    HasDerivAt (deriv Φ) (-2 * Real.pi * S 0) 0 := by
  rw [funext (deriv_of_intervalIntegral_eq_radialShellTailIntegral hΦ hΦ_even hS hS_even h_int)]
  exact hasDerivAt_mul_self_zero ((continuous_const.mul hS).continuousAt)

/-- Archimedes second-derivative inversion `deriv (deriv Φ) 0 = -2 * π * S 0` at the origin. -/
theorem deriv_deriv_of_intervalIntegral_eq_radialShellTailIntegral {Φ S : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΦ_even : Function.Even Φ)
    (hS : Continuous S) (hS_even : Function.Even S) {R : ℝ}
    (h_int : ∀ s : ℝ, 0 ≤ s →
      (∫ t in (0 : ℝ)..s, Φ t) = ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t) :
    deriv (deriv Φ) 0 = -2 * Real.pi * S 0 :=
  (hasDerivAt_deriv_of_intervalIntegral_eq_radialShellTailIntegral
    hΦ hΦ_even hS hS_even h_int).deriv

/-- Archimedes second-derivative inversion `iteratedDeriv 2 Φ 0 = -2 * π * S 0` at the origin. -/
theorem iteratedDeriv_two_of_intervalIntegral_eq_radialShellTailIntegral {Φ S : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΦ_even : Function.Even Φ)
    (hS : Continuous S) (hS_even : Function.Even S) {R : ℝ}
    (h_int : ∀ s : ℝ, 0 ≤ s →
      (∫ t in (0 : ℝ)..s, Φ t) = ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t) :
    iteratedDeriv 2 Φ 0 = -2 * Real.pi * S 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_of_intervalIntegral_eq_radialShellTailIntegral hΦ hΦ_even hS hS_even h_int

/-- Non-vacuity witness: the continuous even profile $S(r) = |r| + 1$ is not differentiable at $0$,
yet its radial-shell tail integral is twice differentiable at $0$ with
$\Psi''_{S, 1}(0) = -2\pi$. -/
theorem exists_not_differentiableAt_iteratedDeriv_two_radialShellTailIntegral :
    ∃ S : ℝ → ℝ, Continuous S ∧ Function.Even S ∧ ¬ DifferentiableAt ℝ S 0 ∧
      iteratedDeriv 2 (radialShellTailIntegral S 1) 0 = -2 * Real.pi := by
  refine ⟨fun r : ℝ ↦ |r| + 1, by fun_prop, fun r ↦ by simp [abs_neg], ?_, ?_⟩
  · exact fun hd ↦ not_differentiableAt_abs_zero (by simpa using hd.sub_const (1 : ℝ))
  · rw [iteratedDeriv_two_radialShellTailIntegral_zero (by fun_prop) 1]
    simp

end RadialShellTailInversion

section RadialShellPrimitive

open intervalIntegral
open scoped Topology

/-- Explicit primitive $H_{S, R}(s) = \int_0^s 2\pi S(r)\,r^2\,dr + s\,\Psi_{S, R}(s)$ of the
Archimedes radial-shell tail integral `radialShellTailIntegral`. -/
@[expose] noncomputable def radialShellPrimitive (S : ℝ → ℝ) (R s : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..s, 2 * Real.pi * S r * r ^ 2) + s * radialShellTailIntegral S R s

/-- Function-level unfolding of `PaperLib.MeasureTheory.radialShellPrimitive`. -/
lemma radialShellPrimitive_def (S : ℝ → ℝ) (R : ℝ) :
    radialShellPrimitive S R =
      fun s ↦ (∫ r in (0 : ℝ)..s, 2 * Real.pi * S r * r ^ 2) + s * radialShellTailIntegral S R s :=
  rfl

/-- Pointwise evaluation of `radialShellPrimitive`. -/
theorem radialShellPrimitive_apply (S : ℝ → ℝ) (R s : ℝ) :
    radialShellPrimitive S R s =
      (∫ r in (0 : ℝ)..s, 2 * Real.pi * S r * r ^ 2) + s * radialShellTailIntegral S R s := rfl

/-- At $s = 0$, the radial-shell primitive vanishes: $H_{S, R}(0) = 0$. -/
@[simp, grind =]
theorem radialShellPrimitive_zero (S : ℝ → ℝ) (R : ℝ) :
    radialShellPrimitive S R 0 = 0 := by
  simp [radialShellPrimitive_apply]

/-- Derivative $H'_{S, R}(s) = \Psi_{S, R}(s)$ of `radialShellPrimitive` for continuous $S$. -/
theorem hasDerivAt_radialShellPrimitive {S : ℝ → ℝ} (hS : Continuous S) (R s : ℝ) :
    HasDerivAt (radialShellPrimitive S R) (radialShellTailIntegral S R s) s := by
  have hcont : Continuous fun r : ℝ ↦ 2 * Real.pi * S r * r ^ 2 := by fun_prop
  have hd1 : HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, 2 * Real.pi * S r * r ^ 2)
      (2 * Real.pi * S s * s ^ 2) s :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * radialShellTailIntegral S R t)
      (1 * radialShellTailIntegral S R s + s * (-2 * Real.pi * S s * s)) s :=
    (hasDerivAt_id s).mul (hasDerivAt_radialShellTailIntegral hS R s)
  rw [radialShellPrimitive_def]
  convert hd1.add hd2 using 1
  ring

/-- Pointwise `deriv` formula `deriv (radialShellPrimitive S R) s = radialShellTailIntegral S R s`
for continuous $S$. -/
theorem deriv_radialShellPrimitive {S : ℝ → ℝ} (hS : Continuous S) (R s : ℝ) :
    deriv (radialShellPrimitive S R) s = radialShellTailIntegral S R s :=
  (hasDerivAt_radialShellPrimitive hS R s).deriv

/-- Fundamental Theorem of Calculus evaluation $\int_0^s \Psi_{S, R}(t)\,dt = H_{S, R}(s)$ for
continuous $S$. -/
theorem intervalIntegral_radialShellTailIntegral {S : ℝ → ℝ} (hS : Continuous S) (R s : ℝ) :
    (∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t) = radialShellPrimitive S R s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_radialShellPrimitive hS R t)
    ((continuous_radialShellTailIntegral hS R).intervalIntegrable 0 s),
    radialShellPrimitive_zero, sub_zero]

/-- Truncated minimum-kernel identity $\int_0^R 2\pi S(r)\,r \min(r, s)\,dr =
\int_0^s \Psi_{S, R}(t)\,dt$ for continuous $S$ supported below $R$ and $s \ge 0$. -/
theorem intervalIntegral_two_pi_mul_min_eq_intervalIntegral_radialShellTailIntegral
    {S : ℝ → ℝ} (hS : Continuous S) {R s : ℝ}
    (hsupp : ∀ r : ℝ, R < r → S r = 0) (hs : 0 ≤ s) :
    (∫ r in (0 : ℝ)..R, 2 * Real.pi * S r * r * min r s) =
      ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t := by
  have hcont : Continuous fun r : ℝ ↦ 2 * Real.pi * S r * r * min r s := by fun_prop
  rw [intervalIntegral_radialShellTailIntegral hS R s, radialShellPrimitive_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
      (hcont.intervalIntegrable s R)]
  have hfirst : (∫ r in (0 : ℝ)..s, 2 * Real.pi * S r * r * min r s) =
      ∫ r in (0 : ℝ)..s, 2 * Real.pi * S r * r ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs] at hr
    rw [min_eq_left hr.2]
    ring
  have hsecond : (∫ r in s..R, 2 * Real.pi * S r * r * min r s) =
      s * radialShellTailIntegral S R s := by
    rw [radialShellTailIntegral_apply]
    have hmul : s * (2 * Real.pi * ∫ r in s..R, S r * r) =
        ∫ r in s..R, (2 * Real.pi * s) * (S r * r) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hmul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
    rcases le_or_gt s R with hsR | hRs
    · rw [Set.uIoc_of_le hsR] at hr
      rw [min_eq_right hr.1.le]
      ring
    · rw [Set.uIoc_of_ge hRs.le] at hr
      rw [hsupp r hr.1]
      ring
  rw [hfirst, hsecond]

/-- Improper half-line minimum-kernel identity $\int_{(0, \infty)} 2\pi S(r)\,r \min(r, s)\,dr =
\int_0^s \Psi_{S, R}(t)\,dt$ for continuous $S$ supported below $R \ge 0$ and $s \ge 0$. -/
theorem setIntegral_Ioi_two_pi_mul_min_eq_intervalIntegral_radialShellTailIntegral
    {S : ℝ → ℝ} (hS : Continuous S) {R s : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ r : ℝ, R < r → S r = 0) (hs : 0 ≤ s) :
    (∫ r in Set.Ioi (0 : ℝ), 2 * Real.pi * S r * r * min r s) =
      ∫ t in (0 : ℝ)..s, radialShellTailIntegral S R t := by
  have hint : IntegrableOn (fun r : ℝ ↦ 2 * Real.pi * S r * r * min r s) (Set.Ioc 0 R) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ 2 * Real.pi * S r * r * min r s).intervalIntegrable
      0 R).1
  rw [setIntegral_Ioi_eq_intervalIntegral_of_eq_zero_of_lt hint
    (fun r hr ↦ by rw [hsupp r hr]; ring) hR]
  exact intervalIntegral_two_pi_mul_min_eq_intervalIntegral_radialShellTailIntegral hS hsupp hs

end RadialShellPrimitive

section HatBoxRadialExtension

/-- The Archimedes hat-box radial extension $F_g(x) = \mathbf{1}_{(0, 1)}(\|x\|)\,g(x_3 / \|x\|)$
on the open unit shell $\{x \in \mathbb{R}^3 \mid 0 < \|x\| < 1\}$. -/
@[expose] noncomputable def hatBoxRadialExtension (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Set.indicator {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Set.Ioo (0 : ℝ) 1}
    (fun x ↦ g (x 2 / ‖x‖)) x

/-- Function-level unfolding of `PaperLib.MeasureTheory.hatBoxRadialExtension`. -/
lemma hatBoxRadialExtension_def (g : ℝ → ℝ) :
    hatBoxRadialExtension g =
      Set.indicator {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Set.Ioo (0 : ℝ) 1}
        (fun x ↦ g (x 2 / ‖x‖)) := rfl

/-- Pointwise evaluation of `hatBoxRadialExtension`. -/
theorem hatBoxRadialExtension_apply (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hatBoxRadialExtension g x =
      Set.indicator {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Set.Ioo (0 : ℝ) 1}
        (fun x ↦ g (x 2 / ‖x‖)) x := rfl

/-- At the origin $x = 0$, `hatBoxRadialExtension` vanishes since $\|0\| = 0 \notin (0, 1)$. -/
@[simp, grind =]
theorem hatBoxRadialExtension_zero (g : ℝ → ℝ) :
    hatBoxRadialExtension g 0 = 0 := by
  simp [hatBoxRadialExtension_apply]

/-- Equivalent norm-indicator representation $F_g(x) =
\mathbf{1}_{(0, 1)}(\|x\|)\,g(x_3 / \|x\|)$. -/
theorem hatBoxRadialExtension_eq_indicator_norm (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hatBoxRadialExtension g x = (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ g (x 2 / ‖x‖)) ‖x‖ := by
  rw [hatBoxRadialExtension_apply]
  by_cases hx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1
  · have hx' : x ∈ {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ∈ Set.Ioo (0 : ℝ) 1} := hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
  · have hx' : x ∉ {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ∈ Set.Ioo (0 : ℝ) 1} := hx
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

/-- Inside the open unit shell $0 < \|x\| < 1$, `hatBoxRadialExtension g x = g (x 2 / ‖x‖)`. -/
theorem hatBoxRadialExtension_of_mem_Ioo (g : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1) :
    hatBoxRadialExtension g x = g (x 2 / ‖x‖) :=
  Set.indicator_of_mem (s := {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ∈ Set.Ioo (0 : ℝ) 1}) hx _

/-- Outside the open unit shell $0 < \|x\| < 1$, `hatBoxRadialExtension g x = 0`. -/
theorem hatBoxRadialExtension_of_notMem_Ioo (g : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ∉ Set.Ioo (0 : ℝ) 1) :
    hatBoxRadialExtension g x = 0 :=
  Set.indicator_of_notMem (s := {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ∈ Set.Ioo (0 : ℝ) 1}) hx _

/-- General bounded compact-support integrability criterion: on any proper normed space $E$ with
open sets measurable and $\mu$ finite on compact sets, every measurable $F : E \to \mathbb{R}$
bounded by $M$ and vanishing outside $\{y \in E \mid \|y\| \le B\}$ is $\mu$-integrable. -/
theorem integrable_of_norm_le_of_eq_zero_of_norm_gt
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {F : E → ℝ} (hF_meas : Measurable F) {M B : ℝ}
    (hF_bdd : ∀ y : E, ‖F y‖ ≤ M) (hF_supp : ∀ y : E, B < ‖y‖ → F y = 0) :
    Integrable F μ := by
  have hlt : μ (Metric.closedBall (0 : E) B) < ⊤ :=
    (isCompact_closedBall (0 : E) B).measure_lt_top
  have hdom : Integrable (Set.indicator (Metric.closedBall (0 : E) B) (fun _ ↦ M)) μ :=
    (integrableOn_const (hs := hlt.ne)).integrable_indicator measurableSet_closedBall
  refine hdom.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : E) B
  · rw [Set.indicator_of_mem hy]
    exact hF_bdd y
  · have hgt : B < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    rw [Set.indicator_of_notMem hy, hF_supp y hgt, norm_zero]

/-- Measurability of `hatBoxRadialExtension g` on $\mathbb{R}^3$ for measurable
$g : \mathbb{R} \to \mathbb{R}$. -/
@[fun_prop]
theorem measurable_hatBoxRadialExtension {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (hatBoxRadialExtension g) := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Set.Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage continuous_norm.measurable
  have hcoord : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 / ‖x‖ :=
    (Continuous.measurable (PiLp.continuous_apply 2 _ 2)).div continuous_norm.measurable
  exact (hg.comp hcoord).indicator hs

/-- Uniform bound $\|F_g(x)\| \le M$ on $\mathbb{R}^3$ when $\|g(c)\| \le M$ for all
$c \in \mathbb{R}$. -/
theorem norm_hatBoxRadialExtension_le {g : ℝ → ℝ} {M : ℝ} (hM : ∀ c : ℝ, ‖g c‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖hatBoxRadialExtension g x‖ ≤ M := by
  by_cases hx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1
  · rw [hatBoxRadialExtension_of_mem_Ioo g hx]
    exact hM (x 2 / ‖x‖)
  · rw [hatBoxRadialExtension_of_notMem_Ioo g hx, norm_zero]
    exact (norm_nonneg (g 0)).trans (hM 0)

/-- Vanishing $F_g(x) = 0$ outside the closed unit ball ($\|x\| > 1$). -/
theorem hatBoxRadialExtension_eq_zero_of_one_lt_norm (g : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 1 < ‖x‖) :
    hatBoxRadialExtension g x = 0 :=
  hatBoxRadialExtension_of_notMem_Ioo g fun hmem ↦ not_lt_of_ge hmem.2.le hx

/-- Lebesgue integrability of `hatBoxRadialExtension g` on $\mathbb{R}^3$ for bounded measurable
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem integrable_hatBoxRadialExtension {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ c : ℝ, ‖g c‖ ≤ M) :
    Integrable (hatBoxRadialExtension g) volume :=
  integrable_of_norm_le_of_eq_zero_of_norm_gt (measurable_hatBoxRadialExtension hg)
    (norm_hatBoxRadialExtension_le hM)
    (fun x hx ↦ hatBoxRadialExtension_eq_zero_of_one_lt_norm g (x := x) hx)

/-- Unit-shell radial moment $\int_{(0, \infty)} \mathbf{1}_{(0, 1)}(r)\,r^2\,dr = 1 / 3$. -/
theorem setIntegral_Ioi_indicator_Ioo_sq :
    (∫ r in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦ r ^ 2) r) = 1 / 3 := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hr.1
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

/-- Two-dimensional cylindrical slice integrability: if $g : \mathbb{R} \to \mathbb{R}$ is
measurable, bounded by $M$, and supported in $(-1, 1)$ ($g(c) = 0$ for $|c| \ge 1$), then
$(z, r) \mapsto \mathbf{1}_{(0, 1)}(r)\,r\,g(z / r)$ is Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_indicator_Ioo_mul_comp_div {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ c : ℝ, ‖g c‖ ≤ M) (hsupp : ∀ c : ℝ, 1 ≤ |c| → g c = 0) :
    Integrable
      (fun p : ℝ × ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦ r * g (p.1 / r)) p.2)
      volume := by
  have hfun : (fun p : ℝ × ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦ r * g (p.1 / r)) p.2) =
      Set.indicator {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) 1}
        (fun p : ℝ × ℝ ↦ p.2 * g (p.1 / p.2)) := by
    ext p
    by_cases hp : p.2 ∈ Set.Ioo (0 : ℝ) 1
    · have hp' : p ∈ {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1} := hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
    · have hp' : p ∉ {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1} := hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [hfun]
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage measurable_snd
  have hmeas : Measurable (Set.indicator {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) 1}
      (fun p : ℝ × ℝ ↦ p.2 * g (p.1 / p.2))) :=
    (measurable_snd.mul (hg.comp (measurable_fst.div measurable_snd))).indicator hs
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  refine integrable_of_norm_le_of_eq_zero_of_norm_gt (M := M) (B := 1) hmeas
    (fun p ↦ ?_) (fun p hp ↦ ?_)
  · by_cases hmem : p ∈ {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1}
    · rw [Set.indicator_of_mem hmem, norm_mul, Real.norm_of_nonneg hmem.1.le]
      calc
        p.2 * ‖g (p.1 / p.2)‖ ≤ 1 * M :=
          mul_le_mul hmem.2.le (hM (p.1 / p.2)) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact hM_nonneg
  · by_cases hmem : p ∈ {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1}
    · rw [Set.indicator_of_mem hmem]
      have hmax : 1 < max |p.1| |p.2| := by simpa [Prod.norm_def] using hp
      have hp2_lt : |p.2| < 1 := by
        rw [abs_of_pos hmem.1]
        exact hmem.2
      have hp1_gt : 1 < |p.1| := by
        rcases lt_max_iff.mp hmax with h1 | h2
        · exact h1
        · exact absurd h2 (not_lt_of_gt hp2_lt)
      have hdiv : 1 ≤ |p.1 / p.2| := by
        rw [abs_div, abs_of_pos hmem.1, le_div_iff₀ hmem.1]
        linarith [hmem.2, hp1_gt]
      rw [hsupp (p.1 / p.2) hdiv, mul_zero]
    · exact Set.indicator_of_notMem hmem _

/-- Sharpness witness for the compact-support condition $|c| < 1$: for the constant bounded profile
$g \equiv 1$, the cylindrical integrand $(z, r) \mapsto \mathbf{1}_{(0, 1)}(r)\,r$ is not
integrable on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_integrable_indicator_Ioo_mul_const_one :
    ¬ Integrable
      (fun p : ℝ × ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦ r * (1 : ℝ)) p.2)
      volume := by
  intro hint
  let A : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (1 / 2 : ℝ) 1
  have hA_meas : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Ioo
  have hdom : Integrable (Set.indicator A (fun _ ↦ (1 / 2 : ℝ))) volume := by
    refine hint.norm.mono' (measurable_const.indicator hA_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ A
    · have hp_mem : p.2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2.1], hp.2.2⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp_mem, mul_one,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp_mem.1.le]
      exact hp.2.1.le
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact norm_nonneg _
  have hfin := ((integrable_indicator_iff hA_meas).mp hdom).2
  rw [HasFiniteIntegral] at hfin
  simp only [lintegral_const, Measure.restrict_apply_univ] at hfin
  have htop : volume A = ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ, Real.volume_Ioo]
    have hpos : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    exact ENNReal.top_mul hpos
  have hne : ‖(1 / 2 : ℝ)‖ₑ ≠ 0 := eNorm_ne_zero.mpr (by norm_num)
  rw [htop, ENNReal.mul_top hne] at hfin
  exact lt_irrefl ⊤ hfin

end HatBoxRadialExtension

end PaperLib.MeasureTheory
