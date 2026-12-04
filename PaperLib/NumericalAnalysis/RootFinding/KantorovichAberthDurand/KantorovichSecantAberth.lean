/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.RootFinding.Core.NewtonKantorovichSecant
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Newton--Kantorovich, Secant, Halley, Durand--Kerner, and Aberth--Ehrlich Root-Finding

Unified quantitative convergence and algebraic fixed-point theory for scalar, Banach-space, and
simultaneous polynomial root-finding algorithms:

1. **Banach-space Newton--Kantorovich (`newtonKantorovich_majorant_quadraticConv`,
   `newtonKantorovich_linearRate_of_eq_half`, `newtonKantorovich_quadraticRate_of_lt_half`,
   `newtonKantorovich_unique_in_majorBall`)**: existence and convergence of Newton iterates in
   $\overline{B}(x_0, t_*)$, uniqueness in $B(x_0, t_{**})$, critical-case linear rate
   $(\beta L \cdot 2^k)^{-1}$ at $h = 1/2$, unified quadratic majorant bound
   $(\beta L \cdot 2^k)^{-1} (2h)^{2^k}$, and exact Gragg--Tapia $\theta^{2^k}$ rate when
   $h < 1/2$.
2. **Scalar secant method (`secantMethod_goldenRatio_superlinearOrder`)**: exact Fibonacci error
   recurrence $K |x_k - x_*| \le q^{F_{k+1}}$ and golden-ratio superlinear convergence of order
   $\varphi = (1 + \sqrt{5})/2$.
3. **Halley's method (`halleyMethod_cubicConvergence_bound`)**: local cubic convergence
   $|x_{k+1} - x_*| \le C |x_k - x_*|^3$ and iterated bound $|x_0 - x_*| q^{(3^k - 1)/2}$.
4. **Durand--Kerner (Weierstrass) & Aberth--Ehrlich methods**: Lagrange--Weierstrass
   decomposition for monic complex polynomials, Vieta sum invariance, fixed-point equivalence with
   polynomial factorization, Gershgorin/Weierstrass inclusion discs, and the exact cubic-order
   Aberth--Ehrlich step error identity and norm bound.

## Main definitions

* `PaperLib.NumericalAnalysis.RootFinding.monicOfRoots`: monic complex polynomial
  $\prod_{i=0}^{n-1} (X - z_i)$ associated with a root tuple `z : Fin n → ℂ`.
* `PaperLib.NumericalAnalysis.RootFinding.weierstrassCorrection`: Weierstrass (Durand--Kerner)
  correction $W_i(p, z) = p(z_i) / \prod_{j \ne i} (z_i - z_j)$.
* `PaperLib.NumericalAnalysis.RootFinding.durandKernerStep`: simultaneous Durand--Kerner update
  $z_i - W_i(p, z)$.
* `PaperLib.NumericalAnalysis.RootFinding.aberthEhrlichCorrection`: Aberth--Ehrlich correction
  $p(z_i) / (p'(z_i) - p(z_i) \sum_{j \ne i} (z_i - z_j)^{-1})$.
* `PaperLib.NumericalAnalysis.RootFinding.aberthEhrlichStep`: simultaneous Aberth--Ehrlich update
  $z_i - W_i^{\mathrm{AE}}(p, z)$.

## Main results

* `PaperLib.NumericalAnalysis.RootFinding.newtonKantorovich_majorant_quadraticConv`,
  `PaperLib.NumericalAnalysis.RootFinding.newtonKantorovich_linearRate_of_eq_half`,
  `PaperLib.NumericalAnalysis.RootFinding.newtonKantorovich_quadraticRate_of_lt_half`,
  `PaperLib.NumericalAnalysis.RootFinding.newtonKantorovich_unique_in_majorBall`: Banach-space
  Newton--Kantorovich convergence, linear/quadratic/Gragg--Tapia rates, and major-ball uniqueness.
* `PaperLib.NumericalAnalysis.RootFinding.secantMethod_goldenRatio_superlinearOrder`,
  `PaperLib.NumericalAnalysis.RootFinding.halleyMethod_cubicConvergence_bound`: superlinear secant
  convergence of order $\varphi$ and local cubic convergence of Halley's method.
* `PaperLib.NumericalAnalysis.RootFinding.lagrangeWeierstrass_decomp`,
  `PaperLib.NumericalAnalysis.RootFinding.durandKerner_sum_eq_neg_coeff`,
  `PaperLib.NumericalAnalysis.RootFinding.durandKerner_vietaFixedPoint_polyRoots`,
  `PaperLib.NumericalAnalysis.RootFinding.weierstrass_gershgorin_partialFraction_ge_one`,
  `PaperLib.NumericalAnalysis.RootFinding.weierstrass_gershgorin_rootInclusion`,
  `PaperLib.NumericalAnalysis.RootFinding.weierstrass_sumDisc_rootInclusion`: Lagrange--Weierstrass
  decomposition, Vieta trace invariance, fixed-point characterization, and Gershgorin/Weierstrass
  root-inclusion discs.
* `PaperLib.NumericalAnalysis.RootFinding.aberthEhrlich_fixedPoint_iff_roots`,
  `PaperLib.NumericalAnalysis.RootFinding.aberthEhrlich_fixedPoint_iff_roots_of_denom_ne_zero`,
  `PaperLib.NumericalAnalysis.RootFinding.aberthEhrlich_cubic_error_identity`,
  `PaperLib.NumericalAnalysis.RootFinding.aberthEhrlich_cubic_error_bound`: Aberth--Ehrlich
  fixed-point equivalence, exact cubic-order step identity, and quantitative cubic norm bound.

## References

* J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Classics in Applied Mathematics **30**, SIAM, Philadelphia, PA, 2000 (orig. Academic
  Press, 1970), ISBN 978-0-89871-461-6, Section 12.6.
* L. V. Kantorovich, *Functional analysis and applied mathematics*, Uspekhi Mat. Nauk **3**
  (1948), no. 6(28), 89--185.
* W. B. Gragg and R. A. Tapia, *Optimal error bounds for the Newton--Kantorovich theorem*,
  SIAM J. Numer. Anal. **11** (1974), no. 1, 10--13.
* J. F. Traub, *Iterative Methods for the Solution of Equations*, Prentice-Hall, Englewood Cliffs,
  NJ, 1964.
* E. Durand, *Solutions numériques des équations algébriques*, Tome I, Masson, Paris, 1960;
  I. O. Kerner, *Ein Gesamtschrittverfahren zur Berechnung der Nullstellen von Polynomen*,
  Numer. Math. **8** (1966), 290--294.
* L. W. Ehrlich, *A modified Newton method for polynomials*, Comm. ACM **10** (1967), no. 2,
  107--108; O. Aberth, *Iteration methods for finding all zeros of a polynomial simultaneously*,
  Math. Comp. **27** (1973), no. 122, 339--344.

## Tags

Newton--Kantorovich theorem, secant method, Halley's method, Durand--Kerner method,
Aberth--Ehrlich method, polynomial root-finding, Vieta formulas
-/

public section

universe u v

open Filter Set Polynomial
open _root_.NumericalAnalysis.RootFinding (halleyIter halleyStep kantorovichMajorRoot
  kantorovichMajorRoot_def kantorovichMinorRoot kantorovichMinorRoot_def
  kantorovichMinorRoot_sub_seq_of_eq_half kantorovichMinorRoot_sub_seq_of_lt_half
  newtonKantorovich_semilocal_convergence newtonKantorovich_uniqueness_ball
  newtonKantorovich_uniqueness_closedBall_of_eq_half secantIter
  secant_goldenRatio_superlinear_order halley_cubic_local_convergence)
open scoped Topology

namespace PaperLib.NumericalAnalysis.RootFinding

/-! ### 1. Banach-Space Newton--Kantorovich Theorem -/

section NewtonKantorovich

/-- Banach-space Newton--Kantorovich semilocal convergence, uniqueness, critical-case linear
bound, quadratic majorant rate, and exact Gragg--Tapia rate under $\beta L \eta \le 1/2$. -/
theorem newtonKantorovich_majorant_quadraticConv {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    ∃ (x : ℕ → E) (xStar : E),
      xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
      x 0 = x₀ ∧
      (∀ k : ℕ,
        x k ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
        ∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' (x k) ∧
          x (k + 1) = x k - e.symm (f (x k))) ∧
      f xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (β * L * 2 ^ k)⁻¹ * (2 * (β * L * η)) ^ (2 ^ k)) ∧
      (β * L * η = 1 / 2 →
        (∀ k : ℕ, ‖x k - xStar‖ ≤ (β * L * 2 ^ k)⁻¹) ∧
        (∀ y ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η),
          f y = 0 → y = xStar)) ∧
      (β * L * η < 1 / 2 →
        let s := Real.sqrt (1 - 2 * (β * L * η))
        let θ := (1 - s) / (1 + s)
        ∀ k : ℕ, ‖x k - xStar‖ ≤
          (kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) *
            θ ^ (2 ^ k) / (1 - θ ^ (2 ^ k))) ∧
      (Metric.ball x₀ (kantorovichMajorRoot β L η) ⊆ U →
        ∀ y ∈ Metric.ball x₀ (kantorovichMajorRoot β L η),
          f y = 0 → y = xStar) := by
  obtain ⟨x, xStar, hxStar, hx0, hiter, hfStar, htend, hmaj, hquad⟩ :=
    newtonKantorovich_semilocal_convergence f f' U x₀ A₀
      β L η hβ hL hη hh hU hF hLip hA₀ hA₀_norm hstep₀
  refine ⟨x, xStar, hxStar, hx0, hiter, hfStar, htend, hquad, ?_, ?_, ?_⟩
  · intro hh_eq
    refine ⟨fun k ↦ ?_, fun y hy hfy ↦ ?_⟩
    · exact le_trans (hmaj k) (le_of_eq
        (kantorovichMinorRoot_sub_seq_of_eq_half hβ hL hh_eq k))
    · exact newtonKantorovich_uniqueness_closedBall_of_eq_half
        f f' U x₀ A₀ β L η hβ hL hη hh_eq hU hF hLip hA₀ hA₀_norm hstep₀ hxStar hfStar hy hfy
  · intro hh_lt s θ k
    exact le_trans (hmaj k) (le_of_eq
      (kantorovichMinorRoot_sub_seq_of_lt_half hβ hL hη hh_lt k))
  · intro hU_ball y hy hfy
    exact newtonKantorovich_uniqueness_ball
      f f' U x₀ A₀ β L η hβ hL hη hh hU hU_ball hF hLip hA₀ hA₀_norm hstep₀
      hxStar hfStar hy hfy

/-- Critical-case Newton--Kantorovich linear rate $(\beta L \cdot 2^k)^{-1}$ and closed-ball
uniqueness when $\beta L \eta = 1/2$. -/
theorem newtonKantorovich_linearRate_of_eq_half {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η = 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    ∃ (x : ℕ → E) (xStar : E),
      xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
      x 0 = x₀ ∧
      (∀ k : ℕ,
        x k ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
        ∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' (x k) ∧
          x (k + 1) = x k - e.symm (f (x k))) ∧
      f xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (β * L * 2 ^ k)⁻¹) ∧
      (∀ y ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η),
        f y = 0 → y = xStar) := by
  obtain ⟨x, xStar, hxStar, hx0, hiter, hfStar, htend, _, hhalf, _, _⟩ :=
    newtonKantorovich_majorant_quadraticConv f f' U x₀ A₀ β L η hβ hL hη hh.le
      hU hF hLip hA₀ hA₀_norm hstep₀
  exact ⟨x, xStar, hxStar, hx0, hiter, hfStar, htend, hhalf hh⟩

/-- Strict-case Newton--Kantorovich quadratic majorant rate and Gragg--Tapia $\theta^{2^k}$
rate when $\beta L \eta < 1/2$. -/
theorem newtonKantorovich_quadraticRate_of_lt_half {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η < 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    let s := Real.sqrt (1 - 2 * (β * L * η))
    let θ := (1 - s) / (1 + s)
    ∃ (x : ℕ → E) (xStar : E),
      xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
      x 0 = x₀ ∧
      (∀ k : ℕ,
        x k ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
        ∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' (x k) ∧
          x (k + 1) = x k - e.symm (f (x k))) ∧
      f xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (β * L * 2 ^ k)⁻¹ * (2 * (β * L * η)) ^ (2 ^ k)) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤
        (kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) *
          θ ^ (2 ^ k) / (1 - θ ^ (2 ^ k))) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ kantorovichMajorRoot β L η * θ ^ (2 ^ k)) := by
  intro s θ
  obtain ⟨x, xStar, hxStar, hx0, hiter, hfStar, htend, hquad, _, hgt, _⟩ :=
    newtonKantorovich_majorant_quadraticConv f f' U x₀ A₀ β L η hβ hL hη hh.le
      hU hF hLip hA₀ hA₀_norm hstep₀
  refine ⟨x, xStar, hxStar, hx0, hiter, hfStar, htend, hquad, hgt hh, fun k ↦ ?_⟩
  have hβL : 0 < β * L := mul_pos hβ hL
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg hβL.le hη]⟩
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpow_le : θ ^ (2 ^ k) ≤ θ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hθ0 hθ1.le (Nat.one_le_two_pow (n := k))
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hdiff_nonneg : 0 ≤ kantorovichMajorRoot β L η - kantorovichMinorRoot β L η := by
    simp only [kantorovichMajorRoot_def, kantorovichMinorRoot_def, ← sub_div]
    exact div_nonneg (by linarith) hβL.le
  have hratio :
      (kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) / (1 - θ) =
      kantorovichMajorRoot β L η := by
    simp only [kantorovichMajorRoot_def, kantorovichMinorRoot_def]
    have hs1_ne : 1 + s ≠ 0 := by linarith
    have h1θ_eq : 1 - θ = 2 * s / (1 + s) := by
      dsimp [θ]
      field_simp [hs1_ne]
      ring
    rw [h1θ_eq]
    change ((1 + s) / (β * L) - (1 - s) / (β * L)) / (2 * s / (1 + s)) = (1 + s) / (β * L)
    field_simp [hβL.ne', hs_pos.ne', hs1_ne]
    ring
  calc ‖x k - xStar‖
      ≤ (kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) *
          θ ^ (2 ^ k) / (1 - θ ^ (2 ^ k)) := hgt hh k
    _ ≤ (kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) *
          θ ^ (2 ^ k) / (1 - θ) :=
        div_le_div_of_nonneg_left (mul_nonneg hdiff_nonneg (pow_nonneg hθ0 _)) h1θ_pos
          (sub_le_sub_left hpow_le 1)
    _ = ((kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) / (1 - θ)) *
          θ ^ (2 ^ k) := by ring
    _ = kantorovichMajorRoot β L η * θ ^ (2 ^ k) := by rw [hratio]

/-- Uniqueness of the root in the open major Kantorovich ball $B(x_0, t_{**})$. -/
theorem newtonKantorovich_unique_in_majorBall {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hU_ball : Metric.ball x₀ (kantorovichMajorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    ∀ {xStar y : E},
      xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) →
      f xStar = 0 →
      y ∈ Metric.ball x₀ (kantorovichMajorRoot β L η) →
      f y = 0 → y = xStar :=
  newtonKantorovich_uniqueness_ball
    f f' U x₀ A₀ β L η hβ hL hη hh hU hU_ball hF hLip hA₀ hA₀_norm hstep₀

end NewtonKantorovich

/-! ### 2. Secant Method with Golden-Ratio Superlinear Order -/

section SecantMethod

/-- Local convergence of the scalar secant method with Fibonacci error decay and
golden-ratio superlinear order $\varphi = (1 + \sqrt{5})/2$. -/
theorem secantMethod_goldenRatio_superlinearOrder
    (f f' f'' : ℝ → ℝ) (xStar δ m M₂ q : ℝ)
    (hδ : 0 < δ) (hm : 0 < m) (hM₂ : 0 < M₂) (hroot : f xStar = 0)
    (hf : ∀ x ∈ Metric.closedBall xStar δ,
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ m ≤ |f' x| ∧ |f'' x| ≤ M₂)
    (x₀ x₁ : ℝ) (hx_init : x₀ = x₁ → x₀ = xStar)
    (hx₀ : x₀ ∈ Metric.closedBall xStar δ) (hx₁ : x₁ ∈ Metric.closedBall xStar δ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hK₀ : (M₂ / (2 * m)) * |x₀ - xStar| ≤ q) (hK₁ : (M₂ / (2 * m)) * |x₁ - xStar| ≤ q) :
    let K := M₂ / (2 * m)
    let x := secantIter f x₀ x₁
    (∀ k : ℕ, x k ∈ Metric.closedBall xStar δ) ∧
    (∀ k : ℕ, |x (k + 2) - xStar| ≤ K * |x (k + 1) - xStar| * |x k - xStar|) ∧
    (∀ k : ℕ, K * |x k - xStar| ≤ q ^ (Nat.fib (k + 1))) ∧
    (∀ k : ℕ, 1 ≤ k → |x k - xStar| ≤ K⁻¹ * q ^ (Real.goldenRatio ^ (k - 1))) ∧
    Tendsto x atTop (𝓝 xStar) :=
  secant_goldenRatio_superlinear_order
    f f' f'' xStar δ m M₂ q hδ hm hM₂ hroot hf x₀ x₁ hx_init hx₀ hx₁ hq0 hq1 hK₀ hK₁

end SecantMethod

/-! ### 3. Halley's Method with Local Cubic Convergence -/

section HalleyMethod

/-- Local cubic convergence of Halley's method at a simple zero. -/
theorem halleyMethod_cubicConvergence_bound
    (f f' f'' f''' : ℝ → ℝ) (xStar δ M₃ : ℝ)
    (hδ : 0 < δ) (hM₃ : 0 ≤ M₃) (hroot : f xStar = 0) (hderiv : f' xStar ≠ 0)
    (hf : ∀ x ∈ Metric.closedBall xStar δ,
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧
      HasDerivAt f'' (f''' x) x ∧ |f''' x| ≤ M₃) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < C ∧
      (∀ x ∈ Metric.closedBall xStar r,
        2 * (f' x) ^ 2 - f x * f'' x ≠ 0 ∧
          |halleyStep f f' f'' x - xStar| ≤ C * |x - xStar| ^ 3) ∧
      (∀ x₀ q : ℝ, |x₀ - xStar| ≤ r → 0 ≤ q → q < 1 → C * |x₀ - xStar| ^ 2 ≤ q →
        (∀ k : ℕ, |halleyIter f f' f'' x₀ k - xStar| ≤
          |x₀ - xStar| * q ^ ((3 ^ k - 1) / 2)) ∧
        Tendsto (halleyIter f f' f'' x₀) atTop (𝓝 xStar)) :=
  halley_cubic_local_convergence
    f f' f'' f''' xStar δ M₃ hδ hM₃ hroot hderiv hf

end HalleyMethod

/-! ### 4. Durand--Kerner (Weierstrass) and Aberth--Ehrlich Polynomial Root-Finding -/

section SimultaneousPolynomialMethods

/-- Monic complex polynomial $\prod_{i=0}^{n-1} (X - z_i)$ determined by root tuple `z`. -/
@[expose] noncomputable def monicOfRoots {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))

/-- Unfolding identity for `monicOfRoots`. -/
theorem monicOfRoots_def {n : ℕ} (z : Fin n → ℂ) :
    monicOfRoots z = ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i)) := rfl

/-- Evaluation of `monicOfRoots` at `w : ℂ`. -/
@[simp] theorem monicOfRoots_eval {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    (monicOfRoots z).eval w = ∏ i : Fin n, (w - z i) := by
  simp [monicOfRoots, Polynomial.eval_prod]

/-- `monicOfRoots z` is always monic. -/
@[simp] theorem monicOfRoots_monic {n : ℕ} (z : Fin n → ℂ) : (monicOfRoots z).Monic :=
  Polynomial.monic_prod_X_sub_C z Finset.univ

/-- The degree of `monicOfRoots z` equals `n`. -/
@[simp] theorem monicOfRoots_natDegree {n : ℕ} (z : Fin n → ℂ) :
    (monicOfRoots z).natDegree = n := by
  rw [monicOfRoots_def, Polynomial.natDegree_prod_of_monic _ _
    fun i _ ↦ Polynomial.monic_X_sub_C (z i)]
  simp

/-- Each node `z i` is a root of `monicOfRoots z`. -/
theorem monicOfRoots_eval_self {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    (monicOfRoots z).eval (z i) = 0 := by
  rw [monicOfRoots_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i))

/-- The Weierstrass (Durand--Kerner) correction term
$W_i(z) = p(z_i) / \prod_{j \ne i} (z_i - z_j)$. -/
@[expose] noncomputable def weierstrassCorrection (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) : ℂ :=
  p.eval (z i) / ∏ j ∈ Finset.univ.erase i, (z i - z j)

/-- Unfolding identity for `weierstrassCorrection`. -/
theorem weierstrassCorrection_def (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) :
    weierstrassCorrection p z i =
      p.eval (z i) / ∏ j ∈ Finset.univ.erase i, (z i - z j) := rfl

/-- One simultaneous Durand--Kerner (Weierstrass) iteration step. -/
@[expose] noncomputable def durandKernerStep (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) : ℂ :=
  z i - weierstrassCorrection p z i

/-- Unfolding identity for `durandKernerStep`. -/
theorem durandKernerStep_def (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    durandKernerStep p z i = z i - weierstrassCorrection p z i := rfl

private lemma prod_X_sub_C_natDegree {ι : Type*} (s : Finset ι) (r : ι → ℂ) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j))).natDegree = s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (r j)]
  simp

private lemma prod_X_sub_C_coeff {ι : Type*} (s : Finset ι) (r : ι → ℂ)
    {k : ℕ} (hk : k ≤ s.card) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j))).coeff k =
      (-1) ^ (s.card - k) * ∑ t ∈ s.powersetCard (s.card - k), ∏ j ∈ t, r j := by
  classical
  have hconv : ∏ j ∈ s, (Polynomial.X - Polynomial.C (r j)) =
      ∏ j ∈ s, (Polynomial.X + Polynomial.C (-r j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [hconv, Finset.prod_X_add_C_coeff s (fun j ↦ -r j) hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_powersetCard] at ht
  simp only [Finset.prod_neg, ht.2]

private lemma monicOfRoots_coeff_sub_one {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    (monicOfRoots z).coeff (n - 1) = -∑ i : Fin n, z i := by
  have h1 : n - 1 ≤ (Finset.univ : Finset (Fin n)).card := by simp
  rw [monicOfRoots_def, prod_X_sub_C_coeff Finset.univ z h1]
  have hsub : (Finset.univ : Finset (Fin n)).card - (n - 1) = 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rw [hsub, pow_one, neg_one_mul]
  congr 1
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp [Function.Embedding.coeFn_mk]

private lemma pos_of_monic_natDegree_of_eval_eq_zero {n : ℕ} {p : Polynomial ℂ}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) {ζ : ℂ} (hζ : p.eval ζ = 0) :
    0 < n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic (hp_deg.trans hn0)
  simp [hp1] at hζ

private lemma lagrangeWeierstrass_coeff_sub_eq_zero {n : ℕ} (hn_pos : 1 ≤ n)
    (p : Polynomial ℂ) (z : Fin n → ℂ) (hp_monic : p.Monic) (hp_deg : p.natDegree = n)
    {m : ℕ} (hm : n ≤ m) :
    (p - (monicOfRoots z + ∑ i : Fin n, Polynomial.C (weierstrassCorrection p z i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j)))).coeff m = 0 := by
  have hterm_zero : ∀ i : Fin n,
      (Polynomial.C (weierstrassCorrection p z i) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).coeff m = 0 :=
    fun i ↦ by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (Polynomial.C (weierstrassCorrection p z i) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).natDegree
          ≤ (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ = (Finset.univ.erase i).card := prod_X_sub_C_natDegree _ _
        _ = n - 1 := by simp
        _ < m := by omega
  have hsum_zero : (∑ i : Fin n, Polynomial.C (weierstrassCorrection p z i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).coeff m = 0 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ hterm_zero i
  rcases eq_or_lt_of_le hm with rfl | hm_lt
  · have hp_lc : p.coeff n = 1 := by
      simpa [Polynomial.leadingCoeff, hp_deg] using hp_monic.leadingCoeff
    have hm_lc : (monicOfRoots z).coeff n = 1 := by
      simpa [Polynomial.leadingCoeff] using (monicOfRoots_monic z).leadingCoeff
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, hp_lc, hm_lc, hsum_zero, add_zero, sub_self]
  · have hp_z : p.coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hm_lt)
    have hm_z : (monicOfRoots z).coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hm_lt)
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, hp_z, hm_z, hsum_zero, add_zero, sub_zero]

private lemma lagrangeWeierstrass_eval_sub_eq_zero {n : ℕ} (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hz : Function.Injective z) (k : Fin n) :
    (p - (monicOfRoots z + ∑ i : Fin n, Polynomial.C (weierstrassCorrection p z i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j)))).eval (z k) = 0 := by
  have hprod_ne : ∏ j ∈ Finset.univ.erase k, (z k - z j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hj).symm)
  have hsum_eval :
      (∑ i : Fin n, Polynomial.C (weierstrassCorrection p z i) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).eval (z k) =
      p.eval (z k) := by
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single k]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, weierstrassCorrection_def]
      exact div_mul_cancel₀ _ hprod_ne
    · intro i _ hik
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hk_mem : k ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hk_mem (sub_self _), mul_zero]
    · intro hk_abs
      exact absurd (Finset.mem_univ k) hk_abs
  rw [Polynomial.eval_sub, Polynomial.eval_add, monicOfRoots_eval_self, zero_add,
    hsum_eval, sub_self]

/-- Exact Lagrange--Weierstrass decomposition for any monic polynomial of degree `n` at pairwise
distinct nodes `z : Fin n → ℂ`:
$p(X) = \prod_i (X - z_i) + \sum_i W_i(z) \prod_{j \ne i} (X - z_j)$. -/
theorem lagrangeWeierstrass_decomp {n : ℕ} (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hz : Function.Injective z) :
    p = monicOfRoots z +
      ∑ i : Fin n, Polynomial.C (weierstrassCorrection p z i) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j)) := by
  let q : Polynomial ℂ := monicOfRoots z +
    ∑ i : Fin n, Polynomial.C (weierstrassCorrection p z i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))
  change p = q
  -- Step 1: Handle the degree-zero case `n = 0`.
  by_cases hn : n = 0
  · subst hn
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hp_deg
    simp [q, monicOfRoots, hp1]
  -- Step 2: Show `(p - q).natDegree < n` by cancelling all degrees `m ≥ n`.
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hcoeff_zero : ∀ m : ℕ, n ≤ m → (p - q).coeff m = 0 := fun m hm ↦
      lagrangeWeierstrass_coeff_sub_eq_zero hn_pos p z hp_monic hp_deg hm
    -- Step 3: Compare degree `< n` against the `n` distinct roots `z k`.
    by_contra hne
    have hdiff_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (p - q).natDegree < n := by
      by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hdiff_ne (hcoeff_zero _ (not_lt.mp hge))
    let s : Finset ℂ := Finset.univ.image z
    have hs_card : s.card = n := by
      rw [Finset.card_image_of_injective Finset.univ hz, Finset.card_fin]
    have hs_sub : s ⊆ (p - q).roots.toFinset := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot]
      exact lagrangeWeierstrass_eval_sub_eq_zero p z hz k
    have hcard_le : n ≤ (p - q).natDegree := by
      calc n = s.card := hs_card.symm
        _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hs_sub
        _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
        _ ≤ (p - q).natDegree := Polynomial.card_roots' _
    omega

/-- Vieta sum invariance of one Durand--Kerner step: for monic `p` of degree `n ≥ 1` and pairwise
distinct `z`, $\sum_i D_i(z) = -a_{n-1}$. -/
theorem durandKerner_sum_eq_neg_coeff {n : ℕ} (hn : 1 ≤ n) (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hz : Function.Injective z) :
    ∑ i : Fin n, durandKernerStep p z i = -p.coeff (n - 1) := by
  have hdecomp := congrArg (fun f : Polynomial ℂ ↦ f.coeff (n - 1))
    (lagrangeWeierstrass_decomp p z hp_monic hp_deg hz)
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, monicOfRoots_coeff_sub_one hn z]
    at hdecomp
  have hsum_eq : (∑ i : Fin n, (Polynomial.C (weierstrassCorrection p z i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).coeff (n - 1)) =
      ∑ i : Fin n, weierstrassCorrection p z i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdeg_er : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).natDegree =
        n - 1 := by
      rw [prod_X_sub_C_natDegree]
      simp
    have hlc_er : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).coeff (n - 1) =
        1 := by
      simpa [Polynomial.leadingCoeff, hdeg_er] using
        (Polynomial.monic_prod_X_sub_C z (Finset.univ.erase i)).leadingCoeff
    rw [Polynomial.coeff_C_mul, hlc_er, mul_one]
  rw [hsum_eq] at hdecomp
  simp only [durandKernerStep_def, Finset.sum_sub_distrib]
  linear_combination hdecomp

/-- Fixed-point characterization of the Durand--Kerner map together with Vieta's trace, product,
and elementary symmetric polynomial identities. -/
theorem durandKerner_vietaFixedPoint_polyRoots {n : ℕ} (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hz : Function.Injective z) :
    (durandKernerStep p z = z ↔ p = monicOfRoots z) ∧
    (durandKernerStep p z = z →
      (1 ≤ n → ∑ i : Fin n, z i = -p.coeff (n - 1)) ∧
      ∏ i : Fin n, z i = (-1) ^ n * p.coeff 0 ∧
      ∀ k ≤ n, p.coeff k =
        (-1) ^ (n - k) * ∑ t ∈ Finset.univ.powersetCard (n - k), ∏ i ∈ t, z i) := by
  have hiff : durandKernerStep p z = z ↔ p = monicOfRoots z := by
    constructor
    · intro hfix
      have hw : ∀ i : Fin n, weierstrassCorrection p z i = 0 := fun i ↦ by
        have hi := congrFun hfix i
        simp only [durandKernerStep_def, sub_eq_self] at hi
        exact hi
      have hdecomp := lagrangeWeierstrass_decomp p z hp_monic hp_deg hz
      simp_rw [hw, Polynomial.C_0, zero_mul, Finset.sum_const_zero, add_zero] at hdecomp
      exact hdecomp
    · rintro rfl
      ext i
      rw [durandKernerStep_def, weierstrassCorrection_def, monicOfRoots_eval_self,
        zero_div, sub_zero]
  refine ⟨hiff, fun hfix ↦ ?_⟩
  have hp_eq : p = monicOfRoots z := hiff.mp hfix
  refine ⟨fun hn ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [hp_eq, monicOfRoots_coeff_sub_one hn z, neg_neg]
  · have h0 : p.eval 0 = (-1) ^ n * ∏ i : Fin n, z i := by
      rw [hp_eq, monicOfRoots_eval]
      simp [Finset.prod_neg]
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
    rw [h0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [hp_eq, monicOfRoots_def]
    simpa using prod_X_sub_C_coeff Finset.univ z (by simpa using hk)

/-- Gershgorin / Weierstrass partial-fraction lower bound: if `p.eval ζ = 0` and `∀ i, ζ ≠ z i`,
then $1 \le \sum_i \|W_i(z)\| / \|\zeta - z_i\|$. -/
theorem weierstrass_gershgorin_partialFraction_ge_one {n : ℕ} (p : Polynomial ℂ)
    (z : Fin n → ℂ) (hp_monic : p.Monic) (hp_deg : p.natDegree = n)
    (hz : Function.Injective z) {ζ : ℂ} (hζ : p.eval ζ = 0) (hne : ∀ i : Fin n, ζ ≠ z i) :
    1 ≤ ∑ i : Fin n, ‖weierstrassCorrection p z i‖ / ‖ζ - z i‖ := by
  have hev := congrArg (Polynomial.eval ζ) (lagrangeWeierstrass_decomp p z hp_monic hp_deg hz)
  rw [hζ, Polynomial.eval_add, Polynomial.eval_finsetSum] at hev
  let Q : ℂ := ∏ j : Fin n, (ζ - z j)
  have hQ_ne : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun j _ ↦ sub_ne_zero.mpr (hne j)
  have hterm : ∀ i : Fin n,
      (Polynomial.C (weierstrassCorrection p z i) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).eval ζ =
      Q * (weierstrassCorrection p z i / (ζ - z i)) := fun i ↦ by
    have hmul : (ζ - z i) * ∏ j ∈ Finset.univ.erase i, (ζ - z j) = Q :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ ζ - z j) (Finset.mem_univ i)
    have hne_i : ζ - z i ≠ 0 := sub_ne_zero.mpr (hne i)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    rw [← hmul]
    field_simp [hne_i]
  simp_rw [hterm] at hev
  rw [monicOfRoots_eval] at hev
  change 0 = Q + ∑ i : Fin n, Q * (weierstrassCorrection p z i / (ζ - z i)) at hev
  rw [← Finset.mul_sum] at hev
  have hsum_eq : ∑ i : Fin n, weierstrassCorrection p z i / (ζ - z i) = -1 := by
    apply mul_left_cancel₀ hQ_ne
    linear_combination -hev
  calc (1 : ℝ) = ‖(-1 : ℂ)‖ := by simp
    _ = ‖∑ i : Fin n, weierstrassCorrection p z i / (ζ - z i)‖ := by rw [hsum_eq]
    _ ≤ ∑ i : Fin n, ‖weierstrassCorrection p z i / (ζ - z i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖weierstrassCorrection p z i‖ / ‖ζ - z i‖ := by
        simp_rw [norm_div]

/-- Weierstrass--Gershgorin root-inclusion disc theorem: every root $\zeta$ of $p$ satisfies
$\|\zeta - z_i\| \le n \|W_i(z)\|$ for some $i \in \mathrm{Fin}\, n$. -/
theorem weierstrass_gershgorin_rootInclusion {n : ℕ} (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hz : Function.Injective z)
    {ζ : ℂ} (hζ : p.eval ζ = 0) :
    ∃ i : Fin n, ‖ζ - z i‖ ≤ (n : ℝ) * ‖weierstrassCorrection p z i‖ := by
  by_cases hhit : ∃ i : Fin n, ζ = z i
  · rcases hhit with ⟨i, rfl⟩
    exact ⟨i, by rw [sub_self, norm_zero]; positivity⟩
  · push Not at hhit
    have hn_pos : 0 < n := pos_of_monic_natDegree_of_eval_eq_zero hp_monic hp_deg hζ
    have hge := weierstrass_gershgorin_partialFraction_ge_one p z hp_monic hp_deg hz hζ hhit
    by_contra hlt_all
    push Not at hlt_all
    have hterm_lt : ∀ i : Fin n, ‖weierstrassCorrection p z i‖ / ‖ζ - z i‖ < (n : ℝ)⁻¹ :=
      fun i ↦ by
        have hdi : 0 < ‖ζ - z i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hhit i))
        have hni : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        rw [div_lt_iff₀ hdi]
        calc ‖weierstrassCorrection p z i‖
            = (n : ℝ)⁻¹ * ((n : ℝ) * ‖weierstrassCorrection p z i‖) := by
                field_simp [hni.ne']
          _ < (n : ℝ)⁻¹ * ‖ζ - z i‖ := mul_lt_mul_of_pos_left (hlt_all i) (inv_pos.mpr hni)
    have hsum_lt : ∑ i : Fin n, ‖weierstrassCorrection p z i‖ / ‖ζ - z i‖ < 1 := by
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      calc ∑ i : Fin n, ‖weierstrassCorrection p z i‖ / ‖ζ - z i‖
          < ∑ _i : Fin n, (n : ℝ)⁻¹ := Finset.sum_lt_sum_of_nonempty hne_univ (fun i _ ↦ hterm_lt i)
        _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')
    linarith

/-- Weierstrass sum-disc root-inclusion theorem: every root $\zeta$ of $p$ lies within distance
$\sum_{j=0}^{n-1} \|W_j(z)\|$ of at least one node $z_i$. -/
theorem weierstrass_sumDisc_rootInclusion {n : ℕ} (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hz : Function.Injective z)
    {ζ : ℂ} (hζ : p.eval ζ = 0) :
    ∃ i : Fin n, ‖ζ - z i‖ ≤ ∑ j : Fin n, ‖weierstrassCorrection p z j‖ := by
  by_cases hhit : ∃ i : Fin n, ζ = z i
  · rcases hhit with ⟨i, rfl⟩
    exact ⟨i, by simpa using Finset.sum_nonneg fun j _ ↦ norm_nonneg (weierstrassCorrection p z j)⟩
  · push Not at hhit
    have hn_pos : 0 < n := pos_of_monic_natDegree_of_eval_eq_zero hp_monic hp_deg hζ
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun i : Fin n ↦ ‖ζ - z i‖) hne_univ
    have hd_pos : 0 < ‖ζ - z i₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hhit i₀))
    have hge := weierstrass_gershgorin_partialFraction_ge_one p z hp_monic hp_deg hz hζ hhit
    have hsum_le : ∑ j : Fin n, ‖weierstrassCorrection p z j‖ / ‖ζ - z j‖ ≤
        (∑ j : Fin n, ‖weierstrassCorrection p z j‖) / ‖ζ - z i₀‖ := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact div_le_div_of_nonneg_left (norm_nonneg _) hd_pos (hi₀_min j (Finset.mem_univ j))
    exact ⟨i₀, (one_le_div hd_pos).mp (le_trans hge hsum_le)⟩

/-- The Aberth--Ehrlich correction term:
$p(z_i) / (p'(z_i) - p(z_i) \sum_{j \ne i} (z_i - z_j)^{-1})$. -/
@[expose] noncomputable def aberthEhrlichCorrection (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) : ℂ :=
  p.eval (z i) /
    (p.derivative.eval (z i) -
      p.eval (z i) * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹)

/-- Unfolding identity for `aberthEhrlichCorrection`. -/
theorem aberthEhrlichCorrection_def (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) :
    aberthEhrlichCorrection p z i =
      p.eval (z i) /
        (p.derivative.eval (z i) -
          p.eval (z i) * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹) := rfl

/-- One simultaneous Aberth--Ehrlich iteration step. -/
@[expose] noncomputable def aberthEhrlichStep (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) : ℂ :=
  z i - aberthEhrlichCorrection p z i

/-- Unfolding identity for `aberthEhrlichStep`. -/
theorem aberthEhrlichStep_def (p : Polynomial ℂ) {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    aberthEhrlichStep p z i = z i - aberthEhrlichCorrection p z i := rfl

private lemma monicOfRoots_derivative_eval {n : ℕ} (r : Fin n → ℂ) (w : ℂ) :
    (monicOfRoots r).derivative.eval w =
      ∑ j : Fin n, ∏ k ∈ Finset.univ.erase j, (w - r k) := by
  rw [monicOfRoots_def, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp

/-- Fixed-point characterization of the Aberth--Ehrlich iteration (with non-vanishing denominator
included in the characterization to rule out division-by-zero artifacts). -/
theorem aberthEhrlich_fixedPoint_iff_roots {n : ℕ} (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hz : Function.Injective z) :
    (aberthEhrlichStep p z = z ∧ ∀ i : Fin n,
      p.derivative.eval (z i) -
        p.eval (z i) * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ ≠ 0) ↔
      p = monicOfRoots z := by
  constructor
  · rintro ⟨hfix, hdenom⟩
    have hpeval : ∀ i : Fin n, p.eval (z i) = 0 := fun i ↦ by
      have hi := congrFun hfix i
      simp only [aberthEhrlichStep_def, sub_eq_self, aberthEhrlichCorrection_def] at hi
      exact (div_eq_zero_iff.mp hi).resolve_right (hdenom i)
    have hwk : ∀ i : Fin n, weierstrassCorrection p z i = 0 := fun i ↦ by
      simp [weierstrassCorrection_def, hpeval i]
    have hdecomp := lagrangeWeierstrass_decomp p z hp_monic hp_deg hz
    simp_rw [hwk, Polynomial.C_0, zero_mul, Finset.sum_const_zero, add_zero] at hdecomp
    exact hdecomp
  · rintro rfl
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i
      rw [aberthEhrlichStep_def, aberthEhrlichCorrection_def, monicOfRoots_eval_self,
        zero_div, sub_zero]
    · rw [monicOfRoots_eval_self, zero_mul, sub_zero, monicOfRoots_derivative_eval]
      rw [Finset.sum_eq_single i]
      · rw [Finset.prod_ne_zero_iff]
        intro k hk
        exact sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hk).symm)
      · intro j _ hji
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
        exact Finset.prod_eq_zero hi_mem (sub_self _)
      · intro hi_abs
        exact absurd (Finset.mem_univ i) hi_abs

/-- Fixed-point equivalence for Aberth--Ehrlich given non-vanishing denominators. -/
theorem aberthEhrlich_fixedPoint_iff_roots_of_denom_ne_zero {n : ℕ}
    (p : Polynomial ℂ) (z : Fin n → ℂ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hz : Function.Injective z)
    (hdenom : ∀ i : Fin n,
      p.derivative.eval (z i) -
        p.eval (z i) * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ ≠ 0) :
    aberthEhrlichStep p z = z ↔ p = monicOfRoots z :=
  ⟨fun hfix ↦ (aberthEhrlich_fixedPoint_iff_roots p z hp_monic hp_deg hz).mp ⟨hfix, hdenom⟩,
    fun hp ↦ ((aberthEhrlich_fixedPoint_iff_roots p z hp_monic hp_deg hz).mpr hp).1⟩

/-- Exact cubic-order step error identity for the Aberth--Ehrlich method:
$z_i^{\mathrm{AE}} - r_i = -\frac{(z_i - r_i)^2 E_i}{1 - (z_i - r_i) E_i}$, where
$E_i = \sum_{j \ne i} \frac{z_j - r_j}{(z_i - r_j)(z_i - z_j)}$. -/
theorem aberthEhrlich_cubic_error_identity {n : ℕ} (p : Polynomial ℂ) (r z : Fin n → ℂ)
    (hp : p = monicOfRoots r) (i : Fin n)
    (hz : ∀ j ∈ Finset.univ.erase i, z i ≠ z j)
    (hr : ∀ j ∈ Finset.univ.erase i, z i ≠ r j)
    (hreg : 1 - (z i - r i) *
      ∑ j ∈ Finset.univ.erase i, (z j - r j) / ((z i - r j) * (z i - z j)) ≠ 0) :
    aberthEhrlichStep p z i - r i =
      -((z i - r i) ^ 2 *
        ∑ j ∈ Finset.univ.erase i, (z j - r j) / ((z i - r j) * (z i - z j))) /
        (1 - (z i - r i) *
          ∑ j ∈ Finset.univ.erase i, (z j - r j) / ((z i - r j) * (z i - z j))) := by
  subst hp
  let E : ℂ := ∑ j ∈ Finset.univ.erase i, (z j - r j) / ((z i - r j) * (z i - z j))
  change aberthEhrlichStep (monicOfRoots r) z i - r i =
    -((z i - r i) ^ 2 * E) / (1 - (z i - r i) * E)
  -- Step 1: Handle the exact root case `z i = r i`.
  by_cases hzi : z i = r i
  · rw [aberthEhrlichStep_def, aberthEhrlichCorrection_def, hzi, monicOfRoots_eval_self]
    simp
  -- Step 2: Expand the logarithmic derivative of `monicOfRoots r` at `z i`.
  · have hr_all : ∀ j : Fin n, z i ≠ r j := fun j ↦ by
      by_cases hij : j = i
      · subst hij; exact hzi
      · exact hr j (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
    have hP_ne : (monicOfRoots r).eval (z i) ≠ 0 := by
      rw [monicOfRoots_eval, Finset.prod_ne_zero_iff]
      exact fun j _ ↦ sub_ne_zero.mpr (hr_all j)
    have hP'_eq : (monicOfRoots r).derivative.eval (z i) =
        (monicOfRoots r).eval (z i) * ∑ j : Fin n, (z i - r j)⁻¹ := by
      rw [monicOfRoots_derivative_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (z i - r j) * ∏ k ∈ Finset.univ.erase j, (z i - r k) =
          (monicOfRoots r).eval (z i) := by
        rw [monicOfRoots_eval]
        exact Finset.mul_prod_erase Finset.univ (fun k ↦ z i - r k) (Finset.mem_univ j)
      have hne_j : z i - r j ≠ 0 := sub_ne_zero.mpr (hr_all j)
      rw [← hmul]
      field_simp [hne_j]
    have hsplit_sum : ∑ j : Fin n, (z i - r j)⁻¹ =
        (z i - r i)⁻¹ + ∑ j ∈ Finset.univ.erase i, (z i - r j)⁻¹ :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ (z i - r j)⁻¹) (Finset.mem_univ i)).symm
    have hE_eq : (∑ j ∈ Finset.univ.erase i, (z i - r j)⁻¹) -
        ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ = -E := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hrj : z i - r j ≠ 0 := sub_ne_zero.mpr (hr j hj)
      have hzj : z i - z j ≠ 0 := sub_ne_zero.mpr (hz j hj)
      field_simp [hrj, hzj]
      ring
    -- Step 3: Express the Aberth--Ehrlich denominator via `E` and cancel common factors.
    have hdenom_eq : (monicOfRoots r).derivative.eval (z i) -
        (monicOfRoots r).eval (z i) * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ =
        (monicOfRoots r).eval (z i) * ((1 - (z i - r i) * E) / (z i - r i)) := by
      rw [hP'_eq, hsplit_sum]
      have hfactor : (monicOfRoots r).eval (z i) *
          ((z i - r i)⁻¹ + ∑ j ∈ Finset.univ.erase i, (z i - r j)⁻¹) -
          (monicOfRoots r).eval (z i) * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ =
          (monicOfRoots r).eval (z i) * ((z i - r i)⁻¹ +
            ((∑ j ∈ Finset.univ.erase i, (z i - r j)⁻¹) -
              ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹)) := by ring
      rw [hfactor, hE_eq]
      have hzi_ne : z i - r i ≠ 0 := sub_ne_zero.mpr hzi
      field_simp [hzi_ne]
      ring
    have hzi_ne : z i - r i ≠ 0 := sub_ne_zero.mpr hzi
    have hreg' : 1 - (z i - r i) * E ≠ 0 := hreg
    simp only [aberthEhrlichStep_def, aberthEhrlichCorrection_def, hdenom_eq]
    field_simp [hP_ne, hzi_ne, hreg']
    ring

/-- Quantitative cubic norm bound for one Aberth--Ehrlich step when all iterates lie within
$\varepsilon$ of the roots and separation $\delta$ satisfies $(n - 1)\varepsilon^2 < \delta^2$. -/
theorem aberthEhrlich_cubic_error_bound {n : ℕ} (p : Polynomial ℂ) (r z : Fin n → ℂ)
    (hp : p = monicOfRoots r) (i : Fin n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hsep : (n - 1 : ℝ) * ε ^ 2 < δ ^ 2)
    (herr : ∀ j : Fin n, ‖z j - r j‖ ≤ ε)
    (hz : ∀ j ∈ Finset.univ.erase i, δ ≤ ‖z i - z j‖)
    (hr : ∀ j ∈ Finset.univ.erase i, δ ≤ ‖z i - r j‖) :
    ‖aberthEhrlichStep p z i - r i‖ ≤
      ((n - 1 : ℝ) * ε ^ 3) / (δ ^ 2 - (n - 1 : ℝ) * ε ^ 2) := by
  let E : ℂ := ∑ j ∈ Finset.univ.erase i, (z j - r j) / ((z i - r j) * (z i - z j))
  -- Step 1: Establish separation and bound `‖E‖ ≤ (n - 1) * ε / δ^2`.
  have hz_ne : ∀ j ∈ Finset.univ.erase i, z i ≠ z j := fun j hj ↦
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hδ (hz j hj)))
  have hr_ne : ∀ j ∈ Finset.univ.erase i, z i ≠ r j := fun j hj ↦
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hδ (hr j hj)))
  have hE_bound : ‖E‖ ≤ (n - 1 : ℝ) * (ε / δ ^ 2) := by
    calc ‖E‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖(z j - r j) / ((z i - r j) * (z i - z j))‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖z j - r j‖ / (‖z i - r j‖ * ‖z i - z j‖) := by
          simp_rw [norm_div, norm_mul]
      _ ≤ ∑ _j ∈ Finset.univ.erase i, ε / δ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hden : δ ^ 2 ≤ ‖z i - r j‖ * ‖z i - z j‖ := by
            rw [sq]; exact mul_le_mul (hr j hj) (hz j hj) hδ.le (norm_nonneg _)
          exact div_le_div₀ hε (herr j) (sq_pos_of_pos hδ) hden
      _ = ((Finset.univ.erase i).card : ℝ) * (ε / δ ^ 2) := by simp
      _ ≤ (n - 1 : ℝ) * (ε / δ ^ 2) := by
          gcongr
          have hcard : (Finset.univ.erase i).card = n - 1 := by simp
          rw [hcard]
          rcases n with _ | m
          · exact absurd (Fin.elim0 i) False.elim
          · simp
  -- Step 2: Deduce `‖(z i - r i) * E‖ < 1` so the Aberth--Ehrlich denominator is non-vanishing.
  have hEi_lt : ‖(z i - r i) * E‖ ≤ (n - 1 : ℝ) * ε ^ 2 / δ ^ 2 := by
    rw [norm_mul]
    calc ‖z i - r i‖ * ‖E‖
        ≤ ε * ((n - 1 : ℝ) * (ε / δ ^ 2)) :=
          mul_le_mul (herr i) hE_bound (norm_nonneg _) hε
      _ = (n - 1 : ℝ) * ε ^ 2 / δ ^ 2 := by ring
  have hEi_lt_one : ‖(z i - r i) * E‖ < 1 := by
    have hlt : (n - 1 : ℝ) * ε ^ 2 / δ ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hδ)).mpr hsep
    exact lt_of_le_of_lt hEi_lt hlt
  have hreg : 1 - (z i - r i) * E ≠ 0 := fun h0 ↦ by
    have heq1 : (z i - r i) * E = 1 := (sub_eq_zero.mp h0).symm
    have hnorm1 : ‖(z i - r i) * E‖ = 1 := by rw [heq1, norm_one]
    linarith
  -- Step 3: Apply the exact cubic error identity and bound numerator and denominator.
  have hid := aberthEhrlich_cubic_error_identity p r z hp i hz_ne hr_ne hreg
  have hden_low : 0 < 1 - (n - 1 : ℝ) * ε ^ 2 / δ ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hδ)]
    exact hsep
  have hden_le : 1 - (n - 1 : ℝ) * ε ^ 2 / δ ^ 2 ≤ ‖1 - (z i - r i) * E‖ := by
    have htri : (1 : ℝ) - ‖(z i - r i) * E‖ ≤ ‖(1 : ℂ) - (z i - r i) * E‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) ((z i - r i) * E)
    linarith
  have hnum_le : ‖-((z i - r i) ^ 2 * E)‖ ≤ (n - 1 : ℝ) * ε ^ 3 / δ ^ 2 := by
    rw [norm_neg, norm_mul, norm_pow]
    calc ‖z i - r i‖ ^ 2 * ‖E‖
        ≤ ε ^ 2 * ((n - 1 : ℝ) * (ε / δ ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (herr i) 2) hE_bound (norm_nonneg _)
            (sq_nonneg ε)
      _ = (n - 1 : ℝ) * ε ^ 3 / δ ^ 2 := by ring
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (Fin.pos i))
  rw [hid, norm_div]
  calc ‖-((z i - r i) ^ 2 * E)‖ / ‖1 - (z i - r i) * E‖
      ≤ ((n - 1 : ℝ) * ε ^ 3 / δ ^ 2) / (1 - (n - 1 : ℝ) * ε ^ 2 / δ ^ 2) :=
        div_le_div₀ (by positivity) hnum_le hden_low hden_le
    _ = ((n - 1 : ℝ) * ε ^ 3) / (δ ^ 2 - (n - 1 : ℝ) * ε ^ 2) := by
        field_simp [(sq_pos_of_pos hδ).ne']

end SimultaneousPolynomialMethods

/-! ### 5. Concrete Examples -/

section SanityExamples

-- Strict Newton--Kantorovich example on $f(t) = t^2 - 2$ at $x_0 = 3/2$ ($h = 1/18 < 1/2$).
example :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - 2
    ∃ (x : ℕ → ℝ) (xStar : ℝ),
      xStar ∈ Metric.closedBall (3 / 2 : ℝ) (kantorovichMinorRoot (1 / 3) 2 (1 / 12)) ∧
      x 0 = 3 / 2 ∧ xStar ^ 2 - 2 = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (2 / 3 * 2 ^ k)⁻¹ * (1 / 6) ^ (2 ^ k)) ∧
      (∀ y ∈ Metric.ball (3 / 2 : ℝ) (kantorovichMajorRoot (1 / 3) 2 (1 / 12)),
        f y = 0 → y = xStar) := by
  obtain ⟨x, xStar, hxStar, hx0, _, hfStar, htend, hrate, huniq⟩ :=
    _root_.NumericalAnalysis.RootFinding.witness_newtonKantorovich_sq_sub_two
  exact ⟨x, xStar, hxStar, hx0, hfStar, htend, hrate, huniq⟩

-- Critical-threshold Newton--Kantorovich example at $\beta L \eta = 1/2$ on $f(t) = (t - 1)^2$.
example :
    ∃ (x : ℕ → ℝ) (xStar : ℝ),
      xStar ∈ Metric.closedBall (2 : ℝ) (kantorovichMinorRoot (1 / 2) 2 (1 / 2)) ∧
      x 0 = 2 ∧ (xStar - 1) ^ 2 = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (2 ^ k : ℝ)⁻¹) ∧
      (∀ y ∈ Metric.closedBall (2 : ℝ) (kantorovichMinorRoot (1 / 2) 2 (1 / 2)),
        (y - 1) ^ 2 = 0 → y = xStar) := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  let f' : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦ (2 * (t - 1)) • ContinuousLinearMap.id ℝ ℝ
  let A₀ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 : ℝ) (by norm_num))
  have hA₀ : (A₀ : ℝ →L[ℝ] ℝ) = f' 2 := by
    ext
    simp only [A₀, f', ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
      Units.val_mk0, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hA₀_symm : ∀ v : ℝ, A₀.symm v = v / 2 := fun v ↦ by
    simp only [A₀, ContinuousLinearEquiv.unitsEquivAut_apply_symm]
    change v * (2 : ℝ)⁻¹ = v / 2
    ring
  have hA₀_norm : ‖(A₀.symm : ℝ →L[ℝ] ℝ)‖ ≤ (1 / 2 : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      change |A₀.symm v| ≤ (1 / 2 : ℝ) * |v|
      rw [hA₀_symm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hstep₀ : ‖A₀.symm (f 2)‖ ≤ (1 / 2 : ℝ) := by
    change |A₀.symm ((2 - 1 : ℝ) ^ 2)| ≤ 1 / 2
    rw [hA₀_symm]
    norm_num
  have hF : ∀ t ∈ (Set.univ : Set ℝ), HasFDerivAt f (f' t) t := fun t _ ↦ by
    have hd : HasDerivAt f (2 * (t - 1)) t := by
      convert ((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 2)).add_const (1 : ℝ)
        using 1
      · funext s; simp only [f, id_eq, Pi.sub_apply]; ring
      · ring
    convert hd.hasFDerivAt using 1
    ext; simp [f']
  have hLip : ∀ s ∈ (Set.univ : Set ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      ‖f' s - f' t‖ ≤ 2 * ‖s - t‖ := fun s _ t _ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change |2 * (s - 1) * v - 2 * (t - 1) * v| ≤ 2 * |s - t| * |v|
      rw [show 2 * (s - 1) * v - 2 * (t - 1) * v = 2 * (s - t) * v by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨x, xStar, hxStar, hx0, _, hfStar, htend, hrate, huniq⟩ :=
    newtonKantorovich_linearRate_of_eq_half f f' Set.univ 2 A₀ (1 / 2) 2 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Set.subset_univ _)
      hF hLip hA₀ hA₀_norm hstep₀
  refine ⟨x, xStar, hxStar, hx0, hfStar, htend, fun k ↦ ?_, huniq⟩
  simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] using hrate k

-- Secant method example on $f(t) = t^2 - 2$.
example :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - 2
    let x := secantIter f (3 / 2) (17 / 12)
    (∀ k : ℕ, 1 ≤ k → |x k - Real.sqrt 2| ≤ 1 * (1 / 4) ^ (Real.goldenRatio ^ (k - 1))) ∧
    Tendsto x atTop (𝓝 (Real.sqrt 2)) :=
  _root_.NumericalAnalysis.RootFinding.witness_secant_sq_sub_two

-- Halley method example on $f(t) = t^2 - 1$ at $x_* = 1$.
example :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - 1
    let f' : ℝ → ℝ := fun t ↦ 2 * t
    let f'' : ℝ → ℝ := fun _ ↦ 2
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ x₀ q : ℝ, |x₀ - 1| ≤ r → 0 ≤ q → q < 1 → C * |x₀ - 1| ^ 2 ≤ q →
        (∀ k : ℕ, |halleyIter f f' f'' x₀ k - 1| ≤ |x₀ - 1| * q ^ ((3 ^ k - 1) / 2)) ∧
        Tendsto (halleyIter f f' f'' x₀) atTop (𝓝 1)) :=
  _root_.NumericalAnalysis.RootFinding.witness_halley_sq_sub_one

-- Durand--Kerner fixed-point, Vieta sum invariance, and inclusion-disc example on $X^2 - 1$.
example :
    let p : Polynomial ℂ := Polynomial.X ^ 2 - 1
    let r : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
    let z₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 else -3
    p = monicOfRoots r ∧
    durandKernerStep p r = r ∧
    ∑ i : Fin 2, durandKernerStep p z₀ i = -p.coeff 1 ∧
    (∃ i : Fin 2, ‖(1 : ℂ) - z₀ i‖ ≤ (2 : ℝ) * ‖weierstrassCorrection p z₀ i‖) ∧
    (∃ i : Fin 2, ‖(1 : ℂ) - z₀ i‖ ≤ ∑ j : Fin 2, ‖weierstrassCorrection p z₀ j‖) := by
  let p : Polynomial ℂ := Polynomial.X ^ 2 - 1
  let r : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
  let z₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 else -3
  have hp_eq : p = monicOfRoots r := by
    have hr0 : r 0 = 1 := rfl
    have hr1 : r 1 = -1 := by simp [r]
    rw [monicOfRoots_def, Fin.prod_univ_two, hr0, hr1]
    simp only [p, map_neg, map_one]
    ring
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [r] at hij ⊢ <;> norm_num at hij
  have hz₀_inj : Function.Injective z₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [z₀] at hij ⊢ <;> norm_num at hij
  have hp_monic : p.Monic := by rw [hp_eq]; exact monicOfRoots_monic r
  have hp_deg : p.natDegree = 2 := by rw [hp_eq]; exact monicOfRoots_natDegree r
  have hfix : durandKernerStep p r = r :=
    (durandKerner_vietaFixedPoint_polyRoots p r hp_monic hp_deg hr_inj).1.mpr hp_eq
  have hsum : ∑ i : Fin 2, durandKernerStep p z₀ i = -p.coeff 1 :=
    durandKerner_sum_eq_neg_coeff (by decide) p z₀ hp_monic hp_deg hz₀_inj
  have hroot1 : p.eval 1 = 0 := by simp [p]
  exact ⟨hp_eq, hfix, hsum,
    weierstrass_gershgorin_rootInclusion p z₀ hp_monic hp_deg hz₀_inj hroot1,
    weierstrass_sumDisc_rootInclusion p z₀ hp_monic hp_deg hz₀_inj hroot1⟩

-- Aberth--Ehrlich fixed-point, exact cubic step identity, and cubic norm bound on $X^2 - 1$.
example :
    let p : Polynomial ℂ := Polynomial.X ^ 2 - 1
    let r : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
    let z₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 3 / 2 else -3 / 2
    aberthEhrlichStep p r = r ∧
    aberthEhrlichStep p z₀ 0 = 63 / 62 ∧
    aberthEhrlichStep p z₀ 0 - r 0 =
      -((z₀ 0 - r 0) ^ 2 *
        ∑ j ∈ Finset.univ.erase (0 : Fin 2), (z₀ j - r j) / ((z₀ 0 - r j) * (z₀ 0 - z₀ j))) /
        (1 - (z₀ 0 - r 0) *
          ∑ j ∈ Finset.univ.erase (0 : Fin 2), (z₀ j - r j) / ((z₀ 0 - r j) * (z₀ 0 - z₀ j))) ∧
    ‖aberthEhrlichStep p z₀ 0 - r 0‖ ≤
      ((2 - 1 : ℝ) * (1 / 2) ^ 3) / ((5 / 2) ^ 2 - (2 - 1 : ℝ) * (1 / 2) ^ 2) := by
  let p : Polynomial ℂ := Polynomial.X ^ 2 - 1
  let r : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
  let z₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 3 / 2 else -3 / 2
  have hr0 : r 0 = 1 := rfl
  have hr1 : r 1 = -1 := by simp [r]
  have hz₀0 : z₀ 0 = 3 / 2 := rfl
  have hz₀1 : z₀ 1 = -3 / 2 := by simp [z₀]
  have hp_eq : p = monicOfRoots r := by
    rw [monicOfRoots_def, Fin.prod_univ_two, hr0, hr1]
    simp only [p, map_neg, map_one]
    ring
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [r] at hij ⊢ <;> norm_num at hij
  have hp_monic : p.Monic := by rw [hp_eq]; exact monicOfRoots_monic r
  have hp_deg : p.natDegree = 2 := by rw [hp_eq]; exact monicOfRoots_natDegree r
  have hfix : aberthEhrlichStep p r = r :=
    ((aberthEhrlich_fixedPoint_iff_roots p r hp_monic hp_deg hr_inj).mpr hp_eq).1
  have hstep0 : aberthEhrlichStep p z₀ 0 = 63 / 62 := by
    have hp'_eval : p.derivative.eval (z₀ 0) = 3 := by
      rw [show p = Polynomial.X ^ 2 - 1 from rfl, Polynomial.derivative_sub,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, hz₀0]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_zero]
      norm_num
    have hsum0 : ∑ j ∈ Finset.univ.erase (0 : Fin 2), (z₀ 0 - z₀ j)⁻¹ = (3 : ℂ)⁻¹ := by
      have h_er : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      rw [h_er, Finset.sum_singleton, hz₀0, hz₀1]
      norm_num
    rw [aberthEhrlichStep_def, aberthEhrlichCorrection_def, hsum0, hp'_eval, hz₀0]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hcub := aberthEhrlich_cubic_error_identity p r z₀ hp_eq 0
    (fun j hj ↦ by
      fin_cases j
      · simp at hj
      · norm_num [z₀])
    (fun j hj ↦ by
      fin_cases j
      · simp at hj
      · norm_num [z₀, r])
    (by
      have h_er : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      rw [h_er, Finset.sum_singleton, hz₀0, hz₀1, hr0, hr1]
      norm_num)
  have hbd := aberthEhrlich_cubic_error_bound p r z₀ hp_eq 0 (ε := 1 / 2) (δ := 5 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j ↦ by
      fin_cases j
      · norm_num [z₀, r]
      · norm_num [z₀, r])
    (fun j hj ↦ by
      fin_cases j
      · simp at hj
      · norm_num [z₀])
    (fun j hj ↦ by
      fin_cases j
      · simp at hj
      · norm_num [z₀, r])
  exact ⟨hfix, hstep0, hcub, hbd⟩

end SanityExamples

end PaperLib.NumericalAnalysis.RootFinding
