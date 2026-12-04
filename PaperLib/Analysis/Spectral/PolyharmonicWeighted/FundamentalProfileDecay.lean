/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.MultiIndexDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stretched-Exponential Decay of the Isotropic Polyharmonic Similarity Profile

This module gives an unconditional proof (using only standard Lean axioms) of the classical
Èĭdel'man–Fedorjuk stretched-exponential decay bounds for the isotropic polyharmonic fundamental
similarity profile
$$
F(y) = (2\pi)^{-N} \int_{\mathbb{R}^N} e^{-\|\xi\|^{2m}} \cos\langle \xi, y\rangle\, d\xi
$$
and all of its coordinate partial derivatives $D^\alpha F$ in any dimension $N \ge 1$ and order
$m \ge 1$, with stretched-exponential rate $\exp(-d \|y\|^{2m/(2m-1)})$.

The proof proceeds by establishing a coercive lower bound on $\mathrm{Re}(Q(\xi,\eta)^m)$ for the
complexified Euclidean quadratic form $Q(\xi,\eta) = \sum_{j=1}^N (\xi_j + i\eta_j)^2$, justifying
differentiation under the oscillatory Fourier integral, shifting the integration contour
$\xi \mapsto \xi + i\eta$ one coordinate at a time via Cauchy's theorem on rectangles, and
optimizing $\eta$ radially in the direction of $y$.

## Main definitions

* `PaperLib.PolyharmonicWeighted.polyharmonicComplexQuad`: the complexified Euclidean quadratic
  form $\sum_{j=1}^N (\xi_j + i\eta_j)^2$.
* `PaperLib.PolyharmonicWeighted.polyharmonicFourierIntegral`: the weighted oscillatory
  polyharmonic Fourier integral $G_\alpha(y)$.

## Main results

* `PaperLib.PolyharmonicWeighted.re_polyharmonicComplexQuad_pow_ge`: coercive lower bound
  $\frac{1}{2}\|\xi\|^{2m} - K\|\eta\|^{2m} \le \mathrm{Re}(Q(\xi,\eta)^m)$.
* `PaperLib.PolyharmonicWeighted.contDiff_polyharmonicFourierIntegral`: smoothness of
  `polyharmonicFourierIntegral N m α`.
* `PaperLib.PolyharmonicWeighted.coordMultiDeriv_polyharmonicFourierIntegral`: coordinate partial
  derivatives of the base oscillatory integral equal the weighted integrals.
* `PaperLib.PolyharmonicWeighted.polyharmonicFourierIntegral_contour_shift`: multi-dimensional
  Cauchy contour shift $\xi \mapsto \xi + i\eta$.
* `PaperLib.PolyharmonicWeighted.stretchedExp_decay_polyharmonicKernel`: stretched-exponential
  decay of the isotropic polyharmonic kernel and all its partial derivatives.

## References

* S. D. Èĭdel'man, *Parabolic Systems*, North-Holland, Amsterdam, 1969.
* M. V. Fedorjuk, *The asymptotics of the Green's function for a pseudodifferential equation
  parabolic in the sense of Petrovskiĭ*, Uspehi Mat. Nauk 32 (1977), no. 6(198), 67–115.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicWeighted

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### Part 1: Complexified Quadratic Form and Coercive Real-Part Lower Bound -/

/-- Complexified Euclidean quadratic form $\sum_{j=1}^N (\xi_j + i\eta_j)^2$. -/
def polyharmonicComplexQuad {N : ℕ} (ξ η : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∑ j : Fin N, ((ξ j : ℂ) + (η j : ℂ) * Complex.I) ^ 2

private lemma polyharmonicComplexQuad_eq {N : ℕ} (ξ η : EuclideanSpace ℝ (Fin N)) :
    polyharmonicComplexQuad ξ η =
      ((‖ξ‖ ^ 2 - ‖η‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪ξ, η⟫_ℝ : ℝ) : ℂ) * Complex.I := by
  have hsum_sq : ∀ x : EuclideanSpace ℝ (Fin N), ∑ j : Fin N, (x j) ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hinner : ∑ j : Fin N, ξ j * η j = ⟪ξ, η⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  unfold polyharmonicComplexQuad
  have hterm : ∀ j : Fin N,
      ((ξ j : ℂ) + (η j : ℂ) * Complex.I) ^ 2 =
        (((ξ j) ^ 2 - (η j) ^ 2 : ℝ) : ℂ) + ((2 * (ξ j * η j) : ℝ) : ℂ) * Complex.I := fun j ↦ by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, Finset.sum_sub_distrib, hsum_sq ξ, hsum_sq η,
    ← Finset.mul_sum, hinner]

private lemma norm_polyharmonicComplexQuad_sub_norm_sq {N : ℕ}
    (ξ η : EuclideanSpace ℝ (Fin N)) :
    ‖polyharmonicComplexQuad ξ η - ((‖ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ‖η‖ ^ 2 + 2 * ‖ξ‖ * ‖η‖ := by
  rw [polyharmonicComplexQuad_eq]
  have hsub :
      (((‖ξ‖ ^ 2 - ‖η‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪ξ, η⟫_ℝ : ℝ) : ℂ) * Complex.I) -
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
      ((-(‖η‖ ^ 2) : ℝ) : ℂ) + ((2 * ⟪ξ, η⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsub]
  calc ‖((-(‖η‖ ^ 2) : ℝ) : ℂ) + ((2 * ⟪ξ, η⟫_ℝ : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((-(‖η‖ ^ 2) : ℝ) : ℂ)‖ + ‖((2 * ⟪ξ, η⟫_ℝ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = ‖η‖ ^ 2 + 2 * |⟪ξ, η⟫_ℝ| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ ‖η‖ ^ 2 + 2 * (‖ξ‖ * ‖η‖) := by
        gcongr
        exact abs_real_inner_le_norm ξ η
    _ = ‖η‖ ^ 2 + 2 * ‖ξ‖ * ‖η‖ := by ring

/-- Coercive lower bound on $\mathrm{Re}(Q(\xi, \eta)^m)$ for $m \ge 1$. -/
theorem re_polyharmonicComplexQuad_pow_ge {N m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ ξ η : EuclideanSpace ℝ (Fin N),
      (1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m) - K * ‖η‖ ^ (2 * m) ≤
        ((polyharmonicComplexQuad ξ η) ^ m).re := by
  set ε : ℝ := (6 * (2 : ℝ) ^ m)⁻¹
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
    exact_mod_cast hnat
  have hε_pos : 0 < ε := by positivity
  have hε_inv : ε⁻¹ = 6 * (2 : ℝ) ^ m := inv_inv _
  have hε_le_one : ε ≤ 1 := by
    rw [show ε = (6 * (2 : ℝ) ^ m)⁻¹ from rfl, inv_le_one₀ (by positivity)]
    linarith
  have h3ε_le_one : 3 * ε ≤ 1 := by
    have : 3 * ε = (2 * (2 : ℝ) ^ m)⁻¹ := by
      rw [show ε = (6 * (2 : ℝ) ^ m)⁻¹ from rfl]
      field_simp
      ring
    rw [this, inv_le_one₀ (by positivity)]
    linarith
  set K : ℝ := (2 * ε⁻¹) ^ (2 * m) + ε⁻¹ ^ (2 * m)
  refine ⟨K, by positivity, fun ξ η ↦ ?_⟩
  set r : ℝ := ‖ξ‖
  set s : ℝ := ‖η‖
  set q : ℂ := polyharmonicComplexQuad ξ η
  set w : ℂ := q - ((r ^ 2 : ℝ) : ℂ)
  have hr : 0 ≤ r := norm_nonneg ξ
  have hs : 0 ≤ s := norm_nonneg η
  have hw : ‖w‖ ≤ s ^ 2 + 2 * r * s := norm_polyharmonicComplexQuad_sub_norm_sq ξ η
  by_cases hcase : s ≤ ε * r
  · have hw_bd : ‖w‖ ≤ 3 * ε * r ^ 2 := by
      have h1 : s ^ 2 ≤ (ε * r) ^ 2 := pow_le_pow_left₀ hs hcase 2
      have h2 : 2 * r * s ≤ 2 * r * (ε * r) := by gcongr
      have h3 : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [sq_nonneg r]
    have hq_eq : q = w + ((r ^ 2 : ℝ) : ℂ) := by simp [w]
    have hexp : q ^ m - ((r ^ (2 * m) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range m,
          w ^ (k + 1) * ((r ^ 2 : ℝ) : ℂ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℂ) := by
      rw [hq_eq, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        ← Complex.ofReal_pow, ← pow_mul, add_sub_cancel_right]
    have hnorm_diff : ‖q ^ m - ((r ^ (2 * m) : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ) * r ^ (2 * m) := by
      rw [hexp]
      calc ‖∑ k ∈ Finset.range m,
              w ^ (k + 1) * ((r ^ 2 : ℝ) : ℂ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℂ)‖
          ≤ ∑ k ∈ Finset.range m,
              ‖w ^ (k + 1) * ((r ^ 2 : ℝ) : ℂ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range m, (3 * ε * r ^ (2 * m)) * (m.choose (k + 1) : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < m := Finset.mem_range.mp hk
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_natCast,
              Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
            have hw_pow : ‖w‖ ^ (k + 1) ≤ (3 * ε) * (r ^ 2) ^ (k + 1) := by
              calc ‖w‖ ^ (k + 1)
                  ≤ (3 * ε * r ^ 2) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg w) hw_bd _
                _ = (3 * ε) ^ (k + 1) * (r ^ 2) ^ (k + 1) := mul_pow _ _ _
                _ ≤ (3 * ε) * (r ^ 2) ^ (k + 1) := by
                    gcongr
                    exact pow_le_of_le_one (by positivity) h3ε_le_one (Nat.succ_ne_zero k)
            have hr_pow : (r ^ 2) ^ (k + 1) * (r ^ 2) ^ (m - (k + 1)) = r ^ (2 * m) := by
              rw [← pow_add, Nat.add_sub_cancel' hk_lt, ← pow_mul]
            calc ‖w‖ ^ (k + 1) * (r ^ 2) ^ (m - (k + 1)) * (m.choose (k + 1) : ℝ)
                ≤ ((3 * ε) * (r ^ 2) ^ (k + 1)) * (r ^ 2) ^ (m - (k + 1)) *
                    (m.choose (k + 1) : ℝ) := by gcongr
              _ = (3 * ε * r ^ (2 * m)) * (m.choose (k + 1) : ℝ) := by
                  linear_combination (3 * ε * (m.choose (k + 1) : ℝ)) * hr_pow
        _ = (3 * ε * r ^ (2 * m)) * ∑ k ∈ Finset.range m, (m.choose (k + 1) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (3 * ε * r ^ (2 * m)) * (2 : ℝ) ^ m := by
            gcongr
            have hsum_le : ∑ k ∈ Finset.range m, (m.choose (k + 1) : ℝ) ≤
                ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) := by
              rw [Finset.sum_range_succ']
              linarith [show (0 : ℝ) ≤ (m.choose 0 : ℝ) by positivity]
            calc ∑ k ∈ Finset.range m, (m.choose (k + 1) : ℝ)
                ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) := hsum_le
              _ = ((∑ k ∈ Finset.range (m + 1), m.choose k : ℕ) : ℝ) := by push_cast; rfl
              _ = (2 : ℝ) ^ m := by rw [Nat.sum_range_choose]; push_cast; rfl
        _ = (1 / 2 : ℝ) * r ^ (2 * m) := by
            rw [show ε = (6 * (2 : ℝ) ^ m)⁻¹ from rfl]
            field_simp
            ring
    have hre_sub : r ^ (2 * m) - (q ^ m).re ≤ (1 / 2 : ℝ) * r ^ (2 * m) := by
      have h1 : r ^ (2 * m) - (q ^ m).re = (((r ^ (2 * m) : ℝ) : ℂ) - q ^ m).re := by
        rw [Complex.sub_re, Complex.ofReal_re]
      rw [h1]
      calc (((r ^ (2 * m) : ℝ) : ℂ) - q ^ m).re
          ≤ ‖((r ^ (2 * m) : ℝ) : ℂ) - q ^ m‖ := Complex.re_le_norm _
        _ = ‖q ^ m - ((r ^ (2 * m) : ℝ) : ℂ)‖ := norm_sub_rev _ _
        _ ≤ (1 / 2 : ℝ) * r ^ (2 * m) := hnorm_diff
    have hKs : 0 ≤ K * s ^ (2 * m) := by positivity
    linarith
  · push Not at hcase
    have hr_le : r ≤ ε⁻¹ * s := by
      have : r ≤ s / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
      simpa [div_eq_inv_mul] using this
    have h1_le_inv : (1 : ℝ) ≤ ε⁻¹ := by rw [hε_inv]; linarith
    have hrs : r + s ≤ (2 * ε⁻¹) * s := by nlinarith
    have hq_norm : ‖q‖ ≤ ((2 * ε⁻¹) * s) ^ 2 := by
      have h1 : ‖q‖ ≤ r ^ 2 + ‖w‖ := by
        calc ‖q‖ = ‖((r ^ 2 : ℝ) : ℂ) + w‖ := by simp [w]
          _ ≤ ‖((r ^ 2 : ℝ) : ℂ)‖ + ‖w‖ := norm_add_le _ _
          _ = r ^ 2 + ‖w‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
      have h2 : ‖q‖ ≤ (r + s) ^ 2 := by nlinarith
      exact h2.trans (pow_le_pow_left₀ (by positivity) hrs 2)
    have hqm_norm : ‖q ^ m‖ ≤ (2 * ε⁻¹) ^ (2 * m) * s ^ (2 * m) := by
      calc ‖q ^ m‖ = ‖q‖ ^ m := norm_pow q m
        _ ≤ (((2 * ε⁻¹) * s) ^ 2) ^ m := pow_le_pow_left₀ (norm_nonneg q) hq_norm m
        _ = ((2 * ε⁻¹) * s) ^ (2 * m) := by rw [← pow_mul]
        _ = (2 * ε⁻¹) ^ (2 * m) * s ^ (2 * m) := mul_pow _ _ _
    have hre_ge : -((2 * ε⁻¹) ^ (2 * m) * s ^ (2 * m)) ≤ (q ^ m).re := by
      have h1 : -(q ^ m).re ≤ ‖q ^ m‖ := by
        simpa using (Complex.re_le_norm (-(q ^ m)))
      linarith
    have hr_pow_le : (1 / 2 : ℝ) * r ^ (2 * m) ≤ ε⁻¹ ^ (2 * m) * s ^ (2 * m) := by
      have h1 : r ^ (2 * m) ≤ (ε⁻¹ * s) ^ (2 * m) := pow_le_pow_left₀ hr hr_le (2 * m)
      rw [mul_pow] at h1
      have h2 : 0 ≤ r ^ (2 * m) := by positivity
      linarith
    have hK_eq : K * s ^ (2 * m) =
        (2 * ε⁻¹) ^ (2 * m) * s ^ (2 * m) + ε⁻¹ ^ (2 * m) * s ^ (2 * m) := by
      simp [K, add_mul]
    linarith

/-! ### Part 2: Elementary Exponential Decay and Integrability Helpers -/

private lemma sub_one_le_pow_two_mul {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x - 1 ≤ x ^ (2 * m) := by
  rcases le_total x 1 with hx1 | hx1
  · linarith [pow_nonneg hx (2 * m)]
  · have h1 : x ^ 1 ≤ x ^ (2 * m) := pow_le_pow_right₀ hx1 (by omega)
    rw [pow_one] at h1
    linarith

private lemma one_add_pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ d * Real.exp (-a * u) ≤ ((d.factorial : ℝ) / a ^ d * Real.exp a) := by
  have h1 : (a * (1 + u)) ^ d / (d.factorial : ℝ) ≤ Real.exp (a * (1 + u)) :=
    Real.pow_div_factorial_le_exp (a * (1 + u)) (by positivity) d
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  have h2 : a ^ d * (1 + u) ^ d ≤ (d.factorial : ℝ) * (Real.exp a * Real.exp (a * u)) := by
    rw [mul_pow] at h1
    have hmul := (div_le_iff₀ hfac).mp h1
    rw [mul_add, mul_one, Real.exp_add] at hmul
    linarith
  have h3 : (1 + u) ^ d ≤ ((d.factorial : ℝ) / a ^ d * Real.exp a) * Real.exp (a * u) := by
    have had : (0 : ℝ) < a ^ d := by positivity
    rw [show (d.factorial : ℝ) / a ^ d * Real.exp a * Real.exp (a * u) =
      ((d.factorial : ℝ) * (Real.exp a * Real.exp (a * u))) / a ^ d by ring]
    exact (le_div_iff₀ had).mpr (by linarith)
  calc (1 + u) ^ d * Real.exp (-a * u)
      ≤ ((d.factorial : ℝ) / a ^ d * Real.exp a * Real.exp (a * u)) * Real.exp (-a * u) := by
        gcongr
    _ = ((d.factorial : ℝ) / a ^ d * Real.exp a) * (Real.exp (a * u) * Real.exp (-(a * u))) := by
        ring_nf
    _ = (d.factorial : ℝ) / a ^ d * Real.exp a := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma one_add_pow_mul_exp_neg_pow_le {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ d * Real.exp (-c * u ^ (2 * m)) ≤
      ((d.factorial : ℝ) / (c / 2) ^ d * Real.exp (3 * c / 2)) * Real.exp (-(c / 2 * u)) := by
  have h1 : (1 + u) ^ d * Real.exp (-(c / 2) * u) ≤
      (d.factorial : ℝ) / (c / 2) ^ d * Real.exp (c / 2) :=
    one_add_pow_mul_exp_neg_le (half_pos hc) d hu
  have h2 : -c * u ^ (2 * m) ≤ -c * (u - 1) := by
    have := sub_one_le_pow_two_mul hu hm
    nlinarith
  have h3 : Real.exp (-c * u ^ (2 * m)) ≤
      Real.exp c * (Real.exp (-(c / 2) * u) * Real.exp (-(c / 2 * u))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (1 + u) ^ d * Real.exp (-c * u ^ (2 * m))
      ≤ (1 + u) ^ d * (Real.exp c * (Real.exp (-(c / 2) * u) * Real.exp (-(c / 2 * u)))) := by
        gcongr
    _ = Real.exp c * ((1 + u) ^ d * Real.exp (-(c / 2) * u)) * Real.exp (-(c / 2 * u)) := by
        ring
    _ ≤ Real.exp c * ((d.factorial : ℝ) / (c / 2) ^ d * Real.exp (c / 2)) *
          Real.exp (-(c / 2 * u)) := by
        gcongr
    _ = ((d.factorial : ℝ) / (c / 2) ^ d * (Real.exp c * Real.exp (c / 2))) *
          Real.exp (-(c / 2 * u)) := by ring
    _ = ((d.factorial : ℝ) / (c / 2) ^ d * Real.exp (3 * c / 2)) * Real.exp (-(c / 2 * u)) := by
        rw [← Real.exp_add]
        congr 3
        ring

private lemma integrable_one_add_norm_pow_mul_exp_neg_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ d * Real.exp (-c * ‖x‖ ^ (2 * m))) μ := by
  set C : ℝ := (d.factorial : ℝ) / (c / 2) ^ d * Real.exp (3 * c / 2)
  have hdom : Integrable (fun x : E ↦ C * Real.exp (-(c / 2 * ‖x‖))) μ :=
    (TauCeti.integrable_exp_neg_mul_norm μ (half_pos hc)).const_mul C
  refine hdom.mono' ?_ (.of_forall fun x ↦ ?_)
  · exact ((continuous_const.add continuous_norm).pow d |>.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow (2 * m)))))
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_pow_mul_exp_neg_pow_le hm hc d (norm_nonneg x)

private lemma norm_prod_I_mul_add_mul_I_le {N : ℕ} (α : MultiIndex N)
    (ξ η : EuclideanSpace ℝ (Fin N)) :
    ‖∏ j : Fin N, (Complex.I * ((ξ j : ℂ) + (η j : ℂ) * Complex.I)) ^ α j‖ ≤
      (1 + ‖ξ‖) ^ MultiIndex.degree α * (1 + ‖η‖) ^ MultiIndex.degree α := by
  rw [norm_prod]
  calc ∏ j : Fin N, ‖(Complex.I * ((ξ j : ℂ) + (η j : ℂ) * Complex.I)) ^ α j‖
      ≤ ∏ j : Fin N, ((1 + ‖ξ‖) * (1 + ‖η‖)) ^ α j := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ (α j)
        rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖(ξ j : ℂ) + (η j : ℂ) * Complex.I‖
            ≤ ‖(ξ j : ℂ)‖ + ‖(η j : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ξ j| + |η j| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖ξ‖ + ‖η‖ := add_le_add (PiLp.norm_apply_le ξ j) (PiLp.norm_apply_le η j)
          _ ≤ (1 + ‖ξ‖) * (1 + ‖η‖) := by nlinarith [norm_nonneg ξ, norm_nonneg η]
    _ = ((1 + ‖ξ‖) * (1 + ‖η‖)) ^ (∑ j : Fin N, α j) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = (1 + ‖ξ‖) ^ MultiIndex.degree α * (1 + ‖η‖) ^ MultiIndex.degree α := by
        rw [MultiIndex.degree_def, mul_pow]

/-! ### Part 3: Weighted Oscillatory Fourier Integral, Smoothness, and Derivatives -/

/-- Complexified oscillatory polyharmonic Fourier integral with multi-index polynomial weight
$G_\alpha(y) = \int_{\mathbb{R}^N} \bigl(\prod_j (i\xi_j)^{\alpha_j}\bigr)
e^{-\|\xi\|^{2m} + i \langle \xi, y \rangle} \, d\xi$. -/
def polyharmonicFourierIntegral (N m : ℕ) (α : MultiIndex N)
    (y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ ξ : EuclideanSpace ℝ (Fin N),
    (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ α j) *
      Complex.exp (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, y⟫_ℝ : ℂ))

private def polyharmonicIntegrand (N m : ℕ) (α : MultiIndex N)
    (y ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ α j) *
    Complex.exp (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, y⟫_ℝ : ℂ))

private lemma norm_polyharmonicIntegrand_le {N m : ℕ} (α : MultiIndex N)
    (y ξ : EuclideanSpace ℝ (Fin N)) :
    ‖polyharmonicIntegrand N m α y ξ‖ ≤
      (1 + ‖ξ‖) ^ MultiIndex.degree α * Real.exp (-(1 : ℝ) * ‖ξ‖ ^ (2 * m)) := by
  unfold polyharmonicIntegrand
  rw [norm_mul, Complex.norm_exp]
  have hre : (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, y⟫_ℝ : ℂ)).re =
      -(1 : ℝ) * ‖ξ‖ ^ (2 * m) := by
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    simp
  rw [hre]
  have hprod := norm_prod_I_mul_add_mul_I_le α ξ 0
  simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, norm_zero, one_pow,
    mul_one] at hprod
  gcongr

private lemma continuous_polyharmonicIntegrand {N m : ℕ} (α : MultiIndex N)
    (y : EuclideanSpace ℝ (Fin N)) :
    Continuous (polyharmonicIntegrand N m α y) := by
  unfold polyharmonicIntegrand
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun j _ ↦ ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj j).continuous))).pow (α j)
  · refine Complex.continuous_exp.comp ?_
    refine Continuous.add ?_ ?_
    · exact (Complex.continuous_ofReal.comp (continuous_norm.pow (2 * m))).neg
    · exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))

private lemma integrable_polyharmonicIntegrand {N m : ℕ} (hm : 1 ≤ m) (α : MultiIndex N)
    (y : EuclideanSpace ℝ (Fin N)) :
    Integrable (polyharmonicIntegrand N m α y) volume := by
  refine (integrable_one_add_norm_pow_mul_exp_neg_pow (E := EuclideanSpace ℝ (Fin N))
    volume hm zero_lt_one (MultiIndex.degree α)).mono'
    (continuous_polyharmonicIntegrand α y).aestronglyMeasurable
    (.of_forall fun ξ ↦ norm_polyharmonicIntegrand_le α y ξ)

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hdiff : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    exact h1.cexp
  have hbd : ∀ t ∈ (Set.univ : Set ℝ),
      ‖deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) t‖ ≤ 1 := fun t _ ↦ by
    rw [(hdiff t).deriv, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
    simp
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
    (fun t _ ↦ (hdiff t).differentiableAt) hbd convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hlip

private lemma prod_I_mul_add_single {N : ℕ} (α : MultiIndex N) (k : Fin N) (z : Fin N → ℂ) :
    (∏ j : Fin N, (Complex.I * z j) ^ ((α + Pi.single k 1 : MultiIndex N) j)) =
      (Complex.I * z k) * ∏ j : Fin N, (Complex.I * z j) ^ α j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hhead : (Complex.I * z k) ^ ((α + Pi.single k 1 : MultiIndex N) k) =
      (Complex.I * z k) * (Complex.I * z k) ^ α k := by
    rw [Pi.add_apply, Pi.single_eq_same, pow_succ']
  have htail :
      ∏ j ∈ Finset.univ.erase k, (Complex.I * z j) ^ ((α + Pi.single k 1 : MultiIndex N) j) =
      ∏ j ∈ Finset.univ.erase k, (Complex.I * z j) ^ α j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
  rw [hhead, htail, mul_assoc]

private lemma hasFDerivAt_polyharmonicFourierIntegral {N m : ℕ} (hm : 1 ≤ m)
    (α : MultiIndex N) (y : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (polyharmonicFourierIntegral N m α)
      (∑ k : Fin N,
        (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
          (polyharmonicFourierIntegral N m (α + Pi.single k 1) y)) y := by
  let F' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ := fun ξ ↦
    (ContinuousLinearMap.lsmul ℝ ℂ (polyharmonicIntegrand N m α y ξ * Complex.I)).comp
      (Complex.ofRealCLM.comp (innerSL ℝ ξ))
  have hF_meas : ∀ᶠ z in 𝓝 y,
      AEStronglyMeasurable (polyharmonicIntegrand N m α z) volume :=
    Filter.Eventually.of_forall fun z ↦ (continuous_polyharmonicIntegrand α z).aestronglyMeasurable
  have hF_int : Integrable (polyharmonicIntegrand N m α y) volume :=
    integrable_polyharmonicIntegrand hm α y
  have hF'_cont : Continuous F' := by
    have h1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
          (polyharmonicIntegrand N m α y ξ * Complex.I)) :=
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).continuous.comp
        ((continuous_polyharmonicIntegrand α y).mul continuous_const)
    have h2 : Continuous (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        Complex.ofRealCLM.comp (innerSL ℝ ξ)) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N)) ℝ ℂ Complex.ofRealCLM).continuous.comp
        (innerSL ℝ).continuous
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N)) ℂ ℂ).continuous₂.comp₂ h1 h2
  have hF'_meas : AEStronglyMeasurable F' volume := hF'_cont.aestronglyMeasurable
  let bound : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun ξ ↦ (1 + ‖ξ‖) ^ (MultiIndex.degree α + 1) * Real.exp (-(1 : ℝ) * ‖ξ‖ ^ (2 * m))
  have hbound_int : Integrable bound volume :=
    integrable_one_add_norm_pow_mul_exp_neg_pow (E := EuclideanSpace ℝ (Fin N))
      volume hm zero_lt_one (MultiIndex.degree α + 1)
  have hlip : ∀ᵐ ξ ∂volume,
      LipschitzOnWith (Real.nnabs (bound ξ))
        (fun z ↦ polyharmonicIntegrand N m α z ξ) Set.univ := .of_forall fun ξ ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_nnabs, abs_of_nonneg (by positivity : 0 ≤ bound ξ)]
    unfold polyharmonicIntegrand
    have hsplit :
        (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ α j) *
            Complex.exp (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, z₁⟫_ℝ : ℂ)) -
          (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ α j) *
            Complex.exp (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, z₂⟫_ℝ : ℂ)) =
        (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ α j) *
          Complex.exp (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (⟪ξ, z₁⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪ξ, z₂⟫_ℝ : ℂ))) := by
      rw [Complex.exp_add, Complex.exp_add]
      ring
    rw [hsplit, norm_mul, norm_mul, Complex.norm_exp]
    have hre : (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ)).re = -(1 : ℝ) * ‖ξ‖ ^ (2 * m) := by
      rw [Complex.neg_re, Complex.ofReal_re]
      ring
    rw [hre]
    have hprod := norm_prod_I_mul_add_mul_I_le α ξ 0
    simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, norm_zero, one_pow,
      mul_one] at hprod
    have hexp_diff :
        ‖Complex.exp (Complex.I * (⟪ξ, z₁⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪ξ, z₂⟫_ℝ : ℂ))‖ ≤ ‖ξ‖ * ‖z₁ - z₂‖ := by
      calc ‖Complex.exp (Complex.I * (⟪ξ, z₁⟫_ℝ : ℂ)) -
              Complex.exp (Complex.I * (⟪ξ, z₂⟫_ℝ : ℂ))‖
          ≤ |⟪ξ, z₁⟫_ℝ - ⟪ξ, z₂⟫_ℝ| := norm_exp_I_mul_sub_le _ _
        _ = |⟪ξ, z₁ - z₂⟫_ℝ| := by rw [inner_sub_right]
        _ ≤ ‖ξ‖ * ‖z₁ - z₂‖ := abs_real_inner_le_norm ξ (z₁ - z₂)
    calc ‖∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ α j‖ *
            Real.exp (-(1 : ℝ) * ‖ξ‖ ^ (2 * m)) *
            ‖Complex.exp (Complex.I * (⟪ξ, z₁⟫_ℝ : ℂ)) -
              Complex.exp (Complex.I * (⟪ξ, z₂⟫_ℝ : ℂ))‖
        ≤ (1 + ‖ξ‖) ^ MultiIndex.degree α * Real.exp (-(1 : ℝ) * ‖ξ‖ ^ (2 * m)) *
            (‖ξ‖ * ‖z₁ - z₂‖) := by gcongr
      _ ≤ (1 + ‖ξ‖) ^ MultiIndex.degree α * Real.exp (-(1 : ℝ) * ‖ξ‖ ^ (2 * m)) *
            ((1 + ‖ξ‖) * ‖z₁ - z₂‖) := by gcongr; linarith
      _ = bound ξ * ‖z₁ - z₂‖ := by simp only [bound, pow_succ]; ring
  have hdiff : ∀ᵐ ξ ∂volume,
      HasFDerivAt (fun z ↦ polyharmonicIntegrand N m α z ξ) (F' ξ) y := .of_forall fun ξ ↦ by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ (⟪ξ, z⟫_ℝ : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ ξ)) y :=
      (Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦
        -((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, z⟫_ℝ : ℂ))
        ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
          (Complex.ofRealCLM.comp (innerSL ℝ ξ))) y :=
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).hasFDerivAt.comp y hlin).const_add
        (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ))
    have h2 : HasFDerivAt (fun z ↦ Complex.exp (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) +
          Complex.I * (⟪ξ, z⟫_ℝ : ℂ)))
        ((ContinuousLinearMap.lsmul ℝ ℂ
          (Complex.exp (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, y⟫_ℝ : ℂ)))).comp
          ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
            (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) y := by
      have hcexp := ((Complex.hasDerivAt_exp
        (-((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) + Complex.I * (⟪ξ, y⟫_ℝ : ℂ))).hasFDerivAt).restrictScalars ℝ
      refine (hcexp.comp y h1).congr_fderiv ?_
      ext v
      simp [mul_comm]
    have h3 := (ContinuousLinearMap.lsmul ℝ ℂ
      (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ α j)).hasFDerivAt.comp y h2
    refine h3.congr_fderiv ?_
    ext v
    simp [F', polyharmonicIntegrand]
    ring
  have hmain := hasFDerivAt_integral_of_dominated_loc_of_lip
    (F := fun z ξ ↦ polyharmonicIntegrand N m α z ξ) (F' := F') (bound := bound)
    (s := Set.univ) Filter.univ_mem hF_meas hF_int hF'_meas hlip hbound_int hdiff
  have hclm_eq : (∫ ξ, F' ξ) =
      ∑ k : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
        (polyharmonicFourierIntegral N m (α + Pi.single k 1) y) := by
    ext v
    rw [ContinuousLinearMap.integral_apply hmain.1]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Complex.real_smul]
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin N),
        F' ξ v = ∑ k : Fin N, (v k : ℂ) * polyharmonicIntegrand N m (α + Pi.single k 1) y ξ := by
      intro ξ
      simp only [F', ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
      have hinner : (⟪ξ, v⟫_ℝ : ℂ) = ∑ k : Fin N, (v k : ℂ) * (ξ k : ℂ) := by
        rw [PiLp.inner_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [RCLike.inner_apply]
      rw [hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold polyharmonicIntegrand
      rw [prod_I_mul_add_single α k (fun j ↦ (ξ j : ℂ))]
      ring
    simp_rw [hpt]
    have hsum_int : ∀ s : Finset (Fin N),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin N) ↦
          ∑ k ∈ s, (v k : ℂ) * polyharmonicIntegrand N m (α + Pi.single k 1) y ξ) volume ∧
        (∫ ξ : EuclideanSpace ℝ (Fin N),
          ∑ k ∈ s, (v k : ℂ) * polyharmonicIntegrand N m (α + Pi.single k 1) y ξ) =
        ∑ k ∈ s, ∫ ξ : EuclideanSpace ℝ (Fin N),
          (v k : ℂ) * polyharmonicIntegrand N m (α + Pi.single k 1) y ξ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | @insert a s ha ih =>
        have ha_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin N) ↦
            (v a : ℂ) * polyharmonicIntegrand N m (α + Pi.single a 1) y ξ) volume :=
          (integrable_polyharmonicIntegrand hm (α + Pi.single a 1) y).const_mul (v a : ℂ)
        refine ⟨?_, ?_⟩
        · simp_rw [Finset.sum_insert ha]
          exact ha_int.add ih.1
        · simp_rw [Finset.sum_insert ha]
          rw [integral_add ha_int ih.1, ih.2]
    rw [(hsum_int Finset.univ).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    rfl
  exact hmain.2.congr_fderiv hclm_eq

/-- Smoothness of `polyharmonicFourierIntegral N m α` for all `1 ≤ m` and multi-indices `α`. -/
theorem contDiff_polyharmonicFourierIntegral {N m : ℕ} (hm : 1 ≤ m) (α : MultiIndex N) :
    ContDiff ℝ ∞ (polyharmonicFourierIntegral N m α) := by
  have hnat : ∀ n : ℕ, ∀ β : MultiIndex N,
      ContDiff ℝ (n : ℕ) (polyharmonicFourierIntegral N m β) := by
    intro n
    induction n with
    | zero =>
      intro β
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun y ↦
        (hasFDerivAt_polyharmonicFourierIntegral hm β y).continuousAt
    | succ n ih =>
      intro β
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun y ↦ (hasFDerivAt_polyharmonicFourierIntegral hm β y).differentiableAt,
        fun h ↦ absurd h (by simp), fun v ↦ ?_⟩
      have hfun : (fun y ↦ fderiv ℝ (polyharmonicFourierIntegral N m β) y v) =
          fun y ↦ ∑ k : Fin N,
            (v k : ℂ) * polyharmonicFourierIntegral N m (β + Pi.single k 1) y := by
        ext y
        rw [(hasFDerivAt_polyharmonicFourierIntegral hm β y).fderiv]
        simp [Complex.real_smul]
      rw [hfun]
      exact ContDiff.sum fun k _ ↦ contDiff_const.mul (ih (β + Pi.single k 1))
  exact contDiff_infty.mpr fun n ↦ hnat n α

/-- Partial derivatives of the base oscillatory integral match the weighted integrals. -/
theorem coordMultiDeriv_polyharmonicFourierIntegral {N m : ℕ} (hm : 1 ≤ m) (α : MultiIndex N)
    (y : EuclideanSpace ℝ (Fin N)) :
    HigherOrderElliptic.coordMultiDeriv α (polyharmonicFourierIntegral N m 0) y =
      polyharmonicFourierIntegral N m α y := by
  suffices h : ∀ d : ℕ, ∀ β : MultiIndex N, MultiIndex.degree β = d →
      ∀ z : EuclideanSpace ℝ (Fin N),
        HigherOrderElliptic.coordMultiDeriv β (polyharmonicFourierIntegral N m 0) z =
          polyharmonicFourierIntegral N m β z from
    h (MultiIndex.degree α) α rfl y
  intro d
  induction d with
  | zero =>
    intro β hβ z
    have h0 : β = 0 := MultiIndex.degree_eq_zero_iff.mp hβ
    subst h0
    simp
  | succ d ih =>
    intro β hβ z
    have hne : ∑ i : Fin N, β i ≠ 0 := by rw [← MultiIndex.degree_def]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let γ : MultiIndex N := β - Pi.single i 1
    have hβ_eq : β = Pi.single i 1 + γ := by
      ext j
      by_cases hji : j = i
      · subst hji; simp only [γ, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [γ, hji]
    have hγ_deg : MultiIndex.degree γ = d := by
      have hadd := MultiIndex.degree_add (Pi.single i 1) γ
      rw [← hβ_eq, MultiIndex.degree_single] at hadd
      omega
    have hih : HigherOrderElliptic.coordMultiDeriv γ (polyharmonicFourierIntegral N m 0) =
        polyharmonicFourierIntegral N m γ := funext (ih γ hγ_deg)
    rw [hβ_eq, HigherOrderElliptic.coordMultiDeriv_single_add i γ
      ((contDiff_polyharmonicFourierIntegral hm 0).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)), hih,
      (hasFDerivAt_polyharmonicFourierIntegral hm γ z).fderiv]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Complex.real_smul]
    rw [Finset.sum_eq_single i]
    · simp [add_comm]
    · intro k _ hki
      simp [hki]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem

/-! ### Part 4: Multi-Dimensional Cauchy Contour Shift -/

private def shiftedIntegrand {N : ℕ} (m : ℕ) (α : MultiIndex N)
    (y η ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  (∏ j : Fin N, (Complex.I * ((ξ j : ℂ) + (η j : ℂ) * Complex.I)) ^ α j) *
    Complex.exp (-(polyharmonicComplexQuad ξ η) ^ m +
      Complex.I * ∑ j : Fin N, ((ξ j : ℂ) + (η j : ℂ) * Complex.I) * (y j : ℂ))

private lemma shiftedIntegrand_zero {N : ℕ} (m : ℕ) (α : MultiIndex N)
    (y ξ : EuclideanSpace ℝ (Fin N)) :
    shiftedIntegrand m α y 0 ξ = polyharmonicIntegrand N m α y ξ := by
  unfold shiftedIntegrand polyharmonicIntegrand
  have hq : polyharmonicComplexQuad ξ 0 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [polyharmonicComplexQuad_eq]
    simp
  have hpow : (polyharmonicComplexQuad ξ 0) ^ m = ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) := by
    rw [hq, ← Complex.ofReal_pow, ← pow_mul]
  have hinner : ∑ j : Fin N, (ξ j : ℂ) * (y j : ℂ) = (⟪ξ, y⟫_ℝ : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, hpow, hinner]

private lemma re_I_mul_sum_shift {N : ℕ} (ξ η y : EuclideanSpace ℝ (Fin N)) :
    (Complex.I * ∑ j : Fin N, ((ξ j : ℂ) + (η j : ℂ) * Complex.I) * (y j : ℂ)).re =
      -⟪η, y⟫_ℝ := by
  rw [Finset.mul_sum, Complex.re_sum, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : Complex.I * (((ξ j : ℂ) + (η j : ℂ) * Complex.I) * (y j : ℂ)) =
      ((-(η j * y j) : ℝ) : ℂ) + ((ξ j * y j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hterm]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_shiftedIntegrand_le {N m : ℕ} {K : ℝ}
    (hK : ∀ ξ η : EuclideanSpace ℝ (Fin N),
      (1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m) - K * ‖η‖ ^ (2 * m) ≤
        ((polyharmonicComplexQuad ξ η) ^ m).re)
    (α : MultiIndex N) (y η ξ : EuclideanSpace ℝ (Fin N)) :
    ‖shiftedIntegrand m α y η ξ‖ ≤
      ((1 + ‖η‖) ^ MultiIndex.degree α * Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ)) *
        ((1 + ‖ξ‖) ^ MultiIndex.degree α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m))) := by
  unfold shiftedIntegrand
  rw [norm_mul, Complex.norm_exp, Complex.add_re, Complex.neg_re, re_I_mul_sum_shift]
  have hre : -((polyharmonicComplexQuad ξ η) ^ m).re + -⟪η, y⟫_ℝ ≤
      (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ) + -(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m) := by
    linarith [hK ξ η]
  have hexp : Real.exp (-((polyharmonicComplexQuad ξ η) ^ m).re + -⟪η, y⟫_ℝ) ≤
      Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hre
  have hprod := norm_prod_I_mul_add_mul_I_le α ξ η
  calc ‖∏ j : Fin N, (Complex.I * ((ξ j : ℂ) + (η j : ℂ) * Complex.I)) ^ α j‖ *
          Real.exp (-((polyharmonicComplexQuad ξ η) ^ m).re + -⟪η, y⟫_ℝ)
      ≤ ((1 + ‖ξ‖) ^ MultiIndex.degree α * (1 + ‖η‖) ^ MultiIndex.degree α) *
          (Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m))) := by gcongr
    _ = ((1 + ‖η‖) ^ MultiIndex.degree α * Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ)) *
          ((1 + ‖ξ‖) ^ MultiIndex.degree α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m))) := by
        ring

private lemma continuous_shiftedIntegrand {N m : ℕ} (α : MultiIndex N)
    (y η : EuclideanSpace ℝ (Fin N)) :
    Continuous (shiftedIntegrand m α y η) := by
  unfold shiftedIntegrand polyharmonicComplexQuad
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun j _ ↦ ?_
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj j).continuous)).add continuous_const)).pow (α j)
  · refine Complex.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine ((continuous_finsetSum _ fun j _ ↦ ?_).pow m).neg
      exact ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj j).continuous)).add continuous_const).pow 2
    · refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
      exact ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj j).continuous)).add continuous_const).mul continuous_const

private lemma integrable_shiftedIntegrand {N m : ℕ} (hm : 1 ≤ m) (α : MultiIndex N)
    (y η : EuclideanSpace ℝ (Fin N)) :
    Integrable (shiftedIntegrand m α y η) volume := by
  obtain ⟨K, _, hK⟩ := re_polyharmonicComplexQuad_pow_ge (N := N) hm
  refine ((integrable_one_add_norm_pow_mul_exp_neg_pow (E := EuclideanSpace ℝ (Fin N))
    volume hm (by norm_num : (0 : ℝ) < 1 / 2) (MultiIndex.degree α)).const_mul
    ((1 + ‖η‖) ^ MultiIndex.degree α * Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ))).mono'
    (continuous_shiftedIntegrand α y η).aestronglyMeasurable
    (.of_forall fun ξ ↦ norm_shiftedIntegrand_le hK α y η ξ)

private lemma tendsto_one_add_abs_pow_mul_exp_neg_pow_atTop {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    Tendsto (fun T : ℝ ↦ (1 + |T|) ^ d * Real.exp (-(1 / 2 : ℝ) * |T| ^ (2 * m)))
      atTop (𝓝 0) := by
  set C : ℝ := (d.factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ d * Real.exp (3 * (1 / 2 : ℝ) / 2)
  have hupper : Tendsto (fun T : ℝ ↦ C * Real.exp (-((1 / 2 : ℝ) / 2 * T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ -((1 / 2 : ℝ) / 2 * T)) atTop atBot := by
      simpa [neg_mul] using (tendsto_id.const_mul_atTop_of_neg
        (by norm_num : -((1 / 2 : ℝ) / 2) < 0))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  refine squeeze_zero' (.of_forall fun T ↦ by positivity) ?_ hupper
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hbd := one_add_pow_mul_exp_neg_pow_le hm (by norm_num : (0 : ℝ) < 1 / 2) d (abs_nonneg T)
  simpa [C, abs_of_nonneg hT] using hbd

private lemma integral_add_mul_I_eq_of_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {b C : ℝ} {d m : ℕ} (hm : 1 ≤ m)
    (hbound : ∀ x t : ℝ, t ∈ Set.uIcc 0 b →
      ‖h ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * ((1 + |x|) ^ d * Real.exp (-(1 / 2 : ℝ) * |x| ^ (2 * m)))) :
    ∫ x : ℝ, h ((x : ℂ) + (b : ℂ) * Complex.I) = ∫ x : ℝ, h (x : ℂ) := by
  have hint_dom : Integrable
      (fun x : ℝ ↦ C * ((1 + |x|) ^ d * Real.exp (-(1 / 2 : ℝ) * |x| ^ (2 * m)))) volume := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm_pow_mul_exp_neg_pow (E := ℝ) volume hm
        (by norm_num : (0 : ℝ) < 1 / 2) d).const_mul C
  have hint0 : Integrable (fun x : ℝ ↦ h (x : ℂ)) volume := by
    refine hint_dom.mono' (hh.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    simpa using hbound x 0 Set.left_mem_uIcc
  have hintb : Integrable (fun x : ℝ ↦ h ((x : ℂ) + (b : ℂ) * Complex.I)) volume := by
    refine hint_dom.mono'
      (hh.continuous.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      (.of_forall fun x ↦ hbound x b Set.right_mem_uIcc)
  have hrect : ∀ T : ℝ,
      (∫ x : ℝ in (-T)..T, h (x : ℂ)) -
        (∫ x : ℝ in (-T)..T, h ((x : ℂ) + (b : ℂ) * Complex.I)) +
        Complex.I • (∫ t : ℝ in (0 : ℝ)..b, h ((T : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t : ℝ in (0 : ℝ)..b, h (((-T : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    intro T
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      ((-T : ℝ) : ℂ) ((T : ℂ) + (b : ℂ) * Complex.I) hh.differentiableOn
    simpa [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] using h0
  have hlim0 : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in (-T)..T, h (x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, h (x : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have hlimb : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in (-T)..T, h ((x : ℂ) + (b : ℂ) * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, h ((x : ℂ) + (b : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hintb tendsto_neg_atTop_atBot tendsto_id
  have hlim_vert : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun T : ℝ ↦
        Complex.I • ∫ t : ℝ in (0 : ℝ)..b, h (((s * T : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro s hs
    refine squeeze_zero_norm (a := fun T : ℝ ↦
      (C * |b|) * ((1 + |T|) ^ d * Real.exp (-(1 / 2 : ℝ) * |T| ^ (2 * m)))) ?_ ?_
    · intro T
      rw [norm_smul, Complex.norm_I, one_mul]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := b)
        (C := C * ((1 + |T|) ^ d * Real.exp (-(1 / 2 : ℝ) * |T| ^ (2 * m))))
        (f := fun t : ℝ ↦ h (((s * T : ℝ) : ℂ) + (t : ℂ) * Complex.I)) fun t ht ↦ by
          have ht' : t ∈ Set.uIcc 0 b := Set.uIoc_subset_uIcc ht
          have hst : |s * T| = |T| := by rw [abs_mul, hs, one_mul]
          simpa [hst] using hbound (s * T) t ht'
      simpa [sub_zero, mul_assoc, mul_comm, mul_left_comm] using hbd
    · simpa using (tendsto_one_add_abs_pow_mul_exp_neg_pow_atTop hm d).const_mul (C * |b|)
  have hlim_right : Tendsto (fun T : ℝ ↦
      Complex.I • ∫ t : ℝ in (0 : ℝ)..b, h ((T : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hlim_vert 1 (by norm_num)
  have hlim_left : Tendsto (fun T : ℝ ↦
      Complex.I • ∫ t : ℝ in (0 : ℝ)..b, h (((-T : ℝ) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hlim_vert (-1) (by norm_num)
  have hlim_all : Tendsto (fun T : ℝ ↦
      (∫ x : ℝ in (-T)..T, h (x : ℂ)) -
        (∫ x : ℝ in (-T)..T, h ((x : ℂ) + (b : ℂ) * Complex.I)) +
        Complex.I • (∫ t : ℝ in (0 : ℝ)..b, h ((T : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t : ℝ in (0 : ℝ)..b, h (((-T : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ x : ℝ, h (x : ℂ)) - (∫ x : ℝ, h ((x : ℂ) + (b : ℂ) * Complex.I)) + 0 - 0)) :=
    ((hlim0.sub hlimb).add hlim_right).sub hlim_left
  have hlim_zero : Tendsto (fun T : ℝ ↦
      (∫ x : ℝ in (-T)..T, h (x : ℂ)) -
        (∫ x : ℝ in (-T)..T, h ((x : ℂ) + (b : ℂ) * Complex.I)) +
        Complex.I • (∫ t : ℝ in (0 : ℝ)..b, h ((T : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t : ℝ in (0 : ℝ)..b, h (((-T : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    simp_rw [hrect]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim_all hlim_zero
  simp only [add_zero, sub_zero] at heq
  exact (sub_eq_zero.mp heq).symm

private lemma differentiable_insertNth_apply {n : ℕ} (j₀ j : Fin (n + 1)) (c : Fin n → ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ j₀.insertNth (α := fun _ ↦ ℂ) z c j) := by
  induction j using j₀.succAboveCases with
  | x => simp
  | p i => simp

private lemma insertNth_complex_eq {n : ℕ} (j₀ : Fin (n + 1)) (x t : ℝ) (ξ' η' : Fin n → ℝ)
    (j : Fin (n + 1)) :
    j₀.insertNth (α := fun _ ↦ ℂ) ((x : ℂ) + (t : ℂ) * Complex.I)
        (fun i ↦ (ξ' i : ℂ) + (η' i : ℂ) * Complex.I) j =
      ((j₀.insertNth (α := fun _ ↦ ℝ) x ξ' j : ℝ) : ℂ) +
        ((j₀.insertNth (α := fun _ ↦ ℝ) t η' j : ℝ) : ℂ) * Complex.I := by
  induction j using j₀.succAboveCases with
  | x => simp
  | p i => simp

private lemma norm_toLp_le_of_abs_le {N : ℕ} (u v : EuclideanSpace ℝ (Fin N))
    (h : ∀ j : Fin N, |u j| ≤ |v j|) : ‖u‖ ≤ ‖v‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma integral_shiftedIntegrand_step {n m : ℕ} (hm : 1 ≤ m) (α : MultiIndex (n + 1))
    (y η : EuclideanSpace ℝ (Fin (n + 1))) (j₀ : Fin (n + 1))
    (η' : Fin n → ℝ) (hη'_le : ∀ i : Fin n, |η' i| ≤ |η (j₀.succAbove i)|) :
    ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth (η j₀) η')) ξ =
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth 0 η')) ξ := by
  obtain ⟨K, hK_pos, hK⟩ := re_polyharmonicComplexQuad_pow_ge (N := n + 1) hm
  let eLp := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have hmp_Lp : MeasurePreserving eLp.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
  let ePi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀
  have hmp_Pi : MeasurePreserving ePi volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀
  have hrewrite : ∀ b : ℝ,
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η')) ξ =
        ∫ ξ' : Fin n → ℝ, ∫ x : ℝ,
          shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η'))
            (WithLp.toLp 2 (j₀.insertNth x ξ')) := by
    intro b
    have hint1 : Integrable
        (shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η'))) volume :=
      integrable_shiftedIntegrand hm α y _
    have hstep1 :
        ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
            shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η')) ξ =
          ∫ x : Fin (n + 1) → ℝ,
            shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η')) (WithLp.toLp 2 x) := by
      have := hmp_Lp.symm.integral_comp'
        (g := shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η')))
      simpa [eLp] using this.symm
    have hint2 : Integrable (fun x : Fin (n + 1) → ℝ ↦
        shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η')) (WithLp.toLp 2 x)) volume :=
      (hmp_Lp.symm.integrable_comp_emb eLp.measurableEmbedding).mpr hint1
    have hstep2 :
        ∫ x : Fin (n + 1) → ℝ,
            shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η')) (WithLp.toLp 2 x) =
          ∫ p : ℝ × (Fin n → ℝ),
            shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η'))
              (WithLp.toLp 2 (j₀.insertNth p.1 p.2)) := by
      have := hmp_Pi.symm.integral_comp' (g := fun x : Fin (n + 1) → ℝ ↦
        shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η')) (WithLp.toLp 2 x))
      simpa [ePi] using this.symm
    have hint3 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth b η'))
          (WithLp.toLp 2 (j₀.insertNth p.1 p.2))) (volume.prod volume) := by
      have hcomp := (hmp_Pi.symm.integrable_comp_emb ePi.symm.measurableEmbedding).mpr hint2
      rw [Measure.volume_eq_prod] at hcomp
      exact hcomp
    rw [hstep1, hstep2, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint3]
  rw [hrewrite (η j₀), hrewrite 0]
  refine integral_congr_ae (.of_forall fun ξ' ↦ ?_)
  let c : Fin n → ℂ := fun i ↦ (ξ' i : ℂ) + (η' i : ℂ) * Complex.I
  let h : ℂ → ℂ := fun z ↦
    (∏ j : Fin (n + 1), (Complex.I * j₀.insertNth (α := fun _ ↦ ℂ) z c j) ^ α j) *
      Complex.exp (-(∑ j : Fin (n + 1), (j₀.insertNth (α := fun _ ↦ ℂ) z c j) ^ 2) ^ m +
        Complex.I * ∑ j : Fin (n + 1), j₀.insertNth (α := fun _ ↦ ℂ) z c j * (y j : ℂ))
  have hh_diff : Differentiable ℂ h := by
    refine Differentiable.mul ?_ ?_
    · have hprod : ∀ s : Finset (Fin (n + 1)),
          Differentiable ℂ (fun z : ℂ ↦
            ∏ j ∈ s, (Complex.I * j₀.insertNth (α := fun _ ↦ ℂ) z c j) ^ α j) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (((differentiable_insertNth_apply j₀ a c).const_mul Complex.I).pow (α a)).mul ih
      exact hprod Finset.univ
    · refine Differentiable.cexp (Differentiable.add ?_ ?_)
      · exact (Differentiable.fun_sum fun j _ ↦
          (differentiable_insertNth_apply j₀ j c).pow 2).pow m |>.neg
      · exact (Differentiable.fun_sum fun j _ ↦
          (differentiable_insertNth_apply j₀ j c).mul (differentiable_const _)).const_mul Complex.I
  have hh_eq : ∀ x t : ℝ, h ((x : ℂ) + (t : ℂ) * Complex.I) =
      shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth t η'))
        (WithLp.toLp 2 (j₀.insertNth x ξ')) := fun x t ↦ by
    simp only [h, shiftedIntegrand, polyharmonicComplexQuad, c, insertNth_complex_eq]
  set ξ₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (j₀.insertNth 0 ξ')
  set C₁ : ℝ := ((1 + ‖η‖) ^ MultiIndex.degree α *
    Real.exp (K * ‖η‖ ^ (2 * m) + ‖η‖ * ‖y‖)) * (1 + ‖ξ₀‖) ^ MultiIndex.degree α
  have h1d := integral_add_mul_I_eq_of_entire hh_diff (b := η j₀) (C := C₁)
    (d := MultiIndex.degree α) hm fun x t ht ↦ by
      rw [hh_eq x t]
      set ξ_x : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (j₀.insertNth x ξ')
      set η_t : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (j₀.insertNth t η')
      have ht_abs : |t| ≤ |η j₀| := by
        rw [Set.mem_uIcc] at ht
        rcases le_total 0 (η j₀) with hb | hb
        · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonneg hb]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonneg hb]; linarith
        · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonpos hb]; linarith
          · rw [abs_of_nonpos h2, abs_of_nonpos hb]; linarith
      have hη_norm : ‖η_t‖ ≤ ‖η‖ := by
        refine norm_toLp_le_of_abs_le η_t η fun j ↦ ?_
        induction j using j₀.succAboveCases with
        | x => simpa [η_t] using ht_abs
        | p i => simpa [η_t] using hη'_le i
      have hξ_ge : |x| ≤ ‖ξ_x‖ := by
        have h1 := PiLp.norm_apply_le ξ_x j₀
        simpa [ξ_x, Real.norm_eq_abs] using h1
      have hξ_le : ‖ξ_x‖ ≤ ‖ξ₀‖ + |x| := by
        have hdiff : ξ_x = ξ₀ + EuclideanSpace.single j₀ x := by
          ext j
          induction j using j₀.succAboveCases with
          | x => simp [ξ_x, ξ₀]
          | p i => simp [ξ_x, ξ₀, Fin.succAbove_ne]
        rw [hdiff]
        calc ‖ξ₀ + EuclideanSpace.single j₀ x‖
            ≤ ‖ξ₀‖ + ‖EuclideanSpace.single j₀ x‖ := norm_add_le _ _
          _ = ‖ξ₀‖ + |x| := by rw [PiLp.norm_single, Real.norm_eq_abs]
      have h1add : 1 + ‖ξ_x‖ ≤ (1 + ‖ξ₀‖) * (1 + |x|) := by
        nlinarith [norm_nonneg ξ₀, abs_nonneg x]
      have hinner_bd : -⟪η_t, y⟫_ℝ ≤ ‖η‖ * ‖y‖ := by
        calc -⟪η_t, y⟫_ℝ ≤ |⟪η_t, y⟫_ℝ| := neg_le_abs _
          _ ≤ ‖η_t‖ * ‖y‖ := abs_real_inner_le_norm η_t y
          _ ≤ ‖η‖ * ‖y‖ := by gcongr
      have hexp_η : K * ‖η_t‖ ^ (2 * m) - ⟪η_t, y⟫_ℝ ≤ K * ‖η‖ ^ (2 * m) + ‖η‖ * ‖y‖ := by
        have hpow := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg η_t) hη_norm (2 * m)) hK_pos.le
        linarith
      have hexp_ξ : -(1 / 2 : ℝ) * ‖ξ_x‖ ^ (2 * m) ≤ -(1 / 2 : ℝ) * |x| ^ (2 * m) := by
        linarith [pow_le_pow_left₀ (abs_nonneg x) hξ_ge (2 * m)]
      calc ‖shiftedIntegrand m α y η_t ξ_x‖
          ≤ ((1 + ‖η_t‖) ^ MultiIndex.degree α *
              Real.exp (K * ‖η_t‖ ^ (2 * m) - ⟪η_t, y⟫_ℝ)) *
              ((1 + ‖ξ_x‖) ^ MultiIndex.degree α *
                Real.exp (-(1 / 2 : ℝ) * ‖ξ_x‖ ^ (2 * m))) :=
            norm_shiftedIntegrand_le hK α y η_t ξ_x
        _ ≤ ((1 + ‖η‖) ^ MultiIndex.degree α *
              Real.exp (K * ‖η‖ ^ (2 * m) + ‖η‖ * ‖y‖)) *
              (((1 + ‖ξ₀‖) * (1 + |x|)) ^ MultiIndex.degree α *
                Real.exp (-(1 / 2 : ℝ) * |x| ^ (2 * m))) := by
            gcongr
        _ = C₁ * ((1 + |x|) ^ MultiIndex.degree α *
              Real.exp (-(1 / 2 : ℝ) * |x| ^ (2 * m))) := by
            rw [mul_pow]; simp only [C₁]; ring
  have hh0 : ∀ x : ℝ, h (x : ℂ) =
      shiftedIntegrand m α y (WithLp.toLp 2 (j₀.insertNth 0 η'))
        (WithLp.toLp 2 (j₀.insertNth x ξ')) := fun x ↦ by
    simpa using hh_eq x 0
  simpa only [hh_eq, hh0] using h1d

/-- Multi-dimensional Cauchy contour shift $\xi \mapsto \xi + i \eta$ for
`polyharmonicFourierIntegral N m α`. -/
theorem polyharmonicFourierIntegral_contour_shift {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (α : MultiIndex N) (y η : EuclideanSpace ℝ (Fin N)) :
    polyharmonicFourierIntegral N m α y =
      ∫ ξ : EuclideanSpace ℝ (Fin N),
        (∏ j : Fin N, (Complex.I * ((ξ j : ℂ) + (η j : ℂ) * Complex.I)) ^ α j) *
          Complex.exp (-(polyharmonicComplexQuad ξ η) ^ m +
            Complex.I * ∑ j : Fin N, ((ξ j : ℂ) + (η j : ℂ) * Complex.I) * (y j : ℂ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let ηTrunc : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
    WithLp.toLp 2 (fun j : Fin (n + 1) ↦ if j.1 < k then η j else 0)
  have hstep : ∀ k : ℕ, k ≤ n + 1 →
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), shiftedIntegrand m α y (ηTrunc k) ξ =
        ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), shiftedIntegrand m α y 0 ξ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : ηTrunc 0 = 0 := by ext j; simp [ηTrunc]
      rw [h0]
    | succ k ih =>
      intro hk
      have hk_lt : k < n + 1 := Nat.lt_of_succ_le hk
      let j₀ : Fin (n + 1) := ⟨k, hk_lt⟩
      let η' : Fin n → ℝ := fun i ↦ ηTrunc k (j₀.succAbove i)
      have htrunc_k : ηTrunc k = WithLp.toLp 2 (j₀.insertNth 0 η') := by
        ext j
        induction j using j₀.succAboveCases with
        | x => simp [ηTrunc, j₀]
        | p i => simp [η']
      have htrunc_succ : ηTrunc (k + 1) = WithLp.toLp 2 (j₀.insertNth (η j₀) η') := by
        ext j
        induction j using j₀.succAboveCases with
        | x => simp [ηTrunc, j₀]
        | p i =>
          have hne : (j₀.succAbove i).1 ≠ k := fun h ↦
            Fin.succAbove_ne j₀ i (Fin.ext h)
          simp only [ηTrunc, η', Fin.insertNth_apply_succAbove]
          have hiff : (j₀.succAbove i).1 < k + 1 ↔ (j₀.succAbove i).1 < k := by omega
          simp [hiff]
      have hη'_le : ∀ i : Fin n, |η' i| ≤ |η (j₀.succAbove i)| := fun i ↦ by
        simp only [η', ηTrunc]
        split_ifs
        · exact le_rfl
        · simp
      rw [htrunc_succ, integral_shiftedIntegrand_step hm α y η j₀ η' hη'_le, ← htrunc_k]
      exact ih (Nat.le_of_succ_le hk)
  have hfull : ηTrunc (n + 1) = η := by
    ext j
    simp [ηTrunc, j.isLt]
  have hzero : polyharmonicFourierIntegral (n + 1) m α y =
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), shiftedIntegrand m α y 0 ξ := by
    unfold polyharmonicFourierIntegral
    exact integral_congr_ae (.of_forall fun ξ ↦ (shiftedIntegrand_zero m α y ξ).symm)
  rw [hzero, ← hstep (n + 1) le_rfl, hfull]
  rfl

/-! ### Part 5: Èĭdel'man–Fedorjuk Stretched-Exponential Kernel Decay -/

private lemma re_polyharmonicFourierIntegral_zero {N m : ℕ} (hm : 1 ≤ m)
    (y : EuclideanSpace ℝ (Fin N)) :
    (polyharmonicFourierIntegral N m 0 y).re =
      ∫ ξ : EuclideanSpace ℝ (Fin N),
        Real.exp (-(‖ξ‖ ^ (2 * m))) * Real.cos (⟪ξ, y⟫_ℝ) := by
  have hint := integrable_polyharmonicIntegrand hm (0 : MultiIndex N) y
  have hcomm := Complex.reCLM.integral_comp_comm hint
  change (∫ ξ, polyharmonicIntegrand N m 0 y ξ).re = _
  rw [← Complex.reCLM_apply, ← hcomm]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [Complex.reCLM_apply, polyharmonicIntegrand, Pi.zero_apply,
    pow_zero, Finset.prod_const_one, one_mul]
  rw [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, mul_comm Complex.I,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma rpow_le_one_add_rpow {r p ν : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hpν : p ≤ ν) :
    r ^ p ≤ 1 + r ^ ν := by
  rcases le_total r 1 with hr1 | hr1
  · have h1 : r ^ p ≤ 1 := Real.rpow_le_one hr hr1 hp
    have h2 : 0 ≤ r ^ ν := Real.rpow_nonneg hr ν
    linarith
  · have h1 : r ^ p ≤ r ^ ν := Real.rpow_le_rpow_of_exponent_le hr1 hpν
    linarith

/-- **Èĭdel'man–Fedorjuk stretched-exponential decay of the isotropic polyharmonic kernel and
all its partial derivatives.** -/
theorem stretchedExp_decay_polyharmonicKernel {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
      (∀ y : EuclideanSpace ℝ (Fin N),
        |(2 * Real.pi) ^ (-(N : ℝ)) *
            ∫ ξ : EuclideanSpace ℝ (Fin N),
              Real.exp (-(‖ξ‖ ^ (2 * m))) * Real.cos (⟪ξ, y⟫_ℝ)| ≤
          D * Real.exp (-d * ‖y‖ ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)))) ∧
      (∀ α : MultiIndex N, ∃ Dα : ℝ, 0 < Dα ∧ ∀ y : EuclideanSpace ℝ (Fin N),
        ‖HigherOrderElliptic.coordMultiDeriv α
            (fun z : EuclideanSpace ℝ (Fin N) ↦
              (2 * Real.pi) ^ (-(N : ℝ)) *
                ∫ ξ : EuclideanSpace ℝ (Fin N),
                  Real.exp (-(‖ξ‖ ^ (2 * m))) * Real.cos (⟪ξ, z⟫_ℝ)) y‖ ≤
          Dα * Real.exp (-d * ‖y‖ ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)))) := by
  obtain ⟨K, hK_pos, hK⟩ := re_polyharmonicComplexQuad_pow_ge (N := N) hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_sub : 0 < 2 * (m : ℝ) - 1 := by linarith
  set ν : ℝ := (2 * (m : ℝ)) / (2 * (m : ℝ) - 1)
  set p : ℝ := 1 / (2 * (m : ℝ) - 1)
  have hp_pos : 0 < p := by positivity
  have hν_pos : 0 < ν := by positivity
  have hp_add_one : p + 1 = ν := by
    simp only [p, ν]
    field_simp
    ring
  have h2mp : p * (2 * (m : ℝ)) = ν := by
    simp only [p, ν]
    ring
  set c : ℝ := (2 * K) ^ (-p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) (-p)
  have hKc_pow : K * c ^ (2 * m) = c / 2 := by
    have h1 : c ^ (2 * m) = (2 * K) ^ (-p * ((2 * m : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast c (2 * m), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * K)]
    have h2 : -p * ((2 * m : ℕ) : ℝ) = (-1 : ℝ) + (-p) := by
      push_cast
      have : p * (2 * (m : ℝ)) = 1 + p := by linarith
      linarith
    rw [h1, h2, Real.rpow_add (by positivity : (0 : ℝ) < 2 * K), Real.rpow_neg_one]
    change K * ((2 * K)⁻¹ * c) = c / 2
    field_simp
  set d : ℝ := c / 4
  have hd_pos : 0 < d := by positivity
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    (2 * Real.pi) ^ (-(N : ℝ)) *
      ∫ ξ : EuclideanSpace ℝ (Fin N),
        Real.exp (-(‖ξ‖ ^ (2 * m))) * Real.cos (⟪ξ, z⟫_ℝ)
  have hF_eq : F = (2 * Real.pi) ^ (-(N : ℝ)) •
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (polyharmonicFourierIntegral N m 0 z).re) := by
    ext z
    simp [F, re_polyharmonicFourierIntegral_zero hm z]
  have hcoeff_pos : 0 < (2 * Real.pi) ^ (-(N : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hbound_all : ∀ α : MultiIndex N, ∃ Dα : ℝ, 0 < Dα ∧ ∀ y : EuclideanSpace ℝ (Fin N),
      ‖HigherOrderElliptic.coordMultiDeriv α F y‖ ≤ Dα * Real.exp (-d * ‖y‖ ^ ν) := by
    intro α
    set k : ℕ := MultiIndex.degree α
    set Iα : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin N),
      (1 + ‖ξ‖) ^ k * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m))
    have hIα_nonneg : 0 ≤ Iα := integral_nonneg fun _ ↦ by positivity
    set Mα : ℝ := (1 + c) ^ k * ((k.factorial : ℝ) / d ^ k * Real.exp d)
    set Dα : ℝ := (2 * Real.pi) ^ (-(N : ℝ)) * (Iα + 1) * Mα
    refine ⟨Dα, by positivity, fun y ↦ ?_⟩
    have hcd_re : ContDiffAt ℝ (MultiIndex.degree α)
        (fun z ↦ (polyharmonicFourierIntegral N m 0 z).re) y :=
      (Complex.reCLM.contDiff.comp (contDiff_polyharmonicFourierIntegral hm 0)).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hderiv_eq : HigherOrderElliptic.coordMultiDeriv α F y =
        (2 * Real.pi) ^ (-(N : ℝ)) * (polyharmonicFourierIntegral N m α y).re := by
      rw [hF_eq, HigherOrderElliptic.coordMultiDeriv_const_smul α _ hcd_re,
        HigherOrderElliptic.coordMultiDeriv_re α
          ((contDiff_polyharmonicFourierIntegral hm 0).contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top)),
        coordMultiDeriv_polyharmonicFourierIntegral hm α y, smul_eq_mul]
    have hnorm_le : ‖HigherOrderElliptic.coordMultiDeriv α F y‖ ≤
        (2 * Real.pi) ^ (-(N : ℝ)) * ‖polyharmonicFourierIntegral N m α y‖ := by
      rw [hderiv_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hcoeff_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hcoeff_pos.le
    let η : EuclideanSpace ℝ (Fin N) :=
      if y = 0 then 0 else (c * ‖y‖ ^ p / ‖y‖) • y
    have hη_norm : ‖η‖ = c * ‖y‖ ^ p := by
      by_cases hy : y = 0
      · simp [η, hy, Real.zero_rpow hp_pos.ne']
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        simp only [η, hy, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ c * ‖y‖ ^ p / ‖y‖)]
        field_simp
    have hexp_val : K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ = -2 * d * ‖y‖ ^ ν := by
      by_cases hy : y = 0
      · simp [η, hy, Real.zero_rpow hν_pos.ne', zero_pow (by omega : 2 * m ≠ 0)]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hinner : ⟪η, y⟫_ℝ = c * ‖y‖ ^ ν := by
          simp only [η, hy, ↓reduceIte, real_inner_smul_left, real_inner_self_eq_norm_sq]
          have hpow : ‖y‖ ^ p * ‖y‖ = ‖y‖ ^ ν := by
            rw [← hp_add_one, Real.rpow_add hy_pos, Real.rpow_one]
          calc c * ‖y‖ ^ p / ‖y‖ * ‖y‖ ^ 2 = c * (‖y‖ ^ p * ‖y‖) := by field_simp
            _ = c * ‖y‖ ^ ν := by rw [hpow]
        have hKterm : K * ‖η‖ ^ (2 * m) = (c / 2) * ‖y‖ ^ ν := by
          rw [hη_norm, mul_pow, ← mul_assoc, hKc_pow, ← Real.rpow_natCast (‖y‖ ^ p) (2 * m),
            ← Real.rpow_mul (norm_nonneg y)]
          have hcast : p * ((2 * m : ℕ) : ℝ) = ν := by push_cast; exact h2mp
          rw [hcast]
        rw [hKterm, hinner]
        simp only [d]
        ring
    have hshift : ‖polyharmonicFourierIntegral N m α y‖ ≤
        Iα * ((1 + ‖η‖) ^ k * Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ)) := by
      rw [polyharmonicFourierIntegral_contour_shift hN hm α y η]
      calc ‖∫ ξ : EuclideanSpace ℝ (Fin N), shiftedIntegrand m α y η ξ‖
          ≤ ∫ ξ : EuclideanSpace ℝ (Fin N), ‖shiftedIntegrand m α y η ξ‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin N),
              ((1 + ‖η‖) ^ k * Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ)) *
                ((1 + ‖ξ‖) ^ k * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * m))) := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_one_add_norm_pow_mul_exp_neg_pow (E := EuclideanSpace ℝ (Fin N))
                volume hm (by norm_num : (0 : ℝ) < 1 / 2) k).const_mul _)
              (.of_forall fun ξ ↦ norm_shiftedIntegrand_le hK α y η ξ)
        _ = ((1 + ‖η‖) ^ k * Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ)) * Iα :=
            integral_const_mul _ _
        _ = Iα * ((1 + ‖η‖) ^ k * Real.exp (K * ‖η‖ ^ (2 * m) - ⟪η, y⟫_ℝ)) := mul_comm _ _
    have hpoly_exp : (1 + ‖η‖) ^ k * Real.exp (-2 * d * ‖y‖ ^ ν) ≤
        Mα * Real.exp (-d * ‖y‖ ^ ν) := by
      have h1 : 1 + ‖η‖ ≤ (1 + c) * (1 + ‖y‖ ^ ν) := by
        rw [hη_norm]
        have hr := rpow_le_one_add_rpow (norm_nonneg y) hp_pos.le (by linarith : p ≤ ν)
        have hyn : 0 ≤ ‖y‖ ^ ν := Real.rpow_nonneg (norm_nonneg y) ν
        nlinarith
      have h2 : (1 + ‖y‖ ^ ν) ^ k * Real.exp (-d * ‖y‖ ^ ν) ≤
          (k.factorial : ℝ) / d ^ k * Real.exp d :=
        one_add_pow_mul_exp_neg_le hd_pos k (Real.rpow_nonneg (norm_nonneg y) ν)
      have hexp_split : Real.exp (-2 * d * ‖y‖ ^ ν) =
          Real.exp (-d * ‖y‖ ^ ν) * Real.exp (-d * ‖y‖ ^ ν) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split]
      calc (1 + ‖η‖) ^ k * (Real.exp (-d * ‖y‖ ^ ν) * Real.exp (-d * ‖y‖ ^ ν))
          ≤ ((1 + c) * (1 + ‖y‖ ^ ν)) ^ k *
              (Real.exp (-d * ‖y‖ ^ ν) * Real.exp (-d * ‖y‖ ^ ν)) := by
            gcongr
        _ = (1 + c) ^ k * ((1 + ‖y‖ ^ ν) ^ k * Real.exp (-d * ‖y‖ ^ ν)) *
              Real.exp (-d * ‖y‖ ^ ν) := by
            rw [mul_pow]; ring
        _ ≤ (1 + c) ^ k * ((k.factorial : ℝ) / d ^ k * Real.exp d) *
              Real.exp (-d * ‖y‖ ^ ν) := by
            gcongr
        _ = Mα * Real.exp (-d * ‖y‖ ^ ν) := rfl
    have hshift2 : ‖polyharmonicFourierIntegral N m α y‖ ≤
        (Iα + 1) * (Mα * Real.exp (-d * ‖y‖ ^ ν)) := by
      rw [hexp_val] at hshift
      calc ‖polyharmonicFourierIntegral N m α y‖
          ≤ Iα * ((1 + ‖η‖) ^ k * Real.exp (-2 * d * ‖y‖ ^ ν)) := hshift
        _ ≤ Iα * (Mα * Real.exp (-d * ‖y‖ ^ ν)) := by gcongr
        _ ≤ (Iα + 1) * (Mα * Real.exp (-d * ‖y‖ ^ ν)) := by
            gcongr; linarith
    calc ‖HigherOrderElliptic.coordMultiDeriv α F y‖
        ≤ (2 * Real.pi) ^ (-(N : ℝ)) * ‖polyharmonicFourierIntegral N m α y‖ := hnorm_le
      _ ≤ (2 * Real.pi) ^ (-(N : ℝ)) * ((Iα + 1) * (Mα * Real.exp (-d * ‖y‖ ^ ν))) := by
          gcongr
      _ = Dα * Real.exp (-d * ‖y‖ ^ ν) := by simp only [Dα]; ring
  obtain ⟨D, hD_pos, hD⟩ := hbound_all 0
  refine ⟨D, d, hD_pos, hd_pos, fun y ↦ ?_, hbound_all⟩
  simpa [F, Real.norm_eq_abs] using hD y

end PaperLib.PolyharmonicWeighted
