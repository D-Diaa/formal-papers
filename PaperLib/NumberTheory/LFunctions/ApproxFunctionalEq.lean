module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Basic
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic

/-!
# Approximate Functional Equation for Dirichlet $L$-Functions and Smooth Divisor Distribution

This module develops two textbook analytic number theory components:

1. **Approximate functional equation for $L(1 - s, \chi) L(s, \overline{\chi})$**
   (Iwaniec--Kowalski, *Analytic Number Theory*, Theorem 5.3; Soundararajan, *Clay Math. Proc.* 7,
   2007, Lemma 2): we define the Gaussian-cosine Mellin kernel `DirichletCharacter.afeKernel` and
   its vertical contour integral weight `DirichletCharacter.afeWeight`, prove rapid decay along
   vertical shifts and arbitrary right-half-plane abscissae, establish absolute convergence of the
   weighted double Dirichlet series, and prove the exact approximate functional equation for any
   primitive nonprincipal Dirichlet character `χ` in the critical strip `0 < s.re < 1`, together
   with its specialization at the central point `s = 1 / 2`.
2. **Smooth Mellin test weights and smooth-weight divisor level of distribution**: we define
   `ArithmeticFunction.IsSmoothMellinWeight`, `ArithmeticFunction.HasSmoothDivisorLevel`, and the
   folklore level-one conjecture `ArithmeticFunction.DivisorLevelOneConjecture` for the divisor
   function $\tau_2$ in arithmetic progressions to composite moduli, prove that every smooth
   function supported in $[1, 2]$ satisfies `IsSmoothMellinWeight` via iterated integration by
   parts, and construct a concrete smooth Mellin weight nonvanishing at $3 / 2$.

## Main declarations

* `DirichletCharacter.afeKernel`, `DirichletCharacter.afeKernel_def`: Mellin kernel for the
  approximate functional equation of $L(1 - s, \chi) L(s, \overline{\chi})$ with parity `a`.
* `DirichletCharacter.afeWeight`, `DirichletCharacter.afeWeight_def`: smooth cutoff weight
  $V_{a, s}(y)$ defined as a vertical contour integral at $\mathrm{Re}(w) = 1$.
* `DirichletCharacter.afeWeight_eq_vertical_integral`: contour-shift invariance of `afeWeight` to
  any positive abscissa $c > 0$.
* `DirichletCharacter.exists_norm_afeWeight_le`: rapid decay bound `‖afeWeight a s y‖ ≤ C * y^(-c)`
  for every $c > 0$.
* `DirichletCharacter.summable_afeWeight_term`: absolute summability of the approximate functional
  equation double series.
* `DirichletCharacter.approxFunctionalEq_LFunction_mul`: exact approximate functional equation for
  `χ.LFunction (1 - s) * χ⁻¹.LFunction s` for primitive nonprincipal `χ` and `0 < s.re < 1`.
* `DirichletCharacter.approxFunctionalEq_LFunction_mul_half`: specialization at `s = 1 / 2`.
* `ArithmeticFunction.IsSmoothMellinWeight`, `ArithmeticFunction.isSmoothMellinWeight_iff`:
  smooth compactly supported test weights on $[1, 2]$ with rapid vertical Mellin decay.
* `ArithmeticFunction.HasSmoothDivisorLevel`, `ArithmeticFunction.hasSmoothDivisorLevel_iff`:
  smooth-weight level of distribution $\theta$ for the divisor function $\tau_2$.
* `ArithmeticFunction.DivisorLevelOneConjecture`,
  `ArithmeticFunction.divisorLevelOneConjecture_iff`: folklore level-one conjecture for $\tau_2$
  to composite moduli.
* `ArithmeticFunction.isSmoothMellinWeight_of_contDiff_support`: any $C^\infty$ function supported
  in $[1, 2]$ satisfies `IsSmoothMellinWeight`.
* `ArithmeticFunction.exists_isSmoothMellinWeight_ne_zero`: existence of a smooth Mellin weight
  nonvanishing at $3 / 2$.
-/

public section

open Complex Real Filter Set MeasureTheory
open scoped Topology ContDiff

namespace DirichletCharacter

/-! ### Part 1: Approximate functional equation kernel, weight, and rapid decay -/

/-- Holomorphic-away-from-zero Mellin kernel for the approximate functional equation of
$L(1 - s, \chi) L(s, \overline{\chi})$ with parity $a \in \{0, 1\}$. -/
noncomputable def afeKernel (a : ℕ) (s w : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-w) *
    (Complex.exp (w ^ 2) * Complex.cos (Real.pi * w) ^ 2 / w) *
    (Complex.Gamma ((s + w + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + w + (a : ℂ)) / 2) /
      (Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2)))

/-- Definitional expansion of `DirichletCharacter.afeKernel`. -/
theorem afeKernel_def (a : ℕ) (s w : ℂ) :
    afeKernel a s w =
      (Real.pi : ℂ) ^ (-w) *
        (Complex.exp (w ^ 2) * Complex.cos (Real.pi * w) ^ 2 / w) *
        (Complex.Gamma ((s + w + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + w + (a : ℂ)) / 2) /
          (Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2))) := by
  rfl

/-- Smooth cutoff weight $V_{a, s}(y)$ for the approximate functional equation of
$L(1 - s, \chi) L(s, \overline{\chi})$ at $y > 0$, given by the vertical contour integral
$\frac{1}{2\pi i} \int_{(1)} \mathrm{afeKernel}(a, s, w) y^{-w} \, dw$. -/
noncomputable def afeWeight (a : ℕ) (s : ℂ) (y : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I) *
      (y : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))

/-- Definitional expansion of `DirichletCharacter.afeWeight`. -/
theorem afeWeight_def (a : ℕ) (s : ℂ) (y : ℝ) :
    afeWeight a s y =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I)) := by
  rfl

/-- Exponential bound on `Complex.cos z` in terms of `|z.im|`. -/
private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : (z * Complex.I).re = -z.im := by simp [Complex.mul_re]
  have h2 : (-z * Complex.I).re = z.im := by simp [Complex.mul_re]
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
          gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by
          rw [Complex.norm_exp, Complex.norm_exp, h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
          gcongr
          · exact neg_le_abs z.im
          · exact le_abs_self z.im
    _ = Real.exp |z.im| := by ring

/-- Upper bound on the Gaussian-cosine test factor `exp (w^2) * cos (π w)^2`. -/
private lemma norm_exp_sq_mul_cos_sq_le (w : ℂ) :
    ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2‖ ≤
      Real.exp (w.re ^ 2 - w.im ^ 2 + 2 * Real.pi * |w.im|) := by
  have hsq : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  have him : ((Real.pi : ℂ) * w).im = Real.pi * w.im := by
    simp [Complex.mul_im]
  rw [norm_mul, Complex.norm_exp, hsq, norm_pow]
  calc Real.exp (w.re ^ 2 - w.im ^ 2) * ‖Complex.cos ((Real.pi : ℂ) * w)‖ ^ 2
      ≤ Real.exp (w.re ^ 2 - w.im ^ 2) * (Real.exp |((Real.pi : ℂ) * w).im|) ^ 2 := by
        gcongr; exact norm_cos_le_exp_abs_im _
    _ = Real.exp (w.re ^ 2 - w.im ^ 2) * Real.exp (2 * (Real.pi * |w.im|)) := by
        rw [him, abs_mul, abs_of_pos Real.pi_pos, ← Real.exp_nat_mul]; norm_cast
    _ = Real.exp (w.re ^ 2 - w.im ^ 2 + 2 * Real.pi * |w.im|) := by
        rw [← Real.exp_add]; ring_nf

/-- Elementary Gaussian decay dominates linear exponential growth:
`exp (-t^2 + A * |t|) ≤ exp (A^2 / 2) * exp (-(1/2) * t^2)`. -/
private lemma exp_neg_sq_add_mul_abs_le (A t : ℝ) :
    Real.exp (-t ^ 2 + A * |t|) ≤ Real.exp (A ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (|t| - A) ^ 2 := sq_nonneg _
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

/-- Elementary bound `(|t| + 4)^B * exp (-a * t^2)` is uniformly bounded by a constant times
`exp (-(a / 2) * t^2)` for `a > 0`, `B ≥ 0`. -/
private lemma exists_poly_mul_exp_neg_sq_le {a B : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, (|t| + 4) ^ B * Real.exp (-a * t ^ 2) ≤
      K * Real.exp (-(a / 2) * t ^ 2) := by
  have hlim : Tendsto (fun u : ℝ ↦ (u + 4) ^ B * Real.exp (-(a / 2) * u ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (u + 4) ^ B * Real.exp (-(a / 2) * u)) atTop (𝓝 0) := by
      have hsub := tendsto_exp_mul_div_rpow_atTop B (a / 2) (by positivity)
      have hcomp :=
        (hsub.comp (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_id)).inv_tendsto_atTop
      have hscale := hcomp.const_mul (Real.exp (a / 2 * 4))
      rw [mul_zero] at hscale
      refine hscale.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
      change Real.exp (a / 2 * 4) * (Real.exp (a / 2 * (u + 4)) / (u + 4) ^ B)⁻¹ =
        (u + 4) ^ B * Real.exp (-(a / 2) * u)
      rw [inv_div, mul_div_assoc', div_eq_mul_inv, ← Real.exp_neg]
      calc Real.exp (a / 2 * 4) * (u + 4) ^ B * Real.exp (-(a / 2 * (u + 4)))
          = (u + 4) ^ B * (Real.exp (a / 2 * 4) * Real.exp (-(a / 2 * (u + 4)))) := by ring
        _ = (u + 4) ^ B * Real.exp (-(a / 2) * u) := by
            rw [← Real.exp_add]; congr 2; ring
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by linarith) _)
      have hsq : u ≤ u ^ 2 := by nlinarith
      nlinarith
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
  set R₀ : ℝ := max R 1
  have hcont : ContinuousOn (fun u : ℝ ↦ (u + 4) ^ B * Real.exp (-(a / 2) * u ^ 2))
      (Set.Icc 0 R₀) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ((continuous_id.add continuous_const).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
      change u + 4 ≠ 0
      linarith [hu.1]
    · fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1 + 1, by positivity, fun t ↦ ?_⟩
  have hexp_split : Real.exp (-a * t ^ 2) =
      Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp_split, ← mul_assoc]
  gcongr
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  rcases le_or_gt |t| R₀ with hle | hgt
  · have hb := hM |t| ⟨abs_nonneg t, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _) (Real.exp_pos _).le),
      hsq] at hb
    linarith [le_max_left M 1]
  · have hb := hR |t| ((le_max_left R 1).trans hgt.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _) (Real.exp_pos _).le),
      hsq] at hb
    linarith [le_max_right M 1]

/-- Elementary uniform upper bound for `‖Gamma z‖` on a positive vertical strip
`0 < a ≤ z.re ≤ b`. -/
private lemma exists_norm_Gamma_le_on_pos_strip {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ M := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc a b) := fun x hx ↦
    (Real.differentiableAt_Gamma fun m hm ↦ by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, by positivity, fun z hza hzb ↦ ?_⟩
  have hre : 0 < z.re := by linarith
  have hle := Complex.norm_Gamma_le_Gamma_re hre
  have hMb := hM z.re ⟨hza, hzb⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hre)] at hMb
  exact hle.trans (hMb.trans (le_max_left M 1))

/-- Uniform Gaussian decay of `afeKernel a s w` on any positive vertical strip
`σ₁ ≤ w.re ≤ σ₂` (`0 < σ₁ ≤ σ₂`), assuming `0 < s.re < 1`. -/
private lemma exists_norm_afeKernel_mul_cpow_le (a : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ σ₂ →
      ‖afeKernel a s w‖ ≤ C * Real.exp (-(1 / 2) * w.im ^ 2) := by
  have ha_lo1 : 0 < (s.re + σ₁ + (a : ℝ)) / 2 := by positivity
  have ha_lo2 : 0 < (1 - s.re + σ₁ + (a : ℝ)) / 2 := by
    have : 0 < 1 - s.re := sub_pos.mpr hs1
    positivity
  obtain ⟨M₁, hM₁, hG₁⟩ :=
    exists_norm_Gamma_le_on_pos_strip (b := (s.re + σ₂ + (a : ℝ)) / 2) ha_lo1
  obtain ⟨M₂, hM₂, hG₂⟩ :=
    exists_norm_Gamma_le_on_pos_strip (b := (1 - s.re + σ₂ + (a : ℝ)) / 2) ha_lo2
  have hden_ne : Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2) ≠ 0 :=
    mul_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos (by
        simp only [Complex.div_ofNat_re, add_re, natCast_re]
        positivity))
      (Complex.Gamma_ne_zero_of_re_pos (by
        simp only [Complex.div_ofNat_re, add_re, sub_re, one_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) a]))
  have hden_pos : 0 < ‖Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2)‖ :=
    norm_pos_iff.mpr hden_ne
  set Cπ : ℝ := Real.pi ^ (-σ₁)
  set Cstrip : ℝ := Real.exp (σ₂ ^ 2) * Real.exp ((2 * Real.pi) ^ 2 / 2)
  set C : ℝ := Cπ * (Cstrip / σ₁) * (M₁ * M₂ /
    ‖Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2)‖)
  refine ⟨C, by positivity, fun w hw₁ hw₂ ↦ ?_⟩
  rw [afeKernel_def, norm_mul, norm_mul, norm_div, norm_div]
  have hpi : ‖(Real.pi : ℂ) ^ (-w)‖ ≤ Cπ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  have hre_le : w.re ^ 2 ≤ σ₂ ^ 2 := by nlinarith
  have hexp : ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2‖ ≤
      Cstrip * Real.exp (-(1 / 2) * w.im ^ 2) := by
    calc ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2‖
        ≤ Real.exp (w.re ^ 2 - w.im ^ 2 + 2 * Real.pi * |w.im|) := norm_exp_sq_mul_cos_sq_le w
      _ = Real.exp (w.re ^ 2) * Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (σ₂ ^ 2) *
          (Real.exp ((2 * Real.pi) ^ 2 / 2) * Real.exp (-(1 / 2) * w.im ^ 2)) := by
          gcongr
          exact exp_neg_sq_add_mul_abs_le (2 * Real.pi) w.im
      _ = Cstrip * Real.exp (-(1 / 2) * w.im ^ 2) := by dsimp [Cstrip]; ring
  have hw_norm : σ₁ ≤ ‖w‖ := by
    calc σ₁ ≤ w.re := hw₁
      _ ≤ |w.re| := le_abs_self _
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hg1 : ‖Complex.Gamma ((s + w + (a : ℂ)) / 2)‖ ≤ M₁ :=
    hG₁ _ (by simp [Complex.div_ofNat_re]; linarith) (by simp [Complex.div_ofNat_re]; linarith)
  have hg2 : ‖Complex.Gamma ((1 - s + w + (a : ℂ)) / 2)‖ ≤ M₂ :=
    hG₂ _ (by simp [Complex.div_ofNat_re]; linarith) (by simp [Complex.div_ofNat_re]; linarith)
  have hgn : ‖Complex.Gamma ((s + w + (a : ℂ)) / 2) *
      Complex.Gamma ((1 - s + w + (a : ℂ)) / 2)‖ ≤ M₁ * M₂ := by
    rw [norm_mul]; exact mul_le_mul hg1 hg2 (norm_nonneg _) hM₁.le
  calc ‖(Real.pi : ℂ) ^ (-w)‖ *
        (‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2‖ / ‖w‖) *
        (‖Complex.Gamma ((s + w + (a : ℂ)) / 2) *
            Complex.Gamma ((1 - s + w + (a : ℂ)) / 2)‖ /
          ‖Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2)‖)
      ≤ Cπ * (Cstrip * Real.exp (-(1 / 2) * w.im ^ 2) / σ₁) *
        (M₁ * M₂ /
          ‖Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2)‖) := by
        gcongr
    _ = C * Real.exp (-(1 / 2) * w.im ^ 2) := by dsimp [C]; ring

/-- Holomorphy of `afeKernel a s` on the open right half-plane `0 < w.re`. -/
private lemma differentiableOn_afeKernel (a : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DifferentiableOn ℂ (afeKernel a s) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw_pos : 0 < w.re := hw
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw_pos; linarith
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z)) w :=
    (differentiableAt_id.neg).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.exp (z ^ 2) * Complex.cos ((Real.pi : ℂ) * z) ^ 2 / z) w := by
    refine DifferentiableAt.div ?_ differentiableAt_id hw_ne
    refine DifferentiableAt.mul ?_ ?_
    · exact (differentiableAt_id.pow 2).cexp
    · exact ((differentiableAt_const _).mul differentiableAt_id).ccos.pow 2
  have h3a : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((s + z + (a : ℂ)) / 2)) w := by
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ (s + z + (a : ℂ)) / 2) w :=
      (((differentiableAt_const _).add differentiableAt_id).add
        (differentiableAt_const _)).div_const 2
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp w hlin
    have hre := congrArg Complex.re hm
    simp only [Complex.div_ofNat_re, add_re, natCast_re, neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) m]
  have h3b : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((1 - s + z + (a : ℂ)) / 2)) w := by
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - s + z + (a : ℂ)) / 2) w :=
      (((differentiableAt_const _).add differentiableAt_id).add
        (differentiableAt_const _)).div_const 2
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp w hlin
    have hre := congrArg Complex.re hm
    simp only [Complex.div_ofNat_re, add_re, sub_re, one_re, natCast_re, neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) m]
  have h3 : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.Gamma ((s + z + (a : ℂ)) / 2) *
        Complex.Gamma ((1 - s + z + (a : ℂ)) / 2) /
        (Complex.Gamma ((s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2))) w :=
    (h3a.mul h3b).div_const _
  exact ((h1.mul h2).mul h3).differentiableWithinAt

/-- Contour-shift invariance of `afeWeight`: for `0 < s.re < 1`, `c > 0`, and `y > 0`,
`afeWeight a s y` equals the vertical contour integral along `Re w = c`. -/
theorem afeWeight_eq_vertical_integral {a : ℕ} {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    afeWeight a s y =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, afeKernel a s ((c : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [afeWeight_def]
  congr 1
  set F : ℂ → ℂ := fun w ↦ afeKernel a s w * (y : ℂ) ^ (-w)
  have hshift : ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ ≤ σ₂ →
      (∫ t : ℝ, F ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, F ((σ₂ : ℂ) + (t : ℂ) * Complex.I) := by
    intro σ₁ σ₂ hσ₁ hσ
    have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
      refine (differentiableOn_afeKernel a hs0 hs1).mul ?_
      intro w _
      exact ((differentiableAt_id.neg).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).differentiableWithinAt
    have hcont : ContinuousOn F {w : ℂ | σ₁ ≤ w.re ∧ w.re ≤ σ₂} :=
      (hF_diff.mono fun w hw ↦ by dsimp at hw ⊢; linarith [hw.1]).continuousOn
    have hdiff : DifferentiableOn ℂ F {w : ℂ | σ₁ < w.re ∧ w.re < σ₂} :=
      hF_diff.mono fun w hw ↦ by dsimp at hw ⊢; linarith [hw.1]
    obtain ⟨C, hC, hbd⟩ := exists_norm_afeKernel_mul_cpow_le a hs0 hs1 hσ₁ (σ₂ := σ₂)
    set M_y : ℝ := max (y ^ (-σ₁)) (y ^ (-σ₂))
    have hF_bd : ∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ σ₂ →
        ‖F w‖ ≤ C * M_y * Real.exp (-(1 / 2) * w.im ^ 2) := fun w hw₁ hw₂ ↦ by
      dsimp [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, neg_re]
      have hy_le : y ^ (-w.re) ≤ M_y := by
        rcases le_or_gt 1 y with hy1 | hy1
        · exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le (by linarith)).trans (le_max_right _ _)
      have h1 := hbd w hw₁ hw₂
      have hMy : 0 ≤ M_y := le_trans (Real.rpow_nonneg hy.le _) (le_max_left _ _)
      calc ‖afeKernel a s w‖ * y ^ (-w.re)
          ≤ (C * Real.exp (-(1 / 2) * w.im ^ 2)) * M_y :=
            mul_le_mul h1 hy_le (Real.rpow_nonneg hy.le _) (by positivity)
        _ = C * M_y * Real.exp (-(1 / 2) * w.im ^ 2) := by ring
    have hint_vert : ∀ {σ : ℝ}, σ₁ ≤ σ → σ ≤ σ₂ → Complex.VerticalIntegrable F σ := by
      intro σ hlo hhi
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C * M_y)).mono'
        ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
      · have hcont_line : Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
          hcont.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
            fun t ↦ by simp [hlo, hhi]
        exact hcont_line.aestronglyMeasurable
      · simpa using hF_bd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hlo]) (by simp [hhi])
    have hdecay : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖)
          atTop (𝓝 0) := by
      intro sgn hsgn
      refine squeeze_zero (g := fun T : ℝ ↦ (σ₂ - σ₁) * (C * M_y * Real.exp (-(1 / 2) * T ^ 2)))
        (fun T ↦ intervalIntegral.integral_nonneg hσ fun x _ ↦ norm_nonneg _)
        (fun T ↦ ?_) ?_
      · calc ∫ x in σ₁..σ₂, ‖F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
            ≤ ∫ _ in σ₁..σ₂, C * M_y * Real.exp (-(1 / 2) * T ^ 2) := by
              refine intervalIntegral.integral_mono_on hσ ?_ intervalIntegrable_const fun x hx ↦ ?_
              · exact (hcont.norm.comp
                  ((continuous_ofReal.add continuous_const).continuousOn)
                  fun x hx ↦ by simp [hx.1, hx.2]).intervalIntegrable_of_Icc hσ
              · have h := hF_bd ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
                  (by simp [hx.1]) (by simp [hx.2])
                have him : (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im) ^ 2 = T ^ 2 := by
                  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
                    add_zero, zero_add]
                  rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
                rw [him] at h
                exact h
          _ = (σ₂ - σ₁) * (C * M_y * Real.exp (-(1 / 2) * T ^ 2)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      · have hgauss : Tendsto (fun T : ℝ ↦ Real.exp (-(1 / 2) * T ^ 2)) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have h1 : Tendsto (fun T : ℝ ↦ T ^ 2) atTop atTop := by simp
          exact Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) h1
        simpa [mul_zero] using (hgauss.const_mul (C * M_y)).const_mul (σ₂ - σ₁)
    have htop : Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖F ((x : ℂ) + (T : ℂ) * Complex.I)‖)
        atTop (𝓝 0) := by
      simpa using hdecay 1 (by norm_num)
    have hbot : Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖F ((x : ℂ) - (T : ℂ) * Complex.I)‖)
        atTop (𝓝 0) := by
      simpa [sub_eq_add_neg, neg_mul] using hdecay (-1) (by norm_num)
    exact PaperLib.CriticalLineZeros.vertical_integral_eq_of_decay hσ hcont hdiff
      (hint_vert le_rfl hσ) (hint_vert hσ le_rfl) htop hbot
  rcases le_or_gt 1 c with hle | hgt
  · exact hshift zero_lt_one hle
  · exact (hshift hc hgt.le).symm

/-- Rapid polynomial decay of `afeWeight a s y` as `y → ∞`: for every `c > 0` and `0 < s.re < 1`,
there exists `C > 0` such that `‖afeWeight a s y‖ ≤ C * y ^ (-c)` for all `y > 0`. -/
theorem exists_norm_afeWeight_le (a : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ‖afeWeight a s y‖ ≤ C * y ^ (-c) := by
  obtain ⟨K, hK, hbd⟩ := exists_norm_afeKernel_mul_cpow_le a hs0 hs1 hc (σ₂ := c)
  set I₀ : ℝ := ∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2)
  have hI₀_pos : 0 < I₀ :=
    integral_pos_of_integrable_nonneg_ne_zero (by fun_prop)
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
      (fun t ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_ne_zero _)
  refine ⟨(2 * Real.pi)⁻¹ * (K * I₀), by positivity, fun y hy ↦ ?_⟩
  rw [afeWeight_eq_vertical_integral hs0 hs1 hc hy, norm_mul, norm_inv,
    show ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]]
  have hint_rhs : Integrable (fun t : ℝ ↦ K * y ^ (-c) * Real.exp (-(1 / 2) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (K * y ^ (-c))
  have hpt : ∀ t : ℝ, ‖afeKernel a s ((c : ℂ) + (t : ℂ) * Complex.I) *
      (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      K * y ^ (-c) * Real.exp (-(1 / 2) * t ^ 2) := fun t ↦ by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : (-((c : ℂ) + (t : ℂ) * Complex.I)).re = -c := by simp
    rw [hre]
    have h1 := hbd ((c : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
      add_zero, zero_add] at h1
    calc ‖afeKernel a s ((c : ℂ) + (t : ℂ) * Complex.I)‖ * y ^ (-c)
        ≤ (K * Real.exp (-(1 / 2) * t ^ 2)) * y ^ (-c) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy.le _)
      _ = K * y ^ (-c) * Real.exp (-(1 / 2) * t ^ 2) := by ring
  have hle : ‖∫ t : ℝ, afeKernel a s ((c : ℂ) + (t : ℂ) * Complex.I) *
      (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤ K * y ^ (-c) * I₀ := by
    calc ‖∫ t : ℝ, afeKernel a s ((c : ℂ) + (t : ℂ) * Complex.I) *
            (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∫ t : ℝ, ‖afeKernel a s ((c : ℂ) + (t : ℂ) * Complex.I) *
            (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, K * y ^ (-c) * Real.exp (-(1 / 2) * t ^ 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint_rhs (Filter.Eventually.of_forall hpt)
      _ = K * y ^ (-c) * I₀ := integral_const_mul _ _
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, afeKernel a s ((c : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * (K * y ^ (-c) * I₀) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 * Real.pi)⁻¹ * (K * I₀) * y ^ (-c) := by ring

/-! ### Part 2: Approximate functional equation for `L(1 - s, χ) * L(s, χ⁻¹)` -/

/-- Absolute summability of the approximate functional equation double Dirichlet series. -/
theorem summable_afeWeight_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (a : ℕ) :
    Summable fun mn : ℕ × ℕ ↦
      if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
      else χ mn.1 * χ⁻¹ mn.2 / ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
        afeWeight a s (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_afeWeight_le a hs0 hs1 (c := 2) two_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsum1 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-(3 - s.re)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hsum2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(2 + s.re)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hprod : Summable fun mn : ℕ × ℕ ↦
      (C * (q : ℝ) ^ (2 : ℝ)) * ((mn.1 : ℝ) ^ (-(3 - s.re)) * (mn.2 : ℝ) ^ (-(2 + s.re))) :=
    (hsum1.mul_of_nonneg hsum2 (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mul_left _
  refine Summable.of_norm_bounded hprod fun mn ↦ ?_
  split_ifs with h0
  · rw [norm_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · push Not at h0
    have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
    have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2)
    have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ) := by positivity
    rw [norm_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0.1),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0.2), sub_re, one_re]
    have hχ1 : ‖χ mn.1‖ ≤ 1 := χ.norm_le_one _
    have hχ2 : ‖χ⁻¹ mn.2‖ ≤ 1 := χ⁻¹.norm_le_one _
    have hW := hbd _ hy_pos
    have hpow : ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ)) ^ (-(2 : ℝ)) =
        (q : ℝ) ^ (2 : ℝ) * (mn.1 : ℝ) ^ (-(2 : ℝ)) * (mn.2 : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hy_pos.le, Real.div_rpow (by positivity) hq_pos.le, inv_div,
        Real.mul_rpow hm_pos.le hn_pos.le, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hm_pos.le, ← Real.rpow_neg hn_pos.le]
      ring
    calc ‖χ mn.1‖ * ‖χ⁻¹ mn.2‖ / ((mn.1 : ℝ) ^ (1 - s.re) * (mn.2 : ℝ) ^ s.re) *
          ‖afeWeight a s ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ))‖
        ≤ 1 * 1 / ((mn.1 : ℝ) ^ (1 - s.re) * (mn.2 : ℝ) ^ s.re) *
          (C * ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ)) ^ (-(2 : ℝ))) := by
          gcongr
      _ = (C * (q : ℝ) ^ (2 : ℝ)) *
          ((mn.1 : ℝ) ^ (-(3 - s.re)) * (mn.2 : ℝ) ^ (-(2 + s.re))) := by
          rw [hpow, one_mul, one_div, mul_inv,
            ← Real.rpow_neg hm_pos.le, ← Real.rpow_neg hn_pos.le]
          have hm_add : (mn.1 : ℝ) ^ (-(1 - s.re)) * (mn.1 : ℝ) ^ (-(2 : ℝ)) =
              (mn.1 : ℝ) ^ (-(3 - s.re)) := by
            rw [← Real.rpow_add hm_pos]; congr 1; ring
          have hn_add : (mn.2 : ℝ) ^ (-s.re) * (mn.2 : ℝ) ^ (-(2 : ℝ)) =
              (mn.2 : ℝ) ^ (-(2 + s.re)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          calc (mn.1 : ℝ) ^ (-(1 - s.re)) * (mn.2 : ℝ) ^ (-s.re) *
                (C * ((q : ℝ) ^ (2 : ℝ) * (mn.1 : ℝ) ^ (-(2 : ℝ)) * (mn.2 : ℝ) ^ (-(2 : ℝ))))
              = C * (q : ℝ) ^ (2 : ℝ) *
                (((mn.1 : ℝ) ^ (-(1 - s.re)) * (mn.1 : ℝ) ^ (-(2 : ℝ))) *
                  ((mn.2 : ℝ) ^ (-s.re) * (mn.2 : ℝ) ^ (-(2 : ℝ)))) := by ring
            _ = C * (q : ℝ) ^ (2 : ℝ) *
                ((mn.1 : ℝ) ^ (-(3 - s.re)) * (mn.2 : ℝ) ^ (-(2 + s.re))) := by
              rw [hm_add, hn_add]

/-- Polynomial vertical-strip bound for `completedLFunction χ` when `χ` is primitive and
nonprincipal. -/
private lemma exists_norm_completedLFunction_le_on_strip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (σ₁ σ₂ : ℝ) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ →
      ‖χ.completedLFunction z‖ ≤ C * (|z.im| + 4) ^ B := by
  have h1 : ∀ {ψ : DirichletCharacter ℂ q}, ψ.IsPrimitive → ψ ≠ 1 → ∀ b : ℝ, 1 ≤ b →
      ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → z.re ≤ b →
        ‖ψ.completedLFunction z‖ ≤ C * (|z.im| + 4) ^ B := by
    intro ψ hψ hψne b hb
    obtain ⟨CL, AL, BL, hCL, _, hBL, hL⟩ :=
      DirichletCharacter.exists_norm_LFunction_le_on_strip (1 / 2) b
    obtain ⟨MG, hMG, hG⟩ := exists_norm_Gamma_le_on_pos_strip (a := 1 / 4) (b := (b + 1) / 2)
      (by norm_num)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    set Cπ : ℝ := Real.pi ^ (-(1 / 4 : ℝ))
    refine ⟨Cπ * MG * (CL * (q : ℝ) ^ AL), BL, by positivity, by linarith, fun z hz₁ hz₂ ↦ ?_⟩
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz₁; linarith
    have hγne : ψ.gammaFactor z ≠ 0 := ψ.gammaFactor_ne_zero_of_re_pos (by linarith)
    have hcomp : ψ.completedLFunction z = ψ.gammaFactor z * ψ.LFunction z := by
      rw [ψ.LFunction_eq_completed_div_gammaFactor z (Or.inl hz0), mul_div_cancel₀ _ hγne]
    have hγbd : ‖ψ.gammaFactor z‖ ≤ Cπ * MG := by
      rcases ψ.even_or_odd with he | ho
      · rw [he.gammaFactor_def, Complex.Gammaℝ_def, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hpi : Real.pi ^ (-z / 2).re ≤ Cπ := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) ?_
          simp only [Complex.div_ofNat_re, neg_re]; linarith
        have hgz := hG (z / 2) (by simp [Complex.div_ofNat_re]; linarith)
          (by simp [Complex.div_ofNat_re]; linarith)
        exact mul_le_mul hpi hgz (norm_nonneg _) (by positivity)
      · rw [ho.gammaFactor_def, Complex.Gammaℝ_def, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hpi : Real.pi ^ (-(z + 1) / 2).re ≤ Cπ := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) ?_
          simp only [Complex.div_ofNat_re, neg_re, add_re, one_re]; linarith
        have hgz := hG ((z + 1) / 2) (by simp [Complex.div_ofNat_re]; linarith)
          (by simp [Complex.div_ofNat_re]; linarith)
        exact mul_le_mul hpi hgz (norm_nonneg _) (by positivity)
    rw [hcomp, norm_mul]
    calc ‖ψ.gammaFactor z‖ * ‖ψ.LFunction z‖
        ≤ (Cπ * MG) * (CL * (q : ℝ) ^ AL * (|z.im| + 4) ^ BL) :=
          mul_le_mul hγbd (hL ψ hψ hψne z hz₁ hz₂) (norm_nonneg _) (by positivity)
      _ = Cπ * MG * (CL * (q : ℝ) ^ AL) * (|z.im| + 4) ^ BL := by ring
  set b : ℝ := max 1 (max σ₂ (1 - σ₁))
  have hb : 1 ≤ b := le_max_left _ _
  obtain ⟨C₁, B₁, hC₁, hB₁, hbd₁⟩ := h1 hχ hne b hb
  obtain ⟨C₂, B₂, hC₂, hB₂, hbd₂⟩ := h1 hχ.inv (inv_ne_one.mpr hne) b hb
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  set Mq : ℝ := (q : ℝ) ^ (b - 1 / 2) * ‖χ.rootNumber‖
  have hroot_pos : 0 < ‖χ.rootNumber‖ := norm_pos_iff.mpr (DirichletCharacter.rootNumber_ne_zero hχ)
  refine ⟨max C₁ (Mq * C₂), max B₁ B₂, by positivity, le_trans hB₁ (le_max_left _ _),
    fun z hz₁ hz₂ ↦ ?_⟩
  have hbase : (1 : ℝ) ≤ |z.im| + 4 := by linarith [abs_nonneg z.im]
  rcases le_or_gt (1 / 2 : ℝ) z.re with hge | hlt
  · have hle := hbd₁ z hge (hz₂.trans ((le_max_left _ _).trans (le_max_right _ _)))
    calc ‖χ.completedLFunction z‖ ≤ C₁ * (|z.im| + 4) ^ B₁ := hle
      _ ≤ max C₁ (Mq * C₂) * (|z.im| + 4) ^ max B₁ B₂ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_left _ _
  · have hfe := hχ.completedLFunction_one_sub (1 - z)
    rw [sub_sub_cancel] at hfe
    rw [hfe, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
    have hre1 : (1 - z).re = 1 - z.re := by simp
    have him1 : |(1 - z).im| = |z.im| := by simp
    have hpow : (q : ℝ) ^ (1 - z - 1 / 2).re ≤ (q : ℝ) ^ (b - 1 / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      simp only [sub_re, one_re, div_ofNat_re]
      have : 1 - σ₁ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hinv_bd := hbd₂ (1 - z) (by rw [hre1]; linarith)
      (by rw [hre1]; have : 1 - σ₁ ≤ b := (le_max_right _ _).trans (le_max_right _ _); linarith)
    rw [him1] at hinv_bd
    calc (q : ℝ) ^ (1 - z - 1 / 2).re * ‖χ.rootNumber‖ * ‖χ⁻¹.completedLFunction (1 - z)‖
        ≤ (q : ℝ) ^ (b - 1 / 2) * ‖χ.rootNumber‖ * (C₂ * (|z.im| + 4) ^ B₂) := by
          gcongr
      _ = (Mq * C₂) * (|z.im| + 4) ^ B₂ := by dsimp [Mq]; ring
      _ ≤ max C₁ (Mq * C₂) * (|z.im| + 4) ^ max B₁ B₂ := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_right _ _

/-- Ratio of `gammaFactor` products equals the Gamma-ratio part of `afeKernel` when `a = 0` for
even `χ` and `a = 1` for odd `χ`. -/
private lemma gammaFactor_ratio_eq {q : ℕ} (χ : DirichletCharacter ℂ q) [Decidable χ.Even]
    (s w : ℂ) :
    (χ.gammaFactor (1 - s + w) * χ⁻¹.gammaFactor (s + w)) /
        (χ.gammaFactor (1 - s) * χ⁻¹.gammaFactor s) =
      (Real.pi : ℂ) ^ (-w) *
        (Complex.Gamma ((s + w + ((if χ.Even then (0 : ℕ) else 1 : ℕ) : ℂ)) / 2) *
          Complex.Gamma ((1 - s + w + ((if χ.Even then (0 : ℕ) else 1 : ℕ) : ℂ)) / 2) /
          (Complex.Gamma ((s + ((if χ.Even then (0 : ℕ) else 1 : ℕ) : ℂ)) / 2) *
            Complex.Gamma ((1 - s + ((if χ.Even then (0 : ℕ) else 1 : ℕ) : ℂ)) / 2))) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi_exp : ∀ (u v : ℂ),
      ((Real.pi : ℂ) ^ (-(u + w) / 2) * (Real.pi : ℂ) ^ (-(v + w) / 2)) /
        ((Real.pi : ℂ) ^ (-u / 2) * (Real.pi : ℂ) ^ (-v / 2)) = (Real.pi : ℂ) ^ (-w) := fun u v ↦ by
    rw [← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne,
      ← Complex.cpow_sub _ _ hpi_ne]
    congr 1; ring
  have hhelper : ∀ (u v : ℂ),
      (Complex.Gammaℝ (u + w) * Complex.Gammaℝ (v + w)) /
        (Complex.Gammaℝ u * Complex.Gammaℝ v) =
      (Real.pi : ℂ) ^ (-w) *
        (Complex.Gamma ((v + w) / 2) * Complex.Gamma ((u + w) / 2) /
          (Complex.Gamma (v / 2) * Complex.Gamma (u / 2))) := fun u v ↦ by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      ← hpi_exp u v]
    ring
  by_cases he : χ.Even
  · have hinv : χ⁻¹.Even := (DirichletCharacter.even_inv_iff χ).mpr he
    simp only [he, ite_true, Nat.cast_zero, add_zero, he.gammaFactor_def, hinv.gammaFactor_def]
    exact hhelper (1 - s) s
  · have ho : χ.Odd := χ.even_or_odd.resolve_left he
    have hinv : χ⁻¹.Odd :=
      χ⁻¹.even_or_odd.resolve_left fun h ↦ he ((DirichletCharacter.even_inv_iff χ).mp h)
    simp only [he, ite_false, Nat.cast_one, ho.gammaFactor_def, hinv.gammaFactor_def]
    have h1 : 1 - s + w + 1 = (1 - s + 1) + w := by ring
    have h2 : s + w + 1 = (s + 1) + w := by ring
    rw [h1, h2]
    have hh := hhelper (1 - s + 1) (s + 1)
    simpa only [← h1, ← h2] using hh

/-- Gaussian-cosine test factor `exp (w^2) * cos (π w)^2` and its completed-`L`-function product
used in the contour integral for the approximate functional equation. -/
private noncomputable def afeIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s w : ℂ) :
    ℂ :=
  Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 * (q : ℂ) ^ w *
    χ.completedLFunction (1 - s + w) * χ⁻¹.completedLFunction (s + w)

/-- Uniform Gaussian decay of `afeIntegrand χ s` on the closed vertical strip `-1 ≤ w.re ≤ 1`. -/
private lemma exists_norm_afeIntegrand_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (s : ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 1 →
      ‖afeIntegrand χ s w‖ ≤ K * Real.exp (-(1 / 4) * w.im ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨C₁, B₁, hC₁, hB₁, hL1_bd⟩ :=
    exists_norm_completedLFunction_le_on_strip hχ hne (1 - s.re - 1) (1 - s.re + 1)
  obtain ⟨C₂, B₂, hC₂, hB₂, hL2_bd⟩ :=
    exists_norm_completedLFunction_le_on_strip hχ.inv (inv_ne_one.mpr hne) (s.re - 1) (s.re + 1)
  obtain ⟨Kp, hKp, hpbd⟩ := exists_poly_mul_exp_neg_sq_le (a := 1 / 2) (B := B₁ + B₂)
    (by norm_num)
  set Cim : ℝ := |s.im| + 1
  set Mq : ℝ := max ((q : ℝ) ^ (1 : ℝ)) ((q : ℝ) ^ (-1 : ℝ))
  have hMq_pos : 0 < Mq := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) (le_max_left _ _)
  set M_exp : ℝ := Real.exp 1 * Real.exp ((2 * Real.pi) ^ 2 / 2)
  refine ⟨M_exp * Mq * C₁ * C₂ * Cim ^ (B₁ + B₂) * Kp, by positivity, fun w hw₁ hw₂ ↦ ?_⟩
  have hre_sq : w.re ^ 2 ≤ 1 := by nlinarith
  have hG_bd : ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2‖ ≤
      M_exp * Real.exp (-(1 / 2) * w.im ^ 2) := by
    calc ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2‖
        ≤ Real.exp (w.re ^ 2 - w.im ^ 2 + 2 * Real.pi * |w.im|) := norm_exp_sq_mul_cos_sq_le w
      _ = Real.exp (w.re ^ 2) * Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 1 * (Real.exp ((2 * Real.pi) ^ 2 / 2) * Real.exp (-(1 / 2) * w.im ^ 2)) := by
          gcongr; exact exp_neg_sq_add_mul_abs_le (2 * Real.pi) w.im
      _ = M_exp * Real.exp (-(1 / 2) * w.im ^ 2) := by dsimp [M_exp]; ring
  have hq_bd : ‖(q : ℂ) ^ w‖ ≤ Mq := by
    rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
    exact (Real.rpow_le_rpow_of_exponent_le hq1 hw₂).trans (le_max_left _ _)
  have him_scale : ∀ r : ℝ, |r + w.im| + 4 ≤ (|r| + 1) * (|w.im| + 4) := fun r ↦ by
    have htri := abs_add_le r w.im
    nlinarith [abs_nonneg r, abs_nonneg w.im]
  have hL1_w : ‖χ.completedLFunction (1 - s + w)‖ ≤ C₁ * Cim ^ B₁ * (|w.im| + 4) ^ B₁ := by
    have hb := hL1_bd (1 - s + w) (by simp; linarith) (by simp; linarith)
    have him : |(1 - s + w).im| + 4 ≤ Cim * (|w.im| + 4) := by
      have h1 : (1 - s + w).im = -s.im + w.im := by simp
      rw [h1]; simpa [Cim, abs_neg] using him_scale (-s.im)
    calc ‖χ.completedLFunction (1 - s + w)‖ ≤ C₁ * (|(1 - s + w).im| + 4) ^ B₁ := hb
      _ ≤ C₁ * (Cim * (|w.im| + 4)) ^ B₁ := by gcongr
      _ = C₁ * Cim ^ B₁ * (|w.im| + 4) ^ B₁ := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hL2_w : ‖χ⁻¹.completedLFunction (s + w)‖ ≤ C₂ * Cim ^ B₂ * (|w.im| + 4) ^ B₂ := by
    have hb := hL2_bd (s + w) (by simp; linarith) (by simp; linarith)
    have him : |(s + w).im| + 4 ≤ Cim * (|w.im| + 4) := by
      have h1 : (s + w).im = s.im + w.im := by simp
      rw [h1]; exact him_scale s.im
    calc ‖χ⁻¹.completedLFunction (s + w)‖ ≤ C₂ * (|(s + w).im| + 4) ^ B₂ := hb
      _ ≤ C₂ * (Cim * (|w.im| + 4)) ^ B₂ := by gcongr
      _ = C₂ * Cim ^ B₂ * (|w.im| + 4) ^ B₂ := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  dsimp [afeIntegrand]
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2‖ * ‖(q : ℂ) ^ w‖ *
        ‖χ.completedLFunction (1 - s + w)‖ * ‖χ⁻¹.completedLFunction (s + w)‖
      ≤ (M_exp * Real.exp (-(1 / 2) * w.im ^ 2)) * Mq *
        (C₁ * Cim ^ B₁ * (|w.im| + 4) ^ B₁) * (C₂ * Cim ^ B₂ * (|w.im| + 4) ^ B₂) := by gcongr
    _ = M_exp * Mq * C₁ * C₂ * (Cim ^ B₁ * Cim ^ B₂) *
        (((|w.im| + 4) ^ B₁ * (|w.im| + 4) ^ B₂) * Real.exp (-(1 / 2) * w.im ^ 2)) := by ring
    _ = M_exp * Mq * C₁ * C₂ * Cim ^ (B₁ + B₂) *
        ((|w.im| + 4) ^ (B₁ + B₂) * Real.exp (-(1 / 2) * w.im ^ 2)) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < Cim),
          ← Real.rpow_add (by positivity : (0 : ℝ) < |w.im| + 4)]
    _ ≤ M_exp * Mq * C₁ * C₂ * Cim ^ (B₁ + B₂) *
        (Kp * Real.exp (-((1 / 2) / 2) * w.im ^ 2)) :=
        mul_le_mul_of_nonneg_left (hpbd w.im) (by positivity)
    _ = M_exp * Mq * C₁ * C₂ * Cim ^ (B₁ + B₂) * Kp * Real.exp (-(1 / 4) * w.im ^ 2) := by
        ring_nf

/-- Contour-integral representation of `Λ(χ, 1 - s) * Λ(χ⁻¹, s)` obtained by applying Cauchy's
residue theorem to `afeIntegrand χ s w / w` on `[-1, 1] × [-T, T]` and using the functional
equation symmetry `afeIntegrand χ s (-w) = afeIntegrand χ s w`. -/
private lemma completedLFunction_mul_eq_vertical_integral {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (s : ℂ) :
    χ.completedLFunction (1 - s) * χ⁻¹.completedLFunction s =
      2 * ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, afeIntegrand χ s ((1 : ℂ) + (t : ℂ) * Complex.I) /
          ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  set H : ℂ → ℂ := afeIntegrand χ s
  set Φ : ℂ → ℂ := fun w ↦ H w / w
  have hH_diff : Differentiable ℂ H := by
    have hG : Differentiable ℂ
        (fun w : ℂ ↦ Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2) :=
      ((differentiable_id.pow 2).cexp).mul
        (((differentiable_const _).mul differentiable_id).ccos.pow 2)
    have hqpow : Differentiable ℂ (fun w : ℂ ↦ (q : ℂ) ^ w) :=
      differentiable_id.const_cpow (Or.inl hq_ne)
    have hL1 : Differentiable ℂ (fun w : ℂ ↦ χ.completedLFunction (1 - s + w)) :=
      (DirichletCharacter.differentiable_completedLFunction hne).comp
        ((differentiable_const _).add differentiable_id)
    have hL2 : Differentiable ℂ (fun w : ℂ ↦ χ⁻¹.completedLFunction (s + w)) :=
      (DirichletCharacter.differentiable_completedLFunction (inv_ne_one.mpr hne)).comp
        ((differentiable_const _).add differentiable_id)
    exact ((hG.mul hqpow).mul hL1).mul hL2
  have hH0 : H 0 = χ.completedLFunction (1 - s) * χ⁻¹.completedLFunction s := by
    simp [H, afeIntegrand]
  obtain ⟨KH, hKH, hH_bd⟩ := exists_norm_afeIntegrand_le hχ hne s
  have hΦ_int : ∀ σ : ℝ, |σ| = 1 → Integrable (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ hσ
    have hσ_lo : -1 ≤ σ := by linarith [neg_abs_le σ]
    have hσ_hi : σ ≤ 1 := by linarith [le_abs_self σ]
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul KH).mono'
      ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
        refine (hH_diff.continuous.comp (continuous_const.add
          (continuous_ofReal.mul continuous_const))).div
          (continuous_const.add (continuous_ofReal.mul continuous_const)) fun t h0 ↦ ?_
        have hre : σ = 0 := by simpa using congrArg Complex.re h0
        rw [hre, abs_zero] at hσ; norm_num at hσ
      exact hcont.aestronglyMeasurable
    · dsimp [Φ]; rw [norm_div]
      have hnorm_ge : 1 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
        calc (1 : ℝ) = |σ| := hσ.symm
          _ = |((σ : ℂ) + (t : ℂ) * Complex.I).re| := by simp
          _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      calc ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hnorm_ge
        _ = ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := div_one _
        _ ≤ KH * Real.exp (-(1 / 4) * t ^ 2) := by
            simpa using hH_bd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ_lo]) (by simp [hσ_hi])
  have hΦ_diff : DifferentiableOn ℂ Φ (Set.univ \ ({0} : Finset ℂ)) := fun w hw ↦
    ((hH_diff.differentiableAt).div differentiableAt_id
      (by simpa using hw.2)).differentiableWithinAt
  have hΦ_mero0 : MeromorphicAt Φ 0 := by
    refine ((hH_diff.analyticAt 0).meromorphicAt.mul analyticAt_id.meromorphicAt.inv).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [Φ, div_eq_mul_inv])
  have hΦ_res : TauCeti.Contour.residue Φ 0 = H 0 := by
    have hfg : Φ =ᶠ[𝓝[≠] (0 : ℂ)] fun w ↦ (w - 0) ^ (-1 : ℤ) • H w := by
      filter_upwards [self_mem_nhdsWithin] with w _
      simp [Φ, smul_eq_mul, div_eq_inv_mul]
    simpa using TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl
      (hH_diff.analyticAt 0) hfg
  have hrect_eq : ∀ T : ℝ, 0 < T →
      (∫ x in (-1 : ℝ)..1, Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (-1 : ℝ)..1, Φ ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, Φ ((1 : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, Φ ((-1 : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * H 0 := by
    intro T hT
    set z : ℂ := (-1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set w : ℂ := (1 : ℂ) + (T : ℂ) * Complex.I
    have hzre : z.re = -1 := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = 1 := by simp [w]
    have hwim : w.im = T := by simp [w]
    have h0_mem : (0 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im :=
      ⟨by simp [hzre, hwre], by simp [hzim, hwim, hT]⟩
    have h0_not_fr : (0 : ℂ) ∉ frontier (Complex.Rectangle z w) := by
      have hint := h0_mem
      rw [← Complex.interior_rectangle (by linarith) (by linarith)] at hint
      exact Set.disjoint_left.1 disjoint_interior_frontier hint
    have hoff : ∀ t ∈ Set.uIcc (0 : ℝ) 4,
        Complex.rectBoundary z w t ∉ (({0} : Finset ℂ) : Set ℂ) := fun t _ ht ↦
      h0_not_fr ((by simpa using ht : Complex.rectBoundary z w t = 0) ▸
        Complex.rectBoundary_mem_frontier t)
    have hcont_fr : ContinuousOn Φ (frontier (Complex.Rectangle z w)) :=
      (hΦ_diff.mono fun u hu ↦ ⟨Set.mem_univ u, by
        simpa using (show u ≠ 0 from fun h ↦ h0_not_fr (h ▸ hu))⟩).continuousOn
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      isOpen_univ hΦ_diff (fun u hu _ ↦ by
        have : u = 0 := by simpa using hu
        simpa [this] using hΦ_mero0)
      (Complex.isPiecewiseC1On_rectBoundary z w) (fun _ _ ↦ Set.mem_univ _)
      (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]) hoff
      (TauCeti.Contour.isNullHomologous_rectBoundary (Set.subset_univ _))
    rw [Complex.integral_rectBoundary hcont_fr] at hres
    simp only [hzre, hzim, hwre, hwim, Finset.sum_singleton, smul_eq_mul,
      TauCeti.Contour.windingNumber_rectBoundary_eq_one h0_mem, one_mul, hΦ_res] at hres
    simpa [ofReal_neg, ofReal_one] using hres
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x in (-1 : ℝ)..1, Φ ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' ?_ (show Tendsto (fun T : ℝ ↦ 2 * (KH * Real.exp (-(1 / 4) * T ^ 2)))
      atTop (𝓝 0) from by
        have hgauss : Tendsto (fun T : ℝ ↦ Real.exp (-(1 / 4) * T ^ 2)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) (by simp))
        simpa [mul_zero] using (hgauss.const_mul KH).const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := KH * Real.exp (-(1 / 4) * T ^ 2)) fun x hx ↦ ?_).trans_eq (by ring_nf)
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    dsimp [Φ]; rw [norm_div]
    have him : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im = sgn * T := by simp
    have hnorm_ge : 1 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
      calc (1 : ℝ) ≤ T := hT
        _ = |sgn * T| := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
        _ = |((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im| := by rw [him]
        _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    calc ‖H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ /
          ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖
        ≤ ‖H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hnorm_ge
      _ = ‖H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ := div_one _
      _ ≤ KH * Real.exp (-(1 / 4) * (sgn * T) ^ 2) := by
          simpa [him] using hH_bd ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
            (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
      _ = KH * Real.exp (-(1 / 4) * T ^ 2) := by
          rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
  have hlim_pos := MeasureTheory.intervalIntegral_tendsto_integral
    (hΦ_int 1 (by norm_num)) tendsto_neg_atTop_atBot tendsto_id
  have hlim_neg := MeasureTheory.intervalIntegral_tendsto_integral
    (hΦ_int (-1) (by norm_num)) tendsto_neg_atTop_atBot tendsto_id
  have hbot0 : Tendsto (fun T : ℝ ↦ ∫ x in (-1 : ℝ)..1, Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa [neg_mul, one_mul] using hhoriz (-1) (by norm_num)
  have htop0 : Tendsto (fun T : ℝ ↦ ∫ x in (-1 : ℝ)..1, Φ ((x : ℂ) + (T : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa [one_mul] using hhoriz 1 (by norm_num)
  have hres_lim := tendsto_nhds_unique
    (((hbot0.sub htop0).add (hlim_pos.const_mul Complex.I)).sub (hlim_neg.const_mul Complex.I))
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      simpa only [id_eq, ofReal_one, ofReal_neg] using (hrect_eq T hT).symm))
  simp only [sub_self, zero_add, ofReal_one, ofReal_neg] at hres_lim
  have hΦ_odd : ∀ w : ℂ, Φ (-w) = -Φ w := fun w ↦ by
    have hfe1 := hχ.completedLFunction_one_sub (s + w)
    have hfe2 := hχ.inv.completedLFunction_one_sub (1 - s + w)
    rw [inv_inv] at hfe2
    rw [show 1 - (s + w) = 1 - s + (-w) by ring] at hfe1
    rw [show 1 - (1 - s + w) = s + (-w) by ring] at hfe2
    have hroot : χ.rootNumber * χ⁻¹.rootNumber = 1 :=
      DirichletCharacter.rootNumber_mul_rootNumber_inv hχ
    have hq_exp : (q : ℂ) ^ (-w) * (q : ℂ) ^ (s + w - 1 / 2) * (q : ℂ) ^ (1 - s + w - 1 / 2) =
        (q : ℂ) ^ w := by
      rw [← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    have hH_even : H (-w) = H w := by
      dsimp [H, afeIntegrand]
      rw [neg_sq, mul_neg, Complex.cos_neg, hfe1, hfe2]
      calc Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 * (q : ℂ) ^ (-w) *
            ((q : ℂ) ^ (s + w - 1 / 2) * χ.rootNumber * χ⁻¹.completedLFunction (s + w)) *
            ((q : ℂ) ^ (1 - s + w - 1 / 2) * χ⁻¹.rootNumber * χ.completedLFunction (1 - s + w))
          = Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 *
            ((q : ℂ) ^ (-w) * (q : ℂ) ^ (s + w - 1 / 2) * (q : ℂ) ^ (1 - s + w - 1 / 2)) *
            (χ.rootNumber * χ⁻¹.rootNumber) *
            χ.completedLFunction (1 - s + w) * χ⁻¹.completedLFunction (s + w) := by ring
        _ = Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 * (q : ℂ) ^ w *
            χ.completedLFunction (1 - s + w) * χ⁻¹.completedLFunction (s + w) := by
            rw [hq_exp, hroot, mul_one]
    dsimp [Φ]; rw [hH_even, div_neg]
  have hneg_eq : (∫ t : ℝ, Φ ((-1 : ℂ) + (t : ℂ) * Complex.I)) =
      -(∫ t : ℝ, Φ ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦ Φ ((-1 : ℂ) + (t : ℂ) * Complex.I)),
      ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show (-1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = -((1 : ℂ) + (t : ℂ) * Complex.I) by
      push_cast; ring, hΦ_odd]
  rw [hneg_eq, mul_neg, sub_neg_eq_add] at hres_lim
  have h2eq : 2 * ∫ t : ℝ, Φ ((1 : ℂ) + (t : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) * H 0 :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hres_lim)
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← hH0]
  calc H 0 = (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ) * H 0) :=
        (inv_mul_cancel_left₀ h2pi_ne _).symm
    _ = (2 * (Real.pi : ℂ))⁻¹ * (2 * ∫ t : ℝ, Φ ((1 : ℂ) + (t : ℂ) * Complex.I)) := by rw [h2eq]
    _ = 2 * ((2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, Φ ((1 : ℂ) + (t : ℂ) * Complex.I)) := by ring

/-- Termwise double-Dirichlet-series expansion of the vertical integral along `Re w = 1` via
Fubini's theorem for absolutely summable series of integrals. -/
private lemma vertical_integral_afeIntegrand_eq_tsum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) [Decidable χ.Even] :
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ, afeIntegrand χ s ((1 : ℂ) + (t : ℂ) * Complex.I) /
          ((1 : ℂ) + (t : ℂ) * Complex.I)) /
        (χ.gammaFactor (1 - s) * χ⁻¹.gammaFactor s) =
      ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
        else χ mn.1 * χ⁻¹ mn.2 / ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
          afeWeight (if χ.Even then 0 else 1) s (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  set a : ℕ := if χ.Even then 0 else 1
  set Fterm : ℕ × ℕ → ℝ → ℂ := fun mn t ↦
    if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
    else χ mn.1 * χ⁻¹ mn.2 / ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
      (afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I) *
        ((((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I)))
  have hpt_sum : ∀ t : ℝ,
      afeIntegrand χ s ((1 : ℂ) + (t : ℂ) * Complex.I) / ((1 : ℂ) + (t : ℂ) * Complex.I) /
          (χ.gammaFactor (1 - s) * χ⁻¹.gammaFactor s) =
        ∑' mn : ℕ × ℕ, Fterm mn t := fun t ↦ by
    set w : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    have hre1 : 1 < (1 - s + w).re := by simp [w]; linarith
    have hre2 : 1 < (s + w).re := by simp [w]; linarith
    dsimp [afeIntegrand]
    rw [χ.completedLFunction_eq_gammaFactor_mul_LSeries hre1,
      χ⁻¹.completedLFunction_eq_gammaFactor_mul_LSeries hre2]
    have hker : (Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 / w) *
        ((χ.gammaFactor (1 - s + w) * χ⁻¹.gammaFactor (s + w)) /
          (χ.gammaFactor (1 - s) * χ⁻¹.gammaFactor s)) = afeKernel a s w := by
      rw [gammaFactor_ratio_eq χ s w, afeKernel_def]; dsimp [a]; ring
    have hfact : Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 * (q : ℂ) ^ w *
        (χ.gammaFactor (1 - s + w) * LSeries (χ ·) (1 - s + w)) *
        (χ⁻¹.gammaFactor (s + w) * LSeries (χ⁻¹ ·) (s + w)) / w /
        (χ.gammaFactor (1 - s) * χ⁻¹.gammaFactor s) =
        (afeKernel a s w * (q : ℂ) ^ w) *
          (LSeries (χ ·) (1 - s + w) * LSeries (χ⁻¹ ·) (s + w)) := by
      rw [← hker]; ring
    rw [hfact, LSeries, LSeries,
      tsum_mul_tsum_of_summable_norm (χ.LSeriesSummable_of_one_lt_re hre1).norm
        (χ⁻¹.LSeriesSummable_of_one_lt_re hre2).norm,
      ← tsum_mul_left]
    refine tsum_congr fun mn ↦ ?_
    dsimp [Fterm]
    split_ifs with h0
    · rcases h0 with hm0 | hn0
      · simp [hm0, LSeries.term_zero]
      · simp [hn0, LSeries.term_zero]
    · push Not at h0
      rw [LSeries.term_of_ne_zero h0.1, LSeries.term_of_ne_zero h0.2]
      have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
      have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2)
      have hdiv_pow : ((((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ) : ℝ) : ℂ) ^ (-w) =
          (q : ℂ) ^ w * ((mn.1 : ℂ) ^ w)⁻¹ * ((mn.2 : ℂ) ^ w)⁻¹ := by
        rw [Complex.cpow_neg, Complex.ofReal_div,
          Complex.div_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ (mn.1 : ℝ) * (mn.2 : ℝ))
            hq_pos.le,
          inv_div, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hm_pos.le hn_pos.le,
          div_eq_mul_inv, mul_inv]
        push_cast; ring
      rw [hdiv_pow, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr h0.1),
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr h0.2)]
      ring
  obtain ⟨Ka, hKa, hKa_bd⟩ := exists_norm_afeKernel_mul_cpow_le a hs0 hs1 zero_lt_one (σ₂ := 1)
  set I₀ : ℝ := ∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2)
  have hI₀_int : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hFterm_int : ∀ mn : ℕ × ℕ, Integrable (Fterm mn) := fun mn ↦ by
    dsimp [Fterm]
    split_ifs with h0
    · exact integrable_zero _ _ _
    · push Not at h0
      have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
      have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2)
      have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ) := by positivity
      set c₀ : ℂ := χ mn.1 * χ⁻¹ mn.2 / ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s)
      have hcont : Continuous (fun t : ℝ ↦
          c₀ * (afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I) *
            ((((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ) : ℝ) : ℂ) ^
              (-((1 : ℂ) + (t : ℂ) * Complex.I)))) :=
        continuous_const.mul (Continuous.mul
          ((differentiableOn_afeKernel a hs0 hs1).continuousOn.comp_continuous
            (continuous_const.add (continuous_ofReal.mul continuous_const)) fun _ ↦ by simp)
          (((continuous_const.add (continuous_ofReal.mul continuous_const)).neg).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))))
      refine (hI₀_int.const_mul (‖c₀‖ * Ka * ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ)) ^ (-1 : ℝ))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
        show (-((1 : ℂ) + (t : ℂ) * Complex.I)).re = -1 by simp]
      have h1 : ‖afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Ka * Real.exp (-(1 / 2) * t ^ 2) := by
        simpa using hKa_bd ((1 : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
      calc ‖c₀‖ * (‖afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ)) ^ (-1 : ℝ))
          ≤ ‖c₀‖ * (Ka * Real.exp (-(1 / 2) * t ^ 2) *
            ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ)) ^ (-1 : ℝ)) := by gcongr
        _ = ‖c₀‖ * Ka * ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ)) ^ (-1 : ℝ) *
            Real.exp (-(1 / 2) * t ^ 2) := by ring
  have hFterm_sum : Summable fun mn : ℕ × ℕ ↦ ∫ t : ℝ, ‖Fterm mn t‖ := by
    have hsum1 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-(2 - s.re)) := by
      rw [Real.summable_nat_rpow]; linarith
    have hsum2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(1 + s.re)) := by
      rw [Real.summable_nat_rpow]; linarith
    have hdom : Summable fun mn : ℕ × ℕ ↦
        (Ka * (q : ℝ) * I₀) * ((mn.1 : ℝ) ^ (-(2 - s.re)) * (mn.2 : ℝ) ^ (-(1 + s.re))) :=
      (hsum1.mul_of_nonneg hsum2 (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mul_left _
    refine Summable.of_nonneg_of_le (fun mn ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun mn ↦ ?_) hdom
    dsimp [Fterm]
    split_ifs with h0
    · simp only [norm_zero, integral_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · push Not at h0
      have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
      have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2)
      have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ) := by positivity
      set M_mn : ℝ := (Ka * (q : ℝ)) * ((mn.1 : ℝ) ^ (-(2 - s.re)) * (mn.2 : ℝ) ^ (-(1 + s.re)))
      calc ∫ t : ℝ, ‖χ mn.1 * χ⁻¹ mn.2 / ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
              (afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I) *
                ((((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ) : ℝ) : ℂ) ^
                  (-((1 : ℂ) + (t : ℂ) * Complex.I)))‖
          ≤ ∫ t : ℝ, M_mn * Real.exp (-(1 / 2) * t ^ 2) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hI₀_int.const_mul M_mn) (Filter.Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0.1),
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0.2), sub_re, one_re,
              Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
              show (-((1 : ℂ) + (t : ℂ) * Complex.I)).re = -1 by simp, Real.rpow_neg_one, inv_div]
            have h1 : ‖afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
                Ka * Real.exp (-(1 / 2) * t ^ 2) := by
              simpa using hKa_bd ((1 : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
            have hχ1 : ‖χ mn.1‖ ≤ 1 := χ.norm_le_one _
            have hχ2 : ‖χ⁻¹ mn.2‖ ≤ 1 := χ⁻¹.norm_le_one _
            have hm_add : ((mn.1 : ℝ) ^ (1 - s.re))⁻¹ * (mn.1 : ℝ)⁻¹ =
                (mn.1 : ℝ) ^ (-(2 - s.re)) := by
              rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hm_pos]
              congr 1; ring
            have hn_add : ((mn.2 : ℝ) ^ s.re)⁻¹ * (mn.2 : ℝ)⁻¹ =
                (mn.2 : ℝ) ^ (-(1 + s.re)) := by
              rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
              congr 1; ring
            calc ‖χ mn.1‖ * ‖χ⁻¹ mn.2‖ / ((mn.1 : ℝ) ^ (1 - s.re) * (mn.2 : ℝ) ^ s.re) *
                  (‖afeKernel a s ((1 : ℂ) + (t : ℂ) * Complex.I)‖ *
                    ((q : ℝ) / ((mn.1 : ℝ) * (mn.2 : ℝ))))
                ≤ 1 * 1 / ((mn.1 : ℝ) ^ (1 - s.re) * (mn.2 : ℝ) ^ s.re) *
                  (Ka * Real.exp (-(1 / 2) * t ^ 2) * ((q : ℝ) / ((mn.1 : ℝ) * (mn.2 : ℝ)))) := by
                  gcongr
              _ = Ka * (q : ℝ) *
                  ((((mn.1 : ℝ) ^ (1 - s.re))⁻¹ * (mn.1 : ℝ)⁻¹) *
                    (((mn.2 : ℝ) ^ s.re)⁻¹ * (mn.2 : ℝ)⁻¹)) * Real.exp (-(1 / 2) * t ^ 2) := by
                  field_simp
              _ = M_mn * Real.exp (-(1 / 2) * t ^ 2) := by rw [hm_add, hn_add]
        _ = M_mn * I₀ := integral_const_mul _ _
        _ = Ka * (q : ℝ) * I₀ * ((mn.1 : ℝ) ^ (-(2 - s.re)) * (mn.2 : ℝ) ^ (-(1 + s.re))) := by
            dsimp [M_mn]; ring
  rw [mul_div_assoc, ← MeasureTheory.integral_div,
    show (∫ t : ℝ, afeIntegrand χ s ((1 : ℂ) + (t : ℂ) * Complex.I) /
        ((1 : ℂ) + (t : ℂ) * Complex.I) / (χ.gammaFactor (1 - s) * χ⁻¹.gammaFactor s)) =
      ∫ t : ℝ, ∑' mn : ℕ × ℕ, Fterm mn t from
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt_sum),
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hFterm_int hFterm_sum,
    ← tsum_mul_left]
  refine tsum_congr fun mn ↦ ?_
  dsimp [Fterm]
  split_ifs with h0
  · simp
  · rw [MeasureTheory.integral_const_mul, afeWeight_def]; ring

/-- **Approximate functional equation for $L(1 - s, \chi) L(s, \overline{\chi})$**:
for any primitive nonprincipal Dirichlet character `χ : DirichletCharacter ℂ q` and any `s` in the
open critical strip `0 < s.re < 1`,
`χ.LFunction (1 - s) * χ⁻¹.LFunction s` equals twice the weighted double Dirichlet series with
cutoff `afeWeight (if χ.Even then 0 else 1) s (m * n / q)`. -/
theorem approxFunctionalEq_LFunction_mul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    [Decidable χ.Even] :
    χ.LFunction (1 - s) * χ⁻¹.LFunction s =
      2 * ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
        else χ mn.1 * χ⁻¹ mn.2 / ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
          afeWeight (if χ.Even then 0 else 1) s (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  have h1s_ne : 1 - s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hs_ne : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [χ.LFunction_eq_completed_div_gammaFactor (1 - s) (Or.inl h1s_ne),
    χ⁻¹.LFunction_eq_completed_div_gammaFactor s (Or.inl hs_ne), div_mul_div_comm,
    completedLFunction_mul_eq_vertical_integral hχ hne s, mul_div_assoc,
    vertical_integral_afeIntegrand_eq_tsum χ hs0 hs1]

/-- **Central-value approximate functional equation**: specialization of
`approxFunctionalEq_LFunction_mul` at `s = 1 / 2`. -/
theorem approxFunctionalEq_LFunction_mul_half {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) [Decidable χ.Even] :
    χ.LFunction (1 / 2) * χ⁻¹.LFunction (1 / 2) =
      2 * ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
        else χ mn.1 * χ⁻¹ mn.2 / ((mn.1 : ℂ) ^ (1 / 2 : ℂ) * (mn.2 : ℂ) ^ (1 / 2 : ℂ)) *
          afeWeight (if χ.Even then 0 else 1) (1 / 2) (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  have h := approxFunctionalEq_LFunction_mul hχ hne (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  have hhalf : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [hhalf] using h

end DirichletCharacter

namespace ArithmeticFunction

/-! ### Part 3: Smooth Mellin test weights and smooth-weight divisor level of distribution -/

/-- A smooth compactly supported test weight on $[1, 2]$ whose Mellin transform has rapid
vertical decay uniformly on vertical strips. -/
def IsSmoothMellinWeight (W : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ W ∧ Function.support W ⊆ Set.Icc (1 : ℝ) 2 ∧
    ∀ (A : ℝ), 0 < A → ∀ (ℓ : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, |s.re| ≤ A → ‖mellin W s‖ ≤ C / (1 + |s.im|) ^ ℓ

/-- Definitional characterization of `ArithmeticFunction.IsSmoothMellinWeight`. -/
theorem isSmoothMellinWeight_iff (W : ℝ → ℂ) :
    IsSmoothMellinWeight W ↔
      ContDiff ℝ ∞ W ∧ Function.support W ⊆ Set.Icc (1 : ℝ) 2 ∧
        ∀ (A : ℝ), 0 < A → ∀ (ℓ : ℕ), ∃ C : ℝ, 0 < C ∧
          ∀ s : ℂ, |s.re| ≤ A → ‖mellin W s‖ ≤ C / (1 + |s.im|) ^ ℓ :=
  Iff.rfl

/-- The divisor function $\tau_2$ has smooth-weight level of distribution $\theta$ over
moduli satisfying predicate $P$. -/
def HasSmoothDivisorLevel (θ : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ W : ℝ → ℂ, IsSmoothMellinWeight W →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q a : ℕ) (X : ℝ), P q → 1 ≤ X → Nat.Coprime a q → (q : ℝ) ≤ X ^ (θ - ε) →
        ‖(∑' n : ℕ, if (n : ZMod q) = (a : ZMod q) then
            (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0) -
          ((q.totient : ℂ)⁻¹ * ∑' n : ℕ, if Nat.Coprime n q then
            (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0)‖ ≤
          C * (X ^ (1 - δ) / (q.totient : ℝ))

/-- Definitional characterization of `ArithmeticFunction.HasSmoothDivisorLevel`. -/
theorem hasSmoothDivisorLevel_iff (θ : ℝ) (P : ℕ → Prop) :
    HasSmoothDivisorLevel θ P ↔
      ∀ W : ℝ → ℂ, IsSmoothMellinWeight W →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
          ∀ (q a : ℕ) (X : ℝ), P q → 1 ≤ X → Nat.Coprime a q → (q : ℝ) ≤ X ^ (θ - ε) →
            ‖(∑' n : ℕ, if (n : ZMod q) = (a : ZMod q) then
                (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0) -
              ((q.totient : ℂ)⁻¹ * ∑' n : ℕ, if Nat.Coprime n q then
                (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0)‖ ≤
              C * (X ^ (1 - δ) / (q.totient : ℝ)) :=
  Iff.rfl

/-- Folklore level-one conjecture for the divisor function $\tau_2$ in arithmetic progressions
to composite moduli with smooth weights (cf. Friedlander--Iwaniec 1985;
Keating--Rodgers--Roditty-Gershon--Rudnick 2018). -/
def DivisorLevelOneConjecture : Prop :=
  HasSmoothDivisorLevel 1 (fun q ↦ 2 ≤ q ∧ ¬ q.Prime)

/-- Definitional characterization of `ArithmeticFunction.DivisorLevelOneConjecture`. -/
@[simp]
theorem divisorLevelOneConjecture_iff :
    DivisorLevelOneConjecture ↔ HasSmoothDivisorLevel 1 (fun q ↦ 2 ≤ q ∧ ¬ q.Prime) :=
  Iff.rfl

/-- Smooth functions supported in `[1, 2]` have derivatives supported in `[1, 2]`. -/
private lemma support_deriv_subset_Icc {f : ℝ → ℂ}
    (hsupp : Function.support f ⊆ Set.Icc (1 : ℝ) 2) :
    Function.support (deriv f) ⊆ Set.Icc (1 : ℝ) 2 := by
  intro x hx
  by_contra hnot
  have hopen : IsOpen (Set.Icc (1 : ℝ) 2)ᶜ := isClosed_Icc.isOpen_compl
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    by_contra hfy
    exact hy (hsupp hfy)
  have hd : deriv f x = 0 := by
    rw [hev.deriv_eq]; simp
  exact hx hd

/-- Any smooth function supported in `[1, 2]` vanishes at the boundary points `1` and `2`. -/
private lemma apply_eq_zero_at_endpoints {f : ℝ → ℂ} (hf : Continuous f)
    (hsupp : Function.support f ⊆ Set.Icc (1 : ℝ) 2) : f 1 = 0 ∧ f 2 = 0 := by
  have hzero_out : ∀ x : ℝ, x ∉ Set.Icc (1 : ℝ) 2 → f x = 0 := fun x hx ↦ by
    by_contra hfx; exact hx (hsupp hfx)
  constructor
  · have hlim : Tendsto (fun n : ℕ ↦ f (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (f 1)) := by
      refine hf.continuousAt.tendsto.comp ?_
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hzero : (fun n : ℕ ↦ f (1 - 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
      ext n
      refine hzero_out _ fun h ↦ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [h.1]
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · have hlim : Tendsto (fun n : ℕ ↦ f (2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (f 2)) := by
      refine hf.continuousAt.tendsto.comp ?_
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hzero : (fun n : ℕ ↦ f (2 + 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
      ext n
      refine hzero_out _ fun h ↦ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [h.2]
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- For a smooth function supported in `[1, 2]`, its Mellin transform equals the interval integral
over `[1, 2]`. -/
private lemma mellin_eq_intervalIntegral {f : ℝ → ℂ}
    (hsupp : Function.support f ⊆ Set.Icc (1 : ℝ) 2) (s : ℂ) :
    mellin f s = ∫ x in (1 : ℝ)..2, (x : ℂ) ^ (s - 1) * f x := by
  rw [mellin, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_Ioi.nullMeasurableSet
    (fun x hx ↦ by change (0 : ℝ) < x; linarith [hx.1]) ?_
  filter_upwards with x hx
  have hnot : x ∉ Set.Icc (1 : ℝ) 2 := hx.2
  have hfx : f x = 0 := by by_contra hne; exact hnot (hsupp hne)
  simp [hfx]

/-- One step of integration by parts for the Mellin transform of a `C^∞` function supported in
`[1, 2]`: `mellin (deriv f) (s + 1) = -s * mellin f s`. -/
private lemma mellin_deriv_add_one_of_support {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : Function.support f ⊆ Set.Icc (1 : ℝ) 2) (s : ℂ) :
    mellin (deriv f) (s + 1) = -s * mellin f s := by
  rw [mellin_eq_intervalIntegral (support_deriv_subset_Icc hsupp),
    mellin_eq_intervalIntegral hsupp]
  have hcpow_deriv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ s) (s * (x : ℂ) ^ (s - 1)) (x : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := s)
        (Complex.ofReal_mem_slitPlane.mpr hx_pos)).hasDerivAt
    exact h1.comp_ofReal
  have hf_deriv : ∀ x ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt f (deriv f x) x := fun x _ ↦
    (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1_int : IntervalIntegrable (fun x : ℝ ↦ s * (x : ℂ) ^ (s - 1)) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      fun x hx ↦ Complex.ofReal_mem_slitPlane.mpr (by linarith [hx.1]))
  have h2_int : IntervalIntegrable (deriv f) volume 1 2 :=
    ((hf.continuous_deriv (by simp)).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hcpow_deriv hf_deriv h1_int h2_int
  have hend := apply_eq_zero_at_endpoints hf.continuous hsupp
  simp only [hend.1, hend.2, mul_zero, sub_self] at hibp
  rw [add_sub_cancel_right, hibp, show (∫ x in (1 : ℝ)..2, s * (x : ℂ) ^ (s - 1) * f x) =
      s * ∫ x in (1 : ℝ)..2, (x : ℂ) ^ (s - 1) * f x from by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring]
  ring

/-- Iterated Mellin integration by parts for `C^∞` functions supported in `[1, 2]`:
`(∏ k ∈ Finset.range ℓ, (s + k)) * mellin f s = (-1)^ℓ * mellin (iteratedDeriv ℓ f) (s + ℓ)`. -/
private lemma prod_mul_mellin_eq_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : Function.support f ⊆ Set.Icc (1 : ℝ) 2) (ℓ : ℕ) (s : ℂ) :
    (∏ k ∈ Finset.range ℓ, (s + (k : ℂ))) * mellin f s =
      (-1 : ℂ) ^ ℓ * mellin (iteratedDeriv ℓ f) (s + (ℓ : ℂ)) := by
  induction ℓ generalizing f s with
  | zero => simp
  | succ n ih =>
    have hdf : ContDiff ℝ ∞ (deriv f) := by
      have h1 : ContDiff ℝ (∞ + 1) f := by simpa using hf
      exact h1.deriv'
    have hdsupp : Function.support (deriv f) ⊆ Set.Icc (1 : ℝ) 2 :=
      support_deriv_subset_Icc hsupp
    have hstep := ih hdf hdsupp (s + 1)
    rw [← iteratedDeriv_succ' (n := n) (f := f)] at hstep
    have hprod : ∏ k ∈ Finset.range (n + 1), (s + (k : ℂ)) =
        s * ∏ k ∈ Finset.range n, ((s + 1) + (k : ℂ)) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
    have h1step := mellin_deriv_add_one_of_support hf hsupp s
    calc (∏ k ∈ Finset.range (n + 1), (s + (k : ℂ))) * mellin f s
        = -(∏ k ∈ Finset.range n, ((s + 1) + (k : ℂ))) * (-s * mellin f s) := by
          rw [hprod]; ring
      _ = -(∏ k ∈ Finset.range n, ((s + 1) + (k : ℂ))) * mellin (deriv f) (s + 1) := by
          rw [h1step]
      _ = -((∏ k ∈ Finset.range n, ((s + 1) + (k : ℂ))) * mellin (deriv f) (s + 1)) := by ring
      _ = -((-1 : ℂ) ^ n * mellin (iteratedDeriv (n + 1) f) (s + 1 + (n : ℂ))) := by rw [hstep]
      _ = (-1 : ℂ) ^ (n + 1) * mellin (iteratedDeriv (n + 1) f) (s + ((n + 1 : ℕ) : ℂ)) := by
          rw [pow_succ', show s + ((n + 1 : ℕ) : ℂ) = s + 1 + (n : ℂ) by push_cast; ring]
          ring

/-- Uniform boundedness of `mellin f s` on vertical strips `|s.re| ≤ A` for continuous `f`
supported in `[1, 2]`. -/
private lemma exists_norm_mellin_le_on_strip {f : ℝ → ℂ} (hf : Continuous f)
    (hsupp : Function.support f ⊆ Set.Icc (1 : ℝ) 2) (A : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, |s.re| ≤ A → ‖mellin f s‖ ≤ M := by
  obtain ⟨Mf, hMf⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn (s := Set.Icc (1 : ℝ) 2)
  set M0 : ℝ := max Mf 0
  set B : ℝ := 2 ^ (|A| + 1) * M0
  refine ⟨B + 1, by positivity, fun s hs ↦ ?_⟩
  rw [mellin_eq_intervalIntegral hsupp]
  have hle : ‖∫ x in (1 : ℝ)..2, (x : ℂ) ^ (s - 1) * f x‖ ≤ B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun x hx ↦ ?_).trans_eq
      (by norm_num)
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    have hx1 : (1 : ℝ) ≤ x := hx.1.le
    have hx2 : x ≤ 2 := hx.2
    have hx_pos : (0 : ℝ) < x := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re]
    have hxp : x ^ (s.re - 1) ≤ 2 ^ (|A| + 1) := by
      calc x ^ (s.re - 1) ≤ x ^ (|A| + 1) :=
            Real.rpow_le_rpow_of_exponent_le hx1
              (by linarith [(abs_le.mp hs).2, le_abs_self A])
        _ ≤ 2 ^ (|A| + 1) := Real.rpow_le_rpow hx_pos.le hx2 (by positivity)
    have hfx : ‖f x‖ ≤ M0 := (hMf x ⟨hx1, hx2⟩).trans (le_max_left _ _)
    exact mul_le_mul hxp hfx (norm_nonneg _) (by positivity)
  linarith

/-- Every $C^\infty$ function $W : \mathbb{R} \to \mathbb{C}$ supported in $[1, 2]$ satisfies
`IsSmoothMellinWeight W`. -/
theorem isSmoothMellinWeight_of_contDiff_support {W : ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 : ℝ) 2) :
    IsSmoothMellinWeight W := by
  refine ⟨hW, hsupp, fun A _ ℓ ↦ ?_⟩
  have hiter_cont : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k W) := by
    intro k
    induction k with
    | zero => simpa using hW
    | succ n ih =>
      rw [iteratedDeriv_succ]
      have h1 : ContDiff ℝ (∞ + 1) (iteratedDeriv n W) := by simpa using ih
      exact h1.deriv'
  have hiter_supp : ∀ k : ℕ, Function.support (iteratedDeriv k W) ⊆ Set.Icc (1 : ℝ) 2 := by
    intro k
    induction k with
    | zero => simpa using hsupp
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact support_deriv_subset_Icc ih
  obtain ⟨M₀, hM₀, hbd₀⟩ := exists_norm_mellin_le_on_strip hW.continuous hsupp A
  obtain ⟨Mℓ, hMℓ, hbdℓ⟩ :=
    exists_norm_mellin_le_on_strip (hiter_cont ℓ).continuous (hiter_supp ℓ) (A + ℓ)
  set C : ℝ := max (2 ^ ℓ * M₀) (2 ^ ℓ * Mℓ)
  refine ⟨C, by positivity, fun s hs ↦ ?_⟩
  rcases le_or_gt |s.im| 1 with hsmall | hlarge
  · have hden : (1 + |s.im|) ^ ℓ ≤ (2 : ℝ) ^ ℓ :=
      pow_le_pow_left₀ (by positivity) (by linarith) ℓ
    rw [le_div_iff₀ (by positivity)]
    calc ‖mellin W s‖ * (1 + |s.im|) ^ ℓ ≤ M₀ * (2 : ℝ) ^ ℓ :=
          mul_le_mul (hbd₀ s hs) hden (by positivity) hM₀.le
      _ = 2 ^ ℓ * M₀ := by ring
      _ ≤ C := le_max_left _ _
  · have hibp := prod_mul_mellin_eq_iteratedDeriv hW hsupp ℓ s
    have hnorm := congrArg norm hibp
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_prod]
      at hnorm
    have hprod_ge : |s.im| ^ ℓ ≤ ∏ k ∈ Finset.range ℓ, ‖s + (k : ℂ)‖ := by
      calc |s.im| ^ ℓ = ∏ _ ∈ Finset.range ℓ, |s.im| := by simp
        _ ≤ ∏ k ∈ Finset.range ℓ, ‖s + (k : ℂ)‖ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
            have him : (s + (k : ℂ)).im = s.im := by simp
            simpa [him] using Complex.abs_im_le_norm (s + (k : ℂ))
    have hshift_re : |(s + (ℓ : ℂ)).re| ≤ A + (ℓ : ℝ) := by
      have hre : (s + (ℓ : ℂ)).re = s.re + (ℓ : ℝ) := by simp
      have hℓabs : |(ℓ : ℝ)| = (ℓ : ℝ) := abs_of_nonneg (Nat.cast_nonneg ℓ)
      rw [hre]
      calc |s.re + (ℓ : ℝ)| ≤ |s.re| + |(ℓ : ℝ)| := abs_add_le _ _
        _ = |s.re| + (ℓ : ℝ) := by rw [hℓabs]
        _ ≤ A + (ℓ : ℝ) := by linarith
    have hmℓ : ‖mellin (iteratedDeriv ℓ W) (s + (ℓ : ℂ))‖ ≤ Mℓ := hbdℓ _ hshift_re
    have him_pos : 0 < |s.im| := by linarith
    have h1_le : 1 + |s.im| ≤ 2 * |s.im| := by linarith
    rw [le_div_iff₀ (by positivity)]
    calc ‖mellin W s‖ * (1 + |s.im|) ^ ℓ
        ≤ ‖mellin W s‖ * (2 * |s.im|) ^ ℓ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1_le ℓ) (norm_nonneg _)
      _ = 2 ^ ℓ * (|s.im| ^ ℓ * ‖mellin W s‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ ℓ * ((∏ k ∈ Finset.range ℓ, ‖s + (k : ℂ)‖) * ‖mellin W s‖) := by
          gcongr
      _ = 2 ^ ℓ * ‖mellin (iteratedDeriv ℓ W) (s + (ℓ : ℂ))‖ := by rw [hnorm]
      _ ≤ 2 ^ ℓ * Mℓ := by gcongr
      _ ≤ C := le_max_right _ _

/-- Existence of a non-trivial smooth Mellin test weight supported in `[1, 2]` with
`W (3 / 2) ≠ 0`. -/
theorem exists_isSmoothMellinWeight_ne_zero :
    ∃ W : ℝ → ℂ, IsSmoothMellinWeight W ∧ W (3 / 2) ≠ 0 := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let W : ℝ → ℂ := fun x ↦ (b x : ℂ)
  have hW_smooth : ContDiff ℝ ∞ W :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff (n := (⊤ : ℕ∞)))
  have hW_supp : Function.support W ⊆ Set.Icc (1 : ℝ) 2 := by
    intro x hx
    have hbx : x ∈ Function.support b := by
      intro h0; exact hx (by simp [W, h0])
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hbx
    have habs : |x - 3 / 2| < 1 / 4 := hbx
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  refine ⟨W, isSmoothMellinWeight_of_contDiff_support hW_smooth hW_supp, ?_⟩
  have h1 : b (3 / 2) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  simp [W, h1]

end ArithmeticFunction
